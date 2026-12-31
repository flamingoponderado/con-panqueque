import ConPanqueque.Lift.Trial.McProj

/-!
# Trial: `m_branch`

Does a rule select a branch and apply it to the fields and to recursive calls only?
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natLitStored natOpResult natName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD mkNatM mkNatK natRes2 rawNat2 bools2)
open NM (MRed Eqv Eqvs clo uses Val natResult)

variable {σ : Type}

theorem Spn.le {nodes : Array NEnt} (hk : ∀ (n : Nat) (e : NEnt), nodes[n]? = some e → ∀ m ∈ e.row.kids, m < n) {n h : Nat} {as : List Nat} (q : Spn nodes n h as) : h + as.length ≤ n := by
  induction q with
  | nil n => exact Nat.le_refl _
  | @cons n f a hh h e as h1 h2 _ ih =>
    have := hk n e h1 f (by rw [h2]; simp [NRec.kids])
    rw [List.length_cons]; omega

theorem Spn.snoc {nodes : Array NEnt} {n h f a hh : Nat} {as : List Nat} (q : Spn nodes n h as) (hr : RowIs nodes h (.app f a hh)) : Spn nodes n f (as ++ [a]) := by
  induction q with
  | nil n => obtain ⟨e, h1, h2⟩ := hr; exact .cons h1 h2 (.nil _)
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih hr)

theorem Spn.uncons {nodes : Array NEnt} {n h a : Nat} {as : List Nat} (q : Spn nodes n h (a :: as)) : ∃ f hh, RowIs nodes n (.app f a hh) ∧ Spn nodes f h as := by
  cases q with
  | cons h1 h2 q => exact ⟨_, _, ⟨_, h1, h2⟩, q⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

theorem NRow.agree {m m' : W → W} {n : W} {r : NRec} (h : NRow C m I nn n r) (hn : n.toNat < 2 ^ 32) (hm : ∀ q : W, q.toNat < 2 ^ 36 → m' q = m q) : NRow C m' I nn n r := by
  have a0 : (n <<< (4 : Nat)).toNat = 16 * n.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have ak : ∀ k : W, k.toNat < 16 → (n <<< (4 : Nat) + k).toNat = 16 * n.toNat + k.toNat := fun k hk => by rw [BitVec.toNat_add, a0]; omega
  have e0 : ld32 C m' (n <<< (4 : Nat)) = ld32 C m (n <<< (4 : Nat)) := Memo.ld32_congr (by omega) (hm _ (by have := Memo.align8_toNat (n <<< (4 : Nat)); omega))
  have e4 : ld32 C m' (n <<< (4 : Nat) + 4) = ld32 C m (n <<< (4 : Nat) + 4) := by
    have := ak 4 (by decide); have f : (4 : W).toNat = 4 := rfl
    exact Memo.ld32_congr (by omega) (hm _ (by have := Memo.align8_toNat (n <<< (4 : Nat) + 4); omega))
  have e8 : ld32 C m' (n <<< (4 : Nat) + 8) = ld32 C m (n <<< (4 : Nat) + 8) := by
    have := ak 8 (by decide); have f : (8 : W).toNat = 8 := rfl
    exact Memo.ld32_congr (by omega) (hm _ (by have := Memo.align8_toNat (n <<< (4 : Nat) + 8); omega))
  have e12 : ld8 C m' (n <<< (4 : Nat) + 12) = ld8 C m (n <<< (4 : Nat) + 12) := by
    have := ak 12 (by decide); have f : (12 : W).toNat = 12 := rfl
    exact ld8_congr (hm _ (by have := Memo.align8_toNat (n <<< (4 : Nat) + 12); omega))
  cases r <;> simp only [NRow] at h ⊢ <;> simp only [e0, e4, e8, e12] <;> exact h

/-- **The words of a node**, with its kind as the tests see it. -/
theorem node_kind (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) {m : W → W} (hm : ∀ q : W, q.toNat < 2 ^ 37 → m q = s.mem q) :
    ∃ t r, ld8 C m (I.N a <<< (4 : Nat) + 12) = some t ∧ RowIs fs.nodes a r ∧ NRow C m I nn (I.N a) r ∧ (∀ m ∈ r.kids, m < a) ∧ absN fs.atoms fs.nodes a = absNRow fs.atoms (absN fs.atoms fs.nodes) r ∧
      (t = 4 ↔ ∃ f x hd, r = .app f x hd) ∧ (t = 1 ↔ ∃ i, r = .bvar i) ∧ (t = 5 ↔ ∃ ty b, r = .lam ty b) := by
  obtain ⟨r, h1, h2, h3, h4⟩ : ∃ r, NRow C m I nn (I.N a) r ∧ absN fs.atoms fs.nodes a = absNRow fs.atoms (absN fs.atoms fs.nodes) r ∧ (∀ m ∈ r.kids, m < a) ∧ RowIs fs.nodes a r := by
    obtain ⟨r, h1, h2, h3, -, h4⟩ := h.nodeR ha
    exact ⟨r, h1.agree (h.N32 (by rw [← h.nsz.1]; exact ha)) fun q hq => hm q (by omega), h2, h3, h4⟩
  have key : ∃ t, ld8 C m (I.N a <<< (4 : Nat) + 12) = some t ∧ (t = 4 ↔ ∃ f x hd, r = .app f x hd) ∧ (t = 1 ↔ ∃ i, r = .bvar i) ∧ (t = 5 ↔ ∃ ty b, r = .lam ty b) := by
    cases r <;> simp only [NRow] at h1
    case lit k x =>
      have e : (nw (k + 6)).toNat = k + 6 := nw_toNat (by omega)
      refine ⟨_, h1.1, ⟨fun q => ?_, by rintro ⟨_, _, _, q⟩; exact nomatch q⟩, ⟨fun q => ?_, by rintro ⟨_, q⟩; exact nomatch q⟩, ⟨fun q => ?_, by rintro ⟨_, _, q⟩; exact nomatch q⟩⟩ <;>
        have q := congrArg BitVec.toNat q <;> rw [e] at q
      · have : (4 : W).toNat = 4 := rfl
        omega
      · have : (1 : W).toNat = 1 := rfl
        omega
      · have : (5 : W).toNat = 5 := rfl
        omega
    all_goals exact ⟨_, h1.1, by simp, by simp, by simp⟩
  obtain ⟨t, t1, t2⟩ := key
  exact ⟨t, r, t1, h4, h1, h3, h2, t2⟩

/-- What `m_branch` says. -/
def BranchR (fs : State) (body rp nf : Nat) (w : W) : Prop := w = 0 ∨ ∃ pos nr, BranchP fs.nodes body rp nf pos nr ∧ w = nw (pos + 65536 * nr)

/-- **`m_branch`.** -/
theorem branch_wp {s0 : St σ} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s0 I fs) (hm0 : ∀ q : W, q.toNat < 2 ^ 37 → s.mem q = s0.mem q) {rl : W} {rp nf body : Nat} (hb : ld32 C s.mem (104152956928 + rl <<< (5 : Nat) + 8) = some (I.N body)) (hbs : body < fs.nodes.size)
    (hn : ld32 C s.mem (104152956928 + rl <<< (5 : Nat) + 4) = some (nw nf)) (hnf : nf < 2 ^ 32) (hrp : rp < 2 ^ 32) :
    wp (Nm.l_m_branch C rl (nw rp)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ BranchR fs body rp nf w) X s := by
  have hk : ∀ (n : Nat) (e : NEnt), fs.nodes[n]? = some e → ∀ m ∈ e.row.kids, m < n := h.wf.nodes.kids
  obtain ⟨hsz1, hsz2⟩ := h.nsz
  unfold Nm.l_m_branch
  show wp (Nm.s_m_branch C _ _).1 _ _ _
  dsimp only [Nm.s_m_branch]
  have no : ∀ s1 : St σ, s1.mem = s.mem → s1.ffi = s.ffi → (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ BranchR fs body rp nf w) (0 : W) s1 := fun s1 e1 e2 => ⟨e1, e2, .inl rfl⟩
  refine wp_ev (by exact hb) (wp_ev (by exact hn) (wp_ite (fun _ => wp_pure (no s rfl rfl)) fun q0 => ?_))
  have q0 : rp + nf ≤ 65535 := by
    have q0 : ¬ (65535 : W) < nw rp + nw nf := q0
    rw [BitVec.lt_def, BitVec.toNat_add, nw_toNat hnf, nw_toNat hrp, show (65535 : W).toNat = 65535 from rfl] at q0; omega
  have eA : nw rp + nw nf = nw (rp + nf) := (BitVec.ofNat_add _ _).symm
  have wa1 : ∀ k : Nat, nw k + 1 = nw (k + 1) := fun k => (BitVec.ofNat_add _ _).symm
  refine wp_retS (wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ h1 as, ys = [nw as.length, I.N h1, nw nf, I.N body, rl, nw rp] ∧ Spn fs.nodes body h1 as ∧ h1 < fs.nodes.size) ?_ ?_)
  · -- the head
    refine wp_while (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ h1 as, ys = [nw as.length, I.N h1, nw nf, I.N body, rl, nw rp] ∧ Spn fs.nodes body h1 as ∧ h1 < fs.nodes.size) ?_
      ⟨rfl, rfl, body, [], rfl, .nil _, hbs⟩
    rintro ys s1 ⟨e1, e2, h1, as, rfl, hS, hh⟩
    obtain ⟨t, r, t1, hri, hrw, hkd, -, t4, -⟩ := node_kind h hh hm0
    refine ⟨if t = 4 then 1 else 0, by show (ld8 C s1.mem (I.N h1 <<< (4 : Nat) + 12)).bind _ = _; rw [e1, t1]; rfl, fun _ => ⟨e1, e2, h1, as, rfl, hS, hh⟩, fun q => ?_⟩
    have q : t = 4 := Classical.byContradiction fun c => q (ite_eq_right c)
    obtain ⟨f, x, hd, rfl⟩ := t4.mp q
    obtain ⟨-, w1, -⟩ := hrw
    have hf : f < h1 := hkd f (by simp [NRec.kids])
    refine wp_ev (a := I.N f) (by show ld32 C s1.mem _ = _; rw [e1]; exact w1) (wp_pure ⟨e1, e2, f, as ++ [x], ?_, hS.snoc hri, Nat.lt_trans hf hh⟩)
    show [nw as.length + 1, I.N f, nw nf, I.N body, rl, nw rp] = _
    rw [wa1, List.length_append]; rfl
  rintro ys s1 ⟨e1, e2, h1, as, rfl, hS, hh⟩
  have hlen := hS.le hk
  refine wp_ite (fun _ => wp_pure (no s1 e1 e2)) fun q1 => ?_
  have q1 : nf ≤ as.length := by
    have q1 : ¬ nw as.length < nw nf := q1
    rw [BitVec.lt_def, nw_toNat hnf, nw_toNat (by omega)] at q1; omega
  have eS : nw as.length - nw nf = nw (as.length - nf) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), nw_toNat (by omega)]; omega
  refine wp_ite (fun _ => wp_pure (no s1 e1 e2)) fun q2 => ?_
  have q2 : as.length - nf ≤ 60 := by
    have q2 : ¬ (60 : W) < nw as.length - nw nf := q2
    rw [eS, BitVec.lt_def, nw_toNat (by omega), show (60 : W).toNat = 60 from rfl] at q2; omega
  have hdrop : ∀ {b1 i : Nat}, Spn fs.nodes b1 h1 (as.drop i) → (hi : i < as.length) → ∃ f hh, RowIs fs.nodes b1 (.app f as[i] hh) ∧ Spn fs.nodes f h1 (as.drop (i + 1)) := fun {b1 i} q hi => by
    rw [List.drop_eq_getElem_cons hi] at q; exact q.uncons
  obtain ⟨nr, hnr⟩ : ∃ nr, as.length = nr + nf := ⟨as.length - nf, by omega⟩
  -- a step to the function part
  have step : ∀ {b1 i : Nat}, b1 < fs.nodes.size → Spn fs.nodes b1 h1 (as.drop i) → (hi : i < as.length) → ∃ f, ld32 C s.mem (I.N b1 <<< (4 : Nat)) = some (I.N f) ∧ ld32 C s.mem (I.N b1 <<< (4 : Nat) + 4) = some (I.N as[i]) ∧
      as[i] < fs.nodes.size ∧ f < fs.nodes.size ∧ Spn fs.nodes f h1 (as.drop (i + 1)) := fun {b1 i} hb1 q hi => by
    obtain ⟨f, hh', g1, g2⟩ := hdrop q hi
    obtain ⟨t, r, -, hri, hrw, hkd, -⟩ := node_kind h hb1 hm0
    obtain rfl := hri.det g1
    obtain ⟨-, w1, w2, -⟩ := hrw
    exact ⟨f, w1, w2, Nat.lt_trans (hkd _ (by simp [NRec.kids])) hb1, Nat.lt_trans (hkd _ (by simp [NRec.kids])) hb1, g2⟩
  have eR : nw as.length - nw nf = nw nr := by rw [eS]; congr 1; omega
  refine wp_popS (wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ b1, ys = [nw nr, nw nr, nw as.length, I.N h1, nw nf, I.N b1, rl, nw rp] ∧ Spn fs.nodes b1 h1 (as.drop nr) ∧ b1 < fs.nodes.size) ?_ ?_)
  · -- the recursive calls
    refine wp_while (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ b1 i, ys = [nw i, nw nr, nw as.length, I.N h1, nw nf, I.N b1, rl, nw rp] ∧ i ≤ nr ∧ Spn fs.nodes b1 h1 (as.drop i) ∧ b1 < fs.nodes.size) ?_
      ⟨e1, e2, body, 0, by show [0, nw as.length - nw nf, _, _, _, _, _, _] = _; rw [eR]; rfl, Nat.zero_le _, hS, hbs⟩
    rintro ys s1 ⟨e1, e2, b1, i, rfl, hi, hS1, hb1⟩
    refine ⟨if nw i ≠ nw nr then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have q : nw i = nw nr := Classical.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      obtain rfl : i = nr := nw_inj (by omega) (by omega) q
      exact ⟨e1, e2, b1, rfl, hS1, hb1⟩
    · have q : i ≠ nr := fun c => q (by rw [c]; exact ite_eq_right fun f => f rfl)
      obtain ⟨f, w1, -, -, hf, hS2⟩ := step hb1 hS1 (by omega)
      refine wp_ev (a := I.N f) (by show ld32 C s1.mem _ = _; rw [e1]; exact w1) (wp_pure ⟨e1, e2, f, i + 1, ?_, by omega, hS2, hf⟩)
      show [nw i + 1, nw nr, nw as.length, I.N h1, nw nf, I.N f, rl, nw rp] = _
      rw [wa1]
  rintro ys s1 ⟨e1, e2, b1, rfl, hS1, hb1⟩
  refine wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ys = [nw nf, nw nr, nw as.length, I.N h1, nw nf, I.N h1, rl, nw rp] ∧ ∀ (i : Nat) a, as[nr + i]? = some a → RowIs fs.nodes a (.bvar i)) ?_ ?_
  · -- the fields
    refine wp_while (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ b1 i, ys = [nw i, nw nr, nw as.length, I.N h1, nw nf, I.N b1, rl, nw rp] ∧ i ≤ nf ∧ Spn fs.nodes b1 h1 (as.drop (nr + i)) ∧ b1 < fs.nodes.size ∧
      ∀ (j : Nat) a, j < i → as[nr + j]? = some a → RowIs fs.nodes a (.bvar j)) ?_ ⟨e1, e2, b1, 0, rfl, Nat.zero_le _, hS1, hb1, fun j a q => absurd q (Nat.not_lt_zero _)⟩
    rintro ys s1 ⟨e1, e2, b1, i, rfl, hi, hS1, hb1, hv⟩
    refine ⟨if nw i ≠ nw nf then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have q : nw i = nw nf := Classical.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      obtain rfl : i = nf := nw_inj (by omega) (by omega) q
      rw [List.drop_eq_nil_of_le (by omega)] at hS1
      cases hS1
      exact ⟨e1, e2, rfl, fun j a q => hv j a (by have := (List.getElem?_eq_some_iff.mp q).1; omega) q⟩
    · have q : i ≠ nf := fun c => q (by rw [c]; exact ite_eq_right fun f => f rfl)
      have hil : nr + i < as.length := by omega
      obtain ⟨f, w1, w2, ha, hf, hS2⟩ := step hb1 hS1 hil
      obtain ⟨t, r, t1, hri, hrw, -, -, -, t4, -⟩ := node_kind h ha hm0
      refine wp_ev (a := I.N as[nr + i]) (by show ld32 C s1.mem _ = _; rw [e1]; exact w2) (wp_ev (a := t) (by show ld8 C s1.mem _ = _; rw [e1]; exact t1) (wp_ite (fun _ => wp_pure (no s1.dec e1 e2)) fun q3 => ?_))
      obtain ⟨j, rfl⟩ := t4.mp (Classical.byContradiction q3)
      obtain ⟨-, w3, hj⟩ := hrw
      refine wp_ev (a := nw j) (by show ld32 C s1.mem _ = _; rw [e1]; exact w3) (wp_ite (fun _ => wp_pure (no s1.dec e1 e2)) fun q4 => ?_)
      obtain rfl : j = i := nw_inj hj (by omega) (Classical.byContradiction q4)
      refine wp_ev (a := I.N f) (by show ld32 C s1.mem _ = _; rw [e1]; exact w1) (wp_pure ⟨e1, e2, f, j + 1, ?_, by omega, hS2, hf, fun k a hk hka => ?_⟩)
      · show [nw j + 1, nw nr, nw as.length, I.N h1, nw nf, I.N f, rl, nw rp] = _
        rw [wa1]
      · by_cases c : k < j
        · exact hv k a c hka
        · obtain rfl : k = j := by omega
          rw [List.getElem?_eq_getElem hil] at hka
          obtain rfl := Option.some.inj hka
          exact hri
  rintro ys s1 ⟨e1, e2, rfl, hv⟩
  obtain ⟨t, r, t1, hri, hrw, -, -, -, t4, -⟩ := node_kind h hh hm0
  refine wp_ev (a := t) (by show ld8 C s1.mem _ = _; rw [e1]; exact t1) (wp_ite (fun _ => wp_pure (no s1 e1 e2)) fun q3 => ?_)
  obtain ⟨v, rfl⟩ := t4.mp (Classical.byContradiction q3)
  obtain ⟨-, w3, hj⟩ := hrw
  refine wp_ev (a := nw v) (by show ld32 C s1.mem _ = _; rw [e1]; exact w3) (wp_ite (fun _ => wp_pure (no s1 e1 e2)) fun q4 => wp_ite (fun _ => wp_pure (no s1 e1 e2)) fun q5 => wp_pure ⟨e1, e2, .inr ⟨rp + nf - v, nr, ?_, ?_⟩⟩)
  all_goals
    have q4 : nf ≤ v := by
      have q4 : ¬ nw v < nw nf := q4
      rw [BitVec.lt_def, nw_toNat hnf, nw_toNat hj] at q4; omega
    have q5 : v < rp + nf := by
      have q5 : ¬ (nw rp + nw nf).toNat ≤ (nw v).toNat := q5
      rw [eA, nw_toNat (by omega), nw_toNat hj] at q5; omega
  · exact ⟨h1, v, as.take nr, as.drop nr, by rw [List.take_append_drop]; exact hS, by rw [List.length_take]; omega, by omega, by rw [List.length_drop]; omega,
      fun i b q => hv i b (by rw [List.getElem?_drop] at q; exact q), hri, q4, q5, by omega, rfl⟩
  · show nw rp + nw nf - nw v ||| nw nr <<< (16 : Nat) = _
    apply BitVec.eq_of_toNat_eq
    rw [eA, BitVec.toNat_or, BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat hj, nw_toNat (n := rp + nf) (by omega), nw_toNat (n := nr) (by omega), nw_toNat (n := rp + nf - v + 65536 * nr) (by omega),
      show (2 ^ 64 - v + (rp + nf)) % 2 ^ 64 = rp + nf - v by omega, show nr * 2 ^ 16 % 2 ^ 64 = 2 ^ 16 * nr by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega

/-- A row of a rule changes, and says what the constants say. -/
theorem MW.rcPut {p : MSt} {mp : Nat} {ep sh : W} {m m' : W → W} (h : MW C p mp ep sh m I fs) (hwf : fs.WF) {j : Nat} (hj : j < 1024) (hm : ∀ q : W, ¬ (272730554368 + 32 * j ≤ q.toNat ∧ q.toNat < 272730554368 + 32 * j + 32) → m' q = m q)
    (ho : ∃ key, ld64 C m' (mrA j 0) = some key ∧ (key = 0 ∨ ∃ n cj body rp nf cnp nl br, n < 2 ^ 27 ∧ cj < 2 ^ 27 ∧ key = BitVec.ofNat 64 (n * 2 ^ 32 + cj) ∧
      ld32 C m' (mrA j 8) = some (I.N body) ∧ ld32 C m' (mrA j 12) = some (nw rp) ∧ ld32 C m' (mrA j 16) = some (nw nf) ∧ ld32 C m' (mrA j 20) = some (nw cnp) ∧
      ld32 C m' (mrA j 24) = some (nw nl) ∧ ld32 C m' (mrA j 28) = some br ∧ rp + nf ≤ 2 ^ 16 ∧ cnp < 2 ^ 32 ∧ nl < 2 ^ 32 ∧ RuleP fs n cj body rp nf cnp nl br)) : MW C p mp ep sh m' I fs := by
  have hhi := h.hi
  have r1 : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 272730554368 + 32 * j → m' q = m q := fun q a b => hm q (by omega)
  have r2 : ∀ q : W, 272730554368 + 32 * j + 32 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q a b => hm q (by omega)
  have g : ∀ c, (c = MEPc ∨ c = MDc ∨ c = MSHc ∨ c = MTNc) → ld64 C m' c = ld64 C m c := fun c hc => by
    have e1 : MEPc.toNat = 68719479304 := rfl
    have e2 : MDc.toNat = 68719479312 := rfl
    have e3 : MSHc.toNat = 68719479408 := rfl
    have e4 : MTNc.toNat = 68719479416 := rfl
    unfold ld64; rw [hm c ?_]
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  have vc : ∀ k, k < 2 ^ 19 → ld64 C m' (vcA k) = ld64 C m (vcA k) := fun k hk => mr64 r1 (by omega) (by omega) (by omega)
  refine ⟨⟨fun c hc => by rw [show ld8 C m' (otA c) = _ from mr8 r1 (by omega) (by omega) (by omega) (by omega)]; exact h.fix.ot c hc, fun k hk => ?_, ?_, h.fix.sp.mono (fun k hk => mr32 r1 (by omega) (by omega) (by omega) (by omega) (by omega)) (fun k hk => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) fun _ _ h1 h2 h3 => h.fix.lt h1 h2 h3⟩,
    (g _ (.inl rfl)).trans h.epc, (g _ (.inr (.inr (.inl rfl)))).trans h.shc, (g _ (.inr (.inl rfl))).trans h.mdc, h.ep0, h.ep1, h.ep2, h.shv,
    h.old.congr (fun k hk => mr64 r1 (by omega) (by omega) (by omega)) (fun k hk => mr64 r1 (by omega) (by omega) (by omega)) vc,
    h.lo, h.hi, h.obj.mono (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl fs) hwf fun i k hk => mr32 r1 (by omega) (by omega) (by omega) (by omega) (by omega),
    h.dyn.mono (MSt.Le.refl _) (fun _ _ => rfl) (fun _ _ => rfl) (.refl fs) hwf (fun k hk => mr64 r1 (by omega) (by omega) (by omega)) (fun k hk => mr64 r1 (by omega) (by omega) (by omega)) vc⟩
  · by_cases c : k = j
    · subst c; exact ho
    · have e64 : ld64 C m' (mrA k 0) = ld64 C m (mrA k 0) := by unfold ld64; rw [hm _ (by rw [mrA_nat hk (by omega)]; omega)]
      have e32 : ∀ d, 8 ≤ d → d < 32 → d % 4 = 0 → ld32 C m' (mrA k d) = ld32 C m (mrA k d) := fun d d1 d2 d3 =>
        Memo.ld32_congr (by rw [mrA_nat hk d2]; omega) (hm _ (by have := Memo.align8_toNat (mrA k d); rw [mrA_nat hk d2] at this; omega))
      rw [e64, e32 8 (by omega) (by omega) (by omega), e32 12 (by omega) (by omega) (by omega), e32 16 (by omega) (by omega) (by omega), e32 20 (by omega) (by omega) (by omega), e32 24 (by omega) (by omega) (by omega),
        e32 28 (by omega) (by omega) (by omega)]
      exact h.fix.rc k hk
  · obtain ⟨top, h1, h2, h0, h3⟩ := h.fix.tl
    refine ⟨top, (g _ (.inr (.inr (.inr rfl)))).trans h1, h2, h0, fun k hk => ?_⟩
    obtain ⟨w, a1, a2⟩ := h3 k hk
    refine ⟨w, by rw [show ld32 C m' (tiA k) = _ from mr32 r1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact a1, a2.imp_right ?_⟩
    rintro ⟨n, b1, b2, b3⟩
    exact ⟨n, b1, b2, b3.mono (.refl fs) hwf (fun _ _ => rfl) (Nat.le_refl _) (fun j hj => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)) b1⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.branch_wp
