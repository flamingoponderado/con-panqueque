import ConPanqueque.Lift.Trial.McIota
import ConPanqueque.Lift.Trial.McClose

/-!
# Trial: `m_cases`

Does every rule of a recursor only select its branch in an application?
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- What `m_cases` says of the recursor `c` with the arguments `as`. -/
def CasesOK (fs : State) (c : Nat) (as : List Nat) : Prop := (fs.ct c).rp ≤ (fs.ct c).mi ∧ (∀ re ∈ (fs.ct c).rules, re.body < fs.nodes.size) ∧
  ∀ re ∈ (fs.ct c).rules, ∀ pos nr, BranchP fs.nodes re.body (fs.ct c).rp re.nfields pos nr → 0 < nr →
    ∃ a b, as[as.length - pos]? = some a ∧ LamN fs.nodes (re.nfields + nr) a b ∧ ∀ i, i < nr → uses (absN fs.atoms fs.nodes b) i = false

/-- The low bits of a word. -/
theorem mlow_bits {M : W} {k : Nat} (hk : k < 63) (h : M &&& ((1 : W) <<< k - 1) = 0) {i : Nat} (hi : i < k) : M >>> i &&& 1 = 0 := by
  have hM := M.isLt
  have h2 : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
  have e1 : ((1 : W) <<< k).toNat = 2 ^ k := by rw [BitVec.toNat_shiftLeft, show (1 : W).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have e2 : ((1 : W) <<< k - 1).toNat = 2 ^ k - 1 := by rw [BitVec.toNat_sub, e1, show (1 : W).toNat = 1 from rfl]; omega
  have q := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, e2, Nat.and_two_pow_sub_one_eq_mod] at q
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight]
  have t := Nat.testBit_mod_two_pow M.toNat k i
  have q : M.toNat % 2 ^ k = 0 := q
  rw [q, Nat.zero_testBit, decide_eq_true hi, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq] at t
  have t := of_decide_eq_false t.symm
  rw [Nat.shiftRight_eq_div_pow]
  show M.toNat / 2 ^ i % 2 ^ 1 = 0
  omega

set_option maxRecDepth 8000 in
/-- **`m_cases`.** -/
theorem cases_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {c n hd : Nat} {as : List Nat} (hc : c < 2 ^ 27) (hk : (fs.ct c).kind = 6)
    (hS : Spn fs.nodes n hd as) (hn : n < fs.nodes.size) (hal : ∀ a ∈ as, a < fs.nodes.size) (hmi : (fs.ct c).mi < as.length) :
    wp (Nm.l_m_cases C (nw c) (I.N n) (nw as.length)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ∨ CasesOK fs c as)) X s := by
  have hkd : ∀ (n : Nat) (e : NEnt), fs.nodes[n]? = some e → ∀ m ∈ e.row.kids, m < n := h.wf.nodes.kids
  obtain ⟨hsz1, hsz2⟩ := h.nsz
  have hlen := hS.le hkd
  have h32 : as.length < 2 ^ 32 := by omega
  obtain ⟨wn, n1, qn⟩ := H.ct ty _ _ _ _ h.tab c hc
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := qn.recu hk
  generalize hrs : (fs.ct c).rules = rs at r3 r7 r8
  generalize hrl : Rl c = rl at r3 r6 r8
  have no : ∀ s1 : St σ, s1.mem = s.mem → s1.ffi = s.ffi → (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (w = 0 ∨ CasesOK fs c as)) (0 : W) s1 := fun s1 e1 e2 => ⟨e1, e2, .inl rfl⟩
  have wa1 : ∀ k : Nat, nw k + 1 = nw (k + 1) := fun k => (BitVec.ofNat_add _ _).symm
  have ws1 : ∀ k : Nat, nw (k + 1) - 1 = nw k := fun k => by rw [← wa1, BitVec.add_sub_cancel]
  unfold Nm.l_m_cases
  show wp (Nm.s_m_cases C _ _ _).1 _ _ _
  dsimp only [Nm.s_m_cases]
  refine wp_ev (by exact n1) (wp_ev (by exact r6) (wp_ev (by exact n1) (wp_ev (by exact r7) (wp_ite (fun _ => wp_pure (no s rfl rfl)) fun _ => ?_))))
  refine wp_ev (by exact n1) (wp_ev (by exact r4) (wp_ev (by exact n1) (wp_ev (by exact r5) (wp_ite (fun _ => wp_pure (no s rfl rfl)) fun _ => ?_))))
  let Good : RuleEnt → Prop := fun re => ∀ pos nr, BranchP fs.nodes re.body (fs.ct c).rp re.nfields pos nr → 0 < nr →
    ∃ a b, as[as.length - pos]? = some a ∧ LamN fs.nodes (re.nfields + nr) a b ∧ ∀ i, i < nr → uses (absN fs.atoms fs.nodes b) i = false
  refine wp_retS (wp_seqS (wp_while (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ k, ys = [rl + nw rs.length, rl + nw k, nw c, I.N n, nw as.length] ∧ k ≤ rs.length ∧ ∀ i re, i < k → rs[i]? = some re → Good re) ?_
    ⟨rfl, rfl, 0, by rw [show rl + nw 0 = rl from BitVec.add_zero _], Nat.zero_le _, fun i re q => absurd q (Nat.not_lt_zero _)⟩))
  rintro ys s1 ⟨e1, e2, k, rfl, hkl, hg⟩
  refine ⟨if rl + nw k ≠ rl + nw rs.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have q : rl + nw k = rl + nw rs.length := Classical.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    obtain rfl : k = rs.length := nw_inj (by omega) (by omega) ((BitVec.add_right_inj _).mp q)
    refine wp_pure ⟨e1, e2, .inr ⟨r2, fun re hre => ?_, fun re hre => ?_⟩⟩ <;> rw [hrs] at hre <;> obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hre
    · rw [hsz1]; exact (r8 i _ (List.getElem?_eq_getElem hi)).1.bodyLt
    · exact hg i _ hi (List.getElem?_eq_getElem hi)
  have hkl : k < rs.length := Nat.lt_of_le_of_ne hkl fun e => q (ite_eq_right fun f => f (by rw [e]))
  clear q
  have hre : rs[k]? = some rs[k] := List.getElem?_eq_getElem hkl
  obtain ⟨row, -⟩ := r8 k _ hre
  generalize rs[k] = re at hre row
  have row : RuleRow C s.mem I nn (rl + nw k) re := row
  have hnf := row.nfLt
  have hbody : re.body < fs.nodes.size := by rw [hsz1]; exact row.bodyLt
  refine wp_ev (a := wn) (by show ld32 C s1.mem _ = _; rw [e1]; exact n1) (wp_ev (a := nw (fs.ct c).rp) (by show ld32 C s1.mem _ = _; rw [e1]; exact r5) ?_)
  refine wp_call ((branch_wp (s := s1.dec.dec) h (fun q _ => congrFun e1 q) (rl := rl + nw k) (body := re.body) (nf := re.nfields) (by show ld32 C s1.mem _ = _; rw [e1]; exact row.body) hbody
    (by show ld32 C s1.mem _ = _; rw [e1]; exact row.nf) hnf (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨g1, g2, hB⟩
  have g1 : s2.mem = s.mem := g1.trans e1
  have g2 : s2.ffi = s.ffi := g2.trans e2
  refine wp_ite (fun _ => wp_pure (no s2 g1 g2)) fun q1 => ?_
  obtain ⟨pos, nr, hBr, rfl⟩ := hB.resolve_left q1
  clear q1
  obtain ⟨-, v, xs, bs, -, -, b3, b4, -, -, b7, b8, b9, b10⟩ := id hBr
  have ew : (nw (pos + 65536 * nr) : W).toNat = pos + 65536 * nr := nw_toNat (by omega)
  have eh : (nw (pos + 65536 * nr) : W) >>> (16 : Nat) = nw nr := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, ew, nw_toNat (by omega), Nat.shiftRight_eq_div_pow]; omega
  have el : (nw (pos + 65536 * nr) : W) &&& 65535 = nw pos := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, ew, show (65535 : W).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega)]; omega
  have ek : nw as.length - nw pos = nw (as.length - pos) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nw_toNat h32, nw_toNat (by omega), nw_toNat (by omega)]; omega
  generalize nw (pos + 65536 * nr) = ww at eh el
  refine wp_popS (wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ Good re ∧ ∃ x y, ys = [x, y, rl + nw rs.length, rl + nw k, nw c, I.N n, nw as.length]) ?_ ?_)
  rotate_left
  · rintro ys s3 ⟨g1, g2, hG, x, y, rfl⟩
    refine wp_pure ⟨g1, g2, k + 1, ?_, hkl, fun i re' hi hr => ?_⟩
    · show [_, rl + nw k + 1, _, _, _] = _
      rw [BitVec.add_assoc, wa1]
    · by_cases c : i < k
      · exact hg i re' c hr
      · obtain rfl : i = k := by omega
        rw [hre] at hr; obtain rfl := Option.some.inj hr; exact hG
  refine wp_ite (fun q => ?_) fun q => ?_
  · refine wp_pure ⟨g1, g2, fun pos' nr' hB' h0 => ?_, _, _, rfl⟩
    rw [eh] at q
    obtain rfl : nr = 0 := nw_inj (by omega) (by decide) q
    obtain ⟨-, e⟩ := hBr.det hB'
    omega
  have hnr : 0 < nr := Nat.pos_of_ne_zero fun c => q (by rw [eh, c]; rfl)
  clear q
  have hp : as.length - pos < as.length := by omega
  refine wp_popS (wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ n1, ys = [0, I.N n1, nw nr, ww, rl + nw rs.length, rl + nw k, nw c, I.N n, nw as.length] ∧ Spn fs.nodes n1 hd (as.drop (as.length - pos)) ∧ n1 < fs.nodes.size) ?_ ?_)
  · -- the argument
    refine wp_while (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ n1 j, ys = [nw j, I.N n1, nw nr, ww, rl + nw rs.length, rl + nw k, nw c, I.N n, nw as.length] ∧ j ≤ as.length - pos ∧
      Spn fs.nodes n1 hd (as.drop (as.length - pos - j)) ∧ n1 < fs.nodes.size) ?_ ⟨g1, g2, n, as.length - pos, by
        show [nw as.length - (ww &&& 65535), I.N n, ww >>> (16 : Nat), ww, _, _, _, _, _] = _
        rw [el, ek, eh], Nat.le_refl _, by rw [Nat.sub_self]; exact hS, hn⟩
    rintro ys s3 ⟨g1, g2, n1, j, rfl, hj, hS1, hn1⟩
    refine ⟨nw j, rfl, fun q => ?_, fun q => ?_⟩
    · obtain rfl : j = 0 := nw_inj (by omega) (by decide) q
      exact ⟨g1, g2, n1, rfl, hS1, hn1⟩
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun c => q (by rw [c]; rfl); omega⟩
      rw [List.drop_eq_getElem_cons (by omega)] at hS1
      obtain ⟨f, hh', a1, a2⟩ := hS1.uncons
      obtain ⟨t, r, -, hri, hrw, hkd', -⟩ := node_kind h hn1 (m := s.mem) fun _ _ => rfl
      obtain rfl := hri.det a1
      obtain ⟨-, w1, -⟩ := hrw
      refine wp_ev (a := I.N f) (by show ld32 C s3.mem _ = _; rw [g1]; exact w1) (wp_pure ⟨g1, g2, f, j, ?_, by omega, ?_, Nat.lt_trans (hkd' _ (by simp [NRec.kids])) hn1⟩)
      · show [nw (j + 1) - 1, _, _, _, _, _, _, _, _] = _; rw [ws1]
      · rw [show as.length - pos - j = as.length - pos - (j + 1) + 1 by omega]; exact a2
  rintro ys s3 ⟨g1, g2, n1, rfl, hS1, hn1⟩
  rw [List.drop_eq_getElem_cons hp] at hS1
  obtain ⟨f, hh', a1, -⟩ := hS1.uncons
  have hae : as[as.length - pos]? = some as[as.length - pos] := List.getElem?_eq_getElem hp
  generalize as[as.length - pos] = a at a1 hae
  have ha : a < fs.nodes.size := hal a (List.mem_of_getElem? hae)
  obtain ⟨t, r, -, hri, hrw, -⟩ := node_kind h hn1 (m := s.mem) fun _ _ => rfl
  obtain rfl := hri.det a1
  obtain ⟨-, -, w2, -⟩ := hrw
  refine wp_ev (a := I.N a) (by show ld32 C s3.mem _ = _; rw [g1]; exact w2) (wp_ev (a := nw re.nfields) (by show ld32 C s3.mem _ = _; rw [g1]; exact row.nf) ?_)
  refine wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ b1, ys = [0, I.N b1, nw nr, ww, rl + nw rs.length, rl + nw k, nw c, I.N n, nw as.length] ∧ LamN fs.nodes (re.nfields + nr) a b1 ∧ b1 < fs.nodes.size) ?_ ?_
  · -- its lambdas
    refine wp_while (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ b1 j, ys = [nw j, I.N b1, nw nr, ww, rl + nw rs.length, rl + nw k, nw c, I.N n, nw as.length] ∧ j ≤ re.nfields + nr ∧
      (∀ b2, LamN fs.nodes j b1 b2 → LamN fs.nodes (re.nfields + nr) a b2) ∧ b1 < fs.nodes.size) ?_ ⟨g1, g2, a, re.nfields + nr, by
        show [nw re.nfields + nw nr, _, _, _, _, _, _, _, _] = _
        rw [show nw re.nfields + nw nr = nw (re.nfields + nr) from (BitVec.ofNat_add _ _).symm], Nat.le_refl _, fun _ q => q, ha⟩
    rintro ys s4 ⟨g1, g2, b1, j, rfl, hj, hL, hb1⟩
    refine ⟨nw j, rfl, fun q => ?_, fun q => ?_⟩
    · obtain rfl : j = 0 := nw_inj (by omega) (by decide) q
      exact ⟨g1, g2, b1, rfl, hL _ (.nil _), hb1⟩
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun c => q (by rw [c]; rfl); omega⟩
      obtain ⟨t, r, t1, hri, hrw, hkd', -, -, -, t5⟩ := node_kind h hb1 (m := s.mem) fun _ _ => rfl
      refine wp_ev (a := t) (by show ld8 C s4.mem _ = _; rw [g1]; exact t1) (wp_ite (fun _ => wp_pure (no s4.dec g1 g2)) fun q5 => ?_)
      obtain ⟨tt, b2, rfl⟩ := t5.mp (Classical.byContradiction q5)
      obtain ⟨-, -, w2, -⟩ := hrw
      refine wp_ev (a := I.N b2) (by show ld32 C s4.mem _ = _; rw [g1]; exact w2) (wp_pure ⟨g1, g2, b2, j, ?_, by omega, fun b3 q => hL b3 (.cons hri q), Nat.lt_trans (hkd' _ (by simp [NRec.kids])) hb1⟩)
      show [nw (j + 1) - 1, _, _, _, _, _, _, _, _] = _; rw [ws1]
  rintro ys s4 ⟨g1, g2, b1, rfl, hL, hb1⟩
  obtain ⟨w, M, m1, hM, m2⟩ := h.maskW hb1
  refine wp_ev (a := w) (by show ld32 C s4.mem _ = _; rw [g1]; exact m1) (wp_popS (wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ys = [M, 0, I.N b1, nw nr, ww, rl + nw rs.length, rl + nw k, nw c, I.N n, nw as.length] ∧ M &&& 9223372036854775808 = 0) ?_ ?_))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have m2 := (m2.resolve_left fun c => c.1 q).2
      exact wp_ev (a := M) (by show ld64 C s4.mem _ = _; rw [g1]; exact m2) (wp_ite (fun q2 => wp_pure ⟨g1, g2, rfl, q2⟩) fun _ => wp_pure (no s4 g1 g2))
    · obtain rfl := (m2.resolve_right fun c => q c.1).2
      refine wp_pure ⟨g1, g2, rfl, top_word.mpr ?_⟩
      have q : ¬ (2147483647 : W).toNat < M.toNat := q
      rw [show (2147483647 : W).toNat = 2147483647 from rfl] at q; omega
  rintro ys s5 ⟨g1, g2, rfl, hov⟩
  have enr : (nw nr : W).toNat = nr := nw_toNat (by omega)
  show wp (if (nw nr).toNat < 64 then if M &&& ((1 : W) <<< (nw nr).toNat - 1) ≠ 0 then _ else _ else _) _ _ _
  rw [enr, ite_eq_left (show nr < 64 by omega)]
  refine wp_ite (fun _ => wp_pure (no s5 g1 g2)) fun q => wp_pure ⟨g1, g2, fun pos' nr' hB' _ => ?_, _, _, rfl⟩
  obtain ⟨rfl, rfl⟩ := hBr.det hB'
  exact ⟨a, b1, hae, hL, fun i hi => ((hM.narrow hov).2 i (by omega)).mp (mlow_bits (by omega) (Classical.byContradiction q) hi)⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cases_wp
