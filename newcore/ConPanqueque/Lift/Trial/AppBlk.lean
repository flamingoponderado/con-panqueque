import ConPanqueque.Lift.Trial.AppStep

/-!
# Trial: the block of `infer_app`

At `b`: the number of arguments of the open telescope, its node, its frame, up to 16 argument words, the origin of the type (16 bytes at `b + 88`), and from `b + 104`
the argument nodes, the last argument first.

**`args_loop_wp`**: the first loop collects the model's `appSpine`.  **`KeepB`**: what a step of the walk leaves of the block.  **`TelB`**: an open telescope in the block.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec NRec K VOK VRec T2 Pend2 nodeRow appSpine)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T T' : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {og b b1 : W} {m : W → W} {φ : HolFfiState σ} {I I1 I2 : IdMap} {fs fs1 fs2 : State} {s s1 s2 : St σ} {ty1 ty2 : Gh}

/-- What a step of the walk leaves as it is: the stack below `b1`, without the 16 bytes at `og`. -/
def KeepB (C : Ctx) (og b1 : W) (m m' : W → W) : Prop :=
  ∀ a : W, a.toNat % 4 = 0 → SSBn ≤ a.toNat → (a.toNat + 4 ≤ og.toNat ∨ og.toNat + 16 ≤ a.toNat ∧ a.toNat + 4 ≤ b1.toNat) → ld32 C m' a = ld32 C m a

theorem KeepB.refl (m : W → W) : KeepB C og b1 m m := fun _ _ _ _ => rfl
theorem KeepB.trans {m1 m2 m3 : W → W} (h : KeepB C og b1 m1 m2) (h' : KeepB C og b1 m2 m3) : KeepB C og b1 m1 m3 := fun a a1 a2 a3 => (h' a a1 a2 a3).trans (h a a1 a2 a3)

theorem EStep.keepB (ho : OgOK og b1) (h : EStep L T nn ty b1 m φ I fs ty1 s1 I1 fs1) : KeepB C og b1 m s1.mem := fun a a1 a2 a3 =>
  h.keep a a2 a1 (by have := ho.hi; omega)

theorem OMid.keepB (h : OMid L T nn ty og b1 m φ I fs ty1 s1 I1 fs1) : KeepB C og b1 m s1.mem := fun a a1 a2 a3 =>
  a3.elim (h.mid.keep a a2 a1) fun q => h.hi a a1 q.1 q.2

/-- A step of the walk under a raised top. -/
theorem EMid.omid (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) (hb : b.toNat ≤ og.toNat) (h' : OMid L T' nn ty1 og b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) :
    EMid L T' nn ty b b1 m φ I fs ty2 s2 I2 fs2 :=
  ⟨h.sf.trans h'.mid.sf, h.ext.trans h'.mid.ext h.grow, h'.mid.nodes.trans h.nodes, h.grow.trans h'.mid.grow, h.le.trans h'.mid.le,
    ⟨h'.mid.gh.1.trans h.gh.1, h'.mid.gh.2.trans h.gh.2⟩, h'.mid.pre, fun a a1 a2 a3 => (h'.mid.keep a a1 a2 (by omega)).trans (h.keep a a1 a2 a3), h.up⟩

theorem EMid.at' (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) (e1 : s2.mem = s1.mem) (e2 : s2.ffi = s1.ffi) : EMid L T nn ty b b1 m φ I fs ty1 s2 I1 fs1 := h.at e1 e2

/-- Words in a part of the stack that is kept. -/
theorem argsAt_congr {m m' : W → W} {p : W} {l : List W} (h : ArgsAt C m p l) (hk : ∀ a : W, a.toNat % 4 = 0 → p.toNat ≤ a.toNat → a.toNat + 4 ≤ p.toNat + 4 * l.length → ld32 C m' a = ld32 C m a) :
    ArgsAt C m' p l :=
  ⟨h.al, h.fits, fun j w hj => by
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    have hf := h.fits
    have hn := slot4_toNat (b := p) (n := l.length) (by omega) (show j ≤ l.length by omega)
    have := h.al
    rw [hk _ (by omega) (by omega) (by omega)]; exact h.rd j w hj⟩

/-- A list with one more word. -/
theorem argsAt_snoc {m m' : W → W} {p w : W} {l : List W} (h : ArgsAt C m p l) (hf : p.toNat + 4 * l.length + 4 < 2 ^ 64) (hw : ld32 C m' (slot4 p l.length) = some w)
    (hk : ∀ a : W, a.toNat % 4 = 0 → a ≠ slot4 p l.length → ld32 C m' a = ld32 C m a) : ArgsAt C m' p (l ++ [w]) := by
  have hal := h.al
  refine ⟨h.al, by rw [List.length_append, List.length_singleton]; omega, fun j x hj => ?_⟩
  have hl := (List.getElem?_eq_some_iff.mp hj).1
  rw [List.length_append, List.length_singleton] at hl
  have hn := slot4_toNat (b := p) (n := l.length) (by omega) (show j ≤ l.length by omega)
  have hn' := slot4_toNat (b := p) (n := l.length) (by omega) (Nat.le_refl _)
  by_cases q : j < l.length
  · rw [List.getElem?_append_left q] at hj
    rw [hk _ (by omega) (ne_of_toNat (by omega))]; exact h.rd j x hj
  · obtain rfl : j = l.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    rw [hw]; exact hj

/-- The tag of a node, with the tests on it. -/
theorem EPre.ntag (h : EPre L T nn ty b s I fs) {n : Nat} (hn : n < nn) : ∃ r t, nodeRow fs n = some r ∧ NRow C s.mem I nn (I.N n) r ∧ ld8 C s.mem (I.N n <<< (4 : Nat) + 12) = some t ∧
    (t = 4 ↔ ∃ f x hd, r = .app f x hd) ∧ (t = 1 ↔ ∃ i, r = .bvar i) ∧ (t = 6 ↔ ∃ d b, r = .pi d b) := by
  have hsz : fs.nodes.size = nn := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.nod.sz
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [hsz]; exact hn)⟩
  have q := h.nrow he
  refine ⟨e.row, ?_⟩
  have hr : nodeRow fs n = some e.row := by unfold nodeRow; rw [he]; rfl
  generalize e.row = r at q hr
  have no : ∀ {t : W} {P : Prop} (_ : t ≠ 4) (_ : t ≠ 1) (_ : t ≠ 6) (_ : (∀ f x hd, r ≠ .app f x hd) ∧ (∀ i, r ≠ .bvar i) ∧ ∀ d b, r ≠ .pi d b),
      (t = 4 ↔ ∃ f x hd, r = .app f x hd) ∧ (t = 1 ↔ ∃ i, r = .bvar i) ∧ (t = 6 ↔ ∃ d b, r = .pi d b) := fun {t P} a1 a2 a3 a4 =>
    ⟨⟨fun c => absurd c a1, fun ⟨f, x, hd, c⟩ => absurd c (a4.1 f x hd)⟩, ⟨fun c => absurd c a2, fun ⟨i, c⟩ => absurd c (a4.2.1 i)⟩, ⟨fun c => absurd c a3, fun ⟨d, b, c⟩ => absurd c (a4.2.2 d b)⟩⟩
  have nh : ∀ {P : NRec → Prop}, True := fun {_} => trivial
  cases r with
  | bvar i => exact ⟨1, hr, q, q.1, ⟨fun c => absurd c (by decide), fun ⟨_, _, _, c⟩ => nomatch c⟩, ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩, ⟨fun c => absurd c (by decide), fun ⟨_, _, c⟩ => nomatch c⟩⟩
  | app f x hd => exact ⟨4, hr, q, q.1, ⟨fun _ => ⟨f, x, hd, rfl⟩, fun _ => rfl⟩, ⟨fun c => absurd c (by decide), fun ⟨_, c⟩ => nomatch c⟩, ⟨fun c => absurd c (by decide), fun ⟨_, _, c⟩ => nomatch c⟩⟩
  | pi d b => exact ⟨6, hr, q, q.1, ⟨fun c => absurd c (by decide), fun ⟨_, _, _, c⟩ => nomatch c⟩, ⟨fun c => absurd c (by decide), fun ⟨_, c⟩ => nomatch c⟩, ⟨fun _ => ⟨d, b, rfl⟩, fun _ => rfl⟩⟩
  | sort l => exact ⟨2, hr, q, q.1, no (P := True) (by decide) (by decide) (by decide) ⟨by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion⟩⟩
  | const c ls => exact ⟨3, hr, q, q.1, no (P := True) (by decide) (by decide) (by decide) ⟨by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion⟩⟩
  | lam d b => exact ⟨5, hr, q, q.1, no (P := True) (by decide) (by decide) (by decide) ⟨by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion⟩⟩
  | letE d v b => exact ⟨7, hr, q, q.1, no (P := True) (by decide) (by decide) (by decide) ⟨by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion⟩⟩
  | proj sn i e => exact ⟨12, hr, q, q.1, no (P := True) (by decide) (by decide) (by decide) ⟨by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion⟩⟩
  | lit k x =>
    have h2 := q.2.1; have h3 := q.2.2.1
    have e : ∀ c : Nat, c < 8 → nw (k + 6) ≠ BitVec.ofNat 64 c := fun c hc e => by
      have e := congrArg BitVec.toNat e
      rw [nw_toNat (by omega), BitVec.toNat_ofNat] at e; omega
    exact ⟨nw (k + 6), hr, q, q.1, no (P := True) (e 4 (by decide)) (e 1 (by decide)) (e 6 (by decide)) ⟨by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion, by intros; exact NRec.noConfusion⟩⟩

/-- The kids of an application node are smaller. -/
theorem EPre.kidsLt (h : EPre L T nn ty b s I fs) {n f x hd : Nat} (hr : nodeRow fs n = some (.app f x hd)) : f < n ∧ x < n := by
  obtain ⟨e, he, her⟩ := NM.L2.nodeRow_get hr
  have q := h.wf.nodes.kids n e he
  rw [her] at q
  exact ⟨q f (by simp [NRec.kids]), q x (by simp [NRec.kids])⟩

theorem appSpine_app {k n f x hd : Nat} (hr : nodeRow fs n = some (.app f x hd)) : appSpine fs (k + 1) n = ((appSpine fs k f).1, (appSpine fs k f).2 ++ [x]) := by
  rw [appSpine, hr]
theorem appSpine_end {k n : Nat} {r : NRec} (hr : nodeRow fs n = some r) (h : ¬ ∃ f x hd, r = .app f x hd) : appSpine fs (k + 1) n = (n, []) := by
  rw [appSpine, hr]
  cases r with
  | app f x hd => exact absurd ⟨f, x, hd, rfl⟩ h
  | _ => rfl

/-- The block, in numbers. -/
structure BlkOK (b : W) (cnt : Nat) : Prop where
  lo : SSBn ≤ b.toNat
  al : b.toNat % 4 = 0
  hi : b.toNat + 104 + 4 * cnt ≤ 148176367616 + 4

/-- **The first loop**: the head and the arguments of the application, the last argument first. -/
theorem args_loop_wp (hV : EnvN L) (hXe : ∀ w s, X (nm [69, 114, 114]) w s) (h : EPre L T nn ty b s I fs) {n : Nat} (hn : n < nn) (hap : ∃ f x hd, nodeRow fs n = some (.app f x hd)) {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ (s1 : St σ) (h' : Nat) (D : List Nat), appSpine fs (n + 1) n = (h', D) → s1.clock ≤ s.clock → EMid L T nn ty b b s.mem s.ffi I fs ty s1 I fs → BlkOK b D.length → h' < nn → (∀ x ∈ D, x < nn) →
      (∃ r, nodeRow fs h' = some r ∧ ¬ ∃ f x hd, r = .app f x hd) → ArgsAt C s1.mem (b + 104) (D.reverse.map I.N) → Q (.norm (I.N h' :: nw D.length :: b :: R)) s1) :
    wp (PM.while (fun x1 x2 => (ld8 C x2.mem (x1.getD 0 0 <<< (4 : Nat) + 12)).bind fun x => some (if x = 4 then 1 else 0))
      (fun x => if 148176367616 < x.getD 2 0 + 104 + x.getD 1 0 <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11
        else PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun v =>
          PM.upd (fun x_1 => st32 C x_1 (x.getD 2 0 + 104 + x.getD 1 0 <<< (2 : Nat)) v)
            (PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat))) fun v => PM.pure (SR.norm ((x.set 1 (x.getD 1 0 + 1)).set 0 v))))
      (I.N n :: 0 :: b :: R)) Q X s := by
  have t1 := h.top.lo; have t2 := h.top.hi; have t3 := h.top.al
  have osb : SSBn = 143881404416 := rfl
  have ose : SSE = 148176367616 := rfl
  have e104 : (b + 104).toNat = b.toNat + 104 := addK b 104 (by omega)
  refine wp_while (fun vs s1 => ∃ h' k D, vs = I.N h' :: nw D.length :: b :: R ∧ s1.clock ≤ s.clock ∧ EMid L T nn ty b b s.mem s.ffi I fs ty s1 I fs ∧ h' < k ∧ h' < nn ∧ (∀ x ∈ D, x < nn) ∧
    appSpine fs (n + 1) n = ((appSpine fs k h').1, (appSpine fs k h').2 ++ D) ∧ (D ≠ [] → BlkOK b D.length) ∧ (D = [] → h' = n) ∧ ArgsAt C s1.mem (b + 104) (D.reverse.map I.N)) ?_
    ⟨n, n + 1, [], rfl, Nat.le_refl _, .refl h, Nat.lt_succ_self _, hn, (fun _ c => nomatch c), by rw [List.append_nil], fun c => absurd rfl c, fun _ => rfl, ⟨by omega, by show _ + 4 * 0 < _; omega, (fun j w c => nomatch c)⟩⟩
  rintro _ s1 ⟨h', k, D, rfl, hc, st, hk, hh, hD, hsp, hB, hZ, hA⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, t, hr, hrow, ht, ha, -, -⟩ := st.pre.ntag hh
  refine ⟨if t = 4 then 1 else 0, by show (ld8 C s1.mem (I.N h' <<< (4 : Nat) + 12)).bind _ = _; rw [ht]; rfl, fun q => ?_, fun q => ?_⟩
  · have hna : ¬ ∃ f x hd, r = .app f x hd := fun c => by rw [ite_eq_left (ha.mpr c)] at q; exact absurd q (by decide)
    rw [appSpine_end hr hna, List.nil_append] at hsp
    have hB' : BlkOK b D.length := by
      by_cases e : D = []
      · obtain ⟨f, x, hd, e'⟩ := hap
        rw [← hZ e, hr] at e'
        exact absurd ⟨f, x, hd, Option.some.inj e'⟩ hna
      · exact hB e
    exact hQ s1 h' D hsp hc st hB' hh hD ⟨r, hr, hna⟩ hA
  · have h4 : t = 4 := Decidable.byContradiction fun c => q (ite_eq_right c)
    obtain ⟨f, x, hd, rfl⟩ := ha.mp h4
    obtain ⟨-, n1, n2, -, n4, n5, -⟩ := hrow
    refine wp_ite (fun _ => wp_throw (hXe _ _)) fun c => ?_
    have hlen : D.length < 2 ^ 32 := by
      by_cases e : D = []
      · subst e; decide
      · have := (hB e).hi; omega
    have ea : b + 104 + nw D.length <<< (2 : Nat) = slot4 (b + 104) D.length := by rw [slot4_shift, nw_toNat hlen]
    have es := slot4_toNat (b := b + 104) (j := D.length) (n := D.length) (by omega) (Nat.le_refl _)
    have c : ¬ (148176367616 : W) < b + 104 + nw D.length <<< (2 : Nat) := c
    rw [ea, BitVec.lt_def, es, show (148176367616 : W).toNat = 148176367616 from rfl] at c
    refine wp_ev (a := I.N x) (by exact n2) ?_
    have hN32 : (I.N x).toNat < 2 ^ 32 := by
      obtain ⟨cells, hp, -⟩ := h.far; obtain ⟨S, F, hM⟩ := hp.evm.mach; exact hM.st.vf.ids.N_lt x n5
    obtain ⟨m1, r1, r2, r3, r4⟩ := st.wr hV (p := slot4 (b + 104) D.length) (w := I.N x) (by omega) (by omega) t1 (by omega) hN32
    refine wp_upd (m := m1) (by show st32 C s1.mem (b + 104 + nw D.length <<< (2 : Nat)) (I.N x) = _; rw [ea]; exact r1) ?_
    have n1' : ld32 C m1 (I.N h' <<< (4 : Nat)) = some (I.N f) := by
      obtain ⟨r', _, hr', hrow', -⟩ := r2.pre.ntag hh
      rw [hr] at hr'; obtain rfl := Option.some.inj hr'
      exact hrow'.2.1
    refine wp_ev (a := I.N f) (by exact n1') (wp_pure ⟨f, k, x :: D, ?_, Nat.le_trans (Nat.sub_le _ _) hc, r2.at rfl rfl, by have := (st.pre.kidsLt hr).1; omega, n4, fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ n5) (hD y), ?_, fun _ => ⟨t1, t3, ?_⟩, (fun c => nomatch c), ?_⟩)
    · show I.N f :: (nw D.length + 1) :: b :: R = _
      rw [List.length_cons, show nw (D.length + 1) = nw D.length + 1 from BitVec.ofNat_add _ _]
    · rw [hsp, appSpine_app hr, List.append_assoc]; rfl
    · rw [List.length_cons]; omega
    · rw [List.reverse_cons, List.map_append]
      have hl : (D.reverse.map I.N).length = D.length := by rw [List.length_map, List.length_reverse]
      exact argsAt_snoc hA (by rw [hl]; omega) (by rw [hl]; exact r3) (by rw [hl]; exact r4)
end
end ConPanqueque.Lift.Stores
