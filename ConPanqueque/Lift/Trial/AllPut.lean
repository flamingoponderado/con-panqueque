import ConPanqueque.Lift.Trial.ExTab
import ConPanqueque.Lift.Trial.BkWx
import ConPanqueque.Lift.Trial.RowStep

/-!
# Trial: `ind_all_put`

**`all_put_wp`**: after a block is stored, the recorded lists say of every stored family which block it came in.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.Blk (mates)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **It is what the checks ask for.** -/
theorem AlsR.als {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : NM.L2.State} {s : St σ} (x : Kx V G g0 s) (h : AlsR C s.mem x.Q.fs.atoms.name G.env) : x.Als := by
  obtain ⟨g, al, h1, h2, h3, h0, h4⟩ := h
  have e0 : s.mem 68719478624 = 0 ↔ al = 0 := by
    rw [h1]; exact ⟨fun e => nw_inj (a := al) (b := 0) (by omega) (by decide) e, fun e => by rw [e]; rfl⟩
  refine ⟨g, .inr h3, fun j cv caps hj hf => ⟨?_, (h4 j cv caps hj hf).2⟩⟩
  have := (h4 j cv caps hj hf).1
  rw [show (if s.mem 68719478624 = 0 then (0 : W) else g (nw j)) = g (nw j) by
    split
    · rename_i q; obtain rfl := e0.1 q; exact (AlsR.zero h0 h4 j hj).symm
    · rfl]
  refine this.imp id fun ⟨v0, o, k1, k2, k3, k4⟩ => ⟨v0, o, k1, by omega, k3, fun i hi => ?_⟩
  obtain ⟨i', i1, i2, i3⟩ := k4 i hi
  exact ⟨nw i', i1, i', rfl, i2, i3⟩

/-- The map after the first names of `cs` are entered. -/
def putA (g : W → W) (cs : List Nat) (off : W) : W → W := fun k => if k ∈ cs.map nw then off else g k

theorem putA_snoc {g : W → W} {cs : List Nat} {off : W} (c : Nat) : T64.fset (putA g cs off) (nw c) off = putA g (cs ++ [c]) off := by
  funext k
  unfold T64.fset putA
  by_cases e : k = nw c <;> simp [e]

section
variable {s : St σ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_all_put`**: the names `cs` of the members of the block are recorded; `env'` is the environment with the block. -/
theorem all_put_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hd : DropOk s.ffi relName) {f : Nat → Name} {env env' : Env} {cs : List Nat} (w0 : ld64 C s.mem 292057776128 = some (nw cs.length)) (hlen : cs.length ≤ 2 ^ 14)
    (hpos : 0 < cs.length) (hr : ∀ i (h : i < cs.length), ld32 C s.mem (292058824704 + nw i <<< (6 : Nat) + 0) = some (nw cs[i])) (c27 : ∀ c ∈ cs, c < 2 ^ 27) (hinj : ∀ i j, f i = f j → i = j)
    (h : AlsR C s.mem f env) (hE : ∀ j cv caps, j < 2 ^ 27 → env'.find? (f j) = some (.indInfo cv caps) → (j ∉ cs ∧ env.find? (f j) = some (.indInfo cv caps)) ∨ (j ∈ cs ∧ caps.all = cs.map f))
    (hC : ∀ j ∈ cs, ∃ cv caps, env'.find? (f j) = some (.indInfo cv caps)) (hle : NM.L2.EnvLe env env') :
    wp (Nm.l_ind_all_put C) (fun _ s' => AlsR C s'.mem f env' ∧ SameF s.ffi s'.ffi ∧ ∀ q, ¬ IaW q → s'.mem q = s.mem q) X s := by
  obtain ⟨g, al, a1, a2, a3, a5, a4⟩ := h
  have a0 : al = 0 → ∀ j, j < 2 ^ 27 → g (nw j) = 0 := fun e => by subst e; exact AlsR.zero a5 a4
  have fr : ∀ {j}, j < 2 ^ 27 → (∀ cv caps, env'.find? (f j) ≠ some (.indInfo cv caps)) → j ∉ cs ∧ g (nw j) = 0 := fun {j} hj h =>
    ⟨fun x => let ⟨cv, caps, e⟩ := hC j x; h cv caps e, a5 j hj fun cv caps e => h cv caps (hle _ _ e)⟩
  have hin : ∀ {i j : Nat}, i < 2 ^ 27 → j < 2 ^ 27 → (nw i : W) = nw j → i = j := fun h1 h2 e => nw_inj (a := _) (b := _) (by omega) (by omega) e
  have rwn : ∀ {i}, i < cs.length → (292058824704 + nw i <<< (6 : Nat) + 0 : W).toNat = 292058824704 + 64 * i := fun {i} hi => by
    have e1 : (nw i <<< (6 : Nat) : W).toNat = 64 * i := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
    rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x, BitVec.toNat_add, e1, show (292058824704 : W).toNat = 292058824704 from rfl]; omega
  have dAl : C.dom 68719478624 = true := hA _ (by decide) (by decide) (by decide)
  have lAl : ∀ m : W → W, ld64 C m 68719478624 = some (m 68719478624) := fun m => ld64_dom dAl
  show wp (Nm.s_ind_all_put C).1 _ _ _
  dsimp only [Nm.s_ind_all_put]
  refine wp_ev w0 (wp_retS (wp_seqI (fun vs s' => vs = [nw cs.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∀ c ∈ cs, c ≠ 0) (wp_popS ?_) ?_))
  · refine wp_while (fun vs s' => ∃ t, t ≤ cs.length ∧ vs = [nw t, nw cs.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∀ i (h : i < cs.length), i < t → cs[i] ≠ 0) ?_ ⟨0, Nat.zero_le _, rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    rintro vs s1 ⟨t, htl, rfl, em, ef, h1⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ t < cs.length := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
      refine ⟨rfl, em, ef, fun c hc => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact h1 i hi (by omega)
    have tl : t < cs.length := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
    refine wp_ev (a := nw cs[t]) (by show ld32 C s1.mem _ = _; rw [em]; exact hr t tl) (wp_ite (fun _ => wp_throw (hX _)) fun q0 => wp_pure (X := X) (show ∃ _, _ from ⟨t + 1, tl, by simp only [List.set_cons_zero, List.getD_cons_zero]; rw [nwPl1], em, ef, fun i hi hit => ?_⟩))
    by_cases e : i = t
    · subst e; exact fun z => q0 (by rw [z]; rfl)
    · exact h1 i hi (by omega)
  rintro _ s1 ⟨rfl, em, ef, c0⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_seqI (fun vs s' => vs = [nw cs.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ 2 ≤ cs.length) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, em, ef, Classical.byContradiction fun x => q ((nw_ltI (j := 2) (by omega) (by decide)).2 (by omega))⟩) ?_
  · -- a single family: no list
    have l1 : cs.length = 1 := by have := (nw_ltI (j := 2) (by omega) (by decide)).1 q; omega
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 l1
    have c27' : c < 2 ^ 27 := c27 c (List.mem_singleton.2 rfl)
    have c0' : c ≠ 0 := c0 c (List.mem_singleton.2 rfl)
    have cn : (nw c : W) ≠ 0 := fun e => c0' (hin c27' (by decide) e)
    -- what is left to show
    have fin : ∀ (m' : W → W) (g' : W → W), T64.Map64 C m' iaT.d iaT.p iaT.cap g' → (∀ q, ¬ T64.Own iaT.d iaT.p iaT.cap q → m' q = s.mem q) → g' (nw c) = 0 → (∀ j, j < 2 ^ 27 → j ≠ c → g' (nw j) = g (nw j)) → AlsR C m' f env' := fun m' g' b1 b2 b3 b4 => by
      have b5 : m' 68719478624 = s.mem 68719478624 := b2 _ fun x => by have := ownIa x; revert this; decide
      refine ⟨g', al, b5.trans a1, a2, b1, fun j hj hn => ?_, fun j cv caps hj hf => ?_⟩
      · by_cases x : j = c
        · rw [x]; exact b3
        · rw [b4 j hj x]; exact (fr hj hn).2
      · rcases hE j cv caps hj hf with ⟨x, y⟩ | ⟨x, y⟩
        · rw [b4 j hj fun e => x (e ▸ List.mem_singleton.2 rfl)]
          refine ⟨(a4 j cv caps hj y).1.keep (Nat.le_refl _) a2 fun o ho => ?_, (a4 j cv caps hj y).2⟩
          have := iaA_nat (o := o) (by omega); have := align8_toNat (iaA o)
          exact ld32_congr (by omega) (b2 _ fun x => by have := ownIa x; omega)
        · obtain rfl := List.mem_singleton.1 x
          exact ⟨.inl ⟨b3, by rw [y]; exact mates_one _⟩, c0'⟩
    refine wp_ev (lAl _) (wp_seqI (fun _ s' => AlsR C s'.mem f env' ∧ SameF s.ffi s'.ffi ∧ ∀ q, ¬ IaW q → s'.mem q = s.mem q) (wp_ite (fun q0 => wp_pure ?_) fun q0 => wp_ite (fun q => absurd q (show ¬ (1 : W) = 0 by decide)) fun _ => ?_) fun _ s' q => wp_pure (X := X) q)
    · have e0 : al = 0 := by rw [em, a1] at q0; exact nw_inj (a := al) (b := 0) (by omega) (by decide) q0
      exact ⟨fin _ g (em ▸ a3) (fun q _ => congrFun em q) (a0 e0 c c27') fun _ _ _ => rfl, by rw [ef]; exact .refl _, fun q _ => congrFun em q⟩
    · refine wp_ev (a := nw c) (by show ld32 C s1.mem _ = _; rw [em]; exact hr 0 (Nat.lt_succ_self 0)) (wp_popS ?_)
      have hget := T64.tab_get_wp (C := C) (X := X) (s := s1.dec) (d := 68719482688) (p := 227769581568) (cap := 22) (k := nw c) (f := g) (iaLay hA) (by show T64.Map64 C s1.mem _ _ _ g; rw [em]; exact a3) cn
      refine wp_call (hget.imp (fun w s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x)
      have em2 : s2.mem = s.mem := e2.trans em
      have ef2 : s2.ffi = s.ffi := e3.trans ef
      refine wp_ite (fun q => wp_pure ⟨fin _ g (em2 ▸ a3) (fun q _ => congrFun em2 q) (e1.symm.trans q) fun _ _ _ => rfl, by rw [ef2]; exact .refl _, fun q _ => congrFun em2 q⟩) fun _ => ?_
      have hput := T64.tab_put_wp (C := C) (X := X) (s := s2.dec) (d := 68719482688) (p := 227769581568) (cap := 22) (k := nw c) (v := 0) (f := g) hX (iaLay hA) (by show T64.Map64 C s2.mem _ _ _ g; rw [em2]; exact a3) cn (by show DropOk s2.ffi relName; rw [ef2]; exact hd)
      refine wp_popS (wp_call (hput.imp (fun _ s3 ⟨e4, e5, e6⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
      have o3 : ∀ q, ¬ T64.Own iaT.d iaT.p iaT.cap q → s3.mem q = s.mem q := fun q hq => (e6 q hq).trans (congrFun em2 q)
      refine ⟨fin _ _ e5 o3 (by unfold T64.fset; rw [ite_eq_left rfl]; rfl) (fun j hj x => by unfold T64.fset; rw [ite_eq_right fun e => x (hin hj c27' e)]), ?_, fun q hq => o3 q fun x => hq (.inl x)⟩
      have e4 : SameF s2.ffi s3.ffi := e4
      rw [← ef2]; exact e4
  rintro _ s2 ⟨rfl, em, ef, l2⟩
  -- the place of the new list
  have hoff : ∃ off : Nat, al ≤ off ∧ 0 < off ∧ off ≤ 2 ^ 26 ∧ (off = al ∨ (al = 0 ∧ off = 1)) := by
    by_cases e : al = 0
    · exact ⟨1, by omega, by decide, by decide, .inr ⟨e, rfl⟩⟩
    · exact ⟨al, Nat.le_refl _, by omega, a2, .inl rfl⟩
  obtain ⟨off, o1, o2, o3, o4⟩ := hoff
  refine wp_ev (lAl _) (wp_popS (wp_seqI (fun vs s' => vs = [nw off, nw cs.length] ∧ s' = s2) ?_ ?_))
  · refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
    all_goals rw [em, a1] at q
    · have : al = 0 := nw_inj (a := al) (b := 0) (by omega) (by decide) q
      rcases o4 with o4 | ⟨-, o4⟩
      · omega
      · rw [o4]; rfl
    · rcases o4 with o4 | ⟨o4, -⟩
      · rw [em, a1, o4]
      · exact absurd (by rw [o4]; rfl) q
  rintro _ s3 ⟨rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
  have hsum : (nw off + nw cs.length + 1 : W) = nw (off + cs.length + 1) := by rw [nwA, nwPl1]
  have o5 : off + cs.length + 1 < 2 ^ 26 := Classical.byContradiction fun x => q (by
    rw [hsum, BitVec.le_def, nw_toNat (by omega), show (67108864 : W).toNat = 67108864 from rfl]; omega)
  have pd : ∀ {o}, o < 2 ^ 26 → (iaA o).toNat % 4 = 0 ∧ C.dom (align8 (iaA o)) = true := fun {o} ho => by
    have := iaA_nat ho; have := align8_toNat (iaA o)
    exact ⟨by omega, hA _ (by omega) (by omega) (by omega)⟩
  obtain ⟨m1, u1, u2, u3, u4⟩ := st32_frame (C := C) (m := s3.mem) (a := iaA off) (nw cs.length) (pd (by omega)).1 (pd (by omega)).2
  refine wp_upd (m := m1) u1 (wp_popS ?_)
  -- the loop
  refine wp_seqI (fun vs s' => vs = [nw cs.length, iaA off, nw off, nw cs.length] ∧ SameF s.ffi s'.ffi ∧ (∀ q, ¬ IaW q → s'.mem q = s.mem q) ∧ T64.Map64 C s'.mem iaT.d iaT.p iaT.cap (putA g cs (nw off)) ∧
      (∀ o, o < off → ld32 C s'.mem (iaA o) = ld32 C s.mem (iaA o)) ∧ ld32 C s'.mem (iaA off) = some (nw cs.length) ∧ ∀ i (h : i < cs.length), ld32 C s'.mem (iaA (off + 1 + i)) = some (nw cs[i])) ?_ ?_
  · refine wp_while (fun vs s' => ∃ t, t ≤ cs.length ∧ vs = [nw t, iaA off, nw off, nw cs.length] ∧ SameF s.ffi s'.ffi ∧ (∀ q, ¬ IaW q → s'.mem q = s.mem q) ∧ T64.Map64 C s'.mem iaT.d iaT.p iaT.cap (putA g (cs.take t) (nw off)) ∧
      (∀ o, o < off → ld32 C s'.mem (iaA o) = ld32 C s.mem (iaA o)) ∧ ld32 C s'.mem (iaA off) = some (nw cs.length) ∧ ∀ i (h : i < cs.length), i < t → ld32 C s'.mem (iaA (off + 1 + i)) = some (nw cs[i])) ?_ ?_
    · rintro vs s4 ⟨t, htl, rfl, f1, f2, f3, f4, f5, f6⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
      · have : ¬ t < cs.length := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
        obtain rfl : t = cs.length := by omega
        rw [List.take_length] at f3
        exact ⟨rfl, f1, f2, f3, f4, f5, fun i hi => f6 i hi hi⟩
      have tl : t < cs.length := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
      have ct := c27 _ (List.getElem_mem tl)
      have rt := rwn tl
      refine wp_ev (a := nw cs[t]) ((ld32_congr (by omega) (f2 _ fun x => ?_)).trans (hr t tl)) ?_
      · have := align8_toNat (292058824704 + nw t <<< (6 : Nat) + 0 : W)
        rcases x with x | x | x
        · have := ownIa x; omega
        · rw [x] at this; revert this; rw [show (68719478624 : W).toNat = 68719478624 from rfl]; omega
        · omega
      have ea : (iaA off + (nw t + 1) <<< (2 : Nat) : W) = iaA (off + 1 + t) := by
        apply BitVec.eq_of_toNat_eq
        rw [nwPl1, BitVec.toNat_add, iaA_nat (by omega), iaA_nat (by omega), BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
      obtain ⟨m2, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := s4.mem) (a := iaA (off + 1 + t)) (nw cs[t]) (pd (by omega)).1 (pd (by omega)).2
      refine wp_upd (m := m2) (by rw [ea]; exact v1) (wp_popS (wp_seqS ?_))
      have pal : ∀ {o}, o < 2 ^ 26 → 293399953408 ≤ (align8 (iaA o)).toNat ∧ (align8 (iaA o)).toNat < 293668388864 := fun {o} ho => by
        have := iaA_nat ho; have := align8_toNat (iaA o); omega
      have nO : ∀ {o}, o < 2 ^ 26 → ¬ T64.Own iaT.d iaT.p iaT.cap (align8 (iaA o)) := fun ho x => by have := pal ho; have := ownIa x; omega
      have f3' : T64.Map64 C m2 iaT.d iaT.p iaT.cap (putA g (cs.take t) (nw off)) := f3.frame (iaLay hA) fun a ha => v4 a fun e => nO (o := off + 1 + t) (by omega) (e ▸ ha)
      have hput := T64.tab_put_wp (C := C) (X := X) (s := St.dec { s4.dec with mem := m2 }) (d := 68719482688) (p := 227769581568) (cap := 22) (k := nw cs[t]) (v := nw off) (f := putA g (cs.take t) (nw off)) hX (iaLay hA) f3' (fun e => c0 _ (List.getElem_mem tl) (hin ct (by decide) e)) (hd.same f1)
      refine wp_call (hput.imp (fun _ s5 ⟨e4, e5, e6⟩ => ?_) fun _ _ _ x => wp_throw x)
      refine wp_pure (wp_pure ?_)
      have pw : ∀ o, o < 2 ^ 26 → ld32 C s5.mem (iaA o) = ld32 C m2 (iaA o) := fun o ho => ld32_congr (pd ho).1 (e6 _ (nO ho))
      have ne : ∀ {o o'}, o < 2 ^ 26 → o' < 2 ^ 26 → o ≠ o' → iaA o ≠ iaA o' := fun h1 h2 h3 e => h3 (by have := congrArg BitVec.toNat e; rw [iaA_nat h1, iaA_nat h2] at this; omega)
      have old : ∀ o, o < off + 1 + t → ld32 C s5.mem (iaA o) = ld32 C s4.mem (iaA o) := fun o ho => (pw o (by omega)).trans (v3 _ (pd (by omega)).1 (ne (by omega) (by omega) (by omega)))
      refine ⟨t + 1, tl, by simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ, List.tail]; rw [nwPl1], f1.trans e4, fun q hq => ?_, ?_, fun o ho => (old o (by omega)).trans (f4 o ho), (old off (by omega)).trans f5, fun i hi hit => ?_⟩
      · refine (e6 q fun x => hq (.inl x)).trans ((v4 q fun e => hq (.inr (.inr ?_))).trans (f2 q hq))
        rw [e]; exact pal (by omega)
      · rw [List.take_succ_eq_append_getElem tl, ← putA_snoc, show nw off = lo32 (nw off) from (Nd.lo32_of (by rw [nw_toNat (by omega)]; omega)).symm]
        rw [show lo32 (nw off : W) = nw off from Nd.lo32_of (by rw [nw_toNat (by omega)]; omega)] at e5 ⊢
        exact e5
      · by_cases e : i = t
        · subst e; exact (pw _ (by omega)).trans (v2.trans (congrArg some (Nd.lo32_of (by rw [nw_toNat (by omega)]; omega))))
        · exact (old _ (by omega)).trans (f6 i hi (by omega))
    · have wa := iaA_nat (o := off) (by omega); have wb := align8_toNat (iaA off)
      refine ⟨0, Nat.zero_le _, rfl, by show SameF s.ffi s3.ffi; rw [ef]; exact .refl _, fun q hq => (u4 q fun e => hq (.inr (.inr (by rw [e]; omega)))).trans (congrFun em q), ?_, fun o ho => ?_, u2.trans (congrArg some (Nd.lo32_of (by rw [nw_toNat (by omega)]; omega))), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      · refine (show putA g (cs.take 0) (nw off) = g from funext fun k => by simp [putA]) ▸ T64.Map64.frame (iaLay hA) a3 fun a ha => (u4 a fun e => ?_).trans (congrFun em a)
        have := ownIa ha; rw [e] at this; omega
      · refine (u3 _ (pd (by omega)).1 fun e => ?_).trans (by rw [em])
        have := congrArg BitVec.toNat e; rw [iaA_nat (by omega), iaA_nat (by omega)] at this; omega
  rintro _ s4 ⟨rfl, f1, f2, f3, f4, f5, f6⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [hsum]
  refine wp_upd (m := upd1 s4.mem 68719478624 (nw (off + cs.length + 1))) (st64_dom dAl) (wp_pure (X := X) ?_)
  have gm : ∀ {o}, o < 2 ^ 26 → ld32 C (upd1 s4.mem 68719478624 (nw (off + cs.length + 1))) (iaA o) = ld32 C s4.mem (iaA o) := fun {o} ho =>
    ld32_congr (pd ho).1 (upd1_ne _ _ fun e => by
      have := iaA_nat ho; have := align8_toNat (iaA o); rw [e, show (68719478624 : W).toNat = 68719478624 from rfl] at this; omega)
  have mm : ∀ {j}, j < 2 ^ 27 → ((nw j : W) ∈ cs.map nw ↔ j ∈ cs) := fun {j} hj => by
    refine ⟨fun x => ?_, fun x => List.mem_map_of_mem x⟩
    obtain ⟨c, hc, e⟩ := List.mem_map.1 x
    exact hin (c27 c hc) hj e ▸ hc
  refine ⟨⟨putA g cs (nw off), off + cs.length + 1, upd1_self s4.mem 68719478624 (nw (off + cs.length + 1)), by omega, f3.frame (iaLay hA) fun a ha => upd1_ne _ _ fun e => ?_, fun j hj hn => ?_, fun j cv caps hj hf => ?_⟩, f1, fun q hq => (upd1_ne _ _ fun e => hq (.inr (.inl e))).trans (f2 q hq)⟩
  · have := ownIa ha; rw [e] at this; revert this; decide
  · exact (ite_eq_right fun z => (fr hj hn).1 ((mm hj).1 z)).trans (fr hj hn).2
  rcases hE j cv caps hj hf with ⟨x, y⟩ | ⟨x, y⟩
  · rw [show putA g cs (nw off) (nw j) = g (nw j) from ite_eq_right fun z => x ((mm hj).1 z)]
    exact ⟨(a4 j cv caps hj y).1.keep (by omega) a2 fun o ho => (gm (by omega)).trans (f4 o (by omega)), (a4 j cv caps hj y).2⟩
  · rw [show putA g cs (nw off) (nw j) = nw off from ite_eq_left ((mm hj).2 x)]
    refine ⟨.inr ⟨fun e => by have := nw_inj (a := off) (b := 0) (by omega) (by decide) e; omega, off, rfl, by rw [y, List.length_map]; exact Nat.le_refl _, by rw [y, List.length_map]; exact (gm (by omega)).trans f5, fun i hi => ?_⟩, c0 j x⟩
    have hi' : i < cs.length := by rw [y, List.length_map] at hi; exact hi
    refine ⟨cs[i], (gm (by omega)).trans (f6 i hi'), c27 _ (List.getElem_mem hi'), ?_⟩
    simp only [y, List.getElem_map]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.all_put_wp
#print axioms ConPanqueque.Lift.Front.AlsR.als
