import ConPanqueque.Lift.Trial.NmSim

/-!
# Trial: the names of the reader

**`NmRd C s S f st`**: the program's tables are `S`, `f` says what the ids mean, and con-leche's table has the same names.  A name line keeps it (`name_step_wp`).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ne_of_toNat relName ld32_congr)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front ConPanqueque.Lift.Nd
open ConLeche ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The names in memory. -/
def NmM (C : Ctx) (m : W → W) (S : Sm) : Prop := ∃ A e, NmS C m S.nn S.K A e S.N S.ix

/-- The result of a name line is the step of the table. -/
theorem NmNew.sm {s s' : St σ} {S : Sm} {r : NameRec} {q nn' e' : Nat} {c : Cmpt} {K' : Nat → Nat × Cmpt} {A' ix' : Nat → Nat} (hd : ∀ i j, 1 ≤ i → i < S.nn → 1 ≤ j → j < S.nn → S.K i = S.K j → i = j)
    (hr : NmR S.N S.ix q c r) (h : NmNew C s S.nn S.K S.N S.ix q c s' nn' K' A' e' ix') : nn' = (S.step (.name S.N r)).nn ∧ K' = (S.step (.name S.N r)).K ∧ ix' = (S.step (.name S.N r)).ix ∧ S.N + 1 = (S.step (.name S.N r)).N := by
  have hk : S.key r = (q, c) := by
    cases r with
    | num a v => obtain ⟨-, rfl, rfl⟩ := hr; rfl
    | str a y => obtain ⟨-, rfl, rfl⟩ := hr; rfl
  show nn' = (S.add (S.key r)).nn ∧ K' = (S.add (S.key r)).K ∧ ix' = (S.add (S.key r)).ix ∧ _
  rw [hk]
  obtain ⟨n1, n2⟩ := h.new
  have nl : ix' S.N < nn' := (h.st.rd S.N (Nat.lt_succ_self _)).2
  obtain ⟨j, hj, hc⟩ := h.det
  have ej : ix' S.N = j := by rw [hj]; exact ite_eq_left rfl
  rw [ej] at n1 n2 nl
  rcases hc with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩
  · have hex : ∃ j, 1 ≤ j ∧ j < S.nn ∧ S.K j = (q, c) := ⟨j, n1, by omega, by rw [← a2]; exact n2⟩
    have hid : S.idOf (q, c) = j := by
      unfold Sm.idOf; rw [dite_eq_left hex]
      obtain ⟨b1, b2, b3⟩ := hex.choose_spec
      exact hd _ _ b1 b2 n1 (by omega) (b3.trans (by rw [← a2]; exact n2.symm))
    refine ⟨?_, ?_, ?_, rfl⟩
    · simp only [Sm.add, ite_eq_left hex]; exact a1
    · simp only [Sm.add, ite_eq_left hex]; exact a2
    · simp only [Sm.add, hid]; exact hj
  · have hex : ¬ ∃ j, 1 ≤ j ∧ j < S.nn ∧ S.K j = (q, c) := fun ⟨i, b1, b2, b3⟩ => a4 i b1 b2 b3
    have hid : S.idOf (q, c) = j := by unfold Sm.idOf; rw [dite_eq_right hex, a2]
    refine ⟨?_, ?_, ?_, rfl⟩
    · simp only [Sm.add, ite_eq_right hex]; exact a1
    · simp only [Sm.add, ite_eq_right hex]; exact a3
    · simp only [Sm.add, hid]; exact hj

/-- The special and the watched names are in the table, since the start. -/
def Known (S : Sm) (f : Nat → Name) : Prop := ∀ n, (NM.L2.special n = true ∨ n ∈ watchedNames) → ∃ i, i < S.nn ∧ f i = n

/-- **What the reader knows of the names.** -/
structure NmRd (C : Ctx) (m : W → W) (S : Sm) (f : Nat → Name) (l : List UInt8) (st : StateD) : Prop where
  mem : NmM C m S
  good : Good f S l
  inj : ∀ i j, f i = f j → i = j
  kn : Known S f
  st : IdR st.names S.N fun i => f (S.ix i)
  w0 : m 68719483488 = 0

theorem NmRd.congr {m m' : W → W} {S : Sm} {f : Nat → Name} {l : List UInt8} {st st' : StateD} (hA : DomAll C) (h : NmRd C m S f l st) (hs : st'.names = st.names) (o : ∀ q, (NmW q ∧ q ≠ 68719483392 ∧ ¬ (132070244352 ≤ q.toNat ∧ q.toNat < 133143986176) ∨ q = 68719483488) → m' q = m q) : NmRd C m' S f l st' := by
  obtain ⟨A, e, hM⟩ := h.mem
  have hT := hM.tab
  have t1 := hT.n1; have t2 := hT.e0; have t3 := hT.e2
  have k1 : (68719483392 : W).toNat = 68719483392 := rfl
  have own : ∀ q, NmOwn q → m' q = m q := fun q hq => o q (.inl ⟨.inl hq, by
    rcases hq with x | x | x | x
    · exact ⟨ne_of_toNat (by omega), by omega⟩
    · exact ⟨ne_of_toNat (by omega), by omega⟩
    · have := ownN x; exact ⟨ne_of_toNat (by omega), by omega⟩
    · exact ⟨ne_of_toNat (by omega), by omega⟩⟩)
  refine ⟨⟨A, e, hT.frame hA own, hM.n0, hM.n1, (o _ (.inl ⟨.inr (.inr (.inl rfl)), by decide, by decide⟩)).trans hM.cnt, hM.z, fun i hi => ?_, fun i i1 i2 w hw => ?_⟩, h.good, h.inj, h.kn, by rw [hs]; exact h.st, (o _ (.inr rfl)).trans h.w0⟩
  · have := hM.n1
    have xi := nmxA_nat (i := i) (by omega)
    have a9 := align8_toNat (nmxA i)
    obtain ⟨u1, u2⟩ := hM.rd i hi
    exact ⟨(ld32_congr (by omega) (o _ (.inl ⟨.inr (.inl ⟨by omega, by omega⟩), ne_of_toNat (by omega), by omega⟩))).trans u1, u2⟩
  · have xi := nmxA_nat (i := i) (by omega)
    have a9 := align8_toNat (nmxA i)
    exact hM.up i i1 i2 w ((ld32_congr (by omega) (o _ (.inl ⟨.inr (.inl ⟨by omega, by omega⟩), ne_of_toNat (by omega), by omega⟩))).symm.trans hw)

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.NmNew.sm
#print axioms ConPanqueque.Lift.Txt.NmRd.congr
