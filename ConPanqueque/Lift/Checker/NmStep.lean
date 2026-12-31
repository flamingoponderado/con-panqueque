import ConPanqueque.Lift.Checker.NmRd

/-!
# a name line and the driver's invariant
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

theorem rowW (c : Nat) : (115964116992 + nw c <<< (4 : Nat) + 8 : W) = nmr c + 8 := rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B : Nat} {env : Env} {P : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {lz : List (Nat × Nat)} {c : Lsp}

/-- **After a name line**: the driver's invariant with the new name, the reader's names, and con-leche's state. -/
theorem name_after {S : Sm} {f : Nat → Name} {ln l : List UInt8} {st : StateD} {r : NameRec} (h : FInv hctx hA hX slot cmp B S.nn env P Lp Rl nn ty b s I fs g lz c) (hf : fs.atoms.name = f)
    (hN : NmRd C s.mem S f (ln ++ 10 :: l) st) {n : Nat} (hr : lineRecord ln = some (.name n r)) (h10 : (10 : UInt8) ∉ ln) {q nn' e' j : Nat} {k : Cmpt} {K' : Nat → Nat × Cmpt} {A' : Nat → Nat} (hq : NmR S.N S.ix q k r)
    (hn : NmNew C s S.nn S.K S.N S.ix n q k s' nn' K' A' e' j) {lineNo : Nat} (hl : lineNo ≠ 0) :
    ∃ st', applyOk st (.name n r) lineNo = some st' ∧ (∀ i x, st.names.get? i = some x → st'.names.get? i = some x) ∧ st'.levels = st.levels ∧ st'.exprs = st.exprs ∧ st'.decls = st.decls ∧ NmRd C s'.mem (S.step (.name n r)) f l st' ∧
      FInv hctx hA hX slot cmp B (S.step (.name n r)).nn env { P with fe := s'.mem } Lp Rl nn ty b s' I fs g lz c := by
  obtain ⟨A, e, hM⟩ := hN.mem
  obtain ⟨d1, d2, d3, d4⟩ := hn.sm hM.tab.dis hq
  have hg := hN.good.step hr h10
  have hD := hg.now
  rw [← d1, ← d2] at hD
  obtain ⟨st', a1, a2, a6, a3, a4, a5⟩ := name_apply hD hN.st hq hn.q0 hn.free hn.new hn.lt hl
  have t1 := hn.st.tab.n1
  refine ⟨st', a1, a6, a3, a4, a5, ⟨⟨A', e', by rw [← d1, ← d2, ← d3, ← d4]; exact hn.st⟩, hg, hN.inj, fun x h => ?_, by rw [← d3, ← d4]; exact a2, (hn.fr.same _ ?_).trans hN.w0⟩,
    h.names hn.fr.ffi (fun q hq => hn.fr.same q fun x => hq (.of x)) ⟨fun i j _ _ x => hN.inj i j (by rw [← hf]; exact x), by rw [← d1]; exact t1, fun i hi => ?_⟩⟩
  · obtain ⟨i, i1, i2⟩ := hN.kn x h
    exact ⟨i, Nat.lt_of_lt_of_le i1 (by rw [← d1]; exact hn.le), i2⟩
  · intro x
    have x := NmV.of x
    revert x; unfold NmV; decide
  · rw [← d1] at hi
    have w := watch_nat (c := i) (by have := hM.tab.n1; omega)
    have wd : C.dom (nmr i + 8) = true := hA _ (by rw [← rowW, w]; omega) (by rw [← rowW, w]; omega) (by rw [← rowW, w]; omega)
    refine ⟨s'.mem (nmr i + 8), by rw [rowW, ld64, ite_eq_left wd], fun h0 => ?_⟩
    by_cases c : i < S.nn
    · obtain ⟨w', w1, w2⟩ := h.nam.watch i c
      rw [rowW, ld64, ite_eq_left wd] at w1
      obtain rfl := Option.some.inj w1
      exact w2 (by rw [← hn.fr.rows i c]; exact h0)
    · rw [hf]
      have hno : ¬ (NM.L2.special (f i) = true ∨ f i ∈ watchedNames) := fun x => by
        obtain ⟨j, j1, j2⟩ := hN.kn _ x
        exact c (hN.inj _ _ j2 ▸ j1)
      exact ⟨by cases x : NM.L2.special (f i) with
        | true => exact absurd (.inl x) hno
        | false => rfl, fun x => hno (.inr x)⟩

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.name_after
