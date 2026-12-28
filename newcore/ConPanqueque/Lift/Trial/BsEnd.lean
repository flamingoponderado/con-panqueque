import ConPanqueque.Lift.Trial.BasPins

/-!
# Trial: the end of one of the program's own texts

**`Bs.fin`**: `aux_end` leaves the state between two texts, with no expression and only the level zero.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- No level but the first is known by a list. -/
def L1z (C : Ctx) (m : W → W) : Prop := ∀ i, 1 ≤ i → i < 134217728 → ld32 C m (ll1A i) = some 0

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {s s' : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State}
  {NE NL : Nat} {et : IdTable Expr} {lt : IdTable Level} {Q : W → St σ → Prop}

/-- **Nothing of the text is known any more.** -/
theorem Bs.clear (h : Bs R S s slot B P nn ty I fs NE NL et lt) (hφ : SameF s.ffi s'.ffi) (o : ∀ q, ¬ StW q → s'.mem q = s.mem q)
    (c1 : s'.mem 68719483136 = 0) (c3 : s'.mem 68719483152 = 1) (l0 : ld32 C s'.mem (ll1A 0) = ld32 C s.mem (ll1A 0)) (l1 : L1z C s'.mem) :
    Bs R S s' slot B { P with fe := s'.mem } nn ty I fs 0 1 {} (IdTable.singleton .zero) := by
  have bd := h.inv.nam.bd
  obtain ⟨A, e, hM⟩ := h.tab
  refine ⟨h.inv.between hφ o, h.name, h.nl, ⟨A, e, hM.frame R.hA fun q hq => o q fun x => ?_⟩, fun i hi => ⟨?_, (h.ix i hi).2⟩, h.z, h.nd, h.inj, h.kn, (o _ (by unfold StW RkW; decide)).trans h.w0,
    ⟨c1, by decide, fun _ => .bvar 0, ⟨rfl, Std.HashMap.isEmpty_empty, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ?_,
    clsT_congr h.cls fun q q1 q2 => o q fun x => by unfold StW RkW at x; omega⟩
  · unfold StW RkW at x
    rcases hq with hq | hq | hq | hq
    · omega
    · omega
    · have := ownN hq; omega
    · omega
  · have e := nmxA_nat (i := i) (by omega); have a := align8_toNat (nmxA i)
    exact (ld32_congr (by omega) (o _ fun x => by unfold StW RkW at x; omega)).trans (h.ix i hi).1
  · obtain ⟨g, d, g1, g2, g3, -⟩ := h.lv.ex
    have g0 : g 0 = .zero := Option.some.inj ((g1.get? h.lv.pos).symm.trans h.lv.zero)
    refine ⟨c3, by decide, by decide, rfl, fun _ => .zero, fun _ => d 0, ⟨rfl, Std.HashMap.isEmpty_empty, fun i hi => ?_⟩, fun i hi => ?_, fun i hi => ?_, l1⟩
    · obtain rfl := Nat.lt_one_iff.mp hi; rfl
    · obtain rfl := Nat.lt_one_iff.mp hi
      obtain ⟨a1, a2, a3⟩ := g2 0 h.lv.pos
      have e := lvxA_nat (i := 0) (by omega); have a := align8_toNat (lvxA 0)
      exact ⟨(ld32_congr (by omega) (o _ fun x => by unfold StW RkW at x; omega)).trans a1, a2, a3.trans g0⟩
    · obtain rfl := Nat.lt_one_iff.mp hi
      obtain ⟨x, x0, x1, x2⟩ := g3 0 h.lv.pos
      exact ⟨x, x0, l0.trans x1, fun c => by have := x2 c; rwa [g0] at this⟩

/-- **`aux_end`**, between two texts. -/
theorem Bs.fin (h : Bs R S s slot B P nn ty I fs NE NL et lt)
    (hK : ∀ s', AeP C s s' → L1z C s'.mem → Bs R S s' slot B { P with fe := s'.mem } nn ty I fs 0 1 {} (IdTable.singleton .zero) → Q 0 s') : wp (Nm.l_aux_end C) Q X s := by
  obtain ⟨g, d, g1, g2, g3, g4⟩ := h.lv.ex
  exact aux_end_wp R.hA h.lv.cnt h.lv.pos h.lv.lim g4 fun s' a => hK s' a a.l1 (h.clear (by rw [a.ffi]; exact .refl _) (fun q hq => a.out q fun c => hq c.st) a.nie a.nlv a.l0 a.l1)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.Bs.fin
