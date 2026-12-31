import ConPanqueque.Lift.Trial.MTab
import ConPanqueque.Lift.Trial.Tabs

/-!
# Trial: the machine's memory changes

**`EPre.mput`**: the engine's invariant when only the words of the head machine change, with what is pinned there from now on.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}

/-- **The machine's memory changes**, and what is pinned there. -/
theorem EPre.mput (hV : EnvN (lvlSvc hctx hD hX slot S)) (hI : MIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hφ : SameF s.ffi s'.ffi) {ms : MStore}
    (hm : ∀ q, ¬ MaOwn q → s'.mem q = s.mem q) (hi : MInv C ms s'.mem I fs) : EPre (lvlSvc hctx hD hX slot S) T nn (ty.mpin ms) b s' I fs := by
  have hJ := hI.put h.tab hφ h.wf hm hi
  obtain ⟨⟨cells, h1, h2⟩, h3, -⟩ := (h.own (T' := svcTrue _) (s' := s') hV hφ (O := MaOwn) (fun q hq => by
    obtain ⟨-, b, c⟩ := hq.out
    have e5 := GSS_nat
    have e6 := GEP_nat
    have e7 : SSBn = 143881404416 := rfl
    unfold MaOwn at hq
    refine ⟨?_, fun x => by have := x.imp LvA.num Lit.LtA.num; omega, b, c⟩
    rintro (x | x | x | x | x | x | x | rfl | rfl)
    · have := x.cases; omega
    · unfold AreaC at x; omega
    · unfold AreaN at x; omega
    · unfold AreaFC at x; omega
    · unfold AreaL at x; omega
    · unfold AreaK at x; omega
    · unfold AreaT at x; omega
    · omega
    · omega) hm trivial).pre
  obtain ⟨S0, F, hM⟩ := h1.evm.mach
  exact ⟨⟨cells, ⟨⟨⟨S0, F, { hM with pool := ⟨hM.pool.le, hM.pool.rd⟩, col := ⟨hM.col.rd, hM.col.zero, hM.col.lrd⟩ }⟩, h1.evm.far, h1.evm.frc, h1.evm.nod, h1.evm.lc, h1.evm.kv, h1.evm.lvl,
    h1.evm.ss, h1.evm.hint⟩, h1.evc, h1.top, h1.wf, h1.cok⟩, h2⟩, { h3 with }, hJ⟩

end ConPanqueque.Lift.Stores
