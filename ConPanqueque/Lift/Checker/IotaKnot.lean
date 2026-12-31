import ConPanqueque.Lift.Checker.Iota
import ConPanqueque.Lift.Checker.IotaLvl

/-!
# the recursion of weak-head reduction with `iota`

`whnf_knot3` is `whnf_knot2` with `iota` proved, for the level store in memory.  `prepare_major`, `iota_case3` and `iota_certs` are still
contracts: they call inference and conversion.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps Atoms K Sub RuleEnt Orc6 whnfCore2 whnf2)

variable {σ : Type}

/-- The level services with `lparams`, for the level store in memory. -/
noncomputable def lvlInst (slot : Nat → Nat → Nat) : InstOps := instOps (lparOps (lvlOps slot))

theorem lvlInst_ok (slot : Nat → Nat → Nat) : (lvlInst slot).OK :=
  instOps_ok fun a a' ps i l => lparOps_ok (lvlOps_ok slot) (lvlOps_keepsInj slot) a a' ps i l

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Sx : Nat → NM.L2.Steps} {Sb : Nat → Sub} {O : Nat × Nat → Orc6}
  {Pm : Nat × Nat → Nat → Nat → K Nat} {Ce : Nat × Nat → RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool} {nn : Nat}

/-- **The recursion closed with `unfold` and `iota`.** -/
theorem whnf_knot3 {M : Nat} (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s)
    {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 (lvlOps slot) (Sb k) k) (hSp : ∀ k, (Sx k).proj = NM.L2.proj2 (Sb k))
    (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (hSd : ∀ k, (Sx k).delta = NM.L2.delta2 (lvlOps slot) (lvlInst slot) k)
    (hSb : ∀ i : Nat × Nat, (Sb i.1).iota (whnfCore2 (lvlOps slot) (Sx i.1) i.2 true) (whnf2 (lvlOps slot) (Sx i.1) i.2) =
      NM.L2.iota2 (lvlOps slot) (lvlInst slot) i.1 (O i) (Pm i) (Ce i))
    (hCt : CtRd (lvlSvc hctx hD hX slot S) T nn) (hDf : DefRd (lvlSvc hctx hD hX slot S) T nn (InstP C))
    (hRc : RecRd (lvlSvc hctx hD hX slot S) T nn (InstP C)) (hCr : CtorRd (lvlSvc hctx hD hX slot S) T nn) (hLit : ProjLitAt (lvlSvc hctx hD hX slot S) T Sb nn)
    (hI : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N →
      PrepAt (lvlSvc hctx hD hX slot S) T Pm nn N ∧ Case3At (lvlSvc hctx hD hX slot S) T O nn N ∧ CertsAt (lvlSvc hctx hD hX slot S) T Ce nn N)
    (hLi : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N → LitAt (lvlSvc hctx hD hX slot S) T Sx nn N)
    (hMw : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WfAt (lvlSvc hctx hD hX slot S) T Sx nn N → WgAt (lvlSvc hctx hD hX slot S) T Sx nn N → MwAt (lvlSvc hctx hD hX slot S) T Sx nn N) :
    ∀ N, N ≤ M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧ WfAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧
      WgAt (lvlSvc hctx hD hX slot S) T Sx nn N :=
  whnf_knot2 hctx (lvlOps_ok slot) (lvlInst_ok slot) hV hE hSx hSp hSu hSd hCt hDf (instAt_lvl hctx hD hX hX1 slot S _) hLit
    (fun N hN h1 h2 => iota_wp hctx (lvlOps_ok slot) (lvlInst_ok slot) hV hE hSb hCt hRc hCr (instAt_lvl hctx hD hX hX1 slot S _) (parAt_lvl hctx hD hX slot S)
      (llAt_lvl hctx hD hX slot S) rfl h1 (hI N hN h1 h2).1 (hI N hN h1 h2).2.1 (hI N hN h1 h2).2.2) hLi hMw
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lvlInst_ok
#print axioms ConPanqueque.Lift.Stores.whnf_knot3
