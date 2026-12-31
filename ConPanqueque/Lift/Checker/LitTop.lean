import ConPanqueque.Lift.Checker.ProjLitWp

/-!
# the recursion with literals

**`whnf_tower4`** is `whnf_tower3` with the four assumptions about literals proved.  `tabs4_ok`: the tables of the engine with the configuration.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open NM.L2 (LitOps LvlOps LvlCmp)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {Lp : Nat → Nat} {Rl : Nat → W} {cmp : LvlCmp}

theorem succRd_of {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (hG : CfgIn C T) : SuccRd (lvlSvc hctx hD hX slot S) T nn := fun _ _ _ _ _ h =>
  have q := (hG h.tab).succ
  ⟨_, q.1.1, q.1.2, q.2⟩

/-- **The recursion at the proved machine**, with literals: what is left is inference and conversion. -/
theorem whnf_tower4 {M : Nat} {lo : LvlOps} (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S))
    {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hL : LeqIn C T)
    (hA : ArIn T) (hC : ClsIn (lvlSvc hctx hD hX slot S) T nn (lvlInst slot) cmp) (hG : CfgIn C T) (hDb : DomB C) (hBl : DomBl C) (hDs : Big.DomS C)
    (hI : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N →
      WnAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N →
      InferAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N ∧ ConvAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N ∧
      PrfAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N ∧
      CnvAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N ∧ ChkAt (lvlSvc hctx hD hX slot S) T (towO (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N)
    (hMw : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N → WfAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N → WgAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N → MwAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N) :
    ∀ N, N ≤ M → WhAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N ∧
      WfAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N ∧
      WgAt (lvlSvc hctx hD hX slot S) T (towSx (lvlOps slot) (lvlInst slot) litOps lo cmp) nn N :=
  whnf_tower3 hcmp hX1 hV hT hL hA hC (succRd_of hG) (litCtorAt_of hV hG hDb hDs) (projLitAt_of hV hG hDb hBl hDs hT.rd fun _ _ _ _ => rfl) hI
    (fun _ _ _ h => litAt_of (ops := lvlOps slot) hV hG hDb hBl hDs hT.mj hT.rd (fun _ _ _ => rfl) h) hMw
end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.whnf_tower4
