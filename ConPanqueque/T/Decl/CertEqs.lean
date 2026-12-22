import ConPanqueque.T.Decl.EnvGuards
import ConPanqueque.T.Comp.Entries
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `certifyEqs`

`certifyEqs(w, d)`: every equation of the pair list at `w` holds, by the knot's `defeq` at depth `d` (`2` for the
`Nat` operations, `3` for the byte array operations).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl.Gen
open ConPanqueque.V.Enc

set_option autoImplicit false

def gtW := ofString "gt_w"
def gtD := ofString "gt_d"
def gtX := ofString "gt_x"
def gtA := ofString "gt_a"
def gtB := ofString "gt_b"
def fCeq := ofString "certifyEqs"

def ceqParams : List MlS := [gtW, gtD]
def ceqBody : ProgHOL 64 := prologue [gtX, gtA, gtB] <|
  .ite (.cmp .equal (vv gtW) (.const 0)) ret1 <|
  ldC gtA gtW 0 <| ldC gtB gtW 1 <|
  callX gtX fD [.const (BitVec.ofNat 64 checkFuel), vv gtD, vv gtA, vv gtB] <| orF gtX <|
  ldC gtA gtW 2 <| callX gtX fCeq [vv gtA, vv gtD] (.return (vv gtX))

macro "qenv" : tactic => `(tactic| (
  simp +decide [sev, Env.get, ctxEnv, ceqParams] <;> try rfl))

/-- The knot's `defeq` at the checker's fuel, by its spec, at every later heap. -/
def DefeqFns (σ : Type) (mode : ConLeche.CheckMode) (C : Ctx) : Prop :=
  ∀ H, C.H <+: H → ∀ d a b, d < 2 ^ 63 →
    Fn (σ := σ) (ctxH C H) fD [BitVec.ofNat 64 checkFuel, BitVec.ofNat 64 d, Enc.idxW a, Enc.idxW b]
      (isDefEqCore mode C.fe checkFuel d a b) (PostB (ctxH C H))

section
variable {σ : Type}

theorem defeqFns_of (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C) (hs : C.side = false) : DefeqFns σ mode C := by
  intro H _ d a b hd
  have hk' : KCodes (ctxH C H) Comp.kBodies := by ctx_tr hk
  exact ⟨dParams, dE (ctxH C H), hk'.ed, by decide, rfl, fun s =>
    Comp.defeqTop ra mode (ctxOK_H hok H) hk' (by ctx_tr hac) hs s d hd a b⟩

/-- **`certifyEqs`**. -/
theorem ceq_fn {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C) (hf : DefeqFns σ mode C)
    (hc : C.code.lookup fCeq = some (ceqParams.map (fun p => (p, ShapeHOL.one)), ceqBody, .one)) (d : Nat) (hd : d < 2 ^ 63) :
    ∀ (L : List (EIdx × EIdx)) (w : BitVec 64) (H : List (BitVec 64)), C.H <+: H → PairList C.HB H w L →
      Fn (σ := σ) (ctxH C H) fCeq [w, BitVec.ofNat 64 d] (certifyEqs mode C.fe d L) (PostB (ctxH C H))
  | [], w, H, _, hl => by
    simp only [PairList] at hl; subst hl
    refine fn_of ceqParams _ hc (by decide) rfl (fun s => ?_)
    refine specR_prologue (postB_locals _) (Knot.params_none _ _ ceqParams _ (by decide) (by decide)) ?_
    exact specR_ifZ gtW (by qenv) (specR_retT (C := ctxH C H) H (List.prefix_refl _))
  | (a, b) :: L, w, H, hp, hl => by
    obtain ⟨o, w', rfl, h0, h1, h2, hL⟩ := hl
    refine fn_of ceqParams _ hc (by decide) rfl (fun s => ?_)
    refine specR_prologue (postB_locals _) (Knot.params_none _ _ ceqParams _ (by decide) (by decide)) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    refine specR_ifNZ gtW (w := cellA C o) (by qenv) (cell_ne hok hHN h0) ?_
    refine specR_ldCI (C := ctxH C H) gtA gtW o 0 _ (by decide) (by qenv) h0 ?_
    refine specR_ldCI (C := ctxH C H) gtB gtW o 1 _ (by decide) (by qenv) h1 ?_
    simp only [certifyEqs]
    refine specR_fnB (C := ctxH C H) (hf H hp d a b hd) gtX _ (by decide) ⟨rfl, by qenv, by qenv, by qenv, trivial⟩
      (fun r s1 H1 hp1 => ?_)
    refine specR_guardI (C := C) hp1 gtX get_cons_eq (fun _ => ?_)
    refine specR_ldCI (C := ctxH C H1) gtA gtW o 2 _ (by decide) (by qenv) (get_prefix h2 hp1) ?_
    exact specR_tailB (C := C) (H0 := H) (H := H1) hp1
      (ceq_fn hok hf hc d hd L w' H1 (hp.trans hp1) (pairList_mono hp1 L w' hL)) gtX _ (by decide) ⟨by qenv, by qenv, trivial⟩

end

end ConPanqueque.T.Decl
