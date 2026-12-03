import ConPanqueque.T.Ex.CapBlk
import ConPanqueque.T.Ex.AppendFn
import ConPanqueque.T.SubstLsTop
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `pushCapWord`: the capacity push as a callable function

The in-place push itself (`pushCP`, `pushC_spec`, `CapAt`, `CInv`) lives in `T/Ex/CapBlk.lean`, below
`getAppArgs`, which inlines it. Here: the function `pushCapWord`, its post `PostPC` and the call rule
`specR_callPC`.
-/

namespace ConPanqueque.T.ExPre
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExG

section
variable {σ : Type}

def fPushC := ofString "pushCapWord"
def pcBody (C : Ctx) : ProgHOL 64 := prologue appLocals (pushCP C)

/-- The post of `pushCapWord`: the new block, the frame (`H'` keeps the old image except, when the block was
not full, the old block's own footprint), and where the new block lies (in place, or fresh). -/
def PostPC (C : Ctx) (s : AState) (L oy c : Nat) (ys : List (BitVec 64)) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  s' = s ∧ ∃ H' o' c', w = cellA C o' ∧ C.H.length ≤ H'.length ∧
    (∀ j, j < C.H.length → H'[j]? ≠ C.H[j]? → L ≤ oy ∧ oy ≤ j ∧ j ≤ oy + c) ∧
    ((o' = oy ∧ c' = c) ∨ C.H.length ≤ o') ∧ CapAt H' L o' ys c' ∧ SR (ctxH C H') s' st

theorem postPC_locals (C : Ctx) (s : AState) (L oy c : Nat) : ∀ (a : List (BitVec 64)) w s' (st : PState σ)
    (Lc : HolFiniteMapExact MlS (ValueHOL 64)), PostPC C s L oy c a w s' st →
      PostPC C s L oy c a w s' { st with locals := Lc } :=
  fun _ _ _ _ _ ⟨h1, H', o', c', h2, h3, h4, h5, h6, h7⟩ =>
    ⟨h1, H', o', c', h2, h3, h4, h5, h6, sr_of_eq h7 rfl rfl rfl rfl⟩

theorem pc_spec (C : Ctx) (hok : CtxOK C) (s : AState) (L oy c : Nat) (xs : List (BitVec 64)) (xv : BitVec 64)
    (hL : L ≤ C.H.length) (hcap : CapAt C.H L oy xs c) :
    SpecR (σ := σ) (Pre C s (appParams.zip [cellA C oy, xv])) (pcBody C) s (pure (xs ++ [xv]))
      (PostPC C s L oy c) := by
  refine specR_prologue (postPC_locals C s L oy c) (app_none C _) ?_
  exact pushC_spec (H := C.H) C hok L oy c xs xv (by decide) (by simp +decide [Env.get, appParams, ctxEnv])
    (by simp +decide [Env.get, appParams, ctxEnv]) hcap hL (by simp +decide [Env.get, appParams, ctxEnv])
    (fun H' o' c' t hl hf hd hc hsr => ⟨rfl, H', o', c', rfl, hl, hf, hd, hc, hsr⟩)

/-- Calling `pushCapWord`. -/
theorem specR_callPC {β : Type} {C : Ctx} (hok : CtxOK C)
    (hcp : C.code.lookup fPushC = some (appParams.map (fun p => (p, ShapeHOL.one)), pcBody C, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (ey ex : ExpHOL 64) (L oy c : Nat)
    (xs : List (BitVec 64)) (xv : BitVec 64) (hx : x ∈ D) (hL : L ≤ C.H.length) (hcap : CapAt C.H L oy xs c)
    (hey : sev Γ ey = some (cellA C oy)) (hex : sev Γ ex = some xv)
    (hk : ∀ (H' : List (BitVec 64)) o' c', C.H.length ≤ H'.length →
      (∀ j, j < C.H.length → H'[j]? ≠ C.H[j]? → L ≤ oy ∧ oy ≤ j ∧ j ≤ oy + c) →
      ((o' = oy ∧ c' = c) ∨ C.H.length ≤ o') → CapAt H' L o' (xs ++ [xv]) c' →
      SpecR (Inv (ctxH C H') s ((x, cellA C o') :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fPushC [ey, ex]) rest) s m R := by
  refine specR_congr (m' := (pure (xs ++ [xv]) : AM (List (BitVec 64))) >>= fun _ => m) rfl ?_
  refine specR_callNIA x fPushC appParams [ey, ex] (pcBody C) [cellA C oy, xv] (by decide) rfl hx hcp
    ⟨hey, hex, trivial⟩
    (fun ys w s' st => (pure (xs ++ [xv]) : AM (List (BitVec 64))) s = .ok (ys, s') ∧ PostPC C s L oy c ys w s' st)
    (fun ys w s' H' => ys = xs ++ [xv] ∧ s' = s ∧ ∃ o' c', w = cellA C o' ∧ C.H.length ≤ H'.length ∧
      (∀ j, j < C.H.length → H'[j]? ≠ C.H[j]? → L ≤ oy ∧ oy ≤ j ∧ j ≤ oy + c) ∧
      ((o' = oy ∧ c' = c) ∨ C.H.length ≤ o') ∧ CapAt H' L o' ys c')
    (fun ys w s' st ⟨hrun, hs, H', o', c', hw, hl, hf, hd, hc, hsr⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨H', ⟨rfl, hs, o', c', hw, hl, hf, hd, hc⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu appParams _ rfl hlk)
      (pc_spec C hok s L oy c xs xv hL hcap)))
    (fun ys w s' H' ⟨hys, hs, o', c', hw, hl, hf, hd, hc⟩ => ?_)
  subst hys hs hw
  exact hk H' o' c' hl hf hd hc

end

end ConPanqueque.T.ExPre
