import ConPanqueque.T.Decl.Flags

/-!
# The context's environment exchanged for one answering alike

`sr_fe` / `specR_feI`: an environment with the same lookups, tables and literal word, its constants denoting,
stands for the context's in `SR` and the invariant (the twin's temporary pushes popped).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Decl

open ConPanqueque.T

section
variable {σ : Type}

theorem sr_fe {C : Ctx} {s : AState} {t : PState σ} (h : SR C s t) {fe : IFEnv} (hlit : litW fe = litW C.fe)
    (hden : EnvDen fe C.pins s.store) : SR (ctxFe C fe) s t := by
  obtain ⟨hH, hm1, hm2, hl⟩ := h.env
  exact ⟨h.rep, h.gdir, h.gfln, h.gfll, h.gfls, h.gfle, h.gkb, h.code, h.kbuf, h.memo, h.memoN, h.cache, h.mode,
    ⟨hH, hm1, hm2, by rw [show (ctxFe C fe).fe = fe from rfl, hlit]; exact hl⟩, h.pins, h.heap, h.twf, hden, h.floor,
    h.cok⟩

theorem specR_feI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {fe : IFEnv} (hlit : litW fe = litW C.fe)
    (hden : EnvDen fe C.pins s.store) (h : SpecR (Inv (ctxFe C fe) s Γ M D) c s m R) :
    SpecR (Inv C s Γ M D) c s m R := fun t ht =>
  h t ⟨sr_fe ht.sr hlit hden, ht.env, ht.mem, ht.decl⟩

end

/-- An environment over a known base, that base written in: `rw [← fe_setBase hb]` before `ctx_tr` lets it carry
a bundle that reads the base's literal names. -/
theorem fe_setBase {fe : IFEnv} {b : IFBase} (hb : fe.base = b) : { fe with base := b } = fe := by subst hb; rfl

/-- The knot's code table at another environment over the same base (its literal names are the base's). -/
theorem allCodes_fe {mode : ConLeche.CheckMode} {C : Ctx} {fe : IFEnv} (hb : fe.base = C.fe.base)
    (h : Comp.AllCodes mode C) : Comp.AllCodes mode (ctxFe C fe) where
  wcE := by ctx_tr h.wcE
  wb := by ctx_tr h.wb
  wc := by ctx_tr h.wc
  ib := by ctx_tr h.ib
  ibio := by ctx_tr h.ibio
  bq := by ctx_tr h.bq
  raw := by ctx_tr h.raw
  bs := by ctx_tr h.bs
  bg := by ctx_tr h.bg
  prc := by ctx_tr h.prc
  ljc := by ctx_tr h.ljc
  lbf := by ctx_tr h.lbf
  lits := by
    obtain ⟨r, hr⟩ := h.lits
    exact ⟨r, by show fe.base.lits = _; rw [hb]; exact hr⟩

theorem litsPinned_fe {fe fe' : IFEnv} {p : Pins} (hb : fe'.base = fe.base) (h : LitsPinned fe p) : LitsPinned fe' p := by
  unfold LitsPinned; rw [hb]; exact h

theorem crfCodes_fe {C : Ctx} {fe : IFEnv} (hb : fe.base = C.fe.base) (h : CrfCodes C) : CrfCodes (ctxFe C fe) :=
  ⟨h.ml, h.hml, h.hmi, h.self, h.leaf, h.mg, h.mp, litsPinned_fe hb h.lits⟩

end ConPanqueque.T.Decl
