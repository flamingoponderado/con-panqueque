import ConPanqueque.T.Str.Parts
import ConRon.Bridge.Grind
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# The typed views `viewLit`, `viewConst`, `viewApp`

`nodeP x rest`: view the node of handle `x`, then `rest`.  At a handle of the right tag it is the twin's typed
view, which always answers: the program stops where the handle is dangling.
-/

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big

theorem litView {st : EStore} {i : EIdx} {l : ConLeche.Literal}
    (htg : i.tag = ETag.lit) (h : st.view i = some (.lit l)) : st.viewLit i = some l := by
  cases hc : st.viewLit i with
  | some l' =>
    have := ConRon.Bridge.view_of_viewLit htg hc
    rw [h] at this; cases this; rfl
  | none =>
    exfalso
    revert h hc
    simp only [EStore.view, EStore.viewLit, EStore.persGetLit]
    split <;> [skip; split] <;> simp [ETables.get, ETables.getLit, htg] <;>
      (try simp only [show ETag.lit ≠ ETag.bvar by decide, show ETag.lit ≠ ETag.fvar by decide,
        show ETag.lit ≠ ETag.sort by decide, show ETag.lit ≠ ETag.const by decide, show ETag.lit ≠ ETag.app by decide,
        show ETag.lit ≠ ETag.lam by decide, show ETag.lit ≠ ETag.forallE by decide, show ETag.lit ≠ ETag.letE by decide,
        ite_false]) <;> intro h1 h2 <;> (try rw [Option.map_eq_none_iff] at h2) <;> (try rw [h2] at h1) <;> simp at h1

theorem constView {st : EStore} {i : EIdx} {n : NIdx} {us : LsIdx}
    (htg : i.tag = ETag.const) (h : st.view i = some (.const n us)) : st.viewConst i = some (n, us) := by
  cases hc : st.viewConst i with
  | some p =>
    obtain ⟨n', us'⟩ := p
    have := ConRon.Bridge.view_of_viewConst htg hc
    rw [h] at this; cases this; rfl
  | none =>
    exfalso
    revert h hc
    simp only [EStore.view, EStore.viewConst, EStore.persGetConst]
    split <;> [skip; split] <;> simp [ETables.get, ETables.getConst, htg] <;>
      (simp only [show ETag.const ≠ ETag.bvar by decide, show ETag.const ≠ ETag.fvar by decide,
        show ETag.const ≠ ETag.sort by decide, ite_false]; intro h1 h2; rw [h2] at h1; simp at h1)

theorem appView {st : EStore} {i f a : EIdx}
    (htg : i.tag = ETag.app) (h : st.view i = some (.app f a)) : st.viewApp i = some (f, a) := by
  cases hc : st.viewApp i with
  | some p =>
    obtain ⟨f', a'⟩ := p
    have := ConRon.Bridge.view_of_viewApp htg hc
    rw [h] at this; cases this; rfl
  | none =>
    exfalso
    revert h hc
    simp only [EStore.view, EStore.viewApp, EStore.persGetApp]
    split <;> [skip; split] <;> simp [ETables.get, ETables.getApp, htg] <;>
      (simp only [show ETag.app ≠ ETag.bvar by decide, show ETag.app ≠ ETag.fvar by decide,
        show ETag.app ≠ ETag.sort by decide, show ETag.app ≠ ETag.const by decide, ite_false]; intro h1; split at h1 <;> simp_all <;> intro h2 <;> simp_all)

def vwLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn]

/-- View the node of handle `x`. -/
def nodeP (x : MlS) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv x)) (.seq eViewP rest))

/-- The environment after a view of `h` at the row `P`. -/
def vwΓ (C : Ctx) (h : EIdx) (v : ENodeView) (P : BitVec 64) (Γ : Env) : Env :=
  (lRp, P) :: (lRn, BitVec.ofNat 64 (encEView v).length) :: (lDt, BitVec.ofNat 64 h.tier.toNat) ::
    (lDg, BitVec.ofNat 64 v.tagN) :: (lDi, BitVec.ofNat 64 h.idxNat) :: (lDh, Enc.idxW h) :: (lFl, C.FLe) :: Γ

theorem vwΓ_get {C : Ctx} {h : EIdx} {v : ENodeView} {P : BitVec 64} {Γ : Env} (y : MlS) (hy : y ∉ vwLocals) :
    (vwΓ C h v P Γ).get y = Γ.get y := by
  simp only [vwLocals, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  simp [vwΓ, Env.get, hy]

section
variable {σ : Type}

theorem specR_nodeI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (h : EIdx)
    (hx : Γ.get x = some (Enc.idxW h)) (hxF : x ≠ lFl) (hfl : Γ.get lFle = some C.FLe) (hdir : Γ.get lDir = some C.L.DIR)
    (hD : lFl ∈ D ∧ lDh ∈ D ∧ lDt ∈ D ∧ lDg ∈ D ∧ lDi ∈ D ∧ lRp ∈ D ∧ lRn ∈ D)
    (hk : ∀ v P, s.store.view h = some v → v.tagN = h.tag.toNat → (encEView v).length < 2 ^ 61 →
      SpecR (Inv C s (vwΓ C h v P Γ) (wordsAt P (encEView v) ++ M) D) rest s m R) :
    SpecR (Inv C s Γ M D) (nodeP x rest) s m R := by
  refine specR_assignI lFl (vv lFle) C.FLe hD.1 (by simpa using hfl) ?_
  refine specR_assignI lDh (vv x) (Enc.idxW h) hD.2.1 (by simp [hxF, hx]) ?_
  exact specR_viewP h (by simp) (by simp +decide [Env.get]) (by simp +decide [Env.get, hdir]) hD.2.2
    hk

theorem specR_litNodeI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Option ConLeche.Literal → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (h : EIdx)
    (htg : h.tag = ETag.lit)
    (hx : Γ.get x = some (Enc.idxW h)) (hxF : x ≠ lFl) (hfl : Γ.get lFle = some C.FLe) (hdir : Γ.get lDir = some C.L.DIR)
    (hD : lFl ∈ D ∧ lDh ∈ D ∧ lDt ∈ D ∧ lDg ∈ D ∧ lDi ∈ D ∧ lRp ∈ D ∧ lRn ∈ D)
    (hk : ∀ l P, s.store.view h = some (.lit l) → (Enc.encLit ⟨l⟩).length < 2 ^ 61 →
      SpecR (Inv C s (vwΓ C h (.lit l) P Γ) (wordsAt P (Enc.encLit ⟨l⟩) ++ M) D) rest s (k (some l)) R) :
    SpecR (Inv C s Γ M D) (nodeP x rest) s (viewLit h >>= k) R := by
  refine specR_nodeI x h hx hxF hfl hdir hD (fun v P hv ht hln => ?_)
  obtain ⟨l, rfl⟩ := tagN_lit (v := v) (by rw [ht, htg]; rfl)
  exact specR_runBind (show ConRon.Arena.viewLit h s = .ok (some l, s) by
    show Except.ok (s.store.viewLit h, s) = _; rw [litView htg hv]) (hk l P hv hln)

theorem specR_constNodeI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Option (NIdx × LsIdx) → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (h : EIdx)
    (htg : h.tag = ETag.const)
    (hx : Γ.get x = some (Enc.idxW h)) (hxF : x ≠ lFl) (hfl : Γ.get lFle = some C.FLe) (hdir : Γ.get lDir = some C.L.DIR)
    (hD : lFl ∈ D ∧ lDh ∈ D ∧ lDt ∈ D ∧ lDg ∈ D ∧ lDi ∈ D ∧ lRp ∈ D ∧ lRn ∈ D)
    (hk : ∀ n us P, s.store.view h = some (.const n us) →
      SpecR (Inv C s (vwΓ C h (.const n us) P Γ) (wordsAt P [Enc.idxW n, Enc.idxW us] ++ M) D) rest s (k (some (n, us))) R) :
    SpecR (Inv C s Γ M D) (nodeP x rest) s (viewConst h >>= k) R := by
  refine specR_nodeI x h hx hxF hfl hdir hD (fun v P hv ht hln => ?_)
  obtain ⟨n, us, rfl⟩ := UD.tagN_const (v := v) (by rw [ht, htg]; rfl)
  exact specR_runBind (show ConRon.Arena.viewConst h s = .ok (some (n, us), s) by
    show Except.ok (s.store.viewConst h, s) = _; rw [constView htg hv]) (hk n us P hv)

theorem specR_appNodeI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Option (EIdx × EIdx) → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (h : EIdx)
    (htg : h.tag = ETag.app)
    (hx : Γ.get x = some (Enc.idxW h)) (hxF : x ≠ lFl) (hfl : Γ.get lFle = some C.FLe) (hdir : Γ.get lDir = some C.L.DIR)
    (hD : lFl ∈ D ∧ lDh ∈ D ∧ lDt ∈ D ∧ lDg ∈ D ∧ lDi ∈ D ∧ lRp ∈ D ∧ lRn ∈ D)
    (hk : ∀ f a P, s.store.view h = some (.app f a) →
      SpecR (Inv C s (vwΓ C h (.app f a) P Γ) (wordsAt P [Enc.idxW f, Enc.idxW a] ++ M) D) rest s (k (some (f, a))) R) :
    SpecR (Inv C s Γ M D) (nodeP x rest) s (viewApp h >>= k) R := by
  refine specR_nodeI x h hx hxF hfl hdir hD (fun v P hv ht hln => ?_)
  obtain ⟨f, a, rfl⟩ := tagN_app (v := v) (by rw [ht, htg]; rfl)
  exact specR_runBind (show ConRon.Arena.viewApp h s = .ok (some (f, a), s) by
    show Except.ok (s.store.viewApp h, s) = _; rw [appView htg hv]) (hk f a P hv)

/-- The `app` tag test at any variable. -/
theorem specR_appTagI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (h : EIdx) (hh : Γ.get x = some (Enc.idxW h))
    (h1 : h.tag = 4 → SpecR (Inv C s Γ M D) c1 s m R) (h2 : h.tag ≠ 4 → SpecR (Inv C s Γ M D) c2 s m R) :
    SpecR (Inv C s Γ M D) (.ite (isAppE (vv x)) c1 c2) s m R :=
  specR_ifI _ _ (Ex2.sev_isApp Γ x _ hh) (fun e => h1 ((isApp_iff h).mp e))
    (fun e => h2 (fun t => by have := (isApp_iff h).mpr t; exact this e))

/-- A handle-returning call that may grow the heap; the continuation stays at the caller's image. -/
theorem callK_spec {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM EIdx} {k : EIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hspec : SpecR (Pre (σ := σ) C s (ps.zip vs)) B s m (PostK C))
    (hk : ∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: Γ) [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s (m >>= k) R :=
  ILP.callE_spec x f ps es B vs hnd hl hx hC hes
    (specR_mono hspec (fun _ h => h) (fun _ _ _ _ ⟨_, hp, hw, h⟩ => ⟨hw, sr_weakenH h hp⟩)) hk

end

end ConPanqueque.T.Str
