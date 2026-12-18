import ConPanqueque.T.ICacheOps
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# The level-substitution memo as a direct-mapped cache

Memo region `instLP` has the `instantiateList` cache's shape (`T/ICache.lean`): the twin's `instLPSet`
inserts with `instLCacheIns`.  Its keys are `(h, 0)`, so the offset word is the constant `0`.  These are
`T/ICacheOps.lean`'s get, set and clear at region `instLP`.
-/

namespace ConPanqueque.T

variable {σ : Type}

theorem sev_const0 (Γ : Env) : sev Γ (.const (0 : BitVec 64)) = some (BitVec.ofNat 64 0) := rfl

/-- `SR` after the `instLP` cache region alone changed. -/
theorem sr_icacheLP {C : Ctx} (hok : CtxOK C) {s : AState} {t u : PState σ} (hsr : SR C s t)
    (m' : Std.HashMap (EIdx × Nat) EIdx)
    (hfr : ∀ c, ¬ inR (C.mg (.e .instLP)) c → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs)
    (hg : u.globals = t.globals) (hc : u.code = t.code) (hcache : ICacheAt u (C.mg (.e .instLP)) m') :
    SR C { s with memos := memoUpd .instLP s.memos m' } u :=
  sr_upd_region hok (.e .instLP) hsr hfr hd hg hc rfl rfl
    (fun k' e => memoSel_upd_ne .instLP k' (fun x => e (by rw [x])) _ _)
    (fun k' _ => memoSelN_upd k' .instLP _ _)
    (fun k' e => by
      injection e with e; subst e
      show MemoAtE .instLP _ _ _ (memoSel .instLP (memoUpd .instLP s.memos _)); rw [memoSel_upd_same]; exact hcache)
    (fun k' e => by simp at e)
    (fun _ _ => mirrorEq_refl _) (fun _ e => by simp at e)
    (fun _ _ => by simp) (fun _ => by simp) (mirrorEq_refl _) (cachesOK_congr hsr.cok rfl ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- The twin's `instLPGet` at `(h, 0)`, as the cache's get. -/
theorem specR_icGetLP {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Option EIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x xh : MlS) (hxh : xh ≠ x) (h : EIdx) (hx : x ∈ D)
    (gh : Γ.get xh = some (Enc.idxW h))
    (hk : ∀ r, SpecR (Inv C s ((x, optW r) :: Γ) [] D) rest s (k r) R) :
    SpecR (Inv C s Γ M D) (icGetP (C.mg (.e .instLP)) x (vv xh) (.const 0) rest) s (instLPGet (h, 0) >>= k) R := by
  have run : (instLPGet (h, 0) >>= k) s = k (memoSel .instLP s.memos)[(h, 0)]? s := rfl
  refine specR_congr run ?_
  unfold icGetP
  refine specR_assignI x (icOffE (vv xh) (.const 0)) _ hx
    (sev_icOffE Γ _ _ h 0 (by simp [sev, vv, gh]) (sev_const0 Γ)) ?_
  refine specR_pre_assign x _ (fun _ => optW (memoSel .instLP s.memos)[(h, 0)]?) (fun t ht => ?_)
    (fun t ht => ht.decl x hx) (fun t ht => inv_set ht x _)
    (specR_mono (hk _) (fun t ht => inv_shadow x _ _ ht) (fun _ _ _ _ h => h))
  have hc : ICacheAt t (C.mg (.e .instLP)) (memoSel .instLP s.memos) := ht.sr.memo .instLP
  exact icGet_val t _ _ hc x (vv xh) (.const 0) h 0 (by decide) (ht.env x _ (by simp [Env.get]))
    (ev_vv t xh _ (ht.env xh _ (by simp [Env.get, hxh, gh]))) (eval_const t _)

/-- The twin's `instLPSet` at `(h, 0)`, as the cache's set. -/
theorem specR_icSetLP {β : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x xh xv : MlS) (hxh : xh ≠ x) (hxv : xv ≠ x) (h : EIdx) (r : EIdx) (hx : x ∈ D)
    (gh : Γ.get xh = some (Enc.idxW h)) (gv : Γ.get xv = some (Enc.idxW r))
    (hk : SpecR (Inv C { s with memos := memoUpd .instLP s.memos (instLCacheIns (memoSel .instLP s.memos) (h, 0) r) }
      ((x, BitVec.ofNat 64 (16 * icSlot (h, 0))) :: Γ) [] D) rest
      { s with memos := memoUpd .instLP s.memos (instLCacheIns (memoSel .instLP s.memos) (h, 0) r) } (k ()) R) :
    SpecR (Inv C s Γ M D) (icSetP (C.mg (.e .instLP)) x (vv xh) (.const 0) (vv xv) rest) s
      (instLPSet (h, 0) r >>= k) R := by
  unfold icSetP
  refine specR_assignI x _ _ hx (sev_icOffE Γ _ _ h 0 (by simp [sev, vv, gh]) (sev_const0 Γ)) ?_
  refine specR_bind (Q1 := fun _ s'' t =>
      s'' = { s with memos := memoUpd .instLP s.memos (instLCacheIns (memoSel .instLP s.memos) (h, 0) r) } ∧
      Inv C { s with memos := memoUpd .instLP s.memos (instLCacheIns (memoSel .instLP s.memos) (h, 0) r) }
        ((x, BitVec.ofNat 64 (16 * icSlot (h, 0))) :: Γ) [] D t) ?_ (fun a s'' => ?_)
  · intro t ht
    have hc : ICacheAt t (C.mg (.e .instLP)) (memoSel .instLP s.memos) := ht.sr.memo .instLP
    obtain ⟨u, he, hloc, hglob, hcode, hdom, hout, hc'⟩ := icSet_evalE t _ _ hc x xh (.const 0) xv h 0 r (by decide)
      (ht.env x _ (by simp [Env.get])) (ht.env xh _ (by simp [Env.get, hxh, gh]))
      (fun M => eval_const _ _) (ht.env xv _ (by simp [Env.get, hxv, gv]))
    right
    rw [he]
    refine ⟨rfl, (), _, rfl, rfl, sr_icacheLP hok ht.sr _ hout hdom hglob hcode hc', fun y w hy => ?_,
      fun _ _ hm => absurd hm (by simp), fun y hy => ?_⟩
    · show u.locals.lookup y = _; rw [hloc]; exact ht.env y w hy
    · show ∃ w, u.locals.lookup y = _; rw [hloc]; exact ht.decl y hy
  · intro t ⟨e, ht⟩; subst e; cases a; exact hk t ht

/-- A twin clear that empties the `instLP` memo (and may touch tables the port does not mirror), as the
cache's clear. -/
theorem specR_icClearLPG {β : Type} {C : Ctx} (hok : CtxOK C) (clearOp : AM Unit)
    {s s' : AState} (hclear : clearOp s = .ok ((), s')) (hst : s'.store = s.store) (hpn : s'.pins = s.pins)
    (hoE : ∀ k, k ≠ .instLP → memoSel k s'.memos = memoSel k s.memos)
    (hoN : ∀ k, memoSelN k s'.memos = memoSelN k s.memos) (hsame : memoSel .instLP s'.memos = ∅)
    (hoC : MirrorEq s'.caches s.caches) (hco : CachesOK s → CachesOK s')
    {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (hj : lJ0 ∈ D)
    (hk : SpecR (Inv C s' (Γ.kill [lJ0]) [] D) rest s' (k ()) R) :
    SpecR (Inv C s Γ M D) (.seq (icClearC (C.mg (.e .instLP))) rest) s (clearOp >>= k) R := by
  intro t ht
  have hc : ICacheAt t (C.mg (.e .instLP)) (memoSel .instLP s.memos) := ht.sr.memo .instLP
  rcases icClear_eval t _ _ hc with hs | ⟨u, he, hloc, hglob, hcode, hdom, hout, hc'⟩
  · exact Or.inl (seq_stop t _ rest hs)
  have hsr' : SR C s' u :=
    sr_upd_region hok (.e .instLP) ht.sr hout hdom hglob hcode hst hpn
      (fun k' e => hoE k' (fun x => e (by rw [x])))
      (fun k' _ => hoN k')
      (fun k' e => by injection e with e; subst e; rw [hsame]; exact hc')
      (fun k' e => by simp at e)
      (fun _ _ => hoC) (fun _ e => by simp at e) (fun _ _ => by simp) (fun _ => by simp) hoC (hco ht.sr.cok)
  rw [seq_normal rest he]
  rcases hk u (inv_after_clear ht hsr' (fun y _ => by rw [hloc]) (by rw [hloc]; exact ht.decl lJ0 hj)) with
    hs | ⟨w, hr', a, s'', hk', hR⟩
  · exact Or.inl hs
  refine Or.inr ⟨w, hr', a, s'', ?_, hR⟩
  show (do let r ← clearOp s; match r with | (a, s) => k a s) = _
  rw [hclear]; exact hk'

end ConPanqueque.T
