import ConPanqueque.T.Decl.Fn
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# One operation of a pin set

`divModOpAt(ops, i)`: the cell of the `i`-th operation of a pin set's list (`opsOf`).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def ntW := ofString "nt_w"
def ntI := ofString "nt_i"
def ntX := ofString "nt_x"

def nthBody : ProgHOL 64 := prologue [ntX] <|
  .ite (.cmp .equal (vv ntI) (.const 0)) (.return (vv ntW)) <|
  .seq (.assign .local ntX (.load .one (.op .add [vv ntW, .const 24]))) <|
  callX ntX fNth [vv ntX, .op .sub [vv ntI, .const 1]] (.return (vv ntX))

section
variable {σ : Type}

def PostOp (C : Ctx) (a : OpPins) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  OpCell C.HB C.H w a ∧ SR C s' st

/-- A call the twin does not make: the callee's word is a pure value. -/
theorem specR_callPv {α β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64)) (a : α)
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (Rf : α → BitVec 64 → AState → PState σ → Prop) (Qx : α → BitVec 64 → AState → List (BitVec 64) → Prop)
    (hRf : ∀ a w s' st, Rf a w s' st → ∃ H', C.H <+: H' ∧ Qx a w s' H' ∧ SR (ctxH C H') s' st)
    (hB : ∀ u : PState σ, SR C s u → (∀ a v, (a, v) ∈ M → u.memaddrs a ∧ u.memory a = .word v) →
      (∀ i (hi : i < ps.length), u.locals.lookup ps[i] = some (.val (.word (vs[i]'(by omega))))) →
      SpecR (· = u) B s (pure a : AM α) Rf)
    (hk : ∀ w H', C.H <+: H' → Qx a w s H' → SpecR (Inv (ctxH C H') s ((x, w) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s m R := by
  refine specR_congr (m' := (pure a : AM α) >>= fun _ => m) rfl ?_
  refine specR_callNIH x f ps es B vs hnd hl hx hC hes
    (fun b w s' st => (pure a : AM α) s = .ok (b, s') ∧ Rf b w s' st) (fun b w s' H' => b = a ∧ s' = s ∧ Qx b w s' H')
    (fun b w s' st ⟨hrun, hr⟩ => by
      obtain ⟨hb, hs⟩ : a = b ∧ s = s' := by simpa [pure, StateT.pure, Except.pure] using hrun
      obtain ⟨H', hp, hq, hsr⟩ := hRf b w s' st hr
      exact ⟨H', hp, ⟨hb.symm, hs.symm, hq⟩, hsr⟩)
    (fun u hu h1 h2 => specR_run (hB u hu h1 h2))
    (fun b w s' H' hp ⟨hb, hs, hq⟩ => by subst hb hs; exact hk w H' hp hq)

theorem nth_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fNth = some ([ntW, ntI].map (fun p => (p, ShapeHOL.one)), nthBody, .one)) :
    ∀ (i : Nat) (L : List OpPins) (w : BitVec 64) (s : AState) (hi : i < L.length), i < 2 ^ 63 → OpsRep C.HB C.H w L →
      SpecR (σ := σ) (Pre C s ([ntW, ntI].zip [w, BitVec.ofNat 64 i])) nthBody s (pure L[i]) (PostOp C)
  | i, [], w, s, hi, _, _ => absurd hi (by simp)
  | 0, (p, prf, tp) :: L, w, s, _, _, hr => by
    obtain ⟨o, w1, w2, w', rfl, h0, h1, h2, h3, h4, h5, h6⟩ := hr
    refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩)
      (Knot.params_none C [ntX] [ntW, ntI] _ (by decide) (by decide)) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ctxEnv]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ _ (by simp +decide [sev, Env.get, ctxEnv]) (fun t ht =>
      ⟨⟨o, w1, w2, rfl, h0, h1, h2, h3, h4⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | i + 1, (p, prf, tp) :: L, w, s, hi, h8, hr => by
    obtain ⟨o, w1, w2, w', rfl, h0, h1, h2, h3, h4, h5, h6⟩ := hr
    refine specR_prologue (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩)
      (Knot.params_none C [ntX] [ntW, ntI] _ (by decide) (by decide)) ?_
    have hne : BitVec.ofNat 64 (i + 1) ≠ 0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := C) ntX _ (o + 3) _ h5 (by decide)
      (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add_ofNat C o 3) ?_
    refine specR_callPv (C := C) ntX fNth [ntW, ntI] [vv ntX, .op .sub [vv ntI, .const 1]] nthBody
      [w', BitVec.ofNat 64 i] (L[i]'(by simp at hi; omega)) (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, ctxEnv]; exact Ex.ofNat_succ_sub_one i, trivial⟩
      (PostOp C) (fun a w _ H' => H' = C.H ∧ OpCell C.HB C.H w a)
      (fun a w s' st ⟨hc', hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, hc'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [ntW, ntI] _ rfl hlk)
        (nth_spec C hok hc i L w' s (by simp at hi; omega) (by omega) h6))
      (fun w H' _ ⟨eH, hw⟩ => ?_)
    subst eH
    exact specR_returnI _ w (by simp +decide [sev, Env.get]) (fun t ht => ⟨by simpa using hw, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
