import ConPanqueque.T.LvlLeqCore
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `leqX`, the exact comparison

`leqCore`; and where that says no while an `imax` is left, a split on the parameter `lvlSpl` finds.
-/

namespace ConPanqueque.T.LLeq
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExM ConPanqueque.T.LEq
open ConPanqueque.T.NEq ConPanqueque.T.LComb ConPanqueque.T.LSimp ConPanqueque.T.LSub

def fLeqX := ofString "lvlLeqX"
def fXc := ofString "lvlXCases"

def leqXSplit : ProgHOL 64 :=
  .seq (.call (some (some (.local, lW), none)) fXc
      [.op .sub [vv pFu, .const 1], .op .sub [vv lW, .const 1], vv pLa, vv pLb, .const 0]) (.return (vv lW))

def leqXBody : ProgHOL 64 :=
  prologue leqLocals
  (.ite (eqC pFu 0) (retK 0)
  (.seq (.call (some (some (.local, lV), none)) fLeq [.const (BitVec.ofNat 64 10000), vv pLa, vv pLb, .const 0])
  (.ite (eqC lV 0) (retK 0) (.ite (eqC lV 2) (retK 2)
  (.seq (.call (some (some (.local, lW), none)) fSpl [vv pLa])
  (.ite (eqC lW 0)
    (.seq (.call (some (some (.local, lW), none)) fSpl [vv pLb]) (.ite (eqC lW 0) (retK 1) leqXSplit))
    leqXSplit))))))

/-- The code `leqX` runs besides `leqCore`'s. -/
structure LvlXC (C : Ctx) : Prop where
  zp : C.code.lookup fZp = some ([(pLa, .one)], zpBody, .one)
  spl : C.code.lookup fSpl = some ([(pLa, .one)], splBody, .one)
  xc : C.code.lookup fXc = some (bcParams.map (fun p => (p, ShapeHOL.one)), bcBodyG fLeqX C, .one)
  leqX : C.code.lookup fLeqX = some (leqParams.map (fun p => (p, ShapeHOL.one)), leqXBody, .one)

theorem iW_zero : iW 0 = 0 := by decide

theorem leqX_zero (l r : ConLeche.Level) : LvlAlg.leqX 0 l r = none := rfl

/-- `leqX` once `leqCore` has said no. -/
def leqXTail (n : Nat) (l r : ConLeche.Level) : Option Bool :=
  if LvlAlg.hasImax l || LvlAlg.hasImax r then
    match (if LvlAlg.hasImax l then LvlAlg.splitParam l else LvlAlg.splitParam r) with
    | none => none
    | some p => splitF (fun a b _ => LvlAlg.leqX n a b) p l r 0
  else some false

theorem leqX_succ (n : Nat) (l r : ConLeche.Level) :
    LvlAlg.leqX (n + 1) l r = match LvlAlg.leqCore 10000 l r 0 with
      | none => none
      | some true => some true
      | some false => leqXTail n l r := by
  rw [LvlAlg.leqX]
  show (match LvlAlg.leqCore 10000 l r 0 with | none => _ | some true => _ | some false => _) = _
  rcases LvlAlg.leqCore 10000 l r 0 with _ | _ | _
  · rfl
  · simp only [leqXTail, splitF]
    by_cases h : (LvlAlg.hasImax l || LvlAlg.hasImax r) = true
    · rw [ite_eq_left h, ite_eq_left h]
      rcases (if LvlAlg.hasImax l = true then LvlAlg.splitParam l else LvlAlg.splitParam r) with _ | p
      · rfl
      · dsimp only
        rcases LvlAlg.leqX n (LvlAlg.simplify (ConLeche.Level.subst [p] [.zero] l)) _ with _ | _ | _ <;> rfl
    · rw [ite_eq_right h, ite_eq_right h]
  · rfl

section
variable {σ : Type}

theorem leqXAll (C : Ctx) (hok : CtxOK C)
    (hcS : C.code.lookup fSubst = some (substParams.map (fun p => (p, ShapeHOL.one)), substBody C, .one))
    (hcN : C.code.lookup fNeq = some ([(pNa, .one), (pNb, .one)], neqBody, .one))
    (hcM : C.code.lookup fSimp = some ([(pLa, .one)], simpBody C, .one))
    (hcZn : C.code.lookup fNz = some ([(pLa, .one)], nzBody, .one))
    (hcC : C.code.lookup fComb = some ([(pLa, .one), (pLb, .one)], combBody C, .one))
    (hcB : C.code.lookup fByC = some (bcParams.map (fun p => (p, ShapeHOL.one)), bcBody C, .one))
    (hcI : C.code.lookup fITag = some ([(pLa, .one)], itagBody, .one))
    (hcR : C.code.lookup fImax = some (leqParams.map (fun p => (p, ShapeHOL.one)), imBody C, .one))
    (hcE : C.code.lookup fLvlEq = some ([(pLa, .one), (pLb, .one)], lvlEqBody, .one))
    (hcT : C.code.lookup fRest = some (leqParams.map (fun p => (p, ShapeHOL.one)), restBody, .one))
    (hcL : C.code.lookup fLeq = some (leqParams.map (fun p => (p, ShapeHOL.one)), leqBody, .one))
    (hcX : LvlXC C) :
    ∀ n, n < 2 ^ 62 → RecLeqG (σ := σ) C leqXBody n (fun l r _ => LvlAlg.leqX n l r) := by
  have RL := leq_all (σ := σ) C hok hcS hcN hcM hcZn hcC hcB hcI hcR hcE hcT hcL 10000 (by decide)
  intro n
  induction n with
  | zero =>
    intro _ H l r wl wr d s hl hr hd
    refine specR_prologue (postOB_locals _) (params_noneQ _ _) ?_
    refine specR_ifEq pFu 0 0 (by decide) (by decide) (by simp +decide [ctxEnv, leqParams]) (fun _ => ?_)
      (fun h => absurd rfl h)
    exact specR_retOB 0 _ rfl
  | succ n ih =>
    intro hn H l r wl wr d s hl hr hd
    have ihn := ih (by omega)
    refine specR_prologue (postOB_locals _) (params_noneQ _ _) ?_
    refine specR_ifEq pFu (n + 1) 0 (by omega) (by decide) (by simp +decide [ctxEnv, leqParams]) (fun h => absurd h (by omega))
      (fun _ => ?_)
    show SpecR _ _ _ (pure (LvlAlg.leqX (n + 1) l r)) _
    rw [leqX_succ]
    refine specR_congr (m' := pure (LvlAlg.leqCore 10000 l r 0) >>= fun o => pure (match o with
      | none => none
      | some true => some true
      | some false => leqXTail n l r)) (by simp) ?_
    refine callOB_spec (C := ctxH C H) lV fLeq leqParams [.const (BitVec.ofNat 64 10000), vv pLa, vv pLb, .const 0] leqBody
      [BitVec.ofNat 64 10000, wl, wr, iW 0] (by decide) rfl (by decide) hcL
      ⟨rfl, by simp +decide [ctxEnv, leqParams], by simp +decide [ctxEnv, leqParams], by rw [iW_zero]; rfl, trivial⟩ _
      (RL H l r wl wr 0 s hl hr (by decide)) ?_
    rcases LvlAlg.leqCore 10000 l r 0 with _ | b0
    · refine specR_ifI _ 1 (by simp +decide [eqC, sev, obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_retOB 0 _ rfl) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by cases b0 <;> simp +decide [eqC, sev, obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    cases b0
    rotate_left
    · refine specR_ifI _ 1 (by simp +decide [eqC, sev, obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_retOB 2 _ rfl) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [eqC, sev, obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    -- the split, once a parameter is at hand
    have hsp : ∀ (Γ : Env) (w : BitVec 64) (p : ConLeche.Name), Γ.get lW = some w → IsNm s p w →
        Γ.get pFu = some (BitVec.ofNat 64 (n + 1)) → Γ.get pLa = some wl → Γ.get pLb = some wr →
        leqXTail n l r = splitF (fun a b _ => LvlAlg.leqX n a b) p l r 0 →
        SpecR (Inv (σ := σ) (ctxH C H) s Γ [] DQ) leqXSplit s (pure (leqXTail n l r)) (PostOB (ctxH C H)) := by
      intro Γ w p gW hnm gF gA gB ht
      obtain ⟨nh, f, rfl, hd'⟩ := hnm
      rw [ht]
      unfold leqXSplit
      refine specR_congr (m' := pure (splitF (fun a b _ => LvlAlg.leqX n a b) p l r 0) >>= fun o => pure o) (by simp) ?_
      refine callOB_spec (C := ctxH C H) lW fXc bcParams
        [.op .sub [vv pFu, .const 1], .op .sub [vv lW, .const 1], vv pLa, vv pLb, .const 0] (bcBodyG fLeqX C)
        [BitVec.ofNat 64 n, Enc.idxW nh, wl, wr, iW 0] (by decide) rfl (by decide) hcX.xc
        ⟨by simp [sev, gF]; exact fuel_pred n (by omega), by simp [sev, gW]; exact BitVec.add_sub_cancel _ _, by simp [gA], by simp [gB],
          by rw [iW_zero]; rfl, trivial⟩ _
        (bcG_spec C hok hcS hcN hcM hcZn hcC fLeqX _ leqXBody hcX.leqX n (by omega) ihn H nh f p l r wl wr 0 s hd' hl hr
          (by simp; omega)) ?_
      exact specR_returnI (vv lW) _ (by simp) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine callW_spec (SplQ s l) lW fSpl [pLa] [vv pLa] splBody [wl] (by decide) rfl (by decide) hcX.spl
      ⟨by simp +decide [ctxEnv, leqParams], trivial⟩ (splW_spec C hok hcX.zp hcX.spl l H wl s hl) (fun w hw => ?_)
    rcases hw with ⟨rfl, hi⟩ | ⟨hi, p, hp, hnm⟩
    · refine specR_ifI _ 1 (by simp [eqC, sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      refine callW_spec (SplQ s r) lW fSpl [pLa] [vv pLb] splBody [wr] (by decide) rfl (by decide) hcX.spl
        ⟨by simp +decide [ctxEnv, leqParams], trivial⟩ (splW_spec C hok hcX.zp hcX.spl r H wr s hr) (fun w hw => ?_)
      rcases hw with ⟨rfl, hi2⟩ | ⟨hi2, p, hp, hnm⟩
      · refine specR_ifI _ 1 (by simp [eqC, sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => specR_retOB 1 _ (by simp [leqXTail, hi, hi2, obW])) (fun h => absurd h (by decide))
      · refine specR_ifI _ 0 (by simp [eqC, sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact isNm_ne hnm)
          (fun h => absurd rfl h) (fun _ => ?_)
        exact hsp _ w p (by simp) hnm (by simp +decide [ctxEnv, leqParams]) (by simp +decide [ctxEnv, leqParams])
          (by simp +decide [ctxEnv, leqParams]) (by simp [leqXTail, hi, hi2, hp])
    · refine specR_ifI _ 0 (by simp [eqC, sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact isNm_ne hnm)
        (fun h => absurd rfl h) (fun _ => ?_)
      exact hsp _ w p (by simp) hnm (by simp +decide [ctxEnv, leqParams]) (by simp +decide [ctxEnv, leqParams])
        (by simp +decide [ctxEnv, leqParams]) (by simp [leqXTail, hi, hp])

end

end ConPanqueque.T.LLeq
