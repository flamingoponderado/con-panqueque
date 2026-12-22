import ConPanqueque.T.Decl.DmLoop
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `checkDivModPin` and the gate at a definition

The reads at the pushed environment (`dmgBody`), then the pin-set loop at the environment without the
definition (`feBack`, as the structural gate).  At a definition, only the eight division-family names take
the gate (`dmmBody`).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

def fDm := ofString "checkDivModPin"
def dmParams : List MlS := [npC, npV, lpS]
def dmLocals : List MlS := [npN, npR]

def dmBody : ProgHOL 64 := prologue dmLocals <|
  callX npR fDmg [vv npC] <|
  .seq (.assign .local npN (.load .one (vv npC))) <|
  callX npR fLoop [vv npN, vv npV, vv lpS] <| .return (.const 0)

structure DmCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  ng : NgCodes C
  lp : DlpCodes mode C
  dmg : C.code.lookup fDmg = some ([npC].map (fun p => (p, ShapeHOL.one)), dmgBody C, .one)

section
variable {σ : Type}

/-- The loop at a pin-set word that is `0` (no sets: it stops) or the sets' list. -/
theorem lp_spec' (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : DlpCodes mode C) (hs0 : C.side = false) (c : NIdx) (v : EIdx) (pins : List INatOpPinSet)
    (tried : List String) (w : BitVec 64) (H : List (BitVec 64)) (s : AState) (hp : C.H <+: H)
    (hr : w = 0 ∨ SetsRep C.HB H w pins) :
    SpecR (σ := σ) (Pre (ctxH C H) s (dlpParams.zip [Enc.idxW c, Enc.idxW v, w])) lpBody s
      (checkDivModPinLoop mode C.fe c v pins tried) (PostU (ctxH C H)) := by
  rcases hr with rfl | hr
  · refine specR_prologue (postU_locals _) (lp_none _ _) ?_
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get, dlpParams, ctxEnv]) (fun _ => specR_hangI)
      (fun h => absurd h (by decide))
  · exact lp_spec ra mode C hok hc hs0 c v pins tried w H s hp hr

theorem dm_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ dmLocals → (ctxEnv C ++ dmParams.zip vals).get x = none :=
  Knot.params_none C dmLocals dmParams vals (by decide) (by decide)

/-- **`checkDivModPin`**. -/
theorem dm_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : DmCodes mode C) (hs : C.side = false) (s : AState)
    (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 62) (pins : List INatOpPinSet) (w : BitVec 64)
    (hS : w = 0 ∨ SetsRep C.HB C.H w pins) :
    SpecR (σ := σ) (Pre C s (dmParams.zip [cellA C q, Enc.idxW v, w])) dmBody s
      (checkDivModPin mode pins C.fe (.defnInfo cv v hint) cv.name) (PostNP C) := by
  refine specR_prologue (postNP_locals C) (dm_none C _) ?_
  set ci : IConstantInfo := .defnInfo cv v hint with hci
  unfold checkDivModPin
  simp only [bind_assoc]
  refine specR_callNIH (C := C) npR fDmg [npC] [vv npC] (dmgBody C) [cellA C q] (by decide) rfl (by decide) hc.dmg
    ⟨by simp +decide [Env.get, dmParams, ctxEnv], trivial⟩ (PostNG C v) (fun a _ _ _ => v = a)
    (fun a w s' st ⟨ha, H', hp', hsr⟩ => ⟨H', hp', ha.symm, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [npC] _ rfl hlk)
      (dmg_spec ra C hok hc.ng s cv v hint q o hn hl ht hb hlen))
    (fun a w1 s1 H1 hp1 ha => ?_)
  subst ha
  have hfeB : feBack C.fe ci = ((C.fe.push ci).popTemp cv.name C.fe.idx[cv.name]?).setFlags C.fe.natLit C.fe.strLit :=
    rfl
  rw [← hfeB]
  set C1 := ctxFe (ctxH C H1) (feBack C.fe ci) with hC1
  have hok1 : CtxOK C1 := ctxOK_fe (ctxOK_H hok H1) (feBack_find C.fe ci) (feBack_findTable C.fe ci)
  have hlit : litW (feBack C.fe ci) = litW C.fe := rfl
  refine fun t ht' => (?_ : SpecR (σ := σ) (Inv C1 s1 _ [] (ctxLocals ++ dmLocals)) _ s1 _ (PostNP C)) t
    ⟨sr_fe ht'.sr hlit (envDen_congr (feBack_find C.fe ci) (feBack_findTable C.fe ci) ht'.sr.envd), ht'.env,
      ht'.mem, ht'.decl⟩
  refine UD.specR_heapLoadI' (C := C1) npN _ q _ (get_prefix hn hp1) (by decide)
    (by simp +decide [Env.get, dmParams, ctxEnv]; rfl) ?_
  have hcL : DlpCodes mode C1 := by rw [hC1, ← fe_setBase (feBack_base C.fe ci)]; ctx_tr hc.lp
  refine specR_callNIH (C := C1) npR fLoop dlpParams [vv npN, vv npV, vv lpS] lpBody
    [Enc.idxW cv.name, Enc.idxW v, w] (by decide) rfl (by decide) hcL.self
    ⟨by simp +decide [Env.get], by simp +decide [Env.get, dmParams, ctxEnv], by simp +decide [Env.get, dmParams, ctxEnv],
      trivial⟩
    (PostU C1) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu dlpParams _ rfl hlk)
      (lp_spec' ra mode C1 hok1 hcL hs cv.name v pins [] w H1 s1 (List.prefix_refl _)
        (hS.imp id (setsRep_mono hp1 pins w))))
    (fun _ _ s2 H2 hp2 _ => ?_)
  exact specR_returnI _ 0 rfl (fun tt htt => ⟨H2, hp1.trans hp2, sr_of_eq htt.sr rfl rfl rfl rfl,
    feBack_find C.fe ci, feBack_rawTable C.fe ci, rfl, rfl, feBack_base C.fe ci⟩)

end

/-! ## The gate at a definition: only at the eight names -/

def fDmm := ofString "divModPinAt"

def dmmBody (C : Ctx) : ProgHOL 64 := prologue dmLocals <|
  .seq (.assign .local npN (.load .one (vv npC))) <|
  callX npR fPim [vv npN, .const (BitVec.ofNat 64 PIN_NAT_DIV), .const (BitVec.ofNat 64 (PIN_NAT_SHIFT_RIGHT + 1))] <|
  .ite (.cmp .equal (vv npR) (.const 0)) (.return (.const 0)) <|
  callX npR fDm [vv npC, vv npV, vv lpS] (.return (.const 0))

structure DmmCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  dm : DmCodes mode C
  pim : C.code.lookup fPim = some (pmParams.map (fun p => (p, ShapeHOL.one)), pimBody C, .one)
  fdm : C.code.lookup fDm = some (dmParams.map (fun p => (p, ShapeHOL.one)), dmBody, .one)

section
variable {σ : Type}

/-- **The division family's gate at a definition**: the eight names take `checkDivModPin`, every other name
passes the environment through. -/
theorem dmm_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx) (hok : CtxOK C)
    (hc : DmmCodes mode C) (hs : C.side = false) (s : AState)
    (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 62) (pins : List INatOpPinSet) (w : BitVec 64)
    (hS : w = 0 ∨ SetsRep C.HB C.H w pins) :
    SpecR (σ := σ) (Pre C s (dmParams.zip [cellA C q, Enc.idxW v, w])) (dmmBody C) s
      (do
        let l ← natDivModNames
        if l.contains cv.name = true then checkDivModPin mode pins C.fe (.defnInfo cv v hint) cv.name
        else pure C.fe) (PostNP C) := by
  refine specR_prologue (postNP_locals C) (dm_none C _) ?_
  refine UD.specR_heapLoadI' (C := C) npN _ q _ hn (by decide) (by simp +decide [Env.get, dmParams, ctxEnv]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_runBind (divModNames_run' hok ht0.sr.pins) ?_
  rw [rangeL_contains']
  refine specR_callPure (C := C) npR fPim pmParams [vv npN, .const (BitVec.ofNat 64 PIN_NAT_DIV), .const (BitVec.ofNat 64 (PIN_NAT_SHIFT_RIGHT + 1))] (pimBody C)
    [Enc.idxW cv.name, BitVec.ofNat 64 PIN_NAT_DIV, BitVec.ofNat 64 (PIN_NAT_SHIFT_RIGHT + 1)] (pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) cv.name) (by decide) rfl (by decide) hc.pim
    ⟨(by simp +decide [Env.get, ctxEnv]), rfl, rfl, trivial⟩ (PostB C) (fun b w _ _ => w = boolW b)
    (fun b w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pmParams _ rfl hlk)
      (pim_spec C hok hc.pim s cv.name (PIN_NAT_SHIFT_RIGHT + 1) (by decide) _ PIN_NAT_DIV C.H (List.prefix_refl _) rfl (by decide)))
    (fun w1 H1 hp1 hw => ?_)
  subst hw
  refine specR_ifI _ (boolW (!pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) cv.name)) (by simp +decide [sev, Env.get]; exact eqz_w _)
    (fun h => ?_) (fun h => ?_)
  · have e : pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) cv.name = false := by cases e : pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) cv.name <;> simp_all [boolW]
    rw [show PIN_NAT_DIV + 8 = PIN_NAT_SHIFT_RIGHT + 1 from rfl, e]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl, fun _ => rfl, fun _ => rfl,
      rfl, rfl, rfl⟩)
  have e : pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) cv.name = true := by cases e : pinIn C PIN_NAT_DIV (PIN_NAT_SHIFT_RIGHT + 1) cv.name <;> simp_all [boolW]
  rw [show PIN_NAT_DIV + 8 = PIN_NAT_SHIFT_RIGHT + 1 from rfl, e, ite_eq_left rfl]
  refine specR_congr (m' := checkDivModPin mode pins C.fe (.defnInfo cv v hint) cv.name >>= fun fe => pure fe)
    (by simp) ?_
  refine specR_callNC (C := ctxH C H1) npR fDm dmParams [vv npC, vv npV, vv lpS] dmBody [cellA C q, Enc.idxW v, w]
    (by decide) rfl (by decide) hc.fdm
    ⟨by simp +decide [Env.get, dmParams, ctxEnv], by simp +decide [Env.get, dmParams, ctxEnv],
      by simp +decide [Env.get, dmParams, ctxEnv], trivial⟩
    (PostNP (ctxH C H1)) (fun a _ _ C' => ∃ H', C' = ctxFe (ctxH C H') a ∧ H1 <+: H' ∧ (∀ m, a.find? m = C.fe.find? m) ∧
      (∀ m, a.rawTable? m = C.fe.rawTable? m) ∧ a.natLit = C.fe.natLit ∧ a.strLit = C.fe.strLit ∧ a.base = C.fe.base)
    (fun a w s' st ⟨H', hp', hsr, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨H', rfl, hp', h1, h2, h3, h4, h5⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu dmParams _ rfl hlk)
      (dm_spec ra mode (ctxH C H1) (ctxOK_H hok H1) (by ctx_tr hc.dm) hs s cv v hint q o (get_prefix hn hp1)
        (get_prefix hl hp1) (get_prefix ht hp1) (blkAt_mono hb hp1) hlen pins w (hS.imp id (setsRep_mono hp1 pins w))))
    (fun a w2 s2 C2 ⟨H2, eC, hp2, h1, h2, h3, h4, h5⟩ => ?_)
  subst eC
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H2, hp1.trans hp2, sr_of_eq ht.sr rfl rfl rfl rfl, h1, h2, h3, h4, h5⟩)

end

end ConPanqueque.T.Decl
