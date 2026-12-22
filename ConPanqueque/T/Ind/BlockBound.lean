import ConPanqueque.T.Ind.Flags
import ConPanqueque.T.Ind.SumCtorsAll

/-!
# The constructors' universe bound at a bounded proposition (`checkBlockBound`)

`cbbBody`: at a block with `boundedProp` the constructors are checked once more as if the block were no
proposition (`checkBlockCtors` at `isProp := false`).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Decl ConPanqueque.T.WC

def cbbS := ofString "cbb_s"
def cbbM := ofString "cbb_m"
def cbbL := ofString "cbb_l"
def cbbP := ofString "cbb_p"
def cbbR := ofString "cbb_r"
def cbbB := ofString "cbb_b"
def cbbK := ofString "cbb_k"
def cbbX := ofString "cbb_x"
def fCbb := ofString "checkBlockBound"

def cbbParams : List MlS := [cbbS, cbbM, cbbL, cbbP, cbbR]
def cbbLocals : List MlS := [cbbB, cbbK, cbbX]

def cbbBody : ProgHOL 64 := prologue cbbLocals
  (.seq (.call (some (some (.local, cbbB), none)) fBdp [vv cbbS])
  (.ite (vv cbbB)
    (.seq (.assign .local cbbK (.load .one (vv cbbM)))
    (.seq (.call (some (some (.local, cbbX), none)) fSca
        [vv cbbM, .const 0, vv cbbK, vv cbbL, vv cbbP, vv cbbR, .const 0, .const 0])
      (.return (.const 0))))
    (.return (.const 0))))

structure CBBCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  bdp : BDPCodes C
  sca : SCACodes mode C
  self : C.code.lookup fCbb = some (cbbParams.map (fun p => (p, ShapeHOL.one)), cbbBody, .one)

section
variable {σ : Type}

theorem cbb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ cbbLocals → (ctxEnv C ++ cbbParams.zip vals).get x = none :=
  Knot.params_none C cbbLocals cbbParams vals (by decide) (by decide)

/-- **`checkBlockBound`**. -/
theorem cbb_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hc : CBBCodes mode C)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostLB (ctxH C H) o w s' st))
    (p : BlockShape) (osh : Nat) (hsh : ShapeRep C C.H osh p) (hne : 0 < p.members.length) (om ol : Nat)
    (hM : PtrsRep C C.H om (MemberRep C C.H) p.members)
    (hml : p.members.length < 2 ^ 58) (lsr : ConLeche.Level) (hSd : denoteL C.St.ls p.resSort = some lsr)
    (hlp : p.lps.length < 2 ^ 59) (hbl : EBlk C.H ol (p.lps.map Enc.idxW))
    (hmo : ∀ ms ∈ p.members, SumMemberOK C p.nP ms) (s : AState) :
    SpecR (σ := σ) (Pre C s (cbbParams.zip [cellA C osh, cellA C om, cellA C ol, BitVec.ofNat 64 p.nP,
      Enc.idxW p.resSort])) cbbBody s (checkBlockBound mode C.fe p) (Decl.PostU C) := by
  refine specR_prologue (Decl.postU_locals _) (cbb_none _ _) ?_
  refine specR_callBdpI hok hc.bdp C.H cbbB (vv cbbS) p osh hsh hne
    (fun ms hm => by have := (hmo ms (List.mem_of_getElem? hm)).1; omega) (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, cbbParams, ctxEnv]) ?_
  unfold checkBlockBound
  refine specR_ifB (b := p.boundedProp) (by simp +decide [sev, Env.get_cons]) (fun hb => ?_) (fun hb => ?_)
  swap
  · simp only [hb, Bool.false_eq_true, if_false]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  simp only [hb, if_true]
  have hlg : p.large = false := by
    revert hb; unfold BlockShape.boundedProp
    cases p.isProp <;> cases p.large <;> simp
  refine UD.specR_heapLoadI' (C := ctxH C C.H) cbbK _ om _ hM.1 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, cbbParams, ctxEnv]; rfl) ?_
  refine specR_congr (m' := checkBlockCtors mode C.fe C.fe { p with isProp := false } p.members >>= fun r => pure r)
    (by rw [bind_pure]) ?_
  refine specR_callNIH (C := ctxH C C.H) cbbX fSca scaParams
    [vv cbbM, .const 0, vv cbbK, vv cbbL, vv cbbP, vv cbbR, .const 0, .const 0] scaBody
    [cellA C om, BitVec.ofNat 64 0, BitVec.ofNat 64 p.members.length, cellA C ol, BitVec.ofNat 64 p.nP,
      Enc.idxW p.resSort, boolW false, boolW p.large] (by decide) rfl (by decide) hc.sca.self
    ⟨by simp +decide [sev, Env.get_cons, Env.get, cbbParams, ctxEnv], rfl, by simp +decide [sev, Env.get_cons],
      by simp +decide [sev, Env.get_cons, Env.get, cbbParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, cbbParams, ctxEnv],
      by simp +decide [sev, Env.get_cons, Env.get, cbbParams, ctxEnv], rfl, by rw [hlg]; rfl, trivial⟩
    (Decl.PostU C) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu scaParams _ rfl hlk)
      (by
        have h := sca_spec (σ := σ) mode ra C hok hs hc.sca heqS { p with isProp := false } om ol hM hml lsr hSd hlp hbl hmo
          _ 0 C.H s rfl (Nat.zero_le _) (List.prefix_refl _)
        rw [List.drop_zero] at h
        exact h))
    (fun _ w s1 H1 hp1 _ => ?_)
  exact specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
