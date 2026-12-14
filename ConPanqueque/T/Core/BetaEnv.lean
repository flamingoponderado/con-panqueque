import ConPanqueque.T.Core.WhnfCore
import ConPanqueque.T.Ex.InstListGo
import ConPanqueque.T.Ex.AppendFn
import ConPanqueque.T.Ex.GetAppFn2
import ConPanqueque.T.Ex.StripPis
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# β and ζ under an environment (`betaEnvA`)

The twin's `betaEnvA fuel t env pend` keeps peeling λs applied to pending arguments, `let`s, and λ-headed
application spines with the substitution carried in `env` (a block, bound variable `j` its entry
`size - 1 - j`), and substitutes once at the end. The pending arguments are a heap cons list (`PendL`): a cell
is `[argument, next]`, the empty list `0`.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def fMkl := ofString "mkAppL"
def bkE := ofString "bev_me"
def bkP := ofString "bev_mp"
def bkX := ofString "bev_mx"
def bkN := ofString "bev_mn"
def bkG := ofString "bev_mg"
def bkR := ofString "bev_mr"

/-- `e + 8 k`. -/
def offB (e : ExpHOL 64) (k : Nat) : ExpHOL 64 := .op .add [e, .const (BitVec.ofNat 64 (8 * k))]

/-- The pending arguments: cells `[a, next]`, the empty list `0`. -/
def PendL (HB : BitVec 64) (H : List (BitVec 64)) : BitVec 64 → List EIdx → Prop
  | w, [] => w = 0
  | w, a :: l => ∃ o w', w = HB + BitVec.ofNat 64 (8 * o) ∧ H[o]? = some (Enc.idxW a) ∧
      H[o + 1]? = some w' ∧ PendL HB H w' l

theorem be_postWS_locals {σ : Type} (C : Ctx) : ∀ (a : WhnfStep) w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostWS C a w s' st → PostWS C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', h1, h2, h3⟩ => ⟨H', h1, h2, sr_of_eq h3 rfl rfl rfl rfl⟩

theorem be_codesQ_H {C : Ctx} (hc : ExQ.CodesQ C) (H : List (BitVec 64)) : ExQ.CodesQ (ctxH C H) :=
  ⟨⟨hc.ilp, hc.internApp, hc.internLam, hc.internForallE, hc.internLet, hc.internBVar, hc.internProj⟩, hc.ilg,
    hc.memoGet, hc.memoProbe, hc.memoSet, hc.memoIns⟩

theorem be_get_prefix {H H' : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : H[i]? = some v)
    (hp : H <+: H') : H'[i]? = some v := by
  obtain ⟨r, rfl⟩ := hp
  have hl : i < H.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hl]; exact h

theorem pendL_mono {HB : BitVec 64} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (l : List EIdx) (w : BitVec 64), PendL HB H w l → PendL HB H' w l
  | [], _, h => h
  | _ :: l, _, ⟨o, w', h1, h2, h3, h4⟩ =>
    ⟨o, w', h1, be_get_prefix h2 hp, be_get_prefix h3 hp, pendL_mono hp l w' h4⟩

def bkParams : List MlS := [bkE, bkP]
def bkLocals : List MlS := [bkX, bkN, bkG, bkR]

def bkBody : ProgHOL 64 := prologue bkLocals
  (.ite (.cmp .equal (vv bkP) (.const 0)) (.return (vv bkE))
  (.seq (.assign .local bkX (.load .one (vv bkP))) (.seq (.assign .local bkN (.load .one (offB (vv bkP) 1)))
  (.seq (.call (some (some (.local, bkG), none)) fInternApp [vv bkE, vv bkX])
  (.seq (.call (some (some (.local, bkR), none)) fMkl [vv bkG, vv bkN]) (.return (vv bkR)))))))

section
variable {σ : Type}

theorem bk_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ bkLocals → (ctxEnv C ++ bkParams.zip vals).get x = none :=
  Knot.params_none C bkLocals bkParams vals (by decide) (by decide)

/-- `mkAppL(e, p)`: `e` applied to the pending list. -/
theorem bk_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hcI : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one))
    (hc : C.code.lookup fMkl = some (bkParams.map (fun p => (p, ShapeHOL.one)), bkBody, .one))
    (H : List (BitVec 64)) :
    ∀ (l : List EIdx) (w : BitVec 64) (e : EIdx) (s : AState), PendL C.HB H w l →
      SpecR (σ := σ) (Pre (ctxH C H) s (bkParams.zip [Enc.idxW e, w])) bkBody s (ConRon.Arena.mkAppN e l)
        (PostK (ctxH C H)) := by
  intro l
  induction l with
  | nil =>
    intro w e s hw
    simp only [PendL] at hw; subst hw
    refine specR_prologue (postK_locals _) (bk_none _ _) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, bkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ (Enc.idxW e) (by simp +decide [sev, Env.get, bkParams, ctxEnv])
      (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | cons a l ih =>
    intro w e s hw
    obtain ⟨o, w', rfl, h0, h1, hL⟩ := hw
    refine specR_prologue (postK_locals _) (bk_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hol : o < H.length := (List.getElem?_eq_some_iff.mp h0).1
    have hHN' : H.length ≤ C.HN := hHN
    have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, bkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) bkX (vv bkP) o _ h0 (by decide)
      (by simp +decide [sev, Env.get, bkParams, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) bkN (offB (vv bkP) 1) (o + 1) _ h1 (by decide)
      (by simp +decide [sev, offB, Env.get, bkParams, ctxEnv]; exact cellA_add8 C o) ?_
    refine specR_internAppI ra (ctxOK_H hok H) hcI bkG (vv bkE) (vv bkX) e a (by decide)
      (by simp +decide [sev, Env.get, bkParams, ctxEnv]) (by simp +decide [sev, Env.get]) (fun g s1 => ?_)
    refine specR_congr (m' := ConRon.Arena.mkAppN g l >>= fun x => pure x) (by simp) ?_
    refine Big.specR_callKC (C := ctxH C H) bkR fMkl bkParams [vv bkG, vv bkN] bkBody [Enc.idxW g, w']
      (by decide) rfl (by decide) hc ⟨by simp [sev, Env.get], by simp +decide [sev, Env.get], trivial⟩
      (fun u hu hlk => Knot.specR_of_pre u (pre_of_lookups hu bkParams _ rfl
        (fun i hi => hlk i hi (by simpa [bkParams] using hi))) (ih w' g s1 hL))
      (fun r s2 H2 hp2 _ => ?_)
    exact specR_returnI _ (Enc.idxW r) (by simp +decide [sev, Env.get])
      (fun t ht => ⟨H2, hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


theorem sev_offB {Γ : Env} {e : ExpHOL 64} (C : Ctx) (o k : Nat) (h : sev Γ e = some (cellA C o)) :
    sev Γ (offB e k) = some (cellA C (o + k)) := by
  simp [offB, sev, h]; exact cellA_add_ofNat C o k

/-- A fresh cell `[a, w]` in front of the pending list `w`. -/
theorem specR_consI {β : Type} {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (ea en : ExpHOL 64) (a : EIdx) (w : BitVec 64) (l : List EIdx) (hx : x ∈ D)
    (hl : PendL C.HB H w l) (hea : ∀ v, sev ((x, v) :: Γ) ea = some (Enc.idxW a))
    (hen : ∀ v, sev ((x, v) :: Γ) en = some w)
    (hk : ∀ (H' : List (BitVec 64)) o, H <+: H' → PendL C.HB H' (cellA C o) (a :: l) →
      SpecR (Inv (ctxH C H') s ((x, cellA C o) :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D)
      (allocP C x (.const 16) (.seq (.store (vv x) ea) (.seq (.store (offB (vv x) 1) en) rest))) s m R := by
  have hlay := hok.heapLay
  refine specR_allocI (C := ctxH C H) x (.const 16) 2 (by omega) hx (fun _ => rfl)
    (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : H <+: H1 := hp1
  have hL := hp1'.length_le
  change SpecR (Inv (ctxH C (H1 ++ ws)) s ((x, cellA C H1.length) :: Γ) _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (vv x) ea H1.length (by show _ < (H1 ++ ws).length; simp; omega)
    (Enc.idxW a) (by simp [sev, Env.get] <;> rfl) (hea _) ?_
  refine specR_heapStoreI (ctxOK_H hok _) (offB (vv x) 1) en (H1.length + 1)
    (by show _ < ((H1 ++ ws).set _ _).length; simp; omega) w
    (sev_offB C _ 1 (by simp [sev, Env.get] <;> rfl)) (hen _) ?_
  have hpre : H <+: ((H1 ++ ws).set H1.length (Enc.idxW a)).set (H1.length + 1) w :=
    prefix_set_ge (prefix_set_ge (hp1'.trans (List.prefix_append _ _)) _ (by omega) _) _ (by omega) _
  refine hk _ H1.length hpre ⟨H1.length, w, rfl, ?_, ?_, pendL_mono hpre l w hl⟩
  · simp [ctxH, List.getElem?_set, hws]
  · simp [ctxH, List.getElem?_set, hws]

end

/-! ## `pushSpine` -/

def fPsp := ofString "pushSpine"
def psF := ofString "bev_pf"
def psV := ofString "bev_pv"
def psT := ofString "bev_pt"
def bevPsP := ofString "bev_pp"
def psL := ofString "bev_pl"
def psG := ofString "bev_pg"
def psA := ofString "bev_pa"
def psA2 := ofString "bev_pa2"
def bevPsQ := ofString "bev_pq"
def psR := ofString "bev_pr"

def psParams : List MlS := [psF, psV, psT, bevPsP]
def psLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, psL, psG, psA, psA2, bevPsQ, psR]

def psBody (C : Ctx) : ProgHOL 64 := prologue psLocals
  (.ite (.cmp .equal (vv psF) (.const 0)) hang
  (.ite (isAppE (vv psT))
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv psT)) (.seq eViewP
    (.seq (.assign .local psG (.load .one (vv lRp))) (.seq (.assign .local psA (.load .one (offB (vv lRp) 1)))
    (.seq (.assign .local psL (.load .one (vv psV)))
    (.seq (.call (some (some (.local, psA2), none)) ExQ.fIrr
        [vv psV, .const 0, vv psL, .const (BitVec.ofNat 64 coreWalkFuel), vv psA, .const 0])
    (allocP C bevPsQ (.const 16) (.seq (.store (vv bevPsQ) (vv psA2)) (.seq (.store (offB (vv bevPsQ) 1) (vv bevPsP))
    (.seq (.call (some (some (.local, psR), none)) fPsp [.op .sub [vv psF, .const 1], vv psV, vv psG, vv bevPsQ])
      (.return (vv psR)))))))))))))
    (.return (vv bevPsP))))

/-- The code `betaEnvA` and its helpers call. -/
structure BeCodes (C : Ctx) : Prop where
  irr : C.code.lookup ExQ.fIrr = some (ExQ.irrParams.map (fun p => (p, ShapeHOL.one)), ExQ.irrBody C, .one)
  q : ExQ.CodesQ C
  iapp : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)
  mkl : C.code.lookup fMkl = some (bkParams.map (fun p => (p, ShapeHOL.one)), bkBody, .one)
  ps : C.code.lookup fPsp = some (psParams.map (fun p => (p, ShapeHOL.one)), psBody C, .one)

/-- The post of `pushSpine`: the new pending list, the heap grown from `H0`. -/
def bevPostPL (C : Ctx) (H0 : List (BitVec 64)) (r : List EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', H0 <+: H' ∧ PendL C.HB H' w r ∧ SR (ctxH C H') s' st

section
variable {σ : Type}

theorem bevPostPL_locals (C : Ctx) (H0 : List (BitVec 64)) : ∀ r w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), bevPostPL C H0 r w s' st → bevPostPL C H0 r w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, sr_of_eq hsr rfl rfl rfl rfl⟩

theorem ps_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ psLocals → (ctxEnv C ++ psParams.zip vals).get x = none :=
  Knot.params_none C psLocals psParams vals (by decide) (by decide)

theorem ps_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BeCodes C)
    (ev : Array EIdx) (ov : Nat) (H : List (BitVec 64)) (hb : BlkAt H ov (ev.toList.map Enc.idxW))
    (hsz : ev.size < 2 ^ 58) :
    ∀ n, n < 2 ^ 64 → ∀ (t : EIdx) (pend : List EIdx) (w : BitVec 64) (s : AState) (Hc : List (BitVec 64)),
      H <+: Hc → PendL C.HB Hc w pend →
      SpecR (σ := σ) (Pre (ctxH C Hc) s (psParams.zip [BitVec.ofNat 64 n, cellA C ov, Enc.idxW t, w]))
        (psBody C) s (pushSpine n ev t pend) (bevPostPL C Hc) := by
  intro n
  induction n with
  | zero =>
    intro _ t pend w s Hc _ _
    refine specR_prologue (bevPostPL_locals _ _) (ps_none _ _) ?_
    rw [pushSpine.eq_1]
    exact specR_ifI _ 1 (by simp +decide [sev, Env.get, psParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  | succ n ih =>
    intro hn t pend w s Hc hpc hl
    refine specR_prologue (bevPostPL_locals _ _) (ps_none _ _) ?_
    rw [pushSpine.eq_2]
    have hn0 : BitVec.ofNat 64 (n + 1) ≠ 0 := ofNat_ne_zero (n + 1) (by omega) hn
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, psParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn0)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ (isAppW (Enc.idxW t))
      (Ex2.sev_isApp _ psT _ (by simp +decide [Env.get, psParams, ctxEnv])) (fun hne => ?_) (fun heq => ?_)
    · have htg : t.tag = 4 := (isApp_iff t).mp hne
      rw [if_pos (show (t.tag == ETag.app) = true by simp [htg, ETag.app])]
      refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
      refine specR_assignI lDh (vv psT) (Enc.idxW t) (by decide) (by simp +decide [Env.get, psParams, ctxEnv]) ?_
      refine specR_viewP (C := ctxH C Hc) t (by simp) (by simp +decide [Env.get] <;> rfl)
        (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun vw P hv htn _ => ?_)
      refine specR_congr (view_bind_eq t vw _ s hv) ?_
      have h4 : vw.tagN = 4 := by rw [htn, htg]; rfl
      obtain ⟨g, a, rfl⟩ : ∃ g a, vw = .app g a := by cases vw <;> simp [ENodeView.tagN] at h4 ⊢
      dsimp only
      have er : encEView (.app g a) = [Enc.idxW g, Enc.idxW a] := rfl
      refine specR_loadI' psG _ P (P + BitVec.ofNat 64 0) (Enc.idxW g) (by decide) (by simp +decide [sev]) (by simp)
        (by simpa [er] using wordsAt_mem0 P (Enc.idxW g) [Enc.idxW a] []) ?_
      refine specR_loadI' psA _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW a) (by decide)
        (by simp +decide [sev, offB]) rfl (by simpa [er] using wordsAt_mem1 P (Enc.idxW g) (Enc.idxW a) [] []) ?_
      refine Big.specR_dropM ?_
      have hbc := blkAt_mono hb hpc
      obtain ⟨hlo, hlv0⟩ := blkAt_get0 hbc
      refine UD.specR_heapLoadI' (C := ctxH C Hc) psL (vv psV) ov (BitVec.ofNat 64 ev.size)
        (by show Hc[ov]? = _; rw [List.getElem?_eq_getElem hlo, hlv0]; simp) (by decide)
        (by simp +decide [Env.get, psParams, ctxEnv]; rfl) ?_
      refine ILP.callE_spec (C := ctxH C Hc) psA2 ExQ.fIrr ExQ.irrParams
        [vv psV, .const 0, vv psL, .const (BitVec.ofNat 64 coreWalkFuel), vv psA, .const 0] (ExQ.irrBody C)
        [cellA C ov, BitVec.ofNat 64 0, BitVec.ofNat 64 ev.size, BitVec.ofNat 64 coreWalkFuel, Enc.idxW a,
          BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.irr
        ⟨by simp +decide [sev, Env.get, psParams, ctxEnv] <;> rfl, rfl, by simp +decide [sev, Env.get], rfl,
          by simp +decide [sev, Env.get], rfl, trivial⟩
        (ExQ.irr_spec ra (ctxH C Hc) (ctxOK_H hok Hc) (be_codesQ_H hc.q Hc) ev ov hbc (by omega) s coreWalkFuel 0
          ev.size 0 a CV.coreWalkFuel_lt (by decide) (by omega) (by decide)) (fun a2 s1 => ?_)
      refine specR_consI hok bevPsQ (vv psA2) (vv bevPsP) a2 w pend (by decide) hl
        (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get, psParams, ctxEnv])
        (fun H1 o hp1 hl1 => ?_)
      refine specR_congr (m' := pushSpine n ev g (a2 :: pend) >>= fun x => pure x) (by simp) ?_
      refine specR_callNIH (C := ctxH C H1) psR fPsp psParams
        [.op .sub [vv psF, .const 1], vv psV, vv psG, vv bevPsQ] (psBody C)
        [BitVec.ofNat 64 n, cellA C ov, Enc.idxW g, cellA C o] (by decide) rfl (by decide) hc.ps
        ⟨by simp +decide [sev, Env.get, psParams, ctxEnv]; exact ofNat_succ_sub_one n,
          by simp +decide [sev, Env.get, psParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get],
          by simp [sev, Env.get], trivial⟩
        (bevPostPL C H1) (fun r w' _ H' => H1 <+: H' ∧ PendL C.HB H' w' r)
        (fun r w' s' st ⟨H', hp', hw', hsr⟩ => ⟨H', hp', ⟨hp', hw'⟩, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu psParams _ rfl hlk)
          (ih (by omega) g (a2 :: pend) (cellA C o) s1 H1 (hpc.trans hp1) hl1))
        (fun r w' s' H' _ ⟨hp', hw'⟩ => ?_)
      exact specR_returnI _ w' (by simp [sev, Env.get])
        (fun t ht => ⟨H', hp1.trans hp', hw', sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · have htg : ¬ t.tag = 4 := fun h => (isApp_iff t).mpr h heq
      rw [ite_eq_right_iff.mpr (fun h => absurd h (show ¬ (t.tag == ETag.app) = true by simpa [ETag.app] using htg))]
      exact specR_returnI _ w (by simp +decide [sev, Env.get, psParams, ctxEnv])
        (fun t ht => ⟨Hc, List.prefix_refl _, hl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `rangeCopy`: a fresh block of `xs[s..n)` -/

def fRcp := ofString "rangeCopy"
def rcY := ofString "rc_y"
def rcS := ofString "rc_s"
def bevRcN := ofString "rc_n"
def rcW := ofString "rc_w"
def bevRcParams : List MlS := [rcY, rcS, bevRcN]
def bevRcLocals : List MlS := [lCn, rcW, lSrc, lDst, lCi, lCz]

def bevRcBody (C : Ctx) : ProgHOL 64 := prologue bevRcLocals
  (.seq (.assign .local lCn (.op .sub [vv bevRcN, vv rcS]))
  (allocP C rcW (.shift .lsl (.op .add [vv lCn, .const 1]) (.const 3))
  (.seq (.store (vv rcW) (vv lCn))
  (.seq (.assign .local lSrc (.op .add [.op .add [vv rcY, .const 8], .shift .lsl (vv rcS) (.const 3)]))
  (.seq (.assign .local lDst (.op .add [vv rcW, .const 8]))
  (.seq (.assign .local lCi (.const 0))
  (.seq copyLoop (.return (vv rcW)))))))))

section
variable {σ : Type}

theorem bevRc_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ bevRcLocals → (ctxEnv C ++ bevRcParams.zip vals).get x = none :=
  Knot.params_none C bevRcLocals bevRcParams vals (by decide) (by decide)

theorem be_sub_ofNat (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
  rw [← BitVec.ofNat_add_ofNat, show b + c - b = c by omega, BitVec.add_comm, BitVec.add_sub_cancel]

theorem bevRc_spec (C : Ctx) (hok : CtxOK C) (s : AState) (oy : Nat) (xs : List (BitVec 64)) (a n : Nat)
    (hblk : BlkAt C.H oy xs) (han : a ≤ n) (hn : n ≤ xs.length) (hsz : xs.length < 2 ^ 58) :
    SpecR (σ := σ) (Pre C s (bevRcParams.zip [cellA C oy, BitVec.ofNat 64 a, BitVec.ofNat 64 n])) (bevRcBody C) s
      (pure (xs.extract a n)) (ExPre.PostBW C s) := by
  refine specR_prologue (ExPre.postBW_locals C s) (bevRc_none C _) ?_
  have hlen := blkAt_len hblk
  refine specR_assignI lCn _ (BitVec.ofNat 64 (n - a)) (by decide)
    (by simp +decide [sev, Env.get, bevRcParams, ctxEnv]; exact be_sub_ofNat n a han (by omega)) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  have hHN' : C.H.length ≤ C.HN := hHN
  refine specR_allocI (C := C) rcW _ (n - a + 1) (by omega) (by decide) (fun v => ?_)
    (fun H2 ws hp2 hws hroom => ?_)
  · simp +decide [sev]
    rw [shl_ofNat _ _ (by omega), show (8#64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]
    congr 1
  have hp2' : C.H <+: H2 := hp2
  have hH12 := hp2'.length_le
  have hroom' : H2.length + (n - a + 1) ≤ C.HN := hroom
  have hq0 : H2.length < (ctxH C (H2 ++ ws)).H.length := by show H2.length < (H2 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok (H2 ++ ws)) (vv rcW) (vv lCn) H2.length hq0
    (BitVec.ofNat 64 (n - a)) (by simp +decide [cellA, ctxH]) (by simp +decide [sev]) ?_
  generalize hB : (ctxH C (H2 ++ ws)).H.set H2.length (BitVec.ofNat 64 (n - a)) = B
  have hBlen : B.length = H2.length + (n - a + 1) := by
    rw [← hB]; show ((H2 ++ ws).set _ _).length = _; simp [hws]
  refine specR_assignI lSrc _ (cellA C (oy + 1 + a)) (by decide) (by
    simp +decide [sev, Env.get, bevRcParams, ctxEnv]
    rw [shl_ofNat _ _ (by omega), show (8#64) = BitVec.ofNat 64 (8 * 1) from rfl, cellA_add_ofNat,
      show 2 ^ 3 * a = 8 * a by omega, cellA_add_ofNat]) ?_
  refine specR_assignI lDst _ (cellA C (H2.length + 1)) (by decide)
    (by simp +decide [sev]; exact cellA_add8 C _) ?_
  refine specR_assignI lCi (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  have hxl : (xs.extract a n).length = n - a := by simp; omega
  have hsrc : ∀ j (hj : j < (xs.extract a n).length), B[oy + 1 + a + j]? = some (xs.extract a n)[j] := by
    intro j hj
    rw [← hB]; show ((H2 ++ ws).set _ _)[oy + 1 + a + j]? = _
    have hj' : a + j < xs.length := by omega
    rw [List.getElem?_set_ne (by have := blkAt_get0 hblk; omega), List.getElem?_append_left (by
      have := (blkAt_mono hblk hp2').2 (a + j) hj'; have := (List.getElem?_eq_some_iff.mp this).1; omega)]
    rw [show oy + 1 + a + j = oy + 1 + (a + j) by omega, (blkAt_mono hblk hp2').2 (a + j) hj']
    simp [List.extract]
  refine specR_copyI (C := C) hok B (xs.extract a n) (oy + 1 + a) (H2.length + 1) ⟨by decide, by decide, by decide, by decide⟩
    hsrc (by have := blkAt_get0 hblk; omega) (by omega) (by omega)
    (by simp +decide [Env.get]; congr 1; omega) (by decide) (by simp +decide [Env.get, bevRcParams, ctxEnv]) ?_
  generalize hF : fillI B (xs.extract a n) (H2.length + 1) (xs.extract a n).length = F
  have hFlen : F.length = B.length := by rw [← hF, fillI_length]
  refine specR_returnI (vv rcW) (cellA C H2.length) (by simp +decide <;> rfl) (fun t ht => ?_)
  have hFg : ∀ k, F[k]? = if H2.length + 1 ≤ k ∧ k < H2.length + 1 + (xs.extract a n).length ∧ k < B.length
      then some ((xs.extract a n).getD (k - (H2.length + 1)) 0) else B[k]? := by
    intro k; rw [← hF, fillI_get?]
  refine ⟨rfl, F, H2.length, ?_, hH12, rfl, ⟨?_, fun i hi => ?_⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  · refine hp2'.trans (prefix_of_get? (by omega) (fun k hk => ?_))
    rw [hFg k, ite_eq_right (by omega), ← hB]
    show ((H2 ++ ws).set _ _)[k]? = _
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hk]
  · rw [hFg, ite_eq_right (by omega), ← hB]
    show ((H2 ++ ws).set _ _)[H2.length]? = _
    rw [List.getElem?_set_self (by simp; omega)]; simp only [Option.some.injEq]; congr 1; simp; omega
  · rw [hFg, ite_eq_left ⟨by omega, by omega, by omega⟩]
    simp [List.getD_eq_getElem?_getD, show H2.length + 1 + i - (H2.length + 1) = i by omega, hi]
    have hi' : i < n - a := by simp at hi; omega
    rw [List.getElem?_take_of_lt hi', List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; rfl

end

/-! ## `betaEnvFin`: substitute the environment, apply the pending arguments -/

def fBf := ofString "betaEnvFin"
def bevBfT := ofString "bef_t"
def bfV := ofString "bef_v"
def bfP := ofString "bef_p"
def bfL := ofString "bef_l"
def bfE2 := ofString "bef_e2"
def bfE3 := ofString "bef_e3"
def bevBfParams : List MlS := [bevBfT, bfV, bfP]
def bevBfLocals : List MlS := [bfL, bfE2, bfE3]

def bevBfBody (C : Ctx) : ProgHOL 64 := prologue bevBfLocals
  (.seq (.assign .local bfL (.load .one (vv bfV)))
  (.seq (.call (some (some (.local, bfE2), none)) ExQ.fIrr
      [vv bfV, .const 0, vv bfL, .const (BitVec.ofNat 64 coreWalkFuel), vv bevBfT, .const 0])
  (.seq (.call (some (some (.local, bfE3), none)) fMkl [vv bfE2, vv bfP])
    (.return (.op .add [.shift .lsl (vv bfE3) (.const 1), .const 1])))))

section
variable {σ : Type}

theorem bevBf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ bevBfLocals → (ctxEnv C ++ bevBfParams.zip vals).get x = none :=
  Knot.params_none C bevBfLocals bevBfParams vals (by decide) (by decide)

theorem bevBf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BeCodes C)
    (Hc : List (BitVec 64)) (t : EIdx) (ev : Array EIdx) (ov : Nat) (pend : List EIdx) (w : BitVec 64)
    (s : AState) (hb : BlkAt Hc ov (ev.toList.map Enc.idxW)) (hsz : ev.size < 2 ^ 58)
    (hl : PendL C.HB Hc w pend) :
    SpecR (σ := σ) (Pre (ctxH C Hc) s (bevBfParams.zip [Enc.idxW t, cellA C ov, w])) (bevBfBody C) s
      (betaEnvFin t ev pend) (PostWS (ctxH C Hc)) := by
  refine specR_prologue (be_postWS_locals _) (bevBf_none _ _) ?_
  unfold betaEnvFin
  obtain ⟨hlo, hlv0⟩ := blkAt_get0 hb
  refine UD.specR_heapLoadI' (C := ctxH C Hc) bfL (vv bfV) ov (BitVec.ofNat 64 ev.size)
    (by show Hc[ov]? = _; rw [List.getElem?_eq_getElem hlo, hlv0]; simp) (by decide)
    (by simp +decide [Env.get, bevBfParams, ctxEnv]; rfl) ?_
  refine ILP.callE_spec (C := ctxH C Hc) bfE2 ExQ.fIrr ExQ.irrParams
    [vv bfV, .const 0, vv bfL, .const (BitVec.ofNat 64 coreWalkFuel), vv bevBfT, .const 0] (ExQ.irrBody C)
    [cellA C ov, BitVec.ofNat 64 0, BitVec.ofNat 64 ev.size, BitVec.ofNat 64 coreWalkFuel, Enc.idxW t,
      BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.irr
    ⟨by simp +decide [sev, Env.get, bevBfParams, ctxEnv] <;> rfl, rfl, by simp +decide [sev, Env.get], rfl,
      by simp +decide [sev, Env.get, bevBfParams, ctxEnv], rfl, trivial⟩
    (ExQ.irr_spec ra (ctxH C Hc) (ctxOK_H hok Hc) (be_codesQ_H hc.q Hc) ev ov hb (by omega) s coreWalkFuel 0
      ev.size 0 t CV.coreWalkFuel_lt (by decide) (by omega) (by decide)) (fun e2 s1 => ?_)
  refine Big.specR_callKC (C := ctxH C Hc) bfE3 fMkl bkParams [vv bfE2, vv bfP] bkBody [Enc.idxW e2, w]
    (by decide) rfl (by decide) hc.mkl ⟨by simp [sev, Env.get], by simp +decide [sev, Env.get, bevBfParams, ctxEnv], trivial⟩
    (fun u hu hlk => Knot.specR_of_pre u (pre_of_lookups hu bkParams _ rfl
      (fun i hi => hlk i hi (by simpa [bkParams] using hi)))
      (bk_spec ra (ctxH C Hc) (ctxOK_H hok Hc) hc.iapp hc.mkl Hc pend w e2 s1 hl))
    (fun e3 s2 H2 hp2 _ => ?_)
  exact specR_returnI _ (encWS (.cont e3)) (by simp [sev, vv, encWS, Env.get])
    (fun t ht => ⟨H2, hp2, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `listOfRange`: the pending list `args[i..j) ++ acc` -/

def fLor := ofString "listOfRange"
def bevLrB := ofString "lor_b"
def lrI := ofString "lor_i"
def lrJ := ofString "lor_j"
def lrP := ofString "lor_p"
def bevLrX := ofString "lor_x"
def lrC := ofString "lor_c"
def bevLrR := ofString "lor_r"
def lorParams : List MlS := [bevLrB, lrI, lrJ, lrP]
def lorLocals : List MlS := [bevLrX, lrC, bevLrR]

def lorBody (C : Ctx) : ProgHOL 64 := prologue lorLocals
  (.ite (.cmp .lower (vv lrI) (vv lrJ))
    (.seq (.assign .local bevLrX (.load .one (.op .add [vv bevLrB, .shift .lsl (vv lrJ) (.const 3)])))
    (allocP C lrC (.const 16) (.seq (.store (vv lrC) (vv bevLrX)) (.seq (.store (offB (vv lrC) 1) (vv lrP))
    (.seq (.call (some (some (.local, bevLrR), none)) fLor [vv bevLrB, vv lrI, .op .sub [vv lrJ, .const 1], vv lrC])
      (.return (vv bevLrR)))))))
    (.return (vv lrP)))

section
variable {σ : Type}

theorem lor_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ lorLocals → (ctxEnv C ++ lorParams.zip vals).get x = none :=
  Knot.params_none C lorLocals lorParams vals (by decide) (by decide)

theorem be_ltw (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  have := ExI.word_lt_iff a b ha hb
  simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  by_cases g : a < b
  · simp only [g, decide_true]; exact decide_eq_true (this.mpr g)
  · simp only [g, decide_false]; exact decide_eq_false (fun x => g (this.mp x))

theorem lor_list (l acc : List EIdx) (i j : Nat) (hij : i < j) (hj : j ≤ l.length) :
    (l.drop i).take (j - 1 - i) ++ l[j - 1] :: acc = (l.drop i).take (j - i) ++ acc := by
  have e : j - i = (j - 1 - i) + 1 := by omega
  rw [e, List.take_add_one, List.append_assoc]
  congr 1
  rw [List.getElem?_drop, show i + (j - 1 - i) = j - 1 by omega, List.getElem?_eq_getElem (by omega)]
  rfl

theorem lor_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fLor = some (lorParams.map (fun p => (p, ShapeHOL.one)), lorBody C, .one))
    (args : Array EIdx) (o : Nat) (H : List (BitVec 64)) (hb : BlkAt H o (args.toList.map Enc.idxW))
    (hsz : args.size < 2 ^ 58) (i : Nat) (hi : i < 2 ^ 64) :
    ∀ k j (acc : List EIdx) (w : BitVec 64) (s : AState) (Hc : List (BitVec 64)), j - i = k → j ≤ args.size →
      H <+: Hc → PendL C.HB Hc w acc →
      SpecR (σ := σ) (Pre (ctxH C Hc) s (lorParams.zip [cellA C o, BitVec.ofNat 64 i, BitVec.ofNat 64 j, w]))
        (lorBody C) s (pure ((args.toList.drop i).take (j - i) ++ acc)) (bevPostPL C Hc) := by
  intro k
  induction k with
  | zero =>
    intro j acc w s Hc hk hj hpc hl
    refine specR_prologue (bevPostPL_locals _ _) (lor_none _ _) ?_
    have hlw := be_ltw i j (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, lorParams, ctxEnv, hlw]; omega)
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [show j - i = 0 by omega]
    exact specR_returnI _ w (by simp +decide [sev, Env.get, lorParams, ctxEnv])
      (fun t ht => ⟨Hc, List.prefix_refl _, by simpa using hl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ k ih =>
    intro j acc w s Hc hk hj hpc hl
    refine specR_prologue (bevPostPL_locals _ _) (lor_none _ _) ?_
    have hlw := be_ltw i j (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, lorParams, ctxEnv, hlw]; omega)
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hbc := blkAt_mono hb hpc
    have hj1 : j - 1 < args.size := by omega
    have hx : Hc[o + 1 + (j - 1)]? = some (Enc.idxW args[j - 1]) := by
      have := hbc.2 (j - 1) (by simp; omega); simpa using this
    refine UD.specR_heapLoadI' (C := ctxH C Hc) bevLrX _ (o + 1 + (j - 1)) _ hx (by decide) (by
      simp +decide [sev, Env.get, lorParams, ctxEnv]
      rw [shl_ofNat _ _ (by omega), show 2 ^ 3 * j = 8 * j by omega, cellA_add_ofNat,
        show o + 1 + (j - 1) = o + j by omega]; rfl) ?_
    refine specR_consI hok lrC (vv bevLrX) (vv lrP) args[j - 1] w acc (by decide) hl
      (fun _ => by simp +decide [sev, Env.get]) (fun _ => by simp +decide [sev, Env.get, lorParams, ctxEnv])
      (fun H1 o1 hp1 hl1 => ?_)
    refine specR_congr (m' := (pure ((args.toList.drop i).take (j - 1 - i) ++ args[j - 1] :: acc) : AM (List EIdx))
      >>= fun x => pure x) (by
        have := lor_list args.toList acc i j (by omega) (by simp; omega)
        simp only [Array.getElem_toList] at this
        rw [this]; simp) ?_
    refine specR_callNIH (C := ctxH C H1) bevLrR fLor lorParams
      [vv bevLrB, vv lrI, .op .sub [vv lrJ, .const 1], vv lrC] (lorBody C)
      [cellA C o, BitVec.ofNat 64 i, BitVec.ofNat 64 (j - 1), cellA C o1] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get, lorParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get, lorParams, ctxEnv],
        by simp +decide [sev, Env.get, lorParams, ctxEnv]; rw [be_sub_ofNat _ _ (by omega) (by omega)],
        by simp [sev, Env.get], trivial⟩
      (bevPostPL C H1) (fun r w' _ H' => H1 <+: H' ∧ PendL C.HB H' w' r)
      (fun r w' s' st ⟨H', hp', hw', hsr⟩ => ⟨H', hp', ⟨hp', hw'⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu lorParams _ rfl hlk)
        (ih (j - 1) (args[j - 1] :: acc) (cellA C o1) s H1 (by omega) (by omega) (hpc.trans hp1) hl1))
      (fun r w' s' H' _ ⟨hp', hw'⟩ => ?_)
    exact specR_returnI _ w' (by simp [sev, Env.get])
      (fun t ht => ⟨H', hp1.trans hp', hw', sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## `betaEnvA` -/

def fBe := ofString "betaEnvA"
def beF := ofString "bea_f"
def beT := ofString "bea_t"
def beV := ofString "bea_v"
def beP := ofString "bea_p"
def bevBeA := ofString "bea_a"
def beP2 := ofString "bea_p2"
def bevBeB := ofString "bea_b"
def beL := ofString "bea_l"
def beV2 := ofString "bea_v2"
def beVs := ofString "bea_vs"
def bevBeR := ofString "bea_r"
def beH := ofString "bea_h"
def beQ := ofString "bea_q"
def bevBeParams : List MlS := [beF, beT, beV, beP]
def bevBeLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, bevBeA, beP2, bevBeB, beL, beV2, beVs, bevBeR, beH, beQ]

def beFin : ProgHOL 64 :=
  .seq (.call (some (some (.local, bevBeR), none)) fBf [vv beT, vv beV, vv beP]) (.return (vv bevBeR))

def beRec (eT eV eP : ExpHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, bevBeR), none)) fBe [.op .sub [vv beF, .const 1], eT, eV, eP]) (.return (vv bevBeR))

def beSmall (c : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local beL (.load .one (vv beV)))
  (.ite (.cmp .lower (vv beL) (.const (BitVec.ofNat 64 (2 ^ 57)))) c hang)

def beLam : ProgHOL 64 :=
  .ite (.cmp .equal (vv beP) (.const 0)) beFin
  (.seq (.assign .local bevBeA (.load .one (vv beP))) (.seq (.assign .local beP2 (.load .one (offB (vv beP) 1)))
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv beT)) (.seq eViewP
  (.seq (.assign .local bevBeB (.load .one (offB (vv lRp) 1)))
  (beSmall (.seq (.call (some (some (.local, beVs), none)) ExPre.fAppend [vv beV, vv bevBeA])
    (beRec (vv bevBeB) (vv beVs) (vv beP2))))))))))

def beLet : ProgHOL 64 :=
  .seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv beT)) (.seq eViewP
  (.seq (.assign .local bevBeA (.load .one (offB (vv lRp) 1))) (.seq (.assign .local bevBeB (.load .one (offB (vv lRp) 2)))
  (beSmall (.seq (.call (some (some (.local, beV2), none)) ExQ.fIrr
      [vv beV, .const 0, vv beL, .const (BitVec.ofNat 64 coreWalkFuel), vv bevBeA, .const 0])
  (.seq (.call (some (some (.local, beVs), none)) ExPre.fAppend [vv beV, vv beV2])
    (beRec (vv bevBeB) (vv beVs) (vv beP)))))))))

def beApp : ProgHOL 64 :=
  .seq (.call (some (some (.local, beH), none)) fGetAppFn [.const (BitVec.ofNat 64 coreWalkFuel), vv beT])
  (.ite (tagIsE beH 5)
    (.seq (.call (some (some (.local, beQ), none)) fPsp [.const (BitVec.ofNat 64 coreWalkFuel), vv beV, vv beT, vv beP])
      (beRec (vv beH) (vv beV) (vv beQ)))
    beFin)

def bevBeBody : ProgHOL 64 := prologue bevBeLocals
  (.ite (.cmp .equal (vv beF) (.const 0)) beFin
  (.ite (tagIsE beT 5) beLam
  (.ite (tagIsE beT 7) beLet
  (.ite (isAppE (vv beT)) beApp beFin))))

/-- Everything `betaEnvA` calls. -/
structure BeAll (C : Ctx) : Prop where
  c : BeCodes C
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)
  gaf : C.code.lookup fGetAppFn = some ([(pFu, .one), (pH, .one)], getAppFnBody, .one)
  bf : C.code.lookup fBf = some (bevBfParams.map (fun p => (p, ShapeHOL.one)), bevBfBody C, .one)
  rc : C.code.lookup fRcp = some (bevRcParams.map (fun p => (p, ShapeHOL.one)), bevRcBody C, .one)
  lor : C.code.lookup fLor = some (lorParams.map (fun p => (p, ShapeHOL.one)), lorBody C, .one)
  be : C.code.lookup fBe = some (bevBeParams.map (fun p => (p, ShapeHOL.one)), bevBeBody, .one)

section
variable {σ : Type}

theorem bevBe_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ bevBeLocals → (ctxEnv C ++ bevBeParams.zip vals).get x = none :=
  Knot.params_none C bevBeLocals bevBeParams vals (by decide) (by decide)

/-- A step call whose post is read in a smaller heap. -/
theorem specR_callWSH {C : Ctx} {Hc H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {m : AM WhnfStep} (hp : Hc <+: H)
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (Bd : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length) (hx : x ∈ D)
    (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), Bd, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hspec : SpecR (σ := σ) (Pre (ctxH C H) s (ps.zip vs)) Bd s m (PostWS (ctxH C H))) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) (.return (vv x))) s m
      (PostWS (ctxH C Hc)) := by
  refine specR_congr (m' := m >>= fun st => pure st) (by simp) ?_
  refine specR_callNIH (C := ctxH C H) x f ps es Bd vs hnd hl hx hC hes (PostWS (ctxH C H))
    (fun st w _ _ => w = encWS st)
    (fun st w s' t' ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ps vs hl hlk) hspec)
    (fun st w s' H' hp' hw => ?_)
  subst hw
  exact specR_returnI _ (encWS st) (by simp) (fun t ht => ⟨H', hp.trans hp', rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

section
variable {σ : Type}

theorem specR_beFinI (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : BeAll C)
    {Hc H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (hp : Hc <+: H)
    (t : EIdx) (ev : Array EIdx) (ov : Nat) (pend : List EIdx) (w : BitVec 64)
    (hb : BlkAt H ov (ev.toList.map Enc.idxW)) (hsz : ev.size < 2 ^ 58) (hl : PendL C.HB H w pend)
    (hR : bevBeR ∈ D) (hT : Γ.get beT = some (Enc.idxW t)) (hV : Γ.get beV = some (cellA C ov))
    (hP : Γ.get beP = some w) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) beFin s (betaEnvFin t ev pend) (PostWS (ctxH C Hc)) :=
  specR_callWSH hp bevBeR fBf bevBfParams [vv beT, vv beV, vv beP] (bevBfBody C) [Enc.idxW t, cellA C ov, w] (by decide) rfl
    hR hc.bf ⟨by simp [sev, hT], by simp [sev, hV], by simp [sev, hP], trivial⟩
    (bevBf_spec ra C hok hc.c H t ev ov pend w s hb hsz hl)

theorem specR_beRecI {C : Ctx} (hc : BeAll C)
    {Hc H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (hp : Hc <+: H)
    (eT eV eP : ExpHOL 64) (n : Nat) (t : EIdx) (ev : Array EIdx) (ov : Nat) (pend : List EIdx) (w : BitVec 64)
    (hR : bevBeR ∈ D) (hF : Γ.get beF = some (BitVec.ofNat 64 (n + 1))) (hT : sev Γ eT = some (Enc.idxW t))
    (hV : sev Γ eV = some (cellA C ov)) (hP : sev Γ eP = some w)
    (hspec : SpecR (σ := σ) (Pre (ctxH C H) s (bevBeParams.zip [BitVec.ofNat 64 n, Enc.idxW t, cellA C ov, w])) bevBeBody s
      (betaEnvA n t ev pend) (PostWS (ctxH C H))) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (beRec eT eV eP) s (betaEnvA n t ev pend) (PostWS (ctxH C Hc)) :=
  specR_callWSH hp bevBeR fBe bevBeParams [.op .sub [vv beF, .const 1], eT, eV, eP] bevBeBody
    [BitVec.ofNat 64 n, Enc.idxW t, cellA C ov, w] (by decide) rfl hR hc.be
    ⟨by simp [sev, hF]; exact ofNat_succ_sub_one n, hT, hV, hP, trivial⟩ hspec

theorem bevBe_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BeAll C) :
    ∀ n, n < 2 ^ 64 → ∀ (t : EIdx) (ev : Array EIdx) (pend : List EIdx) (ov : Nat) (w : BitVec 64) (s : AState)
      (Hc : List (BitVec 64)), BlkAt Hc ov (ev.toList.map Enc.idxW) → ev.size < 2 ^ 58 → PendL C.HB Hc w pend →
      SpecR (σ := σ) (Pre (ctxH C Hc) s (bevBeParams.zip [BitVec.ofNat 64 n, Enc.idxW t, cellA C ov, w])) bevBeBody s
        (betaEnvA n t ev pend) (PostWS (ctxH C Hc)) := by
  intro n
  induction n with
  | zero =>
    intro _ t ev pend ov w s Hc hb hsz hl
    refine specR_prologue (be_postWS_locals _) (bevBe_none _ _) ?_
    rw [betaEnvA.eq_1]
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, bevBeParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_beFinI ra hok hc (List.prefix_refl _) t ev ov pend w hb hsz hl (by decide)
      (by simp +decide [Env.get, bevBeParams, ctxEnv]) (by simp +decide [Env.get, bevBeParams, ctxEnv])
      (by simp +decide [Env.get, bevBeParams, ctxEnv])
  | succ n ih =>
    intro hn t ev pend ov w s Hc hb hsz hl
    refine specR_prologue (be_postWS_locals _) (bevBe_none _ _) ?_
    rw [betaEnvA.eq_def]; dsimp only
    have hn0 : BitVec.ofNat 64 (n + 1) ≠ 0 := ofNat_ne_zero (n + 1) (by omega) hn
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, bevBeParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn0)
      (fun h => absurd rfl h) (fun _ => ?_)
    have hbL := blkAt_get0 hb
    refine Knot.specR_tagIteV beT t 5 (by decide) (by decide) (by simp +decide [Env.get, bevBeParams, ctxEnv])
      (fun htg => ?_) (fun htg5 => ?_)
    · -- λ
      rw [ite_eq_left (show (t.tag == ETag.lam) = true by simp [htg, ETag.lam])]
      cases pend with
      | nil =>
        simp only [PendL] at hl; subst hl
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get, bevBeParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        exact specR_beFinI ra hok hc (List.prefix_refl _) t ev ov [] 0 hb hsz rfl (by decide)
          (by simp +decide [Env.get, bevBeParams, ctxEnv]) (by simp +decide [Env.get, bevBeParams, ctxEnv])
          (by simp +decide [Env.get, bevBeParams, ctxEnv])
      | cons a rest =>
        obtain ⟨o, w', rfl, h0, h1, hl'⟩ := hl
        refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
        have hol : o < Hc.length := (List.getElem?_eq_some_iff.mp h0).1
        have hHN' : Hc.length ≤ C.HN := hHN
        have hne : cellA C o ≠ 0 := ExSP.cellA_ne0 C hok o (by omega)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, bevBeParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
          (fun h => absurd rfl h) (fun _ => ?_)
        refine UD.specR_heapLoadI' (C := ctxH C Hc) bevBeA (vv beP) o _ h0 (by decide)
          (by simp +decide [Env.get, bevBeParams, ctxEnv]; rfl) ?_
        refine UD.specR_heapLoadI' (C := ctxH C Hc) beP2 (offB (vv beP) 1) (o + 1) _ h1 (by decide)
          (by simp +decide [sev, offB, Env.get, bevBeParams, ctxEnv]; exact cellA_add8 C o) ?_
        refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
        refine specR_assignI lDh (vv beT) (Enc.idxW t) (by decide) (by simp +decide [Env.get, bevBeParams, ctxEnv]) ?_
        refine specR_viewP (C := ctxH C Hc) t (by simp) (by simp +decide [Env.get] <;> rfl)
          (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun vw P hv htn _ => ?_)
        have h5 : vw.tagN = 5 := by rw [htn, htg]; rfl
        obtain ⟨ty, b, rfl⟩ : ∃ ty b, vw = .lam ty b := by
          cases vw <;> simp [ENodeView.tagN] at h5 ⊢
        refine specR_runBind (ExI.viewBind_run t (Or.inl (by rw [htg]; rfl)) s _ hv) ?_
        simp only [projBind]
        refine specR_loadI' bevBeB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, offB]) rfl
          (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW ty) (Enc.idxW b) [] []) ?_
        refine Big.specR_dropM ?_
        refine UD.specR_heapLoadI' (C := ctxH C Hc) beL (vv beV) ov (BitVec.ofNat 64 ev.size)
          (by show Hc[ov]? = _; rw [List.getElem?_eq_getElem hbL.1, hbL.2]; simp) (by decide)
          (by simp +decide [Env.get, bevBeParams, ctxEnv]; rfl) ?_
        by_cases g : ev.size < 2 ^ 57
        swap
        · exact specR_ifI _ 0 (by simp +decide [sev, Env.get]; rw [be_ltw _ _ (by omega) (by decide)]; simpa using g)
            (fun h => absurd rfl h) (fun _ => specR_hangI)
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get]; rw [be_ltw _ _ (by omega) (by decide)]; simpa using g)
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine ExPre.specR_callAppF (C := ctxH C Hc) (ctxOK_H hok Hc) hc.app beVs (vv beV) (vv bevBeA) ov
          (ev.toList.map Enc.idxW) (Enc.idxW a) (by decide) hb (by simp +decide [sev, Env.get, bevBeParams, ctxEnv] <;> rfl)
          (by simp +decide [sev, Env.get]) (fun H1 o1 hp1 _ hb1 => ?_)
        have hb1' : BlkAt H1 o1 ((ev.push a).toList.map Enc.idxW) := by simpa using hb1
        exact specR_beRecI hc hp1 (vv bevBeB) (vv beVs) (vv beP2) n b (ev.push a) o1 rest w' (by decide)
          (by simp +decide [Env.get, bevBeParams, ctxEnv]) (by simp +decide [sev, Env.get])
          (by simp +decide [sev, Env.get]; rfl) (by simp +decide [sev, Env.get])
          (ih (by omega) b (ev.push a) rest o1 w' s H1 hb1' (by simp; omega) (pendL_mono hp1 rest w' hl'))
    · rw [ite_eq_right (show ¬ (t.tag == ETag.lam) = true by simpa [ETag.lam] using htg5)]
      refine Knot.specR_tagIteV beT t 7 (by decide) (by decide) (by simp +decide [Env.get, bevBeParams, ctxEnv])
        (fun htg => ?_) (fun htg7 => ?_)
      · -- let
        rw [ite_eq_left (show (t.tag == ETag.letE) = true by simp [htg, ETag.letE])]
        refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
        refine specR_assignI lDh (vv beT) (Enc.idxW t) (by decide) (by simp +decide [Env.get, bevBeParams, ctxEnv]) ?_
        refine specR_viewP (C := ctxH C Hc) t (by simp) (by simp +decide [Env.get] <;> rfl)
          (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun vw P hv htn _ => ?_)
        refine specR_congr (view_bind_eq t vw _ s hv) ?_
        have h7 : vw.tagN = 7 := by rw [htn, htg]; rfl
        obtain ⟨ty, v, b, rfl⟩ : ∃ ty v b, vw = .letE ty v b := by
          cases vw <;> simp [ENodeView.tagN] at h7 ⊢
        dsimp only
        have er : encEView (.letE ty v b) = [Enc.idxW ty, Enc.idxW v, Enc.idxW b] := rfl
        refine specR_loadI' bevBeA _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW v) (by decide) (by simp +decide [sev, offB]) rfl
          (by simpa [er] using wordsAt_mem1 P (Enc.idxW ty) (Enc.idxW v) [Enc.idxW b] []) ?_
        refine specR_loadI' bevBeB _ (P + 16) (P + BitVec.ofNat 64 (8 * 2)) (Enc.idxW b) (by decide)
          (by simp +decide [sev, offB]) rfl
          (by simpa [er] using wordsAt_get P [Enc.idxW ty, Enc.idxW v, Enc.idxW b] 2 (by simp) []) ?_
        refine Big.specR_dropM ?_
        refine UD.specR_heapLoadI' (C := ctxH C Hc) beL (vv beV) ov (BitVec.ofNat 64 ev.size)
          (by show Hc[ov]? = _; rw [List.getElem?_eq_getElem hbL.1, hbL.2]; simp) (by decide)
          (by simp +decide [Env.get, bevBeParams, ctxEnv]; rfl) ?_
        by_cases g : ev.size < 2 ^ 57
        swap
        · exact specR_ifI _ 0 (by simp +decide [sev, Env.get]; rw [be_ltw _ _ (by omega) (by decide)]; simpa using g)
            (fun h => absurd rfl h) (fun _ => specR_hangI)
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get]; rw [be_ltw _ _ (by omega) (by decide)]; simpa using g)
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine ILP.callE_spec (C := ctxH C Hc) beV2 ExQ.fIrr ExQ.irrParams
          [vv beV, .const 0, vv beL, .const (BitVec.ofNat 64 coreWalkFuel), vv bevBeA, .const 0] (ExQ.irrBody C)
          [cellA C ov, BitVec.ofNat 64 0, BitVec.ofNat 64 ev.size, BitVec.ofNat 64 coreWalkFuel, Enc.idxW v,
            BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.c.irr
          ⟨by simp +decide [sev, Env.get, bevBeParams, ctxEnv] <;> rfl, rfl, by simp +decide [sev, Env.get], rfl,
            by simp +decide [sev, Env.get], rfl, trivial⟩
          (ExQ.irr_spec ra (ctxH C Hc) (ctxOK_H hok Hc) (be_codesQ_H hc.c.q Hc) ev ov hb (by omega) s coreWalkFuel 0
            ev.size 0 v CV.coreWalkFuel_lt (by decide) (by omega) (by decide)) (fun v2 s1 => ?_)
        refine ExPre.specR_callAppF (C := ctxH C Hc) (ctxOK_H hok Hc) hc.app beVs (vv beV) (vv beV2) ov
          (ev.toList.map Enc.idxW) (Enc.idxW v2) (by decide) hb (by simp +decide [sev, Env.get, bevBeParams, ctxEnv] <;> rfl)
          (by simp +decide [sev, Env.get]) (fun H1 o1 hp1 _ hb1 => ?_)
        have hb1' : BlkAt H1 o1 ((ev.push v2).toList.map Enc.idxW) := by simpa using hb1
        exact specR_beRecI hc hp1 (vv bevBeB) (vv beVs) (vv beP) n b (ev.push v2) o1 pend w (by decide)
          (by simp +decide [Env.get, bevBeParams, ctxEnv]) (by simp +decide [sev, Env.get])
          (by simp +decide [sev, Env.get]; rfl) (by simp +decide [sev, Env.get, bevBeParams, ctxEnv])
          (ih (by omega) b (ev.push v2) pend o1 w s1 H1 hb1' (by simp; omega) (pendL_mono hp1 pend w hl))
      · rw [ite_eq_right (show ¬ (t.tag == ETag.letE) = true by simpa [ETag.letE] using htg7)]
        refine specR_ifI _ (isAppW (Enc.idxW t))
          (Ex2.sev_isApp _ beT _ (by simp +decide [Env.get, bevBeParams, ctxEnv])) (fun hne => ?_) (fun heq => ?_)
        · have htg : t.tag = 4 := (isApp_iff t).mp hne
          rw [ite_eq_left (show (t.tag == ETag.app) = true by simp [htg, ETag.app])]
          refine specR_callNIM beH fGetAppFn [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv beT]
            getAppFnBody [BitVec.ofNat 64 coreWalkFuel, Enc.idxW t] (by decide) rfl (by decide) hc.gaf
            ⟨rfl, by simp +decide [sev, Env.get, bevBeParams, ctxEnv], trivial⟩
            (fun a w' s' st => Post (ctxH C Hc) s a w' s' st)
            (fun a w s' st ⟨_, hs, hsr⟩ => hs ▸ hsr)
            (fun u hu _ hlk t' ht => by
              subst ht
              exact getAppFn_spec (ctxH C Hc) hc.gaf coreWalkFuel t s CV.coreWalkFuel_lt t'
                ⟨hu, hlk 0 (by decide), hlk 1 (by decide)⟩)
            (fun h wh s' st ⟨hwh, hs, _⟩ => ?_)
          subst hwh hs
          refine Knot.specR_tagIteV beH h 5 (by decide) (by decide) (by simp +decide [Env.get])
            (fun hhl => ?_) (fun hhl => ?_)
          · rw [ite_eq_left (show (h.tag == ETag.lam) = true by simp [hhl, ETag.lam])]
            refine specR_callNIH (C := ctxH C Hc) beQ fPsp psParams
              [.const (BitVec.ofNat 64 coreWalkFuel), vv beV, vv beT, vv beP] (psBody C)
              [BitVec.ofNat 64 coreWalkFuel, cellA C ov, Enc.idxW t, w] (by decide) rfl (by decide) hc.c.ps
              ⟨rfl, by simp +decide [sev, Env.get, bevBeParams, ctxEnv] <;> rfl,
                by simp +decide [sev, Env.get, bevBeParams, ctxEnv], by simp +decide [sev, Env.get, bevBeParams, ctxEnv], trivial⟩
              (bevPostPL C Hc) (fun r w' _ H' => PendL C.HB H' w' r)
              (fun r w' s' st ⟨H', hp', hw', hsr⟩ => ⟨H', hp', hw', hsr⟩)
              (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu psParams _ rfl hlk)
                (ps_spec ra C hok hc.c ev ov Hc hb (by omega) coreWalkFuel CV.coreWalkFuel_lt t pend w _ Hc
                  (List.prefix_refl _) hl))
              (fun r w' s' H' hp' hw' => ?_)
            exact specR_beRecI hc hp' (vv beH) (vv beV) (vv beQ) n h ev ov r w' (by decide)
              (by simp +decide [Env.get, bevBeParams, ctxEnv]) (by simp +decide [sev, Env.get])
              (by simp +decide [sev, Env.get, bevBeParams, ctxEnv]) (by simp +decide [sev, Env.get])
              (ih (by omega) h ev r ov w' s' H' (blkAt_mono hb hp') hsz hw')
          · rw [ite_eq_right (show ¬ (h.tag == ETag.lam) = true by simpa [ETag.lam] using hhl)]
            exact specR_beFinI ra hok hc (List.prefix_refl _) t ev ov pend w hb hsz hl (by decide)
              (by simp +decide [Env.get, bevBeParams, ctxEnv]) (by simp +decide [Env.get, bevBeParams, ctxEnv])
              (by simp +decide [Env.get, bevBeParams, ctxEnv])
        · have htg : ¬ t.tag = 4 := fun h => (isApp_iff t).mpr h heq
          rw [ite_eq_right (show ¬ (t.tag == ETag.app) = true by simpa [ETag.app] using htg)]
          exact specR_beFinI ra hok hc (List.prefix_refl _) t ev ov pend w hb hsz hl (by decide)
            (by simp +decide [Env.get, bevBeParams, ctxEnv]) (by simp +decide [Env.get, bevBeParams, ctxEnv])
            (by simp +decide [Env.get, bevBeParams, ctxEnv])

end

/-! ## `betaEnv1(b, v)`: `betaEnvA` under the one-entry environment `[v]` -/

def fBe1 := ofString "betaEnv1"
def b1B := ofString "be1_b"
def b1V := ofString "be1_v"
def b1W := ofString "be1_w"
def b1R := ofString "be1_r"
def be1Params : List MlS := [b1B, b1V]
def be1Locals : List MlS := [b1W, b1R]

def be1Body (C : Ctx) : ProgHOL 64 := prologue be1Locals
  (allocP C b1W (.const 16) (.seq (.store (vv b1W) (.const 1)) (.seq (.store (offB (vv b1W) 1) (vv b1V))
  (.seq (.call (some (some (.local, b1R), none)) fBe [.const (BitVec.ofNat 64 coreWalkFuel), vv b1B, vv b1W, .const 0])
    (.return (vv b1R))))))

structure BeAll1 (C : Ctx) : Prop where
  a : BeAll C
  one : C.code.lookup fBe1 = some (be1Params.map (fun p => (p, ShapeHOL.one)), be1Body C, .one)

section
variable {σ : Type}

theorem be1_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ be1Locals → (ctxEnv C ++ be1Params.zip vals).get x = none :=
  Knot.params_none C be1Locals be1Params vals (by decide) (by decide)

theorem be1_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BeAll C)
    (b v : EIdx) (s : AState) :
    SpecR (σ := σ) (Pre C s (be1Params.zip [Enc.idxW b, Enc.idxW v])) (be1Body C) s
      (betaEnvA coreWalkFuel b #[v] []) (PostWS C) := by
  refine specR_prologue (be_postWS_locals _) (be1_none _ _) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  refine specR_allocI (C := C) b1W (.const 16) 2 (by omega) (by decide) (fun _ => rfl)
    (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : C.H <+: H1 := hp1
  have hL := hp1'.length_le
  change SpecR (Inv (ctxH C (H1 ++ ws)) s ((b1W, cellA C H1.length) :: _) _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (vv b1W) (.const 1) H1.length (by show _ < (H1 ++ ws).length; simp; omega)
    1 (by simp [sev, Env.get] <;> rfl) rfl ?_
  refine specR_heapStoreI (ctxOK_H hok _) (offB (vv b1W) 1) (vv b1V) (H1.length + 1)
    (by show _ < ((H1 ++ ws).set _ _).length; simp; omega) (Enc.idxW v)
    (sev_offB C _ 1 (by simp [sev, Env.get] <;> rfl)) (by simp +decide [sev, Env.get, be1Params, ctxEnv]) ?_
  have hpre : C.H <+: ((H1 ++ ws).set H1.length 1).set (H1.length + 1) (Enc.idxW v) :=
    prefix_set_ge (prefix_set_ge (hp1'.trans (List.prefix_append _ _)) _ (by omega) _) _ (by omega) _
  have hblk : BlkAt (((H1 ++ ws).set H1.length 1).set (H1.length + 1) (Enc.idxW v)) H1.length
      ((#[v] : Array EIdx).toList.map Enc.idxW) := by
    refine ⟨by simp [List.getElem?_set, hws], fun i hi => ?_⟩
    simp at hi; subst hi; simp [List.getElem?_set, hws]
  have e : ctxH C (((ctxH C (H1 ++ ws)).H.set H1.length 1).set (H1.length + 1) (Enc.idxW v)) =
      ctxH C (((H1 ++ ws).set H1.length 1).set (H1.length + 1) (Enc.idxW v)) := rfl
  refine specR_callWSH (C := C) (Hc := C.H) hpre b1R fBe bevBeParams
    [.const (BitVec.ofNat 64 coreWalkFuel), vv b1B, vv b1W, .const 0] bevBeBody
    [BitVec.ofNat 64 coreWalkFuel, Enc.idxW b, cellA C H1.length, 0] (by decide) rfl (by decide) hc.be
    ⟨rfl, by simp +decide [sev, Env.get, be1Params, ctxEnv], by simp [sev, Env.get] <;> rfl, rfl, trivial⟩
    (bevBe_spec ra C hok hc coreWalkFuel CV.coreWalkFuel_lt b #[v] [] H1.length 0 s _ hblk (by simp) rfl)

/-- Calling `rangeCopy`. -/
theorem specR_rcI {β : Type} {C : Ctx} (hok : CtxOK C)
    (hcr : C.code.lookup fRcp = some (bevRcParams.map (fun p => (p, ShapeHOL.one)), bevRcBody C, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (eY eS eN : ExpHOL 64) (oy : Nat)
    (xs : List (BitVec 64)) (a n : Nat) (hx : x ∈ D) (hblk : BlkAt C.H oy xs) (han : a ≤ n) (hn : n ≤ xs.length)
    (hsz : xs.length < 2 ^ 58)
    (hey : sev Γ eY = some (cellA C oy)) (hea : sev Γ eS = some (BitVec.ofNat 64 a))
    (hen : sev Γ eN = some (BitVec.ofNat 64 n))
    (hk : ∀ (H' : List (BitVec 64)) o, C.H <+: H' → BlkAt H' o (xs.extract a n) →
      SpecR (Inv (ctxH C H') s ((x, cellA C o) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fRcp [eY, eS, eN]) rest) s m R := by
  refine specR_congr (m' := (pure (xs.extract a n) : AM (List (BitVec 64))) >>= fun _ => m) rfl ?_
  refine specR_callNIH x fRcp bevRcParams [eY, eS, eN] (bevRcBody C) [cellA C oy, BitVec.ofNat 64 a, BitVec.ofNat 64 n]
    (by decide) rfl hx hcr ⟨hey, hea, hen, trivial⟩
    (fun ys w s' st => (pure (xs.extract a n) : AM (List (BitVec 64))) s = .ok (ys, s') ∧ ExPre.PostBW C s ys w s' st)
    (fun ys w s' H' => ys = xs.extract a n ∧ s' = s ∧ ∃ o, w = cellA C o ∧ BlkAt H' o ys)
    (fun ys w s' st ⟨hrun, hs, H', o, hp, _, hw, hb, hsr⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨H', hp, ⟨rfl, hs, o, hw, hb⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu bevRcParams _ rfl hlk)
      (bevRc_spec C hok s oy xs a n hblk han hn hsz)))
    (fun ys w s' H' hp ⟨hys, hs, o, hw, hb⟩ => ?_)
  subst hys hs hw
  exact hk H' o hp hb

/-- Calling `listOfRange` from the empty list. -/
theorem specR_lorI {β : Type} {C : Ctx} (hok : CtxOK C)
    (hcl : C.code.lookup fLor = some (lorParams.map (fun p => (p, ShapeHOL.one)), lorBody C, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (eB eI eJ : ExpHOL 64)
    (args : Array EIdx) (o i j : Nat) (hx : x ∈ D) (hb : BlkAt C.H o (args.toList.map Enc.idxW))
    (hsz : args.size < 2 ^ 58) (hi : i < 2 ^ 64) (hj : j ≤ args.size)
    (heb : sev Γ eB = some (cellA C o)) (hei : sev Γ eI = some (BitVec.ofNat 64 i))
    (hej : sev Γ eJ = some (BitVec.ofNat 64 j))
    (hk : ∀ (H' : List (BitVec 64)) w, C.H <+: H' → PendL C.HB H' w ((args.toList.drop i).take (j - i)) →
      SpecR (Inv (ctxH C H') s ((x, w) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fLor [eB, eI, eJ, .const 0]) rest) s m R := by
  refine specR_congr (m' := (pure ((args.toList.drop i).take (j - i) ++ []) : AM (List EIdx)) >>= fun _ => m) rfl ?_
  refine specR_callNIH x fLor lorParams [eB, eI, eJ, .const 0] (lorBody C)
    [cellA C o, BitVec.ofNat 64 i, BitVec.ofNat 64 j, 0] (by decide) rfl hx hcl ⟨heb, hei, hej, rfl, trivial⟩
    (fun r w s' st => (pure ((args.toList.drop i).take (j - i) ++ []) : AM (List EIdx)) s = .ok (r, s') ∧
      bevPostPL C C.H r w s' st)
    (fun r w s' H' => r = (args.toList.drop i).take (j - i) ++ [] ∧ s' = s ∧ PendL C.HB H' w r)
    (fun r w s' st ⟨hrun, H', hp, hw, hsr⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨H', hp, ⟨rfl, rfl, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu lorParams _ rfl hlk)
      (lor_spec C hok hcl args o C.H hb hsz i hi (j - i) j [] 0 s C.H rfl hj (List.prefix_refl _) rfl)))
    (fun r w s' H' hp ⟨hr, hs, hw⟩ => ?_)
  subst hr hs
  exact hk H' w hp (by simpa using hw)

end

end ConPanqueque.T.WC
