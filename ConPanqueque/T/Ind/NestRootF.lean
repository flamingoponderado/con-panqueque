import ConPanqueque.T.Ind.NestFramesAll
import ConPanqueque.T.Ind.NestRoot

/-!
# `nestRootF`: every member's constructors through `nestCtorsF` at the root frame, threading the walk's state

The frame-aware replacement of `nestRoot` (`NestRoot`): the state is the 3-word block `[keys, active, ctorNfs]`, the
frames an empty block, the members block doubling as the names block.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def nrfT := ofString "nrf_t"
def nrfNs := ofString "nrf_ns"
def nrfOuts := ofString "nrf_outs"
def nrfMs := ofString "nrf_ms"
def nrfNP := ofString "nrf_np"
def nrfHi := ofString "nrf_hi"
def nrfUs := ofString "nrf_us"
def nrfDH := ofString "nrf_dh"
def nrfDn := ofString "nrf_dn"
def nrfPs := ofString "nrf_ps"
def nrfPg := ofString "nrf_pg"
def nrfSrt := ofString "nrf_srt"
def nrfBd := ofString "nrf_bd"
def nrfL := ofString "nrf_l"
def nrfP := ofString "nrf_p"
def nrfCs := ofString "nrf_cs"
def nrfE0 := ofString "nrf_e0"
def nrfR := ofString "nrf_r"
def nrfO := ofString "nrf_o"
def nrfNs2 := ofString "nrf_ns2"
def nrfOuts2 := ofString "nrf_outs2"
def nrfR2 := ofString "nrf_r2"
def fNrf := ofString "nestRootF"

def nrfParams : List MlS := [nrfT, nrfNs, nrfOuts, nrfMs, nrfNP, nrfHi, nrfUs, nrfDH, nrfDn, nrfPs, nrfPg, nrfSrt, nrfBd]
def nrfLocals : List MlS := [nrfL, nrfP, nrfCs, nrfE0, nrfR, nrfO, nrfNs2, nrfOuts2, nrfR2]

def nrfBody (C : Ctx) : ProgHOL 64 := prologue nrfLocals
  (.seq (.assign .local nrfL (.load .one (vv nrfMs)))
  (.ite (.cmp .lower (vv nrfT) (vv nrfL))
    (.seq (.assign .local nrfP (.load .one (.op .add [.op .add [vv nrfMs, .const 8], .shift .lsl (vv nrfT) (.const 3)])))
    (.seq (.assign .local nrfCs (.load .one (.op .add [vv nrfP, .const 24])))
    (alloc1 C nrfE0 (.const 0)
    (.seq (.call (some (some (.local, nrfR), none)) fNcg
        [vv nrfCs, .const 0, vv nrfNs, vv nrfE0, vv nrfHi, vv nrfUs, vv nrfPs, vv nrfDH, vv nrfDn, vv nrfMs, vv nrfPg,
          .const 0, .const 1, vv nrfMs, vv nrfNP, vv nrfUs, vv nrfPs, vv nrfSrt, vv nrfBd])
    (.seq (.assign .local nrfO (.load .one (vv nrfR)))
    (.seq (.assign .local nrfNs2 (.load .one (.op .add [vv nrfR, .const 8])))
    (.seq (.call (some (some (.local, nrfOuts2), none)) ExPre.fAppend [vv nrfOuts, vv nrfO])
    (.seq (.call (some (some (.local, nrfR2), none)) fNrf
        [.op .add [vv nrfT, .const 1], vv nrfNs2, vv nrfOuts2, vv nrfMs, vv nrfNP, vv nrfHi, vv nrfUs, vv nrfDH,
          vv nrfDn, vv nrfPs, vv nrfPg, vv nrfSrt, vv nrfBd])
      (.return (vv nrfR2))))))))))
    (alloc2 C nrfR (vv nrfOuts) (vv nrfNs) (.return (vv nrfR)))))

structure NRFCodes (C : Ctx) : Prop where
  nfr : NFRCodes C
  self : C.code.lookup fNrf = some (nrfParams.map (fun p => (p, ShapeHOL.one)), nrfBody C, .one)

section
variable {σ : Type}

theorem nrf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nrfLocals → (ctxEnv C ++ nrfParams.zip vals).get x = none :=
  Knot.params_none C nrfLocals nrfParams vals (by decide) (by decide)

/-- `nestRootF`'s answer `[outs, ns]`. -/
def PostNRF (C : Ctx) (r : List (List (List NestFieldKind × EIdx)) × NestState) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  ∃ H' o oo on, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (cellA C oo) ∧ PRep C H' oo (OutsRep C) r.1 ∧
    H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2 ∧ SR (ctxH C H') s' st

theorem postNRF_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNRF C a w s' st → PostNRF C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, oo, on, hp, hw, h1, h2, h3, h4, hs⟩ =>
    ⟨H', o, oo, on, hp, hw, h1, h2, h3, h4, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 32000000 in
/-- **`nestRootF`** over the members from `t` on. -/
theorem nrf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (C : Ctx)
    (ms : List MemberShape) (om : Nat) (ctx : NestCtx) (pp : Nat) (hG : NGood σ mode C ms om ctx pp)
    (hcode : NRFCodes C) (holes : List EIdx) (pdh pg : Nat)
    (hdh : BlkAt C.H pdh ((ctx.params ++ holes).map Enc.idxW)) (hpg : BlkAt C.H pg ([] : List (BitVec 64)))
    (hcs : ∀ m ∈ ms, m.ctors.length < 2 ^ 58 ∧ ∀ c ∈ m.ctors, CVDen c.1 C.St) :
    ∀ f t (ns : NestState) (outs : List (List (List NestFieldKind × EIdx))) (ons oouts : Nat) (H : List (BitVec 64))
      (s : AState), ms.length - t = f → t ≤ ms.length → C.H <+: H → NSRep C H ons ns → PRep C H oouts (OutsRep C) outs →
      SpecR (σ := σ) (Pre (ctxH C H) s (nrfParams.zip [BitVec.ofNat 64 t, cellA C ons, cellA C oouts, cellA C om,
        BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 (ctx.hiAt 0), Enc.idxW ctx.lvls, cellA C pdh,
        BitVec.ofNat 64 ctx.params.length, cellA C pp, cellA C pg, Enc.idxW ctx.sort, boolW ctx.bound])) (nrfBody C) s
        (nestRoot mode C.fe ctx holes ((ms.drop t).map (·.ctors)) ns outs) (PostNRF (ctxH C H)) := by
  have hok := hG.hok
  have hE := hG.hE
  have hM := hE.hM
  have hml := hE.hml
  have hP0 : ProgOK C C.H pg ([] : List NestHole) :=
    ⟨⟨[], rfl, by simpa using hpg, fun i hi => by simp at hi⟩, by simp, fun k hk => by simp at hk⟩
  intro f
  induction f with
  | zero =>
    intro t ns outs ons oouts H s hf ht hp hns houts
    have htl : t = ms.length := by omega
    subst htl
    refine specR_prologue (postNRF_locals _) (nrf_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nrfL (vv nrfMs) om _ (get_prefix hM.1 hp) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv,
      Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.map_nil, nestRoot]
    refine specR_alloc2I (ctxOK_H hok H) nrfR (vv nrfOuts) (vv nrfNs) (cellA C oouts) (cellA C ons) (by decide)
      (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv])) (fun _ => (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv])) (fun H2 ws hp2 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H2 ws (cellA C oouts) (cellA C ons) hws
    have h2 := img2_prefix H2 ws (cellA C oouts) (cellA C ons) hws
    have hp2' : H <+: _ := (hp2 : H <+: H2).trans h2
    exact specR_returnI (vv nrfR) (cellA C H2.length) (by simp [sev, Env.get_cons]; rfl) (fun tt ht =>
      ⟨_, H2.length, oouts, ons, hp2', rfl, g0, pRep_mono hp2' (fun _ _ => outsRep_mono hp2') houts, g1,
        nsRep_mono hp2' hns, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro t ns outs ons oouts H s hf ht hp hns houts
    have htl : t < ms.length := by omega
    refine specR_prologue (postNRF_locals _) (nrf_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nrfL (vv nrfMs) om _ (get_prefix hM.1 hp) (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff t ms.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, nrfParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr htl]) (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨omt, hmt, hrep⟩ := hM.2 t htl
    obtain ⟨-, -, -, ⟨ol, hol, hcsr⟩⟩ := hrep
    refine UD.specR_heapLoadI' (C := ctxH C H) nrfP _ (om + 1 + t) _ (get_prefix hmt hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]; show _ = cellA C (om + 1 + t)
          rw [← cellA_shl C (om + 1) t (by omega), ← cellA_add8]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nrfCs _ (omt + 3) _ (get_prefix hol hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C omt 3) ?_
    rw [List.drop_eq_getElem_cons htl, List.map_cons, nestRoot]
    refine specR_alloc1I (ctxOK_H hok H) nrfE0 (.const 0) 0 (by decide) (fun _ => rfl) (fun Ha wsa hpa hwsa => ?_)
    have ga : ((Ha ++ wsa).set Ha.length 0)[Ha.length]? = some 0 := by simp [List.getElem?_set, hwsa]
    have hpa' : H <+: _ := (hpa : H <+: Ha).trans (img1_prefix Ha wsa 0 hwsa)
    have he0 : PRep C ((Ha ++ wsa).set Ha.length 0) Ha.length (OutRep C) ([] : List (List NestFieldKind × EIdx)) :=
      ⟨[], rfl, ⟨by simpa using ga, fun i hi => by simp at hi⟩, fun i hi => by simp at hi⟩
    have hmc := hcs ms[t] (List.getElem_mem htl)
    have hnms : PtrsRep C C.H om (NameRep C C.H) ctx.names := by rw [hE.hN]; exact ptrsRep_names hM
    refine specR_callNIH (C := ctxH C _) nrfR fNcg ncgParams
      [vv nrfCs, .const 0, vv nrfNs, vv nrfE0, vv nrfHi, vv nrfUs, vv nrfPs, vv nrfDH, vv nrfDn, vv nrfMs, vv nrfPg,
        .const 0, .const 1, vv nrfMs, vv nrfNP, vv nrfUs, vv nrfPs, vv nrfSrt, vv nrfBd] (ncgBody C)
      ([cellA C ol, BitVec.ofNat 64 0, cellA C ons, cellA C Ha.length, BitVec.ofNat 64 (ctx.hiAt 0), Enc.idxW ctx.lvls,
        cellA C pp, cellA C pdh, BitVec.ofNat 64 ctx.params.length, cellA C om, cellA C pg, BitVec.ofNat 64 0,
        rtW true] ++ cxW C om ctx pp)
      (by decide) rfl (by decide) hcode.nfr.ncg
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl, (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), by simp +decide [sev, Env.get_cons] <;> rfl, (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]),
        (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), rfl, rfl, (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, cxW, ctxEnv]), trivial⟩
      (PostNCG (ctxH C _)) (fun r w _ H' => ∃ o oo on, w = cellA C o ∧ H'[o]? = some (cellA C oo) ∧
        PRep C H' oo (OutRep C) r.1 ∧ H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
      (fun r w s' st ⟨H', o, oo, on, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, oo, on, hw, h1, h2, h3, h4⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ncgParams _ rfl hlk) (by
        have h := ncg_root (σ := σ) ra mode C ms om ctx pp hG [] pg (ctx.hiAt 0) ctx.lvls
          (let ⟨v, hv⟩ := hE.hlv; ⟨v, hv⟩) ctx.params holes pp pdh ctx.names om ms[t].ctors ol C.H (List.prefix_refl _)
          hP0 hE.hpp hdh (by have := hE.hpl; omega) hnms (by rw [hE.hN]; simp; omega) hcsr hmc.1 hmc.2 rfl _ 0 ns ons []
          Ha.length _ s rfl (by omega) (hp.trans hpa') (nsRep_mono hpa' hns) he0
        simp only [List.drop_zero, List.length_nil] at h; exact h))
      (fun r w s1 H1 hp1 ⟨o1, oo1, on1, hw1, h10, hout1, h11, hns1⟩ => ?_)
    subst hw1
    obtain ⟨o, ns2⟩ := r
    simp only at hout1 hns1 ⊢
    have hp1' : _ <+: H1 := hp1
    refine UD.specR_heapLoadI' (C := ctxH C H1) nrfO (vv nrfR) o1 _ h10 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) nrfNs2 _ (o1 + 1) _ h11 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C o1) ?_
    obtain ⟨os1, hl1, hb1, hr1⟩ := pRep_mono (hpa'.trans hp1') (fun _ _ => outsRep_mono (hpa'.trans hp1')) houts
    refine specR_appendI hok hcode.nfr.app H1 nrfOuts2 (vv nrfOuts) (vv nrfO) (os1.map (cellA C)) (cellA C oo1) oouts hb1
      (by decide) (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]) (by simp +decide [sev, Env.get_cons]) (fun H2 oo2 hp2 hb2 => ?_)
    have hout2 : PRep C H2 oo2 (OutsRep C) (outs ++ [o]) :=
      pRep_snoc os1 hl1 (fun i hi ho => outsRep_mono hp2 (hr1 i hi ho)) (outsRep_mono hp2 hout1) hb2
    refine specR_congr (m' := nestRoot mode C.fe ctx holes ((ms.drop (t + 1)).map (·.ctors)) ns2 (outs ++ [o]) >>=
      fun r => pure r) (by simp only [bind_pure]) ?_
    have hpH2 : C.H <+: H2 := ((hp.trans hpa').trans hp1').trans hp2
    refine specR_callNIH (C := ctxH C H2) nrfR2 fNrf nrfParams
      [.op .add [vv nrfT, .const 1], vv nrfNs2, vv nrfOuts2, vv nrfMs, vv nrfNP, vv nrfHi, vv nrfUs, vv nrfDH, vv nrfDn,
        vv nrfPs, vv nrfPg, vv nrfSrt, vv nrfBd] (nrfBody C)
      [BitVec.ofNat 64 (t + 1), cellA C on1, cellA C oo2, cellA C om, BitVec.ofNat 64 ctx.nP,
        BitVec.ofNat 64 (ctx.hiAt 0), Enc.idxW ctx.lvls, cellA C pdh, BitVec.ofNat 64 ctx.params.length, cellA C pp,
        cellA C pg, Enc.idxW ctx.sort, boolW ctx.bound] (by decide) rfl (by decide) hcode.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]; exact e_succ t,
        by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl, (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl),
        (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv] <;> rfl), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nrfParams, ctxEnv]), trivial⟩
      (PostNRF (ctxH C H2)) (fun r w _ H' => ∃ o oo on, w = cellA C o ∧ H'[o]? = some (cellA C oo) ∧
        PRep C H' oo (OutsRep C) r.1 ∧ H'[o + 1]? = some (cellA C on) ∧ NSRep C H' on r.2)
      (fun r w s' st ⟨H', o, oo, on, hp', hw, h1, h2, h3, h4, hsr⟩ => ⟨H', hp', ⟨o, oo, on, hw, h1, h2, h3, h4⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nrfParams _ rfl hlk)
        (ih (t + 1) ns2 (outs ++ [o]) on1 oo2 H2 s1 (by omega) (by omega) hpH2 (nsRep_mono hp2 hns1) hout2))
      (fun r w s3 H3 hp3 ⟨o3, oo3, on3, hw3, h1, h2, h3, h4⟩ => ?_)
    subst hw3
    exact specR_returnI _ (cellA C o3) (by simp [sev, Env.get_cons])
      (fun tt ht => ⟨H3, o3, oo3, on3, ((hpa'.trans hp1').trans hp2).trans hp3, rfl, h1, h2, h3, h4,
        sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
