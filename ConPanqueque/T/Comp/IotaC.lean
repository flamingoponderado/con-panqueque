import ConPanqueque.T.Comp.RescueC
import ConPanqueque.T.Core.IotaFire
import ConPanqueque.T.Core.FoldPrefix
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Composition: ι reduction at a recursor

`iotaRecAt` from `prepareMajor`, the family certificate and the reduct (`iotaFire`), given the knot's entries.
-/

namespace ConPanqueque.T.Comp

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.T.ILP (fInstLPF ilpfBody CodesILP ilpBody ilpParams)

/-- The code `iotaRecAt` runs besides the knot entries. -/
structure IoAll (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  io : IoCodes C pmBody (fmBody C) fiBody
  fi : FiCodes C
  fp : FP.CodesF C (FP.bodyF C)
  fpf : C.code.lookup fFpf = some (fpfParams.map (fun p => (p, ShapeHOL.one)), fpfBody C, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  ms : C.code.lookup fMemoSet = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoSetBody, .one)
  mi : C.code.lookup fMemoIns = some ([(pG, .one), (pLen, .one), (pVal, .one)], memoInsBody, .one)
  pm : PmAll mode C
  fm : FmAll C
  ilp : CodesILP C (ilpBody C)
  ilpf : C.code.lookup fInstLPF = some (ilpParams.map (fun p => (p, ShapeHOL.one)), ilpfBody C, .one)
  lb : C.code.lookup fLb = some (lbParams.map (fun p => (p, ShapeHOL.one)), lbBody, .one)

section
variable {σ : Type}

theorem io_pre (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (n : Nat) {C : Ctx}
    (hok : CtxOK C) (hc : IoAll mode C) (hn : n < 2 ^ 64) (hE : Ents (σ := σ) mode n C)
    (s : AState) (d : Nat) (hd : d < 2 ^ 63) (node : EIdx) (c : NIdx) (us : LsIdx) (cv : IConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List IRecRule) (q : Nat) (hci : CIE C.EB C.EH q (.recInfo cv mI rP isK rules))
    (hfc : C.fe.find? c = some (.recInfo cv mI rP isK rules))
    (sargs : List EIdx) (oa : Nat) (hba : BlkAt C.H oa (sargs.map Enc.idxW)) (hle : mI + 1 ≤ sargs.length) :
    SpecR (σ := σ) (Pre C s (ioParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW c, Enc.idxW us, ecell C q,
      cellA C oa, BitVec.ofNat 64 (mI + 1), Enc.idxW node, BitVec.ofNat 64 sargs.length])) (ioBody mode.verifiedChecks C) s
      (iotaRecAt mode (knot mode C n) C.fe d c us cv mI rP isK rules node sargs.length (takeEidx sargs.toArray (mI + 1)))
      (UD.PostO C) := by
  refine io_spec ra mode n C hok _ _ _ hc.io s d node c us cv mI rP isK rules q hci hfc sargs oa hba hle ?_ ?_ ?_
  · intro H s1 m rw hp hrules
    exact pm_pre ra mode n (ctxOK_H hok H) (by ctx_tr hc.pm) hn (hE.at H C.St) s1 d hd c isK rules rw m hrules
  · intro hv H s1 usj qj cvj cnP nF ind qr rl om margs hp hcij hrule ⟨cj, hfj⟩ hrl hbm t ht
    have hsl := blk_small0 hok (sr_weakenH ht.1 hp) hba
    have hml := blk_small0 (ctxOK_H hok H) ht.1 hbm
    simp only [List.length_map] at hsl hml
    exact fm_pre ra mode hv n hok hc.fm hn hE d hd s1 c us cv mI rP isK rules q hci hfc sargs oa hba hle hsl usj qj cvj
      cnP nF ind hcij hfj qr rl hrule hrl om margs hml H hp hbm t ht
  · intro H s1 wl rl om margs cnP hp ⟨o, hwo, hblk⟩ _ hnf hrP hcnP hbm t ht
    have h := ht.1
    obtain ⟨ks, hks⟩ := sr_lpDen h c _ hfc
    have hlen := sr_lpLen h c _ hfc
    simp only [IConstantInfo.toConstantVal] at hks hlen
    subst hwo
    have hok' := ctxOK_H hok H
    have hfi : FiCodes (ctxH C H) := by ctx_tr hc.fi
    have hRr : ∀ (H2 : List (BitVec 64)) s2, H <+: H2 → SpecR (σ := σ) (Pre (ctxH (ctxH C H) H2) s2 (rrParams.zip
        [BitVec.ofNat 64 (rP + rl.nfields), Enc.idxW rl.rhs, ecell C o, Enc.idxW us])) (rrBody C) s2
        (ruleRaw (rP + rl.nfields) rl.rhs cv.levelParams us) (PostK (ctxH (ctxH C H) H2)) := by
      intro H2 s2 hp2 t2 ht2
      have h2 := ht2.1
      obtain ⟨ks2, hks2⟩ := sr_lpDen h2 c _ hfc
      simp only [IConstantInfo.toConstantVal] at hks2
      exact rr_spec ra (ctxH C H2) (ctxOK_H hok H2) (by ctx_tr hc.ilp) hc.ilpf hc.lb s2 cv.levelParams ks2 rl.rhs
        (rP + rl.nfields) us o hblk hlen (by omega) hks2 (sr_stateOK h2) h2.cok.rn h2.cok.rl h2.cok.rls t2 ht2
    exact fi_spec ra (ctxH C H) hok' hfi s1 c us cv.levelParams rl.ctor rl.rhs rl.nfields rP node sargs mI margs cnP _ oa om
      (blkAt_mono hba hp) hle hbm hrP hcnP
      (fun H2 s2 hp2 => rb_spec (ctxH C H2) (ctxOK_H hok H2) hc.mg hc.mp hc.ms hc.mi hc.fi.rr fpfParams (by decide) rfl _
        hc.fpf s2 c rl.ctor cv.levelParams rl.rhs rP rl.nfields us _ hrP (hRr H2 s2 hp2)
        (fun hr62 H3 s3 b => fpf_spec ra (ctxH C H3) (ctxOK_H hok H3) (by ctx_tr hc.fp) s3 c us rP b rl.nfields hr62 hnf))
      hRr t ht

end

end ConPanqueque.T.Comp
