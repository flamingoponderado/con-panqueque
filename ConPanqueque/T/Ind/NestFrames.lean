import ConPanqueque.T.Ind.RFFrame
import ConPanqueque.T.Ind.NestFrameSorts
import ConPanqueque.T.Ind.NestCtors
import ConPanqueque.T.Ind.K53Tkb
import ConPanqueque.T.Ex.BinderPair
import ConPanqueque.T.Ex.RevList

/-!
# Nested positivity through container frames: the procedures

The twin's mutual block (`nestPos`, `nestCont`, `nestContKey`, `nestContNew`, `nestFrame`, `nestCtors`,
`nestFields`; `ConRon.Arena.Inductives.Positivity`) as one group of procedures, with helpers building a frame's keys,
holes, hole variables, members-shaped name block and constructor pairs.  Representation:

* the frames `prog` are a pointer block of hole records `[cname, lvls, ds, base, nIdx]` (`PRep … HoleRep`);
* the state `ns` is a fresh 3-word block `[keys, active, ctorNfs]` of pointer blocks (`NSRep`);
* every twin `fail` hangs, and so does an `appendBlock` whose appended block is too long.

The specs live in `NestFramesSpec` and the files after it; only `nestPosF` lowers the fuel.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def nqfFu := ofString "nqf_fu"
def nqfD := ofString "nqf_d"
def nqfKb := ofString "nqf_kb"
def nqfE := ofString "nqf_e"
def nqfPg := ofString "nqf_pg"
def nqfNs := ofString "nqf_ns"
def nqfMs := ofString "nqf_ms"
def nqfNp := ofString "nqf_np"
def nqfLv := ofString "nqf_lv"
def nqfPp := ofString "nqf_pp"
def nqfSrt := ofString "nqf_srt"
def nqfBd := ofString "nqf_bd"
def nqfLm := ofString "nqf_lm"
def nqfHi0 := ofString "nqf_hi0"
def nqfLp := ofString "nqf_lp"
def nqfHi := ofString "nqf_hi"
def nqfW := ofString "nqf_w"
def nqfO := ofString "nqf_o"
def nqfA := ofString "nqf_a"
def nqfB := ofString "nqf_b"
def nqfF := ofString "nqf_f"
def nqfB2 := ofString "nqf_b2"
def nqfQ := ofString "nqf_q"
def nqfK := ofString "nqf_k"
def nqfNb := ofString "nqf_nb"
def nqfNs2 := ofString "nqf_ns2"
def nqfNb2 := ofString "nqf_nb2"
def nqfR2 := ofString "nqf_r2"
def nqfG := ofString "nqf_g"
def nqfHd := ofString "nqf_hd"
def nqfI := ofString "nqf_i"
def nqfHn := ofString "nqf_hn"
def nqfLg := ofString "nqf_lg"
def nqfT := ofString "nqf_t"
def nqfN := ofString "nqf_n"
def nqfUs := ofString "nqf_us"
def nqfM := ofString "nqf_m"
def nqfR := ofString "nqf_r"
def fNqf := ofString "nestPosF"
def nqfParams : List MlS := [nqfFu, nqfD, nqfKb, nqfE, nqfPg, nqfNs, nqfMs, nqfNp, nqfLv, nqfPp, nqfSrt, nqfBd]
def nqfLocals : List MlS := [nqfLm, nqfHi0, nqfLp, nqfHi, nqfW, nqfO, nqfA, nqfB, nqfF, nqfB2, nqfQ, nqfK, nqfNb, nqfNs2, nqfNb2, nqfR2, nqfG, nqfHd, nqfI, nqfHn, nqfLg, nqfT, nqfN, nqfUs, nqfM, nqfR]

def ncfFu := ofString "ncf_fu"
def ncfKb := ofString "ncf_kb"
def ncfN := ofString "ncf_n"
def ncfUs := ofString "ncf_us"
def ncfArgs := ofString "ncf_args"
def ncfPg := ofString "ncf_pg"
def ncfNs := ofString "ncf_ns"
def ncfMs := ofString "ncf_ms"
def ncfNp := ofString "ncf_np"
def ncfLv := ofString "ncf_lv"
def ncfPp := ofString "ncf_pp"
def ncfSrt := ofString "ncf_srt"
def ncfBd := ofString "ncf_bd"
def ncfC := ofString "ncf_c"
def ncfNpc := ofString "ncf_npc"
def ncfLm := ofString "ncf_lm"
def ncfLp := ofString "ncf_lp"
def ncfHp := ofString "ncf_hp"
def ncfLa := ofString "ncf_la"
def ncfO := ofString "ncf_o"
def ncfQ := ofString "ncf_q"
def ncfDs := ofString "ncf_ds"
def ncfPc := ofString "ncf_pc"
def ncfNi := ofString "ncf_ni"
def ncfNI := ofString "ncf_nI"
def ncfCty := ofString "ncf_cty"
def ncfR := ofString "ncf_r"
def fNcf := ofString "nestContF"
def ncfParams : List MlS := [ncfFu, ncfKb, ncfN, ncfUs, ncfArgs, ncfPg, ncfNs, ncfMs, ncfNp, ncfLv, ncfPp, ncfSrt, ncfBd]
def ncfLocals : List MlS := [ncfC, ncfNpc, ncfLm, ncfLp, ncfHp, ncfLa, ncfO, ncfQ, ncfDs, ncfPc, ncfNi, ncfNI, ncfCty, ncfR]

def nckFu := ofString "nck_fu"
def nckKb := ofString "nck_kb"
def nckN := ofString "nck_n"
def nckUs := ofString "nck_us"
def nckDs := ofString "nck_ds"
def nckNpc := ofString "nck_npc"
def nckCty := ofString "nck_cty"
def nckPg := ofString "nck_pg"
def nckNs := ofString "nck_ns"
def nckMs := ofString "nck_ms"
def nckNp := ofString "nck_np"
def nckLv := ofString "nck_lv"
def nckPp := ofString "nck_pp"
def nckSrt := ofString "nck_srt"
def nckBd := ofString "nck_bd"
def nckAct := ofString "nck_act"
def nckLa := ofString "nck_la"
def nckDl := ofString "nck_dl"
def nckM := ofString "nck_m"
def nckLm := ofString "nck_lm"
def nckHi0 := ofString "nck_hi0"
def nckCl := ofString "nck_cl"
def nckKy := ofString "nck_ky"
def nckLk := ofString "nck_lk"
def nckM2 := ofString "nck_m2"
def nckKk := ofString "nck_kk"
def nckR := ofString "nck_r"
def fNck := ofString "nestContKeyF"
def nckParams : List MlS := [nckFu, nckKb, nckN, nckUs, nckDs, nckNpc, nckCty, nckPg, nckNs, nckMs, nckNp, nckLv, nckPp, nckSrt, nckBd]
def nckLocals : List MlS := [nckAct, nckLa, nckDl, nckM, nckLm, nckHi0, nckCl, nckKy, nckLk, nckM2, nckKk, nckR]

def ncnFu := ofString "ncn_fu"
def ncnKb := ofString "ncn_kb"
def ncnN := ofString "ncn_n"
def ncnUs := ofString "ncn_us"
def ncnDs := ofString "ncn_ds"
def ncnNpc := ofString "ncn_npc"
def ncnCty := ofString "ncn_cty"
def ncnPg := ofString "ncn_pg"
def ncnNs := ofString "ncn_ns"
def ncnMs := ofString "ncn_ms"
def ncnNp := ofString "ncn_np"
def ncnLv := ofString "ncn_lv"
def ncnPp := ofString "ncn_pp"
def ncnSrt := ofString "ncn_srt"
def ncnBd := ofString "ncn_bd"
def ncnLm := ofString "ncn_lm"
def ncnHi0 := ofString "ncn_hi0"
def ncnDl := ofString "ncn_dl"
def ncnCl := ofString "ncn_cl"
def ncnWp := ofString "ncn_wp"
def ncnMt := ofString "ncn_mt"
def ncnLw := ofString "ncn_lw"
def ncnHw := ofString "ncn_hw"
def ncnG0n := ofString "ncn_g0n"
def ncnG0t := ofString "ncn_g0t"
def ncnLmt := ofString "ncn_lmt"
def ncnGrp := ofString "ncn_grp"
def ncnGn := ofString "ncn_gn"
def ncnGt := ofString "ncn_gt"
def ncnAct := ofString "ncn_act"
def ncnLa := ofString "ncn_la"
def ncnA0 := ofString "ncn_a0"
def ncnKs := ofString "ncn_ks"
def ncnAct2 := ofString "ncn_act2"
def ncnKy := ofString "ncn_ky"
def ncnNfs := ofString "ncn_nfs"
def ncnNs1 := ofString "ncn_ns1"
def ncnNs2 := ofString "ncn_ns2"
def ncnCl2 := ofString "ncn_cl2"
def ncnKy2 := ofString "ncn_ky2"
def ncnLg := ofString "ncn_lg"
def ncnKy3 := ofString "ncn_ky3"
def ncnNfs2 := ofString "ncn_nfs2"
def ncnNs3 := ofString "ncn_ns3"
def ncnKk := ofString "ncn_kk"
def ncnR := ofString "ncn_r"
def fNcn := ofString "nestContNewF"
def ncnParams : List MlS := [ncnFu, ncnKb, ncnN, ncnUs, ncnDs, ncnNpc, ncnCty, ncnPg, ncnNs, ncnMs, ncnNp, ncnLv, ncnPp, ncnSrt, ncnBd]
def ncnLocals : List MlS := [ncnLm, ncnHi0, ncnDl, ncnCl, ncnWp, ncnMt, ncnLw, ncnHw, ncnG0n, ncnG0t, ncnLmt, ncnGrp, ncnGn, ncnGt, ncnAct, ncnLa, ncnA0, ncnKs, ncnAct2, ncnKy, ncnNfs, ncnNs1, ncnNs2, ncnCl2, ncnKy2, ncnLg, ncnKy3, ncnNfs2, ncnNs3, ncnKk, ncnR]

def nfrFu := ofString "nfr_fu"
def nfrWp := ofString "nfr_wp"
def nfrHi := ofString "nfr_hi"
def nfrUs := ofString "nfr_us"
def nfrDs := ofString "nfr_ds"
def nfrNpc := ofString "nfr_npc"
def nfrGn := ofString "nfr_gn"
def nfrGt := ofString "nfr_gt"
def nfrNs := ofString "nfr_ns"
def nfrMs := ofString "nfr_ms"
def nfrNp := ofString "nfr_np"
def nfrLv := ofString "nfr_lv"
def nfrPp := ofString "nfr_pp"
def nfrSrt := ofString "nfr_srt"
def nfrBd := ofString "nfr_bd"
def nfrOs := ofString "nfr_os"
def nfrU2 := ofString "nfr_u2"
def nfrDl := ofString "nfr_dl"
def nfrLg := ofString "nfr_lg"
def nfrU := ofString "nfr_u"
def nfrA0 := ofString "nfr_a0"
def nfrFr := ofString "nfr_fr"
def nfrLw := ofString "nfr_lw"
def nfrPg2 := ofString "nfr_pg2"
def nfrC0 := ofString "nfr_c0"
def nfrCr := ofString "nfr_cr"
def nfrCs := ofString "nfr_cs"
def nfrH0 := ofString "nfr_h0"
def nfrHs := ofString "nfr_hs"
def nfrDh := ofString "nfr_dh"
def nfrM0 := ofString "nfr_m0"
def nfrNmb := ofString "nfr_nmb"
def nfrO0 := ofString "nfr_o0"
def nfrHi2 := ofString "nfr_hi2"
def nfrR := ofString "nfr_r"
def nfrNs2 := ofString "nfr_ns2"
def nfrLh := ofString "nfr_lh"
def nfrN0 := ofString "nfr_n0"
def fNfr := ofString "nestFrameF"
def nfrParams : List MlS := [nfrFu, nfrWp, nfrHi, nfrUs, nfrDs, nfrNpc, nfrGn, nfrGt, nfrNs, nfrMs, nfrNp, nfrLv, nfrPp, nfrSrt, nfrBd]
def nfrLocals : List MlS := [nfrDl, nfrLg, nfrU, nfrA0, nfrFr, nfrLw, nfrPg2, nfrC0, nfrCr, nfrCs, nfrH0, nfrHs, nfrDh, nfrM0, nfrNmb, nfrO0, nfrHi2, nfrR, nfrNs2, nfrLh, nfrN0, nfrOs, nfrU2]

def ncgCs := ofString "ncg_cs"
def ncgJ := ofString "ncg_j"
def ncgNs := ofString "ncg_ns"
def ncgOuts := ofString "ncg_outs"
def ncgHi := ofString "ncg_hi"
def ncgUs := ofString "ncg_us"
def ncgDs := ofString "ncg_ds"
def ncgDh := ofString "ncg_dh"
def ncgDn := ofString "ncg_dn"
def ncgNmb := ofString "ncg_nmb"
def ncgPg := ofString "ncg_pg"
def ncgFu := ofString "ncg_fu"
def ncgRt := ofString "ncg_rt"
def ncgMs := ofString "ncg_ms"
def ncgNp := ofString "ncg_np"
def ncgLv := ofString "ncg_lv"
def ncgPp := ofString "ncg_pp"
def ncgSrt := ofString "ncg_srt"
def ncgBd := ofString "ncg_bd"
def ncgL := ofString "ncg_l"
def ncgQ := ofString "ncg_q"
def ncgNF := ofString "ncg_nF"
def ncgLp := ofString "ncg_lp"
def ncgLn := ofString "ncg_ln"
def ncgNd := ofString "ncg_nd"
def ncgTp := ofString "ncg_tp"
def ncgCty := ofString "ncg_cty"
def ncgCr := ofString "ncg_cr"
def ncgTy := ofString "ncg_ty"
def ncgU := ofString "ncg_u"
def ncgFu2 := ofString "ncg_fu2"
def ncgK0 := ofString "ncg_k0"
def ncgN0 := ofString "ncg_n0"
def ncgR3 := ofString "ncg_r3"
def ncgKs := ofString "ncg_ks"
def ncgNds := ofString "ncg_nds"
def ncgCur := ofString "ncg_cur"
def ncgNs2 := ofString "ncg_ns2"
def ncgCl := ofString "ncg_cl"
def ncgU4 := ofString "ncg_u4"
def ncgRh := ofString "ncg_rh"
def ncgG := ofString "ncg_g"
def ncgOcc := ofString "ncg_occ"
def ncgNm := ofString "ncg_nm"
def ncgLpg := ofString "ncg_lpg"
def ncgNnf := ofString "ncg_nnf"
def ncgNfs := ofString "ncg_nfs"
def ncgNfs2 := ofString "ncg_nfs2"
def ncgKy := ofString "ncg_ky"
def ncgAct := ofString "ncg_act"
def ncgNs3 := ofString "ncg_ns3"
def ncgOp := ofString "ncg_op"
def ncgLo := ofString "ncg_lo"
def ncgOuts2 := ofString "ncg_outs2"
def ncgR := ofString "ncg_r"
def fNcg := ofString "nestCtorsF"
def ncgParams : List MlS := [ncgCs, ncgJ, ncgNs, ncgOuts, ncgHi, ncgUs, ncgDs, ncgDh, ncgDn, ncgNmb, ncgPg, ncgFu, ncgRt, ncgMs, ncgNp, ncgLv, ncgPp, ncgSrt, ncgBd]
def ncgLocals : List MlS := [ncgL, ncgQ, ncgNF, ncgLp, ncgLn, ncgNd, ncgTp, ncgCty, ncgCr, ncgTy, ncgU, ncgFu2, ncgK0, ncgN0, ncgR3, ncgKs, ncgNds, ncgCur, ncgNs2, ncgCl, ncgU4, ncgRh, ncgG, ncgOcc, ncgNm, ncgLpg, ncgNnf, ncgNfs, ncgNfs2, ncgKy, ncgAct, ncgNs3, ncgOp, ncgLo, ncgOuts2, ncgR]

def nfgFu := ofString "nfg_fu"
def nfgBase := ofString "nfg_base"
def nfgNF := ofString "nfg_nF"
def nfgJ := ofString "nfg_j"
def nfgCur := ofString "nfg_cur"
def nfgKs := ofString "nfg_ks"
def nfgNds := ofString "nfg_nds"
def nfgPg := ofString "nfg_pg"
def nfgNs := ofString "nfg_ns"
def nfgMs := ofString "nfg_ms"
def nfgNp := ofString "nfg_np"
def nfgLv := ofString "nfg_lv"
def nfgPp := ofString "nfg_pp"
def nfgSrt := ofString "nfg_srt"
def nfgBd := ofString "nfg_bd"
def nfgDj := ofString "nfg_dj"
def nfgA := ofString "nfg_a"
def nfgB := ofString "nfg_b"
def nfgQ := ofString "nfg_q"
def nfgK := ofString "nfg_k"
def nfgNd := ofString "nfg_nd"
def nfgNs2 := ofString "nfg_ns2"
def nfgF := ofString "nfg_f"
def nfgB2 := ofString "nfg_b2"
def nfgLk := ofString "nfg_lk"
def nfgKs2 := ofString "nfg_ks2"
def nfgLn := ofString "nfg_ln"
def nfgNds2 := ofString "nfg_nds2"
def nfgR := ofString "nfg_r"
def fNfg := ofString "nestFieldsF"
def nfgParams : List MlS := [nfgFu, nfgBase, nfgNF, nfgJ, nfgCur, nfgKs, nfgNds, nfgPg, nfgNs, nfgMs, nfgNp, nfgLv, nfgPp, nfgSrt, nfgBd]
def nfgLocals : List MlS := [nfgDj, nfgA, nfgB, nfgQ, nfgK, nfgNd, nfgNs2, nfgF, nfgB2, nfgLk, nfgKs2, nfgLn, nfgNds2, nfgR]

def ksoGn := ofString "kso_gn"
def ksoI := ofString "kso_i"
def ksoAcc := ofString "kso_acc"
def ksoUs := ofString "kso_us"
def ksoDs := ofString "kso_ds"
def ksoL := ofString "kso_l"
def ksoC := ofString "kso_c"
def ksoKr := ofString "kso_kr"
def ksoLa := ofString "kso_la"
def ksoAcc2 := ofString "kso_acc2"
def ksoR := ofString "kso_r"
def fKso := ofString "nestKeysOf"
def ksoParams : List MlS := [ksoGn, ksoI, ksoAcc, ksoUs, ksoDs]
def ksoLocals : List MlS := [ksoL, ksoC, ksoKr, ksoLa, ksoAcc2, ksoR]

def froGn := ofString "fro_gn"
def froGt := ofString "fro_gt"
def froI := ofString "fro_i"
def froAcc := ofString "fro_acc"
def froUs := ofString "fro_us"
def froDs := ofString "fro_ds"
def froHi := ofString "fro_hi"
def froL := ofString "fro_l"
def froC := ofString "fro_c"
def froTy := ofString "fro_ty"
def froPb := ofString "fro_pb"
def froBs := ofString "fro_bs"
def froNb := ofString "fro_nb"
def froHr := ofString "fro_hr"
def froLa := ofString "fro_la"
def froAcc2 := ofString "fro_acc2"
def froR := ofString "fro_r"
def fFro := ofString "nestFramesOf"
def froParams : List MlS := [froGn, froGt, froI, froAcc, froUs, froDs, froHi]
def froLocals : List MlS := [froL, froC, froTy, froPb, froBs, froNb, froHr, froLa, froAcc2, froR]

def hlfGt := ofString "hlf_gt"
def hlfI := ofString "hlf_i"
def hlfAcc := ofString "hlf_acc"
def hlfHi := ofString "hlf_hi"
def hlfL := ofString "hlf_l"
def hlfTy := ofString "hlf_ty"
def hlfV := ofString "hlf_v"
def hlfLa := ofString "hlf_la"
def hlfAcc2 := ofString "hlf_acc2"
def hlfR := ofString "hlf_r"
def fHlf := ofString "nestHolesOf"
def hlfParams : List MlS := [hlfGt, hlfI, hlfAcc, hlfHi]
def hlfLocals : List MlS := [hlfL, hlfTy, hlfV, hlfLa, hlfAcc2, hlfR]

def namGn := ofString "nam_gn"
def namI := ofString "nam_i"
def namAcc := ofString "nam_acc"
def namL := ofString "nam_l"
def namC := ofString "nam_c"
def namOc := ofString "nam_oc"
def namOt := ofString "nam_ot"
def namLa := ofString "nam_la"
def namAcc2 := ofString "nam_acc2"
def namR := ofString "nam_r"
def fNam := ofString "namesAsMembers"
def namParams : List MlS := [namGn, namI, namAcc]
def namLocals : List MlS := [namL, namC, namOc, namOt, namLa, namAcc2, namR]

def rcvCs := ofString "rcv_cs"
def rcvI := ofString "rcv_i"
def rcvL := ofString "rcv_l"
def rcvRc := ofString "rcv_rc"
def rcvCv := ofString "rcv_cv"
def rcvNf := ofString "rcv_nf"
def rcvRest := ofString "rcv_rest"
def rcvR := ofString "rcv_r"
def fRcv := ofString "recsToCtors"
def rcvParams : List MlS := [rcvCs, rcvI]
def rcvLocals : List MlS := [rcvL, rcvRc, rcvCv, rcvNf, rcvRest, rcvR]
/-- Element `i` of the block at `b`. -/
def elemE (b i : MlS) : ExpHOL 64 := .load .one (.op .add [.op .add [vv b, .const 8], .shift .lsl (vv i) (.const 3)])

/-! ## Helpers -/

/-- The group's keys `⟨c, us, ds⟩` from name `i` on, appended to `acc`. -/
def ksoBody (C : Ctx) : ProgHOL 64 := prologue ksoLocals
  (.seq (.assign .local ksoL (.load .one (vv ksoGn)))
  (.ite (.cmp .lower (vv ksoI) (vv ksoL))
    (.seq (.assign .local ksoC (elemE ksoGn ksoI))
    (alloc3 C ksoKr (vv ksoC) (vv ksoUs) (vv ksoDs)
    (.seq (.call (some (some (.local, ksoAcc2), none)) ExPre.fAppend [vv ksoAcc, vv ksoKr])
    (.seq (.call (some (some (.local, ksoR), none)) fKso
        [vv ksoGn, .op .add [vv ksoI, .const 1], vv ksoAcc2, vv ksoUs, vv ksoDs])
      (.return (vv ksoR))))))
    (.return (vv ksoAcc))))

/-- The frame's holes `{⟨c, us, ds⟩, hi, |piBinders ty|}` from entry `i` on, appended to `acc`. -/
def froBody (C : Ctx) : ProgHOL 64 := prologue froLocals
  (.seq (.assign .local froL (.load .one (vv froGn)))
  (.ite (.cmp .lower (vv froI) (vv froL))
    (.seq (.assign .local froC (elemE froGn froI))
    (.seq (.assign .local froTy (elemE froGt froI))
    (.seq (.call (some (some (.local, froPb), none)) fPbb [.const (BitVec.ofNat 64 coreWalkFuel), vv froTy])
    (.seq (.assign .local froBs (.load .one (vv froPb)))
    (.seq (.assign .local froNb (.load .one (vv froBs)))
    (ExBP.alloc5 C froHr (vv froC) (vv froUs) (vv froDs) (vv froHi) (vv froNb)
    (.seq (.call (some (some (.local, froAcc2), none)) ExPre.fAppend [vv froAcc, vv froHr])
    (.seq (.call (some (some (.local, froR), none)) fFro
        [vv froGn, vv froGt, .op .add [vv froI, .const 1], vv froAcc2, vv froUs, vv froDs, vv froHi])
      (.return (vv froR))))))))))
    (.return (vv froAcc))))

/-- The frame's hole variables `fvar (hi + i) ty_i` from entry `i` on, appended to `acc`. -/
def hlfBody : ProgHOL 64 := prologue hlfLocals
  (.seq (.assign .local hlfL (.load .one (vv hlfGt)))
  (.ite (.cmp .lower (vv hlfI) (vv hlfL))
    (.seq (.assign .local hlfTy (elemE hlfGt hlfI))
    (.seq (.call (some (some (.local, hlfV), none)) fInternFVar [vv hlfTy, .op .add [vv hlfHi, vv hlfI]])
    (.seq (.call (some (some (.local, hlfAcc2), none)) ExPre.fAppend [vv hlfAcc, vv hlfV])
    (.seq (.call (some (some (.local, hlfR), none)) fHlf [vv hlfGt, .op .add [vv hlfI, .const 1], vv hlfAcc2, vv hlfHi])
      (.return (vv hlfR))))))
    (.return (vv hlfAcc))))

/-- The group's names as a members-shaped block (each entry a pointer to a pointer to the name). -/
def namBody (C : Ctx) : ProgHOL 64 := prologue namLocals
  (.seq (.assign .local namL (.load .one (vv namGn)))
  (.ite (.cmp .lower (vv namI) (vv namL))
    (.seq (.assign .local namC (elemE namGn namI))
    (alloc1 C namOc (vv namC) (alloc1 C namOt (vv namOc)
    (.seq (.call (some (some (.local, namAcc2), none)) ExPre.fAppend [vv namAcc, vv namOt])
    (.seq (.call (some (some (.local, namR), none)) fNam [vv namGn, .op .add [vv namI, .const 1], vv namAcc2])
      (.return (vv namR)))))))
    (.return (vv namAcc))))

/-- Constructor records `[cv, nF]` (pointed to) from entry `i`, as a constructor pair block (fresh). -/
def rcvBody (C : Ctx) : ProgHOL 64 := prologue rcvLocals
  (.seq (.assign .local rcvL (.load .one (vv rcvCs)))
  (.ite (.cmp .lower (vv rcvI) (vv rcvL))
    (.seq (.call (some (some (.local, rcvRest), none)) fRcv [vv rcvCs, .op .add [vv rcvI, .const 1]])
    (.seq (.assign .local rcvRc (elemE rcvCs rcvI))
    (.seq (.assign .local rcvCv (.load .one (vv rcvRc)))
    (.seq (.assign .local rcvNf (.load .one (.op .add [vv rcvRc, .const 8])))
    (.seq (.call (some (some (.local, rcvR), none)) fPrependPair [vv rcvCv, vv rcvNf, vv rcvRest])
      (.return (vv rcvR)))))))
    (alloc1 C rcvR (.const 0) (.return (vv rcvR)))))

/-! ## The mutual group -/

/-- The context arguments every member of the group passes on. -/
def cxArgs (ms np lv pp srt bd : MlS) : List (ExpHOL 64) := [vv ms, vv np, vv lv, vv pp, vv srt, vv bd]

def nqfRet (C : Ctx) (k x n : ExpHOL 64) : ProgHOL 64 := alloc3 C nqfR k x n (.return (vv nqfR))

def nqfHole (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .notLower (vv nqfI) (.const (BitVec.ofNat 64 (2 ^ 63)))) hang
  (.seq (.call (some (some (.local, nqfHn), none)) fHoleAt [vv nqfI, vv nqfNp, vv nqfMs, vv nqfPg])
  (.ite (.cmp .equal (vv nqfHn) (.const 0)) hang
  (.seq (.call (some (some (.local, nqfO), none)) fAnyNoc [vv nqfG, .const 0, vv nqfMs, vv nqfNp, vv nqfHi])
  (.ite (.cmp .equal (vv nqfO) (.const 0))
    (.seq (.assign .local nqfLg (.load .one (vv nqfG)))
    (.ite (.cmp .equal (.op .add [vv nqfLg, .const 1]) (vv nqfHn))
      (.ite (.cmp .lower (vv nqfI) (vv nqfHi0))
        (.seq (.assign .local nqfT (.op .sub [vv nqfI, vv nqfNp]))
        (.ite (.cmp .equal (vv nqfKb) (.const 0))
          (.seq (.assign .local nqfK (.op .add [.shift .lsl (vv nqfT) (.const 2), .const 1]))
            (nqfRet C (vv nqfK) (vv nqfW) (vv nqfNs)))
          (.seq (.assign .local nqfK (.op .add [.shift .lsl (vv nqfT) (.const 2), .const 2]))
            (nqfRet C (vv nqfK) (vv nqfW) (vv nqfNs)))))
        (nqfRet C (.const 3) (vv nqfW) (vv nqfNs)))
      hang))
    hang))))

def nqfConst (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nqfN (.load .one (vv lRp)))
  (.seq (.assign .local nqfUs (.load .one (.op .add [vv lRp, .const 8])))
  (.seq (.call (some (some (.local, nqfM), none)) fMemFindIdx [vv nqfMs, vv nqfN, .const 0, vv nqfLm])
  (.ite (.cmp .equal (vv nqfM) (.const 0))
    (.seq (.call (some (some (.local, nqfQ), none)) fNcf
        ([.op .sub [vv nqfFu, .const 1], vv nqfKb, vv nqfN, vv nqfUs, vv nqfG, vv nqfPg, vv nqfNs] ++
          cxArgs nqfMs nqfNp nqfLv nqfPp nqfSrt nqfBd))
    (.seq (.assign .local nqfK (.load .one (vv nqfQ)))
    (.seq (.assign .local nqfNs2 (.load .one (.op .add [vv nqfQ, .const 8])))
      (nqfRet C (vv nqfK) (vv nqfW) (vv nqfNs2)))))
    hang)))

def nqfApp (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, nqfG), none)) ExG.fGaa [.const (BitVec.ofNat 64 coreWalkFuel), vv nqfW])
  (.seq (.call (some (some (.local, nqfHd), none)) fGetAppFn [.const (BitVec.ofNat 64 coreWalkFuel), vv nqfW])
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv nqfHd)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 1))
    (.ite (.cmp .equal (vv lRn) (.const 1)) (.seq (.assign .local nqfI (.const 0)) (nqfHole C))
      (.ite (.cmp .equal (vv lRn) (.const 2))
        (.seq (.assign .local nqfI (.load .one (.op .add [vv lRp, .const 8]))) (nqfHole C)) hang))
    (.ite (.cmp .equal (vv lDg) (.const 3)) (nqfConst C) hang))))))

def nqfForall (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv nqfW)) (.seq eViewP
  (.seq (.assign .local nqfA (.load .one (vv lRp)))
  (.seq (.assign .local nqfB (.load .one (.op .add [vv lRp, .const 8])))
  (.seq (.call (some (some (.local, nqfO), none)) fNocTop [vv nqfA, vv nqfMs, vv nqfNp, vv nqfHi])
  (.ite (.cmp .equal (vv nqfO) (.const 0))
    (.seq (.call (some (some (.local, nqfF), none)) fInternFVar [vv nqfA, vv nqfD])
    (.seq (.call (some (some (.local, nqfB2), none)) ExI.fInst1F
        [.const (BitVec.ofNat 64 coreWalkFuel), vv nqfB, vv nqfF, .const 0])
    (.seq (.call (some (some (.local, nqfQ), none)) fNqf
        ([.op .sub [vv nqfFu, .const 1], .op .add [vv nqfD, .const 1], .op .add [vv nqfKb, .const 1], vv nqfB2,
          vv nqfPg, vv nqfNs] ++ cxArgs nqfMs nqfNp nqfLv nqfPp nqfSrt nqfBd))
    (.seq (.assign .local nqfK (.load .one (vv nqfQ)))
    (.seq (.assign .local nqfNb (.load .one (.op .add [vv nqfQ, .const 8])))
    (.seq (.assign .local nqfNs2 (.load .one (.op .add [vv nqfQ, .const 16])))
    (.seq (.call (some (some (.local, nqfNb2), none)) ExA.fAbs1F
        [.const (BitVec.ofNat 64 coreWalkFuel), vv nqfD, .const 0, vv nqfNb])
    (.seq (.call (some (some (.local, nqfR2), none)) fInternForallE [vv nqfA, vv nqfNb2])
      (nqfRet C (vv nqfK) (vv nqfR2) (vv nqfNs2))))))))))
    hang))))))

/-- **`nestPos`** under the frames `pg`, threading the state `ns` (`[keys, active, ctorNfs]`). -/
def nqfBody (C : Ctx) : ProgHOL 64 := prologue (gaaLocals ++ nqfLocals)
  (.ite (.cmp .equal (vv nqfFu) (.const 0)) hang
  (.seq (.assign .local nqfLm (.load .one (vv nqfMs)))
  (.seq (.assign .local nqfHi0 (.op .add [vv nqfNp, vv nqfLm]))
  (.seq (.assign .local nqfLp (.load .one (vv nqfPg)))
  (.seq (.assign .local nqfHi (.op .add [vv nqfHi0, vv nqfLp]))
  (.seq (.call (some (some (.local, nqfW), none)) fW [.const (BitVec.ofNat 64 checkFuel), vv nqfD, vv nqfE])
  (.seq (.call (some (some (.local, nqfO), none)) fNocTop [vv nqfW, vv nqfMs, vv nqfNp, vv nqfHi])
  (.ite (.cmp .equal (vv nqfO) (.const 0))
    (.seq (.call (some (some (.local, nqfO), none)) fNocTop [vv nqfE, vv nqfMs, vv nqfNp, vv nqfHi])
      (.ite (.cmp .equal (vv nqfO) (.const 0)) (nqfRet C (.const 0) (vv nqfE) (vv nqfNs))
        (nqfRet C (.const 0) (vv nqfW) (vv nqfNs))))
    (.ite (tagIsE nqfW 6) (nqfForall C) (nqfApp C))))))))))

/-- **`nestCont`** under the frames: the container's checks, then the instantiation. -/
def ncfBody (C : Ctx) : ProgHOL 64 := prologue ncfLocals
  (.seq (.call (some (some (.local, ncfC), none)) fNestContainer [vv ncfN])
  (.ite (.cmp .equal (vv ncfC) (.const 0)) hang
  (.seq (.assign .local ncfNpc (.load .one (vv ncfC)))
  (.ite (.cmp .notLower (vv ncfNpc) (.const (BitVec.ofNat 64 (2 ^ 56)))) hang
  (.seq (.assign .local ncfLm (.load .one (vv ncfMs)))
  (.seq (.assign .local ncfLp (.load .one (vv ncfPg)))
  (.seq (.assign .local ncfHp (.op .add [.op .add [vv ncfNp, vv ncfLm], vv ncfLp]))
  (.seq (.assign .local ncfLa (.load .one (vv ncfArgs)))
  (.ite (.cmp .lower (vv ncfLa) (vv ncfNpc)) hang
  (.seq (.call (some (some (.local, ncfO), none)) fAnyNoc [vv ncfArgs, vv ncfNpc, vv ncfMs, vv ncfNp, vv ncfHp])
  (.ite (.cmp .equal (vv ncfO) (.const 0))
    (.seq (.assign .local ncfQ (.load .one (.const (ecell C (C.PO + PIN_QUOT)))))
    (.ite (.cmp .equal (vv ncfN) (vv ncfQ)) hang
    (.seq (.call (some (some (.local, ncfDs), none)) fTkb [vv ncfArgs, .const 0, vv ncfNpc])
    (.seq (.call (some (some (.local, ncfPc), none)) fClosedAll [vv ncfDs, .const 0, vv ncfNpc, vv ncfHp])
    (.ite (.cmp .equal (vv ncfPc) (.const 0)) hang
    (.seq (.call (some (some (.local, ncfNi), none)) fNestInstType
        [vv ncfN, vv ncfUs, vv ncfDs, vv ncfNpc, vv ncfMs, vv ncfNp, vv ncfHp, vv ncfSrt])
    (.seq (.assign .local ncfNI (.load .one (vv ncfNi)))
    (.seq (.assign .local ncfCty (.load .one (.op .add [vv ncfNi, .const 8])))
    (.ite (.cmp .notLower (vv ncfNI) (.const (BitVec.ofNat 64 (2 ^ 56)))) hang
    (.ite (.cmp .equal (vv ncfLa) (.op .add [vv ncfNpc, vv ncfNI]))
      (.seq (.call (some (some (.local, ncfR), none)) fNck
          ([vv ncfFu, vv ncfKb, vv ncfN, vv ncfUs, vv ncfDs, vv ncfNpc, vv ncfCty, vv ncfPg, vv ncfNs] ++
            cxArgs ncfMs ncfNp ncfLv ncfPp ncfSrt ncfBd))
        (.return (vv ncfR)))
      hang))))))))))
    hang)))))))))))

def nckRet (C : Ctx) (n : ExpHOL 64) : ProgHOL 64 :=
  .ite (.cmp .equal (vv nckKb) (.const 0)) (alloc2 C nckR (.const 7) n (.return (vv nckR)))
    (alloc2 C nckR (.const 11) n (.return (vv nckR)))

def nckNew : ProgHOL 64 :=
  .seq (.call (some (some (.local, nckR), none)) fNcn
      ([vv nckFu, vv nckKb, vv nckN, vv nckUs, vv nckDs, vv nckNpc, vv nckCty, vv nckPg, vv nckNs] ++
        cxArgs nckMs nckNp nckLv nckPp nckSrt nckBd))
    (.return (vv nckR))

/-- **`nestContKey`** under the frames: in progress, cached, or a new frame. -/
def nckBody (C : Ctx) : ProgHOL 64 := prologue nckLocals
  (.seq (.assign .local nckAct (.load .one (.op .add [vv nckNs, .const 8])))
  (.seq (.assign .local nckLa (.load .one (vv nckAct)))
  (.seq (.call (some (some (.local, nckM), none)) fKeyMem [vv nckAct, .const 0, vv nckLa, vv nckN, vv nckUs, vv nckDs])
  (.ite (.cmp .equal (vv nckM) (.const 0))
    (.seq (.assign .local nckDl (.load .one (vv nckDs)))
    (.seq (.assign .local nckLm (.load .one (vv nckMs)))
    (.seq (.assign .local nckHi0 (.op .add [vv nckNp, vv nckLm]))
    (.seq (.call (some (some (.local, nckCl), none)) fFvClosedAll [vv nckDs, .const 0, vv nckDl, vv nckHi0])
    (.ite (.cmp .equal (vv nckCl) (.const 0)) nckNew
      (.seq (.assign .local nckKy (.load .one (vv nckNs)))
      (.seq (.assign .local nckLk (.load .one (vv nckKy)))
      (.seq (.call (some (some (.local, nckM2), none)) fKeyMem
          [vv nckKy, .const 0, vv nckLk, vv nckN, vv nckUs, vv nckDs])
      (.ite (.cmp .equal (vv nckM2) (.const 0)) nckNew (nckRet C (vv nckNs)))))))))))
    hang))))

/-- `nestContNew`'s end: the state `[keys, active, ctorNfs]` and the kind. -/
def ncnEnd (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local ncnNfs2 (.load .one (.op .add [vv ncnNs2, .const 16])))
  (alloc3 C ncnNs3 (vv ncnKy3) (vv ncnAct) (vv ncnNfs2)
  (.ite (.cmp .equal (vv ncnKb) (.const 0)) (alloc2 C ncnR (.const 7) (vv ncnNs3) (.return (vv ncnR)))
    (alloc2 C ncnR (.const 11) (vv ncnNs3) (.return (vv ncnR)))))

/-- `nestContNew` from the walk stack `wp` on: the group grown, its frame walked, its keys accepted when closed. -/
def ncnMid (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, ncnMt), none)) fNestFrameMates [vv ncnN])
  (.seq (.assign .local ncnLw (.load .one (vv ncnWp)))
  (.seq (.assign .local ncnHw (.op .add [vv ncnHi0, vv ncnLw]))
  (alloc2 C ncnG0n (.const 1) (vv ncnN) (alloc2 C ncnG0t (.const 1) (vv ncnCty)
  (.seq (.assign .local ncnLmt (.load .one (vv ncnMt)))
  (.seq (.call (some (some (.local, ncnGrp), none)) fNestGrowGroup
      [vv ncnMt, .const 0, vv ncnLmt, vv ncnMs, vv ncnNp, vv ncnHw, vv ncnSrt, vv ncnUs, vv ncnDs, vv ncnDl,
        vv ncnG0n, vv ncnG0t])
  (.seq (.assign .local ncnGn (.load .one (vv ncnGrp)))
  (.seq (.assign .local ncnGt (.load .one (.op .add [vv ncnGrp, .const 8])))
  (.seq (.assign .local ncnAct (.load .one (.op .add [vv ncnNs, .const 8])))
  (.seq (.assign .local ncnLa (.load .one (vv ncnAct)))
  (.ite (.cmp .notLower (vv ncnLa) (.const (BitVec.ofNat 64 (2 ^ 56)))) hang
  (alloc1 C ncnA0 (.const 0)
  (.seq (.call (some (some (.local, ncnKs), none)) fKso [vv ncnGn, .const 0, vv ncnA0, vv ncnUs, vv ncnDs])
  (.seq (.call (some (some (.local, ncnAct2), none)) fCat [vv ncnKs, vv ncnAct, .const 0])
  (.seq (.assign .local ncnKy (.load .one (vv ncnNs)))
  (.seq (.assign .local ncnNfs (.load .one (.op .add [vv ncnNs, .const 16])))
  (alloc3 C ncnNs1 (vv ncnKy) (vv ncnAct2) (vv ncnNfs)
  (.seq (.call (some (some (.local, ncnNs2), none)) fNfr
      ([vv ncnFu, vv ncnWp, vv ncnHw, vv ncnUs, vv ncnDs, vv ncnNpc, vv ncnGn, vv ncnGt, vv ncnNs1] ++
        cxArgs ncnMs ncnNp ncnLv ncnPp ncnSrt ncnBd))
  (.seq (.call (some (some (.local, ncnCl2), none)) fFvClosedAll [vv ncnDs, .const 0, vv ncnDl, vv ncnHi0])
  (.seq (.assign .local ncnKy2 (.load .one (vv ncnNs2)))
  (.ite (.cmp .equal (vv ncnCl2) (.const 0)) (.seq (.assign .local ncnKy3 (vv ncnKy2)) (ncnEnd C))
    (.seq (.assign .local ncnLg (.load .one (vv ncnGn)))
    (.seq (.call (some (some (.local, ncnKy3), none)) fNestAcceptGroup
        [vv ncnGn, .const 0, vv ncnLg, vv ncnUs, vv ncnDs, vv ncnKy2]) (ncnEnd C))))))))))))))))))))))))

/-- **`nestContNew`** under the frames: the walk stack (`[]` when the parameters mention no frame hole), then the
group. -/
def ncnBody (C : Ctx) : ProgHOL 64 := prologue ncnLocals
  (.seq (.assign .local ncnLm (.load .one (vv ncnMs)))
  (.seq (.assign .local ncnHi0 (.op .add [vv ncnNp, vv ncnLm]))
  (.seq (.assign .local ncnDl (.load .one (vv ncnDs)))
  (.seq (.call (some (some (.local, ncnCl), none)) fFvClosedAll [vv ncnDs, .const 0, vv ncnDl, vv ncnHi0])
  (.ite (.cmp .equal (vv ncnCl) (.const 0)) (.seq (.assign .local ncnWp (vv ncnPg)) (ncnMid C))
    (alloc1 C ncnWp (.const 0) (ncnMid C)))))))

/-- **`nestFrame`** under the frames `wp`: the group's former checks, its holes and constructors, all walked. -/
def nfrBody (C : Ctx) : ProgHOL 64 := prologue nfrLocals
  (.seq (.assign .local nfrDl (.load .one (vv nfrDs)))
  (.seq (.assign .local nfrLg (.load .one (vv nfrGn)))
  (.seq (.call (some (some (.local, nfrU), none)) fFamilyKeyChecks
      [vv nfrHi, vv nfrUs, vv nfrDs, vv nfrDl, vv nfrGn, .const 0, vv nfrLg])
  (alloc1 C nfrA0 (.const 0)
  (.seq (.call (some (some (.local, nfrFr), none)) fFro
      [vv nfrGn, vv nfrGt, .const 0, vv nfrA0, vv nfrUs, vv nfrDs, vv nfrHi])
  (.seq (.assign .local nfrLw (.load .one (vv nfrFr)))
  (.ite (.cmp .notLower (vv nfrLw) (.const (BitVec.ofNat 64 (2 ^ 56)))) hang
  (.seq (.call (some (some (.local, nfrPg2), none)) fCat [vv nfrWp, vv nfrFr, .const 0])
  (.seq (.assign .local nfrLw (.load .one (vv nfrPg2)))
  (.ite (.cmp .notLower (vv nfrLw) (.const (BitVec.ofNat 64 (2 ^ 56)))) hang
  (alloc1 C nfrC0 (.const 0)
  (.seq (.call (some (some (.local, nfrCr), none)) fNestGroupCtors [vv nfrGn, .const 0, vv nfrLg, vv nfrNpc, vv nfrC0])
  (.seq (.call (some (some (.local, nfrCs), none)) fRcv [vv nfrCr, .const 0])
  (alloc1 C nfrH0 (.const 0)
  (.seq (.call (some (some (.local, nfrHs), none)) fHlf [vv nfrGt, .const 0, vv nfrH0, vv nfrHi])
  (.seq (.assign .local nfrLh (.load .one (vv nfrHs)))
  (.ite (.cmp .notLower (vv nfrLh) (.const (BitVec.ofNat 64 (2 ^ 56)))) hang
  (.seq (.call (some (some (.local, nfrDh), none)) fCat [vv nfrDs, vv nfrHs, .const 0])
  (alloc1 C nfrN0 (.const 0)
  (.seq (.call (some (some (.local, nfrNmb), none)) fNam [vv nfrGn, .const 0, vv nfrN0])
  (alloc1 C nfrO0 (.const 0)
  (.seq (.assign .local nfrHi2 (.op .add [vv nfrHi, vv nfrLg]))
  (.seq (.call (some (some (.local, nfrR), none)) fNcg
      ([vv nfrCs, .const 0, vv nfrNs, vv nfrO0, vv nfrHi2, vv nfrUs, vv nfrDs, vv nfrDh, vv nfrDl, vv nfrNmb,
        vv nfrPg2, vv nfrFu, .const 0] ++ cxArgs nfrMs nfrNp nfrLv nfrPp nfrSrt nfrBd))
  (.seq (.assign .local nfrOs (.load .one (vv nfrR)))
  (.seq (.assign .local nfrNs2 (.load .one (.op .add [vv nfrR, .const 8])))
  (.ite (.cmp .equal (vv nfrBd) (.const 0)) (.return (vv nfrNs2))
    (.seq (.call (some (some (.local, nfrU2), none)) fNfs [vv nfrCs, vv nfrOs, .const 0, vv nfrHi2, vv nfrSrt])
      (.return (vv nfrNs2)))))))))))))))))))))))))))))

/-- The tail of one constructor's walk: the result head and indices, the record, the outputs, the next. -/
def ncgTail (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, ncgRh), none)) fNrh [vv ncgCur])
  (.ite (.cmp .equal (vv ncgRh) (.const 0)) hang
  (.seq (.call (some (some (.local, ncgG), none)) ExG.fGaa [.const (BitVec.ofNat 64 coreWalkFuel), vv ncgCur])
  (.seq (.call (some (some (.local, ncgOcc), none)) fAnyNoc [vv ncgG, .const 0, vv ncgMs, vv ncgNp, vv ncgHi])
  (.ite (.cmp .equal (vv ncgOcc) (.const 0))
    (.seq (.assign .local ncgNm (.load .one (vv ncgQ)))
    (.seq (.assign .local ncgLpg (.load .one (vv ncgPg)))
    (.seq (.call (some (some (.local, ncgNnf), none)) fNnff
        [vv ncgNm, vv ncgUs, vv ncgDs, vv ncgCl, vv ncgMs, vv ncgNp, vv ncgPp, vv ncgPg, vv ncgLpg, vv ncgLv])
    (.seq (.assign .local ncgNfs (.load .one (.op .add [vv ncgNs2, .const 16])))
    (.seq (.call (some (some (.local, ncgNfs2), none)) ExPre.fAppend [vv ncgNfs, vv ncgNnf])
    (.seq (.assign .local ncgKy (.load .one (vv ncgNs2)))
    (.seq (.assign .local ncgAct (.load .one (.op .add [vv ncgNs2, .const 8])))
    (alloc3 C ncgNs3 (vv ncgKy) (vv ncgAct) (vv ncgNfs2)
    (alloc2 C ncgOp (vv ncgKs) (vv ncgCl)
    (.seq (.call (some (some (.local, ncgOuts2), none)) ExPre.fAppend [vv ncgOuts, vv ncgOp])
    (.seq (.call (some (some (.local, ncgR), none)) fNcg
        ([vv ncgCs, .op .add [vv ncgJ, .const 1], vv ncgNs3, vv ncgOuts2, vv ncgHi, vv ncgUs, vv ncgDs, vv ncgDh,
          vv ncgDn, vv ncgNmb, vv ncgPg, vv ncgFu, vv ncgRt] ++ cxArgs ncgMs ncgNp ncgLv ncgPp ncgSrt ncgBd))
      (.return (vv ncgR)))))))))))))
    hang))))

/-- After the fuel: the fields walked, the telescope closed, U4, then the tail. -/
def ncgAfter (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .notLower (vv ncgFu2) (.const (BitVec.ofNat 64 (2 ^ 58)))) hang
  (.seq (.assign .local ncgK0 (.const 0)) (.seq (.assign .local ncgN0 (.const 0))
  (.seq (.call (some (some (.local, ncgR3), none)) fNfg
      ([vv ncgFu2, vv ncgHi, vv ncgNF, .const 0, vv ncgCr, vv ncgK0, vv ncgN0, vv ncgPg, vv ncgNs] ++
        cxArgs ncgMs ncgNp ncgLv ncgPp ncgSrt ncgBd))
  (.seq (.assign .local ncgKs (.load .one (vv ncgR3)))
  (.seq (.assign .local ncgNds (.load .one (.op .add [vv ncgR3, .const 8])))
  (.seq (.assign .local ncgCur (.load .one (.op .add [vv ncgR3, .const 16])))
  (.seq (.assign .local ncgNs2 (.load .one (.op .add [vv ncgR3, .const 24])))
  (.seq (.call (some (some (.local, ncgCl), none)) fCtg [vv ncgHi, .const 0, vv ncgNds, .const 0, vv ncgCur])
  (.seq (.call (some (some (.local, ncgU4), none)) fU4 [vv ncgKs, .const 0, vv ncgNF, vv ncgCl])
  (.ite (.cmp .equal (vv ncgU4) (.const 0)) (ncgTail C) hang))))))))))

/-- One constructor's walk up to its fuel. -/
def ncgStep (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local ncgQ (.load .one (.op .add [.op .add [vv ncgCs, .const 8], .shift .lsl (vv ncgJ) (.const 4)])))
  (.seq (.assign .local ncgNF (.load .one (.op .add [.op .add [vv ncgCs, .const 16], .shift .lsl (vv ncgJ) (.const 4)])))
  (.ite (.cmp .notLower (vv ncgNF) (.const (BitVec.ofNat 64 (2 ^ 56)))) hang
  (.seq (.assign .local ncgLp (.load .one (.op .add [vv ncgQ, .const 8])))
  (.seq (.assign .local ncgLn (.load .one (vv ncgLp)))
  (.seq (.call (some (some (.local, ncgNd), none)) fNdg [vv ncgLp, .const 0, vv ncgLn])
  (.ite (.cmp .equal (vv ncgNd) (.const 0)) hang
  (.seq (.assign .local ncgTp (.load .one (.op .add [vv ncgQ, .const 16])))
  (.seq (.call (some (some (.local, ncgCty), none)) ILP.fInstLPF
      [.const (BitVec.ofNat 64 coreWalkFuel), vv ncgTp, vv ncgLp, vv ncgUs])
  (.seq (.call (some (some (.local, ncgCr), none)) fNcr [vv ncgNmb, vv ncgUs, vv ncgDn, vv ncgDh, vv ncgCty])
  (.seq (.call (some (some (.local, ncgTy), none)) fI [.const (BitVec.ofNat 64 checkFuel), vv ncgHi, vv ncgCr])
  (.seq (.call (some (some (.local, ncgU), none)) fEns [.const (BitVec.ofNat 64 checkFuel), vv ncgHi, vv ncgTy])
  (.ite (.cmp .equal (vv ncgRt) (.const 0)) (.seq (.assign .local ncgFu2 (vv ncgFu)) (ncgAfter C))
    (.seq (.call (some (some (.local, ncgFu2), none)) fWwf [vv ncgCr]) (ncgAfter C))))))))))))))

/-- **`nestCtors`**, root (`rt ≠ 0`: each constructor at its own walk fuel) or a container frame's. -/
def ncgBody (C : Ctx) : ProgHOL 64 := prologue ncgLocals
  (.seq (.assign .local ncgL (.load .one (vv ncgCs)))
  (.ite (.cmp .lower (vv ncgJ) (vv ncgL)) (ncgStep C)
    (alloc2 C ncgR (vv ncgOuts) (vv ncgNs) (.return (vv ncgR)))))

/-- **`nestFields`** under the frames, threading the state. -/
def nfgBody (C : Ctx) : ProgHOL 64 := prologue (gaaLocals ++ nfgLocals)
  (.ite (.cmp .equal (vv nfgNF) (.const 0))
    (.seq (.call (some (some (.local, nfgKs2), none)) ExRL.fRvb [vv nfgKs])
    (.seq (.call (some (some (.local, nfgNds2), none)) ExRL.fRvb [vv nfgNds])
      (alloc4 C nfgR (vv nfgKs2) (vv nfgNds2) (vv nfgCur) (vv nfgNs) (.return (vv nfgR)))))
  (.ite (tagIsE nfgCur 6)
    (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv nfgCur)) (.seq eViewP
    (.seq (.assign .local nfgA (.load .one (vv lRp)))
    (.seq (.assign .local nfgB (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.assign .local nfgDj (.op .add [vv nfgBase, vv nfgJ]))
    (.seq (.call (some (some (.local, nfgQ), none)) fNqf
        ([vv nfgFu, vv nfgDj, .const 0, vv nfgA, vv nfgPg, vv nfgNs] ++ cxArgs nfgMs nfgNp nfgLv nfgPp nfgSrt nfgBd))
    (.seq (.assign .local nfgK (.load .one (vv nfgQ)))
    (.seq (.assign .local nfgNd (.load .one (.op .add [vv nfgQ, .const 8])))
    (.seq (.assign .local nfgNs2 (.load .one (.op .add [vv nfgQ, .const 16])))
    (.seq (.call (some (some (.local, nfgF), none)) fInternFVar [vv nfgA, vv nfgDj])
    (.seq (.call (some (some (.local, nfgB2), none)) ExI.fInst1F
        [.const (BitVec.ofNat 64 coreWalkFuel), vv nfgB, vv nfgF, .const 0])
    (alloc2 C nfgKs2 (vv nfgK) (vv nfgKs)
    (alloc2 C nfgNds2 (vv nfgNd) (vv nfgNds)
    (.seq (.call (some (some (.local, nfgR), none)) fNfg
        ([vv nfgFu, vv nfgBase, .op .sub [vv nfgNF, .const 1], .op .add [vv nfgJ, .const 1], vv nfgB2, vv nfgKs2,
          vv nfgNds2, vv nfgPg, vv nfgNs2] ++ cxArgs nfgMs nfgNp nfgLv nfgPp nfgSrt nfgBd))
      (.return (vv nfgR)))))))))))))))))
    hang))

/-- The code the group runs. -/
structure NFRCodes (C : Ctx) : Prop where
  nqf : C.code.lookup fNqf = some (nqfParams.map (fun p => (p, ShapeHOL.one)), nqfBody C, .one)
  ncf : C.code.lookup fNcf = some (ncfParams.map (fun p => (p, ShapeHOL.one)), ncfBody C, .one)
  nck : C.code.lookup fNck = some (nckParams.map (fun p => (p, ShapeHOL.one)), nckBody C, .one)
  ncn : C.code.lookup fNcn = some (ncnParams.map (fun p => (p, ShapeHOL.one)), ncnBody C, .one)
  nfr : C.code.lookup fNfr = some (nfrParams.map (fun p => (p, ShapeHOL.one)), nfrBody C, .one)
  ncg : C.code.lookup fNcg = some (ncgParams.map (fun p => (p, ShapeHOL.one)), ncgBody C, .one)
  nfg : C.code.lookup fNfg = some (nfgParams.map (fun p => (p, ShapeHOL.one)), nfgBody C, .one)
  kso : C.code.lookup fKso = some (ksoParams.map (fun p => (p, ShapeHOL.one)), ksoBody C, .one)
  fro : C.code.lookup fFro = some (froParams.map (fun p => (p, ShapeHOL.one)), froBody C, .one)
  hlf : C.code.lookup fHlf = some (hlfParams.map (fun p => (p, ShapeHOL.one)), hlfBody, .one)
  nam : C.code.lookup fNam = some (namParams.map (fun p => (p, ShapeHOL.one)), namBody C, .one)
  rcv : C.code.lookup fRcv = some (rcvParams.map (fun p => (p, ShapeHOL.one)), rcvBody C, .one)
  ppr : C.code.lookup fPrependPair = some (pprParams.map (fun p => (p, ShapeHOL.one)), pprBody C, .one)
  -- the walk
  nt : NTCodes C
  nfs : NFSCodes C
  w : C.code.lookup fW = some (pmap kParams, whnfE C fWB, .one)
  fv : C.code.lookup fInternFVar = some ([(lEty, .one), (lIw, .one)], fvarBody, .one)
  i1 : C.code.lookup ExI.fInst1F = some ([pFu, pH, ExI.pV, ExI.pD].map (fun p => (p, ShapeHOL.one)),
    ExI.fastBody C, .one)
  i1c : ExI.Codes C (ExI.body C)
  a1 : C.code.lookup ExA.fAbs1F = some ([pFu, ExA.pAd, ExI.pD, pH].map (fun p => (p, ShapeHOL.one)),
    ExA.fastBodyA C, .one)
  a1c : ExA.CodesA C (ExA.bodyA C)
  cR : ExR.CodesR C (ExR.bodyR C)
  gf : C.code.lookup fGetAppFn = some ([(pFu, .one), (pH, .one)], getAppFnBody, .one)
  gaa : C.code.lookup ExG.fGaa = some ([(pFu, .one), (pH, .one)], ExG.gaaBody C, .one)
  fa : C.code.lookup fInternForallE = some ([(lEf, .one), (lEa, .one)], bin2Body forDataE 15, .one)
  hla : C.code.lookup fHoleAt = some (hlaParams.map (fun p => (p, ShapeHOL.one)), hlaBody, .one)
  mfi : C.code.lookup fMemFindIdx = some (mfiParams.map (fun p => (p, ShapeHOL.one)), mfiBody, .one)
  app : C.code.lookup ExPre.fAppend = some (ExPre.appParams.map (fun p => (p, ShapeHOL.one)), ExPre.appBody C, .one)
  rvb : C.code.lookup ExRL.fRvb = some (ExRL.rvbParams.map (fun p => (p, ShapeHOL.one)), ExRL.rvbBody C, .one)
  -- the container
  ntc : NTCCodes C
  tkb : C.code.lookup fTkb = some (tkbParams.map (fun p => (p, ShapeHOL.one)), tkbBody C, .one)
  ckl : C.code.lookup fClosedAll = some (cklParams.map (fun p => (p, ShapeHOL.one)), cklBody, .one)
  cB : ExB.CodesB C (ExB.bodyB C)
  bvb : C.code.lookup ExB.fBvarB = some ([(pFu, .one), (pH, .one)], ExB.bvbBody C, .one)
  cF : ExF.CodesF C (ExF.bodyF C)
  fvb : C.code.lookup ExF.fFvarB = some ([(pFu, .one), (pH, .one)], ExF.fvbBody C, .one)
  nit : NITCodes C
  km : KMCodes C
  fcl : C.code.lookup fFvClosedAll = some (fclParams.map (fun p => (p, ShapeHOL.one)), fclBody, .one)
  -- the frame
  nfm : NFMCodes C
  ngg : NGGCodes C
  cat : CatCodes C
  nag : NAGCodes C
  fks : FKSCodes C
  pbb : C.code.lookup fPbb = some ([(pFu, .one), (pH, .one)], pbbBody C, .one)
  pp : C.code.lookup fPrependP = some (ppParams.map (fun p => (p, ShapeHOL.one)), ppBody C, .one)
  ngc : NGCCodes C
  -- the constructors
  crest : CrestCodes C
  nnff : NNFFCodes C
  cc : CCCodes C
  ctg : CTGCodes C
  ndh : C.code.lookup fNdh = some (ndhParams.map (fun p => (p, ShapeHOL.one)), ndhBody, .one)
  ndg : C.code.lookup fNdg = some (ndgParams.map (fun p => (p, ShapeHOL.one)), ndgBody, .one)
  ilp : ILP.CodesILP C (ILP.ilpBody C)
  ilpf : C.code.lookup ILP.fInstLPF = some (ILP.ilpParams.map (fun p => (p, ShapeHOL.one)), ILP.ilpfBody C, .one)
  ens : C.code.lookup fEns = some (kParams.map (fun p => (p, ShapeHOL.one)), ensBody, .one)

end ConPanqueque.T.Ind
