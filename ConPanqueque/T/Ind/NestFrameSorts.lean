import ConPanqueque.T.Ind.SumCtor
import ConPanqueque.T.Ind.NestCtors

/-!
# `nestFrameSorts`: at a bounded context, a walked group's constructor fields have sorts within the block's

Per constructor and its walked telescope: it binds the fields (opened at `hi`), and `checkStructFieldSortsI`
accepts them.  Failures hang, and so does a field count from `2 ^ 56` on (the walk before has hung on it).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def nfsCs := ofString "nfs_cs"
def nfsOs := ofString "nfs_os"
def nfsJ := ofString "nfs_j"
def nfsHi := ofString "nfs_hi"
def nfsSr := ofString "nfs_sr"
def nfsL := ofString "nfs_l"
def nfsLo := ofString "nfs_lo"
def nfsNF := ofString "nfs_nf"
def nfsOp := ofString "nfs_op"
def nfsTy := ofString "nfs_ty"
def nfsX := ofString "nfs_x"
def nfsFv := ofString "nfs_fv"
def nfsE0 := ofString "nfs_e0"
def nfsU := ofString "nfs_u"
def nfsR := ofString "nfs_r"
def fNfs := ofString "nestFrameSorts"

def nfsParams : List MlS := [nfsCs, nfsOs, nfsJ, nfsHi, nfsSr]
def nfsLocals : List MlS := [nfsL, nfsLo, nfsNF, nfsOp, nfsTy, nfsX, nfsFv, nfsE0, nfsU, nfsR]

def nfsBody (C : Ctx) : ProgHOL 64 := prologue nfsLocals
  (.seq (.assign .local nfsL (.load .one (vv nfsCs)))
  (.seq (.assign .local nfsLo (.load .one (vv nfsOs)))
  (.ite (.cmp .lower (vv nfsJ) (vv nfsL))
    (.ite (.cmp .lower (vv nfsJ) (vv nfsLo))
      (.seq (.assign .local nfsNF (.load .one (.op .add [.op .add [vv nfsCs, .const 16], .shift .lsl (vv nfsJ) (.const 4)])))
      (.seq (.assign .local nfsOp (.load .one (.op .add [.op .add [vv nfsOs, .const 8], .shift .lsl (vv nfsJ) (.const 3)])))
      (.seq (.assign .local nfsTy (.load .one (.op .add [vv nfsOp, .const 8])))
      (guardP nfsNF 56
      (.seq (.call (some (some (.local, nfsX), none)) fOpenFvars [vv nfsNF, vv nfsTy, vv nfsHi])
      (.ite (.cmp .equal (vv nfsX) (.const 0)) hang
      (.seq (.assign .local nfsFv (.load .one (vv nfsX)))
      (alloc1 C nfsE0 (.const 0)
      (.seq (.call (some (some (.local, nfsU), none)) fFieldSorts
          [vv nfsFv, vv nfsE0, .const 0, vv nfsSr, vv nfsHi, .const 0, .const 0, vv nfsNF])
      (.seq (.call (some (some (.local, nfsR), none)) fNfs
          [vv nfsCs, vv nfsOs, .op .add [vv nfsJ, .const 1], vv nfsHi, vv nfsSr])
        (.return (.const 0))))))))))))
      (.return (.const 0)))
    (.return (.const 0)))))

structure NFSCodes (C : Ctx) : Prop where
  op : OpCodes C
  ofc : C.code.lookup fOpenFvars = some (ofParams.map (fun p => (p, ShapeHOL.one)), ofBody C, .one)
  fs : FSCodes C
  self : C.code.lookup fNfs = some (nfsParams.map (fun p => (p, ShapeHOL.one)), nfsBody C, .one)

theorem pRep_len58 {α : Type} {C : Ctx} {H : List (BitVec 64)} {o : Nat} {R : List (BitVec 64) → Nat → α → Prop}
    {xs : List α} (hcap : H.length < 2 ^ 58) (h : PRep C H o R xs) : xs.length < 2 ^ 58 := by
  obtain ⟨os, hl, hb, -⟩ := h
  rcases Nat.eq_zero_or_pos xs.length with h0 | h0
  · omega
  have := (List.getElem?_eq_some_iff.mp (hb.2 (os.length - 1) (by simp; omega))).1
  omega

section
variable {σ : Type}

theorem nfs_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nfsLocals → (ctxEnv C ++ nfsParams.zip vals).get x = none :=
  Knot.params_none C nfsLocals nfsParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`nestFrameSorts`** from constructor `j` on. -/
theorem nfs_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hs : C.side = false) (hk : KCodes C Comp.kBodies) (hac : Comp.AllCodes mode C) (hc : NFSCodes C)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostLB (ctxH C H) o w s' st))
    (ctx : NestCtx) (lsr : ConLeche.Level) (hSd : denoteL C.St.ls ctx.sort = some lsr)
    (hi : Nat) (hhi' : hi < 2 ^ 58)
    (cs : List (IConstantVal × Nat)) (ol : Nat) (hcs : CtorsRep C C.H ol cs) (hcsl : cs.length < 2 ^ 58)
    (os : List (List NestFieldKind × EIdx)) (oos : Nat)
    (hos : PRep C C.H oos (OutRep C) os) (hosl : os.length < 2 ^ 58) :
    ∀ f j (H : List (BitVec 64)) (s : AState), cs.length - j = f → j ≤ cs.length → C.H <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (nfsParams.zip [cellA C ol, cellA C oos, BitVec.ofNat 64 j,
        BitVec.ofNat 64 hi, Enc.idxW ctx.sort])) (nfsBody C) s
        (nestFrameSorts mode C.fe ctx.sort hi (cs.drop j) (os.drop j)) (Decl.PostU (ctxH C H)) := by
  obtain ⟨oss, hosl', hosb, hosr⟩ := hos
  intro f
  induction f with
  | zero =>
    intro j H s hf hj hp
    have hjl : j = cs.length := by omega
    subst hjl
    refine specR_prologue (Decl.postU_locals _) (nfs_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nfsL (vv nfsCs) ol _ (get_prefix hcs.1 hp) (by decide)
      (by simp +decide [sev, Env.get, nfsParams, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nfsLo (vv nfsOs) oos _ (get_prefix hosb.1 hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]; rfl) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length]
    unfold nestFrameSorts
    try simp only
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro j H s hf hj hp
    have hjl : j < cs.length := by omega
    refine specR_prologue (Decl.postU_locals _) (nfs_none _ _) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nfsL (vv nfsCs) ol _ (get_prefix hcs.1 hp) (by decide)
      (by simp +decide [sev, Env.get, nfsParams, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nfsLo (vv nfsOs) oos _ (get_prefix hosb.1 hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]; rfl) ?_
    have hlw := ConPanqueque.T.Decl.nd_lt_iff j cs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, nfsParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hjl]) (fun _ => ?_) (fun h => absurd h (by decide))
    have hlo := ConPanqueque.T.Decl.nd_lt_iff j (oss.map (cellA C)).length (by omega) (by simp; omega)
    by_cases hjo : j < os.length
    swap
    · rw [List.drop_eq_nil_of_le (show os.length ≤ j by omega), List.drop_eq_getElem_cons hjl]
      unfold nestFrameSorts
      try simp only
      refine specR_ifI _ 0 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, nfsParams, ctxEnv,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hosl']; omega) (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine specR_ifI _ 1 (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Env.get, nfsParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hosl']; omega) (fun _ => ?_) (fun h => absurd h (by decide))
    obtain ⟨oc, hoc, hcvr, hnfe⟩ := hcs.2 j hjl
    have hjos : j < oss.length := by omega
    have hop := hosb.2 j (by simpa using hjos)
    rw [List.getElem_map] at hop
    obtain ⟨⟨ok, hok1, hok2⟩, hty⟩ := hosr j hjo hjos
    rw [List.drop_eq_getElem_cons hjl, List.drop_eq_getElem_cons hjo]
    unfold nestFrameSorts
    try simp only
    refine UD.specR_heapLoadI' (C := ctxH C H) nfsNF _ (ol + 2 + 2 * j) _ (get_prefix hnfe.1 hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]; exact cellA_ctor_nf C ol j (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nfsOp _ (oos + 1 + j) _ (get_prefix hop hp) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]; show _ = cellA C (oos + 1 + j)
          rw [← cellA_shl C (oos + 1) j (by omega), ← cellA_add8]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) nfsTy _ (oss[j] + 1) _ (get_prefix hty hp) (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C oss[j]) ?_
    refine specR_guardI nfsNF cs[j].2 56 (by decide) (by simp +decide [Env.get_cons]) (by have := hnfe.2; omega)
      (fun hnfj => ?_)
    refine specR_callNIH (C := ctxH C H) nfsX fOpenFvars ofParams [vv nfsNF, vv nfsTy, vv nfsHi] (ofBody C)
      [BitVec.ofNat 64 cs[j].2, Enc.idxW os[j].2, BitVec.ofNat 64 hi] (by decide) rfl (by decide) hc.ofc
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]), trivial⟩
      (PostOF (ctxH C H)) (fun o w _ H' => (o = none → w = 0) ∧ ∀ fvs e', o = some (fvs, e') → ∃ ob oa,
        w = cellA C ob ∧ H'[ob]? = some (cellA C oa) ∧ H'[ob + 1]? = some (Enc.idxW e') ∧ BlkAt H' oa (fvs.map Enc.idxW))
      (fun o w s' st ⟨H', hp', hsr, h1, h2⟩ => ⟨H', hp', ⟨h1, h2⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ofParams _ rfl hlk)
        (of_spec ra C hok hc.op cs[j].2 os[j].2 hi (by omega) (by omega) H hp s))
      (fun o w s2 H2 hp2 ⟨hn, hsm⟩ => ?_)
    have hp2' : H <+: H2 := hp2
    rcases o with _ | ⟨fvs, e'⟩
    · have e0 := hn rfl
      subst e0
      exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => specR_hangI)
        (fun h => absurd h (by decide))
    obtain ⟨ob, oa, rfl, hob, hoe, hfb⟩ := hsm fvs e' rfl
    refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN => ?_)
    have hol : ob < H2.length := (List.getElem?_eq_some_iff.mp hob).1
    have hHN' : H2.length ≤ C.HN := hHN
    have hne : cellA C ob ≠ 0 := cellA_ne0 C hok ob (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [unwrapOr, pure_bind]
    refine UD.specR_heapLoadI' (C := ctxH C H2) nfsFv (vv nfsX) ob _ hob (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
    refine specR_alloc1I (ctxOK_H hok H2) nfsE0 (.const 0) 0 (by decide) (fun _ => rfl) (fun H3 ws3 hp3 hws3 => ?_)
    have g3 : ((H3 ++ ws3).set H3.length 0)[H3.length]? = some 0 := by simp [List.getElem?_set, hws3]
    have hp3' : H2 <+: _ := (hp3 : H2 <+: H3).trans (img1_prefix H3 ws3 0 hws3)
    have he0 : BlkAt ((H3 ++ ws3).set H3.length 0) H3.length (([] : List EIdx).map Enc.idxW) :=
      ⟨by simpa using g3, fun i hi => by simp at hi⟩
    have hpC3 : C.H <+: ((H3 ++ ws3).set H3.length 0) := (hp.trans hp2').trans hp3'
    refine specR_callNIH (C := ctxH C _) nfsU fFieldSorts fsParams
      [vv nfsFv, vv nfsE0, .const 0, vv nfsSr, vv nfsHi, .const 0, .const 0, vv nfsNF] (fsBody C)
      [cellA C oa, cellA C H3.length, BitVec.ofNat 64 0, Enc.idxW ctx.sort, BitVec.ofNat 64 hi, boolW false,
        boolW false, BitVec.ofNat 64 cs[j].2] (by decide) rfl (by decide) hc.fs.self
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons] <;> rfl, rfl, (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]), (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]), rfl,
        rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (Decl.PostU (ctxH C _)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fsParams _ rfl hlk)
        (fs_spec mode ra C hok hs hk hac hc.fs heqS false false ctx.sort lsr hSd hi fvs [] 0 (by simp) oa H3.length
          cs[j].2 _ s2 (by omega) hpC3 (blkAt_mono hfb hp3') he0))
      (fun r w s4 H4 hp4 _ => ?_)
    have hp4' : _ <+: H4 := hp4
    refine specR_congr (m' := nestFrameSorts mode C.fe ctx.sort hi (cs.drop (j + 1)) (os.drop (j + 1)) >>=
      fun r => pure r) (by simp only [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H4) nfsR fNfs nfsParams
      [vv nfsCs, vv nfsOs, .op .add [vv nfsJ, .const 1], vv nfsHi, vv nfsSr] (nfsBody C)
      [cellA C ol, cellA C oos, BitVec.ofNat 64 (j + 1),
        BitVec.ofNat 64 hi, Enc.idxW ctx.sort] (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv] <;> rfl, by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]; exact e_succ j, (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]),
        (by simp +decide [sev, Env.get_cons, Env.get, nfsParams, ctxEnv]), trivial⟩
      (Decl.PostU (ctxH C H4)) (fun _ _ _ _ => True) (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu nfsParams _ rfl hlk)
        (ih (j + 1) H4 s4 (by omega) (by omega) (hpC3.trans hp4')))
      (fun r w s5 H5 hp5 _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H5, (((hp2'.trans hp3').trans hp4').trans hp5),
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
