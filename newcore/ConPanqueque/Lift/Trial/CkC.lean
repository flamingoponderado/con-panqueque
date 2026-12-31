import ConPanqueque.Lift.Trial.CkB
import ConPanqueque.Lift.Trial.BkAr

/-!
# Trial: `ind_check_block`

**`Kx.checkBlk`**: the block check, from the block read to the constants and the tables in the environment.  What the model owes is one callback: from the
facts of the run (`CkS`, `CkD`) the tables of the block, and that the new environment is well formed.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
variable {env : Env} {B : BlE} {ns : List Nat} {cv tv : List Expr} {s0 : Level} {cls : List Nat} {Ms : List TargetMajor} {n : Nat} {Er : Nat → Expr}

theorem rcL_names : (blockRecs (ckP B ns cv s0) (ckP B ns cv s0).recs).map (·.name) = (List.range B.rcs.length).map fun r => (B.rcD r).nm := by
  rw [blockRecs_map, List.map_map]
  show (B.rcs.map B.rsh).map _ = _
  rw [List.map_map]
  refine List.ext_getElem (by simp) fun r h1 h2 => ?_
  have hr : r < B.rcs.length := by simpa using h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, BlE.rcD_eq hr]; rfl

/-- **All constants of the block have different names.** -/
theorem CkS.ndB (S : CkS env B ns cv tv s0 cls Ms n Er) : ((blockConstants (ckP B ns cv s0)).map (·.name)).Nodup := by
  show ((blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) ++ blockCtors (ckP B ns cv s0) ++ blockRecs (ckP B ns cv s0) (ckP B ns cv s0).recs).map (·.name)).Nodup
  rw [List.map_append]
  refine List.nodup_append.2 ⟨S.ndCt, by rw [rcL_names]; exact S.ndR, fun a ha b hb e => ?_⟩
  obtain ⟨ci, h1, rfl⟩ := List.mem_map.1 ha
  rw [rcL_names] at hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
  have h2 := NM.L2.push_new (env := env) (Q := []) S.ndCt h1
  rw [e] at h2
  have h3 := S.nR (List.mem_range.1 hr)
  unfold ckC at h3
  rw [h2] at h3; exact nomatch h3

/-- **They are new.** -/
theorem CkS.frB (S : CkS env B ns cv tv s0 cls Ms n Er) : ∀ ci ∈ blockConstants (ckP B ns cv s0), env.find? ci.name = none := fun ci h => by
  rcases List.mem_append.1 (show ci ∈ (blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) ++ blockCtors (ckP B ns cv s0)) ++ blockRecs (ckP B ns cv s0) (ckP B ns cv s0).recs from h) with h | h
  · exact S.frCt ci h
  · have h := List.mem_map_of_mem (f := ConstantInfo.name) h
    rw [rcL_names] at h
    obtain ⟨r, hr, e⟩ := List.mem_map.1 h
    rw [← e]; exact (S.cvR r (List.mem_range.1 hr)).fresh

/-- The environment with the block, without tables. -/
def rdF (env : Env) (P : BlockShape) : Name → Option ConstantInfo := (env.pushDelta (blockConstants P) []).find?

/-- An old name keeps its constant. -/
theorem rdF_old (S : CkS env B ns cv tv s0 cls Ms n Er) : FndG env (rdF env (ckP B ns cv s0)) := fun n ci h => by
  unfold rdF
  have hn := ConLeche.Env.find?_name h
  unfold Env.pushDelta Env.find? at *
  rw [List.find?_append, List.find?_eq_none.2 fun c hc hq => ?_]
  · exact h
  · have hc := List.mem_reverse.1 hc
    have := S.frB c hc
    rw [show c.name = n from beq_iff_eq.1 hq] at this
    unfold Env.find? at this
    rw [h] at this; exact nomatch this

/-- A constructor of the block has its constant. -/
theorem rdF_ctor (S : CkS env B ns cv tv s0 cls Ms n Er) : ∀ c ∈ blockCtors (ckP B ns cv s0), rdF env (ckP B ns cv s0) c.name = some c := fun _c hc =>
  NM.L2.push_new (env := env) (Q := []) S.ndB (List.mem_append_left _ (List.mem_append_right _ hc))

/-- **Every constant of the block reads.** -/
theorem rdF_reads (h : ∀ r (hr : r < B.rcs.length), RrR (rdF env (ckP B ns cv s0)) (ckP B ns cv s0) B B.rcs[r]) : ∀ ci ∈ blockConstants (ckP B ns cv s0), RecReads (rdF env (ckP B ns cv s0)) ci := fun ci hci cv' mI rP isK rules hcr i rl hrl => by
  have hm := ConLeche.Cached.blockConstants_rec hci hcr
  rw [blockRecs_map] at hm
  obtain ⟨rc, hrc, e⟩ := List.mem_map.1 hm
  obtain ⟨rc', h1, rfl⟩ := List.mem_map.1 (show rc ∈ B.rcs.map B.rsh from hrc)
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h1
  rw [hcr] at e
  injection e with e1 e2 e3 e4 e5
  subst e1 e2 e3 e5
  rw [List.getElem?_map] at hrl
  obtain ⟨rl', h2, rfl⟩ := Option.map_eq_some_iff.1 hrl
  exact h r hr i rl' h2
end

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat}

/-- **The block is installed**: what holds between the state before the installation and the one after it. -/
def Kx.Dn (x : Kx V G g0 s) (env' : Env) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, ¬ InA q → s'.mem q = s.mem q) ∧ AlsR C s'.mem x.Q.fs.atoms.name env' ∧
    ∃ S Lp Rl fs', (∀ p ps, x.Q.S p ps → S p ps) ∧ fs'.atoms.name = x.Q.fs.atoms.name ∧ (∀ n, n < x.Q.nn → NM.L2.absN fs'.atoms fs'.nodes n = NM.L2.absN x.Q.fs.atoms x.Q.fs.nodes n) ∧
      FInv G.hctx G.hA (G.hE 11) x.Q.slot G.cmp x.Q.B G.nnm env' S Lp Rl x.Q.nn x.Q.ty x.Q.b s' x.Q.I fs' x.g x.Q.l x.Q.c

theorem Fd_ind_block_reads (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 114, 101, 97, 100, 115]) [] = Nm.l_ind_block_reads C := by unfold Fd; rw [Nm.F_ind_block_reads hctx]; rfl

set_option maxHeartbeats 4000000 in
/-- **`ind_check_block`.** -/
theorem Kx.checkBlk (x : Kx V G g0 s) (h : x.Phb pl B ns) (hmn : x.Nma (s.mem 292057776272) B.names) (him : x.Im (memF B.names)) {iw0 : W} (hX : x.Xt B iw0) (Y : Gy G)
    (hfv : ∀ r ∈ B.rcs, r.ty.hasFvar = false) (hr0 : 0 < B.rcs.length) {Q : W → St σ → Prop}
    (hQ : ∀ s1 (y : Kx V G g0 s1) cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl, x.Le 0 CkZ y → cv.length = B.tys.length → CkS G.env B ns cv tv s0 cls Ms n Er →
      (∀ ci ∈ blockConstants (ckP B ns cv s0), RecReads (rdF G.env (ckP B ns cv s0)) ci) →
      (∀ m, y.P m → x.P m ∧ CkD V G.env m.M B ns cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl) → (∃ F, y.Im F) → y.Nt →
      ∃ T, blockTables (ckP B ns cv s0) (ckP B ns cv s0).projMembers = some T ∧ EnvWF (G.env.pushDelta (blockConstants (ckP B ns cv s0)) T) ∧ OfI (G.env.pushDelta (blockConstants (ckP B ns cv s0)) T) ∧
        ∀ s2, y.Dn (G.env.pushDelta (blockConstants (ckP B ns cv s0)) T) s2 → Q 0 s2) :
    wp (Nm.l_ind_check_block C) Q X s := by
  refine x.ckFst h hmn him hX Y fun s1 x1 F cv tv p b s0 l1 a1 p1 m1 => ?_
  refine x1.ckSnd a1 p1 Y hfv hr0 fun s2 x2 sl0 sl cls Ms st0 st fl n Er Rl l2 S m2 b2 prs al2 him2 hnt2 => ?_
  have hcv := a1.pv.ph.ph.cvl
  -- the readings
  refine wp_seqS ?_
  rw [Fd_ind_block_reads G.hctx]
  have d0 := x2.le_dec (k := x2.top) (Z := NoW)
  have him0 : ∃ F, x2.dec.Im F := him2.imp fun _ q => d0.im q noImW
  refine wp_call (((b2.no d0).blockReads him0 (rdF_old S) (CtIn.of S.nt0 (rdF_ctor S)) (P := ckP B ns cv s0) (by show ((List.range B.tys.length).map _).length = _; rw [List.length_map, List.length_range])).imp (fun _ s3 ⟨x3, l3, him3, rr⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl3 : x2.Le x2.top ImW x3 := d0.no.trans l3 (Nat.le_refl _)
  have b3 := b2.le xl3 fun q hq => ⟨ImW.phk hq, fun c => by have := ownIm hq; unfold TbA at c; omega⟩
  have al3 : AlsR C s3.mem x3.Q.fs.atoms.name G.env := by
    rw [xl3.q.name]
    exact al2.move G.hA fun q hq => xl3.ps q hq.pst.1 fun z => by have := ownIm z; rcases hq with k | rfl | k
      <;> first | (have := ownIa k; omega) | (revert this; decide) | omega
  have ck3 : x2.Le x2.top CkZ x3 := xl3.mono (Nat.le_refl _) fun _ q => .inl q
  obtain ⟨T, hT, hwf, hof, hk⟩ := hQ s3 x3 cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl ((l1.trans (l2.mono (Nat.zero_le _) fun _ q => q) (Nat.le_refl _)).trans (ck3.mono (Nat.zero_le _) fun _ q => q) (Nat.le_refl _)) hcv S (rdF_reads rr) (fun m hm => by
    have hm := xl3.p m hm
    exact ⟨(m1 m (m2 m hm).1).1, (m2 m hm).2 (m1 m (m2 m hm).1).2⟩) him3 (xl3.nt hnt2)
  have d2 := x3.le_dec (k := x3.top) (Z := NoW)
  have prs3 : x3.PrS B ns cv (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) := by
    have ht := b2.tab.ntl; have hr := b2.tab.nrl
    refine ⟨fun i hi => (prs.mb i hi).move (by omega) xl3 (Nat.le_refl _) fun q z k => ?_, fun r hr' => ⟨(prs.rc r hr').1.move (by omega) xl3 (Nat.le_refl _) fun q z k => ?_, (prs.rc r hr').2.move (by omega) xl3 (Nat.le_refl _) fun q z k => ?_⟩⟩
    · have := ownIm z; unfold PrT at k; omega
    all_goals
      have := ownIm z
      unfold PrR at k; omega
  have prs' : x3.dec.PrS B ns cv (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) :=
    ⟨fun i hi => (prs3.mb i hi).move (by have := b2.tab.ntl; omega) d2 (Nat.le_refl _) fun _ q => q.elim, prs3.rc⟩
  refine wp_seqS (wp_call ((Kx.install (b3.no d2) rfl prs' hT S.ndB S.frB hwf hof al3).imp (fun _ s3 q => wp_pure ?_) fun _ _ _ q => wp_throw q))
  exact wp_pure (X := X) (hk s3 q)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.CkS.ndB
#print axioms ConPanqueque.Lift.Front.Kx.checkBlk
