import ConPanqueque.Lift.Trial.CkB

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

set_option maxHeartbeats 4000000 in
/-- **`ind_check_block`.** -/
theorem Kx.checkBlk (x : Kx V G g0 s) (h : x.Phb pl B ns) (hmn : x.Nma (s.mem 292057776272) B.names) (him : x.Im (memF B.names)) {iw0 : W} (hX : x.Xt B iw0) (Y : Gy G)
    (hfv : ∀ r ∈ B.rcs, r.ty.hasFvar = false) (hr0 : 0 < B.rcs.length) {Q : W → St σ → Prop}
    (hQ : ∀ s1 (y : Kx V G g0 s1) cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl, x.Le 0 CkZ y → cv.length = B.tys.length → CkS G.env B ns cv tv s0 cls Ms n Er →
      (∀ m, y.P m → x.P m ∧ CkD V G.env m.M B ns cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl) → (∃ F, y.Im F) → y.Nt →
      ∃ T, blockTables (ckP B ns cv s0) (ckP B ns cv s0).projMembers = some T ∧ EnvWF (G.env.pushDelta (blockConstants (ckP B ns cv s0)) T) ∧ OfI (G.env.pushDelta (blockConstants (ckP B ns cv s0)) T) ∧
        ∀ s2, y.Dn (G.env.pushDelta (blockConstants (ckP B ns cv s0)) T) s2 → Q 0 s2) :
    wp (Nm.l_ind_check_block C) Q X s := by
  refine x.ckFst h hmn him hX Y fun s1 x1 F cv tv p b s0 l1 a1 p1 m1 => ?_
  refine x1.ckSnd a1 p1 Y hfv hr0 fun s2 x2 sl0 sl cls Ms st0 st fl n Er Rl l2 S m2 b2 prs al2 him2 hnt2 => ?_
  have hcv := a1.pv.ph.ph.cvl
  obtain ⟨T, hT, hwf, hof, hk⟩ := hQ s2 x2 cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl (l1.trans (l2.mono (Nat.zero_le _) fun _ q => q) (Nat.le_refl _)) hcv S (fun m hm =>
    ⟨(m1 m (m2 m hm).1).1, (m2 m hm).2 (m1 m (m2 m hm).1).2⟩) him2 hnt2
  have d2 := x2.le_dec (k := x2.top) (Z := NoW)
  have prs' : x2.dec.PrS B ns cv (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) :=
    ⟨fun i hi => (prs.mb i hi).move (by have := b2.tab.ntl; omega) d2 (Nat.le_refl _) fun _ q => q.elim, prs.rc⟩
  refine wp_seqS (wp_call ((Kx.install (b2.no d2) rfl prs' hT S.ndB S.frB hwf hof al2).imp (fun _ s3 q => wp_pure ?_) fun _ _ _ q => wp_throw q))
  exact wp_pure (X := X) (hk s3 q)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.CkS.ndB
#print axioms ConPanqueque.Lift.Front.Kx.checkBlk
