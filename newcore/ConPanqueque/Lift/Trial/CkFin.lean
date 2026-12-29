import ConPanqueque.Lift.Trial.CkGo
import ConPanqueque.Lift.Trial.CkC
import ConPanqueque.Lift.Trial.BkMt
import ConPanqueque.NM.Blk.Pin
import ConLeche.Verify.Cached.StreamIndex

/-!
# Trial: an accepted block is a step of the model

**`blkOut`**: what the run of the checker has found, for a pinned block and for any other, gives the new environment's facts and the record of the fold (`SemStep`).
-/
namespace ConPanqueque.Lift.Front
open ConPanqueque.Lift
open ConLeche ConLeche.Model
open NM NM.Blk
open ConLeche.Semantics (BlockRun)

/-- Constants that are no definitions leave what the gates of the two names have left. -/
theorem OfI.push {env : Env} (h : OfI env) {L : List ConstantInfo} {T : List ProjTable} (hd : ∀ c ∈ L, ∀ cv v u, c ≠ .defnInfo cv v u) (hf : ∀ c ∈ L, env.find? c.name = none) (hT : ∀ t ∈ T, t.structName ∈ L.map (·.name)) : OfI (env.pushDelta L T) := by
  have old : ∀ {n}, (env.find? n).isSome = true → n ∉ L.map (·.name) := fun {n} q c => by
    obtain ⟨ci, h1, rfl⟩ := List.mem_map.1 c
    rw [hf ci h1] at q; exact nomatch q
  have keep : ∀ {n}, (env.find? n).isSome = true → (env.pushDelta L T).find? n = env.find? n := fun q => NM.L2.push_old (old q)
  have dfn : ∀ {n cv v u}, (env.pushDelta L T).find? n = some (.defnInfo cv v u) → env.find? n = some (.defnInfo cv v u) := fun {n cv v u} e => by
    by_cases c : n ∈ L.map (·.name)
    · have hm := Env.find?_mem e
      have hn : _ = n := Env.find?_name e
      simp only [Env.pushDelta, List.mem_append, List.mem_reverse] at hm
      rcases hm with hm | hm
      · exact absurd rfl (hd _ hm cv v u)
      · obtain ⟨ci, h1, h2⟩ := List.mem_map.1 c
        have h3 := hf ci h1
        have : (env.find? n).isSome = true := by unfold Env.find?; rw [List.find?_isSome]; exact ⟨_, hm, by rw [beq_iff_eq]; exact hn⟩
        rw [← h2, h3] at this; exact nomatch this
    · rw [NM.L2.push_old c] at e; exact e
  have cht : charTyOk (env.find? charName) = true → charTyOk ((env.pushDelta L T).find? charName) = true := fun q => by
    rw [keep]; · exact q
    · cases e : env.find? charName with
      | none => rw [e] at q; exact nomatch q
      | some _ => rfl
  constructor
  · intro cv v u e
    have e0 := dfn e
    obtain ⟨a, b, c, d⟩ := h.sl cv v u e0
    have ks : ∀ {n}, (env.find? n).isSome = true → ((env.pushDelta L T).find? n).isSome = true := fun q => by rw [keep q]; exact q
    have st : (env.find? stringName).isSome = true := by simp only [strLitStored, Bool.and_eq_true] at d; exact d.1.2
    refine ⟨by rw [keep (by rw [e0]; rfl)]; exact a, cht b, ?_, ?_⟩
    · unfold strTableOk Env.findProj? at c ⊢
      rw [NM.L2.pushT_old (old st) fun q => by
        obtain ⟨t, h1, h2⟩ := List.mem_map.1 q
        exact old st (h2 ▸ hT t h1)]
      exact c
    · simp only [strLitStored, byteLitStored, natLitStored, Bool.and_eq_true] at d ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := d
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ks a1, ks a2⟩, ks a3⟩, ks a4⟩, ks a5⟩, ks a6⟩, ks a7⟩, ks a8⟩, ks a9⟩, ks b1⟩, ks b2⟩, ks b3⟩, ks b4⟩, ks b5⟩
  · intro cv v u e
    have e0 := dfn e
    obtain ⟨a, b⟩ := h.cn cv v u e0
    exact ⟨by rw [keep (by rw [e0]; rfl)]; exact a, cht b⟩

theorem blockConstants_noDefn (p : BlockShape) : ∀ c ∈ blockConstants p, ∀ cv v u, c ≠ .defnInfo cv v u := by
  rintro c hc cv v u rfl
  have := List.mem_append.1 (show _ ∈ (blockFormers p (blockIsRec p) ++ blockCtors p) ++ blockRecs p p.recs from hc)
  rw [List.mem_append] at this
  rcases this with (h | h) | h
  · unfold blockFormers at h; obtain ⟨_, -, e⟩ := List.mem_map.1 h; exact nomatch e
  · unfold blockCtors at h
    obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨_, -, e⟩ := List.mem_map.1 h; exact nomatch e
  · rw [blockRecs_map] at h; obtain ⟨_, -, e⟩ := List.mem_map.1 h; exact nomatch e

universe w
variable {V : Type w} [ConLeche.SetTheory V]
variable {env : Env} {B : BlE} {ns : List Nat} {cv tv : List Expr} {s0 : Level} {cls : List Nat} {Ms : List TargetMajor} {n : Nat} {Er : Nat → Expr}
  {sl0 sl : List ClassSlot} {st0 st : NestState} {fl : Bool} {Rl : Nat → Nat → Expr}

/-- **The block is read**: its constructors, by name, are those of the stream's block, and its recursors read. -/
theorem blkReads (S : CkS env B ns cv tv s0 cls Ms n Er) (rd : readBlock B.np B.block = .ok (B.shp ns)) (hrr : ∀ ci ∈ blockConstants (ckP B ns cv s0), RecReads (rdF env (ckP B ns cv s0)) ci)
    (dc : declConstants (.indDecl B.block B.np) = blockConstants (ckP B ns cv s0)) (hct : (B.shc ns cv).members.map (·.ctors) = (B.shp ns).members.map (·.ctors)) (T : List ProjTable) :
    NM.BlkReads (.indDecl B.block B.np) (env.pushDelta (blockConstants (ckP B ns cv s0)) T) := by
  rintro block nP e
  injection e with e1 e2
  subst e1 e2
  have ha : (B.shp ns).allCtors = (ckP B ns cv s0).allCtors := by
    show ((B.shp ns).members.map (·.ctors)).flatten = ((B.shc ns cv).members.map (·.ctors)).flatten
    rw [hct]
  refine ⟨⟨B.shp ns, rd, ?_, ?_⟩, fun ci hci => ?_⟩
  · have h1 := S.ndB
    have h2 : ((blockCtors (ckP B ns cv s0)).map (·.name)).Nodup := by
      refine List.Sublist.nodup (List.Sublist.map _ ?_) h1
      exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    have h3 : (blockCtors (ckP B ns cv s0)).map (·.name) = (ckP B ns cv s0).allCtors.map (·.1.name) := by
      unfold blockCtors BlockShape.ctorGroups BlockShape.allCtors
      rw [List.flatMap_map, List.map_flatMap, List.map_flatten, List.map_map, List.flatMap_def]
      congr 1
      exact List.map_congr_left fun ms _ => by rw [List.map_map]; rfl
    rw [ha, ← h3]; exact h2
  · rw [ha]; exact ConLeche.Cached.targetRecPins_grouping S.pin
  · rw [dc] at hci
    exact hrr ci hci

/-- **An accepted block.** -/
theorem blkOut (S : CkS env B ns cv tv s0 cls Ms n Er) (hcv : cv.length = B.tys.length) (hrr : ∀ ci ∈ blockConstants (ckP B ns cv s0), RecReads (rdF env (ckP B ns cv s0)) ci) (rd : readBlock B.np B.block = .ok (B.shp ns)) (hb : BkNm B.block) (hof : OfI env)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m []) (hN : NatFacts env) (D : CkD V env m.M B ns cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl) :
    ∃ T, blockTables (ckP B ns cv s0) (ckP B ns cv s0).projMembers = some T ∧ EnvWF (env.pushDelta (blockConstants (ckP B ns cv s0)) T) ∧ OfI (env.pushDelta (blockConstants (ckP B ns cv s0)) T) ∧
      ∀ P : EnvModel V env → Prop, (∀ m, P m → CkD V env m.M B ns cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl ∧ (stringName ∈ B.block.map (·.name) → StrCertRows m.M env)) →
        (stringName ∈ B.block.map (·.name) → strGateOk (env.pushDelta (blockConstants (ckP B ns cv s0)) T) = true) → SemStep V env (.indDecl B.block B.np) (env.pushDelta (blockConstants (ckP B ns cv s0)) T) P := by
  have hd : ∀ ms ∈ (B.shp ns).members, ms.declared = ms.cvT := fun ms h => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; rfl
  obtain ⟨hbc, hbt⟩ := blockInstall_reduced hd (D.red s0)
  have ec : blockConstants (ckP B ns cv s0) = blockConstants (B.shp ns) := (consts_withSort (B.shc ns cv) s0).trans hbc
  have et : blockTables (ckP B ns cv s0) (ckP B ns cv s0).projMembers = blockTables (B.shp ns) (B.shp ns).projMembers := (tables_withSort (B.shc ns cv) s0).trans hbt
  have dc : declConstants (.indDecl B.block B.np) = blockConstants (ckP B ns cv s0) := by simp only [declConstants, rd]; exact ec.symm
  have dt : ∀ {T}, blockTables (ckP B ns cv s0) (ckP B ns cv s0).projMembers = some T → declTables (.indDecl B.block B.np) = T := fun {T} h => by
    simp only [declTables, rd]; rw [← et, h]; rfl
  have hct : (B.shc ns cv).members.map (·.ctors) = (B.shp ns).members.map (·.ctors) := (reduceMembers_inv hd (D.red s0)).2.2.2.2
  have rds := blkReads S rd hrr dc hct
  have fr : ∀ c ∈ declConstants (.indDecl B.block B.np), env.find? c.name = none := by rw [dc]; exact S.frB
  have nd : ((declConstants (.indDecl B.block B.np)).map (·.name)).Nodup := by rw [dc]; exact S.ndB
  have tn : ∀ t ∈ declTables (.indDecl B.block B.np), t.structName ∈ (declConstants (.indDecl B.block B.np)).map (·.name) := fun t h => (ConLeche.Cached.declTables_sublist (.indDecl B.block B.np)).subset (List.mem_map_of_mem h)
  have ofi : ∀ {T}, blockTables (ckP B ns cv s0) (ckP B ns cv s0).projMembers = some T → OfI (env.pushDelta (blockConstants (ckP B ns cv s0)) T) := fun {T} h =>
    hof.push (blockConstants_noDefn _) S.frB fun t ht => by rw [← dc]; exact tn t (by rw [dt h]; exact ht)
  rcases hb with ⟨kind, hit, ok⟩ | hres
  · -- a pinned block
    have hT : blockTables (ckP B ns cv s0) (ckP B ns cv s0).projMembers = some [] := et.trans (blockInstall_pinned hit ok rd).2
    have H : PinHdr env B.block B.np (B.shp ns) kind (env.pushDelta (blockConstants (ckP B ns cv s0)) []) := ⟨rd, hit, ok, fr, by rw [dc, dt hT], rds _⟩
    refine ⟨[], hT, pin_wf m.wf H.ne ok H.inst, ofi hT, fun P _ _ => ?_⟩
    have := SemStep.pinned (V := V) H
    exact { this with step := fun m h1 h2 h3 _ => this.step m h1 h2 h3 trivial }
  · have hr : ∀ i, i < B.tys.length → reservedBasisNames.contains (B.tv i).name = false := fun i hi => by
      obtain ⟨b, h1, h2⟩ := (readBlock_names rd).1 _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
      have := hres b h1
      rw [h2] at this; exact this
    obtain ⟨T, hT, run, lanes⟩ := ckRun S m hoff hcov hN hr D hcv
    refine ⟨T, hT, ConLeche.Semantics.blockRun_envWF m.wf run, ofi hT, fun P hP hs => ?_⟩
    have H : BlkHdr env B.block B.np (B.shp ns) (env.pushDelta (blockConstants (ckP B ns cv s0)) T) :=
      ⟨rd, hres, fr, nd, fun t ht => by obtain ⟨c, h1, h2⟩ := List.mem_map.1 (tn t ht); exact ⟨c, h1, h2⟩, by rw [dc, dt hT], fun hN => natFacts_block hN rd hres run, rds _⟩
    have := SemStep.ofBlock (V := V) H
    refine { this with step := fun m h1 h2 h3 h4 => this.step m h1 h2 h3 ?_ }
    obtain ⟨D', str⟩ := hP m h4
    obtain ⟨T', hT', run', lanes'⟩ := ckRun S m h1 h2 h3 hr D' hcv
    obtain rfl := Option.some.inj (hT.symm.trans hT')
    refine ⟨⟨s0, run', lanes'⟩, fun q => ?_⟩
    have q' : stringName ∈ B.block.map (·.name) := by
      obtain ⟨c, h5, h6⟩ := List.any_eq_true.1 (show B.block.any (·.name == stringName) = true from q)
      exact List.mem_map.2 ⟨c, h5, beq_iff_eq.1 h6⟩
    exact ⟨str q', hs q'⟩
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.blkOut
