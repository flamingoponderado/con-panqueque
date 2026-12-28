import ConPanqueque.Lift.Trial.CkRun
import ConLeche.Verify.Inductives.GenRecRun

/-!
# Trial: con-leche's `checkBlock` accepts

**`ckRun`**: from `CkS` and `CkD`.
-/
namespace ConPanqueque.Lift.Front
open ConPanqueque.Lift
open ConLeche ConLeche.Model
open NM.Blk
open ConLeche.Semantics (BlockRun)
open ConLeche.Verify (StoredFacts)

universe w
variable {V : Type w} [ConLeche.SetTheory V]
variable {env : Env} {B : BlE} {ns : List Nat} {cv tv : List Expr} {s0 : Level} {cls : List Nat} {Ms : List TargetMajor} {n : Nat} {Er : Nat → Expr}

theorem tele_of {ops : CheckerOps CheckM} {p p₁ : BlockShape} {r : Bool} {e : Env} (h : checkBlockInds ops env p r = .ok (e, p₁)) {ms : MemberShape} (hm : ms ∈ p.members) :
    ms.cvT.type.looseBVarsBounded 0 = true ∧ (openPisAtFvars (p.nP + ms.nIdx) ms.cvT.type 0).isSome = true := by
  obtain ⟨ms0, rest, c0, s, cvs, h1, -, -, h2, h3, -⟩ := checkBlockInds_shape h
  have : ∃ q, checkBlockTele ops env p.nP ms = .ok q := by
    rw [h1] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, h2⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
      obtain ⟨q, -, q2⟩ := (checkBlockTeles_inv h3).2 i ms hi
      exact ⟨q, q2⟩
  obtain ⟨q, hq⟩ := this
  unfold checkBlockTele at hq
  obtain ⟨u, k1, hq⟩ := exceptBind_ok hq
  cases u
  obtain ⟨-, -, k2, -⟩ := checkConstantVal_inv k1
  refine ⟨k2, ?_⟩
  obtain ⟨q', k3, -⟩ := exceptBind_ok hq
  unfold checkSumTele at k3
  split at k3
  · next h4 =>
    obtain ⟨f, r, h5⟩ := openPisAtFvars_of_stripPis (p.nP + ms.nIdx) (e := ms.cvT.type) 0 (by rw [h4]; rfl)
    rw [h5]; rfl
  · exact nomatch k3

/-- A listed constructor of a class is stored. -/
theorem outCt_stored {fe : FEnv} {I : Name} {np : Nat} {cs : List (ConstantVal × Nat)} (h : targetCtorsOf fe I = some (np, cs)) {c : ConstantVal × Nat} (hc : c ∈ cs) : ∃ k a b T, fe.find? k = some (.ctorInfo c.1 a b T) := by
  unfold targetCtorsOf nestContainer at h
  dsimp only at h
  split at h
  · rename_i cvI caps hI
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact nomatch hc
    · rename_i c0 np' nf0 rest hl
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
      obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 he
      obtain ⟨ci, h1, h2⟩ := Option.bind_eq_some_iff.1 hk
      unfold nestCtorEntry at h2
      split at h2
      · split at h2
        · split at h2
          · split at h2
            · obtain rfl := Option.some.inj h2; exact ⟨k, _, _, _, h1⟩
            · exact nomatch h2
          · exact nomatch h2
        · exact nomatch h2
      · exact nomatch h2
  · exact nomatch h

/-- New constants without tables leave the tables. -/
theorem push_tab {env : Env} (wf : EnvWF env) {L : List ConstantInfo} (hfr : ∀ ci ∈ L, env.find? ci.name = none) (n : Name) : (env.pushDelta L []).findTable? n = env.findTable? n := by
  by_cases h : n ∈ L.map (·.name)
  · have h1 : env.find? n = none := by obtain ⟨ci, h2, rfl⟩ := List.mem_map.1 h; exact hfr ci h2
    unfold Env.findTable?
    rw [h1]
    show (if _ then env.tables.find? _ else none) = none
    split
    · rw [List.find?_eq_none]
      intro t ht q
      have := (wf.tables t ht).1
      rw [show t.structName = n from beq_iff_eq.1 q, h1] at this; exact nomatch this
    · rfl
  · exact NM.L2.pushT_old h (fun q => nomatch q)

theorem getDG {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) : l.getD i d = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem consts_withSort (p : BlockShape) (s : Level) : blockConstants (p.withSort s) = blockConstants p := by
  have hc : ∀ i r, blockCapsAt (p.withSort s) i r = blockCapsAt p i r := fun i r => by
    rw [capsAt_eq, capsAt_eq, (flagsAt_shape_congr (p := p.withSort s) (q := p) rfl rfl rfl i).1]; rfl
  unfold blockConstants
  congr 1
  · congr 1
    unfold blockFormers
    exact List.map_congr_left fun x _ => by dsimp only; rw [hc]; rfl
  · exact blockRecs_congr (p := p.withSort s) (q := p) rfl p.recs

theorem tables_withSort (p : BlockShape) (s : Level) : blockTables (p.withSort s) (p.withSort s).projMembers = blockTables p p.projMembers :=
  have ha := projAllowed_congr (p := p.withSort s) (q := p) rfl rfl rfl
  blockTables_congr (p := p.withSort s) (q := p) rfl rfl (projMembersFrom_map _ ha 0 rfl) (projMembersFrom_map _ ha 0 rfl) (projMembersFrom_map _ ha 0 rfl)

variable {sl0 sl : List ClassSlot} {st0 st : NestState} {fl : Bool} {Rl : Nat → Nat → Expr}

set_option maxHeartbeats 4000000 in
/-- **The run of the block.** -/
theorem ckRun (S : CkS env B ns cv tv s0 cls Ms n Er) (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m []) (hN : NatFacts env) (hres : ∀ i, i < B.tys.length → reservedBasisNames.contains (B.tv i).name = false)
    (D : CkD V env m.M B ns cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl) (hcv : cv.length = B.tys.length) :
    ∃ Q, blockTables (ckP B ns cv s0) (ckP B ns cv s0).projMembers = some Q ∧ BlockRun (semOps V env m.M s0) env B.block (B.shp ns) (env.pushDelta (blockConstants (ckP B ns cv s0)) Q) ∧ BlockLanes (semOps V env m.M s0) env B.block (B.shp ns) := by
  have hd : ∀ ms ∈ (B.shp ns).members, ms.declared = ms.cvT := fun ms h => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; rfl
  have hred := D.red s0
  obtain ⟨hAt, -, -, -, -⟩ := reduceMembers_inv hd hred
  obtain ⟨hbc, hbt⟩ := blockInstall_reduced hd hred
  -- the formers
  have hI := D.inds s0 (blockIsRec (ckP B ns cv s0))
  have hIe : consBlockInds (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) (B.tys.map (·.cv)) 0 env = ckI env B ns cv s0 := envI_eq rfl _
  rw [hIe] at hI
  have wfI : EnvWF (ckI env B ns cv s0) := (direct_block_inds_wf m.wf (fun ms h => (hAt ms h).declaredWF) hI).1
  have SF : StoredFacts (ckI env B ns cv s0) := by
    have hr : ∀ ms ∈ (B.shc ns cv).members, reservedBasisNames.contains ms.cvT.name = false := fun ms h => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h; exact hres i (List.mem_range.1 hi)
    obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m (opsAt (ops := semOps V env m.M s0) (env₀ := env) (M₀ := m.M) m (fun _ _ => rfl) hoff) hcov hI hAt hr (by rw [BlE.shc_names]; exact S.ndN)
    exact m₁.storedFacts (natFacts_formers hN hI hAt hr)
  -- the constructors
  have nCt : ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, (ckI env B ns cv s0).find? (B.ctv j).1.name = none := fun i hi j hj => by
    unfold ckI
    rw [NM.L2.push_old]
    · exact S.frC i hi j hj
    · rw [fmL_names rfl]; intro q
      obtain ⟨t, ht, e⟩ := List.mem_map.1 q
      refine S.nwC j (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by rw [← BlE.grp_eq hi]; exact hj⟩) _ (List.mem_map_of_mem ht) e
  have resI := D.res _ S.stI.old
  have hC : checkBlockCtors (semOps V env m.M s0) (ckI env B ns cv s0) (ckI env B ns cv s0) (ckP B ns cv s0) (B.shc ns cv).members = .ok () :=
    BlE.ctorsRun S.nt0 S.stI nCt resI D.cts
  obtain ⟨ss, hCr⟩ := checkBlockCtors_inv hC
  have hCe : consBlockCtors (ckP B ns cv s0).nP (ckP B ns cv s0).ctorGroups (ckI env B ns cv s0) = ckC env B ns cv s0 := envC_eq _
  have wfC : EnvWF (ckC env B ns cv s0) := by
    rw [← hCe]; exact direct_block_ctors_wf (nP := (ckP B ns cv s0).nP) wfI hCr
  -- the walk's context
  obtain ⟨R, hop⟩ := S.op
  have hF : ckF env B ns cv s0 = (ckI env B ns cv s0).find? := mkF_eq _
  have hNc : blockNestCtx (m := CheckM) (ckP B ns cv s0) (ckI env B ns cv s0).find? = .ok (B.nctx ns cv tv s0 (ckF env B ns cv s0), B.hls tv cv) := by
    rw [← hF]; exact BlE.nestCtxRun _ S.nt0 hop S.ins
  have hCl := D.clr (mkFEnv (ckI env B ns cv s0)) B.lps rfl S.stI S.xI SF fun k h1 h2 => by
    rw [mkFEnv_find?] at h2
    by_cases c : k ∈ B.names
    · exact c
    · refine absurd ?_ h2
      unfold ckI; rw [NM.L2.push_old (by rw [fmL_names rfl]; exact c)]; exact h1
  obtain ⟨outs, hPo, hfl⟩ := D.pos _ B.lps S.stI S.xI SF
  rw [hF] at hPo
  have hSd := D.sds _ B.lps S.stI S.xI SF
  -- the classes
  obtain ⟨CR⟩ := checkBlockClasses_run hCl
  obtain ⟨lK, aK⟩ := classMajors_run CR.hMs
  have hMj : ∀ M ∈ Ms, ∃ mty, Nonempty (TargetMajorRun (semOps V env m.M s0) (mkFEnv (ckI env B ns cv s0)) (ckP B ns cv s0) tv tv mty M) ∧ M.pfvs = tv := fun M hM => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hM
    obtain ⟨key, hk⟩ : ∃ key, CR.keys[i]? = some key := ⟨_, List.getElem?_eq_getElem (by rw [← lK]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
    obtain ⟨M', hM', ⟨r⟩⟩ := aK i key hk
    obtain rfl := Option.some.inj (hi.symm.trans hM')
    exact ⟨_, targetMajorOf_run r.hmaj⟩
  have hctS : ∀ M ∈ Ms, ∀ c ∈ M.ctors, ∃ a b T, (ckC env B ns cv s0).find? c.1.name = some (.ctorInfo c.1 a b T) := fun M hM c hc => by
    obtain ⟨mty, ⟨r⟩, -⟩ := hMj M hM
    cases hmb : M.member with
    | none =>
      obtain ⟨-, -, -, -, h1, -⟩ := r.outside_facts hmb
      obtain ⟨k, a, b, T, h2⟩ := outCt_stored h1 hc
      rw [mkFEnv_find?] at h2
      have := Env.find?_name h2
      refine ⟨a, b, T, ?_⟩
      rw [show c.1.name = k from this]; exact S.oldC h2
    | some t =>
      obtain ⟨h1, -⟩ := r.member_facts hmb
      unfold BlockShape.memberCtors at h1
      rw [List.getElem?_map] at h1
      obtain ⟨ms, h2, h3⟩ := Option.map_eq_some_iff.1 h1
      have ht : t < B.tys.length := by have := (List.getElem?_eq_some_iff.1 h2).1; simpa [BlE.shc, BlockShape.withSort] using this
      rw [mbr_get ht] at h2
      obtain rfl := Option.some.inj h2
      rw [← h3] at hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (show c ∈ (B.grp t).map B.ctv from hc)
      exact ⟨_, _, _, NM.L2.push_new S.ndCt (List.mem_append_right _ ((ctL_mem rfl).2 ⟨t, j, ht, hj, rfl⟩))⟩
  have hLn : ∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → LnEnv (ckC env B ns cv s0) K (Ms.getD c default).ctors := fun i c K ihs _ q hq hK => by
    by_cases hc : c < Ms.length
    · rw [show Ms.getD c default = Ms[c] from getDG hc] at hq
      obtain ⟨a, b, T, h⟩ := hctS _ (List.getElem_mem hc) q hq
      refine ⟨_, hK ▸ h, rfl, rfl, (wfC.consts _ (Env.find?_mem h)).2.2.1⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hq; exact nomatch hq
  obtain ⟨hG, hL⟩ := D.gen _ S.stC S.xC (fun r hr => S.nR hr) (fun M hM => (hMj M hM).choose_spec.2) hLn
  -- the tables
  obtain ⟨Q, hQ⟩ := tabs_some (ckP B ns cv s0) (ckP B ns cv s0).members 0 fun j ms h1 h2 c hc => by
    have hj : j < B.tys.length := by have := (List.getElem?_eq_some_iff.1 h1).1; simpa [BlE.shc, BlockShape.withSort] using this
    rw [mbr_get hj] at h1
    obtain rfl := Option.some.inj h1
    rw [Nat.zero_add] at h2
    rcases S.tbs j hj with h3 | h3
    · rw [h3] at h2; exact nomatch h2
    · exact h3 c hc
  have hQ : blockTables (ckP B ns cv s0) (ckP B ns cv s0).projMembers = some Q := hQ
  have hTb : checkBlockTables (m := CheckM) (ckC env B ns cv s0) Q = .ok () := by
    refine tabsChk_of fun t ht => ?_
    obtain ⟨i, hi, h1⟩ := (tbO_mem rfl hQ t).1 ht
    have hnm := tbO_name h1
    have hin := NM.L2.push_new (env := env) (Q := []) S.ndCt (List.mem_append_left _ ((fmL_mem rfl _).2 ⟨i, hi, rfl⟩))
    unfold tbO at h1
    split at h1
    · split at h1
      · rename_i c hc
        obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.1 h1
        have hcm : c ∈ (B.mbr ns i (cvZ cv i)).ctors := by
          unfold MemberShape.structCtor? at hc
          split at hc
          · rename_i c' e
            split at hc
            · rw [e, Option.some.inj hc]; exact List.mem_singleton.2 rfl
            · exact nomatch hc
          · exact nomatch hc
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (show c ∈ (B.grp i).map B.ctv from hcm)
        have hcw := wfC.consts _ (Env.find?_mem (NM.L2.push_new (env := env) (Q := []) S.ndCt (List.mem_append_right _ ((ctL_mem rfl).2 ⟨i, j, hi, hj, rfl⟩))))
        refine tabChk_of (ty := (B.ctv j).1.type) (by show ((ckC env B ns cv s0).find? (B.tv i).name).isSome = true; exact Option.isSome_iff_exists.2 ⟨_, hin⟩) ?_ ⟨hcw.1, ?_, hcw.2.2.1, hcw.2.2.2.1⟩ hb
        · show (ckC env B ns cv s0).findTable? (B.tv i).name = none
          rw [show (ckC env B ns cv s0).findTable? (B.tv i).name = env.findTable? (B.tv i).name from push_tab m.wf S.frCt _]
          cases hq : env.findTable? (B.tv i).name with
          | none => rfl
          | some t' => have := (Env.findTable?_mem hq).2.2; rw [S.frT i hi] at this; exact nomatch this
        · have := hcw.2.1
          rw [show ConstantInfo.toConstantVal (iC B i j) = (B.ctv j).1 from rfl, S.lpC hi hj] at this
          show (B.ctv j).1.type.allLevelParamsDefined (ckP B ns cv s0).lps = true
          rw [BlE.lps0 S.nt0]; exact this
      · exact nomatch h1
    · exact nomatch h1
  -- the recursors
  have hRe : ckP B ns cv s0 = ckP B ns cv s0 := rfl
  have hK : streamKCheck (m := CheckM) (ckP B ns cv s0) (ckP B ns cv s0).recs (outL B tv st.ctorNfs.toList Ms cls Er Rl) = .ok () := by
    refine kCheck_of (by unfold outL; simp [BlE.shc, BlE.shp, BlockShape.withSort]) fun r h1 h2 => ?_
    have hr : r < B.rcs.length := by simpa [outL] using h2
    obtain ⟨k1, k2⟩ := S.kk r hr
    have e1 : (ckP B ns cv s0).recs[r] = B.rsh (B.rcD r) := by
      rw [BlE.rcD_eq hr]; exact List.getElem_map ..
    rw [e1]
    refine ⟨k1, k2.trans ?_⟩
    have hc := S.clb r hr
    have e2 : (outL B tv st.ctorNfs.toList Ms cls Er Rl)[r].2.1 = (Ms.map (clN tv st.ctorNfs.toList)).getD (cls.getD r 0) default := by
      simp only [outL, List.getElem_map, List.getElem_range]
    rw [e2]
    show _ = recKExpected _ ((Ms.map (clN tv st.ctorNfs.toList)).getD (cls.getD r 0) default)
    rw [show Ms.getD (cls.getD r 0) default = Ms[cls.getD r 0] from getDG hc, show (Ms.map (clN tv st.ctorNfs.toList)).getD (cls.getD r 0) default = (Ms.map (clN tv st.ctorNfs.toList))[cls.getD r 0]'(by rw [List.length_map]; exact hc) from getDG _, List.getElem_map]; rfl
  have hS : streamRecsCheck (semOps V env m.M s0) (mkFEnv (consBlockRecsBare (ckP B ns cv s0) 0 ((outL B tv st.ctorNfs.toList Ms cls Er Rl).map fun t => (t.1, t.2.1.nIdx)) (ckC env B ns cv s0))) (ckP B ns cv s0).recs ((ckP B ns cv s0).ruleOut (outL B tv st.ctorNfs.toList Ms cls Er Rl)) = .ok () := by
    unfold ckC
    rw [envB_eq]
    generalize hbl : bareL (ckP B ns cv s0) 0 ((outL B tv st.ctorNfs.toList Ms cls Er Rl).map fun t => (t.1, t.2.1.nIdx)) = L3
    have nm3 : L3.map (·.name) = (List.range B.rcs.length).map fun r => (B.rcD r).nm := by
      rw [← hbl, bareL_names]; unfold outL; rw [List.map_map, List.map_map]; rfl
    have old : ∀ k ci, (ckC env B ns cv s0).find? k = some ci → k ∉ L3.map (·.name) := fun k ci h q => by
      rw [nm3] at q
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 q
      rw [S.nR (List.mem_range.1 hr)] at h; exact nomatch h
    have nd3 : ((blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) ++ blockCtors (ckP B ns cv s0) ++ L3).map (·.name)).Nodup := by
      rw [List.map_append]
      refine List.nodup_append.2 ⟨S.ndCt, by rw [nm3]; exact S.ndR, fun a ha b hb e => ?_⟩
      obtain ⟨ci, h1, rfl⟩ := List.mem_map.1 ha
      exact old _ _ (NM.L2.push_new (env := env) (Q := []) S.ndCt h1) (e ▸ hb)
    have fr3 : ∀ ci ∈ blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) ++ blockCtors (ckP B ns cv s0) ++ L3, env.find? ci.name = none := fun ci h => by
      rcases List.mem_append.1 h with h | h
      · exact S.frCt ci h
      · have h := List.mem_map_of_mem (f := ConstantInfo.name) h
        rw [nm3] at h
        obtain ⟨r, hr, e⟩ := List.mem_map.1 h
        rw [← e]; exact (S.cvR r (List.mem_range.1 hr)).fresh
    have st3 : Stg (qC (ckE B)) (qT (ckE B)) env _ B.lps := push_stg nd3 fr3 S.hC CkS.lvC
    have has3 : QHasT (qC (ckE B ++ rcE B Er B.rcs.length)) (qT (ckE B ++ rcE B Er B.rcs.length)) (env.pushDelta (blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) ++ blockCtors (ckP B ns cv s0) ++ L3) []) := by
      refine push_has nd3 fun e he => ?_
      rcases List.mem_append.1 he with he | he
      · exact S.hC e he
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
        obtain ⟨a, b, q⟩ := bareL_mem (p := ckP B ns cv s0) (m := 0) (l := (outL B tv st.ctorNfs.toList Ms cls Er Rl).map fun t => (t.1, t.2.1.nIdx)) (c := ⟨(B.rcD r).nm, (B.rcD r).lps, Er r⟩) (by
          unfold outL; rw [List.map_map, List.map_map]; exact List.mem_map.2 ⟨r, hr, rfl⟩)
        rw [hbl] at q
        exact ⟨_, List.mem_append_right _ q, rfl, rfl, rfl⟩
    exact stmRecs_of (q := qC (ckE B ++ rcE B Er B.rcs.length)) (T := qT (ckE B ++ rcE B Er B.rcs.length)) (q' := qC (ckE B)) (T' := qT (ckE B)) D.stm S.clb
      ⟨st3.old, fun q => (by obtain ⟨ci, h1, -⟩ := has3.has q; rw [h1]; rfl), fun _ _ q => (nomatch q)⟩ has3 D.cvQ (fun r hr => Stg.qinS st3 (S.rcR r hr).2.2) st3.has S.cvR (fun r hr => (S.rcR r hr).1.nf) s0
  -- the pass
  have hir : blockIsRec (B.shp ns) = blockIsRec (ckP B ns cv s0) := by
    unfold blockIsRec BlockShape.memberNames
    show ((List.range B.tys.length).map _).any _ = ((List.range B.tys.length).map _).any _
    rw [List.any_map, List.any_map]
    have e : List.map (fun x => x.cvT.name) (B.shp ns).members = List.map (fun x => x.cvT.name) (ckP B ns cv s0).members := by
      show List.map _ (List.map _ (List.range _)) = List.map _ (List.map _ (List.range _))
      rw [List.map_map, List.map_map]; rfl
    rw [e]; rfl
  have hBd : checkBlockBound (semOps V env m.M s0) (ckI env B ns cv s0) (ckP B ns cv s0) = .ok () := by
    unfold checkBlockBound
    split
    · next h => exact BlE.ctorsRun (isp := false) S.nt0 S.stI nCt resI (D.bnd h)
    · rfl
  have hIx : checkBlockIdxSorts (semOps V env m.M s0) (ckI env B ns cv s0) (ckP B ns cv s0) (B.shc ns cv).members = .ok () := by
    have ht := fun i (hi : i < B.tys.length) => tele_of hI (ms := B.mbr ns i (cvZ cv i)) (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    exact BlE.idxRun S.stI.has resI (fun i hi => (ht i hi).1) (fun i hi => (ht i hi).2) D.idx
  have hPs : checkBlockPass (semOps V env m.M s0) env (B.shc ns cv) (blockIsRec (B.shp ns)) = .ok ⟨ckI env B ns cv s0, ckP B ns cv s0, nestOutKinds outs, tv, ⟨sl0, cls⟩, Ms, st.ctorNfs⟩ := by
    unfold checkBlockPass
    rw [hir, hI]
    simp only [bind, Except.bind, hNc]
    rw [show checkBlockCtors (semOps V env m.M s0) (ckI env B ns cv s0) (ckI env B ns cv s0) (ckP B ns cv s0) (ckP B ns cv s0).members = .ok () from hC]
    simp only
    rw [show checkBlockClasses (semOps V env m.M s0) (mkFEnv (ckI env B ns cv s0)) (ckP B ns cv s0) (B.nctx ns cv tv s0 (ckF env B ns cv s0)).params = .ok (⟨sl0, cls⟩, Ms) from hCl]
    simp only [hPo, hSd]; rfl
  have hnb : blockNestedBit (ckP B ns cv s0) (nestOutKinds outs) = nsB B fl B.rcs.length := by rw [nsB_eq hcv, hfl]
  have hRc : checkBlockRec (semOps V env m.M s0) (ckC env B ns cv s0) (ckP B ns cv s0) (blockNestedBit (ckP B ns cv s0) (nestOutKinds outs)) tv st.ctorNfs.toList ⟨sl0, cls⟩ Ms B.block = .ok (outL B tv st.ctorNfs.toList Ms cls Er Rl) := by
    rw [hnb]; exact hG
  have hTl : checkBlockTail (semOps V env m.M s0) B.block ⟨ckI env B ns cv s0, ckP B ns cv s0, nestOutKinds outs, tv, ⟨sl0, cls⟩, Ms, st.ctorNfs⟩ Q = .ok () := by
    unfold checkBlockTail
    dsimp only
    rw [show blockFlagsCheck (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) Ms (fun n => ((ckI env B ns cv s0).findTable? n).isSome) = .ok () from ?_, hBd]
    rw [show checkBlockIdxSorts (semOps V env m.M s0) (ckI env B ns cv s0) (ckP B ns cv s0) (ckP B ns cv s0).members = .ok () from hIx, hCe, hRc]
    · simp only [bind, Except.bind, ConLeche.ofExcept, hK, hS, hTb]; rfl
    · have : (fun n => ((ckI env B ns cv s0).findTable? n).isSome) = fun n => (env.findTable? n).isSome := funext fun k => by
        rw [show (ckI env B ns cv s0).findTable? k = env.findTable? k from push_tab m.wf S.frI _]
      rw [this]; exact S.flg
  have hBl : checkBlock (semOps V env m.M s0) env B.block (B.shp ns) = .ok (env.pushDelta (blockConstants (ckP B ns cv s0)) Q) := by
    have hmn : (B.shp ns).memberNames = B.names := by
      rw [← BlE.shc_names ns cv]
      show List.map _ (List.map _ (List.range _)) = List.map _ (List.map _ (List.range _))
      rw [List.map_map, List.map_map]; rfl
    unfold checkBlock
    rw [ite_eq_left ⟨by rw [BlE.allCtors]; exact S.ndC, by rw [hmn]; exact S.ndN⟩, ite_eq_left (by rw [hmn]; exact ⟨S.bt, S.bf⟩)]
    simp only [bind, Except.bind, hred]
    rw [show checkBlockPass (semOps V env m.M s0) env { B.shp ns with members := (B.shc ns cv).members } (blockIsRec (B.shp ns)) = _ from hPs]
    have e2 : blockTables (B.shp ns) (B.shp ns).projMembers = some Q := by rw [← hbt]; exact (tables_withSort (B.shc ns cv) s0).symm.trans hQ
    simp only [e2, unwrapOr, hTl, pure, Except.pure]
    rw [← hbc, show blockConstants (ckP B ns cv s0) = blockConstants (B.shc ns cv) from consts_withSort _ _]; rfl
  refine ⟨Q, hQ, ConLeche.Semantics.blockRun_of hd hBl, ?_⟩
  intro ms isRec env₁ p₁ ctx holes rd Ms' kinds nfs pos st' out k0 k1 k2 k3 k4 k5 k6 k7 _ c t ht
  obtain rfl := Except.ok.inj (hred.symm.trans k1)
  obtain rfl : isRec = blockIsRec (ckP B ns cv s0) := k0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hI.symm.trans k2))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hNc.symm.trans k3))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hCl.symm.trans k4))
  obtain ⟨outs', k5, rfl, rfl⟩ := k5
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hPo.symm.trans k5))
  obtain rfl := Except.ok.inj (hSd.symm.trans k6)
  rw [hCe] at k7 ⊢
  obtain rfl := Except.ok.inj (hRc.symm.trans k7)
  unfold outL at ht
  rw [List.getElem?_map] at ht
  obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 ht
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  have hc : c < B.rcs.length := by simpa using h2
  rw [List.getElem_range]
  have h3 := hL c hc
  have e3 : tv.length = B.np := ConLeche.Verify.openPisAtFvars_length _ hop
  have e4 : (ckP B ns cv s0).rulePrefixAt c = n := by
    rw [← (S.rcR c hc).2.1, BlE.rcD_eq hc]
    unfold BlockShape.rulePrefixAt
    show ((B.rcs.map B.rsh).getD c default).rP = _
    rw [getDG (by rw [List.length_map]; exact hc), List.getElem_map]; rfl
  rw [e3] at h3
  rw [e4]; exact h3
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.ckRun
