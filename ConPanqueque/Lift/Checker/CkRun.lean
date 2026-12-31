import ConPanqueque.Lift.Checker.CkEnv
import ConPanqueque.Lift.Checker.BkMm
import ConPanqueque.Lift.Checker.BkIs
import ConPanqueque.Lift.Checker.BkHy
import ConPanqueque.Lift.Checker.BkMi
import ConPanqueque.Lift.Checker.BkMg
import ConPanqueque.NM.Blk.Step

/-!
# the reference's run of a block

**`CkS`**: what the stages have found of the block without a model.  **`CkD`**: what they have found at a model.
**`ckRun`**: both together make con-leche's `checkBlock` accept, with the rows of the generated types.
-/
namespace ConPanqueque.Lift.Front
open ConPanqueque.Lift
open ConLeche ConLeche.Model
open NM.Blk
open ConLeche.Semantics (BlockRun)
open ConLeche.Verify (StoredFacts)

/-- The block at its checks. -/
abbrev ckP (B : BlE) (ns : List Nat) (cv : List Expr) (s0 : Level) : BlockShape := (B.shc ns cv).withSort s0
/-- The environment with the formers. -/
def ckI (env : Env) (B : BlE) (ns : List Nat) (cv : List Expr) (s0 : Level) : Env := env.pushDelta (blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0))) []
/-- The environment with the constructors. -/
def ckC (env : Env) (B : BlE) (ns : List Nat) (cv : List Expr) (s0 : Level) : Env := env.pushDelta (blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) ++ blockCtors (ckP B ns cv s0)) []
/-- What the walk finds. -/
def ckF (env : Env) (B : BlE) (ns : List Nat) (cv : List Expr) (s0 : Level) : Name → Option ConstantInfo := (mkFEnv (ckI env B ns cv s0)).find?
/-- The telescope with the constructors. -/
def ckE (B : BlE) : List QE := B.tes ++ coE B (gpo B.gm B.cts.length B.tys.length)

/-- **Without a model.** -/
structure CkS (env : Env) (B : BlE) (ns : List Nat) (cv tv : List Expr) (s0 : Level) (cls : List Nat) (Ms : List TargetMajor) (n : Nat) (Er : Nat → Expr) : Prop where
  nt0 : 0 < B.tys.length
  eT : ∀ t ∈ B.tys, t.lps = B.lps
  eC : ∀ c ∈ B.cts, c.lps = B.lps
  ndN : B.names.Nodup
  ndC : B.cnm.Nodup
  bt : boolTrueName ∉ B.names
  bf : boolFalseName ∉ B.names
  frT : ∀ i, i < B.tys.length → env.find? (B.tv i).name = none
  frC : ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, env.find? (B.ctv j).1.name = none
  op : ∃ R, openPisAtFvars B.np (cvZ cv 0) 0 = some (tv, R)
  ins : ∀ i, i < B.tys.length → (instPisWith tv (cvZ cv i)).isSome = true
  nwC : ∀ j ∈ allcN B.gm B.cts.length B.tys.length, ∀ e ∈ B.tes, e.nm ≠ (B.ctv j).1.name
  nwR : ∀ r, r < B.rcs.length → ∀ e ∈ ckE B, e.nm ≠ (B.rcD r).nm
  ndR : ((List.range B.rcs.length).map fun r => (B.rcD r).nm).Nodup
  cvR : ∀ r, r < B.rcs.length → CvS env (B.rcD r).nm (B.rcD r).lps (B.rcD r).ty
  rcR : ∀ r, r < B.rcs.length → RcC (B.rcD r).lps (Er r) ∧ (B.rcD r).rp = n ∧ ∀ a ∈ B.lps, a ∈ (B.rcD r).lps
  kk : ∀ r, r < B.rcs.length → ((ckP B ns cv s0).noRules = true → (B.rcD r).rules = []) ∧ (B.rcD r).k = recKExpected (ckP B ns cv s0) (Ms.getD (cls.getD r 0) default)
  clb : ∀ r, r < B.rcs.length → cls.getD r 0 < Ms.length
  flg : blockFlagsCheck (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) Ms (fun n => (env.findTable? n).isSome) = .ok ()
  tbs : ∀ i, i < B.tys.length → ((ckP B ns cv s0).flagsAt i).hasProjections = false ∨ ∀ c, (B.mbr ns i (cvZ cv i)).structCtor? = some c → (structProjBodies (B.tv i).name B.np c.2 c.1.type).isSome = true
  pin : targetRecPins (m := CheckM) (ckP B ns cv s0) B.block = .ok ()

universe w
section
variable (V : Type w) [ConLeche.SetTheory V]

/-- **At the model `M`.** -/
structure CkD (env : Env) (M : Name → List Nat → V) (B : BlE) (ns : List Nat) (cv tv : List Expr) (s0 : Level) (sl0 sl : List ClassSlot) (cls : List Nat) (Ms : List TargetMajor) (st0 st : NestState) (fl : Bool) (n : Nat) (Er : Nat → Expr) (Rl : Nat → Nat → Expr) : Prop where
  red : ∀ u, reduceMembers (semOps V env M u) env (B.shp ns).nP (B.shp ns).members = .ok (B.shc ns cv).members
  res : ∀ env' : Env, (∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) → ∀ i, i < B.tys.length → (cvZ cv i).constsResolve env' = true
  inds : ∀ u r, checkBlockInds (semOps V env M u) env (B.shc ns cv) r = .ok (consBlockInds (ckP B ns cv s0) r (B.tys.map (·.cv)) 0 env, ckP B ns cv s0)
  cts : ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, CtOk env M B.tes B ns cv (Level.isEquiv s0 .zero) s0 i j
  clr : ∀ (fe : FEnv) ps, fe.find? = ckF env B ns cv s0 → Stg (qC B.tes) (qT B.tes) env fe.env ps → EnvX env fe.env → StoredFacts fe.env → (∀ n, env.find? n = none → fe.find? n ≠ none → n ∈ B.names) →
    checkBlockClasses (semOps V env M s0) fe (ckP B ns cv s0) tv = .ok (⟨sl0, cls⟩, Ms)
  pos : PvK env M B ns cv B.tes s0 (ckF env B ns cv s0) st0 fl
  sds : ∀ env' ps, Stg (qC B.tes) (qT B.tes) env env' ps → EnvX env env' → StoredFacts env' →
    nestSeeds (semOps V env M s0) env' (B.nctx ns cv tv s0 (ckF env B ns cv s0)) (classSeeds (B.nctx ns cv tv s0 (ckF env B ns cv s0)) (B.hls tv cv) Ms) st0 = .ok st
  bnd : (ckP B ns cv s0).boundedProp = true → ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, CtOk env M B.tes B ns cv false s0 i j
  idx : ∀ i, i < B.tys.length → IxOk env M B.tes B ns cv s0 i
  cvQ : ∀ r, r < B.rcs.length → CvQ env M (qC (ckE B)) (qT (ckE B)) (B.rcD r).lps (B.rcD r).ty
  gen : ∀ env', Stg (qC (ckE B)) (qT (ckE B)) env env' B.lps → EnvX env env' → (∀ r, r < B.rcs.length → env'.find? (B.rcD r).nm = none) → (∀ M ∈ Ms, M.pfvs = tv) →
    (∀ (i c : Nat) K ihs, sl[i]? = some (.minor c K ihs) → LnEnv env' K (Ms.getD c default).ctors) →
    genRecCheck (semOps V env M s0) (mkFEnv env') (ckP B ns cv s0) (nsB B fl B.rcs.length) tv st.ctorNfs.toList ⟨sl0, cls⟩ Ms B.block = .ok (outL B tv st.ctorNfs.toList Ms cls Er Rl) ∧ ∀ r, r < B.rcs.length → TyLane (semOps V env M s0) env' tv.length n (Er r)
  stm : ∀ r, r < B.rcs.length → StmR env M (qC (ckE B ++ rcE B Er B.rcs.length)) (qT (ckE B ++ rcE B Er B.rcs.length)) (ckP B ns cv s0).noRules (B.rcD r) (Ms.getD (cls.getD r 0) default) (Er r) (Rl r)
end

/-! ### The lists of the constants -/
section
variable {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level} {P : BlockShape}

theorem fmL_mem (hP : P = ckP B ns cv s0) (ir : Bool) {ci : ConstantInfo} : ci ∈ blockFormers P ir ↔ ∃ i, i < B.tys.length ∧ ci = iT B P ir i := by
  unfold blockFormers
  rw [decl_eq hP]
  constructor
  · intro h
    obtain ⟨⟨c, i⟩, h1, rfl⟩ := List.mem_map.1 h
    obtain ⟨h2, h3⟩ := List.mem_zipIdx' h1
    have hi : i < B.tys.length := by simpa using h2
    refine ⟨i, hi, ?_⟩
    rw [h3]; unfold iT; rw [B.tv_at hi]; simp
  · rintro ⟨i, hi, rfl⟩
    refine List.mem_map.2 ⟨(B.tys[i].cv, i), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
    · unfold iT; rw [B.tv_at hi]

theorem fmL_names (hP : P = ckP B ns cv s0) (ir : Bool) : (blockFormers P ir).map (·.name) = B.names := by
  unfold blockFormers BlE.names
  rw [decl_eq hP]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_zipIdx]; rfl

theorem ctL_mem (hP : P = ckP B ns cv s0) {ci : ConstantInfo} : ci ∈ blockCtors P ↔ ∃ t j, t < B.tys.length ∧ j ∈ B.grp t ∧ ci = iC B t j := by
  unfold blockCtors BlockShape.ctorGroups
  have e : P.members = (List.range B.tys.length).map fun i => B.mbr ns i (cvZ cv i) := by rw [hP]; rfl
  have en : P.nP = B.np := by rw [hP]; rfl
  rw [e, en, List.map_map, List.mem_flatMap]
  constructor
  · rintro ⟨g, h1, h2⟩
    obtain ⟨t, h3, rfl⟩ := List.mem_map.1 h1
    obtain ⟨c, h4, rfl⟩ := List.mem_map.1 h2
    obtain ⟨j, h5, rfl⟩ := List.mem_map.1 (show c ∈ (B.grp t).map B.ctv from h4)
    exact ⟨t, j, List.mem_range.1 h3, h5, rfl⟩
  · rintro ⟨t, j, h1, h2, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨t, List.mem_range.2 h1, rfl⟩, List.mem_map.2 ⟨B.ctv j, List.mem_map_of_mem (f := B.ctv) h2, rfl⟩⟩

theorem ctL_names (hP : P = ckP B ns cv s0) : (blockCtors P).map (·.name) = B.cnm := by
  unfold blockCtors BlockShape.ctorGroups BlE.cnm allcN
  have e : P.members = (List.range B.tys.length).map fun i => B.mbr ns i (cvZ cv i) := by rw [hP]; rfl
  rw [e, List.map_map, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine flatMap_cg fun i hi => ?_
  have hi := List.mem_range.1 hi
  rw [List.map_map]
  show List.map _ ((B.grp i).map B.ctv) = _
  rw [BlE.grp_eq hi, List.map_map]; rfl

/-- **The tables exist.** -/
theorem tabs_some (p : BlockShape) : ∀ (l : List MemberShape) (i : Nat), (∀ j ms, l[j]? = some ms → (p.flagsAt (i + j)).hasProjections = true → ∀ c, ms.structCtor? = some c → (structProjBodies ms.declared.name p.nP c.2 c.1.type).isSome = true) →
    ∃ Q, blockTables p (projMembersFrom p i l) = some Q
  | [], _, _ => ⟨[], rfl⟩
  | ms :: l, i, h => by
    obtain ⟨Q, hQ⟩ := tabs_some p l (i + 1) fun j m h1 h2 => h (j + 1) m h1 (by rw [show i + (j + 1) = i + 1 + j by omega]; exact h2)
    unfold projMembersFrom
    split
    · rename_i hc
      cases hs : ms.structCtor? with
      | none => rw [blockTables_cons_none hs]; exact ⟨Q, hQ⟩
      | some c =>
        obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.1 (h 0 ms rfl hc c hs)
        unfold blockTables; rw [hs]; dsimp only; rw [hb, hQ]; exact ⟨_, rfl⟩
    · exact ⟨Q, hQ⟩
end

theorem mkF_eq (env : Env) : (mkFEnv env).find? = env.find? := funext fun n => ConLeche.mkFEnv_find? env n

section
variable {V : Type w} [ConLeche.SetTheory V]
variable {env : Env} {B : BlE} {ns : List Nat} {cv tv : List Expr} {s0 : Level} {cls : List Nat} {Ms : List TargetMajor} {n : Nat} {Er : Nat → Expr}

/-! ### The environments of the stages -/

theorem CkS.ndI (S : CkS env B ns cv tv s0 cls Ms n Er) : ((blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0))).map (·.name)).Nodup := by rw [fmL_names rfl]; exact S.ndN

theorem CkS.frI (S : CkS env B ns cv tv s0 cls Ms n Er) : ∀ ci ∈ blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)), env.find? ci.name = none := fun ci h => by
  obtain ⟨i, hi, rfl⟩ := (fmL_mem rfl _).1 h; exact S.frT i hi

theorem tes_mem {e : QE} (h : e ∈ B.tes) : ∃ i, i < B.tys.length ∧ e = ⟨(B.tv i).name, (B.tv i).type, B.lps.map .param⟩ := by
  obtain ⟨t, h1, rfl⟩ := List.mem_map.1 h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  exact ⟨i, hi, by rw [B.tv_at hi]; rfl⟩

theorem coE_mem {e : QE} {k : Nat} (h : e ∈ coE B k) : ∃ t j, t < B.tys.length ∧ j ∈ B.grp t ∧ e = ⟨(B.ctv j).1.name, (B.ctv j).1.type, B.lps.map .param⟩ := by
  obtain ⟨j, h1, rfl⟩ := List.mem_map.1 h
  obtain ⟨t, h2, h3⟩ := List.mem_flatMap.1 (List.mem_of_mem_take h1)
  have ht := List.mem_range.1 h2
  exact ⟨t, j, ht, by rw [BlE.grp_eq ht]; exact h3, rfl⟩

theorem CkS.lpT (S : CkS env B ns cv tv s0 cls Ms n Er) {i : Nat} (hi : i < B.tys.length) : (B.tv i).levelParams = B.lps := by rw [B.tv_at hi]; exact S.eT _ (List.getElem_mem hi)

theorem CkS.lpC (S : CkS env B ns cv tv s0 cls Ms n Er) {t j : Nat} (ht : t < B.tys.length) (hj : j ∈ B.grp t) : (B.ctv j).1.levelParams = B.lps := by
  have hj : j < B.cts.length := gpu_mlt (by rw [← BlE.grp_eq ht]; exact hj)
  rw [BlE.ctv_at hj]; exact S.eC _ (List.getElem_mem hj)

theorem CkS.stI (S : CkS env B ns cv tv s0 cls Ms n Er) : Stg (qC B.tes) (qT B.tes) env (ckI env B ns cv s0) B.lps := by
  refine push_stg S.ndI S.frI (fun e he => ?_) fun e he => ?_
  · obtain ⟨i, hi, rfl⟩ := tes_mem he
    exact ⟨_, (fmL_mem rfl _).2 ⟨i, hi, rfl⟩, rfl, by show _ = (B.tv i).levelParams.map _; rw [S.lpT hi], rfl⟩
  · obtain ⟨i, hi, rfl⟩ := tes_mem he; rfl

theorem CkS.xI (S : CkS env B ns cv tv s0 cls Ms n Er) : EnvX env (ckI env B ns cv s0) := push_envX S.ndI S.frI fun ci h => by
  obtain ⟨i, hi, rfl⟩ := (fmL_mem rfl _).1 h; exact .inl ⟨_, _, rfl⟩

theorem CkS.ndCt (S : CkS env B ns cv tv s0 cls Ms n Er) : ((blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) ++ blockCtors (ckP B ns cv s0)).map (·.name)).Nodup := by
  rw [List.map_append, fmL_names rfl, ctL_names rfl]
  refine List.nodup_append.2 ⟨S.ndN, S.ndC, fun a ha b hb e => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  exact S.nwC j hj _ (List.mem_map_of_mem ht) e

theorem CkS.frCt (S : CkS env B ns cv tv s0 cls Ms n Er) : ∀ ci ∈ blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) ++ blockCtors (ckP B ns cv s0), env.find? ci.name = none := fun ci h => by
  rcases List.mem_append.1 h with h | h
  · exact S.frI ci h
  · obtain ⟨t, j, ht, hj, rfl⟩ := (ctL_mem rfl).1 h; exact S.frC t ht j hj

theorem CkS.hC (S : CkS env B ns cv tv s0 cls Ms n Er) {L : List ConstantInfo} : ∀ e ∈ ckE B, ∃ ci ∈ blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) ++ blockCtors (ckP B ns cv s0) ++ L, ci.name = e.nm ∧ e.ls = ci.toConstantVal.levelParams.map .param ∧ ci.toConstantVal.type = e.ty := fun e he => by
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, hi, rfl⟩ := tes_mem he
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ ((fmL_mem rfl _).2 ⟨i, hi, rfl⟩)), rfl, by show _ = (B.tv i).levelParams.map _; rw [S.lpT hi], rfl⟩
  · obtain ⟨t, j, ht, hj, rfl⟩ := coE_mem he
    exact ⟨_, List.mem_append_left _ (List.mem_append_right _ ((ctL_mem rfl).2 ⟨t, j, ht, hj, rfl⟩)), rfl, by show _ = (B.ctv j).1.levelParams.map _; rw [S.lpC ht hj], rfl⟩

theorem CkS.lvC : ∀ e ∈ ckE B, e.ls = B.lps.map .param := fun e he => by
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, hi, rfl⟩ := tes_mem he; rfl
  · obtain ⟨t, j, ht, hj, rfl⟩ := coE_mem he; rfl

theorem CkS.stC (S : CkS env B ns cv tv s0 cls Ms n Er) : Stg (qC (ckE B)) (qT (ckE B)) env (ckC env B ns cv s0) B.lps :=
  push_stg S.ndCt S.frCt (fun e he => by have := S.hC (L := []) e he; rwa [List.append_nil] at this) CkS.lvC

theorem CkS.xC (S : CkS env B ns cv tv s0 cls Ms n Er) : EnvX env (ckC env B ns cv s0) := push_envX S.ndCt S.frCt fun ci h => by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, hi, rfl⟩ := (fmL_mem rfl _).1 h; exact .inl ⟨_, _, rfl⟩
  · obtain ⟨t, j, ht, hj, rfl⟩ := (ctL_mem rfl).1 h; exact .inr ⟨_, _, _, _, rfl⟩

/-- A recursor's name is new there. -/
theorem CkS.nR (S : CkS env B ns cv tv s0 cls Ms n Er) {r : Nat} (hr : r < B.rcs.length) : (ckC env B ns cv s0).find? (B.rcD r).nm = none := by
  unfold ckC
  rw [NM.L2.push_old]
  · exact (S.cvR r hr).fresh
  · rw [List.map_append, fmL_names rfl, ctL_names rfl]
    intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨t, ht, e⟩ := List.mem_map.1 h
      exact S.nwR r hr _ (List.mem_append_left _ (List.mem_map_of_mem ht)) e
    · obtain ⟨j, hj, e⟩ := List.mem_map.1 h
      refine S.nwR r hr ⟨(B.ctv j).1.name, (B.ctv j).1.type, B.lps.map .param⟩ (List.mem_append_right _ (List.mem_map.2 ⟨j, ?_, rfl⟩)) e
      have : (allcN B.gm B.cts.length B.tys.length).length = gpo B.gm B.cts.length B.tys.length := allcN_len _
      rw [← this, List.take_length]; exact hj

theorem CkS.oldC (S : CkS env B ns cv tv s0 cls Ms n Er) {k : Name} {ci : ConstantInfo} (h : (ckI env B ns cv s0).find? k = some ci) : (ckC env B ns cv s0).find? k = some ci := by
  have e : ckC env B ns cv s0 = (ckI env B ns cv s0).pushDelta (blockCtors (ckP B ns cv s0)) [] := (push_push _ _ _).symm
  rw [e]
  refine NM.L2.EnvLe.push (fun c hc => ?_) k ci h
  unfold ckI
  have hc' : c.name ∈ B.cnm := by rw [← ctL_names (P := ckP B ns cv s0) rfl]; exact List.mem_map_of_mem hc
  rw [NM.L2.push_old]
  · obtain ⟨t, j, ht, hj, rfl⟩ := (ctL_mem rfl).1 hc; exact S.frC t ht j hj
  · rw [fmL_names rfl]
    intro q
    obtain ⟨j, hj, e⟩ := List.mem_map.1 hc'
    obtain ⟨t, ht, e'⟩ := List.mem_map.1 q
    exact S.nwC j hj _ (List.mem_map_of_mem ht) (e'.trans e.symm)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.tabs_some
#print axioms ConPanqueque.Lift.Front.CkS.nR
#print axioms ConPanqueque.Lift.Front.CkS.oldC
