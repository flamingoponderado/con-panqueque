import ConPanqueque.Lift.Trial.RawD
import ConPanqueque.Lift.Trial.CkTab
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Model.Inductives.StoredRecs

/-!
# Trial: the environments of a block's stages

The environments with the formers, with the constructors, and with the generated recursors without rules are the old one with a list of constants pushed (**`envI_eq`**, **`envC_eq`**, **`envB_eq`**).
**`push_stg`**: the telescope of the queries is that of such a list.
-/
namespace ConPanqueque.Lift.Front
open ConPanqueque.Lift
open ConLeche ConLeche.Model
open NM.Blk

theorem push_push (env : Env) (L L' : List ConstantInfo) : (env.pushDelta L []).pushDelta L' [] = env.pushDelta (L ++ L') [] := by
  simp [Env.pushDelta]

section
variable {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level} {P : BlockShape} {env : Env}

theorem decl_eq (hP : P = (B.shc ns cv).withSort s0) : P.members.map (·.declared) = B.tys.map (·.cv) := by
  rw [hP]
  show List.map _ (List.map _ (List.range _)) = _
  rw [List.map_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < B.tys.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  exact B.tv_at hi

theorem envI_eq (hP : P = (B.shc ns cv).withSort s0) (ir : Bool) : consBlockInds P ir (B.tys.map (·.cv)) 0 env = env.pushDelta (blockFormers P ir) [] := by
  rw [ConLeche.consBlockInds_consts', ← decl_eq hP]; rfl

theorem envC_eq (L : List ConstantInfo) : consBlockCtors P.nP P.ctorGroups (env.pushDelta L []) = env.pushDelta (L ++ blockCtors P) [] := by
  rw [ConLeche.consBlockCtors_eq]
  unfold blockCtors Env.pushDelta
  simp

/-- The recursors without their rules. -/
def bareL (p : BlockShape) : Nat → List (ConstantVal × Nat) → List ConstantInfo
  | _, [] => []
  | m, (cv, _) :: l => .recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false [] :: bareL p (m + 1) l

theorem envB_eq : ∀ (l : List (ConstantVal × Nat)) (m : Nat) (L : List ConstantInfo), consBlockRecsBare P m l (env.pushDelta L []) = env.pushDelta (L ++ bareL P m l) []
  | [], m, L => by unfold consBlockRecsBare bareL; rw [List.append_nil]
  | (c, k) :: l, m, L => by
    unfold consBlockRecsBare bareL
    have : (⟨ConstantInfo.recInfo c (P.majorIdxAt m) (P.rulePrefixAt m) false [] :: (env.pushDelta L []).consts, (env.pushDelta L []).tables⟩ : Env) = env.pushDelta (L ++ [.recInfo c (P.majorIdxAt m) (P.rulePrefixAt m) false []]) [] := by
      simp [Env.pushDelta]
    rw [this, envB_eq l (m + 1)]; simp

theorem bareL_mem {p : BlockShape} : ∀ {l : List (ConstantVal × Nat)} {m : Nat} {c : ConstantVal}, c ∈ l.map (·.1) → ∃ a b, ConstantInfo.recInfo c a b false [] ∈ bareL p m l
  | (c', k) :: l, m, c, h => by
    unfold bareL
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, _, List.mem_cons_self ..⟩
    · obtain ⟨a, b, q⟩ := bareL_mem h; exact ⟨a, b, List.mem_cons_of_mem _ q⟩

theorem bareL_names {p : BlockShape} : ∀ (l : List (ConstantVal × Nat)) (m : Nat), (bareL p m l).map (·.name) = l.map (·.1.name)
  | [], _ => rfl
  | (c, k) :: l, m => by unfold bareL; rw [List.map_cons, List.map_cons, bareL_names l]; rfl

/-- **The queries' telescope at the pushed constants.** -/
theorem push_stg {L : List ConstantInfo} (hnd : (L.map (·.name)).Nodup) (hfr : ∀ ci ∈ L, env.find? ci.name = none) {es : List QE} {ps : List Name}
    (h : ∀ e ∈ es, ∃ ci ∈ L, ci.name = e.nm ∧ e.ls = ci.toConstantVal.levelParams.map .param ∧ ci.toConstantVal.type = e.ty) (hl : ∀ e ∈ es, e.ls = ps.map .param) : Stg (qC es) (qT es) env (env.pushDelta L []) ps := by
  refine stg_of (fun e he => ?_) hl fun n hn => ?_
  · obtain ⟨ci, h1, h2, h3, h4⟩ := h e he
    exact ⟨ci, by rw [← h2]; exact NM.L2.push_new hnd h1, h3, h4⟩
  · obtain ⟨ci, hc⟩ := Option.isSome_iff_exists.1 hn
    rw [NM.L2.EnvLe.push hfr n ci hc]; rfl

/-- The same without one list of parameters. -/
theorem push_has {L : List ConstantInfo} (hnd : (L.map (·.name)).Nodup) {es : List QE}
    (h : ∀ e ∈ es, ∃ ci ∈ L, ci.name = e.nm ∧ e.ls = ci.toConstantVal.levelParams.map .param ∧ ci.toConstantVal.type = e.ty) : QHasT (qC es) (qT es) (env.pushDelta L []) := by
  have lv : ∀ {j} (hj : j < es.length), (qC es).lv j = es[j].ls := fun {j} hj => by
    show (es.map (·.ls)).getD j [] = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have ty : ∀ {j} (hj : j < es.length), qT es j = es[j].ty := fun {j} hj => by
    unfold qT; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  refine ⟨fun q => (qC_pos q).1, fun q q' => ?_, fun {c j} q => ?_⟩
  · obtain ⟨_, e1⟩ := qC_pos q; obtain ⟨_, e2⟩ := qC_pos q'; exact e1.symm.trans e2
  · obtain ⟨hj, e⟩ := qC_pos q
    obtain ⟨ci, h1, h2, h3, h4⟩ := h _ (List.getElem_mem hj)
    exact ⟨ci, by rw [← e, ← h2]; exact NM.L2.push_new hnd h1, by rw [lv hj]; exact h3, by rw [ty hj]; exact h4⟩

theorem push_envX {L : List ConstantInfo} {Q : List ProjTable} (hnd : (L.map (·.name)).Nodup) (hfr : ∀ ci ∈ L, env.find? ci.name = none) (hk : ∀ ci ∈ L, (∃ cv caps, ci = .indInfo cv caps) ∨ ∃ cv np nf T, ci = .ctorInfo cv np nf T) : EnvX env (env.pushDelta L Q) := by
  refine ⟨fun n ci h => NM.L2.EnvLe.push hfr n ci h, fun n hn ci h => ?_⟩
  by_cases c : n ∈ L.map (·.name)
  · obtain ⟨c', h1, rfl⟩ := List.mem_map.1 c
    rw [NM.L2.push_new hnd h1] at h
    obtain rfl := Option.some.inj h; exact hk _ h1
  · rw [NM.L2.push_old c, hn] at h; exact nomatch h
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.push_stg
#print axioms ConPanqueque.Lift.Front.push_has
#print axioms ConPanqueque.Lift.Front.push_envX
#print axioms ConPanqueque.Lift.Front.envB_eq
