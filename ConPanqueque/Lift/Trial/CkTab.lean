import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.DirectGen

/-!
# Trial: the tables of a checked block pass

**`bodies_sc`**: the projection bodies of a constructor whose type is closed, over the parameters `ps`, and resolves, are so too.  **`tabChk_of`**: `checkStructProjTable` passes.
-/
namespace ConPanqueque.Lift.Front
open ConLeche

/-- Closed below `d`, over `ps`, and resolved. -/
def ScE (env : Env) (ps : List Name) (d : Nat) (e : Expr) : Prop := e.hasFvar = false ∧ e.allLevelParamsDefined ps = true ∧ e.constsResolve env = true ∧ e.looseBVarsBounded d = true

theorem instLift_sc {env : Env} {ps : List Name} {n : Nat} {vs : List Expr} (hv : ∀ v ∈ vs, ∀ d, ScE env ps (n + d) (v.liftLooseBVars d 0)) : ∀ (e : Expr) (d : Nat), ScE env ps (vs.length + d) e → ScE env ps (n + d) (e.instantiateLift vs d)
  | .bvar j, d, h => by
    have h4 : j < vs.length + d := by simpa [ScE, Expr.looseBVarsBounded] using h.2.2.2
    unfold Expr.instantiateLift
    by_cases c : j < d
    · rw [ite_eq_left c]; exact ⟨rfl, rfl, rfl, by simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega⟩
    · rw [ite_eq_right c, dite_eq_left (by omega)]; exact hv _ (List.getElem_mem _) d
  | .fvar _ _, d, h => by simp [ScE, Expr.hasFvar] at h
  | .sort _, d, h => h
  | .const _ _, d, h => h
  | .lit _, d, h => h
  | .app f a, d, h => by
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at h
    obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := h
    obtain ⟨c1, c2, c3, c4⟩ := instLift_sc hv f d ⟨a1, a2, a3, a4⟩
    obtain ⟨d1, d2, d3, d4⟩ := instLift_sc hv a d ⟨b1, b2, b3, b4⟩
    unfold Expr.instantiateLift
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, c1, c2, c3, c4, d1, d2, d3, d4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | .lam f a, d, h => by
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at h
    obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := h
    obtain ⟨c1, c2, c3, c4⟩ := instLift_sc hv f d ⟨a1, a2, a3, a4⟩
    obtain ⟨d1, d2, d3, d4⟩ := instLift_sc hv a (d + 1) ⟨b1, b2, b3, b4⟩
    unfold Expr.instantiateLift
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, c1, c2, c3, c4, d1, d2, d3, show (a.instantiateLift vs (d + 1)).looseBVarsBounded (n + d + 1) = true from d4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | .forallE f a, d, h => by
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at h
    obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := h
    obtain ⟨c1, c2, c3, c4⟩ := instLift_sc hv f d ⟨a1, a2, a3, a4⟩
    obtain ⟨d1, d2, d3, d4⟩ := instLift_sc hv a (d + 1) ⟨b1, b2, b3, b4⟩
    unfold Expr.instantiateLift
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, c1, c2, c3, c4, d1, d2, d3, show (a.instantiateLift vs (d + 1)).looseBVarsBounded (n + d + 1) = true from d4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | .letE f v a, d, h => by
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at h
    obtain ⟨⟨⟨a1, e1⟩, b1⟩, ⟨⟨a2, e2⟩, b2⟩, ⟨⟨a3, e3⟩, b3⟩, ⟨a4, e4⟩, b4⟩ := h
    obtain ⟨c1, c2, c3, c4⟩ := instLift_sc hv f d ⟨a1, a2, a3, a4⟩
    obtain ⟨f1, f2, f3, f4⟩ := instLift_sc hv v d ⟨e1, e2, e3, e4⟩
    obtain ⟨d1, d2, d3, d4⟩ := instLift_sc hv a (d + 1) ⟨b1, b2, b3, b4⟩
    unfold Expr.instantiateLift
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, c1, c2, c3, c4, f1, f2, f3, f4, d1, d2, d3, show (a.instantiateLift vs (d + 1)).looseBVarsBounded (n + d + 1) = true from d4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | .proj s i e, d, h => by
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3, a4⟩ := h
    obtain ⟨c1, c2, c3, c4⟩ := instLift_sc hv e d ⟨a1, a2, by first | exact a3 | exact a3.2, a4⟩
    unfold Expr.instantiateLift
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨c1, c2, by first | exact c3 | exact ⟨a3.1, c3⟩, c4⟩

theorem strip_sc {env : Env} {ps : List Name} : ∀ {n : Nat} {e : Expr} {ds : List Expr} {r : Expr} {d : Nat}, ScE env ps d e → e.stripPis n = some (ds, r) → ScE env ps (d + n) r
  | 0, e, ds, r, d, h, hs => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨-, rfl⟩ := hs; exact h
  | n + 1, .forallE f a, ds, r, d, h, hs => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hs
    obtain ⟨q, h1, h2⟩ := hs
    simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at h
    obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := h
    have := strip_sc (d := d + 1) ⟨b1, b2, b3, b4⟩ h1
    obtain rfl : q.2 = r := congrArg Prod.snd h2
    rw [show d + (n + 1) = d + 1 + n by omega]; exact this
  | _ + 1, .bvar _, _, _, _, _, hs => nomatch hs
  | _ + 1, .fvar _ _, _, _, _, _, hs => nomatch hs
  | _ + 1, .sort _, _, _, _, _, hs => nomatch hs
  | _ + 1, .const _ _, _, _, _, _, hs => nomatch hs
  | _ + 1, .lit _, _, _, _, _, hs => nomatch hs
  | _ + 1, .app _ _, _, _, _, _, hs => nomatch hs
  | _ + 1, .lam _ _, _, _, _, _, hs => nomatch hs
  | _ + 1, .letE _ _ _, _, _, _, _, hs => nomatch hs
  | _ + 1, .proj _ _ _, _, _, _, _, hs => nomatch hs

theorem bodiesGo_sc {env : Env} {ps : List Name} {T : Name} {n : Nat} (hT : (env.find? T).isSome = true) (hn : 0 < n) : ∀ (k i : Nat) (vs : List Expr) (r : Expr) (bs : List Expr), (∀ v ∈ vs, ∀ d, ScE env ps (n + d) (v.liftLooseBVars d 0)) → ScE env ps vs.length r →
    structProjBodiesGo T vs k i r = some bs → ∀ b ∈ bs, ScE env ps n b
  | 0, i, vs, r, bs, hv, hr, h, b, hb => by
    simp only [structProjBodiesGo, Option.some.injEq] at h; subst h; exact nomatch hb
  | k + 1, i, vs, r, bs, hv, hr, h, b, hb => by
    match r, h with
    | .forallE f a, h =>
      simp only [structProjBodiesGo, Option.map_eq_some_iff] at h
      obtain ⟨bs', h1, rfl⟩ := h
      simp only [ScE, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, Bool.or_eq_false_iff, Bool.and_eq_true] at hr
      obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := hr
      rcases List.mem_cons.1 hb with rfl | hb
      · exact instLift_sc hv f 0 ⟨a1, a2, a3, a4⟩
      · refine bodiesGo_sc hT hn k (i + 1) (structProjArgP T i :: vs) a bs' (fun v h => ?_) ⟨b1, b2, b3, b4⟩ h1 b hb
        rcases List.mem_cons.1 h with rfl | h
        · intro d
          unfold structProjArgP
          simp only [ScE, Expr.liftLooseBVars, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, ge_iff_le, Nat.zero_le, ite_true, decide_eq_true_eq, Bool.and_eq_true]
          refine ⟨trivial, trivial, ?_, by omega⟩
          first | trivial | exact hT | exact ⟨hT, trivial⟩ | exact ⟨hT, rfl⟩
        · exact hv v h
    | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h | .lam _ _, h | .letE _ _ _, h | .lit _, h | .proj _ _ _, h => exact nomatch h

/-- **The projection bodies.** -/
theorem bodies_sc {env : Env} {ps : List Name} {T : Name} (hT : (env.find? T).isSome = true) {nP nF : Nat} {ty : Expr} (h : ScE env ps 0 ty) {bs : Array Expr} (hb : structProjBodies T nP nF ty = some bs) : bs.size = nF ∧ ∀ b ∈ bs, ScE env ps (nP + 1) b := by
  refine ⟨(structProjBodies_spec hb).1, ?_⟩
  unfold structProjBodies at hb
  cases hr : ty.stripPis nP with
  | none => rw [hr] at hb; exact nomatch hb
  | some pr =>
    obtain ⟨ds, r⟩ := pr
    rw [hr] at hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨l, h1, rfl⟩ := hb
    intro b hb
    have hsr := strip_sc h hr
    refine bodiesGo_sc hT (Nat.succ_pos _) nF 0 _ r l (fun v hv d => ?_) (by rw [List.length_reverse]; unfold structProjPs; rw [List.length_map, List.length_range]; rw [Nat.zero_add] at hsr; exact hsr) h1 b (by simpa using hb)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hv)
    have := List.mem_range.1 hk
    simp only [ScE, Expr.liftLooseBVars, Expr.hasFvar, Expr.allLevelParamsDefined, Expr.constsResolve, Expr.looseBVarsBounded, ge_iff_le, Nat.zero_le, ite_true, decide_eq_true_eq]
    exact ⟨trivial, trivial, trivial, by omega⟩

/-- **The check of a table passes.** -/
theorem tabChk_of {env : Env} {t : ProjTable} {ty : Expr} (hT : (env.find? t.structName).isSome = true) (hN : env.findTable? t.structName = none) (h : ScE env t.levelParams 0 ty) (hb : structProjBodies t.structName t.numParams t.numFields ty = some t.bodies) :
    checkStructProjTable (m := CheckM) t env = .ok () := by
  obtain ⟨h1, h2⟩ := bodies_sc hT h hb
  have hall : t.bodies.all (fun b => !b.hasFvar && b.allLevelParamsDefined t.levelParams && b.constsResolve env && b.looseBVarsBounded (t.numParams + 1)) = true := by
    refine Array.all_eq_true_iff_forall_mem.mpr fun b hbm => ?_
    obtain ⟨a1, a2, a3, a4⟩ := h2 b hbm
    rw [a1, a2, a3, a4]; rfl
  unfold checkStructProjTable
  simp only [pure, Except.pure, bind, Except.bind]
  rw [ite_eq_left ⟨h1, hall⟩, ite_eq_left hT, ite_eq_left (by rw [hN]; rfl)]

theorem tabsChk_of {env : Env} : ∀ {Q : List ProjTable}, (∀ t ∈ Q, checkStructProjTable (m := CheckM) t env = .ok ()) → checkBlockTables (m := CheckM) env Q = .ok ()
  | [], _ => rfl
  | t :: Q, h => by
    unfold checkBlockTables
    rw [h t (List.mem_cons_self ..)]
    exact tabsChk_of fun t ht => h t (List.mem_cons_of_mem _ ht)
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.tabChk_of
#print axioms ConPanqueque.Lift.Front.tabsChk_of
