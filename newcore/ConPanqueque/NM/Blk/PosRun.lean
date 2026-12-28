import ConPanqueque.NM.Blk.Ctors

/-!
# The positivity walk, from its answers

The cases of `nestPos`, `nestCont`, `nestFrame`, `nestCtors` as equations from what the program finds: one lemma per
exit.  Lists that the program builds from the front (`nestFields`, `nestCtors`, the frame's group) have a lemma for one
more element at the end.
-/

namespace NM.Blk
open ConLeche ConLeche.Model ConLeche.Semantics ConLeche.Verify

/-! ### Lists -/

/-- The mates of `C` among `l`. -/
def mates (C : Name) (l : List Name) : List Name := l.eraseDups.filter (· != C)

theorem mates_snoc (C : Name) (l : List Name) (a : Name) : mates C (l ++ [a]) = if a ∈ C :: mates C l then mates C l else mates C l ++ [a] := by
  unfold mates
  have hm : a ∈ l.eraseDups.filter (· != C) ↔ a ∈ l ∧ a ≠ C := by rw [List.mem_filter, List.mem_eraseDups]; simp
  rw [List.eraseDups_append, List.filter_append]
  by_cases h1 : a ∈ l
  · have e : [a].removeAll l = [] := by simp [List.removeAll, h1]
    rw [e, show ([] : List Name).eraseDups = [] from rfl, List.filter_nil, List.append_nil, ite_eq_left]
    by_cases h2 : a = C
    · exact h2 ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hm.2 ⟨h1, h2⟩)
  · have e : [a].removeAll l = [a] := by simp [List.removeAll, h1]
    have e2 : [a].eraseDups = [a] := by rw [List.eraseDups_cons]; rfl
    rw [e, e2]
    by_cases h2 : a = C
    · rw [ite_eq_left (h2 ▸ List.mem_cons_self)]; simp [h2]
    · rw [ite_eq_right]
      · simp [h2]
      · rw [List.mem_cons, not_or]; exact ⟨h2, fun h => h1 (hm.1 h).1⟩

/-- Variables below `n` are all that a replacement sees. -/
theorem replaceFVars_congr {f g : Nat → Option Expr} {n : Nat} (h : ∀ i, i < n → f i = g i) : ∀ {e : Expr}, e.fvarRange ≤ n → e.replaceFVars f = e.replaceFVars g := by
  intro e
  induction e with
  | fvar i T => intro q; simp only [Expr.fvarRange] at q; simp only [Expr.replaceFVars]; rw [h i (by omega)]
  | bvar | sort | lit | const => intro _; rfl
  | app a b h1 h2 | lam a b h1 h2 | forallE a b h1 h2 => intro q; simp only [Expr.fvarRange] at q; simp only [Expr.replaceFVars]; rw [h1 (by omega), h2 (by omega)]
  | letE a b c h1 h2 h3 => intro q; simp only [Expr.fvarRange] at q; simp only [Expr.replaceFVars]; rw [h1 (by omega), h2 (by omega), h3 (by omega)]
  | proj S i e h1 => intro q; simp only [Expr.fvarRange] at q; simp only [Expr.replaceFVars]; rw [h1 q]

/-! ### The head normal form's cases -/

section
variable {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx} {f : Nat} {prog : List NestHole} {dep kb : Nat} {e w : Expr} {st st' : NestState}

theorem pos_ord (h : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) : nestPos ops env ctx (f + 1) prog dep kb e st = .ok (.ordinary, e, st) := by
  rw [nestPos]; simp only [nestWhnf, h, Bool.false_eq_true, ite_false]
  simp only [bind, Except.bind, pure, Except.pure, h, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]

/-- The walk of a head normal form that mentions the block. -/
theorem pos_whnf (h : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true) (hw : ops.whnf env dep e = .ok w) (h2 : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
    nestPos ops env ctx (f + 1) prog dep kb e st = .ok (.ordinary, w, st) := by
  rw [nestPos]; simp only [nestWhnf, h, ite_true, hw]
  simp only [bind, Except.bind, pure, Except.pure, h2, Bool.not_false, ite_true]

theorem pos_pi {a b nb : Expr} {k : NestFieldKind} (h : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true) (hw : ops.whnf env dep e = .ok (.forallE a b)) (h2 : (Expr.forallE a b).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
    (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) (hr : nestPos ops env ctx f prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) st = .ok (k, nb, st')) :
    nestPos ops env ctx (f + 1) prog dep kb e st = .ok (k, .forallE a (nb.abstract1 dep), st') := by
  rw [nestPos]; simp only [nestWhnf, h, ite_true, hw]
  simp only [bind, Except.bind, pure, Except.pure, h2, Bool.not_true, Bool.false_eq_true, ite_false, ha, hr]

theorem pos_hole {i : Nat} {T : Expr} {hh : NestHole} (h : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true) (hw : ops.whnf env dep e = .ok w) (h2 : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true) (hp : ∀ a b, w ≠ .forallE a b)
    (hf : w.getAppFn = .fvar i T) (hi : nestHoleAt ctx prog i = some hh) (ha : ∀ a ∈ w.getAppArgs, a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) (hn : w.getAppArgs.length = hh.nIdx) :
    nestPos ops env ctx (f + 1) prog dep kb e st = .ok (if i < ctx.hiAt 0 then (if kb = 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP)) else .inProgress, w, st) := by
  have ha' : w.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) = true := List.all_eq_true.2 fun a q => by rw [ha a q]; rfl
  rw [nestPos]; simp only [nestWhnf, h, ite_true, hw]
  simp only [bind, Except.bind, pure, Except.pure, h2, Bool.not_true, Bool.false_eq_true, ite_false]
  cases w with
  | forallE a b => exact absurd rfl (hp a b)
  | _ => simp only [hf, hi, ha', hn, beq_self_eq_true, Bool.and_self, ite_true, beq_iff_eq]

theorem pos_cont {n : Name} {us : List Level} {k : NestFieldKind} (h : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true) (hw : ops.whnf env dep e = .ok w) (h2 : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true) (hp : ∀ a b, w ≠ .forallE a b)
    (hf : w.getAppFn = .const n us) (hn : n ∉ ctx.names) (hr : nestCont ctx ops env (nestPos ops env ctx f) prog kb n us w.getAppArgs st = .ok (k, st')) :
    nestPos ops env ctx (f + 1) prog dep kb e st = .ok (k, w, st') := by
  have hn' : ctx.names.contains n = false := by rw [← Bool.not_eq_true, List.contains_iff_mem]; exact hn
  rw [nestPos]; simp only [nestWhnf, h, ite_true, hw]
  simp only [bind, Except.bind, pure, Except.pure, h2, Bool.not_true, Bool.false_eq_true, ite_false]
  cases w with
  | forallE a b => exact absurd rfl (hp a b)
  | _ => simp only [hf, hn', Bool.false_eq_true, ite_false, hr]
end

/-! ### The fields -/

section
variable {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {base : Nat} {err : CheckError}

/-- **The fields walked one after the other**: the variables, the kinds, the normal forms. -/
def FldR (rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)) (prog : List NestHole) (base : Nat) : List Expr → Nat → NestState → List NestFieldKind → List Expr → NestState → Prop
  | [], _, st, ks, nds, st' => ks = [] ∧ nds = [] ∧ st' = st
  | v :: vs, j, st, ks, nds, st' => ∃ k nd st1 ks' nds', ks = k :: ks' ∧ nds = nd :: nds' ∧ rec prog (base + j) 0 v.fvarTypeD st = .ok (k, nd, st1) ∧ FldR rec prog base vs (j + 1) st1 ks' nds' st'

theorem FldR.snoc {v nd : Expr} {k : NestFieldKind} {st2 : NestState} : ∀ {vs : List Expr} {j : Nat} {st st1 : NestState} {ks : List NestFieldKind} {nds : List Expr}, FldR rec prog base vs j st ks nds st1 →
    rec prog (base + (j + vs.length)) 0 v.fvarTypeD st1 = .ok (k, nd, st2) → FldR rec prog base (vs ++ [v]) j st (ks ++ [k]) (nds ++ [nd]) st2
  | [], j, st, st1, ks, nds, ⟨h1, h2, h3⟩, h => by subst h1 h2 h3; exact ⟨k, nd, st2, [], [], rfl, rfl, h, rfl, rfl, rfl⟩
  | u :: vs, j, st, st1, ks, nds, ⟨k', nd', st', ks', nds', h1, h2, h3, h4⟩, h => by
    subst h1 h2
    exact ⟨k', nd', st', _, _, rfl, rfl, h3, h4.snoc (by rw [show j + 1 + vs.length = j + (vs.length + 1) by omega]; exact h)⟩

theorem fields_ok : ∀ {n j : Nat} {cur r : Expr} {vs : List Expr} {st st' : NestState} {ks : List NestFieldKind} {nds : List Expr}, openPisAtFvars n cur (base + j) = some (vs, r) → FldR rec prog base vs j st ks nds st' →
    nestFields rec prog base err n j cur st = .ok (ks, nds, r, st')
  | 0, j, cur, r, vs, st, st', ks, nds, ho, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | n + 1, j, cur, r, vs, st, st', ks, nds, ho, h => by
    cases cur with
    | forallE a b =>
      simp only [openPisAtFvars] at ho
      split at ho
      · rename_i vs' r' h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        obtain ⟨k, nd, st1, ks', nds', rfl, rfl, h3, h4⟩ := h
        have h3 : rec prog (base + j) 0 a st = .ok (k, nd, st1) := h3
        rw [nestFields]
        simp only [bind, Except.bind, pure, Except.pure, h3]
        rw [fields_ok (by rw [← Nat.add_assoc]; exact h1) h4]
      · exact nomatch ho
    | _ => simp only [openPisAtFvars, reduceCtorEq] at ho
end

/-! ### The constructors of a frame -/

section
variable {ctx : NestCtx} {ops : CheckerOps CheckM} {env : Env} {rec : Expr → List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {hi : Nat}
  {us : List Level} {ds : List Expr} {names : List Name} {holes : List Expr}

/-- **One constructor walked.** -/
structure CtR (ctx : NestCtx) (ops : CheckerOps CheckM) (env : Env) (rec : Expr → List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)) (prog : List NestHole) (hi : Nat)
    (us : List Level) (ds : List Expr) (names : List Name) (holes : List Expr) (cv : ConstantVal) (nF : Nat) (st : NestState) (ks : List NestFieldKind) (cl : Expr) (st' : NestState) : Prop where
  nd : Name.nodup cv.levelParams = true
  ex : ∃ crest ty u vs cur nds st1, nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us) = some crest ∧ ops.inferType env hi crest = .ok ty ∧ ops.ensureSort env hi ty = .ok u ∧
    openPisAtFvars nF crest hi = some (vs, cur) ∧ FldR (rec crest) prog hi vs 0 st ks nds st1 ∧ cl = closeTelescope nds hi cur ∧
    (∀ i, i < nF → ks.getD i .ordinary ≠ .ordinary → structUsedLater cl 0 i = false) ∧ nestResHead cur = true ∧ (∀ a ∈ cur.getAppArgs, a.nestOcc ctx.names ctx.nP hi = false) ∧
    st' = { st1 with ctorNfs := st1.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur) }

theorem CtR.run {cv : ConstantVal} {nF : Nat} {st st1 st2 : NestState} {ks : List NestFieldKind} {cl : Expr} {cs : List (ConstantVal × Nat)} {os : List (List NestFieldKind × Expr)} (h : CtR ctx ops env rec prog hi us ds names holes cv nF st ks cl st1)
    (hr : nestCtors ctx ops env rec prog hi us ds names holes cs st1 = .ok (os, st2)) : nestCtors ctx ops env rec prog hi us ds names holes ((cv, nF) :: cs) st = .ok ((ks, cl) :: os, st2) := by
  obtain ⟨h0, crest, ty, u, vs, cur, nds, st1', h1, h2, h3, h4, h5, rfl, h6, h7, h8, rfl⟩ := h
  have hf := fun err => fields_ok (err := err) (j := 0) (by rw [Nat.add_zero]; exact h4) h5
  have h6' : (List.range nF).any (fun i => ks.getD i .ordinary != .ordinary && structUsedLater (closeTelescope nds hi cur) 0 i) = false := by
    rw [List.any_eq_false]
    intro i q
    by_cases c : ks.getD i .ordinary = .ordinary
    · rw [c]; simp
    · rw [h6 i (List.mem_range.1 q) c]; simp
  have h8' : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true := List.all_eq_true.2 fun a q => by rw [h8 a q]; rfl
  rw [nestCtors]
  simp only [h0, ite_true, unwrapOr, h1, bind, Except.bind, pure, Except.pure, h2, h3, hf, h6', Bool.false_eq_true, ite_false, h7, h8', Bool.and_self, hr]

/-- **The constructors walked one after the other.** -/
def CtsR (ctx : NestCtx) (ops : CheckerOps CheckM) (env : Env) (rec : Expr → List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)) (prog : List NestHole) (hi : Nat)
    (us : List Level) (ds : List Expr) (names : List Name) (holes : List Expr) : List (ConstantVal × Nat) → NestState → List (List NestFieldKind × Expr) → NestState → Prop
  | [], st, os, st' => os = [] ∧ st' = st
  | c :: cs, st, os, st' => ∃ ks cl st1 os', os = (ks, cl) :: os' ∧ CtR ctx ops env rec prog hi us ds names holes c.1 c.2 st ks cl st1 ∧ CtsR ctx ops env rec prog hi us ds names holes cs st1 os' st'

theorem CtsR.snoc {c : ConstantVal × Nat} {ks : List NestFieldKind} {cl : Expr} {st2 : NestState} : ∀ {cs : List (ConstantVal × Nat)} {st st1 : NestState} {os : List (List NestFieldKind × Expr)}, CtsR ctx ops env rec prog hi us ds names holes cs st os st1 →
    CtR ctx ops env rec prog hi us ds names holes c.1 c.2 st1 ks cl st2 → CtsR ctx ops env rec prog hi us ds names holes (cs ++ [c]) st (os ++ [(ks, cl)]) st2
  | [], st, st1, os, ⟨h1, h2⟩, h => by subst h1 h2; exact ⟨ks, cl, st2, [], rfl, h, rfl, rfl⟩
  | _ :: cs, st, st1, os, ⟨ks', cl', st', os', h1, h2, h3⟩, h => by subst h1; exact ⟨ks', cl', st', _, rfl, h2, h3.snoc h⟩

theorem CtsR.run : ∀ {cs : List (ConstantVal × Nat)} {st st' : NestState} {os : List (List NestFieldKind × Expr)}, CtsR ctx ops env rec prog hi us ds names holes cs st os st' → nestCtors ctx ops env rec prog hi us ds names holes cs st = .ok (os, st')
  | [], st, st', os, ⟨h1, h2⟩ => by subst h1 h2; rfl
  | _ :: _, st, st', os, ⟨_, _, _, _, h1, h2, h3⟩ => by subst h1; exact h2.run h3.run
end

/-! ### A frame -/

section
variable {ctx : NestCtx} {ops : CheckerOps CheckM} {env : Env}

/-- The constructors of a group. -/
theorem group_ok {nPc : Nat} : ∀ {l : List Name} {q : Name → Nat × List (ConstantVal × Nat)}, (∀ c ∈ l, nestContainer ctx c = some (q c) ∧ ((q c).2 ≠ [] → (q c).1 = nPc)) → nestGroupCtors (m := CheckM) ctx nPc l = .ok (l.flatMap fun c => (q c).2)
  | [], _, _ => rfl
  | c :: l, q, h => by
    obtain ⟨h1, h2⟩ := h c List.mem_cons_self
    have hc : ((q c).1 == nPc || (q c).2.isEmpty) = true := by
      by_cases e : (q c).2 = []
      · simp [e]
      · simp [h2 e]
    rw [nestGroupCtors]
    simp only [h1, unwrapOr, bind, Except.bind, pure, Except.pure, hc, ite_true, group_ok fun c' h' => h c' (List.mem_cons_of_mem _ h')]
    rfl

/-- The group grown by one member. -/
theorem grow_snoc {hi : Nat} {us : List Level} {ds : List Expr} {c : Name} {n : Nat} {ty : Expr} (hc : nestInstType ctx ops env hi ⟨c, us, ds⟩ = .ok (n, ty)) : ∀ {l : List Name} {g g' : List (Name × Expr)}, nestGrowGroup ctx ops env hi us ds l g = .ok g' →
    nestGrowGroup ctx ops env hi us ds (l ++ [c]) g = .ok (g' ++ [(c, ty)])
  | [], g, g', h => by
    obtain rfl : g = g' := Except.ok.inj h
    show nestGrowGroup ctx ops env hi us ds [c] g = _
    rw [nestGrowGroup]; simp only [hc, bind, Except.bind]; rfl
  | a :: l, g, g', h => by
    rw [nestGrowGroup] at h
    rw [List.cons_append, nestGrowGroup]
    cases h1 : nestInstType ctx ops env hi ⟨a, us, ds⟩ with
    | error e => rw [h1] at h; exact nomatch h
    | ok p =>
      rw [h1] at h
      exact grow_snoc hc (l := l) h

/-- The group's keys accepted, one more at the end. -/
theorem accept_snoc {us : List Level} {ds : List Expr} {c : Name} {ty : Expr} : ∀ {g : List (Name × Expr)} {ks : Array NestKey},
    nestAcceptGroup us ds (g ++ [(c, ty)]) ks = if (nestAcceptGroup us ds g ks).contains ⟨c, us, ds⟩ then nestAcceptGroup us ds g ks else (nestAcceptGroup us ds g ks).push ⟨c, us, ds⟩
  | [], _ => rfl
  | _ :: g, _ => accept_snoc (g := g)

/-- The keys of the families, one more at the end. -/
theorem keyChecks_ok {find? : Name → Option ConstantInfo} {d : Nat} {us : List Level} {ds : List Expr} : ∀ {l : List Name}, (∀ c ∈ l, familyKeyCheck ops env find? d c us ds = .ok ()) → familyKeyChecks ops env find? d us ds l = .ok ()
  | [], _ => rfl
  | c :: l, h => by
    rw [familyKeyChecks, h c List.mem_cons_self]
    exact keyChecks_ok fun c' h' => h c' (List.mem_cons_of_mem _ h')

/-- **The type of a container at a key.** -/
theorem instType_ok {hi : Nat} {c : Name} {us : List Level} {ds : List Expr} {cv : ConstantVal} {caps : IndCaps} {t ty : Expr} {s : Level} (h1 : ctx.find? c = some (.indInfo cv caps)) (h2 : us.length = cv.levelParams.length) (h3 : familyTelescope ops env cv caps = .ok t)
    (h4 : (t.stripPis ds.length).isSome = true) (h5 : instPisWith ds (t.instantiateLevelParams cv.levelParams us) = some ty) (h6 : ty.piBinders.2 = .sort s) (h7 : ∀ b ∈ ty.piBinders.1, b.nestOcc ctx.names ctx.nP hi = false) (h8 : Level.isEquiv s ctx.sort = true) :
    nestInstType ctx ops env hi ⟨c, us, ds⟩ = .ok (ty.piBinders.1.length, ty) := by
  have h7' : ty.piBinders.1.any (fun b => b.nestOcc ctx.names ctx.nP hi) = false := List.any_eq_false.2 fun b q => by rw [h7 b q]; decide
  unfold nestInstType
  simp only [h1, unwrapOr, bind, Except.bind, pure, Except.pure, h2, ite_true, h3, h4, h5, h6, h7', Bool.false_eq_true, ite_false, h8]

/-- The bound of a frame's fields. -/
theorem sorts_ok {sort : Level} {hi : Nat} : ∀ {cs : List (ConstantVal × Nat)} {os : List (List NestFieldKind × Expr)}, (∀ (k : Nat) c o, cs[k]? = some c → os[k]? = some o → ∃ xq, openPisAtFvars c.2 o.2 hi = some xq ∧ checkStructFieldSortsI ops env false false sort hi xq.1 [] c.2 = .ok ()) →
    nestFrameSorts ops env sort hi cs os = .ok ()
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => rfl
  | c :: cs, o :: os, h => by
    obtain ⟨xq, h1, h2⟩ := h 0 c o rfl rfl
    rw [nestFrameSorts]
    simp only [h1, unwrapOr, bind, Except.bind, pure, Except.pure, h2]
    exact sorts_ok fun k c o q q' => h (k + 1) c o q q'

/-- The holes of the frame of a group. -/
def frHoles (hi : Nat) (us : List Level) (ds : List Expr) (g : List (Name × Expr)) (prog : List NestHole) : List NestHole :=
  (g.mapIdx fun _ (c, ty) => ({ key := ⟨c, us, ds⟩, base := hi, nIdx := ty.piBinders.1.length } : NestHole)).reverse ++ prog

/-- The variables of the frame's holes. -/
def frVars (hi : Nat) (g : List (Name × Expr)) : List Expr := g.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty

theorem frHoles_nil {hi : Nat} {us : List Level} {ds : List Expr} {prog : List NestHole} : frHoles hi us ds [] prog = prog := rfl

theorem frHoles_snoc {hi : Nat} {us : List Level} {ds : List Expr} {prog : List NestHole} {g : List (Name × Expr)} {c : Name} {ty : Expr} :
    frHoles hi us ds (g ++ [(c, ty)]) prog = { key := ⟨c, us, ds⟩, base := hi, nIdx := ty.piBinders.1.length } :: frHoles hi us ds g prog := by
  unfold frHoles
  rw [List.mapIdx_append, List.reverse_append]; rfl

theorem frHoles_len {hi : Nat} {us : List Level} {ds : List Expr} {prog : List NestHole} {g : List (Name × Expr)} : (frHoles hi us ds g prog).length = g.length + prog.length := by
  unfold frHoles; rw [List.length_append, List.length_reverse, List.length_mapIdx]

/-- The images of the lower holes do not change. -/
theorem holeImg_low {prog : List NestHole} {i : Nat} (hi : i < ctx.hiAt prog.length) : ∀ {l : List NestHole}, nestHoleImg ctx (l ++ prog) i = nestHoleImg ctx prog i
  | [] => rfl
  | h :: l => by
    rw [List.cons_append, nestHoleImg, ite_eq_right]
    · exact holeImg_low hi
    · unfold NestCtx.hiAt at hi ⊢; rw [List.length_append]; omega

/-- **The images of the frame's holes.** -/
theorem holeImg_fr {hi : Nat} {us : List Level} {ds : List Expr} {prog : List NestHole} {g : List (Name × Expr)} {c : Name} {ty : Expr} (hd : ∀ a ∈ ds, a.fvarRange ≤ ctx.hiAt prog.length) :
    nestHoleImg ctx (frHoles hi us ds (g ++ [(c, ty)]) prog) (ctx.hiAt (g.length + prog.length)) = some (Expr.mkAppN (.const c us) (ds.map (·.replaceFVars (nestHoleImg ctx prog)))) := by
  rw [frHoles_snoc, nestHoleImg, ite_eq_left (by rw [frHoles_len])]
  dsimp only
  rw [List.map_congr_left fun a ha => replaceFVars_congr (f := nestHoleImg ctx (frHoles hi us ds g prog)) (g := nestHoleImg ctx prog) (fun i q => holeImg_low q) (hd a ha)]

theorem rootHoles_len : ctx.rootHoles.length = ctx.names.length := by unfold NestCtx.rootHoles; rw [List.length_mapIdx]

theorem holeAt_root {prog : List NestHole} {j : Nat} (hj : j < ctx.names.length) : ∃ h, nestHoleAt ctx prog (ctx.nP + j) = some h ∧ h.nIdx = ctx.nIdxs.getD j 0 := by
  unfold nestHoleAt
  rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [rootHoles_len]; exact hj)]
  unfold NestCtx.rootHoles
  rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hj]
  exact ⟨_, rfl, rfl⟩

theorem holeAt_fr {prog : List NestHole} {j : Nat} (hj : j < prog.reverse.length) : nestHoleAt ctx prog (ctx.nP + ctx.names.length + j) = some prog.reverse[j] := by
  unfold nestHoleAt
  rw [ite_eq_left (by omega), show ctx.nP + ctx.names.length + j - ctx.nP = ctx.names.length + j by omega, List.getElem?_append_right (by rw [rootHoles_len]; omega), rootHoles_len, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]

/-- **A frame.** -/
theorem frame_ok {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {hi nPc : Nat} {us : List Level} {ds : List Expr} {g : List (Name × Expr)} {st st' : NestState} {cs : List (ConstantVal × Nat)}
    {os : List (List NestFieldKind × Expr)} (h1 : familyKeyChecks ops env ctx.find? hi us ds (g.map (·.1)) = .ok ()) (h2 : nestGroupCtors (m := CheckM) ctx nPc (g.map (·.1)) = .ok cs)
    (h3 : nestCtors ctx ops env (fun _ => rec) (frHoles hi us ds g prog) (hi + g.length) us ds (g.map (·.1)) (frVars hi g) cs st = .ok (os, st')) (h4 : ctx.bound = true → nestFrameSorts ops env ctx.sort (hi + g.length) cs os = .ok ()) :
    nestFrame ctx ops env rec prog hi us ds nPc g st = .ok st' := by
  have h3' : nestCtors ctx ops env (fun _ => rec) ((g.mapIdx fun _ (c, ty) => ({ key := ⟨c, us, ds⟩, base := hi, nIdx := ty.piBinders.1.length } : NestHole)).reverse ++ prog) (hi + g.length) us ds (g.map (·.1)) (g.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty) cs st = .ok (os, st') := h3
  unfold nestFrame
  simp only [h1, h2, h3', bind, Except.bind, pure, Except.pure]
  cases c : ctx.bound with
  | false => rfl
  | true => simp only [ite_true, h4 c]

/-- **An instantiation in a new frame.** -/
theorem contNew_ok {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {kb nPc : Nat} {n : Name} {us : List Level} {ds : List Expr} {cty : Expr} {st st' : NestState} {g : List (Name × Expr)} {cl : Bool}
    (hc : ds.all (fun x => decide (x.fvarB ≤ ctx.hiAt 0)) = cl) (h1 : nestGrowGroup ctx ops env (ctx.hiAt (if cl then [] else prog).length) us ds (mates n (nestBlockOf ctx n)) [(n, cty)] = .ok g)
    (h2 : nestFrame ctx ops env rec (if cl then [] else prog) (ctx.hiAt (if cl then [] else prog).length) us ds nPc g { st with active := g.map (fun p => (⟨p.1, us, ds⟩ : NestKey)) ++ st.active } = .ok st') :
    nestContNew ctx ops env rec prog kb n us ds nPc cty st = .ok (.nested (kb != 0), { st' with active := st.active, keys := if cl then nestAcceptGroup us ds g st'.keys else st'.keys }) := by
  have h1' : nestGrowGroup ctx ops env (ctx.hiAt (if cl = true then [] else prog).length) us ds (nestFrameMates ctx n) [(n, cty)] = .ok g := h1
  unfold nestContNew nestWalkStack
  simp only [hc, h1', h2, bind, Except.bind, pure, Except.pure]

theorem contKey_hit {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {kb nPc : Nat} {n : Name} {us : List Level} {ds : List Expr} {cty : Expr} {st : NestState}
    (h1 : (⟨n, us, ds⟩ : NestKey) ∉ st.active) (h2 : ds.all (fun x => decide (x.fvarB ≤ ctx.hiAt 0)) = true) (h3 : (⟨n, us, ds⟩ : NestKey) ∈ st.keys.toList) :
    nestContKey ctx ops env rec prog kb n us ds nPc cty st = .ok (.nested (kb != 0), st) := by
  have h1' : st.active.contains ⟨n, us, ds⟩ = false := by rw [← Bool.not_eq_true, List.contains_iff_mem]; exact h1
  have h3' : st.keys.contains ⟨n, us, ds⟩ = true := Array.contains_iff_mem.2 (Array.mem_def.2 h3)
  unfold nestContKey
  simp only [h1', Bool.false_eq_true, ite_false, h2, h3', Bool.and_self, ite_true]; rfl

theorem contKey_new {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {kb nPc : Nat} {n : Name} {us : List Level} {ds : List Expr} {cty : Expr} {st : NestState}
    (h1 : (⟨n, us, ds⟩ : NestKey) ∉ st.active) (h2 : ds.all (fun x => decide (x.fvarB ≤ ctx.hiAt 0)) = true → (⟨n, us, ds⟩ : NestKey) ∉ st.keys.toList) :
    nestContKey ctx ops env rec prog kb n us ds nPc cty st = nestContNew ctx ops env rec prog kb n us ds nPc cty st := by
  have h1' : st.active.contains ⟨n, us, ds⟩ = false := by rw [← Bool.not_eq_true, List.contains_iff_mem]; exact h1
  have h3' : (ds.all (fun x => decide (x.fvarB ≤ ctx.hiAt 0)) && st.keys.contains ⟨n, us, ds⟩) = false := by
    cases c : ds.all (fun x => decide (x.fvarB ≤ ctx.hiAt 0)) with
    | false => rfl
    | true => rw [Bool.true_and, ← Bool.not_eq_true, Array.contains_iff_mem, Array.mem_def]; exact h2 c
  unfold nestContKey
  simp only [h1', h3', Bool.false_eq_true, ite_false]

/-- **The container case.** -/
theorem cont_ok {rec : List NestHole → Nat → Nat → Expr → NestState → CheckM (NestFieldKind × Expr × NestState)} {prog : List NestHole} {kb nPc : Nat} {n : Name} {us : List Level} {args : List Expr} {cs : List (ConstantVal × Nat)} {ni : Nat} {ty : Expr} {st : NestState}
    {r : NestFieldKind × NestState} (h1 : nestContainer ctx n = some (nPc, cs)) (h2 : nPc ≤ args.length) (h3 : ∀ a ∈ args.drop nPc, a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) (h4 : n ≠ quotName)
    (h5 : ∀ a ∈ args.take nPc, a.bvarB = 0 ∧ a.fvarB ≤ ctx.hiAt prog.length) (h6 : nestInstType ctx ops env (ctx.hiAt prog.length) ⟨n, us, args.take nPc⟩ = .ok (ni, ty)) (h7 : args.length = nPc + ni)
    (h8 : nestContKey ctx ops env rec prog kb n us (args.take nPc) nPc ty st = .ok r) : nestCont ctx ops env rec prog kb n us args st = .ok r := by
  have h3' : (args.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) = true := List.all_eq_true.2 fun a q => by rw [h3 a q]; rfl
  have h5' : (args.take nPc).all (fun x => x.bvarB == 0 && decide (x.fvarB ≤ ctx.hiAt prog.length)) = true := List.all_eq_true.2 fun a q => by rw [(h5 a q).1, decide_eq_true (h5 a q).2]; rfl
  have h2' : decide (args.length < nPc) = false := decide_eq_false (by omega)
  have h4' : (n == quotName) = false := beq_eq_false_iff_ne.2 h4
  have h7' : (args.length == nPc + ni) = true := by rw [h7]; exact beq_self_eq_true _
  unfold nestCont
  simp only [h1, unwrapOr, bind, Except.bind, pure, Except.pure, h2', h3', Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, h4', h5', ite_true, h6, h7', h8]
end
end NM.Blk
#print axioms NM.Blk.mates_snoc
#print axioms NM.Blk.pos_cont
#print axioms NM.Blk.CtsR.run
#print axioms NM.Blk.instType_ok
#print axioms NM.Blk.group_ok
#print axioms NM.Blk.frame_ok
#print axioms NM.Blk.contNew_ok
#print axioms NM.Blk.contKey_new
#print axioms NM.Blk.cont_ok
#print axioms NM.Blk.holeImg_fr
#print axioms NM.Blk.holeAt_fr
#print axioms NM.Blk.holeAt_root
