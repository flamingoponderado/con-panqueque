import ConPanqueque.Lift.Trial.BkJa

/-!
# Trial: the generator, the pure side

What the program computes piece by piece is what con-leche's generator builds: **`major_of`**, **`motTy_of`**, **`ih_of`**, **`minor_of`**, **`prefix_of`**, **`recTy_of`**, **`genRule_of`**.
-/

namespace ConPanqueque.Lift.Front
open ConLeche
open NM.Blk

/-- The domains and the rest of a telescope at given arguments. -/
theorem instMax_doms : ∀ {as : List Expr} {e : Expr} {ds : List Expr} {B : Expr}, instMax as e = some (ds, B) → targetPiDomsWith as e = some ds
  | [], _, _, _, h => by cases h; rfl
  | a :: as, .forallE d b, ds, B, h => by
    unfold instMax at h
    obtain ⟨⟨ds', B'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    unfold targetPiDomsWith
    rw [instMax_doms h1]; rfl

theorem mkN_app (f : Expr) : ∀ as bs : List Expr, f.mkAppN (as ++ bs) = (f.mkAppN as).mkAppN bs
  | [], _ => rfl
  | a :: as, bs => mkN_app (.app f a) as bs

theorem mkN_one (f a : Expr) : f.mkAppN [a] = .app f a := rfl

theorem instMax_inst {as : List Expr} {e : Expr} {ds : List Expr} {B : Expr} (h : instMax as e = some (ds, B)) : instPisWith as e = some B := by rw [instMax_with, h]; rfl

/-! ### The major premise and the motives -/

/-- A class's former type at its parameters. -/
def FtOk (g : ClassGen) (c : Nat) (ty : Expr) : Prop := instPisWith (g.cls.getD c default).ds (g.formerTys.getD c default) = some ty

theorem major_of {g : ClassGen} {c d : Nat} {ty r : Expr} {ifs : List Expr} (h1 : FtOk g c ty) (h2 : openPisAtFvars (g.cls.getD c default).nIdx ty d = some (ifs, r)) :
    g.major c d = some (ifs, ((Expr.const (g.cls.getD c default).ind (g.cls.getD c default).lvls).mkAppN (g.cls.getD c default).ds).mkAppN ifs) := by
  unfold ClassGen.major
  dsimp only
  rw [show instPisWith _ _ = _ from h1]
  simp only [Option.bind_eq_bind, Option.bind_some, h2, Option.pure_def, mkN_app, mkN_one]

theorem motTy_of {g : ClassGen} {c d : Nat} {ifs : List Expr} {maj : Expr} (h : g.major c d = some (ifs, maj)) :
    g.motiveTy c d = some (closeB .forallE d (ifs.map Expr.fvarTypeD) 0 (.forallE maj (.sort g.elim))) := by
  unfold ClassGen.motiveTy
  rw [h, ← close_range]; rfl

/-! ### The inductive hypotheses -/

/-- The recursive fields: place, class, telescope. -/
def recL (ks : List ClassField) (n : Nat) : List (Nat × Nat × Nat) := (List.range n).filterMap fun i => match ks.getD i .ordinary with | .recursive t tele => some (i, t, tele) | .ordinary => none

theorem recL_succ (ks : List ClassField) (n : Nat) : recL ks (n + 1) = recL ks n ++ match ks.getD n .ordinary with | .recursive t tele => [(n, t, tele)] | .ordinary => [] := by
  unfold recL
  rw [List.range_succ, List.filterMap_append]
  congr 1
  cases h : ks.getD n .ordinary <;> simp only [List.filterMap_cons, List.filterMap_nil, h]

/-- An inductive hypothesis over the head `hd`. -/
def ihT (lam : Bool) (np : Nat) (hd : Expr) (d : Nat) (f : Expr) (xs : List Expr) (leaf : Expr) : Expr :=
  closeB (if lam then .lam else .forallE) d (xs.map Expr.fvarTypeD) 0 (.app (hd.mkAppN (leaf.getAppArgs.drop np)) (f.mkAppN xs))

/-- The hypothesis of the field `f`, whose walked type is `w`, over `hd`. -/
def IhOk (lam : Bool) (np ni tele : Nat) (hd w f : Expr) (d : Nat) (r : Expr) : Prop := ∃ xs leaf, openPisAtFvars tele w d = some (xs, leaf) ∧ leaf.getAppArgs.length = np + ni ∧ r = ihT lam np hd d f xs leaf

theorem ihParts_of {g : ClassGen} {t tele d : Nat} {w leaf : Expr} {xs : List Expr} (h : openPisAtFvars tele w d = some (xs, leaf)) (hl : leaf.getAppArgs.length = (g.cls.getD t default).nPc + (g.cls.getD t default).nIdx) : g.ihParts t tele w d = some (xs, leaf.getAppArgs.drop (g.cls.getD t default).nPc) := by
  unfold ClassGen.ihParts; rw [h]
  show (if leaf.getAppArgs.length == _ then _ else _) = _
  rw [ite_eq_left (by simpa using hl)]; rfl

/-! ### A minor premise -/

theorem minor_of {g : ClassGen} {c d : Nat} {x : ClassCtor} {fvs ws ihs : List Expr} {res : Expr} (h1 : openPisAtFvars x.nF x.tyD d = some (fvs, res)) (h2 : targetPiDomsWith fvs x.tyN = some ws) (h3 : ihs.length = (recL x.kinds x.nF).length)
    (h4 : ∀ l (h : l < (recL x.kinds x.nF).length) (h' : l < ihs.length), IhOk false (g.cls.getD (recL x.kinds x.nF)[l].2.1 default).nPc (g.cls.getD (recL x.kinds x.nF)[l].2.1 default).nIdx (recL x.kinds x.nF)[l].2.2 (g.motVar (recL x.kinds x.nF)[l].2.1) (ws.getD (recL x.kinds x.nF)[l].1 default)
      (fvs.getD (recL x.kinds x.nF)[l].1 default) (d + x.nF + l) ihs[l]) :
    g.minorTy c x d = some (closeB .forallE d (fvs.map Expr.fvarTypeD ++ ihs) 0 (.app ((g.motVar c).mkAppN (res.getAppArgs.drop (g.cls.getD c default).nPc)) (((Expr.const x.cv.name (g.cls.getD c default).lvls).mkAppN (g.cls.getD c default).ds).mkAppN fvs))) := by
  unfold ClassGen.minorTy
  dsimp only
  rw [h1]
  simp only [Option.bind_eq_bind, Option.bind_some, h2]
  show Option.bind (List.mapM (m := Option) (β := Expr) _ (List.range (recL x.kinds x.nF).length)) _ = _
  rw [show List.mapM (m := Option) (β := Expr) _ (List.range (recL x.kinds x.nF).length) = some ihs from ?_]
  · simp only [Option.bind_some, Option.pure_def, mkN_app, mkN_one]
    rw [← close_range]; rfl
  · refine mapM_get (by rw [List.length_range, h3]) fun l hl hl' => ?_
    rw [List.length_range] at hl
    obtain ⟨xs, leaf, e1, e0, e2⟩ := h4 l hl hl'
    rw [List.getElem_range]
    have eg : (recL x.kinds x.nF).getD l default = (recL x.kinds x.nF)[l] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
    show Option.bind (g.ihParts ((recL x.kinds x.nF).getD l default).2.1 ((recL x.kinds x.nF).getD l default).2.2 (ws.getD ((recL x.kinds x.nF).getD l default).1 default) (d + x.nF + l)) _ = _
    rw [eg, ihParts_of e1 e0, e2]
    simp only [Option.bind_some, Option.pure_def, mkN_app, mkN_one]
    rw [close_range]
    show some (closeB _ _ _ 0 (.app ((g.motVar ((recL x.kinds x.nF).getD l default).2.1).mkAppN _) ((fvs.getD ((recL x.kinds x.nF).getD l default).1 default).mkAppN xs))) = _
    rw [eg]; rfl

/-! ### The prefix -/

theorem prefix_of {g : ClassGen} {bs : List Expr} (hl : bs.length = g.slots.length) (h : ∀ s (h : s < g.slots.length) (h' : s < bs.length), (match g.slots[s] with
    | .motive _ => g.motiveTy (motPos (g.slots.take s)).length (g.nP + s)
    | .minor c C _ => ((g.ctors.getD c []).find? (·.cv.name == C)).bind fun x => g.minorTy c x (g.nP + s)) = some bs[s]) : g.prefixBinders = some (g.params.map Expr.fvarTypeD ++ bs) := by
  unfold ClassGen.prefixBinders
  rw [show (List.range g.slots.length).mapM _ = some bs from ?_]
  · rfl
  refine mapM_get (by rw [List.length_range, hl]) fun s hs hs' => ?_
  rw [List.length_range] at hs
  have h0 := h s hs hs'
  rw [List.getElem_range]
  have eg : g.slots.getD s default = g.slots[s] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; rfl
  dsimp only
  rw [eg]
  revert h0
  cases hk : g.slots[s] with
  | minor c C ihs => exact id
  | motive k =>
    intro h0
    rw [← h0]
    dsimp only
    congr 2
    unfold motPos
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hs)]
    refine List.filter_congr fun j hj => ?_
    have hj := List.mem_range.1 hj
    rw [List.getElem?_take_of_lt hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_trans hj hs)]
    cases g.slots[j] <;> rfl

/-! ### The recursor's type and its rules -/

theorem recTy_of {g : ClassGen} {c : Nat} {ifs : List Expr} {maj : Expr} (h : g.major c g.pre.length = some (ifs, maj)) :
    classGenRecTy g c = some (closeB .forallE 0 (g.pre ++ (ifs.map Expr.fvarTypeD ++ [maj])) 0 (.app ((g.motVar c).mkAppN ifs) (.fvar (g.pre.length + ifs.length) maj))) := by
  unfold classGenRecTy
  dsimp only
  rw [h]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, mkN_app, mkN_one]
  rw [close_range, List.append_assoc]; rfl

/-- The variables of the rule prefix. -/
def pvL (g : ClassGen) (rP : Nat) : List Expr := (List.range rP).map fun i => if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)

theorem filterMapM_app {α β : Type} (f : α → Option (Option β)) : ∀ as bs : List α, (as ++ bs).filterMapM f = (as.filterMapM f).bind fun r => (bs.filterMapM f).bind fun q => some (r ++ q)
  | [], bs => by simp
  | a :: as, bs => by
    rw [List.cons_append, List.filterMapM_cons, List.filterMapM_cons]
    cases f a with
    | none => rfl
    | some o =>
      cases o <;> simp [filterMapM_app f as bs, Option.bind_assoc]

theorem filterMapM_one {α β : Type} (f : α → Option (Option β)) (a : α) : [a].filterMapM f = (f a).bind fun o => some o.toList := by
  rw [List.filterMapM_cons]
  cases f a with
  | none => rfl
  | some o => cases o <;> rfl

theorem filterMapM_rec {β : Type} (ks : List ClassField) (F : Nat → Nat → Nat → Option β) : ∀ (n : Nat) (rs : List β), rs.length = (recL ks n).length →
    (∀ l (h : l < (recL ks n).length) (h' : l < rs.length), F (recL ks n)[l].1 (recL ks n)[l].2.1 (recL ks n)[l].2.2 = some rs[l]) →
    (List.range n).filterMapM (fun i => match ks.getD i .ordinary with | .ordinary => some none | .recursive t tele => (F i t tele).bind fun r => some (some r)) = some rs := by
  intro n
  induction n with
  | zero => intro rs h1 _; obtain rfl := List.length_eq_zero_iff.1 h1; rfl
  | succ n ih =>
    intro rs h1 h2
    rw [List.range_succ, filterMapM_app]
    rw [recL_succ] at h1
    cases hk : ks.getD n .ordinary with
    | ordinary =>
      rw [hk] at h1
      simp only [List.append_nil] at h1
      have e : recL ks (n + 1) = recL ks n := by rw [recL_succ, hk]; exact List.append_nil _
      rw [ih rs h1 fun l h h' => by have := h2 l (by rw [e]; exact h) h'; simp only [e] at this; exact this]
      rw [Option.bind_some, filterMapM_one, hk]
      show some (rs ++ []) = _
      rw [List.append_nil]
    | recursive t tele =>
      rw [hk] at h1
      have e : recL ks (n + 1) = recL ks n ++ [(n, t, tele)] := by rw [recL_succ, hk]
      have hn : rs ≠ [] := fun q => by rw [q, List.length_append] at h1; simp at h1
      obtain ⟨rs', r, rfl⟩ : ∃ rs' r, rs = rs' ++ [r] := ⟨rs.dropLast, rs.getLast hn, (List.dropLast_concat_getLast hn).symm⟩
      have hl : rs'.length = (recL ks n).length := by simpa using h1
      rw [ih rs' hl fun l h h' => by
        have := h2 l (by rw [e, List.length_append]; omega) (by rw [List.length_append]; omega)
        simp only [e] at this
        rwa [List.getElem_append_left h, List.getElem_append_left h'] at this]
      have hr := h2 rs'.length (by rw [e, List.length_append]; simp; omega) (by simp)
      simp only [e] at hr
      rw [List.getElem_append_right (by omega), List.getElem_append_right (Nat.le_refl _)] at hr
      simp only [hl, Nat.sub_self, List.getElem_cons_zero] at hr
      rw [Option.bind_some, filterMapM_one, hk]
      show Option.bind (Option.bind (Option.bind (F n t tele) _) _) _ = _
      rw [hr]; rfl

theorem genRule_of {g : ClassGen} {recOf : Nat → Option Name} {rl : List Level} {c s : Nat} {q : ClassSlot} {x : ClassCtor} {fvs ws ihs : List Expr} {res : Expr}
    (h0 : (((List.range g.slots.length).zip g.slots).find? fun q => match q.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) = some (s, q))
    (h1 : openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res)) (h2 : targetPiDomsWith fvs x.tyN = some ws) (h3 : ihs.length = (recL x.kinds x.nF).length)
    (h4 : ∀ l (h : l < (recL x.kinds x.nF).length) (h' : l < ihs.length), ∃ r, recOf (recL x.kinds x.nF)[l].2.1 = some r ∧ IhOk true (g.cls.getD (recL x.kinds x.nF)[l].2.1 default).nPc (g.cls.getD (recL x.kinds x.nF)[l].2.1 default).nIdx (recL x.kinds x.nF)[l].2.2 ((Expr.const r rl).mkAppN (pvL g g.pre.length)) (ws.getD (recL x.kinds x.nF)[l].1 default)
      (fvs.getD (recL x.kinds x.nF)[l].1 default) (g.pre.length + x.nF) ihs[l]) :
    classGenRule g recOf rl c x = some (closeB .lam 0 (g.pre ++ fvs.map Expr.fvarTypeD) 0 ((g.slotVar s).mkAppN (fvs ++ ihs))) := by
  unfold classGenRule
  dsimp only
  show Option.bind (List.find? _ ((List.range g.slots.length).zip g.slots)) _ = _
  refine (congrArg (fun z => Option.bind z _) h0).trans ?_
  simp only [Option.bind_eq_bind, Option.bind_some, h1, h2]
  have key := filterMapM_rec x.kinds (fun i t tele => (g.ihParts t tele (ws.getD i default) (g.pre.length + x.nF)).bind fun p => (recOf t).bind fun r => some (closeLams (p.1.map g.binder) (g.pre.length + x.nF)
        (Expr.mkAppN (.const r rl) (pvL g g.pre.length ++ p.2 ++ [Expr.mkAppN (fvs.getD i default) p.1])))) x.nF ihs h3 fun l h h' => by
    obtain ⟨r, e0, xs, leaf, e1, en, e2⟩ := h4 l h h'
    rw [ihParts_of e1 en, e2]
    simp only [Option.bind_some, e0, mkN_app, mkN_one]
    rw [closeL_range]; rfl
  have e : (List.range x.nF).filterMapM (m := Option) (fun i => match x.kinds.getD i .ordinary with
      | .ordinary => some none
      | .recursive t tele => (g.ihParts t tele (ws.getD i default) (g.pre.length + x.nF)).bind fun p => (recOf t).bind fun r => some (some (closeLams (p.1.map g.binder) (g.pre.length + x.nF)
        (Expr.mkAppN (.const r rl) (pvL g g.pre.length ++ p.2 ++ [Expr.mkAppN (fvs.getD i default) p.1]))))) = some ihs := by
    rw [← key]
    congr 1
    funext i
    cases x.kinds.getD i .ordinary with
    | ordinary => rfl
    | recursive t tele => simp only [Option.bind_assoc, Option.bind_some]
  refine (congrArg (fun z : Option (List Expr) => z.bind fun ihs => some (closeLams (g.pre ++ fvs.map g.binder) 0 (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)))) e).trans ?_
  rw [Option.bind_some, closeL_range]; rfl

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.minor_of
#print axioms ConPanqueque.Lift.Front.prefix_of
#print axioms ConPanqueque.Lift.Front.recTy_of
#print axioms ConPanqueque.Lift.Front.genRule_of
