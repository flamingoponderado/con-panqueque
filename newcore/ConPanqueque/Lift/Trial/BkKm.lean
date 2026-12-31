import ConPanqueque.Lift.Trial.BkKl

/-!
# Trial: the generator's results are the reference's

**`GnR`** ties a reference generator `g` to the classes, slots and constructors of the stage; then **`GnR.prefix`**, **`GnR.recTy`** and **`GnR.rule`** read the program's results as `prefixBinders`, `classGenRecTy` and `classGenRule`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- **The reference's generator** over the classes `Ms`, whose reading has the slots `sl`. -/
structure GnR (g : ClassGen) (tv : List Expr) (tbl : List NestCtorNf) (Ms : List TargetMajor) (sl : List ClassSlot) (fts : Nat → Expr) (el : Level) (Y : Nat → ClassCtor) : Prop where
  nP : g.nP = tv.length
  params : g.params = tv
  cls : g.cls = Ms.map (clN tv tbl)
  fts : ∀ c, c < Ms.length → g.formerTys.getD c default = fts c
  slots : ∃ h, SlRs h g.slots sl
  ctors : g.ctors = ctYs Ms Y
  elim : g.elim = el

variable {g : ClassGen} {tv : List Expr} {tbl : List NestCtorNf} {Ms : List TargetMajor} {sl : List ClassSlot} {fts ty : Nat → Expr} {el : Level} {Y : Nat → ClassCtor}

theorem GnR.clsG (h : GnR g tv tbl Ms sl fts el Y) (c : Nat) : (g.cls.getD c default).ind = (Ms.getD c default).ind ∧ (g.cls.getD c default).lvls = (Ms.getD c default).lvls ∧ (g.cls.getD c default).ds = (Ms.getD c default).ds ∧ (g.cls.getD c default).nIdx = (Ms.getD c default).nIdx ∧
    (g.cls.getD c default).nPc = (Ms.getD c default).nPc := by
  rw [h.cls, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Ms[c]? <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem GnR.motVar (h : GnR g tv tbl Ms sl fts el Y) (t : Nat) : g.motVar t = slV tv.length ((motPos sl).getD t 0) := by
  obtain ⟨f, hs⟩ := h.slots
  unfold ClassGen.motVar ClassGen.slotVar slV
  rw [h.nP, ← hs.motPos, List.getD_eq_getElem?_getD]; rfl

theorem GnR.ft (h : GnR g tv tbl Ms sl fts el Y) {c : Nat} (hc : c < Ms.length) {t : Expr} (e : instPisWith Ms[c].ds (fts c) = some t) : FtOk g c t := by
  unfold FtOk
  rw [(h.clsG c).2.2.1, h.fts c hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; exact e

theorem SlRs.at {f : Nat → Option Expr} {a b : List ClassSlot} (h : SlRs f a b) : ∀ {s : Nat} (h1 : s < a.length) (h2 : s < b.length), SlR f a[s] b[s] := by
  induction h with
  | nil => exact fun h1 => absurd h1 (Nat.not_lt_zero _)
  | cons h _ ih =>
    intro s h1 h2
    cases s with
    | zero => exact h
    | succ s => exact ih (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem SlRs.take {f : Nat → Option Expr} {a b : List ClassSlot} (h : SlRs f a b) : ∀ s : Nat, SlRs f (a.take s) (b.take s) := by
  induction h with
  | nil => intro s; rw [List.take_nil]; exact .nil
  | cons h _ ih =>
    intro s
    cases s with
    | zero => exact .nil
    | succ s => exact .cons h (ih s)

/-- The motives before a motive are fewer than all. -/
theorem motPos_ltAt {sl : List ClassSlot} {s : Nat} {k : ClassKey} (h : s < sl.length) (e : sl[s] = .motive k) : (motPos (sl.take s)).length < (motPos sl).length := by
  have e1 := motPos_snoc (sl.take s) sl[s]
  have e2 : sl.take s ++ [sl[s]] = sl.take (s + 1) := by rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [e2, e] at e1
  have h2 := motC_take_le sl (s + 1)
  rw [motC_eq, motC_eq, e1, List.length_append] at h2
  exact h2

theorem zip_rg {α : Type} [Inhabited α] (l : List α) : (List.range l.length).zip l = (List.range l.length).map fun s => (s, l.getD s default) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h3 : i < l.length := by simpa using h2
  rw [List.getElem_zip, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]; rfl

/-- An `find?` that hits where a `filterMap` has its only value. -/
theorem find_fm {α β : Type} {f : α → Option β} {p : α → Bool} (hp : ∀ a, p a = (f a).isSome) {y : β} : ∀ {l : List α}, l.filterMap f = [y] → ∃ a ∈ l, l.find? p = some a ∧ f a = some y
  | [], h => nomatch h
  | a :: l, h => by
    rw [List.filterMap_cons] at h
    cases e : f a with
    | none =>
      rw [e] at h
      obtain ⟨b, b1, b2, b3⟩ := find_fm hp h
      exact ⟨b, .tail _ b1, by rw [List.find?_cons_of_neg (by rw [hp, e]; exact Bool.false_ne_true)]; exact b2, b3⟩
    | some z =>
      rw [e] at h
      exact ⟨a, .head _, List.find?_cons_of_pos (by rw [hp, e]; rfl), by rw [e, (List.cons.inj h).1]⟩

/-- The first of a mapped range that passes. -/
theorem find_rg {α : Type} {p : α → Bool} {f : Nat → α} {j : Nat} (h1 : p (f j) = true) (h2 : ∀ i, i < j → p (f i) = false) : ∀ {n : Nat}, j < n → ((List.range n).map f).find? p = some (f j)
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [find_rg h1 h2 h]; rfl
    · rw [List.find?_eq_none.2 fun x hx => by
        obtain ⟨i, i1, rfl⟩ := List.mem_map.1 hx
        rw [h2 i (List.mem_range.1 i1)]; decide]
      show List.find? p [f j] = _
      rw [List.find?_cons_of_pos h1]

/-- The hypotheses of the recursive fields, as `minor_of` and `genRule_of` ask for them. -/
theorem GnR.minor (h : GnR g tv tbl Ms sl fts el Y) {c d : Nat} (_hc : c < Ms.length) {x : ClassCtor} {E : Expr} (hE : MinT Ms (motPos sl) tv.length ((motPos sl).getD c 0) (Ms.getD c default) x d E) : g.minorTy c x d = some E := by
  obtain ⟨fvs, R, ws, ihs, o1, o2, ⟨o3, o4⟩, rfl⟩ := hE
  rw [minor_of o1 o2 o3 fun l hl hl' => ?_]
  · obtain ⟨e1, e2, e3, e4, e5⟩ := h.clsG c
    rw [h.motVar, e2, e3, e5]; rfl
  · obtain ⟨Hd, q1, q2⟩ := o4 l hl hl'
    cases q1
    rw [h.motVar, (h.clsG _).2.2.2.2, (h.clsG _).2.2.2.1]; exact q2

theorem GnR.major (h : GnR g tv tbl Ms sl fts el Y) {c d : Nat} (hc : c < Ms.length) {t : Expr} (e : instPisWith Ms[c].ds (fts c) = some t) {ds : List (Nat × Expr)} {r : Expr} (o : openPisAtFvars Ms[c].nIdx t d = some (fvL ds, r)) : g.major c d = some (fvL ds, mjE Ms[c] (fvL ds)) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := h.clsG c
  have eM : Ms.getD c default = Ms[c] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  rw [eM] at e1 e2 e3 e4 e5
  rw [major_of (h.ft hc e) (by rw [e4]; exact o), e1, e2, e3]; rfl

/-- **The prefix.** -/
theorem GnR.prefix (h : GnR g tv tbl Ms sl fts el Y) (hml : (motPos sl).length = Ms.length) (_hB : IhB Ms.length sl) (hty : ∀ c (h : c < Ms.length), instPisWith Ms[c].ds (fts c) = some (ty c)) {bs : List Expr} (hbl : bs.length = sl.length)
    (hbs : ∀ i, i < sl.length → SlE Ms (motPos sl) ty tv.length el Y sl i (tv.length + i) (bs.getD i default)) : g.prefixBinders = some (tv.map Expr.fvarTypeD ++ bs) := by
  obtain ⟨f, hs⟩ := h.slots
  rw [← h.params]
  refine prefix_of (by rw [hbl, hs.len]) fun s hs1 hs2 => ?_
  have hsl : s < sl.length := by rw [← hs.len]; exact hs1
  have hb := hbs s hsl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs2, Option.getD_some] at hb
  have hr := hs.at hs1 hsl
  have emp : motPos (g.slots.take s) = motPos (sl.take s) := (hs.take s).motPos
  unfold SlE at hb
  rw [List.getElem?_eq_getElem hsl] at hb
  rw [h.nP]
  generalize g.slots[s] = a at hr
  generalize hsb : sl[s] = b at hr hb
  cases hr with
  | motive I us hd =>
    dsimp only at hb ⊢
    obtain ⟨ds, r, o1, o2⟩ := hb
    rw [emp, o2]
    have hc : (motPos (sl.take s)).length < Ms.length := hml ▸ motPos_ltAt hsl hsb
    have eM : Ms.getD (motPos (sl.take s)).length default = Ms[(motPos (sl.take s)).length] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
    rw [eM] at o1 ⊢
    rw [motTy_of (h.major hc (hty _ hc) o1), h.elim]
  | minor c K ihs =>
    dsimp only at hb ⊢
    obtain ⟨j, j1, j2, j3, j4⟩ := hb
    have hc : c < Ms.length := by
      refine Classical.byContradiction fun q => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at j1
      exact absurd j1 (Nat.not_lt_zero _)
    have ec : g.ctors.getD c [] = (List.range (Ms.getD c default).ctors.length).map fun j => Y (cB Ms c + j) := by
      rw [h.ctors, List.getD_eq_getElem?_getD]; unfold ctYs
      rw [List.getElem?_map, List.getElem?_range hc]; rfl
    rw [ec, find_rg (p := fun x => x.cv.name == K) (f := fun j => Y (cB Ms c + j)) (j := j) (show ((Y (cB Ms c + j)).cv.name == K) = true by rw [j2]; exact beq_self_eq_true _) (fun i hi => show ((Y (cB Ms c + i)).cv.name == K) = false from beq_eq_false_iff_ne.2 (j3 i hi)) j1]
    exact h.minor hc j4

/-- **The generated type.** -/
theorem GnR.recTy (h : GnR g tv tbl Ms sl fts el Y) (hty : ∀ c (h : c < Ms.length), instPisWith Ms[c].ds (fts c) = some (ty c)) {c : Nat} (hc : c < Ms.length) {E : Expr} (hE : RcT g.pre tv.length ((motPos sl).getD c 0) Ms[c] (ty c) E) : classGenRecTy g c = some E := by
  obtain ⟨ds, r, o1, rfl⟩ := hE
  rw [recTy_of (h.major hc (hty c hc) o1), h.motVar]

/-- **The generated rule**; `hd` are the recursors at the variables of the prefix. -/
theorem GnR.rule (h : GnR g tv tbl Ms sl fts el Y) {recOf : Nat → Option Name} {rl : List Level} {c n : Nat} {ihs : List (Nat × Nat)} {x : ClassCtor} (hn : minHits sl c x.cv.name = [(n, ihs)]) {E : Expr}
    (hE : RuT g.pre Ms tv.length n (fun t => (recOf t).map fun r => (Expr.const r rl).mkAppN (pvL g g.pre.length)) x E) : classGenRule g recOf rl c x = some E := by
  obtain ⟨f, hs⟩ := h.slots
  obtain ⟨fvs, R, ws, is, o1, o2, ⟨o3, o4⟩, rfl⟩ := hE
  have h0 : ∃ q, (((List.range g.slots.length).zip g.slots).find? fun q => match q.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) = some (n, q) := by
    have e : ((List.range g.slots.length).zip g.slots).filterMap (fun q => hitO c x.cv.name q.1 (some q.2)) = [(n, ihs)] := by
      rw [← hn, ← hs.hits, minHits_eq, zip_rg, List.filterMap_map]
      refine filterMap_cg fun s hs => ?_
      have hs := List.mem_range.1 hs
      show hitO _ _ s (some (g.slots.getD s default)) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]; rfl
    obtain ⟨⟨a, q⟩, -, b1, b2⟩ := find_fm (p := fun q => match q.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) (fun a => by
      obtain ⟨a, q⟩ := a
      cases q with
      | motive k => rfl
      | minor c' C' i => show _ = Option.isSome (if _ then _ else _); dsimp only; split <;> simp_all) e
    have : a = n := by
      cases q with
      | motive k => exact nomatch b2
      | minor c' C' i =>
        have b2 : (if _ then some (a, i) else none) = some (n, ihs) := b2
        split at b2
        · exact congrArg Prod.fst (Option.some.inj b2)
        · exact nomatch b2
    subst this; exact ⟨q, b1⟩
  obtain ⟨q, h0⟩ := h0
  rw [genRule_of h0 o1 o2 o3 fun l hl hl' => ?_]
  · unfold ClassGen.slotVar slV; rw [h.nP]
  · obtain ⟨Hd, q1, q2⟩ := o4 l hl hl'
    obtain ⟨r, r1, r2⟩ := Option.map_eq_some_iff.1 q1
    refine ⟨r, r1, ?_⟩
    rw [(h.clsG _).2.2.2.2, (h.clsG _).2.2.2.1, r2]; exact q2

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.GnR.prefix
#print axioms ConPanqueque.Lift.Front.GnR.recTy
#print axioms ConPanqueque.Lift.Front.GnR.rule
