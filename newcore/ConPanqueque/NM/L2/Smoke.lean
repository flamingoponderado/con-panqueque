import ConPanqueque.NM.L2.Beta

/-!
# NM/L2/Smoke: the store invariant is satisfiable, and `eval` runs (NOT part of the default build)

Nothing imports this file.  Build: `lake build ConPanqueque.NM.L2.Smoke`.

* `st0`: a state with seven nodes, the value row `0` and the root frame; `st0_wf : st0.WF`
  (so `NodesOK` and `State.WF` have a model with a non-empty node store).
* `ops0`: a level store that allocates at every call (no hash-consing); `ops0_ok : ops0.OK`
  (so the contract of the level services has a model).
* `#guard`: runs of `eval` on `st0`, with the rows and the table entries they create.
* `run6_l1`: `eval_sim` applied to one of the runs.
-/

namespace NM.L2.Smoke
open ConLeche NM.L2

/-! ## A generic "for every index" -/

def AllIx {α : Type} (P : Nat → α → Prop) : Nat → List α → Prop
  | _, [] => True
  | k, x :: xs => P k x ∧ AllIx P (k + 1) xs

theorem AllIx.get {α : Type} {P : Nat → α → Prop} : ∀ {l : List α} {k : Nat}, AllIx P k l →
    ∀ (n : Nat) (e : α), l[n]? = some e → P (k + n) e
  | [], _, _, _, _, h => nomatch h
  | _ :: _, _, h, 0, _, hg => by cases hg; exact h.1
  | _ :: xs, k, h, n + 1, e, hg => by
    have := AllIx.get h.2 n e (by simpa using hg)
    rwa [Nat.add_assoc, Nat.add_comm 1 n] at this

theorem allIx {α : Type} {P : Nat → α → Prop} {l : List α} (h : AllIx P 0 l) :
    ∀ (n : Nat) (e : α), l.toArray[n]? = some e → P n e := fun n e hg => by
  have := h.get n e (by simpa using hg)
  rwa [Nat.zero_add] at this

/-! ## The state -/

def at0 : Atoms where
  nl := 1
  lvl _ := .zero
  nls := 1
  lvls _ := []
  nin := 1
  inst _ := Inst.id
  name _ := .anonymous
  lit _ x := .natVal x
  litR k _ := k = 0

def e0 : Expr := .bvar 0
def e1 : Expr := .sort .zero
def e2 : Expr := .const .anonymous []
def e3 : Expr := .lam e1 e0
def e4 : Expr := .app e2 e3
def e5 : Expr := .app e3 e2
def e6 : Expr := .app e4 e1

def exprs : List Expr := [e0, e1, e2, e3, e4, e5, e6]

def rows : List NRec :=
  [.bvar 0, .sort 0, .const 0 0, .lam 1 0, .app 2 3 2, .app 3 2 3, .app 4 1 2]

def ents : List NEnt := (rows.zip exprs).map fun p => ⟨p.1, nmask p.2, nfar p.2, p.2.hasLevelParam⟩

/-- The node store (kept folded in the proofs below). -/
def nodes0 : Array NEnt := ents.toArray

def st0 : State where
  atoms := at0
  nodes := nodes0
  vals := #[.none]
  frames := #[⟨0, []⟩]

theorem abs0 : absN at0 nodes0 0 = e0 := absN_eq (e := ⟨.bvar 0, _, _, _⟩) (by simp [NRec.kids]) rfl
theorem abs1 : absN at0 nodes0 1 = e1 := absN_eq (e := ⟨.sort 0, _, _, _⟩) (by simp [NRec.kids]) rfl
theorem abs2 : absN at0 nodes0 2 = e2 :=
  absN_eq (e := ⟨.const 0 0, _, _, _⟩) (by simp [NRec.kids]) rfl
theorem abs3 : absN at0 nodes0 3 = e3 := by
  rw [absN_eq (e := ⟨.lam 1 0, nmask e3, nfar e3, e3.hasLevelParam⟩) (by simp [NRec.kids]) rfl]
  simp only [absNRow, abs0, abs1]; rfl
theorem abs4 : absN at0 nodes0 4 = e4 := by
  rw [absN_eq (e := ⟨.app 2 3 2, nmask e4, nfar e4, e4.hasLevelParam⟩) (by simp [NRec.kids]) rfl]
  simp only [absNRow, abs2, abs3]; rfl
theorem abs5 : absN at0 nodes0 5 = e5 := by
  rw [absN_eq (e := ⟨.app 3 2 3, nmask e5, nfar e5, e5.hasLevelParam⟩) (by simp [NRec.kids]) rfl]
  simp only [absNRow, abs2, abs3]; rfl
theorem abs6 : absN at0 nodes0 6 = e6 := by
  rw [absN_eq (e := ⟨.app 4 1 2, nmask e6, nfar e6, e6.hasLevelParam⟩) (by simp [NRec.kids]) rfl]
  simp only [absNRow, abs4, abs1]; rfl

theorem rows_nodup : ∀ (n : Nat) (r : NRec), rows.toArray[n]? = some r →
    ∀ (m : Nat) (r' : NRec), rows.toArray[m]? = some r' → r = r' → n = m :=
  allIx (l := rows) (P := fun n (r : NRec) => ∀ (m : Nat) (r' : NRec),
      rows.toArray[m]? = some r' → r = r' → n = m) (by
    simp only [AllIx, rows]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      exact allIx (l := rows) (P := fun m (r' : NRec) => _ = r' → _ = m) (by
        simp [AllIx, rows]))

theorem nodes_ok : NodesOK at0 nodes0 where
  kids := allIx (l := ents) (P := fun n (e : NEnt) => ∀ m ∈ e.row.kids, m < n) (by
    simp [AllIx, ents, rows, exprs, NRec.kids])
  atoms := allIx (l := ents) (P := fun _ (e : NEnt) => e.row.AtomsOK at0) (by
    simp [AllIx, ents, rows, exprs, NRec.AtomsOK, at0])
  mask := allIx (l := ents) (P := fun n (e : NEnt) => e.mask = nmask (absN at0 nodes0 n))
    ⟨(congrArg nmask abs0).symm, (congrArg nmask abs1).symm, (congrArg nmask abs2).symm,
      (congrArg nmask abs3).symm, (congrArg nmask abs4).symm, (congrArg nmask abs5).symm,
      (congrArg nmask abs6).symm, trivial⟩
  far := allIx (l := ents) (P := fun n (e : NEnt) => e.far = nfar (absN at0 nodes0 n))
    ⟨(congrArg nfar abs0).symm, (congrArg nfar abs1).symm, (congrArg nfar abs2).symm,
      (congrArg nfar abs3).symm, (congrArg nfar abs4).symm, (congrArg nfar abs5).symm,
      (congrArg nfar abs6).symm, trivial⟩
  lp := allIx (l := ents) (P := fun n (e : NEnt) => e.lp = (absN at0 nodes0 n).hasLevelParam)
    ⟨(congrArg Expr.hasLevelParam abs0).symm, (congrArg Expr.hasLevelParam abs1).symm,
      (congrArg Expr.hasLevelParam abs2).symm, (congrArg Expr.hasLevelParam abs3).symm,
      (congrArg Expr.hasLevelParam abs4).symm, (congrArg Expr.hasLevelParam abs5).symm,
      (congrArg Expr.hasLevelParam abs6).symm, trivial⟩
  head := fun n e f x h hn hr => allIx (l := ents) (P := fun n (e : NEnt) => ∀ f x h,
      e.row = .app f x h → h < n ∧ absN at0 nodes0 h = (absN at0 nodes0 f).getAppFn) (by
    simp only [AllIx, ents, rows, exprs, List.zip_cons_cons, List.map_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro f x h hr <;> cases hr
    · exact ⟨by decide, by rw [abs2]; rfl⟩
    · exact ⟨by decide, by rw [abs3]; rfl⟩
    · exact ⟨by decide, by rw [abs2, abs4]; rfl⟩) n e hn f x h hr
  nodup := fun n m e e' hn hm hr => by
    have key : ∀ (n : Nat) (e : NEnt), nodes0[n]? = some e → rows.toArray[n]? = some e.row :=
      allIx (l := ents) (P := fun n (e : NEnt) => rows.toArray[n]? = some e.row) (by
        simp [AllIx, ents, rows, exprs])
    exact rows_nodup n e.row (key n e hn) m e'.row (key m e' hm) hr

theorem st0_wf : st0.WF where
  atoms := ⟨by decide, rfl, by decide, rfl⟩
  nodes := nodes_ok
  v0 := rfl
  rows := allIx (l := [VRec.none]) (P := fun id r => RowOK st0 id r) (by simp [AllIx, RowOK])
  frames := allIx (l := [(⟨0, []⟩ : FRec)]) (P := fun _ (fr : FRec) =>
    fr.inst < st0.atoms.nin ∧ ∀ x ∈ fr.slots, x < st0.vals.size) (by simp [AllIx, st0, at0])
  vnodup := fun i j r hi hj => by
    have h1 := lt_of_get hi; have h2 := lt_of_get hj
    simp [st0] at h1 h2; omega
  fnodup := fun i j r hi hj => by
    have h1 := lt_of_get hi; have h2 := lt_of_get hj
    simp [st0] at h1 h2; omega
  fcanon := allIx (l := [(⟨0, []⟩ : FRec)]) (P := fun _ (fr : FRec) => NoTrail fr.slots)
    (by simp [AllIx, NoTrail])

/-! ## A level store -/

/-- Every call allocates a new id (no sharing). -/
def ops0 : AtomOps where
  linst a l i := .ok (a.nl, { a with
    nl := a.nl + 1
    lvl := fun j => if j = a.nl then (a.lvl l).subst (a.inst i).ps (a.inst i).us else a.lvl j })
  lsinst a l i := .ok (a.nls, { a with
    nls := a.nls + 1
    lvls := fun j => if j = a.nls then
      (a.lvls l).map (Level.subst (a.inst i).ps (a.inst i).us) else a.lvls j })

theorem ops0_ok : ops0.OK where
  linst a a' l i l' _ _ h := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨⟨Nat.le_succ _, fun j hj => ?_, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _,
      fun _ _ => rfl, rfl, fun _ _ h => ⟨h, rfl⟩⟩, Nat.lt_succ_self _, by simp⟩
    simp [Nat.ne_of_lt hj]
  lsinst a a' l i l' _ _ h := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_succ _, fun j hj => ?_, Nat.le_refl _,
      fun _ _ => rfl, rfl, fun _ _ h => ⟨h, rfl⟩⟩, Nat.lt_succ_self _, by simp⟩
    simp [Nat.ne_of_lt hj]

/-! ## Runs -/

/-- The result id and the two stores after `eval` of node `n` under the root frame. -/
def run (n : Nat) : Option (Nat × Array VRec × Array FRec) :=
  match eval ops0 true 9 n 0 st0 with
  | .ok (v, s) => some (v, s.vals, s.frames)
  | .error _ => none

-- a loose variable: no value
#guard run 0 == none
-- `Sort 0`: one row
#guard run 1 == some (1, #[.none, .sort 1], #[⟨0, []⟩])
-- a closed λ: a closure over the root frame (the trimmed frame is the root frame itself)
#guard run 3 == some (1, #[.none, .lam 3 0], #[⟨0, []⟩])
-- `c (fun x => x)`: strict, a spine with one argument
#guard run 4 == some (3, #[.none, .const 0 0, .lam 3 0, .app 1 [2]], #[⟨0, []⟩])
-- `(fun x => x) c`: lazy, a thunk
#guard run 5 == some (1, #[.none, .thunk 5 0], #[⟨0, []⟩])
-- `c (fun x => x) (Sort 0)`: ONE spine row with two arguments (never nested)
#guard run 6 ==
  some (4, #[.none, .const 0 0, .lam 3 0, .sort 1, .app 1 [2, 3]], #[⟨0, []⟩])
-- running twice returns the same id and adds no row (hash-consing)
#guard (match eval ops0 true 9 5 0 st0 with
  | .ok (v, s) => (match eval ops0 true 9 5 0 s with
    | .ok (v', s') => v == v' && s'.vals.size == s.vals.size
    | .error _ => false)
  | .error _ => false)

/-- The tables after `eval` of node `n`: `ev`, `org`, `cval`, and the keys of `lc`. -/
def tabs (n : Nat) : Option (List ((Nat × Nat) × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat) ×
    List ((Nat × Nat) × Nat)) :=
  match eval ops0 true 9 n 0 st0 with
  | .ok (_, s) => some (s.c.ev, s.c.org, s.c.cval, s.c.lc.map (·.2))
  | .error _ => none

-- `c (fun x => x) (Sort 0)`: one `ev` entry and one origin for the spine (the inner application
-- is not evaluated as a node of its own: `force_app` walks the spine), the constant in `cval`,
-- the sort in the leaf cache at instance 0
#guard tabs 6 == some ([((0, 6), 4)], [(4, 0, 6)], [(0, 1)], [((0, 1), 3)])
-- a second run is a hit of `ev`: the same id, no new row, the tables unchanged
#guard (match eval ops0 true 9 6 0 st0 with
  | .ok (v, s) => (match eval ops0 true 9 6 0 s with
    | .ok (v', s') => v == v' && s'.vals.size == s.vals.size && s'.c.ev == s.c.ev &&
        s'.c.org == s.c.org
    | .error _ => false)
  | .error _ => false)

-- the non-writing copy (`eval`, `eval_c`) leaves the origin column empty; a later hit of the
-- writing copy (`evalw_c`) on the same key writes the origin
#guard (match eval ops0 false 9 6 0 st0 with
  | .ok (v, s) => s.c.org == [] && (match eval ops0 true 9 6 0 s with
    | .ok (v', s') => v == v' && s'.c.ev == s.c.ev && s'.c.org == [(4, 0, 6)]
    | .error _ => false)
  | .error _ => false)

/-- `eval_sim` on a concrete run: L1's `eval` of `c (fun x => x) (Sort 0)` under the root frame
returns the value the L2 result denotes. -/
theorem run6_l1 : ∃ v s', eval ops0 true 9 6 0 st0 = .ok (v, s') ∧ s'.WF ∧
    NM.eval e6 (Frame.root Inst.id) = some (absV s' v) := by
  obtain ⟨v, s', h⟩ : ∃ v s', eval ops0 true 9 6 0 st0 = .ok (v, s') := ⟨_, _, rfl⟩
  obtain ⟨-, hwf, -, -, -, hev⟩ :=
    eval_sim ops0_ok st0_wf (State.COK.empty rfl) (fr0 := ⟨0, []⟩) rfl h
  refine ⟨v, s', h, hwf, ?_⟩
  have hF : absF st0 0 = Frame.root Inst.id := absF_of (fr := ⟨0, []⟩) rfl
  rw [show st0.atoms = at0 from rfl, show st0.nodes = nodes0 from rfl, abs6, hF] at hev
  exact hev.1

/-! ## `substm` -/

/-- `c`, `Sort 0`, the variables `x0 x1 : Sort 0`, the spine `c x0 x1` and the closure
`fun (_ : Sort 0) => #0` over the frame `[x1]` (as a value: the node is closed, the frame is
what the substitution walks); then `substm [(0, c)]` on the spine, and `substm [(1, c)]` on
the closure. -/
def substRun : Option (Nat × Nat × Nat × Array VRec × Array FRec) :=
  let m : M (Nat × Nat × Nat) := fun s => do
    let (c, s) ← eval ops0 true 9 2 0 s
    let (ty, s) ← eval ops0 true 9 1 0 s
    let (x0, s) ← internV (.var 0 ty) s
    let (x1, s) ← internV (.var 1 ty) s
    let (sp, s) ← mkApp2 c [x0, x1] s
    let (f, s) ← internF ⟨0, [x1]⟩ s
    let (lam, s) ← internV (.lam 3 f) s
    let (r1, s) ← substm [(0, c)] 9 sp s
    let (r2, s) ← substm [(1, c)] 9 lam s
    let (r3, s) ← substm [(5, c)] 9 sp s
    pure ((r1, r2, r3 - sp), s)
  match m st0 with
  | .ok ((r1, r2, d), s) => some (r1, r2, d, s.vals, s.frames)
  | .error _ => none

-- rows 1..6: c, Sort 0, x0, x1, `c x0 x1`, the closure; row 7 = `c c x1`; frame 2 = `[c]`,
-- row 8 = the closure over it; a substitution above the value's depth returns the value
#guard substRun == some (7, 8, 0,
  #[.none, .const 0 0, .sort 1, .var 0 2, .var 1 2, .app 1 [3, 4], .lam 3 1, .app 1 [1, 4],
    .lam 3 2],
  #[⟨0, []⟩, ⟨0, [4]⟩, ⟨0, [1]⟩])

/-! ## β -/

/-- `(fun (x : Sort 0) => x)` applied to `c` and one more argument: the body is entered with the
frame `[c]`, the value is `c`, one argument is left. -/
def betaRun : Option (Nat × Nat × List Nat × Array FRec) :=
  let m : M (Nat × Nat × List Nat) := fun s => do
    let (lam, s) ← eval ops0 true 9 3 0 s
    let (c, s) ← eval ops0 true 9 2 0 s
    let ((v, rest), s) ← betaStep2 ops0 9 lam c [lam] s
    pure ((c, v, rest), s)
  match m st0 with
  | .ok ((c, v, rest), s) => some (c, v, rest, s.frames)
  | .error _ => none

#guard betaRun == some (2, 2, [1], #[⟨0, []⟩, ⟨0, [2]⟩])

end NM.L2.Smoke
