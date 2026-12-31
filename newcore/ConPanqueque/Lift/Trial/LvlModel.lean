import ConPanqueque.NM.L2.Eval

/-!
# Trial: the level store of the model

`addLvl L a`: the id of the level `L`, stored children first if it is not there.  `lvlOps`: the two level services as `addLvl` of
the substituted level (of the levels of a list).  **`addLvl_stored`**: a stored level is its own id and nothing changes: this is
what the program's shortcuts (no parameter, identity instance, memo) rest on.
-/

namespace ConPanqueque.Lift.Lvl
open ConLeche NM NM.L2

/-- What only the level part of the atom stores may change. -/
structure LExt (a a' : Atoms) : Prop where
  ext : a.Ext a'
  nls : a'.nls = a.nls
  lvls : a'.lvls = a.lvls
  nin : a'.nin = a.nin
  inst : a'.inst = a.inst
  lit : a'.lit = a.lit
  litR : a'.litR = a.litR

theorem LExt.refl (a : Atoms) : LExt a a := ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem LExt.trans {a b c : Atoms} (h : LExt a b) (h' : LExt b c) : LExt a c :=
  ⟨h.ext.trans h'.ext, h'.nls.trans h.nls, h'.lvls.trans h.lvls, h'.nin.trans h.nin, h'.inst.trans h.inst,
    h'.lit.trans h.lit, h'.litR.trans h.litR⟩

/-- `L` is stored. -/
def Sto (a : Atoms) (L : Level) : Prop := ∃ j, j < a.nl ∧ a.lvl j = L

theorem Sto.ext {a a' : Atoms} {L : Level} (h : Sto a L) (hx : a.Ext a') : Sto a' L := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨j, Nat.lt_of_lt_of_le h1 hx.nl, (hx.lvl j h1).trans h2⟩

/-- The children of `L` are stored. -/
def Kids (a : Atoms) : Level → Prop
  | .succ l => Sto a l
  | .max l r => Sto a l ∧ Sto a r
  | .imax l r => Sto a l ∧ Sto a r
  | _ => True

theorem Kids.ext {a a' : Atoms} {L : Level} (h : Kids a L) (hx : a.Ext a') : Kids a' L := by
  cases L with
  | succ l => exact Sto.ext h hx
  | max l r => exact ⟨h.1.ext hx, h.2.ext hx⟩
  | imax l r => exact ⟨h.1.ext hx, h.2.ext hx⟩
  | _ => trivial

/-- Every level once, with its children. -/
structure LvOK (a : Atoms) : Prop where
  inj : ∀ i j, i < a.nl → j < a.nl → a.lvl i = a.lvl j → i = j
  kids : ∀ j, j < a.nl → Kids a (a.lvl j)

def findLvl (a : Atoms) (L : Level) : Option Nat := (List.range a.nl).find? fun j => decide (a.lvl j = L)

theorem findLvl_some {a : Atoms} {L : Level} {j : Nat} (h : findLvl a L = some j) : j < a.nl ∧ a.lvl j = L :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), of_decide_eq_true (List.find?_some h :)⟩

theorem findLvl_none {a : Atoms} {L : Level} (h : findLvl a L = none) : ¬ Sto a L := fun ⟨j, h1, h2⟩ => by
  have := List.find?_eq_none.mp h j (List.mem_range.mpr h1)
  simp [h2] at this

/-- The id of `L`, whose children are stored. -/
def putLvl (a : Atoms) (L : Level) : Nat × Atoms :=
  match findLvl a L with
  | some j => (j, a)
  | none => (a.nl, { a with nl := a.nl + 1, lvl := fun j => if j = a.nl then L else a.lvl j })

theorem putLvl_stored {a : Atoms} (h : LvOK a) {j : Nat} (hj : j < a.nl) {L : Level} (hL : a.lvl j = L) : putLvl a L = (j, a) := by
  unfold putLvl
  cases hf : findLvl a L with
  | none => exact absurd ⟨j, hj, hL⟩ (findLvl_none hf)
  | some i =>
    obtain ⟨h1, h2⟩ := findLvl_some hf
    rw [h.inj i j h1 hj (h2.trans hL.symm)]

/-- A new level goes to the end. -/
theorem putLvl_new {a : Atoms} {L : Level} (h : ¬ Sto a L) :
    putLvl a L = (a.nl, { a with nl := a.nl + 1, lvl := fun j => if j = a.nl then L else a.lvl j }) := by
  unfold putLvl
  cases hf : findLvl a L with
  | none => rfl
  | some i => exact absurd ⟨i, findLvl_some hf⟩ h

theorem pushLvl_ext (a : Atoms) (L : Level) : LExt a { a with nl := a.nl + 1, lvl := fun j => if j = a.nl then L else a.lvl j } :=
  ⟨⟨Nat.le_succ _, fun _j hj => ite_eq_right (Nat.ne_of_lt hj), Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, rfl, fun _ _ h => ⟨h, rfl⟩⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the storing of a level gives. -/
structure Put (a : Atoms) (L : Level) (r : Nat × Atoms) : Prop where
  ext : LExt a r.2
  ok : LvOK r.2
  lt : r.1 < r.2.nl
  eq : r.2.lvl r.1 = L

theorem putLvl_spec {a : Atoms} (h : LvOK a) {L : Level} (hk : Kids a L) : Put a L (putLvl a L) := by
  by_cases hs : Sto a L
  · obtain ⟨j, h1, h2⟩ := hs
    rw [putLvl_stored h h1 h2]
    exact ⟨.refl _, h, h1, h2⟩
  · rw [putLvl_new hs]
    have hx := pushLvl_ext a L
    refine ⟨hx, ⟨fun i j hi hj e => ?_, fun j hj => ?_⟩, Nat.lt_succ_self _, ite_eq_left rfl⟩
    · dsimp only at hi hj e
      split at e <;> split at e
      · omega
      · exact absurd ⟨j, by omega, e.symm⟩ hs
      · exact absurd ⟨i, by omega, e⟩ hs
      · exact h.inj i j (by omega) (by omega) e
    · dsimp only at hj ⊢
      split
      · exact hk.ext hx.ext
      · exact (h.kids j (by omega)).ext hx.ext

/-- **The id of `L`**, stored if it is not there. -/
def addLvl : Level → Atoms → Nat × Atoms
  | .zero, a => putLvl a .zero
  | .param n, a => putLvl a (.param n)
  | .succ l, a => putLvl (addLvl l a).2 (.succ l)
  | .max l r, a => putLvl (addLvl r (addLvl l a).2).2 (.max l r)
  | .imax l r, a => putLvl (addLvl r (addLvl l a).2).2 (.imax l r)

theorem Put.st {a : Atoms} {L : Level} {r : Nat × Atoms} (h : Put a L r) : Sto r.2 L := ⟨r.1, h.lt, h.eq⟩

theorem Put.after {a : Atoms} {L L' : Level} {r r' : Nat × Atoms} (h : Put a L r) (h' : Put r.2 L' r') : Put a L' r' :=
  { h' with ext := h.ext.trans h'.ext }

theorem addLvl_spec : ∀ (L : Level) {a : Atoms}, LvOK a → Put a L (addLvl L a)
  | .zero, _, h => putLvl_spec h trivial
  | .param _, _, h => putLvl_spec h trivial
  | .succ l, _, h => (addLvl_spec l h).after (putLvl_spec (addLvl_spec l h).ok (addLvl_spec l h).st)
  | .max l r, _, h =>
    let h1 := addLvl_spec l h
    let h2 := addLvl_spec r h1.ok
    (h1.after h2).after (putLvl_spec h2.ok ⟨h1.st.ext h2.ext.ext, h2.st⟩)
  | .imax l r, _, h =>
    let h1 := addLvl_spec l h
    let h2 := addLvl_spec r h1.ok
    (h1.after h2).after (putLvl_spec h2.ok ⟨h1.st.ext h2.ext.ext, h2.st⟩)

/-- **A stored level is its own id.** -/
theorem addLvl_stored : ∀ (L : Level) {a : Atoms}, LvOK a → ∀ j, j < a.nl → a.lvl j = L → addLvl L a = (j, a)
  | .zero, _, h, _, hj, e => putLvl_stored h hj e
  | .param _, _, h, _, hj, e => putLvl_stored h hj e
  | .succ l, a, h, j, hj, e => by
    have hk := h.kids j hj; rw [e] at hk
    obtain ⟨x, h1, h2⟩ := hk
    rw [addLvl, addLvl_stored l h x h1 h2]; exact putLvl_stored h hj e
  | .max l r, a, h, j, hj, e => by
    have hk := h.kids j hj; rw [e] at hk
    obtain ⟨⟨x, h1, h2⟩, y, h3, h4⟩ := hk
    rw [addLvl, addLvl_stored l h x h1 h2, addLvl_stored r h y h3 h4]; exact putLvl_stored h hj e
  | .imax l r, a, h, j, hj, e => by
    have hk := h.kids j hj; rw [e] at hk
    obtain ⟨⟨x, h1, h2⟩, y, h3, h4⟩ := hk
    rw [addLvl, addLvl_stored l h x h1 h2, addLvl_stored r h y h3 h4]; exact putLvl_stored h hj e

/-! ### Lists of levels -/

/-- The levels of a list, stored from the first to the last. -/
def addLvlL : List Level → Atoms → List Nat × Atoms
  | [], a => ([], a)
  | L :: Ls, a => ((addLvl L a).1 :: (addLvlL Ls (addLvl L a).2).1, (addLvlL Ls (addLvl L a).2).2)

theorem addLvlL_spec : ∀ (Ls : List Level) {a : Atoms}, LvOK a →
    LExt a (addLvlL Ls a).2 ∧ LvOK (addLvlL Ls a).2 ∧ (∀ x ∈ (addLvlL Ls a).1, x < (addLvlL Ls a).2.nl) ∧
      (addLvlL Ls a).1.map (addLvlL Ls a).2.lvl = Ls
  | [], a, h => ⟨.refl _, h, (fun _ q => nomatch q), rfl⟩
  | L :: Ls, a, h => by
    have h1 := addLvl_spec L h
    obtain ⟨h2, h3, h4, h5⟩ := addLvlL_spec Ls h1.ok
    refine ⟨h1.ext.trans h2, h3, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.lt_of_lt_of_le h1.lt h2.ext.nl
      · exact h4 x hx
    · show _ :: _ = _
      rw [show (addLvlL (L :: Ls) a).2 = (addLvlL Ls (addLvl L a).2).2 from rfl, h5, h2.ext.lvl _ h1.lt, h1.eq]

theorem addLvlL_append : ∀ (Ls Ls' : List Level) (a : Atoms), addLvlL (Ls ++ Ls') a =
    ((addLvlL Ls a).1 ++ (addLvlL Ls' (addLvlL Ls a).2).1, (addLvlL Ls' (addLvlL Ls a).2).2)
  | [], _, _ => rfl
  | L :: Ls, Ls', a => by
    show addLvlL (L :: (Ls ++ Ls')) a = _
    rw [addLvlL, addLvlL_append Ls Ls']; rfl

theorem addLvlL_stored : ∀ (xs : List Nat) {a : Atoms}, LvOK a → (∀ x ∈ xs, x < a.nl) → addLvlL (xs.map a.lvl) a = (xs, a)
  | [], _, _, _ => rfl
  | x :: xs, a, h, hx => by
    rw [List.map_cons, addLvlL, addLvl_stored _ h x (hx x List.mem_cons_self) rfl,
      addLvlL_stored xs h fun y hy => hx y (List.mem_cons_of_mem _ hy)]

def findLvls (a : Atoms) (L : List Level) : Option Nat := (List.range a.nls).find? fun j => decide (a.lvls j = L)

theorem findLvls_some {a : Atoms} {L : List Level} {j : Nat} (h : findLvls a L = some j) : j < a.nls ∧ a.lvls j = L :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), of_decide_eq_true (List.find?_some h :)⟩

theorem findLvls_none {a : Atoms} {L : List Level} (h : findLvls a L = none) : ∀ j, j < a.nls → a.lvls j ≠ L := fun j h1 h2 => by
  have := List.find?_eq_none.mp h j (List.mem_range.mpr h1)
  simp [h2] at this

/-- The id of a list of stored levels. -/
def putLvls (a : Atoms) (L : List Level) : Nat × Atoms :=
  match findLvls a L with
  | some j => (j, a)
  | none => (a.nls, { a with nls := a.nls + 1, lvls := fun j => if j = a.nls then L else a.lvls j })

theorem putLvls_stored {a : Atoms} (h : ∀ i j, i < a.nls → j < a.nls → a.lvls i = a.lvls j → i = j) {j : Nat} (hj : j < a.nls)
    {L : List Level} (hL : a.lvls j = L) : putLvls a L = (j, a) := by
  unfold putLvls
  cases hf : findLvls a L with
  | none => exact absurd hL (findLvls_none hf j hj)
  | some i =>
    obtain ⟨h1, h2⟩ := findLvls_some hf
    rw [h i j h1 hj (h2.trans hL.symm)]

theorem putLvls_new {a : Atoms} {L : List Level} (h : ∀ j, j < a.nls → a.lvls j ≠ L) :
    putLvls a L = (a.nls, { a with nls := a.nls + 1, lvls := fun j => if j = a.nls then L else a.lvls j }) := by
  unfold putLvls
  cases hf : findLvls a L with
  | none => rfl
  | some i => obtain ⟨h1, h2⟩ := findLvls_some hf; exact absurd h2 (h i h1)

theorem putLvls_spec (a : Atoms) (L : List Level) : a.Ext (putLvls a L).2 ∧ (putLvls a L).1 < (putLvls a L).2.nls ∧
    (putLvls a L).2.lvls (putLvls a L).1 = L ∧ (putLvls a L).2.nl = a.nl ∧ (putLvls a L).2.lvl = a.lvl := by
  unfold putLvls
  cases hf : findLvls a L with
  | some j => obtain ⟨h1, h2⟩ := findLvls_some hf; exact ⟨.refl _, h1, h2, rfl, rfl⟩
  | none =>
    exact ⟨⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_succ _, fun j hj => ite_eq_right (Nat.ne_of_lt hj), Nat.le_refl _, fun _ _ => rfl, rfl, fun _ _ h => ⟨h, rfl⟩⟩,
      Nat.lt_succ_self _, ite_eq_left rfl, rfl, rfl⟩

/-! ### The services -/

/-- A level at an instance. -/
def atI (a : Atoms) (i : Nat) (L : Level) : Level := L.subst (a.inst i).ps (a.inst i).us

theorem subst_nil : ∀ L : Level, L.subst [] [] = L
  | .zero => rfl
  | .param _ => rfl
  | .succ l => by rw [Level.subst, subst_nil l]
  | .max l r => by rw [Level.subst, subst_nil l, subst_nil r]
  | .imax l r => by rw [Level.subst, subst_nil l, subst_nil r]

theorem atI_id {a : Atoms} (h : a.OK) (L : Level) : atI a 0 L = L := by
  unfold atI; rw [h.inst0]; exact subst_nil L

theorem atI_noParam (a : Atoms) (i : Nat) {L : Level} (h : L.hasParam = false) : atI a i L = L := Level.subst_eq_self h

/-- The substituted list, stored; a list that stays as it is keeps its id. -/
def addLs (a : Atoms) (ls : Nat) (V : List Level) : Nat × Atoms :=
  if V = a.lvls ls then (ls, a) else putLvls (addLvlL V a).2 V

/-- **The level services**: the substituted level (the substituted levels of the list), stored.  A store that is not hash-consed is
given back an error; the program's always is. -/
noncomputable def lvlOps (slot : Nat → Nat → Nat) : AtomOps where
  linst a l i := open Classical in if LvOK a then .ok (addLvl (atI a i (a.lvl l)) a) else .error .internal
  lsinst a ls i := open Classical in if LvOK a then .ok (addLs a ls ((a.lvls ls).map (atI a i))) else .error .internal
  slot := slot

theorem lvlOps_ok (slot : Nat → Nat → Nat) : (lvlOps slot).OK where
  linst a a' l i l' _ _ h := by
    dsimp only [lvlOps] at h
    split at h
    · rename_i hk
      have hp := addLvl_spec (atI a i (a.lvl l)) hk
      rw [Except.ok.inj h] at hp
      exact ⟨hp.ext.ext, hp.lt, hp.eq⟩
    · exact nomatch h
  lsinst a a' l i l' hl _ h := by
    dsimp only [lvlOps] at h
    split at h
    · rename_i hk
      have h := Except.ok.inj h
      unfold addLs at h
      split at h
      · rename_i e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨.refl _, hl, e.symm⟩
      obtain ⟨h1, h2, h3, h4⟩ := addLvlL_spec ((a.lvls l).map (atI a i)) hk
      obtain ⟨h5, h6, h7, -⟩ := putLvls_spec (addLvlL ((a.lvls l).map (atI a i)) a).2 ((a.lvls l).map (atI a i))
      rw [h] at h5 h6 h7
      exact ⟨h1.ext.trans h5, h6, h7⟩
    · exact nomatch h

/-- The store stays hash-consed. -/
theorem lvlOps_keepsInj (slot : Nat → Nat → Nat) : (lvlOps slot).KeepsInj where
  linst a a' l i l' hI h := by
    dsimp only [lvlOps] at h
    split at h
    · rename_i hk
      have hp := addLvl_spec (atI a i (a.lvl l)) hk
      rw [Except.ok.inj h] at hp
      obtain ⟨h1, h2, -, -⟩ := hp
      have h1 : LExt a a' := h1
      exact ⟨h2.inj, by rw [h1.nls, h1.lvls]; exact hI.lvls, by rw [h1.nin, h1.inst]; exact hI.inst, by rw [h1.ext.name]; exact hI.name,
        by rw [h1.lit, h1.litR]; exact hI.lit⟩
    · exact nomatch h
  lsinst a a' l i l' hI h := by
    dsimp only [lvlOps] at h
    split at h
    · rename_i hk
      have h := Except.ok.inj h
      unfold addLs at h
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact hI
      · obtain ⟨h1, h2, -, -⟩ := addLvlL_spec ((a.lvls l).map (atI a i)) hk
        generalize (addLvlL ((a.lvls l).map (atI a i)) a).2 = b at h h1 h2
        have hb : ∀ i j, i < b.nls → j < b.nls → b.lvls i = b.lvls j → i = j := by rw [h1.nls, h1.lvls]; exact hI.lvls
        have hn : ∀ i j, i < b.nin → j < b.nin → b.inst i = b.inst j → i = j := by rw [h1.nin, h1.inst]; exact hI.inst
        unfold putLvls at h
        split at h
        · obtain ⟨-, rfl⟩ := Prod.mk.inj h
          exact ⟨h2.inj, hb, hn, by rw [h1.ext.name]; exact hI.name, by rw [h1.lit, h1.litR]; exact hI.lit⟩
        · rename_i hf
          obtain ⟨-, rfl⟩ := Prod.mk.inj h
          refine ⟨h2.inj, fun x y hx hy e => ?_, hn, by dsimp only; rw [h1.ext.name]; exact hI.name, by dsimp only; rw [h1.lit, h1.litR]; exact hI.lit⟩
          dsimp only at hx hy e
          split at e <;> split at e
          · omega
          · exact absurd e.symm (findLvls_none hf y (by omega))
          · exact absurd e (findLvls_none hf x (by omega))
          · exact hb x y (by omega) (by omega) e
    · exact nomatch h

end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.lvlOps_ok
#print axioms ConPanqueque.Lift.Lvl.addLvl_stored
#print axioms ConPanqueque.Lift.Lvl.lvlOps_keepsInj
