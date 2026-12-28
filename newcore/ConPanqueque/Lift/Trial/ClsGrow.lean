import ConPanqueque.Lift.Trial.ClsTab

/-!
# Trial: the classes when nodes and constants are added

Between two declarations the front end adds nodes and constants. **`VCls.grow`**: a definite class of a value stays its class: on the way to an answer the reader has met no missing
node and no constant that is not stored (both give "unknown"). For the class of a constant, which is also stored when it is unknown, the constants its type names must be stored
(**`CCls.grow`**).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open NM.L2

/-- `t` is `s` with more nodes and more constants. -/
structure Gro (s t : State) : Prop where
  atoms : t.atoms = s.atoms
  vals : t.vals = s.vals
  frames : t.frames = s.frames
  nodes : ∀ (n : Nat) (e : NEnt), s.nodes[n]? = some e → t.nodes[n]? = some e
  ct : ∀ c, (s.ct c).kind ≠ 0 ∨ (s.ct c).tbl ≠ none → t.ct c = s.ct c

theorem Gro.setAtoms {s t : State} (h : Gro s t) (a : Atoms) : Gro { s with atoms := a } { t with atoms := a } := ⟨rfl, h.vals, h.frames, h.nodes, h.ct⟩
theorem Gro.eta {s t : State} (h : Gro s t) : { t with atoms := s.atoms } = t := by rw [← h.atoms]

/-- A definite answer is the answer in every state with more nodes and constants. -/
def Mon (F : M (Option Bool)) : Prop := ∀ s t b s', Gro s t → F s = .ok (some b, s') → F t = .ok (some b, { t with atoms := s'.atoms })

theorem Mon.none : Mon fun s => .ok (none, s) := fun _ _ _ _ _ h => nomatch h
theorem Mon.no : Mon fun s => .ok (some false, s) := fun s t b s' g h => by
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  rw [g.eta, h1]

theorem Mon.atom {f : Atoms → Except Err (Nat × Atoms)} {g : Nat → M (Option Bool)} (h : ∀ l, Mon (g l)) : Mon (mbind (atomM f) g) := fun s t b s' G e => by
  obtain ⟨l, s1, e1, e2⟩ := mbind_ok e
  obtain ⟨a', e3, rfl⟩ := atomM_ok e1
  have q := h l _ _ b s' (G.setAtoms a') e2
  unfold mbind atomM
  rw [G.atoms, e3]
  exact q

section
variable {s t : State} (G : Gro s t)
include G

theorem Gro.row {n : Nat} {r : NRec} (h : nodeRow s n = some r) : nodeRow t n = some r := by
  unfold nodeRow at h ⊢
  cases e : s.nodes[n]? with
  | none => rw [e] at h; exact nomatch h
  | some x => rw [e] at h; rw [G.nodes n x e]; exact h

theorem Gro.sortOf {n u : Nat} (h : sortOf s n = some u) : sortOf t n = some u := by
  unfold NM.L2.sortOf at h ⊢
  split at h
  · rename_i q; rw [G.row q]; exact h
  · exact nomatch h

theorem Gro.sortOf_none {n : Nat} {r : NRec} (hr : nodeRow s n = some r) (h : NM.L2.sortOf s n = none) : NM.L2.sortOf t n = none := by
  unfold NM.L2.sortOf at h ⊢
  rw [G.row hr]; rw [hr] at h; exact h

theorem Gro.peelN : ∀ k n m, peelN s k n = some m → peelN t k n = some m
  | 0, _, _, h => h
  | k + 1, n, m, h => by
    rw [NM.L2.peelN] at h ⊢
    split at h
    · rename_i q; rw [G.row q]; exact Gro.peelN k _ m h
    · exact nomatch h

theorem Gro.peelSort {n k u : Nat} (h : peelSort s n k = some u) : peelSort t n k = some u := by
  unfold NM.L2.peelSort at h ⊢
  split at h
  · rename_i q; rw [G.peelN _ _ _ q]; exact G.sortOf h
  · exact nomatch h

theorem Gro.domAt : ∀ k n m, domAt s k n = some m → domAt t k n = some m
  | 0, n, m, h => by
    rw [NM.L2.domAt] at h ⊢
    split at h
    · rename_i q; rw [G.row q]; exact h
    · exact nomatch h
  | k + 1, n, m, h => by
    rw [NM.L2.domAt] at h ⊢
    split at h
    · rename_i q; rw [G.row q]; exact Gro.domAt k _ m h
    · exact nomatch h

/-- A walk that ends at a node of `s` ends there in `t`. -/
theorem Gro.stripPi : ∀ k n d r, nodeRow s (stripPi s k n d).1 = some r → stripPi t k n d = stripPi s k n d
  | 0, _, _, _, _ => rfl
  | k + 1, n, d, r, h => by
    rw [NM.L2.stripPi] at h
    rw [NM.L2.stripPi, NM.L2.stripPi]
    cases e : nodeRow s n with
    | none => rw [e] at h; dsimp only at h; rw [e] at h; exact nomatch h
    | some x =>
      rw [e] at h; rw [G.row e]
      cases x <;> first | rfl | exact Gro.stripPi k _ _ r h

theorem Gro.stripApp : ∀ k n d r, nodeRow s (stripApp s k n d).1 = some r → stripApp t k n d = stripApp s k n d
  | 0, _, _, _, _ => rfl
  | k + 1, n, d, r, h => by
    rw [NM.L2.stripApp] at h
    rw [NM.L2.stripApp, NM.L2.stripApp]
    cases e : nodeRow s n with
    | none => rw [e] at h; dsimp only at h; rw [e] at h; exact nomatch h
    | some x =>
      rw [e] at h; rw [G.row e]
      cases x <;> first | rfl | exact Gro.stripApp k _ _ r h
end

theorem stripApp_row {s : State} {n : Nat} {r : NRec} : ∀ k d, nodeRow s (stripApp s (k + 1) n d).1 = some r → ∃ r0, nodeRow s n = some r0 := fun k d h => by
  cases e : nodeRow s n with
  | some x => exact ⟨x, rfl⟩
  | none => rw [stripApp, e] at h; dsimp only at h; rw [e] at h; exact nomatch h

section
variable {s t : State} (G : Gro s t)
include G

theorem Gro.headLeaf {root d r : Nat} (h : headLeaf2 s root d r ≠ .unk) : headLeaf2 t root d r = headLeaf2 s root d r := by
  unfold headLeaf2 at h ⊢
  cases e : nodeRow s (NM.L2.stripApp s (r + 1) r 0).1 with
  | none => rw [e] at h; exact absurd rfl h
  | some x =>
    rw [G.stripApp _ _ _ x e, G.row e]
    rw [e] at h
    cases x with
    | bvar i =>
      dsimp only at h ⊢
      split
      · rename_i q
        rw [ite_eq_left q] at h
        cases e2 : NM.L2.domAt s (d - 1 - i) root with
        | none => rw [e2] at h; exact absurd rfl h
        | some dm => rw [G.domAt _ _ _ e2]
      · rfl
    | _ => rfl

theorem Gro.typeLeaf {n : Nat} (h : typeLeaf2 s n ≠ .unk) : typeLeaf2 t n = typeLeaf2 s n := by
  have row : ∃ r, nodeRow s (NM.L2.stripPi s (n + 1) n 0).1 = some r := by
    unfold typeLeaf2 at h
    split at h
    · rename_i q
      unfold NM.L2.sortOf at q
      split at q
      · rename_i u e; exact ⟨_, e⟩
      · exact nomatch q
    · unfold headLeaf2 at h
      split at h
      · rename_i q; exact stripApp_row _ _ q
      · rename_i q; exact stripApp_row _ _ q
      · exact absurd rfl h
  obtain ⟨r, hr⟩ := row
  unfold typeLeaf2 at h ⊢
  rw [G.stripPi _ _ _ r hr]
  cases e : NM.L2.sortOf s (NM.L2.stripPi s (n + 1) n 0).1 with
  | some u => rw [G.sortOf e]
  | none =>
    rw [e] at h
    rw [G.sortOf_none hr e]
    exact G.headLeaf h

theorem Gro.termLeaf : ∀ k n d, termLeaf2 s k n d ≠ .unk → termLeaf2 t k n d = termLeaf2 s k n d
  | 0, _, _, _ => rfl
  | k + 1, n, d, h => by
    rw [termLeaf2] at h
    rw [termLeaf2, termLeaf2]
    cases e : nodeRow s n with
    | none => rw [e] at h; exact absurd rfl h
    | some x =>
      rw [e] at h; rw [G.row e]
      cases x <;> first | rfl | exact Gro.termLeaf k _ _ h

theorem Gro.rowD (v : Nat) : rowD t v = rowD s v := by unfold NM.L2.rowD; rw [G.vals]
theorem Gro.finst (f : Nat) : finst t f = finst s f := by unfold NM.L2.finst; rw [G.frames]
theorem Gro.frLookup (f j : Nat) : frLookup t f j = frLookup s f j := by unfold NM.L2.frLookup; rw [G.frames]
end

section
variable {ops : AtomOps} {io : InstOps} {cmp : LvlCmp}

theorem zcl2_mon {u i : Nat} : Mon (zcl2 ops cmp u i) := Mon.atom fun l s t b s' G e => by
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  rw [G.eta]
  show Except.ok (some (cmp.zero t.atoms l), t) = _
  rw [G.atoms, h1]

theorem headTC2_mon {c ls n : Nat} : Mon (headTC2 ops io cmp c ls n) := fun s t b s' G e => by
  unfold headTC2 at e ⊢
  split at e
  · exact nomatch e
  rename_i k0
  have ec := G.ct c (.inl k0)
  split at e
  · rename_i k1
    split at e
    · rename_i k2
      split at e
      · exact nomatch e
      · rename_i u k3
        have k3' : resAt t c n = some u := by
          unfold resAt at k3 ⊢
          rw [ec]
          split
          · rename_i q; rw [ite_eq_left q] at k3; exact k3
          · rename_i q; rw [ite_eq_right q] at k3; exact G.peelSort k3
        rw [ec, ite_eq_right k0, G.atoms, ite_eq_left k1, ite_eq_left k2, k3']
        exact Mon.atom (fun _ => zcl2_mon) s t b s' G e
    · exact nomatch e
  · exact nomatch e

theorem varTC2_mon {ty n : Nat} : Mon (varTC2 ops cmp ty n) := fun s t b s' G e => by
  unfold varTC2 at e ⊢
  rw [G.rowD]
  split at e
  · rename_i l q
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
    try rw [q]
    rw [G.eta]; try dsimp only
    rw [G.atoms, h1]
  · rename_i nd f q
    try rw [q]
    try dsimp only
    split at e
    · rename_i u k; rw [G.peelSort k, G.finst]; exact zcl2_mon s t b s' G e
    · exact nomatch e
  · exact nomatch e

theorem leafTC2_mon {i : Nat} (l : TLeaf2) : Mon (leafTC2 ops io cmp i l) := by
  cases l with
  | never => exact Mon.no
  | const c ls n => exact Mon.atom fun _ => headTC2_mon
  | bound dm n =>
    intro s t b s' G e
    unfold leafTC2 at e ⊢
    dsimp only at e ⊢
    split at e
    · rename_i u k; rw [G.peelSort k]; exact zcl2_mon s t b s' G e
    · exact nomatch e
  | slot _ _ => exact Mon.none
  | unk => exact Mon.none

theorem typeNode2_mon {sl : Nat → Nat → M (Option Bool)} (hs : ∀ j n, Mon (sl j n)) {n i : Nat} : Mon (typeNode2 ops io cmp sl n i) := fun s t b s' G e => by
  unfold typeNode2 at e ⊢
  have ne : typeLeaf2 s n ≠ .unk := fun q => by rw [q] at e; exact nomatch e
  rw [G.typeLeaf ne]
  split
  · rename_i j m q; try rw [q] at e
    exact hs j m s t b s' G e
  · rename_i q
    split at e
    · rename_i j m q'; exact absurd q' (q j m)
    · exact leafTC2_mon _ s t b s' G e

theorem constTC2_mon {c ls : Nat} : Mon (constTC2 ops io cmp c ls) := fun s t b s' G e => by
  unfold constTC2 at e ⊢
  split at e
  · exact nomatch e
  rename_i k0
  have ec := G.ct c (.inl k0)
  split at e
  · rename_i k1
    rw [ec, ite_eq_right k0, G.atoms, ite_eq_left k1]
    exact Mon.atom (fun _ => typeNode2_mon fun _ _ => Mon.none) s t b s' G e
  · exact nomatch e

theorem projTC2_mon {s t : State} (G : Gro s t) {S i : Nat} {b : Bool} (e : projTC2 cmp s S i = some b) : projTC2 cmp t S i = some b := by
  unfold projTC2 at e ⊢
  cases k : (s.ct S).tbl with
  | none => rw [k] at e; exact nomatch e
  | some q =>
    rw [G.ct S (.inr (by rw [k]; exact fun h => nomatch h))]
    rw [k] at e ⊢
    dsimp only at e ⊢
    split at e
    · rename_i k1
      rw [ite_eq_left k1]
      split at e
      · exact nomatch e
      · rename_i u k2
        try dsimp only
        have row : ∃ r, nodeRow s (stripPi s (u + 1) u 0).1 = some r := by
          unfold bodyTC2 at e
          split at e
          · rename_i q
            unfold NM.L2.sortOf at q
            split at q
            · rename_i e; exact ⟨_, e⟩
            · exact nomatch q
          · split at e
            · rename_i q; exact stripApp_row _ _ q
            · exact nomatch e
        obtain ⟨r, hr⟩ := row
        rw [G.stripPi _ _ _ r hr]
        unfold bodyTC2 at e ⊢
        cases k4 : sortOf s (stripPi s (u + 1) u 0).1 with
        | some l => rw [k4] at e; rw [G.sortOf k4]; exact e
        | none =>
          rw [k4] at e; rw [G.sortOf_none hr k4]
          dsimp only at e ⊢
          split at e
          · rename_i c ls k5
            rw [G.stripApp _ _ _ _ k5, G.row k5]
            dsimp only
            unfold famTC2 at e ⊢
            split at e
            · exact nomatch e
            · rename_i k0
              rw [G.ct c (.inl k0), ite_eq_right k0, G.atoms]; exact e
          · exact nomatch e
    · exact nomatch e

theorem slot_mon {F : Nat → M (Option Bool)} (h : ∀ v, Mon (F v)) {f j : Nat} : Mon fun s1 => if frLookup s1 f j = 0 then .ok (none, s1) else F (frLookup s1 f j) s1 := fun s t b s' G e => by
  dsimp only at e ⊢
  rw [G.frLookup]
  split at e
  · exact nomatch e
  · rename_i k; rw [ite_eq_right k]; exact h _ s t b s' G e

theorem atc2_mon : ∀ k v n, Mon (atc2 ops io cmp k v n)
  | 0, _, _ => fun _ _ _ _ _ h => nomatch h
  | k + 1, v, n => fun s t b s' G e => by
    rw [atc2] at e ⊢
    dsimp only at e ⊢
    rw [G.rowD]
    split at e
    · rename_i q; try rw [q]
      exact headTC2_mon s t b s' G e
    · rename_i h as q
      try rw [q]
      try dsimp only
      rw [G.rowD]
      split at e
      · rename_i q; try rw [q]
        exact headTC2_mon s t b s' G e
      · rename_i q; try rw [q]
        exact varTC2_mon s t b s' G e
      · exact nomatch e
    · rename_i q; try rw [q]
      exact varTC2_mon s t b s' G e
    · rename_i q
      try rw [q]
      try dsimp only
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
      rw [G.eta, h1]
    · rename_i nd f q
      try rw [q]
      try dsimp only
      split at e
      · rename_i h0; rw [ite_eq_left h0, G.finst]
        exact typeNode2_mon (fun j m => slot_mon fun v => atc2_mon k v m) s t b s' G e
      · exact nomatch e
    · rename_i nd f q
      try rw [q]
      try dsimp only
      split at e
      · rename_i h0
        have ha : isAppN t nd = true := by
          have h1 := h0.2
          unfold isAppN at h1 ⊢
          split at h1
          · rename_i q2; rw [G.row q2]
          · exact nomatch h1
        rw [ite_eq_left ⟨h0.1, ha⟩, G.finst]
        exact typeNode2_mon (fun j m => slot_mon fun v => atc2_mon k v m) s t b s' G e
      · exact nomatch e
    · exact nomatch e

theorem mleafTC2_mon {i : Nat} (l : MLeaf2) : Mon (mleafTC2 ops io cmp i l) := by
  cases l with
  | slot _ => exact Mon.none
  | const c ls => exact Mon.atom fun _ => constTC2_mon
  | proj S j =>
    intro s t b s' G e
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
    rw [G.eta]
    show Except.ok (projTC2 cmp t S j, t) = _
    rw [projTC2_mon G h1]
  | never => exact Mon.no
  | unk => exact Mon.none

theorem termNode2_mon {F : Nat → M (Option Bool)} (hF : ∀ v, Mon (F v)) {nd f : Nat} : Mon (termNode2 ops io cmp F nd f) := fun s t b s' G e => by
  unfold termNode2 at e ⊢
  have ne : termLeaf2 s (nd + 1) nd 0 ≠ .unk := fun q => by rw [q] at e; exact nomatch e
  rw [G.termLeaf _ _ _ ne]
  split
  · rename_i j q; try rw [q] at e
    exact slot_mon hF s t b s' G e
  · rename_i q
    split at e
    · rename_i j q'; exact absurd q' (q j)
    · rw [G.finst]; exact mleafTC2_mon _ s t b s' G e

/-- **A definite class is the class with more nodes and constants.** -/
theorem fast2_mon : ∀ k v, Mon (fast2 ops io cmp k v)
  | 0, _ => fun _ _ _ _ _ h => nomatch h
  | k + 1, v => fun s t b s' G e => by
    rw [fast2] at e ⊢
    dsimp only at e ⊢
    rw [G.rowD]
    split at e
    · rename_i q; try rw [q]
      exact Mon.no s t b s' G e
    · rename_i q; try rw [q]
      exact Mon.no s t b s' G e
    · rename_i q; try rw [q]
      exact Mon.no s t b s' G e
    · rename_i q; try rw [q]
      exact constTC2_mon s t b s' G e
    · rename_i q; try rw [q]
      exact fast2_mon k _ s t b s' G e
    · rename_i q; try rw [q]
      exact atc2_mon k _ 0 s t b s' G e
    · rename_i q; try rw [q]
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
      rw [G.eta]
      show Except.ok (projTC2 cmp t _ _, t) = _
      rw [projTC2_mon G h1]
    · rename_i q; try rw [q]
      exact Mon.no s t b s' G e
    · rename_i q; try rw [q]
      exact termNode2_mon (fast2_mon k) s t b s' G e
    · rename_i q; try rw [q]
      exact termNode2_mon (fast2_mon k) s t b s' G e
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.fast2_mon
