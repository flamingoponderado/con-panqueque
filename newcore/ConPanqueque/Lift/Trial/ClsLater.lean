import ConPanqueque.Lift.Trial.ClsGrow

/-!
# Trial: the stored classes after the front end has added nodes and constants

`Later s t`: `t` is `s` some declarations later in the same region. **`VCls.later`**, **`CCls.later`**: the stored classes are still right. A constant's class may be stored as "unknown";
it stays so because its type names only stored constants (`HdOK`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open NM.L2

/-- `t` is a later state of the same region: more of everything. -/
structure Later (s t : State) : Prop where
  atoms : s.atoms.Ext t.atoms
  vals : ∀ (i : Nat) (r : VRec), s.vals[i]? = some r → t.vals[i]? = some r
  frames : ∀ (f : Nat) (fr : FRec), s.frames[f]? = some fr → t.frames[f]? = some fr
  wcc : ∀ (k r : Nat), NM.assoc k s.c.t.wcc = some r → NM.assoc k t.c.t.wcc = some r
  w : ∀ (k r : Nat), NM.assoc k s.c.t.w = some r → NM.assoc k t.c.t.w = some r
  nodes : ∀ (n : Nat) (e : NEnt), s.nodes[n]? = some e → t.nodes[n]? = some e
  ct : ∀ c, (s.ct c).kind ≠ 0 ∨ (s.ct c).tbl ≠ none → t.ct c = s.ct c

/-- `t` with the nodes and the constants of `s`. -/
def back (s t : State) : State := { t with nodes := s.nodes, ct := s.ct, cfg := s.cfg }

theorem Later.back {s t : State} (h : Later s t) : UpS s (back s t) ∧ Gro (back s t) t :=
  ⟨⟨⟨h.atoms, fun _ _ q => q, h.vals, h.frames, rfl, rfl, h.wcc, h.w⟩, rfl⟩, ⟨rfl, rfl, rfl, h.nodes, h.ct⟩⟩

theorem Later.up {s t u : State} (h : Later s t) (hu : UpS t u) : Later s u where
  atoms := h.atoms.trans hu.le.atoms
  vals i r q := hu.le.vals i r (h.vals i r q)
  frames i r q := hu.le.frames i r (h.frames i r q)
  wcc k r q := hu.le.wcc k r (h.wcc k r q)
  w k r q := hu.le.w k r (h.w k r q)
  nodes n e q := hu.le.nodes n e (h.nodes n e q)
  ct c q := by rw [hu.le.ct]; exact h.ct c q

section
variable {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {s t : State}

theorem VCls.later {v : Nat} {b : Bool} (h : VCls ops io cmp s v (some b)) (hl : Later s t) : VCls ops io cmp t v (some b) := fun u hu hc k hk => by
  obtain ⟨h1, h2⟩ := (hl.up hu).back
  have q := fast2_mon k v _ u b _ h2 (h _ h1 hc k hk)
  rwa [h2.eta] at q

/-! ### Reads in range -/

/-- The children of a node are nodes. -/
def Clsd (s : State) : Prop := ∀ (n : Nat) (e : NEnt), s.nodes[n]? = some e → ∀ m ∈ e.row.kids, m < s.nodes.size

theorem Clsd.of {a : NM.L2.Atoms} (h : NodesOK a s.nodes) : Clsd s := fun n e q m hm =>
  Nat.lt_trans (h.kids n e q m hm) (Array.getElem?_eq_some_iff.mp q).1

theorem Clsd.row (h : Clsd s) {n : Nat} (hn : n < s.nodes.size) : ∃ r, nodeRow s n = some r ∧ ∀ m ∈ r.kids, m < s.nodes.size := by
  have q := Array.getElem?_eq_getElem hn
  exact ⟨_, by unfold nodeRow; rw [q]; rfl, h n _ q⟩

variable (G : Gro s t) (hk : Clsd s)
include G hk

theorem Clsd.sortOf {n : Nat} (hn : n < s.nodes.size) : sortOf t n = sortOf s n := by
  obtain ⟨r, hr, -⟩ := hk.row hn
  unfold NM.L2.sortOf; rw [G.row hr, hr]

theorem Clsd.peelN : ∀ k n, n < s.nodes.size → peelN t k n = peelN s k n ∧ ∀ m, peelN s k n = some m → m < s.nodes.size
  | 0, n, hn => ⟨rfl, fun m h => by obtain rfl := Option.some.inj h; exact hn⟩
  | k + 1, n, hn => by
    obtain ⟨r, hr, hc⟩ := hk.row hn
    rw [NM.L2.peelN, NM.L2.peelN, G.row hr, hr]
    cases r with
    | pi a b => exact Clsd.peelN k b (hc b (by simp [NRec.kids]))
    | _ => exact ⟨rfl, fun _ h => nomatch h⟩

theorem Clsd.peelSort {n k : Nat} (hn : n < s.nodes.size) : peelSort t k n = peelSort s k n := by
  obtain ⟨h1, h2⟩ := hk.peelN G k n hn
  unfold NM.L2.peelSort
  rw [h1]
  cases e : NM.L2.peelN s k n with
  | none => rfl
  | some m => exact hk.sortOf G (h2 m e)

theorem Clsd.domAt : ∀ k n, n < s.nodes.size → domAt t k n = domAt s k n ∧ ∀ m, domAt s k n = some m → m < s.nodes.size
  | 0, n, hn => by
    obtain ⟨r, hr, hc⟩ := hk.row hn
    rw [NM.L2.domAt, NM.L2.domAt, G.row hr, hr]
    cases r with
    | pi a b => exact ⟨rfl, fun m h => by obtain rfl := Option.some.inj h; exact hc _ (by simp [NRec.kids])⟩
    | _ => exact ⟨rfl, fun _ h => nomatch h⟩
  | k + 1, n, hn => by
    obtain ⟨r, hr, hc⟩ := hk.row hn
    rw [NM.L2.domAt, NM.L2.domAt, G.row hr, hr]
    cases r with
    | pi a b => exact Clsd.domAt k b (hc b (by simp [NRec.kids]))
    | _ => exact ⟨rfl, fun _ h => nomatch h⟩

theorem Clsd.stripPi : ∀ k n d, n < s.nodes.size → (stripPi s k n d).1 < s.nodes.size
  | 0, _, _, hn => hn
  | k + 1, n, d, hn => by
    obtain ⟨r, hr, hc⟩ := hk.row hn
    rw [NM.L2.stripPi, hr]
    cases r with
    | pi a b => exact Clsd.stripPi k b _ (hc b (by simp [NRec.kids]))
    | _ => exact hn

theorem Clsd.stripApp : ∀ k n d, n < s.nodes.size → (stripApp s k n d).1 < s.nodes.size
  | 0, _, _, hn => hn
  | k + 1, n, d, hn => by
    obtain ⟨r, hr, hc⟩ := hk.row hn
    rw [NM.L2.stripApp, hr]
    cases r with
    | app f x h => exact Clsd.stripApp k f _ (hc f (by simp [NRec.kids]))
    | _ => exact hn

theorem Clsd.typeLeaf {n : Nat} (hn : n < s.nodes.size) : typeLeaf2 t n = typeLeaf2 s n ∧ ∀ dm k, typeLeaf2 s n = .bound dm k → dm < s.nodes.size := by
  have h1 := hk.stripPi G (n + 1) n 0 hn
  obtain ⟨r1, hr1, -⟩ := hk.row h1
  have h2 := hk.stripApp G ((NM.L2.stripPi s (n + 1) n 0).1 + 1) _ 0 h1
  obtain ⟨r2, hr2, -⟩ := hk.row h2
  unfold typeLeaf2
  rw [G.stripPi _ _ _ _ hr1, hk.sortOf G h1]
  cases NM.L2.sortOf s (NM.L2.stripPi s (n + 1) n 0).1 with
  | some u => exact ⟨rfl, fun _ _ h => nomatch h⟩
  | none =>
    dsimp only
    unfold headLeaf2
    rw [G.stripApp _ _ _ _ hr2, G.row hr2, hr2]
    cases r2 with
    | bvar i =>
      dsimp only
      split
      · rename_i q
        obtain ⟨h3, h4⟩ := hk.domAt G ((NM.L2.stripPi s (n + 1) n 0).2 - 1 - i) n hn
        rw [h3]
        cases e : NM.L2.domAt s ((NM.L2.stripPi s (n + 1) n 0).2 - 1 - i) n with
        | none => exact ⟨rfl, fun _ _ h => nomatch h⟩
        | some dm => exact ⟨rfl, fun _ _ h => by obtain ⟨rfl, -⟩ := TLeaf2.bound.inj h; exact h4 _ e⟩
      · exact ⟨rfl, fun _ _ h => nomatch h⟩
    | _ => exact ⟨rfl, fun _ _ h => nomatch h⟩
end

/-! ### Only the nodes matter -/

section
variable {s t : State} (h : t.nodes = s.nodes)
include h

theorem nodeRow_nodes (n : Nat) : nodeRow t n = nodeRow s n := by unfold NM.L2.nodeRow; rw [h]

theorem stripPi_nodes : ∀ k n d, stripPi t k n d = stripPi s k n d
  | 0, _, _ => rfl
  | k + 1, n, d => by
    rw [NM.L2.stripPi, NM.L2.stripPi, nodeRow_nodes h]
    split
    · exact stripPi_nodes k _ _
    · rfl

theorem stripApp_nodes : ∀ k n d, stripApp t k n d = stripApp s k n d
  | 0, _, _ => rfl
  | k + 1, n, d => by
    rw [NM.L2.stripApp, NM.L2.stripApp, nodeRow_nodes h]
    split
    · exact stripApp_nodes k _ _
    · rfl

theorem domAt_nodes : ∀ k n, domAt t k n = domAt s k n
  | 0, n => by rw [NM.L2.domAt, NM.L2.domAt, nodeRow_nodes h]
  | k + 1, n => by
    rw [NM.L2.domAt, NM.L2.domAt, nodeRow_nodes h]
    split
    · exact domAt_nodes k _
    · rfl

theorem typeLeaf_nodes (n : Nat) : typeLeaf2 t n = typeLeaf2 s n := by
  unfold typeLeaf2 headLeaf2 NM.L2.sortOf
  simp only [stripPi_nodes h, stripApp_nodes h, nodeRow_nodes h, domAt_nodes h]
end

/-! ### The class of a constant -/

/-- The answer in `t` is that in `s`. -/
def ToT {α : Type} (F : M α) (s t : State) : Prop := ∀ r s', F s = .ok (r, s') → F t = .ok (r, { t with atoms := s'.atoms })

/-- What the class of a constant reads: the constant's type is a node, and the constant its result names is stored. -/
structure HdOK (s : State) (c : Nat) : Prop where
  ty : (s.ct c).ty < s.nodes.size
  hd : ∀ c' ls n, typeLeaf2 s (s.ct c).ty = .const c' ls n → (s.ct c').kind ≠ 0 ∧ (s.ct c').ty < s.nodes.size

section
variable {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {s t : State}

theorem ToT.ret {α : Type} (G : Gro s t) (r : α) : ToT (fun s => .ok (r, s)) s t := fun r' s' h => by
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  rw [G.eta, h1]

theorem ToT.atom {α : Type} (G : Gro s t) {f : NM.L2.Atoms → Except Err (Nat × NM.L2.Atoms)} {g : Nat → M α} (h : ∀ l a, ToT (g l) { s with atoms := a } { t with atoms := a }) :
    ToT (mbind (atomM f) g) s t := fun r s' e => by
  obtain ⟨l, s1, e1, e2⟩ := mbind_ok e
  obtain ⟨a', e3, rfl⟩ := atomM_ok e1
  have q := h l a' r s' e2
  unfold mbind atomM
  rw [G.atoms, e3]
  exact q

theorem zcl2_tr (G : Gro s t) {u i : Nat} : ToT (zcl2 ops cmp u i) s t := .atom G fun l a r s' e => ToT.ret (G.setAtoms a) _ r s' e

theorem headTC2_tr (G : Gro s t) (hk : Clsd s) {c ls n : Nat} (h0 : (s.ct c).kind ≠ 0) (h1 : (s.ct c).ty < s.nodes.size) : ToT (headTC2 ops io cmp c ls n) s t := fun r s' e => by
  have ec := G.ct c (.inl h0)
  have er : resAt t c n = resAt s c n := by unfold resAt; rw [ec, hk.peelSort G h1]
  unfold headTC2 at e ⊢
  rw [ite_eq_right h0] at e
  rw [ec, ite_eq_right h0, G.atoms, er]
  split at e
  · rename_i k1
    rw [ite_eq_left k1]
    split at e
    · rename_i k2
      rw [ite_eq_left k2]
      split at e
      · rename_i q; try rw [q]
        exact ToT.ret G _ r s' e
      · rename_i u q; try rw [q]
        exact ToT.atom G (fun _ a => zcl2_tr (G.setAtoms a)) r s' e
    · rename_i k2; rw [ite_eq_right k2]; exact ToT.ret G _ r s' e
  · rename_i k1; rw [ite_eq_right k1]; exact ToT.ret G _ r s' e

theorem constTC2_tr (G : Gro s t) (hk : Clsd s) {c ls : Nat} (h0 : (s.ct c).kind ≠ 0) (hh : HdOK s c) : ToT (constTC2 ops io cmp c ls) s t := fun r s' e => by
  have ec := G.ct c (.inl h0)
  unfold constTC2 at e ⊢
  rw [ite_eq_right h0] at e
  rw [ec, ite_eq_right h0, G.atoms]
  split at e
  case isFalse k1 => rw [ite_eq_right k1]; exact ToT.ret G _ r s' e
  rename_i k1
  rw [ite_eq_left k1]
  refine ToT.atom G (fun inst a r s' e => ?_) r s' e
  have G := G.setAtoms a
  have hk : Clsd { s with atoms := a } := hk
  obtain ⟨l1, l2⟩ := hk.typeLeaf G hh.ty
  unfold typeNode2 at e ⊢
  rw [l1]
  cases el : typeLeaf2 { s with atoms := a } (s.ct c).ty with
  | slot j n => rw [el] at e; exact ToT.ret G _ r s' e
  | never => rw [el] at e; exact ToT.ret G _ r s' e
  | unk => rw [el] at e; exact ToT.ret G _ r s' e
  | const c' ls' n =>
    rw [el] at e
    obtain ⟨h2, h3⟩ := hh.hd c' ls' n ((typeLeaf_nodes (s := s) (t := { s with atoms := a }) rfl _).symm.trans el)
    exact ToT.atom G (fun _ a => headTC2_tr (G.setAtoms a) hk h2 h3) r s' e
  | bound dm n =>
    rw [el] at e
    dsimp only [leafTC2] at e ⊢
    rw [hk.peelSort G (l2 dm n el)]
    cases q : peelSort { s with atoms := a } n dm with
    | none => rw [q] at e; exact ToT.ret G _ r s' e
    | some u => rw [q] at e; exact zcl2_tr G r s' e

/-- **The class of a constant, unknown too, stays.** -/
theorem CCls.later {c : Nat} {r : Option Bool} (h : CCls ops io cmp s c r) (hl : Later s t) (hk : Clsd s) (h0 : (s.ct c).kind ≠ 0) (hh : HdOK s c) : CCls ops io cmp t c r :=
  fun u hu hc ls hls h1 => by
    obtain ⟨g1, g2⟩ := (hl.up hu).back
    have q := constTC2_tr (ops := ops) (io := io) (cmp := cmp) g2 hk h0 ⟨hh.ty, fun c' ls n q => hh.hd c' ls n ((typeLeaf_nodes (s := s) (t := back s u) rfl _).symm.trans q)⟩ _ _ (h _ g1 hc ls hls h1)
    rwa [g2.eta] at q
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.VCls.later
#print axioms ConPanqueque.Lift.Stores.CCls.later
