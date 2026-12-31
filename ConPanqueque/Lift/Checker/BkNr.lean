import ConPanqueque.Lift.Checker.BkAsq
import ConPanqueque.Lift.Checker.PkNames

/-!
# the rules for the names of a block's constants

**`Kx.nameRules`**: `rk_name_rules` lets a name pass that is no certified operation, no compiler-trust name and not
`sorryAx`, and at which a literal's shape is kept (`litShapeOk`): the tests of `checkConstantVal` on the name.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The literals' names, with the shape of each. -/
def litPr : List (Name × Nat) := [(natName, 1), (natZeroName, 2), (natSuccName, 3), (stringName, 1), (stringOfByteArrayName, 4), (listName, 5), (listNilName, 6), (listConsName, 7), (byteArrayName, 1), (byteArrayMkName, 8), (arrayName, 5), (arrayMkName, 9), (uint8Name, 1), (uint8OfNatName, 10)]

/-- After `i` of the tests the code of `n` is `k`. -/
def LcP (n : Name) (k i : Nat) : Prop := k ≤ 18 ∧ (k = 0 → ∀ p ∈ litPr.take i, n ≠ p.1) ∧ (k ≠ 0 → (n, k) ∈ litPr)

theorem LcP.zero (n : Name) : LcP n 0 0 := ⟨by decide, fun _ _ h => (nomatch h), fun h => absurd rfl h⟩

theorem LcP.hit {n m : Name} {k i : Nat} (h : litPr[i]? = some (m, k)) (h1 : k ≤ 18) (h2 : k ≠ 0) (e : n = m) : LcP n k (i + 1) :=
  ⟨h1, fun q => absurd q h2, fun _ => e ▸ List.mem_of_getElem? h⟩

theorem LcP.miss {n m : Name} {k z i : Nat} (h0 : LcP n z i) (h : litPr[i]? = some (m, k)) (e : n ≠ m) : LcP n z (i + 1) :=
  ⟨h0.1, fun q p hp => by
    rw [List.take_add_one, h] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h0.2.1 q p hp
    · obtain rfl := List.mem_singleton.1 hp; exact e, h0.2.2⟩

set_option maxRecDepth 8000 in
/-- **`pn_lit_code`**: the number of the shape. -/
theorem litcode_at (hA : DomAll C) {A : Atoms} {s : St σ} {c : Nat} (h : CellK C s.mem A c) :
    wp (Nm.l_pn_lit_code C (nw c)) (fun w s' => s' = s ∧ ∃ k, w = nw k ∧ LcP (A.name c) k 14) X s := by
  dsimp only [Nm.l_pn_lit_code, Nm.s_pn_lit_code]
  obtain ⟨v, u, e⟩ := h 68719477248 natName (by simp [pinCells])
  refine wp_ev u (wp_retS ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 1) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨1, rfl, .hit (i := 0) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨0, rfl, (LcP.zero _).miss (i := 0) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477256 natZeroName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 2) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨2, rfl, .hit (i := 1) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 1) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477264 natSuccName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 3) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨3, rfl, .hit (i := 2) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 2) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477400 stringName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 4) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨1, rfl, .hit (i := 3) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 3) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477408 stringOfByteArrayName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 5) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨4, rfl, .hit (i := 4) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 4) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477472 listName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 6) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨5, rfl, .hit (i := 5) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 5) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477480 listNilName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 7) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨6, rfl, .hit (i := 6) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 6) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477488 listConsName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 8) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨7, rfl, .hit (i := 7) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 7) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477424 byteArrayName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 9) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨1, rfl, .hit (i := 8) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 8) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477432 byteArrayMkName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 10) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨8, rfl, .hit (i := 9) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 9) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477440 arrayName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 11) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨5, rfl, .hit (i := 10) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 10) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477448 arrayMkName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 12) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨9, rfl, .hit (i := 11) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 11) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477456 uint8Name (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 13) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨1, rfl, .hit (i := 12) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 12) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  obtain ⟨v, u, e⟩ := h 68719477464 uint8OfNatName (by simp [pinCells])
  refine wp_ev u (show wp _ _ _ _ from ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [nw z, nw c] ∧ LcP (A.name c) z 14) ∧ s' = s) (wp_ite (fun q => wp_pure ⟨⟨10, rfl, .hit (i := 13) rfl (by decide) (by decide) (e.1 q)⟩, rfl⟩) fun q => wp_pure ⟨⟨z, rfl, z0.miss (i := 13) rfl fun x => q (e.2 x)⟩, rfl⟩) ?_
  clear v u e z z0
  rintro vs s ⟨⟨z, rfl, z0⟩, rfl⟩
  exact wp_pure ⟨rfl, z, rfl, z0⟩

/-- **A name without a shape.** -/
theorem litShape_none {cv : ConstantVal} (h : ∀ p ∈ litPr, cv.name ≠ p.1) : litShapeOk (.axiomInfo cv) = true := by
  simp only [litPr, List.forall_mem_cons] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2, d3, d4, d5, -⟩ := h
  have e : (ConstantInfo.axiomInfo cv).name = cv.name := rfl
  simp only [litShapeOk, e, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8,
    ite_eq_right c9, ite_eq_right d1, ite_eq_right d2, ite_eq_right d3, ite_eq_right d4, ite_eq_right d5]

set_option maxRecDepth 8000 in
/-- **A name at its shape.** -/
theorem litShape_at {cv : ConstantVal} {k : Nat} (h : (cv.name, k) ∈ litPr) (hs : ShOk k cv) : litShapeOk (.axiomInfo cv) = true := by
  obtain ⟨n, ls, t⟩ := cv
  obtain ⟨h1, h2⟩ := hs
  have h1 : ls.length = shN k := h1
  have h2 : t = shE (ls.headD .anonymous) k := h2
  subst h2
  have l0 : shN k = 0 → ls = [] := fun e => List.eq_nil_of_length_eq_zero (h1.trans e)
  have l1 : shN k = 1 → ∃ p, ls = [p] := fun e => List.length_eq_one_iff.1 (h1.trans e)
  simp only [litPr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | (obtain rfl := l0 rfl; decide +kernel)
    | (obtain ⟨p, rfl⟩ := l1 rfl
       simp [litShapeOk, ConstantInfo.name, ConstantInfo.toConstantVal, shE, listTyOk, listNilTyOk, listConsTyOk, arrayTyOk, arrayMkTyOk, natName, natZeroName, natSuccName, stringName, stringOfByteArrayName, listName, listNilName, listConsName, byteArrayName, byteArrayMkName, arrayName, arrayMkName, uint8Name, uint8OfNatName])

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem pinA_vol {q : W} (h : PinB q) : ¬ VolA q := by
  obtain ⟨h, h'⟩ := h
  rintro (h1 | (h1 | h1) | h1 | h1)
  · unfold PinA at h; unfold BvW at h1; omega
  · rcases h1 with h1 | (h1 | h1) | h1
    · have := h1.num; unfold PinA at h; omega
    · have a1 : (rwD : W).toNat = 68719483072 := by decide
      have a2 : (rwP : W).toNat = 179048546304 := by decide
      unfold T64.Own at h1; unfold PinA at h; omega
    · have a1 : (pnD : W).toNat = 68719483712 := by decide
      have a2 : (pnP : W).toNat = 226427404288 := by decide
      unfold T64.Own at h1; unfold PinA at h; omega
    · unfold PinA at h; omega
  · subst h1; revert h; unfold PinA; decide
  · unfold PinA at h; unfold BuW at h1; omega
  · unfold PinA at h; unfold StX at h1; omega

/-- The cells of the names stay while the gates' tables may change. -/
theorem CelR.keptB {Z : W → Prop} (hz : ∀ q, PinB q → ¬ Z q) : Kept Z (CelR (G := G)) := ⟨fun Q Q' h r a n hx => by
  obtain ⟨i, i1, i2, i3⟩ := r a n hx
  have hp := pinCells_atB _ hx
  exact ⟨i, i1, (ld64_congr' (h.mem _ (fun q => by
    unfold QuW at q; have hp := hp.1; unfold PinA at hp
    rcases q with q | q | q | q | q
    · have q := q.1; unfold NW at q; omega
    · have := q.num'; omega
    · omega
    · omega
    · omega) (hz _ hp) hp.1.g.1)).trans i2, by rw [h.name]; exact i3⟩⟩

/-- **The cells of the watched names.** -/
def Kx.Wc (x : Kx V G g0 s) : Prop := CelR x.g s x.Q

theorem Kx.Le.wc {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) (hc : x.Wc) : y.Wc := (CelR.keptB fun _ => pinA_vol).keep _ _ h.q hc

/-- **Back from a step of the gates that may use the store of the shapes.** -/
theorem Kx.backB (x : Kx V G g0 s) {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)} (h : Blt V BuW R x.Q P L s') (hR : ∀ g s Q, R g s Q → XoT g s Q) :
    ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ (∀ p ∈ L, y.D p.1 p.2) ∧ (∀ m, y.P m → P m) ∧ y.top = x.top ∧ R y.g s' y.Q := by
  obtain ⟨g', sg, Q', hq, h1, h2, h3⟩ := h
  have hm : ∀ q, BvW q → s'.mem q = s.mem q := fun q q1 => h1.mem q q1.nqu (fun x => by unfold BvW at q1; unfold BuW at x; omega) q1.g
  refine ⟨⟨g', _, _, Q', x.top, x.qp.seq hq, fun t ht => ?_, (hm _ (by unfold BvW; decide)).trans x.topE, x.t8, x.tl, x.th, x.gh, x.sea.move h1.den fun a ha => hm a ha.bv⟩,
    fun k => ⟨h1.mono fun q hq => .inr (.inr (.inl hq)), fun _ p => p.1, Nat.le_refl _, fun q q1 _ => hm q (.arn q1), fun q q1 _ => hm q q1.bk, fun _ => rfl⟩, h3, fun _ p => p.2, rfl, h2⟩
  refine (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) fun a ha => hm a ?_
  have := mOwn ht ha
  unfold BvW; omega

/-- What the rules for a name say. -/
def NmrOk (n : Name) (ps : List Name) (t : Expr) : Prop := natOpName n = false ∧ n ∉ reduceOpNames ∧ n ≠ sorryAxName ∧ litShapeOk (.axiomInfo ⟨n, ps, t⟩) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`rk_name_rules`**, for a constant that is no definition, opaque constant or axiom. -/
theorem Kx.nameRules (x : Kx V G g0 s) (hc : x.Wc) {c : Nat} (hn : c < G.nnm) {ty lpp nlp : W} {t : Expr} {Lp : List W} (ht : x.D ty t) (hL : LpB C s.mem lpp nlp Lp) (hl : ∀ w ∈ Lp, w.toNat < 2 ^ 27) :
    wp (Nm.l_rk_name_rules C (nw c) ty lpp nlp 0) (fun _ s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ NmrOk (x.Q.fs.atoms.name c) (nms x.Q.fs.atoms Lp) t) X s := by
  have hN : NamC C s.mem x.Q.fs.atoms G.nnm := x.Q.inv.nam
  have hbd := hN.bd
  obtain ⟨pw, hw, hs⟩ := hN.watch c hn
  dsimp only [Nm.l_rk_name_rules, Nm.s_rk_name_rules]
  refine wp_ev hw (wp_ite (fun q => wp_pure ⟨x, fun _ => .refl _, rfl, ?_⟩) fun hw0 => wp_retS ?_)
  · obtain ⟨h1, h2⟩ := hs q
    simp only [watchedNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    simp only [NM.L2.special, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := h1
    refine ⟨b2, ?_, h2.2.2.2.2.2.1, litShape_none ?_⟩
    · simp only [reduceOpNames, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact h2.2.2.2.2.2.2
    · simp only [litPr, List.forall_mem_cons]
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2, d3, d4, d5, fun _ h => nomatch h⟩
  have hK : ∀ {s2 : St σ} (y : Kx V G g0 s2), y.Wc → y.Q.fs.atoms.name = x.Q.fs.atoms.name → CellK C s2.mem x.Q.fs.atoms c := fun y hy e a n ha => by
    obtain ⟨i, i1, i2, i3⟩ := hy a n ha
    exact ⟨nw i, i2, fun q => by rw [nw_inj (by omega) (by omega) q, ← e, i3], fun q => by rw [hN.inj c i hn i1 (q.trans (by rw [← e, i3]))]⟩
  refine wp_seqS (show wp (ite ((0 : W) &&& 1 = 0) _ _) _ _ _ from ?_)
  refine wp_ite (fun _ => ?_) fun q => absurd (by decide) q
  refine wp_call ((class_nm (s := s.dec) G.hA (hK (s2 := s) x hc rfl) hw hw0).imp (fun k s2 ⟨h2, hk⟩ => ?_) fun _ _ _ x => wp_throw x)
  refine wp_ite (fun q2 => wp_pure ?_) fun _ => wp_throw (G.hE _ _)
  have k0 : natOpName (x.Q.fs.atoms.name c) = false := by
    subst q2
    rcases hk with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    all_goals exact absurd h (by decide)
  obtain ⟨m2, f2⟩ := h2
  have m2 : s2.mem = s.mem := m2
  have hK2 : CellK C s2.mem x.Q.fs.atoms c := by rw [m2]; exact hK x hc rfl
  refine wp_seqS (show wp (ite ((0 : W) &&& 2 = 0) _ _) _ _ _ from ?_)
  refine wp_ite (fun _ => ?_) fun q => absurd (by decide) q
  refine wp_call ((isreduce_nm (s := s2.dec) G.hA hK2).imp (fun k1 s3 h3 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨rfl, hd⟩ := h3
  refine wp_ite (fun q4 => wp_pure ?_) fun _ => wp_throw (G.hE _ _)
  have hd := hd.1 q4
  obtain ⟨v, u, n⟩ := hK2 68719477536 sorryAxName (by simp [pinCells])
  refine wp_seqS (show wp (ite ((0 : W) &&& 4 = 0) _ _) _ _ _ from ?_)
  refine wp_ite (fun _ => wp_ev (a := v) (by exact u) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q6 => wp_pure ?_)) fun q => absurd (by decide) q
  have hsr : x.Q.fs.atoms.name c ≠ sorryAxName := fun e => q6 (n.2 e)
  refine wp_popS ?_
  refine wp_seqI (fun vs s3 => s3 = s2.dec ∧ ∃ p, p < 2 ^ 27 ∧ vs = [nw p, nw c, ty, lpp, nlp, 0] ∧ (Lp ≠ [] → x.Q.fs.atoms.name p = (nms x.Q.fs.atoms Lp).headD .anonymous)) ?_ ?_
  · refine show wp (ite (nlp = 0) _ _) _ _ _ from wp_ite (fun e => wp_pure ⟨rfl, 0, by decide, rfl, fun q => ?_⟩) fun e => ?_
    · exact absurd (List.eq_nil_of_length_eq_zero (hL.len.symm.trans (by rw [e]; rfl))) q
    · obtain ⟨w0, L, rfl⟩ : ∃ w0 L, Lp = w0 :: L := by
        cases Lp with
        | nil => exact absurd (BitVec.eq_of_toNat_eq (hL.len.trans rfl)) e
        | cons w0 L => exact ⟨_, _, rfl⟩
      have e0 : ld32 C s2.mem lpp = some w0 := by
        rw [m2]
        have := hL.ids.2 0 (by simp)
        have q : ad4 lpp 0 = lpp := by unfold ad4 nw; simp
        rw [q] at this; exact this
      have hw := hl _ (.head _)
      refine wp_ev (a := w0) (by exact e0) (wp_pure ⟨rfl, w0.toNat, hw, ?_, fun _ => rfl⟩)
      rw [show nw w0.toNat = w0 by unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  rintro _ s3 ⟨rfl, p, hp, rfl, hp1⟩
  show wp (PM.call (Fd C Nm.prog _ [nw c, nlp, nw p, ty]) _ _) _ _ _
  unfold Fd; rw [Nm.F_pn_lit_shape G.hctx]
  show wp (PM.call (Nm.l_pn_lit_shape C (nw c) nlp (nw p) ty) _ _) _ _ _
  dsimp only [Nm.l_pn_lit_shape, Nm.s_pn_lit_shape]
  obtain ⟨y, y1, y2⟩ : ∃ y : Kx V G g0 s2.dec.dec.dec, (∀ k, x.Le k NoW y) ∧ y.top = x.top := ⟨x.still m2 f2, fun k => x.le_still (s' := s2.dec.dec.dec) m2 f2, rfl⟩
  refine wp_call (wp_retS (wp_call ((litcode_at (s := s2.dec.dec.dec) G.hA hK2).imp (fun w s4 h4 => ?_) fun _ _ _ x => wp_throw (wp_throw x))))
  obtain ⟨rfl, k, rfl, hk1, hk2, hk3⟩ := h4
  refine wp_ite (fun e => wp_pure (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨y, y1, y2, k0, hd, hsr, litShape_none ?_⟩)) fun e => ?_
  · exact hk2 (nw_inj (b := 0) (by omega) (by decide) e)
  have hk0 : k ≠ 0 := fun q => e (by rw [q]; rfl)
  have nl : nlp = nw Lp.length := by rw [← hL.len]; unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have nl32 : Lp.length < 2 ^ 32 := by have := hL.ln; omega
  rw [nl]
  refine wp_popS ?_
  have k1 : Kept BuW (CelR (G := G)) := CelR.kept fun _ h1 h2 => by unfold PinA at h1; unfold BuW at h2; omega
  have k2 : Kept BuW (XoT (G := G)) := ⟨fun Q Q' h r => r.imp fun _ q => q.frame (mLay G.hA _ (.head _)) fun a ha => h.mem a (by have := ownXO ha; exact BvW.nqu (by unfold BvW; omega)) (fun z => by have := ownXO ha; unfold BuW at z; omega) (by have := ownXO ha; unfold AreaG; omega)⟩
  have k3 : Kept BuW (And2 (CelR (G := G)) (And2 NoR XoT)) := inferInstance
  have hb : Blt V BuW (And2 (CelR (G := G)) (And2 NoR XoT)) y.Q (fun _ => True) [(ty, t)] s2.dec.dec.dec := ⟨y.g, [], y.Q, .nil fun _ => trivial, .refl _, ⟨(y1 0).wc hc, trivial, y.tab _ (.head _)⟩, one_mem ((y1 0).den ht)⟩
  refine wp_call ((pn_shape_wp (X := X) (fun _ h => h) hb.dec (k := k) (p := p) (n := Lp.length) (by omega) hk1 (by omega) nl32 (.head _)).imp (fun r s5 ⟨r1, r2⟩ => wp_pure (wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => wp_pure ?_)) fun _ _ _ x => wp_throw (wp_throw x))
  obtain ⟨z, z1, -, -, z2, -⟩ := y.backB r2 fun _ _ _ h => h.2.2
  obtain ⟨t1, t2⟩ := r1 r0
  refine ⟨z, fun k => (y1 k).trans (z1 k) (Nat.le_refl _), z2.trans y2, k0, hd, hsr, litShape_at (hk3 hk0) ⟨?_, ?_⟩⟩
  · show (nms _ _).length = _; unfold nms; rw [List.length_map]; exact t1
  · show t = _
    have en : y.Q.fs.atoms.name p = x.Q.fs.atoms.name p := by rw [(y1 0).q.name]
    rw [t2, en]
    by_cases ne : Lp = []
    · exact shE_p (by rw [← t1, ne]; rfl) (by omega) hk1 _ _
    · rw [hp1 ne]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.litShape_at
#print axioms ConPanqueque.Lift.Front.Kx.nameRules
