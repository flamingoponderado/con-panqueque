import ConPanqueque.Lift.Checker.ShInst

/-!
# walks that go into every part

`sc_ag`, `sc_igl` and `sc_ill` call themselves on every part of a term and then make the new one.  **`mcB_wp`**: one proof for what stands between looking up and keeping.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- The terms with parts. -/
def cmp : Expr → Bool | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => true | _ => false

section
variable {σ : Type}

/-- The new term (`x` is: the walk, the key, the slot, the kind, the term, the binders); `G1`, `G4`, `G5` make a projection, an application, a function or a type of functions. -/
noncomputable def mcB (C : Ctx) (rc : W → W → PM σ W) (G1 : W → List W → PM σ SR) (G4 G5 : W → W → List W → PM σ SR) (x : List W) : PM σ SR :=
  if x.getD 3 0 = 12 then PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat) + 4)) fun y => (rc y (x.getD 5 0)).call (fun w => G1 w x) PM.throw
  else PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat))) fun y => (rc y (x.getD 5 0)).call (fun w =>
    if x.getD 3 0 = 4 then PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat) + 4)) fun v => PM.popS List.tail ((rc v (x.getD 5 0)).call (fun w1 => G4 w w1 x) PM.throw)
    else if x.getD 3 0 = 7 then PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat) + 4)) fun v => PM.popS List.tail ((rc v (x.getD 5 0)).call (fun w1 =>
      PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat) + 8)) fun v => PM.popS List.tail ((rc v (x.getD 5 0 + 1)).call (fun w2 =>
        PM.popS List.tail ((Nm.l_sc_mk C 7 w w1 w2).call (fun w3 => PM.pure (SR.norm (w2 :: w1 :: w :: w3 :: x))) PM.throw)) PM.throw)) PM.throw)
    else PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat) + 4)) fun v => PM.popS List.tail ((rc v (x.getD 5 0 + 1)).call (fun w1 => G5 w w1 x) PM.throw)) PM.throw

/-- A projection is made. -/
noncomputable def g1P (C : Ctx) (w : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 4 0 <<< (4 : Nat) + 8)) fun v2 =>
    PM.popS List.tail ((Nm.l_sc_mk C 12 v w v2).call (fun w1 => PM.pure (SR.norm (w :: w1 :: x))) PM.throw)
/-- An application is made. -/
noncomputable def g4P (C : Ctx) (w w1 : W) (x : List W) : PM σ SR := PM.popS List.tail ((Nm.l_sc_mka C w w1).call (fun w2 => PM.pure (SR.norm (w1 :: w :: w2 :: x))) PM.throw)
/-- A function or a type of functions is made. -/
noncomputable def g5P (C : Ctx) (w w1 : W) (x : List W) : PM σ SR := PM.popS List.tail ((Nm.l_sc_mk C (x.getD 3 0) w w1 0).call (fun w2 => PM.pure (SR.norm (w1 :: w :: w2 :: x))) PM.throw)

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-- **The walk itself, called on any part** (with a number below `L`). -/
def RaOk (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (L : Nat) (rc : W → W → PM σ W) : Prop :=
  ∀ (s : St σ) (g : Gs) (k n : Nat) (E : Expr), At p R φ N s g → s.dec.clock < N → k ≤ 65520 → g.D n = some E → Bd E k → n < L → wp (rc (nw n) (nw k)) (Ans p R φ N g (f E k)) X s.dec

def G1Ok (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (G : W → List W → PM σ SR) : Prop :=
  ∀ (s : St σ) (g : Gs) (k e w i : Nat) (sn : Name) (E : Expr) (a y z : W), At p R φ N s g → g.D e = some (.proj sn i E) → g.D w = some (f E k) →
    wp (G (nw w) [a, y, z, nw 12, nw e, nw k]) (Pt p R φ N g (f (.proj sn i E) k) [a, y, z, nw 12, nw e, nw k]) X s

def G4Ok (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (G : W → W → List W → PM σ SR) : Prop :=
  ∀ (s : St σ) (g : Gs) (k e w w1 : Nat) (F Y : Expr) (a y z : W), At p R φ N s g → g.D e = some (.app F Y) → g.D w = some (f F k) → g.D w1 = some (f Y k) →
    wp (G (nw w) (nw w1) [a, y, z, nw 4, nw e, nw k]) (popQ List.tail (Pt p R φ N g (f (.app F Y) k) [a, y, z, nw 4, nw e, nw k])) X s

def G5Ok (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (G : W → W → List W → PM σ SR) : Prop :=
  ∀ (s : St σ) (g : Gs) (k e w w1 t : Nat) (E T B : Expr) (a y z : W), At p R φ N s g → g.D e = some E → (t = 5 ∧ E = .lam T B ∨ t = 6 ∧ E = .forallE T B) → g.D w = some (f T k) → g.D w1 = some (f B (k + 1)) →
    wp (G (nw w) (nw w1) [a, y, z, nw t, nw e, nw k]) (popQ List.tail (Pt p R φ N g (f E k) [a, y, z, nw t, nw e, nw k])) X s

theorem g1_ok (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) : G1Ok p R φ N X f (g1P p.C) := fun s g k e w i sn E a y z hA he hw => by
  obtain ⟨-, i32, a', b', a1', -, a3', d1', d2', -⟩ := hA.inv.rdProj hY.dm he
  refine wp_ev a1' (wp_ev a3' (wp_popS (mk_push hR hA (e := f (.proj sn i E) k) ?_ fun w s' h => ⟨w, rfl, h⟩)))
  rw [hH.proj, d2']; exact mkProj_wp hY hS hA.dec.inv (hφ.same hA.dec.ffi) d1' i32 hw

theorem g4_ok (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) : G4Ok p R φ N X f (g4P p.C) := fun s g k e w w1 F Y a y z hA he hw hw1 =>
  wp_popS (mk_push hR hA (e := f (.app F Y) k) (by rw [hH.app]; exact sc_mka_wp hY hS hA.dec.inv (hφ.same hA.dec.ffi) hw hw1) fun w s' h => ⟨w, rfl, h⟩)

theorem g5_ok (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) : G5Ok p R φ N X f (g5P p.C) := fun s g k e w w1 t E T B a y z hA he hE hw hw1 =>
  wp_popS (mk_push hR hA (e := f E k) (by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hH.lam]; exact mkLam_wp hY hS hA.dec.inv (hφ.same hA.dec.ffi) hw hw1
    · rw [hH.pi]; exact mkPi_wp hY hS hA.dec.inv (hφ.same hA.dec.ffi) hw hw1) fun w s' h => ⟨w, rfl, h⟩)

theorem Pt.up {g g' : Gs} {e : Expr} {x : List W} {r : SR} {s : St σ} (h : Pt p R φ N g' e x r s) (hu : Up g g') : Pt p R φ N g e x r s := by
  cases r <;> first | exact h.elim | (obtain ⟨w, rfl, h⟩ := h; exact ⟨w, rfl, h.up hu⟩)
theorem Pt.upT {g g' : Gs} {e : Expr} {x : List W} {r : SR} {s : St σ} (h : popQ List.tail (Pt p R φ N g' e x) r s) (hu : Up g g') : popQ List.tail (Pt p R φ N g e x) r s := by
  cases r <;> first | exact h.elim | exact Pt.up (r := .norm _) h hu

theorem mcB_wp (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) {Bd : Expr → Nat → Prop} (hD : Dn Bd) {rc : W → W → PM σ W} {G1 : W → List W → PM σ SR} {G4 G5 : W → W → List W → PM σ SR}
    {L : Nat} (hrc : RaOk p R φ N X f Bd L rc) (h1 : G1Ok p R φ N X f G1) (h4 : G4Ok p R φ N X f G4) (h5 : G5Ok p R φ N X f G5) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e k : Nat} {E : Expr} {t : W} (he : g.D e = some E)
    (ht : ld8 p.C s.mem (nw e <<< (4 : Nat) + 12) = some t) (hE : cmp E = true) (hk : k < 65520) (hb : Bd E k) (hL : e < L) (a y z : W) :
    wp (mcB p.C rc G1 G4 G5 [a, y, z, t, nw e, nw k]) (Pt p R φ N g (f E k) [a, y, z, t, nw e, nw k]) X s := by
  have hC := hY.dm
  have hk1 : nw k + 1 = nw (k + 1) := by rw [show (1 : W) = nw 1 from rfl, nw_add]
  have ne : ∀ {a b : Nat}, a < 2 ^ 8 → b < 2 ^ 8 → a ≠ b → nw a ≠ nw b := fun h1 h2 h => nw_ne (by omega) (by omega) h
  unfold mcB
  cases E with
  | fvar | sort | const | lit | bvar => exact nomatch hE
  | proj sn i E =>
    obtain ⟨e1, -, a1, b1, r1, r2, r3, d1, d2, d3, lt⟩ := hA.inv.rdProj hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    refine wp_pos rfl (wp_ev r2 (wp_callN (Q' := Ans p R φ N g (f E k)) hA.clk (fun hc => hrc s g k b1 E hA hc (by omega) d3 (hD.proj hb) (by omega)) ?_))
    rintro _ s1 - ⟨g1, x, rfl, x1, x2, x3⟩
    exact (h1 s1 g1 k e x i sn E a y z x2 (x3.D _ _ he) x1).imp (fun _ _ h => h.up x3) fun _ _ _ x => x
  | app F Y =>
    obtain ⟨e1, a1, b1, c1, r1, r2, r3, d1, d2, d3, lt, -⟩ := hA.inv.rdApp hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2'⟩ := hD.app hb
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_callN (Q' := Ans p R φ N g (f F k)) hA.clk (fun hc => hrc s g k a1 F hA hc (by omega) d1 b1' (by omega)) ?_))
    rintro _ s1 - ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', c', -, a2', -, -, d2', -, -, lt'⟩ := x2.inv.rdApp hC (x3.D _ _ he)
    refine wp_pos rfl (wp_ev a2' (wp_popS (wp_callN (Q' := Ans p R φ N g1 (f Y k)) x2.clk (fun hc => hrc s1 g1 k b' Y x2 hc (by omega) d2' b2' (by omega)) ?_)))
    rintro _ s2 - ⟨g2, y', rfl, y1, y2, y3⟩
    exact (h4 s2 g2 k e x y' F Y a y z y2 (y3.D _ _ (x3.D _ _ he)) (y3.D _ _ x1) y1).imp (fun _ _ h => Pt.upT h (x3.trans y3)) fun _ _ _ x => x
  | lam T B =>
    obtain ⟨e1, a1, b1, r1, r2, d1, d2, lt, -⟩ := hA.inv.rdLam hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2'⟩ := hD.lam hb
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_callN (Q' := Ans p R φ N g (f T k)) hA.clk (fun hc => hrc s g k a1 T hA hc (by omega) d1 b1' (by omega)) ?_))
    rintro _ s1 - ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', -, a2', -, d2', -, lt'⟩ := x2.inv.rdLam hC (x3.D _ _ he)
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev a2' (wp_popS (wp_callN (Q' := Ans p R φ N g1 (f B (k + 1))) x2.clk (fun hc => ?_) ?_))))
    · simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hk1]; exact hrc s1 g1 (k + 1) b' B x2 hc (by omega) d2' b2' (by omega)
    rintro _ s2 - ⟨g2, y', rfl, y1, y2, y3⟩
    exact (h5 s2 g2 k e x y' 5 _ T B a y z y2 (y3.D _ _ (x3.D _ _ he)) (.inl ⟨rfl, rfl⟩) (y3.D _ _ x1) y1).imp (fun _ _ h => Pt.upT h (x3.trans y3)) fun _ _ _ x => x
  | forallE T B =>
    obtain ⟨e1, a1, b1, r1, r2, d1, d2, lt, -⟩ := hA.inv.rdPi hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2'⟩ := hD.pi hb
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_callN (Q' := Ans p R φ N g (f T k)) hA.clk (fun hc => hrc s g k a1 T hA hc (by omega) d1 b1' (by omega)) ?_))
    rintro _ s1 - ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', -, a2', -, d2', -, lt'⟩ := x2.inv.rdPi hC (x3.D _ _ he)
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev a2' (wp_popS (wp_callN (Q' := Ans p R φ N g1 (f B (k + 1))) x2.clk (fun hc => ?_) ?_))))
    · simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hk1]; exact hrc s1 g1 (k + 1) b' B x2 hc (by omega) d2' b2' (by omega)
    rintro _ s2 - ⟨g2, y', rfl, y1, y2, y3⟩
    exact (h5 s2 g2 k e x y' 6 _ T B a y z y2 (y3.D _ _ (x3.D _ _ he)) (.inr ⟨rfl, rfl⟩) (y3.D _ _ x1) y1).imp (fun _ _ h => Pt.upT h (x3.trans y3)) fun _ _ _ x => x
  | letE T V B =>
    obtain ⟨e1, a1, b1, c1, r1, r2, r3, d1, d2, d3, lt, -⟩ := hA.inv.rdLet hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2', b3'⟩ := hD.letE hb
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_callN (Q' := Ans p R φ N g (f T k)) hA.clk (fun hc => hrc s g k a1 T hA hc (by omega) d1 b1' (by omega)) ?_))
    rintro _ s1 - ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', c', -, a2', -, -, d2', -, -, lt', -⟩ := x2.inv.rdLet hC (x3.D _ _ he)
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_pos rfl (wp_ev a2' (wp_popS (wp_callN (Q' := Ans p R φ N g1 (f V k)) x2.clk (fun hc => hrc s1 g1 k b' V x2 hc (by omega) d2' b2' (by omega)) ?_))))
    rintro _ s2 - ⟨g2, y', rfl, y1, y2, y3⟩
    obtain ⟨-, a'', b'', c'', -, -, a3', -, -, d3', -, -, lt''⟩ := y2.inv.rdLet hC (y3.D _ _ (x3.D _ _ he))
    refine wp_ev a3' (wp_popS (wp_callN (Q' := Ans p R φ N g2 (f B (k + 1))) y2.clk (fun hc => ?_) ?_))
    · simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hk1]; exact hrc s2 g2 (k + 1) c'' B y2 hc (by omega) d3' b3' (by omega)
    rintro _ s3 - ⟨g3, z', rfl, z1, z2, z3⟩
    exact wp_popS (mk_push hR z2 (e := f (.letE T V B) k) (by rw [hH.letE]; exact mkLet_wp hY hS z2.dec.inv (hφ.same z2.dec.ffi) (z3.D _ _ (y3.D _ _ x1)) (z3.D _ _ y1) z1) fun w s' h => ⟨w, rfl, h.up ((x3.trans y3).trans z3)⟩)
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.mcB_wp
#print axioms ConPanqueque.Lift.Sh.g1_ok
#print axioms ConPanqueque.Lift.Sh.g5_ok
