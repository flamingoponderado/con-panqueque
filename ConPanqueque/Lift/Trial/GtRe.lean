import ConPanqueque.Lift.Trial.GtOf
import ConPanqueque.Lift.Trial.PkAx

/-!
# Trial: the gate of a compiler-trust constant

`pg_reduce` (**`reduce_wp`**): `Lean.reduceNat` and `Lean.reduceBool` have their pinned types, over the pinned element type, and the value is the identity.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State CtOK' kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

universe w
/-- The test of the identity. -/
def ReE {V : Type w} [ConLeche.SetTheory V] (M : Name → List Nat → V) (c : Name) (v : Expr) : Prop := NM.EqT M 0 [reduceElemTy c] (.app v (reduceCertVar c)) (reduceCertVar c)

theorem ReE.sem {V : Type w} [ConLeche.SetTheory V] {M : Name → List Nat → V} {c : Name} {v : Expr} (h : ReE M c v) (φ : Name → Nat) : Rules.DefEqSem M φ 1 (.app v (reduceCertVar c)) (reduceCertVar c) :=
  NM.EqT.sem h (fun k hk => by
    obtain rfl : k = 0 := by simp at hk; omega
    exact .inr (by simp [reduceCertVar, Expr.fvarLeaves])) φ

section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d r : W} {F T E Y : Expr}

/-- The record at hand and all the pins. -/
def RcR (cv : ConstantVal) (c : Nat) (lpp nlp d : W) (g : State) (s : St σ) (Q : Bst G g s) : Prop :=
  PinC C s.mem Q.fs.atoms Q.fs.nodes Q.I Q.nn G.nnm Q.S.nm ∧ ∃ tn xs, PxRec C s.mem Q.fs.atoms Q.fs.nodes Q.nn cv c tn lpp nlp xs ∧ d = Q.I.N tn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pg_reduce`.** -/
theorem reduce_wp (Y : Gy G) {cv : ConstantVal} {c : Nat} {lpp nlp : W} {v : Expr} (hred : cv.name ∈ reduceOpNames) [hK : Kept GaW R] [hC : Has R CelR] (hz : ∀ q, GaW q → Z q) (hv : ∀ d, NM.Sco d v)
    (h : Blt V Z (And2 R XoT) Q0 P L s') (hr : Blt V Z (RcR cv c lpp nlp d) Q0 P L s') (hb : (b, v) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 114, 101, 100, 117, 99, 101]) [nw c, d, b, lpp, nlp]) (fun _ s2 => (ConstantVal.matchesPin cv (reduceOpCvA cv.name) = true ∧ reduceElemOk G.env cv.name = true) ∧
      Blt V Z (And2 R XoT) Q0 (fun m => P m ∧ ReE m.M cv.name v) L s2) X s' := by
  have kE : Kept EqW R := hK.sub fun _ x => .inl x
  have kV : Kept VtW R := hK.sub fun _ x => .inr x
  have kN : Kept NoW R := kE.no
  have zE : ∀ q, EqW q → Z q := fun q x => hz q (.inl x)
  have zV : ∀ q, VtW q → Z q := fun q x => hz q (.inr x)
  obtain ⟨_, _, Q, -, -, ⟨hp, tn, xs, hR, rfl⟩, -⟩ := hr
  have hx := Q.inv.px hp
  unfold Fd; rw [Nm.F_pg_reduce G.hctx]
  show wp (Nm.l_pg_reduce C _ _ _ _ _) _ _ _
  dsimp only [Nm.l_pg_reduce, Nm.s_pg_reduce]
  obtain ⟨vn, i1, i2⟩ := hx.isName hR (a := 300647710920) (n := reduceNatName) (by simp [pinCells])
  refine wp_ev i1 (wp_retS ?_)
  refine wp_seqI (fun vs s2 => s2 = s' ∧ ∃ f : W, vs = [f, nw c, Q.I.N tn, b, lpp, nlp] ∧ ((f = 0 ∧ cv.name = reduceBoolName) ∨ (f = 1 ∧ cv.name = reduceNatName)))
    (wp_ite (fun e => wp_pure ⟨rfl, 1, rfl, .inr ⟨rfl, i2 e⟩⟩) fun e => wp_pure ⟨rfl, 0, rfl, .inl ⟨rfl, ?_⟩⟩) ?_
  · have : cv.name = reduceNatName ∨ cv.name = reduceBoolName := by simpa [reduceOpNames] using hred
    refine this.resolve_left fun x => e ?_
    obtain ⟨i, j0, j1, j2⟩ := hx.pin.cell 300647710920 reduceNatName (by simp [pinCells])
    rw [Q.inv.inj.name _ _ (hR.name.trans (x.trans j2.symm))]
    exact Option.some.inj (j1.symm.trans i1)
  rintro _ s1 ⟨e, f, rfl, hf⟩
  subst e
  nrm
  refine wp_popS (wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ ∃ r, vs = [r, f, nw c, Q.I.N tn, b, lpp, nlp] ∧ (r ≠ 0 → ConstantVal.matchesPin cv (reduceOpCvA cv.name) = true)) (wp_ite (fun e => ?_) fun e => ?_) ?_)
  · refine wp_call ((hx.matches (X := X) (s1 := s1.dec) (k := 20) hR (List.mem_of_getElem? (i := 13) rfl) (by decide) rfl rfl).imp (fun r s2 ⟨m1, f1, g1⟩ => wp_pure ⟨m1, f1, r, rfl, fun x => ?_⟩) fun _ _ _ x => wp_throw x)
    rw [show reduceOpCvA cv.name = reduceBoolCvA by rw [(hf.resolve_right fun y => absurd (y.1.symm.trans e) (by decide)).2]; rfl]; exact g1 x
  · refine wp_call ((hx.matches (X := X) (s1 := s1.dec) (k := 19) hR (List.mem_of_getElem? (i := 12) rfl) (by decide) rfl rfl).imp (fun r s2 ⟨m1, f1, g1⟩ => wp_pure ⟨m1, f1, r, rfl, fun x => ?_⟩) fun _ _ _ x => wp_throw x)
    rw [show reduceOpCvA cv.name = reduceNatCvA by rw [(hf.resolve_left fun y => e y.1).2]; rfl]; exact g1 x
  rintro _ s2 ⟨m1, f1, r, rfl, g1⟩
  nrm
  refine wp_seqI (fun vs s2 => s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ ∃ r, vs = [r, f, nw c, Q.I.N tn, b, lpp, nlp] ∧ (r ≠ 0 → ConstantVal.matchesPin cv (reduceOpCvA cv.name) = true ∧ reduceElemOk G.env cv.name = true))
    (wp_ite (fun e => wp_pure ⟨m1, f1, r, rfl, fun x => absurd e x⟩) fun r0 => ?_) ?_
  · refine wp_call ((elem_wp hx f (s0 := s2.dec) m1 f1).imp (fun r s3 ⟨m2, f2, g2⟩ => wp_pure ⟨m2, f2, r, rfl, fun x => ⟨g1 r0, ?_⟩⟩) fun _ _ _ x => wp_throw x)
    have g2 := g2 x
    rcases hf with ⟨y, z⟩ | ⟨y, z⟩
    · rw [ite_eq_left y] at g2; rw [z]; exact g2
    · rw [ite_eq_right (by rw [y]; decide)] at g2; rw [z]; exact g2
  rintro _ s3 ⟨m2, f2, r, rfl, g2⟩
  nrm
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => ?_
  have h : Blt V Z (And2 R XoT) Q0 P ((b, v) :: L) s3 := (h.still m2 f2).sub (mem1 hb fun _ hp => hp)
  refine callT (pn_cc_wp (n := boolName) (by decide) h.dec) fun eb s4 h => wp_popS ?_
  refine wp_seqI (fun vs s2 => ∃ et, vs = [et, r, f, nw c, Q.I.N tn, b, lpp, nlp] ∧ Blt V Z (And2 R XoT) Q0 P ((et, reduceElemTy cv.name) :: (b, v) :: L) s2) (wp_ite (fun e => wp_pure ⟨_, rfl, ?_⟩) fun e => ?_) ?_
  · rw [show reduceElemTy cv.name = .const boolName [] by rw [(hf.resolve_right fun y => absurd (y.1.symm.trans e) (by decide)).2]; rfl]; exact h
  · refine callT (pn_cc_wp (n := natName) (by decide) h.dec) fun en s5 h => wp_pure ⟨_, rfl, ?_⟩
    rw [show reduceElemTy cv.name = .const natName [] by rw [(hf.resolve_left fun y => e y.1).2]; rfl]; exact h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp))
  rintro _ s5 ⟨et, rfl, h⟩
  nrm
  refine callT (xo_fvar_wp h.dec (i := 0) (by decide) (T := reduceElemTy cv.name) (.head _)) fun x s6 h => wp_popS ?_
  rw [Fd_ndmk G.hctx]
  refine callT (h.dec.app (F := v) (E := reduceCertVar cv.name) (.tail _ (.tail _ (.head _))) (.head _)) fun ax s7 h => ?_
  have h : Blt V Z (And2 (And2 R (RAr 300648014080 [])) XoT) Q0 P _ s7 := h.re fun _ _ q => ⟨⟨q.1, fun j x hj => by simp at hj⟩, q.2⟩
  obtain ⟨m1, e1, h⟩ := h.pushV zV (a := et) (T := reduceElemTy cv.name) (by decide) (.tail _ (.tail _ (.head _)))
  refine wp_upd (by rw [show (300648014080 : W) = 300648014080 + nw ([] : List W).length <<< (2 : Nat) by decide]; exact e1) (wp_popS ?_)
  have kA : Kept EqW (RAr (G := G) 300648014080 ([] ++ [et])) := RAr.keptE (by simp)
  have kB : Kept NoW (RAr (G := G) 300648014080 ([] ++ [et])) := kA.no
  have hR' : ∀ g s Q, And2 R (RAr (G := G) 300648014080 ([] ++ [et])) g s Q → RAr 300648014080 [et] g s Q := fun _ _ _ q => q.2
  have cT : ∀ d, NM.Sco d (reduceElemTy cv.name) := fun d => by unfold reduceElemTy; split <;> exact sco_c
  refine callT (pg_eqv_wp Y zE hR' (i := 0) (tys := [reduceElemTy cv.name]) (tT := reduceElemTy cv.name) (A := .app v (reduceCertVar cv.name)) (E := reduceCertVar cv.name) h.dec
    (fun k hk => by obtain rfl : k = 0 := by simp at hk; omega
                    exact ⟨et, rfl, .tail _ (.tail _ (.head _))⟩) (by simp) (by decide) (.tail _ (.tail _ (.head _))) (.head _) (.tail _ (.head _)) ⟨cT _, trivial⟩ (cT _) (sco_a (hv _) (sco_v (by simp))) (sco_v (by simp))) fun w s8 h => wp_pure ⟨g2 r0, ?_⟩
  exact ((h.re fun _ _ q => ⟨q.1.1, q.2⟩).sub fun _ hp => .tail _ (.tail _ (.tail _ (.tail _ hp)))).monoP fun _ x => ⟨x.1, x.2⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.reduce_wp
