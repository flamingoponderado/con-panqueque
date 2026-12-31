import ConPanqueque.Lift.Trial.BkLf

/-!
# Trial: the term operations of the block checker

`xo_lift`, `xo_instl`, `xo_inst1` compute `liftLooseBVars`, `instantiateLift` and `instantiateLift` at one
term.  **`Kx.walk`**: a walk with an empty memo, called while a block is checked.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (Des opLift opInst)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

set_option maxRecDepth 8000 in
/-- **A walk is called.** -/
theorem Kx.walk (y : Kx V G g0 s) {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} (hR : R y.g s.dec y.dec.Q) {F : Nat → Option (Nat → Expr → Expr → Prop)} {op N c : W} {t : Expr} {Φ : Nat → Expr → Expr → Prop}
    (h0 : T64.Map64 C s.mem tXO.d tXO.p tXO.cap fun _ => 0) (hd : y.D N t) (hc : c.toNat < 2 ^ 28) (hgo : GoOk V (TbW tXO) R F y.dec.Q (fun _ => True) op Φ) {α : Type} {κ : W → PM σ α} {Q : α → St σ → Prop}
    (hk : ∀ w s2 (z : Kx V G g0 s2) t', (∀ k, y.Le k NoW z) → z.top = y.top → Φ c.toNat t t' → z.D w t' → wp (κ w) Q X s2) : wp (PM.call (Fd C Nm.prog (nm [114, 119, 95, 103, 111]) [op, N, c]) κ PM.throw) Q X s :=
  wp_call ((hgo (y.dec.viaR hR F h0 (L := [(N, t)]) (one_mem (y.le_dec (k := 0) (Z := NoW) |>.den hd))) (.head _) hc).imp (fun w s2 ⟨t', h1, h2⟩ => by
    obtain ⟨z, z1, z2, z3⟩ := y.dec.backR h2
    exact hk w s2 z t' (fun k => y.le_dec.trans (z1 k) (Nat.le_refl _)) z3 h1 (z2 _ (.head _))) fun _ _ _ q => wp_throw q)

/-- The words of `T_XO` and the cells of the parameters. -/
theorem xp_ne {q a : W} (h : TbW tXO q) (h1 : 68719478272 ≤ a.toNat) (h2 : a.toNat < 68719478336) : q ≠ a := fun e => by subst e; have := ownXO h; omega

/-- **A parameter is set.** -/
theorem Kx.par (y : Kx V G g0 s) (a v : W) (h8 : a.toNat % 8 = 0) (h1 : 68719478288 ≤ a.toNat) (h2 : a.toNat < 68719478336) (h0 : T64.Map64 C s.mem tXO.d tXO.p tXO.cap fun _ => 0) : ConPanqueque.Lift.st64 C s.mem a v = some (upd1 s.mem a v) ∧
    ∃ z : Kx V G g0 (⟨upd1 s.mem a v, s.clock, s.ffi⟩ : St σ), (∀ k, y.Le k NoW z) ∧ z.top = y.top ∧ T64.Map64 C (upd1 s.mem a v) tXO.d tXO.p tXO.cap fun _ => 0 := by
  have hp : ¬ Pst a := by unfold Pst; omega
  have hq := fun k => y.st64 (Z := NoW) (k := k) (v := v) h8 (by unfold Pln Cel BvW; omega) (by unfold Arn; omega) fun x => absurd x hp
  obtain ⟨e, z, z1, z2, -⟩ := hq y.top
  refine ⟨e, z, fun k => { z1 with ar := fun q q1 _ => upd1_ne _ _ fun e => ?_ }, z2, h0.frame (layXO G.hA) fun q hq => upd1_ne _ _ (xp_ne hq (by omega) h2)⟩
  subst e; unfold Arn at q1; omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **`xo_lift`** is `liftLooseBVars`. -/
theorem Kx.xlift (x : Kx V G g0 s) {e a c : W} {t : Expr} (hd : x.D e t) : wp (Nm.l_xo_lift C e a c) (x.Ret NoW (IsN (t.liftLooseBVars a.toNat c.toNat))) X s := by
  dsimp only [Nm.l_xo_lift, Nm.s_xo_lift]
  refine wp_ite (fun e0 => wp_pure ⟨x, .refl _, ?_⟩) fun _ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun a1 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun c1 => ?_
  · subst e0; show x.D _ (Expr.liftLooseBVars 0 _ _); rw [lift_zero]; exact hd
  have a1 : a.toNat < 65536 := Nat.lt_of_not_le fun q => a1 (BitVec.le_def.2 q)
  have c1 : c.toNat < 4096 := Nat.lt_of_not_le fun q => c1 (BitVec.le_def.2 q)
  refine wp_retS (wp_seqS (wp_call (x.dec.clear.imp (fun _ s2 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  nrm
  have ec : (c ||| a <<< (12 : Nat)).toNat = c.toNat + 4096 * a.toNat := by
    have e1 : (a <<< (12 : Nat)).toNat = 2 ^ 12 * a.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [BitVec.toNat_or, e1, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  refine y.walk (R := NoR) trivial (F := fun n => if n = 1 then some opLift else none) y3 ((xy 0).den hd) (by rw [ec]; omega) (go_lift (fun _ q => q) rfl) fun w s3 z t' z1 _ h1 h2 => wp_pure ⟨z, (xy _).trans (z1 _) (Nat.le_refl _), ?_⟩
  have h1 : t' = Expr.liftLooseBVars _ _ _ := h1
  rw [ec, show (c.toNat + 4096 * a.toNat) / 4096 = a.toNat by omega, show (c.toNat + 4096 * a.toNat) % 4096 = c.toNat by omega] at h1
  exact h1 ▸ h2

theorem Kx.Ts.arrR {x : Kx V G g0 s} {p : W} {vs : List Expr} (h : x.Ts p vs) (h0 : vs ≠ []) : ArrR p vs x.g s x.Q := by
  obtain ⟨ws, h1, h2, h3⟩ := h
  have hl : 0 < vs.length := List.length_pos_iff.2 h0
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := h1 0 (by omega)
  exact ⟨⟨a1, a2, by have := x.th; omega⟩, fun j hj => ⟨ws[j]'(by omega), (h1 j (by omega)).2, h3 j (by omega) hj⟩⟩

theorem inst_nil : ∀ (t : Expr) (d : Nat), t.instantiateLift [] d = t := by
  intro t
  induction t with
  | bvar i =>
    intro d
    rw [Expr.instantiateLift]
    split
    · rfl
    · rw [dite_eq_right (by simp)]; rfl
  | fvar | sort | const | lit => intro _; rfl
  | app f a h1 h2 | lam f a h1 h2 | forallE f a h1 h2 => intro d; rw [Expr.instantiateLift, h1, h2]
  | letE T v b h1 h2 h3 => intro d; rw [Expr.instantiateLift, h1, h2, h3]
  | proj s i e h1 => intro d; rw [Expr.instantiateLift, h1]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **`xo_instl`** is `instantiateLift`. -/
theorem Kx.instl (x : Kx V G g0 s) {e p : W} {t : Expr} {vs : List Expr} (hd : x.D e t) (hv : x.Ts p vs) (hl : vs.length < 2 ^ 32) : wp (Nm.l_xo_instl C e p (nw vs.length)) (x.Ret NoW (IsN (t.instantiateLift vs))) X s := by
  dsimp only [Nm.l_xo_instl, Nm.s_xo_instl]
  refine wp_ite (fun e0 => wp_pure ⟨x, .refl _, ?_⟩) fun e0 => ?_
  · have : vs = [] := List.length_eq_zero_iff.1 (by have := congrArg BitVec.toNat e0; rwa [nw_toNat hl] at this)
    subst this; show x.D _ (Expr.instantiateLift _ _ _); rw [inst_nil]; exact hd
  have v0 : vs ≠ [] := fun q => e0 (by rw [q]; rfl)
  obtain ⟨-, rg, -, r2, -, -, hb⟩ := (x.via (Z := NoW) (one_mem hd)).inf (.head _)
  refine wp_ev r2 (wp_ite (fun k0 => wp_pure ⟨x, .refl _, ?_⟩) fun _ => ?_)
  · show x.D _ (Expr.instantiateLift _ _ _)
    have hb : t.bvarBound ≤ 0 := by
      rcases hb with q | q <;> rw [k0] at q
      · exact absurd q (by decide)
      · exact q
    rw [Expr.instantiateLift_of_bvarBound_le _ _ _ hb]
    exact hd
  refine wp_retS (wp_seqS (wp_call (x.dec.clear.imp (fun _ s2 ⟨y, y1, y2, y3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  nrm
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  obtain ⟨e1, z, z1, z2, z3⟩ := y.par 68719478288 p (by decide) (by decide) (by decide) y3
  refine wp_upd e1 ?_
  obtain ⟨e2, u, u1, u2, u3⟩ := z.par 68719478296 (nw vs.length) (by decide) (by decide) (by decide) z3
  refine wp_upd e2 ?_
  have xu : ∀ k, x.Le k NoW u := fun k => ((xy k).trans (z1 k) (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _)
  have c1 : upd1 (upd1 s2.mem 68719478288 p) 68719478296 (nw vs.length) 68719478288 = p := by rw [upd1_ne _ _ (by decide), upd1_self]
  have c2 := upd1_self (upd1 s2.mem 68719478288 p) 68719478296 (nw vs.length)
  have hR : InsR p vs u.g _ u.dec.Q := ⟨⟨⟨by decide, by decide, c1⟩, by decide, by decide, c2⟩, ((((xu _).trans u.le_dec (Nat.le_refl _)).ts hv (Nat.le_refl _)).arrR v0)⟩
  exact u.walk (R := InsR p vs) hR (F := fun n => if n = 1 then some opLift else if n = 2 then some (opInst vs) else none) u3 ((xu 0).den hd) (by decide) (go_inst (fun _ q => q) rfl rfl fun _ _ _ q => q) fun w s3 v t' v1 _ h1 h2 => wp_pure ⟨v, (xu _).trans (v1 _) (Nat.le_refl _), (show t' = Expr.instantiateLift _ _ 0 from h1) ▸ h2⟩

theorem Fd_xo_instl (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 108]) [a, b, c] = Nm.l_xo_instl C a b c := by unfold Fd; rw [Nm.F_xo_instl hctx]; rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **`xo_inst1`**. -/
theorem Kx.inst1 (x : Kx V G g0 s) {e v : W} {t a : Expr} (hd : x.D e t) (hv : x.D v a) : wp (Nm.l_xo_inst1 C e v) (x.Ret NoW (IsN (t.instantiateLift [a]))) X s := by
  dsimp only [Nm.l_xo_inst1, Nm.s_xo_inst1]
  refine wp_retS (wp_call ((xalloc_wp x.dec (n := 4) (by decide)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ?_) fun _ _ _ q => wp_throw q))
  have hl := x.tl; have h8 := x.t8; have hh := y.th
  have y2 : p.toNat = x.top := y2
  have y3 : x.top + 4 ≤ y.top := y3
  obtain ⟨m', e1, e2, -, z, z1, z2, -⟩ := y.st32 (Z := NoW) (k := x.top) (a := p) v (by omega) (by omega) (by omega) (by omega)
  refine wp_upd e1 (wp_popS ?_)
  have xz : x.Le x.top NoW z := (x.le_dec.trans y1 (Nat.le_refl _)).trans z1 (Nat.le_refl _)
  have lo : lo32 v = v := BitVec.eq_of_toNat_eq (by have := (hv : Den _ _ _ _ _ _).lt.2; unfold lo32; rw [BitVec.toNat_ofNat]; omega)
  have ar : z.Ts p [a] := ⟨[v], fun j hj => by
    obtain rfl : j = 0 := by simp at hj; exact hj
    refine ⟨⟨by omega, by omega, by show p.toNat + 4 * 1 ≤ z.top; omega⟩, ?_⟩
    have : ad4 p 0 = p := BitVec.eq_of_toNat_eq (by rw [ad4_toNat (by omega)]; omega)
    rw [this]; exact lo ▸ e2, rfl, fun j h1 h2 => by
    obtain rfl : j = 0 := by simp at h1; exact h1
    exact xz.den hv⟩
  rw [Fd_xo_instl G.hctx]
  exact z.call (z.dec.instl (vs := [a]) (z.le_dec (k := 0) (Z := NoW) |>.den (xz.den hd)) ((z.le_dec (Z := NoW)).ts ar (Nat.le_refl _)) (Nat.lt_of_le_of_lt (Nat.le_refl 1) (by decide))) fun w s3 u u1 u2 => wp_pure ⟨u, xz.trans u1 xz.top, u2⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.xlift
#print axioms ConPanqueque.Lift.Front.Kx.inst1
