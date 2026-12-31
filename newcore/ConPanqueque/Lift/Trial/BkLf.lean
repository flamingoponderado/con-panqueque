import ConPanqueque.Lift.Trial.BkInf

/-!
# Trial: lifting and instantiation

The leaves of `rw_go` for `liftLooseBVars` and `instantiateLift`, and the functions `xo_lift`, `xo_instl`,
`xo_inst1` while a block is checked.  `InsR p vs`: the parameters of an instantiation.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (Des opLift opInst opLift_cut opLift_des opInst_cut opInst_des)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X}

/-- A word that a walk does not change. -/
theorem keepW {g g' : State} {s s' : St σ} {Q : Bst G g s} {Q' : Bst G g' s'} (h : Q.Le (TbW tXO) Q') {q : W} (hq : BvW q) (hx : ¬ ((68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824))) : s'.mem q = s.mem q :=
  h.mem q hq.nqu (fun x => hx (ownXO x)) hq.g

/-- The nodes of the terms `ts` lie at `p`, in the arena. -/
def ArrR (p : W) (ts : List Expr) (g : State) (s : St σ) (Q : Bst G g s) : Prop := (p.toNat % 4 = 0 ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 4 * ts.length ≤ 287762808832) ∧ ∀ j (h : j < ts.length), ∃ w, ld32 C s.mem (ad4 p j) = some w ∧ Q.D w ts[j]

instance {p : W} {ts : List Expr} : Kept (TbW tXO) (ArrR (G := G) p ts) := ⟨fun Q Q' h ⟨h1, h2⟩ => ⟨h1, fun j hj => by
  obtain ⟨w, h3, h4⟩ := h2 j hj
  have e := ad4_toNat (p := p) (i := j) (by omega)
  have a8 := align8_toNat (ad4 p j)
  exact ⟨w, (ld32_congr (by omega) (keepW h (by unfold BvW; omega) (by omega))).trans h3, h.den _ _ h4⟩⟩⟩

/-- The cell `a` holds `v`. -/
def WdR (a v : W) (g : State) (s : St σ) (_ : Bst G g s) : Prop := (68719478272 ≤ a.toNat ∧ a.toNat < 68719478336) ∧ a.toNat % 8 = 0 ∧ s.mem a = v

instance {a v : W} : Kept (TbW tXO) (WdR (G := G) a v) := ⟨fun Q Q' h ⟨h1, h2, h3⟩ => ⟨h1, h2, (keepW h (by unfold BvW; omega) (by omega)).trans h3⟩⟩

/-- **The parameters of an instantiation.** -/
def InsR (p : W) (vs : List Expr) : ∀ (g : State) (s : St σ), Bst G g s → Prop := And2 (And2 (WdR 68719478288 p) (WdR 68719478296 (nw vs.length))) (ArrR p vs)

instance {p : W} {vs : List Expr} : Kept (TbW tXO) (InsR (G := G) p vs) := inferInstanceAs (Kept _ (And2 _ _))

theorem lift_zero : ∀ (e : Expr) (c : Nat), Expr.liftLooseBVars 0 c e = e := by
  intro e
  induction e with
  | bvar i => intro c; rw [Expr.liftLooseBVars]; split <;> rfl
  | fvar | sort | const | lit => intro _; rfl
  | app f a h1 h2 | lam f a h1 h2 | forallE f a h1 h2 => intro c; rw [Expr.liftLooseBVars, h1, h2]
  | letE T v b h1 h2 h3 => intro c; rw [Expr.liftLooseBVars, h1, h2, h3]
  | proj s i e h1 => intro c; rw [Expr.liftLooseBVars, h1]

/-- A test that ends or goes on, below another. -/
theorem wp_ite2 {a b : Prop} [Decidable a] [Decidable b] {α : Type} {r n : α} {Q : α → St σ → Prop} {s : St σ} (h1 : a → b → Q r s) (h2 : Q n s) : wp (if a then if b then PM.pure r else PM.pure n else PM.pure n) Q X s :=
  wp_ite (fun x => wp_ite (fun y => wp_pure (h1 x y)) fun _ => wp_pure h2) fun _ => wp_pure h2

section
variable {g : State} {s s' : St σ} {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {F : Nat → Option (Nat → Expr → Expr → Prop)}

/-- What the walk of an operation does. -/
def GoOk (V : Type w) [ConLeche.SetTheory V] (Z : W → Prop) (R : ∀ (g : State) (s : St σ), Bst G g s → Prop) (F : Nat → Option (Nat → Expr → Expr → Prop)) (Q0 : Bst G g s) (P : ConLeche.Model.EnvModel V G.env → Prop) (op : W) (Φ : Nat → Expr → Expr → Prop) : Prop :=
  ∀ {N c : W} {t : Expr} {L : List (W × Expr)} {s' : St σ}, Wlt V Z R F Q0 P L s' → (N, t) ∈ L → c.toNat < 2 ^ 28 →
    wp (rwGo C op N c) (fun w s2 => ∃ t', Φ c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2) X s'

theorem Blt.ne0 {N : W} {t : Expr} {L : List (W × Expr)} (h : Blt V Z R Q0 P L s') (hN : (N, t) ∈ L) : N ≠ 0 := fun e => by
  have := (h.lo hN).1; rw [e] at this; exact absurd this (by decide)

/-- What `R` says, at a state of the walk. -/
theorem Blt.say {L : List (W × Expr)} (h : Wlt V Z R F Q0 P L s') : ∃ (g1 : State) (Q : Bst G g1 s'), R g1 s' Q ∧ ∀ x T, Q.D x T → Wlt V Z R F Q0 P ((x, T) :: L) s' := by
  obtain ⟨g1, sg, Q, hq, h1, h2, h3⟩ := h
  exact ⟨g1, Q, h2.1, fun x T hx => ⟨g1, sg, Q, hq, h1, h2, fun p hp => mem1 (P := fun p : W × Expr => Q.D p.1 p.2) hx h3 p hp⟩⟩

variable [hR : Kept (TbW tXO) R]

theorem low12 (c : W) : (c &&& 4095).toNat = c.toNat % 4096 := by
  rw [BitVec.toNat_and, show (4095 : W).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem hi12 (c : W) : (c >>> (12 : Nat)).toNat = c.toNat / 4096 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`rw_lf_bv`**: the leaves of a lifting and of an instantiation. -/
theorem lf_bv_wp {op : W} {Φ : Nat → Expr → Expr → Prop} (hop : (op = 1 ∧ Φ = opLift) ∨ (op = 2 ∧ ∃ p vs, Φ = opInst vs ∧ GoOk V Z R F Q0 P 1 opLift ∧ ∀ g s Q, R g s Q → InsR p vs g s Q))
    {N c : W} {t : Expr} {L : List (W × Expr)} {s' : St σ} (h : Wlt V Z R F Q0 P L s') (hm : (N, t) ∈ L) (hc : c.toNat < 2 ^ 28) :
    wp (Fd C Nm.prog (nm [114, 119, 95, 108, 102, 95, 98, 118]) [op, N, c]) (fun w s2 => (w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ Des Φ 1 c.toNat t) ∨ (w ≠ 0 ∧ ∃ t', Φ c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2)) X s' := by
  haveI : Kept NoW R := hR.no
  have cut : t.bvarBound ≤ c.toNat % 4096 → Φ c.toNat t t := fun e => by
    rcases hop with ⟨-, rfl⟩ | ⟨-, p, vs, rfl, -⟩
    · exact opLift_cut e
    · exact opInst_cut e
  have des : (∀ i, t ≠ .bvar i) → Des Φ 1 c.toNat t := fun e => by
    rcases hop with ⟨-, rfl⟩ | ⟨-, p, vs, rfl, -⟩
    · exact opLift_des _ t e
    · exact opInst_des vs _ t e
  have hk := low12 c
  have old : ∀ {t' : Expr}, (N, t') ∈ L → Φ c.toNat t t' → (N ≠ 0 ∧ ∃ t', Φ c.toNat t t' ∧ Wlt V Z R F Q0 P ((N, t') :: L) s') := fun h1 h2 => ⟨h.ne0 hm, _, h2, h.sub (mem1 h1 fun _ hp => hp)⟩
  obtain ⟨-, rg, -, r2, -, -, hb⟩ := h.inf hm
  obtain ⟨tg, a, b, c0, Bn, A, D, r, hBn, htg, v, hnm, u1, u2⟩ := h.view hm
  unfold Fd
  rw [Nm.F_rw_lf_bv G.hctx]
  show wp (Nm.l_rw_lf_bv C op N c) _ _ _
  dsimp only [Nm.l_rw_lf_bv, Nm.s_rw_lf_bv]
  refine wp_ev r2 (wp_retS (wp_seqS (wp_ite2 (fun e1 e2 => .inr (old hm (cut ?_))) ?_)))
  · rw [← hk]
    exact Nat.le_trans (hb.resolve_left e1) (BitVec.le_def.1 e2)
  show wp _ _ _ _
  nrm
  have tag1 : (nw tg : W) = 1 → ∃ i, t = .bvar i ∧ a = nw i ∧ i < 2 ^ 32 := by
    intro e
    cases v with
    | bvar e1 e2 => exact ⟨_, rfl, e1, e2⟩
    | lit e1 e2 j1 j2 => exfalso; have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (1 : W).toNat = 1 from rfl] at this; omega
    | sort | const | app | lam | pi | letE | proj | fvar => exact absurd e (by decide)
  refine wp_ev r.tg (wp_ite (fun e => wp_pure (.inl ⟨rfl, h, des fun i hi => ?_⟩)) fun e => ?_)
  · subst hi; cases v; exact e rfl
  obtain ⟨i, rfl, rfl, hi⟩ := tag1 (Classical.not_not.1 e)
  have ek : (nw i < c &&& 4095) ↔ i < c.toNat % 4096 := by rw [BitVec.lt_def, hk, nw_toNat hi]
  refine wp_ev r.a (wp_ite (fun q => wp_pure (.inr (old hm (cut (by rw [Expr.bvarBound]; exact ek.1 q))))) fun q => wp_ite (fun _ => wp_throw (G.hE _ _)) fun q30 => ?_)
  have q : c.toNat % 4096 ≤ i := Nat.le_of_not_lt fun x => q (ek.2 x)
  have q30 : i < 2 ^ 30 := Nat.lt_of_not_le fun x => q30 (by rw [BitVec.le_def, nw_toNat hi]; exact x)
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, p, vs, rfl, hgo, hI⟩
  · refine wp_ite (fun _ => wp_popS ?_) fun x => absurd rfl x
    have e4 : nw i + c >>> (12 : Nat) = nw (i + c.toNat / 4096) := BitVec.eq_of_toNat_eq (by rw [nw_toNat (by omega), BitVec.toNat_add, hi12, nw_toNat hi]; omega)
    rw [e4, Fd_ndmk G.hctx]
    refine wp_call ((h.dec.bvar (by omega)).imp (fun w3 s6 g7 => wp_pure (.inr ⟨g7.ne0 (.head _), _, ?_, g7⟩)) fun _ _ _ x => wp_throw x)
    show _ = Expr.liftLooseBVars _ _ _
    rw [Expr.liftLooseBVars, ite_eq_left q]
  · refine wp_ite (fun x => absurd x (by decide)) fun _ => ?_
    obtain ⟨g1, Q, hr, hx⟩ := h.say
    obtain ⟨⟨⟨-, -, c1⟩, -, -, c2⟩, ⟨a1, a2, a3⟩, a4⟩ := hI _ _ _ hr
    have ld1 : ld64 C s'.mem 68719478288 = some p := by rw [← c1]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
    have ld2 : ld64 C s'.mem 68719478296 = some (nw vs.length) := by rw [← c2]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
    have esub : (nw i - (c &&& 4095)).toNat = i - c.toNat % 4096 := by rw [BitVec.toNat_sub, hk, nw_toNat hi]; omega
    have hl : vs.length < 2 ^ 32 := by omega
    have eq : (nw vs.length ≤ nw i - (c &&& 4095)) ↔ vs.length ≤ i - c.toNat % 4096 := by rw [BitVec.le_def, esub, nw_toNat hl]
    refine wp_ev ld2 (wp_ite (fun j1 => wp_popS ?_) fun j1 => ?_)
    · have j1 := eq.1 j1
      have e4 : nw i - nw vs.length = nw (i - vs.length) := BitVec.eq_of_toNat_eq (by rw [nw_toNat (by omega), BitVec.toNat_sub, nw_toNat hi, nw_toNat hl]; omega)
      rw [e4, Fd_ndmk G.hctx]
      refine wp_call ((h.dec.bvar (by omega)).imp (fun w3 s6 g7 => wp_pure (.inr ⟨g7.ne0 (.head _), _, ?_, g7⟩)) fun _ _ _ x => wp_throw x)
      show _ = Expr.instantiateLift _ _ _
      rw [Expr.instantiateLift, ite_eq_right (by omega), dite_eq_right (by omega)]
    · have j1 : i - c.toNat % 4096 < vs.length := Nat.lt_of_not_le fun x => j1 (eq.2 x)
      obtain ⟨w, w1, w2⟩ := a4 _ j1
      have ea : nw i - (c &&& 4095) = nw (i - c.toNat % 4096) := BitVec.eq_of_toNat_eq (by rw [esub, nw_toNat (by omega)])
      have ew : Expr.instantiateLift (.bvar i) vs (c.toNat % 4096) = Expr.liftLooseBVars (c.toNat % 4096) 0 vs[i - c.toNat % 4096] := by
        rw [Expr.instantiateLift, ite_eq_right (by omega), dite_eq_left j1]
      have hw := hx w _ w2
      obtain ⟨-, rg, -, r2, -, -, hb⟩ := hw.inf (.head _)
      refine wp_ev ld1 (wp_ev (by rw [ea]; exact w1) (wp_ite (fun k0 => wp_pure (.inr ⟨hw.ne0 (.head _), _, ?_, hw⟩)) fun k0 => wp_ev r2 (wp_ite (fun k1 => wp_pure (.inr ⟨hw.ne0 (.head _), _, ?_, hw⟩)) fun k1 => wp_popS ?_)))
      · have : c.toNat % 4096 = 0 := by rw [← hk, k0]; rfl
        show _ = Expr.instantiateLift _ _ _
        rw [ew]
        have e0 : ∀ T : Expr, Expr.liftLooseBVars (c.toNat % 4096) 0 T = T := fun T => by rw [this]; exact lift_zero _ _
        exact (e0 _).symm
      · show _ = Expr.instantiateLift _ _ _
        rw [ew, NM.Blk.lift_le]
        rcases hb with e | e
        · rw [k1] at e; exact absurd e (by decide)
        · rw [k1] at e; exact e
      · have es : ((c &&& 4095) <<< (12 : Nat)).toNat = c.toNat % 4096 * 4096 := by rw [BitVec.toNat_shiftLeft, hk, Nat.shiftLeft_eq]; omega
        refine wp_call ((hgo hw.dec (.head _) (by rw [es]; omega)).imp (fun w3 s6 ⟨t', g6, g7⟩ => wp_pure (.inr ⟨g7.ne0 (.head _), _, ?_, g7.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp))⟩)) fun _ _ _ x => wp_throw x)
        show _ = Expr.instantiateLift _ _ _
        rw [ew, g6, es, Nat.mul_div_cancel _ (by decide), Nat.mul_mod_left]

theorem Fd_rwLf (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : rwLf (σ := σ) C a b c = Nm.l_rw_lf C a b c := by unfold rwLf Fd; rw [Nm.F_rw_lf hctx]; rfl

set_option maxRecDepth 8000 in
theorem leaf_lift : LeafOk V Z R F Q0 P 1 opLift 1 := fun h hm hc => by
  haveI : Kept NoW R := hR.no
  rw [Fd_rwLf G.hctx]
  dsimp only [Nm.l_rw_lf, Nm.s_rw_lf]
  exact wp_ite (fun _ => wp_retS (wp_call ((lf_bv_wp (.inl ⟨rfl, rfl⟩) h.dec hm hc).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))) fun x => absurd (by decide) x

set_option maxRecDepth 8000 in
/-- **Lifting.** -/
theorem go_lift (hz : ∀ q, TbW tXO q → Z q) (hF : F 1 = some opLift) : GoOk V Z R F Q0 P 1 opLift := fun h hm hc => rw_go_wp hz hF (by decide) (.inl ⟨rfl, by decide⟩) leaf_lift _ rfl h hm hc

set_option maxRecDepth 8000 in
/-- **Instantiation.** -/
theorem go_inst (hz : ∀ q, TbW tXO q → Z q) {p : W} {vs : List Expr} (hF : F 1 = some opLift) (hF2 : F 2 = some (opInst vs)) (hI : ∀ g s Q, R g s Q → InsR p vs g s Q) : GoOk V Z R F Q0 P 2 (opInst vs) := fun h hm hc =>
  rw_go_wp hz hF2 (by decide) (.inl ⟨rfl, by decide⟩) (fun h hm hc => by
    haveI : Kept NoW R := hR.no
    rw [Fd_rwLf G.hctx]
    dsimp only [Nm.l_rw_lf, Nm.s_rw_lf]
    exact wp_ite (fun _ => wp_retS (wp_call ((lf_bv_wp (.inr ⟨rfl, p, vs, rfl, go_lift hz hF, hI⟩) h.dec hm hc).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))) fun x => absurd (by decide) x) _ rfl h hm hc
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.go_inst
