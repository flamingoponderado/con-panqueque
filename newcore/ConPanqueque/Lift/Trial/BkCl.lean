import ConPanqueque.Lift.Trial.BkAdd
import ConPanqueque.Lift.Trial.BkQ
import ConPanqueque.Lift.Trial.BkFv
import ConPanqueque.Lift.Trial.BkCtx
import ConPanqueque.NM.Blk.Close

/-!
# Trial: the closed form of a term

**`QR`**: what a query keeps while its terms are closed: the telescope, the context, the node `Sort 0`, the
level parameters.  **`Blt.qabs`**: `q_abs` is `qAbs`.  **`q_close_wp`**: `q_close` builds the telescope of the
domains over the abstraction of the term, and the result is a closed term of the environment.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (Des opQ opQ_des QCtx qAbs Closes ClS domQ domQ_lt domQ_cx CovX)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The words of a query's walks and tests. -/
def ClW (q : W) : Prop := TbW tXO q ∨ ChW q

theorem ChW.nbv {q : W} (h : ChW q) : ¬ BvW q := fun b => by
  unfold BvW at b
  rcases h with h | h | h
  · have := h.num; omega
  · rcases h with h | h
    · have := rwOwn_num h; omega
    · have := pnOwn_num h; omega
  · omega

/-- The words that a query leaves alone. -/
def KpA (q : W) : Prop := AreaG q ∧ ¬ QuW q ∧ ¬ ClW q

theorem KpA.bv {q : W} (h : BvW q) (hx : ¬ TbW tXO q) : KpA q := ⟨h.g, h.nqu, fun x => x.elim hx fun x => x.nbv h⟩

set_option maxRecDepth 8000

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X}

/-- **The context**: `cx i` is the type of the variable `i`, below `d`. -/
structure CxR (cx : Nat → Option Expr) (d : Nat) (g : State) (s : St σ) (Q : Bst G g s) : Prop where
  xd : s.mem 68719478280 = nw d
  dl : d ≤ 65536
  no : ∀ i, d ≤ i → cx i = none
  cell : ∀ i, i < d → ∃ w, ld32 C s.mem (xcA i) = some w ∧ (cx i = none → w = 0) ∧ ∀ T, cx i = some T → Q.D w (.fvar i T)

/-- **A list of names that the tests of a term do not touch.** -/
structure LpB (C : Ctx) (m : W → W) (p n : W) (L : List W) : Prop where
  ids : IdA C m p L
  len : n.toNat = L.length
  al : p.toNat % 4 = 0
  ln : L.length < 2 ^ 28
  st : ∀ i, i < L.length → ¬ ChW (align8 (ad4 p i))

theorem LpB.chk {m m' : W → W} {p n : W} {L : List W} (h : LpB C m p n L) (hc : ChkStep m m') : IdA C m' p L := by
  refine ⟨h.ids.1, fun i hi => ?_⟩
  have h1 := h.ids.1
  have h2 := h.al
  refine (ld32_congr (by rw [ad4_toNat (by omega)]; omega) ?_).trans (h.ids.2 i hi)
  rcases hc _ (fun q => h.st i hi (.inl q)) (fun q => h.st i hi (.inr (.inl q))) with e | ⟨a1, a2, -⟩
  · exact e
  · exact absurd (.inr (.inr ⟨a1, a2⟩)) (h.st i hi)

/-- The level parameters of the terms. -/
structure LpR (lpp nlp : W) (Lp : List W) (g : State) (s : St σ) (_ : Bst G g s) : Prop where
  p : s.mem 292057776672 = lpp
  n : s.mem 292057776680 = nlp
  arr : LpB C s.mem lpp nlp Lp
  kp : ∀ i, i < Lp.length → KpA (align8 (ad4 lpp i))

/-- **What a query keeps.** -/
structure QR (q : QCtx) (T : Nat → Expr) (p : W) (cx : Nat → Option Expr) (d : Nat) (lpp nlp : W) (Lp : List W) (g : State) (s : St σ) (Q : Bst G g s) : Prop where
  tl : TeleR q T p g s Q
  cx : CxR cx d g s Q
  s0 : S0R g s Q
  lp : LpR lpp nlp Lp g s Q

section
variable {q : QCtx} {T : Nat → Expr} {p : W} {cx : Nat → Option Expr} {d : Nat} {lpp nlp : W} {Lp : List W}

theorem QR.kept {Z : W → Prop} (hZ : ∀ a, Z a → ClW a) : Kept Z (QR (G := G) q T p cx d lpp nlp Lp) := ⟨fun {g g' s s'} Q Q' h r => by
  have hm : ∀ a, KpA a → s'.mem a = s.mem a := fun a ha => h.mem a ha.2.1 (fun x => ha.2.2 (hZ a x)) ha.1
  have xc : ∀ a : W, XcW a → s'.mem a = s.mem a := fun a ha => hm a (.bv (by unfold XcW at ha; unfold BvW; omega) fun x => by have := ownXO x; unfold XcW at ha; omega)
  have ps : ∀ a : W, Pst a → s'.mem a = s.mem a := fun a ha => hm a (.bv ha.bk fun x => by have := ownXO x; unfold Pst at ha; omega)
  have hdl := r.cx.dl
  refine ⟨r.tl.move h fun a ha => ?_, ⟨(xc _ (.inl rfl)).trans r.cx.xd, r.cx.dl, r.cx.no, fun i hi => ?_⟩, ?_, ⟨(ps _ (by unfold Pst; decide)).trans r.lp.p, (ps _ (by unfold Pst; decide)).trans r.lp.n, ⟨⟨r.lp.arr.ids.1, fun i hi => ?_⟩, r.lp.arr.len, r.lp.arr.al, r.lp.arr.ln, r.lp.arr.st⟩, r.lp.kp⟩⟩
  · have := ha.num r.tl.pl.2.1 r.tl.pl.2.2
    exact hm a (.bv (by unfold Pst Arn at this; unfold BvW; omega) fun x => by have := ownXO x; unfold Pst Arn at *; omega)
  · obtain ⟨w, h1, h2, h3⟩ := r.cx.cell i hi
    exact ⟨w, (ld32_congr (by rw [xcA_nat (by omega)]; omega) (xc _ (.inr (by rw [xcA_al (by omega)]; omega)))).trans h1, h2, fun T hT => h.den _ _ (h3 T hT)⟩
  · have := h.den _ _ r.s0
    unfold S0R; rw [ps _ (by unfold Pst; decide)]; exact this
  · have h1 := r.lp.arr.al
    have h2 := r.lp.arr.ids.1
    exact (ld32_congr (by rw [ad4_toNat (by omega)]; omega) (hm _ (r.lp.kp i hi))).trans (r.lp.arr.ids.2 i hi)⟩

instance : Kept (TbW tXO) (QR (G := G) q T p cx d lpp nlp Lp) := QR.kept fun _ => .inl
instance : Kept ChW (QR (G := G) q T p cx d lpp nlp Lp) := QR.kept fun _ => .inr
instance : Kept NoW (QR (G := G) q T p cx d lpp nlp Lp) := QR.kept fun _ x => x.elim

/-- The memo of a query. -/
def FQ (q : QCtx) (n : Nat) : Option (Nat → Expr → Expr → Prop) := if n = 3 then some (opQ q) else none

instance {F : Nat → Option (Nat → Expr → Expr → Prop)} : Kept ChW (Wk (G := G) F []) :=
  RwM.kept (hΨ := fun _c _t _w => inferInstance) (MemoT.of G (.head _)) prmNil fun q hq => ⟨fun x => hq.nbv ((MemoT.of G (T := tXO) (.head _)).num q x), fun _ h => nomatch h⟩

variable {g : State} {s s' : St σ} {Z : W → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)}

set_option maxRecDepth 20000 in
/-- **A term is tested**: closed, and its constants are in the environment. -/
theorem Blt.syn {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} [hK : Kept ChW R] (h : Blt V Z R Q0 P L s') (hz : ∀ q, ChW q → Z q) {N lpp nlp : W} {t : Expr} {Lp : List W} (hm : (N, t) ∈ L) (hL : LpB C s'.mem lpp nlp Lp) :
    wp (Fd C Nm.prog (nm [112, 107, 95, 116, 101, 114, 109, 95, 115, 121, 110]) [N, lpp, nlp]) (fun r s2 => Blt V Z R Q0 P L s2 ∧ (r = 0 → TyC G.env t ∧ t.allLevelParamsDefined (nms Q0.fs.atoms Lp) = true)) X s' := by
  obtain ⟨g1, sg, Q, hq, h1, h2, h3⟩ := h
  unfold Fd
  rw [Nm.F_pk_term_syn G.hctx]
  refine (term_syn_core G.hctx G.hA Q.litK (G.hE 11) Q.inv.drop Q.inv.fr (h3 _ hm) (fun _ => hL.chk) hL.len).imp (fun r s' q => ?_) fun _ _ _ x => x
  obtain ⟨Q', q1, -⟩ := Q.chk q.1 q.2.1 q.2.2.1
  refine ⟨⟨g1, sg, Q', hq, h1.trans (q1.mono hz), hK.keep _ _ q1 h2, fun p hp => q1.den _ _ (h3 p hp)⟩, fun r0 => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := q.2.2.2 r0
  exact ⟨⟨Expr.looseBVarsBounded_iff.2 (Nat.le_of_eq a1), a2, a4⟩, by rw [show nms Q0.fs.atoms Lp = nms Q.fs.atoms Lp by unfold nms; rw [h1.name]]; exact a3⟩

/-- **The state in a query.** -/
abbrev Qlt (V : Type w) [ConLeche.SetTheory V] (q : QCtx) (T : Nat → Expr) (p : W) (cx : Nat → Option Expr) (d : Nat) (lpp nlp : W) (Lp : List W) (Q0 : Bst G g s) (P : ConLeche.Model.EnvModel V G.env → Prop) (L : List (W × Expr)) (s' : St σ) : Prop :=
  Wlt V ClW (QR q T p cx d lpp nlp Lp) (FQ q) Q0 P L s'

/-- **`q_abs`** is `qAbs`, of a term without loose bound variables. -/
theorem Blt.qabs (h : Qlt V q T p cx d lpp nlp Lp Q0 P L s') {N dw : W} {t : Expr} (hm : (N, t) ∈ L) :
    wp (Fd C Nm.prog (nm [113, 95, 97, 98, 115]) [N, dw]) (fun w s2 => ∃ r, qAbs q dw.toNat 0 t = some r ∧ t.looseBVarsBounded 0 = true ∧ Qlt V q T p cx d lpp nlp Lp Q0 P ((w, r) :: L) s2) X s' := by
  unfold Fd
  rw [Nm.F_q_abs G.hctx]
  show wp (Nm.l_q_abs C N dw) _ _ _
  dsimp only [Nm.l_q_abs, Nm.s_q_abs]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun d1 => ?_
  have d1 : dw.toNat < 65536 := Nat.lt_of_not_le fun q => d1 (BitVec.le_def.2 q)
  obtain ⟨-, r, -, r1, -, -, hb⟩ := h.inf hm
  refine wp_ev r1 (wp_ite (fun r0 => ?_) fun _ => wp_throw (G.hE _ _))
  have r0 : r >>> (16 : Nat) = 0 := r0
  have hb : t.looseBVarsBounded 0 = true := Expr.looseBVarsBounded_iff.2 (by
    rcases hb with e | e <;> rw [r0] at e
    · exact absurd e (by decide)
    · exact e)
  have e1 : (dw <<< (12 : Nat)).toNat = 4096 * dw.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine wp_retS (wp_call ((go_q (V := V) (Z := ClW) (R := QR (G := G) q T p cx d lpp nlp Lp) (F := FQ q) (Q0 := Q0) (P := P) (fun _ => .inl) (q := q) (T := T) (p := p) rfl (fun _ _ _ r => r.tl) h.dec hm (by rw [e1]; omega)).imp (fun w s2 ⟨r, h1, h2⟩ => wp_pure ⟨r, ?_, hb, h2⟩) fun _ _ _ x => wp_throw x))
  have h1 : qAbs q ((dw <<< (12 : Nat)).toNat / 4096) ((dw <<< (12 : Nat)).toNat % 4096) t = some r := h1
  rw [e1, show 4096 * dw.toNat / 4096 = dw.toNat by omega, show 4096 * dw.toNat % 4096 = 0 by omega] at h1
  exact h1

/-- What `R` says, and nodes it knows. -/
theorem Blt.tell (h : Qlt V q T p cx d lpp nlp Lp Q0 P L s') : ∃ (g1 : State) (Q : Bst G g1 s'), QR q T p cx d lpp nlp Lp g1 s' Q ∧ ∀ x T', Q.D x T' → Qlt V q T p cx d lpp nlp Lp Q0 P ((x, T') :: L) s' := h.say

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`q_close`.** -/
theorem q_close_wp (hcx : ∀ i T, cx i = some T → CovX cx T) (h : Qlt V q T p cx d lpp nlp Lp Q0 P L s') {N : W} {t : Expr} (hm : (N, t) ∈ L) :
    wp (Fd C Nm.prog (nm [113, 95, 99, 108, 111, 115, 101]) [N]) (fun w s2 => ∃ rs rt, Closes q (domQ q.nq T cx) rs ∧ rs.length = q.nq + d ∧ qAbs q (q.nq + d) 0 t = some rt ∧ t.looseBVarsBounded 0 = true ∧ (TyC G.env (rs.foldr Expr.lam rt) ∧ (rs.foldr Expr.lam rt).allLevelParamsDefined (nms Q0.fs.atoms Lp) = true) ∧
      Qlt V q T p cx d lpp nlp Lp Q0 P ((w, rs.foldr Expr.lam rt) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_q_close G.hctx]; show wp (Nm.l_q_close C N) _ _ _
  dsimp only [Nm.l_q_close, Nm.s_q_close]
  have cel : ∀ (s2 : St σ) (a : W), a.toNat % 8 = 0 → BvW a → ld64 C s2.mem a = some (s2.mem a) := fun s2 a a1 a2 => ld64_dom (G.hA _ a1 (by unfold BvW at a2; omega) (by unfold BvW at a2; omega))
  have rd : ∀ {L' : List (W × Expr)} {s2 : St σ}, Qlt V q T p cx d lpp nlp Lp Q0 P L' s2 → ld64 C s2.mem 292057776656 = some (nw q.nq) ∧ ld64 C s2.mem 68719478280 = some (nw d) ∧ ld64 C s2.mem 292057776664 = some p ∧
      ld64 C s2.mem 292057776672 = some lpp ∧ ld64 C s2.mem 292057776680 = some nlp ∧ ld64 C s2.mem 68719478616 = some (s2.mem 68719478616) := fun h => by
    obtain ⟨_, _, r, -⟩ := h.tell
    exact ⟨by rw [← r.tl.nq]; exact cel _ _ (by decide) (by unfold BvW; decide), by rw [← r.cx.xd]; exact cel _ _ (by decide) (by unfold BvW; decide), by rw [← r.tl.qb]; exact cel _ _ (by decide) (by unfold BvW; decide),
      by rw [← r.lp.p]; exact cel _ _ (by decide) (by unfold BvW; decide), by rw [← r.lp.n]; exact cel _ _ (by decide) (by unfold BvW; decide), cel _ _ (by decide) (by unfold BvW; decide)⟩
  obtain ⟨hnq, hd⟩ : q.nq < 2 ^ 30 ∧ d ≤ 65536 := by
    obtain ⟨_, _, r, -⟩ := h.tell
    have := r.tl.pl; exact ⟨by omega, r.cx.dl⟩
  obtain ⟨l1, l2, -⟩ := rd h
  have add : ∀ i, i ≤ d → (nw q.nq + nw i : W).toNat = q.nq + i := fun i hi => by rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega)]; omega
  have sub1 : ∀ i, nw (i + 1) - 1 = nw i := fun i => by rw [← nw_add i 1]; exact BitVec.add_sub_cancel _ _
  have dn0 : ∀ i, i < 2 ^ 32 → nw i = 0 → i = 0 := fun i hi e => by have := congrArg BitVec.toNat e; rwa [nw_toNat hi] at this
  refine wp_ev l1 (wp_ev l2 (wp_retS (wp_call ((Blt.qabs h.dec hm).imp (fun w s2 ⟨rt, a1, a2, h2⟩ => ?_) fun _ _ _ x => wp_throw x))))
  rw [add d (Nat.le_refl _)] at a1
  refine wp_popS (wp_seqI (fun vs s3 => ∃ rs r, vs = [r, 0, nw q.nq, N] ∧ rs.length = d ∧ ClS q (domQ q.nq T cx) q.nq rs ∧ Qlt V q T p cx d lpp nlp Lp Q0 P ((r, rs.foldr Expr.lam rt) :: L) s3) ?_ ?_)
  · -- the free variables
    refine wp_while (fun vs s3 => ∃ j rs r, j + rs.length = d ∧ vs = [r, nw j, nw q.nq, N] ∧ ClS q (domQ q.nq T cx) (q.nq + j) rs ∧ Qlt V q T p cx d lpp nlp Lp Q0 P ((r, rs.foldr Expr.lam rt) :: L) s3) ?_ ⟨d, [], w, rfl, rfl, .nil, h2⟩
    rintro _ s3 ⟨j, rs, r, hj, rfl, hc, h3⟩
    refine ⟨nw j, rfl, fun e => ?_, fun e => ?_⟩
    · obtain rfl := dn0 j (by omega) e
      exact ⟨rs, r, rfl, by omega, hc, h3⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun x => e (by rw [x]; rfl); omega⟩
    nrm
    rw [sub1]
    have h3 := h3.dec
    obtain ⟨g1, Q1, r1, say⟩ := h3.tell
    obtain ⟨v, v1, v2, v3⟩ := r1.cx.cell i (by omega)
    refine wp_ev v1 (wp_ev (rd h3).2.2.2.2.2 (wp_popS (wp_seqI (fun vs s4 => ∃ (tw : W) (rd : Expr), vs = [tw, v, r, nw i, nw q.nq, N] ∧ qAbs q (q.nq + i) 0 (domQ q.nq T cx (q.nq + i)) = some rd ∧ (domQ q.nq T cx (q.nq + i)).looseBVarsBounded 0 = true ∧
      Qlt V q T p cx d lpp nlp Lp Q0 P ((tw, rd) :: (r, rs.foldr Expr.lam rt) :: L) s4) (wp_ite (fun v0 => wp_pure ?_) fun v0 => ?_) ?_)))
    · have : cx i = none := by
        cases hx : cx i with
        | none => rfl
        | some U =>
          obtain ⟨_, _, _, _, rr, -⟩ := Den.view (v3 U hx)
          have := rr.lo; rw [v0] at this; exact absurd this (by decide)
      refine ⟨_, .sort .zero, rfl, ?_, ?_, say _ _ r1.s0⟩ <;> rw [domQ_cx, this] <;> rfl
    · cases hx : cx i with
      | none => exact absurd (v2 hx) v0
      | some U =>
        obtain ⟨_, _, b, _, rr, -, vv⟩ := Den.view (v3 U hx)
        cases vv with
        | fvar _ _ _ hb =>
          refine wp_ev rr.b (wp_call ((Blt.qabs (say b U hb).dec (.head _)).imp (fun w5 s5 ⟨r5, b1, b2, b3⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
          rw [add i (by omega)] at b1
          refine ⟨w5, r5, rfl, ?_, ?_, b3.sub fun p hp => ?_⟩
          · rw [domQ_cx, hx]; exact b1
          · rw [domQ_cx, hx]; exact b2
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact .head _
            · exact .tail _ (.tail _ hp)
    · rintro _ s4 ⟨tw, rd, rfl, c1, c2, h4⟩
      nrm
      rw [Fd_ndmk G.hctx]
      refine wp_call ((h4.dec.lam (.head _) (.tail _ (.head _))).imp (fun w5 s5 h5 => wp_pure ?_) fun _ _ _ x => wp_throw x)
      refine ⟨i, rd :: rs, w5, by rw [List.length_cons]; omega, rfl, ClS.cons hc c1 c2, h5.sub fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact .head _
      · exact .tail _ (.tail _ (.tail _ hp))
  -- the constants of the block
  rintro _ s3 ⟨rs, r, rfl, hl, hc, h3⟩
  nrm
  refine wp_seqI (fun vs s4 => ∃ rs r, vs = [r, 0, nw q.nq, N] ∧ rs.length = q.nq + d ∧ ClS q (domQ q.nq T cx) 0 rs ∧ Qlt V q T p cx d lpp nlp Lp Q0 P ((r, rs.foldr Expr.lam rt) :: L) s4) ?_ ?_
  · refine wp_while (fun vs s3 => ∃ j rs r, j + rs.length = q.nq + d ∧ j ≤ q.nq ∧ vs = [r, nw j, nw q.nq, N] ∧ ClS q (domQ q.nq T cx) j rs ∧ Qlt V q T p cx d lpp nlp Lp Q0 P ((r, rs.foldr Expr.lam rt) :: L) s3) ?_ ⟨q.nq, rs, r, by rw [hl], Nat.le_refl _, rfl, hc, h3⟩
    rintro _ s3 ⟨j, rs, r, hj, hjq, rfl, hc, h3⟩
    refine ⟨nw j, rfl, fun e => ?_, fun e => ?_⟩
    · obtain rfl := dn0 j (by omega) e
      exact ⟨rs, r, rfl, by omega, hc, h3⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun x => e (by rw [x]; rfl); omega⟩
    nrm
    rw [sub1]
    have h3 := h3.dec
    obtain ⟨g1, Q1, r1, say⟩ := h3.tell
    obtain ⟨v, _, v1, -, v3, -⟩ := r1.tl.ent i (by omega)
    refine wp_ev (rd h3).2.2.1 (wp_ev v1 (wp_call ((Blt.qabs (say v _ v3).dec (.head _)).imp (fun w5 s5 ⟨r5, b1, b2, b3⟩ => wp_popS ?_) fun _ _ _ x => wp_throw x)))
    rw [nw_toNat (by omega)] at b1
    rw [Fd_ndmk G.hctx]
    refine wp_call ((b3.dec.lam (.head _) (.tail _ (.tail _ (.head _)))).imp (fun w6 s6 h6 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    refine ⟨i, r5 :: rs, w6, by rw [List.length_cons]; omega, by omega, rfl, ClS.cons hc (by rw [domQ_lt (by omega)]; exact b1) (by rw [domQ_lt (by omega)]; exact b2), h6.sub fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact .head _
    · exact .tail _ (.tail _ (.tail _ (.tail _ hp)))
  -- the test
  rintro _ s4 ⟨rs, r, rfl, hl, hc, h4⟩
  nrm
  obtain ⟨-, -, -, l4, l5, -⟩ := rd h4
  obtain ⟨g1, Q1, r1, -⟩ := h4.dec.tell
  refine wp_ev l4 (wp_ev l5 (wp_call ((Blt.syn h4.dec (fun _ => .inr) (.head _) r1.lp.arr).imp (fun w5 s5 ⟨h5, q5⟩ => wp_ite (fun e => wp_pure ?_) fun _ => wp_throw (G.hE _ _)) fun _ _ _ x => wp_throw x)))
  exact ⟨rs, rt, hc.closes hcx, hl, a1, a2, q5 e, h5⟩
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.q_close_wp
