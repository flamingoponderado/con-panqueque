import ConPanqueque.Lift.Checker.BkAdd
import ConPanqueque.Lift.Checker.BkQ
import ConPanqueque.Lift.Checker.BkFv
import ConPanqueque.Lift.Checker.BkCtx
import ConPanqueque.NM.Blk.Close

/-!
# the closed form of a term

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
def ClW (q : W) : Prop := TbW tXO q ∨ ChW q ∨ SeA q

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

theorem KpA.bv {q : W} (h : BvW q) (hx : ¬ TbW tXO q) (hs : ¬ SeA q) : KpA q := ⟨h.g, h.nqu, fun x => x.elim hx fun x => x.elim (fun x => x.nbv h) hs⟩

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
  · exact absurd (.inr (.inr ⟨a1, by omega⟩)) (h.st i hi)

/-- The level parameters of the terms. -/
structure LpR (lpp nlp : W) (Lp : List W) (g : State) (s : St σ) (_ : Bst G g s) : Prop where
  p : s.mem 292057776672 = lpp
  n : s.mem 292057776680 = nlp
  arr : LpB C s.mem lpp nlp Lp
  kp : ∀ i, i < Lp.length → KpA (align8 (ad4 lpp i))

/-- **What a query keeps**; `S` says what is known of the closed forms. -/
structure QR (S : ∀ (g : State) (s : St σ), Bst G g s → Prop) (q : QCtx) (T : Nat → Expr) (p : W) (cx : Nat → Option Expr) (d : Nat) (lpp nlp : W) (Lp : List W) (g : State) (s : St σ) (Q : Bst G g s) : Prop where
  tl : TeleR q T p g s Q
  cx : CxR cx d g s Q
  s0 : S0R g s Q
  lp : LpR lpp nlp Lp g s Q
  se : S g s Q

/-- A statement about the closed forms alone. -/
class SeS (S : ∀ (g : State) (s : St σ), Bst G g s → Prop) : Prop where
  move : ∀ {g g' : State} {s s' : St σ} {Q : Bst G g s} {Q' : Bst G g' s'}, S g s Q → (∀ w t, Q.D w t → Q'.D w t) → (∀ a, SeA a → s'.mem a = s.mem a) → S g' s' Q'

instance {q : QCtx} {T : Nat → Expr} : SeS (Sea (G := G) q T) := ⟨fun h => h.move⟩
instance {q : QCtx} {T : Nat → Expr} {n : Nat} : SeS (SeP (G := G) q T n) := ⟨fun h => h.move⟩

/-- The closed forms are there. -/
def SeF (q : QCtx) (T : Nat → Expr) (g : State) (s : St σ) (Q : Bst G g s) : Prop := s.mem 292057776696 = nw q.nq ∧ SeP q T q.nq g s Q

instance {q : QCtx} {T : Nat → Expr} : SeS (SeF (G := G) q T) := ⟨fun h hd hm => ⟨(hm _ (.inl rfl)).trans h.1, h.2.move hd hm⟩⟩

section
variable {q : QCtx} {T : Nat → Expr} {p : W} {cx : Nat → Option Expr} {d : Nat} {lpp nlp : W} {Lp : List W}

variable {S S' : ∀ (g : State) (s : St σ), Bst G g s → Prop}

theorem SeA.nxo {a : W} (h : SeA a) : ¬ TbW tXO a := fun x => by have := ownXO x; unfold SeA at h; omega
theorem Pst.nse {a : W} (h : Pst a) : ¬ SeA a := fun x => by unfold Pst at h; unfold SeA at x; omega

/-- The words of `KpA` are as they were. -/
theorem QR.mv {g g' : State} {s s' : St σ} {Q : Bst G g s} {Q' : Bst G g' s'} {Z : W → Prop} (r : QR S q T p cx d lpp nlp Lp g s Q) (h : Q.Le Z Q') (hm : ∀ a, KpA a → s'.mem a = s.mem a) (hs : S' g' s' Q') : QR S' q T p cx d lpp nlp Lp g' s' Q' := by
  have xc : ∀ a : W, XcW a → s'.mem a = s.mem a := fun a ha => hm a (.bv (by unfold XcW at ha; unfold BvW; omega) (fun x => by have := ownXO x; unfold XcW at ha; omega) fun x => by unfold SeA at x; unfold XcW at ha; omega)
  have ps : ∀ a : W, Pst a → s'.mem a = s.mem a := fun a ha => hm a (.bv ha.bk (fun x => by have := ownXO x; unfold Pst at ha; omega) ha.nse)
  have hdl := r.cx.dl
  refine ⟨r.tl.move h fun a ha => ?_, ⟨(xc _ (.inl rfl)).trans r.cx.xd, r.cx.dl, r.cx.no, fun i hi => ?_⟩, ?_, ⟨(ps _ (by unfold Pst; decide)).trans r.lp.p, (ps _ (by unfold Pst; decide)).trans r.lp.n, ⟨⟨r.lp.arr.ids.1, fun i hi => ?_⟩, r.lp.arr.len, r.lp.arr.al, r.lp.arr.ln, r.lp.arr.st⟩, r.lp.kp⟩, hs⟩
  · have := ha.num r.tl.pl.2.1 r.tl.pl.2.2
    exact hm a (.bv (by unfold Pst Arn at this; unfold BvW; omega) (fun x => by have := ownXO x; unfold Pst Arn at *; omega) fun x => by unfold SeA at x; unfold Pst Arn at this; omega)
  · obtain ⟨w, h1, h2, h3⟩ := r.cx.cell i hi
    exact ⟨w, (ld32_congr (by rw [xcA_nat (by omega)]; omega) (xc _ (.inr (by rw [xcA_al (by omega)]; omega)))).trans h1, h2, fun T hT => h.den _ _ (h3 T hT)⟩
  · have := h.den _ _ r.s0
    unfold S0R; rw [ps _ (by unfold Pst; decide)]; exact this
  · have h1 := r.lp.arr.al
    have h2 := r.lp.arr.ids.1
    exact (ld32_congr (by rw [ad4_toNat (by omega)]; omega) (hm _ (r.lp.kp i hi))).trans (r.lp.arr.ids.2 i hi)

theorem QR.kept [hS : SeS S] {Z : W → Prop} (hZ : ∀ a, Z a → TbW tXO a ∨ ChW a) : Kept Z (QR (G := G) S q T p cx d lpp nlp Lp) := ⟨fun Q Q' h r =>
  r.mv h (fun a ha => h.mem a ha.2.1 (fun x => ha.2.2 ((hZ a x).imp_right .inl)) ha.1) (hS.move r.se h.den fun a ha => h.mem a ha.bv.nqu (fun x => (hZ a x).elim ha.nxo fun x => x.nbv ha.bv) ha.bv.g)⟩

instance [SeS S] : Kept (TbW tXO) (QR (G := G) S q T p cx d lpp nlp Lp) := QR.kept fun _ => .inl
instance [SeS S] : Kept ChW (QR (G := G) S q T p cx d lpp nlp Lp) := QR.kept fun _ => .inr
instance [SeS S] : Kept NoW (QR (G := G) S q T p cx d lpp nlp Lp) := QR.kept fun _ x => x.elim

/-- The memo of a query. -/
def FQ (q : QCtx) (n : Nat) : Option (Nat → Expr → Expr → Prop) := if n = 3 then some (opQ q) else none

instance {F : Nat → Option (Nat → Expr → Expr → Prop)} : Kept ChW (Wk (G := G) F []) :=
  RwM.kept (hΨ := fun c t w => inferInstance) (MemoT.of G (.head _)) prmNil fun q hq => ⟨fun x => hq.nbv ((MemoT.of G (T := tXO) (.head _)).num q x), fun _ h => nomatch h⟩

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
abbrev Qlt (V : Type w) [ConLeche.SetTheory V] (S : ∀ (g : State) (s : St σ), Bst G g s → Prop) (q : QCtx) (T : Nat → Expr) (p : W) (cx : Nat → Option Expr) (d : Nat) (lpp nlp : W) (Lp : List W) (Q0 : Bst G g s) (P : ConLeche.Model.EnvModel V G.env → Prop) (L : List (W × Expr)) (s' : St σ) : Prop :=
  Wlt V ClW (QR S q T p cx d lpp nlp Lp) (FQ q) Q0 P L s'

/-- **`q_abs`** is `qAbs`, of a term without loose bound variables. -/
theorem Blt.qabs [SeS S] (h : Qlt V S q T p cx d lpp nlp Lp Q0 P L s') {N dw : W} {t : Expr} (hm : (N, t) ∈ L) :
    wp (Fd C Nm.prog (nm [113, 95, 97, 98, 115]) [N, dw]) (fun w s2 => ∃ r, qAbs q dw.toNat 0 t = some r ∧ t.looseBVarsBounded 0 = true ∧ Qlt V S q T p cx d lpp nlp Lp Q0 P ((w, r) :: L) s2) X s' := by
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
  refine wp_retS (wp_call ((go_q (V := V) (Z := ClW) (R := QR (G := G) S q T p cx d lpp nlp Lp) (F := FQ q) (Q0 := Q0) (P := P) (fun _ => .inl) (q := q) (T := T) (p := p) rfl (fun _ _ _ r => r.tl) h.dec hm (by rw [e1]; omega)).imp (fun w s2 ⟨r, h1, h2⟩ => wp_pure ⟨r, ?_, hb, h2⟩) fun _ _ _ x => wp_throw x))
  have h1 : qAbs q ((dw <<< (12 : Nat)).toNat / 4096) ((dw <<< (12 : Nat)).toNat % 4096) t = some r := h1
  rw [e1, show 4096 * dw.toNat / 4096 = dw.toNat by omega, show 4096 * dw.toNat % 4096 = 0 by omega] at h1
  exact h1

/-- What `R` says, and nodes it knows. -/
theorem Blt.tell (h : Qlt V S q T p cx d lpp nlp Lp Q0 P L s') : ∃ (g1 : State) (Q : Bst G g1 s'), QR S q T p cx d lpp nlp Lp g1 s' Q ∧ ∀ x T', Q.D x T' → Qlt V S q T p cx d lpp nlp Lp Q0 P ((x, T') :: L) s' := h.say

theorem prmKeep {F : Nat → Option (Nat → Expr → Expr → Prop)} : Kept SeA (Wk (G := G) F []) :=
  RwM.kept (hΨ := fun c t w => inferInstance) (MemoT.of G (.head _)) prmNil fun q hq => ⟨hq.nxo, fun _ h => nomatch h⟩

/-- **The area of the closed forms is written.** -/
theorem Blt.sea {s2 : St σ} (h : Qlt V S q T p cx d lpp nlp Lp Q0 P L s') (hφ : s2.ffi = s'.ffi) (hm : ∀ a, ¬ SeA a → s2.mem a = s'.mem a)
    (hS : ∀ {g : State} (Q : Bst G g s') (Q' : Bst G g s2), S g s' Q → (∀ w t, Q.D w t → Q'.D w t) → (∀ r ∈ L, Q'.D r.1 r.2) → S' g s2 Q') : Qlt V S' q T p cx d lpp nlp Lp Q0 P L s2 := by
  obtain ⟨g1, sg, Q, hq, h1, ⟨h2, h2'⟩, h3⟩ := h
  obtain ⟨Q', q1, -, -⟩ := Q.cel (s' := s2) (Z := SeA) (by rw [hφ]; exact .refl _) hm fun a ha => by unfold SeA at ha; unfold Cel BvW; omega
  have h4 : ∀ r ∈ L, Q'.D r.1 r.2 := fun r hr => q1.den _ _ (h3 r hr)
  exact ⟨g1, sg, Q', hq, h1.trans (q1.mono fun _ x => .inr (.inr x)), ⟨h2.mv q1 (fun a ha => hm a fun x => ha.2.2 (.inr (.inr x))) (hS Q Q' h2.se q1.den h4), prmKeep.keep _ _ q1 h2'⟩, h4⟩

theorem Fd_q_seal (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [113, 95, 115, 101, 97, 108]) [] = Nm.l_q_seal C := by unfold Fd; rw [Nm.F_q_seal hctx]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`q_seal`**: afterwards the closed forms are there. -/
theorem q_seal_wp (h : Qlt V (Sea q T) q T p cx d lpp nlp Lp Q0 P L s') : wp (Nm.l_q_seal C) (fun _ s2 => Qlt V (SeF q T) q T p cx d lpp nlp Lp Q0 P L s2) X s' := by
  dsimp only [Nm.l_q_seal, Nm.s_q_seal]
  have cel : ∀ (s2 : St σ) (a : W), a.toNat % 8 = 0 → BvW a → ld64 C s2.mem a = some (s2.mem a) := fun s2 a a1 a2 => ld64_dom (G.hA _ a1 (by unfold BvW at a2; omega) (by unfold BvW at a2; omega))
  obtain ⟨g1, Q1, r1, -⟩ := h.tell
  have hnq : q.nq < 2 ^ 30 := by have := r1.tl.pl; omega
  refine wp_ev (a := nw q.nq) (by rw [← r1.tl.nq]; exact cel _ _ (by decide) (by unfold BvW; decide)) (wp_ev (cel _ _ (by decide) (by unfold BvW; decide)) (wp_ite (fun e => wp_pure ?_) fun _ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun hc => ?_))
  · exact h.sea rfl (fun _ _ => rfl) fun Q Q' hs hd _ => ⟨e, (hs.cl (by omega) e).move hd fun _ _ => rfl⟩
  have hc : q.nq ≤ 131072 := by
    refine Nat.le_of_not_lt fun x => hc (BitVec.lt_def.2 ?_)
    rw [nw_toNat (by omega)]; exact x
  refine wp_retS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 1) (n := q.nq) (by omega) (fun j vs s2 => j ≤ q.nq ∧ vs = [nw j, nw q.nq] ∧ Qlt V (SeP q T j) q T p cx d lpp nlp Lp Q0 P L s2)
    (fun j vs s2 ⟨h, k, _⟩ => by subst k; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, h.sea rfl (fun _ _ => rfl) fun _ _ _ _ _ => ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  · rintro j vs s2 hj ⟨-, rfl, h2⟩
    obtain ⟨g2, Q2, r2, say⟩ := h2.tell
    obtain ⟨v, _, v1, -, v3, -⟩ := r2.tl.ent j hj
    refine wp_ev (a := p) (by rw [← r2.tl.qb]; exact cel _ _ (by decide) (by unfold BvW; decide)) (wp_ev (a := v) (by exact v1) (wp_call ((Blt.qabs (dw := nw j) (say v _ v3).dec.dec (.head _)).imp (fun w s3 ⟨r, b1, b2, b3⟩ => ?_) fun _ _ _ x => wp_throw x)))
    rw [nw_toNat (by omega)] at b1
    obtain ⟨c1, c2⟩ := seC_nat (j := j) (by omega)
    have c3 := align8_toNat (seC j)
    have hw : w.toNat < 2 ^ 32 := by obtain ⟨_, Q3, _, _, _, _, k⟩ := b3; exact (k _ (.head _)).lt.2
    obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s3.mem) (a := seC j) w (by omega) (G.hA _ (by omega) (by omega) (by omega))
    refine wp_upd (by exact e1) (wp_pure ⟨hj, by show [nw j + 1, _] = _; rw [show nw j + 1 = nw (j + 1) from nw_add' (i := j) (j := 1) (by omega)], ?_⟩)
    refine Blt.sub (b3.sea (S' := SeP q T (j + 1)) (s2 := ⟨m', s3.clock, s3.ffi⟩) rfl (fun a ha => e4 a fun x => ha (by rw [x]; exact c2)) fun Q Q' hs hd hL => ⟨by omega, fun i hi => ?_⟩) fun x hx => .tail _ (.tail _ hx)
    by_cases c : i = j
    · subst c
      exact ⟨w, r, e2.trans (congrArg some (lo32_of hw)), b1, b2, hL _ (.head _)⟩
    · obtain ⟨w', r', f1, f2, f3, f4⟩ := hs.2 i (by omega)
      obtain ⟨d1, d2⟩ := seC_nat (j := i) (by omega)
      exact ⟨w', r', (e3 _ (by omega) fun x => by have := congrArg BitVec.toNat x; omega).trans f1, f2, f3, hd _ _ f4⟩
  · rintro vs s2 ⟨-, rfl, h2⟩
    refine wp_upd (m := upd1 s2.mem 292057776696 (nw q.nq)) (by exact st64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_pure ?_)
    refine h2.sea (s2 := ⟨upd1 s2.mem 292057776696 (nw q.nq), s2.clock, s2.ffi⟩) rfl (fun a ha => upd1_ne _ _ fun x => ha (.inl (by rw [x]; rfl))) fun Q Q' hs hd _ => ⟨upd1_self s2.mem 292057776696 (nw q.nq), hs.1, fun i hi => ?_⟩
    obtain ⟨w', r', f1, f2, f3, f4⟩ := hs.2 i hi
    obtain ⟨d1, d2⟩ := seC_nat (j := i) (by omega)
    have d3 := align8_toNat (seC i)
    exact ⟨w', r', (ld32_congr (by omega) (upd1_ne _ _ fun x => by have := congrArg BitVec.toNat x; rw [show (292057776696 : W).toNat = 292057776696 from rfl] at this; omega)).trans f1, f2, f3, hd _ _ f4⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`q_close`.** -/
theorem q_close_wp (hcx : ∀ i T, cx i = some T → CovX cx T) (h : Qlt V (Sea q T) q T p cx d lpp nlp Lp Q0 P L s') {N : W} {t : Expr} (hm : (N, t) ∈ L) :
    wp (Fd C Nm.prog (nm [113, 95, 99, 108, 111, 115, 101]) [N]) (fun w s2 => ∃ rs rt, Closes q (domQ q.nq T cx) rs ∧ rs.length = q.nq + d ∧ qAbs q (q.nq + d) 0 t = some rt ∧ t.looseBVarsBounded 0 = true ∧ (TyC G.env (rs.foldr Expr.lam rt) ∧ (rs.foldr Expr.lam rt).allLevelParamsDefined (nms Q0.fs.atoms Lp) = true) ∧
      Qlt V (Sea q T) q T p cx d lpp nlp Lp Q0 P ((w, rs.foldr Expr.lam rt) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_q_close G.hctx]; show wp (Nm.l_q_close C N) _ _ _
  dsimp only [Nm.l_q_close, Nm.s_q_close]
  have cel : ∀ (s2 : St σ) (a : W), a.toNat % 8 = 0 → BvW a → ld64 C s2.mem a = some (s2.mem a) := fun s2 a a1 a2 => ld64_dom (G.hA _ a1 (by unfold BvW at a2; omega) (by unfold BvW at a2; omega))
  have rd : ∀ {L' : List (W × Expr)} {s2 : St σ}, Qlt V (SeF q T) q T p cx d lpp nlp Lp Q0 P L' s2 → ld64 C s2.mem 292057776656 = some (nw q.nq) ∧ ld64 C s2.mem 68719478280 = some (nw d) ∧ ld64 C s2.mem 292057776664 = some p ∧
      ld64 C s2.mem 292057776672 = some lpp ∧ ld64 C s2.mem 292057776680 = some nlp ∧ ld64 C s2.mem 68719478616 = some (s2.mem 68719478616) := fun h => by
    obtain ⟨_, _, r, -⟩ := h.tell
    exact ⟨by rw [← r.tl.nq]; exact cel _ _ (by decide) (by unfold BvW; decide), by rw [← r.cx.xd]; exact cel _ _ (by decide) (by unfold BvW; decide), by rw [← r.tl.qb]; exact cel _ _ (by decide) (by unfold BvW; decide),
      by rw [← r.lp.p]; exact cel _ _ (by decide) (by unfold BvW; decide), by rw [← r.lp.n]; exact cel _ _ (by decide) (by unfold BvW; decide), cel _ _ (by decide) (by unfold BvW; decide)⟩
  refine wp_retS (wp_seqS ?_)
  rw [Fd_q_seal G.hctx]
  refine wp_call ((q_seal_wp h.dec).imp (fun _ s1 h => wp_pure ?_) fun _ _ _ x => wp_throw x)
  show wp _ _ _ _
  obtain ⟨hnq, hd⟩ : q.nq < 2 ^ 30 ∧ d ≤ 65536 := by
    obtain ⟨_, _, r, -⟩ := h.tell
    have := r.tl.pl; exact ⟨by omega, r.cx.dl⟩
  obtain ⟨l1, l2, -⟩ := rd h
  have add : ∀ i, i ≤ d → (nw q.nq + nw i : W).toNat = q.nq + i := fun i hi => by rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega)]; omega
  have sub1 : ∀ i, nw (i + 1) - 1 = nw i := fun i => by rw [← nw_add i 1]; exact BitVec.add_sub_cancel _ _
  have dn0 : ∀ i, i < 2 ^ 32 → nw i = 0 → i = 0 := fun i hi e => by have := congrArg BitVec.toNat e; rwa [nw_toNat hi] at this
  refine wp_ev l1 (wp_ev l2 (wp_popS (wp_call ((Blt.qabs h.dec hm).imp (fun w s2 ⟨rt, a1, a2, h2⟩ => ?_) fun _ _ _ x => wp_throw x))))
  rw [add d (Nat.le_refl _)] at a1
  refine wp_popS (wp_seqI (fun vs s3 => ∃ rs r, vs = [r, 0, nw q.nq, N] ∧ rs.length = d ∧ ClS q (domQ q.nq T cx) q.nq rs ∧ Qlt V (SeF q T) q T p cx d lpp nlp Lp Q0 P ((r, rs.foldr Expr.lam rt) :: L) s3) ?_ ?_)
  · -- the free variables
    refine wp_while (fun vs s3 => ∃ j rs r, j + rs.length = d ∧ vs = [r, nw j, nw q.nq, N] ∧ ClS q (domQ q.nq T cx) (q.nq + j) rs ∧ Qlt V (SeF q T) q T p cx d lpp nlp Lp Q0 P ((r, rs.foldr Expr.lam rt) :: L) s3) ?_ ⟨d, [], w, rfl, rfl, .nil, h2⟩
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
      Qlt V (SeF q T) q T p cx d lpp nlp Lp Q0 P ((tw, rd) :: (r, rs.foldr Expr.lam rt) :: L) s4) (wp_ite (fun v0 => wp_pure ?_) fun v0 => ?_) ?_)))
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
  refine wp_seqI (fun vs s4 => ∃ rs r, vs = [r, 0, nw q.nq, N] ∧ rs.length = q.nq + d ∧ ClS q (domQ q.nq T cx) 0 rs ∧ Qlt V (SeF q T) q T p cx d lpp nlp Lp Q0 P ((r, rs.foldr Expr.lam rt) :: L) s4) ?_ ?_
  · refine wp_while (fun vs s3 => ∃ j rs r, j + rs.length = q.nq + d ∧ j ≤ q.nq ∧ vs = [r, nw j, nw q.nq, N] ∧ ClS q (domQ q.nq T cx) j rs ∧ Qlt V (SeF q T) q T p cx d lpp nlp Lp Q0 P ((r, rs.foldr Expr.lam rt) :: L) s3) ?_ ⟨q.nq, rs, r, by rw [hl], Nat.le_refl _, rfl, hc, h3⟩
    rintro _ s3 ⟨j, rs, r, hj, hjq, rfl, hc, h3⟩
    refine ⟨nw j, rfl, fun e => ?_, fun e => ?_⟩
    · obtain rfl := dn0 j (by omega) e
      exact ⟨rs, r, rfl, by omega, hc, h3⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : j ≠ 0 := fun x => e (by rw [x]; rfl); omega⟩
    nrm
    rw [sub1]
    have h3 := h3.dec
    obtain ⟨g1, Q1, r1, say⟩ := h3.tell
    obtain ⟨w5, r5, b0, b1, b2, b4⟩ := r1.se.2.2 i (by omega)
    refine wp_ev (a := w5) (by exact b0) (wp_popS ?_)
    rw [Fd_ndmk G.hctx]
    refine wp_call (((say w5 r5 b4).dec.lam (.head _) (.tail _ (.head _))).imp (fun w6 s6 h6 => wp_pure ?_) fun _ _ _ x => wp_throw x)
    refine ⟨i, r5 :: rs, w6, by rw [List.length_cons]; omega, by omega, rfl, ClS.cons hc (by rw [domQ_lt (by omega)]; exact b1) (by rw [domQ_lt (by omega)]; exact b2), h6.sub fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact .head _
    · exact .tail _ (.tail _ (.tail _ hp))
  -- the test
  rintro _ s4 ⟨rs, r, rfl, hl, hc, h4⟩
  nrm
  obtain ⟨-, -, -, l4, l5, -⟩ := rd h4
  obtain ⟨g1, Q1, r1, -⟩ := h4.dec.tell
  refine wp_ev l4 (wp_ev l5 (wp_call ((Blt.syn h4.dec (fun _ x => .inr (.inl x)) (.head _) r1.lp.arr).imp (fun w5 s5 ⟨h5, q5⟩ => wp_ite (fun e => wp_pure ?_) fun _ => wp_throw (G.hE _ _)) fun _ _ _ x => wp_throw x)))
  exact ⟨rs, rt, hc.closes hcx, hl, a1, a2, q5 e, h5.sea rfl (fun _ _ => rfl) fun _ _ hs hd _ => ⟨fun _ => by rw [hs.1, nw_toNat (by omega)]; exact Nat.le_refl _, fun _ _ => hs.2.move hd fun _ _ => rfl⟩⟩
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.q_close_wp
