import ConPanqueque.Lift.Trial.ExTab
import ConPanqueque.Lift.Trial.BkTm

/-!
# Trial: the telescope of the queries

**`TeleR q T p`**: the constants of the block that are variables of the queries: `q.nq` of them, the entry `j`
at `p + 8 j` holds the type `T j` and the levels `q.lv j`; the small map finds the place of a name.
**`go_q`**: the walk `rw_go` with the operation `QABS` is `qAbs`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (Des opQ opQ_des QCtx qAbs)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- A key of the small map. -/
def imK (k tag : Nat) : W := nw k ||| nw tag <<< (40 : Nat)

theorem imK_nat {k tag : Nat} (hk : k < 2 ^ 32) (ht : tag < 2 ^ 24) : (imK k tag).toNat = 2 ^ 40 * tag + k := by
  have e : (nw tag <<< (40 : Nat) : W).toNat = 2 ^ 40 * tag := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  unfold imK
  rw [BitVec.toNat_or, e, nw_toNat hk, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- A place in the small map: one more, 0 for none. -/
def posW : Option Nat → W
  | none => 0
  | some j => nw (j + 1)

/-- The entry `j` of an array of pairs. -/
abbrev pr8 (p : W) (j : Nat) : W := p + nw j <<< (3 : Nat)

theorem pr8_nat {p : W} {j : Nat} (hj : j < 2 ^ 31) (hp : p.toNat < 2 ^ 40) : (pr8 p j).toNat = p.toNat + 8 * j ∧ (pr8 p j + 4).toNat = p.toNat + 8 * j + 4 := by
  have e : (nw j <<< (3 : Nat) : W).toNat = 8 * j := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have e1 : (p + nw j <<< (3 : Nat)).toNat = p.toNat + 8 * j := by rw [BitVec.toNat_add, e]; omega
  exact ⟨e1, by show (p + nw j <<< (3 : Nat) + 4).toNat = _; rw [BitVec.toNat_add, e1, show (4 : W).toNat = 4 from rfl]; omega⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X}

/-- **The constants of the block that are variables of the queries.** -/
structure TeleR (q : QCtx) (T : Nat → Expr) (p : W) (g : State) (s : St σ) (Q : Bst G g s) : Prop where
  nq : s.mem 292057776656 = nw q.nq
  qb : s.mem 292057776664 = p
  pl : p.toNat % 8 = 0 ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 8 * q.nq ≤ 287762808832
  ent : ∀ j, j < q.nq → ∃ (w : W) (i : Nat), ld32 C s.mem (pr8 p j) = some w ∧ ld32 C s.mem (pr8 p j + 4) = some (nw i) ∧ Q.D w (T j) ∧ i < Q.fs.atoms.nls ∧ i < 2 ^ 32 ∧ Q.fs.atoms.lvls i = q.lv j
  im : ∃ f, T64.Map64 C s.mem imT.d imT.p imT.cap f ∧ ∀ k, k < 2 ^ 27 → f (imK k 8) = posW (q.pos (Q.fs.atoms.name k))
  lt : ∀ {c j}, q.pos c = some j → j < q.nq

/-- The words of the telescope at `p` with `n` entries. -/
def TlW (p : W) (n : Nat) (a : W) : Prop := a = 292057776656 ∨ a = 292057776664 ∨ (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 * n) ∨ T64.Own imT.d imT.p imT.cap a

theorem TeleR.move {q : QCtx} {T : Nat → Expr} {p : W} {g g' : State} {s s' : St σ} {Q : Bst G g s} {Q' : Bst G g' s'} (h : TeleR q T p g s Q) {Z : W → Prop} (hq : Q.Le Z Q') (hm : ∀ a, TlW p q.nq a → s'.mem a = s.mem a) : TeleR q T p g' s' Q' := by
  obtain ⟨a1, a2, a3⟩ := h.pl
  refine ⟨(hm _ (.inl rfl)).trans h.nq, (hm _ (.inr (.inl rfl))).trans h.qb, h.pl, fun j hj => ?_, ?_, h.lt⟩
  · obtain ⟨w, i, h1, h2, h3, h4, h5, h6⟩ := h.ent j hj
    obtain ⟨e1, e2⟩ := pr8_nat (p := p) (j := j) (by omega) (by omega)
    have k1 := align8_toNat (pr8 p j); have k2 := align8_toNat (pr8 p j + 4)
    exact ⟨w, i, (ld32_congr (by omega) (hm _ (.inr (.inr (.inl (by omega)))))).trans h1, (ld32_congr (by omega) (hm _ (.inr (.inr (.inl (by omega)))))).trans h2, hq.den _ _ h3, (hq.ls i h4).1, h5, (hq.ls i h4).2.trans h6⟩
  · obtain ⟨f, h1, h2⟩ := h.im
    exact ⟨f, h1.frame (imLay G.hA) fun a ha => hm a (.inr (.inr (.inr ha))), fun k hk => by rw [hq.name]; exact h2 k hk⟩

theorem TlW.num {p : W} {n : Nat} (h1 : 283467841536 ≤ p.toNat) (h2 : p.toNat + 8 * n ≤ 287762808832) {a : W} (h : TlW p n a) : Pst a ∨ (Arn a ∧ a.toNat < p.toNat + 8 * n) := by
  rcases h with rfl | rfl | h | h
  · left; unfold Pst; decide
  · left; unfold Pst; decide
  · right; unfold Arn; omega
  · left; have := ownIm h; unfold Pst; omega

instance {q : QCtx} {T : Nat → Expr} {p : W} : Kept (TbW tXO) (TeleR (G := G) q T p) := ⟨fun Q Q' h r => r.move h fun a ha => by
  have := ha.num r.pl.2.1 r.pl.2.2
  exact keepW h (by unfold Pst Arn at this; unfold BvW; omega) (by unfold Pst Arn at this; omega)⟩

/-- **The small map is asked.** -/
theorem TeleR.get {q : QCtx} {T : Nat → Expr} {p : W} {g : State} {s : St σ} {Q : Bst G g s} (h : TeleR q T p g s Q) {k : Nat} (hk : k < 2 ^ 27) :
    wp (Nm.l_ind_tget C (nw k) 8) (fun w s2 => w = posW (q.pos (Q.fs.atoms.name k)) ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) X s := by
  obtain ⟨f, h1, h2⟩ := h.im
  dsimp only [Nm.l_ind_tget, Nm.s_ind_tget]
  have ek : (nw k ||| 8 <<< (40 : Nat) : W) = imK k 8 := rfl
  have h0 : imK k 8 ≠ 0 := fun e => by have := congrArg BitVec.toNat e; rw [imK_nat (by omega) (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  refine wp_retS (wp_call ((T64.tab_get_wp (s := s.dec) (imLay G.hA) h1 h0).imp (fun w s2 ⟨e1, e2, e3⟩ => wp_pure ⟨e1.trans (h2 k hk), e2, e3⟩) fun _ _ _ x => wp_throw x))

section
variable {g : State} {s s' : St σ} {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop} {F : Nat → Option (Nat → Expr → Expr → Prop)}
variable [hR : Kept (TbW tXO) R]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`rw_lf_q`**: the leaves of the abstraction. -/
theorem lf_q_wp {q : QCtx} {T : Nat → Expr} {p : W} (hT : ∀ g s Q, R g s Q → TeleR q T p g s Q) {N c : W} {t : Expr} {L : List (W × Expr)} {s' : St σ} (h : Wlt V Z R F Q0 P L s') (hm : (N, t) ∈ L) (hc : c.toNat < 2 ^ 28) :
    wp (Fd C Nm.prog (nm [114, 119, 95, 108, 102, 95, 113]) [N, c]) (fun w s2 => (w = 0 ∧ Wlt V Z R F Q0 P L s2 ∧ Des (opQ q) 1 c.toNat t) ∨ (w ≠ 0 ∧ ∃ t', opQ q c.toNat t t' ∧ Wlt V Z R F Q0 P ((w, t') :: L) s2)) X s' := by
  haveI : Kept NoW R := hR.no
  have hk := low12 c
  have hd := hi12 c
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  have hW : ∀ {s2 : St σ}, s2.mem = s'.mem → s2.ffi = s'.ffi → Wlt V Z R F Q0 P L s2 := fun e1 e2 => Blt.still (R := And2 R (Wk F [])) ⟨g1, sg, Q, hq, h1, hr, h2⟩ e1 e2
  have hh := hW (s2 := s') rfl rfl
  have tl := hT _ _ _ hr.1
  obtain ⟨p1, p2, p3⟩ := tl.pl
  have hN : Q.D N t := h2 _ hm
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view hN
  unfold Fd
  rw [Nm.F_rw_lf_q G.hctx]
  show wp (Nm.l_rw_lf_q C N c) _ _ _
  dsimp only [Nm.l_rw_lf_q, Nm.s_rw_lf_q]
  have cel : ∀ a : W, a.toNat % 8 = 0 → 292057776128 ≤ a.toNat → a.toNat < 292057777000 → ld64 C s'.mem a = some (s'.mem a) := fun a a1 a2 a3 => ld64_dom (G.hA _ a1 (by omega) (by omega))
  have ld1 : ld64 C s'.mem 292057776656 = some (nw q.nq) := by rw [← tl.nq]; exact cel _ (by decide) (by decide) (by decide)
  have ld2 : ld64 C s'.mem 292057776664 = some p := by rw [← tl.qb]; exact cel _ (by decide) (by decide) (by decide)
  have hnq : q.nq < 2 ^ 31 := by omega
  refine wp_ev r.tg (wp_retS ?_)
  cases v with
  | @const k ls e e' h h1 h2 =>
    subst e e'
    refine wp_seqS (wp_ite (fun _ => ?_) fun x => absurd rfl x)
    refine wp_ev r.a (wp_call ((TeleR.get (Q := Q.still (s' := s'.dec) rfl rfl) (s := s'.dec) (tl.move (Q.le_still (s' := s'.dec) (Z := NoW) rfl rfl) fun _ _ => rfl) h).imp (fun w s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x))
    have e1 : w = posW (q.pos (Q.fs.atoms.name k)) := e1
    cases hp : q.pos (Q.fs.atoms.name k) with
    | none =>
      rw [hp] at e1
      refine wp_ite (fun _ => wp_pure (.inr ⟨hh.ne0 hm, _, ?_, (hW e2 e3).sub (mem1 hm fun _ hp => hp)⟩)) fun x => absurd e1 x
      show qAbs _ _ _ _ = _
      rw [qAbs, hp]
    | some j =>
      rw [hp] at e1
      have hj := tl.lt hp
      have ew : w.toNat = j + 1 := by rw [e1]; exact nw_toNat (by omega)
      refine wp_ite (fun x => by rw [x] at ew; exact nomatch ew) fun _ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => ?_
      have q1 : j < c.toNat / 4096 := by
        refine Nat.lt_of_not_le fun x => q1 ?_
        rw [BitVec.lt_def, hd, ew]; omega
      obtain ⟨w', i, h3, h4, h5, h6, h7, h8⟩ := tl.ent j hj
      have ew1 : w - 1 = nw j := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub, ew, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega)
      refine wp_ev (by rw [e2]; exact r.b) (wp_ev (by rw [e2]; exact ld2) (wp_ev (by rw [e2, ew1]; exact h4) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => wp_popS ?_)))
      have hls : nw ls = nw i := Classical.not_not.1 q2
      have hls : ls = i := nw_inj h1 h7 hls
      have e4 : c >>> (12 : Nat) - w + (c &&& 4095) = nw (c.toNat / 4096 - (j + 1) + c.toNat % 4096) := BitVec.eq_of_toNat_eq (by rw [nw_toNat (by omega), BitVec.toNat_add, BitVec.toNat_sub, hd, hk, ew]; omega)
      rw [e4, Fd_ndmk G.hctx]
      refine wp_call (((hW e2 e3).dec.bvar (by omega)).imp (fun w3 s6 g7 => wp_pure (.inr ⟨g7.ne0 (.head _), _, ?_, g7⟩)) fun _ _ _ x => wp_throw x)
      show qAbs _ _ _ _ = _
      rw [qAbs, hp]
      show (if _ then _ else _) = _
      rw [ite_eq_left ⟨q1, by rw [hls]; exact h8⟩]
  | @fvar i U e hi o1 h1 =>
    subst e
    refine wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS ?_
    have ei : (nw q.nq + nw i : W).toNat = q.nq + i := by rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat hi]; omega
    refine wp_ev ld1 (wp_ev r.a (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => wp_popS ?_))
    have q1 : q.nq + i < c.toNat / 4096 := Nat.lt_of_not_le fun x => q1 (by rw [BitVec.le_def, hd, ei]; exact x)
    have e4 : c >>> (12 : Nat) - 1 - (nw q.nq + nw i) + (c &&& 4095) = nw (c.toNat / 4096 - 1 - (q.nq + i) + c.toNat % 4096) :=
      BitVec.eq_of_toNat_eq (by rw [nw_toNat (by omega), BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, hd, hk, ei, show (1 : W).toNat = 1 from rfl]; omega)
    rw [e4, Fd_ndmk G.hctx]
    refine wp_call ((hh.dec.bvar (by omega)).imp (fun w3 s6 g7 => wp_pure (.inr ⟨g7.ne0 (.head _), _, ?_, g7⟩)) fun _ _ _ x => wp_throw x)
    show qAbs _ _ _ _ = _
    rw [qAbs, ite_eq_left q1]
  | @proj k i E e e' h h1 o1 h2 =>
    subst e e'
    refine wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS (wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS ?_
    refine wp_ev r.a (wp_call ((TeleR.get (Q := Q.still (s' := s'.dec) rfl rfl) (s := s'.dec) (tl.move (Q.le_still (s' := s'.dec) (Z := NoW) rfl rfl) fun _ _ => rfl) h).imp (fun w s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x))
    have e1 : w = posW (q.pos (Q.fs.atoms.name k)) := e1
    refine wp_ite (fun w0 => wp_pure (wp_pure (.inl ⟨rfl, hW e2 e3, opQ_des _ _ _ (fun _ _ x => nomatch x) (fun _ _ x => nomatch x) fun S j e x => ?_⟩))) fun _ => wp_throw (G.hE _ _)
    obtain ⟨rfl, -, -⟩ := Expr.proj.inj x
    cases hp : q.pos (Q.fs.atoms.name k) with
    | none => rfl
    | some j =>
      have hj := tl.lt hp
      rw [hp, w0] at e1
      have := congrArg BitVec.toNat e1
      rw [show posW (some j) = nw (j + 1) from rfl, nw_toNat (by omega)] at this
      exact nomatch this
  | lit e1 e2 j1 j2 =>
    have k0 : (nw tg : W).toNat = tg := nw_toNat (by omega)
    refine wp_seqS (wp_ite (fun x => by rw [x] at k0; have : (3 : W).toNat = 3 := rfl; omega) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS (wp_ite (fun x => by rw [x] at k0; have : (13 : W).toNat = 13 := rfl; omega) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    exact wp_seqS (wp_ite (fun x => by rw [x] at k0; have : (12 : W).toNat = 12 := rfl; omega) fun _ => wp_pure (wp_pure (.inl ⟨rfl, hh, opQ_des _ _ _ (fun _ _ x => nomatch x) (fun _ _ x => nomatch x) fun _ _ _ x => nomatch x⟩)))
  | bvar | sort | app | lam | pi | letE =>
    refine wp_seqS (wp_ite (fun x => absurd x (by decide)) fun _ => wp_pure ?_)
    show wp _ _ _ _
    nrm
    refine wp_seqS (wp_pure ?_)
    show wp _ _ _ _
    nrm
    exact wp_seqS (wp_pure (wp_pure (.inl ⟨rfl, hh, opQ_des _ _ _ (fun _ _ x => nomatch x) (fun _ _ x => nomatch x) fun _ _ _ x => nomatch x⟩)))

set_option maxRecDepth 20000 in
/-- **The abstraction** is `qAbs`. -/
theorem go_q (hz : ∀ q, TbW tXO q → Z q) {q : QCtx} {T : Nat → Expr} {p : W} (hF : F 3 = some (opQ q)) (hT : ∀ g s Q, R g s Q → TeleR q T p g s Q) : GoOk V Z R F Q0 P 3 (opQ q) := fun h hm hc =>
  rw_go_wp hz hF (by decide) (.inl ⟨rfl, by decide⟩) (fun h hm hc => by
    haveI : Kept NoW R := hR.no
    rw [Fd_rwLf G.hctx]
    dsimp only [Nm.l_rw_lf, Nm.s_rw_lf]
    exact wp_ite (fun x => absurd x (by decide)) fun _ => wp_ite (fun _ => wp_retS (wp_call ((lf_q_wp hT h.dec hm hc).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))) fun x => absurd rfl x) _ rfl h hm hc
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.go_q
