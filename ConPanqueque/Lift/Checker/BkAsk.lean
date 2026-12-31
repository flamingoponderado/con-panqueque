import ConPanqueque.Lift.Checker.BkCl
import ConPanqueque.NM.Blk.Scope

/-!
# the queries of the block checker

**`QB x q T p lpp nlp Lp`**: the telescope of the block's constants, the node `Sort 0` and the level parameters
are in place.  **`Kx.qType`**, **`Kx.qTwo`**: what `q_type` and `q_two` establish (`TypedQ`, `Asked`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (qAbs_lam0 Des opQ opQ_des QCtx qAbs Closes ClS domQ domQ_lt domQ_cx CovX Asked TypedQ ScoQ)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The pool of the block. -/
def PoW (q : W) : Prop := 292326211584 ≤ q.toNat ∧ q.toNat < 292863082496

/-- The words of the telescope that are not in the arena, and those of a query. -/
def QbW (q : W) : Prop := q = 292057776656 ∨ q = 292057776664 ∨ q = 292057776672 ∨ q = 292057776680 ∨ q = 68719478616 ∨ T64.Own imT.d imT.p imT.cap q ∨ PoW q

theorem QbW.pst {q : W} (h : QbW q) : Pst q := by
  unfold Pst
  rcases h with rfl | rfl | rfl | rfl | rfl | h | h
  · decide
  · decide
  · decide
  · decide
  · decide
  · have := ownIm h; omega
  · unfold PoW at h; omega

/-- What the queries change of the words that hold something: the cell of their answer. -/
def QsW (q : W) : Prop := q = 292057776688

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- A word that stays: in the arena below the top, or outside the block checker's memory. -/
def Kx.Sty (x : Kx V G g0 s) (a : W) : Prop := (Arn a ∧ a.toNat < x.top) ∨ (AreaG a ∧ ¬ QuW a ∧ ¬ VolA a) ∨ PoW a

theorem Kx.Sty.kpa {x : Kx V G g0 s} {a : W} (h : x.Sty a) : KpA a := by
  rcases h with ⟨h, -⟩ | ⟨h1, h2, h3⟩ | h
  · exact .bv (.arn h) (fun x => by have := ownXO x; unfold Arn at h; omega) fun x => by unfold SeA at x; unfold Arn at h; omega
  · refine ⟨h1, h2, fun q => h3 ?_⟩
    rcases q with q | q | q
    · exact .inl ((MemoT.of G (T := tXO) (.head _)).num a q)
    · exact .inr (.inl (.inl q))
    · exact .inl q.bv
  · unfold PoW at h; exact .bv (by unfold BvW; omega) (fun x => by have := ownXO x; omega) fun x => by unfold SeA at x; omega

/-- **The telescope is in place.** -/
structure QB (x : Kx V G g0 s) (q : QCtx) (T : Nat → Expr) (p lpp nlp : W) (Lp : List W) : Prop where
  tl : TeleR q T p x.g s x.Q
  pt : p.toNat + 8 * q.nq ≤ x.top
  s0 : S0R x.g s x.Q
  lp : LpR lpp nlp Lp x.g s x.Q
  st : ∀ i, i < Lp.length → x.Sty (align8 (ad4 lpp i))
  se : x.gh = (q, T)

variable {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W}

theorem QB.move {x : Kx V G g0 s} (h : QB x q T p lpp nlp Lp) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ a, Z a → ¬ QbW a) : QB y q T p lpp nlp Lp := by
  have ps : ∀ a, QbW a → s'.mem a = s.mem a := fun a ha => hl.ps a ha.pst fun z => hZ a z ha
  have ar : ∀ a, Arn a → a.toNat < x.top → s'.mem a = s.mem a := fun a a1 a2 => hl.ar a a1 (Nat.lt_of_lt_of_le a2 hk)
  have pt := h.pt
  refine ⟨h.tl.move hl.q fun a ha => ?_, Nat.le_trans h.pt hl.top, ?_, ⟨(ps _ (.inr (.inr (.inl rfl)))).trans h.lp.p, (ps _ (.inr (.inr (.inr (.inl rfl))))).trans h.lp.n, ⟨⟨h.lp.arr.ids.1, fun i hi => ?_⟩, h.lp.arr.len, h.lp.arr.al, h.lp.arr.ln, h.lp.arr.st⟩, h.lp.kp⟩, fun i hi => ?_, (hl.se fun z => hZ _ z (.inl rfl)).trans h.se⟩
  · have pl := h.tl.pl
    rcases ha with rfl | rfl | ha | ha
    · exact ps _ (.inl rfl)
    · exact ps _ (.inr (.inl rfl))
    · exact ar a (by unfold Arn; omega) (by omega)
    · exact ps a (.inr (.inr (.inr (.inr (.inr (.inl ha))))))
  · have := hl.den h.s0
    unfold S0R; rw [ps _ (.inr (.inr (.inr (.inr (.inl rfl)))))]; exact this
  · have h1 := h.lp.arr.al
    have h2 := h.lp.arr.ids.1
    refine (ld32_congr (by rw [ad4_toNat (by omega)]; omega) ?_).trans (h.lp.arr.ids.2 i hi)
    rcases h.st i hi with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | a1
    · exact ar _ a1 a2
    · exact hl.q.mem _ a2 a3 a1
    · exact ps _ (.inr (.inr (.inr (.inr (.inr (.inr a1))))))
  · exact (h.st i hi).imp_left fun ⟨a1, a2⟩ => ⟨a1, Nat.lt_of_lt_of_le a2 hl.top⟩

theorem QB.no {x : Kx V G g0 s} (h : QB x q T p lpp nlp Lp) {k : Nat} {y : Kx V G g0 s'} (hl : x.Le k NoW y) (hk : x.top ≤ k) : QB y q T p lpp nlp Lp := h.move hl hk fun _ x => x.elim

/-! ### From the context to the closed forms -/

/-- **The terms are closed**: from the context `cx` to the walks of `q_close`. -/
theorem Kx.toQ {x : Kx V G g0 s} (h : QB x q T p lpp nlp Lp) {cx : Nat → Option Expr} {d : Nat} (ha : x.Add cx d fun _ => False) {L : List (W × Expr)} (hL : ∀ r ∈ L, x.D r.1 r.2) :
    Qlt V (Sea q T) q T p cx d lpp nlp Lp x.Q (fun _ => True) L s := by
  obtain ⟨f, f1, f2⟩ := ha.memo
  refine ⟨x.g, [], x.Q, .nil fun _ => trivial, .refl _, ⟨⟨h.tl, ⟨ha.xd, ha.dl, ha.no, fun i hi => ?_⟩, h.s0, h.lp, by have := x.sea; rw [h.se] at this; exact this⟩, (fun _ h => nomatch h), f, f1, fun K hK => ?_⟩, hL⟩
  · obtain ⟨w, h1, h2, h3⟩ := ha.cell i hi
    exact ⟨w, h1, h2, fun T hT => (h3 T hT).1⟩
  · obtain ⟨N, t, k1, k2, -⟩ := f2 K hK
    refine ⟨N, cur 12 0, t, k1, by decide, k2, ?_⟩
    have : FQ q (cur 12 0 / 2 ^ 28) = none := by unfold FQ; exact ite_eq_right (by decide)
    unfold WkΨ; rw [this]; trivial

/-- **Back from the walks of a query.** -/
theorem Kx.ofQ (x : Kx V G g0 s) {cx : Nat → Option Expr} {d : Nat} {L : List (W × Expr)} (h : Qlt V (Sea q T) q T p cx d lpp nlp Lp x.Q (fun _ => True) L s') (hp : p.toNat + 8 * q.nq ≤ x.top) (hs : ∀ i, i < Lp.length → x.Sty (align8 (ad4 lpp i))) (hg : x.gh = (q, T)) :
    ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ QB y q T p lpp nlp Lp ∧ CxR cx d y.g s' y.Q ∧ ∀ r ∈ L, y.D r.1 r.2 := by
  obtain ⟨g', sg, Q', hq, h1, ⟨h2, -, f, h3, -⟩, h4⟩ := h
  have hm : ∀ a, BvW a → ¬ TbW tXO a → ¬ SeA a → s'.mem a = s.mem a := fun a a1 a2 a3 => h1.mem a a1.nqu (fun x => x.elim a2 fun x => x.elim (fun x => x.nbv a1) a3) a1.g
  have nx : ∀ a, TbW tXO a → ¬ Arn a ∧ ¬ Pst a := fun a ha => by have := ownXO ha; unfold Arn Pst; omega
  let y : Kx V G g0 s' := ⟨g', _, _, Q', x.top, x.qp.seq hq, fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht'
      · exact ⟨f, h3⟩
      · refine (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) fun a ha => ?_
        have a1 := mOwn ht ha
        refine hm a (by unfold BvW; omega) (fun z => ?_) fun z => by unfold SeA at z; omega
        have := ownXO z
        have : (68719482496 ≤ a.toNat ∧ a.toNat < 68719482560) ∨ (68719482624 ≤ a.toNat ∧ a.toNat < 68719482688) ∨ (226561622016 ≤ a.toNat ∧ a.toNat < 227098492928) ∨ (227232710656 ≤ a.toNat ∧ a.toNat < 227769581568) := by
          unfold T64.Own at ha
          rcases List.mem_cons.1 ht' with rfl | ht'
          · have a1 : (68719482496 : W).toNat = 68719482496 := rfl
            have a2 : (226561622016 : W).toNat = 226561622016 := rfl
            dsimp only at ha; omega
          · obtain rfl := List.mem_singleton.1 ht'
            have a1 : (68719482624 : W).toNat = 68719482624 := rfl
            have a2 : (227232710656 : W).toNat = 227232710656 := rfl
            dsimp only at ha; omega
        omega, (hm _ (by unfold BvW; decide) (fun z => by have := ownXO z; revert this; decide) (by unfold SeA; decide)).trans x.topE, x.t8, x.tl, x.th, (q, T), h2.se⟩
  refine ⟨y, fun k => ⟨h1.mono fun a ha => ?_, fun _ p => p.1, Nat.le_refl _, fun a a1 _ => hm a (.arn a1) (fun z => (nx a z).1 a1) fun z => by unfold SeA at z; unfold Arn at a1; omega, fun a a1 _ => hm a a1.bk (fun z => (nx a z).2 a1) a1.nse, fun _ => hg.symm⟩, rfl, ⟨h2.tl, hp, h2.s0, h2.lp, hs, rfl⟩, h2.cx, h4⟩
  rcases ha with ha | ha | ha
  · exact .inl ((MemoT.of G (T := tXO) (.head _)).num a ha)
  · exact .inr (.inl (.inl ha))
  · exact .inl ha.bv

/-! ### The queries -/

theorem Kx.Add.cov {x : Kx V G g0 s} {cx : Nat → Option Expr} {d : Nat} (h : x.Add cx d fun _ => False) : ∀ i T, cx i = some T → CovX cx T := fun i T hT => by
  have hi : i < d := Nat.lt_of_not_le fun q => by rw [h.no i q] at hT; exact nomatch hT
  obtain ⟨w, -, -, h3⟩ := h.cell i hi
  exact (h3 T hT).2.resolve_right fun x => x

theorem Fd_q_ask (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [113, 95, 97, 115, 107]) [a, b, c, d] = Nm.l_q_ask C a b c d := by unfold Fd; rw [Nm.F_q_ask hctx]; rfl

theorem Fd_q_two (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [113, 95, 116, 119, 111]) [a, b, c] = Nm.l_q_two C a b c := by unfold Fd; rw [Nm.F_q_two hctx]; rfl

theorem Fd_q_type (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [113, 95, 116, 121, 112, 101]) [a] = Nm.l_q_type C a := by unfold Fd; rw [Nm.F_q_type hctx]; rfl

/-- The memo of terms is cleared; nothing else changes. -/
theorem Kx.clearF (x : Kx V G g0 s) : wp (Nm.l_tab_clear C 68719482176 8 4) (fun _ s2 => ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ T64.Map64 C s2.mem tXO.d tXO.p tXO.cap (fun _ => 0) ∧ s2.mem 68719478280 = s.mem 68719478280) X s := by
  obtain ⟨f, hf⟩ := x.tab _ (.head _)
  refine (T64.tab_clear_wp (layXO G.hA) hf x.Q.inv.drop).imp (fun _ s2 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ h => h
  obtain ⟨Q', q1, -, -⟩ := (MemoT.of G (T := tXO) (.head _)).stp x.Q e1 e3 ⟨_, e2⟩
  obtain ⟨y, h1, -, -, h4⟩ := x.back (Z := TbW tXO) (R := And2 NoR XoT) (P := fun _ => True) (L := []) ⟨x.g, [], Q', .nil fun _ => trivial, q1, ⟨trivial, _, e2⟩, fun _ h => nomatch h⟩ (fun _ => tXO_xa) fun _ _ _ h => h.2
  exact ⟨y, h1, h4, e2, e3 _ fun q => by have := ownXO q; revert this; decide⟩

/-- **`q_begin`**: the context is empty. -/
theorem Kx.qBegin (x : Kx V G g0 s) : wp (Nm.l_q_begin C) (fun _ s2 => ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ y.Add (fun _ => none) 0 fun _ => False) X s := by
  dsimp only [Nm.l_q_begin, Nm.s_q_begin]
  refine wp_upd (st64_dom (G.hA _ (by decide) (by decide) (by decide))) ?_
  obtain ⟨y, y1, yt⟩ := x.xcS (s' := ⟨upd1 s.mem 68719478280 0, s.clock, s.ffi⟩) (.refl _) (fun a ha => upd1_ne _ _ fun e => ha (.inl (by rw [e]; rfl))) (by show (upd1 _ _ _ _).toNat ≤ _; rw [upd1_self]; decide)
  refine wp_retS (wp_seqS (wp_call (y.dec.clearF.imp (fun _ s2 ⟨z, z1, z2, z3, z4⟩ => wp_pure (wp_pure ⟨z, fun k => ((y1 k).trans y.le_dec (Nat.le_refl _)).trans (z1 k) (Nat.le_refl _), z2.trans yt, ?_⟩)) fun _ _ _ q => wp_throw q)))
  refine ⟨z4.trans (upd1_self s.mem 68719478280 0), by decide, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i), _, z3, fun K hK => absurd rfl hK⟩

/-- **The sorts of the binders of the last question.** -/
def Kx.Ans (x : Kx V G g0 s) (us : List Level) : Prop := ∃ (out : W) (ws : List W), s.mem 292057776688 = out ∧ x.Ar out ws ∧ ws.length = us.length ∧ ∀ j (h : j < ws.length) (h' : j < us.length), x.Lv ws[j] us[j]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`q_ask`.** -/
theorem Kx.qAsk (x : Kx V G g0 s) (Y : Gy G) (h : QB x q T p lpp nlp Lp) {cx : Nat → Option Expr} {d : Nat} (hc : CxR cx d x.g s x.Q) {a b md ex : W} {A B : Expr} (ha : x.D a A) (hb : x.D b B) (h1 : TyC G.env A) (h2 : TyC G.env B) (he : ex.toNat ≤ 1) :
    wp (Fd C Nm.prog (nm [113, 95, 97, 115, 107]) [a, b, md, ex]) (fun r s' => ∃ (z : Kx V G g0 s') (us : List Level) (qq : Bool), x.Le x.top QsW z ∧ z.Ans us ∧ us.length = q.nq + d + ex.toNat ∧ r = bw qq ∧
      ∀ m, z.P m → x.P m ∧ ((qq = true ∨ md.toNat = 0) → NM.CtxRows m.M (q.nq + d + ex.toNat) A B md.toNat us)) X s := by
  rw [Fd_q_ask G.hctx]
  dsimp only [Nm.l_q_ask, Nm.s_q_ask]
  have pl := h.tl.pl
  have hdl := hc.dl
  have hx := x.th; have h8 := x.t8; have hlo := x.tl
  have l1 : ld64 C s.mem 292057776656 = some (nw q.nq) := by rw [← h.tl.nq]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  have l2 : ld64 C s.mem 68719478280 = some (nw d) := by rw [← hc.xd]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  have e1 : nw q.nq + nw d + ex = nw (q.nq + d + ex.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), nw_toNat (by omega)]; omega
  have e2 : ((nw q.nq + nw d + ex + 1) <<< (2 : Nat) : W) = nw (4 * (q.nq + d + ex.toNat + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have a1 : (nw q.nq + nw d + ex + 1 : W).toNat = q.nq + d + ex.toNat + 1 := by
      rw [e1, BitVec.toNat_add, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
    have a2 : (nw (4 * (q.nq + d + ex.toNat + 1))).toNat = 4 * (q.nq + d + ex.toNat + 1) := by unfold nw; rw [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_shiftLeft, a1, a2, Nat.shiftLeft_eq]; omega
  refine wp_ev l1 (wp_ev l2 (wp_retS ?_))
  rw [e2]
  refine wp_call ((xalloc_wp x.dec (n := 4 * (q.nq + d + ex.toNat + 1)) (by omega)).imp (fun out s2 ⟨y, y1, y2, y3, _⟩ => ?_) fun _ _ _ q => wp_throw q)
  have y2 : out.toNat = x.top := y2
  have y3 : x.top + 4 * (q.nq + d + ex.toNat + 1) ≤ y.top := y3
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  obtain ⟨o1, z, z1, z2, -⟩ := y.st64 (Z := QsW) (k := y.top) (a := 292057776688) (v := out) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => rfl
  refine wp_upd o1 (wp_popS ?_)
  unfold Fd
  rw [Nm.F_nm_ctx G.hctx, e1]
  have xz : x.Le x.top QsW z := xy.no.trans z1 xy.top
  have xz' : x.Le x.top QsW z.dec := xz.trans z.le_dec xz.top
  refine wp_call ((z.dec.ctx Y (md := md) (out := out) (k := x.top) (xz'.den ha) (xz'.den hb) h1 h2 (n := q.nq + d + ex.toNat) (by omega) (by omega) (by omega)
    (by show _ ≤ z.top; omega) (by omega)).imp (fun r s3 ⟨u, us, ws, qq, u1, u2, u3, u4, u5, u6, u7, u8⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  refine ⟨u, us, qq, xz'.trans u1.no (Nat.le_refl _), ⟨out, ws, ?_, u6, by rw [u5, u4], u7⟩, u4, u2, fun m hm => ⟨xz'.p m (u8 m hm).1, (u8 m hm).2⟩⟩
  exact (u1.ps _ (by unfold Pst; decide) fun x => x).trans (upd1_self s2.mem 292057776688 out)

/-- **What a query leaves**: the answer `r` to a question of `mode` on `A` and `B`. -/
def Kx.Qd (x : Kx V G g0 s) (q : QCtx) (T : Nat → Expr) (mode : Nat) (A B : Expr) (r : W) (s' : St σ) : Prop :=
  ∃ (z : Kx V G g0 s') (cx : Nat → Option Expr) (d : Nat) (us : List Level), x.Le x.top QsW z ∧ z.Ans us ∧ us.length = q.nq + d ∧ (r = 0 ∨ r = 1) ∧ ∀ m, z.P m → x.P m ∧ ((r ≠ 0 ∨ mode = 0) → Asked G.env m.M q T cx d mode us A B)

theorem bw01 (q : Bool) : (bw q = 0 ∨ bw q = 1) ∧ (bw q ≠ 0 → q = true) := by cases q <;> unfold bw <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`q_infer`.** -/
theorem Kx.qInfer (x : Kx V G g0 s) (Y : Gy G) (h : QB x q T p lpp nlp Lp) {e : W} {E : Expr} (hd : x.D e E) : wp (Nm.l_q_infer C e) (x.Qd q T 0 E E) X s := by
  dsimp only [Nm.l_q_infer, Nm.s_q_infer]
  refine wp_retS (wp_seqS (wp_call (x.dec.qBegin.imp (fun _ s1 ⟨y, y1, yt, y2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  nrm
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  refine wp_seqS (wp_call ((q_add_wp _ y.dec rfl ((xy 0).den hd) (y2.move y.dec (fun _ _ h => h) fun _ _ => rfl) fun _ q => q.elim).imp (fun _ s2 ⟨z, z1, cx, d, z2, z3, z4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q))
  show wp _ _ _ _
  nrm
  have yt : y.top = x.top := yt
  have xz : x.Le x.top NoW z := (xy _).trans (y.le_dec.trans z1 (Nat.le_refl _)) (Nat.le_of_eq yt.symm)
  have hz := (h.no xz (Nat.le_refl _)).no (z.le_dec (k := z.top)) (Nat.le_refl _)
  have az : z.dec.Add cx d fun _ => False := z4.move z.dec (fun _ _ h => h) fun _ _ => rfl
  refine wp_call ((q_close_wp az.cov (z.dec.toQ hz az (L := [(e, E)]) (one_mem (xz.den hd))) (.head _)).imp (fun a s3 ⟨rs, rt, c1, c2, c3, c4, ⟨c5, c7⟩, c6⟩ => ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨u, u1, ut, u2, u3, u4⟩ := z.dec.ofQ c6 hz.pt hz.st hz.se
  refine wp_popS ?_
  have xu : x.Le x.top NoW u.dec := (xz.trans (z.le_dec.trans (u1 _) (Nat.le_refl z.top)) xz.top).trans u.le_dec (Nat.le_refl _)
  have hu := u2.no (u.le_dec (k := u.top)) (Nat.le_refl _)
  refine wp_call ((u.dec.qAsk Y (md := 0) (ex := 0) hu (cx := cx) (d := d) (show CxR cx d u.dec.g _ u.dec.Q from ⟨u3.xd, u3.dl, u3.no, u3.cell⟩) (u4 _ (.head _)) (u4 _ (.head _)) c5 c5 (by decide)).imp (fun r s4 ⟨v, us, qq, v1, v2, v3, v4, v5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  refine ⟨v, cx, d, us, xu.no.trans v1 xu.top, v2, v3, by rw [v4]; exact (bw01 qq).1, fun m hm => ⟨xu.p m (v5 m hm).1, fun _ => ?_⟩⟩
  exact ⟨rs, rt, rt, c1, c2, c3, c3, c4, c4, z3, z3, c5.b, c5.b, (v5 m hm).2 (.inr rfl)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`q_type`.** -/
theorem Kx.qType (x : Kx V G g0 s) (Y : Gy G) (h : QB x q T p lpp nlp Lp) {e : W} {E : Expr} (hd : x.D e E) :
    wp (Nm.l_q_type C e) (fun _ s' => ∃ (z : Kx V G g0 s') (cx : Nat → Option Expr) (d : Nat) (us : List Level), x.Le x.top QsW z ∧ z.Ans us ∧ us.length = q.nq + d + 1 ∧ ScoQ G.env q T cx d (nms x.Q.fs.atoms Lp) E ∧ ∀ m, z.P m → x.P m ∧ TypedQ G.env m.M q T cx d us E) X s := by
  dsimp only [Nm.l_q_type, Nm.s_q_type]
  refine wp_retS (wp_seqS (wp_call (x.dec.qBegin.imp (fun _ s1 ⟨y, y1, yt, y2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  nrm
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  refine wp_seqS (wp_call ((q_add_wp _ y.dec rfl ((xy 0).den hd) (y2.move y.dec (fun _ _ h => h) fun _ _ => rfl) fun _ q => q.elim).imp (fun _ s2 ⟨z, z1, cx, d, z2, z3, z4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q))
  show wp _ _ _ _
  nrm
  have yt : y.top = x.top := yt
  have xz : x.Le x.top NoW z := (xy _).trans (y.le_dec.trans z1 (Nat.le_refl _)) (Nat.le_of_eq yt.symm)
  have hz := h.no xz (Nat.le_refl _)
  have l0 : ld64 C s2.mem 68719478616 = some (s2.mem 68719478616) := ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  have q1 := z.toQ hz z4 (L := [(s2.mem 68719478616, .sort .zero), (e, E)]) (two_mem hz.s0 (xz.den hd))
  refine wp_ev l0 ?_
  rw [Fd_ndmk G.hctx]
  refine wp_call ((q1.dec.lam (.tail _ (.head _)) (.head _)).imp (fun b s3 q2 => ?_) fun _ _ _ q => wp_throw q)
  refine wp_popS (wp_call ((q_close_wp z4.cov q2.dec (.head _)).imp (fun a s4 ⟨rs, rt, c1, c2, c3, c4, ⟨c5, c7⟩, c6⟩ => ?_) fun _ _ _ q => wp_throw q))
  obtain ⟨re, rfl, c3'⟩ := qAbs_lam0 c3
  obtain ⟨u, u1, ut, u2, u3, u4⟩ := z.ofQ c6 hz.pt hz.st hz.se
  refine wp_popS ?_
  have xu : x.Le x.top NoW u.dec := (xz.trans (u1 z.top) xz.top).trans u.le_dec (Nat.le_refl _)
  have hu := u2.no (u.le_dec (k := u.top)) (Nat.le_refl _)
  refine wp_call ((u.dec.qAsk Y (md := 0) (ex := 1) hu (cx := cx) (d := d) (show CxR cx d u.dec.g _ u.dec.Q from ⟨u3.xd, u3.dl, u3.no, u3.cell⟩) (u4 _ (.head _)) (u4 _ (.head _)) c5 c5 (by decide)).imp (fun r s5 ⟨v, us, qq, v1, v2, v3, v4, v5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  refine ⟨v, cx, d, us, xu.no.trans v1 xu.top, v2, v3, ⟨rs, _, .sort .zero, c1, c2, c3, fun l hl => ?_, ?_, c5.b⟩, fun m hm => ⟨xu.p m (v5 m hm).1, rs, re, c1, c2, c3', ?_, z3, z4.no, z4.cov, c5.b, (v5 m hm).2 (.inr rfl)⟩⟩
  · rw [Expr.fvarLeaves] at hl
    exact (List.mem_append.1 hl).elim (z3 l) (NM.Blk.cvSort (P := fun l => cx l.1 = some l.2) l)
  · rw [show nms x.Q.fs.atoms Lp = nms z.Q.fs.atoms Lp by unfold nms; rw [xz.q.name]]; exact c7
  · rw [Expr.looseBVarsBounded, Bool.and_eq_true] at c4
    exact c4.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`q_two`.** -/
theorem Kx.qTwo (x : Kx V G g0 s) (Y : Gy G) (h : QB x q T p lpp nlp Lp) {a b md : W} {A B : Expr} (ha : x.D a A) (hb : x.D b B) : wp (Fd C Nm.prog (nm [113, 95, 116, 119, 111]) [a, b, md]) (x.Qd q T md.toNat A B) X s := by
  rw [Fd_q_two G.hctx]
  dsimp only [Nm.l_q_two, Nm.s_q_two]
  refine wp_retS (wp_seqS (wp_call (x.dec.qBegin.imp (fun _ s1 ⟨y, y1, yt, y2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  nrm
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  refine wp_seqS (wp_call ((q_add_wp _ y.dec rfl ((xy 0).den ha) (y2.move y.dec (fun _ _ h => h) fun _ _ => rfl) fun _ q => q.elim).imp (fun _ s2 ⟨w, w1, cx', d', _, w3, w4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q))
  show wp _ _ _ _
  nrm
  have yt : y.top = x.top := yt
  have xw : x.Le x.top NoW w := (xy _).trans (y.le_dec.trans w1 (Nat.le_refl _)) (Nat.le_of_eq yt.symm)
  refine wp_seqS (wp_call ((q_add_wp _ w.dec rfl (xw.den hb) (w4.move w.dec (fun _ _ h => h) fun _ _ => rfl) fun _ q => q.elim).imp (fun _ s3 ⟨z, z1, cx, d, z2, z3, z4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q))
  show wp _ _ _ _
  nrm
  have xz : x.Le x.top NoW z := xw.trans (w.le_dec.trans z1 (Nat.le_refl _)) xw.top
  have hz := h.no xz (Nat.le_refl _)
  have q1 := z.toQ hz z4 (L := [(a, A), (b, B)]) (two_mem (xz.den ha) (xz.den hb))
  refine wp_call ((q_close_wp z4.cov q1.dec (.head _)).imp (fun a2 s4 ⟨rs, rt, c1, c2, c3, c4, ⟨c5, c7⟩, c6⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_popS (wp_call ((q_close_wp z4.cov c6.dec (.tail _ (.tail _ (.head _)))).imp (fun b2 s5 ⟨rs', rt', e1, e2, e3, e4, ⟨e5, _⟩, e6⟩ => ?_) fun _ _ _ q => wp_throw q))
  obtain rfl := c1.uniq e1 (c2.trans e2.symm)
  obtain ⟨u, u1, ut, u2, u3, u4⟩ := z.ofQ e6 hz.pt hz.st hz.se
  refine wp_popS ?_
  have xu : x.Le x.top NoW u.dec := (xz.trans (u1 z.top) xz.top).trans u.le_dec (Nat.le_refl _)
  have hu := u2.no (u.le_dec (k := u.top)) (Nat.le_refl _)
  refine wp_call ((u.dec.qAsk Y (md := md) (ex := 0) hu (cx := cx) (d := d) (show CxR cx d u.dec.g _ u.dec.Q from ⟨u3.xd, u3.dl, u3.no, u3.cell⟩) (u4 _ (.tail _ (.head _))) (u4 _ (.head _)) c5 e5 (by decide)).imp (fun r s6 ⟨v, us, qq, v1, v2, v3, v4, v5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  refine ⟨v, cx, d, us, xu.no.trans v1 xu.top, v2, v3, by rw [v4]; exact (bw01 qq).1, fun m hm => ⟨xu.p m (v5 m hm).1, fun hr => ?_⟩⟩
  exact ⟨rs, rt, rt', c1, c2, c3, e3, c4, e4, Cov.mono z2 w3, z3, c5.b, e5.b, (v5 m hm).2 (hr.imp_left fun r0 => (bw01 qq).2 (v4 ▸ r0))⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.qInfer
#print axioms ConPanqueque.Lift.Front.Kx.qType
#print axioms ConPanqueque.Lift.Front.Kx.qTwo
