import ConPanqueque.Lift.Checker.BkNr
import ConPanqueque.Lift.Checker.BkIm
import ConPanqueque.Lift.Checker.BkTl

/-!
# the telescope of the block's constants

**`Kx.Tl p cap es`**: the array of the block's constants that are variables of the queries, `es`, at `p` with room for
`cap`.  **`Kx.qInit`** makes it empty, **`Kx.qPush`** adds one.  **`Kx.Tl.toQB`**: with the small map, the node `Sort 0`
and the level parameters it is what the queries need (`QB`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- A constant of the block: its name, its type, its levels. -/
structure QE where
  nm : Name
  ty : Expr
  ls : List Level

/-- **The context of the queries with the constants `es`.** -/
def qC (es : List QE) : QCtx := ⟨es.length, fun c => es.findIdx? fun e => decide (e.nm = c), fun j => (es.map (·.ls)).getD j []⟩

/-- Their types. -/
def qT (es : List QE) (j : Nat) : Expr := (es.map (·.ty)).getD j (.sort .zero)

theorem qC_push {es : List QE} {e : QE} (h : ∀ e' ∈ es, e'.nm ≠ e.nm) (n : Name) : (qC (es ++ [e])).pos n = if n = e.nm then some es.length else (qC es).pos n := by
  unfold qC
  dsimp only
  rw [List.findIdx?_append]
  by_cases c : n = e.nm
  · subst c
    rw [ite_eq_left rfl, List.findIdx?_eq_none_iff.2 fun e' he => decide_eq_false (h e' he)]
    simp
  · rw [ite_eq_right c]
    have : List.findIdx? (fun e => decide (e.nm = n)) [e] = none := by simp [Ne.symm c]
    rw [this]; simp

theorem qC_pos {es : List QE} {n : Name} {j : Nat} (h : (qC es).pos n = some j) : ∃ hj : j < es.length, es[j].nm = n := by
  obtain ⟨hj, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨hj, of_decide_eq_true h1⟩

/-- No entry of that name. -/
theorem qC_new {es : List QE} {n : Name} (hl : es.length < 2 ^ 32) (h : posW ((qC es).pos n) = 0) : ∀ e ∈ es, e.nm ≠ n := by
  have h' : posW (es.findIdx? fun e => decide (e.nm = n)) = 0 := h
  cases c : es.findIdx? fun e => decide (e.nm = n) with
  | none => exact fun e he => of_decide_eq_false (List.findIdx?_eq_none_iff.1 c e he)
  | some j =>
    have hj := (List.findIdx?_eq_some_iff_getElem.1 c).1
    rw [c] at h'
    have := congrArg BitVec.toNat (show nw (j + 1) = 0 from h')
    rw [nw_toNat (by omega)] at this
    exact absurd this (Nat.succ_ne_zero j)

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The array of the constants.** -/
structure Kx.Tl (x : Kx V G g0 s) (p : W) (cap : Nat) (es : List QE) : Prop where
  nq : s.mem 292057776656 = nw es.length
  qb : s.mem 292057776664 = p
  pl : p.toNat % 8 = 0 ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 8 * (cap + 1) ≤ x.top
  le : es.length ≤ cap
  ent : ∀ j (hj : j < es.length), ∃ w l, ld32 C s.mem (pr8 p j) = some w ∧ ld32 C s.mem (pr8 p j + 4) = some l ∧ x.D w es[j].ty ∧ x.Ls l es[j].ls
  se : x.gh = (qC es, qT es)

/-- The words of the array's cells. -/
def TlC (q : W) : Prop := q = 292057776656 ∨ q = 292057776664

theorem Kx.Tl.moveA {x : Kx V G g0 s} {p : W} {cap : Nat} {es : List QE} (h : x.Tl p cap es) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (har : ∀ q, Arn q → p.toNat ≤ q.toNat → q.toNat < p.toNat + 8 * (cap + 1) → s'.mem q = s.mem q) (hZ : ∀ a, Z a → ¬ TlC a) : y.Tl p cap es := by
  obtain ⟨p1, p2, p3⟩ := h.pl
  have hx := x.th
  have hle := h.le
  refine ⟨(hl.ps _ (by unfold Pst; decide) fun z => hZ _ z (.inl rfl)).trans h.nq, (hl.ps _ (by unfold Pst; decide) fun z => hZ _ z (.inr rfl)).trans h.qb, ⟨p1, p2, Nat.le_trans p3 hl.top⟩, hle, fun j hj => ?_, (hl.se fun z => hZ _ z (.inl rfl)).trans h.se⟩
  obtain ⟨w, l, h1, h2, h3, h4⟩ := h.ent j hj
  obtain ⟨a1, a2⟩ := pr8_nat (p := p) (j := j) (by omega) (by omega)
  have st : ∀ a : W, a.toNat % 4 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 8 * (cap + 1) → ld32 C s'.mem a = ld32 C s.mem a := fun a b1 b2 b3 => by
    have := align8_toNat a
    exact ld32_congr b1 (har _ (by unfold Arn; omega) (by omega) (by omega))
  exact ⟨w, l, (st _ (by omega) (by omega) (by omega)).trans h1, (st _ (by omega) (by omega) (by omega)).trans h2, hl.den h3, hl.lvs h4⟩

theorem Kx.Tl.move {x : Kx V G g0 s} {p : W} {cap : Nat} {es : List QE} (h : x.Tl p cap es) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hk : p.toNat + 8 * (cap + 1) ≤ k) (hZ : ∀ a, Z a → ¬ TlC a) : y.Tl p cap es :=
  h.moveA hl (fun q q1 _ q3 => hl.ar q q1 (Nat.lt_of_lt_of_le q3 hk)) hZ

/-- What a store of a half word leaves. -/
theorem st32_off {m m' : W → W} {a v : W} (h4 : a.toNat % 4 = 0) (hd : C.dom (align8 a) = true) (e : ConPanqueque.Lift.st32 C m a v = some m') : ∀ q, q ≠ align8 a → m' q = m q := by
  obtain ⟨m1, e1, -, -, e4⟩ := st32_frame (C := C) (m := m) (a := a) v h4 hd
  obtain rfl : m1 = m' := Option.some.inj (e1.symm.trans e)
  exact e4

/-- **What the queries need.** -/
theorem Kx.Tl.toQB {x : Kx V G g0 s} {p : W} {cap : Nat} {es : List QE} (h : x.Tl p cap es) {F : Name → Nat → W} (hi : x.Im F) (hF : ∀ n, F n 8 = posW ((qC es).pos n)) (hs : x.S0) {lpp nlp : W} {Lp : List W} (hl : LpR lpp nlp Lp x.g s x.Q)
    (hy : ∀ i, i < Lp.length → x.Sty (align8 (ad4 lpp i))) : QB x (qC es) (qT es) p lpp nlp Lp := by
  obtain ⟨p1, p2, p3⟩ := h.pl
  have hx := x.th
  have hle := h.le
  refine ⟨⟨h.nq, h.qb, ⟨p1, p2, by show _ + 8 * es.length ≤ _; omega⟩, fun j hj => ?_, ?_, fun q => (qC_pos q).1⟩, by show _ + 8 * es.length ≤ _; omega, hs, hl, hy, h.se⟩
  · have hj : j < es.length := hj
    obtain ⟨w, l, h1, h2, h3, i, rfl, h4, h5, -⟩ := h.ent j hj
    have := nls_lt x.Q
    refine ⟨w, i, h1, h2, ?_, h4, by omega, h5.trans ?_⟩
    · show x.D w (qT es j); unfold qT; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; exact h3
    · show _ = (es.map (·.ls)).getD j []; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  · obtain ⟨f, f1, f2⟩ := hi
    exact ⟨f, f1, fun k hk => (f2 k 8 hk (by decide)).trans (hF _)⟩

set_option maxRecDepth 20000 in
/-- **`q_init`.** -/
theorem Kx.qInit (x : Kx V G g0 s) {cap : Nat} (hc : cap < 2 ^ 30) : wp (Nm.l_q_init C (nw cap)) (fun _ s' => ∃ (y : Kx V G g0 s') (p : W), x.Le x.top TlC y ∧ y.Tl p cap [] ∧ p.toNat = x.top) X s := by
  dsimp only [Nm.l_q_init, Nm.s_q_init]
  have e : ((nw cap + 1) <<< (3 : Nat) : W) = nw (8 * (cap + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (nw (8 * (cap + 1))).toNat = 8 * (cap + 1) by unfold nw; rw [BitVec.toNat_ofNat]; omega, BitVec.toNat_shiftLeft, show nw cap + 1 = nw (cap + 1) by rw [← nwA]; rfl, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [e]
  refine wp_retS (wp_call ((xalloc_wp x.dec (n := 8 * (cap + 1)) (by omega)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ?_) fun _ _ _ q => wp_throw q))
  have y2 : p.toNat = x.top := y2
  have y3 : x.top + 8 * (cap + 1) ≤ y.top := y3
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  obtain ⟨o1, z, z1, z2, -⟩ := y.st64 (Z := TlC) (k := y.top) (a := 292057776664) (v := p) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => .inr rfl
  refine wp_upd o1 ?_
  obtain ⟨o2, u, u1, u2, -⟩ := z.st64 (Z := TlC) (k := z.top) (a := 292057776656) (v := 0) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => .inl rfl
  refine wp_upd o2 ?_
  obtain ⟨o3, v, v1, v2, v3⟩ := u.seal0 (qC []) (qT [])
  refine wp_upd o3 (wp_pure ⟨v, p, ((xy.no.trans z1 xy.top).trans u1 (Nat.le_trans xy.top z1.top)).trans ((v1 x.top).mono (Nat.le_refl _) fun _ => .inl) (Nat.le_refl _), ⟨?_, ?_, ?_, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), v3⟩, y2⟩)
  · exact (upd1_ne (a := 292057776696) (upd1 (upd1 s2.mem 292057776664 p) 292057776656 0) 0 (show (292057776656 : W) ≠ 292057776696 by decide)).trans (upd1_self (upd1 s2.mem 292057776664 p) 292057776656 0)
  · refine (upd1_ne (a := 292057776696) (upd1 (upd1 s2.mem 292057776664 p) 292057776656 0) 0 (show (292057776664 : W) ≠ 292057776696 by decide)).trans ?_
    exact (upd1_ne (a := 292057776656) (upd1 s2.mem 292057776664 p) 0 (show (292057776664 : W) ≠ 292057776656 by decide)).trans (upd1_self s2.mem 292057776664 p)
  · have := x.t8; have := x.tl
    exact ⟨by omega, by omega, by rw [v2, u2, z2]; omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`q_push`**: the constant is new. -/
theorem Kx.qPush {r0 : St σ} (x0 : Kx V G g0 r0) {p : W} {cap : Nat} {es : List QE} (h : x0.Tl p cap es) (hc : es.length < cap) {F : Name → Nat → W} (hi : x0.Im F) {c ty l : W} {e : QE} (h1 : x0.Nm c e.nm) (h2 : x0.D ty e.ty) (h3 : x0.Ls l e.ls) :
    wp (Nm.l_q_push C c ty l) (fun _ s' => ∃ y : Kx V G g0 s', x0.Le p.toNat (fun q => TlC q ∨ ImW q) y ∧ y.top = x0.top ∧ y.Tl p cap (es ++ [e]) ∧ y.Im (imSet F e.nm 8 (nw (es.length + 1))) ∧ (∀ q, Arn q → p.toNat + 8 * (cap + 1) ≤ q.toNat → s'.mem q = r0.mem q) ∧ F e.nm 8 = 0) X r0 := by
  have hty := h2.lt.2
  have hll : l.toNat < 2 ^ 32 := by
    obtain ⟨j, rfl, j1, -⟩ := h3
    have := nls_lt x0.Q; rw [nw_toNat (by omega)]; omega
  dsimp only [Nm.l_q_push, Nm.s_q_push]
  refine wp_retS (x0.callR (x0.dec.tget (t := 8) ((x0.le_dec (k := 0) (Z := NoW)).im hi noImW) ((x0.le_dec (k := 0) (Z := NoW)).nm h1) (by decide) (by decide)) fun o s x xl xt xm ho => ?_)
  refine wp_ite (fun q0 => ?_) fun _ => wp_throw (G.hE _ _)
  have hz0 : F e.nm 8 = 0 := by rw [← ho]; exact q0
  refine wp.imp (Q := retQ fun _ s' => ∃ y : Kx V G g0 s', x.Le p.toNat (fun q => TlC q ∨ ImW q) y ∧ y.top = x.top ∧ y.Tl p cap (es ++ [e]) ∧ y.Im (imSet F e.nm 8 (nw (es.length + 1))) ∧ ∀ q, Arn q → p.toNat + 8 * (cap + 1) ≤ q.toNat → s'.mem q = s.mem q) ?_
    (fun r s' h => by
      cases r with
      | retv w => obtain ⟨y, y1, y2, y3, y4, y5⟩ := h; exact ⟨y, (xl _ _).trans y1 (Nat.le_refl _), y2.trans xt, y3, y4, fun q q1 q2 => (y5 q q1 q2).trans (congrFun xm q), hz0⟩
      | _ => exact h.elim) fun _ _ _ q => q
  replace h := h.move (xl x0.top NoW) h.pl.2.2 fun _ q => q.elim
  replace hi := (xl 0 NoW).im hi noImW
  replace h1 := (xl 0 NoW).nm h1
  replace h2 := (xl 0 NoW).den h2
  replace h3 := (xl 0 NoW).lvs h3
  obtain ⟨p1, p2, p3⟩ := h.pl
  have hx := x.th
  have hle := h.le
  have l1 : ld64 C s.mem 292057776656 = some (nw es.length) := by rw [← h.nq]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  have l2 : ld64 C s.mem 292057776664 = some p := by rw [← h.qb]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
  refine wp_ev l1 (wp_ev l2 ?_)
  show wp (PM.upd (fun x => ConPanqueque.Lift.st32 C x (pr8 p es.length) ty) (PM.upd (fun x => ConPanqueque.Lift.st32 C x (pr8 p es.length + 4) l) _)) _ _ _
  obtain ⟨a1, a2⟩ := pr8_nat (p := p) (j := es.length) (by omega) (by omega)
  obtain ⟨m1, e1, e2, e3, y, y1, y2, -⟩ := x.st32 (Z := NoW) (k := p.toNat + 8 * es.length) (a := pr8 p es.length) ty (by omega) (by omega) (by omega) (by omega)
  refine wp_upd e1 ?_
  obtain ⟨m2, f1, f2, f3, z, z1, z2, -⟩ := y.st32 (Z := NoW) (k := p.toNat + 8 * es.length) (a := pr8 p es.length + 4) l (by omega) (by omega) (by omega) (by omega)
  refine wp_upd f1 (wp_popS (wp_seqS ?_))
  have xz : x.Le (p.toNat + 8 * es.length) NoW z := y1.trans z1 (Nat.le_refl _)
  have hz := z.le_dec (k := p.toNat + 8 * (cap + 1)) (Z := NoW)
  have hzi : z.dec.Im F := hz.im (xz.im hi noImW) noImW
  have es1 : nw es.length + 1 = nw (es.length + 1) := by rw [← nwA]; rfl
  rw [es1]
  refine wp_call ((z.dec.tput hzi (hz.nm (xz.nm h1)) (t := 8) (by decide) (by decide) (v := nw (es.length + 1)) (by rw [nw_toNat (by omega)]; omega)).imp (fun _ s3 ⟨u, u1, u2, u3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  show wp (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776656 (nw es.length + 1)) _) _ _ _
  rw [es1]
  obtain ⟨o1, v0, v10, v20, -⟩ := u.st64 (Z := TlC) (k := p.toNat + 8 * (cap + 1)) (a := 292057776656) (v := nw (es.length + 1)) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => .inl rfl
  refine wp_upd o1 (wp_pure ?_)
  have zu : z.Le (p.toNat + 8 * (cap + 1)) ImW u := (z.le_dec (Z := ImW)).trans (u1 _) (Nat.le_refl _)
  have im1 : ∀ q, ImW q → ¬ TlC q := fun q hq ht => by
    have := ownIm hq
    rcases ht with rfl | rfl <;> revert this <;> decide
  have ugh : u.gh = (qC es, qT es) := (zu.se fun q => im1 _ q (.inl rfl)).trans ((xz.se id).trans h.se)
  obtain ⟨v, v1, v2, v3⟩ : ∃ v : Kx V G g0 (⟨upd1 s3.mem 292057776656 (nw (es.length + 1)), s3.clock, s3.ffi⟩ : St σ), u.Le (p.toNat + 8 * (cap + 1)) TlC v ∧ v.top = u.top ∧ v.gh = (qC (es ++ [e]), qT (es ++ [e])) := by
    have a1 : Sea (qC es) (qT es) u.g s3 u.Q := by have := u.sea; rw [ugh] at this; exact this
    have a2 : Sea (qC (es ++ [e])) (qT (es ++ [e])) v0.g _ v0.Q := (a1.push (by show (es ++ [e]).length = _; rw [List.length_append]; rfl)).move v10.q.den fun a ha => upd1_ne _ _ fun c => by subst c; revert ha; unfold SeA; decide
    exact ⟨v0.wg a2, v10.trans (v0.le_wg a2 (.inl rfl)) (Nat.le_refl _), v20, rfl⟩
  have xv : x.Le (p.toNat + 8 * es.length) (fun q => TlC q ∨ ImW q) v := (xz.no.trans (zu.mono (by omega) fun _ => .inr) (Nat.le_refl _)).trans (v1.mono (by omega) fun _ => .inl) (Nat.le_refl _)
  have tl8 : ∀ a : W, TlC a → ¬ Arn a := fun a h => by rcases h with rfl | rfl <;> (unfold Arn; decide)
  have rd : ∀ a : W, a.toNat % 4 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 8 * (cap + 1) → ld32 C (upd1 s3.mem 292057776656 (nw (es.length + 1))) a = ld32 C m2 a := fun a b1 b2 b3 => by
    have := align8_toNat a
    exact (ld32_congr b1 (v1.ar _ (by unfold Arn; omega) (by omega))).trans (ld32_congr b1 (zu.ar _ (by unfold Arn; omega) (by omega)))
  have ne : ∀ {j : Nat}, j < es.length → pr8 p j ≠ pr8 p es.length ∧ pr8 p j ≠ pr8 p es.length + 4 ∧ pr8 p j + 4 ≠ pr8 p es.length ∧ pr8 p j + 4 ≠ pr8 p es.length + 4 := fun {j} hj => by
    obtain ⟨b1, b2⟩ := pr8_nat (p := p) (j := j) (by omega) (by omega)
    refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩ <;> (have := congrArg BitVec.toNat q; omega)
  refine ⟨v, xv.mono (by omega) (fun _ h => h), by rw [v2, u2]; exact z2.trans y2, ⟨?_, ?_, ⟨p1, p2, ?_⟩, by rw [List.length_append]; exact hc, fun j hj => ?_, v3⟩, v1.im u3 fun q hq h => im1 q h hq, fun q q1 q2 => ?_⟩
  rotate_right
  · have g1 := align8_toNat (pr8 p es.length)
    have g2 := align8_toNat (pr8 p es.length + 4)
    refine (upd1_ne (a := 292057776656) s3.mem (nw (es.length + 1)) fun e => by subst e; revert q1; unfold Arn; decide).trans (((u1 (q.toNat + 1)).ar q q1 (Nat.lt_succ_self _)).trans ?_)
    exact (st32_off (by omega) (G.hA _ (by omega) (by omega) (by omega)) f1 q fun e => by subst e; omega).trans (st32_off (by omega) (G.hA _ (by omega) (by omega) (by omega)) e1 q fun e => by subst e; omega)
  · rw [List.length_append]; exact upd1_self s3.mem 292057776656 (nw (es.length + 1))
  · refine (upd1_ne (a := 292057776656) s3.mem (nw (es.length + 1)) (show (292057776664 : W) ≠ 292057776656 by decide)).trans ((zu.ps _ (by unfold Pst; decide) fun q => im1 _ q (.inr rfl)).trans ((xz.ps _ (by unfold Pst; decide) id).trans h.qb))
  · rw [v2, u2]; exact Nat.le_trans p3 xz.top
  · rw [List.length_append] at hj
    have hj : j < es.length + 1 := hj
    by_cases q : j = es.length
    · subst q
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      refine ⟨ty, l, (rd _ (by omega) (by omega) (by omega)).trans ((f3 _ (by omega) fun q => ?_).trans (e2.trans (congrArg some (lo32_of hty)))), (rd _ (by omega) (by omega) (by omega)).trans (f2.trans (congrArg some (lo32_of hll))), xv.den h2, xv.lvs h3⟩
      have := congrArg BitVec.toNat q; omega
    · have hj : j < es.length := by omega
      rw [List.getElem_append_left hj]
      obtain ⟨w, l', b1, b2, b3, b4⟩ := h.ent j hj
      obtain ⟨c1, c2⟩ := pr8_nat (p := p) (j := j) (by omega) (by omega)
      obtain ⟨n1, n2, n3, n4⟩ := ne hj
      exact ⟨w, l', (rd _ (by omega) (by omega) (by omega)).trans ((f3 _ (by omega) n2).trans ((e3 _ (by omega) n1).trans b1)), (rd _ (by omega) (by omega) (by omega)).trans ((f3 _ (by omega) n4).trans ((e3 _ (by omega) n3).trans b2)), xv.den b3, xv.lvs b4⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.qInit
#print axioms ConPanqueque.Lift.Front.Kx.qPush
#print axioms ConPanqueque.Lift.Front.Kx.Tl.toQB
