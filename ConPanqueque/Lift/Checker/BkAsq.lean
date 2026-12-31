import ConPanqueque.Lift.Checker.BkAsk

/-!
# the questions of the block checker

**`Kx.qEq`**, **`Kx.qHas`**: `q_eq` (equal, or definitionally equal and both typed), `q_has`.
**`Kx.qSorts`**: `q_sorts`: the sorts of the types of an array of free variables.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)
open NM.Blk (QCtx qAbs Closes CovX Asked)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W}

theorem QsW.nqb {a : W} (h : QsW a) : ¬ QbW a := by
  unfold QsW at h; subst h
  unfold QbW
  rintro (h | h | h | h | h | h | h)
  iterate 5 exact absurd h (by decide)
  · have := ownIm h; revert this; decide
  · revert h; unfold PoW; decide

/-- The telescope after a question. -/
theorem QB.qs {x : Kx V G g0 s} (h : QB x q T p lpp nlp Lp) {y : Kx V G g0 s'} (hl : x.Le x.top QsW y) : QB y q T p lpp nlp Lp := h.move hl (Nat.le_refl _) fun _ z => z.nqb

set_option maxRecDepth 20000 in
/-- **`q_eq`.** -/
theorem Kx.qEq (x : Kx V G g0 s) (Y : Gy G) (h : QB x q T p lpp nlp Lp) {a b : W} {A B : Expr} (ha : x.D a A) (hb : x.D b B) :
    wp (Nm.l_q_eq C a b) (fun r s' => ∃ z : Kx V G g0 s', x.Le x.top QsW z ∧ (r = 0 ∨ r = 1) ∧ ∀ m, z.P m → x.P m ∧ (r ≠ 0 → A = B ∨ ∃ cx d us, Asked G.env m.M q T cx d 1 us A B)) X s := by
  dsimp only [Nm.l_q_eq, Nm.s_q_eq]
  refine wp_ite (fun e => wp_pure ⟨x, .refl _, .inr rfl, fun m hm => ⟨hm, fun _ => .inl ?_⟩⟩) fun _ => wp_retS (wp_call ?_)
  · subst e; exact Den.uniq ha hb
  · refine (x.dec.qTwo Y (md := 1) (h.no (x.le_dec (k := x.top)) (Nat.le_refl _)) ha hb).imp (fun r s2 ⟨z, cx, d, us, z1, z2, z3, z4, z5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q
    exact ⟨z, (x.le_dec (Z := QsW)).trans z1 (Nat.le_refl _), z4, fun m hm => ⟨(z5 m hm).1, fun r0 => .inr ⟨cx, d, us, (z5 m hm).2 (.inl r0)⟩⟩⟩

set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
/-- **`q_has`.** -/
theorem Kx.qHas (x : Kx V G g0 s) (Y : Gy G) (h : QB x q T p lpp nlp Lp) {a b : W} {A B : Expr} (ha : x.D a A) (hb : x.D b B) :
    wp (Nm.l_q_has C a b) (fun r s' => ∃ z : Kx V G g0 s', x.Le x.top QsW z ∧ (r = 0 ∨ r = 1) ∧ ∀ m, z.P m → x.P m ∧ (r ≠ 0 → ∃ cx d us, Asked G.env m.M q T cx d 2 us A B)) X s := by
  dsimp only [Nm.l_q_has, Nm.s_q_has]
  refine wp_retS (wp_call ?_)
  refine (x.dec.qTwo Y (md := 2) (h.no (x.le_dec (k := x.top)) (Nat.le_refl _)) ha hb).imp (fun r s2 ⟨z, cx, d, us, z1, z2, z3, z4, z5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q
  exact ⟨z, (x.le_dec (Z := QsW)).trans z1 (Nat.le_refl _), z4, fun m hm => ⟨(z5 m hm).1, fun r0 => ⟨cx, d, us, (z5 m hm).2 (.inl r0)⟩⟩⟩

/-- **The array of the sorts of the variables**, behind those of the `nq` constants. -/
def Kx.SoA (x : Kx V G g0 s) (r : W) (nq : Nat) (us : List Level) : Prop := ∃ (out : W) (ws : List W), r = out + nw nq <<< (2 : Nat) ∧ x.Ar out ws ∧ ws.length = us.length ∧ us.length < 2 ^ 32 ∧ ∀ j (h : j < ws.length) (h' : j < us.length), x.Lv ws[j] us[j]

theorem Kx.SoA.mv {x : Kx V G g0 s} {y : Kx V G g0 s'} {r : W} {nq : Nat} {us : List Level} (h : x.SoA r nq us) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) : y.SoA r nq us := by
  obtain ⟨out, ws, h1, h2, h3, h4, h5⟩ := h
  exact ⟨out, ws, h1, hl.arr h2 hk, h3, h4, fun j a b => hl.lv (h5 j a b)⟩

theorem Kx.SoA.at {x : Kx V G g0 s} {r : W} {nq : Nat} {us : List Level} (h : x.SoA r nq us) {j : Nat} (hj : nq + j < us.length) : ∃ w, ld32 C s.mem (r + nw j <<< (2 : Nat)) = some w ∧ x.Lv w (us.getD (nq + j) .zero) := by
  obtain ⟨out, ws, rfl, h2, h3, h4, h5⟩ := h
  have hj1 : nq + j < ws.length := by omega
  have e2 : out + nw nq <<< (2 : Nat) + nw j <<< (2 : Nat) = out + nw (nq + j) <<< (2 : Nat) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, nw_toNat (by omega), nw_toNat (by omega), nw_toNat (by omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  refine ⟨ws[nq + j], by rw [e2]; exact h2.ld hj1, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact h5 _ hj1 hj

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`q_sorts`.** -/
theorem Kx.qSorts (x : Kx V G g0 s) (Y : Gy G) (h : QB x q T p lpp nlp Lp) {a : W} {ts : List Expr} (ha : x.Ts a ts) (hn : ts.length < 2 ^ 32) :
    wp (Nm.l_q_sorts C a (nw ts.length)) (fun r s' => ∃ (z : Kx V G g0 s') (cx : Nat → Option Expr) (d : Nat) (us : List Level), x.Le x.top QsW z ∧ us.length = q.nq + d ∧ (∀ i, d ≤ i → cx i = none) ∧
      z.SoA r q.nq us ∧ (∀ t ∈ ts, CovX cx t) ∧
      ∀ m, z.P m → x.P m ∧ Asked G.env m.M q T cx d 0 us (.sort .zero) (.sort .zero)) X s := by
  dsimp only [Nm.l_q_sorts, Nm.s_q_sorts]
  refine wp_retS (wp_seqS (wp_call (x.dec.qBegin.imp (fun _ s1 ⟨y, y1, yt, y2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  show wp _ _ _ _
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  refine wp_popS (wp_seqS ?_)
  refine wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (i : Nat) (cx : Nat → Option Expr) (d : Nat), i ≤ ts.length ∧ vs = [nw i, a, nw ts.length] ∧ x.Le x.top NoW z ∧ z.Add cx d (fun _ => False) ∧ ∀ j (hj : j < ts.length), j < i → Cov cx ts[j]) ?_
    ⟨y, 0, _, 0, Nat.zero_le _, rfl, xy _, y2, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
  rintro vs s2 ⟨z, i, cx, d, hi, rfl, xz, z4, z3⟩
  refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
  · nrm at e
    have hge : ¬ i < ts.length := fun h => by
      rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 h)] at e; exact absurd e (by decide)
    show wp _ _ _ _
    have hz := h.no xz (Nat.le_refl _)
    have l0 : ld64 C s2.mem 68719478616 = some (s2.mem 68719478616) := ld64_dom (G.hA _ (by decide) (by decide) (by decide))
    have q1 := z.toQ hz z4 (L := [(s2.mem 68719478616, .sort .zero)]) (one_mem hz.s0)
    refine wp_ev l0 (wp_call ((q_close_wp z4.cov q1.dec (.head _)).imp (fun b s4 ⟨rs, rt, c1, c2, c3, c4, ⟨c5, _⟩, c6⟩ => ?_) fun _ _ _ q => wp_throw q))
    obtain ⟨u, u1, ut, u2, u3, u4⟩ := z.ofQ c6 hz.pt hz.st hz.se
    have xu : x.Le x.top NoW u.dec := (xz.trans (u1 z.top) xz.top).trans u.le_dec (Nat.le_refl _)
    have hu := u2.no (u.le_dec (k := u.top)) (Nat.le_refl _)
    refine wp_popS (wp_seqS (wp_call ((u.dec.qAsk Y (md := 0) (ex := 0) hu (cx := cx) (d := d) (show CxR cx d u.dec.g _ u.dec.Q from ⟨u3.xd, u3.dl, u3.no, u3.cell⟩) (u4 _ (.head _)) (u4 _ (.head _)) c5 c5 (by decide)).imp (fun r s5 ⟨v, us, qq, v1, ⟨out, ws, w1, w2, w3, w4⟩, v3, v4, v5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
    show wp _ _ _ _
    have xv : x.Le x.top QsW v := xu.no.trans v1 xu.top
    have hv := h.qs xv
    have l5 : ld64 C s5.mem 292057776688 = some out := by rw [← w1]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
    have l6 : ld64 C s5.mem 292057776656 = some (nw q.nq) := by rw [← hv.tl.nq]; exact ld64_dom (G.hA _ (by decide) (by decide) (by decide))
    have nq31 : q.nq < 2 ^ 31 := by have := hv.tl.pl; omega
    have v3 : us.length = q.nq + d := v3
    have hdl := u3.dl
    refine wp_ev l5 (wp_ev l6 (wp_pure ⟨v, cx, d, us, xv, v3, z4.no, ⟨out, ws, rfl, w2, w3, by rw [v3]; have := hv.tl.pl; omega, w4⟩, fun t ht => ?_, fun m hm => ⟨xu.p m (v5 m hm).1, ?_⟩⟩))
    · obtain ⟨j, j1, rfl⟩ := List.getElem_of_mem ht
      exact z3 j j1 (by omega)
    · exact ⟨rs, rt, rt, c1, c2, c3, c3, c4, c4, NM.Blk.cvSort, NM.Blk.cvSort, c5.b, c5.b, (v5 m hm).2 (.inr rfl)⟩
  · nrm at e
    have hlt : i < ts.length := Classical.byContradiction fun h => e (ite_eq_right fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    nrm
    obtain ⟨w, w1, w2⟩ := (xz.ts ha (Nat.le_refl _)).ld hlt
    refine wp_ev (by exact w1) (wp_seqS (wp_call ((q_add_wp _ z.dec.dec rfl w2 (z4.move z.dec.dec (fun _ _ h => h) fun _ _ => rfl) fun _ q => q.elim).imp (fun _ s3 ⟨u, u1, cx', d', u2, u3, u4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
    show wp _ _ _ _
    nrm
    refine wp_pure ⟨u, i + 1, cx', d', by omega, by rw [show nw i + 1 = nw (i + 1) from (BitVec.ofNat_add ..).symm], xz.trans ((z.le_dec.trans z.dec.le_dec (Nat.le_refl _)).trans u1 (Nat.le_refl z.top)) xz.top, u4, fun j hj hji => ?_⟩
    by_cases q : j = i
    · subst q; exact u3
    · exact (z3 j hj (by omega)).mono u2
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.qEq
#print axioms ConPanqueque.Lift.Front.Kx.qSorts
