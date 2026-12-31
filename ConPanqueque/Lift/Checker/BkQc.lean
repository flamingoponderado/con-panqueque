import ConPanqueque.Lift.Checker.BkQp
import ConPanqueque.Lift.Checker.BkR4
import ConPanqueque.NM.Blk.ConstQ

/-!
# a constant of the block is checked

**`Kx.qConst`**: `q_const` establishes the tests of `checkConstantVal` on a constant of the block, `CvS`, and asks for the
sort of its type, `CvQ`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx CvS CvQ)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Fd_nmrules (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [114, 107, 95, 110, 97, 109, 101, 95, 114, 117, 108, 101, 115]) [a, b, c, d, e] = Nm.l_rk_name_rules C a b c d e := by unfold Fd; rw [Nm.F_rk_name_rules hctx]; rfl

/-- **After a test of a term.** -/
theorem Kx.ofChk (x : Kx V G g0 s) (hφ : SameF s.ffi s'.ffi) (hs : ChkStep s.mem s'.mem) (hF : FrS C s'.mem x.Q.fs.atoms x.Q.B G.env) : ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top := by
  obtain ⟨Q', q1, -⟩ := x.Q.chk hφ hs hF
  have hm : ∀ q, BvW q → s'.mem q = s.mem q := fun q q1' => q1.mem q q1'.nqu (fun x => x.nbv q1') q1'.g
  refine ⟨⟨x.g, x.sg, x.P, Q', x.top, x.qp, fun t ht => ?_, (hm _ (by unfold BvW; decide)).trans x.topE, x.t8, x.tl, x.th, x.gh, x.sea.move q1.den fun a ha => hm a ha.bv⟩,
    fun k => ⟨q1.mono fun q hq => .inr (.inl (.inl hq)), fun _ p => p, Nat.le_refl _, fun q q1 _ => hm q (.arn q1), fun q q1 _ => hm q q1.bk, fun _ => rfl⟩, rfl⟩
  refine (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) fun a ha => hm a ?_
  have := mOwn ht ha
  unfold BvW; omega

/-- **`fe_loose`.** -/
theorem Kx.loose (x : Kx V G g0 s) {a : W} {t : Expr} (hd : x.D a t) : wp (Fd C Nm.prog (nm [102, 101, 95, 108, 111, 111, 115, 101]) [a]) (fun r s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ (r = 0 → t.looseBVarsBounded 0 = true)) X s :=
  (loose_tst G.hctx G.hA (G.hE 11) x.Q.inv.drop x.Q.inv.fr hd).imp (fun r s' h => by
    obtain ⟨y, y1, y2⟩ := x.ofChk h.1 h.2.1 h.2.2.1
    exact ⟨y, y1, y2, fun r0 => Expr.looseBVarsBounded_iff.2 (Nat.le_of_eq (h.2.2.2 r0))⟩) fun _ _ _ q => q

/-- The cells of the level parameters, and that of a question's answer. -/
def CsZ (q : W) : Prop := q = 292057776672 ∨ q = 292057776680 ∨ QsW q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`q_const`.** -/
theorem Kx.qConst (x : Kx V G g0 s) (Y : Gy G) (hw : x.Wc) {p : W} {cap : Nat} {es : List QE} (ht : x.Tl p cap es) {F : Name → Nat → W} (hi : x.Im F) (hF : ∀ n, F n 8 = posW ((qC es).pos n)) (hs : x.S0)
    {c : Nat} (hn : c < G.nnm) {ty lpp nlp : W} {t : Expr} {Lp : List W} (hd : x.D ty t) (hL : LpB C s.mem lpp nlp Lp) (hl : ∀ w ∈ Lp, w.toNat < G.nnm)
    (hkp : ∀ i, i < Lp.length → KpA (align8 (ad4 lpp i))) (hy : ∀ i, i < Lp.length → x.Sty (align8 (ad4 lpp i))) (hyp : ∀ i, i < Lp.length → ¬ CsZ (align8 (ad4 lpp i))) :
    wp (Nm.l_q_const C (nw c) ty lpp nlp) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top CsZ y ∧ CvS G.env (x.Q.fs.atoms.name c) (nms x.Q.fs.atoms Lp) t ∧ QB y (qC es) (qT es) p lpp nlp Lp ∧
      ∀ m, y.P m → x.P m ∧ CvQ G.env m.M (qC es) (qT es) (nms x.Q.fs.atoms Lp) t) X s := by
  have hN : NamC C s.mem x.Q.fs.atoms G.nnm := x.Q.inv.nam
  have hbd := hN.bd
  have hln := hL.ln
  have nl : nlp = nw Lp.length := by rw [← hL.len]; unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨w, w1, w2, -⟩ := (x.via (Z := NoW) (L := []) fun _ h => nomatch h).row (c := c) (by omega)
  dsimp only [Nm.l_q_const, Nm.s_q_const]
  refine wp_ev w1 (wp_ev w2 (wp_ite (fun k0 => ?_) fun _ => wp_throw (G.hE _ _)))
  have hfr : G.env.find? (x.Q.fs.atoms.name c) = none := by
    cases e : G.env.find? (x.Q.fs.atoms.name c) with
    | none => rfl
    | some ci => rw [e] at k0; exact nomatch (kind0 (some ci)).1 k0
  refine wp_retS (wp_seqS ?_)
  rw [Fd_nmrules G.hctx]
  refine wp_call ((x.dec.nameRules ((x.le_dec (k := 0) (Z := NoW)).wc hw) hn hd (s := s.dec) hL fun w hw => Nat.lt_of_lt_of_le (hl w hw) hbd).imp (fun _ s1 ⟨y, y1, y2, n1, n2, n3, n4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xy : ∀ k, x.Le k NoW y := fun k => x.le_dec.trans (y1 k) (Nat.le_refl _)
  have rdL : ∀ {s2 : St σ} (z : Kx V G g0 s2), x.Le x.top NoW z → LpB C s2.mem lpp nlp Lp := fun {s2} z hz => ⟨⟨hL.ids.1, fun i hi => by
    have h1 := hL.al
    have h2 := hL.ids.1
    refine (ld32_congr (by rw [ad4_toNat (by omega)]; omega) ?_).trans (hL.ids.2 i hi)
    rcases hy i hi with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | a1
    · exact hz.ar _ a1 a2
    · exact hz.q.mem _ a2 a3 a1
    · exact hz.ps _ (by unfold PoW at a1; unfold Pst; omega) id⟩, hL.len, hL.al, hL.ln, hL.st⟩
  have hL1 := rdL y (xy _)
  -- the level parameters are distinct
  refine wp_seqS (wp_popS ?_)
  subst nl
  refine wp_count (n := Lp.length) (by omega) (fun i vs s2 => i ≤ Lp.length ∧ s2.mem = s1.mem ∧ s2.ffi = s1.ffi ∧ vs = [nw i, nw c, ty, lpp, nw Lp.length] ∧ ∀ a b (ha : a < Lp.length) (hb : b < Lp.length), a < i → a < b → Lp[a] ≠ Lp[b])
    (fun r vs s2 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ (fun vs s2 ⟨_, k1, k2, k3, k4⟩ => ?_) (i0 := 0) ⟨Nat.zero_le _, rfl, rfl, rfl, fun a b _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s2 hi ⟨-, k1, k2, rfl, k4⟩
    nrm
    have k1 : s2.mem = s1.mem := k1
    refine wp_ev (a := Lp[i]) (by show ld32 C s2.mem _ = _; rw [k1]; exact hL1.ids.2 i hi) (wp_popS (wp_seqS ?_))
    rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl]
    refine wp_count (a := 0) (b := 6) (n := Lp.length) (by omega) (fun j vs s3 => j ≤ Lp.length ∧ s3.mem = s1.mem ∧ s3.ffi = s1.ffi ∧ vs = [nw j, Lp[i], nw i, nw c, ty, lpp, nw Lp.length] ∧ ∀ b (hb : b < Lp.length), i < b → b < j → Lp[i] ≠ Lp[b])
      (fun r vs s3 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ (fun vs s3 ⟨_, j1, j2, j3, j4⟩ => ?_) (i0 := i + 1) ⟨hi, k1, k2, rfl, fun b _ h1 h2 => by omega⟩
    · rintro j vs s3 hj ⟨-, j1, j2, rfl, j4⟩
      nrm
      have j1 : s3.mem = s1.mem := j1
      refine wp_ev (a := Lp[j]) (by show ld32 C s3.mem _ = _; rw [j1]; exact hL1.ids.2 j hj) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨hj, j1, j2, by rw [show nw j + 1 = nw (j + 1) by rw [← nwA]; rfl], fun b hb h1 h2 => ?_⟩)
      by_cases e : b = j
      · subst e; exact fun h => q h.symm
      · exact j4 b hb h1 (by omega)
    · subst j3
      refine wp_pure ⟨hi, j1, j2, by show [nw i + 1, _, _, _, _] = _; rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl], fun a b ha hb h1 h2 => ?_⟩
      by_cases e : a = i
      · subst e; exact j4 b hb h2 hb
      · exact k4 a b ha hb (by omega) h2
  have hnd : Lp.Nodup := List.pairwise_iff_getElem.2 fun a b ha hb hab => k4 a b ha hb ha hab
  subst k3
  show wp (PM.call (Fd C Nm.prog _ [ty]) _ _) _ _ _
  obtain ⟨z, xz⟩ : ∃ z : Kx V G g0 s2, ∀ k, x.Le k NoW z := ⟨y.still k1 k2, fun k => (xy k).trans (y.le_still k1 k2) (Nat.le_refl _)⟩
  have hdz := (xz 0).den hd
  refine wp_call ((z.dec.loose (a := ty) (t := t) hdz).imp (fun r s3 ⟨u, u1, u2, u3⟩ => wp_ite (fun r0 => ?_) fun _ => wp_throw (G.hE _ _)) fun _ _ _ q => wp_throw q)
  have hcl := u3 r0
  have xu : ∀ k, x.Le k NoW u := fun k => ((xz k).trans z.le_dec (Nat.le_refl _)).trans (u1 k) (Nat.le_refl _)
  have hdu := (xu 0).den hd
  obtain ⟨v, v1, v2⟩ := (u.via (Z := NoW) (one_mem hdu)).flag (.head _)
  refine wp_ev v1 (wp_ite (fun v0 => ?_) fun _ => wp_throw (G.hE _ _))
  have hnf := v2.1 v0
  nrm
  -- the cells of the parameters
  obtain ⟨o1, a, a1, a2, -⟩ := u.st64 (Z := CsZ) (k := x.top) (a := 292057776672) (v := lpp) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => .inl rfl
  refine wp_upd o1 ?_
  obtain ⟨o2, b, b1, b2, -⟩ := a.st64 (Z := CsZ) (k := x.top) (a := 292057776680) (v := nw Lp.length) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => .inr (.inl rfl)
  refine wp_upd o2 (wp_popS (wp_seqS ?_))
  have xb : x.Le x.top CsZ b := ((xu _).no.trans a1 (Nat.le_refl _)).trans b1 (Nat.le_refl _)
  have xb' : x.Le x.top CsZ b.dec := xb.trans b.le_dec (Nat.le_refl _)
  have czi : ∀ q, CsZ q → ¬ ImW q := fun q h hq => by
    have := ownIm hq
    rcases h with rfl | rfl | h
    · revert this; decide
    · revert this; decide
    · unfold QsW at h; subst h; revert this; decide
  have czt : ∀ q, CsZ q → ¬ TlC q := fun q h hq => by
    rcases h with rfl | rfl | h
    · revert hq; unfold TlC; decide
    · revert hq; unfold TlC; decide
    · unfold QsW at h; subst h; revert hq; unfold TlC; decide
  have hnz : ¬ CsZ 68719478616 := by unfold CsZ QsW; decide
  have hx := x.th
  have hB : QB b.dec (qC es) (qT es) p lpp (nw Lp.length) Lp := by
    refine (ht.move xb' ht.pl.2.2 czt).toQB (xb'.im hi czi) hF (xb'.s0 hnz hs) ⟨?_, ?_, ⟨⟨hL.ids.1, fun i hi => ?_⟩, hL.len, hL.al, hL.ln, hL.st⟩, hkp⟩ fun i hi => (hy i hi).imp_left fun ⟨a1, a2⟩ => ⟨a1, Nat.lt_of_lt_of_le a2 xb'.top⟩
    · exact (upd1_ne (a := 292057776680) (upd1 s3.mem 292057776672 lpp) (nw Lp.length) (show (292057776672 : W) ≠ 292057776680 by decide)).trans (upd1_self s3.mem 292057776672 lpp)
    · exact upd1_self (upd1 s3.mem 292057776672 lpp) 292057776680 (nw Lp.length)
    · have h1 := hL.al
      have h2 := hL.ids.1
      refine (ld32_congr (by rw [ad4_toNat (by omega)]; omega) ?_).trans (hL.ids.2 i hi)
      rcases hy i hi with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | a1
      · exact xb'.ar _ a1 a2
      · exact xb'.q.mem _ a2 a3 a1
      · exact xb'.ps _ (by unfold PoW at a1; unfold Pst; omega) (hyp i hi)
  show wp (PM.call (Fd C Nm.prog _ [ty]) _ _) _ _ _
  rw [Fd_q_type G.hctx]
  refine wp_call ((b.dec.qType Y hB (xb'.den hd)).imp (fun _ s5 ⟨f, cx, d, us, f1, f2, f3, f4, f5⟩ => wp_pure (wp_pure ⟨f, xb'.trans (f1.mono (Nat.le_refl _) fun _ h => .inr (.inr h)) xb'.top, ?_, hB.qs f1, fun m hm => ⟨xb'.p m (f5 m hm).1, cx, d, us, ?_, (f5 m hm).2⟩⟩)) fun _ _ _ q => wp_throw q)
  · exact ⟨hfr, n1, n2, n3, n4, nodup_name (nms_nodup hN.inj hl hnd), hcl, hnf⟩
  · rw [show nms x.Q.fs.atoms Lp = nms b.dec.Q.fs.atoms Lp by unfold nms; rw [xb'.q.name]]; exact f4
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.qConst
