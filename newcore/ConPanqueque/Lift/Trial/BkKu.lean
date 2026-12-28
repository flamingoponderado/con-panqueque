import ConPanqueque.Lift.Trial.BkKt

/-!
# Trial: the loops of the generator stage

**`Kx.recLoop`**: every recursor's generated type is checked.  **`Kx.pushRecs`**: the generated recursors join the block's constants.  **`Kx.ruleLoop`**: every recursor's rules are generated and checked.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_gen_rec_ok (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 114, 101, 99, 95, 111, 107]) [a] = Nm.l_ind_gen_rec_ok C a := by unfold Fd; rw [Nm.F_ind_gen_rec_ok hctx]; rfl
theorem Fd_ind_gen_rules (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 114, 117, 108, 101, 115]) [a, b] = Nm.l_ind_gen_rules C a b := by unfold Fd; rw [Nm.F_ind_gen_rules hctx]; rfl

theorem GnZ.nqb {q : W} (h : GnZ q) : ¬ QbW q := by
  rcases h with h | h | h
  · exact h.nqb
  · subst h
    intro a
    unfold QbW PoW at a
    rcases a with a | a | a | a | a | a | a
    · revert a; decide
    · revert a; decide
    · revert a; decide
    · revert a; decide
    · revert a; decide
    · have := ownIm a; revert this; decide
    · revert a; decide
  · exact rx_nqb (by omega)

/-- The generated recursors as constants of the block. -/
def rcE (B : BlE) (Er : Nat → Expr) (n : Nat) : List QE := (List.range n).map fun r => ⟨(B.rcD r).nm, Er r, (B.rcD r).lps.map .param⟩

theorem rcE_succ (B : BlE) (Er : Nat → Expr) (n : Nat) : rcE B Er (n + 1) = rcE B Er n ++ [⟨(B.rcD n).nm, Er n, (B.rcD n).lps.map .param⟩] := by unfold rcE; rw [List.range_succ, List.map_append]; rfl

theorem rcE_len (B : BlE) (Er : Nat → Expr) (n : Nat) : (rcE B Er n).length = n := by unfold rcE; rw [List.length_map, List.length_range]

/-- The place of the first rule of the recursor `r`. -/
def oB (Ms : List TargetMajor) (cls : List Nat) (r : Nat) : Nat := ((List.range r).map fun i => (Ms.getD (cls.getD i 0) default).ctors.length).sum

theorem oB_succ (Ms : List TargetMajor) (cls : List Nat) (r : Nat) : oB Ms cls (r + 1) = oB Ms cls r + (Ms.getD (cls.getD r 0) default).ctors.length := by
  unfold oB; rw [List.range_succ, List.map_append, List.sum_append]; simp

theorem oB_le (Ms : List TargetMajor) (cls : List Nat) {a : Nat} : ∀ {b : Nat}, a ≤ b → oB Ms cls a ≤ oB Ms cls b
  | 0, h => Nat.le_zero.1 h ▸ Nat.le_refl _
  | b + 1, h => by
    by_cases c : a = b + 1
    · subst c; exact Nat.le_refl _
    · have := oB_le Ms cls (a := a) (b := b) (by omega)
      rw [oB_succ]; omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {Ms : List TargetMajor} {sl : List ClassSlot} {ty : Nat → Expr} {nP : Nat} {el : Level} {PB : List Expr} {cls : List Nat} {pl : Nat} {B : BlE}

/-! ### The types -/

variable {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W} {Y : Nat → ClassCtor}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The loop over the generated types.** -/
theorem Kx.recLoop (x : Kx V G g0 s) (Yg : Gy G) (qb : QB x q T p lpp nlp Lp) {qs : List Name} (hq : NmA x Lp qs) (hA : x.GnA Ms sl ty nP el PB cls) (hF : GnF Ms sl ty nP el Y PB) (hT : x.Tab pl B) (htg : ColF C s.mem 292059873280 52 B.rcs.length B.tgW)
    (hmb : ∀ M ∈ Ms, ∀ t, M.member = some t → t < 2 ^ 31) (hcl : cls.length = B.rcs.length) (hc : ∀ r, r < B.rcs.length → cls.getD r 0 < Ms.length) {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s') (Er : Nat → Expr), x.Le x.top GnZ y → (∀ r, r < B.rcs.length → (∃ w, ld32 C s'.mem (rxN r) = some w ∧ y.D w (Er r)) ∧ RcF B Ms (motPos sl) ty nP PB r (cls.getD r 0) (Er r)) →
      (∀ m, y.P m → x.P m ∧ ∀ r, r < B.rcs.length → RcQ G.env m.M q T Ms sl nP PB.length qs (B.rcD r).ty (Er r)) → Q (.norm [nw B.rcs.length, nw B.rcs.length]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0)) (fun x => ((Fd C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 114, 101, 99, 95, 111, 107]) [x.getD 0 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS
      fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) [0, nw B.rcs.length]) Q X s := by
  have hnr := hT.nrl
  refine wp_count (a := 0) (b := 1) (n := B.rcs.length) (by omega) (fun i vs s5 => i ≤ B.rcs.length ∧ vs = [nw i, nw B.rcs.length] ∧ ∃ (z : Kx V G g0 s5) (Er : Nat → Expr), x.Le x.top GnZ z ∧
      (∀ r, r < i → (∃ w, ld32 C s5.mem (rxN r) = some w ∧ z.D w (Er r)) ∧ RcF B Ms (motPos sl) ty nP PB r (cls.getD r 0) (Er r)) ∧ ∀ m, z.P m → x.P m ∧ ∀ r, r < i → RcQ G.env m.M q T Ms sl nP PB.length qs (B.rcD r).ty (Er r))
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ (fun vs s5 ⟨_, e, z, Er, z1, z2, z3⟩ => by subst e; exact hQ _ z Er z1 z2 z3) (i0 := 0)
    ⟨Nat.zero_le _, rfl, x, fun _ => .sort .zero, .refl _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  rintro i vs s5 hi ⟨-, rfl, z, Er, z1, z2, z3⟩
  have xd : x.Le x.top GnZ z.dec.dec := (z1.trans z.le_dec z1.top).trans z.dec.le_dec z1.top
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw i]) _ _) _ _ _
  rw [Fd_ind_gen_rec_ok G.hctx]
  have hz := (hq.le xd).eq
  have htg' : ColF C s5.mem 292059873280 52 B.rcs.length B.tgW := fun r hr => by
    have e : (292059873280 + nw r <<< (6 : Nat) + 52 : W).toNat = 292059873280 + 64 * r + 52 := rw_at (T := 292059873280) (i := r) (o := 52) (by decide) (by omega) (by decide)
    exact (z1.half (by omega) (by omega) fun q hq => by have := hq.far; omega).trans (htg r hr)
  refine wp_call ((z.dec.dec.genRecOk Yg (qb.move xd (Nat.le_refl _) fun _ h => h.nqb) (hA.mv xd fun _ h => h) hF (xd.tab hT fun _ h => h.tab) htg' hmb hi hcl (hc i hi)).imp (fun _ s6 ⟨y, w, E, y1, y2, y3, y4, y5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  rw [hz] at y5
  have zy : z.Le z.top (RoZ i) y := (z.le_dec.trans z.dec.le_dec (Nat.le_refl _)).trans y1 (Nat.le_refl _)
  have hz3 : ∀ m, z.dec.dec.P m → z.P m := fun m h => (z.le_dec (k := 0) (Z := NoW)).p m ((z.dec.le_dec (k := 0) (Z := NoW)).p m h)
  refine wp_pure ⟨hi, by show [nw i + 1, _] = _; rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl], y, fun r => if r = i then E else Er r, z1.trans (zy.mono (Nat.le_refl _) fun _ h => h.gn (by omega)) z1.top, fun r hr => ?_, fun m hm => ?_⟩
  · by_cases c : r = i
    · subst c; dsimp only; rw [ite_eq_left rfl]; exact ⟨⟨w, y2, y3⟩, y4⟩
    · obtain ⟨⟨w', a1, a2⟩, a3⟩ := z2 r (by omega)
      dsimp only
      rw [ite_eq_right c]
      have e1 := rxN_nat (r := r) (by omega)
      have e2 := rxN_nat (r := i) (by omega)
      refine ⟨⟨w', (zy.half (by omega) (by omega) fun q hq => ?_).trans a1, zy.den a2⟩, a3⟩
      rcases hq with hq | rfl
      · unfold QsW at hq; subst hq; intro k; rw [e1] at k; have : (292057776688 : W).toNat = 292057776688 := rfl; omega
      · omega
  · obtain ⟨p1, p2⟩ := y5 m hm
    obtain ⟨p3, p4⟩ := z3 m (hz3 m p1)
    refine ⟨p3, fun r hr => ?_⟩
    by_cases c : r = i
    · subst c; dsimp only; rw [ite_eq_left rfl]; exact p2
    · dsimp only; rw [ite_eq_right c]; exact p4 r (by omega)

/-! ### The recursors join the block's constants -/

theorem PuZ.far {q : W} (h : PuZ q) : ¬ TbA q ∧ ¬ TbC q ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776656) ∧ ¬ 293131517952 ≤ q.toNat ∧ q ≠ 68719478616 := by
  have h0 : q.toNat = 292057776656 ∨ q.toNat = 292057776664 ∨ 68719482560 ≤ q.toNat ∧ q.toNat < 68719482624 ∨ 227098492928 ≤ q.toNat ∧ q.toNat < 227232710656 := by
    rcases h with (rfl | rfl) | h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (ownIm h))
  refine ⟨fun a => by unfold TbA at a; omega, fun a => ?_, by omega, by omega, fun a => ?_⟩
  · rcases a with rfl | rfl | rfl | rfl | rfl <;> (revert h0; decide)
  · subst a; revert h0; decide

variable {cap : Nat} {es : List QE} {F : Name → Nat → W}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The loop that pushes the recursors.** -/
theorem Kx.pushRecs (x : Kx V G g0 s) (h : x.Tl p cap es) (hc : es.length + B.rcs.length ≤ cap) (hi : x.Im F) (hF : ∀ n, F n 8 = posW ((qC es).pos n)) (hT : x.Tab pl B) {Er : Nat → Expr} (hE : ∀ r, r < B.rcs.length → ∃ w, ld32 C s.mem (rxN r) = some w ∧ x.D w (Er r)) {Q : SR → St σ → Prop}
    (hQ : ∀ s' (y : Kx V G g0 s') (F' : Name → Nat → W), x.Le p.toNat PuZ y → y.Tl p cap (es ++ rcE B Er B.rcs.length) → y.Im F' → (∀ n t, t ≠ 8 → F' n t = F n t) → (∀ n, F' n 8 = posW ((qC (es ++ rcE B Er B.rcs.length)).pos n)) → (∀ r, r < B.rcs.length → ∀ e ∈ es, e.nm ≠ (B.rcD r).nm) → Q (.norm [nw B.rcs.length, nw B.rcs.length]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 24)) fun y => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 28)) fun y_1 =>
      (Nm.l_ix_lvparams C (292326211584 + y <<< (2 : Nat)) y_1).call (fun w => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 0)) fun v => PM.ev (fun s => ld32 C s.mem (293802606592 + x.getD 0 0 <<< (4 : Nat))) fun v_1 =>
        PM.popS List.tail (((Nm.l_q_push C v v_1 w).call (fun _ => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1))))) PM.throw) [0, nw B.rcs.length]) Q X s := by
  have hnr := hT.nrl
  obtain ⟨p1, p2, p3⟩ := h.pl
  refine wp_count (a := 0) (b := 1) (n := B.rcs.length) (by omega) (fun i vs s5 => i ≤ B.rcs.length ∧ vs = [nw i, nw B.rcs.length] ∧ ∃ (z : Kx V G g0 s5) (F' : Name → Nat → W), x.Le p.toNat PuZ z ∧ x.top ≤ z.top ∧ z.Tl p cap (es ++ rcE B Er i) ∧ z.Im F' ∧ (∀ n t, t ≠ 8 → F' n t = F n t) ∧
      (∀ n, F' n 8 = posW ((qC (es ++ rcE B Er i)).pos n)) ∧ ∀ r, r < i → ∀ e ∈ es, e.nm ≠ (B.rcD r).nm)
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ (fun vs s5 ⟨_, e, z, F', z1, _, z3, z4, z5, z6, z7⟩ => by subst e; exact hQ _ z F' z1 z3 z4 z5 z6 z7) (i0 := 0)
    ⟨Nat.zero_le _, rfl, x, F, .refl _, Nat.le_refl _, by unfold rcE; simpa using h, hi, fun _ _ _ => rfl, by unfold rcE; simpa using hF, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro i vs s5 hi' ⟨-, rfl, z, F', z1, z2, z3, z4, z5, z6, z7⟩
  have eR : B.rcD i = B.rcs[i] := by show B.rcs.getD i _ = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
  have zd := z.le_dec (k := z.top) (Z := NoW)
  have hTz := (z1.tab hT fun _ h => ⟨h.far.1, h.far.2.1⟩)
  have hTd := zd.tab hTz fun _ h => h.elim
  obtain ⟨o, n, l1, l2, l3⟩ := (hTd.rc i hi').lp
  refine wp_ev (a := o) (by exact l1) (wp_ev (a := n) (by exact l2) ?_)
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := l3.pl hT.pll
  rw [q1]
  have pat : ∀ j, j < B.rcs[i].lps.length → (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat) : W).toNat = (292326211584 + o <<< (2 : Nat) : W).toNat + 4 * j := fun j hj => by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  refine z.dec.call (z.dec.dec.lvParams (ns := B.rcs[i].lps) (fun j hj => by obtain ⟨w, w1, w2⟩ := q6 j hj; exact ⟨w, w1, (z.dec.le_dec (k := 0) (Z := NoW)).nm w2⟩) (fun j hj => ⟨by rw [pat j hj]; omega, by have := align8_toNat (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)); have := pat j hj; unfold Pst; omega⟩) (by omega)) fun rl s6 a za hrl => ?_
  have zA : z.Le z.top NoW a := zd.trans za (Nat.le_refl _)
  have hTa := zA.tab hTz fun _ h => h.elim
  obtain ⟨c, c1, c2, -⟩ := (hTa.rc i hi').nm
  obtain ⟨t, t1, t2⟩ := hE i hi'
  have ex := rxN_nat (r := i) (by omega)
  have t1' : ld32 C s6.mem (rxN i) = some t := (zA.half (by omega) (by omega) fun _ q => q.elim).trans ((z1.half (by omega) (by omega) fun q hq => by have := hq.far.2.2.2.1; omega).trans t1)
  refine wp_ev (a := c) (by exact c1) (wp_ev (a := t) (by exact t1') (wp_popS (wp_seqS ?_)))
  have hTl := z3.move zA z3.pl.2.2 fun _ q => q.elim
  have ad := a.le_dec (k := a.top) (Z := NoW)
  have hln : (es ++ rcE B Er i).length = es.length + i := by rw [List.length_append, rcE_len]
  refine wp_call ((a.dec.qPush (e := ⟨(B.rcD i).nm, Er i, (B.rcD i).lps.map .param⟩) (hTl.move ad (hTl.pl.2.2) fun _ q => q.elim) (by rw [hln]; omega) (ad.im (zA.im z4 noImW) noImW) (by rw [eR]; exact ad.nm c2) (ad.den (zA.den (z1.den t2))) (by rw [eR]; exact ad.lvs hrl)).imp
    (fun _ s7 ⟨b, b1, b2, b3, b4, _, b6⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have hnm : ∀ e ∈ es ++ rcE B Er i, e.nm ≠ (B.rcD i).nm := qC_new (by have := hTl.le; have := h.pl; have := x.th; omega) ((z6 _).symm.trans b6)
  have zb : z.Le p.toNat PuZ b := ((zA.trans ad zA.top).no.mono (by omega) fun _ q => q).trans b1 (Nat.le_refl _)
  refine wp_pure ⟨hi', by show [nw i + 1, _] = _; rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl], b, _, z1.trans zb (Nat.le_refl _), Nat.le_trans z2 zb.top, by rw [rcE_succ, ← List.append_assoc]; exact b3, b4, fun n t ht => ?_, fun n => ?_, fun r hr e he => ?_⟩
  rotate_right
  · by_cases c : r = i
    · subst c; exact hnm e (List.mem_append_left _ he)
    · exact z7 r (by omega) e he
  · unfold imSet; rw [ite_eq_right fun q => ht q.2]; exact z5 n t ht
  · rw [rcE_succ, ← List.append_assoc, qC_push hnm]
    unfold imSet
    by_cases e' : n = (B.rcD i).nm
    · rw [ite_eq_left ⟨e', rfl⟩, ite_eq_left e']; rfl
    · rw [ite_eq_right fun q => e' q.1, ite_eq_right e']; exact z6 n

/-! ### The rules -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The loop over the generated rules.** -/
theorem Kx.ruleLoop (x : Kx V G g0 s) (hA : x.GnA Ms sl ty nP el PB cls) (hT : x.Tab pl B) {names : List Name} {tv : List Expr} {tbl : List NestCtorNf} {Ni : Nat → Nat × List (Nat × Nat)}
    (hG : x.CtG names tv tbl Ms sl (cB Ms Ms.length) Y Ni) (hQ : cB Ms Ms.length < 2 ^ 20) (h16 : ∀ c, c < Ms.length → ld32 C s.mem (cxN c + 16) = some (nw (cB Ms c))) (hsl : sl.length < 2 ^ 31)
    {N : Nat → W} {f : Nat → Option Nat} {recof : W} {PV : List Expr} (hR : x.RhS B PB Ms.length N f recof PV) (ho : s.mem 292057776520 = 0) (hcl : cls.length = B.rcs.length) (hc : ∀ r, r < B.rcs.length → cls.getD r 0 < Ms.length) {Q : SR → St σ → Prop}
    (hq : ∀ s' (y : Kx V G g0 s'), x.Le x.top GnZ y → (∀ r, r < 16384 → ld32 C s'.mem (rxN r) = ld32 C s.mem (rxN r)) → (∀ r, r < B.rcs.length → ld32 C s'.mem (rxN r + 8) = some (nw (oB Ms cls r)) ∧ oB Ms cls (r + 1) < 2 ^ 24 ∧
        ∀ j, j < (Ms.getD (cls.getD r 0) default).ctors.length → ∃ w E, ld32 C s'.mem (glN (oB Ms cls r + j)) = some w ∧ y.D w E ∧
          RlC PB Ms nP (Ni (cB Ms (cls.getD r 0) + j)).1 (rhE (fun r => (B.rcD r).nm) f ((B.rcD r).lps.map .param) PV) (B.rcD r).lps (Y (cB Ms (cls.getD r 0) + j)) E) → Q (.norm [nw B.rcs.length, recof, nw B.rcs.length]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => ((Fd C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 114, 117, 108, 101, 115]) [x.getD 0 0, x.getD 1 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS
      fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) [0, recof, nw B.rcs.length]) Q X s := by
  have hnr := hT.nrl
  have hml := hA.gs.ml
  refine wp_count (a := 0) (b := 2) (n := B.rcs.length) (by omega) (fun i vs s5 => i ≤ B.rcs.length ∧ vs = [nw i, recof, nw B.rcs.length] ∧ ∃ z : Kx V G g0 s5, x.Le x.top GnZ z ∧ (∀ r, r < 16384 → ld32 C s5.mem (rxN r) = ld32 C s.mem (rxN r)) ∧
      s5.mem 292057776520 = nw (oB Ms cls i) ∧ oB Ms cls i < 2 ^ 24 ∧ ∀ r, r < i → ld32 C s5.mem (rxN r + 8) = some (nw (oB Ms cls r)) ∧ oB Ms cls (r + 1) < 2 ^ 24 ∧ ∀ j, j < (Ms.getD (cls.getD r 0) default).ctors.length → ∃ w E, ld32 C s5.mem (glN (oB Ms cls r + j)) = some w ∧ z.D w E ∧
          RlC PB Ms nP (Ni (cB Ms (cls.getD r 0) + j)).1 (rhE (fun r => (B.rcD r).nm) f ((B.rcD r).lps.map .param) PV) (B.rcD r).lps (Y (cB Ms (cls.getD r 0) + j)) E)
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ (fun vs s5 ⟨_, e, z, z1, z2, _, _, z5⟩ => by subst e; exact hq _ z z1 z2 z5) (i0 := 0)
    ⟨Nat.zero_le _, rfl, x, .refl _, fun _ _ => rfl, ho, by show 0 < 2 ^ 24; decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro i vs s5 hi ⟨-, rfl, z, z1, z2, z3, z4, z5⟩
  have xd : x.Le x.top GnZ z.dec.dec := (z1.trans z.le_dec z1.top).trans z.dec.le_dec z1.top
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw i, recof]) _ _) _ _ _
  rw [Fd_ind_gen_rules G.hctx]
  refine wp_call ((z.dec.dec.genRules (hA.mv xd fun _ h => h) (xd.tab hT fun _ h => h.tab) (hG.keep (by omega) xd (Nat.le_refl _) fun q q1 q2 h => by have := h.far; omega) hQ
    (fun c hc => (xd.cx16 (by omega) fun q hq h => by have := h.far; omega).trans (h16 c hc)) hsl (hR.mv xd fun _ h => h) (by exact z3) z4 hi hcl (hc i hi)).imp (fun _ s6 ⟨y, y1, y2, y3, y4, y5, y6, y7⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have zy : z.Le z.top GnZ y := (z.le_dec.trans z.dec.le_dec (Nat.le_refl _)).trans y1 (Nat.le_refl _)
  rw [← oB_succ] at y5 y6
  refine wp_pure ⟨hi, by show [nw i + 1, _, _] = _; rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl], y, z1.trans zy z1.top, fun r hr => (y2 r hr).1.trans (z2 r hr), y5, y6, fun r hr => ?_⟩
  by_cases c : r = i
  · subst c; exact ⟨y4, y6, y7⟩
  · obtain ⟨a1, a2, a3⟩ := z5 r (by omega)
    refine ⟨((y2 r (by omega)).2 c).trans a1, a2, fun j hj => ?_⟩
    obtain ⟨w, E, b1, b2, b3⟩ := a3 j hj
    have := oB_succ Ms cls r
    have := oB_le Ms cls (a := r + 1) (b := i) (by omega)
    exact ⟨w, E, (y3 _ (by omega)).trans b1, zy.den b2, b3⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.recLoop
#print axioms ConPanqueque.Lift.Front.Kx.pushRecs
#print axioms ConPanqueque.Lift.Front.Kx.ruleLoop
