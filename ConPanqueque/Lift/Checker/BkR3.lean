import ConPanqueque.Lift.Checker.BkR2
import ConPanqueque.Lift.Checker.CvTie

/-!
# the block is read, third part

**`Kx.lvEq`** (`lv_eq` in the block checker's state), **`rd_agr`** (types and constructors have the block's level parameters, constructors its number of parameters), **`rd_srt`** (the sort as read, and whether it is `Prop`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConPanqueque.Lift.Nf (LeqRep LeqOwn LeqSt)
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The comparison of levels -/

theorem Bst.leqIn {G : Gx σ C X} {g : State} {s : St σ} (Q : Bst G g s) : LeqIn C (recSvc G.hctx G.hA (G.hE 11) Q.slot Q.S Q.Lp Q.Rl Q.nn G.cmp Q.l Q.c) :=
  (leqIn_withLeq (LeqFree.withSub (LeqFree.withCh (LeqFree.withFy (LeqFree.withPr (LeqFree.withPf (LeqFree.withMach (leqFree_tyBase G.hA.domL _)))))))).withCt.withCfg.withMore.withCls.withSip.withLsp

/-- **The comparison writes its own store only.** -/
theorem Bst.leq {G : Gx σ C X} {g : State} {s s' : St σ} (Q : Bst G g s) (hs : LeqSt C Q.fs.atoms s.mem s.ffi s') : ∃ Q' : Bst G g s', Q.Le NoW Q' ∧ Q'.fs = Q.fs := by
  have st := Q.inv.pre.leq (envN_of G.hA) Q.leqIn hs
  have o : ∀ q, AreaGc q → s'.mem q = s.mem q := fun q hq => hs.out q fun x => by unfold AreaGc at hq; have := LeqOwn.nu x; omega
  have h := Q.inv.atoms (fs' := Q.fs) st.sf o (.refl _) Q.inv.inj rfl rfl rfl rfl rfl rfl rfl st.pre
  refine ⟨⟨Q.slot, Q.B, Q.S, Q.Lp, Q.Rl, Q.nn, _, Q.b, Q.I, Q.fs, Q.l, Q.c, h⟩, ⟨hs.ffi, rfl, fun _ _ h => h, fun w t hd => ?_, fun _ h => ⟨h, rfl⟩, fun q _ _ hg => o q hg.c, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩, rfl⟩
  exact Nd.den_mem (fun q q1 q2 => hs.out q fun x => by have := LeqOwn.nu x; omega) hd

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Kx.lv0 (x : Kx V G g0 s) : x.Lv 0 .zero := by
  have h := x.Q.inv.pre.rep.1.lv
  exact ⟨0, rfl, h.pos, h.zero⟩

/-- **`lv_eq`** is `Level.isEquiv`. -/
theorem Kx.lvEq (x : Kx V G g0 s) {a b : W} {u v : Level} (ha : x.Lv a u) (hb : x.Lv b v) :
    wp (Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [a, b]) (fun w s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ w = if Level.isEquiv u v = true then 1 else 0) X s := by
  obtain ⟨i, rfl, i1, rfl⟩ := ha
  obtain ⟨j, rfl, j1, rfl⟩ := hb
  rw [Nf.Fd_lv_eq G.hctx]
  refine (Nf.lv_eq_wp G.hctx G.hA.domL (G.hE 11) x.Q.inv.pre.rep.1.lv (x.Q.leqIn.get x.Q.inv.pre.tab) i1 j1 x.Q.inv.drop).imp (fun w s2 ⟨e1, e2⟩ => ?_) fun _ _ _ h => h
  obtain ⟨Q', q1, -⟩ := x.Q.leq e1
  obtain ⟨y, h1, -, -, h4⟩ := x.back (Z := NoW) (R := And2 NoR XoT) (P := fun _ => True) (L := []) ⟨x.g, [], Q', .nil fun _ => trivial, q1, Kept.keep _ _ q1 ⟨trivial, x.tab _ (.head _)⟩, fun _ h => nomatch h⟩ (fun _ h => h.elim) fun _ _ _ h => h.2
  exact ⟨y, h1, h4, e2⟩

/-! ### The declarations agree -/

/-- The constructors' lists of level parameters, in their rows. -/
def Kx.CtL (x : Kx V G g0 s) (B : BlE) : Prop := ∀ i (h : i < B.cts.length), ∃ w, ld32 C s.mem (rwC i + 44) = some w ∧ x.Nms w B.cts[i].lps

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The declarations agree.** -/
theorem rd_agr (x : Kx V G g0 s) {pl : Nat} {B : BlE} (hT : x.Tab pl B) (hL : x.Nms (s.mem 292057776176) B.lps) (hC : x.CtL B) {p : W} {R : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Le x.top NoW y → (∀ t ∈ B.tys, t.lps = B.lps) → (∀ c ∈ B.cts, c.np = B.np) → (∀ c ∈ B.cts, c.lps = B.lps) → wp (R [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) Q X s') :
    wp (PM.ev (fun x => ld64 C x.mem 292057776176) fun v => (PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 6 0 then 1 else 0)) (fun x =>
        PM.ev (fun s => ld32 C s.mem (292058824704 + x.getD 1 0 <<< (6 : Nat) + 16)) fun y => PM.ev (fun s => ld32 C s.mem (292058824704 + x.getD 1 0 <<< (6 : Nat) + 20)) fun y_1 =>
          (Nm.l_ll_mk C (292326211584 + y <<< (2 : Nat)) y_1 1).call (fun w => if w ≠ x.getD 0 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))) PM.throw) (v :: 0 :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length])).seqS fun x =>
      (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 5 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (292066164736 + x.getD 1 0 <<< (6 : Nat) + 12)) fun v =>
        if v ≠ x.getD 3 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))) (x.set 1 0)).seqS fun x =>
      PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 5 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (292066164736 + x.getD 1 0 <<< (6 : Nat) + 44)) fun v =>
        if v ≠ x.getD 0 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))) (x.set 1 0))).seqS R) Q X s := by
  have hnt := hT.ntl
  have hnc := hT.ncl
  have hnp := hT.npl
  have hpl := hT.pll
  refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_seqS (wp_popS ?_))
  generalize s.mem 292057776176 = l0 at *
  let I : Nat → List W → Prop := fun i vs => vs = [l0, nw i, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]
  refine wp_seqM (fun vs s2 => ∃ z : Kx V G g0 s2, I B.tys.length vs ∧ x.Le x.top NoW z ∧ ∀ t ∈ B.tys, t.lps = B.lps) ?_ ?_
  · refine wp_count (n := B.tys.length) (by omega) (fun i vs s2 => ∃ z : Kx V G g0 s2, i ≤ B.tys.length ∧ I i vs ∧ x.Le x.top NoW z ∧ ∀ j (h : j < B.tys.length), j < i → B.tys[j].lps = B.lps) (fun r vs s2 ⟨z, h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_
      (fun vs s2 ⟨z, _, h2, h3, h4⟩ => ⟨z, h2, h3, fun t ht => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht; exact h4 j hj hj⟩) (i0 := 0) ⟨x, Nat.zero_le _, rfl, .refl _, fun j _ h => absurd h (Nat.not_lt_zero _)⟩
    rintro i vs s2 hi ⟨z0, -, rfl, z1, z2⟩
    obtain ⟨z, z1⟩ : ∃ z : Kx V G g0 s2.dec, x.Le x.top NoW z := ⟨z0.dec, z1.trans (z0.le_dec (k := z0.top)) z1.top⟩
    have zT : z.Tab pl B := (z1.ltN (Z := NoW) (S := fun _ => False)).tab hT (fun _ q => False.elim q) fun _ q => False.elim q
    obtain ⟨o, n, c1, c2, c3⟩ := (zT.ty i hi).lp
    obtain ⟨rfl, n1, n2, n3, n4, n5⟩ := c3.pl hpl
    refine wp_ev c1 (wp_ev c2 (z.call (z.dec.lln (ns := B.tys[i].lps) (fun j hj => ?_) n2 (by omega) (by omega) (.inr ⟨by omega, by omega⟩)) fun w s3 y y1 hw => ?_))
    · obtain ⟨w, w1, w2⟩ := n5 j hj
      exact ⟨w, w1, (z.le_dec (k := 0) (Z := NoW)).nm w2⟩
    have hw : y.Nms w B.tys[i].lps := hw
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun c => wp_pure ?_
    have cw : w = l0 := Classical.byContradiction c
    refine ⟨y, hi, by show _ = [_, nw (i + 1), _, _, _, _, _]; rw [← nwA]; rfl, z1.then y1, fun j hj hji => ?_⟩
    by_cases e : j = i
    · subst e; exact (y.nms_iff hw ((z1.then y1).nms hL)).1 cw
    · exact z2 j hj (by omega)
  rintro vs s2 ⟨z, rfl, z1, h1⟩
  have zT : z.Tab pl B := (z1.ltN (Z := NoW) (S := fun _ => False)).tab hT (fun _ q => False.elim q) fun _ q => False.elim q
  refine wp_seqM (fun vs s3 => s3.mem = s2.mem ∧ s3.ffi = s2.ffi ∧ I B.cts.length vs ∧ ∀ c ∈ B.cts, c.np = B.np) ?_ ?_
  · refine wp_count (n := B.cts.length) (by omega) (fun i vs s3 => i ≤ B.cts.length ∧ s3.mem = s2.mem ∧ s3.ffi = s2.ffi ∧ I i vs ∧ ∀ j (h : j < B.cts.length), j < i → B.cts[j].np = B.np) (fun r vs s3 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_
      (fun vs s3 ⟨_, h2, h3, h4, h5⟩ => ⟨h2, h3, h4, fun t ht => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht; exact h5 j hj hj⟩) (i0 := 0) ⟨Nat.zero_le _, rfl, rfl, rfl, fun j _ h => absurd h (Nat.not_lt_zero _)⟩
    rintro i vs s3 hi ⟨-, m1, m2, rfl, m3⟩
    obtain ⟨c1, c2⟩ := (zT.ct i hi).np
    refine wp_ev (by show ld32 C s3.mem _ = _; rw [m1]; exact c1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun c => wp_pure ⟨hi, m1, m2, by show _ = [_, nw (i + 1), _, _, _, _, _]; rw [← nwA]; rfl, fun j hj hji => ?_⟩)
    have cw : nw B.cts[i].np = nw B.np := Classical.byContradiction c
    by_cases e : j = i
    · subst e; exact nw_inj (by omega) (by omega) cw
    · exact m3 j hj (by omega)
  rintro vs s3 ⟨m1, m2, rfl, h2⟩
  refine wp_count (n := B.cts.length) (by omega) (fun i vs s4 => i ≤ B.cts.length ∧ s4.mem = s2.mem ∧ s4.ffi = s2.ffi ∧ I i vs ∧ ∀ j (h : j < B.cts.length), j < i → B.cts[j].lps = B.lps) (fun r vs s3 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_
    (fun vs s4 ⟨_, k2, k3, k4, k5⟩ => ?_) (i0 := 0) ⟨Nat.zero_le _, m1, m2, rfl, fun j _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s4 hi ⟨-, m1, m2, rfl, m3⟩
    obtain ⟨w, w1, w2⟩ := hC i hi
    obtain ⟨-, b1, b2⟩ := row_num (T := 292066164736) (i := i) (o := 44) (.inr (.inr rfl)) (by omega) (fun q => absurd rfl q) (by decide)
    have w3 : ld32 C s2.mem (rwC i + 44) = some w := ((z1.ltN (Z := NoW) (S := fun _ => False)).hw _ (b1 (by decide)) b2 id).trans w1
    refine wp_ev (by show ld32 C s4.mem _ = _; rw [m1]; exact w3) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun c => wp_pure ⟨hi, m1, m2, by show _ = [_, nw (i + 1), _, _, _, _, _]; rw [← nwA]; rfl, fun j hj hji => ?_⟩)
    have cw : w = l0 := Classical.byContradiction c
    by_cases e : j = i
    · subst e; exact (x.nms_iff w2 hL).1 cw
    · exact m3 j hj (by omega)
  · obtain rfl := k4
    exact hk s4 (z.still k2 k3) (z1.trans (z.le_still k2 k3) z1.top) h1 h2 fun t ht => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht; exact k5 j hj hj

/-! ### The sort -/

def srtOf : Option (List Expr × Expr) → Level
  | some (_, .sort s) => s
  | _ => .zero

theorem BlE.srt_eq {B : BlE} (h0 : 0 < B.tys.length) (ns : List Nat) : B.srt ns = srtOf (B.tys[0].ty.stripPis (B.np + ns.getD 0 0)) := by
  unfold BlE.srt srtOf
  rw [show ns.headD 0 = ns.getD 0 0 by cases ns <;> rfl, BlE.tv0 h0]; rfl

/-- The cells of the sort. -/
def SrZ (q : W) : Prop := q = 292057776224 ∨ q = 292057776232

theorem SrZ.ntb {q : W} (h : SrZ q) : ¬ TbA q ∧ ¬ TbC q := by
  rcases h with rfl | rfl <;> (unfold TbA TbC; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The sort as read.** -/
theorem rd_srt (x : Kx V G g0 s) {pl : Nat} {B : BlE} (hT : x.Tab pl B) (h0 : 0 < B.tys.length) {ns : List Nat} (hn : ns.getD 0 0 < 2 ^ 31) (hc : ColF C s.mem 292058824704 12 B.tys.length fun i => nw (ns.getD i 0)) {p : W} {R : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Le x.top SrZ y → y.Lv (s'.mem 292057776224) (B.srt ns) → (s'.mem 292057776232 = if Level.isEquiv (B.srt ns) .zero = true then 1 else 0) → wp (R [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) Q X s') :
    wp (PM.ev (fun s => ld32 C s.mem (292058824704 + 0 <<< (6 : Nat) + 12)) fun v => PM.ev (fun s => ld32 C s.mem (292058824704 + 0 <<< (6 : Nat) + 4)) fun v_5 =>
      ((Nm.l_xo_strip C 6 ([p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length].getD 1 0 + v) v_5 0).call (fun w => PM.popS (fun vs => vs.tail.tail)
        ((if w = 0 then PM.pure (SR.norm (0 :: w :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length])) else PM.ev (fun s => ld8 C s.mem (w <<< (4 : Nat) + 12)) fun y =>
            if y = 2 then PM.ev (fun x => ld32 C x.mem (w <<< (4 : Nat))) fun v => PM.pure (SR.norm (v :: w :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length])) else PM.pure (SR.norm (0 :: w :: [p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]))).seqS fun x =>
          PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776224 (x.getD 0 0)) ((Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [x.getD 0 0, 0]).call (fun w => PM.upd (fun x => ConPanqueque.Lift.st64 C x 292057776232 w) (PM.pure (SR.norm x))) PM.throw))) PM.throw).seqS R) Q X s := by
  have hnp := hT.npl
  obtain ⟨T, t1, t2⟩ := (hT.ty 0 h0).ty
  refine wp_ev (hc 0 h0) (wp_ev t1 ?_)
  show wp (PM.seqS (PM.call (Nm.l_xo_strip C 6 (nw B.np + nw (ns.getD 0 0)) T 0) _ _) _) _ _ _
  rw [nwA]
  refine wp_seqS (wp_call ((x.dec.strip bdrPi (n := B.np + ns.getD 0 0) (by omega) ((x.le_dec (k := 0) (Z := NoW)).den t2) (.inl rfl) (k := x.top) (.inl rfl)).imp (fun w s1 ⟨y, y1, y2, y3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q))
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  refine wp_seqM (fun vs s2 => s2 = s1 ∧ ∃ v, vs = [v, w, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ y.Lv v (B.srt ns)) ?_ ?_
  · rw [BlE.srt_eq h0]
    rcases y3 with ⟨rfl, e⟩ | ⟨w0, ds, b, e, -, e2, -⟩
    · refine wp_ite (fun _ => wp_pure ⟨rfl, 0, rfl, ?_⟩) fun q => absurd rfl q
      rw [e]; exact y.lv0
    · rw [e]
      obtain ⟨tg, a, b1, c1, r, htg, v⟩ := Den.view e2
      refine wp_ite (fun q => absurd q w0) fun _ => wp_ev r.tg (wp_ite (fun c => wp_ev r.a (wp_pure ⟨rfl, a, rfl, ?_⟩)) fun c => wp_pure ⟨rfl, 0, rfl, ?_⟩)
      · obtain rfl : tg = 2 := nw_inj (b := 2) (by omega) (by decide) c
        cases v with
        | sort e1 e2 e3 => exact ⟨_, e1, e3, rfl⟩
        | lit e1 => omega
      · cases v with
        | sort => exact absurd rfl c
        | _ => exact y.lv0
  rintro vs s2 ⟨rfl, v, rfl, hv⟩
  obtain ⟨e1, z, z1, z2⟩ := y.wcel (a := 292057776224) v (by decide) (by decide)
  refine wp_upd e1 (wp_call ((z.dec.lvEq ((z.le_dec (k := 0) (Z := NoW)).lv ((z1 0).lv hv)) z.dec.lv0).imp (fun r s3 ⟨u, u1, u2, hr⟩ => ?_) fun _ _ _ q => wp_throw q))
  obtain ⟨e4, t, t1, t2⟩ := u.wcel (a := 292057776232) r (by decide) (by decide)
  refine wp_upd e4 (wp_pure ?_)
  have zu : ∀ k, z.Le k NoW u := fun k => z.le_dec.trans (u1 k) (Nat.le_refl _)
  refine hk _ t ((((xy.no.trans ((z1 x.top).mono (Nat.le_refl _) fun _ => .inl) (Nat.le_refl _)).trans (zu x.top).no (Nat.le_refl _))).trans ((t1 x.top).mono (Nat.le_refl _) fun _ => .inr) (Nat.le_refl _)) ?_ ?_
  · have : (upd1 s3.mem 292057776232 r) 292057776224 = v := by
      rw [upd1_ne _ _ (by decide), (zu 0).ps _ (by unfold Pst; decide) id]; exact upd1_self s2.mem 292057776224 v
    show t.Lv (upd1 s3.mem 292057776232 r 292057776224) _
    rw [this]; exact (t1 0).lv ((zu 0).lv ((z1 0).lv hv))
  · show upd1 s3.mem 292057776232 r 292057776232 = _
    rw [upd1_self]; exact hr
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.rd_agr
#print axioms ConPanqueque.Lift.Front.rd_srt
