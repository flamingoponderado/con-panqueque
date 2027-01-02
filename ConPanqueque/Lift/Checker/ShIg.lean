import ConPanqueque.Lift.Checker.ShMemo

/-!
# `sc_ig`: terms for the loose variables of any term

`sc_ig` and `sc_il` look at a part before they go into it.  They have one text (**`igP`**) but for what is done at a part, and one proof (**`igP_wp`**).
**`sc_ig_wp`**; **`sc_inst_wp`**: `sc_inst` is `ins`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type}

/-- The new term (`x` is: the key, the slot, the kind, the term, the binders). -/
noncomputable def igB (C : Ctx) (rc : W → W → PM σ W) (PF : W → W → W → W → List W → PM σ SR) (PY PB : W → W → W → List W → PM σ SR) (x : List W) : PM σ SR :=
  if x.getD 2 0 = 12 then
    PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 4)) fun y => (rc y (x.getD 4 0)).call (fun w =>
      PM.ev (fun s => ld32 C s.mem (x.getD 3 0)) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 8)) fun v2 =>
        PM.popS List.tail ((Nm.l_sc_mk C 12 v w v2).call (fun w1 => PM.pure (SR.norm (w :: w1 :: x))) PM.throw)) PM.throw
  else PM.ev (fun s => ld32 C s.mem (x.getD 3 0)) fun v => PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail ((PF v h (x.getD 4 0) (x.getD 2 0) (0 :: x)).seqS fun x =>
    PM.ev (fun s => ld32 C s.mem (x.getD 5 0 + 4)) fun v =>
      if x.getD 4 0 = 4 then PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail ((PY v h (x.getD 6 0) x).seqS fun x => (Nm.l_sc_mka C (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.norm (x.set 2 w))) PM.throw)
      else if x.getD 4 0 = 7 then PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail ((PY v h (x.getD 6 0) x).seqS fun x =>
        PM.ev (fun s => ld32 C s.mem (x.getD 6 0 + 8)) fun v => PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail ((PB v h (x.getD 7 0 + 1) x).seqS fun x =>
          (Nm.l_sc_mk C 7 (x.getD 2 0) (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.norm (x.set 3 w))) PM.throw))
      else PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail ((PB v h (x.getD 6 0 + 1) x).seqS fun x => (Nm.l_sc_mkb C (x.getD 5 0) (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.norm (x.set 2 w))) PM.throw))

/-- A walk that remembers, behind its first look at the term: `x` is the kind, the term, the binders; `B` makes the new term. -/
noncomputable def mwP (C : Ctx) (B : List W → PM σ SR) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem 68720001024) fun g => PM.ev (fun s => ld64 C s.mem (mslot (mkey (x.getD 1 0) (x.getD 2 0)))) fun v1 =>
    PM.popS (fun vs => vs.tail.tail.tail) ((gmP C (mkey (x.getD 1 0) (x.getD 2 0)) g v1 x).seqS fun x =>
      if 65520 ≤ x.getD 5 0 then PM.throw (nm [69, 114, 114]) 22 else PM.popS List.tail ((B x).seqS (mputP C)))

/-- A walk that keeps its results at the terms: `e` the term, `k` the binders; `B` makes the new term. -/
noncomputable def rwP (C : Ctx) (B : List W → PM σ SR) (e k : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem 68720001024) fun g => PM.ev (fun s => ld64 C s.mem (rslot e + 8)) fun v1 =>
    if v1 = rkey k g then PM.ev (fun s => ld32 C s.mem (rslot e)) fun w => PM.pure (SR.retv w)
    else if 65520 ≤ k then PM.throw (nm [69, 114, 114]) 22 else PM.popS (fun vs => vs.tail.tail.tail) ((B (rkey k g :: rslot e :: x)).seqS (rputP C))

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-- Behind the look-up, `mwP` is its body. -/
theorem mwP_wp (hY : Hyp p X) (hR : Clo R) (hφ : DropOk φ relName) {γ : Nat} {f : Expr → Nat → Expr} (hW : Wkg R γ f) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e k : Nat} {E : Expr} {t : W} (he : g.D e = some E) (hk : k < 2 ^ 32) {B : List W → PM σ SR}
    (hB : k < 65520 → ∀ y z, wp (B [nw γ, y, z, t, nw e, nw k]) (Pt p R φ N g (f E k) [nw γ, y, z, t, nw e, nw k]) X s) : wp (mwP p.C B [t, nw e, nw k]) (retQ (Ans p R φ N g (f E k))) X s := by
  obtain ⟨v1, h1, h2⟩ := gm_wp hY.dm hW hA he hk
  unfold mwP
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ev (hW.ld hY.dm hA).1 (wp_ev h1 (wp_popS (wp_seqS (h2 _ _ _ (fun _ _ h => h) ?_))))
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (hφ.same hA.ffi))) fun c => ?_
  have c : k < 65520 := by have := mt (nw_le (a := 65520) (b := k) (by omega) (by omega)).2 c; omega
  refine wp_popS (wp_seqS ((hB c _ _).imp ?_ fun _ _ _ x => x))
  rintro (l | l | l | w) s' h
  · obtain ⟨_, rfl, g', r, rfl, h3, h4, h5⟩ := h
    exact (mput_wp hY hR hW h4 (h5.D _ _ he) hk h3 _).imp (fun r s' hr => by cases r <;> first | exact hr.elim | exact Ans.up hr h5) fun _ _ _ x => x
  all_goals exact h.elim

/-- Behind the look-up, `rwP` is its body. -/
theorem rwP_wp (hY : Hyp p X) (hR : Clo R) (hφ : DropOk φ relName) {γ : Nat} {f : Expr → Nat → Expr} (hW : Wkg R γ f) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e k : Nat} {E : Expr} {x : List W} (he : g.D e = some E) (hE : 0 < NM.rng E) (hk : k < 2 ^ 32) {B : List W → PM σ SR}
    (hB : k < 65520 → ∀ y z, wp (B (y :: z :: x)) (Pt p R φ N g (f E k) (y :: z :: x)) X s) : wp (rwP p.C B (nw e) (nw k) x) (retQ (Ans p R φ N g (f E k))) X s := by
  obtain ⟨v1, h1, h2⟩ := rm_wp hY.dm hW hA he hE hk
  unfold rwP
  refine wp_ev (hW.ld hY.dm hA).1 (wp_ev h1 (wp_ite (fun c => ?_) fun _ => wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (hφ.same hA.ffi))) fun c => ?_))
  · obtain ⟨w, h3, h4⟩ := h2 c
    exact wp_ev h3 (wp_pure h4)
  have c : k < 65520 := by have := mt (nw_le (a := 65520) (b := k) (by omega) (by omega)).2 c; omega
  refine wp_popS (wp_seqS ((hB c _ _).imp ?_ fun _ _ _ x => x))
  rintro (l | l | l | w) s' h
  · obtain ⟨_, rfl, g', r, rfl, h3, h4, h5⟩ := h
    exact (rput_wp hY hR hW h4 (h5.D _ _ he) hE hk h3 _).imp (fun r s' hr => by cases r <;> first | exact hr.elim | exact Ans.up hr h5) fun _ _ _ x => x
  all_goals exact h.elim

/-- **A part is done rightly**, whatever its range. -/
def PtOk (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (P : W → W → W → List W → PM σ SR) : Prop :=
  ∀ (s : St σ) (g : Gs) (k n : Nat) (E : Expr) (h : W) (x : List W), At p R φ N s g → k ≤ 65520 → g.D n = some E → Bd E k → Hw n E h → wp (P (nw n) h (nw k) x) (Pt p R φ N g (f E k) x) X s

/-- **The walk itself, called on a part** that has to change. -/
def RcOk (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (rc : W → W → PM σ W) : Prop :=
  ∀ (s : St σ) (g : Gs) (k n : Nat) (E : Expr), At p R φ N s g → s.dec.clock < N → k ≤ 65520 → g.D n = some E → Bd E k → k + 1 ≤ NM.rng E → wp (rc (nw n) (nw k)) (Ans p R φ N g (f E k)) X s.dec

/-- A term is made and pushed. -/
theorem mk_push (hR : Clo R) {m : PM σ W} {s : St σ} {g : Gs} {e : Expr} (hA : At p R φ N s g) (h : wp m (Mk p s.dec g e) X s.dec) {l : W → List W} {Q : SR → St σ → Prop} (hk : ∀ w s', Ans p R φ N g e w s' → Q (.norm (l w)) s') :
    wp (m.call (fun w => PM.pure (SR.norm (l w))) PM.throw) Q X s := wp_mk hR hA h fun w s' h => wp_pure (hk w s' h)

theorem igB_wp (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) {Bd : Expr → Nat → Prop} (hD : Dn Bd) {rc : W → W → PM σ W} {PF : W → W → W → W → List W → PM σ SR} {PY PB : W → W → W → List W → PM σ SR}
    (hrc : RcOk p R φ N X f Bd rc) (hPF : ∀ t, PtOk p R φ N X f Bd fun v h k x => PF v h k t x) (hPY : PtOk p R φ N X f Bd PY) (hPB : PtOk p R φ N X f Bd PB) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e k : Nat} {E : Expr} {t : W} (he : g.D e = some E)
    (ht : ld8 p.C s.mem (nw e + 12) = some t) (h1 : t ≠ 1) (hk : k < 65520) (hr : k + 1 ≤ NM.rng E) (hb : Bd E k) (a y : W) :
    wp (igB p.C rc PF PY PB [a, y, t, nw e, nw k]) (Pt p R φ N g (f E k) [a, y, t, nw e, nw k]) X s := by
  have hC := hY.dm
  have ok : ∀ {s' : St σ} {g' : Gs}, At p R φ N s' g' → DropOk s'.ffi relName := fun h => hφ.same h.ffi
  have hk1 : nw k + 1 = nw (k + 1) := by rw [show (1 : W) = nw 1 from rfl, nw_add]
  have ne : ∀ {a b : Nat}, a < 2 ^ 8 → b < 2 ^ 8 → a ≠ b → nw a ≠ nw b := fun h1 h2 h => nw_ne (by omega) (by omega) h
  have pu : ∀ {g1 : Gs} {E1 : Expr} {m : PM σ SR} {x : List W} {K : List W → PM σ SR} {Q : SR → St σ → Prop} {s1 : St σ}, wp m (Pt p R φ N g1 E1 x) X s1 → (∀ w s', Ans p R φ N g1 E1 w s' → wp (K (w :: x)) (popQ List.tail Q) X s') →
      wp (PM.popS List.tail (m.seqS K)) Q X s1 := fun h hk => wp_popS (wp_seqS (h.imp (fun r s' hr => by cases r <;> first | exact hr.elim | (obtain ⟨w, rfl, hr⟩ := hr; exact hk w s' hr)) fun _ _ _ x => x))
  unfold igB
  cases E with
  | fvar | sort | const | lit => simp [NM.rng] at hr
  | bvar i => rw [(hA.inv.rdBvar hC he).1] at ht; exact absurd (Option.some.inj ht).symm h1
  | proj sn i E =>
    obtain ⟨e1, -, a1, b1, r1, r2, r3, d1, d2, d3, -⟩ := hA.inv.rdProj hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    refine wp_pos rfl (wp_ev r2 (wp_callN (Q' := Ans p R φ N g (f E k)) hA.clk (fun hc => hrc s g k b1 E hA hc (by omega) d3 (hD.proj hb) hr) ?_))
    rintro _ s1 - ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, i32, a', b', a1', -, a3', d1', d2', -⟩ := x2.inv.rdProj hC (x3.D _ _ he)
    refine wp_ev a1' (wp_ev a3' (wp_popS (mk_push hR x2 (e := f (.proj sn i E) k) ?_ fun w s' h => ⟨w, rfl, h.up x3⟩)))
    rw [hH.proj, d2']; exact mkProj_wp hY hS x2.dec.inv (ok x2.dec) d1' i32 x1
  | app F Y =>
    obtain ⟨e1, a1, b1, c1, r1, r2, r3, d1, d2, d3, -, -⟩ := hA.inv.rdApp hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2'⟩ := hD.app hb
    obtain ⟨h, q1, q2⟩ := hA.inv.hw hC d1
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_ev q1 (pu (hPF _ s g k a1 F h _ hA (by omega) d1 b1' q2) ?_)))
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', c', -, a2', -, -, d2', -⟩ := x2.inv.rdApp hC (x3.D _ _ he)
    obtain ⟨h', q1', q2'⟩ := x2.inv.hw hC d2'
    refine wp_ev a2' (wp_pos rfl (wp_ev q1' (pu (hPY s1 g1 k b' Y h' _ x2 (by omega) d2' b2' q2') ?_)))
    rintro _ s2 ⟨g2, y', rfl, y1, y2, y3⟩
    exact mk_push hR y2 (e := f (.app F Y) k) (by rw [hH.app]; exact sc_mka_wp hY hS y2.dec.inv (ok y2.dec) (y3.D _ _ x1) y1) fun w s' h => ⟨w, rfl, h.up (x3.trans y3)⟩
  | lam T B =>
    obtain ⟨e1, a1, b1, r1, r2, d1, d2, -, -⟩ := hA.inv.rdLam hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2'⟩ := hD.lam hb
    obtain ⟨h, q1, q2⟩ := hA.inv.hw hC d1
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_ev q1 (pu (hPF _ s g k a1 T h _ hA (by omega) d1 b1' q2) ?_)))
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', -, a2', -, d2', -⟩ := x2.inv.rdLam hC (x3.D _ _ he)
    obtain ⟨h', q1', q2'⟩ := x2.inv.hw hC d2'
    refine wp_ev a2' (wp_neg (ne (by decide) (by decide) (by decide)) (wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev q1' (pu (E1 := f B (k + 1)) (g1 := g1) (x := [nw x, 0, a, y, nw 5, nw e, nw k]) ?_ ?_))))
    · simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hk1]; exact hPB s1 g1 (k + 1) b' B h' _ x2 (by omega) d2' b2' q2'
    rintro _ s2 ⟨g2, y', rfl, y1, y2, y3⟩
    exact mk_push hR y2 (e := f (.lam T B) k) (by rw [hH.lam]; exact mkLam_wp hY hS y2.dec.inv (ok y2.dec) (y3.D _ _ x1) y1) fun w s' h => ⟨w, rfl, h.up (x3.trans y3)⟩
  | forallE T B =>
    obtain ⟨e1, a1, b1, r1, r2, d1, d2, -, -⟩ := hA.inv.rdPi hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2'⟩ := hD.pi hb
    obtain ⟨h, q1, q2⟩ := hA.inv.hw hC d1
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_ev q1 (pu (hPF _ s g k a1 T h _ hA (by omega) d1 b1' q2) ?_)))
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', -, a2', -, d2', -⟩ := x2.inv.rdPi hC (x3.D _ _ he)
    obtain ⟨h', q1', q2'⟩ := x2.inv.hw hC d2'
    refine wp_ev a2' (wp_neg (ne (by decide) (by decide) (by decide)) (wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev q1' (pu (E1 := f B (k + 1)) (g1 := g1) (x := [nw x, 0, a, y, nw 6, nw e, nw k]) ?_ ?_))))
    · simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hk1]; exact hPB s1 g1 (k + 1) b' B h' _ x2 (by omega) d2' b2' q2'
    rintro _ s2 ⟨g2, y', rfl, y1, y2, y3⟩
    exact mk_push hR y2 (e := f (.forallE T B) k) (by rw [hH.pi]; exact mkPi_wp hY hS y2.dec.inv (ok y2.dec) (y3.D _ _ x1) y1) fun w s' h => ⟨w, rfl, h.up (x3.trans y3)⟩
  | letE T V B =>
    obtain ⟨e1, a1, b1, c1, r1, r2, r3, d1, d2, d3, -⟩ := hA.inv.rdLet hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2', b3'⟩ := hD.letE hb
    obtain ⟨h, q1, q2⟩ := hA.inv.hw hC d1
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_ev q1 (pu (hPF _ s g k a1 T h _ hA (by omega) d1 b1' q2) ?_)))
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', c', -, a2', -, -, d2', -⟩ := x2.inv.rdLet hC (x3.D _ _ he)
    obtain ⟨h', q1', q2'⟩ := x2.inv.hw hC d2'
    refine wp_ev a2' (wp_neg (ne (by decide) (by decide) (by decide)) (wp_pos rfl (wp_ev q1' (pu (hPY s1 g1 k b' V h' _ x2 (by omega) d2' b2' q2') ?_))))
    rintro _ s2 ⟨g2, y', rfl, y1, y2, y3⟩
    obtain ⟨-, a'', b'', c'', -, -, a3', -, -, d3', -⟩ := y2.inv.rdLet hC (y3.D _ _ (x3.D _ _ he))
    obtain ⟨h'', q1'', q2''⟩ := y2.inv.hw hC d3'
    refine wp_ev a3' (wp_ev q1'' (pu (E1 := f B (k + 1)) (g1 := g2) (x := [nw y', nw x, 0, a, y, nw 7, nw e, nw k]) ?_ ?_))
    · simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hk1]; exact hPB s2 g2 (k + 1) c'' B h'' _ y2 (by omega) d3' b3' q2''
    rintro _ s3 ⟨g3, z', rfl, z1, z2, z3⟩
    exact mk_push hR z2 (e := f (.letE T V B) k) (by rw [hH.letE]; exact mkLet_wp hY hS z2.dec.inv (ok z2.dec) (z3.D _ _ (y3.D _ _ x1)) (z3.D _ _ y1) z1) fun w s' h => ⟨w, rfl, h.up ((x3.trans y3).trans z3)⟩

/-! ## `sc_ig` and `sc_igf` -/

/-- A loose variable, looked up on the spot. -/
noncomputable def igV (C : Ctx) (v k : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (v)) fun y => PM.ev (fun s => ld64 C s.mem 68720001040) fun n =>
    if y - k < n then PM.ev (fun s => ld64 C s.mem 68720001032) fun q => PM.ev (fun s => ld32 C s.mem (q - (y - k) <<< (2 : Nat))) fun w => PM.pure (SR.norm (w :: x))
    else PM.popS List.tail ((Nm.l_sc_ig C v k).call (fun w => PM.pure (SR.norm ((y - k) :: w :: x))) PM.throw)

noncomputable def igF (C : Ctx) (v h k t : W) (x : List W) : PM σ SR :=
  if k < h >>> (16 : Nat) then PM.ev (fun s => ld8 C s.mem (v + 12)) fun y => if y = 1 then igV C v k x else
    PM.ev (fun s => ld8 C s.mem (v + 12)) fun y => if ((if y = 4 then 1 else 0) &&& if t = 4 then 1 else 0 : W) = 0 then (Nm.l_sc_ig C v k).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw
      else (Nm.l_sc_igf C v k).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw
  else PM.pure (SR.norm (v :: x))

noncomputable def igY (C : Ctx) (v h k : W) (x : List W) : PM σ SR :=
  if k < h >>> (16 : Nat) then PM.ev (fun s => ld8 C s.mem (v + 12)) fun y => if y = 1 then igV C v k x else (Nm.l_sc_ig C v k).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw
  else PM.pure (SR.norm (v :: x))

noncomputable def igU (C : Ctx) (v h k : W) (x : List W) : PM σ SR :=
  if k < h >>> (16 : Nat) then (Nm.l_sc_ig C v k).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw else PM.pure (SR.norm (v :: x))

noncomputable def igP (C : Ctx) (a0 a1 : W) : PM σ W :=
  PM.ev (fun s => ld8 C s.mem (a0 + 12)) fun v => ((if v = 1 then
      PM.ev (fun s => ld32 C s.mem (a0)) fun y => PM.ev (fun s => ld64 C s.mem 68720001040) fun n =>
        if y - a1 < n then PM.ev (fun s => ld64 C s.mem 68720001032) fun q => PM.ev (fun s => ld32 C s.mem (q - (y - a1) <<< (2 : Nat))) fun w => PM.pure (SR.retv w)
        else PM.ev (fun s => ld32 C s.mem (a0)) fun v1 => PM.popS (fun vs => vs.tail.tail) ((Nm.l_sc_mk C 1 (v1 - n) 0 0).call (fun w => PM.pure (SR.retv w)) PM.throw)
    else PM.pure (SR.norm [v, a0, a1])).seqS fun x => rwP C (igB C (Nm.l_sc_ig C) (igF C) (igY C) (igU C)) (x.getD 1 0) (x.getD 2 0) x).retS

noncomputable def igfP (C : Ctx) (a0 a1 : W) : PM σ W :=
  PM.ev (fun s => ld32 C s.mem (a0)) fun v => PM.ev (fun s => ld32 C s.mem (v + 12)) fun h =>
    ((if a1 < h >>> (16 : Nat) then PM.ev (fun s => ld8 C s.mem (v + 12)) fun y => if y = 4 then (Nm.l_sc_igf C v a1).call (fun w => PM.pure (SR.norm [w, a0, a1])) PM.throw
        else (Nm.l_sc_ig C v a1).call (fun w => PM.pure (SR.norm [w, a0, a1])) PM.throw
      else PM.pure (SR.norm [v, a0, a1])).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 4)) fun v => PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail ((igU C v h (x.getD 2 0) x).seqS fun x =>
        (Nm.l_sc_mka C (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw)).retS

theorem Fd_sc_ig {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 103]) [a0, a1] = Nm.l_sc_ig C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_ig h]; rfl
theorem Fd_sc_igf {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 103, 102]) [a0, a1] = Nm.l_sc_igf C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_igf h]; rfl

theorem sc_ig_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Nm.l_sc_ig (σ := σ) C a0 a1 = igP C a0 a1 := by
  have e1 : Nm.l_sc_ig (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ig h _ _).symm
  have e2 : Nm.l_sc_igf (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103, 102]) [x0, x1] := by funext x0 x1; exact (Fd_sc_igf h _ _).symm
  unfold igP igF igY igU igV
  conv => rhs; rw [e1, e2]
  rfl

theorem sc_igf_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Nm.l_sc_igf (σ := σ) C a0 a1 = igfP C a0 a1 := by
  have e1 : Nm.l_sc_ig (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ig h _ _).symm
  have e2 : Nm.l_sc_igf (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103, 102]) [x0, x1] := by funext x0 x1; exact (Fd_sc_igf h _ _).symm
  unfold igfP igU
  conv => rhs; rw [e1, e2]
  rfl

/-- **What a walk that puts terms in finds**: the array and its length. -/
structure Put (R : (W → W) → Gs → Prop) (q0 n : Nat) (v : Nat → Expr) : Prop where
  arr : ∀ m g, R m g → Arr m g.D q0 n v
  p : ∀ m g, R m g → m (nw 68720001032) = nw q0
  k : ∀ m g, R m g → m (nw 68720001040) = nw n

theorem Hw.lt {n : Nat} {E : Expr} {h : W} (hw : Hw n E h) {k : Nat} (hk : k < 2 ^ 32) : nw k < h >>> (16 : Nat) ↔ k + 1 ≤ NM.rng E := by
  rw [hw.r, nw_lt (by omega) (by have := NM.rng_le E; omega)]; omega

section
variable {q0 n : Nat} {v : Nat → Expr}

/-- The term for a loose variable. -/
theorem Put.get (hC : Dm p.C) (hV : Put R q0 n v) {s : St σ} {g : Gs} (hA : At p R φ N s g) {k i : Nat} (h1 : k ≤ i) (h2 : i < k + n) (hi : i < 2 ^ 32) :
    nw i - nw k < nw n ∧ ∃ x, ld64 p.C s.mem 68720001040 = some (nw n) ∧ ld64 p.C s.mem 68720001032 = some (nw q0) ∧ ld32 p.C s.mem (nw q0 - (nw i - nw k) <<< (2 : Nat)) = some (nw x) ∧ g.D x = some (ins v n (.bvar i) k) := by
  have ha := hV.arr _ _ hA.r
  have := ha.lo; have := ha.hi
  obtain ⟨x, h3, h4⟩ := ha.get hC (k := 0) (i := i - k) (by omega) (by omega) (by omega) (by omega)
  rw [nw_sub h1 (by omega), nw_lt (by omega) (by omega)]
  refine ⟨by omega, x, ?_, ?_, h3, by rw [ins_bvar h1 h2]; exact h4⟩
  · rw [← hV.k _ _ hA.r]; exact ld64_nw hC (k := 68720001040) (by decide) (by decide) (by decide)
  · rw [← hV.p _ _ hA.r]; exact ld64_nw hC (k := 68720001032) (by decide) (by decide) (by decide)

/-- What `sc_ig` needs of the function `f` of the walk, on terms with `P`: it puts the terms of the array in. -/
structure IgF (f : Expr → Nat → Expr) (P : Expr → Nat → Prop) (n : Nat) (v : Nat → Expr) : Prop where
  hom : Hom f
  dn : Dn P
  bv : ∀ i k, f (.bvar i) k = ins v n (.bvar i) k
  self : ∀ e k, P e k → e.looseBVarsBounded k = true → f e k = e

/-- **Any term**: the terms of the array go in for the loose variables. -/
theorem sc_ig_wpf {f : Expr → Nat → Expr} {P : Expr → Nat → Prop} (hF : IgF f P n v) (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) (hV : Put R q0 n v) {γ : Nat} (hW : Wkg R γ f) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → k ≤ 65520 → k + 1 ≤ NM.rng E → E.looseBVarsBounded (k + n) = true ∧ P E k →
      wp (Nm.l_sc_ig p.C (nw e) (nw k)) (Ans p R φ N g (f E k)) X s ∧ ((∃ F Y, E = .app F Y) → wp (Nm.l_sc_igf p.C (nw e) (nw k)) (Ans p R φ N g (f E k)) X s) := by
  intro N
  have bdn : Dn fun e k => e.looseBVarsBounded (k + n) = true ∧ P e k := by
    have h1 := bd_dn n; have h2 := hF.dn
    exact ⟨fun h => ⟨⟨(h1.app h.1).1, (h2.app h.2).1⟩, ⟨(h1.app h.1).2, (h2.app h.2).2⟩⟩, fun h => ⟨⟨(h1.lam h.1).1, (h2.lam h.2).1⟩, ⟨(h1.lam h.1).2, (h2.lam h.2).2⟩⟩, fun h => ⟨⟨(h1.pi h.1).1, (h2.pi h.2).1⟩, ⟨(h1.pi h.1).2, (h2.pi h.2).2⟩⟩,
      fun h => ⟨⟨(h1.letE h.1).1, (h2.letE h.2).1⟩, ⟨(h1.letE h.1).2.1, (h2.letE h.2).2.1⟩, ⟨(h1.letE h.1).2.2, (h2.letE h.2).2.2⟩⟩, fun h => ⟨h1.proj h.1, h2.proj h.2⟩⟩
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g k e E hA he hk hr hb
    have hC := hY.dm
    have rc : RcOk p R φ N X f (fun e k => e.looseBVarsBounded (k + n) = true ∧ P e k) (Nm.l_sc_ig p.C) := fun s g k e E h1 h2 h3 h4 h5 h6 =>
      (ih s.dec.clock h2 s.dec g k e E ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h3 h6 h5).1.imp (fun w s' h => h.le (Nat.le_of_lt h2)) fun _ _ _ x => x
    have rcf : ∀ (s : St σ) (g : Gs) (k n' : Nat) (F Y : Expr), At p R φ N s g → s.dec.clock < N → k ≤ 65520 → g.D n' = some (.app F Y) → ((Expr.app F Y).looseBVarsBounded (k + n) = true ∧ P (.app F Y) k) → k + 1 ≤ NM.rng (.app F Y) →
        wp (Nm.l_sc_igf p.C (nw n') (nw k)) (Ans p R φ N g (f (.app F Y) k)) X s.dec := fun s g k e F Y h1 h2 h3 h4 h5 h6 =>
      ((ih s.dec.clock h2 s.dec g k e _ ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h3 h6 h5).2 ⟨F, Y, rfl⟩).imp (fun w s' h => h.le (Nat.le_of_lt h2)) fun _ _ _ x => x
    have psh : ∀ {g : Gs} {E : Expr} {x : List W} (w : W) (s' : St σ), s'.clock ≤ N → Ans p R φ N g E w s' → wp (PM.pure (SR.norm (w :: x))) (Pt p R φ N g E x) X s' := fun w s' _ h => wp_pure ⟨w, rfl, h⟩
    have out : ∀ {s : St σ} {g : Gs} {k n' : Nat} {E : Expr} {h : W} {x : List W}, At p R φ N s g → k ≤ 65520 → g.D n' = some E → Hw n' E h → P E k → ¬ nw k < h >>> (16 : Nat) → wp (PM.pure (SR.norm (nw n' :: x))) (Pt p R φ N g (f E k) x) X s := fun hA hk hE hw hP c =>
      wp_pure ⟨_, rfl, _, _, rfl, by rw [hF.self _ _ hP (bounded_of_rng (by omega) (by have := mt (hw.lt (by omega)).2 c; omega))]; exact hE, hA, Up.refl _⟩
    have tg : ∀ {s : St σ} {g : Gs} {n' : Nat} {E : Expr}, At p R φ N s g → g.D n' = some E → ∃ t, ld8 p.C s.mem (nw n' + 12) = some (nw t) ∧ t < 256 ∧ (t = 1 ↔ ∃ i, E = .bvar i) := fun hA hE => by
      obtain ⟨t, fl, -, h2, -, h3, -, -, h5⟩ := hA.inv.hd hC hE; exact ⟨t, h3, h2, h5⟩
    have pV : ∀ (s : St σ) (g : Gs) (k n' i : Nat) (x : List W), At p R φ N s g → g.D n' = some (.bvar i) → k ≤ i → i < k + n → wp (igV p.C (nw n') (nw k) x) (Pt p R φ N g (f (.bvar i) k) x) X s := fun s g k n' i x hA hE h1 h2 => by
      rw [hF.bv]
      obtain ⟨-, i32, r1⟩ := hA.inv.rdBvar hC hE
      obtain ⟨q1, y, q2, q3, q4, q5⟩ := hV.get hC hA h1 h2 i32
      exact wp_ev r1 (wp_ev q2 (wp_pos q1 (wp_ev q3 (wp_ev q4 (wp_pure ⟨_, rfl, g, y, rfl, q5, hA, Up.refl _⟩)))))
    have bv : ∀ {i k : Nat}, k + 1 ≤ NM.rng (.bvar i) → (Expr.bvar i).looseBVarsBounded (k + n) = true → k ≤ i ∧ i < k + n := fun h1 h2 => by
      simp only [NM.rng] at h1; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h2; omega
    have pU : PtOk p R φ N X f (fun e k => e.looseBVarsBounded (k + n) = true ∧ P e k) (igU p.C) := fun s g k n' E h x hA hk hE hb hw =>
      wp_ite (fun c => wp_callN hA.clk (fun hc => rc s g k n' E hA hc hk hE hb ((hw.lt (by omega)).1 c)) psh) fun c => out hA hk hE hw hb.2 c
    have pY : PtOk p R φ N X f (fun e k => e.looseBVarsBounded (k + n) = true ∧ P e k) (igY p.C) := fun s g k n' E h x hA hk hE hb hw => by
      refine wp_ite (fun c => ?_) fun c => out hA hk hE hw hb.2 c
      have c := (hw.lt (by omega)).1 c
      obtain ⟨t, t1, t2, t3⟩ := tg hA hE
      refine wp_ev t1 (wp_ite (fun c1 => ?_) fun _ => wp_callN hA.clk (fun hc => rc s g k n' E hA hc hk hE hb c) psh)
      obtain ⟨i, rfl⟩ := t3.1 ((nw_iff (b := 1) (by omega) (by omega)).1 c1)
      exact pV s g k n' i x hA hE (bv c hb.1).1 (bv c hb.1).2
    have pF : ∀ t, PtOk p R φ N X f (fun e k => e.looseBVarsBounded (k + n) = true ∧ P e k) fun v h k x => igF p.C v h k t x := fun t s g k n' E h x hA hk hE hb hw => by
      refine wp_ite (fun c => ?_) fun c => out hA hk hE hw hb.2 c
      have c := (hw.lt (by omega)).1 c
      obtain ⟨t', t1, t2, t3⟩ := tg hA hE
      refine wp_ev t1 (wp_ite (fun c1 => ?_) fun _ => wp_ev t1 (wp_ite (fun _ => wp_callN hA.clk (fun hc => rc s g k n' E hA hc hk hE hb c) psh) fun c2 => ?_))
      · obtain ⟨i, rfl⟩ := t3.1 ((nw_iff (b := 1) (by omega) (by omega)).1 c1)
        exact pV s g k n' i x hA hE (bv c hb.1).1 (bv c hb.1).2
      · have c3 : nw t' = 4 := by
          by_cases c4 : nw t' = 4
          · exact c4
          · rw [ite_eq_right c4] at c2; split at c2 <;> exact absurd rfl c2
        obtain ⟨F, Y, rfl⟩ := hA.inv.tag4 hC hE (by rw [t1, c3])
        exact wp_callN hA.clk (fun hc => rcf s g k n' F Y hA hc hk hE hb c) psh
    refine ⟨?_, ?_⟩
    · rw [sc_ig_eq hctx]
      unfold igP
      obtain ⟨t, t1, t2, t3⟩ := tg hA he
      refine wp_ev t1 (wp_retS (wp_seqS (wp_ite (fun c1 => ?_) fun c1 => wp_pure ?_)))
      · obtain ⟨i, rfl⟩ := t3.1 ((nw_iff (b := 1) (by omega) (by omega)).1 c1)
        obtain ⟨h1, h2⟩ := bv hr hb.1
        rw [hF.bv]
        obtain ⟨-, i32, r1⟩ := hA.inv.rdBvar hC he
        obtain ⟨q1, y, q2, q3, q4, q5⟩ := hV.get hC hA h1 h2 i32
        exact wp_ev r1 (wp_ev q2 (wp_pos q1 (wp_ev q3 (wp_ev q4 (wp_pure ⟨g, y, rfl, q5, hA, Up.refl _⟩)))))
      · exact rwP_wp hY hR hφ hW hA he (by omega) (by omega) fun hk' y z => igB_wp hY hS hR hφ hF.hom bdn rc pF pY pU hA he t1 c1 hk' hr hb _ _
    · rintro ⟨F, Y, rfl⟩
      rw [sc_igf_eq hctx]
      unfold igfP
      obtain ⟨-, a1, b1, c1, r1, r2, r3, d1, d2, d3, -, -⟩ := hA.inv.rdApp hC he
      obtain ⟨b1', b2'⟩ := bdn.app hb
      obtain ⟨h, w1, w2⟩ := hA.inv.hw hC d1
      refine wp_ev r1 (wp_ev w1 (wp_retS (wp_seqS ?_)))
      have go : ∀ (w : W) (s1 : St σ), Ans p R φ N g (f F k) w s1 → wp (PM.ev (fun s => ld32 p.C s.mem ([w, nw e, nw k].getD 1 0 + 4)) fun v => PM.ev (fun s => ld32 p.C s.mem (v + 12)) fun h => PM.popS List.tail ((igU p.C v h ([w, nw e, nw k].getD 2 0) [w, nw e, nw k]).seqS fun x =>
          (Nm.l_sc_mka p.C (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw)) (retQ (Ans p R φ N g (f (.app F Y) k))) X s1 := by
        rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
        obtain ⟨-, a', b', c', -, a2', -, -, d2', -⟩ := x2.inv.rdApp hC (x3.D _ _ he)
        obtain ⟨h', w1', w2'⟩ := x2.inv.hw hC d2'
        refine wp_ev a2' (wp_ev w1' (wp_popS (wp_seqS ((pU s1 g1 k b' Y h' [nw x, nw e, nw k] x2 hk d2' b2' w2').imp ?_ fun _ _ _ x => x))))
        rintro (l | l | l | w) s2 h
        · obtain ⟨_, rfl, g2, y', rfl, y1, y2, y3⟩ := h
          exact wp_mk hR y2 (e := f (.app F Y) k) (by rw [hF.hom.app]; exact sc_mka_wp hY hS y2.dec.inv (hφ.same y2.dec.ffi) (y3.D _ _ x1) y1) fun w s' h => wp_pure (h.up (x3.trans y3))
        all_goals exact h.elim
      refine wp_ite (fun c => ?_) fun c => wp_pure (go _ _ ⟨g, a1, rfl, ?_, hA, Up.refl _⟩)
      · have c := (w2.lt (by omega)).1 c
        obtain ⟨t, t1, t2, t3⟩ := tg hA d1
        refine wp_ev t1 (wp_ite (fun c1 => ?_) fun _ => wp_callN hA.clk (fun hc => rc s g k a1 F hA hc hk d1 b1' c) fun w s' _ h => wp_pure (go w s' h))
        obtain ⟨F', Y', rfl⟩ := hA.inv.tag4 hC d1 (by rw [t1, c1])
        exact wp_callN hA.clk (fun hc => rcf s g k a1 F' Y' hA hc hk d1 b1' c) fun w s' _ h => wp_pure (go w s' h)
      · rw [hF.self _ _ b1'.2 (bounded_of_rng (by omega) (by have := mt (w2.lt (by omega)).2 c; omega))]; exact d1

theorem sc_ig_wp2 (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) (hV : Put R q0 n v) {γ : Nat} (hW : Wkg R γ (ins v n)) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → k ≤ 65520 → k + 1 ≤ NM.rng E → E.looseBVarsBounded (k + n) = true →
      wp (Nm.l_sc_ig p.C (nw e) (nw k)) (Ans p R φ N g (ins v n E k)) X s ∧ ((∃ F Y, E = .app F Y) → wp (Nm.l_sc_igf p.C (nw e) (nw k)) (Ans p R φ N g (ins v n E k)) X s) := fun N s g k e E h1 h2 h3 h4 h5 =>
  sc_ig_wpf (P := fun _ _ => True) ⟨ins_hom v n, ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => trivial⟩, fun _ _ => rfl, fun _ _ _ h => ins_self h⟩ hctx hY hS hR hφ hV hW N s g k e E h1 h2 h3 h4 ⟨h5, trivial⟩
end
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_ig_wp2
