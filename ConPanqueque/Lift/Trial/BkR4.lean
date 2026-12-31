import ConPanqueque.Lift.Trial.BkR3
import ConPanqueque.Lift.Trial.BkGr

/-!
# Trial: the block is read, fourth part: the groups

A counting sort of the constructors by member: **`gr_cnt`** (members and counts), **`gr_off`** (where the groups begin), **`gr_put`** (the constructors in their places).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem posW_some {o : Option Nat} (h : posW o ≠ 0) : ∃ j, o = some j ∧ posW o = nw (j + 1) := by
  obtain ⟨j, rfl⟩ := posW_ne h; exact ⟨j, rfl, rfl⟩

theorem nw_succ (a : Nat) : nw a + 1 = nw (a + 1) := (BitVec.ofNat_add ..).symm

/-- A column goes on, and has one more entry. -/
theorem ColF.push {x : Kx V G g0 s} {T o a : W} {j N : Nat} {f : Nat → W} {m' : W → W} (h : ColF C s.mem T o j f) (hT : T = 292058824704 ∨ T = 292059873280 ∨ T = 292066164736) (hj : j < N) (hN : N ≤ 65536) (hN2 : T ≠ 292066164736 → N ≤ 16384)
    (ho : o.toNat < 64 ∧ o.toNat % 4 = 0) (ha : a = T + nw j <<< (6 : Nat) + o) {y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ)} (hy : x.Lt 0 NoW (fun b => b = a) y) (e : ld32 C m' a = some (f j)) : ColF C m' T o (j + 1) f := fun i hi => by
  by_cases c : i = j
  · subst c; subst ha; exact e
  · obtain ⟨a1, a2, a3⟩ := row_num (o := o) (i := i) hT (by omega) (fun q => by have := hN2 q; omega) ho.1
    obtain ⟨b1, -, -⟩ := row_num (o := o) (i := j) hT (by omega) (fun q => by have := hN2 q; omega) ho.1
    refine (hy.hw _ (a2 ho.2) a3 fun q => c ?_).trans (h i (by omega))
    have := congrArg BitVec.toNat (q.trans ha)
    rw [a1, b1] at this; omega

/-- The counts of the first `j` constructors. -/
def BlE.ctW (B : BlE) (j m : Nat) : W := if m < B.tys.length then nw (gpu B.cm j m).length else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **First pass**: every constructor's member, and how many a member has. -/
theorem gr_cnt (x : Kx V G g0 s) {pl : Nat} {B : BlE} (hT : x.Tab pl B) (hM : x.Mem B.names) (hL : x.Ls (s.mem 292057776184) (B.lps.map .param)) {c i0 off p : W} {k : Nat} (hp : x.Wa c (B.tys.length + 1) fun _ => 0) (hkp : k ≤ c.toNat / 8 * 8) (hkt : k ≤ x.top) {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Lt k NoW (Col 292066164736 48 B.cts.length) y → ColF C s'.mem 292066164736 48 B.cts.length (fun j => posW (B.cm j)) → y.Wa c (B.tys.length + 1) (B.ctW B.cts.length) →
      Q (.norm [nw B.cts.length, i0, c, off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 7 0 then 1 else 0)) (fun x => (Nm.l_ind_ctor_member C (x.getD 0 0)).call (fun w =>
        PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292066164736 + x.getD 0 0 <<< (6 : Nat) + 48) w) (PM.popS List.tail
          ((if w = 0 then PM.pure (SR.norm (w :: x)) else PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + (w - 1) <<< (2 : Nat))) fun y =>
            PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + (w - 1) <<< (2 : Nat)) (y + 1)) (PM.pure (SR.norm (w :: x)))).seqS fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))))) PM.throw)
      (0 :: [i0, c, off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length])) Q X s := by
  have hnt := hT.ntl
  have hnc := hT.ncl
  refine wp_count (n := B.cts.length) (by omega) (fun j vs s2 => ∃ z : Kx V G g0 s2, j ≤ B.cts.length ∧ vs = nw j :: [i0, c, off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ x.Lt k NoW (Col 292066164736 48 B.cts.length) z ∧
    ColF C s2.mem 292066164736 48 j (fun j => posW (B.cm j)) ∧ z.Wa c (B.tys.length + 1) (B.ctW j)) (fun r vs s2 ⟨z, h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ (fun vs s2 ⟨z, _, h2, h3, h4, h5⟩ => by subst h2; exact hk s2 z h3 h4 h5)
    (i0 := 0) ⟨x, Nat.zero_le _, rfl, .refl _, fun i hi => absurd hi (Nat.not_lt_zero _), hp.congr fun j _ => by unfold BlE.ctW; split <;> rfl⟩
  rintro j vs s2 hj ⟨z0, -, rfl, z1, z2, z3⟩
  obtain ⟨z, z1, z2, z3⟩ : ∃ z : Kx V G g0 s2.dec, x.Lt k NoW (Col 292066164736 48 B.cts.length) z ∧ ColF C s2.dec.mem 292066164736 48 j (fun j => posW (B.cm j)) ∧ z.Wa c (B.tys.length + 1) (B.ctW j) :=
    ⟨z0.dec, z1.trans (z0.le_dec (k := z0.top)).ltN (Nat.le_trans hkt z1.top), z2, (z0.le_dec (k := z0.top) (Z := NoW)).wa z3 (Nat.le_refl _)⟩
  have zT : z.Tab pl B := z1.tab hT (fun _ q => q.elim) fun b hb => colC_sta hnc hb
  have zM : z.Mem B.names := z1.le.mem hM fun q hq => by
    rcases hq with hq | hq
    · exact hq.elim
    · exact fun h => h.ntb.1 hq
  have zL : z.Ls (s2.mem 292057776184) (B.lps.map .param) := by
    have e : s2.dec.mem 292057776184 = s.mem 292057776184 := z1.cel (by unfold Pst; decide) (by unfold TbA; decide) fun q => q
    rw [show s2.mem 292057776184 = s.mem 292057776184 from e]; exact z1.le.lvs hL
  have kz : k ≤ z.top := Nat.le_trans hkt z1.top
  refine z.call (z.dec.ctorMember ((z.le_dec (k := 0) (Z := NoW)).mem zM noImW) (((z.le_dec (k := z.top) (Z := NoW)).ltN (S := fun _ => False)).tab zT (fun _ q => False.elim q) fun _ q => False.elim q) hj ((z.le_dec (k := 0) (Z := NoW)).lvs zL)) fun w s3 y y1 hw => ?_
  have hw : w = posW (B.cm j) := by
    refine Eq.trans hw ?_
    unfold BlE.cm BlE.ctv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; rfl
  subst hw
  have hcm : ∀ m, B.cm j = some m → m < B.tys.length := fun m h => BlE.cm_lt h
  have w32 : (posW (B.cm j)).toNat < 2 ^ 32 := by
    cases h : B.cm j with
    | none => decide
    | some m => have := hcm m h; unfold posW; rw [nw_toNat (by omega)]; omega
  obtain ⟨b1, b2, b3⟩ := row_num (T := 292066164736) (i := j) (o := 48) (.inr (.inr rfl)) (by omega) (fun q => absurd rfl q) (by decide)
  obtain ⟨m', e1, e2, u, u1, u2⟩ := y.wrow (a := rwC j + 48) (posW (B.cm j)) (b2 (by decide)) b3
  have y2 : ColF C s3.mem 292066164736 48 j (fun j => posW (B.cm j)) := z2.move (y1.ltN (Z := NoW) (S := fun _ => False)) (.inr (.inr rfl)) (by omega) (fun q => absurd rfl q) (by decide) fun _ _ q => q
  have uC : ColF C m' 292066164736 48 (j + 1) (fun j => posW (B.cm j)) := y2.push (.inr (.inr rfl)) hj hnc (fun q => absurd rfl q) (by decide) rfl (u1 0 NoW) (by rw [e2, lo32_of w32])
  have xu : x.Lt k NoW (Col 292066164736 48 B.cts.length) u := (z1.trans y1.ltN kz).trans ((u1 k NoW).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact ⟨j, hj, b1⟩) (Nat.le_refl _)
  have uW : u.Wa c (B.tys.length + 1) (B.ctW j) := (u1 u.top NoW).le.wa (y1.wa z3 (Nat.le_refl _)) (Nat.le_of_eq u2.symm)
  refine wp_upd e1 (wp_popS (wp_seqS (wp_ite (fun w0 => wp_pure (wp_pure ?_)) fun w0 => ?_)))
  · refine ⟨u, hj, by show (nw j + 1) :: _ = _; rw [nw_succ], xu, uC, uW.congr fun m _ => ?_⟩
    unfold BlE.ctW
    split
    · rw [gpu_len_succ, ite_eq_right, Nat.add_zero]
      intro h
      rw [h] at w0
      exact posW_ne0 (by omega) w0
    · rfl
  · obtain ⟨m, hm, em⟩ := posW_some w0
    have hmt := hcm m hm
    rw [em, show nw (m + 1) - 1 = nw m from nw_subI (i := m + 1) (j := 1) (by omega) (by omega)]
    have hl : (gpu B.cm j m).length ≤ j := by unfold gpu; exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)
    refine wp_ev (uW.rd m (by omega)) ?_
    have ev : B.ctW j m + 1 = nw ((gpu B.cm j m).length + 1) := by unfold BlE.ctW; rw [ite_eq_left hmt, nw_succ]
    rw [ev]
    obtain ⟨m2, g1, g2, v, v1, v2, v3⟩ := uW.put (j := m) (by omega) (v := nw ((gpu B.cm j m).length + 1)) (by rw [nw_toNat (by omega)]; omega)
    refine wp_upd g1 (wp_pure (wp_pure ⟨v, hj, by show (nw j + 1) :: _ = _; rw [nw_succ], xu.trans ((v1 NoW).mono hkp fun _ h => h).ltN (Nat.le_refl _), fun i hi => ?_, v3.congr fun i hi => ?_⟩))
    · obtain ⟨-, d2, d3⟩ := row_num (T := 292066164736) (i := i) (o := 48) (.inr (.inr rfl)) (by omega) (fun q => absurd rfl q) (by decide)
      refine (g2 _ (d2 (by decide)) fun q => ?_).trans (uC i hi)
      have e := ad4_toNat (p := c) (i := m) (by have := uW.bf.2.2; have := u.th; omega)
      have := uW.bf.2.2; have := u.th; have := uW.bf.2.1
      rw [q] at d3; unfold TbA at d3; omega
    · unfold BlE.ctW
      by_cases d : i = m
      · subst d; rw [ite_eq_left rfl, ite_eq_left hmt, gpu_len_succ, ite_eq_left hm]
      · rw [ite_eq_right d]
        split
        · rw [gpu_len_succ, ite_eq_right, Nat.add_zero]
          intro h; rw [hm] at h; exact d (Option.some.inj h).symm
        · rfl

/-- The counts of the members from `i` on, the places of those before. -/
def BlE.ofW (B : BlE) (off i m : Nat) : W := if m < B.tys.length then if m < i then nw (off + gpo B.cm B.cts.length m) else nw (gpu B.cm B.cts.length m).length else 0

/-- The two columns of the groups. -/
def GrT (n : Nat) (b : W) : Prop := Col 292058824704 56 n b ∨ Col 292058824704 60 n b

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Second pass**: where every group begins. -/
theorem gr_off (x : Kx V G g0 s) {B : BlE} (hnt : B.tys.length ≤ 16384) (hnc : B.cts.length ≤ 65536) {off : Nat} (hof : off ≤ 134217728) {c p : W} {k : Nat} (hp : x.Wa c (B.tys.length + 1) (B.ctW B.cts.length)) (hkp : k ≤ c.toNat / 8 * 8) (hkt : k ≤ x.top) {j0 : W} {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Lt k NoW (GrT B.tys.length) y → ColF C s'.mem 292058824704 56 B.tys.length (fun m => nw (off + gpo B.cm B.cts.length m)) → ColF C s'.mem 292058824704 60 B.tys.length (fun m => nw (gpu B.cm B.cts.length m).length) →
      y.Wa c (B.tys.length + 1) (B.ofW off B.tys.length) → Q (.norm [nw (off + gpo B.cm B.cts.length B.tys.length), j0, nw B.tys.length, c, nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 2 0 < x1.getD 9 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 + x.getD 2 0 <<< (2 : Nat))) fun v =>
        PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292058824704 + x.getD 2 0 <<< (6 : Nat) + 56) (x.getD 0 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292058824704 + x.getD 2 0 <<< (6 : Nat) + 60) v)
          (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 3 0 + x.getD 2 0 <<< (2 : Nat)) (x.getD 0 0)) (PM.pure (SR.norm ((x.set 0 (x.getD 0 0 + v)).set 2 (x.getD 2 0 + 1)))))))
      [nw off, j0, 0, c, nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) Q X s := by
  refine wp_count (n := B.tys.length) (by omega) (fun i vs s2 => ∃ z : Kx V G g0 s2, i ≤ B.tys.length ∧ vs = [nw (off + gpo B.cm B.cts.length i), j0, nw i, c, nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ x.Lt k NoW (GrT B.tys.length) z ∧
    ColF C s2.mem 292058824704 56 i (fun m => nw (off + gpo B.cm B.cts.length m)) ∧ ColF C s2.mem 292058824704 60 i (fun m => nw (gpu B.cm B.cts.length m).length) ∧ z.Wa c (B.tys.length + 1) (B.ofW off i)) (fun r vs s2 ⟨z, h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_
    (fun vs s2 ⟨z, _, h2, h3, h4, h5, h6⟩ => by subst h2; exact hk s2 z h3 h4 h5 h6)
    (i0 := 0) ⟨x, Nat.zero_le _, rfl, .refl _, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _), hp.congr fun j _ => by unfold BlE.ctW BlE.ofW; rw [ite_eq_right (Nat.not_lt_zero _)]⟩
  rintro i vs s2 hi ⟨z0, -, rfl, z1, z2, z3, z4⟩
  obtain ⟨z, z1, z2, z3, z4⟩ : ∃ z : Kx V G g0 s2.dec, x.Lt k NoW (GrT B.tys.length) z ∧ ColF C s2.dec.mem 292058824704 56 i (fun m => nw (off + gpo B.cm B.cts.length m)) ∧ ColF C s2.dec.mem 292058824704 60 i (fun m => nw (gpu B.cm B.cts.length m).length) ∧ z.Wa c (B.tys.length + 1) (B.ofW off i) :=
    ⟨z0.dec, z1.trans (z0.le_dec (k := z0.top)).ltN (Nat.le_trans hkt z1.top), z2, z3, (z0.le_dec (k := z0.top) (Z := NoW)).wa z4 (Nat.le_refl _)⟩
  have go : ∀ m, gpo B.cm B.cts.length m ≤ B.cts.length := fun m => gpo_le
  have gl : (gpu B.cm B.cts.length i).length ≤ B.cts.length := by unfold gpu; exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)
  have goi := go i
  have ev : B.ofW off i i = nw (gpu B.cm B.cts.length i).length := by unfold BlE.ofW; rw [ite_eq_left hi, ite_eq_right (Nat.lt_irrefl _)]
  refine wp_ev (z4.rd i (by omega)) ?_
  rw [ev]
  have h56 : (56 : W).toNat < 64 ∧ (56 : W).toNat % 4 = 0 := by decide
  have h60 : (60 : W).toNat < 64 ∧ (60 : W).toNat % 4 = 0 := by decide
  have hT0 : (292058824704 : W) = 292058824704 ∨ (292058824704 : W) = 292059873280 ∨ (292058824704 : W) = 292066164736 := .inl rfl
  obtain ⟨b1, b2, b3⟩ := row_num (T := 292058824704) (i := i) (o := 56) hT0 (by omega) (fun _ => by omega) h56.1
  obtain ⟨d1, d2, d3⟩ := row_num (T := 292058824704) (i := i) (o := 60) hT0 (by omega) (fun _ => by omega) h60.1
  obtain ⟨m1, e1, e2, u, u1, u2⟩ := z.wrow (a := rwT i + 56) (nw (off + gpo B.cm B.cts.length i)) (b2 h56.2) b3
  refine wp_upd e1 ?_
  obtain ⟨m2, e3, e4, v, v1, v2⟩ := u.wrow (a := rwT i + 60) (nw (gpu B.cm B.cts.length i).length) (d2 h60.2) d3
  refine wp_upd e3 ?_
  have a56 : (56 : W).toNat = 56 := rfl
  have a60 : (60 : W).toNat = 60 := rfl
  have a0 : (292058824704 : W).toNat = 292058824704 := rfl
  have c1 : ColF C m1 292058824704 56 (i + 1) (fun m => nw (off + gpo B.cm B.cts.length m)) := z2.push hT0 hi (by omega) (fun _ => hnt) h56 rfl (u1 0 NoW) (by rw [e2, lo32_of (by rw [nw_toNat (by omega)]; omega)])
  have c2 : ColF C m1 292058824704 60 i (fun m => nw (gpu B.cm B.cts.length m).length) := z3.move (u1 0 NoW) hT0 (by omega) (fun _ => by omega) h60 fun r hr q => by
    have r1 := (row_num (T := 292058824704) (i := r) (o := 60) hT0 (by omega) (fun _ => by omega) h60.1).1
    have := congrArg BitVec.toNat q
    rw [r1] at this
    have b1 : (rwT i + 56).toNat = _ := b1
    omega
  have c3 : ColF C m2 292058824704 56 (i + 1) (fun m => nw (off + gpo B.cm B.cts.length m)) := c1.move (v1 0 NoW) hT0 (by omega) (fun _ => by omega) h56 fun r hr q => by
    have r1 := (row_num (T := 292058824704) (i := r) (o := 56) hT0 (by omega) (fun _ => by omega) h56.1).1
    have := congrArg BitVec.toNat q
    rw [r1] at this
    have d1 : (rwT i + 60).toNat = _ := d1
    omega
  have c4 : ColF C m2 292058824704 60 (i + 1) (fun m => nw (gpu B.cm B.cts.length m).length) := c2.push hT0 hi (by omega) (fun _ => hnt) h60 rfl (v1 0 NoW) (by rw [e4, lo32_of (by rw [nw_toNat (by omega)]; omega)])
  have xv : x.Lt k NoW (GrT B.tys.length) v := (z1.trans ((u1 k NoW).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact .inl ⟨i, hi, b1⟩) (Nat.le_refl _)).trans ((v1 k NoW).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact .inr ⟨i, hi, d1⟩) (Nat.le_refl _)
  have vW : v.Wa c (B.tys.length + 1) (B.ofW off i) := (v1 v.top NoW).le.wa ((u1 u.top NoW).le.wa z4 (Nat.le_of_eq u2.symm)) (Nat.le_of_eq v2.symm)
  obtain ⟨m3, g1, g2, t, t1, t2, t3⟩ := vW.put (j := i) (by omega) (v := nw (off + gpo B.cm B.cts.length i)) (by rw [nw_toNat (by omega)]; omega)
  have far : ∀ b : W, TbA b → b ≠ ad4 c i := fun b hb q => by
    have e := ad4_toNat (p := c) (i := i) (by have := vW.bf.2.2; have := v.th; omega)
    have := vW.bf.2.2; have := v.th; have := vW.bf.2.1
    rw [q] at hb; unfold TbA at hb; omega
  refine wp_upd g1 (wp_pure ⟨t, hi, ?_, xv.trans ((t1 NoW).mono hkp fun _ h => h).ltN (Nat.le_refl _), fun r hr => ?_, fun r hr => ?_, t3.congr fun r hr => ?_⟩)
  · show [nw (off + gpo B.cm B.cts.length i) + nw (gpu B.cm B.cts.length i).length, j0, nw i + 1, c, nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] = _
    rw [nwA, nw_succ, Nat.add_assoc]; rfl
  · obtain ⟨-, r2, r3⟩ := row_num (T := 292058824704) (i := r) (o := 56) hT0 (by omega) (fun _ => by omega) h56.1
    exact (g2 _ (r2 h56.2) (far _ r3)).trans (c3 r hr)
  · obtain ⟨-, r2, r3⟩ := row_num (T := 292058824704) (i := r) (o := 60) hT0 (by omega) (fun _ => by omega) h60.1
    exact (g2 _ (r2 h60.2) (far _ r3)).trans (c4 r hr)
  · unfold BlE.ofW
    by_cases d : r = i
    · subst d; rw [ite_eq_left rfl, ite_eq_left hi, ite_eq_left (Nat.lt_succ_self _)]
    · rw [ite_eq_right d]
      by_cases d2 : r < B.tys.length
      · rw [ite_eq_left d2, ite_eq_left d2]
        by_cases d3 : r < i
        · rw [ite_eq_left d3, ite_eq_left (by omega)]
        · rw [ite_eq_right d3, ite_eq_right (by omega)]
      · rw [ite_eq_right d2, ite_eq_right d2]

/-- A stretch of the pool. -/
def PolS (lo hi : Nat) (b : W) : Prop := ∃ o, lo ≤ o ∧ o < hi ∧ b.toNat = 292326211584 + 4 * o

/-- The groups of the first `j` constructors are in the pool. -/
def PolG (C : Ctx) (m : W → W) (f : Nat → Option Nat) (nt nc off j : Nat) : Prop := ∀ r, r < nt → ∀ a (h : a < (gpu f j r).length), ld32 C m (plP (off + gpo f nc r + a)) = some (nw (gpu f j r)[a])

/-- The next free place of every group. -/
def BlE.nxW (B : BlE) (off j m : Nat) : W := if m < B.tys.length then nw (off + gpo B.cm B.cts.length m + (gpu B.cm j m).length) else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Third pass**: the constructors are put in their places. -/
theorem gr_put (x : Kx V G g0 s) {B : BlE} (hnt : B.tys.length ≤ 16384) (hnc : B.cts.length ≤ 65536) {off : Nat} (hof : off + B.cts.length ≤ 134217728) (hC : ColF C s.mem 292066164736 48 B.cts.length fun j => posW (B.cm j)) {c p o i0 : W} {k : Nat}
    (hp : x.Wa c (B.tys.length + 1) (B.ofW off B.tys.length)) (hkp : k ≤ c.toNat / 8 * 8) (hkt : k ≤ x.top) {Q : SR → St σ → Prop}
    (hk : ∀ s' (y : Kx V G g0 s'), x.Lt k NoW (PolS off (off + B.cts.length)) y → PolG C s'.mem B.cm B.tys.length B.cts.length off B.cts.length →
      Q (.norm [o, nw B.cts.length, i0, c, nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 8 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (292066164736 + x.getD 1 0 <<< (6 : Nat) + 48)) fun v => PM.popS List.tail
        ((if v = 0 then PM.pure (SR.norm (v :: x)) else PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 + (v - 1) <<< (2 : Nat))) fun v_6 =>
          PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (292326211584 + v_6 <<< (2 : Nat)) (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 3 0 + (v - 1) <<< (2 : Nat)) (v_6 + 1)) (PM.pure (SR.norm (v :: x))))).seqS
          fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1)))))
      [o, 0, i0, c, nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length]) Q X s := by
  refine wp_count (n := B.cts.length) (by omega) (fun j vs s2 => ∃ z : Kx V G g0 s2, j ≤ B.cts.length ∧ vs = [o, nw j, i0, c, nw off, p, nw B.np, nw B.rcs.length, nw B.cts.length, nw B.tys.length] ∧ x.Lt k NoW (PolS off (off + B.cts.length)) z ∧
    PolG C s2.mem B.cm B.tys.length B.cts.length off j ∧ z.Wa c (B.tys.length + 1) (B.nxW off j)) (fun r vs s2 ⟨z, h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ (fun vs s2 ⟨z, _, h2, h3, h4, _⟩ => by subst h2; exact hk s2 z h3 h4)
    (i0 := 0) ⟨x, Nat.zero_le _, rfl, .refl _, fun r _ a h => absurd h (Nat.not_lt_zero _), hp.congr fun j _ => by
      unfold BlE.nxW BlE.ofW
      by_cases d : j < B.tys.length
      · rw [ite_eq_left d, ite_eq_left d, ite_eq_left d]; rfl
      · rw [ite_eq_right d, ite_eq_right d]⟩
  rintro j vs s2 hj ⟨z0, -, rfl, z1, z2, z3⟩
  obtain ⟨z, z1, z2, z3⟩ : ∃ z : Kx V G g0 s2.dec, x.Lt k NoW (PolS off (off + B.cts.length)) z ∧ PolG C s2.dec.mem B.cm B.tys.length B.cts.length off j ∧ z.Wa c (B.tys.length + 1) (B.nxW off j) :=
    ⟨z0.dec, z1.trans (z0.le_dec (k := z0.top)).ltN (Nat.le_trans hkt z1.top), z2, (z0.le_dec (k := z0.top) (Z := NoW)).wa z3 (Nat.le_refl _)⟩
  have hC2 : ColF C s2.dec.mem 292066164736 48 B.cts.length fun j => posW (B.cm j) := hC.move z1 (.inr (.inr rfl)) hnc (fun q => absurd rfl q) (by decide) fun i hi ⟨o, o1, o2, o3⟩ => by
    have := (row_num (T := 292066164736) (i := i) (o := 48) (.inr (.inr rfl)) (by omega) (fun q => absurd rfl q) (by decide)).1
    have a0 : (292066164736 : W).toNat = 292066164736 := rfl
    have a1 : (48 : W).toNat = 48 := rfl
    omega
  refine wp_ev (hC2 j hj) (wp_popS (wp_seqS (wp_ite (fun w0 => wp_pure (wp_pure ?_)) fun w0 => ?_)))
  · have nn : ∀ m, m < B.tys.length → B.cm j ≠ some m := fun m hm h => by
      have w0 : posW (B.cm j) = 0 := w0
      rw [h] at w0; exact posW_ne0 (by omega) w0
    have gs : ∀ m, m < B.tys.length → gpu B.cm (j + 1) m = gpu B.cm j m := fun m hm => by rw [gpu_succ, ite_eq_right (nn m hm), List.append_nil]
    refine ⟨z, hj, by show [o, nw j + 1, _, _, _, _, _, _, _, _] = _; rw [nw_succ], z1, fun r hr a h => ?_, z3.congr fun m _ => ?_⟩
    · have h' : a < (gpu B.cm j r).length := by rw [← gs r hr]; exact h
      rw [z2 r hr a h']; congr 2; exact (List.getElem_of_eq (gs r hr) h).symm
    · unfold BlE.nxW
      split
      · rename_i d; rw [gs m d]
      · rfl
  · obtain ⟨m, hm, em⟩ := posW_some (show posW (B.cm j) ≠ 0 from w0)
    have hmt := BlE.cm_lt hm
    dsimp only
    rw [em, show nw (m + 1) - 1 = nw m from nw_subI (i := m + 1) (j := 1) (by omega) (by omega)]
    have h1 := gpu_lt (f := B.cm) hj hm
    have h2 := gpo_mono (f := B.cm) (n := B.cts.length) (m := m) (m' := m + 1) (Nat.lt_add_one m)
    have h3 := gpo_le (f := B.cm) (n := B.cts.length) (m := m + 1)
    have ev : B.nxW off j m = nw (off + gpo B.cm B.cts.length m + (gpu B.cm j m).length) := ite_eq_left hmt
    refine wp_ev (z3.rd m (by omega)) ?_
    rw [ev]
    generalize hq : off + gpo B.cm B.cts.length m + (gpu B.cm j m).length = q at *
    have pq : (plP q).toNat = 292326211584 + 4 * q := pl_at (by omega)
    obtain ⟨m1, e1, e2, u, u1, u2⟩ := z.wrow (a := plP q) (nw j) (by omega) (by unfold TbA; omega)
    refine wp_upd e1 ?_
    have uW : u.Wa c (B.tys.length + 1) (B.nxW off j) := (u1 u.top NoW).le.wa z3 (Nat.le_of_eq u2.symm)
    rw [nw_succ]
    obtain ⟨m2, g1, g2, v, v1, v2, v3⟩ := uW.put (j := m) (by omega) (v := nw (q + 1)) (by rw [nw_toNat (by omega)]; omega)
    refine wp_upd g1 (wp_pure (wp_pure ⟨v, hj, by show [o, nw j + 1, _, _, _, _, _, _, _, _] = _; rw [nw_succ],
      (z1.trans ((u1 k NoW).mono (Nat.le_refl _) (fun _ h => h) fun b hb => by subst hb; exact ⟨q, by omega, by omega, pq⟩) (Nat.le_refl _)).trans ((v1 NoW).mono hkp fun _ h => h).ltN (Nat.le_refl _), fun r hr a h => ?_, v3.congr fun r _ => ?_⟩))
    · have hrl : (gpu B.cm (j + 1) r).length ≤ (gpu B.cm B.cts.length r).length := gpu_le hj
      have h4 := gpo_mono (f := B.cm) (n := B.cts.length) (m := r) (m' := r + 1) (Nat.lt_add_one r)
      have h5 := gpo_le (f := B.cm) (n := B.cts.length) (m := r + 1)
      have pa : (plP (off + gpo B.cm B.cts.length r + a)).toNat = 292326211584 + 4 * (off + gpo B.cm B.cts.length r + a) := pl_at (by omega)
      have step : ld32 C m2 (plP (off + gpo B.cm B.cts.length r + a)) = ld32 C m1 (plP (off + gpo B.cm B.cts.length r + a)) := g2 _ (by omega) fun q' => by
        have e := ad4_toNat (p := c) (i := m) (by have := uW.bf.2.2; have := u.th; omega)
        have := uW.bf.2.2; have := u.th; have := congrArg BitVec.toNat q'; omega
      refine step.trans ?_
      have old : ∀ h' : a < (gpu B.cm j r).length, off + gpo B.cm B.cts.length r + a ≠ q → ld32 C m1 (plP (off + gpo B.cm B.cts.length r + a)) = some (nw (gpu B.cm (j + 1) r)[a]) := fun h' ne => by
        refine ((u1 0 NoW).hw _ (by omega) (by unfold TbA; omega) fun q' => ne (by have := congrArg BitVec.toNat q'; omega)).trans ((z2 r hr a h').trans ?_)
        congr 2
        exact ((gpu_pre (Nat.le_succ j)).getElem h')
      by_cases d : r = m
      · subst d
        by_cases d2 : a = (gpu B.cm j r).length
        · subst d2
          rw [hq, e2, lo32_of (by rw [nw_toNat (by omega)]; omega)]
          congr 2
          have : gpu B.cm (j + 1) r = gpu B.cm j r ++ [j] := by rw [gpu_succ, ite_eq_left hm]
          rw [List.getElem_of_eq this, List.getElem_append_right (Nat.le_refl _)]; simp
        · have : a < (gpu B.cm j r).length := by rw [gpu_len_succ, ite_eq_left hm] at h; omega
          exact old this (by omega)
      · have h' : a < (gpu B.cm j r).length := by
          rw [gpu_len_succ, ite_eq_right (fun q => d (by rw [hm] at q; exact (Option.some.inj q).symm))] at h; omega
        refine old h' fun q' => gpo_ne (f := B.cm) (n := B.cts.length) d (a := a) (b := (gpu B.cm j m).length) (by omega) h1 (by omega)
    · unfold BlE.nxW
      by_cases d : r = m
      · subst d; rw [ite_eq_left rfl, ite_eq_left hmt, gpu_len_succ, ite_eq_left hm]; congr 1; omega
      · rw [ite_eq_right d]
        split
        · rw [gpu_len_succ, ite_eq_right (fun q => d (by rw [hm] at q; exact (Option.some.inj q).symm)), Nat.add_zero]
        · rfl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.gr_cnt
#print axioms ConPanqueque.Lift.Front.gr_off
#print axioms ConPanqueque.Lift.Front.gr_put
