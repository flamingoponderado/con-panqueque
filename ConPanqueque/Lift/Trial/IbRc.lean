import ConPanqueque.Lift.Trial.IbCt

/-!
# Trial: a recursor's record

GENERATED steps (mkrc.py).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop}
  {D : RdB} {s' : St σ} {l : List UInt8} {d : Nat} {q : W} {Q : W → St σ → Prop}

/-- The rules from `r0` on are a list of their own. -/
theorem Mid.r0 {T : W} {k : Nat} {f : Nat → W} {ls : List (Nat × List Nat)} (h : Mid C F s Ex J D T k f ⟨ls, 0, [], []⟩ s') : Mid C F s Ex J D T k f ⟨ls, D.nrl, [], []⟩ s' :=
  ⟨h.ib, h.row, h.fr, h.ls, Nat.le_refl _, fun _ hx => absurd hx (Nat.not_lt_zero _), h.pr⟩

/-- A rule that has been written. -/
theorem Mid.rul {T : W} {k r0 : Nat} {f : Nat → W} {ls : List (Nat × List Nat)} {ru : List RuleRec} {x y : W} {r : RuleRec} {pr : List (Nat × W)} (h : Mid C F s Ex J D T k f ⟨ls, r0, ru, pr⟩ s') (hn : D.nrl < 1048576) (he : r0 + ru.length = D.nrl)
    (h0 : (0, x) ∈ pr) (h1 : (1, nw r.nfields) ∈ pr) (h2 : (2, y) ∈ pr) (a0 : NidR C s.mem r.ctor x) (n0 : x ≠ 0) (a1 : r.nfields < 1073741824) (a2 : Ex r.rhs y) : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl + 1, D.rc, D.pl, D.pc⟩ T k f ⟨ls, r0, ru ++ [r], []⟩ s' :=
  h.rule hn he ⟨⟨x, by have := (h.pr _ h0).2; rwa [show ruA D.nrl + nw (4 * (0, x).1) = ruA D.nrl from BitVec.add_zero _] at this, a0, n0⟩, (h.pr _ h1).2, a1, y, (h.pr _ h2).2, a2⟩

theorem decs_snoc_len {rs : List RuleRec} {r : RuleRec} : (rs ++ [r]).length = rs.length + 1 := by rw [List.length_append]; rfl

/-- The rules read so far, as a state of the loop: `tx` is the text of their list. -/
def RulJ (C : Ctx) (F : W → Prop) (p : W) (z : Nat) (s : St σ) (Ex : Nat → W → Prop) (J : List Nat → St σ → Prop) (D : RdB) (f : Nat → W) (ls : List (Nat × List Nat)) (pc : Nat) (l : List UInt8) (tx : List (List UInt8) → List UInt8) (vs : List W) (x : St σ) : Prop :=
  ∃ (U : List (List UInt8)) (rs : List RuleRec) (e : Nat), vs = [nw rs.length, nw D.nrl, 292059873280 + nw D.rcs.length <<< (6 : Nat), nw D.rcs.length, p + nw e] ∧ Decs decodeRule U rs ∧ At (Bt s.mem p) (l ++ tx U) e ∧ e ≤ z ∧
    Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es ++ rs.map (·.rhs), D.nrl + rs.length, D.rc, pc, pc⟩ 292059873280 D.rcs.length f ⟨ls, D.nrl, rs, []⟩ x

theorem wp_rulJ {f : Nat → W} {ls : List (Nat × List Nat)} {pc d0 : Nat} {m : PM σ SR} {c : List W → PM σ SR} {Q : SR → St σ → Prop} {s1 : St σ} (_T : At (Bt s.mem p) l d0) (h : wp m (midQ (RulJ C F p z s Ex J D f ls pc l csv) Q) X s1)
    (hk : ∀ U rs e x, Decs decodeRule U rs → At (Bt s.mem p) (l ++ csv U) e → e ≤ z → Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es ++ rs.map (·.rhs), D.nrl + rs.length, D.rc, pc, pc⟩ 292059873280 D.rcs.length f ⟨ls, D.nrl, rs, []⟩ x →
      wp (c [nw rs.length, nw D.nrl, 292059873280 + nw D.rcs.length <<< (6 : Nat), nw D.rcs.length, p + nw e]) Q X x) : wp (PM.seqS m c) Q X s1 :=
  wp_seqI _ h fun vs x hm => by obtain ⟨U, rs, e, rfl, a1, a2, a3, a4⟩ := hm; exact hk U rs e x a1 a2 a3 a4

set_option maxHeartbeats 0 in
/-- **A recursor's record.** -/
theorem r_rec_wp (K : IbK C X F p n z s Ex J Pw) (h : IbI C F s Ex J D s') (hrc : D.rc = D.nrl) (A : At (Bt s.mem p) l d) (e : q = p + nw d)
    (hQ : ∀ t c e s2 pc nrl, DecT decodeIndRec t c → At (Bt s.mem p) (l ++ t) e → e ≤ z → IbI C F s Ex J ⟨D.cts, D.rcs ++ [c], D.tys, D.es ++ (c.rules.map (·.rhs) ++ [c.cv.type]), nrl, nrl, pc, pc⟩ s2 → Q (p + nw e) s2) : wp (Nm.l_fe_r_rec C q) Q X s' := by
  have hA := K.rc.A
  have hP := K.rc.P
  have hzn := K.rc.zn
  have hB := Bt_lt s.mem p
  have bz0 := A.le_z K.rc.z0
  have nrl := h.nrl
  dsimp only [Nm.l_fe_r_rec, Nm.s_fe_r_rec]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.nr]
  refine wp_ite (fun _ => wp_throw (K.rc.cap _)) fun c0 => ?_
  have hn : D.rcs.length < 16384 := by rw [BitVec.le_def, nw64 (by omega), show (16384 : W).toNat = 16384 from rfl] at c0; exact Nat.not_le.mp c0
  have fr : Fr D 292059873280 D.rcs.length := .rc hn
  obtain ⟨r1, r2, r3, -⟩ := fr.num
  refine wp_zro hA (a := 292059873280 + nw D.rcs.length <<< (6 : Nat)) r1 (by exact Nat.le_trans (by decide) r2) (by exact Nat.le_trans r3 (by decide)) ?_
  refine wp_gn (P := fun x => x.mem = zro s'.mem (rwA 292059873280 D.rcs.length) ∧ x.ffi = s'.ffi) ⟨rfl, rfl⟩ fun s0 h0 => ?_
  have M0 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292059873280 D.rcs.length (fun _ => 0) ⟨[], 0, [], []⟩ s0 := h.new K fr h0.1 h0.2
  have hr := K.rc.rd M0.ib.ff
  have pcl := h.pcl
  have pll := h.pll
  lds e
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (d + 7) := A.lit (litk hB (hr.win (m := s.mem) (d := d) e 0 8 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c1)) [123, 34, 97, 108, 108, 34, 58] (by decide) (by omega)
  have hq2 := adq e 7 7 rfl
  opn
  refine wp_call ((arrR_wp (s' := s0.dec) K (M0.same K rfl rfl) T1 hq2 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s3 U us d3 c3 IU Lus Nus T3 bz3 eq3 es3 pp3 m3 a3
  have M3 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pc, c3⟩ 292059873280 D.rcs.length (fun _ => 0) ⟨[], 0, [], []⟩ s3 := m3
  have hr := K.rc.rd M3.ib.ff
  have hq3 : p + nw d3 = p + nw d3 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s3.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq3]
  try nrm
  try nrm
  refine wp_ev (glb hA s3.mem 132070244352 (by decide) (by decide) (by decide)) ?_
  rw [es3]
  try nrm
  opn
  refine wp_call ((mapR_wp (s' := s3.dec) (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩) K (M3.same K rfl rfl) Lus Nus pp3 M0.ib.pe a3 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro _ s4 fq4 m4
  have M4 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩ 292059873280 D.rcs.length (fun _ => 0) ⟨[(D.pc, us)], 0, [], []⟩ s4 := m4
  have hr := K.rc.rd M4.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  obtain ⟨m5, st5, sq5, sc5, k5⟩ := M4.st K (i := 10) (by decide) (nw D.pc) (nw D.pc) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 40) rfl (lo_nw (by omega))
  refine wp_upd st5 ?_
  refine wp_gn (P := fun x => x.mem = m5 ∧ x.ffi = s4.ffi) ⟨rfl, rfl⟩ fun s5 hs5 => ?_
  have M5 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩ 292059873280 D.rcs.length (setF (fun _ => 0) 10 (nw D.pc)) ⟨[(D.pc, us)], 0, [], []⟩ s5 := k5 s5 hs5.1 hs5.2
  have hr := K.rc.rd M5.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  obtain ⟨m6, st6, sq6, sc6, k6⟩ := M5.st K (i := 11) (by decide) (nw us.length) (nw us.length) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 44) rfl (lo_nw (by omega))
  refine wp_upd st6 ?_
  refine wp_gn (P := fun x => x.mem = m6 ∧ x.ffi = s5.ffi) ⟨rfl, rfl⟩ fun s6 hs6 => ?_
  have M6 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩ 292059873280 D.rcs.length (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) ⟨[(D.pc, us)], 0, [], []⟩ s6 := k6 s6 hs6.1 hs6.2
  have hr := K.rc.rd M6.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  lds hq3
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c7 => ?_
  have T7 : At (Bt s.mem p) _ (d3 + 8) := T3.lit (lit8 hB (hr.win (m := s.mem) (d := d3) hq3 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c7)) [44, 34, 105, 115, 85, 110, 115, 97] (by decide) (by omega)
  lds hq3
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c8 => ?_
  have T8 : At (Bt s.mem p) _ (d3 + 12) := T7.lit (litk hB (hr.win (m := s.mem) (d := d3) hq3 8 16 rfl rfl (by omega)) 4 (by decide) (by decide) (Decidable.not_not.mp c8)) [102, 101, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq9 := adq hq3 12 12 rfl
  opn
  refine wp_call ((booR_wp (s' := s6.dec) K (M6.same K rfl rfl) T8 hq9 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s10 u d10 T10 bz10 eq10 m10
  have M10 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩ 292059873280 D.rcs.length (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) ⟨[(D.pc, us)], 0, [], []⟩ s10 := m10
  have hr := K.rc.rd M10.ib.ff
  have hq10 : p + nw d10 = p + nw d10 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s10.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq10]
  try nrm
  lds hq10
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c11 => ?_
  have T11 : At (Bt s.mem p) _ (d10 + 5) := T10.lit (litk hB (hr.win (m := s.mem) (d := d10) hq10 0 8 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c11)) [44, 34, 107, 34, 58] (by decide) (by omega)
  have hq12 := adq hq10 5 5 rfl
  opn
  refine wp_call ((booR_wp (s' := s10.dec) K (M10.same K rfl rfl) T11 hq12 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s13 kk d13 T13 bz13 eq13 m13
  have M13 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩ 292059873280 D.rcs.length (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) ⟨[(D.pc, us)], 0, [], []⟩ s13 := m13
  have hr := K.rc.rd M13.ib.ff
  have hq13 : p + nw d13 = p + nw d13 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s13.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq13]
  try nrm
  obtain ⟨m14, st14, sq14, sc14, k14⟩ := M13.st K (i := 12) (by decide) (bW kk) (bW kk) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 48) rfl (lo_bW kk)
  refine wp_upd st14 ?_
  refine wp_gn (P := fun x => x.mem = m14 ∧ x.ffi = s13.ffi) ⟨rfl, rfl⟩ fun s14 hs14 => ?_
  have M14 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩ 292059873280 D.rcs.length (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) ⟨[(D.pc, us)], 0, [], []⟩ s14 := k14 s14 hs14.1 hs14.2
  have hr := K.rc.rd M14.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  lds hq13
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c15 => ?_
  have T15 : At (Bt s.mem p) _ (d13 + 8) := T13.lit (lit8 hB (hr.win (m := s.mem) (d := d13) hq13 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c15)) [44, 34, 108, 101, 118, 101, 108, 80] (by decide) (by omega)
  lds hq13
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c16 => ?_
  have T16 : At (Bt s.mem p) _ (d13 + 15) := T15.lit (litk hB (hr.win (m := s.mem) (d := d13) hq13 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c16)) [97, 114, 97, 109, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq17 := adq hq13 15 15 rfl
  opn
  refine wp_call ((arrR_wp (s' := s14.dec) K (M14.same K rfl rfl) T16 hq17 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s18 P ps d18 c18 IP Lps Nps T18 bz18 eq18 es18 pp18 m18 a18
  have M18 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) ⟨[(D.pc, us)], 0, [], []⟩ s18 := m18
  have hr := K.rc.rd M18.ib.ff
  have hq18 : p + nw d18 = p + nw d18 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s18.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq18]
  try nrm
  try nrm
  refine wp_ev (glb hA s18.mem 132070244352 (by decide) (by decide) (by decide)) ?_
  rw [es18]
  try nrm
  opn
  refine wp_call ((mapR_wp (s' := s18.dec) (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩) K (M18.same K rfl rfl) Lps Nps pp18 M14.ib.pe a18 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro _ s19 fq19 m19
  have M19 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s19 := m19
  have hr := K.rc.rd M19.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  have clc3 := M19.ib.pcl
  have cpc3 : c3 ≤ 134217728 := by have := M19.ib.pcl; have : c3 + ps.length ≤ c18 := pp18; have : c18 ≤ 134217728 := M19.ib.pcl; omega
  obtain ⟨m20, st20, sq20, sc20, k20⟩ := M19.st K (i := 6) (by decide) (nw c3) (nw c3) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 24) rfl (lo_nw (by omega))
  refine wp_upd st20 ?_
  refine wp_gn (P := fun x => x.mem = m20 ∧ x.ffi = s19.ffi) ⟨rfl, rfl⟩ fun s20 hs20 => ?_
  have M20 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s20 := k20 s20 hs20.1 hs20.2
  have hr := K.rc.rd M20.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  obtain ⟨m21, st21, sq21, sc21, k21⟩ := M20.st K (i := 7) (by decide) (nw ps.length) (nw ps.length) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 28) rfl (lo_nw (by omega))
  refine wp_upd st21 ?_
  refine wp_gn (P := fun x => x.mem = m21 ∧ x.ffi = s20.ffi) ⟨rfl, rfl⟩ fun s21 hs21 => ?_
  have M21 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s21 := k21 s21 hs21.1 hs21.2
  have hr := K.rc.rd M21.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  lds hq18
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c22 => ?_
  have T22 : At (Bt s.mem p) _ (d18 + 8) := T18.lit (lit8 hB (hr.win (m := s.mem) (d := d18) hq18 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c22)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
  have hq23 := adq hq18 8 8 rfl
  opn
  refine wp_call ((numA_wp (s' := s21.dec) K (M21.same K rfl rfl) T22 hq23 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s24 v Yv d24 Iv lv T24 bz24 eq24 m24
  have M24 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s24 := m24
  have hr := K.rc.rd M24.ib.ff
  have hq24 : p + nw d24 = p + nw d24 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s24.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq24]
  try nrm
  opn
  refine wp_call ((nameR_wp (s' := s24.dec) K (M24.same (s2 := s24.dec) K rfl rfl).ib.ff lv ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro x Rx nx ubx
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_gn (P := fun x => x.mem = s24.mem ∧ x.ffi = s24.ffi) ⟨rfl, rfl⟩ fun s25 hs25 => ?_
  have M25 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s25 := M24.same K hs25.1 hs25.2
  have hr := K.rc.rd M25.ib.ff
  obtain ⟨m26, st26, sq26, sc26, k26⟩ := M25.st K (i := 0) (by decide) x x (292059873280 + nw D.rcs.length <<< (6 : Nat)) (BitVec.add_zero _).symm (Nd.lo32_of (by omega))
  refine wp_upd st26 ?_
  refine wp_gn (P := fun x => x.mem = m26 ∧ x.ffi = s25.ffi) ⟨rfl, rfl⟩ fun s26 hs26 => ?_
  have M26 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s26 := k26 s26 hs26.1 hs26.2
  have hr := K.rc.rd M26.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  lds hq24
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c27 => ?_
  have T27 : At (Bt s.mem p) _ (d24 + 8) := T24.lit (lit8 hB (hr.win (m := s.mem) (d := d24) hq24 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c27)) [44, 34, 110, 117, 109, 73, 110, 100] (by decide) (by omega)
  lds hq24
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c28 => ?_
  have T28 : At (Bt s.mem p) _ (d24 + 14) := T27.lit (litk hB (hr.win (m := s.mem) (d := d24) hq24 8 16 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c28)) [105, 99, 101, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq29 := adq hq24 14 14 rfl
  opn
  refine wp_call ((numR_wp (s' := s26.dec) K (M26.same K rfl rfl) T28 hq29 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s30 ix Yix d30 Iix lix T30 bz30 eq30 m30
  have M30 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s30 := m30
  have hr := K.rc.rd M30.ib.ff
  have hq30 : p + nw d30 = p + nw d30 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s30.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq30]
  try nrm
  obtain ⟨m31, st31, sq31, sc31, k31⟩ := M30.st K (i := 5) (by decide) (nw ix) (nw ix) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 20) rfl (lo_nw (by omega))
  refine wp_upd st31 ?_
  refine wp_gn (P := fun x => x.mem = m31 ∧ x.ffi = s30.ffi) ⟨rfl, rfl⟩ fun s31 hs31 => ?_
  have M31 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s31 := k31 s31 hs31.1 hs31.2
  have hr := K.rc.rd M31.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  lds hq30
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c32 => ?_
  have T32 : At (Bt s.mem p) _ (d30 + 8) := T30.lit (lit8 hB (hr.win (m := s.mem) (d := d30) hq30 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c32)) [44, 34, 110, 117, 109, 77, 105, 110] (by decide) (by omega)
  lds hq30
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c33 => ?_
  have T33 : At (Bt s.mem p) _ (d30 + 13) := T32.lit (litk hB (hr.win (m := s.mem) (d := d30) hq30 8 16 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c33)) [111, 114, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq34 := adq hq30 13 13 rfl
  opn
  refine wp_call ((numR_wp (s' := s31.dec) K (M31.same K rfl rfl) T33 hq34 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s35 mi Ymi d35 Imi lmi T35 bz35 eq35 m35
  have M35 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s35 := m35
  have hr := K.rc.rd M35.ib.ff
  have hq35 : p + nw d35 = p + nw d35 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s35.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq35]
  try nrm
  obtain ⟨m36, st36, sq36, sc36, k36⟩ := M35.st K (i := 4) (by decide) (nw mi) (nw mi) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 16) rfl (lo_nw (by omega))
  refine wp_upd st36 ?_
  refine wp_gn (P := fun x => x.mem = m36 ∧ x.ffi = s35.ffi) ⟨rfl, rfl⟩ fun s36 hs36 => ?_
  have M36 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s36 := k36 s36 hs36.1 hs36.2
  have hr := K.rc.rd M36.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  lds hq35
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c37 => ?_
  have T37 : At (Bt s.mem p) _ (d35 + 8) := T35.lit (lit8 hB (hr.win (m := s.mem) (d := d35) hq35 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c37)) [44, 34, 110, 117, 109, 77, 111, 116] (by decide) (by omega)
  lds hq35
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c38 => ?_
  have T38 : At (Bt s.mem p) _ (d35 + 14) := T37.lit (litk hB (hr.win (m := s.mem) (d := d35) hq35 8 16 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c38)) [105, 118, 101, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq39 := adq hq35 14 14 rfl
  opn
  refine wp_call ((numR_wp (s' := s36.dec) K (M36.same K rfl rfl) T38 hq39 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s40 mo Ymo d40 Imo lmo T40 bz40 eq40 m40
  have M40 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s40 := m40
  have hr := K.rc.rd M40.ib.ff
  have hq40 : p + nw d40 = p + nw d40 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s40.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq40]
  try nrm
  obtain ⟨m41, st41, sq41, sc41, k41⟩ := M40.st K (i := 3) (by decide) (nw mo) (nw mo) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 12) rfl (lo_nw (by omega))
  refine wp_upd st41 ?_
  refine wp_gn (P := fun x => x.mem = m41 ∧ x.ffi = s40.ffi) ⟨rfl, rfl⟩ fun s41 hs41 => ?_
  have M41 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s41 := k41 s41 hs41.1 hs41.2
  have hr := K.rc.rd M41.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  lds hq40
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c42 => ?_
  have T42 : At (Bt s.mem p) _ (d40 + 8) := T40.lit (lit8 hB (hr.win (m := s.mem) (d := d40) hq40 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c42)) [44, 34, 110, 117, 109, 80, 97, 114] (by decide) (by omega)
  lds hq40
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c43 => ?_
  have T43 : At (Bt s.mem p) _ (d40 + 13) := T42.lit (litk hB (hr.win (m := s.mem) (d := d40) hq40 8 16 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c43)) [97, 109, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq44 := adq hq40 13 13 rfl
  opn
  refine wp_call ((numR_wp (s' := s41.dec) K (M41.same K rfl rfl) T43 hq44 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s45 np Ynp d45 Inp lnp T45 bz45 eq45 m45
  have M45 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s45 := m45
  have hr := K.rc.rd M45.ib.ff
  have hq45 : p + nw d45 = p + nw d45 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s45.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq45]
  try nrm
  obtain ⟨m46, st46, sq46, sc46, k46⟩ := M45.st K (i := 2) (by decide) (nw np) (nw np) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 8) rfl (lo_nw (by omega))
  refine wp_upd st46 ?_
  refine wp_gn (P := fun x => x.mem = m46 ∧ x.ffi = s45.ffi) ⟨rfl, rfl⟩ fun s46 hs46 => ?_
  have M46 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], 0, [], []⟩ s46 := k46 s46 hs46.1 hs46.2
  have hr := K.rc.rd M46.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  lds hq45
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c47 => ?_
  have T47 : At (Bt s.mem p) _ (d45 + 8) := T45.lit (lit8 hB (hr.win (m := s.mem) (d := d45) hq45 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c47)) [44, 34, 114, 117, 108, 101, 115, 34] (by decide) (by omega)
  lds hq45
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c48 => ?_
  have T48 : At (Bt s.mem p) _ (d45 + 10) := T47.lit (litk hB (hr.win (m := s.mem) (d := d45) hq45 8 16 rfl rfl (by omega)) 2 (by decide) (by decide) (Decidable.not_not.mp c48)) [58, 91] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq49 := adq hq45 10 10 rfl
  have rcv : s46.mem 292057776152 = nw D.nrl := M46.ib.rl.trans (congrArg nw hrc)
  have nr1 : D.nrl ≤ 1048576 := h.rll
  have MR : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, [], []⟩ s46 := M46.r0
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [rcv]
  refine wp_ev (hr.b hq49 (by omega)) ?_
  refine wp_popS (wp_rulJ (C := C) (X := X) (F := F) (Ex := Ex) (J := J) (z := z) (D := D) (f := (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np))) (ls := [(c3, ps), (D.pc, us)]) (pc := c18) T48 ?_ ?_)
  · refine wp_ite (fun _ => ?_) fun cc => ?_
    · refine wp_while (RulJ C F p z s Ex J D (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) [(c3, ps), (D.pc, us)] c18 _ preU) ?_ ⟨[], [], d45 + 10, by rw [hq49]; rfl, .nil, by rw [preU, List.append_nil]; exact T48, T48.le_z K.rc.z0, by simpa only [List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] using MR⟩
      rintro _ sl ⟨U0, rs, dl, rfl, DR, TL, bzl, ML⟩
      refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
      nrm
      have nr2 : D.nrl + rs.length ≤ 1048576 := ML.ib.rll
      rw [show (nw D.nrl + nw rs.length : W) = nw (D.nrl + rs.length) from by unfold nw; rw [BitVec.ofNat_add]]
      refine wp_ite (fun _ => wp_throw (K.rc.cap _)) fun c1 => ?_
      have lnr : D.nrl + rs.length < 1048576 := by rw [BitVec.le_def, nw64 (by omega), show (1048576 : W).toNat = 1048576 from rfl] at c1; exact Nat.not_le.mp c1
      refine wp_gn (P := fun x => x.mem = sl.mem ∧ x.ffi = sl.ffi) ⟨rfl, rfl⟩ fun sm hsm => ?_
      have MM : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ sm := ML.same K hsm.1 hsm.2
      have hr := K.rc.rd MM.ib.ff
      have hql : p + nw dl = p + nw dl := rfl
      lds hql
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c251 => ?_
      have T251 : At (Bt s.mem p) _ (dl + 8) := TL.lit (lit8 hB (hr.win (m := s.mem) (d := dl) hql 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c251)) [123, 34, 99, 116, 111, 114, 34, 58] (by decide) (by omega)
      have hq252 := adq hql 8 8 rfl
      opn
      refine wp_call ((numA_wp (s' := sm.dec) K (MM.same K rfl rfl) T251 hq252 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s253 cn Ycn d253 Icn lcn T253 bz253 eq253 m253
      have M253 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ s253 := m253
      have hr := K.rc.rd M253.ib.ff
      have hq253 : p + nw d253 = p + nw d253 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s253.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq253]
      try nrm
      opn
      refine wp_call ((nameR_wp (s' := s253.dec) K (M253.same (s2 := s253.dec) K rfl rfl).ib.ff lcn ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro xc Rxc nxc ubxc
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_gn (P := fun x => x.mem = s253.mem ∧ x.ffi = s253.ffi) ⟨rfl, rfl⟩ fun s254 hs254 => ?_
      have M254 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ s254 := M253.same K hs254.1 hs254.2
      have hr := K.rc.rd M254.ib.ff
      obtain ⟨m255, st255, sq255, k255⟩ := M254.stR K (i := 0) (by decide) lnr (by simp) xc xc (292074553344 + nw (D.nrl + rs.length) <<< (4 : Nat)) (BitVec.add_zero _).symm (Nd.lo32_of (by omega))
      refine wp_upd st255 ?_
      refine wp_gn (P := fun x => x.mem = m255 ∧ x.ffi = s254.ffi) ⟨rfl, rfl⟩ fun s255 hs255 => ?_
      have M255 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, [(0, xc)]⟩ s255 := k255 s255 hs255.1 hs255.2
      have hr := K.rc.rd M255.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      lds hq253
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c256 => ?_
      have T256 : At (Bt s.mem p) _ (d253 + 8) := T253.lit (lit8 hB (hr.win (m := s.mem) (d := d253) hq253 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c256)) [44, 34, 110, 102, 105, 101, 108, 100] (by decide) (by omega)
      lds hq253
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c257 => ?_
      have T257 : At (Bt s.mem p) _ (d253 + 11) := T256.lit (litk hB (hr.win (m := s.mem) (d := d253) hq253 8 16 rfl rfl (by omega)) 3 (by decide) (by decide) (Decidable.not_not.mp c257)) [115, 34, 58] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq258 := adq hq253 11 11 rfl
      opn
      refine wp_call ((numR_wp (s' := s255.dec) K (M255.same K rfl rfl) T257 hq258 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s259 nf Ynf d259 Inf lnf T259 bz259 eq259 m259
      have M259 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, [(0, xc)]⟩ s259 := m259
      have hr := K.rc.rd M259.ib.ff
      have hq259 : p + nw d259 = p + nw d259 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s259.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq259]
      try nrm
      obtain ⟨m260, st260, sq260, k260⟩ := M259.stR K (i := 1) (by decide) lnr (by simp) (nw nf) (nw nf) (292074553344 + nw (D.nrl + rs.length) <<< (4 : Nat) + 4) rfl (lo_nw (by omega))
      refine wp_upd st260 ?_
      refine wp_gn (P := fun x => x.mem = m260 ∧ x.ffi = s259.ffi) ⟨rfl, rfl⟩ fun s260 hs260 => ?_
      have M260 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, [(1, (nw nf)), (0, xc)]⟩ s260 := k260 s260 hs260.1 hs260.2
      have hr := K.rc.rd M260.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      lds hq259
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c261 => ?_
      have T261 : At (Bt s.mem p) _ (d259 + 7) := T259.lit (litk hB (hr.win (m := s.mem) (d := d259) hq259 0 8 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c261)) [44, 34, 114, 104, 115, 34, 58] (by decide) (by omega)
      have hq262 := adq hq259 7 7 rfl
      opn
      refine wp_call ((numA_wp (s' := s260.dec) K (M260.same K rfl rfl) T261 hq262 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s263 rh Yrh d263 Irh lrh T263 bz263 eq263 m263
      have M263 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, [(1, (nw nf)), (0, xc)]⟩ s263 := m263
      have hr := K.rc.rd M263.ib.ff
      have hq263 : p + nw d263 = p + nw d263 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s263.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq263]
      try nrm
      opn
      refine wp_call ((Mid.exp (s' := s263.dec) K (M263.same K rfl rfl) lrh ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro yr s264 Xyr ubyr m264 fq264
      have M264 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, ((D.es ++ rs.map (·.rhs)) ++ [rh]), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, [(1, (nw nf)), (0, xc)]⟩ s264 := m264
      have hr := K.rc.rd M264.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      obtain ⟨m265, st265, sq265, k265⟩ := M264.stR K (i := 2) (by decide) lnr (by simp) yr yr (292074553344 + nw (D.nrl + rs.length) <<< (4 : Nat) + 8) rfl (Nd.lo32_of ubyr)
      refine wp_upd st265 ?_
      refine wp_gn (P := fun x => x.mem = m265 ∧ x.ffi = s264.ffi) ⟨rfl, rfl⟩ fun s265 hs265 => ?_
      have M265 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, ((D.es ++ rs.map (·.rhs)) ++ [rh]), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, [(2, yr), (1, (nw nf)), (0, xc)]⟩ s265 := k265 s265 hs265.1 hs265.2
      have hr := K.rc.rd M265.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      obtain ⟨m266, st266, sq266, k266⟩ := M265.stR K (i := 3) (by decide) lnr (by simp) 0 0 (292074553344 + nw (D.nrl + rs.length) <<< (4 : Nat) + 12) rfl (rfl)
      refine wp_upd st266 ?_
      refine wp_gn (P := fun x => x.mem = m266 ∧ x.ffi = s265.ffi) ⟨rfl, rfl⟩ fun s266 hs266 => ?_
      have M266 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, ((D.es ++ rs.map (·.rhs)) ++ [rh]), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, [(3, 0), (2, yr), (1, (nw nf)), (0, xc)]⟩ s266 := k266 s266 hs266.1 hs266.2
      have hr := K.rc.rd M266.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (hr.b hq263 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c267 => ?_)
      have t267 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c267)
      have T267 : At (Bt s.mem p) _ (d263 + 1) := T263.bytes t267 (by decide) (by omega) rfl
      have hq268 := adq hq263 1 1 rfl
      have MF := M266.rul (r := (⟨cn, nf, rh⟩ : RuleRec)) lnr rfl (by simp) (by simp) (by simp) Rxc nxc lnf Xyr
      have MF : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es ++ (rs ++ [(⟨cn, nf, rh⟩ : RuleRec)]).map (·.rhs), D.nrl + (rs ++ [(⟨cn, nf, rh⟩ : RuleRec)]).length, D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs ++ [(⟨cn, nf, rh⟩ : RuleRec)], []⟩ s266 := by
        simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.length_append, List.length_singleton, Nat.add_assoc] using MF
      have TT := T267
      have DT := rule_txt Icn Inf Irh
      have DD := DR.snoc DT
      rw [nw_succ, ← decs_snoc_len (r := (⟨cn, nf, rh⟩ : RuleRec))]
      refine wp_ev (hr.b hq268 (by omega)) (wp_ite (fun c44 => ?_) fun _ => ?_)
      · have t44 := lit1 (c := 44) 44 rfl c44
        have U44 : At (Bt s.mem p) _ (d263 + 1 + 1) := TT.bytes t44 (by decide) rfl rfl
        refine wp_pure ⟨_, _, d263 + 1 + 1, by rw [adq hq268 1 1 rfl]; rfl, DD, ?_, U44.le_z K.rc.z0, MF⟩
        rw [preU_snoc, csv_snoc]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using U44
      · refine wp_pure ⟨_, _, d263 + 1, by rw [hq268]; rfl, DD, ?_, TT.le_z K.rc.z0, MF⟩
        rw [csv_snoc]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using TT
    · exact wp_pure ⟨[], [], d45 + 10, by rw [hq49]; rfl, .nil, by rw [csv, List.append_nil]; exact T48, T48.le_z K.rc.z0, by simpa only [List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] using MR⟩
  · intro RU rs d51 s51 DR T51 bz51 m51
    have M51 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), D.rc, c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ s51 := m51
    have hr := K.rc.rd M51.ib.ff
    have hq51 : p + nw d51 = p + nw d51 := rfl
    nrm
    have nr3 : D.nrl + rs.length ≤ 1048576 := M51.ib.rll
    rw [show (nw D.nrl + nw rs.length : W) = nw (D.nrl + rs.length) from by unfold nw; rw [BitVec.ofNat_add]]
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
    refine wp_gn (P := fun x => x.mem = upd1 s51.mem 292057776152 (nw (D.nrl + rs.length)) ∧ x.ffi = s51.ffi) ⟨rfl, rfl⟩ fun s52 hs52 => ?_
    have M52 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), (D.nrl + rs.length), c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ s52 := M51.rcell K hs52.1 hs52.2
    have hr := K.rc.rd M52.ib.ff
    obtain ⟨m53, st53, sq53, sc53, k53⟩ := M52.st K (i := 8) (by decide) (nw D.nrl) (nw D.nrl) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 32) rfl (lo_nw (by omega))
    refine wp_upd st53 ?_
    refine wp_gn (P := fun x => x.mem = m53 ∧ x.ffi = s52.ffi) ⟨rfl, rfl⟩ fun s53 hs53 => ?_
    have M53 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), (D.nrl + rs.length), c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) 8 (nw D.nrl)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ s53 := k53 s53 hs53.1 hs53.2
    have hr := K.rc.rd M53.ib.ff
    try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
    obtain ⟨m54, st54, sq54, sc54, k54⟩ := M53.st K (i := 9) (by decide) (nw rs.length) (nw rs.length) (292059873280 + nw D.rcs.length <<< (6 : Nat) + 36) rfl (lo_nw (by omega))
    refine wp_upd st54 ?_
    refine wp_gn (P := fun x => x.mem = m54 ∧ x.ffi = s53.ffi) ⟨rfl, rfl⟩ fun s54 hs54 => ?_
    have M54 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), (D.nrl + rs.length), c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) 8 (nw D.nrl)) 9 (nw rs.length)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ s54 := k54 s54 hs54.1 hs54.2
    have hr := K.rc.rd M54.ib.ff
    try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
    lds hq51
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c55 => ?_
    have T55 : At (Bt s.mem p) _ (d51 + 8) := T51.lit (lit8 hB (hr.win (m := s.mem) (d := d51) hq51 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c55)) [93, 44, 34, 116, 121, 112, 101, 34] (by decide) (by omega)
    lds hq51
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c56 => ?_
    have T56 : At (Bt s.mem p) _ (d51 + 9) := T55.lit (litk hB (hr.win (m := s.mem) (d := d51) hq51 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c56)) [58] (by decide) (by omega)
    refine wp_pure ?_
    show wp _ _ _ _
    nrm
    have hq57 := adq hq51 9 9 rfl
    opn
    refine wp_call ((numA_wp (s' := s54.dec) K (M54.same K rfl rfl) T56 hq57 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
    intro s58 t Yt d58 It lt T58 bz58 eq58 m58
    have M58 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ rs.map (·.rhs)), (D.nrl + rs.length), (D.nrl + rs.length), c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) 8 (nw D.nrl)) 9 (nw rs.length)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ s58 := m58
    have hr := K.rc.rd M58.ib.ff
    have hq58 : p + nw d58 = p + nw d58 := rfl
    try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
    refine wp_ev (glb hA s58.mem 68719483392 (by decide) (by decide) (by decide)) ?_
    rw [eq58]
    try nrm
    opn
    refine wp_call ((Mid.exp (s' := s58.dec) K (M58.same K rfl rfl) lt ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
    intro y s59 Xy uby m59 fq59
    have M59 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, ((D.es ++ rs.map (·.rhs)) ++ [t]), (D.nrl + rs.length), (D.nrl + rs.length), c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) 8 (nw D.nrl)) 9 (nw rs.length)) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ s59 := m59
    have hr := K.rc.rd M59.ib.ff
    try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
    obtain ⟨m60, st60, sq60, sc60, k60⟩ := M59.st K (i := 1) (by decide) y y (292059873280 + nw D.rcs.length <<< (6 : Nat) + 4) rfl (Nd.lo32_of uby)
    refine wp_upd st60 ?_
    refine wp_gn (P := fun x => x.mem = m60 ∧ x.ffi = s59.ffi) ⟨rfl, rfl⟩ fun s60 hs60 => ?_
    have M60 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, ((D.es ++ rs.map (·.rhs)) ++ [t]), (D.nrl + rs.length), (D.nrl + rs.length), c18, c18⟩ 292059873280 D.rcs.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 10 (nw D.pc)) 11 (nw us.length)) 12 (bW kk)) 6 (nw c3)) 7 (nw ps.length)) 0 x) 5 (nw ix)) 4 (nw mi)) 3 (nw mo)) 2 (nw np)) 8 (nw D.nrl)) 9 (nw rs.length)) 1 y) ⟨[(c3, ps), (D.pc, us)], D.nrl, rs, []⟩ s60 := k60 s60 hs60.1 hs60.2
    have hr := K.rc.rd M60.ib.ff
    try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
    refine wp_ev (hr.b hq58 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c61 => ?_)
    have t61 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c61)
    have T61 : At (Bt s.mem p) _ (d58 + 1) := T58.bytes t61 (by decide) (by omega) rfl
    have hq62 := adq hq58 1 1 rfl
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
    rw [hq62]
    have MZ := M60.addR (c := ⟨⟨v, ps, t⟩, u, kk, ix, mi, mo, np, rs, us⟩) (o := c3) (a := D.pc) K hn ⟨Rx, nx, Xy, rfl, lnp, rfl, lmo, rfl, lmi, rfl, lix, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp) (by simp) rfl (s2 := ⟨upd1 s60.mem 292057776144 (nw D.rcs.length + 1), s60.clock, s60.ffi⟩) rfl rfl
    refine hQ _ ⟨⟨v, ps, t⟩, u, kk, ix, mi, mo, np, rs, us⟩ _ _ c18 (D.nrl + rs.length) (recr_txt IU u kk IP Iv Iix Imi Imo Inp DR It) (by simpa only [arrT, List.append_assoc, List.cons_append, List.nil_append] using T61) (T61.le_z K.rc.z0) ?_
    simpa only [List.append_assoc] using MZ
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.r_rec_wp
