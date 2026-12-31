import ConPanqueque.Lift.Checker.LnConst
import ConPanqueque.Lift.Checker.LnU64
import ConPanqueque.Lift.Checker.LnGap

/-!
# the line readers of the levels

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

/-- The counter of the levels after the number `i` is taken. -/
def cntL (i : Nat) (m : W → W) : W → W := if nw i = m 68719483152 then upd1 m 68719483152 (nw i + 1) else m

/-- What follows a level's line `l` with the index `i`, `w` the level's id: the parameter set, the table, the next line. -/
def LevK (C : Ctx) (Q : W → St σ → Prop) (X : MlS → W → St σ → Prop) (p : W) (l : List UInt8) (i : Nat) (w : W) (s' : St σ) : Prop :=
  w ≠ 0 → wp (Nm.l_fe_lv_pset C w) (fun _ s3 => ∃ m', st32 C s3.mem (112742891520 + nw i <<< (2 : Nat)) w = some m' ∧ wp (Nd.goLine C (p + nw (l.length + 1))) Q X (St.dec { s3 with mem := cntL i m' })) X s'.dec

/-- The making of the level of the line `l`. -/
def LevM (C : Ctx) (Q : W → St σ → Prop) (X : MlS → W → St σ → Prop) (p : W) (s : St σ) (i : Nat) (r : ConLeche.Frontend.LevelRec) (t a b : W) : Prop :=
  wp (Nm.l_lv_mk C t a b) (fun w s2 => (∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86973087744 → s2.mem q = s.mem q) ∧ ∀ l, LnAt s.mem p l (.level i r) → LevK C Q X p l i w s2) X s.dec

/-- Where the kinds of levels meet. -/
def LevJ (C : Ctx) (Q : W → St σ → Prop) (X : MlS → W → St σ → Prop) (p : W) (s : St σ) (i N : Nat) : SR → St σ → Prop := fun r s2 =>
  ∃ (w w0 : W) (d : Nat) (t : List UInt8) (rc : ConLeche.Frontend.LevelRec), r = .norm [w, w0, nw i, p + nw d, p] ∧ d ≤ N ∧ At (Bt s.mem p) t d ∧ ConLeche.Frontend.lineRecord (t ++ [125]) = some (.level i rc) ∧
    (∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86973087744 → s2.mem q = s.mem q) ∧ ∀ l, LnAt s.mem p l (.level i rc) → LevK C Q X p l i w s2

theorem fe_level_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z + 64 ≤ n) (hp0 : 69793218560 ≤ p.toNat) (hp : p.toNat + n ≤ 86973087744) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0) (T0 : At (Bt s.mem p) [123, 34, 105, 108, 34, 58] 6)
    (hI : ∀ s, X (nm [69, 114, 114]) 1 s) {N : Nat} (hN : s.mem 68719483152 = nw N) (N27 : N ≤ 134217728)
    (hparam : ∀ (s1 : St σ) i a y, s1.ffi = s.ffi → Gap C s.mem s1.mem 68719483152 112742891520 134217728 N i → i ≠ 0 → i < 134217728 → a < (s1.mem 68719483144).toNat → a < 1000000000 → ld32 C s1.mem (114890375168 + nw a <<< (2 : Nat)) = some y → y ≠ 0 → LevM C Q X p s1 i (.param a) 4 y 0)
    (hsucc : ∀ (s1 : St σ) i a y, s1.ffi = s.ffi → Gap C s.mem s1.mem 68719483152 112742891520 134217728 N i → i ≠ 0 → i < 134217728 → a < (s1.mem 68719483152).toNat → ld32 C s1.mem (112742891520 + nw a <<< (2 : Nat)) = some y → (y = 0 → a = 0) → LevM C Q X p s1 i (.succ a) 1 y 0)
    (hmax : ∀ (s1 : St σ) i a b y y2, s1.ffi = s.ffi → Gap C s.mem s1.mem 68719483152 112742891520 134217728 N i → i ≠ 0 → i < 134217728 → a < (s1.mem 68719483152).toNat → b < (s1.mem 68719483152).toNat → ld32 C s1.mem (112742891520 + nw a <<< (2 : Nat)) = some y → (y = 0 → a = 0) → ld32 C s1.mem (112742891520 + nw b <<< (2 : Nat)) = some y2 → (y2 = 0 → b = 0) → LevM C Q X p s1 i (.max a b) 2 y y2)
    (himax : ∀ (s1 : St σ) i a b y y2, s1.ffi = s.ffi → Gap C s.mem s1.mem 68719483152 112742891520 134217728 N i → i ≠ 0 → i < 134217728 → a < (s1.mem 68719483152).toNat → b < (s1.mem 68719483152).toNat → ld32 C s1.mem (112742891520 + nw a <<< (2 : Nat)) = some y → (y = 0 → a = 0) → ld32 C s1.mem (112742891520 + nw b <<< (2 : Nat)) = some y2 → (y2 = 0 → b = 0) → LevM C Q X p s1 i (.imax a b) 3 y y2) :
    wp (Nm.l_fe_level C p) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p + 6 = p + nw 6 := rfl
  dsimp only [Nm.l_fe_level, Nm.s_fe_level]
  lds hq0
  opn
  digs
  refine digT_wp (d := 6) hq0 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := 6) hq0 0 8 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n1 i N1 => ?_
  show wp _ _ _ _
  nrm
  have b1 := N1.n9; have vi := N1.lt
  obtain ⟨Yi, Ii, T1⟩ := T0.num N1 (by omega)
  obtain ⟨d1, hd1⟩ : ∃ x, x = 6 + n1 := ⟨_, rfl⟩
  rw [← hd1] at T1 ⊢
  have hq1 : p + nw d1 = p + nw d1 := rfl
  refine wp_ite (fun _ => wp_throw (hX _)) fun ci => ?_
  have li : i < 134217728 := by rw [BitVec.le_def, nw_toNat (n := i) (by omega)] at ci; exact Nat.not_le.mp ci
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun ci0 => ?_
  have i0 : i ≠ 0 := fun c => ci0 (by rw [c]; rfl)
  refine wp_ev (glb hA s.mem 68719483152 (by decide) (by decide) (by decide)) ?_
  refine wp_seqI (fun vs s1 => vs = [nw i, p + nw d1, p] ∧ s1.ffi = s.ffi ∧ Gap C s.mem s1.mem 68719483152 112742891520 134217728 N i) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun ce => ?_
    · refine wp_call ((fe_newix_wp hA hP hX p (.inr rfl) (T := 112742891520) (lim := 134217728) (by decide) (by decide) hN (by omega) (n := i) (by omega) (s := s.dec) (Q := fun _ s1 => s1.ffi = s.ffi ∧ Gap C s.mem s1.mem 68719483152 112742891520 134217728 N i) fun s1 e g => ⟨e, g⟩).imp (fun _ _ h => wp_pure ⟨rfl, h⟩) fun _ _ _ x => wp_throw x)
    · obtain rfl : i = N := by
        have := Decidable.not_not.mp ce
        rw [hN] at this; exact nw_inj' (by omega) (by omega) this
      exact wp_pure ⟨rfl, rfl, .refl hN⟩
  rintro _ s1 ⟨rfl, f1, gp⟩
  have eB : ∀ k, k < n → Bt s1.mem p k = Bt s.mem p k := fun k hk => Bt_same hp0 hp (fun q q1 q2 => gp.txt (by decide) (by decide) q q1 q2) hk
  have T1 := T1.congr eB (by omega)
  have hB := Bt_lt s1.mem p
  replace hparam := fun (k : St σ) (m : k.mem = s1.mem) (f : k.ffi = s1.ffi) a y => hparam k i a y (f.trans f1) (by rw [m]; exact gp) i0 li
  replace hsucc := fun (k : St σ) (m : k.mem = s1.mem) (f : k.ffi = s1.ffi) a y => hsucc k i a y (f.trans f1) (by rw [m]; exact gp) i0 li
  replace hmax := fun (k : St σ) (m : k.mem = s1.mem) (f : k.ffi = s1.ffi) a b y y2 => hmax k i a b y y2 (f.trans f1) (by rw [m]; exact gp) i0 li
  replace himax := fun (k : St σ) (m : k.mem = s1.mem) (f : k.ffi = s1.ffi) a b y y2 => himax k i a b y y2 (f.trans f1) (by rw [m]; exact gp) i0 li
  clear gp f1 eB T0 hz hN
  rename St σ => s
  nrm
  lds hq1
  opn
  refine wp.imp (Q := LevJ C Q X p s i 64) ?_ ?_ fun _ _ _ x => x
  · refine wp_ite (fun _ => ?_) fun _ => ?_
    · lds hq1
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c3 => ?_
      have T3 : At (Bt s.mem p) _ (d1 + 8) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c3)) [44, 34, 112, 97, 114, 97, 109, 34] (by decide) (by omega)
      lds hq1
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c4 => ?_
      have T4 : At (Bt s.mem p) _ (d1 + 9) := T3.lit (litk hB (hr.win (m := s.mem) (d := d1) hq1 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c4)) [58] (by decide) (by omega)
      lds hq1
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq5 := adq hq1 9 9 rfl
      opn
      digs
      refine digT_wp (d := d1 + 9) hq5 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d1) hq1 8 16 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d1) hq1 16 24 rfl rfl (by omega)) (k := 1) (by decide) (i := 8) (j := 56) rfl rfl)) (by opn; exact bad_call hA hP _) fun n6 a N6 => ?_
      show wp _ _ _ _
      nrm
      have b6 := N6.n9; have va := N6.lt
      obtain ⟨Ya, Ia, T6⟩ := T4.num N6 (by omega)
      obtain ⟨d6, hd6⟩ : ∃ x, x = d1 + 9 + n6 := ⟨_, rfl⟩
      rw [← hd6] at T6 ⊢
      have hq6 : p + nw d6 = p + nw d6 := rfl
      refine wp_ev (glb hA s.mem 68719483144 (by decide) (by decide) (by decide)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c7 => ?_)
      have la : a < (s.mem 68719483144).toNat := by rw [BitVec.le_def, nw_toNat (n := a) (by omega)] at c7; omega
      obtain ⟨ya, ha⟩ := tab_ex hA s.mem 114890375168 (by decide) va
      refine wp_ev ha (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun ya0 => ?_)
      exact wp_call ((hparam s rfl rfl a _ la va ha ya0).imp (fun w s2 ⟨o, h⟩ => wp_pure ⟨w, _, d6, _, _, by first | rfl | (rw [hq6]; rfl), by omega, T6, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_param Ia Ii, o, h⟩) fun _ _ _ x => wp_throw x)
    refine wp_ite (fun c1 => ?_) fun _ => ?_
    · have T8 : At (Bt s.mem p) _ (d1 + 8) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) c1) [44, 34, 115, 117, 99, 99, 34, 58] (by decide) (by omega)
      have hq9 := adq hq1 8 8 rfl
      lds hq9
      opn
      digs
      refine digT_wp (d := d1 + 8) hq9 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := d1 + 8) hq9 0 8 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n10 a N10 => ?_
      show wp _ _ _ _
      nrm
      have b10 := N10.n9; have va := N10.lt
      obtain ⟨Ya, Ia, T10⟩ := T8.num N10 (by omega)
      obtain ⟨d10, hd10⟩ : ∃ x, x = d1 + 8 + n10 := ⟨_, rfl⟩
      rw [← hd10] at T10 ⊢
      have hq10 : p + nw d10 = p + nw d10 := rfl
      refine wp_seqS (lv_of_call hA hP va fun ya la ha ya0 => wp_pure ?_)
      show wp _ _ _ _
      nrm
      exact wp_call ((hsucc s.dec rfl rfl a _ la ha ya0).imp (fun w s2 ⟨o, h⟩ => wp_pure ⟨w, _, d10, _, _, by first | rfl | (rw [hq10]; rfl), by omega, T10, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_succ Ia Ii, o, h⟩) fun _ _ _ x => wp_throw x)
    opn
    refine wp_ite (fun c2 => ?_) fun _ => ?_
    · have T12 : At (Bt s.mem p) _ (d1 + 8) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) c2) [44, 34, 105, 109, 97, 120, 34, 58] (by decide) (by omega)
      have hq13 := adq hq1 8 8 rfl
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      lds hq13
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c14 => ?_
      have T14 : At (Bt s.mem p) _ (d1 + 9) := T12.lit (litk hB (hr.win (m := s.mem) (d := d1 + 8) hq13 0 8 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c14)) [91] (by decide) (by omega)
      lds hq13
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq15 := adq hq13 1 1 rfl
      opn
      digs
      refine digT_wp (d := d1 + 9) hq15 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d1 + 8) hq13 0 8 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d1 + 8) hq13 8 16 rfl rfl (by omega)) (k := 1) (by decide) (i := 8) (j := 56) rfl rfl)) (by opn; exact bad_call hA hP _) fun n16 a N16 => ?_
      show wp _ _ _ _
      nrm
      have b16 := N16.n9; have va := N16.lt
      obtain ⟨Ya, Ia, T16⟩ := T14.num N16 (by omega)
      obtain ⟨d16, hd16⟩ : ∃ x, x = d1 + 9 + n16 := ⟨_, rfl⟩
      rw [← hd16] at T16 ⊢
      have hq16 : p + nw d16 = p + nw d16 := rfl
      lds hq16
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c17 => ?_
      have T17 : At (Bt s.mem p) _ (d16 + 1) := T16.lit (litk hB (hr.win (m := s.mem) (d := d16) hq16 0 8 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c17)) [44] (by decide) (by omega)
      lds hq16
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq18 := adq hq16 1 1 rfl
      opn
      digs
      refine digT_wp (d := d16 + 1) hq18 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d16) hq16 0 8 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d16) hq16 8 16 rfl rfl (by omega)) (k := 1) (by decide) (i := 8) (j := 56) rfl rfl)) (by opn; exact bad_call hA hP _) fun n19 b N19 => ?_
      show wp _ _ _ _
      nrm
      have b19 := N19.n9; have vb := N19.lt
      obtain ⟨Yb, Ib, T19⟩ := T17.num N19 (by omega)
      obtain ⟨d19, hd19⟩ : ∃ x, x = d16 + 1 + n19 := ⟨_, rfl⟩
      rw [← hd19] at T19 ⊢
      have hq19 : p + nw d19 = p + nw d19 := rfl
      refine wp_ev (hr.b hq19 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c20 => ?_)
      have t20 := lit1 (c := 93) 93 rfl (Decidable.not_not.mp c20)
      have T20 : At (Bt s.mem p) _ (d19 + 1) := T19.bytes t20 (by decide) (by omega) rfl
      have hq21 := adq hq19 1 1 rfl
      refine wp_seqS (lv_of_call hA hP va fun ya la ha ya0 => wp_pure ?_)
      show wp _ _ _ _
      nrm
      refine wp_seqS (lv_of_call hA hP vb fun yb lb hb yb0 => wp_pure ?_)
      show wp _ _ _ _
      nrm
      exact wp_call ((himax s.dec.dec rfl rfl a b _ _ la lb ha ya0 hb yb0).imp (fun w s2 ⟨o, h⟩ => wp_pure ⟨w, _, d19 + 1, _, _, by first | rfl | (rw [hq21]; rfl), by omega, T20, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_imax Ia Ib Ii, o, h⟩) fun _ _ _ x => wp_throw x)
    · lds hq1
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c24 => ?_
      have T24 : At (Bt s.mem p) _ (d1 + 7) := T1.lit (litk hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c24)) [44, 34, 109, 97, 120, 34, 58] (by decide) (by omega)
      have hq25 := adq hq1 7 7 rfl
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      lds hq25
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c26 => ?_
      have T26 : At (Bt s.mem p) _ (d1 + 8) := T24.lit (litk hB (hr.win (m := s.mem) (d := d1 + 7) hq25 0 8 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c26)) [91] (by decide) (by omega)
      lds hq25
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq27 := adq hq25 1 1 rfl
      opn
      digs
      refine digT_wp (d := d1 + 8) hq27 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d1 + 7) hq25 0 8 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d1 + 7) hq25 8 16 rfl rfl (by omega)) (k := 1) (by decide) (i := 8) (j := 56) rfl rfl)) (by opn; exact bad_call hA hP _) fun n28 a N28 => ?_
      show wp _ _ _ _
      nrm
      have b28 := N28.n9; have va := N28.lt
      obtain ⟨Ya, Ia, T28⟩ := T26.num N28 (by omega)
      obtain ⟨d28, hd28⟩ : ∃ x, x = d1 + 8 + n28 := ⟨_, rfl⟩
      rw [← hd28] at T28 ⊢
      have hq28 : p + nw d28 = p + nw d28 := rfl
      lds hq28
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c29 => ?_
      have T29 : At (Bt s.mem p) _ (d28 + 1) := T28.lit (litk hB (hr.win (m := s.mem) (d := d28) hq28 0 8 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c29)) [44] (by decide) (by omega)
      lds hq28
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq30 := adq hq28 1 1 rfl
      opn
      digs
      refine digT_wp (d := d28 + 1) hq30 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d28) hq28 0 8 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d28) hq28 8 16 rfl rfl (by omega)) (k := 1) (by decide) (i := 8) (j := 56) rfl rfl)) (by opn; exact bad_call hA hP _) fun n31 b N31 => ?_
      show wp _ _ _ _
      nrm
      have b31 := N31.n9; have vb := N31.lt
      obtain ⟨Yb, Ib, T31⟩ := T29.num N31 (by omega)
      obtain ⟨d31, hd31⟩ : ∃ x, x = d28 + 1 + n31 := ⟨_, rfl⟩
      rw [← hd31] at T31 ⊢
      have hq31 : p + nw d31 = p + nw d31 := rfl
      refine wp_ev (hr.b hq31 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c32 => ?_)
      have t32 := lit1 (c := 93) 93 rfl (Decidable.not_not.mp c32)
      have T32 : At (Bt s.mem p) _ (d31 + 1) := T31.bytes t32 (by decide) (by omega) rfl
      have hq33 := adq hq31 1 1 rfl
      refine wp_seqS (lv_of_call hA hP va fun ya la ha ya0 => wp_pure ?_)
      show wp _ _ _ _
      nrm
      refine wp_seqS (lv_of_call hA hP vb fun yb lb hb yb0 => wp_pure ?_)
      show wp _ _ _ _
      nrm
      exact wp_call ((hmax s.dec.dec rfl rfl a b _ _ la lb ha ya0 hb yb0).imp (fun w s2 ⟨o, h⟩ => wp_pure ⟨w, _, d31 + 1, _, _, by first | rfl | (rw [hq33]; rfl), by omega, T32, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_max Ia Ib Ii, o, h⟩) fun _ _ _ x => wp_throw x)
  · rintro _ s2 ⟨w, w0, d, t, rc, rfl, bd, T, hrc, o2, hk⟩
    have eB : ∀ k, k < n → Bt s2.mem p k = Bt s.mem p k := fun k hk => Bt_same hp0 hp o2 hk
    have hq0 : p + nw d = p + nw d := rfl
    show wp _ _ _ _
    nrm
    refine wp_ev (hr.b hq0 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c3 => ?_)
    have t3 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c3)
    refine wp_ev (hr.b (adq hq0 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c4 => ?_)
    have t4 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c4)
    have T3 := T.bytes (l' := [125]) (.one ((eB _ (by omega)).symm.trans (t3 0 (by decide)))) (by decide) rfl rfl
    have ln := T3.line (e := d + 1) (.one ((eB _ (by omega)).symm.trans (t4 0 (by decide)))) rfl hrc
    refine wp_ite (fun _ => wp_throw (hI _)) fun w0' => ?_
    have h := hk _ ln w0'
    rw [T3.len] at h
    refine wp_seqS ?_
    rw [Nd.Fd_lvps hctx]
    refine wp_call (h.imp (fun _ s3 ⟨m', h1, h2⟩ => ?_) fun _ _ _ x => wp_throw x)
    refine wp_pure ?_
    show wp _ _ _ _
    nrm
    refine wp_upd h1 (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_)
    refine wp_seqI (fun vs s4 => vs = [w, w0, nw i, p + nw d + 2, p] ∧ s4 = { s3 with mem := cntL i m' }) ?_ ?_
    · unfold cntL
      refine wp_ite (fun g => wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, ?_⟩)) fun g => wp_pure ⟨rfl, ?_⟩
      · rw [ite_eq_left g]
      · rw [ite_eq_right g]
    rintro _ _ ⟨rfl, rfl⟩
    nrm
    rw [show p + nw d + 2 = p + nw (d + 1 + 1) from nw_add p d 2]
    exact wp_call (h2.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_level_wp
