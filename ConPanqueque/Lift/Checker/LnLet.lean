import ConPanqueque.Lift.Checker.LnBv

/-!
# the line readers of the let and projection lines

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

theorem Fd_letn {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 108, 101, 116, 110]) [a0, a1, a2, a3, a4] = Nm.l_fe_letn C a0 a1 a2 a3 a4 := by
  unfold Fd; rw [Nm.F_fe_letn h]; rfl

/-- The text of a truth value. -/
def ndT : Bool → List UInt8
  | false => [102, 97, 108, 115, 101]
  | true => [116, 114, 117, 101]

theorem rec_let {I B' N T' V : List UInt8} {i b n t v : Nat} (nd : Bool) (hB : IntText B' b) (hN : IntText N n) (hT : IntText T' t) (hV : IntText V v) (hI : IntText I i) :
    ConLeche.Frontend.lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 108, 101, 116, 69, 34, 58, 123, 34, 98, 111, 100, 121, 34, 58] ++ B' ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 110, 111, 110, 100, 101, 112, 34, 58] ++ ndT nd ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T' ++ [44, 34, 118, 97, 108, 117, 101, 34, 58] ++ V ++ [125, 125]) = some (.expr i (.letE n t v b nd)) := by
  cases nd
  · simpa only [ndT, List.append_assoc, List.cons_append, List.nil_append] using rec_let_false hB hN hT hV hI
  · simpa only [ndT, List.append_assoc, List.cons_append, List.nil_append] using rec_let_true hB hN hT hV hI

theorem wp_nd {B : Nat → Nat} {p : W} {l : List UInt8} {d : Nat} (_ : At B l d) (L : W → List W) {m : PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ}
    (h : wp m (fun r s' => s' = s ∧ ∃ (nd : Bool) (q : W) (e : Nat), r = .norm (L q) ∧ q = p + nw e ∧ e ≤ d + 5 ∧ At B (l ++ ndT nd) e) X s)
    (hk : ∀ nd q e, q = p + nw e → e ≤ d + 5 → At B (l ++ ndT nd) e → Q (.norm (L q)) s) : wp m Q X s :=
  h.imp (fun _ _ ⟨e1, nd, q, e, e2, h1, h2, h3⟩ => by subst e1 e2; exact hk nd q e h1 h2 h3) fun _ _ _ x => x

theorem fe_let_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z < n) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0) {d0 i : Nat} {Yi : List UInt8} (Ii : IntText Yi i) (vi : i < 1000000000) (hd0 : d0 ≤ 20) (T0 : At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d0) (hie : Fre C s.mem i)
    (hK : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → ∀ (l : List UInt8) (nd : Bool) (b x t v : Nat) (yt yv yb : W), LnAt s.mem p l (.expr i (.letE x t v b nd)) → (yb ≠ 0 ∧ b < 1000000000) → (yt ≠ 0 ∧ t < 1000000000) → (yv ≠ 0 ∧ v < 1000000000) → ld32 C s.mem (108447924224 + nw t <<< (2 : Nat)) = some yt → ld32 C s.mem (108447924224 + nw v <<< (2 : Nat)) = some yv → ld32 C s.mem (108447924224 + nw b <<< (2 : Nat)) = some yb → wp (Nm.l_fe_letn C (p + nw (l.length + 1)) (nw i) yt yv yb) Q X s') :
    wp (Nm.l_fe_let C p (p + nw d0) (nw i)) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p + nw d0 = p + nw d0 := rfl
  dsimp only [Nm.l_fe_let, Nm.s_fe_let]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (d0 + 8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := d0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [44, 34, 108, 101, 116, 69, 34, 58] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (d0 + 16) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := d0) hq0 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c2)) [123, 34, 98, 111, 100, 121, 34, 58] (by decide) (by omega)
  lds hq0
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq3 := adq hq0 16 16 rfl
  opn
  digs
  refine digT_wp (d := d0 + 16) hq3 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := d0) hq0 16 24 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n4 b N4 => ?_
  show wp _ _ _ _
  nrm
  have b4 := N4.n9; have vb := N4.lt
  obtain ⟨Yb, Ib, T4⟩ := T2.num N4 (by omega)
  obtain ⟨d4, hd4⟩ : ∃ x, x = d0 + 16 + n4 := ⟨_, rfl⟩
  rw [← hd4] at T4 ⊢
  have hq4 : p + nw d4 = p + nw d4 := rfl
  lds hq4
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c5 => ?_
  have T5 : At (Bt s.mem p) _ (d4 + 8) := T4.lit (lit8 hB (hr.win (m := s.mem) (d := d4) hq4 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c5)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
  have hq6 := adq hq4 8 8 rfl
  refine wp_ev (hr.b hq6 (by omega)) ?_
  opn
  refine skip_wp hr hz hzn (T5.le_z hz) hq6 [nw b, p, 0, nw i] 2 (by simp only [List.length_cons, List.length_nil]; decide) (by opn; exact bad_call hA hP _) (fun _ _ => bad_call hA hP _) fun s7 n7 x Yx m7 f7 b7 l7 Ix t7 => ?_
  obtain ⟨_, clk7, _⟩ := s7
  dsimp only at m7 f7
  subst m7 f7
  show wp _ _ _ _
  nrm
  have T7 := T5.bytes t7 (int_ok Ix) (by omega) l7
  obtain ⟨d7, hd7⟩ : ∃ x, x = d4 + 8 + n7 := ⟨_, rfl⟩
  rw [← hd7] at T7 ⊢
  have hq7 : p + nw d7 = p + nw d7 := rfl
  lds hq7
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c8 => ?_
  have T8 : At (Bt s.mem p) _ (d7 + 8) := T7.lit (lit8 hB (hr.win (m := s.mem) (d := d7) hq7 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c8)) [44, 34, 110, 111, 110, 100, 101, 112] (by decide) (by omega)
  lds hq7
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c9 => ?_
  have T9 : At (Bt s.mem p) _ (d7 + 10) := T8.lit (litk hB (hr.win (m := s.mem) (d := d7) hq7 8 16 rfl rfl (by omega)) 2 (by decide) (by decide) (Decidable.not_not.mp c9)) [34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq10 := adq hq7 10 10 rfl
  refine wp_ev (hr.b hq10 (by omega)) ?_
  opn
  refine wp_nd (p := p) T9 (fun q => [nw b, p, q, nw i]) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun _ => ?_
    · lds hq10
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c11 => ?_
      have T11 : At (Bt s.mem p) _ (d7 + 15) := T9.lit (litk hB (hr.win (m := s.mem) (d := d7 + 10) hq10 0 8 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c11)) [102, 97, 108, 115, 101] (by decide) (by omega)
      have hq12 := adq hq10 5 5 rfl
      exact wp_pure ⟨rfl, false, _, _, rfl, hq12, by omega, T11⟩
    · lds hq10
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c13 => ?_
      have T13 : At (Bt s.mem p) _ (d7 + 14) := T9.lit (litk hB (hr.win (m := s.mem) (d := d7 + 10) hq10 0 8 rfl rfl (by omega)) 4 (by decide) (by decide) (Decidable.not_not.mp c13)) [116, 114, 117, 101] (by decide) (by omega)
      have hq14 := adq hq10 4 4 rfl
      exact wp_pure ⟨rfl, true, _, _, rfl, hq14, by omega, T13⟩
  intro nd q15 d15 hq15 b15 T15
  show wp _ _ _ _
  nrm
  lds hq15
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c16 => ?_
  have T16 : At (Bt s.mem p) _ (d15 + 8) := T15.lit (lit8 hB (hr.win (m := s.mem) (d := d15) hq15 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c16)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
  lds hq15
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq17 := adq hq15 8 8 rfl
  opn
  digs
  refine digT_wp (d := d15 + 8) hq17 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := d15) hq15 8 16 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n18 t N18 => ?_
  show wp _ _ _ _
  nrm
  have b18 := N18.n9; have vt := N18.lt
  obtain ⟨Yt, It, T18⟩ := T16.num N18 (by omega)
  obtain ⟨d18, hd18⟩ : ∃ x, x = d15 + 8 + n18 := ⟨_, rfl⟩
  rw [← hd18] at T18 ⊢
  have hq18 : p + nw d18 = p + nw d18 := rfl
  lds hq18
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c19 => ?_
  have T19 : At (Bt s.mem p) _ (d18 + 8) := T18.lit (lit8 hB (hr.win (m := s.mem) (d := d18) hq18 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c19)) [44, 34, 118, 97, 108, 117, 101, 34] (by decide) (by omega)
  lds hq18
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c20 => ?_
  have T20 : At (Bt s.mem p) _ (d18 + 9) := T19.lit (litk hB (hr.win (m := s.mem) (d := d18) hq18 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c20)) [58] (by decide) (by omega)
  lds hq18
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq21 := adq hq18 9 9 rfl
  opn
  digs
  refine digT_wp (d := d18 + 9) hq21 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d18) hq18 8 16 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d18) hq18 16 24 rfl rfl (by omega)) (k := 1) (by decide) (i := 8) (j := 56) rfl rfl)) (by opn; exact bad_call hA hP _) fun n22 v N22 => ?_
  show wp _ _ _ _
  nrm
  have b22 := N22.n9; have vv := N22.lt
  obtain ⟨Yv, Iv, T22⟩ := T20.num N22 (by omega)
  obtain ⟨d22, hd22⟩ : ∃ x, x = d18 + 9 + n22 := ⟨_, rfl⟩
  rw [← hd22] at T22 ⊢
  have hq22 : p + nw d22 = p + nw d22 := rfl
  refine wp_ev (hr.b hq22 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c23 => ?_)
  have t23 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c23)
  have T23 : At (Bt s.mem p) _ (d22 + 1) := T22.bytes t23 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq22 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c24 => ?_)
  have t24 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c24)
  have T24 : At (Bt s.mem p) _ (d22 + 2) := T23.bytes t24 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq22 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c25 => ?_)
  have t25 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c25)
  have hq26 := adq hq22 3 3 rfl
  obtain ⟨yb, hb⟩ := tab_ex hA s.mem 108447924224 (by decide) vb
  refine wp_ev hb (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c27 => ?_)
  have lb : yb ≠ 0 := c27
  obtain ⟨yt, ht⟩ := tab_ex hA s.mem 108447924224 (by decide) vt
  refine wp_ev ht (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c28 => ?_)
  have lt : yt ≠ 0 := c28
  obtain ⟨yv, hv⟩ := tab_ex hA s.mem 108447924224 (by decide) vv
  refine wp_ev hv (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c29 => ?_)
  have lv : yv ≠ 0 := c29
  have ln : LnAt s.mem p _ _ := T24.line t25 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_let nd Ib Ix It Iv Ii)
  have h := hK (St.dec ⟨s.mem, clk7, s.ffi⟩) rfl rfl _ nd b x t v _ _ _ ln ⟨lb, vb⟩ ⟨lt, vt⟩ ⟨lv, vv⟩ ht hv hb
  rw [T24.len] at h
  rw [Fd_letn hctx, hq26]
  exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

theorem fe_proj_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z < n) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0) {d0 i : Nat} {Yi : List UInt8} (Ii : IntText Yi i) (vi : i < 1000000000) (hd0 : d0 ≤ 20) (T0 : At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d0) (hie : Fre C s.mem i)
    (hK : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → ∀ (l : List UInt8) (k x n : Nat) (yn yx : W), LnAt s.mem p l (.expr i (.proj n k x)) → k < 1000000000 → (yx ≠ 0 ∧ x < 1000000000) → n < (s.mem 68719483144).toNat → yn ≠ 0 → ld32 C s.mem (114890375168 + nw n <<< (2 : Nat)) = some yn → ld32 C s.mem (108447924224 + nw x <<< (2 : Nat)) = some yx → wp (Nm.l_fe_misc C (p + nw (l.length + 1)) (nw i) 12 yn yx (nw k)) Q X s') :
    wp (Nm.l_fe_proj C p (p + nw d0) (nw i)) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p + nw d0 = p + nw d0 := rfl
  dsimp only [Nm.l_fe_proj, Nm.s_fe_proj]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (d0 + 8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := d0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [44, 34, 112, 114, 111, 106, 34, 58] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (d0 + 15) := T1.lit (litk hB (hr.win (m := s.mem) (d := d0) hq0 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c2)) [123, 34, 105, 100, 120, 34, 58] (by decide) (by omega)
  lds hq0
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq3 := adq hq0 15 15 rfl
  opn
  digs
  refine digT_wp (d := d0 + 15) hq3 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d0) hq0 8 16 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d0) hq0 16 24 rfl rfl (by omega)) (k := 7) (by decide) (i := 56) (j := 8) rfl rfl)) (by opn; exact bad_call hA hP _) fun n4 k N4 => ?_
  show wp _ _ _ _
  nrm
  have b4 := N4.n9; have vk := N4.lt
  obtain ⟨Yk, Ik, T4⟩ := T2.num N4 (by omega)
  obtain ⟨d4, hd4⟩ : ∃ x, x = d0 + 15 + n4 := ⟨_, rfl⟩
  rw [← hd4] at T4 ⊢
  have hq4 : p + nw d4 = p + nw d4 := rfl
  lds hq4
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c5 => ?_
  have T5 : At (Bt s.mem p) _ (d4 + 8) := T4.lit (lit8 hB (hr.win (m := s.mem) (d := d4) hq4 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c5)) [44, 34, 115, 116, 114, 117, 99, 116] (by decide) (by omega)
  lds hq4
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c6 => ?_
  have T6 : At (Bt s.mem p) _ (d4 + 10) := T5.lit (litk hB (hr.win (m := s.mem) (d := d4) hq4 8 16 rfl rfl (by omega)) 2 (by decide) (by decide) (Decidable.not_not.mp c6)) [34, 58] (by decide) (by omega)
  lds hq4
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq7 := adq hq4 10 10 rfl
  opn
  digs
  refine digT_wp (d := d4 + 10) hq7 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d4) hq4 8 16 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d4) hq4 16 24 rfl rfl (by omega)) (k := 2) (by decide) (i := 16) (j := 48) rfl rfl)) (by opn; exact bad_call hA hP _) fun n8 x N8 => ?_
  show wp _ _ _ _
  nrm
  have b8 := N8.n9; have vx := N8.lt
  obtain ⟨Yx, Ix, T8⟩ := T6.num N8 (by omega)
  obtain ⟨d8, hd8⟩ : ∃ x, x = d4 + 10 + n8 := ⟨_, rfl⟩
  rw [← hd8] at T8 ⊢
  have hq8 : p + nw d8 = p + nw d8 := rfl
  lds hq8
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c9 => ?_
  have T9 : At (Bt s.mem p) _ (d8 + 8) := T8.lit (lit8 hB (hr.win (m := s.mem) (d := d8) hq8 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c9)) [44, 34, 116, 121, 112, 101, 78, 97] (by decide) (by omega)
  lds hq8
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c10 => ?_
  have T10 : At (Bt s.mem p) _ (d8 + 12) := T9.lit (litk hB (hr.win (m := s.mem) (d := d8) hq8 8 16 rfl rfl (by omega)) 4 (by decide) (by decide) (Decidable.not_not.mp c10)) [109, 101, 34, 58] (by decide) (by omega)
  lds hq8
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq11 := adq hq8 12 12 rfl
  opn
  digs
  refine digT_wp (d := d8 + 12) hq11 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d8) hq8 8 16 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d8) hq8 16 24 rfl rfl (by omega)) (k := 4) (by decide) (i := 32) (j := 32) rfl rfl)) (by opn; exact bad_call hA hP _) fun n12 m N12 => ?_
  show wp _ _ _ _
  nrm
  have b12 := N12.n9; have vm := N12.lt
  obtain ⟨Ym, Im, T12⟩ := T10.num N12 (by omega)
  obtain ⟨d12, hd12⟩ : ∃ x, x = d8 + 12 + n12 := ⟨_, rfl⟩
  rw [← hd12] at T12 ⊢
  have hq12 : p + nw d12 = p + nw d12 := rfl
  refine wp_ev (hr.b hq12 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c13 => ?_)
  have t13 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c13)
  have T13 : At (Bt s.mem p) _ (d12 + 1) := T12.bytes t13 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq12 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c14 => ?_)
  have t14 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c14)
  have T14 : At (Bt s.mem p) _ (d12 + 2) := T13.bytes t14 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq12 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c15 => ?_)
  have t15 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c15)
  have hq16 := adq hq12 3 3 rfl
  obtain ⟨yx, hx⟩ := tab_ex hA s.mem 108447924224 (by decide) vx
  refine wp_ev hx (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c17 => ?_)
  have lx : yx ≠ 0 := c17
  refine wp_ev (glb hA s.mem 68719483144 (by decide) (by decide) (by decide)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c18 => ?_)
  have lm : m < (s.mem 68719483144).toNat := by rw [BitVec.le_def, nw_toNat (n := m) (by omega)] at c18; omega
  obtain ⟨ym, hm⟩ := tab_ex hA s.mem 114890375168 (by decide) vm
  refine wp_ev hm (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c19 => ?_)
  have lm0 : ym ≠ 0 := c19
  have ln : LnAt s.mem p _ _ := T14.line t15 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_proj Ik Ix Im Ii)
  have h := hK s.dec rfl rfl _ k x m _ _ ln vk ⟨lx, vx⟩ lm lm0 hm hx
  rw [T14.len] at h
  rw [Fd_misc hctx, hq16]
  exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_let_wp
#print axioms ConPanqueque.Lift.Txt.fe_proj_wp
