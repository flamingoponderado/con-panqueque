import ConPanqueque.Lift.Trial.RcAx1

/-!
# Trial: the line of a quotient constant, first reading

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type}

/-- The four quotient constants, as the reader counts them. -/
def QkOf (y : String) (q : W) : Prop := (y = "type" ∧ q = 0) ∨ (y = "ctor" ∧ q = 1) ∨ (y = "lift" ∧ q = 2) ∨ (y = "ind" ∧ q = 3)

/-- After the word for the kind (without its closing quote). -/
def QkM (p : W) (z : Nat) (s : St σ) (l : List UInt8) (vs : List W) (s' : St σ) : Prop :=
  ∃ (w u : W) (K : List UInt8) (y : String) (e : Nat), vs = [w, 0, u, p + nw e, p, 1] ∧ ValueText (34 :: K ++ [34]) (.str y) ∧ QkOf y u ∧ At (Bt s.mem p) (l ++ K) e ∧ e ≤ z ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi

theorem wp_qk {X : MlS → W → St σ → Prop} {p : W} {z d : Nat} {s : St σ} {l : List UInt8} {m : PM σ SR} {k : List W → PM σ SR} {Q : SR → St σ → Prop} (_T : At (Bt s.mem p) l d) (h : wp m (midQ (QkM p z s l) Q) X s)
    (hk : ∀ (w u : W) (K : List UInt8) (y : String) (e : Nat) s', ValueText (34 :: K ++ [34]) (.str y) → QkOf y u → At (Bt s.mem p) (l ++ K) e → e ≤ z → s'.mem = s.mem → s'.ffi = s.ffi → wp (k [w, 0, u, p + nw e, p, 1]) Q X s') : wp (PM.seqS m k) Q X s :=
  wp_seqI _ h fun vs s' hm => by obtain ⟨w, u, K, y, e, rfl, a1, a2, a3, a4, a5, a6⟩ := hm; exact hk w u K y e s' a1 a2 a3 a4 a5 a6

/-- **The line of a quotient constant**, first reading. -/
theorem fe_r_qt1_wp {C : Ctx} {X : MlS → W → St σ → Prop} {p : W} {n z k : Nat} {s : St σ} (h : RcC C X RcS p n z s) (h0 : P1 s k) {Q : W → St σ → Prop}
    (hK : ∀ s' l ps n t y c ws, LnAt s.mem p l (.decl (.quot ⟨n, ps, t⟩ y)) → (y = "type" ∨ y = "ctor" ∨ y = "lift" ∨ y = "ind") → DcN C s ⟨n, ps, t⟩ c ws → Nt C k [t] s s' → Q (p + nw (l.length + 1)) s') :
    wp (Nm.l_fe_r_axiom C p 1) Q X s := by
  have hA := h.A
  have hP := h.P
  have hzn := h.zn
  have bz0 : 0 ≤ z := Nat.zero_le z
  have hB := Bt_lt s.mem p
  have hr : RdG C p n s.mem s.mem := ⟨h.ok, fun _ _ => rfl⟩
  have T0 := At.nil (Bt s.mem p)
  have hq0 : p = p + nw 0 := (BitVec.add_zero p).symm
  have hX := h.cap
  have hF : ∀ q, RcS q → RcS q := fun _ h => h
  dsimp only [Nm.l_fe_r_axiom, Nm.s_fe_r_axiom]
  opn
  refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [123, 34, 113, 117, 111, 116, 34, 58] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (16) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c2)) [123, 34, 107, 105, 110, 100, 34, 58] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c3 => ?_
  have T3 : At (Bt s.mem p) _ (17) := T2.lit (litk hB (hr.win (m := s.mem) (d := 0) hq0 16 24 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c3)) [34] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq4 := adq hq0 17 17 rfl
  lds hq4
  refine wp_popS (wp_qk (z := z) T3 ?_ ?_)
  · refine wp_ite (fun c9 => ?_) fun _ => ?_
    · have T9 : At (Bt s.mem p) _ (21) := T3.lit (litk hB (hr.win (m := s.mem) (d := 17) hq4 0 8 rfl rfl (by omega)) 4 (by decide) (by decide) c9) [116, 121, 112, 101] (by decide) (by omega)
      have hq101 := adq hq4 4 4 rfl
      exact wp_pure ⟨_, 0, _, _, 21, by rw [hq101], word_txt ['t', 'y', 'p', 'e'] (by decide) (by decide), by unfold QkOf; decide, T9, T9.le_z h.z0, rfl, rfl⟩
    refine wp_ite (fun c9 => ?_) fun _ => ?_
    · have T9 : At (Bt s.mem p) _ (21) := T3.lit (litk hB (hr.win (m := s.mem) (d := 17) hq4 0 8 rfl rfl (by omega)) 4 (by decide) (by decide) c9) [99, 116, 111, 114] (by decide) (by omega)
      have hq121 := adq hq4 4 4 rfl
      exact wp_pure ⟨_, 1, _, _, 21, by rw [hq121], word_txt ['c', 't', 'o', 'r'] (by decide) (by decide), by unfold QkOf; decide, T9, T9.le_z h.z0, rfl, rfl⟩
    refine wp_ite (fun c9 => ?_) fun _ => ?_
    · have T9 : At (Bt s.mem p) _ (21) := T3.lit (litk hB (hr.win (m := s.mem) (d := 17) hq4 0 8 rfl rfl (by omega)) 4 (by decide) (by decide) c9) [108, 105, 102, 116] (by decide) (by omega)
      have hq141 := adq hq4 4 4 rfl
      exact wp_pure ⟨_, 2, _, _, 21, by rw [hq141], word_txt ['l', 'i', 'f', 't'] (by decide) (by decide), by unfold QkOf; decide, T9, T9.le_z h.z0, rfl, rfl⟩
    refine wp_ev (hr.b hq4 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c181 => ?_)
    have t181 := lit1 (c := 105) 105 rfl (Decidable.not_not.mp c181)
    have T181 : At (Bt s.mem p) _ (18) := T3.bytes t181 (by decide) (by omega) rfl
    refine wp_ev (hr.b (adq hq4 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c182 => ?_)
    have t182 := lit1 (c := 110) 110 rfl (Decidable.not_not.mp c182)
    have T182 : At (Bt s.mem p) _ (19) := T181.bytes t182 (by decide) (by omega) rfl
    refine wp_ev (hr.b (adq hq4 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c183 => ?_)
    have t183 := lit1 (c := 100) 100 rfl (Decidable.not_not.mp c183)
    have T183 : At (Bt s.mem p) _ (20) := T182.bytes t183 (by decide) (by omega) rfl
    have hq184 := adq hq4 3 3 rfl
    exact wp_pure ⟨_, 3, _, _, 20, by rw [hq184], word_txt ['i', 'n', 'd'] (by decide) (by decide), by unfold QkOf; decide, T183, T183.le_z h.z0, rfl, rfl⟩
  intro _ qk K y d60 s60 hK2 hu T60 bz60 m60 f60
  show wp _ _ _ _
  nrm
  have hs60 : FF RcS s s60 := FF.refl m60 f60
  have hr := h.rd hs60
  have hq60 : p + nw d60 = p + nw d60 := rfl
  refine wp_ev (hr.b hq60 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c401 => ?_)
  have t401 := lit1 (c := 34) 34 rfl (Decidable.not_not.mp c401)
  have T401 : At (Bt s.mem p) _ (d60 + 1) := T60.bytes t401 (by decide) (by omega) rfl
  have hq402 := adq hq60 1 1 rfl
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  lds hq402
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c403 => ?_
  have T403 : At (Bt s.mem p) _ (d60 + 9) := T401.lit (lit8 hB (hr.win (m := s.mem) (d := d60 + 1) hq402 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c403)) [44, 34, 108, 101, 118, 101, 108, 80] (by decide) (by omega)
  lds hq402
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c404 => ?_
  have T404 : At (Bt s.mem p) _ (d60 + 16) := T403.lit (litk hB (hr.win (m := s.mem) (d := d60 + 1) hq402 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c404)) [97, 114, 97, 109, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq405 := adq hq402 15 15 rfl
  opn
  refine wp_call ((arr_a h (s' := s60.dec) (⟨hs60.ffi, hs60.same⟩) T404 hq405 (o := 133143986176) (by decide) (by decide) (by decide) (fun q h1 h2 => hF q (.inr ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide)⟩)) ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s406 P ps d406 IP Lps Nps T406 bz406 eq406 hs406 gs406 A406
  have hr := h.rd hs406
  have hq406 : p + nw d406 = p + nw d406 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s406.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq406]
  try nrm
  lds hq406
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c407 => ?_
  have T407 : At (Bt s.mem p) _ (d406 + 8) := T406.lit (lit8 hB (hr.win (m := s.mem) (d := d406) hq406 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c407)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
  have hq408 := adq hq406 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s406.dec) (⟨hs406.ffi, hs406.same⟩) T407 hq408 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s409 n Yn d409 In vn T409 bz409 eq409 hs409 gs409
  have A409 := args_q (o := 133143986176) A406 (by decide) gs409
  have hr := h.rd hs409
  have hq409 : p + nw d409 = p + nw d409 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s409.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq409]
  try nrm
  lds hq409
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c410 => ?_
  have T410 : At (Bt s.mem p) _ (d409 + 8) := T409.lit (lit8 hB (hr.win (m := s.mem) (d := d409) hq409 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c410)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
  have hq411 := adq hq409 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s409.dec) (⟨hs409.ffi, hs409.same⟩) T410 hq411 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s412 t Yt d412 It vt T412 bz412 eq412 hs412 gs412
  have A412 := args_q (o := 133143986176) A409 (by decide) gs412
  have hr := h.rd hs412
  have hq412 : p + nw d412 = p + nw d412 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s412.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq412]
  try nrm
  refine wp_ev (hr.b hq412 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c413 => ?_)
  have t413 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c413)
  have T413 : At (Bt s.mem p) _ (d412 + 1) := T412.bytes t413 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq412 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c414 => ?_)
  have t414 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c414)
  have T414 : At (Bt s.mem p) _ (d412 + 2) := T413.bytes t414 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq412 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c415 => ?_)
  have t415 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c415)
  have hq416 := adq hq412 3 3 rfl
  have ln : LnAt s.mem p _ _ := T414.line t415 (by omega) (by simpa only [arrT, List.append_assoc, List.cons_append, List.nil_append] using rec_quot hK2 IP In It)
  have hsN : FF RcS s s412.dec := ⟨hs412.ffi, hs412.same⟩
  have h1 := h0.ff hsN
  have e9 := hq416
  opn
  refine wp_call ((nmOf_wp (s := s412.dec) hA hP h.dec vn h1.nn fun c c1 c2 c3 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  opn
  refine wp_call ((Nt.exp hA hP hX h1 (h1.nil (s' := s412.dec.dec) rfl (fun _ _ => rfl) rfl) vt fun ty s2 t1 t2 N2 o2 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  opn
  have a2 : ArgsAt C s2.mem 133143986176 (ps.map nw) := argsAt_congr A412 fun a a4 b1 b2 => by
    have a8 := align8_toNat a
    rw [List.length_map] at b2
    rw [show (133143986176 : W).toNat = 133143986176 from rfl] at b1 b2
    exact ConPanqueque.Lift.Memo.ld32_congr a4 (o2 _ fun c => by
      have : (68719479184 : W).toNat = 68719479184 := rfl
      rcases c with c | c
      · rw [c] at a8; omega
      · omega)
  have e2 : s2.mem 68719483144 = s412.dec.mem 68719483144 := N2.out _ fun c => absurd c.num (by decide)
  refine wp_call ((nmMap_wp (s := s2.dec) hA hP Nps Lps a2 (by rw [show s2.dec.mem 68719483144 = _ from e2]; exact h1.nn) fun s3 ws w1 w2 w3 w4 w5 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  rw [show s2.dec.mem 68719483144 = _ from e2] at w2
  have N3 := N2.move (s2 := s3) w4 (fun q hq => w5 q fun c => hq (.inl (.inr ⟨by omega, by omega⟩))) (by rw [w5 _ (by decide)]; exact N2.nb)
  have nn := h1.nn
  have w1' : TabL C s412.dec.mem 114890375168 ps ws := w1.of (fun u hu => by
    have lu := w2 u hu
    have an : (114890375168 + nw u <<< (2 : Nat) : W).toNat = 114890375168 + 4 * u := by
      rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (114890375168 : W).toNat = 114890375168 from rfl]; omega
    have a8 := align8_toNat (114890375168 + nw u <<< (2 : Nat))
    exact (ConPanqueque.Lift.Memo.ld32_congr (by omega) (N2.out _ fun c => by have := c.num; omega)).symm)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  refine wp_ev (glb hA _ 68719478344 (by decide) (by decide) (by decide)) ?_
  rw [(N3.out 68719478344 fun c => absurd c.num (by decide)).trans h1.ph]
  opn
  refine wp_call ((noteName_wp (s := s3.dec) hA hX fun s5 f5 o5 b5 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  have N5 := N3.move (s2 := s5) f5 (fun q hq => o5 q fun c => hq (.inr (.inl c))) b5
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  opn
  refine wp_call ((noteExpr_wp (s := s5.dec) hA hX fun s6 f6 o6 b6 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  have N6 := N5.move (s2 := s6) f6 (fun q hq => o6 q fun c => hq (.inr (.inl c))) (by rw [b6]; exact N5.nb)
  refine wp_pure ?_
  have hD : DcN C s412.dec ⟨n, ps, t⟩ c ws := ⟨c1, c2, c3, w2, w1'⟩
  have r := hK s6 _ ps n t y c ws ln (by rcases hu with x | x | x | x <;> simp [x.1]) (hD.ff h0 hsN) (N6.ff h0 hsN)
  rw [T414.len, ← e9] at r
  exact wp_pure r

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_r_qt1_wp
