import ConPanqueque.Lift.Trial.Rk3Dc
import ConPanqueque.Lift.Trial.LnDec

/-!
# Trial: the line of an axiom, second reading

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type}

/-- **The line of an axiom**, second reading. -/
theorem fe_r_ax3_wp {C : Ctx} {X : MlS → W → St σ → Prop} {p : W} {n z b e : Nat} {s : St σ} (hctx : CtxOK C Nm.prog Nm.exns) (h : RcC C X RcS p n z s) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h0 : P3 s.mem b e) {Q : W → St σ → Prop}
    (hK : ∀ (s' : St σ) l ps n t c ws ty, LnAt s.mem p l (.decl (.ax ⟨n, ps, t⟩ false)) → ps.length < 16777216 → DcN C s ⟨n, ps, t⟩ c ws → XpB s.mem b e t ty → ArgsAt C s'.mem 133143986176 ws → s'.ffi = s.ffi → (∀ q, ¬ (RcS q ∨ D3 q) → s'.mem q = s.mem q) →
      wp (Nm.l_pk_axiom C c ty 133143986176 (nw ps.length) 4) (fun _ => Q (p + nw (l.length + 1))) X s') :
    wp (Nm.l_fe_r_axiom C p 0) Q X s := by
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
  refine wp_ite (fun _ => ?_) fun c => absurd rfl c
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [123, 34, 97, 120, 105, 111, 109, 34] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (16) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c2)) [58, 123, 34, 105, 115, 85, 110, 115] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c3 => ?_
  have T3 : At (Bt s.mem p) _ (21) := T2.lit (litk hB (hr.win (m := s.mem) (d := 0) hq0 16 24 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c3)) [97, 102, 101, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq4 := adq hq0 21 21 rfl
  opn
  refine wp_call ((bool_a h (s' := s.dec) (FF.refl rfl rfl) T3 hq4 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s5 b0 d5 T5 bz5 eq5 hs5 gs5
  have hr := h.rd hs5
  have hq5 : p + nw d5 = p + nw d5 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s5.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq5]
  try nrm
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  lds hq5
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c6 => ?_
  have T6 : At (Bt s.mem p) _ (d5 + 8) := T5.lit (lit8 hB (hr.win (m := s.mem) (d := d5) hq5 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c6)) [44, 34, 108, 101, 118, 101, 108, 80] (by decide) (by omega)
  lds hq5
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c7 => ?_
  have T7 : At (Bt s.mem p) _ (d5 + 15) := T6.lit (litk hB (hr.win (m := s.mem) (d := d5) hq5 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c7)) [97, 114, 97, 109, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq8 := adq hq5 15 15 rfl
  opn
  refine wp_call ((arr_a h (s' := s5.dec) (⟨hs5.ffi, hs5.same⟩) T7 hq8 (o := 133143986176) (by decide) (by decide) (by decide) (fun q h1 h2 => hF q (.inr ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide)⟩)) ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s9 P ps d9 IP Lps Nps T9 bz9 eq9 hs9 gs9 A9
  have hr := h.rd hs9
  have hq9 : p + nw d9 = p + nw d9 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s9.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq9]
  try nrm
  lds hq9
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c10 => ?_
  have T10 : At (Bt s.mem p) _ (d9 + 8) := T9.lit (lit8 hB (hr.win (m := s.mem) (d := d9) hq9 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c10)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
  have hq11 := adq hq9 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s9.dec) (⟨hs9.ffi, hs9.same⟩) T10 hq11 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s12 n Yn d12 In vn T12 bz12 eq12 hs12 gs12
  have A12 := args_q (o := 133143986176) A9 (by decide) gs12
  have hr := h.rd hs12
  have hq12 : p + nw d12 = p + nw d12 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s12.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq12]
  try nrm
  lds hq12
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c13 => ?_
  have T13 : At (Bt s.mem p) _ (d12 + 8) := T12.lit (lit8 hB (hr.win (m := s.mem) (d := d12) hq12 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c13)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
  have hq14 := adq hq12 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s12.dec) (⟨hs12.ffi, hs12.same⟩) T13 hq14 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s15 t Yt d15 It vt T15 bz15 eq15 hs15 gs15
  have A15 := args_q (o := 133143986176) A12 (by decide) gs15
  have hr := h.rd hs15
  have hq15 : p + nw d15 = p + nw d15 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s15.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq15]
  try nrm
  refine wp_ev (hr.b hq15 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c16 => ?_)
  have t16 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c16)
  have T16 : At (Bt s.mem p) _ (d15 + 1) := T15.bytes t16 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq15 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c17 => ?_)
  have t17 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c17)
  have T17 : At (Bt s.mem p) _ (d15 + 2) := T16.bytes t17 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq15 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c18 => ?_)
  have t18 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c18)
  have hq19 := adq hq15 3 3 rfl
  have ln : LnAt s.mem p _ _ := T17.line t18 (by omega) (by simpa only [arrT, List.append_assoc, List.cons_append, List.nil_append] using rec_ax b0 IP In It)
  have hsN : FF RcS s s15.dec := ⟨hs15.ffi, hs15.same⟩
  have h1 : P3 s15.dec.mem b e := h0.ff hsN
  have e9 := hq19
  opn
  refine wp_call ((nmOf_wp (s := s15.dec) hA hP h.dec vn h1.nn fun c c1 c2 c3 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  opn
  refine wp_call (((P3S.mk0 (m := s15.dec.dec.mem) h1).exp (s := s15.dec.dec) hA (hE 1) fun ty s2 t1 t2 f2 o2 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  opn
  have a2 : ArgsAt C s2.mem 133143986176 (ps.map nw) := argsAt_congr A15 fun a a4 b1 b2 => by
    have a8 := align8_toNat a
    rw [show (133143986176 : W).toNat = 133143986176 from rfl] at b1 b2
    exact ConPanqueque.Lift.Memo.ld32_congr a4 (o2 _ (by omega))
  have e2 : s2.mem 68719483144 = s15.dec.mem 68719483144 := o2 _ (by decide)
  refine wp_call ((nmMap_wp (s := s2.dec) hA hP Nps Lps a2 t2.p.nn fun s3 ws w1 w2 w3 w4 w5 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  rw [show s2.dec.mem 68719483144 = _ from e2] at w2
  have t3 : P3S s15.dec.mem s3.mem b e := ⟨t2.p.keep (fun q hq => w5 q fun c => hq (.inr (.inr c))) (by rw [w5 _ (by decide)]; exact t2.p.xp), fun q hq => (w5 q fun c => hq (.inr (.inr c))).trans (t2.out q hq)⟩
  have nn := h1.nn
  have w1' : TabL C s15.dec.mem 114890375168 ps ws := w1.of (fun u hu => by
    have lu := w2 u hu
    have an : (114890375168 + nw u <<< (2 : Nat) : W).toNat = 114890375168 + 4 * u := by
      rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (114890375168 : W).toNat = 114890375168 from rfl]; omega
    have a8 := align8_toNat (114890375168 + nw u <<< (2 : Nat))
    exact (ConPanqueque.Lift.Memo.ld32_congr (by omega) (o2 _ (by omega))).symm)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  refine wp_ite (fun hu => ?_) fun _ => wp_throw (hE _ _)
  have hb : b0 = false := by cases b0; rfl; exact absurd hu (by decide)
  subst hb
  refine wp_ev (glb hA _ 68719478344 (by decide) (by decide) (by decide)) ?_
  rw [t3.p.ph]
  opn
  refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  refine wp_ev (glb hA _ 68719483168 (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  unfold Fd
  rw [Nm.F_pk_axiom hctx]
  have hD : DcN C s15.dec ⟨n, ps, t⟩ c ws := ⟨c1, c2, c3, w2, w1'⟩
  have r := hK { s3 with mem := upd1 s3.mem 68719483168 (s3.mem 68719483168 + 1) }.dec _ ps n t c ws ty ln Nps (hD.ff3 h0.nn hsN) (XpB.ff (s' := s15.dec) t1 h0.cap hsN) (argsAt_congr w3 fun a a4 b1 b2 => by
    have a8 := align8_toNat a
    rw [show (133143986176 : W).toNat = 133143986176 from rfl] at b1 b2
    refine ConPanqueque.Lift.Memo.ld32_congr a4 (upd1_ne _ _ fun c => ?_)
    rw [c] at a8; have : (68719483168 : W).toNat = 68719483168 := rfl; omega) (w4.trans (f2.trans hsN.ffi)) fun q hq =>
      (upd1_ne _ _ fun c => hq (.inr (.inr (.inl (by rw [c]; rfl))))).trans ((t3.out q fun c => hq (.inr c)).trans (hsN.same q fun c => hq (.inl c)))
  rw [T17.len, ← e9] at r
  exact wp_seqS (wp_call (r.imp (fun _ _ h => wp_pure (wp_pure h)) fun _ _ _ x => wp_throw x))

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.fe_r_ax3_wp
