import ConPanqueque.Lift.Checker.LnBv
import ConPanqueque.Lift.Checker.LnAs
import ConPanqueque.Lift.Checker.LnGap

/-!
# the line readers of the names, the general way

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

theorem fe_name_slow_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z + 64 ≤ n) (hp0 : 69793218560 ≤ p.toNat) (hp : p.toNat + n ≤ 86973087744) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0) (T0 : At (Bt s.mem p) [123, 34, 105, 110, 34, 58] 6) {N : Nat} (hN : s.mem 68719483144 = nw N) (N28 : N ≤ 268435456) (pf1 : 118111600640 ≤ (s.mem 68719483416).toNat) (pf2 : (s.mem 68719483416).toNat ≤ 119185342464) (pf8 : (s.mem 68719483416).toNat % 8 = 0)
    (hnum : ∀ (s1 s' : St σ) (l : List UInt8) (i a v : Nat) (ya : W), s1.ffi = s.ffi → Gap C s.mem s1.mem 68719483144 114890375168 240000000 N i → (∃ Y t e, IntText Y i ∧ At (Bt s1.mem p) (([123, 34, 105, 110, 34, 58] ++ Y) ++ 44 :: t) e) → QF s1 s' → LnAt s1.mem p l (.name i (.num a v)) → i < 100000000000000 → a < (s1.mem 68719483144).toNat → v < 100000000000000 → ld32 C s1.mem (114890375168 + nw a <<< (2 : Nat)) = some ya →
      wp (Fd C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101, 95, 97, 100, 100]) [p + nw (l.length + 1), ya, nw v, 4294967295, nw i]) Q X s')
    (hstr : ∀ (s1 s' : St σ) (l : List UInt8) (i a : Nat) (y : String) (ya : W) (k : Nat), s1.ffi = s.ffi → Gap C s.mem s1.mem 68719483144 114890375168 240000000 N i → (∃ Y t e, IntText Y i ∧ At (Bt s1.mem p) (([123, 34, 105, 110, 34, 58] ++ Y) ++ 44 :: t) e) → SlF s1 s' k y → LnAt s1.mem p l (.name i (.str a y)) → i < 100000000000000 → a < (s1.mem 68719483144).toNat → ld32 C s1.mem (114890375168 + nw a <<< (2 : Nat)) = some ya →
      wp (Fd C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101, 95, 97, 100, 100]) [p + nw (l.length + 1), ya, s1.mem 68719483416, nw k, nw i]) Q X s') :
    wp (Nm.l_fe_name_slow C p) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p + 6 = p + nw 6 := rfl
  dsimp only [Nm.l_fe_name_slow, Nm.s_fe_name_slow]
  have hr0 := hr
  opn
  refine wp_call ((rd_at (s := s) (s' := s.dec) hA hP hr0 hp0 hp (by omega) hz ⟨rfl, fun _ _ => rfl⟩ T0 hq0 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s1 i Yi d1 Ii vi T1 bz1 eq1 hs1
  have hr := hs1.rd hr0 hp0 hp
  have hq1 : p + nw d1 = p + nw d1 := rfl
  refine wp_ev (glb hA s1.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq1]
  try nrm
  refine wp_ev (glb hA s1.mem 68719483144 (by decide) (by decide) (by decide)) (wp_popS ?_)
  have hN1 : s1.mem 68719483144 = nw N := (hs1.same _ (by decide)).trans hN
  refine wp_seqI (fun vs s0 => vs = [nw i, p + nw d1, p] ∧ s0.ffi = s.ffi ∧ Gap C s.mem s0.mem 68719483144 114890375168 240000000 N i) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun ce => ?_
    · refine wp_call ((fe_newix_wp hA hP hX p (.inl rfl) (T := 114890375168) (lim := 240000000) (by decide) (by decide) hN1 N28 (n := i) (by omega) (s := s1.dec) (Q := fun _ s0 => s0.ffi = s.ffi ∧ Gap C s.mem s0.mem 68719483144 114890375168 240000000 N i) fun s0 e g => ⟨e.trans hs1.ffi, g.pre (by decide) (by decide) hs1.same⟩).imp (fun _ _ h => wp_pure ⟨rfl, h⟩) fun _ _ _ x => wp_throw x)
    · obtain rfl : i = N := by
        have := Decidable.not_not.mp ce
        rw [hN1] at this; exact nw_inj' (by omega) (by omega) this
      exact wp_pure ⟨rfl, hs1.ffi, (Gap.refl hN1).pre (by decide) (by decide) hs1.same⟩
  rintro _ s0 ⟨rfl, f1, gp⟩
  have eB : ∀ k, k < n → Bt s0.mem p k = Bt s.mem p k := fun k hk => Bt_same hp0 hp (fun q q1 q2 => gp.txt (by decide) (by decide) q q1 q2) hk
  have T1 := T1.congr eB (by omega)
  have hB := Bt_lt s0.mem p
  replace hz : Bt s0.mem p z = 0 := (eB z (by omega)).trans hz
  have epf : s0.mem 68719483416 = s.mem 68719483416 := gp.same _ (by decide) (by decide) (by decide) (by decide)
  rw [← epf] at pf1 pf2 pf8
  have c28 : (s0.mem 68719483144).toNat ≤ 268435456 := by
    have := gp.bd
    rw [gp.cnt, nw64 (by split <;> omega)]; split <;> omega
  replace hnum := fun (s' : St σ) l a v ya he => hnum s0 s' l i a v ya f1 gp he
  replace hstr := fun (s' : St σ) l a y ya k he => hstr s0 s' l i a y ya k f1 gp he
  have hr := hr0
  clear gp f1 eB T0 hN epf eq1 hs1 hN1
  rename St σ => s
  try nrm
  lds hq1
  opn
  refine wp_ite (fun c1 => ?_) fun _ => ?_
  · have T1 : At (Bt s.mem p) _ (d1 + 8) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) c1) [44, 34, 115, 116, 114, 34, 58, 123] (by decide) (by omega)
    have hq21 := adq hq1 8 8 rfl
    lds hq21
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c22 => ?_
    have T22 : At (Bt s.mem p) _ (d1 + 14) := T1.lit (litk hB (hr.win (m := s.mem) (d := d1 + 8) hq21 0 8 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c22)) [34, 112, 114, 101, 34, 58] (by decide) (by omega)
    have hq23 := adq hq21 6 6 rfl
    opn
    refine wp_call ((rd_at (s := s) (s' := s.dec) hA hP hr0 hp0 hp (by omega) hz ⟨rfl, fun _ _ => rfl⟩ T22 hq23 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
    intro s2 a Ya d24 Ia va T24 bz24 eq24 hs24
    have hr := hs24.rd hr0 hp0 hp
    have hq24 : p + nw d24 = p + nw d24 := rfl
    refine wp_ev (glb hA s2.mem 68719483392 (by decide) (by decide) (by decide)) ?_
    rw [eq24]
    try nrm
    refine wp_ev (glb hA s2.mem 68719483144 (by decide) (by decide) (by decide)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c25 => ?_)
    have la : a < (s.mem 68719483144).toNat := by rw [hs24.same _ (by decide), BitVec.le_def, nw64 (by omega)] at c25; omega
    lds hq24
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c26 => ?_
    have T26 : At (Bt s.mem p) _ (d24 + 8) := T24.lit (lit8 hB (hr.win (m := s.mem) (d := d24) hq24 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c26)) [44, 34, 115, 116, 114, 34, 58, 34] (by decide) (by omega)
    have hq27 := adq hq24 8 8 rfl
    opn
    refine wp_call ((js_at (s := s) (s' := s2.dec) hA hP hX hr0 hp0 hp hzn hz ⟨hs24.ffi, hs24.same⟩ T26 hq27 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
    intro s3 Y y e3 Iy T3 bz3 eq3 hs3
    have hr := hs3.rd hr0 hp0 hp
    have hq3 : p + nw e3 = p + nw e3 := rfl
    refine wp_ev (glb hA s3.mem 68719483392 (by decide) (by decide) (by decide)) ?_
    rw [eq3]
    try nrm
    refine wp_ev (hr.b hq3 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c28 => ?_)
    have t28 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c28)
    have T28 : At (Bt s.mem p) _ (e3 + 1) := T3.bytes t28 (by decide) (by omega) rfl
    refine wp_ev (hr.b (adq hq3 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c29 => ?_)
    have t29 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c29)
    have T29 : At (Bt s.mem p) _ (e3 + 1 + 1) := T28.bytes t29 (by decide) (by omega) rfl
    refine wp_ev (hr.b (adq hq3 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c30 => ?_)
    have t30 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c30)
    have e4 : s3.mem 68719483416 = s.mem 68719483416 := hs3.same _ (by decide) (.inl (by decide))
    refine wp_ev (glb hA s3.mem 68719483416 (by decide) (by decide) (by decide)) ?_
    rw [e4]
    obtain ⟨P, hP0⟩ : ∃ P, P = s.mem 68719483416 := ⟨_, rfl⟩
    rw [← hP0] at pf1 pf2 pf8 ⊢
    have ly := hs3.len
    refine wp_ite (fun _ => wp_throw (hX _)) fun c90 => ?_
    have cap : P.toNat + 4 * y.toList.length + 16 < 119185342464 := by
      rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_add, shl_nat, nw64 (by omega), show (119185342464 : W).toNat = 119185342464 from rfl, show (16 : W).toNat = 16 from rfl] at c90
      omega
    opn
    refine enc_wp hA (cs := y.toList) hs3.args ly pf8 (by omega) cap fun s4 J4 => ?_
    show wp _ _ _ _
    nrm
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
    obtain ⟨ya, ha⟩ := tab_ex hA s.mem 114890375168 (by decide) (show a < 1000000000 by omega)
    have PFn : (68719483416 : W).toNat = 68719483416 := rfl
    have o4 : ∀ q : W, q ≠ 68719483392 → q ≠ 68719483416 → (q.toNat < 132070244352 ∨ 133143986176 ≤ q.toNat) → (q.toNat < P.toNat ∨ 119185342464 ≤ q.toNat) → upd1 s4.mem 68719483416 ((P + nw (y.toList.flatMap String.utf8EncodeChar).length + 15) &&& 18446744073709551608) q = s.mem q := fun q h1 h2 h3 h4 => by
      rw [upd1_ne _ _ h2, J4.same q (by omega)]; exact hs3.same q h1 h3
    refine wp_ev ((nmx_same (fun q h1 h2 => o4 q (fun c => by rw [c] at h1; exact absurd h1 (by decide)) (fun c => by rw [c] at h1; exact absurd h1 (by decide)) (.inl (by omega)) (.inl (by omega))) (by omega)).trans ha) ?_
    have ln : LnAt s.mem p _ _ := T29.line t30 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_nstr Ia Iy Ii)
    have lk := J4.len
    have h := hstr (St.dec { s4 with mem := upd1 s4.mem 68719483416 ((P + nw (y.toList.flatMap String.utf8EncodeChar).length + 15) &&& 18446744073709551608) }) _ a y ya (y.toList.flatMap String.utf8EncodeChar).length ⟨Yi, _, _, Ii, T1⟩ ⟨J4.ffi.trans hs3.ffi, by rw [← hP0]; exact o4, by rw [← hP0]; exact upd1_self s4.mem 68719483416 _, ?_, by rw [← hP0]; omega, by omega⟩ ln vi la ha
    · rw [T29.len, ← hP0] at h
      rw [adq hq3 3 3 rfl, show P + nw (y.toList.flatMap String.utf8EncodeChar).length - P = nw (y.toList.flatMap String.utf8EncodeChar).length by rw [BitVec.add_comm, BitVec.add_sub_cancel]]
      exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
    · rw [← hP0]
      refine ⟨_, rfl, rfl, fun j hj => ?_⟩
      have := J4.txt j hj
      rw [← this]
      have e1 := off_nat (p := P) (k := 0 + j) (by omega)
      have e2 := align8_toNat (P + nw (0 + j))
      show byt _ _ = byt _ _
      unfold byt
      rw [show ({ s4 with mem := upd1 s4.mem 68719483416 ((P + nw (y.toList.flatMap String.utf8EncodeChar).length + 15) &&& 18446744073709551608) } : St σ).dec.mem = upd1 s4.mem 68719483416 ((P + nw (y.toList.flatMap String.utf8EncodeChar).length + 15) &&& 18446744073709551608) from rfl, upd1_ne _ _ fun c => by rw [c, PFn] at e2; omega]
  · refine wp_pure ?_
    show wp _ _ _ _
    nrm
    lds hq1
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c61 => ?_
    have T61 : At (Bt s.mem p) _ (d1 + 8) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c61)) [44, 34, 110, 117, 109, 34, 58, 123] (by decide) (by omega)
    lds hq1
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c62 => ?_
    have T62 : At (Bt s.mem p) _ (d1 + 12) := T61.lit (litk hB (hr.win (m := s.mem) (d := d1) hq1 8 16 rfl rfl (by omega)) 4 (by decide) (by decide) (Decidable.not_not.mp c62)) [34, 105, 34, 58] (by decide) (by omega)
    refine wp_pure ?_
    show wp _ _ _ _
    try nrm
    have hq63 := adq hq1 12 12 rfl
    opn
    refine wp_call ((rd_at (s := s) (s' := s.dec) hA hP hr0 hp0 hp (by omega) hz ⟨rfl, fun _ _ => rfl⟩ T62 hq63 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
    intro s2 v Yv d64 Iv vv T64 bz64 eq64 hs64
    have hr := hs64.rd hr0 hp0 hp
    have hq64 : p + nw d64 = p + nw d64 := rfl
    refine wp_ev (glb hA s2.mem 68719483392 (by decide) (by decide) (by decide)) ?_
    rw [eq64]
    try nrm
    lds hq64
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c65 => ?_
    have T65 : At (Bt s.mem p) _ (d64 + 7) := T64.lit (litk hB (hr.win (m := s.mem) (d := d64) hq64 0 8 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c65)) [44, 34, 112, 114, 101, 34, 58] (by decide) (by omega)
    have hq66 := adq hq64 7 7 rfl
    opn
    refine wp_call ((rd_at (s := s) (s' := s2.dec) hA hP hr0 hp0 hp (by omega) hz ⟨hs64.ffi, hs64.same⟩ T65 hq66 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
    intro s3 a Ya d67 Ia va T67 bz67 eq67 hs67
    have hr := hs67.rd hr0 hp0 hp
    have hq67 : p + nw d67 = p + nw d67 := rfl
    refine wp_ev (glb hA s3.mem 68719483392 (by decide) (by decide) (by decide)) ?_
    rw [eq67]
    try nrm
    refine wp_ev (glb hA s3.mem 68719483144 (by decide) (by decide) (by decide)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c68 => ?_)
    have la : a < (s.mem 68719483144).toNat := by rw [hs67.same _ (by decide), BitVec.le_def, nw64 (by omega)] at c68; omega
    refine wp_ev (hr.b hq67 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c69 => ?_)
    have t69 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c69)
    have T69 : At (Bt s.mem p) _ (d67 + 1) := T67.bytes t69 (by decide) (by omega) rfl
    refine wp_ev (hr.b (adq hq67 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c70 => ?_)
    have t70 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c70)
    have T70 : At (Bt s.mem p) _ (d67 + 2) := T69.bytes t70 (by decide) (by omega) rfl
    refine wp_ev (hr.b (adq hq67 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c71 => ?_)
    have t71 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c71)
    obtain ⟨ya, ha⟩ := tab_ex hA s.mem 114890375168 (by decide) (show a < 1000000000 by omega)
    refine wp_ev ((nmx_same (fun q h1 _ => hs67.same q fun c => by rw [c] at h1; exact absurd h1 (by decide)) (by omega)).trans ha) ?_
    opn
    have ln : LnAt s.mem p _ _ := T70.line t71 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_nnum Ia Iv Ii)
    have h := hnum (St.dec s3) _ a v ya ⟨Yi, _, _, Ii, T61⟩ ⟨hs67.ffi, hs67.same⟩ ln vi la vv ha
    rw [T70.len] at h
    rw [adq hq67 3 3 rfl]
    exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_name_slow_wp
