import ConPanqueque.Lift.Trial.RcThm

/-!
# Trial: the line of a definition

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type}

/-- How the reader passes the hints on. -/
def RkOf : HintsRec → W → W → Prop
  | .«abbrev», r, f => r = 18446744073709551615 ∧ f = 0
  | .«opaque», r, f => r = 0 ∧ f = 0
  | .regular a, r, f => r = nw (a + 1) ∧ f = 1 ∧ a < 100000000000000

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {z d : Nat} {s s1 : St σ} {l : List UInt8} {m : PM σ SR} {k : List W → PM σ SR} {Q : SR → St σ → Prop}

/-- After the hints. -/
def HnM (F : W → Prop) (p : W) (z : Nat) (s : St σ) (l : List UInt8) (vs : List W) (s' : St σ) : Prop :=
  ∃ (r f : W) (H : List UInt8) (jh : ConLeche.Json) (hh : HintsRec) (e : Nat), vs = [f, r, p + nw e, p] ∧ ValueText H jh ∧ jh.hints? = some hh ∧ RkOf hh r f ∧ At (Bt s.mem p) (l ++ H) e ∧ e ≤ z ∧ FF F s s'

theorem wp_hint (_T : At (Bt s.mem p) l d) (h : wp m (midQ (HnM F p z s l) Q) X s1)
    (hk : ∀ (r f : W) (H : List UInt8) (jh : ConLeche.Json) (hh : HintsRec) (e : Nat) s', ValueText H jh → jh.hints? = some hh → RkOf hh r f → At (Bt s.mem p) (l ++ H) e → e ≤ z → FF F s s' → wp (k [f, r, p + nw e, p]) Q X s') : wp (PM.seqS m k) Q X s1 :=
  wp_seqI _ h fun vs s' hm => by obtain ⟨r, f, H, jh, hh, e, rfl, a1, a2, a3, a4, a5, a6⟩ := hm; exact hk r f H jh hh e s' a1 a2 a3 a4 a5 a6

/-- After the word for the safety. -/
def SfM (p : W) (z : Nat) (s s1 : St σ) (l : List UInt8) (g : W → W → List W) (vs : List W) (s' : St σ) : Prop :=
  ∃ (u : W) (K : List UInt8) (y : String) (e : Nat), vs = g u (p + nw e) ∧ ValueText (34 :: K) (.str y) ∧ u = (if y = "safe" then 0 else 1) ∧ At (Bt s.mem p) (l ++ K) e ∧ e ≤ z ∧ s'.mem = s1.mem ∧ s'.ffi = s1.ffi

theorem wp_safe (g : W → W → List W) (_T : At (Bt s.mem p) l d) (h : wp m (midQ (SfM p z s s1 l g) Q) X s1)
    (hk : ∀ (u : W) (K : List UInt8) (y : String) (e : Nat) s', ValueText (34 :: K) (.str y) → u = (if y = "safe" then 0 else 1) → At (Bt s.mem p) (l ++ K) e → e ≤ z → s'.mem = s1.mem → s'.ffi = s1.ffi → wp (k (g u (p + nw e))) Q X s') : wp (PM.seqS m k) Q X s1 :=
  wp_seqI _ h fun vs s' hm => by obtain ⟨u, K, y, e, rfl, a1, a2, a3, a4, a5, a6⟩ := hm; exact hk u K y e s' a1 a2 a3 a4 a5 a6
end

/-- **The line of a definition.** -/
theorem fe_r_def_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} (h : RcC C X F p n z s) (hF : ∀ q, RcS q → F q) {Q : W → St σ → Prop}
    (hK : ∀ s' l ps n t v hh y (r f : W), DcL C F p s s' l ⟨n, ps, t⟩ (.defn ⟨n, ps, t⟩ v hh y) → v < 100000000000000 → RkOf hh r f → wp (Nm.l_fe_decl C 2 (if y = "safe" then 0 else 1) (nw n) (nw t) (nw v) (nw ps.length) r f) (fun _ => Q (p + nw (l.length + 1))) X s') :
    wp (Nm.l_fe_r_def C p) Q X s := by
  have hA := h.A
  have hP := h.P
  have hzn := h.zn
  have bz0 : 0 ≤ z := Nat.zero_le z
  have hB := Bt_lt s.mem p
  have hr : RdG C p n s.mem s.mem := ⟨h.ok, fun _ _ => rfl⟩
  have T0 := At.nil (Bt s.mem p)
  have hq0 : p = p + nw 0 := (BitVec.add_zero p).symm
  dsimp only [Nm.l_fe_r_def, Nm.s_fe_r_def]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [123, 34, 100, 101, 102, 34, 58, 123] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (14) := T1.lit (litk hB (hr.win (m := s.mem) (d := 0) hq0 8 16 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c2)) [34, 97, 108, 108, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq3 := adq hq0 14 14 rfl
  opn
  refine wp_call ((arr_a h (s' := s.dec) (FF.refl rfl rfl) T2 hq3 (o := 132070244352) (by decide) (by decide) (by decide) (fun q h1 h2 => hF q (.inr ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide)⟩)) ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s4 U us d4 IU Lus Nus T4 bz4 eq4 hs4 gs4 A4
  have hr := h.rd hs4
  have hq4 : p + nw d4 = p + nw d4 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s4.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq4]
  try nrm
  lds hq4
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c5 => ?_
  have T5 : At (Bt s.mem p) _ (d4 + 8) := T4.lit (lit8 hB (hr.win (m := s.mem) (d := d4) hq4 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c5)) [44, 34, 104, 105, 110, 116, 115, 34] (by decide) (by omega)
  lds hq4
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c6 => ?_
  have T6 : At (Bt s.mem p) _ (d4 + 9) := T5.lit (litk hB (hr.win (m := s.mem) (d := d4) hq4 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c6)) [58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq7 := adq hq4 9 9 rfl
  refine wp_ev (hr.b hq7 (by omega)) (wp_popS (wp_hint (F := F) (z := z) T6 ?_ ?_))
  · refine wp_ite (fun _ => ?_) fun _ => ?_
    · lds hq7
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c121 => ?_
      have T121 : At (Bt s.mem p) _ (d4 + 17) := T6.lit (lit8 hB (hr.win (m := s.mem) (d := d4 + 9) hq7 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c121)) [123, 34, 114, 101, 103, 117, 108, 97] (by decide) (by omega)
      lds hq7
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c122 => ?_
      have T122 : At (Bt s.mem p) _ (d4 + 20) := T121.lit (litk hB (hr.win (m := s.mem) (d := d4 + 9) hq7 8 16 rfl rfl (by omega)) 3 (by decide) (by decide) (Decidable.not_not.mp c122)) [114, 34, 58] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq123 := adq hq7 11 11 rfl
      opn
      refine wp_call ((rd_a h (s' := s4.dec) (⟨hs4.ffi, hs4.same⟩) T122 hq123 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s124 a Ya d124 Ia va T124 bz124 eq124 hs124 gs124
      have hr := h.rd hs124
      have hq124 : p + nw d124 = p + nw d124 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s124.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq124]
      try nrm
      refine wp_ev (hr.b hq124 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c125 => ?_)
      have t125 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c125)
      have T125 : At (Bt s.mem p) _ (d124 + 1) := T124.bytes t125 (by decide) (by omega) rfl
      have hq126 := adq hq124 1 1 rfl
      obtain ⟨jh, e1, e2⟩ := hint_regular Ia
      exact wp_pure ⟨nw a + 1, 1, _, jh, _, d124 + 1, by rw [hq126], e1, e2, ⟨by unfold nw; rw [BitVec.ofNat_add]; rfl, rfl, va⟩, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using T125, T125.le_z h.z0, ⟨hs124.ffi, hs124.same⟩⟩
    · refine wp_ev (hr.b (adq hq7 1 1 rfl) (by omega)) (wp_ite (fun _ => ?_) fun _ => ?_)
      · lds hq7
        opn
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c151 => ?_
        have T151 : At (Bt s.mem p) _ (d4 + 17) := T6.lit (lit8 hB (hr.win (m := s.mem) (d := d4 + 9) hq7 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c151)) [34, 97, 98, 98, 114, 101, 118, 34] (by decide) (by omega)
        have hq152 := adq hq7 8 8 rfl
        obtain ⟨jh, e1, e2⟩ := hint_abbrev
        exact wp_pure ⟨18446744073709551615, 0, _, jh, _, d4 + 17, by rw [hq152], e1, e2, ⟨rfl, rfl⟩, T151, T151.le_z h.z0, ⟨hs4.ffi, hs4.same⟩⟩
      · lds hq7
        opn
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c171 => ?_
        have T171 : At (Bt s.mem p) _ (d4 + 17) := T6.lit (lit8 hB (hr.win (m := s.mem) (d := d4 + 9) hq7 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c171)) [34, 111, 112, 97, 113, 117, 101, 34] (by decide) (by omega)
        have hq172 := adq hq7 8 8 rfl
        obtain ⟨jh, e1, e2⟩ := hint_opaque
        exact wp_pure ⟨0, 0, _, jh, _, d4 + 17, by rw [hq172], e1, e2, ⟨rfl, rfl⟩, T171, T171.le_z h.z0, ⟨hs4.ffi, hs4.same⟩⟩
  intro r f H jh hh d50 s50 hH eh hrk T50 bz50 hs50
  show wp _ _ _ _
  nrm
  have hr := h.rd hs50
  have hq50 : p + nw d50 = p + nw d50 := rfl
  lds hq50
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c201 => ?_
  have T201 : At (Bt s.mem p) _ (d50 + 8) := T50.lit (lit8 hB (hr.win (m := s.mem) (d := d50) hq50 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c201)) [44, 34, 108, 101, 118, 101, 108, 80] (by decide) (by omega)
  lds hq50
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c202 => ?_
  have T202 : At (Bt s.mem p) _ (d50 + 15) := T201.lit (litk hB (hr.win (m := s.mem) (d := d50) hq50 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c202)) [97, 114, 97, 109, 115, 34, 58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq203 := adq hq50 15 15 rfl
  opn
  refine wp_call ((arr_a h (s' := s50.dec) (⟨hs50.ffi, hs50.same⟩) T202 hq203 (o := 133143986176) (by decide) (by decide) (by decide) (fun q h1 h2 => hF q (.inr ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide)⟩)) ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s204 P ps d204 IP Lps Nps T204 bz204 eq204 hs204 gs204 A204
  have hr := h.rd hs204
  have hq204 : p + nw d204 = p + nw d204 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s204.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq204]
  try nrm
  lds hq204
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c205 => ?_
  have T205 : At (Bt s.mem p) _ (d204 + 8) := T204.lit (lit8 hB (hr.win (m := s.mem) (d := d204) hq204 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c205)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
  have hq206 := adq hq204 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s204.dec) (⟨hs204.ffi, hs204.same⟩) T205 hq206 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s207 n Yn d207 In vn T207 bz207 eq207 hs207 gs207
  have A207 := args_q (o := 133143986176) A204 (by decide) gs207
  have hr := h.rd hs207
  have hq207 : p + nw d207 = p + nw d207 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s207.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq207]
  try nrm
  lds hq207
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c208 => ?_
  have T208 : At (Bt s.mem p) _ (d207 + 8) := T207.lit (lit8 hB (hr.win (m := s.mem) (d := d207) hq207 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c208)) [44, 34, 115, 97, 102, 101, 116, 121] (by decide) (by omega)
  lds hq207
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c209 => ?_
  have T209 : At (Bt s.mem p) _ (d207 + 11) := T208.lit (litk hB (hr.win (m := s.mem) (d := d207) hq207 8 16 rfl rfl (by omega)) 3 (by decide) (by decide) (Decidable.not_not.mp c209)) [34, 58, 34] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq210 := adq hq207 11 11 rfl
  refine wp_ev (hr.b hq210 (by omega)) (wp_popS (wp_safe (z := z) (fun u q => [u, nw n, nw ps.length, f, r, q, p]) T209 ?_ ?_))
  · refine wp_ite (fun _ => ?_) fun _ => ?_
    · lds hq210
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c321 => ?_
      have T321 : At (Bt s.mem p) _ (d207 + 16) := T209.lit (litk hB (hr.win (m := s.mem) (d := d207 + 11) hq210 0 8 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c321)) [115, 97, 102, 101, 34] (by decide) (by omega)
      have hq322 := adq hq210 5 5 rfl
      exact wp_pure ⟨0, _, _, d207 + 16, by rw [hq322], word_txt ['s', 'a', 'f', 'e'] (by decide) (by decide), by decide, T321, T321.le_z h.z0, rfl, rfl⟩
    · refine wp_ev (hr.b hq210 (by omega)) (wp_ite (fun _ => ?_) fun _ => ?_)
      · lds hq210
        opn
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c351 => ?_
        have T351 : At (Bt s.mem p) _ (d207 + 18) := T209.lit (litk hB (hr.win (m := s.mem) (d := d207 + 11) hq210 0 8 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c351)) [117, 110, 115, 97, 102, 101, 34] (by decide) (by omega)
        have hq352 := adq hq210 7 7 rfl
        exact wp_pure ⟨1, _, _, d207 + 18, by rw [hq352], word_txt ['u', 'n', 's', 'a', 'f', 'e'] (by decide) (by decide), by decide, T351, T351.le_z h.z0, rfl, rfl⟩
      · lds hq210
        opn
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c371 => ?_
        have T371 : At (Bt s.mem p) _ (d207 + 19) := T209.lit (lit8 hB (hr.win (m := s.mem) (d := d207 + 11) hq210 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c371)) [112, 97, 114, 116, 105, 97, 108, 34] (by decide) (by omega)
        have hq372 := adq hq210 8 8 rfl
        exact wp_pure ⟨1, _, _, d207 + 19, by rw [hq372], word_txt ['p', 'a', 'r', 't', 'i', 'a', 'l'] (by decide) (by decide), by decide, T371, T371.le_z h.z0, rfl, rfl⟩
  intro uns K y d60 s60 hK2 hu T60 bz60 m60 f60
  show wp _ _ _ _
  nrm
  have hs60 : FF F s s60 := ⟨f60.trans (⟨hs207.ffi, hs207.same⟩ : FF F s s207).ffi, fun q hq => by rw [m60]; exact (⟨hs207.ffi, hs207.same⟩ : FF F s s207).same q hq⟩
  have hr := h.rd hs60
  have hq60 : p + nw d60 = p + nw d60 := rfl
  have A60 := A207
  rw [← m60] at A60
  lds hq60
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c401 => ?_
  have T401 : At (Bt s.mem p) _ (d60 + 8) := T60.lit (lit8 hB (hr.win (m := s.mem) (d := d60) hq60 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c401)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
  have hq402 := adq hq60 8 8 rfl
  opn
  refine wp_call ((rd_a h (s' := s60.dec) (⟨hs60.ffi, hs60.same⟩) T401 hq402 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s403 t Yt d403 It vt T403 bz403 eq403 hs403 gs403
  have A403 := args_q (o := 133143986176) A60 (by decide) gs403
  have hr := h.rd hs403
  have hq403 : p + nw d403 = p + nw d403 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s403.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq403]
  try nrm
  lds hq403
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c404 => ?_
  have T404 : At (Bt s.mem p) _ (d403 + 8) := T403.lit (lit8 hB (hr.win (m := s.mem) (d := d403) hq403 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c404)) [44, 34, 118, 97, 108, 117, 101, 34] (by decide) (by omega)
  lds hq403
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c405 => ?_
  have T405 : At (Bt s.mem p) _ (d403 + 9) := T404.lit (litk hB (hr.win (m := s.mem) (d := d403) hq403 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c405)) [58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq406 := adq hq403 9 9 rfl
  opn
  refine wp_call ((rd_a h (s' := s403.dec) (⟨hs403.ffi, hs403.same⟩) T405 hq406 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s407 v Yv d407 Iv vv T407 bz407 eq407 hs407 gs407
  have A407 := args_q (o := 133143986176) A403 (by decide) gs407
  have hr := h.rd hs407
  have hq407 : p + nw d407 = p + nw d407 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s407.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq407]
  try nrm
  refine wp_ev (hr.b hq407 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c408 => ?_)
  have t408 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c408)
  have T408 : At (Bt s.mem p) _ (d407 + 1) := T407.bytes t408 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq407 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c409 => ?_)
  have t409 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c409)
  have T409 : At (Bt s.mem p) _ (d407 + 2) := T408.bytes t409 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq407 2 2 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c410 => ?_)
  have t410 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c410)
  have hq411 := adq hq407 3 3 rfl
  have ln : LnAt s.mem p _ _ := T409.line t410 (by omega) (by simpa only [arrT, List.append_assoc, List.cons_append, List.nil_append] using rec_def IU hH eh IP In hK2 It Iv)
  subst hu
  opn
  have h := hK s407.dec _ ps n t v hh y r f ⟨⟨hs407.ffi, hs407.same⟩, ln, A407, Lps, Nps, vn, vt⟩ vv hrk
  rw [T409.len] at h
  rw [hq411, Fd_decl hctx]
  exact wp_call (h.imp (fun _ _ h => wp_pure (show wp _ _ _ _ from wp_pure h)) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_r_def_wp
