import ConPanqueque.Lift.Checker.LnBv
import ConPanqueque.Lift.Checker.LnHex

/-!
# the line readers of the byte arrays

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

/-- The state after the bytes of an array: they are at `FE_SCR`, one in a word. -/
structure BaS (C : Ctx) (s s' : St σ) (z : ByteArray) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, q ≠ 68719483392 → (q.toNat < 132070244352 ∨ 134217728000 ≤ q.toNat) → s'.mem q = s.mem q
  len : z.data.toList.length ≤ 134217726
  args : ArgsAt C s'.mem 132070244352 (z.data.toList.map fun b => nw b.toNat)

theorem hexValue_of {y : String} {bs : List UInt8} (h1 : ∀ c ∈ y.toList, c.toNat < 128) (h : ConLeche.Frontend.Spec.hexBytes? (y.toList.map fun c => UInt8.ofNat c.toNat) = some bs) : ConLeche.Frontend.Spec.hexValue? y = some ⟨bs.toArray⟩ := by
  unfold ConLeche.Frontend.Spec.hexValue?
  rw [show y.toUTF8.data.toList = y.toList.flatMap String.utf8EncodeChar from by rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode], enc_ascii _ h1, h]; rfl

theorem digT_as {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {p a q : W} {n : Nat} {m0 : W → W} (hr : RdAs C p n m0 s.mem) {d : Nat} {bad : PM σ SR} {L : W → W → List W} {Q : SR → St σ → Prop} (hq : q = p + nw d)
    (hd : d + 10 ≤ n) (ha : a.toNat = W8 (dg (Bt m0 p)) d) (hbad : wp bad Q X s)
    (hL : ∀ n v, NumAt (Bt m0 p) d n v → Q (.norm (L (nw v) (p + nw (d + n)))) s) : wp (digT C a q bad L) Q X s := by
  have e : ∀ k, k < n → dg (Bt s.mem p) k = dg (Bt m0 p) k := fun k hk => by unfold dg; rw [hr.bt hk]
  refine digT_wp hq (fun k hk => hr.ok.dom _ (by omega)) (ha.trans ?_) hbad fun k v N => hL k v ?_
  · unfold W8; simp only [e d (by omega), e (d + 1) (by omega), e (d + 2) (by omega), e (d + 3) (by omega), e (d + 4) (by omega), e (d + 5) (by omega), e (d + 6) (by omega), e (d + 7) (by omega)]
  · obtain ⟨⟨ds, a1, a2, a3⟩, b1, b2, b3⟩ := N
    exact ⟨⟨ds, a1, a2, a3.of (fun _ h => hr.bt h) (by omega)⟩, b1, b2, b3⟩

theorem fe_bytes_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z + 64 ≤ n) (hp0 : 69793218560 ≤ p.toNat) (hp : p.toNat + n ≤ 86973087744) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0)
    (hK : ∀ (s' : St σ) (l : List UInt8) (i : Nat) (z : ByteArray), LnAt s.mem p l (.expr i (.byteArrayVal z)) → Fre C s.mem i → i < 1000000000 → BaS C s s' z →
      wp (Nm.l_blob_mk C 1 132070244352 (nw z.data.toList.length)) (fun b s2 => wp (Nm.l_fe_misc C (p + nw (l.length + 1)) (nw i) 11 b 0 0) Q X s2.dec) X s') :
    wp (Nm.l_fe_bytes C p) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p = p + nw 0 := (BitVec.add_zero p).symm
  have T0 := At.nil (Bt s.mem p)
  dsimp only [Nm.l_fe_bytes, Nm.s_fe_bytes]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [123, 34, 98, 121, 116, 101, 65, 114] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (16) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c2)) [114, 97, 121, 86, 97, 108, 34, 58] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c3 => ?_
  have T3 : At (Bt s.mem p) _ (17) := T2.lit (litk hB (hr.win (m := s.mem) (d := 0) hq0 16 24 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c3)) [34] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq4 := adq hq0 17 17 rfl
  opn
  have bz1 := T3.le_z hz
  rw [hq4]
  refine wp_call ((fe_jstr_wp (s := s.dec) hA hP hX hr hzn hp hz (d := 17) (by omega) (out := 133143986176) (by decide) (by decide) (by decide)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w1 ⟨m1, k1, f1⟩ hj
  replace hj : JsP C p (17) 133143986176 s w1 ⟨m1, k1, f1⟩ := hj.dec
  obtain ⟨j1, Y1, y1, rfl, S1, a1, b1, o1, q1, eq1, J1⟩ := hj.out (by decide) (by decide)
  dsimp only at eq1
  have eB1 : ∀ k, k < n → Bt m1 p k = Bt s.mem p k := fun k hk => Bt_same hp0 hp (fun q h1 h2 => J1.same q (fun c => by rw [c] at h1; exact absurd h1 (by decide)) (.inl (Nat.lt_of_lt_of_le h2 (by decide)))) hk
  have U1 := T3.bytes b1 o1 rfl a1
  have V1 := U1.bytes (Ats.one (c := 34) q1) (by decide) rfl rfl
  have hB1 := Bt_lt m1 p
  have hz1 : Bt m1 p z = 0 := (eB1 z (by omega)).trans hz
  have bw1 := V1.le_z hz
  refine wp_ev (glb hA _ 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [show (⟨m1, k1, f1⟩ : St σ).mem 68719483392 = _ from eq1]
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c30 => ?_
  have ly := J1.len
  rw [List.length_map] at ly
  have ev : y1.toList.length % 2 = 0 := by
    have h := congrArg BitVec.toNat (Decidable.not_not.mp c30)
    rw [BitVec.toNat_and, nw64 (by omega), show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod] at h; exact h
  refine wp_popS (wp_seqS (wp_popS ?_))
  refine hex_wp hA hP (s := ⟨m1, k1, f1⟩) J1.args ly ev fun s2 bs H h128 hbl hbs => ?_
  show wp _ _ _ _
  nrm
  have hr0 := hr
  have hr : RdAs C p n s.mem s2.mem := ⟨hr0, hp0, hp, fun q a b => (H.same q (.inl (by omega))).trans (J1.same q (fun c => by rw [c] at a; exact absurd a (by decide)) (.inl (Nat.lt_of_lt_of_le b (by decide))))⟩
  obtain ⟨e1, he1⟩ : ∃ e, e = 17 + j1 + 1 := ⟨_, rfl⟩
  replace V1 : At (Bt s.mem p) _ e1 := he1 ▸ V1
  rw [← he1]
  have hqe : p + nw e1 = p + nw e1 := rfl
  lds hqe
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c5 => ?_
  have T5 : At (Bt s.mem p) _ (e1 + 6) := V1.lit (litk hB (hr.win (m := s.mem) (d := e1) hqe 0 8 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c5)) [44, 34, 105, 101, 34, 58] (by decide) (by omega)
  lds hqe
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq6 := adq hqe 6 6 rfl
  opn
  digs
  refine digT_as hr (d := e1 + 6) hq6 (by omega) (xor_win hB (join hB (hr.win (m := s.mem) (d := e1) hqe 0 8 rfl rfl (by omega)) (hr.win (m := s.mem) (d := e1) hqe 8 16 rfl rfl (by omega)) (k := 6) (by decide) (i := 48) (j := 16) rfl rfl)) (by opn; exact bad_call hA hP _) fun n7 i N7 => ?_
  show wp _ _ _ _
  nrm
  have b7 := N7.n9; have vi := N7.lt
  obtain ⟨Yi, Ii, T7⟩ := T5.num N7 (by omega)
  obtain ⟨d7, hd7⟩ : ∃ x, x = e1 + 6 + n7 := ⟨_, rfl⟩
  rw [← hd7] at T7 ⊢
  have hq7 : p + nw d7 = p + nw d7 := rfl
  have bz7 := T7.le_z hz
  refine wp_ev (hr.b hq7 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c8 => ?_)
  have t8 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c8)
  have T8 : At (Bt s.mem p) _ (d7 + 1) := T7.bytes t8 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq7 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c9 => ?_)
  have t9 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c9)
  have hq10 := adq hq7 2 2 rfl
  obtain ⟨u0, hu0⟩ := tab_ex hA s2.mem 108447924224 (by decide) vi
  refine wp_ev hu0 (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c90 => ?_)
  have hie : Fre C s.mem i := by
    have e := xi_ad vi
    have a := align8_toNat (108447924224 + nw i <<< (2 : Nat))
    exact (ld32_congr (by omega) ((H.same _ (by omega)).trans (J1.same _ (Memo.ne_of_toNat (by rw [show (68719483392 : W).toNat = 68719483392 from rfl]; omega)) (.inl (Nat.lt_of_lt_of_le (show _ < 112742891520 by omega) (by decide)))))).symm.trans (hu0.trans (congrArg some (Decidable.not_not.mp c90)))
  have ln : LnAt s.mem p _ _ := T8.line t9 (by omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_bytes S1 (hexValue_of h128 hbs) Ii)
  have h := hK (St.dec s2) _ i ⟨bs.toArray⟩ ln hie vi ⟨H.ffi.trans J1.ffi, fun q a b => (H.same q (by omega)).trans (J1.same q a (b.imp (fun h => Nat.lt_trans h (by decide)) fun h => h)), by show bs.length ≤ _; omega, H.args⟩
  rw [T8.len, show (⟨bs.toArray⟩ : ByteArray).data.toList.length = bs.length from rfl] at h
  opn
  rw [show nw y1.toList.length >>> (1 : Nat) = nw bs.length from by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, nw64 (by omega), nw64 (by omega), Nat.shiftRight_eq_div_pow]; omega]
  refine wp_call (h.imp (fun b s2 h => ?_) fun _ _ _ x => wp_throw x)
  opn
  rw [Fd_misc hctx, hq10]
  exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_bytes_wp
