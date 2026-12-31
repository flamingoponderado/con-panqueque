import ConPanqueque.Lift.Trial.IbOps

/-!
# Trial: a constructor's record

GENERATED steps (mkct.py).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop}
  {D : RdB} {s' : St σ} {l : List UInt8} {d : Nat} {q : W} {Q : W → St σ → Prop}

/-- An optional number after which a comma stands: `w` is what is kept in half word `i`. -/
def OptJ (C : Ctx) (F : W → Prop) (p : W) (z : Nat) (s : St σ) (Ex : Nat → W → Prop) (J : List Nat → St σ → Prop) (D : RdB) (T : W) (k : Nat) (f : Nat → W) (E : Ext) (R : Option Nat → W → Prop) (key : List UInt8) (i : Nat) (l : List UInt8) (a v : W) (vs : List W) (s2 : St σ) : Prop :=
  ∃ (o : Option Nat) (t : Option (List UInt8)) (w : W) (e : Nat), vs = [a, v, p + nw e] ∧ OInt t o ∧ R o w ∧ At (Bt s.mem p) (l ++ preT key t) e ∧ e ≤ z ∧ Mid C F s Ex J D T k (setF f i w) E s2

theorem wp_optJ {T : W} {k : Nat} {f : Nat → W} {E : Ext} {R : Option Nat → W → Prop} {key : List UInt8} {i : Nat} {a v : W} {m : PM σ SR} {c : List W → PM σ SR} {Q : SR → St σ → Prop} {s1 : St σ} {d0 : Nat} (_T : At (Bt s.mem p) l d0) (h : wp m (midQ (OptJ C F p z s Ex J D T k f E R key i l a v) Q) X s1)
    (hk : ∀ (o : Option Nat) (t : Option (List UInt8)) (w : W) (e : Nat) s2, OInt t o → R o w → At (Bt s.mem p) (l ++ preT key t) e → e ≤ z → Mid C F s Ex J D T k (setF f i w) E s2 → wp (c [a, v, p + nw e]) Q X s2) : wp (PM.seqS m c) Q X s1 :=
  wp_seqI _ h fun vs s2 hm => by obtain ⟨o, t, w, e, rfl, a1, a2, a3, a4, a5⟩ := hm; exact hk o t w e s2 a1 a2 a3 a4 a5

theorem setF_id {f : Nat → W} {i : Nat} {w : W} (h : f i = w) : setF f i w = f := funext fun j => by
  unfold setF
  by_cases c : j = i
  · rw [ite_eq_left c, c, h]
  · rw [ite_eq_right c]

theorem wp_gn {α : Type} {k : PM σ α} {Q : α → St σ → Prop} {P : St σ → Prop} {s : St σ} (h0 : P s) (h : ∀ s, P s → wp k Q X s) : wp k Q X s := h s h0

theorem Mid.nul {T : W} {k : Nat} {f : Nat → W} {E : Ext} (h : Mid C F s Ex J D T k f E s') {i : Nat} {w : W} (hf : f i = w) : Mid C F s Ex J D T k (setF f i w) E s' := by rw [setF_id hf]; exact h

theorem lo_nw {v : Nat} (h : v < 4294967296) : lo32 (nw v) = nw v := Nd.lo32_of (by rw [nw64 (by omega)]; exact h)
theorem lo_nw1 {v : Nat} (h : v < 4294967295) : lo32 (nw v + 1) = nw (v + 1) := by rw [nw_succ]; exact lo_nw (by omega)
theorem lo_id1 {w : W} (h : w.toNat < 134217728) : lo32 (w + 1) = w + 1 := Nd.lo32_of (by rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega)
theorem lo_bW (b : Bool) : lo32 (bW b) = bW b := by cases b <;> rfl

set_option maxHeartbeats 0 in
/-- **A constructor's record.** -/
theorem r_ctor_wp (K : IbK C X F p n z s Ex J Pw) (h : IbI C F s Ex J D s') (A : At (Bt s.mem p) l d) (e : q = p + nw d)
    (hQ : ∀ t c e s2 pc, DecT decodeIndCtor t c → At (Bt s.mem p) (l ++ t) e → e ≤ z → IbI C F s Ex J ⟨D.cts ++ [c], D.rcs, D.tys, D.es ++ [c.cv.type], D.nrl, D.rc, pc, pc⟩ s2 → Q (p + nw e) s2) : wp (Nm.l_fe_r_ctor C q) Q X s' := by
  have hA := K.rc.A
  have hP := K.rc.P
  have hzn := K.rc.zn
  have hB := Bt_lt s.mem p
  have bz0 := A.le_z K.rc.z0
  have ncl := h.ncl
  dsimp only [Nm.l_fe_r_ctor, Nm.s_fe_r_ctor]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.nc]
  refine wp_ite (fun _ => wp_throw (K.rc.cap _)) fun c0 => ?_
  have hn : D.cts.length < 65536 := by rw [BitVec.le_def, nw64 (by omega), show (65536 : W).toNat = 65536 from rfl] at c0; exact Nat.not_le.mp c0
  have fr : Fr D 292061970432 D.cts.length := .ct hn
  obtain ⟨r1, r2, r3, -⟩ := fr.num
  refine wp_zro hA (a := 292061970432 + nw D.cts.length <<< (6 : Nat)) r1 (by exact Nat.le_trans (by decide) r2) (by exact Nat.le_trans r3 (by decide)) ?_
  refine wp_gn (P := fun x => x.mem = zro s'.mem (rwA 292061970432 D.cts.length) ∧ x.ffi = s'.ffi) ⟨rfl, rfl⟩ fun s0 h0 => ?_
  have M0 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (fun _ => 0) {} s0 := h.new K fr h0.1 h0.2
  have hr := K.rc.rd M0.ib.ff
  refine wp_ev (hr.b e (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_)
  have t1 := lit1 (c := 123) 123 rfl (Decidable.not_not.mp c1)
  have T1 : At (Bt s.mem p) _ (d + 1) := A.bytes t1 (by decide) (by omega) rfl
  have hq2 := adq e 1 1 rfl
  lds hq2
  try refine wp_retS ?_
  refine wp_optJ (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩) (T := 292061970432) (k := D.cts.length) (f := (fun _ => 0)) (E := {}) (R := CixW) (key := [34, 99, 105, 100, 120, 34, 58]) (i := 6) (a := 292061970432 + nw D.cts.length <<< (6 : Nat)) (v := nw D.cts.length) (p := p) (z := z) (s := s) (F := F) (C := C) (Ex := Ex) (J := J) T1 ?_ ?_
  · refine wp_ite (fun c3 => ?_) fun _ => ?_
    · have T3 : At (Bt s.mem p) _ (d + 1 + 7) := T1.lit (litk hB (hr.win (m := s.mem) (d := d + 1) hq2 0 8 rfl rfl (by omega)) 7 (by decide) (by decide) c3) [34, 99, 105, 100, 120, 34, 58] (by decide) (by omega)
      have hq104 := adq hq2 7 7 rfl
      opn
      refine wp_call ((numR_wp (s' := s0.dec) K (M0.same K rfl rfl) T3 hq104 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s105 v Yv d105 Iv lv T105 bz105 eq105 m105
      have M105 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (fun _ => 0) {} s105 := m105
      have hr := K.rc.rd M105.ib.ff
      have hq105 : p + nw d105 = p + nw d105 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s105.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq105]
      try nrm
      obtain ⟨m106, st106, sq106, sc106, k106⟩ := M105.st K (i := 6) (by decide) (nw v + 1) (nw (v + 1)) (292061970432 + nw D.cts.length <<< (6 : Nat) + 24) rfl (lo_nw1 (by omega))
      refine wp_upd st106 ?_
      refine wp_gn (P := fun x => x.mem = m106 ∧ x.ffi = s105.ffi) ⟨rfl, rfl⟩ fun s106 hs106 => ?_
      have M106 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (setF (fun _ => 0) 6 (nw (v + 1))) {} s106 := k106 s106 hs106.1 hs106.2
      have hr := K.rc.rd M106.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (hr.b hq105 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c107 => ?_)
      have t107 := lit1 (c := 44) 44 rfl (Decidable.not_not.mp c107)
      have T107 : At (Bt s.mem p) _ (d105 + 1) := T105.bytes t107 (by decide) (by omega) rfl
      have hq108 := adq hq105 1 1 rfl
      exact wp_pure ⟨some v, some _, _, d105 + 1, by first | (rw [hq108]; done) | (rw [hq108]; rfl), .some Iv, ⟨lv, rfl⟩, by simpa only [preT, List.append_assoc, List.cons_append, List.nil_append] using T107, T107.le_z K.rc.z0, M106⟩
    · exact wp_pure ⟨none, none, 0, d + 1, by rw [hq2], .none, rfl, by rw [preT, List.append_nil]; exact T1, T1.le_z K.rc.z0, M0.nul rfl⟩
  · intro o6 t6 w6 d4 s4 O6 R6 T4 bz4 m4
    have M4 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (setF (fun _ => 0) 6 w6) {} s4 := m4
    have hr := K.rc.rd M4.ib.ff
    have hq4 : p + nw d4 = p + nw d4 := rfl
    nrm
    lds hq4
    try refine wp_retS ?_
    refine wp_optJ (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩) (T := 292061970432) (k := D.cts.length) (f := (setF (fun _ => 0) 6 w6)) (E := {}) (R := (IduW C s.mem)) (key := [34, 105, 110, 100, 117, 99, 116, 34, 58]) (i := 7) (a := 292061970432 + nw D.cts.length <<< (6 : Nat)) (v := nw D.cts.length) (p := p) (z := z) (s := s) (F := F) (C := C) (Ex := Ex) (J := J) T4 ?_ ?_
    · refine wp_ite (fun c5 => ?_) fun _ => ?_
      · lds hq4
        opn
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c106 => ?_
        have T106 : At (Bt s.mem p) _ (d4 + 8) := T4.lit (lit8 hB (hr.win (m := s.mem) (d := d4) hq4 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c106)) [34, 105, 110, 100, 117, 99, 116, 34] (by decide) (by omega)
        lds hq4
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c107 => ?_
        have T107 : At (Bt s.mem p) _ (d4 + 9) := T106.lit (litk hB (hr.win (m := s.mem) (d := d4) hq4 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c107)) [58] (by decide) (by omega)
        refine wp_pure ?_
        show wp _ _ _ _
        nrm
        have hq108 := adq hq4 9 9 rfl
        opn
        refine wp_call ((numR_wp (s' := s4.dec) K (M4.same K rfl rfl) T107 hq108 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
        intro s109 v Yv d109 Iv lv T109 bz109 eq109 m109
        have M109 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (setF (fun _ => 0) 6 w6) {} s109 := m109
        have hr := K.rc.rd M109.ib.ff
        have hq109 : p + nw d109 = p + nw d109 := rfl
        try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
        refine wp_ev (glb hA s109.mem 68719483392 (by decide) (by decide) (by decide)) ?_
        rw [eq109]
        try nrm
        have lv := Nat.lt_trans lv (show 1073741824 < 100000000000000 by decide)
        opn
        refine wp_call ((nameR_wp (s' := s109.dec) K (M109.same (s2 := s109.dec) K rfl rfl).ib.ff lv ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
        intro x Rx nx ubx
        try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
        refine wp_gn (P := fun x => x.mem = s109.mem ∧ x.ffi = s109.ffi) ⟨rfl, rfl⟩ fun s110 hs110 => ?_
        have M110 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (setF (fun _ => 0) 6 w6) {} s110 := M109.same K hs110.1 hs110.2
        have hr := K.rc.rd M110.ib.ff
        obtain ⟨m111, st111, sq111, sc111, k111⟩ := M110.st K (i := 7) (by decide) (x + 1) (x + 1) (292061970432 + nw D.cts.length <<< (6 : Nat) + 28) rfl (lo_id1 ubx)
        refine wp_upd st111 ?_
        refine wp_gn (P := fun x => x.mem = m111 ∧ x.ffi = s110.ffi) ⟨rfl, rfl⟩ fun s111 hs111 => ?_
        have M111 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (setF (setF (fun _ => 0) 6 w6) 7 (x + 1)) {} s111 := k111 s111 hs111.1 hs111.2
        have hr := K.rc.rd M111.ib.ff
        try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
        refine wp_ev (hr.b hq109 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c112 => ?_)
        have t112 := lit1 (c := 44) 44 rfl (Decidable.not_not.mp c112)
        have T112 : At (Bt s.mem p) _ (d109 + 1) := T109.bytes t112 (by decide) (by omega) rfl
        have hq113 := adq hq109 1 1 rfl
        exact wp_pure ⟨some v, some _, _, d109 + 1, by first | (rw [hq113]; done) | (rw [hq113]; rfl), .some Iv, ⟨x, Rx, nx, ubx, rfl⟩, by simpa only [preT, List.append_assoc, List.cons_append, List.nil_append] using T112, T112.le_z K.rc.z0, M111⟩
      · exact wp_pure ⟨none, none, 0, d4, by rw [hq4], .none, rfl, by rw [preT, List.append_nil]; exact T4, T4.le_z K.rc.z0, M4.nul rfl⟩
    · intro o7 t7 w7 d6 s6 O7 R7 T6 bz6 m6
      have M6 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (setF (setF (fun _ => 0) 6 w6) 7 w7) {} s6 := m6
      have hr := K.rc.rd M6.ib.ff
      have hq6 : p + nw d6 = p + nw d6 := rfl
      nrm
      lds hq6
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c7 => ?_
      have T7 : At (Bt s.mem p) _ (d6 + 8) := T6.lit (lit8 hB (hr.win (m := s.mem) (d := d6) hq6 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c7)) [34, 105, 115, 85, 110, 115, 97, 102] (by decide) (by omega)
      lds hq6
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c8 => ?_
      have T8 : At (Bt s.mem p) _ (d6 + 11) := T7.lit (litk hB (hr.win (m := s.mem) (d := d6) hq6 8 16 rfl rfl (by omega)) 3 (by decide) (by decide) (Decidable.not_not.mp c8)) [101, 34, 58] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq9 := adq hq6 11 11 rfl
      opn
      refine wp_call ((booR_wp (s' := s6.dec) K (M6.same K rfl rfl) T8 hq9 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s10 u d10 T10 bz10 eq10 m10
      have M10 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (setF (setF (fun _ => 0) 6 w6) 7 w7) {} s10 := m10
      have hr := K.rc.rd M10.ib.ff
      have hq10 : p + nw d10 = p + nw d10 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s10.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq10]
      try nrm
      obtain ⟨m11, st11, sq11, sc11, k11⟩ := M10.st K (i := 10) (by decide) (bW u) (bW u) (292061970432 + nw D.cts.length <<< (6 : Nat) + 40) rfl (lo_bW u)
      refine wp_upd st11 ?_
      refine wp_gn (P := fun x => x.mem = m11 ∧ x.ffi = s10.ffi) ⟨rfl, rfl⟩ fun s11 hs11 => ?_
      have M11 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292061970432 D.cts.length (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) {} s11 := k11 s11 hs11.1 hs11.2
      have hr := K.rc.rd M11.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      lds hq10
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c12 => ?_
      have T12 : At (Bt s.mem p) _ (d10 + 8) := T10.lit (lit8 hB (hr.win (m := s.mem) (d := d10) hq10 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c12)) [44, 34, 108, 101, 118, 101, 108, 80] (by decide) (by omega)
      lds hq10
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c13 => ?_
      have T13 : At (Bt s.mem p) _ (d10 + 15) := T12.lit (litk hB (hr.win (m := s.mem) (d := d10) hq10 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c13)) [97, 114, 97, 109, 115, 34, 58] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq14 := adq hq10 15 15 rfl
      opn
      refine wp_call ((arrR_wp (s' := s11.dec) K (M11.same K rfl rfl) T13 hq14 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s15 P ps d15 c15 IP Lps Nps T15 bz15 eq15 es15 pp15 m15 a15
      have M15 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pc, c15⟩ 292061970432 D.cts.length (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) {} s15 := m15
      have hr := K.rc.rd M15.ib.ff
      have hq15 : p + nw d15 = p + nw d15 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s15.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq15]
      try nrm
      try nrm
      refine wp_ev (glb hA s15.mem 132070244352 (by decide) (by decide) (by decide)) ?_
      rw [es15]
      try nrm
      opn
      refine wp_call ((mapR_wp (s' := s15.dec) (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩) K (M15.same K rfl rfl) Lps Nps pp15 M11.ib.pe a15 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro _ s16 fq16 m16
      have M16 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) { ls := [(D.pc, ps)] } s16 := m16
      have hr := K.rc.rd M16.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      have pcl := h.pcl
      have pll := h.pll
      obtain ⟨m17, st17, sq17, sc17, k17⟩ := M16.st K (i := 4) (by decide) (nw D.pc) (nw D.pc) (292061970432 + nw D.cts.length <<< (6 : Nat) + 16) rfl (lo_nw (by omega))
      refine wp_upd st17 ?_
      refine wp_gn (P := fun x => x.mem = m17 ∧ x.ffi = s16.ffi) ⟨rfl, rfl⟩ fun s17 hs17 => ?_
      have M17 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) { ls := [(D.pc, ps)] } s17 := k17 s17 hs17.1 hs17.2
      have hr := K.rc.rd M17.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      obtain ⟨m18, st18, sq18, sc18, k18⟩ := M17.st K (i := 5) (by decide) (nw ps.length) (nw ps.length) (292061970432 + nw D.cts.length <<< (6 : Nat) + 20) rfl (lo_nw (by omega))
      refine wp_upd st18 ?_
      refine wp_gn (P := fun x => x.mem = m18 ∧ x.ffi = s17.ffi) ⟨rfl, rfl⟩ fun s18 hs18 => ?_
      have M18 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) { ls := [(D.pc, ps)] } s18 := k18 s18 hs18.1 hs18.2
      have hr := K.rc.rd M18.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      lds hq15
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c19 => ?_
      have T19 : At (Bt s.mem p) _ (d15 + 8) := T15.lit (lit8 hB (hr.win (m := s.mem) (d := d15) hq15 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c19)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
      have hq20 := adq hq15 8 8 rfl
      opn
      refine wp_call ((numA_wp (s' := s18.dec) K (M18.same K rfl rfl) T19 hq20 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s21 v Yv d21 Iv lv T21 bz21 eq21 m21
      have M21 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) { ls := [(D.pc, ps)] } s21 := m21
      have hr := K.rc.rd M21.ib.ff
      have hq21 : p + nw d21 = p + nw d21 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s21.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq21]
      try nrm
      opn
      refine wp_call ((nameR_wp (s' := s21.dec) K (M21.same (s2 := s21.dec) K rfl rfl).ib.ff lv ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro x Rx nx ubx
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_gn (P := fun x => x.mem = s21.mem ∧ x.ffi = s21.ffi) ⟨rfl, rfl⟩ fun s22 hs22 => ?_
      have M22 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) { ls := [(D.pc, ps)] } s22 := M21.same K hs22.1 hs22.2
      have hr := K.rc.rd M22.ib.ff
      obtain ⟨m23, st23, sq23, sc23, k23⟩ := M22.st K (i := 0) (by decide) x x (292061970432 + nw D.cts.length <<< (6 : Nat)) (BitVec.add_zero _).symm (Nd.lo32_of (by omega))
      refine wp_upd st23 ?_
      refine wp_gn (P := fun x => x.mem = m23 ∧ x.ffi = s22.ffi) ⟨rfl, rfl⟩ fun s23 hs23 => ?_
      have M23 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) 0 x) { ls := [(D.pc, ps)] } s23 := k23 s23 hs23.1 hs23.2
      have hr := K.rc.rd M23.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      lds hq21
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c24 => ?_
      have T24 : At (Bt s.mem p) _ (d21 + 8) := T21.lit (lit8 hB (hr.win (m := s.mem) (d := d21) hq21 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c24)) [44, 34, 110, 117, 109, 70, 105, 101] (by decide) (by omega)
      lds hq21
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c25 => ?_
      have T25 : At (Bt s.mem p) _ (d21 + 13) := T24.lit (litk hB (hr.win (m := s.mem) (d := d21) hq21 8 16 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c25)) [108, 100, 115, 34, 58] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq26 := adq hq21 13 13 rfl
      opn
      refine wp_call ((numR_wp (s' := s23.dec) K (M23.same K rfl rfl) T25 hq26 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s27 b Yb d27 Ib lb T27 bz27 eq27 m27
      have M27 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) 0 x) { ls := [(D.pc, ps)] } s27 := m27
      have hr := K.rc.rd M27.ib.ff
      have hq27 : p + nw d27 = p + nw d27 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s27.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq27]
      try nrm
      obtain ⟨m28, st28, sq28, sc28, k28⟩ := M27.st K (i := 2) (by decide) (nw b) (nw b) (292061970432 + nw D.cts.length <<< (6 : Nat) + 8) rfl (lo_nw (by omega))
      refine wp_upd st28 ?_
      refine wp_gn (P := fun x => x.mem = m28 ∧ x.ffi = s27.ffi) ⟨rfl, rfl⟩ fun s28 hs28 => ?_
      have M28 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) 0 x) 2 (nw b)) { ls := [(D.pc, ps)] } s28 := k28 s28 hs28.1 hs28.2
      have hr := K.rc.rd M28.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      lds hq27
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c29 => ?_
      have T29 : At (Bt s.mem p) _ (d27 + 8) := T27.lit (lit8 hB (hr.win (m := s.mem) (d := d27) hq27 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c29)) [44, 34, 110, 117, 109, 80, 97, 114] (by decide) (by omega)
      lds hq27
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c30 => ?_
      have T30 : At (Bt s.mem p) _ (d27 + 13) := T29.lit (litk hB (hr.win (m := s.mem) (d := d27) hq27 8 16 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c30)) [97, 109, 115, 34, 58] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq31 := adq hq27 13 13 rfl
      opn
      refine wp_call ((numR_wp (s' := s28.dec) K (M28.same K rfl rfl) T30 hq31 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s32 c Yc d32 Ic lc T32 bz32 eq32 m32
      have M32 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) 0 x) 2 (nw b)) { ls := [(D.pc, ps)] } s32 := m32
      have hr := K.rc.rd M32.ib.ff
      have hq32 : p + nw d32 = p + nw d32 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s32.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq32]
      try nrm
      obtain ⟨m33, st33, sq33, sc33, k33⟩ := M32.st K (i := 3) (by decide) (nw c) (nw c) (292061970432 + nw D.cts.length <<< (6 : Nat) + 12) rfl (lo_nw (by omega))
      refine wp_upd st33 ?_
      refine wp_gn (P := fun x => x.mem = m33 ∧ x.ffi = s32.ffi) ⟨rfl, rfl⟩ fun s33 hs33 => ?_
      have M33 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) 0 x) 2 (nw b)) 3 (nw c)) { ls := [(D.pc, ps)] } s33 := k33 s33 hs33.1 hs33.2
      have hr := K.rc.rd M33.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      lds hq32
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c34 => ?_
      have T34 : At (Bt s.mem p) _ (d32 + 8) := T32.lit (lit8 hB (hr.win (m := s.mem) (d := d32) hq32 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c34)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
      have hq35 := adq hq32 8 8 rfl
      opn
      refine wp_call ((numA_wp (s' := s33.dec) K (M33.same K rfl rfl) T34 hq35 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro s36 t Yt d36 It lt T36 bz36 eq36 m36
      have M36 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) 0 x) 2 (nw b)) 3 (nw c)) { ls := [(D.pc, ps)] } s36 := m36
      have hr := K.rc.rd M36.ib.ff
      have hq36 : p + nw d36 = p + nw d36 := rfl
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (glb hA s36.mem 68719483392 (by decide) (by decide) (by decide)) ?_
      rw [eq36]
      try nrm
      opn
      refine wp_call ((Mid.exp (s' := s36.dec) K (M36.same K rfl rfl) lt ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro y s37 Xy uby m37 fq37
      have M37 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ [t]), D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) 0 x) 2 (nw b)) 3 (nw c)) { ls := [(D.pc, ps)] } s37 := m37
      have hr := K.rc.rd M37.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      obtain ⟨m38, st38, sq38, sc38, k38⟩ := M37.st K (i := 1) (by decide) y y (292061970432 + nw D.cts.length <<< (6 : Nat) + 4) rfl (Nd.lo32_of uby)
      refine wp_upd st38 ?_
      refine wp_gn (P := fun x => x.mem = m38 ∧ x.ffi = s37.ffi) ⟨rfl, rfl⟩ fun s38 hs38 => ?_
      have M38 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ [t]), D.nrl, D.rc, c15, c15⟩ 292061970432 D.cts.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 6 w6) 7 w7) 10 (bW u)) 4 (nw D.pc)) 5 (nw ps.length)) 0 x) 2 (nw b)) 3 (nw c)) 1 y) { ls := [(D.pc, ps)] } s38 := k38 s38 hs38.1 hs38.2
      have hr := K.rc.rd M38.ib.ff
      try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
      refine wp_ev (hr.b hq36 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c39 => ?_)
      have t39 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c39)
      have T39 : At (Bt s.mem p) _ (d36 + 1) := T36.bytes t39 (by decide) (by omega) rfl
      have hq40 := adq hq36 1 1 rfl
      refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
      rw [hq40]
      refine hQ _ ⟨⟨v, ps, t⟩, u, b, c, o6, o7⟩ _ _ _ (ctor_txt O6 O7 u IP Iv Ib Ic It) (by simpa only [arrT, List.append_assoc, List.cons_append, List.nil_append] using T39) (T39.le_z K.rc.z0) (M38.addC (c := ⟨⟨v, ps, t⟩, u, b, c, o6, o7⟩) (o := D.pc) K hn ?_ (List.mem_singleton.mpr rfl) rfl rfl)
      exact ⟨Rx, nx, Xy, rfl, lb, rfl, lc, rfl, rfl, R6, R7, rfl, rfl, rfl⟩
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.r_ctor_wp
