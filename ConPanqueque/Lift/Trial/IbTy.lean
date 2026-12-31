import ConPanqueque.Lift.Trial.IbCt

/-!
# Trial: a type's record

GENERATED steps (mkty.py).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop}
  {D : RdB} {s' : St σ} {l : List UInt8} {d : Nat} {q : W} {Q : W → St σ → Prop}

/-- An optional flag, its text beginning with the comma: the row's half words are then `h o`. -/
def FlgJ (C : Ctx) (F : W → Prop) (p : W) (z : Nat) (s : St σ) (Ex : Nat → W → Prop) (J : List Nat → St σ → Prop) (D : RdB) (T : W) (k : Nat) (h : Option Bool → Nat → W) (E : Ext) (key : List UInt8) (l : List UInt8) (a v : W) (vs : List W) (s2 : St σ) : Prop :=
  ∃ (o : Option Bool) (e : Nat), vs = [a, v, p + nw e] ∧ At (Bt s.mem p) (l ++ posT key o) e ∧ e ≤ z ∧ Mid C F s Ex J D T k (h o) E s2

theorem wp_flgJ {T : W} {k : Nat} {h : Option Bool → Nat → W} {E : Ext} {key : List UInt8} {a v : W} {m : PM σ SR} {c : List W → PM σ SR} {Q : SR → St σ → Prop} {s1 : St σ} {d0 : Nat} (_T : At (Bt s.mem p) l d0) (h1 : wp m (midQ (FlgJ C F p z s Ex J D T k h E key l a v) Q) X s1)
    (hk : ∀ (o : Option Bool) (e : Nat) s2, At (Bt s.mem p) (l ++ posT key o) e → e ≤ z → Mid C F s Ex J D T k (h o) E s2 → wp (c [a, v, p + nw e]) Q X s2) : wp (PM.seqS m c) Q X s1 :=
  wp_seqI _ h1 fun vs s2 hm => by obtain ⟨o, e, rfl, a1, a2, a3⟩ := hm; exact hk o e s2 a1 a2 a3

theorem flS_lt {w : W} (h : w.toNat < 2 ^ 32) {b : Nat} (hb : b < 16) (o : Option Bool) : (flS w b o).toNat < 2 ^ 32 := by
  cases o with
  | none => exact h
  | some x =>
    unfold flS
    rw [BitVec.toNat_or, BitVec.toNat_or]
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow h ?_) ?_
    · have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;> decide
    · have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A flag** goes into the row's half word 10. -/
theorem flagR_wp (K : IbK C X F p n z s Ex J Pw) {T : W} {k : Nat} {f : Nat → W} {E : Ext} (h : Mid C F s Ex J D T k f E s') (A : At (Bt s.mem p) l d) (e : q = p + nw d) {w c : W} {b : Nat} (hc : c = nw b) (hb : b < 16) (hw : f 10 = w) (lw : w.toNat < 2 ^ 32)
    (hK : ∀ s'' (x : Bool) e, At (Bt s.mem p) (l ++ boolT x) e → e ≤ z → Mid C F s Ex J D T k (setF f 10 (flS w b (some x))) E s'' → Q (p + nw e) s'') : wp (Nm.l_ind_flag C q (T + nw k <<< (6 : Nat)) c) Q X s' := by
  have hA := K.rc.A
  have c1 : c.toNat = b := by rw [hc, nw64 (by omega)]
  have c2 : (c + 8).toNat = b + 8 := by rw [BitVec.toNat_add, c1, show (8 : W).toNat = 8 from rfl]; omega
  dsimp only [Nm.l_ind_flag, Nm.s_ind_flag]
  opn
  refine wp_call ((booR_wp (s' := s'.dec) K (h.same K rfl rfl) A e fun s2 x e a1 a2 a3 a4 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  opn
  refine wp_ev (a4.row 10 (by decide)) ?_
  rw [c1, c2, hw]
  refine wp_g (by omega) (wp_g (by omega) ?_)
  obtain ⟨m3, st3, sq3, -, k3⟩ := a4.st K (i := 10) (by decide) (w ||| bW x <<< b ||| (1 : W) <<< (b + 8)) (flS w b (some x)) (T + nw k <<< (6 : Nat) + 40) rfl (Nd.lo32_of (flS_lt lw hb (some x)))
  refine wp_upd st3 ?_
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_pure ?_)
  show Q (m3 68719483392) _
  rw [sq3, a3]
  exact hK _ x e a1 a2 (k3 _ rfl rfl)

set_option maxHeartbeats 0 in
/-- **A type's record.** -/
theorem r_type_wp (K : IbK C X F p n z s Ex J Pw) (h : IbI C F s Ex J D s') (A : At (Bt s.mem p) l d) (e : q = p + nw d)
    (hQ : ∀ t c e s2 pc, DecT decodeIndType t c → At (Bt s.mem p) (l ++ t) e → e ≤ z → IbI C F s Ex J ⟨D.cts, D.rcs, D.tys ++ [c], D.es ++ [c.cv.type], D.nrl, D.rc, pc, pc⟩ s2 → Q (p + nw e) s2) : wp (Nm.l_fe_r_type C q) Q X s' := by
  have hA := K.rc.A
  have hP := K.rc.P
  have hzn := K.rc.zn
  have hB := Bt_lt s.mem p
  have bz0 := A.le_z K.rc.z0
  have ntl := h.ntl
  dsimp only [Nm.l_fe_r_type, Nm.s_fe_r_type]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.nt]
  refine wp_ite (fun _ => wp_throw (K.rc.cap _)) fun c0 => ?_
  have hn : D.tys.length < 16384 := by rw [BitVec.le_def, nw64 (by omega), show (16384 : W).toNat = 16384 from rfl] at c0; exact Nat.not_le.mp c0
  have fr : Fr D 292058824704 D.tys.length := .ty hn
  obtain ⟨r1, r2, r3, -⟩ := fr.num
  refine wp_zro hA (a := 292058824704 + nw D.tys.length <<< (6 : Nat)) r1 (by exact Nat.le_trans (by decide) r2) (by exact Nat.le_trans r3 (by decide)) ?_
  refine wp_gn (P := fun x => x.mem = zro s'.mem (rwA 292058824704 D.tys.length) ∧ x.ffi = s'.ffi) ⟨rfl, rfl⟩ fun s0 h0 => ?_
  have M0 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pl, D.pc⟩ 292058824704 D.tys.length (fun _ => 0) ⟨[], 0, [], []⟩ s0 := h.new K fr h0.1 h0.2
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
  have M3 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, D.pc, c3⟩ 292058824704 D.tys.length (fun _ => 0) ⟨[], 0, [], []⟩ s3 := m3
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
  have M4 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩ 292058824704 D.tys.length (fun _ => 0) ⟨[(D.pc, us)], 0, [], []⟩ s4 := m4
  have hr := K.rc.rd M4.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  have LLc3 : D.pc + us.length ≤ c3 := pp3
  obtain ⟨m5, st5, sq5, sc5, k5⟩ := M4.st K (i := 8) (by decide) (nw D.pc) (nw D.pc) (292058824704 + nw D.tys.length <<< (6 : Nat) + 32) rfl (lo_nw (by omega))
  refine wp_upd st5 ?_
  refine wp_gn (P := fun x => x.mem = m5 ∧ x.ffi = s4.ffi) ⟨rfl, rfl⟩ fun s5 hs5 => ?_
  have M5 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩ 292058824704 D.tys.length (setF (fun _ => 0) 8 (nw D.pc)) ⟨[(D.pc, us)], 0, [], []⟩ s5 := k5 s5 hs5.1 hs5.2
  have hr := K.rc.rd M5.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  obtain ⟨m6, st6, sq6, sc6, k6⟩ := M5.st K (i := 9) (by decide) (nw us.length) (nw us.length) (292058824704 + nw D.tys.length <<< (6 : Nat) + 36) rfl (lo_nw (by omega))
  refine wp_upd st6 ?_
  refine wp_gn (P := fun x => x.mem = m6 ∧ x.ffi = s5.ffi) ⟨rfl, rfl⟩ fun s6 hs6 => ?_
  have M6 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩ 292058824704 D.tys.length (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) ⟨[(D.pc, us)], 0, [], []⟩ s6 := k6 s6 hs6.1 hs6.2
  have hr := K.rc.rd M6.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  lds hq3
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c7 => ?_
  have T7 : At (Bt s.mem p) _ (d3 + 8) := T3.lit (lit8 hB (hr.win (m := s.mem) (d := d3) hq3 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c7)) [44, 34, 99, 116, 111, 114, 115, 34] (by decide) (by omega)
  lds hq3
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c8 => ?_
  have T8 : At (Bt s.mem p) _ (d3 + 9) := T7.lit (litk hB (hr.win (m := s.mem) (d := d3) hq3 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c8)) [58] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq9 := adq hq3 9 9 rfl
  have cpc3 : c3 ≤ 134217728 := M6.ib.pcl
  opn
  refine wp_call ((arrR_wp (s' := s6.dec) K (M6.same K rfl rfl) T8 hq9 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro s10 V ws d10 c10 IV Lws Nws T10 bz10 eq10 es10 pp10 m10 a10
  have M10 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c10⟩ 292058824704 D.tys.length (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) ⟨[(D.pc, us)], 0, [], []⟩ s10 := m10
  have hr := K.rc.rd M10.ib.ff
  have hq10 : p + nw d10 = p + nw d10 := rfl
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  refine wp_ev (glb hA s10.mem 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [eq10]
  try nrm
  try nrm
  refine wp_ev (glb hA s10.mem 132070244352 (by decide) (by decide) (by decide)) ?_
  rw [es10]
  try nrm
  opn
  refine wp_call ((mapR_wp (s' := s10.dec) (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c3, c3⟩) K (M10.same K rfl rfl) Lws Nws pp10 M6.ib.pe a10 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  intro _ s11 fq11 m11
  have M11 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s11 := m11
  have hr := K.rc.rd M11.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  have LLc10 : c3 + ws.length ≤ c10 := pp10
  obtain ⟨m12, st12, sq12, sc12, k12⟩ := M11.st K (i := 6) (by decide) (nw c3) (nw c3) (292058824704 + nw D.tys.length <<< (6 : Nat) + 24) rfl (lo_nw (by omega))
  refine wp_upd st12 ?_
  refine wp_gn (P := fun x => x.mem = m12 ∧ x.ffi = s11.ffi) ⟨rfl, rfl⟩ fun s12 hs12 => ?_
  have M12 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s12 := k12 s12 hs12.1 hs12.2
  have hr := K.rc.rd M12.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  obtain ⟨m13, st13, sq13, sc13, k13⟩ := M12.st K (i := 7) (by decide) (nw ws.length) (nw ws.length) (292058824704 + nw D.tys.length <<< (6 : Nat) + 28) rfl (lo_nw (by omega))
  refine wp_upd st13 ?_
  refine wp_gn (P := fun x => x.mem = m13 ∧ x.ffi = s12.ffi) ⟨rfl, rfl⟩ fun s13 hs13 => ?_
  have M13 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s13 := k13 s13 hs13.1 hs13.2
  have hr := K.rc.rd M13.ib.ff
  try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
  have fl0 : (0 : W).toNat < 2 ^ 32 := by decide
  have hp14 := adq hq10 2 2 rfl
  lds hp14
  try refine wp_retS ?_
  refine wp_flgJ (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩) (T := 292058824704) (k := D.tys.length) (h := (fun o => setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o))) (E := ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩) (key := [44, 34, 104, 97, 115, 69, 116, 97, 34, 58]) (a := 292058824704 + nw D.tys.length <<< (6 : Nat)) (v := nw D.tys.length) (p := p) (z := z) (s := s) (F := F) (C := C) (Ex := Ex) (J := J) T10 ?_ ?_
  · refine wp_ite (fun _ => ?_) fun _ => ?_
    · lds hq10
      opn
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c115 => ?_
      have T115 : At (Bt s.mem p) _ (d10 + 8) := T10.lit (lit8 hB (hr.win (m := s.mem) (d := d10) hq10 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c115)) [44, 34, 104, 97, 115, 69, 116, 97] (by decide) (by omega)
      lds hq10
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c116 => ?_
      have T116 : At (Bt s.mem p) _ (d10 + 10) := T115.lit (litk hB (hr.win (m := s.mem) (d := d10) hq10 8 16 rfl rfl (by omega)) 2 (by decide) (by decide) (Decidable.not_not.mp c116)) [34, 58] (by decide) (by omega)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      have hq117 := adq hq10 10 10 rfl
      opn
      refine wp_call ((flagR_wp (s' := s13.dec) K (M13.same K rfl rfl) T116 hq117 (b := 3) (w := 0) rfl (by decide) rfl fl0 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      intro sx x ex Tx bzx mx
      exact wp_pure ⟨some x, ex, rfl, by simpa only [posT, List.append_assoc, List.cons_append, List.nil_append] using Tx, bzx, mx⟩
    · exact wp_pure ⟨none, d10, by rw [hq10], by rw [posT, List.append_nil]; exact T10, T10.le_z K.rc.z0, M13.nul rfl⟩
  · intro o3 d15 s15 T15 bz15 m15
    have fl15 := flS_lt fl0 (b := 3) (by decide) o3
    have M15 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s15 := m15
    have hr := K.rc.rd M15.ib.ff
    have hq15 : p + nw d15 = p + nw d15 := rfl
    nrm
    have hp16 := adq hq15 2 2 rfl
    lds hp16
    try refine wp_retS ?_
    refine wp_flgJ (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩) (T := 292058824704) (k := D.tys.length) (h := (fun o => setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o))) (E := ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩) (key := [44, 34, 104, 97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109, 34, 58]) (a := 292058824704 + nw D.tys.length <<< (6 : Nat)) (v := nw D.tys.length) (p := p) (z := z) (s := s) (F := F) (C := C) (Ex := Ex) (J := J) T15 ?_ ?_
    · refine wp_ite (fun _ => ?_) fun _ => ?_
      · lds hq15
        opn
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c117 => ?_
        have T117 : At (Bt s.mem p) _ (d15 + 8) := T15.lit (lit8 hB (hr.win (m := s.mem) (d := d15) hq15 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c117)) [44, 34, 104, 97, 115, 76, 97, 114] (by decide) (by omega)
        lds hq15
        refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c118 => ?_
        have T118 : At (Bt s.mem p) _ (d15 + 16) := T117.lit (lit8 hB (hr.win (m := s.mem) (d := d15) hq15 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c118)) [103, 101, 69, 108, 105, 109, 34, 58] (by decide) (by omega)
        refine wp_pure ?_
        show wp _ _ _ _
        nrm
        have hq119 := adq hq15 16 16 rfl
        opn
        refine wp_call ((flagR_wp (s' := s15.dec) K (M15.same K rfl rfl) T118 hq119 (b := 4) (w := (flS 0 3 o3)) rfl (by decide) rfl fl15 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
        intro sx x ex Tx bzx mx
        exact wp_pure ⟨some x, ex, rfl, by simpa only [posT, List.append_assoc, List.cons_append, List.nil_append] using Tx, bzx, mx⟩
      · exact wp_pure ⟨none, d15, by rw [hq15], by rw [posT, List.append_nil]; exact T15, T15.le_z K.rc.z0, M15.nul rfl⟩
    · intro o4 d17 s17 T17 bz17 m17
      have fl17 := flS_lt fl15 (b := 4) (by decide) o4
      have M17 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s17 := m17
      have hr := K.rc.rd M17.ib.ff
      have hq17 : p + nw d17 = p + nw d17 := rfl
      nrm
      have hp18 := adq hq17 2 2 rfl
      lds hp18
      try refine wp_retS ?_
      refine wp_flgJ (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩) (T := 292058824704) (k := D.tys.length) (h := (fun o => setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o))) (E := ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩) (key := [44, 34, 104, 97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115, 34, 58]) (a := 292058824704 + nw D.tys.length <<< (6 : Nat)) (v := nw D.tys.length) (p := p) (z := z) (s := s) (F := F) (C := C) (Ex := Ex) (J := J) T17 ?_ ?_
      · refine wp_ite (fun _ => ?_) fun _ => ?_
        · lds hq17
          opn
          refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c119 => ?_
          have T119 : At (Bt s.mem p) _ (d17 + 8) := T17.lit (lit8 hB (hr.win (m := s.mem) (d := d17) hq17 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c119)) [44, 34, 104, 97, 115, 80, 114, 111] (by decide) (by omega)
          lds hq17
          refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c120 => ?_
          have T120 : At (Bt s.mem p) _ (d17 + 16) := T119.lit (lit8 hB (hr.win (m := s.mem) (d := d17) hq17 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c120)) [106, 101, 99, 116, 105, 111, 110, 115] (by decide) (by omega)
          lds hq17
          refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c121 => ?_
          have T121 : At (Bt s.mem p) _ (d17 + 18) := T120.lit (litk hB (hr.win (m := s.mem) (d := d17) hq17 16 24 rfl rfl (by omega)) 2 (by decide) (by decide) (Decidable.not_not.mp c121)) [34, 58] (by decide) (by omega)
          refine wp_pure ?_
          show wp _ _ _ _
          nrm
          have hq122 := adq hq17 18 18 rfl
          opn
          refine wp_call ((flagR_wp (s' := s17.dec) K (M17.same K rfl rfl) T121 hq122 (b := 2) (w := (flS (flS 0 3 o3) 4 o4)) rfl (by decide) rfl fl17 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
          intro sx x ex Tx bzx mx
          exact wp_pure ⟨some x, ex, rfl, by simpa only [posT, List.append_assoc, List.cons_append, List.nil_append] using Tx, bzx, mx⟩
        · exact wp_pure ⟨none, d17, by rw [hq17], by rw [posT, List.append_nil]; exact T17, T17.le_z K.rc.z0, M17.nul rfl⟩
      · intro o2 d19 s19 T19 bz19 m19
        have fl19 := flS_lt fl17 (b := 2) (by decide) o2
        have M19 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s19 := m19
        have hr := K.rc.rd M19.ib.ff
        have hq19 : p + nw d19 = p + nw d19 := rfl
        nrm
        have hp20 := adq hq19 2 2 rfl
        lds hp20
        try refine wp_retS ?_
        refine wp_flgJ (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩) (T := 292058824704) (k := D.tys.length) (h := (fun o => setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o))) (E := ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩) (key := [44, 34, 105, 115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101, 34, 58]) (a := 292058824704 + nw D.tys.length <<< (6 : Nat)) (v := nw D.tys.length) (p := p) (z := z) (s := s) (F := F) (C := C) (Ex := Ex) (J := J) T19 ?_ ?_
        · refine wp_ite (fun _ => ?_) fun _ => ?_
          · lds hq19
            opn
            refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c121 => ?_
            have T121 : At (Bt s.mem p) _ (d19 + 8) := T19.lit (lit8 hB (hr.win (m := s.mem) (d := d19) hq19 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c121)) [44, 34, 105, 115, 73, 109, 112, 114] (by decide) (by omega)
            lds hq19
            refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c122 => ?_
            have T122 : At (Bt s.mem p) _ (d19 + 16) := T121.lit (lit8 hB (hr.win (m := s.mem) (d := d19) hq19 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c122)) [101, 100, 105, 99, 97, 116, 105, 118] (by decide) (by omega)
            lds hq19
            refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c123 => ?_
            have T123 : At (Bt s.mem p) _ (d19 + 19) := T122.lit (litk hB (hr.win (m := s.mem) (d := d19) hq19 16 24 rfl rfl (by omega)) 3 (by decide) (by decide) (Decidable.not_not.mp c123)) [101, 34, 58] (by decide) (by omega)
            refine wp_pure ?_
            show wp _ _ _ _
            nrm
            have hq124 := adq hq19 19 19 rfl
            opn
            refine wp_call ((flagR_wp (s' := s19.dec) K (M19.same K rfl rfl) T123 hq124 (b := 0) (w := (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) rfl (by decide) rfl fl19 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
            intro sx x ex Tx bzx mx
            exact wp_pure ⟨some x, ex, rfl, by simpa only [posT, List.append_assoc, List.cons_append, List.nil_append] using Tx, bzx, mx⟩
          · exact wp_pure ⟨none, d19, by rw [hq19], by rw [posT, List.append_nil]; exact T19, T19.le_z K.rc.z0, M19.nul rfl⟩
        · intro o0 d21 s21 T21 bz21 m21
          have fl21 := flS_lt fl19 (b := 0) (by decide) o0
          have M21 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s21 := m21
          have hr := K.rc.rd M21.ib.ff
          have hq21 : p + nw d21 = p + nw d21 := rfl
          nrm
          have hp22 := adq hq21 2 2 rfl
          lds hp22
          try refine wp_retS ?_
          refine wp_flgJ (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩) (T := 292058824704) (k := D.tys.length) (h := (fun o => setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o))) (E := ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩) (key := [44, 34, 105, 115, 75, 34, 58]) (a := 292058824704 + nw D.tys.length <<< (6 : Nat)) (v := nw D.tys.length) (p := p) (z := z) (s := s) (F := F) (C := C) (Ex := Ex) (J := J) T21 ?_ ?_
          · refine wp_ite (fun _ => ?_) fun _ => ?_
            · lds hq21
              opn
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c123 => ?_
              have T123 : At (Bt s.mem p) _ (d21 + 7) := T21.lit (litk hB (hr.win (m := s.mem) (d := d21) hq21 0 8 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c123)) [44, 34, 105, 115, 75, 34, 58] (by decide) (by omega)
              have hq124 := adq hq21 7 7 rfl
              opn
              refine wp_call ((flagR_wp (s' := s21.dec) K (M21.same K rfl rfl) T123 hq124 (b := 1) (w := (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) rfl (by decide) rfl fl21 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro sx x ex Tx bzx mx
              exact wp_pure ⟨some x, ex, rfl, by simpa only [posT, List.append_assoc, List.cons_append, List.nil_append] using Tx, bzx, mx⟩
            · exact wp_pure ⟨none, d21, by rw [hq21], by rw [posT, List.append_nil]; exact T21, T21.le_z K.rc.z0, M21.nul rfl⟩
          · intro o1 d23 s23 T23 bz23 m23
            have fl23 := flS_lt fl21 (b := 1) (by decide) o1
            have M23 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s23 := m23
            have hr := K.rc.rd M23.ib.ff
            have hq23 : p + nw d23 = p + nw d23 := rfl
            nrm
            lds hq23
            opn
            refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c24 => ?_
            have T24 : At (Bt s.mem p) _ (d23 + 8) := T23.lit (lit8 hB (hr.win (m := s.mem) (d := d23) hq23 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c24)) [44, 34, 105, 115, 82, 101, 99, 34] (by decide) (by omega)
            lds hq23
            refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c25 => ?_
            have T25 : At (Bt s.mem p) _ (d23 + 9) := T24.lit (litk hB (hr.win (m := s.mem) (d := d23) hq23 8 16 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c25)) [58] (by decide) (by omega)
            refine wp_pure ?_
            show wp _ _ _ _
            nrm
            have hq26 := adq hq23 9 9 rfl
            opn
            refine wp_call ((booR_wp (s' := s23.dec) K (M23.same K rfl rfl) T25 hq26 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
            intro s27 ir d27 T27 bz27 eq27 m27
            have M27 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s27 := m27
            have hr := K.rc.rd M27.ib.ff
            have hq27 : p + nw d27 = p + nw d27 := rfl
            try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
            refine wp_ev (glb hA s27.mem 68719483392 (by decide) (by decide) (by decide)) ?_
            rw [eq27]
            try nrm
            have hp28 := adq hq27 1 1 rfl
            lds hp28
            try refine wp_retS ?_
            refine wp_flgJ (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩) (T := 292058824704) (k := D.tys.length) (h := (fun _ => (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)))) (E := ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩) (key := [44, 34, 105, 115, 82, 101, 102, 108, 101, 120, 105, 118, 101, 34, 58]) (a := 292058824704 + nw D.tys.length <<< (6 : Nat)) (v := nw D.tys.length) (p := p) (z := z) (s := s) (F := F) (C := C) (Ex := Ex) (J := J) T27 ?_ ?_
            · refine wp_ite (fun _ => ?_) fun _ => ?_
              · lds hq27
                opn
                refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c129 => ?_
                have T129 : At (Bt s.mem p) _ (d27 + 8) := T27.lit (lit8 hB (hr.win (m := s.mem) (d := d27) hq27 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c129)) [44, 34, 105, 115, 82, 101, 102, 108] (by decide) (by omega)
                lds hq27
                refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c130 => ?_
                have T130 : At (Bt s.mem p) _ (d27 + 15) := T129.lit (litk hB (hr.win (m := s.mem) (d := d27) hq27 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c130)) [101, 120, 105, 118, 101, 34, 58] (by decide) (by omega)
                refine wp_pure ?_
                show wp _ _ _ _
                nrm
                have hq131 := adq hq27 15 15 rfl
                opn
                refine wp_call ((booR_wp (s' := s27.dec) K (M27.same K rfl rfl) T130 hq131 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
                intro s132 x d132 T132 bz132 eq132 m132
                have M132 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s132 := m132
                have hr := K.rc.rd M132.ib.ff
                have hq132 : p + nw d132 = p + nw d132 := rfl
                try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
                refine wp_ev (glb hA s132.mem 68719483392 (by decide) (by decide) (by decide)) ?_
                rw [eq132]
                try nrm
                exact wp_pure ⟨some x, d132, by first | (rw [hq132]; done) | (rw [hq132]; rfl), by simpa only [posT, List.append_assoc, List.cons_append, List.nil_append] using T132, T132.le_z K.rc.z0, M132⟩
              · exact wp_pure ⟨none, d27, by rw [hq27], by rw [posT, List.append_nil]; exact T27, T27.le_z K.rc.z0, M27⟩
            · intro or d29 s29 T29 bz29 m29
              have M29 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s29 := m29
              have hr := K.rc.rd M29.ib.ff
              have hq29 : p + nw d29 = p + nw d29 := rfl
              nrm
              lds hq29
              opn
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c30 => ?_
              have T30 : At (Bt s.mem p) _ (d29 + 8) := T29.lit (lit8 hB (hr.win (m := s.mem) (d := d29) hq29 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c30)) [44, 34, 105, 115, 85, 110, 115, 97] (by decide) (by omega)
              lds hq29
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c31 => ?_
              have T31 : At (Bt s.mem p) _ (d29 + 12) := T30.lit (litk hB (hr.win (m := s.mem) (d := d29) hq29 8 16 rfl rfl (by omega)) 4 (by decide) (by decide) (Decidable.not_not.mp c31)) [102, 101, 34, 58] (by decide) (by omega)
              refine wp_pure ?_
              show wp _ _ _ _
              nrm
              have hq32 := adq hq29 12 12 rfl
              opn
              refine wp_call ((booR_wp (s' := s29.dec) K (M29.same K rfl rfl) T31 hq32 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro s33 u d33 T33 bz33 eq33 m33
              have M33 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s33 := m33
              have hr := K.rc.rd M33.ib.ff
              have hq33 : p + nw d33 = p + nw d33 := rfl
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              refine wp_ev (glb hA s33.mem 68719483392 (by decide) (by decide) (by decide)) ?_
              rw [eq33]
              try nrm
              obtain ⟨m34, st34, sq34, sc34, k34⟩ := M33.st K (i := 11) (by decide) (bW u) (bW u) (292058824704 + nw D.tys.length <<< (6 : Nat) + 44) rfl (lo_bW u)
              refine wp_upd st34 ?_
              refine wp_gn (P := fun x => x.mem = m34 ∧ x.ffi = s33.ffi) ⟨rfl, rfl⟩ fun s34 hs34 => ?_
              have M34 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s34 := k34 s34 hs34.1 hs34.2
              have hr := K.rc.rd M34.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              lds hq33
              opn
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c35 => ?_
              have T35 : At (Bt s.mem p) _ (d33 + 8) := T33.lit (lit8 hB (hr.win (m := s.mem) (d := d33) hq33 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c35)) [44, 34, 108, 101, 118, 101, 108, 80] (by decide) (by omega)
              lds hq33
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c36 => ?_
              have T36 : At (Bt s.mem p) _ (d33 + 15) := T35.lit (litk hB (hr.win (m := s.mem) (d := d33) hq33 8 16 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c36)) [97, 114, 97, 109, 115, 34, 58] (by decide) (by omega)
              refine wp_pure ?_
              show wp _ _ _ _
              nrm
              have hq37 := adq hq33 15 15 rfl
              have cpc10 : c10 ≤ 134217728 := M34.ib.pcl
              opn
              refine wp_call ((arrR_wp (s' := s34.dec) K (M34.same K rfl rfl) T36 hq37 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro s38 P ps d38 c38 IP Lps Nps T38 bz38 eq38 es38 pp38 m38 a38
              have M38 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) ⟨[(c3, ws), (D.pc, us)], 0, [], []⟩ s38 := m38
              have hr := K.rc.rd M38.ib.ff
              have hq38 : p + nw d38 = p + nw d38 := rfl
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              refine wp_ev (glb hA s38.mem 68719483392 (by decide) (by decide) (by decide)) ?_
              rw [eq38]
              try nrm
              try nrm
              refine wp_ev (glb hA s38.mem 132070244352 (by decide) (by decide) (by decide)) ?_
              rw [es38]
              try nrm
              opn
              refine wp_call ((mapR_wp (s' := s38.dec) (D := ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c10, c10⟩) K (M38.same K rfl rfl) Lps Nps pp38 M34.ib.pe a38 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro _ s39 fq39 m39
              have M39 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s39 := m39
              have hr := K.rc.rd M39.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              have LLc38 : c10 + ps.length ≤ c38 := pp38
              obtain ⟨m40, st40, sq40, sc40, k40⟩ := M39.st K (i := 4) (by decide) (nw c10) (nw c10) (292058824704 + nw D.tys.length <<< (6 : Nat) + 16) rfl (lo_nw (by omega))
              refine wp_upd st40 ?_
              refine wp_gn (P := fun x => x.mem = m40 ∧ x.ffi = s39.ffi) ⟨rfl, rfl⟩ fun s40 hs40 => ?_
              have M40 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s40 := k40 s40 hs40.1 hs40.2
              have hr := K.rc.rd M40.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              obtain ⟨m41, st41, sq41, sc41, k41⟩ := M40.st K (i := 5) (by decide) (nw ps.length) (nw ps.length) (292058824704 + nw D.tys.length <<< (6 : Nat) + 20) rfl (lo_nw (by omega))
              refine wp_upd st41 ?_
              refine wp_gn (P := fun x => x.mem = m41 ∧ x.ffi = s40.ffi) ⟨rfl, rfl⟩ fun s41 hs41 => ?_
              have M41 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s41 := k41 s41 hs41.1 hs41.2
              have hr := K.rc.rd M41.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              lds hq38
              opn
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c42 => ?_
              have T42 : At (Bt s.mem p) _ (d38 + 8) := T38.lit (lit8 hB (hr.win (m := s.mem) (d := d38) hq38 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c42)) [44, 34, 110, 97, 109, 101, 34, 58] (by decide) (by omega)
              have hq43 := adq hq38 8 8 rfl
              opn
              refine wp_call ((numA_wp (s' := s41.dec) K (M41.same K rfl rfl) T42 hq43 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro s44 v Yv d44 Iv lv T44 bz44 eq44 m44
              have M44 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s44 := m44
              have hr := K.rc.rd M44.ib.ff
              have hq44 : p + nw d44 = p + nw d44 := rfl
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              refine wp_ev (glb hA s44.mem 68719483392 (by decide) (by decide) (by decide)) ?_
              rw [eq44]
              try nrm
              opn
              refine wp_call ((nameR_wp (s' := s44.dec) K (M44.same (s2 := s44.dec) K rfl rfl).ib.ff lv ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro x Rx nx ubx
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              refine wp_gn (P := fun x => x.mem = s44.mem ∧ x.ffi = s44.ffi) ⟨rfl, rfl⟩ fun s45 hs45 => ?_
              have M45 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s45 := M44.same K hs45.1 hs45.2
              have hr := K.rc.rd M45.ib.ff
              obtain ⟨m46, st46, sq46, sc46, k46⟩ := M45.st K (i := 0) (by decide) x x (292058824704 + nw D.tys.length <<< (6 : Nat)) (BitVec.add_zero _).symm (Nd.lo32_of (by omega))
              refine wp_upd st46 ?_
              refine wp_gn (P := fun x => x.mem = m46 ∧ x.ffi = s45.ffi) ⟨rfl, rfl⟩ fun s46 hs46 => ?_
              have M46 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s46 := k46 s46 hs46.1 hs46.2
              have hr := K.rc.rd M46.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              lds hq44
              opn
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c47 => ?_
              have T47 : At (Bt s.mem p) _ (d44 + 8) := T44.lit (lit8 hB (hr.win (m := s.mem) (d := d44) hq44 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c47)) [44, 34, 110, 117, 109, 73, 110, 100] (by decide) (by omega)
              lds hq44
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c48 => ?_
              have T48 : At (Bt s.mem p) _ (d44 + 14) := T47.lit (litk hB (hr.win (m := s.mem) (d := d44) hq44 8 16 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c48)) [105, 99, 101, 115, 34, 58] (by decide) (by omega)
              refine wp_pure ?_
              show wp _ _ _ _
              nrm
              have hq49 := adq hq44 14 14 rfl
              opn
              refine wp_call ((numR_wp (s' := s46.dec) K (M46.same K rfl rfl) T48 hq49 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro s50 ix Yix d50 Iix lix T50 bz50 eq50 m50
              have M50 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s50 := m50
              have hr := K.rc.rd M50.ib.ff
              have hq50 : p + nw d50 = p + nw d50 := rfl
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              refine wp_ev (glb hA s50.mem 68719483392 (by decide) (by decide) (by decide)) ?_
              rw [eq50]
              try nrm
              lds hq50
              opn
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c51 => ?_
              have T51 : At (Bt s.mem p) _ (d50 + 8) := T50.lit (lit8 hB (hr.win (m := s.mem) (d := d50) hq50 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c51)) [44, 34, 110, 117, 109, 78, 101, 115] (by decide) (by omega)
              lds hq50
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c52 => ?_
              have T52 : At (Bt s.mem p) _ (d50 + 13) := T51.lit (litk hB (hr.win (m := s.mem) (d := d50) hq50 8 16 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c52)) [116, 101, 100, 34, 58] (by decide) (by omega)
              refine wp_pure ?_
              show wp _ _ _ _
              nrm
              have hq53 := adq hq50 13 13 rfl
              opn
              refine wp_call ((numR_wp (s' := s50.dec) K (M50.same K rfl rfl) T52 hq53 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro s54 nn Ynn d54 Inn lnn T54 bz54 eq54 m54
              have M54 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s54 := m54
              have hr := K.rc.rd M54.ib.ff
              have hq54 : p + nw d54 = p + nw d54 := rfl
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              refine wp_ev (glb hA s54.mem 68719483392 (by decide) (by decide) (by decide)) ?_
              rw [eq54]
              try nrm
              obtain ⟨m55, st55, sq55, sc55, k55⟩ := M54.st K (i := 13) (by decide) (nw nn) (nw nn) (292058824704 + nw D.tys.length <<< (6 : Nat) + 52) rfl (lo_nw (by omega))
              refine wp_upd st55 ?_
              refine wp_gn (P := fun x => x.mem = m55 ∧ x.ffi = s54.ffi) ⟨rfl, rfl⟩ fun s55 hs55 => ?_
              have M55 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) 13 (nw nn)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s55 := k55 s55 hs55.1 hs55.2
              have hr := K.rc.rd M55.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              lds hq54
              opn
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c56 => ?_
              have T56 : At (Bt s.mem p) _ (d54 + 8) := T54.lit (lit8 hB (hr.win (m := s.mem) (d := d54) hq54 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c56)) [44, 34, 110, 117, 109, 80, 97, 114] (by decide) (by omega)
              lds hq54
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c57 => ?_
              have T57 : At (Bt s.mem p) _ (d54 + 13) := T56.lit (litk hB (hr.win (m := s.mem) (d := d54) hq54 8 16 rfl rfl (by omega)) 5 (by decide) (by decide) (Decidable.not_not.mp c57)) [97, 109, 115, 34, 58] (by decide) (by omega)
              refine wp_pure ?_
              show wp _ _ _ _
              nrm
              have hq58 := adq hq54 13 13 rfl
              opn
              refine wp_call ((numR_wp (s' := s55.dec) K (M55.same K rfl rfl) T57 hq58 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro s59 np Ynp d59 Inp lnp T59 bz59 eq59 m59
              have M59 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) 13 (nw nn)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s59 := m59
              have hr := K.rc.rd M59.ib.ff
              have hq59 : p + nw d59 = p + nw d59 := rfl
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              refine wp_ev (glb hA s59.mem 68719483392 (by decide) (by decide) (by decide)) ?_
              rw [eq59]
              try nrm
              obtain ⟨m60, st60, sq60, sc60, k60⟩ := M59.st K (i := 12) (by decide) (nw np) (nw np) (292058824704 + nw D.tys.length <<< (6 : Nat) + 48) rfl (lo_nw (by omega))
              refine wp_upd st60 ?_
              refine wp_gn (P := fun x => x.mem = m60 ∧ x.ffi = s59.ffi) ⟨rfl, rfl⟩ fun s60 hs60 => ?_
              have M60 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) 13 (nw nn)) 12 (nw np)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s60 := k60 s60 hs60.1 hs60.2
              have hr := K.rc.rd M60.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              lds hq59
              opn
              refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c61 => ?_
              have T61 : At (Bt s.mem p) _ (d59 + 8) := T59.lit (lit8 hB (hr.win (m := s.mem) (d := d59) hq59 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c61)) [44, 34, 116, 121, 112, 101, 34, 58] (by decide) (by omega)
              have hq62 := adq hq59 8 8 rfl
              opn
              refine wp_call ((numA_wp (s' := s60.dec) K (M60.same K rfl rfl) T61 hq62 ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro s63 t Yt d63 It lt T63 bz63 eq63 m63
              have M63 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, D.es, D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) 13 (nw nn)) 12 (nw np)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s63 := m63
              have hr := K.rc.rd M63.ib.ff
              have hq63 : p + nw d63 = p + nw d63 := rfl
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              refine wp_ev (glb hA s63.mem 68719483392 (by decide) (by decide) (by decide)) ?_
              rw [eq63]
              try nrm
              opn
              refine wp_call ((Mid.exp (s' := s63.dec) K (M63.same K rfl rfl) lt ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
              intro y s64 Xy uby m64 fq64
              have M64 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ [t]), D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) 13 (nw nn)) 12 (nw np)) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s64 := m64
              have hr := K.rc.rd M64.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              obtain ⟨m65, st65, sq65, sc65, k65⟩ := M64.st K (i := 1) (by decide) y y (292058824704 + nw D.tys.length <<< (6 : Nat) + 4) rfl (Nd.lo32_of uby)
              refine wp_upd st65 ?_
              refine wp_gn (P := fun x => x.mem = m65 ∧ x.ffi = s64.ffi) ⟨rfl, rfl⟩ fun s65 hs65 => ?_
              have M65 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ [t]), D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) 13 (nw nn)) 12 (nw np)) 1 y) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s65 := k65 s65 hs65.1 hs65.2
              have hr := K.rc.rd M65.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              obtain ⟨m66, st66, sq66, sc66, k66⟩ := M65.st K (i := 2) (by decide) y y (292058824704 + nw D.tys.length <<< (6 : Nat) + 8) rfl (Nd.lo32_of uby)
              refine wp_upd st66 ?_
              refine wp_gn (P := fun x => x.mem = m66 ∧ x.ffi = s65.ffi) ⟨rfl, rfl⟩ fun s66 hs66 => ?_
              have M66 : Mid C F s Ex J ⟨D.cts, D.rcs, D.tys, (D.es ++ [t]), D.nrl, D.rc, c38, c38⟩ 292058824704 D.tys.length (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (fun _ => 0) 8 (nw D.pc)) 9 (nw us.length)) 6 (nw c3)) 7 (nw ws.length)) 10 (flS 0 3 o3)) 10 (flS (flS 0 3 o3) 4 o4)) 10 (flS (flS (flS 0 3 o3) 4 o4) 2 o2)) 10 (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0)) 10 (flS (flS (flS (flS (flS 0 3 o3) 4 o4) 2 o2) 0 o0) 1 o1)) 11 (bW u)) 4 (nw c10)) 5 (nw ps.length)) 0 x) 13 (nw nn)) 12 (nw np)) 1 y) 2 y) ⟨[(c10, ps), (c3, ws), (D.pc, us)], 0, [], []⟩ s66 := k66 s66 hs66.1 hs66.2
              have hr := K.rc.rd M66.ib.ff
              try (refine wp_pure ?_; show wp _ _ _ _; try nrm)
              refine wp_ev (hr.b hq63 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c67 => ?_)
              have t67 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c67)
              have T67 : At (Bt s.mem p) _ (d63 + 1) := T63.bytes t67 (by decide) (by omega) rfl
              have hq68 := adq hq63 1 1 rfl
              refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
              rw [hq68]
              have MZ := M66.addT (t := ⟨⟨v, ps, t⟩, ws, ir, u, ix, nn, np, us, o0, o1, o2, o3, o4⟩) (o := c10) (c := c3) (a := D.pc) K hn ⟨Rx, nx, Xy, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, lnp, rfl, lnn⟩ (by simp) (by simp) (by simp) (s2 := ⟨upd1 s66.mem 292057776128 (nw D.tys.length + 1), s66.clock, s66.ffi⟩) rfl rfl
              refine hQ _ ⟨⟨v, ps, t⟩, ws, ir, u, ix, nn, np, us, o0, o1, o2, o3, o4⟩ _ _ c38 (type_txt IU IV o0 o1 o2 o3 o4 or u ir IP Iv Iix Inn Inp It) (by simpa only [arrT, List.append_assoc, List.cons_append, List.nil_append] using T67) (T67.le_z K.rc.z0) MZ
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.r_type_wp
