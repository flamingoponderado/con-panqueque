import ConPanqueque.Lift.Trial.PinPut

/-!
# Trial: the basis pins are written

**`bas_fill_wp`**: after `bas_fill` every row of the basis pins has what the text made.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The place of a value. -/
def pvlA (k : Nat) : W := 300647845888 + nw k <<< (2 : Nat)

theorem pvlA_nat {k : Nat} (h : k < 256) : (pvlA k).toNat = 300647845888 + 4 * k := by
  unfold pvlA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw64 (by omega), show (300647845888 : W).toNat = 300647845888 from rfl]; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The rows `rs` and the values `vs` are written. -/
structure BasI (R : RdC σ C X) (S : Sm) (s0 : St σ) (slot : Nat → Nat → Nat) (B : Nat) (P0 : SPar) (nn : Nat) (ty : Gh) (I : IdMap) (fs0 : State) (NE NL : Nat) (et : IdTable Expr) (lt : IdTable Level)
    (rs : List (Nat × Nat × Nat × Nat × Nat × Nat)) (vs : List (Nat × Nat)) (s : St σ) (P : SPar) (fs : State) : Prop where
  bs : Bs (R.nlw P.nm) S s slot B P nn ty I fs NE NL et lt
  nl : ∀ p ps, P0.nm p ps → P.nm p ps
  rows : ∀ r ∈ rs, ∃ t, et.get? r.2.2.1 = some t ∧ PinAt C P.nm s.mem fs.atoms B r.1 (S.ix r.2.1) (([r.2.2.2.2.1, r.2.2.2.2.2].take r.2.2.2.1).map fun j => R.f (S.ix j)) t
  vals : ∀ v ∈ vs, ∃ t w, et.get? v.2 = some t ∧ ld32 C s.mem (pvlA v.1) = some w ∧ Den C s.mem fs.atoms B w t
  out : ∀ q, ¬ PcW q → s.mem q = s0.mem q
  sf : SameF s0.ffi s.ffi
  atoms : fs0.atoms.Ext fs.atoms
  nodes : fs.nodes = fs0.nodes

variable {R : RdC σ C X} {S : Sm} {s0 s : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P0 P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs0 fs : State}
  {NE NL : Nat} {et : IdTable Expr} {lt : IdTable Level} {Q : W → St σ → Prop} {rs : List (Nat × Nat × Nat × Nat × Nat × Nat)} {vs : List (Nat × Nat)}

/-- The arguments that `pcv_put` can take. -/
def rowG (r : Nat × Nat × Nat × Nat × Nat × Nat) : Bool := decide (r.1 < 24 ∧ r.2.1 < 268435456 ∧ r.2.2.2.1 ≤ 2 ∧ r.2.2.2.2.1 < 268435456 ∧ r.2.2.2.2.2 < 268435456)

/-- **One more row.** -/
theorem basStep {Q : SR → St σ → Prop} {k : List W → PM σ SR} {us : List W} (h : BasI R S s0 slot B P0 nn ty I fs0 NE NL et lt rs [] s P fs) (r : Nat × Nat × Nat × Nat × Nat × Nat) (hg : rowG r = true) (hf : (rs.all fun x => decide (x.1 < 24 ∧ x.1 ≠ r.1)) = true)
    (ht : (et.get? r.2.2.1).isSome = true) (hK : ∀ s' P' fs', BasI R S s0 slot B P0 nn ty I fs0 NE NL et lt (r :: rs) [] s' P' fs' → wp (k us) Q X s') :
    wp (((Nm.l_pcv_put C (nw r.1) (nw r.2.1) (nw r.2.2.1) (nw r.2.2.2.1) (nw r.2.2.2.2.1) (nw r.2.2.2.2.2)).call (fun _ => PM.pure (SR.norm us)) PM.throw).seqS k) Q X s := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := of_decide_eq_true hg
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
  refine wp_seqS (wp_call ((pcv_put_wp (Q := fun _ s' => ∃ P' fs', PutP (R.nlw P.nm) S s.dec s' slot B _ P' nn ty I fs fs' NE NL et lt r.1 (S.ix r.2.1) (([r.2.2.2.2.1, r.2.2.2.2.2].take r.2.2.2.1).map fun j => R.f (S.ix j)) t)
    (h.bs.frame (s' := s.dec) (.refl _) (fun _ _ => rfl) fun _ _ => rfl) g1 g2 g4 g5 g3 ht fun s' P' fs' q => ⟨P', fs', q⟩).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ s' ⟨P', fs', q⟩
  refine wp_pure (hK s' P' fs' ?_)
  refine ⟨q.bs, fun p ps x => q.nl p ps (h.nl p ps x), fun x hx => ?_, (fun _ h => nomatch h), fun x hx => (q.out x hx).trans (h.out x hx), h.sf.trans q.sf, h.atoms.trans q.atoms, q.nodes.trans h.nodes⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨t, ht, q.row⟩
  · obtain ⟨t', a1, a2⟩ := h.rows x hx
    obtain ⟨b1, b2⟩ := of_decide_eq_true (List.all_eq_true.1 hf x hx)
    exact ⟨t', a1, q.old _ _ _ _ b1 b2 a2⟩

/-- **One more value.** -/
theorem valStep {Q : SR → St σ → Prop} {k : List W → PM σ SR} {us : List W} (h : BasI R S s0 slot B P0 nn ty I fs0 NE NL et lt rs vs s P fs) (v : Nat × Nat) (hg : v.1 < 256) (hr : (rs.all fun x => decide (x.1 < 24)) = true)
    (hf : (vs.all fun x => decide (x.1 < 256 ∧ x.1 ≠ v.1)) = true) (ht : (et.get? v.2).isSome = true) (hK : ∀ s' P', BasI R S s0 slot B P0 nn ty I fs0 NE NL et lt rs (v :: vs) s' P' fs → wp (k us) Q X s') :
    wp (((Nm.l_pval_put C (nw v.1) (nw v.2)).call (fun _ => PM.pure (SR.norm us)) PM.throw).seqS k) Q X s := by
  have hA := R.hA
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨g, hg', hgx⟩ := h.bs.ex.ex
  obtain ⟨xl, e⟩ := idR_lt hg' ht
  obtain ⟨w, x1, x2, x3⟩ := hgx _ xl
  have lim := h.bs.ex.lim
  have ex := xiA_nat (i := v.2) (by omega)
  have w32 : w.toNat < 2 ^ 32 := Txt.ld32_lt (by omega) x1
  have p0 := pvlA_nat hg
  have q0 := align8_toNat (pvlA v.1)
  refine wp_seqS (wp_call ?_)
  dsimp only [Nm.l_pval_put, Nm.s_pval_put]
  refine wp_ev (a := w) x1 ?_
  obtain ⟨m1, a0, a1, a2, a3⟩ := st32_frame (C := C) (m := s.mem) (a := pvlA v.1) w (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m1) a0 (wp_pure (wp_pure (hK _ { P with fe := m1 } ?_)))
  have ob : ∀ q : W, ¬ (300647845888 ≤ q.toNat ∧ q.toNat < 300647846912) → m1 q = s.mem q := fun q hq => a3 q (ne_of_toNat (by omega))
  have hden : ∀ w e, Den C s.mem fs.atoms B w e → Den C m1 fs.atoms B w e := den_more (.refl _) fun q q1 q2 => ob q (by omega)
  refine ⟨h.bs.frame (s' := ⟨m1, _, _⟩) (.refl _) (fun q hq => ob q fun x => hq (by unfold StW RkW; omega)) fun q hq => ob q (by omega), h.nl, fun x hx => ?_, fun x hx => ?_, fun q hq => (ob q fun x => hq (.inr (.inr (by omega)))).trans (h.out q hq), h.sf, h.atoms, h.nodes⟩
  · obtain ⟨t', c1, ⟨r1, ⟨q, r2, r3, r4⟩, ⟨w', r5, r6⟩, r7⟩⟩ := h.rows x hx
    have b1 : x.1 < 24 := of_decide_eq_true (List.all_eq_true.1 hr x hx)
    obtain ⟨p0', p4', p8', p12'⟩ := pcvA_nat (k := x.1) (by omega)
    have same : ∀ y : W, y.toNat % 4 = 0 → 300647841792 + 16 * x.1 ≤ y.toNat → y.toNat < 300647841792 + 16 * x.1 + 16 → ld32 C m1 y = ld32 C s.mem y := fun y y4 y1 y2 => by
      have := align8_toNat y
      exact ld32_congr y4 (ob _ (by omega))
    exact ⟨t', c1, (same _ (by omega) (by omega) (by omega)).trans r1, ⟨q, (same _ (by omega) (by omega) (by omega)).trans r2, r3, r4⟩, ⟨w', (same _ (by omega) (by omega) (by omega)).trans r5, hden _ _ r6⟩, (same _ (by omega) (by omega) (by omega)).trans r7⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨t, w, ht, a1.trans (congrArg some (lo32_of w32)), hden _ _ (e ▸ x2)⟩
    · obtain ⟨t', w', c1, c2, c3⟩ := h.vals x hx
      obtain ⟨b1, b2⟩ := of_decide_eq_true (List.all_eq_true.1 hf x hx)
      have := pvlA_nat b1
      exact ⟨t', w', c1, (a2 _ (by omega) (ne_of_toNat (by omega))).trans c2, hden _ _ c3⟩

/-- The values that `bas_fill` writes. -/
def basVs : List (Nat × Nat) := [(1, 230), (0, 229)]

set_option maxRecDepth 4000 in
/-- **`bas_fill`** -/
theorem bas_fill_wp (h : Bs R S s slot B P nn ty I fs NE NL et lt) (hr : (basR.all fun r => (et.get? r.2.2.1).isSome) = true) (hv : (basVs.all fun v => (et.get? v.2).isSome) = true)
    (hK : ∀ s' P' fs', BasI R S s slot B P nn ty I fs NE NL et lt basR.reverse basVs s' P' fs' → Q 0 s') : wp (Nm.l_bas_fill C) Q X s := by
  have hr : ∀ r ∈ basR, (et.get? r.2.2.1).isSome = true := List.all_eq_true.1 hr
  have hv : ∀ v ∈ basVs, (et.get? v.2).isSome = true := List.all_eq_true.1 hv
  dsimp only [Nm.l_bas_fill, Nm.s_bas_fill]
  refine wp_retS ?_
  have i0 : BasI R S s slot B P nn ty I fs NE NL et lt [] [] s P fs := ⟨⟨h.inv, h.name, rfl, h.tab, h.ix, h.z, h.nd, h.inj, h.kn, h.w0, h.ex, h.lv, h.cls⟩, fun _ _ x => x, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => rfl, .refl _, .refl _, rfl⟩
  refine basStep i0 (0, 14, 82, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s1 P1 f1 i1 => ?_
  refine basStep i1 (1, 15, 88, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s2 P2 f2 i2 => ?_
  refine basStep i2 (2, 17, 108, 2, 2, 16) rfl rfl (hr _ (by decide)) fun s3 P3 f3 i3 => ?_
  refine basStep i3 (3, 18, 124, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s4 P4 f4 i4 => ?_
  refine basStep i4 (4, 19, 138, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s5 P5 f5 i5 => ?_
  refine basStep i5 (5, 14, 141, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s6 P6 f6 i6 => ?_
  refine basStep i6 (6, 19, 150, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s7 P7 f7 i7 => ?_
  refine basStep i7 (7, 20, 152, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s8 P8 f8 i8 => ?_
  refine basStep i8 (8, 21, 161, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s9 P9 f9 i9 => ?_
  refine basStep i9 (9, 22, 179, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s10 P10 f10 i10 => ?_
  refine basStep i10 (10, 23, 186, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s11 P11 f11 i11 => ?_
  refine basStep i11 (11, 24, 187, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s12 P12 f12 i12 => ?_
  refine basStep i12 (12, 25, 191, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s13 P13 f13 i13 => ?_
  refine basStep i13 (13, 26, 203, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s14 P14 f14 i14 => ?_
  refine basStep i14 (14, 28, 205, 1, 2, 0) rfl rfl (hr _ (by decide)) fun s15 P15 f15 i15 => ?_
  refine basStep i15 (15, 29, 38, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s16 P16 f16 i16 => ?_
  refine basStep i16 (16, 30, 206, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s17 P17 f17 i17 => ?_
  refine basStep i17 (17, 32, 206, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s18 P18 f18 i18 => ?_
  refine basStep i18 (18, 33, 72, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s19 P19 f19 i19 => ?_
  refine basStep i19 (19, 34, 43, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s20 P20 f20 i20 => ?_
  refine basStep i20 (20, 35, 208, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s21 P21 f21 i21 => ?_
  refine basStep i21 (21, 36, 218, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s22 P22 f22 i22 => ?_
  refine basStep i22 (22, 37, 228, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s23 P23 f23 i23 => ?_
  refine basStep i23 (23, 6, 72, 0, 0, 0) rfl rfl (hr _ (by decide)) fun s24 P24 f24 i24 => ?_
  refine valStep i24 (0, 229) (by decide) rfl rfl (hv _ (by decide)) fun t1 T1 j1 => ?_
  refine valStep j1 (1, 230) (by decide) rfl rfl (hv _ (by decide)) fun t2 T2 j2 => ?_
  exact wp_pure (hK _ _ _ j2)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.bas_fill_wp
