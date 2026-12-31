import ConPanqueque.Lift.Trial.NmCopy

/-!
# Trial: `fe_name_intern`
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Big (home_bw or_bw bw bw_toNat)
open ConPanqueque.Lift.Blob (bw_pair)
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat pair_hi pair_lo pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- Where the bytes of the argument may be: in the pool, or outside of what interning writes. -/
def SrcAt (e : Nat) (a : W) : Cmpt → Prop
  | .str l => l.length ≤ 1073741824 ∧ ((a.toNat % 8 = 0 ∧ 118111600640 ≤ a.toNat ∧ a.toNat + l.length ≤ e) ∨ (69793218560 ≤ a.toNat ∧ a.toNat + l.length + 16 ≤ 115964116992) ∨ (119185342464 ≤ a.toNat ∧ a.toNat + l.length + 16 ≤ 172603998208))
  | .num _ => True

/-- What the watch scan of a new name must do. -/
def WatchK (C : Ctx) (X : MlS → W → St σ → Prop) (Q : W → St σ → Prop) (nn q : Nat) (a : W) : Cmpt → St σ → Prop
  | .num _, s => Q (nw nn) s
  | .str l, s => (q = 0 → wp (Nm.l_fe_watch C (nw nn) 0 a (nw l.length)) (fun _ s2 => Q (nw nn) s2) X s) ∧
      (q ≠ 0 → (s.mem (nmr q + 8) >>> (48 : Nat) = 0 → Q (nw nn) s) ∧ (s.mem (nmr q + 8) >>> (48 : Nat) ≠ 0 → wp (Nm.l_fe_watch C (nw nn) (s.mem (nmr q + 8) >>> (48 : Nat)) a (nw l.length)) (fun _ s2 => Q (nw nn) s2) X s))

theorem nw_inj' {i j : Nat} (h1 : i < 2 ^ 64) (h2 : j < 2 ^ 64) (h : nw i = nw j) : i = j := by
  have := congrArg BitVec.toNat h; rwa [nw64 h1, nw64 h2] at this

theorem SrcB.move {m m' : W → W} {a : W} {l : List UInt8} (h : SrcB C m a l) (o : ∀ q : W, a.toNat ≤ q.toNat + 7 → q.toNat < a.toNat + l.length → m' q = m q) : SrcB C m' a l := by
  refine ⟨h.rd, ?_⟩
  have e : nw a.toNat = a := by unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := h.rd.lt
  have t := ats_move (m := m) (m' := m') (a := a.toNat) (l := l) (by omega) (by rw [e]; exact h.txt) o
  rwa [e] at t

theorem lenW_num {c : Cmpt} (hc : ∀ l, c = .str l → l.length ≤ 1073741824) (h : c.lenW = 4294967295) : ∃ v, c = .num v := by
  cases c with
  | num v => exact ⟨v, rfl⟩
  | str l =>
    have := hc l rfl
    have h := congrArg BitVec.toNat (show nw l.length = 4294967295 from h)
    rw [nw64 (by omega), show (4294967295 : W).toNat = 4294967295 from rfl] at h; omega

theorem lenW_str {c : Cmpt} (h : c.lenW ≠ 4294967295) : ∃ l, c = .str l := by
  cases c with
  | num v => exact absurd rfl h
  | str l => exact ⟨l, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **Interning a name**: the prefix `q` and the component `c`. -/
theorem fe_name_intern_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {nn e : Nat} {K : Nat → Nat × Cmpt} {A : Nat → Nat} (hl : NmT C s.mem nn K A e) (hf : DropOk s.ffi relName)
    {q : Nat} (hq : q < nn) {a : W} {c : Cmpt} (hs : SrcC C s.mem a c) (hap : SrcAt e a c) {Q : W → St σ → Prop}
    (hold : ∀ s' j, 1 ≤ j → j < nn → K j = (q, c) → NmF s s' nn → NmT C s'.mem nn K A e → Q (nw j) s')
    (hnew : ∀ s' a' e', (∀ j, 1 ≤ j → j < nn → K j ≠ (q, c)) → nn < 2 ^ 27 → NmF s s' nn → s'.mem (nmr nn + 8) = nw a' → (∀ l, c = .str l → a' % 8 = 0) →
      NmT C s'.mem (nn + 1) (fun i => if i = nn then (q, c) else K i) (fun i => if i = nn then a' else A i) e' → WatchK C X Q nn q (nw a') c s') :
    wp (Nm.l_fe_name_intern C (nw q) a c.lenW) Q X s := by
  have hN1 := hl.n0; have hN2 := hl.n1; have hE0 := hl.e0; have hE1 := hl.e1; have hE2 := hl.e2
  have hL := layN hA
  have hal : ∀ q : W, (align8 q).toNat = q.toNat / 8 * 8 := align8_toNat
  have hcl : ∀ l, c = .str l → l.length ≤ 1073741824 := fun l h => by subst h; exact hap.1
  dsimp only [Nm.l_fe_name_intern, Nm.s_fe_name_intern]
  refine wp_retS (wp_seqS ?_)
  refine hash_wp hs (nmW0 q c * 11400714819323198485) (nmW0 q c) (nw q) fun s1 m1 f1 => ?_
  obtain ⟨_, c1, _⟩ := s1
  dsimp only at m1 f1
  subst m1 f1
  obtain ⟨z1, hz1⟩ : ∃ z, z = hsC (nmW0 q c * 11400714819323198485) c := ⟨_, rfl⟩
  have hzh : ((z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161) >>> (32 : Nat) = nhash q c := by rw [hz1]; rfl
  rw [← hz1]
  show wp _ _ _ _
  simp only [List.getD_cons_zero, List.set_cons_zero]
  rw [hzh]
  obtain ⟨h', hh'⟩ : ∃ h', h' = (z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161 := ⟨_, rfl⟩
  rw [← hh']
  -- room in the index
  obtain ⟨ib, b, nb, bits, slots, L, hR, hlm, hld, hL3, hcnt, hP⟩ := hl.tab
  have q26 := hR.le; have q3 := hR.lo; have qi := hR.il
  have pwb : 2 ^ bits ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by omega)
  have pb : 2 ^ bits = 4 * 2 ^ (bits - 2) := by rw [show bits = (bits - 2) + 2 by omega, Nat.pow_add, Nat.add_sub_cancel, Nat.mul_comm]
  have vo : ∀ k : W, k ≠ aN + 32 → ∀ v, upd1 s.mem (aN + 32) v k = s.mem k := fun k hk v => upd1_ne _ _ hk
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans (congrArg some ((vo _ (by decide) _).symm.trans hR.desc.d3)))
    (wp_ev (a := BitVec.ofNat 64 L) ((hL.rd _ (k := 32) (by decide) (by decide)).trans (congrArg some hlm)) (wp_popS ?_))
  refine wp_seqI (fun vs s' => vs = [nhash q c, h', nmW0 q c, nw q, a, c.lenW] ∧ SameF s.ffi s'.ffi ∧ (∀ q, ¬ T8.Own aN pN 28 q → s'.mem q = s.mem q) ∧
    ∃ b nb bits slots L, T8.Rep C (upd1 s'.mem (aN + 32) (BitVec.ofNat 64 (2 ^ (bits - 1)))) aN pN 28 ib b nb bits slots ∧ s'.mem (aN + 32) = BitVec.ofNat 64 L ∧ OA.load slots < L ∧ L ≤ 3 * 2 ^ (bits - 2) ∧ nn - 1 = OA.load slots ∧
      ∀ x, (∃ i, 1 ≤ i ∧ i < nn ∧ x = bw (nhash (K i).1 (K i).2).toNat i) ↔ ∃ j : Nat, slots[j]? = some (some x)) ?_ ?_
  · refine wp_ite (fun _ => wp_seqS ?_) fun q => wp_pure ⟨rfl, .refl _, fun _ _ => rfl, b, nb, bits, slots, L, hR, hlm, ?_, hL3, hcnt, hP⟩
    · refine wp_call ((T8.itab_grow_lim (s := St.dec ⟨s.mem, c1, s.ffi⟩) hX hL hR (fun k hk => (vo k hk _).symm) (by omega) hf).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ ⟨m2, c2, f2⟩ ⟨y1, ⟨B, sl, yB, y2, y3, y4⟩, y5⟩
      have y2 : T8.Rep C m2 aN pN 28 ib nb b B sl := y2
      have B1 := y2.le
      have B2 : bits + 1 ≤ B := by
        have h := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp yB; omega
      refine wp_pure ?_
      show wp _ _ _ _
      refine wp_ev (a := BitVec.ofNat 64 B) ((hL.rd m2 (k := 56) (by decide) (by decide)).trans (congrArg some y2.desc.d7)) ?_
      have e2 : (BitVec.ofNat 64 B - 2).toNat = B - 2 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (2 : W).toNat = 2 from rfl]; omega
      have p1 : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by rw [show B - 1 = (B - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have p3 : 2 ^ bits = 4 * 2 ^ (bits - 2) := by rw [show bits = (bits - 2) + 2 by omega, Nat.pow_add, Nat.add_sub_cancel, Nat.mul_comm]
      have p0 : 0 < 2 ^ (bits - 2) := Nat.two_pow_pos _
      refine wp_g (by rw [e2]; omega) ?_
      rw [e2]
      refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, y1, fun k hk => (upd1_ne _ _ fun z => hk (by rw [z]; exact .inl (by decide))).trans (y5 k hk),
        nb, b, B, sl, 3 * 2 ^ (B - 2), ?_, ?_, by omega, Nat.le_refl _, by omega, fun x => (hP x).trans (y4 x).symm⟩)
      · refine y2.frame hL fun k _ => ?_
        by_cases ck : k = aN + 32
        · rw [ck, upd1_self]; exact y2.desc.d4.symm
        · rw [upd1_ne _ _ ck]; exact upd1_ne _ _ ck
      · refine (upd1_self m2 (aN + 32) ((3 : W) <<< (B - 2))).trans ?_
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; rfl
    · have q : ¬ (BitVec.ofNat 64 L).toNat ≤ (BitVec.ofNat 64 (OA.load slots)).toNat := q
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at q; omega
  clear hR hld hcnt hP hlm hL3 pwb pb q26 q3 qi
  clear b nb bits slots L
  rintro vs ⟨m1, c2, f1⟩ ⟨rfl, hf1, hm1, b, nb, bits, slots, L, hR, hlm, hld, hL3, hcnt, hP⟩
  have hm1 : ∀ q, ¬ T8.Own aN pN 28 q → m1 q = s.mem q := hm1
  have hf1 : SameF s.ffi f1 := hf1
  have hR : T8.Rep C (upd1 m1 (aN + 32) (BitVec.ofNat 64 (2 ^ (bits - 1)))) aN pN 28 ib b nb bits slots := hR
  have hlm : m1 (aN + 32) = BitVec.ofNat 64 L := hlm
  have q26 := hR.le; have q3 := hR.lo; have qi := hR.il
  have pwb : 2 ^ bits ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by omega)
  have pb : 2 ^ bits = 4 * 2 ^ (bits - 2) := by rw [show bits = (bits - 2) + 2 by omega, Nat.pow_add, Nat.add_sub_cancel, Nat.mul_comm]
  have p2 : 2 ≤ 2 ^ (bits - 2) := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have vo : ∀ k : W, k ≠ aN + 32 → ∀ v, upd1 m1 (aN + 32) v k = m1 k := fun k hk v => upd1_ne _ _ hk
  have hl1 : NmT C m1 nn K A e := hl.move (fun q _ hq => hm1 q hq) ⟨ib, b, nb, bits, slots, L, hR, hlm, Nat.le_of_lt hld, hL3, hcnt, hP⟩
  have hF1 : ∀ c, NmF s ⟨m1, c, f1⟩ nn := fun c => ⟨hf1, fun q hq => hm1 q fun z => hq (.inr (.inr (.inl z))), fun i hi => hm1 _ fun z => by
    have := ownN z; have := nmr_nat (i := i) (by omega); omega⟩
  have hs1 : SrcC C m1 a c := by
    cases c with
    | num v => exact hs
    | str l => exact ⟨hs.1.move fun k k1 k2 => hm1 k fun z => by
        have := ownN z; have := hap.2; omega, hs.2⟩
  simp only [List.getD_cons_zero]
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev ((hL.rd0 m1).trans (congrArg some ((vo _ (by decide) _).symm.trans hR.desc.d0)))
    (wp_ev ((hL.rd m1 (k := 8) (by decide) (by decide)).trans (congrArg some ((vo _ (by decide) _).symm.trans hR.desc.d1))) ?_)
  refine wp_ite (fun _ => ?_) fun hn => absurd (by rw [hsh]; omega) hn
  rw [hsh]
  -- the word of the name, if it were new
  have hhl : (nhash q c).toNat < 2 ^ 32 := nhash_lt q c
  have hhi : ∀ i, (nhash (K i).1 (K i).2).toNat < 2 ^ 32 := fun i => nhash_lt _ _
  obtain ⟨H, hH⟩ : ∃ H, H = nhash q c := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = pair (nhash q c) (nw nn) := ⟨_, rfl⟩
  have nwl : ∀ {i}, i < 2 ^ 32 → (nw i).toNat < 2 ^ 32 := fun {i} hi => by rw [nw64 (by omega)]; exact hi
  have bp : ∀ i, i < nn → bw (nhash (K i).1 (K i).2).toNat i = pair (nhash (K i).1 (K i).2) (nw i) := fun i hi => bw_pair (hhi i) (by omega)
  have hhm : b + nhash q c <<< (32 : Nat) >>> (64 - bits) <<< (3 : Nat) = T8.s8 b (T8.home8 bits x0) := by
    have := home_bw (h := (nhash q c).toNat) (i := nn) (bits := bits) hhl (by omega) (by omega) b
    rw [bw_pair hhl (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [hx0]; exact this
  rw [hhm]
  -- the entry of an equal name
  let E : W → Prop := fun y => ∃ j, 1 ≤ j ∧ j < nn ∧ y = pair (nhash (K j).1 (K j).2) (nw j) ∧ K j = (q, c)
  have hE : ∀ i, 1 ≤ i → i < nn → (E (pair (nhash (K i).1 (K i).2) (nw i)) ↔ K i = (q, c)) := fun i i0 i1 => by
    constructor
    · rintro ⟨j, j0, j1, e, h⟩
      obtain rfl : i = j := nw_inj (by omega) (by omega) (pair_inj (hhi i) (nwl (by omega)) (hhi j) (nwl (by omega)) e).2
      exact h
    · exact fun h => ⟨i, i0, i1, rfl, h⟩
  have hnw : ∀ (j : Nat) y, slots[j]? = some (some y) → y ≠ x0 := fun j y hy e => by
    obtain ⟨i, i0, i1, e2⟩ := (hP y).mpr ⟨j, hy⟩
    rw [e, hx0, bp i i1] at e2
    have := nw_inj (by omega) (by omega) (pair_inj hhl (nwl (by omega)) (hhi i) (nwl (by omega)) e2).2
    omega
  have hI : OA.Inv (fun y => open Classical in if E y then x0 else y) (T8.home8 bits) slots := by
    refine @retag _ _ hR.inv x0 E (fun _ => Classical.propDecidable _) ?_ ?_ fun j q => hnw j x0 q rfl
    · rintro y ⟨j, j0, j1, rfl, h1⟩
      rw [h1, hx0]; exact home_pair hhl (by omega) (by omega) (by omega)
    · rintro y y' ⟨j, j0, j1, rfl, h1⟩ ⟨j', j0', j1', rfl, h1'⟩
      rw [hl.dis j j' j0 j1 j0' j1' (h1.trans h1'.symm)]
  refine wp_popS (wp_seqI (fun vs s' => ∃ j, slots[j]? = some none ∧ OA.put id (T8.home8 bits) slots x0 = slots.set j (some x0) ∧
    (∀ i, 1 ≤ i → i < nn → K i ≠ (q, c)) ∧
    vs = [T8.s8 b j, nhash q c, h', nmW0 q c, nw q, a, c.lenW] ∧ s'.mem = m1 ∧ s'.ffi = f1) ?_ ?_)
  · have hk0 : (open Classical in if E x0 then x0 else x0) = x0 := by split <;> rfl
    refine wp_probeC hI x0 (fun j => [T8.s8 b j, nhash q c, h', nmW0 q c, nw q, a, c.lenW]) (fun s' => s'.mem = m1 ∧ s'.ffi = f1) ?_ ⟨rfl, rfl⟩
    rintro j o ⟨m2, c3, f2⟩ ⟨e1, e2⟩ ho hprobe
    obtain rfl : m2 = m1 := e1
    obtain rfl : f2 = f1 := e2
    have hj := T8.lt_len hR ho
    obtain ⟨a32, nd1⟩ := hR.sides.slot hL (j := j) (by omega)
    have pNn : pN.toNat = 172603998208 := rfl
    have aNn : (aN + 32).toNat = 68719482912 := rfl
    have hkey : m2 (T8.s8 b j) = T8.sw o := (vo _ (ne_of_toNat (by rw [aNn]; have := (hR.sides.facts hL).2.2.1; omega)) _).symm.trans (hR.key j o ho)
    refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
    simp only [List.getD_cons_zero]
    refine wp_ev (a := T8.sw o) (by show ld64 C m2 (T8.s8 b j) = _; rw [ld64, ite_eq_left nd1, hkey]) (wp_popS ?_)
    cases o with
    | none =>
      refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun hn => absurd rfl hn)
      have hpr := hprobe fun _ e => nomatch e
      have hno : ∀ (j : Nat) y, slots[j]? = some (some y) → ¬ E y := fun j' y hy hEy => by
        have := OA.probe_hit hI hy
        simp only [hEy, ite_true] at this
        rw [this] at hpr
        exact nomatch (Prod.mk.inj (Option.some.inj hpr)).2
      refine ⟨j, ho, ?_, fun i i0 i1 q => ?_, rfl, rfl, rfl⟩
      · unfold OA.put
        rw [probe_same (key' := fun y => open Classical in if E y then x0 else y) (fun j' y hy => by
          dsimp only [id]; rw [ite_eq_right (hno j' y hy)])]
        dsimp only [id]
        rw [hpr]
      · obtain ⟨j', hj'⟩ := (hP _).mp ⟨i, i0, i1, rfl⟩
        rw [bp i i1] at hj'
        exact hno j' _ hj' ((hE i i0 i1).mpr q)
    | some y =>
      obtain ⟨i, i0, i1, ey⟩ := (hP y).mpr ⟨j, ho⟩
      obtain rfl : y = pair (nhash (K i).1 (K i).2) (nw i) := ey.trans (bp i i1)
      obtain ⟨Y, hY⟩ : ∃ Y, Y = pair (nhash (K i).1 (K i).2) (nw i) := ⟨_, rfl⟩
      have yhi : Y >>> (32 : Nat) = nhash (K i).1 (K i).2 := by rw [hY]; exact pair_hi (hhi i) (nwl (by omega))
      have ylo : Y &&& 4294967295 = nw i := by rw [hY]; exact pair_lo (hhi i) (nwl (by omega))
      have hEY : E Y ↔ K i = (q, c) := by rw [hY]; exact hE i i0 i1
      rw [← hY] at ho ⊢
      refine wp_seqS (wp_ite (fun e => absurd ho (by rw [show Y = 0 from e]; exact hR.ne j)) fun _ => wp_pure ?_)
      show wp _ _ _ _
      have sw1 : T8.sw (some Y) = Y := rfl
      simp only [List.getD_cons_zero, List.getD_cons_succ, sw1]
      refine wp_seqI (fun vs s' => vs = [Y, T8.s8 b j, nhash q c, h', nmW0 q c, nw q, a, c.lenW] ∧ s'.mem = m2 ∧ s'.ffi = f2 ∧ K i ≠ (q, c)) ?_ ?_
      · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, rfl, rfl, fun h1 => q (by rw [yhi, h1])⟩
        rw [ylo]
        obtain ⟨n1, n2⟩ := nmr_nat (i := i) (by omega)
        refine wp_ev (a := nmW0 (K i).1 (K i).2) (by show ld64 C m2 (nmr i) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega)), hl1.w0 i i0 i1]) ?_
        refine wp_ite (fun q' => ?_) fun q' => wp_pure ⟨rfl, rfl, rfl, fun h1 => q' (by rw [h1])⟩
        have hat := hl1.at_ i i0 i1
        have hcl' : ∀ l, (K i).2 = .str l → l.length ≤ 1073741824 := fun l h => by rw [h] at hat; exact hat.1
        have hpri := hl1.pr i i0 i1
        obtain ⟨hpre, hlen⟩ := nmW0_inj (by omega) (by omega) (fun l h => by have := hcl' l h; omega) (fun l h => by have := hcl l h; omega) (show nmW0 (K i).1 (K i).2 = nmW0 q c from q')
        have hKi : (K i).2 = c → K i = (q, c) := fun h => Prod.ext hpre h
        refine wp_ev (a := m2 (nmr i + 8)) (by show ld64 C m2 (nmr i + 8) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega))]) ?_
        rw [hl1.w1 i i0 i1]
        refine wp_ite (fun h => ?_) fun h => ?_
        · obtain ⟨v, rfl⟩ := lenW_num hcl h
          obtain ⟨v', hv'⟩ := lenW_num hcl' (hlen.trans h)
          rw [hv'] at hat
          obtain ⟨ha1, ha2⟩ := hs1
          refine wp_ite (fun g => wp_pure (hold ⟨m2, _, f2⟩ i i0 i1 (hKi ?_) (hF1 _) hl1)) fun g => wp_pure ⟨rfl, rfl, rfl, fun z => g ?_⟩
          · have g : nw (A i) = nw v := g.trans ha1
            rw [hv', ← hat.1, nw_inj' (by have := hat.1; have := hat.2; omega) (by omega) g]
          · have z : (K i).2 = .num v := congrArg Prod.snd z
            rw [hv'] at z
            show nw (A i) = a
            rw [hat.1, ha1, Cmpt.num.inj z]
        · obtain ⟨l, rfl⟩ := lenW_str h
          obtain ⟨l', hl'⟩ := lenW_str (c := (K i).2) (by rw [hlen]; exact h)
          rw [hl'] at hat hlen
          obtain ⟨t1, t2, t3, t4⟩ := hat
          have l30 := hcl l rfl
          have ll : l.length = l'.length := (nw_inj' (by omega) (by omega) (show nw l'.length = nw l.length from hlen)).symm
          refine wp_popS (wp_seqI (fun vs s' => ∃ jj g, vs = [g, jj, nw (A i), nw i, Y, T8.s8 b j, nhash q (.str l), h', nmW0 q (.str l), nw q, a, nw l.length] ∧
            s'.mem = m2 ∧ s'.ffi = f2 ∧ ((g = 1 ∧ l = l') ∨ (g = 0 ∧ l ≠ l'))) ?_ ?_)
          · refine wp_cmpB (p := a) (q := nw (A i)) (l := l) (l' := l') (fun k hk => ?_) (fun k hk => ?_) ll (by omega) (fun jj g => [g, jj, nw (A i), nw i, Y, T8.s8 b j, nhash q (.str l), h', nmW0 q (.str l), nw q, a, nw l.length]) 1
              (fun jj g s => rfl) (fun jj g => rfl) (fun jj g => rfl) (fun e jj c => ⟨jj, 1, rfl, rfl, rfl, .inl ⟨rfl, e⟩⟩) (fun e jj c => ⟨jj, 0, rfl, rfl, rfl, .inr ⟨rfl, e⟩⟩)
            · rw [← hs1.1.bt hk]; exact hs1.1.rd.b rfl (by omega)
            · have := t4 k (by omega)
              rw [Nat.zero_add] at this
              rw [lb_in (by omega), ← this]
              have e1 := off_nat (p := nw (A i)) (k := k) (by rw [nw64 (by omega)]; omega)
              rw [nw64 (by omega)] at e1
              have := hal (nw (A i) + nw k)
              exact ld8_bt m2 (hA _ (by omega) (by omega) (by omega))
          · rintro vs ⟨m3, c4, f3⟩ ⟨jj, g, rfl, e1, e2, hor⟩
            obtain rfl : m3 = m2 := e1
            obtain rfl : f3 = f2 := e2
            rcases hor with ⟨rfl, hll⟩ | ⟨rfl, hll⟩
            · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ?_
              exact hold ⟨m3, _, f3⟩ i i0 i1 (hKi (by rw [hl', hll])) (hF1 _) hl1
            · exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, rfl, fun z => hll (Cmpt.str.inj (hl'.symm.trans (congrArg Prod.snd z))).symm⟩) fun q => absurd rfl q
      · rintro vs ⟨m3, c4, f3⟩ ⟨rfl, e1, e2, hneq⟩
        obtain rfl : m3 = m2 := e1
        obtain rfl : f3 = f2 := e2
        have hkey : (open Classical in if E Y then x0 else Y) ≠ x0 := by
          rw [ite_eq_right fun q => hneq (hEY.mp q)]; exact hnw j _ ho
        have hpf := hL.fits
        obtain ⟨f1', f2', f3', f4', f5', f6', f7'⟩ := hR.sides.facts hL
        obtain ⟨x1, x2⟩ := T8.s8_next (b := b) (bits := bits) (i := j) (by omega) hj
        refine wp_ev ((hL.rd m3 (k := 16) (by decide) (by decide)).trans (congrArg some ((vo _ (by decide) _).symm.trans hR.desc.d2))) ?_
        refine wp_ite (fun hq => wp_ev ((hL.rd0 m3).trans (congrArg some ((vo _ (by decide) _).symm.trans hR.desc.d0))) (wp_pure ?_)) fun hq => wp_pure ?_
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, nhash q c, h', nmW0 q c, nw q, a, c.lenW]) (x1 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, nhash q c, h', nmW0 q c, nw q, a, c.lenW]) (x2 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
  -- a new name
  rintro vs ⟨m2, c3, f2⟩ ⟨j, hj, hput, hmiss, rfl, e1, e2⟩
  obtain rfl : m2 = m1 := e1
  obtain rfl : f2 = f1 := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have G1 : (68719476784 : W).toNat = 68719476784 := rfl
  have G2 : (68719483416 : W).toNat = 68719483416 := rfl
  have cG1 : C.dom 68719476784 = true := hA _ (by decide) (by decide) (by decide)
  have cG2 : C.dom 68719483416 = true := hA _ (by decide) (by decide) (by decide)
  refine wp_ev (a := nw nn) (by show ld64 C m2 68719476784 = _; rw [ld64, ite_eq_left cG1, hl1.cn]) ?_
  refine wp_ite (fun _ => wp_throw (hX _)) fun q0 => ?_
  have h27 : nn < 2 ^ 27 := by
    have q0 : ¬ (134217728 : W).toNat ≤ (nw nn).toNat := q0
    rw [nw64 (by omega), show (134217728 : W).toNat = 134217728 from rfl] at q0; omega
  refine wp_popS (wp_seqI (fun vs s' => ∃ a' e', vs = [nw nn, T8.s8 b j, nhash q c, h', nmW0 q c, nw q, nw a', c.lenW] ∧ s'.ffi = f2 ∧ e ≤ e' ∧ e' % 8 = 0 ∧ e' ≤ 119185342464 ∧ s'.mem 68719483416 = nw e' ∧ CmpAt s'.mem e' a' c ∧ (∀ l, c = .str l → a' % 8 = 0) ∧
    ∀ q : W, q ≠ 68719483416 → (q.toNat < e ∨ 119185342464 ≤ q.toNat) → s'.mem q = m2 q) ?_ ?_)
  · refine wp_ite (fun h => ?_) fun h => ?_
    · obtain ⟨l, rfl⟩ := lenW_str h
      obtain ⟨hs2, l32⟩ := hs1
      obtain ⟨l30, hap⟩ := hap
      have alt := hs2.rd.lt
      have ae : nw a.toNat = a := by unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      refine wp_ite (fun g => ?_) fun g => ?_
      · -- copied
        have hout : a.toNat + l.length + 16 ≤ 115964116992 ∨ 119185342464 ≤ a.toNat := by
          rcases hap with h | h | h
          · have g : (1073741824 : W).toNat ≤ (a - 118111600640).toNat := g
            rw [BitVec.toNat_sub, show (118111600640 : W).toNat = 118111600640 from rfl, show (1073741824 : W).toNat = 1073741824 from rfl] at g; omega
          · exact .inl (by omega)
          · exact .inr (by omega)
        refine wp_ev (a := nw e) (by show ld64 C m2 68719483416 = _; rw [ld64, ite_eq_left cG2, hl1.pf]) ?_
        refine wp_ite (fun _ => wp_throw (hX _)) fun q1 => ?_
        have hroom : e + l.length + 16 < 119185342464 := by
          have q1 : ¬ (119185342464 : W).toNat ≤ (nw e + nw l.length + 16).toNat := q1
          rw [BitVec.toNat_add, BitVec.toNat_add, nw64 (by omega), nw64 (by omega), show (119185342464 : W).toNat = 119185342464 from rfl, show (16 : W).toNat = 16 from rfl] at q1; omega
        have eE := nw64 (k := e) (by omega)
        refine wp_popS (wp_seqS (wp_popS ?_))
        refine copy8_wp hA (s := ⟨m2, c3, f2⟩) hs2 (o := nw e) (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ fun jj s3 f3 t3 o3 => ?_
        obtain ⟨m3, c4, _⟩ := s3
        dsimp only at f3 t3 o3
        subst f3
        rw [eE] at o3
        show wp _ _ _ _
        simp only [List.tail_cons, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
        obtain ⟨e', he', e1', e2', e3'⟩ : ∃ e', nw e + nw l.length + 7 &&& 18446744073709551608 = nw e' ∧ e' % 8 = 0 ∧ e + l.length ≤ e' ∧ e' ≤ e + l.length + 7 := by
          refine ⟨(e + l.length + 7) / 8 * 8, ?_, by omega, by omega, by omega⟩
          rw [nw_add e l.length 7 |> fun _ => show nw e + nw l.length + 7 = nw (e + l.length + 7) from by rw [show nw (e + l.length + 7) = nw (e + l.length) + 7 from BitVec.ofNat_add _ 7, show nw (e + l.length) = nw e + nw l.length from BitVec.ofNat_add _ _], al_eq]
          exact BitVec.eq_of_toNat_eq (by rw [hal, nw64 (by omega), nw64 (by omega)])
        rw [he']
        refine wp_st64 cG2 (wp_pure ⟨e, e', rfl, rfl, by omega, e1', by omega, upd1_self m3 68719483416 (nw e'), ⟨l30, by omega, by omega, ?_⟩, fun _ _ => hE1, fun q q1 q2 => (upd1_ne _ _ q1).trans (o3 q (by omega))⟩)
        exact ats_move (m := m3) (by omega) t3 fun q q1 q2 => upd1_ne _ _ (ne_of_toNat (by omega))
      · -- there already
        have hin : a.toNat % 8 = 0 ∧ 118111600640 ≤ a.toNat ∧ a.toNat + l.length ≤ e := by
          rcases hap with h | h | h
          · exact h
          all_goals
            exfalso; refine g ?_
            show (1073741824 : W).toNat ≤ (a - 118111600640).toNat
            rw [BitVec.toNat_sub, show (118111600640 : W).toNat = 118111600640 from rfl, show (1073741824 : W).toNat = 1073741824 from rfl]; omega
        exact wp_pure ⟨a.toNat, e, by rw [ae], rfl, Nat.le_refl _, hE1, hE2, hl1.pf, ⟨l30, hin.2.1, hin.2.2, by rw [ae]; exact hs2.txt⟩, fun _ _ => hin.1, fun _ _ _ => rfl⟩
    · obtain ⟨v, rfl⟩ := lenW_num hcl (Decidable.not_not.mp h)
      exact wp_pure ⟨v, e, by rw [hs1.1], rfl, Nat.le_refl _, hE1, hE2, hl1.pf, ⟨rfl, hs1.2⟩, (fun _ h => nomatch h), fun _ _ _ => rfl⟩
  rintro vs ⟨m4, c4, f3⟩ ⟨a', e', rfl, e3, g1, g2, g3, g4, g5, g8, g6⟩
  obtain rfl : f3 = f2 := e3
  have g4 : m4 68719483416 = nw e' := g4
  have g5 : CmpAt m4 e' a' c := g5
  have g6 : ∀ q : W, q ≠ 68719483416 → (q.toNat < e ∨ 119185342464 ≤ q.toNat) → m4 q = m2 q := g6
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨r1, r2⟩ := nmr_nat (i := nn) (by omega)
  obtain ⟨m5, hm5⟩ : ∃ m5, m5 = upd1 (upd1 (upd1 m4 (nmr nn) (nmW0 q c)) (nmr nn + 8) (nw a')) 68719476784 (nw nn + 1) := ⟨_, rfl⟩
  have o5 : ∀ k : W, k ≠ nmr nn → k ≠ nmr nn + 8 → k ≠ 68719476784 → m5 k = m4 k := fun k k1 k2 k3 => by rw [hm5, upd1_ne _ _ k3, upd1_ne _ _ k2, upd1_ne _ _ k1]
  have o5' : ∀ k : W, (k.toNat < 115964116992 ∨ 118111600640 ≤ k.toNat) → k ≠ 68719476784 → m5 k = m4 k := fun k k1 k2 => o5 k (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) k2
  have hR5 : T8.Rep C (upd1 m5 (aN + 32) (BitVec.ofNat 64 (2 ^ (bits - 1)))) aN pN 28 ib b nb bits slots := hR.frame hL fun k hk => by
    by_cases ck : k = aN + 32
    · rw [ck, upd1_self, upd1_self]
    · have := ownN hk
      rw [upd1_ne _ _ ck, upd1_ne _ _ ck, o5' k (by omega) (ne_of_toNat (by omega)), g6 k (ne_of_toNat (by omega)) (by omega)]
  have x00 : x0 ≠ 0 := fun e => by
    have := congrArg BitVec.toNat (hx0.symm.trans e)
    rw [pair_toNat hhl (nwl (by omega)), nw64 (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  obtain ⟨hR7, hl7, hA7⟩ := hR5.insertLim hL (by omega) x00 hj hput hnw
  have hjb : j < 2 ^ 28 := by have := T8.lt_len hR hj; omega
  obtain ⟨s1', nd1⟩ := hR.sides.slot hL hjb
  have pNn : pN.toNat = 172603998208 := rfl
  have aNn : (aN + 32).toNat = 68719482912 := rfl
  have aN4 : (aN + 24).toNat = 68719482904 := rfl
  have sb1 : 172603998208 ≤ (T8.s8 b j).toNat ∧ (T8.s8 b j).toNat < 176898965504 := by
    obtain ⟨-, -, b1', -, b3', -⟩ := hR.sides.facts hL
    have hpf := hL.fits; omega
  have hld1 : BitVec.ofNat 64 (OA.load slots) + 1 = BitVec.ofNat 64 (OA.load slots + 1) := by rw [BitVec.ofNat_add]; rfl
  refine wp_st64 (hA _ (by show (nmr nn).toNat % 8 = 0; omega) (by show _ ≤ (nmr nn).toNat; omega) (by show (nmr nn).toNat < _; omega)) ?_
  refine wp_st64 (hA _ (by show (nmr nn + 8).toNat % 8 = 0; omega) (by show _ ≤ (nmr nn + 8).toNat; omega) (by show (nmr nn + 8).toNat < _; omega)) (wp_st64 cG1 ?_)
  show wp (PM.upd (fun x => st64 C x (T8.s8 b j) (nhash q c <<< (32 : Nat) ||| nw nn)) _) _ _ ⟨upd1 (upd1 (upd1 m4 (nmr nn) (nmW0 q c)) (nmr nn + 8) (nw a')) 68719476784 (nw nn + 1), _, _⟩
  rw [← hm5, show nhash q c <<< (32 : Nat) ||| nw nn = x0 from hx0.symm]
  refine wp_st64 nd1 ?_
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans (congrArg some ((upd1_ne _ _ (ne_of_toNat (by show (aN + 24).toNat ≠ _; omega))).trans
    ((upd1_ne m5 _ (show aN + 24 ≠ aN + 32 by decide)).symm.trans hR5.desc.d3)))) ?_
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  obtain ⟨m9, hm9⟩ : ∃ m9, m9 = upd1 (upd1 m5 (T8.s8 b j) x0) (aN + 24) (BitVec.ofNat 64 (OA.load slots + 1)) := ⟨_, rfl⟩
  show wp _ _ _ ⟨upd1 (upd1 m5 (T8.s8 b j) x0) (aN + 24) (BitVec.ofNat 64 (OA.load slots) + 1), _, _⟩
  rw [hld1, ← hm9]
  have o9 : ∀ k : W, k ≠ T8.s8 b j → k ≠ aN + 24 → m9 k = m5 k := fun k k1 k2 => by rw [hm9, upd1_ne _ _ k2, upd1_ne _ _ k1]
  have ow : ∀ k : W, ¬ T8.Own aN pN 28 k → m9 k = m5 k := fun k hk => o9 k (fun z => hk (by rw [z]; exact .inr (by omega))) fun z => hk (by rw [z]; exact .inl (by decide))
  -- the words of the rows and the bytes
  have st : ∀ k : W, 115964116992 ≤ k.toNat → k.toNat < 119185342464 → k ≠ nmr nn → k ≠ nmr nn + 8 → m9 k = m4 k := fun k k1 k2 k3 k4 =>
    (o9 k (ne_of_toNat (by omega)) (ne_of_toNat (by omega))).trans (o5 k k3 k4 (ne_of_toNat (by omega)))
  have rowO : ∀ i, i < nn → m9 (nmr i) = m2 (nmr i) ∧ m9 (nmr i + 8) = m2 (nmr i + 8) := fun i hi => by
    obtain ⟨u1, u2⟩ := nmr_nat (i := i) (by omega)
    exact ⟨(st _ (by omega) (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))).trans (g6 _ (ne_of_toNat (by omega)) (by omega)),
      (st _ (by omega) (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))).trans (g6 _ (ne_of_toNat (by omega)) (by omega))⟩
  have rowN : m9 (nmr nn) = nmW0 q c ∧ m9 (nmr nn + 8) = nw a' := by
    constructor
    · rw [o9 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), hm5, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
    · rw [o9 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), hm5, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have cmO : ∀ (x : Nat) y c, CmpAt m4 x y c → x ≤ 119185342464 → CmpAt m9 x y c := fun x y c h hx => h.move (Nat.le_refl _) hx fun k k1 k2 => by
    by_cases ck : k.toNat < 118111600640
    · exact (o9 k (ne_of_toNat (by omega)) (ne_of_toNat (by omega))).trans (o5 k (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))
    · exact st k (by omega) (by omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  have hF9 : ∀ ck, NmF s ⟨m9, ck, f3⟩ nn := fun ck => by
    refine ⟨hf1, fun k hk => ?_, fun i hi => (rowO i hi).2.trans ((hF1 ck).rows i hi)⟩
    unfold NmOwn at hk
    simp only [not_or] at hk
    obtain ⟨q1, q2, q3', q4⟩ := hk
    exact (ow k q3').trans ((o5' k (by omega) (ne_of_toNat (by omega))).trans ((g6 k (ne_of_toNat (by omega)) (by omega)).trans (hm1 k q3')))
  -- the table with the new name
  have hT : NmT C m9 (nn + 1) (fun i => if i = nn then (q, c) else K i) (fun i => if i = nn then a' else A i) e' := by
    obtain ⟨K', hK'⟩ : ∃ K' : Nat → Nat × Cmpt, K' = fun i => if i = nn then (q, c) else K i := ⟨_, rfl⟩
    obtain ⟨A', hA'⟩ : ∃ A' : Nat → Nat, A' = fun i => if i = nn then a' else A i := ⟨_, rfl⟩
    rw [← hK', ← hA']
    have KN : K' nn = (q, c) := by rw [hK']; exact ite_eq_left rfl
    have AN : A' nn = a' := by rw [hA']; exact ite_eq_left rfl
    have Ko : ∀ i, i ≠ nn → K' i = K i := fun i hi => by rw [hK']; exact ite_eq_right hi
    have Ao : ∀ i, i ≠ nn → A' i = A i := fun i hi => by rw [hA']; exact ite_eq_right hi
    have hsm : ∀ {i}, i < nn + 1 → i ≠ nn → i < nn := fun {i} h1 h2 => by omega
    have ha48 : nw a' &&& 281474976710655 = nw a' := by
      have h48 : a' < 2 ^ 48 := by
        cases c with
        | num v => rw [g5.1]; exact g5.2
        | str l => have := g5.2.2.1; omega
      apply BitVec.eq_of_toNat_eq
      rw [msk_nat _ 0 48 (by decide), nw64 (by omega)]; omega
    refine ⟨by omega, by omega, ?_, ?_, by omega, g2, g3, fun i i0 i1 => ?_, fun i i0 i1 => ?_, fun i i0 i1 => ?_, fun i i0 i1 => ?_, fun i i' i1 i2 i1' i2' h1 => ?_, ?_, fun i i0 i1 l h => ?_⟩
    rotate_right
    · by_cases z : i = nn
      · subst z; rw [KN] at h; rw [AN]; exact g8 l h
      · rw [Ko i z] at h; rw [Ao i z]; exact hl1.al i i0 (hsm i1 z) l h
    · rw [o9 _ (ne_of_toNat (by omega)) (by decide), hm5, upd1_self]; exact (BitVec.ofNat_add nn 1).symm
    · rw [o9 _ (ne_of_toNat (by omega)) (by decide), o5' _ (.inl (by decide)) (by decide)]; exact g4
    · by_cases z : i = nn
      · subst z; rw [KN]; exact rowN.1
      · rw [Ko i z, (rowO i (hsm i1 z)).1]; exact hl1.w0 i i0 (hsm i1 z)
    · by_cases z : i = nn
      · subst z; rw [AN, rowN.2]; exact ha48
      · rw [Ao i z, (rowO i (hsm i1 z)).2]; exact hl1.w1 i i0 (hsm i1 z)
    · by_cases z : i = nn
      · subst z; rw [KN]; exact hq
      · rw [Ko i z]; exact hl1.pr i i0 (hsm i1 z)
    · by_cases z : i = nn
      · subst z; rw [KN, AN]; exact cmO _ _ _ g5 g3
      · rw [Ko i z, Ao i z]
        exact cmO _ _ _ ((hl1.at_ i i0 (hsm i1 z)).move g1 hE2 fun k k1 k2 => g6 k (ne_of_toNat (by omega)) (.inl k2)) g3
    · by_cases z1 : i = nn <;> by_cases z2 : i' = nn
      · rw [z1, z2]
      · rw [z1, KN, Ko i' z2] at h1; exact absurd h1.symm (hmiss i' i1' (hsm i2' z2))
      · rw [z2, KN, Ko i z1] at h1; exact absurd h1 (hmiss i i1 (hsm i2 z1))
      · rw [Ko i z1, Ko i' z2] at h1; exact hl1.dis i i' i1 (hsm i2 z1) i1' (hsm i2' z2) h1
    · refine ⟨ib, b, nb, bits, _, L, hR7.frame hL fun k hk => ?_, ?_, ?_, hL3, by rw [hl7]; omega, fun x => ?_⟩
      · by_cases ck : k = aN + 32
        · rw [ck, upd1_self, upd1_ne _ _ (by decide), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
        · rw [upd1_ne _ _ ck, hm9]
          by_cases c1 : k = aN + 24
          · rw [c1, upd1_self, upd1_self]
          · rw [upd1_ne _ _ c1, upd1_ne _ _ c1]
            by_cases c2 : k = T8.s8 b j
            · rw [c2, upd1_self, upd1_self]
            · rw [upd1_ne _ _ c2, upd1_ne _ _ c2, upd1_ne _ _ ck]
      · rw [o9 _ (ne_of_toNat (by omega)) (by decide), o5' _ (.inl (by decide)) (by decide), g6 _ (by decide) (.inl (by omega))]; exact hlm
      · rw [hl7]; exact hld
      · rw [hA7]
        constructor
        · rintro ⟨i, i0, hi, rfl⟩
          by_cases z : i = nn
          · subst z; exact .inl (by rw [KN, hx0]; exact bw_pair hhl (by omega))
          · rw [Ko i z]; exact .inr ((hP _).mp ⟨i, i0, hsm hi z, rfl⟩)
        · rintro (rfl | h)
          · exact ⟨nn, hN1, Nat.lt_succ_self _, by rw [KN, hx0]; exact (bw_pair hhl (by omega)).symm⟩
          · obtain ⟨i, i0, i1, rfl⟩ := (hP x).mpr h
            exact ⟨i, i0, Nat.lt_succ_of_lt i1, by rw [Ko i (by omega)]⟩
  -- the watch scan
  have hk := fun ck => hnew ⟨m9, ck, f3⟩ a' e' hmiss h27 (hF9 ck) rowN.2 g8 hT
  refine wp_seqS ?_
  refine wp_ite (fun h => ?_) fun h => ?_
  · obtain ⟨l, rfl⟩ := lenW_str h
    refine wp_ite (fun g => ?_) fun g => ?_
    · have g : q = 0 := nw_inj' (by omega) (by decide) g
      exact wp_call (((hk _).1 g).imp (fun _ _ z => wp_pure (X := X) (wp_pure (X := X) z)) fun _ _ _ x => wp_throw x)
    · have g : q ≠ 0 := fun z => g (by rw [z]; rfl)
      obtain ⟨u1, u2⟩ := nmr_nat (i := q) (by omega)
      refine wp_ev (a := m9 (nmr q + 8)) (by show ld64 C m9 (nmr q + 8) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega))]) ?_
      refine wp_ite (fun w => wp_pure (wp_pure (((hk _).2 g).1 w))) fun w => ?_
      exact wp_popS (wp_call ((((hk _).2 g).2 w).imp (fun _ _ z => wp_pure (X := X) (wp_pure (X := X) z)) fun _ _ _ x => wp_throw x))
  · obtain ⟨v, rfl⟩ := lenW_num hcl (Decidable.not_not.mp h)
    exact wp_pure (wp_pure (hk _))

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.fe_name_intern_wp
