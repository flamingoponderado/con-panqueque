import ConPanqueque.Lift.Trial.NdMask

/-!
# Trial: the parameter sets, `fe_ps_intern`

`PsC`: the sets in memory, the ids below the counter.  **`ps_intern_wp`**: the answer is the id of a set with exactly the given words; the old sets stay.  That equal sets have one id is not
needed and not claimed.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl ConPanqueque.Lift.Model ConPanqueque.Lift.Big

variable {σ : Type}

def dPS : W := 68719482944
def pPS : W := 176898965504

def PSI (i : Nat) : W := 123480309760 + nw i <<< (3 : Nat)
def PSP (o : Nat) : W := 123481358336 + nw o <<< (2 : Nat)

theorem PSI_nat {i : Nat} (h : i < 2 ^ 17) : (PSI i).toNat = 123480309760 + 8 * i ∧ (PSI i + 4).toNat = 123480309760 + 8 * i + 4 := by
  have e : (PSI i).toNat = 123480309760 + 8 * i := by
    unfold PSI; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (123480309760 : W).toNat = 123480309760 from rfl]; omega
  exact ⟨e, by rw [show (PSI i + 4).toNat = (PSI i).toNat + 4 from addK _ 4 (by omega), e]⟩

theorem PSP_nat {o : Nat} (h : o < 2 ^ 28) : (PSP o).toNat = 123481358336 + 4 * o := by
  unfold PSP; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (123481358336 : W).toNat = 123481358336 from rfl]; omega

/-- The row of a set: where its words are. -/
def PsRow (C : Ctx) (m : W → W) (i P : Nat) (L : List W) : Prop :=
  ∃ o, o + L.length ≤ P ∧ ld32 C m (PSI i) = some (nw o) ∧ ld32 C m (PSI i + 4) = some (nw L.length) ∧ ArgsAt C m (PSP o) L

/-- **The sets.** -/
structure PsC (C : Ctx) (m : W → W) (ps : Nat → List W) (n P : Nat) : Prop where
  pos : 0 < n
  cap : n ≤ 65534
  cnt : m 68719483208 = nw n
  fil : m 68719483400 = nw P
  hP : P ≤ 268173312
  z : ps 0 = []
  row : ∀ i, 0 < i → i < n → PsRow C m i P (ps i)
  tab : ∃ ib b nb bits slots, T8.Rep C m dPS pPS 17 ib b nb bits slots ∧ OA.load slots ≤ 2 ^ (bits - 1) ∧
    ∀ (j : Nat) x, slots[j]? = some (some x) → ∃ (h : W) (i : Nat), h.toNat < 2 ^ 32 ∧ 0 < i ∧ i < n ∧ x = pair h (nw i)

/-- The words of the sets. -/
def PsOwn (q : W) : Prop := q = 68719483208 ∨ q = 68719483400 ∨ (123480309760 ≤ q.toNat ∧ q.toNat < 124554051584) ∨ T8.Own dPS pPS 17 q

theorem layPS {C : Ctx} (hA : DomAll C) : T8.Lay C dPS pPS 17 := by
  have e1 : dPS.toNat = 68719482944 := rfl
  have e2 : pPS.toNat = 176898965504 := rfl
  exact ⟨by decide, by decide, by decide, fun a a1 a2 a3 => hA a a1 (by omega) (by omega), by decide, by decide, fun a a1 a2 a3 => hA a a1 (by omega) (by omega), by unfold Apart; omega⟩

theorem ownPS {q : W} (h : T8.Own dPS pPS 17 q) : (68719482944 ≤ q.toNat ∧ q.toNat < 68719483008) ∨ (176898965504 ≤ q.toNat ∧ q.toNat < 176901062656) := by
  have e1 : dPS.toNat = 68719482944 := rfl
  have e2 : pPS.toNat = 176898965504 := rfl
  unfold T8.Own at h; omega

theorem PsRow.frame {C : Ctx} {m m' : W → W} {i P P' : Nat} {L : List W} (h : PsRow C m i P L) (hi : i < 2 ^ 17) (hP : P ≤ 268173312) (hPP : P ≤ P')
    (e : ∀ q : W, q.toNat % 4 = 0 → (123480309760 + 8 * i ≤ q.toNat ∧ q.toNat < 123480309760 + 8 * i + 8) ∨ (123481358336 ≤ q.toNat ∧ q.toNat < 123481358336 + 4 * P) → ld32 C m' q = ld32 C m q) :
    PsRow C m' i P' L := by
  obtain ⟨o, h1, h2, h3, h4⟩ := h
  obtain ⟨a1, a2⟩ := PSI_nat hi
  have a3 := PSP_nat (o := o) (by omega)
  exact ⟨o, by omega, (e _ (by omega) (.inl (by omega))).trans h2, (e _ (by omega) (.inl (by omega))).trans h3, h4.congr fun q q1 q2 q3 => e q q1 (.inr (by omega))⟩

/-- Other stores do not touch the sets. -/
theorem PsC.keep {C : Ctx} (hA : DomAll C) {m m' : W → W} {ps : Nat → List W} {n P : Nat} (h : PsC C m ps n P) (e : ∀ q, PsOwn q → m' q = m q) : PsC C m' ps n P := by
  have hc := h.cap; have hP := h.hP
  obtain ⟨ib, b, nb, bits, slots, t1, t2, t3⟩ := h.tab
  refine { h with
    cnt := (e _ (.inl rfl)).trans h.cnt
    fil := (e _ (.inr (.inl rfl))).trans h.fil
    row := fun i i0 i1 => (h.row i i0 i1).frame (by omega) hP (Nat.le_refl _) fun q q1 q2 => ld32_congr q1 (e _ (.inr (.inr (.inl ?_))))
    tab := ⟨ib, b, nb, bits, slots, t1.frame (layPS hA) fun q hq => e q (.inr (.inr (.inr hq))), t2, t3⟩ }
  have := align8_toNat q; omega

/-- What the call answers. -/
def PsPost (C : Ctx) (ps : Nat → List W) (n P : Nat) (L : List W) (s : St σ) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, ¬ PsOwn q → s'.mem q = s.mem q) ∧ ∃ i ps' n' P', w = nw i ∧ i < n' ∧ ps' i = L ∧ n ≤ n' ∧ P ≤ P' ∧ (∀ j, j < n → ps' j = ps j) ∧ PsC C s'.mem ps' n' P'

theorem shr_lt (z : W) : (z >>> (32 : Nat)).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := z.isLt; omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **`fe_ps_intern`.** -/
theorem ps_intern_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {ps : Nat → List W} {n P : Nat} (hf : DropOk s.ffi relName)
    (h : PsC C s.mem ps n P) {L : List W} {p : W} (hp : ArgsAt C s.mem p L) (h32 : ∀ x ∈ L, x.toNat < 2 ^ 32) (hap : 124554051584 ≤ p.toNat ∧ p.toNat + 4 * L.length ≤ 176898965504) (len : L.length < 2 ^ 32) :
    wp (Nm.l_fe_ps_intern C p (nw L.length)) (PsPost C ps n P L s) X s := by
  dsimp only [Nm.l_fe_ps_intern, Nm.s_fe_ps_intern]
  have hc := h.cap; have hPb := h.hP; have h0 := h.pos
  have hL := layPS hA
  refine wp_ite (fun g => wp_pure ?_) fun g => wp_retS ?_
  · have : L.length = 0 := by have := congrArg BitVec.toNat g; rw [nw_toNat len] at this; exact this
    exact ⟨.refl _, fun _ _ => rfl, 0, ps, n, P, rfl, h0, by rw [h.z, List.eq_nil_of_length_eq_zero this], Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, h⟩
  have hl0 : 0 < L.length := Nat.pos_of_ne_zero fun e => g (by rw [e]; rfl)
  have pn : p + nw L.length <<< (2 : Nat) = slot4 p L.length := by rw [off4_shl (by omega)]; rfl
  -- the hash: any word
  refine wp_seqI (fun vs s' => ∃ z, vs = [z, p, nw L.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) (wp_popS ?_) ?_
  · rw [pn]
    refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ j z, j ≤ L.length ∧ vs = [slot4 p L.length, slot4 p j, z, p, nw L.length]) ?_
      ⟨rfl, rfl, 0, _, Nat.zero_le _, by rw [slot4_zero]⟩
    rintro vs s1 ⟨e1, e2, j, z, hj, rfl⟩
    refine ⟨_, rfl, fun _ => ⟨z, rfl, e1, e2⟩, fun q => ?_⟩
    have a1 := hp.toNat hj; have a2 := hp.toNat (Nat.le_refl _)
    have hj' : j < L.length := by
      refine Decidable.byContradiction fun c => q (ite_eq_right fun z => c ?_)
      have z : slot4 p j < slot4 p L.length := z
      rw [BitVec.lt_def, a1, a2] at z; omega
    have a3 := hp.toNat (j := j + 1) hj'
    refine wp_ev (a := L[j]) (by show ld32 C s1.mem _ = _; rw [e1]; exact hp.rd j _ (List.getElem?_eq_getElem hj')) (wp_pure ⟨e1, e2, j + 1, ((z <<< (23 : Nat) ||| z >>> (41 : Nat)) ^^^ L[j]) * 14029467366897019727, hj', ?_⟩)
    have : slot4 p j + 4 = slot4 p (j + 1) := BitVec.eq_of_toNat_eq (by rw [show (slot4 p j + 4).toNat = (slot4 p j).toNat + 4 from addK _ 4 (by omega), a1, a3]; omega)
    rw [← this]; rfl
  rintro vs ⟨m1, c1, f1⟩ ⟨z, rfl, e1, e2⟩
  obtain rfl : m1 = s.mem := e1
  obtain rfl : f1 = s.ffi := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  generalize (z ^^^ z >>> (29 : Nat)) * 1609587929392839161 = z1
  have hhl := shr_lt z1
  generalize z1 >>> (32 : Nat) = hh at hhl
  -- room in the index
  obtain ⟨ib, b, nb, bits, slots, hR, hld, hen⟩ := h.tab
  have q17 := hR.le; have q3 := hR.lo; have qi := hR.il
  obtain ⟨pw1, pw2, pw3⟩ := hR.pows
  have pwb : 2 ^ (bits - 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans (congrArg some hR.desc.d3))
    (wp_ev (a := BitVec.ofNat 64 (2 ^ (bits - 1))) ((hL.rd _ (k := 32) (by decide) (by decide)).trans (congrArg some hR.desc.d4)) (wp_popS ?_))
  refine wp_seqI (fun vs s' => vs = [hh, z1, p, nw L.length] ∧ SameF s.ffi s'.ffi ∧ (∀ q, ¬ T8.Own dPS pPS 17 q → s'.mem q = s.mem q) ∧
    ∃ b nb bits slots, T8.Rep C s'.mem dPS pPS 17 ib b nb bits slots ∧ OA.load slots < 2 ^ (bits - 1) ∧
      ∀ (j : Nat) x, slots[j]? = some (some x) → ∃ (h : W) (i : Nat), h.toNat < 2 ^ 32 ∧ 0 < i ∧ i < n ∧ x = pair h (nw i)) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, .refl _, fun _ _ => rfl, b, nb, bits, slots, hR, ?_, hen⟩
    · refine wp_call ((T8.itab_grow_wp (s := St.dec ⟨s.mem, c1, s.ffi⟩) hX hL hR hld hf).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s2 ⟨y1, ⟨sl, y2, y3, y4⟩, y5⟩
      have hb1 : bits + 1 - 1 = bits := by omega
      refine wp_pure ⟨rfl, y1, y5, nb, b, bits + 1, sl, y2, by rw [hb1, y3]; omega, fun j x hj => ?_⟩
      obtain ⟨j', hj'⟩ := (y4 x).mp ⟨j, hj⟩
      exact hen j' x hj'
    · have q : ¬ (BitVec.ofNat 64 (2 ^ (bits - 1))).toNat ≤ (BitVec.ofNat 64 (OA.load slots)).toNat := q
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at q; omega
  clear hR hld hen pw1 pw2 pw3 pwb q17 q3 qi
  clear b nb bits slots
  rintro vs ⟨m1, c2, f1⟩ ⟨rfl, hf1, hm1, b, nb, bits, slots, hR, hld, hen⟩
  have hf1 : SameF s.ffi f1 := hf1
  have hm1 : ∀ q, ¬ T8.Own dPS pPS 17 q → m1 q = s.mem q := hm1
  have hR : T8.Rep C m1 dPS pPS 17 ib b nb bits slots := hR
  have q17 := hR.le; have q3 := hR.lo; have qi := hR.il
  obtain ⟨pw1, pw2, pw3⟩ := hR.pows
  have pwb : 2 ^ (bits - 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
  have o1 : ∀ q : W, ¬ ((68719482944 ≤ q.toNat ∧ q.toNat < 68719483008) ∨ (176898965504 ≤ q.toNat ∧ q.toNat < 176901062656)) → m1 q = s.mem q := fun q hq => hm1 q fun c => hq (ownPS c)
  have h1 : PsC C m1 ps n P := by
    refine { h with
      cnt := (o1 _ (by decide)).trans h.cnt
      fil := (o1 _ (by decide)).trans h.fil
      row := fun i i0 i1 => (h.row i i0 i1).frame (by omega) hPb (Nat.le_refl _) fun q q1 q2 => ld32_congr q1 (o1 _ ?_)
      tab := ⟨ib, b, nb, bits, slots, hR, Nat.le_of_lt hld, hen⟩ }
    have := align8_toNat q; omega
  have hp1 : ArgsAt C m1 p L := hp.congr fun q q1 q2 q3 => ld32_congr q1 (o1 _ (by have := align8_toNat q; omega))
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev ((hL.rd0 m1).trans (congrArg some hR.desc.d0)) (wp_ev ((hL.rd m1 (k := 8) (by decide) (by decide)).trans (congrArg some hR.desc.d1)) ?_)
  refine wp_ite (fun _ => ?_) fun hn => absurd (by rw [hsh]; omega) hn
  rw [hsh]
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = pair hh (nw n) := ⟨_, rfl⟩
  have nwl : ∀ {i}, i < 2 ^ 32 → (nw i).toNat < 2 ^ 32 := fun {i} hi => by rw [nw_toNat hi]; exact hi
  have hhm : b + hh <<< (32 : Nat) >>> (64 - bits) <<< (3 : Nat) = T8.s8 b (T8.home8 bits x0) := by
    have := home_bw (h := hh.toNat) (i := n) (bits := bits) hhl (by omega) (by omega) b
    rw [← or_bw hhl (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [hx0]; exact this
  rw [hhm]
  have hnew : ∀ (j : Nat) y, slots[j]? = some (some y) → y ≠ x0 := fun j y hy e => by
    obtain ⟨h', i, i0, i1, i2, e2⟩ := hen j y hy
    rw [e, hx0] at e2
    have := nw_inj (by omega) (by omega) (pair_inj hhl (nwl (by omega)) i0 (nwl (by omega)) e2).2
    omega
  refine wp_popS (wp_seqI (fun vs s' => ∃ j, slots[j]? = some none ∧ OA.put id (T8.home8 bits) slots x0 = slots.set j (some x0) ∧ vs = [T8.s8 b j, hh, z1, p, nw L.length] ∧ s'.mem = m1 ∧ s'.ffi = f1) ?_ ?_)
  · refine wp_probeC hR.inv x0 (fun j => [T8.s8 b j, hh, z1, p, nw L.length]) (fun s' => s'.mem = m1 ∧ s'.ffi = f1) ?_ ⟨rfl, rfl⟩
    rintro j o ⟨m2, c3, f2⟩ ⟨e1, e2⟩ ho hprobe
    obtain rfl : m2 = m1 := e1
    obtain rfl : f2 = f1 := e2
    have hj := T8.lt_len hR ho
    obtain ⟨-, nd1⟩ := hR.sides.slot hL (j := j) (by omega)
    refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ev (a := T8.sw o) (by show ld64 C m2 (T8.s8 b j) = _; rw [ld64, ite_eq_left nd1]; exact congrArg some (hR.key j o ho)) (wp_popS ?_)
    cases o with
    | none =>
      refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun hn => absurd rfl hn)
      have hpr := hprobe fun _ e => nomatch e
      refine ⟨j, ho, ?_, rfl, rfl, rfl⟩
      unfold OA.put; dsimp only [id] at hpr ⊢; rw [hpr]
    | some y =>
      obtain ⟨h', i, hhi, i0, i1, rfl⟩ := hen j y ho
      have yhi : pair h' (nw i) >>> (32 : Nat) = h' := pair_hi hhi (nwl (by omega))
      have ylo : pair h' (nw i) &&& 4294967295 = nw i := pair_lo hhi (nwl (by omega))
      obtain ⟨o, r1, r2, r3, r4⟩ := h1.row i i0 i1
      refine wp_seqS (wp_ite (fun e => absurd ho (by rw [show pair h' (nw i) = 0 from e]; exact hR.ne j)) fun _ => wp_pure ?_)
      show wp _ _ _ _
      have sw1 : T8.sw (some (pair h' (nw i))) = pair h' (nw i) := rfl
      simp only [List.getD_cons_zero, List.getD_cons_succ, sw1]
      refine wp_seqI (fun vs s' => vs = [pair h' (nw i), T8.s8 b j, hh, z1, p, nw L.length] ∧ s'.mem = m2 ∧ s'.ffi = f2) ?_ ?_
      · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, rfl, rfl⟩
        rw [ylo]
        refine wp_ev (a := nw (ps i).length) (by exact r3) ?_
        refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, rfl⟩
        have hle : (ps i).length = L.length := nw_inj (by omega) (by omega) q
        refine wp_ev (a := nw o) (by exact r2) (wp_popS ?_)
        refine wp_seqI (fun vs s' => ∃ jj f, vs = [f, jj, PSP o, PSI i, nw i, pair h' (nw i), T8.s8 b j, hh, z1, p, nw L.length] ∧ s'.mem = m2 ∧ s'.ffi = f2 ∧ (f = 0 ∨ ps i = L)) ?_ ?_
        · refine wp_cmp' (f0 := 1) r4 hp1 hle (fun jj f => [f, jj, PSP o, PSI i, nw i, pair h' (nw i), T8.s8 b j, hh, z1, p, nw L.length]) rfl
            (fun jj f s => ?_) (fun jj f => rfl) (fun jj f => rfl) (fun e jj c => ⟨jj, 1, rfl, rfl, rfl, .inr e⟩) (fun e jj c => ⟨jj, 0, rfl, rfl, rfl, .inl rfl⟩)
          show some (if jj < nw L.length <<< (2 : Nat) then (1 : W) else 0) = _
          rw [off4_shl (by omega), hle]
        · rintro vs ⟨m3, c4, f3⟩ ⟨jj, f, rfl, e1, e2, hor⟩
          obtain rfl : m3 = m2 := e1
          obtain rfl : f3 = f2 := e2
          refine wp_ite (fun _ => wp_pure ⟨rfl, rfl, rfl⟩) fun q => wp_pure ?_
          exact ⟨hf1, fun q hq => hm1 q fun c => hq (.inr (.inr (.inr c))), i, ps, n, P, rfl, i1, hor.resolve_left q, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, h1⟩
      · rintro vs ⟨m3, c4, f3⟩ ⟨rfl, e1, e2⟩
        obtain rfl : m3 = m2 := e1
        obtain rfl : f3 = f2 := e2
        have hkey : id (pair h' (nw i)) ≠ x0 := hnew j _ ho
        have hpf := hL.fits
        obtain ⟨f1', f2', f3', f4', f5', f6', f7'⟩ := hR.sides.facts hL
        obtain ⟨x1, x2⟩ := T8.s8_next (b := b) (bits := bits) (i := j) (by omega) hj
        refine wp_ev ((hL.rd m3 (k := 16) (by decide) (by decide)).trans (congrArg some hR.desc.d2)) ?_
        refine wp_ite (fun hq => wp_ev ((hL.rd0 m3).trans (congrArg some hR.desc.d0)) (wp_pure ?_)) fun hq => wp_pure ?_
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, hh, z1, p, nw L.length]) (x1 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, hh, z1, p, nw L.length]) (x2 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
  -- a new set
  rintro vs ⟨m2, c3, f2⟩ ⟨j, hj, hput, rfl, e1, e2⟩
  obtain rfl : m2 = m1 := e1
  obtain rfl : f2 = f1 := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have G1 : (68719483208 : W).toNat = 68719483208 := rfl
  have G2 : (68719483400 : W).toNat = 68719483400 := rfl
  have cG1 : C.dom 68719483208 = true := hA _ (by decide) (by decide) (by decide)
  have cG2 : C.dom 68719483400 = true := hA _ (by decide) (by decide) (by decide)
  refine wp_ev (a := nw n) (by show ld64 C m2 68719483208 = _; rw [ld64, ite_eq_left cG1, h1.cnt]) (wp_ite (fun _ => wp_throw (hX _)) fun q1 => ?_)
  have hn1 : n ≤ 65533 := by
    rw [BitVec.lt_def, nw_toNat (by omega), show (65533 : W).toNat = 65533 from rfl] at q1; omega
  refine wp_ev (a := nw P) (by show ld64 C m2 68719483400 = _; rw [ld64, ite_eq_left cG2, h1.fil]) (wp_ite (fun _ => wp_throw (hX _)) fun q2 => ?_)
  have hPn : nw P + nw L.length = nw (P + L.length) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), nw, BitVec.toNat_ofNat])
  have hroom : P + L.length ≤ 268173312 := by
    have q2 : ¬ (268173312 : W) < nw P + nw L.length := q2
    rw [BitVec.lt_def, BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), show (268173312 : W).toNat = 268173312 from rfl] at q2; omega
  have aP := PSP_nat (o := P) (by omega)
  obtain ⟨p0, p4⟩ := PSI_nat (i := n) (by omega)
  have hal : ∀ q : W, (align8 q).toNat = q.toNat / 8 * 8 := align8_toNat
  have dA : ∀ q : W, 123480309760 ≤ q.toNat → q.toNat < 124554051584 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := hal q; exact hA _ (by omega) (by omega) (by omega)
  have sl4 : ∀ i, i ≤ L.length → (slot4 (PSP P) i).toNat = 123481358336 + 4 * (P + i) := fun i hi => by
    rw [slot4_toNat (n := L.length) (by omega) hi, aP]; omega
  refine wp_popS (wp_seqI (fun vs s' => vs = [nw P, nw n, T8.s8 b j, hh, z1, p, nw L.length] ∧ s'.ffi = f2 ∧ ArgsAt C s'.mem (PSP P) L ∧
    (∀ q : W, q.toNat % 4 = 0 → (q.toNat < 123481358336 + 4 * P ∨ 123481358336 + 4 * (P + L.length) ≤ q.toNat) → ld32 C s'.mem q = ld32 C m2 q) ∧
    (∀ q : W, ¬ (123481358336 ≤ q.toNat ∧ q.toNat < 124554051584) → s'.mem q = m2 q)) (wp_popS ?_) ?_)
  · refine wp_copy (s := ⟨m2, c3, f2⟩) (d := PSP P) hp1 (fun x hx => lo32_small (h32 x hx)) (by omega) (by omega) (fun i hi => ?_)
      (.inr (by omega)) (fun jj => [jj, PSP P, nw P, nw n, T8.s8 b j, hh, z1, p, nw L.length]) (fun jj s => ?_) (fun jj => rfl) ?_
    · have := sl4 i (by omega); exact dA _ (by omega) (by omega)
    · show some (if jj < nw L.length <<< (2 : Nat) then (1 : W) else 0) = _
      rw [off4_shl (by omega)]
    · intro m3 c4 g1 g2 g3
      refine ⟨rfl, rfl, g1, fun q q1 q2 => g2 q q1 (by omega), fun q hq => g3 q fun i hi e => hq ?_⟩
      have := sl4 i (by omega)
      rw [e, hal]; omega
  rintro vs ⟨m3, c4, f3⟩ ⟨rfl, e3, g1, g2, g3⟩
  obtain rfl : f3 = f2 := e3
  have g1 : ArgsAt C m3 (PSP P) L := g1
  have g2 : ∀ q : W, q.toNat % 4 = 0 → (q.toNat < 123481358336 + 4 * P ∨ 123481358336 + 4 * (P + L.length) ≤ q.toNat) → ld32 C m3 q = ld32 C m2 q := g2
  have g3 : ∀ q : W, ¬ (123481358336 ≤ q.toNat ∧ q.toNat < 124554051584) → m3 q = m2 q := g3
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [hPn]
  obtain ⟨n1, u1, u2, u3, u4⟩ := st32_frame (C := C) (m := m3) (a := PSI n) (nw P) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n2, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := n1) (a := PSI n + 4) (nw L.length) (by omega) (dA _ (by omega) (by omega))
  obtain ⟨n4, z1', z2, z3, z4⟩ := st64_frame (C := C) (m := n2) (a := 68719483208) (nw n + 1) cG1
  obtain ⟨n5, x1, x2, x3, x4⟩ := st64_frame (C := C) (m := n4) (a := 68719483400) (nw (P + L.length)) cG2
  refine wp_upd (m := n1) (by exact u1) (wp_upd (m := n2) (by exact v1) (wp_upd (m := n4) (by exact z1') (wp_upd (m := n5) (by exact x1) ?_)))
  have q0 := hal (PSI n); have q4 := hal (PSI n + 4)
  have o64 : ∀ q : W, q.toNat ≠ 68719483208 → q.toNat ≠ 68719483400 → ¬ (123480309760 ≤ q.toNat ∧ q.toNat < 124554051584) → n5 q = m2 q := fun q h1 h2 h3 => by
    rw [x4 q (ne_of_toNat (by omega)), z4 q (ne_of_toNat (by omega)), v4 q (ne_of_toNat (by omega)), u4 q (ne_of_toNat (by omega)), g3 q (by omega)]
  have o32 : ∀ q : W, q.toNat % 4 = 0 → 123480309760 ≤ q.toNat → q.toNat < 124554051584 → (q.toNat < 123480309760 + 8 * n ∨ 123480309760 + 8 * n + 8 ≤ q.toNat) → ld32 C n5 q = ld32 C m3 q :=
    fun q h1 h2 h3 h4 => by
      have := hal q
      rw [x3 q h1 (ne_of_toNat (by omega)), z3 q h1 (ne_of_toNat (by omega)), v3 q h1 (ne_of_toNat (by omega)), u3 q h1 (ne_of_toNat (by omega))]
  -- the index
  have hR5 : T8.Rep C n5 dPS pPS 17 ib b nb bits slots := hR.frame hL fun q hq => by have := ownPS hq; exact o64 q (by omega) (by omega) (by omega)
  have x00 : x0 ≠ 0 := fun e => by
    have := congrArg BitVec.toNat (hx0.symm.trans e)
    rw [pair_toNat hhl (nwl (by omega)), nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  obtain ⟨hR7, hl7, hA7⟩ := hR5.insert hL hld x00 hj hput hnew
  have hjb : j < 2 ^ 17 := by have := T8.lt_len hR hj; omega
  obtain ⟨s1', nd1⟩ := hR.sides.slot hL hjb
  obtain ⟨-, -, b1', -, b3', -⟩ := hR.sides.facts hL
  have d24 : (dPS + 24).toNat = 68719482968 := rfl
  have pL : pPS.toNat = 176898965504 := rfl
  refine wp_st64 (by exact nd1) ?_
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans
    (congrArg some ((upd1_ne _ _ (ne_of_toNat (by show (dPS + 24).toNat ≠ _; omega))).trans hR5.desc.d3))) ?_
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
  have hld1 : BitVec.ofNat 64 (OA.load slots) + 1 = BitVec.ofNat 64 (OA.load slots + 1) := by rw [BitVec.ofNat_add]; rfl
  obtain ⟨m9, hm9⟩ : ∃ m9, m9 = upd1 (upd1 n5 (T8.s8 b j) x0) (dPS + 24) (BitVec.ofNat 64 (OA.load slots + 1)) := ⟨_, rfl⟩
  rw [← hm9] at hR7
  have o9 : ∀ q : W, ¬ T8.Own dPS pPS 17 q → m9 q = n5 q := fun q hq => by
    have h1 : T8.Own dPS pPS 17 (T8.s8 b j) := .inr (by omega)
    have h2 : T8.Own dPS pPS 17 (dPS + 24) := .inl (by decide)
    rw [hm9, upd1_ne _ _ fun e => hq (by rw [e]; exact h2), upd1_ne _ _ fun e => hq (by rw [e]; exact h1)]
  have o93 : ∀ q : W, q.toNat % 4 = 0 → 123480309760 ≤ q.toNat → q.toNat < 124554051584 → ld32 C m9 q = ld32 C n5 q := fun q h1 h2 h3 =>
    ld32_congr h1 (o9 _ fun hq => by have := ownPS hq; have := hal q; omega)
  have lo : ∀ k, k < 2 ^ 32 → lo32 (nw k) = nw k := fun k hk => lo32_small (nwl hk)
  show PsPost C ps n P L s (nw n) ⟨upd1 (upd1 n5 (T8.s8 b j) (hh <<< (32 : Nat) ||| nw n)) (dPS + 24) (BitVec.ofNat 64 (OA.load slots) + 1), _, _⟩
  rw [hld1, show hh <<< (32 : Nat) ||| nw n = x0 from hx0.symm, ← hm9]
  refine ⟨hf1, fun q hq => ?_, n, fun i => if i = n then L else ps i, n + 1, P + L.length, rfl, Nat.lt_succ_self _, ite_eq_left rfl, by omega, by omega, fun i hi => ite_eq_right (by omega), ?_⟩
  · simp only [PsOwn, not_or] at hq
    exact ((o9 q hq.2.2.2).trans (o64 q (fun e => hq.1 (BitVec.eq_of_toNat_eq e)) (fun e => hq.2.1 (BitVec.eq_of_toNat_eq e)) hq.2.2.1)).trans (hm1 q hq.2.2.2)
  refine {
    pos := Nat.succ_pos _
    cap := by omega
    cnt := ?_
    fil := ?_
    hP := hroom
    z := by rw [ite_eq_right (by omega)]; exact h.z
    row := fun i i0 hi => ?_
    tab := ⟨ib, b, nb, bits, _, hR7, by omega, fun j' x hx => ?_⟩ }
  · show m9 68719483208 = _
    rw [o9 _ fun hq => by have := ownPS hq; omega, x4 _ (ne_of_toNat (by omega)), z2]; exact nw_succ (by omega)
  · show m9 68719483400 = _
    rw [o9 _ fun hq => by have := ownPS hq; omega, x2]
  · show PsRow C m9 i _ _
    by_cases e : i = n
    · subst e
      rw [ite_eq_left rfl]
      refine ⟨P, Nat.le_refl _, ?_, ?_, g1.congr fun q q1 q2 q3 => ?_⟩
      · rw [o93 _ (by omega) (by omega) (by omega), x3 _ (by omega) (ne_of_toNat (by omega)), z3 _ (by omega) (ne_of_toNat (by omega)), v3 _ (by omega) (ne_of_toNat (by omega)), u2, lo _ (by omega)]
      · rw [o93 _ (by omega) (by omega) (by omega), x3 _ (by omega) (ne_of_toNat (by omega)), z3 _ (by omega) (ne_of_toNat (by omega)), v2, lo _ (by omega)]
      · rw [o93 q q1 (by omega) (by omega), o32 q q1 (by omega) (by omega) (by omega)]
    · rw [ite_eq_right e]
      refine (h1.row i i0 (by omega)).frame (by omega) hPb (by omega) fun q q1 q2 => ?_
      rw [o93 q q1 (by omega) (by omega), o32 q q1 (by omega) (by omega) (by omega), g2 q q1 (by omega)]
  · rcases (hA7 x).mp ⟨j', hx⟩ with rfl | ⟨j2, h2⟩
    · exact ⟨hh, n, hhl, h0, Nat.lt_succ_self _, hx0⟩
    · obtain ⟨h', i, a1, a2, a3, a4⟩ := hen j2 x h2
      exact ⟨h', i, a1, a2, by omega, a4⟩
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.ps_intern_wp
