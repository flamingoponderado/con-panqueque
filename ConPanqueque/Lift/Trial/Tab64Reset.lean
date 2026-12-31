import ConPanqueque.Lift.Trial.Tab64Put

/-!
# Trial: emptying a table with 16-byte slots

`tab_clear_wp`, `tab_reset_wp`: the table is the empty map after either; nothing changes outside
it.  Only the keys are cleared; the words given back to the system may still hold values, which
is why the runtime assumption is `DropOk`.
-/

namespace ConPanqueque.Lift.T64
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial ConPanqueque.Lift.Memo

variable {σ : Type}

/-! ### The empty map -/

theorem fget_empty {bits : Nat} {slots : List (Option (W × W))}
    (hI : OA.Inv Prod.fst (home4 bits) slots) (h : ∀ (j : Nat) e, slots[j]? ≠ some (some e)) :
    fget bits slots = fun _ => 0 := by
  funext k
  unfold fget
  cases hg : OA.get Prod.fst (home4 bits) slots k with
  | none => rfl
  | some e =>
    obtain ⟨⟨j, hj⟩, -⟩ := (OA.get_some_iff hI).mp hg
    exact absurd hj (h j e)

theorem load_zero {ι : Type} : ∀ {l : List (Option ι)}, OA.load l = 0 → ∀ (j : Nat) e, l[j]? ≠ some (some e)
  | [], _, j, e => by simp
  | some _ :: l, h, _, _ => by simp [OA.load] at h
  | none :: l, _, 0, e => by simp
  | none :: l, h, j + 1, e => by
    have := load_zero (l := l) (by simpa [OA.load] using h) j e
    simpa using this

theorem Rep.desc {C : Ctx} {m : W → W} {d p b nb : W} {cap ib bits : Nat}
    {slots : List (Option (W × W))} (h : Rep C m d p cap ib b nb bits slots) :
    Desc m d b nb bits cap ib (OA.load slots) := ⟨h.d0, h.d1, h.d2, h.d3, h.d4, h.d5, h.d6, h.d7⟩

/-- A cleared table is the empty map. -/
theorem Map64.empty {C : Ctx} {m : W → W} {d p b nb : W} {cap ib bits : Nat} (hL : Lay C d p cap)
    (h2 : 2 ≤ ib) (h3 : ib ≤ bits) (hc : bits ≤ cap) (hS : Sides p cap b nb)
    (hD : Desc m d b nb bits cap ib 0) (z1 : ∀ j, j < 2 ^ cap → m (s16 b j) = 0)
    (z2 : ∀ j, j < 2 ^ cap → m (s16 nb j) = 0) : Map64 C m d p cap (fun _ => 0) := by
  have h28 := hL.cap_le
  have hp : 2 ^ bits ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hc
  have hI : OA.Inv Prod.fst (home4 bits) (List.replicate (2 ^ bits) (none : Option (W × W))) :=
    OA.Inv.empty (Nat.two_pow_pos _) fun k => home4_lt (by omega) k
  refine ⟨ib, b, nb, bits, List.replicate (2 ^ bits) none, {
    lo := h2
    il := h3
    le := hc
    sides := hS
    d0 := hD.d0
    d1 := hD.d1
    d2 := hD.d2
    d3 := by rw [OA.load_replicate]; exact hD.d3
    d4 := hD.d4
    d5 := hD.d5
    d6 := hD.d6
    d7 := hD.d7
    len := List.length_replicate
    inv := hI
    key := fun j o hj => by
      have hl := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_replicate] at hl
      obtain rfl : o = none := (List.mem_replicate.mp (List.mem_of_getElem? hj)).2
      exact z1 j (by omega)
    val := fun j e hj => absurd hj OA.replicate_get
    z1 := fun j _ hj => z1 j hj
    z2 := z2 }, by rw [OA.load_replicate]; exact Nat.two_pow_pos _, ?_⟩
  exact (fget_empty hI fun j e hj => absurd hj OA.replicate_get).symm

/-! ### The descriptor -/

section
variable {m : W → W} {d b nb : W} {bits cap ib n k : Nat}

theorem Desc.congr {m' : W → W} (h : Desc m d b nb bits cap ib n) (hdf : d.toNat + 64 < 2 ^ 64)
    (e : ∀ a : W, d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → m' a = m a) :
    Desc m' d b nb bits cap ib n := by
  have q : ∀ j : Nat, j < 64 → m' (d + BitVec.ofNat 64 j) = m (d + BitVec.ofNat 64 j) := fun j hj => by
    have := addK d j (by omega); exact e _ (by omega) (by omega)
  exact ⟨(e d (by omega) (by omega)).trans h.d0, (q 8 (by decide)).trans h.d1, (q 16 (by decide)).trans h.d2,
    (q 24 (by decide)).trans h.d3, (q 32 (by decide)).trans h.d4, (q 40 (by decide)).trans h.d5,
    (q 48 (by decide)).trans h.d6, (q 56 (by decide)).trans h.d7⟩

/-- The count set to zero. -/
theorem Desc.zero (h : Desc m d b nb bits cap ib n) (hdf : d.toNat + 64 < 2 ^ 64) :
    Desc (upd1 m (d + 24) 0) d b nb bits cap ib 0 := by
  have q : ∀ j : Nat, j < 64 → j ≠ 24 → upd1 m (d + 24) 0 (d + BitVec.ofNat 64 j) = m (d + BitVec.ofNat 64 j) :=
    fun j hj hn => by
      have := addK d j (by omega); have := addK d 24 (by omega)
      exact upd1_ne _ _ (ne_of_toNat (by
        show (d + BitVec.ofNat 64 j).toNat ≠ (d + BitVec.ofNat 64 24).toNat; omega))
  have q0 : upd1 m (d + 24) 0 d = m d := upd1_ne _ _ (ne_of_toNat (by
    have := addK d 24 (by omega); show d.toNat ≠ (d + BitVec.ofNat 64 24).toNat; omega))
  exact ⟨q0.trans h.d0, (q 8 (by decide) (by decide)).trans h.d1, (q 16 (by decide) (by decide)).trans h.d2,
    upd1_self _ _ _, (q 32 (by decide) (by decide)).trans h.d4, (q 40 (by decide) (by decide)).trans h.d5,
    (q 48 (by decide) (by decide)).trans h.d6, (q 56 (by decide) (by decide)).trans h.d7⟩

/-- Another size of the live area. -/
theorem Desc.size (h : Desc m d b nb bits cap ib n) (hdf : d.toNat + 64 < 2 ^ 64) (h28 : k ≤ 28)
    (h1 : 1 ≤ k) :
    Desc (upd1 (upd1 (upd1 (upd1 m (d + 8) (64 - BitVec.ofNat 64 k)) (d + 16) (b + (1 : W) <<< (k + 4)))
        (d + 32) ((1 : W) <<< (k - 1))) (d + 56) (BitVec.ofNat 64 k)) d b nb k cap ib n ∧
      ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) →
        upd1 (upd1 (upd1 (upd1 m (d + 8) (64 - BitVec.ofNat 64 k)) (d + 16) (b + (1 : W) <<< (k + 4)))
          (d + 32) ((1 : W) <<< (k - 1))) (d + 56) (BitVec.ofNat 64 k) a = m a := by
  have h1w : (1 : W).toNat = 1 := rfl
  have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have k8 : 64 - BitVec.ofNat 64 k = BitVec.ofNat 64 (64 - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hkk, show (64 : W).toNat = 64 from rfl, BitVec.toNat_ofNat]; omega
  have k16 : b + (1 : W) <<< (k + 4) = s16 b (2 ^ k) := by
    have hp3 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    rw [s16, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, h1w, Nat.one_shiftLeft, hp3,
      BitVec.toNat_ofNat]
  have k32 : (1 : W) <<< (k - 1) = BitVec.ofNat 64 (2 ^ (k - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, h1w, Nat.one_shiftLeft, BitVec.toNat_ofNat]
  rw [k8, k16, k32]
  have up : ∀ (m : W → W) (a w c : W), upd1 m a w c = if c.toNat = a.toNat then w else m c :=
    fun m a w c => by simp only [upd1, BitVec.toNat_inj]
  have d8 : (d + 8).toNat = d.toNat + 8 := addK d 8 (by omega)
  have d16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
  have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  have d32 : (d + 32).toNat = d.toNat + 32 := addK d 32 (by omega)
  have d40 : (d + 40).toNat = d.toNat + 40 := addK d 40 (by omega)
  have d48 : (d + 48).toNat = d.toNat + 48 := addK d 48 (by omega)
  have d56 : (d + 56).toNat = d.toNat + 56 := addK d 56 (by omega)
  obtain ⟨r0, -, -, r3, -, r5, r6, -⟩ := h
  refine ⟨?_, fun a ha => ?_⟩
  · constructor <;> simp only [up, d8, d16, d24, d32, d40, d48, d56] <;> simp <;>
      first | exact r0 | exact r3 | exact r5 | exact r6
  · rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)),
      upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]

end

/-! ### Clearing the keys -/

/-- **The clearing loop**, 64 bytes a round; `loc p`: the variables with the pointer at `p`. -/
theorem wp_clear4 {C : Ctx} {s : St σ} {b : W} {N : Nat} {cond : List W → St σ → Option W}
    {body : List W → PM σ SR} (loc : W → List W) {X : MlS → W → St σ → Prop} {Q : SR → St σ → Prop}
    (hcond : ∀ p s, cond (loc p) s = some (if p < s16 b (4 * N) then 1 else 0))
    (hbody : ∀ p, body (loc p) = PM.upd (fun m => st64 C m p 0) (PM.upd (fun m => st64 C m (p + 16) 0)
      (PM.upd (fun m => st64 C m (p + 32) 0) (PM.upd (fun m => st64 C m (p + 48) 0)
        (PM.pure (SR.norm (loc (p + 64))))))))
    (hfit : b.toNat + 16 * (4 * N) < 2 ^ 64)
    (hdom : ∀ j, j < 4 * N → C.dom (s16 b j) = true)
    (hQ : ∀ (m : W → W) c, (∀ j, j < 4 * N → m (s16 b j) = 0) →
      (∀ a : W, (∀ j, j < 4 * N → a ≠ s16 b j) → m a = s.mem a) →
      Q (SR.norm (loc (s16 b (4 * N)))) ⟨m, c, s.ffi⟩) :
    wp (PM.while cond body (loc b)) Q X s := by
  refine wp_while (fun vs s' => ∃ i, i ≤ N ∧ vs = loc (s16 b (4 * i)) ∧ s'.ffi = s.ffi ∧
    (∀ j, j < 4 * i → s'.mem (s16 b j) = 0) ∧
    ∀ a : W, (∀ j, j < 4 * N → a ≠ s16 b j) → s'.mem a = s.mem a) ?_
    ⟨0, Nat.zero_le _, by rw [Nat.mul_zero, s16_zero], rfl, fun j hj => by omega, fun _ _ => rfl⟩
  rintro vs ⟨m, c, f⟩ ⟨i, hi, rfl, hfi, hz, ho⟩
  obtain rfl : f = s.ffi := hfi
  have si := s16_toNat (b := b) (j := 4 * i) hfit (by omega)
  have sN := s16_toNat (b := b) (j := 4 * N) hfit (Nat.le_refl _)
  refine ⟨_, hcond _ _, fun h0 => ?_, fun h1 => ?_⟩
  · have : ¬ s16 b (4 * i) < s16 b (4 * N) := b2w.mp h0
    rw [BitVec.lt_def, si, sN] at this
    obtain rfl : i = N := by omega
    exact hQ m c hz ho
  · have : s16 b (4 * i) < s16 b (4 * N) := Decidable.byContradiction fun hn => h1 (b2w.mpr hn)
    rw [BitVec.lt_def, si, sN] at this
    have a1 : s16 b (4 * i) + 16 = s16 b (4 * i + 1) := s16_succ _ _
    have a2 : s16 b (4 * i) + 32 = s16 b (4 * i + 2) := by
      rw [← s16_succ, ← s16_succ, BitVec.add_assoc]; rfl
    have a3 : s16 b (4 * i) + 48 = s16 b (4 * i + 3) := by
      rw [← s16_succ, ← s16_succ, ← s16_succ, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have a4 : s16 b (4 * i) + 64 = s16 b (4 * (i + 1)) := by
      rw [show 4 * (i + 1) = 4 * i + 1 + 1 + 1 + 1 by omega, ← s16_succ, ← s16_succ, ← s16_succ, ← s16_succ,
        BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hbody, a1, a2, a3, a4]
    refine wp_st64 (hdom _ (by omega)) (wp_st64 (hdom _ (by omega)) (wp_st64 (hdom _ (by omega))
      (wp_st64 (hdom _ (by omega)) (wp_pure ⟨i + 1, by omega, rfl, rfl, fun j hj => ?_, fun a ha => ?_⟩))))
    · show upd1 (upd1 (upd1 (upd1 m _ 0) _ 0) _ 0) _ 0 (s16 b j) = 0
      simp only [upd1]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · rfl
      rename_i e1 e2 e3 e4
      refine hz j (Decidable.byContradiction fun hc => ?_)
      rcases (by omega : j = 4 * i ∨ j = 4 * i + 1 ∨ j = 4 * i + 2 ∨ j = 4 * i + 3) with r | r | r | r <;>
        subst r <;> contradiction
    · show upd1 (upd1 (upd1 (upd1 m _ 0) _ 0) _ 0) _ 0 a = s.mem a
      rw [upd1_ne _ _ (ha _ (by omega)), upd1_ne _ _ (ha _ (by omega)), upd1_ne _ _ (ha _ (by omega)),
        upd1_ne _ _ (ha _ (by omega))]
      exact ho a ha

/-- What the clearing loop leaves of a table. -/
theorem Rep.cleared {C : Ctx} {m m' : W → W} {d p b nb : W} {cap ib bits N : Nat}
    {slots : List (Option (W × W))} (h : Rep C m d p cap ib b nb bits slots) (hL : Lay C d p cap)
    (hN : 2 ^ bits = 4 * N) (hz : ∀ j, j < 4 * N → m' (s16 b j) = 0)
    (ho : ∀ a : W, (∀ j, j < 4 * N → a ≠ s16 b j) → m' a = m a) :
    (∀ j, j < 2 ^ cap → m' (s16 b j) = 0) ∧ (∀ j, j < 2 ^ cap → m' (s16 nb j) = 0) ∧
      ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ a.toNat) → m' a = m a := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  have hp := h.pows.1; have hf := hL.fits
  have out : ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ a.toNat) → m' a = m a := fun a ha =>
    ho a fun j hj => ne_of_toNat (by
      have := s16_toNat (b := b) (j := j) (n := 2 ^ cap) (by omega) (by omega); omega)
  refine ⟨fun j hj => ?_, fun j hj => ?_, out⟩
  · by_cases hj' : j < 4 * N
    · exact hz j hj'
    · rw [ho _ fun i hi e => hj' (by
        rw [s16_inj (n := 2 ^ cap) (by omega) (by omega) (by omega) e]; exact hi)]
      exact h.z1 j (by omega) hj
  · have := s16_toNat (b := nb) (j := j) (n := 2 ^ cap) (by omega) (by omega)
    rw [out _ (by omega)]; exact h.z2 j hj

theorem ib_of {ib cap : Nat} (h1 : ib < 29) (h2 : cap < 29) :
    (BitVec.ofNat 64 ib ||| BitVec.ofNat 64 cap <<< (8 : Nat)) &&& 255 = BitVec.ofNat 64 ib := by
  have k : ∀ i, i < 29 → ∀ c, c < 29 →
      ((BitVec.ofNat 64 i ||| BitVec.ofNat 64 c <<< (8 : Nat)) &&& 255 : W) = BitVec.ofNat 64 i := by decide
  exact k ib h1 cap h2

/-- The area from slot `k` on is given back. -/
theorem wp_drop_tail {C : Ctx} {s : St σ} {d p b nb : W} {cap k N : Nat} (hL : Lay C d p cap)
    (hS : Sides p cap b nb) (hk : k ≤ N) (hN : N ≤ 2 ^ cap) (hf : DropOk s.ffi relName) {pm : PM σ SR}
    {X : MlS → W → St σ → Prop} {Q : SR → St σ → Prop}
    (h : ∀ m' f', SameF s.ffi f' → (∀ c, s.mem c = 0 → m' c = 0) →
      (∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ a.toNat) → m' a = s.mem a) →
      wp pm Q X { s with mem := m', ffi := f' }) :
    wp (PM.ffi C relName 0 0 (s16 b k) (s16 b N - s16 b k) pm) Q X s := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hS.facts hL
  have hpf := hL.fits
  have s1 := s16_toNat (b := b) (j := k) (n := 2 ^ cap) (by omega) (by omega)
  have s2 := s16_toNat (b := b) (j := N) (n := 2 ^ cap) (by omega) (by omega)
  have hlen : (s16 b N - s16 b k).toNat = 16 * N - 16 * k := by rw [BitVec.toNat_sub, s1, s2]; omega
  refine wp_call_drop hf ?_ fun m' f' hf' hz ho => h m' f' hf' hz fun a ha => ho a fun x x1 x2 e => ?_
  · rw [hlen]
    refine ⟨by omega, fun x x1 x2 => ?_⟩
    have := align8_toNat x
    exact hL.dom _ (by omega) (by omega) (by omega)
  · have := align8_toNat x
    rw [hlen] at x2; rw [e] at this; omega

/-- The whole live area is given back. -/
theorem wp_drop_all {C : Ctx} {s : St σ} {d p b nb : W} {cap N : Nat} (hL : Lay C d p cap)
    (hS : Sides p cap b nb) (hN : N ≤ 2 ^ cap) (hf : DropOk s.ffi relName) {pm : PM σ SR}
    {X : MlS → W → St σ → Prop} {Q : SR → St σ → Prop}
    (h : ∀ m' f', SameF s.ffi f' → (∀ c, s.mem c = 0 → m' c = 0) →
      (∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ a.toNat) → m' a = s.mem a) →
      wp pm Q X { s with mem := m', ffi := f' }) :
    wp (PM.ffi C relName 0 0 b (s16 b N - b) pm) Q X s := by
  have := wp_drop_tail hL hS (Nat.zero_le N) hN hf h
  rw [s16_zero] at this; exact this

/-- What `tab_clear` and `tab_reset` leave. -/
abbrev EmptyPost (C : Ctx) (d p : W) (cap : Nat) (s s' : St σ) : Prop :=
  PutPost C d p cap (fun _ => 0) s s'

/-- **`tab_clear` empties a table.** -/
theorem tab_clear_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {d p keep : W} {cap : Nat}
    {f : W → W} (hL : Lay C d p cap) (h : Map64 C s.mem d p cap f) (hf : DropOk s.ffi relName) :
    wp (Nm.l_tab_clear C d keep 4) (fun _ s' => EmptyPost C d p cap s s') X s := by
  obtain ⟨ib, b, nb, bits, slots, h, hl, rfl⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  obtain ⟨p1, p2, p3⟩ := h.pows
  have h2 := h.lo; have h3 := h.il; have hc := h.le; have h28 := hL.cap_le
  have hap := hL.ap; have hda := hL.d_al; have hdf := hL.d_fits; have hpf := hL.fits
  simp only [Apart] at hap
  have hp27 : 2 ^ (bits - 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  have D : ∀ j : Nat, j % 8 = 0 → j < 64 → C.dom (d + BitVec.ofNat 64 j) = true := fun j j1 j2 => by
    have := addK d j (by omega); exact hL.d_dom _ (by omega) (by omega) (by omega)
  show wp (Nm.s_tab_clear C d keep 4).1 _ _ _
  dsimp only [Nm.s_tab_clear]
  refine wp_ev ((hL.rd s.mem (k := 24) (by decide) (by decide)).trans (congrArg some h.d3)) ?_
  refine wp_ite (fun h0 => wp_pure ?_) fun _ => ?_
  · have : OA.load slots = 0 := by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl] at this; omega
    exact ⟨SameF.refl _, ⟨ib, b, nb, bits, slots, h, hl, (fget_empty h.inv (load_zero this)).symm⟩, fun _ _ => rfl⟩
  refine wp_ev ((hL.rd0 s.mem).trans (congrArg some h.d0))
    (wp_ev ((hL.rd s.mem (k := 16) (by decide) (by decide)).trans (congrArg some h.d2)) ?_)
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ bits = 4 * N := ⟨2 ^ (bits - 2), by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega⟩
  rw [ite_eq_left (rfl : (4 : W) = 4)]
  refine wp_retS (wp_seqM (fun vs s' => vs = [b, d, keep, 4] ∧ SameF s.ffi s'.ffi ∧
    (∀ j, j < 2 ^ cap → s'.mem (s16 b j) = 0) ∧ (∀ j, j < 2 ^ cap → s'.mem (s16 nb j) = 0) ∧
    ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ a.toNat) → s'.mem a = s.mem a) ?_ ?_)
  · rw [hN]
    refine wp_popS (wp_seqS (wp_clear4 (fun q => [s16 b (4 * N), q, b, d, keep, 4]) (fun _ _ => rfl)
      (fun _ => rfl) (by omega) (fun j hj => (h.sides.slot hL (j := j) (by omega)).2.2.1) fun m c hz ho => ?_))
    obtain ⟨z1, z2, o⟩ := h.cleared hL hN hz ho
    refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, SameF.refl _, z1, z2, o⟩
    refine wp_drop_all (s := ⟨m, c, s.ffi⟩) (N := 4 * N) hL h.sides (by omega) hf ?_
    intro m' f' hf' hz' ho'
    exact wp_pure ⟨rfl, hf', fun j hj => hz' _ (z1 j hj), fun j hj => hz' _ (z2 j hj),
      fun a ha => (ho' a ha).trans (o a ha)⟩
  · rintro _ ⟨m1, c1, f'⟩ ⟨rfl, hf1, z1, z2, o⟩
    have z1 : ∀ j, j < 2 ^ cap → m1 (s16 b j) = 0 := z1
    have z2 : ∀ j, j < 2 ^ cap → m1 (s16 nb j) = 0 := z2
    have o : ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ a.toNat) → m1 a = s.mem a := o
    have hD := (h.desc.congr (m' := m1) hdf fun a a1 a2 => o a (by omega)).zero hdf
    have o2 : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → upd1 m1 (d + 24) 0 a = m1 a :=
      fun a ha => upd1_ne _ _ (ne_of_toNat (by
        have := addK d 24 (by omega); show a.toNat ≠ (d + BitVec.ofNat 64 24).toNat; omega))
    have fin : ∀ (m3 : W → W) k, ib ≤ k → k ≤ cap → Desc m3 d b nb k cap ib 0 →
        (∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → m3 a = m1 a) →
        Map64 C m3 d p cap (fun _ => 0) ∧ ∀ a, ¬ Own d p cap a → m3 a = s.mem a := fun m3 k k1 k2 hD3 o3 => by
      refine ⟨Map64.empty hL h2 k1 k2 h.sides hD3 (fun j hj => ?_) fun j hj => ?_, fun a ha => ?_⟩
      · obtain ⟨q1, -⟩ := h.sides.slot hL hj
        rw [o3 _ (by omega)]; exact z1 j hj
      · obtain ⟨q1, -⟩ := h.sides.symm.slot hL hj
        rw [o3 _ (by omega)]; exact z2 j hj
      · simp only [Own, not_or] at ha
        rw [o3 a (by omega), o a (by omega)]
    refine wp_st64 (D 24 (by decide) (by decide)) ?_
    refine wp_ev ((hL.rd _ (k := 56) (by decide) (by decide)).trans (congrArg some hD.d7)) ?_
    refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (wp_pure ⟨hf1, fin _ bits h3 hc hD o2⟩))
    refine wp_ev ((hL.rd _ (k := 48) (by decide) (by decide)).trans (congrArg some hD.d6)) ?_
    rw [ib_of (by omega) (by omega)]
    have hii : (BitVec.ofNat 64 ib).toNat = ib := by rw [BitVec.toNat_ofNat]; omega
    have hi4 : (BitVec.ofNat 64 ib + 4).toNat = ib + 4 := by
      rw [BitVec.toNat_add, hii, show (4 : W).toNat = 4 from rfl]; omega
    have hi1 : (BitVec.ofNat 64 ib - 1).toNat = ib - 1 := by
      rw [BitVec.toNat_sub, hii, show (1 : W).toNat = 1 from rfl]; omega
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hi4, hi1, ite_eq_left (by omega), ite_eq_left (by omega)]
    obtain ⟨hD3, o3⟩ := hD.size (k := ib) hdf (by omega) (by omega)
    exact wp_st64 (D 8 (by decide) (by decide)) (wp_st64 (D 16 (by decide) (by decide))
      (wp_st64 (D 32 (by decide) (by decide)) (wp_st64 (D 56 (by decide) (by decide))
      (wp_pure (wp_pure ⟨hf1, fin _ ib (Nat.le_refl _) (by omega) hD3 fun a ha => (o3 a ha).trans (o2 a ha)⟩)))))

/-- **The size the emptied table keeps**, from any first size. -/
theorem wp_size' {s : St σ} {n : W} {ib bits : Nat} {r0 r1 : W} {rest : List W} (h1 : 1 ≤ ib)
    (hib : ib ≤ bits) (h28 : bits ≤ 28) (hn : n.toNat < 2 ^ (bits - 1)) {X : MlS → W → St σ → Prop}
    {Q : SR → St σ → Prop}
    (hQ : ∀ k c, ib ≤ k → k ≤ bits →
      Q (SR.norm (BitVec.ofNat 64 k :: r0 :: r1 :: n :: rest)) ⟨s.mem, c, s.ffi⟩) :
    wp (PM.while (fun x1 _ => Option.bind
        (if BitVec.toNat (List.getD x1 0 0 - 1) < 64 then
          some ((1 : W) <<< BitVec.toNat (List.getD x1 0 0 - 1)) else none)
        fun y => some (if y ≤ List.getD x1 3 0 then 1 else 0))
      (fun x => PM.pure (SR.norm (List.set x 0 (List.getD x 0 0 + 1))))
      (BitVec.ofNat 64 ib :: r0 :: r1 :: n :: rest)) Q X s := by
  refine wp_while (fun vs s' => ∃ k, ib ≤ k ∧ k ≤ bits ∧
    vs = BitVec.ofNat 64 k :: r0 :: r1 :: n :: rest ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_
    ⟨ib, Nat.le_refl _, hib, rfl, rfl, rfl⟩
  rintro vs ⟨m', c', f'⟩ ⟨k, k1, k2, rfl, rfl, rfl⟩
  have e1 : (BitVec.ofNat 64 k - 1).toNat = k - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
  have hp : 2 ^ (k - 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  have e2 : ((1 : W) <<< (k - 1)).toNat = 2 ^ (k - 1) := by
    rw [BitVec.toNat_shiftLeft, show (1 : W).toNat = 1 from rfl, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp (by decide))
  refine ⟨if (1 : W) <<< (k - 1) ≤ n then 1 else 0, ?_, fun _ => hQ k c' k1 k2, fun h1 => ?_⟩
  · simp only [List.getD_cons_zero, List.getD_cons_succ, e1]
    rw [ite_eq_left (by omega : k - 1 < 64)]; rfl
  · have hle : (1 : W) <<< (k - 1) ≤ n := Decidable.byContradiction fun hc => h1 (b2w.mpr hc)
    rw [BitVec.le_def, e2] at hle
    have hlt : k < bits := Decidable.byContradiction fun hc => by
      have : 2 ^ (bits - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine wp_pure ⟨k + 1, by omega, hlt, ?_, rfl, rfl⟩
    refine congrArg (· :: r0 :: r1 :: n :: rest) (BitVec.eq_of_toNat_eq ?_)
    show (BitVec.ofNat 64 k + 1).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]
    omega

/-- **`tab_reset` empties a table.** -/
theorem tab_reset_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {d p : W} {cap : Nat}
    {f : W → W} (hL : Lay C d p cap) (h : Map64 C s.mem d p cap f) (hf : DropOk s.ffi relName) :
    wp (Nm.l_tab_reset C d 4) (fun _ s' => EmptyPost C d p cap s s') X s := by
  obtain ⟨ib, b, nb, bits, slots, h, hl, rfl⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  obtain ⟨p1, p2, p3⟩ := h.pows
  have h2 := h.lo; have h3 := h.il; have hc := h.le; have h28 := hL.cap_le
  have hap := hL.ap; have hda := hL.d_al; have hdf := hL.d_fits; have hpf := hL.fits
  simp only [Apart] at hap
  have hp27 : 2 ^ (bits - 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  have hnn : (BitVec.ofNat 64 (OA.load slots)).toNat = OA.load slots := by rw [BitVec.toNat_ofNat]; omega
  have D : ∀ j : Nat, j % 8 = 0 → j < 64 → C.dom (d + BitVec.ofNat 64 j) = true := fun j j1 j2 => by
    have := addK d j (by omega); exact hL.d_dom _ (by omega) (by omega) (by omega)
  show wp (Nm.s_tab_reset C d 4).1 _ _ _
  dsimp only [Nm.s_tab_reset]
  refine wp_ev ((hL.rd s.mem (k := 24) (by decide) (by decide)).trans (congrArg some h.d3)) ?_
  refine wp_ite (fun h0 => wp_pure ?_) fun _ => ?_
  · have : OA.load slots = 0 := by
      have := congrArg BitVec.toNat h0
      rw [hnn, show (0 : W).toNat = 0 from rfl] at this; omega
    exact ⟨SameF.refl _, ⟨ib, b, nb, bits, slots, h, hl, (fget_empty h.inv (load_zero this)).symm⟩, fun _ _ => rfl⟩
  refine wp_ev ((hL.rd0 s.mem).trans (congrArg some h.d0))
    (wp_ev ((hL.rd s.mem (k := 16) (by decide) (by decide)).trans (congrArg some h.d2)) ?_)
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ bits = 4 * N := ⟨2 ^ (bits - 2), by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega⟩
  rw [ite_eq_left (rfl : (4 : W) = 4), hN]
  generalize hcn : BitVec.ofNat 64 (OA.load slots) = cn at hnn ⊢
  refine wp_retS (wp_seqM (fun vs s' => vs = [s16 b (4 * N), b, cn, d, 4] ∧ s'.ffi = s.ffi ∧
    (∀ j, j < 2 ^ cap → s'.mem (s16 b j) = 0) ∧ (∀ j, j < 2 ^ cap → s'.mem (s16 nb j) = 0) ∧
    ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ a.toNat) → s'.mem a = s.mem a) ?_ ?_)
  · refine wp_popS (wp_clear4 (fun q => [q, s16 b (4 * N), b, cn, d, 4]) (fun _ _ => rfl)
      (fun _ => rfl) (by omega) (fun j hj => (h.sides.slot hL (j := j) (by omega)).2.2.1) fun m c hz ho => ?_)
    obtain ⟨z1, z2, o⟩ := h.cleared hL hN hz ho
    exact ⟨rfl, rfl, z1, z2, o⟩
  · rintro _ ⟨m1, c1, f'⟩ ⟨rfl, hf1, z1, z2, o⟩
    obtain rfl : f' = s.ffi := hf1
    have z1 : ∀ j, j < 2 ^ cap → m1 (s16 b j) = 0 := z1
    have z2 : ∀ j, j < 2 ^ cap → m1 (s16 nb j) = 0 := z2
    have o : ∀ a : W, (a.toNat < b.toNat ∨ b.toNat + 16 * 2 ^ cap ≤ a.toNat) → m1 a = s.mem a := o
    have hD := (h.desc.congr (m' := m1) hdf fun a a1 a2 => o a (by omega)).zero hdf
    have o2 : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → upd1 m1 (d + 24) 0 a = m1 a :=
      fun a ha => upd1_ne _ _ (ne_of_toNat (by
        have := addK d 24 (by omega); show a.toNat ≠ (d + BitVec.ofNat 64 24).toNat; omega))
    have fin : ∀ (m3 : W → W) k, ib ≤ k → k ≤ cap → Desc m3 d b nb k cap ib 0 →
        (∀ j, j < 2 ^ cap → m3 (s16 b j) = 0) → (∀ j, j < 2 ^ cap → m3 (s16 nb j) = 0) →
        (∀ a, ¬ Own d p cap a → m3 a = m1 a) →
        Map64 C m3 d p cap (fun _ => 0) ∧ ∀ a, ¬ Own d p cap a → m3 a = s.mem a :=
      fun m3 k k1 k2 hD3 y1 y2 o3 => ⟨Map64.empty hL h2 k1 k2 h.sides hD3 y1 y2, fun a ha => by
        rw [o3 a ha]; simp only [Own, not_or] at ha; exact o a (by omega)⟩
    have sb : ∀ (m3 : W → W), (∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → m3 a = m1 a) →
        (∀ j, j < 2 ^ cap → m3 (s16 b j) = 0) ∧ (∀ j, j < 2 ^ cap → m3 (s16 nb j) = 0) ∧
        ∀ a, ¬ Own d p cap a → m3 a = m1 a := fun m3 o3 => by
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun a ha => ?_⟩
      · obtain ⟨q1, -⟩ := h.sides.slot hL hj
        rw [o3 _ (by omega)]; exact z1 j hj
      · obtain ⟨q1, -⟩ := h.sides.symm.slot hL hj
        rw [o3 _ (by omega)]; exact z2 j hj
      · simp only [Own, not_or] at ha
        exact o3 a (by omega)
    refine wp_st64 (D 24 (by decide) (by decide)) ?_
    refine wp_ev ((hL.rd _ (k := 48) (by decide) (by decide)).trans (congrArg some hD.d6)) ?_
    rw [ib_of (by omega) (by omega)]
    refine wp_popS (wp_seqS ?_)
    refine wp_size' (n := cn) (by omega) h3 (by omega) (by rw [hnn]; exact hl) fun k c k1 k2 => ?_
    refine wp_ev ((hL.rd _ (k := 56) (by decide) (by decide)).trans (congrArg some hD.d7)) ?_
    have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have hk4 : (BitVec.ofNat 64 k + 4).toNat = k + 4 := by
      rw [BitVec.toNat_add, hkk, show (4 : W).toNat = 4 from rfl]; omega
    have hk1 : (BitVec.ofNat 64 k - 1).toNat = k - 1 := by
      rw [BitVec.toNat_sub, hkk, show (1 : W).toNat = 1 from rfl]; omega
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    obtain ⟨y1, y2, y3⟩ := sb _ o2
    refine wp_seqS (wp_ite (fun hlt => ?_) fun _ => wp_pure (wp_pure
      ⟨SameF.refl _, fin _ bits h3 hc hD y1 y2 y3⟩))
    have hkb : k < bits := by
      rw [BitVec.lt_def, hkk, BitVec.toNat_ofNat] at hlt; omega
    have hkp : 2 ^ k ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hk4, hk1, ite_eq_left (by omega), ite_eq_left (by omega)]
    obtain ⟨hD3, o3⟩ := hD.size (k := k) hdf (by omega) (by omega)
    obtain ⟨x1, x2, x3⟩ := sb _ fun a ha => (o3 a ha).trans (o2 a ha)
    refine wp_st64 (D 8 (by decide) (by decide)) (wp_st64 (D 16 (by decide) (by decide))
      (wp_st64 (D 32 (by decide) (by decide)) (wp_st64 (D 56 (by decide) (by decide)) ?_)))
    have k16 : b + (1 : W) <<< (k + 4) = s16 b (2 ^ k) := by
      have hp3 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
      apply BitVec.eq_of_toNat_eq
      rw [s16, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, show (1 : W).toNat = 1 from rfl,
        Nat.one_shiftLeft, hp3, BitVec.toNat_ofNat]
    refine wp_ite (fun _ => wp_popS ?_) fun _ => wp_pure (wp_pure
      ⟨SameF.refl _, fin _ k k1 (by omega) hD3 x1 x2 x3⟩)
    rw [k16] at hD3 x1 x2 x3 ⊢
    refine wp_drop_tail (s := ⟨_, c, s.ffi⟩) (k := 2 ^ k) (N := 4 * N) hL h.sides (by omega) (by omega) hf ?_
    intro m' f' hf' hz' ho'
    refine wp_pure (wp_pure (X := X) ⟨hf', fin m' k k1 (by omega) (hD3.congr hdf fun a a1 a2 => ho' a (by omega))
      (fun j hj => hz' _ (x1 j hj)) (fun j hj => hz' _ (x2 j hj)) fun a ha => ?_⟩)
    rw [ho' a (by simp only [Own, not_or] at ha; omega)]; exact x3 a ha

end ConPanqueque.Lift.T64

#print axioms ConPanqueque.Lift.T64.tab_clear_wp
#print axioms ConPanqueque.Lift.T64.tab_reset_wp
