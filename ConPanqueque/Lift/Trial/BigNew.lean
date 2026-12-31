import ConPanqueque.Lift.Trial.Big64

/-!
# Trial: `bg_intern`

The big numbers with their limbs (`BigC`).  **`bg_intern_wp`**: the number whose limbs are at `p`: its id if it is stored, a new row if it is not.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat pair_hi pair_lo pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

/-- Limb `o` of the pool. -/
def BLA (o : Nat) : W := 317827579904 + nw o <<< (2 : Nat)

theorem BLA_toNat {o : Nat} (h : o ≤ 2 ^ 32) : (BLA o).toNat = 317827579904 + 4 * o := by
  have e : (317827579904 : W).toNat = 317827579904 := rfl
  simp only [BLA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega

theorem slot4_BLA {o i : Nat} (h : o + i ≤ 2 ^ 32) : slot4 (BLA o) i = BLA (o + i) := by
  apply BitVec.eq_of_toNat_eq
  have e := BLA_toNat (o := o) (by omega)
  rw [slot4_toNat (n := i) (by omega) (Nat.le_refl _), e, BLA_toNat h]; omega

/-! ### The hash of a number -/

def ch1 (h v : W) : W := ((h <<< (23 : Nat) ||| h >>> (41 : Nat)) ^^^ v) * 14029467366897019727
def ch2 (g v : W) : W := ((g <<< (29 : Nat) ||| g >>> (35 : Nat)) ^^^ v) * 11400714819323198485

/-- Eight words at a time, in two chains. -/
def hlong (l : List Nat) (r : W × W) : Nat → W × W
  | 0 => r
  | k + 1 => (ch1 (hlong l r k).1 (wd l (8 * k) + wd l (8 * k + 1) + wd l (8 * k + 2) + wd l (8 * k + 3)),
      ch2 (hlong l r k).2 (wd l (8 * k + 4) + wd l (8 * k + 5) + wd l (8 * k + 6) + wd l (8 * k + 7)))

/-- The words from `i` on. -/
def htail (l : List Nat) (h : W) (i : Nat) : Nat → W
  | 0 => h
  | k + 1 => ch1 (htail l h i k) (wd l (i + k))

def hblk (l : List Nat) (h : W) (b : Nat) : W :=
  if b = 0 then h else (hlong l (h, 1609587929392839161) b).1 ^^^
    ((hlong l (h, 1609587929392839161) b).2 ^^^ (hlong l (h, 1609587929392839161) b).2 >>> (31 : Nat)) * 1609587929392839161

/-- The hash before the last mixing. -/
def hsum (l : List Nat) : W :=
  let h := htail l (hblk l (nw l.length * 11400714819323198485) (l.length / 2 / 8)) (8 * (l.length / 2 / 8)) (l.length / 2 - 8 * (l.length / 2 / 8))
  if l.length % 2 = 0 then h else ch1 h (nw (l.getD (l.length - 1) 0))

/-- The hash of a number. -/
def bhash (l : List Nat) : W := ((hsum l ^^^ hsum l >>> (29 : Nat)) * 1609587929392839161) >>> (32 : Nat)

theorem bhash_lt (l : List Nat) : (bhash l).toNat < 2 ^ 32 := by
  rw [bhash, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := ((hsum l ^^^ hsum l >>> (29 : Nat)) * 1609587929392839161).isLt
  omega

theorem bw_pair {h : W} {i : Nat} (h1 : h.toNat < 2 ^ 32) (h2 : i < 2 ^ 32) : bw h.toNat i = pair h (nw i) := by
  rw [← or_bw h1 h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

/-- **The big numbers `1 .. N - 1`**, number `i` with limbs `L i`. -/
structure BigC (C : Ctx) (m : W → W) (N : Nat) (off : Nat → Nat) (L : Nat → List Nat) (keep : Nat) : Prop where
  rep : BigRep C m N off (fun i => (L i).length) (fun i => (bhash (L i)).toNat) keep
  el : ∀ i, 1 ≤ i → i < N → ∀ (k : Nat) x, (L i)[k]? = some x → ld32 C m (BLA (off i + k)) = some (nw x) ∧ x < 2 ^ 32
  sz : ∀ i, 1 ≤ i → i < N → 2 ≤ (L i).length ∧ (L i).length ≤ 2 ^ 25 ∧ (L i).getLast? ≠ some 0
  dis : ∀ i j, 1 ≤ i → i < N → 1 ≤ j → j < N → L i = L j → i = j

/-- What `bg_intern` may write. -/
def InOwn (q : W) : Prop :=
  TrimOwn q ∨ (138512695296 ≤ q.toNat ∧ q.toNat < 138512695296 + 2 ^ 28)

theorem join_eq {C : Ctx} {m : W → W} {a lo hi : W} (h8 : a.toNat % 8 = 0) (hr : a.toNat + 8 < 2 ^ 64) (h1 : ld32 C m a = some lo) (h2 : ld32 C m (a + 4) = some hi) :
    m a = hi <<< (32 : Nat) ||| lo := by
  have e4 : (a + 4).toNat = a.toNat + 4 := addK a 4 (by omega)
  have a1 : align8 a = a := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have a2 : align8 (a + 4) = a := BitVec.eq_of_toNat_eq (by rw [align8_toNat, e4]; omega)
  rw [ld32_eq C m (by omega), a1] at h1
  rw [ld32_eq C m (by omega), a2] at h2
  split at h1
  · rename_i hd
    rw [ite_eq_left hd, ite_eq_right (by omega)] at h2
    have h1 := Option.some.inj h1
    have h2 := Option.some.inj h2
    try rw [ite_eq_left h8] at h1
    have hv := (m a).isLt
    have hl : lo.toNat = (m a).toNat % 4294967296 := by rw [← h1, lo32, BitVec.toNat_ofNat]; omega
    have hh : hi.toNat = (m a).toNat / 4294967296 := by rw [← h2, hi32, BitVec.toNat_ofNat]; omega
    apply BitVec.eq_of_toNat_eq
    refine Eq.trans ?_ (pair_toNat (f := hi) (n := lo) (by omega) (by omega)).symm
    omega
  · exact nomatch h1

theorem BigRep.bnd {C : Ctx} {m : W → W} {N keep : Nat} {off len hs : Nat → Nat} (h : BigRep C m N off len hs keep) {i : Nat} (h1 : 1 ≤ i) (h2 : i < N) :
    off i + len i ≤ off N := by
  have := off_mono h.step (N - (i + 1)) (i + 1) (by omega) (by omega)
  rw [show i + 1 + (N - (i + 1)) = N by omega, h.step i h1 h2] at this
  omega

/-- Every number starts at a whole word. -/
theorem BigRep.even {C : Ctx} {m : W → W} {N keep : Nat} {off len hs : Nat → Nat} (h : BigRep C m N off len hs keep) : ∀ {i : Nat}, 1 ≤ i → i ≤ N → off i % 2 = 0
  | 1, _, _ => by rw [h.off1]
  | i + 2, _, h2 => by rw [h.step (i + 1) (by omega) (by omega)]; have := h.even (i := i + 1) (by omega) (by omega); omega

/-- What `bg_intern` answers: an old number, or a new one. -/
def BgPost (C : Ctx) (N : Nat) (off : Nat → Nat) (L : Nat → List Nat) (keep : Nat) (l : List Nat) (s : St σ) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, ¬ InOwn q → s'.mem q = s.mem q) ∧
    ((∃ j, 1 ≤ j ∧ j < N ∧ L j = l ∧ w = nw j ∧ BigC C s'.mem N off L keep) ∨
      ((∀ j, 1 ≤ j → j < N → L j ≠ l) ∧ w = nw N ∧ N < 2 ^ 24 ∧
        BigC C s'.mem (N + 1) (fun i => if i = N + 1 then off N + (l.length + 1) / 2 * 2 else off i) (fun i => if i = N then l else L i) keep))


theorem bg_intern_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hC : Region.Dom C) (hB : DomB C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {N : Nat}
    {off : Nat → Nat} {L : Nat → List Nat} {keep : Nat} (hl : BigC C s.mem N off L keep) (hf : DropOk s.ffi relName)
    {l : List Nat} {p : W} (hp : Src C s.mem p l) (h2 : 2 ≤ l.length) (hlen : l.length < 2 ^ 32) (htop : l.getLast? ≠ some 0) (hp8 : p.toNat % 8 = 0)
    (hap : (138781130752 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 172335562752) ∨ p = BLA (off N)) :
    wp (Nm.l_bg_intern C p (nw l.length)) (BgPost C N off L keep l s) X s := by
  have hr := hl.rep
  have hN1 := hr.n0; have hN2 := hr.n1; have hPl := hr.pool
  have hL := layB hC
  have h32 : ∀ x ∈ l, x < 2 ^ 32 := hp.lim
  unfold Nm.l_bg_intern
  show wp (Nm.s_bg_intern C _ _).1 _ _ _
  dsimp only [Nm.s_bg_intern]
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => wp_retS ?_
  have h25 : l.length ≤ 2 ^ 25 := by
    have q : ¬ (33554432 : W).toNat < (nw l.length).toNat := q
    rw [nw_toNat hlen, show (33554432 : W).toNat = 33554432 from rfl] at q; omega
  have hPt := BLA_toNat (o := off N) (by omega)
  -- the hash
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 = nw l.length * 11400714819323198485 := ⟨_, rfl⟩
  obtain ⟨b8, hb8⟩ : ∃ b8, b8 = l.length / 2 / 8 := ⟨_, rfl⟩
  rw [half8 hlen, half64 (by omega), ← hh0, ← hb8]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = off4 (2 * (l.length / 2)) := ⟨_, rfl⟩
  rw [← hZ]
  have hpt : ∀ j, j ≤ l.length → (p + off4 j).toNat = p.toNat + 4 * j := fun j hj => hp.toNat hj
  have pw : ∀ q : W, 138781130752 ≤ q.toNat ∧ q.toNat < 172335562752 ∨ 317827579904 ≤ q.toNat → ¬ T8.Own aB pB 24 q := fun q q1 h => by
    have := ownB h; omega
  have rdj : ∀ k (j : Nat), k < b8 → j < 8 → ld64 C s.mem (p + off4 (16 * k) + BitVec.ofNat 64 (4 * (2 * j))) = some (wd l (8 * k + j)) := fun k j hk hj => by
    rw [at_add, show 16 * k + 2 * j = 2 * (8 * k + j) by omega]; exact hp.rd2 hp8 (by omega)
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = hsum l := ⟨_, rfl⟩
  have hzh : ((z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161) >>> (32 : Nat) = bhash l := by rw [hz1, bhash]
  refine wp_seqI (fun vs s' => vs = [Z, z1, p, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) (wp_popS ?_) ?_
  · refine wp_seqI (fun vs s' => ∃ e, vs = [e, p + off4 (16 * b8), Z, hblk l h0 b8, p, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
    · refine wp_ite (fun hq => ?_) fun hq => wp_pure ?_
      · have hb0 : b8 ≠ 0 := fun e => hq (by rw [e, Nat.mul_zero, at0])
        refine wp_popS (wp_seqI (fun vs s' => ∃ r, vs = [r.2, p + off4 (16 * b8), p + off4 (16 * b8), Z, r.1, p, nw l.length] ∧ r = hlong l (h0, 1609587929392839161) b8 ∧
          s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
        · refine wp_it (n := b8) (lo := 0) (fun k (r : W × W) => [r.2, p + off4 (16 * b8), p + off4 (16 * k), Z, r.1, p, nw l.length])
            (fun k r s' => r = hlong l (h0, 1609587929392839161) k ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) (fun k c s' hk => ⟨_, rfl, c_ne ?_⟩) ?_ ?_ (Nat.zero_le _)
            (c0 := (h0, 1609587929392839161)) ⟨rfl, rfl, rfl⟩ (by rw [Nat.mul_zero, at0])
          · show p + off4 (16 * k) = p + off4 (16 * b8) ↔ _
            rw [at_inj (by omega) (by omega)]; omega
          · rintro k r s1 hk ⟨hr1, e1, e2⟩
            have m1 : s1.dec.mem = s.mem := e1
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
            refine wp_ev (a := wd l (8 * k)) (by rw [m1]; have := rdj k 0 hk (by omega); rwa [at_add] at this)
              (wp_ev (a := wd l (8 * k + 1)) (by rw [m1]; exact rdj k 1 hk (by omega)) (wp_ev (a := wd l (8 * k + 2)) (by rw [m1]; exact rdj k 2 hk (by omega))
              (wp_ev (a := wd l (8 * k + 3)) (by rw [m1]; exact rdj k 3 hk (by omega)) (wp_ev (a := wd l (8 * k + 4)) (by rw [m1]; exact rdj k 4 hk (by omega))
              (wp_ev (a := wd l (8 * k + 5)) (by rw [m1]; exact rdj k 5 hk (by omega)) (wp_ev (a := wd l (8 * k + 6)) (by rw [m1]; exact rdj k 6 hk (by omega))
              (wp_ev (a := wd l (8 * k + 7)) (by rw [m1]; exact rdj k 7 hk (by omega)) (wp_pure ⟨hlong l (h0, 1609587929392839161) (k + 1), ?_, rfl, e1, e2⟩))))))))
            have e64 : p + off4 (16 * k) + 64 = p + off4 (16 * (k + 1)) := at_add p (16 * k) 16
            rw [e64, hr1]; rfl
          · rintro r s1 ⟨hr1, e1, e2⟩
            exact ⟨r, rfl, hr1, e1, e2⟩
        · rintro vs s1 ⟨r, rfl, hr1, e1, e2⟩
          refine wp_pure ⟨p + off4 (16 * b8), ?_, e1, e2⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero, List.tail_cons]
          rw [hblk, ite_eq_right hb0, hr1]
      · have hb0 : b8 = 0 := by
          have := (at_inj (p := p) (i := 0) (j := 16 * b8) (by omega) (by omega)).mp (by rw [at0]; exact Decidable.of_not_not hq)
          omega
        refine ⟨p + off4 (16 * b8), ?_, rfl, rfl⟩
        rw [hblk, ite_eq_left hb0, hb0, Nat.mul_zero, at0]
    · rintro vs ⟨m1, c1, f1⟩ ⟨e, rfl, e1, e2⟩
      obtain rfl : m1 = s.mem := e1
      obtain rfl : f1 = s.ffi := e2
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      refine wp_seqI (fun vs s' => vs = [p + Z, p + Z, Z, htail l (hblk l h0 b8) (8 * b8) (l.length / 2 - 8 * b8), p, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
      · refine wp_it (s := ⟨s.mem, c1, s.ffi⟩) (n := l.length / 2 - 8 * b8) (lo := 0) (fun k (r : W) => [p + Z, p + off4 (2 * (8 * b8 + k)), Z, r, p, nw l.length])
            (fun k r s' => r = htail l (hblk l h0 b8) (8 * b8) k ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_ ?_ (Nat.zero_le _)
            (c0 := hblk l h0 b8) ⟨rfl, rfl, rfl⟩ (by rw [Nat.add_zero, show 2 * (8 * b8) = 16 * b8 by omega])
        · intro k c s' hk
          refine ⟨_, rfl, c_ne ?_⟩
          show p + off4 (2 * (8 * b8 + k)) = p + Z ↔ _
          rw [hZ, at_inj (by omega) (by omega)]; omega
        · rintro k r s1 hk ⟨hr1, e1, e2⟩
          have m1 : s1.dec.mem = s.mem := e1
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
          refine wp_ev (a := wd l (8 * b8 + k)) (by rw [m1]; exact hp.rd2 hp8 (by omega)) (wp_pure ⟨htail l (hblk l h0 b8) (8 * b8) (k + 1), ?_, rfl, e1, e2⟩)
          rw [at8, hr1]; rfl
        · rintro r s1 ⟨hr1, e1, e2⟩
          refine ⟨?_, e1, e2⟩
          rw [hr1, hZ, show 2 * (8 * b8 + (l.length / 2 - 8 * b8)) = 2 * (l.length / 2) by omega]
      · rintro vs s1 ⟨rfl, e1, e2⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
        have hsz : hsum l = if l.length % 2 = 0 then htail l (hblk l h0 b8) (8 * b8) (l.length / 2 - 8 * b8) else
          ch1 (htail l (hblk l h0 b8) (8 * b8) (l.length / 2 - 8 * b8)) (nw (l.getD (l.length - 1) 0)) := by rw [hh0, hb8]; rfl
        refine wp_ite (fun q => wp_pure ⟨?_, e1, e2⟩) fun q => ?_
        · rw [hz1, hsz, ite_eq_left ((odd_iff hlen).mp q)]; rfl
        · have hod : l.length % 2 ≠ 0 := fun z => q ((odd_iff hlen).mpr z)
          refine wp_ev (a := nw (l.getD (l.length - 1) 0)) (by
            rw [show s1.mem = s.mem from e1, hZ, show 2 * (l.length / 2) = l.length - 1 by omega]; exact hp.rd (get_getD (by omega))) (wp_pure ⟨?_, e1, e2⟩)
          rw [hz1, hsz, ite_eq_right hod]; rfl
  rintro vs ⟨m1, c1, f1⟩ ⟨rfl, e1, e2⟩
  obtain rfl : m1 = s.mem := e1
  obtain rfl : f1 = s.ffi := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  rw [hzh]
  -- room in the index
  obtain ⟨ib, b, nb, bits, slots, hR, hld, hcnt, hA⟩ := hr.tab
  have q26 := hR.le; have q3 := hR.lo; have qi := hR.il
  obtain ⟨pw1, pw2, pw3⟩ := hR.pows
  have pwb : 2 ^ (bits - 1) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans (congrArg some hR.desc.d3))
    (wp_ev (a := BitVec.ofNat 64 (2 ^ (bits - 1))) ((hL.rd _ (k := 32) (by decide) (by decide)).trans (congrArg some hR.desc.d4)) (wp_popS ?_))
  refine wp_seqI (fun vs s' => vs = [bhash l, Z, (z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161, p, nw l.length] ∧ SameF s.ffi s'.ffi ∧
    (∀ q, ¬ T8.Own aB pB 24 q → s'.mem q = s.mem q) ∧ ∃ b nb bits slots, T8.Rep C s'.mem aB pB 24 ib b nb bits slots ∧
      OA.load slots < 2 ^ (bits - 1) ∧ N - 1 = OA.load slots ∧
      ∀ x, (∃ i, 1 ≤ i ∧ i < N ∧ x = bw (bhash (L i)).toNat i) ↔ ∃ j : Nat, slots[j]? = some (some x)) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, .refl _, fun _ _ => rfl, b, nb, bits, slots, hR, ?_, hcnt, hA⟩
    · refine wp_call ((T8.itab_grow_wp (s := St.dec ⟨s.mem, c1, s.ffi⟩) hX hL hR hld hf).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s2 ⟨y1, ⟨B, sl, yB, y2, y3, y4⟩, y5⟩
      exact wp_pure ⟨rfl, y1, y5, nb, b, B, sl, y2, by rw [y3]; omega, hcnt.trans y3.symm, fun x => (hA x).trans (y4 x).symm⟩
    · have q : ¬ (BitVec.ofNat 64 (2 ^ (bits - 1))).toNat ≤ (BitVec.ofNat 64 (OA.load slots)).toNat := q
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at q; omega
  clear hR hld hcnt hA pw1 pw2 pw3 pwb q26 q3 qi
  clear b nb bits slots
  rintro vs ⟨m1, c2, f1⟩ ⟨rfl, hf1, hm1, b, nb, bits, slots, hR, hld, hcnt, hA⟩
  have hf1 : SameF s.ffi f1 := hf1
  have hm1 : ∀ q, ¬ T8.Own aB pB 24 q → m1 q = s.mem q := hm1
  have hR : T8.Rep C m1 aB pB 24 ib b nb bits slots := hR
  have q26 := hR.le; have q3 := hR.lo; have qi := hR.il
  obtain ⟨pw1, pw2, pw3⟩ := hR.pows
  have pwb : 2 ^ (bits - 1) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
  have hal : ∀ q : W, (align8 q).toNat = q.toNat / 8 * 8 := align8_toNat
  have rB : ∀ i, i ≤ 2 ^ 24 → (rowB i).toNat = 138512695296 + 16 * i := fun i hi => rowB_toNat hi
  have rBs : ∀ i, i ≤ 2 ^ 24 → 138512695296 + nw i <<< (4 : Nat) = rowB i := fun i hi => by
    apply BitVec.eq_of_toNat_eq
    have e : (138512695296 : W).toNat = 138512695296 := rfl
    rw [rB i hi]; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega
  have hl1 : BigC C m1 N off L keep := by
    have o : ∀ q : W, (68719478032 ≤ q.toNat ∧ q.toNat < 68719478160) ∨ (138512695296 ≤ q.toNat ∧ q.toNat < 138512695296 + 2 ^ 28) ∨ 317827579904 ≤ q.toNat → m1 q = s.mem q :=
      fun q hq => hm1 q fun c => by have := ownB c; omega
    refine ⟨{ hr with
      bgn := (o _ (.inl (by decide))).trans hr.bgn
      lp := (o _ (.inl (by decide))).trans hr.lp
      kp := (o _ (.inl (by decide))).trans hr.kp
      r0 := fun i a b => (o _ (.inr (.inl (by have := rB i (by omega); omega)))).trans (hr.r0 i a b)
      r1 := fun i a b => (o _ (.inr (.inl (by have := rowB_8 (i := i) (by omega); omega)))).trans (hr.r1 i a b)
      tab := ⟨ib, b, nb, bits, slots, hR, Nat.le_of_lt hld, hcnt, hA⟩ }, fun i i1 i2 k x hx => ?_, hl.sz, hl.dis⟩
    obtain ⟨y1, y2⟩ := hl.el i i1 i2 k x hx
    have := (List.getElem?_eq_some_iff.mp hx).1
    have := hr.bnd i1 i2
    have e := BLA_toNat (o := off i + k) (by omega)
    have := hal (BLA (off i + k))
    exact ⟨(ld32_congr (by omega) (o _ (.inr (.inr (by omega))))).trans y1, y2⟩
  have hp1' : Src C m1 p l := hp.congr fun q q1 q2 q3 => ld32_congr q1 (hm1 _ (by
    have := align8_toNat q
    rcases hap with hap | hap
    · exact pw _ (.inl (by omega))
    · have := congrArg BitVec.toNat hap; exact pw _ (.inr (by omega))))
  have hr1 := hl1.rep
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev ((hL.rd0 m1).trans (congrArg some hR.desc.d0)) (wp_ev ((hL.rd m1 (k := 8) (by decide) (by decide)).trans (congrArg some hR.desc.d1)) ?_)
  refine wp_ite (fun _ => ?_) fun hn => absurd (by rw [hsh]; omega) hn
  rw [hsh]
  obtain ⟨h', hh'⟩ : ∃ h', h' = (z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161 := ⟨_, rfl⟩
  rw [← hh']
  -- the word of the number, if it were new
  have hhl : (bhash l).toNat < 2 ^ 32 := bhash_lt l
  have hhi : ∀ i, (bhash (L i)).toNat < 2 ^ 32 := fun i => bhash_lt (L i)
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = pair (bhash l) (nw N) := ⟨_, rfl⟩
  have nwl : ∀ {i}, i < 2 ^ 32 → (nw i).toNat < 2 ^ 32 := fun {i} hi => by rw [nw_toNat hi]; exact hi
  have bp : ∀ i, i < N → bw (bhash (L i)).toNat i = pair (bhash (L i)) (nw i) := fun i hi => bw_pair (hhi i) (by omega)
  have hhm : b + bhash l <<< (32 : Nat) >>> (64 - bits) <<< (3 : Nat) = T8.s8 b (T8.home8 bits x0) := by
    have := home_bw (h := (bhash l).toNat) (i := N) (bits := bits) hhl (by omega) (by omega) b
    rw [bw_pair hhl (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [hx0]; exact this
  rw [hhm]
  -- the entry of an equal number
  let E : W → Prop := fun y => ∃ j, 1 ≤ j ∧ j < N ∧ y = pair (bhash (L j)) (nw j) ∧ L j = l
  have hE : ∀ i, 1 ≤ i → i < N → (E (pair (bhash (L i)) (nw i)) ↔ L i = l) := fun i i0 i1 => by
    constructor
    · rintro ⟨j, j0, j1, e, h⟩
      obtain rfl : i = j := nw_inj (by omega) (by omega) (pair_inj (hhi i) (nwl (by omega)) (hhi j) (nwl (by omega)) e).2
      exact h
    · exact fun h => ⟨i, i0, i1, rfl, h⟩
  have hnew : ∀ (j : Nat) y, slots[j]? = some (some y) → y ≠ x0 := fun j y hy e => by
    obtain ⟨i, i0, i1, e2⟩ := (hA y).mpr ⟨j, hy⟩
    rw [e, hx0, bp i i1] at e2
    have := nw_inj (by omega) (by omega) (pair_inj hhl (nwl (by omega)) (hhi i) (nwl (by omega)) e2).2
    omega
  have hI : OA.Inv (fun y => open Classical in if E y then x0 else y) (T8.home8 bits) slots := by
    refine @retag _ _ hR.inv x0 E (fun _ => Classical.propDecidable _) ?_ ?_ fun j q => hnew j x0 q rfl
    · rintro y ⟨j, j0, j1, rfl, h1⟩
      rw [h1, hx0]; exact home_pair hhl (by omega) (by omega) (by omega)
    · rintro y y' ⟨j, j0, j1, rfl, h1⟩ ⟨j', j0', j1', rfl, h1'⟩
      rw [hl.dis j j' j0 j1 j0' j1' (h1.trans h1'.symm)]
  refine wp_popS (wp_seqI (fun vs s' => ∃ j, slots[j]? = some none ∧ OA.put id (T8.home8 bits) slots x0 = slots.set j (some x0) ∧
    (∀ i, 1 ≤ i → i < N → L i ≠ l) ∧
    vs = [T8.s8 b j, bhash l, Z, h', p, nw l.length] ∧ s'.mem = m1 ∧ s'.ffi = f1) ?_ ?_)
  · have hk0 : (open Classical in if E x0 then x0 else x0) = x0 := by split <;> rfl
    refine wp_probeC hI x0 (fun j => [T8.s8 b j, bhash l, Z, h', p, nw l.length]) (fun s' => s'.mem = m1 ∧ s'.ffi = f1) ?_ ⟨rfl, rfl⟩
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
      · obtain ⟨j', hj'⟩ := (hA _).mp ⟨i, i0, i1, rfl⟩
        rw [bp i i1] at hj'
        exact hno j' _ hj' ((hE i i0 i1).mpr q)
    | some y =>
      obtain ⟨i, i0, i1, ey⟩ := (hA y).mpr ⟨j, ho⟩
      obtain rfl : y = pair (bhash (L i)) (nw i) := ey.trans (bp i i1)
      have yhi : pair (bhash (L i)) (nw i) >>> (32 : Nat) = bhash (L i) := pair_hi (hhi i) (nwl (by omega))
      have ylo : pair (bhash (L i)) (nw i) &&& 4294967295 = nw i := pair_lo (hhi i) (nwl (by omega))
      have rmi := hr1.bnd i0 i1
      obtain ⟨s1i, s2i, s3i⟩ := hl1.sz i i0 i1
      refine wp_seqS (wp_ite (fun e => absurd ho (by rw [show pair (bhash (L i)) (nw i) = 0 from e]; exact hR.ne j)) fun _ => wp_pure ?_)
      show wp _ _ _ _
      have sw1 : T8.sw (some (pair (bhash (L i)) (nw i))) = pair (bhash (L i)) (nw i) := rfl
      simp only [List.getD_cons_zero, List.getD_cons_succ, sw1]
      show wp (PM.seqS (if pair (bhash (L i)) (nw i) >>> (32 : Nat) = bhash l then _ else _) _) _ _ _
      refine wp_seqI (fun vs s' => vs = [pair (bhash (L i)) (nw i), T8.s8 b j, bhash l, Z, h', p, nw l.length] ∧ s'.mem = m2 ∧ s'.ffi = f2 ∧
        L i ≠ l) ?_ ?_
      · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, rfl, rfl, fun h1 => q (by rw [yhi, h1])⟩
        show wp (PM.ev (fun s => ld32 C s.mem (138512695296 + (pair (bhash (L i)) (nw i) &&& 4294967295) <<< (4 : Nat) + 8)) _) _ _ _
        have ei := rB i (by omega)
        have ei8 := rowB_8 (i := i) (by omega)
        rw [ylo, rBs i (by omega)]
        have rl : ld32 C m2 (rowB i + 8) = some (nw (L i).length) := by
          rw [ld32_lo C m2 _ (by omega), ite_eq_left (hB.rows _ (by omega) (by omega) (by omega)), hr1.r1 i i0 i1]
          refine congrArg some (BitVec.eq_of_toNat_eq ?_)
          rw [lo32, bw_toNat (hhi i) (by omega), BitVec.toNat_ofNat, nw_toNat (by omega)]; omega
        refine wp_ev (a := nw (L i).length) (by exact rl) ?_
        refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, rfl, fun h1 => q (by rw [h1])⟩
        have hle : (L i).length = l.length := nw_inj (by omega) (by omega) q
        refine wp_ev (a := nw (off i)) (by
          show ld64 C m2 (rowB i) = _
          rw [ld64, ite_eq_left (hB.rows _ (by omega) (by omega) (by omega)), hr1.r0 i i0 i1]; rfl) (wp_popS ?_)
        have eL := BLA_toNat (o := off i) (by omega)
        have ev := hr1.even i0 (Nat.le_of_lt i1)
        have ha1 : Src C m2 (BLA (off i)) (L i) := by
          refine ⟨⟨by omega, by rw [List.length_map]; omega, fun k x hx => ?_⟩, fun x hx => ?_⟩
          · rw [List.getElem?_map] at hx
            obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
            have := (List.getElem?_eq_some_iff.mp hy).1
            rw [slot4_BLA (by omega)]; exact (hl1.el i i0 i1 k y hy).1
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
            exact (hl1.el i i0 i1 k x hk).2
        refine wp_seqI (fun vs s' => ∃ jj f, vs = [f, jj, BLA (off i), rowB i, nw i, pair (bhash (L i)) (nw i), T8.s8 b j, bhash l, Z, h', p, nw l.length] ∧
          s'.mem = m2 ∧ s'.ffi = f2 ∧ ((f = 1 ∧ ∀ k, k < l.length / 2 → wd (L i) k = wd l k) ∨ (f = 0 ∧ L i ≠ l))) ?_ ?_
        · refine wp_it (n := l.length / 2) (lo := 0) (fun k (_ : Unit) => [1, off4 (2 * k), BLA (off i), rowB i, nw i, pair (bhash (L i)) (nw i), T8.s8 b j, bhash l, Z, h', p, nw l.length])
            (fun k _ s' => s'.mem = m2 ∧ s'.ffi = f2 ∧ ∀ k', k' < k → wd (L i) k' = wd l k') (fun k _ s' hk => ⟨_, rfl, c_lt ?_⟩) ?_ ?_ (Nat.zero_le _)
            (c0 := ()) ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ rfl
          · show (off4 (2 * k)).toNat < Z.toNat ↔ _
            rw [hZ, off4_toNat (by omega), off4_toNat (by omega)]; omega
          · rintro k _ s1 hk ⟨e1, e2, hw⟩
            have m1 : s1.dec.mem = m2 := e1
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
            refine wp_ev (a := wd (L i) k) (by rw [m1]; exact ha1.rd2 (by omega) (by omega)) (wp_ev (a := wd l k) (by rw [m1]; exact hp1'.rd2 hp8 (by omega)) ?_)
            refine wp_seqS (wp_ite (fun z => wp_pure ?_) fun z => wp_pure ?_)
            · exact ⟨_, 0, rfl, e1, e2, .inr ⟨rfl, fun h => z (by rw [h])⟩⟩
            · refine wp_pure ⟨(), by simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, off8]; rfl, e1, e2, fun k' hk' => ?_⟩
              by_cases c : k' = k
              · rw [c]; exact Decidable.of_not_not z
              · exact hw k' (by omega)
          · rintro _ s1 ⟨e1, e2, hw⟩
            exact ⟨_, 1, rfl, e1, e2, .inl ⟨rfl, hw⟩⟩
        rintro vs s1 ⟨jj, f, rfl, e1, e2, hor⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
        refine wp_seqI (fun vs s' => ∃ jj f, vs = [f, jj, BLA (off i), rowB i, nw i, pair (bhash (L i)) (nw i), T8.s8 b j, bhash l, Z, h', p, nw l.length] ∧
          s'.mem = m2 ∧ s'.ffi = f2 ∧ ((f = 1 ∧ L i = l) ∨ (f = 0 ∧ L i ≠ l))) ?_ ?_
        · refine wp_ite (fun q => wp_pure ⟨jj, f, rfl, e1, e2, hor.imp (fun h => ⟨h.1, ?_⟩) id⟩) fun q => ?_
          · exact wd_ext ha1.lim h32 hle (fun k hk => h.2 k (by omega)) fun c => absurd ((odd_iff hlen).mp q) (by omega)
          · have hod : l.length % 2 ≠ 0 := fun z => q ((odd_iff hlen).mpr z)
            have hz' : Z = off4 (l.length - 1) := by rw [hZ, show 2 * (l.length / 2) = l.length - 1 by omega]
            have g1 := ha1.rd (get_getD (l := L i) (i := l.length - 1) (by omega))
            have g2 := hp1'.rd (get_getD (l := l) (i := l.length - 1) (by omega))
            refine wp_ev (a := nw ((L i).getD (l.length - 1) 0)) (by rw [show s1.mem = m2 from e1, hz']; exact g1)
              (wp_ev (a := nw (l.getD (l.length - 1) 0)) (by rw [show s1.mem = m2 from e1, hz']; exact g2) ?_)
            refine wp_ite (fun z => wp_pure ⟨jj, 0, rfl, e1, e2, .inr ⟨rfl, fun h => z (by rw [h])⟩⟩) fun z => wp_pure ⟨jj, f, rfl, e1, e2, hor.imp (fun h => ⟨h.1, ?_⟩) id⟩
            exact wd_ext ha1.lim h32 hle (fun k hk => h.2 k (by omega)) fun _ => by
              rw [hle]; exact nw_inj (Lim.getD ha1.lim _) (Lim.getD h32 _) (Decidable.of_not_not z)
        · rintro vs ⟨m3, c4, f3⟩ ⟨jj, f, rfl, e1, e2, hor⟩
          obtain rfl : m3 = m2 := e1
          obtain rfl : f3 = f2 := e2
          rcases hor with ⟨rfl, hll⟩ | ⟨rfl, hll⟩
          · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ?_
            exact ⟨hf1, fun q hq => hm1 q fun c => hq (.inl (.inr (.inr (.inl c)))), .inl ⟨i, i0, i1, hll, rfl, hl1⟩⟩
          · exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, rfl, hll⟩) fun q => absurd rfl q
      · rintro vs ⟨m3, c4, f3⟩ ⟨rfl, e1, e2, hneq⟩
        obtain rfl : m3 = m2 := e1
        obtain rfl : f3 = f2 := e2
        have hkey : (open Classical in if E (pair (bhash (L i)) (nw i)) then x0 else pair (bhash (L i)) (nw i)) ≠ x0 := by
          rw [ite_eq_right fun q => hneq ((hE i i0 i1).mp q)]; exact hnew j _ ho
        have hpf := hL.fits
        obtain ⟨f1', f2', f3', f4', f5', f6', f7'⟩ := hR.sides.facts hL
        obtain ⟨x1, x2⟩ := T8.s8_next (b := b) (bits := bits) (i := j) (by omega) hj
        refine wp_ev ((hL.rd m3 (k := 16) (by decide) (by decide)).trans (congrArg some hR.desc.d2)) ?_
        refine wp_ite (fun hq => wp_ev ((hL.rd0 m3).trans (congrArg some hR.desc.d0)) (wp_pure ?_)) fun hq => wp_pure ?_
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, bhash l, Z, h', p, nw l.length]) (x1 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, bhash l, Z, h', p, nw l.length]) (x2 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
  -- a new row
  rintro vs ⟨m2, c3, f2⟩ ⟨j, hj, hput, hmiss, rfl, e1, e2⟩
  obtain rfl : m2 = m1 := e1
  obtain rfl : f2 = f1 := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨P, hP⟩ : ∃ P, P = off N := ⟨_, rfl⟩
  have G1 : (68719478032 : W).toNat = 68719478032 := rfl
  have G2 : (68719478040 : W).toNat = 68719478040 := rfl
  have cG1 : C.dom 68719478032 = true := hC.glob _ (by decide) (by decide) (by decide)
  have cG2 : C.dom 68719478040 = true := hC.glob _ (by decide) (by decide) (by decide)
  refine wp_ev (a := nw N) (by show ld64 C m2 68719478032 = _; rw [ld64, ite_eq_left cG1, hr1.bgn]; rfl)
    (wp_ev (a := nw P) (by show ld64 C m2 68719478040 = _; rw [ld64, ite_eq_left cG2, hr1.lp, hP]; rfl) ?_)
  refine wp_ite (fun _ => wp_throw (hX _)) fun q0 => ?_
  have h24 : N < 2 ^ 24 := by
    have q0 : ¬ (16777216 : W).toNat ≤ (nw N).toNat := q0
    rw [nw_toNat (by omega), show (16777216 : W).toNat = 16777216 from rfl] at q0; omega
  have hPn : nw P + nw l.length = nw (P + l.length) := (BitVec.ofNat_add _ _).symm
  rw [hPn]
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
  have hPe : P % 2 = 0 := by rw [hP]; exact hr1.even hN1 (Nat.le_refl _)
  obtain ⟨n', hn'⟩ : ∃ n', n' = (l.length + 1) / 2 * 2 := ⟨_, rfl⟩
  have hroom : P + n' ≤ 2 ^ 32 := by
    have q : ¬ (4294967296 : W).toNat ≤ (nw (P + l.length)).toNat := q
    rw [nw, BitVec.toNat_ofNat, show (4294967296 : W).toNat = 4294967296 from rfl] at q; omega
  have hLE := BLA_toNat (o := P) (by omega)
  have dP : ∀ q : W, 317827579904 ≤ q.toNat → q.toNat < 317827579904 + 2 ^ 34 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := hal q; exact hB.pool _ (by omega) (by omega) (by omega)
  have dR : ∀ q : W, 138512695296 ≤ q.toNat → q.toNat < 138512695296 + 2 ^ 28 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := hal q; exact hB.rows _ (by omega) (by omega) (by omega)
  have hSl : Slot C (BLA P) n' := ⟨by omega, by omega, fun a a1 a2 => dP a (by omega) (by omega)⟩
  have eBP : (317827579904 : W) + nw P <<< (2 : Nat) = BLA P := rfl
  rw [eBP]
  refine wp_popS (wp_seqI (fun vs s' => vs = [nw P, nw N, T8.s8 b j, bhash l, Z, h', p, nw l.length] ∧ s'.ffi = f2 ∧ Arr C m2 s'.mem (BLA P) n' l) ?_ ?_)
  · refine wp_ite (fun hne => ?_) fun heq => ?_
    · have hap' : p.toNat + 4 * l.length ≤ (BLA P).toNat ∨ (BLA P).toNat + 4 * n' ≤ p.toNat := by
        rcases hap with hap | hap
        · omega
        · exact absurd (by rw [hap, hP]) hne
      refine wp_popS (wp_seqI (fun vs s' => vs = [Z, BLA P, nw P, nw N, T8.s8 b j, bhash l, Z, h', p, nw l.length] ∧ s'.ffi = f2 ∧
        Tgt C m2 s'.mem (BLA P) (l.take (2 * (l.length / 2)))) ?_ ?_)
      · refine wp_it (n := l.length / 2) (lo := 0) (fun k (_ : Unit) => [off4 (2 * k), BLA P, nw P, nw N, T8.s8 b j, bhash l, Z, h', p, nw l.length])
            (fun k _ s' => s'.ffi = f2 ∧ Tgt C m2 s'.mem (BLA P) (l.take (2 * k))) (fun k _ s' hk => ⟨_, rfl, c_lt ?_⟩) ?_ ?_ (Nat.zero_le _)
            (c0 := ()) ⟨rfl, .start hSl⟩ rfl
        · show (off4 (2 * k)).toNat < Z.toNat ↔ _
          rw [hZ, off4_toNat (by omega), off4_toNat (by omega)]; omega
        · rintro k _ s1 hk ⟨e2, hT⟩
          have el : (l.take (2 * k)).length = 2 * k := by rw [List.length_take]; omega
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
          refine wp_ev (a := wd l k) (by exact hT.rdo2 (N := n') hp1' hp8 hSl.al (.inl hap') (by omega) (by omega) (by omega)) ?_
          obtain ⟨m', g1, g2⟩ := hT.push2 hSl (by omega) (by omega) (wd l k)
          rw [el] at g1
          refine wp_upd (m := m') (by exact g1) (wp_pure ⟨(), by rw [off8]; rfl, e2, ?_⟩)
          have hw := wd_toNat h32 k
          have w1 := Lim.getD h32 (2 * k); have w2 := Lim.getD h32 (2 * k + 1)
          rw [show (wd l k).toNat % 2 ^ 32 = l.getD (2 * k) 0 by omega, show (wd l k).toNat / 2 ^ 32 = l.getD (2 * k + 1) 0 by omega] at g2
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.take_add_one, List.take_add_one, get_getD (l := l) (i := 2 * k) (by omega), get_getD (l := l) (i := 2 * k + 1) (by omega),
            List.append_assoc]
          exact g2
        · rintro _ s1 ⟨e2, hT⟩
          exact ⟨by rw [hZ], e2, hT⟩
      · rintro vs s1 ⟨rfl, e2, hT⟩
        have el : (l.take (2 * (l.length / 2))).length = 2 * (l.length / 2) := by rw [List.length_take]; omega
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        refine wp_ite (fun q => wp_pure ⟨rfl, e2, ?_⟩) fun q => ?_
        · have := (odd_iff hlen).mp q
          rw [List.take_of_length_le (by omega)] at hT
          exact hT.arr (by omega)
        · have hod : l.length % 2 ≠ 0 := fun z => q ((odd_iff hlen).mpr z)
          have hx := get_getD (l := l) (i := 2 * (l.length / 2)) (by omega)
          refine wp_ev (a := nw (l.getD (2 * (l.length / 2)) 0)) (by rw [hZ]; exact hT.rdo (N := n') hp1' (.inl hap') (by omega) (by omega) hx) ?_
          obtain ⟨m', g1, g2⟩ := hT.push hSl (by omega) (nw (l.getD (2 * (l.length / 2)) 0))
          rw [el, ← hZ] at g1
          refine wp_upd (m := m') (by exact g1) (wp_pure ⟨rfl, e2, ?_⟩)
          have hxl := Lim.getD h32 (2 * (l.length / 2))
          rw [nw_toNat hxl, Nat.mod_eq_of_lt hxl] at g2
          have e3 : l.take (2 * (l.length / 2)) ++ [l.getD (2 * (l.length / 2)) 0] = l := by
            have := List.take_add_one (l := l) (i := 2 * (l.length / 2))
            rw [hx, List.take_of_length_le (by omega)] at this; exact this.symm
          rw [e3] at g2
          exact g2.arr (by omega)
    · obtain rfl : BLA P = p := Decidable.of_not_not heq
      exact wp_pure ⟨rfl, rfl, hp1', fun _ _ => rfl⟩
  rintro vs ⟨m3, c4, f3⟩ ⟨rfl, e3, g1, g2⟩
  obtain rfl : f3 = f2 := e3
  have g1 : Src C m3 (BLA P) l := g1
  have g2 : ∀ q : W, (q.toNat < (BLA P).toNat ∨ (BLA P).toNat + 4 * n' ≤ q.toNat) → m3 q = m2 q := g2
  have g3 : ∀ q : W, ¬ (317827579904 ≤ q.toNat ∧ q.toNat < 317827579904 + 2 ^ 34) → m3 q = m2 q := fun q hq => g2 q (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hPn2 : nw P + (nw l.length + 1) >>> (1 : Nat) <<< (1 : Nat) = nw (P + n') := by
    have e1 : nw l.length + 1 = nw (l.length + 1) := (BitVec.ofNat_add _ _).symm
    have e2 : nw (l.length + 1) >>> (1 : Nat) <<< (1 : Nat) = nw n' := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, nw_toNat (by omega), nw_toNat (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    rw [e1, e2]; exact (BitVec.ofNat_add _ _).symm
  rw [hPn2, rBs N (by omega)]
  -- the row and the counters
  have p0 := rB N (by omega)
  have p8 := rowB_8 (i := N) h24
  have p12 : (rowB N + 12).toNat = 138512695296 + 16 * N + 12 := (addK (rowB N) 12 (by omega)).trans (by omega)
  have a80 : align8 (rowB N) = rowB N := BitVec.eq_of_toNat_eq (by rw [hal]; omega)
  have a88 : align8 (rowB N + 8) = rowB N + 8 := BitVec.eq_of_toNat_eq (by rw [hal]; omega)
  have a8c : align8 (rowB N + 12) = rowB N + 8 := BitVec.eq_of_toNat_eq (by rw [hal]; omega)
  obtain ⟨n1, u1, u2, u3, u4⟩ := st64_frame (C := C) (m := m3) (a := rowB N) (nw P) (by rw [← a80]; exact dR _ (by omega) (by omega))
  obtain ⟨n2, v1, v2, v3, v4⟩ := st32_frame (C := C) (m := n1) (a := rowB N + 8) (nw l.length) (by omega) (dR _ (by omega) (by omega))
  obtain ⟨n3, w1, w2, w3, w4⟩ := st32_frame (C := C) (m := n2) (a := rowB N + 12) (bhash l) (by omega) (dR _ (by omega) (by omega))
  obtain ⟨n4, z1', z2, z3, z4⟩ := st64_frame (C := C) (m := n3) (a := 68719478032) (nw N + 1) cG1
  obtain ⟨n5, x1, x2, x3, x4⟩ := st64_frame (C := C) (m := n4) (a := 68719478040) (nw (P + n')) cG2
  rw [a88] at v4
  rw [a8c] at w4
  refine wp_upd (m := n1) (by exact u1) (wp_upd (m := n2) (by exact v1) (wp_upd (m := n3) (by exact w1) (wp_upd (m := n4) (by exact z1')
    (wp_upd (m := n5) (by exact x1) ?_))))
  have r8 : n5 (rowB N + 8) = bw (bhash l).toNat l.length := by
    rw [x4 _ (ne_of_toNat (by omega)), z4 _ (ne_of_toNat (by omega)), bw_pair hhl (by omega)]
    refine join_eq (C := C) (by omega) (by omega) ?_ ?_
    · rw [w3 _ (by omega) (ne_of_toNat (by omega)), v2, lo32_small (nwl (by omega))]
    · rw [show rowB N + 8 + 4 = rowB N + 12 from by rw [BitVec.add_assoc]; rfl, w2, lo32_small hhl]
  have o64 : ∀ q : W, q.toNat ≠ 68719478032 → q.toNat ≠ 68719478040 → q.toNat ≠ 138512695296 + 16 * N → q.toNat ≠ 138512695296 + 16 * N + 8 → n5 q = m3 q := fun q h1 h2 h3 h4 => by
    rw [x4 q (ne_of_toNat (by omega)), z4 q (ne_of_toNat (by omega)), w4 q (ne_of_toNat (by omega)), v4 q (ne_of_toNat (by omega)),
      u4 q (ne_of_toNat (by omega))]
  -- the index
  have hR5 : T8.Rep C n5 aB pB 24 ib b nb bits slots := hR.frame hL fun q hq => by
    have := ownB hq; rw [o64 q (by omega) (by omega) (by omega) (by omega), g3 q (by omega)]
  have x00 : x0 ≠ 0 := fun e => by
    have := congrArg BitVec.toNat (hx0.symm.trans e)
    rw [pair_toNat hhl (nwl (by omega)), nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  obtain ⟨hR7, hl7, hA7⟩ := hR5.insert hL hld x00 hj hput hnew
  have hjb : j < 2 ^ 24 := by have := T8.lt_len hR hj; omega
  obtain ⟨s1', nd1⟩ := hR.sides.slot hL hjb
  have hpf := hL.fits
  obtain ⟨-, -, b1', -, b3', -⟩ := hR.sides.facts hL
  have d24 : (aB + 24).toNat = 68719482072 := rfl
  have pL : pB.toNat = 172335562752 := rfl
  refine wp_st64 (by exact nd1) ?_
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans
    (congrArg some ((upd1_ne _ _ (ne_of_toNat (by show (aB + 24).toNat ≠ _; omega))).trans hR5.desc.d3))) ?_
  refine wp_st64 (hC.glob _ (by decide) (by decide) (by decide)) (wp_pure ?_)
  have hld1 : BitVec.ofNat 64 (OA.load slots) + 1 = BitVec.ofNat 64 (OA.load slots + 1) := by rw [BitVec.ofNat_add]; rfl
  obtain ⟨m9, hm9⟩ : ∃ m9, m9 = upd1 (upd1 n5 (T8.s8 b j) x0) (aB + 24) (BitVec.ofNat 64 (OA.load slots + 1)) := ⟨_, rfl⟩
  rw [← hm9] at hR7
  have o9 : ∀ q : W, ¬ T8.Own aB pB 24 q → m9 q = n5 q := fun q hq => by
    have h1 : T8.Own aB pB 24 (T8.s8 b j) := .inr (by omega)
    have h2 : T8.Own aB pB 24 (aB + 24) := .inl (by decide)
    rw [hm9, upd1_ne _ _ fun e => hq (by rw [e]; exact h2), upd1_ne _ _ fun e => hq (by rw [e]; exact h1)]
  have no : ∀ q : W, (68719478032 ≤ q.toNat ∧ q.toNat < 68719478160) ∨ (138512695296 ≤ q.toNat ∧ q.toNat < 138512695296 + 2 ^ 28) ∨ 317827579904 ≤ q.toNat → m9 q = n5 q :=
    fun q hq => o9 q fun c => by have := ownB c; omega
  -- a word that stays
  have st : ∀ q : W, q.toNat = 68719478152 ∨ (138512695296 ≤ q.toNat ∧ q.toNat < 138512695296 + 16 * N) → m9 q = m2 q := fun q hq => by
    rw [no q (by omega), o64 q (by omega) (by omega) (by omega) (by omega), g3 q (by omega)]
  have stl : ∀ o, o < P → ld32 C m9 (BLA o) = ld32 C m2 (BLA o) := fun o ho => by
    have e := BLA_toNat (o := o) (by omega)
    have := hal (BLA o)
    rw [ld32_congr (by omega) ((no _ (by omega)).trans (o64 _ (by omega) (by omega) (by omega) (by omega)))]
    exact ld32_congr (by omega) (g2 _ (.inl (by omega)))
  show BgPost C N off L keep l s (nw N) ⟨upd1 (upd1 n5 (T8.s8 b j) (bhash l <<< (32 : Nat) ||| nw N)) (aB + 24) (BitVec.ofNat 64 (OA.load slots) + 1), _, _⟩
  rw [hld1, show bhash l <<< (32 : Nat) ||| nw N = x0 from hx0.symm, ← hm9]
  refine ⟨hf1, fun q hq => ?_, .inr ⟨hmiss, rfl, h24, ?_⟩⟩
  · unfold InOwn TrimOwn at hq
    simp only [not_or] at hq
    obtain ⟨⟨q1, q2, q3, q4⟩, q5⟩ := hq
    exact ((o9 q q3).trans ((o64 q q1 q2 (by omega) (by omega)).trans (g3 q q4))).trans (hm1 q q3)
  obtain ⟨off', hof⟩ : ∃ off' : Nat → Nat, off' = fun i => if i = N + 1 then off N + (l.length + 1) / 2 * 2 else off i := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Nat → List Nat, L' = fun i => if i = N then l else L i := ⟨_, rfl⟩
  show BigC C m9 (N + 1) (fun i => if i = N + 1 then off N + (l.length + 1) / 2 * 2 else off i) (fun i => if i = N then l else L i) keep
  rw [← hof, ← hL']
  have ofN : off' (N + 1) = off N + (l.length + 1) / 2 * 2 := by rw [hof]; exact ite_eq_left rfl
  have ofo : ∀ i, i ≤ N → off' i = off i := fun i hi => by rw [hof]; exact ite_eq_right (by omega)
  have LN : L' N = l := by rw [hL']; exact ite_eq_left rfl
  have Lo : ∀ i, i ≠ N → L' i = L i := fun i hi => by rw [hL']; exact ite_eq_right hi
  have hsm : ∀ {i}, i < N + 1 → i ≠ N → i < N := fun {i} h1 h2 => by omega
  refine ⟨{
    n0 := by omega
    n1 := by omega
    bgn := ?_
    lp := ?_
    kp := (st _ (.inl rfl)).trans hr1.kp
    kn := by have := hr1.kn; omega
    off1 := by rw [ofo 1 hN1]; exact hr1.off1
    step := fun i i1 i2 => ?_
    pool := by rw [ofN]; omega
    hlt := fun i i1 i2 => ⟨bhash_lt _, ?_⟩
    r0 := fun i i1 i2 => ?_
    r1 := fun i i1 i2 => ?_
    tab := ⟨ib, b, nb, bits, _, hR7, by omega, by show N + 1 - 1 = _; omega, fun x => ?_⟩ }, fun i i1 i2 k x hx => ?_, fun i i1 i2 => ?_, fun i i' i1 i2 i1' i2' e => ?_⟩
  · rw [no _ (.inl (by decide)), x4 _ (by decide), z2]; exact nw_succ (by omega)
  · rw [no _ (.inl (by decide)), x2, ofN, hP, hn']; rfl
  · by_cases e : i = N
    · subst e; rw [ofN, ofo i (Nat.le_refl _), LN]
    · rw [ofo i (by omega), ofo (i + 1) (by omega), Lo i e]; exact hr1.step i i1 (hsm i2 e)
  · by_cases e : i = N
    · subst e; rw [LN]; exact hlen
    · rw [Lo i e]; exact (hr1.hlt i i1 (hsm i2 e)).2
  · by_cases e : i = N
    · subst e
      rw [no _ (.inr (.inl (by omega))), ofo i (Nat.le_refl _), ← hP, x4 _ (ne_of_toNat (by omega)), z4 _ (ne_of_toNat (by omega)), w4 _ (ne_of_toNat (by omega)),
        v4 _ (ne_of_toNat (by omega)), u2]; rfl
    · have := rB i (by omega)
      rw [st _ (.inr (by omega)), ofo i (by omega)]; exact hr1.r0 i i1 (hsm i2 e)
  · by_cases e : i = N
    · subst e
      rw [no _ (.inr (.inl (by omega))), r8, LN]
    · have := rowB_8 (i := i) (by omega)
      rw [st _ (.inr (by omega)), Lo i e]; exact hr1.r1 i i1 (hsm i2 e)
  · rw [hA7]
    constructor
    · rintro ⟨i, i0, hi, rfl⟩
      by_cases e : i = N
      · subst e; exact .inl (by rw [LN, hx0]; exact bw_pair hhl (by omega))
      · rw [Lo i e]; exact .inr ((hA _).mp ⟨i, i0, hsm hi e, rfl⟩)
    · rintro (rfl | h)
      · exact ⟨N, hN1, Nat.lt_succ_self _, by rw [LN, hx0]; exact (bw_pair hhl (by omega)).symm⟩
      · obtain ⟨i, i0, i1, rfl⟩ := (hA x).mpr h
        exact ⟨i, i0, Nat.lt_succ_of_lt i1, by rw [Lo i (by omega)]⟩
  · by_cases e : i = N
    · subst e
      rw [LN] at hx
      have hk := (List.getElem?_eq_some_iff.mp hx).1
      rw [ofo i (Nat.le_refl _), ← hP]
      have el := BLA_toNat (o := P + k) (by omega)
      have := hal (BLA (P + k))
      refine ⟨?_, h32 x (List.mem_of_getElem? hx)⟩
      rw [ld32_congr (by omega) ((no _ (by omega)).trans (o64 _ (by omega) (by omega) (by omega) (by omega))), ← slot4_BLA (by omega)]
      exact g1.rd hx
    · rw [Lo i e] at hx
      have hk := (List.getElem?_eq_some_iff.mp hx).1
      have := hr1.bnd i1 (hsm i2 e)
      obtain ⟨y1, y2⟩ := hl1.el i i1 (hsm i2 e) k x hx
      rw [ofo i (by omega), stl _ (by omega)]; exact ⟨y1, y2⟩
  · by_cases e : i = N
    · subst e; rw [LN]; exact ⟨h2, h25, htop⟩
    · rw [Lo i e]; exact hl.sz i i1 (hsm i2 e)
  · by_cases e1 : i = N <;> by_cases e2 : i' = N
    · rw [e1, e2]
    · subst e1; rw [LN, Lo i' e2] at e; exact absurd e.symm (hmiss i' i1' (hsm i2' e2))
    · subst e2; rw [LN, Lo i e1] at e; exact absurd e (hmiss i i1 (hsm i2 e1))
    · rw [Lo i e1, Lo i' e2] at e; exact hl.dis i i' i1 (hsm i2 e1) i1' (hsm i2' e2) e

end ConPanqueque.Lift.Big

#print axioms ConPanqueque.Lift.Big.bg_intern_wp
