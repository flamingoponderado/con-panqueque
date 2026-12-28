import ConPanqueque.Lift.Trial.LvlList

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

/-- The hash of a number. -/
def bhash (l : List Nat) : W := lhash false l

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
  exact this

/-- What `bg_intern` answers: an old number, or a new one. -/
def BgPost (C : Ctx) (N : Nat) (off : Nat → Nat) (L : Nat → List Nat) (keep : Nat) (l : List Nat) (s : St σ) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, ¬ InOwn q → s'.mem q = s.mem q) ∧
    ((∃ j, 1 ≤ j ∧ j < N ∧ L j = l ∧ w = nw j ∧ BigC C s'.mem N off L keep) ∨
      ((∀ j, 1 ≤ j → j < N → L j ≠ l) ∧ w = nw N ∧ N < 2 ^ 24 ∧
        BigC C s'.mem (N + 1) (fun i => if i = N + 1 then off N + l.length else off i) (fun i => if i = N then l else L i) keep))


theorem bg_intern_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hC : Region.Dom C) (hB : DomB C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {N : Nat}
    {off : Nat → Nat} {L : Nat → List Nat} {keep : Nat} (hl : BigC C s.mem N off L keep) (hf : DropOk s.ffi relName)
    {l : List Nat} {p : W} (hp : ArgsAt C s.mem p (l.map nw)) (h2 : 2 ≤ l.length) (hlen : l.length < 2 ^ 32)
    (h32 : ∀ x ∈ l, x < 2 ^ 32) (htop : l.getLast? ≠ some 0) (hap : 138781130752 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 172335562752) :
    wp (Nm.l_bg_intern C p (nw l.length)) (BgPost C N off L keep l s) X s := by
  have hr := hl.rep
  have hN1 := hr.n0; have hN2 := hr.n1; have hPl := hr.pool
  have hL := layB hC
  have h0 : 0 < l.length := by omega
  unfold Nm.l_bg_intern
  show wp (Nm.s_bg_intern C _ _).1 _ _ _
  dsimp only [Nm.s_bg_intern]
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => wp_retS ?_
  have h25 : l.length ≤ 2 ^ 25 := by
    have q : ¬ (33554432 : W).toNat < (nw l.length).toNat := q
    rw [nw_toNat hlen, show (33554432 : W).toNat = 33554432 from rfl] at q; omega
  -- the hash
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = nw l.length * 11400714819323198485 := ⟨_, rfl⟩
  rw [← hz0]
  have pn : p + nw l.length <<< (2 : Nat) = slot4 p l.length := by rw [off4_shl (by omega)]; rfl
  have hpt : ∀ j, j ≤ l.length → (slot4 p j).toNat = p.toNat + 4 * j := fun j hj => hp.toNat (by rw [List.length_map]; exact hj)
  have pw : ∀ q : W, 138781130752 ≤ q.toNat → q.toNat < 172335562752 → ¬ T8.Own aB pB 24 q := fun q q1 q2 h => by
    have := ownB h; omega
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = (l.map nw).foldl lstep z0 := ⟨_, rfl⟩
  have hzh : ((z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161) >>> (32 : Nat) = bhash l := by
    have e : nw l.length ||| bitN false <<< (40 : Nat) = nw l.length := by
      rw [show bitN false <<< (40 : Nat) = 0 from by decide]; exact BitVec.or_zero
    rw [hz1, hz0, bhash, lhash, e]
  refine wp_seqI (fun vs s' => vs = [z1, p, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) (wp_popS ?_) ?_
  · rw [pn]
    refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ j, j ≤ l.length ∧
      vs = [slot4 p l.length, slot4 p j, ((l.take j).map nw).foldl lstep z0, p, nw l.length]) ?_
      ⟨rfl, rfl, 0, Nat.zero_le _, by
        have e1 : slot4 p 0 = p := by simp [slot4]
        rw [e1, List.take_zero, List.map_nil]; rfl⟩
    rintro vs s1 ⟨e1, e2, j, hj, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hlt : (slot4 p j < slot4 p l.length) ↔ j < l.length := by
      rw [BitVec.lt_def, hpt j hj, hpt _ (Nat.le_refl _)]; omega
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have hj' : j = l.length := by
        by_cases c : j < l.length
        · rw [ite_eq_left (hlt.mpr c)] at q; exact absurd q (by decide)
        · omega
      refine ⟨?_, e1, e2⟩
      rw [hj', List.take_length, hz1]; rfl
    have hj' : j < l.length := by
      by_cases c : j < l.length
      · exact c
      · rw [ite_eq_right (fun z => c (hlt.mp z))] at q; exact absurd rfl q
    obtain ⟨x, hx⟩ : ∃ x, l[j]? = some x := ⟨_, List.getElem?_eq_getElem hj'⟩
    have m1 : s1.dec.mem = s.mem := e1
    have tk : l.take (j + 1) = l.take j ++ [x] := by rw [List.take_add_one, hx]; rfl
    have hrd := hp.rd j (nw x) (by rw [List.getElem?_map, hx]; rfl)
    have qn : slot4 p j + 4 = slot4 p (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      have e4 : (slot4 p j + 4).toNat = (slot4 p j).toNat + 4 := addK (slot4 p j) 4 (by have := hpt j hj; omega)
      rw [e4, hpt j hj, hpt _ hj']; omega
    refine wp_ev (a := nw x) (by rw [m1]; exact hrd) (wp_pure ⟨e1, e2, j + 1, hj', ?_⟩)
    have hh : ((l.take (j + 1)).map nw).foldl lstep z0 = lstep (((l.take j).map nw).foldl lstep z0) (nw x) := by
      rw [tk, List.map_append, List.foldl_append]; rfl
    rw [hh, ← qn]; rfl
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
  refine wp_seqI (fun vs s' => vs = [bhash l, (z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161, p, nw l.length] ∧ SameF s.ffi s'.ffi ∧
    (∀ q, ¬ T8.Own aB pB 24 q → s'.mem q = s.mem q) ∧ ∃ b nb bits slots, T8.Rep C s'.mem aB pB 24 ib b nb bits slots ∧
      OA.load slots < 2 ^ (bits - 1) ∧ N - 1 = OA.load slots ∧
      ∀ x, (∃ i, 1 ≤ i ∧ i < N ∧ x = bw (bhash (L i)).toNat i) ↔ ∃ j : Nat, slots[j]? = some (some x)) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, .refl _, fun _ _ => rfl, b, nb, bits, slots, hR, ?_, hcnt, hA⟩
    · refine wp_call ((T8.itab_grow_wp (s := St.dec ⟨s.mem, c1, s.ffi⟩) hX hL hR hld hf).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s2 ⟨y1, ⟨sl, y2, y3, y4⟩, y5⟩
      have hb1 : bits + 1 - 1 = bits := by omega
      exact wp_pure ⟨rfl, y1, y5, nb, b, bits + 1, sl, y2, by rw [hb1, y3]; omega, hcnt.trans y3.symm, fun x => (hA x).trans (y4 x).symm⟩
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
  have hp1' : ArgsAt C m1 p (l.map nw) := hp.congr fun q q1 q2 q3 => ld32_congr q1 (hm1 _ (by
    rw [List.length_map] at q3
    have := align8_toNat q; exact pw _ (by omega) (by omega)))
  have hr1 := hl1.rep
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev ((hL.rd0 m1).trans (congrArg some hR.desc.d0)) (wp_ev ((hL.rd m1 (k := 8) (by decide) (by decide)).trans (congrArg some hR.desc.d1)) ?_)
  refine wp_ite (fun _ => ?_) fun hn => absurd (by rw [hsh]; omega) hn
  rw [hsh]
  obtain ⟨h', hh'⟩ : ∃ h', h' = (z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161 := ⟨_, rfl⟩
  rw [← hh']
  -- the word of the number, if it were new
  have hhl : (bhash l).toNat < 2 ^ 32 := lhash_lt false l
  have hhi : ∀ i, (bhash (L i)).toNat < 2 ^ 32 := fun i => lhash_lt false (L i)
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
    vs = [T8.s8 b j, bhash l, h', p, nw l.length] ∧ s'.mem = m1 ∧ s'.ffi = f1) ?_ ?_)
  · have hk0 : (open Classical in if E x0 then x0 else x0) = x0 := by split <;> rfl
    refine wp_probeC hI x0 (fun j => [T8.s8 b j, bhash l, h', p, nw l.length]) (fun s' => s'.mem = m1 ∧ s'.ffi = f1) ?_ ⟨rfl, rfl⟩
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
      refine wp_seqI (fun vs s' => vs = [pair (bhash (L i)) (nw i), T8.s8 b j, bhash l, h', p, nw l.length] ∧ s'.mem = m2 ∧ s'.ffi = f2 ∧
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
        have ha1 : ArgsAt C m2 (BLA (off i)) ((L i).map nw) := by
          refine ⟨by omega, by rw [List.length_map]; omega, fun k x hx => ?_⟩
          rw [List.getElem?_map] at hx
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
          have := (List.getElem?_eq_some_iff.mp hy).1
          rw [slot4_BLA (by omega)]; exact (hl1.el i i0 i1 k y hy).1
        refine wp_seqI (fun vs s' => ∃ jj f, vs = [f, jj, BLA (off i), rowB i, nw i, pair (bhash (L i)) (nw i), T8.s8 b j, bhash l, h', p, nw l.length] ∧
          s'.mem = m2 ∧ s'.ffi = f2 ∧ ((f = 1 ∧ L i = l) ∨ (f = 0 ∧ L i ≠ l))) ?_ ?_
        · have hmm : ∀ {l1 : List Nat}, L i = l1 → (L i).map nw = l1.map nw := fun e => by rw [e]
          refine wp_cmp' (f0 := 1) ha1 hp1' (by rw [List.length_map, List.length_map, hle])
            (fun jj f => [f, jj, BLA (off i), rowB i, nw i, pair (bhash (L i)) (nw i), T8.s8 b j, bhash l, h', p, nw l.length]) rfl
            (fun jj f s => ?_) (fun jj f => rfl) (fun jj f => rfl) (fun e jj c => ⟨jj, 1, rfl, rfl, rfl, .inl ⟨rfl, map_nw_inj (fun x hx => ?_) h32 e⟩⟩)
            (fun e jj c => ⟨jj, 0, rfl, rfl, rfl, .inr ⟨rfl, fun e2 => e (hmm e2)⟩⟩)
          · show some (if jj < nw l.length <<< (2 : Nat) then (1 : W) else 0) = _
            rw [off4_shl (by omega), List.length_map, hle]
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
            exact (hl1.el i i0 i1 k x hk).2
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
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, bhash l, h', p, nw l.length]) (x1 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, bhash l, h', p, nw l.length]) (x2 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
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
  have hPn : nw P + nw l.length = nw (P + l.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [nw, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hPn]
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
  have hroom : P + l.length ≤ 2 ^ 32 := by
    have q : ¬ (4294967296 : W).toNat < (nw (P + l.length)).toNat := q
    rw [nw, BitVec.toNat_ofNat, show (4294967296 : W).toNat = 4294967296 from rfl] at q; omega
  have hLE := BLA_toNat (o := P) (by omega)
  have dP : ∀ q : W, 317827579904 ≤ q.toNat → q.toNat < 317827579904 + 2 ^ 34 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := hal q; exact hB.pool _ (by omega) (by omega) (by omega)
  have dR : ∀ q : W, 138512695296 ≤ q.toNat → q.toNat < 138512695296 + 2 ^ 28 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := hal q; exact hB.rows _ (by omega) (by omega) (by omega)
  have sl4 : ∀ i, i < l.length → (slot4 (BLA P) i).toNat = 317827579904 + 4 * (P + i) := fun i hi => by
    rw [slot4_BLA (by omega), BLA_toNat (by omega)]
  refine wp_popS (wp_seqI (fun vs s' => vs = [nw P, nw N, T8.s8 b j, bhash l, h', p, nw l.length] ∧ s'.ffi = f2 ∧
    ArgsAt C s'.mem (BLA P) (l.map nw) ∧
    (∀ q : W, q.toNat % 4 = 0 → (q.toNat < 317827579904 + 4 * P ∨ 317827579904 + 4 * (P + l.length) ≤ q.toNat) → ld32 C s'.mem q = ld32 C m2 q) ∧
    (∀ q : W, ¬ (317827579904 ≤ q.toNat ∧ q.toNat < 317827579904 + 2 ^ 34) → s'.mem q = m2 q)) (wp_popS ?_) ?_)
  · refine wp_copy (s := ⟨m2, c3, f2⟩) (d := BLA P) hp1' (fun x hx => ?_) (by omega) (by rw [List.length_map]; omega) (fun i hi => ?_)
      (.inl (by rw [List.length_map]; omega))
      (fun jj => [jj, BLA P, nw P, nw N, T8.s8 b j, bhash l, h', p, nw l.length]) (fun jj s => ?_) (fun jj => rfl) ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact lo32_small (nwl (h32 y hy))
    · rw [List.length_map] at hi
      have := sl4 i hi
      exact dP _ (by omega) (by omega)
    · show some (if jj < nw l.length <<< (2 : Nat) then (1 : W) else 0) = _
      rw [off4_shl (by omega), List.length_map]
    · intro m3 c4 g1 g2 g3
      rw [List.length_map] at g2 g3
      refine ⟨rfl, rfl, g1, fun q q1 q2 => g2 q q1 (by omega), fun q hq => g3 q fun i hi e => hq ?_⟩
      have := sl4 i hi
      rw [e, hal]; omega
  rintro vs ⟨m3, c4, f3⟩ ⟨rfl, e3, g1, g2, g3⟩
  obtain rfl : f3 = f2 := e3
  have g1 : ArgsAt C m3 (BLA P) (l.map nw) := g1
  have g2 : ∀ q : W, q.toNat % 4 = 0 → (q.toNat < 317827579904 + 4 * P ∨ 317827579904 + 4 * (P + l.length) ≤ q.toNat) → ld32 C m3 q = ld32 C m2 q := g2
  have g3 : ∀ q : W, ¬ (317827579904 ≤ q.toNat ∧ q.toNat < 317827579904 + 2 ^ 34) → m3 q = m2 q := g3
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [hPn, rBs N (by omega)]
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
  obtain ⟨n5, x1, x2, x3, x4⟩ := st64_frame (C := C) (m := n4) (a := 68719478040) (nw (P + l.length)) cG2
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
    rw [ld32_congr (by omega) ((no _ (by omega)).trans (o64 _ (by omega) (by omega) (by omega) (by omega))), g2 _ (by omega) (by omega)]
  show BgPost C N off L keep l s (nw N) ⟨upd1 (upd1 n5 (T8.s8 b j) (bhash l <<< (32 : Nat) ||| nw N)) (aB + 24) (BitVec.ofNat 64 (OA.load slots) + 1), _, _⟩
  rw [hld1, show bhash l <<< (32 : Nat) ||| nw N = x0 from hx0.symm, ← hm9]
  refine ⟨hf1, fun q hq => ?_, .inr ⟨hmiss, rfl, h24, ?_⟩⟩
  · unfold InOwn TrimOwn at hq
    simp only [not_or] at hq
    obtain ⟨⟨q1, q2, q3, q4⟩, q5⟩ := hq
    exact ((o9 q q3).trans ((o64 q q1 q2 (by omega) (by omega)).trans (g3 q q4))).trans (hm1 q q3)
  obtain ⟨off', hof⟩ : ∃ off' : Nat → Nat, off' = fun i => if i = N + 1 then off N + l.length else off i := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Nat → List Nat, L' = fun i => if i = N then l else L i := ⟨_, rfl⟩
  show BigC C m9 (N + 1) (fun i => if i = N + 1 then off N + l.length else off i) (fun i => if i = N then l else L i) keep
  rw [← hof, ← hL']
  have ofN : off' (N + 1) = off N + l.length := by rw [hof]; exact ite_eq_left rfl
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
    hlt := fun i i1 i2 => ⟨lhash_lt false _, ?_⟩
    r0 := fun i i1 i2 => ?_
    r1 := fun i i1 i2 => ?_
    tab := ⟨ib, b, nb, bits, _, hR7, by omega, by show N + 1 - 1 = _; omega, fun x => ?_⟩ }, fun i i1 i2 k x hx => ?_, fun i i1 i2 => ?_, fun i i' i1 i2 i1' i2' e => ?_⟩
  · rw [no _ (.inl (by decide)), x4 _ (by decide), z2]; exact nw_succ (by omega)
  · rw [no _ (.inl (by decide)), x2, ofN, hP]; rfl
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
      exact g1.rd k _ (by rw [List.getElem?_map, hx]; rfl)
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
