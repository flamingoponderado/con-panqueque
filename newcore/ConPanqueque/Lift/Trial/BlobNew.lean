import ConPanqueque.Lift.Trial.LvlList
import ConPanqueque.Lift.Trial.EvalForce

/-!
# Trial: `blob_mk`

The stored strings and byte arrays (`BlobC`): blob `i` is a list of words with a flag.  **`blob_mk_wp`**: the blob whose words are at `p`: its id if it
is stored, a new one if it is not.
-/

namespace ConPanqueque.Lift.Blob
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Big (home_bw or_bw bw bw_toNat)
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat pair_hi pair_lo pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

def aL : W := 68719483008
def pL : W := 176901062656

/-- The cell with the address of blob `i`. -/
def bli (i : Nat) : W := 126701535232 + nw i <<< (3 : Nat)

theorem bli_toNat {i : Nat} (h : i ≤ 2 ^ 27) : (bli i).toNat = 126701535232 + 8 * i := by
  have e : (126701535232 : W).toNat = 126701535232 := rfl
  simp only [bli, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega

theorem nwT64 {n : Nat} (h : n < 2 ^ 64) : (nw n).toNat = n := by rw [nw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bw_pair {h : W} {i : Nat} (h1 : h.toNat < 2 ^ 32) (h2 : i < 2 ^ 32) : bw h.toNat i = pair h (nw i) := by
  rw [← or_bw h1 h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

/-- The first word of a blob: its length and its flag. -/
def hdW (f : Bool) (l : List Nat) : W := nw l.length ||| bitN f <<< (32 : Nat)

theorem hdW_nat (f : Bool) {l : List Nat} (h : l.length < 2 ^ 32) : (hdW f l).toNat = l.length + if f then 2 ^ 32 else 0 := by
  have e : hdW f l = pair (bitN f) (nw l.length) := BitVec.or_comm _ _
  rw [e, pair_toNat (by cases f <;> decide) (by rw [nw_toNat h]; exact h), nw_toNat h]
  cases f <;> simp [bitN]; omega

theorem hdW_inj {f f' : Bool} {l l' : List Nat} (h : l.length < 2 ^ 32) (h' : l'.length < 2 ^ 32) (e : hdW f l = hdW f' l') : f = f' ∧ l.length = l'.length := by
  have e := congrArg BitVec.toNat e
  rw [hdW_nat f h, hdW_nat f' h'] at e
  cases f <;> cases f' <;> simp at e ⊢ <;> omega

/-- **The blobs `1 .. nb - 1`**: blob `i` at `P i`, with flag `F i` and words `B i`; the pool is filled up to `e`. -/
structure BlobC (C : Ctx) (m : W → W) (nb : Nat) (P : Nat → Nat) (F : Nat → Bool) (B : Nat → List Nat) (e : Nat) : Prop where
  n0 : 1 ≤ nb
  n1 : nb ≤ 2 ^ 27
  cn : m 68719483232 = nw nb
  pf : m 68719483408 = nw e
  e0 : 127775277056 ≤ e
  e1 : e % 8 = 0
  e2 : e ≤ 132070244352
  row : ∀ i, 1 ≤ i → i < nb → m (bli i) = nw (P i)
  rg : ∀ i, 1 ≤ i → i < nb → 127775277056 ≤ P i ∧ P i % 8 = 0 ∧ P i + 8 + 4 * (B i).length ≤ e
  hd : ∀ i, 1 ≤ i → i < nb → m (nw (P i)) = hdW (F i) (B i)
  el : ∀ i, 1 ≤ i → i < nb → ∀ (k : Nat) x, (B i)[k]? = some x → ld32 C m (slot4 (nw (P i) + 8) k) = some (nw x) ∧ x < 2 ^ 32
  dis : ∀ i j, 1 ≤ i → i < nb → 1 ≤ j → j < nb → F i = F j → B i = B j → i = j
  tab : T8.Set8 C m aL pL 27 (fun x => ∃ i, 1 ≤ i ∧ i < nb ∧ x = bw (lhash (F i) (B i)).toNat i) (nb - 1)

/-- The words of the blobs. -/
def BlOwn (q : W) : Prop :=
  q.toNat = 68719483232 ∨ q.toNat = 68719483408 ∨ T8.Own aL pL 27 q ∨ (126701535232 ≤ q.toNat ∧ q.toNat < 132070244352)

structure DomBl (C : Ctx) : Prop where
  pool : ∀ a : W, a.toNat % 8 = 0 → 126701535232 ≤ a.toNat → a.toNat < 132070244352 → C.dom a = true

theorem layL {C : Ctx} (hC : Region.Dom C) : T8.Lay C aL pL 27 := by
  have e1 : aL.toNat = 68719483008 := rfl
  have e2 : pL.toNat = 176901062656 := rfl
  exact ⟨by decide, by decide, by decide, fun a a1 a2 a3 => hC.misc a a1 (by omega) (by omega), by decide, by decide,
    fun a a1 a2 a3 => hC.glob a a1 (by omega) (by omega), by unfold Memo.Apart; decide⟩

theorem ownL {a : W} (h : T8.Own aL pL 27 a) : (68719483008 ≤ a.toNat ∧ a.toNat < 68719483072) ∨
    (176901062656 ≤ a.toNat ∧ a.toNat < 179048546304) := by
  have e1 : aL.toNat = 68719483008 := rfl
  have e2 : pL.toNat = 176901062656 := rfl
  unfold T8.Own at h; omega

section
variable {C : Ctx} {m m' : W → W} {nb e : Nat} {P : Nat → Nat} {F : Nat → Bool} {B : Nat → List Nat}

theorem BlobC.adr (h : BlobC C m nb P F B e) {i : Nat} (i0 : 1 ≤ i) (i1 : i < nb) : (nw (P i)).toNat = P i ∧ (nw (P i) + 8).toNat = P i + 8 ∧
    ∀ k, k ≤ (B i).length → (slot4 (nw (P i) + 8) k).toNat = P i + 8 + 4 * k := by
  obtain ⟨h1, h2, h3⟩ := h.rg i i0 i1
  have := h.e2
  have a1 := nwT64 (n := P i) (by omega)
  have a2 : (nw (P i) + 8).toNat = P i + 8 := (addK (nw (P i)) 8 (by omega)).trans (by omega)
  exact ⟨a1, a2, fun k hk => by rw [slot4_toNat (n := (B i).length) (by omega) hk, a2]⟩

/-- Nothing of the blobs changes but the index. -/
theorem BlobC.move (h : BlobC C m nb P F B e) (o : ∀ q, BlOwn q → ¬ T8.Own aL pL 27 q → m' q = m q)
    (ht : T8.Set8 C m' aL pL 27 (fun x => ∃ i, 1 ≤ i ∧ i < nb ∧ x = bw (lhash (F i) (B i)).toNat i) (nb - 1)) : BlobC C m' nb P F B e := by
  have h2 := h.e2; have h1 := h.n1
  have pn : ∀ q : W, 126701535232 ≤ q.toNat → q.toNat < 132070244352 → m' q = m q := fun q q1 q2 =>
    o q (.inr (.inr (.inr ⟨q1, q2⟩))) fun c => by have := ownL c; omega
  refine ⟨h.n0, h.n1, (o _ (.inl rfl) fun c => ?_).trans h.cn, (o _ (.inr (.inl rfl)) fun c => ?_).trans h.pf, h.e0, h.e1, h.e2, fun i i0 i1 => ?_, h.rg, fun i i0 i1 => ?_,
    fun i i0 i1 k x hx => ?_, h.dis, ht⟩
  · exact absurd (ownL c) (by decide)
  · exact absurd (ownL c) (by decide)
  · have := bli_toNat (i := i) (by omega)
    exact (pn _ (by omega) (by omega)).trans (h.row i i0 i1)
  · obtain ⟨a1, a2, -⟩ := h.adr i0 i1; have := h.rg i i0 i1
    exact (pn _ (by omega) (by omega)).trans (h.hd i i0 i1)
  · obtain ⟨y1, y2⟩ := h.el i i0 i1 k x hx
    have hk := (List.getElem?_eq_some_iff.mp hx).1
    have a3 := (h.adr i0 i1).2.2 k (by omega); have := h.rg i i0 i1
    have := align8_toNat (slot4 (nw (P i) + 8) k)
    exact ⟨(ld32_congr (by omega) (pn _ (by omega) (by omega))).trans y1, y2⟩

theorem BlobC.frame (hC : Region.Dom C) (h : BlobC C m nb P F B e) (o : ∀ q, BlOwn q → m' q = m q) : BlobC C m' nb P F B e := by
  obtain ⟨ib, b, nn, bits, slots, r1, r2, r3, r4⟩ := h.tab
  exact h.move (fun q q1 _ => o q q1) ⟨ib, b, nn, bits, slots, r1.frame (layL hC) fun q hq => o q (.inr (.inr (.inl hq))), r2, r3, r4⟩
end

/-- What `blob_mk` answers: an old blob, or a new one. -/
def BlPost (C : Ctx) (nb : Nat) (P : Nat → Nat) (F : Nat → Bool) (B : Nat → List Nat) (e : Nat) (f : Bool) (l : List Nat) (s : St σ) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, ¬ BlOwn q → s'.mem q = s.mem q) ∧
    ((∃ j, 1 ≤ j ∧ j < nb ∧ F j = f ∧ B j = l ∧ w = nw j ∧ BlobC C s'.mem nb P F B e) ∨
      ((∀ j, 1 ≤ j → j < nb → ¬ (F j = f ∧ B j = l)) ∧ w = nw nb ∧ nb < 2 ^ 27 ∧
        ∃ e', BlobC C s'.mem (nb + 1) (fun i => if i = nb then e else P i) (fun i => if i = nb then f else F i) (fun i => if i = nb then l else B i) e'))

theorem lhash_eq (f : Bool) (l : List Nat) {z0 z1 : W} (h0 : z0 = (nw l.length ||| bitN f <<< (40 : Nat)) * 11400714819323198485) (h1 : z1 = (l.map nw).foldl lstep z0) :
    ((z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161) >>> (32 : Nat) = lhash f l := by rw [h1, h0]; rfl

set_option maxHeartbeats 4000000 in
theorem blob_mk_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hC : Region.Dom C) (hB : DomBl C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {nb e : Nat}
    {P : Nat → Nat} {F : Nat → Bool} {B : Nat → List Nat} (hl : BlobC C s.mem nb P F B e) (hf : DropOk s.ffi relName)
    {f : Bool} {l : List Nat} {p : W} (hp : ArgsAt C s.mem p (l.map nw)) (hlen : l.length < 2 ^ 32)
    (h32 : ∀ x ∈ l, x < 2 ^ 32) (hap : 132070244352 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 172335562752) :
    wp (Nm.l_blob_mk C (bitN f) p (nw l.length)) (BlPost C nb P F B e f l s) X s := by
  have hN1 := hl.n0; have hN2 := hl.n1; have hE0 := hl.e0; have hE1 := hl.e1; have hE2 := hl.e2
  have hL := layL hC
  have hal : ∀ q : W, (align8 q).toNat = q.toNat / 8 * 8 := align8_toNat
  unfold Nm.l_blob_mk
  show wp (Nm.s_blob_mk C _ _ _).1 _ _ _
  dsimp only [Nm.s_blob_mk]
  refine wp_retS ?_
  -- the hash
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = (nw l.length ||| bitN f <<< (40 : Nat)) * 11400714819323198485 := ⟨_, rfl⟩
  rw [← hz0]
  have pn : p + nw l.length <<< (2 : Nat) = slot4 p l.length := by rw [off4_shl (by omega)]; rfl
  have hpt : ∀ j, j ≤ l.length → (slot4 p j).toNat = p.toNat + 4 * j := fun j hj => hp.toNat (by rw [List.length_map]; exact hj)
  have pw : ∀ q : W, 132070244352 - 8 < q.toNat → q.toNat < 172335562752 → ¬ T8.Own aL pL 27 q := fun q q1 q2 h => by
    have := ownL h; omega
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = (l.map nw).foldl lstep z0 := ⟨_, rfl⟩
  have hzh := lhash_eq f l hz0 hz1
  refine wp_seqI (fun vs s' => vs = [z1, bitN f, p, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) (wp_popS ?_) ?_
  · rw [pn]
    refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ j, j ≤ l.length ∧
      vs = [slot4 p l.length, slot4 p j, ((l.take j).map nw).foldl lstep z0, bitN f, p, nw l.length]) ?_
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
  simp only [List.getD_cons_zero, List.set_cons_zero]
  rw [hzh]
  -- room in the index
  obtain ⟨ib, b, nn, bits, slots, hR, hld, hcnt, hA⟩ := hl.tab
  have q26 := hR.le; have q3 := hR.lo; have qi := hR.il
  obtain ⟨pw1, pw2, pw3⟩ := hR.pows
  have pwb : 2 ^ (bits - 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans (congrArg some hR.desc.d3))
    (wp_ev (a := BitVec.ofNat 64 (2 ^ (bits - 1))) ((hL.rd _ (k := 32) (by decide) (by decide)).trans (congrArg some hR.desc.d4)) (wp_popS ?_))
  refine wp_seqI (fun vs s' => vs = [lhash f l, (z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161, bitN f, p, nw l.length] ∧ SameF s.ffi s'.ffi ∧
    (∀ q, ¬ T8.Own aL pL 27 q → s'.mem q = s.mem q) ∧ ∃ b nn bits slots, T8.Rep C s'.mem aL pL 27 ib b nn bits slots ∧
      OA.load slots < 2 ^ (bits - 1) ∧ nb - 1 = OA.load slots ∧
      ∀ x, (∃ i, 1 ≤ i ∧ i < nb ∧ x = bw (lhash (F i) (B i)).toNat i) ↔ ∃ j : Nat, slots[j]? = some (some x)) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, .refl _, fun _ _ => rfl, b, nn, bits, slots, hR, ?_, hcnt, hA⟩
    · refine wp_call ((T8.itab_grow_wp (s := St.dec ⟨s.mem, c1, s.ffi⟩) hX hL hR hld hf).imp ?_ fun _ _ _ x => wp_throw x)
      rintro _ s2 ⟨y1, ⟨sl, y2, y3, y4⟩, y5⟩
      have hb1 : bits + 1 - 1 = bits := by omega
      exact wp_pure ⟨rfl, y1, y5, nn, b, bits + 1, sl, y2, by rw [hb1, y3]; omega, hcnt.trans y3.symm, fun x => (hA x).trans (y4 x).symm⟩
    · have q : ¬ (BitVec.ofNat 64 (2 ^ (bits - 1))).toNat ≤ (BitVec.ofNat 64 (OA.load slots)).toNat := q
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at q; omega
  clear hR hld hcnt hA pw1 pw2 pw3 pwb q26 q3 qi
  clear b nn bits slots
  rintro vs ⟨m1, c2, f1⟩ ⟨rfl, hf1, hm1, b, nn, bits, slots, hR, hld, hcnt, hA⟩
  have hm1 : ∀ q, ¬ T8.Own aL pL 27 q → m1 q = s.mem q := hm1
  have hf1 : SameF s.ffi f1 := hf1
  have hR : T8.Rep C m1 aL pL 27 ib b nn bits slots := hR
  have q26 := hR.le; have q3 := hR.lo; have qi := hR.il
  obtain ⟨pw1, pw2, pw3⟩ := hR.pows
  have hl1 : BlobC C m1 nb P F B e := hl.move (fun q _ hq => hm1 q hq) ⟨ib, b, nn, bits, slots, hR, Nat.le_of_lt hld, hcnt, hA⟩
  have hp1' : ArgsAt C m1 p (l.map nw) := hp.congr fun q q1 q2 q3 => ld32_congr q1 (hm1 _ (by
    rw [List.length_map] at q3
    have := align8_toNat q; exact pw _ (by omega) (by omega)))
  simp only [List.getD_cons_zero]
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev ((hL.rd0 m1).trans (congrArg some hR.desc.d0)) (wp_ev ((hL.rd m1 (k := 8) (by decide) (by decide)).trans (congrArg some hR.desc.d1)) ?_)
  refine wp_ite (fun _ => ?_) fun hn => absurd (by rw [hsh]; omega) hn
  rw [hsh]
  obtain ⟨h', hh'⟩ : ∃ h', h' = (z1 ^^^ z1 >>> (29 : Nat)) * 1609587929392839161 := ⟨_, rfl⟩
  rw [← hh']
  -- the word of the blob, if it were new
  have hhl : (lhash f l).toNat < 2 ^ 32 := lhash_lt f l
  have hhi : ∀ i, (lhash (F i) (B i)).toNat < 2 ^ 32 := fun i => lhash_lt _ (B i)
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = pair (lhash f l) (nw nb) := ⟨_, rfl⟩
  have nwl : ∀ {i}, i < 2 ^ 32 → (nw i).toNat < 2 ^ 32 := fun {i} hi => by rw [nw_toNat hi]; exact hi
  have bp : ∀ i, i < nb → bw (lhash (F i) (B i)).toNat i = pair (lhash (F i) (B i)) (nw i) := fun i hi => bw_pair (hhi i) (by omega)
  have hhm : b + lhash f l <<< (32 : Nat) >>> (64 - bits) <<< (3 : Nat) = T8.s8 b (T8.home8 bits x0) := by
    have := home_bw (h := (lhash f l).toNat) (i := nb) (bits := bits) hhl (by omega) (by omega) b
    rw [bw_pair hhl (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [hx0]; exact this
  rw [hhm]
  have hlB : ∀ i, 1 ≤ i → i < nb → (B i).length < 2 ^ 32 := fun i i0 i1 => by have := hl.rg i i0 i1; omega
  -- the entry of an equal blob
  let E : W → Prop := fun y => ∃ j, 1 ≤ j ∧ j < nb ∧ y = pair (lhash (F j) (B j)) (nw j) ∧ F j = f ∧ B j = l
  have hE : ∀ i, 1 ≤ i → i < nb → (E (pair (lhash (F i) (B i)) (nw i)) ↔ F i = f ∧ B i = l) := fun i i0 i1 => by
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
    · rintro y ⟨j, j0, j1, rfl, h1, h2⟩
      rw [h1, h2, hx0]; exact home_pair hhl (by omega) (by omega) (by omega)
    · rintro y y' ⟨j, j0, j1, rfl, h1, h2⟩ ⟨j', j0', j1', rfl, h1', h2'⟩
      rw [hl.dis j j' j0 j1 j0' j1' (h1.trans h1'.symm) (h2.trans h2'.symm)]
  refine wp_popS (wp_seqI (fun vs s' => ∃ j, slots[j]? = some none ∧ OA.put id (T8.home8 bits) slots x0 = slots.set j (some x0) ∧
    (∀ i, 1 ≤ i → i < nb → ¬ (F i = f ∧ B i = l)) ∧
    vs = [T8.s8 b j, lhash f l, h', bitN f, p, nw l.length] ∧ s'.mem = m1 ∧ s'.ffi = f1) ?_ ?_)
  · have hk0 : (open Classical in if E x0 then x0 else x0) = x0 := by split <;> rfl
    refine wp_probeC hI x0 (fun j => [T8.s8 b j, lhash f l, h', bitN f, p, nw l.length]) (fun s' => s'.mem = m1 ∧ s'.ffi = f1) ?_ ⟨rfl, rfl⟩
    rintro j o ⟨m2, c3, f2⟩ ⟨e1, e2⟩ ho hprobe
    obtain rfl : m2 = m1 := e1
    obtain rfl : f2 = f1 := e2
    have hj := T8.lt_len hR ho
    obtain ⟨-, nd1⟩ := hR.sides.slot hL (j := j) (by omega)
    refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
    simp only [List.getD_cons_zero]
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
      obtain rfl : y = pair (lhash (F i) (B i)) (nw i) := ey.trans (bp i i1)
      obtain ⟨Y, hY⟩ : ∃ Y, Y = pair (lhash (F i) (B i)) (nw i) := ⟨_, rfl⟩
      have yhi : Y >>> (32 : Nat) = lhash (F i) (B i) := by rw [hY]; exact pair_hi (hhi i) (nwl (by omega))
      have ylo : Y &&& 4294967295 = nw i := by rw [hY]; exact pair_lo (hhi i) (nwl (by omega))
      have hEY : E Y ↔ F i = f ∧ B i = l := by rw [hY]; exact hE i i0 i1
      rw [← hY] at ho ⊢
      obtain ⟨r1, r2, r3⟩ := hl1.rg i i0 i1
      obtain ⟨a1, a2, a3⟩ := hl1.adr i0 i1
      refine wp_seqS (wp_ite (fun e => absurd ho (by rw [show Y = 0 from e]; exact hR.ne j)) fun _ => wp_pure ?_)
      show wp _ _ _ _
      have sw1 : T8.sw (some Y) = Y := rfl
      simp only [List.getD_cons_zero, List.getD_cons_succ, sw1]
      show wp (PM.seqS (if Y >>> (32 : Nat) = lhash f l then _ else _) _) _ _ _
      refine wp_seqI (fun vs s' => vs = [Y, T8.s8 b j, lhash f l, h', bitN f, p, nw l.length] ∧ s'.mem = m2 ∧ s'.ffi = f2 ∧
        ¬ (F i = f ∧ B i = l)) ?_ ?_
      · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, rfl, rfl, fun h1 => q (by rw [yhi, h1.1, h1.2])⟩
        rw [ylo]
        have ei := bli_toNat (i := i) (by omega)
        refine wp_ev (a := nw (P i)) (by
          show ld64 C m2 (bli i) = _
          rw [ld64, ite_eq_left (hB.pool _ (by omega) (by omega) (by omega)), hl1.row i i0 i1]) ?_
        refine wp_ev (a := hdW (F i) (B i)) (by
          show ld64 C m2 (nw (P i)) = _
          rw [ld64, ite_eq_left (hB.pool _ (by omega) (by omega) (by omega)), hl1.hd i i0 i1]) ?_
        refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, rfl, fun h1 => q (by rw [h1.1, h1.2]; rfl)⟩
        obtain ⟨hF, hle⟩ := hdW_inj (hlB i i0 i1) hlen (show hdW (F i) (B i) = hdW f l from q)
        refine wp_popS ?_
        have ha1 : ArgsAt C m2 (nw (P i) + 8) ((B i).map nw) := by
          refine ⟨by omega, by rw [List.length_map]; omega, fun k x hx => ?_⟩
          rw [List.getElem?_map] at hx
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
          exact (hl1.el i i0 i1 k y hy).1
        refine wp_seqI (fun vs s' => ∃ jj g, vs = [g, jj, nw (P i), nw i, Y, T8.s8 b j, lhash f l, h', bitN f, p, nw l.length] ∧
          s'.mem = m2 ∧ s'.ffi = f2 ∧ ((g = 1 ∧ B i = l) ∨ (g = 0 ∧ B i ≠ l))) ?_ ?_
        · have hmm : ∀ {l1 : List Nat}, B i = l1 → (B i).map nw = l1.map nw := fun e => by rw [e]
          refine wp_cmp' (f0 := 1) ha1 hp1' (by rw [List.length_map, List.length_map, hle])
            (fun jj g => [g, jj, nw (P i), nw i, Y, T8.s8 b j, lhash f l, h', bitN f, p, nw l.length]) rfl
            (fun jj g s => ?_) (fun jj g => rfl) (fun jj g => rfl) (fun e jj c => ⟨jj, 1, rfl, rfl, rfl, .inl ⟨rfl, map_nw_inj (fun x hx => ?_) h32 e⟩⟩)
            (fun e jj c => ⟨jj, 0, rfl, rfl, rfl, .inr ⟨rfl, fun e2 => e (hmm e2)⟩⟩)
          · show some (if jj < nw l.length <<< (2 : Nat) then (1 : W) else 0) = _
            rw [off4_shl (by omega), List.length_map, hle]
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
            exact (hl1.el i i0 i1 k x hk).2
        · rintro vs ⟨m3, c4, f3⟩ ⟨jj, g, rfl, e1, e2, hor⟩
          obtain rfl : m3 = m2 := e1
          obtain rfl : f3 = f2 := e2
          rcases hor with ⟨rfl, hll⟩ | ⟨rfl, hll⟩
          · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ?_
            exact ⟨hf1, fun q hq => hm1 q fun c => hq (.inr (.inr (.inl c))), .inl ⟨i, i0, i1, hF, hll, rfl, hl1⟩⟩
          · exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, rfl, fun h => hll h.2⟩) fun q => absurd rfl q
      · rintro vs ⟨m3, c4, f3⟩ ⟨rfl, e1, e2, hneq⟩
        obtain rfl : m3 = m2 := e1
        obtain rfl : f3 = f2 := e2
        have hkey : (open Classical in if E Y then x0 else Y) ≠ x0 := by
          rw [ite_eq_right fun q => hneq (hEY.mp q)]; exact hnew j _ ho
        have hpf := hL.fits
        obtain ⟨f1', f2', f3', f4', f5', f6', f7'⟩ := hR.sides.facts hL
        obtain ⟨x1, x2⟩ := T8.s8_next (b := b) (bits := bits) (i := j) (by omega) hj
        refine wp_ev ((hL.rd m3 (k := 16) (by decide) (by decide)).trans (congrArg some hR.desc.d2)) ?_
        refine wp_ite (fun hq => wp_ev ((hL.rd0 m3).trans (congrArg some hR.desc.d0)) (wp_pure ?_)) fun hq => wp_pure ?_
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, lhash f l, h', bitN f, p, nw l.length]) (x1 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
        · exact ⟨by rw [hR.len]; exact congrArg (fun z => [z, lhash f l, h', bitN f, p, nw l.length]) (x2 hq), ⟨rfl, rfl⟩, _, rfl, hkey⟩
  -- a new blob
  rintro vs ⟨m2, c3, f2⟩ ⟨j, hj, hput, hmiss, rfl, e1, e2⟩
  obtain rfl : m2 = m1 := e1
  obtain rfl : f2 = f1 := e2
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have G1 : (68719483232 : W).toNat = 68719483232 := rfl
  have G2 : (68719483408 : W).toNat = 68719483408 := rfl
  have cG1 : C.dom 68719483232 = true := hC.glob _ (by decide) (by decide) (by decide)
  have cG2 : C.dom 68719483408 = true := hC.glob _ (by decide) (by decide) (by decide)
  refine wp_ev (a := nw nb) (by show ld64 C m2 68719483232 = _; rw [ld64, ite_eq_left cG1, hl1.cn])
    (wp_ev (a := nw e) (by show ld64 C m2 68719483408 = _; rw [ld64, ite_eq_left cG2, hl1.pf]) ?_)
  refine wp_ite (fun _ => wp_throw (hX _)) fun q0 => ?_
  have h27 : nb < 2 ^ 27 := by
    have q0 : ¬ (134217728 : W).toNat ≤ (nw nb).toNat := q0
    rw [nw_toNat (by omega), show (134217728 : W).toNat = 134217728 from rfl] at q0; omega
  have n4 : nw l.length <<< (2 : Nat) = nw (4 * l.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat hlen, nwT64 (by omega)]; omega
  rw [n4]
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => ?_
  have hroom : e + 4 * l.length + 16 < 132070244352 := by
    have q : ¬ (132070244352 : W).toNat ≤ (nw e + nw (4 * l.length) + 16).toNat := q
    rw [BitVec.toNat_add, BitVec.toNat_add, nwT64 (by omega), nwT64 (by omega), show (132070244352 : W).toNat = 132070244352 from rfl, show (16 : W).toNat = 16 from rfl] at q; omega
  have eE := nwT64 (n := e) (by omega)
  have eE8 : (nw e + 8).toNat = e + 8 := (addK (nw e) 8 (by omega)).trans (by omega)
  have dP : ∀ q : W, 126701535232 ≤ q.toNat → q.toNat < 132070244352 → C.dom (align8 q) = true := fun q q1 q2 => by
    have := hal q; exact hB.pool _ (by omega) (by omega) (by omega)
  have sl4 : ∀ i, i ≤ l.length → (slot4 (nw e + 8) i).toNat = e + 8 + 4 * i := fun i hi => by
    rw [slot4_toNat (n := l.length) (by omega) hi, eE8]
  have aE : align8 (nw e) = nw e := BitVec.eq_of_toNat_eq (by rw [hal]; omega)
  obtain ⟨m3, u1, u2, u3, u4⟩ := st64_frame (C := C) (m := m2) (a := nw e) (hdW f l) (by rw [← aE]; exact dP _ (by omega) (by omega))
  have hp2 : ArgsAt C m3 p (l.map nw) := hp1'.congr fun q q1 q2 q3 => ld32_congr q1 (u4 _ (ne_of_toNat (by
    rw [List.length_map] at q3; have := hal q; omega)))
  refine wp_upd (m := m3) (by exact u1) ?_
  refine wp_popS (wp_seqI (fun vs s' => vs = [nw e, nw nb, T8.s8 b j, lhash f l, h', bitN f, p, nw l.length] ∧ s'.ffi = f2 ∧
    ArgsAt C s'.mem (nw e + 8) (l.map nw) ∧
    (∀ q : W, q.toNat < e + 8 ∨ e + 4 * l.length + 15 ≤ q.toNat → s'.mem q = m3 q ∨ e + 8 ≤ q.toNat + 7 ∧ q.toNat < e + 16 + 4 * l.length ∧ q.toNat % 8 ≠ 0 ∨ False) ∧
    (∀ q : W, q.toNat % 8 = 0 → q.toNat < e + 8 ∨ e + 16 + 4 * l.length ≤ q.toNat → s'.mem q = m3 q) ∧
    (∀ q : W, ¬ (e ≤ q.toNat ∧ q.toNat < 132070244352) → s'.mem q = m3 q)) (wp_popS ?_) ?_)
  · refine wp_copy (s := ⟨m3, c3, f2⟩) (d := nw e + 8) hp2 (fun x hx => ?_) (by omega) (by rw [List.length_map]; omega) (fun i hi => ?_)
      (.inr (by rw [List.length_map]; omega))
      (fun jj => [jj, nw e, nw nb, T8.s8 b j, lhash f l, h', bitN f, p, nw l.length]) (fun jj s => ?_) (fun jj => rfl) ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact lo32_small (nwl (h32 y hy))
    · rw [List.length_map] at hi
      have := sl4 i (by omega)
      exact dP _ (by omega) (by omega)
    · show some (if jj < nw l.length <<< (2 : Nat) then (1 : W) else 0) = _
      rw [off4_shl (by omega), List.length_map]
    · intro m4 c4 g1 g2 g3
      rw [List.length_map] at g3
      have g3' : ∀ q : W, (∀ i, i < l.length → q ≠ align8 (slot4 (nw e + 8) i)) → m4 q = m3 q := g3
      have near : ∀ q : W, (q.toNat < e + 8 ∨ e + 16 + 4 * l.length ≤ q.toNat) → m4 q = m3 q := fun q hq => g3' q fun i hi e => by
        have := sl4 i (by omega)
        have := congrArg BitVec.toNat e
        rw [hal] at this; omega
      refine ⟨rfl, rfl, g1, fun q hq => ?_, fun q _ hq => near q hq, fun q hq => g3' q fun i hi e => hq ?_⟩
      · by_cases c : q.toNat < e + 8 ∨ e + 16 + 4 * l.length ≤ q.toNat
        · exact .inl (near q c)
        · by_cases c8 : q.toNat % 8 = 0
          · exact .inl (g3' q fun i hi e => by
              have := sl4 i (by omega)
              have := congrArg BitVec.toNat e
              rw [hal] at this; omega)
          · exact .inr (.inl ⟨by omega, by omega, c8⟩)
      · have := sl4 i (by omega)
        rw [e, hal]; omega
  rintro vs ⟨m4, c4, f3⟩ ⟨rfl, e3, g1, -, g2, g3⟩
  obtain rfl : f3 = f2 := e3
  have g1 : ArgsAt C m4 (nw e + 8) (l.map nw) := g1
  have g2 : ∀ q : W, q.toNat % 8 = 0 → q.toNat < e + 8 ∨ e + 16 + 4 * l.length ≤ q.toNat → m4 q = m3 q := g2
  have g3 : ∀ q : W, ¬ (e ≤ q.toNat ∧ q.toNat < 132070244352) → m4 q = m3 q := g3
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [n4]
  -- the cell and the counters
  obtain ⟨e', he', e1', e2', e3'⟩ : ∃ e', nw e + nw (4 * l.length) + 15 &&& 18446744073709551608 = nw e' ∧ e' % 8 = 0 ∧ e + 8 + 4 * l.length ≤ e' ∧ e' ≤ e + 4 * l.length + 15 := by
    refine ⟨(e + 4 * l.length + 15) / 8 * 8, ?_, by omega, by omega, by omega⟩
    have q1 : nw e + nw (4 * l.length) + 15 = nw (e + 4 * l.length + 15) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, nwT64 (by omega), nwT64 (by omega), nwT64 (by omega), show (15 : W).toNat = 15 from rfl]; omega
    rw [q1]
    have q2 : nw (e + 4 * l.length + 15) &&& 18446744073709551608 = align8 (nw (e + 4 * l.length + 15)) := by
      have := round_eq (nw (e + 4 * l.length + 15) - 19)
      rwa [BitVec.sub_add_cancel] at this
    rw [q2]
    apply BitVec.eq_of_toNat_eq
    rw [hal, nwT64 (by omega), nwT64 (by omega)]
  rw [he']
  have p0 := bli_toNat (i := nb) (by omega)
  have a80 : align8 (bli nb) = bli nb := BitVec.eq_of_toNat_eq (by rw [hal]; omega)
  obtain ⟨n1, v1, v2, v3, v4⟩ := st64_frame (C := C) (m := m4) (a := bli nb) (nw e) (by rw [← a80]; exact dP _ (by omega) (by omega))
  obtain ⟨n2, w1, w2, w3, w4⟩ := st64_frame (C := C) (m := n1) (a := 68719483408) (nw e') cG2
  obtain ⟨n3, x1, x2, x3, x4⟩ := st64_frame (C := C) (m := n2) (a := 68719483232) (nw nb + 1) cG1
  refine wp_upd (m := n1) (by exact v1) (wp_upd (m := n2) (by exact w1) (wp_upd (m := n3) (by exact x1) ?_))
  have o64 : ∀ q : W, q.toNat ≠ 68719483232 → q.toNat ≠ 68719483408 → q.toNat ≠ 126701535232 + 8 * nb → n3 q = m4 q := fun q h1 h2 h3 => by
    rw [x4 q (ne_of_toNat (by omega)), w4 q (ne_of_toNat (by omega)), v4 q (ne_of_toNat (by omega))]
  -- the index
  have hR5 : T8.Rep C n3 aL pL 27 ib b nn bits slots := hR.frame hL fun q hq => by
    have := ownL hq; rw [o64 q (by omega) (by omega) (by omega), g3 q (by omega), u4 q (ne_of_toNat (by omega))]
  have x00 : x0 ≠ 0 := fun e => by
    have := congrArg BitVec.toNat (hx0.symm.trans e)
    rw [pair_toNat hhl (nwl (by omega)), nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
  obtain ⟨hR7, hl7, hA7⟩ := hR5.insert hL hld x00 hj hput hnew
  have hjb : j < 2 ^ 27 := by have := T8.lt_len hR hj; omega
  obtain ⟨s1', nd1⟩ := hR.sides.slot hL hjb
  have hpf := hL.fits
  obtain ⟨-, -, b1', -, b3', -⟩ := hR.sides.facts hL
  have d24 : (aL + 24).toNat = 68719483032 := rfl
  have pL' : pL.toNat = 176901062656 := rfl
  refine wp_st64 (by exact nd1) ?_
  refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ((hL.rd _ (k := 24) (by decide) (by decide)).trans
    (congrArg some ((upd1_ne _ _ (ne_of_toNat (by show (aL + 24).toNat ≠ _; omega))).trans hR5.desc.d3))) ?_
  refine wp_st64 (hC.glob _ (by decide) (by decide) (by decide)) (wp_pure ?_)
  have hld1 : BitVec.ofNat 64 (OA.load slots) + 1 = BitVec.ofNat 64 (OA.load slots + 1) := by rw [BitVec.ofNat_add]; rfl
  obtain ⟨m9, hm9⟩ : ∃ m9, m9 = upd1 (upd1 n3 (T8.s8 b j) x0) (aL + 24) (BitVec.ofNat 64 (OA.load slots + 1)) := ⟨_, rfl⟩
  rw [← hm9] at hR7
  have o9 : ∀ q : W, ¬ T8.Own aL pL 27 q → m9 q = n3 q := fun q hq => by
    have h1 : T8.Own aL pL 27 (T8.s8 b j) := .inr (by omega)
    have h2 : T8.Own aL pL 27 (aL + 24) := .inl (by decide)
    rw [hm9, upd1_ne _ _ fun e => hq (by rw [e]; exact h2), upd1_ne _ _ fun e => hq (by rw [e]; exact h1)]
  have no : ∀ q : W, q.toNat = 68719483232 ∨ q.toNat = 68719483408 ∨ (126701535232 ≤ q.toNat ∧ q.toNat < 132070244352) → m9 q = n3 q :=
    fun q hq => o9 q fun c => by have := ownL c; omega
  -- a word that stays
  have st : ∀ q : W, (126701535232 ≤ q.toNat ∧ q.toNat < 126701535232 + 8 * nb) ∨ (127775277056 ≤ q.toNat ∧ q.toNat < e) → m9 q = m2 q := fun q hq => by
    rw [no q (by omega), o64 q (by omega) (by omega) (by omega), g3 q (by omega), u4 q (ne_of_toNat (by omega))]
  show BlPost C nb P F B e f l s (nw nb) ⟨upd1 (upd1 n3 (T8.s8 b j) (lhash f l <<< (32 : Nat) ||| nw nb)) (aL + 24) (BitVec.ofNat 64 (OA.load slots) + 1), _, _⟩
  rw [hld1, show lhash f l <<< (32 : Nat) ||| nw nb = x0 from hx0.symm, ← hm9]
  refine ⟨hf1, fun q hq => ?_, .inr ⟨hmiss, rfl, h27, e', ?_⟩⟩
  · unfold BlOwn at hq
    simp only [not_or] at hq
    obtain ⟨q1, q2, q3, q4⟩ := hq
    exact ((o9 q q3).trans ((o64 q q1 q2 (by omega)).trans ((g3 q (by omega)).trans (u4 q (ne_of_toNat (by omega)))))).trans (hm1 q q3)
  obtain ⟨P', hP'⟩ : ∃ P' : Nat → Nat, P' = fun i => if i = nb then e else P i := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : Nat → Bool, F' = fun i => if i = nb then f else F i := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Nat → List Nat, B' = fun i => if i = nb then l else B i := ⟨_, rfl⟩
  show BlobC C m9 (nb + 1) (fun i => if i = nb then e else P i) (fun i => if i = nb then f else F i) (fun i => if i = nb then l else B i) e'
  rw [← hP', ← hF', ← hB']
  have PN : P' nb = e := by rw [hP']; exact ite_eq_left rfl
  have FN : F' nb = f := by rw [hF']; exact ite_eq_left rfl
  have BN : B' nb = l := by rw [hB']; exact ite_eq_left rfl
  have Po : ∀ i, i ≠ nb → P' i = P i := fun i hi => by rw [hP']; exact ite_eq_right hi
  have Fo : ∀ i, i ≠ nb → F' i = F i := fun i hi => by rw [hF']; exact ite_eq_right hi
  have Bo : ∀ i, i ≠ nb → B' i = B i := fun i hi => by rw [hB']; exact ite_eq_right hi
  have hsm : ∀ {i}, i < nb + 1 → i ≠ nb → i < nb := fun {i} h1 h2 => by omega
  refine ⟨by omega, by omega, ?_, ?_, by omega, e1', by omega, fun i i0 i1 => ?_, fun i i0 i1 => ?_, fun i i0 i1 => ?_, fun i i0 i1 k x hx => ?_, fun i i' i1 i2 i1' i2' h1 h2 => ?_,
    ⟨ib, b, nn, bits, _, hR7, by omega, by show nb + 1 - 1 = _; omega, fun x => ?_⟩⟩
  · rw [no _ (.inl rfl), x2]; exact nw_succ (by omega)
  · rw [no _ (.inr (.inl rfl)), x4 _ (by decide), w2]
  · by_cases c : i = nb
    · subst c
      rw [no _ (by omega), x4 _ (ne_of_toNat (by omega)), w4 _ (ne_of_toNat (by omega)), v2, PN]
    · have := bli_toNat (i := i) (by omega)
      rw [st _ (by omega), Po i c]; exact hl1.row i i0 (hsm i1 c)
  · by_cases c : i = nb
    · subst c; rw [PN, BN]; omega
    · rw [Po i c, Bo i c]; have := hl1.rg i i0 (hsm i1 c); omega
  · by_cases c : i = nb
    · subst c
      rw [PN, FN, BN, no _ (by omega), o64 _ (by omega) (by omega) (by omega), g2 _ (by omega) (by omega)]; exact u2
    · have := hl1.rg i i0 (hsm i1 c); have := (hl1.adr i0 (hsm i1 c)).1
      rw [Po i c, Fo i c, Bo i c, st _ (by omega)]; exact hl1.hd i i0 (hsm i1 c)
  · by_cases c : i = nb
    · subst c
      rw [BN] at hx; rw [PN]
      have hk := (List.getElem?_eq_some_iff.mp hx).1
      have := sl4 k (by omega)
      have := hal (slot4 (nw e + 8) k)
      refine ⟨?_, h32 x (List.mem_of_getElem? hx)⟩
      rw [ld32_congr (by omega) ((no _ (by omega)).trans (o64 _ (by omega) (by omega) (by omega)))]
      exact g1.rd k _ (by rw [List.getElem?_map, hx]; rfl)
    · rw [Bo i c] at hx; rw [Po i c]
      have hk := (List.getElem?_eq_some_iff.mp hx).1
      have := hl1.rg i i0 (hsm i1 c)
      have := (hl1.adr i0 (hsm i1 c)).2.2 k (by omega)
      have := hal (slot4 (nw (P i) + 8) k)
      obtain ⟨y1, y2⟩ := hl1.el i i0 (hsm i1 c) k x hx
      exact ⟨(ld32_congr (by omega) (st _ (by omega))).trans y1, y2⟩
  · by_cases c1 : i = nb <;> by_cases c2 : i' = nb
    · rw [c1, c2]
    · subst c1; rw [FN, Fo i' c2] at h1; rw [BN, Bo i' c2] at h2; exact absurd ⟨h1.symm, h2.symm⟩ (hmiss i' i1' (hsm i2' c2))
    · subst c2; rw [FN, Fo i c1] at h1; rw [BN, Bo i c1] at h2; exact absurd ⟨h1, h2⟩ (hmiss i i1 (hsm i2 c1))
    · rw [Fo i c1, Fo i' c2] at h1; rw [Bo i c1, Bo i' c2] at h2; exact hl.dis i i' i1 (hsm i2 c1) i1' (hsm i2' c2) h1 h2
  · rw [hA7]
    constructor
    · rintro ⟨i, i0, hi, rfl⟩
      by_cases c : i = nb
      · subst c; exact .inl (by rw [FN, BN, hx0]; exact bw_pair hhl (by omega))
      · rw [Fo i c, Bo i c]; exact .inr ((hA _).mp ⟨i, i0, hsm hi c, rfl⟩)
    · rintro (rfl | h)
      · exact ⟨nb, hN1, Nat.lt_succ_self _, by rw [FN, BN, hx0]; exact (bw_pair hhl (by omega)).symm⟩
      · obtain ⟨i, i0, i1, rfl⟩ := (hA x).mpr h
        exact ⟨i, i0, Nat.lt_succ_of_lt i1, by rw [Fo i (by omega), Bo i (by omega)]⟩

end ConPanqueque.Lift.Blob

#print axioms ConPanqueque.Lift.Blob.blob_mk_wp
