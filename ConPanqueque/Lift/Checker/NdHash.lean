import ConPanqueque.Lift.Checker.ValsFlat

/-!
# the hash table of the nodes, as a function from slots to words

A node has a key (two words).  A key has a path of slots: the eight slots at its newest child, if it has one, then the slots from the home of its hash on, upwards without a wrap.
`NdH`: every filled slot holds a node, no node twice, every node is on the path of its key before any empty slot or is an application right behind its newer child (`Adj`), and the slots above `hn + cnt + 16` are empty.
Nothing here is about memory.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang ConPanqueque.Lift ConPanqueque.Lift.Vals

/-- The hash of a key. -/
def hsh (k : W × W) : W := ((k.1 * 11400714819323198485) ^^^ (k.1 * 11400714819323198485) >>> (29 : Nat) ^^^ k.2) * 14029467366897019727

/-- Four bits of the hash. -/
def htg (k : W × W) : W := hsh k >>> (27 : Nat) &&& 15

/-- The home slot, of `hn`. -/
def hom (k : W × W) (hn : Nat) : Nat := ((hsh k >>> (32 : Nat)).toNat * hn) / 2 ^ 32

theorem hom_lt (k : W × W) {hn : Nat} (h : 0 < hn) : hom k hn < hn := by
  have : (hsh k >>> (32 : Nat)).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (hsh k).isLt; omega
  exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right this h)

/-- The tag of a key. -/
def ktg (k : W × W) : W := k.2 >>> (32 : Nat)

/-- The newest child's id, or 0. -/
def kch (k : W × W) : Nat :=
  let lo := k.1.toNat % 2 ^ 32
  let hi := k.1.toNat / 2 ^ 32
  if 4 ≤ (ktg k).toNat ∧ (ktg k).toNat ≤ 7 then (if (ktg k).toNat = 7 then max (max lo hi) (k.2.toNat % 2 ^ 32) else max lo hi) else if (ktg k).toNat = 12 then hi else 0

/-- The first of the sixteen slots at the newest child.  (Not reducible: the unifier would count down from `2 ^ 31`.) -/
@[irreducible] def loc (k : W × W) : Nat := 2 * ((kch k - 2 ^ 31) / 16)

/-- **The path of a key.** -/
def path (k : W × W) (hn i : Nat) : Nat := if kch k = 0 then hom k hn + i else if i < 16 then loc k + i else hom k hn + (i - 16)

/-- What a slot holds for the node `n` with key `k`: its id (the address of its row) and the tag in the four bits below. -/
def enc (n : Nat) (k : W × W) : W := nw (2 ^ 31 + 16 * n) + htg k

theorem htg_lt (k : W × W) : (htg k).toNat < 16 := by
  have h : (htg k).toNat ≤ (15 : W).toNat := by unfold htg; rw [BitVec.toNat_and]; exact Nat.and_le_right
  have : (15 : W).toNat = 15 := rfl
  omega

theorem enc_nat {n : Nat} (h : n < 2 ^ 27) (k : W × W) : (enc n k).toNat = 2 ^ 31 + 16 * n + (htg k).toNat := by
  have a := htg_lt k
  unfold enc
  rw [BitVec.toNat_add, nw_toNat (by omega)]; omega

theorem enc_ne {n : Nat} (_ : 0 < n) (h : n < 2 ^ 27) (k : W × W) : enc n k ≠ 0 := fun e => by
  have := enc_nat h k; rw [e, show (0 : W).toNat = 0 from rfl] at this; omega

theorem enc_inj {n n' : Nat} (h : n < 2 ^ 27) (h' : n' < 2 ^ 27) {k k' : W × W} (e : enc n k = enc n' k') : n = n' ∧ htg k = htg k' := by
  have a := enc_nat h k; have b := enc_nat h' k'; rw [e] at a
  have := htg_lt k; have := htg_lt k'
  exact ⟨by omega, BitVec.eq_of_toNat_eq (by omega)⟩

/-- The node `n` is an application right behind its newer child: it need not be in the table. -/
def Adj (k : W × W) (n : Nat) : Prop := ktg k = 4 ∧ kch k + 16 = 2 ^ 31 + 16 * n

/-- **The table.** -/
structure NdH (sl : Nat → W) (key : Nat → W × W) (cnt hn : Nat) : Prop where
  val : ∀ j, sl j = 0 ∨ ∃ n, 0 < n ∧ n < cnt ∧ sl j = enc n (key n)
  inj : ∀ j j', sl j ≠ 0 → sl j = sl j' → j = j'
  all : ∀ n, 0 < n → n < cnt → Adj (key n) n ∨ ∃ i, (∀ i', i' < i → sl (path (key n) hn i') ≠ 0) ∧ sl (path (key n) hn i) = enc n (key n)
  top : ∀ j, hn + cnt + 16 ≤ j → sl j = 0
  cap : cnt ≤ 117440512
  hn0 : 0 < hn
  hle : cnt ≤ hn
  /-- no key twice -/
  uq : ∀ n n', 0 < n → n < cnt → 0 < n' → n' < cnt → key n = key n' → n = n'

section
variable {sl : Nat → W} {key : Nat → W × W} {cnt hn : Nat}

theorem NdH.empty {hn : Nat} (h : 0 < hn) (key : Nat → W × W) : NdH (fun _ => 0) key 1 hn :=
  ⟨fun _ => .inl rfl, fun _ _ h => absurd rfl h, fun _ _ _ => by omega, fun _ _ => rfl, by decide, h, by omega, fun _ _ _ _ _ _ _ => by omega⟩

/-- Filled slots one after the other are fewer than the nodes. -/
theorem NdH.run (h : NdH sl key cnt hn) (h1 : 0 < cnt) {a r : Nat} (hr : ∀ i, i < r → sl (a + i) ≠ 0) : r < cnt := by
  have hc := h.cap
  have g : ∀ i, i < r → 0 < ((sl (a + i)).toNat - 2 ^ 31) / 16 ∧ ((sl (a + i)).toNat - 2 ^ 31) / 16 < cnt := fun i hi => by
    rcases h.val (a + i) with e | ⟨n, n0, n1, e⟩
    · exact absurd e (hr i hi)
    · have := enc_nat (n := n) (by omega) (key n); rw [e, this]; have := htg_lt (key n); omega
  have ij : ∀ i j, i < r → j < r → ((sl (a + i)).toNat - 2 ^ 31) / 16 = ((sl (a + j)).toNat - 2 ^ 31) / 16 → i = j := fun i j hi hj e => by
    rcases h.val (a + i) with x | ⟨n, n0, n1, x⟩
    · exact absurd x (hr i hi)
    rcases h.val (a + j) with y | ⟨n', n0', n1', y⟩
    · exact absurd y (hr j hj)
    have p := enc_nat (n := n) (by omega) (key n); have q := enc_nat (n := n') (by omega) (key n')
    rw [x, y, p, q] at e
    have := htg_lt (key n); have := htg_lt (key n')
    obtain rfl : n = n' := by omega
    have := h.inj _ _ (hr i hi) (x.trans y.symm); omega
  have nd : ((List.range r).map fun i => ((sl (a + i)).toNat - 2 ^ 31) / 16).Nodup := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {i j} hi hj hne e => hne (ij i j (List.mem_range.1 hi) (List.mem_range.1 hj) e)) List.nodup_range)
  have := List.Nodup.length_le_of_subset nd (l₂ := (List.range (cnt - 1)).map (· + 1)) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := g i (List.mem_range.1 hi)
    exact List.mem_map.2 ⟨((sl (a + i)).toNat - 2 ^ 31) / 16 - 1, List.mem_range.2 (by omega), by omega⟩
  simp only [List.length_map, List.length_range] at this
  omega

/-- **A probe stays below `hn + cnt + 16`** while it finds filled slots. -/
theorem NdH.bound (h : NdH sl key cnt hn) (h1 : 0 < cnt) {k : W × W} (hk : kch k < 2 ^ 31 + 16 * cnt) {i : Nat} (hi : ∀ i', i' < i → sl (path k hn i') ≠ 0) : path k hn i < hn + cnt + 16 := by
  have hh := hom_lt k h.hn0
  have h8 := h.hle
  unfold path at hi ⊢
  by_cases c : kch k = 0
  · simp only [c, ite_true] at hi ⊢
    have := h.run h1 (a := hom k hn) (r := i) hi; omega
  · simp only [c, ite_false] at hi ⊢
    by_cases c2 : i < 16
    · rw [ite_eq_left c2]; unfold loc; omega
    · rw [ite_eq_right c2]
      have := h.run h1 (a := hom k hn) (r := i - 16) fun i' hi' => by
        have := hi (i' + 16) (by omega)
        rw [ite_eq_right (by omega), show i' + 16 - 16 = i' by omega] at this; exact this
      omega

/-- An empty slot on the path, and none of the nodes before it has the key, nor the one right behind the newer child: no node has it. -/
theorem NdH.miss (h : NdH sl key cnt hn) {k : W × W} {i : Nat} (hz : sl (path k hn i) = 0)
    (hi : ∀ i', i' < i → ∀ n, 0 < n → n < cnt → sl (path k hn i') = enc n (key n) → key n ≠ k) (ha : ∀ n, 0 < n → n < cnt → Adj k n → key n ≠ k) : ∀ n, 0 < n → n < cnt → key n ≠ k := fun n n0 n1 e => by
  rcases h.all n n0 n1 with q | ⟨j, j1, j2⟩
  · rw [e] at q; exact ha n n0 n1 q e
  rw [e] at j1
  rcases Nat.lt_trichotomy j i with x | x | x
  · exact hi j x n n0 n1 (by rw [← j2, e]) e
  · subst x; rw [e, hz] at j2; exact enc_ne n0 (Nat.lt_of_lt_of_le n1 (Nat.le_trans h.cap (by decide))) k j2.symm
  · exact j1 i x hz

/-- **Storing a new node** in the first empty slot of its path. -/
theorem NdH.put (h : NdH sl key cnt hn) (h1 : 0 < cnt) {k : W × W} (hk : kch k < 2 ^ 31 + 16 * cnt) {i : Nat} (hi : ∀ i', i' < i → sl (path k hn i') ≠ 0) (hz : sl (path k hn i) = 0)
    (hc : cnt < 117440512) (h8 : cnt < hn) (hu : ∀ n, 0 < n → n < cnt → key n ≠ k) : NdH (fun j => if j = path k hn i then enc cnt k else sl j) (fun n => if n = cnt then k else key n) (cnt + 1) hn := by
  have hb := h.bound h1 hk hi
  have e0 := enc_ne h1 (Nat.lt_trans hc (by decide)) k
  have kn : ∀ n, n < cnt → (if n = cnt then k else key n) = key n := fun n x => ite_eq_right (by omega)
  have old : ∀ j n, 0 < n → n < cnt → sl j = enc n (key n) → enc cnt k ≠ sl j := fun j n _ n1 e x => by
    have := (enc_inj (Nat.lt_trans hc (by decide)) (by omega) (x.trans e)).1; omega
  refine ⟨fun j => ?_, fun j j' a b => ?_, fun n n0 n1 => ?_, fun j hj => ?_, hc, h.hn0, h8, fun n n' a0 a1 b0 b1 e => ?_⟩
  · by_cases c : j = path k hn i
    · exact .inr ⟨cnt, h1, by omega, by simp only [c, ite_true]⟩
    · rcases h.val j with e | ⟨n, n0, n1, e⟩
      · exact .inl (by simp only [c, ite_false]; exact e)
      · exact .inr ⟨n, n0, by omega, by simp only [c, ite_false, kn n n1]; exact e⟩
  · by_cases c : j = path k hn i <;> by_cases c' : j' = path k hn i
    · rw [c, c']
    · simp only [c, c', ite_true, ite_false] at a b
      rcases h.val j' with e | ⟨n, n0, n1, e⟩
      · exact absurd (b.trans e) e0
      · exact absurd b (old j' n n0 n1 e)
    · simp only [c, c', ite_true, ite_false] at a b
      rcases h.val j with e | ⟨n, n0, n1, e⟩
      · exact absurd e a
      · exact absurd b.symm (old j n n0 n1 e)
    · simp only [c, c', ite_false] at a b; exact h.inj j j' a b
  · by_cases c : n = cnt
    · subst c
      simp only [ite_true]
      refine .inr ⟨i, fun i' x => ?_, ite_eq_left rfl⟩
      by_cases y : path k hn i' = path k hn i
      · simp only [y, ite_true]; exact e0
      · simp only [y, ite_false]; exact hi i' x
    · simp only [c, ite_false]
      refine (h.all n n0 (by omega)).imp id fun ⟨j, j1, j2⟩ => ?_
      refine ⟨j, fun i' x => ?_, ?_⟩
      · by_cases y : path (key n) hn i' = path k hn i
        · simp only [y, ite_true]; exact e0
        · simp only [y, ite_false]; exact j1 i' x
      · rw [ite_eq_right]
        · exact j2
        · intro y; rw [y, hz] at j2; exact enc_ne n0 (by omega) (key n) j2.symm
  · have c : j ≠ path k hn i := by omega
    simp only [c, ite_false]; exact h.top j (by omega)
  · by_cases c : n = cnt <;> by_cases c' : n' = cnt
    · rw [c, c']
    · simp only [c, c', ite_true, ite_false] at e; exact absurd e.symm (hu n' b0 (by omega))
    · simp only [c, c', ite_true, ite_false] at e; exact absurd e (hu n a0 (by omega))
    · simp only [c, c', ite_false] at e; exact h.uq n n' a0 (by omega) b0 (by omega) e

/-- **A new node right behind its newer child**: the slots stay. -/
theorem NdH.adj (h : NdH sl key cnt hn) {k : W × W} (ha : Adj k cnt) (hc : cnt < 117440512) (h8 : cnt < hn) (hu : ∀ n, 0 < n → n < cnt → key n ≠ k) : NdH sl (fun n => if n = cnt then k else key n) (cnt + 1) hn := by
  have kn : ∀ n, n < cnt → (if n = cnt then k else key n) = key n := fun n x => ite_eq_right (by omega)
  refine ⟨fun j => (h.val j).imp id fun ⟨n, n0, n1, e⟩ => ⟨n, n0, by omega, by simp only [kn n n1]; exact e⟩, h.inj, fun n n0 n1 => ?_, fun j hj => h.top j (by omega), hc, h.hn0, h8, fun n n' a0 a1 b0 b1 e => ?_⟩
  · by_cases c : n = cnt
    · subst c; simp only [ite_true]; exact .inl ha
    · simp only [c, ite_false]; exact h.all n n0 (by omega)
  · by_cases c : n = cnt <;> by_cases c' : n' = cnt
    · rw [c, c']
    · simp only [c, c', ite_true, ite_false] at e; exact absurd e.symm (hu n' b0 (by omega))
    · simp only [c, c', ite_true, ite_false] at e; exact absurd e (hu n a0 (by omega))
    · simp only [c, c', ite_false] at e; exact h.uq n n' a0 (by omega) b0 (by omega) e

/-- **The slots after a new node**: one more in the first empty slot of its path, or the same when it is right behind its newer child. -/
def SlNew (sl sl' : Nat → W) (cnt hn : Nat) (k : W × W) : Prop :=
  (∃ i, (∀ i', i' < i → sl (path k hn i') ≠ 0) ∧ sl (path k hn i) = 0 ∧ sl' = fun j => if j = path k hn i then enc cnt k else sl j) ∨ (sl' = sl ∧ Adj k cnt)

theorem NdH.new (h : NdH sl key cnt hn) (h1 : 0 < cnt) {sl' : Nat → W} {k : W × W} (hk : kch k < 2 ^ 31 + 16 * cnt) (hs : SlNew sl sl' cnt hn k) (hc : cnt < 117440512) (h8 : cnt < hn) (hu : ∀ n, 0 < n → n < cnt → key n ≠ k) :
    NdH sl' (fun n => if n = cnt then k else key n) (cnt + 1) hn := by
  rcases hs with ⟨i, i1, i2, rfl⟩ | ⟨rfl, ha⟩
  · exact h.put h1 hk i1 i2 hc h8 hu
  · exact h.adj ha hc h8 hu
end
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.NdH.put
#print axioms ConPanqueque.Lift.Nd.NdH.bound
