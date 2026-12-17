import ConPanqueque.T.MemoRep
import ConRon.Arena.Monad
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact
open ConPanqueque.V ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# The `instantiateList` memo as a direct-mapped cache

The twin's `instLC` is a direct-mapped cache (`ConRon.Arena.instLCacheIns`): a key `k` lives only in
cell `icSlot k`, one of `2^16`.  In memo region `instL`'s band (geometry `g`), cell `j` is four words:
the key's handle word and offset at `R + 16j`, `R + 16j + 8`, the answer's handle word and a tag at
`D + 16j`, `D + 16j + 8`.  The generation word `G` sits at `D + 16·2^16`.  A cell is live when its tag
is `G + 1`; every tag is at most `G + 1`, so bumping `G` empties the cache in one store.

`ICacheAt t g m`: every live cell holds an entry of `m` at its own slot, and every entry of `m` is held
live at its slot (offsets below `2^63`, so a key's two words determine it).
-/

namespace ConPanqueque.T

variable {σ : Type}

/-- The number of cells. -/
def icN : Nat := 2 ^ 16

/-- The slot multipliers (`pancake/checker_pool.pnk`, `ConRon.Arena.instLSlot`). -/
def icM1 : BitVec 64 := 11400714819323198485
def icM2 : BitVec 64 := 14313749767032793493

def icSlot (k : EIdx × Nat) : Nat := (instLSlot k).toNat

def icKey (g : VGeo) (j : Nat) : BitVec 64 := g.R + BitVec.ofNat 64 (16 * j)
def icVal (g : VGeo) (j : Nat) : BitVec 64 := g.D + BitVec.ofNat 64 (16 * j)
def icGen (g : VGeo) : BitVec 64 := g.D + BitVec.ofNat 64 (16 * icN)

/-- Where the cells sit in the band: inside `inR g`, no overflow. -/
def ICGeo (g : VGeo) : Prop :=
  g.C.toNat ≤ g.R.toNat ∧ g.R.toNat + 16 * icN ≤ g.D.toNat ∧ g.D.toNat + 16 * icN + 16 ≤ g.KH.toNat ∧
    g.KH.toNat + 8 * g.kcap < 2 ^ 64

/-- Cell `j`'s four words. -/
def ICell (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (j : Nat) (a b v tg : BitVec 64) : Prop :=
  t.memory (icKey g j) = .word a ∧ t.memory (icKey g j + 8) = .word b ∧
    t.memory (icVal g j) = .word v ∧ t.memory (icVal g j + 8) = .word tg

def ICacheAt (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (m : Std.HashMap (EIdx × Nat) EIdx) : Prop :=
  ICGeo g ∧
  (∀ j, j < icN → t.memaddrs (icKey g j) ∧ t.memaddrs (icKey g j + 8) ∧ t.memaddrs (icVal g j) ∧
    t.memaddrs (icVal g j + 8)) ∧
  t.memaddrs (icGen g) ∧
  ∃ G : Nat, G + 2 < 2 ^ 64 ∧ t.memory (icGen g) = .word (BitVec.ofNat 64 G) ∧
    (∀ j, j < icN → ∃ a b v tg, ICell t g j a b v tg ∧ tg.toNat ≤ G + 1 ∧
      (tg = BitVec.ofNat 64 (G + 1) → ∃ k r, icSlot k = j ∧ k.2 < 2 ^ 63 ∧ m[k]? = some r ∧
        a = Enc.idxW k.1 ∧ b = BitVec.ofNat 64 k.2 ∧ v = Enc.idxW r)) ∧
    (∀ k r, m[k]? = some r → k.2 < 2 ^ 63 ∧
      ICell t g (icSlot k) (Enc.idxW k.1) (BitVec.ofNat 64 k.2) (Enc.idxW r) (BitVec.ofNat 64 (G + 1)))

/-! ## Arithmetic -/

theorem icSlot_lt (k : EIdx × Nat) : icSlot k < icN := by
  unfold icSlot instLSlot icN
  have := (((k.1.word.toUInt64 * 11400714819323198485) ^^^ (k.2.toUInt64 * 14313749767032793493))).toNat_lt
  rw [UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod]
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- The slot word the Pancake code computes is the twin's slot. -/
theorem slotW_eq (h : EIdx) (d : Nat) :
    ((Enc.idxW h * icM1) ^^^ (BitVec.ofNat 64 d * icM2)) >>> (48 : Nat) = BitVec.ofNat 64 (icSlot (h, d)) := by
  have e : ∀ x : UInt64, BitVec.ofNat 64 x.toNat = x.toBitVec := fun x => by simp
  unfold icSlot
  rw [e]
  unfold instLSlot Enc.idxW icM1 icM2
  simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_xor, UInt64.toBitVec_mul]
  rfl

theorem off_eq (j : Nat) (hj : j < icN) : BitVec.ofNat 64 j <<< (4 : Nat) = BitVec.ofNat 64 (16 * j) := by
  apply BitVec.eq_of_toNat_eq
  unfold icN at hj
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  omega

/-! ## Addresses -/

theorem tn_add (a : BitVec 64) (n : Nat) (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem tn_add8 (a : BitVec 64) (h : a.toNat + 8 < 2 ^ 64) : (a + 8).toNat = a.toNat + 8 :=
  tn_add a 8 h

theorem icKey_tn {g : VGeo} (hg : ICGeo g) {j : Nat} (hj : j < icN) :
    (icKey g j).toNat = g.R.toNat + 16 * j := tn_add _ _ (by unfold ICGeo at hg; omega)

theorem icKey8_tn {g : VGeo} (hg : ICGeo g) {j : Nat} (hj : j < icN) :
    (icKey g j + 8).toNat = g.R.toNat + 16 * j + 8 := by
  rw [tn_add8 _ (by rw [icKey_tn hg hj]; unfold ICGeo at hg; omega), icKey_tn hg hj]

theorem icVal_tn {g : VGeo} (hg : ICGeo g) {j : Nat} (hj : j < icN) :
    (icVal g j).toNat = g.D.toNat + 16 * j := tn_add _ _ (by unfold ICGeo at hg; omega)

theorem icVal8_tn {g : VGeo} (hg : ICGeo g) {j : Nat} (hj : j < icN) :
    (icVal g j + 8).toNat = g.D.toNat + 16 * j + 8 := by
  rw [tn_add8 _ (by rw [icVal_tn hg hj]; unfold ICGeo at hg; omega), icVal_tn hg hj]

theorem icGen_tn {g : VGeo} (hg : ICGeo g) : (icGen g).toNat = g.D.toNat + 16 * icN :=
  tn_add _ _ (by unfold ICGeo at hg; omega)

theorem inR_icKey {g : VGeo} (hg : ICGeo g) {j : Nat} (hj : j < icN) : inR g (icKey g j) := by
  unfold inR; rw [icKey_tn hg hj]; unfold ICGeo at hg; omega
theorem inR_icKey8 {g : VGeo} (hg : ICGeo g) {j : Nat} (hj : j < icN) : inR g (icKey g j + 8) := by
  unfold inR; rw [icKey8_tn hg hj]; unfold ICGeo at hg; omega
theorem inR_icVal {g : VGeo} (hg : ICGeo g) {j : Nat} (hj : j < icN) : inR g (icVal g j) := by
  unfold inR; rw [icVal_tn hg hj]; unfold ICGeo at hg; omega
theorem inR_icVal8 {g : VGeo} (hg : ICGeo g) {j : Nat} (hj : j < icN) : inR g (icVal g j + 8) := by
  unfold inR; rw [icVal8_tn hg hj]; unfold ICGeo at hg; omega
theorem inR_icGen {g : VGeo} (hg : ICGeo g) : inR g (icGen g) := by
  unfold inR; rw [icGen_tn hg]; unfold ICGeo at hg; omega

/-! ## Frame -/

theorem icacheAt_frame {t u : PanSemStateFiniteExact 64 σ} {g : VGeo} {m : Std.HashMap (EIdx × Nat) EIdx}
    (h : ICacheAt t g m) (hm : ∀ c, inR g c → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs) :
    ICacheAt u g m := by
  obtain ⟨hg, hA, hGA, G, hG, hGw, hcell, hent⟩ := h
  have hc : ∀ j a b v tg, j < icN → ICell t g j a b v tg → ICell u g j a b v tg := by
    intro j a b v tg hj ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [hm _ (inR_icKey hg hj)]; exact h1, by rw [hm _ (inR_icKey8 hg hj)]; exact h2,
      by rw [hm _ (inR_icVal hg hj)]; exact h3, by rw [hm _ (inR_icVal8 hg hj)]; exact h4⟩
  refine ⟨hg, fun j hj => by rw [hd]; exact hA j hj, by rw [hd]; exact hGA, G, hG,
    by rw [hm _ (inR_icGen hg)]; exact hGw, fun j hj => ?_, fun k r hk => ?_⟩
  · obtain ⟨a, b, v, tg, hC, hle, hlive⟩ := hcell j hj
    exact ⟨a, b, v, tg, hc j a b v tg hj hC, hle, hlive⟩
  · obtain ⟨hk2, hC⟩ := hent k r hk
    exact ⟨hk2, hc _ _ _ _ _ (icSlot_lt k) hC⟩

theorem icacheAt_of_eq {t u : PanSemStateFiniteExact 64 σ} {g : VGeo} {m : Std.HashMap (EIdx × Nat) EIdx}
    (h : ICacheAt t g m) (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) : ICacheAt u g m :=
  icacheAt_frame h (fun _ _ => by rw [hm]) hd

end ConPanqueque.T
