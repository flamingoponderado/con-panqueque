import ConPanqueque.T.ICache
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact
open ConPanqueque.V ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# The open-depth memo as a direct-mapped cache

The twin's `odC` is a direct-mapped cache (`ConRon.Arena.odCacheIns`): a key `k` lives only in cell
`ocSlot k`, one of `2^16` — the `instantiateList` cache's slot of `(k, 0)`.  In memo region `od`'s band
(geometry `g`, the cells of `T/ICache.lean`), cell `j` is three words: the key's handle word at `R + 16j`,
the answer and a tag at `D + 16j`, `D + 16j + 8`.  The generation word `G` sits at `D + 16·2^16`.  A cell is
live when its tag is `G + 1`; every tag is at most `G + 1`, so bumping `G` empties the cache in one store.

`OCacheAt t g m`: every live cell holds an entry of `m` at its own slot, and every entry of `m` is held
live at its slot (answers below `2^63`).
-/

namespace ConPanqueque.T

variable {σ : Type}

def ocSlot (k : EIdx) : Nat := icSlot (k, 0)

theorem ocSlot_lt (k : EIdx) : ocSlot k < icN := icSlot_lt _

theorem odSlot_eq (k : EIdx) : odSlot k = instLSlot (k, 0) := by
  unfold odSlot instLSlot
  simp

/-- Cell `j`'s three words. -/
def OCell (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (j : Nat) (a v tg : BitVec 64) : Prop :=
  t.memory (icKey g j) = .word a ∧ t.memory (icVal g j) = .word v ∧ t.memory (icVal g j + 8) = .word tg

def OCacheAt (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (m : Std.HashMap EIdx Nat) : Prop :=
  ICGeo g ∧
  (∀ j, j < icN → t.memaddrs (icKey g j) ∧ t.memaddrs (icVal g j) ∧ t.memaddrs (icVal g j + 8)) ∧
  t.memaddrs (icGen g) ∧
  ∃ G : Nat, G + 2 < 2 ^ 64 ∧ t.memory (icGen g) = .word (BitVec.ofNat 64 G) ∧
    (∀ j, j < icN → ∃ a v tg, OCell t g j a v tg ∧ tg.toNat ≤ G + 1 ∧
      (tg = BitVec.ofNat 64 (G + 1) → ∃ k r, ocSlot k = j ∧ m[k]? = some r ∧ r < 2 ^ 63 ∧
        a = Enc.idxW k ∧ v = BitVec.ofNat 64 r)) ∧
    (∀ k r, m[k]? = some r → r < 2 ^ 63 ∧
      OCell t g (ocSlot k) (Enc.idxW k) (BitVec.ofNat 64 r) (BitVec.ofNat 64 (G + 1)))

theorem ocacheAt_frame {t u : PanSemStateFiniteExact 64 σ} {g : VGeo} {m : Std.HashMap EIdx Nat}
    (h : OCacheAt t g m) (hm : ∀ c, inR g c → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs) :
    OCacheAt u g m := by
  obtain ⟨hg, hA, hGA, G, hG, hGw, hcell, hent⟩ := h
  have hc : ∀ j a v tg, j < icN → OCell t g j a v tg → OCell u g j a v tg := by
    intro j a v tg hj ⟨h1, h3, h4⟩
    exact ⟨by rw [hm _ (inR_icKey hg hj)]; exact h1,
      by rw [hm _ (inR_icVal hg hj)]; exact h3, by rw [hm _ (inR_icVal8 hg hj)]; exact h4⟩
  refine ⟨hg, fun j hj => by rw [hd]; exact hA j hj, by rw [hd]; exact hGA, G, hG,
    by rw [hm _ (inR_icGen hg)]; exact hGw, fun j hj => ?_, fun k r hk => ?_⟩
  · obtain ⟨a, v, tg, hC, hle, hlive⟩ := hcell j hj
    exact ⟨a, v, tg, hc j a v tg hj hC, hle, hlive⟩
  · obtain ⟨hk2, hC⟩ := hent k r hk
    exact ⟨hk2, hc _ _ _ _ (ocSlot_lt k) hC⟩

/-- A band that holds the `instantiateList` cell geometry, with the right words, holds the empty open-depth
cache. -/
theorem ocacheAt_of_icache {t : PanSemStateFiniteExact 64 σ} {g : VGeo} {m : Std.HashMap (EIdx × Nat) EIdx}
    (h : ICacheAt t g m) (hm : m = ∅) : OCacheAt t g ∅ := by
  subst hm
  obtain ⟨hg, hA, hGA, G, hG, hGw, hcell, _⟩ := h
  refine ⟨hg, fun j hj => ⟨(hA j hj).1, (hA j hj).2.2.1, (hA j hj).2.2.2⟩, hGA, G, hG, hGw, fun j hj => ?_,
    fun k r hk => by simp at hk⟩
  obtain ⟨a, b, v, tg, ⟨c1, _, c3, c4⟩, hle, hlive⟩ := hcell j hj
  refine ⟨a, v, tg, ⟨c1, c3, c4⟩, hle, fun ht => ?_⟩
  obtain ⟨k, r, _, _, hk, _⟩ := hlive ht
  simp at hk

end ConPanqueque.T
