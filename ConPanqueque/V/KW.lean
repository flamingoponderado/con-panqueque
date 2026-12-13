import ConPanqueque.V.Two
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic

/-!
# The app tables' side keys (`DESIGN-APPKEYS.md`)

An app table keeps, beside its slot array, a side array of keys at the top of its key heap: with `m` the
mask word at `C + 16`, entry `j ≤ m` is two words at `W + 16j`, `W = KH + 8·kcap − 16·(m + 1)`. `KW t g`
says the side array agrees with the table: every live slot naming row `v − 1` has, at `W + 16j`, that
row's two key words. It reads memory only, so it is kept by any step leaving the table's region alone
(`kw_frame`), and a table whose live slots are all zero satisfies it (`kw_of_zero`).
-/

namespace ConPanqueque.V

/-- The side array's base for mask `m`. -/
def kwBase (g : VGeo) (m : Nat) : BitVec 64 :=
  g.KH + BitVec.ofNat 64 (8 * g.kcap) - BitVec.ofNat 64 (16 * (m + 1))

section
variable {σ : Type}

/-- Row `i`'s key: length word 2, key pointer `P`, and the two words there are `k0`, `k1`. -/
def RowKey2 (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (i : Nat) (k0 k1 : BitVec 64) : Prop :=
  ∃ P, t.memory (g.R + BitVec.ofNat 64 (16 * i)) = .word P ∧
    t.memory (g.R + BitVec.ofNat 64 (16 * i) + 8) = .word 2 ∧
    t.memory P = .word k0 ∧ t.memory (P + 8) = .word k1

/-- The side array at `W` agrees with `g`'s slots `0..m`: addressable, and every non-zero slot's row key there. -/
def KWat (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (W : BitVec 64) (m : Nat) : Prop :=
  (∀ j, j ≤ m → t.memaddrs (W + BitVec.ofNat 64 (16 * j)) ∧ t.memaddrs (W + BitVec.ofNat 64 (16 * j) + 8)) ∧
    ∀ j (w : BitVec 64), j ≤ m → t.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word w → w ≠ 0 →
      ∃ k0 k1, RowKey2 t g (w.toNat - 1) k0 k1 ∧
        t.memory (W + BitVec.ofNat 64 (16 * j)) = .word k0 ∧
        t.memory (W + BitVec.ofNat 64 (16 * j) + 8) = .word k1

/-- The side keys of table `g` agree with its live slots. -/
def KW (t : PanSemStateFiniteExact 64 σ) (g : VGeo) : Prop :=
  ∃ m : Nat, t.memory (g.C + 16) = .word (BitVec.ofNat 64 m) ∧ m < g.n ∧
    g.D.toNat + 16 * g.cap + 16 * (m + 1) ≤ g.KH.toNat + 8 * g.kcap ∧
    (∃ T : BitVec 64, t.memory (g.C + 8) = .word T ∧ T.toNat ≤ (kwBase g m).toNat) ∧
    KWat t g (kwBase g m) m

theorem kwat_congr {t u : PanSemStateFiniteExact 64 σ} {g : VGeo} {W : BitVec 64} {m : Nat} (h : KWat t g W m)
    (hm : ∀ c, u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs) : KWat u g W m := by
  obtain ⟨hadd, hk⟩ := h
  refine ⟨fun j hj => by rw [hd]; exact hadd j hj, fun j w hj hs hv => ?_⟩
  obtain ⟨k0, k1, ⟨P, a1, a2, a3, a4⟩, b1, b2⟩ := hk j w hj (by rw [← hm]; exact hs) hv
  exact ⟨k0, k1, ⟨P, by rw [hm]; exact a1, by rw [hm]; exact a2, by rw [hm]; exact a3, by rw [hm]; exact a4⟩,
    by rw [hm]; exact b1, by rw [hm]; exact b2⟩

/-- `KW` reads memory only: kept when every word it reads is unchanged. -/
theorem kw_congr {t u : PanSemStateFiniteExact 64 σ} {g : VGeo} (h : KW t g)
    (hm : ∀ c, u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs) : KW u g := by
  obtain ⟨m, hmw, hmn, hroom, ⟨T, hT, hTle⟩, hk⟩ := h
  exact ⟨m, by rw [hm]; exact hmw, hmn, hroom, ⟨T, by rw [hm]; exact hT, hTle⟩, kwat_congr hk hm hd⟩

/-- Every live slot zero (the mask word and top as stated): `KW` holds. -/
theorem kw_of_zero {t : PanSemStateFiniteExact 64 σ} {g : VGeo} (m : Nat)
    (hmw : t.memory (g.C + 16) = .word (BitVec.ofNat 64 m)) (hmn : m < g.n)
    (hroom : g.D.toNat + 16 * g.cap + 16 * (m + 1) ≤ g.KH.toNat + 8 * g.kcap)
    (hT : ∃ T : BitVec 64, t.memory (g.C + 8) = .word T ∧ T.toNat ≤ (kwBase g m).toNat)
    (hadd : ∀ j, j ≤ m → t.memaddrs (kwBase g m + BitVec.ofNat 64 (16 * j)) ∧
      t.memaddrs (kwBase g m + BitVec.ofNat 64 (16 * j) + 8))
    (hz : ∀ j, j ≤ m → t.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word 0) : KW t g := by
  refine ⟨m, hmw, hmn, hroom, hT, hadd, fun j w hj hs hv => ?_⟩
  rw [hz j hj] at hs
  injection hs with e
  exact absurd e.symm hv

end

end ConPanqueque.V
