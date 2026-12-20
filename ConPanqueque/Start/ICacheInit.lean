import ConPanqueque.Start.InitMem
import ConPanqueque.T.ICache
import ConPanqueque.T.OCache
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact
open ConRon.Arena ConPanqueque.V ConPanqueque.T ConPanqueque.Code

/-!
# The `instantiateList` cache at boot

Memo region `instL` (index 1) reads zero in its rows and derived words: the boot image writes nothing there
(`clear_icache`), so every cell's tag and the generation word are `0` — the empty cache.
-/

namespace ConPanqueque.Start

variable {σ : Type}
set_option maxRecDepth 100000

/-- The `instL` memo band's rows and derived words are not written by the boot image. -/
theorem clear_icache : ∀ p ∈ initL,
    ¬ (base + bandO (38 + 1) + 24 + 8 * gN ≤ p.1.toNat ∧ p.1.toNat < base + bandO (38 + 1) + 24 + 8 * gN + 32 * gCap + 2048) := by
  decide +kernel

theorem icacheAt_init {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (b0 : Nat) :
    ICacheAt (tI t) (geoAt (bandO (38 + 1)) b0) (∅ : Std.HashMap (EIdx × Nat) EIdx) := by
  have hg : ICGeo (geoAt (bandO (38 + 1)) b0) := by
    unfold ICGeo icN; refine ⟨by addr_tac, by addr_tac, by addr_tac, by addr_tac⟩
  have tR : (geoAt (bandO (38 + 1)) b0).R.toNat = base + bandO (38 + 1) + 24 + 8 * gN := by addr_tac
  have tD : (geoAt (bandO (38 + 1)) b0).D.toNat = base + bandO (38 + 1) + 24 + 8 * gN + 16 * gCap + 2048 := by addr_tac
  have z : ∀ a : BitVec 64, a.toNat % 8 = 0 → base + bandO (38 + 1) + 24 + 8 * gN ≤ a.toNat →
      a.toNat < base + bandO (38 + 1) + 24 + 8 * gN + 32 * gCap + 2048 → (tI t).memaddrs a ∧ (tI t).memory a = .word 0 :=
    fun a h0 h1 h2 => tI_out hm a h0
      (by simp only [base, bandO, M0, TW, T0, gN, gB, gCap] at h1 ⊢; omega)
      (by simp only [base, bandO, M0, TW, T0, gN, gB, gCap, SZ, H0, A0, E0, ENw, TWA, HNw] at h2 ⊢; omega)
      (fun p hp e => clear_icache p hp ⟨by rw [e]; exact h1, by rw [e]; exact h2⟩)
  have cN : gCap = 2 ^ 26 := rfl
  have aR : (base + bandO (38 + 1) + 24 + 8 * gN) % 8 = 0 := by decide
  obtain ⟨X, tR', tD', aX, zX⟩ : ∃ X, (geoAt (bandO (38 + 1)) b0).R.toNat = X ∧
      (geoAt (bandO (38 + 1)) b0).D.toNat = X + 16 * gCap + 2048 ∧ X % 8 = 0 ∧
      ∀ a : BitVec 64, a.toNat % 8 = 0 → X ≤ a.toNat → a.toNat < X + 32 * gCap + 2048 →
        (tI t).memaddrs a ∧ (tI t).memory a = .word 0 := ⟨_, tR, tD, aR, z⟩
  clear z tR tD aR
  have hK : ∀ j, j < icN → (tI t).memaddrs (icKey (geoAt (bandO (38 + 1)) b0) j) ∧
      (tI t).memory (icKey (geoAt (bandO (38 + 1)) b0) j) = .word 0 := fun j hj => by
    have e := icKey_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tR']; omega) (by rw [e, tR']; omega) (by rw [e, tR', cN]; omega)
  have hK8 : ∀ j, j < icN → (tI t).memaddrs (icKey (geoAt (bandO (38 + 1)) b0) j + 8) ∧
      (tI t).memory (icKey (geoAt (bandO (38 + 1)) b0) j + 8) = .word 0 := fun j hj => by
    have e := icKey8_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tR']; omega) (by rw [e, tR']; omega) (by rw [e, tR', cN]; omega)
  have hV : ∀ j, j < icN → (tI t).memaddrs (icVal (geoAt (bandO (38 + 1)) b0) j) ∧
      (tI t).memory (icVal (geoAt (bandO (38 + 1)) b0) j) = .word 0 := fun j hj => by
    have e := icVal_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tD']; omega) (by rw [e, tD']; omega) (by rw [e, tD', cN]; omega)
  have hV8 : ∀ j, j < icN → (tI t).memaddrs (icVal (geoAt (bandO (38 + 1)) b0) j + 8) ∧
      (tI t).memory (icVal (geoAt (bandO (38 + 1)) b0) j + 8) = .word 0 := fun j hj => by
    have e := icVal8_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tD']; omega) (by rw [e, tD']; omega) (by rw [e, tD', cN]; omega)
  have hGn : (tI t).memaddrs (icGen (geoAt (bandO (38 + 1)) b0)) ∧
      (tI t).memory (icGen (geoAt (bandO (38 + 1)) b0)) = .word 0 := by
    have e := icGen_tn hg; unfold icN at e
    exact zX _ (by rw [e, tD']; omega) (by rw [e, tD']; omega) (by rw [e, tD', cN]; omega)
  refine ⟨hg, fun j hj => ⟨(hK j hj).1, (hK8 j hj).1, (hV j hj).1, (hV8 j hj).1⟩, hGn.1, 0, by decide,
    by rw [hGn.2]; rfl, fun j hj => ⟨0, 0, 0, 0, ⟨(hK j hj).2, (hK8 j hj).2, (hV j hj).2, (hV8 j hj).2⟩,
      by decide, fun h => absurd h (by decide)⟩, fun k r hk => by simp at hk⟩

/-- The `od` memo band's rows and derived words are not written by the boot image. -/
theorem clear_ocache : ∀ p ∈ initL,
    ¬ (base + bandO (38 + 37) + 24 + 8 * gN ≤ p.1.toNat ∧ p.1.toNat < base + bandO (38 + 37) + 24 + 8 * gN + 32 * gCap + 2048) := by
  decide +kernel

theorem icacheAt_init37 {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (b0 : Nat) :
    ICacheAt (tI t) (geoAt (bandO (38 + 37)) b0) (∅ : Std.HashMap (EIdx × Nat) EIdx) := by
  have hg : ICGeo (geoAt (bandO (38 + 37)) b0) := by
    unfold ICGeo icN; refine ⟨by addr_tac, by addr_tac, by addr_tac, by addr_tac⟩
  have tR : (geoAt (bandO (38 + 37)) b0).R.toNat = base + bandO (38 + 37) + 24 + 8 * gN := by addr_tac
  have tD : (geoAt (bandO (38 + 37)) b0).D.toNat = base + bandO (38 + 37) + 24 + 8 * gN + 16 * gCap + 2048 := by addr_tac
  have z : ∀ a : BitVec 64, a.toNat % 8 = 0 → base + bandO (38 + 37) + 24 + 8 * gN ≤ a.toNat →
      a.toNat < base + bandO (38 + 37) + 24 + 8 * gN + 32 * gCap + 2048 → (tI t).memaddrs a ∧ (tI t).memory a = .word 0 :=
    fun a h0 h1 h2 => tI_out hm a h0
      (by simp only [base, bandO, M0, TW, T0, gN, gB, gCap] at h1 ⊢; omega)
      (by simp only [base, bandO, M0, TW, T0, gN, gB, gCap, SZ, H0, A0, E0, ENw, TWA, HNw] at h2 ⊢; omega)
      (fun p hp e => clear_ocache p hp ⟨by rw [e]; exact h1, by rw [e]; exact h2⟩)
  have cN : gCap = 2 ^ 26 := rfl
  have aR : (base + bandO (38 + 37) + 24 + 8 * gN) % 8 = 0 := by decide
  obtain ⟨X, tR', tD', aX, zX⟩ : ∃ X, (geoAt (bandO (38 + 37)) b0).R.toNat = X ∧
      (geoAt (bandO (38 + 37)) b0).D.toNat = X + 16 * gCap + 2048 ∧ X % 8 = 0 ∧
      ∀ a : BitVec 64, a.toNat % 8 = 0 → X ≤ a.toNat → a.toNat < X + 32 * gCap + 2048 →
        (tI t).memaddrs a ∧ (tI t).memory a = .word 0 := ⟨_, tR, tD, aR, z⟩
  clear z tR tD aR
  have hK : ∀ j, j < icN → (tI t).memaddrs (icKey (geoAt (bandO (38 + 37)) b0) j) ∧
      (tI t).memory (icKey (geoAt (bandO (38 + 37)) b0) j) = .word 0 := fun j hj => by
    have e := icKey_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tR']; omega) (by rw [e, tR']; omega) (by rw [e, tR', cN]; omega)
  have hK8 : ∀ j, j < icN → (tI t).memaddrs (icKey (geoAt (bandO (38 + 37)) b0) j + 8) ∧
      (tI t).memory (icKey (geoAt (bandO (38 + 37)) b0) j + 8) = .word 0 := fun j hj => by
    have e := icKey8_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tR']; omega) (by rw [e, tR']; omega) (by rw [e, tR', cN]; omega)
  have hV : ∀ j, j < icN → (tI t).memaddrs (icVal (geoAt (bandO (38 + 37)) b0) j) ∧
      (tI t).memory (icVal (geoAt (bandO (38 + 37)) b0) j) = .word 0 := fun j hj => by
    have e := icVal_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tD']; omega) (by rw [e, tD']; omega) (by rw [e, tD', cN]; omega)
  have hV8 : ∀ j, j < icN → (tI t).memaddrs (icVal (geoAt (bandO (38 + 37)) b0) j + 8) ∧
      (tI t).memory (icVal (geoAt (bandO (38 + 37)) b0) j + 8) = .word 0 := fun j hj => by
    have e := icVal8_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tD']; omega) (by rw [e, tD']; omega) (by rw [e, tD', cN]; omega)
  have hGn : (tI t).memaddrs (icGen (geoAt (bandO (38 + 37)) b0)) ∧
      (tI t).memory (icGen (geoAt (bandO (38 + 37)) b0)) = .word 0 := by
    have e := icGen_tn hg; unfold icN at e
    exact zX _ (by rw [e, tD']; omega) (by rw [e, tD']; omega) (by rw [e, tD', cN]; omega)
  refine ⟨hg, fun j hj => ⟨(hK j hj).1, (hK8 j hj).1, (hV j hj).1, (hV8 j hj).1⟩, hGn.1, 0, by decide,
    by rw [hGn.2]; rfl, fun j hj => ⟨0, 0, 0, 0, ⟨(hK j hj).2, (hK8 j hj).2, (hV j hj).2, (hV8 j hj).2⟩,
      by decide, fun h => absurd h (by decide)⟩, fun k r hk => by simp at hk⟩

/-- The `instLP` memo band's rows and derived words are not written by the boot image. -/
theorem clear_lpcache : ∀ p ∈ initL,
    ¬ (base + bandO (38 + 5) + 24 + 8 * gN ≤ p.1.toNat ∧ p.1.toNat < base + bandO (38 + 5) + 24 + 8 * gN + 32 * gCap + 2048) := by
  decide +kernel

theorem icacheAt_init5 {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (b0 : Nat) :
    ICacheAt (tI t) (geoAt (bandO (38 + 5)) b0) (∅ : Std.HashMap (EIdx × Nat) EIdx) := by
  have hg : ICGeo (geoAt (bandO (38 + 5)) b0) := by
    unfold ICGeo icN; refine ⟨by addr_tac, by addr_tac, by addr_tac, by addr_tac⟩
  have tR : (geoAt (bandO (38 + 5)) b0).R.toNat = base + bandO (38 + 5) + 24 + 8 * gN := by addr_tac
  have tD : (geoAt (bandO (38 + 5)) b0).D.toNat = base + bandO (38 + 5) + 24 + 8 * gN + 16 * gCap + 2048 := by addr_tac
  have z : ∀ a : BitVec 64, a.toNat % 8 = 0 → base + bandO (38 + 5) + 24 + 8 * gN ≤ a.toNat →
      a.toNat < base + bandO (38 + 5) + 24 + 8 * gN + 32 * gCap + 2048 → (tI t).memaddrs a ∧ (tI t).memory a = .word 0 :=
    fun a h0 h1 h2 => tI_out hm a h0
      (by simp only [base, bandO, M0, TW, T0, gN, gB, gCap] at h1 ⊢; omega)
      (by simp only [base, bandO, M0, TW, T0, gN, gB, gCap, SZ, H0, A0, E0, ENw, TWA, HNw] at h2 ⊢; omega)
      (fun p hp e => clear_lpcache p hp ⟨by rw [e]; exact h1, by rw [e]; exact h2⟩)
  have cN : gCap = 2 ^ 26 := rfl
  have aR : (base + bandO (38 + 5) + 24 + 8 * gN) % 8 = 0 := by decide
  obtain ⟨X, tR', tD', aX, zX⟩ : ∃ X, (geoAt (bandO (38 + 5)) b0).R.toNat = X ∧
      (geoAt (bandO (38 + 5)) b0).D.toNat = X + 16 * gCap + 2048 ∧ X % 8 = 0 ∧
      ∀ a : BitVec 64, a.toNat % 8 = 0 → X ≤ a.toNat → a.toNat < X + 32 * gCap + 2048 →
        (tI t).memaddrs a ∧ (tI t).memory a = .word 0 := ⟨_, tR, tD, aR, z⟩
  clear z tR tD aR
  have hK : ∀ j, j < icN → (tI t).memaddrs (icKey (geoAt (bandO (38 + 5)) b0) j) ∧
      (tI t).memory (icKey (geoAt (bandO (38 + 5)) b0) j) = .word 0 := fun j hj => by
    have e := icKey_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tR']; omega) (by rw [e, tR']; omega) (by rw [e, tR', cN]; omega)
  have hK8 : ∀ j, j < icN → (tI t).memaddrs (icKey (geoAt (bandO (38 + 5)) b0) j + 8) ∧
      (tI t).memory (icKey (geoAt (bandO (38 + 5)) b0) j + 8) = .word 0 := fun j hj => by
    have e := icKey8_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tR']; omega) (by rw [e, tR']; omega) (by rw [e, tR', cN]; omega)
  have hV : ∀ j, j < icN → (tI t).memaddrs (icVal (geoAt (bandO (38 + 5)) b0) j) ∧
      (tI t).memory (icVal (geoAt (bandO (38 + 5)) b0) j) = .word 0 := fun j hj => by
    have e := icVal_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tD']; omega) (by rw [e, tD']; omega) (by rw [e, tD', cN]; omega)
  have hV8 : ∀ j, j < icN → (tI t).memaddrs (icVal (geoAt (bandO (38 + 5)) b0) j + 8) ∧
      (tI t).memory (icVal (geoAt (bandO (38 + 5)) b0) j + 8) = .word 0 := fun j hj => by
    have e := icVal8_tn hg hj; unfold icN at hj
    exact zX _ (by rw [e, tD']; omega) (by rw [e, tD']; omega) (by rw [e, tD', cN]; omega)
  have hGn : (tI t).memaddrs (icGen (geoAt (bandO (38 + 5)) b0)) ∧
      (tI t).memory (icGen (geoAt (bandO (38 + 5)) b0)) = .word 0 := by
    have e := icGen_tn hg; unfold icN at e
    exact zX _ (by rw [e, tD']; omega) (by rw [e, tD']; omega) (by rw [e, tD', cN]; omega)
  refine ⟨hg, fun j hj => ⟨(hK j hj).1, (hK8 j hj).1, (hV j hj).1, (hV8 j hj).1⟩, hGn.1, 0, by decide,
    by rw [hGn.2]; rfl, fun j hj => ⟨0, 0, 0, 0, ⟨(hK j hj).2, (hK8 j hj).2, (hV j hj).2, (hV8 j hj).2⟩,
      by decide, fun h => absurd h (by decide)⟩, fun k r hk => by simp at hk⟩

theorem ocacheAt_init {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (b0 : Nat) :
    OCacheAt (tI t) (geoAt (bandO (38 + 37)) b0) (∅ : Std.HashMap EIdx Nat) :=
  ocacheAt_of_icache (icacheAt_init37 hm b0) rfl

end ConPanqueque.Start
