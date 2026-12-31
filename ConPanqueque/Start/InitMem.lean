import ConPanqueque.Start.Image
import ConPanqueque.Start.Empty

/-! # Memory after the initial stores

`InitMem t`: the harness's mapping, every aligned word of the region `[base, base + SZ)` addressable
and zero.  After `storesP initL` (`tI t`), a listed address holds its word, any other address in the
region holds zero.  From that, every table's descriptor (`DescV`) and its empty or one-row contents
(`EmptyMem`, `OneMem`). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact
open ConRon.Arena ConPanqueque.V ConPanqueque.T ConPanqueque.Code

namespace ConPanqueque.Start

variable {σ : Type}

set_option maxRecDepth 100000

def SZ : Nat := H0 + 8 * HNw

/-- The extent in MiB: `pancake/ffi_checker.c`'s `PNK_LAYOUT_MIB` must be this number. -/
theorem SZ_mib : SZ = 2826256 * 2 ^ 20 := by decide

structure InitMem (t : PanSemStateFiniteExact 64 σ) : Prop where
  zero : ∀ a : BitVec 64, a.toNat % 8 = 0 → base ≤ a.toNat → a.toNat < base + SZ →
    t.memaddrs a ∧ t.memory a = .word 0

def tI (t : PanSemStateFiniteExact 64 σ) : PanSemStateFiniteExact 64 σ := { t with memory := updL t.memory initL }

theorem tI_in {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (a w : BitVec 64) (hal : a.toNat % 8 = 0)
    (h1 : base ≤ a.toNat) (h2 : a.toNat < base + SZ) (h : (a, w) ∈ initL) :
    (tI t).memaddrs a ∧ (tI t).memory a = .word w :=
  ⟨(hm.zero a hal h1 h2).1, updL_mem _ _ _ _ initL_nodup h⟩

theorem tI_out {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (a : BitVec 64) (hal : a.toNat % 8 = 0)
    (h1 : base ≤ a.toNat) (h2 : a.toNat < base + SZ) (h : ∀ p ∈ initL, p.1.toNat ≠ a.toNat) :
    (tI t).memaddrs a ∧ (tI t).memory a = .word 0 := by
  refine ⟨(hm.zero a hal h1 h2).1, ?_⟩
  show updL t.memory initL a = _
  rw [updL_not_mem _ _ _ (fun hm' => ?_)]
  · exact (hm.zero a hal h1 h2).2
  · obtain ⟨p, hp, e⟩ := List.mem_map.mp hm'
    exact h p hp (by rw [e])

theorem tI_dom {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (a : BitVec 64) (hal : a.toNat % 8 = 0)
    (h1 : base ≤ a.toNat) (h2 : a.toNat < base + SZ) : (tI t).memaddrs a := (hm.zero a hal h1 h2).1

/-! ## Where the list writes -/

/-- A store table's slots past slot 0 are not written. -/
theorem clear_slots : ∀ i, i < 38 → ∀ p ∈ initL,
    ¬ (base + bandO i + 32 ≤ p.1.toNat ∧ p.1.toNat < base + bandO i + 24 + 8 * gN) := by
  decide +kernel

/-- An empty store table's count word and slot 0 are not written. -/
theorem clear_head : ∀ i, i < 38 → i ≠ 0 → i ≠ 6 → ∀ p ∈ initL,
    p.1.toNat ≠ base + bandO i ∧ p.1.toNat ≠ base + bandO i + 24 := by
  decide +kernel

/-- The bootstrap rows' length words (and the anonymous name's second derived word) are not written. -/
theorem clear_row : ∀ p ∈ initL,
    p.1.toNat ≠ base + bandO 0 + 24 + 8 * gN + 8 ∧ p.1.toNat ≠ base + bandO 6 + 24 + 8 * gN + 8 ∧
    p.1.toNat ≠ base + bandO 0 + 24 + 8 * gN + 16 * gCap + 2048 + 8 := by
  decide +kernel

/-- A memo table's count word and slots are not written. -/
theorem clear_memo : ∀ i, i < 38 → ∀ p ∈ initL, p.1.toNat ≠ base + bandO (38 + i) ∧
    ¬ (base + bandO (38 + i) + 24 ≤ p.1.toNat ∧ p.1.toNat < base + bandO (38 + i) + 24 + 8 * gN) := by
  decide +kernel

/-- The persistent `app` table's count word and slots are not written. -/
theorem clear_app : ∀ p ∈ initL, p.1.toNat ≠ base + A0 ∧
    ¬ (base + A0 + 24 ≤ p.1.toNat ∧ p.1.toNat < base + A0 + 24 + 8 * gNA) := by
  decide +kernel

/-! ## Address arithmetic -/

set_option hygiene false in
macro "addr_tac" : tactic => `(tactic| (
    simp only [descAddr, layout, geoAt, geoA, gN, gB, gCap, gKcap, gNA, gBA, gCapA, gKcapA, w64, addr_add, base, bandO, T0, TW, M0,
      E0, A0, TWA, ENw, H0, HNw, SZ, BitVec.ofNat_eq_ofNat] at *
    try simp (disch := omega) only [toNat_addr] at *
    try simp only [BitVec.toNat_ofNat] at *
    all_goals omega))

theorem toNat_w64 (n : Nat) (h : n < 2 ^ 64) : (w64 n).toNat = n := toNat_addr n h

/-! ## Descriptors -/

theorem mem_storeDesc (k tier m : Nat) (hk : k < 19) (ht : tier < 2) (hm8 : m < 8) :
    (descAddr layout k tier + w64 (8 * m), (descV (layout.geo k tier) (layout.base k tier)).getD m 0) ∈ initL := by
  unfold initL
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  refine List.mem_flatMap.mpr ⟨19 * tier + k, List.mem_range.mpr (by omega), ?_⟩
  rw [show (19 * tier + k) % 19 = k by omega, show (19 * tier + k) / 19 = tier by omega]
  exact List.mem_map.mpr ⟨m, List.mem_range.mpr hm8, rfl⟩

theorem descV_getD (g : VGeo) (b : BitVec 64) (m : Nat) (hm : m < 8) :
    (descV g b).getD m 0 = (descV g b)[m]'(by simp [descV]; omega) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < (descV g b).length by simp [descV]; omega)]

theorem descV_store {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (k tier : Nat) (hk : k < 19) (ht : tier < 2) :
    DescV (tI t) (descAddr layout k tier) (layout.geo k tier) (layout.base k tier) := by
  intro m hm8
  have h := tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac) (mem_storeDesc k tier m hk ht hm8)
  rw [descV_getD _ _ m hm8] at h
  exact ⟨by simpa [w64] using h.1, by simpa [w64] using h.2⟩

theorem mem_memoDesc (i m : Nat) (hi : i < 38) (hm8 : m < 8) :
    (w64 (base + 65536 + 64 * i) + w64 (8 * m), (descV (geoAt (bandO (38 + i)) gB) 1).getD m 0) ∈ initL := by
  unfold initL
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨m, List.mem_range.mpr hm8, rfl⟩⟩

theorem descV_memo {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (i : Nat) (hi : i < 38) :
    DescV (tI t) (w64 (base + 65536 + 64 * i)) (geoAt (bandO (38 + i)) gB) 1 := by
  intro m hm8
  have h := tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac) (mem_memoDesc i m hi hm8)
  rw [descV_getD _ _ m hm8] at h
  exact ⟨by simpa [w64] using h.1, by simpa [w64] using h.2⟩

/-! ## Table contents -/

theorem mem_storeTbl (i : Nat) (hi : i < 38) (p : BitVec 64 × BitVec 64) (hp : p ∈ tblL i) : p ∈ initL := by
  unfold initL
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hp⟩)))

theorem mem_memoTbl (i : Nat) (hi : i < 38) :
    ((geoAt (bandO (38 + i)) gB).C + 8, (geoAt (bandO (38 + i)) gB).KH) ∈ initL := by
  unfold initL
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))

theorem mem_memoMask (i : Nat) (hi : i < 38) :
    ((geoAt (bandO (38 + i)) gB).C + 16, memoMaskOf i) ∈ initL := by
  unfold initL
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))

theorem mem_appTbl (p : BitVec 64 × BitVec 64) (hp : p ∈ appTblL) : p ∈ initL := by
  unfold initL envL
  exact List.mem_append_right _ (List.mem_append_right _ hp)

theorem emptyMem_store {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (i : Nat) (hi : i < 38) (h0 : i ≠ 0)
    (h6 : i ≠ 6) (h26 : i ≠ 26) : EmptyMem (tI t) (geoAt (bandO i) gB) where
  slot j hj := by
    simp only [geoAt, gN, gB, gCap, gKcap] at hj
    refine tI_out hm _ (by addr_tac) (by addr_tac) (by addr_tac) (fun p hp e => ?_)
    have c1 := clear_slots i hi p hp
    have c2 := (clear_head i hi h0 h6 p hp).2
    simp only [geoAt, gN, gB, gCap, gKcap] at e
    rw [e] at c1 c2
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact c2 (by addr_tac)
    · exact c1 ⟨by addr_tac, by addr_tac⟩
  room i' hi' := by
    simp only [geoAt, gN, gB, gCap, gKcap] at hi' ⊢
    exact ⟨tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac), tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac),
      tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac), tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac)⟩
  hroom k hk := by
    simp only [geoAt, gN, gB, gCap, gKcap] at hk ⊢
    exact tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac)
  cnt := tI_out hm _ (by addr_tac) (by addr_tac) (by addr_tac) (fun p hp e => (clear_head i hi h0 h6 p hp).1 (by
    rw [e]; addr_tac))
  top := tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac)
    (mem_storeTbl i hi _ (by simp [tblL, h0, h6, h26]))
  layC := by addr_tac
  layS := by addr_tac
  layR := by addr_tac
  layD := by addr_tac
  layK := by addr_tac
  pos := by simp [geoAt, gN, gB, gCap, gKcap]
  pow := rfl

theorem emptyMem_app {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) : EmptyMem (tI t) (geoA gB0) where
  slot j hj := by
    simp only [geoA, gNA, gBA] at hj
    refine tI_out hm _ (by addr_tac) (by addr_tac) (by addr_tac) (fun p hp e => ?_)
    have c := (clear_app p hp).2
    simp only [geoA, gNA, gBA, gCapA, gKcapA] at e
    rw [e] at c
    exact c ⟨by addr_tac, by addr_tac⟩
  room i' hi' := by
    simp only [geoA, gNA, gBA, gCapA, gKcapA] at hi' ⊢
    exact ⟨tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac), tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac),
      tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac), tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac)⟩
  hroom k hk := by
    simp only [geoA, gNA, gBA, gCapA, gKcapA] at hk ⊢
    exact tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac)
  cnt := tI_out hm _ (by addr_tac) (by addr_tac) (by addr_tac) (fun p hp e => (clear_app p hp).1 (by
    rw [e]; addr_tac))
  top := tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac) (mem_appTbl _ (by simp [appTblL]))
  layC := by addr_tac
  layS := by addr_tac
  layR := by addr_tac
  layD := by addr_tac
  layK := by addr_tac
  pos := by simp [geoA, gNA, gBA]
  pow := rfl

theorem oneMem_store {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (i : Nat) (hi : i = 0 ∨ i = 6)
    (d : BitVec 64 × BitVec 64) (hd : d = if i = 0 then (dAnon, 0) else dZero) :
    OneMem (tI t) (geoAt (bandO i) gB) d where
  slot0 := tI_in hm _ _ (by rcases hi with rfl | rfl <;> addr_tac) (by rcases hi with rfl | rfl <;> addr_tac)
    (by rcases hi with rfl | rfl <;> addr_tac) (mem_storeTbl i (by omega) _ (by rcases hi with rfl | rfl <;> simp [tblL]))
  slot j hj0 hj := by
    simp only [geoAt, gN, gB, gCap, gKcap] at hj
    refine tI_out hm _ (by rcases hi with rfl | rfl <;> addr_tac) (by rcases hi with rfl | rfl <;> addr_tac)
      (by rcases hi with rfl | rfl <;> addr_tac) (fun p hp e => ?_)
    have c1 := clear_slots i (by omega) p hp
    simp only [geoAt, gN, gB, gCap, gKcap] at e
    rw [e] at c1
    exact c1 ⟨by rcases hi with rfl | rfl <;> addr_tac, by rcases hi with rfl | rfl <;> addr_tac⟩
  row := by
    refine ⟨(tI_in hm _ _ (by rcases hi with rfl | rfl <;> addr_tac) (by rcases hi with rfl | rfl <;> addr_tac)
      (by rcases hi with rfl | rfl <;> addr_tac)
      (mem_storeTbl i (by omega) _ (by rcases hi with rfl | rfl <;> simp [tblL]))).2, ?_⟩
    refine (tI_out hm _ (by rcases hi with rfl | rfl <;> addr_tac) (by rcases hi with rfl | rfl <;> addr_tac)
      (by rcases hi with rfl | rfl <;> addr_tac) (fun p hp e => ?_)).2
    have c := clear_row p hp
    rw [e] at c
    rcases hi with rfl | rfl
    · exact c.1 (by addr_tac)
    · exact c.2.1 (by addr_tac)
  der := by
    rcases hi with rfl | rfl
    · subst hd
      refine ⟨(tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac)
        (mem_storeTbl 0 (by omega) _ (by simp [tblL]))).2, ?_⟩
      refine (tI_out hm _ (by addr_tac) (by addr_tac) (by addr_tac) (fun p hp e => ?_)).2
      have c := (clear_row p hp).2.2
      rw [e] at c; exact c (by addr_tac)
    · subst hd
      exact ⟨(tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac)
        (mem_storeTbl 6 (by omega) _ (by simp [tblL]))).2,
        (tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac)
        (mem_storeTbl 6 (by omega) _ (by simp [tblL]))).2⟩
  room i' hi' := by
    simp only [geoAt, gN, gB, gCap, gKcap] at hi' ⊢
    rcases hi with rfl | rfl <;>
    exact ⟨tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac), tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac),
      tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac), tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac)⟩
  hroom k hk := by
    simp only [geoAt, gN, gB, gCap, gKcap] at hk ⊢
    rcases hi with rfl | rfl <;> exact tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac)
  cnt := tI_in hm _ _ (by rcases hi with rfl | rfl <;> addr_tac) (by rcases hi with rfl | rfl <;> addr_tac)
    (by rcases hi with rfl | rfl <;> addr_tac) (mem_storeTbl i (by omega) _ (by rcases hi with rfl | rfl <;> simp [tblL]))
  top := tI_in hm _ _ (by rcases hi with rfl | rfl <;> addr_tac) (by rcases hi with rfl | rfl <;> addr_tac)
    (by rcases hi with rfl | rfl <;> addr_tac) (mem_storeTbl i (by omega) _ (by rcases hi with rfl | rfl <;> simp [tblL]))
  layC := by addr_tac
  layS := by addr_tac
  layR := by addr_tac
  layD := by addr_tac
  layK := by rcases hi with rfl | rfl <;> addr_tac
  pos := by simp [geoAt, gN, gB, gCap, gKcap]
  cap1 := by simp [geoAt, gN, gB, gCap, gKcap]
  pow := rfl

/-- A store table's live-mask word, at `C + 16`. -/
theorem mask_store {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (k tier : Nat) (hk : k < 19) (ht : tier < 2) :
    (tI t).memaddrs ((layout.geo k tier).C + 16) ∧
      (tI t).memory ((layout.geo k tier).C + 16) = .word (BitVec.ofNat 64 (2 ^ (layout.geo k tier).b0 - 1)) := by
  by_cases hA : k = 13 ∧ tier = 0
  · obtain ⟨rfl, rfl⟩ := hA
    rw [geo_app ⟨rfl, rfl⟩]
    have h := tI_in hm ((geoA gB0).C + 16) (maskOf 26) (by addr_tac) (by addr_tac) (by addr_tac)
      (mem_appTbl _ (by simp [appTblL]))
    simp only [maskOf, w64] at h
    exact h
  have hi : 2 * k + tier < 38 := by omega
  have h26 : 2 * k + tier ≠ 26 := fun e => hA ⟨by omega, by omega⟩
  have hmem : ((geoAt (bandO (2 * k + tier)) gB).C + 16, maskOf (2 * k + tier)) ∈ initL := by
    refine mem_storeTbl _ hi _ ?_
    simp only [tblL]
    by_cases h0 : 2 * k + tier = 0
    · rw [ite_eq_left h0]; simp
    · rw [ite_eq_right h0]
      by_cases h6 : 2 * k + tier = 6
      · rw [ite_eq_left h6]; simp
      · rw [ite_eq_right h6, ite_eq_right h26]; simp
  rw [geo_nar hA]
  have h := tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac) hmem
  have e : (2 * k + tier) % 2 = tier := by omega
  simp only [maskOf, e, w64] at h
  exact h

/-- A memo region's live-mask word, at `C + 16`. -/
theorem mask_memo {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (i : Nat) (hi : i < 38) (b0 : Nat) :
    (tI t).memaddrs ((geoAt (bandO (38 + i)) b0).C + 16) ∧
      (tI t).memory ((geoAt (bandO (38 + i)) b0).C + 16) = .word (BitVec.ofNat 64 (2 ^ mbOf i - 1)) := by
  have h := tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac) (mem_memoMask i hi)
  simp only [memoMaskOf, w64] at h
  exact h

theorem emptyMem_memo {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (i : Nat) (hi : i < 38) (b0 : Nat) :
    EmptyMem (tI t) (geoAt (bandO (38 + i)) b0) where
  slot j hj := by
    simp only [geoAt, gN, gB, gCap, gKcap] at hj
    refine tI_out hm _ (by addr_tac) (by addr_tac) (by addr_tac) (fun p hp e => ?_)
    have c1 := (clear_memo i hi p hp).2
    simp only [geoAt, gN, gB, gCap, gKcap] at e
    rw [e] at c1
    exact c1 ⟨by addr_tac, by addr_tac⟩
  room i' hi' := by
    simp only [geoAt, gN, gB, gCap, gKcap] at hi' ⊢
    exact ⟨tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac), tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac),
      tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac), tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac)⟩
  hroom k hk := by
    simp only [geoAt, gN, gB, gCap, gKcap] at hk ⊢
    exact tI_dom hm _ (by addr_tac) (by addr_tac) (by addr_tac)
  cnt := tI_out hm _ (by addr_tac) (by addr_tac) (by addr_tac) (fun p hp e => (clear_memo i hi p hp).1 (by
    rw [e]; addr_tac))
  top := tI_in hm _ _ (by addr_tac) (by addr_tac) (by addr_tac) (mem_memoTbl i hi)
  layC := by addr_tac
  layS := by addr_tac
  layR := by addr_tac
  layD := by addr_tac
  layK := by addr_tac
  pos := by simp [geoAt, gN, gB, gCap, gKcap]
  pow := rfl

end ConPanqueque.Start
