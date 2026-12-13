import ConPanqueque.Start.InitMem

/-! # The stores after the initial image

`srep_init`: after `storesP initL` from a zeroed region, memory represents the bootstrap store
(`SRep` at the concrete layout). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact
open ConRon.Arena ConPanqueque.V ConPanqueque.T ConPanqueque.Code

namespace ConPanqueque.Start

variable {σ : Type}

set_option maxRecDepth 100000

theorem tab_empty {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (k tier : Nat) (hk : k < 19) (ht : tier < 2)
    (h0 : 2 * k + tier ≠ 0) (h6 : 2 * k + tier ≠ 6) (hA : ¬ (k = 13 ∧ tier = 0)) {α ι δ : Type} [BEq α] [LawfulBEq α]
    [Hashable α] [DecidableEq α] (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64) (mkI : Nat → ι) :
    TabAt (tI t) layout k tier enc dW (Tbl.empty : Tbl α ι δ) mkI :=
  have e := geo_nar hA
  tabAt_empty _ _ _ _ _ _ _ (descV_store hm k tier hk ht) (by rw [e]; simp [geoAt, gCap])
    ((emptyMem_store hm _ (by omega) h0 h6 (fun h => hA ⟨by omega, by omega⟩)).congr _ (by rw [e]; try exact Nat.le_refl _)
      (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl))
    (geoOK_layout k tier hk ht) (bOf_le k tier) (mask_store hm k tier hk ht)

/-- The persistent `app` table, empty, in its own band. -/
theorem tab_emptyA {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) {α ι δ : Type} [BEq α] [LawfulBEq α]
    [Hashable α] [DecidableEq α] (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64) (mkI : Nat → ι) :
    TabAt (tI t) layout 13 0 enc dW (Tbl.empty : Tbl α ι δ) mkI :=
  have e := geo_app (k := 13) (tier := 0) ⟨rfl, rfl⟩
  tabAt_empty _ _ _ _ _ _ _ (descV_store hm 13 0 (by decide) (by decide)) (by rw [e]; simp [geoA, gCapA])
    ((emptyMem_app hm).congr _ (by rw [e]; try exact Nat.le_refl _)
      (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl) (by rw [e]; try rfl))
    (geoOK_layout 13 0 (by decide) (by decide)) (bOf_le 13 0) (mask_store hm 13 0 (by decide) (by decide))

/-- An empty table has its side keys: no live slot is used. -/
theorem kw_of_emptyMem {t : PanSemStateFiniteExact 64 σ} {g : VGeo} (h : EmptyMem t g)
    (hM : t.memory (g.C + 16) = .word (BitVec.ofNat 64 (2 ^ g.b0 - 1))) (hn : 2 ^ g.b0 ≤ g.n)
    (hk : 2 * 2 ^ g.b0 ≤ g.kcap) : KW t g := by
  have hp : 0 < 2 ^ g.b0 := Nat.two_pow_pos _
  have lK := h.layK
  have lD := h.layD
  have hWn := kwBase_toNat g (2 ^ g.b0 - 1) (by omega) lK
  refine kw_of_zero (2 ^ g.b0 - 1) hM (by omega) (by omega) ⟨g.KH, h.top.2, by rw [hWn]; omega⟩
    (fun j hj => ?_) (fun j hj => (h.slot j (by omega)).2)
  have hW16 : ∀ q, q < 2 * 2 ^ g.b0 → kwBase g (2 ^ g.b0 - 1) + BitVec.ofNat 64 (8 * q) =
      g.KH + BitVec.ofNat 64 (8 * (g.kcap - 2 * 2 ^ g.b0 + q)) := fun q hq => by
    apply BitVec.eq_of_toNat_eq
    rw [tn _ _ (by rw [hWn]; omega), tn _ _ (by omega), hWn]; omega
  constructor
  · rw [show 16 * j = 8 * (2 * j) by omega, hW16 _ (by omega)]; exact h.hroom _ (by omega)
  · have e : kwBase g (2 ^ g.b0 - 1) + BitVec.ofNat 64 (16 * j) + 8 =
        kwBase g (2 ^ g.b0 - 1) + BitVec.ofNat 64 (8 * (2 * j + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [tn8 _ (by rw [tn _ _ (by rw [hWn]; omega), hWn]; omega), tn _ _ (by rw [hWn]; omega),
        tn _ _ (by rw [hWn]; omega)]; omega
    rw [e, hW16 _ (by omega)]; exact h.hroom _ (by omega)

/-- The four scratch-flag words are not written. -/
theorem clear_fl : ∀ p ∈ initL, p.1.toNat ≠ base + 4096 ∧ p.1.toNat ≠ base + 4104 ∧ p.1.toNat ≠ base + 4112 ∧
    p.1.toNat ≠ base + 4120 := by decide +kernel

theorem fl_zero {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (j : Nat) (hj : j < 4) :
    (tI t).memaddrs (BitVec.ofNat 64 (base + 4096 + 8 * j)) ∧
      (tI t).memory (BitVec.ofNat 64 (base + 4096 + 8 * j)) = .word 0 :=
  tI_out hm _ (by addr_tac) (by addr_tac) (by addr_tac) (fun p hp e => by
    have c := clear_fl p hp
    rw [e] at c
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact c.1 (by addr_tac)
    · exact c.2.1 (by addr_tac)
    · exact c.2.2.1 (by addr_tac)
    · exact c.2.2.2 (by addr_tac))

theorem fl_word {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) (j : Nat) (hj : j < 4) (b : Bool) (hb : b = false) :
    (tI t).memaddrs (BitVec.ofNat 64 (base + 4096 + 8 * j)) ∧
      (tI t).memory (BitVec.ofNat 64 (base + 4096 + 8 * j)) = .word (if b then 1 else 0) := by
  subst hb; exact fl_zero hm j hj

theorem srep_init {t : PanSemStateFiniteExact 64 σ} (hm : InitMem t) :
    SRep (tI t) layout (BitVec.ofNat 64 (base + 4096)) (BitVec.ofNat 64 (base + 4104))
      (BitVec.ofNat 64 (base + 4112)) (BitVec.ofNat 64 (base + 4120)) bootStore where
  e := {
    fl := fl_word hm 3 (by decide) _ bootStore_on.1
    p0 := tab_empty hm 9 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    p1 := tab_empty hm 10 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    p2 := tab_empty hm 11 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    p3 := tab_empty hm 12 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    p4 := ⟨tab_emptyA hm _ _ _, by
      rw [geo_app ⟨rfl, rfl⟩]
      have M := mask_store hm 13 0 (by decide) (by decide); rw [geo_app ⟨rfl, rfl⟩] at M
      exact kw_of_emptyMem (emptyMem_app hm) M.2 (by simp [geoA, bOf, gB0, gNA, gBA]) (by simp [geoA, bOf, gB0, gKcapA])⟩
    p5 := tab_empty hm 14 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    p6 := tab_empty hm 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    p7 := tab_empty hm 16 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    p8 := tab_empty hm 17 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    p9 := tab_empty hm 18 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    s0 := tab_empty hm 9 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    s1 := tab_empty hm 10 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    s2 := tab_empty hm 11 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    s3 := tab_empty hm 12 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    s4 := ⟨tab_empty hm 13 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _, by
      have e := geo_nar (k := 13) (tier := 1) (by decide)
      have M := mask_store hm 13 1 (by decide) (by decide); rw [e] at M
      rw [e]
      exact kw_of_emptyMem ((emptyMem_store hm (2 * 13 + 1) (by decide) (by decide) (by decide) (by decide)).congr _
        (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl rfl) M.2
        (by simp [geoAt, bOf, gB1, gN, gB]) (by simp [geoAt, bOf, gB1, gKcap])⟩
    s5 := tab_empty hm 14 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    s6 := tab_empty hm 15 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    s7 := tab_empty hm 16 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    s8 := tab_empty hm 17 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    s9 := tab_empty hm 18 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ }
  ls := {
    fl := fl_word hm 2 (by decide) _ bootStore_on.2.1
    pl := tab_empty hm 8 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    sl := tab_empty hm 8 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ }
  l := {
    fl := fl_word hm 1 (by decide) _ bootStore_on.2.2.1
    pz := by
      rw [show bootStore.lss.ls.pers = _ from bootStore_lsP]
      exact tabAt_one _ _ _ _ _ _ _ ZeroNode.mk rfl _ (descV_store hm 3 0 (by decide) (by decide))
        (by rw [geo_nar (by decide)]; simp [geoAt, gCap])
        ((oneMem_store hm 6 (by decide) _ rfl).congr _ (Nat.le_refl _) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl)
        (geoOK_layout 3 0 (by decide) (by decide)) (bOf_le 3 0) (by decide) (mask_store hm 3 0 (by decide) (by decide))
    ps := by rw [show bootStore.lss.ls.pers = _ from bootStore_lsP]; exact tab_empty hm 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    pm := by rw [show bootStore.lss.ls.pers = _ from bootStore_lsP]; exact tab_empty hm 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    pi := by rw [show bootStore.lss.ls.pers = _ from bootStore_lsP]; exact tab_empty hm 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    pp := by rw [show bootStore.lss.ls.pers = _ from bootStore_lsP]; exact tab_empty hm 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    sz := by rw [show bootStore.lss.ls.scr = _ from bootStore_lsS]; exact tab_empty hm 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    ss := by rw [show bootStore.lss.ls.scr = _ from bootStore_lsS]; exact tab_empty hm 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    sm := by rw [show bootStore.lss.ls.scr = _ from bootStore_lsS]; exact tab_empty hm 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    si := by rw [show bootStore.lss.ls.scr = _ from bootStore_lsS]; exact tab_empty hm 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    sp := by rw [show bootStore.lss.ls.scr = _ from bootStore_lsS]; exact tab_empty hm 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ }
  n := {
    fl := fl_word hm 0 (by decide) _ bootStore_on.2.2.2
    pa := by
      rw [show bootStore.lss.ls.ns.pers = _ from bootStore_nsP]
      exact tabAt_one _ _ _ _ _ _ _ AnonNode.mk rfl _ (descV_store hm 0 0 (by decide) (by decide))
        (by rw [geo_nar (by decide)]; simp [geoAt, gCap])
        ((oneMem_store hm 0 (by decide) _ rfl).congr _ (Nat.le_refl _) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl)
        (geoOK_layout 0 0 (by decide) (by decide)) (bOf_le 0 0) (by decide) (mask_store hm 0 0 (by decide) (by decide))
    ps := by rw [show bootStore.lss.ls.ns.pers = _ from bootStore_nsP]; exact tab_empty hm 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    pn := by rw [show bootStore.lss.ls.ns.pers = _ from bootStore_nsP]; exact tab_empty hm 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    sa := by rw [show bootStore.lss.ls.ns.scr = _ from bootStore_nsS]; exact tab_empty hm 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    ss := by rw [show bootStore.lss.ls.ns.scr = _ from bootStore_nsS]; exact tab_empty hm 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
    sn := by rw [show bootStore.lss.ls.ns.scr = _ from bootStore_nsS]; exact tab_empty hm 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ }

end ConPanqueque.Start
