import ConPanqueque.Scan.FastStrL

open ConLeche.Frontend
namespace ConPanqueque.Scan.FA

/-! # The const line's fast match

The line is `{"const":{"name":N,"us":[..]},"ie":E}` and its newline.  The level list is read by con-leche's own
`scanNatList` (`natList` in Pancake), so `fastConst_sound` takes its answer as a hypothesis; the rest is matched
as the app line's (`FastAppL.lean`). -/

/-- The `"name"` member of a const payload at `p`. -/
theorem constLoop_name {b : ByteArray} (hp : Plat b) (p l x : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 110) (h2 : byteL b.data.toList (p + 2) = 97)
    (h3 : byteL b.data.toList (p + 3) = 109) (h4 : byteL b.data.toList (p + 4) = 101)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanConstExprLoop b (USize.ofNat p) true 0 0 [] = scanConstExprLoop b (USize.ofNat (p + 7 + l)) false 1 x [] := by
  have hL : b.data.toList.length = b.size := by simp
  have hpos := hX.pos
  have hd0 := hX.first (by omega)
  have hv : isWsN (byteL b.data.toList (p + 3 + 4)).toNat = false := isWs_of_digit hd0
  obtain ⟨ke, va⟩ := keyStep hp p 4 (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl
      · rw [show p + 1 + 3 = p + 4 by omega, h4]; rfl)
    (by rw [show p + 1 + 4 = p + 5 by omega]; exact h5) (by rw [show p + 2 + 4 = p + 6 by omega]; exact h6) hv (by omega)
  rw [scanConstExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 4 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 4 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [keyAt_L hp _ _ (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega),
    sub_u hp (by omega)]
  have hk : evalKL b.data.toList p 4 = .kName := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, show p + 2 + 1 = p + 3 by omega,
      show p + 3 + 1 = p + 4 by omega, show p + 2 + 2 = p + 4 by omega]
  rw [hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 4)) = USize.ofNat (p + 7 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega,
      hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 4)) (USize.ofNat (p + 7 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.val]
  simp only [hne, show ((0 : UInt32) &&& 1 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 7 + l ≠ p + 3 + 4 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 7 + l by omega) (by omega)),
    hrd, show ((0 : UInt32) ||| 1) = 1 from rfl]

theorem constLoop_comma {b : ByteArray} (hp : Plat b) (p x : Nat) (h0 : byteL b.data.toList p = 44) (hlen : p + 1 < b.size) :
    scanConstExprLoop b (USize.ofNat p) false 1 x [] = scanConstExprLoop b (USize.ofNat (p + 1)) true 1 x [] := by
  rw [scanConstExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

/-- The `"us"` member of a const payload at `p`: the list at `p + 5`, read up to `e`. -/
theorem constLoop_us {b : ByteArray} (hp : Plat b) (p e x : Nat) (us : List Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 117) (h2 : byteL b.data.toList (p + 2) = 115)
    (h3 : byteL b.data.toList (p + 3) = 34) (h4 : byteL b.data.toList (p + 4) = 58)
    (h5 : byteL b.data.toList (p + 5) = 91)
    (hs : scanNatList b (USize.ofNat (p + 5)) = .ok us (USize.ofNat e)) (hpe : p + 5 < e) (hlen : e ≤ b.size) :
    scanConstExprLoop b (USize.ofNat p) true 1 x [] = scanConstExprLoop b (USize.ofNat e) false 3 x us := by
  have hL : b.data.toList.length = b.size := by simp
  have hv : isWsN (byteL b.data.toList (p + 3 + 2)).toNat = false := by
    rw [show p + 3 + 2 = p + 5 by omega, h5]; rfl
  obtain ⟨ke, va⟩ := keyStep hp p 2 (fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl)
    (by rw [show p + 1 + 2 = p + 3 by omega]; exact h3) (by rw [show p + 2 + 2 = p + 4 by omega]; exact h4) hv (by omega)
  rw [scanConstExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 2 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 2 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [keyAt_L hp _ _ (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega),
    sub_u hp (by omega)]
  have hk : evalKL b.data.toList p 2 = .kUs := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2]
  rw [hk, show p + 3 + 2 = p + 5 by omega]
  simp only [show ((1 : UInt32) &&& 2 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hs,
    dif_pos (lt_u hp (show p < e by omega) hlen), show ((1 : UInt32) ||| 2) = 3 from rfl]

theorem constLoop_end {b : ByteArray} (hp : Plat b) (p x : Nat) (us : List Nat) (h0 : byteL b.data.toList p = 125)
    (hlen : p < b.size) :
    scanConstExprLoop b (USize.ofNat p) false 3 x us = .ok (.const x us) (USize.ofNat (p + 1)) := by
  rw [scanConstExprLoop, dif_pos (ult_u hp hlen), uget_u hp h0 hlen (ult_u hp hlen)]
  simp only [show isWs (125 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.false_and, show ((3 : UInt32) &&& 3 != 3) = false from rfl, uadd1_u hp (show p + 1 ≤ b.size by omega)]

/-- The `"const"` member of a line at `p`, its payload (a `{`) at `p + 8` ending at `pE`. -/
theorem lineLoop_const {b : ByteArray} (hp : Plat b) (p pE : Nat) (r : ExprRec)
    (h0 : byteL b.data.toList p = 34)
    (h1 : byteL b.data.toList (p + 1) = 99)
    (h2 : byteL b.data.toList (p + 2) = 111)
    (h3 : byteL b.data.toList (p + 3) = 110)
    (h4 : byteL b.data.toList (p + 4) = 115)
    (h5 : byteL b.data.toList (p + 5) = 116)
    (hq : byteL b.data.toList (p + 6) = 34) (hc : byteL b.data.toList (p + 7) = 58)
    (hb : byteL b.data.toList (p + 8) = 123)
    (hr : scanConstExpr b (USize.ofNat (p + 8)) = .ok r (USize.ofNat pE)) (hpE : p + 8 < pE) (hlen : pE ≤ b.size) :
    scanLineLoop b (USize.ofNat p) true 0 0 .absent = scanLineLoop b (USize.ofNat pE) false 0 0 (.expr r) := by
  have hL : b.data.toList.length = b.size := by simp
  have hv : isWsN (byteL b.data.toList (p + 3 + 5)).toNat = false := by
    rw [show p + 3 + 5 = p + 8 by omega, hb]; rfl
  obtain ⟨ke, va⟩ := keyStep hp p 5 (fun k hk => by
      have : k < 5 := hk
      rcases k with _ | _ | _ | _ | _ | k
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl
      · rw [show p + 1 + 3 = p + 4 by omega, h4]; rfl
      · rw [show p + 1 + 4 = p + 5 by omega, h5]; rfl
      · omega)
    (by rw [show p + 1 + 5 = p + 6 by omega]; exact hq) (by rw [show p + 2 + 5 = p + 7 by omega]; exact hc) hv (by omega)
  rw [scanLineLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 5 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 5 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [keyAt_L hp _ _ (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega),
    sub_u hp (by omega)]
  have hk : evalKL b.data.toList p 5 = .kConst := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, h5, show p + 1 + 1 = p + 2 by omega, show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 1 + 4 = p + 5 by omega, show p + 1 + 5 = p + 6 by omega, show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega, show p + 2 + 3 = p + 5 by omega, show p + 2 + 4 = p + 6 by omega, show p + 2 + 5 = p + 7 by omega, show p + 3 + 1 = p + 4 by omega, show p + 3 + 2 = p + 5 by omega, show p + 3 + 3 = p + 6 by omega, show p + 3 + 4 = p + 7 by omega, show p + 3 + 5 = p + 8 by omega]
  rw [hk, show p + 3 + 5 = p + 8 by omega]
  simp only [LinePayload.isAbsent, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr,
    dif_pos (lt_u hp (show p < pE by omega) hlen)]

/-! ## The match -/

def gCH : List UInt8 := [123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58]  -- {"const":{"name":
def gCU : List UInt8 := [44, 34, 117, 115, 34, 58]  -- ,"us":

theorem scanNatList_first {b : ByteArray} (hp : Plat b) {v e : USize} {us : List Nat} (h : scanNatList b v = .ok us e) :
    byteL b.data.toList v.toNat = 91 := by
  rw [scanNatList] at h
  split at h
  · rename_i h0
    rw [byteAt_eq hp] at h0
    exact eq_of_beq h0
  · cases h

/-- **The const line's fast match is sound**: the name's number, the level list as con-leche's `scanNatList`
reads it (ending at `pu`), and the index. -/
theorem fastConst_sound {b : ByteArray} (hp : Plat b) (i : USize) (n p1 pu e p2 : Nat) (us : List Nat)
    (hl0 : litsL b.data.toList i.toNat gCH 0 = true) (hN : digL b.data.toList (i.toNat + 17) = some (n, p1))
    (hl1 : litsL b.data.toList p1 gCU 0 = true)
    (hs : scanNatList b (USize.ofNat (p1 + 6)) = .ok us (USize.ofNat pu)) (hpu : p1 + 6 < pu)
    (hl2 : litsL b.data.toList pu fL3 0 = true) (hE : digL b.data.toList (pu + 7) = some (e, p2))
    (hl3 : litsL b.data.toList p2 fL4 0 = true) :
    scanLineFwd b i = .ok (.expr e (.const n us)) (USize.ofNat (p2 + 2)) := by
  have hL : b.data.toList.length = b.size := by simp
  generalize hpd : i.toNat = p at hl0 hN
  have gH := litsL_get gCH 0 hl0
  have gU := litsL_get gCU 0 hl1
  have gI := litsL_get fL3 0 hl2
  have gZ := litsL_get fL4 0 hl3
  simp only [Nat.add_zero] at gH gU gI gZ
  have h0 : byteL b.data.toList (p + 0) = 123 := (gH 0 (by decide)).trans rfl
  have h1 : byteL b.data.toList (p + 1) = 34 := (gH 1 (by decide)).trans rfl
  have h2 : byteL b.data.toList (p + 2) = 99 := (gH 2 (by decide)).trans rfl
  have h3 : byteL b.data.toList (p + 3) = 111 := (gH 3 (by decide)).trans rfl
  have h4 : byteL b.data.toList (p + 4) = 110 := (gH 4 (by decide)).trans rfl
  have h5 : byteL b.data.toList (p + 5) = 115 := (gH 5 (by decide)).trans rfl
  have h6 : byteL b.data.toList (p + 6) = 116 := (gH 6 (by decide)).trans rfl
  have h7 : byteL b.data.toList (p + 7) = 34 := (gH 7 (by decide)).trans rfl
  have h8 : byteL b.data.toList (p + 8) = 58 := (gH 8 (by decide)).trans rfl
  have h9 : byteL b.data.toList (p + 9) = 123 := (gH 9 (by decide)).trans rfl
  have h10 : byteL b.data.toList (p + 10) = 34 := (gH 10 (by decide)).trans rfl
  have h11 : byteL b.data.toList (p + 11) = 110 := (gH 11 (by decide)).trans rfl
  have h12 : byteL b.data.toList (p + 12) = 97 := (gH 12 (by decide)).trans rfl
  have h13 : byteL b.data.toList (p + 13) = 109 := (gH 13 (by decide)).trans rfl
  have h14 : byteL b.data.toList (p + 14) = 101 := (gH 14 (by decide)).trans rfl
  have h15 : byteL b.data.toList (p + 15) = 34 := (gH 15 (by decide)).trans rfl
  have h16 : byteL b.data.toList (p + 16) = 58 := (gH 16 (by decide)).trans rfl
  have a0 : byteL b.data.toList (p1 + 0) = 44 := (gU 0 (by decide)).trans rfl
  have a1 : byteL b.data.toList (p1 + 1) = 34 := (gU 1 (by decide)).trans rfl
  have a2 : byteL b.data.toList (p1 + 2) = 117 := (gU 2 (by decide)).trans rfl
  have a3 : byteL b.data.toList (p1 + 3) = 115 := (gU 3 (by decide)).trans rfl
  have a4 : byteL b.data.toList (p1 + 4) = 34 := (gU 4 (by decide)).trans rfl
  have a5 : byteL b.data.toList (p1 + 5) = 58 := (gU 5 (by decide)).trans rfl
  have k0 : byteL b.data.toList (pu + 0) = 125 := (gI 0 (by decide)).trans rfl
  have k1 : byteL b.data.toList (pu + 1) = 44 := (gI 1 (by decide)).trans rfl
  have k2 : byteL b.data.toList (pu + 2) = 34 := (gI 2 (by decide)).trans rfl
  have k3 : byteL b.data.toList (pu + 3) = 105 := (gI 3 (by decide)).trans rfl
  have k4 : byteL b.data.toList (pu + 4) = 101 := (gI 4 (by decide)).trans rfl
  have k5 : byteL b.data.toList (pu + 5) = 34 := (gI 5 (by decide)).trans rfl
  have k6 : byteL b.data.toList (pu + 6) = 58 := (gI 6 (by decide)).trans rfl
  have t0 : byteL b.data.toList (p2 + 0) = 125 := (gZ 0 (by decide)).trans rfl
  have t1 : byteL b.data.toList (p2 + 1) = 10 := (gZ 1 (by decide)).trans rfl
  simp only [Nat.add_zero] at h0 a0 k0 t0
  have en : b.data.toList.length > p2 + 1 := byteL_lt t1 (by decide)
  obtain ⟨dN, pN⟩ := digL_run hN
  obtain ⟨dE, pE⟩ := digL_run hE
  obtain ⟨ln, rfl⟩ : ∃ l, p1 = p + 17 + l := ⟨p1 - (p + 17), by omega⟩
  obtain ⟨le, rfl⟩ : ∃ l, p2 = pu + 7 + l := ⟨p2 - (pu + 7), by omega⟩
  rw [show p + 17 + ln - (p + 17) = ln by omega] at dN
  rw [show pu + 7 + le - (pu + 7) = le by omega] at dE
  have := dN.pos; have := dE.pos
  have u0 : byteL b.data.toList (p + 17 + ln + 6) = 91 := by
    have := scanNatList_first hp hs; rwa [toNat_u hp (by omega)] at this
  -- the const payload at `p + 9`
  have hpay : scanConstExpr b (USize.ofNat (p + 9)) = .ok (.const n us) (USize.ofNat (pu + 1)) := by
    rw [scanConstExpr, byteAt_eq hp, toNat_u hp (by omega)]
    have h9' : (b.data.toList[p + 9]?.getD 0) = 123 := h9
    rw [h9']
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [uadd1_u hp (show p + 9 + 1 ≤ b.size by omega), show p + 9 + 1 = p + 10 by omega]
    rw [constLoop_name hp (p + 10) ln n h10
      (by rw [show p + 10 + 1 = p + 11 by omega]; exact h11)
      (by rw [show p + 10 + 2 = p + 12 by omega]; exact h12)
      (by rw [show p + 10 + 3 = p + 13 by omega]; exact h13)
      (by rw [show p + 10 + 4 = p + 14 by omega]; exact h14)
      (by rw [show p + 10 + 5 = p + 15 by omega]; exact h15)
      (by rw [show p + 10 + 6 = p + 16 by omega]; exact h16)
      (by rw [show p + 10 + 7 = p + 17 by omega]; exact dN) (by omega)]
    rw [show p + 10 + 7 + ln = p + 17 + ln by omega, constLoop_comma hp _ n a0 (by omega)]
    rw [constLoop_us hp (p + 17 + ln + 1) pu n us a1
      (by rw [show p + 17 + ln + 1 + 1 = p + 17 + ln + 2 by omega]; exact a2)
      (by rw [show p + 17 + ln + 1 + 2 = p + 17 + ln + 3 by omega]; exact a3)
      (by rw [show p + 17 + ln + 1 + 3 = p + 17 + ln + 4 by omega]; exact a4)
      (by rw [show p + 17 + ln + 1 + 4 = p + 17 + ln + 5 by omega]; exact a5)
      (by rw [show p + 17 + ln + 1 + 5 = p + 17 + ln + 6 by omega]; exact u0)
      (by rw [show p + 17 + ln + 1 + 5 = p + 17 + ln + 6 by omega]; exact hs) (by omega) (by omega)]
    exact constLoop_end hp pu n us k0 (by omega)
  have hfw : scanLineLoop b (USize.ofNat (p + 1)) true 0 0 .absent =
      .ok (.expr e (.const n us)) (USize.ofNat (pu + 7 + le + 1)) := by
    rw [lineLoop_const hp (p + 1) (pu + 1) (.const n us) h1 h2 h3 h4 h5 h6 h7 h8 h9 hpay (by omega) (by omega)]
    rw [lineLoop_comma hp (pu + 1) _ k1 (by omega), show pu + 1 + 1 = pu + 2 by omega]
    rw [lineLoop_ie hp (pu + 2) le e _ k2
      (by rw [show pu + 2 + 1 = pu + 3 by omega]; exact k3)
      (by rw [show pu + 2 + 2 = pu + 4 by omega]; exact k4)
      (by rw [show pu + 2 + 3 = pu + 5 by omega]; exact k5)
      (by rw [show pu + 2 + 4 = pu + 6 by omega]; exact k6)
      (by rw [show pu + 2 + 5 = pu + 7 by omega]; exact dE) (by omega)]
    rw [show pu + 2 + 5 + le = pu + 7 + le by omega]
    exact lineLoop_end hp (pu + 7 + le) e _ t0 (by omega)
  rw [show pu + 7 + le + 2 = pu + 7 + le + 1 + 1 by omega, lineFwd_of_loop hp i p _ _ hpd h0 hfw t1 (by omega) (by omega)]

end ConPanqueque.Scan.FA
