import ConPanqueque.Scan.FastStrL

open ConLeche.Frontend
namespace ConPanqueque.Scan.FA

/-! # The num name line's fast match

`fastNumL` matches the whole line `{"in":N,"num":{"i":I,"pre":P}}` and its newline; `fastNumL_sound` ties it to
`scanLineFwd`, member by member as the str name line's (`FastStrL.lean`). -/

/-- The `"num"` member of a line at `p`, its payload (a `{`) at `p + 6` ending at `pE`. -/
theorem lineLoop_num {b : ByteArray} (hp : Plat b) (p pE : Nat) (ik : UInt8) (idx : Nat) (r : NameRec)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 110)
    (h2 : byteL b.data.toList (p + 2) = 117)
    (h3 : byteL b.data.toList (p + 3) = 109)
    (hq : byteL b.data.toList (p + 4) = 34) (hc : byteL b.data.toList (p + 5) = 58)
    (hb : byteL b.data.toList (p + 6) = 123)
    (hr : scanNumName b (USize.ofNat (p + 6)) = .ok r (USize.ofNat pE)) (hpE : p + 6 < pE) (hlen : pE ≤ b.size) :
    scanLineLoop b (USize.ofNat p) true ik idx .absent = scanLineLoop b (USize.ofNat pE) false ik idx (.name r) := by
  have hL : b.data.toList.length = b.size := by simp
  have hv : isWsN (byteL b.data.toList (p + 3 + 3)).toNat = false := by
    rw [show p + 3 + 3 = p + 6 by omega, hb]; rfl
  obtain ⟨ke, va⟩ := keyStep hp p 3 (fun k hk => by
      have : k < 3 := hk
      rcases k with _ | _ | _ | k
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl
      · omega)
    (by rw [show p + 1 + 3 = p + 4 by omega]; exact hq) (by rw [show p + 2 + 3 = p + 5 by omega]; exact hc) hv (by omega)
  rw [scanLineLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 3 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 3 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [keyAt_L hp _ _ (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega),
    sub_u hp (by omega)]
  have hk : evalKL b.data.toList p 3 = .kNum := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, show p + 1 + 1 = p + 2 by omega, show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega, show p + 2 + 3 = p + 5 by omega, show p + 3 + 1 = p + 4 by omega, show p + 3 + 2 = p + 5 by omega, show p + 3 + 3 = p + 6 by omega]
  rw [hk, show p + 3 + 3 = p + 6 by omega]
  simp only [LinePayload.isAbsent, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr,
    dif_pos (lt_u hp (show p < pE by omega) hlen)]

/-- The `"i"` member of a num name payload at `p`. -/
theorem numLoop_i {b : ByteArray} (hp : Plat b) (p l x : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 105)
    (h4 : byteL b.data.toList (p + 2) = 34) (h5 : byteL b.data.toList (p + 3) = 58)
    (hX : DigRun b.data.toList (p + 4) l x) (hlen : p + 4 + l < b.size) :
    scanNumNameLoop b (USize.ofNat p) true 0 0 0 = scanNumNameLoop b (USize.ofNat (p + 4 + l)) false 1 x 0 := by
  have hL : b.data.toList.length = b.size := by simp
  have hpos := hX.pos
  have hd0 := hX.first (by omega)
  have hv : isWsN (byteL b.data.toList (p + 3 + 1)).toNat = false := isWs_of_digit hd0
  obtain ⟨ke, va⟩ := keyStep hp p 1 (fun k hk => by
      obtain rfl : k = 0 := by omega
      rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl)
    (by rw [show p + 1 + 1 = p + 2 by omega]; exact h4) (by rw [show p + 2 + 1 = p + 3 by omega]; exact h5) hv (by omega)
  rw [scanNumNameLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 1 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 1 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [keyAt_L hp _ _ (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega),
    sub_u hp (by omega)]
  have hk : evalKL b.data.toList p 1 = .kI := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1]
  rw [hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 1)) = USize.ofNat (p + 4 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega), toNat_u hp (by omega), show p + 3 + 1 = p + 4 by omega,
      hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 1)) (USize.ofNat (p + 4 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 1 = p + 4 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 1 = p + 4 by omega, hX.val]
  simp only [hne, show ((0 : UInt32) &&& 1 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 4 + l ≠ p + 3 + 1 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 4 + l by omega) (by omega)),
    hrd, show ((0 : UInt32) ||| 1) = 1 from rfl]

/-- The `"pre"` member of a num name payload at `p`. -/
theorem numLoop_pre {b : ByteArray} (hp : Plat b) (p l x n : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 112) (h2 : byteL b.data.toList (p + 2) = 114)
    (h3 : byteL b.data.toList (p + 3) = 101) (h4 : byteL b.data.toList (p + 4) = 34) (h5 : byteL b.data.toList (p + 5) = 58)
    (hX : DigRun b.data.toList (p + 6) l x) (hlen : p + 6 + l < b.size) :
    scanNumNameLoop b (USize.ofNat p) true 1 n 0 = scanNumNameLoop b (USize.ofNat (p + 6 + l)) false 3 n x := by
  have hL : b.data.toList.length = b.size := by simp
  have hpos := hX.pos
  have hd0 := hX.first (by omega)
  have hv : isWsN (byteL b.data.toList (p + 3 + 3)).toNat = false := isWs_of_digit hd0
  obtain ⟨ke, va⟩ := keyStep hp p 3 (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl)
    (by rw [show p + 1 + 3 = p + 4 by omega]; exact h4) (by rw [show p + 2 + 3 = p + 5 by omega]; exact h5) hv (by omega)
  rw [scanNumNameLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 3 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 3 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [keyAt_L hp _ _ (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega),
    sub_u hp (by omega)]
  have hk : evalKL b.data.toList p 3 = .kPre := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, show p + 2 + 1 = p + 3 by omega]
  rw [hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 3)) = USize.ofNat (p + 6 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega), toNat_u hp (by omega), show p + 3 + 3 = p + 6 by omega,
      hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 3)) (USize.ofNat (p + 6 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 3 = p + 6 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 3 = p + 6 by omega, hX.val]
  simp only [hne, show ((1 : UInt32) &&& 2 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 6 + l ≠ p + 3 + 3 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 6 + l by omega) (by omega)),
    hrd, show ((1 : UInt32) ||| 2) = 3 from rfl]

theorem numLoop_comma {b : ByteArray} (hp : Plat b) (p x : Nat) (h0 : byteL b.data.toList p = 44) (hlen : p + 1 < b.size) :
    scanNumNameLoop b (USize.ofNat p) false 1 x 0 = scanNumNameLoop b (USize.ofNat (p + 1)) true 1 x 0 := by
  rw [scanNumNameLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

theorem numLoop_end {b : ByteArray} (hp : Plat b) (p x n : Nat) (h0 : byteL b.data.toList p = 125)
    (hlen : p < b.size) :
    scanNumNameLoop b (USize.ofNat p) false 3 n x = .ok (.num x n) (USize.ofNat (p + 1)) := by
  rw [scanNumNameLoop, dif_pos (ult_u hp hlen), uget_u hp h0 hlen (ult_u hp hlen)]
  simp only [show isWs (125 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.false_and, show ((3 : UInt32) &&& 3 != 3) = false from rfl, uadd1_u hp (show p + 1 ≤ b.size by omega)]

/-! ## The model -/

def gNM : List UInt8 := [44, 34, 110, 117, 109, 34, 58, 123, 34, 105, 34, 58]  -- ,"num":{"i":
def gNP : List UInt8 := [44, 34, 112, 114, 101, 34, 58]  -- ,"pre":

/-- **The num name line's match**: `{"in":N,"num":{"i":I,"pre":P}}` and a newline at `p`, giving
`(I, P, N, the position after the newline)`. -/
def fastNumL (bs : List UInt8) (p : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if litsL bs p gNH 0 then
    match digL bs (p + 6) with
    | some (n, p1) =>
      if litsL bs p1 gNM 0 then
        match digL bs (p1 + 12) with
        | some (x, p2) =>
          if litsL bs p2 gNP 0 then
            match digL bs (p2 + 7) with
            | some (pr, p3) => if litsL bs p3 gLE 0 then some (x, pr, n, p3 + 3) else none
            | none => none
          else none
        | none => none
      else none
    | none => none
  else none

/-- **The num name line's fast match is sound.** -/
theorem fastNumL_sound {b : ByteArray} (hp : Plat b) (i : USize) (x pr n q : Nat)
    (h : fastNumL b.data.toList i.toNat = some (x, pr, n, q)) :
    scanLineFwd b i = .ok (.name n (.num pr x)) (USize.ofNat q) := by
  have hL : b.data.toList.length = b.size := by simp
  generalize hpd : i.toNat = p at h
  unfold fastNumL at h
  split at h
  case isFalse => cases h
  rename_i hl0
  split at h
  case h_2 => cases h
  rename_i n' p1 hN
  split at h
  case isFalse => cases h
  rename_i hl1
  split at h
  case h_2 => cases h
  rename_i x' p2 hI
  split at h
  case isFalse => cases h
  rename_i hl2
  split at h
  case h_2 => cases h
  rename_i pr' p3 hP
  split at h
  case isFalse => cases h
  rename_i hl3
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have gH := litsL_get gNH 0 hl0
  have gA := litsL_get gNM 0 hl1
  have gK := litsL_get gNP 0 hl2
  have gT := litsL_get gLE 0 hl3
  simp only [Nat.add_zero] at gH gA gK gT
  have h0 : byteL b.data.toList (p + 0) = 123 := (gH 0 (by decide)).trans rfl
  have h1 : byteL b.data.toList (p + 1) = 34 := (gH 1 (by decide)).trans rfl
  have h2 : byteL b.data.toList (p + 2) = 105 := (gH 2 (by decide)).trans rfl
  have h3 : byteL b.data.toList (p + 3) = 110 := (gH 3 (by decide)).trans rfl
  have h4 : byteL b.data.toList (p + 4) = 34 := (gH 4 (by decide)).trans rfl
  have h5 : byteL b.data.toList (p + 5) = 58 := (gH 5 (by decide)).trans rfl
  have a0 : byteL b.data.toList (p1 + 0) = 44 := (gA 0 (by decide)).trans rfl
  have a1 : byteL b.data.toList (p1 + 1) = 34 := (gA 1 (by decide)).trans rfl
  have a2 : byteL b.data.toList (p1 + 2) = 110 := (gA 2 (by decide)).trans rfl
  have a3 : byteL b.data.toList (p1 + 3) = 117 := (gA 3 (by decide)).trans rfl
  have a4 : byteL b.data.toList (p1 + 4) = 109 := (gA 4 (by decide)).trans rfl
  have a5 : byteL b.data.toList (p1 + 5) = 34 := (gA 5 (by decide)).trans rfl
  have a6 : byteL b.data.toList (p1 + 6) = 58 := (gA 6 (by decide)).trans rfl
  have a7 : byteL b.data.toList (p1 + 7) = 123 := (gA 7 (by decide)).trans rfl
  have a8 : byteL b.data.toList (p1 + 8) = 34 := (gA 8 (by decide)).trans rfl
  have a9 : byteL b.data.toList (p1 + 9) = 105 := (gA 9 (by decide)).trans rfl
  have a10 : byteL b.data.toList (p1 + 10) = 34 := (gA 10 (by decide)).trans rfl
  have a11 : byteL b.data.toList (p1 + 11) = 58 := (gA 11 (by decide)).trans rfl
  have k0 : byteL b.data.toList (p2 + 0) = 44 := (gK 0 (by decide)).trans rfl
  have k1 : byteL b.data.toList (p2 + 1) = 34 := (gK 1 (by decide)).trans rfl
  have k2 : byteL b.data.toList (p2 + 2) = 112 := (gK 2 (by decide)).trans rfl
  have k3 : byteL b.data.toList (p2 + 3) = 114 := (gK 3 (by decide)).trans rfl
  have k4 : byteL b.data.toList (p2 + 4) = 101 := (gK 4 (by decide)).trans rfl
  have k5 : byteL b.data.toList (p2 + 5) = 34 := (gK 5 (by decide)).trans rfl
  have k6 : byteL b.data.toList (p2 + 6) = 58 := (gK 6 (by decide)).trans rfl
  have t0 : byteL b.data.toList (p3 + 0) = 125 := (gT 0 (by decide)).trans rfl
  have t1 : byteL b.data.toList (p3 + 1) = 125 := (gT 1 (by decide)).trans rfl
  have t2 : byteL b.data.toList (p3 + 2) = 10 := (gT 2 (by decide)).trans rfl
  simp only [Nat.add_zero] at h0 a0 k0 t0
  have en : b.data.toList.length > p3 + 2 := byteL_lt t2 (by decide)
  obtain ⟨dN, pN⟩ := digL_run hN
  obtain ⟨dI, pI⟩ := digL_run hI
  obtain ⟨dP, pP⟩ := digL_run hP
  obtain ⟨ln, rfl⟩ : ∃ l, p1 = p + 6 + l := ⟨p1 - (p + 6), by omega⟩
  obtain ⟨li, rfl⟩ : ∃ l, p2 = p + 6 + ln + 12 + l := ⟨p2 - (p + 6 + ln + 12), by omega⟩
  obtain ⟨lp, rfl⟩ : ∃ l, p3 = p + 6 + ln + 12 + li + 7 + l := ⟨p3 - (p + 6 + ln + 12 + li + 7), by omega⟩
  rw [show p + 6 + ln - (p + 6) = ln by omega] at dN
  rw [show p + 6 + ln + 12 + li - (p + 6 + ln + 12) = li by omega] at dI
  rw [show p + 6 + ln + 12 + li + 7 + lp - (p + 6 + ln + 12 + li + 7) = lp by omega] at dP
  have := dN.pos; have := dI.pos; have := dP.pos
  -- the num name payload at `p1 + 7`
  have hpay : scanNumName b (USize.ofNat (p + 6 + ln + 7)) = .ok (.num pr' x') (USize.ofNat (p + 6 + ln + 12 + li + 7 + lp + 1)) := by
    rw [scanNumName, byteAt_eq hp, toNat_u hp (by omega)]
    have a7' : (b.data.toList[p + 6 + ln + 7]?.getD 0) = 123 := a7
    rw [a7']
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [uadd1_u hp (show p + 6 + ln + 7 + 1 ≤ b.size by omega)]
    rw [numLoop_i hp (p + 6 + ln + 7 + 1) li x'
      (by rw [show p + 6 + ln + 7 + 1 = p + 6 + ln + 8 by omega]; exact a8)
      (by rw [show p + 6 + ln + 7 + 1 + 1 = p + 6 + ln + 9 by omega]; exact a9)
      (by rw [show p + 6 + ln + 7 + 1 + 2 = p + 6 + ln + 10 by omega]; exact a10)
      (by rw [show p + 6 + ln + 7 + 1 + 3 = p + 6 + ln + 11 by omega]; exact a11)
      (by rw [show p + 6 + ln + 7 + 1 + 4 = p + 6 + ln + 12 by omega]; exact dI) (by omega)]
    rw [show p + 6 + ln + 7 + 1 + 4 + li = p + 6 + ln + 12 + li by omega, numLoop_comma hp _ x' k0 (by omega)]
    rw [numLoop_pre hp (p + 6 + ln + 12 + li + 1) lp pr' x'
      (by rw [show p + 6 + ln + 12 + li + 1 = p + 6 + ln + 12 + li + 1 by omega]; exact k1)
      (by rw [show p + 6 + ln + 12 + li + 1 + 1 = p + 6 + ln + 12 + li + 2 by omega]; exact k2)
      (by rw [show p + 6 + ln + 12 + li + 1 + 2 = p + 6 + ln + 12 + li + 3 by omega]; exact k3)
      (by rw [show p + 6 + ln + 12 + li + 1 + 3 = p + 6 + ln + 12 + li + 4 by omega]; exact k4)
      (by rw [show p + 6 + ln + 12 + li + 1 + 4 = p + 6 + ln + 12 + li + 5 by omega]; exact k5)
      (by rw [show p + 6 + ln + 12 + li + 1 + 5 = p + 6 + ln + 12 + li + 6 by omega]; exact k6)
      (by rw [show p + 6 + ln + 12 + li + 1 + 6 = p + 6 + ln + 12 + li + 7 by omega]; exact dP) (by omega)]
    rw [show p + 6 + ln + 12 + li + 1 + 6 + lp = p + 6 + ln + 12 + li + 7 + lp by omega]
    exact numLoop_end hp (p + 6 + ln + 12 + li + 7 + lp) pr' x' t0 (by omega)
  have hfw : scanLineLoop b (USize.ofNat (p + 1)) true 0 0 .absent =
      .ok (.name n' (.num pr' x')) (USize.ofNat (p + 6 + ln + 12 + li + 7 + lp + 2)) := by
    rw [lineLoop_inP hp (p + 1) ln n' _ h1 h2 h3 h4 h5 (by rw [show p + 1 + 5 = p + 6 by omega]; exact dN) (by omega)]
    rw [show p + 1 + 5 + ln = p + 6 + ln by omega, lineLoop_commaP hp _ 1 n' _ a0 (by omega)]
    rw [lineLoop_num hp (p + 6 + ln + 1) (p + 6 + ln + 12 + li + 7 + lp + 1) 1 n' _ a1 a2 a3 a4 a5 a6
      (by rw [show p + 6 + ln + 1 + 6 = p + 6 + ln + 7 by omega]; exact a7)
      (by rw [show p + 6 + ln + 1 + 6 = p + 6 + ln + 7 by omega]; exact hpay) (by omega) (by omega)]
    exact lineLoop_endN hp (p + 6 + ln + 12 + li + 7 + lp + 1) n' _ t1 (by omega)
  rw [show p + 6 + ln + 12 + li + 7 + lp + 3 = p + 6 + ln + 12 + li + 7 + lp + 2 + 1 by omega, lineFwd_of_loop hp i p _ _ hpd h0 hfw t2 (by omega) (by omega)]

end ConPanqueque.Scan.FA
