import ConPanqueque.Scan.FastAppL

open ConLeche.Frontend
namespace ConPanqueque.Scan.FA

/-! # The str name line's fast match

`fastStrAL` matches the prefix `{"in":N,"str":{"pre":P,"str":"` of a name line, the string's opening quote
at `q`; con-leche's string scanner then reads the string from `q` to its closing quote `ee`, and `"}}` and a
newline follow it (`gTl` at `ee`).  `fastStrL_sound` ties the three to `scanLineFwd`, through the members of
`scanLineLoop` and `scanStrNameLoop` one by one (as the app line's, `FastAppL.lean`). -/

/-- The `"in"` member at `p`. -/
theorem lineLoop_inP {b : ByteArray} (hp : Plat b) (p le e : Nat) (pl : LinePayload)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 105) (h2 : byteL b.data.toList (p + 2) = 110)
    (h3 : byteL b.data.toList (p + 3) = 34) (h4 : byteL b.data.toList (p + 4) = 58)
    (hE : DigRun b.data.toList (p + 5) le e) (hlen : p + 5 + le < b.size) :
    scanLineLoop b (USize.ofNat p) true 0 0 pl = scanLineLoop b (USize.ofNat (p + 5 + le)) false 1 e pl := by
  have hL : b.data.toList.length = b.size := by simp
  have hpos := hE.pos
  have hd0 := hE.first (by omega)
  have hv : isWsN (byteL b.data.toList (p + 3 + 2)).toNat = false := isWs_of_digit hd0
  obtain ⟨ke, va⟩ := keyStep hp p 2 (fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl)
    (by rw [show p + 1 + 2 = p + 3 by omega]; exact h3) (by rw [show p + 2 + 2 = p + 4 by omega]; exact h4) hv (by omega)
  rw [scanLineLoop.eq_def b (USize.ofNat p)]
  rw [dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 2 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 2 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [keyAt_L hp _ _ (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega),
    sub_u hp (by omega)]
  have hk : evalKL b.data.toList p 2 = .kIn := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2]
  rw [hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 2)) = USize.ofNat (p + 5 + le) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega), toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega,
      hE.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 2)) (USize.ofNat (p + 5 + le)) = e := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hE.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hE.val]
  simp only [hne, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 5 + le ≠ p + 3 + 2 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 5 + le by omega) (by omega)),
    hrd]

/-- The `"str"` member of a line at `p`, its payload (a `{`) at `p + 6` ending at `pE`. -/
theorem lineLoop_str {b : ByteArray} (hp : Plat b) (p pE : Nat) (ik : UInt8) (idx : Nat) (r : NameRec)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 115)
    (h2 : byteL b.data.toList (p + 2) = 116)
    (h3 : byteL b.data.toList (p + 3) = 114)
    (hq : byteL b.data.toList (p + 4) = 34) (hc : byteL b.data.toList (p + 5) = 58)
    (hb : byteL b.data.toList (p + 6) = 123)
    (hr : scanStrName b (USize.ofNat (p + 6)) = .ok r (USize.ofNat pE)) (hpE : p + 6 < pE) (hlen : pE ≤ b.size) :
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
  have hk : evalKL b.data.toList p 3 = .kStr := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, show p + 1 + 1 = p + 2 by omega, show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega, show p + 2 + 3 = p + 5 by omega, show p + 3 + 1 = p + 4 by omega, show p + 3 + 2 = p + 5 by omega, show p + 3 + 3 = p + 6 by omega]
  rw [hk, show p + 3 + 3 = p + 6 by omega]
  simp only [LinePayload.isAbsent, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr,
    dif_pos (lt_u hp (show p < pE by omega) hlen)]

/-- The closing `}` of a name line. -/
theorem lineLoop_endN {b : ByteArray} (hp : Plat b) (p e : Nat) (r : NameRec) (h0 : byteL b.data.toList p = 125)
    (hlen : p < b.size) :
    scanLineLoop b (USize.ofNat p) false 1 e (.name r) = .ok (.name e r) (USize.ofNat (p + 1)) := by
  rw [scanLineLoop, dif_pos (ult_u hp hlen), uget_u hp h0 hlen (ult_u hp hlen)]
  simp only [show isWs (125 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.false_and, uadd1_u hp (show p + 1 ≤ b.size by omega)]

/-- The `"pre"` member of a str name payload at `p`. -/
theorem strLoop_pre {b : ByteArray} (hp : Plat b) (p l x : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 112) (h2 : byteL b.data.toList (p + 2) = 114)
    (h3 : byteL b.data.toList (p + 3) = 101) (h4 : byteL b.data.toList (p + 4) = 34) (h5 : byteL b.data.toList (p + 5) = 58)
    (hX : DigRun b.data.toList (p + 6) l x) (hlen : p + 6 + l < b.size) :
    scanStrNameLoop b (USize.ofNat p) true 0 0 "" = scanStrNameLoop b (USize.ofNat (p + 6 + l)) false 1 x "" := by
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
  rw [scanStrNameLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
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
  simp only [hne, show ((0 : UInt32) &&& 1 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 6 + l ≠ p + 3 + 3 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 6 + l by omega) (by omega)),
    hrd, show ((0 : UInt32) ||| 1) = 1 from rfl]

theorem strLoop_comma {b : ByteArray} (hp : Plat b) (p x : Nat) (h0 : byteL b.data.toList p = 44) (hlen : p + 1 < b.size) :
    scanStrNameLoop b (USize.ofNat p) false 1 x "" = scanStrNameLoop b (USize.ofNat (p + 1)) true 1 x "" := by
  rw [scanStrNameLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

/-- The `"str"` member of a str name payload at `p`: the string at `p + 6`, read up to `e`. -/
theorem strLoop_str {b : ByteArray} (hp : Plat b) (p e x : Nat) (s : String)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 115) (h2 : byteL b.data.toList (p + 2) = 116)
    (h3 : byteL b.data.toList (p + 3) = 114) (h4 : byteL b.data.toList (p + 4) = 34) (h5 : byteL b.data.toList (p + 5) = 58)
    (h6 : byteL b.data.toList (p + 6) = 34)
    (hs : scanString b (USize.ofNat (p + 6)) = .ok s (USize.ofNat e)) (hpe : p + 6 < e) (hlen : e ≤ b.size) :
    scanStrNameLoop b (USize.ofNat p) true 1 x "" = scanStrNameLoop b (USize.ofNat e) false 3 x s := by
  have hL : b.data.toList.length = b.size := by simp
  have hv : isWsN (byteL b.data.toList (p + 3 + 3)).toNat = false := by
    rw [show p + 3 + 3 = p + 6 by omega, h6]; rfl
  obtain ⟨ke, va⟩ := keyStep hp p 3 (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl)
    (by rw [show p + 1 + 3 = p + 4 by omega]; exact h4) (by rw [show p + 2 + 3 = p + 5 by omega]; exact h5) hv (by omega)
  rw [scanStrNameLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 3 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 3 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [keyAt_L hp _ _ (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega),
    sub_u hp (by omega)]
  have hk : evalKL b.data.toList p 3 = .kStr := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, show p + 2 + 1 = p + 3 by omega]
  rw [hk, show p + 3 + 3 = p + 6 by omega]
  simp only [show ((1 : UInt32) &&& 2 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hs,
    dif_pos (lt_u hp (show p < e by omega) hlen), show ((1 : UInt32) ||| 2) = 3 from rfl]

theorem strLoop_end {b : ByteArray} (hp : Plat b) (p x : Nat) (s : String) (h0 : byteL b.data.toList p = 125)
    (hlen : p < b.size) :
    scanStrNameLoop b (USize.ofNat p) false 3 x s = .ok (.str x s) (USize.ofNat (p + 1)) := by
  rw [scanStrNameLoop, dif_pos (ult_u hp hlen), uget_u hp h0 hlen (ult_u hp hlen)]
  simp only [show isWs (125 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.false_and, show ((3 : UInt32) &&& 3 != 3) = false from rfl, uadd1_u hp (show p + 1 ≤ b.size by omega)]

/-! ## The model -/

def gNH : List UInt8 := [123, 34, 105, 110, 34, 58]  -- {"in":
def gSP : List UInt8 := [44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58]  -- ,"str":{"pre":
def gSK : List UInt8 := [44, 34, 115, 116, 114, 34, 58, 34]  -- ,"str":"
def gTl : List UInt8 := [34, 125, 125, 10]  -- "}}\n

/-- **The str name line's prefix match**: `{"in":N,"str":{"pre":P,"str":"` at `p`, giving
`(P, P, N, the string's opening quote)`. -/
def fastStrAL (bs : List UInt8) (p : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if litsL bs p gNH 0 then
    match digL bs (p + 6) with
    | some (n, p1) =>
      if litsL bs p1 gSP 0 then
        match digL bs (p1 + 14) with
        | some (pr, p2) => if litsL bs p2 gSK 0 then some (pr, pr, n, p2 + 7) else none
        | none => none
      else none
    | none => none
  else none

theorem fastStrAL_eq {bs : List UInt8} {p x y n q : Nat} (h : fastStrAL bs p = some (x, y, n, q)) : x = y := by
  unfold fastStrAL at h
  split at h
  case isFalse => cases h
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  omega

/-- **The str name line's fast match is sound**: the prefix, the string from its opening quote `q` to the
closing quote `ee`, and `"}}` and a newline at `ee`: con-leche's line scanner reads the same name record and
stops after the newline. -/
theorem fastStrL_sound {b : ByteArray} (hp : Plat b) (i : USize) (pr n q : Nat) (ee : USize) (s : String)
    (h : fastStrAL b.data.toList i.toNat = some (pr, pr, n, q))
    (hs : scanString b (USize.ofNat q) = .ok s (ee + 1)) (hqe : q + 1 ≤ ee.toNat) (hee : ee.toNat < b.size)
    (ht : litsL b.data.toList ee.toNat gTl 0 = true) :
    scanLineFwd b i = .ok (.name n (.str pr s)) (USize.ofNat (ee.toNat + 4)) := by
  have hL : b.data.toList.length = b.size := by simp
  generalize hpd : i.toNat = p at h
  generalize hE : ee.toNat = e at hqe hee ht ⊢
  have hee1 : ee + 1 = USize.ofNat (e + 1) := by
    rw [← uadd1_u hp (show e + 1 ≤ b.size by omega)]; congr 1; exact u_eq hE (by have := hp.room; omega) hp.bits
  rw [hee1] at hs
  unfold fastStrAL at h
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
  rename_i pr' p2 hP
  split at h
  case isFalse => cases h
  rename_i hl2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl, rfl⟩ := h
  have gH := litsL_get gNH 0 hl0
  have gS := litsL_get gSP 0 hl1
  have gK := litsL_get gSK 0 hl2
  have gT := litsL_get gTl 0 ht
  simp only [Nat.add_zero] at gH gS gK gT
  have h0 : byteL b.data.toList (p + 0) = 123 := (gH 0 (by decide)).trans rfl
  have h1 : byteL b.data.toList (p + 1) = 34 := (gH 1 (by decide)).trans rfl
  have h2 : byteL b.data.toList (p + 2) = 105 := (gH 2 (by decide)).trans rfl
  have h3 : byteL b.data.toList (p + 3) = 110 := (gH 3 (by decide)).trans rfl
  have h4 : byteL b.data.toList (p + 4) = 34 := (gH 4 (by decide)).trans rfl
  have h5 : byteL b.data.toList (p + 5) = 58 := (gH 5 (by decide)).trans rfl
  have a0 : byteL b.data.toList (p1 + 0) = 44 := (gS 0 (by decide)).trans rfl
  have a1 : byteL b.data.toList (p1 + 1) = 34 := (gS 1 (by decide)).trans rfl
  have a2 : byteL b.data.toList (p1 + 2) = 115 := (gS 2 (by decide)).trans rfl
  have a3 : byteL b.data.toList (p1 + 3) = 116 := (gS 3 (by decide)).trans rfl
  have a4 : byteL b.data.toList (p1 + 4) = 114 := (gS 4 (by decide)).trans rfl
  have a5 : byteL b.data.toList (p1 + 5) = 34 := (gS 5 (by decide)).trans rfl
  have a6 : byteL b.data.toList (p1 + 6) = 58 := (gS 6 (by decide)).trans rfl
  have a7 : byteL b.data.toList (p1 + 7) = 123 := (gS 7 (by decide)).trans rfl
  have a8 : byteL b.data.toList (p1 + 8) = 34 := (gS 8 (by decide)).trans rfl
  have a9 : byteL b.data.toList (p1 + 9) = 112 := (gS 9 (by decide)).trans rfl
  have a10 : byteL b.data.toList (p1 + 10) = 114 := (gS 10 (by decide)).trans rfl
  have a11 : byteL b.data.toList (p1 + 11) = 101 := (gS 11 (by decide)).trans rfl
  have a12 : byteL b.data.toList (p1 + 12) = 34 := (gS 12 (by decide)).trans rfl
  have a13 : byteL b.data.toList (p1 + 13) = 58 := (gS 13 (by decide)).trans rfl
  have k0 : byteL b.data.toList (p2 + 0) = 44 := (gK 0 (by decide)).trans rfl
  have k1 : byteL b.data.toList (p2 + 1) = 34 := (gK 1 (by decide)).trans rfl
  have k2 : byteL b.data.toList (p2 + 2) = 115 := (gK 2 (by decide)).trans rfl
  have k3 : byteL b.data.toList (p2 + 3) = 116 := (gK 3 (by decide)).trans rfl
  have k4 : byteL b.data.toList (p2 + 4) = 114 := (gK 4 (by decide)).trans rfl
  have k5 : byteL b.data.toList (p2 + 5) = 34 := (gK 5 (by decide)).trans rfl
  have k6 : byteL b.data.toList (p2 + 6) = 58 := (gK 6 (by decide)).trans rfl
  have k7 : byteL b.data.toList (p2 + 7) = 34 := (gK 7 (by decide)).trans rfl
  simp only [Nat.add_zero] at h0 a0 k0
  have t1 : byteL b.data.toList (e + 1) = 125 := (gT 1 (by decide)).trans rfl
  have t2 : byteL b.data.toList (e + 2) = 125 := (gT 2 (by decide)).trans rfl
  have t3 : byteL b.data.toList (e + 3) = 10 := (gT 3 (by decide)).trans rfl
  have en : b.data.toList.length > e + 3 := byteL_lt t3 (by decide)
  obtain ⟨dN, pN⟩ := digL_run hN
  obtain ⟨dP, pP⟩ := digL_run hP
  obtain ⟨ln, rfl⟩ : ∃ l, p1 = p + 6 + l := ⟨p1 - (p + 6), by omega⟩
  obtain ⟨lp, rfl⟩ : ∃ l, p2 = p + 6 + ln + 14 + l := ⟨p2 - (p + 6 + ln + 14), by omega⟩
  rw [show p + 6 + ln - (p + 6) = ln by omega] at dN
  rw [show p + 6 + ln + 14 + lp - (p + 6 + ln + 14) = lp by omega] at dP
  have := dN.pos; have := dP.pos
  -- the str name payload at `v = p1 + 7`
  have hpay : scanStrName b (USize.ofNat (p + 6 + ln + 7)) = .ok (.str pr' s) (USize.ofNat (e + 2)) := by
    rw [scanStrName, byteAt_eq hp, toNat_u hp (by omega)]
    have a7' : (b.data.toList[p + 6 + ln + 7]?.getD 0) = 123 := a7
    rw [a7']
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [uadd1_u hp (show p + 6 + ln + 7 + 1 ≤ b.size by omega)]
    rw [strLoop_pre hp (p + 6 + ln + 7 + 1) lp pr'
      (by rw [show p + 6 + ln + 7 + 1 = p + 6 + ln + 8 by omega]; exact a8)
      (by rw [show p + 6 + ln + 7 + 1 + 1 = p + 6 + ln + 9 by omega]; exact a9)
      (by rw [show p + 6 + ln + 7 + 1 + 2 = p + 6 + ln + 10 by omega]; exact a10)
      (by rw [show p + 6 + ln + 7 + 1 + 3 = p + 6 + ln + 11 by omega]; exact a11)
      (by rw [show p + 6 + ln + 7 + 1 + 4 = p + 6 + ln + 12 by omega]; exact a12)
      (by rw [show p + 6 + ln + 7 + 1 + 5 = p + 6 + ln + 13 by omega]; exact a13)
      (by rw [show p + 6 + ln + 7 + 1 + 6 = p + 6 + ln + 14 by omega]; exact dP) (by omega)]
    rw [show p + 6 + ln + 7 + 1 + 6 + lp = p + 6 + ln + 14 + lp by omega, strLoop_comma hp _ pr' k0 (by omega)]
    rw [strLoop_str hp (p + 6 + ln + 14 + lp + 1) (e + 1) pr' s k1
      (by rw [show p + 6 + ln + 14 + lp + 1 + 1 = p + 6 + ln + 14 + lp + 2 by omega]; exact k2)
      (by rw [show p + 6 + ln + 14 + lp + 1 + 2 = p + 6 + ln + 14 + lp + 3 by omega]; exact k3)
      (by rw [show p + 6 + ln + 14 + lp + 1 + 3 = p + 6 + ln + 14 + lp + 4 by omega]; exact k4)
      (by rw [show p + 6 + ln + 14 + lp + 1 + 4 = p + 6 + ln + 14 + lp + 5 by omega]; exact k5)
      (by rw [show p + 6 + ln + 14 + lp + 1 + 5 = p + 6 + ln + 14 + lp + 6 by omega]; exact k6)
      (by rw [show p + 6 + ln + 14 + lp + 1 + 6 = p + 6 + ln + 14 + lp + 7 by omega]; exact k7)
      (by rw [show p + 6 + ln + 14 + lp + 1 + 6 = p + 6 + ln + 14 + lp + 7 by omega]; exact hs) (by omega) (by omega)]
    exact strLoop_end hp (e + 1) pr' s t1 (by omega)
  have hfw : scanLineLoop b (USize.ofNat (p + 1)) true 0 0 .absent =
      .ok (.name n' (.str pr' s)) (USize.ofNat (e + 3)) := by
    rw [lineLoop_inP hp (p + 1) ln n' _ h1 h2 h3 h4 h5 (by rw [show p + 1 + 5 = p + 6 by omega]; exact dN) (by omega)]
    rw [show p + 1 + 5 + ln = p + 6 + ln by omega, lineLoop_commaP hp _ 1 n' _ a0 (by omega)]
    rw [lineLoop_str hp (p + 6 + ln + 1) (e + 2) 1 n' _ a1 a2 a3 a4 a5 a6
      (by rw [show p + 6 + ln + 1 + 6 = p + 6 + ln + 7 by omega]; exact a7)
      (by rw [show p + 6 + ln + 1 + 6 = p + 6 + ln + 7 by omega]; exact hpay) (by omega) (by omega)]
    exact lineLoop_endN hp (e + 2) n' _ t2 (by omega)
  rw [show e + 4 = e + 3 + 1 by omega, lineFwd_of_loop hp i p _ _ hpd h0 hfw t3 (by omega) (by omega)]

end ConPanqueque.Scan.FA
