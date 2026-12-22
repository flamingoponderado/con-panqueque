import ConPanqueque.Scan.Line
import ConPanqueque.Scan.Keys
open ConLeche.Frontend
namespace ConPanqueque.Scan.FA

theorem getElem_of_byteL {bs : List UInt8} {p : Nat} {c : UInt8} (h : byteL bs p = c) (hp : p < bs.length) :
    bs[p] = c := by
  simp only [byteL, List.getElem?_eq_getElem hp, Option.getD_some] at h; exact h

theorem skipL_byte {pr : Nat → Bool} {bs : List UInt8} {j : Nat} {c : UInt8} (h : byteL bs j = c)
    (hj : j < bs.length) : skipL pr bs j = if pr c.toNat then skipL pr bs (j + 1) else j := by
  rw [skipL_step pr bs j hj, getElem_of_byteL h hj]

/-- The digit run at `p` has `l` digits (1 to 18, no leading zero unless alone), value `x`. -/
structure DigRun (bs : List UInt8) (p l x : Nat) : Prop where
  run : skipDigitsL bs p = p + l
  pos : 1 ≤ l
  short : l ≤ 18
  lz : byteL bs p = 48 → l = 1
  val : readL bs p (p + l) 0 = x

theorem DigRun.numEnd {bs : List UInt8} {p l x : Nat} (h : DigRun bs p l x) : numEndL bs p = p + l := by
  have := h.pos
  unfold numEndL
  simp only [h.run]
  rw [if_neg (by omega)]
  rw [if_neg]
  intro ⟨h1, h2⟩
  have := h.lz (by simpa [byteL] using UInt8.toNat_inj.mp (by simpa using h1))
  omega

theorem u_add {b : ByteArray} (hp : Plat b) (j : USize) (k : Nat) (h : j.toNat + k ≤ b.size) :
    (j + USize.ofNat k).toNat = j.toNat + k := usize_add_toNat hp.bits j k (by have := hp.room; omega)

theorem u_add1 {b : ByteArray} (hp : Plat b) (j : USize) (h : j.toNat + 1 ≤ b.size) :
    (j + 1).toNat = j.toNat + 1 := u_add hp j 1 h


theorem u_eq {a : USize} {n : Nat} (h : a.toNat = n) (hn : n < 2 ^ 64) (h64 : System.Platform.numBits = 64) :
    a = USize.ofNat n := by
  apply USize.toNat_inj.mp
  rw [h, USize.toNat_ofNat']; simp only [USize.size_eq_two_pow, h64]; exact (Nat.mod_eq_of_lt hn).symm

theorem isWs_byte {c : UInt8} {k : Nat} (h : c = UInt8.ofNat k) (hk : k < 256) (hw : isWsN k = false) : isWs c = false := by
  rw [isWs_eq, h]; simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hk] using hw

theorem toNat_u {b : ByteArray} (hp : Plat b) {p : Nat} (h : p ≤ b.size + 64) : (USize.ofNat p).toNat = p := by
  rw [USize.toNat_ofNat']; simp only [hp.bits]; exact Nat.mod_eq_of_lt (by have := hp.room; omega)

theorem uget_u {b : ByteArray} (hp : Plat b) {p : Nat} {c : UInt8} (h : byteL b.data.toList p = c) (hl : p < b.size)
    (h' : USize.ofNat p < b.usize) : b.uget (USize.ofNat p) (usizeInBounds b _ h') = c := by
  rw [uget_eq b _ (by rw [toNat_u hp (by omega)]; exact hl) h']
  simp only [toNat_u hp (by omega : p ≤ b.size + 64)]
  exact getElem_of_byteL h (by simpa using hl)

theorem ult_u {b : ByteArray} (hp : Plat b) {p : Nat} (hl : p < b.size) : USize.ofNat p < b.usize :=
  (hp.lt_iff _).mpr (by rw [toNat_u hp (by omega)]; exact hl)

theorem uadd_u {b : ByteArray} (hp : Plat b) {p k : Nat} (h : p + k ≤ b.size) :
    USize.ofNat p + USize.ofNat k = USize.ofNat (p + k) := by
  apply USize.toNat_inj.mp
  rw [usize_add_toNat hp.bits _ k (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega),
    toNat_u hp (by omega)]

theorem uadd1_u {b : ByteArray} (hp : Plat b) {p : Nat} (h : p + 1 ≤ b.size) :
    USize.ofNat p + 1 = USize.ofNat (p + 1) := uadd_u hp h

theorem appLoop_end {b : ByteArray} (hp : Plat b) (pf a f : Nat) (k0 : byteL b.data.toList pf = 125)
    (hlen : pf < b.size) :
    scanAppExprLoop b (USize.ofNat pf) false 3 a f = .ok (.app f a) (USize.ofNat (pf + 1)) := by
  rw [scanAppExprLoop, dif_pos (ult_u hp hlen), uget_u hp k0 hlen (ult_u hp hlen)]
  simp only [show isWs (125 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.false_and, show ((3 : UInt32) &&& 3 != 3) = false from rfl, uadd1_u hp (show pf + 1 ≤ b.size by omega)]

theorem skipL_run {pr : Nat → Bool} {bs : List UInt8} :
    ∀ (l j : Nat), (∀ k < l, pr (byteL bs (j + k)).toNat = true) → j + l ≤ bs.length →
      skipL pr bs j = skipL pr bs (j + l) := by
  intro l
  induction l with
  | zero => intro j _ _; rfl
  | succ l ih =>
    intro j hk hl
    have h0 := hk 0 (by omega)
    rw [skipL_step pr bs j (by omega)]
    have : bs[j] = byteL bs j := by simp [byteL, List.getElem?_eq_getElem (show j < bs.length by omega)]
    rw [this, show j + 0 = j by omega] at *
    rw [if_pos h0, ih (j + 1) (fun k hk' => by rw [show j + 1 + k = j + (k + 1) by omega]; exact hk (k + 1) (by omega)) (by omega)]
    rw [show j + 1 + l = j + (l + 1) by omega]

theorem skipL_stop {pr : Nat → Bool} {bs : List UInt8} {j : Nat} (h : pr (byteL bs j).toNat = false)
    (hj : j < bs.length) : skipL pr bs j = j := by
  rw [skipL_step pr bs j hj]
  have : bs[j] = byteL bs j := by simp [byteL, List.getElem?_eq_getElem hj]
  rw [this, if_neg (by simp [h])]

/-- A key `"…"` of `kl` bytes at `p`, its colon, and a value at `p + kl + 3`. -/
theorem keyStep {b : ByteArray} (hp : Plat b) (p kl : Nat)
    (hkey : ∀ k < kl, isKeyN (byteL b.data.toList (p + 1 + k)).toNat = true)
    (hc : byteL b.data.toList (p + 1 + kl) = 34) (hcol : byteL b.data.toList (p + 2 + kl) = 58)
    (hv : isWsN (byteL b.data.toList (p + 3 + kl)).toNat = false) (hlen : p + 3 + kl < b.size) :
    keyEnd b (USize.ofNat p + 1) = USize.ofNat (p + 1 + kl) ∧
      valueAt b (USize.ofNat p) (USize.ofNat (p + 1 + kl)) = USize.ofNat (p + 3 + kl) := by
  have hL : b.data.toList.length = b.size := by simp
  have e1 : (keyEnd b (USize.ofNat p + 1)).toNat = p + 1 + kl := by
    have hc' : (b.data.toList[p + 1 + kl]?.getD 0) = 34 := hc
    have hsk : skipL isKeyN b.data.toList (p + 1) = p + 1 + kl := by
      rw [skipL_run kl (p + 1) hkey (by omega), skipL_stop (by rw [hc]; rfl) (by omega)]
    rw [keyEnd_eq hp _ _ rfl (by rw [uadd1_u hp (by omega), toNat_u hp (by omega), hsk, hc']; rfl),
      uadd1_u hp (by omega), toNat_u hp (by omega), keyEndL]
    simp only [hsk, hc', show (34 : UInt8).toNat = 34 from rfl, ↓reduceIte]
  have e2 : (valueAt b (USize.ofNat p) (USize.ofNat (p + 1 + kl))).toNat = p + 3 + kl := by
    rw [valueAt_eq hp _ _ (by rw [toNat_u hp (by omega)]; omega), toNat_u hp (by omega), toNat_u hp (by omega), valueAtL]
    have hcol' : (b.data.toList[p + 2 + kl]?.getD 0) = 58 := hcol
    unfold skipWsL
    rw [skipL_stop (pr := isWsN) (by rw [show p + 1 + kl + 1 = p + 2 + kl by omega, hcol]; rfl) (by omega),
      show p + 1 + kl + 1 = p + 2 + kl by omega]
    simp only [hcol', show (58 : UInt8).toNat = 58 from rfl, ↓reduceIte]
    rw [show p + 2 + kl + 1 = p + 3 + kl by omega, skipL_stop hv (by omega)]
  exact ⟨u_eq e1 (by have := hp.room; omega) hp.bits, u_eq e2 (by have := hp.room; omega) hp.bits⟩

theorem ne_u {b : ByteArray} (hp : Plat b) {p q : Nat} (hpq : p ≠ q) (h1 : p ≤ b.size) (h2 : q ≤ b.size) :
    (USize.ofNat p == USize.ofNat q) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have := congrArg USize.toNat h; rw [toNat_u hp (by omega), toNat_u hp (by omega)] at this; exact hpq this

theorem ne0_u {b : ByteArray} (hp : Plat b) {q : Nat} (hq : q ≠ 0) (h2 : q ≤ b.size) :
    (USize.ofNat q == 0) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have := congrArg USize.toNat h; rw [toNat_u hp (by omega)] at this; exact hq this

theorem lt_u {b : ByteArray} (hp : Plat b) {p q : Nat} (hpq : p < q) (h2 : q ≤ b.size) :
    USize.ofNat p < USize.ofNat q := by
  rw [USize.lt_iff_toNat_lt, toNat_u hp (by omega), toNat_u hp (by omega)]; exact hpq

theorem sub_u {b : ByteArray} (hp : Plat b) {p k : Nat} (h : p + 1 + k ≤ b.size) :
    (USize.ofNat (p + 1 + k) - (USize.ofNat p + 1)).toNat = k := by
  rw [uadd1_u hp (by omega), USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, toNat_u hp (by omega), toNat_u hp (by omega)]; omega),
    toNat_u hp (by omega), toNat_u hp (by omega)]; omega

/-- The key between the quotes at `p` and `p + 1 + k`. -/
theorem keyOf_L {b : ByteArray} (hp : Plat b) (p k : Nat) (h : p + 1 + k ≤ b.size)
    (hk : evalKL b.data.toList p k ≠ .kUnknown) :
    keyOfMember b (USize.ofNat p) (USize.ofNat (p + 1 + k)) = evalKL b.data.toList p k := by
  have e : keyAt b (USize.ofNat p) (USize.ofNat (p + 1 + k) - (USize.ofNat p + 1)) = evalKL b.data.toList p k := by
    rw [keyAt_L hp _ _ (by rw [toNat_u hp (by omega)]; have := hp.room; omega), toNat_u hp (by omega), sub_u hp h]
  rw [keyOfMember_eq (by rw [e]; exact hk), e]

theorem DigRun.first {bs : List UInt8} {p l x : Nat} (h : DigRun bs p l x) (hl : p + l ≤ bs.length) :
    isDigitN (byteL bs p).toNat = true := by
  have hr := h.run; have := h.pos
  cases hc : isDigitN (byteL bs p).toNat
  · rw [skipDigitsL, skipL_stop hc (by omega)] at hr; omega
  · rfl

theorem isWs_of_digit {c : Nat} (h : isDigitN c = true) : isWsN c = false := by
  simp only [isDigitN, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isWsN, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega

/-- The `"fn"` member at `p`. -/
theorem appLoop_fn {b : ByteArray} (hp : Plat b) (p lf f a : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 102) (h2 : byteL b.data.toList (p + 2) = 110)
    (h3 : byteL b.data.toList (p + 3) = 34) (h4 : byteL b.data.toList (p + 4) = 58)
    (hF : DigRun b.data.toList (p + 5) lf f) (hlen : p + 5 + lf < b.size) :
    scanAppExprLoop b (USize.ofNat p) true 1 a 0 = scanAppExprLoop b (USize.ofNat (p + 5 + lf)) false 3 a f := by
  have hL : b.data.toList.length = b.size := by simp
  have hpos := hF.pos
  have hd0 := hF.first (by omega)
  have hv : isWsN (byteL b.data.toList (p + 3 + 2)).toNat = false := isWs_of_digit hd0
  obtain ⟨ke, va⟩ := keyStep hp p 2 (fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl)
    (by rw [show p + 1 + 2 = p + 3 by omega]; exact h3) (by rw [show p + 2 + 2 = p + 4 by omega]; exact h4) hv (by omega)
  rw [scanAppExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 2 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 2 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 2 = .kFn := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 2)) = USize.ofNat (p + 5 + lf) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hF.run]; have := hF.pos; omega), toNat_u hp (by omega),
      show p + 3 + 2 = p + 5 by omega, hF.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 2)) (USize.ofNat (p + 5 + lf)) = f := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hF.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hF.val]
  simp only [hne, show ((1 : UInt32) &&& 2 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 5 + lf ≠ p + 3 + 2 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 5 + lf by omega) (by omega)),
    hrd, show ((1 : UInt32) ||| 2) = 3 from rfl]

/-- The `"arg"` member at `p`. -/
theorem appLoop_arg {b : ByteArray} (hp : Plat b) (p la a : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 97) (h2 : byteL b.data.toList (p + 2) = 114)
    (h3 : byteL b.data.toList (p + 3) = 103) (h4 : byteL b.data.toList (p + 4) = 34) (h5 : byteL b.data.toList (p + 5) = 58)
    (hA : DigRun b.data.toList (p + 6) la a) (hlen : p + 6 + la < b.size) :
    scanAppExprLoop b (USize.ofNat p) true 0 0 0 = scanAppExprLoop b (USize.ofNat (p + 6 + la)) false 1 a 0 := by
  have hL : b.data.toList.length = b.size := by simp
  have hpos := hA.pos
  have hd0 := hA.first (by omega)
  have hv : isWsN (byteL b.data.toList (p + 3 + 3)).toNat = false := isWs_of_digit hd0
  obtain ⟨ke, va⟩ := keyStep hp p 3 (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl)
    (by rw [show p + 1 + 3 = p + 4 by omega]; exact h4) (by rw [show p + 2 + 3 = p + 5 by omega]; exact h5) hv (by omega)
  rw [scanAppExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 3 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 3 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 3 = .kArg := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, show p + 2 + 1 = p + 3 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 3)) = USize.ofNat (p + 6 + la) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 3 = p + 6 by omega, hA.run]; have := hA.pos; omega), toNat_u hp (by omega),
      show p + 3 + 3 = p + 6 by omega, hA.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 3)) (USize.ofNat (p + 6 + la)) = a := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 3 = p + 6 by omega, hA.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 3 = p + 6 by omega, hA.val]
  simp only [hne, show ((0 : UInt32) &&& 1 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 6 + la ≠ p + 3 + 3 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 6 + la by omega) (by omega)),
    hrd, show ((0 : UInt32) ||| 1) = 1 from rfl]

theorem appLoop_comma {b : ByteArray} (hp : Plat b) (p a : Nat) (h0 : byteL b.data.toList p = 44) (hlen : p + 1 < b.size) :
    scanAppExprLoop b (USize.ofNat p) false 1 a 0 = scanAppExprLoop b (USize.ofNat (p + 1)) true 1 a 0 := by
  rw [scanAppExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

/-- `{"arg":A,"fn":F}` at `v` (`p0`). -/
theorem scanAppExpr_fast {b : ByteArray} (hp : Plat b) (v : USize) (p0 la a lf f : Nat)
    (hv : v.toNat = p0)
    (h0 : byteL b.data.toList p0 = 123) (h1 : byteL b.data.toList (p0+1) = 34)
    (h2 : byteL b.data.toList (p0+2) = 97) (h3 : byteL b.data.toList (p0+3) = 114)
    (h4 : byteL b.data.toList (p0+4) = 103) (h5 : byteL b.data.toList (p0+5) = 34)
    (h6 : byteL b.data.toList (p0+6) = 58)
    (hA : DigRun b.data.toList (p0+7) la a)
    (g0 : byteL b.data.toList (p0+7+la) = 44) (g1 : byteL b.data.toList (p0+7+la+1) = 34)
    (g2 : byteL b.data.toList (p0+7+la+2) = 102) (g3 : byteL b.data.toList (p0+7+la+3) = 110)
    (g4 : byteL b.data.toList (p0+7+la+4) = 34) (g5 : byteL b.data.toList (p0+7+la+5) = 58)
    (hF : DigRun b.data.toList (p0+7+la+6) lf f)
    (k0 : byteL b.data.toList (p0+7+la+6+lf) = 125)
    (hlen : p0+7+la+6+lf < b.size) :
    scanAppExpr b v = .ok (.app f a) (USize.ofNat (p0+7+la+6+lf+1)) := by
  have hL : b.data.toList.length = b.size := by simp
  have := hA.pos; have := hF.pos
  rw [scanAppExpr, byteAt_eq hp, hv]
  have h0' : (b.data.toList[p0]?.getD 0) = 123 := h0
  rw [h0']
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [show v + 1 = USize.ofNat (p0 + 1) by rw [← uadd1_u hp (show p0 + 1 ≤ b.size by omega)]; congr 1; exact u_eq hv (by have := hp.room; omega) hp.bits]
  rw [appLoop_arg hp (p0 + 1) la a h1 h2 h3 h4 h5 h6 (by rw [show p0 + 1 + 6 = p0 + 7 by omega]; exact hA) (by omega)]
  rw [show p0 + 1 + 6 + la = p0 + 7 + la by omega, appLoop_comma hp _ a g0 (by omega)]
  rw [appLoop_fn hp (p0 + 7 + la + 1) lf f a g1 (by rw [show p0+7+la+1+1 = p0+7+la+2 by omega]; exact g2)
    (by rw [show p0+7+la+1+2 = p0+7+la+3 by omega]; exact g3) (by rw [show p0+7+la+1+3 = p0+7+la+4 by omega]; exact g4)
    (by rw [show p0+7+la+1+4 = p0+7+la+5 by omega]; exact g5) (by rw [show p0+7+la+1+5 = p0+7+la+6 by omega]; exact hF) (by omega)]
  rw [show p0 + 7 + la + 1 + 5 + lf = p0 + 7 + la + 6 + lf by omega, appLoop_end hp _ a f k0 hlen]

/-- The `"app"` member at `p`, its payload ending at `pE`. -/
theorem lineLoop_app {b : ByteArray} (hp : Plat b) (p pE : Nat) (r : ExprRec)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 97) (h2 : byteL b.data.toList (p + 2) = 112)
    (h3 : byteL b.data.toList (p + 3) = 112) (h4 : byteL b.data.toList (p + 4) = 34) (h5 : byteL b.data.toList (p + 5) = 58)
    (h6 : byteL b.data.toList (p + 6) = 123)
    (hr : scanAppExpr b (USize.ofNat (p + 6)) = .ok r (USize.ofNat pE)) (hpE : p + 6 < pE) (hlen : pE ≤ b.size) :
    scanLineLoop b (USize.ofNat p) true 0 0 .absent = scanLineLoop b (USize.ofNat pE) false 0 0 (.expr r) := by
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
  rw [scanLineLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 3 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 3 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 3 = .kApp := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, show p + 2 + 1 = p + 3 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk, show p + 3 + 3 = p + 6 by omega]
  simp only [LinePayload.isAbsent, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr,
    dif_pos (lt_u hp (show p < pE by omega) hlen)]

theorem lineLoop_comma {b : ByteArray} (hp : Plat b) (p : Nat) (r : ExprRec) (h0 : byteL b.data.toList p = 44)
    (hlen : p + 1 < b.size) :
    scanLineLoop b (USize.ofNat p) false 0 0 (.expr r) = scanLineLoop b (USize.ofNat (p + 1)) true 0 0 (.expr r) := by
  rw [scanLineLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]
  all_goals (intros; simp_all)


/-- The `"ie"` member at `p`. -/
theorem lineLoop_ie {b : ByteArray} (hp : Plat b) (p le e : Nat) (r : ExprRec)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 105) (h2 : byteL b.data.toList (p + 2) = 101)
    (h3 : byteL b.data.toList (p + 3) = 34) (h4 : byteL b.data.toList (p + 4) = 58)
    (hE : DigRun b.data.toList (p + 5) le e) (hlen : p + 5 + le < b.size) :
    scanLineLoop b (USize.ofNat p) true 0 0 (.expr r) = scanLineLoop b (USize.ofNat (p + 5 + le)) false 3 e (.expr r) := by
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
  have hk : evalKL b.data.toList p 2 = .kIe := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 2)) = USize.ofNat (p + 5 + le) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hE.run]; have := hE.pos; omega), toNat_u hp (by omega),
      show p + 3 + 2 = p + 5 by omega, hE.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 2)) (USize.ofNat (p + 5 + le)) = e := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hE.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hE.val]
  simp only [hne, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 5 + le ≠ p + 3 + 2 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 5 + le by omega) (by omega)),
    hrd]

theorem lineLoop_end {b : ByteArray} (hp : Plat b) (p e : Nat) (r : ExprRec) (h0 : byteL b.data.toList p = 125)
    (hlen : p < b.size) :
    scanLineLoop b (USize.ofNat p) false 3 e (.expr r) = .ok (.expr e r) (USize.ofNat (p + 1)) := by
  rw [scanLineLoop, dif_pos (ult_u hp hlen), uget_u hp h0 hlen (ult_u hp hlen)]
  simp only [show isWs (125 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.false_and, uadd1_u hp (show p + 1 ≤ b.size by omega)]


/-! ## The model -/

def fL1 : List UInt8 := [123, 34, 97, 112, 112, 34, 58, 123, 34, 97, 114, 103, 34, 58]  -- {"app":{"arg":
def fL2 : List UInt8 := [44, 34, 102, 110, 34, 58]                                    -- ,"fn":
def fL3 : List UInt8 := [125, 44, 34, 105, 101, 34, 58]                               -- },"ie":
def fL4 : List UInt8 := [125, 10]                                                     -- }\n

/-- The digit run at `p` when it is 1 to 18 digits with no leading zero: its value and end. -/
def digL (bs : List UInt8) (p : Nat) : Option (Nat × Nat) :=
  let e := skipDigitsL bs p
  if p < e ∧ e ≤ p + 18 ∧ (byteL bs p = 48 → e = p + 1) then some (readL bs p e 0, e) else none

/-- **The app line's fast match**: `{"app":{"arg":A,"fn":F},"ie":E}` and a newline at `p`, giving
`(A, F, E, the position after the newline)`. -/
def fastAppL (bs : List UInt8) (p : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if litsL bs p fL1 0 then
    match digL bs (p + 14) with
    | some (a, pa) =>
      if litsL bs pa fL2 0 then
        match digL bs (pa + 6) with
        | some (f, pf) =>
          if litsL bs pf fL3 0 then
            match digL bs (pf + 7) with
            | some (e, pe) => if litsL bs pe fL4 0 then some (a, f, e, pe + 2) else none
            | none => none
          else none
        | none => none
      else none
    | none => none
  else none

theorem litsL_get {bs : List UInt8} {j : Nat} :
    ∀ (cs : List UInt8) (k : Nat), litsL bs j cs k = true → ∀ m < cs.length, byteL bs (j + k + m) = cs[m]! := by
  intro cs
  induction cs with
  | nil => intro k _ m hm; simp at hm
  | cons c cs ih =>
    intro k h m hm
    simp only [litsL, Bool.and_eq_true, beq_iff_eq] at h
    cases m with
    | zero => simpa using h.1
    | succ m =>
      have := ih (k + 1) h.2 m (by simp at hm; omega)
      rw [show j + k + (m + 1) = j + (k + 1) + m by omega, this]; simp

theorem byteL_lt {bs : List UInt8} {p : Nat} {c : UInt8} (h : byteL bs p = c) (hc : c ≠ 0) : p < bs.length := by
  cases Nat.lt_or_ge p bs.length with
  | inl h' => exact h'
  | inr h' => simp [byteL, List.getElem?_eq_none h'] at h; exact absurd h.symm hc

theorem digL_run {bs : List UInt8} {p x e : Nat} (h : digL bs p = some (x, e)) : DigRun bs p (e - p) x ∧ p < e := by
  unfold digL at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    obtain ⟨c1, c2, c3⟩ := hc
    exact ⟨⟨by omega, by omega, by omega, fun h0 => by have := c3 h0; omega, by rw [show p + (skipDigitsL bs p - p) = skipDigitsL bs p by omega]⟩, c1⟩
  · cases h


/-- **The fast match is sound**: where it matches, con-leche's line scanner reads the same record and
stops at the same position. -/
theorem fastAppL_sound {b : ByteArray} (hp : Plat b) (i : USize) (a f e q : Nat)
    (h : fastAppL b.data.toList i.toNat = some (a, f, e, q)) :
    scanLineFwd b i = .ok (.expr e (.app f a)) (USize.ofNat q) := by
  have hL : b.data.toList.length = b.size := by simp
  generalize hpd : i.toNat = p at h
  unfold fastAppL at h
  split at h
  case isFalse => cases h
  rename_i hl1
  split at h
  case h_2 => cases h
  rename_i a' pa hA
  split at h
  case isFalse => cases h
  rename_i hl2
  split at h
  case h_2 => cases h
  rename_i f' pf hF
  split at h
  case isFalse => cases h
  rename_i hl3
  split at h
  case h_2 => cases h
  rename_i e' pe hE
  split at h
  case isFalse => cases h
  rename_i hl4
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨dA, pA⟩ := digL_run hA
  obtain ⟨dF, pF⟩ := digL_run hF
  obtain ⟨dE, pE⟩ := digL_run hE
  have g1 := litsL_get fL1 0 hl1
  have g2 := litsL_get fL2 0 hl2
  have g3 := litsL_get fL3 0 hl3
  have g4 := litsL_get fL4 0 hl4
  simp only [Nat.add_zero] at g1 g2 g3 g4
  have q1 : b.data.toList.length > pe + 1 := byteL_lt (g4 1 (by decide)) (by decide)
  have a0 : byteL b.data.toList (p + 0) = 123 := (g1 0 (by decide)).trans rfl
  have a1 : byteL b.data.toList (p + 1) = 34 := (g1 1 (by decide)).trans rfl
  have a2 : byteL b.data.toList (p + 2) = 97 := (g1 2 (by decide)).trans rfl
  have a3 : byteL b.data.toList (p + 3) = 112 := (g1 3 (by decide)).trans rfl
  have a4 : byteL b.data.toList (p + 4) = 112 := (g1 4 (by decide)).trans rfl
  have a5 : byteL b.data.toList (p + 5) = 34 := (g1 5 (by decide)).trans rfl
  have a6 : byteL b.data.toList (p + 6) = 58 := (g1 6 (by decide)).trans rfl
  have a7 : byteL b.data.toList (p + 7) = 123 := (g1 7 (by decide)).trans rfl
  have a8 : byteL b.data.toList (p + 8) = 34 := (g1 8 (by decide)).trans rfl
  have a9 : byteL b.data.toList (p + 9) = 97 := (g1 9 (by decide)).trans rfl
  have a10 : byteL b.data.toList (p + 10) = 114 := (g1 10 (by decide)).trans rfl
  have a11 : byteL b.data.toList (p + 11) = 103 := (g1 11 (by decide)).trans rfl
  have a12 : byteL b.data.toList (p + 12) = 34 := (g1 12 (by decide)).trans rfl
  have a13 : byteL b.data.toList (p + 13) = 58 := (g1 13 (by decide)).trans rfl
  have b0 : byteL b.data.toList (pa + 0) = 44 := (g2 0 (by decide)).trans rfl
  have b1 : byteL b.data.toList (pa + 1) = 34 := (g2 1 (by decide)).trans rfl
  have b2 : byteL b.data.toList (pa + 2) = 102 := (g2 2 (by decide)).trans rfl
  have b3 : byteL b.data.toList (pa + 3) = 110 := (g2 3 (by decide)).trans rfl
  have b4 : byteL b.data.toList (pa + 4) = 34 := (g2 4 (by decide)).trans rfl
  have b5 : byteL b.data.toList (pa + 5) = 58 := (g2 5 (by decide)).trans rfl
  have c0 : byteL b.data.toList (pf + 0) = 125 := (g3 0 (by decide)).trans rfl
  have c1 : byteL b.data.toList (pf + 1) = 44 := (g3 1 (by decide)).trans rfl
  have c2 : byteL b.data.toList (pf + 2) = 34 := (g3 2 (by decide)).trans rfl
  have c3 : byteL b.data.toList (pf + 3) = 105 := (g3 3 (by decide)).trans rfl
  have c4 : byteL b.data.toList (pf + 4) = 101 := (g3 4 (by decide)).trans rfl
  have c5 : byteL b.data.toList (pf + 5) = 34 := (g3 5 (by decide)).trans rfl
  have c6 : byteL b.data.toList (pf + 6) = 58 := (g3 6 (by decide)).trans rfl
  have d0 : byteL b.data.toList (pe + 0) = 125 := (g4 0 (by decide)).trans rfl
  have d1 : byteL b.data.toList (pe + 1) = 10 := (g4 1 (by decide)).trans rfl
  simp only [Nat.add_zero] at a0 b0 c0 d0
  obtain ⟨la, rfl⟩ : ∃ la, pa = p + 14 + la := ⟨pa - (p + 14), by omega⟩
  obtain ⟨lf, rfl⟩ : ∃ lf, pf = p + 14 + la + 6 + lf := ⟨pf - (p + 14 + la + 6), by omega⟩
  obtain ⟨le, rfl⟩ : ∃ le, pe = p + 14 + la + 6 + lf + 7 + le := ⟨pe - (p + 14 + la + 6 + lf + 7), by omega⟩
  rw [show p + 14 + la - (p + 14) = la by omega] at dA
  rw [show p + 14 + la + 6 + lf - (p + 14 + la + 6) = lf by omega] at dF
  rw [show p + 14 + la + 6 + lf + 7 + le - (p + 14 + la + 6 + lf + 7) = le by omega] at dE
  have hla := dA.pos; have hlf := dF.pos; have hle := dE.pos
  -- the payload
  have hap : scanAppExpr b (USize.ofNat (p + 1 + 6)) = .ok (.app f' a') (USize.ofNat (p + 14 + la + 6 + lf + 1)) := by
    have := scanAppExpr_fast hp (USize.ofNat (p + 1 + 6)) (p + 7) la a' lf f' (toNat_u hp (by omega)) a7 a8 a9 a10 a11 a12 a13
      dA b0 b1 b2 b3 b4 b5 dF c0 (by omega)
    rw [this]
  have hfw : scanLineLoop b (USize.ofNat (p + 1)) true 0 0 .absent =
      .ok (.expr e' (.app f' a')) (USize.ofNat (p + 14 + la + 6 + lf + 7 + le + 1)) := by
    rw [lineLoop_app hp (p + 1) (p + 14 + la + 6 + lf + 1) _ a1 a2 a3 a4 a5 a6 a7 hap (by omega) (by omega)]
    rw [lineLoop_comma hp _ _ c1 (by omega)]
    rw [lineLoop_ie hp (p + 14 + la + 6 + lf + 1 + 1) le e' _ c2 c3 c4 c5 c6
      (by rw [show p + 14 + la + 6 + lf + 1 + 1 + 5 = p + 14 + la + 6 + lf + 7 by omega]; exact dE) (by omega)]
    rw [show p + 14 + la + 6 + lf + 1 + 1 + 5 + le = p + 14 + la + 6 + lf + 7 + le by omega]
    exact lineLoop_end hp _ e' _ d0 (by omega)
  have hws : skipWs b i = USize.ofNat p := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [skipWs_eq hp _ i rfl, hpd]
    exact skipL_stop (by rw [a0]; rfl) (by omega)
  rw [scanLineFwd]
  simp only [hws, byteAt_eq hp, toNat_u hp (show p ≤ b.size + 64 by omega)]
  have a0' : (b.data.toList[p]?.getD 0) = 123 := a0
  rw [a0']
  simp only [show ((123 : UInt8) == 10) = false from rfl, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  rw [uadd1_u hp (show p + 1 ≤ b.size by omega), hfw]
  simp only
  have hws2 : skipWs b (USize.ofNat (p + 14 + la + 6 + lf + 7 + le + 1)) = USize.ofNat (p + 14 + la + 6 + lf + 7 + le + 1) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [skipWs_eq hp _ _ rfl, toNat_u hp (by omega)]
    exact skipL_stop (by rw [d1]; rfl) (by omega)
  have d1' : (b.data.toList[p + 14 + la + 6 + lf + 7 + le + 1]?.getD 0) = 10 := d1
  simp only [hws2]
  rw [toNat_u hp (by omega), d1']
  simp only [beq_self_eq_true, ↓reduceIte, uadd1_u hp (show p + 14 + la + 6 + lf + 7 + le + 1 + 1 ≤ b.size by omega)]


/-! ## forallE and lam lines -/

theorem utf8_default : "default\"".toUTF8.data.toList = [100, 101, 102, 97, 117, 108, 116, 34] := by decide
theorem utf8_implicit : "implicit\"".toUTF8.data.toList = [105, 109, 112, 108, 105, 99, 105, 116, 34] := by decide
theorem utf8_strict : "strictImplicit\"".toUTF8.data.toList =
    [115, 116, 114, 105, 99, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34] := by decide
theorem utf8_inst : "instImplicit\"".toUTF8.data.toList = [105, 110, 115, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34] := by decide


def LD : List UInt8 := [100, 101, 102, 97, 117, 108, 116, 34]
def LI : List UInt8 := [105, 109, 112, 108, 105, 99, 105, 116, 34]
def LS : List UInt8 := [115, 116, 114, 105, 99, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34]
def LN : List UInt8 := [105, 110, 115, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34]

theorem matchLit_at {b : ByteArray} (hp : Plat b) (lit : ByteArray) (cs : List UInt8) (hcs : lit.data.toList = cs)
    (hl : lit.size < 2 ^ 32) (hz : ∀ x ∈ cs, x ≠ 0) (v : Nat) (hv : v + 1 + lit.size < 2 ^ 64) (hvb : v + 1 ≤ b.size) :
    matchLit b (USize.ofNat v + 1) lit 0 = litsL b.data.toList (v + 1) cs 0 := by
  have h1 : (USize.ofNat v + 1).toNat = v + 1 := by rw [uadd1_u hp hvb, toNat_u hp (by omega)]
  rw [matchLit_L hp lit hl (by rw [hcs]; exact hz) _ _ 0 rfl (by rw [h1]; simp; omega) (by simp), h1]
  simp [hcs]

theorem sbi_default {b : ByteArray} (hp : Plat b) (v : Nat) (h0 : byteL b.data.toList v = 34)
    (hl : litsL b.data.toList (v + 1) LD 0 = true) (hlen : v + 9 ≤ b.size) :
    scanBinderInfo b (USize.ofNat v) = .ok .default (USize.ofNat (v + 9)) := by
  have h0' : (b.data.toList[v]?.getD 0) = 34 := h0
  unfold scanBinderInfo
  rw [byteAt_eq hp, toNat_u hp (by omega), h0']
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [matchLit_at hp _ LD utf8_default (by decide) (by decide) v
    (by have := hp.room; have : "default\"".toUTF8.size = 8 := by decide
        omega) (by omega), hl]
  simp only [↓reduceIte]
  rw [← uadd_u hp (show v + 9 ≤ b.size by omega)]; rfl


theorem sbi_implicit {b : ByteArray} (hp : Plat b) (v : Nat) (h0 : byteL b.data.toList v = 34)
    (hl : litsL b.data.toList (v + 1) LI 0 = true) (hlen : v + 10 ≤ b.size) :
    scanBinderInfo b (USize.ofNat v) = .ok .implicit (USize.ofNat (v + 10)) := by
  have h0' : (b.data.toList[v]?.getD 0) = 34 := h0
  have hb1 : byteL b.data.toList (v + 1) = 105 := by
    have := litsL_get LI 0 hl 0 (by decide); simpa [LI] using this
  have hd : litsL b.data.toList (v + 1) LD 0 = false := by simp [LD, litsL, hb1]
  unfold scanBinderInfo
  rw [byteAt_eq hp, toNat_u hp (by omega), h0']
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [matchLit_at hp _ LD utf8_default (by decide) (by decide) v
    (by have := hp.room; have : "default\"".toUTF8.size = 8 := by decide
        omega) (by omega), hd]
  rw [matchLit_at hp _ LI utf8_implicit (by decide) (by decide) v
    (by have := hp.room; have : "implicit\"".toUTF8.size = 9 := by decide
        omega) (by omega), hl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← uadd_u hp (show v + 10 ≤ b.size by omega)]; rfl

theorem sbi_inst {b : ByteArray} (hp : Plat b) (v : Nat) (h0 : byteL b.data.toList v = 34)
    (hl : litsL b.data.toList (v + 1) LN 0 = true) (hlen : v + 14 ≤ b.size) :
    scanBinderInfo b (USize.ofNat v) = .ok .instImplicit (USize.ofNat (v + 14)) := by
  have h0' : (b.data.toList[v]?.getD 0) = 34 := h0
  have hb1 : byteL b.data.toList (v + 1) = 105 := by
    have := litsL_get LN 0 hl 0 (by decide); simpa [LN] using this
  have hb2 : byteL b.data.toList (v + 1 + 1) = 110 := by
    have := litsL_get LN 0 hl 1 (by decide); simpa [LN] using this
  have hd : litsL b.data.toList (v + 1) LD 0 = false := by simp [LD, litsL, hb1]
  have hi : litsL b.data.toList (v + 1) LI 0 = false := by simp [LI, litsL, hb1, hb2]
  have hs : litsL b.data.toList (v + 1) LS 0 = false := by simp [LS, litsL, hb1]
  unfold scanBinderInfo
  rw [byteAt_eq hp, toNat_u hp (by omega), h0']
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [matchLit_at hp _ LD utf8_default (by decide) (by decide) v
    (by have := hp.room; have : "default\"".toUTF8.size = 8 := by decide
        omega) (by omega), hd]
  rw [matchLit_at hp _ LI utf8_implicit (by decide) (by decide) v
    (by have := hp.room; have : "implicit\"".toUTF8.size = 9 := by decide
        omega) (by omega), hi]
  rw [matchLit_at hp _ LS utf8_strict (by decide) (by decide) v
    (by have := hp.room; have : "strictImplicit\"".toUTF8.size = 15 := by decide
        omega) (by omega), hs]
  rw [matchLit_at hp _ LN utf8_inst (by decide) (by decide) v
    (by have := hp.room; have : "instImplicit\"".toUTF8.size = 13 := by decide
        omega) (by omega), hl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← uadd_u hp (show v + 14 ≤ b.size by omega)]; rfl


/-- The `"binderInfo"` member at `p`, its value ending at `e`. -/
theorem allLoop_bi {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p e : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 98)
    (h2 : byteL b.data.toList (p + 2) = 105)
    (h3 : byteL b.data.toList (p + 3) = 110)
    (h4 : byteL b.data.toList (p + 4) = 100)
    (h5 : byteL b.data.toList (p + 5) = 101)
    (h6 : byteL b.data.toList (p + 6) = 114)
    (h7 : byteL b.data.toList (p + 7) = 73)
    (h8 : byteL b.data.toList (p + 8) = 110)
    (h9 : byteL b.data.toList (p + 9) = 102)
    (h10 : byteL b.data.toList (p + 10) = 111)
    (h11 : byteL b.data.toList (p + 11) = 34) (h12 : byteL b.data.toList (p + 12) = 58)
    (h13 : byteL b.data.toList (p + 13) = 34)
    (hsb : scanBinderInfo b (USize.ofNat (p + 13)) = .ok bi (USize.ofNat e)) (he : p + 13 < e) (hlen : e ≤ b.size) :
    scanForallExprLoop b (USize.ofNat p) true 0 .default 0 0 0 = scanForallExprLoop b (USize.ofNat e) false 1 bi 0 0 0 := by
  have hL : b.data.toList.length = b.size := by simp
  have hv : isWsN (byteL b.data.toList (p + 3 + 10)).toNat = false := by
    rw [show p + 3 + 10 = p + 13 by omega, h13]; rfl
  obtain ⟨ke, va⟩ := keyStep hp p 10 (fun k hk => by
      have : k < 10 := hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl
      · rw [show p + 1 + 3 = p + 4 by omega, h4]; rfl
      · rw [show p + 1 + 4 = p + 5 by omega, h5]; rfl
      · rw [show p + 1 + 5 = p + 6 by omega, h6]; rfl
      · rw [show p + 1 + 6 = p + 7 by omega, h7]; rfl
      · rw [show p + 1 + 7 = p + 8 by omega, h8]; rfl
      · rw [show p + 1 + 8 = p + 9 by omega, h9]; rfl
      · rw [show p + 1 + 9 = p + 10 by omega, h10]; rfl
      · omega)
    (by rw [show p + 1 + 10 = p + 11 by omega]; exact h11) (by rw [show p + 2 + 10 = p + 12 by omega]; exact h12) hv (by omega)
  rw [scanForallExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 10 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 10 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 10 = .kBinderInfo := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, show p + 1 + 1 = p + 2 by omega, show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 1 + 4 = p + 5 by omega, show p + 1 + 5 = p + 6 by omega, show p + 1 + 6 = p + 7 by omega, show p + 1 + 7 = p + 8 by omega, show p + 1 + 8 = p + 9 by omega, show p + 1 + 9 = p + 10 by omega, show p + 1 + 10 = p + 11 by omega, show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega, show p + 2 + 3 = p + 5 by omega, show p + 2 + 4 = p + 6 by omega, show p + 2 + 5 = p + 7 by omega, show p + 2 + 6 = p + 8 by omega, show p + 2 + 7 = p + 9 by omega, show p + 2 + 8 = p + 10 by omega, show p + 2 + 9 = p + 11 by omega, show p + 2 + 10 = p + 12 by omega, show p + 3 + 1 = p + 4 by omega, show p + 3 + 2 = p + 5 by omega, show p + 3 + 3 = p + 6 by omega, show p + 3 + 4 = p + 7 by omega, show p + 3 + 5 = p + 8 by omega, show p + 3 + 6 = p + 9 by omega, show p + 3 + 7 = p + 10 by omega, show p + 3 + 8 = p + 11 by omega, show p + 3 + 9 = p + 12 by omega, show p + 3 + 10 = p + 13 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk, show p + 3 + 10 = p + 13 by omega, hsb]
  simp only [ne0_u hp (show e ≠ 0 by omega) hlen, show ((0 : UInt32) &&& 1 != 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, dif_pos (lt_u hp (show p < e by omega) hlen), show ((0 : UInt32) ||| 1) = 1 from rfl]

/-- The `"binderInfo"` member at `p`, its value ending at `e`. -/
theorem lamLoop_bi {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p e : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 98)
    (h2 : byteL b.data.toList (p + 2) = 105)
    (h3 : byteL b.data.toList (p + 3) = 110)
    (h4 : byteL b.data.toList (p + 4) = 100)
    (h5 : byteL b.data.toList (p + 5) = 101)
    (h6 : byteL b.data.toList (p + 6) = 114)
    (h7 : byteL b.data.toList (p + 7) = 73)
    (h8 : byteL b.data.toList (p + 8) = 110)
    (h9 : byteL b.data.toList (p + 9) = 102)
    (h10 : byteL b.data.toList (p + 10) = 111)
    (h11 : byteL b.data.toList (p + 11) = 34) (h12 : byteL b.data.toList (p + 12) = 58)
    (h13 : byteL b.data.toList (p + 13) = 34)
    (hsb : scanBinderInfo b (USize.ofNat (p + 13)) = .ok bi (USize.ofNat e)) (he : p + 13 < e) (hlen : e ≤ b.size) :
    scanLamExprLoop b (USize.ofNat p) true 0 .default 0 0 0 = scanLamExprLoop b (USize.ofNat e) false 1 bi 0 0 0 := by
  have hL : b.data.toList.length = b.size := by simp
  have hv : isWsN (byteL b.data.toList (p + 3 + 10)).toNat = false := by
    rw [show p + 3 + 10 = p + 13 by omega, h13]; rfl
  obtain ⟨ke, va⟩ := keyStep hp p 10 (fun k hk => by
      have : k < 10 := hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl
      · rw [show p + 1 + 3 = p + 4 by omega, h4]; rfl
      · rw [show p + 1 + 4 = p + 5 by omega, h5]; rfl
      · rw [show p + 1 + 5 = p + 6 by omega, h6]; rfl
      · rw [show p + 1 + 6 = p + 7 by omega, h7]; rfl
      · rw [show p + 1 + 7 = p + 8 by omega, h8]; rfl
      · rw [show p + 1 + 8 = p + 9 by omega, h9]; rfl
      · rw [show p + 1 + 9 = p + 10 by omega, h10]; rfl
      · omega)
    (by rw [show p + 1 + 10 = p + 11 by omega]; exact h11) (by rw [show p + 2 + 10 = p + 12 by omega]; exact h12) hv (by omega)
  rw [scanLamExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 10 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 10 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 10 = .kBinderInfo := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, show p + 1 + 1 = p + 2 by omega, show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 1 + 4 = p + 5 by omega, show p + 1 + 5 = p + 6 by omega, show p + 1 + 6 = p + 7 by omega, show p + 1 + 7 = p + 8 by omega, show p + 1 + 8 = p + 9 by omega, show p + 1 + 9 = p + 10 by omega, show p + 1 + 10 = p + 11 by omega, show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega, show p + 2 + 3 = p + 5 by omega, show p + 2 + 4 = p + 6 by omega, show p + 2 + 5 = p + 7 by omega, show p + 2 + 6 = p + 8 by omega, show p + 2 + 7 = p + 9 by omega, show p + 2 + 8 = p + 10 by omega, show p + 2 + 9 = p + 11 by omega, show p + 2 + 10 = p + 12 by omega, show p + 3 + 1 = p + 4 by omega, show p + 3 + 2 = p + 5 by omega, show p + 3 + 3 = p + 6 by omega, show p + 3 + 4 = p + 7 by omega, show p + 3 + 5 = p + 8 by omega, show p + 3 + 6 = p + 9 by omega, show p + 3 + 7 = p + 10 by omega, show p + 3 + 8 = p + 11 by omega, show p + 3 + 9 = p + 12 by omega, show p + 3 + 10 = p + 13 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk, show p + 3 + 10 = p + 13 by omega, hsb]
  simp only [ne0_u hp (show e ≠ 0 by omega) hlen, show ((0 : UInt32) &&& 1 != 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, dif_pos (lt_u hp (show p < e by omega) hlen), show ((0 : UInt32) ||| 1) = 1 from rfl]

/-- The `"forallE"` member at `p`, its payload ending at `pE`. -/
theorem lineLoop_forallE {b : ByteArray} (hp : Plat b) (p pE : Nat) (ik : UInt8) (idx : Nat) (r : ExprRec)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 102)
    (h2 : byteL b.data.toList (p + 2) = 111)
    (h3 : byteL b.data.toList (p + 3) = 114)
    (h4 : byteL b.data.toList (p + 4) = 97)
    (h5 : byteL b.data.toList (p + 5) = 108)
    (h6 : byteL b.data.toList (p + 6) = 108)
    (h7 : byteL b.data.toList (p + 7) = 69)
    (hq : byteL b.data.toList (p + 8) = 34) (hc : byteL b.data.toList (p + 9) = 58)
    (hb : byteL b.data.toList (p + 10) = 123)
    (hr : scanForallExpr b (USize.ofNat (p + 10)) = .ok r (USize.ofNat pE)) (hpE : p + 10 < pE) (hlen : pE ≤ b.size) :
    scanLineLoop b (USize.ofNat p) true ik idx .absent = scanLineLoop b (USize.ofNat pE) false ik idx (.expr r) := by
  have hL : b.data.toList.length = b.size := by simp
  have hv : isWsN (byteL b.data.toList (p + 3 + 7)).toNat = false := by
    rw [show p + 3 + 7 = p + 10 by omega, hb]; rfl
  obtain ⟨ke, va⟩ := keyStep hp p 7 (fun k hk => by
      have : k < 7 := hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | k
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl
      · rw [show p + 1 + 3 = p + 4 by omega, h4]; rfl
      · rw [show p + 1 + 4 = p + 5 by omega, h5]; rfl
      · rw [show p + 1 + 5 = p + 6 by omega, h6]; rfl
      · rw [show p + 1 + 6 = p + 7 by omega, h7]; rfl
      · omega)
    (by rw [show p + 1 + 7 = p + 8 by omega]; exact hq) (by rw [show p + 2 + 7 = p + 9 by omega]; exact hc) hv (by omega)
  rw [scanLineLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 7 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 7 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 7 = .kForallE := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, h5, h6, h7, show p + 1 + 1 = p + 2 by omega, show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 1 + 4 = p + 5 by omega, show p + 1 + 5 = p + 6 by omega, show p + 1 + 6 = p + 7 by omega, show p + 1 + 7 = p + 8 by omega, show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega, show p + 2 + 3 = p + 5 by omega, show p + 2 + 4 = p + 6 by omega, show p + 2 + 5 = p + 7 by omega, show p + 2 + 6 = p + 8 by omega, show p + 2 + 7 = p + 9 by omega, show p + 3 + 1 = p + 4 by omega, show p + 3 + 2 = p + 5 by omega, show p + 3 + 3 = p + 6 by omega, show p + 3 + 4 = p + 7 by omega, show p + 3 + 5 = p + 8 by omega, show p + 3 + 6 = p + 9 by omega, show p + 3 + 7 = p + 10 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk, show p + 3 + 7 = p + 10 by omega]
  simp only [LinePayload.isAbsent, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr,
    dif_pos (lt_u hp (show p < pE by omega) hlen)]

/-- The `"lam"` member at `p`, its payload ending at `pE`. -/
theorem lineLoop_lam {b : ByteArray} (hp : Plat b) (p pE : Nat) (ik : UInt8) (idx : Nat) (r : ExprRec)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 108)
    (h2 : byteL b.data.toList (p + 2) = 97)
    (h3 : byteL b.data.toList (p + 3) = 109)
    (hq : byteL b.data.toList (p + 4) = 34) (hc : byteL b.data.toList (p + 5) = 58)
    (hb : byteL b.data.toList (p + 6) = 123)
    (hr : scanLamExpr b (USize.ofNat (p + 6)) = .ok r (USize.ofNat pE)) (hpE : p + 6 < pE) (hlen : pE ≤ b.size) :
    scanLineLoop b (USize.ofNat p) true ik idx .absent = scanLineLoop b (USize.ofNat pE) false ik idx (.expr r) := by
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
  have hk : evalKL b.data.toList p 3 = .kLam := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, show p + 1 + 1 = p + 2 by omega, show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega, show p + 2 + 3 = p + 5 by omega, show p + 3 + 1 = p + 4 by omega, show p + 3 + 2 = p + 5 by omega, show p + 3 + 3 = p + 6 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk, show p + 3 + 3 = p + 6 by omega]
  simp only [LinePayload.isAbsent, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr,
    dif_pos (lt_u hp (show p < pE by omega) hlen)]

theorem lineLoop_ieP {b : ByteArray} (hp : Plat b) (p le e : Nat) (pl : LinePayload)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 105) (h2 : byteL b.data.toList (p + 2) = 101)
    (h3 : byteL b.data.toList (p + 3) = 34) (h4 : byteL b.data.toList (p + 4) = 58)
    (hE : DigRun b.data.toList (p + 5) le e) (hlen : p + 5 + le < b.size) :
    scanLineLoop b (USize.ofNat p) true 0 0 pl = scanLineLoop b (USize.ofNat (p + 5 + le)) false 3 e pl := by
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
  have hk : evalKL b.data.toList p 2 = .kIe := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 2)) = USize.ofNat (p + 5 + le) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hE.run]; have := hE.pos; omega), toNat_u hp (by omega),
      show p + 3 + 2 = p + 5 by omega, hE.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 2)) (USize.ofNat (p + 5 + le)) = e := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hE.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 2 = p + 5 by omega, hE.val]
  simp only [hne, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 5 + le ≠ p + 3 + 2 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 5 + le by omega) (by omega)),
    hrd]

theorem lineLoop_commaP {b : ByteArray} (hp : Plat b) (p : Nat) (ik : UInt8) (idx : Nat) (pl : LinePayload)
    (h0 : byteL b.data.toList p = 44) (hlen : p + 1 < b.size) :
    scanLineLoop b (USize.ofNat p) false ik idx pl = scanLineLoop b (USize.ofNat (p + 1)) true ik idx pl := by
  rw [scanLineLoop.eq_def b (USize.ofNat p), dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide),
    uadd1_u hp (show p + 1 ≤ b.size by omega)]


/-- A line `{ … }` and a newline at `p`, given the member loop's result. -/
theorem lineFwd_of_loop {b : ByteArray} (hp : Plat b) (i : USize) (p pe : Nat) (rec : LineRec)
    (hpd : i.toNat = p) (a0 : byteL b.data.toList p = 123)
    (hfw : scanLineLoop b (USize.ofNat (p + 1)) true 0 0 .absent = .ok rec (USize.ofNat pe))
    (d1 : byteL b.data.toList pe = 10) (hpe : p < pe) (hlen : pe < b.size) :
    scanLineFwd b i = .ok rec (USize.ofNat (pe + 1)) := by
  have hL : b.data.toList.length = b.size := by simp
  have hws : skipWs b i = USize.ofNat p := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [skipWs_eq hp _ i rfl, hpd]
    exact skipL_stop (by rw [a0]; rfl) (by omega)
  rw [scanLineFwd]
  simp only [hws, byteAt_eq hp, toNat_u hp (show p ≤ b.size + 64 by omega)]
  have a0' : (b.data.toList[p]?.getD 0) = 123 := a0
  rw [a0']
  simp only [show ((123 : UInt8) == 10) = false from rfl, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  rw [uadd1_u hp (show p + 1 ≤ b.size by omega), hfw]
  simp only
  have hws2 : skipWs b (USize.ofNat pe) = USize.ofNat pe := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [skipWs_eq hp _ _ rfl, toNat_u hp (by omega)]
    exact skipL_stop (by rw [d1]; rfl) (by omega)
  have d1' : (b.data.toList[pe]?.getD 0) = 10 := d1
  simp only [hws2]
  rw [toNat_u hp (by omega), d1']
  simp only [beq_self_eq_true, ↓reduceIte, uadd1_u hp (show pe + 1 ≤ b.size by omega)]


/-- The `"body"` member of a `forallE` payload at `p`. -/
theorem allLoop_body {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p l x : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 98) (h2 : byteL b.data.toList (p + 2) = 111)
    (h3 : byteL b.data.toList (p + 3) = 100) (h4 : byteL b.data.toList (p + 4) = 121)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanForallExprLoop b (USize.ofNat p) true 1 bi 0 0 0 = scanForallExprLoop b (USize.ofNat (p + 7 + l)) false 3 bi x 0 0 := by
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
  rw [scanForallExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 4 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 4 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 4 = .kBody := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, show p + 2 + 1 = p + 3 by omega,
      show p + 3 + 1 = p + 4 by omega, show p + 2 + 2 = p + 4 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 4)) = USize.ofNat (p + 7 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]; have := hX.pos; omega), toNat_u hp (by omega),
      show p + 3 + 4 = p + 7 by omega, hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 4)) (USize.ofNat (p + 7 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.val]
  simp only [hne, show ((1 : UInt32) &&& 2 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 7 + l ≠ p + 3 + 4 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 7 + l by omega) (by omega)),
    hrd, show ((1 : UInt32) ||| 2) = 3 from rfl]

/-- The `"name"` member of a `forallE` payload at `p`. -/
theorem allLoop_name {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p l x d : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 110) (h2 : byteL b.data.toList (p + 2) = 97)
    (h3 : byteL b.data.toList (p + 3) = 109) (h4 : byteL b.data.toList (p + 4) = 101)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanForallExprLoop b (USize.ofNat p) true 3 bi d 0 0 = scanForallExprLoop b (USize.ofNat (p + 7 + l)) false 7 bi d x 0 := by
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
  rw [scanForallExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 4 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 4 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 4 = .kName := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, show p + 2 + 1 = p + 3 by omega,
      show p + 3 + 1 = p + 4 by omega, show p + 2 + 2 = p + 4 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 4)) = USize.ofNat (p + 7 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]; have := hX.pos; omega), toNat_u hp (by omega),
      show p + 3 + 4 = p + 7 by omega, hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 4)) (USize.ofNat (p + 7 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.val]
  simp only [hne, show ((3 : UInt32) &&& 4 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 7 + l ≠ p + 3 + 4 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 7 + l by omega) (by omega)),
    hrd, show ((3 : UInt32) ||| 4) = 7 from rfl]

/-- The `"type"` member of a `forallE` payload at `p`. -/
theorem allLoop_type {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (nm : Nat) (p l x d : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 116) (h2 : byteL b.data.toList (p + 2) = 121)
    (h3 : byteL b.data.toList (p + 3) = 112) (h4 : byteL b.data.toList (p + 4) = 101)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanForallExprLoop b (USize.ofNat p) true 7 bi d nm 0 = scanForallExprLoop b (USize.ofNat (p + 7 + l)) false 15 bi d nm x := by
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
  rw [scanForallExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 4 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 4 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 4 = .kType := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, show p + 2 + 1 = p + 3 by omega,
      show p + 3 + 1 = p + 4 by omega, show p + 2 + 2 = p + 4 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 4)) = USize.ofNat (p + 7 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]; have := hX.pos; omega), toNat_u hp (by omega),
      show p + 3 + 4 = p + 7 by omega, hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 4)) (USize.ofNat (p + 7 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.val]
  simp only [hne, show ((7 : UInt32) &&& 8 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 7 + l ≠ p + 3 + 4 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 7 + l by omega) (by omega)),
    hrd, show ((7 : UInt32) ||| 8) = 15 from rfl]

theorem allLoop_comma1 {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p d : Nat) (h0 : byteL b.data.toList p = 44)
    (hlen : p + 1 < b.size) :
    scanForallExprLoop b (USize.ofNat p) false 1 bi 0 0 0 = scanForallExprLoop b (USize.ofNat (p + 1)) true 1 bi 0 0 0 := by
  rw [scanForallExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

theorem allLoop_comma3 {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p d : Nat) (h0 : byteL b.data.toList p = 44)
    (hlen : p + 1 < b.size) :
    scanForallExprLoop b (USize.ofNat p) false 3 bi d 0 0 = scanForallExprLoop b (USize.ofNat (p + 1)) true 3 bi d 0 0 := by
  rw [scanForallExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

theorem allLoop_comma7 {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (nm : Nat) (p d : Nat) (h0 : byteL b.data.toList p = 44)
    (hlen : p + 1 < b.size) :
    scanForallExprLoop b (USize.ofNat p) false 7 bi d nm 0 = scanForallExprLoop b (USize.ofNat (p + 1)) true 7 bi d nm 0 := by
  rw [scanForallExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

theorem allLoop_end {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (nm : Nat) (p d x : Nat) (k0 : byteL b.data.toList p = 125)
    (hlen : p < b.size) :
    scanForallExprLoop b (USize.ofNat p) false 15 bi d nm x = .ok (.forallE nm bi x d) (USize.ofNat (p + 1)) := by
  rw [scanForallExprLoop, dif_pos (ult_u hp hlen), uget_u hp k0 hlen (ult_u hp hlen)]
  simp only [show isWs (125 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.false_and, show ((15 : UInt32) &&& 15 != 15) = false from rfl, uadd1_u hp (show p + 1 ≤ b.size by omega)]

/-- The `"body"` member of a `lam` payload at `p`. -/
theorem lamLoop_body {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p l x : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 98) (h2 : byteL b.data.toList (p + 2) = 111)
    (h3 : byteL b.data.toList (p + 3) = 100) (h4 : byteL b.data.toList (p + 4) = 121)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanLamExprLoop b (USize.ofNat p) true 1 bi 0 0 0 = scanLamExprLoop b (USize.ofNat (p + 7 + l)) false 3 bi x 0 0 := by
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
  rw [scanLamExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 4 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 4 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 4 = .kBody := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, show p + 2 + 1 = p + 3 by omega,
      show p + 3 + 1 = p + 4 by omega, show p + 2 + 2 = p + 4 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 4)) = USize.ofNat (p + 7 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]; have := hX.pos; omega), toNat_u hp (by omega),
      show p + 3 + 4 = p + 7 by omega, hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 4)) (USize.ofNat (p + 7 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.val]
  simp only [hne, show ((1 : UInt32) &&& 2 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 7 + l ≠ p + 3 + 4 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 7 + l by omega) (by omega)),
    hrd, show ((1 : UInt32) ||| 2) = 3 from rfl]

/-- The `"name"` member of a `lam` payload at `p`. -/
theorem lamLoop_name {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p l x d : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 110) (h2 : byteL b.data.toList (p + 2) = 97)
    (h3 : byteL b.data.toList (p + 3) = 109) (h4 : byteL b.data.toList (p + 4) = 101)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanLamExprLoop b (USize.ofNat p) true 3 bi d 0 0 = scanLamExprLoop b (USize.ofNat (p + 7 + l)) false 7 bi d x 0 := by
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
  rw [scanLamExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 4 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 4 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 4 = .kName := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, show p + 2 + 1 = p + 3 by omega,
      show p + 3 + 1 = p + 4 by omega, show p + 2 + 2 = p + 4 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 4)) = USize.ofNat (p + 7 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]; have := hX.pos; omega), toNat_u hp (by omega),
      show p + 3 + 4 = p + 7 by omega, hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 4)) (USize.ofNat (p + 7 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.val]
  simp only [hne, show ((3 : UInt32) &&& 4 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 7 + l ≠ p + 3 + 4 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 7 + l by omega) (by omega)),
    hrd, show ((3 : UInt32) ||| 4) = 7 from rfl]

/-- The `"type"` member of a `lam` payload at `p`. -/
theorem lamLoop_type {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (nm : Nat) (p l x d : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 116) (h2 : byteL b.data.toList (p + 2) = 121)
    (h3 : byteL b.data.toList (p + 3) = 112) (h4 : byteL b.data.toList (p + 4) = 101)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanLamExprLoop b (USize.ofNat p) true 7 bi d nm 0 = scanLamExprLoop b (USize.ofNat (p + 7 + l)) false 15 bi d nm x := by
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
  rw [scanLamExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 4 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 4 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 4 = .kType := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, show p + 2 + 1 = p + 3 by omega,
      show p + 3 + 1 = p + 4 by omega, show p + 2 + 2 = p + 4 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 4)) = USize.ofNat (p + 7 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]; have := hX.pos; omega), toNat_u hp (by omega),
      show p + 3 + 4 = p + 7 by omega, hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 4)) (USize.ofNat (p + 7 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 4 = p + 7 by omega, hX.val]
  simp only [hne, show ((7 : UInt32) &&& 8 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 7 + l ≠ p + 3 + 4 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 7 + l by omega) (by omega)),
    hrd, show ((7 : UInt32) ||| 8) = 15 from rfl]

theorem lamLoop_comma1 {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p d : Nat) (h0 : byteL b.data.toList p = 44)
    (hlen : p + 1 < b.size) :
    scanLamExprLoop b (USize.ofNat p) false 1 bi 0 0 0 = scanLamExprLoop b (USize.ofNat (p + 1)) true 1 bi 0 0 0 := by
  rw [scanLamExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

theorem lamLoop_comma3 {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p d : Nat) (h0 : byteL b.data.toList p = 44)
    (hlen : p + 1 < b.size) :
    scanLamExprLoop b (USize.ofNat p) false 3 bi d 0 0 = scanLamExprLoop b (USize.ofNat (p + 1)) true 3 bi d 0 0 := by
  rw [scanLamExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

theorem lamLoop_comma7 {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (nm : Nat) (p d : Nat) (h0 : byteL b.data.toList p = 44)
    (hlen : p + 1 < b.size) :
    scanLamExprLoop b (USize.ofNat p) false 7 bi d nm 0 = scanLamExprLoop b (USize.ofNat (p + 1)) true 7 bi d nm 0 := by
  rw [scanLamExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

theorem lamLoop_end {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (nm : Nat) (p d x : Nat) (k0 : byteL b.data.toList p = 125)
    (hlen : p < b.size) :
    scanLamExprLoop b (USize.ofNat p) false 15 bi d nm x = .ok (.lam nm bi x d) (USize.ofNat (p + 1)) := by
  rw [scanLamExprLoop, dif_pos (ult_u hp hlen), uget_u hp k0 hlen (ult_u hp hlen)]
  simp only [show isWs (125 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.false_and, show ((15 : UInt32) &&& 15 != 15) = false from rfl, uadd1_u hp (show p + 1 ≤ b.size by omega)]

def gKBI : List UInt8 := [34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34]  -- "binderInfo":"
def gBody : List UInt8 := [44, 34, 98, 111, 100, 121, 34, 58]  -- ,"body":
def gName : List UInt8 := [44, 34, 110, 97, 109, 101, 34, 58]  -- ,"name":
def gType : List UInt8 := [44, 34, 116, 121, 112, 101, 34, 58]  -- ,"type":

/-- A `forallE` payload `{"binderInfo":…,"body":D,"name":N,"type":T}` at `p0`. -/
theorem scanForallExpr_fast {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p0 pb l1 bd l2 nm l3 ty : Nat)
    (hb0 : byteL b.data.toList p0 = 123) (hk : litsL b.data.toList (p0 + 1) gKBI 0 = true)
    (hsb : scanBinderInfo b (USize.ofNat (p0 + 14)) = .ok bi (USize.ofNat pb)) (hpb : p0 + 14 < pb)
    (h1 : litsL b.data.toList pb gBody 0 = true) (d1 : DigRun b.data.toList (pb + 8) l1 bd)
    (h2 : litsL b.data.toList (pb + 8 + l1) gName 0 = true) (d2 : DigRun b.data.toList (pb + 8 + l1 + 8) l2 nm)
    (h3 : litsL b.data.toList (pb + 8 + l1 + 8 + l2) gType 0 = true)
    (d3 : DigRun b.data.toList (pb + 8 + l1 + 8 + l2 + 8) l3 ty)
    (he : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 8 + l3) = 125) (hlen : pb + 8 + l1 + 8 + l2 + 8 + l3 < b.size) :
    scanForallExpr b (USize.ofNat p0) = .ok (.forallE nm bi ty bd) (USize.ofNat (pb + 8 + l1 + 8 + l2 + 8 + l3 + 1)) := by
  have hL : b.data.toList.length = b.size := by simp
  have := d1.pos; have := d2.pos; have := d3.pos
  have gk := litsL_get gKBI 0 hk
  have g1 := litsL_get gBody 0 h1
  have g2 := litsL_get gName 0 h2
  have g3 := litsL_get gType 0 h3
  simp only [Nat.add_zero] at gk g1 g2 g3
  have k0 : byteL b.data.toList (p0 + 1 + 0) = 34 := (gk 0 (by decide)).trans rfl
  have k1 : byteL b.data.toList (p0 + 1 + 1) = 98 := (gk 1 (by decide)).trans rfl
  have k2 : byteL b.data.toList (p0 + 1 + 2) = 105 := (gk 2 (by decide)).trans rfl
  have k3 : byteL b.data.toList (p0 + 1 + 3) = 110 := (gk 3 (by decide)).trans rfl
  have k4 : byteL b.data.toList (p0 + 1 + 4) = 100 := (gk 4 (by decide)).trans rfl
  have k5 : byteL b.data.toList (p0 + 1 + 5) = 101 := (gk 5 (by decide)).trans rfl
  have k6 : byteL b.data.toList (p0 + 1 + 6) = 114 := (gk 6 (by decide)).trans rfl
  have k7 : byteL b.data.toList (p0 + 1 + 7) = 73 := (gk 7 (by decide)).trans rfl
  have k8 : byteL b.data.toList (p0 + 1 + 8) = 110 := (gk 8 (by decide)).trans rfl
  have k9 : byteL b.data.toList (p0 + 1 + 9) = 102 := (gk 9 (by decide)).trans rfl
  have k10 : byteL b.data.toList (p0 + 1 + 10) = 111 := (gk 10 (by decide)).trans rfl
  have k11 : byteL b.data.toList (p0 + 1 + 11) = 34 := (gk 11 (by decide)).trans rfl
  have k12 : byteL b.data.toList (p0 + 1 + 12) = 58 := (gk 12 (by decide)).trans rfl
  have k13 : byteL b.data.toList (p0 + 1 + 13) = 34 := (gk 13 (by decide)).trans rfl
  have x0 : byteL b.data.toList (pb + 0) = 44 := (g1 0 (by decide)).trans rfl
  have x1 : byteL b.data.toList (pb + 1) = 34 := (g1 1 (by decide)).trans rfl
  have x2 : byteL b.data.toList (pb + 2) = 98 := (g1 2 (by decide)).trans rfl
  have x3 : byteL b.data.toList (pb + 3) = 111 := (g1 3 (by decide)).trans rfl
  have x4 : byteL b.data.toList (pb + 4) = 100 := (g1 4 (by decide)).trans rfl
  have x5 : byteL b.data.toList (pb + 5) = 121 := (g1 5 (by decide)).trans rfl
  have x6 : byteL b.data.toList (pb + 6) = 34 := (g1 6 (by decide)).trans rfl
  have x7 : byteL b.data.toList (pb + 7) = 58 := (g1 7 (by decide)).trans rfl
  have y0 : byteL b.data.toList (pb + 8 + l1 + 0) = 44 := (g2 0 (by decide)).trans rfl
  have y1 : byteL b.data.toList (pb + 8 + l1 + 1) = 34 := (g2 1 (by decide)).trans rfl
  have y2 : byteL b.data.toList (pb + 8 + l1 + 2) = 110 := (g2 2 (by decide)).trans rfl
  have y3 : byteL b.data.toList (pb + 8 + l1 + 3) = 97 := (g2 3 (by decide)).trans rfl
  have y4 : byteL b.data.toList (pb + 8 + l1 + 4) = 109 := (g2 4 (by decide)).trans rfl
  have y5 : byteL b.data.toList (pb + 8 + l1 + 5) = 101 := (g2 5 (by decide)).trans rfl
  have y6 : byteL b.data.toList (pb + 8 + l1 + 6) = 34 := (g2 6 (by decide)).trans rfl
  have y7 : byteL b.data.toList (pb + 8 + l1 + 7) = 58 := (g2 7 (by decide)).trans rfl
  have z0 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 0) = 44 := (g3 0 (by decide)).trans rfl
  have z1 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 1) = 34 := (g3 1 (by decide)).trans rfl
  have z2 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 2) = 116 := (g3 2 (by decide)).trans rfl
  have z3 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 3) = 121 := (g3 3 (by decide)).trans rfl
  have z4 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 4) = 112 := (g3 4 (by decide)).trans rfl
  have z5 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 5) = 101 := (g3 5 (by decide)).trans rfl
  have z6 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 6) = 34 := (g3 6 (by decide)).trans rfl
  have z7 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 7) = 58 := (g3 7 (by decide)).trans rfl
  simp only [Nat.add_zero] at k0 x0 y0 z0
  rw [scanForallExpr, byteAt_eq hp, toNat_u hp (by omega)]
  have hb0' : (b.data.toList[p0]?.getD 0) = 123 := hb0
  rw [hb0']
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [show USize.ofNat p0 + 1 = USize.ofNat (p0 + 1) from uadd1_u hp (by omega)]
  rw [allLoop_bi hp bi (p0 + 1) pb k0 (by rw [show p0 + 1 + 1 = p0 + 1 + 1 from rfl]; exact k1)
    (by rw [show p0 + 1 + 2 = p0 + 1 + 2 from rfl]; exact k2) k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
    (by rw [show p0 + 1 + 13 = p0 + 1 + 13 from rfl]; exact k13)
    (by rw [show p0 + 1 + 13 = p0 + 14 by omega]; exact hsb) (by omega) (by omega)]
  rw [allLoop_comma1 hp bi pb 0 x0 (by omega)]
  rw [allLoop_body hp bi (pb + 1) l1 bd x1 x2 x3 x4 x5 x6 x7 (by rw [show pb + 1 + 7 = pb + 8 by omega]; exact d1) (by omega)]
  rw [show pb + 1 + 7 + l1 = pb + 8 + l1 by omega, allLoop_comma3 hp bi _ bd y0 (by omega)]
  rw [allLoop_name hp bi (pb + 8 + l1 + 1) l2 nm bd y1 y2 y3 y4 y5 y6 y7
    (by rw [show pb + 8 + l1 + 1 + 7 = pb + 8 + l1 + 8 by omega]; exact d2) (by omega)]
  rw [show pb + 8 + l1 + 1 + 7 + l2 = pb + 8 + l1 + 8 + l2 by omega, allLoop_comma7 hp bi nm _ bd z0 (by omega)]
  rw [allLoop_type hp bi nm (pb + 8 + l1 + 8 + l2 + 1) l3 ty bd z1 z2 z3 z4 z5 z6 z7
    (by rw [show pb + 8 + l1 + 8 + l2 + 1 + 7 = pb + 8 + l1 + 8 + l2 + 8 by omega]; exact d3) (by omega)]
  rw [show pb + 8 + l1 + 8 + l2 + 1 + 7 + l3 = pb + 8 + l1 + 8 + l2 + 8 + l3 by omega]
  exact allLoop_end hp bi nm _ bd ty he hlen

/-- A `lam` payload `{"binderInfo":…,"body":D,"name":N,"type":T}` at `p0`. -/
theorem scanLamExpr_fast {b : ByteArray} (hp : Plat b) (bi : BinderInfoRec) (p0 pb l1 bd l2 nm l3 ty : Nat)
    (hb0 : byteL b.data.toList p0 = 123) (hk : litsL b.data.toList (p0 + 1) gKBI 0 = true)
    (hsb : scanBinderInfo b (USize.ofNat (p0 + 14)) = .ok bi (USize.ofNat pb)) (hpb : p0 + 14 < pb)
    (h1 : litsL b.data.toList pb gBody 0 = true) (d1 : DigRun b.data.toList (pb + 8) l1 bd)
    (h2 : litsL b.data.toList (pb + 8 + l1) gName 0 = true) (d2 : DigRun b.data.toList (pb + 8 + l1 + 8) l2 nm)
    (h3 : litsL b.data.toList (pb + 8 + l1 + 8 + l2) gType 0 = true)
    (d3 : DigRun b.data.toList (pb + 8 + l1 + 8 + l2 + 8) l3 ty)
    (he : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 8 + l3) = 125) (hlen : pb + 8 + l1 + 8 + l2 + 8 + l3 < b.size) :
    scanLamExpr b (USize.ofNat p0) = .ok (.lam nm bi ty bd) (USize.ofNat (pb + 8 + l1 + 8 + l2 + 8 + l3 + 1)) := by
  have hL : b.data.toList.length = b.size := by simp
  have := d1.pos; have := d2.pos; have := d3.pos
  have gk := litsL_get gKBI 0 hk
  have g1 := litsL_get gBody 0 h1
  have g2 := litsL_get gName 0 h2
  have g3 := litsL_get gType 0 h3
  simp only [Nat.add_zero] at gk g1 g2 g3
  have k0 : byteL b.data.toList (p0 + 1 + 0) = 34 := (gk 0 (by decide)).trans rfl
  have k1 : byteL b.data.toList (p0 + 1 + 1) = 98 := (gk 1 (by decide)).trans rfl
  have k2 : byteL b.data.toList (p0 + 1 + 2) = 105 := (gk 2 (by decide)).trans rfl
  have k3 : byteL b.data.toList (p0 + 1 + 3) = 110 := (gk 3 (by decide)).trans rfl
  have k4 : byteL b.data.toList (p0 + 1 + 4) = 100 := (gk 4 (by decide)).trans rfl
  have k5 : byteL b.data.toList (p0 + 1 + 5) = 101 := (gk 5 (by decide)).trans rfl
  have k6 : byteL b.data.toList (p0 + 1 + 6) = 114 := (gk 6 (by decide)).trans rfl
  have k7 : byteL b.data.toList (p0 + 1 + 7) = 73 := (gk 7 (by decide)).trans rfl
  have k8 : byteL b.data.toList (p0 + 1 + 8) = 110 := (gk 8 (by decide)).trans rfl
  have k9 : byteL b.data.toList (p0 + 1 + 9) = 102 := (gk 9 (by decide)).trans rfl
  have k10 : byteL b.data.toList (p0 + 1 + 10) = 111 := (gk 10 (by decide)).trans rfl
  have k11 : byteL b.data.toList (p0 + 1 + 11) = 34 := (gk 11 (by decide)).trans rfl
  have k12 : byteL b.data.toList (p0 + 1 + 12) = 58 := (gk 12 (by decide)).trans rfl
  have k13 : byteL b.data.toList (p0 + 1 + 13) = 34 := (gk 13 (by decide)).trans rfl
  have x0 : byteL b.data.toList (pb + 0) = 44 := (g1 0 (by decide)).trans rfl
  have x1 : byteL b.data.toList (pb + 1) = 34 := (g1 1 (by decide)).trans rfl
  have x2 : byteL b.data.toList (pb + 2) = 98 := (g1 2 (by decide)).trans rfl
  have x3 : byteL b.data.toList (pb + 3) = 111 := (g1 3 (by decide)).trans rfl
  have x4 : byteL b.data.toList (pb + 4) = 100 := (g1 4 (by decide)).trans rfl
  have x5 : byteL b.data.toList (pb + 5) = 121 := (g1 5 (by decide)).trans rfl
  have x6 : byteL b.data.toList (pb + 6) = 34 := (g1 6 (by decide)).trans rfl
  have x7 : byteL b.data.toList (pb + 7) = 58 := (g1 7 (by decide)).trans rfl
  have y0 : byteL b.data.toList (pb + 8 + l1 + 0) = 44 := (g2 0 (by decide)).trans rfl
  have y1 : byteL b.data.toList (pb + 8 + l1 + 1) = 34 := (g2 1 (by decide)).trans rfl
  have y2 : byteL b.data.toList (pb + 8 + l1 + 2) = 110 := (g2 2 (by decide)).trans rfl
  have y3 : byteL b.data.toList (pb + 8 + l1 + 3) = 97 := (g2 3 (by decide)).trans rfl
  have y4 : byteL b.data.toList (pb + 8 + l1 + 4) = 109 := (g2 4 (by decide)).trans rfl
  have y5 : byteL b.data.toList (pb + 8 + l1 + 5) = 101 := (g2 5 (by decide)).trans rfl
  have y6 : byteL b.data.toList (pb + 8 + l1 + 6) = 34 := (g2 6 (by decide)).trans rfl
  have y7 : byteL b.data.toList (pb + 8 + l1 + 7) = 58 := (g2 7 (by decide)).trans rfl
  have z0 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 0) = 44 := (g3 0 (by decide)).trans rfl
  have z1 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 1) = 34 := (g3 1 (by decide)).trans rfl
  have z2 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 2) = 116 := (g3 2 (by decide)).trans rfl
  have z3 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 3) = 121 := (g3 3 (by decide)).trans rfl
  have z4 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 4) = 112 := (g3 4 (by decide)).trans rfl
  have z5 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 5) = 101 := (g3 5 (by decide)).trans rfl
  have z6 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 6) = 34 := (g3 6 (by decide)).trans rfl
  have z7 : byteL b.data.toList (pb + 8 + l1 + 8 + l2 + 7) = 58 := (g3 7 (by decide)).trans rfl
  simp only [Nat.add_zero] at k0 x0 y0 z0
  rw [scanLamExpr, byteAt_eq hp, toNat_u hp (by omega)]
  have hb0' : (b.data.toList[p0]?.getD 0) = 123 := hb0
  rw [hb0']
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [show USize.ofNat p0 + 1 = USize.ofNat (p0 + 1) from uadd1_u hp (by omega)]
  rw [lamLoop_bi hp bi (p0 + 1) pb k0 (by rw [show p0 + 1 + 1 = p0 + 1 + 1 from rfl]; exact k1)
    (by rw [show p0 + 1 + 2 = p0 + 1 + 2 from rfl]; exact k2) k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
    (by rw [show p0 + 1 + 13 = p0 + 1 + 13 from rfl]; exact k13)
    (by rw [show p0 + 1 + 13 = p0 + 14 by omega]; exact hsb) (by omega) (by omega)]
  rw [lamLoop_comma1 hp bi pb 0 x0 (by omega)]
  rw [lamLoop_body hp bi (pb + 1) l1 bd x1 x2 x3 x4 x5 x6 x7 (by rw [show pb + 1 + 7 = pb + 8 by omega]; exact d1) (by omega)]
  rw [show pb + 1 + 7 + l1 = pb + 8 + l1 by omega, lamLoop_comma3 hp bi _ bd y0 (by omega)]
  rw [lamLoop_name hp bi (pb + 8 + l1 + 1) l2 nm bd y1 y2 y3 y4 y5 y6 y7
    (by rw [show pb + 8 + l1 + 1 + 7 = pb + 8 + l1 + 8 by omega]; exact d2) (by omega)]
  rw [show pb + 8 + l1 + 1 + 7 + l2 = pb + 8 + l1 + 8 + l2 by omega, lamLoop_comma7 hp bi nm _ bd z0 (by omega)]
  rw [lamLoop_type hp bi nm (pb + 8 + l1 + 8 + l2 + 1) l3 ty bd z1 z2 z3 z4 z5 z6 z7
    (by rw [show pb + 8 + l1 + 8 + l2 + 1 + 7 = pb + 8 + l1 + 8 + l2 + 8 by omega]; exact d3) (by omega)]
  rw [show pb + 8 + l1 + 8 + l2 + 1 + 7 + l3 = pb + 8 + l1 + 8 + l2 + 8 + l3 by omega]
  exact lamLoop_end hp bi nm _ bd ty he hlen


theorem litsL_append (bs : List UInt8) (j : Nat) :
    ∀ (xs ys : List UInt8) (k : Nat), litsL bs j (xs ++ ys) k = (litsL bs j xs k && litsL bs j ys (k + xs.length)) := by
  intro xs
  induction xs with
  | nil => intro ys k; simp [litsL]
  | cons c cs ih =>
    intro ys k
    simp only [List.cons_append, litsL, ih ys (k + 1), Bool.and_assoc, List.length_cons]
    rw [show k + 1 + cs.length = k + (cs.length + 1) by omega]

theorem litsL_off (bs : List UInt8) (j : Nat) (cs : List UInt8) (k : Nat) : litsL bs j cs k = litsL bs (j + k) cs 0 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [show k + 1 = k + 1 from rfl, ← Nat.add_zero (k + 1), litsL_shift, ih (j + 1)]; congr 1; omega

/-- The binder-info value after its opening quote at `p`: the position after its closing quote. -/
def biL (bs : List UInt8) (p : Nat) : Option Nat :=
  if litsL bs p LD 0 then some (p + 8) else if litsL bs p LI 0 then some (p + 9)
  else if litsL bs p LN 0 then some (p + 13) else none

theorem biL_sbi {b : ByteArray} (hp : Plat b) (v pb : Nat) (h0 : byteL b.data.toList v = 34)
    (h : biL b.data.toList (v + 1) = some pb) (hlen : pb ≤ b.size) :
    ∃ bi, scanBinderInfo b (USize.ofNat v) = .ok bi (USize.ofNat pb) ∧ v + 8 < pb := by
  unfold biL at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    exact ⟨_, sbi_default hp v h0 (by assumption) hlen, by omega⟩
  split at h
  · simp only [Option.some.injEq] at h; subst h
    exact ⟨_, sbi_implicit hp v h0 (by assumption) (by omega), by omega⟩
  split at h
  · simp only [Option.some.injEq] at h; subst h
    exact ⟨_, sbi_inst hp v h0 (by assumption) (by omega), by omega⟩
  · cases h

def gAF : List UInt8 := [123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58]
def gAH : List UInt8 := gAF ++ [123] ++ gKBI
def gLH : List UInt8 := [123, 34, 105, 101, 34, 58]
def gLK : List UInt8 := [44, 34, 108, 97, 109, 34, 58]
def gLM : List UInt8 := gLK ++ [123] ++ gKBI
def gLE : List UInt8 := [125, 125] ++ [10]

/-- **The forallE line's fast match**: `(body, type, index, the position after the newline)`. -/
def fastAllL (bs : List UInt8) (p : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if litsL bs p gAH 0 then
    match biL bs (p + 26) with
    | some pb =>
      if litsL bs pb gBody 0 then
        match digL bs (pb + 8) with
        | some (bd, p1) =>
          if litsL bs p1 gName 0 then
            match digL bs (p1 + 8) with
            | some (_, p2) =>
              if litsL bs p2 gType 0 then
                match digL bs (p2 + 8) with
                | some (ty, p3) =>
                  if litsL bs p3 fL3 0 then
                    match digL bs (p3 + 7) with
                    | some (e, p4) => if litsL bs p4 fL4 0 then some (bd, ty, e, p4 + 2) else none
                    | none => none
                  else none
                | none => none
              else none
            | none => none
          else none
        | none => none
      else none
    | none => none
  else none

/-- **The lam line's fast match**: `(body, type, index, the position after the newline)`. -/
def fastLamL (bs : List UInt8) (p : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if litsL bs p gLH 0 then
    match digL bs (p + 6) with
    | some (e, p1) =>
      if litsL bs p1 gLM 0 then
        match biL bs (p1 + 22) with
        | some pb =>
          if litsL bs pb gBody 0 then
            match digL bs (pb + 8) with
            | some (bd, q1) =>
              if litsL bs q1 gName 0 then
                match digL bs (q1 + 8) with
                | some (_, q2) =>
                  if litsL bs q2 gType 0 then
                    match digL bs (q2 + 8) with
                    | some (ty, q3) => if litsL bs q3 gLE 0 then some (bd, ty, e, q3 + 3) else none
                    | none => none
                  else none
                | none => none
              else none
            | none => none
          else none
        | none => none
      else none
    | none => none
  else none


/-- **The forallE fast match is sound.** -/
theorem fastAllL_sound {b : ByteArray} (hp : Plat b) (i : USize) (ty bd e q : Nat)
    (h : fastAllL b.data.toList i.toNat = some (bd, ty, e, q)) :
    ∃ nm bi, scanLineFwd b i = .ok (.expr e (.forallE nm bi ty bd)) (USize.ofNat q) := by
  have hL : b.data.toList.length = b.size := by simp
  generalize hpd : i.toNat = p at h
  unfold fastAllL at h
  split at h
  case isFalse => cases h
  rename_i hl0
  split at h
  case h_2 => cases h
  rename_i pb hB
  split at h
  case isFalse => cases h
  rename_i hl1
  split at h
  case h_2 => cases h
  rename_i bd' p1 hD1
  split at h
  case isFalse => cases h
  rename_i hl2
  split at h
  case h_2 => cases h
  rename_i nm p2 hD2
  split at h
  case isFalse => cases h
  rename_i hl3
  split at h
  case h_2 => cases h
  rename_i ty' p3 hD3
  split at h
  case isFalse => cases h
  rename_i hl4
  split at h
  case h_2 => cases h
  rename_i e' p4 hE
  split at h
  case isFalse => cases h
  rename_i hl5
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  -- the header literal, split
  rw [gAH, litsL_append, litsL_append, Bool.and_eq_true, Bool.and_eq_true] at hl0
  obtain ⟨⟨hA, hB0⟩, hK⟩ := hl0
  have hK' : litsL b.data.toList (p + 12) gKBI 0 = true := by
    rw [litsL_off] at hK; simpa [gAF] using hK
  have hb11 : byteL b.data.toList (p + 11) = 123 := by
    rw [litsL_off] at hB0; simpa [gAF, litsL] using hB0
  have gA := litsL_get gAF 0 hA
  have gK := litsL_get gKBI 0 hK'
  have g3 := litsL_get fL3 0 hl4
  have g4 := litsL_get fL4 0 hl5
  have gb := litsL_get gBody 0 hl1
  simp only [Nat.add_zero] at gA gK g3 g4 gb
  have a0 : byteL b.data.toList (p + 0) = 123 := (gA 0 (by decide)).trans rfl
  have a1 : byteL b.data.toList (p + 1) = 34 := (gA 1 (by decide)).trans rfl
  have a2 : byteL b.data.toList (p + 2) = 102 := (gA 2 (by decide)).trans rfl
  have a3 : byteL b.data.toList (p + 3) = 111 := (gA 3 (by decide)).trans rfl
  have a4 : byteL b.data.toList (p + 4) = 114 := (gA 4 (by decide)).trans rfl
  have a5 : byteL b.data.toList (p + 5) = 97 := (gA 5 (by decide)).trans rfl
  have a6 : byteL b.data.toList (p + 6) = 108 := (gA 6 (by decide)).trans rfl
  have a7 : byteL b.data.toList (p + 7) = 108 := (gA 7 (by decide)).trans rfl
  have a8 : byteL b.data.toList (p + 8) = 69 := (gA 8 (by decide)).trans rfl
  have a9 : byteL b.data.toList (p + 9) = 34 := (gA 9 (by decide)).trans rfl
  have a10 : byteL b.data.toList (p + 10) = 58 := (gA 10 (by decide)).trans rfl
  have k13 : byteL b.data.toList (p + 12 + 13) = 34 := (gK 13 (by decide)).trans rfl
  have bl : byteL b.data.toList (pb + 7) = 58 := (gb 7 (by decide)).trans rfl
  have c0 : byteL b.data.toList (p3 + 0) = 125 := (g3 0 (by decide)).trans rfl
  have c1 : byteL b.data.toList (p3 + 1) = 44 := (g3 1 (by decide)).trans rfl
  have c2 : byteL b.data.toList (p3 + 2) = 34 := (g3 2 (by decide)).trans rfl
  have c3 : byteL b.data.toList (p3 + 3) = 105 := (g3 3 (by decide)).trans rfl
  have c4 : byteL b.data.toList (p3 + 4) = 101 := (g3 4 (by decide)).trans rfl
  have c5 : byteL b.data.toList (p3 + 5) = 34 := (g3 5 (by decide)).trans rfl
  have c6 : byteL b.data.toList (p3 + 6) = 58 := (g3 6 (by decide)).trans rfl
  have d0 : byteL b.data.toList (p4 + 0) = 125 := (g4 0 (by decide)).trans rfl
  have d1 : byteL b.data.toList (p4 + 1) = 10 := (g4 1 (by decide)).trans rfl
  simp only [Nat.add_zero] at a0 c0 d0
  have q1 : b.data.toList.length > p4 + 1 := byteL_lt d1 (by decide)
  have qb : pb + 7 < b.data.toList.length := byteL_lt bl (by decide)
  obtain ⟨bi, hsb, hpb⟩ := biL_sbi hp (p + 25) pb (by rw [show p + 25 = p + 12 + 13 by omega]; exact k13)
    (by rw [show p + 25 + 1 = p + 26 by omega]; exact hB) (by omega)
  obtain ⟨dB, pB⟩ := digL_run hD1
  obtain ⟨dN, pN⟩ := digL_run hD2
  obtain ⟨dT, pT⟩ := digL_run hD3
  obtain ⟨dE, pE⟩ := digL_run hE
  obtain ⟨l1, rfl⟩ : ∃ l, p1 = pb + 8 + l := ⟨p1 - (pb + 8), by omega⟩
  obtain ⟨l2, rfl⟩ : ∃ l, p2 = pb + 8 + l1 + 8 + l := ⟨p2 - (pb + 8 + l1 + 8), by omega⟩
  obtain ⟨l3, rfl⟩ : ∃ l, p3 = pb + 8 + l1 + 8 + l2 + 8 + l := ⟨p3 - (pb + 8 + l1 + 8 + l2 + 8), by omega⟩
  obtain ⟨le, rfl⟩ : ∃ l, p4 = pb + 8 + l1 + 8 + l2 + 8 + l3 + 7 + l := ⟨p4 - (pb + 8 + l1 + 8 + l2 + 8 + l3 + 7), by omega⟩
  rw [show pb + 8 + l1 - (pb + 8) = l1 by omega] at dB
  rw [show pb + 8 + l1 + 8 + l2 - (pb + 8 + l1 + 8) = l2 by omega] at dN
  rw [show pb + 8 + l1 + 8 + l2 + 8 + l3 - (pb + 8 + l1 + 8 + l2 + 8) = l3 by omega] at dT
  rw [show pb + 8 + l1 + 8 + l2 + 8 + l3 + 7 + le - (pb + 8 + l1 + 8 + l2 + 8 + l3 + 7) = le by omega] at dE
  have := dB.pos; have := dN.pos; have := dT.pos; have := dE.pos
  have hpay := scanForallExpr_fast hp bi (p + 11) pb l1 bd' l2 nm l3 ty' hb11
    (by rw [show p + 11 + 1 = p + 12 by omega]; exact hK') (by rw [show p + 11 + 14 = p + 25 by omega]; exact hsb)
    (by omega) hl1 dB hl2 dN hl3 dT c0 (by omega)
  have hfw : scanLineLoop b (USize.ofNat (p + 1)) true 0 0 .absent =
      .ok (.expr e' (.forallE nm bi ty' bd')) (USize.ofNat (pb + 8 + l1 + 8 + l2 + 8 + l3 + 7 + le + 1)) := by
    rw [lineLoop_forallE hp (p + 1) (pb + 8 + l1 + 8 + l2 + 8 + l3 + 1) 0 0 _ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hb11
      (by rw [show p + 1 + 10 = p + 11 by omega]; exact hpay) (by omega) (by omega)]
    rw [lineLoop_comma hp _ _ c1 (by omega)]
    rw [lineLoop_ie hp (pb + 8 + l1 + 8 + l2 + 8 + l3 + 1 + 1) le e' _ c2 c3 c4 c5 c6
      (by rw [show pb + 8 + l1 + 8 + l2 + 8 + l3 + 1 + 1 + 5 = pb + 8 + l1 + 8 + l2 + 8 + l3 + 7 by omega]; exact dE)
      (by omega)]
    rw [show pb + 8 + l1 + 8 + l2 + 8 + l3 + 1 + 1 + 5 + le = pb + 8 + l1 + 8 + l2 + 8 + l3 + 7 + le by omega]
    exact lineLoop_end hp _ e' _ d0 (by omega)
  exact ⟨nm, bi, lineFwd_of_loop hp i p _ _ hpd a0 hfw d1 (by omega) (by omega)⟩


/-- **The lam fast match is sound.** -/
theorem fastLamL_sound {b : ByteArray} (hp : Plat b) (i : USize) (ty bd e q : Nat)
    (h : fastLamL b.data.toList i.toNat = some (bd, ty, e, q)) :
    ∃ nm bi, scanLineFwd b i = .ok (.expr e (.lam nm bi ty bd)) (USize.ofNat q) := by
  have hL : b.data.toList.length = b.size := by simp
  generalize hpd : i.toNat = p at h
  unfold fastLamL at h
  split at h
  case isFalse => cases h
  rename_i hl0
  split at h
  case h_2 => cases h
  rename_i e' p1 hE
  split at h
  case isFalse => cases h
  rename_i hlm
  split at h
  case h_2 => cases h
  rename_i pb hB
  split at h
  case isFalse => cases h
  rename_i hl1
  split at h
  case h_2 => cases h
  rename_i bd' q1 hD1
  split at h
  case isFalse => cases h
  rename_i hl2
  split at h
  case h_2 => cases h
  rename_i nm q2 hD2
  split at h
  case isFalse => cases h
  rename_i hl3
  split at h
  case h_2 => cases h
  rename_i ty' q3 hD3
  split at h
  case isFalse => cases h
  rename_i hl5
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rw [gLM, litsL_append, litsL_append, Bool.and_eq_true, Bool.and_eq_true] at hlm
  obtain ⟨⟨hA, hB0⟩, hK⟩ := hlm
  have hK' : litsL b.data.toList (p1 + 8) gKBI 0 = true := by
    rw [litsL_off] at hK; simpa [gLK] using hK
  have hb7 : byteL b.data.toList (p1 + 7) = 123 := by
    rw [litsL_off] at hB0; simpa [gLK, litsL] using hB0
  have gH := litsL_get gLH 0 hl0
  have gA := litsL_get gLK 0 hA
  have gK := litsL_get gKBI 0 hK'
  have g5 := litsL_get gLE 0 hl5
  have gb := litsL_get gBody 0 hl1
  simp only [Nat.add_zero] at gH gA gK g5 gb
  have h0 : byteL b.data.toList (p + 0) = 123 := (gH 0 (by decide)).trans rfl
  have h1 : byteL b.data.toList (p + 1) = 34 := (gH 1 (by decide)).trans rfl
  have h2 : byteL b.data.toList (p + 2) = 105 := (gH 2 (by decide)).trans rfl
  have h3 : byteL b.data.toList (p + 3) = 101 := (gH 3 (by decide)).trans rfl
  have h4 : byteL b.data.toList (p + 4) = 34 := (gH 4 (by decide)).trans rfl
  have h5 : byteL b.data.toList (p + 5) = 58 := (gH 5 (by decide)).trans rfl
  have a0 : byteL b.data.toList (p1 + 0) = 44 := (gA 0 (by decide)).trans rfl
  have a1 : byteL b.data.toList (p1 + 1) = 34 := (gA 1 (by decide)).trans rfl
  have a2 : byteL b.data.toList (p1 + 2) = 108 := (gA 2 (by decide)).trans rfl
  have a3 : byteL b.data.toList (p1 + 3) = 97 := (gA 3 (by decide)).trans rfl
  have a4 : byteL b.data.toList (p1 + 4) = 109 := (gA 4 (by decide)).trans rfl
  have a5 : byteL b.data.toList (p1 + 5) = 34 := (gA 5 (by decide)).trans rfl
  have a6 : byteL b.data.toList (p1 + 6) = 58 := (gA 6 (by decide)).trans rfl
  have k13 : byteL b.data.toList (p1 + 8 + 13) = 34 := (gK 13 (by decide)).trans rfl
  have bl : byteL b.data.toList (pb + 7) = 58 := (gb 7 (by decide)).trans rfl
  have d0 : byteL b.data.toList (q3 + 0) = 125 := (g5 0 (by decide)).trans rfl
  have d1 : byteL b.data.toList (q3 + 1) = 125 := (g5 1 (by decide)).trans rfl
  have d2 : byteL b.data.toList (q3 + 2) = 10 := (g5 2 (by decide)).trans rfl
  simp only [Nat.add_zero] at h0 a0 d0
  have qn : b.data.toList.length > q3 + 2 := byteL_lt d2 (by decide)
  have qb : pb + 7 < b.data.toList.length := byteL_lt bl (by decide)
  obtain ⟨bi, hsb, hpb⟩ := biL_sbi hp (p1 + 21) pb (by rw [show p1 + 21 = p1 + 8 + 13 by omega]; exact k13)
    (by rw [show p1 + 21 + 1 = p1 + 22 by omega]; exact hB) (by omega)
  obtain ⟨dE, pE⟩ := digL_run hE
  obtain ⟨dB, pB⟩ := digL_run hD1
  obtain ⟨dN, pN⟩ := digL_run hD2
  obtain ⟨dT, pT⟩ := digL_run hD3
  obtain ⟨le, rfl⟩ : ∃ l, p1 = p + 6 + l := ⟨p1 - (p + 6), by omega⟩
  obtain ⟨l1, rfl⟩ : ∃ l, q1 = pb + 8 + l := ⟨q1 - (pb + 8), by omega⟩
  obtain ⟨l2, rfl⟩ : ∃ l, q2 = pb + 8 + l1 + 8 + l := ⟨q2 - (pb + 8 + l1 + 8), by omega⟩
  obtain ⟨l3, rfl⟩ : ∃ l, q3 = pb + 8 + l1 + 8 + l2 + 8 + l := ⟨q3 - (pb + 8 + l1 + 8 + l2 + 8), by omega⟩
  rw [show p + 6 + le - (p + 6) = le by omega] at dE
  rw [show pb + 8 + l1 - (pb + 8) = l1 by omega] at dB
  rw [show pb + 8 + l1 + 8 + l2 - (pb + 8 + l1 + 8) = l2 by omega] at dN
  rw [show pb + 8 + l1 + 8 + l2 + 8 + l3 - (pb + 8 + l1 + 8 + l2 + 8) = l3 by omega] at dT
  have := dB.pos; have := dN.pos; have := dT.pos; have := dE.pos
  have hpay := scanLamExpr_fast hp bi (p + 6 + le + 7) pb l1 bd' l2 nm l3 ty' hb7
    (by rw [show p + 6 + le + 7 + 1 = p + 6 + le + 8 by omega]; exact hK')
    (by rw [show p + 6 + le + 7 + 14 = p + 6 + le + 21 by omega]; exact hsb)
    (by omega) hl1 dB hl2 dN hl3 dT d0 (by omega)
  have hfw : scanLineLoop b (USize.ofNat (p + 1)) true 0 0 .absent =
      .ok (.expr e' (.lam nm bi ty' bd')) (USize.ofNat (pb + 8 + l1 + 8 + l2 + 8 + l3 + 2)) := by
    rw [lineLoop_ieP hp (p + 1) le e' _ h1 h2 h3 h4 h5 (by rw [show p + 1 + 5 = p + 6 by omega]; exact dE) (by omega)]
    rw [show p + 1 + 5 + le = p + 6 + le by omega, lineLoop_commaP hp _ 3 e' _ a0 (by omega)]
    rw [lineLoop_lam hp (p + 6 + le + 1) (pb + 8 + l1 + 8 + l2 + 8 + l3 + 1) 3 e' _ a1 a2 a3 a4 a5 a6 hb7
      (by rw [show p + 6 + le + 1 + 6 = p + 6 + le + 7 by omega]; exact hpay) (by omega) (by omega)]
    rw [show pb + 8 + l1 + 8 + l2 + 8 + l3 + 2 = pb + 8 + l1 + 8 + l2 + 8 + l3 + 1 + 1 by omega]
    exact lineLoop_end hp _ e' _ d1 (by omega)
  exact ⟨nm, bi, lineFwd_of_loop hp i p _ _ hpd h0 hfw d2 (by omega) (by omega)⟩


end ConPanqueque.Scan.FA
