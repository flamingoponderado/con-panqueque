import ConPanqueque.Scan.FastAppL
open ConLeche.Frontend
namespace ConPanqueque.Scan.FA

/-! # The letE line's fast match

`fastLetL` matches `{"ie":E,"letE":{"body":B,"name":N,"nondep":false|true,"type":T,"value":V}}` and a
newline; `fastLetL_sound` ties it to `scanLineFwd`, through the members of `scanLetExprLoop` one by one
(as the lam line's members, `FastAppL.lean`). -/

theorem utf8_true : "true".toUTF8.data.toList = [116, 114, 117, 101] := by decide
theorem utf8_false : "false".toUTF8.data.toList = [102, 97, 108, 115, 101] := by decide

def LTr : List UInt8 := [116, 114, 117, 101]
def LFa : List UInt8 := [102, 97, 108, 115, 101]

theorem matchLit_at0 {b : ByteArray} (hp : Plat b) (lit : ByteArray) (cs : List UInt8) (hcs : lit.data.toList = cs)
    (hl : lit.size < 2 ^ 32) (hz : ∀ x ∈ cs, x ≠ 0) (v : Nat) (hv : v + lit.size < 2 ^ 64) (hvb : v ≤ b.size) :
    matchLit b (USize.ofNat v) lit 0 = litsL b.data.toList v cs 0 := by
  have h1 : (USize.ofNat v).toNat = v := toNat_u hp (by omega)
  rw [matchLit_L hp lit hl (by rw [hcs]; exact hz) _ _ 0 rfl (by rw [h1]; simp; omega) (by simp), h1]
  simp [hcs]

/-- The `nondep` value: `true` or `false` at `v`. -/
def boolL (bs : List UInt8) (v : Nat) : Option Nat :=
  if litsL bs v LTr 0 then some (v + 4) else if litsL bs v LFa 0 then some (v + 5) else none

theorem boolL_scan {b : ByteArray} (hp : Plat b) (v e : Nat) (h : boolL b.data.toList v = some e) (hlen : e ≤ b.size) :
    (∃ x, scanBool b (USize.ofNat v) = .ok x (USize.ofNat e)) ∧ v + 4 ≤ e ∧ e ≤ v + 5 := by
  unfold boolL at h
  have hz1 : ∀ x ∈ LTr, x ≠ 0 := by decide
  have hz2 : ∀ x ∈ LFa, x ≠ 0 := by decide
  have s4 : "true".toUTF8.size = 4 := by decide
  have s5 : "false".toUTF8.size = 5 := by decide
  have hr := hp.room
  split at h
  · rename_i ht
    simp only [Option.some.injEq] at h; subst h
    refine ⟨⟨true, ?_⟩, by omega, by omega⟩
    unfold scanBool
    rw [matchLit_at0 hp _ LTr utf8_true (by decide) hz1 v (by omega) (by omega), ht]
    simp only [↓reduceIte]
    rw [← uadd_u hp (show v + 4 ≤ b.size by omega)]; rfl
  · rename_i ht
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h; subst h
      refine ⟨⟨false, ?_⟩, by omega, by omega⟩
      unfold scanBool
      have hT : litsL b.data.toList v LTr 0 = false := by simpa using ht
      rw [matchLit_at0 hp _ LTr utf8_true (by decide) hz1 v (by omega) (by omega), hT]
      rw [matchLit_at0 hp _ LFa utf8_false (by decide) hz2 v (by omega) (by omega), hf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← uadd_u hp (show v + 5 ≤ b.size by omega)]; rfl
    · cases h

/-- The `"body"` member of a `letE` payload at `p`. -/
theorem letLoop_body {b : ByteArray} (hp : Plat b)  (p l x : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 98) (h2 : byteL b.data.toList (p + 2) = 111)
    (h3 : byteL b.data.toList (p + 3) = 100) (h4 : byteL b.data.toList (p + 4) = 121)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanLetExprLoop b (USize.ofNat p) true 0 0 0 false 0 0 = scanLetExprLoop b (USize.ofNat (p + 7 + l)) false 1 x 0 false 0 0 := by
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
  rw [scanLetExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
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
  simp only [hne, show ((0 : UInt32) &&& 1 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 7 + l ≠ p + 3 + 4 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 7 + l by omega) (by omega)),
    hrd, show ((0 : UInt32) ||| 1) = 1 from rfl]

/-- The `"name"` member of a `letE` payload at `p`. -/
theorem letLoop_name {b : ByteArray} (hp : Plat b)  (p l x d : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 110) (h2 : byteL b.data.toList (p + 2) = 97)
    (h3 : byteL b.data.toList (p + 3) = 109) (h4 : byteL b.data.toList (p + 4) = 101)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanLetExprLoop b (USize.ofNat p) true 1 d 0 false 0 0 = scanLetExprLoop b (USize.ofNat (p + 7 + l)) false 3 d x false 0 0 := by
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
  rw [scanLetExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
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
  simp only [hne, hrd, show ((1 : UInt32) &&& 2 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 7 + l ≠ p + 3 + 4 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 7 + l by omega) (by omega)),
    show ((1 : UInt32) ||| 2) = 3 from rfl]

/-- The `"nondep"` member of a `letE` payload at `p`, its value ending at `e`. -/
theorem letLoop_nondep {b : ByteArray} (hp : Plat b) (nm : Nat) (p e d : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 110) (h2 : byteL b.data.toList (p + 2) = 111)
    (h3 : byteL b.data.toList (p + 3) = 110) (h4 : byteL b.data.toList (p + 4) = 100)
    (h5 : byteL b.data.toList (p + 5) = 101) (h6 : byteL b.data.toList (p + 6) = 112)
    (h7 : byteL b.data.toList (p + 7) = 34) (h8 : byteL b.data.toList (p + 8) = 58)
    (hB : boolL b.data.toList (p + 9) = some e) (hlen : e < b.size) :
    ∃ nd, scanLetExprLoop b (USize.ofNat p) true 3 d nm false 0 0 = scanLetExprLoop b (USize.ofNat e) false 7 d nm nd 0 0 := by
  have hL : b.data.toList.length = b.size := by simp
  obtain ⟨⟨xb, hsb⟩, he1, he2⟩ := boolL_scan hp (p + 9) e hB (by omega)
  refine ⟨xb, ?_⟩
  have hb9 : byteL b.data.toList (p + 9) = 116 ∨ byteL b.data.toList (p + 9) = 102 := by
    unfold boolL at hB
    split at hB
    · rename_i h; left; have := litsL_get LTr 0 h 0 (by decide); simpa [LTr] using this
    · split at hB
      · rename_i h; right; have := litsL_get LFa 0 h 0 (by decide); simpa [LFa] using this
      · cases hB
  have hv : isWsN (byteL b.data.toList (p + 3 + 6)).toNat = false := by
    rw [show p + 3 + 6 = p + 9 by omega]; rcases hb9 with h | h <;> rw [h] <;> rfl
  obtain ⟨ke, va⟩ := keyStep hp p 6 (fun k hk => by
      have : k < 6 := hk
      rcases k with _ | _ | _ | _ | _ | _ | k
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl
      · rw [show p + 1 + 3 = p + 4 by omega, h4]; rfl
      · rw [show p + 1 + 4 = p + 5 by omega, h5]; rfl
      · rw [show p + 1 + 5 = p + 6 by omega, h6]; rfl
      · omega)
    (by rw [show p + 1 + 6 = p + 7 by omega]; exact h7) (by rw [show p + 2 + 6 = p + 8 by omega]; exact h8) hv (by omega)
  rw [scanLetExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 6 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 6 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 6 = .kNondep := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, h5, h6, show p + 1 + 1 = p + 2 by omega,
      show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 1 + 4 = p + 5 by omega,
      show p + 1 + 5 = p + 6 by omega, show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega,
      show p + 2 + 3 = p + 5 by omega, show p + 2 + 4 = p + 6 by omega, show p + 3 + 1 = p + 4 by omega,
      show p + 3 + 2 = p + 5 by omega, show p + 3 + 3 = p + 6 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk, show p + 3 + 6 = p + 9 by omega, hsb]
  simp only [show ((3 : UInt32) &&& 4 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    dif_pos (lt_u hp (show p < e by omega) (by omega)), show ((3 : UInt32) ||| 4) = 7 from rfl]

/-- The `"type"` member of a `letE` payload at `p`. -/
theorem letLoop_type {b : ByteArray} (hp : Plat b) (nm : Nat) (nd : Bool) (p l x d : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 116) (h2 : byteL b.data.toList (p + 2) = 121)
    (h3 : byteL b.data.toList (p + 3) = 112) (h4 : byteL b.data.toList (p + 4) = 101)
    (h5 : byteL b.data.toList (p + 5) = 34) (h6 : byteL b.data.toList (p + 6) = 58)
    (hX : DigRun b.data.toList (p + 7) l x) (hlen : p + 7 + l < b.size) :
    scanLetExprLoop b (USize.ofNat p) true 7 d nm nd 0 0 = scanLetExprLoop b (USize.ofNat (p + 7 + l)) false 15 d nm nd x 0 := by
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
  rw [scanLetExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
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

/-- The `"value"` member of a `letE` payload at `p`. -/
theorem letLoop_value {b : ByteArray} (hp : Plat b) (nm : Nat) (nd : Bool) (p l x d t : Nat)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 118) (h2 : byteL b.data.toList (p + 2) = 97)
    (h3 : byteL b.data.toList (p + 3) = 108) (h4 : byteL b.data.toList (p + 4) = 117)
    (h5 : byteL b.data.toList (p + 5) = 101)
    (h6 : byteL b.data.toList (p + 6) = 34) (h7 : byteL b.data.toList (p + 7) = 58)
    (hX : DigRun b.data.toList (p + 8) l x) (hlen : p + 8 + l < b.size) :
    scanLetExprLoop b (USize.ofNat p) true 15 d nm nd t 0 = scanLetExprLoop b (USize.ofNat (p + 8 + l)) false 31 d nm nd t x := by
  have hL : b.data.toList.length = b.size := by simp
  have hpos := hX.pos
  have hd0 := hX.first (by omega)
  have hv : isWsN (byteL b.data.toList (p + 3 + 5)).toNat = false := by
    rw [show p + 3 + 5 = p + 8 by omega]; exact isWs_of_digit hd0
  obtain ⟨ke, va⟩ := keyStep hp p 5 (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl
      · rw [show p + 1 + 3 = p + 4 by omega, h4]; rfl
      · rw [show p + 1 + 4 = p + 5 by omega, h5]; rfl)
    (by rw [show p + 1 + 5 = p + 6 by omega]; exact h6) (by rw [show p + 2 + 5 = p + 7 by omega]; exact h7) hv (by omega)
  rw [scanLetExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 5 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 5 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 5 = .kValue := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, h5, show p + 1 + 1 = p + 2 by omega,
      show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 1 + 4 = p + 5 by omega,
      show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega, show p + 2 + 3 = p + 5 by omega,
      show p + 3 + 1 = p + 4 by omega, show p + 3 + 2 = p + 5 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk]
  have hne : numEnd b (USize.ofNat (p + 3 + 5)) = USize.ofNat (p + 8 + l) := by
    apply u_eq _ (by have := hp.room; omega) hp.bits
    rw [numEnd_eq hp _ (by rw [toNat_u hp (by omega)]; omega)
      (by rw [toNat_u hp (by omega), show p + 3 + 5 = p + 8 by omega, hX.run]; have := hX.pos; omega), toNat_u hp (by omega),
      show p + 3 + 5 = p + 8 by omega, hX.numEnd]
  have hrd : readNatAt b (USize.ofNat (p + 3 + 5)) (USize.ofNat (p + 8 + l)) = x := by
    rw [readNatAt_eq hp _ _ (by rw [toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 5 = p + 8 by omega, hX.run]),
      toNat_u hp (by omega), toNat_u hp (by omega), show p + 3 + 5 = p + 8 by omega, hX.val]
  simp only [hne, show ((15 : UInt32) &&& 16 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ne_u hp (show p + 8 + l ≠ p + 3 + 5 by omega) (by omega) (by omega), dif_pos (lt_u hp (show p < p + 8 + l by omega) (by omega)),
    hrd, show ((15 : UInt32) ||| 16) = 31 from rfl]

theorem letLoop_comma {b : ByteArray} (hp : Plat b) (nm : Nat) (nd : Bool) (p : Nat) (sn : UInt32) (d t v : Nat)
    (h0 : byteL b.data.toList p = 44) (hlen : p + 1 < b.size) :
    scanLetExprLoop b (USize.ofNat p) false sn d nm nd t v = scanLetExprLoop b (USize.ofNat (p + 1)) true sn d nm nd t v := by
  rw [scanLetExprLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (44 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((44 : UInt8) == 125) = false from rfl, beq_self_eq_true, uadd1_u hp (show p + 1 ≤ b.size by omega)]

theorem letLoop_end {b : ByteArray} (hp : Plat b) (nm : Nat) (nd : Bool) (p d t x : Nat) (k0 : byteL b.data.toList p = 125)
    (hlen : p < b.size) :
    scanLetExprLoop b (USize.ofNat p) false 31 d nm nd t x = .ok (.letE nm t x d nd) (USize.ofNat (p + 1)) := by
  rw [scanLetExprLoop, dif_pos (ult_u hp hlen), uget_u hp k0 hlen (ult_u hp hlen)]
  simp only [show isWs (125 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.false_and, show ((31 : UInt32) &&& 27 != 27) = false from rfl, uadd1_u hp (show p + 1 ≤ b.size by omega)]

/-- The `"letE"` member at `p`, its payload ending at `pE`. -/
theorem lineLoop_letE {b : ByteArray} (hp : Plat b) (p pE : Nat) (ik : UInt8) (idx : Nat) (r : ExprRec)
    (h0 : byteL b.data.toList p = 34) (h1 : byteL b.data.toList (p + 1) = 108)
    (h2 : byteL b.data.toList (p + 2) = 101)
    (h3 : byteL b.data.toList (p + 3) = 116)
    (h4 : byteL b.data.toList (p + 4) = 69)
    (hq : byteL b.data.toList (p + 5) = 34) (hc : byteL b.data.toList (p + 6) = 58)
    (hb : byteL b.data.toList (p + 7) = 123)
    (hr : scanLetExpr b (USize.ofNat (p + 7)) = .ok r (USize.ofNat pE)) (hpE : p + 7 < pE) (hlen : pE ≤ b.size) :
    scanLineLoop b (USize.ofNat p) true ik idx .absent = scanLineLoop b (USize.ofNat pE) false ik idx (.expr r) := by
  have hL : b.data.toList.length = b.size := by simp
  have hv : isWsN (byteL b.data.toList (p + 3 + 4)).toNat = false := by
    rw [show p + 3 + 4 = p + 7 by omega, hb]; rfl
  obtain ⟨ke, va⟩ := keyStep hp p 4 (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [show p + 1 + 0 = p + 1 by omega, h1]; rfl
      · rw [show p + 1 + 1 = p + 2 by omega, h2]; rfl
      · rw [show p + 1 + 2 = p + 3 by omega, h3]; rfl
      · rw [show p + 1 + 3 = p + 4 by omega, h4]; rfl)
    (by rw [show p + 1 + 4 = p + 5 by omega]; exact hq) (by rw [show p + 2 + 4 = p + 6 by omega]; exact hc) hv (by omega)
  rw [scanLineLoop, dif_pos (ult_u hp (by omega)), uget_u hp h0 (by omega) (ult_u hp (by omega))]
  simp only [show isWs (34 : UInt8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show ((34 : UInt8) == 125) = false from rfl, show ((34 : UInt8) == 44) = false from rfl, beq_self_eq_true,
    Bool.not_true]
  rw [ke, va, ne0_u hp (show p + 1 + 4 ≠ 0 by omega) (by omega),
    ne_u hp (show p + 3 + 4 ≠ p by omega) (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : evalKL b.data.toList p 4 = .kLetE := by
    simp [evalKL, bytesL, lensL, keyTbl, firstL, litsL, h1, h2, h3, h4, show p + 1 + 1 = p + 2 by omega,
      show p + 1 + 2 = p + 3 by omega, show p + 1 + 3 = p + 4 by omega, show p + 2 + 1 = p + 3 by omega,
      show p + 2 + 2 = p + 4 by omega, show p + 3 + 1 = p + 4 by omega]
  rw [keyOf_L hp _ _ (by omega) (by rw [hk]; nofun), hk, show p + 3 + 4 = p + 7 by omega]
  simp only [LinePayload.isAbsent, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr,
    dif_pos (lt_u hp (show p < pE by omega) hlen)]

def gLetK : List UInt8 := [44, 34, 108, 101, 116, 69, 34, 58, 123, 34, 98, 111, 100, 121, 34, 58]  -- ,"letE":{"body":
def gNon : List UInt8 := [44, 34, 110, 111, 110, 100, 101, 112, 34, 58]  -- ,"nondep":
def gVal : List UInt8 := [44, 34, 118, 97, 108, 117, 101, 34, 58]  -- ,"value":

/-- The payload `{"body":B,"name":N,"nondep":…,"type":T,"value":V}` at `p0`. -/
theorem scanLetExpr_fast {b : ByteArray} (hp : Plat b) (p0 l1 bd l2 nm q3 l3 ty l4 vl : Nat)
    (hk : litsL b.data.toList (p0 - 8) gLetK 0 = true) (hp0 : 8 ≤ p0)
    (d1 : DigRun b.data.toList (p0 + 8) l1 bd)
    (h2 : litsL b.data.toList (p0 + 8 + l1) gName 0 = true) (d2 : DigRun b.data.toList (p0 + 8 + l1 + 8) l2 nm)
    (h3 : litsL b.data.toList (p0 + 8 + l1 + 8 + l2) gNon 0 = true)
    (hB : boolL b.data.toList (p0 + 8 + l1 + 8 + l2 + 10) = some q3)
    (h4 : litsL b.data.toList q3 gType 0 = true) (d4 : DigRun b.data.toList (q3 + 8) l3 ty)
    (h5 : litsL b.data.toList (q3 + 8 + l3) gVal 0 = true) (d5 : DigRun b.data.toList (q3 + 8 + l3 + 9) l4 vl)
    (he : byteL b.data.toList (q3 + 8 + l3 + 9 + l4) = 125) (hlen : q3 + 8 + l3 + 9 + l4 < b.size) :
    ∃ nd, scanLetExpr b (USize.ofNat p0) = .ok (.letE nm ty vl bd nd) (USize.ofNat (q3 + 8 + l3 + 9 + l4 + 1)) := by
  have hL : b.data.toList.length = b.size := by simp
  have := d1.pos; have := d2.pos; have := d4.pos; have := d5.pos
  have gk := litsL_get gLetK 0 hk
  have g2 := litsL_get gName 0 h2
  have g3 := litsL_get gNon 0 h3
  have g4 := litsL_get gType 0 h4
  have g5 := litsL_get gVal 0 h5
  simp only [Nat.add_zero] at gk g2 g3 g4 g5
  have q3a : p0 + 8 + l1 + 8 + l2 + 10 + 4 ≤ q3 := by
    unfold boolL at hB; split at hB
    · simp only [Option.some.injEq] at hB; omega
    · split at hB
      · simp only [Option.some.injEq] at hB; omega
      · cases hB
  have hb0 : byteL b.data.toList p0 = 123 := by
    have := gk 8 (by decide); rw [show p0 - 8 + 8 = p0 by omega] at this; exact this.trans rfl
  have k9 : byteL b.data.toList (p0 + 1) = 34 := by
    have := gk 9 (by decide); rw [show p0 - 8 + 9 = p0 + 1 by omega] at this; exact this.trans rfl
  have k10 : byteL b.data.toList (p0 + 1 + 1) = 98 := by
    have := gk 10 (by decide); rw [show p0 - 8 + 10 = p0 + 1 + 1 by omega] at this; exact this.trans rfl
  have k11 : byteL b.data.toList (p0 + 1 + 2) = 111 := by
    have := gk 11 (by decide); rw [show p0 - 8 + 11 = p0 + 1 + 2 by omega] at this; exact this.trans rfl
  have k12 : byteL b.data.toList (p0 + 1 + 3) = 100 := by
    have := gk 12 (by decide); rw [show p0 - 8 + 12 = p0 + 1 + 3 by omega] at this; exact this.trans rfl
  have k13 : byteL b.data.toList (p0 + 1 + 4) = 121 := by
    have := gk 13 (by decide); rw [show p0 - 8 + 13 = p0 + 1 + 4 by omega] at this; exact this.trans rfl
  have k14 : byteL b.data.toList (p0 + 1 + 5) = 34 := by
    have := gk 14 (by decide); rw [show p0 - 8 + 14 = p0 + 1 + 5 by omega] at this; exact this.trans rfl
  have k15 : byteL b.data.toList (p0 + 1 + 6) = 58 := by
    have := gk 15 (by decide); rw [show p0 - 8 + 15 = p0 + 1 + 6 by omega] at this; exact this.trans rfl
  have y0 : byteL b.data.toList (p0 + 8 + l1 + 0) = 44 := (g2 0 (by decide)).trans rfl
  have y1 : byteL b.data.toList (p0 + 8 + l1 + 1) = 34 := (g2 1 (by decide)).trans rfl
  have y2 : byteL b.data.toList (p0 + 8 + l1 + 2) = 110 := (g2 2 (by decide)).trans rfl
  have y3 : byteL b.data.toList (p0 + 8 + l1 + 3) = 97 := (g2 3 (by decide)).trans rfl
  have y4 : byteL b.data.toList (p0 + 8 + l1 + 4) = 109 := (g2 4 (by decide)).trans rfl
  have y5 : byteL b.data.toList (p0 + 8 + l1 + 5) = 101 := (g2 5 (by decide)).trans rfl
  have y6 : byteL b.data.toList (p0 + 8 + l1 + 6) = 34 := (g2 6 (by decide)).trans rfl
  have y7 : byteL b.data.toList (p0 + 8 + l1 + 7) = 58 := (g2 7 (by decide)).trans rfl
  have n0 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 0) = 44 := (g3 0 (by decide)).trans rfl
  have n1 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 1) = 34 := (g3 1 (by decide)).trans rfl
  have n2 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 2) = 110 := (g3 2 (by decide)).trans rfl
  have n3 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 3) = 111 := (g3 3 (by decide)).trans rfl
  have n4 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 4) = 110 := (g3 4 (by decide)).trans rfl
  have n5 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 5) = 100 := (g3 5 (by decide)).trans rfl
  have n6 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 6) = 101 := (g3 6 (by decide)).trans rfl
  have n7 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 7) = 112 := (g3 7 (by decide)).trans rfl
  have n8 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 8) = 34 := (g3 8 (by decide)).trans rfl
  have n9 : byteL b.data.toList (p0 + 8 + l1 + 8 + l2 + 9) = 58 := (g3 9 (by decide)).trans rfl
  have z0 : byteL b.data.toList (q3 + 0) = 44 := (g4 0 (by decide)).trans rfl
  have z1 : byteL b.data.toList (q3 + 1) = 34 := (g4 1 (by decide)).trans rfl
  have z2 : byteL b.data.toList (q3 + 2) = 116 := (g4 2 (by decide)).trans rfl
  have z3 : byteL b.data.toList (q3 + 3) = 121 := (g4 3 (by decide)).trans rfl
  have z4 : byteL b.data.toList (q3 + 4) = 112 := (g4 4 (by decide)).trans rfl
  have z5 : byteL b.data.toList (q3 + 5) = 101 := (g4 5 (by decide)).trans rfl
  have z6 : byteL b.data.toList (q3 + 6) = 34 := (g4 6 (by decide)).trans rfl
  have z7 : byteL b.data.toList (q3 + 7) = 58 := (g4 7 (by decide)).trans rfl
  have v0 : byteL b.data.toList (q3 + 8 + l3 + 0) = 44 := (g5 0 (by decide)).trans rfl
  have v1 : byteL b.data.toList (q3 + 8 + l3 + 1) = 34 := (g5 1 (by decide)).trans rfl
  have v2 : byteL b.data.toList (q3 + 8 + l3 + 2) = 118 := (g5 2 (by decide)).trans rfl
  have v3 : byteL b.data.toList (q3 + 8 + l3 + 3) = 97 := (g5 3 (by decide)).trans rfl
  have v4 : byteL b.data.toList (q3 + 8 + l3 + 4) = 108 := (g5 4 (by decide)).trans rfl
  have v5 : byteL b.data.toList (q3 + 8 + l3 + 5) = 117 := (g5 5 (by decide)).trans rfl
  have v6 : byteL b.data.toList (q3 + 8 + l3 + 6) = 101 := (g5 6 (by decide)).trans rfl
  have v7 : byteL b.data.toList (q3 + 8 + l3 + 7) = 34 := (g5 7 (by decide)).trans rfl
  have v8 : byteL b.data.toList (q3 + 8 + l3 + 8) = 58 := (g5 8 (by decide)).trans rfl
  simp only [Nat.add_zero] at y0 n0 z0 v0
  rw [scanLetExpr, byteAt_eq hp, toNat_u hp (by omega)]
  have hb0' : (b.data.toList[p0]?.getD 0) = 123 := hb0
  rw [hb0']
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [show USize.ofNat p0 + 1 = USize.ofNat (p0 + 1) from uadd1_u hp (by omega)]
  rw [letLoop_body hp (p0 + 1) l1 bd k9 k10 k11 k12 k13 k14 k15
    (by rw [show p0 + 1 + 7 = p0 + 8 by omega]; exact d1) (by omega)]
  rw [show p0 + 1 + 7 + l1 = p0 + 8 + l1 by omega, letLoop_comma hp 0 false _ 1 bd 0 0 y0 (by omega)]
  rw [letLoop_name hp (p0 + 8 + l1 + 1) l2 nm bd y1 y2 y3 y4 y5 y6 y7
    (by rw [show p0 + 8 + l1 + 1 + 7 = p0 + 8 + l1 + 8 by omega]; exact d2) (by omega)]
  rw [show p0 + 8 + l1 + 1 + 7 + l2 = p0 + 8 + l1 + 8 + l2 by omega, letLoop_comma hp nm false _ 3 bd 0 0 n0 (by omega)]
  obtain ⟨nd, hnd⟩ := letLoop_nondep hp nm (p0 + 8 + l1 + 8 + l2 + 1) q3 bd n1 n2 n3 n4 n5 n6 n7 n8 n9
    (by rw [show p0 + 8 + l1 + 8 + l2 + 1 + 9 = p0 + 8 + l1 + 8 + l2 + 10 by omega]; exact hB) (by omega)
  refine ⟨nd, ?_⟩
  rw [hnd]
  rw [letLoop_comma hp nm nd _ 7 bd 0 0 z0 (by omega)]
  rw [letLoop_type hp nm nd (q3 + 1) l3 ty bd z1 z2 z3 z4 z5 z6 z7
    (by rw [show q3 + 1 + 7 = q3 + 8 by omega]; exact d4) (by omega)]
  rw [show q3 + 1 + 7 + l3 = q3 + 8 + l3 by omega, letLoop_comma hp nm nd _ 15 bd ty 0 v0 (by omega)]
  rw [letLoop_value hp nm nd (q3 + 8 + l3 + 1) l4 vl bd ty v1 v2 v3 v4 v5 v6 v7 v8
    (by rw [show q3 + 8 + l3 + 1 + 8 = q3 + 8 + l3 + 9 by omega]; exact d5) (by omega)]
  rw [show q3 + 8 + l3 + 1 + 8 + l4 = q3 + 8 + l3 + 9 + l4 by omega]
  exact letLoop_end hp nm nd _ bd ty vl he hlen

/-- **The letE line's fast match**: `(type, value, body, index, the position after the newline)`. -/
def fastLetL (bs : List UInt8) (p : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  if litsL bs p gLH 0 then
    match digL bs (p + 6) with
    | some (e, p1) =>
      if litsL bs p1 gLetK 0 then
        match digL bs (p1 + 16) with
        | some (bd, q1) =>
          if litsL bs q1 gName 0 then
            match digL bs (q1 + 8) with
            | some (_, q2) =>
              if litsL bs q2 gNon 0 then
                match boolL bs (q2 + 10) with
                | some q3 =>
                  if litsL bs q3 gType 0 then
                    match digL bs (q3 + 8) with
                    | some (ty, q4) =>
                      if litsL bs q4 gVal 0 then
                        match digL bs (q4 + 9) with
                        | some (vl, q5) => if litsL bs q5 gLE 0 then some (ty, vl, bd, e, q5 + 3) else none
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
    | none => none
  else none

/-- **The letE fast match is sound.** -/
theorem fastLetL_sound {b : ByteArray} (hp : Plat b) (i : USize) (ty vl bd e q : Nat)
    (h : fastLetL b.data.toList i.toNat = some (ty, vl, bd, e, q)) :
    ∃ nm nd, scanLineFwd b i = .ok (.expr e (.letE nm ty vl bd nd)) (USize.ofNat q) := by
  have hL : b.data.toList.length = b.size := by simp
  generalize hpd : i.toNat = p at h
  unfold fastLetL at h
  split at h
  case isFalse => cases h
  rename_i hl0
  split at h
  case h_2 => cases h
  rename_i e' p1 hE
  split at h
  case isFalse => cases h
  rename_i hlk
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
  rename_i q3 hB
  split at h
  case isFalse => cases h
  rename_i hl4
  split at h
  case h_2 => cases h
  rename_i ty' q4 hD4
  split at h
  case isFalse => cases h
  rename_i hl5
  split at h
  case h_2 => cases h
  rename_i vl' q5 hD5
  split at h
  case isFalse => cases h
  rename_i hl6
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  have gH := litsL_get gLH 0 hl0
  have gA := litsL_get gLetK 0 hlk
  have g6 := litsL_get gLE 0 hl6
  simp only [Nat.add_zero] at gH gA g6
  have h0 : byteL b.data.toList (p + 0) = 123 := (gH 0 (by decide)).trans rfl
  have h1 : byteL b.data.toList (p + 1) = 34 := (gH 1 (by decide)).trans rfl
  have h2 : byteL b.data.toList (p + 2) = 105 := (gH 2 (by decide)).trans rfl
  have h3 : byteL b.data.toList (p + 3) = 101 := (gH 3 (by decide)).trans rfl
  have h4 : byteL b.data.toList (p + 4) = 34 := (gH 4 (by decide)).trans rfl
  have h5 : byteL b.data.toList (p + 5) = 58 := (gH 5 (by decide)).trans rfl
  have a0 : byteL b.data.toList (p1 + 0) = 44 := (gA 0 (by decide)).trans rfl
  have a1 : byteL b.data.toList (p1 + 1) = 34 := (gA 1 (by decide)).trans rfl
  have a2 : byteL b.data.toList (p1 + 2) = 108 := (gA 2 (by decide)).trans rfl
  have a3 : byteL b.data.toList (p1 + 3) = 101 := (gA 3 (by decide)).trans rfl
  have a4 : byteL b.data.toList (p1 + 4) = 116 := (gA 4 (by decide)).trans rfl
  have a5 : byteL b.data.toList (p1 + 5) = 69 := (gA 5 (by decide)).trans rfl
  have a6 : byteL b.data.toList (p1 + 6) = 34 := (gA 6 (by decide)).trans rfl
  have a7 : byteL b.data.toList (p1 + 7) = 58 := (gA 7 (by decide)).trans rfl
  have a8 : byteL b.data.toList (p1 + 8) = 123 := (gA 8 (by decide)).trans rfl
  have d0 : byteL b.data.toList (q5 + 0) = 125 := (g6 0 (by decide)).trans rfl
  have d1 : byteL b.data.toList (q5 + 1) = 125 := (g6 1 (by decide)).trans rfl
  have d2 : byteL b.data.toList (q5 + 2) = 10 := (g6 2 (by decide)).trans rfl
  simp only [Nat.add_zero] at h0 a0 d0
  have qn : b.data.toList.length > q5 + 2 := byteL_lt d2 (by decide)
  obtain ⟨dE, pE⟩ := digL_run hE
  obtain ⟨dB, pB⟩ := digL_run hD1
  obtain ⟨dN, pN⟩ := digL_run hD2
  obtain ⟨dT, pT⟩ := digL_run hD4
  obtain ⟨dV, pV⟩ := digL_run hD5
  have q3a : q2 + 10 + 4 ≤ q3 := by
    unfold boolL at hB; split at hB
    · simp only [Option.some.injEq] at hB; omega
    · split at hB
      · simp only [Option.some.injEq] at hB; omega
      · cases hB
  obtain ⟨le, rfl⟩ : ∃ l, p1 = p + 6 + l := ⟨p1 - (p + 6), by omega⟩
  obtain ⟨l1, rfl⟩ : ∃ l, q1 = p + 6 + le + 16 + l := ⟨q1 - (p + 6 + le + 16), by omega⟩
  obtain ⟨l2, rfl⟩ : ∃ l, q2 = p + 6 + le + 16 + l1 + 8 + l := ⟨q2 - (p + 6 + le + 16 + l1 + 8), by omega⟩
  obtain ⟨l3, rfl⟩ : ∃ l, q4 = q3 + 8 + l := ⟨q4 - (q3 + 8), by omega⟩
  obtain ⟨l4, rfl⟩ : ∃ l, q5 = q3 + 8 + l3 + 9 + l := ⟨q5 - (q3 + 8 + l3 + 9), by omega⟩
  rw [show p + 6 + le - (p + 6) = le by omega] at dE
  rw [show p + 6 + le + 16 + l1 - (p + 6 + le + 16) = l1 by omega] at dB
  rw [show p + 6 + le + 16 + l1 + 8 + l2 - (p + 6 + le + 16 + l1 + 8) = l2 by omega] at dN
  rw [show q3 + 8 + l3 - (q3 + 8) = l3 by omega] at dT
  rw [show q3 + 8 + l3 + 9 + l4 - (q3 + 8 + l3 + 9) = l4 by omega] at dV
  have := dB.pos; have := dN.pos; have := dT.pos; have := dE.pos; have := dV.pos
  obtain ⟨nd, hpay⟩ := scanLetExpr_fast hp (p + 6 + le + 8) l1 bd' l2 nm q3 l3 ty' l4 vl'
    (by rw [show p + 6 + le + 8 - 8 = p + 6 + le by omega]; exact hlk) (by omega)
    (by rw [show p + 6 + le + 8 + 8 = p + 6 + le + 16 by omega]; exact dB)
    (by rw [show p + 6 + le + 8 + 8 + l1 = p + 6 + le + 16 + l1 by omega]; exact hl2)
    (by rw [show p + 6 + le + 8 + 8 + l1 + 8 = p + 6 + le + 16 + l1 + 8 by omega]; exact dN)
    (by rw [show p + 6 + le + 8 + 8 + l1 + 8 + l2 = p + 6 + le + 16 + l1 + 8 + l2 by omega]; exact hl3)
    (by rw [show p + 6 + le + 8 + 8 + l1 + 8 + l2 + 10 = p + 6 + le + 16 + l1 + 8 + l2 + 10 by omega]; exact hB)
    hl4 dT hl5 dV d0 (by omega)
  have hfw : scanLineLoop b (USize.ofNat (p + 1)) true 0 0 .absent =
      .ok (.expr e' (.letE nm ty' vl' bd' nd)) (USize.ofNat (q3 + 8 + l3 + 9 + l4 + 2)) := by
    rw [lineLoop_ieP hp (p + 1) le e' _ h1 h2 h3 h4 h5 (by rw [show p + 1 + 5 = p + 6 by omega]; exact dE) (by omega)]
    rw [show p + 1 + 5 + le = p + 6 + le by omega, lineLoop_commaP hp _ 3 e' _ a0 (by omega)]
    rw [lineLoop_letE hp (p + 6 + le + 1) (q3 + 8 + l3 + 9 + l4 + 1) 3 e' _ a1 a2 a3 a4 a5 a6 a7
      (by rw [show p + 6 + le + 1 + 7 = p + 6 + le + 8 by omega]; exact a8)
      (by rw [show p + 6 + le + 1 + 7 = p + 6 + le + 8 by omega]; exact hpay) (by omega) (by omega)]
    rw [show q3 + 8 + l3 + 9 + l4 + 2 = q3 + 8 + l3 + 9 + l4 + 1 + 1 by omega]
    exact lineLoop_end hp _ e' _ d1 (by omega)
  exact ⟨nm, nd, lineFwd_of_loop hp i p _ _ hpd h0 hfw d2 (by omega) (by omega)⟩

/-- The letE scanner's answer, as the key buffer holds it: `(value, type, index, end)`. -/
def fastLetAL (bs : List UInt8) (p : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match fastLetL bs p with
  | some (ty, vl, _, e, q) => some (vl, ty, e, q)
  | none => none

/-- The letE line's prefix through the body: `(body, 0, index, the position after the body)`. -/
def fastLetBL (bs : List UInt8) (p : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if litsL bs p gLH 0 then
    match digL bs (p + 6) with
    | some (e, p1) =>
      if litsL bs p1 gLetK 0 then
        match digL bs (p1 + 16) with
        | some (bd, q1) => some (bd, 0, e, q1)
        | none => none
      else none
    | none => none
  else none

theorem fastLetBL_of {bs : List UInt8} {p ty vl bd e q : Nat} (h : fastLetL bs p = some (ty, vl, bd, e, q)) :
    ∃ q1, fastLetBL bs p = some (bd, 0, e, q1) := by
  unfold fastLetL at h
  unfold fastLetBL
  split at h
  case isFalse => cases h
  rename_i hl0
  split at h
  case h_2 => cases h
  rename_i e' p1 hE
  split at h
  case isFalse => cases h
  rename_i hlk
  split at h
  case h_2 => cases h
  rename_i bd' q1 hD1
  refine ⟨q1, ?_⟩
  rw [if_pos hlk]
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
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl, rfl, -⟩ := h
  rw [if_pos hl0]

theorem fastLetL_of_A {bs : List UInt8} {p vl ty e q : Nat} (h : fastLetAL bs p = some (vl, ty, e, q)) :
    ∃ bd, fastLetL bs p = some (ty, vl, bd, e, q) := by
  unfold fastLetAL at h
  split at h
  · rename_i ty' vl' bd' e' q' hm
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨bd', hm⟩
  · cases h

end ConPanqueque.Scan.FA
