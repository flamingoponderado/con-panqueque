import ConPanqueque.Scan.HintVal
import ConPanqueque.Scan.StrTok

/-! # Byte array literals in Pancake

`"byteArrayVal":"00ff"`: a string of pairs of lowercase hexadecimal digits.  `hexByte(b, n, i, kk)` is
byte number `kk` of the literal whose string starts at `i`; `n` is the buffer's length, or `0` for a
string without an escape, whose digits are read straight from the buffer.  `byteArrEnd(b, n, i)` checks
every pair and returns the position after the closing quote. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Scan

open ConLeche.Frontend

/-! ## The value, on lists -/

/-- `hexPairs?` on lists. -/
def hexL : List UInt8 → Option (List UInt8)
  | [] => some []
  | [_] => none
  | a :: c :: r => match hexDigitValue? a, hexDigitValue? c with
    | some hi, some lo => (hexL r).map (fun l => UInt8.ofNat (16 * hi + lo) :: l)
    | _, _ => none

theorem hexPairs_eq (cs : ByteArray) : ∀ m (i : Nat) (r : ByteArray), cs.size - i = m → i ≤ cs.size →
    (hexPairs? cs i r).map (fun v => v.data.toList) =
      (hexL (cs.data.toList.drop i)).map (fun l => r.data.toList ++ l) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro i r hm hi
    have hlen : cs.data.toList.length = cs.size := by simp
    rw [hexPairs?]
    split
    · rename_i h
      rw [List.drop_eq_getElem_cons (by omega : i < cs.data.toList.length),
        List.drop_eq_getElem_cons (by omega : i + 1 < cs.data.toList.length)]
      have e1 : cs[i] = cs.data.toList[i]'(by omega) := by simp [ByteArray.getElem_eq_getElem_data]
      have e2 : cs[i + 1] = cs.data.toList[i + 1]'(by omega) := by simp [ByteArray.getElem_eq_getElem_data]
      rw [e1, e2, hexL]
      split
      · rename_i hi' lo' h1 h2
        rw [h1, h2]
        simp only
        rw [ih _ (by omega) (i + 2) _ rfl (by omega)]
        cases hexL (cs.data.toList.drop (i + 2)) <;> simp [ByteArray.push]
      · rename_i hn
        split
        · rename_i a b h1 h2; exact absurd h2 (hn a b h1)
        · rfl
    · split
      · rename_i h1 h2
        rw [List.drop_eq_getElem_cons (by omega : i < cs.data.toList.length),
          List.drop_eq_nil_of_le (by omega)]
        simp [hexL]
      · rw [List.drop_eq_nil_of_le (by omega)]; simp [hexL]

theorem hexValue_eq (s : String) : (hexValue? s).map (fun v => v.data.toList) = hexL s.toUTF8.data.toList := by
  unfold hexValue?
  simp only
  rw [hexPairs_eq _ _ 0 _ rfl (Nat.zero_le _)]
  simp only [List.drop_zero]
  rw [show (ByteArray.emptyWithCapacity (s.toUTF8.size / 2)).data.toList = [] from rfl]
  simp

/-- Byte `k` of the literal whose digits are `u`. -/
def HexAt (u : List UInt8) (k x : Nat) : Prop :=
  ∃ hi lo, hexDigitValue? (u.getD (2 * k) 0) = some hi ∧ hexDigitValue? (u.getD (2 * k + 1) 0) = some lo ∧
    hi < 16 ∧ lo < 16 ∧ x = 16 * hi + lo

theorem hexL_of : ∀ (m : Nat) (u : List UInt8), u.length = 2 * m → (∀ k, k < m → ∃ x, HexAt u k x) →
    ∃ r, hexL u = some r ∧ r.length = m := by
  intro m
  induction m with
  | zero => intro u hu _; obtain rfl : u = [] := List.length_eq_zero_iff.mp (by omega); exact ⟨[], rfl, rfl⟩
  | succ m ih =>
    intro u hu h
    match u, hu with
    | a :: c :: u', hu =>
      obtain ⟨x, hi, lo, h1, h2, -⟩ := h 0 (by omega)
      obtain ⟨r, hr, hl⟩ := ih u' (by simp at hu; omega) (fun k hk => by
        obtain ⟨x, hi, lo, h1, h2, h3⟩ := h (k + 1) (by omega)
        refine ⟨x, hi, lo, ?_, ?_, h3⟩
        · rw [← h1, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simp
        · rw [← h2, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega]; simp)
      simp at h1 h2
      exact ⟨UInt8.ofNat (16 * hi + lo) :: r, by simp [hexL, h1, h2, hr], by simp [hl]⟩

/-- The digits of an accepted literal: twice its length, and each byte's pair. -/
theorem hexL_get : ∀ (u r : List UInt8), hexL u = some r → u.length = 2 * r.length ∧
    ∀ k (hk : k < r.length) x, HexAt u k x → r[k].toNat = x := by
  intro u
  induction u using hexL.induct with
  | case1 => intro r h; simp only [hexL, Option.some.injEq] at h; subst h; simp
  | case2 a => intro r h; simp [hexL] at h
  | case3 a c u hi lo h2 h1 ih =>
    intro r h
    simp only [hexL, h1, h2, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    obtain ⟨i1, i2⟩ := ih r' hr
    refine ⟨by simp [i1]; omega, fun k hk x hx => ?_⟩
    obtain ⟨hi', lo', g1, g2, l1, l2, rfl⟩ := hx
    cases k with
    | zero =>
      simp at g1 g2
      rw [h1] at g1; rw [h2] at g2
      simp only [Option.some.injEq] at g1 g2
      subst g1; subst g2
      simp only [List.getElem_cons_zero, UInt8.toNat_ofNat']; omega
    | succ k =>
      simp only [List.getElem_cons_succ]
      refine i2 k (by simpa using hk) _ ⟨hi', lo', ?_, ?_, l1, l2, rfl⟩
      · rw [← g1, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simp
      · rw [← g2, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega]; simp
  | case4 a c u hn => 
    intro r h
    unfold hexL at h
    split at h
    · rename_i hi lo h1 h2; exact absurd h2 (hn hi lo h1)
    · simp at h

/-! ## The Pancake side -/

def fHexByte := ofString "hexByte"
def fRecBytes := ofString "recByteArray"

/-- The digit number `x` of the string into `c`, then its value. -/
def digP : ProgHOL 64 :=
  .seq (.ite (.cmp .equal (vv sN) (.const (BitVec.ofNat 64 0)))
      (.assign .local sC (byteE (.op .add [vv sB, .op .add [vv sI, .op .add [vv sX, .const (BitVec.ofNat 64 1)]]])))
      (callTo sC fDec [vv sB, vv sN, vv sI, vv sX]))
    (.ite (.cmp .lower (vv sC) (.const (BitVec.ofNat 64 58)))
      (.ite (.cmp .lower (.const (BitVec.ofNat 64 47)) (vv sC))
        (.assign .local sC (.op .sub [vv sC, .const (BitVec.ofNat 64 48)])) hang)
      (.ite (.cmp .lower (vv sC) (.const (BitVec.ofNat 64 103)))
        (.ite (.cmp .lower (.const (BitVec.ofNat 64 96)) (vv sC))
          (.assign .local sC (.op .sub [vv sC, .const (BitVec.ofNat 64 87)])) hang)
        hang))

/-- `hexByte(b, n, i, kk)`. -/
def hbFun : ProgHOL 64 :=
  .dec sC .one (.const 0) (.dec sX .one (.op .add [vv sKk, vv sKk]) (.dec sK .one (.const 0)
    (.seq digP
    (.seq (.assign .local sK (.shift .lsl (vv sC) (.const (BitVec.ofNat 64 4))))
    (.seq (.assign .local sX (.op .add [vv sX, .const (BitVec.ofNat 64 1)]))
    (.seq digP (.return (.op .add [vv sK, vv sC]))))))))

def HexCode {σ : Type} (t : PanSemStateFiniteExact 64 σ) : Prop :=
  t.code.lookup fHexByte = some ([(sB, .one), (sN, .one), (sI, .one), (sKk, .one)], hbFun, .one)

section
variable {σ : Type}

/-- What the digit reader needs: the string `u` at `i`, and what `n` may be. -/
structure HexStr (b : ByteArray) (i : USize) (N : Nat) (s : String) (e : USize) : Prop where
  hs : scanString b i = .ok s (e + 1)
  he : e.toNat < b.size
  hie : i.toNat + 1 ≤ e.toNat
  hl : s.toUTF8.data.toList.length ≤ e.toNat - (i.toNat + 1)
  hN : N = b.size ∨ (N = 0 ∧ s.toUTF8.data.toList = (b.data.toList.drop (i.toNat + 1)).take (e.toNat - (i.toNat + 1)))

structure HBS (A : BitVec 64) (b : ByteArray) (i : USize) (N x : Nat) (wk : BitVec 64)
    (u : PanSemStateFiniteExact 64 σ) : Prop where
  hb : BytesAt u A b.data.toList
  hc : DecCode u
  lb : u.locals.lookup sB = some (.val (.word A))
  ln : u.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 N)))
  li : u.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat)))
  lx : u.locals.lookup sX = some (.val (.word (BitVec.ofNat 64 x)))
  lk : u.locals.lookup sK = some (.val (.word wk))

theorem retP_weaken {t : PanSemStateFiniteExact 64 σ} {c : ProgHOL 64} {P Q : BitVec 64 → Prop}
    (h : RetP t c P) (hq : ∀ w, P w → Q w) : RetP t c Q := by
  rcases h with hs | ⟨w, r1, hp, r2⟩
  · exact Or.inl hs
  · exact Or.inr ⟨w, r1, hq w hp, r2⟩

theorem retP_step {u : PanSemStateFiniteExact 64 σ} {p q : ProgHOL 64} {Q : BitVec 64 → Prop}
    (h : Stop (evaluateHOLFiniteState u p).1 ∨ ∃ u1 : PanSemStateFiniteExact 64 σ, evaluateHOLFiniteState u p = (none, u1) ∧
      u1.memory = u.memory ∧ u1.memaddrs = u.memaddrs ∧ u1.globals = u.globals ∧ u1.code = u.code ∧ u1.be = u.be ∧
      RetP u1 q Q) : RetP u (.seq p q) Q := by
  rcases h with hs | ⟨u1, hu, m, d, g, c, b, hq⟩
  · exact Or.inl (seq_stop u _ _ hs)
  · exact retP_seq hu hq m d g c b

theorem retP_assoc {u : PanSemStateFiniteExact 64 σ} {p q r : ProgHOL 64} {Q : BitVec 64 → Prop}
    (h : RetP u (.seq p (.seq q r)) Q) : RetP u (.seq (.seq p q) r) Q := by
  unfold RetP at *; rw [seq_assoc]; exact h

/-- `x := f(a₁, …, a₄)` at a callee specified by `RetP`. -/
theorem call4_retP (s : PanSemStateFiniteExact 64 σ) (x f x1 x2 x3 x4 : MlS) (body : ProgHOL 64)
    (a1 a2 a3 a4 : ExpHOL 64) (v1 v2 v3 v4 w0 : BitVec 64) (P : BitVec 64 → Prop) (hnd : [x1, x2, x3, x4].Nodup)
    (hcode : s.code.lookup f = some ([(x1, .one), (x2, .one), (x3, .one), (x4, .one)], body, .one))
    (ha1 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a1 =
      some (.val (.word v1)))
    (ha2 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a2 =
      some (.val (.word v2)))
    (ha3 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a3 =
      some (.val (.word v3)))
    (ha4 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a4 =
      some (.val (.word v4)))
    (hx : s.locals.lookup x = some (.val (.word w0)))
    (hbody : ∀ callee : HolFiniteMapExact MlS (ValueHOL 64),
      callee.lookup x1 = some (.val (.word v1)) → callee.lookup x2 = some (.val (.word v2)) →
      callee.lookup x3 = some (.val (.word v3)) → callee.lookup x4 = some (.val (.word v4)) →
      RetP (callEntryStateHOLFinite s callee) body P) :
    Stop (evaluateHOLFiniteState s (.call (some (some (.local, x), none)) f [a1, a2, a3, a4])).1 ∨
      ∃ w u, P w ∧ evaluateHOLFiniteState s (.call (some (some (.local, x), none)) f [a1, a2, a3, a4]) = (none, u) ∧
        SetsLocal s x w u := by
  obtain ⟨callee, hlk, hx1, hx2, hx3, hx4⟩ := lookupCode4 s f x1 x2 x3 x4 body v1 v2 v3 v4 hnd hcode
  rcases hbody callee hx1 hx2 hx3 hx4 with hs | ⟨w, r1, hp, r2⟩
  · have := call_ret s x f [a1, a2, a3, a4] _ body callee 0 w0
      (by simp [evalListHOLFinite, evalListHOLExact, ha1, ha2, ha3, ha4]) hlk (Or.inl hs) hx
    rcases this with h | ⟨u, hu, -⟩
    · exact Or.inl h
    · exfalso
      rw [evaluateHOLFiniteState_call] at hu
      simp only [evalListHOLFinite] at hu
      have hcl : s.clock ≠ 0 := by
        intro h0; simp [evalListHOLExact, ha1, ha2, ha3, ha4, hlk, h0] at hu
      generalize he : evaluateHOLFiniteState (callEntryStateHOLFinite s callee) body = r at hs
      obtain ⟨r1', r2'⟩ := r
      simp only at hs
      rcases hs with e | ⟨ev, e⟩ <;> subst e <;> simp [evalListHOLExact, ha1, ha2, ha3, ha4, hlk, hcl, he] at hu
  · rcases call_ret s x f [a1, a2, a3, a4] _ body callee w w0
      (by simp [evalListHOLFinite, evalListHOLExact, ha1, ha2, ha3, ha4]) hlk (Or.inr ⟨r1, r2⟩) hx with h | ⟨u, hu, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, u, hp, hu, hs⟩

theorem digVal_lo (c : UInt8) (h1 : 47 < c.toNat) (h2 : c.toNat < 58) :
    hexDigitValue? c = some (c.toNat - 48) := by
  have e1 : (48 : UInt8) ≤ c := UInt8.le_iff_toNat_le.mpr (by show 48 ≤ _; omega)
  have e2 : c ≤ (57 : UInt8) := UInt8.le_iff_toNat_le.mpr (by show _ ≤ 57; omega)
  simp only [hexDigitValue?, e1, e2, decide_true, Bool.and_self, ↓reduceIte]
  rw [UInt8.toNat_sub_of_le _ _ e1]; rfl

theorem digVal_hi (c : UInt8) (h1 : 96 < c.toNat) (h2 : c.toNat < 103) :
    hexDigitValue? c = some (c.toNat - 87) := by
  have e1 : (97 : UInt8) ≤ c := UInt8.le_iff_toNat_le.mpr (by show 97 ≤ _; omega)
  have e2 : c ≤ (102 : UInt8) := UInt8.le_iff_toNat_le.mpr (by show _ ≤ 102; omega)
  have e3 : ¬ c ≤ (57 : UInt8) := fun h => by have := UInt8.le_iff_toNat_le.mp h; simp at this; omega
  simp only [hexDigitValue?, e1, e2, e3, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, Bool.and_self,
    ↓reduceIte]
  rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by show 87 ≤ _; omega))]; rfl

theorem dig_spec {A : BitVec 64} {b : ByteArray} (hp : Plat b) {i e : USize} {N x : Nat} {s : String}
    (hN : HexStr b i N s e) (hx : x < s.toUTF8.data.toList.length) (hi : i.toNat < b.size) {wk : BitVec 64}
    {u : PanSemStateFiniteExact 64 σ} (hu : HBS A b i N x wk u) (hc : ∃ w, u.locals.lookup sC = some (.val (.word w)))
    {q : ProgHOL 64} {Q : BitVec 64 → Prop}
    (k : ∀ (d : Nat) (u' : PanSemStateFiniteExact 64 σ), hexDigitValue? (s.toUTF8.data.toList.getD x 0) = some d → d < 16 →
      HBS A b i N x wk u' → u'.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 d))) → RetP u' q Q) :
    RetP u (.seq digP q) Q := by
  have hroom := hp.room
  obtain ⟨w0, lc⟩ := hc
  unfold digP
  apply retP_assoc
  obtain ⟨c, hcd⟩ : ∃ c, c = s.toUTF8.data.toList.getD x 0 := ⟨_, rfl⟩
  rw [← hcd] at k
  have hcl := UInt8.toNat_lt c
  have hcg : (s.toUTF8.data.toList[x]'hx) = c := by rw [hcd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; rfl
  -- the digit's value
  have val : ∀ u1 : PanSemStateFiniteExact 64 σ, HBS A b i N x wk u1 →
      u1.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 c.toNat))) →
      RetP u1 (.seq (.ite (.cmp .lower (vv sC) (.const (BitVec.ofNat 64 58)))
        (.ite (.cmp .lower (.const (BitVec.ofNat 64 47)) (vv sC))
          (.assign .local sC (.op .sub [vv sC, .const (BitVec.ofNat 64 48)])) hang)
        (.ite (.cmp .lower (vv sC) (.const (BitVec.ofNat 64 103)))
          (.ite (.cmp .lower (.const (BitVec.ofNat 64 96)) (vv sC))
            (.assign .local sC (.op .sub [vv sC, .const (BitVec.ofNat 64 87)])) hang)
          hang)) q) Q := by
    intro u1 h1 lc1
    apply retP_step
    have ek : ∀ k, @evalHOLExact 64 σ _ u1.toExact (fun a => Classical.propDecidable (u1.memaddrs a))
        (.const (BitVec.ofNat 64 k)) = some (.val (.word (BitVec.ofNat 64 k))) := fun k => by simp [evalHOLExact]
    have fin : ∀ d k, k ≤ c.toNat → d = c.toNat - k → hexDigitValue? c = some d → d < 16 →
        ∃ u2 : PanSemStateFiniteExact 64 σ, evaluateHOLFiniteState u1
          (.assign .local sC (.op .sub [vv sC, .const (BitVec.ofNat 64 k)])) = (none, u2) ∧
        u2.memory = u1.memory ∧ u2.memaddrs = u1.memaddrs ∧ u2.globals = u1.globals ∧ u2.code = u1.code ∧
        u2.be = u1.be ∧ RetP u2 q Q := by
      intro d k' hk hd hv hd16
      have ev := (evn_sub u1 (evn_var u1 sC _ (by omega) lc1) ⟨ek k', by omega⟩ hk).1
      refine ⟨_, ConsLoop.assign_local u1 sC _ (BitVec.ofNat 64 d) _ (by rw [hd]; exact ev) lc1,
        rfl, rfl, rfl, rfl, rfl, ?_⟩
      have o : ∀ y, y ≠ sC → (setVarHOLFinite sC (.val (.word (BitVec.ofNat 64 d))) u1).locals.lookup y =
        u1.locals.lookup y := fun y hy => lookup_setVar_other _ _ hy
      exact k d _ hv hd16 ⟨bytesAt_congr h1.hb rfl rfl rfl, h1.hc, by rw [o _ (by decide)]; exact h1.lb,
        by rw [o _ (by decide)]; exact h1.ln, by rw [o _ (by decide)]; exact h1.li,
        by rw [o _ (by decide)]; exact h1.lx, by rw [o _ (by decide)]; exact h1.lk⟩ (lookup_setVar_same _ _ _)
    rw [ite_word u1 _ _ _ _ (eval_lower u1 _ _ c.toNat 58 (by omega) (by omega) (eval_vv u1 sC _ lc1) (ek 58))]
    by_cases h58 : c.toNat < 58
    · simp only [bw, h58, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
      rw [ite_word u1 _ _ _ _ (eval_lower u1 _ _ 47 c.toNat (by omega) (by omega) (ek 47) (eval_vv u1 sC _ lc1))]
      by_cases h47 : 47 < c.toNat
      · simp only [bw, h47, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
        exact Or.inr (fin _ 48 (by omega) rfl (digVal_lo c h47 h58) (by omega))
      · simp only [bw, h47, ↓reduceIte, ne_eq, not_true_eq_false]; exact Or.inl (stop_hang u1)
    · simp only [bw, h58, ↓reduceIte, ne_eq, not_true_eq_false]
      rw [ite_word u1 _ _ _ _ (eval_lower u1 _ _ c.toNat 103 (by omega) (by omega) (eval_vv u1 sC _ lc1) (ek 103))]
      by_cases h103 : c.toNat < 103
      · simp only [bw, h103, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
        rw [ite_word u1 _ _ _ _ (eval_lower u1 _ _ 96 c.toNat (by omega) (by omega) (ek 96) (eval_vv u1 sC _ lc1))]
        by_cases h96 : 96 < c.toNat
        · simp only [bw, h96, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
          exact Or.inr (fin _ 87 (by omega) rfl (digVal_hi c h96 h103) (by omega))
        · simp only [bw, h96, ↓reduceIte, ne_eq, not_true_eq_false]; exact Or.inl (stop_hang u1)
      · simp only [bw, h103, ↓reduceIte, ne_eq, not_true_eq_false]; exact Or.inl (stop_hang u1)
  have hset : ∀ u1 : PanSemStateFiniteExact 64 σ, SetsLocal u sC (BitVec.ofNat 64 c.toNat) u1 → HBS A b i N x wk u1 ∧
      u1.locals.lookup sC = some (.val (.word (BitVec.ofNat 64 c.toNat))) := by
    rintro u1 ⟨m, d, g, cc, be, l, lo⟩
    exact ⟨⟨bytesAt_congr hu.hb m d be, by unfold DecCode; rw [cc]; exact hu.hc, by rw [lo _ (by decide)]; exact hu.lb,
      by rw [lo _ (by decide)]; exact hu.ln, by rw [lo _ (by decide)]; exact hu.li,
      by rw [lo _ (by decide)]; exact hu.lx, by rw [lo _ (by decide)]; exact hu.lk⟩, l⟩
  have hNl : N < 2 ^ 64 := by rcases hN.hN with h | h <;> omega
  have he := hN.he
  have hie := hN.hie
  have hlen := hN.hl
  rcases hN.hN with hNb | ⟨hN0, hpl⟩
  · -- an escaped string: decoded digit by digit
    apply retP_step
    rw [ite_word u _ _ _ _ (eval_eq_c u sN N 0 hNl (by decide) hu.ln)]
    have hz : ¬ N = 0 := by omega
    simp only [bw, hz, ↓reduceIte, ne_eq, not_true_eq_false]
    rcases call4_retP u sC fDec sB sN sI sKk decFun (vv sB) (vv sN) (vv sI) (vv sX) _ _ _ _ _
      (fun w => w = BitVec.ofNat 64 c.toNat) (by decide) hu.hc (eval_vv u sB _ hu.lb)
      (eval_vv u sN _ hu.ln) (eval_vv u sI _ hu.li) (eval_vv u sX _ hu.lx) lc
      (fun callee h1 h2 h3 h4 => by
        refine retP_weaken (decFun_sound (callEntryStateHOLFinite u callee) A b hp (bytesAt_congr hu.hb rfl rfl rfl) i (by omega) x (by omega) h1
          (by rw [← hNb]; exact h2) h3 h4) ?_
        rintro w ⟨e', s', h', -, -, hw, -⟩
        rw [hN.hs] at h'
        simp only [ScanRes.ok.injEq] at h'
        obtain ⟨rfl, -⟩ := h'
        rw [hw, dif_pos hx, hcg]) with hs | ⟨w, u1, rfl, hu1, hs⟩
    · exact Or.inl hs
    · exact Or.inr ⟨u1, hu1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, val u1 (hset u1 hs).1 (hset u1 hs).2⟩
  · apply retP_step
    rw [ite_word u _ _ _ _ (eval_eq_c u sN N 0 hNl (by decide) hu.ln)]
    simp only [bw, hN0, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    have hpos : i.toNat + (x + 1) < b.data.toList.length := by simp; omega
    have hcb : (b.data.toList[i.toNat + (x + 1)]'hpos) = c := by
      rw [← hcg]
      have : s.toUTF8.data.toList[x]? = b.data.toList[i.toNat + (x + 1)]? := by
        rw [hpl, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega
      rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hpos] at this
      exact (Option.some.inj this).symm
    have e1 := evn_add u (evn_var u sI i.toNat (by omega) hu.li)
      (evn_add u (evn_var u sX x (by omega) hu.lx) (evn_const u 1 (by decide)) (by omega)) (by omega)
    have ha := eval_byteE_bytes u (.op .add [vv sB, .op .add [vv sI, .op .add [vv sX, .const (BitVec.ofNat 64 1)]]]) A b.data.toList
      (i.toNat + (x + 1)) hu.hb hpos (ev_add u (eval_vv u sB _ hu.lb) e1.1)
    rw [hcb] at ha
    have hs : SetsLocal u sC (BitVec.ofNat 64 c.toNat) (setVarHOLFinite sC (.val (.word (BitVec.ofNat 64 c.toNat))) u) :=
      ⟨rfl, rfl, rfl, rfl, rfl, lookup_setVar_same _ _ _, fun y hy => lookup_setVar_other _ _ hy⟩
    exact Or.inr ⟨_, ConsLoop.assign_local u sC _ _ _ ha lc, rfl, rfl, rfl, rfl, rfl,
      val _ (hset _ hs).1 (hset _ hs).2⟩

/-- **`hexByte`**: byte `kk` of the literal. -/
theorem hbFun_sound (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (b : ByteArray) (hp : Plat b)
    (hb : BytesAt t A b.data.toList) (hc : DecCode t) (i e : USize) (N kk : Nat) (s : String)
    (hN : HexStr b i N s e) (hk : 2 * kk + 1 < s.toUTF8.data.toList.length)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 N))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat))))
    (lK : t.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk)))) :
    RetP t hbFun (fun w => ∃ x, w = BitVec.ofNat 64 x ∧ x < 256 ∧ HexAt s.toUTF8.data.toList kk x) := by
  have hroom := hp.room
  have he := hN.he
  have hie := hN.hie
  have hlen := hN.hl
  have hi : i.toNat < b.size := by omega
  unfold hbFun
  refine retP_dec (w := 0) (by simp [evalHOLExact]) ?_
  let t1 := setVarHOLFinite sC (.val (.word 0)) t
  have lK1 : t1.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk))) := by lk [t1]; exact lK
  have e0 := evn_add t1 (evn_var t1 sKk kk (by omega) lK1) (evn_var t1 sKk kk (by omega) lK1) (by omega)
  rw [show kk + kk = 2 * kk by omega] at e0
  refine retP_dec e0.1 (retP_dec (w := 0) (by simp [evalHOLExact]) ?_)
  let t3 := setVarHOLFinite sK (.val (.word 0)) (setVarHOLFinite sX (.val (.word (BitVec.ofNat 64 (2 * kk)))) t1)
  have H3 : HBS A b i N (2 * kk) 0 t3 := ⟨bytesAt_congr hb rfl rfl rfl, hc, by lk [t3, t1]; exact lb,
    by lk [t3, t1]; exact ln, by lk [t3, t1]; exact li, by lk [t3], by lk [t3]⟩
  refine dig_spec hp hN (by omega) hi H3 ⟨0, by lk [t3, t1]⟩ (fun hi' u1 h1 l1 H1 lc1 => ?_)
  have e1 := evn_shl u1 4 (by decide) (evn_var u1 sC hi' (by omega) lc1) (by omega)
  refine retP_seq (ConsLoop.assign_local u1 sK _ _ _ e1.1 H1.lk) ?_ rfl rfl rfl rfl rfl
  let u2 := setVarHOLFinite sK (.val (.word (BitVec.ofNat 64 (2 ^ 4 * hi')))) u1
  have o2 : ∀ y, y ≠ sK → u2.locals.lookup y = u1.locals.lookup y := fun y hy => lookup_setVar_other _ _ hy
  have lx2 : u2.locals.lookup sX = some (.val (.word (BitVec.ofNat 64 (2 * kk)))) := by
    rw [o2 _ (by decide)]; exact H1.lx
  have e2 := evn_add u2 (evn_var u2 sX (2 * kk) (by omega) lx2) (evn_const u2 1 (by decide)) (by omega)
  refine retP_seq (ConsLoop.assign_local u2 sX _ _ _ e2.1 lx2) ?_ rfl rfl rfl rfl rfl
  let u3 := setVarHOLFinite sX (.val (.word (BitVec.ofNat 64 (2 * kk + 1)))) u2
  have o3 : ∀ y, y ≠ sX → y ≠ sK → u3.locals.lookup y = u1.locals.lookup y := fun y h1 h2 => by
    show (setVarHOLFinite _ _ u2).locals.lookup y = _; rw [lookup_setVar_other _ _ h1, o2 y h2]
  have H4 : HBS A b i N (2 * kk + 1) (BitVec.ofNat 64 (2 ^ 4 * hi')) u3 :=
    ⟨bytesAt_congr H1.hb rfl rfl rfl, H1.hc, by rw [o3 _ (by decide) (by decide)]; exact H1.lb,
      by rw [o3 _ (by decide) (by decide)]; exact H1.ln, by rw [o3 _ (by decide) (by decide)]; exact H1.li,
      lookup_setVar_same _ _ _, by
        show (setVarHOLFinite _ _ u2).locals.lookup sK = _
        rw [lookup_setVar_other _ _ (by decide)]; exact lookup_setVar_same _ _ _⟩
  refine dig_spec hp hN hk hi H4 ⟨_, by rw [o3 _ (by decide) (by decide)]; exact lc1⟩ (fun lo' u5 h2 l2 H5 lc5 => ?_)
  have e5 := evn_add u5 (evn_var u5 sK (2 ^ 4 * hi') (by omega) H5.lk) (evn_var u5 sC lo' (by omega) lc5) (by omega)
  unfold RetP
  rw [evaluateHOLFiniteState_eq_evaluate_def u5 (.return _)]
  refine Or.inr ⟨BitVec.ofNat 64 (2 ^ 4 * hi' + lo'), ?_, ⟨16 * hi' + lo', rfl, by omega, hi', lo', h1, h2, l1, l2, rfl⟩, ?_⟩
  · simp [e5.1, shapeOfHOLExact, Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL]
  · simp [e5.1, shapeOfHOLExact, Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL, emptyLocalsHOLFinite] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The end of a literal -/

/-- One byte checked, or the string's end. -/
def hxBody : ProgHOL 64 :=
  .ite (.cmp .lower (.op .add [.op .add [vv sK, vv sK], .const (BitVec.ofNat 64 1)]) (vv sR))
    (.seq (callTo sC fHexByte [vv sB, vv sX, vv sI, vv sK])
      (.assign .local sK (.op .add [vv sK, .const (BitVec.ofNat 64 1)])))
    hang

/-- The string at `i`: its closing quote into `e`, its decoded length into `res`, and into `x` the
second argument of `hexByte`. -/
def hexPre (q : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo sE2 fStr [vv sB, vv sN, vv sI])
  (.seq (callTo sR fDec [vv sB, vv sN, vv sI, .const (BitVec.ofNat 64 (2 ^ 64 - 1))])
  (.seq (.ite (.cmp .equal (vv sR) (.op .sub [vv sE2, .op .add [vv sI, .const (BitVec.ofNat 64 1)]])) .skip
      (.assign .local sX (vv sN))) q))

/-- `recByteArray(b, n, i)`: the position after the byte array literal at `i`. -/
def hxFun : ProgHOL 64 :=
  .dec sE2 .one (.const 0) (.dec sR .one (.const 0) (.dec sX .one (.const 0) (.dec sK .one (.const 0)
    (.dec sC .one (.const 0)
      (hexPre (.seq (.while (.cmp .lower (.op .add [vv sK, vv sK]) (vv sR)) hxBody)
        (.return (.op .add [vv sE2, .const (BitVec.ofNat 64 1)]))))))))

/-- The state of `hxFun`'s loop. -/
structure HxI (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (b : ByteArray) (i e : USize) (N L : Nat)
    (u8 : List UInt8) (u : PanSemStateFiniteExact 64 σ) : Prop where
  m : u.memory = t.memory
  d : u.memaddrs = t.memaddrs
  g : u.globals = t.globals
  c : u.code = t.code
  be : u.be = t.be
  lb : u.locals.lookup sB = some (.val (.word A))
  li : u.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat)))
  le : u.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 e.toNat)))
  lr : u.locals.lookup sR = some (.val (.word (BitVec.ofNat 64 L)))
  lx : u.locals.lookup sX = some (.val (.word (BitVec.ofNat 64 N)))
  lc : ∃ w, u.locals.lookup sC = some (.val (.word w))
  lk : ∃ k, u.locals.lookup sK = some (.val (.word (BitVec.ofNat 64 k))) ∧ 2 * k ≤ L ∧
    ∀ j, j < k → ∃ x, HexAt u8 j x

theorem scanQuotedHex_of {b : ByteArray} {i e : USize} {s : String} (hs : scanString b i = .ok s e) {m : Nat}
    (hl : s.toUTF8.data.toList.length = 2 * m) (h : ∀ k, k < m → ∃ x, HexAt s.toUTF8.data.toList k x) :
    ∃ v, scanQuotedHex b i = .ok v e := by
  obtain ⟨r, hr, -⟩ := hexL_of m _ hl h
  have := hexValue_eq s
  rw [hr] at this
  cases hv : hexValue? s with
  | none => rw [hv] at this; simp at this
  | some v => exact ⟨v, by unfold scanQuotedHex; rw [hs]; simp only [hv]⟩

/-- **The byte array scanner is sound for con-leche's `scanQuotedHex`**. -/
theorem hxFun_sound (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (b : ByteArray) (hp : Plat b)
    (hb : BytesAt t A b.data.toList) (hcP : SkipPlainCode t)
    (hcS : t.code.lookup fStr = some ([(sB, .one), (sN, .one), (sI, .one)], ssFun, .one))
    (hcD : DecCode t) (hcH : HexCode t) (i : USize) (hi : i.toNat ≤ b.size)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat)))) :
    RetP t hxFun (fun w => ∃ j : USize, w = BitVec.ofNat 64 j.toNat ∧ j.toNat ≤ b.size ∧
      ∃ v, scanQuotedHex b i = .ok v j) := by
  have hroom := hp.room
  have hS := hp.size
  unfold hxFun hexPre
  refine retP_dec (w := 0) (by simp [evalHOLExact]) (retP_dec (w := 0) (by simp [evalHOLExact])
    (retP_dec (w := 0) (by simp [evalHOLExact]) (retP_dec (w := 0) (by simp [evalHOLExact])
      (retP_dec (w := 0) (by simp [evalHOLExact]) ?_))))
  let t1 := setVarHOLFinite sC (.val (.word 0)) (setVarHOLFinite sK (.val (.word 0)) (setVarHOLFinite sX (.val (.word 0))
    (setVarHOLFinite sR (.val (.word 0)) (setVarHOLFinite sE2 (.val (.word (0 : BitVec 64))) t))))
  refine retP_call3P (P := fun w => ∃ e : USize, w = BitVec.ofNat 64 e.toNat ∧ e.toNat < b.size ∧
      i.toNat + 1 ≤ e.toNat ∧ ∃ s, scanString b i = .ok s (e + 1)) (s := t1) (w0 := 0) (v1 := A)
      (v2 := BitVec.ofNat 64 b.size) (v3 := BitVec.ofNat 64 i.toNat)
    (by decide) (by decide) (by decide) hcS (eval_vv t1 sB _ (by lk [t1]; exact lb))
    (eval_vv t1 sN _ (by lk [t1]; exact ln)) (eval_vv t1 sI _ (by lk [t1]; exact li)) (by lk [t1])
    (fun callee h1 h2 h3 => ssFun_sound2 (callEntryStateHOLFinite t1 callee) A b hp (bytesAt_congr hb rfl rfl rfl) i hi hcP h1 h2 h3) ?_
  rintro w u2 ⟨e, rfl, hel, hie, s, hs⟩ ⟨m2, d2, g2, c2, b2, le2, lo2⟩
  have lb2 : u2.locals.lookup sB = some (.val (.word A)) := by rw [lo2 _ (by decide)]; lk [t1]; exact lb
  have ln2 : u2.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))) := by
    rw [lo2 _ (by decide)]; lk [t1]; exact ln
  have li2 : u2.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat))) := by
    rw [lo2 _ (by decide)]; lk [t1]; exact li
  apply retP_step
  rcases call4_retP u2 sR fDec sB sN sI sKk decFun (vv sB) (vv sN) (vv sI) (.const (BitVec.ofNat 64 (2 ^ 64 - 1))) _ _ _
      (BitVec.ofNat 64 (2 ^ 64 - 1)) 0
      (fun w => w = BitVec.ofNat 64 s.toUTF8.data.toList.length ∧
        (s.toUTF8.data.toList.length = e.toNat - (i.toNat + 1) →
          s.toUTF8.data.toList = (b.data.toList.drop (i.toNat + 1)).take (e.toNat - (i.toNat + 1))) ∧
        s.toUTF8.data.toList.length ≤ e.toNat - (i.toNat + 1)) (by decide) (by rw [c2]; exact hcD)
      (eval_vv u2 sB _ lb2) (eval_vv u2 sN _ ln2) (eval_vv u2 sI _ li2) (by simp [evalHOLExact])
      (by rw [lo2 _ (by decide)]; lk [t1])
      (fun callee h1 h2 h3 h4 => by
        refine retP_weaken (decFun_sound (callEntryStateHOLFinite u2 callee) A b hp (bytesAt_congr hb m2 d2 b2) i hi (2 ^ 64 - 1) (by decide) h1 h2 h3 h4) ?_
        rintro w ⟨e', s', h', hel', -, hw, hpl, hle⟩
        have he1 := ConLeche.Frontend.usizeStep b e ((hp.lt_iff e).mpr hel)
        have he2 := ConLeche.Frontend.usizeStep b e' ((hp.lt_iff e').mpr hel')
        rw [hs] at h'
        simp only [ScanRes.ok.injEq] at h'
        obtain ⟨rfl, h''⟩ := h'
        obtain rfl : e = e' := USize.toNat_inj.mp (by have := congrArg USize.toNat h''; omega)
        rw [dif_neg (by omega)] at hw
        exact ⟨hw, hpl, hle⟩) with hs' | ⟨w, u3, ⟨rfl, hpl, hle⟩, hu3, m3, d3, g3, c3, b3, lr3, lo3⟩
  · exact Or.inl hs'
  refine Or.inr ⟨u3, hu3, m3, d3, g3, c3, b3, ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = s.toUTF8.data.toList.length := ⟨_, rfl⟩
  rw [← hL] at lr3 hpl hle
  have lx3 : u3.locals.lookup sX = some (.val (.word 0)) := by
    rw [lo3 _ (by decide), lo2 _ (by decide)]; lk [t1]
  have le3 : u3.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 e.toNat))) := by
    rw [lo3 _ (by decide)]; exact le2
  have li3 : u3.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat))) := by rw [lo3 _ (by decide)]; exact li2
  have es := evn_sub u3 (evn_var u3 sE2 e.toNat (by omega) le3)
    (evn_add u3 (evn_var u3 sI i.toNat (by omega) li3) (evn_const u3 1 (by decide)) (by omega)) hie
  -- the loop's entry
  have mk : ∀ (N : Nat) (u4 : PanSemStateFiniteExact 64 σ), u4.memory = u3.memory → u4.memaddrs = u3.memaddrs →
      u4.globals = u3.globals → u4.code = u3.code → u4.be = u3.be →
      (∀ y, y ≠ sX → u4.locals.lookup y = u3.locals.lookup y) →
      u4.locals.lookup sX = some (.val (.word (BitVec.ofNat 64 N))) →
      HxI t A b i e N L s.toUTF8.data.toList u4 := by
    intro N u4 h1 h2 h3 h4 h5 lo lx
    refine ⟨h1.trans (m3.trans m2), h2.trans (d3.trans d2), h3.trans (g3.trans g2), h4.trans (c3.trans c2),
      h5.trans (b3.trans b2), ?_, ?_, ?_, ?_, lx, ⟨0, ?_⟩, 0, ?_, by omega, fun j hj => by omega⟩
    · rw [lo _ (by decide), lo3 _ (by decide)]; exact lb2
    · rw [lo _ (by decide)]; exact li3
    · rw [lo _ (by decide)]; exact le3
    · rw [lo _ (by decide)]; exact lr3
    · rw [lo _ (by decide), lo3 _ (by decide), lo2 _ (by decide)]; lk [t1]
    · rw [lo _ (by decide), lo3 _ (by decide), lo2 _ (by decide)]; lk [t1]; rfl
  -- the loop
  have loop : ∀ (N : Nat) (u4 : PanSemStateFiniteExact 64 σ), HexStr b i N s e →
      HxI t A b i e N L s.toUTF8.data.toList u4 →
      RetP u4 (.seq (.while (.cmp .lower (.op .add [vv sK, vv sK]) (vv sR)) hxBody)
        (.return (.op .add [vv sE2, .const (BitVec.ofNat 64 1)]))) (fun w => ∃ j : USize, w = BitVec.ofNat 64 j.toNat ∧
          j.toNat ≤ b.size ∧ ∃ v, scanQuotedHex b i = .ok v j) := by
    intro N u4 hN hI
    have hNl : N ≤ b.size := by rcases hN.hN with h | h <;> omega
    apply retP_step
    have W := while_stop (.cmp .lower (.op .add [vv sK, vv sK]) (vv sR)) hxBody
      (HxI t A b i e N L s.toUTF8.data.toList)
      (fun u => HxI t A b i e N L s.toUTF8.data.toList u ∧ ∃ m, L = 2 * m ∧ ∀ j, j < m → ∃ x, HexAt s.toUTF8.data.toList j x)
      (fun u hu => by
        obtain ⟨k, lk, hk, hks⟩ := hu.lk
        have ek := evn_add u (evn_var u sK k (by omega) lk) (evn_var u sK k (by omega) lk) (by omega)
        refine ⟨bw (k + k < L), eval_lower u _ _ (k + k) L (by omega) (by omega) ek.1 (eval_vv u sR _ hu.lr),
          fun hw => ⟨hu, k, ?_, hks⟩, fun hw _ => ?_⟩
        · by_cases h : k + k < L
          · simp [bw, h] at hw
          · omega
        have hkl : k + k < L := by
          by_cases h : k + k < L
          · exact h
          · simp [bw, h] at hw
        let v := decClockHOLFinite u
        have lkv : v.locals.lookup sK = some (.val (.word (BitVec.ofNat 64 k))) := lk
        have e1 := evn_add v (evn_add v (evn_var v sK k (by omega) lkv) (evn_var v sK k (by omega) lkv) (by omega))
          (evn_const v 1 (by decide)) (by omega)
        unfold hxBody
        rw [ite_word v _ _ _ _ (eval_lower v _ _ (k + k + 1) L (by omega) (by omega) e1.1 (eval_vv v sR _ hu.lr))]
        by_cases hk1 : k + k + 1 < L
        case neg => simp only [bw, hk1, ↓reduceIte, ne_eq, not_true_eq_false]; exact Or.inl (stop_hang v)
        simp only [bw, hk1, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
        obtain ⟨wc, lc⟩ := hu.lc
        rcases call4_retP v sC fHexByte sB sN sI sKk hbFun (vv sB) (vv sX) (vv sI) (vv sK) _ _ _ _ _ _ (by decide)
          (by show u.code.lookup _ = _; rw [hu.c]; exact hcH) (eval_vv v sB _ hu.lb) (eval_vv v sX _ hu.lx)
          (eval_vv v sI _ hu.li) (eval_vv v sK _ lkv) lc
          (fun callee h1 h2 h3 h4 => hbFun_sound (callEntryStateHOLFinite v callee) A b hp (bytesAt_congr hb hu.m hu.d hu.be)
            (by show u.code.lookup _ = _; rw [hu.c]; exact hcD) i e N k s hN (by omega) h1 h2 h3 h4) with
          hs' | ⟨w, u5, ⟨x, -, -, hx⟩, hu5, m5, d5, g5, c5, b5, lc5, lo5⟩
        · exact Or.inl (seq_stop v _ _ hs')
        unfold callTo
        rw [seq_normal _ hu5]
        have lk5 : u5.locals.lookup sK = some (.val (.word (BitVec.ofNat 64 k))) := by rw [lo5 _ (by decide)]; exact lk
        have e6 := evn_add u5 (evn_var u5 sK k (by omega) lk5) (evn_const u5 1 (by decide)) (by omega)
        rw [ConsLoop.assign_local u5 sK _ _ _ e6.1 lk5]
        have lo6 : ∀ y, y ≠ sK → (setVarHOLFinite sK (.val (.word (BitVec.ofNat 64 (k + 1)))) u5).locals.lookup y =
          u5.locals.lookup y := fun y hy => lookup_setVar_other _ _ hy
        refine Or.inr ⟨rfl, m5.trans hu.m, d5.trans hu.d, g5.trans hu.g, c5.trans hu.c, b5.trans hu.be, ?_, ?_, ?_, ?_, ?_,
          ⟨w, ?_⟩, k + 1, lookup_setVar_same _ _ _, by omega, fun j hj => ?_⟩
        · rw [lo6 _ (by decide), lo5 _ (by decide)]; exact hu.lb
        · rw [lo6 _ (by decide), lo5 _ (by decide)]; exact hu.li
        · rw [lo6 _ (by decide), lo5 _ (by decide)]; exact hu.le
        · rw [lo6 _ (by decide), lo5 _ (by decide)]; exact hu.lr
        · rw [lo6 _ (by decide), lo5 _ (by decide)]; exact hu.lx
        · rw [lo6 _ (by decide)]; exact lc5
        · by_cases hjk : j = k
          · subst hjk; exact ⟨x, hx⟩
          · exact hks j (by omega)) u4 hI
    rcases W with hs' | ⟨hn, hI', m, hm, hall⟩
    · exact Or.inl hs'
    generalize hr : evaluateHOLFiniteState u4 (.while (.cmp .lower (.op .add [vv sK, vv sK]) (vv sR)) hxBody) = r at hn hI'
    obtain ⟨r1, u6⟩ := r
    simp only at hn hI'
    subst hn
    refine Or.inr ⟨u6, rfl, hI'.m.trans hI.m.symm, hI'.d.trans hI.d.symm, hI'.g.trans hI.g.symm, hI'.c.trans hI.c.symm,
      hI'.be.trans hI.be.symm, ?_⟩
    have he1 := ConLeche.Frontend.usizeStep b e ((hp.lt_iff e).mpr hel)
    have er := evn_add u6 (evn_var u6 sE2 e.toNat (by omega) hI'.le) (evn_const u6 1 (by decide)) (by omega)
    obtain ⟨v, hv⟩ := scanQuotedHex_of hs (by rw [← hL]; exact hm) hall
    unfold RetP
    rw [evaluateHOLFiniteState_eq_evaluate_def u6 (.return _)]
    refine Or.inr ⟨BitVec.ofNat 64 (e.toNat + 1), ?_, ⟨e + 1, by rw [he1], by omega, v, hv⟩, ?_⟩
    · simp [er.1, shapeOfHOLExact, Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL]
    · simp [er.1, shapeOfHOLExact, Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL, emptyLocalsHOLFinite] <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply retP_step
  have hcmp := ConsLoop.eval_cmp_of u3 .equal (vv sR) _ _ _ (eval_vv u3 sR _ lr3) es.1
  rw [bw_eq _ _ (by omega) (by omega)] at hcmp
  rw [ite_word u3 _ _ _ _ hcmp]
  by_cases hpq : L = e.toNat - (i.toNat + 1)
  · simp only [bw, hpq, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    refine Or.inr ⟨u3, skip_eval u3, rfl, rfl, rfl, rfl, rfl, loop 0 u3
      ⟨hs, hel, hie, by omega, Or.inr ⟨rfl, hpl hpq⟩⟩ (mk 0 u3 rfl rfl rfl rfl rfl (fun _ _ => rfl) lx3)⟩
  · simp only [bw, hpq, ↓reduceIte, ne_eq, not_true_eq_false]
    refine Or.inr ⟨_, ConsLoop.assign_local u3 sX (vv sN) (BitVec.ofNat 64 b.size) _
      (eval_vv u3 sN _ (by rw [lo3 _ (by decide)]; exact ln2)) lx3, rfl, rfl, rfl, rfl, rfl, loop b.size _
      ⟨hs, hel, hie, by omega, Or.inl rfl⟩ (mk b.size _ rfl rfl rfl rfl rfl
        (fun y hy => lookup_setVar_other _ _ hy) (lookup_setVar_same _ _ _))⟩

end

end ConPanqueque.Scan
