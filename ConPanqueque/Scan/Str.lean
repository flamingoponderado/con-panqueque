import ConPanqueque.Scan.EscLoop

/-! # Strings, soundly restricted

The Pancake scanner accepts a JSON string whose body is printable ASCII with no backslash
(`isPlainN`), and rejects every other string.  Soundness only: when it returns, con-leche's
`scanString` accepts the same string, with the body's bytes as its value (`scanString_plain`); a
string con-leche accepts but the Pancake scanner rejects (escapes, non-ASCII) costs completeness,
not soundness. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V

namespace ConPanqueque.Scan

/-- A plain string byte: printable ASCII, not `"` or `\`. -/
def isPlainN (c : Nat) : Bool := decide (32 ≤ c) && decide (c ≤ 126) && !(c == 34) && !(c == 92)

def asciiChars (l : List UInt8) : List Char := l.map Char.ofUInt8

theorem flatMap_ascii (l : List UInt8) (h : ∀ x ∈ l, x.toNat < 128) :
    (asciiChars l).flatMap String.utf8EncodeChar = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    simp only [asciiChars, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    have hs : (Char.ofUInt8 x).utf8Size = 1 := by
      simp only [Char.utf8Size, Char.ofUInt8]
      have : x.toUInt32 ≤ 127 := by rw [UInt32.le_iff_toNat_le]; simp; omega
      simp [this]
    rw [String.utf8EncodeChar_eq_singleton hs]
    simp [Char.ofUInt8]

/-- An ASCII byte array is valid UTF-8. -/
theorem ascii_valid (b : ByteArray) (h : ∀ x ∈ b.data.toList, x.toNat < 128) : ByteArray.IsValidUTF8 b := by
  refine ⟨asciiChars b.data.toList, ?_⟩
  simp only [List.utf8Encode, flatMap_ascii _ h]
  apply ByteArray.ext; simp [List.data_toByteArray]

theorem strClose_plain {b : ByteArray} (hp : Plat b) (e : USize) (he : e.toNat < b.size)
    (hq : b.data.toList[e.toNat]'(by simpa using he) = 34) :
    ∀ n (j : USize), e.toNat - j.toNat = n → j.toNat ≤ e.toNat →
      (∀ k (hk : k < b.data.toList.length), j.toNat ≤ k → k < e.toNat → isStrN b.data.toList[k].toNat = true) →
      ConLeche.Frontend.strClose b j = e := by
  intro n
  induction n with
  | zero =>
    intro j hn hj _
    have hje : j = e := USize.toNat_inj.mp (by omega)
    subst hje
    rw [ConLeche.Frontend.strClose, dite_eq_left ((hp.lt_iff j).mpr he)]
    simp only
    rw [uget_eq b j he ((hp.lt_iff j).mpr he), hq]; rfl
  | succ n ih =>
    intro j hn hj hpl
    have hjl : j.toNat < b.size := by omega
    have hjl' : j.toNat < b.data.toList.length := by simpa using hjl
    have hc := hpl j.toNat hjl' (Nat.le_refl _) (by omega)
    rw [ConLeche.Frontend.strClose, dite_eq_left ((hp.lt_iff j).mpr hjl)]
    simp only
    rw [uget_eq b j hjl ((hp.lt_iff j).mpr hjl)]
    generalize hx : b.data.toList[j.toNat] = x at hc
    simp only [isStrN, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    have n34 : (x == 34) = false := by
      rw [show (34 : UInt8) = UInt8.ofNat 34 from rfl, beq_ofNat x 34 (by decide)]; simp; omega
    have n92 : (x == 92) = false := by
      rw [show (92 : UInt8) = UInt8.ofNat 92 from rfl, beq_ofNat x 92 (by decide)]; simp; omega
    have n32 : ¬ x < 32 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
    simp only [n34, n92, Bool.false_eq_true, ↓reduceIte, n32]
    have hs := ConLeche.Frontend.usizeStep b j ((hp.lt_iff j).mpr hjl)
    exact ih (j + 1) (by rw [hs]; omega) (by rw [hs]; omega)
      (fun k hk h1 h2 => hpl k hk (by rw [hs] at h1; omega) h2)

theorem hasEscape_plain {b : ByteArray} (hp : Plat b) (e : USize) (he : e.toNat ≤ b.size) :
    ∀ n (j : USize), b.size - j.toNat = n →
      (∀ k (hk : k < b.data.toList.length), j.toNat ≤ k → k < e.toNat → isStrN b.data.toList[k].toNat = true) →
      ConLeche.Frontend.hasEscape b j e = false := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro j hn hpl
    rw [ConLeche.Frontend.hasEscape]
    split
    · rename_i h
      have hjl : j.toNat < b.size := (hp.lt_iff j).mp h
      split
      · rename_i hje
        have hje' : j.toNat < e.toNat := USize.lt_iff_toNat_lt.mp hje
        have hjl' : j.toNat < b.data.toList.length := by simpa using hjl
        have hc := hpl j.toNat hjl' (Nat.le_refl _) hje'
        rw [uget_eq b j hjl h]
        generalize hx : b.data.toList[j.toNat] = x at hc
        simp only [isStrN, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
        have n92 : (x == 92) = false := by
          rw [show (92 : UInt8) = UInt8.ofNat 92 from rfl, beq_ofNat x 92 (by decide)]; simp; omega
        simp only [n92, Bool.false_eq_true, ↓reduceIte]
        have hs := ConLeche.Frontend.usizeStep b j h
        exact ih (b.size - (j + 1).toNat) (by omega) (j + 1) rfl
          (fun k hk h1 h2 => hpl k hk (by rw [hs] at h1; omega) h2)
      · rfl
    · rfl

theorem mem_extract_of {b : ByteArray} {a e : Nat} {x : UInt8} (h : x ∈ (b.extract a e).data.toList) :
    ∃ k, ∃ hk : k < b.data.toList.length, a ≤ k ∧ k < e ∧ x = b.data.toList[k] := by
  rw [ByteArray.data_extract, Array.toList_extract, List.mem_iff_getElem] at h
  obtain ⟨k, hk, hx⟩ := h
  simp at hk hx
  refine ⟨a + k, by simp; omega, by omega, by omega, ?_⟩
  rw [← hx]; simp

/-- **con-leche's `scanString` on an escape-free body**: the opening quote at `i`, body bytes that
are no control byte, `"` or `\\`, valid UTF-8, the closing quote at `e`. -/
theorem scanString_str {b : ByteArray} (hp : Plat b) (i e : USize) (hi : i.toNat < b.size)
    (he : e.toNat < b.size) (hie : i.toNat + 1 ≤ e.toNat)
    (hq0 : b.data.toList[i.toNat]'(by simpa using hi) = 34)
    (hqe : b.data.toList[e.toNat]'(by simpa using he) = 34)
    (hpl : ∀ k (hk : k < b.data.toList.length), i.toNat + 1 ≤ k → k < e.toNat →
      isStrN b.data.toList[k].toNat = true)
    (hval : ByteArray.IsValidUTF8 (b.extract (i + 1).toNat e.toNat)) :
    ∃ s, ConLeche.Frontend.scanString b i = .ok s (e + 1) ∧
      s.toUTF8 = b.extract (i + 1).toNat e.toNat := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := ConLeche.Frontend.usizeStep b i ((hp.lt_iff i).mpr hi)
  have hclose := strClose_plain hp e he hqe _ (i + 1) rfl (by omega) (by rw [hi1]; exact hpl)
  have hesc := hasEscape_plain hp e (by omega) _ (i + 1) rfl (by rw [hi1]; exact hpl)
  refine ⟨String.fromUTF8 _ hval, ?_, rfl⟩
  rw [ConLeche.Frontend.scanString, byteAt_eq hp, List.getElem?_eq_getElem (by simpa using hi)]
  simp only [Option.getD_some, hq0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hclose, hesc]
  have hne : (e == 0) = false := by
    apply beq_eq_false_iff_ne.mpr; intro h; rw [h] at hie; simp at hie
  simp only [hne, Bool.false_eq_true, ↓reduceIte, String.fromUTF8?, dite_eq_left hval]

theorem extract_toList' (b : ByteArray) (a e : Nat) :
    (b.extract a e).data.toList = (b.data.toList.drop a).take (e - a) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- **con-leche's `scanString` on a walked body**: the opening quote at `i`, a walk from `i + 1` to
the closing quote at `e`; the string's bytes are the walk's decoding. -/
theorem scanString_walk {b : ByteArray} (hp : Plat b) (i e : USize) (hi : i.toNat < b.size)
    (he : e.toNat < b.size)
    (hq0 : b.data.toList[i.toNat]'(by simpa using hi) = 34)
    (hqe : b.data.toList[e.toNat]'(by simpa using he) = 34)
    {out : List UInt8} (hw : Walk b.data.toList (i.toNat + 1) e.toNat out) :
    ∃ s, ConLeche.Frontend.scanString b i = .ok s (e + 1) ∧ s.toUTF8.data.toList = out := by
  have hS := hp.size
  have hi1 : (i + 1).toNat = i.toNat + 1 := ConLeche.Frontend.usizeStep b i ((hp.lt_iff i).mpr hi)
  have hie := hw.le
  by_cases hl : out.length = e.toNat - (i.toNat + 1)
  · obtain ⟨hout, hseg⟩ := hw.plain hl
    obtain ⟨s, h1, h2⟩ := scanString_str hp i e hi he hie hq0 hqe (fun k hk h1 h2 => hseg.2 k hk h1 h2)
      (ValidL.isValid _ (by rw [extract_toList', hi1]; exact hseg.1))
    exact ⟨s, h1, by rw [h2, extract_toList', hi1, hout]⟩
  have hlt : out.length < e.toNat - (i.toNat + 1) := Nat.lt_of_le_of_ne hw.length hl
  obtain ⟨k, hk1, hk2, hk3⟩ := hw.backslash hlt
  have hkb : k < b.data.toList.length := by simp; omega
  have hiU : USize.ofNat (i.toNat + 1) = i + 1 := USize.toNat_inj.mp (by rw [uN_toNat hp (by omega), hi1])
  have heU : USize.ofNat e.toNat = e := USize.toNat_inj.mp (by rw [uN_toNat hp (by omega)])
  have hclose : ConLeche.Frontend.strClose b (i + 1) = e := by
    have := sc_walk hp hw he (by rw [hqe]; rfl)
    rwa [hiU, heU] at this
  have hesc : ConLeche.Frontend.hasEscape b (i + 1) e = true := by
    have := he_true hp k e.toNat hk2 (by omega) (by rw [getElem_of_bAtL hkb]; exact hk3) (k - (i.toNat + 1))
      (i.toNat + 1) rfl hk1
    rwa [hiU, heU] at this
  let body := b.extract (i + 1).toNat e.toNat
  have hbs : body.size = e.toNat - (i.toNat + 1) := by
    simp only [body, ByteArray.size_extract, hi1]; omega
  have hpB : Plat body := ⟨hp.bits, by omega, by have := hp.room; omega⟩
  have hBL : ∀ t (ht : t < body.size), (body.data.toList[t]'(by simpa using ht)).toNat =
      bAtL b.data.toList (i.toNat + 1 + t) := by
    intro t ht
    rw [bAtL_eq (by simp; omega)]
    congr 1
    simp only [body, extract_toList', hi1, List.getElem_take, List.getElem_drop]
  have hU := unesc_walk hpB b.data.toList (i.toNat + 1) e.toNat hbs hBL hw 0 (by omega) ByteArray.empty
  have hval : ByteArray.IsValidUTF8 (ByteArray.empty ++ out.toByteArray) := by
    apply ValidL.isValid
    have : (ByteArray.empty ++ out.toByteArray).data.toList = out := by
      simp [ByteArray.data_append, List.data_toByteArray]
    rw [this]; exact hw.valid
  refine ⟨String.fromUTF8 _ hval, ?_, by
    show (ByteArray.empty ++ out.toByteArray).data.toList = out
    simp [ByteArray.data_append, List.data_toByteArray]⟩
  rw [ConLeche.Frontend.scanString, byteAt_eq hp, List.getElem?_eq_getElem (by simpa using hi)]
  simp only [Option.getD_some, hq0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hclose, hesc]
  have hne : (e == 0) = false := by
    apply beq_eq_false_iff_ne.mpr; intro h; rw [h] at hie; simp at hie
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [show (0 : USize) = USize.ofNat 0 from rfl, hU, String.fromUTF8?, dite_eq_left hval]

theorem isStrN_of_plain {c : Nat} (h : isPlainN c = true) : isStrN c = true := by
  simp only [isPlainN, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isStrN, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

/-- **con-leche's `scanString` on a plain body**: the opening quote at `i`, plain bytes, the closing
quote at `e`. -/
theorem scanString_plain {b : ByteArray} (hp : Plat b) (i e : USize) (hi : i.toNat < b.size)
    (he : e.toNat < b.size) (hie : i.toNat + 1 ≤ e.toNat)
    (hq0 : b.data.toList[i.toNat]'(by simpa using hi) = 34)
    (hqe : b.data.toList[e.toNat]'(by simpa using he) = 34)
    (hpl : ∀ k (hk : k < b.data.toList.length), i.toNat + 1 ≤ k → k < e.toNat →
      isPlainN b.data.toList[k].toNat = true) :
    ∃ s, ConLeche.Frontend.scanString b i = .ok s (e + 1) ∧
      s.toUTF8 = b.extract (i + 1).toNat e.toNat := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := ConLeche.Frontend.usizeStep b i ((hp.lt_iff i).mpr hi)
  have hval : ByteArray.IsValidUTF8 (b.extract (i + 1).toNat e.toNat) := by
    apply ascii_valid
    intro x hx
    obtain ⟨k, hk, h1, h2, rfl⟩ := mem_extract_of hx
    have := hpl k hk (by omega) h2
    simp only [isPlainN, Bool.and_eq_true, decide_eq_true_eq] at this; omega
  exact scanString_str hp i e hi he hie hq0 hqe (fun k hk h1 h2 => isStrN_of_plain (hpl k hk h1 h2)) hval

/-- `c` is a plain string byte, as a 0/1 word. -/
def plainTest : ExpHOL 64 :=
  .op .and [.cmp .notLower (vv sC) (.const 32),
    .op .and [.cmp .lower (vv sC) (.const 127),
      .op .and [.cmp .notEqual (vv sC) (.const 34), .cmp .notEqual (vv sC) (.const 92)]]]

theorem plainTest_ok : TestOK isPlainN plainTest := by
  intro σ u c hc h
  have f34 : (BitVec.ofNat 64 c = 34#64) ↔ c = 34 := ofNat_inj c 34 (by omega) (by decide)
  have f92 : (BitVec.ofNat 64 c = 92#64) ↔ c = 92 := ofNat_inj c 92 (by omega) (by decide)
  have l32 : (BitVec.ofNat 64 c < 32#64) ↔ c < 32 := ofNat_lt_iff c 32 (by omega) (by decide)
  have l127 : (BitVec.ofNat 64 c < 127#64) ↔ c < 127 := ofNat_lt_iff c 127 (by omega) (by decide)
  simp only [plainTest, evalHOLExact, evalListHOLExact, vv, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  by_cases h34 : c = 34 <;> by_cases h92 : c = 92 <;> by_cases h32 : c < 32 <;> by_cases h127 : c < 127 <;>
    simp [h34, h92, h32, h127, f34, f92, l32, l127, isPlainN, bw, wordOpHOL, wordOp, valueIsWord,
      valueWord] <;> first | decide | omega | (rw [ite_eq_left (by omega)]; decide) | (rw [ite_eq_right (by omega)]; decide)

def fSkipPlain := ofString "skipPlain"

def SkipPlainCode {σ : Type} (t : PanSemStateFiniteExact 64 σ) : Prop :=
  t.code.lookup fSkipPlain = some ([(sB, .one), (sN, .one), (sI, .one)], skFun plainTest, .one)

/-- The string scanner's and the decoder's common body: the opening quote at `i`, the walk (`dLoop`)
from `i + 1`, the closing quote where it stops (anything else is rejected, `hang`), then `fin`. -/
def strCore (fin : ProgHOL 64) : ProgHOL 64 :=
  .seq (bAt sY (vv sI))
    (.ite (.cmp .equal (vv sY) (.const 34))
      (.seq (.assign .local sE2 (.op .add [vv sI, .const 1]))
        (.seq dLoop
          (.seq (bAt sY (vv sE2))
            (.ite (.cmp .equal (vv sY) (.const 34)) fin hang))))
      hang)

/-- The walk's locals, declared. -/
def strDecs (body : ProgHOL 64) : ProgHOL 64 :=
  .dec sY .one (kc 0) (.dec sE2 .one (kc 0) (.dec sG .one (kc 1) (.dec sC .one (kc 0)
    (.dec sU1 .one (kc 0) (.dec sU2 .one (kc 0) (.dec sU3 .one (kc 0) (.dec sU4 .one (kc 0)
    (.dec sU5 .one (kc 0) (.dec sUK .one (kc 0) (.dec sDl .one (kc 0) (.dec sDw .one (kc 0)
    (.dec sXv .one (kc 0) (.dec sOc .one (kc 0) (.dec sRb .one (kc 0) body))))))))))))))

/-- `scanString(b, n, i)`: the closing quote of the string at `i` (escapes decoded on the way,
`Scan/Esc.lean`); any string the walk does not accept is rejected (`hang`). -/
def ssFun : ProgHOL 64 := .dec sKk .one (kc 0) (strDecs (strCore (.return (vv sE2))))

def fDec := ofString "strDecode"

/-- `strDecode(b, n, i, kk)`: the decoded byte number `kk` of the string at `i`, or its decoded
length when `kk` is past the end. -/
def decFun : ProgHOL 64 :=
  strDecs (strCore (.ite (.cmp .lower (vv sKk) (vv sOc)) (.return (vv sRb)) (.return (vv sOc))))

def DecCode {σ : Type} (t : PanSemStateFiniteExact 64 σ) : Prop :=
  t.code.lookup fDec = some ([(sB, .one), (sN, .one), (sI, .one), (sKk, .one)], decFun, .one)

section
variable {σ : Type}

/-- The soundness form of a scanner spec: stop, or return a `w` with `P w` and the frame kept. -/
def RetP (t : PanSemStateFiniteExact 64 σ) (c : ProgHOL 64) (P : BitVec 64 → Prop) : Prop :=
  Stop (evaluateHOLFiniteState t c).1 ∨
    ∃ w, (evaluateHOLFiniteState t c).1 = some (.returned (.val (.word w))) ∧ P w ∧
      (evaluateHOLFiniteState t c).2.memory = t.memory ∧
      (evaluateHOLFiniteState t c).2.memaddrs = t.memaddrs ∧
      (evaluateHOLFiniteState t c).2.globals = t.globals ∧
      (evaluateHOLFiniteState t c).2.code = t.code ∧
      (evaluateHOLFiniteState t c).2.be = t.be

theorem retP_of_retSpec {t : PanSemStateFiniteExact 64 σ} {c : ProgHOL 64} {v : BitVec 64}
    {P : BitVec 64 → Prop} (h : RetSpec t c v) (hv : P v) : RetP t c P := by
  rcases h with hs | ⟨r1, r2, r3, r4, r5, r6⟩
  · exact Or.inl hs
  · exact Or.inr ⟨v, r1, hv, r2, r3, r4, r5, r6⟩

theorem retP_hang (t : PanSemStateFiniteExact 64 σ) (P : BitVec 64 → Prop) : RetP t hang P :=
  Or.inl (by exact hang_stop t)

theorem retP_seq {u u1 : PanSemStateFiniteExact 64 σ} {p q : ProgHOL 64} {P : BitVec 64 → Prop}
    (h : evaluateHOLFiniteState u p = (none, u1)) (hq : RetP u1 q P)
    (m : u1.memory = u.memory) (d : u1.memaddrs = u.memaddrs) (g : u1.globals = u.globals)
    (c : u1.code = u.code) (b : u1.be = u.be) : RetP u (.seq p q) P := by
  unfold RetP at hq ⊢
  rw [seq_normal _ h]
  rcases hq with hs | ⟨w, r1, hp, r2, r3, r4, r5, r6⟩
  · exact Or.inl hs
  · exact Or.inr ⟨w, r1, hp, r2.trans m, r3.trans d, r4.trans g, r5.trans c, r6.trans b⟩

theorem retP_ite {u : PanSemStateFiniteExact 64 σ} {e : ExpHOL 64} {p q : ProgHOL 64} {w : BitVec 64}
    {P : BitVec 64 → Prop}
    (he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) e =
      some (.val (.word w)))
    (hp : w ≠ 0 → RetP u p P) (hq : w = 0 → RetP u q P) : RetP u (.ite e p q) P := by
  unfold RetP at hp hq ⊢
  rw [ite_word u _ _ _ _ he]
  by_cases hw : w = 0
  · simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte]; exact hq hw
  · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte]; exact hp hw

theorem retP_dec {u : PanSemStateFiniteExact 64 σ} {x : MlS} {e : ExpHOL 64} {body : ProgHOL 64}
    {w : BitVec 64} {P : BitVec 64 → Prop}
    (he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) e =
      some (.val (.word w)))
    (h : RetP (setVarHOLFinite x (.val (.word w)) u) body P) : RetP u (.dec x .one e body) P := by
  unfold RetP at h ⊢
  rw [dec_word_eq u x e w body he]
  exact h

/-- Where the walk ended: the opening quote at `i0`, a walk from `i0 + 1` to the closing quote at
`e`, decoding to `out`. -/
def StrEnd (bs : List UInt8) (i0 e : Nat) (out : List UInt8) : Prop :=
  i0 < bs.length ∧ e < bs.length ∧ bs[i0]? = some 34 ∧ bs[e]? = some 34 ∧ Walk bs (i0 + 1) e out

theorem byteL_34 {bs : List UInt8} {p : Nat} (h : (byteL bs p).toNat = 34) : p < bs.length ∧ bs[p]? = some 34 := by
  by_cases hp : p < bs.length
  · refine ⟨hp, ?_⟩
    rw [List.getElem?_eq_getElem hp]; congr 1; apply UInt8.toNat_inj.mp
    simp [byteL, List.getElem?_eq_getElem hp] at h; simpa using h
  · simp [byteL, List.getElem?_eq_none (by omega : bs.length ≤ p)] at h

theorem strCore_spec (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (i0 kk : Nat)
    (hb : BytesAt t A bs) (hi0 : i0 ≤ bs.length) (hroom : bs.length + 8 < 2 ^ 64) (hk : kk < 2 ^ 64)
    (fin : ProgHOL 64) (P : BitVec 64 → Prop)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i0))))
    (lK : t.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk))))
    (hwd : ∀ x ∈ sY :: sE2 :: sG :: tokXs, ∃ w, t.locals.lookup x = some (.val (.word w)))
    (lo0 : t.locals.lookup sOc = some (.val (.word (BitVec.ofNat 64 0))))
    (lr0 : t.locals.lookup sRb = some (.val (.word (BitVec.ofNat 64 0))))
    (hfin : ∀ (u : PanSemStateFiniteExact 64 σ) (e r : Nat) (out : List UInt8),
      u.memory = t.memory → u.memaddrs = t.memaddrs → u.globals = t.globals → u.code = t.code → u.be = t.be →
      StrEnd bs i0 e out → u.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 e))) →
      u.locals.lookup sOc = some (.val (.word (BitVec.ofNat 64 out.length))) →
      u.locals.lookup sRb = some (.val (.word (BitVec.ofNat 64 r))) → r < 256 →
      (∀ (h : kk < out.length), r = (out[kk]'h).toNat) →
      u.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk))) → RetP u fin P) :
    RetP t (strCore fin) P := by
  have hL : bs.length < 2 ^ 64 := by omega
  obtain ⟨wy, ly⟩ := hwd sY (by decide)
  obtain ⟨we, le⟩ := hwd sE2 (by decide)
  unfold strCore
  have e1 := bAt_spec t A bs sY (vv sI) i0 hb (by omega) wy ly lb ln (eval_vv t sI _ li)
  refine retP_seq e1 ?_ rfl rfl rfl rfl rfl
  let t3 := setVarHOLFinite sY (.val (.word (BitVec.ofNat 64 (byteL bs i0).toNat))) t
  have hcmp := ConsLoop.eval_cmp_of t3 .equal (vv sY) (.const 34) (BitVec.ofNat 64 (byteL bs i0).toNat)
    (BitVec.ofNat 64 34) (eval_vv t3 sY _ (by lk [t3])) (by simp [evalHOLExact])
  rw [bw_eq _ _ (by have := UInt8.toNat_lt (byteL bs i0); omega) (by decide)] at hcmp
  refine retP_ite hcmp (fun hw => ?_) (fun _ => retP_hang _ _)
  have hq0 : (byteL bs i0).toNat = 34 := by
    cases hh : decide ((byteL bs i0).toNat = 34) <;> simp_all [bw]
  obtain ⟨hi, hq0'⟩ := byteL_34 hq0
  have ha := ConsLoop.assign_local t3 sE2 (.op .add [vv sI, .const 1]) (BitVec.ofNat 64 (i0 + 1)) we
    (by rw [eval_add_c t3 sI _ _ (by lk [t3]; exact li)]; congr 3; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add])
    (by lk [t3]; exact le)
  refine retP_seq ha ?_ rfl rfl rfl rfl rfl
  let t4 := setVarHOLFinite sE2 (.val (.word (BitVec.ofNat 64 (i0 + 1)))) t3
  have hI : DI t A bs (i0 + 1) kk t4 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, by lk [t4, t3]; exact lb, by lk [t4, t3]; exact ln, by lk [t4, t3]; exact lK, hk,
      fun x hx => ?_, by obtain ⟨w, h⟩ := hwd sG (by decide); exact ⟨w, by lk [t4, t3]; exact h⟩, ⟨_, by lk [t4, t3] <;> rfl⟩,
      ⟨i0 + 1, [], 0, Walk.nil _, by omega, by lk [t4], by lk [t4, t3]; exact lo0, by lk [t4, t3]; exact lr0,
        by decide, fun h => absurd h (by simp)⟩⟩
    obtain ⟨w, hw⟩ := hwd x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    have h12 : x ≠ sE2 ∧ x ≠ sY := by
      simp only [tokXs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨h1, h2⟩ := h12
    exact ⟨w, by lk [t4, t3]; exact hw⟩
  rcases dLoop_spec t A bs (i0 + 1) kk hroom hb t4 hI with hs | ⟨hn, hI'⟩
  · left; exact seq_stop t4 _ _ hs
  generalize hu : evaluateHOLFiniteState t4 dLoop = r at hn hI'
  obtain ⟨r1, u⟩ := r
  simp only at hn hI'
  subst hn
  obtain ⟨m1, d1, c1, g1, b1, lb1, ln1, lK1, -, -, -, ⟨wy1, ly1⟩, E, out, rb, hw, hE, le1, lo1, lr1, hrb, hrk⟩ := hI'
  refine retP_seq hu ?_ m1 d1 g1 c1 b1
  have e2 := bAt_spec u A bs sY (vv sE2) E (bytesAt_congr hb m1 d1 b1) (by omega) wy1 ly1 lb1 ln1
    (eval_vv u sE2 _ le1)
  refine retP_seq e2 ?_ rfl rfl rfl rfl rfl
  let u2 := setVarHOLFinite sY (.val (.word (BitVec.ofNat 64 (byteL bs E).toNat))) u
  have hcmp2 := ConsLoop.eval_cmp_of u2 .equal (vv sY) (.const 34) (BitVec.ofNat 64 (byteL bs E).toNat)
    (BitVec.ofNat 64 34) (eval_vv u2 sY _ (by lk [u2])) (by simp [evalHOLExact])
  rw [bw_eq _ _ (by have := UInt8.toNat_lt (byteL bs E); omega) (by decide)] at hcmp2
  refine retP_ite hcmp2 (fun hw2 => ?_) (fun _ => retP_hang _ _)
  have hqe : (byteL bs E).toNat = 34 := by
    cases hh : decide ((byteL bs E).toNat = 34) <;> simp_all [bw]
  obtain ⟨hEl, hqe'⟩ := byteL_34 hqe
  exact hfin u2 E rb out m1 d1 g1 c1 b1 ⟨hi, hEl, hq0', hqe', hw⟩ (by lk [u2]; exact le1) (by lk [u2]; exact lo1)
    (by lk [u2]; exact lr1) hrb hrk (by lk [u2]; exact lK1)

/-- The state after `strDecs`' declarations. -/
def declState (u : PanSemStateFiniteExact 64 σ) : PanSemStateFiniteExact 64 σ :=
  setVarHOLFinite sRb (.val (.word (BitVec.ofNat 64 0))) (setVarHOLFinite sOc (.val (.word (BitVec.ofNat 64 0)))
      (setVarHOLFinite sXv (.val (.word (BitVec.ofNat 64 0))) (setVarHOLFinite sDw (.val (.word (BitVec.ofNat 64 0)))
      (setVarHOLFinite sDl (.val (.word (BitVec.ofNat 64 0))) (setVarHOLFinite sUK (.val (.word (BitVec.ofNat 64 0)))
      (setVarHOLFinite sU5 (.val (.word (BitVec.ofNat 64 0))) (setVarHOLFinite sU4 (.val (.word (BitVec.ofNat 64 0)))
      (setVarHOLFinite sU3 (.val (.word (BitVec.ofNat 64 0))) (setVarHOLFinite sU2 (.val (.word (BitVec.ofNat 64 0)))
      (setVarHOLFinite sU1 (.val (.word (BitVec.ofNat 64 0))) (setVarHOLFinite sC (.val (.word (BitVec.ofNat 64 0)))
      (setVarHOLFinite sG (.val (.word (BitVec.ofNat 64 1))) (setVarHOLFinite sE2 (.val (.word (BitVec.ofNat 64 0)))
      (setVarHOLFinite sY (.val (.word (BitVec.ofNat 64 0))) u))))))))))))))

theorem decls_ok {body : ProgHOL 64} {u : PanSemStateFiniteExact 64 σ} {P : BitVec 64 → Prop}
    (h : RetP (declState u) body P) :
    RetP u (strDecs body) P := by
  unfold strDecs
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 1) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  exact h

theorem strCore_decl (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (i0 kk : Nat)
    (hb : BytesAt t A bs) (hi0 : i0 ≤ bs.length) (hroom : bs.length + 8 < 2 ^ 64) (hk : kk < 2 ^ 64)
    (fin : ProgHOL 64) (P : BitVec 64 → Prop)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i0))))
    (lK : t.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk))))
    (hfin : ∀ (u : PanSemStateFiniteExact 64 σ) (e r : Nat) (out : List UInt8),
      u.memory = t.memory → u.memaddrs = t.memaddrs → u.globals = t.globals → u.code = t.code → u.be = t.be →
      StrEnd bs i0 e out → u.locals.lookup sE2 = some (.val (.word (BitVec.ofNat 64 e))) →
      u.locals.lookup sOc = some (.val (.word (BitVec.ofNat 64 out.length))) →
      u.locals.lookup sRb = some (.val (.word (BitVec.ofNat 64 r))) → r < 256 →
      (∀ (h : kk < out.length), r = (out[kk]'h).toNat) →
      u.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk))) → RetP u fin P) :
    RetP t (strDecs (strCore fin)) P := by
  refine decls_ok ?_
  refine strCore_spec (declState t) A bs i0 kk (bytesAt_congr hb rfl rfl rfl) hi0 hroom hk fin P
    (by lk [declState]; exact lb) (by lk [declState]; exact ln)
    (by lk [declState]; exact li) (by lk [declState]; exact lK) (fun x hx => ?_) (by lk [declState]) (by lk [declState])
    (fun u e r out m d g c b => hfin u e r out m d g c b)
  simp only [tokXs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_, by lk [declState] <;> rfl⟩

theorem ssFun_spec (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (i0 : Nat)
    (hb : BytesAt t A bs) (hi0 : i0 ≤ bs.length) (hroom : bs.length + 8 < 2 ^ 64)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i0)))) :
    RetP t ssFun (fun w => ∃ e out, w = BitVec.ofNat 64 e ∧ StrEnd bs i0 e out) := by
  unfold ssFun
  refine retP_dec (w := BitVec.ofNat 64 0) (by simp [kc, evalHOLExact]) ?_
  refine strCore_decl (setVarHOLFinite sKk (.val (.word (BitVec.ofNat 64 0))) t) A bs i0 0
    (bytesAt_congr hb rfl rfl rfl) hi0 hroom (by decide) _ _ (by lk; exact lb)
    (by lk; exact ln) (by lk; exact li) (by lk) (fun u e r out _ _ _ _ _ hend le _ _ _ _ _ => ?_)
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := return_vv u sE2 _ le
  exact Or.inr ⟨_, r1, ⟨e, out, rfl, hend⟩, r2, r3, r4, r5, r6⟩

theorem decFun_spec (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (bs : List UInt8) (i0 kk : Nat)
    (hb : BytesAt t A bs) (hi0 : i0 ≤ bs.length) (hroom : bs.length + 8 < 2 ^ 64) (hk : kk < 2 ^ 64)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i0))))
    (lK : t.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk)))) :
    RetP t decFun (fun w => ∃ e out, StrEnd bs i0 e out ∧
      w = BitVec.ofNat 64 (if h : kk < out.length then (out[kk]'h).toNat else out.length)) := by
  unfold decFun
  refine strCore_decl t A bs i0 kk hb hi0 hroom hk _ _ lb ln li lK
    (fun u e r out _ _ _ _ _ hend le lo lr hr hrk lK' => ?_)
  have hol := hend.2.2.2.2.length
  have hel : e < bs.length := hend.2.1
  refine retP_ite (eval_lower u (vv sKk) (vv sOc) kk out.length hk (by omega) (eval_vv u sKk _ lK') (eval_vv u sOc _ lo))
    (fun hw => ?_) (fun hw => ?_)
  · have hlt : kk < out.length := by
      by_cases h : kk < out.length
      · exact h
      · simp [bw, h] at hw
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := return_vv u sRb _ lr
    exact Or.inr ⟨_, r1, ⟨e, out, hend, by rw [dif_pos hlt, ← hrk hlt]⟩, r2, r3, r4, r5, r6⟩
  · have hlt : ¬ kk < out.length := by intro h; simp [bw, h] at hw
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := return_vv u sOc _ lo
    exact Or.inr ⟨_, r1, ⟨e, out, hend, by rw [dif_neg hlt]⟩, r2, r3, r4, r5, r6⟩

theorem extract_toList (b : ByteArray) (a e : Nat) :
    (b.extract a e).data.toList = (b.data.toList.drop a).take (e - a) := extract_toList' b a e

theorem scanString_pos_lt {b : ByteArray} (hp : Plat b) {p e : USize} {x : String}
    (h : ConLeche.Frontend.scanString b p = .ok x e) : p.toNat < b.size := by
  rw [ConLeche.Frontend.scanString] at h
  split at h
  · simp at h
  · rename_i hb
    by_cases hl : p.toNat < b.size
    · exact hl
    · have : ConLeche.Frontend.byteAt b p = 0 := by
        rw [byteAt_eq hp p]; simp [List.getElem?_eq_none (by simp; omega : b.data.toList.length ≤ p.toNat)]
      rw [this] at hb; simp at hb

/-- From the list end of a walk to con-leche's `scanString`. -/
theorem strEnd_scan {b : ByteArray} (hp : Plat b) (i : USize) {e : Nat} {out : List UInt8}
    (hend : StrEnd b.data.toList i.toNat e out) :
    ∃ eU : USize, eU.toNat = e ∧ e < b.size ∧ i.toNat + 1 ≤ e ∧ ∃ s,
      ConLeche.Frontend.scanString b i = .ok s (eU + 1) ∧ s.toUTF8.data.toList = out := by
  obtain ⟨hi', he, hq0, hqe, hw⟩ := hend
  have heU : (USize.ofNat e).toNat = e := uN_toNat hp (by have := hp.size; simp at he; omega)
  have hi : i.toNat < b.size := by simpa using hi'
  have he' : (USize.ofNat e).toNat < b.size := by rw [heU]; simpa using he
  have hie := hw.le
  obtain ⟨s, h1, h2⟩ := scanString_walk hp i (USize.ofNat e) hi he'
    (by rw [List.getElem?_eq_getElem (by simpa using hi)] at hq0; exact Option.some.inj hq0)
    (by rw [List.getElem?_eq_getElem he] at hqe; simp only [heU]; exact Option.some.inj hqe)
    (by rw [heU]; exact hw)
  exact ⟨USize.ofNat e, heU, by simpa using he, hie, s, h1, h2⟩

/-- **The Pancake string scanner is sound for con-leche's `scanString`**: when it returns `e`, the
string at `i` is accepted by `scanString`, ending at `e`. -/
theorem ssFun_sound2 (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (b : ByteArray) (hp : Plat b)
    (hb : BytesAt t A b.data.toList) (i : USize) (hi0 : i.toNat ≤ b.size) (_hc : SkipPlainCode t)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat)))) :
    RetP t ssFun (fun w => ∃ e : USize, w = BitVec.ofNat 64 e.toNat ∧ e.toNat < b.size ∧
      i.toNat + 1 ≤ e.toNat ∧ ∃ s, ConLeche.Frontend.scanString b i = .ok s (e + 1)) := by
  have hroom : b.data.toList.length + 8 < 2 ^ 64 := by have := hp.room; simp; omega
  rcases ssFun_spec t A b.data.toList i.toNat hb (by simpa using hi0) hroom lb (by simpa using ln) li with
    hs | ⟨w, r1, ⟨e, out, rfl, hend⟩, r2⟩
  · exact Or.inl hs
  · obtain ⟨eU, heU, he, hie, s, h1, -⟩ := strEnd_scan hp i hend
    exact Or.inr ⟨_, r1, ⟨eU, by rw [heU], by rw [heU]; exact he, by rw [heU]; exact hie, s, h1⟩, r2⟩

theorem ssFun_sound (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (b : ByteArray) (hp : Plat b)
    (hb : BytesAt t A b.data.toList) (i : USize) (hi0 : i.toNat ≤ b.size) (hc : SkipPlainCode t)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat)))) :
    RetP t ssFun (fun w => ∃ e : USize, w = BitVec.ofNat 64 e.toNat ∧ e.toNat < b.size ∧ ∃ s,
      ConLeche.Frontend.scanString b i = .ok s (e + 1)) := by
  rcases ssFun_sound2 t A b hp hb i hi0 hc lb ln li with hs | ⟨w, r1, ⟨e, h1, h2, -, h4⟩, r2⟩
  · exact Or.inl hs
  · exact Or.inr ⟨w, r1, ⟨e, h1, h2, h4⟩, r2⟩

/-- **The decoder is sound for con-leche's `scanString`**: when it returns, the string at `i` is
accepted, and the word is its byte number `kk` (or its length, `kk` past the end); a string as long
as its body is its body. -/
theorem decFun_sound (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (b : ByteArray) (hp : Plat b)
    (hb : BytesAt t A b.data.toList) (i : USize) (hi0 : i.toNat ≤ b.size) (kk : Nat) (hk : kk < 2 ^ 64)
    (lb : t.locals.lookup sB = some (.val (.word A)))
    (ln : t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 b.size))))
    (li : t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i.toNat))))
    (lK : t.locals.lookup sKk = some (.val (.word (BitVec.ofNat 64 kk)))) :
    RetP t decFun (fun w => ∃ (e : USize) (s : String), ConLeche.Frontend.scanString b i = .ok s (e + 1) ∧
      e.toNat < b.size ∧ i.toNat + 1 ≤ e.toNat ∧
      w = BitVec.ofNat 64 (if h : kk < s.toUTF8.data.toList.length then (s.toUTF8.data.toList[kk]'h).toNat
        else s.toUTF8.data.toList.length) ∧
      (s.toUTF8.data.toList.length = e.toNat - (i.toNat + 1) →
        s.toUTF8.data.toList = (b.data.toList.drop (i.toNat + 1)).take (e.toNat - (i.toNat + 1))) ∧
      s.toUTF8.data.toList.length ≤ e.toNat - (i.toNat + 1)) := by
  have hroom : b.data.toList.length + 8 < 2 ^ 64 := by have := hp.room; simp; omega
  rcases decFun_spec t A b.data.toList i.toNat kk hb (by simpa using hi0) hroom hk lb (by simpa using ln) li lK with
    hs | ⟨w, r1, ⟨e, out, hend, rfl⟩, r2⟩
  · exact Or.inl hs
  · have hw := hend.2.2.2.2
    obtain ⟨eU, heU, he, hie, s, h1, h2⟩ := strEnd_scan hp i hend
    refine Or.inr ⟨_, r1, ⟨eU, s, h1, by rw [heU]; exact he, by rw [heU]; exact hie, ?_, fun hl => ?_, ?_⟩, r2⟩
    · simp only [h2]
    · rw [h2] at hl ⊢; rw [heU] at hl ⊢; exact (hw.plain hl).1
    · rw [h2, heU]; exact hw.length

/-- `x = f(a1, a2, a3)` at a callee specified in the soundness form. -/
theorem call3_retP (s : PanSemStateFiniteExact 64 σ) (x f x1 x2 x3 : MlS) (body : ProgHOL 64)
    (a1 a2 a3 : ExpHOL 64) (v1 v2 v3 w0 : BitVec 64) (P : BitVec 64 → Prop)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hcode : s.code.lookup f = some ([(x1, .one), (x2, .one), (x3, .one)], body, .one))
    (ha1 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a1 =
      some (.val (.word v1)))
    (ha2 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a2 =
      some (.val (.word v2)))
    (ha3 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) a3 =
      some (.val (.word v3)))
    (hx : s.locals.lookup x = some (.val (.word w0)))
    (hbody : ∀ callee : HolFiniteMapExact MlS (ValueHOL 64),
      callee.lookup x1 = some (.val (.word v1)) → callee.lookup x2 = some (.val (.word v2)) →
      callee.lookup x3 = some (.val (.word v3)) → RetP (callEntryStateHOLFinite s callee) body P) :
    Stop (evaluateHOLFiniteState s (.call (some (some (.local, x), none)) f [a1, a2, a3])).1 ∨
      ∃ w u, P w ∧ evaluateHOLFiniteState s (.call (some (some (.local, x), none)) f [a1, a2, a3]) = (none, u) ∧
        SetsLocal s x w u := by
  obtain ⟨callee, hlk, hx1, hx2, hx3⟩ := lookupCode3 s f x1 x2 x3 body v1 v2 v3 h12 h13 h23 hcode
  rcases hbody callee hx1 hx2 hx3 with hs | ⟨w, r1, hp, r2⟩
  · have := call_ret s x f [a1, a2, a3] _ body callee 0 w0
      (by simp [evalListHOLFinite, evalListHOLExact, ha1, ha2, ha3]) hlk (Or.inl hs) hx
    rcases this with h | ⟨u, hu, -⟩
    · exact Or.inl h
    · exfalso
      rw [evaluateHOLFiniteState_call] at hu
      simp only [evalListHOLFinite] at hu
      have hcl : s.clock ≠ 0 := by
        intro h0; simp [evalListHOLExact, ha1, ha2, ha3, hlk, h0] at hu
      generalize he : evaluateHOLFiniteState (callEntryStateHOLFinite s callee) body = r at hs
      obtain ⟨r1', r2'⟩ := r
      simp only at hs
      rcases hs with e | ⟨ev, e⟩ <;> subst e <;> simp [evalListHOLExact, ha1, ha2, ha3, hlk, hcl, he] at hu
  · rcases call_ret s x f [a1, a2, a3] _ body callee w w0
      (by simp [evalListHOLFinite, evalListHOLExact, ha1, ha2, ha3]) hlk (Or.inr ⟨r1, r2⟩) hx with h | ⟨u, hu, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, u, hp, hu, hs⟩

end

end ConPanqueque.Scan
