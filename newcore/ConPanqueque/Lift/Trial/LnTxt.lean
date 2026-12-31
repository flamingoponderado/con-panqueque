import ConLeche.Verify.Frontend.Lines
import ConLeche.Verify.Scan.Main

/-!
# Trial: the lines of an export, as texts

The record that con-leche's format schema gives to each of the fixed line shapes that the reader accepts (`lineRecord`), for any numbers in their places.
-/

namespace ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json

/-- A key or a word of plain characters. -/
def plain (c : Char) : Prop := 32 ≤ c.toNat ∧ c.toNat < 128 ∧ c ≠ '"' ∧ c ≠ '\\'

instance (c : Char) : Decidable (plain c) := by unfold plain; infer_instance

def ascii (cs : List Char) : List UInt8 := cs.map fun c => c.toNat.toUInt8

theorem utf8_plain {c : Char} (h : c.toNat < 128) : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  have : c.val.toNat ≤ 127 := by have : c.toNat = c.val.toNat := rfl; omega
  unfold String.utf8EncodeChar
  simp only [this, ↓reduceIte]; rfl

theorem chars_plain : ∀ {cs : List Char}, (∀ c ∈ cs, plain c) → StrChars (ascii cs) cs
  | [], _ => .nil
  | c :: cs, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h c (List.mem_cons_self ..)
    have := StrChar.unescaped (c := c) (by show (0x20 : UInt32) ≤ c.val; exact UInt32.le_iff_toNat_le.mpr h1) h3 h4
    rw [utf8_plain h2] at this
    exact .cons this (chars_plain fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- A plain string, with its quotes. -/
def quo (cs : List Char) : List UInt8 := 34 :: ascii cs ++ [34]

theorem quo_text {cs : List Char} (h : ∀ c ∈ cs, plain c) : StringText (quo cs) (String.ofList cs) := .mk (chars_plain h)

theorem ws0 : Ws [] := fun _ h => nomatch h

/-- A member without spaces. -/
theorem mem_txt {cs : List Char} {s : List UInt8} {v : Json} (h : ∀ c ∈ cs, plain c) (hv : ValueText s v) : MemberText (quo cs ++ 58 :: s) (String.ofList cs, v) := by
  have := MemberText.mk (quo_text h) ws0 ws0 hv
  simpa using this

theorem mems_one {s : List UInt8} {kv : String × Json} (h : MemberText s kv) : MembersText s [kv] := .one h

theorem mems_cons {s t : List UInt8} {kv : String × Json} {kvs : List (String × Json)} (h : MemberText s kv) (ht : MembersText t kvs) : MembersText (s ++ 44 :: t) (kv :: kvs) := by
  have := MembersText.cons h ws0 ws0 ht
  simpa using this

theorem obj_txt {s : List UInt8} {kvs : List (String × Json)} (h : MembersText s kvs) : ValueText (123 :: s ++ [125]) (.obj kvs) := by
  have := ValueText.obj ws0 h ws0
  simpa using this

theorem num_txt {s : List UInt8} {n : Nat} (h : IntText s n) : ValueText s (.num n) := .num (.nonneg h)

theorem str_txt {cs : List Char} (h : ∀ c ∈ cs, plain c) : ValueText (quo cs) (.str (String.ofList cs)) := .str (quo_text h)

theorem line_txt {s : List UInt8} {v : Json} {r : LineRec} (h : ValueText s v) (hd : decodeLine v = some r) : lineRecord s = some r :=
  (lineRecord_eq_some_iff s r).2 ⟨v, by have := TextBytes.mk ws0 h ws0; simpa using this, hd⟩

theorem nat?_num (n : Nat) : (Json.num (n : Int)).nat? = some n := by
  unfold Json.nat?; simp

/-- Numbers and their texts. -/
inductive Ints : List (List UInt8) → List Nat → Prop
  | nil : Ints [] []
  | cons {A : List UInt8} {a : Nat} {U : List (List UInt8)} {us : List Nat} : IntText A a → Ints U us → Ints (A :: U) (a :: us)

/-- The texts with commas between them. -/
def csv : List (List UInt8) → List UInt8
  | [] => []
  | [A] => A
  | A :: B :: U => A ++ 44 :: csv (B :: U)

theorem elems_txt : ∀ {U : List (List UInt8)} {us : List Nat}, Ints U us → U ≠ [] → ElementsText (csv U) (us.map fun u => .num (u : Nat))
  | [_], _, .cons h .nil, _ => .one (num_txt h)
  | _ :: _ :: _, _, .cons h (.cons h1 h2), _ => by
    have := ElementsText.cons (num_txt h) ws0 ws0 (elems_txt (.cons h1 h2) (by simp))
    simpa [csv] using this

theorem arr_txt {U : List (List UInt8)} {us : List Nat} (h : Ints U us) : ValueText (91 :: csv U ++ [93]) (.arr (us.map fun u => .num (u : Nat))) := by
  cases h with
  | nil => exact .emptyArr ws0
  | cons h1 h2 =>
    have := ValueText.arr ws0 (elems_txt (.cons h1 h2) (by simp)) ws0
    simpa using this

theorem natList?_nums (us : List Nat) : (Json.arr (us.map fun u => .num (u : Nat))).natList? = some us := by
  unfold Json.natList?
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only at ih
    simp [List.mapM_cons, nat?_num, ih]

theorem natPair?_two (a b : Nat) : (Json.arr ([a, b].map fun u => .num (u : Nat))).natPair? = some (a, b) := by
  unfold Json.natPair?; rw [natList?_nums]

theorem dig_char {c : UInt8} (h : IsDigit c) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := ⟨UInt8.le_iff_toNat_le.mp h.1, UInt8.le_iff_toNat_le.mp h.2⟩

theorem ofNat_small {n : Nat} (h : n < 128) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := .inl (by omega)
  unfold Char.ofNat; rw [dite_eq_left hv]; rfl

theorem dig_txt {D : List UInt8} (h : ∀ c ∈ D, IsDigit c) : StringText (34 :: D ++ [34]) (String.ofList (D.map fun c => Char.ofNat c.toNat)) := by
  have := quo_text (cs := D.map fun c => Char.ofNat c.toNat) (fun c hc => by
    obtain ⟨d, h1, rfl⟩ := List.mem_map.mp hc
    have := dig_char (h d h1)
    have e := ofNat_small (n := d.toNat) (by omega)
    refine ⟨by omega, by omega, fun q => ?_, fun q => ?_⟩
    · rw [q] at e; have : ('"' : Char).toNat = 34 := rfl; omega
    · rw [q] at e; have : ('\\' : Char).toNat = 92 := rfl; omega)
  refine cast (congrArg (StringText · _) ?_) this
  unfold quo ascii
  rw [List.map_map]
  refine congrArg (fun l => 34 :: l ++ [34]) ?_
  refine (List.map_congr_left fun d hd => ?_).trans (List.map_id D)
  have := dig_char (h d hd)
  show (Char.ofNat d.toNat).toNat.toUInt8 = d
  rw [ofNat_small (by omega)]; exact UInt8.ofNat_toNat

theorem natVal?_dig {D : List UInt8} (h0 : D ≠ []) (h : ∀ c ∈ D, IsDigit c) : (Json.str (String.ofList (D.map fun c => Char.ofNat c.toNat))).natVal? = some (digitsValue D) := by
  unfold Json.natVal? Spec.decimalValue?
  simp only [String.toList_ofList]
  have h1 : ∀ c ∈ D.map (fun c => Char.ofNat c.toNat), c.isDigit = true := fun c hc => by
    obtain ⟨d, h1, rfl⟩ := List.mem_map.mp hc
    have := dig_char (h d h1)
    have e := ofNat_small (n := d.toNat) (by omega)
    unfold Char.isDigit
    simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UInt32.le_iff_toNat_le.mpr (by show 48 ≤ (Char.ofNat d.toNat).toNat; omega), UInt32.le_iff_toNat_le.mpr (by show (Char.ofNat d.toNat).toNat ≤ 57; omega)⟩
  rw [ite_eq_left ⟨by simpa using h0, h1⟩]
  refine congrArg some ?_
  unfold digitsValue
  rw [List.foldl_map]
  have : ∀ (D : List UInt8) (z : Nat), (∀ c ∈ D, IsDigit c) → D.foldl (fun n c => 10 * n + ((Char.ofNat c.toNat).toNat - 48)) z = D.foldl (fun n d => 10 * n + (d.toNat - 0x30)) z := fun D => by
    induction D with
    | nil => exact fun _ _ => rfl
    | cons d D ih =>
      intro z hz
      have := dig_char (hz d (List.mem_cons_self ..))
      simp only [List.foldl_cons]
      rw [ofNat_small (by omega), ih _ fun c hc => hz c (List.mem_cons_of_mem _ hc)]
  exact this D 0 h

/-- Computes the record of a value. -/
macro "dec" h:(ppSpace colGt term)? : tactic => do
  let base ← `(tactic| simp [decodeLine, headerLine, nameLines, levelLines, exprLines, nameLine, levelLine, exprLine, indexedLine, decodeObject, readMembers, fieldOf, Field.of, Field.check, Field.opt, decodeApp, appFields, decodeLam, decodeForall, binderFields,
    decodeLet, letFields, decodeConst, constFields, decodeProj, projFields, decodeStrName, strNameFields, decodeNumName, numNameFields, nat?_num, Json.str?, Json.bool?, Json.binderInfo?, Spec.binderInfoOfString?, Json.byteArrayVal?, List.find?])
  match h with
  | none => pure base
  | some h => `(tactic| simp [($h), decodeLine, headerLine, nameLines, levelLines, exprLines, nameLine, levelLine, exprLine, indexedLine, decodeObject, readMembers, fieldOf, Field.of, Field.check, Field.opt, decodeConst, constFields, nat?_num, List.find?])

section
variable {A F I B N T K X V : List UInt8} {a f i b n t k x v : Nat}

/-- `{"app":{"arg":A,"fn":F},"ie":I}` -/
theorem rec_app (hA : IntText A a) (hF : IntText F f) (hI : IntText I i) :
    lineRecord ([123, 34, 97, 112, 112, 34, 58, 123, 34, 97, 114, 103, 34, 58] ++ A ++ [44, 34, 102, 110, 34, 58] ++ F ++ [125, 44, 34, 105, 101, 34, 58] ++ I ++ [125]) = some (.expr i (.app f a)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['a', 'p', 'p']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['a', 'r', 'g']) (by decide) (num_txt hA)) (mems_one (mem_txt (cs := ['f', 'n']) (by decide) (num_txt hF)))))) (mems_one (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)))))
  refine line_txt (v := .obj [("app", .obj [("arg", .num a), ("fn", .num f)]), ("ie", .num i)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"ie":I,"lam":{"binderInfo":"default","body":B,"name":N,"type":T}}` -/
theorem rec_lam_default (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 108, 97, 109, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 125]) = some (.expr i (.lam n .default t b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['l', 'a', 'm']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'i', 'n', 'd', 'e', 'r', 'I', 'n', 'f', 'o']) (by decide) (str_txt (cs := ['d', 'e', 'f', 'a', 'u', 'l', 't']) (by decide))) (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))))))
  refine line_txt (v := .obj [("ie", .num i), ("lam", .obj [("binderInfo", .str "default"), ("body", .num b), ("name", .num n), ("type", .num t)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"forallE":{"binderInfo":"default","body":B,"name":N,"type":T},"ie":I}` -/
theorem rec_pi_default (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hI : IntText I i) :
    lineRecord ([123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 100, 101, 102, 97, 117, 108, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 44, 34, 105, 101, 34, 58] ++ I ++ [125]) = some (.expr i (.forallE n .default t b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['f', 'o', 'r', 'a', 'l', 'l', 'E']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'i', 'n', 'd', 'e', 'r', 'I', 'n', 'f', 'o']) (by decide) (str_txt (cs := ['d', 'e', 'f', 'a', 'u', 'l', 't']) (by decide))) (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))) (mems_one (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)))))
  refine line_txt (v := .obj [("forallE", .obj [("binderInfo", .str "default"), ("body", .num b), ("name", .num n), ("type", .num t)]), ("ie", .num i)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"ie":I,"lam":{"binderInfo":"implicit","body":B,"name":N,"type":T}}` -/
theorem rec_lam_implicit (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 108, 97, 109, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 105, 109, 112, 108, 105, 99, 105, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 125]) = some (.expr i (.lam n .implicit t b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['l', 'a', 'm']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'i', 'n', 'd', 'e', 'r', 'I', 'n', 'f', 'o']) (by decide) (str_txt (cs := ['i', 'm', 'p', 'l', 'i', 'c', 'i', 't']) (by decide))) (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))))))
  refine line_txt (v := .obj [("ie", .num i), ("lam", .obj [("binderInfo", .str "implicit"), ("body", .num b), ("name", .num n), ("type", .num t)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"forallE":{"binderInfo":"implicit","body":B,"name":N,"type":T},"ie":I}` -/
theorem rec_pi_implicit (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hI : IntText I i) :
    lineRecord ([123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 105, 109, 112, 108, 105, 99, 105, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 44, 34, 105, 101, 34, 58] ++ I ++ [125]) = some (.expr i (.forallE n .implicit t b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['f', 'o', 'r', 'a', 'l', 'l', 'E']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'i', 'n', 'd', 'e', 'r', 'I', 'n', 'f', 'o']) (by decide) (str_txt (cs := ['i', 'm', 'p', 'l', 'i', 'c', 'i', 't']) (by decide))) (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))) (mems_one (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)))))
  refine line_txt (v := .obj [("forallE", .obj [("binderInfo", .str "implicit"), ("body", .num b), ("name", .num n), ("type", .num t)]), ("ie", .num i)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"ie":I,"lam":{"binderInfo":"strictImplicit","body":B,"name":N,"type":T}}` -/
theorem rec_lam_strictImplicit (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 108, 97, 109, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 115, 116, 114, 105, 99, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 125]) = some (.expr i (.lam n .strictImplicit t b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['l', 'a', 'm']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'i', 'n', 'd', 'e', 'r', 'I', 'n', 'f', 'o']) (by decide) (str_txt (cs := ['s', 't', 'r', 'i', 'c', 't', 'I', 'm', 'p', 'l', 'i', 'c', 'i', 't']) (by decide))) (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))))))
  refine line_txt (v := .obj [("ie", .num i), ("lam", .obj [("binderInfo", .str "strictImplicit"), ("body", .num b), ("name", .num n), ("type", .num t)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"forallE":{"binderInfo":"strictImplicit","body":B,"name":N,"type":T},"ie":I}` -/
theorem rec_pi_strictImplicit (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hI : IntText I i) :
    lineRecord ([123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 115, 116, 114, 105, 99, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 44, 34, 105, 101, 34, 58] ++ I ++ [125]) = some (.expr i (.forallE n .strictImplicit t b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['f', 'o', 'r', 'a', 'l', 'l', 'E']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'i', 'n', 'd', 'e', 'r', 'I', 'n', 'f', 'o']) (by decide) (str_txt (cs := ['s', 't', 'r', 'i', 'c', 't', 'I', 'm', 'p', 'l', 'i', 'c', 'i', 't']) (by decide))) (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))) (mems_one (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)))))
  refine line_txt (v := .obj [("forallE", .obj [("binderInfo", .str "strictImplicit"), ("body", .num b), ("name", .num n), ("type", .num t)]), ("ie", .num i)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"ie":I,"lam":{"binderInfo":"instImplicit","body":B,"name":N,"type":T}}` -/
theorem rec_lam_instImplicit (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 108, 97, 109, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 105, 110, 115, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 125]) = some (.expr i (.lam n .instImplicit t b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['l', 'a', 'm']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'i', 'n', 'd', 'e', 'r', 'I', 'n', 'f', 'o']) (by decide) (str_txt (cs := ['i', 'n', 's', 't', 'I', 'm', 'p', 'l', 'i', 'c', 'i', 't']) (by decide))) (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))))))
  refine line_txt (v := .obj [("ie", .num i), ("lam", .obj [("binderInfo", .str "instImplicit"), ("body", .num b), ("name", .num n), ("type", .num t)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"forallE":{"binderInfo":"instImplicit","body":B,"name":N,"type":T},"ie":I}` -/
theorem rec_pi_instImplicit (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hI : IntText I i) :
    lineRecord ([123, 34, 102, 111, 114, 97, 108, 108, 69, 34, 58, 123, 34, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111, 34, 58, 34, 105, 110, 115, 116, 73, 109, 112, 108, 105, 99, 105, 116, 34, 44, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 44, 34, 105, 101, 34, 58] ++ I ++ [125]) = some (.expr i (.forallE n .instImplicit t b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['f', 'o', 'r', 'a', 'l', 'l', 'E']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'i', 'n', 'd', 'e', 'r', 'I', 'n', 'f', 'o']) (by decide) (str_txt (cs := ['i', 'n', 's', 't', 'I', 'm', 'p', 'l', 'i', 'c', 'i', 't']) (by decide))) (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))) (mems_one (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)))))
  refine line_txt (v := .obj [("forallE", .obj [("binderInfo", .str "instImplicit"), ("body", .num b), ("name", .num n), ("type", .num t)]), ("ie", .num i)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"bvar":K,"ie":I}` -/
theorem rec_bvar (hK : IntText K k) (hI : IntText I i) :
    lineRecord ([123, 34, 98, 118, 97, 114, 34, 58] ++ K ++ [44, 34, 105, 101, 34, 58] ++ I ++ [125]) = some (.expr i (.bvar k)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['b', 'v', 'a', 'r']) (by decide) (num_txt hK)) (mems_one (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)))))
  refine line_txt (v := .obj [("bvar", .num k), ("ie", .num i)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"ie":I,"sort":K}` -/
theorem rec_sort (hK : IntText K k) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 115, 111, 114, 116, 34, 58] ++ K ++ [125]) = some (.expr i (.sort k)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['s', 'o', 'r', 't']) (by decide) (num_txt hK)))))
  refine line_txt (v := .obj [("ie", .num i), ("sort", .num k)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"ie":I,"letE":{"body":B,"name":N,"nondep":false,"type":T,"value":V}}` -/
theorem rec_let_false (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hV : IntText V v) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 108, 101, 116, 69, 34, 58, 123, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 110, 111, 110, 100, 101, 112, 34, 58, 102, 97, 108, 115, 101, 44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [44, 34, 118, 97, 108, 117, 101, 34, 58] ++ V ++ [125, 125]) = some (.expr i (.letE n t v b false)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['l', 'e', 't', 'E']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['n', 'o', 'n', 'd', 'e', 'p']) (by decide) .false) (mems_cons (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)) (mems_one (mem_txt (cs := ['v', 'a', 'l', 'u', 'e']) (by decide) (num_txt hV))))))))))))
  refine line_txt (v := .obj [("ie", .num i), ("letE", .obj [("body", .num b), ("name", .num n), ("nondep", .bool false), ("type", .num t), ("value", .num v)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"ie":I,"letE":{"body":B,"name":N,"nondep":true,"type":T,"value":V}}` -/
theorem rec_let_true (hB : IntText B b) (hN : IntText N n) (hT : IntText T t) (hV : IntText V v) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 108, 101, 116, 69, 34, 58, 123, 34, 98, 111, 100, 121, 34, 58] ++ B ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 110, 111, 110, 100, 101, 112, 34, 58, 116, 114, 117, 101, 44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [44, 34, 118, 97, 108, 117, 101, 34, 58] ++ V ++ [125, 125]) = some (.expr i (.letE n t v b true)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['l', 'e', 't', 'E']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['b', 'o', 'd', 'y']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['n', 'o', 'n', 'd', 'e', 'p']) (by decide) .true) (mems_cons (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)) (mems_one (mem_txt (cs := ['v', 'a', 'l', 'u', 'e']) (by decide) (num_txt hV))))))))))))
  refine line_txt (v := .obj [("ie", .num i), ("letE", .obj [("body", .num b), ("name", .num n), ("nondep", .bool true), ("type", .num t), ("value", .num v)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"ie":I,"proj":{"idx":K,"struct":X,"typeName":N}}` -/
theorem rec_proj (hK : IntText K k) (hX : IntText X x) (hN : IntText N n) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 112, 114, 111, 106, 34, 58, 123, 34, 105, 100, 120, 34, 58] ++ K ++ [44, 34, 115, 116, 114, 117, 99, 116, 34, 58] ++ X ++ [44, 34, 116, 121, 112, 101, 78, 97, 109, 101, 34, 58] ++ N ++ [125, 125]) = some (.expr i (.proj n k x)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['p', 'r', 'o', 'j']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['i', 'd', 'x']) (by decide) (num_txt hK)) (mems_cons (mem_txt (cs := ['s', 't', 'r', 'u', 'c', 't']) (by decide) (num_txt hX)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e', 'N', 'a', 'm', 'e']) (by decide) (num_txt hN))))))))))
  refine line_txt (v := .obj [("ie", .num i), ("proj", .obj [("idx", .num k), ("struct", .num x), ("typeName", .num n)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"const":{"name":N,"us":[..]},"ie":I}` -/
theorem rec_const (hN : IntText N n) {U : List (List UInt8)} {us : List Nat} (hU : Ints U us) (hI : IntText I i) :
    lineRecord ([123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 117, 115, 34, 58, 91] ++ csv U ++ [93, 125, 44, 34, 105, 101, 34, 58] ++ I ++ [125]) = some (.expr i (.const n us)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['c', 'o', 'n', 's', 't']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['u', 's']) (by decide) (arr_txt hU)))))) (mems_one (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)))))
  refine line_txt (v := .obj [("const", .obj [("name", .num n), ("us", .arr (us.map fun u => .num (u : Nat)))]), ("ie", .num i)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · have hj := natList?_nums us
    revert hj
    generalize (.arr (us.map fun u => .num (u : Nat)) : Json) = J
    intro hj
    dec hj

/-- `{"ie":I,"natVal":"digits"}` -/
theorem rec_nat {D : List UInt8} (hD : D ≠ []) (hd : ∀ c ∈ D, IsDigit c) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 110, 97, 116, 86, 97, 108, 34, 58, 34] ++ D ++ [34, 125]) = some (.expr i (.natVal (digitsValue D))) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['n', 'a', 't', 'V', 'a', 'l']) (by decide) (.str (dig_txt hd))))))
  refine line_txt (v := .obj [("ie", .num i), ("natVal", .str (String.ofList (D.map fun c => Char.ofNat c.toNat)))]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · have hj := natVal?_dig hD hd
    revert hj
    generalize (.str (String.ofList (D.map fun c => Char.ofNat c.toNat)) : Json) = J
    intro hj
    dec hj

/-- `{"ie":I,"strVal":S}` -/
theorem rec_str {Y : List UInt8} {y : String} (hY : StringText (34 :: Y ++ [34]) y) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 101, 34, 58] ++ I ++ [44, 34, 115, 116, 114, 86, 97, 108, 34, 58, 34] ++ Y ++ [34, 125]) = some (.expr i (.strVal y)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['s', 't', 'r', 'V', 'a', 'l']) (by decide) (.str hY)))))
  refine line_txt (v := .obj [("ie", .num i), ("strVal", .str y)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"byteArrayVal":S,"ie":I}` -/
theorem rec_bytes {Y : List UInt8} {y : String} {z : ByteArray} (hY : StringText (34 :: Y ++ [34]) y) (hz : Spec.hexValue? y = some z) (hI : IntText I i) :
    lineRecord ([123, 34, 98, 121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108, 34, 58, 34] ++ Y ++ [34, 44, 34, 105, 101, 34, 58] ++ I ++ [125]) = some (.expr i (.byteArrayVal z)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['b', 'y', 't', 'e', 'A', 'r', 'r', 'a', 'y', 'V', 'a', 'l']) (by decide) (.str hY)) (mems_one (mem_txt (cs := ['i', 'e']) (by decide) (num_txt hI)))))
  refine line_txt (v := .obj [("byteArrayVal", .str y), ("ie", .num i)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · have hj := (show (Json.str y).byteArrayVal? = some z from hz)
    revert hj
    generalize (.str y : Json) = J
    intro hj
    dec hj

/-- `{"il":I,"succ":A}` -/
theorem rec_succ (hA : IntText A a) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 108, 34, 58] ++ I ++ [44, 34, 115, 117, 99, 99, 34, 58] ++ A ++ [125]) = some (.level i (.succ a)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'l']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['s', 'u', 'c', 'c']) (by decide) (num_txt hA)))))
  refine line_txt (v := .obj [("il", .num i), ("succ", .num a)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"il":I,"param":N}` -/
theorem rec_param (hN : IntText N n) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 108, 34, 58] ++ I ++ [44, 34, 112, 97, 114, 97, 109, 34, 58] ++ N ++ [125]) = some (.level i (.param n)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'l']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['p', 'a', 'r', 'a', 'm']) (by decide) (num_txt hN)))))
  refine line_txt (v := .obj [("il", .num i), ("param", .num n)]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"il":I,"max":[A,B]}` -/
theorem rec_max (hA : IntText A a) (hB : IntText B b) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 108, 34, 58] ++ I ++ [44, 34, 109, 97, 120, 34, 58, 91] ++ A ++ [44] ++ B ++ [93, 125]) = some (.level i (.max a b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'l']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['m', 'a', 'x']) (by decide) (arr_txt (.cons hA (.cons hB .nil)))))))
  refine line_txt (v := .obj [("il", .num i), ("max", .arr ([a, b].map fun u => .num (u : Nat)))]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii, csv]
  · have hj := natPair?_two a b
    revert hj
    generalize (.arr ([a, b].map fun u => .num (u : Nat)) : Json) = J
    intro hj
    dec hj

/-- `{"il":I,"imax":[A,B]}` -/
theorem rec_imax (hA : IntText A a) (hB : IntText B b) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 108, 34, 58] ++ I ++ [44, 34, 105, 109, 97, 120, 34, 58, 91] ++ A ++ [44] ++ B ++ [93, 125]) = some (.level i (.imax a b)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'l']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['i', 'm', 'a', 'x']) (by decide) (arr_txt (.cons hA (.cons hB .nil)))))))
  refine line_txt (v := .obj [("il", .num i), ("imax", .arr ([a, b].map fun u => .num (u : Nat)))]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii, csv]
  · have hj := natPair?_two a b
    revert hj
    generalize (.arr ([a, b].map fun u => .num (u : Nat)) : Json) = J
    intro hj
    dec hj

/-- `{"in":I,"str":{"pre":P,"str":S}}` -/
theorem rec_nstr (hA : IntText A a) {Y : List UInt8} {y : String} (hY : StringText (34 :: Y ++ [34]) y) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 110, 34, 58] ++ I ++ [44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58] ++ A ++ [44, 34, 115, 116, 114, 34, 58, 34] ++ Y ++ [34, 125, 125]) = some (.name i (.str a y)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'n']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['s', 't', 'r']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['p', 'r', 'e']) (by decide) (num_txt hA)) (mems_one (mem_txt (cs := ['s', 't', 'r']) (by decide) (.str hY)))))))))
  refine line_txt (v := .obj [("in", .num i), ("str", .obj [("pre", .num a), ("str", .str y)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

/-- `{"in":I,"num":{"i":N,"pre":P}}` -/
theorem rec_nnum (hA : IntText A a) (hN : IntText N n) (hI : IntText I i) :
    lineRecord ([123, 34, 105, 110, 34, 58] ++ I ++ [44, 34, 110, 117, 109, 34, 58, 123, 34, 105, 34, 58] ++ N ++ [44, 34, 112, 114, 101, 34, 58] ++ A ++ [125, 125]) = some (.name i (.num a n)) := by
  have h := (obj_txt (mems_cons (mem_txt (cs := ['i', 'n']) (by decide) (num_txt hI)) (mems_one (mem_txt (cs := ['n', 'u', 'm']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['i']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['p', 'r', 'e']) (by decide) (num_txt hA)))))))))
  refine line_txt (v := .obj [("in", .num i), ("num", .obj [("i", .num n), ("pre", .num a)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · dec

end
end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.rec_app
#print axioms ConPanqueque.Lift.Txt.rec_lam_default
#print axioms ConPanqueque.Lift.Txt.rec_pi_default
#print axioms ConPanqueque.Lift.Txt.rec_lam_implicit
#print axioms ConPanqueque.Lift.Txt.rec_pi_implicit
#print axioms ConPanqueque.Lift.Txt.rec_lam_strictImplicit
#print axioms ConPanqueque.Lift.Txt.rec_pi_strictImplicit
#print axioms ConPanqueque.Lift.Txt.rec_lam_instImplicit
#print axioms ConPanqueque.Lift.Txt.rec_pi_instImplicit
#print axioms ConPanqueque.Lift.Txt.rec_bvar
#print axioms ConPanqueque.Lift.Txt.rec_sort
#print axioms ConPanqueque.Lift.Txt.rec_let_false
#print axioms ConPanqueque.Lift.Txt.rec_let_true
#print axioms ConPanqueque.Lift.Txt.rec_proj
#print axioms ConPanqueque.Lift.Txt.rec_const
#print axioms ConPanqueque.Lift.Txt.rec_nat
#print axioms ConPanqueque.Lift.Txt.rec_str
#print axioms ConPanqueque.Lift.Txt.rec_bytes
#print axioms ConPanqueque.Lift.Txt.rec_succ
#print axioms ConPanqueque.Lift.Txt.rec_param
#print axioms ConPanqueque.Lift.Txt.rec_max
#print axioms ConPanqueque.Lift.Txt.rec_imax
#print axioms ConPanqueque.Lift.Txt.rec_nstr
#print axioms ConPanqueque.Lift.Txt.rec_nnum
