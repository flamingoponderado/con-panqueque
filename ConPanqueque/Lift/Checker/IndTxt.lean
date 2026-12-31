import ConPanqueque.Lift.Checker.LnDec

/-!
# the line of an inductive block, as a text

Each member of the block is a text with a record that con-leche's schema decodes from it (`DecT`); a list of them is one (`decs_txt`); **`rec_ind`** is the line.  The members' lemmas are written by a script.
-/

namespace ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json

/-- The text `t` is a value that `dec` decodes to `c`. -/
def DecT {α : Type} (dec : Json → Option α) (t : List UInt8) (c : α) : Prop := ∃ j, ValueText t j ∧ dec j = some c

/-- Texts and what they decode to. -/
inductive Decs {α : Type} (dec : Json → Option α) : List (List UInt8) → List α → Prop
  | nil : Decs dec [] []
  | cons {t : List UInt8} {c : α} {U : List (List UInt8)} {cs : List α} : DecT dec t c → Decs dec U cs → Decs dec (t :: U) (c :: cs)

theorem Decs.snoc {α : Type} {dec : Json → Option α} {t : List UInt8} {c : α} (h : DecT dec t c) : ∀ {U : List (List UInt8)} {cs : List α}, Decs dec U cs → Decs dec (U ++ [t]) (cs ++ [c])
  | _, _, .nil => .cons h .nil
  | _, _, .cons a b => .cons a (b.snoc h)

theorem Decs.len {α : Type} {dec : Json → Option α} : ∀ {U : List (List UInt8)} {cs : List α}, Decs dec U cs → U.length = cs.length
  | _, _, .nil => rfl
  | _, _, .cons _ b => congrArg (· + 1) b.len

theorem decs_elems {α : Type} {dec : Json → Option α} : ∀ {U : List (List UInt8)} {cs : List α}, Decs dec U cs → U ≠ [] → ∃ js, ElementsText (csv U) js ∧ js.mapM dec = some cs
  | [_], _, .cons ⟨j, h1, h2⟩ .nil, _ => ⟨[j], .one h1, by simp [h2]⟩
  | _ :: _ :: _, _, .cons ⟨j, h1, h2⟩ (.cons h3 h4), _ => by
    obtain ⟨js, e1, e2⟩ := decs_elems (.cons h3 h4) (by simp)
    refine ⟨j :: js, ?_, by simp [h2, e2]⟩
    have := ElementsText.cons h1 ws0 ws0 e1
    simpa [csv] using this

/-- **A list of members.** -/
theorem decs_txt {α : Type} {dec : Json → Option α} {U : List (List UInt8)} {cs : List α} (h : Decs dec U cs) : DecT (decodeList dec) (91 :: csv U ++ [93]) cs := by
  cases h with
  | nil => exact ⟨_, .emptyArr ws0, rfl⟩
  | cons h1 h2 =>
    obtain ⟨js, e1, e2⟩ := decs_elems (.cons h1 h2) (by simp)
    refine ⟨.arr js, ?_, e2⟩
    have := ValueText.arr ws0 e1 ws0
    simpa using this

/-- An optional member before the others: its text ends with the comma. -/
def preT (k : List UInt8) : Option (List UInt8) → List UInt8
  | none => []
  | some v => k ++ v ++ [44]

/-- An optional member after others: its text begins with the comma. -/
def posT (k : List UInt8) : Option Bool → List UInt8
  | none => []
  | some b => k ++ boolT b

/-- An optional number and its text. -/
inductive OInt : Option (List UInt8) → Option Nat → Prop
  | none : OInt none none
  | some {K : List UInt8} {k : Nat} : IntText K k → OInt (some K) (some k)

/-- Computes the record of a member of an inductive block. -/
macro "imem" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [$hs,*, decodeObject, readMembers, fieldOf, Field.of, Field.check, Field.opt, decodeRule, ruleFields, decodeIndCtor, indCtorFields, decodeIndRec, indRecFields, decodeIndType, indTypeFields,
  nat?_num, Json.bool?, List.find?])

section
variable {A B N T I J K L E V : List UInt8} {a b n t i j k l e v : Nat} {U P W : List (List UInt8)} {us ps ws : List Nat}

/-- `{"ctor":C,"nfields":F,"rhs":E}` -/
theorem rule_txt (hA : IntText A a) (hB : IntText B b) (hE : IntText E e) : DecT decodeRule ([123, 34, 99, 116, 111, 114, 34, 58] ++ A ++ [44, 34, 110, 102, 105, 101, 108, 100, 115, 34, 58] ++ B ++ [44, 34, 114, 104, 115, 34, 58] ++ E ++ [125]) ⟨a, b, e⟩ := by
  refine ⟨.obj [("ctor", .num a), ("nfields", .num b), ("rhs", .num e)], ?_, by imem [id]⟩
  refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_cons (mem_txt (cs := ['c', 't', 'o', 'r']) (by decide) (num_txt hA)) (mems_cons (mem_txt (cs := ['n', 'f', 'i', 'e', 'l', 'd', 's']) (by decide) (num_txt hB)) (mems_one (mem_txt (cs := ['r', 'h', 's']) (by decide) (num_txt hE))))))
  simp [quo, ascii]

/-- A constructor's record. -/
theorem ctor_txt {oc oi : Option (List UInt8)} {ci iw : Option Nat} (hc : OInt oc ci) (hi : OInt oi iw) (x : Bool) (hP : Ints P ps) (hN : IntText N n) (hB : IntText B b) (hE : IntText E e) (hT : IntText T t) :
    DecT decodeIndCtor ([123] ++ preT [34, 99, 105, 100, 120, 34, 58] oc ++ preT [34, 105, 110, 100, 117, 99, 116, 34, 58] oi ++ [34, 105, 115, 85, 110, 115, 97, 102, 101, 34, 58] ++ boolT x ++ [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58] ++ arrT P ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 110, 117, 109, 70, 105, 101, 108, 100, 115, 34, 58] ++ B ++ [44, 34, 110, 117, 109, 80, 97, 114, 97, 109, 115, 34, 58] ++ E ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125]) ⟨⟨n, ps, t⟩, x, b, e, ci, iw⟩ := by
  cases hc with
  | none =>
    cases hi with
    | none =>
      refine ⟨.obj [("isUnsafe", .bool x), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("numFields", .num b), ("numParams", .num e), ("type", .num t)], ?_, ?_⟩
      · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_cons (mem_txt (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) (by decide) (bool_txt x)) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'F', 'i', 'e', 'l', 'd', 's']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (num_txt hE)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))))
        simp [quo, ascii, preT]
      · clear hP
        have hj0 := natList?_nums ps
        revert hj0
        generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = Jhj0
        intro hj0
        imem [hj0]
    | some hL =>
      rename_i L l
      refine ⟨.obj [("induct", .num l), ("isUnsafe", .bool x), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("numFields", .num b), ("numParams", .num e), ("type", .num t)], ?_, ?_⟩
      · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_cons (mem_txt (cs := ['i', 'n', 'd', 'u', 'c', 't']) (by decide) (num_txt hL)) (mems_cons (mem_txt (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) (by decide) (bool_txt x)) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'F', 'i', 'e', 'l', 'd', 's']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (num_txt hE)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT))))))))))
        simp [quo, ascii, preT]
      · clear hP
        have hj0 := natList?_nums ps
        revert hj0
        generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = Jhj0
        intro hj0
        imem [hj0]
  | some hK =>
    rename_i K k
    cases hi with
    | none =>
      refine ⟨.obj [("cidx", .num k), ("isUnsafe", .bool x), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("numFields", .num b), ("numParams", .num e), ("type", .num t)], ?_, ?_⟩
      · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_cons (mem_txt (cs := ['c', 'i', 'd', 'x']) (by decide) (num_txt hK)) (mems_cons (mem_txt (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) (by decide) (bool_txt x)) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'F', 'i', 'e', 'l', 'd', 's']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (num_txt hE)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT))))))))))
        simp [quo, ascii, preT]
      · clear hP
        have hj0 := natList?_nums ps
        revert hj0
        generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = Jhj0
        intro hj0
        imem [hj0]
    | some hL =>
      rename_i L l
      refine ⟨.obj [("cidx", .num k), ("induct", .num l), ("isUnsafe", .bool x), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("numFields", .num b), ("numParams", .num e), ("type", .num t)], ?_, ?_⟩
      · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_cons (mem_txt (cs := ['c', 'i', 'd', 'x']) (by decide) (num_txt hK)) (mems_cons (mem_txt (cs := ['i', 'n', 'd', 'u', 'c', 't']) (by decide) (num_txt hL)) (mems_cons (mem_txt (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) (by decide) (bool_txt x)) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'F', 'i', 'e', 'l', 'd', 's']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (num_txt hE)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)))))))))))
        simp [quo, ascii, preT]
      · clear hP
        have hj0 := natList?_nums ps
        revert hj0
        generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = Jhj0
        intro hj0
        imem [hj0]

set_option maxHeartbeats 0 in
/-- A recursor's record. -/
theorem recr_txt {RU : List (List UInt8)} {rs : List RuleRec} (hU : Ints U us) (x y : Bool) (hP : Ints P ps) (hN : IntText N n) (hA : IntText A a) (hB : IntText B b) (hI : IntText I i) (hE : IntText E e) (hR : Decs decodeRule RU rs) (hT : IntText T t) :
    DecT decodeIndRec ([123, 34, 97, 108, 108, 34, 58] ++ arrT U ++ [44, 34, 105, 115, 85, 110, 115, 97, 102, 101, 34, 58] ++ boolT x ++ [44, 34, 107, 34, 58] ++ boolT y ++ [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58] ++ arrT P ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 110, 117, 109, 73, 110, 100, 105, 99, 101, 115, 34, 58] ++ A ++ [44, 34, 110, 117, 109, 77, 105, 110, 111, 114, 115, 34, 58] ++ B ++ [44, 34, 110, 117, 109, 77, 111, 116, 105, 118, 101, 115, 34, 58] ++ I ++ [44, 34, 110, 117, 109, 80, 97, 114, 97, 109, 115, 34, 58] ++ E ++ [44, 34, 114, 117, 108, 101, 115, 34, 58] ++ arrT RU ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125])
      ⟨⟨n, ps, t⟩, x, y, a, b, i, e, rs, us⟩ := by
  obtain ⟨jr, hr, er⟩ := decs_txt hR
  refine ⟨.obj [("all", .arr (us.map fun u => .num (u : Nat))), ("isUnsafe", .bool x), ("k", .bool y), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("numIndices", .num a), ("numMinors", .num b), ("numMotives", .num i), ("numParams", .num e), ("rules", jr), ("type", .num t)], ?_, ?_⟩
  · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_cons (mem_txt (cs := ['a', 'l', 'l']) (by decide) (arr_txt hU)) (mems_cons (mem_txt (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) (by decide) (bool_txt x)) (mems_cons (mem_txt (cs := ['k']) (by decide) (bool_txt y)) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'I', 'n', 'd', 'i', 'c', 'e', 's']) (by decide) (num_txt hA)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'M', 'i', 'n', 'o', 'r', 's']) (by decide) (num_txt hB)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'M', 'o', 't', 'i', 'v', 'e', 's']) (by decide) (num_txt hI)) (mems_cons (mem_txt (cs := ['n', 'u', 'm', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (num_txt hE)) (mems_cons (mem_txt (cs := ['r', 'u', 'l', 'e', 's']) (by decide) (hr)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT))))))))))))))
    simp [quo, ascii]
  · clear hU hP hr
    have hj0 := natList?_nums us
    revert hj0
    generalize (.arr (us.map fun u => .num (u : Nat)) : Json) = Jhj0
    intro hj0
    have hj1 := natList?_nums ps
    revert hj1
    generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = Jhj1
    intro hj1
    simp [hj0, hj1, er, decodeObject, readMembers, fieldOf, Field.of, Field.check, Field.opt, decodeIndRec, indRecFields, nat?_num, Json.bool?, List.find?]

/-- A flag as a member, if it is there. -/
def flJ (k : String) : Option Bool → List (String × Json)
  | none => []
  | some b => [(k, .bool b)]

/-- The members' texts, each after a comma. -/
inductive Tail : List UInt8 → List (String × Json) → Prop
  | nil : Tail [] []
  | cons {s t : List UInt8} {kv : String × Json} {kvs : List (String × Json)} : MemberText s kv → Tail t kvs → Tail (44 :: s ++ t) (kv :: kvs)

theorem Tail.mems : ∀ {t : List UInt8} {kvs : List (String × Json)}, Tail t kvs → ∀ {s : List UInt8} {kv : String × Json}, MemberText s kv → MembersText (s ++ t) (kv :: kvs)
  | _, _, .nil, _, _, h => by rw [List.append_nil]; exact .one h
  | _, _, .cons a b, s, _, h => by
    have := mems_cons h (b.mems a)
    simpa using this

theorem Tail.flag {k : String} {cs : List Char} (hk : String.ofList cs = k) (hc : ∀ c ∈ cs, plain c) (o : Option Bool) {t : List UInt8} {kvs : List (String × Json)} (h : Tail t kvs) : Tail (posT (44 :: quo cs ++ [58]) o ++ t) (flJ k o ++ kvs) := by
  subst hk
  cases o with
  | none => exact h
  | some b =>
    have := Tail.cons (mem_txt hc (bool_txt b)) h
    simpa [posT, flJ] using this

theorem Tail.mem {k : String} {cs : List Char} (hk : String.ofList cs = k) (hc : ∀ c ∈ cs, plain c) {s : List UInt8} {v : Json} (hv : ValueText s v) {t : List UInt8} {kvs : List (String × Json)} (h : Tail t kvs) : Tail (44 :: quo cs ++ [58] ++ s ++ t) ((k, v) :: kvs) := by
  subst hk
  have := Tail.cons (mem_txt hc hv) h
  simpa using this

/-- An object whose first member is `k`. -/
theorem Tail.obj {k : String} {cs : List Char} (hk : String.ofList cs = k) (hc : ∀ c ∈ cs, plain c) {s : List UInt8} {v : Json} (hv : ValueText s v) {t : List UInt8} {kvs : List (String × Json)} (h : Tail t kvs) : ValueText (123 :: (quo cs ++ [58] ++ s ++ t) ++ [125]) (.obj ((k, v) :: kvs)) := by
  subst hk
  have := obj_txt (h.mems (mem_txt hc hv))
  simpa using this

theorem flJ_keys (k : String) (o : Option Bool) : (flJ k o).map (·.1) = if o.isSome then [k] else [] := by cases o <;> rfl

theorem type_keys (b3 b4 b2 b0 b1 br : Bool) :
    let keys := "all" :: "ctors" :: ((if b3 then ["hasEta"] else []) ++ ((if b4 then ["hasLargeElim"] else []) ++ ((if b2 then ["hasProjections"] else []) ++ ((if b0 then ["isImpredicative"] else []) ++ ((if b1 then ["isK"] else []) ++ ("isRec" :: ((if br then ["isReflexive"] else []) ++
      ["isUnsafe", "levelParams", "name", "numIndices", "numNested", "numParams", "type"])))))))
    keys.Nodup ∧ ∀ f ∈ indTypeFields, f.optional = false → f.key ∈ keys := by
  revert b3 b4 b2 b0 b1 br; decide +kernel

section
variable (st : IndTypeRec) (v : Json) (kvs : List (String × Json)) (o : Option Bool) (b : Bool)
theorem rdT_all : readMembers indTypeFields st (("all", v) :: kvs) = (v.natList?).bind fun a => readMembers indTypeFields { st with all := a } kvs := by
  show (((v.natList?).map _) >>= _) = _; cases v.natList? <;> rfl
theorem rdT_ctors : readMembers indTypeFields st (("ctors", v) :: kvs) = (v.natList?).bind fun a => readMembers indTypeFields { st with ctors := a } kvs := by
  show (((v.natList?).map _) >>= _) = _; cases v.natList? <;> rfl
theorem rdT_levelParams : readMembers indTypeFields st (("levelParams", v) :: kvs) = (v.natList?).bind fun a => readMembers indTypeFields { st with cv.levelParams := a } kvs := by
  show (((v.natList?).map _) >>= _) = _; cases v.natList? <;> rfl
theorem rdT_name : readMembers indTypeFields st (("name", v) :: kvs) = (v.nat?).bind fun a => readMembers indTypeFields { st with cv.name := a } kvs := by
  show (((v.nat?).map _) >>= _) = _; cases v.nat? <;> rfl
theorem rdT_numIndices : readMembers indTypeFields st (("numIndices", v) :: kvs) = (v.nat?).bind fun a => readMembers indTypeFields { st with numIndices := a } kvs := by
  show (((v.nat?).map _) >>= _) = _; cases v.nat? <;> rfl
theorem rdT_numNested : readMembers indTypeFields st (("numNested", v) :: kvs) = (v.nat?).bind fun a => readMembers indTypeFields { st with numNested := a } kvs := by
  show (((v.nat?).map _) >>= _) = _; cases v.nat? <;> rfl
theorem rdT_numParams : readMembers indTypeFields st (("numParams", v) :: kvs) = (v.nat?).bind fun a => readMembers indTypeFields { st with numParams := a } kvs := by
  show (((v.nat?).map _) >>= _) = _; cases v.nat? <;> rfl
theorem rdT_type : readMembers indTypeFields st (("type", v) :: kvs) = (v.nat?).bind fun a => readMembers indTypeFields { st with cv.type := a } kvs := by
  show (((v.nat?).map _) >>= _) = _; cases v.nat? <;> rfl
theorem rdT_isRec : readMembers indTypeFields st (("isRec", .bool b) :: kvs) = (some b).bind fun a => readMembers indTypeFields { st with isRec := a } kvs := rfl
theorem rdT_isUnsafe : readMembers indTypeFields st (("isUnsafe", .bool b) :: kvs) = (some b).bind fun a => readMembers indTypeFields { st with isUnsafe := a } kvs := rfl
theorem rdT_hasEta : readMembers indTypeFields st (flJ "hasEta" o ++ kvs) = readMembers indTypeFields (match o with | none => st | some b => { st with hasEta := some b }) kvs := by cases o <;> rfl
theorem rdT_hasLargeElim : readMembers indTypeFields st (flJ "hasLargeElim" o ++ kvs) = readMembers indTypeFields (match o with | none => st | some b => { st with hasLargeElim := some b }) kvs := by cases o <;> rfl
theorem rdT_hasProjections : readMembers indTypeFields st (flJ "hasProjections" o ++ kvs) = readMembers indTypeFields (match o with | none => st | some b => { st with hasProjections := some b }) kvs := by cases o <;> rfl
theorem rdT_isImpredicative : readMembers indTypeFields st (flJ "isImpredicative" o ++ kvs) = readMembers indTypeFields (match o with | none => st | some b => { st with isImpredicative := some b }) kvs := by cases o <;> rfl
theorem rdT_isK : readMembers indTypeFields st (flJ "isK" o ++ kvs) = readMembers indTypeFields (match o with | none => st | some b => { st with isK := some b }) kvs := by cases o <;> rfl
theorem rdT_isReflexive : readMembers indTypeFields st (flJ "isReflexive" o ++ kvs) = readMembers indTypeFields st kvs := by cases o <;> rfl
end

theorem _root_.ConLeche.Json.ValueText.eqT {s t : List UInt8} {j : Json} (h : ValueText s j) (e : s = t) : ValueText t j := e ▸ h

set_option maxHeartbeats 1000000 in
/-- A type's record. -/
theorem type_txt (hU : Ints U us) (hW : Ints W ws) (f0 f1 f2 f3 f4 rf : Option Bool) (x z : Bool) (hP : Ints P ps) (hN : IntText N n) (hA : IntText A a) (hB : IntText B b) (hE : IntText E e) (hT : IntText T t) :
    DecT decodeIndType ([123, 34, 97, 108, 108, 34, 58] ++ arrT U ++ [44, 34, 99, 116, 111, 114, 115, 34, 58] ++ arrT W ++ posT [44, 34, 104, 97, 115, 69, 116, 97, 34, 58] f3 ++ posT [44, 34, 104, 97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109, 34, 58] f4 ++ posT [44, 34, 104, 97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115, 34, 58] f2 ++ posT [44, 34, 105, 115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101, 34, 58] f0 ++ posT [44, 34, 105, 115, 75, 34, 58] f1 ++ [44, 34, 105, 115, 82, 101, 99, 34, 58] ++ boolT z ++ posT [44, 34, 105, 115, 82, 101, 102, 108, 101, 120, 105, 118, 101, 34, 58] rf ++
      [44, 34, 105, 115, 85, 110, 115, 97, 102, 101, 34, 58] ++ boolT x ++ [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58] ++ arrT P ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 110, 117, 109, 73, 110, 100, 105, 99, 101, 115, 34, 58] ++ A ++ [44, 34, 110, 117, 109, 78, 101, 115, 116, 101, 100, 34, 58] ++ B ++ [44, 34, 110, 117, 109, 80, 97, 114, 97, 109, 115, 34, 58] ++ E ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125])
      ⟨⟨n, ps, t⟩, ws, z, x, a, b, e, us, f0, f1, f2, f3, f4⟩ := by
  refine ⟨.obj (("all", .arr (us.map fun u => .num (u : Nat))) :: ("ctors", .arr (ws.map fun u => .num (u : Nat))) :: (flJ "hasEta" f3 ++ (flJ "hasLargeElim" f4 ++ (flJ "hasProjections" f2 ++ (flJ "isImpredicative" f0 ++ (flJ "isK" f1 ++ (("isRec", .bool z) :: (flJ "isReflexive" rf ++
    [("isUnsafe", .bool x), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("numIndices", .num a), ("numNested", .num b), ("numParams", .num e), ("type", .num t)])))))))), ?_, ?_⟩
  · have hv := Tail.obj (k := "all") (cs := ['a', 'l', 'l']) rfl (by decide) (arr_txt hU) (Tail.mem (k := "ctors") (cs := ['c', 't', 'o', 'r', 's']) rfl (by decide) (arr_txt hW) (Tail.flag (k := "hasEta") (cs := ['h', 'a', 's', 'E', 't', 'a']) rfl (by decide) f3 (Tail.flag (k := "hasLargeElim") (cs := ['h', 'a', 's', 'L', 'a', 'r', 'g', 'e', 'E', 'l', 'i', 'm']) rfl (by decide) f4 (Tail.flag (k := "hasProjections") (cs := ['h', 'a', 's', 'P', 'r', 'o', 'j', 'e', 'c', 't', 'i', 'o', 'n', 's']) rfl (by decide) f2 (Tail.flag (k := "isImpredicative") (cs := ['i', 's', 'I', 'm', 'p', 'r', 'e', 'd', 'i', 'c', 'a', 't', 'i', 'v', 'e']) rfl (by decide) f0 (Tail.flag (k := "isK") (cs := ['i', 's', 'K']) rfl (by decide) f1 (Tail.mem (k := "isRec") (cs := ['i', 's', 'R', 'e', 'c']) rfl (by decide) (bool_txt z) (Tail.flag (k := "isReflexive") (cs := ['i', 's', 'R', 'e', 'f', 'l', 'e', 'x', 'i', 'v', 'e']) rfl (by decide) rf (Tail.mem (k := "isUnsafe") (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) rfl (by decide) (bool_txt x) (Tail.mem (k := "levelParams") (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) rfl (by decide) (arr_txt hP) (Tail.mem (k := "name") (cs := ['n', 'a', 'm', 'e']) rfl (by decide) (num_txt hN) (Tail.mem (k := "numIndices") (cs := ['n', 'u', 'm', 'I', 'n', 'd', 'i', 'c', 'e', 's']) rfl (by decide) (num_txt hA) (Tail.mem (k := "numNested") (cs := ['n', 'u', 'm', 'N', 'e', 's', 't', 'e', 'd']) rfl (by decide) (num_txt hB) (Tail.mem (k := "numParams") (cs := ['n', 'u', 'm', 'P', 'a', 'r', 'a', 'm', 's']) rfl (by decide) (num_txt hE) (Tail.mem (k := "type") (cs := ['t', 'y', 'p', 'e']) rfl (by decide) (num_txt hT) (.nil))))))))))))))))
    refine hv.eqT ?_
    simp [quo, ascii]
  · clear hU hP hW
    have hj0 := natList?_nums us
    revert hj0
    generalize (.arr (us.map fun u => .num (u : Nat)) : Json) = Jhj0
    intro hj0
    have hj1 := natList?_nums ps
    revert hj1
    generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = Jhj1
    intro hj1
    have hj2 := natList?_nums ws
    revert hj2
    generalize (.arr (ws.map fun u => .num (u : Nat)) : Json) = Jhj2
    intro hj2
    unfold decodeIndType decodeObject
    dsimp only
    have hk := type_keys f3.isSome f4.isSome f2.isSome f0.isSome f1.isSome rf.isSome
    rw [if_pos (by
      simp only [List.map_cons, List.map_append, flJ_keys, List.map_nil]; exact hk)]
    rw [rdT_all, hj0, Option.bind_some, rdT_ctors, hj2, Option.bind_some, rdT_hasEta, rdT_hasLargeElim, rdT_hasProjections, rdT_isImpredicative, rdT_isK, rdT_isRec, Option.bind_some, rdT_isReflexive, rdT_isUnsafe, Option.bind_some, rdT_levelParams, hj1, Option.bind_some,
      rdT_name, nat?_num, Option.bind_some, rdT_numIndices, nat?_num, Option.bind_some, rdT_numNested, nat?_num, Option.bind_some, rdT_numParams, nat?_num, Option.bind_some, rdT_type, nat?_num, Option.bind_some]
    cases f3 <;> cases f4 <;> cases f2 <;> cases f0 <;> cases f1 <;> rfl

/-- The optional first member `"all":[..],` of a block. -/
def allT : Option (List (List UInt8)) → List UInt8
  | none => []
  | some U => [34, 97, 108, 108, 34, 58] ++ arrT U ++ [44]

/-- The optional member `isUnsafe":B,"` of a block, from the first letter of its key to the quote of the next one. -/
def unsT : Option Bool → List UInt8
  | none => []
  | some b => [105, 115, 85, 110, 115, 97, 102, 101, 34, 58] ++ boolT b ++ [44, 34]

/-- **The line of an inductive block.** -/
theorem rec_ind {CT RT TT : List (List UInt8)} {cts : List IndCtorRec} {rcs : List IndRecRec} {tys : List IndTypeRec} {oa : Option (List (List UInt8))} {ob : Option Bool} (hU : ∀ U, oa = some U → ∃ us, Ints U us)
    (hc : Decs decodeIndCtor CT cts) (hr : Decs decodeIndRec RT rcs) (ht : Decs decodeIndType TT tys) :
    lineRecord ([123, 34, 105, 110, 100, 117, 99, 116, 105, 118, 101, 34, 58, 123] ++ allT oa ++ [34, 99, 116, 111, 114, 115, 34, 58] ++ arrT CT ++ [44, 34] ++ unsT ob ++ [114, 101, 99, 115, 34, 58] ++ arrT RT ++ [44, 34, 116, 121, 112, 101, 115, 34, 58] ++ arrT TT ++ [125, 125]) = some (.decl (.ind tys cts rcs)) := by
  obtain ⟨jc, c1, c2⟩ := decs_txt hc
  obtain ⟨jr, r1, r2⟩ := decs_txt hr
  obtain ⟨jt, t1, t2⟩ := decs_txt ht
  cases oa with
  | none =>
    rcases ob with _ | b
    · refine line_txt (v := .obj [("inductive", .obj [("ctors", jc), ("recs", jr), ("types", jt)])]) ?_ ?_
      · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_one (mem_txt (cs := ['i', 'n', 'd', 'u', 'c', 't', 'i', 'v', 'e']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['c', 't', 'o', 'r', 's']) (by decide) c1) (mems_cons (mem_txt (cs := ['r', 'e', 'c', 's']) (by decide) r1) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e', 's']) (by decide) t1) )))))))
        simp [quo, ascii, allT, unsT]
      · decl [c2, r2, t2, decodeInductive, indFields]
    · refine line_txt (v := .obj [("inductive", .obj [("ctors", jc), ("isUnsafe", .bool b), ("recs", jr), ("types", jt)])]) ?_ ?_
      · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_one (mem_txt (cs := ['i', 'n', 'd', 'u', 'c', 't', 'i', 'v', 'e']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['c', 't', 'o', 'r', 's']) (by decide) c1) (mems_cons (mem_txt (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) (by decide) (bool_txt b)) (mems_cons (mem_txt (cs := ['r', 'e', 'c', 's']) (by decide) r1) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e', 's']) (by decide) t1) ))))))))
        simp [quo, ascii, allT, unsT]
      · decl [c2, r2, t2, decodeInductive, indFields]
  | some U =>
    obtain ⟨us, hU⟩ := hU U rfl
    rcases ob with _ | b
    · refine line_txt (v := .obj [("inductive", .obj [("all", .arr (us.map fun u => .num (u : Nat))), ("ctors", jc), ("recs", jr), ("types", jt)])]) ?_ ?_
      · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_one (mem_txt (cs := ['i', 'n', 'd', 'u', 'c', 't', 'i', 'v', 'e']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['a', 'l', 'l']) (by decide) (arr_txt hU)) (mems_cons (mem_txt (cs := ['c', 't', 'o', 'r', 's']) (by decide) c1) (mems_cons (mem_txt (cs := ['r', 'e', 'c', 's']) (by decide) r1) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e', 's']) (by decide) t1) ))))))))
        simp [quo, ascii, allT, unsT]
      · have hj0 := natList?_nums us
        revert hj0
        generalize (.arr (us.map fun u => .num (u : Nat)) : Json) = J0
        intro hj0
        decl [hj0, c2, r2, t2, decodeInductive, indFields]
    · refine line_txt (v := .obj [("inductive", .obj [("all", .arr (us.map fun u => .num (u : Nat))), ("ctors", jc), ("isUnsafe", .bool b), ("recs", jr), ("types", jt)])]) ?_ ?_
      · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_one (mem_txt (cs := ['i', 'n', 'd', 'u', 'c', 't', 'i', 'v', 'e']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['a', 'l', 'l']) (by decide) (arr_txt hU)) (mems_cons (mem_txt (cs := ['c', 't', 'o', 'r', 's']) (by decide) c1) (mems_cons (mem_txt (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) (by decide) (bool_txt b)) (mems_cons (mem_txt (cs := ['r', 'e', 'c', 's']) (by decide) r1) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e', 's']) (by decide) t1) )))))))))
        simp [quo, ascii, allT, unsT]
      · have hj0 := natList?_nums us
        revert hj0
        generalize (.arr (us.map fun u => .num (u : Nat)) : Json) = J0
        intro hj0
        decl [hj0, c2, r2, t2, decodeInductive, indFields]
end
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.rule_txt
#print axioms ConPanqueque.Lift.Txt.ctor_txt
#print axioms ConPanqueque.Lift.Txt.recr_txt
#print axioms ConPanqueque.Lift.Txt.type_txt
#print axioms ConPanqueque.Lift.Txt.rec_ind
