import ConPanqueque.Lift.Trial.LnTxt

/-!
# Trial: the declaration lines, as texts

The record that con-leche's format schema gives to the axiom, theorem, definition, opaque and quotient lines.  Written by a script.
-/

namespace ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json

/-- The text of a truth value. -/
abbrev boolT (b : Bool) : List UInt8 := if b then [116, 114, 117, 101] else [102, 97, 108, 115, 101]

theorem bool_txt (b : Bool) : ValueText (boolT b) (.bool b) := by cases b; exact .false; exact .true

/-- The text of a list of numbers. -/
abbrev arrT (U : List (List UInt8)) : List UInt8 := 91 :: csv U ++ [93]

/-- Computes the record of a declaration's value. -/
macro "decl" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [$hs,*, decodeLine, headerLine, nameLines, levelLines, exprLines, declLines, nameLine, levelLine, exprLine, declLine, indexedLine, decodeObject, readMembers, fieldOf, Field.of, Field.check, Field.opt,
  decodeAxiom, axiomFields, decodeDef, defFields, decodeThm, thmFields, decodeOpaque, opaqueFields, decodeQuot, quotFields, cvFields, allField, valueField, isUnsafeField, nat?_num, Json.str?, Json.bool?, List.find?])

section
variable {N T V : List UInt8} {a n t v : Nat} {U P : List (List UInt8)} {us ps : List Nat}

/-- `{"thm":{"all":[..],"levelParams":[..],"name":N,"type":T,"value":V}}` -/
theorem rec_thm (hU : Ints U us) (hP : Ints P ps) (hN : IntText N n) (hT : IntText T t) (hV : IntText V v) :
    lineRecord ([123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58] ++ arrT U ++ [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58] ++ arrT P ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [44, 34, 118, 97, 108, 117, 101, 34, 58] ++ V ++ [125, 125]) = some (.decl (.thm ⟨n, ps, t⟩ v)) := by
  have h := (obj_txt (mems_one (mem_txt (cs := ['t', 'h', 'm']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['a', 'l', 'l']) (by decide) (arr_txt hU)) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)) (mems_one (mem_txt (cs := ['v', 'a', 'l', 'u', 'e']) (by decide) (num_txt hV)))))))))))
  refine line_txt (v := .obj [("thm", .obj [("all", .arr (us.map fun u => .num (u : Nat))), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("type", .num t), ("value", .num v)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · clear h
    have hj0 := natList?_nums us
    revert hj0
    generalize (.arr (us.map fun u => .num (u : Nat)) : Json) = J0
    intro hj0
    have hj1 := natList?_nums ps
    revert hj1
    generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = J1
    intro hj1
    decl [hj0, hj1]

/-- `{"axiom":{"isUnsafe":B,"levelParams":[..],"name":N,"type":T}}` -/
theorem rec_ax (b : Bool) (hP : Ints P ps) (hN : IntText N n) (hT : IntText T t) :
    lineRecord ([123, 34, 97, 120, 105, 111, 109, 34, 58, 123, 34, 105, 115, 85, 110, 115, 97, 102, 101, 34, 58] ++ boolT b ++ [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58] ++ arrT P ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 125]) = some (.decl (.ax ⟨n, ps, t⟩ b)) := by
  have h := (obj_txt (mems_one (mem_txt (cs := ['a', 'x', 'i', 'o', 'm']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) (by decide) (bool_txt b)) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT))))))))))
  refine line_txt (v := .obj [("axiom", .obj [("isUnsafe", .bool b), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("type", .num t)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · clear h
    have hj0 := natList?_nums ps
    revert hj0
    generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = J0
    intro hj0
    decl [hj0]

/-- `{"opaque":{"all":[..],"isUnsafe":B,"levelParams":[..],"name":N,"type":T,"value":V}}` -/
theorem rec_opaque (hU : Ints U us) (b : Bool) (hP : Ints P ps) (hN : IntText N n) (hT : IntText T t) (hV : IntText V v) :
    lineRecord ([123, 34, 111, 112, 97, 113, 117, 101, 34, 58, 123, 34, 97, 108, 108, 34, 58] ++ arrT U ++ [44, 34, 105, 115, 85, 110, 115, 97, 102, 101, 34, 58] ++ boolT b ++ [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58] ++ arrT P ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [44, 34, 118, 97, 108, 117, 101, 34, 58] ++ V ++ [125, 125]) = some (.decl (.opaq ⟨n, ps, t⟩ v b)) := by
  have h := (obj_txt (mems_one (mem_txt (cs := ['o', 'p', 'a', 'q', 'u', 'e']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['a', 'l', 'l']) (by decide) (arr_txt hU)) (mems_cons (mem_txt (cs := ['i', 's', 'U', 'n', 's', 'a', 'f', 'e']) (by decide) (bool_txt b)) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)) (mems_one (mem_txt (cs := ['v', 'a', 'l', 'u', 'e']) (by decide) (num_txt hV))))))))))))
  refine line_txt (v := .obj [("opaque", .obj [("all", .arr (us.map fun u => .num (u : Nat))), ("isUnsafe", .bool b), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("type", .num t), ("value", .num v)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · clear h
    have hj0 := natList?_nums us
    revert hj0
    generalize (.arr (us.map fun u => .num (u : Nat)) : Json) = J0
    intro hj0
    have hj1 := natList?_nums ps
    revert hj1
    generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = J1
    intro hj1
    decl [hj0, hj1]

/-- `{"quot":{"kind":S,"levelParams":[..],"name":N,"type":T}}` -/
theorem rec_quot {K : List UInt8} {y : String} (hK : ValueText K (.str y)) (hP : Ints P ps) (hN : IntText N n) (hT : IntText T t) :
    lineRecord ([123, 34, 113, 117, 111, 116, 34, 58, 123, 34, 107, 105, 110, 100, 34, 58] ++ K ++ [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58] ++ arrT P ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [125, 125]) = some (.decl (.quot ⟨n, ps, t⟩ y)) := by
  have h := (obj_txt (mems_one (mem_txt (cs := ['q', 'u', 'o', 't']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['k', 'i', 'n', 'd']) (by decide) hK) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_one (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT))))))))))
  refine line_txt (v := .obj [("quot", .obj [("kind", .str y), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("type", .num t)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · clear h
    have hj0 := natList?_nums ps
    revert hj0
    generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = J0
    intro hj0
    decl [hj0]

/-- `{"def":{"all":[..],"hints":H,"levelParams":[..],"name":N,"safety":S,"type":T,"value":V}}` -/
theorem rec_def (hU : Ints U us) {H : List UInt8} {jh : Json} {h : HintsRec} (hH : ValueText H jh) (eh : jh.hints? = some h) (hP : Ints P ps) (hN : IntText N n) {K : List UInt8} {y : String} (hK : ValueText K (.str y)) (hT : IntText T t) (hV : IntText V v) :
    lineRecord ([123, 34, 100, 101, 102, 34, 58, 123, 34, 97, 108, 108, 34, 58] ++ arrT U ++ [44, 34, 104, 105, 110, 116, 115, 34, 58] ++ H ++ [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58] ++ arrT P ++ [44, 34, 110, 97, 109, 101, 34, 58] ++ N ++ [44, 34, 115, 97, 102, 101, 116, 121, 34, 58] ++ K ++ [44, 34, 116, 121, 112, 101, 34, 58] ++ T ++ [44, 34, 118, 97, 108, 117, 101, 34, 58] ++ V ++ [125, 125]) = some (.decl (.defn ⟨n, ps, t⟩ v h y)) := by
  have h := (obj_txt (mems_one (mem_txt (cs := ['d', 'e', 'f']) (by decide) (obj_txt (mems_cons (mem_txt (cs := ['a', 'l', 'l']) (by decide) (arr_txt hU)) (mems_cons (mem_txt (cs := ['h', 'i', 'n', 't', 's']) (by decide) hH) (mems_cons (mem_txt (cs := ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']) (by decide) (arr_txt hP)) (mems_cons (mem_txt (cs := ['n', 'a', 'm', 'e']) (by decide) (num_txt hN)) (mems_cons (mem_txt (cs := ['s', 'a', 'f', 'e', 't', 'y']) (by decide) hK) (mems_cons (mem_txt (cs := ['t', 'y', 'p', 'e']) (by decide) (num_txt hT)) (mems_one (mem_txt (cs := ['v', 'a', 'l', 'u', 'e']) (by decide) (num_txt hV)))))))))))))
  refine line_txt (v := .obj [("def", .obj [("all", .arr (us.map fun u => .num (u : Nat))), ("hints", jh), ("levelParams", .arr (ps.map fun u => .num (u : Nat))), ("name", .num n), ("safety", .str y), ("type", .num t), ("value", .num v)])]) ?_ ?_
  · refine cast (congrArg (ValueText · _) ?_) h
    simp [quo, ascii]
  · clear h
    have hj0 := natList?_nums us
    revert hj0
    generalize (.arr (us.map fun u => .num (u : Nat)) : Json) = J0
    intro hj0
    have hj1 := natList?_nums ps
    revert hj1
    generalize (.arr (ps.map fun u => .num (u : Nat)) : Json) = J1
    intro hj1
    decl [hj0, hj1, eh]

/-- The texts of the hints. -/
theorem hint_abbrev : ∃ jh : Json, ValueText [34, 97, 98, 98, 114, 101, 118, 34] jh ∧ jh.hints? = some .«abbrev» := ⟨_, str_txt (cs := ['a', 'b', 'b', 'r', 'e', 'v']) (by decide), by rfl⟩
theorem hint_opaque : ∃ jh : Json, ValueText [34, 111, 112, 97, 113, 117, 101, 34] jh ∧ jh.hints? = some .«opaque» := ⟨_, str_txt (cs := ['o', 'p', 'a', 'q', 'u', 'e']) (by decide), by rfl⟩
theorem hint_regular {A : List UInt8} {a : Nat} (hA : IntText A a) : ∃ jh : Json, ValueText ([123, 34, 114, 101, 103, 117, 108, 97, 114, 34, 58] ++ A ++ [125]) jh ∧ jh.hints? = some (.regular a) := by
  refine ⟨.obj [("regular", .num a)], ?_, ?_⟩
  · refine cast (congrArg (ValueText · _) ?_) (obj_txt (mems_one (mem_txt (cs := ['r', 'e', 'g', 'u', 'l', 'a', 'r']) (by decide) (num_txt hA))))
    simp [quo, ascii]
  · simp [Json.hints?, nat?_num]
theorem word_txt {l : List UInt8} (cs : List Char) (h : ∀ c ∈ cs, plain c) (e : 34 :: ascii cs ++ [34] = l) : ValueText l (.str (String.ofList cs)) := by subst e; exact str_txt h
end
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.rec_thm
#print axioms ConPanqueque.Lift.Txt.rec_ax
#print axioms ConPanqueque.Lift.Txt.rec_opaque
#print axioms ConPanqueque.Lift.Txt.rec_quot
#print axioms ConPanqueque.Lift.Txt.rec_def
#print axioms ConPanqueque.Lift.Txt.hint_regular
