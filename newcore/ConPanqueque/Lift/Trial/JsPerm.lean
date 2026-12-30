import ConLeche.Verify.Scan.Proof.Line
import ConLeche.Verify.Scan.Main

/-!
# Trial: a line's record does not depend on the order of the members

**`JP v v'`**: `v'` is `v` with the members of its objects in another order, at any depth.  **`decodeLine_jp`**: con-leche's schema gives both the same record.  **`lineRecord_jp`**: so do two lines that are JSON texts of them.
-/

namespace ConPanqueque.Lift.Front
open ConLeche ConLeche.Frontend ConLeche.Json

mutual
/-- The same value, but for the order of the members. -/
inductive JP : Json → Json → Prop
  | refl (v : Json) : JP v v
  | arr {xs ys : List Json} : JPs xs ys → JP (.arr xs) (.arr ys)
  | obj {kvs kvs' ls : List (String × Json)} : JPm kvs kvs' → kvs'.Perm ls → JP (.obj kvs) (.obj ls)
inductive JPs : List Json → List Json → Prop
  | nil : JPs [] []
  | cons {x y : Json} {xs ys : List Json} : JP x y → JPs xs ys → JPs (x :: xs) (y :: ys)
inductive JPm : List (String × Json) → List (String × Json) → Prop
  | nil : JPm [] []
  | cons {k : String} {x y : Json} {xs ys : List (String × Json)} : JP x y → JPm xs ys → JPm ((k, x) :: xs) ((k, y) :: ys)
end

theorem JPs.snoc {xs ys : List Json} {x y : Json} (h : JPs xs ys) (hx : JP x y) : JPs (xs ++ [x]) (ys ++ [y]) := by
  induction xs generalizing ys with
  | nil => cases h; exact .cons hx .nil
  | cons a xs ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)

theorem JPm.snoc {xs ys : List (String × Json)} {k : String} {x y : Json} (h : JPm xs ys) (hx : JP x y) : JPm (xs ++ [(k, x)]) (ys ++ [(k, y)]) := by
  induction xs generalizing ys with
  | nil => cases h; exact .cons hx .nil
  | cons a xs ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)

theorem JPm.refl : ∀ l : List (String × Json), JPm l l
  | [] => .nil
  | (_, v) :: l => .cons (.refl v) (JPm.refl l)

theorem JPs.refl : ∀ l : List Json, JPs l l
  | [] => .nil
  | v :: l => .cons (.refl v) (JPs.refl l)

theorem JPm.keys {xs ys : List (String × Json)} (h : JPm xs ys) : xs.map (·.1) = ys.map (·.1) := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih => cases h with | cons h1 h2 => simp only [List.map_cons, ih h2]

/-- `get` reads both the same. -/
def Resp {α : Type} (get : Json → Option α) : Prop := ∀ v v', JP v v' → get v = get v'

theorem JP.objI {kvs : List (String × Json)} {v' : Json} (h : JP (.obj kvs) v') : ∃ kvs' ls, v' = .obj ls ∧ JPm kvs kvs' ∧ kvs'.Perm ls := by
  cases h with
  | refl => exact ⟨_, _, rfl, .refl _, .refl _⟩
  | obj h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

theorem JP.arrI {xs : List Json} {v' : Json} (h : JP (.arr xs) v') : ∃ ys, v' = .arr ys ∧ JPs xs ys := by
  cases h with
  | refl => exact ⟨_, rfl, .refl _⟩
  | arr h1 => exact ⟨_, rfl, h1⟩

theorem mapM_resp {α : Type} {g : Json → Option α} (hg : Resp g) {xs ys : List Json} (h : JPs xs ys) : xs.mapM g = ys.mapM g := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih => cases h with | cons h1 h2 => rw [List.mapM_cons, List.mapM_cons, hg _ _ h1, ih h2]

/-- What reads neither the inside of arrays nor of objects. -/
theorem resp_flat {α : Type} {g : Json → Option α} (ha : ∀ xs ys, g (.arr xs) = g (.arr ys)) (ho : ∀ xs ys, g (.obj xs) = g (.obj ys)) : Resp g := fun v v' h => by
  cases h with
  | refl => rfl
  | arr _ => exact ha _ _
  | obj _ _ => exact ho _ _

theorem r_nat : Resp Json.nat? := resp_flat (fun _ _ => rfl) fun _ _ => rfl
theorem r_bool : Resp Json.bool? := resp_flat (fun _ _ => rfl) fun _ _ => rfl
theorem r_str : Resp Json.str? := resp_flat (fun _ _ => rfl) fun _ _ => rfl
theorem r_natVal : Resp Json.natVal? := resp_flat (fun _ _ => rfl) fun _ _ => rfl
theorem r_bytes : Resp Json.byteArrayVal? := resp_flat (fun _ _ => rfl) fun _ _ => rfl
theorem r_binder : Resp Json.binderInfo? := resp_flat (fun _ _ => rfl) fun _ _ => rfl
theorem r_object : Resp Json.object? := resp_flat (fun _ _ => rfl) fun _ _ => rfl

theorem r_list {α : Type} {g : Json → Option α} (hg : Resp g) : Resp (decodeList g) := fun v v' h => by
  cases h with
  | refl => rfl
  | arr h => exact mapM_resp hg h
  | obj _ _ => rfl

theorem r_natList : Resp Json.natList? := fun v v' h => by
  cases h with
  | refl => rfl
  | arr h => exact mapM_resp r_nat h
  | obj _ _ => rfl

theorem r_natPair : Resp Json.natPair? := fun v v' h => by unfold Json.natPair?; rw [r_natList _ _ h]

theorem r_hints : Resp Json.hints? := fun v v' h => by
  cases h with
  | refl => rfl
  | arr _ => rfl
  | @obj a b c h1 h2 =>
    match a, b, h1 with
    | [], [], _ => rw [List.nil_perm.1 h2]
    | [(k, x)], [(k', y)], h1 =>
      cases h1 with
      | cons j _ => rw [← List.singleton_perm.1 h2]; unfold Json.hints?; dsimp only; rw [r_nat _ _ j]
    | (k, x) :: (k2, x2) :: a, (k', y) :: (k2', y2) :: b, _ =>
      match c, h2.length_eq with
      | _ :: _ :: _, _ => rfl

theorem Resp.map {α β : Type} {g : Json → Option α} (hg : Resp g) (f : α → β) : Resp fun v => (g v).map f := fun v v' h => by
  show (g v).map f = (g v').map f
  rw [hg _ _ h]

theorem Resp.or {α : Type} {g g' : Json → Option α} (hg : Resp g) (hg' : Resp g') : Resp fun v => g v <|> g' v := fun v v' h => by
  show (g v <|> g' v) = (g v' <|> g' v')
  rw [hg _ _ h, hg' _ _ h]

/-! ### Objects -/

section
variable {τ α β γ : Type}

/-- The two fields may be read in either order. -/
def Cm (f g : Field τ) : Prop := ∀ v w st, (f.read v st).bind (g.read w) = (g.read w st).bind (f.read v)

theorem Cm.symm {f g : Field τ} (h : Cm f g) : Cm g f := fun v w st => (h w v st).symm

theorem cm_mk {f g : Field τ} {a : Json → Option α} {b : Json → Option β} {sf : α → τ → τ} {sg : β → τ → τ} (hf : ∀ v st, f.read v st = (a v).map (sf · st)) (hg : ∀ v st, g.read v st = (b v).map (sg · st))
    (h : ∀ x y st, sg y (sf x st) = sf x (sg y st)) : Cm f g := fun v w st => by
  rw [hf, hg]
  cases e1 : a v with
  | none =>
    cases e2 : b w with
    | none => rfl
    | some y => simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some, hf, e1]
  | some x =>
    cases e2 : b w with
    | none => simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some, hg, e2]
    | some y => simp only [Option.map_some, Option.bind_some, hf, hg, e1, e2, h]

/-- A kind of objects whose fields may be read in any order, and read both values the same. -/
structure FOk (L : List (Field τ)) : Prop where
  cm : L.Pairwise Cm
  rs : ∀ f ∈ L, ∀ v v' st, JP v v' → f.read v st = f.read v' st

theorem pw_cm {L : List (Field τ)} (h : L.Pairwise Cm) : ∀ f ∈ L, ∀ g ∈ L, f.key ≠ g.key → Cm f g := by
  induction L with
  | nil => exact fun _ h => nomatch h
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    intro f hf g hg hne
    rcases List.mem_cons.1 hf with ef | hf' <;> rcases List.mem_cons.1 hg with eg | hg'
    · exact absurd (by rw [ef, eg]) hne
    · rw [ef]; exact h1 _ hg'
    · rw [eg]; exact (h1 _ hf').symm
    · exact ih h2 f hf' g hg' hne

theorem fieldOf_some {L : List (Field τ)} {k : String} {f : Field τ} (h : fieldOf L k = some f) : f ∈ L ∧ f.key = k := by
  unfold fieldOf at h
  exact ⟨List.mem_of_find?_eq_some h, by have := List.find?_some h; simpa using this⟩

theorem readMembers_cons (L : List (Field τ)) (st : τ) (k : String) (v : Json) (l : List (String × Json)) :
    readMembers L st ((k, v) :: l) = (fieldOf L k).bind fun f => (f.read v st).bind fun st' => readMembers L st' l := rfl

theorem read_jpm {L : List (Field τ)} (hL : FOk L) {xs ys : List (String × Json)} (h : JPm xs ys) (st : τ) : readMembers L st xs = readMembers L st ys := by
  induction xs generalizing ys st with
  | nil => cases h; rfl
  | cons a xs ih =>
    cases h with
    | cons h1 h2 =>
      rw [readMembers_cons, readMembers_cons]
      cases e : fieldOf L _ with
      | none => rfl
      | some f =>
        simp only [Option.bind_some]
        rw [hL.rs f (fieldOf_some e).1 _ _ st h1]
        exact congrArg _ (funext fun st' => ih h2 st')

theorem read_perm {L : List (Field τ)} (hL : FOk L) {xs ys : List (String × Json)} (h : xs.Perm ys) : (xs.map (·.1)).Nodup → ∀ st, readMembers L st xs = readMembers L st ys := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons a _ ih =>
    intro hn st
    obtain ⟨k, v⟩ := a
    rw [readMembers_cons, readMembers_cons]
    have := ih (List.nodup_cons.1 hn).2
    simp only [this]
  | swap a b l =>
    intro hn st
    obtain ⟨k, v⟩ := a; obtain ⟨k2, v2⟩ := b
    have hne : k2 ≠ k := fun c => (List.nodup_cons.1 hn).1 (by subst c; exact List.mem_cons_self ..)
    simp only [readMembers_cons]
    cases e1 : fieldOf L k with
    | none =>
      cases e2 : fieldOf L k2 with
      | none => rfl
      | some g => simp only [Option.bind_some, Option.bind_none]; cases g.read v2 st <;> rfl
    | some f =>
      cases e2 : fieldOf L k2 with
      | none => simp only [Option.bind_some, Option.bind_none]; cases f.read v st <;> rfl
      | some g =>
        simp only [Option.bind_some]
        obtain ⟨a1, a2⟩ := fieldOf_some e1
        obtain ⟨b1, b2⟩ := fieldOf_some e2
        have c := pw_cm hL.cm g b1 f a1 (by rw [a2, b2]; exact hne) v2 v st
        rw [← Option.bind_assoc, ← Option.bind_assoc, c]
  | trans h1 _ ih1 ih2 => exact fun hn st => (ih1 hn st).trans (ih2 ((h1.map _).nodup_iff.1 hn) st)

theorem r_obj {L : List (Field τ)} (hL : FOk L) (init : τ) (fin : τ → α) : Resp (decodeObject L init fin) := fun v v' h => by
  cases h with
  | refl => rfl
  | arr _ => rfl
  | @obj a b c h1 h2 =>
    have hk := h1.keys
    have hp : (b.map (·.1)).Perm (c.map (·.1)) := h2.map _
    have hc : ((a.map (·.1)).Nodup ∧ ∀ f ∈ L, f.optional = false → f.key ∈ a.map (·.1)) ↔ ((c.map (·.1)).Nodup ∧ ∀ f ∈ L, f.optional = false → f.key ∈ c.map (·.1)) := by
      rw [hk]
      exact and_congr hp.nodup_iff (forall_congr' fun f => forall_congr' fun _ => forall_congr' fun _ => hp.mem_iff)
    unfold decodeObject
    dsimp only
    by_cases hh : (a.map (·.1)).Nodup ∧ ∀ f ∈ L, f.optional = false → f.key ∈ a.map (·.1)
    · rw [ite_eq_left hh, ite_eq_left (hc.1 hh), read_jpm hL h1, read_perm hL h2 (by rw [← hk]; exact hh.1)]
    · rw [ite_eq_right hh, ite_eq_right fun x => hh (hc.2 x)]

theorem rs_mk {f : Field τ} {a : Json → Option α} {sf : α → τ → τ} (ha : Resp a) (hf : ∀ v st, f.read v st = (a v).map (sf · st)) : ∀ v v' st, JP v v' → f.read v st = f.read v' st := fun v v' st h => by
  rw [hf, hf, ha _ _ h]
end

/-- The two orders, field by field. -/
macro "cms" : tactic => `(tactic| (
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, false_imp_iff, implies_true, List.Pairwise.nil, and_true, or_false, forall_eq]
  repeat' apply And.intro
  all_goals exact cm_mk (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)))

macro "rss" "[" ts:term,* "]" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp, false_imp_iff, implies_true, and_true, or_false, forall_eq]
  repeat' apply And.intro
  all_goals first $[| exact rs_mk $ts (fun _ _ => rfl)]*))

theorem ok_strName : FOk strNameFields := ⟨by unfold strNameFields; cms, by unfold strNameFields; rss [r_nat, r_str]⟩
theorem ok_numName : FOk numNameFields := ⟨by unfold numNameFields; cms, by unfold numNameFields; rss [r_nat]⟩
theorem ok_app : FOk appFields := ⟨by unfold appFields; cms, by unfold appFields; rss [r_nat]⟩
theorem ok_binder : FOk binderFields := ⟨by unfold binderFields; cms, by unfold binderFields; rss [r_nat, r_binder]⟩
theorem ok_let : FOk letFields := ⟨by unfold letFields; cms, by unfold letFields; rss [r_nat, r_bool]⟩
theorem ok_const : FOk constFields := ⟨by unfold constFields; cms, by unfold constFields; rss [r_nat, r_natList]⟩
theorem ok_proj : FOk projFields := ⟨by unfold projFields; cms, by unfold projFields; rss [r_nat]⟩
theorem ok_rule : FOk ruleFields := ⟨by unfold ruleFields; cms, by unfold ruleFields; rss [r_nat]⟩
theorem r_rule : Resp decodeRule := r_obj ok_rule _ _
theorem ok_indRec : FOk indRecFields := ⟨by unfold indRecFields; cms, by unfold indRecFields; rss [r_nat, r_bool, r_natList, (r_list r_rule)]⟩
theorem ok_indType : FOk indTypeFields := ⟨by unfold indTypeFields; cms, by unfold indTypeFields; rss [r_nat, r_bool, r_natList]⟩
theorem ok_indCtor : FOk indCtorFields := ⟨by unfold indCtorFields; cms, by unfold indCtorFields; rss [r_nat, r_bool, r_natList]⟩
theorem ok_axiom : FOk axiomFields := ⟨by unfold axiomFields isUnsafeField cvFields; cms, by unfold axiomFields isUnsafeField cvFields; rss [r_nat, r_bool, r_natList]⟩
theorem ok_def : FOk defFields := ⟨by unfold defFields allField valueField cvFields; dsimp only [List.cons_append, List.nil_append]; cms, by unfold defFields allField valueField cvFields; dsimp only [List.cons_append, List.nil_append]; rss [r_nat, r_str, r_hints, r_natList]⟩
theorem ok_thm : FOk thmFields := ⟨by unfold thmFields allField valueField cvFields; dsimp only [List.cons_append, List.nil_append]; cms, by unfold thmFields allField valueField cvFields; dsimp only [List.cons_append, List.nil_append]; rss [r_nat, r_natList]⟩
theorem ok_opaque : FOk opaqueFields := ⟨by unfold opaqueFields allField isUnsafeField valueField cvFields; dsimp only [List.cons_append, List.nil_append]; cms, by unfold opaqueFields allField isUnsafeField valueField cvFields; dsimp only [List.cons_append, List.nil_append]; rss [r_nat, r_bool, r_natList]⟩
theorem ok_quot : FOk quotFields := ⟨by unfold quotFields cvFields; cms, by unfold quotFields cvFields; rss [r_nat, r_str, r_natList]⟩
theorem ok_ind : FOk indFields := ⟨by unfold indFields; cms, by unfold indFields; rss [r_bool, r_natList, (r_list (r_obj ok_indCtor _ _)), (r_list (r_obj ok_indRec _ _)), (r_list (r_obj ok_indType _ _))]⟩

theorem r_indexed {α : Type} [Inhabited α] {ik key : String} {mk : Nat → α → LineRec} {p : Json → Option α} (hp : Resp p) : Resp (indexedLine ik mk key p) := by
  refine r_obj ⟨?_, ?_⟩ _ _
  · cms
  · rss [r_nat, hp]

theorem r_decl {key : String} {p : Json → Option DeclRec} (hp : Resp p) : Resp (declLine key p) := by
  refine r_obj ⟨?_, ?_⟩ _ _
  · cms
  · rss [hp]

theorem r_header : Resp headerLine := by
  refine r_obj ⟨?_, ?_⟩ _ _
  · cms
  · rss [r_object]

/-- **The schema does not see the order of the members.** -/
theorem decodeLine_jp : Resp decodeLine := by
  have h1 : Resp nameLines := .or (r_indexed (r_obj ok_strName _ _)) (r_indexed (r_obj ok_numName _ _))
  have h2 : Resp levelLines := .or (r_indexed (r_nat.map _)) (.or (r_indexed (r_natPair.map _)) (.or (r_indexed (r_natPair.map _)) (r_indexed (r_nat.map _))))
  have h3 : Resp exprLines := .or (r_indexed (r_nat.map _)) (.or (r_indexed (r_nat.map _)) (.or (r_indexed (r_obj ok_const _ _)) (.or (r_indexed (r_obj ok_app _ _)) (.or (r_indexed (r_obj ok_binder _ _)) (.or (r_indexed (r_obj ok_binder _ _))
    (.or (r_indexed (r_obj ok_let _ _)) (.or (r_indexed (r_obj ok_proj _ _)) (.or (r_indexed (r_natVal.map _)) (.or (r_indexed (r_str.map _)) (r_indexed (r_bytes.map _)))))))))))
  have h4 : Resp declLines := .or (r_decl (r_obj ok_axiom _ _)) (.or (r_decl (r_obj ok_def _ _)) (.or (r_decl (r_obj ok_thm _ _)) (.or (r_decl (r_obj ok_opaque _ _)) (.or (r_decl (r_obj ok_quot _ _)) (r_decl (r_obj ok_ind _ _))))))
  exact .or r_header (.or h1 (.or h2 (.or h3 h4)))

/-- **Two lines that are texts of the same value**, but for the order of the members, **are the same record** (or both none). -/
theorem lineRecord_jp {T T' : List UInt8} {v v' : Json} (h : TextBytes T v) (h' : TextBytes T' v') (hv : JP v v') : lineRecord T = lineRecord T' := by
  have key : ∀ {T : List UInt8} {v : Json}, TextBytes T v → lineRecord T = decodeLine v := fun {T v} h => by
    cases e : decodeLine v with
    | some r => exact (lineRecord_eq_some_iff _ _).mpr ⟨v, h, e⟩
    | none =>
      cases e' : lineRecord T with
      | none => rfl
      | some r =>
        obtain ⟨w, w1, w2⟩ := (lineRecord_eq_some_iff _ _).mp e'
        have : w = v := jsonText_det (b := ⟨⟨T⟩⟩) w1 h
        rw [this, e] at w2; exact nomatch w2
  rw [key h, key h', decodeLine_jp _ _ hv]
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.lineRecord_jp
