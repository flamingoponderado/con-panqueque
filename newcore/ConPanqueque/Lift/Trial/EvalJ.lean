import ConPanqueque.Lift.Trial.TxtLoad
import ConLeche.Verify.Frontend.ApplyLine

/-!
# Trial: con-leche's reader, for the kernel

con-leche's parser of a line (`lineRecord`) recurses on the length of its input, and the kernel does not evaluate such functions.  **`fLine`** is the same parser with a bound on its steps, for lines without escapes; what it finds, con-leche finds (`fLine_ok`).  **`evK`** makes the tables of a text (`evK_ok`).
-/

namespace ConPanqueque.Lift.EvalJ
open ConLeche ConLeche.Frontend ConLeche.Json

/-- The contents of a string without escapes, and the rest after its closing quote. -/
def fstr : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | c :: l => if c == 0x22 then some ([], l) else if c == 0x5C || decide (c < 0x20) then none else (fstr l).map fun (b, r) => (c :: b, r)

/-- The characters of a text of one- and two-byte characters. -/
def dec : List UInt8 → List Char
  | [] => []
  | c :: l => if c ≤ 127 then Char.ofNat c.toNat :: dec l else match l with
    | [] => []
    | d :: l => Char.ofNat ((c.toNat - 192) * 64 + (d.toNat - 128)) :: dec l

/-- A string. -/
def asc (b : List UInt8) : String := String.ofList (b.map fun c => Char.ofNat c.toNat)

/-- A string's bytes are read right. -/
def bOk (b : List UInt8) : Bool := b.all fun c => decide (c ≤ 127)

/-- The string of the bytes `b`; others than ASCII are checked by writing them again. -/
def mk (b : List UInt8) : Option String :=
  if bOk b then some (asc b) else if decide ((dec b).flatMap String.utf8EncodeChar = b) then some (String.ofList (dec b)) else none

theorem enc1 : ∀ n, n < 128 → String.utf8EncodeChar (Char.ofNat n) = [UInt8.ofNat n] := by decide +kernel

theorem utf8_asc : ∀ (b : List UInt8), (∀ c ∈ b, ¬ 127 < c) → (b.map fun c => Char.ofNat c.toNat).flatMap String.utf8EncodeChar = b
  | [], _ => rfl
  | c :: b, h => by
    have hc : c.toNat < 128 := by have := h c (.head _); rw [UInt8.lt_iff_toNat_lt] at this; exact Nat.lt_succ_of_le (Nat.not_lt.mp this)
    rw [List.map_cons, List.flatMap_cons, utf8_asc b fun x hx => h x (.tail _ hx), enc1 _ hc]
    simp

theorem from_enc {b : List UInt8} {cs : List Char} (h : cs.flatMap String.utf8EncodeChar = b) : String.fromUTF8? ⟨⟨b⟩⟩ = some (String.ofList cs) := by
  have e : (⟨⟨b⟩⟩ : ByteArray) = (String.ofList cs).toByteArray := by
    show _ = List.utf8Encode _
    unfold List.utf8Encode
    rw [h]
  rw [e]
  unfold String.fromUTF8?
  rw [dite_eq_left (String.ofList cs).isValidUTF8]; rfl

theorem mk_from {b : List UInt8} {s : String} (h : mk b = some s) : String.fromUTF8? ⟨⟨b⟩⟩ = some s := by
  unfold mk at h
  split at h
  · next c =>
    cases h
    refine from_enc (utf8_asc b fun x hx c' => ?_)
    have := of_decide_eq_true (List.all_eq_true.1 c x hx)
    rw [UInt8.le_iff_toNat_le] at this; rw [UInt8.lt_iff_toNat_lt] at c'; omega
  · split at h
    · next c => cases h; exact from_enc (of_decide_eq_true c)
    · cases h

theorem fstr_ok : ∀ (l : List UInt8) {b r : List UInt8}, fstr l = some (b, r) → strBody l = some (b, r) ∧ ∀ c ∈ b, c ≠ 0x5C
  | [], _, _, h => nomatch h
  | c :: l, b, r, h => by
    unfold fstr at h
    unfold strBody
    split at h
    · next c0 => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨by rw [ite_eq_left c0], fun _ h => nomatch h⟩
    · next c0 =>
      split at h
      · cases h
      · next c1 =>
        obtain ⟨⟨b', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        obtain ⟨a1, a2⟩ := fstr_ok l h1
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, beq_iff_eq] at c1
        obtain ⟨c1, c2⟩ := c1
        refine ⟨by rw [ite_eq_right c0, ite_eq_right (by simpa using c1), ite_eq_right c2, a1]; rfl, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact c1
        · exact a2 x hx

theorem tw_all {p : UInt8 → Bool} : ∀ {l : List UInt8}, (∀ x ∈ l, p x = true) → l.takeWhile p = l ∧ l.dropWhile p = []
  | [], _ => ⟨rfl, rfl⟩
  | c :: l, h => by
    obtain ⟨a, b⟩ := tw_all (l := l) fun x hx => h x (.tail _ hx)
    rw [List.takeWhile_cons, List.dropWhile_cons, h c (.head _)]; exact ⟨congrArg _ a, b⟩

theorem unesc : ∀ (b : List UInt8) {s : String}, (∀ c ∈ b, c ≠ 0x5C) → mk b = some s → unescape b = some s
  | [], s, _, h => by cases h; rw [unescape]; rfl
  | c :: b, s, h, hs => by
    have hall : ∀ x ∈ c :: b, (x != 0x5C) = true := fun x hx => by simpa using h x hx
    have e1 : (c :: b).takeWhile (· != 0x5C) = c :: b := (tw_all hall).1
    have e2 : (c :: b).dropWhile (· != 0x5C) = [] := (tw_all hall).2
    rw [unescape.eq_def]; simp only
    rw [ite_eq_right (by simpa using h c (.head _)), e1, mk_from hs, e2]; simp only
    rw [unescape.eq_def]
    show some (s ++ "") = _
    rw [String.append_empty]

/-- The string after an opening quote. -/
def fsr (l : List UInt8) : Option (String × List UInt8) :=
  match fstr l with
  | none => none
  | some (b, r) => (mk b).map (·, r)

theorem fstr_rest {l r : List UInt8} {s : String} (h : fsr l = some (s, r)) : parseStringRest l = some (s, r) := by
  unfold fsr at h
  split at h
  · cases h
  · next b r' e =>
    obtain ⟨s', a1, a2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj a2
    obtain ⟨h1, h2⟩ := fstr_ok l e
    unfold parseStringRest; rw [h1]; show (unescape b).map _ = _; rw [unesc b h2 a1]; rfl

mutual
/-- A value. -/
def fv : Nat → List UInt8 → Option (Json × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if c == 0x22 then (fsr r).map fun (s, r) => (.str s, r)
    else if c == 0x5B then (fa n r).map fun (xs, r) => (.arr xs, r)
    else if c == 0x7B then (fo n r).map fun (kvs, r) => (.obj kvs, r)
    else if c == 0x6E then (literal [0x75, 0x6C, 0x6C] r).map (.null, ·)
    else if c == 0x74 then (literal [0x72, 0x75, 0x65] r).map (.bool true, ·)
    else if c == 0x66 then (literal [0x61, 0x6C, 0x73, 0x65] r).map (.bool false, ·)
    else (parseNumber (c :: r)).map fun (n, r) => (.num n, r)
/-- An array after `[`. -/
def fa : Nat → List UInt8 → Option (List Json × List UInt8)
  | 0, _ => none
  | n + 1, l => match skipWs l with
    | 0x5D :: r => some ([], r)
    | l' => fe n l'
/-- Elements. -/
def fe : Nat → List UInt8 → Option (List Json × List UInt8)
  | 0, _ => none
  | n + 1, l => match fv n l with
    | none => none
    | some (v, r) => if r.length < l.length then (fae n r).map fun (vs, r) => (v :: vs, r) else none
/-- After an element. -/
def fae : Nat → List UInt8 → Option (List Json × List UInt8)
  | 0, _ => none
  | n + 1, l => match skipWs l with
    | 0x2C :: r => fe n (skipWs r)
    | 0x5D :: r => some ([], r)
    | _ => none
/-- An object after `{`. -/
def fo : Nat → List UInt8 → Option (List (String × Json) × List UInt8)
  | 0, _ => none
  | n + 1, l => match skipWs l with
    | 0x7D :: r => some ([], r)
    | l' => fm n l'
/-- Members. -/
def fm : Nat → List UInt8 → Option (List (String × Json) × List UInt8)
  | 0, _ => none
  | n + 1, l => match l with
    | 0x22 :: l₁ =>
      match fsr l₁ with
      | none => none
      | some (k, r₁) =>
        match skipWs r₁ with
        | 0x3A :: r₂ =>
          match fv n (skipWs r₂) with
          | none => none
          | some (v, r₃) => if r₃.length < l₁.length then (fam n r₃).map fun (kvs, r) => ((k, v) :: kvs, r) else none
        | _ => none
    | _ => none
/-- After a member. -/
def fam : Nat → List UInt8 → Option (List (String × Json) × List UInt8)
  | 0, _ => none
  | n + 1, l => match skipWs l with
    | 0x2C :: r => fm n (skipWs r)
    | 0x7D :: r => some ([], r)
    | _ => none
end

theorem f_ok (n : Nat) : (∀ l x, fv n l = some x → parseValue l = some x) ∧ (∀ l x, fa n l = some x → parseArrayRest l = some x) ∧ (∀ l x, fe n l = some x → parseElements l = some x) ∧ (∀ l x, fae n l = some x → parseAfterElement l = some x) ∧
    (∀ l x, fo n l = some x → parseObjectRest l = some x) ∧ (∀ l x, fm n l = some x → parseMembers l = some x) ∧ (∀ l x, fam n l = some x → parseAfterMember l = some x) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro l x h <;> first | (rw [fv] at h; cases h) | (rw [fa] at h; cases h) | (rw [fe] at h; cases h) | (rw [fae] at h; cases h) | (rw [fo] at h; cases h) | (rw [fm] at h; cases h) | (rw [fam] at h; cases h)
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih
    refine ⟨fun l x h => ?_, fun l x h => ?_, fun l x h => ?_, fun l x h => ?_, fun l x h => ?_, fun l x h => ?_, fun l x h => ?_⟩
    · cases l with
      | nil => rw [fv] at h; cases h
      | cons c r =>
        rw [fv] at h; rw [parseValue]
        split at h
        · next c0 => obtain ⟨⟨s, r'⟩, a1, a2⟩ := Option.map_eq_some_iff.1 h; rw [ite_eq_left c0, fstr_rest a1]; exact congrArg some a2
        · next c0 =>
          rw [ite_eq_right c0]
          split at h
          · next c1 => obtain ⟨y, a1, a2⟩ := Option.map_eq_some_iff.1 h; rw [ite_eq_left c1, i2 _ _ a1]; exact congrArg some a2
          · next c1 =>
            rw [ite_eq_right c1]
            split at h
            · next c2 => obtain ⟨y, a1, a2⟩ := Option.map_eq_some_iff.1 h; rw [ite_eq_left c2, i5 _ _ a1]; exact congrArg some a2
            · next c2 => rw [ite_eq_right c2]; exact h
    · rw [fa] at h; rw [parseArrayRest]
      generalize skipWs l = y at h ⊢
      split at h
      · exact h
      · next l' x =>
        split
        · exact absurd rfl (x _)
        · exact i3 _ _ h
    · rw [fe] at h; rw [parseElements]
      split at h
      · cases h
      · next v r e =>
        rw [i1 _ _ e]
        split at h
        · next c => obtain ⟨y, a1, a2⟩ := Option.map_eq_some_iff.1 h; simp only [dite_eq_left c, i4 _ _ a1]; exact congrArg some a2
        · cases h
    · rw [fae] at h; rw [parseAfterElement]
      generalize skipWs l = y at h ⊢
      split at h
      · exact i3 _ _ h
      · exact h
      · cases h
    · rw [fo] at h; rw [parseObjectRest]
      generalize skipWs l = y at h ⊢
      split at h
      · exact h
      · next l' x =>
        split
        · exact absurd rfl (x _)
        · exact i6 _ _ h
    · unfold fm at h
      split at h
      · next l₁ =>
        rw [parseMembers]
        split at h
        · cases h
        · next k r₁ e =>
          have e := fstr_rest e
          split at h
          · next r₂ e2 =>
            split at h
            · cases h
            · next v r₃ e3 =>
              have e3 := i1 _ _ e3
              split at h
              · next c =>
                obtain ⟨y, a1, a2⟩ := Option.map_eq_some_iff.1 h
                have a1 := i7 _ _ a1
                split
                · next e' => rw [e] at e'; cases e'
                · next k' r' e' =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
                  split
                  · next r2 e2' =>
                    obtain rfl := (List.cons.inj (e2.symm.trans e2')).2
                    rw [e3]; simp only [dite_eq_left c, a1]; exact congrArg some a2
                  · next x => exact absurd e2 (x _)
              · cases h
          · cases h
      · cases h
    · rw [fam] at h; rw [parseAfterMember]
      generalize skipWs l = y at h ⊢
      split at h
      · exact i6 _ _ h
      · exact h
      · cases h

/-- A line. -/
def fLine (n : Nat) (l : List UInt8) : Option LineRec :=
  match fv n (skipWs l) with
  | none => none
  | some (v, r) => if skipWs r = [] then decodeLine v else none

theorem fLine_ok {n : Nat} {l : List UInt8} {r : LineRec} (h : fLine n l = some r) : lineRecord l = some r := by
  unfold fLine at h
  split at h
  · cases h
  · next v r' e =>
    split at h
    · next c => unfold lineRecord parseText; rw [(f_ok n).1 _ _ e]; simp only [ite_eq_left c]; exact h
    · cases h

/-- The number `n`, evaluated. -/
def fN {β : Type} (n : Nat) (k : Nat → β) : β := match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem fN_eq {β : Type} (n : Nat) (k : Nat → β) : fN n k = k n := by cases n <;> rfl

/-- The bytes `l`, evaluated. -/
def fBs {β : Type} : List UInt8 → (List UInt8 → β) → β
  | [], k => k []
  | c :: l, k => fN c.toNat fun n => fBs l fun l => k (UInt8.ofNat n :: l)

theorem fBs_eq {β : Type} : ∀ (l : List UInt8) (k : List UInt8 → β), fBs l k = k l
  | [], _ => rfl
  | c :: l, k => by unfold fBs; rw [fN_eq, fBs_eq l]; simp

/-- The first line and the rest. -/
def cutL : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | c :: l => if c == 10 then ([], l) else let (a, b) := cutL l; (c :: a, b)

/-! ## The tables of a text

The kernel evaluates what is matched on.  So the tables are lists whose entries are built already, and every function hands its result to what follows (`k`). -/

/-- The entry `i`. -/
def lkK {α : Type} : List (Nat × α) → Nat → (α → Bool) → Bool
  | [], _, _ => false
  | (j, x) :: L, i, k => if j = i then k x else lkK L i k

theorem lkK_ok {α : Type} : ∀ {L : List (Nat × α)} {i : Nat} {k : α → Bool}, lkK L i k = true → ∃ x, (i, x) ∈ L ∧ k x = true
  | [], _, _, h => nomatch h
  | (j, x) :: L, i, k, h => by
    unfold lkK at h
    split at h
    · next c => subst c; exact ⟨x, .head _, h⟩
    · obtain ⟨y, h1, h2⟩ := lkK_ok h; exact ⟨y, .tail _ h1, h2⟩

/-- The entries `is`. -/
def lksK {α : Type} (L : List (Nat × α)) : List Nat → (List α → Bool) → Bool
  | [], k => k []
  | i :: is, k => lkK L i fun x => lksK L is fun xs => k (x :: xs)

/-- The table says what the list says. -/
def Cv {α : Type} (t : IdTable α) (L : List (Nat × α)) : Prop := ∀ x ∈ L, t.get? x.1 = some x.2

theorem lksK_ok {α : Type} {L : List (Nat × α)} {t : IdTable α} (hL : Cv t L) {f : Nat → M α} (hf : ∀ i x, t.get? i = some x → f i = .ok x) : ∀ {is : List Nat} {k : List α → Bool}, lksK L is k = true → ∃ xs, is.mapM f = .ok xs ∧ k xs = true
  | [], _, h => ⟨[], rfl, h⟩
  | i :: is, k, h => by
    unfold lksK at h
    obtain ⟨x, h1, h2⟩ := lkK_ok h
    obtain ⟨xs, h3, h4⟩ := lksK_ok hL hf h2
    refine ⟨x :: xs, ?_, h4⟩
    rw [List.mapM_cons, hf _ _ (hL _ h1), h3]; rfl

/-- The three tables. -/
structure Tbs where
  N : List (Nat × Name)
  L : List (Nat × Level)
  E : List (Nat × Expr)

/-- What a record adds; records of other kinds add nothing. -/
def updK (r : LineRec) (T : Tbs) (k : Tbs → Bool) : Bool :=
  match T with
  | ⟨N, L, E⟩ =>
    match r with
    | .name i (.str p s) => fN i fun i => lkK N p fun x => k ⟨(i, .str x s) :: N, L, E⟩
    | .level i (.succ u) => fN i fun i => lkK L u fun x => k ⟨N, (i, .succ x) :: L, E⟩
    | .level i (.imax u v) => fN i fun i => lkK L u fun x => lkK L v fun y => k ⟨N, (i, .imax x y) :: L, E⟩
    | .level i (.max u v) => fN i fun i => lkK L u fun x => lkK L v fun y => k ⟨N, (i, .max x y) :: L, E⟩
    | .level i (.param n) => fN i fun i => lkK N n fun x => k ⟨N, (i, .param x) :: L, E⟩
    | .expr i (.bvar v) => fN i fun i => fN v fun v => k ⟨N, L, (i, .bvar v) :: E⟩
    | .expr i (.sort u) => fN i fun i => lkK L u fun x => k ⟨N, L, (i, .mkSort x) :: E⟩
    | .expr i (.const n us) => fN i fun i => lkK N n fun x => lksK L us fun xs => k ⟨N, L, (i, .mkConst x xs) :: E⟩
    | .expr i (.app f a) => fN i fun i => lkK E f fun x => lkK E a fun y => k ⟨N, L, (i, .mkApp x y) :: E⟩
    | .expr i (.lam _ _ f a) => fN i fun i => lkK E f fun x => lkK E a fun y => k ⟨N, L, (i, .mkLam x y) :: E⟩
    | .expr i (.forallE _ _ f a) => fN i fun i => lkK E f fun x => lkK E a fun y => k ⟨N, L, (i, .mkForallE x y) :: E⟩
    | _ => k ⟨N, L, E⟩

/-- The tables of a text whose lines all end with a newline. -/
def evK : Nat → List UInt8 → Tbs → (Tbs → Bool) → Bool
  | 0, _, _, _ => false
  | _ + 1, [], T, k => k T
  | n + 1, c :: l, T, k =>
    let (a, b) := cutL (c :: l)
    fBs a fun a => match fLine 1000 a with
    | none => false
    | some r => updK r T fun T => evK n b T k

theorem cutL_ok : ∀ l : List UInt8, (cutL l).1 = l.takeWhile (· != 10) ∧ (cutL l).2 = (l.dropWhile (· != 10)).drop 1
  | [] => ⟨rfl, rfl⟩
  | c :: l => by
    obtain ⟨h1, h2⟩ := cutL_ok l
    unfold cutL
    by_cases e : c == 10
    · rw [ite_eq_left e]
      have : (c != 10) = false := by simpa using e
      rw [List.takeWhile_cons, List.dropWhile_cons, this]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right e]
      have : (c != 10) = true := by simpa using e
      rw [List.takeWhile_cons, List.dropWhile_cons, this]
      exact ⟨congrArg _ h1, h2⟩

/-- The tables say what the lists say. -/
structure Cov (st : StateD) (T : Tbs) : Prop where
  N : Cv st.names T.N
  L : Cv st.levels T.L
  E : Cv st.exprs T.E

theorem Cv.add {α : Type} {t : IdTable α} {L : List (Nat × α)} (h : Cv t L) {i : Nat} (hb : t.bound i = false) (x : α) : Cv (t.insert i x) L ∧ Cv (t.insert i x) ((i, x) :: L) := by
  have h1 : Cv (t.insert i x) L := fun y hy => get?_insert_fresh hb (h y hy)
  exact ⟨h1, fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [IdTable.get?_insert, ite_eq_left rfl]
    · exact h1 y hy⟩

theorem name_ok {st : StateD} {i : Nat} {x : Name} (h : st.names.get? i = some x) : st.name i = .ok x := by unfold StateD.name; rw [h]; rfl
theorem level_ok {st : StateD} {i : Nat} {x : Level} (h : st.levels.get? i = some x) : st.level i = .ok x := by unfold StateD.level; rw [h]; rfl
theorem expr_ok {st : StateD} {i : Nat} {x : Expr} (h : st.exprs.get? i = some x) : st.expr i = .ok x := by unfold StateD.expr; rw [h]; rfl

theorem updK_ok {st st1 : StateD} {T : Tbs} {r : LineRec} {k : Tbs → Bool} (h : updK r T k = true) (hT : Cov st T) (ha : applyRecord st r = .ok (.inl st1)) : ∃ T', Cov st1 T' ∧ k T' = true := by
  obtain ⟨N, L, E⟩ := T
  have hN : Cv st.names N := hT.N
  have hL : Cv st.levels L := hT.L
  have hE : Cv st.exprs E := hT.E
  cases r with
  | header => cases ha; refine ⟨_, ?_, h⟩; exact ⟨hN, hL, hE⟩
  | decl d =>
    obtain ⟨x, -, rfl⟩ := processLineCoreD_ok ha
    refine ⟨_, ?_, h⟩; exact ⟨hN, hL, hE⟩
  | name i r =>
    obtain ⟨st2, h1, h2⟩ := bnd_ok ha
    cases h2
    obtain ⟨n, a1, h2⟩ := bnd_ok h1
    obtain ⟨u, a2, h3⟩ := bnd_ok h2
    cases h3
    have hb := StateD.freshName_ok a2
    cases r with
    | num p v => refine ⟨_, ?_, h⟩; exact ⟨(hN.add hb n).1, hL, hE⟩
    | str p s =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, b2⟩ := lkK_ok h
      have : nameOf st.lk (.str p s) = .ok (.str x s) := by show (st.name p >>= _) = _; rw [name_ok (hN _ b1)]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨(hN.add hb _).2, hL, hE⟩
  | level i r =>
    obtain ⟨st2, h1, h2⟩ := bnd_ok ha
    cases h2
    obtain ⟨u, a2, h2⟩ := bnd_ok h1
    obtain ⟨n, a1, h3⟩ := bnd_ok h2
    cases h3
    have hb : st.levels.bound i = false := by
      unfold StateD.freshLevel at a2
      split at a2
      · cases a2
      · next hb => simpa using hb
    cases r with
    | succ u =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, b2⟩ := lkK_ok h
      have : levelOf st.lk (.succ u) = .ok (.succ x) := by show (st.level u >>= _) = _; rw [level_ok (hL _ b1)]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨hN, (hL.add hb _).2, hE⟩
    | imax u v =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, h⟩ := lkK_ok h
      obtain ⟨y, c1, b2⟩ := lkK_ok h
      have : levelOf st.lk (.imax u v) = .ok (.imax x y) := by show (st.level u >>= fun a => st.level v >>= _) = _; rw [level_ok (hL _ b1), level_ok (hL _ c1)]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨hN, (hL.add hb _).2, hE⟩
    | max u v =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, h⟩ := lkK_ok h
      obtain ⟨y, c1, b2⟩ := lkK_ok h
      have : levelOf st.lk (.max u v) = .ok (.max x y) := by show (st.level u >>= fun a => st.level v >>= _) = _; rw [level_ok (hL _ b1), level_ok (hL _ c1)]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨hN, (hL.add hb _).2, hE⟩
    | param u =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, b2⟩ := lkK_ok h
      have : levelOf st.lk (.param u) = .ok (.param x) := by show (st.name u >>= _) = _; rw [name_ok (hN _ b1)]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨hN, (hL.add hb _).2, hE⟩
  | expr i r =>
    obtain ⟨st2, h1, h2⟩ := bnd_ok ha
    cases h2
    obtain ⟨u, a2, h2⟩ := bnd_ok h1
    obtain ⟨n, a1, h3⟩ := bnd_ok h2
    cases h3
    have hb := StateD.freshExpr_ok a2
    cases r with
    | letE a b c d e => refine ⟨_, ?_, h⟩; exact ⟨hN, hL, (hE.add hb n).1⟩
    | proj a b c => refine ⟨_, ?_, h⟩; exact ⟨hN, hL, (hE.add hb n).1⟩
    | natVal a => refine ⟨_, ?_, h⟩; exact ⟨hN, hL, (hE.add hb n).1⟩
    | strVal a => refine ⟨_, ?_, h⟩; exact ⟨hN, hL, (hE.add hb n).1⟩
    | byteArrayVal a => refine ⟨_, ?_, h⟩; exact ⟨hN, hL, (hE.add hb n).1⟩
    | bvar v =>
      simp only [updK, fN_eq] at h
      have : exprOf st.lk (.bvar v) = .ok (.bvar v) := by show Except.ok (Expr.mkBvar v) = _; rw [Expr.mkBvar_eq]
      cases this.symm.trans a1
      refine ⟨_, ?_, h⟩; exact ⟨hN, hL, (hE.add hb _).2⟩
    | sort u =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, b2⟩ := lkK_ok h
      have : exprOf st.lk (.sort u) = .ok (.mkSort x) := by show (st.level u >>= _) = _; rw [level_ok (hL _ b1)]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨hN, hL, (hE.add hb _).2⟩
    | const m us =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, h⟩ := lkK_ok h
      obtain ⟨xs, c1, b2⟩ := lksK_ok (f := st.level) hL (fun _ _ => level_ok) h
      have : exprOf st.lk (.const m us) = .ok (.mkConst x xs) := by show (st.name m >>= fun a => us.mapM st.level >>= _) = _; rw [name_ok (hN _ b1), c1]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨hN, hL, (hE.add hb _).2⟩
    | app f a =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, h⟩ := lkK_ok h
      obtain ⟨y, c1, b2⟩ := lkK_ok h
      have : exprOf st.lk (.app f a) = .ok (.mkApp x y) := by show (st.expr f >>= fun z => st.expr a >>= _) = _; rw [expr_ok (hE _ b1), expr_ok (hE _ c1)]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨hN, hL, (hE.add hb _).2⟩
    | lam n0 bi f a =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, h⟩ := lkK_ok h
      obtain ⟨y, c1, b2⟩ := lkK_ok h
      have : exprOf st.lk (.lam n0 bi f a) = .ok (.mkLam x y) := by show (st.expr f >>= fun z => st.expr a >>= _) = _; rw [expr_ok (hE _ b1), expr_ok (hE _ c1)]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨hN, hL, (hE.add hb _).2⟩
    | forallE n0 bi f a =>
      simp only [updK, fN_eq] at h
      obtain ⟨x, b1, h⟩ := lkK_ok h
      obtain ⟨y, c1, b2⟩ := lkK_ok h
      have : exprOf st.lk (.forallE n0 bi f a) = .ok (.mkForallE x y) := by show (st.expr f >>= fun z => st.expr a >>= _) = _; rw [expr_ok (hE _ b1), expr_ok (hE _ c1)]; rfl
      cases this.symm.trans a1
      refine ⟨_, ?_, b2⟩; exact ⟨hN, hL, (hE.add hb _).2⟩

theorem applyOk_rec {st st1 : StateD} {r : LineRec} {n : Nat} (_hn : n ≠ 0) (h : applyOk st r n = some st1) : applyRecord st r = .ok (.inl st1) := by
  unfold applyOk applyLine at h
  split at h
  · next st2 e =>
    cases h
    split at e
    · exact e
    · cases e
  · cases h

/-- **con-leche's tables for the text have these entries.** -/
theorem evK_ok : ∀ (m : Nat) {st st' : StateD} {T : Tbs} {k : Tbs → Bool} {l : List UInt8} {n : Nat}, n ≠ 0 → Cov st T → parseLines st l n = some st' → evK m l T k = true → ∃ T', Cov st' T' ∧ k T' = true
  | 0, _, _, _, _, _, _, _, _, _, h => nomatch h
  | m + 1, st, st', T, k, [], n, _, h0, h, h' => by rw [parseLines] at h; cases h; exact ⟨T, h0, h'⟩
  | m + 1, st, st', T, k, c :: l, n, hn, h0, h, h' => by
    obtain ⟨e1, e2⟩ := cutL_ok (c :: l)
    unfold evK at h'
    simp only [e1, e2, fBs_eq] at h'
    split at h'
    · cases h'
    · next r a1 =>
      rw [parseLines, ite_eq_right (by simp), fLine_ok a1] at h
      simp only at h
      split at h
      · cases h
      · next st1 a3 =>
        obtain ⟨T1, h1, h2⟩ := updK_ok h' h0 (applyOk_rec hn a3)
        split at h
        · next e =>
          rw [e] at h2; cases h
          cases m with
          | zero => cases h2
          | succ m => exact ⟨T1, h1, h2⟩
        · next x rest e => rw [e] at h2; exact evK_ok m (Nat.succ_ne_zero _) h1 h h2
end ConPanqueque.Lift.EvalJ

#print axioms ConPanqueque.Lift.EvalJ.evK_ok
