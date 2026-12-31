import ConPanqueque.Lift.Trial.EvalJ
import ConPanqueque.Lift.Trial.PinCv

/-!
# Trial: the basis pins' values

The text of the basis pins (`basT`) makes the constants of con-leche's basis (`cvPins`): the kernel evaluates it.  And the built-in records (`preT`) use only names of high numbers.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.EvalJ ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend

/-- The arguments of `bas_fill`'s calls: row, name, type, number of level parameters, the parameters. -/
def basR : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0, 14, 82, 1, 2, 0), (1, 15, 88, 1, 2, 0), (2, 17, 108, 2, 2, 16), (3, 18, 124, 1, 2, 0), (4, 19, 138, 1, 2, 0), (5, 14, 141, 1, 2, 0), (6, 19, 150, 1, 2, 0), (7, 20, 152, 0, 0, 0), (8, 21, 161, 0, 0, 0), (9, 22, 179, 1, 2, 0), (10, 23, 186, 0, 0, 0), (11, 24, 187, 1, 2, 0), (12, 25, 191, 1, 2, 0), (13, 26, 203, 1, 2, 0), (14, 28, 205, 1, 2, 0), (15, 29, 38, 0, 0, 0), (16, 30, 206, 0, 0, 0), (17, 32, 206, 0, 0, 0), (18, 33, 72, 0, 0, 0), (19, 34, 43, 0, 0, 0), (20, 35, 208, 0, 0, 0), (21, 36, 218, 0, 0, 0), (22, 37, 228, 0, 0, 0), (23, 6, 72, 0, 0, 0)]

/-- The address of a row. -/
def pcvA (k : Nat) : W := 300647841792 + nw k <<< (4 : Nat)

/-- Equality, for the kernel. -/
def eqN : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p s, .str q t => decide (s = t) && eqN p q
  | .num p s, .num q t => decide (s = t) && eqN p q
  | _, _ => false

theorem eqN_ok : ∀ {a b : Name}, eqN a b = true → a = b
  | .anonymous, .anonymous, _ => rfl
  | .str p s, .str q t, h => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [of_decide_eq_true h1, eqN_ok h2]
  | .num p s, .num q t, h => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [of_decide_eq_true h1, eqN_ok h2]
  | .anonymous, .str _ _, h => nomatch h
  | .anonymous, .num _ _, h => nomatch h
  | .str _ _, .anonymous, h => nomatch h
  | .num _ _, .anonymous, h => nomatch h
  | .str _ _, .num _ _, h => nomatch h
  | .num _ _, .str _ _, h => nomatch h

def eqL : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => eqL a b
  | .max a b, .max c d => eqL a c && eqL b d
  | .imax a b, .imax c d => eqL a c && eqL b d
  | .param a, .param b => eqN a b
  | _, _ => false

theorem eqL_ok : ∀ {a b : Level}, eqL a b = true → a = b := by
  intro a b
  fun_induction eqL a b with
  | case1 => exact fun _ => rfl
  | case2 a b ih => exact fun h => by rw [ih h]
  | case3 a b c d i1 i2 => exact fun h => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [i1 h1, i2 h2]
  | case4 a b c d i1 i2 => exact fun h => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [i1 h1, i2 h2]
  | case5 a b => exact fun h => by rw [eqN_ok h]
  | case6 => exact fun h => nomatch h

def eqLs : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => eqL a b && eqLs as bs
  | _, _ => false

theorem eqLs_ok : ∀ {a b : List Level}, eqLs a b = true → a = b := by
  intro a b
  fun_induction eqLs a b with
  | case1 => exact fun _ => rfl
  | case2 a as b bs ih => exact fun h => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [eqL_ok h1, ih h2]
  | case3 => exact fun h => nomatch h

def eqE : Expr → Expr → Bool
  | .bvar a, .bvar b => decide (a = b)
  | .sort a, .sort b => eqL a b
  | .const a us, .const b vs => eqN a b && eqLs us vs
  | .app a b, .app c d => eqE a c && eqE b d
  | .lam a b, .lam c d => eqE a c && eqE b d
  | .forallE a b, .forallE c d => eqE a c && eqE b d
  | _, _ => false

theorem eqE_ok : ∀ {a b : Expr}, eqE a b = true → a = b := by
  intro a b
  fun_induction eqE a b with
  | case1 a b => exact fun h => by rw [of_decide_eq_true h]
  | case2 a b => exact fun h => by rw [eqL_ok h]
  | case3 a us b vs => exact fun h => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [eqN_ok h1, eqLs_ok h2]
  | case4 a b c d i1 i2 => exact fun h => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [i1 h1, i2 h2]
  | case5 a b c d i1 i2 => exact fun h => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [i1 h1, i2 h2]
  | case6 a b c d i1 i2 => exact fun h => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [i1 h1, i2 h2]
  | case7 => exact fun h => nomatch h

/-- The value of a name's number. -/
def nmA (N : List (Nat × Name)) (i : Nat) (n : Name) : Bool := lkK N i fun x => eqN x n

/-- The level parameters. -/
def lpA (N : List (Nat × Name)) : List Nat → List Name → Bool
  | [], [] => true
  | i :: is, n :: ns => nmA N i n && lpA N is ns
  | _, _ => false

/-- Row `r` is right in the tables. -/
def basOk (T : Tbs) (r : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  lkK T.N r.2.1 (fun _ => true) && lkK T.E r.2.2.1 (fun _ => true) &&
  cvPins.all fun x => x.1 != pcvA r.1 || (nmA T.N r.2.1 x.2.name && lkK T.E r.2.2.1 (fun e => eqE e x.2.type) && lpA T.N ([r.2.2.2.2.1, r.2.2.2.2.2].take r.2.2.2.1) x.2.levelParams)

/-- All that `bas_fill` needs. -/
def basC (T : Tbs) : Bool := basR.all (basOk T) && lkK T.N 1 (fun _ => true) && lkK T.N 2 (fun _ => true) && lkK T.N 16 (fun _ => true) && lkK T.E 229 (fun e => eqE e reduceNatDeclPin) && lkK T.E 230 (fun e => eqE e reduceBoolDeclPin)

/-- The tables at the start. -/
def T0 : Tbs := ⟨[(0, .anonymous)], [(0, .zero)], []⟩

set_option maxRecDepth 1000000 in
theorem basV : evK 300 basT T0 basC = true := by decide +kernel

theorem basR_all : ∀ x ∈ cvPins, ∃ r ∈ basR, x.1 = pcvA r.1 := by decide +kernel

/-- The names of a declaration's line have high numbers. -/
def preOk (l : List UInt8) : Bool :=
  match fLine 1000 l with
  | none => false
  | some (.decl (.ind a b c)) => mnB 240000000 a b c
  | some (.decl d) => match cvD d with
    | none => false
    | some cv => (cv.name :: cv.levelParams).all fun u => decide (240000000 ≤ u)
  | some _ => true

/-- All lines of a text. -/
def allL (p : List UInt8 → Bool) : Nat → List UInt8 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | k + 1, c :: l => let (a, b) := cutL (c :: l); p a && allL p k b

theorem cutL_line : ∀ (ln l : List UInt8), (10 : UInt8) ∉ ln → cutL (ln ++ 10 :: l) = (ln, l)
  | [], _, _ => rfl
  | c :: ln, l, h => by
    have hc : ¬ (c == 10) = true := fun e => h (by simp at e; simp [e])
    show (if c == 10 then _ else _) = _
    rw [ite_eq_right hc]; show (match cutL (ln ++ 10 :: l) with | (a, b) => (c :: a, b)) = _; rw [cutL_line ln l fun x => h (.tail _ x)]

theorem allL_ok {p : List UInt8 → Bool} {ln l : List UInt8} (h10 : (10 : UInt8) ∉ ln) : ∀ {rs : List LineRec} {l0 l1 : List UInt8}, LnCut rs l0 l1 → l1 = ln ++ 10 :: l → ∀ {k : Nat}, allL p k l0 = true → p ln = true := by
  have go : ∀ (a b : List UInt8), (10 : UInt8) ∉ a → ∀ {k : Nat}, allL p k (a ++ 10 :: b) = true → p a = true ∧ ∃ k', allL p k' b = true := fun a b ha k h => by
    cases k with
    | zero => cases h
    | succ k =>
      have e : allL p (k + 1) (a ++ 10 :: b) = (p (cutL (a ++ 10 :: b)).1 && allL p k (cutL (a ++ 10 :: b)).2) := by cases a <;> rfl
      rw [e, cutL_line a b ha] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨h1, k, h2⟩
  intro rs l0 l1 hc e
  induction hc with
  | nil => subst e; exact fun h => (go _ _ h10 h).1
  | cons a b _ ih => exact fun h => by obtain ⟨-, k', h'⟩ := go _ _ b h; exact ih e h'

theorem preV : allL preOk 300 preT = true := by decide +kernel

/-- **The built-in records' names have high numbers.** -/
theorem pre_hi {ln : List UInt8} (h : LineOf preT ln) {d : DeclRec} (hd : lineRecord ln = some (.decl d)) {cv : CVRec} (hc : cvD d = some cv) : ∀ u ∈ cv.name :: cv.levelParams, 240000000 ≤ u := by
  obtain ⟨rs, l, h1, h2⟩ := h
  have := allL_ok h2 h1 rfl preV
  unfold preOk at this
  split at this
  · cases this
  · next e =>
    have := (fLine_ok e).symm.trans hd
    cases this; cases hc
  · next d' _ e =>
    obtain rfl : d = d' := by have := (fLine_ok e).symm.trans hd; cases this; rfl
    rw [hc] at this
    exact fun u hu => of_decide_eq_true (List.all_eq_true.1 this u hu)
  · next r x e =>
    exact absurd (Option.some.inj ((fLine_ok e).symm.trans hd)) (x _)

/-- … and so have the names that its blocks mention. -/
theorem pre_mn {ln : List UInt8} (h : LineOf preT ln) {a : List IndTypeRec} {b : List IndCtorRec} {c : List IndRecRec} (hd : lineRecord ln = some (.decl (.ind a b c))) : MnP (fun u => 240000000 ≤ u) a b c := by
  obtain ⟨rs, l, h1, h2⟩ := h
  have := allL_ok h2 h1 rfl preV
  unfold preOk at this
  split at this
  · cases this
  · next a' b' c' e =>
    have := (fLine_ok e).symm.trans hd
    cases this
    exact mnB_ok ‹_›
  · next d' hni e =>
    have := (fLine_ok e).symm.trans hd
    cases this
    exact absurd rfl (hni a b c)
  · next r x e =>
    exact absurd (Option.some.inj ((fLine_ok e).symm.trans hd)) (x _)
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.basV
#print axioms ConPanqueque.Lift.Front.pre_hi
