import ConPanqueque.Lift.Mem

/-!
# Lift kit, part 2: locals and expressions

Locals of a lifted body are a list of words `vs`, read through the static list of names `ns`
(innermost declaration first): `idx ns x` is the position of `x`, computed when a concrete body
is normalised, so that what remains at run time is `vs.getD i 0`.  `envOf ns vs` is the Pancake
locals map they denote.

`evalE` is the expression evaluator on that representation.  It is total on the *word
fragment* `WfE` (no structs, no Pancake global variables, loads of one word): on that fragment
it equals Flapjack's `evalHOLExact`, including where that fails (`evalE_sound`).
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

/-- Position of the innermost declaration of `x`. -/
def idx : List MlS → MlS → Option Nat
  | [], _ => none
  | y :: ns, x => if x = y then some 0 else (idx ns x).map (· + 1)

def look (ns : List MlS) (vs : List W) (x : MlS) : Option W := (idx ns x).map (fun i => vs.getD i 0)

/-- A word as a Pancake value. -/
abbrev wv (w : W) : ValueHOL 64 := .val (.word w)

theorem idx_mem {ns : List MlS} {x : MlS} (h : idx ns x ≠ none) : x ∈ ns := by
  induction ns with
  | nil => simp [idx] at h
  | cons y ns ih =>
    by_cases hx : x = y
    · simp [hx]
    · simp only [idx, hx, ite_false] at h
      exact List.mem_cons_of_mem _ (ih (by intro h0; simp [h0] at h))

theorem idx_lt {ns : List MlS} {x : MlS} {i : Nat} (h : idx ns x = some i) : i < ns.length := by
  induction ns generalizing i with
  | nil => simp [idx] at h
  | cons y ns ih =>
    by_cases hx : x = y
    · simp only [idx, hx, ite_true, Option.some.injEq] at h; subst h; simp
    · simp only [idx, hx, ite_false] at h
      cases h' : idx ns x with
      | none => simp [h'] at h
      | some j => simp only [h', Option.map_some, Option.some.injEq] at h; subst h
                  have := ih h'; simp; omega

/-- The Pancake locals denoted by names and values. -/
def envOf (ns : List MlS) (vs : List W) : HolFiniteMapExact MlS (ValueHOL 64) where
  lookup x := (look ns vs x).map wv
  finiteSupport := ⟨ns, fun x h => idx_mem (by intro h0; simp [look, h0] at h)⟩

@[simp] theorem envOf_lookup (ns : List MlS) (vs : List W) (x : MlS) :
    (envOf ns vs).lookup x = (look ns vs x).map wv := rfl

/-! ## The word fragment of expressions -/

mutual
  def WfE : ExpHOL 64 → Bool
    | .const _ => true
    | .var k _ => k == .local
    | .load sh a => (match sh with | .one => true | _ => false) && WfE a
    | .load32 a => WfE a
    | .loadByte a => WfE a
    | .op _ as => WfEs as
    | .panop _ as => WfEs as
    | .cmp _ a b => WfE a && WfE b
    | .shift _ a b => WfE a && WfE b
    | .baseAddr => true
    | .topAddr => true
    | .bytesInWord => true
    | _ => false
  def WfEs : List (ExpHOL 64) → Bool
    | [] => true
    | e :: es => WfE e && WfEs es
end

mutual
  /-- Value of an expression of the word fragment; `none` where the semantics errs. -/
  noncomputable def evalE (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) : ExpHOL 64 → Option W
    | .const w => some w
    | .var _ x => look ns vs x
    | .load _ a => (evalE C ns vs s a).bind (ld64 C s.mem)
    | .load32 a => (evalE C ns vs s a).bind (ld32 C s.mem)
    | .loadByte a => (evalE C ns vs s a).bind (ld8 C s.mem)
    | .op o as => (evalEs C ns vs s as).bind (wordOpHOL o)
    | .panop o as => (evalEs C ns vs s as).bind (panOpHOL o)
    | .cmp o a b => (evalE C ns vs s a).bind fun x => (evalE C ns vs s b).bind fun y =>
        some (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL o x y then 1 else 0)
    | .shift o a b => (evalE C ns vs s a).bind fun x => (evalE C ns vs s b).bind fun y =>
        wordShiftHOL o x y.toNat
    | .baseAddr => some C.base
    | .topAddr => some C.top
    | .bytesInWord => some 8
    | _ => none
  noncomputable def evalEs (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) :
      List (ExpHOL 64) → Option (List W)
    | [] => some []
    | e :: es => (evalE C ns vs s e).bind fun x => (evalEs C ns vs s es).bind fun xs => some (x :: xs)
end

/-- Flapjack's evaluator at a state of the form `mk`. -/
noncomputable abbrev EV (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (e : ExpHOL 64) :
    Option (ValueHOL 64) :=
  @evalHOLExact 64 σ _ (mk C (envOf ns vs) s).toExact (fun _ => Classical.propDecidable _) e

noncomputable abbrev EVs (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) (es : List (ExpHOL 64)) :
    Option (List (ValueHOL 64)) :=
  @evalListHOLExact 64 σ _ (mk C (envOf ns vs) s).toExact (fun _ => Classical.propDecidable _) es

theorem all_wv (ws : List W) : (ws.map wv).all valueIsWord = true := by
  induction ws <;> simp_all [valueIsWord]

theorem map_valueWord_wv (ws : List W) : (ws.map wv).map valueWord = ws := by
  induction ws <;> simp_all [valueWord]

mutual
  theorem evalE_sound (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) :
      ∀ e, WfE e = true → EV C ns vs s e = (evalE C ns vs s e).map wv
    | .const w, _ => by simp [EV, evalHOLExact, evalE]
    | .var k x, h => by
        have hk : k = .local := by simpa [WfE] using h
        subst hk; simp [EV, evalHOLExact, evalE, mk]
    | .load sh a, h => by
        obtain ⟨h1, h2⟩ : sh = .one ∧ WfE a = true := by
          cases sh <;> simp_all [WfE]
        subst h1
        have ih := evalE_sound C ns vs s a h2
        simp only [EV] at ih
        simp only [EV, evalHOLExact, evalE, ih, isWfShapeExactHOL, ite_true]
        cases evalE C ns vs s a with
        | none => simp
        | some w =>
          by_cases hd : C.dom w = true <;>
            (simp only [Option.map_some]; rw [memLoadHOLExact]; simp [mk, ld64, hd, wrapM])
    | .load32 a, h => by
        have ih := evalE_sound C ns vs s a (by simpa [WfE] using h)
        simp only [EV] at ih
        simp only [EV, evalHOLExact, evalE, ih]
        cases evalE C ns vs s a with
        | none => simp
        | some w => simp only [Option.map_some, Option.bind_some, ld32_def, Option.map_map]; rfl
    | .loadByte a, h => by
        have ih := evalE_sound C ns vs s a (by simpa [WfE] using h)
        simp only [EV] at ih
        simp only [EV, evalHOLExact, evalE, ih]
        cases evalE C ns vs s a with
        | none => simp
        | some w => simp only [Option.map_some, Option.bind_some, ld8_def, Option.map_map]; rfl
    | .op o as, h => by
        have ih := evalEs_sound C ns vs s as (by simpa [WfE] using h)
        simp only [EVs] at ih
        simp only [EV, evalHOLExact, evalE, ih]
        cases evalEs C ns vs s as with
        | none => simp
        | some ws => simp only [Option.map_some, all_wv, map_valueWord_wv, ite_true]; rfl
    | .panop o as, h => by
        have ih := evalEs_sound C ns vs s as (by simpa [WfE] using h)
        simp only [EVs] at ih
        simp only [EV, evalHOLExact, evalE, ih]
        cases evalEs C ns vs s as with
        | none => simp
        | some ws => simp only [Option.map_some, all_wv, map_valueWord_wv, ite_true]; rfl
    | .cmp o a b, h => by
        have hw : WfE a = true ∧ WfE b = true := by simpa [WfE] using h
        have iha := evalE_sound C ns vs s a hw.1
        have ihb := evalE_sound C ns vs s b hw.2
        simp only [EV] at iha ihb
        simp only [EV, evalHOLExact, evalE, iha, ihb]
        cases evalE C ns vs s a <;> cases evalE C ns vs s b <;> simp
    | .shift o a b, h => by
        have hw : WfE a = true ∧ WfE b = true := by simpa [WfE] using h
        have iha := evalE_sound C ns vs s a hw.1
        have ihb := evalE_sound C ns vs s b hw.2
        simp only [EV] at iha ihb
        simp only [EV, evalHOLExact, evalE, iha, ihb]
        cases evalE C ns vs s a <;> cases evalE C ns vs s b <;> simp
    | .baseAddr, _ => by simp [EV, evalHOLExact, evalE, mk]
    | .topAddr, _ => by simp [EV, evalHOLExact, evalE, mk]
    | .bytesInWord, _ => by simp [EV, evalHOLExact, evalE, bytesInWordHOL]
    | .rstruct _, h => by simp [WfE] at h
    | .rfield _ _, h => by simp [WfE] at h
    | .nstruct _ _, h => by simp [WfE] at h
    | .nfield _ _, h => by simp [WfE] at h
  theorem evalEs_sound (C : Ctx) (ns : List MlS) (vs : List W) (s : St σ) :
      ∀ es, WfEs es = true → EVs C ns vs s es = (evalEs C ns vs s es).map (·.map wv)
    | [], _ => by simp [EVs, evalListHOLExact, evalEs]
    | e :: es, h => by
        have hw : WfE e = true ∧ WfEs es = true := by simpa [WfEs] using h
        have ih1 := evalE_sound C ns vs s e hw.1
        have ih2 := evalEs_sound C ns vs s es hw.2
        simp only [EV, EVs] at ih1 ih2
        simp only [EVs, evalListHOLExact, evalEs, ih1, ih2]
        cases evalE C ns vs s e <;> cases evalEs C ns vs s es <;> simp
end

end ConPanqueque.Lift
