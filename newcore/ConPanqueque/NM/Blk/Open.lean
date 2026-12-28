import ConPanqueque.NM.Blk.AbsOpen
import ConLeche.Verify.Subst
import ConLeche.Verify.AbstractRange
import ConLeche.Verify.Inductives.TargetAuxFire

/-!
# NM/Blk/Open: a telescope is opened in passes

The program instantiates all binders of a pass at once, con-leche one at a time.  **`instL_cons`**: one more value;
**`openMax`**: as many binders as there are, at most `n`; **`openMax_step`**, **`openMax_open`** (`openPisAtFvars`);
**`instMax`** for given values (`instPisWith`, `targetPiDomsWith`); **`close_range`**: `closeTelescope`/`closeLams` with
one `abstractRange` per domain.
-/

namespace NM.Blk
open ConLeche ConLeche.Expr

/-- **One more value**, for closed values. -/
theorem instL_cons {v : Expr} (hv : v.looseBVarsBounded 0 = true) (ws : List Expr) : ∀ (e : Expr) (k : Nat),
    (e.instantiateLift ws (k + 1)).instantiate1 v k = e.instantiateLift (v :: ws) k := by
  intro e
  induction e with
  | bvar i =>
    intro k
    by_cases h1 : i < k
    · simp only [instantiateLift, show i < k + 1 by omega, h1, ↓reduceIte, instantiate1, show ¬ i = k by omega, show ¬ i > k by omega]
    · by_cases h2 : i = k
      · subst h2
        simp [instantiateLift, instantiate1, liftLooseBVars_eq_self (looseBVarsBounded_mono (Nat.zero_le _) hv)]
      · have h3 : ¬ i < k + 1 := by omega
        by_cases h4 : i - (k + 1) < ws.length
        · have h5 : i - k < (v :: ws).length := by rw [List.length_cons]; omega
          simp only [instantiateLift, h1, h3, ↓reduceIte, h4, h5, ↓reduceDIte]
          have h6 : (v :: ws)[i - k] = ws[i - (k + 1)] := by
            rw [List.getElem_cons, dite_eq_right (by omega)]; rfl
          rw [h6, ← instantiate1Lift_eq_instantiate1 hv]
          have := instantiateLift_lift [v] k ws[i - (k + 1)] 0
          rw [show [v] = [] ++ [v] from rfl, instantiateLift_snoc, instantiateLift_nil] at this
          exact this
        · have h5 : ¬ i - k < ws.length + 1 := by omega
          simp only [instantiateLift, h1, h3, ↓reduceIte, h4, List.length_cons, h5, ↓reduceDIte, instantiate1]
          simp only [show ¬ i - ws.length = k by omega, show i - ws.length > k by omega, ↓reduceIte, bvar.injEq]
          omega
  | lam t b iht ihb => intro k; simp only [instantiateLift, instantiate1, iht k, ihb (k + 1)]
  | forallE t b iht ihb => intro k; simp only [instantiateLift, instantiate1, iht k, ihb (k + 1)]
  | letE t w b iht ihw ihb => intro k; simp only [instantiateLift, instantiate1, iht k, ihw k, ihb (k + 1)]
  | app f a ihf iha => intro k; simp only [instantiateLift, instantiate1, ihf k, iha k]
  | proj s i e ih => intro k; simp only [instantiateLift, instantiate1, ih k]
  | sort | const | lit | fvar => intro k; rfl

/-- **The innermost value first**, for a closed one. -/
theorem instL_first {v : Expr} (hv : v.bvarBound = 0) (ws : List Expr) : ∀ (e : Expr) (k : Nat),
    (e.instantiate1 v k).instantiateLift ws k = e.instantiateLift (v :: ws) k := by
  have hv' : v.looseBVarsBounded 0 = true := looseBVarsBounded_iff.mpr (Nat.le_of_eq hv)
  intro e
  induction e with
  | bvar i =>
    intro k
    by_cases h1 : i = k
    · subst h1
      simp [instantiateLift, instantiate1, instantiateLift_of_bvarBound_le ws v i (by omega), liftLooseBVars_eq_self (looseBVarsBounded_mono (Nat.zero_le _) hv')]
    · by_cases h2 : i < k
      · simp only [instantiateLift, h2, ↓reduceIte, instantiate1, h1, show ¬ i > k by omega]
      · simp only [instantiate1, h1, ↓reduceIte, show i > k by omega]
        by_cases h4 : i - 1 - k < ws.length
        · have h5 : i - k < (v :: ws).length := by rw [List.length_cons]; omega
          simp only [instantiateLift, h2, show ¬ i - 1 < k by omega, ↓reduceIte, h4, h5, ↓reduceDIte]
          have h6 : (v :: ws)[i - k] = ws[i - 1 - k] := by
            rw [List.getElem_cons, dite_eq_right (by omega)]
            congr 1; omega
          rw [h6]
        · have h5 : ¬ i - k < ws.length + 1 := by omega
          simp only [instantiateLift, h2, show ¬ i - 1 < k by omega, ↓reduceIte, h4, h5, ↓reduceDIte, List.length_cons, bvar.injEq]
          omega
  | lam t b iht ihb => intro k; simp only [instantiateLift, instantiate1, iht k, ihb (k + 1)]
  | forallE t b iht ihb => intro k; simp only [instantiateLift, instantiate1, iht k, ihb (k + 1)]
  | letE t w b iht ihw ihb => intro k; simp only [instantiateLift, instantiate1, iht k, ihw k, ihb (k + 1)]
  | app f a ihf iha => intro k; simp only [instantiateLift, instantiate1, ihf k, iha k]
  | proj s i e ih => intro k; simp only [instantiateLift, instantiate1, ih k]
  | sort | const | lit | fvar => intro k; rfl

/-- **`dropVars`** in one pass. -/
theorem dropVars_eq : ∀ (n : Nat) (e : Expr), e.dropVars n = e.instantiateLift (List.replicate n (.sort .zero))
  | 0, e => (instantiateLift_nil e 0).symm
  | n + 1, e => by rw [dropVars, dropVars_eq n, instL_first rfl]; rfl

theorem forallE_inst (A B : Expr) (ws : List Expr) (k : Nat) : (Expr.forallE A B).instantiateLift ws k = .forallE (A.instantiateLift ws k) (B.instantiateLift ws (k + 1)) := by rw [instantiateLift]

/-! ### Fresh variables -/

/-- **At most `n` binders are opened** at the variables from `i` on. -/
def openMax : Nat → Expr → Nat → List Expr × Expr
  | n + 1, .forallE d b, i => ((.fvar i d) :: (openMax n (b.instantiate1 (.fvar i d)) (i + 1)).1, (openMax n (b.instantiate1 (.fvar i d)) (i + 1)).2)
  | _, e, _ => ([], e)

theorem openMax_zero (e : Expr) (i : Nat) : openMax 0 e i = ([], e) := by cases e <;> rfl

theorem openMax_not {e : Expr} (h : ∀ d b, e ≠ .forallE d b) (n i : Nat) : openMax n e i = ([], e) := by
  cases n with
  | zero => exact openMax_zero e i
  | succ n =>
    cases e with
    | forallE d b => exact absurd rfl (h d b)
    | _ => rfl

theorem openMax_len : ∀ (n : Nat) (e : Expr) (i : Nat), (openMax n e i).1.length ≤ n
  | 0, e, i => by rw [openMax_zero]; exact Nat.le_refl _
  | n + 1, .forallE d b, i => Nat.succ_le_succ (openMax_len n _ _)
  | n + 1, .bvar _, _ | n + 1, .sort _, _ | n + 1, .const _ _, _ | n + 1, .app _ _, _ | n + 1, .lam _ _, _ | n + 1, .letE _ _ _, _ | n + 1, .lit _, _ | n + 1, .proj _ _ _, _ | n + 1, .fvar _ _, _ => Nat.zero_le _

/-- **`openPisAtFvars`**: all `n`, or nothing. -/
theorem openMax_open : ∀ (n : Nat) (e : Expr) (i : Nat), openPisAtFvars n e i = if (openMax n e i).1.length = n then some (openMax n e i) else none
  | 0, e, i => by rw [openMax_zero, openPisAtFvars]; rfl
  | n + 1, .forallE d b, i => by
    rw [openPisAtFvars]
    show (match openPisAtFvars n (b.instantiate1 (.fvar i d)) (i + 1) with | some (fvs, e) => some (Expr.fvar i d :: fvs, e) | none => none) = _
    rw [openMax_open n]
    show _ = if (openMax n (b.instantiate1 (.fvar i d)) (i + 1)).1.length + 1 = n + 1 then some _ else none
    by_cases h : (openMax n (b.instantiate1 (.fvar i d)) (i + 1)).1.length = n
    · rw [ite_eq_left h, ite_eq_left (congrArg Nat.succ h)]; rfl
    · rw [ite_eq_right h, ite_eq_right fun q => h (Nat.succ.inj q)]
  | n + 1, .bvar _, _ | n + 1, .sort _, _ | n + 1, .const _ _, _ | n + 1, .app _ _, _ | n + 1, .lam _ _, _ | n + 1, .letE _ _ _, _ | n + 1, .lit _, _ | n + 1, .proj _ _ _, _ | n + 1, .fvar _ _, _ => rfl

/-- **One binder of a pass**: `ws` are the variables of the pass so far, innermost first. -/
theorem openMax_step (n : Nat) (A B : Expr) (ws : List Expr) (i : Nat) :
    openMax (n + 1) ((Expr.forallE A B).instantiateLift ws) i =
      ((Expr.fvar i (A.instantiateLift ws)) :: (openMax n (B.instantiateLift (.fvar i (A.instantiateLift ws) :: ws)) (i + 1)).1, (openMax n (B.instantiateLift (.fvar i (A.instantiateLift ws) :: ws)) (i + 1)).2) := by
  rw [forallE_inst]
  show ((Expr.fvar i _) :: _, _) = _
  rw [instL_cons (v := .fvar i (A.instantiateLift ws)) rfl]

/-! ### Given values -/

/-- **The domains and the body at given values.** -/
def instMax : List Expr → Expr → Option (List Expr × Expr)
  | [], e => some ([], e)
  | a :: as, .forallE d b => (instMax as (b.instantiate1 a)).map fun r => (d :: r.1, r.2)
  | _ :: _, _ => none

theorem instMax_with : ∀ (as : List Expr) (e : Expr), instPisWith as e = (instMax as e).map (·.2)
  | [], _ => by rw [instPisWith, instMax]; rfl
  | a :: as, .forallE d b => by
    rw [instPisWith, instMax, instMax_with as]
    cases instMax as (b.instantiate1 a) <;> rfl
  | _ :: _, .bvar _ | _ :: _, .sort _ | _ :: _, .const _ _ | _ :: _, .app _ _ | _ :: _, .lam _ _ | _ :: _, .letE _ _ _ | _ :: _, .lit _ | _ :: _, .proj _ _ _ | _ :: _, .fvar _ _ => rfl

theorem instMax_doms : ∀ (as : List Expr) (e : Expr), targetPiDomsWith as e = (instMax as e).map (·.1)
  | [], _ => by rw [targetPiDomsWith, instMax]; rfl
  | a :: as, .forallE d b => by
    rw [targetPiDomsWith, instMax, instMax_doms as]
    cases instMax as (b.instantiate1 a) <;> rfl
  | _ :: _, .bvar _ | _ :: _, .sort _ | _ :: _, .const _ _ | _ :: _, .app _ _ | _ :: _, .lam _ _ | _ :: _, .letE _ _ _ | _ :: _, .lit _ | _ :: _, .proj _ _ _ | _ :: _, .fvar _ _ => rfl

theorem instMax_not {e : Expr} (h : ∀ d b, e ≠ .forallE d b) (a : Expr) (as : List Expr) : instMax (a :: as) e = none := by
  cases e with
  | forallE d b => exact absurd rfl (h d b)
  | _ => rfl

theorem instMax_step {a : Expr} (ha : a.looseBVarsBounded 0 = true) (as : List Expr) (A B : Expr) (ws : List Expr) :
    instMax (a :: as) ((Expr.forallE A B).instantiateLift ws) = (instMax as (B.instantiateLift (a :: ws))).map fun r => (A.instantiateLift ws :: r.1, r.2) := by
  rw [forallE_inst, instMax, instL_cons ha]

/-! ### Closing -/

/-- The domains of a telescope over a body that is closed already. -/
def closeB' (mk : Expr → Expr → Expr) (i : Nat) : List Expr → Nat → Expr → Expr
  | [], _, r => r
  | d :: ds, m, r => mk (d.abstractRange i m) (closeB' mk i ds (m + 1) r)

/-- A telescope closed over the variables from `i` on, with one abstraction per domain: `m` binders stand above. -/
def closeB (mk : Expr → Expr → Expr) (i : Nat) : List Expr → Nat → Expr → Expr
  | [], m, body => body.abstractRange i m
  | d :: ds, m, body => mk (d.abstractRange i m) (closeB mk i ds (m + 1) body)

theorem closeT_abs (i : Nat) (body : Expr) : ∀ (ds : List Expr) (m : Nat), (closeTelescope ds (i + m) body).abstractRange i m 0 = closeB .forallE i ds m body
  | [], m => rfl
  | d :: ds, m => by
    rw [closeTelescope, Expr.abstractRange, closeB, ← closeT_abs i body ds (m + 1), abstractRange_succ]; rfl

theorem closeL_abs (i : Nat) (body : Expr) : ∀ (ds : List Expr) (m : Nat), (closeLams ds (i + m) body).abstractRange i m 0 = closeB .lam i ds m body
  | [], m => rfl
  | d :: ds, m => by
    rw [closeLams, Expr.abstractRange, closeB, ← closeL_abs i body ds (m + 1), abstractRange_succ]; rfl

/-- **`closeTelescope`.** -/
theorem close_range (ds : List Expr) (i : Nat) (body : Expr) : closeTelescope ds i body = closeB .forallE i ds 0 body := by
  rw [← closeT_abs, abstractRange_zero]; rfl

/-- **`closeLams`.** -/
theorem closeL_range (ds : List Expr) (i : Nat) (body : Expr) : closeLams ds i body = closeB .lam i ds 0 body := by
  rw [← closeL_abs, abstractRange_zero]; rfl

/-- The body first. -/
theorem closeB_eq (mk : Expr → Expr → Expr) (i : Nat) (body : Expr) : ∀ (ds : List Expr) (m : Nat), closeB mk i ds m body = closeB' mk i ds m (body.abstractRange i (m + ds.length))
  | [], m => rfl
  | e :: ds, m => by rw [closeB, closeB_eq mk i body ds (m + 1), closeB', List.length_cons, show m + 1 + ds.length = m + (ds.length + 1) by omega]

/-- **Then the domains from the inner end**: one step of the program's loop. -/
theorem closeB'_snoc (mk : Expr → Expr → Expr) (i : Nat) (d r : Expr) : ∀ (ds : List Expr) (m : Nat), closeB' mk i (ds ++ [d]) m r = closeB' mk i ds m (mk (d.abstractRange i (m + ds.length)) r)
  | [], m => rfl
  | e :: ds, m => by rw [List.cons_append, closeB', closeB'_snoc mk i d r ds (m + 1), closeB', List.length_cons, show m + 1 + ds.length = m + (ds.length + 1) by omega]
end NM.Blk
#print axioms NM.Blk.openMax_open
#print axioms NM.Blk.openMax_step
#print axioms NM.Blk.instMax_step
#print axioms NM.Blk.closeB'_snoc
#print axioms NM.Blk.close_range
