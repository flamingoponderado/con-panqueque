import ConPanqueque.NM.ConvEta
import ConPanqueque.NM.ClosCongr

/-!
# NM/Conv: conversion of the memo-free machine, and the closed knot

`convT O env n a b A` compares two values at an optional type, over the oracle `O` of the fuel
level below (whose `isProof` is one-sided proof irrelevance); `lazyM` is the `lazy_delta` loop
and `convUM` the unconditional comparison; all three over one fuel.  `conv_sound`: sound at
every fuel and every depth, relative to an oracle sound at every depth.

`convM O env k` is the oracle's `conv` field; with it `oracleAt_sound` closes the knot:
`machineOracle env k` is sound at every depth with NO abstract component, and the per-operation
theorems of the concrete machine at fuel level `k` follow (`nm_whnf_sound`, `nm_infer_sound`,
`nm_check_sound`, `nm_conv_sound`, `nm_ensureSort_sound`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

section Machine
variable (O : Oracle) (env : Env)

mutual
/-- **`conv_t`/`conv_main`**, without memo: identity, closure congruence (`sameClos`), one-sided
proof irrelevance on the unreduced left side, cheap `whnf_core` of both sides, `lazy_delta`. -/
def convT : Nat → Val → Val → Option Val → Option Bool
  | 0, _, _, _ => none
  | n + 1, a, b, A =>
    if a = b then some true
    else
      match sameClos (inferM O env n) O.isProof (convUM n) a b with
      | none => none
      | some true => some true
      | some false =>
        match O.isProof a with
        | none => none
        | some true => some true
        | some false =>
          match whnfCoreM O env n true a, whnfCoreM O env n true b with
          | some a₁, some b₁ => lazyM n a₁ b₁ A
          | _, _ => none
/-- **`lazy_delta`**, one round per unit of fuel. -/
def lazyM : Nat → Val → Val → Option Val → Option Bool
  | 0, _, _, _ => none
  | n + 1, a, b, A =>
    lazyStep env (convT n) (lazyM n) (convUM n)
      (moreStep env (convT n) (convUM n) (whnfM O env n) (applyAllM O env n) (inferM O env n)
        (checkM O env n) (inferIOM O env n)) (whnfM O env n)
      (whnfCoreM O env n true) (whnfCoreM O env n false) (applyAllM O env n) (inferM O env n)
      a b A
/-- **The unconditional comparison** (an untyped comparison that met a λ). -/
def convUM : Nat → Val → Val → Option Bool
  | 0, _, _ => none
  | n + 1, a, b => convUStep (convT n) (convUM n) (inferM O env n) (checkM O env n) a b
end

/-- **`conv`**: the oracle's field at fuel `k`, over the oracle of the level below. -/
def convM (k : Nat) (a b : Val) : Option Bool := convT O env k a b none

end Machine

/-- **Conversion is sound**, at every fuel and at every depth, relative to an oracle sound at
every depth. -/
theorem conv_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d) : ∀ n : Nat,
    (∀ d, TCvFn m d (convT O env n)) ∧ (∀ d, TCvFn m d (lazyM O env n)) ∧
      (∀ d, UFn m d (convUM O env n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun d a b A _ _ _ h => ?_, fun d a b A _ _ _ h => ?_, fun d a b _ _ h => ?_⟩
    · rw [convT] at h; exact nomatch h
    · rw [lazyM] at h; exact nomatch h
    · rw [convUM] at h; exact nomatch h
  | succ n ih =>
    obtain ⟨ihT, ihL, ihU⟩ := ih
    have hmach := fun d => machine_sound m d hin (hO d) n
    have hinf := infer_check_sound m hin hO n
    refine ⟨fun d a b A ha hb hA h => ?_, fun d => ?_, fun d => ?_⟩
    · rw [convT] at h
      split at h
      · rename_i he
        subst he
        exact ConvAt.tc (fun φ => DefEq.refl_sound) _
      · split at h
        · exact nomatch h
        · rename_i hsc
          exact (sameClos_sound m (hinf.1 d) (fun v hv hp => (hO d).isProof hv hp) (ihU d) ha hb
            hsc).tc _
        · split at h
          · exact nomatch h
          · rename_i hp
            exact ((hO d).isProof ha hp).tc _ _
          · split at h
            · rename_i a₁ b₁ ha₁ hb₁
              obtain ⟨hra, haG⟩ := (hmach d).2.1 true a a₁ ha ha₁
              obtain ⟨hrb, hbG⟩ := (hmach d).2.1 true b b₁ hb hb₁
              exact TcAt.red hra hrb (ihL d a₁ b₁ A haG hbG hA h)
            · exact nomatch h
    · have := lazyStep_sound m hin (cv := convT O env n) (loop := lazyM O env n)
        (more := moreStep env (convT O env n) (convUM O env n) (whnfM O env n) (applyAllM O env n)
          (inferM O env n) (checkM O env n) (inferIOM O env n)) (cu := convUM O env n) (wh := whnfM O env n)
        (wc := whnfCoreM O env n true) (wcf := whnfCoreM O env n false)
        (ap := applyAllM O env n) (inf := inferM O env n) (d := d) ihT (ihL d) (ihU d)
        (moreStep_fn m ihT (ihU d) (fun d => (hmach d).2.2) (fun d => (hmach d).1) hinf.1 (hinf.2 d)
          (inferIO_sound m hin hO n d)) (fun d => (hmach d).2.2) ((hmach d).2.1 true) ((hmach d).2.1 false)
        (fun d => (hmach d).1) (hinf.1 d)
      intro a b A ha hb hA h
      rw [lazyM] at h
      exact this a b A ha hb hA h
    · intro a b ha hb h
      rw [convUM] at h
      exact convUStep_sound m ihT ihU (hinf.1 d) (hinf.2 d) a b ha hb h

/-- The oracle's contract for `convM`. -/
theorem convM_fn {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) (k : Nat)
    (O : Oracle) (hO : ∀ d, O.Sound m d) (d : Nat) : ConvFn m d (convM O env k) :=
  fun _ _ ha hb h => ((conv_sound m hin hO k).1 d).conv ha hb h

/-! ## The closed knot -/

/-- **The machine's oracle at fuel level `k`**: every field concrete. -/
def machineOracle (env : Env) : Nat → Oracle := oracleAt env fun k O => convM O env k

/-- **The knot is closed**: at every fuel level and every depth the machine's oracle is sound;
nothing is assumed of any operation. -/
theorem machineOracle_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (k d : Nat) : (machineOracle env k).Sound m d :=
  oracleAt_sound m hin (convM_fn m hin) k d

/-! ## The operations of the concrete machine at fuel level `k` (own fuel `n`) -/

theorem nm_whnf_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {k n : Nat}
    {v r : Val} (hv : v.GoodAt env d) (h : whnfM (machineOracle env k) env n v = some r) :
    RedAt m.M d v.rb r.rb ∧ r.GoodAt env d :=
  whnf_sound m hin (machineOracle_sound m hin k d) hv h

theorem nm_infer_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {k n : Nat}
    {v : Val} {T : TVal} (hv : v.GoodAt env d)
    (h : inferM (machineOracle env k) env n v = some T) : TClaim m.M d v.rb T ∧ T.GoodAt env d :=
  inferM_sound m hin (machineOracle_sound m hin k) hv h

theorem nm_check_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {k n : Nat}
    {a A : Val} (ha : a.GoodAt env d) (hA : A.GoodAt env d)
    (h : checkValM (machineOracle env k) env n a A = some true) : ChkAt m.M d a.rb A.rb :=
  (stepOracle_sound m hin (machineOracle_sound m hin k) (cv := fun _ _ => none)
    (fun _ _ _ _ _ h => nomatch h) n d).check ha hA h

theorem nm_conv_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {k n : Nat}
    {a b : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d)
    (h : convM (machineOracle env k) env n a b = some true) : ConvAt m.M d a.rb b.rb :=
  convM_fn m hin n _ (machineOracle_sound m hin k) d a b ha hb h

/-- Conversion at a type both sides are known to lie in. -/
theorem nm_convT_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {k n : Nat}
    {a b T : Val} (ha : a.GoodAt env d) (hb : b.GoodAt env d) (hT : T.GoodAt env d)
    (h : convT (machineOracle env k) env n a b (some T) = some true) (φ : Name → Nat) :
    DefEqExpandSem m.M φ d a.rb b.rb T.rb :=
  ((conv_sound m hin (machineOracle_sound m hin k) n).1 d).typed ha hb hT h φ

theorem nm_ensureSort_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {k n : Nat} {t : Val} {u : Level} (ht : ∀ d, t.GoodAt env d)
    (h : whnfM (machineOracle env k) env n t = some (.sort u)) :
    ∀ φ d, RedSem m.M φ d t.rb (.sort u) :=
  ensureSortTop_sound m hin (machineOracle_sound m hin k) ht h

end NM

#print axioms NM.conv_sound
#print axioms NM.machineOracle_sound
#print axioms NM.nm_whnf_sound
#print axioms NM.nm_infer_sound
#print axioms NM.nm_check_sound
#print axioms NM.nm_conv_sound
#print axioms NM.nm_ensureSort_sound
