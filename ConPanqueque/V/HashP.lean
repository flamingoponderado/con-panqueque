import ConPanqueque.V.Key
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic

/-!
# The key hash, computed in place or given

`hashP false` is `hashLoop`. `hashP true` takes the key's hash from the local `whx`, where a caller that
already walked the key words (a literal's fused copy loop) left it: `wh := whx; wg := 0`.
`hashP_spec` concludes exactly as `hashLoop_spec` (with `wa`, `wn` at their start values when given), so a
probe or an intern runs either the same way; `HxOK hm t xs` is the extra input of the given case.
-/

namespace ConPanqueque.V

def lHx := ofString "whx"

def hashGiven : ProgHOL 64 :=
  .seq (.assign .local lWh (vv lHx)) (.assign .local lWg (.const 0))

def hashP : Bool → ProgHOL 64
  | false => hashLoop
  | true => hashGiven

/-- In the given case, `whx` holds the key's hash. -/
def HxOK {σ : Type} (hm : Bool) (t : PanSemStateFiniteExact 64 σ) (xs : List (BitVec 64)) : Prop :=
  hm = true → t.locals.lookup lHx = some (.val (.word (hashW xs)))

theorem hxOK_none {σ : Type} (t : PanSemStateFiniteExact 64 σ) (xs : List (BitVec 64)) : HxOK false t xs :=
  fun h => by cases h

theorem hxOK_congr {σ : Type} {hm : Bool} {t u : PanSemStateFiniteExact 64 σ} {xs : List (BitVec 64)}
    (h : HxOK hm t xs) (hl : u.locals.lookup lHx = t.locals.lookup lHx) : HxOK hm u xs :=
  fun e => by rw [hl]; exact h e

section
variable {σ : Type}

theorem hashP_spec (hm : Bool) (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (xs : List (BitVec 64))
    (hL : xs.length < 2 ^ 64) (hA : Words t A xs)
    (la : t.locals.lookup lWa = some (.val (.word A)))
    (ln : t.locals.lookup lWn = some (.val (.word (BitVec.ofNat 64 xs.length))))
    (lh : t.locals.lookup lWh = some (.val (.word 0))) (lg : t.locals.lookup lWg = some (.val (.word 1)))
    (hx : HxOK hm t xs) :
    Stop (evaluateHOLFiniteState t (hashP hm)).1 ∨ ((evaluateHOLFiniteState t (hashP hm)).1 = none ∧
      HI t A xs (evaluateHOLFiniteState t (hashP hm)).2 ∧
      (evaluateHOLFiniteState t (hashP hm)).2.locals.lookup lWh = some (.val (.word (hashW xs)))) := by
  cases hm
  · exact hashLoop_spec t A xs hL hA la ln lh lg
  · right
    show (evaluateHOLFiniteState t hashGiven).1 = none ∧ HI t A xs (evaluateHOLFiniteState t hashGiven).2 ∧
      (evaluateHOLFiniteState t hashGiven).2.locals.lookup lWh = some (.val (.word (hashW xs)))
    unfold hashGiven
    rw [seq_normal _ (ConsLoop.assign_local t lWh (vv lHx) (hashW xs) 0 (eval_vv t lHx _ (hx rfl)) lh)]
    let t1 := setVarHOLFinite lWh (.val (.word (hashW xs))) t
    rw [ConsLoop.assign_local t1 lWg (.const 0) 0 1 (eval_const t1 0) (by lk [t1]; exact lg)]
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun y a1 a2 a3 a4 => by lk [t1], 0, Nat.zero_le _,
      by lk [t1]; simpa using la, by lk [t1]; rw [Nat.sub_zero]; exact ln, Or.inr ⟨by lk [t1], by lk [t1]⟩⟩, by lk [t1]⟩

end

end ConPanqueque.V
