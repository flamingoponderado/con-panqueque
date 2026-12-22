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

/-- The probe hash `h` of key words `xs`: in the given case, `whx` holds it; else it is `hashW xs`, the hash
`hashLoop` computes. -/
def HxOK {σ : Type} (hm : Bool) (t : PanSemStateFiniteExact 64 σ) (xs : List (BitVec 64)) (h : BitVec 64) : Prop :=
  (hm = true → t.locals.lookup lHx = some (.val (.word h))) ∧ (hm = false → h = hashW xs)

theorem hxOK_none {σ : Type} (t : PanSemStateFiniteExact 64 σ) (xs : List (BitVec 64)) : HxOK false t xs (hashW xs) :=
  ⟨fun h => (by cases h), fun _ => rfl⟩

theorem hxOK_congr {σ : Type} {hm : Bool} {t u : PanSemStateFiniteExact 64 σ} {xs : List (BitVec 64)} {h : BitVec 64}
    (hx : HxOK hm t xs h) (hl : u.locals.lookup lHx = t.locals.lookup lHx) : HxOK hm u xs h :=
  ⟨fun e => by rw [hl]; exact hx.1 e, hx.2⟩

/-- What `hashP` keeps (`HI` without the hash value: a given hash need not be `hashW` of the words). -/
def HIg {σ : Type} (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (xs : List (BitVec 64))
    (u : PanSemStateFiniteExact 64 σ) : Prop :=
  u.memory = t.memory ∧ u.memaddrs = t.memaddrs ∧ u.code = t.code ∧ u.globals = t.globals ∧
  u.topAddr = t.topAddr ∧
  (∀ y, y ≠ lWa → y ≠ lWn → y ≠ lWh → y ≠ lWg → u.locals.lookup y = t.locals.lookup y) ∧
  ∃ k, k ≤ xs.length ∧ u.locals.lookup lWa = some (.val (.word (A + BitVec.ofNat 64 (8 * k)))) ∧
    u.locals.lookup lWn = some (.val (.word (BitVec.ofNat 64 (xs.length - k)))) ∧
    ∃ z, u.locals.lookup lWg = some (.val (.word z))

theorem hIg_of {σ : Type} {t u : PanSemStateFiniteExact 64 σ} {A : BitVec 64} {xs : List (BitVec 64)}
    (h : HI t A xs u) : HIg t A xs u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, k, a7, a8, a9, a10⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, k, a7, a8, a9, by rcases a10 with ⟨z, _⟩ | ⟨z, _⟩ <;> exact ⟨_, z⟩⟩

section
variable {σ : Type}

theorem hashP_spec (hm : Bool) (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (xs : List (BitVec 64))
    (hL : xs.length < 2 ^ 64) (hA : Words t A xs)
    (la : t.locals.lookup lWa = some (.val (.word A)))
    (ln : t.locals.lookup lWn = some (.val (.word (BitVec.ofNat 64 xs.length))))
    (lh : t.locals.lookup lWh = some (.val (.word 0))) (lg : t.locals.lookup lWg = some (.val (.word 1)))
    {h : BitVec 64} (hx : HxOK hm t xs h) :
    Stop (evaluateHOLFiniteState t (hashP hm)).1 ∨ ((evaluateHOLFiniteState t (hashP hm)).1 = none ∧
      HIg t A xs (evaluateHOLFiniteState t (hashP hm)).2 ∧
      (evaluateHOLFiniteState t (hashP hm)).2.locals.lookup lWh = some (.val (.word h))) := by
  cases hm
  · rw [hx.2 rfl]
    rcases hashLoop_spec t A xs hL hA la ln lh lg with e | ⟨a, b, c⟩
    · exact Or.inl e
    · exact Or.inr ⟨a, hIg_of b, c⟩
  · right
    show (evaluateHOLFiniteState t hashGiven).1 = none ∧ HIg t A xs (evaluateHOLFiniteState t hashGiven).2 ∧
      (evaluateHOLFiniteState t hashGiven).2.locals.lookup lWh = some (.val (.word h))
    unfold hashGiven
    rw [seq_normal _ (ConsLoop.assign_local t lWh (vv lHx) h 0 (eval_vv t lHx _ (hx.1 rfl)) lh)]
    let t1 := setVarHOLFinite lWh (.val (.word h)) t
    rw [ConsLoop.assign_local t1 lWg (.const 0) 0 1 (eval_const t1 0) (by lk [t1]; exact lg)]
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun y a1 a2 a3 a4 => by lk [t1], 0, Nat.zero_le _,
      by lk [t1]; simpa using la, by lk [t1]; rw [Nat.sub_zero]; exact ln, ⟨0, by lk [t1]⟩⟩, by lk [t1]⟩

end

end ConPanqueque.V
