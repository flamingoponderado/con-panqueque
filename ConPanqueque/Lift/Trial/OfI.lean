import ConPanqueque.NM.L2.InstallG
import ConPanqueque.NM.Core
import ConPanqueque.Lift.Trial.XeBase

/-!
# Trial: what a stored `String.ofList` and a stored `Char.ofNat` say

The machine tests the old rule for string literals by the kinds of three constants; con-leche by their types.  **`OfI`**: at a definition with one of the two names, which its gate has checked, the types are the
pinned ones and what the gate asked for is stored.
-/

namespace ConPanqueque.Lift.Front
open ConLeche

/-- **What the gates of the two names leave in the environment.** -/
structure OfI (env : Env) : Prop where
  sl : ∀ cv v h, env.find? stringOfListName = some (.defnInfo cv v h) → stringOfListOk (env.find? stringOfListName) = true ∧ charTyOk (env.find? charName) = true ∧ strTableOk env = true ∧ strLitStored env = true
  cn : ∀ cv v h, env.find? charOfNatName = some (.defnInfo cv v h) → charOfNatOk (env.find? charOfNatName) = true ∧ charTyOk (env.find? charName) = true

theorem OfI.empty : OfI Env.empty := ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩

section
variable {env : Env} {ci : ConstantInfo}

theorem find_cons (n : Name) : (env.consC ci).find? n = if ci.name = n then some ci else env.find? n := Env.find?_cons

theorem isSome_mono (_ : env.find? ci.name = none) {n : Name} (h : (env.find? n).isSome = true) : ((env.consC ci).find? n).isSome = true := by
  rw [find_cons]; split
  · rfl
  · exact h

theorem strLit_mono (hfr : env.find? ci.name = none) (h : strLitStored env = true) : strLitStored (env.consC ci) = true := by
  simp only [strLitStored, byteLitStored, natLitStored, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := h
  have m := fun {n} => isSome_mono (ci := ci) hfr (n := n)
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m a1, m a2⟩, m a3⟩, m a4⟩, m a5⟩, m a6⟩, m a7⟩, m a8⟩, m a9⟩, m b1⟩, m b2⟩, m b3⟩, m b4⟩, m b5⟩

theorem byteLit_mono (hfr : env.find? ci.name = none) (h : byteLitStored env = true) : byteLitStored (env.consC ci) = true := by
  simp only [byteLitStored, natLitStored, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, b1⟩, b2⟩, b3⟩ := h
  have m := fun {n} => isSome_mono (ci := ci) hfr (n := n)
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m a1, m a2⟩, m a3⟩, m a4⟩, m a5⟩, m a6⟩, m a7⟩, m a8⟩, m a9⟩, m b1⟩, m b2⟩, m b3⟩

theorem natLit_mono (hfr : env.find? ci.name = none) (h : natLitStored env = true) : natLitStored (env.consC ci) = true := by
  simp only [natLitStored, Bool.and_eq_true] at h ⊢
  exact ⟨⟨isSome_mono hfr h.1.1, isSome_mono hfr h.1.2⟩, isSome_mono hfr h.2⟩

theorem strTab_cons (hwf : EnvWF env) (hfr : env.find? ci.name = none) : strTableOk (env.consC ci) = strTableOk env := by
  unfold strTableOk; rw [show (env.consC ci).findProj? stringName 1 = env.findProj? stringName 1 from hwf.findProj?_cons hfr _ _]
theorem byteTab_cons (hwf : EnvWF env) (hfr : env.find? ci.name = none) : byteTableOk (env.consC ci) = byteTableOk env := by
  unfold byteTableOk; rw [show (env.consC ci).findProj? byteArrayName 0 = env.findProj? byteArrayName 0 from hwf.findProj?_cons hfr _ _]

theorem charTy_mono (hfr : env.find? ci.name = none) (h : charTyOk (env.find? charName) = true) : charTyOk ((env.consC ci).find? charName) = true := by
  rw [find_cons]; split
  · rename_i e; rw [← e, hfr] at h; exact nomatch h
  · exact h

/-- **A constant at another name.** -/
theorem OfI.cons (h : OfI env) (hwf : EnvWF env) (hfr : env.find? ci.name = none) (h1 : ci.name ≠ stringOfListName) (h2 : ci.name ≠ charOfNatName) : OfI (env.consC ci) := by
  constructor
  · intro cv v u e
    rw [find_cons, ite_eq_right h1] at e ⊢
    obtain ⟨a, b, c, d⟩ := h.sl cv v u e
    exact ⟨a, charTy_mono hfr b, by rw [strTab_cons hwf hfr]; exact c, strLit_mono hfr d⟩
  · intro cv v u e
    rw [find_cons, ite_eq_right h2] at e ⊢
    obtain ⟨a, b⟩ := h.cn cv v u e
    exact ⟨a, charTy_mono hfr b⟩

/-- A constant whose name has no gate. -/
theorem OfI.consOp (h : OfI env) (hwf : EnvWF env) (hfr : env.find? ci.name = none) (h1 : natOpName ci.name = false) : OfI (env.consC ci) := by
  simp only [natOpName, Bool.or_eq_false_iff, ofListGateNames, List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne] at h1
  exact h.cons hwf hfr h1.2.1 h1.2.2

/-- **`String.ofList`.** -/
theorem OfI.consSl (h : OfI env) (hwf : EnvWF env) (hfr : env.find? ci.name = none) (hn : ci.name = stringOfListName) (a1 : stringOfListOk (some ci) = true) (a2 : charTyOk (env.find? charName) = true)
    (a3 : strTableOk env = true) (a4 : strLitStored env = true) : OfI (env.consC ci) := by
  constructor
  · intro cv v u e
    rw [find_cons, ite_eq_left hn] at e ⊢
    exact ⟨a1, charTy_mono hfr a2, by rw [strTab_cons hwf hfr]; exact a3, strLit_mono hfr a4⟩
  · intro cv v u e
    rw [find_cons, ite_eq_right (by rw [hn]; decide)] at e ⊢
    obtain ⟨a, b⟩ := h.cn cv v u e
    exact ⟨a, charTy_mono hfr b⟩

/-- **`Char.ofNat`.** -/
theorem OfI.consCn (h : OfI env) (hwf : EnvWF env) (hfr : env.find? ci.name = none) (hn : ci.name = charOfNatName) (a1 : charOfNatOk (some ci) = true) (a2 : charTyOk (env.find? charName) = true) : OfI (env.consC ci) := by
  constructor
  · intro cv v u e
    rw [find_cons, ite_eq_right (by rw [hn]; decide)] at e ⊢
    obtain ⟨a, b, c, d⟩ := h.sl cv v u e
    exact ⟨a, charTy_mono hfr b, by rw [strTab_cons hwf hfr]; exact c, strLit_mono hfr d⟩
  · intro cv v u e
    rw [find_cons, ite_eq_left hn] at e ⊢
    exact ⟨a1, charTy_mono hfr a2⟩

/-- **The old rule's guard, by the kinds.** -/
theorem OfI.on (h : OfI env) : ofListOn env = ((strLitStored env && strTableOk env) && (decide (NM.L2.kindOf (env.find? stringOfListName) = 2) && (decide (NM.L2.kindOf (env.find? charOfNatName) = 2) && !decide (NM.L2.kindOf (env.find? charName) = 0)))) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro e
    unfold ofListOn at e
    simp only [Bool.and_eq_true] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    cases f1 : env.find? stringOfListName with
    | none => rw [f1] at e2; exact nomatch e2
    | some c1 =>
      cases c1 with
      | defnInfo cv v u =>
        obtain ⟨-, -, -, d⟩ := h.sl cv v u f1
        cases f2 : env.find? charOfNatName with
        | none => rw [f2] at e3; exact nomatch e3
        | some c2 =>
          cases c2 with
          | defnInfo cv' v' u' =>
            cases f3 : env.find? charName with
            | none => rw [f3] at e4; exact nomatch e4
            | some c3 => rw [d, e1]; cases c3 <;> simp [NM.L2.kindOf]
          | _ => rw [f2] at e3; exact nomatch e3
      | _ => rw [f1] at e2; exact nomatch e2
  · intro e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨-, -⟩, k1, k2, -⟩ := e
    have dk : ∀ {o : Option ConstantInfo}, NM.L2.kindOf o = 2 → ∃ cv v u, o = some (.defnInfo cv v u) := fun {o} q => by
      cases o with
      | none => exact absurd q (by simp [NM.L2.kindOf])
      | some c => cases c <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd q (by simp [NM.L2.kindOf])
    obtain ⟨_, _, _, f1⟩ := dk k1
    obtain ⟨_, _, _, f2⟩ := dk k2
    obtain ⟨a, b, c, -⟩ := h.sl _ _ _ f1
    obtain ⟨a', -⟩ := h.cn _ _ _ f2
    unfold ofListOn
    rw [a, b, c, a']; rfl
end

/-! ### What the gates find when they start -/

section
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit

theorem ownXO {q : W} (h : T64.Own 68719482176 224145702912 24 q) : (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) := by
  unfold T64.Own at h
  have a1 : (68719482176 : W).toNat = 68719482176 := rfl
  have a2 : (224145702912 : W).toNat = 224145702912 := rfl
  omega

theorem layXO {C : Ctx} (hD : DomAll C) : T64.Lay C 68719482176 224145702912 24 := by
  have a1 : (68719482176 : W).toNat = 68719482176 := rfl
  have a2 : (224145702912 : W).toNat = 224145702912 := rfl
  exact ⟨by omega, by omega, by omega, fun a x1 x2 x3 => hD a x1 (by omega) (by omega), by omega, by omega, fun a x1 x2 x3 => hD a x1 (by omega) (by omega), by unfold Apart; omega⟩

/-- **What the driver's invariant keeps for the gates**: the memo table of the walks, and what the stored constants of the old string rule say. -/
structure Ev3 (C : Ctx) (env : Env) (m : W → W) : Prop where
  of : OfI env
  xo : ∃ f, T64.Map64 C m 68719482176 224145702912 24 f

theorem Ev3.keep {C : Ctx} (hD : DomAll C) {env env' : Env} {m m' : W → W} (h : Ev3 C env m) (h' : OfI env')
    (o : ∀ q : W, (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) → m' q = m q) : Ev3 C env' m' :=
  ⟨h', h.xo.imp fun _ q => q.frame (layXO hD) fun q hq => o q (ownXO hq)⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.OfI.cons
#print axioms ConPanqueque.Lift.Front.OfI.on
