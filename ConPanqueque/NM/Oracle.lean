import ConPanqueque.NM.Whnf0
import ConPanqueque.NM.Ok
import ConPanqueque.NM.Below
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.FormerSound

/-!
# NM/Oracle: what weak-head reduction asks of inference and conversion

ι at a family that may be a proposition, the K rule and the structure-η rescue of a major run
inference and conversion, which are defined AFTER weak-head reduction and call it.  The
functions of `NM/Whnf.lean` therefore take an `Oracle`: the operations they call, as plain
functions (`none` is "error or out of fuel"), and `Oracle.Sound`: what each answer means in the
model.  The final machine ties the knot by fuel: the oracle at fuel `k` is built from
inference and conversion at fuel `k`, `whnf` at level `k + 1` runs on it, and the soundness of
level `k + 1` follows from `Oracle.Sound` at level `k` (`whnf_sound` is stated for EVERY sound
oracle and every fuel of its own, so the two fuels are independent).

`Oracle.Sound` is the contract of units 3 and 4 (PROOF-ARCH §10).  Every claim is made at ONE
depth `d`, of values in scope at `d` (`Val.GoodAt`, PROOF-ARCH §11): the rows `RedAt`, `ConvAt`,
`InferAt`, `InferIOAt`, `PtAt`.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- **The side conditions of a value at a depth**: `Val.Good`, and in scope at `d`
(PROOF-ARCH §11). -/
structure Val.GoodAt (env : Env) (d : Nat) (v : Val) : Prop extends Val.Good env v where
  below : v.Below d

/-- All of a list satisfy the side conditions. -/
def Goods (env : Env) (d : Nat) (vs : List Val) : Prop := ∀ x ∈ vs, x.GoodAt env d

variable {d : Nat}

theorem Goods.wfs {env : Env} {vs : List Val} (h : Goods env d vs) : WFs vs :=
  WFs_iff.mpr fun x hx => (h x hx).wf

theorem Goods.ress {env : Env} {vs : List Val} (h : Goods env d vs) : Ress env vs :=
  Ress_iff.mpr fun x hx => (h x hx).res

theorem Goods.belows {env : Env} {vs : List Val} (h : Goods env d vs) : Belows d vs :=
  Belows_iff.mpr fun x hx => (h x hx).below

theorem Goods.nd {env : Env} {vs : List Val} (h : Goods env d vs) :
    ∀ x ∈ vs, x.isDummy = false := fun x hx => (h x hx).nd

theorem Goods.oks {env : Env} {vs : List Val} (h : Goods env d vs) : OKs vs := ⟨h.wfs, h.nd⟩

theorem Goods.nil {env : Env} : Goods env d [] := fun _ hx => nomatch hx

theorem Goods.cons {env : Env} {v : Val} {vs : List Val} (hv : v.GoodAt env d)
    (h : Goods env d vs) : Goods env d (v :: vs) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hv
  · exact h x hx

theorem Goods.append {env : Env} {vs ws : List Val} (h1 : Goods env d vs) (h2 : Goods env d ws) :
    Goods env d (vs ++ ws) := fun x hx => (List.mem_append.mp hx).elim (h1 x) (h2 x)

theorem Goods.take {env : Env} {vs : List Val} (h : Goods env d vs) (n : Nat) :
    Goods env d (vs.take n) := fun x hx => h x (List.mem_of_mem_take hx)

theorem Goods.drop {env : Env} {vs : List Val} (h : Goods env d vs) (n : Nat) :
    Goods env d (vs.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)

theorem Goods.reverse {env : Env} {vs : List Val} (h : Goods env d vs) :
    Goods env d vs.reverse := fun x hx => h x (List.mem_reverse.mp hx)

theorem Goods.of {env : Env} {vs : List Val} (hw : WFs vs) (hn : ∀ x ∈ vs, x.isDummy = false)
    (hr : Ress env vs) (hb : Belows d vs) : Goods env d vs :=
  fun x hx => ⟨⟨WFs_iff.mp hw x hx, hn x hx, Ress_iff.mp hr x hx⟩, Belows_iff.mp hb x hx⟩

/-! ## Rows at one depth -/

/-- A reduction row at depth `d`. -/
def RedAt (M : Name → List Nat → V) (d : Nat) (e e' : Expr) : Prop := ∀ φ, RedSem M φ d e e'
/-- An unconditional reduction row at depth `d`. -/
def RedAtU (M : Name → List Nat → V) (d : Nat) (e e' : Expr) : Prop := ∀ φ, RedSemU M φ d e e'
/-- A conversion row at depth `d`. -/
def ConvAt (M : Name → List Nat → V) (d : Nat) (a b : Expr) : Prop := ∀ φ, DefEqSem M φ d a b
/-- A full-grade inference row at depth `d`. -/
def InferAt (M : Name → List Nat → V) (d : Nat) (e t : Expr) : Prop := ∀ φ, InferSemFull M φ d e t
/-- An io-grade inference row at depth `d`. -/
def InferIOAt (M : Name → List Nat → V) (d : Nat) (e t : Expr) : Prop := ∀ φ, InferSemIO M φ d e t
/-- **A proof** at depth `d`: the term is the point wherever it is placed and graded. -/
def PtAt (M : Name → List Nat → V) (d : Nat) (e : Expr) : Prop :=
  ∀ (φ : Name → Nat), Sem.Frame d e → ∀ σ : Nat → V, FvarsOk M φ σ e →
    WellDenoted M φ σ ρ₀ e → Sem.eval M φ σ ρ₀ e = pt

/-- **Checking** (PROOF-ARCH §13): wherever the type is a graded type, the subject is graded
and lies in it.  What the application rule and ι's certificate C3 need of an argument; weaker
than a membership row at an inferred type plus a conversion, and available for a λ-closure,
whose type is no value. -/
def ChkSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e A : Expr) : Prop :=
  Sem.Frame d e → Sem.Frame d A → ∀ σ : Nat → V, FvarsOk M φ σ e → FvarsOk M φ σ A →
    WellDenotedTy M φ σ ρ₀ A →
    WellDenoted M φ σ ρ₀ e ∧ Sem.eval M φ σ ρ₀ e ∈ˢ Sem.eval M φ σ ρ₀ A

/-- `ChkSem` at every level valuation. -/
def ChkAt (M : Name → List Nat → V) (d : Nat) (e A : Expr) : Prop := ∀ φ, ChkSem M φ d e A

theorem RedRow.at {M : Name → List Nat → V} {e e' : Expr} (h : RedRow M e e') (d : Nat) :
    RedAt M d e e' := fun φ => h φ d

theorem RedRowU.at {M : Name → List Nat → V} {e e' : Expr} (h : RedRowU M e e') (d : Nat) :
    RedAtU M d e e' := fun φ => h φ d

theorem RedAtU.cond {M : Name → List Nat → V} {e e' : Expr} (h : RedAtU M d e e') :
    RedAt M d e e' := fun φ => (h φ).cond

theorem RedAt.trans {M : Name → List Nat → V} {a b c : Expr} (h₁ : RedAt M d a b)
    (h₂ : RedAt M d b c) : RedAt M d a c := fun φ => Red.trans_sound (h₁ φ) (h₂ φ)

theorem RedAt.spine {M : Name → List Nat → V} {f f' : Expr} (h : RedAt M d f f')
    (xs : List Expr) : RedAt M d (Expr.mkAppN f xs) (Expr.mkAppN f' xs) :=
  fun φ => Red.appSpine_sound (h φ) xs

theorem RedAt.proj {M : Name → List Nat → V} {e e' : Expr} (h : RedAt M d e e') (s : Name)
    (i : Nat) : RedAt M d (.proj s i e) (.proj s i e') := fun φ => Red.projArg_sound (h φ)

theorem redAt_refl (M : Name → List Nat → V) (d : Nat) (e : Expr) : RedAt M d e e :=
  fun _ => Red.refl_sound

/-- **The operations weak-head reduction calls** but does not define.  `none` is an error
(including "out of fuel"); it propagates. -/
structure Oracle where
  /-- conversion (`conv`; ι's certificates C2 and C4, and `conv_ty` in C3) -/
  conv : Val → Val → Option Bool
  /-- the full-grade check of a value against a type (`infer_val_full` then `conv_ty`; ι's
  certificate C3) -/
  check : Val → Val → Option Bool
  /-- the type of a value at the cheap grade (`infer_val`; the two rescues of a major) -/
  inferIO : Val → Option Val
  /-- `is_proof` (the K rule) -/
  isProof : Val → Option Bool
  /-- `iota_case3 isk induct us`: may the constructor's family be a proposition at these
  levels, so that the rule needs its certificates -/
  case3 : Bool → Name → List Level → Option Bool
  /-- `major_is_proof rec m` (control only: a major so classified is not reduced) -/
  majorIsProof : Name → Val → Option Bool

/-- **What the oracle's answers mean**, at one environment, one model and one depth `d`: the
claims are made of values in scope at `d` and at that depth (PROOF-ARCH §11). -/
structure Oracle.Sound (O : Oracle) {env : Env} (m : EnvModel V env) (d : Nat) : Prop where
  conv : ∀ {a b : Val}, a.GoodAt env d → b.GoodAt env d → O.conv a b = some true →
    ConvAt m.M d a.rb b.rb
  check : ∀ {a A : Val}, a.GoodAt env d → A.GoodAt env d → O.check a A = some true →
    ChkAt m.M d a.rb A.rb
  inferIO : ∀ {v t : Val}, v.GoodAt env d → O.inferIO v = some t →
    InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d
  isProof : ∀ {v : Val}, v.GoodAt env d → O.isProof v = some true → PtAt m.M d v.rb
  case3 : ∀ {isK : Bool} {cj T : Name} {us : List Level} {cvj : ConstantVal} {cnP cnF : Nat},
    env.find? cj = some (.ctorInfo cvj cnP cnF T) → O.case3 isK T us = some false →
    ∀ φ, IotaCaseSem env m.M φ isK cvj us false

end NM
