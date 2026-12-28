import ConPanqueque.NM.Blk.AbsVal

/-!
# NM/Blk/Query: an accepted query of the block checker

**`query_sound`**: the rows of the closed forms (`CtxRows`) at a model of the environment before the block
are the rows of the terms themselves at a model of any environment that has the block's constants at the
types of the entries.
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V]

theorem openLams_frame {env : Env} : ∀ (n i : Nat) (e : Expr) {ds : List Expr} {b : Expr},
    openLams n i e = some (ds, b) → Sem.Frame i e → e.constsResolve env = true →
      (Sem.Frame (i + n) b ∧ b.constsResolve env = true) ∧
        ∀ j, j < n → Sem.Frame (i + j) (ds.getD j default) ∧ (ds.getD j default).constsResolve env = true
  | 0, i, e, ds, b, h, hf, hr => by
    rw [openLams] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨⟨hf, hr⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, i, .lam ty bd, ds, b, h, hf, hr => by
    rw [openLams] at h
    obtain ⟨⟨ds', b'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    obtain ⟨f1, f2, f3, f4, -, -⟩ := Frame.binder (.inl rfl) hf
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    obtain ⟨r1, r2⟩ := openLams_frame n (i + 1) _ h1 (Frame.open f1 f2 f3 f4)
      (Expr.constsResolve_instantiate1 hr.1 0 hr.2)
    refine ⟨by rw [show i + (n + 1) = i + 1 + n by omega]; exact r1, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨f1, hr.1⟩
    | succ j =>
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact r2 j (Nat.lt_of_succ_lt_succ hj)
  | _ + 1, _, .bvar _, _, _, h, _, _ | _ + 1, _, .fvar _ _, _, _, h, _, _
  | _ + 1, _, .sort _, _, _, h, _, _ | _ + 1, _, .const _ _, _, _, h, _, _
  | _ + 1, _, .app _ _, _, _, h, _, _ | _ + 1, _, .forallE _ _, _, _, h, _, _
  | _ + 1, _, .letE _ _ _, _, _, h, _, _ | _ + 1, _, .lit _, _, _, h, _, _
  | _ + 1, _, .proj _ _ _, _, _, h, _, _ => by simp [openLams] at h

/-- **The entries of the block's constants in an environment**: each is there, at its type and level
parameters. -/
structure QHas (Q : QCtx) (dom : Nat → Expr) (env' : Env) : Prop where
  lt : ∀ {c j}, Q.pos c = some j → j < Q.nq
  inj : ∀ {c c' j}, Q.pos c = some j → Q.pos c' = some j → c = c'
  has : ∀ {c j}, Q.pos c = some j → ∃ ci : ConstantInfo, env'.find? c = some ci ∧
    Q.lv j = ci.toConstantVal.levelParams.map Level.param ∧ ci.toConstantVal.type = dom j ∧
    (dom j).fvarLeaves = []

/-- **What an accepted query says** of the terms `a` and `b` at a model `M'` and a level valuation. -/
structure QSays (M' : Name → List Nat → V) (φ : Name → Nat) (dom : Nat → Expr) (n : Nat) (us : List Level)
    (mode : Nat) (a b : Expr) : Prop where
  gr : ∀ σ : Nat → V, FvarsOk M' φ σ a → WellDenoted M' φ σ ρ₀ a
  doms : ∀ p, p < n → ∀ d, InferSemFull M' φ d (dom p) (.sort (us.getD p .zero))
  grb : mode ≠ 0 → ∀ σ : Nat → V, FvarsOk M' φ σ b → WellDenoted M' φ σ ρ₀ b
  eq : mode = 1 → ∀ d, DefEqSem M' φ d a b
  mem : mode ≠ 0 → mode ≠ 1 → ∀ d, HasTySem M' φ d a b

theorem query_sound {env env' : Env} {M : Name → List Nat → V} (m : EnvModel V env') (hM : AgreeOn env M m.M)
    {Q : QCtx} {dom : Nat → Expr} {rs : List Expr} (hq : Q.nq ≤ rs.length) (hQ : QHas Q dom env')
    (hC : Closes Q dom rs) {a b ra rb : Expr} {mode : Nat} {us : List Level}
    (ha : qAbs Q rs.length 0 a = some ra) (hb : qAbs Q rs.length 0 b = some rb)
    (ca : a.looseBVarsBounded 0 = true) (cb : b.looseBVarsBounded 0 = true)
    (la : ∀ l ∈ a.fvarLeaves, l.2 = dom (Q.nq + l.1)) (lb : ∀ l ∈ b.fvarLeaves, l.2 = dom (Q.nq + l.1))
    (tA : tyB env (rs.foldr Expr.lam ra) = true) (tB : tyB env (rs.foldr Expr.lam rb) = true)
    (h : CtxRows M rs.length (rs.foldr Expr.lam ra) (rs.foldr Expr.lam rb) mode us) (φ : Name → Nat) :
    QSays m.M φ dom rs.length us mode a b := by
  obtain ⟨a', oa, ra'⟩ := closed_abs hC ha ca la
  obtain ⟨b', ob, rb'⟩ := closed_abs hC hb cb lb
  obtain ⟨ds, a1, b1, h1, h2, -, -, h3, h4, h5⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (oa.symm.trans h1))
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ob.symm.trans h2))
  have fr : ∀ {e : Expr}, tyB env e = true → Sem.Frame 0 e ∧ e.constsResolve env = true := fun g => by
    obtain ⟨g1, g2, g3⟩ := tyB_sound g
    exact ⟨(frame_closed (V := V) (M := M) (φ := φ) (σ := fun _ => pt) g2 g1).1, g3⟩
  obtain ⟨⟨fa, xa⟩, fd⟩ := openLams_frame _ 0 _ oa (fr tA).1 (fr tA).2
  obtain ⟨⟨fb, xb⟩, -⟩ := openLams_frame _ 0 _ ob (fr tB).1 (fr tB).2
  rw [Nat.zero_add] at fa fb
  have hK : KOk (Q.K fun j => (opDs 0 rs []).getD j default) Q.nq M m.M := by
    refine kOk_of ⟨hQ.lt, hQ.inj, fun {c j} k => ?_⟩ m hM
    obtain ⟨ci, c1, c2, c3, c4⟩ := hQ.has k
    have hj := Nat.lt_of_lt_of_le (hQ.lt k) hq
    exact ⟨ci, c1, c2, by rw [c3]; exact c4, by rw [c3]; exact hC.dom j hj, (fd j hj).2⟩
  refine ⟨fun σ => graded_abs hM hK ra' xa fa h4 φ σ, fun p hp d => ?_, fun m0 σ => graded_abs hM hK rb' xb fb (h5 m0).1 φ σ,
    fun m1 d => conv_abs hM hK ra' rb' xa xb fa fb ((h5 (by rw [m1]; decide)).2.1 m1) φ,
    fun m0 m1 d => has_abs hM hK ra' rb' xa xb fa fb ((h5 m0).2.2 m1).2 φ⟩
  obtain ⟨f1, f2⟩ := fd p hp
  rw [Nat.zero_add] at f1
  exact sort_abs hM hK (hC.dom p hp) f2 f1 (h3 p hp) φ

/-- **A typed comparison**: both sides are graded, and equal where neither is the point. -/
theorem QSays.has {M' : Name → List Nat → V} {φ : Name → Nat} {dom : Nat → Expr} {n mode : Nat} {us : List Level}
    {a b : Expr} (h : QSays M' φ dom n us mode a b) (h0 : mode ≠ 0) (h1 : mode ≠ 1) (d : Nat) : HasTySem M' φ d a b :=
  h.mem h0 h1 d

/-- **[eqTyped]** from three queries: `a` and `b` have one type, and are convertible. -/
theorem eqTy_of {M' : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {a b T : Expr}
    (fT : Sem.Frame d T) (lT : T.fvarLeaves = []) (gT : ∀ σ : Nat → V, WellDenotedTy M' φ σ ρ₀ T)
    (ha : HasTySem M' φ d a T) (hb : HasTySem M' φ d b T) (hab : DefEqSem M' φ d a b) : EqTySem M' φ d a b := by
  intro fa fb σ oa ob
  have oT : FvarsOk M' φ σ T := fun l hl => by rw [lT] at hl; exact nomatch hl
  obtain ⟨a1, a2⟩ := ha fa fT σ oa oT (gT σ)
  obtain ⟨b1, b2⟩ := hb fb fT σ ob oT (gT σ)
  exact ⟨a1, b1, IsTy.eq_of_ne_pt (gT σ).2 a2 b2 fun h1 h2 => hab fa fb σ oa ob a1 b1 h1 h2⟩

#print axioms NM.Blk.query_sound
#print axioms NM.Blk.eqTy_of
end NM.Blk
