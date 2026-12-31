import ConPanqueque.NM.Blk.AbsOpen
import ConLeche.Verify.InstLevels

/-!
# NM/Blk/AbsVal: the valuation of the block's constants

**`kOk_of`**: in a model of an environment that has the constants of the block at the types the queries
give them, the variables that stand for the constants have a valuation (`KOk`).
-/

namespace NM.Blk
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory

universe w
variable {V : Type w} [SetTheory V]

section
variable {K : Nat → Name → List Level → Expr → Prop} {q : Nat}

/-- The leaves of the engine's term for a closed term. -/
theorem leaves_new {e e' : Expr} (h : AbsR K q e e') : e.fvarLeaves = [] → ∀ l ∈ e'.fvarLeaves,
    ∃ j c us T, K j c us T ∧ sizeOf T < sizeOf e' ∧ (l = (j, T) ∨ l ∈ T.fvarLeaves) := by
  induction h with
  | bvar | sort | lit | old => intro _ l hl; simp [Expr.fvarLeaves] at hl
  | new h =>
    intro _ l hl
    rw [Expr.fvarLeaves] at hl
    exact ⟨_, _, _, _, h, by simp; omega, List.mem_cons.mp hl⟩
  | fvar i h ih => intro h; simp [Expr.fvarLeaves] at h
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    intro h l hl
    rw [Expr.fvarLeaves] at hl h
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨j, c, us, T, a, b, r⟩ := i1 h1 l hl; exact ⟨j, c, us, T, a, by simp; omega, r⟩
    · obtain ⟨j, c, us, T, a, b, r⟩ := i2 h2 l hl; exact ⟨j, c, us, T, a, by simp; omega, r⟩
  | letE _ _ _ i1 i2 i3 =>
    intro h l hl
    rw [Expr.fvarLeaves] at hl h
    obtain ⟨h, h3⟩ := List.append_eq_nil_iff.mp h
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨j, c, us, T, a, b, r⟩ := i1 h1 l hl; exact ⟨j, c, us, T, a, by simp; omega, r⟩
      · obtain ⟨j, c, us, T, a, b, r⟩ := i2 h2 l hl; exact ⟨j, c, us, T, a, by simp; omega, r⟩
    · obtain ⟨j, c, us, T, a, b, r⟩ := i3 h3 l hl; exact ⟨j, c, us, T, a, by simp; omega, r⟩
  | proj s i _ ih =>
    intro h l hl
    rw [Expr.fvarLeaves] at hl h
    obtain ⟨j, c, us, T, a, b, r⟩ := ih h l hl; exact ⟨j, c, us, T, a, by simp; omega, r⟩

/-- Every leaf of the engine's term for a closed term is the variable of a constant. -/
theorem leaves_K (hK : ∀ {j c us T}, K j c us T → ∃ e, AbsR K q e T ∧ e.fvarLeaves = []) :
    ∀ (n : Nat) {e e' : Expr}, sizeOf e' ≤ n → AbsR K q e e' → e.fvarLeaves = [] →
      ∀ l ∈ e'.fvarLeaves, ∃ c us, K l.1 c us l.2
  | 0, e, e', hn, h, h0, l, hl => by
    obtain ⟨_, _, _, _, _, hs, _⟩ := leaves_new h h0 l hl; omega
  | n + 1, e, e', hn, h, h0, l, hl => by
    obtain ⟨j, c, us, T, k, hs, rfl | hl⟩ := leaves_new h h0 l hl
    · exact ⟨c, us, k⟩
    · obtain ⟨e0, a, b⟩ := hK k
      exact leaves_K hK n (by omega) a b l hl
end

/-- **The entries of the block's constants, against an environment that has them.** -/
structure QOk (Q : QCtx) (D : Nat → Expr) (env env' : Env) : Prop where
  lt : ∀ {c j}, Q.pos c = some j → j < Q.nq
  inj : ∀ {c c' j}, Q.pos c = some j → Q.pos c' = some j → c = c'
  has : ∀ {c j}, Q.pos c = some j → ∃ ci : ConstantInfo, env'.find? c = some ci ∧
    Q.lv j = ci.toConstantVal.levelParams.map Level.param ∧ ci.toConstantVal.type.fvarLeaves = [] ∧
    AbsR (Q.K D) Q.nq ci.toConstantVal.type (D j) ∧ (D j).constsResolve env = true

theorem kOk_of {Q : QCtx} {D : Nat → Expr} {env env' : Env} (h : QOk Q D env env') {M : Name → List Nat → V}
    (m : EnvModel V env') (hM : AgreeOn env M m.M) : KOk (Q.K D) Q.nq M m.M := by
  classical
  intro φ σ
  let σ' : Nat → V := fun i => if i < Q.nq then
      (if h : ∃ c, Q.pos c = some i then m.M h.choose ((Q.lv i).map (Level.eval φ)) else pt)
    else σ (i - Q.nq)
  have hσ : AbsV (Q.K D) Q.nq m.M φ σ σ' := by
    refine ⟨fun {j c us T} k => ?_, fun i => ?_⟩
    · obtain ⟨k1, rfl, -⟩ := k
      have hx : ∃ c, Q.pos c = some j := ⟨c, k1⟩
      show (if j < Q.nq then _ else _) = _
      rw [ite_eq_left (h.lt k1), dite_eq_left hx, h.inj hx.choose_spec k1]
    · show (if Q.nq + i < Q.nq then _ else _) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have ty : ∀ {j c us T}, Q.K D j c us T → σ' j ∈ˢ Sem.eval M φ σ' ρ₀ T ∧ WellDenotedTy M φ σ' ρ₀ T := by
    intro j c us T k
    have k' := k
    obtain ⟨k1, rfl, rfl⟩ := k
    obtain ⟨ci, c1, c2, -, c4, c5⟩ := h.has k1
    obtain ⟨t1, t2⟩ := m.const_at c1 (us := Q.lv j) (by rw [c2, List.length_map]) φ σ ρ₀
    rw [c2, Expr.instantiateLevelParams_self] at t1 t2
    refine ⟨?_, (WDTy_abs hM hσ c4 ρ₀ c5).mpr t1⟩
    rw [eval_const] at t2
    rw [hσ.new k', eval_abs hM hσ c4 ρ₀ c5, c2]
    exact t2
  refine ⟨σ', hσ, fun {j c us T} k => ⟨(ty k).1, (ty k).2, fun l hl => ?_⟩⟩
  have hK : ∀ {j c us T}, Q.K D j c us T → ∃ e, AbsR (Q.K D) Q.nq e T ∧ e.fvarLeaves = [] := by
    rintro j c us T ⟨k1, -, rfl⟩
    obtain ⟨ci, -, -, c3, c4, -⟩ := h.has k1
    exact ⟨_, c4, c3⟩
  obtain ⟨e, a, b⟩ := hK k
  obtain ⟨c', us', k'⟩ := leaves_K hK _ (Nat.le_refl _) a b l hl
  exact ty k'

#print axioms NM.Blk.kOk_of
end NM.Blk
