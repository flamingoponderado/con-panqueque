import ConPanqueque.NM.Blk.AbsOpen

/-!
# NM/Blk/Walk: the rewriters of the block checker

`rw_go(op, e, c)` (`60_xo.pk`) walks a term with a cursor `c`.  An operation is a relation `Φ c t t'`:
`t'` is an answer for `t` at `c`.  **`Des Φ β c t`**: an answer for `t` is put together from answers for its
parts (`β = 1`: the cursor grows below a binder; its low 12 bits never overflow).  The operations:
`opLift`, `opInst`, `opQ`, `opLv`, `opFv`, `opTabs`, `opRapp`.
-/

namespace NM.Blk
open ConLeche

/-- **An answer is put together from the answers for the parts.** -/
def Des (Φ : Nat → Expr → Expr → Prop) (β c : Nat) : Expr → Prop
  | .app f a => ∀ f' a', Φ c f f' → Φ c a a' → Φ c (.app f a) (.app f' a')
  | .lam T b => (β = 1 → (c + 1) % 4096 ≠ 0) → ∀ T' b', Φ c T T' → Φ (c + β) b b' → Φ c (.lam T b) (.lam T' b')
  | .forallE T b => (β = 1 → (c + 1) % 4096 ≠ 0) → ∀ T' b', Φ c T T' → Φ (c + β) b b' → Φ c (.forallE T b) (.forallE T' b')
  | .letE T v b => (β = 1 → (c + 1) % 4096 ≠ 0) → ∀ T' v' b', Φ c T T' → Φ c v v' → Φ (c + β) b b' → Φ c (.letE T v b) (.letE T' v' b')
  | .proj s i e => ∀ e', Φ c e e' → Φ c (.proj s i e) (.proj s i e')
  | t => Φ c t t

theorem cur_succ {c : Nat} (h : (c + 1) % 4096 ≠ 0) : (c + 1) / 4096 = c / 4096 ∧ (c + 1) % 4096 = c % 4096 + 1 := by omega

/-- `liftLooseBVars`: the amount is in the high bits of the cursor. -/
def opLift (c : Nat) (t t' : Expr) : Prop := t' = Expr.liftLooseBVars (c / 4096) (c % 4096) t

theorem lift_le (n : Nat) : ∀ (e : Expr) (c : Nat), e.bvarBound ≤ c → Expr.liftLooseBVars n c e = e := by
  intro e
  induction e with
  | bvar i => intro c h; rw [Expr.bvarBound] at h; rw [Expr.liftLooseBVars, ite_eq_right (by omega)]
  | fvar | sort | const | lit => intro _ _; rfl
  | app f a h1 h2 => intro c h; rw [Expr.bvarBound, Nat.max_le] at h; rw [Expr.liftLooseBVars, h1 c h.1, h2 c h.2]
  | lam T b h1 h2 => intro c h; rw [Expr.bvarBound, Nat.max_le] at h; rw [Expr.liftLooseBVars, h1 c h.1, h2 (c + 1) (by omega)]
  | forallE T b h1 h2 => intro c h; rw [Expr.bvarBound, Nat.max_le] at h; rw [Expr.liftLooseBVars, h1 c h.1, h2 (c + 1) (by omega)]
  | letE T v b h1 h2 h3 =>
    intro c h; rw [Expr.bvarBound, Nat.max_le, Nat.max_le] at h; rw [Expr.liftLooseBVars, h1 c h.1.1, h2 c h.1.2, h3 (c + 1) (by omega)]
  | proj s i e h1 => intro c h; rw [Expr.bvarBound] at h; rw [Expr.liftLooseBVars, h1 c h]

theorem opLift_cut {c : Nat} {t : Expr} (h : t.bvarBound ≤ c % 4096) : opLift c t t := (lift_le _ t _ h).symm

theorem opLift_des (c : Nat) : ∀ t : Expr, (∀ i, t ≠ .bvar i) → Des opLift 1 c t := by
  intro t ht
  cases t with
  | bvar i => exact absurd rfl (ht i)
  | fvar | sort | const | lit => exact rfl
  | app f a => rintro _ _ rfl rfl; rfl
  | lam T b => intro h; obtain ⟨h1, h2⟩ := cur_succ (h rfl); rintro _ _ rfl rfl; show _ = Expr.lam _ _; rw [h1, h2]
  | forallE T b => intro h; obtain ⟨h1, h2⟩ := cur_succ (h rfl); rintro _ _ rfl rfl; show _ = Expr.forallE _ _; rw [h1, h2]
  | letE T v b => intro h; obtain ⟨h1, h2⟩ := cur_succ (h rfl); rintro _ _ _ rfl rfl rfl; show _ = Expr.letE _ _ _; rw [h1, h2]
  | proj s i e => rintro _ rfl; rfl

/-- `instantiateLift`. -/
def opInst (vs : List Expr) (c : Nat) (t t' : Expr) : Prop := t' = t.instantiateLift vs (c % 4096)

theorem opInst_cut {vs : List Expr} {c : Nat} {t : Expr} (h : t.bvarBound ≤ c % 4096) : opInst vs c t t := (Expr.instantiateLift_of_bvarBound_le vs t _ h).symm

theorem opInst_des (vs : List Expr) (c : Nat) : ∀ t : Expr, (∀ i, t ≠ .bvar i) → Des (opInst vs) 1 c t := by
  intro t ht
  cases t with
  | bvar i => exact absurd rfl (ht i)
  | fvar | sort | const | lit => exact rfl
  | app f a => rintro _ _ rfl rfl; rfl
  | lam T b => intro h; obtain ⟨-, h2⟩ := cur_succ (h rfl); rintro _ _ rfl rfl; show _ = Expr.lam _ _; rw [h2]
  | forallE T b => intro h; obtain ⟨-, h2⟩ := cur_succ (h rfl); rintro _ _ rfl rfl; show _ = Expr.forallE _ _; rw [h2]
  | letE T v b => intro h; obtain ⟨-, h2⟩ := cur_succ (h rfl); rintro _ _ _ rfl rfl rfl; show _ = Expr.letE _ _ _; rw [h2]
  | proj s i e => rintro _ rfl; rfl

/-- The closed form of a term below `c / 4096` binders of the telescope. -/
def opQ (Q : QCtx) (c : Nat) (t t' : Expr) : Prop := qAbs Q (c / 4096) (c % 4096) t = some t'

theorem opQ_des (Q : QCtx) (c : Nat) : ∀ t : Expr, (∀ i T, t ≠ .fvar i T) → (∀ n us, t = .const n us → Q.pos n = none) → (∀ s i e, t = .proj s i e → Q.pos s = none) → Des (opQ Q) 1 c t := by
  intro t h1 h2 h3
  cases t with
  | fvar i T => exact absurd rfl (h1 i T)
  | bvar | sort | lit => exact rfl
  | const n us => show qAbs _ _ _ _ = _; rw [qAbs, h2 n us rfl]
  | app f a => intro f' a' e1 e2; unfold opQ at e1 e2 ⊢; rw [qAbs, e1, e2]
  | lam T b => intro h; obtain ⟨g1, g2⟩ := cur_succ (h rfl); intro f' a' e1 e2; unfold opQ at e1 e2 ⊢; rw [g1, g2] at e2; rw [qAbs, e1, e2]
  | forallE T b => intro h; obtain ⟨g1, g2⟩ := cur_succ (h rfl); intro f' a' e1 e2; unfold opQ at e1 e2 ⊢; rw [g1, g2] at e2; rw [qAbs, e1, e2]
  | letE T v b => intro h; obtain ⟨g1, g2⟩ := cur_succ (h rfl); intro f' a' b' e1 e2 e3; unfold opQ at e1 e2 e3 ⊢; rw [g1, g2] at e3; rw [qAbs, e1, e2, e3]
  | proj s i e => intro e' e1; unfold opQ at e1 ⊢; rw [qAbs, h3 s i e rfl, e1]

/-- `instantiateLevelParams`, at terms without free variables. -/
def opLv (lps : List Name) (us : List Level) (_ : Nat) (t t' : Expr) : Prop := t' = t.instantiateLevelParams lps us

theorem opLv_des (lps : List Name) (us : List Level) (c : Nat) : ∀ t : Expr, (∀ i T, t ≠ .fvar i T) → (∀ u, t ≠ .sort u) → (∀ n vs, t ≠ .const n vs) → Des (opLv lps us) 0 c t := by
  intro t h1 h2 h3
  cases t with
  | fvar i T => exact absurd rfl (h1 i T)
  | sort u => exact absurd rfl (h2 u)
  | const n vs => exact absurd rfl (h3 n vs)
  | bvar | lit => exact rfl
  | app f a => rintro _ _ rfl rfl; rfl
  | lam T b => rintro - _ _ rfl rfl; rfl
  | forallE T b => rintro - _ _ rfl rfl; rfl
  | letE T v b => rintro - _ _ _ rfl rfl rfl; rfl
  | proj s i e => rintro _ rfl; rfl

/-- `replaceFVars`. -/
def opFv (f : Nat → Option Expr) (_ : Nat) (t t' : Expr) : Prop := t' = t.replaceFVars f

theorem opFv_cut (f : Nat → Option Expr) (c : Nat) : ∀ t : Expr, t.hasFvar = false → opFv f c t t := by
  intro t
  unfold opFv
  induction t with
  | bvar | sort | const | lit => intro _; rfl
  | fvar => intro h; exact nomatch h
  | app f a h1 h2 | lam f a h1 h2 | forallE f a h1 h2 =>
    intro h; rw [Expr.hasFvar, Bool.or_eq_false_iff] at h; rw [Expr.replaceFVars, ← h1 h.1, ← h2 h.2]
  | letE T v b h1 h2 h3 =>
    intro h; rw [Expr.hasFvar, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h; rw [Expr.replaceFVars, ← h1 h.1.1, ← h2 h.1.2, ← h3 h.2]
  | proj s i e h1 => intro h; rw [Expr.hasFvar] at h; rw [Expr.replaceFVars, ← h1 h]

theorem opFv_des (f : Nat → Option Expr) (c : Nat) : ∀ t : Expr, (∀ i T, t ≠ .fvar i T) → Des (opFv f) 0 c t := by
  intro t h1
  cases t with
  | fvar i T => exact absurd rfl (h1 i T)
  | bvar | lit | sort | const => exact rfl
  | app f a => rintro _ _ rfl rfl; rfl
  | lam T b => rintro - _ _ rfl rfl; rfl
  | forallE T b => rintro - _ _ rfl rfl; rfl
  | letE T v b => rintro - _ _ _ rfl rfl rfl; rfl
  | proj s i e => rintro _ rfl; rfl

/-- `targetAbs`. -/
def opTabs (names : List Name) (lvls : List Level) (holes : List Expr) (_ : Nat) (t t' : Expr) : Prop := t' = targetAbs names lvls holes t

theorem opTabs_des (names : List Name) (lvls : List Level) (holes : List Expr) (c : Nat) : ∀ t : Expr, (∀ n us, t = .const n us → targetAbs names lvls holes t = t) → Des (opTabs names lvls holes) 0 c t := by
  intro t h1
  cases t with
  | const n us => exact (h1 n us rfl).symm
  | bvar | lit | sort | fvar => exact rfl
  | app f a => rintro _ _ rfl rfl; rfl
  | lam T b => rintro - _ _ rfl rfl; rfl
  | forallE T b => rintro - _ _ rfl rfl; rfl
  | letE T v b => rintro - _ _ _ rfl rfl rfl; rfl
  | proj s i e => rintro _ rfl; rfl

/-- `replaceApps`. -/
def opRapp (f : Name → List Level → Option Expr) (n : Nat) (_ : Nat) (t t' : Expr) : Prop := t' = t.replaceApps f 0 n

theorem opRapp_des (f : Name → List Level → Option Expr) (n c : Nat) : ∀ t : Expr, t.appHole? f 0 n = none → Des (opRapp f n) 0 c t := by
  intro t h1
  cases t with
  | const m us => show _ = _; rw [Expr.replaceApps, h1]; rfl
  | bvar | lit | sort | fvar => exact rfl
  | app g a => rintro _ _ rfl rfl; show _ = _; rw [Expr.replaceApps, h1]; rfl
  | lam T b => rintro - _ _ rfl rfl; rfl
  | forallE T b => rintro - _ _ rfl rfl; rfl
  | letE T v b => rintro - _ _ _ rfl rfl rfl; rfl
  | proj s i e => rintro _ rfl; rfl

#print axioms NM.Blk.opQ_des
#print axioms NM.Blk.opRapp_des
#print axioms NM.Blk.opInst_des
end NM.Blk
