import ConPanqueque.NM.Oracle
import ConPanqueque.NM.Canon

/-!
# NM/Depth: the depth of a value, scope of readbacks, rows are monotone in the depth

* `Val.Below.at_vd`, `Val.Below.vd_le`: `vd v` is the least depth at which `v` is in scope.
* `fresh_below`: the variable of a binder opened at `l` is in scope at `l + 1`.
* `Val.Below.wscoped`: a value in scope at `d` reads back as a term `WScoped d` (this is where
  "closure nodes carry no free variable", part of `Val.Below`, is used).
* **Every row kind is monotone in the depth** for subjects in scope at the lower depth:
  `RedAt.mono`, `RedAtU.mono`, `ConvAt.mono`, `InferAt.mono`, `InferIOAt.mono`, `PtAt.mono`.
  The motives read the depth only through `Frame d`, and `Frame d e` with `WScoped l e` is
  `Frame l e`.  This is what lets a binder rule conclude at `vd` of the binder and its callers
  use the row at their own depth, and what makes context-independent caches sound
  (PROOF-ARCH §12).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V]

/-! ## `vd` -/

mutual
theorem Val.Below.vd_le {d : Nat} : ∀ (v : Val), v.Below d → v.vd ≤ d
  | .dummy, _ => Nat.zero_le _
  | .sort _, _ => Nat.zero_le _
  | .lit _, _ => Nat.zero_le _
  | .const _ _, _ => Nat.zero_le _
  | .var _ _, h => by rw [Val.Below] at h; rw [Val.vd]; exact h.1
  | .lam _ _ _ slots, h => by rw [Val.Below] at h; rw [Val.vd]; exact Belows.vds_le slots h.2
  | .pi _ _ _ slots, h => by rw [Val.Below] at h; rw [Val.vd]; exact Belows.vds_le slots h.2
  | .app hd args, h => by
    rw [Val.Below] at h; rw [Val.vd]
    exact Nat.max_le.mpr ⟨Val.Below.vd_le hd h.1, Belows.vds_le args h.2⟩
  | .proj _ _ v, h => by rw [Val.Below] at h; rw [Val.vd]; exact Val.Below.vd_le v h
  | .thunk _ _ slots, h => by rw [Val.Below] at h; rw [Val.vd]; exact Belows.vds_le slots h.2
theorem Belows.vds_le {d : Nat} : ∀ (vs : List Val), Belows d vs → vds vs ≤ d
  | [], _ => Nat.zero_le _
  | v :: vs, h => by
    rw [Belows] at h; rw [vds]
    exact Nat.max_le.mpr ⟨Val.Below.vd_le v h.1, Belows.vds_le vs h.2⟩
end

mutual
theorem Val.Below.at_vd {d : Nat} : ∀ (v : Val), v.Below d → v.Below v.vd
  | .dummy, _ => trivial
  | .sort _, _ => trivial
  | .lit _, _ => trivial
  | .const _ _, _ => trivial
  | .var l _, h => by rw [Val.Below] at h ⊢; rw [Val.vd]; exact ⟨Nat.lt_succ_self l, h.2⟩
  | .lam _ _ _ slots, h => by
    rw [Val.Below] at h ⊢; rw [Val.vd]; exact ⟨h.1, Belows.at_vds slots h.2⟩
  | .pi _ _ _ slots, h => by
    rw [Val.Below] at h ⊢; rw [Val.vd]; exact ⟨h.1, Belows.at_vds slots h.2⟩
  | .app hd args, h => by
    rw [Val.Below] at h ⊢; rw [Val.vd]
    exact ⟨(Val.Below.at_vd hd h.1).mono (Nat.le_max_left _ _) hd,
      Belows.mono (Nat.le_max_right _ _) args (Belows.at_vds args h.2)⟩
  | .proj _ _ v, h => by rw [Val.Below] at h ⊢; rw [Val.vd]; exact Val.Below.at_vd v h
  | .thunk _ _ slots, h => by
    rw [Val.Below] at h ⊢; rw [Val.vd]; exact ⟨h.1, Belows.at_vds slots h.2⟩
theorem Belows.at_vds {d : Nat} : ∀ (vs : List Val), Belows d vs → Belows (vds vs) vs
  | [], _ => trivial
  | v :: vs, h => by
    rw [Belows] at h ⊢; rw [vds]
    exact ⟨(Val.Below.at_vd v h.1).mono (Nat.le_max_left _ _) v,
      Belows.mono (Nat.le_max_right _ _) vs (Belows.at_vds vs h.2)⟩
end

/-- **The fresh variable is in scope one level up.** -/
theorem fresh_below {l : Nat} {dom : Val} (h : dom.Below l) : (fresh l dom).Below (l + 1) := by
  rw [fresh, Val.Below]; exact ⟨Nat.lt_succ_self l, h⟩

theorem fresh_good {env : Env} {l : Nat} {dom : Val} (h : dom.GoodAt env l) :
    (fresh l dom).GoodAt env (l + 1) :=
  ⟨⟨by rw [fresh, Val.WF]; exact ⟨h.wf, h.nd⟩, rfl, by rw [fresh, Val.Res]; exact h.res⟩,
    fresh_below h.below⟩

theorem Val.GoodAt.mono {env : Env} {d d' : Nat} {v : Val} (h : v.GoodAt env d) (hd : d ≤ d') :
    v.GoodAt env d' := ⟨h.toGood, h.below.mono hd v⟩

theorem Goods.mono {env : Env} {d d' : Nat} {vs : List Val} (h : Goods env d vs) (hd : d ≤ d') :
    Goods env d' vs := fun x hx => (h x hx).mono hd

/-- A value in scope somewhere is in scope at its own depth. -/
theorem Val.GoodAt.at_vd {env : Env} {d : Nat} {v : Val} (h : v.GoodAt env d) :
    v.GoodAt env v.vd := ⟨h.toGood, h.below.at_vd v⟩

/-! ## Readbacks are scoped -/

mutual
/-- **A value in scope at `d` reads back as a term scoped at `d`.** -/
theorem Val.Below.wscoped {d : Nat} : ∀ (v : Val), v.Below d → Expr.WScoped d v.rb
  | .dummy, _ => by simp [Val.rb, Expr.WScoped]
  | .sort _, _ => by simp [Val.rb, Expr.WScoped]
  | .lit _, _ => by simp [Val.rb, Expr.WScoped]
  | .const _ _, _ => by simp [Val.rb, Expr.WScoped]
  | .var l ty, h => by
    rw [Val.Below] at h
    rw [Val.rb, Expr.WScoped]
    exact ⟨h.1, Val.Below.wscoped ty h.2⟩
  | .lam ty b i slots, h => by
    rw [Val.Below] at h
    rw [Val.rb]
    exact Expr.WScoped.instantiateList (Belows.wscoped slots h.2) 0
      (wscoped_instLevels_of_not_hasFvar h.1 _ _)
  | .pi ty b i slots, h => by
    rw [Val.Below] at h
    rw [Val.rb]
    exact Expr.WScoped.instantiateList (Belows.wscoped slots h.2) 0
      (wscoped_instLevels_of_not_hasFvar h.1 _ _)
  | .app hd args, h => by
    rw [Val.Below] at h
    rw [Val.rb]
    exact Expr.WScoped.mkAppN (Val.Below.wscoped hd h.1) (Belows.wscoped args h.2)
  | .proj _ _ v, h => by
    rw [Val.Below] at h
    rw [Val.rb, Expr.WScoped]
    exact Val.Below.wscoped v h
  | .thunk e i slots, h => by
    rw [Val.Below] at h
    rw [Val.rb]
    exact Expr.WScoped.instantiateList (Belows.wscoped slots h.2) 0
      (wscoped_instLevels_of_not_hasFvar h.1 _ _)
theorem Belows.wscoped {d : Nat} : ∀ (vs : List Val), Belows d vs →
    ∀ x ∈ rbs vs, Expr.WScoped d x
  | [], _ => fun _ hx => nomatch hx
  | v :: vs, h => by
    rw [Belows] at h
    intro x hx
    rw [rbs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Val.Below.wscoped v h.1
    · exact Belows.wscoped vs h.2 x hx
end

/-- A frame at a depth, lowered to a depth at which the term is scoped. -/
theorem frame_lower {d l : Nat} {e : Expr} (h : Sem.Frame d e) (hw : Expr.WScoped l e) :
    Sem.Frame l e := ⟨hw, h.2.1, h.2.2⟩

theorem frame_raise {d l : Nat} {e : Expr} (h : Sem.Frame l e) (hld : l ≤ d) : Sem.Frame d e :=
  ⟨h.1.mono hld, h.2.1, h.2.2⟩

/-! ## Rows are monotone in the depth -/

variable {M : Name → List Nat → V} {l d : Nat}

theorem RedAt.mono {e e' : Expr} (h : RedAt M l e e') (hw : Expr.WScoped l e) (hld : l ≤ d) :
    RedAt M d e e' := fun φ hf =>
  let ⟨a, b, c⟩ := h φ (frame_lower hf hw)
  ⟨frame_raise a hld, b, c⟩

theorem RedAtU.mono {e e' : Expr} (h : RedAtU M l e e') (hw : Expr.WScoped l e) (hld : l ≤ d) :
    RedAtU M d e e' := fun φ hf =>
  let ⟨a, b, c⟩ := h φ (frame_lower hf hw)
  ⟨frame_raise a hld, b, c⟩

theorem ConvAt.mono {a b : Expr} (h : ConvAt M l a b) (hwa : Expr.WScoped l a)
    (hwb : Expr.WScoped l b) (_hld : l ≤ d) : ConvAt M d a b := fun φ hfa hfb =>
  h φ (frame_lower hfa hwa) (frame_lower hfb hwb)

theorem InferAt.mono {e t : Expr} (h : InferAt M l e t) (hw : Expr.WScoped l e) (hld : l ≤ d) :
    InferAt M d e t := fun φ hf =>
  let ⟨a, b, c⟩ := h φ (frame_lower hf hw)
  ⟨frame_raise a hld, b, c⟩

theorem InferIOAt.mono {e t : Expr} (h : InferIOAt M l e t) (hw : Expr.WScoped l e)
    (hld : l ≤ d) : InferIOAt M d e t := fun φ hf =>
  let ⟨a, b, c⟩ := h φ (frame_lower hf hw)
  ⟨frame_raise a hld, b, c⟩

theorem PtAt.mono {e : Expr} (h : PtAt M l e) (hw : Expr.WScoped l e) (_hld : l ≤ d) :
    PtAt M d e := fun φ hf => h φ (frame_lower hf hw)

end NM
