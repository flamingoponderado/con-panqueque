import ConPanqueque.NM.Res
import ConPanqueque.NM.Whnf0

/-!
# NM/Below: a value in scope at a depth

`v.Below d`: every variable of `v` has a level below `d`, and its type is in scope at its own
level, hereditarily (the value-side reading of con-leche's `WScoped d v.rb`; frame slots a
node does not use are included, `dummy` is in scope everywhere).  PROOF-ARCH §11: the claim of
a value is made at the depths at which it is `Below`.  This module is the mirror of
`NM/Res.lean`: monotone in the depth, kept by `eval`, trimming, `mkApp` and the steps.
-/

namespace NM
open ConLeche ConLeche.Verify

mutual
/-- **The value is in scope at depth `d`.** -/
def Val.Below (d : Nat) : Val → Prop
  | .dummy => True
  | .sort _ => True
  | .lit _ => True
  | .const _ _ => True
  | .var l ty => l < d ∧ ty.Below l
  | .lam ty b _ slots => (Expr.lam ty b).hasFvar = false ∧ Belows d slots
  | .pi ty b _ slots => (Expr.forallE ty b).hasFvar = false ∧ Belows d slots
  | .app h args => h.Below d ∧ Belows d args
  | .proj _ _ v => v.Below d
  | .thunk e _ slots => e.hasFvar = false ∧ Belows d slots
/-- All of a list are in scope. -/
def Belows (d : Nat) : List Val → Prop
  | [] => True
  | v :: vs => v.Below d ∧ Belows d vs
end

theorem Belows_iff {d : Nat} : ∀ {vs : List Val}, Belows d vs ↔ ∀ v ∈ vs, v.Below d
  | [] => by simp [Belows]
  | v :: vs => by simp [Belows, Belows_iff (vs := vs)]

theorem Belows.append {d : Nat} {vs ws : List Val} (h1 : Belows d vs) (h2 : Belows d ws) :
    Belows d (vs ++ ws) := by
  rw [Belows_iff] at *
  intro v hv
  exact (List.mem_append.mp hv).elim (h1 v) (h2 v)

/-! ## Monotone in the depth -/

mutual
theorem Val.Below.mono {d d' : Nat} (hd : d ≤ d') : ∀ (v : Val), v.Below d → v.Below d'
  | .dummy, _ => trivial
  | .sort _, _ => trivial
  | .lit _, _ => trivial
  | .const _ _, _ => trivial
  | .var _ _, h => by rw [Val.Below] at h ⊢; exact ⟨Nat.lt_of_lt_of_le h.1 hd, h.2⟩
  | .lam _ _ _ slots, h => by rw [Val.Below] at h ⊢; exact ⟨h.1, Belows.mono hd slots h.2⟩
  | .pi _ _ _ slots, h => by rw [Val.Below] at h ⊢; exact ⟨h.1, Belows.mono hd slots h.2⟩
  | .app hd' args, h => by
    rw [Val.Below] at h ⊢; exact ⟨Val.Below.mono hd hd' h.1, Belows.mono hd args h.2⟩
  | .proj _ _ v, h => by rw [Val.Below] at h ⊢; exact Val.Below.mono hd v h
  | .thunk _ _ slots, h => by rw [Val.Below] at h ⊢; exact ⟨h.1, Belows.mono hd slots h.2⟩
theorem Belows.mono {d d' : Nat} (hd : d ≤ d') : ∀ (vs : List Val), Belows d vs → Belows d' vs
  | [], _ => trivial
  | v :: vs, h => by rw [Belows] at h ⊢; exact ⟨Val.Below.mono hd v h.1, Belows.mono hd vs h.2⟩
end

/-! ## Kept by the constructions -/

theorem Belows_trimGo {d : Nat} {m : Mask} {slots : List Val} {k : Nat} (h : Belows d slots) :
    Belows d (trimGo m k slots) := by
  rw [Belows_iff] at *
  intro v hv
  rcases trimGo_mem hv with hv | rfl
  · exact h v hv
  · trivial

theorem Below_mkApp {d : Nat} {f : Val} {more : List Val} (hf : f.Below d) (hm : Belows d more) :
    (mkApp f more).Below d := by
  cases more with
  | nil => exact hf
  | cons x xs =>
    cases f with
    | app h args =>
      rw [Val.Below] at hf
      show (Val.app h (args ++ x :: xs)).Below d
      rw [Val.Below]; exact ⟨hf.1, hf.2.append hm⟩
    | _ =>
      show (Val.app _ (x :: xs)).Below d
      rw [Val.Below]; exact ⟨hf, hm⟩

theorem Frame.lookup_below {d : Nat} {fr : Frame} {i : Nat} {v : Val} (hs : Belows d fr.slots)
    (h : fr.lookup i = some v) : v.Below d :=
  Belows_iff.mp hs v (List.mem_of_getElem? (Frame.lookup_some h).1)

/-- The body under a λ-telescope has no free variable if the telescope has none. -/
theorem hasFvar_stripLams : ∀ (k : Nat) (e : Expr) {bs : List Expr} {b : Expr},
    e.stripLams k = some (bs, b) → e.hasFvar = false → b.hasFvar = false
  | 0, e, bs, b, h, hF => by
    simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact hF
  | k + 1, .lam ty body, bs, b, h, hF => by
    simp only [Expr.stripLams, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₀, b₀⟩, h0, h1⟩ := h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
    exact hasFvar_stripLams k body h0 hF.2
  | _ + 1, .bvar _, _, _, h, _ | _ + 1, .fvar _ _, _, _, h, _ | _ + 1, .sort _, _, _, h, _
  | _ + 1, .const _ _, _, _, h, _ | _ + 1, .app _ _, _, _, h, _
  | _ + 1, .forallE _ _, _, _, h, _ | _ + 1, .letE _ _ _, _, _, h, _ | _ + 1, .lit _, _, _, h, _
  | _ + 1, .proj _ _ _, _, _, h, _ => by simp [Expr.stripLams] at h

/-- **`eval` keeps the scope.** -/
theorem eval_evalSp_below {d : Nat} : ∀ (e : Expr) (fr : Frame), e.hasFvar = false →
    Belows d fr.slots →
    (∀ v, eval e fr = some v → v.Below d) ∧
    (∀ h args, evalSp e fr = some (h, args) → h.Below d ∧ Belows d args) := by
  intro e
  induction e with
  | bvar i =>
    intro fr hF hs
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; exact Frame.lookup_below hs h
    · rw [evalSp, Option.map_eq_some_iff] at hsp
      obtain ⟨v, h, he⟩ := hsp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨Frame.lookup_below hs h, trivial⟩
  | fvar _ _ =>
    intro fr hF _
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; exact nomatch h
    · rw [evalSp] at hsp; exact nomatch hsp
  | sort u =>
    intro fr hF _
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h; trivial
    · rw [evalSp] at hsp; exact nomatch hsp
  | const c us =>
    intro fr hF _
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h; trivial
    · rw [evalSp] at hsp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
      exact ⟨trivial, trivial⟩
  | lit l =>
    intro fr hF _
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h; trivial
    · rw [evalSp] at hsp; exact nomatch hsp
  | proj s j e ih =>
    intro fr hF hs
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      rw [Val.Below]; exact (ih fr hF hs).1 w hw
    · rw [evalSp, Option.map_eq_some_iff] at hsp
      obtain ⟨w, hw, hx⟩ := hsp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact ⟨by rw [Val.Below]; exact (ih fr hF hs).1 w hw, trivial⟩
  | lam ty b _ _ =>
    intro fr hF hs
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h
      rw [Val.Below]; exact ⟨hF, Belows_trimGo hs⟩
    · rw [evalSp] at hsp; exact nomatch hsp
  | forallE ty b _ _ =>
    intro fr hF hs
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h
      rw [Val.Below]; exact ⟨hF, Belows_trimGo hs⟩
    · rw [evalSp] at hsp; exact nomatch hsp
  | letE ty x b _ _ _ =>
    intro fr hF hs
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h
      rw [Val.Below]; exact ⟨hF, Belows_trimGo hs⟩
    · rw [evalSp] at hsp; exact nomatch hsp
  | app f a ihf iha =>
    intro fr hF hs
    have hFf : f.hasFvar = false := by
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF; exact hF.1
    have hFa : a.hasFvar = false := by
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF; exact hF.2
    have spine : ∀ (fr : Frame), Belows d fr.slots → ∀ h args v,
        evalSp f fr = some (h, args) → eval a fr = some v → h.Below d ∧ Belows d (args ++ [v]) := by
      intro fr hs h args v h1 h2
      obtain ⟨h3, h4⟩ := (ihf fr hFf hs).2 h args h1
      exact ⟨h3, h4.append (by rw [Belows]; exact ⟨(iha fr hFa hs).1 v h2, trivial⟩)⟩
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h
      dsimp only at h
      split at h
      · split at h
        · rename_i hd args w h1 h2
          obtain rfl := Option.some.inj h
          obtain ⟨h3, h4⟩ := spine _ (Belows_trimGo hs) hd args w h1 h2
          exact Below_mkApp h3 h4
        · exact nomatch h
      · obtain rfl := Option.some.inj h
        rw [Val.Below]; exact ⟨hF, Belows_trimGo hs⟩
    · rw [evalSp] at hsp
      split at hsp
      · rename_i hd as w h1 h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
        exact spine fr hs _ as w h1 h2
      · exact nomatch hsp

theorem eval_below {d : Nat} {e : Expr} {fr : Frame} {v : Val} (hF : e.hasFvar = false)
    (hs : Belows d fr.slots) (h : eval e fr = some v) : v.Below d :=
  (eval_evalSp_below e fr hF hs).1 v h

theorem evalTrim_below {d : Nat} {e : Expr} {fr : Frame} {v : Val} (hF : e.hasFvar = false)
    (hs : Belows d fr.slots) (h : eval e (trimFor e fr) = some v) : v.Below d :=
  eval_below (fr := trimFor e fr) hF (Belows_trimGo hs) h

theorem evalHeadArgs_below {d : Nat} : ∀ (e : Expr) (fr : Frame) (h : Val) (args : List Val),
    e.hasFvar = false → Belows d fr.slots → evalHeadArgs e fr = some (h, args) →
    h.Below d ∧ Belows d args := by
  have leaf : ∀ (e : Expr) (fr : Frame) (h : Val) (args : List Val), e.hasFvar = false →
      Belows d fr.slots →
      (eval e fr).map (·, ([] : List Val)) = some (h, args) → h.Below d ∧ Belows d args := by
    intro e fr h args hF hs hm
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨v, hv, heq⟩ := hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨eval_below hF hs hv, trivial⟩
  intro e
  induction e with
  | app f a ihf _ =>
    intro fr h args hF hs hm
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
    rw [evalHeadArgs] at hm
    split at hm
    · rename_i hd as w hs' hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      obtain ⟨h1, h2⟩ := ihf fr hd as hF.1 hs hs'
      exact ⟨h1, h2.append (by rw [Belows]; exact ⟨eval_below hF.2 hs hw, trivial⟩)⟩
    · exact nomatch hm
  | bvar _ => intro fr h args hF hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args hF hs hm
  | fvar _ _ => intro fr h args hF hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args hF hs hm
  | sort _ => intro fr h args hF hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args hF hs hm
  | const _ _ => intro fr h args hF hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args hF hs hm
  | lam _ _ => intro fr h args hF hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args hF hs hm
  | forallE _ _ => intro fr h args hF hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args hF hs hm
  | letE _ _ _ => intro fr h args hF hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args hF hs hm
  | lit _ => intro fr h args hF hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args hF hs hm
  | proj _ _ _ => intro fr h args hF hs hm; rw [evalHeadArgs] at hm; exact leaf _ fr h args hF hs hm

/-! ## Kept by the steps -/

theorem betaStep_below {d : Nat} {ty b : Expr} {inst : Inst} {slots : List Val} {a : Val}
    {rest : List Val} {v : Val} {rest' : List Val} (hf : (Val.lam ty b inst slots).Below d)
    (ha : a.Below d) (hr : Belows d rest) (h : betaStep b inst slots a rest = some (v, rest')) :
    v.Below d ∧ Belows d rest' := by
  rw [Val.Below] at hf
  unfold betaStep at h
  dsimp only at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨w, hw, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hFb : b.hasFvar = false := by
    have := hf.1
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at this; exact this.2
  obtain ⟨-, bs, hbs⟩ := betaTarget_spec b rest.length
  refine ⟨evalTrim_below (hasFvar_stripLams _ _ hbs hFb) ?_ hw,
    Belows_iff.mpr fun x hx => Belows_iff.mp hr x (List.mem_of_mem_drop hx)⟩
  refine Belows.append (Belows_iff.mpr fun x hx => ?_) (by rw [Belows]; exact ⟨ha, hf.2⟩)
  exact Belows_iff.mp hr x (List.mem_of_mem_take (List.mem_reverse.mp hx))

theorem zetaStep_below {d : Nat} {v b : Expr} {fr : Frame} {r : Val} (hFv : v.hasFvar = false)
    (hFb : b.hasFvar = false) (hs : Belows d fr.slots)
    (h : zetaStep v b fr = some r) : r.Below d := by
  unfold zetaStep at h
  split at h
  · rename_i x hx
    exact evalTrim_below (fr := ⟨fr.inst, x :: fr.slots⟩) hFb
      (by rw [Belows]; exact ⟨eval_below hFv hs hx, hs⟩) h
  · exact nomatch h

/-- A δ body is closed: in scope at every depth. -/
theorem deltaBody_below {env : Env} (hwf : EnvWF env) {c : Name} {us : List Level} {body : Val}
    (d : Nat) (h : deltaBody env c us = some body) : body.Below d := by
  unfold deltaBody at h
  split at h
  · rename_i cv value hint hf
    split at h
    · obtain ⟨-, -, -, -, hdef, -⟩ := hwf.consts _ (Env.find?_mem hf)
      exact eval_below (fr := Frame.root _) (hdef cv value hint rfl).1 trivial h
    · exact nomatch h
  · exact nomatch h

theorem Val.headArgs_below {d : Nat} {v h : Val} {args : List Val} (hv : v.Below d)
    (hh : v.headArgs = (h, args)) : h.Below d ∧ Belows d args := by
  cases v with
  | app hd as =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    rw [Val.Below] at hv
    exact hv
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    exact ⟨hv, trivial⟩

theorem projStep_below {env : Env} {d : Nat} {s : Name} {i : Nat} {c r : Val} (hc : c.Below d)
    (h : projStep env s i c = some r) : r.Below d := by
  unfold projStep at h
  split at h
  · rename_i k us args hha
    have hargs : Belows d args := (Val.headArgs_below hc hha).2
    split at h
    · split at h
      · split at h
        · exact Belows_iff.mp hargs r (List.mem_of_getElem? h)
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

end NM
