import ConPanqueque.NM.Step
import ConLeche.Verify.EnvExt.Reads

/-!
# NM/Res: values resolve in the environment (the support of rows)

`Val.Res env v`: every node inside `v`, every constant and every structure name resolves in
`env`, hereditarily.  Then `v.rb` has its support in `env` (`Val.Res.supp`), which is what the
survival of rows across environment growth asks (`RedRow.agree` … in `NM/Sem.lean`).  Preserved
by `eval` and by the weak-head steps; monotone in the environment.
-/

namespace NM
open ConLeche ConLeche.Verify

mutual
/-- **The value resolves in `env`.** -/
def Val.Res (env : Env) : Val → Prop
  | .dummy => True
  | .sort _ => True
  | .lit l => Verify.Res env (.lit l)
  | .const c _ => (env.find? c).isSome = true
  | .var _ ty => ty.Res env
  | .lam ty b _ slots => Verify.Res env (.lam ty b) ∧ Ress env slots
  | .pi ty b _ slots => Verify.Res env (.forallE ty b) ∧ Ress env slots
  | .app h args => h.Res env ∧ Ress env args
  | .proj s _ v => (env.find? s).isSome = true ∧ v.Res env
  | .thunk e _ slots => Verify.Res env e ∧ Ress env slots
/-- All of a list resolve. -/
def Ress (env : Env) : List Val → Prop
  | [] => True
  | v :: vs => v.Res env ∧ Ress env vs
end

theorem Ress_iff {env : Env} : ∀ {vs : List Val}, Ress env vs ↔ ∀ v ∈ vs, v.Res env
  | [] => by simp [Ress]
  | v :: vs => by simp [Ress, Ress_iff (vs := vs)]

theorem Ress.append {env : Env} {vs ws : List Val} (h1 : Ress env vs) (h2 : Ress env ws) :
    Ress env (vs ++ ws) := by
  rw [Ress_iff] at *
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact h1 v h
  · exact h2 v h

theorem res_clos {env : Env} {e : Expr} (i : Inst) {vs : List Expr} (he : Verify.Res env e)
    (hvs : ∀ v ∈ vs, Verify.Res env v) : Verify.Res env (clos e i vs) :=
  res_instantiateList hvs 0 (res_inst _ _ he)

mutual
/-- **A resolving value reads back as a resolving term.** -/
theorem Val.Res.rb {env : Env} : ∀ (v : Val), v.Res env → Verify.Res env v.rb
  | .dummy, _ => rfl
  | .sort _, _ => rfl
  | .lit _, h => by rw [Val.Res] at h; exact h
  | .const _ _, h => by rw [Val.Res] at h; exact h
  | .var _ ty, h => by
    rw [Val.Res] at h
    show (Expr.fvar _ ty.rb).constsResolve env = true
    rw [Expr.constsResolve]; exact Val.Res.rb ty h
  | .lam _ _ i slots, h => by
    rw [Val.Res] at h; rw [Val.rb]; exact res_clos i h.1 (Ress.rbs slots h.2)
  | .pi _ _ i slots, h => by
    rw [Val.Res] at h; rw [Val.rb]; exact res_clos i h.1 (Ress.rbs slots h.2)
  | .app hd args, h => by
    rw [Val.Res] at h; rw [Val.rb]; exact res_mkAppN (Val.Res.rb hd h.1) (Ress.rbs args h.2)
  | .proj _ _ v, h => by
    rw [Val.Res] at h
    show (Expr.proj _ _ v.rb).constsResolve env = true
    rw [Expr.constsResolve, Bool.and_eq_true]; exact ⟨h.1, Val.Res.rb v h.2⟩
  | .thunk _ i slots, h => by
    rw [Val.Res] at h; rw [Val.rb]; exact res_clos i h.1 (Ress.rbs slots h.2)
theorem Ress.rbs {env : Env} : ∀ (vs : List Val), Ress env vs → ∀ x ∈ rbs vs, Verify.Res env x
  | [], _ => fun _ hx => nomatch hx
  | v :: vs, h => by
    rw [Ress] at h
    intro x hx
    rw [NM.rbs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Val.Res.rb v h.1
    · exact Ress.rbs vs h.2 x hx
end

/-- A resolving term's leaves' annotations resolve. -/
theorem leaves_res {env : Env} : ∀ (e : Expr), Verify.Res env e →
    ∀ l ∈ e.fvarLeaves, l.2.constsResolve env = true := by
  intro e
  induction e with
  | fvar i ty ih =>
    intro h l hl
    have h' : Verify.Res env ty := by simpa [Verify.Res, Expr.constsResolve] using h
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h'
    · exact ih h' l hl
  | app f a ihf iha =>
    intro h l hl
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at h
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact ihf h.1 l hl
    · exact iha h.2 l hl
  | lam t b iht ihb =>
    intro h l hl
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at h
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact iht h.1 l hl
    · exact ihb h.2 l hl
  | forallE t b iht ihb =>
    intro h l hl
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at h
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact iht h.1 l hl
    · exact ihb h.2 l hl
  | letE t v b iht ihv ihb =>
    intro h l hl
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at h
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact iht h.1.1 l hl
      · exact ihv h.1.2 l hl
    · exact ihb h.2 l hl
  | proj s i e ih =>
    intro h l hl
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at h
    rw [Expr.fvarLeaves] at hl
    exact ih h.2 l hl
  | bvar _ => intro _ l hl; simp [Expr.fvarLeaves] at hl
  | sort _ => intro _ l hl; simp [Expr.fvarLeaves] at hl
  | const _ _ => intro _ l hl; simp [Expr.fvarLeaves] at hl
  | lit _ => intro _ l hl; simp [Expr.fvarLeaves] at hl

/-- **The support of a resolving value's readback** (`Supp` of `NM/Sem.lean`). -/
theorem Val.Res.supp {env : Env} {v : Val} (h : v.Res env) : Supp env v.rb :=
  ⟨h.rb v, leaves_res _ (h.rb v)⟩

/-! ## Monotone in the environment -/

mutual
theorem Val.Res.mono {env env' : Env}
    (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) :
    ∀ (v : Val), v.Res env → v.Res env'
  | .dummy, _ => trivial
  | .sort _, _ => trivial
  | .lit _, h => by rw [Val.Res] at h ⊢; exact Expr.constsResolve_of_find hf h
  | .const _ _, h => by rw [Val.Res] at h ⊢; exact hf _ h
  | .var _ ty, h => by rw [Val.Res] at h ⊢; exact Val.Res.mono hf ty h
  | .lam _ _ _ slots, h => by
    rw [Val.Res] at h ⊢; exact ⟨Expr.constsResolve_of_find hf h.1, Ress.mono hf slots h.2⟩
  | .pi _ _ _ slots, h => by
    rw [Val.Res] at h ⊢; exact ⟨Expr.constsResolve_of_find hf h.1, Ress.mono hf slots h.2⟩
  | .app hd args, h => by
    rw [Val.Res] at h ⊢; exact ⟨Val.Res.mono hf hd h.1, Ress.mono hf args h.2⟩
  | .proj _ _ v, h => by rw [Val.Res] at h ⊢; exact ⟨hf _ h.1, Val.Res.mono hf v h.2⟩
  | .thunk _ _ slots, h => by
    rw [Val.Res] at h ⊢; exact ⟨Expr.constsResolve_of_find hf h.1, Ress.mono hf slots h.2⟩
theorem Ress.mono {env env' : Env}
    (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) :
    ∀ (vs : List Val), Ress env vs → Ress env' vs
  | [], _ => trivial
  | v :: vs, h => by rw [Ress] at h ⊢; exact ⟨Val.Res.mono hf v h.1, Ress.mono hf vs h.2⟩
end

/-! ## Preserved by the constructions -/

theorem Ress_trimGo {env : Env} {m : Mask} {slots : List Val} {k : Nat} (h : Ress env slots) :
    Ress env (trimGo m k slots) := by
  rw [Ress_iff] at *
  intro v hv
  rcases trimGo_mem hv with hv | rfl
  · exact h v hv
  · trivial

theorem Res_mkApp {env : Env} {f : Val} {more : List Val} (hf : f.Res env) (hm : Ress env more) :
    (mkApp f more).Res env := by
  cases more with
  | nil => exact hf
  | cons x xs =>
    cases f with
    | app h args =>
      rw [Val.Res] at hf
      show (Val.app h (args ++ x :: xs)).Res env
      rw [Val.Res]; exact ⟨hf.1, hf.2.append hm⟩
    | _ =>
      show (Val.app _ (x :: xs)).Res env
      rw [Val.Res]; exact ⟨hf, hm⟩

theorem Frame.lookup_res {env : Env} {fr : Frame} {i : Nat} {v : Val} (hs : Ress env fr.slots)
    (h : fr.lookup i = some v) : v.Res env :=
  Ress_iff.mp hs v (List.mem_of_getElem? (Frame.lookup_some h).1)

/-- **`eval` keeps resolution.** -/
theorem eval_evalSp_res {env : Env} : ∀ (e : Expr) (fr : Frame), Verify.Res env e →
    Ress env fr.slots →
    (∀ v, eval e fr = some v → v.Res env) ∧
    (∀ h args, evalSp e fr = some (h, args) → h.Res env ∧ Ress env args) := by
  intro e
  induction e with
  | bvar i =>
    intro fr _ hs
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; exact Frame.lookup_res hs h
    · rw [evalSp, Option.map_eq_some_iff] at hsp
      obtain ⟨v, h, he⟩ := hsp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨Frame.lookup_res hs h, trivial⟩
  | fvar _ _ =>
    intro fr _ _
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; exact nomatch h
    · rw [evalSp] at hsp; exact nomatch hsp
  | sort u =>
    intro fr _ _
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h; trivial
    · rw [evalSp] at hsp; exact nomatch hsp
  | const c us =>
    intro fr he _
    have hc : (env.find? c).isSome = true := by simpa [Verify.Res, Expr.constsResolve] using he
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h; rw [Val.Res]; exact hc
    · rw [evalSp] at hsp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
      exact ⟨by rw [Val.Res]; exact hc, trivial⟩
  | lit l =>
    intro fr he _
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h; rw [Val.Res]; exact he
    · rw [evalSp] at hsp; exact nomatch hsp
  | proj s j e ih =>
    intro fr he hs
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at he
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      rw [Val.Res]; exact ⟨he.1, (ih fr he.2 hs).1 w hw⟩
    · rw [evalSp, Option.map_eq_some_iff] at hsp
      obtain ⟨w, hw, hx⟩ := hsp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact ⟨by rw [Val.Res]; exact ⟨he.1, (ih fr he.2 hs).1 w hw⟩, trivial⟩
  | lam ty b _ _ =>
    intro fr he hs
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h
      rw [Val.Res]; exact ⟨he, Ress_trimGo hs⟩
    · rw [evalSp] at hsp; exact nomatch hsp
  | forallE ty b _ _ =>
    intro fr he hs
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h
      rw [Val.Res]; exact ⟨he, Ress_trimGo hs⟩
    · rw [evalSp] at hsp; exact nomatch hsp
  | letE ty x b _ _ _ =>
    intro fr he hs
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h; obtain rfl := Option.some.inj h
      rw [Val.Res]; exact ⟨he, Ress_trimGo hs⟩
    · rw [evalSp] at hsp; exact nomatch hsp
  | app f a ihf iha =>
    intro fr he hs
    have he' := he
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at he'
    have spine : ∀ (fr : Frame), Ress env fr.slots → ∀ h args v,
        evalSp f fr = some (h, args) → eval a fr = some v → h.Res env ∧ Ress env (args ++ [v]) := by
      intro fr hs h args v h1 h2
      obtain ⟨h3, h4⟩ := (ihf fr he'.1 hs).2 h args h1
      exact ⟨h3, h4.append (by rw [Ress]; exact ⟨(iha fr he'.2 hs).1 v h2, trivial⟩)⟩
    refine ⟨fun v h => ?_, fun h args hsp => ?_⟩
    · rw [eval] at h
      dsimp only at h
      split at h
      · split at h
        · rename_i hd args w h1 h2
          obtain rfl := Option.some.inj h
          obtain ⟨h3, h4⟩ := spine _ (Ress_trimGo hs) hd args w h1 h2
          exact Res_mkApp h3 h4
        · exact nomatch h
      · obtain rfl := Option.some.inj h
        rw [Val.Res]; exact ⟨he, Ress_trimGo hs⟩
    · rw [evalSp] at hsp
      split at hsp
      · rename_i hd as w h1 h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
        exact spine fr hs _ as w h1 h2
      · exact nomatch hsp

theorem eval_res {env : Env} {e : Expr} {fr : Frame} {v : Val} (he : Verify.Res env e)
    (hs : Ress env fr.slots) (h : eval e fr = some v) : v.Res env :=
  (eval_evalSp_res e fr he hs).1 v h

/-- The body under a λ-telescope resolves. -/
theorem res_stripLams {env : Env} : ∀ (k : Nat) (e : Expr) {bs : List Expr} {b : Expr},
    e.stripLams k = some (bs, b) → Verify.Res env e → Verify.Res env b
  | 0, e, bs, b, h, he => by
    simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact he
  | k + 1, .lam ty body, bs, b, h, he => by
    simp only [Expr.stripLams, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₀, b₀⟩, h0, h1⟩ := h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at he
    exact res_stripLams k body h0 he.2
  | _ + 1, .bvar _, _, _, h, _ | _ + 1, .fvar _ _, _, _, h, _ | _ + 1, .sort _, _, _, h, _
  | _ + 1, .const _ _, _, _, h, _ | _ + 1, .app _ _, _, _, h, _
  | _ + 1, .forallE _ _, _, _, h, _ | _ + 1, .letE _ _ _, _, _, h, _
  | _ + 1, .lit _, _, _, h, _ | _ + 1, .proj _ _ _, _, _, h, _ => by
    simp [Expr.stripLams] at h

/-- **β keeps resolution.** -/
theorem betaStep_res {env : Env} {ty b : Expr} {inst : Inst} {slots : List Val} {a : Val}
    {rest : List Val} {v : Val} {rest' : List Val} (hf : (Val.lam ty b inst slots).Res env)
    (ha : a.Res env) (hr : Ress env rest) (h : betaStep b inst slots a rest = some (v, rest')) :
    v.Res env ∧ Ress env rest' := by
  rw [Val.Res] at hf
  unfold betaStep at h
  dsimp only at h
  obtain ⟨-, bs, hs⟩ := betaTarget_spec b rest.length
  rw [Option.map_eq_some_iff] at h
  obtain ⟨w, hw, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hb : Verify.Res env b := by
    have := hf.1; simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at this; exact this.2
  refine ⟨eval_res (res_stripLams _ b hs hb) (Ress_trimGo ?_) hw,
    Ress_iff.mpr fun x hx => Ress_iff.mp hr x (List.mem_of_mem_drop hx)⟩
  refine Ress.append (Ress_iff.mpr fun x hx => ?_) (by rw [Ress]; exact ⟨ha, hf.2⟩)
  exact Ress_iff.mp hr x (List.mem_of_mem_take (List.mem_reverse.mp hx))

/-- **ζ keeps resolution.** -/
theorem zetaStep_res {env : Env} {ty v b : Expr} {fr : Frame} {r : Val}
    (he : Verify.Res env (.letE ty v b)) (hs : Ress env fr.slots) (h : zetaStep v b fr = some r) :
    r.Res env := by
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at he
  unfold zetaStep at h
  split at h
  · rename_i x hx
    exact eval_res he.2 (Ress_trimGo (by rw [Ress]; exact ⟨eval_res he.1.2 hs hx, hs⟩)) h
  · exact nomatch h

/-- **δ keeps resolution** (the stored value resolves, by `EnvWF`). -/
theorem deltaBody_res {env : Env} (hwf : EnvWF env) {c : Name} {us : List Level} {body : Val}
    (h : deltaBody env c us = some body) : body.Res env := by
  unfold deltaBody at h
  split at h
  · rename_i cv value hint hfind
    split at h
    · obtain ⟨-, -, -, -, hval, -⟩ := hwf.consts _ (Env.find?_mem hfind)
      exact eval_res (fr := Frame.root _) (hval cv value hint rfl).2.2.1 trivial h
    · exact nomatch h
  · exact nomatch h

/-- **The projection step keeps resolution.** -/
theorem projStep_res {env : Env} {s : Name} {i : Nat} {c r : Val} (hc : c.Res env)
    (h : projStep env s i c = some r) : r.Res env := by
  unfold projStep at h
  split at h
  · rename_i k us args hha
    have hargs : Ress env args := by
      cases c with
      | app hd as =>
        rw [Val.Res] at hc
        obtain ⟨-, rfl⟩ := Prod.mk.inj hha
        exact hc.2
      | _ =>
        obtain ⟨-, rfl⟩ := Prod.mk.inj hha
        trivial
    split at h
    · split at h
      · split at h
        · exact Ress_iff.mp hargs r (List.mem_of_getElem? h)
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

end NM
