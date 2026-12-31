import ConPanqueque.Lift.Trial.BkKo

/-!
# Trial: the constants of a generated rule

A generated rule has the parts of the recursor's type: the binders of the prefix, the constructor's fields, the walked types of the recursive ones.  So its constants exist where those of the type do (**`RuT.resolves`**), but for the recursors it calls.  `nrz` looks past the annotations of free variables, which closing a telescope drops.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- The constants of `e` exist; the annotations of its variables are not looked at. -/
def nrz (env : Env) : Expr → Bool
  | .fvar _ _ => true
  | .app f a => nrz env f && nrz env a
  | .lam t b | .forallE t b => nrz env t && nrz env b
  | .letE t v b => nrz env t && nrz env v && nrz env b
  | .proj s _ e => (env.find? s).isSome && nrz env e
  | .bvar i => Expr.constsResolve env (.bvar i)
  | .sort u => Expr.constsResolve env (.sort u)
  | .const n us => Expr.constsResolve env (.const n us)
  | .lit l => Expr.constsResolve env (.lit l)

theorem nrz_of {env : Env} : ∀ {e : Expr}, e.constsResolve env = true → nrz env e = true
  | .fvar _ _, _ => rfl
  | .app f a, h => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true] at h ⊢; exact ⟨nrz_of h.1, nrz_of h.2⟩
  | .lam f a, h => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true] at h ⊢; exact ⟨nrz_of h.1, nrz_of h.2⟩
  | .forallE f a, h => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true] at h ⊢; exact ⟨nrz_of h.1, nrz_of h.2⟩
  | .letE f a b, h => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true] at h ⊢; exact ⟨⟨nrz_of h.1.1, nrz_of h.1.2⟩, nrz_of h.2⟩
  | .proj s i e, h => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true] at h ⊢; exact ⟨h.1, nrz_of h.2⟩
  | .bvar _, h | .sort _, h | .const _ _, h | .lit _, h => h

theorem of_nrz {env : Env} : ∀ {e : Expr}, nrz env e = true → e.hasFvar = false → e.constsResolve env = true
  | .fvar _ _, _, h => nomatch h
  | .app f a, h, g => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true, Expr.hasFvar, Bool.or_eq_false_iff] at h g ⊢; exact ⟨of_nrz h.1 g.1, of_nrz h.2 g.2⟩
  | .lam f a, h, g => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true, Expr.hasFvar, Bool.or_eq_false_iff] at h g ⊢; exact ⟨of_nrz h.1 g.1, of_nrz h.2 g.2⟩
  | .forallE f a, h, g => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true, Expr.hasFvar, Bool.or_eq_false_iff] at h g ⊢; exact ⟨of_nrz h.1 g.1, of_nrz h.2 g.2⟩
  | .letE f a b, h, g => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true, Expr.hasFvar, Bool.or_eq_false_iff] at h g ⊢; exact ⟨⟨of_nrz h.1.1 g.1.1, of_nrz h.1.2 g.1.2⟩, of_nrz h.2 g.2⟩
  | .proj s i e, h, g => by simp only [Expr.constsResolve, nrz, Bool.and_eq_true, Expr.hasFvar] at h g ⊢; exact ⟨h.1, of_nrz h.2 g⟩
  | .bvar _, h, _ | .sort _, h, _ | .const _ _, h, _ | .lit _, h, _ => h

theorem nrz_mono {env env' : Env} (H : ∀ e : Expr, e.constsResolve env = true → e.constsResolve env' = true) (hx : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) : ∀ {e : Expr}, nrz env e = true → nrz env' e = true
  | .fvar _ _, _ => rfl
  | .app f a, h => by simp only [nrz, Bool.and_eq_true] at h ⊢; exact ⟨nrz_mono H hx h.1, nrz_mono H hx h.2⟩
  | .lam f a, h => by simp only [nrz, Bool.and_eq_true] at h ⊢; exact ⟨nrz_mono H hx h.1, nrz_mono H hx h.2⟩
  | .forallE f a, h => by simp only [nrz, Bool.and_eq_true] at h ⊢; exact ⟨nrz_mono H hx h.1, nrz_mono H hx h.2⟩
  | .letE f a b, h => by simp only [nrz, Bool.and_eq_true] at h ⊢; exact ⟨⟨nrz_mono H hx h.1.1, nrz_mono H hx h.1.2⟩, nrz_mono H hx h.2⟩
  | .proj s i e, h => by simp only [nrz, Bool.and_eq_true] at h ⊢; exact ⟨hx _ h.1, nrz_mono H hx h.2⟩
  | .bvar _, h | .sort _, h | .const _ _, h | .lit _, h => H _ h

theorem nrz_inst {env : Env} {i : Nat} {T : Expr} : ∀ (e : Expr) (k : Nat), nrz env (e.instantiate1 (.fvar i T) k) = nrz env e
  | .bvar j, k => by
    unfold Expr.instantiate1
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by simp only [Expr.instantiate1, nrz, nrz_inst f, nrz_inst a]
  | .lam f a, k => by simp only [Expr.instantiate1, nrz, nrz_inst f, nrz_inst a]
  | .forallE f a, k => by simp only [Expr.instantiate1, nrz, nrz_inst f, nrz_inst a]
  | .letE f a b, k => by simp only [Expr.instantiate1, nrz, nrz_inst f, nrz_inst a, nrz_inst b]
  | .proj s j e, k => by simp only [Expr.instantiate1, nrz, nrz_inst e]

theorem nrz_abs {env : Env} {i m : Nat} : ∀ (e : Expr) (c : Nat), nrz env (e.abstractRange i m c) = nrz env e
  | .fvar j T, c => by unfold Expr.abstractRange; split <;> rfl
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by simp only [Expr.abstractRange, nrz, nrz_abs f, nrz_abs a]
  | .lam f a, k => by simp only [Expr.abstractRange, nrz, nrz_abs f, nrz_abs a]
  | .forallE f a, k => by simp only [Expr.abstractRange, nrz, nrz_abs f, nrz_abs a]
  | .letE f a b, k => by simp only [Expr.abstractRange, nrz, nrz_abs f, nrz_abs a, nrz_abs b]
  | .proj s j e, k => by simp only [Expr.abstractRange, nrz, nrz_abs e]

theorem nrz_app {env : Env} : ∀ (as : List Expr) (f : Expr), nrz env (f.mkAppN as) = (nrz env f && as.all (nrz env))
  | [], f => by simp [Expr.mkAppN]
  | a :: as, f => by rw [Expr.mkAppN, nrz_app as, nrz, List.all_cons, Bool.and_assoc]

theorem nrz_close {env : Env} {mk : Expr → Expr → Expr} (hm : ∀ a b, nrz env (mk a b) = (nrz env a && nrz env b)) (i : Nat) (body : Expr) : ∀ (ds : List Expr) (m : Nat), nrz env (closeB mk i ds m body) = (ds.all (nrz env) && nrz env body)
  | [], m => by simp [closeB, nrz_abs]
  | d :: ds, m => by rw [closeB, hm, nrz_abs, nrz_close hm i body ds, List.all_cons, Bool.and_assoc]

/-! ### Properties that opening keeps both ways -/

/-- **A property that a variable for a binder, and a binder for a variable, neither make nor break.** -/
structure Sbi (P : Expr → Prop) : Prop where
  inst : ∀ (e : Expr) i T k, P (e.instantiate1 (.fvar i T) k) ↔ P e

theorem Sbi.cst (env : Env) : Sbi fun e => nrz env e = true := ⟨fun _ _ _ _ => by rw [nrz_inst]⟩

theorem inst_pi {e : Expr} {i k : Nat} {T t b : Expr} (h : e.instantiate1 (.fvar i T) k = .forallE t b) : ∃ t' b', e = .forallE t' b' ∧ t = t'.instantiate1 (.fvar i T) k ∧ b = b'.instantiate1 (.fvar i T) (k + 1) := by
  cases e with
  | bvar j =>
    unfold Expr.instantiate1 at h
    split at h
    · exact nomatch h
    · split at h <;> exact nomatch h
  | forallE t' b' => obtain ⟨rfl, rfl⟩ := Expr.forallE.inj h; exact ⟨_, _, rfl, rfl, rfl⟩
  | _ => exact nomatch h

theorem Sbi.tl {P : Expr → Prop} (h : Sbi P) : ∀ n, Sbi (TlP P n)
  | 0 => h
  | n + 1 => ⟨fun e i T k => ⟨fun ⟨t, b, q, r⟩ => by
      obtain ⟨t', b', rfl, rfl, rfl⟩ := inst_pi q
      exact ⟨_, _, rfl, ((Sbi.tl h n).inst _ _ _ _).1 r⟩, fun ⟨t, b, q, r⟩ => by subst q; exact ⟨_, _, rfl, ((Sbi.tl h n).inst _ _ _ _).2 r⟩⟩⟩

theorem Sbi.dom {Q : Expr → Prop} (h : Sbi Q) : ∀ n, Sbi (DomP Q n)
  | 0 => ⟨fun e i T k => ⟨fun ⟨t, b, q, r⟩ => by
      obtain ⟨t', b', rfl, rfl, rfl⟩ := inst_pi q
      exact ⟨_, _, rfl, (h.inst _ _ _ _).1 r⟩, fun ⟨t, b, q, r⟩ => by subst q; exact ⟨_, _, rfl, (h.inst _ _ _ _).2 r⟩⟩⟩
  | n + 1 => ⟨fun e i T k => ⟨fun ⟨t, b, q, r⟩ => by
      obtain ⟨t', b', rfl, rfl, rfl⟩ := inst_pi q
      exact ⟨_, _, rfl, ((Sbi.dom h n).inst _ _ _ _).1 r⟩, fun ⟨t, b, q, r⟩ => by subst q; exact ⟨_, _, rfl, ((Sbi.dom h n).inst _ _ _ _).2 r⟩⟩⟩

theorem open_cons {n d : Nat} {e r : Expr} {fvs : List Expr} (o : openPisAtFvars (n + 1) e d = some (fvs, r)) : ∃ t b fs, e = .forallE t b ∧ fvs = .fvar d t :: fs ∧ openPisAtFvars n (b.instantiate1 (.fvar d t)) (d + 1) = some (fs, r) := by
  cases e with
  | forallE t b =>
    simp only [openPisAtFvars] at o
    split at o
    · next fs r' o' => simp only [Option.some.injEq, Prod.mk.injEq] at o; obtain ⟨rfl, rfl⟩ := o; exact ⟨_, _, _, rfl, rfl, o'⟩
    · exact nomatch o
  | _ => simp [openPisAtFvars] at o

theorem Sbi.opened {P : Expr → Prop} (h : Sbi P) : ∀ {n d : Nat} {e r : Expr} {fvs : List Expr}, openPisAtFvars n e d = some (fvs, r) → (P r ↔ TlP P n e)
  | 0, d, e, r, fvs, o => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at o
    rw [o.2]; exact Iff.rfl
  | n + 1, d, e, r, fvs, o => by
    obtain ⟨t, b, fs, rfl, rfl, o'⟩ := open_cons o
    rw [Sbi.opened h o', (h.tl n).inst]
    exact ⟨fun q => ⟨_, _, rfl, q⟩, fun ⟨_, _, q, r⟩ => by obtain ⟨rfl, rfl⟩ := Expr.forallE.inj q; exact r⟩

theorem Sbi.domAt {Q : Expr → Prop} (h : Sbi Q) : ∀ {k n d : Nat} {e r : Expr} {fvs : List Expr}, openPisAtFvars n e d = some (fvs, r) → k < n → (Q (fvs.getD k default).fvarTypeD ↔ DomP Q k e)
  | _, 0, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | 0, n + 1, d, e, r, fvs, o, _ => by
    obtain ⟨t, b, fs, rfl, rfl, o'⟩ := open_cons o
    exact ⟨fun q => ⟨_, _, rfl, q⟩, fun ⟨_, _, q, r⟩ => by obtain ⟨rfl, rfl⟩ := Expr.forallE.inj q; exact r⟩
  | k + 1, n + 1, d, e, r, fvs, o, hk => by
    obtain ⟨t, b, fs, rfl, rfl, o'⟩ := open_cons o
    show Q (fs.getD k default).fvarTypeD ↔ _
    rw [Sbi.domAt h o' (Nat.lt_of_succ_lt_succ hk), (h.dom k).inst]
    exact ⟨fun q => ⟨_, _, rfl, q⟩, fun ⟨_, _, q, r⟩ => by obtain ⟨rfl, rfl⟩ := Expr.forallE.inj q; exact r⟩

theorem Sbi.with {Q : Expr → Prop} (h : Sbi Q) : ∀ {fvs : List Expr} {e : Expr} {ws : List Expr} {k : Nat}, targetPiDomsWith fvs e = some ws → (∀ v ∈ fvs, ∃ i T, v = .fvar i T) → k < fvs.length → (Q (ws.getD k default) ↔ DomP Q k e)
  | [], _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | v :: vs, .forallE t b, ws, k, o, hv, hk => by
    obtain ⟨ws', o', rfl⟩ := Option.map_eq_some_iff.1 (show (targetPiDomsWith vs (b.instantiate1 v)).map (t :: ·) = some ws from o)
    obtain ⟨i, T, rfl⟩ := hv v List.mem_cons_self
    cases k with
    | zero => exact ⟨fun q => ⟨_, _, rfl, q⟩, fun ⟨_, _, q, r⟩ => by obtain ⟨rfl, rfl⟩ := Expr.forallE.inj q; exact r⟩
    | succ k =>
      show Q (ws'.getD k default) ↔ _
      rw [Sbi.with h o' (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) (Nat.lt_of_succ_lt_succ hk), (h.dom k).inst]
      exact ⟨fun q => ⟨_, _, rfl, q⟩, fun ⟨_, _, q, r⟩ => by obtain ⟨rfl, rfl⟩ := Expr.forallE.inj q; exact r⟩
  | _ :: _, .bvar _, _, _, o, _, _ | _ :: _, .fvar _ _, _, _, o, _, _ | _ :: _, .sort _, _, _, o, _, _ | _ :: _, .const _ _, _, _, o, _, _ | _ :: _, .app _ _, _, _, o, _, _ | _ :: _, .lam _ _, _, _, o, _, _
  | _ :: _, .letE _ _ _, _, _, o, _, _ | _ :: _, .lit _, _, _, o, _, _ | _ :: _, .proj _ _ _, _, _, o, _, _ => nomatch o

theorem args_inst {i : Nat} {T : Expr} : ∀ (e : Expr) (k : Nat), (e.instantiate1 (.fvar i T) k).getAppArgs = e.getAppArgs.map (·.instantiate1 (.fvar i T) k)
  | .bvar j, k => by
    unfold Expr.instantiate1
    split
    · rfl
    · split <;> rfl
  | .app f a, k => by
    show (Expr.app _ _).getAppArgs = _
    simp only [Expr.getAppArgs, args_inst f, List.map_append, List.map_cons, List.map_nil]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .lam _ _, _ | .forallE _ _, _ | .letE _ _ _, _ | .proj _ _ _, _ => rfl

/-- The arguments of `e` from the place `np` on. -/
def ArP (env : Env) (np : Nat) (e : Expr) : Prop := (e.getAppArgs.drop np).all (nrz env) = true

theorem ArP.sbi (env : Env) (np : Nat) : Sbi (ArP env np) := ⟨fun _ i T k => by
  unfold ArP
  rw [args_inst, ← List.map_drop, List.all_map]
  have : (nrz env ∘ fun x => x.instantiate1 (.fvar i T) k) = nrz env := funext fun x => nrz_inst x k
  rw [this]⟩

theorem opn_fv {n d : Nat} {e r : Expr} {fvs : List Expr} (o : openPisAtFvars n e d = some (fvs, r)) : ∀ v ∈ fvs, ∃ i T, v = .fvar i T := fun v hv => by
  obtain ⟨ds, rfl, -⟩ := fvL_of o
  unfold fvL at hv
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
  exact ⟨_, _, rfl⟩

/-- **What an inductive hypothesis takes from the walked type `w`** of its field. -/
def IhP (env : Env) (np tele : Nat) (w : Expr) : Prop := (∀ k, k < tele → DomP (fun e => nrz env e = true) k w) ∧ TlP (ArP env np) tele w

theorem IhP.sbi (env : Env) (np tele : Nat) : Sbi (IhP env np tele) :=
  ⟨fun _e _i _T _k => and_congr ⟨fun h j hj => (((Sbi.cst env).dom j).inst _ _ _ _).1 (h j hj), fun h j hj => (((Sbi.cst env).dom j).inst _ _ _ _).2 (h j hj)⟩ (((ArP.sbi env np).tl tele).inst _ _ _ _)⟩

theorem nrz_fvs {env : Env} {l : List Expr} (h : ∀ v ∈ l, ∃ i T, v = .fvar i T) : l.all (nrz env) = true := List.all_eq_true.2 fun v hv => by obtain ⟨i, T, rfl⟩ := h v hv; rfl

theorem nrz_mk {env : Env} (lam : Bool) (a b : Expr) : nrz env ((if lam then Expr.lam else Expr.forallE) a b) = (nrz env a && nrz env b) := by cases lam <;> rfl

theorem all_getD {f : Expr → Bool} {l : List Expr} : l.all f = true ↔ ∀ k, k < l.length → f (l.getD k default) = true := by
  rw [List.all_eq_true]
  refine ⟨fun h k hk => ?_, fun h x hx => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact h _ (List.getElem_mem hk)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := h k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at this; exact this

/-- The types of opened variables, one by one. -/
theorem all_doms {env : Env} {n d : Nat} {e r : Expr} {fvs : List Expr} (o : openPisAtFvars n e d = some (fvs, r)) : (fvs.map Expr.fvarTypeD).all (nrz env) = true ↔ ∀ k, k < n → DomP (fun e => nrz env e = true) k e := by
  have hl := ConLeche.Verify.openPisAtFvars_length _ o
  rw [List.all_map, all_getD, hl]
  exact ⟨fun h k hk => ((Sbi.cst env).domAt o hk).1 (h k hk), fun h k hk => ((Sbi.cst env).domAt o hk).2 (h k hk)⟩

/-- **The constants of an inductive hypothesis**, over either binder. -/
theorem IhOk.nrz_iff {env : Env} {lam : Bool} {np ni tele d : Nat} {hd w f r : Expr} (h : IhOk lam np ni tele hd w f d r) (hh : nrz env hd = true) (hf : nrz env f = true) : nrz env r = true ↔ IhP env np tele w := by
  obtain ⟨xs, leaf, o, -, rfl⟩ := h
  have hv := opn_fv o
  unfold ihT
  rw [nrz_close (nrz_mk lam), nrz, nrz_app, nrz_app, hh, hf, nrz_fvs (fun v q => hv v q), Bool.and_self, Bool.and_true, Bool.true_and, Bool.and_eq_true, all_doms o]
  exact and_congr Iff.rfl ((ArP.sbi env np).opened o)

theorem recL_lt {ks : List ClassField} {n : Nat} {e : Nat × Nat × Nat} (h : e ∈ recL ks n) : e.1 < n := by
  unfold recL at h
  obtain ⟨i, h1, h2⟩ := List.mem_filterMap.1 h
  have := List.mem_range.1 h1
  split at h2
  · obtain rfl := Option.some.inj h2; exact this
  · exact nomatch h2

/-- **The binders of a rule resolve where the recursor's type does, the rule where the recursors are.** -/
theorem RuT.resolves {env env' : Env} (H : ∀ e : Expr, e.constsResolve env = true → e.constsResolve env' = true) (hx : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) {Ms : List TargetMajor} {js : List Nat} {PB : List Expr} {nP n j d : Nat} {M : TargetMajor} {Y : ClassCtor}
    {hd : Nat → Option Expr} {E Em : Expr} (hE : RuT PB Ms nP n hd Y E) (hP : PB.all (nrz env) = true) (hM : MinT Ms js nP j M Y d Em) (hm : nrz env Em = true) (hh : ∀ t e, hd t = some e → nrz env' e = true) :
    nrz env' E = true ∧ ∀ bs b, E.stripLams (PB.length + Y.nF) = some (bs, b) → bs.all (nrz env) = true := by
  obtain ⟨fvs, R, ws, ihs, o1, o2, ⟨i1, i2⟩, rfl⟩ := hE
  obtain ⟨fvs', R', ws', ihs', p1, p2, ⟨j1, j2⟩, rfl⟩ := hM
  have hv := opn_fv o1
  have hv' := opn_fv p1
  have hl := ConLeche.Verify.openPisAtFvars_length _ o1
  have hl' := ConLeche.Verify.openPisAtFvars_length _ p1
  rw [nrz_close (fun _ _ => rfl), List.all_append, Bool.and_eq_true, Bool.and_eq_true] at hm
  have hf : (fvs.map Expr.fvarTypeD).all (nrz env) = true := (all_doms o1).2 ((all_doms p1).1 hm.1.1)
  have mono := fun {e : Expr} => nrz_mono (e := e) H hx
  have monoA : ∀ {l : List Expr}, l.all (nrz env) = true → l.all (nrz env') = true := fun h => List.all_eq_true.2 fun x q => mono (List.all_eq_true.1 h x q)
  have fvOk : ∀ {env : Env} {l : List Expr} (k : Nat), (∀ v ∈ l, ∃ i T, v = .fvar i T) → k < l.length → nrz env (l.getD k default) = true := fun k h hk => all_getD.1 (nrz_fvs h) k hk
  have hih : ihs.all (nrz env') = true := by
    refine all_getD.2 fun l hl2 => ?_
    have hlL : l < (recL Y.kinds Y.nF).length := i1 ▸ hl2
    have hlt := recL_lt (List.getElem_mem hlL)
    obtain ⟨Hd, a1, a2⟩ := i2 l hlL hl2
    obtain ⟨Hd', b1, b2⟩ := j2 l hlL (by omega)
    have b3 := (b2.nrz_iff (env := env) (by obtain rfl := Option.some.inj b1; rfl) (fvOk _ (fun v q => hv' v q) (by omega))).1 (List.all_eq_true.1 hm.1.2 _ (List.getElem_mem _))
    have b4 := ((IhP.sbi env _ _).with p2 (fun v q => hv' v q) (by omega)).1 b3
    have b5 := ((IhP.sbi env _ _).with o2 (fun v q => hv v q) (by omega)).2 b4
    have b6 : IhP env' (Ms.getD (recL Y.kinds Y.nF)[l].2.1 default).nPc (recL Y.kinds Y.nF)[l].2.2 (ws.getD (recL Y.kinds Y.nF)[l].1 default) := by
      obtain ⟨xs, leaf, o, -, -⟩ := a2
      refine ⟨fun k hk => ?_, ?_⟩
      · exact ((Sbi.cst env').domAt o hk).1 (mono (((Sbi.cst env).domAt o hk).2 (b5.1 k hk)))
      · exact ((ArP.sbi env' _).opened o).1 (monoA (((ArP.sbi env _).opened o).2 b5.2))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl2]
    exact (a2.nrz_iff (hh _ _ a1) (fvOk _ (fun v q => hv v q) (by omega))).2 b6
  refine ⟨?_, fun bs b hb => ?_⟩
  · rw [nrz_close (fun _ _ => rfl), nrz_app, List.all_append, List.all_append, monoA hP, monoA hf, hih, nrz_fvs fun v q => hv v q]; rfl
  · have key : ∀ (ds : List Expr) (m : Nat) (bs : List Expr) (b : Expr) (B : Expr), (closeB .lam 0 ds m B).stripLams ds.length = some (bs, b) → bs.all (nrz env) = ds.all (nrz env) := by
      intro ds
      induction ds with
      | nil => intro m bs b B h; simp only [List.length_nil, Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
      | cons d ds ih =>
        intro m bs b B h
        simp only [List.length_cons, closeB, Expr.stripLams, Option.map_eq_some_iff] at h
        obtain ⟨⟨bs', b'⟩, h1, h2⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        rw [List.all_cons, List.all_cons, nrz_abs, ih _ _ _ _ h1]
    have e : (PB ++ fvs.map Expr.fvarTypeD).length = PB.length + Y.nF := by rw [List.length_append, List.length_map, hl]
    rw [key _ 0 bs b _ (by rw [e]; exact hb), List.all_append, hP, hf]; rfl

theorem strip_nf : ∀ {n : Nat} {e b : Expr} {bs : List Expr}, e.stripLams n = some (bs, b) → e.hasFvar = false → ∀ x ∈ bs, x.hasFvar = false
  | 0, e, b, bs, h, _ => by simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact fun _ q => nomatch q
  | n + 1, e, b, bs, h, g => by
    cases e with
    | lam t c =>
      simp only [Expr.stripLams, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs', b'⟩, h1, h2⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at g
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact g.1
      · exact strip_nf h1 g.2 x hx
    | _ => simp [Expr.stripLams] at h

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.RuT.resolves
#print axioms ConPanqueque.Lift.Front.strip_nf
