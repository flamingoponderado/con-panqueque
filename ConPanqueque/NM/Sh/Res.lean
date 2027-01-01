import ConPanqueque.NM.Sh.Accept
import ConLeche.Model.Inductives.GenIndRun
import ConLeche.Model.RecRulesCons
import ConLeche.Model.Env.CanonCrest

/-!
# NM/Sh/Res: what the core settled has only declared constants

**`Settled.res`**: if the core settled a record, every constant of its type and of its value is declared (con-leche's
`Expr.constsResolve`), so the driver need not look for that before the core runs.

Typing with checks (`ty true`, `chk`) reads every constant of a term; reduction and typing without checks keep the property.
-/

namespace NM.Sh
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory ConLeche.Model.Rules

variable {env : Env}

/-- every constant is declared -/
abbrev Rs (env : Env) (e : Expr) : Prop := e.constsResolve env = true

/-- so at the types of the free variables -/
def Lr (env : Env) (e : Expr) : Prop := ∀ l ∈ e.fvarLeaves, Rs env l.2

theorem rs_app {f a : Expr} : Rs env (.app f a) ↔ Rs env f ∧ Rs env a := by simp only [Rs, Expr.constsResolve, Bool.and_eq_true]
theorem rs_lam {f a : Expr} : Rs env (.lam f a) ↔ Rs env f ∧ Rs env a := by simp only [Rs, Expr.constsResolve, Bool.and_eq_true]
theorem rs_pi {f a : Expr} : Rs env (.forallE f a) ↔ Rs env f ∧ Rs env a := by simp only [Rs, Expr.constsResolve, Bool.and_eq_true]
theorem rs_let {t f a : Expr} : Rs env (.letE t f a) ↔ (Rs env t ∧ Rs env f) ∧ Rs env a := by simp only [Rs, Expr.constsResolve, Bool.and_eq_true]
theorem rs_proj {s : Name} {i : Nat} {e : Expr} : Rs env (.proj s i e) ↔ (env.find? s).isSome = true ∧ Rs env e := by simp only [Rs, Expr.constsResolve, Bool.and_eq_true]

theorem rs_leaf : ∀ {e : Expr}, Rs env e → Lr env e := by
  intro e
  induction e with
  | bvar | sort | lit | const => intro _ l hl; simp [Expr.fvarLeaves] at hl
  | fvar i A ih =>
    intro hr l hl
    have hr : Rs env A := by simpa only [Rs, Expr.constsResolve] using hr
    rw [Expr.fvarLeaves] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hr
    · exact ih hr l hl
  | app _ _ i1 i2 => intro hr l hl; rw [Expr.fvarLeaves] at hl; exact (List.mem_append.mp hl).elim (i1 (rs_app.1 hr).1 l) (i2 (rs_app.1 hr).2 l)
  | lam _ _ i1 i2 => intro hr l hl; rw [Expr.fvarLeaves] at hl; exact (List.mem_append.mp hl).elim (i1 (rs_lam.1 hr).1 l) (i2 (rs_lam.1 hr).2 l)
  | forallE _ _ i1 i2 => intro hr l hl; rw [Expr.fvarLeaves] at hl; exact (List.mem_append.mp hl).elim (i1 (rs_pi.1 hr).1 l) (i2 (rs_pi.1 hr).2 l)
  | letE _ _ _ i1 i2 i3 =>
    intro hr l hl
    rw [Expr.fvarLeaves] at hl
    exact (List.mem_append.mp hl).elim (fun h => (List.mem_append.mp h).elim (i1 (rs_let.1 hr).1.1 l) (i2 (rs_let.1 hr).1.2 l)) (i3 (rs_let.1 hr).2 l)
  | proj _ _ _ ih => intro hr l hl; rw [Expr.fvarLeaves] at hl; exact ih (rs_proj.1 hr).2 l hl

theorem rs_inst {v e : Expr} {k : Nat} (hv : Rs env v) (he : Rs env e) : Rs env (e.instantiate1 v k) := constsResolve_instantiate1_of hv e k he

/-- Nothing of a term is lost when something is put into it. -/
theorem rs_of_inst {v : Expr} : ∀ {e : Expr} {k : Nat}, Rs env (e.instantiate1 v k) → Rs env e := by
  intro e
  induction e with
  | app _ _ i1 i2 => intro k h; rw [Expr.instantiate1] at h; exact rs_app.2 ⟨i1 (rs_app.1 h).1, i2 (rs_app.1 h).2⟩
  | lam _ _ i1 i2 => intro k h; rw [Expr.instantiate1] at h; exact rs_lam.2 ⟨i1 (rs_lam.1 h).1, i2 (rs_lam.1 h).2⟩
  | forallE _ _ i1 i2 => intro k h; rw [Expr.instantiate1] at h; exact rs_pi.2 ⟨i1 (rs_pi.1 h).1, i2 (rs_pi.1 h).2⟩
  | letE _ _ _ i1 i2 i3 => intro k h; rw [Expr.instantiate1] at h; exact rs_let.2 ⟨⟨i1 (rs_let.1 h).1.1, i2 (rs_let.1 h).1.2⟩, i3 (rs_let.1 h).2⟩
  | proj _ _ _ ih => intro k h; rw [Expr.instantiate1] at h; exact rs_proj.2 ⟨(rs_proj.1 h).1, ih (rs_proj.1 h).2⟩
  | bvar => intro _ _; rfl
  | _ => intro k h; simpa only [Expr.instantiate1] using h

theorem rs_abs {i : Nat} : ∀ {e : Expr} {k : Nat}, Rs env e → Rs env (e.abstract1 i k) := by
  intro e
  induction e with
  | app _ _ i1 i2 => intro k h; rw [Expr.abstract1]; exact rs_app.2 ⟨i1 (rs_app.1 h).1, i2 (rs_app.1 h).2⟩
  | lam _ _ i1 i2 => intro k h; rw [Expr.abstract1]; exact rs_lam.2 ⟨i1 (rs_lam.1 h).1, i2 (rs_lam.1 h).2⟩
  | forallE _ _ i1 i2 => intro k h; rw [Expr.abstract1]; exact rs_pi.2 ⟨i1 (rs_pi.1 h).1, i2 (rs_pi.1 h).2⟩
  | letE _ _ _ i1 i2 i3 => intro k h; rw [Expr.abstract1]; exact rs_let.2 ⟨⟨i1 (rs_let.1 h).1.1, i2 (rs_let.1 h).1.2⟩, i3 (rs_let.1 h).2⟩
  | proj _ _ _ ih => intro k h; rw [Expr.abstract1]; exact rs_proj.2 ⟨(rs_proj.1 h).1, ih (rs_proj.1 h).2⟩
  | fvar j ty _ => intro k h; rw [Expr.abstract1]; split; · rfl
                   · exact h
  | _ => intro k h; simpa only [Expr.abstract1] using h

theorem rs_instL (e : Expr) (vs : List Expr) (d : Nat) (he : Rs env e) (hv : ∀ v ∈ vs, Rs env v) : Rs env (e.instantiateList vs d) := by
  fun_induction Expr.instantiateList e vs d with
  | case1 => exact he
  | case2 vs d j _ h ih => exact ih (hv _ (List.getElem_mem h)) fun v hx => hv v (List.mem_of_mem_take hx)
  | case3 => rfl
  | case4 | case5 | case6 => exact he
  | case7 _ _ _ _ i1 i2 => exact rs_app.2 ⟨i1 (rs_app.1 he).1 hv, i2 (rs_app.1 he).2 hv⟩
  | case8 _ _ _ _ i1 i2 => exact rs_lam.2 ⟨i1 (rs_lam.1 he).1 hv, i2 (rs_lam.1 he).2 hv⟩
  | case9 _ _ _ _ i1 i2 => exact rs_pi.2 ⟨i1 (rs_pi.1 he).1 hv, i2 (rs_pi.1 he).2 hv⟩
  | case10 _ _ _ _ _ i1 i2 i3 => exact rs_let.2 ⟨⟨i1 (rs_let.1 he).1.1 hv, i2 (rs_let.1 he).1.2 hv⟩, i3 (rs_let.1 he).2 hv⟩
  | case11 => exact he
  | case12 _ _ _ _ _ ih => exact rs_proj.2 ⟨(rs_proj.1 he).1, ih (rs_proj.1 he).2 hv⟩

theorem rs_lvls {e : Expr} {ks : List Name} {us : List Level} (h : Rs env e) : Rs env (e.instantiateLevelParams ks us) := (Expr.constsResolve_instantiateLevelParams ks us).trans h

theorem rs_mkApp : ∀ {as : List Expr} {f : Expr}, Rs env f → (∀ a ∈ as, Rs env a) → Rs env (Expr.mkAppN f as)
  | [], _, h, _ => h
  | a :: as, f, h, ha => rs_mkApp (as := as) (f := .app f a) (rs_app.2 ⟨h, ha a (.head _)⟩) fun x hx => ha x (.tail _ hx)

theorem rs_args {e : Expr} (h : Rs env e) : ∀ a ∈ e.getAppArgs, Rs env a := constsResolve_getAppArgs e h

theorem rs_getD {as : List Expr} (h : ∀ a ∈ as, Rs env a) (k : Nat) : Rs env (as.getD k (.bvar 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : as[k]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hk)

/-- a projection of the environment -/
theorem rs_entry (hw : EnvWF env) {sn : Name} {i : Nat} {entry : ProjEntry} (h : env.findProj? sn i = some entry) : (env.find? sn).isSome = true ∧ Rs env entry.body := by
  unfold Env.findProj? at h
  split at h
  · next tbl ht =>
    have w := hw.table ht
    have q := (Env.findTable?_mem ht).2.1
    split at h
    · cases h
      refine ⟨?_, ?_⟩
      · have := w.1; first | rwa [q] at this | rwa [← q]
      · show Rs env (tbl.bodies.getD i default)
        rw [Array.getD_eq_getD_getElem?]
        cases hb : tbl.bodies[i]? with
        | none => rfl
        | some b => exact (w.2.2 i b hb).2.2.1
    · exact nomatch h
  · exact nomatch h

/-- What a fact says about declared constants. -/
def J.Res (env : Env) : J → Prop
  | .rd a b | .rds a b => Rs env a → Rs env b
  | .ty f e t => (if f = true then Lr env e else Rs env e) → Rs env e ∧ Rs env t
  | .chk e A => Lr env e → Rs env A → Rs env e
  | _ => True

theorem lr_inst {i : Nat} {A b : Expr} (ha : Rs env A) (hb : Lr env b) : Lr env (b.instantiate1 (.fvar i A)) := fun l hl => by
  rcases Expr.fvarLeaves_instantiate1 b _ hl with h | h
  · exact hb l h
  · exact rs_leaf (e := .fvar i A) (by simpa only [Rs, Expr.constsResolve] using ha) l h

theorem Der.res (hw : EnvWF env) {j : J} (h : Der env j) : j.Res env := by
  have tyOf : ∀ {f : Bool} {e : Expr}, (if f = true then Lr env e else Rs env e) → Lr env e := fun {f e} q => by
    cases f with
    | true => exact q
    | false => exact rs_leaf q
  have const : ∀ {n : Name} {us : List Level}, (env.find? n).isSome = true → Rs env (.const n us) := fun h => by simpa only [Rs, Expr.constsResolve] using h
  have up : ∀ {f : Bool} {e : Expr}, (if f = true then Lr env e else Rs env e) → (f = false → Rs env e) := fun {f e} q c => by subst c; exact q
  have mk : ∀ {f : Bool} {e : Expr}, Lr env e → (f = false → Rs env e) → (if f = true then Lr env e else Rs env e) := fun {f e} q c => by
    cases f with
    | true => exact q
    | false => exact c rfl
  induction h with
  | rdRefl => exact fun h => h
  | rdTrans _ _ i1 i2 => exact fun h => i2 (i1 h)
  | rdFn _ i => exact fun h => rs_app.2 ⟨i (rs_app.1 h).1, (rs_app.1 h).2⟩
  | rdArg _ i => exact fun h => rs_proj.2 ⟨(rs_proj.1 h).1, i (rs_proj.1 h).2⟩
  | beta => exact fun h => rs_inst (rs_app.1 h).2 (rs_lam.1 (rs_app.1 h).1).2
  | zeta => exact fun h => rs_inst (rs_let.1 h).1.2 (rs_let.1 h).2
  | delta h1 _ => exact fun _ => rs_lvls ((hw.consts _ (Env.find?_mem h1)).2.2.2.2.1 _ _ _ rfl).2.2.1
  | @natLit n =>
    intro h
    have q : ((env.find? natName).isSome && (env.find? natZeroName).isSome && (env.find? natSuccName).isSome) = true := h
    simp only [Bool.and_eq_true] at q
    cases n with
    | zero => exact const q.1.2
    | succ k => exact rs_app.2 ⟨const q.2, h⟩
  | natSucc h1 _ _ _ => exact fun _ => h1
  | natOp _ _ _ _ _ _ h5 _ _ => exact fun _ => h5
  | proj _ _ _ _ _ _ _ => exact fun h => rs_getD (rs_args (rs_proj.1 h).2) _
  | iota h1 h2 h3 h4 _ h5 h6 h7 h8 _ _ _ _ _ _ _ i1 _ _ _ =>
    intro h
    have hm := i1 (rs_getD (rs_args h) _)
    have hr := ((hw.consts _ (Env.find?_mem h2)).2.2.2.2.2 _ _ _ _ _ rfl _ (List.mem_of_find?_eq_some h7)).2.2.1
    refine rs_instL _ _ _ (rs_lvls (Expr.constsResolve_lamBody _ hr)) fun v hv => ?_
    rcases List.mem_append.1 (List.mem_reverse.1 hv) with q | q
    · exact rs_args h _ (List.mem_of_mem_take q)
    · exact rs_args hm _ (List.mem_of_mem_drop q)
  | rdsOf _ i => exact i
  | rdsTrans _ _ i1 i2 => exact fun h => i2 (i1 h)
  | rescueK h0 _ _ _ _ _ i1 _ _ i4 => exact fun h => rs_mkApp (const h0) fun a ha => (constsResolve_mkAppN _ (i4 (i1 h).2)).2 a (List.mem_of_mem_take ha)
  | rescueEta _ h2 h3 _ _ _ _ _ _ _ _ i1 i2 =>
    intro h
    refine rs_mkApp (const (by rw [h2]; rfl)) fun a ha => ?_
    rcases List.mem_append.1 ha with q | q
    · exact (constsResolve_mkAppN _ (i2 (i1 h).2)).2 a q
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 q
      exact rs_proj.2 ⟨by rw [h3]; rfl, h⟩
  | tyRed _ _ i1 i2 => exact fun h => ⟨(i1 h).1, i2 (i1 h).2⟩
  | tyIo _ i => exact fun h => i (mk (rs_leaf h) fun _ => h)
  | tySort => exact fun _ => ⟨rfl, rfl⟩
  | @tyVar f i A =>
    intro h
    have : Rs env A := tyOf h (i, A) (by rw [Expr.fvarLeaves]; exact .head _)
    exact ⟨by simpa only [Rs, Expr.constsResolve] using this, this⟩
  | tyConst h1 _ => exact fun _ => ⟨const (by rw [h1]; rfl), rs_lvls (hw.consts _ (Env.find?_mem h1)).2.2.1⟩
  | tyNat h1 =>
    have q := h1
    simp only [natLitStored, Bool.and_eq_true] at q
    exact fun _ => ⟨h1, const q.1.1⟩
  | tyStr h1 _ =>
    have q := h1
    simp only [strLitStored, Bool.and_eq_true] at q
    exact fun _ => ⟨h1, const q.1.2⟩
  | tyBytes h1 _ => exact fun _ => ⟨h1, const (byteLitStored_iff.mp h1).2.2.2.1⟩
  | @tyPi f i A b u v l _ _ _ _ i1 i2 =>
    intro h
    have hl := tyOf h
    have a := (i1 (mk (fun x hx => hl x (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ hx)) fun c => (rs_pi.1 (up h c)).1)).1
    have b := (i2 (mk (lr_inst a fun x hx => hl x (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hx)) fun c => rs_inst (by simpa only [Rs, Expr.constsResolve] using a) (rs_pi.1 (up h c)).2)).1
    exact ⟨rs_pi.2 ⟨a, rs_of_inst b⟩, rfl⟩
  | @tyLam f i A b t u _ _ _ i1 i2 =>
    intro h
    have hl := tyOf h
    have a : Rs env A := by
      cases f with
      | true => exact (i1 rfl fun x hx => hl x (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ hx)).1
      | false => exact (rs_lam.1 (up h rfl)).1
    have b := i2 (mk (lr_inst a fun x hx => hl x (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hx)) fun c => rs_inst (by simpa only [Rs, Expr.constsResolve] using a) (rs_lam.1 (up h c)).2)
    exact ⟨rs_lam.2 ⟨a, rs_of_inst b.1⟩, rs_pi.2 ⟨a, rs_abs b.2⟩⟩
  | @tyLet f A v b t u _ _ _ i1 i2 i3 =>
    intro h
    have hl := tyOf h
    have av : Rs env A ∧ Rs env v := by
      cases f with
      | true =>
        have a := (i1 rfl fun x hx => hl x (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_left _ hx))).1
        exact ⟨a, i2 rfl (fun x hx => hl x (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_right _ hx))) a⟩
      | false => exact (rs_let.1 (up h rfl)).1
    have b := i3 (mk (fun x hx => (Expr.fvarLeaves_instantiate1 b _ hx).elim (fun q => hl x (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ q)) fun q => rs_leaf av.2 x q) fun c => rs_inst av.2 (rs_let.1 (up h c)).2)
    exact ⟨rs_let.2 ⟨av, rs_of_inst b.1⟩, b.2⟩
  | @tyApp f g a A b _ _ i1 i2 =>
    intro h
    have hl := tyOf h
    have g := i1 (mk (fun x hx => hl x (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ hx)) fun c => (rs_app.1 (up h c)).1)
    have a : Rs env a := by
      cases f with
      | true => exact i2 rfl (fun x hx => hl x (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hx)) (rs_pi.1 g.2).1
      | false => exact (rs_app.1 (up h rfl)).2
    exact ⟨rs_app.2 ⟨g.1, a⟩, rs_inst a (rs_pi.1 g.2).2⟩
  | tyProj _ h1 _ _ _ i1 _ =>
    intro h
    have hl := tyOf h
    have e := i1 (mk (fun x hx => hl x (by rw [Expr.fvarLeaves]; exact hx)) fun c => (rs_proj.1 (up h c)).2)
    obtain ⟨q1, q2⟩ := rs_entry hw h1
    refine ⟨rs_proj.2 ⟨q1, e.1⟩, rs_instL _ _ _ (rs_lvls q2) fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact e.1
    · exact (constsResolve_mkAppN _ e.2).2 _ (List.mem_reverse.1 hv)
  | tyChk h1 _ _ _ i1 i2 =>
    intro h
    have t := (i1 fun x hx => by rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h1] at hx; exact nomatch hx).1
    exact ⟨i2 (tyOf h) t, t⟩
  | chkOf _ _ i1 _ => exact fun h _ => (i1 h).1
  | chkRed _ _ i1 i2 => exact fun h a => i2 h (i1 a)
  | @chkLam i D D' b B u _ _ _ _ _ i1 _ i3 =>
    intro h a
    have a := rs_pi.1 a
    have d : Rs env D := by
      by_cases q : D = D'
      · rw [q]; exact a.1
      · exact (i1 q fun x hx => h x (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ hx)).1
    exact rs_lam.2 ⟨d, rs_of_inst (i3 (lr_inst a.1 fun x hx => h x (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hx)) (rs_inst (by simpa only [Rs, Expr.constsResolve] using a.1) a.2))⟩
  | @chkLet T v b A u _ _ _ i1 i2 i3 =>
    intro h a
    have t := (i1 fun x hx => h x (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_left _ hx))).1
    have v := i2 (fun x hx => h x (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ (List.mem_append_right _ hx))) t
    exact rs_let.2 ⟨⟨t, v⟩, rs_of_inst (i3 (fun x hx => (Expr.fvarLeaves_instantiate1 b _ hx).elim (fun q => h x (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ q)) fun q => rs_leaf v x q) a)⟩
  | _ => trivial

/-- **What the core settled has only declared constants.** -/
theorem Settled.res (hw : EnvWF env) {ty v : Expr} {thm : Bool} (h : Settled env ty v thm) (ht : ty.hasFvar = false) (hv : v.hasFvar = false) : ty.constsResolve env = true ∧ v.constsResolve env = true := by
  obtain ⟨u, h1, h2, -⟩ := h
  have a := (h1.res hw fun x hx => by rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar ht] at hx; exact nomatch hx).1
  exact ⟨a, h2.res hw (fun x hx => by rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hv] at hx; exact nomatch hx) a⟩

end NM.Sh

#print axioms NM.Sh.Settled.res
