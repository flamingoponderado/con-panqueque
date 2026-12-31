import ConPanqueque.NM.Whnf
import ConPanqueque.NM.OracleKit
import ConPanqueque.NM.EvalTotal
import ConLeche.Model.NatSem

/-!
# NM/Mach: the steps of the head machine, as a relation

The head machine (`12_red_m.pk`) computes weak-head normal forms without interning what it
passes through.  Its references denote values: a cell is a closure (`Val.thunk`) or a constant
applied to references, a state is a head applied to the references on the stack (`Val.app`,
also when there is none).  `MRed env H x y` says that `y` is reached from `x` by the machine's
steps, given the rows `H` of the runs it calls (the general engine's); it is free of models.
`MRed.sound`: a derivation is a reduction row at every depth and every model at which the rows
of `H` hold.

The rows are con-leche's `RedSem`: they speak of a redex that is not a proof.  So a reduct
stands for its term at the head, under a projection and as a recursor's major only; in an
argument it does so where the binder's type is `Nat` (`MRed.arg`), whose values are no proofs.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

/-- The type of the binder `k` of a stored type is the constant `Nat`. -/
def natBinder : Nat → Expr → Bool
  | 0, .forallE (.const n []) _ => n == natName
  | k + 1, .forallE _ b => natBinder k b
  | _, _ => false

/-- Well formed, and no placeholder. -/
def Val.Ok (x : Val) : Prop := x.WF ∧ x.isDummy = false

/-- **The steps of the machine.** -/
inductive MRed (env : Env) (H : Val → Val → Prop) : Val → Val → Prop
  | refl (x : Val) : MRed env H x x
  | trans {x y z : Val} : MRed env H x y → MRed env H y z → MRed env H x z
  /-- a row of a run that the machine calls -/
  | hyp {x y : Val} : H x y → MRed env H x y
  /-- another value of the same term -/
  | eqv {x y : Val} : (∀ d, x.GoodAt env d → x.rb = y.rb ∧ y.GoodAt env d) → (x.Ok → y.Ok) → MRed env H x y
  /-- a step at the head -/
  | head {h h' : Val} (as : List Val) : MRed env H h h' → MRed env H (.app h as) (.app h' as)
  /-- a step under a projection -/
  | proj {x y : Val} (s : Name) (i : Nat) : MRed env H x y → MRed env H (.proj s i x) (.proj s i y)
  | beta (ty b : Expr) (i : Inst) (e : List Val) (a : Val) (as : List Val) :
      MRed env H (.app (.lam ty b i e) (a :: as)) (.app (.thunk b i (a :: e)) as)
  | zeta (ty v b : Expr) (i : Inst) (e : List Val) :
      MRed env H (.thunk (.letE ty v b) i e) (.thunk b i (.thunk v i e :: e))
  | delta {c : Name} {us : List Level} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} :
      env.find? c = some (.defnInfo cv value hint) → us.length = cv.levelParams.length →
      MRed env H (.const c us) (.thunk value (Inst.mk' cv.levelParams us) [])
  /-- a projection of an evaluated subject -/
  | projRed {s : Name} {i : Nat} {c r : Val} : projRed env s i c = some r → MRed env H (.proj s i c) r
  /-- a literal is a constructor application -/
  | lit (v : Val) : MRed env H v (litToCtor v)
  /-- ι at a family that is never a proposition, the major `m₀` evaluated to `m` -/
  | iota {c : Name} {us : List Level} {all : List Val} {m₀ m : Val} {cj : Name} {usj : List Level}
      {margs : List Val} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
      {cvj : ConstantVal} {cnP cnF : Nat} {cT : Name} {rl : RecRule} :
      env.find? c = some (.recInfo cv mI rP isK rules) → us.length = cv.levelParams.length →
      (Expr.peelPis (mI + 1) cv.type).isSome = true → all[mI]? = some m₀ → MRed env H m₀ m →
      m.headArgs = (.const cj usj, margs) → env.find? cj = some (.ctorInfo cvj cnP cnF cT) →
      rules.find? (fun r' => r'.ctor == cj) = some rl → margs.length = cnP + rl.nfields →
      case3Static env isK cT (fireLevels rl cv.levelParams us cvj.levelParams) = false →
      MRed env H (.app (.const c us) all)
        (.app (.thunk (rl.rhs.lamBody (rP + rl.nfields)) (Inst.mk' cv.levelParams us)
          (all.take rP ++ margs.drop cnP).reverse) (all.drop (mI + 1)))
  /-- the successor of a number -/
  | natSucc {a w : Val} {n : Nat} : MRed env H a w → w.rawNat? = some n → natLitStored env = true →
      MRed env H (.app (.const natSuccName []) [a]) (.lit (.natVal (n + 1)))
  /-- a `Nat` operation on two numbers -/
  | natOp {c : Name} {a b wa wb r : Val} {n₁ n₂ : Nat} : c ∈ natBinOpNames → natLitStored env = true →
      MRed env H a wa → wa.rawNat? = some n₁ → MRed env H b wb → wb.rawNat? = some n₂ →
      natResult env (natOpResult c n₁ n₂) = some r → MRed env H (.app (.const c []) [a, b]) r
  /-- an argument of type `Nat` is evaluated -/
  | arg {c : Name} {us : List Level} {ci : ConstantInfo} {x y : Val} (pre post : List Val) :
      env.find? c = some ci → us.length = ci.toConstantVal.levelParams.length →
      natLitStored env = true → natBinder pre.length ci.toConstantVal.type = true → MRed env H x y →
      MRed env H (.app (.const c us) (pre ++ x :: post)) (.app (.const c us) (pre ++ y :: post))
  /-- `x + (k + 1)` is the successor of `x + k` -/
  | addSucc {x : Val} {k : Nat} : natLitStored env = true → (env.find? natAddName).isSome = true →
      MRed env H (.app (.const natAddName []) [x, .lit (.natVal (k + 1))])
        (.app (.const natSuccName []) [.app (.const natAddName []) [x, .lit (.natVal k)]])
  /-- `x + 1` is the successor of `x` -/
  | addOne {x : Val} : natLitStored env = true → (env.find? natAddName).isSome = true →
      MRed env H (.app (.const natAddName []) [x, .lit (.natVal 1)]) (.app (.const natSuccName []) [x])
  /-- the second operand of an addition is evaluated -/
  | addArg {x y w : Val} : natLitStored env = true → (env.find? natAddName).isSome = true → MRed env H y w →
      MRed env H (.app (.const natAddName []) [x, y]) (.app (.const natAddName []) [x, w])

/-! ## Side conditions -/

theorem app_good {env : Env} {d : Nat} {h : Val} {as : List Val} (hh : h.GoodAt env d)
    (ha : Goods env d as) : (Val.app h as).GoodAt env d := by
  refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
  · rw [Val.WF]; exact ⟨⟨hh.wf, ha.wfs⟩, hh.nd, ha.nd⟩
  · rw [Val.Res]; exact ⟨hh.res, ha.ress⟩
  · rw [Val.Below]; exact ⟨hh.below, ha.belows⟩

theorem proj_good {env : Env} {d : Nat} {s : Name} {i : Nat} {x : Val}
    (hs : (env.find? s).isSome = true) (hx : x.GoodAt env d) : (Val.proj s i x).GoodAt env d := by
  refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
  · rw [Val.WF]; exact ⟨hx.wf, hx.nd⟩
  · rw [Val.Res]; exact ⟨hs, hx.res⟩
  · rw [Val.Below]; exact hx.below

/-- What a closure's environment satisfies (unused slots may hold `dummy`). -/
structure SlotsAt (env : Env) (d : Nat) (e : Expr) (slots : List Val) : Prop where
  cov : Covers e slots
  wfs : WFs slots
  res : Verify.Res env e
  ress : Ress env slots
  nf : e.hasFvar = false
  bel : Belows d slots

theorem SlotsAt.thunk {env : Env} {d : Nat} {e : Expr} {i : Inst} {slots : List Val}
    (h : SlotsAt env d e slots) : (Val.thunk e i slots).GoodAt env d := by
  refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
  · rw [Val.WF]; exact ⟨h.cov, h.wfs⟩
  · rw [Val.Res]; exact ⟨h.res, h.ress⟩
  · rw [Val.Below]; exact ⟨h.nf, h.bel⟩

theorem SlotsAt.of_thunk {env : Env} {d : Nat} {e : Expr} {i : Inst} {slots : List Val}
    (h : (Val.thunk e i slots).GoodAt env d) : SlotsAt env d e slots := by
  have hw := h.wf; have hr := h.res; have hb := h.below
  rw [Val.WF] at hw; rw [Val.Res] at hr; rw [Val.Below] at hb
  exact ⟨hw.1, hw.2, hr.1, hr.2, hb.1, hb.2⟩

theorem SlotsAt.of_lam {env : Env} {d : Nat} {ty b : Expr} {i : Inst} {slots : List Val}
    (h : (Val.lam ty b i slots).GoodAt env d) : SlotsAt env d (.lam ty b) slots := by
  have hw := h.wf; have hr := h.res; have hb := h.below
  rw [Val.WF] at hw; rw [Val.Res] at hr; rw [Val.Below] at hb
  exact ⟨hw.1, hw.2, hr.1, hr.2, hb.1, hb.2⟩

theorem SlotsAt.good {env : Env} {d : Nat} {e : Expr} {slots : List Val} (h : SlotsAt env d e slots)
    {x : Val} (hx : x ∈ slots) (hn : x.isDummy = false) : x.GoodAt env d :=
  ⟨⟨WFs_iff.mp h.wfs x hx, hn, Ress_iff.mp h.ress x hx⟩, Belows_iff.mp h.bel x hx⟩

/-- The body of a binder under one more value. -/
theorem SlotsAt.cons {env : Env} {d : Nat} {e b : Expr} {slots : List Val} {a : Val}
    (h : SlotsAt env d e slots) (hsub : ∀ i, b.hasLooseBVar (i + 1) = true → e.hasLooseBVar i = true)
    (hr : Verify.Res env b) (hF : b.hasFvar = false) (ha : a.GoodAt env d) :
    SlotsAt env d b (a :: slots) where
  cov := Covers.cons hsub h.cov ha.nd
  wfs := by rw [WFs]; exact ⟨ha.wf, h.wfs⟩
  res := hr
  ress := by rw [Ress]; exact ⟨ha.res, h.ress⟩
  nf := hF
  bel := by rw [Belows]; exact ⟨ha.below, h.bel⟩

/-! ## Numbers are no proofs -/

section Nat
universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- A stored constant of the pinned `Nat` block has its pin's value. -/
theorem nat_pin (m : EnvModel V env) {n : Name} {x : V} (h : (env.find? n).isSome = true)
    (hr : reservedBasisNames.contains n = true) (hl : ∀ b, (ConLeche.pinnedInfoAt b n).toConstantVal.levelParams = [])
    (hx : ∀ b, pinnedValAt b n [] = some x) : m.M n [] = x := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨b, hcp, -, -, hv⟩ := m.laws.basis_pinned n ci hci hr
  exact hv [] x (by rw [hcp.2.2, hl b]; rfl) (hx b)

/-- The stored `Nat` is the set of the numbers. -/
theorem nat_omega (m : EnvModel V env) (h : natLitStored env = true) :
    m.M natName [] = omega := by
  simp only [natLitStored, Bool.and_eq_true] at h
  exact nat_pin m h.1.1 (by decide) (by intro b; cases b <;> rfl) (fun b => by simp [pinnedValAt])

/-- Every number is a numeral. -/
theorem nat_numeral (m : EnvModel V env) (h : natLitStored env = true) {x : V}
    (hx : x ∈ˢ m.M natName []) : ∃ k, x = natLitVal m.M k := by
  rw [nat_omega m h] at hx
  simp only [natLitStored, Bool.and_eq_true] at h
  have hz : m.M natZeroName [] = natzero :=
    nat_pin m h.1.2 (by decide) (by intro b; cases b <;> rfl) (fun b => by
      simp only [pinnedValAt]; rw [ite_eq_right (by decide), ite_eq_left trivial])
  have hs : m.M natSuccName [] = natSuccV V :=
    nat_pin m h.2 (by decide) (by intro b; cases b <;> rfl) (fun b => by
      simp only [pinnedValAt]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left trivial])
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hx
  refine ⟨k, ?_⟩
  clear hx
  induction k with
  | zero => rw [natLitVal_zero, hz]; unfold vnat natzero; rfl
  | succ k ih => rw [natLitVal_succ, hs, ← ih, natSuccV_app V (mem_omega_iff.mpr ⟨k, rfl⟩)]; rw [vnat, natsucc]

omit [SetTheory V] in
theorem natBinder_zero {T : Expr} (h : natBinder 0 T = true) :
    ∃ B, T = .forallE (.const natName []) B := by
  cases T with
  | forallE A B =>
    cases A with
    | const n us =>
      cases us with
      | nil => simp only [natBinder, beq_iff_eq] at h; exact ⟨B, by rw [h]⟩
      | cons _ _ => simp [natBinder] at h
    | _ => simp [natBinder] at h
  | _ => simp [natBinder] at h

omit [SetTheory V] in
theorem natBinder_succ {k : Nat} {T : Expr} (h : natBinder (k + 1) T = true) :
    ∃ A B, T = .forallE A B ∧ natBinder k B = true := by
  cases T with
  | forallE A B => exact ⟨A, B, rfl, by simpa only [natBinder] using h⟩
  | _ => simp [natBinder] at h

/-- An argument at a binder of type `Nat` is a number where the application is no proof. -/
theorem natBinder_mem {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {ps : List Name}
    {us : List Level} : ∀ (T : Expr) (vs : List V) (f a : V) (ws : List V) (ρ : Nat → V),
    natBinder vs.length T = true → f ∈ˢ Sem.eval M φ σ ρ (T.instantiateLevelParams ps us) →
    SpineOk f (vs ++ a :: ws) → appList f (vs ++ a :: ws) ≠ pt → a ∈ˢ M natName []
  | T, [], f, a, ws, ρ, hT, hf, hsp, hne => by
    obtain ⟨B, rfl⟩ := natBinder_zero hT
    simp only [Expr.instantiateLevelParams, eval_forallE, eval_const, List.map_nil] at hf
    simp only [List.nil_append, SpineOk] at hsp
    simp only [List.nil_append, appList_cons] at hne
    exact arg_mem_of_head hsp.1 (fun h => hne (by rw [h]; exact SetModel.appList_pt ws)) hf
  | T, v :: vs, f, a, ws, ρ, hT, hf, hsp, hne => by
    obtain ⟨A, B, rfl, hT⟩ := natBinder_succ hT
    simp only [Expr.instantiateLevelParams, eval_forallE] at hf
    simp only [List.cons_append, SpineOk] at hsp
    simp only [List.cons_append, appList_cons] at hne
    have hne1 : SetTheory.app f v ≠ pt := fun h => hne (by rw [h]; exact SetModel.appList_pt _)
    have hv := arg_mem_of_head hsp.1 hne1 hf
    unfold piV at hf
    generalize propN (Sem.eval M φ σ ρ (A.instantiateLevelParams ps us)) (fun x =>
      Sem.eval M φ σ (push x ρ) (B.instantiateLevelParams ps us)) = r at hf
    have hb : r ≠ 0 := fun h0 => hne1 (by subst h0; rw [eq_pt_of_mem_piR_zero hf, app_pt])
    exact natBinder_mem B vs _ a ws _ hT (app_mem_piR_pos hb hf hv) hsp.2 hne

end Nat

/-! ## The rows -/

section Rows
universe w
variable {V : Type w} [SetTheory V] {env : Env} {d : Nat}

theorem beta_row (M : Name → List Nat → V) (ty b : Expr) (i : Inst) (e : List Val) (a : Val)
    (as : List Val) : RedAt M d (Val.app (.lam ty b i e) (a :: as)).rb (Val.app (.thunk b i (a :: e)) as).rb := by
  intro φ
  have h1 : (Val.app (.lam ty b i e) (a :: as)).rb = Expr.mkAppN (.app (Val.lam ty b i e).rb a.rb) (rbs as) := by
    simp only [Val.rb, rbs, Expr.mkAppN]
  have h2 : (Val.app (.thunk b i (a :: e)) as).rb = Expr.mkAppN (Val.thunk b i (a :: e)).rb (rbs as) := by rw [Val.rb]
  rw [h1, h2]
  refine Red.appSpine_sound ?_ _
  have h3 : (Val.lam ty b i e).rb =
      .lam (clos ty i (rbs e)) ((b.instantiateLevelParams i.ps i.us).instantiateList (rbs e) 1) := by
    rw [Val.rb]; simp [clos, Expr.instantiateLevelParams, Expr.instantiateList]
  have h4 : (Val.thunk b i (a :: e)).rb =
      ((b.instantiateLevelParams i.ps i.us).instantiateList (rbs e) 1).instantiate1 a.rb := by
    rw [Val.rb, rbs, clos_cons]
  rw [h3, h4]
  exact Red.beta_sound

theorem zeta_row (M : Name → List Nat → V) (ty v b : Expr) (i : Inst) (e : List Val) :
    RedAt M d (Val.thunk (.letE ty v b) i e).rb (Val.thunk b i (.thunk v i e :: e)).rb := by
  intro φ
  have h3 : (Val.thunk (.letE ty v b) i e).rb = .letE (clos ty i (rbs e)) (clos v i (rbs e))
      ((b.instantiateLevelParams i.ps i.us).instantiateList (rbs e) 1) := by
    rw [Val.rb]; simp [clos, Expr.instantiateLevelParams, Expr.instantiateList]
  have h4 : (Val.thunk b i (.thunk v i e :: e)).rb =
      ((b.instantiateLevelParams i.ps i.us).instantiateList (rbs e) 1).instantiate1 (clos v i (rbs e)) := by
    rw [Val.rb, rbs, clos_cons, Val.rb]
  rw [h3, h4]
  exact Red.zeta_sound

theorem delta_row (m : EnvModel V env) {c : Name} {us : List Level} {cv : ConstantVal} {value : Expr}
    {hint : ReducibilityHint} (hf : env.find? c = some (.defnInfo cv value hint))
    (hl : us.length = cv.levelParams.length) :
    RedAt m.M d (Val.const c us).rb (Val.thunk value (Inst.mk' cv.levelParams us) []).rb ∧
      (Val.thunk value (Inst.mk' cv.levelParams us) []).GoodAt env d := by
  obtain ⟨-, -, -, -, hval, -⟩ := m.wf.consts _ (Env.find?_mem hf)
  have hv := hval cv value hint rfl
  have hcl := defn_value_closed m.wf hf
  refine ⟨fun φ => ?_, SlotsAt.thunk ⟨Covers.of_closed hcl _, trivial, hv.2.2.1, trivial, hv.1, trivial⟩⟩
  have hrb : (Val.thunk value (Inst.mk' cv.levelParams us) []).rb = value.instantiateLevelParams cv.levelParams us := by
    rw [Val.rb, show rbs [] = [] from rfl, clos, Expr.instantiateList_nil, Inst.mk'_inst _ hl]
  have h := (Red.delta_soundU (φ := φ) (d := d) m (e := .const c us) (e' := value.instantiateLevelParams cv.levelParams us) (by
    unfold unfoldDefinition
    simp only [Expr.getAppFn, hf, hl, ↓reduceIte, Expr.getAppArgs]
    rfl)).cond
  rw [hrb, Val.rb]
  exact h

/-- An argument of type `Nat` may be reduced. -/
theorem arg_row (m : EnvModel V env) {c : Name} {us : List Level} {ci : ConstantInfo}
    (hf : env.find? c = some ci) (hl : us.length = ci.toConstantVal.levelParams.length)
    (hst : natLitStored env = true) {pre : List Expr} (hn : natBinder pre.length ci.toConstantVal.type = true)
    {x y : Expr} (h : RedAt m.M d x y) :
    RedAt m.M d (.app (Expr.mkAppN (.const c us) pre) x) (.app (Expr.mkAppN (.const c us) pre) y) := by
  intro φ hfr
  obtain ⟨hfF, hfx⟩ := ConLeche.Model.Rules.Frame.app hfr
  obtain ⟨hfy, hsub, hrow⟩ := h φ hfx
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun σ hσ hg hne => ?_⟩
  · simp only [Expr.WScoped]; exact ⟨hfF.1, hfy.1⟩
  · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨hfF.2.1, hfy.2.1⟩
  · intro l hl'
    simp only [Expr.fvarLeaves, List.mem_append] at hl'
    exact hl'.elim (hfF.2.2 l) (hfy.2.2 l)
  · intro l hl'
    simp only [Expr.fvarLeaves, List.mem_append] at hl' ⊢
    exact hl'.imp id (hsub l)
  · have hwhole : Expr.app (Expr.mkAppN (.const c us) pre) x = Expr.mkAppN (.const c us) (pre ++ [x]) := by
      rw [mkAppN_append]; rfl
    have hsp := hg
    rw [hwhole, WD_mkAppN_iff] at hsp
    obtain ⟨-, -, hsp⟩ := hsp
    have hne' := hne
    rw [hwhole, eval_mkAppN_appList] at hne'
    rw [List.map_append, List.map_cons, List.map_nil] at hsp hne'
    have hmem := natBinder_mem (ps := ci.toConstantVal.levelParams) (us := us) (φ := φ) (σ := σ)
      ci.toConstantVal.type _ _ _ [] ρ₀ (by rw [List.length_map]; exact hn) (m.const_at hf hl φ σ ρ₀).2 hsp hne'
    rw [nat_omega m hst] at hmem
    rw [WD_app] at hg
    obtain ⟨hwy, heq⟩ := hrow σ (hσ.of_subset LeavesSub.app_arg) hg.2.1 (ne_pt_of_mem_strict strict_omega hmem)
    exact ⟨by rw [WD_app, ← heq]; exact ⟨hg.1, hwy, hg.2.2⟩, by rw [eval_app, eval_app, heq]⟩

/-- `x + 1` on numbers. -/
theorem addOne_row (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {x : Expr}
    (hst : natLitStored env = true) (hadd : (env.find? natAddName).isSome = true) :
    RedAt m.M d (.app (.app (.const natAddName []) x) (.lit (.natVal 1))) (.app (.const natSuccName []) x) := by
  intro φ hfr
  have hfx := (ConLeche.Model.Rules.Frame.app (ConLeche.Model.Rules.Frame.app hfr).1).2
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun σ hσ hg hne => ?_⟩
  · simp only [Expr.WScoped]; exact ⟨trivial, hfx.1⟩
  · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨trivial, hfx.2.1⟩
  · intro l hl
    simp only [Expr.fvarLeaves, List.mem_append, List.not_mem_nil, false_or, or_false] at hl
    exact hfx.2.2 l hl
  · intro l hl
    simp only [Expr.fvarLeaves, List.mem_append, List.not_mem_nil, false_or, or_false] at hl ⊢
    exact hl
  · have hsup := (hin φ).natLitSupported hst
    obtain ⟨hz, hs, hN⟩ := m.laws.nat_heads hsup
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hadd
    rw [WD_app, WD_app] at hg
    obtain ⟨⟨-, hgx, hap1⟩, -, hap2⟩ := hg
    simp only [eval_app, eval_const, List.map_nil, eval_natLit] at hap1 hap2 hne ⊢
    have hne1 : SetTheory.app (m.M natAddName []) (Sem.eval m.M φ σ ρ₀ x) ≠ pt := fun h => hne (by rw [h, app_pt])
    have hcne : m.M natAddName [] ≠ pt := fun h => hne1 (by rw [h, app_pt])
    obtain ⟨-, b₁, b₂, X, hmem⟩ := (hin φ).nat_op_head (c := natAddName) (by decide) hcne
    have hxN := arg_mem_of_head hap1 hne1 hmem
    obtain ⟨n, hn⟩ := nat_numeral m hst hxN
    refine ⟨?_, ?_⟩
    · rw [WD_app]
      simp only [eval_const, List.map_nil, WD_const, true_and]
      exact ⟨hgx, appliesTo_of_mem_piR hs hN hxN⟩
    · rw [hn, natOpS_add m.laws.nat_ops m.laws.nat_heads hci n 1, natLitVal_succ]

/-- The second operand of an addition may be reduced. -/
theorem addArg_row (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {x y w : Expr} (hst : natLitStored env = true) (h : RedAt m.M d y w) :
    RedAt m.M d (.app (.app (.const natAddName []) x) y) (.app (.app (.const natAddName []) x) w) := by
  intro φ hfr
  obtain ⟨hfF, hfy⟩ := ConLeche.Model.Rules.Frame.app hfr
  obtain ⟨hfw, hsub, hrow⟩ := h φ hfy
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun σ hσ hg hne => ?_⟩
  · simp only [Expr.WScoped]; exact ⟨by simpa only [Expr.WScoped] using hfF.1, hfw.1⟩
  · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨by simpa only [Expr.looseBVarsBounded, Bool.and_eq_true] using hfF.2.1, hfw.2.1⟩
  · intro l hl'
    rw [Expr.fvarLeaves, List.mem_append] at hl'
    exact hl'.elim (hfF.2.2 l) (hfw.2.2 l)
  · intro l hl'
    rw [Expr.fvarLeaves, List.mem_append] at hl' ⊢
    exact hl'.imp id (hsub l)
  · have hsup := (hin φ).natLitSupported hst
    obtain ⟨hz, hs, hN⟩ := m.laws.nat_heads hsup
    have hg0 := hg
    rw [WD_app, WD_app] at hg
    obtain ⟨⟨-, hgx, hap1⟩, hgy, hap2⟩ := hg
    have hne0 := hne
    simp only [eval_app, eval_const, List.map_nil] at hap1 hap2 hne
    have hne1 : SetTheory.app (m.M natAddName []) (Sem.eval m.M φ σ ρ₀ x) ≠ pt := fun h => hne (by rw [h, app_pt])
    have hcne : m.M natAddName [] ≠ pt := fun h => hne1 (by rw [h, app_pt])
    obtain ⟨-, b₁, b₂, X, hmem⟩ := (hin φ).nat_op_head (c := natAddName) (by decide) hcne
    have hxN := arg_mem_of_head hap1 hne1 hmem
    have hb₁ : b₁ ≠ 0 := fun h => hcne (eq_pt_of_mem_piR_zero (h ▸ hmem))
    have hf2 := app_mem_piR_pos hb₁ hmem hxN
    have hyN := arg_mem_of_head hap2 hne hf2
    have hyne : Sem.eval m.M φ σ ρ₀ y ≠ pt := by
      rw [nat_omega m hst] at hyN
      exact ne_pt_of_mem_strict strict_omega hyN
    obtain ⟨hwy, heq⟩ := hrow σ (hσ.of_subset LeavesSub.app_arg) hgy hyne
    rw [WD_app] at hg0
    exact ⟨by rw [WD_app, ← heq]; exact ⟨hg0.1, hwy, hg0.2.2⟩, by rw [eval_app, heq]; exact (eval_app ..).symm⟩

/-- `x + (k + 1)` on numbers. -/
theorem addSucc_row (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ) {x : Expr} {k : Nat}
    (hst : natLitStored env = true) (hadd : (env.find? natAddName).isSome = true) :
    RedAt m.M d (.app (.app (.const natAddName []) x) (.lit (.natVal (k + 1))))
      (.app (.const natSuccName []) (.app (.app (.const natAddName []) x) (.lit (.natVal k)))) := by
  intro φ hfr
  have hfx := (ConLeche.Model.Rules.Frame.app (ConLeche.Model.Rules.Frame.app hfr).1).2
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun σ hσ hg hne => ?_⟩
  · simp only [Expr.WScoped]; exact ⟨trivial, ⟨trivial, hfx.1⟩, trivial⟩
  · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨trivial, ⟨trivial, hfx.2.1⟩, trivial⟩
  · intro l hl
    simp only [Expr.fvarLeaves, List.mem_append, List.not_mem_nil, false_or, or_false] at hl
    exact hfx.2.2 l hl
  · intro l hl
    simp only [Expr.fvarLeaves, List.mem_append, List.not_mem_nil, false_or, or_false] at hl ⊢
    exact hl
  · have hsup := (hin φ).natLitSupported hst
    obtain ⟨hz, hs, hN⟩ := m.laws.nat_heads hsup
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hadd
    rw [WD_app, WD_app] at hg
    obtain ⟨⟨-, hgx, hap1⟩, -, hap2⟩ := hg
    simp only [eval_app, eval_const, List.map_nil, eval_natLit] at hap1 hap2 hne ⊢
    have hne1 : SetTheory.app (m.M natAddName []) (Sem.eval m.M φ σ ρ₀ x) ≠ pt := fun h => hne (by rw [h, app_pt])
    have hcne : m.M natAddName [] ≠ pt := fun h => hne1 (by rw [h, app_pt])
    obtain ⟨-, b₁, b₂, X, hmem⟩ := (hin φ).nat_op_head (c := natAddName) (by decide) hcne
    have hxN := arg_mem_of_head hap1 hne1 hmem
    obtain ⟨n, hn⟩ := nat_numeral m hst hxN
    have hb₁ : b₁ ≠ 0 := fun h => hcne (eq_pt_of_mem_piR_zero (h ▸ hmem))
    have hf2 := app_mem_piR_pos hb₁ hmem hxN
    have hb₂ : b₂ ≠ 0 := fun h => hne1 (eq_pt_of_mem_piR_zero (h ▸ hf2))
    have hkN := natLitS_mem m.laws.nat_heads hsup k
    have hap3 : AppliesTo (SetTheory.app (m.M natAddName []) (Sem.eval m.M φ σ ρ₀ x)) (natLitVal m.M k) :=
      appliesTo_of_mem_piR hf2 hN hkN
    have e1 := natOpS_add m.laws.nat_ops m.laws.nat_heads hci n (k + 1)
    have e0 := natOpS_add m.laws.nat_ops m.laws.nat_heads hci n k
    refine ⟨?_, ?_⟩
    · rw [WD_app, WD_app, WD_app]
      simp only [eval_app, eval_const, List.map_nil, eval_natLit, WD_const, WD_natLit, true_and]
      refine ⟨⟨⟨hgx, hap1⟩, (natLit_facts hz hs hN k).1, hap3⟩, ?_⟩
      rw [hn, e0]
      exact appliesTo_of_mem_piR hs hN (natLitS_mem m.laws.nat_heads hsup (n + k))
    · rw [hn, e1, e0, ← Nat.add_assoc, natLitVal_succ]

/-- The oracle that answers nothing but the static part of `iota_case3`. -/
def oracle0 (env : Env) : Oracle where
  conv _ _ := none
  check _ _ := none
  inferIO _ := none
  isProof _ := none
  case3 isK T us := if case3Static env isK T us = false then some false else none
  majorIsProof _ _ := none

theorem oracle0_sound (m : EnvModel V env) : (oracle0 env).Sound m d where
  conv _ _ h := nomatch h
  check _ _ h := nomatch h
  inferIO _ h := nomatch h
  isProof _ h := nomatch h
  case3 hc h φ := by
    simp only [oracle0] at h
    split at h
    · rename_i h'; exact case3Static_sound m hc h' φ
    · exact nomatch h

open Classical in
/-- **ι**, the major evaluated beside the spine. -/
theorem iota_row (m : EnvModel V env) {c : Name} {us : List Level} {all : List Val} {m₀ mj : Val}
    {cj : Name} {usj : List Level} {margs : List Val} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} {cvj : ConstantVal} {cnP cnF : Nat} {cT : Name} {rl : RecRule}
    (hrec : env.find? c = some (.recInfo cv mI rP isK rules)) (hus : us.length = cv.levelParams.length)
    (hpeel : (Expr.peelPis (mI + 1) cv.type).isSome = true) (hm₀ : all[mI]? = some m₀)
    (hall : Goods env d all) (hrow : RedAt m.M d m₀.rb mj.rb ∧ mj.GoodAt env d)
    (hha : mj.headArgs = (.const cj usj, margs)) (hctor : env.find? cj = some (.ctorInfo cvj cnP cnF cT))
    (hrule : rules.find? (fun r' => r'.ctor == cj) = some rl) (hlen : margs.length = cnP + rl.nfields)
    (hc3 : case3Static env isK cT (fireLevels rl cv.levelParams us cvj.levelParams) = false) :
    RedAt m.M d (Val.app (.const c us) all).rb
        (Val.app (.thunk (rl.rhs.lamBody (rP + rl.nfields)) (Inst.mk' cv.levelParams us)
          (all.take rP ++ margs.drop cnP).reverse) (all.drop (mI + 1))).rb ∧
      (Val.app (.thunk (rl.rhs.lamBody (rP + rl.nfields)) (Inst.mk' cv.levelParams us)
          (all.take rP ++ margs.drop cnP).reverse) (all.drop (mI + 1))).GoodAt env d := by
  have hmI : mI < all.length := (List.getElem?_eq_some_iff.mp hm₀).1
  obtain ⟨-, hmargs⟩ := Val.headArgs_good hrow.2 hha
  have hrl : rl ∈ rules := List.mem_of_find?_eq_some hrule
  obtain ⟨-, -, -, -, -, hrecwf⟩ := m.wf.consts _ (Env.find?_mem hrec)
  obtain ⟨hrhsF, -, hrhsres, hrhscl, -⟩ := hrecwf cv mI rP isK rules rfl rl hrl
  obtain ⟨hrPle, hbinds⟩ := m.wf.rules _ (Env.find?_mem hrec) cv mI rP isK rules rfl rl hrl
  obtain ⟨⟨bs, b⟩, hs⟩ := Option.isSome_iff_exists.mp hbinds
  have hvs : Goods env d (all.take rP ++ margs.drop cnP).reverse := ((hall.take rP).append (hmargs.drop cnP)).reverse
  have hvlen : (all.take rP ++ margs.drop cnP).reverse.length = rP + rl.nfields := by simp; omega
  have hbody : rl.rhs.lamBody (rP + rl.nfields) = b := ConLeche.Expr.lamBody_of_stripLams hs
  have hcov : Covers b (all.take rP ++ margs.drop cnP).reverse := by
    have := Covers.stripLams (env := []) (xs := (all.take rP ++ margs.drop cnP).reverse)
      (by rw [hvlen]; exact hs) (Covers.of_closed hrhscl _) hvs.nd
    rwa [List.append_nil] at this
  have hsl : SlotsAt env d (rl.rhs.lamBody (rP + rl.nfields)) (all.take rP ++ margs.drop cnP).reverse := by
    rw [hbody]
    exact ⟨hcov, hvs.wfs, res_stripLams _ _ hs hrhsres, hvs.ress, hasFvar_stripLams _ _ hs hrhsF, hvs.belows⟩
  refine ⟨?_, app_good hsl.thunk (hall.drop _)⟩
  have hfr : (Frame.mk (Inst.mk' cv.levelParams us) (all.take rP ++ margs.drop cnP).reverse).WF
      (rl.rhs.lamBody (rP + rl.nfields)) := ⟨hsl.wfs, hsl.cov⟩
  obtain ⟨r, hr⟩ := eval_total (trimFor_WF hfr).covers hsl.nf
  have hrb : r.rb = clos (rl.rhs.lamBody (rP + rl.nfields)) (Inst.mk' cv.levelParams us)
      (rbs (all.take rP ++ margs.drop cnP).reverse) := by
    rw [(eval_rb (trimFor_WF hfr) hr).1, trimFor_rb hfr]; rfl
  have hfire : iotaFire (oracle0 env) env (fun x => if x = m₀ then some mj else none) c us all =
      some (some (r, all.drop (mI + 1))) := by
    unfold iotaFire
    simp only [hrec]
    rw [ite_eq_right (by rw [hpeel]; simp [hus])]
    simp only [hm₀, ↓reduceIte, hha, hctor, hrule]
    rw [ite_eq_right (by simp [hlen])]
    simp only [oracle0, hc3, ↓reduceIte, hr, Option.map_some, Bool.false_eq_true]
  have h := (iotaFire_sound m (oracle0_sound m) hall (fun x y hx hp => by
    split at hp
    · rename_i he; subst he; cases hp; exact hrow
    · exact nomatch hp) hfire).1
  rw [Val.rb, Val.rb, Val.rb, Val.rb, ← hrb]
  exact h

end Rows

/-! ## Soundness -/

/-- **A derivation of the machine is a reduction row** at every depth, in every model in which
the rows of the runs that it calls are. -/
theorem MRed.sound.{w} {V : Type w} [SetTheory V] {env : Env} {H : Val → Val → Prop} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ)
    (hH : ∀ x y, H x y → ∀ d, x.GoodAt env d → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d)
    {x y : Val} (h : MRed env H x y) : ∀ d, x.GoodAt env d → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d := by
  induction h with
  | refl x => exact fun d hx => ⟨redAt_refl _ _ _, hx⟩
  | trans _ _ ih1 ih2 =>
    intro d hx
    obtain ⟨r1, g1⟩ := ih1 d hx
    obtain ⟨r2, g2⟩ := ih2 d g1
    exact ⟨r1.trans r2, g2⟩
  | hyp h => exact hH _ _ h
  | eqv h _ => exact fun d hx => ⟨by rw [(h d hx).1]; exact redAt_refl _ _ _, (h d hx).2⟩
  | head as _ ih =>
    intro d hx
    obtain ⟨gh, ga⟩ := app_good_inv hx
    obtain ⟨r1, g1⟩ := ih d gh
    exact ⟨by rw [Val.rb, Val.rb]; exact r1.spine _, app_good g1 ga⟩
  | proj s i _ ih =>
    intro d hx
    obtain ⟨r1, g1⟩ := ih d (proj_good_inv hx)
    have hr := hx.res
    rw [Val.Res] at hr
    exact ⟨by rw [Val.rb, Val.rb]; exact r1.proj s i, proj_good hr.1 g1⟩
  | beta ty b i e a as =>
    intro d hx
    obtain ⟨gh, ga⟩ := app_good_inv hx
    have hs := SlotsAt.of_lam gh
    have hr := hs.res
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
    have hF := hs.nf
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
    exact ⟨beta_row _ _ _ _ _ _ _, app_good (hs.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hr.2 hF.2
      (ga a List.mem_cons_self)).thunk fun x hx => ga x (List.mem_cons_of_mem _ hx)⟩
  | zeta ty v b i e =>
    intro d hx
    have hs := SlotsAt.of_thunk hx
    have hr := hs.res
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
    have hF := hs.nf
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
    have hv : SlotsAt env d v e := ⟨hs.cov.letVal, hs.wfs, hr.1.2, hs.ress, hF.1.2, hs.bel⟩
    exact ⟨zeta_row _ _ _ _ _ _, (hs.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) hr.2 hF.2 hv.thunk).thunk⟩
  | delta hf hl => exact fun d _ => delta_row m hf hl
  | projRed h => exact fun d hx => projRed_sound m hin (proj_good_inv hx) h
  | lit v => exact fun d hx => litToCtor_sound m.M hx
  | iota h1 h2 h3 h4 _ h6 h7 h8 h9 h10 ih =>
    intro d hx
    obtain ⟨-, ga⟩ := app_good_inv hx
    exact iota_row m h1 h2 h3 h4 ga (ih d (ga _ (List.mem_of_getElem? h4))) h6 h7 h8 h9 h10
  | natSucc _ hn hst ih =>
    rename_i a w n _
    intro d hx
    obtain ⟨-, ga⟩ := app_good_inv hx
    exact ⟨fun φ => Red.natSucc_sound m (hin φ) hst ((ih d (ga a List.mem_cons_self)).1 φ) (Val.rawNat?_rb hn),
      natLit_good hst _⟩
  | natOp hc hst _ hn1 _ hn2 hr iha ihb =>
    rename_i c a b wa wb r n₁ n₂ _ _
    intro d hx
    obtain ⟨-, ga⟩ := app_good_inv hx
    have ra := (iha d (ga a (by simp))).1
    have rb := (ihb d (ga b (by simp))).1
    have key : ∀ e : Expr, natOpResult c n₁ n₂ = some e → r.rb = e →
        RedAt m.M d (Val.app (.const c []) [a, b]).rb r.rb := by
      intro e he hre φ
      rw [hre]
      exact Red.natOp_sound m (hin φ) hc (ra φ) (Val.rawNat?_rb hn1) (rb φ) (Val.rawNat?_rb hn2) he
    unfold natResult at hr
    split at hr
    · rename_i l hres
      obtain rfl := Option.some.inj hr
      refine ⟨key _ hres rfl, ?_⟩
      rcases natOpResult_shape hres with ⟨k, hk⟩ | ⟨bn, hk⟩
      · cases hk; exact natLit_good hst _
      · exact nomatch hk
    · rename_i k hres
      split at hr
      · rename_i hk
        obtain rfl := Option.some.inj hr
        exact ⟨key _ hres rfl, ⟨trivial, rfl, hk⟩, trivial⟩
      · exact nomatch hr
    · exact nomatch hr
  | arg pre post hf hl hst hn _ ih =>
    rename_i c us ci x y _
    intro d hx
    obtain ⟨gh, ga⟩ := app_good_inv hx
    obtain ⟨r1, g1⟩ := ih d (ga x (by simp))
    refine ⟨?_, app_good gh fun z hz => ?_⟩
    · have hr := arg_row m hf hl hst (pre := rbs pre) (by rw [rbs_length]; exact hn) r1
      have e : ∀ z : Val, (Val.app (.const c us) (pre ++ z :: post)).rb =
          Expr.mkAppN (.app (Expr.mkAppN (.const c us) (rbs pre)) z.rb) (rbs post) := fun z => by
        rw [Val.rb, rbs_append, mkAppN_append]; rfl
      rw [e, e]
      exact hr.spine _
    · rcases List.mem_append.mp hz with hz | hz
      · exact ga z (by simp [hz])
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact g1
        · exact ga z (by simp [hz])
  | addSucc hst hadd =>
    rename_i x k
    intro d hx
    obtain ⟨gh, ga⟩ := app_good_inv hx
    have hsuc : (Val.const natSuccName []).GoodAt env d := by
      simp only [natLitStored, Bool.and_eq_true] at hst
      exact ⟨⟨trivial, rfl, hst.2⟩, trivial⟩
    exact ⟨addSucc_row m hin hst hadd, app_good hsuc (Goods.cons (app_good gh (Goods.cons
      (ga x List.mem_cons_self) (Goods.cons (natLit_good hst _) Goods.nil))) Goods.nil)⟩
  | addOne hst hadd =>
    rename_i x
    intro d hx
    obtain ⟨gh, ga⟩ := app_good_inv hx
    have hsuc : (Val.const natSuccName []).GoodAt env d := by
      simp only [natLitStored, Bool.and_eq_true] at hst
      exact ⟨⟨trivial, rfl, hst.2⟩, trivial⟩
    exact ⟨addOne_row m hin hst hadd, app_good hsuc (Goods.cons (ga x List.mem_cons_self) Goods.nil)⟩
  | addArg hst hadd _ ih =>
    rename_i x y w _
    intro d hx
    obtain ⟨gh, ga⟩ := app_good_inv hx
    obtain ⟨r1, r2⟩ := ih d (ga y (by simp))
    exact ⟨addArg_row m hin hst r1, app_good gh (Goods.cons (ga x List.mem_cons_self) (Goods.cons r2 Goods.nil))⟩

/-! ## Every step keeps values well formed -/

theorem Val.Ok.app {h : Val} {as : List Val} (hh : h.Ok) (ha : ∀ x ∈ as, x.Ok) : (Val.app h as).Ok := by
  refine ⟨?_, rfl⟩
  rw [Val.WF]; exact ⟨⟨hh.1, WFs_iff.mpr fun x hx => (ha x hx).1⟩, hh.2, fun x hx => (ha x hx).2⟩
theorem Val.Ok.app_inv {h : Val} {as : List Val} (q : (Val.app h as).Ok) : h.Ok ∧ ∀ x ∈ as, x.Ok := by
  have q := q.1
  rw [Val.WF] at q; exact ⟨⟨q.1.1, q.2.1⟩, fun x hx => ⟨WFs_iff.mp q.1.2 x hx, q.2.2 x hx⟩⟩
theorem Val.ok_proj {s : Name} {i : Nat} {x : Val} : (Val.proj s i x).Ok ↔ x.Ok := by
  unfold Val.Ok; rw [Val.WF]; exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
theorem Val.ok_thunk {e : Expr} {i : Inst} {s : List Val} : (Val.thunk e i s).Ok ↔ Covers e s ∧ WFs s := by
  unfold Val.Ok; rw [Val.WF]; exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
theorem Val.ok_lam {t b : Expr} {i : Inst} {s : List Val} : (Val.lam t b i s).Ok ↔ Covers (.lam t b) s ∧ WFs s := by
  unfold Val.Ok; rw [Val.WF]; exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
theorem Val.ok_const (c : Name) (us : List Level) : (Val.const c us).Ok := ⟨trivial, rfl⟩
theorem Val.ok_lit (l : Literal) : (Val.lit l).Ok := ⟨trivial, rfl⟩

theorem Val.Ok.headArgs {v h : Val} {args : List Val} (hv : v.Ok) (hh : v.headArgs = (h, args)) : h.Ok ∧ ∀ x ∈ args, x.Ok := by
  cases v with
  | app hd as => obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh; exact hv.app_inv
  | _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh; exact ⟨hv, fun _ hx => nomatch hx⟩

theorem projStep_ok {env : Env} {s : Name} {i : Nat} {c r : Val} (hc : c.Ok) (h : projStep env s i c = some r) : r.Ok := by
  unfold projStep at h
  split at h
  · rename_i k us args hha
    split at h
    · split at h
      · split at h
        · exact (hc.headArgs hha).2 r (List.mem_of_getElem? h)
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem projLit_ok {env : Env} {s : Name} {i : Nat} {c r : Val} (h : projLit env s i c = some r) : r.Ok := by
  unfold projLit at h
  split at h
  · split at h
    · obtain rfl := Option.some.inj h; exact Val.ok_lit _
    · exact nomatch h
  · rename_i b
    split at h
    · obtain ⟨-, h1, h2⟩ := eval_rb (fr := Frame.root Inst.id) ⟨trivial, Covers.of_closed (byteLitData_looseBVars b 0) _⟩ h
      exact ⟨h1, h2⟩
    · exact nomatch h
  · exact nomatch h

theorem projRed_ok {env : Env} {s : Name} {i : Nat} {c r : Val} (hc : c.Ok) (h : projRed env s i c = some r) : r.Ok := by
  unfold projRed at h
  split at h
  · rename_i r' hr; obtain rfl := Option.some.inj h; exact projStep_ok hc hr
  · exact projLit_ok h

theorem litToCtor_ok {v : Val} (h : v.Ok) : (litToCtor v).Ok := by
  unfold litToCtor
  split
  · exact Val.ok_const _ _
  · exact (Val.ok_const _ _).app fun x hx => by rw [List.mem_singleton.mp hx]; exact Val.ok_lit _
  · exact h

/-- **Every step keeps values well formed**, in a well-formed environment. -/
theorem MRed.ok {env : Env} {H : Val → Val → Prop} (hw : EnvWF env) (hH : ∀ x y, H x y → y.Ok) {x y : Val} (h : MRed env H x y) : x.Ok → y.Ok := by
  induction h with
  | refl x => exact id
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | hyp h => exact fun _ => hH _ _ h
  | eqv _ h => exact h
  | head as _ ih => exact fun h => (ih h.app_inv.1).app h.app_inv.2
  | proj s i _ ih => exact fun h => Val.ok_proj.mpr (ih (Val.ok_proj.mp h))
  | beta ty b i e a as =>
    intro h
    obtain ⟨h1, h2⟩ := h.app_inv
    obtain ⟨h3, h4⟩ := Val.ok_lam.mp h1
    have ha := h2 a List.mem_cons_self
    refine Val.Ok.app (Val.ok_thunk.mpr ⟨h3.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) ha.2, ?_⟩) fun x hx => h2 x (List.mem_cons_of_mem _ hx)
    rw [WFs]; exact ⟨ha.1, h4⟩
  | zeta ty v b i e =>
    intro h
    obtain ⟨h3, h4⟩ := Val.ok_thunk.mp h
    have hv : (Val.thunk v i e).Ok := Val.ok_thunk.mpr ⟨h3.letVal, h4⟩
    refine Val.ok_thunk.mpr ⟨h3.letBody hv.2, ?_⟩
    rw [WFs]; exact ⟨hv.1, h4⟩
  | delta hf hl => exact fun _ => Val.ok_thunk.mpr ⟨Covers.of_closed (defn_value_closed hw hf) _, trivial⟩
  | projRed h => exact fun q => projRed_ok (Val.ok_proj.mp q) h
  | lit v => exact litToCtor_ok
  | iota hrec hus hpeel hm₀ _ hha hctor hrule hlen hc3 ih =>
    rename_i c us all m₀ m cj usj margs cv mI rP isK rules cvj cnP cnF cT rl _
    intro h
    obtain ⟨-, hall⟩ := h.app_inv
    have hmI : mI < all.length := (List.getElem?_eq_some_iff.mp hm₀).1
    have hmargs := ((ih (hall _ (List.mem_of_getElem? hm₀))).headArgs hha).2
    have hrl : rl ∈ rules := List.mem_of_find?_eq_some hrule
    obtain ⟨-, -, -, -, -, hrecwf⟩ := hw.consts _ (Env.find?_mem hrec)
    obtain ⟨-, -, -, hrhscl, -⟩ := hrecwf cv mI rP isK rules rfl rl hrl
    obtain ⟨hrPle, hbinds⟩ := hw.rules _ (Env.find?_mem hrec) cv mI rP isK rules rfl rl hrl
    obtain ⟨⟨bs, b⟩, hs⟩ := Option.isSome_iff_exists.mp hbinds
    have hvs : ∀ x ∈ (all.take rP ++ margs.drop cnP).reverse, x.Ok := fun x hx => by
      rcases List.mem_append.mp (List.mem_reverse.mp hx) with hx | hx
      · exact hall x (List.mem_of_mem_take hx)
      · exact hmargs x (List.mem_of_mem_drop hx)
    have hvlen : (all.take rP ++ margs.drop cnP).reverse.length = rP + rl.nfields := by simp; omega
    have hbody : rl.rhs.lamBody (rP + rl.nfields) = b := ConLeche.Expr.lamBody_of_stripLams hs
    have hcov : Covers b (all.take rP ++ margs.drop cnP).reverse := by
      have := Covers.stripLams (env := []) (xs := (all.take rP ++ margs.drop cnP).reverse)
        (by rw [hvlen]; exact hs) (Covers.of_closed hrhscl _) fun x hx => (hvs x hx).2
      rwa [List.append_nil] at this
    exact Val.Ok.app (Val.ok_thunk.mpr ⟨by rw [hbody]; exact hcov, WFs_iff.mpr fun x hx => (hvs x hx).1⟩) fun x hx => hall x (List.mem_of_mem_drop hx)
  | natSucc _ hn hst ih => exact fun _ => Val.ok_lit _
  | natOp hc hst _ hn1 _ hn2 hr iha ihb =>
    intro _
    unfold natResult at hr
    split at hr
    · obtain rfl := Option.some.inj hr; exact Val.ok_lit _
    · split at hr
      · obtain rfl := Option.some.inj hr; exact Val.ok_const _ _
      · exact nomatch hr
    · exact nomatch hr
  | arg pre post hf hl hst hn _ ih =>
    intro h
    obtain ⟨h1, h2⟩ := h.app_inv
    refine h1.app fun z hz => ?_
    rcases List.mem_append.mp hz with hz | hz
    · exact h2 z (by simp [hz])
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ih (h2 _ (by simp))
      · exact h2 z (by simp [hz])
  | addSucc hst hadd =>
    intro h
    obtain ⟨h1, h2⟩ := h.app_inv
    refine (Val.ok_const _ _).app fun z hz => ?_
    rw [List.mem_singleton.mp hz]
    refine (Val.ok_const _ _).app fun z hz => ?_
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h2 _ List.mem_cons_self
    · rw [List.mem_singleton.mp hz]; exact Val.ok_lit _
  | addOne hst hadd =>
    intro h
    obtain ⟨h1, h2⟩ := h.app_inv
    exact (Val.ok_const _ _).app fun z hz => by rw [List.mem_singleton.mp hz]; exact h2 _ List.mem_cons_self
  | addArg hst hadd _ ih =>
    intro h
    obtain ⟨h1, h2⟩ := h.app_inv
    refine h1.app fun z hz => ?_
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h2 _ List.mem_cons_self
    · rw [List.mem_singleton.mp hz]; exact ih (h2 _ (by simp))

/-! ## What the machine may hand to the general engine -/

/-- A property that the machine's steps keep, and that passes to the parts of a value. -/
structure GClosed (env : Env) (H : Val → Val → Prop) (G : Val → Prop) : Prop where
  red : ∀ {x y : Val}, MRed env H x y → G x → G y
  app : ∀ {h : Val} {as : List Val}, G h → (∀ a ∈ as, G a) → G (.app h as)
  head : ∀ {h : Val} {as : List Val}, G (.app h as) → G h
  arg : ∀ {h : Val} {as : List Val}, G (.app h as) → ∀ a ∈ as, G a
  sub : ∀ {s : Name} {i : Nat} {x : Val}, G (.proj s i x) → G x
  slot : ∀ {e : Expr} {i : Inst} {slots : List Val}, G (.thunk e i slots) → ∀ x ∈ slots, x.isDummy = false → G x
  slotL : ∀ {t b : Expr} {i : Inst} {slots : List Val}, G (.lam t b i slots) → ∀ x ∈ slots, x.isDummy = false → G x
  letV : ∀ {t v b : Expr} {i : Inst} {slots : List Val}, G (.thunk (.letE t v b) i slots) → G (.thunk v i slots)

/-- **`x` is met by the machine on its way from `v`**: it has every property that `v` has and that
the steps keep. -/
def Reach (env : Env) (H : Val → Val → Prop) (v x : Val) : Prop :=
  ∀ G : Val → Prop, GClosed env H G → G v → G x

theorem MRed.mono {env : Env} {H H' : Val → Val → Prop} (hs : ∀ x y, H x y → H' x y) {x y : Val}
    (h : MRed env H x y) : MRed env H' x y := by
  induction h with
  | refl x => exact .refl x
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | hyp h => exact .hyp (hs _ _ h)
  | eqv h h' => exact .eqv h h'
  | head as _ ih => exact .head as ih
  | proj s i _ ih => exact .proj s i ih
  | beta ty b i e a as => exact .beta ty b i e a as
  | zeta ty v b i e => exact .zeta ty v b i e
  | delta hf hl => exact .delta hf hl
  | projRed h => exact .projRed h
  | lit v => exact .lit v
  | iota h1 h2 h3 h4 _ h6 h7 h8 h9 h10 ih => exact .iota h1 h2 h3 h4 ih h6 h7 h8 h9 h10
  | natSucc _ hn hst ih => exact .natSucc ih hn hst
  | natOp hc hst _ hn1 _ hn2 hr iha ihb => exact .natOp hc hst iha hn1 ihb hn2 hr
  | arg pre post hf hl hst hn _ ih => exact .arg pre post hf hl hst hn ih
  | addSucc hst hadd => exact .addSucc hst hadd
  | addOne hst hadd => exact .addOne hst hadd
  | addArg hst hadd _ ih => exact .addArg hst hadd ih

theorem GClosed.anti {env : Env} {H H' : Val → Val → Prop} (hs : ∀ x y, H x y → H' x y) {G : Val → Prop}
    (h : GClosed env H' G) : GClosed env H G :=
  { h with red := fun hr => h.red (hr.mono hs) }

theorem Reach.mono {env : Env} {H H' : Val → Val → Prop} (hs : ∀ x y, H x y → H' x y) {v x : Val}
    (h : Reach env H v x) : Reach env H' v x := fun G hG => h G (hG.anti hs)

/-- Being a good value at a depth is such a property. -/
theorem gclosed_good.{w} {V : Type w} [SetTheory V] {env : Env} {H : Val → Val → Prop} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ)
    (hH : ∀ x y, H x y → ∀ d, x.GoodAt env d → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d) (d : Nat) :
    GClosed env H fun x => x.GoodAt env d where
  red h hx := (MRed.sound m hin hH h d hx).2
  app := app_good
  head h := (app_good_inv h).1
  arg h := (app_good_inv h).2
  sub := proj_good_inv
  slot h _ hx hn := (SlotsAt.of_thunk h).good hx hn
  slotL h _ hx hn := (SlotsAt.of_lam h).good hx hn
  letV h := by
    have hs := SlotsAt.of_thunk h
    have hr := hs.res; have hF := hs.nf
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
    exact SlotsAt.thunk ⟨hs.cov.letVal, hs.wfs, hr.1.2, hs.ress, hF.1.2, hs.bel⟩

/-- Being well formed is such a property. -/
theorem gclosed_ok {env : Env} {H : Val → Val → Prop} (hw : EnvWF env) (hH : ∀ x y, H x y → y.Ok) : GClosed env H Val.Ok where
  red h := h.ok hw hH
  app := Val.Ok.app
  head h := h.app_inv.1
  arg h := h.app_inv.2
  sub := Val.ok_proj.mp
  slot h x hx hn := ⟨WFs_iff.mp (Val.ok_thunk.mp h).2 x hx, hn⟩
  slotL h x hx hn := ⟨WFs_iff.mp (Val.ok_lam.mp h).2 x hx, hn⟩
  letV h := Val.ok_thunk.mpr ⟨(Val.ok_thunk.mp h).1.letVal, (Val.ok_thunk.mp h).2⟩

/-- **What the machine meets on its way from a well-formed value is well formed.** -/
theorem Reach.ok {env : Env} {H : Val → Val → Prop} (hw : EnvWF env) (hH : ∀ x y, H x y → y.Ok) {v x : Val} (h : Reach env H v x) (hv : v.Ok) : x.Ok :=
  h _ (gclosed_ok hw hH) hv

end NM

#print axioms NM.MRed.sound
#print axioms NM.Reach.ok
