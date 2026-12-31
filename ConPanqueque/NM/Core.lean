import ConPanqueque.NM.Conv
import ConLeche.Model.Capstone

/-!
# NM/Core: the record driver and the end-to-end theorem

`checkRecord env k n cv value isThm` is the front door on one theorem or plain-definition
record (PROTOTYPE-SPEC B.3, `plain`): the model-free guards (`headerB`, `valueB`), then the
engine on the concrete machine at fuel level `k` (own fuel `n`):

1. the declared type is evaluated and typed, its type reduces to a sort (`ensure_sort`);
2. for a theorem the sort is `Prop` (`Level.isEquiv u 0`);
3. the value is evaluated and CHECKED against the declared type's value (`checkValM`: infer,
   then compare — a λ against the `∀` without a type being built for it; PROOF-ARCH §13).

`checkRecord_sound`: the fold's whole obligation (`HeaderGuards`, `ValueGuards`, `ValueRows`,
`PropRows`) at every model of the prefix that is the base off the stored names.  `nmCore` is
the `Core` (no retained state in the memo-free machine) and `nm_model` the target theorem.

`MachineSound`/`AcceptsRec`/`rows_of_accepts` of `NM/Sem.lean` ask a type VALUE for the value
of the record (`InferTop value vT ∧ ConvTy vT T`); a λ has none (PROOF-ARCH §9, mismatch 11).
The composition is redone here from one check row (`checkTop_sound`), directly into
`Core.sound`.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- The model-free guards on a header, as the front door computes them (B.3 checks 1–6). -/
def headerGB (env : Env) (cv : ConstantVal) : Bool :=
  (env.find? cv.name).isNone && Name.nodup cv.levelParams &&
    cv.type.looseBVarsBounded 0 && !cv.type.hasFvar &&
    cv.type.allLevelParamsDefined cv.levelParams && cv.type.constsResolve env &&
    litShapeOk (.axiomInfo cv) && !reservedBasisNames.contains cv.name

/-- … and that the name has no gate. -/
def headerB (env : Env) (cv : ConstantVal) : Bool := headerGB env cv && !natOpName cv.name

/-- The model-free guards on a value (B.3 check 9). -/
def valueB (env : Env) (cv : ConstantVal) (value : Expr) : Bool :=
  value.looseBVarsBounded 0 && !value.hasFvar &&
    value.allLevelParamsDefined cv.levelParams && value.constsResolve env

theorem headerGB_sound {env : Env} {cv : ConstantVal} (h : headerGB env cv = true) :
    HeaderG env cv := by
  simp only [headerGB, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, -⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, litShapeAt_of_check h6, h7⟩

theorem headerB_sound {env : Env} {cv : ConstantVal} (h : headerB env cv = true) :
    HeaderGuards env cv := by
  rw [headerB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨headerGB_sound h.1, h.2⟩

theorem valueB_sound {env : Env} {cv : ConstantVal} {value : Expr}
    (h : valueB env cv value = true) : ValueGuards env cv value := by
  simp only [valueB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- **The engine on one record** (B.3 checks 7, 8, 10). -/
def engineRecord (env : Env) (k n : Nat) (cv : ConstantVal) (value : Expr) (isThm : Bool) :
    Option Bool :=
  match eval cv.type (Frame.root Inst.id) with
  | none => none
  | some T =>
    match inferM (machineOracle env k) env n T with
    | some (.val tT) =>
      match whnfM (machineOracle env k) env n tT with
      | some (.sort u) =>
        if isThm = true ∧ Level.isEquiv u .zero = false then some false
        else
          match eval value (Frame.root Inst.id) with
          | none => none
          | some v => checkValM (machineOracle env k) env n v T
      | some _ => some false
      | none => none
    | _ => none

/-- **The front door on a theorem (`isThm`) or plain-definition record.** -/
def checkRecord (env : Env) (k n : Nat) (cv : ConstantVal) (value : Expr) (isThm : Bool) :
    Bool :=
  headerB env cv && valueB env cv value && engineRecord env k n cv value isThm == some true

/-- **The record driver is sound**: an accepted record satisfies the fold's contract at every
model of the prefix that is the base off the stored names. -/
theorem checkRecord_sound {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M) {k n : Nat}
    {cv : ConstantVal} {value : Expr} {isThm : Bool}
    (h : checkRecord env k n cv value isThm = true) :
    HeaderGuards env cv ∧ ValueGuards env cv value ∧ ValueRows m.M cv value ∧
      (isThm = true → PropRows m.M cv) := by
  simp only [checkRecord, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hh, hv⟩, he⟩ := h
  have g := headerB_sound hh
  have gv := valueB_sound hv
  refine ⟨g, gv, ?_⟩
  have hin : ∀ φ, RulesInputs m φ := fun φ => rulesInputsS_of m hoff φ
  have hO := machineOracle_sound m hin k
  obtain ⟨hfT, hnT⟩ := frame0 g.nofvar g.closed
  obtain ⟨hfV, hnV⟩ := frame0 gv.nofvar gv.closed
  unfold engineRecord at he
  split at he
  · exact nomatch he
  · rename_i T hT
    have hTG : ∀ d, T.rb = cv.type ∧ T.GoodAt env d := fun d =>
      evalClosed_good (d := d) g.closed g.resolve g.nofvar hT
    split at he
    · rename_i tT htT
      obtain ⟨hrowT, htTG⟩ := inferM_sound m hin hO (hTG 0).2 htT
      rw [(hTG 0).1] at hrowT
      split at he
      · rename_i u hu
        obtain ⟨hred, -⟩ := whnf_sound m hin (hO 0) htTG hu
        rw [Val.rb] at hred
        have hsort : ∀ φ : Name → Nat, WellDenoted m.M φ σ₀ ρ₀ cv.type ∧
            Sem.eval m.M φ σ₀ ρ₀ cv.type ∈ˢ (univ (u.eval φ) : V) := by
          intro φ
          obtain ⟨hftT, hsub, hrow⟩ := hrowT φ hfT
          obtain ⟨hwd, hgs, hm⟩ := hrow σ₀ (fvarsOk_of_nil hnT)
          obtain ⟨-, -, hr⟩ := hred φ hftT
          have heq := (hr σ₀ (fvarsOk_of_nil (leaves_nil_of_sub hsub hnT)) hgs.1 hgs.2.ne_pt).2
          rw [heq, eval_sort] at hm
          exact ⟨hwd, hm⟩
        split at he
        · exact nomatch he
        · rename_i hprop
          split at he
          · exact nomatch he
          · rename_i v hv'
            have hck := checkTop_sound m hin hO gv.closed gv.nofvar gv.resolve hv'
              (fun d => (hTG d).2) he
            refine ⟨fun φ => ?_, fun ht φ => ?_⟩
            · obtain ⟨hwdT, hmT⟩ := hsort φ
              have hTy : IsTy (Sem.eval m.M φ σ₀ ρ₀ cv.type) := IsTy_of_mem_univ hmT
              have hc := hck φ 0
              rw [(hTG 0).1] at hc
              obtain ⟨hwdV, hmV⟩ := hc hfV hfT σ₀ (fvarsOk_of_nil hnV) (fvarsOk_of_nil hnT)
                ⟨hwdT, hTy⟩
              exact ⟨⟨hwdT, hTy⟩, hwdV, hmV⟩
            · have hm := (hsort φ).2
              have hz : Level.isEquiv u .zero = true := by
                cases hq : Level.isEquiv u .zero with
                | true => rfl
                | false => exact absurd ⟨ht, hq⟩ hprop
              rw [ConLeche.Level.isEquiv_sound hz, show Level.eval _ Level.zero = 0 from rfl,
                univ_zero] at hm
              exact hm
      · exact nomatch he
      · exact nomatch he
    · exact nomatch he

/-- **The new core**, memo-free: no retained state, so the cache invariant is trivial. -/
def nmCore (V : Type w) [SetTheory V] : Core V where
  St := Unit
  init := ()
  Inv := fun _ _ _ => True
  stable := fun _ _ => trivial
  mono := fun _ _ _ => trivial
  init_inv := fun _ => trivial
  Run := fun env _ cv value isThm _ => ∃ k n, checkRecord env k n cv value isThm = true
  sound := fun m _ _ _ _ _ hoff _ hrun =>
    let ⟨_, _, h⟩ := hrun
    let ⟨a, b, c, e⟩ := checkRecord_sound m hoff h
    ⟨a, b, c, e, trivial⟩
  -- the memo-free core takes theorem and definition records only
  RunTy := fun _ _ _ _ => False
  soundTy := fun _ _ _ _ _ _ h => h.elim

/-- **The end-to-end theorem**: a stream accepted by the hybrid of con-leche's checker (every
record kind but theorems and plain definitions) and the new machine's record driver has a
model, and no constant of it has type `False`. -/
theorem nm_model {pins : List NatOpPinSet} {ds : List Declaration} {env' : Env} {st' : Unit}
    (h : CRun (nmCore V) pins Env.empty () ds env' st') :
    Nonempty (EnvModel V (streamEnv ds)) ∧
      ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False :=
  core_model (nmCore V) h

end NM

#print axioms NM.checkRecord_sound
#print axioms NM.nm_model
