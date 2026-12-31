import ConPanqueque.NM.S.Conv
import ConPanqueque.NM.Core

/-!
# NM/S/Core: the stateful record driver and the end-to-end theorem with retained caches

`engineRecordS` is `engineRecord` of `NM/Core.lean` on the stateful machine; `checkRecordS` adds
the model-free guards.  `checkRecordS_sound`: from a state satisfying the invariant, an accepted
record satisfies the fold's contract and leaves a state satisfying the invariant.

`nmCoreS P : Core V` has `St := NM.St`, `Inv := St.Inv`: the tables are RETAINED across
declarations (`St.Inv.stable`, `St.Inv.mono`), under any flush policy `P` (`St.Inv.weaken`).
`nm_modelS` is `core_model` for it.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- **The engine on one record**, stateful: the type and the value are typed as NODES under
the root frame (`nm_check`: `infer(ty, fr, 1)`, `infer(vl, fr, 1)`), then the value's type is
checked against the type's value. -/
def engineRecordS (P : Policy) (env : Env) (k n : Nat) (cv : ConstantVal) (value : Expr)
    (isThm : Bool) : M St Bool :=
  match eval cv.type (Frame.root Inst.id) with
  | none => M.fail
  | some T =>
    dropN (inferNS P (machineOracleS P env k) env n) cv.type (Frame.root Inst.id) >>= fun TT =>
      match TT with
      | .val tT =>
        whnfS P (machineOracleS P env k) env n tT >>= fun w =>
          match w with
          | .sort u =>
            if isThm = true ∧ Level.isEquiv u .zero = false then pure false
            else
              match eval value (Frame.root Inst.id) with
              | none => M.fail
              | some v =>
                dropN (inferNS P (machineOracleS P env k) env n) value (Frame.root Inst.id) >>=
                  fun Tv => checkS P (machineOracleS P env k) env (n + 1) v Tv T
          | _ => pure false
      | .lamTy .. => M.fail

/-- **The stateful front door on a theorem (`isThm`) or plain-definition record**: the state
after an accepted record, or `none`. -/
def checkRecordS (P : Policy) (env : Env) (k n : Nat) (st : St) (cv : ConstantVal)
    (value : Expr) (isThm : Bool) : Option St :=
  if headerB env cv && valueB env cv value then
    match engineRecordS P env k n cv value isThm st with
    | .ok true st' => some st'
    | _ => none
  else none

theorem engineRecordS_sound {P : Policy} {env : Env} (m : EnvModel V env)
    (hoff : OffBase env m.M) {k n : Nat} {cv : ConstantVal} {value : Expr} {isThm : Bool}
    (g : HeaderG env cv) (gv : ValueGuards env cv value) :
    Triple (St.Inv env m.M) (engineRecordS P env k n cv value isThm) fun r => r = true →
      ValueRows m.M cv value ∧ (isThm = true → PropRows m.M cv) := by
  have hin : ∀ φ, RulesInputs m φ := fun φ => rulesInputsS_of m hoff φ
  have hO := fun d => machineOracleS_sound (P := P) m hin k d
  obtain ⟨hfT, hnT⟩ := frame0 g.nofvar g.closed
  obtain ⟨hfV, hnV⟩ := frame0 gv.nofvar gv.closed
  unfold engineRecordS
  split
  · exact Triple.fail
  rename_i T hT
  have hTG : ∀ d, T.rb = cv.type ∧ T.GoodAt env d := fun d =>
    evalClosed_good (d := d) g.closed g.resolve g.nofvar hT
  have hroot : ∀ {e : Expr}, e.looseBVarsBounded 0 = true → Verify.Res env e → e.hasFvar = false →
      EvOk env 0 e (Frame.root Inst.id) := fun hcl hr hF =>
    ⟨⟨trivial, Covers.of_closed hcl _⟩, hr, hF, trivial, trivial⟩
  have hN := (inferNPCheckS_sound (P := P) m hin hO n).2.1 0
  have hTT' := (hN.toE) _ _ T (hroot g.closed g.resolve g.nofvar) hT (hTG 0).2
  refine Triple.bind hTT' fun TT hTT => ?_
  split
  · rename_i tT
    obtain ⟨hrowT, htTG⟩ := hTT
    rw [TClaim, (hTG 0).1] at hrowT
    refine Triple.bind ((machineS_sound m hin hO n 0).2.2 tT htTG) fun w hw => ?_
    split
    · rename_i u
      obtain ⟨hred, -⟩ := hw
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
      split
      · exact Triple.pure fun h => nomatch h
      · rename_i hprop
        split
        · exact Triple.fail
        · rename_i v hv'
          obtain ⟨hvrb, hvG⟩ := evalClosed_good (d := 0) gv.closed gv.resolve gv.nofvar hv'
          have hck : Triple (St.Inv env m.M)
              (dropN (inferNS P (machineOracleS P env k) env n) value (Frame.root Inst.id) >>=
                fun Tv => checkS P (machineOracleS P env k) env (n + 1) v Tv T)
              fun r => r = true → ChkAt m.M 0 v.rb T.rb :=
            Triple.bind (hN.toE _ _ v (hroot gv.closed gv.resolve gv.nofvar) hv' hvG)
              fun Tv ⟨h1, h2⟩ =>
                (inferNPCheckS_sound (P := P) m hin hO (n + 1)).2.2 0 v Tv T hvG (hTG 0).2 h1 h2
          refine Triple.mono hck fun r hr h => ⟨fun φ => ?_, fun ht φ => ?_⟩
          · obtain ⟨hwdT, hmT⟩ := hsort φ
            have hTy : IsTy (Sem.eval m.M φ σ₀ ρ₀ cv.type) := IsTy_of_mem_univ hmT
            have hc := hr h φ
            rw [(hTG 0).1, hvrb] at hc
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
    · exact Triple.pure fun h => nomatch h
  · exact Triple.fail

/-- **The stateful record driver is sound** and keeps the invariant: the replacement of
`checkRecord_sound`. -/
theorem checkRecordS_sound {P : Policy} {env : Env} (m : EnvModel V env)
    (hoff : OffBase env m.M) {k n : Nat} {st st' : St} {cv : ConstantVal} {value : Expr}
    {isThm : Bool} (hinv : St.Inv env m.M st)
    (h : checkRecordS P env k n st cv value isThm = some st') :
    HeaderGuards env cv ∧ ValueGuards env cv value ∧ ValueRows m.M cv value ∧
      (isThm = true → PropRows m.M cv) ∧ St.Inv env m.M st' := by
  unfold checkRecordS at h
  split at h
  · rename_i hg
    rw [Bool.and_eq_true] at hg
    have g := headerB_sound hg.1
    have gv := valueB_sound hg.2
    split at h
    · rename_i st'' he
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := (engineRecordS_sound (P := P) m hoff g.toHeaderG gv).ok hinv he
      exact ⟨g, gv, (h1 rfl).1, (h1 rfl).2, h2⟩
    · exact nomatch h
  · exact nomatch h

/-! ## A header's type is a type -/

/-- **The engine on an axiom's type**, stateful: the type is typed as a node under the root frame
and its type reduced to a sort. -/
def engineTyS (P : Policy) (env : Env) (k n : Nat) (ty : Expr) : M St Level :=
  match eval ty (Frame.root Inst.id) with
  | none => M.fail
  | some _ =>
    dropN (inferNS P (machineOracleS P env k) env n) ty (Frame.root Inst.id) >>=
      ensureSortS (whnfS P (machineOracleS P env k) env n)

/-- The model-free guards on a term whose sort is inferred. -/
def tyB (env : Env) (ty : Expr) : Bool :=
  ty.looseBVarsBounded 0 && !ty.hasFvar && ty.constsResolve env

theorem tyB_sound {env : Env} {ty : Expr} (h : tyB env ty = true) :
    ty.looseBVarsBounded 0 = true ∧ ty.hasFvar = false ∧ ty.constsResolve env = true := by
  simp only [tyB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem engineTyS_sound {P : Policy} {env : Env} (m : EnvModel V env)
    (hoff : OffBase env m.M) {k n : Nat} {ty : Expr} (g : tyB env ty = true) :
    Triple (St.Inv env m.M) (engineTyS P env k n ty) fun _ =>
      ∀ φ : Name → Nat, WellDenotedTy m.M φ σ₀ ρ₀ ty := by
  obtain ⟨gc, gf, gr⟩ := tyB_sound g
  have hin : ∀ φ, RulesInputs m φ := fun φ => rulesInputsS_of m hoff φ
  have hO := fun d => machineOracleS_sound (P := P) m hin k d
  obtain ⟨hfT, hnT⟩ := frame0 gf gc
  unfold engineTyS
  split
  · exact Triple.fail
  rename_i T hT
  obtain ⟨hTr, hTG⟩ := evalClosed_good (d := 0) gc gr gf hT
  have hroot : EvOk env 0 ty (Frame.root Inst.id) :=
    ⟨⟨trivial, Covers.of_closed gc _⟩, gr, gf, trivial, trivial⟩
  have hN := (inferNPCheckS_sound (P := P) m hin hO n).2.1 0
  refine Triple.bind ((hN.toE) _ _ T hroot hT hTG) fun TT hTT => ?_
  obtain ⟨hrowT, htTG⟩ := hTT
  refine Triple.mono (ensureSortS_sound (machineS_sound m hin hO n 0).2.2 hrowT htTG)
    fun u ⟨s, hi, hred⟩ φ => ?_
  rw [hTr] at hi
  obtain ⟨hfs, hsub, hrow⟩ := hi φ hfT
  obtain ⟨hwd, hgs, hm⟩ := hrow σ₀ (fvarsOk_of_nil hnT)
  obtain ⟨-, -, hr⟩ := hred φ hfs
  have heq := (hr σ₀ (fvarsOk_of_nil (leaves_nil_of_sub hsub hnT)) hgs.1 hgs.2.ne_pt).2
  rw [heq, eval_sort] at hm
  exact ⟨hwd, IsTy_of_mem_univ hm⟩

/-- **The stateful front door on an axiom's type.** -/
def checkTypeS (P : Policy) (env : Env) (k n : Nat) (st : St) (ty : Expr) : Option St :=
  if tyB env ty then
    match engineTyS P env k n ty st with
    | .ok _ st' => some st'
    | _ => none
  else none

theorem checkTypeS_sound {P : Policy} {env : Env} (m : EnvModel V env)
    (hoff : OffBase env m.M) {k n : Nat} {st st' : St} {ty : Expr}
    (hinv : St.Inv env m.M st) (h : checkTypeS P env k n st ty = some st') :
    (∀ φ : Name → Nat, WellDenotedTy m.M φ σ₀ ρ₀ ty) ∧ St.Inv env m.M st' := by
  unfold checkTypeS at h
  split at h
  · rename_i g
    split at h
    · rename_i u st'' he
      obtain rfl := Option.some.inj h
      exact (engineTyS_sound (P := P) m hoff g).ok hinv he
    · exact nomatch h
  · exact nomatch h

/-! ## Engine queries outside a record of the engine's kinds -/

/-- **A computation of the engine**: one that keeps the state invariant at every model of the
environment.  Every operation of the stateful machine is one at good inputs (its `_sound`
theorem), and they compose (`EngineS.bind`); what an operation answers may be used or ignored. -/
def EngineS (V : Type w) [SetTheory V] (env : Env) {α : Type} (c : M St α)
    (Q : (m : EnvModel V env) → α → Prop) : Prop :=
  ∀ m : EnvModel V env, OffBase env m.M → Triple (St.Inv env m.M) c (Q m)

theorem EngineS.pure {env : Env} {α : Type} (a : α) :
    EngineS V env (Pure.pure a : M St α) fun _ _ => True :=
  fun _ _ => Triple.pure trivial

theorem EngineS.bind {env : Env} {α β : Type} {c : M St α} {f : α → M St β}
    {Q : (m : EnvModel V env) → α → Prop} {R : (m : EnvModel V env) → β → Prop}
    (h1 : EngineS V env c Q)
    (h2 : ∀ a, ∀ m : EnvModel V env, OffBase env m.M → Q m a →
      Triple (St.Inv env m.M) (f a) (R m)) :
    EngineS V env (c >>= f) R :=
  fun m hoff => Triple.bind (h1 m hoff) fun a ha => h2 a m hoff ha

/-- `whnf` at a good value, at any depth (an open term's variables are the machine's). -/
theorem EngineS.whnf {P : Policy} {env : Env} (k n d : Nat) {v : Val} (hv : v.GoodAt env d) :
    EngineS V env (whnfS P (machineOracleS P env k) env n v) fun _ w => w.GoodAt env d :=
  fun m hoff =>
    have hin : ∀ φ, RulesInputs m φ := fun φ => rulesInputsS_of m hoff φ
    have hO := fun d => machineOracleS_sound (P := P) m hin k d
    Triple.mono ((machineS_sound m hin hO n d).2.2 v hv) fun _ h => h.2

/-- `infer(node, frame, 1)` at a good node under a good frame, at any depth. -/
theorem EngineS.inferN {P : Policy} {env : Env} (k n d : Nat) {e : Expr} {fr : Frame} {v : Val}
    (he : EvOk env d e fr) (hv : eval e fr = some v) (hG : v.GoodAt env d) :
    EngineS V env (dropN (inferNS P (machineOracleS P env k) env n) e fr)
      fun m T => TClaim m.M d v.rb T ∧ T.GoodAt env d :=
  fun m hoff =>
    have hin : ∀ φ, RulesInputs m φ := fun φ => rulesInputsS_of m hoff φ
    have hO := fun d => machineOracleS_sound (P := P) m hin k d
    ((inferNPCheckS_sound (P := P) m hin hO n).2.1 d).toE _ _ v he hv hG

/-- The value check after an inference (`xe_has_type`): the answer of `infer` is what the
check needs. -/
theorem EngineS.hasType {P : Policy} {env : Env} (k n d : Nat) {e : Expr} {fr : Frame}
    {v T : Val} (he : EvOk env d e fr) (hv : eval e fr = some v) (hG : v.GoodAt env d)
    (hT : T.GoodAt env d) :
    EngineS V env (dropN (inferNS P (machineOracleS P env k) env n) e fr >>= fun Tv =>
      checkS P (machineOracleS P env k) env (n + 1) v Tv T) fun _ _ => True :=
  EngineS.bind (EngineS.inferN k n d he hv hG) fun Tv m hoff ⟨h1, h2⟩ =>
    have hin : ∀ φ, RulesInputs m φ := fun φ => rulesInputsS_of m hoff φ
    have hO := fun d => machineOracleS_sound (P := P) m hin k d
    Triple.mono ((inferNPCheckS_sound (P := P) m hin hO (n + 1)).2.2 d v Tv T hG hT h1 h2)
      fun _ _ => trivial

/-- **A query and what it establishes**: from a part of the tables (the budget cleared, the
in-progress stack emptied, any flush), a computation of the engine ran to its end. -/
theorem EngineS.qryP {env : Env} {st st₀ st' : St} {α : Type} {c : M St α}
    {Q : (m : EnvModel V env) → α → Prop} {a : α} (hs : st₀.Sub st) (hc : EngineS V env c Q)
    (he : c st₀ = .ok a st') (m : EnvModel V env) (hoff : OffBase env m.M)
    (hinv : St.Inv env m.M st) : Q m a ∧ St.Inv env m.M st' :=
  (hc m hoff).ok (hinv.weaken hs) he

/-- **The new core with retained caches**, under a flush policy.  A record runs from the tables
the records before it left or from any part of them (`st₀.Sub st`: a FLUSH between records;
`st₀ = st` is "no flush", empty tables are the flat layer's `region_reset`, after which no id of
the old tables exists; the fields without a row, `clk` among them, are free;
`docs/new-machine/L2-ARCH.md` §4).  Inside a record the tables change only by the machine's
writes and the policy. -/
def nmCoreS (V : Type w) [SetTheory V] (P : Policy) : Core V where
  St := St
  init := {}
  Inv := fun env M st => St.Inv env M st
  stable := fun hM h => h.stable hM
  mono := fun hfr hQ h => h.mono hfr hQ
  init_inv := fun M => St.Inv.init _ M
  Run := fun env st cv value isThm st' =>
    ∃ k n st₀, st₀.Sub st ∧ checkRecordS P env k n st₀ cv value isThm = some st'
  sound := fun m _ _ _ _ _ hoff hinv hrun =>
    let ⟨_, _, _, hs, h⟩ := hrun
    checkRecordS_sound m hoff (hinv.weaken hs) h
  RunTy := fun env st ty st' =>
    ∃ k n st₀, st₀.Sub st ∧ checkTypeS P env k n st₀ ty = some st'
  soundTy := fun m _ _ _ hoff hinv hrun =>
    let ⟨_, _, _, hs, h⟩ := hrun
    checkTypeS_sound m hoff (hinv.weaken hs) h

/-- **The end-to-end theorem with caches retained across declarations**: a stream accepted by
the hybrid of con-leche's checker and the stateful machine's record driver, the tables carried
from record to record under any flush policy, has a model, and no constant of it has type
`False`. -/
theorem nm_modelS {P : Policy} {pins : List NatOpPinSet} {ds : List Declaration} {env' : Env}
    {st' : St} (h : CRun (nmCoreS V P) pins Env.empty {} ds env' st') :
    Nonempty (EnvModel V (streamEnv ds)) ∧
      ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False :=
  core_model (nmCoreS V P) h

end NM

#print axioms NM.checkRecordS_sound
#print axioms NM.nm_modelS
