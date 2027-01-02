import ConPanqueque.NM.Sh.Chk
import ConPanqueque.NM.Rescue
import ConPanqueque.NM.S.State
import ConLeche.Model.Rules.Sound

/-!
# NM/Sh/Der: the rules of the core on shared terms

What the program keeps at its terms are facts that follow by these rules (`Der`).  They speak of terms and of the
environment only: no model, no valuation of the levels and no depth, so a fact stays one when the environment grows
(`Der.mono`), and the proof of the program is about terms alone.  `Der.sound`: in every model they mean what they should.

The rules are con-leche's (`ConLeche/Rules/Rel.lean`), with the differences that the program needs: a binder is opened at any
variable that is fresh; a λ is checked together with a function type (`chk`); a type is replaced by what it reduces to.
-/

namespace NM.Sh
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory ConLeche.Model.Rules

/-- zero under every assignment -/
def LZero (l : Level) : Prop := ∀ φ : Name → Nat, l.eval φ = 0

/-- What is known. -/
inductive J where
  /-- `a` reduces to `b` -/
  | rd (a b : Expr)
  /-- the same for the major premise of a recursor -/
  | rds (a b : Expr)
  | cv (a b : Expr)
  /-- converted, the point included -/
  | cvu (a b : Expr)
  | cvl (as bs : List Expr)
  /-- `e` has the type `t`, found with checks (`true`) or without -/
  | ty (f : Bool) (e t : Expr)
  | chk (e A : Expr)
  /-- the arguments fit the telescope -/
  | certs (T : Expr) (args : List Expr)
  /-- the marked domains of the telescope are propositions -/
  | rows (ns : List Bool) (C : Expr)
  /-- the field may be projected at these levels -/
  | guard (entry : ProjEntry) (us : List Level)

/-- Is the constructor application to be checked (`c3`), or may it go without?  As con-leche's `IotaCaseS`, without the family whose
sort has to be found by reduction. -/
def CaseOk (env : Env) (isK : Bool) (T : Name) (us : List Level) (c3 : Bool) : Prop :=
  c3 = true ∨ iotaNoCert env.find? isK T us.length = true ∨
    ∃ cvT caps, ctorFamily env.find? T = some (cvT, caps) ∧ cvT.levelParams.length = us.length ∧ formerNeverZero cvT us = true

/-- The constructor of `T`'s projections of `b`. -/
def etaFab (T ctor : Name) (us : List Level) (ps : List Expr) (b : Expr) (nF : Nat) : Expr :=
  Expr.mkAppN (.const ctor us) (ps ++ etaProjs T b nF)

inductive Der (env : Env) : J → Prop
  -- reduction
  | rdRefl {e} : Der env (.rd e e)
  | rdTrans {a b c} : Der env (.rd a b) → Der env (.rd b c) → Der env (.rd a c)
  | rdFn {f f' a} : Der env (.rd f f') → Der env (.rd (.app f a) (.app f' a))
  | rdArg {s i e e'} : Der env (.rd e e') → Der env (.rd (.proj s i e) (.proj s i e'))
  | beta {A b a} : Der env (.rd (.app (.lam A b) a) (b.instantiate1 a))
  | zeta {A v b} : Der env (.rd (.letE A v b) (b.instantiate1 v))
  | delta {n us cv value hint} : env.find? n = some (.defnInfo cv value hint) → us.length = cv.levelParams.length →
      Der env (.rd (.const n us) (value.instantiateLevelParams cv.levelParams us))
  | natLit {n} : Der env (.rd (.lit (.natVal n)) (natLitToConstructor n))
  | natSucc {a w n} : natLitStored env = true → Der env (.rd a w) → rawNatLit? w = some n →
      Der env (.rd (.app (.const natSuccName []) a) (.lit (.natVal (n + 1))))
  | natOp {c a wa b wb r n₁ n₂} : c ∈ Rules.natBinOpNames → Der env (.rd a wa) → rawNatLit? wa = some n₁ → Der env (.rd b wb) → rawNatLit? wb = some n₂ →
      natOpResult c n₁ n₂ = some r → r.constsResolve env = true → Der env (.rd (.app (.app (.const c []) a) b) r)
  | proj {sn i e entry us cvC nP nF T} : env.findProj? sn i = some entry → e.getAppFn = .const entry.ctor us → i < entry.numFields →
      e.getAppArgs.length = entry.numParams + entry.numFields → us.length = entry.levelParams.length →
      env.find? entry.ctor = some (.ctorInfo cvC nP nF T) → (Expr.peelPis e.getAppArgs.length cvC.type).isSome = true →
      Der env (.rd (.proj sn i e) (e.getAppArgs.getD (entry.numParams + i) (.bvar 0)))
  | iota {e c us cv mI rP isK rules major cj usj cvj cnP cnF T rl residual c3} : e.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP isK rules) → e.getAppArgs.length = mI + 1 → us.length = cv.levelParams.length →
      Der env (.rds (e.getAppArgs.getD mI (.bvar 0)) major) → major.getAppFn = .const cj usj →
      env.find? cj = some (.ctorInfo cvj cnP cnF T) → rules.find? (fun r => r.ctor == cj) = some rl →
      major.getAppArgs.length = cnP + rl.nfields →
      CaseOk env isK T (recFireComparands rl cnP cv.levelParams us cvj.levelParams e.getAppArgs rP).1 c3 →
      (c3 = true → Level.isEquivList usj (recFireComparands rl cnP cv.levelParams us cvj.levelParams e.getAppArgs rP).1 = true) →
      (c3 = true → Der env (.cvl (major.getAppArgs.take cnP) (recFireComparands rl cnP cv.levelParams us cvj.levelParams e.getAppArgs rP).2)) →
      (Expr.peelPis (mI + 1) cv.type).isSome = true →
      (c3 = true → Der env (.certs (cvj.type.instantiateLevelParams cvj.levelParams usj) major.getAppArgs)) →
      (c3 = true → mI ≠ rP → piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) major.getAppArgs = some residual) →
      (c3 = true → mI ≠ rP → Der env (.cvl (residual.getAppArgs.drop cnP) ((e.getAppArgs.take mI).drop rP))) →
      Der env (.rd e (rl.iotaReduct cv.levelParams us rP (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP)))
  -- the major premise
  | rdsOf {a b} : Der env (.rd a b) → Der env (.rds a b)
  | rdsTrans {a b c} : Der env (.rds a b) → Der env (.rds b c) → Der env (.rds a c)
  /-- a proof, for the constructor of its proposition -/
  | rescueK {e t s w ctor us T ust ps n} : (env.find? ctor).isSome = true → Der env (.ty false e t) → Der env (.ty false t s) → Der env (.rd s (.sort w)) → LZero w →
      Der env (.rd t (Expr.mkAppN (.const T ust) ps)) → Der env (.rds e (Expr.mkAppN (.const ctor us) (ps.take n)))
  | rescueEta {e t us T ps recName cv mI rP isK rl cvj cnP cnF cvT caps tbl} : env.find? recName = some (.recInfo cv mI rP isK [rl]) →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T) → env.find? T = some (.indInfo cvT caps) → env.findTable? T = some tbl → caps.eta = true → tbl.ctor = rl.ctor →
      cvj.levelParams = cvT.levelParams → Der env (.ty false e t) → Der env (.rd t (Expr.mkAppN (.const T us) ps)) →
      ps.length = tbl.numParams → us.length = cvT.levelParams.length → Der env (.rds e (etaFab T rl.ctor us ps e tbl.numFields))
  -- conversion
  | cvRefl {a} : Der env (.cv a a)
  | cvSymm {a b} : Der env (.cv a b) → Der env (.cv b a)
  | cvRed {a a' b} : Der env (.rd a a') → Der env (.cv a' b) → Der env (.cv a b)
  | cvSort {u v} : Level.isEquiv u v = true → Der env (.cv (.sort u) (.sort v))
  | cvConst {n us vs} : Level.isEquivList us vs = true → Der env (.cv (.const n us) (.const n vs))
  | cvNatZero : Der env (.cv (.lit (.natVal 0)) (.const natZeroName []))
  | cvNatSucc {k x} : Der env (.cv (.lit (.natVal k)) x) → Der env (.cv (.lit (.natVal (k + 1))) (.app (.const natSuccName []) x))
  | cvApp {f g a b} : Der env (.cv f g) → Der env (.cv a b) → Der env (.cv (.app f a) (.app g b))
  | cvProj {s i a b} : Der env (.cv a b) → Der env (.cv (.proj s i a) (.proj s i b))
  | cvPi {i A A' b b'} : Opens i A b → Opens i A b' → Der env (.cv A A') → Der env (.cv (b.instantiate1 (.fvar i A)) (b'.instantiate1 (.fvar i A))) →
      Der env (.cv (.forallE A b) (.forallE A' b'))
  | cvOfU {a b} : Der env (.cvu a b) → Der env (.cv a b)
  | cvIrrel {a b t s w} : Der env (.ty false a t) → Der env (.ty false t s) → Der env (.rd s (.sort w)) → LZero w → Der env (.cv a b)
  | cvEta {i A b g A₂ B t} : Opens i A b → Opens i A B → Fresh i g → g.ioNeutral = true → Der env (.ty false g (.forallE A₂ B)) → Der env (.cv A A₂) →
      Der env (.cv (b.instantiate1 (.fvar i A)) (.app g (.fvar i A))) → Der env (.ty true (b.instantiate1 (.fvar i A)) t) →
      Der env (.cv t (B.instantiate1 (.fvar i A))) → Der env (.cv (.lam A b) g)
  | cvStruct {as b c us cvc cnP cnF cT T us' cvT caps tbl ps} : env.find? c = some (.ctorInfo cvc cnP cnF cT) → as.length = cnP + cnF →
      env.find? T = some (.indInfo cvT caps) → env.findTable? T = some tbl → caps.eta = true → tbl.ctor = c →
      Der env (.ty false b (Expr.mkAppN (.const T us') ps)) → ps.length = tbl.numParams → us'.length = cvT.levelParams.length →
      cvc.levelParams = cvT.levelParams → Level.isEquivList us us' = true → Der env (.cvl (as.take tbl.numParams) ps) →
      Der env (.cvl (as.drop tbl.numParams) (etaProjs T b tbl.numFields)) → Der env (.cv (Expr.mkAppN (.const c us) as) b)
  | cvuRefl {a} : Der env (.cvu a a)
  | cvuLam {i A A' b b'} : Opens i A b → Opens i A b' → Der env (.cv A A') → Der env (.cvu (b.instantiate1 (.fvar i A)) (b'.instantiate1 (.fvar i A))) →
      Der env (.cvu (.lam A b) (.lam A' b'))
  | cvuTypes {a b s t} : Der env (.ty true a s) → Der env (.ty true b t) → Der env (.cv s t) → Der env (.cv a b) → Der env (.cvu a b)
  | cvlNil : Der env (.cvl [] [])
  | cvlCons {a b as bs} : Der env (.cv a b) → Der env (.cvl as bs) → Der env (.cvl (a :: as) (b :: bs))
  -- types
  | tyRed {f e t t'} : Der env (.ty f e t) → Der env (.rd t t') → Der env (.ty f e t')
  | tyIo {f e t} : Der env (.ty f e t) → Der env (.ty false e t)
  | tySort {f u} : Der env (.ty f (.sort u) (.sort (.succ u)))
  | tyVar {f i A} : Der env (.ty f (.fvar i A) A)
  | tyConst {f n us ci} : env.find? n = some ci → us.length = ci.toConstantVal.levelParams.length →
      Der env (.ty f (.const n us) (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us))
  | tyNat {f n} : natLitStored env = true → Der env (.ty f (.lit (.natVal n)) (.const natName []))
  | tyStr {f s} : strLitStored env = true → strTableOk env = true → Der env (.ty f (.lit (.strVal s)) (.const stringName []))
  | tyBytes {f b} : byteLitStored env = true → byteTableOk env = true → Der env (.ty f (.lit (.byteArrayVal b)) (.const byteArrayName []))
  | tyPi {f i A b u v l} : Opens i A b → Der env (.ty f A (.sort u)) → Der env (.ty f (b.instantiate1 (.fvar i A)) (.sort v)) →
      (∀ φ : Name → Nat, l.eval φ = (Level.imax u v).eval φ) → Der env (.ty f (.forallE A b) (.sort l))
  | tyLam {f i A b t u} : Opens i A b → (f = true → Der env (.ty true A (.sort u))) → Der env (.ty f (b.instantiate1 (.fvar i A)) t) →
      Der env (.ty f (.lam A b) (.forallE A (t.abstract1 i)))
  | tyLet {f A v b t u} : (f = true → Der env (.ty true A (.sort u))) → (f = true → Der env (.chk v A)) → Der env (.ty f (b.instantiate1 v) t) →
      Der env (.ty f (.letE A v b) t)
  | tyApp {f g a A b} : Der env (.ty f g (.forallE A b)) → (f = true → Der env (.chk a A)) → Der env (.ty f (.app g a) (b.instantiate1 a))
  | tyProj {f sn i e us ps entry} : Der env (.ty f e (Expr.mkAppN (.const sn us) ps)) → env.findProj? sn i = some entry → ps.length = entry.numParams →
      us.length = entry.levelParams.length → Der env (.guard entry us) → Der env (.ty f (.proj sn i e) (entry.typeAt us ps e))
  /-- a λ checked against a closed type -/
  | tyChk {f A b T u} : T.hasFvar = false → T.looseBVarsBounded 0 = true → Der env (.ty true T (.sort u)) → Der env (.chk (.lam A b) T) →
      Der env (.ty f (.lam A b) T)
  | chkOf {e t A} : Der env (.ty true e t) → Der env (.cv t A) → Der env (.chk e A)
  | chkRed {e A A'} : Der env (.rd A A') → Der env (.chk e A') → Der env (.chk e A)
  | chkLam {i D D' b B u} : Opens i D' b → Opens i D' B → (D ≠ D' → Der env (.ty true D (.sort u))) → (D ≠ D' → Der env (.cv D D')) →
      Der env (.chk (b.instantiate1 (.fvar i D')) (B.instantiate1 (.fvar i D'))) → Der env (.chk (.lam D b) (.forallE D' B))
  | chkLet {T v b A u} : Der env (.ty true T (.sort u)) → Der env (.chk v T) → Der env (.chk (b.instantiate1 v) A) → Der env (.chk (.letE T v b) A)
  | certsNil {T} : Der env (.certs T [])
  | certsCons {A B a as} : Der env (.chk a A) → Der env (.certs (B.instantiate1 a) as) → Der env (.certs (.forallE A B) (a :: as))
  -- projections
  | rowsNil {C} : Der env (.rows [] C)
  | rowsCons {i A B n ns s w} : Opens i A B → (n = true → Der env (.ty false A s)) → (n = true → Der env (.rd s (.sort w))) → (n = true → LZero w) →
      Der env (.rows ns (B.instantiate1 (.fvar i A))) → Der env (.rows (n :: ns) (.forallE A B))
  | guardType {entry us cvT caps s} : env.find? entry.structName = some (.indInfo cvT caps) → formerResSort cvT.type = some s → s.isAlwaysZero = false →
      Der env (.guard entry us)
  | guardRows {entry us cvC nP nF T ns} : env.find? entry.ctor = some (.ctorInfo cvC nP nF T) →
      (∀ j, j ≤ entry.idx → (j = entry.idx ∨ structUsedLater cvC.type entry.numParams j = true) → ns[entry.numParams + j]? = some true) →
      Der env (.rows ns (cvC.type.instantiateLevelParams cvC.levelParams us)) → Der env (.guard entry us)

/-- The head of a term with a type is declared. -/
theorem Der.head {env : Env} {j : J} (h : Der env j) : ∀ {f : Bool} {e t : Expr} {n : Name} {us : List Level}, j = .ty f e t → e.getAppFn = .const n us → (env.find? n).isSome = true := by
  induction h with
  | tyRed _ _ i _ | tyIo _ i => intro f e t n us q hh; cases q; exact i rfl hh
  | tyConst h1 _ => intro f e t n us q hh; cases q; cases hh; rw [h1]; rfl
  | tyApp _ _ i _ => intro f e t n us q hh; cases q; exact i rfl (by rw [Expr.getAppFn] at hh; exact hh)
  | tySort | tyVar | tyNat | tyStr | tyBytes | tyPi | tyLam | tyLet | tyProj | tyChk => intro f e t n us q hh; cases q; exact nomatch hh
  | _ => intro f e t n us q; exact nomatch q

/-! ## The environment grows -/

theorem findTable?_mono {env env' : Env} (h : EnvLeT env env') {T : Name} {t : ProjTable} (ht : env.findTable? T = some t) : env'.findTable? T = some t := by
  rw [h.2 T (Env.findTable?_mem ht).2.2]; exact ht

theorem findProj?_mono {env env' : Env} (h : EnvLeT env env') {T : Name} {i : Nat} {t : ProjEntry} (ht : env.findProj? T i = some t) : env'.findProj? T i = some t := by
  unfold Env.findProj? at ht ⊢
  cases hf : env.findTable? T with
  | none => rw [hf] at ht; exact nomatch ht
  | some tbl => rw [hf] at ht; rw [findTable?_mono h hf]; exact ht

theorem natLitStored_mono {env env' : Env} (h : EnvLeT env env') (hs : natLitStored env = true) : natLitStored env' = true := by
  simp only [natLitStored, Bool.and_eq_true] at hs ⊢
  exact ⟨⟨h.isSome hs.1.1, h.isSome hs.1.2⟩, h.isSome hs.2⟩

theorem strTableOk_mono {env env' : Env} (h : EnvLeT env env') (hs : strTableOk env = true) : strTableOk env' = true := by
  unfold strTableOk at hs ⊢
  split at hs
  · next e he => rw [findProj?_mono h he]; exact hs
  · exact nomatch hs

theorem byteTableOk_mono {env env' : Env} (h : EnvLeT env env') (hs : byteTableOk env = true) : byteTableOk env' = true := by
  unfold byteTableOk at hs ⊢
  split at hs
  · next e he => rw [findProj?_mono h he]; exact hs
  · exact nomatch hs

theorem ctorFamily_mono {env env' : Env} (h : EnvLeT env env') {T : Name} {p} (hs : ctorFamily env.find? T = some p) : ctorFamily env'.find? T = some p := by
  unfold ctorFamily at hs ⊢
  split at hs
  · next cv caps he => rw [h.1 _ _ he]; exact hs
  · exact nomatch hs

theorem CaseOk.mono {env env' : Env} (h : EnvLeT env env') {isK T us c3} (hs : CaseOk env isK T us c3) : CaseOk env' isK T us c3 := by
  rcases hs with hs | hs | ⟨cvT, caps, h1, h2, h3⟩
  · exact .inl hs
  · refine .inr (.inl ?_)
    unfold iotaNoCert at hs ⊢
    cases isK with
    | true => rfl
    | false =>
      simp only [Bool.false_or] at hs ⊢
      split at hs
      · next cvT caps he => rw [ctorFamily_mono h he]; exact hs
      · exact nomatch hs
  · exact .inr (.inr ⟨cvT, caps, ctorFamily_mono h h1, h2, h3⟩)

/-- **What is known stays known.** -/
theorem Der.mono {env env' : Env} (h : EnvLeT env env') {j : J} (hj : Der env j) : Der env' j := by
  induction hj with
  | rdRefl => exact .rdRefl
  | rdTrans _ _ i1 i2 => exact .rdTrans i1 i2
  | rdFn _ i => exact .rdFn i
  | rdArg _ i => exact .rdArg i
  | beta => exact .beta
  | zeta => exact .zeta
  | delta h1 h2 => exact .delta (h.1 _ _ h1) h2
  | natLit => exact .natLit
  | natSucc h1 _ h2 i => exact .natSucc (natLitStored_mono h h1) i h2
  | natOp h1 _ h2 _ h3 h4 h5 i1 i2 => exact .natOp h1 i1 h2 i2 h3 h4 (Expr.constsResolve_of_find (fun _ => h.isSome) h5)
  | proj h1 h2 h3 h4 h5 h6 h7 => exact .proj (findProj?_mono h h1) h2 h3 h4 h5 (h.1 _ _ h6) h7
  | iota h1 h2 h3 h4 _ h5 h6 h7 h8 h9 h10 _ h11 _ h12 _ i1 i2 i3 i4 =>
    exact .iota h1 (h.1 _ _ h2) h3 h4 i1 h5 (h.1 _ _ h6) h7 h8 (h9.mono h) h10 i2 h11 i3 h12 i4
  | rdsOf _ i => exact .rdsOf i
  | rdsTrans _ _ i1 i2 => exact .rdsTrans i1 i2
  | rescueK h0 _ _ _ h1 _ i1 i2 i3 i4 => exact .rescueK (h.isSome h0) i1 i2 i3 h1 i4
  | rescueEta h1 h2 h3 h4 h5 h6 h7 _ _ h8 h9 i1 i2 => exact .rescueEta (h.1 _ _ h1) (h.1 _ _ h2) (h.1 _ _ h3) (findTable?_mono h h4) h5 h6 h7 i1 i2 h8 h9
  | cvRefl => exact .cvRefl
  | cvSymm _ i => exact .cvSymm i
  | cvRed _ _ i1 i2 => exact .cvRed i1 i2
  | cvSort h1 => exact .cvSort h1
  | cvConst h1 => exact .cvConst h1
  | cvNatZero => exact .cvNatZero
  | cvNatSucc _ i => exact .cvNatSucc i
  | cvApp _ _ i1 i2 => exact .cvApp i1 i2
  | cvProj _ i => exact .cvProj i
  | cvPi o1 o2 _ _ i1 i2 => exact .cvPi o1 o2 i1 i2
  | cvOfU _ i => exact .cvOfU i
  | cvIrrel _ _ _ h1 i1 i2 i3 => exact .cvIrrel i1 i2 i3 h1
  | cvEta o1 o2 h1 h2 _ _ _ _ _ i1 i2 i3 i4 i5 => exact .cvEta o1 o2 h1 h2 i1 i2 i3 i4 i5
  | cvStruct h1 h2 h3 h4 h5 h6 _ h7 h8 h9 h10 _ _ i1 i2 i3 =>
    exact .cvStruct (h.1 _ _ h1) h2 (h.1 _ _ h3) (findTable?_mono h h4) h5 h6 i1 h7 h8 h9 h10 i2 i3
  | cvuRefl => exact .cvuRefl
  | cvuLam o1 o2 _ _ i1 i2 => exact .cvuLam o1 o2 i1 i2
  | cvuTypes _ _ _ _ i1 i2 i3 i4 => exact .cvuTypes i1 i2 i3 i4
  | cvlNil => exact .cvlNil
  | cvlCons _ _ i1 i2 => exact .cvlCons i1 i2
  | tyRed _ _ i1 i2 => exact .tyRed i1 i2
  | tyIo _ i => exact .tyIo i
  | tySort => exact .tySort
  | tyVar => exact .tyVar
  | tyConst h1 h2 => exact .tyConst (h.1 _ _ h1) h2
  | tyNat h1 => exact .tyNat (natLitStored_mono h h1)
  | tyStr h1 h2 => exact .tyStr (strLitStored_of_find (fun _ => h.isSome) h1) (strTableOk_mono h h2)
  | tyBytes h1 h2 => exact .tyBytes (byteLitStored_of_find (fun _ => h.isSome) h1) (byteTableOk_mono h h2)
  | tyPi o _ _ h1 i1 i2 => exact .tyPi o i1 i2 h1
  | tyLam o _ _ i1 i2 => exact .tyLam o i1 i2
  | tyLet _ _ _ i1 i2 i3 => exact .tyLet i1 i2 i3
  | tyApp _ _ i1 i2 => exact .tyApp i1 i2
  | tyProj _ h1 h2 h3 _ i1 i2 => exact .tyProj i1 (findProj?_mono h h1) h2 h3 i2
  | tyChk h1 h2 _ _ i1 i2 => exact .tyChk h1 h2 i1 i2
  | chkOf _ _ i1 i2 => exact .chkOf i1 i2
  | chkRed _ _ i1 i2 => exact .chkRed i1 i2
  | chkLam o1 o2 _ _ _ i1 i2 i3 => exact .chkLam o1 o2 i1 i2 i3
  | chkLet _ _ _ i1 i2 i3 => exact .chkLet i1 i2 i3
  | certsNil => exact .certsNil
  | certsCons _ _ i1 i2 => exact .certsCons i1 i2
  | rowsNil => exact .rowsNil
  | rowsCons o _ _ h1 _ i1 i2 i3 => exact .rowsCons o i1 i2 h1 i3
  | guardType h1 h2 h3 => exact .guardType (h.1 _ _ h1) h2 h3
  | guardRows h1 h2 _ i => exact .guardRows (h.1 _ _ h1) h2 i

/-! ## What the facts mean -/

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- The meaning of a fact in a model, at a valuation of the levels. -/
def JSem (m : EnvModel V env) (φ : Name → Nat) : J → Prop
  | .rd a b => Rd m.M φ a b
  | .rds a b => ∀ d, RedSem m.M φ d a b
  | .cv a b => Cv m.M φ a b
  | .cvu a b => CvU m.M φ a b
  | .cvl as bs => ∀ d, DefEqListSem m.M φ d as bs
  | .ty f e t => TyG m.M φ f e t
  | .chk e A => Chk m.M φ e A
  | .certs T args => ∀ d, CertsFSem m.M φ d T args
  | .rows ns C => Rows m.M φ ns C
  | .guard entry us => ProjGuardSem env m.M φ entry us

theorem not_rig_of_head {e : Expr} {c : Name} {us : List Level} (h : e.getAppFn = .const c us) : ¬ Rig e := by
  intro hr
  cases e <;> simp_all [Rig, Expr.getAppFn]

/-- A proof is the point. -/
theorem Ty.proof {M : Name → List Nat → V} {φ : Name → Nat} {e t s : Expr} {w : Level} (h : Ty M φ e t) (ht : Ty M φ t s) (hs : Rd M φ s (.sort w)) (h0 : w.eval φ = 0)
    {d : Nat} (hf : Sem.Frame d e) {σ : Nat → V} (hσ : FvarsOk M φ σ e) (hw : WellDenoted M φ σ ρ₀ e) : Sem.eval M φ σ ρ₀ e = pt := by
  obtain ⟨hft, hsub, hrow⟩ := h.io d hf
  exact ht.pp w hs h0 d hft σ _ (hσ.of_subset hsub) (hrow σ hσ hw).1

theorem rescueK_sem {M : Name → List Nat → V} {φ : Name → Nat} {e t s : Expr} {w : Level} {ctor T : Name} {us ust : List Level} {ps : List Expr} {n : Nat}
    (h : Ty M φ e t) (ht : Ty M φ t s) (hs : Rd M φ s (.sort w)) (h0 : w.eval φ = 0) (hr : Rd M φ t (Expr.mkAppN (.const T ust) ps)) (d : Nat) :
    RedSem M φ d e (Expr.mkAppN (.const ctor us) (ps.take n)) := by
  intro hf
  obtain ⟨hft, hsub, -⟩ := h.io d hf
  obtain ⟨hft', hsub'⟩ := hr.leaves hft
  obtain ⟨h1, h2⟩ := frame_fab (major := e) ctor us (xs := ps.take n) fun x hx => by
    obtain ⟨h3, h4⟩ := Frame.spine hft' x (by rw [getAppArgs_const_spine]; exact List.mem_of_mem_take hx)
    exact ⟨h3, LeavesSub.trans h4 (LeavesSub.trans hsub' hsub)⟩
  exact ⟨h1, h2, fun σ hσ hw hne => absurd (h.proof ht hs h0 hf hσ hw) hne⟩

/-- **The rules are sound.** -/
theorem Der.sound (m : EnvModel V env) {φ : Name → Nat} (hin : RulesInputs m φ) {j : J} (hj : Der env j) : JSem m φ j := by
  induction hj with
  | rdRefl => exact Rd.refl
  | rdTrans _ _ i1 i2 => exact Rd.trans i1 i2
  | rdFn _ i => exact Rd.of (fun d => Red.appFn_sound (i.sem d)) (fun h => h)
  | rdArg _ i => exact Rd.of (fun d => Red.projArg_sound (i.sem d)) (fun h => h)
  | beta => exact Rd.of (fun d => Red.beta_sound) (fun h => h)
  | zeta => exact Rd.of (fun d => Red.zeta_sound) (fun h => h)
  | delta h1 h2 => exact Rd.of (fun d => Red.delta_sound m (by simp [unfoldDefinition, Expr.getAppFn, Expr.getAppArgs, h1, h2, Expr.mkAppN])) (fun h => h)
  | natLit => exact Rd.of (fun d => Red.natLit_soundU.cond) (fun h => h)
  | natSucc h1 _ h2 i => exact Rd.of (fun d => Red.natSucc_sound m hin h1 (i.sem d) h2) (fun h => h)
  | natOp h1 _ h2 _ h3 h4 _ i1 i2 => exact Rd.of (fun d => Red.natOp_sound m hin h1 (i1.sem d) h2 (i2.sem d) h3 h4) (fun h => h)
  | proj h1 h2 h3 h4 h5 h6 h7 =>
    exact Rd.of (fun d => Red.proj_sound m h1 h2 h3 h4 h5 h6 (teleArity_sound (Rules.peelPis_isSome_instantiateLevelParams _ _ _ h7))) (fun h => h)
  | @iota e c us cv mI rP isK rules major cj usj cvj cnP cnF T rl residual c3 h1 h2 h3 h4 _ h5 h6 h7 h8 h9 h10 _ h11 _ h12 _ i1 i2 i3 i4 =>
    refine Rd.of (fun d => Red.iota_sound m h1 h2 h3 h4 (i1 d) h5 h6 h7 h8 (c3 := c3) ?_ h10 (fun h => i2 h d)
      (teleArity_sound (Rules.peelPis_isSome_instantiateLevelParams _ _ _ (by rw [h3]; exact h11))) (fun h => i3 h d) h12 (fun h h' => i4 h h' d) (m.ctor_arity _ _ _ _ _ h6)) (not_rig_of_head h1)
    have hh := (m.wf.ctorHead h6).choose_spec
    rcases h9 with rfl | h9 | ⟨cvT, caps, h13, h14, h15⟩
    · exact iotaCase_sound m hin hh .three
    · cases c3 with
      | true => exact iotaCase_sound m hin hh .three
      | false => exact iotaNoCert_sem m hh h9
    · cases c3 with
      | true => exact iotaCase_sound m hin hh .three
      | false =>
        cases isK with
        | true => exact iotaCase_sound m hin hh .k
        | false => exact iotaCase_sound m hin hh (.never h13 h14 h15)
  | rdsOf _ i => exact i.sem
  | rdsTrans _ _ i1 i2 => exact fun d => Red.trans_sound (i1 d) (i2 d)
  | rescueK _ _ _ _ h1 _ i1 i2 i3 i4 => exact rescueK_sem i1.ty i2.ty i3 (h1 φ) i4
  | @rescueEta e t us T ps recName cv mI rP isK rl cvj cnP cnF cvT caps tbl h1 h2 h3 h4 h5 h6 h7 _ _ h8 h9 i1 i2 =>
    intro d hf
    have hio := (i1.ty.io.red i2) d
    obtain ⟨hft, hsub, -⟩ := hio hf
    have hga : (Expr.mkAppN (.const T us) ps).getAppArgs = ps := getAppArgs_const_spine _ _ _
    obtain ⟨h10, h11⟩ := frame_fab (major := e) tbl.ctor us (xs := etaFabArgsE T ps e tbl.numFields) fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨h3, h4⟩ := Frame.spine hft x (by rw [hga]; exact hx)
        exact ⟨h3, LeavesSub.trans h4 hsub⟩
      · simp only [etaProjs, List.mem_map] at hx
        obtain ⟨j, -, rfl⟩ := hx
        exact frame_proj hf T j
    have := Red.rescueEta_sound m (d := d) (major := e) (tm := Expr.mkAppN (.const T us) ps) (tmaj := Expr.mkAppN (.const T us) ps)
      (tbl := tbl) (fab := Expr.mkAppN (.const tbl.ctor us) (etaFabArgsE T ps e tbl.numFields)) h1 h2 h3 (by rw [h4]; simp [etaRescueTable?, h5, h6, h7])
      hio Red.refl_sound .refl (getAppFn_const_spine _ _ _) (by rw [hga]; exact h8) h9 (by rw [hga]) (Expr.WScoped.to_wscopedB h10.1) h10.2.1
      (by simpa [List.all_eq_true] using fun a b h => h11 (a, b) h) hf
    rw [h6] at this
    exact this
  | cvRefl => exact Cv.refl
  | cvSymm _ i => exact Cv.symm i
  | cvRed _ _ i1 i2 => exact Cv.redL i1 i2
  | cvSort h1 => exact fun d => DefEq.sort_sound h1
  | cvConst h1 => exact fun d => DefEq.const_sound h1
  | cvNatZero => exact fun d => DefEq.natZero_sound
  | cvNatSucc _ i => exact Cv.succ i
  | cvApp _ _ i1 i2 => exact Cv.app i1 i2
  | cvProj _ i => exact Cv.proj i
  | cvPi o1 o2 _ _ i1 i2 => exact Cv.pi o1 o2 i1 i2
  | cvOfU _ i => exact CvU.cond i
  | cvIrrel _ _ _ h1 i1 i2 i3 => exact Cv.irrel i1.ty i2.ty i3 (h1 φ) _
  | cvEta o1 o2 h1 h2 _ _ _ _ _ i1 i2 i3 i4 i5 => exact Cv.eta o1 o2 h1 h2 i1.ty.io i2 i3 (i4.full rfl) i5
  | @cvStruct as b c us cvc cnP cnF cT T us' cvT caps tbl ps h1 h2 h3 h4 h5 h6 _ h7 h8 h9 h10 _ _ i1 i2 i3 =>
    intro d
    have hga : (Expr.mkAppN (.const c us) as).getAppArgs = as := getAppArgs_const_spine _ _ _
    have hgw : (Expr.mkAppN (.const T us') ps).getAppArgs = ps := getAppArgs_const_spine _ _ _
    exact DefEq.structEta_sound m (i1.ty.io d) Red.refl_sound .refl (getAppFn_const_spine _ _ _) h1 (by rw [hga]; exact h2) (getAppFn_const_spine _ _ _) h3 h4 h5 h6
      (by rw [hgw]; exact h7) h8 h9 h10 (by rw [hga, hgw]; exact i2 d) (by rw [hga]; exact i3 d)
  | cvuRefl => exact CvU.refl
  | cvuLam o1 o2 _ _ i1 i2 => exact CvU.lam o1 o2 i1 i2
  | cvuTypes _ _ _ _ i1 i2 i3 i4 => exact CvU.of_types (i1.full rfl) (i2.full rfl) i3 i4
  | cvlNil => exact fun d => DefEqList.nil_sound
  | cvlCons _ _ i1 i2 => exact fun d => DefEqList.cons_sound (i1 d) (i2 d)
  | tyRed _ _ i1 i2 => exact TyG.red i1 i2
  | tyIo _ i => exact TyG.io i
  | tySort => exact TyG.ofFull (fun d => Infer.sort_sound) (fun _ _ h => nomatch h)
  | tyVar => exact TyG.ofFull (fun d hf => Infer.fvar_sound (by have := hf.1; simp only [Expr.WScoped] at this; exact this.1) hf) (fun _ _ h => nomatch h)
  | tyConst h1 h2 => exact TyG.ofFull (fun d => Infer.const_sound m h1 h2) (fun _ _ h => nomatch h)
  | tyNat h1 => exact TyG.ofFull (fun d => Infer.natLit_sound m (hin.natLitSupported h1)) (fun _ _ h => nomatch h)
  | tyStr h1 h2 => exact TyG.ofFull (fun d => Infer.strLit_sound m (hin.strLitSupported h1) (m.laws.str_law h2).2.1 (m.laws.str_law h2).2.2) (fun _ _ h => nomatch h)
  | tyBytes h1 _ => exact TyG.ofFull (fun d => Infer.byteLit_sound m (hin.byteLitSupported h1)) (fun _ _ h => nomatch h)
  | tyPi o _ _ h1 i1 i2 => exact TyG.pi o i1 i2 (h1 φ)
  | tyLam o _ _ i1 i2 => exact TyG.lam o (fun h => (i1 h).full rfl) i2
  | tyLet _ _ _ i1 i2 i3 => exact TyG.letE (fun h => (i1 h).full rfl) i2 i3
  | tyApp _ _ i1 i2 => exact TyG.appC i1 i2
  | @tyProj f sn i e us ps entry _ h1 h2 h3 _ i1 i2 =>
    have hgw : (Expr.mkAppN (.const sn us) ps).getAppArgs = ps := getAppArgs_const_spine _ _ _
    refine TyG.of (fun d => ?_) (fun _ _ h => nomatch h)
    have := Infer.proj_soundG (g := if f then .full else .io) m (d := d) (pe := e) (tpe := Expr.mkAppN (.const sn us) ps) ?_ Red.refl_sound (fun _ => .refl) (getAppFn_const_spine _ _ _)
      h1 (by rw [hgw]; exact h2) h3 i2
    · rw [hgw] at this; exact this
    · cases f
      · exact i1.ty.io d
      · exact i1.full rfl d
  | tyChk h1 h2 _ _ i1 i2 => exact TyG.ofChk (fun _ _ h => nomatch h) h1 h2 (i1.full rfl) i2
  | chkOf _ _ i1 i2 => exact Chk.of (i1.full rfl) i2
  | chkRed _ _ i1 i2 => exact Chk.redTy i1 i2
  | @chkLam i D D' b B u o1 o2 _ _ _ i1 i2 i3 =>
    refine Chk.lam o1 o2 ?_ i3
    by_cases h : D = D'
    · exact .inl h
    · exact .inr ⟨u, (i1 h).full rfl, i2 h⟩
  | chkLet _ _ _ i1 i2 i3 => exact Chk.letE (i1.full rfl) i2 i3
  | certsNil => exact fun d => CertsF.nil_sound
  | certsCons _ _ i1 i2 => exact Certs.cons i1 i2
  | rowsNil => exact Rows.nil
  | rowsCons o _ _ h1 _ i1 i2 i3 => exact Rows.cons o (fun h => ⟨_, (i1 h).ty.io.red (i2 h), h1 h φ⟩) i3
  | guardType h1 h2 h3 => exact fun _ _ _ _ _ _ _ => .inl ⟨_, _, _, h1, h2, h3⟩
  | @guardRows entry us cvC nP nF T ns h1 h2 _ i =>
    intro cvC' nP' nF' T' h3 hus _
    rw [h1] at h3
    obtain ⟨rfl, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj h3)
    refine .inr (.inl fun _ j hj hu zs hfit => ?_)
    obtain ⟨hcl, hbd⟩ := storedType_closed m.wf h1 us
    simp only [ConstantInfo.toConstantVal] at hcl hbd
    obtain ⟨hf, -, hσ⟩ := frame_closed (d := 0) (M := m.M) (φ := φ) (σ := σ₀) hcl hbd
    have hwC := (m.const_at h1 hus φ σ₀ ρ₀).1
    simp only [ConstantInfo.toConstantVal] at hwC
    exact i.2 0 hf σ₀ hσ hwC.1 _ (h2 j hj hu) zs hfit

end NM.Sh

#print axioms NM.Sh.Der.sound
