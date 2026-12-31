import ConRon.Bridge.Checker.Arms
import ConRon.Bridge.Checker.Fold
import ConRon.Bridge.Checker.Pool
import ConRon.Bridge.Checker.Index
import ConRon.Bridge.Checker.Basis
import ConRon.Bridge.Frontend.Rel
import ConRon.Bridge.Inductives.Decl
import ConLeche.Semantics.DeclWF
import ConPanqueque.Bridge.IndTail

/-! # The sequential fold, bridged to con-leche

con-ron bridges its *pooled* check phase to con-leche's `checkDeclsPure`
(`ConRon.Arena.pooledAccepts_bridge`); the Pancake port refines the twin's *sequential*
`ConRon.Arena.checkDeclsPure` (`T/Decl/Start.lean`'s `checkDeclsPure_spec`).  This file closes that gap
for streams of value records (definitions, theorems, opaques), the kinds the port checks:

* each value arm of con-ron's per-declaration bridge, re-proved with one more output: the
  index the arm returns answers the pushed environment (`StepOK`), which con-ron's `DeclKindOut`
  drops because the pooled route reads every record's environment off a prebuilt index;
* the step (the flush, fresh memos, `checkDecl`) carrying a cache-free invariant
  `SeqOK` from one environment to the next;
* the fold, by induction on the stream with con-ron's `PrefixOK`, ending in
  `seq_bridge`: an accepting twin `checkDeclsPure .verified` run is an accepting con-leche
  `checkDeclsPure` run on the denoted stream.
-/

open ConLeche ConRon.Arena ConRon.Bridge

namespace ConPanqueque.Bridge

set_option autoImplicit false

/-- A value record: the kinds whose check the port carries out. -/
def IsValueDecl : IDeclaration → Prop
  | .defnDecl .. => True
  | .thmDecl .. => True
  | .opaqueDecl .. => True
  | _ => False

/-- The standard axioms' names. -/
def IsStdAxName (n : ConLeche.Name) : Prop :=
  n = ConLeche.propextName ∨ n = ConLeche.choiceName ∨ n = ConLeche.trustCompilerName ∨
    n = ConLeche.ofReduceNatName ∨ n = ConLeche.ofReduceBoolName

/-- A record the port checks: a value record, or the `sorryAx` axiom record (its name denoting
`sorryAx`), which con-leche skips. -/
def IsChecked (ns : NStore) : IDeclaration → Prop
  | .axiomDecl cv => denoteN ns cv.name = some ConLeche.sorryAxName ∨ denoteN ns cv.name = some ConLeche.quotSoundName ∨
      ∃ n, denoteN ns cv.name = some n ∧ IsStdAxName n
  | .quotDecl _ _ => True
  | .indDecl _ _ => True
  | d => IsValueDecl d

theorem isChecked_of_value {ns : NStore} {pd : IDeclaration} (h : IsValueDecl pd) : IsChecked ns pd := by
  cases pd <;> first | exact h | exact h.elim

/-- The pin slots naming the axiom records the front end accepts: `sorryAx`, `Quot.sound`, and the standard
and compiler-trust axioms. -/
def axPinSlots : List Nat :=
  [PIN_SORRY_AX, PIN_QUOT_SOUND, PIN_PROPEXT, PIN_CHOICE, PIN_TRUST_COMPILER, PIN_OF_REDUCE_NAT, PIN_OF_REDUCE_BOOL]

/-- The standard axioms' pin slots. -/
def stdPinSlots : List Nat := [PIN_PROPEXT, PIN_CHOICE, PIN_TRUST_COMPILER, PIN_OF_REDUCE_NAT, PIN_OF_REDUCE_BOOL]

/-- A name handle one of the accepted axioms' pins. -/
def AxPinName (P : Pins) (n : NIdx) : Prop := ∃ i ∈ axPinSlots, P.names[i]? = some n

/-- What the front end hands the fold: a value record, a quotient or inductive record, or an axiom record named by
an accepted axiom's pin. -/
def IsFrontDecl (P : Pins) : IDeclaration → Prop
  | .axiomDecl cv => AxPinName P cv.name
  | .quotDecl _ _ => True
  | .indDecl _ _ => True
  | d => IsValueDecl d

theorem axPin_cases {P : Pins} {n : NIdx} (h : AxPinName P n) :
    (P.names[PIN_SORRY_AX]? = some n ∨ P.names[PIN_QUOT_SOUND]? = some n) ∨
      ∃ i ∈ stdPinSlots, P.names[i]? = some n := by
  obtain ⟨i, hi, h0⟩ := h
  simp only [axPinSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl h0)
  · exact Or.inl (Or.inr h0)
  all_goals exact Or.inr ⟨_, by simp [stdPinSlots], h0⟩

theorem denoteNL_getElem? {st : EStore} : ∀ (xs : List NIdx) (ns : List ConLeche.Name), denoteNL st xs ns →
    ∀ (i : Nat) (x : NIdx) (y : ConLeche.Name), xs[i]? = some x → ns[i]? = some y → denoteN st.ns x = some y
  | [], _, _, i, x, y, hx, _ => by simp at hx
  | _ :: _, [], h, _, _, _, _, _ => h.elim
  | x0 :: xs, n0 :: ns, h, 0, x, y, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy; subst hx hy; exact h.1
  | x0 :: xs, n0 :: ns, h, i + 1, x, y, hx, hy => by
    simp only [List.getElem?_cons_succ] at hx hy; exact denoteNL_getElem? xs ns h.2 i x y hx hy

theorem isChecked_of_front {s : AState} (hp : PinsOK s) {pd : IDeclaration} (h : IsFrontDecl s.pins pd) :
    IsChecked s.store.ns pd := by
  cases pd with
  | axiomDecl cv =>
    obtain ⟨i, hi, h0⟩ := (h : AxPinName s.pins cv.name)
    have h' : s.pins.names.toList[i]? = some cv.name := by simpa using h0
    simp only [axPinSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (denoteNL_getElem? _ _ hp.names _ cv.name ConLeche.sorryAxName h' (by decide))
    · exact Or.inr (Or.inl (denoteNL_getElem? _ _ hp.names _ cv.name ConLeche.quotSoundName h' (by decide)))
    · exact Or.inr (Or.inr ⟨_, denoteNL_getElem? _ _ hp.names _ cv.name ConLeche.propextName h' (by decide),
        Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨_, denoteNL_getElem? _ _ hp.names _ cv.name ConLeche.choiceName h' (by decide),
        Or.inr (Or.inl rfl)⟩)
    · exact Or.inr (Or.inr ⟨_, denoteNL_getElem? _ _ hp.names _ cv.name ConLeche.trustCompilerName h' (by decide),
        Or.inr (Or.inr (Or.inl rfl))⟩)
    · exact Or.inr (Or.inr ⟨_, denoteNL_getElem? _ _ hp.names _ cv.name ConLeche.ofReduceNatName h' (by decide),
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
    · exact Or.inr (Or.inr ⟨_, denoteNL_getElem? _ _ hp.names _ cv.name ConLeche.ofReduceBoolName h' (by decide),
        Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)
  | indDecl _ _ => trivial
  | _ => exact h

/-- An axiom record named by the `sorryAx` or the `Quot.sound` pin: its name denotes that pin's. -/
theorem front_axiom_names {s : AState} (hp : PinsOK s) {cv : IConstantVal}
    (h : s.pins.names[PIN_SORRY_AX]? = some cv.name ∨ s.pins.names[PIN_QUOT_SOUND]? = some cv.name) :
    denoteN s.store.ns cv.name = some ConLeche.sorryAxName ∨ denoteN s.store.ns cv.name = some ConLeche.quotSoundName := by
  rcases h with h0 | h0
  · have h' : s.pins.names.toList[PIN_SORRY_AX]? = some cv.name := by simpa using h0
    exact Or.inl (denoteNL_getElem? _ _ hp.names PIN_SORRY_AX cv.name ConLeche.sorryAxName h' (by decide))
  · have h' : s.pins.names.toList[PIN_QUOT_SOUND]? = some cv.name := by simpa using h0
    exact Or.inr (denoteNL_getElem? _ _ hp.names PIN_QUOT_SOUND cv.name ConLeche.quotSoundName h' (by decide))

theorem isChecked_ext {a b : EStore} (hx : Ext a b) {pd : IDeclaration} (h : IsChecked a.ns pd) :
    IsChecked b.ns pd := by
  cases pd with
  | axiomDecl cv =>
    exact h.imp (fun h => denoteN_ext h hx) (fun h => h.imp (fun h => denoteN_ext h hx)
      (fun ⟨n, hn, hs⟩ => ⟨n, denoteN_ext hn hx, hs⟩))
  | _ => exact h

/-- What a value arm hands the next record: con-ron's per-arm output, the returned index
answering the pushed environment, and the index's table list unchanged. -/
structure KindOut (pinsP : List NatOpPinSet) (env : Env) (d : Declaration) (fe fe' : IFEnv)
    (s s' : AState) : Prop where
  out : DeclKindOut pinsP env d fe' s s'
  step : StepOK (env.pushDelta (declConstants d) (declTables d)) fe' s'
  tbls : (∀ t ∈ fe.env.tables, IProjTableOK t) → ∀ t ∈ fe'.env.tables, IProjTableOK t

theorem tbls_of_eq {fe fe' : IFEnv} (e : fe'.env.tables = fe.env.tables) :
    (∀ t ∈ fe.env.tables, IProjTableOK t) → ∀ t ∈ fe'.env.tables, IProjTableOK t :=
  fun h t ht => h t (e ▸ ht)

theorem pushDelta_one (env : Env) (c : ConstantInfo) :
    env.pushDelta [c] [] = ⟨c :: env.consts, env.tables⟩ := rfl

/-- The theorem arm. -/
theorem kind_thm
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {value : EIdx}
    {c : ConstantVal} {x : Expr}
    (hk : CoreSpec ConRon.Arena.checkFuel)
    (hok : FoldOK env fe s)
    (hcv : Frontend.denoteCV s.store cv = some c)
    (hv : denoteE s.store value = some x)
    (hrun : ConRon.Arena.checkDeclKind .verified pins fe (.thmDecl cv value) s = .ok (fe', s')) :
    KindOut pinsP env (.thmDecl c x) fe fe' s s' := by
  have hout := checkDeclKind_bridge_thm (pinsP := pinsP) hk hok hcv hv hrun
  simp only [ConRon.Arena.checkDeclKind] at hrun
  obtain ⟨_, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hpure1⟩ := checkConstantVal_bridge_of_fold hk hok hcv g1
  have hcA : Frontend.denoteCV s1.store cv = some c := denoteCV_ext hcv hstep1.ext
  have hok1 : FoldOK env fe s1 := hok.ofCore hstep1
  have hv1 : denoteE s1.store value = some x := denote_ext hv hstep1.ext
  obtain ⟨ci, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hstep2, rfl, hci2, hcw2, hsh2, -⟩ :=
    checkThmVal_bridge hk hok1 hcA (checkConstantVal_typeWF hpure1) hv1 g2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
  have hok2 : FoldOK env fe _ := hok1.ofCore hstep2
  exact ⟨hout, hok2.toStepOK.push hok2.check.state hci2 hsh2 hcw2, tbls_of_eq (by simp)⟩

/-- The opaque arm, with the compiler-trust `reduce*` gate. -/
theorem kind_opaque
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {value : EIdx}
    {c : ConstantVal} {x : Expr}
    (hk : CoreSpec ConRon.Arena.checkFuel)
    (hok : FoldOK env fe s)
    (hcv : Frontend.denoteCV s.store cv = some c)
    (hv : denoteE s.store value = some x)
    (hrun : ConRon.Arena.checkDeclKind .verified pins fe (.opaqueDecl cv value) s = .ok (fe', s')) :
    KindOut pinsP env (.opaqueDecl c x) fe fe' s s' := by
  have hout := checkDeclKind_bridge_opaque (pinsP := pinsP) hk hok hcv hv hrun
  simp only [ConRon.Arena.checkDeclKind] at hrun
  obtain ⟨_, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hpure1⟩ := checkConstantVal_bridge_of_fold hk hok hcv g1
  have hcA : Frontend.denoteCV s1.store cv = some c := denoteCV_ext hcv hstep1.ext
  have hok1 : FoldOK env fe s1 := hok.ofCore hstep1
  have hv1 : denoteE s1.store value = some x := denote_ext hv hstep1.ext
  obtain ⟨ci, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hstep2, rfl, hci2, hcw2, hsh2, hpure2⟩ :=
    checkOpaqueVal_bridge hk hok1 hcA (checkConstantVal_typeWF hpure1) hv1 g2
  have hx2 : Ext s1.store s2.store := hstep2.ext
  have hok2 : FoldOK env fe s2 := hok1.ofCore hstep2
  have hnm2 : denoteN s2.store.ns cv.name = some c.name :=
    denoteN_ext (denoteCV_inv hcA).1 hx2
  have hv2 : denoteE s2.store value = some x := denote_ext hv1 hx2
  obtain ⟨ns, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨rfl, hns⟩ := reduceOpNames_run hok2.check.pins g3
  rcases AM.ite_ok r3 with ⟨hyes, hgood⟩ | ⟨hno, hgood⟩
  · obtain ⟨fe4, s4, g4, r4⟩ := AM.bind_ok hgood
    have hok2' : StepOK ⟨.axiomInfo c :: env.consts, env.tables⟩ (fe.push (.axiomInfo cv)) s3 :=
      hok2.toStepOK.push hok2.check.state hci2 hsh2 hcw2
    obtain ⟨hstep4, hsv4, -⟩ :=
      checkReducePin_bridge hk hok2.check hok2.envWF hok2' rfl hnm2 hv2
        (ConLeche.Expr.WScoped.of_not_hasFvar (checkOpaqueVal_noFvar hpure2)) g4
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r4
    have hok4 : FoldOK env fe4 _ := (hok2.ofCore hstep4).sameView hsv4
    have hci4 := denoteCI_ext hci2 hstep4.ext
    exact ⟨hout, hok4.toStepOK.push hok4.check.state hci4 hsh2 hcw2,
      tbls_of_eq (by simp [hsv4.env])⟩
  · replace hgood := AM.pure_bind_ok hgood
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hgood
    exact ⟨hout, hok2.toStepOK.push hok2.check.state hci2 hsh2 hcw2, tbls_of_eq (by simp)⟩

/-- The definition arm, with the structural-`Nat` and `Nat.div`/`Nat.mod` gates. -/
theorem kind_defn
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {value : EIdx}
    {hint : ReducibilityHint} {c : ConstantVal} {x : Expr}
    (hk : CoreSpec ConRon.Arena.checkFuel)
    (hok : FoldOK env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hcv : Frontend.denoteCV s.store cv = some c)
    (hv : denoteE s.store value = some x)
    (hrun : ConRon.Arena.checkDeclKind .verified pins fe (.defnDecl cv value hint) s = .ok (fe', s')) :
    KindOut pinsP env (.defnDecl c x hint) fe fe' s s' := by
  have hout := checkDeclKind_bridge_defn hk hok hpins hcv hv hrun
  simp only [ConRon.Arena.checkDeclKind] at hrun
  obtain ⟨_, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hpure1⟩ := checkConstantVal_bridge_of_fold hk hok hcv g1
  have hcA : Frontend.denoteCV s1.store cv = some c := denoteCV_ext hcv hstep1.ext
  have hok1 : FoldOK env fe s1 := hok.ofCore hstep1
  have hv1 : denoteE s1.store value = some x := denote_ext hv hstep1.ext
  obtain ⟨ci, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hstep2, rfl, hci2, hcw2, hsh2, hpure2⟩ :=
    checkDefnVal_bridge hk hok1 hcA (checkConstantVal_typeWF hpure1) hv1 g2
  have hok2 : FoldOK env fe s2 := hok1.ofCore hstep2
  have hnm2 : denoteN s2.store.ns cv.name = some c.name :=
    denoteN_ext (denoteCV_inv hcA).1 hstep2.ext
  obtain ⟨ns, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨e3, -⟩ := natOpNames_run hok2.check.pins g3
  rw [e3] at r3
  have hx2 : Ext s.store s2.store := hstep1.ext.trans hstep2.ext
  have at_ : ∀ {fe₄ : IFEnv} {s₄ : AState}, FoldOK env fe₄ s₄ → Ext s2.store s₄.store →
      denoteN s₄.store.ns cv.name = some c.name ∧
      StepOK ⟨.defnInfo c x hint :: env.consts, env.tables⟩
        (fe₄.push (.defnInfo cv value hint)) s₄ ∧ PinsDenote s₄.store pins pinsP := by
    intro fe₄ s₄ hok₄ hx₄
    exact ⟨denoteN_ext hnm2 hx₄,
      hok₄.toStepOK.push hok₄.check.state (denoteCI_ext hci2 hx₄) hsh2 hcw2,
      PinsDenote.mono (hx2.trans hx₄) _ _ hpins⟩
  -- the `String.ofList`/`Char.ofNat` gate, at every definition, then the push
  have tailO : ∀ (fe₆ : IFEnv) (s₆ : AState), FoldOK env fe₆ s₆ → Ext s2.store s₆.store →
      fe₆.env.tables = fe.env.tables →
      (do
          let y ← ConRon.Arena.checkOfListGate .verified pins fe₆ (.defnInfo cv value hint) cv.name
          pure (y.push (.defnInfo cv value hint))) s₆ = .ok (fe', s') →
      KindOut pinsP env (.defnDecl c x hint) fe fe' s s' := by
    intro fe₆ s₆ hok₆ hx₆ ht₆ r₆
    obtain ⟨hnm₆, hok₆', hpins₆⟩ := at_ hok₆ hx₆
    obtain ⟨fe₇, s₇, g₇, r₇⟩ := AM.bind_ok r₆
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r₇
    obtain ⟨hstep₇, hsv₇, -⟩ :=
      checkOfListGate_bridge hk hok₆.check hok₆.envWF hok₆' rfl hpins₆ hnm₆ g₇
    have hok₇ : FoldOK env fe₇ _ := (hok₆.ofCore hstep₇).sameView hsv₇
    exact ⟨hout, (at_ hok₇ (hx₆.trans hstep₇.ext)).2.1, tbls_of_eq (by simp [hsv₇.env, ht₆])⟩
  -- the `Nat.div`/`Nat.mod` gate
  have tailD : ∀ (fe₅ : IFEnv) (s₅ : AState), FoldOK env fe₅ s₅ → Ext s2.store s₅.store →
      fe₅.env.tables = fe.env.tables →
      (do
          let d ← ConRon.Arena.natDivModNames
          if d.contains cv.name = true then do
            let y ← ConRon.Arena.checkDivModPin .verified pins fe₅ (.defnInfo cv value hint) cv.name
            let y ← ConRon.Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
            pure (y.push (.defnInfo cv value hint))
          else do
            let y ← pure fe₅
            let y ← ConRon.Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
            pure (y.push (.defnInfo cv value hint))) s₅ = .ok (fe', s') →
      KindOut pinsP env (.defnDecl c x hint) fe fe' s s' := by
    intro fe₅ s₅ hok₅ hx₅ ht₅ r₅
    obtain ⟨hnm₅, hok₅', hpins₅⟩ := at_ hok₅ hx₅
    obtain ⟨ds, s₅', g₅, k₅⟩ := AM.bind_ok r₅
    obtain ⟨e₅, -⟩ := natDivModNames_run hok₅.check.pins g₅
    rw [e₅] at k₅
    rcases AM.ite_ok k₅ with ⟨-, k₆⟩ | ⟨-, k₆⟩
    · obtain ⟨fe₆, s₆, g₆, r₆⟩ := AM.bind_ok k₆
      obtain ⟨hstep₆, hsv₆, -⟩ :=
        checkDivModPin_bridge hk hok₅.check hok₅.envWF hok₅' rfl hpins₅ hnm₅ g₆
      exact tailO fe₆ s₆ ((hok₅.ofCore hstep₆).sameView hsv₆) (hx₅.trans hstep₆.ext)
        (by rw [hsv₆.env, ht₅]) r₆
    · exact tailO fe₅ s₅ hok₅ hx₅ ht₅ (AM.pure_bind_ok k₆)
  -- the byte array gate
  have tailB : ∀ (fe₄ : IFEnv) (s₄ : AState), FoldOK env fe₄ s₄ → Ext s2.store s₄.store →
      fe₄.env.tables = fe.env.tables →
      (do
          let b ← ConRon.Arena.byteOpNames
          if b.contains cv.name = true then do
            let y ← ConRon.Arena.checkByteOp .verified fe₄ (.defnInfo cv value hint) cv.name
            let d ← ConRon.Arena.natDivModNames
            if d.contains cv.name = true then do
              let y ← ConRon.Arena.checkDivModPin .verified pins y (.defnInfo cv value hint) cv.name
              let y ← ConRon.Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
              pure (y.push (.defnInfo cv value hint))
            else do
              let y ← pure y
              let y ← ConRon.Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
              pure (y.push (.defnInfo cv value hint))
          else do
            let y ← pure fe₄
            let d ← ConRon.Arena.natDivModNames
            if d.contains cv.name = true then do
              let y ← ConRon.Arena.checkDivModPin .verified pins y (.defnInfo cv value hint) cv.name
              let y ← ConRon.Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
              pure (y.push (.defnInfo cv value hint))
            else do
              let y ← pure y
              let y ← ConRon.Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
              pure (y.push (.defnInfo cv value hint))) s₄ = .ok (fe', s') →
      KindOut pinsP env (.defnDecl c x hint) fe fe' s s' := by
    intro fe₄ s₄ hok₄ hx₄ ht₄ r₄
    obtain ⟨hnm₄, hok₄', -⟩ := at_ hok₄ hx₄
    obtain ⟨bs, s₄', g₄, k₄⟩ := AM.bind_ok r₄
    obtain ⟨e₄, -⟩ := byteOpNames_run hok₄.check.pins g₄
    rw [e₄] at k₄
    rcases AM.ite_ok k₄ with ⟨-, k₅⟩ | ⟨-, k₅⟩
    · obtain ⟨fe₅, s₅, g₅, r₅⟩ := AM.bind_ok k₅
      obtain ⟨hstep₅, hsv₅, -⟩ :=
        checkByteOp_bridge hk hok₄.check hok₄.envWF hok₄' rfl hnm₄ g₅
      exact tailD fe₅ s₅ ((hok₄.ofCore hstep₅).sameView hsv₅) (hx₄.trans hstep₅.ext)
        (by rw [hsv₅.env, ht₄]) r₅
    · exact tailD fe₄ s₄ hok₄ hx₄ ht₄ (AM.pure_bind_ok k₅)
  rcases AM.ite_ok r3 with ⟨-, k3⟩ | ⟨-, k3⟩
  · obtain ⟨fe3, s4, g4, r4⟩ := AM.bind_ok k3
    obtain ⟨-, hok2', -⟩ := at_ hok2 (Ext.refl _)
    obtain ⟨hs, hsv, -⟩ :=
      checkStructuralNatPin_bridge hk hok2.check hok2.envWF hok2' rfl hnm2 g4
    exact tailB fe3 s4 ((hok2.ofCore hs).sameView hsv) hs.ext (by rw [hsv.env]) r4
  · exact tailB fe s2 hok2 (Ext.refl _) rfl (AM.pure_bind_ok k3)

/-! ## The invariant between records -/

/-- **What holds between two records**: `FoldOK` without its caches, which every step flushes
before it reads them. -/
structure SeqOK (env : Env) (fe : IFEnv) (s : AState) : Prop where
  state : StateOK s
  pins : PinsOK s
  ienv : IFEnvOK env fe s
  envWF : EnvWF env
  tblShape : ∀ t ∈ fe.env.tables, IProjTableOK t
  persPins : PersPins s
  coh : IFEnvCoh fe
  gate : TblGate fe

theorem SeqOK.fold {env : Env} {fe : IFEnv} {s : AState} (h : SeqOK env fe s)
    (hc : s.caches = Caches.empty) : FoldOK env fe s :=
  ⟨⟨h.state, CacheOK.of_empty hc, h.pins, h.ienv⟩, h.envWF, h.tblShape, h.persPins, h.coh, h.gate⟩

/-- The `sorryAx` arm: skipped, the environment and index unchanged. -/
theorem kind_sorry
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {c : ConstantVal}
    (hk : CoreSpec ConRon.Arena.checkFuel)
    (hok : FoldOK env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hcv : Frontend.denoteCV s.store cv = some c) (hs : c.name = ConLeche.sorryAxName)
    (hrun : ConRon.Arena.checkDeclKind .verified pins fe (.axiomDecl cv) s = .ok (fe', s')) :
    KindOut pinsP env (.axiomDecl c) fe fe' s s' := by
  have hout := checkDeclKind_bridge_axiom hk hok hpins hcv hrun
  simp only [ConRon.Arena.checkDeclKind] at hrun
  obtain ⟨hnm, -, -⟩ := denoteCV_inv hcv
  obtain ⟨qs, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨e1, d1⟩ := pinAt_run (x := ConLeche.quotSoundName) hok.check.pins rfl g1
  rw [e1] at r1
  have hqs := beq_handle_iff hok.check.state.wf hnm d1
  rcases AM.ite_ok r1 with ⟨hyes, -⟩ | ⟨-, hgood⟩
  · exact absurd (hqs.mp hyes) (by rw [hs]; decide)
  obtain ⟨_, s2, g2, r2⟩ := AM.bind_ok hgood
  obtain ⟨hstep2, hpure2⟩ := checkConstantVal_bridge_of_fold hk hok hcv g2
  have hcA : Frontend.denoteCV s2.store cv = some c := denoteCV_ext hcv hstep2.ext
  have hok2 : FoldOK env fe s2 := hok.ofCore hstep2
  obtain ⟨b3, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨hst3, hx3, hc3, hp3, he3⟩ := stdAxiomOk_run hok2 hcA g3
  have hok3 : FoldOK env fe s3 := hok2.step (hok2.check.mono hst3 hx3 hc3 hp3) hp3
  have hcA3 : Frontend.denoteCV s3.store cv = some c := denoteCV_ext hcA hx3
  have hnmA3 : denoteN s3.store.ns cv.name = some c.name := (denoteCV_inv hcA3).1
  rcases AM.ite_ok r3 with ⟨hy3, -⟩ | ⟨-, hg3⟩
  · have h := he3 ▸ hy3
    exfalso
    simp only [ConLeche.stdAxiomOk, hs, ite_eq_right (by decide : sorryAxName ≠ ConLeche.propextName)] at h
    rw [ite_eq_right (by decide : sorryAxName ≠ ConLeche.choiceName)] at h
    exact absurd h (by simp)
  obtain ⟨tc, s4, g4, r4⟩ := AM.bind_ok hg3
  obtain ⟨e4, d4⟩ := pinAt_run (x := ConLeche.trustCompilerName) hok3.check.pins rfl g4
  rw [e4] at r4
  have htc := beq_handle_iff hst3.wf hnmA3 d4
  rcases AM.ite_ok r4 with ⟨hy4, -⟩ | ⟨-, hg4⟩
  · exact absurd (htc.mp hy4) (by rw [hs]; decide)
  obtain ⟨rn, s6, g6, r6⟩ := AM.bind_ok hg4
  obtain ⟨e6, d6⟩ := pinAt_run (x := ConLeche.ofReduceNatName) hok3.check.pins rfl g6
  rw [e6] at r6
  obtain ⟨bn, s7, g7, r7⟩ := AM.bind_ok r6
  obtain ⟨e7, d7⟩ := pinAt_run (x := ConLeche.ofReduceBoolName) hok3.check.pins rfl g7
  rw [e7] at r7
  have hrn := beq_handle_iff hst3.wf hnmA3 d6
  have hbn := beq_handle_iff hst3.wf hnmA3 d7
  rcases AM.ite_ok r7 with ⟨hy7, -⟩ | ⟨-, hg7⟩
  · rcases Bool.or_eq_true _ _ |>.mp hy7 with h | h
    · exact absurd (hrn.mp h) (by rw [hs]; decide)
    · exact absurd (hbn.mp h) (by rw [hs]; decide)
  obtain ⟨pn, s8, g8, r8⟩ := AM.bind_ok hg7
  obtain ⟨e8, d8⟩ := pinAt_run (x := ConLeche.propextName) hok3.check.pins rfl g8
  rw [e8] at r8
  obtain ⟨cn, s9, g9, r9⟩ := AM.bind_ok r8
  obtain ⟨e9, d9⟩ := pinAt_run (x := ConLeche.choiceName) hok3.check.pins rfl g9
  rw [e9] at r9
  rcases AM.ite_ok r9 with ⟨-, hbad⟩ | ⟨-, hg9⟩
  · exact absurd hbad (by first | exact AM.Never.fail _ _ _ _ | exact AM.Never.fail_any _ _ _)
  obtain ⟨sn, s10, g10, r10⟩ := AM.bind_ok hg9
  obtain ⟨e10, d10⟩ := pinAt_run (x := ConLeche.sorryAxName) hok3.check.pins rfl g10
  rw [e10] at r10
  have hsn := beq_handle_iff hst3.wf hnmA3 d10
  rcases AM.ite_ok r10 with ⟨-, hg10⟩ | ⟨hn10, -⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok hg10
    have hdc : ConLeche.declConstants (.axiomDecl c) = [] := by
      simp [ConLeche.declConstants, hs, (by decide : sorryAxName ≠ ConLeche.quotSoundName)]
    refine ⟨hout, ?_, tbls_of_eq rfl⟩
    rw [hdc]
    exact hok3.toStepOK
  · exact absurd (hsn.mpr hs) hn10

open ConLeche.Verify ConLeche.Cached ConLeche.Semantics in
/-- A quotient record's check, at the index it hands on. -/
theorem quot_core {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {k : QuotKind} {v : IConstantVal} {c : ConstantVal}
    (hok : FoldOK env fe s) (hcv : Frontend.denoteCV s.store v = some c)
    (hrun : ConRon.Arena.checkQuotRecord fe k v s = .ok (fe', s')) :
    StepOK (env.pushDelta [ConLeche.quotAt k c] []) fe' s' ∧ fe'.env.tables = fe.env.tables := by
  simp only [ConRon.Arena.checkQuotRecord] at hrun
  have hst := hok.check.state
  have hr := hok.check.readOK
  obtain ⟨c1, s₁, g1, k1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hc1⟩ := quotPinHit_run hst hr hcv g1
  obtain ⟨hy1, k2⟩ := AM.dunless_ok AM.Never.fail_any k1
  have hhit : ConLeche.quotPinHit k c = true := by rw [← hc1]; simpa using hy1
  obtain ⟨c2, s₂, g2, k3⟩ := AM.bind_ok k2
  obtain ⟨rfl, hc2⟩ := quotPredsOk_run hs1.ok (hok.check.pins.mono hs1.ext hs1.pins)
    (hok.check.ienv.mono hs1.ext) g2
  obtain ⟨hy2, k4⟩ := AM.dunless_ok AM.Never.fail_any k3
  have hpred : ConLeche.quotPredsOk env.find? k = true := by rw [← hc2]; simpa using hy2
  obtain ⟨c3, s₂, g3, k5⟩ := AM.bind_ok k4
  obtain ⟨hs2, hc3⟩ := quotFormOk_run hs1.ok hs1.read
    (hok.check.pins.mono hs1.ext hs1.pins) (hok.check.ienv.mono hs1.ext)
    (denoteCV_ext hcv hs1.ext) g3
  obtain ⟨hy3, k6⟩ := AM.dunless_ok AM.Never.fail_any k5
  have hform : ConLeche.quotFormOk env.find? k c = true := by rw [← hc3]; simpa using hy3
  have hs12 := hs1.trans hs2
  obtain ⟨ci, s₃, g4, k7⟩ := AM.bind_ok k6
  obtain ⟨hs3, hci⟩ := quotAt_run hs12.ok hs12.read (denoteCV_ext hcv hs12.ext) g4
  have hs13 := hs12.trans hs3
  simp only [ConRon.Arena.installBasisDecl] at k7
  obtain ⟨hdup, k8⟩ := AM.dunless_ok AM.Never.fail_any k7
  obtain ⟨rfl, rfl⟩ := AM.pure_ok k8
  have hfind : fe.find? ci.name = none := by
    cases hf : fe.find? ci.name with
    | none => rfl
    | some d => rw [hf] at hdup; exact absurd hdup (by simp)
  have hfindP : env.find? (ConLeche.quotAt k c).name = none :=
    IFEnvOK.miss hs3.ok (hok.check.ienv.mono hs13.ext) (denoteCI_name hci) hfind
  refine ⟨?_, by simp only [IFEnv.push]; split <;> rfl⟩
  exact
    { ienv := (hok.check.ienv.mono hs13.ext).pushStored hs3.ok hok.gate (TablesStored.of_envWF hok.envWF) hci
      envWF := declQuotRun_envWF hok.envWF ⟨hhit, hpred, hform, by rw [hfindP]; rfl, rfl⟩
      coh := hok.coh.push ci
      gate := hok.gate.push ci }

theorem kind_quot
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {k : QuotKind} {v : IConstantVal} {c : ConstantVal}
    (hok : FoldOK env fe s) (_hpins : PinsDenote s.store pins pinsP)
    (hcv : Frontend.denoteCV s.store v = some c)
    (hrun : ConRon.Arena.checkDeclKind .verified pins fe (.quotDecl k v) s = .ok (fe', s')) :
    KindOut pinsP env (.quotDecl k c) fe fe' s s' := by
  have hout := checkDeclKind_bridge_quot (pinsP := pinsP) hok hcv hrun
  simp only [ConRon.Arena.checkDeclKind] at hrun
  obtain ⟨h1, h2⟩ := quot_core hok hcv hrun
  exact ⟨hout, h1, tbls_of_eq h2⟩

/-- The `Quot.sound` axiom record: the quotient record's check at the soundness slot. -/
theorem kind_qsound
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {c : ConstantVal}
    (hk : CoreSpec ConRon.Arena.checkFuel)
    (hok : FoldOK env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hcv : Frontend.denoteCV s.store cv = some c) (hs : c.name = ConLeche.quotSoundName)
    (hrun : ConRon.Arena.checkDeclKind .verified pins fe (.axiomDecl cv) s = .ok (fe', s')) :
    KindOut pinsP env (.axiomDecl c) fe fe' s s' := by
  have hout := checkDeclKind_bridge_axiom hk hok hpins hcv hrun
  simp only [ConRon.Arena.checkDeclKind] at hrun
  obtain ⟨hnm, -, -⟩ := denoteCV_inv hcv
  obtain ⟨qs, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨e1, d1⟩ := pinAt_run (x := ConLeche.quotSoundName) hok.check.pins rfl g1
  subst e1
  have hqs := beq_handle_iff hok.check.state.wf hnm d1
  rw [ite_eq_left (hqs.mpr hs)] at r1
  obtain ⟨h1, h2⟩ := quot_core hok hcv r1
  have hdc : ConLeche.declConstants (.axiomDecl c) = [ConLeche.quotAt .sound c] := by
    simp [ConLeche.declConstants, hs]
  exact ⟨hout, by rw [hdc]; exact h1, tbls_of_eq h2⟩

/-- An inductive block: its install related (`checkIndRoute_bridgeW`). -/
theorem kind_ind
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {block : List IConstantInfo} {b : List ConstantInfo} {nP : Nat}
    (hk : CoreSpec ConRon.Arena.checkFuel)
    (hok : FoldOK env fe s) (hb : Frontend.denoteCIList s.store block = some b)
    (hrun : ConRon.Arena.checkDeclKind .verified pins fe (.indDecl block nP) s = .ok (fe', s')) :
    KindOut pinsP env (.indDecl b nP) fe fe' s s' := by
  have hout := checkDeclKind_bridge_ind (pinsP := pinsP) Inductives.indSpec_of_bridge hok hb hrun
  simp only [ConRon.Arena.checkDeclKind] at hrun
  have r := Inductives.checkIndRoute_bridgeW (pinsP := pinsP) hk hok hb hrun
  obtain ⟨env', -, henv', hwf, hie, hbi⟩ := r.run
  subst henv'
  exact ⟨hout, ⟨hie, hwf, hbi.1 hok.coh, hbi.2.2⟩, hbi.2.1⟩


theorem stdAx_basisNamesOk {c : ConstantVal} (hs : IsStdAxName c.name) : ConLeche.basisNamesOk (.axiomDecl c) = true := by
  simp only [ConLeche.basisNamesOk]
  rcases hs with h | h | h | h | h <;> rw [h] <;> decide

theorem stdAx_ne {c : ConstantVal} (hs : IsStdAxName c.name) :
    c.name ≠ ConLeche.quotSoundName ∧ c.name ≠ ConLeche.sorryAxName := by
  rcases hs with h | h | h | h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩

/-- A standard axiom's arm: the axiom pushed. -/
theorem kind_stdAx
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {c : ConstantVal}
    (hk : CoreSpec ConRon.Arena.checkFuel)
    (hok : FoldOK env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hcv : Frontend.denoteCV s.store cv = some c) (hs : IsStdAxName c.name)
    (hrun : ConRon.Arena.checkDeclKind .verified pins fe (.axiomDecl cv) s = .ok (fe', s')) :
    KindOut pinsP env (.axiomDecl c) fe fe' s s' := by
  have hout := checkDeclKind_bridge_axiom hk hok hpins hcv hrun
  obtain ⟨hnq, hns⟩ := stdAx_ne hs
  have hdc : ConLeche.declConstants (.axiomDecl c) = [.axiomInfo c] := by
    simp [ConLeche.declConstants, hnq, hns]
  -- con-leche's environment after the record
  obtain ⟨env', hL, -⟩ := hout.run
  have hL' : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) pinsP env (.axiomDecl c) = .ok env' := by
    have hst : ConLeche.declStoresString (.axiomDecl c) = false := by
      simp only [ConLeche.declStoresString]
      rcases hs with h | h | h | h | h <;> rw [h] <;> decide
    unfold ConLeche.checkDecl
    rw [hL]
    simp [stdAx_basisNamesOk hs, ConLeche.strGateBefore, ConLeche.strGateAfter, hst, bind, Except.bind, pure,
      Except.pure]
  have hE' := ConLeche.Cached.checkDecl_pushes hL'
  rw [hdc] at hE'
  have hwE' : EnvWF env' := ConLeche.Semantics.checkDecl_envWF hok.envWF hL'
  rw [hE'] at hwE'
  have hmem : ConstantInfo.axiomInfo c ∈ (env.pushDelta [.axiomInfo c] []).consts := by
    simp [Env.pushDelta]
  have hsh : litShapeOk (.axiomInfo c) = true := hwE'.shapes _ hmem
  have hcw : ConstWF ⟨.axiomInfo c :: env.consts, env.tables⟩ (.axiomInfo c) := hwE'.consts _ hmem
  -- the twin's run
  simp only [ConRon.Arena.checkDeclKind] at hrun
  obtain ⟨hnm, -, -⟩ := denoteCV_inv hcv
  obtain ⟨qs, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨e1, d1⟩ := pinAt_run (x := ConLeche.quotSoundName) hok.check.pins rfl g1
  rw [e1] at r1
  have hqs := beq_handle_iff hok.check.state.wf hnm d1
  rcases AM.ite_ok r1 with ⟨hyes, -⟩ | ⟨-, hgood⟩
  · exact absurd (hqs.mp hyes) hnq
  obtain ⟨_, s2, g2, r2⟩ := AM.bind_ok hgood
  obtain ⟨hstep2, hpure2⟩ := checkConstantVal_bridge_of_fold hk hok hcv g2
  have hcA : Frontend.denoteCV s2.store cv = some c := denoteCV_ext hcv hstep2.ext
  have hok2 : FoldOK env fe s2 := hok.ofCore hstep2
  obtain ⟨b3, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨hst3, hx3, hc3, hp3, he3⟩ := stdAxiomOk_run hok2 hcA g3
  have hok3 : FoldOK env fe s3 := hok2.step (hok2.check.mono hst3 hx3 hc3 hp3) hp3
  have hcA3 : Frontend.denoteCV s3.store cv = some c := denoteCV_ext hcA hx3
  have hnmA3 : denoteN s3.store.ns cv.name = some c.name := (denoteCV_inv hcA3).1
  have hci : ∀ st : EStore, Frontend.denoteCV st cv = some c →
      Frontend.denoteCI st (.axiomInfo cv) = some (.axiomInfo c) := fun st h => by
    simp [Frontend.denoteCI, h]
  have fin : ∀ s₄ : AState, DeclKindOut pinsP env (.axiomDecl c) (fe.push (.axiomInfo cv)) s s₄ → FoldOK env fe s₄ →
      Frontend.denoteCV s₄.store cv = some c →
      KindOut pinsP env (.axiomDecl c) fe (fe.push (.axiomInfo cv)) s s₄ := fun s₄ hout₄ hok₄ hc₄ => by
    refine ⟨hout₄, ?_, tbls_of_eq (by simp)⟩
    rw [hdc]
    exact hok₄.toStepOK.push hok₄.check.state (hci _ hc₄) hsh hcw
  rcases AM.ite_ok r3 with ⟨hy3, h3⟩ | ⟨hn3, hg3⟩
  · obtain ⟨ha, hb⟩ := AM.pure_ok h3
    subst ha hb
    exact fin _ hout hok3 hcA3
  obtain ⟨tc, s4, g4, r4⟩ := AM.bind_ok hg3
  obtain ⟨e4, d4⟩ := pinAt_run (x := ConLeche.trustCompilerName) hok3.check.pins rfl g4
  rw [e4] at r4
  rcases AM.ite_ok r4 with ⟨hy4, h4⟩ | ⟨-, hg4⟩
  · obtain ⟨b5, s5, g5, r5⟩ := AM.bind_ok h4
    obtain ⟨hst5, hx5, hc5, hp5, he5⟩ := trustCompilerOk_run hok3 hcA3 g5
    have hok5 : FoldOK env fe s5 := hok3.step (hok3.check.mono hst5 hx5 hc5 hp5) hp5
    rcases AM.ite_ok r5 with ⟨-, h5⟩ | ⟨-, hbad⟩
    · obtain ⟨ha, hb⟩ := AM.pure_ok h5
      subst ha hb
      exact fin _ hout hok5 (denoteCV_ext hcA3 hx5)
    · exact absurd hbad (by first | exact AM.Never.fail _ _ _ _ | exact AM.Never.fail_any _ _ _)
  obtain ⟨rn, s6, g6, r6⟩ := AM.bind_ok hg4
  obtain ⟨e6, d6⟩ := pinAt_run (x := ConLeche.ofReduceNatName) hok3.check.pins rfl g6
  rw [e6] at r6
  obtain ⟨bn, s7, g7, r7⟩ := AM.bind_ok r6
  obtain ⟨e7, d7⟩ := pinAt_run (x := ConLeche.ofReduceBoolName) hok3.check.pins rfl g7
  rw [e7] at r7
  rcases AM.ite_ok r7 with ⟨hy7, h7⟩ | ⟨-, hg7⟩
  · obtain ⟨b8, s8, g8, r8⟩ := AM.bind_ok h7
    obtain ⟨hst8, hx8, hc8, hp8, he8⟩ := ofReduceAxOk_run hok3 hcA3 g8
    have hok8 : FoldOK env fe s8 := hok3.step (hok3.check.mono hst8 hx8 hc8 hp8) hp8
    rcases AM.ite_ok r8 with ⟨-, h8⟩ | ⟨-, hbad⟩
    · obtain ⟨ha, hb⟩ := AM.pure_ok h8
      subst ha hb
      exact fin _ hout hok8 (denoteCV_ext hcA3 hx8)
    · exact absurd hbad (by first | exact AM.Never.fail _ _ _ _ | exact AM.Never.fail_any _ _ _)
  obtain ⟨pn, s9, g9, r9⟩ := AM.bind_ok hg7
  obtain ⟨e9, d9⟩ := pinAt_run (x := ConLeche.propextName) hok3.check.pins rfl g9
  rw [e9] at r9
  obtain ⟨cn, s10, g10, r10⟩ := AM.bind_ok r9
  obtain ⟨e10, d10⟩ := pinAt_run (x := ConLeche.choiceName) hok3.check.pins rfl g10
  rw [e10] at r10
  rcases AM.ite_ok r10 with ⟨-, hbad⟩ | ⟨hn10, hg10⟩
  · exact absurd hbad (by first | exact AM.Never.fail _ _ _ _ | exact AM.Never.fail_any _ _ _)
  obtain ⟨sn, s11, g11, r11⟩ := AM.bind_ok hg10
  obtain ⟨e11, d11⟩ := pinAt_run (x := ConLeche.sorryAxName) hok3.check.pins rfl g11
  rw [e11] at r11
  have hsn := beq_handle_iff hst3.wf hnmA3 d11
  rcases AM.ite_ok r11 with ⟨hy11, -⟩ | ⟨-, hbad⟩
  · exact absurd (hsn.mp hy11) hns
  · obtain ⟨_, _, _, hbad'⟩ := AM.bind_ok hbad
    exact absurd hbad' (by first | exact AM.Never.fail _ _ _ _ | exact AM.Never.fail_any _ _ _)

/-- A value record's own checks, at the index it hands on. -/
theorem kind_value
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {pd : IDeclaration} {d : Declaration}
    (hk : CoreSpec ConRon.Arena.checkFuel)
    (hok : FoldOK env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hd : Frontend.denoteDecl s.store pd = some d) (hval : IsChecked s.store.ns pd)
    (hrun : ConRon.Arena.checkDeclKind .verified pins fe pd s = .ok (fe', s')) :
    KindOut pinsP env d fe fe' s s' := by
  cases pd with
  | defnDecl v e hint =>
    simp only [Frontend.denoteDecl] at hd
    cases hcv : Frontend.denoteCV s.store v with
    | none => rw [hcv] at hd; simp at hd
    | some cv =>
      cases he : denoteE s.store e with
      | none => rw [hcv, he] at hd; simp at hd
      | some x =>
        rw [hcv, he] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        exact kind_defn hk hok hpins hcv he hrun
  | thmDecl v e =>
    simp only [Frontend.denoteDecl] at hd
    cases hcv : Frontend.denoteCV s.store v with
    | none => rw [hcv] at hd; simp at hd
    | some cv =>
      cases he : denoteE s.store e with
      | none => rw [hcv, he] at hd; simp at hd
      | some x =>
        rw [hcv, he] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        exact kind_thm hk hok hcv he hrun
  | opaqueDecl v e =>
    simp only [Frontend.denoteDecl] at hd
    cases hcv : Frontend.denoteCV s.store v with
    | none => rw [hcv] at hd; simp at hd
    | some cv =>
      cases he : denoteE s.store e with
      | none => rw [hcv, he] at hd; simp at hd
      | some x =>
        rw [hcv, he] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        exact kind_opaque hk hok hcv he hrun
  | axiomDecl v =>
    simp only [Frontend.denoteDecl] at hd
    cases hcv : Frontend.denoteCV s.store v with
    | none => rw [hcv] at hd; simp at hd
    | some cv =>
      rw [hcv] at hd
      simp only [Option.map_some, Option.some.injEq] at hd
      subst hd
      have hn := (denoteCV_inv hcv).1
      rcases (hval : denoteN s.store.ns v.name = some ConLeche.sorryAxName ∨
          denoteN s.store.ns v.name = some ConLeche.quotSoundName ∨
          ∃ n, denoteN s.store.ns v.name = some n ∧ IsStdAxName n) with h | h | ⟨n, h, hstd⟩
      · rw [hn] at h
        exact kind_sorry hk hok hpins hcv (Option.some.inj h) hrun
      · rw [hn] at h
        exact kind_qsound hk hok hpins hcv (Option.some.inj h) hrun
      · rw [hn] at h
        obtain rfl := Option.some.inj h
        exact kind_stdAx hk hok hpins hcv hstd hrun
  | quotDecl qk v =>
    simp only [Frontend.denoteDecl] at hd
    cases hcv : Frontend.denoteCV s.store v with
    | none => rw [hcv] at hd; simp at hd
    | some cv =>
      rw [hcv] at hd
      simp only [Option.map_some, Option.some.injEq] at hd
      subst hd
      exact kind_quot hok hpins hcv hrun
  | indDecl block nP =>
    simp only [Frontend.denoteDecl] at hd
    cases hb : Frontend.denoteCIList s.store block with
    | none => rw [hb] at hd; simp at hd
    | some bl =>
      rw [hb] at hd
      simp only [Option.map_some, Option.some.injEq] at hd
      subst hd
      exact kind_ind hk hok hb hrun

/-- **A value record's check** (`checkDecl`): con-ron's per-declaration output, and the
invariant at the pushed environment. -/
theorem decl_value
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {pd : IDeclaration} {d : Declaration}
    (hk : CoreSpec ConRon.Arena.checkFuel) (hind : IndSpec)
    (hok : FoldOK env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hd : Frontend.denoteDecl s.store pd = some d) (hval : IsChecked s.store.ns pd)
    (hrun : ConRon.Arena.checkDecl .verified pins fe pd s = .ok (fe', s')) :
    DeclOut pinsP env d s s' ∧ SeqOK (env.pushDelta (declConstants d) (declTables d)) fe' s' := by
  have hout := ConRon.Bridge.Arena.checkDecl_bridge hk hind hok hpins hd hrun
  simp only [ConRon.Arena.checkDecl] at hrun
  obtain ⟨u0, s0, h0, k0⟩ := AM.bind_ok hrun
  obtain ⟨c0, -⟩ := strGateBefore_bridge hk hok.envWF hok.check hpins hd h0
  have hok0 : FoldOK env fe s0 := hok.ofCore c0
  obtain ⟨fe₂, s1, h1, h2⟩ := AM.bind_ok k0
  have ko := kind_value hk hok0 (PinsDenote.mono c0.ext _ _ hpins) (Frontend.denoteDecl_ext c0.ext hd)
    (isChecked_ext c0.ext hval) h1
  have hx1 : Ext s.store s1.store := c0.ext.trans ko.out.ext
  have hp1 : s1.pins = s.pins := by rw [ko.out.pins, c0.pins]
  have hd1 : Frontend.denoteDecl s1.store pd = some d := Frontend.denoteDecl_ext hx1 hd
  obtain ⟨env', -, hie⟩ := ko.out.run
  obtain ⟨u2, s2, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨rfl, -⟩ := strGateAfter_bridge ko.out.state (hok.check.pins.mono hx1 hp1) hie hd1 h3
  obtain ⟨u, s3, h5, h6⟩ := AM.bind_ok h4
  have e5 : flushCaches s2 = .ok ((), { s2 with caches := Caches.empty }) := rfl
  rw [e5] at h5
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h5)
  obtain ⟨b, s4, h7, h8⟩ := AM.bind_ok h6
  have hrd : ReadOK { s2 with caches := Caches.empty } :=
    ⟨by intro k x hk; simp [Caches.empty] at hk, by intro k x hk; simp [Caches.empty] at hk,
      by intro k x hk; simp [Caches.empty] at hk⟩
  have hst2 : StateOK { s2 with caches := Caches.empty } := ⟨ko.out.state.wf⟩
  have hp2 : PinsOK { s2 with caches := Caches.empty } := hok.check.pins.mono hx1 hp1
  obtain ⟨hs4, -⟩ := basisNamesOk_run hst2 hrd hp2 hd1 h7
  rcases AM.ite_ok h8 with ⟨-, k⟩ | ⟨-, k⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok k
    have hstep := ko.step.mono hs4.ext
    refine ⟨hout, ⟨hout.state, hok.check.pins.mono hout.ext hout.pins, hstep.ienv, hstep.envWF,
      ko.tbls hok.tblShape, hok.persPins.mono hout.pins, hstep.coh, hstep.gate⟩⟩
  · exact absurd k (AM.Never.bind (fun _ => AM.Never.fail _) _ _ _)

/-- **The twin's step** (`checkDeclStep`: the flush, fresh memos, `checkDecl`) on
a value record, from the invariant to the invariant at the pushed environment. -/
theorem step_value
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {pd : IDeclaration} {d : Declaration}
    (hk : CoreSpec ConRon.Arena.checkFuel) (hind : IndSpec)
    (hok : SeqOK env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hd : Frontend.denoteDecl s.store pd = some d) (hval : IsChecked s.store.ns pd)
    (hrun : ConRon.Arena.checkDeclStep .verified pins fe pd s = .ok (fe', s')) :
    DeclOut pinsP env d s s' ∧ SeqOK (env.pushDelta (declConstants d) (declTables d)) fe' s' := by
  let s2 : AState := { store := s.store, memos := Memos.empty, caches := Caches.empty, pins := s.pins }
  have e : ConRon.Arena.checkDecl .verified pins fe pd s2 = .ok (fe', s') := hrun
  have hok2 : SeqOK env fe s2 :=
    ⟨⟨hok.state.wf⟩, hok.pins.mono (Ext.refl _) rfl, hok.ienv.mono (Ext.refl _), hok.envWF, hok.tblShape,
      hok.persPins.mono rfl, hok.coh, hok.gate⟩
  obtain ⟨hout, hseq⟩ := decl_value hk hind (hok2.fold rfl) hpins hd hval e
  exact ⟨⟨hout.state, hout.ext, hout.pins, hout.run⟩, hseq⟩

/-! ## The fold -/

/-- **The fold from position `k`**: the invariant at the environment of the first `k` denoted
records and the prefix accepted, an accepting run of the twin's fold on the rest makes the whole
stream accepted. -/
theorem seq_fold
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet}
    (hk : CoreSpec ConRon.Arena.checkFuel) (hind : IndSpec)
    {ds : List IDeclaration} {dsP : List Declaration} :
    ∀ m k (fe fe' : IFEnv) (s s' : AState), ds.length - k = m → k ≤ ds.length →
      (∀ pd ∈ ds, IsChecked s.store.ns pd) →
      SeqOK (ConLeche.streamEnv (dsP.take k)) fe s → PrefixOK pinsP dsP k →
      ((ConLeche.Cached.recsConsts (dsP.take k)).map (·.name)).Nodup →
      PinsDenote s.store pins pinsP → denoteDecls s.store ds = some dsP →
      ConRon.Arena.checkDeclsPureGo .verified pins fe (ds.drop k) s = .ok (fe', s') →
      PrefixOK pinsP dsP dsP.length := by
  intro m
  induction m with
  | zero =>
    intro k fe fe' s s' hm hk' _ _ hP _ _ hden _
    obtain ⟨hlen, -⟩ := denoteDecls_getElem hden
    have : k = dsP.length := by omega
    subst this; exact hP
  | succ m ih =>
    intro k fe fe' s s' hm hk' hval hok hP hnd hpins hden hrun
    have hlt : k < ds.length := by omega
    obtain ⟨hlen, hget⟩ := denoteDecls_getElem hden
    obtain ⟨hltP, hdk⟩ := hget k hlt
    rw [List.drop_eq_getElem_cons hlt, ConRon.Arena.checkDeclsPureGo] at hrun
    obtain ⟨fe1, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hout, hseq⟩ := step_value hk hind hok hpins hdk (hval _ (List.getElem_mem hlt)) h1
    obtain ⟨env', hF⟩ := hout.run
    obtain ⟨henv', hndD, hfr⟩ := kernelPushes pinsP hF
    obtain ⟨hstream, -⟩ := prefix_step hltP henv' hndD hfr hnd
    obtain ⟨hP', hnd'⟩ := PrefixOK.step (kernelPushes pinsP) hltP hP hF hnd
    have hseq' : SeqOK (ConLeche.streamEnv (dsP.take (k + 1))) fe1 s1 := by
      rw [hstream, henv']; exact hseq
    exact ih (k + 1) fe1 fe' s1 s' (by omega) (by omega) (fun pd h => isChecked_ext hout.ext (hval pd h)) hseq' hP' hnd'
      (PinsDenote.mono hout.ext _ _ hpins) (Frontend.denoteDecls_ext hout.ext _ _ hden) h2

/-- The twin's start index is the driver's. -/
theorem mkIFEnvLits_driver {s : AState} (hp : PinsOK s) :
    mkIFEnvLits IEnv.empty s = .ok (driverFE s.pins, s) := by
  have hr : ∀ i, i < pinCount → pinAt i s = .ok (s.pins.names.getD i default, s) := by
    intro i hi
    have hlt : i < s.pins.names.size := by rw [hp.ready]; exact hi
    simp [pinAt, hlt, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
      StateT.pure, Except.bind, Except.pure, Array.getD_eq_getD_getElem?]
  simp only [mkIFEnvLits, ConRon.Arena.strLitNames, ConRon.Arena.natLitNames, pinNat, pinNatZero, pinNatSucc, pinByteArray, pinByteArrayMk, pinArray, pinArrayMk, pinUInt8, pinUInt8OfNat, pinList, pinListNil, pinListCons, pinString, pinStringOfByteArray,
    bind, StateT.bind, Except.bind, hr PIN_NAT (by decide), hr PIN_NAT_ZERO (by decide), hr PIN_NAT_SUCC (by decide)]
  simp [driverFE, pure, StateT.pure, Except.pure, IEnv.empty, mkIFEnvGo, mkIFEnvTblsGo,
    hr PIN_BYTE_ARRAY (by decide),
    hr PIN_BYTE_ARRAY_MK (by decide),
    hr PIN_ARRAY (by decide),
    hr PIN_ARRAY_MK (by decide),
    hr PIN_UINT8 (by decide),
    hr PIN_UINT8_OF_NAT (by decide),
    hr PIN_LIST (by decide),
    hr PIN_LIST_NIL (by decide),
    hr PIN_LIST_CONS (by decide),
    hr PIN_STRING (by decide),
    hr PIN_STRING_OF_BYTE_ARRAY (by decide)]

/-- The invariant at the driver's start. -/
theorem seqOK_start {s : AState} (hst : StateOK s) (hp : PinsOK s) (hpp : PersPins s) :
    SeqOK Env.empty (driverFE s.pins) s := by
  have hie : IFEnvOK Env.empty (driverFE s.pins) s :=
    { hit := fun n ci h => by
        simp [driverFE, IFEnv.ofParts, IFEnv.find?, IFEnv.lookup, IFBase.find?] at h
      cover := fun nm c h => by simp [Env.empty, Env.find?] at h
      tblHit := fun n t h => by
        simp [driverFE, IFEnv.ofParts, IFEnv.findTable?, IFEnv.find?, IFEnv.lookup,
          IFBase.find?] at h
      tblCover := fun nm pt h => by simp [Env.empty, Env.findTable?, Env.find?] at h
      flags := FlagsOK.ofParts _ _ _ _
      lits := driverFE_lits hp }
  refine ⟨hst, hp, hie, ConLeche.Semantics.EnvWF.empty,
    by simp [driverFE, IFEnv.ofParts, IEnv.empty], hpp, ?_, ?_⟩
  · refine ⟨fun n => ?_, fun n => ?_⟩ <;>
      simp [driverFE, IFEnv.ofParts, IEnv.empty, mkIFEnvGo, mkIFEnvTblsGo]
  · intro n t ht
    simp [driverFE, IFEnv.ofParts, IFEnv.rawTable?, IFBase.findTable?] at ht

/-- **The sequential fold, bridged**: an accepting run of the twin's `checkDeclsPure .verified`
on a stream of value records is an accepting run of con-leche's pure fold on the stream the
records denote, ending at the environment they denote. -/
theorem seq_bridge
    (hk : CoreSpec ConRon.Arena.checkFuel) (hind : IndSpec)
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet}
    {ds : List IDeclaration} {dsP : List Declaration} {s s' : AState} {fe' : IFEnv}
    (hst : StateOK s) (hp : PinsOK s) (hpp : PersPins s)
    (hpins : PinsDenote s.store pins pinsP) (hden : denoteDecls s.store ds = some dsP)
    (hval : ∀ pd ∈ ds, IsChecked s.store.ns pd)
    (hrun : ConRon.Arena.checkDeclsPure .verified pins ds s = .ok (fe', s')) :
    ConLeche.checkDeclsPure .verified (ConLeche.pureOps .verified) pinsP dsP
      = .ok (ConLeche.streamEnv dsP) := by
  simp only [ConRon.Arena.checkDeclsPure, bind, StateT.bind, mkIFEnvLits_driver hp,
    Except.bind] at hrun
  have hP := seq_fold (pinsP := pinsP) hk hind ds.length 0 _ fe' s s' (by simp) (by simp) hval
    (by rw [List.take_zero]; exact seqOK_start hst hp hpp) rfl
    (by simp [ConLeche.Cached.recsConsts]) hpins hden (by simpa using hrun)
  unfold PrefixOK at hP
  rw [List.take_of_length_le (Nat.le_refl _)] at hP
  exact hP

/-- `seq_bridge` with con-ron's Core-tier and inductive hypotheses discharged
(`CoreSpec.of_core`, `indSpec_of_bridge`). -/
theorem seq_bridge'
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet}
    {ds : List IDeclaration} {dsP : List Declaration} {s s' : AState} {fe' : IFEnv}
    (hst : StateOK s) (hp : PinsOK s) (hpp : PersPins s)
    (hpins : PinsDenote s.store pins pinsP) (hden : denoteDecls s.store ds = some dsP)
    (hval : ∀ pd ∈ ds, IsChecked s.store.ns pd)
    (hrun : ConRon.Arena.checkDeclsPure .verified pins ds s = .ok (fe', s')) :
    ConLeche.checkDeclsPure .verified (ConLeche.pureOps .verified) pinsP dsP
      = .ok (ConLeche.streamEnv dsP) :=
  seq_bridge CoreSpec.of_core Inductives.indSpec_of_bridge hst hp hpp hpins hden hval hrun

end ConPanqueque.Bridge
