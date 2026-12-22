import ConPanqueque.Bridge.SeqFold
import ConRon.Bridge.EnvDenote

/-! # The fold with a scratch tier per value record, bridged to con-leche

con-ron's sequential fold `checkDeclsPureGo` keeps the arena's scratch tier OFF, so every expression the
checker builds while checking a record (instantiations, `whnf` results, free variables) is hash-consed into
the persistent tier and never released.  con-ron's own check phase brackets each job with
`enterScratch … dropScratch` (`Arena/OleanJobs.lean`, `Arena/Checker.lean`); this file gives the sequential
fold the same bracket and proves it accepts only what con-leche accepts.

**The bracketed step** (`checkDeclStepB`): the scratch tier must be closed at the record's boundary
(`requireOff`, an internal error otherwise; every bracket closes, so a real run never takes it); a value
record (definition or theorem) opens it (`openScratch`: the store's `enableScratch`, nothing else),
runs con-ron's `checkDeclStep`, and closes it with con-ron's `dropScratch` (the caches flushed, the scratch
tier dropped).  Every other record runs `checkDeclStep` as before.

**What survives the drop.**  A value record's step pushes one constant built from the record's own handles
(`checkDeclStep_value_shape`): `defnInfo cv v hint`, `thmInfo cv` or `axiomInfo cv`, on an index whose view is
the old one (the pinned gates push, read and pop).  The record's handles are persistent (they denote at the
boundary, where the scratch tier is closed: `PersDecl_of_denote`), and so is every entry of the old index (it
denotes there too: `persFE_of_off`).  So the new index is persistent (`PersFE`), and con-ron's `PExt`
(every persistent handle keeps its denotation across `dropScratch`) carries the index invariant across the
drop (`IFEnvOK.pmonoFE`).  Nothing else crosses a record (`SeqOK` is cache-free; the next step flushes the
caches and empties the memos before it reads them).

`seq_bridgeB`: an accepting run of `checkDeclsPureB` is an accepting run of con-leche's pure fold on the
stream the records denote — `seq_bridge`'s statement at the bracketed fold.
-/

open ConLeche ConRon.Arena ConRon.Bridge

namespace ConPanqueque.Bridge

set_option autoImplicit false

/-! ## The bracketed fold (the twin the Pancake fold refines) -/

/-- The scratch tier is closed at a record's boundary; an internal error otherwise. -/
def requireOff : AM Unit := fun s =>
  if s.store.scratchOn then .error (.internal "scratch tier open at a record boundary") else .ok ((), s)

/-- Open the scratch tier: the store's `enableScratch`, the memos and caches untouched. -/
def openScratch : AM Unit := fun s => .ok ((), { s with store := s.store.enableScratch })

/-- The records whose temporaries go to the scratch tier: definitions and theorems.  An opaque record is
left out: its compiler-trust gate (`checkReducePin`) builds its pinned terms with the port's pin walk, which
the port runs only with the scratch tier closed (`T/Decl/OffCheck.lean`), so inside a bracket it would stop. -/
def isValueB : IDeclaration → Bool
  | .defnDecl .. => true
  | .thmDecl .. => true
  | _ => false

/-- **One record, bracketed**: closed at the boundary, then a value record's check inside a scratch tier
(opened, `checkDeclStep`, dropped with con-ron's `dropScratch`), any other record's check as before. -/
def checkDeclStepB (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (d : IDeclaration) :
    AM IFEnv :=
  requireOff >>= fun _ => (if isValueB d then openScratch else pure ()) >>= fun _ =>
  checkDeclStep mode pins fe d >>= fun fe' =>
  (if isValueB d then ConRon.Arena.dropScratch else pure ()) >>= fun _ => pure fe'

/-- The fold over a list of records, one bracketed step each. -/
def checkDeclsBGo (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) :
    List IDeclaration → AM IFEnv
  | [] => pure fe
  | d :: ds => do checkDeclsBGo mode pins (← checkDeclStepB mode pins fe d) ds

/-- The bracketed fold from the driver's start index (`checkDeclsPure`'s start). -/
def checkDeclsPureB (mode : CheckMode) (pins : List INatOpPinSet) (ds : List IDeclaration) :
    AM IFEnv := do
  checkDeclsBGo mode pins (← mkIFEnvLits IEnv.empty) ds

/-! ## What a value arm returns

A monadic computation's result, whatever the state: `Returns m P`.  The value arms build their constant and
their index syntactically, so these lemmas need no invariant. -/

/-- Every accepting run of `m` returns a value satisfying `P`. -/
def Returns {α : Type} (m : AM α) (P : α → Prop) : Prop :=
  ∀ s a s', m s = .ok (a, s') → P a

theorem Returns.bind {α β : Type} {m : AM α} {f : α → AM β} {P : β → Prop}
    (h : ∀ a, Returns (f a) P) : Returns (m >>= f) P := by
  intro s b s' hr
  obtain ⟨a, s1, -, h2⟩ := AM.bind_ok hr
  exact h a s1 b s' h2

theorem Returns.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Returns (Pure.pure a : AM α) P := by
  intro s b s' hr
  obtain ⟨rfl, -⟩ := AM.pure_ok hr
  exact h

theorem Returns.fail {α : Type} {e : ConRon.Arena.CheckError} {P : α → Prop} : Returns (ConRon.Arena.fail e : AM α) P := by
  intro s b s' hr
  exact absurd hr (AM.Never.fail _ _ _ _)

theorem Returns.ite {α : Type} {c : Prop} [Decidable c] {X Y : AM α} {P : α → Prop}
    (hX : Returns X P) (hY : Returns Y P) : Returns (if c then X else Y) P := by
  by_cases h : c
  · simp only [h, ite_true]; exact hX
  · simp only [h, ite_false]; exact hY

theorem Returns.unit {m : AM Unit} : Returns m (fun _ => True) := fun _ _ _ _ => trivial

theorem Returns.mono {α : Type} {m : AM α} {P Q : α → Prop} (h : Returns m P) (hq : ∀ a, P a → Q a) :
    Returns m Q := fun s a s' hr => hq a (h s a s' hr)

/-- Peel a computation down to its returns. -/
macro "ret_auto" : tactic => `(tactic| ((try dsimp only); repeat (first | exact Returns.pure rfl | exact Returns.fail | (refine Returns.bind fun _ => ?_) | (refine Returns.ite ?_ ?_) | dsimp only)))

theorem checkDefnVal_ret (mode : CheckMode) (fe : IFEnv) (cv : IConstantVal) (v : EIdx)
    (hint : ReducibilityHint) : Returns (ConRon.Arena.checkDefnVal mode fe cv v hint) (· = .defnInfo cv v hint) := by
  unfold ConRon.Arena.checkDefnVal
  ret_auto

theorem Returns.bindR {α β : Type} {m : AM α} {f : α → AM β} {Q : α → Prop} {P : β → Prop}
    (hm : Returns m Q) (h : ∀ a, Q a → Returns (f a) P) : Returns (m >>= f) P := by
  intro s b s' hr
  obtain ⟨a, s1, h1, h2⟩ := AM.bind_ok hr
  exact h a (hm s a s1 h1) s1 b s' h2

theorem checkThmVal_ret (mode : CheckMode) (fe : IFEnv) (cv : IConstantVal) (v : EIdx) :
    Returns (ConRon.Arena.checkThmVal mode fe cv v) (· = .thmInfo cv) := by
  unfold ConRon.Arena.checkThmVal
  ret_auto

theorem checkOpaqueVal_ret (mode : CheckMode) (fe : IFEnv) (cv : IConstantVal) (v : EIdx) :
    Returns (ConRon.Arena.checkOpaqueVal mode fe cv v) (· = .axiomInfo cv) := by
  unfold ConRon.Arena.checkOpaqueVal
  ret_auto

/-- A gate's popped index (`checkStructuralNatPin`, `checkDivModPin`, `checkReducePin` all return it). -/
def popped (fe : IFEnv) (ci : IConstantInfo) (n : NIdx) : IFEnv :=
  ((fe.push ci).popTemp n fe.idx[n]?).setFlags fe.natLit fe.strLit

theorem checkStructuralNatPin_ret (mode : CheckMode) (fe : IFEnv) (ci : IConstantInfo) (n : NIdx) :
    Returns (checkStructuralNatPin mode fe ci n) (· = popped fe ci n) := by
  unfold ConRon.Arena.checkStructuralNatPin popped
  ret_auto

theorem checkDivModPin_ret (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (ci : IConstantInfo)
    (n : NIdx) : Returns (checkDivModPin mode pins fe ci n) (· = popped fe ci n) := by
  unfold ConRon.Arena.checkDivModPin popped
  ret_auto

theorem checkByteOp_ret (mode : CheckMode) (fe : IFEnv) (ci : IConstantInfo) (n : NIdx) :
    Returns (checkByteOp mode fe ci n) (· = popped fe ci n) := by
  unfold ConRon.Arena.checkByteOp popped
  dsimp only
  refine Returns.bind fun v => ?_
  cases v with
  | none => exact Returns.bind fun _ => Returns.pure rfl
  | some v => ret_auto

theorem checkOfListGate_ret (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (ci : IConstantInfo)
    (n : NIdx) : Returns (checkOfListGate mode pins fe ci n) (fun a => a = fe ∨ a = popped fe ci n) := by
  unfold ConRon.Arena.checkOfListGate popped
  refine Returns.bind fun _ => ?_
  dsimp only
  refine Returns.ite (Returns.pure (Or.inl rfl)) ?_
  refine Returns.bind fun _ => ?_
  refine Returns.bind fun _ => ?_
  refine Returns.bind fun _ => ?_
  exact Returns.pure (Or.inr rfl)

theorem checkReducePin_ret (mode : CheckMode) (fe : IFEnv) (ci : IConstantInfo) (n : NIdx) (v : EIdx) :
    Returns (checkReducePin mode fe ci n v) (· = popped fe ci n) := by
  unfold ConRon.Arena.checkReducePin popped
  ret_auto

theorem sameView_refl (fe : IFEnv) : IFEnv.SameView fe fe :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, id⟩

theorem SameView.trans {a b c : IFEnv} (h1 : IFEnv.SameView a b) (h2 : IFEnv.SameView b c) :
    IFEnv.SameView a c :=
  ⟨fun n => (h1.idx n).trans (h2.idx n), fun n => (h1.find n).trans (h2.find n), h1.tbls.trans h2.tbls,
    h1.base.trans h2.base, h1.env.trans h2.env, fun h => h1.flags (h2.flags h)⟩

theorem sameView_popped (fe : IFEnv) (ci : IConstantInfo) : IFEnv.SameView (popped fe ci ci.name) fe :=
  IFEnv.sameView_popTemp fe ci

/-- The constant a value record pushes, built from the record's own handles. -/
def ValueCI : IDeclaration → IConstantInfo → Prop
  | .defnDecl cv v hint, ci => ci = .defnInfo cv v hint
  | .thmDecl cv _, ci => ci = .thmInfo cv
  | .opaqueDecl cv _, ci => ci = .axiomInfo cv
  | _, _ => False

/-- The index a value record's step hands on: the old view, with the record's constant pushed. -/
def ValueShape (pd : IDeclaration) (fe fe' : IFEnv) : Prop :=
  ∃ fe3 ci, IFEnv.SameView fe3 fe ∧ fe' = fe3.push ci ∧ ValueCI pd ci

/-- A `do` join point over a two-armed `if` whose else arm is `pure a0`. -/
theorem Returns.jp {α β : Type} {X : AM α} {a0 : α} {c : Prop} [Decidable c] {jp : α → AM β} {Q : α → Prop}
    {P : β → Prop} (hX : Returns X Q) (h0 : Q a0) (h : ∀ a, Q a → Returns (jp a) P) :
    Returns (if c then X >>= jp else (Pure.pure a0 : AM α) >>= jp) P :=
  Returns.ite (Returns.bindR hX h) (Returns.bindR (Returns.pure h0) h)

theorem checkDeclKind_shape (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (pd : IDeclaration)
    (hv : isValueB pd = true) : Returns (ConRon.Arena.checkDeclKind mode pins fe pd) (ValueShape pd fe) := by
  cases pd with
  | defnDecl cv v hint =>
    unfold ConRon.Arena.checkDeclKind
    refine Returns.bind fun _ => ?_
    refine Returns.bindR (checkDefnVal_ret mode fe cv v hint) fun ci hci => ?_
    subst hci
    refine Returns.bind fun _ => ?_
    dsimp only
    refine Returns.jp (Q := fun fe3 => IFEnv.SameView fe3 fe)
      (Returns.mono (checkStructuralNatPin_ret mode fe _ cv.name)
          fun a ha => ha ▸ sameView_popped fe (.defnInfo cv v hint))
      (sameView_refl fe) fun fe3 h3 => ?_
    refine Returns.bind fun _ => ?_
    try dsimp only
    refine Returns.jp (Q := fun fe4 => IFEnv.SameView fe4 fe)
      (Returns.mono (checkByteOp_ret mode fe3 _ cv.name)
          fun a ha => ha ▸ SameView.trans (sameView_popped fe3 (.defnInfo cv v hint)) h3)
      h3 fun fe4 h4 => ?_
    refine Returns.bind fun _ => ?_
    try dsimp only
    refine Returns.jp (Q := fun fe5 => IFEnv.SameView fe5 fe)
      (Returns.mono (checkDivModPin_ret mode pins fe4 _ cv.name)
          fun a ha => ha ▸ SameView.trans (sameView_popped fe4 (.defnInfo cv v hint)) h4)
      h4 fun fe5 h5 => ?_
    refine Returns.bindR (checkOfListGate_ret mode pins fe5 _ cv.name) fun fe6 h6 => ?_
    refine Returns.pure ⟨fe6, _, ?_, rfl, rfl⟩
    rcases h6 with rfl | rfl
    · exact h5
    · exact SameView.trans (sameView_popped fe5 (.defnInfo cv v hint)) h5
  | thmDecl cv v =>
    unfold ConRon.Arena.checkDeclKind
    refine Returns.bind fun _ => ?_
    refine Returns.bindR (checkThmVal_ret mode fe cv v) fun ci hci => ?_
    subst hci
    exact Returns.pure ⟨fe, _, sameView_refl fe, rfl, rfl⟩
  | opaqueDecl cv v =>
    unfold ConRon.Arena.checkDeclKind
    refine Returns.bind fun _ => ?_
    refine Returns.bindR (checkOpaqueVal_ret mode fe cv v) fun ci hci => ?_
    subst hci
    refine Returns.bind fun _ => ?_
    dsimp only
    refine Returns.jp (Q := fun fe3 => IFEnv.SameView fe3 fe)
      (Returns.mono (checkReducePin_ret mode fe _ cv.name v)
          fun a ha => ha ▸ sameView_popped fe (.axiomInfo cv))
      (sameView_refl fe) fun fe3 h3 => ?_
    exact Returns.pure ⟨fe3, _, h3, rfl, rfl⟩
  | axiomDecl _ => exact absurd hv (by simp [isValueB])
  | indDecl _ _ => exact absurd hv (by simp [isValueB])
  | quotDecl _ _ => exact absurd hv (by simp [isValueB])

theorem checkDeclStep_shape (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (pd : IDeclaration)
    (hv : isValueB pd = true) : Returns (ConRon.Arena.checkDeclStep mode pins fe pd) (ValueShape pd fe) := by
  unfold ConRon.Arena.checkDeclStep ConRon.Arena.checkDecl
  refine Returns.bind fun _ => ?_
  refine Returns.bind fun _ => ?_
  refine Returns.bind fun _ => ?_
  refine Returns.bind fun _ => ?_
  refine Returns.bindR (checkDeclKind_shape mode pins fe pd hv) fun fe2 h2 => ?_
  refine Returns.bind fun _ => ?_
  refine Returns.bind fun _ => ?_
  refine Returns.bind fun _ => ?_
  exact Returns.ite (Returns.pure h2) (Returns.bind fun _ => Returns.fail)

/-! ## Persistence across the drop -/

/-- **A persistent index**: every constant it answers, every table it answers, and its literal names are
persistent handles (con-ron's `PersIFBase`, read through the lookups). -/
structure PersFE (fe : IFEnv) : Prop where
  find : ∀ n ci, fe.find? n = some ci → PersN n ∧ PersCI ci
  tbl : ∀ n t, fe.findTable? n = some t → PersN n ∧ PersProjTable t
  lits : PersNList fe.base.lits

/-- On a store with the scratch tier closed every denoting handle is persistent. -/
theorem ext_of_off {a b : EStore} (hwf : StoreWF a) (hoff : a.scratchOn = false) (hx : PExt a b) : Ext a b :=
  ⟨⟨⟨fun i n h => hx.lss.ls.ns i n (Frontend.PersN_of_denote hwf hoff h) h,
      fun i u h => hx.lss.ls.lvl i u (Frontend.PersL_of_denote hwf hoff h) h⟩,
    fun i us h => hx.lss.lst i us (PersLs_of_denote hwf hoff h) h⟩,
   fun i e h => hx.expr i e (Frontend.PersE_of_denote hwf hoff h) h⟩

theorem litsOK_some {b : IFBase} {st : EStore} (h : LitsOK b st) {n : NIdx} (hn : n ∈ b.lits) :
    ∃ x, denoteN st.ns n = some x := by
  have hm : denoteN st.ns n ∈ b.lits.map (denoteN st.ns) := List.mem_map_of_mem hn
  unfold LitsOK at h
  rw [h] at hm
  obtain ⟨x, -, hx⟩ := List.mem_map.mp hm
  exact ⟨x, hx.symm⟩

theorem persProjTable_of {st : EStore} (hwf : StoreWF st) (hoff : st.scratchOn = false) {t : IProjTable}
    {pt : ProjTable} (h : Frontend.denoteProjTable st t = some pt) : PersProjTable t := by
  rw [denoteProjTable_opt, opt2_eq_some_iff] at h
  obtain ⟨a, bs, ha, hbs, -⟩ := h
  rw [opt3_eq_some_iff] at ha
  obtain ⟨n1, l1, c1, h11, h12, h13, -⟩ := ha
  rw [denoteEArray_map, Option.map_eq_some_iff] at hbs
  obtain ⟨l, hl, -⟩ := hbs
  exact ⟨Frontend.PersN_of_denote hwf hoff h11, Frontend.PersNList_of_denote hwf hoff h12,
    Frontend.PersN_of_denote hwf hoff h13, Frontend.PersEList_of_denote hwf hoff hl⟩

/-- An index the invariant relates at a store with the scratch tier closed is persistent. -/
theorem persFE_of_off {env : Env} {fe : IFEnv} {s : AState} (hst : StateOK s) (hoff : s.store.scratchOn = false)
    (h : IFEnvOK env fe s) : PersFE fe where
  find n ci hf := by
    obtain ⟨nm, c, h1, h2, -⟩ := h.hit n ci hf
    exact ⟨Frontend.PersN_of_denote hst.wf hoff h1, Frontend.PersCI_of_denote hst.wf hoff h2⟩
  tbl n t hf := by
    obtain ⟨nm, pt, h1, h2, -, -⟩ := h.tblHit n t hf
    exact ⟨Frontend.PersN_of_denote hst.wf hoff h1, persProjTable_of hst.wf hoff h2⟩
  lits n hn := by
    obtain ⟨x, hx⟩ := litsOK_some h.lits hn
    exact Frontend.PersN_of_denote hst.wf hoff hx

/-- The index invariant across a persistent extension, at a persistent index. -/
theorem IFEnvOK.pmonoFE {env : Env} {fe : IFEnv} {s s' : AState} (h : IFEnvOK env fe s) (hp : PersFE fe)
    (hx : PExt s.store s'.store) : IFEnvOK env fe s' where
  hit n ci hf := by
    obtain ⟨nm, c, h1, h2, h3⟩ := h.hit n ci hf
    exact ⟨nm, c, denoteN_pext hx (hp.find n ci hf).1 h1, denoteCI_pext hx (hp.find n ci hf).2 h2, h3⟩
  cover nm c he := by
    obtain ⟨n, ci, h1, hf, h2⟩ := h.cover nm c he
    exact ⟨n, ci, denoteN_pext hx (hp.find n ci hf).1 h1, hf, denoteCI_pext hx (hp.find n ci hf).2 h2⟩
  tblHit n t hf := by
    obtain ⟨nm, pt, h1, h2, h3, h4⟩ := h.tblHit n t hf
    exact ⟨nm, pt, denoteN_pext hx (hp.tbl n t hf).1 h1, denoteProjTable_pext hx (hp.tbl n t hf).2 h2, h3, h4⟩
  tblCover nm pt he := by
    obtain ⟨n, t, h1, hf, h2⟩ := h.tblCover nm pt he
    exact ⟨n, t, denoteN_pext hx (hp.tbl n t hf).1 h1, hf, denoteProjTable_pext hx (hp.tbl n t hf).2 h2⟩
  flags := h.flags
  lits := by
    have h0 := h.lits
    unfold LitsOK at h0 ⊢
    rw [← h0]
    apply List.map_congr_left
    intro n hn
    obtain ⟨x, hx'⟩ := litsOK_some h.lits hn
    rw [hx', denoteN_pext hx (hp.lits n hn) hx']

theorem valueCI_pers {pd : IDeclaration} {ci : IConstantInfo} (hpd : PersDecl pd) (h : ValueCI pd ci) :
    PersN ci.name ∧ PersCI ci := by
  cases pd with
  | defnDecl cv v hint =>
    simp only [ValueCI] at h; subst h
    exact ⟨hpd.1.name, hpd⟩
  | thmDecl cv v =>
    simp only [ValueCI] at h; subst h
    exact ⟨hpd.1.name, hpd.1⟩
  | opaqueDecl cv v =>
    simp only [ValueCI] at h; subst h
    exact ⟨hpd.1.name, hpd.1⟩
  | axiomDecl _ => exact absurd h (by simp [ValueCI])
  | indDecl _ _ => exact absurd h (by simp [ValueCI])
  | quotDecl _ _ => exact absurd h (by simp [ValueCI])

/-- The index a value record hands on is persistent. -/
theorem persFE_shape {pd : IDeclaration} {fe fe' : IFEnv} (hp : PersFE fe) (hg : TblGate fe)
    (hpd : PersDecl pd) (h : ValueShape pd fe fe') : PersFE fe' := by
  obtain ⟨fe3, ci, hsv, rfl, hci⟩ := h
  obtain ⟨hn, hc⟩ := valueCI_pers hpd hci
  have hraw : ∀ n, (fe3.push ci).rawTable? n = fe.rawTable? n := by
    intro n
    rw [IFEnv.rawTable?_push]
    unfold IFEnv.rawTable?
    rw [hsv.tbls, hsv.base]
  refine ⟨fun n c hf => ?_, fun n t hf => ?_, ?_⟩
  · rw [IFEnv.find?_push] at hf
    by_cases e : (ci.name == n) = true
    · simp only [e, ↓reduceIte] at hf
      have := beq_iff_eq.mp e
      subst this
      exact ⟨hn, (Option.some.inj hf) ▸ hc⟩
    · simp only [e, Bool.false_eq_true, ↓reduceIte] at hf
      rw [hsv.find] at hf
      exact hp.find n c hf
  · have hr : (fe3.push ci).rawTable? n = some t := IFEnv.rawTable?_of_findTable? hf
    rw [hraw] at hr
    have hs : (fe.find? n).isSome = true := hg n t hr
    have hft : fe.findTable? n = some t := by
      unfold IFEnv.findTable?
      simp only [hs, ↓reduceIte]; exact hr
    exact hp.tbl n t hft
  · rw [IFEnv.push_base, hsv.base]; exact hp.lits

/-! ## The bracketed step -/

theorem requireOff_ok {s s' : AState} {u : Unit} (h : requireOff s = .ok (u, s')) :
    s.store.scratchOn = false ∧ s' = s := by
  unfold requireOff at h
  cases hs : s.store.scratchOn with
  | true => rw [hs] at h; exact nomatch h
  | false =>
    rw [hs] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, h.2.symm⟩

/-- **The bracketed step** on a record the port checks: con-ron's per-declaration output, and the invariant
at the pushed environment, across the scratch tier's drop. -/
theorem step_valueB
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {pd : IDeclaration} {d : Declaration}
    (hk : CoreSpec ConRon.Arena.checkFuel) (hind : IndSpec)
    (hok : SeqOK env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hd : Frontend.denoteDecl s.store pd = some d) (hval : IsChecked s.store.ns pd)
    (hrun : checkDeclStepB .verified pins fe pd s = .ok (fe', s')) :
    DeclOut pinsP env d s s' ∧ SeqOK (env.pushDelta (declConstants d) (declTables d)) fe' s' := by
  obtain ⟨u0, s0, h0, k0⟩ := AM.bind_ok hrun
  obtain ⟨hoff, e0⟩ := requireOff_ok h0
  rw [e0] at k0
  obtain ⟨u1, s1, h1, k1⟩ := AM.bind_ok k0
  obtain ⟨fe1, s2, h2, k2⟩ := AM.bind_ok k1
  obtain ⟨u3, s3, h3, k3⟩ := AM.bind_ok k2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok k3
  cases hv : isValueB pd with
  | false =>
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h1 h3
    obtain ⟨-, rfl⟩ := AM.pure_ok h1
    obtain ⟨-, rfl⟩ := AM.pure_ok h3
    exact step_value hk hind hok hpins hd hval h2
  | true =>
    simp only [hv, ↓reduceIte] at h1 h3
    have e1 : s1 = { s with store := s.store.enableScratch } := by
      simp only [openScratch, Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.symm
    subst e1
    have e3 : ConRon.Arena.dropScratch s2 =
        .ok ((), AState.mk s2.store.dropScratch s2.memos Caches.empty s2.pins) := rfl
    rw [e3] at h3
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨-, rfl⟩ := h3
    -- the opened state: a total extension, the scratch tier being closed at the boundary
    have hx : Ext s.store s.store.enableScratch :=
      ext_of_off hok.state.wf hoff (PExt.enterScratch hok.state.wf)
    have hok1 : SeqOK env fe { s with store := s.store.enableScratch } :=
      ⟨⟨EStore.enableScratch_wf hok.state.wf⟩, hok.pins.mono hx rfl, hok.ienv.mono hx, hok.envWF,
        hok.tblShape, hok.persPins.mono rfl, hok.coh, hok.gate⟩
    obtain ⟨hout, hseq2⟩ := step_value hk hind hok1 (PinsDenote.mono hx _ _ hpins)
      (Frontend.denoteDecl_ext hx hd) (isChecked_ext hx hval) h2
    -- what crosses the drop is persistent
    have hsh : ValueShape pd fe fe' := checkDeclStep_shape .verified pins fe pd hv _ _ _ h2
    have hpfe : PersFE fe' := persFE_shape (persFE_of_off hok.state hoff hok.ienv) hok.gate
      (Frontend.PersDecl_of_denote hok.state.wf hoff hd) hsh
    have hxd : PExt s2.store s2.store.dropScratch := PExt.dropScratch hout.state.wf
    refine ⟨⟨⟨EStore.dropScratch_wf hout.state.wf⟩,
        ext_of_off hok.state.wf hoff ((PExt.of_ext (hx.trans hout.ext)).trans hxd), hout.pins, hout.run⟩,
      ⟨⟨EStore.dropScratch_wf hout.state.wf⟩, hseq2.pins.pmono hseq2.persPins hxd rfl,
        IFEnvOK.pmonoFE hseq2.ienv hpfe hxd, hseq2.envWF, hseq2.tblShape, hseq2.persPins.mono rfl, hseq2.coh,
        hseq2.gate⟩⟩

/-! ## The bracketed fold -/

/-- **The bracketed fold from position `k`**: `seq_fold` at `checkDeclsBGo`. -/
theorem seq_foldB
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet}
    (hk : CoreSpec ConRon.Arena.checkFuel) (hind : IndSpec)
    {ds : List IDeclaration} {dsP : List Declaration} :
    ∀ m k (fe fe' : IFEnv) (s s' : AState), ds.length - k = m → k ≤ ds.length →
      (∀ pd ∈ ds, IsChecked s.store.ns pd) →
      SeqOK (ConLeche.streamEnv (dsP.take k)) fe s → PrefixOK pinsP dsP k →
      ((ConLeche.Cached.recsConsts (dsP.take k)).map (·.name)).Nodup →
      PinsDenote s.store pins pinsP → denoteDecls s.store ds = some dsP →
      checkDeclsBGo .verified pins fe (ds.drop k) s = .ok (fe', s') →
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
    rw [List.drop_eq_getElem_cons hlt, checkDeclsBGo] at hrun
    obtain ⟨fe1, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hout, hseq⟩ := step_valueB hk hind hok hpins hdk (hval _ (List.getElem_mem hlt)) h1
    obtain ⟨env', hF⟩ := hout.run
    obtain ⟨henv', hndD, hfr⟩ := kernelPushes pinsP hF
    obtain ⟨hstream, -⟩ := prefix_step hltP henv' hndD hfr hnd
    obtain ⟨hP', hnd'⟩ := PrefixOK.step (kernelPushes pinsP) hltP hP hF hnd
    have hseq' : SeqOK (ConLeche.streamEnv (dsP.take (k + 1))) fe1 s1 := by
      rw [hstream, henv']; exact hseq
    exact ih (k + 1) fe1 fe' s1 s' (by omega) (by omega) (fun pd h => isChecked_ext hout.ext (hval pd h)) hseq'
      hP' hnd' (PinsDenote.mono hout.ext _ _ hpins) (Frontend.denoteDecls_ext hout.ext _ _ hden) h2

/-- **The bracketed fold, bridged**: an accepting run of `checkDeclsPureB .verified` is an accepting run of
con-leche's pure fold on the stream the records denote (`seq_bridge` at the bracketed fold). -/
theorem seq_bridgeB
    (hk : CoreSpec ConRon.Arena.checkFuel) (hind : IndSpec)
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet}
    {ds : List IDeclaration} {dsP : List Declaration} {s s' : AState} {fe' : IFEnv}
    (hst : StateOK s) (hp : PinsOK s) (hpp : PersPins s)
    (hpins : PinsDenote s.store pins pinsP) (hden : denoteDecls s.store ds = some dsP)
    (hval : ∀ pd ∈ ds, IsChecked s.store.ns pd)
    (hrun : checkDeclsPureB .verified pins ds s = .ok (fe', s')) :
    ConLeche.checkDeclsPure .verified (ConLeche.pureOps .verified) pinsP dsP
      = .ok (ConLeche.streamEnv dsP) := by
  simp only [checkDeclsPureB, bind, StateT.bind, mkIFEnvLits_driver hp, Except.bind] at hrun
  have hP := seq_foldB (pinsP := pinsP) hk hind ds.length 0 _ fe' s s' (by simp) (by simp) hval
    (by rw [List.take_zero]; exact seqOK_start hst hp hpp) rfl
    (by simp [ConLeche.Cached.recsConsts]) hpins hden (by simpa using hrun)
  unfold PrefixOK at hP
  rw [List.take_of_length_le (Nat.le_refl _)] at hP
  exact hP

/-- `seq_bridgeB` with con-ron's Core-tier and inductive hypotheses discharged. -/
theorem seq_bridgeB'
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet}
    {ds : List IDeclaration} {dsP : List Declaration} {s s' : AState} {fe' : IFEnv}
    (hst : StateOK s) (hp : PinsOK s) (hpp : PersPins s)
    (hpins : PinsDenote s.store pins pinsP) (hden : denoteDecls s.store ds = some dsP)
    (hval : ∀ pd ∈ ds, IsChecked s.store.ns pd)
    (hrun : checkDeclsPureB .verified pins ds s = .ok (fe', s')) :
    ConLeche.checkDeclsPure .verified (ConLeche.pureOps .verified) pinsP dsP
      = .ok (ConLeche.streamEnv dsP) :=
  seq_bridgeB CoreSpec.of_core Inductives.indSpec_of_bridge hst hp hpp hpins hden hval hrun

/-! ## The pieces the Pancake fold composes -/

theorem checkDeclsBGo_cons_value (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (d : IDeclaration)
    (ds : List IDeclaration) (hv : isValueB d = true) :
    checkDeclsBGo mode pins fe (d :: ds) =
      requireOff >>= fun _ => openScratch >>= fun _ => checkDeclStep mode pins fe d >>= fun a =>
        ConRon.Arena.dropScratch >>= fun _ => checkDeclsBGo mode pins a ds := by
  simp only [checkDeclsBGo, checkDeclStepB, hv, ↓reduceIte, bind_assoc, pure_bind]

theorem checkDeclsBGo_cons_other (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) (d : IDeclaration)
    (ds : List IDeclaration) (hv : isValueB d = false) :
    checkDeclsBGo mode pins fe (d :: ds) =
      requireOff >>= fun _ => checkDeclStep mode pins fe d >>= fun a => checkDeclsBGo mode pins a ds := by
  simp only [checkDeclsBGo, checkDeclStepB, hv, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]

theorem bindOk {α β : Type} {m : AM α} {k : α → AM β} {s s1 : AState} {a : α} (h : m s = .ok (a, s1)) :
    (m >>= k) s = k a s1 := by
  rw [AM.bind_apply, h]; rfl

theorem stepB_value {mode : CheckMode} {pins : List INatOpPinSet} {fe a : IFEnv} {d : IDeclaration}
    {s s1 : AState} (hv : isValueB d = true) (hoff : s.store.scratchOn = false)
    (h : checkDeclStep mode pins fe d { s with store := s.store.enableScratch } = .ok (a, s1)) :
    checkDeclStepB mode pins fe d s = .ok (a, AState.mk s1.store.dropScratch s1.memos Caches.empty s1.pins) := by
  have e0 : requireOff s = .ok ((), s) := by simp [requireOff, hoff]
  simp only [checkDeclStepB, hv, ↓reduceIte]
  rw [bindOk e0, bindOk (rfl : openScratch s = .ok ((), { s with store := s.store.enableScratch })), bindOk h,
    bindOk (rfl : ConRon.Arena.dropScratch s1 = .ok ((), AState.mk s1.store.dropScratch s1.memos Caches.empty s1.pins))]
  rfl

theorem stepB_other {mode : CheckMode} {pins : List INatOpPinSet} {fe a : IFEnv} {d : IDeclaration}
    {s s1 : AState} (hv : isValueB d = false) (hoff : s.store.scratchOn = false)
    (h : checkDeclStep mode pins fe d s = .ok (a, s1)) : checkDeclStepB mode pins fe d s = .ok (a, s1) := by
  have e0 : requireOff s = .ok ((), s) := by simp [requireOff, hoff]
  simp only [checkDeclStepB, hv, Bool.false_eq_true, ↓reduceIte]
  rw [bindOk e0, bindOk (rfl : (pure () : AM Unit) s = .ok ((), s)), bindOk h,
    bindOk (rfl : (pure () : AM Unit) s1 = .ok ((), s1))]
  rfl

/-- The total extension a boundary's opening is. -/
theorem ext_open {s : AState} (hst : StateOK s) (hoff : s.store.scratchOn = false) :
    Ext s.store s.store.enableScratch :=
  ext_of_off hst.wf hoff (PExt.enterScratch hst.wf)

/-- The invariant between records at the opened state. -/
theorem seqOK_open {env : Env} {fe : IFEnv} {s : AState} (hok : SeqOK env fe s) (hoff : s.store.scratchOn = false) :
    SeqOK env fe { s with store := s.store.enableScratch } :=
  have hx := ext_open hok.state hoff
  ⟨⟨EStore.enableScratch_wf hok.state.wf⟩, hok.pins.mono hx rfl, hok.ienv.mono hx, hok.envWF,
    hok.tblShape, hok.persPins.mono rfl, hok.coh, hok.gate⟩

/-- The index a value record's step hands on, from a boundary, is persistent. -/
theorem persFE_after {env : Env} {fe a : IFEnv} {s s1 : AState} {pd : IDeclaration} {d : Declaration}
    {mode : CheckMode} {pins : List INatOpPinSet} (hok : SeqOK env fe s) (hoff : s.store.scratchOn = false)
    (hd : Frontend.denoteDecl s.store pd = some d) (hv : isValueB pd = true)
    (h : checkDeclStep mode pins fe pd { s with store := s.store.enableScratch } = .ok (a, s1)) : PersFE a :=
  persFE_shape (persFE_of_off hok.state hoff hok.ienv) hok.gate (Frontend.PersDecl_of_denote hok.state.wf hoff hd)
    (checkDeclStep_shape mode pins fe pd hv _ _ _ h)

end ConPanqueque.Bridge
