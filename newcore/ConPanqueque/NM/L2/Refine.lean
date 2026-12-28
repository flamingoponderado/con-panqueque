import ConPanqueque.NM.L2.Record

/-!
# NM/L2/Refine: data refinement of the flat machine, generically (U8, L2b)

L2b is the flat machine L2a on a packed state (`L2-ARCH.md` 2.3).  This file is the part of
that refinement that does not depend on what the packed state is:

* `MP σ`, `KP σ`: the monads of L2a (`M`, `K`) over a state type `σ`, without the ghost
  snapshot lists of `K`.
* `Ref R f' f`, `RefK R c' c`: a packed computation REFINES an L2a computation over a
  representation relation `R : σ → State → Prop`: from related states, a packed run that
  returns (`ok`, or `out` for a spent probe budget) is an L2a run that returns the SAME result,
  to related states.  Failures of the packed side claim nothing (decision 5: the packed
  machine may stop where L2a goes on, at a capacity).
* `RefT`: the same with fault-freedom (a packed failure is a capacity, or L2a fails too);
  `RefT.ref`, `RefT.complete`.
* The congruence rules: `Ref.pure`, `Ref.bind`, `Ref.read`, `Ref.branch`; `RefK.pure`,
  `RefK.bind`, `RefK.fail`, `RefK.read`, `RefK.lift`, `RefK.hook`, `RefK.snap`, `RefK.probe`,
  `RefK.branch`.
* **`Prog`, `Prog.ref`: the generic refinement theorem.**  A program over a signature of
  primitive operations (a free monad with failure and the probe handler) is run on the flat
  state (`Prog.run`, with the L2a meaning of each primitive) and on a packed state
  (`Prog.runP`, with the packed implementations).  If every primitive refines, every program
  refines: nothing is proved per function.  An L2a function is covered once it is exhibited as
  `Prog.run` of a program (`IsProg`; closed under the monad operations, the probe handler and
  state-dependent choice through a read primitive: `IsProg.bind`, …).
* `RunP`, **`run2_of_runP`**: a stream accepted by a packed driver whose boundaries, records
  and queries refine those of the flat driver is a stream accepted by the flat driver.
* `PMach`, `PMach.OK`, **`nm_modelL2b`**: a packed machine (a state type with a representation
  relation, `nm_check` at given fuels, the per-record reset, the boundary, the queries) whose
  entry points refine the flat machine's accepts only streams that have a model and no
  constant of type `False`.  `PMach.ofProg`, `PMach.recP_of_prog`: the machine of a program,
  whose refinement is `Prog.ref`.
-/

namespace NM.L2
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w

/-! ## The packed monads -/

/-- Packed computations on the stores (`M` over a state type `σ`). -/
abbrev MP (σ α : Type) := σ → Except Err (α × σ)

/-- The outcome of a packed stateful computation (`Res` without the ghost snapshots). -/
inductive ResP (σ α : Type) where
  | ok (a : α) (p : σ)
  | out (p : σ)
  | err (e : Err)

/-- Packed stateful computations (`K` over a state type `σ`). -/
def KP (σ α : Type) : Type := σ → ResP σ α

namespace KP
variable {σ α β : Type}

protected def pure (a : α) : KP σ α := fun p => .ok a p

protected def bind (x : KP σ α) (f : α → KP σ β) : KP σ β := fun p =>
  match x p with
  | .ok a p1 => f a p1
  | .out p1 => .out p1
  | .err e => .err e

instance : Monad (KP σ) where
  pure := KP.pure
  bind := KP.bind

def fail (e : Err) : KP σ α := fun _ => .err e

def lift (m : MP σ α) : KP σ α := fun p =>
  match m p with
  | .ok (a, p') => .ok a p'
  | .error e => .err e

def read (g : σ → α) : KP σ α := fun p => .ok (g p) p

def probe (c : KP σ α) : KP σ (Option α) := fun p =>
  match c p with
  | .ok a p' => .ok (some a) p'
  | .out p' => .ok none p'
  | .err e => .err e

end KP

/-! ## Refinement -/

section Ref
variable {σ α β : Type} {R : σ → State → Prop}

/-- **A packed store computation refines an L2a one**: a packed run that returns is an L2a run
with the same result, to related states. -/
def Ref (R : σ → State → Prop) (f' : MP σ α) (f : M α) : Prop :=
  ∀ p s, R p s → ∀ r p', f' p = .ok (r, p') → ∃ s', f s = .ok (r, s') ∧ R p' s'

/-- **The same for the stateful machine**: `ok` to `ok`, `out` to `out`, with some ghost
segment on the L2a side. -/
def RefK (R : σ → State → Prop) (c' : KP σ α) (c : K α) : Prop :=
  ∀ p s, R p s →
    (∀ a p', c' p = .ok a p' → ∃ s' seg, c s = .ok a s' seg ∧ R p' s') ∧
    (∀ p', c' p = .out p' → ∃ s' seg, c s = .out s' seg ∧ R p' s')

/-- **Total refinement** (the form with fault-freedom): from related states the packed
computation returns what the L2a one returns, to related states; where it fails, either the
failure is a capacity (`Err.cap`: the packed machine may stop where L2a goes on, decision 5,
and it stops with this error and no other) or L2a fails too. -/
def RefT (R : σ → State → Prop) (f' : MP σ α) (f : M α) : Prop :=
  ∀ p s, R p s →
    (∀ r p', f' p = .ok (r, p') → ∃ s', f s = .ok (r, s') ∧ R p' s') ∧
    (∀ e, f' p = .error e → e = .cap ∨ ∃ e', f s = .error e')

theorem RefT.ref {f' : MP σ α} {f : M α} (h : RefT R f' f) : Ref R f' f :=
  fun p s hR => (h p s hR).1

/-- Where L2a returns, the packed computation returns the same or stops at a capacity. -/
theorem RefT.complete {f' : MP σ α} {f : M α} (h : RefT R f' f) {p : σ} {s s' : State} {r : α}
    (hR : R p s) (hf : f s = .ok (r, s')) :
    (∃ p', f' p = .ok (r, p') ∧ R p' s') ∨ f' p = .error .cap := by
  cases hp : f' p with
  | ok x =>
    obtain ⟨r', p'⟩ := x
    obtain ⟨s'', hs, hR'⟩ := (h p s hR).1 r' p' hp
    rw [hf] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hs)
    exact .inl ⟨p', rfl, hR'⟩
  | error e =>
    rcases (h p s hR).2 e hp with rfl | ⟨e', he'⟩
    · exact .inr rfl
    · rw [hf] at he'; exact nomatch he'

theorem Ref.pure (a : α) : Ref R (fun p => .ok (a, p) : MP σ α) (fun s => .ok (a, s)) := by
  intro p s hR r p' h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨s, rfl, hR⟩

theorem Ref.bind {f' : MP σ α} {f : M α} {g' : α → MP σ β} {g : α → M β}
    (h1 : Ref R f' f) (h2 : ∀ a, Ref R (g' a) (g a)) :
    Ref R (fun p => f' p >>= fun x => g' x.1 x.2) (fun s => f s >>= fun x => g x.1 x.2) := by
  intro p s hR r p' h
  obtain ⟨⟨a, p1⟩, e1, e2⟩ := ebind_ok.mp h
  obtain ⟨s1, hs1, hR1⟩ := h1 p s hR a p1 e1
  obtain ⟨s2, hs2, hR2⟩ := h2 a p1 s1 hR1 r p' e2
  exact ⟨s2, ebind_ok.mpr ⟨(a, s1), hs1, hs2⟩, hR2⟩

/-- A read: the packed side computes from its own state what L2a reads from the flat one. -/
theorem Ref.read {g' : σ → α} {g : State → α} (h : ∀ p s, R p s → g' p = g s) :
    Ref R (fun p => .ok (g' p, p) : MP σ α) (fun s => .ok (g s, s)) := by
  intro p s hR r p' hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
  exact ⟨s, by rw [h p s hR], hR⟩

/-- State-dependent choice (the direct style of the L2a texts, `fun s => F (g s) s`): the two
sides read the same datum and continue with refining computations. -/
theorem Ref.branch {γ : Type} {g' : σ → γ} {g : State → γ} {F' : γ → MP σ α} {F : γ → M α}
    (hg : ∀ p s, R p s → g' p = g s) (hF : ∀ c, Ref R (F' c) (F c)) :
    Ref R (fun p => F' (g' p) p) (fun s => F (g s) s) := by
  intro p s hR r p' hp
  have hp' : F' (g' p) p = .ok (r, p') := hp
  rw [hg p s hR] at hp'
  exact hF (g s) p s hR r p' hp'

theorem RefK.pure (a : α) : RefK R (Pure.pure a : KP σ α) (Pure.pure a : K α) := by
  intro p s hR
  refine ⟨fun b p' h => ?_, fun p' h => nomatch h⟩
  obtain ⟨rfl, rfl⟩ : a = b ∧ p = p' := by
    have h' : (ResP.ok a p : ResP σ α) = .ok b p' := h
    cases h'; exact ⟨rfl, rfl⟩
  exact ⟨s, [], rfl, hR⟩

/-- A packed computation that fails refines anything. -/
theorem RefK.fail (e : Err) (c : K α) : RefK R (KP.fail e : KP σ α) c :=
  fun _ _ _ => ⟨fun _ _ h => (nomatch h), fun _ h => nomatch h⟩

theorem RefK.bind {c' : KP σ α} {c : K α} {f' : α → KP σ β} {f : α → K β}
    (h1 : RefK R c' c) (h2 : ∀ a, RefK R (f' a) (f a)) : RefK R (c' >>= f') (c >>= f) := by
  intro p s hR
  have hb' : (c' >>= f') p = (match c' p with
      | .ok a p1 => f' a p1
      | .out p1 => .out p1
      | .err e => .err e) := rfl
  have hb : (c >>= f) s = (match c s with
      | .ok a s1 seg1 =>
        match f a s1 with
        | .ok b s2 seg2 => .ok b s2 (seg1 ++ seg2)
        | .out s2 seg2 => .out s2 (seg1 ++ seg2)
        | .err e => .err e
      | .out s1 seg1 => .out s1 seg1
      | .err e => .err e) := rfl
  rw [hb', hb]
  cases h : c' p with
  | err e => exact ⟨fun _ _ h' => (nomatch h'), fun _ h' => nomatch h'⟩
  | out p1 =>
    obtain ⟨s1, seg1, hs1, hR1⟩ := (h1 p s hR).2 p1 h
    rw [hs1]
    refine ⟨fun _ _ h' => (nomatch h'), fun p' h' => ?_⟩
    obtain rfl : p1 = p' := by cases h'; rfl
    exact ⟨s1, seg1, rfl, hR1⟩
  | ok a p1 =>
    obtain ⟨s1, seg1, hs1, hR1⟩ := (h1 p s hR).1 a p1 h
    rw [hs1]
    dsimp only
    refine ⟨fun b p' h' => ?_, fun p' h' => ?_⟩
    · obtain ⟨s2, seg2, hs2, hR2⟩ := (h2 a p1 s1 hR1).1 b p' h'
      exact ⟨s2, seg1 ++ seg2, by rw [hs2], hR2⟩
    · obtain ⟨s2, seg2, hs2, hR2⟩ := (h2 a p1 s1 hR1).2 p' h'
      exact ⟨s2, seg1 ++ seg2, by rw [hs2], hR2⟩

theorem RefK.read {g' : σ → α} {g : State → α} (h : ∀ p s, R p s → g' p = g s) :
    RefK R (KP.read g') (K.read g) := by
  intro p s hR
  refine ⟨fun a p' hp => ?_, fun p' hp => nomatch hp⟩
  obtain ⟨rfl, rfl⟩ : g' p = a ∧ p = p' := by
    have h' : (ResP.ok (g' p) p : ResP σ α) = .ok a p' := hp
    cases h'; exact ⟨rfl, rfl⟩
  exact ⟨s, [], by rw [h p s hR]; rfl, hR⟩

theorem RefK.lift {m' : MP σ α} {m : M α} (h : Ref R m' m) : RefK R (KP.lift m') (K.lift m) := by
  intro p s hR
  unfold KP.lift K.lift
  cases hm : m' p with
  | error e => exact ⟨fun _ _ h' => (nomatch h'), fun _ h' => nomatch h'⟩
  | ok x =>
    obtain ⟨a, p1⟩ := x
    obtain ⟨s1, hs1, hR1⟩ := h p s hR a p1 hm
    rw [hs1]
    refine ⟨fun b p' h' => ?_, fun p' h' => nomatch h'⟩
    obtain ⟨rfl, rfl⟩ : a = b ∧ p1 = p' := by cases h'; exact ⟨rfl, rfl⟩
    exact ⟨s1, [], rfl, hR1⟩

/-- The origin hook: the packed side has no snapshot to take. -/
theorem RefK.hook {m' : MP σ α} {m : M α} (h : Ref R m' m) : RefK R (KP.lift m') (K.hook m) := by
  intro p s hR
  unfold KP.lift K.hook
  cases hm : m' p with
  | error e => exact ⟨fun _ _ h' => (nomatch h'), fun _ h' => nomatch h'⟩
  | ok x =>
    obtain ⟨a, p1⟩ := x
    obtain ⟨s1, hs1, hR1⟩ := h p s hR a p1 hm
    rw [hs1]
    refine ⟨fun b p' h' => ?_, fun p' h' => nomatch h'⟩
    obtain ⟨rfl, rfl⟩ : a = b ∧ p1 = p' := by cases h'; exact ⟨rfl, rfl⟩
    exact ⟨s1, [absOrg s1], rfl, hR1⟩

/-- A policy point of L1 is nothing on the packed side. -/
theorem RefK.snap : RefK R (Pure.pure () : KP σ Unit) K.snap := by
  intro p s hR
  refine ⟨fun b p' h => ?_, fun p' h => nomatch h⟩
  obtain rfl : p = p' := by
    have h' : (ResP.ok () p : ResP σ Unit) = .ok b p' := h
    cases h'; rfl
  exact ⟨s, [absOrg s], rfl, hR⟩

theorem RefK.probe {c' : KP σ α} {c : K α} (h : RefK R c' c) :
    RefK R (KP.probe c') (K.probe c) := by
  intro p s hR
  unfold KP.probe K.probe
  cases hc : c' p with
  | err e => exact ⟨fun _ _ h' => (nomatch h'), fun _ h' => nomatch h'⟩
  | out p1 =>
    obtain ⟨s1, seg1, hs1, hR1⟩ := (h p s hR).2 p1 hc
    rw [hs1]
    refine ⟨fun b p' h' => ?_, fun p' h' => nomatch h'⟩
    obtain ⟨rfl, rfl⟩ : none = b ∧ p1 = p' := by cases h'; exact ⟨rfl, rfl⟩
    exact ⟨s1, seg1, rfl, hR1⟩
  | ok a p1 =>
    obtain ⟨s1, seg1, hs1, hR1⟩ := (h p s hR).1 a p1 hc
    rw [hs1]
    refine ⟨fun b p' h' => ?_, fun p' h' => nomatch h'⟩
    obtain ⟨rfl, rfl⟩ : some a = b ∧ p1 = p' := by cases h'; exact ⟨rfl, rfl⟩
    exact ⟨s1, seg1, rfl, hR1⟩

/-- State-dependent choice for the stateful machine. -/
theorem RefK.branch {γ : Type} {g' : σ → γ} {g : State → γ} {F' : γ → KP σ α} {F : γ → K α}
    (hg : ∀ p s, R p s → g' p = g s) (hF : ∀ c, RefK R (F' c) (F c)) :
    RefK R (fun p => F' (g' p) p) (fun s => F (g s) s) := by
  intro p s hR
  have e : F' (g' p) = F' (g s) := by rw [hg p s hR]
  have h1 := hF (g s) p s hR
  rw [← e] at h1
  exact h1

end Ref

/-! ## Programs over primitive operations: the generic refinement theorem -/

/-- **A program over a signature of primitives** (`ι`: the primitives, `ar i`: the type of the
result of `i`): return, failure, a primitive followed by a continuation, and the probe handler
(`K.probe`: a spent budget inside `t` is the answer `none`).  A function with a fuel is a
family of programs. -/
inductive Prog (ι : Type) (ar : ι → Type) : Type → Type 1 where
  | ret {α : Type} (a : α) : Prog ι ar α
  | fail {α : Type} (e : Err) : Prog ι ar α
  | op {α : Type} (i : ι) (k : ar i → Prog ι ar α) : Prog ι ar α
  | probe {α β : Type} (t : Prog ι ar β) (k : Option β → Prog ι ar α) : Prog ι ar α

namespace Prog
variable {ι : Type} {ar : ι → Type} {σ : Type}

/-- The program on the flat state: each primitive has its L2a meaning. -/
def run (sem : (i : ι) → K (ar i)) : {α : Type} → Prog ι ar α → K α
  | _, .ret a => Pure.pure a
  | _, .fail e => K.fail e
  | _, .op i k => sem i >>= fun a => (k a).run sem
  | _, .probe t k => K.probe (t.run sem) >>= fun o => (k o).run sem

/-- The program on a packed state: each primitive has its packed implementation. -/
def runP (semP : (i : ι) → KP σ (ar i)) : {α : Type} → Prog ι ar α → KP σ α
  | _, .ret a => Pure.pure a
  | _, .fail e => KP.fail e
  | _, .op i k => semP i >>= fun a => (k a).runP semP
  | _, .probe t k => KP.probe (t.runP semP) >>= fun o => (k o).runP semP

/-- **The generic refinement theorem**: if every primitive refines, every program refines. -/
theorem ref {R : σ → State → Prop} {sem : (i : ι) → K (ar i)} {semP : (i : ι) → KP σ (ar i)}
    (h : ∀ i, RefK R (semP i) (sem i)) :
    ∀ {α : Type} (t : Prog ι ar α), RefK R (t.runP semP) (t.run sem)
  | _, .ret a => RefK.pure a
  | _, .fail e => RefK.fail e _
  | _, .op i k => RefK.bind (h i) fun a => ref h (k a)
  | _, .probe t k => RefK.bind (RefK.probe (ref h t)) fun o => ref h (k o)

/-- Sequencing of programs. -/
def bind : {α β : Type} → Prog ι ar α → (α → Prog ι ar β) → Prog ι ar β
  | _, _, .ret a, f => f a
  | _, _, .fail e, _ => .fail e
  | _, _, .op i k, f => .op i fun a => (k a).bind f
  | _, _, .probe t k, f => .probe t fun o => (k o).bind f

end Prog

/-- **An L2a computation is a program over the primitives `sem`.** -/
def IsProg {ι : Type} {ar : ι → Type} (sem : (i : ι) → K (ar i)) {α : Type} (c : K α) : Prop :=
  ∃ t : Prog ι ar α, t.run sem = c

namespace IsProg
variable {ι : Type} {ar : ι → Type} {sem : (i : ι) → K (ar i)} {α β : Type}

theorem pure (a : α) : IsProg sem (Pure.pure a : K α) := ⟨.ret a, rfl⟩

theorem fail (e : Err) : IsProg sem (K.fail e : K α) := ⟨.fail e, rfl⟩

theorem prim (i : ι) : IsProg sem (sem i) := by
  refine ⟨.op i .ret, ?_⟩
  funext s
  show (sem i >>= fun a => (Pure.pure a : K (ar i))) s = sem i s
  show K.bind (sem i) K.pure s = sem i s
  unfold K.bind K.pure
  cases sem i s <;> simp

/-- A primitive, then a continuation that is a program for every result (state-dependent
choice is a read primitive followed by the branches). -/
theorem op (i : ι) {f : ar i → K α} (h : ∀ a, IsProg sem (f a)) : IsProg sem (sem i >>= f) :=
  ⟨.op i fun a => Classical.choose (h a), by
    show (sem i >>= fun a => (Classical.choose (h a)).run sem) = _
    congr 1; funext a; exact Classical.choose_spec (h a)⟩

theorem probe {c : K β} {f : Option β → K α} (hc : IsProg sem c) (h : ∀ o, IsProg sem (f o)) :
    IsProg sem (K.probe c >>= f) := by
  obtain ⟨t, rfl⟩ := hc
  exact ⟨.probe t fun o => Classical.choose (h o), by
    show (K.probe (t.run sem) >>= fun o => (Classical.choose (h o)).run sem) = _
    congr 1; funext o; exact Classical.choose_spec (h o)⟩

end IsProg

/-- **A program refines on every packed state whose primitives refine**: the packed text of an
L2a computation that is a program needs no proof of its own. -/
theorem IsProg.refines {ι : Type} {ar : ι → Type} {sem : (i : ι) → K (ar i)} {σ : Type}
    {R : σ → State → Prop} {semP : (i : ι) → KP σ (ar i)} (h : ∀ i, RefK R (semP i) (sem i))
    {α : Type} {c : K α} (hc : IsProg sem c) : ∃ c' : KP σ α, RefK R c' c ∧
      ∃ t : Prog ι ar α, c' = t.runP semP := by
  obtain ⟨t, rfl⟩ := hc
  exact ⟨t.runP semP, Prog.ref h t, t, rfl⟩

/-! ## The packed driver -/

/-- **A stream accepted by a packed driver** (`Run2` over a packed state, without the ghost
segments): `B` the boundary before a record or a query, `RP` a theorem or definition record,
`QP` the engine queries of the other record kinds, `TP` an axiom's type. -/
inductive RunP {σ : Type} (B : σ → σ → Prop)
    (RP : Env → σ → σ → ConstantVal → Expr → Bool → Prop) (QP : Env → σ → Declaration → Env → σ → Prop)
    (TP : Env → σ → σ → Expr → Prop) (pins : List NatOpPinSet) : Env → σ → List Declaration → Env → Prop
  | nil {env : Env} {p : σ} : RunP B RP QP TP pins env p [] env
  | old {env env₁ env₂ : Env} {p : σ} {d : Declaration} {ds : List Declaration} :
      checkDecl .verified (pureOps .verified) pins env d = .ok env₁ →
      RunP B RP QP TP pins env₁ p ds env₂ → RunP B RP QP TP pins env p (d :: ds) env₂
  | thm {env env₂ : Env} {p p₀ p₁ : σ} {cv : ConstantVal} {value : Expr}
      {ds : List Declaration} :
      B p p₀ → RP env p₀ p₁ cv value true →
      RunP B RP QP TP pins (env.consC (thmC cv)) p₁ ds env₂ →
      RunP B RP QP TP pins env p (.thmDecl cv value :: ds) env₂
  | defn {env env₂ : Env} {p p₀ p₁ : σ} {cv : ConstantVal} {value : Expr}
      {hint : ReducibilityHint} {ds : List Declaration} :
      B p p₀ → RP env p₀ p₁ cv value false →
      RunP B RP QP TP pins (env.consC (defnC cv value hint)) p₁ ds env₂ →
      RunP B RP QP TP pins env p (.defnDecl cv value hint :: ds) env₂
  | facts {env env₁ env₂ : Env} {p : σ} {d : Declaration} {ds : List Declaration} :
      DeclFacts env d env₁ → RunP B RP QP TP pins env₁ p ds env₂ →
      RunP B RP QP TP pins env p (d :: ds) env₂
  | opq {env env₂ : Env} {p p₀ p₁ : σ} {cv : ConstantVal} {value : Expr}
      {ds : List Declaration} :
      B p p₀ → RP env p₀ p₁ cv value false → cv.name ∉ ConLeche.reduceOpNames →
      RunP B RP QP TP pins (env.consC (.axiomInfo cv)) p₁ ds env₂ →
      RunP B RP QP TP pins env p (.opaqueDecl cv value :: ds) env₂
  | axm {env env₂ : Env} {p p₀ p₁ : σ} {cv : ConstantVal} {ds : List Declaration} :
      B p p₀ → TP env p₀ p₁ cv.type → HeaderGuards env cv → AxOk env cv →
      RunP B RP QP TP pins (env.consC (.axiomInfo cv)) p₁ ds env₂ →
      RunP B RP QP TP pins env p (.axiomDecl cv :: ds) env₂
  | skip {env env₂ : Env} {p p₀ p₁ : σ} {cv : ConstantVal} {ds : List Declaration} :
      B p p₀ → TP env p₀ p₁ cv.type → cv.name = ConLeche.sorryAxName →
      RunP B RP QP TP pins env p₁ ds env₂ →
      RunP B RP QP TP pins env p (.axiomDecl cv :: ds) env₂
  | oth {env env₁ env₂ : Env} {p p₁ : σ} {d : Declaration} {ds : List Declaration} :
      QP env p d env₁ p₁ → RunP B RP QP TP pins env₁ p₁ ds env₂ →
      RunP B RP QP TP pins env p (d :: ds) env₂

/-- **A packed run is a flat run**, where the boundary, the records and the queries of the
packed driver refine those of the flat driver over the representation relation. -/
theorem run2_of_runP {σ : Type} {Rp : σ → State → Prop} {B : σ → σ → Prop}
    {RP : Env → σ → σ → ConstantVal → Expr → Bool → Prop} {QP : Env → σ → Declaration → Env → σ → Prop}
    {R : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop}
    {Q : Env → State → Declaration → Env → State → List (List Snap) → Prop}
    {TP : Env → σ → σ → Expr → Prop}
    {T : Env → State → State → Expr → List Snap → Prop} {pins : List NatOpPinSet}
    (hB : ∀ p p' s, Rp p s → B p p' → ∃ s', Bnd s s' ∧ Rp p' s')
    (hR : ∀ env p p' s cv v b, Rp p s → RP env p p' cv v b →
      ∃ s' seg, R env s s' cv v b seg ∧ Rp p' s')
    (hQ : ∀ env p d env₁ p' s, Rp p s → QP env p d env₁ p' →
      ∃ s' L, Q env s d env₁ s' L ∧ Rp p' s')
    (hT : ∀ env p p' s ty, Rp p s → TP env p p' ty → ∃ s' seg, T env s s' ty seg ∧ Rp p' s')
    {env env' : Env} {p : σ} {ds : List Declaration} (h : RunP B RP QP TP pins env p ds env') :
    ∀ s, Rp p s → ∃ L, Run2 R Q T pins env s ds env' L := by
  induction h with
  | nil => exact fun s _ => ⟨[], .nil⟩
  | old hd _ ih =>
    intro s hs
    obtain ⟨L, hL⟩ := ih s hs
    exact ⟨L, .old hd hL⟩
  | thm hb hr _ ih =>
    intro s hs
    obtain ⟨s0, hb0, hs0⟩ := hB _ _ s hs hb
    obtain ⟨s1, seg, hr1, hs1⟩ := hR _ _ _ s0 _ _ _ hs0 hr
    obtain ⟨L, hL⟩ := ih s1 hs1
    exact ⟨seg :: L, .thm hb0 hr1 hL⟩
  | defn hb hr _ ih =>
    intro s hs
    obtain ⟨s0, hb0, hs0⟩ := hB _ _ s hs hb
    obtain ⟨s1, seg, hr1, hs1⟩ := hR _ _ _ s0 _ _ _ hs0 hr
    obtain ⟨L, hL⟩ := ih s1 hs1
    exact ⟨seg :: L, .defn hb0 hr1 hL⟩
  | facts hd _ ih =>
    intro s hs
    obtain ⟨L, hL⟩ := ih s hs
    exact ⟨L, .facts hd hL⟩
  | opq hb hr hn _ ih =>
    intro s hs
    obtain ⟨s0, hb0, hs0⟩ := hB _ _ s hs hb
    obtain ⟨s1, seg, hr1, hs1⟩ := hR _ _ _ s0 _ _ _ hs0 hr
    obtain ⟨L, hL⟩ := ih s1 hs1
    exact ⟨seg :: L, .opq hb0 hr1 hn hL⟩
  | axm hb hr g hok _ ih =>
    intro s hs
    obtain ⟨s0, hb0, hs0⟩ := hB _ _ s hs hb
    obtain ⟨s1, seg, hr1, hs1⟩ := hT _ _ _ s0 _ hs0 hr
    obtain ⟨L, hL⟩ := ih s1 hs1
    exact ⟨seg :: L, .axm hb0 hr1 g hok hL⟩
  | skip hb hr hn _ ih =>
    intro s hs
    obtain ⟨s0, hb0, hs0⟩ := hB _ _ s hs hb
    obtain ⟨s1, seg, hr1, hs1⟩ := hT _ _ _ s0 _ hs0 hr
    obtain ⟨L, hL⟩ := ih s1 hs1
    exact ⟨seg :: L, .skip hb0 hr1 hn hL⟩
  | oth hq _ ih =>
    intro s hs
    obtain ⟨s1, L', hq1, hs1⟩ := hQ _ _ _ _ _ s hs hq
    obtain ⟨L, hL⟩ := ih s1 hs1
    exact ⟨L' ++ L, .oth hq1 hL⟩

section Mach
variable (ops : AtomOps) (io : InstOps) (li : LitOps) (lo : LvlOps) (cmp : LvlCmp)

/-- **`nm_check` of the flat machine** at the fuels `k` (of `eval`), `n` and the level `j` of
the tower: the computation `Rec2` runs. -/
def machRec (k j n tn vn : Nat) (isThm : Bool) : K Bool :=
  engineRecord2 ops cmp k
    (infer2 ops lo (leaf2 ops lo)
      (orcOf ops io li (partsOf ops io li lo cmp k) k
        (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
      ((partsOf ops io li lo cmp k).arms
        (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k n)
    (whnf2 ops
      (steps ops io li
        ((partsOf ops io li lo cmp k).sub
          (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k) n)
    (check2 ops lo (leaf2 ops lo)
      (orcOf ops io li (partsOf ops io li lo cmp k) k
        (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
      ((partsOf ops io li lo cmp k).arms
        (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k (n + 1))
    tn vn isThm

/-- **The sort of an axiom's type** on the flat machine: the computation `Ty2` runs. -/
def machTy (k j n tn : Nat) : K Nat :=
  engineTy2
    (infer2 ops lo (leaf2 ops lo)
      (orcOf ops io li (partsOf ops io li lo cmp k) k
        (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j))
      ((partsOf ops io li lo cmp k).arms
        (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k n)
    (whnf2 ops
      (steps ops io li
        ((partsOf ops io li lo cmp k).sub
          (orcAt2 ops io li lo (partsOf ops io li lo cmp k) k j)) k) n)
    tn

/-- **A packed machine**: a state type, what a packed state represents, and the entry points
of the driver: `nm_check` at given fuels, the per-record reset (`recStart`), the boundary
(`nm_boundary`), the engine queries of the other record kinds. -/
structure PMach (σ : Type) where
  Rep : σ → State → Prop
  recP : (k j n tn vn : Nat) → Bool → KP σ Bool
  tyP : (k j n tn : Nat) → KP σ Nat
  start : σ → σ
  bnd : σ → σ → Prop
  oth : Env → σ → Declaration → Env → σ → Prop

/-- **What a packed machine owes the flat machine**: each entry point refines.  `recP` is the
only field about the engine; for a machine given as a program over primitives it is
`Prog.ref` (`PMach.recP_of_prog`). -/
structure PMach.OK {σ : Type} (pm : PMach σ) (V : Type w) [SetTheory V] : Prop where
  recP : ∀ k j n tn vn b, RefK pm.Rep (pm.recP k j n tn vn b) (machRec ops io li lo cmp k j n tn vn b)
  tyP : ∀ k j n tn, RefK pm.Rep (pm.tyP k j n tn) (machTy ops io li lo cmp k j n tn)
  start : ∀ p s, pm.Rep p s → pm.Rep (pm.start p) (recStart s)
  bnd : ∀ p p' s, pm.Rep p s → pm.bnd p p' → ∃ s', Bnd s s' ∧ pm.Rep p' s'
  oth : ∀ env p d env₁ p' s, pm.Rep p s → pm.oth env p d env₁ p' →
    ∃ s' L, Oth2 V env s d env₁ s' L ∧ pm.Rep p' s'

/-- **One theorem or definition record accepted by a packed machine**: the guards of the front
door; what the packed state represents holds the constant table of the environment and nodes
for the type and the value (the ingest's obligation, stated through `Rep`); and the packed
`nm_check` returns `true` from the state the per-record reset leaves. -/
def RecP {σ : Type} (pm : PMach σ) (env : Env) (p p' : σ) (cv : ConstantVal) (value : Expr)
    (isThm : Bool) : Prop :=
  (headerB env cv && valueB env cv value) = true ∧
    ∃ (tn vn k j n : Nat),
      (∀ s, pm.Rep p s → CtOK env s ∧ NR s tn cv.type ∧ NR s vn value) ∧
        pm.recP k j n tn vn isThm (pm.start p) = .ok true p'

/-- **An axiom's type accepted by a packed machine** (`RecP` for the type alone). -/
def TyP {σ : Type} (pm : PMach σ) (env : Env) (p p' : σ) (ty : Expr) : Prop :=
  tyB env ty = true ∧
    ∃ (tn k j n l : Nat), (∀ s, pm.Rep p s → CtOK env s ∧ NR s tn ty) ∧
      pm.tyP k j n tn (pm.start p) = .ok l p'

variable {ops io li lo cmp} {V : Type w} [SetTheory V]

/-- **`nm_modelL2b`: a stream accepted by a packed machine has a model and no constant of type
`False`.**  Hypotheses: the six service contracts; the packed machine refines the flat machine
at its entry points (`PMach.OK`); the packed state of the boot represents a flat state with
the invariant and empty caches; the run. -/
theorem nm_modelL2b (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hli : li.OK) (hlo : lo.OK)
    (hcmp : cmp.OK) {σ : Type} {pm : PMach σ} (hpm : pm.OK ops io li lo cmp V)
    {pins : List NatOpPinSet} {ds : List Declaration} {env' : Env} {p₀ : σ} {s₀ : State}
    (hrep : pm.Rep p₀ s₀) (h0 : Inv s₀) (hc0 : s₀.c = {})
    (h : RunP pm.bnd (RecP pm) pm.oth (TyP pm) pins Env.empty p₀ ds env') :
    Nonempty (EnvModel V (streamEnv ds)) ∧
      ∀ c ∈ (streamEnv ds).consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨L, hL⟩ := run2_of_runP (R := Rec2 ops io li lo cmp) (Q := Oth2 V)
    (T := Ty2 ops io li lo cmp) hpm.bnd
    (fun env p p' s cv v b hs hr => by
      obtain ⟨hg, tn, vn, k, j, n, hin, hrun⟩ := hr
      obtain ⟨hct, hnt, hnv⟩ := hin s hs
      obtain ⟨s', seg, hs', hR'⟩ :=
        (hpm.recP k j n tn vn b (pm.start p) (recStart s) (hpm.start p s hs)).1 true p' hrun
      exact ⟨s', seg, ⟨hg, tn, vn, k, j, n, hct, hnt, hnv, hs'⟩, hR'⟩)
    hpm.oth
    (fun env p p' s ty hs hr => by
      obtain ⟨hg, tn, k, j, n, l, hin, hrun⟩ := hr
      obtain ⟨hct, hnt⟩ := hin s hs
      obtain ⟨s', seg, hs', hR'⟩ :=
        (hpm.tyP k j n tn (pm.start p) (recStart s) (hpm.start p s hs)).1 l p' hrun
      exact ⟨s', seg, ⟨hg, tn, k, j, n, l, hct, hnt, hs'⟩, hR'⟩)
    h s₀ hrep
  exact nm_modelL2 hops hk hio hli hlo hcmp h0 hc0 hL

/-- **The packed machine of a program**: `nm_check` given as a program over a signature of
primitives with packed implementations. -/
def PMach.ofProg {σ ι : Type} {ar : ι → Type} (Rep : σ → State → Prop)
    (semP : (i : ι) → KP σ (ar i)) (t : (k j n tn vn : Nat) → Bool → Prog ι ar Bool)
    (tt : (k j n tn : Nat) → Prog ι ar Nat) (start : σ → σ) (bnd : σ → σ → Prop) (oth : Env → σ → Declaration → Env → σ → Prop) : PMach σ where
  Rep := Rep
  recP := fun k j n tn vn b => (t k j n tn vn b).runP semP
  tyP := fun k j n tn => (tt k j n tn).runP semP
  start := start
  bnd := bnd
  oth := oth

/-- **The congruence, for the whole machine**: where `nm_check` of the flat machine is the
program `t` over primitives `sem` and every packed primitive refines its L2a meaning, the
packed `nm_check` refines: `PMach.OK.recP` needs nothing per function. -/
theorem PMach.recP_of_prog {σ ι : Type} {ar : ι → Type} {Rep : σ → State → Prop}
    {sem : (i : ι) → K (ar i)} {semP : (i : ι) → KP σ (ar i)}
    {t : (k j n tn vn : Nat) → Bool → Prog ι ar Bool} {tt : (k j n tn : Nat) → Prog ι ar Nat}
    {start : σ → σ} {bnd : σ → σ → Prop}
    {oth : Env → σ → Declaration → Env → σ → Prop}
    (hprim : ∀ i, RefK Rep (semP i) (sem i))
    (htext : ∀ k j n tn vn b, (t k j n tn vn b).run sem = machRec ops io li lo cmp k j n tn vn b)
    (k j n tn vn : Nat) (b : Bool) :
    RefK (PMach.ofProg Rep semP t tt start bnd oth).Rep
      ((PMach.ofProg Rep semP t tt start bnd oth).recP k j n tn vn b)
      (machRec ops io li lo cmp k j n tn vn b) := by
  rw [← htext k j n tn vn b]
  exact Prog.ref hprim (t k j n tn vn b)

end Mach

end NM.L2

#print axioms NM.L2.Prog.ref
#print axioms NM.L2.run2_of_runP
#print axioms NM.L2.nm_modelL2b
#print axioms NM.L2.PMach.recP_of_prog
