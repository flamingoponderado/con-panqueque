import ConPanqueque.Lift.Checker.EvalPend
import ConPanqueque.NM.L2.Whnf

/-!
# the engine's invariant and the reads of a value's row

`Cols`: the columns of weak-head reduction.  `RestSvc`: the other tables of the engine, as a predicate; what they say is left open here.  `EPre`: what holds when an engine
function is called, `ERes`: what holds when it returns.  `Runs`: the model's function ends, given enough fuel.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small pair pair_toNat optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD)

variable {σ : Type}

/-- The flat machine's function, by its two fuels (that of its steps, its own), ends with `a` in the state `fs'`, given the runs `h` of the head
machine; it uses these only. -/
def Runs {α : Type} (k : Nat × Nat → K α) (fs : NM.L2.State) (a : α) (fs' : NM.L2.State) : Prop :=
  ∃ N seg h, h.length = NM.L2.mcount seg ∧ ∀ i : Nat × Nat, N ≤ i.1 → N ≤ i.2 → ∀ t, k i fs (h ++ t) = .ok a fs' seg

/-- A run that needs no run of the head machine. -/
theorem Runs.of {α : Type} {k : Nat × Nat → K α} {fs fs' : NM.L2.State} {a : α} {seg : List NM.L2.Snap} (N : Nat) (hs : NM.L2.mcount seg = 0)
    (h : ∀ i : Nat × Nat, N ≤ i.1 → N ≤ i.2 → ∀ t, k i fs t = .ok a fs' seg) : Runs k fs a fs' :=
  ⟨N, seg, [], hs.symm, h⟩

theorem Runs.mk0 {α : Type} {k : Nat × Nat → K α} {fs fs' : NM.L2.State} {a : α} (N : Nat) (seg : List NM.L2.Snap)
    (h : ∀ i : Nat × Nat, N ≤ i.1 → N ≤ i.2 → ∀ t, k i fs t = .ok a fs' seg) (hs : NM.L2.mcount seg = 0 := by rfl) : Runs k fs a fs' :=
  .of N hs h

theorem Runs.pure {α : Type} (a : α) (fs : NM.L2.State) : Runs (fun _ => (Pure.pure a : K α)) fs a fs := .of 0 rfl fun _ _ _ _ => rfl

theorem Runs.bind {α β : Type} {k : Nat × Nat → K α} {g : Nat × Nat → α → K β} {fs fs1 fs2 : NM.L2.State} {a : α} {c : β} (h : Runs k fs a fs1)
    (h' : Runs (fun i => g i a) fs1 c fs2) : Runs (fun i => k i >>= g i) fs c fs2 := by
  obtain ⟨N, seg, l, hl, h⟩ := h
  obtain ⟨N', seg', l', hl', h'⟩ := h'
  refine ⟨max N N', seg ++ seg', l ++ l', by rw [List.length_append, hl, hl', NM.L2.mcount_append], fun i hi hi' t => ?_⟩
  show K.bind (k i) (g i) fs _ = _
  unfold NM.L2.K.bind
  rw [List.append_assoc, h i (by omega) (by omega)]
  dsimp only
  rw [← hl, List.drop_left]
  have q : g i a fs1 (l' ++ t) = _ := h' i (by omega) (by omega) t
  rw [q]

/-- One unit of a function's own fuel. -/
theorem Runs.succ {α : Type} {k : Nat × Nat → K α} {fs fs' : NM.L2.State} {a : α} (h : Runs (fun i => k (i.1, i.2 + 1)) fs a fs') : Runs k fs a fs' := by
  obtain ⟨N, seg, l, hl, h⟩ := h
  exact ⟨N + 1, seg, l, hl, fun (i, n) hi hn => by
    have hi : N + 1 ≤ i := hi
    have hn : N + 1 ≤ n := hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact h (i, n) (by show N ≤ i; omega) (by show N ≤ n; omega)⟩

theorem Runs.eq {α : Type} {k k' : Nat × Nat → K α} {fs fs' : NM.L2.State} {a : α} (h : Runs k fs a fs') (e : ∀ i, k' i fs = k i fs) :
    Runs k' fs a fs' := by
  obtain ⟨N, seg, l, hl, h⟩ := h
  exact ⟨N, seg, l, hl, fun i hi hn t => (congrFun (e i) _).trans (h i hi hn t)⟩

/-- Equal from some fuel on is enough. -/
theorem Runs.evEq {α : Type} {k k' : Nat × Nat → K α} {fs fs' : NM.L2.State} {a : α} (h : Runs k fs a fs') (N0 : Nat)
    (e : ∀ i : Nat × Nat, N0 ≤ i.1 → N0 ≤ i.2 → k' i fs = k i fs) : Runs k' fs a fs' := by
  obtain ⟨N, seg, l, hl, h⟩ := h
  exact ⟨max N N0, seg, l, hl, fun i h1 h2 t => (congrFun (e i (by omega) (by omega)) _).trans (h i (by omega) (by omega) t)⟩

/-- **A run without an event**, the same whatever the head machine does. -/
def Runs0 {α : Type} (k : Nat × Nat → K α) (fs : NM.L2.State) (a : α) (fs' : NM.L2.State) : Prop :=
  ∃ N, ∀ i : Nat × Nat, N ≤ i.1 → N ≤ i.2 → k i fs = fun _ => .ok a fs' []

theorem Runs0.runs {α : Type} {k : Nat × Nat → K α} {fs fs' : NM.L2.State} {a : α} (h : Runs0 k fs a fs') : Runs k fs a fs' :=
  h.elim fun N h => Runs.mk0 N [] fun i h1 h2 t => congrFun (h i h1 h2) t

theorem Runs0.pure {α : Type} (a : α) (fs : NM.L2.State) : Runs0 (fun _ => (Pure.pure a : K α)) fs a fs := ⟨0, fun _ _ _ => rfl⟩

/-- Any run agrees with it. -/
theorem Runs.det {α : Type} {k : Nat × Nat → K α} {fs fs1 fs2 : NM.L2.State} {a a' : α} (h : Runs k fs a fs1) (h' : Runs0 k fs a' fs2) : a = a' ∧ fs1 = fs2 := by
  obtain ⟨N, seg, l, hl, h⟩ := h
  obtain ⟨N', h'⟩ := h'
  have q := (h (max N N', max N N') (Nat.le_max_left _ _) (Nat.le_max_left _ _) []).symm.trans (congrFun (h' _ (Nat.le_max_right _ _) (Nat.le_max_right _ _)) _)
  injection q with q1 q2
  exact ⟨q1, q2⟩

/-- What follows it. -/
theorem Runs.rest {α β : Type} {k : Nat × Nat → K α} {g : Nat × Nat → α → K β} {fs fs1 fs2 : NM.L2.State} {a : α} {c : β} (h : Runs0 k fs a fs1)
    (h' : Runs (fun i => k i >>= g i) fs c fs2) : Runs (fun i => g i a) fs1 c fs2 := by
  obtain ⟨N, h⟩ := h
  obtain ⟨N', seg, l, hl, h'⟩ := h'
  refine ⟨max N N', seg, l, hl, fun i h1 h2 t => ?_⟩
  have q : K.bind (k i) (g i) fs (l ++ t) = _ := h' i (by omega) (by omega) t
  unfold NM.L2.K.bind at q
  rw [h i (by omega) (by omega)] at q
  show g i a fs1 (l ++ t) = _
  dsimp only at q
  have e : (l ++ t).drop (NM.L2.mcount []) = l ++ t := rfl
  rw [e] at q
  cases hg : g i a fs1 (l ++ t) with
  | ok a' s' sg => rw [hg] at q; exact q
  | _ => rw [hg] at q; exact nomatch q

theorem Runs.read {α : Type} (g : NM.L2.State → α) (fs : NM.L2.State) : Runs (fun _ => NM.L2.K.read g) fs (g fs) fs := .of 0 rfl fun _ _ _ _ => rfl

/-! ### Told numbers -/

/-- **A choice of the program**: the run is told `n`. -/
theorem runs_pick (n : Nat) (fs : NM.L2.State) : Runs (fun _ => NM.L2.pick2) fs n fs :=
  ⟨0, [.mach (some ([], .lit (.natVal n)))], [some ([], 0, .lit (.natVal n))], rfl, fun _ _ _ _ => rfl⟩

theorem runs_picked {α : Type} {f : Nat × Nat → Nat → K α} {fs fs' : NM.L2.State} {a : α} (n : Nat) (h : Runs (fun k => f k n) fs a fs') : Runs (fun k => NM.L2.pick2 >>= f k) fs a fs' :=
  (runs_pick n fs).bind (g := f) h

/-- What may answer "no" is run, or it is not. -/
theorem runs_try {c : Nat × Nat → K Bool} {fs fs' : NM.L2.State} {r : Bool} (h : Runs c fs r fs') : Runs (fun k => NM.L2.try2 (c k)) fs r fs' :=
  runs_picked (f := fun k n => if n = 0 then c k else Pure.pure false) 0 h
theorem runs_try_no (c : Nat × Nat → K Bool) (fs : NM.L2.State) : Runs (fun k => NM.L2.try2 (c k)) fs false fs :=
  runs_picked (f := fun k n => if n = 0 then c k else Pure.pure false) 1 (Runs.pure _ _)

/-! ### The invariant -/

/-- **The budget cells**: `G_FUEL`, `G_ATT`, `G_ATC`, `G_ATS`.  They only steer choices whose result is checked, so nothing is known of what they hold. -/
@[reducible] def FuelA (a : W) : Prop := 68719479328 ≤ a.toNat ∧ a.toNat < 68719479360

/-- **The columns of weak-head reduction** hold the model's tables.  `VWCC` and `VW` are other memos in the rows that are not reducible. -/
structure Cols (C : Ctx) (g : Gh) (m : W → W) (I : IdMap) (fs : NM.L2.State) : Prop where
  zero : ∀ c v, fs.vals.size ≤ v → g.col c v = 0
  wcc : ∀ v r, 0 < v → fs.vals[v]? = some r → NM.L2.redK r.kind = true → g.col 1 v = optW I.V (NM.assoc v fs.c.t.wcc)
  w : ∀ v r, 0 < v → fs.vals[v]? = some r → NM.L2.whnfK r.kind = false → g.col 2 v = optW I.V (NM.assoc v fs.c.t.w)
  red : ∀ v, VOK fs v → g.col 4 v = optW I.V (NM.assoc v fs.c.t.red)
  unf : ∀ v, VOK fs v → g.col 0 v = optW I.V (NM.assoc v fs.c.t.unf)
  rwcc : ∀ p ∈ fs.c.t.wcc, VOK fs p.1 ∧ VOK fs p.2
  rw : ∀ p ∈ fs.c.t.w, VOK fs p.1 ∧ VOK fs p.2
  rred : ∀ p ∈ fs.c.t.red, VOK fs p.1 ∧ VOK fs p.2
  runf : ∀ p ∈ fs.c.t.unf, VOK fs p.1 ∧ VOK fs p.2
  fixC : ∀ (k r : Nat), NM.assoc k fs.c.t.wcc = some r → NM.L2.FixC fs r
  fixW : ∀ (k r : Nat), NM.assoc k fs.c.t.w = some r → NM.L2.FixW fs r
  /-- at a `∀` row the word of `VWCC` is the domain (`pi_dom`) -/
  dom : ∀ v n f, fs.vals[v]? = some (.pi n f) → g.col 1 v = optW I.V (NM.assoc (NM.L2.T2.val v) fs.c.t.dom)
  rdom : ∀ p ∈ fs.c.t.dom, VOK fs p.2 ∧ ∀ v, p.1 = .val v → VOK fs v
  /-- so it is at a λ-type row -/
  ldom : ∀ n f, g.lcol n f = optW I.V (NM.assoc (NM.L2.T2.lamTy n f) fs.c.t.dom)
  rlam : ∀ p ∈ fs.c.t.dom, ∀ n f, p.1 = .lamTy n f → I.T n f ≠ 0

/-- The tables that weak-head reduction does not write. -/
def restT (t : NM.L2.Tabs) : NM.L2.Tabs := { t with wcc := [], w := [], red := [], unf := [], dom := [] }

/-- The ghost columns that weak-head reduction does not write. -/
structure GhRest (fs : NM.L2.State) (g g' : Gh) : Prop where
  ty : g'.ty = g.ty
  col : ∀ c v, c ≠ 0 → c ≠ 1 → c ≠ 2 → c ≠ 4 → g'.col c v = g.col c v
  wcc : ∀ v r, fs.vals[v]? = some r → NM.L2.redK r.kind = false → r.kind ≠ 6 → g'.col 1 v = g.col 1 v
  w : ∀ v r, fs.vals[v]? = some r → NM.L2.whnfK r.kind = true → g'.col 2 v = g.col 2 v
  pool : g'.pool = g.pool

theorem GhRest.refl (fs : NM.L2.State) (g : Gh) : GhRest fs g g := ⟨rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩

/-- **The rest of the engine's tables** (inference, conversion), as a predicate that evaluation and weak-head reduction keep. -/
structure RestSvc (σ : Type) (A : W → Prop) where
  J : Gh → (W → W) → HolFfiState σ → IdMap → NM.L2.State → Prop
  keep : ∀ {g g' m m' φ φ' I I' fs fs'}, J g m φ I fs → SameF φ φ' → IdExt I I' fs → fs.Le fs' → fs'.nodes = fs.nodes →
    restT fs'.c.t = restT fs.c.t → GhRest fs g g' → (∀ a, ¬ AreaE A a → ¬ FcOwn a → ¬ FuelA a → m' a = m a) → J g' m' φ' I' fs'
  /-- the pool is not its business -/
  pool : ∀ {g m φ I fs sp p}, J g m φ I fs → J (g.pin sp p) m φ I fs

theorem optW_ext {I I' : IdMap} {fs : NM.L2.State} (hx : IdExt I I' fs) {l : List (Nat × Nat)} (hl : ∀ p ∈ l, VOK fs p.1 ∧ VOK fs p.2) (v : Nat) :
    optW I'.V (NM.assoc v l) = optW I.V (NM.assoc v l) := by
  cases h : NM.assoc v l with
  | none => rfl
  | some r => exact hx.V r (hl _ (assoc_in h)).2.2

theorem assoc_new {fs : NM.L2.State} {l : List (Nat × Nat)} (hl : ∀ p ∈ l, VOK fs p.1 ∧ VOK fs p.2) {v : Nat} (hv : fs.vals.size ≤ v) :
    NM.assoc v l = none := by
  cases h : NM.assoc v l with
  | none => rfl
  | some r => exact absurd (hl _ (assoc_in h)).1.2 (by show ¬ v < _; omega)

theorem dom_ext {I I' : IdMap} {fs : NM.L2.State} (hx : IdExt I I' fs) {l : List (NM.L2.T2 × Nat)}
    (hl : ∀ p ∈ l, VOK fs p.2 ∧ ∀ v, p.1 = .val v → VOK fs v) (v : NM.L2.T2) : optW I'.V (NM.assoc v l) = optW I.V (NM.assoc v l) := by
  cases h : NM.assoc v l with
  | none => rfl
  | some r => exact hx.V r (hl _ (assoc_in h)).1.2

theorem dom_new {fs : NM.L2.State} {l : List (NM.L2.T2 × Nat)} (hl : ∀ p ∈ l, VOK fs p.2 ∧ ∀ v, p.1 = .val v → VOK fs v) {v : Nat}
    (hv : fs.vals.size ≤ v) : NM.assoc (NM.L2.T2.val v) l = none := by
  cases h : NM.assoc (NM.L2.T2.val v) l with
  | none => rfl
  | some r => exact absurd ((hl _ (assoc_in h)).2 v rfl).2 (by show ¬ v < _; omega)

/-- A step that writes none of the tables keeps the columns. -/
theorem Cols.keep {C : Ctx} {g : Gh} {m m' : W → W} {I I' : IdMap} {fs fs' : NM.L2.State} (h : Cols C g m I fs) (hx : IdExt I I' fs) (hle : fs.Le fs')
    (hv : fs.vals.size ≤ fs'.vals.size) (ht : fs'.c.t = fs.c.t) : Cols C g m' I' fs' := by
  have old : ∀ v r, fs'.vals[v]? = some r → v < fs.vals.size → fs.vals[v]? = some r := fun v r h1 h2 => by
    have q := Array.getElem?_eq_getElem h2
    rw [q, ← h1]; exact (hle.vals v _ q).symm
  have up : ∀ v, VOK fs v → VOK fs' v := fun v q => ⟨q.1, Nat.lt_of_lt_of_le q.2 hv⟩
  refine ⟨fun c v q => h.zero c v (Nat.le_trans hv q), fun v r v0 h1 h2 => ?_, fun v r v0 h1 h2 => ?_, fun v h1 => ?_, fun v h1 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v n f h1 => ?_, ?_, fun n f => ?_, ?_⟩
    <;> rw [ht]
  · by_cases q : v < fs.vals.size
    · rw [optW_ext hx h.rwcc]; exact h.wcc v r v0 (old v r h1 q) h2
    · rw [h.zero 1 v (Nat.le_of_not_lt q), assoc_new h.rwcc (Nat.le_of_not_lt q)]; rfl
  · by_cases q : v < fs.vals.size
    · rw [optW_ext hx h.rw]; exact h.w v r v0 (old v r h1 q) h2
    · rw [h.zero 2 v (Nat.le_of_not_lt q), assoc_new h.rw (Nat.le_of_not_lt q)]; rfl
  · by_cases q : v < fs.vals.size
    · rw [optW_ext hx h.rred]; exact h.red v ⟨h1.1, q⟩
    · rw [h.zero 4 v (Nat.le_of_not_lt q), assoc_new h.rred (Nat.le_of_not_lt q)]; rfl
  · by_cases q : v < fs.vals.size
    · rw [optW_ext hx h.runf]; exact h.unf v ⟨h1.1, q⟩
    · rw [h.zero 0 v (Nat.le_of_not_lt q), assoc_new h.runf (Nat.le_of_not_lt q)]; rfl
  · exact fun p hp => ⟨up _ (h.rwcc p hp).1, up _ (h.rwcc p hp).2⟩
  · exact fun p hp => ⟨up _ (h.rw p hp).1, up _ (h.rw p hp).2⟩
  · exact fun p hp => ⟨up _ (h.rred p hp).1, up _ (h.rred p hp).2⟩
  · exact fun p hp => ⟨up _ (h.runf p hp).1, up _ (h.runf p hp).2⟩
  · exact fun k r q => (h.fixC k r q).mono hle (h.rwcc _ (assoc_in q)).2.2
  · exact fun k r q => (h.fixW k r q).mono hle (h.rw _ (assoc_in q)).2.2
  · by_cases q : v < fs.vals.size
    · rw [dom_ext hx h.rdom]; exact h.dom v n f (old v _ h1 q)
    · rw [h.zero 1 v (Nat.le_of_not_lt q), dom_new h.rdom (Nat.le_of_not_lt q)]; rfl
  · exact fun p hp => ⟨up _ (h.rdom p hp).1, fun v e => up _ ((h.rdom p hp).2 v e)⟩
  · rw [dom_ext hx h.rdom]; exact h.ldom n f
  · exact fun p hp n f e => by rw [hx.T n f (h.rlam p hp n f e)]; exact h.rlam p hp n f e

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b : W)

/-- **What holds when an engine function is called.** -/
structure EPre (s : St σ) (I : IdMap) (fs : NM.L2.State) : Prop where
  far : ∃ cells, Pre L cells nn ty b s I fs ∧ FarTab C s.mem I cells
  cols : Cols C ty s.mem I fs
  tab : T.J ty s.mem s.ffi I fs

/-- **What a call has done**: the caller's scratch words and the pinned pool are as they were. -/
structure EStep (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : NM.L2.State) (ty' : Gh) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) : Prop where
  sf : SameF φ s'.ffi
  ext : IdExt I I' fs
  nodes : fs'.nodes = fs.nodes
  grow : Grow fs fs'
  le : fs.Le fs'
  gh : ty'.sp = ty.sp ∧ ty'.pool = ty.pool
  pre : EPre L T nn ty' b s' I' fs'
  keep : Keep C b m s'.mem

/-- **What holds when it returns.** -/
def ERes {α : Type} (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : NM.L2.State) (P : α → NM.L2.State → IdMap → Prop) (s' : St σ) : Prop :=
  ∃ v fs' I' ty', P v fs' I' ∧ EStep L T nn ty b m φ I fs ty' s' I' fs'
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

theorem EStep.refl (h : EPre L T nn ty b s I fs) : EStep L T nn ty b s.mem s.ffi I fs ty s I fs :=
  ⟨SameF.refl _, IdExt.refl _ _, rfl, Grow.refl _, .refl _, ⟨rfl, rfl⟩, h, fun _ _ _ _ => rfl⟩

theorem EStep.trans {m : W → W} {φ : HolFfiState σ} {s1 s2 : St σ} {I1 I2 : IdMap} {fs1 fs2 : NM.L2.State} {ty1 ty2 : Gh}
    (h : EStep L T nn ty b m φ I fs ty1 s1 I1 fs1) (h' : EStep L T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) :
    EStep L T nn ty b m φ I fs ty2 s2 I2 fs2 :=
  ⟨h.sf.trans h'.sf, h.ext.trans h'.ext h.grow, h'.nodes.trans h.nodes, h.grow.trans h'.grow, h.le.trans h'.le,
    ⟨h'.gh.1.trans h.gh.1, h'.gh.2.trans h.gh.2⟩, h'.pre, fun a a1 a2 a3 => (h'.keep a a1 a2 a3).trans (h.keep a a1 a2 a3)⟩

theorem ERes.imp {α : Type} {m : W → W} {φ : HolFfiState σ} {P P' : α → NM.L2.State → IdMap → Prop} {s' : St σ}
    (h : ERes L T nn ty b m φ I fs P s') (hP : ∀ v fs' I', P v fs' I' → P' v fs' I') : ERes L T nn ty b m φ I fs P' s' := by
  obtain ⟨v, fs', I', ty', h2, h3⟩ := h
  exact ⟨v, fs', I', ty', hP _ _ _ h2, h3⟩

theorem ERes.after {m : W → W} {φ : HolFfiState σ} {s1 s' : St σ} {I1 : IdMap} {fs1 : NM.L2.State} {ty1 : Gh} {α : Type}
    {P : α → NM.L2.State → IdMap → Prop} (h0 : EStep L T nn ty b m φ I fs ty1 s1 I1 fs1) (h : ERes L T nn ty1 b s1.mem s1.ffi I1 fs1 P s') :
    ERes L T nn ty b m φ I fs P s' := by
  obtain ⟨v, fs', I', ty', h2, h3⟩ := h
  exact ⟨v, fs', I', ty', h2, h0.trans h3⟩

/-- The clock does not matter. -/
theorem EPre.dec (h : EPre L T nn ty b s I fs) : EPre L T nn ty b s.dec I fs := by
  obtain ⟨⟨cells, h1, h2⟩, h3, h4⟩ := h
  exact ⟨⟨cells, ⟨h1.evm, h1.evc, h1.top, h1.wf, h1.cok⟩, h2⟩, h3, h4⟩

/-- **A step of the evaluator** is a step of the engine. -/
theorem ResG.eng {m : W → W} {φ : HolFfiState σ} {P : Nat → NM.L2.State → IdMap → Prop} {s' : St σ} (hc : Cols C ty m I fs) (hj : T.J ty m φ I fs) (hC : EvC L I nn)
    (hb : TopOK b) (h : ResG L nn ty b m φ I fs P s')
    (hm : ∀ v fs' I', P v fs' I' → fs.Le fs' ∧ fs'.WF ∧ fs'.COK ∧ fs'.c.t = fs.c.t) : ERes L T nn ty b m φ I fs P s' := by
  obtain ⟨h1, v, fs', I', cells', h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨m1, m2, m3, m4⟩ := hm v fs' I' h2
  exact ⟨v, fs', I', ty, h2, h1, h3, h4, h5, m1, ⟨rfl, rfl⟩, ⟨⟨cells', ⟨h6, hC.ext h3, hb, m2, m3⟩, h7⟩, hc.keep h3 m1 h5.vals m4,
    T.keep hj h1 h3 m1 h4 (by rw [m4]) (.refl _ _) fun a a1 a2 _ => h8 a a1 a2⟩, h9⟩

theorem Res.eng {m : W → W} {φ : HolFfiState σ} {cells : Array FCell} {P : Nat → NM.L2.State → IdMap → Prop} {s' : St σ} (hV : EnvN L)
    (hc : Cols C ty m I fs) (hj : T.J ty m φ I fs) (hC : EvC L I nn) (hb : TopOK b) (hR : FarRep C m I fs.vals.size cells) (hT : FarTab C m I cells)
    (h : Res L cells nn ty b m φ I fs P s') (hm : ∀ v fs' I', P v fs' I' → fs.Le fs' ∧ fs'.WF ∧ fs'.COK ∧ fs'.c.t = fs.c.t) :
    ERes L T nn ty b m φ I fs P s' := (Res.far hV.reg hV.sep hR hT h).eng hc hj hC hb hm

/-! ### Arguments that survive a call -/

/-- **Arguments in memory that a call leaves alone**: in the pinned pool, or in the caller's part of the scratch stack. -/
structure ArgSrc (C : Ctx) (sp : Nat) (b : W) (m : W → W) (I : IdMap) (p : W) (As : List Nat) : Prop where
  at_ : ArgsAt C m p (As.map I.V)
  loc : (6442450944 ≤ p.toNat ∧ p.toNat + 4 * As.length ≤ 4 * sp) ∨ (SSBn ≤ p.toNat ∧ p.toNat + 4 * As.length ≤ b.toNat)

/-- The pinned pool, from the invariant. -/
theorem EPre.pool (h : EPre L T nn ty b s I fs) : ∃ sp, PoolOK C s.mem sp ty ∧ sp ≤ 1879048192 := by
  obtain ⟨cells, h, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := h.evm.mach
  exact ⟨S.sp, hM.pool, hM.st.val.sp1⟩

theorem EPre.top (h : EPre L T nn ty b s I fs) : TopOK b := by obtain ⟨_, h, -⟩ := h.far; exact h.top
theorem EPre.wf (h : EPre L T nn ty b s I fs) : fs.WF := by obtain ⟨_, h, -⟩ := h.far; exact h.wf
theorem EPre.cok (h : EPre L T nn ty b s I fs) : fs.COK := by obtain ⟨_, h, -⟩ := h.far; exact h.cok
theorem EPre.evc (h : EPre L T nn ty b s I fs) : EvC L I nn := by obtain ⟨_, h, -⟩ := h.far; exact h.evc

/-- They do. -/
theorem ArgSrc.step {p : W} {As : List Nat} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I1 : IdMap} {ty1 : Gh} {fs1 : NM.L2.State} {sp : Nat}
    (h : ArgSrc C ty.sp b m I p As) (hAs : ∀ x ∈ As, x < fs.vals.size) (h0 : PoolOK C m sp ty) (h1 : EStep L T nn ty b m φ I fs ty1 s1 I1 fs1) :
    ArgSrc C ty1.sp b s1.mem I1 p As := by
  obtain ⟨-, hx, -, -, -, ht, h1, hk⟩ := h1
  obtain ⟨sp', h1, -⟩ := h1.pool
  have em : As.map I1.V = As.map I.V := List.map_congr_left fun x hx' => hx.V x (hAs x hx')
  refine ⟨⟨h.at_.al, by rw [em]; exact h.at_.fits, fun j x hj => ?_⟩, by rw [ht.1]; exact h.loc⟩
  rw [em] at hj
  have hl : j < As.length := by have := (List.getElem?_eq_some_iff.mp hj).1; rwa [List.length_map] at this
  have hn := h.at_.toNat (j := j) (by rw [List.length_map]; omega)
  have al := h.at_.al
  rw [← h.at_.rd j x hj]
  rcases h.loc with ⟨q1, q2⟩ | ⟨q1, q2⟩
  · rw [h1.rd _ (by omega) (by omega) (by rw [ht.1]; omega), h0.rd _ (by omega) (by omega) (by omega), ht.2]
  · exact hk _ (by omega) (by omega) (by omega)

/-- The arguments after the first few. -/
theorem ArgSrc.drop {p : W} {As : List Nat} {m : W → W} {sp : Nat} (h : ArgSrc C sp b m I p As) {i : Nat} (hi : i ≤ As.length) :
    ArgSrc C sp b m I (slot4 p i) (As.drop i) := by
  have hn := h.at_.toNat (j := i) (by rw [List.length_map]; exact hi)
  have hf := h.at_.fits; have al := h.at_.al
  rw [List.length_map] at hf
  refine ⟨⟨by omega, by rw [List.length_map, List.length_drop]; omega, fun j x hj => ?_⟩, by rw [List.length_drop]; have := h.loc; omega⟩
  have : slot4 (slot4 p i) j = slot4 p (i + j) := by
    unfold slot4; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [this]
  refine h.at_.rd _ _ ?_
  rwa [List.map_drop, List.getElem?_drop] at hj

theorem ArgSrc.take {p : W} {As : List Nat} {m : W → W} {sp : Nat} (h : ArgSrc C sp b m I p As) (i : Nat) :
    ArgSrc C sp b m I p (As.take i) := by
  have hf := h.at_.fits
  rw [List.length_map] at hf
  have hl : (As.take i).length ≤ As.length := by rw [List.length_take]; omega
  refine ⟨⟨h.at_.al, by rw [List.length_map]; omega, fun j x hj => h.at_.rd _ _ ?_⟩, by have := h.loc; omega⟩
  rw [List.map_take, List.getElem?_take] at hj
  split at hj
  · exact hj
  · exact nomatch hj

/-! ### The row of a value -/

/-- The tag of a row. -/
def tagW : VRec → W
  | .none => 0 | .sort _ => 1 | .lit k _ => nw k | .const _ _ => 6 | .var _ _ => 7 | .lam _ _ => 8 | .pi _ _ => 9
  | .app _ _ => 11 | .proj _ _ _ => 12 | .thunk _ _ => 13

theorem Mach.vtagW {m : W → W} {S : ValSt} {F : FrSt} {cells : Array FCell} (h : Mach C m I S F cells nn fs ty) {v : Nat} (h0 : 0 < v) {r : VRec}
    (hv : fs.vals[v]? = some r) : ld8 C m (I.V v <<< (5 : Nat) + 20) = some (tagW r) ∧ Rng fs.vals.size fs.frames.size nn r := by
  have hl := (Array.getElem?_eq_some_iff.mp hv).1
  have v1 := h.st.vf.ids.V_lo v h0 hl
  have hrow := h.st.val.rows (I.V v) (by omega) (h.st.vf.lt v h0 hl)
  rw [h.st.vf.row v r h0 hv] at hrow
  have hr := h.st.vf.rng v r h0 hv
  refine ⟨?_, hr⟩
  cases r with
  | app hd as => obtain ⟨p, -, -, -, -, a5, -⟩ := hrow; exact a5
  | none => exact hr.elim
  | _ => obtain ⟨-, -, a3, -⟩ := hrow; exact a3

/-- The tests of the engine on the tag. -/
theorem tagW_kind {nv nf : Nat} {r : VRec} (h : Rng nv nf nn r) : (tagW r = 8 ↔ r.kind = 5) ∧ (tagW r = 13 ↔ r.kind = 9) ∧
    (tagW r = 11 ↔ r.kind = 7) ∧ (tagW r = 12 ↔ r.kind = 8) ∧ (tagW r < 11 ↔ NM.L2.redK r.kind = false) := by
  cases r with
  | lit k x =>
    have ht : (nw k).toNat = k := nw_toNat (by have := h.2.1; omega)
    have h1 := h.1; have h2 := h.2.1
    have ne : ∀ j : W, 5 < j.toNat → nw k ≠ j := fun j hj q => by rw [← q, ht] at hj; omega
    refine ⟨⟨fun q => absurd q (ne 8 (by decide)), fun q => nomatch q⟩, ⟨fun q => absurd q (ne 13 (by decide)), fun q => nomatch q⟩,
      ⟨fun q => absurd q (ne 11 (by decide)), fun q => nomatch q⟩, ⟨fun q => absurd q (ne 12 (by decide)), fun q => nomatch q⟩,
      fun _ => rfl, fun _ => ?_⟩
    show nw k < 11
    rw [BitVec.lt_def, ht, show (11 : W).toNat = 11 from rfl]; omega
  | none => exact h.elim
  | _ => simp only [tagW, VRec.kind, NM.L2.redK]; decide

/-- The two words of a closure. -/
theorem Mach.vclo {m : W → W} {S : ValSt} {F : FrSt} {cells : Array FCell} (h : Mach C m I S F cells nn fs ty) {v n f : Nat} (h0 : 0 < v)
    (hv : fs.vals[v]? = some (.lam n f)) : ld32 C m (I.V v <<< (5 : Nat)) = some (I.N n) ∧ ld32 C m (I.V v <<< (5 : Nat) + 4) = some (I.F f) ∧
      n < nn ∧ f < fs.frames.size := by
  have hl := (Array.getElem?_eq_some_iff.mp hv).1
  have v1 := h.st.vf.ids.V_lo v h0 hl
  have hrow := h.st.val.rows (I.V v) (by omega) (h.st.vf.lt v h0 hl)
  rw [h.st.vf.row v _ h0 hv] at hrow
  obtain ⟨hn, hf⟩ := h.st.vf.rng v _ h0 hv
  obtain ⟨-, a2, -⟩ := hrow
  have v2 := h.st.vf.ids.V_hi v h0 hl
  have r0 := rowV_toNat (i := I.V v) (by omega)
  have r4 : (rowV (I.V v) + 4).toNat = 32 * (I.V v).toNat + 4 := by rw [← r0]; exact addK _ 4 (by omega)
  have hd := h.st.val.dom.lo (rowV (I.V v)) (by omega) (by omega) (by omega)
  have b4 : align8 (rowV (I.V v) + 4) = rowV (I.V v) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have b0 : align8 (rowV (I.V v)) = rowV (I.V v) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  rw [ld64, ite_eq_left hd] at a2
  have lF := h.st.vf.ids.F_lt f hf; have lN := h.st.vf.ids.N_lt n hn
  have a2 : (m (rowV (I.V v))).toNat = (I.F f).toNat * 2 ^ 32 + (I.N n).toNat := by
    rw [Option.some.inj a2]
    first | exact pair_toNat lF lN | (rw [BitVec.or_comm]; exact pair_toNat lF lN)
  refine ⟨?_, ?_, hn, hf⟩
  · show ld32 C m (rowV (I.V v)) = _
    rw [ld32_eq C _ (by omega), b0, ite_eq_left hd, ite_eq_left (by omega)]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    rw [lo32, BitVec.toNat_ofNat, a2]; omega
  · show ld32 C m (rowV (I.V v) + 4) = _
    rw [ld32_eq C _ (by omega), b4, ite_eq_left hd, ite_eq_right (by omega)]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    rw [hi32, BitVec.toNat_ofNat, a2]; omega

end
end ConPanqueque.Lift.Stores
