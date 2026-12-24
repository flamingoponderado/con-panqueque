import ConPanqueque.NM.L2.Store

/-!
# NM/L2/Eval: `eval` on the flat stores, and its refinement of L1's `eval`

`eval ops fuel n env` is the Pancake `eval`/`eval_c`/`force_app` (`nm-pancake/src/11_eval.pk`)
without its caches (`lc`, `cval`, `ev`, `frc`: each memoises this function, `L2-ARCH.md` §5):
leaves are interned, binders and lazy applications become closures over the frame trimmed by
the node's mask word (`frFor`), a strict application evaluates head and arguments under the
trimmed frame and builds one spine (`mkApp2`).

`eval_sim`: a run that returns the id `v` from a well-formed state returns in a grown,
well-formed state, and L1's `eval` on the abstractions returns `absV s' v`.  Soundness
direction only: where L2 stops (fuel, capacity, a loose index) nothing is claimed.  L1's `eval`
has no fuel; the fuel here is the clock of the Pancake run.
-/

namespace NM.L2
open ConLeche

/-! ## Level services -/

/-- The operations of the level store the engine calls: a level (a level list) read at an
instance.  Parameters, with `AtomOps.OK` as their contract. -/
structure AtomOps where
  linst : Atoms → Nat → Nat → Except Err (Nat × Atoms)
  lsinst : Atoms → Nat → Nat → Except Err (Nat × Atoms)

structure AtomOps.OK (ops : AtomOps) : Prop where
  linst : ∀ (a a' : Atoms) (l i l' : Nat), l < a.nl → i < a.nin →
    ops.linst a l i = .ok (l', a') →
    a.Ext a' ∧ l' < a'.nl ∧ a'.lvl l' = (a.lvl l).subst (a.inst i).ps (a.inst i).us
  lsinst : ∀ (a a' : Atoms) (l i l' : Nat), l < a.nls → i < a.nin →
    ops.lsinst a l i = .ok (l', a') →
    a.Ext a' ∧ l' < a'.nls ∧
      a'.lvls l' = (a.lvls l).map (Level.subst (a.inst i).ps (a.inst i).us)

def linstM (ops : AtomOps) (l i : Nat) : M Nat := fun s =>
  match ops.linst s.atoms l i with
  | .ok (l', a') => .ok (l', { s with atoms := a' })
  | .error e => .error e

def lsinstM (ops : AtomOps) (l i : Nat) : M Nat := fun s =>
  match ops.lsinst s.atoms l i with
  | .ok (l', a') => .ok (l', { s with atoms := a' })
  | .error e => .error e

theorem State.WF.setAtoms {s : State} (hwf : s.WF) {a' : Atoms} (hx : s.atoms.Ext a') :
    s.Le { s with atoms := a' } ∧ ({ s with atoms := a' } : State).WF := by
  have hle : s.Le { s with atoms := a' } := ⟨hx, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  exact ⟨hle, hwf.atoms.ext hx, hwf.nodes.ext hx, hwf.v0, fun id r h => (hwf.rows id r h).mono hle,
    fun f fr h => ⟨Nat.lt_of_lt_of_le (hwf.frames f fr h).1 hx.nin, (hwf.frames f fr h).2⟩,
    hwf.vnodup, hwf.fnodup⟩

theorem linstM_spec {ops : AtomOps} (hops : ops.OK) {s s1 : State} {l i l' : Nat} (hwf : s.WF)
    (hl : l < s.atoms.nl) (hi : i < s.atoms.nin) (h : linstM ops l i s = .ok (l', s1)) :
    s.Le s1 ∧ s1.WF ∧ l' < s1.atoms.nl ∧
      s1.atoms.lvl l' = (s.atoms.lvl l).subst (s.atoms.inst i).ps (s.atoms.inst i).us := by
  unfold linstM at h
  split at h
  · rename_i l2 a' hl2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hx, h1, h2⟩ := hops.linst _ _ _ _ _ hl hi hl2
    exact ⟨(hwf.setAtoms hx).1, (hwf.setAtoms hx).2, h1, h2⟩
  · exact nomatch h

theorem lsinstM_spec {ops : AtomOps} (hops : ops.OK) {s s1 : State} {l i l' : Nat} (hwf : s.WF)
    (hl : l < s.atoms.nls) (hi : i < s.atoms.nin) (h : lsinstM ops l i s = .ok (l', s1)) :
    s.Le s1 ∧ s1.WF ∧ l' < s1.atoms.nls ∧
      s1.atoms.lvls l' =
        (s.atoms.lvls l).map (Level.subst (s.atoms.inst i).ps (s.atoms.inst i).us) := by
  unfold lsinstM at h
  split at h
  · rename_i l2 a' hl2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hx, h1, h2⟩ := hops.lsinst _ _ _ _ _ hl hi hl2
    exact ⟨(hwf.setAtoms hx).1, (hwf.setAtoms hx).2, h1, h2⟩
  · exact nomatch h

/-! ## Frames: lookup and trimming -/

/-- `fr_lookup`: the value id bound to index `i`, `0` if there is none. -/
def frLookup (s : State) (f i : Nat) : Nat := (kidsF s.frames f)[i]?.getD 0

theorem frLookup_lt {s : State} (hwf : s.WF) {f : Nat} {fr : FRec} (hfr : s.frames[f]? = some fr)
    (i : Nat) : frLookup s f i < s.vals.size := by
  unfold frLookup
  rw [kidsF_of hfr]
  cases hg : fr.slots[i]? with
  | none => exact lt_of_get hwf.v0
  | some x => exact (hwf.frames f fr hfr).2 x (List.mem_of_getElem? hg)

/-- L1's lookup, read on ids. -/
theorem lookup_sim {s : State} (hwf : s.WF) {f : Nat} {fr : FRec} (hfr : s.frames[f]? = some fr)
    (i : Nat) : (absF s f).lookup i =
      if frLookup s f i = 0 then none else some (absV s (frLookup s f i)) := by
  rw [absF_of hfr]
  unfold Frame.lookup frLookup
  rw [kidsF_of hfr]
  simp only [List.getElem?_map]
  cases hg : fr.slots[i]? with
  | none => simp
  | some x =>
    by_cases hx : x = 0
    · subst hx; simp [hwf.absV_zero, Val.isDummy]
    · have := hwf.absV_ne_dummy (Nat.pos_of_ne_zero hx)
        ((hwf.frames f fr hfr).2 x (List.mem_of_getElem? hg))
      simp [hx, this]

/-- `trimGo` on ids: `0` is the dropped slot. -/
def trimGoI (m : Mask) : Nat → List Nat → List Nat
  | _, [] => []
  | k, v :: vs =>
    let r := trimGoI m (k + 1) vs
    let x := if m.keep k then v else 0
    if r.isEmpty && x == 0 then [] else x :: r

theorem trimGoI_mem {m : Mask} : ∀ {xs : List Nat} {k x : Nat}, x ∈ trimGoI m k xs →
    x = 0 ∨ x ∈ xs
  | [], _, _, h => by simp [trimGoI] at h
  | v :: vs, k, x, h => by
    have key : ∀ y, (y = 0 ∨ y = v) →
        x ∈ (if ((trimGoI m (k + 1) vs).isEmpty && y == 0) then []
          else y :: trimGoI m (k + 1) vs) → x = 0 ∨ x ∈ v :: vs := by
      intro y hy hx
      split at hx
      · simp at hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr List.mem_cons_self
        · exact (trimGoI_mem hx).imp id (List.mem_cons_of_mem _)
    exact key (if m.keep k then v else 0) (by split <;> simp) h

theorem trimGoI_map {g : Nat → Val} {m : Mask} (hg0 : g 0 = .dummy) :
    ∀ (xs : List Nat) (k : Nat), (∀ x ∈ xs, x ≠ 0 → (g x).isDummy = false) →
      (trimGoI m k xs).map g = trimGo m k (xs.map g)
  | [], _, _ => rfl
  | v :: vs, k, h => by
    have ih := trimGoI_map (m := m) hg0 vs (k + 1) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [trimGoI, trimGo, List.map_cons, ← ih]
    generalize trimGoI m (k + 1) vs = R
    by_cases hk : m.keep k = true
    · by_cases hv : v = 0
      · subst hv; cases R <;> simp [hk, hg0, Val.isDummy]
      · have := h v List.mem_cons_self hv
        cases R <;> simp [hk, hv, this]
    · cases R <;> simp [hk, hg0, Val.isDummy]

/-- `fr_for`: the frame of node `n` read out of `env` (the frame trimmed by the node's mask
word, with instance `0` when the node has no level parameter), interned. -/
def frFor (env n : Nat) : M Nat := fun s =>
  match s.nodes[n]?, s.frames[env]? with
  | some e, some fr => internF ⟨if e.lp then fr.inst else 0, trimGoI e.mask 0 fr.slots⟩ s
  | _, _ => .error .internal

theorem frFor_spec {s s1 : State} {env n f : Nat} {e : NEnt} {fr0 : FRec} (hwf : s.WF)
    (he : s.nodes[n]? = some e) (hfr : s.frames[env]? = some fr0)
    (h : frFor env n s = .ok (f, s1)) :
    s.Le s1 ∧ s1.WF ∧ (∃ fr', s1.frames[f]? = some fr') ∧ s1.vals = s.vals ∧
      absF s1 f = trimFor (absN s.atoms s.nodes n) (absF s env) := by
  unfold frFor at h
  simp only [he, hfr] at h
  have h0 : 0 < s.vals.size := lt_of_get hwf.v0
  have hin : (if e.lp = true then fr0.inst else 0) < s.atoms.nin := by
    split
    · exact (hwf.frames env fr0 hfr).1
    · exact hwf.atoms.nin
  obtain ⟨hle, hwf1, hf, hat, -, hv⟩ := internF_spec hwf hin (fun x hx => by
    rcases trimGoI_mem hx with rfl | hx
    · exact h0
    · exact (hwf.frames env fr0 hfr).2 x hx) h
  refine ⟨hle, hwf1, ⟨_, hf⟩, hv, ?_⟩
  have hmap : (trimGoI e.mask 0 fr0.slots).map (absV s1) =
      trimGo e.mask 0 (fr0.slots.map (absV s)) := by
    rw [trimGoI_map hwf1.absV_zero fr0.slots 0 fun x hx hx0 =>
      hwf1.absV_ne_dummy (Nat.pos_of_ne_zero hx0) (hle.vlt ((hwf.frames env fr0 hfr).2 x hx))]
    rw [List.map_congr_left fun x hx => absV_le' hwf hle ((hwf.frames env fr0 hfr).2 x hx)]
  rw [absF_of hf, absF_of hfr, hat]
  unfold trimFor
  simp only [hmap]
  rw [← hwf.nodes.mask n e he, ← hwf.nodes.lp n e he]
  cases e.lp <;> simp [hwf.atoms.inst0]

/-! ## Spines -/

def VRec.isLamOrThunk : VRec → Bool
  | .lam _ _ => true
  | .thunk _ _ => true
  | _ => false

theorem isLamOrThunk_abs {s : State} (hwf : s.WF) {v : Nat} {r : VRec}
    (hr : s.vals[v]? = some r) : (absV s v).isLamOrThunk = r.isLamOrThunk := by
  have hok := hwf.rows v r hr
  rw [hwf.absV_eq hr]
  cases r with
  | lam n f =>
    obtain ⟨⟨e, ty, b, he, hrow⟩, -⟩ := hok
    simp only [absRow]
    rw [absN_eq (hwf.nodes.kids n e he) he, hrow]
    rfl
  | pi n f =>
    obtain ⟨⟨e, ty, b, he, hrow⟩, -⟩ := hok
    simp only [absRow]
    rw [absN_eq (hwf.nodes.kids n e he) he, hrow]
    rfl
  | _ => rfl

theorem absNRow_not_app {a : Atoms} {g : Nat → Expr} {r : NRec}
    (h : ∀ f x hd, r ≠ .app f x hd) : ∀ F A, absNRow a g r ≠ .app F A := by
  intro F A hh
  cases r with
  | app f x hd => exact h f x hd rfl
  | _ => simp [absNRow] at hh

theorem absRow_not_app {a : Atoms} {ns : Array NEnt} {fs : Array FRec} {g : Nat → Val}
    {r : VRec} (h : ∀ hd args, r ≠ .app hd args) : ∀ H A, absRow a ns fs g r ≠ .app H A := by
  intro H A hh
  cases r with
  | app hd args => exact h hd args rfl
  | lam n f => simp only [absRow] at hh; split at hh <;> exact nomatch hh
  | pi n f => simp only [absRow] at hh; split at hh <;> exact nomatch hh
  | _ => simp [absRow] at hh

theorem getAppFn_of_not_app {e : Expr} (h : ∀ f a, e ≠ .app f a) : e.getAppFn = e := by
  cases e with
  | app f a => exact absurd rfl (h f a)
  | _ => simp [Expr.getAppFn]

theorem mkApp_of_not_app {F : Val} (h : ∀ H A, F ≠ .app H A) (x : Val) (xs : List Val) :
    NM.mkApp F (x :: xs) = .app F (x :: xs) := by
  cases F with
  | app H A => exact absurd rfl (h H A)
  | _ => rfl

/-- The strict-application test on the head node `hn` under the frame `fr`: a constant, a
projection, or a variable bound to a value that is neither a λ-closure nor a thunk. -/
def strictHead2 (s : State) (hn fr : Nat) : Bool :=
  match s.nodes[hn]? with
  | none => false
  | some e =>
    match e.row with
    | .const _ _ => true
    | .proj _ _ _ => true
    | .bvar i =>
      if frLookup s fr i = 0 then false
      else
        match s.vals[frLookup s fr i]? with
        | some r => !r.isLamOrThunk
        | none => false
    | _ => false

theorem strictHead2_eq {s : State} (hwf : s.WF) {hn fr : Nat} {e : NEnt} {fr0 : FRec}
    (he : s.nodes[hn]? = some e) (hfr : s.frames[fr]? = some fr0) :
    strictHead2 s hn fr = NM.strictHead (absN s.atoms s.nodes hn) (absF s fr) := by
  rw [absN_eq (hwf.nodes.kids hn e he) he]
  unfold strictHead2
  simp only [he]
  cases hrow : e.row with
  | bvar i =>
    simp only [absNRow, NM.strictHead, lookup_sim hwf hfr]
    by_cases hv : frLookup s fr i = 0
    · simp [hv]
    · obtain ⟨r, hr⟩ := get_of_lt (frLookup_lt hwf hfr i)
      simp [hv, hr, isLamOrThunk_abs hwf hr]
  | _ => simp [absNRow, NM.strictHead]

/-- `mk_app`: the neutral application of `f` to `more`; a spine is extended, never nested.
A spine holds at most `65535` arguments (the `nargs` field). -/
def mkApp2 (f : Nat) (more : List Nat) : M Nat := fun s =>
  match more with
  | [] => .ok (f, s)
  | _ :: _ =>
    match s.vals[f]? with
    | some (.app h args) =>
      if args.length + more.length ≤ 65535 then internV (.app h (args ++ more)) s
      else .error .cap
    | some _ => if more.length ≤ 65535 then internV (.app f more) s else .error .cap
    | none => .error .internal

/-- What `internV` returns, read in the state before. -/
theorem internV_abs {s s' : State} {r : VRec} {v : Nat} (hwf : s.WF)
    (hr : RowOK s s.vals.size r) (hne : r ≠ .none) (h : internV r s = .ok (v, s')) :
    s.Le s' ∧ s'.WF ∧ 0 < v ∧ v < s'.vals.size ∧
      absV s' v = absRow s.atoms s.nodes s.frames (absV s) r := by
  obtain ⟨hle, hwf', hv, h0, -, -, -⟩ := internV_spec hwf hr hne h
  refine ⟨hle, hwf', h0, lt_of_get hv, ?_⟩
  rw [hwf'.absV_eq hv]
  exact absRow_ext hwf hle hr fun x hx => absV_le' hwf hle (hr.kids x hx)

theorem mkApp2_spec {s s' : State} {f v : Nat} {more : List Nat} (hwf : s.WF)
    (hf : 0 < f ∧ f < s.vals.size) (hm : ∀ x ∈ more, 0 < x ∧ x < s.vals.size)
    (h : mkApp2 f more s = .ok (v, s')) :
    s.Le s' ∧ s'.WF ∧ 0 < v ∧ v < s'.vals.size ∧
      absV s' v = NM.mkApp (absV s f) (more.map (absV s)) := by
  unfold mkApp2 at h
  cases more with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨.refl _, hwf, hf.1, hf.2, rfl⟩
  | cons x xs =>
    obtain ⟨r, hr⟩ := get_of_lt hf.2
    have hok := hwf.rows f r hr
    simp only [hr] at h
    by_cases happ : ∃ hd args, r = .app hd args
    · obtain ⟨hd, args, rfl⟩ := happ
      simp only at h
      split at h
      · obtain ⟨hle, hwf', h0, hv, habs⟩ := internV_abs hwf (r := .app hd (args ++ x :: xs))
          ⟨⟨hok.1.1, Nat.lt_trans hok.1.2 hf.2⟩, fun y hy => by
            rcases List.mem_append.mp hy with hy | hy
            · exact ⟨(hok.2 y hy).1, Nat.lt_trans (hok.2 y hy).2 hf.2⟩
            · exact hm y hy⟩ (fun hh => nomatch hh) h
        refine ⟨hle, hwf', h0, hv, ?_⟩
        rw [habs, hwf.absV_eq hr]
        simp [absRow, NM.mkApp]
      · exact nomatch h
    · have hna : ∀ hd args, r ≠ .app hd args := fun hd args hh => happ ⟨hd, args, hh⟩
      have h' : (if (x :: xs).length ≤ 65535 then internV (.app f (x :: xs)) s
          else .error .cap) = .ok (v, s') := by
        cases r with
        | app hd args => exact absurd rfl (hna hd args)
        | _ => exact h
      split at h'
      · obtain ⟨hle, hwf', h0, hv, habs⟩ := internV_abs hwf (r := .app f (x :: xs))
          ⟨hf, hm⟩ (fun hh => nomatch hh) h'
        refine ⟨hle, hwf', h0, hv, ?_⟩
        rw [habs, List.map_cons,
          mkApp_of_not_app (by rw [hwf.absV_eq hr]; exact absRow_not_app hna)]
        simp [absRow]
      · exact nomatch h'

/-! ## `eval` -/

/-- The instance id a leaf is read at: the frame's, or `0` when the node has no level
parameter. -/
def instOf (s : State) (env : Nat) (lp : Bool) : Nat :=
  if lp then
    match s.frames[env]? with
    | some fr => fr.inst
    | none => 0
  else 0

mutual
/-- **`eval`** on the flat stores. -/
def eval (ops : AtomOps) : Nat → Nat → Nat → M Nat
  | 0, _, _ => fun _ => .error .fuel
  | k + 1, n, env => fun s =>
    match s.nodes[n]? with
    | none => .error .internal
    | some e =>
      match e.row with
      | .bvar i => if frLookup s env i = 0 then .error .loose else .ok (frLookup s env i, s)
      | .sort l => do
        let (l', s1) ← linstM ops l (instOf s env e.lp) s
        internV (.sort l') s1
      | .const c ls => do
        let (ls', s1) ← lsinstM ops ls (instOf s env e.lp) s
        internV (.const c ls') s1
      | .lit kd x => internV (.lit kd x) s
      | .proj sn i e' => do
        let (v, s1) ← eval ops k e' env s
        internV (.proj sn i v) s1
      | .lam _ _ => do
        let (f, s1) ← frFor env n s
        internV (.lam n f) s1
      | .pi _ _ => do
        let (f, s1) ← frFor env n s
        internV (.pi n f) s1
      | .letE _ _ _ => do
        let (f, s1) ← frFor env n s
        internV (.thunk n f) s1
      | .app _ _ hn => do
        let (f, s1) ← frFor env n s
        if strictHead2 s1 hn f then do
          let (p, s2) ← evalSp ops k n f s1
          mkApp2 p.1 p.2 s2
        else internV (.thunk n f) s1
/-- The head value and the argument values of a strict spine (`force_app`'s loops). -/
def evalSp (ops : AtomOps) : Nat → Nat → Nat → M (Nat × List Nat)
  | 0, _, _ => fun _ => .error .fuel
  | k + 1, n, fr => fun s =>
    match s.nodes[n]? with
    | none => .error .internal
    | some e =>
      match e.row with
      | .app f x _ => do
        let (p, s1) ← evalSp ops k f fr s
        let (v, s2) ← eval ops k x fr s1
        pure ((p.1, p.2 ++ [v]), s2)
      | _ => do
        let (h, s1) ← eval ops k n fr s
        pure ((h, []), s1)
end

/-! ## The simulation -/

/-- A non-application head of a strict spine: L1's `evalSp` is `eval`. -/
theorem evalSp_of_head {e : Expr} (F F' : Frame) (hna : ∀ f a, e ≠ .app f a)
    (hs : NM.strictHead e F' = true) : NM.evalSp e F = (NM.eval e F).map (·, []) := by
  cases e with
  | app f a => exact absurd rfl (hna f a)
  | bvar i => simp [NM.evalSp, NM.eval]
  | const c us => simp [NM.evalSp, NM.eval]
  | proj s i x => simp [NM.evalSp, NM.eval, Option.map_map]; rfl
  | _ => simp [NM.strictHead] at hs

/-- The instance a leaf is read at gives the frame's reading of the node. -/
theorem instOf_levels {s : State} (hwf : s.WF) {n env : Nat} {e : NEnt} {fr0 : FRec}
    (he : s.nodes[n]? = some e) (hfr : s.frames[env]? = some fr0) :
    instOf s env e.lp < s.atoms.nin ∧
    (absN s.atoms s.nodes n).instantiateLevelParams
        (s.atoms.inst (instOf s env e.lp)).ps (s.atoms.inst (instOf s env e.lp)).us =
      (absN s.atoms s.nodes n).instantiateLevelParams (absF s env).inst.ps (absF s env).inst.us := by
  have hlp := hwf.nodes.lp n e he
  unfold instOf
  rw [absF_of hfr]
  simp only [hfr]
  cases h : e.lp with
  | true => exact ⟨(hwf.frames env fr0 hfr).1, rfl⟩
  | false =>
    rw [h] at hlp
    refine ⟨hwf.atoms.nin, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Expr.instantiateLevelParams_eq_self hlp.symm, Expr.instantiateLevelParams_eq_self hlp.symm]

/-- The claims of the two functions at one fuel. -/
def EvalSim (ops : AtomOps) (k : Nat) : Prop :=
  ∀ (n env : Nat) (s s' : State) (v : Nat) (fr0 : FRec), s.WF → s.frames[env]? = some fr0 →
    eval ops k n env s = .ok (v, s') →
    s.Le s' ∧ s'.WF ∧ 0 < v ∧ v < s'.vals.size ∧
      NM.eval (absN s.atoms s.nodes n) (absF s env) = some (absV s' v)

def EvalSpSim (ops : AtomOps) (k : Nat) : Prop :=
  ∀ (n fr : Nat) (s s' : State) (p : Nat × List Nat) (fr0 : FRec) (F0 : Frame), s.WF →
    s.frames[fr]? = some fr0 →
    NM.strictHead (absN s.atoms s.nodes n).getAppFn F0 = true →
    evalSp ops k n fr s = .ok (p, s') →
    s.Le s' ∧ s'.WF ∧ (0 < p.1 ∧ p.1 < s'.vals.size) ∧
      (∀ x ∈ p.2, 0 < x ∧ x < s'.vals.size) ∧
      NM.evalSp (absN s.atoms s.nodes n) (absF s fr) = some (absV s' p.1, p.2.map (absV s'))

theorem evalSp_step {ops : AtomOps} {k : Nat} (ihE : EvalSim ops k) (ihS : EvalSpSim ops k) :
    EvalSpSim ops (k + 1) := by
  intro n fr s s' p fr0 F0 hwf hfr hhd h
  rw [evalSp] at h
  cases hn : s.nodes[n]? with
  | none => simp [hn] at h
  | some e =>
    have hE := absN_eq (a := s.atoms) (hwf.nodes.kids n e hn) hn
    cases hrow : e.row with
    | app f x hd =>
      simp only [hn, hrow] at h
      obtain ⟨⟨p1, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨⟨v, s2⟩, h2, h⟩ := ebind_ok.mp h
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      rw [hrow] at hE
      have hfn : f < n := hwf.nodes.kids n e hn f (by rw [hrow]; simp [NRec.kids])
      have hxn : x < n := hwf.nodes.kids n e hn x (by rw [hrow]; simp [NRec.kids])
      have hnn := lt_of_get hn
      obtain ⟨hle1, hwf1, hp1, hargs1, hsp⟩ := ihS f fr s s1 p1 fr0 F0 hwf hfr
        (by rw [hE] at hhd; simpa [absNRow, Expr.getAppFn] using hhd) h1
      obtain ⟨hle2, hwf2, hv0, hv, hev⟩ := ihE x fr s1 s2 v fr0 hwf1 (hle1.frames fr fr0 hfr) h2
      rw [absN_le hwf hle1 (Nat.lt_trans hxn hnn), absF_le hwf hle1 hfr] at hev
      refine ⟨hle1.trans hle2, hwf2, ⟨hp1.1, hle2.vlt hp1.2⟩, fun y hy => ?_, ?_⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact ⟨(hargs1 y hy).1, hle2.vlt (hargs1 y hy).2⟩
        · rw [List.mem_singleton.mp hy]; exact ⟨hv0, hv⟩
      · rw [hE]
        simp only [absNRow, NM.evalSp, hsp, hev, List.map_append, List.map_cons, List.map_nil]
        rw [absV_le' hwf1 hle2 hp1.2,
          List.map_congr_left fun y hy => absV_le' hwf1 hle2 (hargs1 y hy).2]
    | _ =>
      have hna : ∀ f x hd, e.row ≠ .app f x hd := by
        rw [hrow]; intro _ _ _ hh; exact nomatch hh
      simp only [hn, hrow] at h
      obtain ⟨⟨h1, s1⟩, hev, h⟩ := ebind_ok.mp h
      dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨hle, hwf', hv0, hv, hev⟩ := ihE n fr s s1 h1 fr0 hwf hfr hev
      have hnapp : ∀ F A, absN s.atoms s.nodes n ≠ .app F A := by
        rw [hE]; exact absNRow_not_app hna
      rw [getAppFn_of_not_app hnapp] at hhd
      refine ⟨hle, hwf', ⟨hv0, hv⟩, fun y hy => by simp at hy, ?_⟩
      rw [evalSp_of_head _ F0 hnapp hhd, hev]
      rfl

theorem eval_step {ops : AtomOps} (hops : ops.OK) {k : Nat} (ihE : EvalSim ops k)
    (ihS : EvalSpSim ops k) : EvalSim ops (k + 1) := by
  intro n env s s' v fr0 hwf hfr h
  rw [eval] at h
  cases hn : s.nodes[n]? with
  | none => simp [hn] at h
  | some e =>
    have hE := absN_eq (a := s.atoms) (hwf.nodes.kids n e hn) hn
    have hnn := lt_of_get hn
    obtain ⟨hin, hlv⟩ := instOf_levels hwf hn hfr
    -- closures and lazy applications: the node with its trimmed frame
    have closure : ∀ (r : VRec) (f : Nat) (s1 : State), frFor env n s = .ok (f, s1) →
        internV r s1 = .ok (v, s') → r ≠ .none →
        (∀ fr', s1.frames[f]? = some fr' → s1.WF → s.Le s1 → RowOK s1 s1.vals.size r) →
        s.Le s' ∧ s'.WF ∧ 0 < v ∧ v < s'.vals.size ∧
          absV s' v = absRow s1.atoms s1.nodes s1.frames (absV s1) r ∧
          absF s1 f = trimFor (absN s.atoms s.nodes n) (absF s env) ∧
          absN s1.atoms s1.nodes n = absN s.atoms s.nodes n := by
      intro r f s1 h1 h2 hne hrow
      obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, -, hF⟩ := frFor_spec hwf hn hfr h1
      obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (hrow fr' hf' hwf1 hle1) hne h2
      exact ⟨hle1.trans hle2, hwf2, hv0, hv, habs, hF, absN_le hwf hle1 hnn⟩
    have frok : ∀ (f : Nat) (s1 : State) (fr' : FRec), s1.frames[f]? = some fr' → s1.WF →
        FrOK s1 s1.vals.size f := fun f s1 fr' hf' hwf1 => ⟨fr', hf', (hwf1.frames f fr' hf').2⟩
    cases hrow : e.row with
    | bvar i =>
      simp only [hn, hrow] at h
      split at h
      · exact nomatch h
      · rename_i hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        refine ⟨.refl _, hwf, Nat.pos_of_ne_zero hv, frLookup_lt hwf hfr i, ?_⟩
        rw [hE, hrow]
        simp only [absNRow, NM.eval, lookup_sim hwf hfr, hv, ↓reduceIte]
    | sort l =>
      simp only [hn, hrow] at h
      obtain ⟨⟨l', s1⟩, h1, h⟩ := ebind_ok.mp h
      have hl : l < s.atoms.nl := by have := hwf.nodes.atoms n e hn; rw [hrow] at this; exact this
      obtain ⟨hle1, hwf1, hl', hlvl⟩ := linstM_spec hops hwf hl hin h1
      obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (r := .sort l') hl'
        (fun hh => nomatch hh) h
      refine ⟨hle1.trans hle2, hwf2, hv0, hv, ?_⟩
      rw [hE, hrow] at hlv ⊢
      simp only [absNRow, Expr.instantiateLevelParams, Expr.sort.injEq] at hlv
      simp only [absNRow, NM.eval, habs, absRow, hlvl, hlv]
    | const c ls =>
      simp only [hn, hrow] at h
      obtain ⟨⟨ls', s1⟩, h1, h⟩ := ebind_ok.mp h
      have hl : ls < s.atoms.nls := by
        have := hwf.nodes.atoms n e hn; rw [hrow] at this; exact this
      obtain ⟨hle1, hwf1, hl', hlvl⟩ := lsinstM_spec hops hwf hl hin h1
      obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (r := .const c ls') hl'
        (fun hh => nomatch hh) h
      refine ⟨hle1.trans hle2, hwf2, hv0, hv, ?_⟩
      rw [hE, hrow] at hlv ⊢
      simp only [absNRow, Expr.instantiateLevelParams, Expr.const.injEq, true_and] at hlv
      simp only [absNRow, NM.eval, habs, absRow, hlvl, hlv, hle1.atoms.name]
    | lit kd x =>
      simp only [hn, hrow] at h
      obtain ⟨hle, hwf', hv0, hv, habs⟩ := internV_abs hwf (r := .lit kd x) trivial
        (fun hh => nomatch hh) h
      refine ⟨hle, hwf', hv0, hv, ?_⟩
      rw [hE, hrow]
      simp only [absNRow, NM.eval, habs, absRow]
    | proj sn i e' =>
      simp only [hn, hrow] at h
      obtain ⟨⟨v1, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨hle1, hwf1, hv10, hv1, hev⟩ := ihE e' env s s1 v1 fr0 hwf hfr h1
      obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (r := .proj sn i v1) ⟨hv10, hv1⟩
        (fun hh => nomatch hh) h
      refine ⟨hle1.trans hle2, hwf2, hv0, hv, ?_⟩
      rw [hE, hrow]
      simp only [absNRow, NM.eval, hev, habs, absRow, hle1.atoms.name, Option.map_some]
    | lam ty b =>
      simp only [hn, hrow] at h
      obtain ⟨⟨f, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨hle, hwf', hv0, hv, habs, hF, hN⟩ := closure (.lam n f) f s1 h1 h
        (fun hh => nomatch hh) fun fr' hf' hwf1 hle1 =>
          ⟨⟨e, ty, b, hle1.nodes n e hn, hrow⟩, frok f s1 fr' hf' hwf1⟩
      refine ⟨hle, hwf', hv0, hv, ?_⟩
      rw [habs]
      simp only [absRow, hN]
      rw [hE, hrow]
      simp only [absNRow, NM.eval]
      rw [hE, hrow] at hF
      simp only [absNRow] at hF
      rw [← hF]
      rfl
    | pi ty b =>
      simp only [hn, hrow] at h
      obtain ⟨⟨f, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨hle, hwf', hv0, hv, habs, hF, hN⟩ := closure (.pi n f) f s1 h1 h
        (fun hh => nomatch hh) fun fr' hf' hwf1 hle1 =>
          ⟨⟨e, ty, b, hle1.nodes n e hn, hrow⟩, frok f s1 fr' hf' hwf1⟩
      refine ⟨hle, hwf', hv0, hv, ?_⟩
      rw [habs]
      simp only [absRow, hN]
      rw [hE, hrow]
      simp only [absNRow, NM.eval]
      rw [hE, hrow] at hF
      simp only [absNRow] at hF
      rw [← hF]
      rfl
    | letE ty x b =>
      simp only [hn, hrow] at h
      obtain ⟨⟨f, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨hle, hwf', hv0, hv, habs, hF, hN⟩ := closure (.thunk n f) f s1 h1 h
        (fun hh => nomatch hh) fun fr' hf' hwf1 hle1 =>
          ⟨⟨e, hle1.nodes n e hn⟩, frok f s1 fr' hf' hwf1⟩
      refine ⟨hle, hwf', hv0, hv, ?_⟩
      rw [habs]
      simp only [absRow, hN]
      rw [hE, hrow]
      simp only [absNRow, NM.eval]
      rw [hE, hrow] at hF
      simp only [absNRow] at hF
      rw [← hF]
      rfl
    | app f x hd =>
      simp only [hn, hrow] at h
      obtain ⟨⟨fid, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, -, hF⟩ := frFor_spec hwf hn hfr h1
      obtain ⟨hhd, hhead⟩ := hwf.nodes.head n e f x hd hn hrow
      have hfn : f < n := hwf.nodes.kids n e hn f (by rw [hrow]; simp [NRec.kids])
      obtain ⟨ehd, hehd⟩ := get_of_lt (Nat.lt_trans hhd hnn)
      have hstrict : strictHead2 s1 hd fid =
          NM.strictHead (absN s.atoms s.nodes f).getAppFn
            (trimFor (absN s.atoms s.nodes n) (absF s env)) := by
        rw [strictHead2_eq hwf1 (hle1.nodes hd ehd hehd) hf', hF,
          absN_le hwf hle1 (Nat.lt_trans hhd hnn), hhead]
      have hEn : absN s.atoms s.nodes n =
          .app (absN s.atoms s.nodes f) (absN s.atoms s.nodes x) := by rw [hE, hrow]; rfl
      dsimp only at h
      split at h
      · rename_i hs
        obtain ⟨⟨p, s2⟩, h2, h⟩ := ebind_ok.mp h
        rw [hstrict] at hs
        obtain ⟨hle2, hwf2, hp, hargs, hsp⟩ := ihS n fid s1 s2 p fr' _ hwf1 hf'
          (by rw [absN_le hwf hle1 hnn, hEn]; simpa [Expr.getAppFn] using hs) h2
        obtain ⟨hle3, hwf3, hv0, hv, habs⟩ := mkApp2_spec hwf2 hp hargs h
        refine ⟨(hle1.trans hle2).trans hle3, hwf3, hv0, hv, ?_⟩
        rw [absN_le hwf hle1 hnn, hF, hEn, NM.evalSp] at hsp
        rw [hEn, NM.eval, ← hEn]
        simp only [hs, ↓reduceIte]
        split at hsp
        · rename_i h0 a0 v0 hs0 hv0'
          obtain ⟨rfl, hA⟩ := Prod.mk.inj (Option.some.inj hsp)
          rw [← hEn] at hs0 hv0'
          simp only [hs0, hv0', habs, hA]
        · exact nomatch hsp
      · rename_i hs
        rw [hstrict] at hs
        obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (r := .thunk n fid)
          ⟨⟨e, hle1.nodes n e hn⟩, frok fid s1 fr' hf' hwf1⟩ (fun hh => nomatch hh) h
        refine ⟨hle1.trans hle2, hwf2, hv0, hv, ?_⟩
        rw [habs]
        simp only [absRow, absN_le hwf hle1 hnn]
        rw [hEn, NM.eval, ← hEn]
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rw [← hF]
        rfl

/-- **`eval` on the flat stores refines L1's `eval`** (and `evalSp` L1's `evalSp`), at every
fuel. -/
theorem eval_evalSp_sim {ops : AtomOps} (hops : ops.OK) :
    ∀ k, EvalSim ops k ∧ EvalSpSim ops k
  | 0 => ⟨fun _ _ _ _ _ _ _ _ h => by simp [eval] at h,
      fun _ _ _ _ _ _ _ _ _ _ h => by simp [evalSp] at h⟩
  | k + 1 =>
    have ih := eval_evalSp_sim hops k
    ⟨eval_step hops ih.1 ih.2, evalSp_step ih.1 ih.2⟩

/-- **The first simulation theorem.**  If `eval` returns the id `v` in state `s'` from a
well-formed state `s`, then `s'` is a well-formed growth of `s` (every id of `s` keeps its
meaning), `v` is a value id of `s'`, and L1's `eval` of the node's term under the frame's
abstraction returns the value `v` denotes. -/
theorem eval_sim {ops : AtomOps} (hops : ops.OK) {k n env v : Nat} {s s' : State} {fr0 : FRec}
    (hwf : s.WF) (hfr : s.frames[env]? = some fr0) (h : eval ops k n env s = .ok (v, s')) :
    s.Le s' ∧ s'.WF ∧ 0 < v ∧ v < s'.vals.size ∧
      NM.eval (absN s.atoms s.nodes n) (absF s env) = some (absV s' v) :=
  (eval_evalSp_sim hops k).1 n env s s' v fr0 hwf hfr h

end NM.L2
