import ConPanqueque.NM.L2.Store
import ConPanqueque.NM.Orgs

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

/-- A slot of the leaf cache: the top 16 bits of `key * GOLD` (64-bit), `key` =
`(inst + 1) << 32 | node`. -/
def lcSlot (inst n : Nat) : Nat :=
  ((((inst + 1) <<< 32 ||| n) * 0x9E3779B97F4A7C15) % 2 ^ 64) >>> 48

/-- The operations of the level store the engine calls: a level (a level list) read at an
instance.  Parameters, with `AtomOps.OK` as their contract.
`slot`: which slot of the leaf cache a pair (instance, node) has.  Any function will do: it decides hits
and misses, not values.  The program's hashes its own ids. -/
structure AtomOps where
  linst : Atoms → Nat → Nat → Except Err (Nat × Atoms)
  lsinst : Atoms → Nat → Nat → Except Err (Nat × Atoms)
  slot : Nat → Nat → Nat := lcSlot

structure AtomOps.OK (ops : AtomOps) : Prop where
  linst : ∀ (a a' : Atoms) (l i l' : Nat), l < a.nl → i < a.nin →
    ops.linst a l i = .ok (l', a') →
    a.Ext a' ∧ l' < a'.nl ∧ a'.lvl l' = (a.lvl l).subst (a.inst i).ps (a.inst i).us
  lsinst : ∀ (a a' : Atoms) (l i l' : Nat), l < a.nls → i < a.nin →
    ops.lsinst a l i = .ok (l', a') →
    a.Ext a' ∧ l' < a'.nls ∧
      a'.lvls l' = (a.lvls l).map (Level.subst (a.inst i).ps (a.inst i).us)

/-- The level services keep the atom stores hash-consed (needed where ids are table keys:
`L2/Tab`; not part of `AtomOps.OK`, which `eval` alone needs). -/
structure AtomOps.KeepsInj (ops : AtomOps) : Prop where
  linst : ∀ (a a' : Atoms) (l i l' : Nat), a.Inj → ops.linst a l i = .ok (l', a') → a'.Inj
  lsinst : ∀ (a a' : Atoms) (l i l' : Nat), a.Inj → ops.lsinst a l i = .ok (l', a') → a'.Inj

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
  have hle : s.Le { s with atoms := a' } :=
    ⟨hx, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, rfl, fun _ _ h => h,
      fun _ _ h => h⟩
  exact ⟨hle, hwf.atoms.ext hx, hwf.nodes.ext hx, hwf.v0, fun id r h => (hwf.rows id r h).mono hle,
    fun f fr h => ⟨Nat.lt_of_lt_of_le (hwf.frames f fr h).1 hx.nin, (hwf.frames f fr h).2⟩,
    hwf.vnodup, hwf.fnodup, hwf.fcanon⟩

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

/-- **The frames `eval` builds are canonical** (`fr_make`, `fr_for`, `fr_build`: `trimGoI`). -/
theorem trimGoI_noTrail (m : Mask) : ∀ (xs : List Nat) (k : Nat), NoTrail (trimGoI m k xs)
  | [], k => by simp [trimGoI, NoTrail]
  | v :: vs, k => by
    have ih := trimGoI_noTrail m vs (k + 1)
    rw [trimGoI]
    dsimp only
    cases hr : trimGoI m (k + 1) vs with
    | nil =>
      by_cases hx : (if m.keep k = true then v else 0) = 0 <;> simp [NoTrail, hx]
    | cons y ys =>
      rw [hr] at ih
      simpa [NoTrail, List.getLast?_cons_cons] using ih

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
    · exact (hwf.frames env fr0 hfr).2 x hx) (trimGoI_noTrail _ _ _) h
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
          ⟨⟨⟨hok.1.1.1, Nat.lt_trans hok.1.1.2 hf.2⟩, fun y hy => by
            rcases List.mem_append.mp hy with hy | hy
            · exact ⟨(hok.1.2 y hy).1, Nat.lt_trans (hok.1.2 y hy).2 hf.2⟩
            · exact hm y hy⟩, by simp, hok.2.2⟩ (fun hh => nomatch hh) h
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
          ⟨⟨hf, hm⟩, by simp, r, hr, by
            cases r with
            | app hd args => exact absurd rfl (hna hd args)
            | _ => rfl⟩ (fun hh => nomatch hh) h'
        refine ⟨hle, hwf', h0, hv, ?_⟩
        rw [habs, List.map_cons,
          mkApp_of_not_app (by rw [hwf.absV_eq hr]; exact absRow_not_app hna)]
        simp [absRow]
      · exact nomatch h'

/-! ## The tables of `eval` -/

theorem linstM_c {ops : AtomOps} {s s1 : State} {l i l' : Nat}
    (h : linstM ops l i s = .ok (l', s1)) : s1.c = s.c := by
  unfold linstM at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · exact nomatch h

theorem lsinstM_c {ops : AtomOps} {s s1 : State} {l i l' : Nat}
    (h : lsinstM ops l i s = .ok (l', s1)) : s1.c = s.c := by
  unfold lsinstM at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · exact nomatch h

theorem frFor_c {s s1 : State} {env n f : Nat} (h : frFor env n s = .ok (f, s1)) :
    s1.c = s.c := by
  unfold frFor at h
  split at h
  · exact internF_c h
  · exact nomatch h

theorem mkApp2_c {s s' : State} {f v : Nat} {more : List Nat}
    (h : mkApp2 f more s = .ok (v, s')) : s'.c = s.c := by
  unfold mkApp2 at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · split at h
      · exact internV_c h
      · exact nomatch h
    · split at h
      · exact internV_c h
      · exact nomatch h
    · exact nomatch h

/-- The leaf cache read: the slot's content, if its key is this one. -/
def lcGet (ops : AtomOps) (s : State) (inst n : Nat) : Option Nat :=
  match assoc (ops.slot inst n) s.c.lc with
  | some (k, v) => if k = (inst, n) then some v else none
  | none => none

/-- The leaf cache write (the slot's earlier content is hidden). -/
def lcPut (ops : AtomOps) (inst n v : Nat) (s : State) : State :=
  { s with c := { s.c with lc := (ops.slot inst n, ((inst, n), v)) :: s.c.lc } }

def cvPut (c v : Nat) (s : State) : State :=
  { s with c := { s.c with cval := (c, v) :: s.c.cval } }

/-- The write after `force_app`: the `ev` entry. -/
def evPut (f n v : Nat) (s : State) : State :=
  { s with c := { s.c with ev := ((f, n), v) :: s.c.ev } }

/-- **The origin write of the writing copy** (`evalw_c`, lines `//W` of `11_eval.pkt`): the
value of a strict application gets the origin (trimmed frame, node) if it is a spine row and
has none.  The non-writing copy (`wr = false`) writes nothing. -/
def isAppAt (s : State) (v : Nat) : Bool :=
  match s.vals[v]? with
  | some r => r.isApp
  | none => false

def orgW (wr : Bool) (f n v : Nat) (s : State) : State :=
  if wr && isAppAt s v && (assoc v s.c.org).isNone then
    { s with c := { s.c with org := (v, (f, n)) :: s.c.org } }
  else s

/-- The origin entry a triple of ids denotes. -/
def absO (s : State) (p : Nat × (Nat × Nat)) : OrgE :=
  (absV s p.1, absN s.atoms s.nodes p.2.2, (absF s p.2.1).inst, (absF s p.2.1).slots)

/-- **What a run of `eval` leaves outside its own tables**: the stores grow; the tables of
`L2/Tab` are untouched; hash-consed atom stores stay so; the origin column grows at the front,
only in the writing copy, and every new origin is one of the list `L` (in every later
state). -/
structure Fr (ops : AtomOps) (wr : Bool) (s s' : State) (L : List OrgE) : Prop where
  le : s.Le s'
  t : s'.c.t = s.c.t
  inj : ops.KeepsInj → s.atoms.Inj → s'.atoms.Inj
  org : ∃ more, s'.c.org = more ++ s.c.org ∧ (wr = false → more = []) ∧
    ∀ p ∈ more, ∀ s'', s'.Le s'' → absO s'' p ∈ L

theorem Fr.same {ops : AtomOps} {wr : Bool} {s s' : State} {L : List OrgE} (hle : s.Le s')
    (ha : s'.atoms = s.atoms) (ht : s'.c.t = s.c.t) (ho : s'.c.org = s.c.org) :
    Fr ops wr s s' L :=
  ⟨hle, ht, fun _ h => ha ▸ h, [], ho, fun _ => rfl, fun _ hp => nomatch hp⟩

theorem Fr.of_c {ops : AtomOps} {wr : Bool} {s s' : State} {L : List OrgE} (hle : s.Le s')
    (ha : s'.atoms = s.atoms) (hc : s'.c = s.c) : Fr ops wr s s' L :=
  Fr.same hle ha (by rw [hc]) (by rw [hc])

theorem Fr.refl {ops : AtomOps} {wr : Bool} (s : State) {L : List OrgE} : Fr ops wr s s L :=
  Fr.same (.refl _) rfl rfl rfl

theorem Fr.trans {ops : AtomOps} {wr : Bool} {s s1 s2 : State} {L1 L2 : List OrgE}
    (h1 : Fr ops wr s s1 L1) (h2 : Fr ops wr s1 s2 L2) : Fr ops wr s s2 (L1 ++ L2) := by
  obtain ⟨m1, e1, w1, c1⟩ := h1.org
  obtain ⟨m2, e2, w2, c2⟩ := h2.org
  refine ⟨h1.le.trans h2.le, h2.t.trans h1.t, fun hk hi => h2.inj hk (h1.inj hk hi), m2 ++ m1,
    by rw [e2, e1, List.append_assoc], fun hw => by rw [w1 hw, w2 hw]; rfl, fun p hp s'' hle => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact List.mem_append_right _ (c2 p hp s'' hle)
  · exact List.mem_append_left _ (c1 p hp s'' (h2.le.trans hle))

theorem Fr.sub {ops : AtomOps} {wr : Bool} {s s' : State} {L L' : List OrgE}
    (h : Fr ops wr s s' L) (hL : ∀ x ∈ L, x ∈ L') : Fr ops wr s s' L' :=
  let ⟨m, e, w, c⟩ := h.org
  ⟨h.le, h.t, h.inj, m, e, w, fun p hp s'' hle => hL _ (c p hp s'' hle)⟩

theorem Fr.nil {ops : AtomOps} {wr : Bool} {s s' : State} {L : List OrgE}
    (h : Fr ops wr s s' []) : Fr ops wr s s' L := h.sub fun _ hx => nomatch hx

theorem Fr.trans0 {ops : AtomOps} {wr : Bool} {s s1 s2 : State} {L : List OrgE}
    (h1 : Fr ops wr s s1 []) (h2 : Fr ops wr s1 s2 L) : Fr ops wr s s2 L := h1.trans h2

theorem Fr.trans1 {ops : AtomOps} {wr : Bool} {s s1 s2 : State} {L : List OrgE}
    (h1 : Fr ops wr s s1 L) (h2 : Fr ops wr s1 s2 []) : Fr ops wr s s2 L :=
  (h1.trans h2).sub fun x hx => by simpa using hx

theorem internV_atoms {s s' : State} {r : VRec} {v : Nat} (h : internV r s = .ok (v, s')) :
    s'.atoms = s.atoms := by
  unfold internV at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · exact nomatch h

theorem internF_atoms {s s' : State} {fr : FRec} {f : Nat} (h : internF fr s = .ok (f, s')) :
    s'.atoms = s.atoms := by
  unfold internF at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · exact nomatch h

theorem Fr.internV {ops : AtomOps} {wr : Bool} {s s' : State} {r : VRec} {v : Nat}
    {L : List OrgE} (hle : s.Le s') (h : internV r s = .ok (v, s')) : Fr ops wr s s' L :=
  Fr.of_c hle (internV_atoms h) (internV_c h)

theorem Fr.frFor {ops : AtomOps} {wr : Bool} {s s' : State} {env n f : Nat} {L : List OrgE}
    (hle : s.Le s') (h : frFor env n s = .ok (f, s')) : Fr ops wr s s' L := by
  refine Fr.of_c hle ?_ (frFor_c h)
  unfold NM.L2.frFor at h
  split at h
  · exact internF_atoms h
  · exact nomatch h

theorem Fr.mkApp2 {ops : AtomOps} {wr : Bool} {s s' : State} {f v : Nat} {more : List Nat}
    {L : List OrgE} (hle : s.Le s') (h : mkApp2 f more s = .ok (v, s')) : Fr ops wr s s' L := by
  refine Fr.of_c hle ?_ (mkApp2_c h)
  unfold NM.L2.mkApp2 at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · split at h
      · exact internV_atoms h
      · exact nomatch h
    · split at h
      · exact internV_atoms h
      · exact nomatch h
    · exact nomatch h

theorem Fr.linst {ops : AtomOps} {wr : Bool} {s s1 : State} {l i l' : Nat} {L : List OrgE}
    (hle : s.Le s1) (h : linstM ops l i s = .ok (l', s1)) : Fr ops wr s s1 L := by
  unfold linstM at h
  split at h
  · rename_i l2 a' hl2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hle, rfl, fun hk hi => hk.linst _ _ _ _ _ hi hl2, [], rfl, fun _ => rfl,
      fun _ hp => nomatch hp⟩
  · exact nomatch h

theorem Fr.lsinst {ops : AtomOps} {wr : Bool} {s s1 : State} {l i l' : Nat} {L : List OrgE}
    (hle : s.Le s1) (h : lsinstM ops l i s = .ok (l', s1)) : Fr ops wr s s1 L := by
  unfold lsinstM at h
  split at h
  · rename_i l2 a' hl2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hle, rfl, fun hk hi => hk.lsinst _ _ _ _ _ hi hl2, [], rfl, fun _ => rfl,
      fun _ hp => nomatch hp⟩
  · exact nomatch h

/-- The claim of an `ev` entry and of an origin: `v` is the value of node `n` under every frame
whose trimming for `n` is the frame `f`. -/
def EvRow (s : State) (f n v : Nat) : Prop :=
  (∃ fr, s.frames[f]? = some fr) ∧ n < s.nodes.size ∧ (0 < v ∧ v < s.vals.size) ∧
    ∀ F : Frame, trimFor (absN s.atoms s.nodes n) F = absF s f →
      NM.eval (absN s.atoms s.nodes n) F = some (absV s v)

/-- The claim of a leaf-cache entry: `v` is the value of the (sort or constant) node `n` at the
instance `inst`. -/
def LeafRow (s : State) (inst n v : Nat) : Prop :=
  inst < s.atoms.nin ∧ n < s.nodes.size ∧ (0 < v ∧ v < s.vals.size) ∧
    NM.eval (absN s.atoms s.nodes n) ⟨s.atoms.inst inst, []⟩ = some (absV s v)

def CvRow (s : State) (c v : Nat) : Prop :=
  (0 < v ∧ v < s.vals.size) ∧ absV s v = .const (s.atoms.name c) []

/-- Trimming is idempotent. -/
theorem trimGo_idem (m : Mask) : ∀ (env : List Val) (k : Nat),
    trimGo m k (trimGo m k env) = trimGo m k env
  | [], _ => rfl
  | v :: vs, k => by
    have ih := trimGo_idem m vs (k + 1)
    by_cases hc : ((trimGo m (k + 1) vs).isEmpty && (if m.keep k then v else Val.dummy).isDummy)
        = true
    · simp only [trimGo, hc, ↓reduceIte]
    · simp only [trimGo, hc, Bool.false_eq_true, ↓reduceIte, ih]
      have hx : (if m.keep k then (if m.keep k then v else Val.dummy) else Val.dummy) =
          (if m.keep k then v else Val.dummy) := by split <;> rfl
      rw [hx]
      simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem trimFor_idem (e : Expr) (fr : Frame) : trimFor e (trimFor e fr) = trimFor e fr := by
  unfold trimFor
  simp only [trimGo_idem]
  cases e.hasLevelParam <;> rfl

/-- What an origin says beyond its `ev` row: the value is a spine row (`evalw_c` writes the
column of a `V_APP` value only), and the recorded frame is a frame trimmed for the node (the
key of the `ev` entry). -/
def OrgT (s : State) (f n v : Nat) : Prop :=
  isAppAt s v = true ∧
    trimFor (absN s.atoms s.nodes n) (absF s f) = absF s f

/-- The strictness test survives every growth of the stores. -/
theorem strictHead2_le {s s' : State} (hle : s.Le s') {hn fr : Nat}
    (h : strictHead2 s hn fr = true) : strictHead2 s' hn fr = true := by
  unfold strictHead2 at h ⊢
  cases he : s.nodes[hn]? with
  | none => rw [he] at h; exact nomatch h
  | some e =>
    rw [he] at h
    rw [hle.nodes hn e he]
    dsimp only at h ⊢
    cases hr : e.row with
    | bvar i =>
      rw [hr] at h
      dsimp only at h ⊢
      have hl : frLookup s' fr i = frLookup s fr i := by
        unfold frLookup kidsF
        cases hf : s.frames[fr]? with
        | some r => rw [hle.frames fr r hf]
        | none =>
          exfalso
          have h0 : frLookup s fr i = 0 := by unfold frLookup kidsF; rw [hf]; rfl
          rw [ite_eq_left h0] at h; exact nomatch h
      rw [hl]
      split at h
      · exact nomatch h
      · rename_i h0
        rw [ite_eq_right h0]
        cases hv : s.vals[frLookup s fr i]? with
        | none => rw [hv] at h; exact nomatch h
        | some r => rw [hv] at h; rw [hle.vals _ r hv]; exact h
    | _ => first | rfl | (rw [hr] at h; exact h)

/-- **An `ev` entry exists only at a strict head** (the program probes `T_EV` before the
strictness test, `eval_app2`, `11_eval.pk:57-81` at nm-pancake 552abcc; L2a tests first): the
node of the entry is an application whose head is strict under the entry's frame. -/
def EvStrict (s : State) (f n : Nat) : Prop :=
  ∃ e a x hd, s.nodes[n]? = some e ∧ e.row = .app a x hd ∧ strictHead2 s hd f = true

theorem EvStrict.mono {s s' : State} {f n : Nat} (hle : s.Le s') (h : EvStrict s f n) :
    EvStrict s' f n := by
  obtain ⟨e, a, x, hd, hn, hr, hs⟩ := h
  exact ⟨e, a, x, hd, hle.nodes n e hn, hr, strictHead2_le hle hs⟩

/-- The row of an id (`none` outside the store). -/
def rowD (s : State) (v : Nat) : VRec := (s.vals[v]?).getD .none

theorem rowD_of {s : State} {v : Nat} {r : VRec} (h : s.vals[v]? = some r) : rowD s v = r := by
  simp [rowD, h]

/-- The row of a node id. -/
def nodeRow (s : State) (n : Nat) : Option NRec := (s.nodes[n]?).map (·.row)

/-- What a `∀` row holds: the domain node, the body node, the frame. -/
def piKids (s : State) (v : Nat) : Option (Nat × Nat × Nat) :=
  match rowD s v with
  | .pi n f =>
    match nodeRow s n with
    | some (.pi d b) => some (d, b, f)
    | _ => none
  | _ => none

theorem piKids_le {s s' : State} (hle : s.Le s') {w : Nat} {q : Nat × Nat × Nat} (h : piKids s w = some q) :
    piKids s' w = some q := by
  unfold piKids rowD at h ⊢
  cases hr : s.vals[w]? with
  | none => rw [hr] at h; exact nomatch h
  | some r =>
    rw [hr] at h
    rw [hle.vals w r hr]
    cases r with
    | pi n f =>
      unfold nodeRow at h ⊢
      dsimp only [Option.getD_some] at h ⊢
      cases hn : s.nodes[n]? with
      | none => rw [hn] at h; exact nomatch h
      | some e => rw [hn] at h; rw [hle.nodes n e hn]; exact h
    | _ => exact nomatch h

theorem nodeRow_le {s s' : State} (hle : s.Le s') {n : Nat} {r : NRec} (h : nodeRow s n = some r) :
    nodeRow s' n = some r := by
  unfold nodeRow at h ⊢
  cases hn : s.nodes[n]? with
  | none => rw [hn] at h; exact nomatch h
  | some e => rw [hn] at h; rw [hle.nodes n e hn]; exact h

/-- What a type with a domain holds (a `∀` value or a λ-type): the domain node, the body node, the frame. -/
def domKids (s : State) : T2 → Option (Nat × Nat × Nat)
  | .val w => piKids s w
  | .lamTy n f =>
    match nodeRow s n with
    | some (.lam d b) => some (d, b, f)
    | _ => none

theorem domKids_lam {s : State} {n f d b : Nat} (h : nodeRow s n = some (.lam d b)) :
    domKids s (.lamTy n f) = some (d, b, f) := by
  unfold domKids; dsimp only; rw [h]

theorem domKids_le {s s' : State} (hle : s.Le s') {T : T2} {q : Nat × Nat × Nat} (h : domKids s T = some q) :
    domKids s' T = some q := by
  cases T with
  | val w => exact piKids_le hle h
  | lamTy n f =>
    unfold domKids at h ⊢
    dsimp only at h ⊢
    cases hr : nodeRow s n with
    | none => rw [hr] at h; exact nomatch h
    | some r => rw [hr] at h; rw [nodeRow_le hle hr]; exact h

/-- The claim of an entry of `dom`: `d` is the domain of `T`. -/
def DomRow (s : State) (T : T2) (d : Nat) : Prop :=
  (0 < d ∧ d < s.vals.size) ∧ ∃ pd pb f, domKids s T = some (pd, pb, f) ∧
    pd < s.nodes.size ∧ (∃ fr, s.frames[f]? = some fr) ∧ NM.eval (absN s.atoms s.nodes pd) (absF s f) = some (absV s d)

theorem DomRow.mono {s s' : State} {T : T2} {d : Nat} (hwf : s.WF) (hle : s.Le s') (h : DomRow s T d) : DomRow s' T d := by
  obtain ⟨hd, pd, pb, f, h1, h2, ⟨fr, h3⟩, h4⟩ := h
  refine ⟨⟨hd.1, hle.vlt hd.2⟩, pd, pb, f, domKids_le hle h1, hle.nlt h2, ⟨fr, hle.frames f fr h3⟩, ?_⟩
  rw [absN_le hwf hle h2, absF_le hwf hle h3, absV_le' hwf hle hd.2]
  exact h4

theorem assoc_ne_none {κ ν : Type} [DecidableEq κ] {k : κ} : ∀ {l : List (κ × ν)}, assoc k l = none → ∀ p ∈ l, p.1 ≠ k
  | (k', v') :: l, h, p, hp, e => by
    rw [assoc] at h
    split at h
    · exact nomatch h
    · rename_i hne
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hne e
      · exact assoc_ne_none h p hp e

/-- **The origins and the entries of `ev`**: a value has one origin at most, and the origin's
entry of `ev` is that value. -/
def OrgEv (org : List (Nat × (Nat × Nat))) (ev : List ((Nat × Nat) × Nat)) : Prop :=
  (org.map Prod.fst).Nodup ∧ ∀ p ∈ org, assoc p.2 ev = some p.1

/-- **The invariant of the tables of `eval`**: every entry is the L1 function on the
abstractions (`L2-ARCH.md` §5). -/
structure State.COK (s : State) : Prop where
  ev : ∀ p ∈ s.c.ev, EvRow s p.1.1 p.1.2 p.2
  lc : ∀ p ∈ s.c.lc, LeafRow s p.2.1.1 p.2.1.2 p.2.2
  cval : ∀ p ∈ s.c.cval, CvRow s p.1 p.2
  org : ∀ p ∈ s.c.org, EvRow s p.2.1 p.2.2 p.1
  orgT : ∀ p ∈ s.c.org, OrgT s p.2.1 p.2.2 p.1
  evS : ∀ p ∈ s.c.ev, EvStrict s p.1.1 p.1.2
  dom : ∀ p ∈ s.c.t.dom, DomRow s p.1 p.2
  orgE : OrgEv s.c.org s.c.ev

theorem isAppAt_le {s s' : State} (hle : s.Le s') {v : Nat} (h : isAppAt s v = true) :
    isAppAt s' v = true := by
  unfold isAppAt at h ⊢
  cases hr : s.vals[v]? with
  | none => rw [hr] at h; exact nomatch h
  | some r => rw [hr] at h; rw [hle.vals v r hr]; exact h

theorem OrgT.mono {s s' : State} {f n v : Nat} (hwf : s.WF) (hle : s.Le s')
    (hev : EvRow s f n v) (h : OrgT s f n v) : OrgT s' f n v := by
  obtain ⟨⟨fr, hfr⟩, hn, -, -⟩ := hev
  refine ⟨isAppAt_le hle h.1, ?_⟩
  rw [absN_le hwf hle hn, absF_le hwf hle hfr]
  exact h.2

theorem EvRow.mono {s s' : State} {f n v : Nat} (hwf : s.WF) (hle : s.Le s')
    (h : EvRow s f n v) : EvRow s' f n v := by
  obtain ⟨⟨fr, hfr⟩, hn, hv, hev⟩ := h
  refine ⟨⟨fr, hle.frames f fr hfr⟩, hle.nlt hn, ⟨hv.1, hle.vlt hv.2⟩, ?_⟩
  rw [absN_le hwf hle hn, absF_le hwf hle hfr, absV_le' hwf hle hv.2]
  exact hev

theorem LeafRow.mono {s s' : State} {i n v : Nat} (hwf : s.WF) (hle : s.Le s')
    (h : LeafRow s i n v) : LeafRow s' i n v := by
  obtain ⟨hi, hn, hv, hev⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hi hle.atoms.nin, hle.nlt hn, ⟨hv.1, hle.vlt hv.2⟩, ?_⟩
  rw [absN_le hwf hle hn, hle.atoms.inst i hi, absV_le' hwf hle hv.2]
  exact hev

theorem CvRow.mono {s s' : State} {c v : Nat} (hwf : s.WF) (hle : s.Le s')
    (h : CvRow s c v) : CvRow s' c v :=
  ⟨⟨h.1.1, hle.vlt h.1.2⟩, by rw [absV_le' hwf hle h.1.2, hle.atoms.name]; exact h.2⟩

/-- The entries survive every growth of the stores. -/
theorem State.COK.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') (hc : s'.c = s.c)
    (h : s.COK) : s'.COK := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hc]
  · exact fun p hp => (h.ev p hp).mono hwf hle
  · exact fun p hp => (h.lc p hp).mono hwf hle
  · exact fun p hp => (h.cval p hp).mono hwf hle
  · exact fun p hp => (h.org p hp).mono hwf hle
  · exact fun p hp => (h.orgT p hp).mono hwf hle (h.org p hp)
  · exact fun p hp => (h.evS p hp).mono hle
  · exact fun p hp => (h.dom p hp).mono hwf hle
  · exact h.orgE

theorem lcPut_spec {ops : AtomOps} {s : State} {i n v : Nat} (hwf : s.WF) (hc : s.COK) (h : LeafRow s i n v) :
    s.Le (lcPut ops i n v s) ∧ (lcPut ops i n v s).WF ∧ (lcPut ops i n v s).COK := by
  obtain ⟨hle, hwf'⟩ := hwf.setC { s.c with lc := (ops.slot i n, ((i, n), v)) :: s.c.lc }
  refine ⟨hle, hwf', fun p hp => (hc.ev p hp).mono hwf hle, fun p hp => ?_,
    fun p hp => (hc.cval p hp).mono hwf hle, fun p hp => (hc.org p hp).mono hwf hle,
    fun p hp => (hc.orgT p hp).mono hwf hle (hc.org p hp), fun p hp => (hc.evS p hp).mono hle,
    fun p hp => (hc.dom p hp).mono hwf hle, hc.orgE⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h.mono hwf hle
  · exact (hc.lc p hp).mono hwf hle

theorem cvPut_spec {s : State} {c v : Nat} (hwf : s.WF) (hc : s.COK) (h : CvRow s c v) :
    s.Le (cvPut c v s) ∧ (cvPut c v s).WF ∧ (cvPut c v s).COK := by
  obtain ⟨hle, hwf'⟩ := hwf.setC { s.c with cval := (c, v) :: s.c.cval }
  refine ⟨hle, hwf', fun p hp => (hc.ev p hp).mono hwf hle, fun p hp => (hc.lc p hp).mono hwf hle,
    fun p hp => ?_, fun p hp => (hc.org p hp).mono hwf hle,
    fun p hp => (hc.orgT p hp).mono hwf hle (hc.org p hp), fun p hp => (hc.evS p hp).mono hle,
    fun p hp => (hc.dom p hp).mono hwf hle, hc.orgE⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h.mono hwf hle
  · exact (hc.cval p hp).mono hwf hle

theorem evPut_spec {s : State} {f n v : Nat} (hwf : s.WF) (hc : s.COK) (h : EvRow s f n v)
    (hS : EvStrict s f n) (hN : assoc (f, n) s.c.ev = none) :
    s.Le (evPut f n v s) ∧ (evPut f n v s).WF ∧ (evPut f n v s).COK := by
  obtain ⟨hle, hwf'⟩ := hwf.setC { s.c with ev := ((f, n), v) :: s.c.ev }
  refine ⟨hle, hwf', fun p hp => ?_, fun p hp => (hc.lc p hp).mono hwf hle,
    fun p hp => (hc.cval p hp).mono hwf hle, fun p hp => (hc.org p hp).mono hwf hle,
    fun p hp => (hc.orgT p hp).mono hwf hle (hc.org p hp), fun p hp => ?_,
    fun p hp => (hc.dom p hp).mono hwf hle, hc.orgE.1, fun p hp => ?_⟩
  rotate_right
  · have q := hc.orgE.2 p hp
    show assoc p.2 (((f, n), v) :: s.c.ev) = _
    rw [assoc]
    split
    · rename_i e
      rw [← e, hN] at q
      exact nomatch q
    · exact q
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact h.mono hwf hle
    · exact (hc.ev p hp).mono hwf hle
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact hS.mono hle
    · exact (hc.evS p hp).mono hle

/-- An origin entry denotes the same in every later state. -/
theorem absO_le {s s' : State} {f n v : Nat} (hwf : s.WF) (hle : s.Le s')
    (h : EvRow s f n v) : absO s' (v, (f, n)) = absO s (v, (f, n)) := by
  obtain ⟨⟨fr, hfr⟩, hn, hv, -⟩ := h
  simp only [absO]
  rw [absN_le hwf hle hn, absF_le hwf hle hfr, absV_le' hwf hle hv.2]

/-- The origin write keeps the invariants; the entry it may add is the one of the row. -/
theorem orgW_spec {ops : AtomOps} {wr : Bool} {s : State} {f n v : Nat} (hwf : s.WF)
    (hc : s.COK) (h : EvRow s f n v)
    (ht : trimFor (absN s.atoms s.nodes n) (absF s f) = absF s f) (hA : assoc (f, n) s.c.ev = some v) :
    s.Le (orgW wr f n v s) ∧ (orgW wr f n v s).WF ∧ (orgW wr f n v s).COK ∧
      Fr ops wr s (orgW wr f n v s) [absO s (v, (f, n))] := by
  unfold orgW
  by_cases hcond : (wr && isAppAt s v && (assoc v s.c.org).isNone) = true
  · simp only [hcond, ↓reduceIte]
    obtain ⟨hle, hwf'⟩ := hwf.setC { s.c with org := (v, (f, n)) :: s.c.org }
    refine ⟨hle, hwf', ⟨fun p hp => (hc.ev p hp).mono hwf hle,
      fun p hp => (hc.lc p hp).mono hwf hle, fun p hp => (hc.cval p hp).mono hwf hle,
      fun p hp => ?_, fun p hp => ?_, fun p hp => (hc.evS p hp).mono hle,
      fun p hp => (hc.dom p hp).mono hwf hle, ?_, fun p hp => ?_⟩, hle, rfl,
      fun _ hi => hi, [(v, (f, n))], rfl,
      fun hw => ?_, fun p hp s'' hle'' => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h.mono hwf hle
      · exact (hc.org p hp).mono hwf hle
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine OrgT.mono hwf hle h ⟨?_, ht⟩
        simp only [Bool.and_eq_true] at hcond
        exact hcond.1.2
      · exact (hc.orgT p hp).mono hwf hle (hc.org p hp)
    · simp only [Bool.and_eq_true] at hcond
      have hnn : assoc v s.c.org = none := Option.isNone_iff_eq_none.mp hcond.2
      refine List.nodup_cons.mpr ⟨fun hm => ?_, hc.orgE.1⟩
      obtain ⟨p, hp, hpv⟩ := List.mem_map.mp hm
      exact assoc_ne_none hnn p hp hpv
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hA
      · exact hc.orgE.2 p hp
    · subst hw; simp at hcond
    · rw [List.mem_singleton.mp hp, absO_le hwf (hle.trans hle'') h]
      exact List.mem_singleton.mpr rfl
  · simp only [hcond]
    exact ⟨.refl _, hwf, hc, Fr.refl _⟩

theorem lcGet_mem {ops : AtomOps} {s : State} {i n v : Nat} (h : lcGet ops s i n = some v) :
    (ops.slot i n, ((i, n), v)) ∈ s.c.lc := by
  unfold lcGet at h
  split at h
  · rename_i k v' ha
    split at h
    · rename_i hk
      obtain rfl := Option.some.inj h
      subst hk
      exact assoc_mem ha
    · exact nomatch h
  · exact nomatch h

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
/-- **`eval`** on the flat stores, with its tables: `eval`, `eval_c`, `force_app` of
`11_eval.pk` (`wr = false`) and the writing copy `evalw`, `evalw_c`, `force_appw`
(`wr = true`), which differ in the origin write only; nested evaluations stay in the copy
they are in. -/
def eval (ops : AtomOps) (wr : Bool) : Nat → Nat → Nat → M Nat
  | 0, _, _ => fun _ => .error .fuel
  | k + 1, n, env => fun s =>
    match s.nodes[n]? with
    | none => .error .internal
    | some e =>
      match e.row with
      | .bvar i => if frLookup s env i = 0 then .error .loose else .ok (frLookup s env i, s)
      | .sort l =>
        match lcGet ops s (instOf s env e.lp) n with
        | some v => .ok (v, s)
        | none => do
          let (l', s1) ← linstM ops l (instOf s env e.lp) s
          let (v, s2) ← internV (.sort l') s1
          pure (v, lcPut ops (instOf s env e.lp) n v s2)
      | .const c ls =>
        if ls = 0 then
          match assoc c s.c.cval with
          | some v => .ok (v, s)
          | none => do
            let (v, s1) ← internV (.const c 0) s
            pure (v, cvPut c v s1)
        else
          match lcGet ops s (instOf s env e.lp) n with
          | some v => .ok (v, s)
          | none => do
            let (ls', s1) ← lsinstM ops ls (instOf s env e.lp) s
            let (v, s2) ← internV (.const c ls') s1
            pure (v, lcPut ops (instOf s env e.lp) n v s2)
      | .lit kd x => internV (.lit kd x) s
      | .proj sn i e' => do
        let (v, s1) ← eval ops wr k e' env s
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
        if strictHead2 s1 hn f then
          match assoc (f, n) s1.c.ev with
          | some v => pure (v, orgW wr f n v s1)
          | none => do
            let (p, s2) ← evalSp ops wr k n f s1
            let (v, s3) ← mkApp2 p.1 p.2 s2
            pure (v, orgW wr f n v (evPut f n v s3))
        else internV (.thunk n f) s1
/-- The head value and the argument values of a strict spine (`force_app`'s loops). -/
def evalSp (ops : AtomOps) (wr : Bool) : Nat → Nat → Nat → M (Nat × List Nat)
  | 0, _, _ => fun _ => .error .fuel
  | k + 1, n, fr => fun s =>
    match s.nodes[n]? with
    | none => .error .internal
    | some e =>
      match e.row with
      | .app f x _ => do
        let (p, s1) ← evalSp ops wr k f fr s
        let (v, s2) ← eval ops wr k x fr s1
        pure ((p.1, p.2 ++ [v]), s2)
      | _ => do
        let (h, s1) ← eval ops wr k n fr s
        pure ((h, []), s1)
end

/-! ## The entries of `ev` at larger nodes -/

theorem internV_nodes {s s' : State} {r : VRec} {v : Nat} (h : internV r s = .ok (v, s')) : s'.nodes = s.nodes := by
  unfold internV at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · exact nomatch h

theorem frFor_nodes {s s1 : State} {env n f : Nat} (h : frFor env n s = .ok (f, s1)) : s1.nodes = s.nodes := by
  unfold frFor at h
  split at h
  · unfold internF at h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
      · exact nomatch h
  · exact nomatch h

theorem mkApp2_nodes {s s' : State} {f v : Nat} {more : List Nat} (h : mkApp2 f more s = .ok (v, s')) : s'.nodes = s.nodes := by
  unfold mkApp2 at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · split at h
      · exact internV_nodes h
      · exact nomatch h
    · split at h
      · exact internV_nodes h
      · exact nomatch h
    · exact nomatch h

/-- What a step on the node `n` leaves alone. -/
def EvUp (n : Nat) (s s' : State) : Prop :=
  s'.nodes = s.nodes ∧ ∀ f m, n < m → assoc (f, m) s'.c.ev = assoc (f, m) s.c.ev

theorem EvUp.of {n : Nat} {s s' : State} (h1 : s'.nodes = s.nodes) (h2 : s'.c.ev = s.c.ev) : EvUp n s s' :=
  ⟨h1, fun _ _ _ => by rw [h2]⟩

theorem EvUp.trans {n k : Nat} {s s1 s2 : State} (h : EvUp k s s1) (h' : EvUp n s1 s2) (hk : k ≤ n) : EvUp n s s2 :=
  ⟨h'.1.trans h.1, fun f m hm => (h'.2 f m hm).trans (h.2 f m (by omega))⟩

theorem orgW_ev {wr : Bool} {f n v : Nat} {s : State} : (orgW wr f n v s).c.ev = s.c.ev ∧ (orgW wr f n v s).nodes = s.nodes := by
  unfold orgW; split <;> exact ⟨rfl, rfl⟩

/-- **`eval` at the node `n` writes entries of `ev` at nodes up to `n` only.** -/
theorem eval_evUp {ops : AtomOps} {wr : Bool} : ∀ (k n env v : Nat) (s s' : State), (∀ (m : Nat) (e : NEnt), s.nodes[m]? = some e → ∀ x ∈ e.row.kids, x < m) →
    (eval ops wr k n env s = .ok (v, s') → EvUp n s s')
  | 0, _, _, _, _, _, _ => fun h => by simp [eval] at h
  | k + 1, n, env, v, s, s', hk => fun h => by
    have ihS : ∀ (j n : Nat), j ≤ k → ∀ (env : Nat) (p : Nat × List Nat) (s s' : State), (∀ (m : Nat) (e : NEnt), s.nodes[m]? = some e → ∀ x ∈ e.row.kids, x < m) → evalSp ops wr j n env s = .ok (p, s') → EvUp n s s' := by
      intro j
      induction j with
      | zero => intro n _ env p s s' _ h; simp [evalSp] at h
      | succ j ih =>
        intro n hj env p s s' hk h
        rw [evalSp] at h; dsimp only at h
        split at h
        · exact nomatch h
        rename_i e he
        have hd : ∀ {p : Nat × List Nat}, (do
            let (h, s1) ← eval ops wr j n env s
            pure ((h, []), s1) : Except Err ((Nat × List Nat) × State)) = .ok (p, s') → EvUp n s s' := fun {p} h => by
          obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact eval_evUp j n env w s s1 hk h1
        cases hrow : e.row with
        | app f x _ =>
          simp only [hrow] at h
          obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
          obtain ⟨⟨w', s2⟩, h2, h⟩ := ebind_ok.mp h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          have kf : f < n := hk n e he f (by rw [hrow]; simp [NRec.kids])
          have kx : x < n := hk n e he x (by rw [hrow]; simp [NRec.kids])
          have u1 := ih f (by omega) env w s s1 hk h1
          have u2 := eval_evUp j x env w' s1 s2 (by rw [u1.1]; exact hk) h2
          exact ⟨u2.1.trans u1.1, fun f' m hm => (u2.2 f' m (by omega)).trans (u1.2 f' m (by omega))⟩
        | _ => simp only [hrow] at h; exact hd h
    rw [eval] at h; dsimp only at h
    split at h
    · exact nomatch h
    rename_i e he
    cases hrow : e.row with
    | bvar i =>
      simp only [hrow] at h
      split at h
      · exact nomatch h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact .of rfl rfl
    | sort l =>
      simp only [hrow] at h
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact .of rfl rfl
      · obtain ⟨⟨l', s1⟩, h1, h⟩ := ebind_ok.mp h
        obtain ⟨⟨w, s2⟩, h2, h⟩ := ebind_ok.mp h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have n1 : s1.nodes = s.nodes := by
          unfold linstM at h1
          split at h1
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h1); rfl
          · exact nomatch h1
        exact .of ((internV_nodes h2).trans n1) (by show s2.c.ev = _; rw [internV_c h2, linstM_c h1])
    | const c ls =>
      simp only [hrow] at h
      split at h
      · split at h
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact .of rfl rfl
        · obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact .of (by show s1.nodes = _; exact internV_nodes h1) (by show s1.c.ev = _; rw [internV_c h1])
      · split at h
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact .of rfl rfl
        · obtain ⟨⟨l', s1⟩, h1, h⟩ := ebind_ok.mp h
          obtain ⟨⟨w, s2⟩, h2, h⟩ := ebind_ok.mp h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          have n1 : s1.nodes = s.nodes := by
            unfold lsinstM at h1
            split at h1
            · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h1); rfl
            · exact nomatch h1
          exact .of ((internV_nodes h2).trans n1) (by show s2.c.ev = _; rw [internV_c h2, lsinstM_c h1])
    | lit kd x => simp only [hrow] at h; exact .of (internV_nodes h) (by rw [internV_c h])
    | proj sn i x =>
      simp only [hrow] at h
      obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
      have kx : x < n := hk n e he x (by rw [hrow]; simp [NRec.kids])
      exact (eval_evUp k x env w s s1 hk h1).trans (.of (internV_nodes h) (by rw [internV_c h])) (Nat.le_of_lt kx)
    | lam a b =>
      simp only [hrow] at h
      obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
      exact .of ((internV_nodes h).trans (frFor_nodes h1)) (by rw [internV_c h, frFor_c h1])
    | pi a b =>
      simp only [hrow] at h
      obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
      exact .of ((internV_nodes h).trans (frFor_nodes h1)) (by rw [internV_c h, frFor_c h1])
    | letE a b c =>
      simp only [hrow] at h
      obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
      exact .of ((internV_nodes h).trans (frFor_nodes h1)) (by rw [internV_c h, frFor_c h1])
    | app f x hd =>
      simp only [hrow] at h
      obtain ⟨⟨g, s1⟩, h1, h⟩ := ebind_ok.mp h
      have u1 : EvUp n s s1 := .of (frFor_nodes h1) (by rw [frFor_c h1])
      dsimp only at h
      split at h
      · split at h
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact u1.trans (.of orgW_ev.2 orgW_ev.1) (Nat.le_refl _)
        · obtain ⟨⟨p, s2⟩, h2, h⟩ := ebind_ok.mp h
          obtain ⟨⟨w, s3⟩, h3, h⟩ := ebind_ok.mp h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          have u2 := ihS k n (Nat.le_refl _) g p s1 s2 (by rw [u1.1]; exact hk) h2
          refine (u1.trans u2 (Nat.le_refl _)).trans ⟨orgW_ev.2.trans (by show s3.nodes = _; exact mkApp2_nodes h3), fun f' m hm => ?_⟩ (Nat.le_refl _)
          rw [orgW_ev.1]
          show assoc (f', m) (((g, n), w) :: s3.c.ev) = _
          rw [assoc, ite_eq_right (fun q => by have := (Prod.mk.inj q).2; omega), mkApp2_c h3]
      · exact u1.trans (.of (internV_nodes h) (by rw [internV_c h])) (Nat.le_refl _)
termination_by k => k
decreasing_by all_goals omega

theorem evalSp_evUp {ops : AtomOps} {wr : Bool} : ∀ (k n env : Nat) (p : Nat × List Nat) (s s' : State), (∀ (m : Nat) (e : NEnt), s.nodes[m]? = some e → ∀ x ∈ e.row.kids, x < m) →
    evalSp ops wr k n env s = .ok (p, s') → EvUp n s s'
  | 0, _, _, _, _, _, _ => fun h => by simp [evalSp] at h
  | k + 1, n, env, p, s, s', hk => fun h => by
    rw [evalSp] at h; dsimp only at h
    split at h
    · exact nomatch h
    rename_i e he
    have hd : ∀ {p : Nat × List Nat}, (do
        let (h, s1) ← eval ops wr k n env s
        pure ((h, []), s1) : Except Err ((Nat × List Nat) × State)) = .ok (p, s') → EvUp n s s' := fun {p} h => by
      obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact eval_evUp k n env w s s1 hk h1
    cases hrow : e.row with
    | app f x _ =>
      simp only [hrow] at h
      obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨⟨w', s2⟩, h2, h⟩ := ebind_ok.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      have kf : f < n := hk n e he f (by rw [hrow]; simp [NRec.kids])
      have kx : x < n := hk n e he x (by rw [hrow]; simp [NRec.kids])
      have u1 := evalSp_evUp k f env w s s1 hk h1
      have u2 := eval_evUp k x env w' s1 s2 (by rw [u1.1]; exact hk) h2
      exact ⟨u2.1.trans u1.1, fun f' m hm => (u2.2 f' m (by omega)).trans (u1.2 f' m (by omega))⟩
    | _ => simp only [hrow] at h; exact hd h

/-- The spine of an application writes no entry at the application itself. -/
theorem evalSp_app_ev {ops : AtomOps} {wr : Bool} {k n env : Nat} {p : Nat × List Nat} {s s' : State} {e : NEnt} {f x hd : Nat} (hk : ∀ (m : Nat) (e : NEnt), s.nodes[m]? = some e → ∀ x ∈ e.row.kids, x < m)
    (he : s.nodes[n]? = some e) (hrow : e.row = .app f x hd) (h : evalSp ops wr k n env s = .ok (p, s')) {g : Nat} : assoc (g, n) s'.c.ev = assoc (g, n) s.c.ev := by
  cases k with
  | zero => simp [evalSp] at h
  | succ k =>
    rw [evalSp] at h; dsimp only at h
    simp only [he, hrow] at h
    obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
    obtain ⟨⟨w', s2⟩, h2, h⟩ := ebind_ok.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    have kf : f < n := hk n e he f (by rw [hrow]; simp [NRec.kids])
    have kx : x < n := hk n e he x (by rw [hrow]; simp [NRec.kids])
    have u1 := evalSp_evUp k f env w s s1 hk h1
    have u2 := eval_evUp k x env w' s1 s2 (by rw [u1.1]; exact hk) h2
    exact (u2.2 g n kx).trans (u1.2 g n kf)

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

/-- L1's `eval` of an application reads the frame only through its trimming. -/
theorem eval_app_of_trim {f a : Expr} {F fr' : Frame} (h : trimFor (.app f a) F = fr') :
    NM.eval (.app f a) F =
      if NM.strictHead f.getAppFn fr' then
        match NM.evalSp f fr', NM.eval a fr' with
        | some (h, args), some v => some (NM.mkApp h (args ++ [v]))
        | _, _ => none
      else some (.thunk (.app f a) fr'.inst fr'.slots) := by
  subst h
  rw [NM.eval]
  rfl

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
  ∀ (wr : Bool) (n env : Nat) (s s' : State) (v : Nat) (fr0 : FRec), s.WF → s.COK →
    s.frames[env]? = some fr0 → eval ops wr k n env s = .ok (v, s') →
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ 0 < v ∧ v < s'.vals.size ∧
      NM.eval (absN s.atoms s.nodes n) (absF s env) = some (absV s' v) ∧
      Fr ops wr s s' (orgsOf (absN s.atoms s.nodes n) (absF s env))

def EvalSpSim (ops : AtomOps) (k : Nat) : Prop :=
  ∀ (wr : Bool) (n fr : Nat) (s s' : State) (p : Nat × List Nat) (fr0 : FRec) (F0 : Frame),
    s.WF → s.COK → s.frames[fr]? = some fr0 →
    NM.strictHead (absN s.atoms s.nodes n).getAppFn F0 = true →
    evalSp ops wr k n fr s = .ok (p, s') →
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ (0 < p.1 ∧ p.1 < s'.vals.size) ∧
      (∀ x ∈ p.2, 0 < x ∧ x < s'.vals.size) ∧
      NM.evalSp (absN s.atoms s.nodes n) (absF s fr) =
        some (absV s' p.1, p.2.map (absV s')) ∧
      Fr ops wr s s' (orgsSp (absN s.atoms s.nodes n) (absF s fr))

/-- The origins of a spine whose head is not an application are those of the head. -/
theorem orgsSp_of_head {e : Expr} (F : Frame) (hna : ∀ f a, e ≠ .app f a) :
    orgsSp e F = orgsOf e F := by
  cases e with
  | app f a => exact absurd rfl (hna f a)
  | _ => simp [orgsSp, orgsOf]

/-- The origins of a strict application: those of its spine under the trimmed frame, then its
own. -/
theorem orgsOf_app {f a : Expr} {F fr' : Frame} {v : Val} (h : trimFor (.app f a) F = fr')
    (hs : NM.strictHead f.getAppFn fr' = true) (hv : NM.eval (.app f a) F = some v) :
    orgsOf (.app f a) F = orgsSp (.app f a) fr' ++ [(v, .app f a, fr'.inst, fr'.slots)] := by
  subst h
  rw [orgsOf, orgsSp]
  simp only [hs, ↓reduceIte, hv]

theorem evalSp_step {ops : AtomOps} {k : Nat} (ihE : EvalSim ops k) (ihS : EvalSpSim ops k) :
    EvalSpSim ops (k + 1) := by
  intro wr n fr s s' p fr0 F0 hwf hcok hfr hhd h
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
      obtain ⟨hle1, hwf1, hc1, hp1, hargs1, hsp, hfr1⟩ := ihS wr f fr s s1 p1 fr0 F0 hwf hcok hfr
        (by rw [hE] at hhd; simpa [absNRow, Expr.getAppFn] using hhd) h1
      obtain ⟨hle2, hwf2, hc2, hv0, hv, hev, hfr2⟩ :=
        ihE wr x fr s1 s2 v fr0 hwf1 hc1 (hle1.frames fr fr0 hfr) h2
      rw [absN_le hwf hle1 (Nat.lt_trans hxn hnn), absF_le hwf hle1 hfr] at hev hfr2
      refine ⟨hle1.trans hle2, hwf2, hc2, ⟨hp1.1, hle2.vlt hp1.2⟩, fun y hy => ?_, ?_, by
        rw [hE]; simp only [absNRow, orgsSp]; exact hfr1.trans hfr2⟩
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
      obtain ⟨hle, hwf', hc', hv0, hv, hev, hfr1⟩ := ihE wr n fr s s1 h1 fr0 hwf hcok hfr hev
      have hnapp : ∀ F A, absN s.atoms s.nodes n ≠ .app F A := by
        rw [hE]; exact absNRow_not_app hna
      rw [getAppFn_of_not_app hnapp] at hhd
      refine ⟨hle, hwf', hc', ⟨hv0, hv⟩, fun y hy => by simp at hy, ?_, by
        rw [orgsSp_of_head _ hnapp]; exact hfr1⟩
      rw [evalSp_of_head _ F0 hnapp hhd, hev]
      rfl

theorem eval_step {ops : AtomOps} (hops : ops.OK) {k : Nat} (ihE : EvalSim ops k)
    (ihS : EvalSpSim ops k) : EvalSim ops (k + 1) := by
  intro wr n env s s' v fr0 hwf hcok hfr h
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
        s.Le s' ∧ s'.WF ∧ s'.COK ∧ 0 < v ∧ v < s'.vals.size ∧
          absV s' v = absRow s1.atoms s1.nodes s1.frames (absV s1) r ∧
          absF s1 f = trimFor (absN s.atoms s.nodes n) (absF s env) ∧
          absN s1.atoms s1.nodes n = absN s.atoms s.nodes n ∧
          Fr ops wr s s' (orgsOf (absN s.atoms s.nodes n) (absF s env)) := by
      intro r f s1 h1 h2 hne hrow
      obtain ⟨hle1, hwf1, ⟨fr', hf'⟩, -, hF⟩ := frFor_spec hwf hn hfr h1
      obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (hrow fr' hf' hwf1 hle1) hne h2
      exact ⟨hle1.trans hle2, hwf2,
        hcok.mono hwf (hle1.trans hle2) (by rw [internV_c h2, frFor_c h1]), hv0, hv, habs, hF,
        absN_le hwf hle1 hnn, (Fr.frFor hle1 h1).trans0 (Fr.internV hle2 h2)⟩
    have frok : ∀ (f : Nat) (s1 : State) (fr' : FRec), s1.frames[f]? = some fr' → s1.WF →
        FrOK s1 s1.vals.size f := fun f s1 fr' hf' hwf1 => ⟨fr', hf', (hwf1.frames f fr' hf').2⟩
    -- a hit of the leaf cache
    have leafHit : ∀ w, lcGet ops s (instOf s env e.lp) n = some w →
        (0 < w ∧ w < s.vals.size) ∧
          NM.eval (absN s.atoms s.nodes n) ⟨s.atoms.inst (instOf s env e.lp), []⟩ =
            some (absV s w) := fun w hw =>
      let ⟨_, _, h3, h4⟩ := hcok.lc _ (lcGet_mem hw)
      ⟨h3, h4⟩
    cases hrow : e.row with
    | bvar i =>
      simp only [hn, hrow] at h
      split at h
      · exact nomatch h
      · rename_i hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        refine ⟨.refl _, hwf, hcok, Nat.pos_of_ne_zero hv, frLookup_lt hwf hfr i, ?_, Fr.refl _⟩
        rw [hE, hrow]
        simp only [absNRow, NM.eval, lookup_sim hwf hfr, hv, ↓reduceIte]
    | sort l =>
      simp only [hn, hrow] at h
      rw [hE, hrow] at hlv
      simp only [absNRow, Expr.instantiateLevelParams, Expr.sort.injEq] at hlv
      split at h
      · rename_i w hw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        obtain ⟨hw0, hwe⟩ := leafHit w hw
        refine ⟨.refl _, hwf, hcok, hw0.1, hw0.2, ?_, Fr.refl _⟩
        rw [hE, hrow] at hwe ⊢
        simp only [absNRow, NM.eval] at hwe ⊢
        rw [← hlv]; exact hwe
      · obtain ⟨⟨l', s1⟩, h1, h⟩ := ebind_ok.mp h
        obtain ⟨⟨w, s2⟩, h2, h⟩ := ebind_ok.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hl : l < s.atoms.nl := by
          have := hwf.nodes.atoms n e hn; rw [hrow] at this; exact this
        obtain ⟨hle1, hwf1, hl', hlvl⟩ := linstM_spec hops hwf hl hin h1
        obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (r := .sort l') hl'
          (fun hh => nomatch hh) h2
        have hc2 : s2.COK :=
          hcok.mono hwf (hle1.trans hle2) (by rw [internV_c h2, linstM_c h1])
        have hval : NM.eval (absN s.atoms s.nodes n) ⟨s.atoms.inst (instOf s env e.lp), []⟩ =
            some (absV s2 w) := by
          rw [hE, hrow]
          simp only [absNRow, NM.eval, habs, absRow, hlvl]
        obtain ⟨hle3, hwf3, hc3⟩ := lcPut_spec (ops := ops) (i := instOf s env e.lp) (n := n) (v := w) hwf2 hc2
          ⟨Nat.lt_of_lt_of_le hin (hle1.trans hle2).atoms.nin, (hle1.trans hle2).nlt hnn,
            ⟨hv0, hv⟩, by
              rw [absN_le hwf (hle1.trans hle2) hnn, (hle1.trans hle2).atoms.inst _ hin]
              exact hval⟩
        refine ⟨(hle1.trans hle2).trans hle3, hwf3, hc3, hv0, hle3.vlt hv, ?_,
          ((Fr.linst hle1 h1).trans0 (Fr.internV hle2 h2)).trans0 (Fr.same hle3 rfl rfl rfl)⟩
        rw [absV_le' hwf2 hle3 hv, ← hval, hE, hrow]
        simp only [absNRow, NM.eval, hlv]
    | const c ls =>
      simp only [hn, hrow] at h
      have hl : ls < s.atoms.nls := by
        have := hwf.nodes.atoms n e hn; rw [hrow] at this; exact this
      rw [hE, hrow] at hlv
      simp only [absNRow, Expr.instantiateLevelParams, Expr.const.injEq, true_and] at hlv
      split at h
      · rename_i hls
        subst hls
        have hE0 : NM.eval (absN s.atoms s.nodes n) (absF s env) =
            some (.const (s.atoms.name c) []) := by
          rw [hE, hrow]
          simp only [absNRow, NM.eval, hwf.atoms.lvls0, List.map_nil]
        split at h
        · rename_i w hw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          obtain ⟨hw0, hwe⟩ := hcok.cval _ (assoc_mem hw)
          exact ⟨.refl _, hwf, hcok, hw0.1, hw0.2, by rw [hE0, hwe], Fr.refl _⟩
        · obtain ⟨⟨w, s1⟩, h1, h⟩ := ebind_ok.mp h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          obtain ⟨hle1, hwf1, hv0, hv, habs⟩ := internV_abs hwf (r := .const c 0)
            hwf.atoms.nls (fun hh => nomatch hh) h1
          have hval : absV s1 w = .const (s.atoms.name c) [] := by
            rw [habs]; simp only [absRow, hwf.atoms.lvls0]
          obtain ⟨hle2, hwf2, hc2⟩ := cvPut_spec (c := c) (v := w) hwf1
            (hcok.mono hwf hle1 (internV_c h1)) ⟨⟨hv0, hv⟩, by rw [hval, hle1.atoms.name]⟩
          exact ⟨hle1.trans hle2, hwf2, hc2, hv0, hle2.vlt hv, by
            rw [absV_le' hwf1 hle2 hv, hE0, hval],
            (Fr.internV hle1 h1).trans0 (Fr.same hle2 rfl rfl rfl)⟩
      · split at h
        · rename_i w hw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          obtain ⟨hw0, hwe⟩ := leafHit w hw
          refine ⟨.refl _, hwf, hcok, hw0.1, hw0.2, ?_, Fr.refl _⟩
          rw [hE, hrow] at hwe ⊢
          simp only [absNRow, NM.eval] at hwe ⊢
          rw [← hlv]; exact hwe
        · obtain ⟨⟨ls', s1⟩, h1, h⟩ := ebind_ok.mp h
          obtain ⟨⟨w, s2⟩, h2, h⟩ := ebind_ok.mp h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          obtain ⟨hle1, hwf1, hl', hlvl⟩ := lsinstM_spec hops hwf hl hin h1
          obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (r := .const c ls') hl'
            (fun hh => nomatch hh) h2
          have hc2 : s2.COK :=
            hcok.mono hwf (hle1.trans hle2) (by rw [internV_c h2, lsinstM_c h1])
          have hval : NM.eval (absN s.atoms s.nodes n) ⟨s.atoms.inst (instOf s env e.lp), []⟩ =
              some (absV s2 w) := by
            rw [hE, hrow]
            simp only [absNRow, NM.eval, habs, absRow, hlvl, hle1.atoms.name]
          obtain ⟨hle3, hwf3, hc3⟩ := lcPut_spec (ops := ops) (i := instOf s env e.lp) (n := n) (v := w) hwf2
            hc2 ⟨Nat.lt_of_lt_of_le hin (hle1.trans hle2).atoms.nin, (hle1.trans hle2).nlt hnn,
              ⟨hv0, hv⟩, by
                rw [absN_le hwf (hle1.trans hle2) hnn, (hle1.trans hle2).atoms.inst _ hin]
                exact hval⟩
          refine ⟨(hle1.trans hle2).trans hle3, hwf3, hc3, hv0, hle3.vlt hv, ?_,
            ((Fr.lsinst hle1 h1).trans0 (Fr.internV hle2 h2)).trans0 (Fr.same hle3 rfl rfl rfl)⟩
          rw [absV_le' hwf2 hle3 hv, ← hval, hE, hrow]
          simp only [absNRow, NM.eval, hlv]
    | lit kd x =>
      simp only [hn, hrow] at h
      obtain ⟨hle, hwf', hv0, hv, habs⟩ := internV_abs hwf (r := .lit kd x) (show s.atoms.litR kd x by have := hwf.nodes.atoms n e hn; rw [hrow] at this; exact this)
        (fun hh => nomatch hh) h
      refine ⟨hle, hwf', hcok.mono hwf hle (internV_c h), hv0, hv, ?_, Fr.internV hle h⟩
      rw [hE, hrow]
      simp only [absNRow, NM.eval, habs, absRow]
    | proj sn i e' =>
      simp only [hn, hrow] at h
      obtain ⟨⟨v1, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨hle1, hwf1, hc1, hv10, hv1, hev, hfr1⟩ := ihE wr e' env s s1 v1 fr0 hwf hcok hfr h1
      obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (r := .proj sn i v1) ⟨hv10, hv1⟩
        (fun hh => nomatch hh) h
      refine ⟨hle1.trans hle2, hwf2, hc1.mono hwf1 hle2 (internV_c h), hv0, hv, ?_, by
        rw [hE, hrow]; simp only [absNRow, orgsOf]; exact hfr1.trans1 (Fr.internV hle2 h)⟩
      rw [hE, hrow]
      simp only [absNRow, NM.eval, hev, habs, absRow, hle1.atoms.name, Option.map_some]
    | lam ty b =>
      simp only [hn, hrow] at h
      obtain ⟨⟨f, s1⟩, h1, h⟩ := ebind_ok.mp h
      obtain ⟨hle, hwf', hc', hv0, hv, habs, hF, hN, hfr1⟩ := closure (.lam n f) f s1 h1 h
        (fun hh => nomatch hh) fun fr' hf' hwf1 hle1 =>
          ⟨⟨e, ty, b, hle1.nodes n e hn, hrow⟩, frok f s1 fr' hf' hwf1⟩
      refine ⟨hle, hwf', hc', hv0, hv, ?_, hfr1⟩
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
      obtain ⟨hle, hwf', hc', hv0, hv, habs, hF, hN, hfr1⟩ := closure (.pi n f) f s1 h1 h
        (fun hh => nomatch hh) fun fr' hf' hwf1 hle1 =>
          ⟨⟨e, ty, b, hle1.nodes n e hn, hrow⟩, frok f s1 fr' hf' hwf1⟩
      refine ⟨hle, hwf', hc', hv0, hv, ?_, hfr1⟩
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
      obtain ⟨hle, hwf', hc', hv0, hv, habs, hF, hN, hfr1⟩ := closure (.thunk n f) f s1 h1 h
        (fun hh => nomatch hh) fun fr' hf' hwf1 hle1 =>
          ⟨⟨e, hle1.nodes n e hn, by rw [hrow]; rfl⟩, frok f s1 fr' hf' hwf1⟩
      refine ⟨hle, hwf', hc', hv0, hv, ?_, hfr1⟩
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
      have hc1 : s1.COK := hcok.mono hwf hle1 (frFor_c h1)
      obtain ⟨hhd, hhead⟩ := hwf.nodes.head n e f x hd hn hrow
      have hfn : f < n := hwf.nodes.kids n e hn f (by rw [hrow]; simp [NRec.kids])
      obtain ⟨ehd, hehd⟩ := get_of_lt (Nat.lt_trans hhd hnn)
      have hN1 := absN_le hwf hle1 hnn
      have hstrict : strictHead2 s1 hd fid =
          NM.strictHead (absN s.atoms s.nodes f).getAppFn (absF s1 fid) := by
        rw [strictHead2_eq hwf1 (hle1.nodes hd ehd hehd) hf',
          absN_le hwf hle1 (Nat.lt_trans hhd hnn), hhead]
      have hEn : absN s.atoms s.nodes n =
          .app (absN s.atoms s.nodes f) (absN s.atoms s.nodes x) := by rw [hE, hrow]; rfl
      dsimp only at h
      split at h
      · rename_i hs
        have hsS := hs
        rw [hstrict] at hs
        split at h
        · -- a hit of `ev`
          rename_i w hw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          have hrw := hc1.ev _ (assoc_mem hw)
          obtain ⟨-, -, hw0, hwe⟩ := id hrw
          have hval : NM.eval (absN s.atoms s.nodes n) (absF s env) = some (absV s1 w) := by
            have := hwe (absF s env) (by rw [hN1]; exact hF.symm)
            rwa [hN1] at this
          obtain ⟨hle2, hwf2, hc2, hfr2⟩ := orgW_spec (ops := ops) (wr := wr) hwf1 hc1 hrw
            (by rw [hN1, hF]; exact trimFor_idem _ _) hw
          refine ⟨hle1.trans hle2, hwf2, hc2, hw0.1, hle2.vlt hw0.2, ?_,
            ((Fr.frFor hle1 h1).trans0 hfr2).sub fun y hy => ?_⟩
          · rw [absV_le' hwf1 hle2 hw0.2]; exact hval
          · rw [List.mem_singleton.mp hy, hEn,
              orgsOf_app (hEn ▸ hF.symm) (by simpa [Expr.getAppFn] using hs) (hEn ▸ hval)]
            simp only [absO, hN1, hEn]
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · rename_i hmiss
          obtain ⟨⟨p, s2⟩, h2, h⟩ := ebind_ok.mp h
          obtain ⟨⟨w, s3⟩, h3, h⟩ := ebind_ok.mp h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          obtain ⟨hle2, hwf2, hc2, hp, hargs, hsp, hfr2⟩ := ihS wr n fid s1 s2 p fr' _ hwf1 hc1 hf'
            (by rw [hN1, hEn]; simpa [Expr.getAppFn] using hs) h2
          rw [hN1, hEn] at hfr2
          obtain ⟨hle3, hwf3, hv0, hv, habs⟩ := mkApp2_spec hwf2 hp hargs h3
          have hc3 : s3.COK := hc2.mono hwf2 hle3 (mkApp2_c h3)
          rw [hN1, hEn, NM.evalSp] at hsp
          -- the value, under every frame with this trimming
          have hrowE : ∀ F : Frame, trimFor (absN s.atoms s.nodes n) F = absF s1 fid →
              NM.eval (absN s.atoms s.nodes n) F = some (absV s3 w) := by
            intro F hFF
            rw [hEn] at hFF ⊢
            rw [eval_app_of_trim hFF]
            simp only [hs, ↓reduceIte]
            split at hsp
            · rename_i h0 a0 v0 hs0 hv0'
              obtain ⟨rfl, hA⟩ := Prod.mk.inj (Option.some.inj hsp)
              simp only [hs0, hv0', habs, hA]
            · exact nomatch hsp
          have hle13 := hle2.trans hle3
          have hrw3 : EvRow s3 fid n w :=
            ⟨⟨fr', hle13.frames fid fr' hf'⟩, (hle1.trans hle13).nlt hnn, ⟨hv0, hv⟩, by
              rw [absN_le hwf (hle1.trans hle13) hnn, absF_le hwf1 hle13 hf']
              exact hrowE⟩
          obtain ⟨hle4, hwf4, hc4⟩ := evPut_spec hwf3 hc3 hrw3
            ⟨e, f, x, hd, (hle1.trans hle13).nodes n e hn, hrow, strictHead2_le hle13 hsS⟩
            (by
              rw [mkApp2_c h3, evalSp_app_ev hwf1.nodes.kids (hle1.nodes n e hn) hrow h2]
              exact hmiss)
          obtain ⟨hle5, hwf5, hc5, hfr5⟩ := orgW_spec (ops := ops) (wr := wr) hwf4 hc4
            (hrw3.mono hwf3 hle4) (by
              rw [absN_le hwf ((hle1.trans hle13).trans hle4) hnn,
                absF_le hwf1 (hle13.trans hle4) hf', hF]
              exact trimFor_idem _ _) (by show assoc (fid, n) (((fid, n), w) :: s3.c.ev) = _; rw [assoc, ite_eq_left rfl])
          have hval := hrowE _ hF.symm
          refine ⟨(((hle1.trans hle2).trans hle3).trans hle4).trans hle5, hwf5, hc5, hv0,
            hle5.vlt (hle4.vlt hv), ?_,
            (((Fr.frFor hle1 h1).trans0 hfr2).trans1 ((Fr.mkApp2 hle3 h3).trans0
              (Fr.same hle4 rfl rfl rfl))).trans hfr5 |>.sub fun y hy => ?_⟩
          · rw [absV_le' hwf4 hle5 (hle4.vlt hv), absV_le' hwf3 hle4 hv]; exact hval
          · rw [hEn, orgsOf_app (hEn ▸ hF.symm) (by simpa [Expr.getAppFn] using hs) (hEn ▸ hval)]
            rcases List.mem_append.mp hy with hy | hy
            · exact List.mem_append_left _ hy
            · refine List.mem_append_right _ ?_
              rw [List.mem_singleton.mp hy, absO_le hwf3 hle4 hrw3]
              simp only [absO, absN_le hwf (hle1.trans hle13) hnn, absF_le hwf1 hle13 hf', hEn]
              exact List.mem_singleton.mpr rfl
      · rename_i hs
        rw [hstrict] at hs
        obtain ⟨hle2, hwf2, hv0, hv, habs⟩ := internV_abs hwf1 (r := .thunk n fid)
          ⟨⟨e, hle1.nodes n e hn, by rw [hrow]; rfl⟩, frok fid s1 fr' hf' hwf1⟩
          (fun hh => nomatch hh) h
        refine ⟨hle1.trans hle2, hwf2, hc1.mono hwf1 hle2 (internV_c h), hv0, hv, ?_,
          (Fr.frFor hle1 h1).trans0 (Fr.internV hle2 h)⟩
        rw [habs]
        simp only [absRow, hN1]
        rw [hEn, eval_app_of_trim (hEn ▸ hF.symm), ← hEn]
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rfl

/-- **`eval` on the flat stores refines L1's `eval`** (and `evalSp` L1's `evalSp`), at every
fuel. -/
theorem eval_evalSp_sim {ops : AtomOps} (hops : ops.OK) :
    ∀ k, EvalSim ops k ∧ EvalSpSim ops k
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ h => by simp [eval] at h,
      fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [evalSp] at h⟩
  | k + 1 =>
    have ih := eval_evalSp_sim hops k
    ⟨eval_step hops ih.1 ih.2, evalSp_step ih.1 ih.2⟩

/-- **The simulation theorem of `eval`, tables included.**  If `eval` returns the id `v` in
state `s'` from a state `s` whose stores are well formed and whose tables hold only values of
L1's `eval` (`State.COK`), then `s'` is such a state and a growth of `s` (every id of `s` keeps
its meaning), `v` is a value id of `s'`, and L1's `eval` of the node's term under the frame's
abstraction returns the value `v` denotes: whether the run hit a table or computed. -/
theorem eval_sim {ops : AtomOps} (hops : ops.OK) {wr : Bool} {k n env v : Nat} {s s' : State}
    {fr0 : FRec} (hwf : s.WF) (hc : s.COK) (hfr : s.frames[env]? = some fr0)
    (h : eval ops wr k n env s = .ok (v, s')) :
    s.Le s' ∧ s'.WF ∧ s'.COK ∧ 0 < v ∧ v < s'.vals.size ∧
      NM.eval (absN s.atoms s.nodes n) (absF s env) = some (absV s' v) ∧
      Fr ops wr s s' (orgsOf (absN s.atoms s.nodes n) (absF s env)) :=
  (eval_evalSp_sim hops k).1 wr n env s s' v fr0 hwf hc hfr h

/-- The empty tables. -/
theorem State.COK.empty {s : State} (h : s.c = {}) : s.COK := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]
  rotate_right
  · exact ⟨List.nodup_nil, fun _ hp => nomatch hp⟩
  all_goals exact fun _ hp => nomatch hp

end NM.L2

#print axioms NM.L2.eval_sim
