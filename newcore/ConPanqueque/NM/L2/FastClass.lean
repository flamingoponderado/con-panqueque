import ConPanqueque.NM.L2.IsProof

/-!
# NM/L2/FastClass: the reader of `is_proof` on rows (`fast_class`)

The reader `is_proof` starts with (`13_tc.pk:771-921` at nm-pancake da2bd8d: `ZCLASS`,
`head_type_class`, `var_applied_class`, `applied_type_class`, `type_class_node`, `proj_class`,
`const_class`, `term_class_node`, `fast_class`), on the flat stores, against L1's `fastV`
(`NM/FastClass`).

* `stripPi`, `stripApp`, `domAt`, `sortOf`, `peelSort`: the node loops.
* `typeLeaf2`, `termLeaf2`: the walks of `type_class_node` and `term_class_node` to their
  leaf, against `typeLeaf`, `termLeaf`.
* `zcl2`, `headTC2`, `varTC2`, `leafTC2`, `typeNode2`, `constTC2`, `famTC2`, `bodyTC2`,
  `projTC2`, `mleafTC2`, `termNode2`, `atc2`, `fast2`: the readers.  They read the stores and
  the constant table and call the level services (`linst`, `lsinst`, `inst_mk`; `ZCLASS` is
  `LvlCmp.zero`, `lv_never_zero` is `LvlCmp.never`); nothing else is written.
* **`fastRd_sim`**: `RdSim env tr (fastRd ops io cmp) (fastV env)`, the former hypothesis `Rest.rd`
  of the tower.

Not modelled: the caches `VF_CLASS` (a value's nonzero answer in its flags) and `CPD` (a
constant's answer, for no level parameter); both hold answers of a function of the stores
alone.  The recursion of the two value readers is by fuel (`v + 1` at a value id `v`: every
call is at a smaller id).
-/

namespace NM.L2
open ConLeche

variable {env : Env}

/-! ## Computations on the atom stores -/

/-- Sequencing in `M`. -/
def mbind {α β : Type} (m : M α) (f : α → M β) : M β := fun s =>
  match m s with
  | .ok (a, s1) => f a s1
  | .error e => .error e

theorem mbind_ok {α β : Type} {m : M α} {f : α → M β} {s : State} {p : β × State}
    (h : mbind m f s = .ok p) : ∃ a s1, m s = .ok (a, s1) ∧ f a s1 = .ok p := by
  unfold mbind at h
  split at h
  · rename_i a s1 hm; exact ⟨a, s1, hm, h⟩
  · exact nomatch h

theorem atomM_ok {f : Atoms → Except Err (Nat × Atoms)} {s s' : State} {r : Nat}
    (h : atomM f s = .ok (r, s')) : ∃ a', f s.atoms = .ok (r, a') ∧ s' = { s with atoms := a' } := by
  unfold atomM at h
  split at h
  · rename_i l a' hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨a', hf, rfl⟩
  · exact nomatch h

/-- Only the atom stores grew, and they stay hash-consed. -/
def AStep (s s' : State) : Prop :=
  ∃ a', s' = { s with atoms := a' } ∧ s.atoms.Ext a' ∧ (s.atoms.Inj → a'.Inj)

theorem AStep.refl (s : State) : AStep s s := ⟨s.atoms, rfl, Atoms.Ext.refl _, fun h => h⟩

theorem AStep.trans {a b c : State} (h1 : AStep a b) (h2 : AStep b c) : AStep a c := by
  obtain ⟨a1, rfl, hx1, hj1⟩ := h1
  obtain ⟨a2, rfl, hx2, hj2⟩ := h2
  exact ⟨a2, rfl, hx1.trans hx2, fun h => hj2 (hj1 h)⟩

/-- What the readers need of a state: the invariant and the constant table. -/
structure J (env : Env) (s : State) : Prop where
  inv : Inv s
  ct : CtOK env s

theorem J.step {s s' : State} (h : J env s) (hs : AStep s s') : J env s' ∧ s.Le s' := by
  obtain ⟨a', rfl, hx, hj⟩ := hs
  obtain ⟨hle, hwf⟩ := h.inv.wf.setAtoms hx
  exact ⟨⟨h.inv.grow hle hwf (h.inv.cok.mono h.inv.wf hle rfl) (hj h.inv.inj) rfl
    (h.inv.cov.plain h.inv.wf hle (Plain.of_vals rfl)), h.ct.mono h.inv.wf hle⟩, hle⟩

/-! ## Rows -/

theorem node_view {s : State} (hwf : s.WF) {n : Nat} {e : Expr} (hn : NR s n e) :
    ∃ r, nodeRow s n = some r ∧ (∀ m ∈ r.kids, m < s.nodes.size ∧ m < n) ∧
      r.AtomsOK s.atoms ∧ e = absNRow s.atoms (absN s.atoms s.nodes) r := by
  obtain ⟨en, he⟩ := get_of_lt hn.1
  have hkids := hwf.nodes.kids n en he
  refine ⟨en.row, by simp [nodeRow, he], fun m hm => ⟨Nat.lt_trans (hkids m hm) hn.1, hkids m hm⟩,
    hwf.nodes.atoms n en he, ?_⟩
  rw [← hn.2]
  exact absN_eq hkids he

theorem val_view {s : State} (hwf : s.WF) {v : Nat} {X : Val} (hv : VR s v X) :
    ∃ r, s.vals[v]? = some r ∧ rowD s v = r ∧ RowOK s v r ∧
      X = absRow s.atoms s.nodes s.frames (absV s) r := by
  obtain ⟨r, hr⟩ := get_of_lt hv.1.2
  exact ⟨r, hr, rowD_of hr, hwf.rows v r hr, by rw [← hv.2]; exact hwf.absV_eq hr⟩

theorem pi_view {s : State} (hwf : s.WF) {id n f : Nat} (hok : RowOK s id (.pi n f)) :
    ∃ ty b fr, NR s n (.forallE ty b) ∧ s.frames[f]? = some fr ∧
      absRow s.atoms s.nodes s.frames (absV s) (.pi n f) =
        .pi ty b (s.atoms.inst fr.inst) (fr.slots.map (absV s)) := by
  obtain ⟨e, ty, b, fr, he, hf, -, hN, hA⟩ := absRow_pi hwf hok (absV s)
  exact ⟨ty, b, fr, ⟨lt_of_get he, hN⟩, hf, hA⟩

theorem lam_view {s : State} (hwf : s.WF) {id n f : Nat} (hok : RowOK s id (.lam n f)) :
    ∃ ty b fr, NR s n (.lam ty b) ∧ s.frames[f]? = some fr ∧
      absRow s.atoms s.nodes s.frames (absV s) (.lam n f) =
        .lam ty b (s.atoms.inst fr.inst) (fr.slots.map (absV s)) := by
  obtain ⟨e, ty, b, fr, he, hf, -, hN, hA⟩ := absRow_lam hwf hok (absV s)
  exact ⟨ty, b, fr, ⟨lt_of_get he, hN⟩, hf, hA⟩

theorem thunk_view {s : State} {id n f : Nat} (hok : RowOK s id (.thunk n f)) :
    ∃ fr, NR s n (absN s.atoms s.nodes n) ∧ s.frames[f]? = some fr ∧
      absRow s.atoms s.nodes s.frames (absV s) (.thunk n f) =
        .thunk (absN s.atoms s.nodes n) (s.atoms.inst fr.inst) (fr.slots.map (absV s)) := by
  obtain ⟨e, fr, he, hf, -, hA⟩ := absRow_thunk hok (absV s)
  exact ⟨fr, ⟨lt_of_get he, rfl⟩, hf, hA⟩

/-- `FINST(fr)`. -/
def finst (s : State) (f : Nat) : Nat := ((s.frames[f]?).map (·.inst)).getD 0

theorem finst_of {s : State} {f : Nat} {fr : FRec} (h : s.frames[f]? = some fr) :
    finst s f = fr.inst := by
  simp [finst, h]

theorem absV_zero {s : State} (hwf : s.WF) : absV s 0 = .dummy := by
  rw [hwf.absV_eq hwf.v0]; rfl

/-- A slot of a frame: no binding (id `0`), or a value. -/
theorem slot_spec {s : State} (hwf : s.WF) {f : Nat} {fr : FRec} (hf : s.frames[f]? = some fr)
    (j : Nat) :
    (frLookup s f j = 0 ∧ ((fr.slots.map (absV s))[j]? = none ∨
        (fr.slots.map (absV s))[j]? = some .dummy)) ∨
      (VR s (frLookup s f j) (absV s (frLookup s f j)) ∧
        (fr.slots.map (absV s))[j]? = some (absV s (frLookup s f j))) := by
  unfold frLookup
  rw [kidsF_of hf, List.getElem?_map]
  cases hg : fr.slots[j]? with
  | none => exact .inl ⟨rfl, .inl rfl⟩
  | some x =>
    by_cases hx : x = 0
    · subst hx
      exact .inl ⟨rfl, .inr (by rw [Option.map_some, absV_zero hwf])⟩
    · exact .inr ⟨⟨⟨Nat.pos_of_ne_zero hx, (hwf.frames f fr hf).2 x (List.mem_of_getElem? hg)⟩,
        rfl⟩, rfl⟩

/-! ## The node loops -/

/-- `while NTAG(t) == N_PI { t = NB(t); d = d + 1 }`. -/
def stripPi (s : State) : Nat → Nat → Nat → Nat × Nat
  | 0, n, d => (n, d)
  | k + 1, n, d =>
    match nodeRow s n with
    | some (.pi _ b) => stripPi s k b (d + 1)
    | _ => (n, d)

theorem stripPi_spec {s : State} (hwf : s.WF) : ∀ (k n d : Nat) (e : Expr), n < k → NR s n e →
    (stripPi s k n d).2 = d + piCount e ∧ NR s (stripPi s k n d).1 e.piResult
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, n, d, e, hk, hn => by
    obtain ⟨r, hrd, hkids, -, hN⟩ := node_view hwf hn
    subst hN
    cases r with
    | pi ty b =>
      have hb := hkids b (by simp [NRec.kids])
      have := stripPi_spec hwf k b (d + 1) _ (by omega) ⟨hb.1, rfl⟩
      simp only [stripPi, hrd]
      exact ⟨by rw [this.1]; simp only [absNRow, piCount]; omega, this.2⟩
    | _ =>
      simp only [stripPi, hrd]
      exact ⟨rfl, hn⟩

/-- `while NTAG(h) == N_APP { h = NA(h); n = n + 1 }`. -/
def stripApp (s : State) : Nat → Nat → Nat → Nat × Nat
  | 0, n, c => (n, c)
  | k + 1, n, c =>
    match nodeRow s n with
    | some (.app f _ _) => stripApp s k f (c + 1)
    | _ => (n, c)

theorem stripApp_spec {s : State} (hwf : s.WF) : ∀ (k n c : Nat) (e : Expr), n < k → NR s n e →
    (stripApp s k n c).2 = c + e.numArgs ∧ NR s (stripApp s k n c).1 e.getAppFn
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, n, c, e, hk, hn => by
    obtain ⟨r, hrd, hkids, -, hN⟩ := node_view hwf hn
    subst hN
    cases r with
    | app f x hd =>
      have hf := hkids f (by simp [NRec.kids])
      have := stripApp_spec hwf k f (c + 1) _ (by omega) ⟨hf.1, rfl⟩
      simp only [stripApp, hrd]
      exact ⟨by rw [this.1]; simp only [absNRow, Expr.numArgs]; omega, this.2⟩
    | _ =>
      simp only [stripApp, hrd]
      exact ⟨rfl, hn⟩

/-- The domain of binder `k` of a telescope (`r = NB(r)` `k` times, then `NA(r)`). -/
def domAt (s : State) : Nat → Nat → Option Nat
  | 0, r =>
    match nodeRow s r with
    | some (.pi d _) => some d
    | _ => none
  | k + 1, r =>
    match nodeRow s r with
    | some (.pi _ b) => domAt s k b
    | _ => none

theorem domAt_spec {s : State} (hwf : s.WF) : ∀ (k r : Nat) (e : Expr), NR s r e →
    (∃ dn D, domAt s k r = some dn ∧ e.binderDom k = some D ∧ NR s dn D) ∨
      (domAt s k r = none ∧ e.binderDom k = none) := by
  intro k
  induction k with
  | zero =>
    intro r e hn
    obtain ⟨row, hrd, hkids, -, hN⟩ := node_view hwf hn
    subst hN
    cases row with
    | pi d b =>
      exact .inl ⟨d, _, by simp only [domAt, hrd], rfl, ⟨(hkids d (by simp [NRec.kids])).1, rfl⟩⟩
    | _ => exact .inr ⟨by simp only [domAt, hrd], rfl⟩
  | succ k ih =>
    intro r e hn
    obtain ⟨row, hrd, hkids, -, hN⟩ := node_view hwf hn
    subst hN
    cases row with
    | pi d b =>
      have := ih b _ ⟨(hkids b (by simp [NRec.kids])).1, rfl⟩
      simpa only [domAt, hrd, absNRow, Expr.binderDom] using this
    | _ => exact .inr ⟨by simp only [domAt, hrd], rfl⟩

/-- The level of a sort node. -/
def sortOf (s : State) (t : Nat) : Option Nat :=
  match nodeRow s t with
  | some (.sort u) => some u
  | _ => none

theorem sortOf_spec {s : State} (hwf : s.WF) {t : Nat} {e : Expr} (hn : NR s t e) :
    (∀ l, sortOf s t = some l → l < s.atoms.nl ∧ e = .sort (s.atoms.lvl l)) ∧
      (sortOf s t = none → ∀ u, e ≠ .sort u) := by
  obtain ⟨row, hrd, -, hat, hN⟩ := node_view hwf hn
  subst hN
  unfold sortOf
  rw [hrd]
  cases row with
  | sort l =>
    exact ⟨fun l' h => by cases h; exact ⟨hat, rfl⟩, fun h => nomatch h⟩
  | _ => exact ⟨fun _ h => (nomatch h), fun _ u hu => (nomatch hu)⟩

/-- The level of the sort under `n` leading `∀` of a node. -/
def peelSort (s : State) (n t : Nat) : Option Nat :=
  match peelN s n t with
  | some t' => sortOf s t'
  | none => none

theorem peelSort_spec {s : State} (hI : Inv s) {n t : Nat} {e : Expr} (hn : NR s t e) :
    (∀ l, peelSort s n t = some l →
        l < s.atoms.nl ∧ Expr.peelPis n e = some (.sort (s.atoms.lvl l))) ∧
      (peelSort s n t = none → ∀ u, Expr.peelPis n e ≠ some (.sort u)) := by
  unfold peelSort
  rcases peelN_spec hI n t e hn with ⟨t', e', h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    obtain ⟨ha, hb⟩ := sortOf_spec hI.wf h3
    exact ⟨fun l hl => ⟨(ha l hl).1, by rw [(ha l hl).2]⟩,
      fun hl u hu => hb hl u (Option.some.inj hu)⟩
  · rw [h1, h2]
    exact ⟨fun _ h => (nomatch h), fun _ u hu => (nomatch hu)⟩

/-! ## The walk of `type_class_node` -/

/-- What the walk of a type node ends at, on ids. -/
inductive TLeaf2 where
  | never
  | const (c ls n : Nat)
  | bound (dm n : Nat)
  | slot (j n : Nat)
  | unk

/-- The leaf at the head of the residual node `r`, in the telescope `root`, `d` binders deep. -/
def headLeaf2 (s : State) (root d r : Nat) : TLeaf2 :=
  match nodeRow s (stripApp s (r + 1) r 0).1 with
  | some (.const c ls) => .const c ls (stripApp s (r + 1) r 0).2
  | some (.bvar i) =>
    if i < d then
      match domAt s (d - 1 - i) root with
      | some dm => .bound dm (stripApp s (r + 1) r 0).2
      | none => .unk
    else .slot (i - d) (stripApp s (r + 1) r 0).2
  | _ => .unk

/-- The walk of `type_class_node`. -/
def typeLeaf2 (s : State) (t : Nat) : TLeaf2 :=
  match sortOf s (stripPi s (t + 1) t 0).1 with
  | some _ => .never
  | none => headLeaf2 s t (stripPi s (t + 1) t 0).2 (stripPi s (t + 1) t 0).1

/-- A leaf on ids against a leaf on terms. -/
def TLR (s : State) : TLeaf2 → TLeaf → Prop
  | .never, .never => True
  | .const c ls n, .const C us m =>
    ls < s.atoms.nls ∧ C = s.atoms.name c ∧ us = s.atoms.lvls ls ∧ n = m
  | .bound dm n, .bound D m => NR s dm D ∧ n = m
  | .slot j n, .slot j' n' => j = j' ∧ n = n'
  | .unk, .unk => True
  | _, _ => False

theorem headLeaf2_spec {s : State} (hwf : s.WF) {root d r : Nat} {e R : Expr}
    (hroot : NR s root e) (hr : NR s r R) :
    TLR s (headLeaf2 s root d r) (headLeaf e d R) := by
  obtain ⟨hc, hh⟩ := stripApp_spec hwf (r + 1) r 0 R (Nat.lt_succ_self _) hr
  obtain ⟨row, hrd, -, hat, hN⟩ := node_view hwf hh
  unfold headLeaf2 headLeaf
  rw [hrd, hN, hc, Nat.zero_add]
  cases row with
  | const c ls => exact ⟨hat, rfl, rfl, rfl⟩
  | bvar i =>
    simp only [absNRow, headLeafH]
    by_cases hi : i < d
    · rw [ite_eq_left hi, ite_eq_left hi]
      rcases domAt_spec hwf (d - 1 - i) root e hroot with ⟨dn, D, h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨h3, rfl⟩
      · rw [h1, h2]; trivial
    · rw [ite_eq_right hi, ite_eq_right hi]; exact ⟨rfl, rfl⟩
  | _ => trivial

theorem typeLeaf2_spec {s : State} (hwf : s.WF) {t : Nat} {e : Expr} (hn : NR s t e) :
    TLR s (typeLeaf2 s t) (typeLeaf e) := by
  obtain ⟨hd, hr⟩ := stripPi_spec hwf (t + 1) t 0 e (Nat.lt_succ_self _) hn
  obtain ⟨ha, hb⟩ := sortOf_spec hwf hr
  unfold typeLeaf2
  cases hso : sortOf s (stripPi s (t + 1) t 0).1 with
  | some l =>
    have : typeLeaf e = .never := by unfold typeLeaf; rw [(ha l hso).2]
    rw [this]; trivial
  | none =>
    rw [typeLeaf_of_ne (hb hso), hd, Nat.zero_add]
    exact headLeaf2_spec hwf hn hr

/-! ## The walk of `term_class_node` -/

/-- What the walk of a term node ends at, on ids. -/
inductive MLeaf2 where
  | slot (j : Nat)
  | const (c ls : Nat)
  | proj (S i : Nat)
  | never
  | unk

/-- The walk of `term_class_node`, `d` binders deep. -/
def termLeaf2 (s : State) : Nat → Nat → Nat → MLeaf2
  | 0, _, _ => .unk
  | k + 1, n, d =>
    match nodeRow s n with
    | some (.app f _ _) => termLeaf2 s k f d
    | some (.lam _ b) => termLeaf2 s k b (d + 1)
    | some (.letE _ _ b) => termLeaf2 s k b (d + 1)
    | some (.const c ls) => .const c ls
    | some (.bvar j) => if j < d then .unk else .slot (j - d)
    | some (.proj S i _) => .proj S i
    | some (.sort _) => .never
    | some (.pi _ _) => .never
    | some (.lit _ _) => .never
    | none => .unk

def MLR (s : State) : MLeaf2 → MLeaf → Prop
  | .slot j, .slot j' => j = j'
  | .const c ls, .const C us => ls < s.atoms.nls ∧ C = s.atoms.name c ∧ us = s.atoms.lvls ls
  | .proj S i, .proj S' i' => S' = s.atoms.name S ∧ i = i'
  | .never, .never => True
  | .unk, .unk => True
  | _, _ => False

theorem termLeaf2_spec {s : State} (hwf : s.WF) : ∀ (k n d : Nat) (e : Expr), n < k → NR s n e →
    MLR s (termLeaf2 s k n d) (termLeaf e d)
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, n, d, e, hk, hn => by
    obtain ⟨r, hrd, hkids, hat, hN⟩ := node_view hwf hn
    subst hN
    cases r with
    | app f x hd =>
      have := termLeaf2_spec hwf k f d _ (by have := (hkids f (by simp [NRec.kids])).2; omega)
        ⟨(hkids f (by simp [NRec.kids])).1, rfl⟩
      simpa only [termLeaf2, hrd, absNRow, termLeaf] using this
    | lam ty b =>
      have := termLeaf2_spec hwf k b (d + 1) _
        (by have := (hkids b (by simp [NRec.kids])).2; omega)
        ⟨(hkids b (by simp [NRec.kids])).1, rfl⟩
      simpa only [termLeaf2, hrd, absNRow, termLeaf] using this
    | letE ty v b =>
      have := termLeaf2_spec hwf k b (d + 1) _
        (by have := (hkids b (by simp [NRec.kids])).2; omega)
        ⟨(hkids b (by simp [NRec.kids])).1, rfl⟩
      simpa only [termLeaf2, hrd, absNRow, termLeaf] using this
    | const c ls =>
      simp only [termLeaf2, hrd, absNRow, termLeaf]
      exact ⟨hat, rfl, rfl⟩
    | bvar j =>
      simp only [termLeaf2, hrd, absNRow, termLeaf]
      by_cases hj : j < d
      · rw [ite_eq_left hj, ite_eq_left hj]; trivial
      · rw [ite_eq_right hj, ite_eq_right hj]; exact rfl
    | proj S i x =>
      simp only [termLeaf2, hrd, absNRow, termLeaf]
      exact ⟨rfl, rfl⟩
    | sort l => simp only [termLeaf2, hrd, absNRow, termLeaf]; trivial
    | pi ty b => simp only [termLeaf2, hrd, absNRow, termLeaf]; trivial
    | lit kd x => simp only [termLeaf2, hrd, absNRow, termLeaf]; trivial

/-! ## The readers -/

section Readers
variable {ops : AtomOps} {io : InstOps} {cmp : LvlCmp}

/-- `ZCLASS(linst(u, inst))`. -/
def zcl2 (ops : AtomOps) (cmp : LvlCmp) (u inst : Nat) : M (Option Bool) :=
  mbind (atomM fun a => ops.linst a u inst) fun l s => .ok (some (cmp.zero s.atoms l), s)

theorem zcl2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hcmp : cmp.OK) {s s' : State}
    {u inst : Nat} {r : Option Bool} (hu : u < s.atoms.nl) (hi : inst < s.atoms.nin)
    (h : zcl2 ops cmp u inst s = .ok (r, s')) :
    AStep s s' ∧ r = zcl (s.atoms.inst inst) (s.atoms.lvl u) := by
  obtain ⟨l, s1, h1, h2⟩ := mbind_ok h
  obtain ⟨a', hf, rfl⟩ := atomM_ok h1
  obtain ⟨hx, hl, hlv⟩ := hops.linst _ _ _ _ _ hu hi hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h2)
  refine ⟨⟨a', rfl, hx, fun hj => hk.linst _ _ _ _ _ hj hf⟩, ?_⟩
  show some (cmp.zero a' l) = some _
  rw [hcmp.zero a' l hl, hlv, isAlwaysZero_eq]

/-- The level of the sort under `n` leading `∀` of a constant's type: the stored result sort
at the full arity, the node walk below it. -/
def resAt (s : State) (c n : Nat) : Option Nat :=
  if n = (s.ct c).arity then (s.ct c).res else peelSort s n (s.ct c).ty

theorem formerResSort_some {e : Expr} {u : Level} (h : formerResSort e = some u) :
    e.piResult = .sort u := by
  unfold formerResSort at h
  split at h
  · rename_i s hs; rw [hs, Option.some.inj h]
  · exact nomatch h

theorem formerResSort_none {e : Expr} (h : formerResSort e = none) : ∀ u, e.piResult ≠ .sort u := by
  intro u hu
  unfold formerResSort at h
  rw [hu] at h
  exact nomatch h

theorem resAt_spec {s : State} (hJ : J env s) {c n : Nat} {ci : ConstantInfo}
    (hfind : env.find? (s.atoms.name c) = some ci) :
    (∀ l, resAt s c n = some l →
        l < s.atoms.nl ∧ Expr.peelPis n ci.toConstantVal.type = some (.sort (s.atoms.lvl l))) ∧
      (resAt s c n = none → ∀ u, Expr.peelPis n ci.toConstantVal.type ≠ some (.sort u)) := by
  obtain ⟨-, -, hty, htyN, har, hres⟩ := hJ.ct.gen c ci hfind
  unfold resAt
  by_cases hn : n = (s.ct c).arity
  · rw [ite_eq_left hn, hn, har, peelPis_piCount]
    cases hr : (s.ct c).res with
    | none =>
      rw [hr] at hres
      exact ⟨fun _ h => (nomatch h), fun _ u hu =>
        formerResSort_none hres u (Option.some.inj hu)⟩
    | some l =>
      rw [hr] at hres
      exact ⟨fun l' h => by
        cases h; exact ⟨hres.1, by rw [formerResSort_some hres.2]⟩, fun h => nomatch h⟩
  · rw [ite_eq_right hn]
    exact peelSort_spec hJ.inv ⟨hty, htyN⟩

theorem kindOf_some (ci : ConstantInfo) : kindOf (some ci) ≠ 0 := by
  cases ci <;> exact fun h => nomatch h

/-- **`head_type_class`.** -/
def headTC2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (c ls n : Nat) : M (Option Bool) :=
  fun s =>
    if (s.ct c).kind = 0 then .ok (none, s)
    else if (s.atoms.lvls ls).length = (s.ct c).nlps then
      if n ≤ (s.ct c).arity then
        match resAt s c n with
        | none => .ok (none, s)
        | some u =>
          mbind (atomM fun a => io.instMk a (s.ct c).lps ls) (fun inst => zcl2 ops cmp u inst) s
      else .ok (none, s)
    else .ok (none, s)

theorem headTC2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK)
    {s s' : State} {c ls n : Nat} {r : Option Bool} (hJ : J env s) (hls : ls < s.atoms.nls)
    (h : headTC2 ops io cmp c ls n s = .ok (r, s')) :
    AStep s s' ∧ r = headTC env (s.atoms.name c) (s.atoms.lvls ls) n := by
  unfold headTC2 at h
  have hkind := hJ.ct.kind c
  cases hfind : env.find? (s.atoms.name c) with
  | none =>
    rw [hfind] at hkind
    rw [ite_eq_left (show (s.ct c).kind = 0 from hkind)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, (headTC_none _ _ hfind).symm⟩
  | some ci =>
    rw [hfind] at hkind
    rw [ite_eq_right (by rw [hkind]; exact kindOf_some ci)] at h
    obtain ⟨hlps, hnlps, -, -, har, -⟩ := hJ.ct.gen c ci hfind
    by_cases hlen : (s.atoms.lvls ls).length = (s.ct c).nlps
    · rw [ite_eq_left hlen] at h
      rw [hnlps] at hlen
      by_cases hn : n ≤ (s.ct c).arity
      · rw [ite_eq_left hn] at h
        obtain ⟨ha, hb⟩ := resAt_spec hJ (n := n) hfind
        cases hra : resAt s c n with
        | none =>
          rw [hra] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact ⟨AStep.refl _, (headTC_peel hfind (hb hra)).symm⟩
        | some u =>
          rw [hra] at h
          obtain ⟨hu, hp⟩ := ha u hra
          obtain ⟨inst, s1, h1, h2⟩ := mbind_ok h
          obtain ⟨a1, hf, rfl⟩ := atomM_ok h1
          obtain ⟨hx, hin, hinst, hinj⟩ := hio.instMk _ _ _ _ _ hls hf
          obtain ⟨hs2, hr⟩ := zcl2_spec hops hk hcmp (s := { s with atoms := a1 })
            (Nat.lt_of_lt_of_le hu hx.nl) hin h2
          refine ⟨AStep.trans ⟨a1, rfl, hx, hinj⟩ hs2, ?_⟩
          rw [hr, headTC_eq hfind hlen hp]
          show zcl (a1.inst inst) (a1.lvl u) = _
          rw [hinst, hx.lvl u hu, hlps]
      · rw [ite_eq_right hn] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        refine ⟨AStep.refl _, (headTC_peel hfind fun u hu => ?_).symm⟩
        rw [peelPis_gt _ _ (by rw [← har]; omega)] at hu
        exact nomatch hu
    · rw [ite_eq_right hlen] at h
      rw [hnlps] at hlen
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, (headTC_len _ hfind hlen).symm⟩

/-- **`var_applied_class`.** -/
def varTC2 (ops : AtomOps) (cmp : LvlCmp) (ty n : Nat) : M (Option Bool) := fun s =>
  match rowD s ty with
  | .sort l => .ok (if n = 0 then some (cmp.zero s.atoms l) else none, s)
  | .pi nd f =>
    match peelSort s n nd with
    | some u => zcl2 ops cmp u (finst s f) s
    | none => .ok (none, s)
  | _ => .ok (none, s)

theorem varTC2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hcmp : cmp.OK) {s s' : State}
    {ty n : Nat} {T : Val} {r : Option Bool} (hJ : J env s) (hty : VR s ty T)
    (h : varTC2 ops cmp ty n s = .ok (r, s')) : AStep s s' ∧ r = varTC T n := by
  obtain ⟨row, hr, hrd, hok, hT⟩ := val_view hJ.inv.wf hty
  subst hT
  unfold varTC2 at h
  rw [hrd] at h
  cases row with
  | sort l =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨AStep.refl _, ?_⟩
    show _ = if n = 0 then some (s.atoms.lvl l).isAlwaysZero else none
    rw [hcmp.zero _ l hok, isAlwaysZero_eq]
  | pi nd f =>
    obtain ⟨t, b, fr, hN, hf, hA⟩ := pi_view hJ.inv.wf hok
    rw [hA]
    obtain ⟨ha, hb⟩ := peelSort_spec hJ.inv (n := n) hN
    dsimp only at h
    cases hps : peelSort s n nd with
    | none =>
      rw [hps] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, (varTC_pi_none _ _ (hb hps)).symm⟩
    | some u =>
      rw [hps] at h
      obtain ⟨hu, hp⟩ := ha u hps
      obtain ⟨hs, hr⟩ := zcl2_spec hops hk hcmp hu
        (by rw [finst_of hf]; exact (hJ.inv.wf.frames f fr hf).1) h
      exact ⟨hs, by rw [hr, varTC_pi_eq _ _ hp, finst_of hf]⟩
  | lam nd f =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨AStep.refl _, ?_⟩
    simp only [absRow]; split <;> rfl
  | _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, rfl⟩

/-- The answer at a leaf of a type node that is not a slot of the frame. -/
def leafTC2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (inst : Nat) :
    TLeaf2 → M (Option Bool)
  | .never => fun s => .ok (some false, s)
  | .const c ls n =>
    mbind (atomM fun a => ops.lsinst a ls inst) fun ls' => headTC2 ops io cmp c ls' n
  | .bound dm n => fun s =>
    match peelSort s n dm with
    | some u => zcl2 ops cmp u inst s
    | none => .ok (none, s)
  | .slot _ _ => fun s => .ok (none, s)
  | .unk => fun s => .ok (none, s)

theorem leafTC2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK)
    {s s' : State} {inst : Nat} {l2 : TLeaf2} {l : TLeaf} {r : Option Bool} (hJ : J env s)
    (hi : inst < s.atoms.nin) (hl : TLR s l2 l)
    (h : leafTC2 ops io cmp inst l2 s = .ok (r, s')) :
    AStep s s' ∧ r = leafTC env (s.atoms.inst inst) l := by
  cases l2 with
  | never =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, rfl⟩
  | unk =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, rfl⟩
  | slot j n =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, rfl⟩
  | const c ls n =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨hls, rfl, rfl, rfl⟩ := hl
    obtain ⟨ls', s1, h1, h2⟩ := mbind_ok h
    obtain ⟨a1, hf, rfl⟩ := atomM_ok h1
    obtain ⟨hx, hl', hlv⟩ := hops.lsinst _ _ _ _ _ hls hi hf
    have hs1 : AStep s { s with atoms := a1 } :=
      ⟨a1, rfl, hx, fun hj => hk.lsinst _ _ _ _ _ hj hf⟩
    obtain ⟨hs2, hr⟩ := headTC2_spec hops hk hio hcmp (hJ.step hs1).1 hl' h2
    refine ⟨hs1.trans hs2, ?_⟩
    rw [hr]
    show headTC env (a1.name c) (a1.lvls ls') n = headTC env _ (List.map _ _) n
    rw [hx.name, hlv]
  | bound dm n =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨hN, rfl⟩ := hl
    obtain ⟨ha, hb⟩ := peelSort_spec hJ.inv (n := n) hN
    simp only [leafTC2] at h
    cases hps : peelSort s n dm with
    | none =>
      rw [hps] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, (leafTC_bound_none _ (hb hps)).symm⟩
    | some u =>
      rw [hps] at h
      obtain ⟨hu, hp⟩ := ha u hps
      obtain ⟨hs, hr⟩ := zcl2_spec hops hk hcmp hu hi h
      exact ⟨hs, by rw [hr, leafTC_bound_eq _ hp]⟩

/-- **`type_class_node`**; `slot2 j n`: the reader at slot `j` of the frame with `n`
arguments. -/
def typeNode2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (slot2 : Nat → Nat → M (Option Bool))
    (t inst : Nat) : M (Option Bool) := fun s =>
  match typeLeaf2 s t with
  | .slot j n => slot2 j n s
  | l => leafTC2 ops io cmp inst l s

theorem typeNode2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK)
    {s s' : State} {slot2 : Nat → Nat → M (Option Bool)} {slotf : Nat → Nat → Option Bool}
    {t inst : Nat} {e : Expr} {r : Option Bool} (hJ : J env s) (hn : NR s t e)
    (hi : inst < s.atoms.nin)
    (hslot : ∀ j n r s', slot2 j n s = .ok (r, s') → AStep s s' ∧ r = slotf j n)
    (h : typeNode2 ops io cmp slot2 t inst s = .ok (r, s')) :
    AStep s s' ∧ r = typeNodeC env slotf e (s.atoms.inst inst) := by
  have hl := typeLeaf2_spec hJ.inv.wf hn
  unfold typeNode2 at h
  unfold typeNodeC
  generalize typeLeaf2 s t = L2 at h hl
  generalize typeLeaf e = L1 at hl
  cases L2 with
  | slot j n =>
    cases L1 <;> first | exact hl.elim | skip
    obtain ⟨rfl, rfl⟩ := hl
    exact hslot _ _ _ _ h
  | never =>
    cases L1 <;> first | exact hl.elim | skip
    exact leafTC2_spec hops hk hio hcmp hJ hi hl h
  | unk =>
    cases L1 <;> first | exact hl.elim | skip
    exact leafTC2_spec hops hk hio hcmp hJ hi hl h
  | const c ls n =>
    cases L1 <;> first | exact hl.elim | skip
    exact leafTC2_spec hops hk hio hcmp hJ hi hl h
  | bound dm n =>
    cases L1 <;> first | exact hl.elim | skip
    exact leafTC2_spec hops hk hio hcmp hJ hi hl h

/-- **`const_class`** (without its cache `CPD`). -/
def constTC2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (c ls : Nat) : M (Option Bool) :=
  fun s =>
    if (s.ct c).kind = 0 then .ok (none, s)
    else if (s.atoms.lvls ls).length = (s.ct c).nlps then
      mbind (atomM fun a => io.instMk a (s.ct c).lps ls)
        (fun inst => typeNode2 ops io cmp (fun _ _ s1 => .ok (none, s1)) (s.ct c).ty inst) s
    else .ok (none, s)

theorem constTC2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK)
    {s s' : State} {c ls : Nat} {r : Option Bool} (hJ : J env s) (hls : ls < s.atoms.nls)
    (h : constTC2 ops io cmp c ls s = .ok (r, s')) :
    AStep s s' ∧ r = constTC env (s.atoms.name c) (s.atoms.lvls ls) := by
  unfold constTC2 at h
  have hkind := hJ.ct.kind c
  cases hfind : env.find? (s.atoms.name c) with
  | none =>
    rw [hfind] at hkind
    rw [ite_eq_left (show (s.ct c).kind = 0 from hkind)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, (constTC_none _ hfind).symm⟩
  | some ci =>
    rw [hfind] at hkind
    rw [ite_eq_right (by rw [hkind]; exact kindOf_some ci)] at h
    obtain ⟨hlps, hnlps, hty, htyN, -, -⟩ := hJ.ct.gen c ci hfind
    by_cases hlen : (s.atoms.lvls ls).length = (s.ct c).nlps
    · rw [ite_eq_left hlen] at h
      rw [hnlps] at hlen
      obtain ⟨inst, s1, h1, h2⟩ := mbind_ok h
      obtain ⟨a1, hf, rfl⟩ := atomM_ok h1
      obtain ⟨hx, hin, hinst, hinj⟩ := hio.instMk _ _ _ _ _ hls hf
      have hs1 : AStep s { s with atoms := a1 } := ⟨a1, rfl, hx, hinj⟩
      obtain ⟨hJ1, hle⟩ := hJ.step hs1
      obtain ⟨hs2, hr⟩ := typeNode2_spec hops hk hio hcmp (slotf := fun _ _ => none) hJ1
        ((show NR s _ _ from ⟨hty, htyN⟩).mono hJ.inv.wf hle) hin
        (fun j n r s' hh => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hh)
          exact ⟨AStep.refl _, rfl⟩) h2
      refine ⟨hs1.trans hs2, ?_⟩
      rw [hr, constTC_eq hfind hlen]
      show typeNodeC env _ _ (a1.inst inst) = _
      rw [hinst, hlps]
    · rw [ite_eq_right hlen] at h
      rw [hnlps] at hlen
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, (constTC_len hfind hlen).symm⟩

/-- A family at its full arity whose stored result sort is never zero. -/
def famTC2 (cmp : LvlCmp) (s : State) (c n : Nat) : Option Bool :=
  if (s.ct c).kind = 0 then none
  else if n = (s.ct c).arity then
    match (s.ct c).res with
    | some rs => if cmp.never s.atoms rs then some false else none
    | none => none
  else none

theorem famTC2_spec (hcmp : cmp.OK) {s : State} (hJ : J env s) (c n : Nat) :
    famTC2 cmp s c n = famTC env (s.atoms.name c) n := by
  unfold famTC2 famTC
  have hkind := hJ.ct.kind c
  cases hfind : env.find? (s.atoms.name c) with
  | none =>
    rw [hfind] at hkind
    rw [ite_eq_left (show (s.ct c).kind = 0 from hkind)]
  | some ci =>
    rw [hfind] at hkind
    rw [ite_eq_right (by rw [hkind]; exact kindOf_some ci)]
    obtain ⟨-, -, -, -, har, hres⟩ := hJ.ct.gen c ci hfind
    dsimp only
    rw [har]
    by_cases hn : n = piCount ci.toConstantVal.type
    · rw [ite_eq_left hn, ite_eq_left hn]
      cases hr : (s.ct c).res with
      | none => rw [hr] at hres; rw [hres]
      | some l =>
        rw [hr] at hres
        rw [hres.2]
        dsimp only
        rw [hcmp.never _ l hres.1]
    · rw [ite_eq_right hn, ite_eq_right hn]

/-- At a field body's residual node. -/
def bodyTC2 (cmp : LvlCmp) (s : State) (r : Nat) : Option Bool :=
  match sortOf s r with
  | some _ => some false
  | none =>
    match nodeRow s (stripApp s (r + 1) r 0).1 with
    | some (.const c _) => famTC2 cmp s c (stripApp s (r + 1) r 0).2
    | _ => none

theorem bodyTC2_spec (hcmp : cmp.OK) {s : State} (hJ : J env s) {r : Nat} {R : Expr}
    (hr : NR s r R) : bodyTC2 cmp s r = bodyTC env R := by
  obtain ⟨ha, hb⟩ := sortOf_spec hJ.inv.wf hr
  unfold bodyTC2
  cases hso : sortOf s r with
  | some l => rw [(ha l hso).2]; rfl
  | none =>
    rw [bodyTC_of_ne (hb hso)]
    obtain ⟨hc, hh⟩ := stripApp_spec hJ.inv.wf (r + 1) r 0 R (Nat.lt_succ_self _) hr
    obtain ⟨row, hrd, -, -, hN⟩ := node_view hJ.inv.wf hh
    dsimp only
    rw [hrd, hN, hc, Nat.zero_add]
    cases row with
    | const c ls => exact famTC2_spec hcmp hJ c _
    | _ => rfl

/-- **`proj_class`.** -/
def projTC2 (cmp : LvlCmp) (s : State) (S i : Nat) : Option Bool :=
  match (s.ct S).tbl with
  | none => none
  | some q =>
    if i < q.2.2.1 then
      match (s.ct S).bodies[i]? with
      | none => none
      | some t => bodyTC2 cmp s (stripPi s (t + 1) t 0).1
    else none

theorem projTC2_spec (hcmp : cmp.OK) {s : State} (hJ : J env s) (S i : Nat) :
    projTC2 cmp s S i = projTC env (s.atoms.name S) i := by
  have htbl := hJ.ct.tbl S
  unfold projTC2 projTC
  cases hq : (s.ct S).tbl with
  | none =>
    cases hft : env.findTable? (s.atoms.name S) with
    | none => rfl
    | some t => rw [hq, hft] at htbl; exact htbl.elim
  | some q =>
    obtain ⟨tc, np, nf, nl⟩ := q
    cases hft : env.findTable? (s.atoms.name S) with
    | none => rw [hq, hft] at htbl; exact htbl.elim
    | some t =>
      rw [hq, hft] at htbl
      obtain ⟨-, -, hnf, -⟩ := htbl
      obtain ⟨hlen, hbody⟩ := hJ.ct.bodies S t hft
      dsimp only
      subst hnf
      by_cases hi : i < t.numFields
      · rw [ite_eq_left hi]
        cases hb : (s.ct S).bodies[i]? with
        | none =>
          have : ¬ i < t.bodies.size := by
            rw [← hlen]; exact Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hb)
          rw [ite_eq_right fun hh => this hh.2]
        | some n =>
          obtain ⟨hn, hN⟩ := hbody i n hb
          have hlt : i < t.bodies.size := by
            rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hb).1
          dsimp only
          rw [ite_eq_left ⟨hi, hlt⟩]
          exact bodyTC2_spec hcmp hJ
            (stripPi_spec hJ.inv.wf (n + 1) n 0 _ (Nat.lt_succ_self _) ⟨hn, hN⟩).2
      · rw [ite_eq_right hi, ite_eq_right fun hh => hi hh.1]

/-- The answer at a leaf of a term node that is not a slot of the frame. -/
def mleafTC2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (inst : Nat) :
    MLeaf2 → M (Option Bool)
  | .slot _ => fun s => .ok (none, s)
  | .const c ls =>
    mbind (atomM fun a => ops.lsinst a ls inst) fun ls' => constTC2 ops io cmp c ls'
  | .proj S i => fun s => .ok (projTC2 cmp s S i, s)
  | .never => fun s => .ok (some false, s)
  | .unk => fun s => .ok (none, s)

theorem mleafTC2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK)
    {s s' : State} {inst : Nat} {l2 : MLeaf2} {l : MLeaf} {r : Option Bool} (hJ : J env s)
    (hi : inst < s.atoms.nin) (hl : MLR s l2 l)
    (h : mleafTC2 ops io cmp inst l2 s = .ok (r, s')) :
    AStep s s' ∧ r = mleafTC env (s.atoms.inst inst) l := by
  cases l2 with
  | never =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, rfl⟩
  | unk =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, rfl⟩
  | slot j =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, rfl⟩
  | proj S i =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨AStep.refl _, projTC2_spec hcmp hJ S i⟩
  | const c ls =>
    cases l <;> first | exact hl.elim | skip
    obtain ⟨hls, rfl, rfl⟩ := hl
    obtain ⟨ls', s1, h1, h2⟩ := mbind_ok h
    obtain ⟨a1, hf, rfl⟩ := atomM_ok h1
    obtain ⟨hx, hl', hlv⟩ := hops.lsinst _ _ _ _ _ hls hi hf
    have hs1 : AStep s { s with atoms := a1 } :=
      ⟨a1, rfl, hx, fun hj => hk.lsinst _ _ _ _ _ hj hf⟩
    obtain ⟨hs2, hr⟩ := constTC2_spec hops hk hio hcmp (hJ.step hs1).1 hl' h2
    refine ⟨hs1.trans hs2, ?_⟩
    rw [hr]
    show constTC env (a1.name c) (a1.lvls ls') = constTC env _ (List.map _ _)
    rw [hx.name, hlv]

/-- An application node (`NTAG(n) == N_APP`). -/
def isAppN (s : State) (n : Nat) : Bool :=
  match nodeRow s n with
  | some (.app _ _ _) => true
  | _ => false

theorem isAppN_spec {s : State} (hwf : s.WF) {n : Nat} {e : Expr} (hn : NR s n e) :
    isAppN s n = isAppE e := by
  obtain ⟨row, hrd, -, -, hN⟩ := node_view hwf hn
  subst hN
  unfold isAppN
  rw [hrd]
  cases row <;> rfl

/-- **`applied_type_class`**: the type value `v` applied to `n` arguments. -/
def atc2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) : Nat → Nat → Nat → M (Option Bool)
  | 0, _, _ => fun _ => .error .fuel
  | k + 1, v, n => fun s =>
    match rowD s v with
    | .const c ls => headTC2 ops io cmp c ls n s
    | .app h args =>
      match rowD s h with
      | .const c ls => headTC2 ops io cmp c ls (n + args.length) s
      | .var _ ty => varTC2 ops cmp ty (n + args.length) s
      | _ => .ok (none, s)
    | .var _ ty => varTC2 ops cmp ty n s
    | .sort _ => .ok (if n = 0 then some false else none, s)
    | .pi nd f =>
      if n = 0 then
        typeNode2 ops io cmp (fun j m s1 =>
          if frLookup s1 f j = 0 then .ok (none, s1)
          else atc2 ops io cmp k (frLookup s1 f j) m s1) nd (finst s f) s
      else .ok (none, s)
    | .thunk nd f =>
      if n = 0 ∧ isAppN s nd = true then
        typeNode2 ops io cmp (fun j m s1 =>
          if frLookup s1 f j = 0 then .ok (none, s1)
          else atc2 ops io cmp k (frLookup s1 f j) m s1) nd (finst s f) s
      else .ok (none, s)
    | _ => .ok (none, s)

theorem atc_app_other {a : Atoms} {ns : Array NEnt} {fs : Array FRec} {g : Nat → Val}
    {rh : VRec} (h1 : ∀ c ls, rh ≠ .const c ls) (h2 : ∀ l ty, rh ≠ .var l ty) (as : List Val)
    (n : Nat) : atc env (.app (absRow a ns fs g rh) as) n = none := by
  cases rh with
  | const c ls => exact absurd rfl (h1 c ls)
  | var l ty => exact absurd rfl (h2 l ty)
  | lam nd f => simp only [absRow]; split <;> simp [atc]
  | pi nd f => simp only [absRow]; split <;> simp [atc]
  | _ => simp [absRow, atc]

theorem atc2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK) :
    ∀ (k v n : Nat) (s s' : State) (X : Val) (r : Option Bool), J env s → VR s v X →
      atc2 ops io cmp k v n s = .ok (r, s') → AStep s s' ∧ r = atc env X n
  | 0, _, _, _, _, _, _, _, _, h => nomatch h
  | k + 1, v, n, s, s', X, r, hJ, hv, h => by
    have hwf := hJ.inv.wf
    obtain ⟨row, hr, hrd, hok, hX⟩ := val_view hwf hv
    subst hX
    have hslot : ∀ (f : Nat) (fr : FRec), s.frames[f]? = some fr → ∀ j m r s',
        (if frLookup s f j = 0 then (Except.ok (none, s) : Except Err (Option Bool × State))
          else atc2 ops io cmp k (frLookup s f j) m s) = .ok (r, s') →
        AStep s s' ∧ r = atcSlot env (fr.slots.map (absV s)) j m := by
      intro f fr hf j m r s' hh
      rw [atcSlot_get]
      rcases slot_spec hwf hf j with ⟨h0, hg | hg⟩ | ⟨hvr, hg⟩
      · rw [ite_eq_left h0] at hh
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hh)
        rw [hg]; exact ⟨AStep.refl _, rfl⟩
      · rw [ite_eq_left h0] at hh
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hh)
        rw [hg]; exact ⟨AStep.refl _, by simp [atc]⟩
      · rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hvr.1.1)] at hh
        rw [hg]
        exact atc2_spec hops hk hio hcmp k _ m s s' _ r hJ hvr hh
    cases row with
    | const c ls =>
      simp only [atc2, hrd] at h
      obtain ⟨hs, hr⟩ := headTC2_spec hops hk hio hcmp hJ hok h
      exact ⟨hs, by rw [hr]; simp only [absRow, atc]⟩
    | app hd args =>
      obtain ⟨⟨⟨hd0, hdlt⟩, -⟩, -, rh, hrh, -⟩ := hok
      have hrdh : rowD s hd = rh := rowD_of hrh
      have hH := hwf.absV_eq hrh
      have hokh := hwf.rows hd rh hrh
      cases rh with
      | const c ls =>
        simp only [atc2, hrd, hrdh] at h
        obtain ⟨hs, hr⟩ := headTC2_spec hops hk hio hcmp hJ hokh h
        exact ⟨hs, by rw [hr]; simp only [absRow, hH, atc, List.length_map]⟩
      | var l ty =>
        simp only [atc2, hrd, hrdh] at h
        obtain ⟨hs, hr⟩ := varTC2_spec hops hk hcmp hJ
          (T := absV s ty) ⟨⟨hokh.1, by have := hv.1.2; have := hokh.2; omega⟩, rfl⟩ h
        exact ⟨hs, by rw [hr]; simp only [absRow, hH, atc, List.length_map]⟩
      | _ =>
        simp only [atc2, hrd, hrdh] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        refine ⟨AStep.refl _, ?_⟩
        show none = atc env (.app (absV s hd) (args.map (absV s))) n
        rw [hH]
        exact (atc_app_other (by intro _ _ hh; exact nomatch hh) (by intro _ _ hh; exact nomatch hh) _ _).symm
    | var l ty =>
      simp only [atc2, hrd] at h
      obtain ⟨hs, hr⟩ := varTC2_spec hops hk hcmp hJ
        (T := absV s ty) ⟨⟨hok.1, by have := hv.1.2; have := hok.2; omega⟩, rfl⟩ h
      exact ⟨hs, by rw [hr]; simp only [absRow, atc]⟩
    | sort l =>
      simp only [atc2, hrd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, by simp only [absRow, atc]⟩
    | pi nd f =>
      obtain ⟨ty, b, fr, hN, hf, hA⟩ := pi_view hwf hok
      rw [hA]
      simp only [atc2, hrd] at h
      by_cases hn : n = 0
      · subst hn
        rw [ite_eq_left rfl] at h
        obtain ⟨hs, hr⟩ := typeNode2_spec hops hk hio hcmp hJ hN
          (by rw [finst_of hf]; exact (hwf.frames f fr hf).1) (hslot f fr hf) h
        exact ⟨hs, by rw [hr, atc_pi, finst_of hf]⟩
      · rw [ite_eq_right hn] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨AStep.refl _, (atc_pi_ne _ _ _ _ hn).symm⟩
    | thunk nd f =>
      obtain ⟨fr, hN, hf, hA⟩ := thunk_view hok
      rw [hA]
      simp only [atc2, hrd] at h
      rw [isAppN_spec hwf hN] at h
      by_cases hn : n = 0 ∧ isAppE (absN s.atoms s.nodes nd) = true
      · rw [ite_eq_left hn] at h
        obtain ⟨rfl, happ⟩ := hn
        obtain ⟨hs, hr⟩ := typeNode2_spec hops hk hio hcmp hJ hN
          (by rw [finst_of hf]; exact (hwf.frames f fr hf).1) (hslot f fr hf) h
        exact ⟨hs, by rw [hr, atc_thunk _ _ happ, finst_of hf]⟩
      · rw [ite_eq_right hn] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨AStep.refl _, (atc_thunk_ne _ _ hn).symm⟩
    | lam nd f =>
      simp only [atc2, hrd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨AStep.refl _, ?_⟩
      simp only [absRow]; split <;> simp [atc]
    | none =>
      simp only [atc2, hrd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, by simp [absRow, atc]⟩
    | lit kd x =>
      simp only [atc2, hrd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, by simp [absRow, atc]⟩
    | proj S i x =>
      simp only [atc2, hrd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, by simp [absRow, atc]⟩

/-- **`term_class_node`**; `rec`: the reader on values. -/
def termNode2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (rec : Nat → M (Option Bool))
    (nd f : Nat) : M (Option Bool) := fun s =>
  match termLeaf2 s (nd + 1) nd 0 with
  | .slot j => if frLookup s f j = 0 then .ok (none, s) else rec (frLookup s f j) s
  | l => mleafTC2 ops io cmp (finst s f) l s

theorem termNode2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK)
    {s s' : State} {rec : Nat → M (Option Bool)} {nd f : Nat} {fr : FRec} {e : Expr}
    {r : Option Bool} (hJ : J env s) (hn : NR s nd e) (hf : s.frames[f]? = some fr)
    (hrec : ∀ v X r s', VR s v X → rec v s = .ok (r, s') → AStep s s' ∧ r = fastV env X)
    (h : termNode2 ops io cmp rec nd f s = .ok (r, s')) :
    AStep s s' ∧
      r = termNodeC env (fastSlot env (fr.slots.map (absV s))) e (s.atoms.inst fr.inst) := by
  have hwf := hJ.inv.wf
  have hl := termLeaf2_spec hwf (nd + 1) nd 0 e (Nat.lt_succ_self _) hn
  have hi : finst s f < s.atoms.nin := by rw [finst_of hf]; exact (hwf.frames f fr hf).1
  unfold termNode2 at h
  unfold termNodeC
  rw [← finst_of hf]
  generalize termLeaf2 s (nd + 1) nd 0 = L2 at h hl
  generalize termLeaf e 0 = L1 at hl
  cases L2 with
  | slot j =>
    cases L1 <;> first | exact hl.elim | skip
    obtain rfl := hl
    dsimp only at h ⊢
    rw [fastSlot_get]
    rcases slot_spec hwf hf j with ⟨h0, hg | hg⟩ | ⟨hvr, hg⟩
    · rw [ite_eq_left h0] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      rw [hg]; exact ⟨AStep.refl _, rfl⟩
    · rw [ite_eq_left h0] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      rw [hg]; exact ⟨AStep.refl _, by simp [fastV]⟩
    · rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hvr.1.1)] at h
      rw [hg]
      exact hrec _ _ _ _ hvr h
  | never =>
    cases L1 <;> first | exact hl.elim | skip
    exact mleafTC2_spec hops hk hio hcmp hJ hi hl h
  | unk =>
    cases L1 <;> first | exact hl.elim | skip
    exact mleafTC2_spec hops hk hio hcmp hJ hi hl h
  | const c ls =>
    cases L1 <;> first | exact hl.elim | skip
    exact mleafTC2_spec hops hk hio hcmp hJ hi hl h
  | proj S i =>
    cases L1 <;> first | exact hl.elim | skip
    exact mleafTC2_spec hops hk hio hcmp hJ hi hl h

/-- **`fast_class`** (without its cache `VF_CLASS`). -/
def fast2 (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) : Nat → Nat → M (Option Bool)
  | 0, _ => fun _ => .error .fuel
  | k + 1, v => fun s =>
    match rowD s v with
    | .none => .ok (some false, s)
    | .sort _ => .ok (some false, s)
    | .lit _ _ => .ok (some false, s)
    | .const c ls => constTC2 ops io cmp c ls s
    | .app h _ => fast2 ops io cmp k h s
    | .var _ ty => atc2 ops io cmp k ty 0 s
    | .proj S i _ => .ok (projTC2 cmp s S i, s)
    | .pi _ _ => .ok (some false, s)
    | .lam nd f => termNode2 ops io cmp (fast2 ops io cmp k) nd f s
    | .thunk nd f => termNode2 ops io cmp (fast2 ops io cmp k) nd f s

theorem fast2_spec (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK) :
    ∀ (k v : Nat) (s s' : State) (X : Val) (r : Option Bool), J env s → VR s v X →
      fast2 ops io cmp k v s = .ok (r, s') → AStep s s' ∧ r = fastV env X
  | 0, _, _, _, _, _, _, _, h => nomatch h
  | k + 1, v, s, s', X, r, hJ, hv, h => by
    have hwf := hJ.inv.wf
    obtain ⟨row, hr, hrd, hok, hX⟩ := val_view hwf hv
    subst hX
    have ih : ∀ v X r s', VR s v X → fast2 ops io cmp k v s = .ok (r, s') →
        AStep s s' ∧ r = fastV env X :=
      fun v X r s' hv hh => fast2_spec hops hk hio hcmp k v s s' X r hJ hv hh
    cases row with
    | none => exact absurd hv.1.1 (by rw [show v = 0 from hok]; exact Nat.lt_irrefl 0)
    | sort l =>
      simp only [fast2, hrd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, by simp only [absRow, fastV]⟩
    | lit kd x =>
      simp only [fast2, hrd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, by simp only [absRow, fastV]⟩
    | const c ls =>
      simp only [fast2, hrd] at h
      obtain ⟨hs, hr⟩ := constTC2_spec hops hk hio hcmp hJ hok h
      exact ⟨hs, by rw [hr]; simp only [absRow, fastV]⟩
    | app hd args =>
      obtain ⟨⟨⟨hd0, hdlt⟩, -⟩, -, -⟩ := hok
      simp only [fast2, hrd] at h
      obtain ⟨hs, hr⟩ := ih hd (absV s hd) r s'
        ⟨⟨hd0, by have := hv.1.2; omega⟩, rfl⟩ h
      exact ⟨hs, by rw [hr]; simp only [absRow, fastV]⟩
    | var l ty =>
      simp only [fast2, hrd] at h
      obtain ⟨hs, hr⟩ := atc2_spec hops hk hio hcmp k ty 0 s s' (absV s ty) r hJ
        ⟨⟨hok.1, by have := hv.1.2; have := hok.2; omega⟩, rfl⟩ h
      exact ⟨hs, by rw [hr]; simp only [absRow, fastV]⟩
    | proj S i x =>
      simp only [fast2, hrd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, by rw [projTC2_spec hcmp hJ]; simp only [absRow, fastV]⟩
    | pi nd f =>
      obtain ⟨ty, b, fr, hN, hf, hA⟩ := pi_view hwf hok
      rw [hA]
      simp only [fast2, hrd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨AStep.refl _, by simp only [fastV]⟩
    | lam nd f =>
      obtain ⟨ty, b, fr, hN, hf, hA⟩ := lam_view hwf hok
      rw [hA, fastV_lam]
      simp only [fast2, hrd] at h
      exact termNode2_spec hops hk hio hcmp hJ hN hf ih h
    | thunk nd f =>
      obtain ⟨fr, hN, hf, hA⟩ := thunk_view hok
      rw [hA, fastV_thunk]
      simp only [fast2, hrd] at h
      exact termNode2_spec hops hk hio hcmp hJ hN hf ih h

end Readers

/-! ## The reader of the tower -/

/-- A computation on the stores alone against a pure L1 value, with the constant table at
hand. -/
theorem Sim.liftT {α β : Type} {tr : Nat → Option Snap} {pre : State → Prop} {m : M α} {b : β}
    {R : State → α → β → Prop}
    (h : ∀ s a s', Inv s → pre s → CtOK env s → m s = .ok (a, s') →
      s.Le s' ∧ s'.WF ∧ s'.COK ∧ s'.atoms.Inj ∧ s'.c.t = s.c.t ∧ s'.c.org = s.c.org ∧ RCov s' ∧
        R s' a b) :
    Sim env tr pre (K.lift m) (Pure.pure b : NM.M St β) R := fun hh s t hI hp hT =>
  Sim.lift (pre := fun s => pre s ∧ CtOK env s)
    (fun s a s' hI0 hp0 hm => h s a s' hI0 hp0.1 hp0.2 hm) hh s t hI ⟨hp, hT.ct⟩ hT

/-- **The reader of `is_proof`**: `fast_class` at a value id. -/
def fastRd (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) (v : Nat) : K (Option Bool) :=
  K.lift (fast2 ops io cmp (v + 1) v)

/-- **`fast_class` on the flat stores is L1's `fastV`.** -/
theorem fastRd_sim {ops : AtomOps} {io : InstOps} {cmp : LvlCmp} {tr : Nat → Option Snap}
    (hops : ops.OK) (hk : ops.KeepsInj) (hio : io.OK) (hcmp : cmp.OK) :
    RdSim env tr (fastRd ops io cmp) (fastV env) := by
  intro v X
  refine Sim.liftT fun s r s' hI hv hct hm => ?_
  obtain ⟨hs, hr⟩ := fast2_spec hops hk hio hcmp (v + 1) v s s' X r ⟨hI, hct⟩ hv hm
  obtain ⟨hJ', hle⟩ := (J.mk hI hct).step hs
  obtain ⟨a', rfl, -, -⟩ := hs
  exact ⟨hle, hJ'.inv.wf, hJ'.inv.cok, hJ'.inv.inj, rfl, rfl, hJ'.inv.cov, hr.symm⟩

end NM.L2

#print axioms NM.L2.fastRd_sim
