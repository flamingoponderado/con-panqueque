import ConPanqueque.NM.L2.Cov
import ConPanqueque.NM.S.Infer

/-!
# NM/L2/TyKey: keys, types and origins of the type memos, as ids

The type memos of L1 (`tyio`, `tyf`, `chk`; `NM/S/State.lean`) are keyed by VALUES; a thunk or a
closure value is "node + trimmed frame" (`NM.nodeKey`).  The flat machine keys `T_TYT` by
`frame << 32 | node` without creating a value row.  Here:

* `absKey`: a `TKey` read as L1's key; `KOK`: a value key is not a thunk or closure row (those
  are keyed by their node), so that **`absKey_inj`**: equal L1 keys, equal L2 keys.
* `absT`, `absPend`: a `T2` as a `TVal`, a `Pend2` as a `Pend`.
* `absF_inj`: frame ids are injective (L2-ARCH section 6, item 4).
* Every reading is stable under growth of the stores (`absKey_le`, `absT_le`, `absPend_le`).
-/

namespace NM.L2
open ConLeche

/-- A value id of the state. -/
def VOK (s : State) (v : Nat) : Prop := 0 < v ∧ v < s.vals.size

theorem VOK.mono {s s' : State} {v : Nat} (hle : s.Le s') (h : VOK s v) : VOK s' v :=
  ⟨h.1, hle.vlt h.2⟩

/-- A key as L1 reads it. -/
def absKey (s : State) : TKey → Val
  | .val v => absV s v
  | .node n f => nodeVal (absN s.atoms s.nodes n) (absF s f)

/-- The type of the λ-closure of a node over a frame. -/
def lamTyOf (e : Expr) (fr : Frame) : TVal :=
  match e with
  | .lam ty b => .lamTy ty b fr.inst fr.slots
  | _ => .val .dummy

/-- A type as L1 reads it. -/
def absT (s : State) : T2 → TVal
  | .val v => .val (absV s v)
  | .lamTy n f => lamTyOf (absN s.atoms s.nodes n) (absF s f)

def absSig (s : State) (σ : List (Nat × Nat)) : List (Nat × Val) :=
  σ.map fun p => (p.1, absV s p.2)

/-- An origin as L1 reads it. -/
def absPend (s : State) : Pend2 → Pend
  | none => none
  | some (_, f, σ) => some ((absF s f).slots, absSig s σ)

/-- A key of the state: a value id whose row is not a thunk or a closure, or a node and a
frame. -/
def KOK (s : State) : TKey → Prop
  | .val v => VOK s v ∧ ∀ r, s.vals[v]? = some r → r.isClos = false
  | .node n f => n < s.nodes.size ∧ f < s.frames.size

/-- A type of the state: a value id, or a λ-type whose frame covers its node (so that domain
and body evaluate under it, and under its variable). -/
def TOK (s : State) : T2 → Prop
  | .val v => VOK s v
  | .lamTy n f => n < s.nodes.size ∧ f < s.frames.size ∧ CovF s n f

def POK (s : State) : Pend2 → Prop
  | none => True
  | some (n, f, σ) => TOK s (.lamTy n f) ∧ ∀ p ∈ σ, VOK s p.2

/-- **The origin belongs to the type** (the walk's `og` block holds the λ-type it belongs to,
`13_tc.pk:155-164`): the root of an origin of a λ-type `(n, f)` is the same node under a frame
with the same instance (`substFr` changes the slots only). -/
def PT (s : State) : T2 → Pend2 → Prop
  | .lamTy n f, some (n0, f0, _) => n0 = n ∧ (absF s f0).inst = (absF s f).inst
  | _, _ => True

theorem KOK.mono {s s' : State} (hle : s.Le s') {k : TKey} (h : KOK s k) : KOK s' k := by
  cases k with
  | val v =>
    obtain ⟨hv, hr⟩ := h
    refine ⟨hv.mono hle, fun r hr' => ?_⟩
    obtain ⟨r0, h0⟩ := get_of_lt hv.2
    rw [hle.vals v r0 h0] at hr'
    obtain rfl := Option.some.inj hr'
    exact hr r0 h0
  | node n f => exact ⟨hle.nlt h.1, hle.flt h.2⟩

theorem TOK.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') {T : T2} (h : TOK s T) :
    TOK s' T := by
  cases T with
  | val v => exact VOK.mono hle h
  | lamTy n f =>
    obtain ⟨fr, hf⟩ := get_of_lt h.2.1
    exact ⟨hle.nlt h.1, hle.flt h.2.1, CovF.mono hwf hle h.1 hf h.2.2⟩

theorem POK.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') {p : Pend2} (h : POK s p) :
    POK s' p := by
  cases p with
  | none => trivial
  | some q => exact ⟨TOK.mono hwf hle h.1, fun x hx => (h.2 x hx).mono hle⟩

theorem absF_le' {s s' : State} (hwf : s.WF) (hle : s.Le s') {f : Nat} (h : f < s.frames.size) :
    absF s' f = absF s f := by
  obtain ⟨fr, hf⟩ := get_of_lt h
  exact absF_le hwf hle hf

theorem PT.mono {s s' : State} (hwf : s.WF) (hle : s.Le s') {T : T2} {p : Pend2} (hT : TOK s T)
    (hp : POK s p) (h : PT s T p) : PT s' T p := by
  cases T with
  | val v => cases p <;> trivial
  | lamTy n f =>
    cases p with
    | none => trivial
    | some q =>
      obtain ⟨n0, f0, σ⟩ := q
      refine ⟨h.1, ?_⟩
      rw [absF_le' hwf hle hT.2.1, absF_le' hwf hle hp.1.2.1]
      exact h.2

theorem absKey_le {s s' : State} (hwf : s.WF) (hle : s.Le s') {k : TKey} (h : KOK s k) :
    absKey s' k = absKey s k := by
  cases k with
  | val v => exact absV_le' hwf hle h.1.2
  | node n f =>
    show nodeVal _ _ = nodeVal _ _
    rw [absN_le hwf hle h.1, absF_le' hwf hle h.2]

theorem absT_le {s s' : State} (hwf : s.WF) (hle : s.Le s') {T : T2} (h : TOK s T) :
    absT s' T = absT s T := by
  cases T with
  | val v => show TVal.val _ = TVal.val _; rw [absV_le' hwf hle h.2]
  | lamTy n f =>
    show lamTyOf _ _ = lamTyOf _ _
    rw [absN_le hwf hle h.1, absF_le' hwf hle h.2.1]

theorem absSig_le {s s' : State} (hwf : s.WF) (hle : s.Le s') {σ : List (Nat × Nat)}
    (h : ∀ p ∈ σ, VOK s p.2) : absSig s' σ = absSig s σ :=
  List.map_congr_left fun p hp => by rw [absV_le' hwf hle (h p hp).2]

theorem absPend_le {s s' : State} (hwf : s.WF) (hle : s.Le s') {p : Pend2} (h : POK s p) :
    absPend s' p = absPend s p := by
  cases p with
  | none => rfl
  | some q =>
    obtain ⟨n, f, σ⟩ := q
    show some (_, _) = some (_, _)
    rw [absF_le' hwf hle h.1.2.1, absSig_le hwf hle h.2]

/-! ## Injectivity -/

/-- **Frame ids are injective.** -/
theorem absF_inj {s : State} (hwf : s.WF) (hinj : s.atoms.Inj) {f f' : Nat}
    (hf : f < s.frames.size) (hf' : f' < s.frames.size) (h : absF s f = absF s f') : f = f' := by
  obtain ⟨fr, e⟩ := get_of_lt hf
  obtain ⟨fr', e'⟩ := get_of_lt hf'
  rw [absF_of e, absF_of e'] at h
  simp only [Frame.mk.injEq] at h
  have : fr = fr' := FRec.ext'
    (hinj.inst _ _ (hwf.frames f fr e).1 (hwf.frames f' fr' e').1 h.1)
    (map_inj_on (fun x hx y hy hxy => (absV_eq_iff hwf hinj ((hwf.frames f fr e).2 x hx)
      ((hwf.frames f' fr' e').2 y hy)).mp hxy) h.2)
  subst this
  exact hwf.fnodup f f' fr e e'

theorem nodeVal_inj {e e' : Expr} {fr fr' : Frame} (h : nodeVal e fr = nodeVal e' fr') :
    e = e' ∧ fr = fr' := by
  obtain ⟨i, sl⟩ := fr
  obtain ⟨i', sl'⟩ := fr'
  cases e <;> cases e' <;> simp_all [nodeVal]

theorem vtag_nodeVal (e : Expr) (fr : Frame) :
    vtag (nodeVal e fr) = 5 ∨ vtag (nodeVal e fr) = 6 ∨ vtag (nodeVal e fr) = 9 := by
  cases e <;> simp [nodeVal, vtag]

/-- A value key is not a node key. -/
theorem absV_ne_nodeVal {s : State} (hwf : s.WF) {v : Nat} (hv : v < s.vals.size)
    (hr : ∀ r, s.vals[v]? = some r → r.isClos = false) (e : Expr) (fr : Frame) :
    absV s v ≠ nodeVal e fr := by
  intro h
  obtain ⟨r, e0⟩ := get_of_lt hv
  have ht := absRow_tag hwf (hwf.rows v r e0) (absV s)
  rw [← hwf.absV_eq e0, h] at ht
  have hc := hr r e0
  rcases vtag_nodeVal e fr with h5 | h6 | h9
  · rw [h5] at ht; cases r <;> simp [VRec.tag, VRec.isClos] at ht hc
  · rw [h6] at ht; cases r <;> simp [VRec.tag, VRec.isClos] at ht hc
  · rw [h9] at ht; cases r <;> simp [VRec.tag, VRec.isClos] at ht hc

/-- **Keys are injective**: the L1 key determines the L2 key. -/
theorem absKey_inj {s : State} (hwf : s.WF) (hinj : s.atoms.Inj) {k k' : TKey}
    (hk : KOK s k) (hk' : KOK s k') (h : absKey s k = absKey s k') : k = k' := by
  cases k with
  | val v =>
    cases k' with
    | val v' => rw [(absV_eq_iff hwf hinj hk.1.2 hk'.1.2).mp h]
    | node n f => exact absurd h (absV_ne_nodeVal hwf hk.1.2 hk.2 _ _)
  | node n f =>
    cases k' with
    | val v' => exact absurd h.symm (absV_ne_nodeVal hwf hk'.1.2 hk'.2 _ _)
    | node n' f' =>
      obtain ⟨h1, h2⟩ := nodeVal_inj h
      obtain ⟨e, he⟩ := get_of_lt hk.1
      obtain ⟨e', he'⟩ := get_of_lt hk'.1
      rw [absN_inj hwf.nodes hinj n n' e e' he he' h1, absF_inj hwf hinj hk.2 hk'.2 h2]

/-- A lookup through an injective reading of the keys. -/
theorem assoc_map_key {κ κ' ν ν' : Type} [DecidableEq κ] [DecidableEq κ'] (g : κ → κ')
    (h : ν → ν') (k : κ) : ∀ l : List (κ × ν), (∀ p ∈ l, g p.1 = g k → p.1 = k) →
      assoc (g k) (l.map fun p => (g p.1, h p.2)) = (assoc k l).map h
  | [], _ => rfl
  | (k', v) :: l, hl => by
    show assoc (g k) ((g k', h v) :: l.map fun p => (g p.1, h p.2)) = _
    rw [assoc, assoc]
    by_cases hk : k' = k
    · subst hk; simp
    · have hne : g k' ≠ g k := fun he => hk (hl _ List.mem_cons_self he)
      simp only [hk, hne, ↓reduceIte]
      exact assoc_map_key g h k l fun p hp => hl p (List.mem_cons_of_mem _ hp)

/-! ## The type memos: invariant and relation -/

def absIo (s : State) (p : TKey × Nat) : Val × Val := (absKey s p.1, absV s p.2)

def absTP (s : State) (p : T2 × Pend2) : TVal × Pend := (absT s p.1, absPend s p.2)

def absTf (s : State) (p : TKey × (T2 × Pend2)) : Val × (TVal × Pend) :=
  (absKey s p.1, absTP s p.2)

/-- The key of a verdict of `check_lam`: the λ-closure of the node over the frame, and the
reduced type. -/
def absCkK (s : State) (p : (Nat × Nat) × Nat) : Val × Val :=
  (absKey s (.node p.1.1 p.1.2), absV s p.2)

def absCk (s : State) (p : ((Nat × Nat) × Nat) × Bool) : (Val × Val) × Bool :=
  (absCkK s p.1, p.2)

/-- An entry of a pair cache as L1 reads it. -/
def absPr (s : State) (p : (Nat × Nat) × Option Nat) : (Val × Val) × Option Val :=
  ((absV s p.1.1, absV s p.1.2), p.2.map (absV s))

def absPf (s : State) (p : Nat × Bool) : Val × Bool := (absV s p.1, p.2)

def absSp (s : State) (p : Nat × Nat) : Val × Val := (absV s p.1, absV s p.2)

/-- A key of the guard memo as L1 reads it: the head constant's value, the field. -/
def absGd (s : State) (p : Nat × Nat) : Val × Nat := (absV s p.1, p.2)

/-- An entry of a pair cache holds ids of the state. -/
def PrOK (s : State) (p : (Nat × Nat) × Option Nat) : Prop :=
  VOK s p.1.1 ∧ VOK s p.1.2 ∧ ∀ T, p.2 = some T → VOK s T

theorem PrOK.mono {s s' : State} {p : (Nat × Nat) × Option Nat} (hle : s.Le s') (h : PrOK s p) :
    PrOK s' p := ⟨h.1.mono hle, h.2.1.mono hle, fun T hT => (h.2.2 T hT).mono hle⟩

theorem absPr_le {s s' : State} (hwf : s.WF) (hle : s.Le s') {p : (Nat × Nat) × Option Nat}
    (h : PrOK s p) : absPr s' p = absPr s p := by
  obtain ⟨⟨a, b⟩, A⟩ := p
  unfold absPr
  rw [absV_le' hwf hle h.1.2, absV_le' hwf hle h.2.1.2]
  cases A with
  | none => rfl
  | some T => simp only [Option.map_some]; rw [absV_le' hwf hle (h.2.2 T rfl).2]

/-- **The tables of conversion hold ids of the state**: the pair caches, the in-progress
pairs, the `is_proof` memo. -/
structure CvInv (s : State) : Prop where
  pos : ∀ p ∈ s.c.t.pos, PrOK s p
  neg : ∀ p ∈ s.c.t.neg, PrOK s p
  sip : ∀ p ∈ s.c.t.sip, VOK s p.1 ∧ VOK s p.2
  prf : ∀ p ∈ s.c.t.prf, VOK s p.1
  guard : ∀ p ∈ s.c.t.guard, VOK s p.1

/-- **The tables of conversion are L1's**, entry for entry; L1's in-progress guard is on. -/
structure CvRel (s : State) (t : St) : Prop where
  pos : t.pos = s.c.t.pos.map (absPr s)
  neg : t.neg = s.c.t.neg.map (absPr s)
  sip : t.sip = s.c.t.sip.map (absSp s)
  sipOn : t.sipOn = true
  prf : t.prf = s.c.t.prf.map (absPf s)
  guard : t.guard = s.c.t.guard.map (absGd s)

theorem CvRel.st {s : State} {t t' : St} (h : CvRel s t) (e1 : t'.pos = t.pos)
    (e2 : t'.neg = t.neg) (e3 : t'.sip = t.sip) (e4 : t'.sipOn = t.sipOn)
    (e5 : t'.prf = t.prf) (e6 : t'.guard = t.guard := by rfl) : CvRel s t' :=
  ⟨e1 ▸ h.pos, e2 ▸ h.neg, e3 ▸ h.sip, e4 ▸ h.sipOn, e5 ▸ h.prf, e6 ▸ h.guard⟩

theorem CvInv.grow {s s' : State} (h : CvInv s) (hle : s.Le s') (ht : s'.c.t = s.c.t) :
    CvInv s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ht]
  · exact fun p hp => (h.pos p hp).mono hle
  · exact fun p hp => (h.neg p hp).mono hle
  · exact fun p hp => ⟨(h.sip p hp).1.mono hle, (h.sip p hp).2.mono hle⟩
  · exact fun p hp => (h.prf p hp).mono hle
  · exact fun p hp => (h.guard p hp).mono hle

theorem CvRel.grow {s s' : State} {t : St} (hwf : s.WF) (hI : CvInv s) (h : CvRel s t)
    (hle : s.Le s') (ht : s'.c.t = s.c.t) : CvRel s' t := by
  refine ⟨?_, ?_, ?_, h.sipOn, ?_, ?_⟩ <;> rw [ht]
  · rw [h.pos]
    exact (List.map_congr_left fun p hp => absPr_le hwf hle (hI.pos p hp)).symm
  · rw [h.neg]
    exact (List.map_congr_left fun p hp => absPr_le hwf hle (hI.neg p hp)).symm
  · rw [h.sip]
    refine (List.map_congr_left fun p hp => ?_).symm
    unfold absSp
    rw [absV_le' hwf hle (hI.sip p hp).1.2, absV_le' hwf hle (hI.sip p hp).2.2]
  · rw [h.prf]
    refine (List.map_congr_left fun p hp => ?_).symm
    unfold absPf
    rw [absV_le' hwf hle (hI.prf p hp).2]
  · rw [h.guard]
    refine (List.map_congr_left fun p hp => ?_).symm
    unfold absGd
    rw [absV_le' hwf hle (hI.guard p hp).2]

/-- The ids in the type memos (and in the tables of conversion) are ids of the state. -/
structure TyInv (s : State) : Prop where
  tyio : ∀ p ∈ s.c.t.tyio, KOK s p.1 ∧ VOK s p.2
  tyf : ∀ p ∈ s.c.t.tyf, KOK s p.1 ∧ TOK s p.2.1 ∧ POK s p.2.2 ∧ PT s p.2.1 p.2.2
  chk : ∀ p ∈ s.c.t.chk, KOK s (.node p.1.1.1 p.1.1.2) ∧ VOK s p.1.2
  cv : CvInv s

/-- **The type memos are L1's**, entry for entry; so are the tables of conversion. -/
structure TyRel (s : State) (t : St) : Prop where
  tyio : t.tyio = s.c.t.tyio.map (absIo s)
  tyf : t.tyf = s.c.t.tyf.map (absTf s)
  chk : t.chk = s.c.t.chk.map (absCk s)
  cv : CvRel s t

/-- The relation reads three tables of the L1 state (and the tables of conversion). -/
theorem TyRel.st {s : State} {t t' : St} (h : TyRel s t) (e1 : t'.tyio = t.tyio)
    (e2 : t'.tyf = t.tyf) (e3 : t'.chk = t.chk)
    (e4 : t'.pos = t.pos := by rfl) (e5 : t'.neg = t.neg := by rfl)
    (e6 : t'.sip = t.sip := by rfl) (e7 : t'.sipOn = t.sipOn := by rfl)
    (e8 : t'.prf = t.prf := by rfl) (e9 : t'.guard = t.guard := by rfl) : TyRel s t' :=
  ⟨e1 ▸ h.tyio, e2 ▸ h.tyf, e3 ▸ h.chk, h.cv.st e4 e5 e6 e7 e8 e9⟩

theorem TyInv.grow {s s' : State} (hwf : s.WF) (h : TyInv s) (hle : s.Le s')
    (ht : s'.c.t = s.c.t) : TyInv s' := by
  refine ⟨?_, ?_, ?_, h.cv.grow hle ht⟩ <;> rw [ht]
  · exact fun p hp => ⟨(h.tyio p hp).1.mono hle, (h.tyio p hp).2.mono hle⟩
  · exact fun p hp => ⟨(h.tyf p hp).1.mono hle, (h.tyf p hp).2.1.mono hwf hle,
      (h.tyf p hp).2.2.1.mono hwf hle,
      (h.tyf p hp).2.2.2.mono hwf hle (h.tyf p hp).2.1 (h.tyf p hp).2.2.1⟩
  · exact fun p hp => ⟨(h.chk p hp).1.mono hle, (h.chk p hp).2.mono hle⟩

theorem TyRel.grow {s s' : State} {t : St} (hwf : s.WF) (hI : TyInv s) (h : TyRel s t)
    (hle : s.Le s') (ht : s'.c.t = s.c.t) : TyRel s' t := by
  refine ⟨?_, ?_, ?_, h.cv.grow hwf hI.cv hle ht⟩ <;> rw [ht]
  · rw [h.tyio]
    refine (List.map_congr_left fun p hp => ?_).symm
    unfold absIo
    rw [absKey_le hwf hle (hI.tyio p hp).1, absV_le' hwf hle (hI.tyio p hp).2.2]
  · rw [h.tyf]
    refine (List.map_congr_left fun p hp => ?_).symm
    unfold absTf absTP
    rw [absKey_le hwf hle (hI.tyf p hp).1, absT_le hwf hle (hI.tyf p hp).2.1,
      absPend_le hwf hle (hI.tyf p hp).2.2.1]
  · rw [h.chk]
    refine (List.map_congr_left fun p hp => ?_).symm
    unfold absCk absCkK
    rw [absKey_le hwf hle (hI.chk p hp).1, absV_le' hwf hle (hI.chk p hp).2.2]

end NM.L2

#print axioms NM.L2.absKey_inj
#print axioms NM.L2.absF_inj
