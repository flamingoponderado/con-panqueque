import ConPanqueque.NM.L2.Tab

/-!
# NM/L2/TyTab: the type memos as L2 state, against L1's table operations

`Tabs.tyio`, `Tabs.tyf`, `Tabs.chk` (`L2/Store.lean`) are L1's `tyio`, `tyf`, `chk`, entry for
entry (`TyRel`, a conjunct of `TRel`).  Here are the reads and the writes of the three tables
with their simulation rules under the trace policy, and the key of a node under a frame
(`frFor2`, `KR.node`: `tyt[(fr_for(env, n), n)]` is `tyf` at `NM.nodeKey`).

A read is a lookup by the L2 key; it is L1's lookup by the value because keys are injective
(`absKey_inj`).  A write conses the entry and is one policy point of L1.
-/

namespace NM.L2
open ConLeche

/-- The key `k` is a key of the state and denotes the L1 key `x`. -/
def KR (s : State) (k : TKey) (x : Val) : Prop := KOK s k ∧ absKey s k = x

/-- The type `T` is a type of the state and denotes `X`. -/
def TR (s : State) (T : T2) (X : TVal) : Prop := TOK s T ∧ absT s T = X

/-- The origin `p` is an origin of the state and denotes `X`. -/
def PR (s : State) (p : Pend2) (X : Pend) : Prop := POK s p ∧ absPend s p = X

/-- The frame id `f` is a frame of the state and denotes `fr`. -/
def FR (s : State) (f : Nat) (fr : Frame) : Prop := f < s.frames.size ∧ absF s f = fr

/-- The node id `n` is a node of the state and denotes `e`. -/
def NR (s : State) (n : Nat) (e : Expr) : Prop := n < s.nodes.size ∧ absN s.atoms s.nodes n = e

theorem KR.mono {s s' : State} {k : TKey} {x : Val} (hwf : s.WF) (hle : s.Le s')
    (h : KR s k x) : KR s' k x := ⟨h.1.mono hle, by rw [absKey_le hwf hle h.1]; exact h.2⟩

theorem TR.mono {s s' : State} {T : T2} {X : TVal} (hwf : s.WF) (hle : s.Le s')
    (h : TR s T X) : TR s' T X := ⟨h.1.mono hwf hle, by rw [absT_le hwf hle h.1]; exact h.2⟩

theorem PR.mono {s s' : State} {p : Pend2} {X : Pend} (hwf : s.WF) (hle : s.Le s')
    (h : PR s p X) : PR s' p X := ⟨h.1.mono hwf hle, by rw [absPend_le hwf hle h.1]; exact h.2⟩

theorem FR.mono {s s' : State} {f : Nat} {fr : Frame} (hwf : s.WF) (hle : s.Le s')
    (h : FR s f fr) : FR s' f fr := ⟨hle.flt h.1, by rw [absF_le' hwf hle h.1]; exact h.2⟩

theorem NR.mono {s s' : State} {n : Nat} {e : Expr} (hwf : s.WF) (hle : s.Le s')
    (h : NR s n e) : NR s' n e := ⟨hle.nlt h.1, by rw [absN_le hwf hle h.1]; exact h.2⟩

/-- **The key of a node under a frame trimmed for it** is L1's `nodeKey`. -/
theorem KR.node {s : State} {n f : Nat} {e : Expr} {fr : Frame} (hn : NR s n e)
    (hf : FR s f (trimFor e fr)) : KR s (.node n f) (nodeKey e fr) :=
  ⟨⟨hn.1, hf.1⟩, by show nodeVal _ _ = nodeVal _ _; rw [hn.2, hf.2]⟩

/-- A value key: the row is not a thunk or a closure. -/
theorem KR.val {s : State} {v : Nat} {x : Val} (h : VR s v x)
    (hr : ∀ r, s.vals[v]? = some r → r.isClos = false) : KR s (.val v) x := ⟨⟨h.1, hr⟩, h.2⟩

section Ops
variable {env : Env} {tr : Nat → Option Snap}

theorem frFor_atoms {s s1 : State} {fe n f : Nat} (h : frFor fe n s = .ok (f, s1)) :
    s1.atoms = s.atoms := by
  unfold frFor at h
  split at h
  · exact internF_atoms h
  · exact nomatch h

/-- **`fr_for(env, n)`** against L1's `trimFor`: no L1 step. -/
theorem sim_frFor {fe n : Nat} {e : Expr} {fr : Frame} :
    Sim env tr (fun s => NR s n e ∧ FR s fe fr) (K.lift (frFor fe n))
      (Pure.pure (trimFor e fr) : NM.M St Frame) FR := by
  refine Sim.lift fun s f s1 hI hp h => ?_
  obtain ⟨⟨hn, hne⟩, hf, hfe⟩ := hp
  obtain ⟨en, hen⟩ := get_of_lt hn
  obtain ⟨fr0, hfr0⟩ := get_of_lt hf
  obtain ⟨hle, hwf1, ⟨fr', hf'⟩, hv1, hF⟩ := frFor_spec hI.wf hen hfr0 h
  have hc := frFor_c h
  exact ⟨hle, hwf1, hI.cok.mono hI.wf hle hc, frFor_atoms h ▸ hI.inj, by rw [hc], by rw [hc],
    hI.cov.plain hI.wf hle (Plain.of_vals hv1), lt_of_get hf', by rw [hF, hne, hfe]⟩

/-! ## `tyio` -/

def getTyio2 (k : TKey) : K (Option Nat) := K.read fun s => assoc k s.c.t.tyio

def putTyio2 (k : TKey) (r : Nat) : K Unit := fun s =>
  .ok () (setT (fun t => { t with tyio := (k, r) :: t.tyio }) s) [absOrg s]

theorem sim_getTyio {k : TKey} {x : Val} :
    Sim env tr (fun s => KR s k x) (getTyio2 k) (getTyio x) OptR := by
  intro s t hI hp hT _
  refine ⟨hI, .refl _, _, t, rfl, hT, rfl, ?_, fun r hr => (hI.ty.tyio _ (assoc_mem hr)).2⟩
  rw [hT.ty.tyio, ← hp.2]
  exact assoc_map_key (absKey s) (absV s) k _ fun p hp' he =>
    absKey_inj hI.wf hI.inj (hI.ty.tyio p hp').1 hp.1 he

theorem sim_putTyio {k : TKey} {r : Nat} {x y : Val} :
    Sim env tr (fun s => KR s k x ∧ VR s r y) (putTyio2 k r)
      (putTyio (Policy.trace tr) x y) fun _ _ _ => True := by
  intro s t hI hp hT hag
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hle := (setT_spec hI.wf hI.cok fun t => { t with tyio := (k, r) :: t.tyio }).1
  have hty : TyInv (setT (fun t => { t with tyio := (k, r) :: t.tyio }) s) :=
    ⟨fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨hp.1.1.setT _, hp.2.1⟩
        · exact ⟨(hI.ty.tyio p hp').1.setT _, (hI.ty.tyio p hp').2⟩,
      fun p hp' => ⟨(hI.ty.tyf p hp').1.setT _, (hI.ty.tyf p hp').2.1.setT _,
        (hI.ty.tyf p hp').2.2.1.setT _, (hI.ty.tyf p hp').2.2.2.setT _⟩,
      fun p hp' => ⟨(hI.ty.chk p hp').1.setT _, (hI.ty.chk p hp').2⟩,
      hI.ty.cv.setT _ rfl rfl rfl rfl⟩
  refine ⟨hI.setTy _ rfl rfl rfl rfl hty, hle, (),
    { t with tyio := (x, y) :: t.tyio, clk := t.clk + 1 }, ?_,
    hT.setTy _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨?_, ?_, ?_, (hT.ty.cv.setT _ rfl rfl rfl rfl).st rfl rfl rfl rfl rfl⟩, rfl, trivial⟩
  · show Out.ok () ((Policy.trace tr).f { t with tyio := (x, y) :: t.tyio }) = _
    rw [trace_keep (st := { t with tyio := (x, y) :: t.tyio }) hag']
  · rw [absIo_setT]
    show (x, y) :: t.tyio = absIo s (k, r) :: s.c.t.tyio.map (absIo s)
    rw [hT.ty.tyio]; unfold absIo; rw [hp.1.2, hp.2.2]
  · rw [absTf_setT]; exact hT.ty.tyf
  · rw [absCk_setT]; exact hT.ty.chk

/-! ## `tyf` -/

def getTyf2 (k : TKey) : K (Option (T2 × Pend2)) := K.read fun s => assoc k s.c.t.tyf

def putTyf2 (k : TKey) (T : T2 × Pend2) : K Unit := fun s =>
  .ok () (setT (fun t => { t with tyf := (k, T) :: t.tyf }) s) [absOrg s]

/-- The relation of a read of the full type memo. -/
def OptTR (s : State) (o : Option (T2 × Pend2)) (o' : Option (TVal × Pend)) : Prop :=
  o' = o.map (absTP s) ∧ ∀ r, o = some r → TOK s r.1 ∧ POK s r.2 ∧ PT s r.1 r.2

theorem sim_getTyf {k : TKey} {x : Val} :
    Sim env tr (fun s => KR s k x) (getTyf2 k) (getTyf x) OptTR := by
  intro s t hI hp hT _
  refine ⟨hI, .refl _, _, t, rfl, hT, rfl, ?_, fun r hr => (hI.ty.tyf _ (assoc_mem hr)).2⟩
  rw [hT.ty.tyf, ← hp.2]
  exact assoc_map_key (absKey s) (absTP s) k _ fun p hp' he =>
    absKey_inj hI.wf hI.inj (hI.ty.tyf p hp').1 hp.1 he

theorem sim_putTyf {k : TKey} {T : T2 × Pend2} {x : Val} {X : TVal × Pend} :
    Sim env tr (fun s => KR s k x ∧ TR s T.1 X.1 ∧ PR s T.2 X.2 ∧ PT s T.1 T.2) (putTyf2 k T)
      (putTyf (Policy.trace tr) x X) fun _ _ _ => True := by
  intro s t hI hp hT hag
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hle := (setT_spec hI.wf hI.cok fun t => { t with tyf := (k, T) :: t.tyf }).1
  have hty : TyInv (setT (fun t => { t with tyf := (k, T) :: t.tyf }) s) :=
    ⟨fun p hp' => ⟨(hI.ty.tyio p hp').1.setT _, (hI.ty.tyio p hp').2⟩,
      fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨hp.1.1.setT _, hp.2.1.1.setT _, hp.2.2.1.1.setT _, hp.2.2.2.setT _⟩
        · exact ⟨(hI.ty.tyf p hp').1.setT _, (hI.ty.tyf p hp').2.1.setT _,
            (hI.ty.tyf p hp').2.2.1.setT _, (hI.ty.tyf p hp').2.2.2.setT _⟩,
      fun p hp' => ⟨(hI.ty.chk p hp').1.setT _, (hI.ty.chk p hp').2⟩,
      hI.ty.cv.setT _ rfl rfl rfl rfl⟩
  refine ⟨hI.setTy _ rfl rfl rfl rfl hty, hle, (),
    { t with tyf := (x, X) :: t.tyf, clk := t.clk + 1 }, ?_,
    hT.setTy _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨?_, ?_, ?_, (hT.ty.cv.setT _ rfl rfl rfl rfl).st rfl rfl rfl rfl rfl⟩, rfl, trivial⟩
  · show Out.ok () ((Policy.trace tr).f { t with tyf := (x, X) :: t.tyf }) = _
    rw [trace_keep (st := { t with tyf := (x, X) :: t.tyf }) hag']
  · rw [absIo_setT]; exact hT.ty.tyio
  · rw [absTf_setT]
    show (x, X) :: t.tyf = absTf s (k, T) :: s.c.t.tyf.map (absTf s)
    rw [hT.ty.tyf]; unfold absTf absTP; rw [hp.1.2, hp.2.1.2, hp.2.2.1.2]
  · rw [absCk_setT]; exact hT.ty.chk

/-! ## `chk` -/

def getChk2 (n f w : Nat) : K (Option Bool) := K.read fun s => assoc ((n, f), w) s.c.t.chk

def putChk2 (n f w : Nat) (r : Bool) : K Unit := fun s =>
  .ok () (setT (fun t => { t with chk := (((n, f), w), r) :: t.chk }) s) [absOrg s]

theorem sim_getChk {n f w : Nat} {L A : Val} :
    Sim env tr (fun s => KR s (.node n f) L ∧ VR s w A) (getChk2 n f w) (getChk L A)
      fun _ o o' => o' = o := by
  intro s t hI hp hT _
  refine ⟨hI, .refl _, _, t, rfl, hT, rfl, ?_⟩
  show assoc (L, A) t.chk = assoc ((n, f), w) s.c.t.chk
  rw [hT.ty.chk, ← hp.1.2, ← hp.2.2]
  have key := assoc_map_key (absCkK s) (id : Bool → Bool) ((n, f), w) s.c.t.chk
    fun p hp' he => by
      obtain ⟨⟨⟨n', f'⟩, w'⟩, b⟩ := p
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have hk := absKey_inj hI.wf hI.inj (hI.ty.chk _ hp').1 hp.1.1 h1
      have hw := (absV_eq_iff hI.wf hI.inj (hI.ty.chk _ hp').2.2 hp.2.1.2).mp h2
      cases hk
      cases hw
      rfl
  rw [show (assoc ((n, f), w) s.c.t.chk).map id = assoc ((n, f), w) s.c.t.chk from by
    cases assoc ((n, f), w) s.c.t.chk <;> rfl] at key
  exact key

theorem sim_putChk {n f w : Nat} {r : Bool} {L A : Val} :
    Sim env tr (fun s => KR s (.node n f) L ∧ VR s w A) (putChk2 n f w r)
      (putChk (Policy.trace tr) L A r) fun _ _ _ => True := by
  intro s t hI hp hT hag
  have hag' := agree_one hag
  rw [← hT.org] at hag'
  have hle := (setT_spec hI.wf hI.cok fun t => { t with chk := (((n, f), w), r) :: t.chk }).1
  have hty : TyInv (setT (fun t => { t with chk := (((n, f), w), r) :: t.chk }) s) :=
    ⟨fun p hp' => ⟨(hI.ty.tyio p hp').1.setT _, (hI.ty.tyio p hp').2⟩,
      fun p hp' => ⟨(hI.ty.tyf p hp').1.setT _, (hI.ty.tyf p hp').2.1.setT _,
        (hI.ty.tyf p hp').2.2.1.setT _, (hI.ty.tyf p hp').2.2.2.setT _⟩,
      fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨hp.1.1.setT _, hp.2.1⟩
        · exact ⟨(hI.ty.chk p hp').1.setT _, (hI.ty.chk p hp').2⟩,
      hI.ty.cv.setT _ rfl rfl rfl rfl⟩
  refine ⟨hI.setTy _ rfl rfl rfl rfl hty, hle, (),
    { t with chk := ((L, A), r) :: t.chk, clk := t.clk + 1 }, ?_,
    hT.setTy _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨?_, ?_, ?_, (hT.ty.cv.setT _ rfl rfl rfl rfl).st rfl rfl rfl rfl rfl⟩, rfl, trivial⟩
  · show Out.ok () ((Policy.trace tr).f { t with chk := ((L, A), r) :: t.chk }) = _
    rw [trace_keep (st := { t with chk := ((L, A), r) :: t.chk }) hag']
  · rw [absIo_setT]; exact hT.ty.tyio
  · rw [absTf_setT]; exact hT.ty.tyf
  · rw [absCk_setT]
    show ((L, A), r) :: t.chk = absCk s (((n, f), w), r) :: s.c.t.chk.map (absCk s)
    rw [hT.ty.chk]; unfold absCk absCkK; rw [hp.1.2, hp.2.2]

end Ops

end NM.L2

#print axioms NM.L2.sim_frFor
#print axioms NM.L2.sim_getTyf
#print axioms NM.L2.sim_putTyf
#print axioms NM.L2.sim_getChk
#print axioms NM.L2.sim_putChk
#print axioms NM.L2.sim_putTyio
