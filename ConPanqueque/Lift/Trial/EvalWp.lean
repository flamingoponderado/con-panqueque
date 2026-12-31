import ConPanqueque.Lift.Trial.EvalLeaf

/-!
# Trial: the operations of the evaluator on its memory

`Res`: the outcome of a step: a result of the model with the memory of its state.  Rules for `intern`, `fr_for`, the
level services and calls with a clock bound.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (VRec FRec FCell AtomOps Atoms lcPut lcGet cvPut evPut internV frLookup)

variable {σ : Type}

/-- **A call** that keeps the clock bound: the callee runs with strictly less. -/
theorem wp_callC {α : Type} {m : PM σ W} {k : W → PM σ α} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ}
    {Q' : W → St σ → Prop} {N : Nat} (hN : s.clock ≤ N) (h : s.dec.clock < N → wp m Q' X s.dec)
    (hk : ∀ w s', s'.clock ≤ N → Q' w s' → wp (k w) Q X s') : wp (PM.call m k PM.throw) Q X s := by
  by_cases h0 : s.clock = 0
  · unfold wp; simp only [PM.call, ite_eq_left h0]; trivial
  have hd : s.dec.clock = s.clock - 1 := rfl
  exact wp_call (Sat.mono (h (by omega)) (Nat.le_refl _) (fun w s' hc hq => hk w s' (by omega) hq)
    fun _ _ _ _ x => wp_throw x)

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} (L : LvlSvc σ C ops X) (cells : Array FCell)
  (nn : Nat) (ty : Gh) (b : W)

/-- The outcome of a step from `(m, φ)` at the model state `fs`. -/
def Res (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : NM.L2.State) (P : Nat → NM.L2.State → IdMap → Prop) (s' : St σ) : Prop :=
  SameF φ s'.ffi ∧ ∃ v fs' I', P v fs' I' ∧ IdExt I I' fs ∧ fs'.nodes = fs.nodes ∧ Grow fs fs' ∧
    EvM L cells nn ty b s'.mem s'.ffi I' fs' ∧ EvO C L.A b m s'.mem

/-- What a step starts from. -/
structure Pre (s : St σ) (I : IdMap) (fs : NM.L2.State) : Prop where
  evm : EvM L cells nn ty b s.mem s.ffi I fs
  evc : EvC L I nn
  top : TopOK b
  wf : fs.WF
  cok : fs.COK
end

theorem EvC.ext {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {I I' : IdMap} {nn : Nat}
    {fs : NM.L2.State} (h : EvC L I nn) (hx : IdExt I I' fs) : EvC L I' nn :=
  ⟨h.hX, h.dom, fun i n a1 a2 => by rw [hx.N]; exact h.slot i n a1 a2⟩

theorem IdExt.trans {I I' I'' : IdMap} {fs fs' : NM.L2.State} (h : IdExt I I' fs) (h' : IdExt I' I'' fs') (hg : Grow fs fs') :
    IdExt I I'' fs := by
  refine ⟨fun v hv => (h'.V v (Nat.lt_of_lt_of_le hv hg.vals)).trans (h.V v hv), fun f hf => ?_, h'.N.trans h.N, fun n f h0 => (h'.T n f (by rw [h.T n f h0]; exact h0)).trans (h.T n f h0)⟩
  have := hg.frames f fs.frames[f] (Array.getElem?_eq_getElem hf)
  exact (h'.F f (Array.getElem?_eq_some_iff.mp this).1).trans (h.F f hf)

theorem Grow.trans {a b c : NM.L2.State} (h : Grow a b) (h' : Grow b c) : Grow a c :=
  ⟨fun f fr q => h'.frames f fr (h.frames f fr q), Nat.le_trans h.vals h'.vals⟩
theorem Grow.refl (a : NM.L2.State) : Grow a a := ⟨fun _ _ q => q, Nat.le_refl _⟩

theorem Grow.of_eq {a b : NM.L2.State} (hv : b.vals = a.vals) (hf : b.frames = a.frames) : Grow a b :=
  ⟨fun _ _ q => by rw [hf]; exact q, by rw [hv]; exact Nat.le_refl _⟩

theorem internV_all {r : VRec} {fs fs' : NM.L2.State} {v : Nat} (h : internV r fs = .ok (v, fs')) :
    fs'.nodes = fs.nodes ∧ fs'.atoms = fs.atoms := by
  refine ⟨?_, NM.L2.internV_atoms h⟩
  unfold internV at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · exact nomatch h

theorem internV_get {r : VRec} {fs fs' : NM.L2.State} {v : Nat} (h : internV r fs = .ok (v, fs')) :
    fs'.vals[v]? = some r := by
  unfold internV at h
  split at h
  · rename_i i hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨j, hj, hg⟩ := NM.L2.findIx_some hi
    rw [Array.getElem?_toList] at hg
    obtain rfl : i = j := by omega
    exact hg
  · split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h); simp
    · exact nomatch h

theorem internF_all {r : FRec} {fs fs' : NM.L2.State} {v : Nat} (h : NM.L2.internF r fs = .ok (v, fs')) :
    fs'.nodes = fs.nodes ∧ fs'.atoms = fs.atoms := by
  refine ⟨?_, NM.L2.internF_atoms h⟩
  unfold NM.L2.internF at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
    · exact nomatch h

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {cells : Array FCell}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The memory after a step, from the parts. -/
theorem Res.imp {m : W → W} {φ : HolFfiState σ} {P P' : Nat → NM.L2.State → IdMap → Prop} {s' : St σ}
    (h : Res L cells nn ty b m φ I fs P s') (hP : ∀ v fs' I', P v fs' I' → P' v fs' I') : Res L cells nn ty b m φ I fs P' s' := by
  obtain ⟨h1, v, fs', I', h2, h3⟩ := h
  exact ⟨h1, v, fs', I', hP _ _ _ h2, h3⟩

/-- A step after a step. -/
theorem Res.after {m : W → W} {φ : HolFfiState σ} {s1 s' : St σ} {I1 : IdMap} {fs1 : NM.L2.State}
    {P : Nat → NM.L2.State → IdMap → Prop} (hφ : SameF φ s1.ffi) (hx : IdExt I I1 fs) (hno : fs1.nodes = fs.nodes) (hg : Grow fs fs1)
    (ho : EvO C L.A b m s1.mem) (h : Res L cells nn ty b s1.mem s1.ffi I1 fs1 P s') : Res L cells nn ty b m φ I fs P s' := by
  obtain ⟨h1, v, fs', I', h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨hφ.trans h1, v, fs', I', h2, hx.trans h3 hg, h4.trans hno, hg.trans h5, h6, ho.trans h7⟩

/-- **`intern`.** -/
theorem EvM.intern (h : EvM L cells nn ty b s.mem s.ffi I fs) (hC : EvC L I nn) (hb : TopOK b) {r : VRec} {tag a c k vd : W}
    (hr : Rng fs.vals.size fs.frames.size nn r) (hk : toKey I r = .row tag a c k) (hvd : VdIs C s.mem tag a c vd)
    (hl : ∀ l ty, r = .var l ty → l < fs.vals.size := by exact fun _ _ q => nomatch q) :
    wp (Nm.l_intern C tag a c k) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun v fs' I' => internV r fs = .ok (v, fs') ∧ x = I'.V v ∧ fs'.vals[v]? = some r) s') X s := by
  obtain ⟨S, F, hM⟩ := h.mach
  refine (intern_mach (fun s => hC.hX 11 s) hM hr hk hvd h.hint.hint hl).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, v, fs', I', S', e2, e3, e4, e5, e6, e7⟩
  obtain ⟨n1, n2⟩ := internV_all e2
  obtain ⟨g1, g2⟩ := internV_st e2
  have n3 := NM.L2.internV_c e2
  have hg : Grow fs fs' := ⟨fun f fr q => by rw [g1]; exact q, g2⟩
  have hCS : ∀ a, AreaC a → ¬ AreaS a := fun a ha q => by
    have := q.cases; unfold AreaC at ha; omega
  obtain ⟨q1, q2⟩ := h.step hb ⟨S', F, e6⟩ e4 hg n1 n2 (by rw [n3]) (by rw [n3]) (h.frc.frame e4 hg fun a ha => e7 a (hCS a ha))
    e1 fun a ha _ => e7 a ha
  exact ⟨e1, v, fs', I', ⟨e2, e3, internV_get e2⟩, e4, n1, hg, q1, q2⟩

/-- **`fr_for`.** -/
theorem EvM.frFor (h : EvM L cells nn ty b s.mem s.ffi I fs) (hC : EvC L I nn) (hb : TopOK b) {f : Nat} {fr : FRec}
    (hf : fs.frames[f]? = some fr) {n : Nat} {e : NM.L2.NEnt} (hn : fs.nodes[n]? = some e) :
    wp (Nm.l_fr_for C (I.F f) (I.N n)) (fun x s' => Res L cells nn ty b s.mem s.ffi I fs
      (fun f' fs' I' => NM.L2.frFor f n fs = .ok (f', fs') ∧ x = I'.F f' ∧ f' < fs'.frames.size) s') X s := by
  obtain ⟨S, F, hM⟩ := h.mach
  refine (fr_for_wp (fun s => hC.hX 11 s) hM h.far h.frc h.hint.hint (fun a a1 a2 => hC.dom a a1 (.inl a2)) h.nod hf hn).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, f', fs', I', F', e2, e3, e4, e5, e6, e7, e8⟩
  have e2' : NM.L2.internF ⟨if e.lp then fr.inst else 0, NM.L2.trimGoI e.mask 0 fr.slots⟩ fs = .ok (f', fs') := by
    have := e2; unfold NM.L2.frFor at this; simpa only [hn, hf] using this
  obtain ⟨n1, n2⟩ := internF_all e2'
  obtain ⟨g1, g2⟩ := internF_grow e2'
  have n3 := NM.L2.internF_c e2'
  obtain ⟨q1, q2⟩ := h.step hb ⟨S, F', e6⟩ e4 g1 n1 n2 (by rw [n3]) (by rw [n3]) e7 e1 e8
  exact ⟨e1, f', fs', I', ⟨e2, e3, (Array.getElem?_eq_some_iff.mp g2).1⟩, e4, n1, g1, q1, q2⟩

/-- The memory after a call of a level service. -/
theorem EvM.lvlStep {m m' : W → W} {φ φ' : HolFfiState σ} {a' : Atoms} (h : EvM L cells nn ty b m φ I fs) (hφ : SameF φ φ')
    (hr : L.Rep m' a') (hg : m' GSS = b) (hk : Keep C b m m')
    (ho : ∀ a, ¬ L.A a → ¬ AreaT a → a ≠ GSS → m' a = m a) :
    EvM L cells nn ty b m' φ' I { fs with atoms := a' } ∧ EvO C L.A b m m' := by
  obtain ⟨S, F, hM⟩ := h.mach
  have o : ∀ a, (AreaS a ∨ AreaC a ∨ AreaN a ∨ AreaFC a ∨ AreaL a ∨ AreaK a ∨ a = GEP) → m' a = m a := fun a ha => by
    refine ho a (fun q => L.sep a q ?_) (fun q => q.not ?_) fun q => ?_
    · rcases ha with q | q | q | q | q | q | q <;> simp [q]
    · rcases ha with q | q | q | q | q | q | q <;> simp [q]
    · subst q
      have e1 := GSS_nat; have e2 := GEP_nat
      unfold AreaC AreaN AreaFC AreaL AreaK at ha
      rcases ha with q | q | q | q | q | q | q
      · have := q.cases; omega
      all_goals first | omega | (rw [q] at e1; omega)
  refine ⟨⟨⟨S, F, (hM.own_same fun a ha => o a (ha.elim .inl fun q => by simp [q])).cong rfl rfl rfl rfl⟩,
    h.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => o a (by simp [ha]),
    h.frc.frame (IdExt.refl _ _) (Grow.of_eq rfl rfl) fun a ha => o a (by simp [ha]),
    h.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun a ha => o a (by simp [ha]),
    h.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by simp [ha]),
    h.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a (by rcases ha with ha | ha <;> simp [ha]), hr, hg,
    h.hint.same hφ⟩, ⟨fun a ha => ho a (fun q => ha (by simp [AreaE, q])) (fun q => ha (by simp [AreaE, q]))
      fun q => ha (by simp [AreaE, q]), hk⟩⟩

/-- The instance a leaf is read at. -/
theorem EvM.inst (h : EvM L cells nn ty b s.mem s.ffi I fs) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) :
    ld32 C s.mem (I.F f <<< (3 : Nat)) = some (nw fr.inst) ∧ fr.inst < 2 ^ 32 ∧
      ∃ vd, ld32 C s.mem (I.F f <<< (3 : Nat) + 4) = some vd := by
  obtain ⟨S, F, hM⟩ := h.mach
  obtain ⟨w, hw, hrow⟩ := hM.row hf
  obtain ⟨-, i1, i2, i3⟩ := hM.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  have r0 : (rowF (I.F f)).toNat = 8 * (I.F f).toNat := rowF_toNat (by omega)
  have r4 : (rowF (I.F f) + 4).toNat = 8 * (I.F f).toNat + 4 := by rw [← r0]; exact addK _ 4 (by omega)
  have q0 := align8_toNat (rowF (I.F f)); have q4 := align8_toNat (rowF (I.F f) + 4)
  have hi := hrow.inst
  have ea : align8 (rowF (I.F f) + 4) = align8 (rowF (I.F f)) := BitVec.eq_of_toNat_eq (by omega)
  refine ⟨?_, (hM.st.ff.ok f fr hf).inst, ?_⟩
  · rw [← hw.1]; exact hi
  · show ∃ vd, ld32 C s.mem (rowF (I.F f) + 4) = some vd
    rw [ld32_eq C _ (by omega)] at hi
    rw [ld32_eq C _ (by omega), ea]
    by_cases hd : C.dom (align8 (rowF (I.F f))) = true
    · rw [ite_eq_left hd]; exact ⟨_, rfl⟩
    · rw [ite_eq_right hd] at hi; exact nomatch hi

/-- The row of a value is in the domain. -/
theorem Mach.vrow {m : W → W} {S : ValSt} {F : FrSt} (h : Mach C m I S F cells nn fs ty) {v : Nat} (h0 : 0 < v) (hv : v < fs.vals.size) :
    (rowV (I.V v)).toNat = 32 * (I.V v).toNat ∧ ∃ vd, ld32 C m (I.V v <<< (5 : Nat) + 12) = some vd := by
  have v1 := h.st.vf.ids.V_lo v h0 hv
  have v2 := h.st.vf.ids.V_hi v h0 hv
  have q0 := rowV_toNat v2
  have q12 : (rowV (I.V v) + 12).toNat = 32 * (I.V v).toNat + 12 := by rw [← q0]; exact addK _ 12 (by omega)
  have q8 := align8_toNat (rowV (I.V v) + 12)
  refine ⟨q0, ?_⟩
  show ∃ vd, ld32 C m (rowV (I.V v) + 12) = some vd
  rw [ld32_eq C _ (by omega), ite_eq_left (h.st.val.dom.lo _ (by omega) (by omega) (by omega))]; exact ⟨_, rfl⟩

/-- The tag of a value's row tells a closure or a thunk. -/
theorem Mach.vtag {m : W → W} {S : ValSt} {F : FrSt} (h : Mach C m I S F cells nn fs ty) {v : Nat} (h0 : 0 < v) {r : VRec}
    (hv : fs.vals[v]? = some r) :
    ∃ t, ld8 C m (I.V v <<< (5 : Nat) + 20) = some t ∧ ((t = 8 ∨ t = 13) ↔ r.isLamOrThunk = true) := by
  have hl := (Array.getElem?_eq_some_iff.mp hv).1
  have v1 := h.st.vf.ids.V_lo v h0 hl
  have hrow := h.st.val.rows (I.V v) (by omega) (h.st.vf.lt v h0 hl)
  rw [h.st.vf.row v r h0 hv] at hrow
  have hr := h.st.vf.rng v r h0 hv
  cases r with
  | app hd as =>
    obtain ⟨p, -, -, -, -, a5, -⟩ := hrow
    exact ⟨11, a5, by simp [NM.L2.VRec.isLamOrThunk]⟩
  | lit k x =>
    obtain ⟨-, -, a3, -⟩ := hrow
    refine ⟨nw k, a3, ?_⟩
    rcases ktag_lit hr.1 hr.2.1 with e | e | e | e <;> rw [e] <;> simp [NM.L2.VRec.isLamOrThunk]
  | none => exact hr.elim
  | _ => obtain ⟨-, -, a3, -⟩ := hrow; exact ⟨_, a3, by simp [NM.L2.VRec.isLamOrThunk]⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EvM.lvlStep
#print axioms ConPanqueque.Lift.Stores.Mach.vtag
