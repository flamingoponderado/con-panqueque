import ConPanqueque.Lift.Trial.Force

/-!
# Trial: one step of weak-head reduction (`core_step`)

A thunk is forced (an application) or opened (a `let`); a spine is applied again when its head is a closure, a thunk or a projection that
reduces; a projection reduces its subject.  Three parts are contracts here: `iota`, `reduce_proj_core` and the kind byte of a constant.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD applyAll2 whnfCore2 whnf2 setT mkApp2 frMake Sub)

variable {σ : Type}

theorem Fd_reapply {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [114, 101, 97, 112, 112, 108, 121]) [a0, a1] = Nm.l_reapply C a0 a1 := by
  unfold Fd; rw [Nm.F_reapply h]; rfl

theorem Fd_iota {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) :
    Fd (σ := σ) C Nm.prog (nm [105, 111, 116, 97]) [a0] = Nm.l_iota C a0 := by
  unfold Fd; rw [Nm.F_iota h]; rfl

/-! ### The model's side -/

section
variable {ops : AtomOps} {Sb : Nat → Sub} {Sx : Nat → NM.L2.Steps} {fs fs1 fs2 fs3 : NM.L2.State} {v r : Nat}

theorem runs_snap (fs : NM.L2.State) : Runs (fun _ => NM.L2.K.snap) fs () fs := (Runs.mk0 (0) _ (fun _ _ _ _ => rfl))

theorem bind_assoc' {α β γ : Type} (x : K α) (f : α → K β) (g : β → K γ) (s : NM.L2.State) :
    NM.L2.K.bind (NM.L2.K.bind x f) g s = NM.L2.K.bind x (fun a => NM.L2.K.bind (f a) g) s := by
  unfold NM.L2.K.bind
  funext l
  cases x s l with
  | ok a s1 g1 =>
    dsimp only
    cases f a s1 (l.drop (NM.L2.mcount g1)) with
    | ok a2 s2 g2 =>
      dsimp only
      rw [List.drop_drop, NM.L2.mcount_append]
      cases g a2 s2 (l.drop (NM.L2.mcount g1 + NM.L2.mcount g2)) <;> simp only [List.append_assoc]
    | _ => rfl
  | _ => rfl

/-- Steps can be grouped either way. -/
theorem Runs.assoc {α β γ : Type} {k : Nat × Nat → K α} {g : Nat × Nat → α → K β} {j : Nat × Nat → β → K γ} {c : γ}
    (h : Runs (fun i => (k i >>= g i) >>= j i) fs c fs1) : Runs (fun i => k i >>= fun a => g i a >>= j i) fs c fs1 := by
  refine h.eq fun i => ?_
  rw [bind_at, bind_at]
  exact (bind_assoc' (k i) (g i) (j i) fs).symm

theorem runs_some {k : Nat × Nat → K Nat} (h : Runs k fs r fs1) : Runs (fun i => k i >>= fun r => (Pure.pure (some r) : K (Option Nat))) fs (some r) fs1 :=
  h.bind (g := fun _ r => (Pure.pure (some r) : K (Option Nat))) (Runs.pure _ _)

/-- `core_step` of the model reads the row first. -/
theorem runs_core (hSx : ∀ k, (Sx k).core = NM.L2.core2 ops (Sb k) k) {o : Option Nat}
    (h : Runs (fun i => (fun r => match r with
      | VRec.thunk n f => NM.L2.K.read (fun s => NM.L2.nodeRow s n) >>= fun nr => match nr with
        | some (.letE _ _ _) => NM.L2.K.hook (NM.L2.zeta2 ops i.1 v) >>= fun z => pure (some z)
        | some (.app _ _ _) => NM.L2.K.hook (NM.L2.evalHA ops true i.1 n f) >>= fun p => applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)
        | _ => NM.L2.K.fail .internal
      | .proj sn j subj => NM.L2.K.snap >>= fun _ => whnfCore2 ops (Sx i.1) i.2 true subj >>= fun c => NM.L2.proj2 (Sb i.1) sn j c
      | .app h args => NM.L2.K.snap >>= fun _ => NM.L2.K.read (fun s => (rowD s h, s.ct)) >>= fun q => match q.1 with
        | .lam _ _ => applyAll2 ops (Sx i.1) i.2 h args >>= fun r => pure (some r)
        | .thunk _ _ => applyAll2 ops (Sx i.1) i.2 h args >>= fun r => pure (some r)
        | .const c ls => if (q.2 c).kind = 6 then
            (Sb i.1).iota (whnfCore2 ops (Sx i.1) i.2 true) (whnf2 ops (Sx i.1) i.2) c ls args >>= fun o => match o with
              | none => pure none
              | some p => applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)
            else pure none
        | .proj _ _ _ => whnfCore2 ops (Sx i.1) i.2 true h >>= fun hp => if hp = h then pure none else applyAll2 ops (Sx i.1) i.2 hp args >>= fun r => pure (some r)
        | _ => pure none
      | _ => NM.L2.K.fail .internal : VRec → K (Option Nat)) (rowD fs v)) fs o fs1) : Runs (coreR ops Sx v) fs o fs1 :=
  Runs.eq (Runs.bind (g := fun i r => _) (Runs.read (fun s => rowD s v) fs) h) fun i => by
    unfold coreR; rw [hSx]; rfl

/-- The head of a spine, after the policy point. -/
theorem runs_core_app (hSx : ∀ k, (Sx k).core = NM.L2.core2 ops (Sb k) k) {hd : Nat} {as : List Nat} (hr : fs.vals[v]? = some (.app hd as)) {o : Option Nat}
    (h : Runs (fun i => (fun q => match q.1 with
        | .lam _ _ => applyAll2 ops (Sx i.1) i.2 hd as >>= fun r => pure (some r)
        | .thunk _ _ => applyAll2 ops (Sx i.1) i.2 hd as >>= fun r => pure (some r)
        | .const c ls => if (q.2 c).kind = 6 then
            (Sb i.1).iota (whnfCore2 ops (Sx i.1) i.2 true) (whnf2 ops (Sx i.1) i.2) c ls as >>= fun o => match o with
              | none => pure none
              | some p => applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)
            else pure none
        | .proj _ _ _ => whnfCore2 ops (Sx i.1) i.2 true hd >>= fun hp => if hp = hd then pure none else applyAll2 ops (Sx i.1) i.2 hp as >>= fun r => pure (some r)
        | _ => pure none : VRec × NM.L2.CTab → K (Option Nat)) (rowD fs hd, fs.ct)) fs o fs1) : Runs (coreR ops Sx v) fs o fs1 := by
  refine runs_core hSx ?_
  rw [NM.L2.rowD_of hr]
  exact (runs_snap fs).bind (g := fun i _ => _) ((Runs.read (fun s => (rowD s hd, s.ct)) fs).bind (g := fun i q => _) h)

/-- ζ of the model. -/
theorem zeta_of {n f ty x bn xv g : Nat} {e : NEnt} (hr : fs.vals[v]? = some (.thunk n f)) (hn : fs.nodes[n]? = some e) (he : e.row = .letE ty x bn)
    (h1 : Evals ops true x f fs xv fs1) (h2 : frMake f bn [xv] fs1 = .ok (g, fs2)) (h3 : Evals ops true bn g fs2 r fs3) :
    ∃ K0, ∀ k, K0 ≤ k → NM.L2.zeta2 ops k v fs = .ok (r, fs3) := by
  obtain ⟨K1, h1⟩ := h1
  obtain ⟨K2, h3⟩ := h3
  refine ⟨max K1 K2, fun k hk => ?_⟩
  unfold NM.L2.zeta2
  simp only [hr, hn, he]
  exact NM.L2.ebind_ok.mpr ⟨_, h1 k (by omega), NM.L2.ebind_ok.mpr ⟨_, h2, h3 k (by omega)⟩⟩
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps} {Sb : Nat → Sub}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-! ### Reading rows -/

theorem EPre.vtag (h : EPre L T nn ty b s I fs) {v : Nat} (h0 : 0 < v) {r : VRec} (hv : fs.vals[v]? = some r) :
    ld8 C s.mem (I.V v <<< (5 : Nat) + 20) = some (tagW r) ∧ Rng fs.vals.size fs.frames.size nn r := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  exact hM.vtagW h0 hv

/-- The words of a row that is not a spine. -/
theorem EPre.vrow (h : EPre L T nn ty b s I fs) {v : Nat} (h0 : 0 < v) {r : VRec} (hv : fs.vals[v]? = some r) {t a a' k : W}
    (e : toKey I r = .row t a a' k) : ld32 C s.mem (I.V v <<< (5 : Nat)) = some a ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some a' ∧
      (t = 12 → ld32 C s.mem (I.V v <<< (5 : Nat) + 8) = some k) := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  have hl := (Array.getElem?_eq_some_iff.mp hv).1
  have v1 := hM.st.vf.ids.V_lo v h0 hl
  have hrow := hM.st.val.rows (I.V v) (by omega) (hM.st.vf.lt v h0 hl)
  rw [hM.st.vf.row v _ h0 hv, e] at hrow
  obtain ⟨⟨-, -, la, lb, -, -⟩, a2, -, a4⟩ := hrow
  have v2 := hM.st.vf.ids.V_hi v h0 hl
  have r0 := rowV_toNat (i := I.V v) (by omega)
  have r4 : (rowV (I.V v) + 4).toNat = 32 * (I.V v).toNat + 4 := by rw [← r0]; exact addK _ 4 (by omega)
  have hd := hM.st.val.dom.lo (rowV (I.V v)) (by omega) (by omega) (by omega)
  have b4 : align8 (rowV (I.V v) + 4) = rowV (I.V v) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have b0 : align8 (rowV (I.V v)) = rowV (I.V v) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  rw [ld64, ite_eq_left hd] at a2
  refine ⟨?_, ?_, a4⟩
  · show ld32 C s.mem (rowV (I.V v)) = _
    rw [ld32_eq C _ (by omega), b0, ite_eq_left hd, ite_eq_left (by omega), Option.some.inj a2, lo32_join la lb]
  · show ld32 C s.mem (rowV (I.V v) + 4) = _
    rw [ld32_eq C _ (by omega), b4, ite_eq_left hd, ite_eq_right (by omega), Option.some.inj a2, hi32_join la lb]

/-- The head of a spine. -/
theorem EPre.vhead (h : EPre L T nn ty b s I fs) {v : Nat} (h0 : 0 < v) {hd : Nat} {as : List Nat} (hv : fs.vals[v]? = some (.app hd as)) :
    ld32 C s.mem (I.V v <<< (5 : Nat) + 8) = some (I.V hd) := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  have hl := (Array.getElem?_eq_some_iff.mp hv).1
  have v1 := hM.st.vf.ids.V_lo v h0 hl
  have hrow := hM.st.val.rows (I.V v) (by omega) (hM.st.vf.lt v h0 hl)
  rw [hM.st.vf.row v _ h0 hv] at hrow
  obtain ⟨p, -, -, -, -, -, a6, -⟩ := hrow
  exact a6

theorem EPre.nrow (h : EPre L T nn ty b s I fs) {n : Nat} {e : NEnt} (hn : fs.nodes[n]? = some e) : NRow C s.mem I nn (I.N n) e.row := by
  obtain ⟨cells, hp, -⟩ := h.far
  exact (hp.evm.nod.row n e hn).row

theorem EPre.V_inj (h : EPre L T nn ty b s I fs) {x y : Nat} (hx : VOK fs x) (hy : VOK fs y) (e : I.V x = I.V y) : x = y := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  exact hM.st.vf.ids.V_inj hx.1 hx.2 hy.1 hy.2 e

/-! ### The parts that are contracts -/

/-- The last argument of a spine. -/
theorem EPre.vlast (h : EPre L T nn ty b s I fs) {v : Nat} (h0 : 0 < v) {hd x : Nat} {as : List Nat} (hv : fs.vals[v]? = some (.app hd as)) (hx : as.getLast? = some x) :
    ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (I.V x) := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  have hl := (Array.getElem?_eq_some_iff.mp hv).1
  have v1 := hM.st.vf.ids.V_lo v h0 hl
  have hrow := hM.st.val.rows (I.V v) (by omega) (hM.st.vf.lt v h0 hl)
  rw [hM.st.vf.row v _ h0 hv] at hrow
  obtain ⟨p, -, -, -, -, -, -, -, -, -, a7⟩ := hrow
  exact a7 _ (by rw [List.getLast?_map, hx]; rfl)

/-- The kind byte of a constant that a value names. -/
def KindRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v c ls : Nat), EPre L T nn ty b s I fs → fs.vals[v]? = some (.const c ls) →
    ∃ w, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat)) = some (nw (fs.ct c).kind) ∧
      (fs.ct c).kind < 256

/-- What a step that may not exist gives. -/
def OptRes (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State)
    (k : Nat × Nat → K (Option Nat)) (x : W) (s' : St σ) : Prop :=
  ERes L T nn ty b s.mem s.ffi I fs (fun o fs' I' => Runs k fs o fs' ∧ (∀ r, o = some r → VOK fs' r) ∧ x = optW I'.V o) s'

/-- `iota` at a recursor application. -/
def IotaAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (Sb : Nat → Sub) (nn : Nat) (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v hd c ls : Nat) (as : List Nat), s.clock < N → EPre L T nn ty b s I fs →
    VOK fs v → fs.vals[v]? = some (.app hd as) → fs.vals[hd]? = some (.const c ls) → (fs.ct c).kind = 6 →
    wp (Nm.l_iota C (I.V v)) (OptRes L T nn ty b s I fs fun i =>
      (Sb i.1).iota (whnfCore2 ops (Sx i.1) i.2 true) (whnf2 ops (Sx i.1) i.2) c ls as >>= fun o => match o with
        | none => pure none
        | some p => applyAll2 ops (Sx i.1) i.2 p.1 p.2 >>= fun r => pure (some r)) X s

/-- `reduce_proj_core` at a reduced subject. -/
def ProjAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sb : Nat → Sub) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (sn j c : Nat), EPre L T nn ty b s I fs → VOK fs c → sn < 2 ^ 27 → j < 2 ^ 32 →
    wp (Nm.l_reduce_proj_core C (nw sn) (nw j) (I.V c)) (OptRes L T nn ty b s I fs fun i => NM.L2.proj2 (Sb i.1) sn j c) X s

/-! ### The step -/

/-- `evalw` for the engine. -/
theorem evalw_eng (hops : ops.OK) (hV : EnvN L) (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {n f : Nat} {fr : FRec} (hn : n < nn) (hf : fs.frames[f]? = some fr) :
    wp (Nm.l_evalw C (I.N n) (I.F f)) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => (Evals ops true n f fs v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  refine (hE true cells ty _ s I fs b n f fr (Nat.lt_succ_self _) hp hn hf).imp ?_ fun _ _ _ x => x
  intro y s' hr
  refine (Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_
  · rintro v fs' I' ⟨⟨K, q1⟩, -⟩
    obtain ⟨c1, c2, c3, -, -, -, c7⟩ := NM.L2.eval_sim hops hp.wf hp.cok hf (q1 K (Nat.le_refl _))
    exact ⟨c1, c2, c3, c7.t⟩
  · rintro v fs' I' ⟨q1, q2⟩
    obtain ⟨-, -, -, c4, c5, -⟩ := q1.facts hops hp.wf hp.cok hf
    exact ⟨⟨q1, c4, c5⟩, q2⟩

set_option maxHeartbeats 2000000 in
/-- **`core_step`** is the model's. -/
theorem core_step_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 ops (Sb k) k) (hKd : KindRd L T nn) (hPj : ProjAt L T Sb nn) {N : Nat} (hW : WhAt L T Sx nn N)
    (hI : IotaAt L T Sx Sb nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {v : Nat} (hv : RedV fs v) :
    wp (Nm.l_core_step C (I.V v)) (OptRes L T nn ty b s I fs (coreR ops Sx v)) X s := by
  obtain ⟨⟨v0, v1⟩, vk⟩ := hv
  have hr : fs.vals[v]? = some (fs.vals[v]'v1) := Array.getElem?_eq_getElem v1
  rw [NM.L2.rowD_of hr] at vk
  generalize fs.vals[v]'v1 = rr at hr vk
  obtain ⟨ht, hrng⟩ := h.vtag v0 hr
  have hrok := h.wf.rows v _ hr
  have hNd : s.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hN
  dsimp only [Nm.l_core_step, Nm.s_core_step]
  refine wp_ev (a := tagW rr) (by exact ht) (wp_retS ?_)
  cases rr with
  | thunk n f =>
    obtain ⟨⟨e, hn, hAL⟩, fr, hf, -⟩ := hrok
    obtain ⟨r1, r2, -⟩ := h.vrow v0 hr rfl
    have hnr := h.nrow hn
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd rfl q) fun _ _ q => q.elim
    refine wp_ev (a := I.N n) (by exact r1) (wp_ev (a := I.F f) (by exact r2) ?_)
    cases he : e.row with
    | app a x hh =>
      rw [he] at hnr
      refine wp_ev (a := 4) (by exact hnr.1) (wp_ite (fun _ => wp_popS ?_) fun q => absurd rfl q)
      rw [Fd_force_appw hctx]
      refine wp_call ((force_appw_eng (s := s.dec) hctx hops hV hE hW hNd h.dec hf hn he).imp ?_ fun _ _ _ x => wp_throw x)
      rintro y s' ⟨r, fs', I', ty', ⟨q1, q2, q3⟩, q4⟩
      refine wp_pure ⟨some r, fs', I', ty', ⟨runs_core hSx ?_, fun _ e => Option.some.inj e ▸ q2, q3⟩, q4⟩
      rw [NM.L2.rowD_of hr]
      refine Runs.bind (g := fun i nr => _) (Runs.read (fun s => NM.L2.nodeRow s n) fs) ?_
      have : NM.L2.nodeRow fs n = some (.app a x hh) := by unfold NM.L2.nodeRow; rw [hn, Option.map_some, he]
      rw [this]
      exact (runs_some q1).assoc
    | letE tn x bn =>
      rw [he] at hnr
      obtain ⟨n1, -, n3, n4, -, n6, n7⟩ := hnr
      refine wp_ev (a := 7) (by exact n1) (wp_ite (fun q => absurd q (by decide)) fun _ => ?_)
      refine wp_ev (a := 7) (by exact n1) (wp_ite (fun q => absurd rfl q) fun _ => wp_ev (a := I.N x) (by exact n3) (wp_popS ?_))
      rw [Fd_evalw hctx]
      refine wp_callC (N := N) hN (fun _ => evalw_eng hops hV hE h.dec n6 hf) ?_
      rintro w s1 hc1 ⟨xv, fs1, I1, ty1, ⟨⟨q1, q2⟩, rfl⟩, q3⟩
      have q3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := q3
      have hf1 := q3.le.frames f fr hf
      have hn1 : fs1.nodes[n]? = some e := by rw [q3.nodes]; exact hn
      have hnr1 := q3.pre.nrow hn1
      rw [he, q3.ext.N] at hnr1
      obtain ⟨⟨cells, hp, hT⟩, -, -⟩ := q3.pre
      obtain ⟨S1, F1, hM⟩ := hp.evm.mach
      obtain ⟨eb, heb⟩ : ∃ eb, fs1.nodes[bn]? = some eb := ⟨_, Array.getElem?_eq_getElem (hp.evm.nod.sz ▸ n7)⟩
      have hbn := hnr1.2.2.2.1
      rw [q3.ext.N] at hbn
      refine wp_ev (a := I.N bn) (by exact hbn) (wp_popS ?_)
      rw [← q3.ext.N, ← q3.ext.F f (lt_of_get? hf)]
      refine wp_callC (N := N) (Q' := FrGot C s1 I1 S1 nn fs1 ty1 (frMake f bn [xv] fs1)) hc1 (fun _ => fr_open_wp (s := s1.dec) (S := S1) hV.reg hV.far hp.evc.hX hM hp.evm.far hT
        hp.evm.frc hp.evm.hint (fun x a1 a2 => hp.evc.dom x a1 (.inl a2)) hp.evm.nod hf1 heb q2.2 (Nat.pos_iff_ne_zero.mp q2.1)) ?_
      rintro y s2 hc2 hg
      refine wp_popS ?_
      rw [Fd_evalw hctx]
      refine wp_callC (N := N) hc2 (fun _ => beta_body hops hV hE q3.pre hf1 n7 (fun x hx => by rw [List.mem_singleton.mp hx]; exact q2.2) hg rfl rfl) ?_
      rintro z s3 hc3 ⟨r, fs3, I3, ty3, ⟨⟨g, fsm, p1, p2, p3⟩, p4⟩, p5⟩
      obtain ⟨K0, hz⟩ := zeta_of hr hn he q1 p1 p2
      refine wp_pure ⟨some r, fs3, I3, ty3, ⟨runs_core hSx ?_, fun _ e => Option.some.inj e ▸ p3, p4⟩, q3.trans p5⟩
      rw [NM.L2.rowD_of hr]
      refine Runs.bind (g := fun i nr => _) (Runs.read (fun s => NM.L2.nodeRow s n) fs) ?_
      have : NM.L2.nodeRow fs n = some (.letE tn x bn) := by unfold NM.L2.nodeRow; rw [hn, Option.map_some, he]
      rw [this]
      exact runs_some (runs_hook (k := fun k => NM.L2.zeta2 ops k v) hz)
    | _ => rw [he] at hAL; exact nomatch hAL
  | app hd as =>
    obtain ⟨⟨⟨hd0, -⟩, -⟩, -, rh, hrh, hna⟩ := hrok
    have hdV : VOK fs hd := hrng.1
    obtain ⟨th, hrngh⟩ := h.vtag hd0 hrh
    have hA : argsD fs v = as := by unfold argsD; rw [hr]
    have hrow : rowD fs hd = rh := NM.L2.rowD_of hrh
    -- no step
    have none_ : ∀ {s' : St σ}, s'.mem = s.mem → s'.ffi = s.ffi → Runs (coreR ops Sx v) fs none fs → OptRes L T nn ty b s I fs (coreR ops Sx v) 0 s' := by
      rintro ⟨m', c', f'⟩ rfl rfl hR
      refine ⟨none, fs, I, ty, ⟨hR, (fun _ e => nomatch e), rfl⟩, ?_⟩
      have q := EStep.refl h
      obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
      exact ⟨q.sf, q.ext, q.nodes, q.grow, q.le, q.gh, ⟨⟨cells, ⟨hp.evm, hp.evc, hp.top, hp.wf, hp.cok⟩, hT⟩, hCo, hJ⟩, q.keep⟩
    -- the spine applied again
    have again : wp (Nm.l_reapply C (I.V hd) (I.V v)) (OptRes L T nn ty b s I fs (fun i => applyAll2 ops (Sx i.1) i.2 hd as >>= fun r => pure (some r))) X s.dec := by
      refine (reapply_wp (s := s.dec) hctx hops hV hE hW hNd h.dec hdV ⟨v0, v1⟩).imp ?_ fun _ _ _ x => x
      rintro y s' ⟨r, fs', I', ty', ⟨q1, q2, q3⟩, q4⟩
      rw [hA] at q1
      exact ⟨some r, fs', I', ty', ⟨runs_some q1, fun _ e => Option.some.inj e ▸ q2, q3⟩, q4⟩
    refine wp_seqI (fun ws s' => s' = s ∧ ws = [11, I.V v]) (wp_ite (fun q => absurd (show (11 : W) = 13 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro ws s' ⟨rfl, rfl⟩
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd rfl q) fun _ _ q => q.elim
    refine wp_ev (a := I.V hd) (by exact h.vhead v0 hr) (wp_ev (a := tagW rh) (by exact th) ?_)
    have other : tagW rh ≠ 6 → tagW rh ≠ 8 → tagW rh ≠ 13 → tagW rh ≠ 12 → Runs (coreR ops Sx v) fs none fs := fun a1 a2 a3 a4 => by
      refine runs_core_app hSx hr ?_
      rw [hrow]
      cases rh with
      | const => exact absurd rfl a1
      | lam => exact absurd rfl a2
      | thunk => exact absurd rfl a3
      | proj => exact absurd rfl a4
      | _ => exact Runs.pure _ _
    refine wp_ite (fun t6 => ?_) fun t6 => wp_ite (fun t8 => ?_) fun t8 => wp_ite (fun t13 => ?_) fun t13 => ?_
    · obtain ⟨c, ls, rfl⟩ : ∃ c ls, rh = .const c ls := by
        cases rh with
        | const c ls => exact ⟨c, ls, rfl⟩
        | lit k x =>
          have h1 := hrngh.2.1
          have t6 := congrArg BitVec.toNat t6
          rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at t6; omega
        | none => exact hrngh.elim
        | _ => simp only [tagW] at t6; exact absurd t6 (by decide)
      obtain ⟨w, w1, w2, w3⟩ := hKd ty b s' I fs hd c ls h hrh
      obtain ⟨r1, -, -⟩ := h.vrow hd0 hrh rfl
      refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact w2) (wp_ite (fun k6 => wp_popS ?_) fun k6 => wp_pure ?_)))
      · have k6 : (fs.ct c).kind = 6 := by
          have := congrArg BitVec.toNat k6
          rwa [nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at this
        rw [Fd_iota hctx]
        refine wp_callC (N := N) hN (fun hl => hI ty b s'.dec I fs v hd c ls as hl h.dec ⟨v0, v1⟩ hr hrh k6) ?_
        rintro y s1 hc1 ⟨o, fs1, I1, ty1, ⟨q1, q2, q3⟩, q4⟩
        refine wp_pure ⟨o, fs1, I1, ty1, ⟨runs_core_app hSx hr ?_, q2, q3⟩, q4⟩
        rw [hrow]
        exact q1.eq fun i => by dsimp only; rw [ite_eq_left k6]
      · refine none_ rfl rfl (runs_core_app hSx hr ?_)
        rw [hrow]
        exact (Runs.pure _ _).eq fun i => by dsimp only; rw [ite_eq_right fun q => k6 (by rw [q]; rfl)]
    · obtain ⟨n, f, rfl⟩ : ∃ n f, rh = .lam n f := NM.L2.row_lam_of_kind ((tagW_kind hrngh).1.mp t8)
      refine wp_popS ?_
      rw [Fd_reapply hctx]
      refine wp_call (again.imp ?_ fun _ _ _ x => wp_throw x)
      rintro y s1 ⟨o, fs1, I1, ty1, ⟨q1, q2, q3⟩, q4⟩
      refine wp_pure ⟨o, fs1, I1, ty1, ⟨runs_core_app hSx hr ?_, q2, q3⟩, q4⟩
      rw [hrow]; exact q1
    · obtain ⟨n, f, rfl⟩ : ∃ n f, rh = .thunk n f := by
        have := (tagW_kind hrngh).2.1.mp t13
        cases rh <;> first | exact ⟨_, _, rfl⟩ | exact absurd this (by simp [VRec.kind])
      refine wp_popS ?_
      rw [Fd_reapply hctx]
      refine wp_call (again.imp ?_ fun _ _ _ x => wp_throw x)
      rintro y s1 ⟨o, fs1, I1, ty1, ⟨q1, q2, q3⟩, q4⟩
      refine wp_pure ⟨o, fs1, I1, ty1, ⟨runs_core_app hSx hr ?_, q2, q3⟩, q4⟩
      rw [hrow]; exact q1
    refine wp_popS (wp_seqI (fun _ s1 => OptRes L T nn ty b s' I fs (coreR ops Sx v) 0 s1) (wp_ite (fun t12 => ?_) fun t12 => wp_pure (none_ rfl rfl (other t6 t8 t13 t12)))
      fun _ _ q => wp_pure q)
    obtain ⟨sn, j, c, rfl⟩ : ∃ sn j c, rh = .proj sn j c := by
      have := (tagW_kind hrngh).2.2.2.1.mp t12
      cases rh <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd this (by simp [VRec.kind])
    rw [Fd_whnf_core hctx]
    refine wp_callC (N := N) hN (fun hl => hW ty b s'.dec I fs hd hl h.dec hdV) ?_
    rintro w s1 hc1 ⟨hp, fs1, I1, ty1, ⟨q1, q2, rfl⟩, q3⟩
    have q3 : EStep L T nn ty b s'.mem s'.ffi I fs ty1 s1 I1 fs1 := q3
    have hdV1 : VOK fs1 hd := hdV.mono q3.le
    have vV1 : VOK fs1 v := (show VOK fs v from ⟨v0, v1⟩).mono q3.le
    have hA1 : argsD fs1 v = as := by unfold argsD; rw [q3.le.vals v _ hr]
    rw [← q3.ext.V hd hdV.2]
    refine wp_ite (fun ne => wp_popS ?_) fun ne => wp_pure ?_
    · have ne : hp ≠ hd := fun e => ne (by rw [e])
      show wp ((Fd C Nm.prog (nm [114, 101, 97, 112, 112, 108, 121]) [I1.V hp, I.V v]).call _ _) _ _ _
      rw [← q3.ext.V v v1, Fd_reapply hctx]
      refine wp_call ((reapply_wp (s := s1.dec) hctx hops hV hE hW (Nat.le_trans (Nat.sub_le _ _) hc1) q3.pre.dec q2 vV1).imp ?_ fun _ _ _ x => wp_throw x)
      rintro y s2 ⟨r, fs2, I2, ty2, ⟨p1, p2, p3⟩, p4⟩
      rw [hA1] at p1
      refine wp_pure ⟨some r, fs2, I2, ty2, ⟨runs_core_app hSx hr ?_, fun _ e => Option.some.inj e ▸ p2, p3⟩, q3.trans p4⟩
      rw [hrow]
      exact q1.bind (g := fun i hp => if hp = hd then pure none else applyAll2 ops (Sx i.1) i.2 hp as >>= fun r => pure (some r))
        ((runs_some p1).eq fun i => by rw [ite_eq_right ne])
    · have e : hp = hd := q3.pre.V_inj q2 hdV1 (Decidable.byContradiction ne)
      subst e
      refine ⟨none, fs1, I1, ty1, ⟨runs_core_app hSx hr ?_, (fun _ e => nomatch e), rfl⟩, q3⟩
      rw [hrow]
      exact q1.bind (g := fun i hp' => if hp' = hp then pure none else applyAll2 ops (Sx i.1) i.2 hp' as >>= fun r => pure (some r))
        ((Runs.pure _ _).eq fun i => by rw [ite_eq_left rfl])
  | proj sn j c =>
    obtain ⟨g1, g2, g3, g4⟩ := hrng
    refine wp_seqI (fun ws s' => s' = s ∧ ws = [12, I.V v]) (wp_ite (fun q => absurd (show (12 : W) = 13 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro ws s' ⟨rfl, rfl⟩
    refine wp_seqI (fun ws s1 => s1 = s' ∧ ws = [12, I.V v]) (wp_ite (fun q => absurd (show (12 : W) = 11 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro ws s1 ⟨rfl, rfl⟩
    refine wp_ite (fun q => absurd rfl q) fun _ => wp_ev (a := I.V c) (by exact (h.vrow v0 hr rfl).2.1) ?_
    rw [Fd_whnf_core hctx]
    refine wp_callC (N := N) hN (fun hl => hW ty b s1.dec I fs c hl h.dec ⟨g3, g4⟩) ?_
    rintro w s2 hc2 ⟨c', fs1, I1, ty1, ⟨q1, q2, rfl⟩, q3⟩
    have q3 : EStep L T nn ty b s1.mem s1.ffi I fs ty1 s2 I1 fs1 := q3
    obtain ⟨r1, -, r3⟩ := q3.pre.vrow v0 (q3.le.vals v _ hr) rfl
    rw [q3.ext.V v v1] at r1 r3
    refine wp_ev (a := nw sn) (by exact r1) (wp_ev (a := nw j) (by exact r3 rfl) (wp_popS ?_))
    refine wp_call ((hPj ty1 b s2.dec I1 fs1 sn j c' q3.pre.dec q2 g1 g2).imp ?_ fun _ _ _ x => wp_throw x)
    rintro y s3 ⟨o, fs2, I2, ty2, ⟨p1, p2, p3⟩, p4⟩
    refine wp_pure ⟨o, fs2, I2, ty2, ⟨runs_core hSx ?_, p2, p3⟩, q3.trans p4⟩
    rw [NM.L2.rowD_of hr]
    exact (runs_snap fs).bind (g := fun i _ => _) (q1.bind (g := fun i c => NM.L2.proj2 (Sb i.1) sn j c) p1)
  | _ => exact absurd vk (by simp [VRec.kind, NM.L2.redK])

/-- **The recursion closed**: `whnf_core` and `core_step` on all runs, given the contracts of the parts. -/
theorem core_knot (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 ops (Sb k) k) (hKd : KindRd L T nn) (hPj : ProjAt L T Sb nn)
    (hI : ∀ N, WhAt L T Sx nn N → IotaAt L T Sx Sb nn N) : ∀ N, CoreAt L T Sx nn N ∧ WhAt L T Sx nn N := by
  intro N
  induction N with
  | zero => exact ⟨fun _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ N ih =>
    have hC : CoreAt L T Sx nn (N + 1) := fun ty b s I fs v hl h hv =>
      core_step_wp hctx hops hV hE hSx hKd hPj ih.2 (hI N ih.2) (Nat.le_of_lt_succ hl) h hv
    exact ⟨hC, whnf_core_wp hctx hV hC⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.core_step_wp
#print axioms ConPanqueque.Lift.Stores.core_knot
