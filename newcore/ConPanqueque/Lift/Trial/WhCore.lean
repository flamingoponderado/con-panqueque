import ConPanqueque.Lift.Trial.Col

/-!
# Trial: weak-head reduction of the head (`whnf_core`)

`whnf_core_run` walks along the steps of `core_step` and keeps the ids it passed on the scratch stack; at the end it writes the result into the
memo cells of all of them, oldest first.  The model writes the same entries, newest first; only what the table says for an id counts.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD applyAll2 whnfCore2 whnf2 setT)

variable {σ : Type}

theorem Fd_core_step {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) :
    Fd (σ := σ) C Nm.prog (nm [99, 111, 114, 101, 95, 115, 116, 101, 112]) [a0] = Nm.l_core_step C a0 := by
  unfold Fd; rw [Nm.F_core_step h]; rfl

theorem Fd_whnf_core_run {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) :
    Fd (σ := σ) C Nm.prog (nm [119, 104, 110, 102, 95, 99, 111, 114, 101, 95, 114, 117, 110]) [a0] = Nm.l_whnf_core_run C a0 := by
  unfold Fd; rw [Nm.F_whnf_core_run h]; rfl

/-! ### The model's side -/

/-- The entry `r` for the ids of `P`. -/
def putsT (P : List Nat) (r : Nat) (t : NM.L2.Tabs) : NM.L2.Tabs := { t with wcc := P.map (fun v => (v, r)) ++ t.wcc }

theorem assoc_puts {P : List Nat} {r : Nat} {l : List (Nat × Nat)} (k : Nat) :
    NM.assoc k (P.map (fun v => (v, r)) ++ l) = if k ∈ P then some r else NM.assoc k l := by
  induction P with
  | nil => simp
  | cons x P ih =>
    show NM.assoc k ((x, r) :: (P.map _ ++ l)) = _
    rw [NM.assoc]
    by_cases q : x = k
    · rw [ite_eq_left (by simpa using q), ite_eq_left (by simp [q])]
    · rw [ite_eq_right (by simpa using q), ih]
      have : k ∈ x :: P ↔ k ∈ P := ⟨fun h => (List.mem_cons.mp h).resolve_left fun e => q e.symm, List.mem_cons_of_mem _⟩
      simp only [this]

theorem bind_at {α β : Type} (x : K α) (f : α → K β) (s : NM.L2.State) : (x >>= f) s = NM.L2.K.bind x f s := rfl

/-- The cell of `v` can take `r`. -/
def Free (fs : NM.L2.State) (v r : Nat) : Prop := NM.assoc v fs.c.t.wcc = none ∨ NM.assoc v fs.c.t.wcc = some r

section
variable {ops : AtomOps} {St : Nat → NM.L2.Steps} {fs fs1 fs2 : NM.L2.State} {v r nx : Nat}

/-- `whnf_core` of the model. -/
def whR (ops : AtomOps) (St : Nat → NM.L2.Steps) (v : Nat) (i : Nat × Nat) : K Nat := whnfCore2 ops (St i.1) i.2 true v
/-- `core_step` of the model. -/
def coreR (ops : AtomOps) (St : Nat → NM.L2.Steps) (v : Nat) (i : Nat × Nat) : K (Option Nat) :=
  (St i.1).core (applyAll2 ops (St i.1) i.2) (whnfCore2 ops (St i.1) i.2 true) (whnf2 ops (St i.1) i.2) v

theorem runs_wh_val (h : NM.L2.redK (rowD fs v).kind = false) : Runs (whR ops St v) fs v fs := by
  refine Runs.succ ((Runs.bind (g := fun _ _ => (Pure.pure v : K Nat)) (Runs.read (fun s => (rowD s v).kind) fs) (Runs.pure v fs)).eq fun i => ?_)
  unfold whR
  rw [whnfCore2, bind_at, bind_at]
  unfold NM.L2.K.bind NM.L2.K.read
  simp only [h, ite_true]

theorem runs_wh_red (h : NM.L2.redK (rowD fs v).kind = true) {k : Nat × Nat → K Nat} (hk : Runs k fs r fs2)
    (e : ∀ i, k i = NM.L2.memo2 (NM.L2.getWcc2 v) (NM.L2.putWcc2 v) (coreR ops St v i >>= fun o =>
      match o with
      | some nx => whR ops St nx i
      | none => Pure.pure v)) : Runs (whR ops St v) fs r fs2 := by
  have q : Runs (fun i => k i >>= fun cur => (Pure.pure cur : K Nat)) fs r fs2 := hk.bind (g := fun _ cur => (Pure.pure cur : K Nat)) (Runs.pure r fs2)
  refine Runs.succ ((Runs.bind (g := fun i _ => k i >>= fun cur => (Pure.pure cur : K Nat)) (Runs.read (fun s => (rowD s v).kind) fs) q).eq fun i => ?_)
  rw [e]
  unfold whR coreR
  rw [whnfCore2, bind_at, bind_at]
  unfold NM.L2.K.bind NM.L2.K.read
  simp only [h, Bool.true_eq_false, ite_false]
  rfl

theorem runs_wh_memo (h : NM.L2.redK (rowD fs v).kind = true) (ha : NM.assoc v fs.c.t.wcc = some r) : Runs (whR ops St v) fs r fs := by
  refine runs_wh_red h (k := fun i => NM.L2.memo2 (NM.L2.getWcc2 v) (NM.L2.putWcc2 v) _) ⟨0, [], fun i _ _ => ?_⟩ fun _ => rfl
  dsimp only
  unfold NM.L2.memo2
  rw [bind_at]
  unfold NM.L2.K.bind NM.L2.getWcc2 NM.L2.K.read
  simp only [ha]; rfl

/-- A new entry after what the walk gives. -/
theorem runs_wh_new (h : NM.L2.redK (rowD fs v).kind = true) (ha : NM.assoc v fs.c.t.wcc = none) {o : Option Nat} (h1 : Runs (coreR ops St v) fs o fs1)
    (h2 : Runs (fun i => match o with
      | some nx => whR ops St nx i
      | none => Pure.pure v) fs1 r fs2) (hf : Free fs2 v r) : Runs (whR ops St v) fs r (setT (putsT [v] r) fs2) := by
  refine runs_wh_red h (k := fun i => NM.L2.memo2 (NM.L2.getWcc2 v) (NM.L2.putWcc2 v) _) ?_ fun _ => rfl
  have p : Runs (fun _ => NM.L2.putWcc2 v r >>= fun _ => (Pure.pure r : K Nat)) fs2 r (setT (putsT [v] r) fs2) := by
    refine Runs.bind (a := ()) (g := fun _ _ => (Pure.pure r : K Nat)) ⟨0, [NM.L2.absOrg fs2], fun _ _ _ => ?_⟩ (Runs.pure _ _)
    show NM.L2.putWcc2 v r fs2 = _
    unfold NM.L2.putWcc2
    exact ite_eq_left hf
  refine ((h1.bind (g := fun i o => match o with
      | some nx => whR ops St nx i
      | none => Pure.pure v) h2).bind (g := fun _ r => NM.L2.putWcc2 v r >>= fun _ => (Pure.pure r : K Nat)) p).eq fun i => ?_
  unfold NM.L2.memo2
  rw [bind_at]
  have : NM.L2.getWcc2 v fs = .ok none fs [] := by unfold NM.L2.getWcc2 NM.L2.K.read; dsimp only; rw [ha]
  rw [NM.L2.K.bind, this]
  dsimp only
  generalize ((coreR ops St v i >>= _ : K Nat) >>= _ : K Nat) fs = z
  cases z <;> rfl
end

/-! ### The scratch stack -/

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The scratch stack and its top are changed. -/
theorem EPre.scr (hV : EnvN L) (h : EPre L T nn ty b s I fs) {m' : W → W} {b' : W} (ho : ∀ a, ¬ AreaT a → a ≠ GSS → m' a = s.mem a)
    (hg : m' GSS = b') (hb : TopOK b') : EPre L T nn ty b' { s with mem := m' } I fs := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  have e1 := GSS_nat
  have eF : GFUEL.toNat = 68719477800 := rfl
  refine ⟨⟨cells, ⟨hp.evm.scr ho hg, hp.evc, hb, hp.wf, hp.cok⟩, hT.frame hV.reg hp.evm.far (fun _ _ => rfl) fun q hq => ?_⟩,
    { hCo with burn := ?_ }, T.keep hJ (SameF.refl _) (IdExt.refl _ _) (.refl _) rfl rfl (.refl _ _) fun a a1 _ _ =>
      ho a (fun q => a1 (by unfold AreaE; simp [q])) fun q => a1 (by unfold AreaE; simp [q])⟩
  · have e0 : GFC.toNat = 68719477792 := rfl
    have e3 : nFAR.d.toNat = 68719481856 := rfl
    have e4 : nFAR.p.toNat = 220924477440 := rfl
    have key : ¬ AreaT q ∧ q.toNat ≠ GSS.toNat := by
      unfold AreaT SSBn
      rcases hq with hq | hq
      · rw [hq]; omega
      · unfold T64.Own at hq; omega
    exact ho q key.1 fun e => key.2 (by rw [e])
  · have q := hCo.burn
    rw [ld64] at q ⊢
    dsimp only
    rw [show m' GFUEL = s.mem GFUEL from ho _ (by unfold AreaT SSBn; omega) (ne_of_toNat (by omega))]; exact q

/-- **What has been done when the scratch stack is higher**: `EStep` with the top `b1` now. -/
structure EMid (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b b1 : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : NM.L2.State)
    (ty' : Gh) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) : Prop where
  sf : SameF φ s'.ffi
  ext : IdExt I I' fs
  nodes : fs'.nodes = fs.nodes
  grow : Grow fs fs'
  le : fs.Le fs'
  gh : ty'.sp = ty.sp ∧ ty'.pool = ty.pool
  pre : EPre L T nn ty' b1 s' I' fs'
  keep : Keep C b m s'.mem
  up : b.toNat ≤ b1.toNat

variable {b1 : W} {m : W → W} {φ : HolFfiState σ} {s1 s2 : St σ} {I1 I2 : IdMap} {fs1 fs2 : NM.L2.State} {ty1 ty2 : Gh}

theorem EMid.refl (h : EPre L T nn ty b s I fs) : EMid L T nn ty b b s.mem s.ffi I fs ty s I fs :=
  ⟨SameF.refl _, IdExt.refl _ _, rfl, Grow.refl _, .refl _, ⟨rfl, rfl⟩, h, fun _ _ _ _ => rfl, Nat.le_refl _⟩

theorem EMid.dec (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) : EMid L T nn ty b b1 m φ I fs ty1 s1.dec I1 fs1 :=
  ⟨h.sf, h.ext, h.nodes, h.grow, h.le, h.gh, h.pre.dec, h.keep, h.up⟩

theorem EMid.step (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) (h' : EStep L T nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) :
    EMid L T nn ty b b1 m φ I fs ty2 s2 I2 fs2 :=
  ⟨h.sf.trans h'.sf, h.ext.trans h'.ext h.grow, h'.nodes.trans h.nodes, h.grow.trans h'.grow, h.le.trans h'.le,
    ⟨h'.gh.1.trans h.gh.1, h'.gh.2.trans h.gh.2⟩, h'.pre, fun a a1 a2 a3 => (h'.keep a a1 a2 (by have := h.up; omega)).trans (h.keep a a1 a2 a3), h.up⟩

/-- **The top of the stack is set back.** -/
theorem EMid.pop (hV : EnvN L) (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) (hb : TopOK b) :
    EStep L T nn ty b m φ I fs ty1 { s1 with mem := upd1 s1.mem GSS b } I1 fs1 := by
  have e1 := GSS_nat
  refine ⟨h.sf, h.ext, h.nodes, h.grow, h.le, h.gh, h.pre.scr hV (fun a _ a2 => upd1_ne _ _ a2) (upd1_self _ _ _) hb, fun a a1 a2 a3 => ?_⟩
  rw [← h.keep a a1 a2 a3]
  have q := align8_toNat a
  exact ld32_congr a2 (upd1_ne _ _ (ne_of_toNat (by unfold SSBn at a1; omega)))

/-- **An id is pushed.** -/
theorem EMid.push (hV : EnvN L) (h : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1) {P : List Nat} (hP : ArgSrc C ty1.sp b1 s1.mem I1 b P)
    (h1 : b1.toNat = b.toNat + 4 * P.length) (hs : b1.toNat ≤ SSE) (hb : TopOK b) {x : Nat} (hx : VOK fs1 x) :
    ∃ m1, st32 C s1.mem b1 (I1.V x) = some m1 ∧ C.dom GSS = true ∧
      EMid L T nn ty b (b1 + 4) m φ I fs ty1 { s1 with mem := upd1 m1 GSS (b1 + 4) } I1 fs1 ∧
      ArgSrc C ty1.sp (b1 + 4) (upd1 m1 GSS (b1 + 4)) I1 b (P ++ [x]) ∧ (b1 + 4).toNat = b.toNat + 4 * (P ++ [x]).length := by
  have e1 := GSS_nat
  have ht := h.pre.top
  have l1 := ht.lo; have al := ht.al
  obtain ⟨cells, hp, -⟩ := h.pre.far
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  have q8 := align8_toNat b1
  have hin : AreaT (align8 b1) := by unfold AreaT SSBn at *; unfold SSE at hs; omega
  have h4 : (b1 + 4).toNat = b1.toNat + 4 := addK b1 4 (by unfold SSE at hs; omega)
  obtain ⟨m1, r0, r1, r2, r3⟩ := st32_frame (C := C) (m := s1.mem) (I1.V x) al (hp.evc.dom _ (by omega) (by simp [hin]))
  have hg : ∀ a : W, a.toNat % 4 = 0 → SSBn ≤ a.toNat → ld32 C (upd1 m1 GSS (b1 + 4)) a = ld32 C m1 a := fun a a1 a2 => by
    have q := align8_toNat a
    exact ld32_congr a1 (upd1_ne _ _ (ne_of_toNat (by unfold SSBn at a2; omega)))
  have hb4 : TopOK (b1 + 4) := ⟨by omega, by omega, by omega⟩
  have hf := hP.at_.fits
  have hb1 := hb.lo; have hb2 := hb.al
  rw [List.length_map] at hf
  have hst : slot4 b P.length = b1 := BitVec.eq_of_toNat_eq (by rw [slot4_toNat (n := P.length) (by omega) (Nat.le_refl _)]; omega)
  refine ⟨m1, r0, hp.evc.dom _ (by omega) (by simp), ⟨h.sf, h.ext, h.nodes, h.grow, h.le, h.gh,
    h.pre.scr hV (fun a a1 a2 => (upd1_ne _ _ a2).trans (r3 a fun e => a1 (e ▸ hin))) (upd1_self _ _ _) hb4, fun a a1 a2 a3 => ?_, by omega⟩,
    ⟨⟨hb2, by rw [List.length_map, List.length_append, List.length_singleton]; unfold SSE at hs; omega, fun j w hj => ?_⟩,
      .inr ⟨hb1, by rw [List.length_append, List.length_singleton]; omega⟩⟩, by rw [List.length_append, List.length_singleton]; omega⟩
  · rw [hg a a2 a1, r2 a a2 (ne_of_toNat (by have := h.up; omega))]; exact h.keep a a1 a2 a3
  · have hl := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.length_map, List.length_append, List.length_singleton] at hl
    have hn := slot4_toNat (b := b) (n := P.length) (by omega) (show j ≤ P.length by omega)
    rw [hg _ (by omega) (by omega)]
    rw [List.map_append] at hj
    by_cases q : j < P.length
    · rw [List.getElem?_append_left (by rw [List.length_map]; exact q)] at hj
      rw [r2 _ (by omega) (ne_of_toNat (by omega))]; exact hP.at_.rd j w hj
    · obtain rfl : j = P.length := by omega
      rw [List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_refl _), List.length_map, Nat.sub_self] at hj
      rw [hst, r1, lo32_small (hMa.V_lt hx.1 hx.2)]; exact hj

theorem EPre.ss (h : EPre L T nn ty b s I fs) : ld64 C s.mem GSS = some b ∧ C.dom GSS = true := by
  obtain ⟨cells, hp, -⟩ := h.far
  have hd := hp.evc.dom GSS (by have := GSS_nat; omega) (by simp)
  exact ⟨by rw [ld64, ite_eq_left hd, hp.evm.ss], hd⟩

/-- The word of an id is not 0. -/
theorem EPre.V_ne (h : EPre L T nn ty b s I fs) {x : Nat} (hx : VOK fs x) : I.V x ≠ 0 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  have q := hMa.st.vf.ids.V_lo x hx.1 hx.2
  exact fun e => by rw [e, show (0 : W).toNat = 0 from rfl] at q; omega

theorem RedV.mono (h : RedV fs v) (hle : fs.Le fs1) (hg : Grow fs fs1) : RedV fs1 v :=
  ⟨⟨h.1.1, Nat.lt_of_lt_of_le h.1.2 hg.vals⟩, by rw [NM.L2.rowD_le hle h.1.2]; exact h.2⟩

/-- **What `core_step` does**: one step at a value that is not weak-head normal by its tag, or none. -/
def CoreAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → RedV fs v →
    wp (Nm.l_core_step C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun o fs' I' => Runs (coreR ops Sx v) fs o fs' ∧ (∀ r, o = some r → VOK fs' r) ∧ x = optW I'.V o) s') X s

/-- The walk: the ids `P` are on the scratch stack. -/
structure WSt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b : W) (N : Nat) (m : W → W) (φ : HolFfiState σ) (I : IdMap)
    (fs : NM.L2.State) (ty1 : Gh) (b1 : W) (s1 : St σ) (I1 : IdMap) (fs1 : NM.L2.State) (P : List Nat) : Prop where
  mid : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1
  clk : s1.clock ≤ N
  src : ArgSrc C ty1.sp b1 s1.mem I1 b P
  top : b1.toNat = b.toNat + 4 * P.length
  red : ∀ x ∈ P, RedV fs1 x

theorem WSt.dec {N : Nat} {P : List Nat} (h : WSt L T nn ty b N m φ I fs ty1 b1 s1 I1 fs1 P) : WSt L T nn ty b N m φ I fs ty1 b1 s1.dec I1 fs1 P :=
  ⟨h.mid.dec, Nat.le_trans (Nat.sub_le _ _) h.clk, h.src, h.top, h.red⟩

theorem WSt.step {N : Nat} {P : List Nat} (h : WSt L T nn ty b N m φ I fs ty1 b1 s1 I1 fs1 P)
    (h' : EStep L T nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) (hc : s2.clock ≤ N) : WSt L T nn ty b N m φ I fs ty2 b1 s2 I2 fs2 P := by
  obtain ⟨sp, hp, -⟩ := h.mid.pre.pool
  exact ⟨h.mid.step h', hc, h.src.step (fun x hx => (h.red x hx).1.2) hp h', h.top, fun x hx => (h.red x hx).mono h'.le h'.grow⟩

/-- What the walk from `v` to `cur` gives, once the cells of `P` have the entry `cur`. -/
def Walk (ops : AtomOps) (Sx : Nat → NM.L2.Steps) (v : Nat) (fs : NM.L2.State) (P : List Nat) (r : Nat) (fs' : NM.L2.State) : Prop :=
  (∀ x ∈ P, Free fs' x r) → Runs (whR ops Sx v) fs r (setT (putsT P r) fs')

theorem Walk.snoc {P : List Nat} {cur r v : Nat} {fs' : NM.L2.State} (hf : Free fs' cur r) (h : Walk ops Sx v fs P r (setT (putsT [cur] r) fs')) :
    Walk ops Sx v fs (P ++ [cur]) r fs' := fun hP => by
  have q := h fun x hx => ?_
  · have e : setT (putsT P r) (setT (putsT [cur] r) fs') = setT (putsT (P ++ [cur]) r) fs' := by
      unfold setT putsT
      simp only [List.map_append, List.append_assoc]
    rwa [e] at q
  · show NM.assoc x ((cur, r) :: fs'.c.t.wcc) = none ∨ _ = some r
    have e : NM.assoc x ((cur, r) :: fs'.c.t.wcc) = _ := assoc_puts (P := [cur]) x
    show _ ∨ NM.assoc x ((cur, r) :: fs'.c.t.wcc) = some r
    rw [e]
    split
    · exact .inr rfl
    · exact hP x (List.mem_append_left _ hx)

set_option maxHeartbeats 2000000 in
/-- **`whnf_core_run`** is the model's `whnf_core`. -/
theorem whnf_core_run_wp (hctx : CtxOK C Nm.prog Nm.exns) (hV : EnvN L) {N : Nat} (hK : CoreAt L T Sx nn N) (hN : s.clock ≤ N)
    (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_whnf_core_run C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (whR ops Sx v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  dsimp only [Nm.l_whnf_core_run, Nm.s_whnf_core_run]
  have hX : ∀ w s, X (nm [69, 114, 114]) w s := h.evc.hX
  refine wp_ev (a := b) h.ss.1 (wp_retS (wp_seqI (fun vs s1 => ∃ ty1 b1 I1 fs1 P cur, vs = [b, I1.V cur, I.V v] ∧
      WSt L T nn ty b N s.mem s.ffi I fs ty1 b1 s1 I1 fs1 P ∧ VOK fs1 cur ∧
      ((NM.L2.FixC fs1 cur ∧ Walk ops Sx v fs P cur fs1) ∨ (RedV fs1 cur ∧ (Free fs1 cur cur → Walk ops Sx v fs P cur (setT (putsT [cur] cur) fs1)))))
    (wp_while (fun vs s1 => ∃ ty1 b1 I1 fs1 P cur, vs = [b, I1.V cur, I.V v] ∧ WSt L T nn ty b N s.mem s.ffi I fs ty1 b1 s1 I1 fs1 P ∧ VOK fs1 cur ∧
      ∀ r fs', Runs (whR ops Sx cur) fs1 r fs' → Walk ops Sx v fs P r fs') ?_
      ⟨ty, b, I, fs, [], v, rfl, ⟨EMid.refl h, hN, ⟨⟨h.top.al, ?_, fun j x hj => nomatch hj⟩, .inr ⟨h.top.lo, Nat.le_refl _⟩⟩, rfl, fun x hx => nomatch hx⟩, hv,
        fun r fs' hr _ => hr⟩) ?_))
  · rintro vs s1 ⟨ty1, b1, I1, fs1, P, cur, rfl, hW, hc, hrun⟩
    refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
    have hW := hW.dec
    obtain ⟨rr, t, hr, ht, -, -, -, -, kr⟩ := hW.mid.pre.tag hc
    have hk : (rowD fs1 cur).kind = rr.kind := by rw [NM.L2.rowD_of hr]
    refine wp_ev (a := t) (by exact ht) (wp_seqI (fun vs s2 => vs = [b, I1.V cur, I.V v] ∧ s2 = s1.dec ∧ RedV fs1 cur)
      (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨rfl, rfl, hc, ?_⟩) ?_)
    · have hk0 : NM.L2.redK (rowD fs1 cur).kind = false := by rw [hk]; exact kr.mp q
      exact ⟨ty1, b1, I1, fs1, P, cur, rfl, hW, hc, .inl ⟨.inl hk0, hrun cur fs1 (runs_wh_val hk0)⟩⟩
    · rw [hk]; exact (Bool.not_eq_false _).mp fun e => q (kr.mpr e)
    rintro vs s2 ⟨rfl, rfl, hred⟩
    obtain ⟨o, ho, ho1, ho2, -⟩ := hW.mid.pre.cellWcc hV hred
    refine wp_ev (a := o) (by exact ho) (wp_popS (wp_seqI (fun vs s2 => vs = [o, b, I1.V cur, I.V v] ∧ s2 = s1.dec ∧ NM.assoc cur fs1.c.t.wcc = none)
      (wp_ite (fun q => wp_pure ⟨rfl, rfl, ho2 q⟩) fun q => wp_pure ?_) ?_))
    · cases ha : NM.assoc cur fs1.c.t.wcc with
      | none => rw [ha] at ho1; exact absurd ho1 q
      | some r =>
        rw [ha] at ho1
        subst ho1
        exact ⟨ty1, b1, I1, fs1, P, r, rfl, hW, (hW.mid.pre.cols.rwcc _ (assoc_in ha)).2,
          .inl ⟨hW.mid.pre.cols.fixC cur r ha, hrun r fs1 (runs_wh_memo hred.2 ha)⟩⟩
    rintro vs s2 ⟨rfl, rfl, hno⟩
    rw [Fd_core_step hctx]
    refine wp_callC (N := N) hW.clk (fun hl => hK ty1 b1 s1.dec.dec I1 fs1 cur hl hW.mid.pre.dec hred) ?_
    rintro w s3 hc3 ⟨oo, fs2, I2, ty2, ⟨q1, q2, rfl⟩, q3⟩
    have hW3 := hW.step (s2 := s3) q3 hc3
    have hred2 := hred.mono q3.le q3.grow
    have eV : I2.V cur = I1.V cur := q3.ext.V cur hc.2
    refine wp_popS (wp_seqI (fun vs s4 => s4 = s3 ∧ ∃ nx, oo = some nx ∧ vs = [I2.V nx, o, b, I2.V cur, I.V v]) (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_) ?_)
    · obtain rfl : oo = none := by
        cases oo with
        | none => rfl
        | some r => exact absurd q (hW3.mid.pre.V_ne (q2 r rfl))
      exact ⟨ty2, b1, I2, fs2, P, cur, by rw [eV]; rfl, hW3, hred2.1, .inr ⟨hred2, fun hf => hrun cur _ (runs_wh_new hred.2 hno q1 (Runs.pure _ _) hf)⟩⟩
    · cases oo with
      | none => exact absurd rfl q
      | some r => exact ⟨rfl, r, rfl, by rw [eV]; rfl⟩
    rintro vs s4 ⟨rfl, nx, rfl, rfl⟩
    refine wp_ev (a := b1) (by exact hW3.mid.pre.ss.1) (wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_)
    rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at q
    obtain ⟨m1, e1, e2, e3, e4, e5⟩ := hW3.mid.push hV hW3.src hW3.top (by unfold SSE; omega) h.top hred2.1
    refine wp_upd (by exact e1) (wp_st64 (by exact e2) (wp_pure ?_))
    refine ⟨ty2, b1 + 4, I2, fs2, P ++ [cur], nx, rfl, ⟨e3, hc3, e4, e5, fun x hx => ?_⟩, q2 nx rfl, fun r fs' hr hP => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hW3.red x hx
      · rw [List.mem_singleton.mp hx]; exact hred2
    · have hf := hP cur (List.mem_append_right _ (List.mem_singleton_self _))
      exact Walk.snoc hf (hrun r _ (runs_wh_new hred.2 hno q1 hr hf)) hP
  · have := h.top.hi; unfold SSE at this; show b.toNat + 4 * 0 < _; omega
  rintro vs s1 ⟨ty1, b1, I1, fs1, P, cur, rfl, hW, hc, hd⟩
  obtain ⟨rr, t, hr, ht, -, -, -, -, kr⟩ := hW.mid.pre.tag hc
  have hk : (rowD fs1 cur).kind = rr.kind := by rw [NM.L2.rowD_of hr]
  refine wp_ev (a := t) (by exact ht) (wp_seqI (fun vs s1 => ∃ ty1 b1 I1 fs1 P cur, vs = [b, I1.V cur, I.V v] ∧
      WSt L T nn ty b N s.mem s.ffi I fs ty1 b1 s1 I1 fs1 P ∧ VOK fs1 cur ∧ NM.L2.FixC fs1 cur ∧ Walk ops Sx v fs P cur fs1) (wp_ite (fun q => ?_) fun q => ?_) ?_)
  · have hred : RedV fs1 cur := ⟨hc, by
      rw [hk]; refine (Bool.not_eq_false _).mp fun e => ?_
      have := kr.mpr e
      rw [BitVec.lt_def] at this; rw [BitVec.le_def] at q; omega⟩
    obtain ⟨o, ho, ho1, ho2, ho3⟩ := hW.mid.pre.cellWcc hV hred
    refine wp_ev (a := o) (by exact ho) ?_
    rcases hd with ⟨hfix, hg⟩ | ⟨-, hg⟩
    · have ha : NM.assoc cur fs1.c.t.wcc = some cur := hfix.resolve_left (by rw [hred.2]; exact fun e => nomatch e)
      rw [ha] at ho1
      subst ho1
      exact wp_ite (fun q => absurd q (hW.mid.pre.V_ne hc)) fun _ => wp_ite (fun q => absurd rfl q) fun _ =>
        wp_pure ⟨ty1, b1, I1, fs1, P, cur, rfl, hW, hc, hfix, hg⟩
    · obtain ⟨g1, g2⟩ := ho3 cur hc (.inr rfl)
      have hfix : NM.L2.FixC (setT (putsT [cur] cur) fs1) cur := .inr (by
        show NM.assoc cur ([cur].map (fun v => (v, cur)) ++ fs1.c.t.wcc) = _
        rw [assoc_puts, ite_eq_left (List.mem_singleton_self _)])
      refine wp_ite (fun q => ?_) fun _ => wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_
      · obtain ⟨m', e1, e2⟩ := g2 q
        exact wp_upd (by exact e1) (wp_pure ⟨_, b1, I1, _, P, cur, rfl, hW.step e2 hW.clk, hc, hfix, hg (.inl (ho2 q))⟩)
      · obtain ⟨e1, e2⟩ := g1 (Decidable.byContradiction q)
        exact wp_pure ⟨_, b1, I1, _, P, cur, rfl, hW.step e2 hW.clk, hc, hfix, hg (.inr e1)⟩
  · have hk0 : NM.L2.redK (rowD fs1 cur).kind = false := by
      rw [hk]; refine kr.mp ?_
      rw [BitVec.lt_def]; rw [BitVec.le_def] at q; omega
    rcases hd with ⟨hfix, hg⟩ | ⟨hR, -⟩
    · exact wp_pure ⟨ty1, b1, I1, fs1, P, cur, rfl, hW, hc, hfix, hg⟩
    · rw [hR.2] at hk0; exact nomatch hk0
  clear hd ht kr hr hW hc hk
  rintro vs s2 ⟨ty1, b1, I1, fs1, P, cur, rfl, hW, hc, hfix, hg⟩
  have hfit := hW.src.at_.fits
  rw [List.length_map] at hfit
  refine wp_ev (a := b1) (by exact hW.mid.pre.ss.1) (wp_popS (wp_seqI (fun vs s3 => ∃ ty2, vs = [b1, b, I1.V cur, I.V v] ∧
      WSt L T nn ty b N s.mem s.ffi I fs ty2 b1 s3 I1 (setT (putsT P.reverse cur) fs1) P ∧ ∀ x ∈ P, Free fs1 x cur)
    (wp_popS (wp_while (fun vs s3 => ∃ ty2 Q R, P = Q ++ R ∧ vs = [slot4 b Q.length, b1, b, I1.V cur, I.V v] ∧
      WSt L T nn ty b N s.mem s.ffi I fs ty2 b1 s3 I1 (setT (putsT Q.reverse cur) fs1) P ∧ ∀ x ∈ Q, Free fs1 x cur) ?_
      ⟨ty1, [], P, rfl, by rw [show ([] : List Nat).length = 0 from rfl, slot4_zero]; rfl, hW, fun x hx => nomatch hx⟩)) ?_))
  · rintro vs s3 ⟨ty2, Q, R, hP, rfl, hW, hQ⟩
    have hlen : P.length = Q.length + R.length := by rw [hP, List.length_append]
    have hq := slot4_toNat (b := b) (n := P.length) hfit (show Q.length ≤ P.length by omega)
    have htop := hW.top
    refine ⟨_, rfl, fun h0 => ?_, fun h0 => ?_⟩
    · have : ¬ slot4 b Q.length < b1 := fun c => by
        have h0 : (if slot4 b Q.length < b1 then (1 : W) else 0) = 0 := h0
        rw [ite_eq_left c] at h0; exact absurd h0 (by decide)
      rw [BitVec.lt_def] at this
      obtain rfl : R = [] := List.length_eq_zero_iff.mp (by omega)
      rw [List.append_nil] at hP
      subst hP
      exact ⟨ty2, rfl, hW, hQ⟩
    have hlt : slot4 b Q.length < b1 := Decidable.byContradiction fun c => h0 (ite_eq_right c)
    rw [BitVec.lt_def] at hlt
    obtain ⟨x, R, rfl⟩ : ∃ x R', R = x :: R' := by
      cases R with
      | nil => exact absurd hlt (by have : ([] : List Nat).length = 0 := rfl; omega)
      | cons a rest => exact ⟨a, rest, rfl⟩
    have hW := hW.dec
    have hxP : x ∈ P := by rw [hP]; simp
    have hrd := hW.src.at_.rd Q.length (I1.V x) (by rw [hP, List.getElem?_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
    obtain ⟨o, ho, ho1, ho2, ho3⟩ := hW.mid.pre.cellWcc hV (hW.red x hxP)
    have hmono : NM.L2.FixC (setT (putsT Q.reverse cur) fs1) cur := hfix.imp id fun q => by
      show NM.assoc cur (Q.reverse.map (fun v => (v, cur)) ++ fs1.c.t.wcc) = _
      rw [assoc_puts]; split
      · rfl
      · exact q
    obtain ⟨g1, g2⟩ := ho3 cur hc (.inl hmono)
    have hfr : Free (setT (putsT Q.reverse cur) fs1) x cur → Free fs1 x cur := fun q => by
      by_cases hx : x ∈ Q
      · exact hQ x hx
      · have e : NM.assoc x (setT (putsT Q.reverse cur) fs1).c.t.wcc = _ := assoc_puts (P := Q.reverse) (r := cur) (l := fs1.c.t.wcc) x
        unfold Free at q
        rw [e, ite_eq_right (by simpa using hx)] at q
        exact q
    refine wp_ev (a := I1.V x) (by exact hrd) (wp_ev (a := o) (by exact ho) (wp_popS (wp_seqI (fun vs s4 => ∃ ty3 a, vs = [o, a, slot4 b Q.length, b1, b, I1.V cur, I.V v] ∧
      WSt L T nn ty b N s.mem s.ffi I fs ty3 b1 s4 I1 (setT (putsT (x :: Q.reverse) cur) fs1) P ∧ Free fs1 x cur)
      (wp_ite (fun q => ?_) fun _ => wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_) ?_)))
    · obtain ⟨m', e1, e2⟩ := g2 q
      exact wp_upd (by exact e1) (wp_pure ⟨_, _, rfl, hW.step e2 hW.clk, hfr (.inl (ho2 q))⟩)
    · obtain ⟨e1, e2⟩ := g1 (Decidable.byContradiction q)
      exact wp_pure ⟨_, _, rfl, hW.step e2 hW.clk, hfr (.inr e1)⟩
    rintro vs s4 ⟨ty3, a, rfl, hW4, hx⟩
    refine wp_pure ⟨ty3, Q ++ [x], R, by rw [hP]; simp, ?_, by rw [List.reverse_append]; exact hW4, fun y hy => ?_⟩
    · rw [List.length_append, List.length_singleton, ← slot4_succ]; rfl
    · rcases List.mem_append.mp hy with hy | hy
      · exact hQ y hy
      · rw [List.mem_singleton.mp hy]; exact hx
  rintro vs s3 ⟨ty2, rfl, hW3, hf⟩
  have hex := hW3.mid.pre.toWcc hV (Q := []) (r := 0) (l := P.map (fun v => (v, cur)) ++ fs1.c.t.wcc) (fun x hx => nomatch hx)
    (fun k => by
      rw [ite_eq_right (fun e => nomatch e), assoc_puts]
      have e : NM.assoc k (setT (putsT P.reverse cur) fs1).c.t.wcc = _ := assoc_puts (P := P.reverse) (r := cur) (l := fs1.c.t.wcc) k
      rw [e]; simp only [List.mem_reverse])
    (fun p hp => hW3.mid.pre.cols.rwcc p (by
      show p ∈ P.reverse.map (fun v => (v, cur)) ++ fs1.c.t.wcc
      rw [List.map_reverse, List.mem_append, List.mem_reverse, ← List.mem_append]; exact hp))
    (fun _ _ _ q => q) (fun _ _ => rfl) rfl ⟨rfl, rfl⟩ rfl fun c v => by rw [ite_eq_right fun q => nomatch q.2]
  exact wp_st64 (by exact hW3.mid.pre.ss.2) (wp_pure ⟨cur, setT (putsT P cur) fs1, I1, ty2, ⟨hg hf, hc, rfl⟩, (hW3.mid.step hex).pop hV h.top⟩)

/-- **`whnf_core`** is the model's, given what `core_step` does. -/
theorem whnf_core_wp (hctx : CtxOK C Nm.prog Nm.exns) (hV : EnvN L) {N : Nat} (hK : CoreAt L T Sx nn N) : WhAt L T Sx nn N := by
  intro ty b s I fs v hl h hv
  dsimp only [Nm.l_whnf_core, Nm.s_whnf_core]
  obtain ⟨rr, t, hr, ht, -, -, -, -, kr⟩ := h.tag hv
  have hk : (rowD fs v).kind = rr.kind := by rw [NM.L2.rowD_of hr]
  refine wp_ev (a := t) (by exact ht) (wp_ite (fun q => wp_pure ?_) fun q => ?_)
  · exact ⟨v, fs, I, ty, ⟨runs_wh_val (by rw [hk]; exact kr.mp q), hv, rfl⟩, EStep.refl h⟩
  have hred : RedV fs v := ⟨hv, by rw [hk]; exact (Bool.not_eq_false _).mp fun e => q (kr.mpr e)⟩
  obtain ⟨o, ho, ho1, ho2, -⟩ := h.cellWcc hV hred
  refine wp_ev (a := o) (by exact ho) (wp_ite (fun q => ?_) fun q => wp_pure ?_)
  · rw [Fd_whnf_core_run hctx]
    exact wp_retS (wp_callC (N := N) (Nat.le_of_lt hl) (fun hl => whnf_core_run_wp (s := s.dec) hctx hV hK (Nat.le_of_lt hl) h.dec hv) fun w s' _ q => wp_pure q)
  · cases ha : NM.assoc v fs.c.t.wcc with
    | none => rw [ha] at ho1; exact absurd ho1 q
    | some r =>
      rw [ha] at ho1
      exact ⟨r, fs, I, ty, ⟨runs_wh_memo hred.2 ha, (h.cols.rwcc _ (assoc_in ha)).2, ho1⟩, EStep.refl h⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.whnf_core_wp
#print axioms ConPanqueque.Lift.Stores.EMid.push
#print axioms ConPanqueque.Lift.Stores.runs_wh_new
