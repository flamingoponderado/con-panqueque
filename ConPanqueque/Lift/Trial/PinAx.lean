import ConPanqueque.Lift.Trial.PinEq

/-!
# Trial: the admission of an axiom

`px_std_ok`, `px_trustc_ok`, `px_ofreduce_ok`: a nonzero answer is con-leche's `stdAxiomOk`, `trustCompilerOk`, `ofReduceAxOk`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche ConLeche.Model
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN NodesOK CtOK CtOK' kindOf NR)

variable {σ : Type}

/-- What the comparisons read. -/
structure PxCtx (C : Ctx) (m : W → W) (A : Atoms) (ns : Array NEnt) (I : IdMap) (nn nnm : Nat) (nl : Nat → List Name → Prop) (env : Env) : Prop where
  pin : PinC C m A ns I nn nnm nl
  view : CtView C m A ns I nn env nl
  nml : ∀ q ps, nl q ps → NmL C m A q ps
  uq : ∀ q ps ps', nl q ps → nl q ps' → ps = ps'
  bd : nnm ≤ 2 ^ 27
  nam : ∀ n ci, env.find? n = some ci → ci.toConstantVal.name = n
  inj : ∀ i j, i < nn → j < nn → I.N i = I.N j → i = j

/-- The record: its name, its parameters and its type. -/
structure PxRec (C : Ctx) (m : W → W) (A : Atoms) (ns : Array NEnt) (nn : Nat) (cv : ConstantVal) (c tn : Nat) (lpp nlp : W) (L : List W) : Prop where
  c27 : c < 2 ^ 27
  name : A.name c = cv.name
  ids : IdA C m lpp L
  len : nlp.toNat = L.length
  lps : nms A L = cv.levelParams
  t : tn < nn
  ty : absN A ns tn = cv.type

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {ns : Array NEnt} {I : IdMap} {nn nnm : Nat} {nl : Nat → List Name → Prop} {s : St σ} {env : Env}

/-- What `px_stored` has found. -/
def StoredV (C : Ctx) (m : W → W) (A : Atoms) (ns : Array NEnt) (I : IdMap) (nn : Nat) (nl : Nat → List Name → Prop) (env : Env) (a kd : W) (p : ConstantVal) : Prop :=
  ∃ ci w i, env.find? p.name = some ci ∧ nw (kindOf (some ci)) = kd ∧ ConstantVal.matchesPin ci.toConstantVal p = true ∧
      ld64 C m a = some (nw i) ∧ ld32 C m (98784247808 + nw i <<< (2 : Nat)) = some w ∧ RowV C m A ns I nn nl w ci

theorem PxCtx.stored (h : PxCtx C s.mem A ns I nn nnm nl env) {a k kd : W} {p : ConstantVal} (hr : (300647841792 + k <<< (4 : Nat), p) ∈ cvPins) (ha : (a, p.name) ∈ pinCells)
    (hkd : kd ≠ 0) {α : Type} {kk : W → PM σ α} {Q : α → St σ → Prop} {s1 : St σ} (m1 : s1.mem = s.mem) (f1 : s1.ffi = s.ffi)
    (h0 : ∀ s2, s2.mem = s.mem → s2.ffi = s.ffi → wp (kk 0) Q X s2)
    (h1 : ∀ r s2, r ≠ 0 → s2.mem = s.mem → s2.ffi = s.ffi → StoredV C s.mem A ns I nn nl env a kd p → wp (kk r) Q X s2) :
    wp (PM.call (Nm.l_px_stored C a kd k) kk PM.throw) Q X s1 := by
  have q := stored_wp (X := X) (s := s1.dec) (a := a) (k := k) (kd := kd) (p := p) (A := A) (ns := ns) (I := I) (nn := nn) (nnm := nnm) (nl := nl) (env := env)
    (by show PinRow C s1.mem _ _ _ _ _ _ _ _; rw [m1]; exact h.pin.row _ _ hr) (by show CtView C s1.mem _ _ _ _ _ _; rw [m1]; exact h.view)
    (by show ∃ i, i < nnm ∧ ld64 C s1.mem a = _ ∧ _; rw [m1]; exact h.pin.cell _ _ ha) h.uq h.bd hkd h.nam h.inj
  refine wp_call (q.imp (fun r s2 ⟨g1, g2, g3⟩ => ?_) fun _ _ _ x => wp_throw x)
  have g1 : s2.mem = s.mem := g1.trans m1
  have g2 : s2.ffi = s.ffi := g2.trans f1
  by_cases e : r = 0
  · rw [e]; exact h0 s2 g1 g2
  · refine h1 r s2 e g1 g2 ?_
    have := g3 e
    rw [show s1.dec.mem = s.mem from m1] at this
    exact this

theorem PxCtx.matches (h : PxCtx C s.mem A ns I nn nnm nl env) {cv p : ConstantVal} {c tn : Nat} {lpp nlp k : W} {L : List W} (hR : PxRec C s.mem A ns nn cv c tn lpp nlp L)
    (hr : (300647841792 + k <<< (4 : Nat), p) ∈ cvPins) (hpl : p.levelParams.length < 2 ^ 32) {s1 : St σ} (m1 : s1.mem = s.mem) (f1 : s1.ffi = s.ffi) :
    wp (Nm.l_px_matches C (nw c) lpp nlp (I.N tn) k) (PureP s fun r => r ≠ 0 → ConstantVal.matchesPin cv p = true) X s1 := by
  refine (matches_wp (X := X) (s := s1) (k := k) (p := p) (cv := cv) (A := A) (ns := ns) (I := I) (nn := nn) (nnm := nnm) (nl := nl) (by rw [m1]; exact h.pin.row _ _ hr)
    (by rw [m1]; exact h.nml) h.bd hR.c27 hR.name (by rw [m1]; exact hR.ids) hR.len hR.lps hpl hR.t hR.ty h.inj).imp (fun r s2 ⟨g1, g2, g3⟩ => ⟨g1.trans m1, g2.trans f1, g3⟩) fun _ _ _ x => x

theorem PxCtx.callM (h : PxCtx C s.mem A ns I nn nnm nl env) {cv p : ConstantVal} {c tn : Nat} {lpp nlp k : W} {L : List W} (hR : PxRec C s.mem A ns nn cv c tn lpp nlp L)
    (hr : (300647841792 + k <<< (4 : Nat), p) ∈ cvPins) (hpl : p.levelParams.length < 2 ^ 32) {Q : SR → St σ → Prop} {s1 : St σ} (m1 : s1.mem = s.mem) (f1 : s1.ffi = s.ffi)
    (hQ : ∀ r s2, s2.mem = s.mem → s2.ffi = s.ffi → (r ≠ 0 → ConstantVal.matchesPin cv p = true) → Q (SR.retv r) s2) :
    wp (PM.call (Nm.l_px_matches C (nw c) lpp nlp (I.N tn) k) (fun w => PM.pure (SR.retv w)) PM.throw) Q X s1 :=
  wp_call ((h.matches (X := X) (s1 := s1.dec) hR hr hpl m1 f1).imp (fun r s2 ⟨g1, g2, g3⟩ => wp_pure (hQ r s2 g1 g2 g3)) fun _ _ _ x => wp_throw x)

/-- A name's cell against the record's name. -/
theorem PxCtx.isName (h : PxCtx C s.mem A ns I nn nnm nl env) {cv : ConstantVal} {c tn : Nat} {lpp nlp : W} {L : List W} (hR : PxRec C s.mem A ns nn cv c tn lpp nlp L) {a : W} {n : Name}
    (ha : (a, n) ∈ pinCells) : ∃ v, ld64 C s.mem a = some v ∧ (nw c = v → cv.name = n) := by
  obtain ⟨i, i1, i2, i3⟩ := h.pin.cell _ _ ha
  have := h.bd
  have := hR.c27
  exact ⟨_, i2, fun e => by rw [← hR.name, nw_inj (by omega) (by omega) e, i3]⟩

/-- `Eq`'s row. -/
theorem PxCtx.eqRow (h : PxCtx C s.mem A ns I nn nnm nl env) : ∃ v w k, ld64 C s.mem 68719477992 = some v ∧ ld32 C s.mem (98784247808 + v <<< (2 : Nat)) = some w ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat)) = some k ∧
    (k ≠ 0 → (env.find? eqName).isSome = true) := by
  obtain ⟨i, i1, i2, i3⟩ := h.pin.cell 68719477992 eqName (by simp [pinCells])
  obtain ⟨w, w1, w2, -⟩ := h.view i (by have := h.bd; omega)
  refine ⟨_, w, _, i2, w1, w2, fun e => ?_⟩
  rw [i3] at e
  cases z : env.find? eqName with
  | none => rw [z] at e; exact absurd rfl e
  | some _ => rfl

theorem StoredV.ind {m : W → W} {a : W} {p : ConstantVal} (h : StoredV C m A ns I nn nl env a 4 p) : ∃ cv caps, env.find? p.name = some (.indInfo cv caps) ∧ ConstantVal.matchesPin cv p = true := by
  obtain ⟨ci, _, _, h1, h2, h3, -⟩ := h
  cases ci <;> first | exact ⟨_, _, h1, h3⟩ | exact absurd h2 (by simp only [kindOf]; decide)

theorem StoredV.ax {m : W → W} {a : W} {p : ConstantVal} (h : StoredV C m A ns I nn nl env a 1 p) : ∃ cv, env.find? p.name = some (.axiomInfo cv) ∧ ConstantVal.matchesPin cv p = true := by
  obtain ⟨ci, _, _, h1, h2, h3, -⟩ := h
  cases ci <;> first | exact ⟨_, h1, h3⟩ | exact absurd h2 (by simp only [kindOf]; decide)

theorem StoredV.ctor {m : W → W} {a : W} {p : ConstantVal} (h : StoredV C m A ns I nn nl env a 5 p) : ∃ cv np nf ind v w, env.find? p.name = some (.ctorInfo cv np nf ind) ∧ ConstantVal.matchesPin cv p = true ∧
    ld64 C m a = some v ∧ ld32 C m (98784247808 + v <<< (2 : Nat)) = some w ∧ np < 2 ^ 32 ∧ nf < 2 ^ 32 ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 36) = some (nw np) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 40) = some (nw nf) := by
  obtain ⟨ci, w, i, h1, h2, h3, h4, h5, h6⟩ := h
  cases ci <;> first | exact ⟨_, _, _, _, _, w, h1, h3, h4, h5, h6.ctor _ _ _ _ rfl⟩ | exact absurd h2 (by simp only [kindOf]; decide)

theorem StoredV.recr {m : W → W} {a : W} {p : ConstantVal} (h : StoredV C m A ns I nn nl env a 6 p) : ∃ cv mi rp k rs v w, env.find? p.name = some (.recInfo cv mi rp k rs) ∧ ConstantVal.matchesPin cv p = true ∧
    ld64 C m a = some v ∧ ld32 C m (98784247808 + v <<< (2 : Nat)) = some w ∧ mi < 2 ^ 32 ∧ rp < 2 ^ 32 ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 48) = some (nw mi) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 52) = some (nw rp) := by
  obtain ⟨ci, w, i, h1, h2, h3, h4, h5, h6⟩ := h
  cases ci <;> first | exact ⟨_, _, _, _, _, _, w, h1, h3, h4, h5, h6.recr _ _ _ _ _ rfl⟩ | exact absurd h2 (by simp only [kindOf]; decide)

theorem nw_lit {n k : Nat} (hn : n < 2 ^ 32) (hk : k < 2 ^ 32) (h : ¬ nw n ≠ nw k) : n = k := nw_inj hn hk (Classical.byContradiction h)

variable {cv : ConstantVal} {c tn : Nat} {lpp nlp : W} {L : List W}

/-- **`px_trustc_ok`.** -/
theorem trustc_wp (h : PxCtx C s.mem A ns I nn nnm nl env) (hR : PxRec C s.mem A ns nn cv c tn lpp nlp L) :
    wp (Nm.l_px_trustc_ok C (nw c) lpp nlp (I.N tn)) (PureP s fun r => r ≠ 0 → trustCompilerOk env cv = true) X s := by
  dsimp only [Nm.l_px_trustc_ok, Nm.s_px_trustc_ok]
  refine wp_retS (h.stored (p := trueCvA) (List.mem_of_getElem? (i := 8) rfl) (by simp [pinCells, trueCvA]) (by decide) rfl rfl (fun s1 m1 f1 => wp_pure ⟨m1, f1, fun x => absurd rfl x⟩) fun r s1 hr m1 f1 g1 => ?_)
  rw [ite_eq_right hr]
  refine wp_popS (wp_seqS (h.stored (p := trueIntroCvA) (List.mem_of_getElem? (i := 9) rfl) (by simp [pinCells, trueIntroCvA]) (by decide) m1 f1 (fun s2 m2 f2 => wp_pure ?_) fun r s2 hr m2 f2 g2 => wp_pure ?_))
  · show wp _ _ _ _
    exact wp_pure ⟨m2, f2, fun x => absurd rfl x⟩
  show wp _ _ _ _
  nrm
  rw [ite_eq_right hr]
  obtain ⟨cv1, _, a1, a2⟩ := g1.ind
  obtain ⟨cv2, np, nf, ind, v, w, b1, b2, b3, b4, b5, b6, b7, b8⟩ := g2.ctor
  refine wp_ev (a := v) (by show ld64 C s2.mem _ = _; rw [m2]; exact b3) (wp_ev (a := w) (by show ld32 C s2.mem _ = _; rw [m2]; exact b4) (wp_ev (a := nw np) (by show ld32 C s2.mem _ = _; rw [m2]; exact b7)
    (wp_ite (fun _ => wp_pure ⟨m2, f2, fun x => absurd rfl x⟩) fun e1 => wp_ev (a := w) (by show ld32 C s2.mem _ = _; rw [m2]; exact b4) (wp_ev (a := nw nf) (by show ld32 C s2.mem _ = _; rw [m2]; exact b8)
    (wp_ite (fun _ => wp_pure ⟨m2, f2, fun x => absurd rfl x⟩) fun e2 => h.callM (p := trustCompilerA) hR (List.mem_of_getElem? (i := 10) rfl) (by decide) m2 f2 fun r s3 m3 f3 g3 => ⟨m3, f3, fun z => ?_⟩)))))
  obtain rfl := nw_lit b5 (k := 0) (by decide) e1
  obtain rfl := nw_lit b6 (k := 0) (by decide) e2
  unfold trustCompilerOk
  rw [show trueName = trueCvA.name from rfl, a1, show trueIntroName = trueIntroCvA.name from rfl, b1]
  simp [a2, b2, g3 z]

/-- **`px_std_ok`.** -/
theorem std_wp (h : PxCtx C s.mem A ns I nn nnm nl env) (hR : PxRec C s.mem A ns nn cv c tn lpp nlp L) :
    wp (Nm.l_px_std_ok C (nw c) lpp nlp (I.N tn)) (PureP s fun r => r ≠ 0 → stdAxiomOk env cv = true) X s := by
  have rd64 : ∀ {s' : St σ} {a v : W}, s'.mem = s.mem → ld64 C s.mem a = some v → ld64 C s'.mem a = some v := fun e x => by rw [e]; exact x
  have rd32 : ∀ {s' : St σ} {a v : W}, s'.mem = s.mem → ld32 C s.mem a = some v → ld32 C s'.mem a = some v := fun e x => by rw [e]; exact x
  obtain ⟨vp, p1, p2⟩ := h.isName hR (a := 300647710816) (n := propextName) (by simp [pinCells])
  obtain ⟨vc, c1, c2⟩ := h.isName hR (a := 300647710832) (n := choiceName) (by simp [pinCells])
  obtain ⟨ve, we, ke, e1, e2, e3, e4⟩ := h.eqRow
  dsimp only [Nm.l_px_std_ok, Nm.s_px_std_ok]
  refine wp_ev p1 (wp_retS (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure ?_)))
  · refine wp_ev e1 (wp_ev e2 (wp_ev e3 (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun x => absurd rfl x⟩) fun k0 => ?_)))
    refine h.stored (p := iffA.toConstantVal) (List.mem_of_getElem? (i := 0) rfl) (by simp [pinCells, iffA, ConstantInfo.toConstantVal]) (by decide) rfl rfl (fun s1 m1 f1 => wp_pure ⟨m1, f1, fun x => absurd rfl x⟩) fun r s1 hr m1 f1 g1 => ?_
    rw [ite_eq_right hr]
    refine wp_popS (wp_seqS (h.stored (p := iffIntroA.toConstantVal) (List.mem_of_getElem? (i := 1) rfl) (by simp [pinCells, iffIntroA, ConstantInfo.toConstantVal]) (by decide) m1 f1 (fun s2 m2 f2 => wp_pure ?_) fun r s2 hr m2 f2 g2 => wp_pure ?_))
    · show wp _ _ _ _
      exact wp_pure ⟨m2, f2, fun x => absurd rfl x⟩
    show wp _ _ _ _
    nrm
    rw [ite_eq_right hr]
    obtain ⟨cv1, _, a1, a2⟩ := g1.ind
    obtain ⟨cv2, np, nf, ind, v, w, b1, b2, b3, b4, b5, b6, b7, b8⟩ := g2.ctor
    refine wp_ev (rd64 m2 b3) (wp_ev (rd32 m2 b4) (wp_ev (rd32 m2 b7) (wp_ite (fun _ => wp_pure ⟨m2, f2, fun x => absurd rfl x⟩) fun e1 => wp_ev (rd32 m2 b4) (wp_ev (rd32 m2 b8)
      (wp_ite (fun _ => wp_pure ⟨m2, f2, fun x => absurd rfl x⟩) fun e2 => wp_seqS (h.stored (p := iffRecA.toConstantVal) (List.mem_of_getElem? (i := 2) rfl) (by simp [pinCells, iffRecA, ConstantInfo.toConstantVal]) (by decide) m2 f2
        (fun s3 m3 f3 => wp_pure ?_) fun r s3 hr m3 f3 g3 => wp_pure ?_))))))
    · show wp _ _ _ _
      exact wp_pure ⟨m3, f3, fun x => absurd rfl x⟩
    show wp _ _ _ _
    nrm
    rw [ite_eq_right hr]
    obtain ⟨cv3, mi, rp, k, rs, v', w', d1, d2, d3, d4, d5, d6, d7, d8⟩ := g3.recr
    refine wp_ev (rd64 m3 d3) (wp_ev (rd32 m3 d4) (wp_ev (rd32 m3 d7) (wp_ite (fun _ => wp_pure ⟨m3, f3, fun x => absurd rfl x⟩) fun e3 => wp_ev (rd32 m3 d4) (wp_ev (rd32 m3 d8)
      (wp_ite (fun _ => wp_pure ⟨m3, f3, fun x => absurd rfl x⟩) fun e4' => h.callM (p := propextA) hR (List.mem_of_getElem? (i := 3) rfl) (by decide) m3 f3 fun r s4 m4 f4 g4 => ⟨m4, f4, fun z => ?_⟩)))))
    obtain rfl := nw_lit b5 (k := 2) (by decide) e1
    obtain rfl := nw_lit b6 (k := 2) (by decide) e2
    obtain rfl := nw_lit d5 (k := 4) (by decide) e3
    obtain rfl := nw_lit d6 (k := 4) (by decide) e4'
    unfold stdAxiomOk
    rw [ite_eq_left (p2 q), show iffName = iffA.toConstantVal.name from rfl, a1, show iffIntroName = iffIntroA.toConstantVal.name from rfl, b1, show iffRecName = iffRecA.toConstantVal.name from rfl, d1]
    simp [a2, b2, d2, g4 z, e4 k0]
  show wp _ _ _ _
  nrm
  refine wp_ev c1 (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure (show wp _ _ _ _ from wp_pure ⟨rfl, rfl, fun x => absurd rfl x⟩)))
  refine h.stored (p := nonemptyA.toConstantVal) (List.mem_of_getElem? (i := 4) rfl) (by simp [pinCells, nonemptyA, ConstantInfo.toConstantVal]) (by decide) rfl rfl (fun s1 m1 f1 => wp_pure ⟨m1, f1, fun x => absurd rfl x⟩) fun r s1 hr m1 f1 g1 => ?_
  rw [ite_eq_right hr]
  refine wp_popS (wp_seqS (h.stored (p := nonemptyIntroA.toConstantVal) (List.mem_of_getElem? (i := 5) rfl) (by simp [pinCells, nonemptyIntroA, ConstantInfo.toConstantVal]) (by decide) m1 f1 (fun s2 m2 f2 => wp_pure ?_) fun r s2 hr m2 f2 g2 => wp_pure ?_))
  · show wp _ _ _ _
    exact wp_pure ⟨m2, f2, fun x => absurd rfl x⟩
  show wp _ _ _ _
  nrm
  rw [ite_eq_right hr]
  obtain ⟨cv1, _, a1, a2⟩ := g1.ind
  obtain ⟨cv2, np, nf, ind, v, w, b1, b2, b3, b4, b5, b6, b7, b8⟩ := g2.ctor
  refine wp_ev (rd64 m2 b3) (wp_ev (rd32 m2 b4) (wp_ev (rd32 m2 b7) (wp_ite (fun _ => wp_pure ⟨m2, f2, fun x => absurd rfl x⟩) fun e1 => wp_ev (rd32 m2 b4) (wp_ev (rd32 m2 b8)
    (wp_ite (fun _ => wp_pure ⟨m2, f2, fun x => absurd rfl x⟩) fun e2 => wp_seqS (h.stored (p := nonemptyRecA.toConstantVal) (List.mem_of_getElem? (i := 6) rfl) (by simp [pinCells, nonemptyRecA, ConstantInfo.toConstantVal]) (by decide) m2 f2
      (fun s3 m3 f3 => wp_pure ?_) fun r s3 hr m3 f3 g3 => wp_pure ?_))))))
  · show wp _ _ _ _
    exact wp_pure ⟨m3, f3, fun x => absurd rfl x⟩
  show wp _ _ _ _
  nrm
  rw [ite_eq_right hr]
  obtain ⟨cv3, mi, rp, k, rs, v', w', d1, d2, d3, d4, d5, d6, d7, d8⟩ := g3.recr
  refine wp_ev (rd64 m3 d3) (wp_ev (rd32 m3 d4) (wp_ev (rd32 m3 d7) (wp_ite (fun _ => wp_pure ⟨m3, f3, fun x => absurd rfl x⟩) fun e3 => wp_ev (rd32 m3 d4) (wp_ev (rd32 m3 d8)
    (wp_ite (fun _ => wp_pure ⟨m3, f3, fun x => absurd rfl x⟩) fun e4' => h.callM (p := choiceA) hR (List.mem_of_getElem? (i := 7) rfl) (by decide) m3 f3 fun r s4 m4 f4 g4 => ⟨m4, f4, fun z => ?_⟩)))))
  obtain rfl := nw_lit b5 (k := 1) (by decide) e1
  obtain rfl := nw_lit b6 (k := 1) (by decide) e2
  obtain rfl := nw_lit d5 (k := 3) (by decide) e3
  obtain rfl := nw_lit d6 (k := 3) (by decide) e4'
  unfold stdAxiomOk
  rw [ite_eq_right (by rw [c2 q]; decide), ite_eq_left (c2 q), show nonemptyName = nonemptyA.toConstantVal.name from rfl, a1, show nonemptyIntroName = nonemptyIntroA.toConstantVal.name from rfl, b1,
    show nonemptyRecName = nonemptyRecA.toConstantVal.name from rfl, d1]
  simp [a2, b2, d2, g4 z]

/-- **`px_elem_ok`.** -/
theorem elem_wp (h : PxCtx C s.mem A ns I nn nnm nl env) (a : W) {s0 : St σ} (m0 : s0.mem = s.mem) (f0 : s0.ffi = s.ffi) :
    wp (Nm.l_px_elem_ok C a) (PureP s fun r => r ≠ 0 → reduceElemOk env (if a = 0 then reduceBoolName else reduceNatName) = true) X s0 := by
  dsimp only [Nm.l_px_elem_ok, Nm.s_px_elem_ok]
  refine wp_ite (fun e => wp_retS ?_) fun e => wp_retS ?_
  · refine h.stored (p := boolCvA) (List.mem_of_getElem? (i := 11) rfl) (by simp [pinCells, boolCvA]) (by decide) m0 f0 (fun s1 m1 f1 => wp_pure ⟨m1, f1, fun x => absurd rfl x⟩) fun r s1 hr m1 f1 g1 => wp_pure ⟨m1, f1, fun _ => ?_⟩
    obtain ⟨cv1, _, a1, a2⟩ := g1.ind
    unfold reduceElemOk
    rw [ite_eq_left e, ite_eq_right (by decide), show boolName = boolCvA.name from rfl, a1]; exact a2
  · refine h.stored (p := natA.toConstantVal) (List.mem_of_getElem? (i := 16) rfl) (by simp [pinCells, natA, ConstantInfo.toConstantVal]) (by decide) m0 f0 (fun s1 m1 f1 => wp_pure ⟨m1, f1, fun x => absurd rfl x⟩) fun r s1 hr m1 f1 g1 => wp_pure ⟨m1, f1, fun _ => ?_⟩
    obtain ⟨cv1, _, a1, a2⟩ := g1.ind
    unfold reduceElemOk
    rw [ite_eq_right e, ite_eq_left rfl, show natName = natA.toConstantVal.name from rfl, a1]; exact a2

/-- **`px_ofreduce_ok`.** -/
theorem ofred_wp (h : PxCtx C s.mem A ns I nn nnm nl env) (hR : PxRec C s.mem A ns nn cv c tn lpp nlp L)
    (hcn : ∀ v, ld64 C s.mem 300647710936 = some v → nw c = v ∨ cv.name = ofReduceBoolName) :
    wp (Nm.l_px_ofreduce_ok C (nw c) lpp nlp (I.N tn)) (PureP s fun r => r ≠ 0 → ofReduceAxOk env cv = true) X s := by
  obtain ⟨vp, p1, p2⟩ := h.isName hR (a := 300647710936) (n := ofReduceNatName) (by simp [pinCells])
  obtain ⟨ve, we, ke, e1, e2, e3, e4⟩ := h.eqRow
  dsimp only [Nm.l_px_ofreduce_ok, Nm.s_px_ofreduce_ok]
  refine wp_ev p1 (wp_retS (wp_seqI (fun vs s' => s' = s ∧ ∃ f : W, vs = [f, nw c, lpp, nlp, I.N tn] ∧ ((f = 0 ∧ cv.name = ofReduceBoolName) ∨ (f = 1 ∧ cv.name = ofReduceNatName)))
    (wp_ite (fun e => wp_pure ⟨rfl, 1, rfl, .inr ⟨rfl, p2 e⟩⟩) fun e => wp_pure ⟨rfl, 0, rfl, .inl ⟨rfl, (hcn _ p1).resolve_left e⟩⟩) ?_))
  rintro vs s ⟨rfl, f, rfl, hf⟩
  nrm
  refine wp_ev e1 (wp_ev e2 (wp_ev e3 (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun x => absurd rfl x⟩) fun k0 => ?_)))
  refine wp_call ((elem_wp h f (s0 := s.dec) rfl rfl).imp (fun r s1 ⟨m1, f1, g1⟩ => ?_) fun _ _ _ x => wp_throw x)
  refine wp_ite (fun _ => wp_pure ⟨m1, f1, fun x => absurd rfl x⟩) fun hr => ?_
  have g1 := g1 hr
  refine wp_popS (wp_seqS ?_)
  rcases hf with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · rw [ite_eq_left rfl]
    refine h.stored (p := reduceBoolCvA) (List.mem_of_getElem? (i := 13) rfl) (by simp [pinCells, reduceBoolCvA, reduceOpRaw]) (by decide) m1 f1 (fun s2 m2 f2 => wp_pure (show wp _ _ _ _ from wp_pure ⟨m2, f2, fun x => absurd rfl x⟩)) fun r s2 hr m2 f2 g2 => wp_pure ?_
    show wp _ _ _ _
    nrm
    rw [ite_eq_right hr]
    refine h.callM (p := ofReduceBoolA) hR (List.mem_of_getElem? (i := 15) rfl) (by decide) m2 f2 fun r s4 m4 f4 g4 => ⟨m4, f4, fun z => ?_⟩
    obtain ⟨cv1, a1, a2⟩ := g2.ax
    have g5 : reduceStoredOk env (ofReduceOp ofReduceBoolName) = true := by
      unfold reduceStoredOk; rw [show ofReduceOp ofReduceBoolName = reduceBoolCvA.name from rfl, a1]; exact a2
    show ((env.find? eqName).isSome && reduceElemOk env (ofReduceOp cv.name) && reduceStoredOk env (ofReduceOp cv.name) && ConstantVal.matchesPin cv (ofReducePinA cv.name)) = true
    rw [hn, g5, show (env.find? eqName).isSome = true from e4 k0, show reduceElemOk env (ofReduceOp ofReduceBoolName) = true from g1]; exact g4 z
  · rw [ite_eq_right (by decide)]
    refine h.stored (p := reduceNatCvA) (List.mem_of_getElem? (i := 12) rfl) (by simp [pinCells, reduceNatCvA, reduceOpRaw]) (by decide) m1 f1 (fun s2 m2 f2 => wp_pure (show wp _ _ _ _ from wp_pure ⟨m2, f2, fun x => absurd rfl x⟩)) fun r s2 hr m2 f2 g2 => wp_pure ?_
    show wp _ _ _ _
    nrm
    rw [ite_eq_right hr]
    refine h.callM (p := ofReduceNatA) hR (List.mem_of_getElem? (i := 14) rfl) (by decide) m2 f2 fun r s4 m4 f4 g4 => ⟨m4, f4, fun z => ?_⟩
    obtain ⟨cv1, a1, a2⟩ := g2.ax
    have g5 : reduceStoredOk env (ofReduceOp ofReduceNatName) = true := by
      unfold reduceStoredOk; rw [show ofReduceOp ofReduceNatName = reduceNatCvA.name from rfl, a1]; exact a2
    show ((env.find? eqName).isSome && reduceElemOk env (ofReduceOp cv.name) && reduceStoredOk env (ofReduceOp cv.name) && ConstantVal.matchesPin cv (ofReducePinA cv.name)) = true
    rw [hn, g5, show (env.find? eqName).isSome = true from e4 k0, show reduceElemOk env (ofReduceOp ofReduceNatName) = true from g1]; exact g4 z
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.trustc_wp
#print axioms ConPanqueque.Lift.Front.std_wp
#print axioms ConPanqueque.Lift.Front.ofred_wp
