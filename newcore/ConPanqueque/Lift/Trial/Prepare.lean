import ConPanqueque.Lift.Trial.EtaResc

/-!
# Trial: `major_to_ctor` and `prepare_major`

**`mtc_wp`**: `major_to_ctor` is the model's `majorToCtor2`.  **`prepAt_of`**: `prepare_major` is `prepareMajor2`; cheap inference, conversion, `is_proof`,
`major_is_proof` and `lit_to_ctor` are contracts.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FCell AtomOps Atoms VRec K VOK rowD Orc6 LitOps RuleEnt whnf2 whnfCore2 peekCtor2 isCtorApp2 isNatSucc2 rescuePlan rescueK2 rescueEta2 majorToCtor2 litToCtor2
  prepareMajor2)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {io : NM.L2.InstOps} {li : LitOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop} {O : Nat × Nat → Orc6} {Pm : Nat × Nat → Nat → Nat → K Nat}
  {Wh : Nat × Nat → Nat → K Nat} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-! ### `major_to_ctor` -/

/-- After `peek_ctor`. -/
def mtcRest (o : Orc6) (wh : Nat → K Nat) (c major : Nat) : K Nat :=
  K.read (fun s => (isCtorApp2 s major, rescuePlan s c)) >>= fun q => bif q.1 then pure major else match q.2 with
    | none => pure major
    | some (true, ctor, t) => rescueK2 o wh major ctor t
    | some (false, ctor, t) => rescueEta2 o wh major ctor t

theorem mtc_cut (o : Orc6) (wc wh : Nat → K Nat) (c m : Nat) : majorToCtor2 o wc wh c m = peekCtor2 wc m >>= fun major => mtcRest o wh c major := rfl

theorem runs_mtc_ctor {c major : Nat} (h : isCtorApp2 fs major = true) : Runs (fun i => mtcRest (O i) (Wh i) c major) fs major fs :=
  (Runs.pure major fs).eq fun i => by unfold mtcRest; rw [read_bind, h]; rfl

theorem runs_mtc_none {c major : Nat} (h : rescuePlan fs c = none) : Runs (fun i => mtcRest (O i) (Wh i) c major) fs major fs :=
  (Runs.pure major fs).eq fun i => by unfold mtcRest; rw [read_bind, h]; cases isCtorApp2 fs major <;> rfl

theorem runs_mtc_plan {c major ctor t r : Nat} {k : Bool} {fs' : NM.L2.State} (h1 : isCtorApp2 fs major = false) (h2 : rescuePlan fs c = some (k, ctor, t))
    (h : Runs (fun i => bif k then rescueK2 (O i) (Wh i) major ctor t else rescueEta2 (O i) (Wh i) major ctor t) fs r fs') :
    Runs (fun i => mtcRest (O i) (Wh i) c major) fs r fs' :=
  h.eq fun i => by unfold mtcRest; rw [read_bind, h1, h2]; cases k <;> rfl

theorem Fd_mtc (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [109, 97, 106, 111, 114, 95, 116, 111, 95, 99, 116, 111, 114]) [a0, a1] = Nm.l_major_to_ctor C a0 a1 := by
  unfold Fd; rw [Nm.F_major_to_ctor h]; rfl

set_option maxHeartbeats 2000000 in
/-- **`major_to_ctor`** is `majorToCtor2`. -/
theorem mtc_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hCt : CtRd L T nn) (hRc : RecRd L T nn IP) (hCr : CtorRd L T nn) (hMj : MjRd L T nn) {N : Nat} (hW : WhAt L T Sx nn N) (hWn : WnAt L T Sx nn N)
    (hInf : InferAt L T O nn N) (hCv : ConvAt L T O nn N) (hPf : PrfAt L T O nn N) (hWh : ∀ i v, Wh i v = whnf2 ops (Sx i.1) i.2 v)
    (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {c m0 : Nat} (hc : c < 2 ^ 27) (hk6 : (fs.ct c).kind = 6) (hm0 : VOK fs m0) :
    wp (Fd C Nm.prog (nm [109, 97, 106, 111, 114, 95, 116, 111, 95, 99, 116, 111, 114]) [nw c, I.V m0]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m0) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  rw [Fd_mtc hctx]
  dsimp only [Nm.l_major_to_ctor, Nm.s_major_to_ctor]
  refine wp_retS (wp_seqS ?_)
  rw [Fd_peek hctx]
  refine wp_callC (N := N) hN (fun _ => peek_ctor_wp hctx hCt hW (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hm0) ?_
  rintro _ s1 hc1 ⟨major, fs1, I1, ty1, ⟨p1, hm, rfl⟩, p3⟩
  have p3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := p3
  have ect : fs1.ct = fs.ct := p3.le.ct
  have hk6 : (fs1.ct c).kind = 6 := by rw [ect]; exact hk6
  have run : ∀ {r fs'}, Runs (fun i => mtcRest (O i) (Wh i) c major) fs1 r fs' →
      Runs (fun i => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m0) fs r fs' := fun q =>
    p1.bind (g := fun i major => mtcRest (O i) (Wh i) c major) q
  have ret : ∀ {s' : St σ}, s'.mem = s1.mem → s'.ffi = s1.ffi → Runs (fun i => mtcRest (O i) (Wh i) c major) fs1 major fs1 →
      ERes L T nn ty b s.mem s.ffi I fs
        (fun r fs' I' => Runs (fun i => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m0) fs r fs' ∧ VOK fs' r ∧ I1.V major = I'.V r) s' :=
    fun e1 e2 q => ⟨major, fs1, I1, ty1, ⟨run q, hm, rfl⟩, p3.at e1 e2⟩
  refine wp_pure (wp_seqS (wp_callC (N := N) hc1 (fun _ => is_ctor_app_wp hCt p3.pre.dec hm) ?_))
  rintro x s2 hc2 ⟨rfl, hx⟩
  refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure (ret rfl rfl (runs_mtc_ctor ?_))
  case refine_2 =>
    cases z : isCtorApp2 fs1 major with
    | true => rfl
    | false => exact absurd (hx.mpr z) q
  have hca := hx.mp q
  clear q hx
  have hp := p3.pre.dec
  obtain ⟨p, rl, -, -, -, -, b5, hrow⟩ := hRc _ _ _ _ _ c hp hc hk6
  obtain ⟨⟨w, r1, -, -, -, r5, r6, -, -, fl, f1, f2⟩, -, hrules⟩ := hrow _ _ _ _ _ hp rfl
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := nw (fs1.ct c).rules.length) (by exact r6) (wp_ite (fun q => wp_pure (ret rfl rfl (runs_mtc_none ?_))) fun q => ?_))
  · unfold rescuePlan
    split
    · rename_i re hre; exact absurd (by rw [hre]; rfl) q
    · rfl
  have hl1 : (fs1.ct c).rules.length = 1 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
  clear q
  obtain ⟨re, hre⟩ : ∃ re, (fs1.ct c).rules = [re] := List.length_eq_one_iff.mp hl1
  obtain ⟨hR, -⟩ := hrules 0 re (by rw [hre]; rfl)
  rw [show rl + BitVec.ofNat 64 0 = rl from BitVec.add_zero rl] at hR
  have hcj := hR.ctorLt
  have hP : rescuePlan fs1 c = if (fs1.ct re.ctor).kind = 5 ∧ (fs1.ct (fs1.ct re.ctor).induct).kind = 4 then
      if (fs1.ct c).isk = true then some (true, re.ctor, (fs1.ct re.ctor).induct)
      else bif etaTest fs1 re.ctor (fs1.ct re.ctor).induct then some (false, re.ctor, (fs1.ct re.ctor).induct) else none else none := by
    unfold rescuePlan etaTest
    rw [hre]
    dsimp only
    cases (fs1.ct (fs1.ct re.ctor).induct).tbl with
    | none => rfl
    | some p =>
      dsimp only
      by_cases e : (fs1.ct (fs1.ct re.ctor).induct).eta = true ∧ fs1.atoms.name p.1 = fs1.atoms.name re.ctor ∧ (fs1.ct re.ctor).lps = (fs1.ct (fs1.ct re.ctor).induct).lps
      · rw [ite_eq_left e, decide_eq_true e]; rfl
      · rw [ite_eq_right e, decide_eq_false e]; rfl
  obtain ⟨wj, k1, k2, k3, -⟩ := hCt.row _ _ _ _ _ re.ctor hp hcj
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := rl) (by exact r5) (wp_ev (a := nw re.ctor) (by exact hR.ctor) (wp_ev (a := wj) (by exact k1)
    (wp_ev (a := nw (fs1.ct re.ctor).kind) (by exact k2) (wp_ite (fun q => wp_pure (ret rfl rfl (runs_mtc_none ?_))) fun q => ?_)))))
  · rw [hP]; exact ite_eq_right fun z => q (by rw [z.1]; rfl)
  have hk5 : (fs1.ct re.ctor).kind = 5 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
  clear q
  obtain ⟨pj, -, d2, hrowj⟩ := hCr _ _ _ _ _ re.ctor hp hcj hk5
  obtain ⟨⟨wj', i1, -, i3, -⟩, -⟩ := hrowj _ _ _ _ _ hp rfl
  obtain ⟨wt, t1, t2, t3, -⟩ := hCt.row _ _ _ _ _ (fs1.ct re.ctor).induct hp d2
  refine wp_ev (a := wj') (by exact i1) (wp_ev (a := nw (fs1.ct re.ctor).induct) (by exact i3) (wp_ev (a := wt) (by exact t1)
    (wp_ev (a := nw (fs1.ct (fs1.ct re.ctor).induct).kind) (by exact t2) (wp_ite (fun q => wp_pure (ret rfl rfl (runs_mtc_none ?_))) fun q => ?_))))
  · rw [hP]; exact ite_eq_right fun z => q (by rw [z.2]; rfl)
  have hk4 : (fs1.ct (fs1.ct re.ctor).induct).kind = 4 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
  clear q
  have hP := hP.trans (ite_eq_left ⟨hk5, hk4⟩)
  generalize (fs1.ct re.ctor).induct = t at d2 hk4 hP
  generalize re.ctor = ctor at hcj hk5 hP
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := fl) (by exact f1) (wp_popS (wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => ?_))))
  · -- the η rescue
    have hik := f2.mp q
    rw [hik] at hP
    have hP : rescuePlan fs1 c = bif etaTest fs1 ctor t then some (false, ctor, t) else none := hP
    show wp (etaResc C [nw t, nw ctor, rl, nw c, I1.V major]) _ _ _
    refine (etaResc_wp (Wh := Wh) hctx hops hV hE hCt hMj hW hWn hInf hWh hc2 hp hm hcj d2 hk4).imp ?_ fun _ _ _ x => x
    rintro z s3 ⟨x, rfl, r, fs3, I3, ty3, ⟨q1, q2, q3⟩, q4⟩
    refine ⟨r, fs3, I3, ty3, ⟨run ?_, q2, q3⟩, p3.trans q4⟩
    cases z : etaTest fs1 ctor t with
    | true => rw [z] at q1 hP; exact runs_mtc_plan (k := false) hca hP q1
    | false =>
      rw [z] at q1 hP
      obtain ⟨rfl, rfl⟩ := Runs.uniq (Runs.pure major fs1) q1
      exact runs_mtc_none hP
  · -- the K rescue
    have hik : (fs1.ct c).isk = true := by
      cases z : (fs1.ct c).isk with
      | true => rfl
      | false => exact absurd (f2.mpr z) q
    rw [hik] at hP
    show wp (kResc C [nw c, I1.V major] rl (nw ctor) (nw t)) _ _ _
    refine (kResc_wp (Wh := Wh) hctx hops hV hE hCt hCr hMj hW hWn hInf hCv hPf hWh hc2 hp hm hcj hk5 d2).imp ?_ fun _ _ _ x => x
    rintro z s3 ⟨x, rfl, r, fs3, I3, ty3, ⟨q1, q2, q3⟩, q4⟩
    exact ⟨r, fs3, I3, ty3, ⟨run (runs_mtc_plan (k := true) hca hP q1), q2, q3⟩, p3.trans q4⟩

/-! ### `is_nat_succ_app` -/

/-- The word that holds the name `Nat.succ`. -/
def SuccRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State), EPre L T nn ty b s I fs →
    ∃ n, ld64 C s.mem 68719477264 = some (nw n) ∧ n < 2 ^ 27 ∧ fs.atoms.name n = ConLeche.natSuccName

/-- **`is_nat_succ_app`**. -/
theorem is_nat_succ_wp (hMj : MjRd L T nn) (hSu : SuccRd L T nn) (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_is_nat_succ_app C (I.V v)) (fun x s' => s' = s ∧ (x = 0 ↔ isNatSucc2 fs v = false)) X s := by
  obtain ⟨r, t, hr, ht, -, -, k11, -⟩ := h.tag hv
  have hi : (I.V v).toNat < 2 ^ 28 := by
    obtain ⟨cells, hp, -⟩ := h.far
    obtain ⟨S, F, hM⟩ := hp.evm.mach
    have := hM.st.vf.lt v hv.1 hv.2; have := hM.st.val.n1; omega
  obtain ⟨w, w1, w2, w3⟩ := tagw hi ht
  dsimp only [Nm.l_is_nat_succ_app, Nm.s_is_nat_succ_app]
  have hm := mask_iff w2 (n := 1) (by decide)
  rw [show (1 : W) <<< (16 : Nat) = 65536 from by decide] at hm
  have hT : isNatSucc2 fs v = (decide (r.kind = 7) && decide ((NM.L2.headArgs2 fs v).2.length = 1) && match rowD fs (NM.L2.headArgs2 fs v).1 with
      | .const c ls => decide (fs.atoms.name c = ConLeche.natSuccName) && (fs.atoms.lvls ls).isEmpty
      | _ => false) := by unfold isNatSucc2; rw [NM.L2.rowD_of hr]; rfl
  have no : isNatSucc2 fs v = false → (s = s ∧ ((0 : W) = 0 ↔ isNatSucc2 fs v = false)) := fun q => ⟨rfl, fun _ => q, fun _ => rfl⟩
  by_cases e7 : r.kind = 7
  case neg =>
    refine wp_ev (a := w) (by exact w1) (wp_ite (fun _ => wp_pure (no ?_)) fun q => absurd ?_ e7)
    · rw [hT, decide_eq_false e7]; rfl
    · exact k11.mp (w3.symm.trans (hm.mp (Decidable.byContradiction q)).1)
  obtain ⟨hd, as, rfl⟩ : ∃ hd as, r = .app hd as := by
    cases r with
    | app hd as => exact ⟨hd, as, rfl⟩
    | _ => exact absurd e7 (by simp [VRec.kind])
  obtain ⟨wa, w', -, a2, a3, -, -, a6⟩ := h.args hv.1 hr
  obtain rfl : w = w' := Option.some.inj (w1.symm.trans a2)
  have hlen : as.length < 2 ^ 32 := by omega
  have hH : NM.L2.headArgs2 fs v = (hd, as) := by unfold NM.L2.headArgs2; rw [NM.L2.rowD_of hr]
  rw [hH] at hT
  refine wp_ev (a := w) (by exact w1) (wp_ite (fun q => wp_pure (no ?_)) fun q => ?_)
  · have : as.length ≠ 1 := fun e => q (hm.mpr ⟨w3.trans (k11.mpr rfl), by rw [a3, e]; rfl⟩)
    rw [hT]; dsimp only; rw [decide_eq_false this, Bool.and_false]; rfl
  have hl1 : as.length = 1 := by
    have q := (hm.mp (Decidable.byContradiction q)).2
    rw [a3] at q
    exact nw_inj (b := 1) hlen (by decide) q
  clear q
  have hT : isNatSucc2 fs v = match rowD fs hd with
      | .const c ls => decide (fs.atoms.name c = ConLeche.natSuccName) && (fs.atoms.lvls ls).isEmpty
      | _ => false := by rw [hT]; dsimp only; rw [hl1]; rfl
  have hhd : VOK fs hd := (h.wf.rows v _ hr).1.1.elim fun _ _ => by
    have := (h.vtag hv.1 hr).2.1; exact this
  have hrh : fs.vals[hd]? = some (fs.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
  generalize fs.vals[hd]'hhd.2 = rh at hrh
  obtain ⟨g1, g2⟩ := h.vtag hhd.1 hrh
  rw [NM.L2.rowD_of hrh] at hT
  refine wp_ev (a := I.V hd) (by exact h.vhead hv.1 hr) (wp_ev (a := tagW rh) (by exact g1) (wp_ite (fun q => wp_pure (no ?_)) fun q => ?_))
  · rw [hT]
    cases rh with
    | const c' ls' => exact absurd rfl q
    | _ => rfl
  obtain ⟨c', ls, rfl⟩ := tagW_const g2 (Decidable.byContradiction q)
  clear q
  have hT : isNatSucc2 fs v = (decide (fs.atoms.name c' = ConLeche.natSuccName) && (fs.atoms.lvls ls).isEmpty) := hT
  obtain ⟨g3, g4, -⟩ := h.vrow hhd.1 hrh rfl
  have hnil := hMj.nil _ _ _ _ _ ls h (h.wf.rows _ _ hrh)
  refine wp_ev (a := nw ls) (by exact g4) (wp_ite (fun q => ?_) fun q => wp_pure (no ?_))
  case refine_2 =>
    have : (fs.atoms.lvls ls).isEmpty = false := by
      cases z : fs.atoms.lvls ls with
      | nil => exact absurd (by rw [hnil.mp z]; rfl) q
      | cons _ _ => rfl
    rw [hT, this, Bool.and_false]
  have h0 : ls = 0 := nw_inj (by have := g2.2; omega) (by decide) q
  rw [hnil.mpr h0] at hT
  obtain ⟨n, n1, n2, n3⟩ := hSu _ _ _ _ _ h
  refine wp_ev (a := nw c') (by exact g3) (wp_ev (a := nw n) (by exact n1) (wp_pure ⟨rfl, ?_⟩))
  rw [hT]
  by_cases e : c' = n
  · rw [e, ite_eq_left rfl, n3, decide_eq_true rfl]; exact ⟨fun q => absurd q (by decide), fun q => nomatch q⟩
  · have e1 : ¬ nw c' = nw n := fun z => e (nw_inj (by have := g2.1; omega) (by omega) z)
    have e2 : ¬ fs.atoms.name c' = ConLeche.natSuccName := fun z => e (hMj.name _ _ _ _ _ h _ _ (z.trans n3.symm))
    rw [ite_eq_right e1, decide_eq_false e2]; exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ### `prepare_major` -/

/-- `major_is_proof`. -/
def MajPrfAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (O : Nat × Nat → Orc6) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c v : Nat), s.clock < N → EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind = 6 → VOK fs v →
    wp (Fd C Nm.prog (nm [109, 97, 106, 111, 114, 95, 105, 115, 95, 112, 114, 111, 111, 102]) [nw c, I.V v]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => (O i).majorIsProof c v) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s

/-- `lit_to_ctor`. -/
def LitCtorAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (li : LitOps) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), EPre L T nn ty b s I fs → VOK fs v →
    wp (Nm.l_lit_to_ctor C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun _ => litToCtor2 li v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s

set_option maxHeartbeats 2000000 in
/-- **`prepare_major`** is `prepareMajor2`. -/
theorem prepAt_of (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hCt : CtRd L T nn) (hRc : RecRd L T nn IP) (hCr : CtorRd L T nn) (hMj : MjRd L T nn) (hSu : SuccRd L T nn) (hLc : LitCtorAt L T li nn) {N : Nat}
    (hW : WhAt L T Sx nn N) (hWn : WnAt L T Sx nn N) (hInf : InferAt L T O nn N) (hCv : ConvAt L T O nn N) (hPf : PrfAt L T O nn N) (hMp : MajPrfAt L T O nn N)
    (hWh : ∀ i v, Wh i v = whnf2 ops (Sx i.1) i.2 v)
    (hPm : ∀ i c v, Pm i c v = prepareMajor2 li (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c v) : PrepAt L T Pm nn N := by
  intro ty b s I fs c v hlt h hc hk6 hv
  have hN : s.clock ≤ N := Nat.le_of_lt hlt
  unfold Fd; rw [Nm.F_prepare_major hctx]
  show wp (Nm.l_prepare_major C (nw c) (I.V v)) _ _ _
  dsimp only [Nm.l_prepare_major, Nm.s_prepare_major]
  have mtc : ∀ {ty' : Gh} {s' : St σ} {I' : IdMap} {fs' : NM.L2.State} {m : Nat}, s'.clock ≤ N → EPre L T nn ty' b s' I' fs' → fs'.ct = fs.ct → VOK fs' m → _ :=
    fun {ty' s' I' fs' m} q1 q2 q3 q4 => mtc_wp (Wh := Wh) hctx hops hV hE hCt hRc hCr hMj hW hWn hInf hCv hPf hWh q1 q2 (m0 := m) hc (by rw [q3]; exact hk6) q4
  obtain ⟨p, rl, -, -, -, -, -, hrow⟩ := hRc _ _ _ _ _ c h hc hk6
  obtain ⟨⟨w, r1, -, -, -, -, -, -, -, fl, f1, f2⟩, -, -⟩ := hrow _ _ _ _ _ h rfl
  refine wp_ev (a := w) (by exact r1) (wp_ev (a := fl) (by exact f1) (wp_ite (fun q => ?_) fun q => ?_))
  case refine_2 =>
    have hik : (fs.ct c).isk = true := by
      cases z : (fs.ct c).isk with
      | true => rfl
      | false => exact absurd (f2.mpr z) q
    refine wp_retS (wp_callC (N := N) hN (fun _ => mtc (Nat.le_trans (Nat.sub_le _ _) hN) h.dec rfl hv) ?_)
    rintro _ s1 hc1 ⟨me, fs1, I1, ty1, ⟨a1, a2, rfl⟩, a3⟩
    have a3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := a3
    refine wp_pure ⟨me, fs1, I1, ty1, ⟨(a1.bind (g := fun i me => K.read (fun s => ((s.ct c).isk, isCtorApp2 s me && !isNatSucc2 s me)) >>= fun q =>
      bif q.1 then pure me else bif q.2 then pure me else (O i).majorIsProof c me >>= fun p => match p with
        | true => pure me
        | false => Wh i me >>= fun m0 => litToCtor2 li m0 >>= fun m1 => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m1)
      ((Runs.pure me fs1).eq fun i => ?_)).eq fun i => by rw [hPm]; rfl, a2, rfl⟩, a3⟩
    rw [read_bind, a3.le.ct, hik]; rfl
  have hik := f2.mp q
  clear q
  refine wp_retS (wp_callC (N := N) hN (fun _ => mtc (Nat.le_trans (Nat.sub_le _ _) hN) h.dec rfl hv) ?_)
  rintro _ s1 hc1 ⟨me, fs1, I1, ty1, ⟨a1, a2, rfl⟩, a3⟩
  have a3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := a3
  have ect1 : fs1.ct = fs.ct := a3.le.ct
  have run : ∀ {r fs'}, Runs (fun i => bif (isCtorApp2 fs1 me && !isNatSucc2 fs1 me) then pure me else (O i).majorIsProof c me >>= fun p => match p with
        | true => pure me
        | false => Wh i me >>= fun m0 => litToCtor2 li m0 >>= fun m1 => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m1) fs1 r fs' →
      Runs (fun i => Pm i c v) fs r fs' := fun q =>
    (a1.bind (g := fun i me => K.read (fun s => ((s.ct c).isk, isCtorApp2 s me && !isNatSucc2 s me)) >>= fun q =>
      bif q.1 then pure me else bif q.2 then pure me else (O i).majorIsProof c me >>= fun p => match p with
        | true => pure me
        | false => Wh i me >>= fun m0 => litToCtor2 li m0 >>= fun m1 => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m1)
      (q.eq fun i => by rw [read_bind, ect1, hik]; rfl)).eq fun i => by rw [hPm]; rfl
  -- the tests on the result
  refine wp_popS (wp_seqI (fun vs s' => vs = [I1.V me, nw c, I.V v] ∧ s'.clock ≤ N ∧ s'.mem = s1.mem ∧ s'.ffi = s1.ffi ∧ (isCtorApp2 fs1 me && !isNatSucc2 fs1 me) = false) ?_ ?_)
  · refine wp_callC (N := N) hc1 (fun _ => is_ctor_app_wp hCt a3.pre.dec a2) ?_
    rintro x s2 hc2 ⟨rfl, hx⟩
    refine wp_ite (fun q => wp_pure ⟨rfl, hc2, rfl, rfl, by rw [hx.mp q]; rfl⟩) fun q => wp_popS ?_
    have hca : isCtorApp2 fs1 me = true := by
      cases z : isCtorApp2 fs1 me with
      | true => rfl
      | false => exact absurd (hx.mpr z) q
    refine wp_callC (N := N) hc2 (fun _ => is_nat_succ_wp hMj hSu a3.pre.dec.dec a2) ?_
    rintro y s3 hc3 ⟨rfl, hy⟩
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨rfl, hc3, rfl, rfl, ?_⟩
    · exact ⟨me, fs1, I1, ty1, ⟨run (by rw [hca, hy.mp q]; exact Runs.pure _ _), a2, rfl⟩, a3.at rfl rfl⟩
    · have : isNatSucc2 fs1 me = true := by
        cases z : isNatSucc2 fs1 me with
        | true => rfl
        | false => exact absurd (hy.mpr z) q
      rw [this, hca]; rfl
  rintro _ s2 ⟨rfl, hc2, m1, m2, hno⟩
  rw [hno] at run
  have a3' : EStep L T nn ty b s.mem s.ffi I fs ty1 s2 I1 fs1 := a3.at m1 m2
  refine wp_seqI (fun vs s' => ∃ ty3 I3 fs3, vs = [I3.V me, nw c, I.V v] ∧ s'.clock ≤ N ∧ EStep L T nn ty b s.mem s.ffi I fs ty3 s' I3 fs3 ∧ VOK fs3 me ∧
      ∀ {r fs'}, Runs (fun i => Wh i me >>= fun m0 => litToCtor2 li m0 >>= fun m1 => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m1) fs3 r fs' →
        Runs (fun i => Pm i c v) fs r fs') ?_ ?_
  · refine wp_callC (N := N) hc2 (fun hlt => hMp ty1 b s2.dec I1 fs1 c me hlt a3'.pre.dec hc (by rw [ect1]; exact hk6) a2) ?_
    rintro x s3 hc3 ⟨r, fs3, I3, ty3, ⟨b1, b2⟩, b3⟩
    have b3 : EStep L T nn ty1 b s2.mem s2.ffi I1 fs1 ty3 s3 I3 fs3 := b3
    have hme : VOK fs3 me := ⟨a2.1, b3.le.vlt a2.2⟩
    have run' : ∀ {r' fs'}, Runs (fun i => (match r with
        | true => pure me
        | false => Wh i me >>= fun m0 => litToCtor2 li m0 >>= fun m1 => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m1 : K Nat)) fs3 r' fs' →
        Runs (fun i => Pm i c v) fs r' fs' := fun q =>
      run ((b1.bind (g := fun i p => match p with
        | true => pure me
        | false => Wh i me >>= fun m0 => litToCtor2 li m0 >>= fun m1 => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m1) q).eq fun _ => rfl)
    refine wp_ite (fun q => wp_pure ⟨ty3, I3, fs3, by rw [b3.ext.V me a2.2], hc3, a3'.trans b3, hme, ?_⟩) fun q => wp_pure ?_
    · obtain rfl := b2.mp q
      exact fun q => run' q
    · obtain rfl : r = true := by
        cases r with
        | true => rfl
        | false => exact absurd (b2.mpr rfl) q
      exact ⟨me, fs3, I3, ty3, ⟨run' (Runs.pure _ _), hme, (b3.ext.V me a2.2).symm⟩, a3'.trans b3⟩
  rintro _ s3 ⟨ty3, I3, fs3, rfl, hc3, st3, hme, run3⟩
  show wp ((Fd C Nm.prog (nm [119, 104, 110, 102]) [I3.V me]).call _ _) _ _ _
  rw [Fd_whnf hctx]
  refine wp_callC (N := N) hc3 (fun hlt => hWn ty3 b s3.dec I3 fs3 me hlt st3.pre.dec hme) ?_
  rintro _ s4 hc4 ⟨m0, fs4, I4, ty4, ⟨c1, c2, rfl⟩, c3⟩
  have c3 : EStep L T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := c3
  have c1' : Runs (fun i => Wh i me) fs3 m0 fs4 := c1.eq fun i => by rw [hWh]
  refine wp_popS (wp_callC (N := N) hc4 (fun _ => hLc ty4 b s4.dec I4 fs4 m0 c3.pre.dec c2) ?_)
  rintro _ s5 hc5 ⟨m1, fs5, I5, ty5, ⟨d1, d2, rfl⟩, d3⟩
  have d3 : EStep L T nn ty4 b s4.mem s4.ffi I4 fs4 ty5 s5 I5 fs5 := d3
  have st5 := (st3.trans c3).trans d3
  refine wp_popS (wp_callC (N := N) hc5 (fun _ => mtc (Nat.le_trans (Nat.sub_le _ _) hc5) d3.pre.dec st5.le.ct d2) ?_)
  rintro _ s6 hc6 ⟨r, fs6, I6, ty6, ⟨e1, e2, rfl⟩, e3⟩
  exact wp_pure ⟨r, fs6, I6, ty6, ⟨run3 (c1'.bind (g := fun i m0 => litToCtor2 li m0 >>= fun m1 => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m1)
    (d1.bind (g := fun i m1 => majorToCtor2 (O i) (whnfCore2 ops (Sx i.1) i.2 true) (Wh i) c m1) e1)), e2, rfl⟩, st5.trans e3⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.mtc_wp
#print axioms ConPanqueque.Lift.Stores.is_nat_succ_wp
#print axioms ConPanqueque.Lift.Stores.prepAt_of
