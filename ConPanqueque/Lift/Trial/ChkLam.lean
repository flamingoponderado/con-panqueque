import ConPanqueque.Lift.Trial.ChTab

/-!
# Trial: `check_lam`

**`check_lam_wp`**: a λ-type against a type, by the domains and by the type of the body under a fresh variable, with the verdict memo.
The callees are assumed for fewer clock units: `whnf`, `cv`, `infer` at the full grade and `check_lam` itself.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_toNat IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec NRec K VOK VRec T2 Pend2 setT nodeRow domM fresh2 frMake fvdOf vdOf piKids piCod2 onPi onPiN idConv2 idChk2 freshL checkLamW2 checkT2 memo2 getChk2 putChk2
  whnf2 rowD)

variable {σ : Type}

/-- The word of a verdict. -/
def bw (r : Bool) : W := if r then 1 else 0

theorem bw_zero {r : Bool} : bw r = 0 ↔ r = false := by cases r <;> simp [bw]

theorem verW {l : Nat} (hl : l < 2 ^ 28) (r : Bool) : VerW (lo32 ((nw l + 1) <<< (1 : Nat) ||| bw r)) r := by
  have e : ((nw l + 1) <<< (1 : Nat) ||| bw r).toNat = 2 * (l + 1) + (if r then 1 else 0) := by
    have e1 : (nw l + 1).toNat = l + 1 := by rw [BitVec.toNat_add, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
    have e2 : (bw r).toNat = if r then 1 else 0 := by cases r <;> rfl
    have e3 : ((nw l + 1) <<< (1 : Nat)).toNat = (l + 1) <<< 1 := by
      rw [BitVec.toNat_shiftLeft, e1]; exact Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
    rw [BitVec.toNat_or, e3, e2, ← Nat.shiftLeft_add_eq_or_of_lt (by cases r <;> decide), Nat.shiftLeft_eq]; omega
  have hb : (if r then 1 else 0 : Nat) ≤ 1 := by cases r <;> decide
  rw [lo32_small (by rw [e]; omega)]
  refine ⟨fun q => ?_, ?_⟩
  · have q := congrArg BitVec.toNat q
    rw [e, show (0 : W).toNat = 0 from rfl] at q; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, e, show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]
    cases r
    · show (2 * (l + 1) + 0) % 2 = 0; omega
    · show (2 * (l + 1) + 1) % 2 = 1; omega

/-! ### Runs of the model -/

theorem runs_chk_hit {n f w : Nat} {c : Nat × Nat → K Bool} {fs : State} {r : Bool} (h : NM.assoc ((n, f), w) fs.c.t.chk = some r) :
    Runs (fun i => memo2 (getChk2 n f w) (putChk2 n f w) (c i)) fs r fs := by
  refine Runs.eq ((Runs.read (fun s => NM.assoc ((n, f), w) s.c.t.chk) fs).bind (g := fun i (o : Option Bool) => match o with
    | some r => (pure r : K Bool)
    | none => c i >>= fun r => putChk2 n f w r >>= fun _ => pure r) ?_) fun i => by
      unfold memo2 getChk2
      rw [bind_at, bind_at]
      refine congrFun (congrArg (NM.L2.K.bind (K.read fun s => NM.assoc ((n, f), w) s.c.t.chk)) (funext fun o => ?_)) fs
      cases o <;> rfl
  rw [h]; exact Runs.pure _ _

theorem runs_putChk {n f w : Nat} (r : Bool) (fs : State) : Runs (fun _ => putChk2 n f w r) fs () (setT (setCh ((((n, f), w), r) :: fs.c.t.chk)) fs) := (Runs.mk0 (0) _ (fun _ _ _ _ => rfl))

theorem runs_chk_miss {n f w : Nat} {c : Nat × Nat → K Bool} {fs fs' : State} {r : Bool} (h : NM.assoc ((n, f), w) fs.c.t.chk = none) (hc : Runs c fs r fs') :
    Runs (fun i => memo2 (getChk2 n f w) (putChk2 n f w) (c i)) fs r (setT (setCh ((((n, f), w), r) :: fs'.c.t.chk)) fs') := by
  refine Runs.eq ((Runs.read (fun s => NM.assoc ((n, f), w) s.c.t.chk) fs).bind (g := fun i (o : Option Bool) => match o with
    | some r => (pure r : K Bool)
    | none => c i >>= fun r => putChk2 n f w r >>= fun _ => pure r) ?_) fun i => by
      unfold memo2 getChk2
      rw [bind_at, bind_at]
      refine congrFun (congrArg (NM.L2.K.bind (K.read fun s => NM.assoc ((n, f), w) s.c.t.chk)) (funext fun o => ?_)) fs
      cases o <;> rfl
  rw [h]
  exact hc.bind (g := fun _ r => putChk2 n f w r >>= fun _ => pure r) ((runs_putChk r fs').bind (g := fun _ _ => (pure r : K Bool)) (Runs.pure _ _))

theorem runs_whnf_pi {ops : AtomOps} {Sx : Nat → NM.L2.Steps} {fs : State} {a n f : Nat} (h : fs.vals[a]? = some (.pi n f)) : Runs (fun i => whnf2 ops (Sx i.1) i.2 a) fs a fs := by
  refine Runs.succ ?_
  simp only [whnf2]
  refine runs_rd (g := fun s => (rowD s a).kind) (G := fun i k => if NM.L2.whnfK k then (pure a : K Nat) else _) ?_
  rw [NM.L2.rowD_of h]; exact Runs.pure _ _

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp}

/-- **`conv(a, b)`**, from the full grade. -/
def CvAt (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (Cv : Nat × Nat → Nat → Nat → K Bool) (nn N : Nat) : Prop :=
  ∀ (c : Lsp) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (u v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs → VOK fs u → VOK fs v →
    wp (Fd C Nm.prog (nm [99, 111, 110, 118]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => Cv i u v) fs r fs' ∧ x = bw r) s') X s

/-- **`check_lam`** at a λ-type. -/
def ClAt (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (Ck : Nat × Nat → T2 → Nat → K Bool) (nn N : Nat) : Prop :=
  ∀ (c : Lsp) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (w0 : W) (n f a : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs → TyR I fs (.lamTy n f) → VOK fs a →
    wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 108, 97, 109]) [w0, I.T n f, I.V a]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => Ck i (.lamTy n f) a) fs r fs' ∧ x = bw r) s') X s

/-- There are fewer than `2 ^ 28` values. -/
theorem EPre.nvals28 {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) : fs.vals.size < 2 ^ 28 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  by_cases q : fs.vals.size ≤ 1
  · omega
  · have q1 := hM.st.vf.ids.V_lo (fs.vals.size - 1) (by omega) (by omega)
    have q2 := hM.st.vf.ids.V_hi (fs.vals.size - 1) (by omega) (by omega)
    omega

/-- A λ-type is no value. -/
theorem EPre.TneV {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n f v : Nat} (h0 : I.T n f ≠ 0) (hv : VOK fs v) : I.T n f ≠ I.V v := fun e => by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  exact hM.st.tne h0 hv.1 hv.2 (congrArg BitVec.toNat e)

/-- The kids of a `∀`-row are the kids of its node. -/
theorem EPre.piRdOf {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {w n f pd pb : Nat} (hw : VOK fs w) (hr : fs.vals[w]? = some (.pi n f))
    (hn : nodeRow fs n = some (.pi pd pb)) : PiRd C s I nn fs w pd pb f := by
  obtain ⟨pd', pb', hk⟩ := h.piRd hw hr
  have q := hk.kids
  unfold piKids at q
  rw [NM.L2.rowD_of hr] at q
  dsimp only at q
  rw [hn] at q
  injection q with q
  injection q with q1 q2
  injection q2 with q2 _
  subst q1 q2; exact hk

theorem Fd_check_lam (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [99, 104, 101, 99, 107, 95, 108, 97, 109]) [a0, a1, a2] = Nm.l_check_lam C a0 a1 a2 := by
  unfold Fd; rw [Nm.F_check_lam h]; rfl

set_option maxHeartbeats 4000000 in
/-- **`check_lam`** is the model's check of a λ-type. -/
theorem check_lam_wp (hops : (lvlOps slot).OK) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : ChIn C T)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr)) {N : Nat} {Sx : Nat → NM.L2.Steps}
    {Cv : Nat × Nat → Nat → Nat → K Bool} {In : Nat × Nat → Nat → Nat → K T2} {Ck : Nat × Nat → T2 → Nat → K Bool}
    (hCk : ∀ (i : Nat × Nat) (t : T2) (a : Nat), i.2 ≠ 0 → Ck (i.1, i.2 + 1) t a = checkT2 (lvlOps slot) i.1 (fun v => whnf2 (lvlOps slot) (Sx i.1) i.2 v) (Cv i) (In i) (Ck i) t a)
    (hWn : ∀ c, WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hCv : CvAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T Cv nn N)
    (hI : InFAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T In nn N) (hCl : ClAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T Ck nn N)
    (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {n f a : Nat} (hty : TyR I fs (.lamTy n f)) (ha : VOK fs a) (w0 : W) :
    wp (Nm.l_check_lam C w0 (I.T n f) (I.V a)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => Ck i (.lamTy n f) a) fs r fs' ∧ x = bw r) s') X s := by
  obtain ⟨h0, dn, bn, hn⟩ := hty
  have h0 : I.T n f ≠ 0 := h0
  have hn : nodeRow fs n = some (.lam dn bn) := hn
  have hTc : ChIn C (T.withLsp c) := hT.withLsp
  have hf0 : f < fs.frames.size := by obtain ⟨fr, q⟩ := (h.lmRd h0 hn).fr; exact (Array.getElem?_eq_some_iff.mp q).1
  -- a value is compared by `cv`
  have ckv : ∀ {fs1 fs2 : State} {ta v : Nat} {r : Bool}, Runs (fun i => Cv i ta v) fs1 r fs2 → Runs (fun i => Ck i (.val ta) v) fs1 r fs2 := by
    rintro fs1 fs2 ta v r ⟨M, seg, mh, mhl, q⟩
    refine ⟨M + 2, seg, mh, mhl, fun (k, j) h1 h2 t => ?_⟩
    have h1 : M + 2 ≤ k := h1
    have h2 : M + 2 ≤ j := h2
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (congrFun (congrFun (hCk (k, j) (.val ta) v (by show j ≠ 0; omega)) fs1) _).trans (q (k, j) (by show M ≤ k; omega) (by show M ≤ j; omega) t)
  -- the model after the reduction of the type
  have top : ∀ {fs1 fs2 : State} {w : Nat} {r : Bool}, Runs (fun i => whnf2 (lvlOps slot) (Sx i.1) i.2 a) fs w fs1 →
      Runs (fun i => memo2 (getChk2 n f w) (putChk2 n f w) (checkLamW2 (lvlOps slot) i.1 (Cv i) (In i) (Ck i) n dn bn f w)) fs1 r fs2 → Runs (fun i => Ck i (.lamTy n f) a) fs r fs2 := by
    intro fs1 fs2 w r q1 q2
    have q : Runs (fun i => checkT2 (lvlOps slot) i.1 (fun v => whnf2 (lvlOps slot) (Sx i.1) i.2 v) (Cv i) (In i) (Ck i) (.lamTy n f) a) fs r fs2 := by
      unfold checkT2
      refine runs_rd (g := fun s => nodeRow s n) (G := fun i (nr : Option NRec) => match nr with
        | some (.lam dn bn) => whnf2 (lvlOps slot) (Sx i.1) i.2 a >>= fun w => memo2 (getChk2 n f w) (putChk2 n f w) (checkLamW2 (lvlOps slot) i.1 (Cv i) (In i) (Ck i) n dn bn f w)
        | _ => K.fail .internal) ?_
      rw [hn]
      exact q1.bind (g := fun i w => memo2 (getChk2 n f w) (putChk2 n f w) (checkLamW2 (lvlOps slot) i.1 (Cv i) (In i) (Ck i) n dn bn f w)) q2
    obtain ⟨M, seg, mh, mhl, q⟩ := q
    refine ⟨M + 2, seg, mh, mhl, fun (k, j) h1 h2 t => ?_⟩
    have h1 : M + 2 ≤ k := h1
    have h2 : M + 2 ≤ j := h2
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (congrFun (congrFun (hCk (k, j) (.lamTy n f) a (by show j ≠ 0; omega)) fs) _).trans (q (k, j) (by show M ≤ k; omega) (by show M ≤ j; omega) t)
  show wp (Nm.s_check_lam C _ _ _).1 _ _ _
  dsimp only [Nm.s_check_lam]
  have hra := Array.getElem?_eq_getElem ha.2
  generalize fs.vals[a]'ha.2 = ra at hra
  obtain ⟨t1, t2⟩ := h.vtag ha.1 hra
  refine wp_ev (a := tagW ra) (by exact t1) (wp_retS (wp_seqM (fun vs s1 => ∃ w fs1 I1 ty1, vs = [tagW ra, I1.V w, w0, I.T n f, I.V a] ∧ Runs (fun i => whnf2 (lvlOps slot) (Sx i.1) i.2 a) fs w fs1 ∧
    VOK fs1 w ∧ s1.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) ?_ ?_))
  · refine wp_ite (fun _ => wp_ite (fun q => absurd q (tagW_ne10 t2)) fun _ => ?_) fun q => ?_
    · rw [Fd_whnf hctx]
      refine wp_callC (N := N) hN (fun hl => hWn c ty b s.dec I fs a hl h.dec ha) ?_
      rintro _ s1 hc1 ⟨w, fs1, I1, ty1, ⟨a1, a2, rfl⟩, a3⟩
      exact wp_pure ⟨w, fs1, I1, ty1, rfl, a1, a2, hc1, a3⟩
    · obtain ⟨pn, pf, rfl⟩ := tagW_pi t2 (Decidable.not_not.mp q)
      exact wp_pure ⟨a, fs, I, ty, rfl, runs_whnf_pi hra, ha, hN, .refl h⟩
  rintro vs s1 ⟨w, fs1, I1, ty1, rfl, run1, vw, hc1, st1⟩
  have eT1 := st1.ext.T n f h0
  have hn1 := nodeRow_le st1.le hn
  have h01 : I1.T n f ≠ 0 := by rw [eT1]; exact h0
  have hR1 := st1.pre.lmRd h01 hn1
  obtain ⟨d1, d2⟩ := st1.pre.vdep vw
  obtain ⟨fr1, hfr1⟩ := hR1.fr
  have hf1 : f < fs1.frames.size := (Array.getElem?_eq_some_iff.mp hfr1).1
  obtain ⟨d3, d4⟩ := st1.pre.fdep hf1
  have hnv := st1.pre.nvals28
  refine wp_ev (a := nw (vdOf fs1 w)) (by exact d1) (wp_ev (a := nw (fvdOf fs1 f)) (by rw [← eT1]; exact hR1.dep) (wp_popS (wp_seqM (fun vs s2 => s2 = s1 ∧
    vs = [nw (max (max (fvdOf fs1 f) (vdOf fs1 w)) (fvdOf fs1 f)), tagW ra, I1.V w, w0, I.T n f, I.V a]) ?_ ?_)))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have q : nw (vdOf fs1 w) < nw (fvdOf fs1 f) := q
      rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
      refine wp_ev (a := nw (fvdOf fs1 f)) (by rw [← eT1]; exact hR1.dep) (wp_pure ⟨rfl, ?_⟩)
      rw [show max (max (fvdOf fs1 f) (vdOf fs1 w)) (fvdOf fs1 f) = fvdOf fs1 f by omega]
    · have q : ¬ nw (vdOf fs1 w) < nw (fvdOf fs1 f) := q
      rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
      refine wp_pure ⟨rfl, ?_⟩
      rw [show max (max (fvdOf fs1 f) (vdOf fs1 w)) (fvdOf fs1 f) = vdOf fs1 w by omega]
  rintro vs s2 ⟨rfl, rfl⟩
  have hll : max (max (fvdOf fs1 f) (vdOf fs1 w)) (fvdOf fs1 f) < fs1.vals.size := by omega
  generalize hld : max (max (fvdOf fs1 f) (vdOf fs1 w)) (fvdOf fs1 f) = l at hll
  -- the memo
  refine wp_popS (wp_callC (N := N) hc1 (Q' := fun x s' => (match NM.assoc ((n, f), w) fs1.c.t.chk with | none => x = 0 | some r => VerW x r) ∧ s'.mem = s2.mem ∧ s'.ffi = s2.ffi)
    (fun _ => by show wp (Nm.l_tab_get C 68719481664 (pair (I.T n f) (I1.V w))) _ _ _; rw [← eT1]; exact chk_get_wp (s := St.dec _) hTc st1.pre.dec h01 vw) ?_)
  rintro m s3 hc3 ⟨hm, e1, e2⟩
  have st3 := st1.at e1 e2
  cases hmem : NM.assoc ((n, f), w) fs1.c.t.chk with
  | some r =>
    rw [hmem] at hm
    have hm : VerW m r := hm
    exact wp_ite (fun q => absurd q hm.1) fun _ => wp_pure ⟨r, fs1, I1, ty1, ⟨top run1 (runs_chk_hit hmem), hm.2⟩, st3⟩
  | none =>
  rw [hmem] at hm
  obtain rfl : m = 0 := hm
  refine wp_ite (fun _ => ?_) fun q => absurd rfl q
  -- a verdict is stored
  have fin : ∀ {r : Bool} {fsE : State} {IE : IdMap} {tyE : Gh} {sE : St σ} {x : W}, x = (nw l + 1) <<< (1 : Nat) ||| bw r → EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs tyE sE IE fsE →
      IdExt I1 IE fs1 → fs1.Le fsE → Runs (fun i => checkLamW2 (lvlOps slot) i.1 (Cv i) (In i) (Ck i) n dn bn f w) fs1 r fsE →
      wp (Nm.l_tab_put C 68719481664 (I.T n f <<< (32 : Nat) ||| I1.V w) x) (fun _ s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
        (fun r' fs' _ => Runs (fun i => Ck i (.lamTy n f) a) fs r' fs' ∧ bw r = bw r') s') X sE.dec := by
    rintro r fsE IE tyE sE x rfl st hx hle run
    have eT := st.ext.T n f h0
    have eV := hx.V w vw.2
    show wp (Nm.l_tab_put C 68719481664 (pair (I.T n f) (I1.V w)) _) _ _ _
    rw [← eT, ← eV]
    refine (chk_put_wp (s := St.dec _) hV hTc st.pre.dec (by rw [eT]; exact h0) ⟨vw.1, hle.vlt vw.2⟩ (verW (by omega) r)).imp ?_ fun _ _ _ x => x
    intro _ s' q
    exact ⟨r, _, IE, tyE, ⟨top run1 (runs_chk_miss hmem run), rfl⟩, st.trans q⟩
  have or0 : (nw l + 1) <<< (1 : Nat) = (nw l + 1) <<< (1 : Nat) ||| bw false := (BitVec.or_zero).symm
  have hrw := Array.getElem?_eq_getElem vw.2
  generalize fs1.vals[w]'vw.2 = rw' at hrw
  obtain ⟨u1, u2⟩ := st3.pre.vtag vw.1 hrw
  refine wp_ev (a := tagW rw') (by exact u1) (wp_popS (wp_seqI (fun vs s4 => s4 = s3 ∧ vs = [0, I.T n f <<< (32 : Nat) ||| I1.V w, nw l, tagW ra, I1.V w, w0, I.T n f, I.V a] ∧ tagW rw' = 9) ?_ ?_))
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, Decidable.not_not.mp q⟩
    have hk : rw'.kind ≠ 6 := fun e => q (by obtain ⟨n, f, rfl⟩ := NM.L2.row_pi_of_kind e; rfl)
    refine wp_seqM (fun _ s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs (fun r' fs' _ => Runs (fun i => Ck i (.lamTy n f) a) fs r' fs' ∧ (0 : W) = bw r') s')
      (wp_callC (N := N) hc3 (fun _ => fin (r := false) or0 st3 (IdExt.refl _ _) (.refl _) ?_) fun _ s' _ q => wp_pure q) fun _ s' q => wp_pure q
    unfold checkLamW2
    refine runs_rd (g := fun s => rowD s w) (G := fun i r => onPi r _) ?_
    refine (Runs.pure false fs1).eq fun i => ?_
    rw [NM.L2.rowD_of hrw, NM.L2.onPi_not hk]
  rintro vs s4 ⟨rfl, rfl, htg⟩
  obtain ⟨pn, pf, rfl⟩ := tagW_pi u2 htg
  obtain ⟨pd, pb, hnp⟩ : ∃ pd pb, nodeRow fs1 pn = some (.pi pd pb) := by
    obtain ⟨⟨e, pd, pb, he, her⟩, -⟩ := st1.pre.wf.rows w _ hrw
    exact ⟨pd, pb, by unfold nodeRow; rw [he]; exact congrArg some her⟩
  -- the model, up to the domains
  have run0 : ∀ {fs' : State} {r : Bool}, Runs (fun i => K.lift (domM (lvlOps slot) i.1 (.lamTy n f) dn f) >>= fun d => K.lift (domM (lvlOps slot) i.1 (.val w) pd pf) >>= fun d2 =>
      idConv2 (Cv i) d d2 >>= fun r => match r with
        | true => K.lift (freshL f w d) >>= fun x => K.lift (frMake f bn [x]) >>= fun f2 => K.snap >>= fun _ => K.snap >>= fun _ => In i bn f2 >>= fun Tb =>
            K.lift (frMake pf pb [x]) >>= fun f3 => K.lift (NM.L2.eval (lvlOps slot) false i.1 pb f3) >>= fun c => idChk2 (Ck i) Tb c
        | false => pure false) fs1 r fs' → Runs (fun i => checkLamW2 (lvlOps slot) i.1 (Cv i) (In i) (Ck i) n dn bn f w) fs1 r fs' := by
    intro fs' r q
    unfold checkLamW2
    refine runs_rd (g := fun s => rowD s w) (G := fun i r => onPi r _) ?_
    rw [NM.L2.rowD_of hrw]
    refine runs_rd (g := fun s => nodeRow s pn) (G := fun i nr => onPiN nr _) ?_
    rw [hnp]
    exact runs_sn (runs_sn q)
  rw [Fd_pi_dom hctx, Fd_pi_dom hctx]
  refine wp_callC (N := N) hc3 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty1 b s4.mem s4.ffi I1 fs1
      (fun d fs' I' => Runs (fun i => K.lift (domM (lvlOps slot) i.1 (.lamTy n f) dn f)) fs1 d fs' ∧ VOK fs' d ∧ y = I'.V d) s')
    (fun _ => by have q := pi_dom_lam_wp hctx hops hV hE (s := St.dec _) st3.pre.dec (st3.pre.dec.lmRd h01 hn1); rw [eT1, Fd_pi_dom hctx] at q; exact q) ?_
  rintro _ s5 hc5 ⟨d, fs5, I5, ty5, ⟨run5, vd5, rfl⟩, st5⟩
  have hw5 : VOK fs5 w := ⟨vw.1, st5.le.vlt vw.2⟩
  have eV5 := st5.ext.V w vw.2
  refine wp_popS (wp_callC (N := N) hc5 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty5 b s5.mem s5.ffi I5 fs5
      (fun d fs' I' => Runs (fun i => K.lift (domM (lvlOps slot) i.1 (.val w) pd pf)) fs5 d fs' ∧ VOK fs' d ∧ y = I'.V d) s')
    (fun _ => by
      have q := pi_dom_wp hctx hops hV hE (s := St.dec _) st5.pre.dec hw5 (st5.le.vals w _ hrw) (st5.pre.dec.piRdOf hw5 (st5.le.vals w _ hrw) (nodeRow_le st5.le hnp))
      rw [eV5, Fd_pi_dom hctx] at q; exact q) ?_)
  rintro _ s6 hc6 ⟨d', fs6, I6, ty6, ⟨run6, vd6, rfl⟩, st6⟩
  have hd6 : VOK fs6 d := ⟨vd5.1, st6.le.vlt vd5.2⟩
  have eD6 := st6.ext.V d vd5.2
  have s16 := st5.trans st6
  -- the domains
  refine wp_popS (wp_seqI (fun vs s7 => ∃ fs7 I7 ty7, vs = [I6.V d', I5.V d, 0, I.T n f <<< (32 : Nat) ||| I1.V w, nw l, tagW ra, I1.V w, w0, I.T n f, I.V a] ∧
    Runs (fun i => idConv2 (Cv i) d d') fs6 true fs7 ∧ s7.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty6 b s6.mem s6.ffi I6 fs6 ty7 s7 I7 fs7) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have hne : d ≠ d' := fun e => q (by rw [← eD6, e])
      refine wp_callC (N := N) hc6 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty6 b s6.mem s6.ffi I6 fs6
        (fun r fs' _ => Runs (fun i => Cv i d d') fs6 r fs' ∧ x = bw r) s') (fun hl => by rw [← eD6]; exact hCv c ty6 b s6.dec I6 fs6 d d' hl st6.pre.dec hd6 vd6) ?_
      rintro _ s7 hc7 ⟨r, fs7, I7, ty7, ⟨run7, rfl⟩, st7⟩
      have run7 : Runs (fun i => idConv2 (Cv i) d d') fs6 r fs7 := run7.eq fun i => by unfold idConv2; rw [ite_eq_right hne]
      cases r with
      | true => exact wp_ite (fun q => absurd (bw_zero.mp q) (by decide)) fun _ => wp_pure ⟨fs7, I7, ty7, rfl, run7, hc7, st7⟩
      | false =>
        refine wp_ite (fun _ => ?_) fun q => absurd rfl q
        have s17 := s16.trans st7
        refine wp_popS (wp_seqM (fun _ s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs (fun r' fs' _ => Runs (fun i => Ck i (.lamTy n f) a) fs r' fs' ∧ (0 : W) = bw r') s')
          (wp_callC (N := N) hc7 (fun _ => fin (r := false) or0 (st3.trans s17) s17.ext s17.le ?_) fun _ s' _ q => wp_pure q) fun _ s' q => wp_pure q)
        refine run0 (run5.bind (g := fun i d => _ >>= _) (run6.bind (g := fun i d2 => _ >>= _) (run7.bind (g := fun i r => _) (Runs.pure false _))))
    · have q := Decidable.not_not.mp q
      have e : d = d' := st6.pre.V_inj hd6 vd6 (by rw [eD6]; exact q)
      exact wp_pure ⟨fs6, I6, ty6, rfl, (Runs.pure true fs6).eq fun i => by unfold idConv2; rw [ite_eq_left e], hc6, .refl st6.pre⟩
  rintro vs s7 ⟨fs7, I7, ty7, rfl, run7, hc7, st7⟩
  have s17 := s16.trans st7
  have hd7 : VOK fs7 d := ⟨hd6.1, st7.le.vlt hd6.2⟩
  have eD7 : I7.V d = I5.V d := (st7.ext.V d hd6.2).trans eD6
  -- the variable
  have elv : max (max (fvdOf fs7 f) (vdOf fs7 w)) (fvdOf fs7 f) = l := by
    rw [← hld]
    have q1 : fvdOf fs7 f = fvdOf fs1 f := by unfold fvdOf; rw [NM.L2.absF_le' st1.pre.wf s17.le hf1]
    have q2 : vdOf fs7 w = vdOf fs1 w := by unfold vdOf; rw [NM.L2.absV_le' st1.pre.wf s17.le vw.2]
    rw [q1, q2]
  refine wp_callC (N := N) hc7 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty7 b s7.mem s7.ffi I7 fs7
    (fun x fs' I' => fresh2 l d fs7 = .ok (x, fs') ∧ VOK fs' x ∧ y = I'.V x) s') (fun _ => by
      show wp (Nm.l_fresh C (nw l) (I5.V d)) _ _ _
      rw [← eD7]; exact fresh_wp (s := St.dec _) st7.pre.dec hV (s17.le.vlt hll) hd7) ?_
  rintro _ s8 hc8 ⟨x, fs8, I8, ty8, ⟨run8, vx8, rfl⟩, st8⟩
  have run8 : freshL f w d fs7 = .ok (x, fs8) := by unfold freshL; rw [elv]; exact run8
  have s18 := s17.trans st8
  have t8 := st3.trans s18
  have eT8 := t8.ext.T n f h0
  have hR8 := t8.pre.lmRd (by rw [eT8]; exact h0) (nodeRow_le t8.le hn)
  obtain ⟨fr8, hfr8⟩ := hR8.fr
  refine wp_ev (a := I8.N n) (by have q := hR8.wn; rw [eT8] at q; exact q) (wp_ev (a := I8.N bn) (by exact hR8.wb) (wp_ev (a := I8.F f) (by have q := hR8.wf; rw [eT8] at q; exact q) (wp_popS ?_)))
  refine wp_callC (N := N) hc8 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty8 b s8.mem s8.ffi I8 fs8
    (fun g fs' I' => (frMake f bn [x] fs8 = .ok (g, fs') ∧ ∃ fr, fs'.frames[g]? = some fr) ∧ y = I'.F g) s') (fun _ => fr_open_eng (s := St.dec _) hV t8.pre.dec hfr8 hR8.blt vx8) ?_
  rintro _ s9 hc9 ⟨g, fs9, I9, ty9, ⟨⟨run9, frg, hfrg⟩, rfl⟩, st9⟩
  refine wp_popS (wp_callC (N := N) hc9 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty9 b s9.mem s9.ffi I9 fs9
    (fun t fs' I' => Runs (fun i => In i bn g) fs9 t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s') (fun hl => by
      show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I8.N bn, I9.F g, 1]) _ _ _
      rw [← st9.ext.N]; exact hI c ty9 b s9.dec I9 fs9 bn g frg hl st9.pre.dec hR8.blt hfrg) ?_)
  rintro _ s10 hc10 ⟨t, fs10, I10, ty10, ⟨run10, tyt, rfl⟩, st10⟩
  have q110 := s18.trans (st9.trans st10)
  have hw10 : VOK fs10 w := ⟨vw.1, q110.le.vlt vw.2⟩
  have eV10 : I10.V w = I1.V w := q110.ext.V w vw.2
  have s810 := st9.trans st10
  have hx10 : VOK fs10 x := ⟨vx8.1, s810.le.vlt vx8.2⟩
  have eX10 : I10.V x = I8.V x := s810.ext.V x vx8.2
  refine wp_popS (wp_callC (N := N) hc10 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty10 b s10.mem s10.ffi I10 fs10
    (fun d fs' I' => Runs (fun i => piCod2 (lvlOps slot) i.1 pb pf x) fs10 d fs' ∧ VOK fs' d ∧ y = I'.V d) s') (fun _ => by
      show wp (Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [I1.V w, I8.V x]) _ _ _
      rw [← eV10, ← eX10]
      exact pi_cod_wp hctx hops hV hE (s := St.dec _) st10.pre.dec hx10 (st10.pre.dec.piRdOf hw10 (q110.le.vals w _ hrw) (nodeRow_le q110.le hnp))) ?_)
  rintro _ s11 hc11 ⟨co, fs11, I11, ty11, ⟨run11, vco, rfl⟩, st11⟩
  have q111 := q110.trans st11
  have tyt11 : TyR I11 fs11 t ∧ tyW I11 t = tyW I10 t := tyt.step st11
  -- the types of the bodies
  refine wp_popS (wp_seqM (fun vs s12 => ∃ r fs12 I12 ty12, vs = [bw r, I11.V co, tyW I10 t, I9.F g, I8.N bn, I8.V x, I6.V d', I5.V d, 0, I.T n f <<< (32 : Nat) ||| I1.V w, nw l, tagW ra, I1.V w, w0, I.T n f, I.V a] ∧
    Runs (fun i => idChk2 (Ck i) t co) fs11 r fs12 ∧ s12.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty11 b s11.mem s11.ffi I11 fs11 ty12 s12 I12 fs12) ?_ ?_)
  · rw [← tyt11.2]
    replace tyt11 := tyt11.1
    cases t with
    | val tb =>
      have vtb : VOK fs11 tb := tyt11
      refine wp_ite (fun q => ?_) fun q => ?_
      · have hne : tb ≠ co := fun e => q (by rw [e]; rfl)
        obtain ⟨tg, g1, g2⟩ := st11.pre.tagLt vtb
        refine wp_ev (a := tg) (by exact g1) (wp_ite (fun q => absurd q g2) fun _ => ?_)
        refine wp_callC (N := N) hc11 (fun hl => hCv c ty11 b s11.dec I11 fs11 tb co hl st11.pre.dec vtb vco) ?_
        rintro _ s12 hc12 ⟨r, fs12, I12, ty12, ⟨run12, rfl⟩, st12⟩
        exact wp_pure ⟨r, fs12, I12, ty12, rfl, (ckv run12).eq fun i => by unfold idChk2; dsimp only; rw [ite_eq_right hne], hc12, st12⟩
      · have e : tb = co := st11.pre.V_inj vtb vco (Decidable.not_not.mp q)
        exact wp_pure ⟨true, fs11, I11, ty11, rfl, (Runs.pure true fs11).eq fun i => by unfold idChk2; dsimp only; rw [ite_eq_left e], hc11, .refl st11.pre⟩
    | lamTy n' f' =>
      obtain ⟨k0, dn', bn', k1⟩ := tyt11
      refine wp_ite (fun _ => ?_) fun q => absurd (Decidable.not_not.mp q) (st11.pre.TneV k0 vco)
      refine wp_ev (a := 10) (by exact (st11.pre.lmRd k0 k1).tag) (wp_ite (fun _ => ?_) fun q => absurd rfl q)
      refine wp_callC (N := N) hc11 (fun hl => hCl c ty11 b s11.dec I11 fs11 0 n' f' co hl st11.pre.dec ⟨k0, dn', bn', k1⟩ vco) ?_
      rintro _ s12 hc12 ⟨r, fs12, I12, ty12, ⟨run12, rfl⟩, st12⟩
      exact wp_pure ⟨r, fs12, I12, ty12, rfl, run12, hc12, st12⟩
  rintro vs s12 ⟨r, fs12, I12, ty12, rfl, run12, hc12, st12⟩
  have q112 := q111.trans st12
  refine wp_seqM (fun vs s' => vs.getD 0 0 = bw r ∧ ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs (fun r' fs' _ => Runs (fun i => Ck i (.lamTy n f) a) fs r' fs' ∧ bw r = bw r') s')
    (wp_callC (N := N) hc12 (fun _ => fin (r := r) rfl (st3.trans q112) q112.ext q112.le ?_) fun _ s' _ q => wp_pure ⟨rfl, q⟩) fun vs s' q => ?_
  · refine run0 (run5.bind (g := fun i d => _ >>= _) (run6.bind (g := fun i d2 => _ >>= _) (run7.bind (g := fun i r => _) ?_)))
    refine runs_lf run8 (runs_lf run9 (runs_sn (runs_sn (run10.bind (g := fun i Tb => _ >>= _) ?_))))
    exact Runs.assoc (run11.bind (g := fun i c => idChk2 (Ck i) t c) run12)
  · obtain ⟨q1, r', fs', I', ty', ⟨q2, q3⟩, q4⟩ := q
    exact wp_pure ⟨r', fs', I', ty', ⟨q2, q1.trans q3⟩, q4⟩

/-- **The recursion of `check_lam`**, with `check_lam` for fewer clock units. -/
theorem clAt_succ (hops : (lvlOps slot).OK) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : ChIn C T)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr)) {N : Nat} {Sx : Nat → NM.L2.Steps}
    {Cv : Nat × Nat → Nat → Nat → K Bool} {In : Nat × Nat → Nat → Nat → K T2} {Ck : Nat × Nat → T2 → Nat → K Bool}
    (hCk : ∀ (i : Nat × Nat) (t : T2) (a : Nat), i.2 ≠ 0 → Ck (i.1, i.2 + 1) t a = checkT2 (lvlOps slot) i.1 (fun v => whnf2 (lvlOps slot) (Sx i.1) i.2 v) (Cv i) (In i) (Ck i) t a)
    (hWn : ∀ c, WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hCv : CvAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T Cv nn N)
    (hI : InFAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T In nn N) (hCl : ClAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T Ck nn N) :
    ClAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T Ck nn (N + 1) := by
  intro c ty b s I fs w0 n f a hc h ht ha
  rw [Fd_check_lam hctx]
  exact check_lam_wp hops hV hT hE hCk hWn hCv hI hCl (Nat.le_of_lt_succ hc) h ht ha w0
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.clAt_succ
