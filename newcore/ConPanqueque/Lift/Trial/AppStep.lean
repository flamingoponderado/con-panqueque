import ConPanqueque.Lift.Trial.ChkLam

/-!
# Trial: one step of the walk of `infer_app`

**`fr_open0_eng`**: `fr_open` where the body does not use its variable: the argument is not read.  **`pi_cod_walk_pi_wp`**: `pi_cod_walk` at a `∀` row.
**`check_arg_wp`**: an argument node's type against a domain.  **`app_step_pi_wp`**, **`app_step_lam_wp`**: `infer_app_step` is the model's `walkPi2` and `walkLam2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec NRec K VOK VRec T2 Pend2 nodeRow domM frMake piKids usesVar idChk2 checkArg2 WArg nodeArg walkPi2 walkLam2 checkT2 whnf2 rowD internF vdOf)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **`fr_open`** at a body that does not use its variable: the word of the argument is not read. -/
theorem fr_open0_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {f n : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (hn : n < nn) (hu : usesVar fs n = false) (xw : W) :
    wp (Nm.l_fr_open C (I.N n) (I.F f) xw) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun g fs' I' => (frMake f n [0] fs = .ok (g, fs') ∧ ∃ fr, fs'.frames[g]? = some fr) ∧ x = I'.F g) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (hp.evm.nod.sz ▸ hn)⟩
  have hu : e.mask.keep 0 = false := by unfold usesVar at hu; rw [he] at hu; exact hu
  have key : wp (Nm.l_fr_open C (I.N n) (I.F f) xw) (FrGot C s I S nn fs ty (frMake f n [0] fs)) X s := by
    obtain ⟨hrow, ⟨fl, hfl, hfl'⟩, M, ⟨w, hw, hMM⟩, hkeep⟩ := hp.evm.nod.row n e he
    have hff : frMake f n [0] fs = internF ⟨if e.lp then fr.inst else 0, NM.L2.trimGoI (NM.L2.Mask.ofWord M.toNat) 0 (0 :: fr.slots)⟩ fs := by
      unfold NM.L2.frMake
      simp only [he, hf]
      rw [NM.L2.trimGoI_congr hkeep]; rfl
    have hc0 : M &&& 1 = 0 := (bit0 (x := M)).mpr (by rw [← hkeep 0]; exact hu)
    rw [hff]
    unfold Nm.l_fr_open
    show wp (Nm.s_fr_open C _ _ _).1 _ _ _
    dsimp only [Nm.s_fr_open]
    refine wp_ev (a := w) (by exact hw) (wp_retS (wp_seqM (fun vs s' => s = s' ∧ vs = [M, I.N n, I.F f, xw]) ?_ ?_))
    · rcases hMM with ⟨h1, rfl⟩ | ⟨h1, -, h2, -⟩
      · exact wp_ite (fun e => absurd e h1) fun _ => wp_pure ⟨rfl, rfl⟩
      · exact wp_ite (fun _ => wp_ev (a := M) (by exact h2) (wp_pure ⟨rfl, rfl⟩)) fun e => absurd h1 e
    rintro vs s' ⟨rfl, rfl⟩
    refine wp_ite (fun c => ?_) fun c => absurd hc0 c
    refine wp_ev (a := fl) (by exact hfl) ?_
    rw [hfl']
    have key := fr_make_c1_wp (s := s.dec) hV.reg hV.far hp.evc.hX hM hp.evm.far hT hp.evm.frc hp.evm.hint (fun x a1 a2 => hp.evc.dom x a1 (.inl a2)) hf M e.lp (k := 2) (z := 0) hM.st.vpos (.inr ⟨rfl, rfl⟩)
    rw [hM.v0] at key
    exact wp_call (key.imp (fun x s' q => wp_pure q) fun _ _ _ x => wp_throw x)
  refine key.imp ?_ fun _ _ _ x => x
  intro x s' hg
  have hP : ∀ x ∈ [0], x < fs.vals.size := fun x hx => by rw [List.mem_singleton.mp hx]; exact NM.L2.lt_of_get hp.wf.v0
  refine ((EvM.frGot hp.evm hV.sep hp.top hg).eng hV.fuel hCo hJ hp.evc hp.top ?_).imp ?_
  · rintro g fs' I' ⟨q, -⟩
    obtain ⟨c1, c2, -, -, -⟩ := NM.L2.frMake_spec hp.wf he hf hP q
    have c3 := NM.L2.frMake_c q
    exact ⟨c1, c2, hp.cok.mono hp.wf c1 c3, by rw [c3]⟩
  · rintro g fs' I' ⟨q, q2⟩
    obtain ⟨-, -, c3, -, -⟩ := NM.L2.frMake_spec hp.wf he hf hP q
    exact ⟨⟨q, c3⟩, q2⟩

/-- A word of the argument of a binder: the value, or anything where the body does not use it. -/
def ArgW (I : IdMap) (fs : State) (pb va : Nat) (xw : W) : Prop := (VOK fs va ∧ xw = I.V va) ∨ (usesVar fs pb = false ∧ va = 0)

/-- **The codomain at a `∀` row, in the full walk.** -/
theorem pi_cod_og_pi_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (h : EPre L T nn ty b s I fs) {w f pd pb va : Nat} {xw : W} (hx : ArgW I fs pb va xw) (hk : PiRd C s I nn fs w pd pb f) :
    wp (Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100, 95, 111, 103]) [I.V w, xw, 1]) (fun y s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun d fs' I' => Runs (fun i => K.lift (frMake f pb [va]) >>= fun f2 => K.hook (NM.L2.eval ops true i.1 pb f2)) fs d fs' ∧ VOK fs' d ∧ y = I'.V d) s') X s := by
  rw [Fd_pi_cod_og hctx]
  dsimp only [Nm.l_pi_cod_og, Nm.s_pi_cod_og]
  obtain ⟨N, k1, -, k3⟩ := hk.wd
  obtain ⟨fr, hfr⟩ := hk.fr
  refine wp_ev (a := N) (by exact k1) (wp_ev (a := I.N pb) (by exact k3) (wp_ev (a := 9) (by exact hk.tag) (wp_retS (wp_seqI (fun _ _ => False) ?_ fun _ _ q => q.elim))))
  refine wp_ite (fun _ => wp_ev (a := I.F f) (by exact hk.wf) ?_) fun q => absurd rfl q
  have fo : wp (Nm.l_fr_open C (I.N pb) (I.F f) xw) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun g fs' I' => (frMake f pb [va] fs = .ok (g, fs') ∧ ∃ fr, fs'.frames[g]? = some fr) ∧ x = I'.F g) s') X s.dec := by
    rcases hx with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact fr_open_eng (s := s.dec) hV h.dec hfr hk.blt h1
    · exact fr_open0_eng (s := s.dec) hV h.dec hfr hk.blt h1 xw
  refine wp_call (fo.imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s1 ⟨g, fs1, I1, ty1, ⟨⟨q1, fr1, q2⟩, rfl⟩, q3⟩
  refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_popS ?_
  rw [Fd_evalw hctx, ← q3.ext.N]
  refine wp_call ((evalw_eng (s := s1.dec) hops hV hE q3.pre.dec hk.blt q2).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s2 ⟨y, fs2, I2, ty2, ⟨⟨⟨K0, u1⟩, u2⟩, rfl⟩, u3⟩
  refine wp_pure ⟨y, fs2, I2, ty2, ⟨?_, u2, rfl⟩, q3.trans u3⟩
  exact (runs_lift (m := fun _ => frMake f pb [va]) (K0 := 0) fun _ _ => q1).bind (g := fun i f2 => K.hook (NM.L2.eval ops true i.1 pb f2)) (runs_hook (k := fun k => NM.L2.eval ops true k pb g) u1)

/-- **`ensure_pi`** at a type that is a `∀` or a λ-type. -/
theorem ensure_pi_id_wp (hctx : CtxOK C Nm.prog Nm.exns) {x t : W} (ht : ld8 C s.mem (x <<< (5 : Nat) + 20) = some t) (h9 : t = 9 ∨ t = 10) :
    wp (Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 112, 105]) [x]) (fun y s' => y = x ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  have e : Fd (σ := σ) C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 112, 105]) [x] = Nm.l_ensure_pi C x := by unfold Fd; rw [Nm.F_ensure_pi hctx]; rfl
  rw [e]
  dsimp only [Nm.l_ensure_pi, Nm.s_ensure_pi]
  exact wp_ev (a := t) (by exact ht) (wp_ite (fun _ => wp_pure ⟨rfl, rfl, rfl⟩) fun q => wp_ite (fun _ => wp_pure ⟨rfl, rfl, rfl⟩) fun q' => (h9.elim q q').elim)
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b og : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp}

/-- **`pi_cod_walk`** at a `∀` row, full grade. -/
theorem pi_cod_walk_pi_wp (hops : (lvlOps slot).OK) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (ho : OgOK og b) {w pn pf pd pb va : Nat} {xw : W} (hw : VOK fs w) (hr : fs.vals[w]? = some (.pi pn pf))
    (hn : nodeRow fs pn = some (.pi pd pb)) (hx : ArgW I fs pb va xw) :
    wp (Nm.l_pi_cod_walk C (I.V w) xw og) (WRes hctx hD hX slot S T nn ty og b s.mem s.ffi I fs c
      (fun i => (K.lift (frMake pf pb [va]) >>= fun f2 => K.hook (NM.L2.eval (lvlOps slot) true i.1 pb f2)) >>= fun c => pure (T2.val c, none))) X s := by
  have o1 := ho.al; have o2 := ho.lo; have o3 := ho.hi; have o4 := h.top.hi
  have osb : SSBn = 143881404416 := rfl
  have ose : SSE = 148176367616 := rfl
  have hk := h.piRdOf hw hr hn
  show wp (Nm.s_pi_cod_walk C _ _ _).1 _ _ _
  dsimp only [Nm.s_pi_cod_walk]
  refine wp_ev (a := 9) (by exact hk.tag) (wp_retS (wp_seqM (fun vs s' => s' = s ∧ vs = [0, I.V w, xw, og]) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_ite (fun _ => ?_) fun q => absurd rfl q
  obtain ⟨m1, r1, q1, rg1, -⟩ := (OMid.refl h ho).wr hV ho (k := 0) (p := og) (w := 0) rfl (by decide) (BitVec.add_zero og).symm (by decide)
  have p1 := q1.mid.pre
  refine wp_upd (by exact r1) (wp_ev (a := 0) (by exact hG p1.tab.1) (wp_ite (fun _ => ?_) fun q => absurd rfl q))
  refine wp_call ((pi_cod_og_pi_wp (s := St.dec _) hctx hops hV hE p1.dec hx (p1.dec.piRdOf hw hr hn)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s2 ⟨d, fs2, I2, ty2, ⟨a1, a2, rfl⟩, a3⟩
  exact wp_pure ⟨.val d, none, fs2, I2, ty2, c, a1.bind (g := fun _ c => pure (T2.val c, none)) (Runs.pure _ _), a2, rfl, .refl _, (a3.keep og o2 o1 (by omega)).trans rg1, q1.step ho a3⟩

/-- What is assumed of the callees of an argument's check. -/
structure ChkCtx (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar)
    (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) (Cv : Nat × Nat → Nat → Nat → K Bool) (In : Nat × Nat → Nat → Nat → K T2) (Ck : Nat × Nat → T2 → Nat → K Bool) (N : Nat) : Prop where
  ops : (lvlOps slot).OK
  env : EnvN (lvlSvc hctx hD hX slot S)
  ev : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr)
  /-- `check_ty` at a value is `cv` -/
  ckv : ∀ {fs1 fs2 : State} {ta v : Nat} {r : Bool}, Runs (fun i => Cv i ta v) fs1 r fs2 → Runs (fun i => Ck i (.val ta) v) fs1 r fs2
  cv : CvAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T Cv nn N
  inf : InFAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T In nn N
  cl : ClAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T Ck nn N

theorem Fd_check_arg (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [99, 104, 101, 99, 107, 95, 97, 114, 103]) [a0, a1, a2, a3] = Nm.l_check_arg C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_check_arg h]; rfl
theorem Fd_check_arg_slow (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) :
    Fd (σ := σ) C Nm.prog (nm [99, 104, 101, 99, 107, 95, 97, 114, 103, 95, 115, 108, 111, 119]) [a0, a1, a2, a3] = Nm.l_check_arg_slow C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_check_arg_slow h]; rfl

variable {N : Nat} {Cv : Nat × Nat → Nat → Nat → K Bool} {In : Nat × Nat → Nat → Nat → K T2} {Ck : Nat × Nat → T2 → Nat → K Bool}

/-- **`check_arg`**: an argument node's type against a domain. -/
theorem check_arg_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {a f d : Nat} {fr : FRec} (ha : a < nn)
    (hf : fs.frames[f]? = some fr) {ta : T2} (hta : TyR I fs ta) (hd : VOK fs d) :
    wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 97, 114, 103]) [I.N a, I.F f, tyW I ta, I.V d]) (fun _ s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun (_ : Unit) fs' _ => Runs (fun i => checkArg2 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) ta d) fs true fs') s') X s := by
  have hXe := h.evc.hX
  rw [Fd_check_arg hctx]
  dsimp only [Nm.l_check_arg, Nm.s_check_arg]
  cases ta with
  | val tb =>
    have hta : VOK fs tb := hta
    by_cases e : tb = d
    · subst e
      refine wp_ite (fun _ => wp_pure ⟨(), fs, I, ty, ?_, .refl h⟩) fun q => absurd rfl q
      exact (Runs.pure true fs).eq fun i => by unfold checkArg2 idChk2; dsimp only; rw [ite_eq_left rfl]
    refine wp_ite (fun q => absurd (h.V_inj hta hd q) e) fun _ => ?_
    rw [Fd_check_arg_slow hctx]
    refine wp_retS (wp_call ((?_ : wp (Nm.l_check_arg_slow C (I.N a) (I.F f) (I.V tb) (I.V d)) (fun _ s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun (_ : Unit) fs' _ => Runs (fun i => checkArg2 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) (.val tb) d) fs true fs') s') X s.dec).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
    dsimp only [Nm.l_check_arg_slow, Nm.s_check_arg_slow]
    obtain ⟨tg, g1, g2⟩ := h.tagLt hta
    refine wp_ev (a := tg) (by exact g1) (wp_retS (wp_seqM (fun vs s1 => ∃ r fs1 I1 ty1, vs.getD 0 0 = bw r ∧ Runs (fun i => Cv i tb d) fs r fs1 ∧
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) (wp_ite (fun q => absurd q g2) fun _ => ?_) ?_))
    · refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hN) (fun hl => H.cv c ty b s.dec.dec I fs tb d hl h.dec.dec hta hd) ?_
      rintro _ s1 _ ⟨r, fs1, I1, ty1, ⟨q1, rfl⟩, q2⟩
      exact wp_pure ⟨r, fs1, I1, ty1, rfl, q1, q2⟩
    rintro vs s1 ⟨r, fs1, I1, ty1, e0, q1, q2⟩
    refine wp_ite (fun _ => wp_throw (hXe _ _)) fun q => wp_pure ⟨(), fs1, I1, ty1, ?_, q2⟩
    obtain rfl : r = true := by cases r with | true => rfl | false => exact absurd e0 q
    exact (H.ckv q1).eq fun i => by unfold checkArg2 idChk2; dsimp only; rw [ite_eq_right e]
  | lamTy n' f' =>
    have k0 : I.T n' f' ≠ 0 := hta.1
    obtain ⟨-, dn', bn', k1⟩ := hta
    refine wp_ite (fun q => absurd q (h.TneV k0 hd)) fun _ => ?_
    rw [Fd_check_arg_slow hctx]
    refine wp_retS (wp_call ((?_ : wp (Nm.l_check_arg_slow C (I.N a) (I.F f) (I.T n' f') (I.V d)) (fun _ s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun (_ : Unit) fs' _ => Runs (fun i => checkArg2 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) (.lamTy n' f') d) fs true fs') s') X s.dec).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
    dsimp only [Nm.l_check_arg_slow, Nm.s_check_arg_slow]
    refine wp_ev (a := 10) (by exact (h.lmRd k0 k1).tag) (wp_retS (wp_seqM (fun vs s1 => ∃ r sv fs0 fs1 I1 ty1, vs.getD 0 0 = bw r ∧ Evals (lvlOps slot) false a f fs sv fs0 ∧ Runs (fun i => Ck i (.lamTy n' f') d) fs0 r fs1 ∧
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) (wp_ite (fun _ => ?_) fun q => absurd rfl q) ?_))
    · rw [Fd_eval hctx]
      refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hN) (fun _ => eval_eng (s := s.dec.dec) H.ops H.env H.ev h.dec.dec ha hf) ?_
      rintro _ s1 hc1 ⟨sv, fs1, I1, ty1, ⟨⟨q1, q2⟩, rfl⟩, q3⟩
      have q3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := q3
      refine wp_ev (a := nw (vdOf fs1 sv)) (by exact (q3.pre.vdep q2).1) (wp_popS ?_)
      have eT := q3.ext.T n' f' k0
      refine wp_callC (N := N) hc1 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1
        (fun r fs' _ => Runs (fun i => Ck i (.lamTy n' f') d) fs1 r fs' ∧ x = bw r) s') (fun hl => by
          show wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 108, 97, 109]) [_, I.T n' f', I.V d]) _ _ _
          rw [← eT, ← q3.ext.V d hd.2]
          exact H.cl c ty1 b s1.dec I1 fs1 _ n' f' d hl q3.pre.dec ⟨by rw [eT]; exact k0, dn', bn', nodeRow_le q3.le k1⟩ ⟨hd.1, q3.le.vlt hd.2⟩) ?_
      rintro _ s2 _ ⟨r, fs2, I2, ty2, ⟨u1, rfl⟩, u2⟩
      exact wp_pure ⟨r, sv, fs1, fs2, I2, ty2, rfl, q1, u1, q3.trans u2⟩
    rintro vs s1 ⟨r, sv, fs0, fs1, I1, ty1, e0, q0, q1, q2⟩
    refine wp_ite (fun _ => wp_throw (hXe _ _)) fun q => wp_pure ⟨(), fs1, I1, ty1, ?_, q2⟩
    obtain rfl : r = true := by cases r with | true => rfl | false => exact absurd e0 q
    refine Runs.eq (runs_ev (G := fun i _ => Ck i (.lamTy n' f') d) q0 q1) fun i => ?_
    unfold checkArg2 idChk2 nodeArg; rfl

theorem Fd_infer_app_step (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) :
    Fd (σ := σ) C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 112, 112, 95, 115, 116, 101, 112]) [a0, a1, a2, a3, a4] = Nm.l_infer_app_step C a0 a1 a2 a3 a4 := by
  unfold Fd; rw [Nm.F_infer_app_step h]; rfl

theorem runs_chk {α : Type} {k : Nat × Nat → K Bool} {g : Nat × Nat → K α} {fs0 fs1 fs2 : State} {r : α} (h : Runs k fs0 true fs1) (hg : Runs g fs1 r fs2) :
    Runs (fun i => k i >>= fun r => match r with
      | true => g i
      | false => K.fail .internal) fs0 r fs2 :=
  h.bind (g := fun i r => match r with
    | true => g i
    | false => K.fail .internal) hg

/-- Steps before the walk's step. -/
theorem WRes.pre {k : Nat × Nat → K (T2 × Pend2)} {k' : Nat × Nat → K (T2 × Pend2)} {ty1 : Gh} {s1 s2 : St σ} {I1 : IdMap} {fs1 : State} {y : W} (ho : OgOK og b)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (st : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1)
    (hw : WRes hctx hD hX slot S T nn ty1 og b s1.mem s1.ffi I1 fs1 c k y s2) (hr : ∀ r fs', Runs k fs1 r fs' → Runs k' fs r fs') : WRes hctx hD hX slot S T nn ty og b s.mem s.ffi I fs c k' y s2 := by
  obtain ⟨t, p, fs', I', ty', c', a1, a2, a3, a4, a5, a6⟩ := hw
  exact ⟨t, p, fs', I', ty', c', hr _ _ a1, a2, a3, a4, a5, ((OMid.refl h ho).step ho st).trans a6⟩

/-- The first half of `infer_app_step`: the argument is typed, the domain made, the two compared. -/
noncomputable def appPre (C : Ctx) (x a f og : W) : PM σ SR :=
  (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [a, f, 1]).call (fun w_1 =>
    PM.popS List.tail ((Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [x]).call (fun w_2 =>
      PM.popS List.tail ((Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 97, 114, 103]) [a, f, w_1, w_2]).call
        (fun _ => PM.pure (SR.norm [w_2, w_1, x, x, a, f, 1, og])) PM.throw)) PM.throw)) PM.throw

theorem appPre_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {x : W} {a f : Nat} {fr : FRec} (ha : a < nn)
    (hf : fs.frames[f]? = some fr) {Dk : Nat × Nat → K Nat}
    (hDom : ∀ (ty' : Gh) (s' : St σ) (I' : IdMap) (fs' : State), EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      wp (Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [x]) (fun y s2 => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty' b s'.mem s'.ffi I' fs'
        (fun d fs2 I2 => Runs Dk fs' d fs2 ∧ VOK fs2 d ∧ y = I2.V d) s2) X s') :
    wp (appPre C x (I.N a) (I.F f) og) (normQ fun vs s2 => ∃ ta d fsa fsb fs2 I2 ty2, vs = [x, x, I.N a, I.F f, 1, og] ∧ s2.clock ≤ N ∧ Runs (fun i => In i a f) fs ta fsa ∧
      Runs Dk fsa d fsb ∧ Runs (fun i => checkArg2 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) ta d) fsb true fs2 ∧
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2) X s := by
  unfold appPre
  refine wp_callC (N := N) hN (fun hl => H.inf c ty b s.dec I fs a f fr hl h.dec ha hf) ?_
  rintro _ s2 hc2 ⟨ta, fsa, Ia, tya, ⟨q1, q2, rfl⟩, q3⟩
  have q3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs tya s2 Ia fsa := q3
  refine wp_popS (wp_callC (N := N) hc2 (fun _ => hDom tya s2.dec Ia fsa (q3.at rfl rfl)) ?_)
  rintro _ s3 hc3 ⟨d, fsb, Ib, tyb, ⟨u1, u2, rfl⟩, u3⟩
  have u3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn tya b s2.mem s2.ffi Ia fsa tyb s3 Ib fsb := u3
  have hfb : fsb.frames[f]? = some fr := u3.le.frames _ _ (q3.le.frames _ _ hf)
  have q3b := q3.trans u3
  obtain ⟨v1, v2⟩ := q2.step u3
  refine wp_popS (wp_callC (N := N) hc3 (Q' := fun _ s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn tyb b s3.mem s3.ffi Ib fsb
    (fun (_ : Unit) fs' _ => Runs (fun i => checkArg2 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) ta d) fsb true fs') s') (fun hl => by
      show wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 97, 114, 103]) [I.N a, I.F f, tyW Ia ta, Ib.V d]) _ _ _
      rw [← v2, ← q3b.ext.N, ← q3b.ext.F f (Array.getElem?_eq_some_iff.mp hf).1]
      exact check_arg_wp (s := St.dec _) H (Nat.le_of_lt hl) q3b.pre.dec ha hfb v1 u2) ?_)
  rintro _ s4 hc4 ⟨-, fs2, I2, ty2, w1, w2⟩
  exact wp_pure ⟨ta, d, fsa, fsb, fs2, I2, ty2, rfl, hc4, q1, u1, w1, q3b.trans w2⟩

set_option maxHeartbeats 2000000 in
/-- **`infer_app_step`** at a `∀` row. -/
theorem app_step_pi_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (ho : OgOK og b) {w pn pf : Nat} (hw : VOK fs w) (hr : fs.vals[w]? = some (.pi pn pf)) {a f : Nat} {fr : FRec} (ha : a < nn)
    (hf : fs.frames[f]? = some fr) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 112, 112, 95, 115, 116, 101, 112]) [I.V w, I.N a, I.F f, 1, og]) (WRes hctx hD hX slot S T nn ty og b s.mem s.ffi I fs c
      (fun i => walkPi2 (lvlOps slot) i.1 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) w fun t p => pure (t, p))) X s := by
  obtain ⟨pd, pb, hnp⟩ : ∃ pd pb, nodeRow fs pn = some (.pi pd pb) := by
    obtain ⟨⟨e, pd, pb, he, her⟩, -⟩ := h.wf.rows w _ hr
    exact ⟨pd, pb, by unfold nodeRow; rw [he]; exact congrArg some her⟩
  have hk := h.piRdOf hw hr hnp
  rw [Fd_infer_app_step hctx]
  dsimp only [Nm.l_infer_app_step, Nm.s_infer_app_step]
  refine wp_retS (wp_callC (N := N) hN (fun _ => ensure_pi_id_wp (s := s.dec) hctx hk.tag (.inl rfl)) ?_)
  rintro _ s1 hc1 ⟨rfl, e1, e2⟩
  have st1 := (EStep.refl h).at (s' := s1) e1 e2
  refine wp_popS (wp_seqM (fun vs s2 => ∃ ta d fsa fsb fs2 I2 ty2, vs = [I.V w, I.V w, I.N a, I.F f, 1, og] ∧ s2.clock ≤ N ∧ Runs (fun i => In i a f) fs ta fsa ∧
    Runs (fun i => K.lift (domM (lvlOps slot) i.1 (.val w) pd pf)) fsa d fsb ∧ Runs (fun i => checkArg2 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) ta d) fsb true fs2 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2) (wp_ite (fun q => absurd q (by decide)) fun _ => ?_) ?_)
  · refine (appPre_wp (og := og) (x := I.V w) (Dk := fun i => K.lift (domM (lvlOps slot) i.1 (.val w) pd pf)) H hc1 st1.pre ha hf fun ty' s' I' fs' st => ?_).imp ?_ fun _ _ _ x => x
    · have hw' : VOK fs' w := ⟨hw.1, st.le.vlt hw.2⟩
      have hr' := st.le.vals w _ hr
      have q := pi_dom_wp hctx H.ops H.env H.ev st.pre hw' hr' (st.pre.piRdOf hw' hr' (nodeRow_le st.le hnp))
      rw [st.ext.V w hw.2] at q; exact q
    · rintro v s2 q
      cases v with
      | norm vs => obtain ⟨ta, d, fsa, fsb, fs2, I2, ty2, q1, q2, q3, q4, q5, q6⟩ := q; exact ⟨ta, d, fsa, fsb, fs2, I2, ty2, q1, q2, q3, q4, q5, st1.trans q6⟩
      | _ => exact q
  rintro vs s2 ⟨ta, d, fsa, fsb, fs2, I2, ty2, rfl, hc2, run1, run2, run3, st2⟩
  have hw2 : VOK fs2 w := ⟨hw.1, st2.le.vlt hw.2⟩
  have hr2 := st2.le.vals w _ hr
  have hn2 := nodeRow_le st2.le hnp
  have eV2 := st2.ext.V w hw.2
  have eN2 := st2.ext.N
  have hk2 := st2.pre.piRdOf hw2 hr2 hn2
  obtain ⟨N0, k1, -, k3⟩ := hk2.wd
  rw [eV2] at k1
  have ktag := hk2.tag
  rw [eV2] at ktag
  obtain ⟨wm, m1, m2⟩ := st2.pre.nm1 hk.blt
  refine wp_ev (a := N0) (by exact k1) (wp_ev (a := I2.N pb) (by exact k3) (wp_ev (a := wm) (by exact m1) (wp_ev (a := 9) (by exact ktag) (wp_popS (wp_seqM (fun vs s' => s' = s2 ∧
    vs = [wm &&& 1, 0, I.V w, I.V w, I.N a, I.F f, 1, og]) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)))))
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_seqM (fun vs s3 => ∃ va xw fs3 I3 ty3, vs = [wm &&& 1, xw, I.V w, I.V w, I.N a, I.F f, 1, og] ∧ s3.clock ≤ N ∧ ArgW I3 fs3 pb va xw ∧
    Runs (fun i => if usesVar fs2 pb = true then (nodeArg (lvlOps slot) i.1 (In i) f a).val else (nodeArg (lvlOps slot) i.1 (In i) f a).val0) fs2 va fs3 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s'.mem s'.ffi I2 fs2 ty3 s3 I3 fs3) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have hu := m2.mp q
      exact wp_pure ⟨0, 0, fs2, I2, ty2, rfl, hc2, .inr ⟨hu, rfl⟩, runs_el (by rw [hu]; decide) (Runs.pure 0 fs2), .refl st2.pre⟩
    · have hu : usesVar fs2 pb = true := by cases e : usesVar fs2 pb with | true => rfl | false => exact absurd (m2.mpr e) q
      rw [Fd_eval hctx]
      refine wp_callC (N := N) hc2 (Q' := fun y s3 => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s'.mem s'.ffi I2 fs2 (fun v fs' I' => (Evals (lvlOps slot) false a f fs2 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s3)
        (fun _ => by
          show wp (Nm.l_eval C (I.N a) (I.F f)) _ _ _
          rw [← eN2, ← st2.ext.F f (Array.getElem?_eq_some_iff.mp hf).1]
          exact eval_eng (s := St.dec _) H.ops H.env H.ev st2.pre.dec ha (st2.le.frames _ _ hf)) ?_
      rintro _ s3 hc3 ⟨va, fs3, I3, ty3, ⟨⟨⟨K0, q1⟩, q2⟩, rfl⟩, q3⟩
      exact wp_pure ⟨va, _, fs3, I3, ty3, rfl, hc3, .inl ⟨q2, rfl⟩, runs_if hu (runs_lift (m := fun k => NM.L2.eval (lvlOps slot) false k a f) q1), q3⟩
  rintro vs s3 ⟨va, xw, fs3, I3, ty3, rfl, hc3, hxw, run4, st3⟩
  have st23 := st2.trans st3
  have hw3 : VOK fs3 w := ⟨hw.1, st23.le.vlt hw.2⟩
  rw [Fd_pi_cod_walk hctx]
  refine wp_callC (N := N) hc3 (Q' := fun y s4 => WRes hctx hD hX slot S T nn ty3 og b s3.mem s3.ffi I3 fs3 c
      (fun i => (K.lift (frMake pf pb [va]) >>= fun f2 => K.hook (NM.L2.eval (lvlOps slot) true i.1 pb f2)) >>= fun c => pure (T2.val c, none)) y s4) (fun _ => by
    show wp (Nm.l_pi_cod_walk C (I.V w) xw og) _ _ _
    rw [← st23.ext.V w hw.2]
    exact pi_cod_walk_pi_wp (s := St.dec _) H.ops H.env hG H.ev st23.pre.dec ho hw3 (st23.le.vals w _ hr) (nodeRow_le st23.le hnp) hxw) ?_
  rintro y s4 _ hW
  refine wp_pure (hW.pre ho h st23 fun r fs' q => ?_)
  unfold walkPi2
  refine runs_rd (g := fun s => rowD s w) (G := fun i r => match r with
    | .pi pn pf => _
    | _ => K.fail .internal) ?_
  rw [NM.L2.rowD_of hr]
  refine runs_rd (g := fun s => nodeRow s pn) (G := fun i nr => match nr with
    | some (.pi pd pb) => _
    | _ => K.fail .internal) ?_
  rw [hnp]
  refine runs_sn (run1.bind (g := fun i Ta => _ >>= _) (run2.bind (g := fun i d => _ >>= _) (runs_chk run3 ?_)))
  refine runs_rd (g := fun s => usesVar s pb) (G := fun i u => _ >>= _) (run4.bind (g := fun i va => _ >>= _) ?_)
  refine q.eq fun i => ?_
  simp only [kbind_assoc]

set_option maxHeartbeats 2000000 in
/-- **`infer_app_step`** at a λ-type. -/
theorem app_step_lam_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hSu : SubIn C T) (hF : LspFree T) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (ho : OgOK og b) {n f0 : Nat} {p : Pend2} (ht : TyR I fs (.lamTy n f0)) (hO : OgAt C s.mem I fs c.n og (.lamTy n f0) p) {a f : Nat} {fr : FRec} (ha : a < nn)
    (hf : fs.frames[f]? = some fr) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 97, 112, 112, 95, 115, 116, 101, 112]) [I.T n f0, I.N a, I.F f, 1, og]) (WRes hctx hD hX slot S T nn ty og b s.mem s.ffi I fs c
      (fun i => walkLam2 (lvlOps slot) i.1 (In i) (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) n f0 p fun t p => pure (t, p))) X s := by
  have o1 := ho.al; have o2 := ho.lo; have o3 := ho.hi; have o4 := h.top.hi
  have osb : SSBn = 143881404416 := rfl
  have ose : SSE = 148176367616 := rfl
  have h0 : I.T n f0 ≠ 0 := ht.1
  obtain ⟨-, dn, bn, hn⟩ := ht
  have hn : nodeRow fs n = some (.lam dn bn) := hn
  have hR := h.lmRd h0 hn
  rw [Fd_infer_app_step hctx]
  dsimp only [Nm.l_infer_app_step, Nm.s_infer_app_step]
  refine wp_retS (wp_callC (N := N) hN (fun _ => ensure_pi_id_wp (s := s.dec) hctx hR.tag (.inr rfl)) ?_)
  rintro _ s1 hc1 ⟨rfl, e1, e2⟩
  have st1 := (EStep.refl h).at (s' := s1) e1 e2
  refine wp_popS (wp_seqM (fun vs s2 => ∃ ta d fsa fsb fs2 I2 ty2, vs = [I.T n f0, I.T n f0, I.N a, I.F f, 1, og] ∧ s2.clock ≤ N ∧ Runs (fun i => In i a f) fs ta fsa ∧
    Runs (fun i => K.lift (domM (lvlOps slot) i.1 (.lamTy n f0) dn f0)) fsa d fsb ∧ Runs (fun i => checkArg2 (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) ta d) fsb true fs2 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2) (wp_ite (fun q => absurd q (by decide)) fun _ => ?_) ?_)
  · refine (appPre_wp (og := og) (x := I.T n f0) (Dk := fun i => K.lift (domM (lvlOps slot) i.1 (.lamTy n f0) dn f0)) H hc1 st1.pre ha hf fun ty' s' I' fs' st => ?_).imp ?_ fun _ _ _ x => x
    · have eT := st.ext.T n f0 h0
      have q := pi_dom_lam_wp hctx H.ops H.env H.ev st.pre (st.pre.lmRd (by rw [eT]; exact h0) (nodeRow_le st.le hn))
      rw [eT] at q; exact q
    · rintro v s2 q
      cases v with
      | norm vs => obtain ⟨ta, d, fsa, fsb, fs2, I2, ty2, q1, q2, q3, q4, q5, q6⟩ := q; exact ⟨ta, d, fsa, fsb, fs2, I2, ty2, q1, q2, q3, q4, q5, st1.trans q6⟩
      | _ => exact q
  rintro vs s2 ⟨ta, d, fsa, fsb, fs2, I2, ty2, rfl, hc2, run1, run2, run3, st2⟩
  have eT2 := st2.ext.T n f0 h0
  have hR2 := st2.pre.lmRd (by rw [eT2]; exact h0) (nodeRow_le st2.le hn)
  have r1 := hR2.wn; have r2 := hR2.tag
  rw [eT2] at r1 r2
  obtain ⟨wm, m1, -⟩ := st2.pre.nm1 hR2.blt
  refine wp_ev (a := I2.N n) (by exact r1) (wp_ev (a := I2.N bn) (by exact hR2.wb) (wp_ev (a := wm) (by exact m1) (wp_ev (a := 10) (by exact r2) (wp_popS (wp_seqM (fun vs s' => s' = s2 ∧
    vs = [1, 0, I.T n f0, I.T n f0, I.N a, I.F f, 1, og]) (wp_ite (fun _ => wp_ev (a := 0) (by exact hG st2.pre.tab.1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd rfl q)) fun q => absurd rfl q) ?_)))))
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_seqM (fun vs s3 => ∃ va fs3 I3 ty3, vs = [1, I3.V va, I.T n f0, I.T n f0, I.N a, I.F f, 1, og] ∧ s3.clock ≤ N ∧ VOK fs3 va ∧
    Runs (fun i => (nodeArg (lvlOps slot) i.1 (In i) f a).val) fs2 va fs3 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s'.mem s'.ffi I2 fs2 ty3 s3 I3 fs3) ?_ ?_
  · refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
    rw [Fd_eval hctx]
    refine wp_callC (N := N) hc2 (Q' := fun y s3 => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s'.mem s'.ffi I2 fs2 (fun v fs' I' => (Evals (lvlOps slot) false a f fs2 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s3)
      (fun _ => by
        show wp (Nm.l_eval C (I.N a) (I.F f)) _ _ _
        rw [← st2.ext.N, ← st2.ext.F f (Array.getElem?_eq_some_iff.mp hf).1]
        exact eval_eng (s := St.dec _) H.ops H.env H.ev st2.pre.dec ha (st2.le.frames _ _ hf)) ?_
    rintro _ s3 hc3 ⟨va, fs3, I3, ty3, ⟨⟨⟨K0, q1⟩, q2⟩, rfl⟩, q3⟩
    exact wp_pure ⟨va, fs3, I3, ty3, rfl, hc3, q2, runs_lift (m := fun k => NM.L2.eval (lvlOps slot) false k a f) q1, q3⟩
  rintro vs s3 ⟨va, fs3, I3, ty3, rfl, hc3, hva, run4, st3⟩
  have st23 := st2.trans st3
  have eT3 := st23.ext.T n f0 h0
  have hO3 : OgAt C s3.mem I3 fs3 c.n og (.lamTy n f0) p := hO.keep st23.ext st23.le h.tab.2 st23.pre.tab.2 (.refl _) (fun q q1 q2 q3 => st23.keep q (by omega) q1 (by omega)) o1 (by omega)
  rw [Fd_pi_cod_walk hctx]
  refine wp_callC (N := N) hc3 (Q' := fun y s4 => WRes hctx hD hX slot S T nn ty3 og b s3.mem s3.ffi I3 fs3 c (fun i => codLam2 (lvlOps slot) i.1 (In i) n dn bn f0 p va) y s4) (fun hl => by
    show wp (Nm.l_pi_cod_walk C (I.T n f0) (I3.V va) og) _ _ _
    rw [← eT3]
    exact pi_cod_walk_lam_wp (s := St.dec _) H.ops H.env hSu hF hG H.ev H.inf (Nat.le_of_lt hl) st23.pre.dec ho (by rw [eT3]; exact h0) (nodeRow_le st23.le hn) hO3 hva) ?_
  rintro y s4 _ hW
  refine wp_pure (hW.pre ho h st23 fun r fs' q => ?_)
  refine Runs.eq ?_ fun i => congrFun (walkLam2_eq (lvlOps slot) i.1 (In i) (Ck i) (nodeArg (lvlOps slot) i.1 (In i) f a) n f0 p fun t p => pure (t, p)) fs
  refine runs_rd (g := fun s => nodeRow s n) (G := fun i nr => match nr with
    | some (.lam dn bn) => _
    | _ => K.fail .internal) ?_
  rw [hn]
  refine runs_sn (run1.bind (g := fun i Ta => _ >>= _) (run2.bind (g := fun i d => _ >>= _) (runs_chk run3 (run4.bind (g := fun i va => _ >>= _) ?_))))
  exact q.bind (g := fun _ p => pure (p.1, p.2)) (Runs.pure _ _)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.app_step_pi_wp
#print axioms ConPanqueque.Lift.Stores.app_step_lam_wp
