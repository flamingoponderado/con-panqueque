import ConPanqueque.Lift.Trial.CodPairs

/-!
# Trial: a step of the walk at a λ-type

**`codLam2`**: the part of the model's `walkLam2` after the check of the argument (`walkLam2_eq`).  **`pi_cod_walk_lam_wp`**: `pi_cod_walk` at a λ-type, full grade, is
`codLam2`: the body of the root is typed under the root's own variable, and the arguments are substituted at once.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec K VOK VRec T2 Pend2 nodeRow SigOK rootF rootSig domM freshF frMake fvdOf substm substFr walkLam2 checkArg2 WArg)

variable {σ : Type}

/-- **The step after the check of the argument**: `v` is the argument. -/
def codLam2 (ops : AtomOps) (k : Nat) (inf2 : Nat → Nat → K T2) (n dn bn f : Nat) (og : Pend2) (v : Nat) : K (T2 × Pend2) :=
  K.lift (domM ops k (.lamTy n (rootF f og)) dn (rootF f og)) >>= fun d0 =>
    K.lift (freshF (rootF f og) d0) >>= fun x0 =>
      K.lift (frMake (rootF f og) bn [x0]) >>= fun f2 =>
        K.snap >>= fun _ =>
          inf2 bn f2 >>= fun Tb =>
            K.read (fun s => fvdOf s (rootF f og)) >>= fun l =>
              match Tb with
              | .val t => K.lift (substm ((l, v) :: rootSig og) k t) >>= fun r => pure (.val r, none)
              | .lamTy n' f' =>
                K.read (fun s => nodeRow s n') >>= fun nr' =>
                  match nr' with
                  | some (.lam _ _) => K.lift (substFr ((l, v) :: rootSig og) k f') >>= fun fs => pure (.lamTy n' fs, some (n', f', (l, v) :: rootSig og))
                  | _ => K.fail .internal

theorem kpure_bind {α β : Type} (a : α) (f : α → K β) : (pure a : K α) >>= f = f a := funext fun s => pure_bind' a f s
theorem kfail_bind {α β : Type} (e : NM.L2.Err) (f : α → K β) : (K.fail e : K α) >>= f = K.fail e := rfl

theorem walkLam2_eq {γ : Type} (ops : AtomOps) (k : Nat) (inf2 : Nat → Nat → K T2) (chk2 : T2 → Nat → K Bool) (g : WArg) (n f : Nat) (og : Pend2) (cont : T2 → Pend2 → K γ) :
    walkLam2 ops k inf2 chk2 g n f og cont = K.read (fun s => nodeRow s n) >>= fun nr => match nr with
      | some (.lam dn bn) => K.snap >>= fun _ => g.ty >>= fun Ta => K.lift (domM ops k (.lamTy n f) dn f) >>= fun d => checkArg2 chk2 g Ta d >>= fun r => match r with
        | true => g.val >>= fun va => codLam2 ops k inf2 n dn bn f og va >>= fun p => cont p.1 p.2
        | false => K.fail .internal
      | _ => K.fail .internal := by
  unfold walkLam2
  congr 1; funext nr
  split
  · congr 1; funext _; congr 1; funext Ta; congr 1; funext d; congr 1; funext r
    cases r with
    | false => rfl
    | true =>
      dsimp only
      congr 1; funext va
      unfold codLam2
      simp only [kbind_assoc]
      congr 1; funext d0; congr 1; funext x0; congr 1; funext f2; congr 1; funext _; congr 1; funext Tb; congr 1; funext l
      cases Tb with
      | val t => dsimp only; simp only [kbind_assoc, kpure_bind]
      | lamTy n' f' =>
        dsimp only
        simp only [kbind_assoc]
        congr 1; funext nr'
        split
        · simp only [kbind_assoc, kpure_bind]
        · rename_i h
          split
          · exact absurd rfl (h _ _)
          · rfl
  · rename_i h
    split
    · exact absurd rfl (h _ _)
    · rfl

theorem Fd_pi_cod_walk {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a c d : W) :
    Fd (σ := σ) C Nm.prog (nm [112, 105, 95, 99, 111, 100, 95, 119, 97, 108, 107]) [a, c, d] = Nm.l_pi_cod_walk C a c d := by
  unfold Fd; rw [Nm.F_pi_cod_walk h]; rfl
theorem Fd_substm {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a c d : W) : Fd (σ := σ) C Nm.prog (nm [115, 117, 98, 115, 116, 109]) [a, c, d] = Nm.l_substm C a c d := by
  unfold Fd; rw [Nm.F_substm h]; rfl

/-- **`infer(n, env, 1)` at the full grade**, whatever pairs are in use. -/
def InFAt {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar}
    {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (In : Nat × Nat → Nat → Nat → K T2) (nn N : Nat) : Prop :=
  ∀ (c : Lsp) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (n f : Nat) (fr : FRec), s.clock < N → EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs →
    n < nn → fs.frames[f]? = some fr → wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N n, I.F f, 1]) (fun x s' =>
      ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs (fun t fs' I' => Runs (fun i => In i n f) fs t fs' ∧ TyR I' fs' t ∧ x = tyW I' t) s') X s

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b og : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp} {In : Nat × Nat → Nat → Nat → K T2}

/-- **What a step of the walk gives**: a type and its origin. -/
def WRes (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar)
    (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) (ty : Gh) (og b : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State) (c : Lsp)
    (k : Nat × Nat → K (T2 × Pend2)) (y : W) (s' : St σ) : Prop :=
  ∃ t p fs' I' ty' c', Runs k fs (t, p) fs' ∧ TyR I' fs' t ∧ y = tyW I' t ∧ c.Le c' ∧ OgAt C s'.mem I' fs' c'.n og t p ∧
    OMid (lvlSvc hctx hD hX slot S) (T.withLsp c') nn ty og b m φ I fs ty' s' I' fs'

theorem EPre.lspn {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) : ld64 C s.mem 68719477848 = some (nw c.n) := by
  have q := h.tab.2.cnt
  rw [show (68719477848 : W) = LSPN from rfl, ld64, ite_eq_left (lspn_dom hD)]; exact congrArg some q

theorem EPre.tlt {L : LvlSvc σ C (lvlOps slot) X} {T : RestSvc σ L.A} (h : EPre L T nn ty b s I fs) {n f : Nat} (h0 : I.T n f ≠ 0) : (I.T n f).toNat < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨v1, v2, v3, v4⟩ := hM.st.taux h0
  omega

/-- The number of pairs, from the address behind them. -/
theorem cnt_eq {cn k : Nat} (h : cn + k < 33554416) : (s8 (pairA (cn + 1)) k - 152471339008) >>> (3 : Nat) - nw cn = nw (k + 1) := by
  have e1 := pairA_nat (n := cn + 1) (by omega)
  have e2 := s8_nat (p := pairA (cn + 1)) (j := k) (by omega)
  have e : s8 (pairA (cn + 1)) k - 152471339008 = BitVec.ofNat 64 (8 * (cn + 1 + k)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, e2, e1, BitVec.toNat_ofNat, show (152471339008 : W).toNat = 152471339008 from rfl]; omega
  rw [e]
  have e3 : BitVec.ofNat 64 (8 * (cn + 1 + k)) >>> (3 : Nat) = nw (cn + 1 + k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nw_toNat (by omega), BitVec.toNat_ofNat]; omega
  rw [e3]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), nw_toNat (by omega)]; omega

theorem nw_add' {a b : Nat} (h : a + b < 2 ^ 32) : nw a + nw b = nw (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), nw_toNat h]; omega

/-- A value is not a λ-type row. -/
theorem EPre.tagLt {L : LvlSvc σ C (lvlOps slot) X} {T : RestSvc σ L.A} (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    ∃ t, ld8 C s.mem (I.V v <<< (5 : Nat) + 20) = some t ∧ t ≠ 10 := by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨h1, h2⟩ := h.vtag hv.1 hr
  refine ⟨_, h1, ?_⟩
  cases r with
  | lit k x =>
    have := h2.2.1
    intro e
    have e := congrArg BitVec.toNat (show nw k = 10 from e)
    rw [nw_toNat (by omega), show (10 : W).toNat = 10 from rfl] at e; omega
  | _ => simp only [tagW] <;> decide

/-- The root of an origin, as the program reads it. -/
theorem OgAt.root {m : W → W} {n f dn bn : Nat} {p : Pend2} {cn : Nat} (_hn : nodeRow fs n = some (.lam dn bn)) (h0 : I.T n f ≠ 0) (h : OgAt C m I fs cn og (.lamTy n f) p) (_hc : cn ≤ 33554416) :
    I.T n (rootF f p) ≠ 0 ∧ SigOK fs (rootSig p) ∧ ∃ off, off + (rootSig p).length ≤ cn ∧ PairsAt C m I.V (pairA off) (rootSig p) ∧ ∃ w, ld32 C m og = some w ∧
      ((w = I.T n f ∧ ld32 C m (og + 4) = some (I.T n (rootF f p)) ∧ ld32 C m (og + 8) = some (nw off) ∧ ld32 C m (og + 12) = some (nw (rootSig p).length)) ∨
        (w ≠ I.T n f ∧ rootF f p = f ∧ off = 0 ∧ (rootSig p).length = 0)) := by
  cases p with
  | none =>
    exact ⟨h0, (fun p hp => nomatch hp : SigOK fs []), 0, Nat.zero_le _, ⟨by rw [pairA_nat (Nat.zero_le _)], by rw [pairA_nat (Nat.zero_le _)]; omega, by rw [pairA_nat (Nat.zero_le _)]; decide,
      (fun p hp => nomatch hp), (fun i p hp => nomatch hp)⟩, 0, h, .inr ⟨fun e => h0 e.symm, rfl, rfl, rfl⟩⟩
  | some p =>
    obtain ⟨n0, f0, τ⟩ := p
    obtain ⟨f', off, e, h1, h2, r0, r1, r2, r3, h4, h5, h6⟩ := h
    obtain ⟨rfl, rfl⟩ := T2.lamTy.inj e
    exact ⟨h2, h5, off, h4, h6, _, r0, .inl ⟨rfl, r1, r2, r3⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`pi_cod_walk`** at a λ-type, full grade. -/
theorem pi_cod_walk_lam_wp (hops : (lvlOps slot).OK) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hS : SubIn C T) (hF : LspFree T)
    (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr)) {N : Nat} (hI : InFAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T In nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (ho : OgOK og b) {n f dn bn : Nat} {p : Pend2} (h0 : I.T n f ≠ 0) (hn : nodeRow fs n = some (.lam dn bn))
    (hO : OgAt C s.mem I fs c.n og (.lamTy n f) p) {x : Nat} (hx : VOK fs x) :
    wp (Nm.l_pi_cod_walk C (I.T n f) (I.V x) og) (WRes hctx hD hX slot S T nn ty og b s.mem s.ffi I fs c (fun i => codLam2 (lvlOps slot) i.1 (In i) n dn bn f p x)) X s := by
  have hXe := h.evc.hX
  have hcn := h.tab.2.lt
  obtain ⟨hr0, hσ, off, hof, hps, w, rw0, hrt⟩ := hO.root hn h0 hcn
  have hR := h.lmRd h0 hn
  unfold codLam2
  generalize rootF f p = f0 at hr0 hrt ⊢
  generalize rootSig p = τ at hσ hof hps hrt ⊢
  show wp (Nm.s_pi_cod_walk C _ _ _).1 _ _ _
  dsimp only [Nm.s_pi_cod_walk]
  refine wp_ev (a := 10) (by exact hR.tag) (wp_retS (wp_seqM (fun vs s' => s' = s ∧ vs = [1, I.T n f, I.V x, og]) ?_ ?_))
  · exact wp_ite (fun _ => wp_ev (a := 0) (by exact hG h.tab.1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd rfl q)) fun q => absurd rfl q
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_ite (fun q => absurd q (show ¬ (1 : W) = 0 by decide)) fun _ => ?_
  refine wp_ev (a := w) (by exact rw0) (wp_popS (wp_seqM (fun vs s1 => s1 = s' ∧ vs = [nw τ.length, nw off, I.T n f0, 1, I.T n f, I.V x, og]) ?_ ?_))
  · rcases hrt with ⟨q0, q1, q2, q3⟩ | ⟨q0, rfl, rfl, q3⟩
    · exact wp_ite (fun _ => wp_ev (by exact q1) (wp_ev (by exact q2) (wp_ev (by exact q3) (wp_pure ⟨rfl, rfl⟩)))) fun q => absurd q0 q
    · exact wp_ite (fun q => absurd q q0) fun _ => wp_pure ⟨rfl, by rw [q3]; rfl⟩
  rintro vs s1 ⟨rfl, rfl⟩
  obtain ⟨m1, r1, o1, rg1, -⟩ := (OMid.refl h ho).wr hV ho (k := 0) (p := og) (w := 0) rfl (by decide) (BitVec.add_zero og).symm (by decide)
  refine wp_upd (by exact r1) ?_
  have p1 := o1.mid.pre
  have hR1 := p1.lmRd hr0 hn
  refine wp_ev (a := I.N n) (by exact hR1.wn) (wp_ev (a := I.N bn) (by exact hR1.wb) (wp_popS (wp_callC (N := N) hN (fun _ => pi_dom_lam_wp hctx hops hV hE (s := St.dec _) p1.dec (p1.dec.lmRd hr0 hn)) ?_)))
  rintro _ s2 hc2 ⟨d, fs2, I2, ty2, ⟨run2, vd2, rfl⟩, st2⟩
  have eT2 := st2.ext.T n f0 hr0
  have hn2 := nodeRow_le st2.le hn
  have hR2 := st2.pre.lmRd (by rw [eT2]; exact hr0) hn2
  obtain ⟨fr0, hfr0⟩ := hR2.fr
  have hfd := st2.pre.fdep (Array.getElem?_eq_some_iff.mp hfr0).1
  refine wp_ev (a := nw (fvdOf fs2 f0)) (by rw [← eT2]; exact hR2.dep) (wp_popS (wp_callC (N := N) hc2 (fun _ => fresh_wp (s := St.dec _) st2.pre.dec hV hfd.2 vd2) ?_))
  rintro _ s3 hc3 ⟨xc, fs3, I3, ty3, ⟨run3, vx3, rfl⟩, st3⟩
  have st3 := st2.trans st3
  have eT3 := st3.ext.T n f0 hr0
  have hR3 := st3.pre.lmRd (by rw [eT3]; exact hr0) (nodeRow_le st3.le hn)
  obtain ⟨fr1, hfr1⟩ := hR3.fr
  refine wp_ev (a := I3.F f0) (by rw [← eT3]; exact hR3.wf) (wp_popS ?_)
  refine wp_callC (N := N) hc3 (fun _ => (by rw [← st3.ext.N]; exact fr_open_eng (s := St.dec _) hV st3.pre.dec hfr1 hR3.blt vx3)) ?_
  rintro _ s4 hc4 ⟨g, fs4, I4, ty4, ⟨⟨run4, frg, hfrg⟩, rfl⟩, st4⟩
  have st4 := st3.trans st4
  refine wp_popS (wp_callC (N := N) hc4 (fun hl => (by rw [← st4.ext.N]; exact hI c ty4 b s4.dec I4 fs4 bn g frg hl st4.pre.dec hR3.blt hfrg)) ?_)
  rintro _ s5 hc5 ⟨t, fs5, I5, ty5, ⟨run5, tyt, rfl⟩, st5⟩
  have st45 := st5
  have st5 := st4.trans st5
  have hvs := st5.pre.nvals
  have hl2 : fvdOf fs2 f0 < 2 ^ 32 := by have := hfd.2; have := st2.pre.nvals; omega
  refine wp_ev (a := nw c.n) (by exact st5.pre.lspn) (wp_ite (fun _ => wp_throw (hXe _ _)) fun q => ?_)
  have hct : c.n + τ.length < 33554416 := by
    have q : ¬ (33554416 : W) ≤ nw c.n + nw τ.length := q
    rw [nw_add' (by omega), BitVec.le_def, nw_toNat (by omega), show (33554416 : W).toNat = 33554416 from rfl] at q; omega
  refine wp_ite (fun q => absurd q (h.V_ne hx)) fun _ => ?_
  have ecn := pairA_nat (n := c.n) (by omega)
  have ec1 := pairA_nat (n := c.n + 1) (by omega)
  have eof := pairA_nat (n := off) (by omega)
  have dcn : C.dom (pairA c.n) = true := lsp_dom hD (by omega) (by omega) (by omega)
  refine wp_st64 (by rw [pairA_eq (by omega)]; exact dcn) ?_
  rw [pairA_eq (n := c.n) (by omega)]
  have eq0 : pairA c.n + 8 = pairA (c.n + 1) := s8_succ _ _
  have eadd : pairA off + nw τ.length <<< (3 : Nat) = s8 (pairA off) τ.length := by rw [shl3 (by omega)]; rfl
  refine wp_popS (wp_seqM (fun vs s7 => vs = s8 (pairA (c.n + 1)) τ.length :: nw c.n :: tyW I5 t :: [I4.F g, I3.V xc, nw (fvdOf fs2 f0), I2.V d, I.N bn, nw τ.length, nw off, I.T n f0, 1, I.T n f, I.V x, og] ∧
    s7.ffi = s5.ffi ∧ s7.clock ≤ N ∧ (∀ j, j < τ.length → s7.mem (s8 (pairA (c.n + 1)) j) = s5.mem (s8 (pairA off) j)) ∧
    s7.mem (pairA c.n) = nw (fvdOf fs2 f0) ||| I.V x <<< (32 : Nat) ∧ ∀ q : W, q.toNat < 152471339008 + 8 * c.n ∨ 153008209920 ≤ q.toNat → s7.mem q = s5.mem q) ?_ ?_)
  · have ep := pairA_eq (n := off) (by omega)
    refine wp_popS (copy64_wp (p := 152471339008 + nw off <<< (3 : Nat)) (q := pairA c.n + 8) (e := 152471339008 + nw off <<< (3 : Nat) + nw τ.length <<< (3 : Nat)) (n := τ.length) (by rw [ep]; exact eadd)
      (.inl (by rw [ep, eq0]; omega)) (by rw [ep]; omega) (by rw [eq0]; omega)
      (fun j hj => by rw [ep]; have := s8_nat (p := pairA off) (j := j) (by omega); exact lsp_dom hD (by omega) (by omega) (by omega))
      (fun j hj => by rw [eq0]; have := s8_nat (p := pairA (c.n + 1)) (j := j) (by omega); exact lsp_dom hD (by omega) (by omega) (by omega))
      (fun a b => (152471339008 + nw off <<< (3 : Nat) + nw τ.length <<< (3 : Nat)) :: a :: b :: nw c.n :: tyW I5 t :: [I4.F g, I3.V xc, nw (fvdOf fs2 f0), I2.V d, I.N bn, nw τ.length, nw off, I.T n f0, 1, I.T n f, I.V x, og])
      (fun _ _ _ => rfl) (fun _ _ => rfl) fun s7 f7 c7 m7 k7 => ?_)
    rw [ep, eq0] at m7
    rw [eq0] at k7
    refine ⟨by rw [eq0]; rfl, f7, Nat.le_trans c7 hc5, fun j hj => ?_, ?_, fun q hq => ?_⟩
    · have := s8_nat (p := pairA off) (j := j) (by omega)
      rw [m7 j hj]; exact upd1_ne _ _ (ne_of_toNat (by omega))
    · refine (k7 _ fun j hj => ne_of_toNat ?_).trans (upd1_self _ _ _)
      have := s8_nat (p := pairA (c.n + 1)) (j := j) (by omega); omega
    · refine (k7 _ fun j hj e => ?_).trans (upd1_ne _ _ fun e => ?_)
      · have := s8_nat (p := pairA (c.n + 1)) (j := j) (by omega); rw [e] at hq; omega
      · rw [e] at hq; omega
  rintro vs s7 ⟨rfl, f7, c7, cp7, w7, m7⟩
  have elsp : LSPN.toNat = 68719477848 := rfl
  refine wp_st64 (lspn_dom hD) (wp_popS ?_)
  have ecnt := cnt_eq (cn := c.n) (k := τ.length) hct
  -- the new snapshot
  generalize hm8 : upd1 s7.mem 68719477848 _ = m8
  have e8 : m8 LSPN = nw (c.n + τ.length + 1) := by
    rw [← hm8]; refine (upd1_self _ _ _).trans ?_
    show nw c.n + ((s8 (pairA (c.n + 1)) τ.length - 152471339008) >>> (3 : Nat) - nw c.n) = _
    rw [ecnt, nw_add' (by omega)]; rfl
  have m8o : ∀ q, q ≠ LSPN → m8 q = s7.mem q := fun q hq => by rw [← hm8]; exact upd1_ne _ _ hq
  have ls8 : LspS ⟨c.n + τ.length + 1, m8⟩ m8 := ⟨e8, by show c.n + τ.length + 1 ≤ 33554416; omega, fun _ _ _ => rfl⟩
  have m8a : ∀ q : W, 152471339008 ≤ q.toNat → q.toNat < 152471339008 + 8 * c.n → m8 q = s5.mem q := fun q h1 h2 =>
    (m8o q (ne_of_toNat (by omega))).trans (m7 q (.inl h2))
  have m85 : ∀ q, ¬ LspOwn q → m8 q = s5.mem q := fun q hq => (m8o q fun e => hq (.inr e)).trans (m7 q (by
    rcases Nat.lt_or_ge q.toNat 152471339008 with q1 | q1
    · exact .inl (by omega)
    · exact .inr (Nat.le_of_not_lt fun q2 => hq (.inl ⟨q1, q2⟩))))
  have ls5 := st5.pre.tab.2
  have hle8 : c.Le ⟨c.n + τ.length + 1, m8⟩ := ⟨by show c.n ≤ c.n + τ.length + 1; omega, fun q h1 h2 => (m8a q h1 h2).trans (ls5.prs q h1 h2)⟩
  have st8 := st5.pre.lsp (s' := { s7 with mem := m8 }) hV hF (by show SameF s5.ffi s7.ffi; rw [f7]; exact SameF.refl _) m85 ls8
  have eVx : I5.V x = I.V x := st5.ext.V x hx.2
  have hps5 : PairsAt C s5.mem I5.V (pairA off) τ :=
    p1.tab.2.pairs ls5 (Lsp.Le.refl c) (h.tab.2.pairs p1.tab.2 (Lsp.Le.refl c) hps (by omega) fun _ _ => rfl) (by omega) fun p hp => st5.ext.V _ (hσ p hp).2
  have hps8 : PairsAt C m8 I5.V (pairA c.n) ((fvdOf fs2 f0, x) :: τ) := by
    refine pairs_cons hD hps5 hof hct hl2 (st5.pre.vlt ⟨hx.1, st5.le.vlt hx.2⟩) ?_ fun j hj => ?_
    · rw [m8o _ (ne_of_toNat (by omega)), w7, eVx]
    · have := s8_nat (p := pairA (c.n + 1)) (j := j) (by omega)
      exact (m8o _ (ne_of_toNat (by omega))).trans (cp7 j hj)
  have hσ5 : SigOK fs5 ((fvdOf fs2 f0, x) :: τ) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hx.1, st5.le.vlt hx.2⟩
    · exact ⟨(hσ p hp).1, st5.le.vlt (hσ p hp).2⟩
  have st8 := st5.trans' st8
  -- the model, up to the substitution
  have hf0 : f0 < fs.frames.size := by obtain ⟨fr, q⟩ := hR1.fr; exact (Array.getElem?_eq_some_iff.mp q).1
  have hfe : fvdOf fs5 f0 = fvdOf fs2 f0 := by unfold fvdOf; rw [NM.L2.absF_le' h.wf st5.le hf0, NM.L2.absF_le' h.wf st2.le hf0]
  have hn2 : (s8 (pairA (c.n + 1)) τ.length - 152471339008) >>> (3 : Nat) - nw c.n = nw ((fvdOf fs2 f0, x) :: τ).length := ecnt
  have hnz : nw ((fvdOf fs2 f0, x) :: τ).length ≠ 0 := fun e => by
    have q := congrArg BitVec.toNat e
    rw [nw_toNat (by rw [List.length_cons]; omega), List.length_cons, show (0 : W).toNat = 0 from rfl] at q; omega
  have hbhi := h.top.hi
  have hbe : SSE = 148176367616 := rfl
  have hsb : SSBn = 143881404416 := rfl
  have ho1 := ho.al; have ho2 := ho.lo; have ho3 := ho.hi
  cases t with
  | val v =>
    have hv5 : VOK fs5 v := tyt
    refine wp_seqM (fun vs s9 => ∃ r fs9 I9 ty9, vs = I9.V r :: nw ((fvdOf fs2 f0, x) :: τ).length :: s8 (pairA (c.n + 1)) τ.length :: nw c.n :: I5.V v ::
        [I4.F g, I3.V xc, nw (fvdOf fs2 f0), I2.V d, I.N bn, nw τ.length, nw off, I.T n f0, 1, I.T n f, I.V x, og] ∧
      (∃ K, ∀ k, K ≤ k → substm ((fvdOf fs2 f0, x) :: τ) k v fs5 = .ok (r, fs9)) ∧ VOK fs9 r ∧ VOK fs9 v ∧ I9.V v = I5.V v ∧ s9.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp ⟨c.n + τ.length + 1, m8⟩) nn ty b m1 s1.ffi I fs ty9 s9 I9 fs9) ?_ ?_
    · refine wp_ite (fun q => absurd (hn2 ▸ q) hnz) fun _ => ?_
      rw [Fd_substm hctx]
      refine wp_callC (N := N) c7 (Q' := fun x' s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp ⟨c.n + τ.length + 1, m8⟩) nn ty5 b m8 s7.ffi I5 fs5 (fun r fs' I' =>
        (∃ K, ∀ k, K ≤ k → substm ((fvdOf fs2 f0, x) :: τ) k v fs5 = .ok (r, fs')) ∧ VOK fs' r ∧ x' = I'.V r ∧ PairsAt C s'.mem I'.V (pairA c.n) ((fvdOf fs2 f0, x) :: τ)) s') (fun _ => ?_) ?_
      · have q := substm_wp (s := St.dec { s7 with mem := m8 }) hV hS.withLsp st8.pre.dec hσ5 hps8 hv5
        show wp (Nm.l_substm C (I5.V v) (152471339008 + nw c.n <<< (3 : Nat)) ((s8 (pairA (c.n + 1)) τ.length - 152471339008) >>> (3 : Nat) - nw c.n)) _ _ _
        rw [hn2, pairA_eq (by omega)]; exact q
      · rintro _ s9 hc9 ⟨r, fs9, I9, ty9, ⟨q1, q2, rfl, -⟩, st9⟩
        refine wp_pure ⟨r, fs9, I9, ty9, ?_, q1, q2, ⟨hv5.1, st9.le.vlt hv5.2⟩, st9.ext.V v hv5.2, hc9, st8.trans st9⟩
        rw [← hn2]; rfl
    rintro vs s9 ⟨r, fs9, I9, ty9, rfl, ⟨K0, q1⟩, q2, q3, q4, hc9, st9⟩
    obtain ⟨tg, t1, t2⟩ := st9.pre.tagLt q3
    have ls9 := st9.pre.tab.2
    refine wp_ev (a := tg) (by rw [← q4]; exact t1) (wp_seqM (fun vs s10 => vs.getD 0 0 = I9.V r ∧ s10 = { s9 with mem := upd1 s9.mem LSPN (nw c.n) })
      (wp_ite (fun q => absurd q t2) fun _ => wp_st64 (lspn_dom hD) (wp_pure ⟨rfl, rfl⟩)) ?_)
    rintro vs s10 ⟨ev, rfl⟩
    have hls : LspS c (upd1 s9.mem LSPN (nw c.n)) := ⟨upd1_self _ _ _, hcn, fun q h1 h2 => by
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), ls9.prs q h1 (by show q.toNat < 152471339008 + 8 * (c.n + τ.length + 1); omega)]; exact hle8.2 q h1 h2⟩
    have st10 := st9.trans' (st9.pre.lsp (s' := { s9 with mem := upd1 s9.mem LSPN (nw c.n) }) hV hF (SameF.refl _) (fun q hq => upd1_ne _ _ fun e => hq (.inr e)) hls)
    refine wp_pure ⟨.val r, none, fs9, I9, ty9, c, ?_, q2, ev, Lsp.Le.refl _, ?_, o1.step ho st10⟩
    · refine run2.bind (runs_lf run3 (runs_lf run4 (runs_sn (run5.bind (runs_rd ?_)))))
      rw [hfe]
      exact (runs_lift (m := fun k => substm ((fvdOf fs2 f0, x) :: τ) k v) (K0 := K0) q1).bind (g := fun _ r => pure (T2.val r, none)) (Runs.pure _ _)
    · exact (st10.keep og ho2 ho1 (by omega)).trans rg1
  | lamTy n' f' =>
    obtain ⟨ht0, dn', bn', hnt⟩ := tyt
    have hnt : nodeRow fs5 n' = some (.lam dn' bn') := hnt
    have ht0 : I5.T n' f' ≠ 0 := ht0
    refine wp_seqM (fun vs s9 => ∃ f2 fs9 I9 ty9, vs = I9.T n' f2 :: nw ((fvdOf fs2 f0, x) :: τ).length :: s8 (pairA (c.n + 1)) τ.length :: nw c.n :: I5.T n' f' ::
        [I4.F g, I3.V xc, nw (fvdOf fs2 f0), I2.V d, I.N bn, nw τ.length, nw off, I.T n f0, 1, I.T n f, I.V x, og] ∧
      (∃ K, ∀ k, K ≤ k → substFr ((fvdOf fs2 f0, x) :: τ) k f' fs5 = .ok (f2, fs9)) ∧ TyR I9 fs9 (.lamTy n' f2) ∧ I9.T n' f' = I5.T n' f' ∧ nodeRow fs9 n' = some (.lam dn' bn') ∧
      SigOK fs9 ((fvdOf fs2 f0, x) :: τ) ∧ PairsAt C s9.mem I9.V (pairA c.n) ((fvdOf fs2 f0, x) :: τ) ∧ s9.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp ⟨c.n + τ.length + 1, m8⟩) nn ty b m1 s1.ffi I fs ty9 s9 I9 fs9) ?_ ?_
    · refine wp_ite (fun q => absurd (hn2 ▸ q) hnz) fun _ => ?_
      rw [Fd_substm hctx]
      refine wp_callC (N := N) c7 (Q' := fun x' s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp ⟨c.n + τ.length + 1, m8⟩) nn ty5 b m8 s7.ffi I5 fs5 (fun f2 fs' I' =>
        (∃ K, ∀ k, K ≤ k → substFr ((fvdOf fs2 f0, x) :: τ) k f' fs5 = .ok (f2, fs')) ∧ x' = I'.T n' f2 ∧ TyR I' fs' (.lamTy n' f2) ∧ PairsAt C s'.mem I'.V (pairA c.n) ((fvdOf fs2 f0, x) :: τ)) s') (fun _ => ?_) ?_
      · have q := substm_lam_wp (s := St.dec { s7 with mem := m8 }) hV hS.withLsp st8.pre.dec hσ5 hps8 ht0 hnt
        show wp (Nm.l_substm C (I5.T n' f') (152471339008 + nw c.n <<< (3 : Nat)) ((s8 (pairA (c.n + 1)) τ.length - 152471339008) >>> (3 : Nat) - nw c.n)) _ _ _
        rw [hn2, pairA_eq (by omega)]; exact q
      · rintro _ s9 hc9 ⟨f2, fs9, I9, ty9, ⟨q1, rfl, q2, q3⟩, st9⟩
        refine wp_pure ⟨f2, fs9, I9, ty9, ?_, q1, q2, st9.ext.T n' f' ht0, nodeRow_le st9.le hnt, fun p hp => ⟨(hσ5 p hp).1, st9.le.vlt (hσ5 p hp).2⟩, q3, hc9, st8.trans st9⟩
        rw [← hn2]; rfl
    rintro vs s9 ⟨f2, fs9, I9, ty9, rfl, ⟨K0, q1⟩, q2, q3, q4, q5, q6, hc9, st9⟩
    have hR9 := st9.pre.lmRd (by rw [q3]; exact ht0) q4
    have o9 := o1.step ho st9
    have t12 : (nw c.n).toNat < 2 ^ 32 := by rw [nw_toNat (by omega)]; omega
    have hlen : ((fvdOf fs2 f0, x) :: τ).length = τ.length + 1 := rfl
    have t13 : (nw ((fvdOf fs2 f0, x) :: τ).length).toNat < 2 ^ 32 := by rw [nw_toNat (by omega)]; omega
    have g4 : (og + 4).toNat = og.toNat + 4 := addK og 4 (by omega)
    have g8 : (og + 8).toNat = og.toNat + 8 := addK og 8 (by omega)
    have g12 : (og + 12).toNat = og.toNat + 12 := addK og 12 (by omega)
    obtain ⟨ma, a1, oa, a2, a3⟩ := o9.wr hV ho (k := 0) (p := og) (w := I9.T n' f2) rfl (by decide) (BitVec.add_zero og).symm (st9.pre.tlt q2.1)
    obtain ⟨mb, b1', ob, b2, b3⟩ := oa.wr hV ho (k := 4) (p := og + 4) (w := I5.T n' f') rfl (by decide) rfl (st5.pre.tlt ht0)
    obtain ⟨mc, c1, oc, c2, c3⟩ := ob.wr hV ho (k := 8) (p := og + 8) (w := nw c.n) rfl (by decide) rfl t12
    obtain ⟨md, d1, od, d2, d3⟩ := oc.wr hV ho (k := 12) (p := og + 12) (w := nw ((fvdOf fs2 f0, x) :: τ).length) rfl (by decide) rfl t13
    refine wp_ev (a := 10) (by rw [← q3]; exact hR9.tag) (wp_seqM (fun vs s10 => vs.getD 0 0 = I9.T n' f2 ∧ s10 = { s9 with mem := md })
      (wp_ite (fun _ => wp_upd (m := ma) (by exact a1) (wp_upd (m := mb) (by exact b1') (wp_upd (m := mc) (by exact c1) (wp_upd (m := md) (by exact d1) (wp_pure ⟨rfl, rfl⟩))))) fun q => absurd rfl q) ?_)
    rintro vs s10 ⟨ev, rfl⟩
    refine wp_pure ⟨.lamTy n' f2, some (n', f', (fvdOf fs2 f0, x) :: τ), fs9, I9, ty9, _, ?_, q2, ev, hle8, ?_, od⟩
    · refine run2.bind (runs_lf run3 (runs_lf run4 (runs_sn (run5.bind (runs_rd ?_)))))
      rw [hfe]
      refine runs_rd ?_
      rw [hnt]
      exact (runs_lift (m := fun k => substFr ((fvdOf fs2 f0, x) :: τ) k f') (K0 := K0) q1).bind (g := fun _ r => pure (T2.lamTy n' r, some (n', f', (fvdOf fs2 f0, x) :: τ))) (Runs.pure _ _)
    · refine ⟨f2, c.n, rfl, q2, by rw [q3]; exact ht0, ?_, ?_, ?_, d2, ?_, q5, q6.mono (fun _ _ => rfl) fun a a4 a5 _ => ?_⟩
      · exact (d3 _ (by omega) (ne_of_toNat (by omega))).trans ((c3 _ (by omega) (ne_of_toNat (by omega))).trans ((b3 _ (by omega) (ne_of_toNat (by omega))).trans a2))
      · rw [q3]; exact (d3 _ (by omega) (ne_of_toNat (by omega))).trans ((c3 _ (by omega) (ne_of_toNat (by omega))).trans b2)
      · exact (d3 _ (by omega) (ne_of_toNat (by omega))).trans c2
      · show c.n + (τ.length + 1) ≤ c.n + τ.length + 1; omega
      · exact (d3 _ a4 (ne_of_toNat (by omega))).trans ((c3 _ a4 (ne_of_toNat (by omega))).trans ((b3 _ a4 (ne_of_toNat (by omega))).trans (a3 _ a4 (ne_of_toNat (by omega)))))
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.walkLam2_eq
#print axioms ConPanqueque.Lift.Stores.pi_cod_walk_lam_wp
