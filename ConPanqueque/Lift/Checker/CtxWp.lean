import ConPanqueque.Lift.Checker.CtxPre
import ConPanqueque.Lift.Checker.NodePar

/-!
# `nm_ctx`

**`nm_ctx_wp`**: from the invariant of the engine, `nm_ctx n a b mode out` returns only with a run of the
model's judgement below telescopes (`towCtx`); the levels of the domains are at `out`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (addK relName ld32_congr pair align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Front
open ConLeche (Env)
open NM.L2 (dropN2 ensureSortT2 frMake State Atoms NRec AtomOps VOK nodeRow fresh2 vdOf recStart Bnd T2 ctxWalk2 LvlCmp)

variable {σ : Type}

/-! ### The levels in the arena -/

/-- **The words written at `out`, and the rest of the front end's memory.** -/
structure OutM (C : Ctx) (out : W) (ls : List Nat) (m0 m : W → W) : Prop where
  at_ : ∀ j (h : j < ls.length), ld32 C m (ad4 out j) = some (nw ls[j])
  rest : ∀ q, AreaGc q → (∀ j, j < ls.length → q ≠ align8 (ad4 out j)) → m q = m0 q
  r32 : ∀ q : W, q.toNat % 4 = 0 → AreaG (align8 q) → (∀ j, j < ls.length → q ≠ ad4 out j) → ld32 C m q = ld32 C m0 q

section
variable {C : Ctx} {out : W} {ls : List Nat} {m0 m m' : W → W} {n : Nat}

theorem OutM.nil : OutM C out [] m0 m0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Where a cell of the output is. -/
theorem out_at (h1 : out.toNat % 4 = 0) (h2 : 283467841536 ≤ out.toNat) (h3 : out.toNat + 4 * n ≤ 287762808832) {j : Nat} (hj : j < n) :
    (ad4 out j).toNat % 4 = 0 ∧ Arn (align8 (ad4 out j)) ∧ (align8 (ad4 out j)).toNat % 8 = 0 := by
  have e := ad4_toNat (p := out) (i := j) (by omega)
  have := align8_toNat (ad4 out j)
  unfold Arn; omega

theorem OutM.eng (h : OutM C out ls m0 m) (h1 : out.toNat % 4 = 0) (h2 : 283467841536 ≤ out.toNat) (h3 : out.toNat + 4 * n ≤ 287762808832) (hl : ls.length ≤ n)
    (e : ∀ q, AreaGc q → m' q = m q) : OutM C out ls m0 m' :=
  ⟨fun j hj => by
    obtain ⟨a1, a2, -⟩ := out_at h1 h2 h3 (Nat.lt_of_lt_of_le hj hl)
    exact (ld32_congr a1 (e _ a2.g.c)).trans (h.at_ j hj),
   fun q q1 q2 => (e q q1).trans (h.rest q q1 q2), fun q q1 q2 q3 => (ld32_congr q1 (e _ q2.c)).trans (h.r32 q q1 q2 q3)⟩

theorem OutM.snoc (h : OutM C out ls m0 m) (h1 : out.toNat % 4 = 0) (h2 : 283467841536 ≤ out.toNat) (h3 : out.toNat + 4 * n ≤ 287762808832) (hl : ls.length < n)
    {u : Nat} (hu : u < 2 ^ 32) (e1 : ld32 C m' (ad4 out ls.length) = some (lo32 (nw u)))
    (e2 : ∀ b : W, b.toNat % 4 = 0 → b ≠ ad4 out ls.length → ld32 C m' b = ld32 C m b) (e3 : ∀ b, b ≠ align8 (ad4 out ls.length) → m' b = m b) :
    OutM C out (ls ++ [u]) m0 m' := by
  have ln : (ls ++ [u]).length = ls.length + 1 := by simp
  refine ⟨fun j hj => ?_, fun q q1 q2 => ?_, fun q q1 q2 q3 => ?_⟩
  · by_cases c : j = ls.length
    · subst c
      rw [e1, ConPanqueque.Lift.Nd.lo32_of (by rw [nw_toNat hu]; exact hu)]; simp
    · have hj' : j < ls.length := by omega
      rw [e2 _ (out_at h1 h2 h3 (by omega)).1 fun x => c ?_, h.at_ j hj', List.getElem_append_left hj']
      have x := congrArg BitVec.toNat x
      rw [ad4_toNat (by omega), ad4_toNat (by omega)] at x; omega
  · rw [e3 q (q2 _ (by omega)), h.rest q q1 fun j hj => q2 j (by omega)]
  · rw [e2 q q1 (q3 _ (by omega)), h.r32 q q1 q2 fun j hj => q3 j (by omega)]
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Lp : Nat → Nat} {Rl : Nat → W} {cmp : LvlCmp} {A : Atoms} {env : Env}

/-- The reads of a λ. -/
theorem EPre.lamRd {ops : AtomOps} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} (h : EPre L T nn ty b s I fs) {n d e : Nat} (hn : n < nn) (hr : nodeRow fs n = some (.lam d e)) :
    ld32 C s.mem (I.N n <<< (4 : Nat)) = some (I.N d) ∧ ld32 C s.mem (I.N n <<< (4 : Nat) + 4) = some (I.N e) ∧ d < nn ∧ e < nn := by
  obtain ⟨r, t, h1, h2, -⟩ := h.ntag hn
  cases hr.symm.trans h1
  exact h2.2

/-- **What holds between two binders of the walk**, `i` of them passed and `r` to come. -/
def CtxI (hA : DomAll C) (hctx : CtxOK C Nm.prog Nm.exns) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (cmp : LvlCmp)
    (c : Lsp) (b0 : W) (A : Atoms) (env : Env) (N : Nat) (n a0 b0' f0 : Nat) (md out : W) (s0 : St σ) (I0 : IdMap) (fs0 : State) (fe0 : W → W) (r : Nat) (vs : List W) (s : St σ) : Prop :=
  ∃ (i a b fa fb : Nat) (fe : W → W) (fs : State) (I : IdMap) (ty : Gh) (ls : List Nat),
    vs = [nw i, I.F fb, I.F fa, nw n, I.N a, I.N b, md, out] ∧ i + r = n ∧ s.clock ≤ N ∧ i < fs.vals.size ∧ a < nn ∧ b < nn ∧ (∃ fr, fs.frames[fa]? = some fr) ∧ (∃ fr, fs.frames[fb]? = some fr) ∧
    EPre (lvlSvc hctx hA.domL hX slot { S with fe := fe }) (recSvc hctx hA hX slot { S with fe := fe } Lp Rl nn cmp [] c) nn ty b0 s I fs ∧
    LitI s.mem A env ∧ SameF s0.ffi s.ffi ∧ (fs.nodes = fs0.nodes ∧ fs.ct = fs0.ct ∧ fs.cfg = fs0.cfg ∧ fs0.atoms.Ext fs.atoms ∧ I.N = I0.N) ∧
    ls.length = i ∧ (∀ u ∈ ls, u < fs.atoms.nl ∧ u < 2 ^ 32) ∧ OutM C out ls fe0 s.mem ∧
    ∀ q fs', Runs (fun k => ctxWalk2 (lvlOps slot) k.1 (towF slot cmp k) (towWh slot cmp k) r i a b fa fb) fs q fs' →
      Runs (fun k => ctxWalk2 (lvlOps slot) k.1 (towF slot cmp k) (towWh slot cmp k) n 0 a0 b0' f0 f0) fs0 (ls ++ q.1, q.2) fs'

/-- **What `nm_ctx` leaves.** -/
def CtxQ (hA : DomAll C) (hctx : CtxOK C Nm.prog Nm.exns) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (cmp : LvlCmp)
    (n an bn : Nat) (md out : W) (s0 : St σ) (I0 : IdMap) (fs : State) (x : W) (s' : St σ) : Prop :=
  SameF s0.ffi s'.ffi ∧ ∃ fs0 fs' I' ty' b' c' ls q fe', Bnd fs fs0 ∧ ((cutN fs.atoms S.keep).Ext fs0.atoms ∧ fs0.nodes = fs.nodes ∧ fs0.ct = fs.ct ∧ fs0.cfg = fs.cfg) ∧
    Runs (towCtx slot cmp n an bn md.toNat) (recStart fs0) (ls, q) fs' ∧ x = bw q ∧ ls.length = n ∧ (∀ u ∈ ls, u < fs'.atoms.nl ∧ u < 2 ^ 32) ∧ OutM C out ls s0.mem s'.mem ∧
    (cutN fs.atoms S.keep).Ext fs'.atoms ∧ fs'.nodes = fs.nodes ∧ fs'.ct = fs.ct ∧ fs'.cfg = fs.cfg ∧ I'.N = I0.N ∧
    EPre (lvlSvc hctx hA.domL hX slot { S with fe := fe' }) (recSvc hctx hA hX slot { S with fe := fe' } Lp Rl nn cmp [] c') nn ty' b' s' I' fs'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem nm_ctx_wp (hA : DomAll C) (hcmp : cmp.OK) (hz0 : ∀ (a b : Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l)
    (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s) (hdm : ∀ q : W, q.toNat % 8 = 0 → Arn q → C.dom q = true) {l : List (Nat × Nat)} {c : Lsp}
    (h : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp l c) nn ty b s I fs) (hl : LitLt fs.nodes S.keep) (hinj : fs.atoms.Inj)
    (hst : KeepOk s.ffi Region.statName) (hL : LitI s.mem A env) (hz : ∀ c, (fs.ct c).kind = 0 → (fs.ct c).tbl = none)
    (hd : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → TOk fs.ct (NM.L2.typeLeaf2 fs (fs.ct c).ty)) {n an bn : Nat} (ha : an < nn) (hb : bn < nn) (hn : n < 2 ^ 31) {md out : W}
    (o1 : out.toNat % 4 = 0) (o2 : 283467841536 ≤ out.toNat) (o3 : out.toNat + 4 * n ≤ 287762808832) :
    wp (Nm.l_nm_ctx C (nw n) (I.N an) (I.N bn) md out) (CtxQ hA hctx hX slot S Lp Rl nn cmp n an bn md out s I fs) X s := by
  have gl := hA.reg.glob
  show wp (Nm.s_nm_ctx C (nw n) (I.N an) (I.N bn) md out).1 _ _ _
  dsimp only [Nm.s_nm_ctx]
  refine wp_retS (wp_seqS (wp_call ((boundary_wp hA hz0 h.dec hl hinj hst).imp ?_ fun _ _ _ q => wp_throw q)))
  rintro _ s1 ⟨r1, fs0, I0, ty0, r2, r8, r3, r4, r5, r6, r7⟩
  refine wp_pure ?_
  refine wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) ?_)))))))
  generalize hm : upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 s1.mem 68719477760 143881404416) 68719477808 0) 68719479336 65536) 68719479344 0) 68719479352 512) 68719479328 18446744073709551615) 68719477848 0) 68719477928 0 = m
  have hp := r7 ⟨m, s1.clock, s1.ffi⟩ 143881404416 ⟨0, fun _ => 0⟩ ⟨by decide, by decide, by decide⟩ (.refl _) (fun q q1 q2 => by
      show m q = _
      rw [← hm, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne]
      · intro x; subst x; exact q1 (by unfold Few; decide)
      · exact q2
      all_goals intro x; subst x; exact q1 (by unfold Few; decide)) (by rw [← hm]; rfl) (by rw [← hm]; rfl) (by rw [← hm]; rfl) (by rw [← hm]; rfl) rfl
  clear r7
  -- the memory of the front end, between two points of the engine
  have feE : ∀ {S1 : SPar} {c1 c2 : Lsp} {t1 t2 : Gh} {b1 b2 : W} {x1 x2 : St σ} {J1 J2 : IdMap} {g1 g2 : State},
      EPre (lvlSvc hctx hA.domL hX slot S1) (recSvc hctx hA hX slot S1 Lp Rl nn cmp [] c1) nn t1 b1 x1 J1 g1 → EPre (lvlSvc hctx hA.domL hX slot S1) (recSvc hctx hA hX slot S1 Lp Rl nn cmp [] c2) nn t2 b2 x2 J2 g2 →
      ∀ q, AreaGc q → x2.mem q = x1.mem q := fun p1 p2 q hq => (p2.tab.1.1.1.1.2.fe q hq).trans (p1.tab.1.1.1.1.2.fe q hq).symm
  have fe0 : ∀ q, AreaGc q → m q = s.mem q := fun q hq => (hp.tab.1.1.1.1.2.fe q hq).trans (h.tab.1.1.1.1.2.fe q hq).symm
  have litE : ∀ {m1 m2 : W → W}, (∀ q, AreaGc q → m2 q = m1 q) → LitI m1 A env → LitI m2 A env := fun e p => ConPanqueque.Lift.Nd.LitI_keep p fun q q1 _ q3 => e q (by unfold AreaGc; omega)
  -- the engine, whatever the front end's memory
  have tabs : ∀ S' : SPar, _ := fun S' => cvTabs_of (Lp := Lp) (Rl := Rl) (cmp := cmp) (nn := nn) hcmp hX1 hXp (envN_of (hctx := hctx) (hX := hX) (slot := slot) (S := S') hA) hA.domB hA.domBl hA.domS hA.ct
  have engs : ∀ S' : SPar, _ := fun S' => engine_ok (Lp := Lp) (Rl := Rl) (S := S') (slot := slot) (nn := nn) (hctx := hctx) (hX := hX) hA hcmp hX1 hXp s1.clock
  obtain ⟨N, hNc⟩ : ∃ N, N = s1.clock := ⟨_, rfl⟩
  rw [← hNc] at engs
  have hN1 : s1.clock ≤ N := Nat.le_of_eq hNc.symm
  show wp _ _ _ (⟨m, s1.clock, s1.ffi⟩ : St σ)
  refine wp_callC (N := N) hN1 (fun _ => fr_root_wp (i := 0) (s := (⟨m, s1.clock, s1.ffi⟩ : St σ).dec) (envN_of hA) hp.dec (by decide) hp.wf.atoms.nin) ?_
  rintro _ s2 hc2 ⟨f0, fs1, I1, ty1, ⟨a1, rfl, hf1⟩, st1⟩
  have L1 : LitI s2.mem A env := litE (fun q hq => (feE hp st1.pre q hq).trans (fe0 q hq)) hL
  have O1 : OutM C out [] s.mem s2.mem := OutM.eng (n := n) .nil o1 o2 o3 (Nat.zero_le _) fun q hq => (feE hp st1.pre q hq).trans (fe0 q hq)
  refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ r, CtxI hA hctx hX slot S Lp Rl nn cmp ⟨0, fun _ => 0⟩ 143881404416 A env N n an bn f0 md out s I1 fs1 s.mem r vs s') ?_
    ⟨n, 0, an, bn, f0, f0, S.fe, fs1, I1, ty1, [], by rw [st1.ext.N, r6]; rfl, Nat.zero_add n, hc2, ?_, ha, hb, ⟨_, hf1⟩, ⟨_, hf1⟩, st1.pre, L1, r1.trans st1.sf, ⟨rfl, rfl, rfl, .refl _, rfl⟩, rfl,
      fun _ q => absurd q List.not_mem_nil, O1, fun _ _ q => q⟩))
  rotate_left
  · exact NM.L2.lt_of_get st1.pre.wf.v0
  rintro vs s3 ⟨r, i, a, b, fa, fb, fe, fs3, I3, ty3, ls, rfl, hi, hc3, hlt, ha3, hb3, ⟨fra, hfa⟩, ⟨frb, hfb⟩, hp3, hL3, sf3, ⟨n1, n2, n3, n4, n5⟩, hls, hlo, hO, hk⟩
  have G := (engs { S with fe := fe }).chk (tabs { S with fe := fe }) []
  have hWn := ((engs { S with fe := fe }).r [] ⟨0, fun _ => 0⟩ 0 (.inl rfl)).2
  have hXe := hp3.evc.hX
  have hcd : s3.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc3
  refine ⟨if nw i < nw n then 1 else 0, rfl, fun e => ?_, fun e => ?_⟩
  · -- the end of the walk
    obtain rfl : r = 0 := by
      have : ¬ i < n := fun x => by rw [ite_eq_left ((nw_lt (by omega) (by omega)).mpr x)] at e; exact absurd e (by decide)
      omega
    obtain rfl : i = n := hi
    have hw := hk ([], (a, fa), (b, fb)) fs3 (Runs.pure _ _)
    rw [List.append_nil] at hw
    have fin : ∀ {q : Bool} {t : Gh} {s' : St σ} {J : IdMap} {fs' : State},
        Runs (fun k => NM.L2.ctxEnd2 (lvlOps slot) k.1 (towF slot cmp k) (towWh slot cmp k) (towCv slot cmp k) (towCk slot cmp (k.1, k.2 + 1)) md.toNat a fa b fb) fs3 q fs' →
        EStep (lvlSvc hctx hA.domL hX slot { S with fe := fe }) (recSvc hctx hA hX slot { S with fe := fe } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty3 143881404416 s3.mem s3.ffi I3 fs3 t s' J fs' →
        CtxQ hA hctx hX slot S Lp Rl nn cmp i an bn md out s I fs (bw q) s' := fun {q t s' J fs'} hr st =>
      ⟨sf3.trans st.sf, fs0, fs', J, t, _, _, ls, q, fe, r2, ⟨r8, r3, r4, r5⟩, runs_ctx a1 hw hr, rfl, hls, fun u hu => ⟨Nat.lt_of_lt_of_le (hlo u hu).1 st.le.atoms.nl, (hlo u hu).2⟩,
        hO.eng o1 o2 o3 (Nat.le_of_eq hls) (feE hp3 st.pre), ((r8.trans st1.le.atoms).trans n4).trans st.le.atoms, ((st.nodes.trans n1).trans st1.nodes).trans r3, ((st.le.ct.trans n2).trans st1.le.ct).trans r4,
        ((st.le.cfg.trans n3).trans st1.le.cfg).trans r5, ((st.ext.N.trans n5).trans st1.ext.N).trans r6, st.pre⟩
    refine wp_callC (N := N) (s := s3) hc3 (Q' := fun y s' => ERes (lvlSvc hctx hA.domL hX slot { S with fe := fe }) (recSvc hctx hA hX slot { S with fe := fe } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty3 143881404416 s3.mem s3.ffi I3 fs3 (fun t fs' I' => Runs (fun i => dropN2 (towF slot cmp i) a fa) fs3 t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s')
      (fun h0 => G.inf _ _ _ _ _ _ a fa fra h0 hp3.dec ha3 hfa) ?_
    rintro _ s4 hc4 ⟨t, fs4, I4, ty4, ⟨a4, hta, rfl⟩, st4⟩
    by_cases m0 : md = 0
    · subst m0
      refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
      exact fin (q := true) (runs_ctx0 a4) st4
    refine wp_ite (fun q => absurd q m0) fun _ => ?_
    have hm0 : md.toNat ≠ 0 := fun x => m0 (BitVec.eq_of_toNat_eq x)
    have hfb4 := st4.le.frames fb _ hfb
    have hgb := (Array.getElem?_eq_some_iff.mp hfb).1
    refine wp_popS (wp_callC (N := N) hc4 (Q' := fun y s' => ERes (lvlSvc hctx hA.domL hX slot { S with fe := fe }) (recSvc hctx hA hX slot { S with fe := fe } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty4 143881404416 s4.mem s4.ffi I4 fs4 (fun t fs' I' => Runs (fun i => dropN2 (towF slot cmp i) b fb) fs4 t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s')
      (fun h0 => by
        show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I3.N b, I3.F fb, 1]) _ _ _
        rw [← st4.ext.N, ← st4.ext.F fb hgb]; exact G.inf _ _ _ _ _ _ b fb frb h0 st4.pre.dec hb3 hfb4) ?_)
    rintro _ s5 hc5 ⟨t', fs5, I5, ty5, ⟨a5, htb, rfl⟩, st5⟩
    have st5' := st4.trans st5
    have hfa5 := st5'.le.frames fa _ hfa
    have hfb5 := st5'.le.frames fb _ hfb
    have hga := (Array.getElem?_eq_some_iff.mp hfa).1
    refine wp_popS (wp_seqI (fun vs s6 => vs = [tyW I5 t', tyW I4 t, nw i, I3.F fb, I3.F fa, nw i, I3.N a, I3.N b, md, out] ∧ s6 = s5 ∧ md ≠ 1) (wp_ite (fun q1 => ?_) fun q1 => wp_pure ⟨rfl, rfl, q1⟩) ?_)
    · -- conversion of the two bodies
      have q1 : md = 1 := q1
      rw [Fd_eval hctx]
      refine wp_callC (N := N) hc5 (Q' := fun y s' => ERes (lvlSvc hctx hA.domL hX slot { S with fe := fe }) (recSvc hctx hA hX slot { S with fe := fe } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty5 143881404416 s5.mem s5.ffi I5 fs5 (fun v fs' I' => (Evals (lvlOps slot) false a fa fs5 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') (fun _ => by
        show wp (Nm.l_eval C (I3.N a) (I3.F fa)) _ _ _
        rw [← st5'.ext.N, ← st5'.ext.F fa hga]; exact eval_eng (s := s5.dec) G.ops G.env G.ev st5'.pre.dec ha3 hfa5) ?_
      rintro _ s6 hc6 ⟨va, fs6, I6, ty6, ⟨⟨a6, hva⟩, rfl⟩, st6⟩
      have st6' := st5'.trans st6
      have hfb6 := st6'.le.frames fb _ hfb
      rw [Fd_eval hctx]
      refine wp_popS (wp_callC (N := N) hc6 (Q' := fun y s' => ERes (lvlSvc hctx hA.domL hX slot { S with fe := fe }) (recSvc hctx hA hX slot { S with fe := fe } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty6 143881404416 s6.mem s6.ffi I6 fs6 (fun v fs' I' => (Evals (lvlOps slot) false b fb fs6 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') (fun _ => by
        show wp (Nm.l_eval C (I3.N b) (I3.F fb)) _ _ _
        rw [← st6'.ext.N, ← st6'.ext.F fb hgb]; exact eval_eng (s := s6.dec) G.ops G.env G.ev st6'.pre.dec hb3 hfb6) ?_)
      rintro _ s7 hc7 ⟨vb, fs7, I7, ty7, ⟨⟨a7, hvb⟩, rfl⟩, st7⟩
      have hva7 : VOK fs7 va := ⟨hva.1, Nat.lt_of_lt_of_le hva.2 st7.grow.vals⟩
      refine wp_popS (wp_callC (N := N) hc7 (fun h0 => by
        show wp (Fd C Nm.prog (nm [99, 111, 110, 118]) [I6.V va, I7.V vb]) _ _ _
        rw [← st7.ext.V va hva.2]; exact G.cv _ ty7 _ s7.dec I7 fs7 va vb h0 st7.pre.dec hva7 hvb) ?_)
      rintro _ s8 hc8 ⟨r, fs8, I8, ty8, ⟨a8, rfl⟩, st8⟩
      exact wp_pure (fin (by rw [q1]; exact runs_ctx1 a4 a5 a6 a7 a8) ((st6'.trans st7).trans st8))
    rintro _ s6 ⟨rfl, rfl, m1⟩
    have hm1 : md.toNat ≠ 1 := fun x => m1 (BitVec.eq_of_toNat_eq x)
    refine wp_seqS (wp_callC (N := N) hc5 (fun _ => ensure_sortT_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc5) st5.pre.dec htb) ?_)
    rintro _ s7 hc7 ⟨u, fs7, I7, ty7, ⟨a7, -, -, rfl⟩, st7⟩
    refine wp_pure ?_
    have st7' := st5'.trans st7
    have hfb7 := st7'.le.frames fb _ hfb
    show wp _ _ _ _
    rw [Fd_eval hctx]
    refine wp_callC (N := N) hc7 (Q' := fun y s' => ERes (lvlSvc hctx hA.domL hX slot { S with fe := fe }) (recSvc hctx hA hX slot { S with fe := fe } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty7 143881404416 s7.mem s7.ffi I7 fs7 (fun v fs' I' => (Evals (lvlOps slot) false b fb fs7 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') (fun _ => by
      show wp (Nm.l_eval C (I3.N b) (I3.F fb)) _ _ _
      rw [← st7'.ext.N, ← st7'.ext.F fb hgb]; exact eval_eng (s := s7.dec) G.ops G.env G.ev st7'.pre.dec hb3 hfb7) ?_
    rintro _ s8 hc8 ⟨vb, fs8, I8, ty8, ⟨⟨a8, hvb⟩, rfl⟩, st8⟩
    have st8' := st7'.trans st8
    have ht8 : TyR I8 fs8 t ∧ tyW I8 t = tyW I4 t := TyR.step hta ((st5.trans st7).trans st8)
    have fin2 : ∀ (x : W) (s9 : St σ), ERes (lvlSvc hctx hA.domL hX slot { S with fe := fe }) (recSvc hctx hA hX slot { S with fe := fe } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty8 143881404416 s8.mem s8.ffi I8 fs8
        (fun r fs' _ => Runs (fun i => towCk slot cmp i t vb) fs8 r fs' ∧ x = bw r) s9 → CtxQ hA hctx hX slot S Lp Rl nn cmp i an bn md out s I fs x s9 := by
      rintro x s9 ⟨r, fs9, I9, ty9, ⟨a9, rfl⟩, st9⟩
      exact fin (runs_ctx2 hm0 hm1 a4 a5 a7 a8 a9.up) (st8'.trans st9)
    cases t with
    | val tb =>
      obtain ⟨tg, g1, g2⟩ := st8.pre.tagLt ht8.1
      refine wp_ev (a := tg) (by show ld8 C s8.mem (tyW I4 (.val tb) <<< (5 : Nat) + 20) = _; rw [← ht8.2]; exact g1) (wp_ite (fun q => absurd q g2) fun _ => ?_)
      refine wp_popS (wp_callC (N := N) hc8 (fun h0 => by
        show wp (Fd C Nm.prog (nm [99, 111, 110, 118]) [tyW I4 (.val tb), I8.V vb]) _ _ _
        rw [← ht8.2]; exact G.cv _ ty8 _ s8.dec I8 fs8 tb vb h0 st8.pre.dec ht8.1 hvb) ?_)
      rintro x s9 hc9 q
      exact wp_pure (fin2 x s9 (ERes.imp q fun _ _ _ a => ⟨G.ckv a.1, a.2⟩))
    | lamTy n' f =>
      obtain ⟨h0, dn, bn', hn'⟩ := id ht8.1
      refine wp_ev (a := 10) (by show ld8 C s8.mem (tyW I4 (.lamTy n' f) <<< (5 : Nat) + 20) = _; rw [← ht8.2]; exact (st8.pre.lmRd h0 hn').tag) (wp_ite (fun _ => ?_) fun q => absurd rfl q)
      refine wp_popS (wp_callC (N := N) hc8 (fun h1 => by
        show wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 108, 97, 109]) [0, tyW I4 (.lamTy n' f), I8.V vb]) _ _ _
        rw [← ht8.2]; exact G.cl _ ty8 _ s8.dec I8 fs8 0 n' f vb h1 st8.pre.dec ht8.1 hvb) ?_)
      rintro x s9 hc9 q
      exact wp_pure (fin2 x s9 q)
  · -- a binder
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := by
      have : i < n := (nw_lt (by omega) (by omega)).mp (Classical.byContradiction fun x => e (by rw [ite_eq_right x]))
      exact ⟨r - 1, by omega⟩
    obtain ⟨ta, ta1, ta2⟩ := hp3.lamTag ha3
    refine wp_ev (a := ta) (by exact ta1) (wp_ite (fun _ => wp_throw (hX1 _)) fun qa => ?_)
    obtain ⟨dn, a', na, m1, -, d1, d2⟩ := ta2 (Classical.not_not.mp qa)
    obtain ⟨tb, tb1, tb2⟩ := hp3.lamTag hb3
    refine wp_ev (a := tb) (by exact tb1) (wp_ite (fun _ => wp_throw (hX1 _)) fun qb => ?_)
    obtain ⟨db, b', nb, m3, -, d3, d4⟩ := tb2 (Classical.not_not.mp qb)
    refine wp_ev (a := I3.N dn) (by exact m1) (wp_ev (a := I3.N db) (by exact m3) (wp_ite (fun _ => wp_throw (hX1 _)) fun qd => ?_))
    obtain rfl : db = dn := hp3.N_inj d3 d1 (Classical.not_not.mp qd)
    refine wp_popS (wp_callC (N := N) hcd (Q' := fun y s' => ERes (lvlSvc hctx hA.domL hX slot { S with fe := fe }) (recSvc hctx hA hX slot { S with fe := fe } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty3 143881404416 s3.mem s3.ffi I3 fs3 (fun t fs' I' => Runs (fun i => dropN2 (towF slot cmp i) db fa) fs3 t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s')
      (fun h0 => G.inf _ _ _ s3.dec.dec _ _ db fa fra h0 hp3.dec.dec d3 hfa) ?_)
    rintro _ s4 hc4 ⟨t, fs4, I4, ty4, ⟨a4, hta, rfl⟩, st4⟩
    refine wp_popS (wp_callC (N := N) hc4 (fun _ => ensure_sortT_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc4) st4.pre.dec hta) ?_)
    rintro _ s5 hc5 ⟨u, fs5, I5, ty5, ⟨a5, hu1, hu2, rfl⟩, st5⟩
    have st5' := st4.trans st5
    -- the level goes to the arena
    obtain ⟨w1, w2, w3⟩ := out_at o1 o2 o3 (show i < n by omega)
    obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s5.mem) (a := ad4 out i) (nw u) w1 (hdm _ w3 w2)
    refine wp_upd (m := m') (by exact e1) ?_
    have hO5 : OutM C out ls s.mem s5.mem := hO.eng o1 o2 o3 (by omega) (feE hp3 st5'.pre)
    have hO6 : OutM C out (ls ++ [u]) s.mem m' := by subst hls; exact hO5.snoc o1 o2 o3 (by omega) hu2 e2 e3 e4
    have nd5 : fs5.nodes = fs.nodes := ((st5'.nodes.trans n1).trans st1.nodes).trans r3
    have ct5 : fs5.ct = fs.ct := ((st5'.le.ct.trans n2).trans st1.le.ct).trans r4
    have hL5 := litE (feE hp3 st5'.pre) hL3
    have oa : ∀ q, ¬ Arn q → m' q = s5.mem q := fun q hq => e4 q fun x => hq (x ▸ w2)
    have p6 := ConPanqueque.Lift.Front.EPre.arena (s' := (⟨m', s5.clock, s5.ffi⟩ : St σ)) (S := { S with fe := fe }) hA st5'.pre (.refl _) oa hL5 (by rw [ct5]; exact hz) (by
      rw [ct5]; intro c h1 h2; rw [typeLeaf_nodes nd5]; exact hd c h1 h2)
    have hL6 : LitI m' A env := hL5.arn oa
    clear G hWn
    have G := (engs { S with fe := m' }).chk (tabs { S with fe := m' }) []
    have hga := (Array.getElem?_eq_some_iff.mp hfa).1
    have hgb := (Array.getElem?_eq_some_iff.mp hfb).1
    have hfa5 := st5'.le.frames fa _ hfa
    rw [Fd_eval hctx]
    refine wp_popS (wp_callC (N := N) (s := (⟨m', s5.clock, s5.ffi⟩ : St σ)) hc5 (Q' := fun y s' => ERes (lvlSvc hctx hA.domL hX slot { S with fe := m' }) (recSvc hctx hA hX slot { S with fe := m' } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty5 143881404416 m' s5.ffi I5 fs5 (fun v fs' I' => (Evals (lvlOps slot) false db fa fs5 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') (fun _ => by
      show wp (Nm.l_eval C (I3.N db) (I3.F fa)) _ _ _
      rw [← st5'.ext.N, ← st5'.ext.F fa hga]; exact eval_eng G.ops G.env G.ev p6.dec d3 hfa5) ?_)
    rintro _ s6 hc6 ⟨d, fs6, I6, ty6, ⟨⟨a6, hvd⟩, rfl⟩, st6⟩
    have hlt6 : i < fs6.vals.size := Nat.lt_of_lt_of_le hlt (Nat.le_trans st5'.grow.vals st6.grow.vals)
    refine wp_popS (wp_callC (N := N) hc6 (fun _ => fresh_wp st6.pre.dec G.env hlt6 hvd) ?_)
    rintro _ s7 hc7 ⟨x, fs7, I7, ty7, ⟨a7, hx, rfl⟩, st7⟩
    have st7' := st6.trans st7
    have na7 := nodeRow_le (st5'.le.trans st7'.le) na
    have nb7 := nodeRow_le (st5'.le.trans st7'.le) nb
    have eN7 : I7.N = I3.N := st7'.ext.N.trans st5'.ext.N
    have hfa7 := st7'.le.frames fa _ hfa5
    have eF7 : ∀ g, g < fs3.frames.size → I7.F g = I3.F g := fun g hg => (st7'.ext.F g (Array.getElem?_eq_some_iff.mp (st5'.grow.frames g _ (Array.getElem?_eq_getElem hg))).1).trans (st5'.ext.F g hg)
    refine wp_ev (a := I3.N a') (by have q := (st7.pre.lamRd ha3 na7).2.1; rw [eN7] at q; exact q) (wp_ev (a := I3.N b') (by have q := (st7.pre.lamRd hb3 nb7).2.1; rw [eN7] at q; exact q) ?_)
    refine wp_popS (wp_seqS (wp_callC (N := N) hc7 (Q' := fun y s' => ERes (lvlSvc hctx hA.domL hX slot { S with fe := m' }) (recSvc hctx hA hX slot { S with fe := m' } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty7 143881404416 s7.mem s7.ffi I7 fs7 (fun g' fs' I' => (frMake fa a' [x] fs7 = .ok (g', fs') ∧ ∃ fr, fs'.frames[g']? = some fr) ∧ y = I'.F g') s') (fun _ => by
      show wp (Nm.l_fr_open C (I3.N a') (I3.F fa) (I7.V x)) _ _ _
      rw [← eN7, ← eF7 fa hga]; exact fr_open_eng G.env st7.pre.dec hfa7 d2 hx) ?_))
    rintro _ s8 hc8 ⟨ga, fs8, I8, ty8, ⟨⟨a8, fga, hf8⟩, rfl⟩, st8⟩
    refine wp_pure ?_
    have st8' := st7'.trans st8
    have hfb8 := st8'.le.frames fb _ (st5'.le.frames fb _ hfb)
    have eF8 : ∀ g, g < fs3.frames.size → I8.F g = I3.F g := fun g hg => (st8'.ext.F g (Array.getElem?_eq_some_iff.mp (st5'.grow.frames g _ (Array.getElem?_eq_getElem hg))).1).trans (st5'.ext.F g hg)
    have hx8 : VOK fs8 x := ⟨hx.1, Nat.lt_of_lt_of_le hx.2 st8.grow.vals⟩
    refine wp_seqS (wp_callC (N := N) hc8 (Q' := fun y s' => ERes (lvlSvc hctx hA.domL hX slot { S with fe := m' }) (recSvc hctx hA hX slot { S with fe := m' } Lp Rl nn cmp [] ⟨0, fun _ => 0⟩) nn ty8 143881404416 s8.mem s8.ffi I8 fs8 (fun g' fs' I' => (frMake fb b' [x] fs8 = .ok (g', fs') ∧ ∃ fr, fs'.frames[g']? = some fr) ∧ y = I'.F g') s') (fun _ => by
      show wp (Nm.l_fr_open C (I3.N b') (I3.F fb) (I7.V x)) _ _ _
      rw [← eN7, ← st8.ext.N, ← eF8 fb hgb, ← st8.ext.V x hx.2]; exact fr_open_eng G.env st8.pre.dec hfb8 d4 hx8) ?_)
    rintro _ s9 hc9 ⟨gb, fs9, I9, ty9, ⟨⟨a9, fgb, hf9⟩, rfl⟩, st9⟩
    refine wp_pure (wp_pure ?_)
    have st9' := st8'.trans st9
    have eN9 : I9.N = I3.N := st9'.ext.N.trans st5'.ext.N
    have hlt7 : i + 1 < fs7.vals.size := st7.pre.freshLt st6.pre.wf hvd a7
    refine ⟨r, i + 1, a', b', ga, gb, m', fs9, I9, ty9, ls ++ [u], ?_, by omega, hc9, Nat.lt_of_lt_of_le hlt7 (Nat.le_trans st8.grow.vals st9.grow.vals), d2, d4, ⟨_, st9.le.frames ga _ hf8⟩, ⟨_, hf9⟩, st9'.pre,
      litE (feE p6 st9'.pre) hL6, (sf3.trans st5'.sf).trans st9'.sf, ⟨(st9'.nodes.trans st5'.nodes).trans n1, (st9'.le.ct.trans st5'.le.ct).trans n2, (st9'.le.cfg.trans st5'.le.cfg).trans n3, (n4.trans st5'.le.atoms).trans st9'.le.atoms, eN9.trans n5⟩,
      by rw [List.length_append, hls]; rfl, fun v hv => ?_, hO6.eng o1 o2 o3 (by rw [List.length_append, hls]; show i + 1 ≤ n; omega) (feE p6 st9'.pre), fun q fs' hq => ?_⟩
    · have e1 : nw i + 1 = nw (i + 1) := by unfold nw; bv_omega
      rw [← e1, eN9, st9.ext.F ga (Array.getElem?_eq_some_iff.mp hf8).1]; rfl
    · rcases List.mem_append.mp hv with hv | hv
      · exact ⟨Nat.lt_of_lt_of_le (hlo v hv).1 (Nat.le_trans st5'.le.atoms.nl st9'.le.atoms.nl), (hlo v hv).2⟩
      · obtain rfl := List.mem_singleton.mp hv
        exact ⟨Nat.lt_of_lt_of_le hu1 st9'.le.atoms.nl, hu2⟩
    · have := hk _ _ (runs_ctx_step na nb a4 a5 a6 a7 a8 a9 hq)
      rw [List.append_assoc]; exact this
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.nm_ctx_wp
