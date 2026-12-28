import ConPanqueque.Lift.Trial.BkFc

/-!
# Trial: `nest_frame`

`Kx.descsLv`: the constructors take as many levels as the family.  `Kx.Wks.ptop`: the end of the hole records moves.
`Kx.nestFrame`: a frame is walked.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem csOf_closed {ctx : NestCtx} {env : Env} (hf : FndX env ctx.find?) (wf : EnvWF env) {npc : W} {c : Name} (h : GcR ctx env npc c) : ∀ k ∈ csOf ctx c, k.1.type.looseBVarsBounded 0 = true := by
  obtain ⟨np, cs, -, -, -, -, ⟨cv, caps, hI⟩, -⟩ := h
  intro k hk
  unfold csOf at hk
  rw [container_some (hf.1 _ _ hI)] at hk
  simp only [Option.getD_some, List.mem_map] at hk
  obtain ⟨e, he, rfl⟩ := hk
  obtain ⟨n, -, hn⟩ := List.mem_filterMap.1 he
  unfold entC at hn
  obtain ⟨ci, h1, h2⟩ := Option.bind_eq_some_iff.1 hn
  cases h3 : env.find? n with
  | none =>
    obtain ⟨cv', caps', rfl⟩ := hf.2 n h3 ci h1
    simp [nestCtorEntry] at h2
  | some ci' =>
    obtain rfl : ci' = ci := Option.some.inj ((hf.1 _ _ h3).symm.trans h1)
    have w := (wf.consts _ (Env.find?_mem h3)).2.2.2.1
    cases ci' with
    | ctorInfo cv' a b T =>
      unfold nestCtorEntry at h2
      split at h2
      · split at h2
        · split at h2
          · obtain rfl := Option.some.inj h2; exact w
          · exact nomatch h2
        · exact nomatch h2
      · exact nomatch h2
    | _ => simp [nestCtorEntry] at h2

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 : St σ}

theorem Fd_nest_descs_lv (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 100, 101, 115, 99, 115, 95, 108, 118]) [a, b, c] = Nm.l_nest_descs_lv C a b c := by unfold Fd; rw [Nm.F_nest_descs_lv hctx]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`nest_descs_lv`**. -/
theorem Kx.descsLv (x : Kx V G g0 s) {cd uw : W} {l : List (ConstantVal × Nat)} {us : List Level} (hD : x.Dsc cd l) (hl : l.length < 2 ^ 32) (hu : x.Lz uw us) :
    wp (Nm.l_nest_descs_lv C cd (nw l.length) uw) (fun _ s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ ∀ c ∈ l, us.length = c.1.levelParams.length) X s := by
  dsimp only [Nm.l_nest_descs_lv, Nm.s_nest_descs_lv]
  refine wp_retS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 2) (n := l.length) hl (fun i vs s5 => i ≤ l.length ∧ s5.mem = s.mem ∧ vs = [nw i, cd, nw l.length, uw] ∧ (∃ y : Kx V G g0 s5, (∀ k, x.Le k NoW y) ∧ y.top = x.top) ∧ ∀ c ∈ l.take i, us.length = c.1.levelParams.length)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, rfl, ⟨x, fun _ => .refl _, rfl⟩, fun _ h => (nomatch h)⟩
  · rintro i vs s5 hi ⟨-, hm, rfl, ⟨y, y1, y2⟩, y3⟩
    obtain ⟨n, t, q, -, -, -, -, -, -, a7, a8⟩ := hD i l[i] (List.getElem?_eq_getElem hi)
    obtain ⟨o, -, b2, b3, -⟩ := x.nmsRow a8
    obtain ⟨c1, c2⟩ := x.lsLen hu
    rw [← hm] at a7 b2 c1
    refine wp_ev a7 (wp_ev b2 (wp_ev c1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun h => wp_pure ?_)))
    refine ⟨hi, hm, by show [nw i + 1, _, _, _] = _; rw [nw_add1], ⟨y.dec, fun k => (y1 k).trans y.le_dec (Nat.le_refl _), y2⟩, fun c hc => ?_⟩
    rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact y3 c hc
    · exact (nw_inj32 (by omega) c2 (Classical.byContradiction h)).symm
  rintro vs s5 ⟨-, -, rfl, ⟨y, y1, y2⟩, y3⟩
  rw [List.take_length] at y3
  exact wp_pure ⟨y, y1, y2, y3⟩

/-- **The end of the hole records moves.** -/
theorem Kx.Wks.ptop {x : Kx V G g0 s} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) {t' : Nat} (h8 : t' % 32 = 0) (hr : 293265735680 ≤ t' ∧ t' < 293332844544) :
    ConPanqueque.Lift.st64 C s.mem 292057776408 (nw t') = some (upd1 s.mem 292057776408 (nw t')) ∧ ∃ y : Kx V G g0 (⟨upd1 s.mem 292057776408 (nw t'), s.clock, s.ffi⟩ : St σ), (∀ t0, x.Le x.top (WkZ t0) y) ∧ y.top = x.top ∧ y.Wks H st l t' := by
  obtain ⟨p, y, y1, y2, -⟩ := x.st64 (Z := fun q => q = 292057776408) (k := x.top) (a := 292057776408) (v := nw t') (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => rfl
  refine ⟨p, y, fun t0 => y1.mono (Nat.le_refl _) fun q hq => .inr (.inl (by subst hq; decide)), y2, ?_⟩
  have cel : ∀ q : W, Pst q → q.toNat ≠ 292057776408 → (upd1 s.mem 292057776408 (nw t')) q = s.mem q := fun q hq hn => y1.ps q hq fun z => hn (congrArg BitVec.toNat z)
  have hF := y1.frd (H := H) (Nat.le_refl _)
  have key : ∀ {B : W} {ks : List NestKey}, 293131517952 ≤ B.toNat → B.toNat % 16 = 0 → B.toNat + 16 * ks.length ≤ 293198626816 → x.Keys B ks → y.Keys B ks := fun {B ks} b1 b2 b3 hy i hi => by
    have e := kyA_nat (b := B) (i := i) (by omega) (by omega)
    refine (hy i hi).keep y1 fun o ho => ?_
    have eo : (kyA B i + o).toNat = B.toNat + 16 * i + o.toNat ∧ o.toNat ≤ 8 ∧ o.toNat % 4 = 0 := by
      have : o.toNat ≤ 8 ∧ o.toNat % 4 = 0 := by rcases ho with rfl | rfl | rfl <;> decide
      rw [BitVec.toNat_add, e]; omega
    have := align8_toNat (kyA B i + o)
    exact ld32_congr (by omega) (cel _ (by unfold Pst; omega) (by omega))
  obtain ⟨a, n, p1, p2, p3, p4, p5⟩ := h.ph
  have hn := h.nl
  refine ⟨(cel _ (by unfold Pst; decide) (by decide)).trans h.kc, h.kl, key (by decide) (by decide) (by have := h.kl; show _ + 16 * st.keys.toList.length ≤ _; rw [Array.length_toList, show (293131517952 : W).toNat = 293131517952 from rfl]; omega) h.ky, (cel _ (by unfold Pst; decide) (by decide)).trans h.ac, h.al,
    key (by decide) (by decide) (by have := h.al; rw [show (293165072384 : W).toNat = 293165072384 from rfl]; omega) h.ak, h.am, (cel _ (by unfold Pst; decide) (by decide)).trans h.nc, h.nl, fun i hi => ?_, upd1_self s.mem 292057776408 (nw t'), h8, hr,
    ⟨a, n, (cel _ (by unfold Pst; decide) (by decide)).trans p1, (cel _ (by unfold Pst; decide) (by decide)).trans p2, p3, y1.ts p4 (Nat.le_refl _), p5⟩⟩
  have e := nfA_nat (i := i) (by omega)
  have e8 : (nfA i + 8).toNat = 293198626816 + 32 * i + 8 := by rw [BitVec.toNat_add, e, show (8 : W).toNat = 8 from rfl]; omega
  refine (h.nf i hi).keep y1 hF (fun o o1 o2 => ?_) (cel _ (by unfold Pst; omega) (by omega))
  have eo : (nfA i + o).toNat = 293198626816 + 32 * i + o.toNat := by rw [BitVec.toNat_add, e]; omega
  have := align8_toNat (nfA i + o)
  exact ld32_congr (by omega) (cel _ (by unfold Pst; omega) (by omega))

theorem Fd_nest_out_sorts' (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [110, 101, 115, 116, 95, 111, 117, 116, 95, 115, 111, 114, 116, 115]) [a, b, c, d] = Nm.l_nest_out_sorts C a b c d := by unfold Fd; rw [Nm.F_nest_out_sorts hctx]; rfl

/-- **A frame walked**, for every model of the state left. -/
def FrK (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (ctx : NestCtx) (f : Nat) (prog : List NestHole) (us : List Level) (ds : List Expr) (npc : Nat) (g : List (Name × Expr)) (st st' : NestState) : Prop :=
  ∀ env' ps, Stg q T env env' ps → EnvX env env' → StoredFacts env' → nestFrame ctx (semOps V env M ctx.sort) env' (nestPos (semOps V env M ctx.sort) env' ctx f) prog (ctx.hiAt prog.length) us ds npc g st = .ok st'

/-- The recorded sorts, as `nestFrameSorts`. -/
theorem frSorts_ok {env env' : Env} {M : Name → List Nat → V} {q : QCtx} {T : Nat → Expr} {sort : Level} {hi : Nat} {os : List (List NestFieldKind × Expr)} {cs : List (ConstantVal × Nat)} (h : OsR env M q T false sort hi os) {ps : List Name} (hq : Stg q T env env' ps)
    (hl : ∀ (k : Nat) c o, cs[k]? = some c → os[k]? = some o → o.1.length = c.2) : nestFrameSorts (semOps V env M sort) env' sort hi cs os = .ok () :=
  nestFrameSorts_ok fun k c o a b => by
    obtain ⟨fvs, B, h1, h2⟩ := h o (List.mem_of_getElem? b)
    have e := hl k c o a b
    have hn := ConLeche.Verify.openPisAtFvars_length _ h1
    have r := h2.runQ hq (nP := hi) fun j hj => (ConLeche.Model.openPisAtFvars_vars _ h1).2 j _ (List.getElem?_eq_getElem hj)
    rw [hn, e] at r
    exact ⟨fvs, B, e ▸ h1, r⟩

theorem frVars_closed {hi : Nat} {g : List (Name × Expr)} : ∀ v ∈ frVars hi g, v.looseBVarsBounded 0 = true := fun v hv => by
  obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hv
  rw [getDE (d := .sort .zero) hi', frVars_get (by rwa [frVars_len] at hi')]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`nest_frame`** is `nestFrame`. -/
theorem Kx.nestFrame (x : Kx V G g0 s) (Y : Gy G) {ctx : NestCtx} {q : QCtx} {T : Nat → Expr} {f : Nat} (P : PosK V G g0 (C := C) (X := X) ctx q T f) (hf : FndX G.env ctx.find?) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} {prog : List NestHole} {us : List Level}
    {ds : List Expr} {g : List (Name × Expr)} {pp uw dw gn gt : W} {npc : Nat} (hW : x.Wx ctx q T) (hK : x.Wks H st l t) (hH : ∀ a, H a → a < x.top) (hF : x.Frm ctx pp prog t) (hu : x.Lz uw us) (hd : x.Ts dw ds) (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true)
    (hdf : ∀ a ∈ ds, a.fvarRange ≤ ctx.hiAt prog.length) (hl0 : ds.length < 2 ^ 30) (hg : x.Nma gn (g.map (·.1))) (hgt : x.Ts gt (g.map (·.2))) (hgl : g.length < 2 ^ 26) (hnp : npc < 2 ^ 32) :
    wp (Nm.l_nest_frame C (nw f) pp (nw prog.length) (nw (ctx.hiAt prog.length)) uw dw (nw ds.length) (nw npc) gn gt (nw g.length)) (fun _ s' => ∃ (y : Kx V G g0 s') (st' : NestState), x.Le x.top (WkZ t) y ∧ y.Wks H st' l t ∧
      ∀ m, y.P m → x.P m ∧ FrK G.env m.M q T ctx f prog us ds npc g st st') X s := by
  have f1 := hF.lo; have f2 := hF.tp; have f3 := hF.t8; have f4 := hF.hi
  have hnn := hW.lt; have hnP := hW.np
  have hnm : (g.map (·.1)).length = g.length := List.length_map _
  have hpl : prog.length < 2 ^ 21 := by omega
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = ctx.hiAt prog.length := ⟨_, rfl⟩
  have hhn : hi = ctx.nP + ctx.names.length + prog.length := hhi
  dsimp only [Nm.l_nest_frame, Nm.s_nest_frame]
  -- the levels
  obtain ⟨v, v1, v2⟩ := hu.toLs
  refine wp_ev v1 (wp_ite (fun v0 => wp_retS ?_) fun _ => wp_throw (G.hE _ _))
  have hul : x.Ls uw us := v2 v0
  -- the key checks
  refine wp_seqS (wp_popS ?_)
  rw [← hnm]
  refine x.frKeys Y hW hf hu hd (by omega) hdc hg (by omega) (r := []) fun s1 y1 k1 k2 k3 => ?_
  rw [hnm]
  dsimp only [popQ, seqQ, List.tail]
  have k1t : x.Le x.top (WkZ t) y1 := k1.mono (Nat.le_refl _) fun _ q => WkZ.qs q
  have topN : (pp + (nw prog.length + nw g.length) <<< (5 : Nat) : W).toNat = t + 32 * g.length := by
    have := recA_nat (pp := pp) (o := 0) (i := prog.length + g.length) (by omega) (by omega) (by decide)
    rw [show ∀ a : W, a + 0 = a from fun a => BitVec.add_zero a, show (0 : W).toNat = 0 from rfl] at this
    rw [nwA]; omega
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hc => ?_
  have hr : t + 32 * g.length < 293332844544 := by
    refine Nat.lt_of_not_le fun q => hc (BitVec.le_def.2 ?_)
    show _ ≤ (pp + (nw prog.length + nw g.length) <<< (5 : Nat) : W).toNat
    rw [topN]; exact q
  have topE : (pp + (nw prog.length + nw g.length) <<< (5 : Nat) : W) = nw (t + 32 * g.length) := BitVec.eq_of_toNat_eq (by rw [topN]; unfold nw; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨t', ht'⟩ : ∃ t', t' = t + 32 * g.length := ⟨_, rfl⟩
  -- the arrays
  refine wp_popS ?_
  show wp (PM.call (Nm.l_xalloc C ((nw g.length + 1) <<< (2 : Nat))) _ _) _ _ _
  refine wp_call ((y1.dec.room1 (n := g.length) (by omega)).imp (fun ho s2 ⟨a, a1, a2, a3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have a2 : ho.toNat = y1.top := a2
  have ya : y1.Le y1.top NoW a := y1.le_dec.trans a1 (Nat.le_refl _)
  refine wp_popS (wp_seqS ?_)
  show wp (PM.call (Nm.l_xalloc C ((nw ds.length + 1) <<< (2 : Nat))) _ _) _ _ _
  refine wp_call ((a.dec.room1 (n := ds.length) (by omega)).imp (fun di s3 ⟨b, b1, b2, b3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have b2 : di.toNat = a.top := b2
  have ab : a.Le a.top NoW b := a.le_dec.trans b1 (Nat.le_refl _)
  have xa : x.Le x.top (WkZ t) a := k1t.trans ya.no k1t.top
  -- two arrays of that length fit
  have hl : ds.length < 2 ^ 29 := by
    by_cases h0 : ds = []
    · subst h0; decide
    · have h1 := (hd.fil h0).1
      have h2 : dw.toNat + 4 * ds.length ≤ x.top := h1.2.2
      have h3 : di.toNat + 4 * (ds.length + 1) ≤ b.top := b3.2.2
      have h4 : 283467841536 ≤ dw.toNat := h1.2.1
      have h5 := b.th; have h6 := xa.top
      omega
  refine wp_popS (wp_seqS ?_)
  -- the images
  refine Kx.frImgs (x := a) (z := b) ab (hF.le xa (Nat.le_refl _)).im (xa.ts hd (Nat.le_refl _)) (by omega) b3 (by omega) (r := []) fun s4 c c1 c2 c3 => ?_
  dsimp only [popQ, seqQ, List.tail]
  -- the records
  have yc : y1.Le y1.top NoW c := ya.trans c1 ya.top
  refine Kx.frRecs (x := y1) (z := c) yc (hF.le k1t (Nat.le_refl _)) (k1.lvs hul) (k1.nma hg (Nat.le_refl _)) (k1.ts hgt (Nat.le_refl _)) hr hdf (by omega) (by omega) (c1.buf a3) (by omega) (by have := a3.2.2; omega) c3 (r := []) fun s5 d d1 d2 d3 d4 => ?_
  dsimp only [popQ, seqQ, List.tail]
  have yd : y1.Le y1.top (WkZ t) d := d1.mono (Nat.le_refl _) fun q hq => by have := hq.1; have := hq.2; unfold WkZ; omega
  have xd : x.Le x.top (WkZ t) d := k1t.trans yd k1t.top
  have hKd : d.Wks H st l t := (hK.qs k1 (Nat.le_refl _)).move d1 (Nat.le_refl _) fun q hq => .inr (.inr (by have := hq.1; omega))
  -- the end of the records
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some hKd.tc)) ?_
  show wp _ _ _ _
  nrm
  rw [topE, ← ht']
  obtain ⟨p1, e, e1, e2, e3⟩ := hKd.ptop (t' := t') (by omega) (by omega)
  refine wp_upd p1 ?_
  have xe : x.Le x.top (WkZ t) e := xd.trans (e1 t) xd.top
  -- the containers
  refine wp_popS (wp_seqS (wp_popS ?_))
  rw [← hnm]
  refine e.frCont hf (xe.nma hg (Nat.le_refl _)) (by omega) (r := []) fun s6 u u1 u2 => ?_
  dsimp only [popQ, seqQ, List.tail]
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = (g.map (·.1)).flatMap (csOf ctx) := ⟨_, rfl⟩
  have csl : cs.length ≤ g.length * 2 ^ 28 := by rw [hcs, ← hnm]; exact flatC_len u2
  have gl21 : g.length < 2 ^ 21 := by omega
  rw [← hcs]
  -- the rows
  show wp (PM.call (Nm.l_xalloc C ((nw cs.length + 1) <<< (4 : Nat))) _ _) _ _ _
  refine wp_call ((u.dec.room16L (n := cs.length) (by omega)).imp (fun cd s7 ⟨b', b1', b2', b3'⟩ => ?_) fun _ _ _ q => wp_throw q)
  have b2' : cd.toNat = u.top := b2'
  have b3' : u.top + 16 * (cs.length + 1) ≤ b'.top := b3'
  have ub : u.Le u.top NoW b' := u.le_dec.trans b1' (Nat.le_refl _)
  have eu : e.Le e.top NoW b' := u1.trans ub u1.top
  have hth := b'.th; have u8 := u.t8; have utl := u.tl
  refine wp_popS (wp_seqS (wp_popS ?_))
  refine Kx.frDescs (x := u) (z := b') ub hf ((xe.trans u1.no xe.top).nma hg (Nat.le_refl _)) (by omega) u2 (by omega) (by omega) (by omega) (by rw [← hcs]; omega) (r := []) fun s8 w w1 w2 w3 => ?_
  dsimp only [popQ, seqQ, List.tail]
  rw [hnm]
  rw [← hcs] at w3
  rw [← hhi, ← ht'] at d3
  have ew : e.Le e.top NoW w := u1.trans w1 u1.top
  have xw : x.Le x.top (WkZ t) w := xe.trans ew.no xe.top
  -- the levels of the constructors
  refine wp_seqS ?_
  show wp (PM.call (Nm.l_nest_descs_lv C cd (nw cs.length) uw) _ _) _ _ _
  refine wp_call ((w.dec.descsLv (w3.keep (k := w.top) (Z := NoW) w.le_dec (by omega) (by omega) (by omega) fun _ _ _ _ => rfl) (by omega) ((xw.trans w.le_dec xw.top).lz hu)).imp (fun _ s9 ⟨z, z1, z2, z3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have wz : w.Le w.top NoW z := w.le_dec.trans (z1 _) (Nat.le_refl _)
  have dz : d.Le d.top (WkZ t') z.dec := ((e1 t').trans (ew.trans (wz.trans z.le_dec wz.top) ew.top).no (Nat.le_of_eq e2.symm))
  have xz : x.Le x.top (WkZ t) z.dec := xw.trans (wz.trans z.le_dec wz.top).no xw.top
  have uz : u.Le u.top NoW z.dec := w1.trans (wz.trans z.le_dec wz.top) w1.top
  have ez : e.Le e.top NoW z.dec := ew.trans (wz.trans z.le_dec wz.top) ew.top
  have hpr : (frHoles hi us ds g prog).length = g.length + prog.length := frHoles_len
  obtain ⟨A, hA⟩ : ∃ A : CtP, A = { ctx := ctx, q := q, T := T, F := fun _ => f, H := H, st := st, l := l, t := t', prog := frHoles hi us ds g prog, us := us, ds := ds, names := g.map (·.1), hs := frVars hi g, cs := cs, root := 0, ff := nw f, pp := pp, uw := uw, dw := dw, gn := gn, hp := ho, cd := cd } := ⟨_, rfl⟩
  have hAhi : A.hi = hi + g.length := by rw [hA]; show ctx.nP + ctx.names.length + (frHoles hi us ds g prog).length = _; rw [hpr]; omega
  have hB : z.dec.CtB (C := C) (X := X) A := by
    subst hA
    exact {
      W := hW.move xz (Nat.le_refl _)
      K := e3.no ez (Nat.le_refl _)
      hH := fun a ha => Nat.lt_of_lt_of_le (hH a ha) xz.top
      F := d3.le dz (Nat.le_refl _)
      P := fun _ => P
      f0 := fun _ _ => rfl
      f1 := fun h => absurd rfl h
      u := xz.lz hu
      d := xz.ts hd (Nat.le_refl _)
      dl := by show ds.length + (g.map (·.1)).length < _; omega
      gn := .inr ⟨rfl, xz.nma hg (Nat.le_refl _)⟩
      hp := by have := dz.ts d4 (Nat.le_refl _); rwa [← hhi] at this
      hsl := by show (frVars hi g).length = _; rw [frVars_len, hnm]
      cd := w3.keep (k := w.top) (wz.trans z.le_dec wz.top) (by omega) (by omega) (by omega) fun a a4 a1' a2' => by
        have := align8_toNat a
        exact ld32_congr a4 ((wz.trans z.le_dec wz.top).ar _ (by unfold Arn; omega) (by omega))
      c8 := by show cd.toNat % 8 = 0; omega
      c1 := by show _ ≤ cd.toNat; omega
      c2 := by show cd.toNat + 16 * cs.length ≤ _; have := (wz.trans z.le_dec wz.top).top; omega
      cc := fun c hc => by
        have hc : c ∈ cs := hc
        rw [hcs] at hc
        obtain ⟨n, h1, h2⟩ := List.mem_flatMap.1 hc
        exact csOf_closed hf x.Q.inv.ct.wf (u2 n h1) c h2
      dc := hdc
      hc := frVars_closed
      l0 := fun _ => z3
      l1 := fun h => absurd rfl h }
  show wp (PM.call (Fd C Nm.prog _ [0, nw f, pp, nw prog.length + nw g.length, nw (ctx.hiAt prog.length) + nw g.length, uw, dw, nw ds.length, gn, nw g.length, ho, cd, nw cs.length]) _ _) _ _ _
  rw [Fd_nest_ctors G.hctx]
  have hct := z.dec.nestCtors Y hB
  rw [hAhi] at hct
  have e5 : A.prog.length = prog.length + g.length := by rw [hA]; show (frHoles hi us ds g prog).length = _; rw [hpr]; omega
  rw [e5] at hct
  subst hA
  rw [← hhi, nwA, nwA]
  dsimp only at hct
  rw [hnm] at hct
  refine wp_call (hct.imp (fun ou s10 ⟨r, ph, mp, di', st', os, hr'⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xr : x.Le x.top (WkZ t) r := xz.trans (hr'.S.le.mono (Nat.le_refl _) fun q hq => hq.mono (by show t ≤ t'; omega)) xz.top
  have hbd := (hW.move xr (Nat.le_refl _)).bd
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some hbd)) (wp_popS (wp_seqS ?_))
  -- the frame, for a model of the state left
  have run : ∀ m, r.P m → x.P m ∧ ∀ env' ps, Stg q T G.env env' ps → EnvX G.env env' → StoredFacts env' → (ctx.bound = true → nestFrameSorts (semOps V G.env m.M ctx.sort) env' ctx.sort (hi + g.length) cs os = .ok ()) →
      ConLeche.nestFrame ctx (semOps V G.env m.M ctx.sort) env' (ConLeche.nestPos (semOps V G.env m.M ctx.sort) env' ctx f) prog hi us ds npc g st = .ok st' := fun m hm => by
    obtain ⟨n1, n2⟩ := hr'.run m hm
    have n1' : y1.P m := yd.p m (dz.p m n1)
    obtain ⟨n3, n4⟩ := k3 m n1'
    refine ⟨n3, fun env' ps h1 h2 h3 h4 => ?_⟩
    have n2' := n2 env' ps h1 h2 h3
    rw [List.take_length] at n2'
    refine frame_ok (keyChecks_ok fun c hc => n4 c hc env' ps _ _ h1 h2 h3) (cs := cs) ?_ (by have := n2'.run; rw [hAhi] at this; exact this) h4
    rw [hcs]
    refine group_ok (q := fun c => (nestContainer ctx c).getD (0, [])) fun c hc => ?_
    obtain ⟨np, cs', c1', -, c3', c4', -⟩ := u2 c hc
    rw [c1']
    exact ⟨rfl, fun h => (nwInj (a := np) (b := npc) (by omega) (by omega) (c3' h) : np = npc)⟩
  have hlen : ∀ m, r.P m → ∀ env' ps, Stg q T G.env env' ps → EnvX G.env env' → StoredFacts env' → ∀ (k : Nat) c o, cs[k]? = some c → os[k]? = some o → o.1.length = c.2 := fun m hm env' ps h1 h2 h3 => by
    have n2' := (hr'.run m hm).2 env' ps h1 h2 h3
    rw [List.take_length] at n2'
    exact (CtsR.len n2').2
  have hKr : r.Wks H st' l t' := hr'.K.weak fun _ h => .inl h
  refine wp.imp (Q := fun r1 s11 => ∃ y : Kx V G g0 s11, r1 = SR.norm [ou, cd, nw cs.length, nw t, ho, nw t', nw f, pp, nw prog.length, nw hi, uw, dw, nw ds.length, nw npc, gn, gt, nw g.length] ∧ x.Le x.top (WkZ t) y ∧ y.Wks H st' l t' ∧ ∀ m, y.P m → x.P m ∧ FrK G.env m.M q T ctx f prog us ds npc g st st') ?_
    (fun r1 s11 h => ?_) fun _ _ _ q => q
  · cases hb : ctx.bound with
    | false =>
      refine wp_ite (fun _ => wp_pure ⟨r, rfl, xr, hKr, fun m hm => ⟨(run m hm).1, fun env' ps h1 h2 h3 => ?_⟩⟩) fun h => absurd rfl h
      rw [← hhi]
      exact (run m hm).2 env' ps h1 h2 h3 fun h => by rw [hb] at h; exact nomatch h
    | true =>
      refine wp_ite (fun h => absurd h (by decide)) fun _ => ?_
      show wp (PM.call (Fd C Nm.prog _ [ou, nw cs.length, nw hi + nw g.length, 0]) _ _) _ _ _
      rw [Fd_nest_out_sorts' G.hctx, nwA]
      have wr := hW.move (xr.trans r.le_dec.no xr.top) (Nat.le_refl _)
      obtain ⟨p, Lp, qb, -⟩ := wr.qb
      have ol := hr'.S.ol; have olo := hr'.S.lo; have oo := hr'.S.o
      dsimp only at ol olo oo
      have z8 := z.dec.t8; have zl := z.dec.tl; have rth := r.th
      have ho' := hr'.S.osT.le (Z := NoW) r.le_dec (Nat.le_refl _) (by omega) (by omega) (by omega)
      have hO := r.dec.outSorts Y qb (iw := 0) (isp := false) ⟨fun _ => rfl, fun _ => rfl⟩ wr.st (hi := hi + g.length) ho' (by omega) (by omega) (by omega) (by show _ ≤ r.top; omega) (by omega)
      rw [ol] at hO
      refine wp_call (hO.imp (fun _ s12 ⟨y, y1', _, y2'⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
      have ry : r.Le r.top QsW y := r.le_dec.no.trans y1' (Nat.le_refl _)
      refine ⟨y, rfl, xr.trans (ry.mono (Nat.le_refl _) fun _ q => WkZ.qs q) xr.top, hKr.qs ry (Nat.le_refl _), fun m hm => ?_⟩
      obtain ⟨n1, n2⟩ := y2' m hm
      refine ⟨(run m n1).1, fun env' ps h1 h2 h3 => ?_⟩
      rw [← hhi]
      exact (run m n1).2 env' ps h1 h2 h3 fun _ => frSorts_ok n2 h1 (hlen m n1 env' ps h1 h2 h3)
  obtain ⟨y, rfl, h1, h2, h3⟩ := h
  dsimp only [popQ, seqQ, List.tail]
  obtain ⟨p2, w', w1', w2', w3'⟩ := h2.ptop (t' := t) (by omega) (by omega)
  exact wp_upd p2 (wp_pure ⟨w', st', h1.trans (w1' t) h1.top, w3', fun m hm => h3 m ((w1' t).p m hm)⟩)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.csOf_closed
#print axioms ConPanqueque.Lift.Front.Kx.descsLv
#print axioms ConPanqueque.Lift.Front.Kx.Wks.ptop
#print axioms ConPanqueque.Lift.Front.Kx.nestFrame
