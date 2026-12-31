import ConPanqueque.Lift.Trial.BkHc

/-!
# Trial: the positivity stage

**`Kx.Pvs`**: the state of the block phase from the walk on.  **`Kx.Pvs.positivity`**: `ind_block_positivity` is `checkBlockPositivity`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem BlE.dsF_mem {B : BlE} {c : ConstantVal × Nat} (h : c ∈ B.dsF) : ∃ e ∈ B.cts, c = (⟨e.nm, e.lps, e.ty⟩, e.nf) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  unfold allcN at hj
  obtain ⟨i, -, hj⟩ := List.mem_flatMap.1 hj
  have hj := List.mem_range.1 (List.mem_filter.1 hj).1
  refine ⟨B.cts[j], List.getElem_mem hj, ?_⟩
  show ((⟨(B.cts.getD j default).nm, (B.cts.getD j default).lps, (B.cts.getD j default).ty⟩ : ConstantVal), (B.cts.getD j default).nf) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

/-- The first hole record. -/
def psB : Nat := 293265735680

/-- What the stage writes. -/
def PvZ (q : W) : Prop := WkZ psB q ∨ NfZ q

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat} {s0 : Level}

/-- **The state of the block phase** from the walk on. -/
structure Kx.Pvs (x : Kx V G g0 s) (pl : Nat) (B : BlE) (ns : List Nat) (F : Name → Nat → W) (cv tv : List Expr) (p : W) (cap : Nat) (es : List QE) (b : Nat) (s0 : Level) : Prop where
  ph : x.Phw pl B ns F cv p cap es b
  nc : x.Nc B ns cv tv s0 b
  ql : QlK s.mem
  st : x.Lv (s.mem 292057776224) s0
  al : x.Als
  ip : s.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0

theorem PvZ.sep {q : W} (h : PvZ q) : (¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q) ∧ ¬ NcZ q ∧ ¬ IaW q ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776384) ∧ q ≠ 292057776672 ∧ q ≠ 292057776680 := by
  rcases h with h | h
  · refine ⟨h.phw, h.nc, h.nqb.2, ?_, ?_, ?_⟩
    · intro a; have := h.num; omega
    · rintro rfl; have := h.num; revert this; decide
    · rintro rfl; have := h.num; revert this; decide
  · obtain rfl : q = 292057776416 := h
    refine ⟨⟨by unfold PhC TbC LpZ ElZ TlC; decide, fun a => ?_, by unfold TbA; decide, by unfold MpC MpA; decide⟩, by unfold NcZ; decide, fun a => ?_, by decide, by decide, by decide⟩
    · have := ownIm a; revert this; decide
    · rcases a with a | a | a
      · have := ownIa a; revert this; decide
      · revert a; decide
      · revert a; decide

theorem Kx.Pvs.move {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Pvs pl B ns F cv tv p cap es b s0) (hl : x.Le x.top PvZ y) : y.Pvs pl B ns F cv tv p cap es b s0 := by
  have c1 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776384 → s'.mem q = s.mem q := fun q hq => hl.ps q (by unfold Pst; omega) fun z => z.sep.2.2.2.1 hq
  have c2 : s'.mem 292057776672 = s.mem 292057776672 := hl.ps _ (by unfold Pst; decide) fun z => z.sep.2.2.2.2.1 rfl
  have c3 : s'.mem 292057776680 = s.mem 292057776680 := hl.ps _ (by unfold Pst; decide) fun z => z.sep.2.2.2.2.2 rfl
  refine ⟨h.ph.le hl fun q z => z.sep.1, h.nc.move h.ph.mp.b8 ((hl.lt (S := NoW) fun q z => z.sep.1.2.2.1).lw (Nat.le_refl _)) fun q z => z.sep.2.1, ?_, ?_, hl.als (fun q z => z.sep.2.2.1) h.al, (c1 _ (by decide)).trans h.ip⟩
  · unfold QlK; rw [c2, c3, c1 _ (by decide), c1 _ (by decide)]; exact h.ql
  · rw [c1 _ (by decide)]; exact hl.lv h.st

theorem Kx.Pvs.no {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Pvs pl B ns F cv tv p cap es b s0) (hl : x.Le x.top NoW y) : y.Pvs pl B ns F cv tv p cap es b s0 := h.move (hl.mono (Nat.le_refl _) fun _ q => q.elim)

/-- **The stage's run**, for every model of the state left. -/
def PvK (env : Env) (M : Name → List Nat → V) (B : BlE) (ns : List Nat) (cv : List Expr) (es : List QE) (s0 : Level) (f : Name → Option ConstantInfo) (st' : NestState) (fl : Bool) : Prop :=
  ∀ env' ps, Stg (qC es) (qT es) env env' ps → EnvX env env' → StoredFacts env' →
    ∃ outs, checkBlockPositivity (semOps V env M s0) env' f ((B.shc ns cv).withSort s0) = .ok (outs, st') ∧ nestKindsFlat (nestOutKinds outs) = fl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_block_positivity`.** -/
theorem Kx.Pvs.positivity {x : Kx V G g0 s} (h : x.Pvs pl B ns F cv tv p cap es b s0) (Y : Gy G) {f : Name → Option ConstantInfo} (hf : FndX G.env f) (hcl : ∀ c ∈ B.dsF, c.1.type.looseBVarsBounded 0 = true) (hp0 : s.mem 292057776440 = 0) {H : Nat → Prop} (hH : ∀ a, H a → a < x.top) :
    wp (Nm.l_ind_block_positivity C) (fun _ s' => ∃ (y : Kx V G g0 s') (st' : NestState) (fl : Bool), x.Le x.top PvZ y ∧ y.Pvs pl B ns F cv tv p cap es b s0 ∧ y.Wks H st' [] psB ∧ s'.mem 292057776416 = nfW fl ∧
      ∀ m, y.P m → x.P m ∧ PvK G.env m.M B ns cv es s0 f st' fl) X s := by
  have hnt := h.ph.ph.tab.ntl
  have hnc := h.ph.ph.tab.ncl
  have hnp := h.nc.np
  have hN := B.nctx_names ns cv tv s0 f
  have hL : (B.nctx ns cv tv s0 f).lps = B.lps := BlE.lps0 h.ph.ph.nt0 ns cv s0
  have hnl : B.names.length = B.tys.length := List.length_map ..
  obtain ⟨R, hop⟩ := h.nc.op
  obtain ⟨htl, htc⟩ := opn_vars hop
  have hln := B.dsF_len
  have hgn : B.dsF.length ≤ B.cts.length := by rw [hln]; exact gpo_le
  have hlp : ∀ c ∈ B.dsF, c.1.levelParams = B.lps := fun c hc' => by obtain ⟨e, he, rfl⟩ := BlE.dsF_mem hc'; exact h.ph.ph.eC e he
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  obtain ⟨wnt, ent⟩ : ∃ w, w = nw B.tys.length := ⟨_, rfl⟩
  obtain ⟨wnp, enp⟩ : ∃ w, w = nw B.np := ⟨_, rfl⟩
  obtain ⟨wn, en⟩ : ∃ w, w = nw B.dsF.length := ⟨_, rfl⟩
  dsimp only [Nm.l_ind_block_positivity, Nm.s_ind_block_positivity]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some (h.ph.ph.tab.nt.trans ent.symm))) (wp_ev ((dm _ _ (by decide)).trans (congrArg some (h.ph.ph.tab.np.trans enp.symm))) (wp_ev ((dm _ _ (by decide)).trans (congrArg some (h.ph.ph.na.trans (show _ = wn by rw [en, hln])))) (wp_retS ?_)))
  have xx := x.le_dec (k := x.top) (Z := NoW)
  refine wp_call ((h.ph.ph.no xx).ownDescs.imp (fun cd s1 ⟨a, a1, a2, a3, a4⟩ => ?_) fun _ _ _ q => wp_throw q)
  have a2 : cd.toNat = x.top := a2
  have xa := xx.trans a1 (Nat.le_refl _)
  have ha := h.no xa
  have x8 := x.t8; have xl := x.tl
  obtain ⟨us, hus⟩ : ∃ w, w = s1.mem 292057776184 := ⟨_, rfl⟩
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hus.symm)) (wp_popS (wp_seqS ?_))
  -- the placeholders
  have ad := a.le_dec (k := a.top) (Z := NoW)
  have p0 : a.dec.Phl H := ⟨s1.mem 292057776432, 0, rfl, (xa.ps _ (by unfold Pst; decide) fun q => q).trans hp0, by decide, Kx.Ts.nil, fun a a1 a2 _ => absurd a2 (by omega)⟩
  show wp (PM.call (Fd C Nm.prog _ [wnp]) _ _) _ _ _
  rw [Fd_nest_phs G.hctx, enp]
  refine wp_call ((a.dec.phl0 p0 (ha.no ad).ph.ph.s0 (fun q hq => Nat.lt_of_lt_of_le (hH q hq) xa.top) (n := B.np) (by omega)).imp (fun phs s2 ⟨c, c1, c2, c3, _⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  rw [← enp]
  have ac : a.Le a.top PvZ c := (ad.mono (Nat.le_refl _) fun _ q => q.elim).trans (c1.mono (Nat.le_refl _) fun _ q => .inl (PhZ.wk q)) (Nat.le_refl _)
  have hc' := ha.move ac
  have hWc := hc'.nc.wx hc'.ph hc'.ql hc'.st hc'.al f
  have cDs := ac.dsc (Nat.le_refl _) a4 (by omega) (by omega) (by omega)
  have cus : c.Lz us (B.lps.map .param) := ac.lz (hus ▸ ha.ph.ph.lps.lsv.lz)
  -- the uniform occurrences
  have act := ac.top
  refine c.uniRun hWc (l := B.dsF) (ent.trans (by rw [hN, hnl])) enp en cDs (by omega) (by omega) (by omega) c3 (by rw [hL]; exact cus) (fun q hq => (hlp q hq).trans hL.symm) fun s3 d cd1 hun => ?_
  show wp _ _ _ _
  -- the cells of the walk
  obtain ⟨u1, d1, r1, t1⟩ := d.wcel (a := 292057776384) 0 (by decide) (by decide)
  refine wp_upd u1 ?_
  obtain ⟨u2, d2, r2, t2⟩ := d1.wcel (a := 292057776392) 0 (by decide) (by decide)
  refine wp_upd u2 ?_
  obtain ⟨u3, d3, r3, t3⟩ := d2.wcel (a := 292057776400) 0 (by decide) (by decide)
  refine wp_upd u3 ?_
  obtain ⟨u4, d4, r4, t4⟩ := d3.wcel (a := 292057776408) 293265735680 (by decide) (by decide)
  refine wp_upd u4 ?_
  obtain ⟨u5, d5, r5, t5⟩ := d4.wcel (a := 292057776416) 0 (by decide) (by decide)
  refine wp_upd u5 ?_
  have rr := Nat.le_refl d.top
  have dd : d.Le d.top PvZ d5 := by
    have z1 := (r1 d.top).mono (Z' := PvZ) rr fun q e => .inl (.inr (.inl (by subst e; decide)))
    have z2 := (r2 d.top).mono (Z' := PvZ) rr fun q e => .inl (.inr (.inl (by subst e; decide)))
    have z3 := (r3 d.top).mono (Z' := PvZ) rr fun q e => .inl (.inr (.inl (by subst e; decide)))
    have z4 := (r4 d.top).mono (Z' := PvZ) rr fun q e => .inl (.inr (.inl (by subst e; decide)))
    have z5 := (r5 d.top).mono (Z' := PvZ) rr fun q e => .inr e
    exact (((z1.trans z2 rr).trans z3 rr).trans z4 rr).trans z5 rr
  have dph : ∀ q : W, q = 292057776432 ∨ q = 292057776440 → upd1 (upd1 (upd1 (upd1 (upd1 s3.mem 292057776384 0) 292057776392 0) 292057776400 0) 292057776408 293265735680) 292057776416 0 q = s3.mem q := fun q hq => by
    rcases hq with rfl | rfl <;> simp [upd1]
  have dv : ∀ v, v = upd1 (upd1 (upd1 (upd1 (upd1 s3.mem 292057776384 0) 292057776392 0) 292057776400 0) 292057776408 293265735680) 292057776416 0 → v 292057776384 = 0 ∧ v 292057776392 = 0 ∧ v 292057776400 = 0 ∧ v 292057776408 = 293265735680 ∧ v 292057776416 = 0 ∧
      ∀ q : W, q = 292057776432 ∨ q = 292057776440 → v q = s3.mem q := fun v hv => by
    subst hv; exact ⟨by simp [upd1], by simp [upd1], by simp [upd1], by simp [upd1], by simp [upd1], dph⟩
  have cd5 : c.Le c.top PvZ d5 := (cd1.mono (Nat.le_refl _) fun _ q => q.elim).trans dd cd1.top
  have hv5 := dv _ rfl
  have cph := c2
  have hph : ∀ q : W, q = 292057776432 ∨ q = 292057776440 → s3.mem q = s2.mem q := fun q hq => cd1.ps q (by rcases hq with rfl | rfl <;> (unfold Pst; decide)) fun q => q
  clear u1 u2 u3 u4 u5 r1 r2 r3 r4 r5 t1 t2 t3 t4 t5 dph dv dd d1 d2 d3 d4
  refine Kx.wp_gen (P := fun s4 e => c.Le c.top PvZ e ∧ s4.mem 292057776384 = 0 ∧ s4.mem 292057776392 = 0 ∧ s4.mem 292057776400 = 0 ∧ s4.mem 292057776408 = 293265735680 ∧ s4.mem 292057776416 = 0 ∧ ∀ q : W, q = 292057776432 ∨ q = 292057776440 → s4.mem q = s2.mem q) d5
    ⟨cd5, hv5.1, hv5.2.1, hv5.2.2.1, hv5.2.2.2.1, hv5.2.2.2.2.1, fun q hq => (hv5.2.2.2.2.2 q hq).trans (hph q hq)⟩ fun s4 e ⟨ce, m1, m2, m3, m4, m5, m6⟩ => ?_
  clear cd5 hv5 d5 hph cd1 rr d
  have he := hc'.move ce
  obtain ⟨wpr, i1, -, i3⟩ := he.nc.pr
  obtain ⟨who, j1, -, j3⟩ := he.nc.ho
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some i1)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some j1)) ?_)
  show wp (PM.call (Fd C Nm.prog _ [1, 0, 293265735680, 0, wnp + wnt, us, wpr, wnp, 0, wnt, who, cd, wn]) _ _) _ _ _
  rw [Fd_nest_ctors G.hctx]
  have ed := e.le_dec (k := e.top) (Z := NoW)
  have hd := he.no ed
  have hWd := hd.nc.wx hd.ph hd.ql hd.st hd.al f
  have ced : c.Le c.top PvZ e.dec := ce.trans (ed.mono (Nat.le_refl _) fun _ q => q.elim) ce.top
  have cet := ce.top
  have hK : e.dec.Wks H {} [] psB := by
    obtain ⟨ap, n, b1, b2, b3, b4, b5⟩ := cph
    exact { kc := m1, kl := by decide, ky := fun i hi => absurd hi (Nat.not_lt_zero _), ac := m2, al := by decide, ak := fun i hi => absurd hi (Nat.not_lt_zero _), am := fun k => Iff.rfl, nc := m3, nl := by decide, nf := fun i hi => absurd hi (Nat.not_lt_zero _),
            tc := m4, t8 := by decide, tr := by decide, ph := ⟨ap, n, (m6 _ (.inl rfl)).trans b1, (m6 _ (.inr rfl)).trans b2, b3, ced.ts b4 (Nat.le_refl _), b5⟩ }
  have h10 : ¬ (1 : W) = 0 := by decide
  have hFm : e.dec.Frm (B.nctx ns cv tv s0 f) 293265735680 [] psB := ⟨by decide, rfl, by decide, by decide, fun i hi => absurd hi (Nat.not_lt_zero _), hWd.ri _ (by decide) (by decide) (by decide)⟩
  have hDd := ced.dsc (Nat.le_refl _) cDs (by omega) (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : CtP, A = { ctx := B.nctx ns cv tv s0 f, q := qC es, T := qT es, F := whnfWalkFuel, H := H, st := {}, l := [], t := psB, prog := [], us := (B.nctx ns cv tv s0 f).lps.map .param, ds := tv, names := (B.nctx ns cv tv s0 f).names, hs := B.hls tv cv, cs := B.dsF, root := 1, ff := 0, pp := 293265735680, uw := us, dw := wpr, gn := 0, hp := who, cd := cd } := ⟨_, rfl⟩
  have hB : e.dec.CtB (C := C) (X := X) A := by
    subst hA
    refine { W := hWd, K := hK, hH := fun q hq => Nat.lt_of_lt_of_le (hH q hq) (Nat.le_trans xa.top (Nat.le_trans c1.top ced.top)), F := hFm, P := fun E => Kx.nestPos Y (ctx := B.nctx ns cv tv s0 f) hf _, f0 := fun q => absurd q h10, f1 := fun _ _ => rfl,
             u := by rw [hL]; exact ced.lz cus, d := ed.ts i3 (Nat.le_refl _), dl := ?_, gn := .inl ⟨rfl, hWd.mb⟩, hp := ed.ts j3 (Nat.le_refl _), hsl := ?_, cd := hDd, c8 := ?_, c1 := ?_, c2 := ?_, cc := hcl, dc := htc,
             hc := ?_, l0 := fun q => absurd q h10, l1 := fun _ q hq => ?_ }
    · show tv.length + (B.nctx ns cv tv s0 f).names.length < _; rw [htl, hN, hnl]; omega
    · show (B.hls tv cv).length = (B.nctx ns cv tv s0 f).names.length; rw [B.hls_len, hN, hnl]
    · show cd.toNat % 8 = 0; omega
    · show _ ≤ cd.toNat; omega
    · show cd.toNat + 16 * B.dsF.length ≤ e.top; omega
    · intro t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
      rfl
    · show q.1.type.instantiateLevelParams q.1.levelParams ((B.nctx ns cv tv s0 f).lps.map .param) = q.1.type
      rw [hL, hlp q hq, Expr.instantiateLevelParams_self]
  have hcall := e.dec.nestCtors Y hB
  have q1 : nw A.hi = wnp + wnt := by subst hA; rw [enp, ent, nwA, ← hnl, ← hN]; rfl
  have q2 : nw A.ds.length = wnp := by subst hA; rw [enp, ← htl]
  have q3 : nw A.names.length = wnt := by subst hA; rw [ent, ← hnl, ← hN]
  have q4 : nw A.cs.length = wn := by subst hA; exact en.symm
  have q5 : A.root = 1 ∧ A.ff = 0 ∧ A.pp = 293265735680 ∧ A.prog = [] ∧ A.uw = us ∧ A.dw = wpr ∧ A.gn = 0 ∧ A.hp = who ∧ A.cd = cd := by subst hA; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [q1, q2, q3, q4, q5.1, q5.2.1, q5.2.2.1, q5.2.2.2.1, q5.2.2.2.2.1, q5.2.2.2.2.2.1, q5.2.2.2.2.2.2.1, q5.2.2.2.2.2.2.2.1, q5.2.2.2.2.2.2.2.2] at hcall
  refine wp_call (hcall.imp (fun ou s5 ⟨z, ph, mp, di, st', os, hI⟩ => ?_) fun _ _ _ q => wp_throw q)
  clear hcall q1 q2 q3 q4 q5
  have sO := hI.S.o; have sL := hI.S.le; have sLo := hI.S.lo; have sT := hI.S.osT; have sOl := hI.S.ol
  have hKz := hI.K; have run := hI.run
  subst hA
  dsimp only at sO sL sLo sT sOl hKz run
  have sO : ou.toNat = e.top := sO
  have sLo : e.top + 16 * (B.dsF.length + 1) ≤ z.top := sLo
  have e8 := e.t8; have el := e.tl
  -- the kinds
  refine wp_popS (wp_seqS (wp_popS ?_))
  have z0 : s5.mem 292057776416 = 0 := (sL.ps _ (by unfold Pst; decide) fun q => by have := q.num; revert this; decide).trans m5
  refine z.flatRun sT (by omega) (by omega) (by omega) (by omega) z0 (en.trans (by rw [sOl])) fun s6 u zu hfl => ?_
  show wp _ _ _ _
  have ezp : e.dec.Le e.dec.top PvZ z := sL.mono (Nat.le_refl _) fun _ q => .inl q
  have eu : e.dec.Le e.dec.top PvZ u := ezp.trans (zu.mono (Nat.le_refl _) fun _ q => .inr q) ezp.top
  have hu := hd.move eu
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hu.ip)) (wp_seqS ?_)
  generalize hiw : (if Level.isEquiv s0 .zero = true then (1 : W) else 0) = iw
  show wp (PM.call (Fd C Nm.prog _ [ou, wn, wnp + wnt, iw]) _ _) _ _ _
  rw [Fd_nest_out_sorts' G.hctx]
  -- the sorts of the fields
  have ud := u.le_dec (k := u.top) (Z := NoW)
  have hud := hu.no ud
  obtain ⟨p', Lp, qb, hnm⟩ := (hud.nc.wx hud.ph hud.ql hud.st hud.al f).qb
  have hus' := zu.top
  have ho := sT.le (zu.trans (ud.mono (Nat.le_refl _) fun _ q => q.elim) zu.top) (Nat.le_refl _) (by omega) (by omega) (by omega)
  have hO := u.dec.outSorts Y qb (iw := iw) (isp := Level.isEquiv s0 .zero) (by rw [← hiw]; cases Level.isEquiv s0 .zero <;> decide) hud.st (hi := (B.nctx ns cv tv s0 f).hiAt 0) ho (by omega) (by omega) (by omega) (by show _ ≤ u.top; omega)
    (by show B.np + (B.nctx ns cv tv s0 f).names.length + 0 < _; rw [hN, hnl]; omega)
  rw [sOl, show nw ((B.nctx ns cv tv s0 f).hiAt 0) = wnp + wnt by rw [enp, ent, nwA, ← hnl, ← hN]; rfl, show nw B.dsF.length = wn from en.symm] at hO
  refine wp_call (hO.imp (fun _ s7 ⟨y, y1, y2, y3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
  have uy : u.Le u.top QsW y := ud.no.trans y1 (Nat.le_refl _)
  have uy' : u.Le u.top PvZ y := uy.mono (Nat.le_refl _) fun _ q => .inl (WkZ.qs q)
  have hx5 : e.dec.Le e.dec.top PvZ y := eu.trans uy' eu.top
  have xy : x.Le x.top PvZ y := (((xa.mono (Nat.le_refl _) fun _ q => q.elim).trans ac xa.top).trans ced (Nat.le_trans xa.top act)).trans hx5 (Nat.le_trans (Nat.le_trans xa.top act) cet)
  have zy : z.Le z.top (fun q => NfZ q ∨ QsW q) y := (zu.mono (Nat.le_refl _) fun _ q => .inl q).trans (uy.mono (Nat.le_refl _) fun _ q => .inr q) zu.top
  refine ⟨y, st', osFlat os, xy, h.move xy, (hKz.weak fun _ q => by first | exact q | exact .inl q).move zy (Nat.le_refl _) fun q hq => ?_, (uy.ps _ (by unfold Pst; decide) (by unfold QsW; decide)).trans hfl, fun m hm => ?_⟩
  · rcases hq with hq | hq
    · refine .inl fun a => ?_
      obtain rfl : q = 292057776416 := hq
      have := a.num; revert this; decide
    · exact .inr (.inl hq)
  obtain ⟨n1, n2⟩ := y3 m hm
  obtain ⟨k1, k2⟩ := run m (zu.p m ((u.le_dec (k := 0) (Z := NoW)).p m n1))
  refine ⟨xa.p m (ac.p m (ced.p m k1)), fun env' ps g1 g2 g3 => ?_⟩
  have hct := k2 env' ps g1 g2 g3
  dsimp only at hct
  rw [List.take_length] at hct
  have hle := (CtsR.len hct).2
  have hsrt : ∀ p ∈ B.dsF.zip os, SrtOk (semOps V G.env m.M s0) env' (B.nctx ns cv tv s0 f) p.1 p.2 := by
    rintro ⟨c, o⟩ hp
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hp
    obtain ⟨hk1, hk2⟩ := List.getElem?_zip_eq_some.1 hk
    have hom := List.mem_of_getElem? hk2
    have hlv := y2 o hom
    rw [hnm] at hlv
    obtain ⟨fvs, B', h1, h2⟩ := n2 o hom
    have e' := hle k c o hk1 hk2
    have hn := ConLeche.Verify.openPisAtFvars_length _ h1
    have r := h2.runQ g1 (nP := (B.nctx ns cv tv s0 f).hiAt 0) fun j hj => (ConLeche.Model.openPisAtFvars_vars _ h1).2 j _ (List.getElem?_eq_getElem hj)
    rw [hn, e'] at r
    exact ⟨hlv, fvs, B', e' ▸ h1, r⟩
  rw [← B.dsF_eq ns cv s0] at hct hsrt hun
  obtain ⟨outs, o1, o2, o3⟩ := posStage_ok hct hsrt
  refine ⟨outs, ?_, by rw [osFlat_eq, o1]⟩
  have o2 : nestRoot (semOps V G.env m.M s0) env' (B.nctx ns cv tv s0 f) (B.hls tv cv) ((B.shc ns cv).withSort s0).memberCtors {} = .ok (outs, st') := o2
  have o3 : checkAbsCtorSortsAll (semOps V G.env m.M s0) env' (B.nctx ns cv tv s0 f) ((B.shc ns cv).withSort s0).memberCtors outs = .ok () := o3
  unfold checkBlockPositivity
  simp only [BlE.nestCtxRun f h.ph.ph.nt0 hop h.nc.ins, uniform_ok hun, o2, o3, bind, Except.bind, pure, Except.pure]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Pvs.move
#print axioms ConPanqueque.Lift.Front.Kx.Pvs.positivity
