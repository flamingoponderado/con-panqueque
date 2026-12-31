import ConPanqueque.Lift.Trial.IsPrf

/-!
# Trial: the rules of conversion, tied to a level

**`lzCtx_of`**: what `cv_lazy` calls, from the contracts of a level.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

variable {σ : Type}

theorem headArgs2_args (fs : State) (v : Nat) : (headArgs2 fs v).2 = argsD fs v := by
  unfold headArgs2 argsD
  cases h : fs.vals[v]? with
  | none => rw [show rowD fs v = .none from by unfold rowD; rw [h]; rfl]
  | some r => rw [NM.L2.rowD_of h]; cases r <;> rfl

theorem unfRow_of_head {fs : State} {v : Nat} (h : unfHead2 fs v ≠ none) : unfRow fs (rowD fs (headArgs2 fs v).1) = true := by
  unfold unfHead2 at h
  cases hr : rowD fs (headArgs2 fs v).1 with
  | const c ls =>
    rw [hr] at h
    by_cases q : (fs.ct c).kind = 2 ∧ (fs.ct c).nlps = (fs.atoms.lvls ls).length
    · unfold unfRow; simp [q.1, q.2]
    · exact absurd (ite_eq_right q) h
  | _ => rw [hr] at h; exact absurd rfl h

/-- `unfold` at a head that unfolds. -/
theorem runs_unfM {ops : AtomOps} {Sx : Nat → Steps} (hSu : ∀ k, (Sx k).unf = unf2) {fs fs' : State} {v : Nat} {o : Option Nat} (hu : unfHead2 fs v ≠ none) (h : Runs (unfR ops Sx v) fs o fs') :
    ∃ r, o = some r ∧ Runs (fun k => unfoldM2 ops (Sx k.1) k.2 v) fs r fs' := by
  have hy := unfRow_of_head hu
  obtain ⟨N, seg, mh, mhl, h⟩ := h
  have key : ∀ i : Nat × Nat, N ≤ i.1 → N ≤ i.2 → ∀ t, ∃ r, o = some r ∧ unfoldM2 ops (Sx i.1) i.2 v fs (mh ++ t) = .ok r fs' seg := fun i h1 h2 t => by
    have q := h i h1 h2 t
    unfold unfR at q
    unfold unfoldM2
    rw [hSu] at q ⊢
    unfold unf2 at q ⊢
    rw [read_bind, hy] at q
    rw [read_bind, hy]
    dsimp only at q ⊢
    generalize memo2 (getRed2 v) (putRed2 v) ((Sx i.1).delta v >>= fun p => applyAll2 ops (Sx i.1) i.2 p.1 p.2) = m at q ⊢
    have q : NM.L2.K.bind m (fun e => (Pure.pure (some e) : K (Option Nat))) fs (mh ++ t) = _ := q
    unfold NM.L2.K.bind at q
    cases hm : m fs (mh ++ t) with
    | ok a s1 g1 =>
      rw [hm] at q
      have q : (NM.L2.Res.ok (some a) s1 (g1 ++ [])) = .ok o fs' seg := q
      cases q
      exact ⟨a, rfl, by rw [List.append_nil]⟩
    | _ => rw [hm] at q; exact nomatch q
  obtain ⟨r, rfl, -⟩ := key (N, N) (Nat.le_refl _) (Nat.le_refl _) []
  refine ⟨r, rfl, N, seg, mh, mhl, fun i h1 h2 t => ?_⟩
  obtain ⟨r', e, q⟩ := key i h1 h2 t
  cases e; exact q

section
variable {slot : Nat → Nat → Nat} {cmp : LvlCmp}

theorem towC_refl (a : Nat) (A : Option Nat) (fs : State) : Runs (fun k => towC slot cmp k a a A) fs true fs :=
  Runs.succ (runs_cv_eq.eq fun i => congrFun (towC_succ slot cmp i.1 i.2 a a A) fs)
theorem towL_refl (a : Nat) (A : Option Nat) (fs : State) : Runs (fun k => towL slot cmp k a a A) fs true fs := towL_arm slot cmp runs_lz_eq
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp} {ι : Type}
  {Tf : ι → List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Tw : ι → W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {N : Nat}

/-- **The tables of the engine**: `Tw i ch` at the grade `ch`, `Tf i e` with the entries `e` open; `i` stands for the pairs under comparison. -/
structure CvTabs (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (cmp : LvlCmp)
    (Tf : ι → List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A) (Tw : ι → W → RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) : Prop where
  cmpOK : cmp.OK
  err1 : ∀ s, X (nm [69, 114, 114]) 1 s
  env : EnvN (lvlSvc hctx hD hX slot S)
  domB : Big.DomB C
  domBl : Blob.DomBl C
  domS : Big.DomS C
  grade : ∀ i, Tf i [] = Tw i 0
  ty : ∀ i, TyIn C (Tw i)
  leq : ∀ i ch c, LeqIn C ((Tw i ch).withLsp c)
  ct : ∀ i ch c, CtIn hctx hD hX slot S Lp Rl ((Tw i ch).withLsp c) nn
  more : ∀ i ch c {g m φ I fs}, ((Tw i ch).withLsp c).J g m φ I fs → CtMore Lp fs.ct
  cfg : ∀ i ch c, CfgIn C ((Tw i ch).withLsp c)
  ar : ∀ i ch c, ArIn (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) ((Tw i ch).withLsp c)
  cls : ∀ i ch c, ClsIn (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn (lvlInst slot) cmp
  pf : ∀ i ch c, PfIn ((Tw i ch).withLsp c)
  pr : ∀ i c, PrIn C ((Tw i 0).withLsp c)
  fy : ∀ i, FyIn C (Tf i)
  lsp : ∀ i e, LspFree (Tf i e)
  sub : ∀ i, SubIn C (Tf i [])
  ch : ∀ i, ChIn C (Tf i [])

theorem CvTabs.cheap (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf Tw nn) (i : ι) {g m φ I fs} (h : (Tw i 0).J g m φ I fs) : ld64 C m 68719477808 = some 0 := ((H.ty i).get h).chp

/-- **What a level calls**, with less fuel. -/
structure CvK (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (cmp : LvlCmp)
    (Tw : ι → W → RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn N : Nat) : Prop where
  r : ∀ i c ch, ch = 0 ∨ ch = 1 → RAt (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) cmp nn N
  io : ∀ i c, IAt (lvlSvc hctx hD hX slot S) ((Tw i 1).withLsp c) cmp nn N
  f : ∀ i, FAt hctx hD hX slot S (Tw i 0) cmp nn N
  cv : ∀ i c, TriAt hctx hD hX slot S ((Tw i 0).withLsp c) nCv (towC slot cmp) nn N
  cu : ∀ i c, BinAt hctx hD hX slot S ((Tw i 0).withLsp c) nCu (towU slot cmp) nn N
  lz : ∀ i c, TriNe hctx hD hX slot S ((Tw i 0).withLsp c) (nm [99, 118, 95, 108, 97, 122, 121]) (towL slot cmp) nn N
  pj : ∀ i c, PjAt hctx hD hX slot S ((Tw i 0).withLsp c) (towPj slot cmp) nn N
  pf : ∀ i c ch, ch = 0 ∨ ch = 1 → PrfB hctx hD hX slot S ((Tw i ch).withLsp c) (fun k => (towOr slot cmp k.1).isProof) nn N

section
variable (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf Tw nn) (K : CvK hctx hD hX slot S cmp Tw nn N)
include H K

/-- **`conv`**: `cv` at the full grade and without a budget, whatever the caller's. -/
theorem CvK.convB (i : ι) {c : Lsp} {ch : W} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [99, 111, 110, 118]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => towC slot cmp i u v none) fs r fs' ∧ x = bw r) s') X s := by
  have hTy := (H.ty i).withLsp (c := c)
  unfold Fd; rw [Nm.F_conv hctx]
  show wp (Nm.l_conv C _ _) _ _ _
  dsimp only [Nm.l_conv, Nm.s_conv]
  obtain ⟨g1, g2⟩ := h.grade H.env hTy 0
  obtain ⟨k1, k2⟩ := g2.pre.fuelW H.env (a := 68719479328) (by decide) (by decide) 18446744073709551615
  refine wp_ev (a := ch) (by exact h.chp hTy) (wp_ev (a := s.mem 68719479328) (by exact EPre.fuelRd H.env (a := 68719479328) (by decide) (by decide) s.mem) ?_)
  generalize s.mem 68719479328 = f
  refine wp_upd (m := upd1 s.mem GCHP 0) (by exact g1) (wp_upd (by exact k1)
    (wp_retS (wp_callC (N := N) (by exact hN) (fun hl => K.cv i c _ _ _ _ _ u v none hl k2.pre.dec hu hv fun _ e => nomatch e) ?_)))
  rintro _ s1 _ ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
  obtain ⟨g3, g4⟩ := st1.pre.grade H.env hTy ch
  obtain ⟨k3, k4⟩ := g4.pre.fuelW H.env (a := 68719479328) (by decide) (by decide) f
  exact wp_upd (m := upd1 s1.mem GCHP ch) (by exact g3) (wp_upd (by exact k3) (wp_pure ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, ((g2.trans' (k2.trans st1)).trans' g4).trans k4⟩))

theorem CvK.cvA (i : ι) : CvAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (Tw i 0) (towCv slot cmp) nn N := fun _c _ty _b _s _I _fs _u _v hl h hu hv =>
  (K.convB H i (ch := 0) (Nat.le_of_lt hl) h hu hv).imp (fun _ _ q => ERes.imp q fun _ _ _ ⟨a1, a2⟩ => ⟨towC_cv slot cmp a1, a2⟩) fun _ _ _ e => e

theorem CvK.chk (i : ι) : ChkCtx hctx hD hX slot S (Tw i 0) nn (towCv slot cmp) (fun k => dropN2 (towF slot cmp k)) (towCk slot cmp) N where
  ops := lvlOps_ok slot
  env := H.env
  ev _wr _cells _ty N := eval_lvl hctx hD hX slot S N
  ckv := towCk_val slot cmp
  cv := K.cvA H i
  inf := (K.f i).1.inF
  cl := (K.f i).2.2

/-- The cheap type of a value, from any grade. -/
theorem CvK.iop (i : ι) (c : Lsp) (ch : W) (h01 : ch = 0 ∨ ch = 1) : IoPAt (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) (towIv slot cmp) nn N := fun _ _ _ _ _ _ hl h hv =>
  infer_val_p_wp (Tf := fun ch => (Tw i ch).withLsp c) H.env (H.ty i).withLsp h01 (K.io i c).1 (Nat.le_of_lt hl) h hv

theorem CvK.wf (i : ι) (c : Lsp) (ch : W) (h01 : ch = 0 ∨ ch = 1) {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {v : Nat} (hl : s.clock < N)
    (h : EPre (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s I fs) (hv : VOK fs v) :
    wp (Nm.l_whnf_core_full C (I.V v)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs (fun r fs' I' => Runs (fun k => towWc slot cmp false k v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s :=
  whnf_core_full_wp (Sb := towSb (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) hctx (lvlOps_ok slot) H.env (fun _wr _cells _ty N => eval_lvl hctx hD hX slot S N) (fun _ => rfl)
    (proj_wp (H.ct i ch c).rd (projLitAt_of H.env (H.cfg i ch c) H.domB H.domBl H.domS (H.ct i ch c).rd fun _ _ _ _ => rfl)) (K.r i c ch h01).1 (K.r i c ch h01).2 (Nat.le_of_lt hl) h hv

theorem CvK.apc (i : ι) (c : Lsp) : ApCtx hctx hD hX slot S ((Tw i 0).withLsp c) nn (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) (towC slot cmp) (towWh slot cmp) N where
  ops := lvlOps_ok slot
  env := H.env
  ev _wr _cells _ty N := eval_lvl hctx hD hX slot S N
  cv := K.cv i c
  wn := (K.r i c 0 (.inl rfl)).2
  wh _ _ := rfl
  refl a fs := towC_refl a none fs

set_option maxHeartbeats 2000000 in
/-- **What `cv_lazy` calls**, at a level. -/
theorem lzCtx_of (i : ι) (c : Lsp) : LzCtx hctx hD hX slot S Lp Rl ((Tw i 0).withLsp c) cmp (towM slot cmp) nn N where
  env := H.env
  cmpOK := H.cmpOK
  leq := H.leq i 0 c
  cfg := H.cfg i 0 c
  domB := H.domB
  domS := H.domS
  mj := (H.ct i 0 c).mj
  ct := H.ct i 0 c
  more := H.more i 0 c
  cv := K.cv i c
  cu := K.cu i c
  lam ty b s I fs u v A hl h hu hv hA := lam_rule_wp (lvlOps_ok slot) H.env (fun wr cells ty N => eval_lvl hctx hD hX slot S N) (K.cv i c) (K.cu i c) (K.r i c 0 (.inl rfl)).1 (K.r i c 0 (.inl rfl)).2 (Nat.le_of_lt hl) h hu hv hA
  pi ty b s I fs u v hl h hu hv k1 k2 := by
    obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
    obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
    rw [NM.L2.rowD_of hru] at k1; rw [NM.L2.rowD_of hrv] at k2
    obtain ⟨n1, f1, rfl⟩ := row_pi_of_kind k1
    obtain ⟨n2, f2, rfl⟩ := row_pi_of_kind k2
    exact cv_pi_wp (lvlOps_ok slot) H.env (fun wr cells ty N => eval_lvl hctx hD hX slot S N) (K.cv i c) (Nat.le_of_lt hl) h hu hv hru hrv
  wh ty b s I fs v hl h hv := by rw [Fd_whnf hctx]; exact (K.r i c 0 (.inl rfl)).2 ty b s I fs v hl h hv
  whv fs v hk := runs_wn_val (by rw [hk]; rfl)
  wc ty b s I fs v hl h hv := by rw [Fd_whnf_core hctx]; exact (K.r i c 0 (.inl rfl)).1 ty b s I fs v hl h hv
  wf ty b s I fs v hl h hv := by rw [Fd_whnf_core_full hctx]; exact K.wf H i c 0 (.inl rfl) hl h hv
  lit ty b s I fs v hl h hv := by
    rw [Fd_reduce_nat hctx]
    exact litAtV_of H.env (H.cfg i 0 c) H.domB H.domBl H.domS (H.ct i 0 c).mj (H.ct i 0 c).rd (fun _ _ _ => rfl) (K.r i c 0 (.inl rfl)).2 ty b s I fs v hl h hv
  unf ty b s I fs v hl h hv hu := by
    rw [Fd_unfold hctx]
    refine (unfold_wp (Sx := towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) hctx (lvlOps_ok slot) (lvlInst_ok slot) H.env (fun wr cells ty N => eval_lvl hctx hD hX slot S N) (fun _ => rfl) (fun _ => rfl) (H.ct i 0 c).rd (H.ct i 0 c).def
      (instAt_lvl hctx hD hX H.err1 slot S _) (K.r i c 0 (.inl rfl)).1 (Nat.le_of_lt hl) h hv).imp ?_ fun _ _ _ e => e
    rintro _ s' ⟨o, fs', I', ty', ⟨a1, a2, rfl⟩, st⟩
    obtain ⟨r, rfl, a3⟩ := runs_unfM (fun _ => rfl) hu a1
    exact ⟨r, fs', I', ty', ⟨a3, a2 r rfl, rfl⟩, st⟩
  app ty b s I fs u v hl h hu hv := app_rule_wp (K.pj i c) (H.ct i 0 c) (K.apc H i c) (H.cheap i) (K.f i).2.1 (K.iop H i c 0 (.inl rfl)) (lvsEqAt_of H.err1 H.env (H.leq i 0 c) H.cmpOK) (Nat.le_of_lt hl) h hu hv
  apn fs u v h := runs_app_no h (headArgs2_args fs u) (headArgs2_args fs v)
  one ty b s I fs v u hl h hv hu := by
    unfold Fd; rw [Nm.F_one_sided hctx]
    exact one_sided_wp (Wf := fun a k => towWc slot cmp false k a) H.env (H.cfg i 0 c) H.domB H.domBl H.domS (H.ct i 0 c).rd (H.ct i 0 c).mj (fun ty b s I fs v hl h hv => K.wf H i c 0 (.inl rfl) hl h hv) ty b s I fs v u (Nat.le_of_lt hl) h hv hu
  hd ty b s I fs u v hl h hu hv := head_ok_wp (lvsEqAt_of H.err1 H.env (H.leq i 0 c) H.cmpOK) (K.pj i c) (Nat.le_of_lt hl) h hu hv
  seta ty b s I fs u v hl h hu hv := seta_rule_wp H.env (H.ct i 0 c) (H.more i 0 c) (lvsEqAt_of H.err1 H.env (H.leq i 0 c) H.cmpOK) (K.cv i c) (K.r i c 0 (.inl rfl)).2 (K.iop H i c 0 (.inl rfl)) (Nat.le_of_lt hl) h hu hv
  unit ty b s I fs u v A hl h hu hv hA := unit_rule_wp (K.chk H i) (H.ty i) (H.cheap i) (K.f i).2.1 (K.io i c).1
    (unit_like_wp (Wh := towWh slot cmp) ⟨H.err1, H.env, fun wr cells ty N => eval_lvl hctx hD hX slot S N, H.ct i 0 c, H.cheap i, (K.f i).2.1, lvZAt_of H.env (H.leq i 0 c) H.cmpOK, (K.r i c 0 (.inl rfl)).2, fun _ _ => rfl, gug_of ((H.ty i).withLsp), gup_of H.env ((H.ty i).withLsp)⟩ 64 (by decide))
    (Nat.le_of_lt hl) h hu hv hA
  prj ty b s I fs sn j v h hv hs hj := proj_wp (Sb := towSb (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) (H.ct i 0 c).rd (projLitAt_of H.env (H.cfg i 0 c) H.domB H.domBl H.domS (H.ct i 0 c).rd fun _ _ _ _ => rfl) ty b s I fs sn j v h hv hs hj
  at_ fs u v r fs' h := towAt_arm slot cmp h
  fi fs u v A r fs' h := towFi_arm slot cmp h
  lz fs u v A r fs' h := towL_arm slot cmp h

/-- **`cv_lazy`**, with more fuel. -/
theorem lz_succ (i : ι) (c : Lsp) : TriNe hctx hD hX slot S ((Tw i 0).withLsp c) (nm [99, 118, 95, 108, 97, 122, 121]) (towL slot cmp) nn (N + 1) := fun _ty _b _s _I _fs _u _v _A hl h hu hv hA hne =>
  cv_lazy_wp (lzCtx_of H K i c) (Nat.le_of_lt_succ hl) h hu hv hA hne

/-- **`cv_proj`**, with more fuel. -/
theorem pj_succ (i : ι) (c : Lsp) : PjAt hctx hD hX slot S ((Tw i 0).withLsp c) (towPj slot cmp) nn (N + 1) := fun ty b s I fs sn j u v hl h hs hj hu hv =>
  (cv_proj_wp (lzCtx_of H K i c) ty b s I fs sn j u v hl h hs hj hu hv).imp
    (fun _ _ q => ERes.imp q fun _ _ _ a => ⟨Runs.succ (a.1.eq fun k => congrFun (towPj_succ slot cmp k.1 k.2 sn j u v) fs), a.2⟩) fun _ _ _ e => e

/-- **`conv_u`**, with more fuel. -/
theorem cu_succ (i : ι) (c : Lsp) : BinAt hctx hD hX slot S ((Tw i 0).withLsp c) nCu (towU slot cmp) nn (N + 1) := fun _ty _b _s _I fs u v hl h hu hv =>
  (conv_u_wp (K.chk H i) (H.cheap i) (K.f i).2.1 (K.cv i c) (K.cu i c) (Nat.le_of_lt_succ hl) h hu hv).imp
    (fun _ _ q => ERes.imp q fun _ _ _ a => ⟨Runs.succ (a.1.eq fun k => congrFun (towU_succ slot cmp k.1 k.2 u v) fs), a.2⟩) fun _ _ _ e => e

end

/-! ### Less fuel -/

section
variable {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {M : Nat}
theorem RAt.mono (h : RAt (lvlSvc hctx hD hX slot S) T cmp nn M) (hN : N ≤ M) : RAt (lvlSvc hctx hD hX slot S) T cmp nn N :=
  ⟨fun ty b s I fs v hl => h.1 ty b s I fs v (Nat.lt_of_lt_of_le hl hN), fun ty b s I fs v hl => h.2 ty b s I fs v (Nat.lt_of_lt_of_le hl hN)⟩
end

section
variable (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf Tw nn) (K : CvK hctx hD hX slot S cmp Tw nn N)
include H K

/-- **The full grade**, with more fuel. -/
theorem f_succ (i : ι) : FAt hctx hD hX slot S (Tw i 0) cmp nn (N + 1) := by
  have hg := H.grade i
  have e : ∀ {P : RestSvc σ (lvlSvc hctx hD hX slot S).A → Prop}, P (Tw i 0) → P (Tf i []) := fun h => hg ▸ h
  have q := full_tower (Tf := Tf i) (Th := Tw i) (M := N + 1) H.cmpOK H.err1 H.env hg (H.ty i) (fun c => e (P := fun T => LeqIn C (T.withLsp c)) (H.leq i 0 c)) (fun c => e (P := fun T => CtIn hctx hD hX slot S Lp Rl (T.withLsp c) nn) (H.ct i 0 c))
    (fun c => e (P := fun T => CfgIn C (T.withLsp c)) (H.cfg i 0 c)) (H.sub i) (H.lsp i) (H.fy i) (H.ch i) (fun N' hN' => ?_) (N + 1) (Nat.le_refl _)
  · rwa [hg] at q
  have hN' := Nat.le_of_lt_succ hN'
  refine ⟨fun c => e (P := fun T => WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N') ((K.r i c 0 (.inl rfl)).mono hN').2,
    fun c => e (P := fun T => IoPAt (lvlSvc hctx hD hX slot S) (T.withLsp c) (towIo (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N') fun ty b s I fs v hl => K.iop H i c 0 (.inl rfl) ty b s I fs v (Nat.lt_of_lt_of_le hl hN'),
    e (P := fun T => CvAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T (towCv slot cmp) nn N') fun c ty b s I fs u v hl => K.cvA H i c ty b s I fs u v (Nat.lt_of_lt_of_le hl hN')⟩
end

/-- **`cv`**, with more fuel. -/
theorem cv_succ {Tb : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Tf : List (Nat × Nat) → List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A}
    (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf (fun l ch => (Tb ch).withSip l) nn) (hF : SipFree (Tb 0)) (hG : ∀ {g m φ I fs}, (Tb 0).J g m φ I fs → ld64 C m 68719477808 = some 0)
    (K : CvK hctx hD hX slot S cmp (fun l ch => (Tb ch).withSip l) nn N) (l : List (Nat × Nat)) (c : Lsp) :
    TriAt hctx hD hX slot S (((Tb 0).withSip l).withLsp c) nCv (towC slot cmp) nn (N + 1) := by
  have hSm := same_ne (Tb := Tb 0) (Pf := fun k => (towOr slot cmp k.1).isProof) ⟨H.env, hF, hG, fun l => (K.f l).2.1, fun l c => K.pf l c 0 (.inl rfl), K.cu⟩ l c
  have hCm : TriNe hctx hD hX slot S (((Tb 0).withSip l).withLsp c) (nm [99, 118, 95, 109, 97, 105, 110]) (fun k u v A => cvMain2 (same2 (fun w => dropP2 (towP slot cmp k) w) (towOr slot cmp k.1).isProof (towU slot cmp k))
      (towOr slot cmp k.1).isProof (whnfCore2 (lvlOps slot) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp k.1) k.2 true) (towL slot cmp k) u v A) nn N := fun ty b s I fs u v A hl h hu hv hA hne =>
    cv_main_wp H.env hSm (K.pf l c 0 (.inl rfl)) (K.r l c 0 (.inl rfl)).1 (K.lz l c) (fun fs v A => towL_refl v A fs) (Nat.le_of_lt hl) h hu hv hA hne
  exact fun ty b s I fs u v A hl h hu hv hA => (cv_wp H.env (H.pr l c) hCm (Nat.le_of_lt_succ hl) h hu hv hA).imp
    (fun _ _ q => ERes.imp q fun _ _ _ a => ⟨Runs.succ (a.1.eq fun k => congrFun (towC_succ slot cmp k.1 k.2 u v A) fs), a.2⟩) fun _ _ _ e => e
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lz_succ
#print axioms ConPanqueque.Lift.Stores.cu_succ
#print axioms ConPanqueque.Lift.Stores.cv_succ
#print axioms ConPanqueque.Lift.Stores.f_succ
