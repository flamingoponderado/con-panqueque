import ConPanqueque.Lift.Trial.BkMp

/-!
# Trial: the type formers of the block

**`Kx.Phw.cmpDn`**: domains against the types of the variables, from the last to the first.  **`Kx.Phw.inds`**:
`ind_block_inds` = `checkBlockInds` over the true answers; the telescope of the queries has the formers.
**`BlE.stgI`**: the environment with the formers has that telescope.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx CvS CvQ Asked Stg QHasT semOps)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The formers as constants of the telescope. -/
def BlE.tes (B : BlE) : List QE := B.tys.map fun t => ⟨t.nm, t.ty, B.lps.map .param⟩

/-- The type of the former `i` at its telescope. -/
def cvZ (cv : List Expr) (i : Nat) : Expr := cv.getD i (.sort .zero)

/-- **The shape of the block** with the formers at their telescopes. -/
def BlE.shc (B : BlE) (ns : List Nat) (cv : List Expr) : BlockShape := { B.shp ns with members := (List.range B.tys.length).map fun i => B.mbr ns i (cvZ cv i) }

theorem BlE.decls (B : BlE) (ns : List Nat) (cv : List Expr) : (B.shc ns cv).members.map (·.declared) = B.tys.map (·.cv) := by
  refine List.ext_getElem (by simp [BlE.shc]) fun i h1 h2 => ?_
  have hi : i < B.tys.length := by simpa using h2
  simp only [BlE.shc, List.getElem_map, List.getElem_range]
  show B.tv i = _
  unfold BlE.tv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem BlE.tv_at {B : BlE} {i : Nat} (hi : i < B.tys.length) : B.tv i = B.tys[i].cv := by
  unfold BlE.tv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **An environment that has the constants of the telescope.** -/
theorem stg_of {es : List QE} {env env' : Env} {ps : List Name} (h : ∀ e ∈ es, ∃ ci : ConstantInfo, env'.find? e.nm = some ci ∧ e.ls = ci.toConstantVal.levelParams.map .param ∧ ci.toConstantVal.type = e.ty) (hl : ∀ e ∈ es, e.ls = ps.map .param)
    (ho : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) : Stg (qC es) (qT es) env env' ps := by
  have lv : ∀ {j} (hj : j < es.length), (qC es).lv j = es[j].ls := fun {j} hj => by
    show (es.map (·.ls)).getD j [] = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have ty : ∀ {j} (hj : j < es.length), qT es j = es[j].ty := fun {j} hj => by
    unfold qT; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  refine ⟨⟨fun q => (qC_pos q).1, fun q q' => ?_, fun {c j} q => ?_⟩, ho, fun {c j} q => ?_⟩
  · obtain ⟨_, e1⟩ := qC_pos q; obtain ⟨_, e2⟩ := qC_pos q'; exact e1.symm.trans e2
  · obtain ⟨hj, rfl⟩ := qC_pos q
    obtain ⟨ci, c1, c2, c3⟩ := h _ (List.getElem_mem hj)
    exact ⟨ci, c1, (lv hj).trans c2, c3.trans (ty hj).symm⟩
  · obtain ⟨hj, -⟩ := qC_pos q
    exact (lv hj).trans (hl _ (List.getElem_mem hj))

/-- **The environment with the formers has them.** -/
theorem BlE.stgI {B : BlE} (he : ∀ t ∈ B.tys, t.lps = B.lps) (hnd : B.names.Nodup) {env : Env} (hf : ∀ i, i < B.tys.length → env.find? (B.tv i).name = none) (p : BlockShape) (r : Bool) :
    Stg (qC B.tes) (qT B.tes) env (consBlockInds p r (B.tys.map (·.cv)) 0 env) B.lps := by
  have hf' : ∀ cv ∈ B.tys.map (·.cv), env.find? cv.name = none := fun cv hc => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    rw [← BlE.tv_at hi]; exact hf i hi
  obtain ⟨h1, h2⟩ := NM.Blk.inds_env p r (B.tys.map (·.cv)) env (by rw [List.map_map]; exact hnd) hf'
  refine stg_of (fun e hm => ?_) (fun e hm => ?_) fun n hn => ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
    obtain ⟨ci, c1, c2⟩ := h1 t.cv (List.mem_map_of_mem ht)
    exact ⟨ci, c1, by rw [c2]; show _ = t.lps.map _; rw [he t ht], by rw [c2]; rfl⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm; rfl
  · obtain ⟨ci, hc⟩ := Option.isSome_iff_exists.1 hn
    rw [h2 n ci hc]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

/-- **What the comparisons of domains `ds` with the variables `tv` say.** -/
def CmpD (env : Env) (M : Name → List Nat → V) (es : List QE) (ds tv : List Expr) (k : Nat) : Prop :=
  ∀ j (h1 : j < ds.length) (h2 : j < tv.length), k ≤ j → ds[j] = tv[j].fvarTypeD ∨ ∃ cx d us, Asked env M (qC es) (qT es) cx d 1 us ds[j] tv[j].fvarTypeD

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **Domains against the types of the variables**, from the last to the first. -/
theorem Kx.Phw.cmpDn {x : Kx V G g0 s} (h : x.Phw pl B ns F cv p cap es b) (hq : QlK s.mem) (Y : Gy G) {L : List W} {i k n : Nat} {code doms p0 : W} (hi : ∀ j : W, (j :: L).getD i 0 = doms) (hk : ∀ j : W, (j :: L).getD k 0 = p0) (hn : n < 2 ^ 32)
    {ds tv : List Expr} (hd : x.Ts doms ds) (hdl : ds.length = n) (ht : x.Ts p0 tv) (htl : tv.length = n) (hv : ∀ t ∈ tv, ∃ i T, t = .fvar i T) :
    wp (PM.while (fun x1 _ => some (x1.getD 0 0)) (fun x : List W => PM.ev (fun s => ld32 C s.mem (x.getD i 0 + (x.set 0 (x.getD 0 0 - 1)).getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (x.getD k 0 + (x.set 0 (x.getD 0 0 - 1)).getD 0 0 <<< (2 : Nat))) fun y_1 =>
        PM.ev (fun s => ld32 C s.mem (y_1 <<< (4 : Nat) + 4)) fun y_2 => (Fd C Nm.prog (nm [113, 95, 101, 113]) [y, y_2]).call (fun w => if w = 0 then PM.throw (nm [69, 114, 114]) code else PM.pure (SR.norm (x.set 0 (x.getD 0 0 - 1)))) PM.throw) (nw n :: L))
      (fun r s' => r = .norm (0 :: L) ∧ ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ y.Phw pl B ns F cv p cap es b ∧ QlK s'.mem ∧ ∀ m, y.P m → x.P m ∧ CmpD G.env m.M es ds tv 0) X s := by
  refine wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (j : Nat), vs = nw j :: L ∧ j ≤ n ∧ x.Le x.top QsW y ∧ y.Phw pl B ns F cv p cap es b ∧ QlK s2.mem ∧ ∀ m, y.P m → x.P m ∧ CmpD G.env m.M es ds tv j) ?_
    ⟨x, n, rfl, Nat.le_refl _, .refl _, h, hq, fun m hm => ⟨hm, fun j h1 _ h3 => by omega⟩⟩
  rintro vs s2 ⟨y, j, rfl, hj, y1, y2, y3, y4⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · obtain rfl : j = 0 := (nwZ (by omega)).1 z
    exact ⟨rfl, y, y1, y2, y3, y4⟩
  have hj0 : j ≠ 0 := fun q => z (by rw [q]; rfl)
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
  have xd : x.Le x.top QsW y.dec.dec := y1.trans yd.no y1.top
  have e0 : ((nw (j + 1) :: L).set 0 ((nw (j + 1) :: L).getD 0 0 - 1)) = nw j :: L := by
    show (nw (j + 1) - 1) :: L = _
    rw [show nw (j + 1) - 1 = nw (j + 1 - 1) from nw_subI (i := j + 1) (j := 1) (by omega) (by omega)]; rfl
  have hjd : j < ds.length := by omega
  have hjt : j < tv.length := by omega
  obtain ⟨w1, a1, a2⟩ := (xd.ts hd (Nat.le_refl _)).ld hjd
  obtain ⟨w2, b1, b2⟩ := (xd.ts ht (Nat.le_refl _)).ld hjt
  obtain ⟨vi, T, e⟩ := hv _ (List.getElem_mem hjt)
  rw [e] at b2
  obtain ⟨w3, c1, -, c2⟩ := b2.fv
  show wp (PM.ev _ _) _ _ _
  rw [e0, hi, hk]
  refine wp_ev a1 (wp_ev b1 (wp_ev c1 ?_))
  refine wp_call (((y2.no yd).eq (s := s2.dec.dec) y3 Y a2 c2).imp (fun r s3 ⟨u, u1, u2, u3, u4⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => wp_pure ?_
  refine ⟨u, j, rfl, by omega, xd.trans u1 xd.top, u2, u3, fun m hm => ?_⟩
  obtain ⟨m1, m2⟩ := u4 m hm
  obtain ⟨m3, m4⟩ := y4 m m1
  refine ⟨m3, fun t h1 h2 h3 => ?_⟩
  by_cases q : t = j
  · subst q
    rw [show tv[t].fvarTypeD = T by rw [e]; rfl]; exact m2 r0
  · exact m4 t h1 h2 (by omega)

/-- The words of the stage. -/
def IsZ (q : W) : Prop := CsZ q ∨ SrZ q ∨ PuZ q

theorem SrZ.phw {q : W} (h : SrZ q) : ¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q := by
  refine ⟨?_, fun a => ?_, h.ntb.1, ?_⟩
  · unfold SrZ at h; rcases h with rfl | rfl <;> (unfold PhC TbC LpZ ElZ TlC; decide)
  · have := ownIm a; unfold SrZ at h; rcases h with rfl | rfl <;> revert this <;> decide
  · unfold SrZ at h; rcases h with rfl | rfl <;> (unfold MpC MpA; decide)

theorem qHas_nil (env : Env) : QHasT (qC []) (qT []) env := ⟨fun {c j} q => absurd q (by simp [qC, QCtx.pos]), fun {c c' j} q => absurd q (by simp [qC, QCtx.pos]), fun {c j} q => absurd q (by simp [qC, QCtx.pos])⟩

/-- **The comparisons as `checkBlockDomsAt`.** -/
theorem CmpD.run {env env' : Env} {M : Name → List Nat → V} {ds tv : List Expr} {n : Nat} (h : CmpD env M es ds tv 0) (hq : QHasT (qC es) (qT es) env') (h1 : ds.length = n) (h2 : tv.length = n) (u : Level) :
    checkBlockDomsAt (semOps V env M u) env' 0 ds (tv.map Expr.fvarTypeD) n = .ok () := by
  refine NM.Blk.domsAt_ok fun j hj => ⟨ds[j], tv[j].fvarTypeD, List.getElem?_eq_getElem _, ?_, NM.Blk.eqOk (h j (by omega) (by omega) (Nat.zero_le _)) hq u _⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl

theorem CsZ.n368 {q : W} (h : CsZ q) : ¬ PhC q ∧ ¬ ImW q ∧ ¬ MpA q := ⟨h.ph.1, h.ph.2.1, h.mpa⟩

theorem QlK.no {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (h : QlK s.mem) (hl : x.Le k Z y) (hZ : ∀ q, Z q → q ≠ 292057776672 ∧ q ≠ 292057776680 ∧ ¬ LpZ q) : QlK s'.mem := by
  have c : ∀ q, Pst q → (q = 292057776672 ∨ q = 292057776680 ∨ LpZ q) → s'.mem q = s.mem q := fun q hq h' => hl.ps q hq fun z => by
    obtain ⟨a, b, c⟩ := hZ q z
    rcases h' with h' | h' | h'
    · exact a h'
    · exact b h'
    · exact c h'
  exact ⟨(c _ (by unfold Pst; decide) (.inl rfl)).trans (h.1.trans (c _ (by unfold Pst; decide) (.inr (.inr (.inr (.inr (.inl rfl)))))).symm),
    (c _ (by unfold Pst; decide) (.inr (.inl rfl))).trans (h.2.trans (c _ (by unfold Pst; decide) (.inr (.inr (.inr (.inr (.inr rfl)))))).symm)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_block_inds`.** -/
theorem Kx.Phw.inds {x : Kx V G g0 s} (h : x.Phw pl B ns F cv p cap [] b) (Y : Gy G) (hcap : B.tys.length ≤ cap) (hnd : B.names.Nodup) :
    wp (Nm.l_ind_block_inds C) (fun _ s' => ∃ (y : Kx V G g0 s') (F' : Name → Nat → W) (s0 : Level), x.Lw b IsZ NoW y ∧ y.Phw pl B ns F' cv p cap B.tes b ∧ QlK s'.mem ∧ (∀ n t, t ≠ 8 → F' n t = F n t) ∧ y.Lv (s'.mem 292057776224) s0 ∧
      (s'.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0) ∧ (∀ i, i < B.tys.length → G.env.find? (B.tv i).name = none) ∧
      ∀ m, y.P m → x.P m ∧ (∀ env' : Env, (∀ n, (G.env.find? n).isSome = true → (env'.find? n).isSome = true) → ∀ i, i < B.tys.length → (cvZ cv i).constsResolve env' = true) ∧
        ∀ u r, checkBlockInds (semOps V G.env m.M u) G.env (B.shc ns cv) r = .ok (consBlockInds ((B.shc ns cv).withSort s0) r (B.tys.map (·.cv)) 0 G.env, (B.shc ns cv).withSort s0)) X s := by
  have hnt := h.ph.tab.ntl
  have hnt0 := h.ph.nt0
  have hnp := h.ph.tab.npl
  have hcl := h.ph.cvl
  have b8 := h.mp.b8
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have cvE : ∀ {i} (hi : i < B.tys.length), cv[i]'(hcl ▸ hi) = cvZ cv i := fun {i} hi => getDE _
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_block_inds, Nm.s_ind_block_inds]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.tab.nt)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.tab.np)) (wp_retS ?_))
  refine wp_call ((x.dec.room (n := B.tys.length) (by omega)).imp (fun w s1 ⟨y, y1, y2, y3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have y2 : w.toNat = x.top := y2
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  have xt8 := x.t8
  have hbw : b ≤ w.toNat := by rw [y2]; exact h.mp.bt
  -- every former: header check, telescope, sort
  refine wp_count (a := 0) (b := 3) (n := B.tys.length) (by omega) (fun i vs s2 => i ≤ B.tys.length ∧ ∃ (z : Kx V G g0 s2) (us : List Level), vs = [nw i, w, nw B.np, nw B.tys.length] ∧ x.Le x.top CsZ z ∧ z.Phw pl B ns F cv p cap [] b ∧ us.length = i ∧ z.La w B.tys.length us ∧ (0 < i → QlK s2.mem) ∧
      (∀ j, j < i → CvS G.env (B.tv j).name B.lps (cvZ cv j)) ∧ (∀ j (hj : j < us.length), ∃ ds, (cvZ cv j).stripPis (B.np + ns.getD j 0) = some (ds, .sort us[j])) ∧
      ∀ m, z.P m → x.P m ∧ ∀ j, j < i → CvQ G.env m.M (qC []) (qT []) B.lps (cvZ cv j) ∧ ∀ u, checkConstantVal (semOps V G.env m.M u) G.env { B.tv j with type := cvZ cv j } = .ok ())
    (fun i vs s2 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0)
    ⟨Nat.zero_le _, y, [], rfl, xy.no, h.no xy, rfl, ⟨y3, Nat.zero_le _, fun _ q => absurd q (Nat.not_lt_zero _)⟩, fun q => absurd q (Nat.lt_irrefl _), fun _ q => absurd q (Nat.not_lt_zero _), fun _ q => absurd q (Nat.not_lt_zero _),
      fun m hm => ⟨xy.p m hm, fun _ q => absurd q (Nat.not_lt_zero _)⟩⟩
  · rintro i vs s2 hi ⟨-, z, us, rfl, z1, z2, z3, z4, z5, z6, z7, z8⟩
    have zd : z.Le z.top NoW z.dec.dec := z.le_dec.trans z.dec.le_dec (Nat.le_refl _)
    have hz := z2.no zd
    obtain ⟨c, c1, c2, -⟩ := (hz.ph.tab.ty i hi).nm
    obtain ⟨ty, t1, t2⟩ := hz.ph.cv i (hcl ▸ hi)
    rw [cvE hi] at t2
    have hcn := hz.ph.nb.ty i hi c c1
    have etv := BlE.tv_at hi
    refine wp_ev c1 (wp_ev t1 (wp_ev (dm _ _ (by decide)) (wp_ev (dm _ _ (by decide)) (wp_seqS ?_))))
    refine wp_call ((hz.const Y c2 hcn t2).imp (fun _ s3 ⟨a, a1, a2, a3, a4, a5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have za : z.Le z.top CsZ a := zd.no.trans a1 (Nat.le_refl _)
    show wp _ _ _ _
    refine wp_ev (a2.ph.ix i hi) ?_
    obtain ⟨ty', t3, t4⟩ := a2.ph.cv i (hcl ▸ hi)
    rw [cvE hi] at t4
    refine wp_ev t3 ?_
    have hil := a2.ph.il i hi
    show wp (PM.call (Nm.l_xo_strip C 6 (nw B.np + nw (ns.getD i 0)) ty' 0) _ _) _ _ _
    rw [nwA]
    refine wp_call ((a.dec.strip bdrPi (n := B.np + ns.getD i 0) (by omega) ((a.le_dec (k := 0) (Z := NoW)).den t4) (.inl rfl) (k := a.top) (.inl rfl)).imp (fun r s4 ⟨d, d1, d2, d3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => ?_) fun _ _ _ q => wp_throw q)
    obtain ⟨-, ds, bd, f1, -, f2, -⟩ := d3.resolve_left fun q => r0 q.1
    obtain ⟨tg, l, l1, l2, l3⟩ := d.vSort f2
    refine wp_ev l1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_ev l2 ?_)
    obtain ⟨-, u, rfl, l4⟩ := l3.resolve_right fun q' => q q'.1
    have ad : a.Le a.top NoW d := a.le_dec.trans d1 (Nat.le_refl _)
    have zd' : z.Le z.top CsZ d := za.trans ad.no za.top
    have hla : d.La w B.tys.length us := ((zd'.lt fun q hq => hq.ph.2.2).lw (S := NoW) (b := b) (Nat.le_refl _)).la b8 z4 hbw
    have hd := a2.no ad
    have hqd : QlK s4.mem := a3.no ad fun _ q => q.elim
    subst z3
    obtain ⟨m', g1, e, g2, g3, g4⟩ := hla.put hi l4 (k := x.top) (by omega) (Z := NoW)
    refine wp_upd g1 (wp_pure ?_)
    have xe : x.Le x.top CsZ e := (z1.trans zd' z1.top).trans g2.no (Nat.le_refl _)
    refine ⟨hi, e, us ++ [u], ?_, xe, h.move (S := fun _ => False) (xe.lt fun q hq => hq.ph.2.2) (fun q hq => hq.n368) (fun _ q => q.elim) fun q => absurd rfl q, by rw [List.length_append]; rfl, g4, fun _ => hqd.no g2 fun _ q => q.elim, fun j hj => ?_, fun j hj => ?_, fun m hm => ?_⟩
    · show [nw us.length + 1, _, _, _] = _; rw [e1]
    · by_cases q : j = us.length
      · subst q; rw [etv]; exact a4
      · exact z6 j (by omega)
    · rw [List.length_append] at hj
      have hj : j < us.length + 1 := hj
      by_cases q : j = us.length
      · subst q
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact ⟨ds, f1⟩
      · have hj : j < us.length := by omega
        rw [List.getElem_append_left hj]; exact z7 j hj
    · obtain ⟨p1, p2⟩ := a5 m (ad.p m (g2.p m hm))
      obtain ⟨p3, p4⟩ := z8 m (zd.p m p1)
      refine ⟨p3, fun j hj => ?_⟩
      by_cases q : j = us.length
      · subst q
        refine ⟨p2, fun v => ?_⟩
        have hck := (p2.check a4 a4.fresh ⟨qHas_nil G.env, fun _ q => q, fun {c j} q => absurd q (by simp [qC, QCtx.pos])⟩ v).1
        show checkConstantVal _ _ ⟨(B.tv us.length).name, (B.tv us.length).levelParams, _⟩ = _
        rw [etv]
        show checkConstantVal _ _ ⟨B.tys[us.length].nm, B.tys[us.length].lps, _⟩ = _
        rw [h.ph.eT _ (List.getElem_mem hi)]; exact hck
      · exact p4 j (by omega)
  rintro vs s2 ⟨-, z, us, rfl, z1, z2, z3, z4, z5, z6, z7, z8⟩
  have hu0 : 0 < us.length := by omega
  obtain ⟨s0w, k1, k2⟩ := z4.2.2 0 hu0
  rw [ad4_z] at k1
  show wp _ _ _ _
  refine wp_ev k1 (wp_popS ?_)
  show wp (PM.call (Fd C Nm.prog _ [nw 0]) _ _) _ _ _
  rw [Fd_memPar G.hctx]
  have zd : z.Le z.top NoW z.dec := z.le_dec
  refine wp_call (((z2.no zd).par (i := 0) hnt0).imp (fun p0 s3 ⟨a, a1, a2, a3, a4⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun p00 => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  obtain ⟨-, hbp, hp40, tv, R, o1, o2, -⟩ := a4.resolve_left fun q => p00 q.1
  have za : z.Lw b NoW NoW a := ((zd.ltN).lw (Nat.le_refl _)).trans a1
  have a3 : QlK s3.mem := a3 ((z5 (by omega)).no zd fun _ q => q.elim)
  have hlv : tv.length = B.np := ConLeche.Verify.openPisAtFvars_length _ o1
  have hvs : ∀ t ∈ tv, ∃ i T, t = .fvar i T := fun t ht => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
    obtain ⟨T, q⟩ := (ConLeche.Model.openPisAtFvars_vars _ o1).2 j t hj
    exact ⟨_, T, q⟩
  have hla := za.la b8 z4 hbw
  -- the other members against the first
  refine wp_count (a := 2) (b := 5) (n := B.tys.length) (by omega) (fun i vs s4 => i ≤ B.tys.length ∧ ∃ e : Kx V G g0 s4, vs = [p0, s0w, nw i, w, nw B.np, nw B.tys.length] ∧ a.Le a.top QsW e ∧ e.Phw pl B ns F cv p cap [] b ∧ QlK s4.mem ∧
      (∀ j (hj : j < us.length), 0 < j → j < i → Level.isEquiv us[j] us[0] = true) ∧
      ∀ m, e.P m → a.P m ∧ ∀ j, 0 < j → j < i → ∃ ds r, Expr.instPisAt tv (cvZ cv j) = some (ds, r) ∧ ds.length = B.np ∧ CmpD G.env m.M [] ds tv 0)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 1)
    ⟨hnt0, a, rfl, .refl _, a2, a3, fun j _ q1 q2 => by omega, fun m hm => ⟨hm, fun j q1 q2 => by omega⟩⟩
  · rintro i vs s4 hi ⟨-, e, rfl, f1, f2, f3, f4, f5⟩
    have ed : e.Le e.top NoW e.dec := e.le_dec
    have hf := f2.no ed
    have hfq : QlK s4.dec.mem := f3
    obtain ⟨ty, t1, t2⟩ := hf.ph.cv i (hcl ▸ hi)
    obtain ⟨ty0, t3, t4⟩ := hf.ph.cv 0 (hcl ▸ hnt0)
    rw [cvE hi] at t2
    refine wp_ev t1 (wp_ev t3 (wp_popS (wp_seqS (wp.imp (Q := fun r s6 => r = .norm [ty, p0, s0w, nw i, w, nw B.np, nw B.tys.length] ∧ ∃ f : Kx V G g0 s6, e.Le e.top QsW f ∧ f.Phw pl B ns F cv p cap [] b ∧ QlK s6.mem ∧
      ∀ m, f.P m → e.P m ∧ ∃ ds r, Expr.instPisAt tv (cvZ cv i) = some (ds, r) ∧ ds.length = B.np ∧ CmpD G.env m.M [] ds tv 0) ?_ ?_ fun _ _ _ q => q))))
    · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, e.dec, ed.no, hf, hfq, fun m hm => ⟨ed.p m hm, tv.map Expr.fvarTypeD, R, ?_, by rw [List.length_map]; exact hlv, fun j j1 j2 _ => .inl (List.getElem_map ..)⟩⟩
      rotate_left
      · obtain rfl : ty = ty0 := Classical.not_not.1 q
        rw [← Den.uniq t4 t2]
        exact NM.Blk.instPis_self o1
      show wp (PM.call (Nm.l_xalloc C ((nw B.np + 1) <<< (2 : Nat))) _ _) _ _ _
      rw [e1]
      refine wp_call ((e.dec.dec.room (n := B.np + 1) (by omega)).imp (fun doms s7 ⟨g, g1, g2, g3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
      have g2 : doms.toNat = e.top := g2
      have eg : e.Le e.top NoW g := (ed.trans e.dec.le_dec (Nat.le_refl _)).trans g1 (Nat.le_refl _)
      have et8 := e.t8; have etl := e.tl; have eth := e.th
      have o2e : e.Ts p0 tv := f1.ts o2 (Nat.le_refl _)
      have o2g := eg.ts o2e (Nat.le_refl _)
      show wp (PM.call (Fd C Nm.prog _ [nw B.np, ty, p0, doms]) _ _) _ _ _
      rw [Fd_ix_inst_pis G.hctx]
      have gd : g.Le g.top NoW g.dec := g.le_dec
      have hip := g.dec.instPis (as := tv) (by omega) (fun t ht => by obtain ⟨_, _, rfl⟩ := hvs t ht; rfl) (N := ty) (args := p0) (out := doms) (gd.den (eg.den (ed.den (by exact t2)))) (gd.ts o2g (Nat.le_refl _))
        (.inr ⟨g3.1, g3.2.1, by have := g3.2.2; rw [hlv]; show _ ≤ g.top; omega⟩) (fun _ i' j' hi' hj' q => by
          obtain ⟨ws, w1, w2, -⟩ := o2e
          obtain ⟨⟨-, -, b3⟩, -⟩ := w1 i' (by omega)
          have q := congrArg BitVec.toNat q
          rw [ad4_toNat (by omega), ad4_toNat (by omega)] at q
          omega) (k := e.top) (.inr (by omega)) (by exact eg.top)
      rw [hlv] at hip
      refine wp_call (hip.imp (fun r s8 ⟨u, u1, u2⟩ => wp_popS (wp_seqS (wp.imp (Q := fun v s9 => s9 = s8 ∧ v = .norm [r, doms, ty, p0, s0w, nw i, w, nw B.np, nw B.tys.length] ∧ r ≠ 0) ?_ ?_ fun _ _ _ q => q))) fun _ _ _ q => wp_throw q)
      · refine wp_ite (fun q => wp_pure ⟨rfl, rfl, ?_⟩) fun _ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨rfl, rfl, q⟩
        have q : B.np = 0 := (nwZ (by omega)).1 q
        rcases u2 with ⟨-, q'⟩ | ⟨q', -⟩
        · obtain rfl : tv = [] := List.length_eq_zero_iff.1 (hlv.trans q)
          exact nomatch q'
        · exact q'
      rintro v s9 ⟨rfl, rfl, r0⟩
      obtain ⟨-, ds, R', c1, c2, -, c3⟩ := u2.resolve_left fun q => r0 q.1
      have d0 : doms ≠ 0 := fun q => by rw [q, show (0 : W).toNat = 0 from rfl] at g2; omega
      have eu : e.Le e.top NoW u := (eg.trans gd eg.top).trans u1 (Nat.le_refl _)
      show wp _ _ _ _
      refine wp_popS (((f2.no eu).cmpDn (f3.no eu fun _ q => q.elim) Y (L := [r, doms, ty, p0, s0w, nw i, w, nw B.np, nw B.tys.length]) (i := 2) (k := 4) (n := B.np) (doms := doms) (p0 := p0) (fun _ => rfl) (fun _ => rfl) (by omega) (c3 d0) (c2.trans hlv) (eu.ts o2e (Nat.le_refl _)) hlv hvs).imp
        (fun r s10 ⟨q, y, y1, y2, y3, y4⟩ => ?_) fun _ _ _ q => q)
      subst q
      exact ⟨rfl, y, eu.no.trans y1 eu.top, y2, y3, fun m hm => ⟨eu.p m (y4 m hm).1, ds, R', by rw [← NM.Blk.instMax_at]; exact c1, c2.trans hlv, (y4 m hm).2⟩⟩
    · rintro r s6 ⟨rfl, f, h1, h2, h3, h4⟩
      have hiu : i < us.length := by omega
      have af : a.Le a.top QsW f := f1.trans h1 f1.top
      have hlf := ((af.lt fun q hq => hq.phw.2.2.1).lw (S := NoW) (b := b) (Nat.le_refl _)).la b8 hla hbw
      obtain ⟨li, l1, l2⟩ := hlf.2.2 i hiu
      obtain ⟨s0w', l3, l4⟩ := hlf.2.2 0 hu0
      show wp _ _ _ _
      refine wp_ev l1 ?_
      refine wp_call ((f.dec.lvEq ((f.le_dec (k := 0) (Z := NoW)).lv l2) ((f.le_dec (k := 0) (Z := NoW)).lv (af.lv (za.lt.le.lv k2)))).imp (fun r s11 ⟨u, u1, u2, hr⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => wp_pure ?_) fun _ _ _ q => wp_throw q)
      have fu : f.Le f.top NoW u := (f.le_dec).trans (u1 _) (Nat.le_refl _)
      refine ⟨hi, u, ?_, af.trans fu.no af.top, h2.no fu, h3.no fu fun _ q => q.elim, fun j hj j1 j2 => ?_, fun m hm => ?_⟩
      · show [p0, s0w, nw i + 1, w, _, _] = _; rw [e1]
      · by_cases q : j = i
        · subst q; exact Classical.byContradiction fun q => r0 (by rw [hr]; exact if1.2 q)
        · exact f4 j hj j1 (by omega)
      · obtain ⟨m1, m2⟩ := h4 m (fu.p m hm)
        obtain ⟨m3, m4⟩ := f5 m m1
        refine ⟨m3, fun j j1 j2 => ?_⟩
        by_cases q : j = i
        · subst q; exact m2
        · exact m4 j j1 (by omega)
  -- the sort of the block
  rintro vs s4 ⟨-, e, rfl, f1, f2, f3, f4, f5⟩
  show wp _ _ _ _
  obtain ⟨o3, t, t1, t2⟩ := e.wcel (a := 292057776224) s0w (by decide) (by decide)
  refine wp_upd o3 (wp_seqS (wp_call ((t.dec.lvEq ((t.le_dec (k := 0) (Z := NoW)).lv ((t1 0).lv (f1.lv (za.lt.le.lv k2)))) t.dec.lv0).imp (fun r s5 ⟨u, u1, u2, hr⟩ => ?_) fun _ _ _ q => wp_throw q)))
  obtain ⟨o4, c, c1, c2⟩ := u.wcel (a := 292057776232) r (by decide) (by decide)
  refine wp_upd o4 (wp_pure ?_)
  show wp _ _ _ _
  have tu : ∀ k, t.Le k NoW u := fun k => t.le_dec.trans (u1 k) (Nat.le_refl _)
  have ec : e.Le e.top SrZ c := (((t1 _).mono (Nat.le_refl _) fun _ => .inl).trans (tu e.top).no (Nat.le_refl _)).trans ((c1 e.top).mono (Nat.le_refl _) fun _ => .inr) (Nat.le_refl _)
  have hc := f2.le ec fun q hq => hq.phw
  have hcq : QlK (upd1 s5.mem 292057776232 r) := QlK.no (s' := (⟨upd1 s5.mem 292057776232 r, s5.clock, s5.ffi⟩ : St σ)) (x := e) (y := c) f3 ec fun q (hq : SrZ q) => ⟨fun e => hq.phw.2.2.2 (.inr (.inl e)), fun e => hq.phw.2.2.2 (.inr (.inr e)), fun e => hq.phw.1 (.inr (.inl e))⟩
  have v1 : (upd1 s5.mem 292057776232 r) 292057776224 = s0w := by
    rw [upd1_ne _ _ (by decide), (tu 0).ps _ (by unfold Pst; decide) id]; exact upd1_self s4.mem 292057776224 s0w
  have v2 : (upd1 s5.mem 292057776232 r) 292057776232 = if Level.isEquiv us[0] .zero = true then 1 else 0 := by rw [upd1_self]; exact hr
  have v3 : c.Lv s0w us[0] := ec.lv (f1.lv (za.lt.le.lv k2))
  have hel : B.tes.length = B.tys.length := List.length_map ..
  -- the formers become constants of the telescope
  refine wp_seqS (wp_count (a := 2) (b := 5) (n := B.tys.length) (by omega) (fun i vs s6 => i ≤ B.tys.length ∧ ∃ (d : Kx V G g0 s6) (F' : Name → Nat → W), vs = [p0, s0w, nw i, w, nw B.np, nw B.tys.length] ∧ c.Lw b PuZ NoW d ∧ d.Phw pl B ns F' cv p cap (B.tes.take i) b ∧ QlK s6.mem ∧ ∀ n t, t ≠ 8 → F' n t = F n t)
    (fun i vs s2 ⟨h1, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, c, F, rfl, .refl _, hc, hcq, fun _ _ _ => rfl⟩)
  · rintro i vs s6 hi ⟨-, d, F', rfl, d1, d2, d3, d4⟩
    have ddd : d.Le d.top NoW d.dec.dec := d.le_dec.trans d.dec.le_dec (Nat.le_refl _)
    have hd := d2.no ddd
    have dd : d.Lw b PuZ NoW d.dec.dec := ddd.ltN.lw (Nat.le_refl _)
    obtain ⟨nw1, n1, n2, -⟩ := (hd.ph.tab.ty i hi).nm
    obtain ⟨ty, t1, t2⟩ := (hd.ph.tab.ty i hi).ty
    have hie : i < B.tes.length := by omega
    have ee : B.tes[i] = ⟨B.tys[i].nm, B.tys[i].ty, B.lps.map .param⟩ := List.getElem_map ..
    have hln : (B.tes.take i).length = i := by rw [List.length_take]; omega
    refine wp_ev n1 (wp_ev t1 (wp_ev (dm _ _ (by decide)) (wp_seqS (wp_call ((hd.push (e := B.tes[i]) d3 (by omega) (by rw [ee]; exact n2) (by rw [ee]; exact t2) (by rw [ee]; exact hd.ph.lps.lsv)).imp (fun _ s7 ⟨f, f1, f2, f3, _⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))))
    · show wp _ _ _ _
      refine wp_pure ⟨hi, f, _, ?_, (d1.trans dd).trans f1, by rw [List.take_succ_eq_append_getElem hie]; exact f2, f3, fun n t ht => ?_⟩
      · show [p0, s0w, nw i + 1, w, _, _] = _; rw [e1]
      · unfold imSet; rw [ite_eq_right fun q => ht q.2]; exact d4 n t ht
  rintro vs s6 ⟨-, d, F', rfl, d1, d2, d3, d4⟩
  rw [← hel, List.take_length] at d2
  have nI : ∀ q, SrZ q → ¬ PuZ q := fun q hq h' => h'.elim (fun h' => hq.phw.1 (.inr (.inr (.inr (.inl h'))))) fun h' => hq.phw.2.1 h'
  have lx : x.Lw b IsZ NoW d := by
    have a1' : x.Lw b IsZ NoW z := (((z1.lt fun q hq => hq.ph.2.2).lw (S := NoW) (Nat.le_refl _))).mono (fun _ => .inl) fun _ q => q
    have a2' : z.Lw b IsZ NoW a := za.mono (fun _ q => q.elim) fun _ q => q
    have a3' : a.Lw b IsZ NoW e := ((f1.lt fun q hq => hq.phw.2.2.1).lw (S := NoW) (Nat.le_refl _)).mono (fun _ q => .inl (.inr (.inr q))) fun _ q => q
    have a4' : e.Lw b IsZ NoW c := ((ec.lt fun q hq => hq.phw.2.2.1).lw (S := NoW) (Nat.le_refl _)).mono (fun _ q => .inr (.inl q)) fun _ q => q
    exact (((a1'.trans a2').trans a3').trans a4').trans (d1.mono (fun _ q => .inr (.inr q)) fun _ q => q)
  refine wp_pure ⟨d, F', us[0], lx, d2, d3, d4, ?_, ?_, fun i hi => (z6 i hi).fresh, fun m hm => ?_⟩
  · rw [d1.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) (nI _ (.inl rfl))]; show d.Lv ((upd1 s5.mem 292057776232 r) 292057776224) us[0]; rw [v1]; exact d1.lt.le.lv v3
  · rw [d1.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) (nI _ (.inr rfl))]; exact v2
  obtain ⟨m1, m2⟩ := f5 m (ec.p m (d1.lt.p m hm))
  obtain ⟨m3, m4⟩ := z8 m (za.lt.p m m1)
  refine ⟨m3, fun env' ho i hi => ?_, fun u r => ?_⟩
  · obtain ⟨cx, d, us, h1, -⟩ := (m4 i hi).1
    exact (h1.says ((⟨qHas_nil env', ho, fun {c j} q => absurd q (by simp [qC, QCtx.pos])⟩ : Stg (qC []) (qT []) G.env env' B.lps).qin (some B.lps) fun _ e => (Option.some.inj e).symm)).1
  have hml : (B.shc ns cv).members.length = B.tys.length := by simp [BlE.shc]
  have hmi : ∀ i (hi : i < (B.shc ns cv).members.length), (B.shc ns cv).members[i] = B.mbr ns i (cvZ cv i) := fun i hi => by simp [BlE.shc]
  rw [← B.decls ns cv]
  refine NM.Blk.checkBlockInds_ok (S := us) (hml.trans z3.symm) hu0 (fun i hi hi' => ?_) (tv := tv) (tr := R) ?_ fun i hi hi' i0 => ?_
  · rw [hmi i hi]
    exact ⟨(m4 i (by omega)).2 u, z7 i hi'⟩
  · rw [hmi 0 (by omega)]
    show openPisAtFvars B.np (cvZ cv 0) 0 = _
    rw [← cvE hnt0]; exact o1
  · rw [hmi i hi]
    obtain ⟨ds, r', q1, q2, q3⟩ := m2 i i0 (by omega)
    exact ⟨⟨ds, r', q1, q3.run (qHas_nil _) q2 hlv u⟩, f4 i hi' i0 (by omega)⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phw.inds
#print axioms ConPanqueque.Lift.Front.BlE.stgI
