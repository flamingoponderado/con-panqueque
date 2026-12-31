import ConPanqueque.Lift.Checker.CkIni
import ConPanqueque.Lift.Checker.CkRun
import ConPanqueque.Lift.Checker.BkIr
import ConPanqueque.Lift.Checker.BkHe
import ConPanqueque.Lift.Checker.BkInds
import ConPanqueque.Lift.Checker.BkBc

/-!
# the first half of `ind_check_block`

**`Kx.ckFst`**: from the block read to the members checked: the names are new, the formers and the constructors are typed, and the walk's context stands.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The part of the block check after the members. -/
noncomputable def ckT1 (C : Ctx) (x : List W) : PM σ SR :=
  ((Fd C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 99, 108, 97, 115, 115, 101, 115]) []).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Fd C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 112, 111, 115, 105, 116, 105, 118, 105, 116, 121]) []).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Fd C Nm.prog (nm [105, 110, 100, 95, 99, 108, 97, 115, 115, 95, 115, 101, 101, 100, 115]) []).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Fd C Nm.prog (nm [105, 110, 100, 95, 102, 108, 97, 103, 115, 95, 99, 104, 101, 99, 107]) []).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Fd C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 105, 100, 120, 95, 115, 111, 114, 116, 115]) []).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Nm.l_ind_push_ctors C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Nm.l_ind_nested_bit C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Fd C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 114, 101, 99, 95, 99, 104, 101, 99, 107]) []).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Nm.l_ind_stream_k C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Fd C Nm.prog (nm [105, 110, 100, 95, 115, 116, 114, 101, 97, 109, 95, 114, 101, 99, 115]) []).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Fd C Nm.prog (nm [105, 110, 100, 95, 112, 114, 101, 112]) []).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Fd C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 114, 101, 97, 100, 115]) []).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  ((Nm.l_ind_install C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
  PM.pure (SR.retv 0)

/-- The words that the block check writes, before the installation. -/
def CkZ (q : W) : Prop := ImW q ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 294004195328)

/-- The words that the first half writes, `is_rec` and the number of binders aside. -/
def FsZ (q : W) : Prop := ImW q ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 292058824704 ∧ q ≠ 292057776248 ∧ q ≠ 292057776440)

theorem FsZ.ck {q : W} (h : FsZ q) : CkZ q := h.imp_right fun q => ⟨q.1, by omega⟩

theorem FsZ.xt {q : W} (h : FsZ q) : ¬ IaW q ∧ q ≠ 292057776248 ∧ ¬ TbA q ∧ q ≠ 292057776440 := by
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · have := ownIm h
    have e1 : (292057776248 : W).toNat = 292057776248 := rfl
    have e2 : (292057776440 : W).toNat = 292057776440 := rfl
    refine ⟨?_, fun e => ?_, by unfold TbA; omega, fun e => ?_⟩
    · rintro (k | rfl | k)
      · have := ownIa k; omega
      · revert this; decide
      · omega
    · subst e; omega
    · subst e; omega
  · refine ⟨?_, h3, by unfold TbA; omega, h4⟩
    rintro (k | rfl | k)
    · have := ownIa k; omega
    · revert h1; decide
    · omega

theorem ImW.phk {q : W} (h : ImW q) : ¬ PhK q := fun k => by
  have := ownIm h
  unfold PhK TbC LpZ ElZ at k
  rcases k with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) | rfl | rfl | rfl <;> (revert this; decide)

theorem wp_evS {f : St σ → Option W} {m : W → PM σ SR} {k : List W → PM σ SR} {Q : SR → St σ → Prop} {s : St σ} (h : wp ((PM.ev f m).seqS k) Q X s) : wp (PM.ev f fun v => (m v).seqS k) Q X s := by
  have e : (PM.ev f fun v => (m v).seqS k) = (PM.ev f m).seqS k := by
    funext s; simp only [PM.ev, PM.seqS]; cases f s <;> rfl
  rw [e]; exact h

theorem nIa1 {q : W} (h : q = 292057776248 ∨ q = 292057776440) : ¬ IaW q := by
  rcases h with rfl | rfl <;>
  · rintro (k | k | k)
    · have := ownIa k; revert this; decide
    · revert k; decide
    · revert k; decide

theorem FsZ.im {q : W} (h : ImW q) : FsZ q := .inl h
theorem FsZ.cs {q : W} (h : CsZ q) : FsZ q := by rcases h with rfl | rfl | h <;> (try obtain rfl : q = _ := h) <;> (right; decide)
theorem FsZ.pu {q : W} (h : PuZ q) : FsZ q := by rcases h with (rfl | rfl) | h; · right; decide
                                                 · right; decide
                                                 · exact .inl h
theorem FsZ.is {q : W} (h : IsZ q) : FsZ q := by
  rcases h with h | (rfl | rfl) | h
  · exact .cs h
  · right; decide
  · right; decide
  · exact .pu h
theorem FsZ.ncz {q : W} (h : NcZ q) : FsZ q := by rcases h with rfl | rfl | rfl | rfl <;> (right; decide)

theorem isRec_shc (B : BlE) (ns : List Nat) (cv cv' : List Expr) : blockIsRec (B.shc ns cv) = blockIsRec (B.shc ns cv') := by
  have e : (B.shc ns cv).memberNames = (B.shc ns cv').memberNames := by
    unfold BlockShape.memberNames BlE.shc
    simp only [List.map_map]; rfl
  unfold blockIsRec
  rw [e]
  show ((List.range _).map _).any _ = ((List.range _).map _).any _
  rw [List.any_map, List.any_map]; rfl

theorem isRec_sort (P : BlockShape) (s0 : Level) : blockIsRec (P.withSort s0) = blockIsRec P := rfl

/-- The names of a block that is new. -/
structure CkAp (env : Env) (B : BlE) : Prop where
  ndN : B.names.Nodup
  ndC : B.cnm.Nodup
  bt : boolTrueName ∉ B.names
  bf : boolFalseName ∉ B.names
  frT : ∀ i, i < B.tys.length → env.find? (B.tv i).name = none
  csC : ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, NM.Blk.CvS env (B.ctv j).1.name B.lps (B.ctv j).1.type

theorem CkAp.frC {env : Env} {B : BlE} (h : CkAp env B) (i : Nat) (hi : i < B.tys.length) (j : Nat) (hj : j ∈ B.grp i) : env.find? (B.ctv j).1.name = none := (h.csC i hi j hj).fresh

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat}

/-- What the first half shows of the reference's run. -/
structure CkAd (env : Env) (M : Name → List Nat → V) (B : BlE) (ns : List Nat) (cv : List Expr) (s0 : Level) : Prop where
  red : ∀ u, reduceMembers (semOps V env M u) env (B.shp ns).nP (B.shp ns).members = .ok (B.shc ns cv).members
  res : ∀ env' : Env, (∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) → ∀ i, i < B.tys.length → (cvZ cv i).constsResolve env' = true
  inds : ∀ u r, checkBlockInds (semOps V env M u) env (B.shc ns cv) r = .ok (consBlockInds (ckP B ns cv s0) r (B.tys.map (·.cv)) 0 env, ckP B ns cv s0)
  cts : ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, CtOk env M B.tes B ns cv (Level.isEquiv s0 .zero) s0 i j
  bnd : (ckP B ns cv s0).boundedProp = true → ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, CtOk env M B.tes B ns cv false s0 i j

/-- **After the first half.** -/
structure Kx.CkA (x : Kx V G g0 s) (pl : Nat) (B : BlE) (ns : List Nat) (F : Name → Nat → W) (cv tv : List Expr) (p : W) (b : Nat) (s0 : Level) : Prop where
  pv : x.Pvs pl B ns F cv tv p B.tys.length B.tes b s0
  xt : x.Xt B (obw (blockIsRec (B.shc ns cv)))
  ph : s.mem 292057776440 = 0
  ff : ∀ n t, t ≠ 4 → t ≠ 5 → t ≠ 8 → F n t = memF B.names n t

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The first half.** -/
theorem Kx.ckFst (x : Kx V G g0 s) (h : x.Phb pl B ns) (hmn : x.Nma (s.mem 292057776272) B.names) (him : x.Im (memF B.names)) {iw0 : W} (hX : x.Xt B iw0) (Y : Gy G) {Q : W → St σ → Prop}
    (hQ : ∀ s1 (y : Kx V G g0 s1) F cv tv p b s0, x.Le 0 CkZ y → y.CkA pl B ns F cv tv p b s0 → CkAp G.env B → (∀ m, y.P m → x.P m ∧ CkAd G.env m.M B ns cv s0) → wp (ckT1 C [nw B.tys.length]) (retQ Q) X s1) :
    wp (Nm.l_ind_check_block C) Q X s := by
  have hT := h.tab
  have hnt := hT.ntl
  have hnt0 := h.nt0
  have hln : B.names.length = B.tys.length := List.length_map _
  have dm : ∀ {s1 : St σ} (y : Kx V G g0 s1) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C s1.mem a = some (s1.mem a) := fun y a ha => y.dm _ a ha
  dsimp only [Nm.l_ind_check_block, Nm.s_ind_check_block]
  refine wp_ev ((dm x _ (by decide)).trans (congrArg some hT.nt)) (wp_ev ((dm x _ (by decide)).trans (congrArg some hT.np)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun hnp => ?_))
  refine wp_ev ((dm x _ (by decide)).trans (congrArg some h.na)) (wp_ev ((dm x _ (by decide)).trans (congrArg some h.al)) (wp_retS (wp_seqS (wp_popS (wp_seqS ?_)))))
  -- the names
  refine (x.ctorNames hT h.pg h.bd him (fun n => rfl) (L := [nw B.tys.length])).imp ?_ fun _ _ _ q => q
  rintro _ s1 ⟨⟨a1, rfl⟩, x1, F1, l1, i1, n1⟩
  have hp1 := h.le l1 fun q hq => ⟨hq.phk, hq.ntb.1⟩
  refine (x1.typeNames hp1.tab i1 (fun n => (n1.no n 5 (by decide)).trans rfl) (L := [])).imp ?_ fun _ _ _ q => q
  rintro _ s2 ⟨⟨a2, rfl⟩, x2, F2, l2, i2, n2⟩
  have hp2 := hp1.le l2 fun q hq => ⟨hq.phk, hq.ntb.1⟩
  have xl2 : x.Le x.top ImW x2 := l1.trans l2 l1.top
  have hF2 : ∀ n t, t ≠ 4 → t ≠ 5 → F2 n t = memF B.names n t := fun n t h4 h5 => (n2.no n t h5).trans (n1.no n t h4)
  -- no name of `Bool`
  refine show wp _ _ _ _ from wp_evS (wp_seqS ?_)
  refine (x2.noBool (i2.mem fun n => hF2 n 1 (by decide) (by decide)) (by omega) hp2.wc (L := [nw B.tys.length])).imp ?_ fun _ _ _ q => q
  rintro _ s3 ⟨rfl, bt, bf, x3, l3, t3⟩
  have hp3 := hp2.le (l3 x2.top) fun q hq => hq.elim
  -- is the block recursive
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_block_is_rec G.hctx]
  have xl3 : x.Le x.top ImW x3 := xl2.trans (l3 x2.top).no xl2.top
  have nma3 : x3.Nma (s3.mem 292057776272) B.names := by
    rw [xl3.ps _ (by unfold Pst; decide) fun q => by have := ownIm q; revert this; decide]
    exact xl3.nma hmn (Nat.le_refl _)
  have d3 := x3.le_dec (k := x3.top) (Z := NoW)
  refine wp_call (((hp3.le d3 fun q hq => hq.elim).isRec (cv := []) (d3.nma nma3 (Nat.le_refl _))).imp (fun _ s4 ⟨hw, x4, l4, t4⟩ => ?_) fun _ _ _ q => wp_throw q)
  subst hw
  obtain ⟨e5, x5, l5, t5⟩ := x4.wcel (a := 292057776248) (obw (blockIsRec (B.shc ns []))) (by decide) (by decide)
  refine wp_upd e5 (wp_pure ?_)
  obtain ⟨e6, x6, l6, t6⟩ := x5.wcel (a := 292057776440) 0 (by decide) (by decide)
  refine show wp _ _ _ _ from wp_upd e6 (wp_seqS ?_)
  have xl4 : x.Le x.top ImW x4 := xl3.trans ((d3.trans (l4 x3.top) (Nat.le_refl _)).no) xl3.top
  have l46 : x4.Le x4.top (fun q => q = 292057776248 ∨ q = 292057776440) x6 := ((l5 x4.top).mono (Nat.le_refl _) fun _ => .inl).trans ((l6 x4.top).mono (Nat.le_refl _) fun _ => .inr) (Nat.le_refl _)
  have hp4 := (hp3.le d3 fun q hq => hq.elim).le (l4 x3.top) fun q hq => hq.elim
  have hp6 := hp4.le l46 fun q hq => by rcases hq with rfl | rfl <;> (unfold PhK TbC LpZ ElZ TbA; decide)
  have im6 := l46.im (((d3.trans (l4 x3.top) (Nat.le_refl _)).im ((l3 x2.top).im i2 noImW)) noImW) fun q hq k => by have := ownIm k; rcases hq with rfl | rfl <;> (revert this; decide)
  have xt6 : x6.Xt B (obw (blockIsRec (B.shc ns []))) := by
    have q4 := hX.le hT xl4 fun q hq => ⟨(FsZ.im hq).xt.1, (FsZ.im hq).xt.2.1, hq.ntb.1⟩
    have q6 : x6.Le x6.top NoW x6 := .refl _
    refine ⟨?_, ?_, l46.nt q4.nt, ?_, ?_⟩
    · exact q4.n60.move (l46.lt (S := NoW) fun q hq => by rcases hq with rfl | rfl <;> (unfold TbA; decide)) (.inr (.inl rfl)) (by have := hT.nrl; omega) (fun _ => hT.nrl) (by decide) fun _ _ q => q.elim
    · exact q4.rn.lt hp4.tab (l46.lt (S := NoW) fun q hq => by rcases hq with rfl | rfl <;> (unfold TbA; decide)) fun _ q => q.elim
    · rw [l46.q.name]
      exact q4.al.move G.hA fun q hq => l46.ps q hq.pst.1 fun k => nIa1 k hq
    · show upd1 (upd1 s4.mem 292057776248 (obw (blockIsRec (B.shc ns [])))) 292057776440 0 292057776248 = _
      rw [upd1_ne _ _ (by decide), upd1_self]
  have z6 : (⟨upd1 (upd1 s4.mem 292057776248 (obw (blockIsRec (B.shc ns [])))) 292057776440 0, s4.clock, s4.ffi⟩ : St σ).mem 292057776440 = 0 := by
    show upd1 (upd1 s4.mem 292057776248 (obw (blockIsRec (B.shc ns [])))) 292057776440 0 292057776440 = 0
    rw [upd1_self]
  generalize hs6 : (⟨upd1 (upd1 s4.mem 292057776248 (obw (blockIsRec (B.shc ns [])))) 292057776440 0, s4.clock, s4.ffi⟩ : St σ) = s6 at *
  -- the openings' array, the constants made variables
  refine show wp _ _ _ _ from (x6.mparInit (n := B.tys.length) hnt).imp ?_ fun _ _ _ q => q
  rintro _ s7 ⟨rfl, x7, mp, l7, e7, tm, tm2, z7⟩
  refine show wp _ _ _ _ from wp_seqS ?_
  have d7 := x7.le_dec (k := x7.top) (Z := NoW)
  refine wp_call ((x7.dec.qInit (cap := B.tys.length) (by omega)).imp (fun _ s8 ⟨x8, p, l8, tl8, tp8⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have tp8 : p.toNat = x7.top := tp8
  have l78 : x7.Le x7.top TlC x8 := d7.no.trans l8 (Nat.le_refl _)
  have l68 : x6.Le x6.top (fun q => MpZ q ∨ TlC q) x8 := (l7.mono (Nat.le_refl _) fun _ => .inl).trans (l78.mono (Nat.le_refl _) fun _ => .inr) l7.top
  have mt : ∀ q, MpZ q ∨ TlC q → ¬ PhK q ∧ ¬ TbA q ∧ ¬ ImW q ∧ FsZ q := fun q hq => by
    have k : ¬ PhK q ∧ ¬ TbA q ∧ (292057776128 ≤ q.toNat ∧ q.toNat < 292058824704 ∧ q ≠ 292057776248 ∧ q ≠ 292057776440) := by
      rcases hq with hq | rfl | rfl
      · obtain rfl : q = _ := hq
        unfold PhK TbC LpZ ElZ TbA; decide
      · unfold PhK TbC LpZ ElZ TbA; decide
      · unfold PhK TbC LpZ ElZ TbA; decide
    exact ⟨k.1, k.2.1, fun i => by have := ownIm i; omega, .inr k.2.2⟩
  have hp8 := hp6.le l68 fun q hq => ⟨(mt q hq).1, (mt q hq).2.1⟩
  have im8 := l68.im im6 fun q hq => (mt q hq).2.2.1
  -- the formers' types
  refine show wp _ _ _ _ from wp_seqS (wp_popS (wp_seqS ?_))
  refine (x8.cvInit hp8.tab).imp ?_ fun _ _ _ q => q
  rintro _ s9 ⟨⟨a9, rfl⟩, x9, l9, c9⟩
  have hp9 := hp8.move l9 (fun _ q => q.elim) fun b hb => hb.ph hnt
  have hcv0 : ∀ i, i < B.tys.length → ((List.range B.tys.length).map fun i => (B.tv i).type)[i]? = some (B.tv i).type := fun i hi => by
    rw [List.getElem?_map, List.getElem?_range hi]; rfl
  have tl9 : x9.Tl p B.tys.length [] := tl8.move l9.le tl8.pl.2.2 fun q hq k => by
    rcases hq with hq | hq
    · exact hq.elim
    · unfold TbA at hq; rcases k with rfl | rfl <;> (revert hq; decide)
  have hs9 : x9.Phs pl B ns F2 ((List.range B.tys.length).map fun i => (B.tv i).type) p B.tys.length [] :=
    hp9.phs (l9.im im8 noImW) (fun n => hF2 n 1 (by decide) (by decide)) (fun n => (hF2 n 8 (by decide) (by decide)).trans rfl) (by rw [List.length_map, List.length_range]) (fun i hi => by
      have hi' : i < B.tys.length := by rw [List.length_map, List.length_range] at hi; exact hi
      obtain ⟨w, w1, w2⟩ := c9 i hi'
      refine ⟨w, w1, ?_⟩
      have e := hcv0 i hi'
      rw [List.getElem?_eq_getElem hi] at e
      rw [Option.some.inj e]; exact w2) tl9
  have hx6 : x.top ≤ x6.top := Nat.le_trans xl4.top l46.top
  have xl6 : x.Le x.top (fun q => ImW q ∨ q = 292057776248 ∨ q = 292057776440) x6 := (xl4.mono (Nat.le_refl _) fun _ => .inl).trans (l46.mono (Nat.le_refl _) fun _ => .inr) xl4.top
  have xl8 : x.Le x.top (fun q => (ImW q ∨ q = 292057776248 ∨ q = 292057776440) ∨ MpZ q ∨ TlC q) x8 := (xl6.mono (Nat.le_refl _) fun _ => .inl).trans (l68.mono (Nat.le_refl _) fun _ => .inr) xl6.top
  have hM : ∀ cv', x9.Mpr B cv' p B.tys.length x8.top := fun cv' => by
    have m368 : s9.mem 292057776368 = mp := (l9.cel (by unfold Pst; decide) (by unfold TbA; decide) fun z => z.elim).trans ((l78.ps _ (by unfold Pst; decide) (by unfold TlC; decide)).trans e7)
    have m272 : s9.mem 292057776272 = s.mem 292057776272 := (l9.cel (by unfold Pst; decide) (by unfold TbA; decide) fun z => z.elim).trans (xl8.ps _ (by unfold Pst; decide) fun z => by
      rcases z with (z | z | z) | z | z | z
      · have := ownIm z; revert this; decide
      all_goals first | exact absurd z (by decide) | (unfold MpZ at z; exact absurd z (by decide)))
    have t6 := x6.t8; have l6 := x6.tl; have h7 := x7.th
    refine ⟨x8.t8, l9.le.top, tl8.pl.2.2, ⟨mp, m368, by omega, by omega, by omega, fun i _ hi => .inl ?_⟩, ⟨s9.mem 292057776272, rfl, ?_, ?_, ?_, ?_⟩⟩
    · have e := (pr8_nat (p := mp) (j := i) (by omega) (by omega)).1
      exact ((l9.le.ar _ (by unfold Arn; omega) (by have := l78.top; omega)).trans (l78.ar _ (by unfold Arn; omega) (by omega))).trans (z7 i hi)
    · rw [m272]; exact l9.le.nma (xl8.nma hmn (Nat.le_refl _)) (Nat.le_refl _)
    · rw [m272, m368]; have := hmn.1.2.2; omega
    · rw [m368]; omega
    · rw [m368]; omega
  refine (show wp _ _ _ _ from (hs9.reduceAll (b := x8.top) hcv0 hM Y).imp ?_ fun _ _ _ q => q)
  rintro _ s10 ⟨⟨a10, rfl⟩, x10, cv, l10, h10, m10⟩
  -- the formers
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_block_inds G.hctx]
  have d10 := x10.le_dec (k := x10.top) (Z := NoW)
  refine wp_call (((h10.no d10).inds Y (Nat.le_refl _) n2.nd).imp (fun _ s11 ⟨x11, F3, s0, l11, h11, q11, f11, v11, i11, r11, m11⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have hes : B.tes ≠ [] := fun e => by have := congrArg List.length e; unfold BlE.tes at this; rw [List.length_map, List.length_nil] at this; omega
  -- the constructors
  refine show wp _ _ _ _ from wp_ev (x11.dm _ _ (by decide)) (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog _ [s11.mem 292057776232]) _ _) _ _ _
  rw [Fd_ind_block_ctors G.hctx]
  have d11 := x11.le_dec (k := x11.top) (Z := NoW)
  have hisp : s11.mem 292057776232 = 0 ↔ Level.isEquiv s0 .zero = false := by rw [i11]; cases Level.isEquiv s0 .zero <;> decide
  refine wp_call (((h11.no d11).ctors Y hisp (d11.lv v11)).imp (fun _ s12 ⟨x12, l12, h12, r12, m12⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have i12 : s12.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0 := (l12.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) (by unfold CsZ QsW; decide)).trans i11
  have e12 : s12.mem 292057776224 = s11.mem 292057776224 := l12.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) (by unfold CsZ QsW; decide)
  have v12 : x12.Lv (s12.mem 292057776224) s0 := by rw [e12]; exact l12.lt.le.lv (d11.lv v11)
  -- the context of the walk
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_nest_ctx G.hctx]
  have d12 := x12.le_dec (k := x12.top) (Z := NoW)
  refine wp_call (((h12.no d12).nestCtx i12).imp (fun _ s13 ⟨x13, tv, l13, h13, q13, c13⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have q13 := q13 (h12.ql hes)
  have i13 : s13.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0 := (l13.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) (by unfold NcZ; decide)).trans i12
  have e13 : s13.mem 292057776224 = s12.mem 292057776224 := l13.lt.cel (by unfold Pst; decide) (by unfold TbA; decide) (by unfold NcZ; decide)
  have v13 : x13.Lv (s13.mem 292057776224) s0 := by rw [e13]; exact l13.lt.le.lv (d12.lv v12)
  -- what has stayed so far
  have g8 : x6.Lt 0 FsZ (CvC B) x8 := (l68.mono (Nat.zero_le _) fun q hq => (mt q hq).2.2.2).lt fun q hq => hq.xt.2.2.1
  have g9 := g8.trans (l9.mono (Nat.zero_le _) (fun _ q => q.elim) fun _ q => q) (Nat.le_refl _)
  have g10 := g9.trans (l10.mono (Nat.zero_le _) (fun _ q => .cs q) fun _ q => q) (Nat.le_refl _)
  have g11 := g10.trans (((d10.mono (Nat.zero_le _) fun _ q => q.elim).lt fun q hq => hq.xt.2.2.1).trans (l11.lt.mono (Nat.le_refl _) (fun _ q => .is q) fun _ q => q.elim) (Nat.le_refl _)) (Nat.le_refl _)
  have g12 := g11.trans (((d11.mono (Nat.zero_le _) fun _ q => q.elim).lt fun q hq => hq.xt.2.2.1).trans (l12.lt.mono (Nat.le_refl _) (fun _ q => .cs q) fun _ q => q.elim) (Nat.le_refl _)) (Nat.le_refl _)
  have g13 := g12.trans (((d12.mono (Nat.zero_le _) fun _ q => q.elim).lt fun q hq => hq.xt.2.2.1).trans (l13.lt.mono (Nat.le_refl _) (fun _ q => .ncz q) fun _ q => q.elim) (Nat.le_refl _)) (Nat.le_refl _)
  have pr13 : ∀ m, x13.P m → x.P m ∧ x10.P m ∧ x11.P m ∧ x12.P m := fun m hm => by
    have a12 := d12.p m (l13.lt.le.p m hm)
    have a11 := d11.p m (m12 m a12).1
    have a10 := d10.p m (m11 m a11).1
    exact ⟨xl8.p m (l9.le.p m (m10 m a10).1), a10, a11, a12⟩
  -- the bound, a second time
  suffices fin : ∀ s14 (x14 : Kx V G g0 s14), x13.Lw x8.top CsZ NoW x14 → x14.Phw pl B ns F3 cv p B.tys.length B.tes x8.top →
      (∀ m, x14.P m → x13.P m ∧ ((ckP B ns cv s0).boundedProp = true → ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, CtOk G.env m.M B.tes B ns cv false s0 i j)) → wp (ckT1 C [nw B.tys.length]) (retQ Q) X s14 by
    refine show wp _ _ _ _ from wp_ev (x13.dm _ _ (by decide)) (wp_seqS (wp_ite (fun c0 => wp_pure ?_) fun c0 => ?_))
    · refine fin s13 x13 ((Kx.Lt.refl x13).lw (Nat.le_refl _)) h13 fun m hm => ⟨hm, fun hb => ?_⟩
      rw [c13.bd, hb] at c0; exact absurd c0 (by decide)
    · show wp (PM.call (Fd C Nm.prog _ [0]) _ _) _ _ _
      rw [Fd_ind_block_ctors G.hctx]
      have d13 := x13.le_dec (k := x13.top) (Z := NoW)
      refine wp_call (((h13.no d13).ctors Y (iw := 0) (isp := false) ⟨fun _ => rfl, fun _ => rfl⟩ (d13.lv v13)).imp (fun _ s14 ⟨x14, l14, h14, _, m14⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
      exact fin s14 x14 ((((d13.mono (Nat.le_refl _) fun _ q => q.elim).lt fun q hq => (FsZ.cs hq).xt.2.2.1).lw (Nat.le_refl _)).trans l14) h14 fun m hm => ⟨d13.p m (m14 m hm).1, fun _ => (m14 m hm).2⟩
  intro s14 x14 l14 h14 m14
  have b8 : x8.top % 8 = 0 := x8.t8
  have g14 := g13.trans (l14.lt.mono (Nat.le_refl _) (fun _ q => .cs q) fun _ q => q.elim) (Nat.le_refl _)
  have cl14 : ∀ {q : W}, Pst q → ¬ TbA q → ¬ CsZ q → s14.mem q = s13.mem q := fun a b c => l14.lt.cel a b c
  have ir : obw (blockIsRec (B.shc ns [])) = obw (blockIsRec (B.shc ns cv)) := congrArg obw (isRec_shc B ns [] cv)
  rw [ir] at xt6
  have xt14 : x14.Xt B (obw (blockIsRec (B.shc ns cv))) := xt6.move hp6.tab g14 (fun q hq => ⟨hq.xt.1, hq.xt.2.1⟩) fun b ⟨i, hi, e⟩ => by
    refine ⟨fun k => (CvC.ph (pl := pl) hnt ⟨i, hi, e⟩) (.inl k), fun ⟨j, hj, e'⟩ => ?_⟩
    have := hT.nrl; omega
  refine hQ s14 x14 F3 cv tv p x8.top s0 ?_ ⟨⟨h14, c13.move b8 l14 (fun q hq k => by unfold CsZ QsW at hq; unfold NcZ at k; rcases k with rfl | rfl | rfl | rfl <;> (revert hq; decide)), h14.ql hes, ?_, xt14.al.als x14, ?_⟩, xt14, ?_, fun n t h4 h5 h8 => (f11 n t h8).trans (hF2 n t h4 h5)⟩
    ⟨n2.nd, n1.nd, bt, bf, r11, r12⟩ fun m hm => ?_
  · refine (xl6.mono (Nat.zero_le _) fun q hq => ?_).trans (g14.le.mono (Nat.le_refl _) fun q hq => ?_) (Nat.le_refl _)
    · rcases hq with hq | rfl | rfl
      · exact .inl hq
      · right; decide
      · right; decide
    · rcases hq with hq | hq
      · exact hq.ck
      · right; unfold TbA at hq; omega
  · rw [cl14 (by unfold Pst; decide) (by unfold TbA; decide) (by unfold CsZ QsW; decide)]; exact l14.lt.le.lv v13
  · rw [cl14 (by unfold Pst; decide) (by unfold TbA; decide) (by unfold CsZ QsW; decide)]; exact i13
  · exact (g14.cel (by unfold Pst; decide) (by unfold TbA; decide) fun z => z.xt.2.2.2 rfl).trans z6
  · obtain ⟨m13, mb⟩ := m14 m hm
    obtain ⟨p0, p10, p11, p12⟩ := pr13 m m13
    obtain ⟨-, k1, k2⟩ := m11 m p11
    exact ⟨p0, (m10 m p10).2, k1, k2, (m12 m p12).2, mb⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.ckFst
