import ConPanqueque.Lift.Checker.CkA
import ConPanqueque.Lift.Checker.CkGo
import ConPanqueque.Lift.Checker.BkHx
import ConPanqueque.Lift.Checker.BkHf
import ConPanqueque.Lift.Checker.BkHy
import ConPanqueque.Lift.Checker.BkMg
import ConPanqueque.Lift.Checker.BkIs
import ConPanqueque.Lift.Checker.BkKz
import ConPanqueque.Lift.Checker.BkKy
import ConPanqueque.Lift.Checker.BkMa
import ConPanqueque.Lift.Checker.BkMi
import ConPanqueque.Lift.Checker.BkMm
import ConPanqueque.Lift.Checker.RawE

/-!
# the second half of `ind_check_block`

**`Kx.ckSnd`**: the classes, the walk, the recursors, the stream's rules and the preparation; what is left for `ind_install` is in `CkS`, `CkD` and `Kx.PrS`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem PuZ.nia {q : W} (h : PuZ q) : ¬ IaW q := by
  rcases h with (rfl | rfl) | h
  · rintro (k | k | k)
    · have := ownIa k; revert this; decide
    · revert k; decide
    · revert k; decide
  · rintro (k | k | k)
    · have := ownIa k; revert this; decide
    · revert k; decide
    · revert k; decide
  · exact (FsZ.im h).xt.1

theorem PvZ.ck {q : W} (h : PvZ q) : CkZ q := by
  right
  rcases h with h | h
  · have := h.num; omega
  · obtain rfl : q = _ := h
    decide

theorem ClbZ.ck {q : W} (h : ClbZ q) : CkZ q := by
  right
  rcases h with (h | rfl) | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : q = _ := h
    decide
  all_goals decide

theorem PuZ.ck {q : W} (h : PuZ q) : CkZ q := (FsZ.pu h).ck

theorem GzZ.ck {q : W} (h : GzZ q) : CkZ q := by
  rcases h with (h | h) | h | h
  · have := h.num; right; omega
  · exact .inl h
  · exact (FsZ.cs h).ck
  · exact PuZ.ck (.inl h)

theorem envX_fnd {env env' : Env} (h : ∀ n ci, env.find? n = some ci → env'.find? n = some ci) (h' : ∀ n, env.find? n = none → ∀ ci, env'.find? n = some ci → ∃ cv caps, ci = .indInfo cv caps) : FndX env (mkFEnv env').find? := by
  have e : (mkFEnv env').find? = env'.find? := mkFEnv_find?_fun env'
  rw [e]; exact ⟨h, h'⟩

section
variable {env : Env} {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level}

/-- **The formers' environment** adds type formers only. -/
theorem ckF_fnd (h : CkAp env B) : FndX env (ckF env B ns cv s0) := by
  have nd : ((blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0))).map (·.name)).Nodup := by rw [fmL_names rfl]; exact h.ndN
  have fr : ∀ ci ∈ blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)), env.find? ci.name = none := fun ci hc => by
    obtain ⟨i, hi, rfl⟩ := (fmL_mem rfl _).1 hc; exact h.frT i hi
  refine envX_fnd (fun n ci q => NM.L2.EnvLe.push fr n ci q) fun n hn ci q => ?_
  by_cases c : n ∈ (blockFormers (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0))).map (·.name)
  · obtain ⟨c', h1, rfl⟩ := List.mem_map.1 c
    unfold ckI at q
    rw [NM.L2.push_new nd h1] at q
    obtain rfl := Option.some.inj q
    obtain ⟨i, hi, rfl⟩ := (fmL_mem rfl _).1 h1
    exact ⟨_, _, rfl⟩
  · unfold ckI at q
    rw [NM.L2.push_old c, hn] at q; exact nomatch q
end

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {b : Nat} {s0 : Level} {cap : Nat} {es : List QE}

/-- The state of the walk stays when no word that it reads is written. -/
theorem Kx.Pvs.lz {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Pvs pl B ns F cv tv p cap es b s0) {Z : W → Prop} (hl : x.Le x.top Z y)
    (hZ : ∀ q, Z q → (¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q) ∧ ¬ NcZ q ∧ ¬ IaW q ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776384) ∧ q ≠ 292057776672 ∧ q ≠ 292057776680) : y.Pvs pl B ns F cv tv p cap es b s0 := by
  have c1 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776384 → s'.mem q = s.mem q := fun q hq => hl.ps q (by unfold Pst; omega) fun z => (hZ q z).2.2.2.1 hq
  have c2 : s'.mem 292057776672 = s.mem 292057776672 := hl.ps _ (by unfold Pst; decide) fun z => (hZ _ z).2.2.2.2.1 rfl
  have c3 : s'.mem 292057776680 = s.mem 292057776680 := hl.ps _ (by unfold Pst; decide) fun z => (hZ _ z).2.2.2.2.2 rfl
  refine ⟨h.ph.le hl fun q z => (hZ q z).1, h.nc.move h.ph.mp.b8 ((hl.lt (S := NoW) fun q z => (hZ q z).1.2.2.1).lw (Nat.le_refl _)) fun q z => (hZ q z).2.1, ?_, ?_, hl.als (fun q z => (hZ q z).2.2.1) h.al, (c1 _ (by decide)).trans h.ip⟩
  · unfold QlK; rw [c2, c3, c1 _ (by decide), c1 _ (by decide)]; exact h.ql
  · rw [c1 _ (by decide)]; exact hl.lv h.st

/-- The generated terms stay when the memory is the same. -/
theorem Kx.GnO.same {x : Kx V G g0 s} {y : Kx V G g0 s'} {Ms : List TargetMajor} {cls : List Nat} {Er : Nat → Expr} {Rl : Nat → Nat → Expr} (h : x.GnO B Ms cls Er Rl) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (e : s'.mem = s.mem) : y.GnO B Ms cls Er Rl := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨w, w1, w2⟩ := h.ty r hr
    exact ⟨w, by rw [e]; exact w1, hl.den w2⟩
  · obtain ⟨h1, h2, h3⟩ := h.ru r hr
    refine ⟨by rw [e]; exact h1, h2, fun j hj => ?_⟩
    obtain ⟨w, w1, w2⟩ := h3 j hj
    exact ⟨w, by rw [e]; exact w1, hl.den w2⟩

/-- What `ind_prep` leaves of a member shows its projections' bodies. -/
theorem Kx.MbR.tbs {x : Kx V G g0 s} {P : BlockShape} {ir : Bool} {i : Nat} (h : x.MbR B ns cv P ir i) : (P.flagsAt i).hasProjections = false ∨ ∀ c, (B.mbr ns i (cvZ cv i)).structCtor? = some c → (structProjBodies (B.tv i).name B.np c.2 c.1.type).isSome = true := by
  rcases h.2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, j, hj, hi, bs, h1, h2, -, -⟩
  · exact .inl h1
  · exact .inr fun c hc => by rw [h1] at hc; exact nomatch hc
  · refine .inr fun c hc => ?_
    have e : (B.mbr ns i (cvZ cv i)).ctors = [B.ctv j] := by
      show (B.grp i).map B.ctv = _
      rw [BlE.grp_eq hi, h1]; rfl
    unfold MemberShape.structCtor? at hc
    rw [e] at hc
    dsimp only at hc
    split at hc
    · obtain rfl := Option.some.inj hc
      rw [B.tv_at hi, B.ctv_at hj]
      show (structProjBodies B.tys[i].nm B.np B.cts[j].nf B.cts[j].ty).isSome = true
      rw [h2]; rfl
    · exact nomatch hc

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The second half**, up to the installation. -/
theorem Kx.ckSnd (x : Kx V G g0 s) (h : x.CkA pl B ns F cv tv p b s0) (hp : CkAp G.env B) (Y : Gy G) (hfv : ∀ r ∈ B.rcs, r.ty.hasFvar = false) (hr0 : 0 < B.rcs.length) {Q : W → St σ → Prop}
    (hQ : ∀ s1 (y : Kx V G g0 s1) sl0 sl cls Ms st0 st fl n Er Rl, x.Le x.top CkZ y → CkS G.env B ns cv tv s0 cls Ms n Er →
      (∀ m, y.P m → x.P m ∧ (CkAd G.env m.M B ns cv s0 → CkD V G.env m.M B ns cv tv s0 sl0 sl cls Ms st0 st fl n Er Rl)) → y.Phb pl B ns → y.PrS B ns cv (ckP B ns cv s0) (blockIsRec (ckP B ns cv s0)) →
      AlsR C s1.mem y.Q.fs.atoms.name G.env → (∃ F, y.Im F) → y.Nt → wp (((Fd C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 114, 101, 97, 100, 115]) []).call (fun _ => PM.pure (SR.norm [nw B.tys.length])) PM.throw).seqS fun x => ((Nm.l_ind_install C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun _ => PM.pure (SR.retv 0)) (retQ Q) X s1) :
    wp (ckT1 C [nw B.tys.length]) (retQ Q) X s := by
  have hT := h.pv.ph.ph.tab
  have hnt := hT.ntl; have hnc := hT.ncl; have hnr := hT.nrl; have hnp := h.pv.nc.np
  have hnt0 := h.pv.ph.ph.nt0
  have hF := ckF_fnd (ns := ns) (cv := cv) (s0 := s0) hp
  have hln : B.names.length = B.tys.length := List.length_map _
  have hte : B.tes.length = B.tys.length := List.length_map _
  have hcl : ∀ c ∈ B.dsF, c.1.type.looseBVarsBounded 0 = true := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, hi, hj⟩ := List.mem_flatMap.1 hj
    have hi := List.mem_range.1 hi
    exact (hp.csC i hi j (by rw [BlE.grp_eq hi]; exact hj)).cl
  unfold ckT1
  -- the classes
  refine wp_seqS ?_
  rw [Fd_ind_block_classes G.hctx]
  have d0 := x.le_dec (k := x.top) (Z := NoW)
  refine wp_call ((Kx.blkClasses (h.pv.no d0) Y hF hr0 hfv).imp (fun _ s1 ⟨x1, l1, sl0, sl, cls, Ms, t1, c1, m1⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl1 : x.Le x.top ClbZ x1 := d0.no.trans l1 (Nat.le_refl _)
  have v1 := h.pv.lz xl1 fun q z => z.sep
  have z1 : s1.mem 292057776440 = 0 := (xl1.ps _ (by unfold Pst; decide) (by unfold ClbZ ClcZ ClsZ QsW; decide)).trans h.ph
  -- the walk
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_block_positivity G.hctx]
  have d1 := x1.le_dec (k := x1.top) (Z := NoW)
  refine wp_call (((v1.no d1).positivity Y hF hcl z1 (H := fun _ => False) fun _ q => q.elim).imp (fun _ s2 ⟨x2, st0, fl, l2, v2, k2, f2, m2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl2 : x1.Le x1.top PvZ x2 := d1.no.trans l2 (Nat.le_refl _)
  have t2 := t1.keep xl2 (fun q q1 q2 => q2.elim (WkZ.cls q q1) fun e => by obtain rfl : q = _ := e; revert q1; unfold ClsZ; decide) (fun e => by
    rcases e with e | e
    · have := e.num; revert this; decide
    · revert e; unfold NfZ; decide)
  -- the classes' seeds
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_class_seeds G.hctx]
  have d2 := x2.le_dec (k := x2.top) (Z := NoW)
  have cz : ∀ q : W, ClsZ q → ¬ NoW q := fun _ _ q => q
  refine wp_call ((Kx.clsSeeds (v2.no d2) Y hF (H := fun _ => False) (fun _ q => q.elim) (k2.move d2 (Nat.le_refl _) fun _ q => q.elim) (t2.keep d2 cz fun q => q)).imp (fun _ s3 ⟨x3, st, l3, k3, m3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl3 : x2.Le x2.top (WkZ psB) x3 := d2.no.trans l3 (Nat.le_refl _)
  have v3 := v2.move (xl3.mono (Nat.le_refl _) fun _ => .inl)
  have t3 := t2.keep xl3 WkZ.cls fun e => by have := e.num; revert this; decide
  have f3 : s3.mem 292057776416 = nfW fl := (xl3.ps _ (by unfold Pst; decide) fun e => by have := e.num; revert this; decide).trans f2
  -- the words that no phase of this half writes
  have ll3 : x.Le x.top (fun q => ClbZ q ∨ PvZ q) x3 := ((xl1.mono (Nat.le_refl _) fun _ => .inl).trans (xl2.mono (Nat.le_refl _) fun _ => .inr) xl1.top).trans (xl3.mono (Nat.le_refl _) fun _ q => .inr (.inl q)) (Nat.le_trans xl1.top xl2.top)
  have sp : ∀ q, ClbZ q ∨ PvZ q → (¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q) ∧ ¬ NcZ q ∧ ¬ IaW q ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776384) ∧ q ≠ 292057776672 ∧ q ≠ 292057776680 := fun q z => z.elim (·.sep) (·.sep)
  have u3 := h.xt.le hT ll3 fun q z => ⟨(sp q z).2.2.1, fun e => (sp q z).2.2.2.1 (by subst e; decide), (sp q z).1.2.2.1⟩
  -- the flags
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_flags_check G.hctx]
  have d3 := x3.le_dec (k := x3.top) (Z := NoW)
  have hP3 : (ckP B ns cv s0) = (B.shc ns cv).withSort s0 := rfl
  have ob : ∀ b : Bool, obw b = if b = true then 1 else 0 := fun _ => rfl
  obtain ⟨hi3, -, ms3⟩ := t3.ms
  have hml : Ms.length ≤ 2 ^ 25 := by
    have := ms3.2.1; have := ms3.2.2.1; have := x3.th; omega
  have hmb : ∀ M ∈ Ms, ∀ t, M.member = some t → t < 2 ^ 31 := fun M hM t ht => by have := (t3.ok M hM).1 t ht; omega
  have w3 := v3.no d3
  refine wp_call ((w3.ph.ph.phb.flagsChk (ir := blockIsRec (B.shc ns cv)) (u3.ir.trans (ob _)) v3.ip w3.st (d3.msT (Nat.le_refl _) ms3) hml (t3.cr.nc.trans (by rw [t3.len])) hmb cv (hasProj := fun n => (G.env.findTable? n).isSome) fun _ _ _ q => q).imp
    (fun _ s4 ⟨x4, l4, e4, q4, flg⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl4 : x3.Le x3.top NoW x4 := d3.trans (l4 _) (Nat.le_refl _)
  have v4 := v3.no xl4
  have t4 := t3.keep xl4 cz fun q => q
  -- the sorts of the indices
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_block_idx_sorts G.hctx]
  have d4 := x4.le_dec (k := x4.top) (Z := NoW)
  have w4 := v4.no d4
  refine wp_call ((w4.ph.idxSorts w4.ql Y w4.st).imp (fun _ s5 ⟨x5, l5, h5, _, m5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl5 : x4.Le x4.top QsW x5 := d4.no.trans l5 (Nat.le_refl _)
  -- the constructors join
  refine show wp _ _ _ _ from wp_seqS ?_
  have d5 := x5.le_dec (k := x5.top) (Z := NoW)
  refine wp_call ((x5.dec.pushCtors (h5.ph.no d5) (by omega)).imp (fun _ s6 ⟨x6, F6, p6, cap6, l6, h6, f6, nwC⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl6 : x5.Le x5.top PuZ x6 := d5.no.trans l6 (Nat.le_refl _)
  -- is the block nested
  refine show wp _ _ _ _ from wp_seqS ?_
  have d6 := x6.le_dec (k := x6.top) (Z := NoW)
  have h6d := h6.no d6
  -- from the walk to here
  have l36 : x3.Le x3.top (fun q => QsW q ∨ PuZ q) x6 := ((xl4.mono (Nat.le_refl _) fun _ q => q.elim).trans (xl5.mono (Nat.le_refl _) fun _ => .inl) xl4.top).trans (xl6.mono (Nat.le_refl _) fun _ => .inr) (Nat.le_trans xl4.top xl5.top)
  have im0 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292058824704 → ¬ ImW q := fun q hq k => by have := ownIm k; omega
  have e6 : s6.mem 292057776416 = nfW fl := (l36.ps _ (by unfold Pst; decide) (by
    rintro (q | (q | q) | q)
    · revert q; unfold QsW; decide
    · revert q; decide
    · revert q; decide
    · exact im0 _ (by decide) q)).trans f3
  refine wp_call ((x6.dec.nestBit h6d.tab h6d.tg e6).imp (fun _ s7 ⟨x7, l7, q7, ne7⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl7 : x6.Le x6.top NsC x7 := d6.no.trans l7 (Nat.le_refl _)
  have l37 : x3.Le x3.top (fun q => (QsW q ∨ PuZ q) ∨ NsC q) x7 := (l36.mono (Nat.le_refl _) fun _ => .inl).trans (xl7.mono (Nat.le_refl _) fun _ => .inr) l36.top
  have l07 : x.Le x.top (fun q => (ClbZ q ∨ PvZ q) ∨ (QsW q ∨ PuZ q) ∨ NsC q) x7 := (ll3.mono (Nat.le_refl _) fun _ => .inl).trans (l37.mono (Nat.le_refl _) fun _ => .inr) ll3.top
  have s37 : ∀ q, (QsW q ∨ PuZ q) ∨ NsC q → ¬ TbA q ∧ ¬ TbC q ∧ ¬ IaW q ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776352) ∧ ¬ ClsZ q ∧ q ≠ 292057776472 ∧ (¬ WkZ psB q ∨ q = 292057776688 ∨ 293265735680 ≤ q.toNat) := fun q hq => by
    rcases hq with (rfl | (rfl | rfl) | hq) | rfl
    · refine ⟨by unfold TbA; decide, by unfold TbC; decide, fun k => ?_, by decide, by unfold ClsZ; decide, by decide, .inr (.inl rfl)⟩
      rcases k with k | k | k
      · have := ownIa k; revert this; decide
      · revert k; decide
      · revert k; decide
    · exact ⟨by unfold TbA; decide, by unfold TbC; decide, PuZ.nia (.inl (.inl rfl)), by decide, by unfold ClsZ; decide, by decide, .inl fun k => by have := k.num; revert this; decide⟩
    · exact ⟨by unfold TbA; decide, by unfold TbC; decide, PuZ.nia (.inl (.inr rfl)), by decide, by unfold ClsZ; decide, by decide, .inl fun k => by have := k.num; revert this; decide⟩
    · have hn := ownIm hq
      refine ⟨hq.ntb.1, hq.ntb.2, PuZ.nia (.inr hq), by omega, fun k => ?_, fun e => im0 _ (by subst e; decide) hq, .inl fun k => k.phw.2.1 hq⟩
      rcases k with rfl | rfl | rfl | rfl | rfl <;> exact im0 _ (by decide) hq
    · refine ⟨by unfold TbA; decide, by unfold TbC; decide, fun k => ?_, by decide, by unfold ClsZ; decide, by decide, .inl fun k => by have := k.num; revert this; decide⟩
      rcases k with k | k | k
      · have := ownIa k; revert this; decide
      · revert k; decide
      · revert k; decide
  have c37 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776352 → s7.mem q = s3.mem q := fun q hq => l37.ps q (by unfold Pst; omega) fun z => (s37 q z).2.2.2.1 hq
  have h7 : x7.Phs pl B ns F6 cv p6 cap6 (ckE B) := h6.le xl7 (Nat.le_refl _) fun q hq => by
    obtain rfl : q = _ := hq
    exact ⟨by unfold PhC TbC LpZ ElZ TlC; decide, im0 _ (by decide), by unfold TbA; decide⟩
  have nc7 := v3.nc.move v3.ph.mp.b8 ((l37.lt (S := NoW) fun q z => (s37 q z).1).lw (Nat.le_refl _)) fun q z k => (s37 q z).2.2.2.1 (by rcases k with rfl | rfl | rfl | rfl <;> decide)
  have t7 := t3.keep l37 (fun q k z => (s37 q z).2.2.2.2.1 k) fun z => (s37 _ z).2.2.2.2.2.1 rfl
  have k7 := k3.move l37 (Nat.le_refl _) fun q z => (s37 q z).2.2.2.2.2.2
  have u7 := u3.le v3.ph.ph.tab l37 fun q z => ⟨(s37 q z).2.2.1, fun e => (s37 q z).2.2.2.1 (by subst e; decide), (s37 q z).1⟩
  have i7 : s7.mem 292057776232 = if Level.isEquiv s0 .zero = true then 1 else 0 := (c37 _ (by decide)).trans v3.ip
  have so7 : x7.Lv (s7.mem 292057776224) s0 := by rw [c37 _ (by decide)]; exact l37.lv v3.st
  obtain ⟨R, opR⟩ := h.pv.nc.op
  obtain ⟨tds, htd, -⟩ := fvL_of opR
  have htl : tv.length = B.np := ConLeche.Verify.openPisAtFvars_length _ opR
  have ff6 : ∀ n t, t ≠ 4 → t ≠ 5 → t ≠ 8 → F6 n t = memF B.names n t := fun n t h4 h5 h8 => (f6 n t h8).trans (h.ff n t h4 h5 h8)
  have rs7 : x7.RcS B.names tv Ms (motPos sl) := by
    obtain ⟨a, a1, a2, -⟩ := v3.ph.mp.mn
    obtain ⟨hi, -, a3⟩ := t7.ms
    obtain ⟨a4, a5, -, a6⟩ := nc7.pr
    refine ⟨h7.s0, h7.im.mem fun n => ff6 n 1 (by decide) (by decide) (by decide), ⟨a, (c37 _ (by decide)).trans a1, .inr (l37.nma a2 (Nat.le_refl _))⟩, by rw [hln]; exact h7.tab.nt, ⟨hi, _, a3⟩, by rw [a5]; exact a6, nc7.pb, by rw [htl]; exact h7.tab.np, by omega⟩
  have g7 : x7.GnB pl B ns F6 cv p6 cap6 (ckE B) tv s0 x.top sl0 sl cls Ms (nsB B fl B.rcs.length) (fun _ => False) st [] psB := ⟨h7, rs7, t7, k7, so7, ne7, u7.rn, c1⟩
  have lnE : (ckE B).length < 2 ^ 27 := by
    show (B.tes ++ coE B _).length < _
    rw [List.length_append, coE_len (Nat.le_refl _), hte]
    have : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
    omega
  -- the generated recursors
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_gen_rec_check G.hctx]
  have d7 := x7.le_dec (k := x7.top) (Z := NoW)
  have n60 : x7.dec.NmC 292059873280 60 B.rcs.length fun r => (B.rcD r).lps := fun i hi => by
    obtain ⟨w, w1, w2⟩ := u7.n60 i hi
    refine ⟨w, w1, ?_⟩
    have e : (B.rcs.map (·.lps)).getD i [] = (B.rcD i).lps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      show B.rcs[i].lps = (B.rcs.getD i _).lps
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    show x7.dec.Nms w (B.rcD i).lps
    rw [← e]; exact d7.nms w2
  refine wp_call ((Kx.genRecChk (g7.no d7) Y (d7.nt u7.nt) n60 (fun n => ff6 n 6 (by decide) (by decide) (by decide)) (fun n => ff6 n 7 (by decide) (by decide) (by decide))
    (fun n c => (ff6 n _ (by omega) (by omega) (by omega)).trans (by unfold memF; rw [ite_eq_right (by omega)])) hp.ndN htd (by omega) hr0 lnE).imp
    (fun _ s8 ⟨x8, F8, p8, cap8, Er, Rl, ty, el, PB, PV, Yc, Ni, l8, g8, gt8, go8, cl8, pl8, nwR, ndR, ⟨_, pin8⟩, cvR, rcR, m8⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl8 : x7.Le x7.top GzZ x8 := d7.no.trans l8 (Nat.le_refl _)
  have c78 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776480 → s8.mem q = s7.mem q := fun q hq => xl8.ps q (by unfold Pst; omega) fun z => z.sep.2.2.2.2.2 hq
  have hcls : ∀ r, r < B.rcs.length → cls.getD r 0 < Ms.length := fun r hr => by
    have hr' : r < cls.length := by rw [c1]; exact hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr']; exact t7.clb _ (List.getElem_mem hr')
  -- the stream's `k`
  refine show wp _ _ _ _ from wp_seqS ?_
  have d8 := x8.le_dec (k := x8.top) (Z := NoW)
  have gd8 := gt8.mv d8 fun _ q => q.elim
  refine wp_call ((x8.dec.streamK (g8.no d8).ph.phb gd8.na.gs gd8.na.rc c1 hcls hmb ((c78 _ (by decide)).trans i7) cv).imp (fun _ s9 ⟨x9, l9, q9, e9, kk⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl9 : x8.Le x8.top NoW x9 := d8.trans l9 (Nat.le_refl _)
  have e9 : s9.mem = s8.mem := e9
  have g9 := g8.no xl9
  -- the stream's rules
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_stream_recs G.hctx]
  have d9 := x9.le_dec (k := x9.top) (Z := NoW)
  have x89 : x8.Le x8.top NoW x9.dec := xl9.trans d9 xl9.top
  have ru9 : x9.dec.RuS pl B ns F8 cv p8 cap8 (ckE B ++ rcE B Er B.rcs.length) Ms sl ty el PB cls PV B.names tv st.ctorNfs.toList Yc Ni Er Rl := by
    refine ⟨(g8.no x89).ph, gt8.mv x89 fun _ q => q.elim, go8.same x89 e9, ?_⟩
    obtain ⟨lpp, nlp, Lp, -, q⟩ := (g8.no x89).qb (r := B.rcs.length - 1) (by omega) (cl8.le (by omega) x89 fun _ q => q.elim)
    exact ⟨lpp, nlp, Lp, q⟩
  have hPB : PB.length < 2 ^ 28 := gt8.na.cp.lt
  refine wp_call ((x9.dec.streamRecs Y ru9 c1 hcls hmb (fun r hr => by rw [(rcR r hr).2.1]; omega) cv s0).imp (fun _ s10 ⟨x10, l10, m10⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl10 : x9.Le x9.top QsW x10 := d9.no.trans l10 (Nat.le_refl _)
  have b10 : x10.Phb pl B ns := g9.ph.phb.le xl10 fun q hq => by
    obtain rfl : q = _ := hq
    exact ⟨by unfold PhK TbC LpZ ElZ; decide, by unfold TbA; decide⟩
  have c10 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776480 → s10.mem q = s7.mem q := fun q hq => (xl10.ps q (by unfold Pst; omega) fun z => by
    obtain rfl : q = _ := z; revert hq; decide).trans ((congrFun e9 q).trans (c78 q hq))
  -- the preparation
  refine show wp _ _ _ _ from wp_seqS ?_
  rw [Fd_ind_prep G.hctx]
  have d10 := x10.le_dec (k := x10.top) (Z := NoW)
  refine wp_call (((b10.no d10).prep (cv := cv) (s0 := s0) (ir := blockIsRec (B.shc ns cv)) ((c10 _ (by decide)).trans i7) ((c10 _ (by decide)).trans (u7.ir.trans (ob _)))).imp (fun _ s11 ⟨x11, l11, prs⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xl11 : x10.Le x10.top PrA x11 := d10.no.trans l11 (Nat.le_refl _)
  -- together
  have l79 : x7.Le x7.top GzZ x9 := xl8.trans xl9.no xl8.top
  have l7b : x7.Le x7.top (fun q => (GzZ q ∨ QsW q) ∨ PrA q) x11 := ((l79.mono (Nat.le_refl _) fun _ => .inl).trans (xl10.mono (Nat.le_refl _) fun _ => .inr) l79.top |>.mono (Nat.le_refl _) fun _ => .inl).trans (xl11.mono (Nat.le_refl _) fun _ => .inr) (Nat.le_trans l79.top xl10.top)
  have nia : ∀ q, (GzZ q ∨ QsW q) ∨ PrA q → ¬ IaW q ∧ ¬ (q = 68719478624) := fun q hq => by
    have k : ¬ IaW q := by
      rcases hq with (hq | hq) | hq
      · have := hq.num
        rintro (k | rfl | k)
        · have := ownIa k; omega
        · revert this; decide
        · omega
      · obtain rfl : q = _ := hq
        rintro (k | k | k)
        · have := ownIa k; revert this; decide
        · revert k; decide
        · revert k; decide
      · unfold PrA at hq
        rintro (k | rfl | k)
        · have := ownIa k; omega
        · revert hq; decide
        · omega
    exact ⟨k, fun e => k (.inr (.inl e))⟩
  have al11 : AlsR C s11.mem x11.Q.fs.atoms.name G.env := by
    rw [l7b.q.name]; exact u7.al.move G.hA fun q hq => l7b.ps q hq.pst.1 fun z => (nia q z).1 hq
  have im11 : ∃ F, x11.Im F := ⟨F8, xl11.im (xl10.im g9.ph.im fun q hq => by
      obtain rfl : q = _ := hq
      exact im0 _ (by decide)) fun q hq k => by unfold PrA at hq; have := ownIm k; omega⟩
  have pm : ∀ m, x11.P m → x10.P m ∧ x8.P m ∧ x7.P m ∧ x5.P m ∧ x4.P m ∧ x3.P m ∧ x2.P m ∧ x1.P m := fun m hm => by
    have a10 := d10.p m (l11.p m hm)
    have a9 := d9.p m (m10 m a10).1
    have a8 := d8.p m (l9.p m a9)
    have a7 := d7.p m (m8 m a8).1
    have a5 := xl6.p m (xl7.p m a7)
    have a4 := d4.p m (m5 m a5).1
    have a3 := xl4.p m a4
    have a2 := d2.p m (m3 m a3).1
    exact ⟨a10, a8, a7, a5, a4, a3, a2, d1.p m (m2 m a2).1⟩
  refine hQ s11 x11 sl0 sl cls Ms st0 st fl PB.length Er Rl ?_ ?_ (fun m hm => ?_) (b10.pr xl11) prs al11 im11 (xl11.nt (xl10.nt (xl9.nt (xl8.nt u7.nt))))
  · refine (l07.mono (Nat.le_refl _) fun q hq => ?_).trans (l7b.mono (Nat.le_refl _) fun q hq => ?_) l07.top
    · rcases hq with (hq | hq) | (hq | hq) | hq
      · exact hq.ck
      · exact hq.ck
      · exact (FsZ.cs (.inr (.inr hq))).ck
      · exact hq.ck
      · obtain rfl : q = _ := hq
        right; decide
    · rcases hq with (hq | hq) | hq
      · exact hq.ck
      · exact (FsZ.cs (.inr (.inr hq))).ck
      · unfold PrA at hq; right; omega
  · exact
      { nt0 := hnt0, eT := h.pv.ph.ph.eT, eC := h.pv.ph.ph.eC, ndN := hp.ndN, ndC := hp.ndC, bt := hp.bt, bf := hp.bf, frT := hp.frT, frC := hp.frC, op := h.pv.nc.op, ins := h.pv.nc.ins
        nwC := nwC, nwR := nwR, ndR := ndR, cvR := cvR, rcR := rcR, kk := kk, clb := hcls, flg := flg, tbs := fun i hi => (prs.mb i hi).tbs, pin := pin8 }
  · obtain ⟨a10, a8, a7, a5, a4, a3, a2, a1⟩ := pm m hm
    refine ⟨d0.p m (m1 m a1).1, fun D => ?_⟩
    exact
      { red := D.red, res := D.res, inds := D.inds, cts := D.cts, clr := fun fe ps => (m1 m a1).2 fe ps, pos := (m2 m a2).2, sds := (m3 m a3).2, bnd := D.bnd, idx := (m5 m a5).2
        cvQ := (m8 m a8).2.1, gen := (m8 m a8).2.2, stm := (m10 m a10).2 }
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.ckSnd
