import ConPanqueque.Lift.Trial.BkHu

/-!
# Trial: a member's class

**`Kx.clsMb`**: the branch of `ind_block_classes` for a member of the block.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The constructors carry the block's level parameters. -/
theorem ctv_lps {B : BlE} (h : ∀ c ∈ B.cts, c.lps = B.lps) {j : Nat} (hj : j < B.cts.length) : (B.ctv j).1.levelParams = B.lps := by
  have e : B.ctv j = B.cts[j].cv := by unfold BlE.ctv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [e]; exact h _ (List.getElem_mem hj)

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat} {s0 : Level}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **A class of a member.**  `r` is the state after the reading, `x` the state now; the first words of the row `a` are written; `sn` are the counts. -/
theorem Kx.clsMb {r : Kx V G g0 s} (h : r.Pvs pl B ns F cv tv p cap es b s0) {f : Name → Option ConstantInfo} {x : Kx V G g0 s'} (rx : r.Le r.top ClcZ x) {a : W} (h8 : a.toNat % 8 = 0) (har : r.top ≤ a.toNat)
    {lo hi : Nat} (hlr : r.top ≤ lo) (hla : lo ≤ a.toNat) (hhi : hi ≤ x.top) (hh8 : hi % 8 = 0)
    {iw uw dw : W} {I : Name} {us : List Level} {ds : List Expr} (hc : r.Nm iw I) (hu : r.Ls uw us) (hd : r.Ts dw ds) (hdl : ds.length < 2 ^ 30)
    {j : Nat} (h0 : ld32 C s'.mem (a + 0) = some iw) (h4 : ld32 C s'.mem (a + 4) = some uw) (h60 : ld32 C s'.mem (a + 60) = some (nw j)) {t : Nat} (hm : B.names.findIdx? (· == I) = some t)
    {sn : W} {g : Nat → W} (hsn : x.Wa sn (B.tys.length + 1) g) (hs8 : sn.toNat % 8 = 0) (has : a.toNat + 128 ≤ sn.toNat) (hsh : sn.toNat + 4 * (B.tys.length + 1) ≤ hi) {gn : Nat} (hgt : g t = nw gn) (hgn : gn + 1 < 2 ^ 32)
    {cw sw msw nsw ncw okw : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s2 (y : Kx V G g0 s2) M, x.Le a.toNat QsW y → x.Frd (fun b => a.toNat ≤ b ∧ b < hi) s2 → y.MsO (MsH lo hi) a M j → M.member = some t → MjOk G.env B.np B.tys.length M → y.Wa sn (B.tys.length + 1) (fun i => if i = t then nw (gn + 1) else g i) → (∀ m, y.P m → x.P m ∧ MjK G.env m.M B ns cv tv es s0 f ⟨I, us, ds⟩ M) →
      Q (.norm [nw ds.length, dw, uw, iw, a, cw, sw, sn, msw, nsw, ncw, okw, nw B.tys.length, nw B.np]) s2) :
    wp ((fun (x : List W) (w : W) => PM.ev (fun s => ld64 C s.mem 292057776184) fun v => if x.getD 2 0 ≠ v then PM.throw (nm [69, 114, 114]) 18 else if x.getD 0 0 ≠ x.getD 13 0 then PM.throw (nm [69, 114, 114]) 18 else PM.ev (fun x => ld64 C x.mem 292057776280) fun v => PM.popS (fun vs => vs.tail.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 16 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 4 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat))) fun v_12 => if v ≠ v_12 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: v :: w :: x)).seqS fun x => PM.ev (fun s => ld32 C s.mem (292058824704 + (x.getD 2 0 - 1) <<< (6 : Nat) + 56)) fun y => PM.ev (fun x_1 => ld32 C x_1.mem (292058824704 + (x.getD 2 0 - 1) <<< (6 : Nat) + 60)) fun v => PM.popS (fun vs => vs.tail.tail) ((Nm.l_xalloc C ((v + 1) <<< (4 : Nat))).call (fun w => PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun x => ld32 C x.mem (292066164736 + v <<< (6 : Nat) + 0)) fun v_12 => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat)) v_12) (PM.ev (fun x => ld32 C x.mem (292066164736 + v <<< (6 : Nat) + 4)) fun v_13 => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 4) v_13) (PM.ev (fun x => ld32 C x.mem (292066164736 + v <<< (6 : Nat) + 8)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 8) v) (PM.ev (fun x => ld64 C x.mem 292057776176) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 12) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))))) (0 :: w :: v :: (292326211584 + y <<< (2 : Nat)) :: x)).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 11 0 + 8) (x.getD 5 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 16) (x.getD 20 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 20) (x.getD 20 0)) (PM.ev (fun x_1 => ld32 C x_1.mem (292058824704 + (x.getD 6 0 - 1) <<< (6 : Nat) + 12)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 24) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 28) (x.getD 6 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 11 0 + 32) (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 40) (x.getD 2 0)) (PM.ev (fun s => ld32 C s.mem (x.getD 14 0 + (x.getD 6 0 - 1) <<< (2 : Nat))) fun y => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 14 0 + (x.getD 6 0 - 1) <<< (2 : Nat)) (y + 1)) (PM.pure (SR.norm x))))))))))) PM.throw))) [nw ds.length, dw, uw, iw, a, cw, sw, sn, msw, nsw, ncw, okw, nw B.tys.length, nw B.np] (nw (t + 1))) Q X s' := by
  have x8 := x.t8; have hxt := x.th; have rl := r.tl
  have hnt := h.ph.ph.tab.ntl
  have hnc := h.ph.ph.tab.ncl
  have hnp := h.nc.np
  have hbd := h.ph.ph.bd
  have hNl : B.names.length = B.tys.length := List.length_map ..
  have hti : t < B.tys.length := by have := find_lt hm; omega
  obtain ⟨R, hop⟩ := h.nc.op
  obtain ⟨htl, htc⟩ := opn_vars hop
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have hP := h.cl rx
  -- the levels and the number of parameters
  refine wp_ev (dm _ _ (by decide)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => ?_)
  have hus : us = B.lps.map .param := (Kx.Lz.iff x (rx.lvs hu).lz hP.ph.ph.lps.lsv.lz).1 (Classical.not_not.1 q1)
  have hdn : ds.length = B.np := nw_inj32 (by omega) (by omega) (Classical.not_not.1 q2)
  obtain ⟨pv, pv1, pv2, pv3⟩ := h.nc.pr
  obtain ⟨pv', pv1', pv2', pv3'⟩ := hP.nc.pr
  have epv : pv = pv' := by
    rw [← pv1, ← pv1']; exact (rx.ps _ (by unfold Pst; decide) fun z => z.sep.2.2.2.1 (by decide)).symm
  subst epv
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some pv1')) (wp_popS (wp_seqS ?_))
  refine x.eqWs (l := [pv, nw (t + 1), nw ds.length, dw, uw, iw, a, cw, sw, sn, msw, nsw, ncw, okw, nw B.tys.length, nw B.np]) 15 3 0 (rx.ts hd (Nat.le_refl _)) pv3' (by omega) (by omega) (by rw [htl]; rfl) rfl rfl fun s1 y y1 y2 hds => ?_
  show wp _ _ _ _
  subst hds
  -- the member's constructors
  have ry := rx.trans (y1 x.top).no rx.top
  have hPy := h.cl ry
  have et : (nw (t + 1) - 1 : W) = nw t := nw_subI (i := t + 1) (j := 1) (by omega) (by omega)
  have eT : ∀ o : W, (292058824704 : W) + nw t <<< (6 : Nat) + o = rwT t + o := fun _ => rfl
  refine wp_ev (a := nw (pl + gpo B.gm B.cts.length t)) (by show ld32 C _ (292058824704 + (nw (t + 1) - 1) <<< (6 : Nat) + 56) = _; rw [et]; exact hPy.ph.ph.of t hti) ?_
  refine wp_ev (a := nw (gpu B.gm B.cts.length t).length) (by show ld32 C _ (292058824704 + (nw (t + 1) - 1) <<< (6 : Nat) + 60) = _; rw [et]; exact hPy.ph.ph.ln t hti) ?_
  have hgl : (gpu B.gm B.cts.length t).length ≤ B.cts.length := Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  refine wp_popS (wp_call ((y.dec.room16L (n := (gpu B.gm B.cts.length t).length) (by omega)).imp (fun cd s2 ⟨z, z1, z2, z3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q))
  have z2 : cd.toNat = y.top := z2
  have z3 : y.top + 16 * ((gpu B.gm B.cts.length t).length + 1) ≤ z.top := z3
  have yz : y.Le y.top NoW z := y.le_dec.trans z1 (Nat.le_refl _)
  have y8 := y.t8; have yzt := yz.top
  refine hPy.ph.ph.mbDescs hti yz z2 (by omega) (l := [nw ds.length, pv, nw (t + 1), nw ds.length, dw, uw, iw, a, cw, sw, sn, msw, nsw, ncw, okw, nw B.tys.length, nw B.np]) fun s3 k k1 k2 k3 => ?_
  have xk : x.Le x.top NoW k := (y1 x.top).trans k1 (by omega)
  have rk := rx.trans xk.no rx.top
  have hPk := h.cl rk
  have hkt := k.th
  have hll : ((gpu B.gm B.cts.length t).map B.ctv).length = (gpu B.gm B.cts.length t).length := List.length_map ..
  -- the row
  have dA : ∀ q : W, q.toNat % 8 = 0 → a.toNat ≤ q.toNat → q.toNat < a.toNat + 128 → C.dom q = true := fun q q8 q1 q2 => G.hA q q8 (by omega) (by omega)
  obtain ⟨m1, p1, m2, p2, m3, p3, fr3, m4, p4, m5, p5, m6, p6, m7, p7, fr, ⟨t0, t4, t60⟩, t8, t16, t20, t24, t28, t32, t40⟩ := rowB7 (C := C) s3.mem h8 dA (by omega) pv (nw B.np) (nw B.np) (nw (ns.getD t 0)) (nw (t + 1)) cd (nw (gpu B.gm B.cts.length t).length)
  have hni := h.ph.ph.il t hti
  have r12 : ld32 C m3 (292058824704 + (nw (t + 1) - 1) <<< (6 : Nat) + 12) = some (nw (ns.getD t 0)) := by
    rw [et]
    refine (ld32_congr ?_ (fr3 _ ?_)).trans (hPk.ph.ph.ix t hti)
    · show (rwT t + 12).toNat % 4 = 0; rw [rw_at (by decide) (by omega) (by decide)]; show (292058824704 + 64 * t + 12) % 4 = 0; omega
    · right
      have e2 := align8_toNat (rwT t + 12)
      have e3 : (rwT t + 12).toNat = 292058824704 + 64 * t + 12 := rw_at (by decide) (by omega) (by decide)
      show _ ≤ (align8 (rwT t + 12)).toNat; omega
  show wp _ _ _ _
  refine wp_upd p1 (wp_upd p2 (wp_upd p3 (wp_ev r12 (wp_upd p4 (wp_upd p5 (wp_upd p6 (wp_upd p7 ?_)))))))
  obtain ⟨o, l1, l2, l3⟩ := k.row128 h8 (by omega) (by omega) fr
  have lk : ∀ n : Nat, n < 2 ^ 32 → lo32 (nw n) = nw n := fun n hn => lo32_of (by rw [nw_toNat hn]; exact hn)
  have xl : x.Le a.toNat NoW o := (xk.mono (by omega) fun _ q => q).trans l1 (Nat.le_refl _)
  have hFx : x.Frd (fun b => a.toNat ≤ b ∧ b < a.toNat + 128) (⟨m7, s3.clock, s3.ffi⟩ : St σ) := (xk.frd (Nat.le_refl _)).trans l3 xk.top
  have rl' : r.Le r.top ClcZ o := rx.trans xl.no har
  -- the count
  have hwo : o.Wa sn (B.tys.length + 1) g := hFx.wa xl hsn fun b b1 _ b3 => by omega
  have esn : ∀ q : W, q = nw t → sn + q <<< (2 : Nat) = ad4 sn t := fun _ e => by rw [e]; rfl
  refine wp_ev (a := nw gn) (by show ld32 C _ (sn + (nw (t + 1) - 1) <<< (2 : Nat)) = _; rw [esn _ et, ← hgt]; exact hwo.rd t (by omega)) ?_
  obtain ⟨m8, p8, f8, v, v1, v2, v3⟩ := Kx.Wa.put hwo (j := t) (by omega) (v := nw (gn + 1)) (by rw [nw_toNat hgn]; exact hgn)
  refine wp_upd (by show ConPanqueque.Lift.st32 C _ (sn + (nw (t + 1) - 1) <<< (2 : Nat)) (nw gn + 1) = _; rw [esn _ et, show nw gn + 1 = nw (gn + 1) by rw [← nwA]; rfl]; exact p8) (wp_pure ?_)
  have hsnt : (ad4 sn t).toNat = sn.toNat + 4 * t := ad4_toNat (by omega)
  have ov : o.Le sn.toNat NoW v := (v1 NoW).mono (by omega) fun _ q => q
  have xv : x.Le a.toNat NoW v := xl.trans ov (by omega)
  have hFo : o.Frd (fun b => sn.toNat ≤ b ∧ b < sn.toNat + 4 * (B.tys.length + 1)) (⟨m8, s3.clock, s3.ffi⟩ : St σ) := fun b b4 _ _ b3 => f8 b b4 fun e => b3 (by subst e; omega)
  have hD : o.Dsc cd ((gpu B.gm B.cts.length t).map B.ctv) := Kx.Dsc.keep l1 k3 (by omega) (by omega) (by omega) fun b b4 b1 b2 => l3 b b4 (by omega) (by omega) fun q => by omega
  have hM : o.MsO (MsH lo hi) a { ind := I, lvls := B.lps.map .param, ds := ds, nPc := B.np, nIdx := ns.getD t 0, ctors := (gpu B.gm B.cts.length t).map B.ctv, member := some t, pfvs := ds } j := by
    have row : ∀ i : W, i.toNat < 128 → i.toNat % 4 = 0 → ld32 C s3.mem (a + i) = ld32 C s'.mem (a + i) := fun i hi h4 => by
      have e1 := row_off (a := a) (by omega) i hi
      exact xk.hw (Nat.le_refl _) (by omega) (by omega) (by omega)
    refine ⟨⟨iw, t0.trans ((row 0 (by decide) (by decide)).trans h0), rl'.nm hc⟩, ⟨uw, t4.trans ((row 4 (by decide) (by decide)).trans h4), hus ▸ rl'.lvs hu⟩, ?_, ⟨by rw [t16, lk _ (by omega), hdn], by show ds.length < _; omega⟩,
      ⟨by rw [t20, lk _ (by omega)], by show B.np < _; omega⟩, ⟨by rw [t24, lk _ (by omega)], by show ns.getD t 0 < _; omega⟩, by rw [t28, lk _ (by omega)]; rfl, ?_, ⟨by rw [t40, lk _ (by omega)]; show _ = some (nw (List.map _ _).length); rw [hll], by show (List.map _ _).length < _; omega⟩, t60.trans ((row 60 (by decide) (by decide)).trans h60)⟩
    · show Avd _ (m7 (a + 8)).toNat _ ∧ o.Ts (m7 (a + 8)) _
      rw [t8]
      refine ⟨fun b b1 b2 b3 => ?_, rl'.ts pv3 (Nat.le_refl _)⟩
      have b2 : b < pv.toNat + 4 * ds.length := b2
      have := pv3.bd (by omega : 0 < ds.length)
      unfold MsH at b3; omega
    · show (Avd _ (m7 (a + 32)).toNat _ ∧ (m7 (a + 32)).toNat % 8 = 0 ∧ 283467841536 ≤ (m7 (a + 32)).toNat ∧ (m7 (a + 32)).toNat + 16 * (List.map _ _).length ≤ o.top) ∧ o.Dsc (m7 (a + 32)) _
      rw [t32, hll]
      exact ⟨⟨fun b b1 _ b3 => by unfold MsH at b3; omega, by omega, by omega, by omega⟩, hD⟩
  have hot : x.top ≤ o.top := by omega
  refine hQ _ v { ind := I, lvls := B.lps.map .param, ds := ds, nPc := B.np, nIdx := ns.getD t 0, ctors := (gpu B.gm B.cts.length t).map B.ctv, member := some t, pfvs := ds } xv.no ((hFx.mono fun b q => ⟨q.1, by omega⟩).trans (hFo.mono fun b q => ⟨by omega, by omega⟩) hot) ?_ rfl ⟨fun t' e => by have e : some t = some t' := e; obtain rfl := Option.some.inj e; exact hti, fun e => by have e : some t = none := e; exact (nomatch e), htc, fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      have hj := List.mem_range.1 (List.mem_filter.1 hj).1
      show (B.lps.map Level.param).length = (B.ctv j).1.levelParams.length
      rw [List.length_map]; exact congrArg List.length (ctv_lps hP.ph.ph.eC hj).symm⟩ v3 fun m hmm => ⟨xv.p m hmm, fun fe ps _ _ _ _ => ?_⟩
  · exact hM.keep ov hFo (fun b q => ⟨by omega, by omega⟩) h8 (by omega) fun q q8 q1 q2 => ov.ar q (by unfold Arn; omega) (by omega)
  subst hus
  have hN : ((B.shc ns cv).withSort s0).memberNames = B.names := BlE.shc_names ns cv
  have hmem : ((B.shc ns cv).withSort s0).members[t]? = some (B.mbr ns t (cvZ cv t)) := by
    show ((List.range B.tys.length).map _)[t]? = _
    rw [List.getElem?_map, List.getElem?_range hti]; rfl
  have := majMember (ops := semOps V G.env m.M s0) (fe := fe) (p := (B.shc ns cv).withSort s0) (tv := ds) (I := I) (by rw [hN]; exact hm) hmem htl
  have eg : (B.mbr ns t (cvZ cv t)).ctors = (gpu B.gm B.cts.length t).map B.ctv := by show (B.grp t).map B.ctv = _; rw [BlE.grp_eq hti]
  have hL : ((B.shc ns cv).withSort s0).lps = B.lps := BlE.lps0 h.ph.ph.nt0 ns cv s0
  rw [eg, hL] at this
  exact this
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.clsMb
