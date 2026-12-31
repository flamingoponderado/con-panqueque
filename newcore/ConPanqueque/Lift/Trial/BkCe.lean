import ConPanqueque.Lift.Trial.BkCc

/-!
# Trial: the end of one constructor in `nest_ctors`

**`Kx.CtS.rec`**: the parameters read back (at the first constructor), the recorded constructor, the row of the answer.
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

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 : St σ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The end of the constructor `i`.** -/
theorem Kx.CtS.endC {x : Kx V G g0 s0} {z : Kx V G g0 s} {A : CtP} (hB : x.CtB (C := C) (X := X) A) {ou ph mp di : W} {i : Nat} {os : List (List NestFieldKind × Expr)} (h : x.CtS z A ou ph mp di i os) (hi : i < A.cs.length) {st1 : NestState} (hK : z.Wks (A.Hx x.top) st1 A.l A.t)
    {c jj nd kp op cu fv fu cr ct lp nf dd dn : W} {ks : List NestFieldKind} {nds : List Expr} {cur : Expr} (hc : z.D c (closeTelescope nds A.hi cur)) (hk : z.KsA kp ks) (hkl : x.top + 16 * (A.cs.length + 1) ≤ kp.toNat) (hf : nf = nw ks.length) (hd : dd = A.cd + nw i <<< (4 : Nat))
    {Q : SR → St σ → Prop} (hQ : ∀ s' (y : Kx V G g0 s') dn' di', x.CtS y A ou ph mp di' (i + 1) (os ++ [(ks, closeTelescope nds A.hi cur)]) → y.Wks (A.Hx x.top) { st1 with ctorNfs := st1.ctorNfs.push (nestCtorNf A.ctx A.prog A.hi A.us A.ds (A.cs[i]).1 nds cur) } A.l A.t → (∀ m, y.P m → z.P m) →
      Q (SR.norm (c :: jj :: nd :: kp :: op :: cu :: fv :: fu :: cr :: ct :: lp :: nf :: dd :: nw (i + 1) :: dn' :: di' :: ph :: mp :: ou :: A.root :: A.ff :: A.pp :: nw A.prog.length :: nw A.hi :: A.uw :: A.dw :: nw A.ds.length :: A.gn :: nw A.names.length :: A.hp :: A.cd :: nw A.cs.length :: [])) s') :
    wp ((fun x : List W => PM.ev (fun x => ld64 C x.mem 292057776400) fun v => if 1048576 ≤ v then PM.throw (nm [69, 114, 114]) 11 else (PM.popS List.tail ((if x.getD 15 0 = 0 then ((Nm.l_xalloc C ((x.getD 26 0 + 1) <<< (2 : Nat))).call (fun w => PM.pure (SR.norm (v :: x.set 15 w))) PM.throw).seqS fun x => PM.popS List.tail ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 28 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 27 0 + x.getD 0 0 <<< (2 : Nat))) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 105, 109, 103]) [y, x.getD 23 0, x.getD 24 0]).call (fun w => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 17 0 + x.getD 0 0 <<< (2 : Nat)) w) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) PM.throw) (0 :: x)).seqS fun x => (Fd C Nm.prog (nm [105, 120, 95, 108, 105, 115, 116, 95, 110, 111, 100, 101]) [x.getD 17 0, x.getD 28 0]).call (fun w => PM.pure (SR.norm (x.set 16 w))) PM.throw) else PM.pure (SR.norm (v :: x))).seqS fun x => PM.popS List.tail ((Fd C Nm.prog (nm [110, 101, 115, 116, 95, 105, 109, 103]) [x.getD 1 0, x.getD 22 0, x.getD 23 0]).call (fun w => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 13 0)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat)) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 4) (x.getD 25 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 8) (x.getD 16 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 16) (x.getD 27 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 20) w) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 24) (x.getD 15 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 28) 0) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776400 (x.getD 0 0 + 1)) (PM.pure (SR.norm ((293198626816 + x.getD 0 0 <<< (5 : Nat)) :: x))))))))))) PM.throw))).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 18 0 + x.getD 13 0 <<< (4 : Nat)) (x.getD 3 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 18 0 + x.getD 13 0 <<< (4 : Nat) + 8) (x.getD 0 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 18 0 + x.getD 13 0 <<< (4 : Nat) + 12) (x.getD 11 0)) (PM.pure (SR.norm (x.set 13 (x.getD 13 0 + 1))))))) (c :: jj :: nd :: kp :: op :: cu :: fv :: fu :: cr :: ct :: lp :: nf :: dd :: nw i :: dn :: di :: ph :: mp :: ou :: A.root :: A.ff :: A.pp :: nw A.prog.length :: nw A.hi :: A.uw :: A.dw :: nw A.ds.length :: A.gn :: nw A.names.length :: A.hp :: A.cd :: nw A.cs.length :: [])) Q X s := by
  have r := Nat.le_refl z.top
  have hxl := x.tl; have hx8 := x.t8; have hzh := z.th
  have o1 := h.o; have o2 := h.lo; have o3 := h.ol
  have dl := hB.dl
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  show wp (PM.ev _ _) _ _ _
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hK.nc)) ?_
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hcap => ?_
  have hn : st1.ctorNfs.size < 2 ^ 20 := by
    have := hK.nl
    refine Nat.lt_of_not_le fun q => hcap (BitVec.le_def.2 ?_)
    rw [nw_toNat (by omega), show (1048576 : W).toNat = 1048576 from rfl]; omega
  obtain ⟨n, hN⟩ : ∃ n, n = st1.ctorNfs.size := ⟨_, rfl⟩
  rw [← hN] at hn ⊢
  have hM := (hB.F.le h.le (Nat.le_refl _)).im
  have hz0 := (hB.W.move h.le (Nat.le_refl _)).z0
  have hdz := h.le.ts hB.d (Nat.le_refl _)
  refine wp_seqS (wp_popS (wp_seqS (wp.imp (Q := fun r s2 => ∃ (y : Kx V G g0 s2) (dn' di' : W), r = SR.norm (nw n :: c :: jj :: nd :: kp :: op :: cu :: fv :: fu :: cr :: ct :: lp :: nf :: dd :: nw i :: dn' :: di' :: ph :: mp :: ou :: A.root :: A.ff :: A.pp :: nw A.prog.length :: nw A.hi :: A.uw :: A.dw :: nw A.ds.length :: A.gn :: nw A.names.length :: A.hp :: A.cd :: nw A.cs.length :: []) ∧
    z.Le z.top NoW y ∧ y.Ts di' (A.ds.map (·.replaceFVars (nestHoleImg A.ctx A.prog))) ∧ x.top + 16 * (A.cs.length + 1) ≤ di'.toNat) ?_ (fun r s2 q => ?_) fun _ _ _ q => q)))
  · refine wp_ite (fun d0 => ?_) fun d0 => wp_pure ⟨z, dn, di, rfl, .refl _, h.diT.resolve_left d0⟩
    refine wp_seqS ?_
    show wp (PM.call (Nm.l_xalloc C ((nw A.ds.length + 1) <<< (2 : Nat))) _ _) _ _ _
    rw [show nw A.ds.length + 1 = nw (A.ds.length + 1) from (BitVec.ofNat_add ..).symm]
    refine wp_call ((z.dec.room (n := A.ds.length + 1) (by omega)).imp (fun ar s2 ⟨u, u1, u2, u3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have u2 : ar.toNat = z.top := u2
    have zd : ∀ k, z.Le k NoW z.dec := fun k => z.le_dec
    show wp _ _ _ _
    refine wp_popS (wp_seqS (Kx.dsRun (x := z.dec) (z := u) u1 ((zd z.top).him (fun _ q => q.elim) hM r) ((zd z.top).ts hdz r) u3 (Nat.le_of_eq u2.symm) fun s3 y y1 y2 y3 => ?_))
    show wp (PM.call (Fd C Nm.prog _ [ar, nw A.ds.length]) _ _) _ _ _
    rw [Fd_ix_list_node G.hctx]
    have zy : z.Le z.top NoW y := (zd _).trans y1 r
    have e : (A.ds.map (·.replaceFVars (nestHoleImg A.ctx A.prog))).length = A.ds.length := List.length_map ..
    have hln := y.dec.lnode (p := ar) (ts := A.ds.map (·.replaceFVars (nestHoleImg A.ctx A.prog))) ((zy.trans y.le_dec zy.top).s0 (fun q => q) hz0) ((y.le_dec (k := y.top) (Z := NoW)).ts y3 (Nat.le_refl _)) (by rw [e]; omega)
    rw [e] at hln
    refine wp_call (hln.imp (fun w s4 ⟨v, v1, v2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    have yv : y.Le y.top NoW v := (y.le_dec).trans v1 (Nat.le_refl _)
    exact ⟨v, w, ar, rfl, zy.trans yv zy.top, yv.ts y3 (Nat.le_refl _), by omega⟩
  obtain ⟨y, dn', di', rfl, y1, y2, y3⟩ := q
  subst hd
  show wp _ _ _ _
  refine wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [c, A.pp, nw A.prog.length]) _ _) _ _ _
  rw [Fd_nest_img G.hctx]
  have zd : z.Le z.top NoW y.dec := y1.trans y.le_dec y1.top
  refine wp_call ((y.dec.himg (zd.den hc) (zd.him (fun _ q => q.elim) hM r)).imp (fun im s3 ⟨v, v1, v2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have yv : y.Le y.top NoW v := (y.le_dec).trans v1 (Nat.le_refl _)
  have zv : z.Le z.top NoW v := y1.trans yv y1.top
  have xv : x.Le x.top (WkZ A.t) v := h.le.trans (zv.mono r fun _ q => q.elim) h.le.top
  have rx := Nat.le_refl x.top
  obtain ⟨c0, _, _, a1, a2, -⟩ := (xv.dsc rx hB.cd hB.c8 hB.c1 hB.c2) i _ (List.getElem?_eq_getElem hi)
  refine wp_ev a1 ?_
  have hdi := yv.ts y2 (Nat.le_refl _)
  have e : (A.ds.map (·.replaceFVars (nestHoleImg A.ctx A.prog))).length = A.ds.length := List.length_map ..
  have hHd : Avd (A.Hx x.top) di'.toNat (A.ds.map (·.replaceFVars (nestHoleImg A.ctx A.prog))).length := fun a b1 _ b3 => by
    rcases b3 with b3 | b3
    · have := hB.hH a b3; omega
    · omega
  obtain ⟨m1, p1, m2, p2, m3, p3, m4, p4, m5, p5, m6, p6, m7, p7, m8, p8, w, w1, w2, w3⟩ := v.nfPut (hK.no zv r) (by omega) (k := nestCtorNf A.ctx A.prog A.hi A.us A.ds (A.cs[i]).1 nds cur) (dn := dn') a2 (xv.lz hB.u) hdi hHd (by show (A.ds.map _).length < _; rw [e]; omega) v2 hN
  refine wp_upd p1 (wp_upd p2 (wp_upd p3 (wp_upd (by show ConPanqueque.Lift.st32 C m3 _ (nw A.ds.length) = _; rw [← e]; exact p4) (wp_upd p5 (wp_upd p6 (wp_upd p7 (wp_upd p8 (wp_pure ?_))))))))
  show wp _ _ _ _
  -- the row of the answer
  have zw : z.Le z.top (WkZ A.t) w := (zv.mono r fun _ q => q.elim).trans w1 zv.top
  have hS := h.move zw
  have kw := (zw.frd (H := fun _ => False) r).ksA zw hk fun _ _ _ q => q
  have hkf : ks.length < 2 ^ 32 := by have := hk.1.2.2; have := hk.1.2.1; omega
  obtain ⟨n1, t1, n2, t2, n3, t3, t, t4, t5, t6, t7⟩ := w.outPut (p := ou) (n := A.cs.length + 1) hS.osT (by omega) (by omega) (by omega) hS.lo (i := i) h.ol.symm (by omega) kw hkl (zw.den hc) hkf
  subst hf
  refine wp_upd t1 (wp_upd t2 (wp_upd t3 (wp_pure ?_)))
  have hgo : ∀ {p k : Nat}, x.top + 16 * (A.cs.length + 1) ≤ p → Avd (fun a => ou.toNat ≤ a ∧ a < ou.toNat + 16 * (A.cs.length + 1)) p k := fun q a b1 _ b3 => by omega
  have tw : w.Le x.top (WkZ A.t) t := t4.mono (by omega) fun _ q => q.elim
  have hdw := w1.ts hdi (Nat.le_refl _)
  have fin : x.CtS t A ou ph mp di' (i + 1) (os ++ [(ks, closeTelescope nds A.hi cur)]) :=
    ⟨h.o, hS.le.trans tw rx, by have := hS.lo; omega, t6.ts t4 hS.phT (by rw [nestPhs_len, h.o]; exact hS.phA), hS.phA, t6.map t4 hS.mpT (hgo hS.mpO), hS.mpO, .inr ⟨t6.ts t4 hdw (hgo y3), y3⟩, t7, by rw [List.length_append, h.ol]; rfl, hi⟩
  have hK' := w3.moveA t4 (t6.mono fun a q => .inr (by rw [← h.o]; exact q))
  have := hQ _ t dn' di' fin hK' fun m hm => zw.p m (tw.p m hm)
  rw [show nw (i + 1) = nw i + 1 from (BitVec.ofNat_add ..)] at this
  exact this
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.CtS.endC
