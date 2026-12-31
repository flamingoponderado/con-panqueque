import ConPanqueque.Lift.Trial.BkCe

/-!
# Trial: one constructor of `nest_ctors` from its fields on

**`Kx.CtS.walkC`**: the fields walked, the telescope closed, no later field reads a recursive one, the head and the indices, the
recorded constructor and the row.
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

/-- The variables of an opened telescope have closed types. -/
theorem openMax_fv : ∀ (n : Nat) (e : Expr) (i : Nat), e.looseBVarsBounded 0 = true → (∀ v ∈ (openMax n e i).1, ∃ j T, v = .fvar j T ∧ T.looseBVarsBounded 0 = true) ∧ (openMax n e i).2.looseBVarsBounded 0 = true
  | 0, e, i, h => by rw [openMax_zero]; exact ⟨fun _ q => (nomatch q), h⟩
  | n + 1, .forallE d b, i, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have ih := openMax_fv n (b.instantiate1 (.fvar i d)) (i + 1) (looseBVarsBounded_instantiate1 _ 0 h.2)
    refine ⟨fun v hv => ?_, ih.2⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, _, rfl, h.1⟩
    · exact ih.1 v hv
  | n + 1, .bvar _, _, h | n + 1, .sort _, _, h | n + 1, .const _ _, _, h | n + 1, .app _ _, _, h | n + 1, .lam _ _, _, h | n + 1, .letE _ _ _, _, h | n + 1, .lit _, _, h | n + 1, .proj _ _ _, _, h | n + 1, .fvar _ _, _, h => ⟨fun _ q => (nomatch q), h⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 s1 : St σ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The constructor `i` from its fields on.** -/
theorem Kx.CtS.walkC {x : Kx V G g0 s0} {u0 : Kx V G g0 s1} {u : Kx V G g0 s} {A : CtP} (hB : x.CtB (C := C) (X := X) A) {ou ph mp di : W} {i : Nat} {os : List (List NestFieldKind × Expr)} (h : x.CtS u0 A ou ph mp di i os) (u0u : u0.Le u0.top NoW u) (hi : i < A.cs.length) {st1 : NestState} (hK : u0.Wks (A.Hx x.top) st1 A.l A.t)
    {nd kp cu fv cr ct lp dd dn : W} {nF : Nat} (hnF : nF = (A.cs[i]).2) (hn32 : nF < 2 ^ 29) {vs : List Expr} {crest cur : Expr} (hop : openMax nF crest A.hi = (vs, cur)) (hcl : crest.looseBVarsBounded 0 = true) (hv : u0.Ts fv vs) (hcu : u0.D cu cur) (hkp : kp.toNat = u0.top)
    (hbk : u.Buf kp (nF + 1)) (hbn : u.Buf nd (nF + 1)) (hkn : kp.toNat + 4 * (nF + 1) ≤ nd.toNat) (hd : dd = A.cd + nw i <<< (4 : Nat)) (hnd : Name.nodup (A.cs[i]).1.levelParams = true)
    (hcr : nestCrest A.names A.us A.ds A.hs ((A.cs[i]).1.type.instantiateLevelParams (A.cs[i]).1.levelParams A.us) = some crest)
    (run : ∀ m, u0.P m → x.P m ∧ CtK G.env m.M A (A.cs.take i) os st1 ∧ ∀ env' ps s0, Stg A.q A.T G.env env' ps → ∃ ty v, (semOps V G.env m.M s0).inferType env' A.hi crest = .ok ty ∧ (semOps V G.env m.M s0).ensureSort env' A.hi ty = .ok v)
    {Q : SR → St σ → Prop} (hQ : ∀ s' (y : Kx V G g0 s') jj op lf dn' di' st' os', x.CtI y A ou ph mp di' (i + 1) st' os' → Q (SR.norm (jj :: nd :: kp :: op :: cu :: fv :: nw (A.F crest) :: cr :: ct :: lp :: lf :: dd :: nw (i + 1) :: dn' :: di' :: ph :: mp :: ou :: A.root :: A.ff :: A.pp :: nw A.prog.length :: nw A.hi :: A.uw :: A.dw :: nw A.ds.length :: A.gn :: nw A.names.length :: A.hp :: A.cd :: nw A.cs.length :: [])) s') :
    wp ((fun x : List W => ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 5 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (y <<< (4 : Nat) + 4)) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 112, 111, 115]) [x.getD 6 0, x.getD 20 0, x.getD 21 0, x.getD 22 0 + x.getD 0 0, 0, y]).call (fun w => PM.ev (fun x => ld64 C x.mem 68719478576) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat)) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) w) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))) PM.throw) (x)).seqS fun x => if x.getD 3 0 ≠ x.getD 10 0 then PM.throw (nm [69, 114, 114]) 18 else (Fd C Nm.prog (nm [120, 111, 95, 99, 108, 111, 115, 101]) [6, x.getD 1 0, x.getD 10 0, x.getD 22 0, x.getD 4 0]).call (fun w => PM.popS List.tail ((PM.popS List.tail (PM.while (fun x1 _x2 => some (if x1.getD 2 0 < x1.getD 12 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0 + x.getD 2 0 <<< (2 : Nat))) fun v_4 => (if v_4 = 0 then PM.pure (SR.norm (x.set 0 v)) else PM.ev (fun s => ld32 C s.mem ((x.set 0 v).getD 0 0 <<< (2 : Nat))) fun y => if y &&& 1 = 0 then PM.pure (SR.norm (x.set 0 v)) else PM.throw (nm [69, 114, 114]) 18).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1)))) (w :: w :: x.set 0 0))).seqS fun x => ((Nm.l_xo_fn C (x.getD 5 0)).call (fun w => PM.ev (fun s => ld8 C s.mem (w <<< (4 : Nat) + 12)) fun v => if v ≠ 13 then PM.throw (nm [69, 114, 114]) 18 else PM.popS (fun vs => vs.tail.tail) (PM.while (fun x1 x2 => (ld8 C x2.mem (x1.getD 0 0 <<< (4 : Nat) + 12)).bind fun x => some (if x = 4 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 111, 99, 99]) [y, x.getD 25 0]).call (fun w => if w = 0 then PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat))) fun v => PM.pure (SR.norm (x.set 0 v)) else PM.throw (nm [69, 114, 114]) 18) PM.throw) (x.getD 5 0 :: w :: x))) PM.throw).seqS fun x => PM.ev (fun x => ld64 C x.mem 292057776400) fun v => if 1048576 ≤ v then PM.throw (nm [69, 114, 114]) 11 else (PM.popS List.tail ((if x.getD 15 0 = 0 then ((Nm.l_xalloc C ((x.getD 26 0 + 1) <<< (2 : Nat))).call (fun w => PM.pure (SR.norm (v :: x.set 15 w))) PM.throw).seqS fun x => PM.popS List.tail ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 28 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 27 0 + x.getD 0 0 <<< (2 : Nat))) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 105, 109, 103]) [y, x.getD 23 0, x.getD 24 0]).call (fun w => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 17 0 + x.getD 0 0 <<< (2 : Nat)) w) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) PM.throw) (0 :: x)).seqS fun x => (Fd C Nm.prog (nm [105, 120, 95, 108, 105, 115, 116, 95, 110, 111, 100, 101]) [x.getD 17 0, x.getD 28 0]).call (fun w => PM.pure (SR.norm (x.set 16 w))) PM.throw) else PM.pure (SR.norm (v :: x))).seqS fun x => PM.popS List.tail ((Fd C Nm.prog (nm [110, 101, 115, 116, 95, 105, 109, 103]) [x.getD 1 0, x.getD 22 0, x.getD 23 0]).call (fun w => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 13 0)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat)) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 4) (x.getD 25 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 8) (x.getD 16 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 16) (x.getD 27 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 20) w) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 24) (x.getD 15 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 28) 0) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776400 (x.getD 0 0 + 1)) (PM.pure (SR.norm ((293198626816 + x.getD 0 0 <<< (5 : Nat)) :: x))))))))))) PM.throw))).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 18 0 + x.getD 13 0 <<< (4 : Nat)) (x.getD 3 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 18 0 + x.getD 13 0 <<< (4 : Nat) + 8) (x.getD 0 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 18 0 + x.getD 13 0 <<< (4 : Nat) + 12) (x.getD 11 0)) (PM.pure (SR.norm (x.set 13 (x.getD 13 0 + 1)))))))) PM.throw)) (0 :: nd :: kp :: nw vs.length :: cu :: fv :: nw (A.F crest) :: cr :: ct :: lp :: nw nF :: dd :: nw i :: dn :: di :: ph :: mp :: ou :: A.root :: A.ff :: A.pp :: nw A.prog.length :: nw A.hi :: A.uw :: A.dw :: nw A.ds.length :: A.gn :: nw A.names.length :: A.hp :: A.cd :: nw A.cs.length :: [])) Q X s := by
  have hxl := x.tl; have hx8 := x.t8; have huh := u.th; have hu8 := u0.t8
  have o1 := h.o; have o2 := h.lo; have o3 := h.ol
  have dl := hB.dl
  have uu := u0u.top
  have h16 := hB.W.lt; have h65 := hB.W.np
  have hpl : A.prog.length < 2 ^ 21 := by have := hB.F.lo; have := hB.F.tp; have := hB.F.hi; omega
  have hhi : A.hi = A.ctx.nP + A.ctx.names.length + A.prog.length := rfl
  obtain ⟨cl1, cl2⟩ := openMax_fv nF crest A.hi hcl
  have hvl := openMax_len nF crest A.hi
  have hoo := openMax_open nF crest A.hi
  rw [hop] at cl1 cl2 hvl hoo
  have cl1 : ∀ v ∈ vs, ∃ j T, v = .fvar j T ∧ T.looseBVarsBounded 0 = true := cl1
  have hvl : vs.length ≤ nF := hvl
  obtain ⟨bk1, bk2, bk3⟩ := hbk
  obtain ⟨bn1, bn2, bn3⟩ := hbn
  have r0 := Nat.le_refl u0.top
  have hW := hB.W.move h.le (Nat.le_refl _)
  have hF := hB.F.le h.le (Nat.le_refl _)
  show wp (PM.seqS _ _) _ _ _
  have xu := h.le.top
  refine wp_seqS (Kx.fieldsRun (x0 := u0) (x := u) u0u (hB.P crest) (H := fun a => A.Hx x.top a ∨ (kp.toNat ≤ a ∧ a < u.top)) (st := st1) (l := A.l) (t := A.t) (hi := A.hi) (prog := A.prog) hW ((hK.more fun a q => q.imp id fun q => by omega).no u0u r0) (fun a q => ?_) hF hv cl1 ⟨bk1, bk2, by omega⟩ ⟨bn1, bn2, by omega⟩ (by omega) hkp (fun a a1 a2 => .inr ⟨a1, a2⟩) (by omega) (by omega)
    fun s2 y ks nds st2 y1 y2 y3 y4 y5 y6 y7 => ?_)
  · rcases q with (q | q) | q
    · have := hB.hH a q; omega
    · omega
    · exact q.2
  show wp (if nw vs.length ≠ nw nF then _ else _) _ _ _
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => ?_
  have q : vs.length = nF := nw_inj (a := vs.length) (b := nF) (by omega) (by omega) (Classical.not_not.1 q)
  rw [q] at y4 y6 hoo ⊢
  rw [ite_eq_left rfl] at hoo
  have y2 := y2.weak (H' := A.Hx x.top) fun a q => .inl q
  have hS := h.move y1
  have hyt := y1.top
  have hcu' := y1.den hcu
  show wp (PM.call (Fd C Nm.prog _ [6, nd, nw nF, nw A.hi, cu]) _ _) _ _ _
  rw [Fd_xo_close G.hctx]
  have hx := (y.dec.xclose false (i := A.hi) (ds := nds) (dp := nd) (N := cu) (body := cur) (by omega) ((y.le_dec (k := y.top) (Z := NoW)).den hcu') ((y.le_dec (k := y.top) (Z := NoW)).ts y5 (Nat.le_refl _)))
  rw [y6] at hx
  refine wp_call (hx.imp (fun c s3 ⟨v, v1, v2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have yv : y.Le y.top NoW v := (y.le_dec).trans v1 (Nat.le_refl _)
  have hc : v.D c (closeTelescope nds A.hi cur) := by rw [close_range]; exact v2
  refine wp_popS (wp_seqS (wp_popS ?_))
  have hkv : v.KsA kp ks := (yv.frd (H := fun _ => False) (Nat.le_refl _)).ksA yv y3 fun _ _ _ q => q
  rw [← y6]
  refine v.usedRun hkv (by omega) hc fun t s4 z z1 z2 z3 => ?_
  rw [y6] at z3 ⊢
  show wp _ _ _ _
  refine wp_seqS ?_
  show wp (PM.call (Nm.l_xo_fn C cu) _ _) _ _ _
  have yz : y.Le y.top NoW z := yv.trans (z1 v.top NoW) yv.top
  have hcz := yz.den hcu'
  refine z.callR (z.dec.fn ((z.le_dec (k := z.top) (Z := NoW)).den hcz)) fun w s5 a a1 a2 _ hw => ?_
  have hw : a.D w cur.getAppFn := (a1 0 NoW).den hw
  obtain ⟨tg, _, g1, -, g2⟩ := hw.var
  refine wp_ev g1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q13 => ?_)
  have hrh : nestResHead cur = true := by
    obtain ⟨j, U, e, -⟩ := g2 (Classical.not_not.1 q13)
    unfold nestResHead; rw [e]
  have za := a1 z.top NoW
  have ya : y.Le y.top NoW a := yz.trans za yz.top
  have u0a : u0.Le u0.top (WkZ A.t) a := y1.trans (ya.mono (Nat.le_refl _) fun _ q => q.elim) y1.top
  have hna := (hW.move u0a r0).nn
  refine wp_popS ?_
  refine a.argsOcc (m := 24) hna (by omega) (by omega) rfl (ya.den hcu') fun N' s6 b b1 b2 b3 => ?_
  have yb : y.Le y.top NoW b := ya.trans (b1 _) ya.top
  subst hd
  have vb : v.Le v.top NoW b := (z1 v.top NoW).trans ((a1 z.top NoW).trans (b1 _) za.top) (z1 v.top NoW).top
  have hfin := (hS.move ((yb.mono (Nat.le_refl _) fun _ q => q.elim))).endC hB hi (st1 := st2) (y2.no yb (Nat.le_refl _)) (c := c) (jj := nw nF) (nd := nd) (kp := kp) (op := nw nF) (cu := cu) (fv := fv) (fu := nw (A.F crest)) (cr := cr) (ct := ct) (lp := lp) (nf := nw nF) (dn := dn)
    (cur := cur) (ks := ks) (nds := nds) (vb.den hc) ((vb.frd (H := fun _ => False) (Nat.le_refl _)).ksA vb hkv fun _ _ _ q => q) (by omega) (by rw [y4]) rfl (Q := popQ List.tail Q) fun s' e dn' di' e1 e2 e3 => ?_
  · exact hfin
  refine hQ s' e _ _ _ dn' di' _ _ ⟨e1, e2, fun m hm => ?_⟩
  obtain ⟨p1, p2⟩ := y7 m (yb.p m (e3 m hm))
  obtain ⟨p3, p4, p5⟩ := run m (u0u.p m p1)
  refine ⟨p3, fun env' ps k1 k2 k3 => ?_⟩
  obtain ⟨ty, vv, t1, t2⟩ := p5 env' ps A.ctx.sort k1
  rw [List.take_succ_eq_append_getElem hi]
  exact (p4 env' ps k1 k2 k3).snoc ⟨hnd, crest, ty, vv, vs, cur, nds, st2, hcr, t1, t2, by rw [← hnF]; exact hoo, p2 env' ps k1 k2 k3, rfl, by rw [← hnF]; exact z3, hrh, b3, rfl⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.CtS.walkC
