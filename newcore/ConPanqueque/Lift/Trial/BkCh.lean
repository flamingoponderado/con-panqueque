import ConPanqueque.Lift.Trial.BkCg

/-!
# Trial: one constructor of `nest_ctors`

**`Kx.CtI.step`**: the descriptor read, the level names distinct, the type instantiated at the key, asked to be a type, opened; then
`Kx.CtS.walkC`.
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

theorem ScoQ.res {env env' : Env} {Q : QCtx} {T : Nat → Expr} {cx : Nat → Option Expr} {d : Nat} {ps : List Name} {e : Expr} (h : ScoQ env Q T cx d ps e) (hQ : QIn Q env env' none) : ConLeche.Verify.Res env' e := by
  obtain ⟨rs, re, b, h1, h2, h3, h4, h5, h6⟩ := h
  rw [← h2] at h3
  obtain ⟨-, p2⟩ := h1.sco (lp := none) hQ ⟨(NM.tyB_sound h6).2.2, fun p q => nomatch q⟩
  have := (p2 h3 (CovX.dom h4 _ _)).1
  simp only [Expr.constsResolve, Bool.and_eq_true] at this
  exact this.1

/-- A crest at a closed key is closed. -/
theorem crest_closed {names : List Name} {us : List Level} {ds holes : List Expr} {cty crest : Expr} (hb : cty.looseBVarsBounded 0 = true) (h1 : ∀ x ∈ ds, x.looseBVarsBounded 0 = true) (h2 : ∀ x ∈ holes, x.looseBVarsBounded 0 = true)
    (h : nestCrest names us ds holes cty = some crest) : crest.looseBVarsBounded 0 = true := by
  unfold nestCrest at h
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold nestCanonCrest at hA
  obtain ⟨e0, he, rfl⟩ := Option.map_eq_some_iff.mp hA
  refine looseBVarsBounded_replaceFVars (fun i r hr => ?_) _ 0 (Expr.looseBVarsBounded_replaceApps (fun c us' r hr => ?_) _ 0 (looseBVarsBounded_instPisWith (fun x hx => ?_) hb he))
  · unfold nestKeyMap at hr
    split at hr
    · exact h1 _ (List.mem_of_getElem? hr)
    · exact h2 _ (List.mem_of_getElem? hr)
  · obtain ⟨m, -, -, -, rfl⟩ := nestCanonSub_some hr
    rfl
  · simp only [nestPhs, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 s1 : St σ}

theorem Kx.RNs.move {x : Kx V G g0 s} {y : Kx V G g0 s1} {p n : W} {names : List Name} (h : x.RNs p n names) {k t : Nat} (hl : x.Le k (WkZ t) y) (hk : x.top ≤ k) : y.RNs p n names :=
  h.imp (fun q => ⟨q.1, hl.mem q.2 fun _a z => z.phw.2.1⟩) fun q => ⟨q.1, hl.nma q.2 hk⟩

theorem Kx.CtI.no {x : Kx V G g0 s0} {z : Kx V G g0 s} {y : Kx V G g0 s1} {A : CtP} {ou ph mp di : W} {i : Nat} {st' : NestState} {os : List (List NestFieldKind × Expr)} (h : x.CtI z A ou ph mp di i st' os) (hl : z.Le z.top NoW y) : x.CtI y A ou ph mp di i st' os :=
  ⟨h.S.move (hl.mono (Nat.le_refl _) fun _ q => q.elim), h.K.no hl (Nat.le_refl _), fun m hm => h.run m (hl.p m hm)⟩

/-- Room for one entry more than a word counts. -/
theorem Kx.room1 (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 32) : wp (Nm.l_xalloc C ((nw n + 1) <<< (2 : Nat))) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ p.toNat = x.top ∧ y.Buf p (n + 1)) X s := by
  have e : (nw n + 1) <<< (2 : Nat) = nw (4 * (n + 1)) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm]
    unfold nw; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]
  have := x.t8; have := x.tl
  exact (xalloc_wp x (n := 4 * (n + 1)) (by omega)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ⟨y, y1, y2, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; have y3 : x.top + 4 * (n + 1) ≤ y.top := y3; omega⟩) fun _ _ _ q => q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **The constructor `i`.** -/
theorem Kx.CtI.step {x : Kx V G g0 s0} {z : Kx V G g0 s} (Y : Gy G) {A : CtP} (hB : x.CtB (C := C) (X := X) A) {ou ph mp di dn : W} {i : Nat} {st' : NestState} {os : List (List NestFieldKind × Expr)} (h : x.CtI z A ou ph mp di i st' os) (hi : i < A.cs.length)
    {Q : SR → St σ → Prop} (hQ : ∀ s' (y : Kx V G g0 s') dn' di' st' os', x.CtI y A ou ph mp di' (i + 1) st' os' → Q (SR.norm (nw (i + 1) :: dn' :: di' :: ph :: mp :: ou :: A.root :: A.ff :: A.pp :: nw A.prog.length :: nw A.hi :: A.uw :: A.dw :: nw A.ds.length :: A.gn :: nw A.names.length :: A.hp :: A.cd :: nw A.cs.length :: [])) s') :
    wp ((fun x : List W => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 17 0 + x.getD 0 0 <<< (4 : Nat) + 8)) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 17 0 + x.getD 0 0 <<< (4 : Nat) + 12)) fun v_1 => PM.ev (fun s => ld32 C s.mem (91268055040 + v_1 <<< (4 : Nat))) fun v_2 => PM.ev (fun s => ld32 C s.mem (91268055040 + v_1 <<< (4 : Nat) + 4)) fun v_3 => PM.popS (fun vs => vs.tail.tail.tail) (((Nm.l_ix_nodup C (92341796864 + v_2 <<< (2 : Nat)) v_3).call (fun w => if w = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (v_1 :: v :: (x.getD 17 0 + x.getD 0 0 <<< (4 : Nat)) :: x))) PM.throw).seqS fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0 + 4)) fun v => PM.popS List.tail ((if x.getD 9 0 = 0 then (Fd C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 108, 118]) [v, x.getD 0 0, x.getD 14 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw else PM.pure (SR.norm (v :: x))).seqS fun x => (Fd C Nm.prog (nm [105, 120, 95, 105, 110, 115, 116, 95, 112, 105, 115]) [x.getD 17 0, x.getD 0 0, x.getD 7 0, 0]).call (fun w => if w = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.popS List.tail (((Fd C Nm.prog (nm [105, 120, 95, 114, 97, 112, 112]) [w, x.getD 15 0, x.getD 17 0, x.getD 18 0, x.getD 19 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => ((Fd C Nm.prog (nm [105, 120, 95, 114, 101, 102, 118]) [x.getD 0 0, x.getD 9 0, x.getD 18 0 + x.getD 20 0, 0]).call (fun w => PM.pure (SR.norm (x.set 0 w))) PM.throw).seqS fun x => ((Fd C Nm.prog (nm [113, 95, 116, 121, 112, 101]) [x.getD 0 0]).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.popS List.tail ((if x.getD 11 0 = 0 then PM.pure (SR.norm (x.getD 12 0 :: x)) else ((Fd C Nm.prog (nm [105, 120, 95, 100, 101, 112, 116, 104]) [x.getD 0 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1024)))).seqS fun x => (Nm.l_xalloc C ((x.getD 4 0 + 1) <<< (2 : Nat))).call (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [105, 120, 95, 111, 112, 101, 110, 95, 109, 97, 120]) [x.getD 4 0, x.getD 1 0, x.getD 16 0, w]).call (fun w_2 => PM.ev (fun x => ld64 C x.mem 68719478576) fun v => PM.popS (fun vs => vs.tail.tail) ((Nm.l_xalloc C ((x.getD 4 0 + 1) <<< (2 : Nat))).call (fun w_3 => PM.popS List.tail ((Nm.l_xalloc C ((x.getD 4 0 + 1) <<< (2 : Nat))).call (fun w_4 => PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 5 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (y <<< (4 : Nat) + 4)) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 112, 111, 115]) [x.getD 6 0, x.getD 20 0, x.getD 21 0, x.getD 22 0 + x.getD 0 0, 0, y]).call (fun w => PM.ev (fun x => ld64 C x.mem 68719478576) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat)) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) w) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))) PM.throw) (0 :: w_4 :: w_3 :: v :: w_2 :: w :: x)).seqS fun x => if x.getD 3 0 ≠ x.getD 10 0 then PM.throw (nm [69, 114, 114]) 18 else (Fd C Nm.prog (nm [120, 111, 95, 99, 108, 111, 115, 101]) [6, x.getD 1 0, x.getD 10 0, x.getD 22 0, x.getD 4 0]).call (fun w => PM.popS List.tail ((PM.popS List.tail (PM.while (fun x1 _x2 => some (if x1.getD 2 0 < x1.getD 12 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0 + x.getD 2 0 <<< (2 : Nat))) fun v_4 => (if v_4 = 0 then PM.pure (SR.norm (x.set 0 v)) else PM.ev (fun s => ld32 C s.mem ((x.set 0 v).getD 0 0 <<< (2 : Nat))) fun y => if y &&& 1 = 0 then PM.pure (SR.norm (x.set 0 v)) else PM.throw (nm [69, 114, 114]) 18).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1)))) (w :: w :: x.set 0 0))).seqS fun x => ((Nm.l_xo_fn C (x.getD 5 0)).call (fun w => PM.ev (fun s => ld8 C s.mem (w <<< (4 : Nat) + 12)) fun v => if v ≠ 13 then PM.throw (nm [69, 114, 114]) 18 else PM.popS (fun vs => vs.tail.tail) (PM.while (fun x1 x2 => (ld8 C x2.mem (x1.getD 0 0 <<< (4 : Nat) + 12)).bind fun x => some (if x = 4 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 0 0 <<< (4 : Nat) + 4)) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 111, 99, 99]) [y, x.getD 25 0]).call (fun w => if w = 0 then PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0 <<< (4 : Nat))) fun v => PM.pure (SR.norm (x.set 0 v)) else PM.throw (nm [69, 114, 114]) 18) PM.throw) (x.getD 5 0 :: w :: x))) PM.throw).seqS fun x => PM.ev (fun x => ld64 C x.mem 292057776400) fun v => if 1048576 ≤ v then PM.throw (nm [69, 114, 114]) 11 else (PM.popS List.tail ((if x.getD 15 0 = 0 then ((Nm.l_xalloc C ((x.getD 26 0 + 1) <<< (2 : Nat))).call (fun w => PM.pure (SR.norm (v :: x.set 15 w))) PM.throw).seqS fun x => PM.popS List.tail ((PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 28 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 27 0 + x.getD 0 0 <<< (2 : Nat))) fun y => (Fd C Nm.prog (nm [110, 101, 115, 116, 95, 105, 109, 103]) [y, x.getD 23 0, x.getD 24 0]).call (fun w => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 17 0 + x.getD 0 0 <<< (2 : Nat)) w) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1))))) PM.throw) (0 :: x)).seqS fun x => (Fd C Nm.prog (nm [105, 120, 95, 108, 105, 115, 116, 95, 110, 111, 100, 101]) [x.getD 17 0, x.getD 28 0]).call (fun w => PM.pure (SR.norm (x.set 16 w))) PM.throw) else PM.pure (SR.norm (v :: x))).seqS fun x => PM.popS List.tail ((Fd C Nm.prog (nm [110, 101, 115, 116, 95, 105, 109, 103]) [x.getD 1 0, x.getD 22 0, x.getD 23 0]).call (fun w => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 13 0)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat)) v) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 4) (x.getD 25 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 8) (x.getD 16 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 16) (x.getD 27 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 20) w) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 24) (x.getD 15 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (293198626816 + x.getD 0 0 <<< (5 : Nat) + 28) 0) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 292057776400 (x.getD 0 0 + 1)) (PM.pure (SR.norm ((293198626816 + x.getD 0 0 <<< (5 : Nat)) :: x))))))))))) PM.throw))).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 18 0 + x.getD 13 0 <<< (4 : Nat)) (x.getD 3 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 18 0 + x.getD 13 0 <<< (4 : Nat) + 8) (x.getD 0 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 18 0 + x.getD 13 0 <<< (4 : Nat) + 12) (x.getD 11 0)) (PM.pure (SR.norm (x.set 13 (x.getD 13 0 + 1)))))))) PM.throw)) PM.throw)) PM.throw)) PM.throw)) PM.throw))) PM.throw))) (nw i :: dn :: di :: ph :: mp :: ou :: A.root :: A.ff :: A.pp :: nw A.prog.length :: nw A.hi :: A.uw :: A.dw :: nw A.ds.length :: A.gn :: nw A.names.length :: A.hp :: A.cd :: nw A.cs.length :: [])) Q X s := by
  have hxl := x.tl; have hx8 := x.t8
  have o1 := h.S.o; have o2 := h.S.lo
  have dl := hB.dl
  have hW := hB.W.move h.S.le (Nat.le_refl _)
  have r := Nat.le_refl z.top
  have hcm : A.cs[i] ∈ A.cs := List.getElem_mem hi
  obtain ⟨n0, t0, q0, -, -, d1, d2, d3, d4, d5, d6⟩ := (h.S.le.dsc (Nat.le_refl _) hB.cd hB.c8 hB.c1 hB.c2) i _ (List.getElem?_eq_getElem hi)
  obtain ⟨o, e1, e2, e3, e4⟩ := z.dec.nmsRow (ps := (A.cs[i]).1.levelParams) (w := q0) ((z.le_dec (k := 0) (Z := NoW)).nms d6)
  show wp (PM.ev _ _) _ _ _
  refine wp_ev d3 (wp_ev d5 (wp_ev e1 (wp_ev e2 (wp_popS (wp_seqS ?_)))))
  show wp (PM.call (Nm.l_ix_nodup C (92341796864 + o <<< (2 : Nat)) (nw (A.cs[i]).1.levelParams.length)) _ _) _ _ _
  refine z.callR (ixNodup_wp z.dec (p := 92341796864 + o <<< (2 : Nat)) e4 e3) fun w s1 a a1 a2 _ hw => ?_
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => wp_pure ?_
  have hnd : Name.nodup (A.cs[i]).1.levelParams = true := by
    refine nameNodup_iff.2 (Classical.byContradiction fun q => w0 ?_)
    rw [hw, ite_eq_right q]
  have za := a1 z.top NoW
  show wp (PM.ev _ _) _ _ _
  obtain ⟨n1, t1, q1, -, -, b1, b2, b3, -, -, -⟩ := ((h.S.move (za.mono r fun _ q => q.elim)).le.dsc (Nat.le_refl _) hB.cd hB.c8 hB.c1 hB.c2) i _ (List.getElem?_eq_getElem hi)
  refine wp_ev b1 (wp_popS (wp_seqS ?_))
  -- the levels put in
  refine (wp.imp (Q := fun r s2 => ∃ (b : Kx V G g0 s2) (ct : W), r = SR.norm (ct :: q0 :: nw (A.cs[i]).2 :: (A.cd + nw i <<< (4 : Nat)) :: nw i :: dn :: di :: ph :: mp :: ou :: A.root :: A.ff :: A.pp :: nw A.prog.length :: nw A.hi :: A.uw :: A.dw :: nw A.ds.length :: A.gn :: nw A.names.length :: A.hp :: A.cd :: nw A.cs.length :: []) ∧ a.Le a.top NoW b ∧ b.D ct ((A.cs[i]).1.type.instantiateLevelParams (A.cs[i]).1.levelParams A.us)) ?_ (fun rr s2 q => ?_) fun _ _ _ q => q)
  · refine wp_ite (fun d0 => ?_) fun d0 => wp_pure ⟨a, t1, rfl, .refl _, by rw [hB.l1 d0 _ hcm]; exact b2⟩
    show wp (PM.call (Fd C Nm.prog _ [t1, q0, A.uw]) _ _) _ _ _
    rw [Fd_xo_instlv G.hctx]
    have xd : x.Le x.top (WkZ A.t) a.dec := h.S.le.trans ((za.trans a.le_dec za.top).mono r fun _ q => q.elim) h.S.le.top
    refine wp_call ((a.dec.instlvZ ((a.le_dec (k := 0) (Z := NoW)).den b2) (((za).trans a.le_dec za.top).nms d6) (xd.lz hB.u) (hB.l0 d0 _ hcm)).imp (fun w s3 ⟨b, c1, c2⟩ => wp_pure ⟨b, w, rfl, a.le_dec.trans c1 (Nat.le_refl _), c2⟩) fun _ _ _ q => wp_throw q)
  obtain ⟨b, ct, rfl, ab, c2⟩ := q
  have zb : z.Le z.top NoW b := za.trans ab za.top
  -- the parameters put in
  show wp (PM.call (Fd C Nm.prog _ [nw A.ds.length, ct, ph, 0]) _ _) _ _ _
  rw [Fd_ix_inst_pis G.hctx]
  have hph := zb.ts h.S.phT r
  have hip := b.dec.instPis (as := nestPhs A.ds.length) (out := 0) (by rw [nestPhs_len]; omega) (fun a ha => by
    simp only [nestPhs, List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rfl) ((b.le_dec (k := 0) (Z := NoW)).den c2) ((b.le_dec (k := b.top) (Z := NoW)).ts hph (Nat.le_refl _)) (.inl rfl) (fun q => absurd rfl q) (k := b.top) (.inl rfl) (Nat.le_refl _)
  rw [nestPhs_len] at hip
  refine wp_call (hip.imp (fun w s3 ⟨c, c1, c3⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
  obtain ⟨B1, B2, m1, -, m2, -⟩ := (c3.resolve_left fun q => w0 q.1).2
  have zc : z.Le z.top NoW c := zb.trans (b.le_dec.trans c1 (Nat.le_refl _)) zb.top
  have wz : ∀ {s'} {y : Kx V G g0 s'}, z.Le z.top NoW y → z.Le z.top (WkZ A.t) y := fun h => h.mono r fun _ q => q.elim
  have xz' : ∀ {s'} {y : Kx V G g0 s'}, z.Le z.top (WkZ A.t) y → x.Le x.top (WkZ A.t) y := fun q => h.S.le.trans q h.S.le.top
  -- the family's constants replaced
  refine wp_popS (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog _ [w, A.uw, nw A.ds.length, A.gn, nw A.names.length]) _ _) _ _ _
  rw [Fd_ix_rapp G.hctx]
  have cd := zc.trans c.le_dec zc.top
  have xc := xz' (wz cd)
  refine wp_call ((c.dec.rapp (n := A.ds.length) ((c.le_dec (k := 0) (Z := NoW)).den m2) (xc.lz hB.u) (hB.gn.move xc (Nat.le_refl _)) (hW.move (wz cd) r).z0 (by omega)).imp (fun w2 s4 ⟨d, f1, f2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have zd : z.Le z.top NoW d := cd.trans (f1) cd.top
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [w2, mp, nw A.ds.length + nw A.names.length, 0]) _ _) _ _ _
  rw [Fd_ix_refv G.hctx, nwA]
  have de := zd.trans d.le_dec zd.top
  refine wp_call ((d.dec.refv (n := A.ds.length + A.names.length) (lo := 0) ((d.le_dec (k := 0) (Z := NoW)).den f2) (de.map h.S.mpT r)).imp (fun cr s5 ⟨e, g1, g2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have ze : z.Le z.top NoW e := de.trans g1 de.top
  obtain ⟨crest, hcr⟩ : ∃ crest, crest = ((B2.replaceApps (nestCanonSub A.names A.us A.ds.length) 0 A.ds.length).replaceFVars (nestKeyMap A.ds A.hs)) := ⟨_, rfl⟩
  have hcr' : nestCrest A.names A.us A.ds A.hs ((A.cs[i]).1.type.instantiateLevelParams (A.cs[i]).1.levelParams A.us) = some crest := by
    unfold nestCrest nestCanonCrest
    rw [instMax_with, m1, hcr]; rfl
  have g2 : e.D cr crest := by rw [hcr]; exact g2
  have hcl := crest_closed (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hB.cc _ hcm) hB.dc hB.hc hcr'
  -- its type
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [cr]) _ _) _ _ _
  rw [Fd_q_type G.hctx]
  have ef := ze.trans e.le_dec ze.top
  obtain ⟨p, Lp, hqb, -⟩ := (hW.move (wz ef) r).qb
  refine wp_call ((e.dec.qType Y hqb ((e.le_dec (k := 0) (Z := NoW)).den g2)).imp (fun _ s6 ⟨f, cx, dq, uq, j1, _, _, j4, j5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have zf : z.Le z.top QsW f := (ef.mono r fun _ q => q.elim).trans j1 ef.top
  have crf : f.D cr crest := j1.den ((e.le_dec (k := 0) (Z := NoW)).den g2)
  -- the fuel
  refine wp_popS (wp_seqS ?_)
  refine (wp.imp (Q := fun r s2 => ∃ (g : Kx V G g0 s2), r = SR.norm (nw (A.F crest) :: cr :: ct :: q0 :: nw (A.cs[i]).2 :: (A.cd + nw i <<< (4 : Nat)) :: nw i :: dn :: di :: ph :: mp :: ou :: A.root :: A.ff :: A.pp :: nw A.prog.length :: nw A.hi :: A.uw :: A.dw :: nw A.ds.length :: A.gn :: nw A.names.length :: A.hp :: A.cd :: nw A.cs.length :: []) ∧ (∀ k, f.Le k NoW g) ∧ g.top = f.top) ?_ (fun rr s7 q => ?_) fun _ _ _ q => q)
  · refine wp_ite (fun d0 => wp_pure ⟨f, by show SR.norm (A.ff :: _) = _; rw [hB.f0 d0 crest]; rfl, fun _ => .refl _, rfl⟩) fun d0 => ?_
    refine wp_seqS ?_
    show wp (PM.call (Fd C Nm.prog _ [cr]) _ _) _ _ _
    rw [Fd_ix_depth G.hctx]
    refine wp_call ((f.dec.depth ((f.le_dec (k := 0) (Z := NoW)).den crf)).imp (fun w s7 ⟨l1, l2, g, l3, l4⟩ => wp_pure (wp_pure ⟨g, ?_, fun k => f.le_dec.trans (l3 k) (Nat.le_refl _), l4⟩)) fun _ _ _ q => wp_throw q)
    subst l1
    show SR.norm ((nw crest.depth + nw 1024) :: _) = _
    rw [nwA, hB.f1 d0 crest]; rfl
  obtain ⟨g, rfl, l3, l4⟩ := q
  have zg : z.Le z.top QsW g := zf.trans ((l3 _).mono (Nat.le_refl _) fun _ q => q.elim) zf.top
  -- the arrays, and the fields opened
  have crg : g.D cr crest := (l3 0).den crf
  have h65 := hB.W.np; have h16 := hB.W.lt
  have hpl : A.prog.length < 2 ^ 21 := by have := hB.F.lo; have := hB.F.tp; have := hB.F.hi; omega
  have hhi : A.hi = A.ctx.nP + A.ctx.names.length + A.prog.length := rfl
  obtain ⟨nF, hnF⟩ : ∃ nF, nF = (A.cs[i]).2 := ⟨_, rfl⟩
  rw [← hnF] at d4 ⊢
  show wp (PM.call (Nm.l_xalloc C ((nw nF + 1) <<< (2 : Nat))) _ _) _ _ _
  refine wp_call ((g.dec.room1 d4).imp (fun fv s8 ⟨v, v1, v2, v3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have v2 : fv.toNat = g.top := v2
  have gv : g.Le g.top NoW v := g.le_dec.trans v1 (Nat.le_refl _)
  refine wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw nF, cr, nw A.hi, fv]) _ _) _ _ _
  rw [Fd_ix_open_max G.hctx]
  have g8 := g.t8
  refine wp_call ((v.dec.opMax (n := nF) (i := A.hi) d4 (by omega) ((v.le_dec (k := 0) (Z := NoW)).den (gv.den crg)) (out := fv) ⟨v3.1, v3.2.1, by have := v3.2.2; show _ ≤ v.top; omega⟩ (k := g.top) (by rw [v2]; omega)).imp (fun cu s9 ⟨u0, u1, u2, u3, u4⟩ => ?_) fun _ _ _ q => wp_throw q)
  have gu : g.Le g.top NoW u0 := gv.trans (v.le_dec.trans u1 (Nat.le_refl _)) (Nat.le_refl _)
  have zu : z.Le z.top QsW u0 := zg.trans (gu.mono (Nat.le_refl _) fun _ q => q.elim) zg.top
  refine wp_ev ((ld64_dom (G.hA _ (by decide) (by decide) (by decide))).trans (congrArg some u3)) (wp_popS ?_)
  show wp (PM.call (Nm.l_xalloc C ((nw nF + 1) <<< (2 : Nat))) _ _) _ _ _
  refine wp_call ((u0.dec.room1 d4).imp (fun kp s10 ⟨a3, a4, a5, a6⟩ => ?_) fun _ _ _ q => wp_throw q)
  have a5 : kp.toNat = u0.top := a5
  have ua : u0.Le u0.top NoW a3 := u0.le_dec.trans a4 (Nat.le_refl _)
  refine wp_popS ?_
  show wp (PM.call (Nm.l_xalloc C ((nw nF + 1) <<< (2 : Nat))) _ _) _ _ _
  refine wp_call ((a3.dec.room1 d4).imp (fun nd s11 ⟨a7, a8, a9, a10⟩ => ?_) fun _ _ _ q => wp_throw q)
  have a9 : nd.toNat = a3.top := a9
  have ub : u0.Le u0.top NoW a7 := ua.trans (a3.le_dec.trans a8 (Nat.le_refl _)) ua.top
  refine wp_popS ?_
  have hth := a7.th
  have h6 := a6.2.2; have h10 := a10.2.2; have hzt := zu.top
  refine (h.S.move (zu.mono r fun _ q => WkZ.qs q)).walkC hB ub hi (h.K.qs zu r) (nd := nd) (kp := kp) (cu := cu) (fv := fv) (cr := cr) (ct := ct) (lp := q0) (dn := dn) (nF := nF) hnF (by omega) (crest := crest) rfl hcl u4 u2 a5 ⟨a6.1, a6.2.1, by omega⟩ a10 (by omega) rfl hnd hcr' (fun m hm => ?_)
    fun s' y jj op lf dn' di' st' os' q => hQ s' y dn' di' st' os' q
  obtain ⟨k1, k2⟩ := j5 m ((l3 0).p m (gu.p m hm))
  obtain ⟨k3, k4⟩ := h.run m (ef.p m k1)
  refine ⟨k3, k4, fun env' ps s0 hS => ?_⟩
  obtain ⟨ty, v, w1, w2, -⟩ := semSort_ok (s := s0) (k2.row hS.has (ScoQ.res j4 (hS.qin none fun _ e => nomatch e)) A.hi)
  exact ⟨ty, v, w1, w2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`nest_ctors`**: the constructors of a group walked. -/
theorem Kx.nestCtors (x : Kx V G g0 s) (Y : Gy G) {A : CtP} (hB : x.CtB (C := C) (X := X) A) :
    wp (Nm.l_nest_ctors C (A.root) (A.ff) (A.pp) (nw A.prog.length) (nw A.hi) (A.uw) (A.dw) (nw A.ds.length) (A.gn) (nw A.names.length) (A.hp) (A.cd) (nw A.cs.length)) (fun w s' => ∃ (y : Kx V G g0 s') (ph mp di : W) (st' : NestState) (os : List (List NestFieldKind × Expr)), x.CtI y A w ph mp di A.cs.length st' os) X s := by
  dsimp only [Nm.l_nest_ctors, Nm.s_nest_ctors]
  have hxl := x.tl; have hx8 := x.t8; have hxh := x.th
  have c1 := hB.c1; have c2 := hB.c2; have dl := hB.dl
  refine wp_retS ?_
  show wp (PM.call (Nm.l_xalloc C ((nw A.cs.length + 1) <<< (4 : Nat))) _ _) _ _ _
  refine wp_call ((x.dec.room16 (n := A.cs.length) (by omega)).imp (fun ou s1 ⟨a, a1, a2, a3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have a2 : ou.toNat = x.top := a2
  have xa : x.Le x.top NoW a := x.le_dec.trans a1 (Nat.le_refl _)
  refine wp_popS ?_
  show wp (PM.call (Nm.l_xalloc C ((nw A.ds.length + nw A.names.length + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [nwA]
  refine wp_call ((a.dec.room1 (n := A.ds.length + A.names.length) (by omega)).imp (fun mp s2 ⟨b, b1, b2, b3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have b2 : mp.toNat = a.top := b2
  have xb : x.Le x.top NoW b := xa.trans (a.le_dec.trans b1 (Nat.le_refl _)) xa.top
  have h3 := a3.2.2
  have ab := a1.top
  refine wp_popS (wp_seqS ?_)
  have hsl := hB.hsl
  have b3' : b.Buf mp (A.ds.length + A.hs.length + 1) := by rw [hsl]; exact b3
  rw [← hsl]
  refine Kx.keyMap (x := x) (z := b) xb hB.d hB.hp b3' (by omega) fun s3 y y1 y2 y3 => ?_
  rw [hsl] at y3 ⊢
  show wp (PM.call (Fd C Nm.prog _ [nw A.ds.length]) _ _) _ _ _
  rw [Fd_nest_phs G.hctx]
  have hbt : a.top ≤ b.top := by have := b1.top; exact this
  have yd : x.Le x.top NoW y.dec := y1.trans y.le_dec y1.top
  have hK : y.dec.Wks (A.Hx x.top) A.st A.l A.t := (hB.K.more fun a q => q.imp id fun q => q.1).no yd (Nat.le_refl _)
  have hy2 : b.top ≤ y.dec.top := y2
  have hS0 : y.dec.S0 := yd.s0 (fun q => q) hB.W.z0
  refine wp_call ((y.dec.phs hK hS0 (fun a q => ?_) (n := A.ds.length) (by omega)).imp (fun ph s4 ⟨z, z1, z2, z3, z4⟩ => ?_) fun _ _ _ q => wp_throw q)
  · rcases q with q | q
    · have := hB.hH a q; have := yd.top; omega
    · omega
  have xz : x.Le x.top (WkZ A.t) z := (yd.mono (Nat.le_refl _) fun _ q => q.elim).trans (z1.mono (Nat.le_refl _) fun _ q => q.wk) yd.top
  have hz1 := z1.top
  have ym : y.dec.Map mp (A.ds.length + A.names.length) 0 (nestKeyMap A.ds A.hs) := (y.le_dec (k := y.top) (Z := NoW)).map y3 (Nat.le_refl _)
  have start : x.CtI z A ou ph mp 0 0 A.st [] := ⟨⟨a2, xz, by omega, z3, fun a a1 a2 a3 => z4 a a1 a2 (.inr a3), z1.map ym (Nat.le_refl _), by omega, .inl rfl, fun i h => absurd h (Nat.not_lt_zero _), rfl, Nat.zero_le _⟩, z2, fun m hm => ⟨xz.p m hm, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  refine wp_popS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 18) (n := A.cs.length) (by omega) (fun i vs s5 => i ≤ A.cs.length ∧ ∃ (y : Kx V G g0 s5) (dn di : W) (st' : NestState) (os : List (List NestFieldKind × Expr)), vs = [nw i, dn, di, ph, mp, ou, A.root, A.ff, A.pp, nw A.prog.length, nw A.hi, A.uw, A.dw, nw A.ds.length, A.gn, nw A.names.length, A.hp, A.cd, nw A.cs.length] ∧ x.CtI y A ou ph mp di i st' os)
    (fun i vs s2 ⟨h1, _, _, _, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, 0, 0, _, _, rfl, start⟩
  · rintro i vs s5 hi ⟨-, y, dn, di, st', os, rfl, h⟩
    refine (h.no y.le_dec).step Y hB hi fun s' y dn' di' st' os' h => ⟨hi, y, dn', di', st', os', rfl, h⟩
  · rintro vs s5 ⟨-, y, dn, di, st', os, rfl, h⟩
    exact wp_pure ⟨y, ph, mp, di, st', os, h⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.ScoQ.res
#print axioms ConPanqueque.Lift.Front.crest_closed
#print axioms ConPanqueque.Lift.Front.Kx.CtI.step
#print axioms ConPanqueque.Lift.Front.Kx.nestCtors
