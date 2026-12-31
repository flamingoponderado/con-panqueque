import ConPanqueque.Lift.Trial.BkKk

/-!
# Trial: the generated recursor types and rules

**`Kx.genRecTy`** (`ind_gen_rec_ty`), **`Kx.genPvars`** (`ind_gen_pvars`), **`Kx.genRule`** (`ind_gen_rule`), over the closed prefix `Kx.CpS`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- **`E` is the generated type** of the class `M`, whose motive has the slot `j`. -/
def RcT (PB : List Expr) (nP j : Nat) (M : TargetMajor) (ty E : Expr) : Prop :=
  ∃ ds r, openPisAtFvars M.nIdx ty PB.length = some (fvL ds, r) ∧ E = closeB .forallE 0 (PB ++ ((fvL ds).map Expr.fvarTypeD ++ [mjE M (fvL ds)])) 0 (.app ((slV nP j).mkAppN (fvL ds)) (.fvar (PB.length + (fvL ds).length) (mjE M (fvL ds))))

/-- **`E` is the generated rule** of the constructor `Y`, whose minor premise has the slot `n`. -/
def RuT (PB : List Expr) (Ms : List TargetMajor) (nP n : Nat) (hd : Nat → Option Expr) (Y : ClassCtor) (E : Expr) : Prop :=
  ∃ fvs R ws ihs, openPisAtFvars Y.nF Y.tyD PB.length = some (fvs, R) ∧ targetPiDomsWith fvs Y.tyN = some ws ∧ IhL true Ms hd ws fvs (PB.length + Y.nF) (recL Y.kinds Y.nF) ihs ∧
    E = closeB .lam 0 (PB ++ fvs.map Expr.fvarTypeD) 0 ((slV nP n).mkAppN (fvs ++ ihs))

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_gen_rec_ty (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 114, 101, 99, 95, 116, 121]) [a] = Nm.l_ind_gen_rec_ty C a := by unfold Fd; rw [Nm.F_ind_gen_rec_ty hctx]; rfl
theorem Fd_ind_gen_pvars (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 112, 118, 97, 114, 115]) [] = Nm.l_ind_gen_pvars C  := by unfold Fd; rw [Nm.F_ind_gen_pvars hctx]; rfl
theorem Fd_ind_gen_rule (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 114, 117, 108, 101]) [a, b, c] = Nm.l_ind_gen_rule C a b c := by unfold Fd; rw [Nm.F_ind_gen_rule hctx]; rfl

theorem Fd_ix_close (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 99, 108, 111, 115, 101]) [a, b, c, d, e, f] = Nm.l_ix_close C a b c d e f := by unfold Fd; rw [Nm.F_ix_close hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s0 : St σ}
variable {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level}

/-- **The closed prefix.** -/
structure Kx.CpS (x : Kx V G g0 s) (PB : List Expr) : Prop where
  rp : s.mem 292057776512 = nw PB.length
  lt : PB.length < 2 ^ 28
  cp : x.Ts (s.mem 292057776504) (PB.mapIdx fun j d => d.abstractRange 0 j)

theorem Kx.CpS.no {x : Kx V G g0 s} {y : Kx V G g0 s'} {PB : List Expr} (h : x.CpS PB) (hl : x.Le x.top NoW y) : y.CpS PB := by
  have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776800 → s'.mem q = s.mem q := fun q hq => hl.ps _ (by unfold Pst; omega) id
  exact ⟨(c _ (by decide)).trans h.rp, h.lt, by rw [c _ (by decide)]; exact hl.ts h.cp (Nat.le_refl _)⟩

/-- Room for two entries more than a word counts. -/
theorem Kx.room2 (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 32) : wp (Nm.l_xalloc C ((nw n + 2) <<< (2 : Nat))) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ p.toNat = x.top ∧ y.Buf p (n + 1 + 1)) X s := by
  have e : (nw n + 2) <<< (2 : Nat) = nw (4 * (n + 2)) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show nw n + 2 = nw (n + 2) from (BitVec.ofNat_add ..).symm]
    unfold nw; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]
  have := x.t8; have := x.tl
  exact (xalloc_wp x (n := 4 * (n + 2)) (by omega)).imp (fun p s2 ⟨y, y1, y2, y3, _⟩ => ⟨y, y1, y2, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; omega, by have y2 : p.toNat = x.top := y2; have y3 : x.top + 4 * (n + 2) ≤ y.top := y3; omega⟩) fun _ _ _ q => q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_gen_rec_ty`.** -/
theorem Kx.genRecTy (x : Kx V G g0 s) (h : x.GnS Ms js ty nP el) {PB : List Expr} (hP : x.CpS PB) {c : Nat} (hc : c < Ms.length) :
    wp (Nm.l_ind_gen_rec_ty C (nw c)) (x.Ret NoW fun w _ y => ∃ E, y.D w E ∧ RcT PB nP (js.getD c 0) Ms[c] (ty c) E) X s := by
  obtain ⟨H, r, -, -⟩ := h.row hc
  have x8 := x.t8
  have hrp := hP.lt
  dsimp only [Nm.l_ind_gen_rec_ty, Nm.s_ind_gen_rec_ty]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hP.rp)) (wp_ev (x.dm _ _ (by decide)) (wp_ev (by exact r.ni.1) (wp_retS ?_)))
  refine wp_call ((x.dec.room2 r.ni.2).imp (fun ifs s1 ⟨y, y1', p1, p2⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  have y1 : x.Le x.top NoW y := x.le_dec.trans y1' (Nat.le_refl _)
  have p1 : ifs.toNat = x.top := p1
  clear y1'
  rw [Fd_ind_gen_major G.hctx]
  refine wp_call ((y.dec.genMajor h (y1.trans y.le_dec (Nat.le_refl _)) hc (d := PB.length) (by omega) (out := ifs) ⟨p2.1, p2.2.1, by have := p2.2.2; show _ ≤ y.top; omega⟩ (by omega)).imp (fun mj s2 ⟨z, z1', ds, B, o1, o2, o3, o4, o5⟩ => ?_) fun _ _ _ q => wp_throw q)
  have yz : y.Le x.top NoW z := (y.le_dec (k := x.top)).trans (z1'.mono (by omega) fun _ q => q) (Nat.le_refl _)
  have z1 : x.Le x.top NoW z := y1.trans yz (Nat.le_refl _)
  clear z1'
  show wp (PM.popS List.tail (PM.call (Fd C Nm.prog _ [nw PB.length + nw Ms[c].nIdx, mj]) _ _)) _ _ _
  rw [Fd_xo_fvar G.hctx, nwA]
  have hni := r.ni.2
  refine wp_popS (z.call (z.dec.xfvar (i := PB.length + Ms[c].nIdx) (by omega) ((z.le_dec (k := 0) (Z := NoW)).den o5)) fun tw s3 u u1 u2 => ?_)
  have u4 := u1.ts o4 (Nat.le_refl _)
  have hub : u.Buf ifs (Ms[c].nIdx + 1 + 1) := ⟨p2.1, p2.2.1, Nat.le_trans (Nat.le_trans p2.2.2 yz.top) u1.top⟩
  obtain ⟨m', k1, v, v1, v2, v3⟩ := u4.push hub (by rw [fvL_len, o2]; omega) u2
  rw [fvL_len, o2] at k1
  have xv : x.Le x.top NoW v := (z1.then u1).trans ((v1 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _)
  have o5v : v.D mj (mjE Ms[c] (fvL ds)) := (v1 NoW).den (u1.den o5)
  have u2v := (v1 NoW).den u2
  refine wp_upd (m := m') (by exact k1) (wp_popS ?_)
  let ds2 := ds ++ [(PB.length + Ms[c].nIdx, mjE Ms[c] (fvL ds))]
  have e2 : fvL ds ++ [.fvar (PB.length + Ms[c].nIdx) (mjE Ms[c] (fvL ds))] = fvL ds2 := by show _ = List.map _ (_ ++ _); rw [List.map_append]; rfl
  have l2 : ds2.length = Ms[c].nIdx + 1 := by show (ds ++ [(_, _)]).length = _; rw [List.length_append, o2]; rfl
  rw [e2] at v3
  rw [show nw Ms[c].nIdx + 1 = nw ds2.length by rw [l2, ← nwA]; rfl]
  refine v.call (v.dec.fvTypes (ds := ds2) ((v.le_dec (k := v.top) (Z := NoW)).ts v3 (Nat.le_refl _)) (by omega)) fun tys s4 a a1 a2 => ?_
  have xa := xv.then a1
  have ha := h.no xa
  obtain ⟨H', r', -, -⟩ := ha.row hc
  refine wp_ev (a.dm _ _ (by decide)) (wp_ev (by exact r'.sl) (wp_popS ?_))
  rw [Fd_ind_slot_var G.hctx]
  refine a.call (a.dec.slotVar (ha.no a.le_dec) (h.jl c)) fun mv s5 b b1 b2 => wp_popS ?_
  have v3b := b1.ts (a1.ts v3 (Nat.le_refl _)) (Nat.le_refl _)
  have v4b : b.Ts ifs (fvL ds) := by
    have := v3b.take Ms[c].nIdx
    rw [← e2, List.take_left' (by rw [fvL_len, o2])] at this; exact this
  rw [Fd_xo_apps' G.hctx, show nw Ms[c].nIdx = nw (fvL ds).length by rw [fvL_len, o2]]
  refine b.call (b.dec.apps ((b.le_dec (k := 0) (Z := NoW)).den b2) ((b.le_dec (k := b.top) (Z := NoW)).ts v4b (Nat.le_refl _)) (by rw [fvL_len, o2]; exact hni)) fun b0 s6 d d1 d2 => wp_popS (wp_seqS ?_)
  rw [Fd_ndmk G.hctx]
  have vd := (a1.then b1).then d1
  refine d.call (d.dec.app ((d.le_dec (k := 0) (Z := NoW)).den d2) ((d.le_dec (k := 0) (Z := NoW)).den (vd.den u2v))) fun bd s7 e e3 e4 => wp_pure ?_
  have xe := ((xa.then b1).then d1).then e3
  have hPe := hP.no xe
  refine show wp _ _ _ _ from wp_ev (e.dm _ _ (by decide)) ?_
  show wp (PM.call (Fd C Nm.prog _ [6, s7.mem 292057776504, nw PB.length, tys, nw (fvL ds).length + 1, bd]) _ _) _ _ _
  rw [Fd_ix_close G.hctx, show nw (fvL ds).length + 1 = nw (ds2.map (·.2)).length by rw [List.length_map, l2, fvL_len, o2, ← nwA]; rfl]
  have ed := e.le_dec (k := e.top) (Z := NoW)
  have hdq : ds2.map (·.2) = (fvL ds).map Expr.fvarTypeD ++ [mjE Ms[c] (fvL ds)] := by rw [fvL_dom]; show List.map _ (_ ++ _) = _; rw [List.map_append]; rfl
  have o3' := o3
  have q := e.dec.close false (ps := PB) (ds := ds2.map (·.2)) (by rw [List.length_map, l2]; omega) (ed.den e4) (ed.ts hPe.cp (Nat.le_refl _)) rfl (ed.ts (((b1.then d1).then e3).ts a2 (Nat.le_refl _)) (Nat.le_refl _))
  refine e.call (Z := NoW) (Φ := IsN (closeB (mkB false) 0 (PB ++ ds2.map (·.2)) 0 (.app ((slV nP (js.getD c 0)).mkAppN (fvL ds)) (.fvar (PB.length + Ms[c].nIdx) (mjE Ms[c] (fvL ds)))))) q fun w s10 f f1 f2 => ?_
  exact wp_pure ⟨f, xe.then f1, _, f2, ds, B, o1, by rw [hdq, fvL_len, o2]; rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_gen_pvars`.** -/
theorem Kx.genPvars (x : Kx V G g0 s) (h : x.GnS Ms js ty nP el) {n : Nat} (hrp : s.mem 292057776512 = nw (nP + n)) (hn : n < 2 ^ 28) {tv : List Expr} (htv : tv.length = nP) (hP : x.Ts (s.mem 292057776280) tv) :
    wp (Nm.l_ind_gen_pvars C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top (fun q => q = 292057776552) y ∧ y.Ts (s'.mem 292057776552) (tv ++ (List.range n).map (slV nP))) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hp := h.npl
  dsimp only [Nm.l_ind_gen_pvars, Nm.s_ind_gen_pvars]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some h.np)) (wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hrp)) (wp_retS ?_))
  have x8 := x.t8
  refine wp_call ((x.dec.room1 (n := nP + n) (by omega)).imp (fun pv s1 ⟨y, y1', p1, p2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have y1 : x.Le x.top NoW y := x.le_dec.trans y1' (Nat.le_refl _)
  have p1 : pv.toNat = x.top := p1
  clear y1'
  refine wp_ev ((y.dm _ _ (by decide)).trans (congrArg some (y1.ps _ (by unfold Pst; decide) id))) (wp_popS (wp_seqS ?_))
  refine wp_count (a := 1) (b := 4) (n := nP) (by omega) (fun i vs s5 => i ≤ nP ∧ vs = [s.mem 292057776280, nw i, pv, nw (nP + n), nw nP] ∧ ∃ v : Kx V G g0 s5, x.Le x.top NoW v ∧ v.Buf pv (nP + n + 1) ∧ v.Ts pv (tv.take i))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, y, y1, p2, .nil⟩
  · rintro i vs s5 hi ⟨-, rfl, v, v1, v2, v3⟩
    have vd := v1.trans (v.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
    obtain ⟨fw, fw1, fw2⟩ := (vd.ts hP (Nat.le_refl _)).ld (j := i) (by omega)
    have hti : (tv.take i).length = i := by rw [List.length_take]; omega
    obtain ⟨m', k1, w', w1, w2, w3⟩ := ((v.le_dec (k := v.top) (Z := NoW)).ts v3 (Nat.le_refl _)).push (n := nP + n + 1) v2 (by omega) fw2
    rw [hti] at k1
    refine wp_ev (a := fw) (by exact fw1) (wp_upd (m := m') (by exact k1) (wp_pure (X := X) ⟨hi, ?_, w', vd.trans ((w1 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _), ⟨v2.1, v2.2.1, by rw [w2]; exact v2.2.2⟩, ?_⟩))
    · show [_, nw i + 1, _, _, _] = _
      rw [e1]
    · rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; exact w3
  rintro vs s5 ⟨-, rfl, z, z1, z2, z3⟩
  rw [List.take_of_length_le (by omega)] at z3
  refine show wp _ _ _ _ from wp_seqS ?_
  refine wp_count (a := 1) (b := 3) (n := nP + n) (by omega) (fun i vs s5 => i ≤ nP + n ∧ vs = [s.mem 292057776280, nw i, pv, nw (nP + n), nw nP] ∧ nP ≤ i ∧ ∃ v : Kx V G g0 s5, x.Le x.top NoW v ∧ v.Buf pv (nP + n + 1) ∧ v.Ts pv (tv ++ (List.range (i - nP)).map (slV nP)))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := nP) ⟨Nat.le_add_right _ _, rfl, Nat.le_refl _, z, z1, z2, by rw [Nat.sub_self, List.range_zero, List.map_nil, List.append_nil]; exact z3⟩
  · rintro i vs s6 hi ⟨-, rfl, hi1, v, v1, v2, v3⟩
    show wp (PM.call (Fd C Nm.prog _ [nw i - nw nP]) _ _) _ _ _
    rw [Fd_ind_slot_var G.hctx, nwS hi1]
    have vd := v1.trans (v.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
    have vdd := vd.trans (v.dec.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
    refine v.dec.call (v.dec.dec.slotVar (h.no vdd) (j := i - nP) (by omega)) fun w s7 a a1 a2 => ?_
    have va : v.Le v.top NoW a := v.le_dec.trans a1 (Nat.le_refl _)
    have hat := va.top
    have hL : (tv ++ (List.range (i - nP)).map (slV nP)).length = i := by rw [List.length_append, List.length_map, List.length_range]; omega
    obtain ⟨m', k1, w', w1, w2, w3⟩ := (va.ts v3 (Nat.le_refl _)).push (n := nP + n + 1) ⟨v2.1, v2.2.1, Nat.le_trans v2.2.2 hat⟩ (by omega) a2
    rw [hL] at k1
    refine wp_upd (m := m') (by exact k1) (wp_pure (X := X) ⟨hi, ?_, by omega, w', (v1.trans va v1.top).trans ((w1 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _), ⟨v2.1, v2.2.1, by rw [w2]; exact Nat.le_trans v2.2.2 hat⟩, ?_⟩)
    · show [_, nw i + 1, _, _, _] = _
      rw [e1]
    · rw [show i + 1 - nP = i - nP + 1 by omega, List.range_succ, List.map_append, ← List.append_assoc]; exact w3
  rintro vs s6 ⟨-, rfl, -, v, v1, v2, v3⟩
  rw [Nat.add_sub_cancel_left] at v3
  obtain ⟨m1, a, a1, a2⟩ := v.wcel (a := 292057776552) pv (by decide) (by decide)
  refine show wp _ _ _ _ from wp_upd (by exact m1) (wp_pure ⟨a, v1.no.trans ((a1 x.top)) (Nat.le_refl _), ?_⟩)
  show a.Ts (upd1 s6.mem 292057776552 pv 292057776552) _
  rw [upd1_self]
  exact (a1 v.top).ts v3 (Nat.le_refl _)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- **`ind_gen_rule`.** -/
theorem Kx.genRule (x : Kx V G g0 s) (h : x.GnS Ms js ty nP el) {PB : List Expr} (hP : x.CpS PB) {i0 : Nat} (hi0 : i0 < 2 ^ 20) {Y : ClassCtor} {n : Nat} (hn : n < 2 ^ 31) (hY : x.CcR (ccN i0) Y n) (hkt : ∀ i (h : i < Y.kinds.length) t n, Y.kinds[i] = .recursive t n → t < Ms.length)
    {recof rlvls : W} {hd : Nat → Option Expr} (hM : x.IhM Ms js nP recof rlvls true hd) :
    wp (Nm.l_ind_gen_rule C (ccN i0) recof rlvls) (x.Ret NoW fun w _ y => ∃ E, y.D w E ∧ RuT PB Ms nP n hd Y E) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hnF := hY.nF.2
  have hrp := hP.lt
  have x8 := x.t8
  dsimp only [Nm.l_ind_gen_rule, Nm.s_ind_gen_rule]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hP.rp)) (wp_ev (by exact hY.nF.1) (wp_retS (wp_call ((x.dec.room1 (n := Y.nF) (by omega)).imp (fun fv s1 ⟨y, y1', p1, p2⟩ => ?_) fun _ _ _ q => wp_throw q))))
  have y1 : x.Le x.top NoW y := x.le_dec.trans y1' (Nat.le_refl _)
  have p1 : fv.toNat = x.top := p1
  clear y1'
  obtain ⟨tD, tD1, tD2⟩ := (hY.no hi0 y1).tD
  refine wp_ev (by exact tD1) (wp_popS (wp_seqS ?_))
  rw [Fd_ix_open_pis G.hctx]
  refine wp_call ((y.dec.openPisB (n := Y.nF) (by omega) (i := PB.length) (by omega) ((y.le_dec (k := 0) (Z := NoW)).den tD2) (out := fv) ⟨p2.1, p2.2.1, by have := p2.2.2; show _ ≤ y.top; omega⟩ (k := x.top) (by omega)).imp (fun rs s2 ⟨u, u1', u2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have u1 : x.Le x.top NoW u := (y1.trans (y.le_dec (k := x.top)) (Nat.le_refl _)).trans u1' (Nat.le_refl _)
  clear u1'
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => wp_pure ?_
  obtain ⟨-, fvs, R, o1, -, o3, o4, o5⟩ := u2.resolve_left fun h => w0 h.1
  obtain ⟨ds, rfl, hdl⟩ := fvL_of o1
  have hu := h.no u1
  have hYu := hY.no hi0 u1
  have hMu := hM.no u1
  have u8 := u.t8
  show wp (PM.call (Nm.l_xalloc C ((nw Y.nF <<< (1 : Nat) + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [nw_dbl hnF]
  refine wp_call ((u.dec.room1 (n := 2 * Y.nF) (by omega)).imp (fun dp s3 ⟨z, z1', q1, q2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have z1 : u.Le u.top NoW z := u.le_dec.trans z1' (Nat.le_refl _)
  have q1 : dp.toNat = u.top := q1
  clear z1'
  have hmd : (fvL ds).length = Y.nF := by rw [fvL_len, hdl]
  refine wp_popS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 3) (n := Y.nF) (by omega) (fun i vs s5 => i ≤ Y.nF ∧ vs = [nw i, dp, fv, nw Y.nF, nw PB.length, ccN i0, recof, rlvls] ∧ ∃ z : Kx V G g0 s5, u.Le u.top NoW z ∧ z.Buf dp (2 * Y.nF + 1) ∧ z.Ts dp ((fvL ds).take i))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, z, z1, q2, .nil⟩
  · rintro i vs s5 hi ⟨-, rfl, v, v1, v2, v3⟩
    have vd := v1.trans (v.le_dec (k := u.top) (Z := NoW)) (Nat.le_refl _)
    obtain ⟨fw, fw1, fw2⟩ := (vd.ts o4 (Nat.le_refl _)).ld (j := i) (by omega)
    have hti : ((fvL ds).take i).length = i := by rw [List.length_take, hmd]; omega
    obtain ⟨m', k1, w', w1, w2, w3⟩ := ((v.le_dec (k := v.top) (Z := NoW)).ts v3 (Nat.le_refl _)).push (n := 2 * Y.nF + 1) v2 (by omega) fw2
    rw [hti] at k1
    refine wp_ev (a := fw) (by exact fw1) (wp_upd (m := m') (by exact k1) (wp_pure (X := X) ⟨hi, ?_, w', vd.trans ((w1 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _), ⟨v2.1, v2.2.1, by rw [w2]; exact v2.2.2⟩, ?_⟩))
    · show [nw i + 1, _, _, _, _, _, _, _] = _
      rw [e1]
    · rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; exact w3
  rintro vs s5 ⟨-, rfl, v, v1, v2, v3⟩
  rw [List.take_of_length_le (by omega)] at v3
  show wp (PM.call (Fd C Nm.prog _ [ccN i0, fv, nw PB.length + nw Y.nF, recof, rlvls, ad4 dp Y.nF]) _ _) _ _ _
  rw [Fd_ind_gen_ihs G.hctx, nwA]
  have hvt := v.th; have hv3 := v2.2.2
  have eo : (ad4 dp Y.nF).toNat = dp.toNat + 4 * Y.nF := ad4_toNat (by omega)
  have o5' : PB.length + Y.nF ≤ 65536 ∨ Y.nF = 0 := o5.symm
  refine wp_call ((v.dec.genIhs (x0 := u) hu (v1.trans v.le_dec (Nat.le_refl _)) hi0 hYu hkt o4 hdl (lam := true) (hd := hd) hMu (dn := PB.length + Y.nF) (by omega) (out := ad4 dp Y.nF) ⟨by have := v2.1; omega, by have := v2.2.1; omega, by show _ ≤ v.top; omega⟩ (by omega)).imp (fun lw s6 ⟨a, a1', a2, ws, Rs, a3, a4, a5, a6⟩ => ?_) fun _ _ _ q => wp_throw q)
  subst a4
  have a1 : v.Le u.top NoW a := v.le_dec.trans a1' (Nat.le_refl _)
  clear a1'
  have ua := v1.trans a1 (Nat.le_refl _)
  have hRl : Rs.length ≤ Y.nF := by rw [a6.1]; exact recL_le _ _
  have tA : a.Ts dp (fvL ds ++ Rs) := by
    refine Kx.Ts.append (v3.keepR a1 fun j hj => ?_) (by rw [hmd]; exact a5) ⟨v2.1, v2.2.1, by have := a1.top; rw [hmd]; omega⟩ (by omega)
    have e : (ad4 dp j).toNat = dp.toNat + 4 * j := ad4_toNat (by omega)
    exact a2 _ (by have := v2.1; omega) (by have := v2.2.1; omega) (by omega)
  have xa := u1.trans (ua.mono u1.top fun _ q => q) (Nat.le_refl _)
  refine wp_ev (a := nw n) (by exact (hY.no hi0 xa).sl) (wp_popS ?_)
  show wp (PM.call (Fd C Nm.prog _ [nw n]) _ _) _ _ _
  rw [Fd_ind_slot_var G.hctx]
  refine a.call (a.dec.slotVar ((h.no xa).no a.le_dec) hn) fun sv s7 b b1 b2 => wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [sv, dp, nw Y.nF + nw Rs.length]) _ _) _ _ _
  rw [Fd_xo_apps' G.hctx, nwA, show Y.nF + Rs.length = (fvL ds ++ Rs).length by rw [List.length_append, hmd]]
  refine b.call (b.dec.apps ((b.le_dec (k := 0) (Z := NoW)).den b2) ((b.le_dec (k := b.top) (Z := NoW)).ts (b1.ts tA (Nat.le_refl _)) (Nat.le_refl _)) (by rw [List.length_append, hmd]; omega)) fun bd s8 c c1 c2 => wp_popS ?_
  have xc := (xa.then b1).then c1
  have uc := (ua.then b1).then c1
  show wp (PM.call (Nm.l_ix_fv_types C fv (nw Y.nF)) _ _) _ _ _
  rw [← hdl]
  refine c.call (c.dec.fvTypes (ds := ds) ((c.le_dec (k := c.top) (Z := NoW)).ts (uc.ts o4 (Nat.le_refl _)) (Nat.le_refl _)) (by omega)) fun tys s9 e e2 e3 => ?_
  have xe := xc.then e2
  have hPe := hP.no xe
  refine wp_ev (e.dm _ _ (by decide)) (wp_popS ?_)
  show wp (PM.call (Fd C Nm.prog _ [5, s9.mem 292057776504, nw PB.length, tys, nw ds.length, bd]) _ _) _ _ _
  rw [Fd_ix_close G.hctx, show nw ds.length = nw (ds.map (·.2)).length by rw [List.length_map]]
  have ed := e.le_dec (k := e.top) (Z := NoW)
  have q := e.dec.close true (ps := PB) (ds := ds.map (·.2)) (by rw [List.length_map]; omega) (ed.den (e2.den c2)) (ed.ts hPe.cp (Nat.le_refl _)) rfl (ed.ts e3 (Nat.le_refl _))
  refine e.call (Z := NoW) (Φ := IsN (closeB (mkB true) 0 (PB ++ ds.map (·.2)) 0 ((slV nP n).mkAppN (fvL ds ++ Rs)))) q fun w s10 f f1 f2 => ?_
  exact wp_pure ⟨f, xe.then f1, _, f2, fvL ds, R, ws, Rs, o1, a3, a6, by rw [fvL_dom]; rfl⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.genRecTy
#print axioms ConPanqueque.Lift.Front.Kx.genPvars
#print axioms ConPanqueque.Lift.Front.Kx.genRule
