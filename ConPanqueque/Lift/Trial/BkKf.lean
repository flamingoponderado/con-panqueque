import ConPanqueque.Lift.Trial.BkKe
import ConPanqueque.Lift.Trial.BkJg
import ConPanqueque.Lift.Trial.BkJo

/-!
# Trial: the generated motives and inductive hypotheses

**`Kx.GnS`**: what the generator reads.  **`Kx.slotVar`** (`ind_slot_var`), **`Kx.genMajor`** (`ind_gen_major`), **`Kx.genMotive`** (`ind_gen_motive_ty`), **`Kx.genIh`** (`ind_gen_ih`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- The major premise of the class `M` at the indices `fvs`. -/
def mjE (M : TargetMajor) (fvs : List Expr) : Expr := ((Expr.const M.ind M.lvls).mkAppN M.ds).mkAppN fvs

/-- The variable of the slot `j`. -/
def slV (nP j : Nat) : Expr := .fvar (nP + j) (.sort .zero)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_slot_var (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 115, 108, 111, 116, 95, 118, 97, 114]) [a] = Nm.l_ind_slot_var C a := by unfold Fd; rw [Nm.F_ind_slot_var hctx]; rfl
theorem Fd_ind_gen_major (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 109, 97, 106, 111, 114]) [a, b, c] = Nm.l_ind_gen_major C a b c := by unfold Fd; rw [Nm.F_ind_gen_major hctx]; rfl
theorem Fd_ind_gen_motive_ty (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 109, 111, 116, 105, 118, 101, 95, 116, 121]) [a, b] = Nm.l_ind_gen_motive_ty C a b := by unfold Fd; rw [Nm.F_ind_gen_motive_ty hctx]; rfl
theorem Fd_ind_gen_ih (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f g : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 105, 104]) [a, b, c, d, e, f, g] = Nm.l_ind_gen_ih C a b c d e f g := by unfold Fd; rw [Nm.F_ind_gen_ih hctx]; rfl
theorem Fd_ix_apps2 (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [105, 120, 95, 97, 112, 112, 115, 50]) [a, b, c, d, e] = Nm.l_ix_apps2 C a b c d e := by unfold Fd; rw [Nm.F_ix_apps2 hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s0 : St σ}

/-- **What the generator reads**: the classes `Ms` with their motives' slots `js`, the formers' types `ty` at the classes' parameters. -/
structure Kx.GnS (x : Kx V G g0 s) (Ms : List TargetMajor) (js : List Nat) (ty : Nat → Expr) (nP : Nat) (el : Level) : Prop where
  s0 : x.S0
  el : x.Lv (s.mem 292057776344) el
  ms : ∃ hi n, x.MsT (s.mem 292057776472) hi n Ms js
  np : s.mem 292057776168 = nw nP
  npl : nP < 65536
  ml : Ms.length < 2 ^ 20
  jl : ∀ c, js.getD c 0 < 2 ^ 31
  ft : ∀ c, c < Ms.length → ∃ w, ld32 C s.mem (cxN c + 24) = some w ∧ x.D w (ty c)

variable {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level}

theorem Kx.GnS.no {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.GnS Ms js ty nP el) (hl : x.Le x.top NoW y) : y.GnS Ms js ty nP el := by
  have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776480 → s'.mem q = s.mem q := fun q hq => hl.ps _ (by unfold Pst; omega) id
  obtain ⟨a1, a2, ⟨hi, n, a6⟩, a7, a8, a9, a10, a11⟩ := h
  refine ⟨hl.s0 (fun q => q) a1, by rw [c _ (by decide)]; exact hl.lv a2, ⟨hi, n, by rw [c _ (by decide)]; exact hl.msT (Nat.le_refl _) a6⟩, (c _ (by decide)).trans a7, a8, a9, a10, fun c' hc => ?_⟩
  obtain ⟨w, w1, w2⟩ := a11 c' hc
  have e : (cxN c' + 24).toNat = 293668388864 + 32 * c' + 24 := cxN_nat (by omega) (by decide)
  exact ⟨w, (hl.half (by omega) (by omega) fun _ q => q.elim).trans w1, hl.den w2⟩

/-- A class's row. -/
theorem Kx.GnS.row {x : Kx V G g0 s} (h : x.GnS Ms js ty nP el) {c : Nat} (hc : c < Ms.length) : ∃ H, x.MsO H (msA (s.mem 292057776472) c) Ms[c] (js.getD c 0) ∧ ld64 C s.mem (msA (s.mem 292057776472) c + 8) = some (s.mem (msA (s.mem 292057776472) c + 8)) ∧
    ld32 C s.mem (msA (s.mem 292057776472) c) = ld32 C s.mem (msA (s.mem 292057776472) c + 0) := by
  obtain ⟨hi, n, hM⟩ := h.ms
  exact ⟨_, hM.2.2.2.2.2 c hc, ((hM.wd (.refl (k := x.top) (Z := NoW) x) (Nat.le_refl _) hc).2 8 (by decide) (by decide)).2, by rw [show msA (s.mem 292057776472) c + 0 = msA (s.mem 292057776472) c from BitVec.add_zero _]⟩

/-- **`ind_slot_var`.** -/
theorem Kx.slotVar (x : Kx V G g0 s) (h : x.GnS Ms js ty nP el) {j : Nat} (hj : j < 2 ^ 31) : wp (Nm.l_ind_slot_var C (nw j)) (x.Ret NoW (IsN (slV nP j))) X s := by
  have hp := h.npl
  dsimp only [Nm.l_ind_slot_var, Nm.s_ind_slot_var]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some h.np)) (wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_retS ?_))
  rw [Fd_ndmk G.hctx, nwA]
  exact x.call (x.dec.fvar (i := nP + j) (T := .sort .zero) (by omega) ((x.le_dec (k := 0) (Z := NoW)).den h.s0)) fun w s2 y y1 y2 => wp_pure ⟨y, y1, y2⟩

set_option maxHeartbeats 4000000 in
/-- **`ind_gen_major`.** -/
theorem Kx.genMajor (x : Kx V G g0 s) {x0 : Kx V G g0 s0} (h : x0.GnS Ms js ty nP el) (hl : x0.Le x0.top NoW x) {c : Nat} (hc : c < Ms.length) {d : Nat} (hd : d < 2 ^ 32) {out : W} (hb : x.Buf out Ms[c].nIdx) (hk : x0.top ≤ out.toNat / 8 * 8) :
    wp (Nm.l_ind_gen_major C (nw c) (nw d) out) (fun w s' => ∃ y : Kx V G g0 s', x.Le (out.toNat / 8 * 8) NoW y ∧ ∃ ds r, openPisAtFvars Ms[c].nIdx (ty c) d = some (fvL ds, r) ∧ ds.length = Ms[c].nIdx ∧ (Ms[c].nIdx = 0 ∨ d + Ms[c].nIdx ≤ 65536) ∧ y.Ts out (fvL ds) ∧ y.D w (mjE Ms[c] (fvL ds))) X s := by
  have hkt : out.toNat / 8 * 8 ≤ x.top := by have := hb.2.2; omega
  have hx := h.no hl
  obtain ⟨H, r, -, -⟩ := hx.row hc
  obtain ⟨t, t1, t2⟩ := hx.ft c hc
  dsimp only [Nm.l_ind_gen_major, Nm.s_ind_gen_major]
  refine wp_ev (x.dm _ _ (by decide)) (wp_ev (by exact r.ni.1) (wp_ev (by exact t1) (wp_retS ?_)))
  rw [Fd_ix_open_pis G.hctx]
  have xd := x.le_dec (k := 0) (Z := NoW)
  refine wp_call ((x.dec.openPisB r.ni.2 hd (xd.den t2) hb (Nat.le_refl _)).imp (fun w s1 ⟨y, y1', y2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have y1 : x.Le (out.toNat / 8 * 8) NoW y := x.le_dec.trans y1' (Nat.le_refl _)
  clear y1'
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_
  obtain ⟨-, fvs, B, o1, o2, -, o4, o5⟩ := y2.resolve_left fun h => w0 h.1
  obtain ⟨ds, rfl, hdl⟩ := fvL_of o1
  have hy := h.no (hl.trans (y1.mono hk fun _ q => q) (Nat.le_refl _))
  have e472 : s1.mem 292057776472 = s.mem 292057776472 := y1.ps _ (by unfold Pst; decide) id
  obtain ⟨H', r', r8, r0⟩ := hy.row hc
  rw [e472] at r' r8 r0
  obtain ⟨n1, n2, n3⟩ := r'.nm
  obtain ⟨l1, l2, l3⟩ := r'.lv
  refine wp_ev (a := n1) (by exact r0.trans n2) (wp_ev (a := l1) (by exact l2) (wp_popS ?_))
  rw [Fd_ndmk G.hctx]
  have yd := y.le_dec (k := 0) (Z := NoW)
  refine y.call (y.dec.const (yd.nm n3) (yd.lvs l3)) fun hd' s2 z z1 z2 => ?_
  have hz := hy.no z1
  have e472' : s2.mem 292057776472 = s.mem 292057776472 := (z1.ps _ (by unfold Pst; decide) id).trans e472
  obtain ⟨H'', q, q8, -⟩ := hz.row hc
  rw [e472'] at q q8
  refine wp_ev (by exact q8) (wp_ev (by exact q.nd.1) (wp_popS ?_))
  rw [Fd_ix_apps2 G.hctx, show nw Ms[c].nIdx = nw (fvL ds).length by rw [fvL_len, hdl]]
  have zd := z.le_dec (k := z.top) (Z := NoW)
  refine z.call (z.dec.apps2 (zd.den z2) (zd.ts q.ds.2 (Nat.le_refl _)) (zd.ts (z1.ts o4 (Nat.le_refl _)) (Nat.le_refl _)) (by have := q.nd.2; omega) (by rw [fvL_len, hdl]; exact r.ni.2)) fun w s3 u u1 u2 => ?_
  have xz := y1.trans (z1.mono (Nat.le_trans hkt y1.top) fun _ q => q) (Nat.le_refl _)
  refine wp_pure ⟨u, xz.trans (u1.mono (Nat.le_trans hkt xz.top) fun _ q => q) (Nat.le_refl _), ds, B, o1, hdl, o5, u1.ts (z1.ts o4 (Nat.le_refl _)) (Nat.le_refl _), u2⟩

set_option maxHeartbeats 4000000 in
/-- **`ind_gen_motive_ty`.** -/
theorem Kx.genMotive (x : Kx V G g0 s) (h : x.GnS Ms js ty nP el) {c : Nat} (hc : c < Ms.length) {d : Nat} (hd : d < 2 ^ 30) :
    wp (Nm.l_ind_gen_motive_ty C (nw c) (nw d)) (x.Ret NoW fun w _ y => ∃ ds r, openPisAtFvars Ms[c].nIdx (ty c) d = some (fvL ds, r) ∧ y.D w (closeB .forallE d ((fvL ds).map Expr.fvarTypeD) 0 (.forallE (mjE Ms[c] (fvL ds)) (.sort el)))) X s := by
  obtain ⟨H, r, -, -⟩ := h.row hc
  have x8 := x.t8
  dsimp only [Nm.l_ind_gen_motive_ty, Nm.s_ind_gen_motive_ty]
  refine wp_ev (x.dm _ _ (by decide)) (wp_ev (by exact r.ni.1) (wp_retS (wp_call ((x.dec.room1 r.ni.2).imp (fun p s1 ⟨y, y1', p1, p2⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q))))
  have y1 : x.Le x.top NoW y := x.le_dec.trans y1' (Nat.le_refl _)
  have p1 : p.toNat = x.top := p1
  clear y1'
  rw [Fd_ind_gen_major G.hctx]
  refine wp_call ((y.dec.genMajor h (y1.trans y.le_dec (Nat.le_refl _)) hc (d := d) (by omega) (out := p) ⟨p2.1, p2.2.1, by have := p2.2.2; show _ ≤ y.top; omega⟩ (by omega)).imp (fun mj s2 ⟨z, z1', ds, B, o1, o2, o3, o4, o5⟩ => ?_) fun _ _ _ q => wp_throw q)
  have z1 : x.Le x.top NoW z := (y1.trans (y.le_dec (k := x.top)) (Nat.le_refl _)).trans (z1'.mono (by omega) fun _ q => q) (Nat.le_refl _)
  clear z1'
  have hz := h.no z1
  refine wp_ev (z.dm _ _ (by decide)) (wp_popS ?_)
  rw [Fd_ndmk G.hctx]
  refine z.call (z.dec.sort ((z.le_dec (k := 0) (Z := NoW)).lv hz.el)) fun e s3 u u1 u2 => wp_popS ?_
  rw [Fd_ndmk G.hctx]
  refine u.call (u.dec.pi ((u.le_dec (k := 0) (Z := NoW)).den (u1.den o5)) ((u.le_dec (k := 0) (Z := NoW)).den u2)) fun bd s4 v v1 v2 => wp_popS ?_
  rw [show nw Ms[c].nIdx = nw ds.length by rw [o2]]
  refine v.call (v.dec.fvTypes (ds := ds) ((v.le_dec (k := v.top) (Z := NoW)).ts (v1.ts (u1.ts o4 (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)) (by rw [o2]; exact r.ni.2)) fun tys s5 a a1 a2 => wp_popS ?_
  rw [Fd_xo_close G.hctx, show nw ds.length = nw (ds.map (·.2)).length by rw [List.length_map]]
  have hdl : d + (ds.map (·.2)).length ≤ 2 ^ 30 := by rw [List.length_map]; omega
  have q := a.dec.xclose false (i := d) (ds := ds.map (·.2)) hdl ((a.le_dec (k := 0) (Z := NoW)).den (a1.den v2)) ((a.le_dec (k := a.top) (Z := NoW)).ts a2 (Nat.le_refl _))
  refine a.call (Z := NoW) (Φ := IsN (closeB (mkB false) d (ds.map (·.2)) 0 (.forallE (mjE Ms[c] (fvL ds)) (.sort el)))) ?_ fun w s6 b b1 b2 => ?_
  · exact q
  · exact wp_pure ⟨b, ((z1.then u1).then v1).then a1 |>.then b1, ds, B, o1, by rw [fvL_dom]; exact b2⟩

set_option maxHeartbeats 8000000 in
/-- **`ind_gen_ih`.** -/
theorem Kx.genIh (x : Kx V G g0 s) (h : x.GnS Ms js ty nP el) (lam : Bool) {t : Nat} (ht : t < Ms.length) {tele d : Nat} (htl : tele < 2 ^ 32) (hd : d < 2 ^ 30) {hw w f : W} {Hd Wt Fe : Expr} (h1 : x.D hw Hd) (h2 : x.D w Wt) (h3 : x.D f Fe) :
    wp (Nm.l_ind_gen_ih C (if lam then 5 else 6) hw (nw t) (nw tele) w (nw d) f) (x.Ret NoW fun r _ y => ∃ R, y.D r R ∧ IhOk lam Ms[t].nPc Ms[t].nIdx tele Hd Wt Fe d R) X s := by
  have x8 := x.t8
  dsimp only [Nm.l_ind_gen_ih, Nm.s_ind_gen_ih]
  refine wp_retS (wp_call ((x.dec.room1 htl).imp (fun p s1 ⟨y, y1', p1, p2⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q))
  have y1 : x.Le x.top NoW y := x.le_dec.trans y1' (Nat.le_refl _)
  have p1 : p.toNat = x.top := p1
  clear y1'
  rw [Fd_ix_open_pis G.hctx]
  refine wp_call ((y.dec.openPisB htl (i := d) (by omega) ((y.le_dec (k := 0) (Z := NoW)).den (y1.den h2)) (out := p) ⟨p2.1, p2.2.1, by have := p2.2.2; show _ ≤ y.top; omega⟩ (k := x.top) (by omega)).imp (fun lf s2 ⟨z, z1', z2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have z1 : x.Le x.top NoW z := (y1.trans (y.le_dec (k := x.top)) (Nat.le_refl _)).trans z1' (Nat.le_refl _)
  clear z1'
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => wp_popS ?_
  obtain ⟨-, fvs, leaf, o1, o2, o3, o4, o5⟩ := z2.resolve_left fun h => w0 h.1
  obtain ⟨ds, rfl, hdl⟩ := fvL_of o1
  refine z.callR (z.dec.nargs ((z.le_dec (k := 0) (Z := NoW)).den o3)) fun na s3 u u1 ut _ hna => wp_popS ?_
  subst hna
  have hal : leaf.getAppArgs.length < 2 ^ 32 := by have := z.args_lt _ o3; omega
  have xu := z1.trans (u1 x.top NoW) (Nat.le_refl _)
  refine wp_call ((u.dec.room1 (n := leaf.getAppArgs.length) (by omega)).imp (fun a s4 ⟨v, v1', a1, a2⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have v1 : u.Le u.top NoW v := u.le_dec.trans v1' (Nat.le_refl _)
  have a1 : a.toNat = u.top := a1
  clear v1'
  have u8 := u.t8
  have xv := xu.then v1
  have ov : v.D lf leaf := v1.den ((u1 0 NoW).den o3)
  refine wp_call ((v.dec.args ((v.le_dec (k := 0) (Z := NoW)).den ov) (p := a) ⟨a2.1, a2.2.1, by have := a2.2.2; show _ ≤ v.top; omega⟩ (k := u.top) (by omega)).imp (fun _ s5 ⟨_, b, b1', _, b3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have b1 : u.Le u.top NoW b := v1.trans (v.le_dec.trans b1' (Nat.le_refl _)) (Nat.le_refl _)
  clear b1'
  have xb := xu.then b1
  have hb := h.no xb
  have ob : b.Ts p (fvL ds) := b1.ts ((u1 z.top NoW).ts o4 (Nat.le_refl _)) (Nat.le_refl _)
  obtain ⟨H, r, -, -⟩ := hb.row ht
  show wp _ _ _ _
  refine wp_ev (b.dm _ _ (by decide)) (wp_ev (by exact r.np.1) (wp_ev (b.dm _ _ (by decide)) (wp_ev (by exact r.ni.1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_popS ?_))))
  have hnn : leaf.getAppArgs.length = Ms[t].nPc + Ms[t].nIdx := by
    have q := congrArg BitVec.toNat (Classical.not_not.1 q : nw leaf.getAppArgs.length = nw Ms[t].nPc + nw Ms[t].nIdx)
    have := r.np.2; have := r.ni.2
    rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), nw_toNat (by omega)] at q
    omega
  have hnp : Ms[t].nPc ≤ leaf.getAppArgs.length := by omega
  show wp (PM.call (Fd C Nm.prog _ [f, p, nw tele]) _ _) _ _ _
  rw [Fd_xo_apps' G.hctx, show nw tele = nw (fvL ds).length by rw [fvL_len, hdl]]
  refine b.call (b.dec.apps ((b.le_dec (k := 0) (Z := NoW)).den (xb.den h3)) ((b.le_dec (k := b.top) (Z := NoW)).ts ob (Nat.le_refl _)) (by rw [fvL_len, hdl]; exact htl)) fun ar s6 c c1 c2 => wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [hw, a + nw Ms[t].nPc <<< (2 : Nat), nw leaf.getAppArgs.length - nw Ms[t].nPc]) _ _) _ _ _
  rw [Fd_xo_apps' G.hctx, nwS hnp, ← List.length_drop]
  refine c.call (c.dec.apps ((c.le_dec (k := 0) (Z := NoW)).den (c1.den (xb.den h1))) ((c.le_dec (k := c.top) (Z := NoW)).ts (c1.ts (b3.drop hnp) (Nat.le_refl _)) (Nat.le_refl _)) (by rw [List.length_drop]; omega)) fun bd s7 e e1 e2 => wp_popS (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog _ [4, bd, ar, 0]) _ _) _ _ _
  rw [Fd_ndmk G.hctx]
  refine e.call (e.dec.app ((e.le_dec (k := 0) (Z := NoW)).den e2) ((e.le_dec (k := 0) (Z := NoW)).den (e1.den c2))) fun ap s8 g g1 g2 => wp_pure ?_
  show wp (PM.call (Nm.l_ix_fv_types C p (nw (fvL ds).length)) _ _) _ _ _
  rw [fvL_len]
  refine g.call (g.dec.fvTypes (ds := ds) ((g.le_dec (k := g.top) (Z := NoW)).ts (g1.ts (e1.ts (c1.ts ob (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)) (by omega)) fun tys s9 k k1 k2 => wp_popS ?_
  show wp (PM.call (Fd C Nm.prog _ [if lam then 5 else 6, tys, nw ds.length, nw d, ap]) _ _) _ _ _
  rw [Fd_xo_close G.hctx, show nw ds.length = nw (ds.map (·.2)).length by rw [List.length_map]]
  have hdl' : d + (ds.map (·.2)).length ≤ 2 ^ 30 := by rw [List.length_map]; omega
  have q := k.dec.xclose lam (i := d) (ds := ds.map (·.2)) hdl' ((k.le_dec (k := 0) (Z := NoW)).den (k1.den g2)) ((k.le_dec (k := k.top) (Z := NoW)).ts k2 (Nat.le_refl _))
  refine k.call (Z := NoW) (Φ := IsN (closeB (mkB lam) d (ds.map (·.2)) 0 (.app (Hd.mkAppN (leaf.getAppArgs.drop Ms[t].nPc)) (Fe.mkAppN (fvL ds))))) ?_ fun w s10 m m1 m2 => ?_
  · exact q
  · refine wp_pure ⟨m, ((((xb.then c1).then e1).then g1).then k1).then m1, _, m2, fvL ds, leaf, o1, hnn, ?_⟩
    unfold ihT; rw [fvL_dom]; cases lam <;> rfl

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.genMotive
#print axioms ConPanqueque.Lift.Front.Kx.genIh
