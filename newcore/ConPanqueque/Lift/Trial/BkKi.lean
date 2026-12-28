import ConPanqueque.Lift.Trial.BkKh

/-!
# Trial: the formers' types of the classes

**`Kx.classFormer`** (`ind_class_former`): the type of a class's former at the class's parameters is written to the class's result row.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- `fty` is the former's type of the class `M` (`classFormerTy`), for the members' types `cvf`. -/
def FmR (env : Env) (cvf : Nat → Expr) (k : Nat) (M : TargetMajor) (fty : Expr) : Prop :=
  ∀ (ops : CheckerOps CheckM) (fe : FEnv) (formers : List ConstantVal), (∀ t, t < k → (formers.getD t default).type = cvf t) → EnvX env fe.env → (∀ n ci, env.find? n = some ci → fe.find? n = some ci) → ops.whnf = ConLeche.whnf .verified false → classFormerTy ops fe formers M = .ok fty

/-- The cell of the former's type of the class `c`. -/
def CfZ (c : Nat) (q : W) : Prop := q.toNat = 293668388864 + 32 * c + 24

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_class_former (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 108, 97, 115, 115, 95, 102, 111, 114, 109, 101, 114]) [a] = Nm.l_ind_class_former C a := by unfold Fd; rw [Nm.F_ind_class_former hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s0 : St σ}
variable {Ms : List TargetMajor} {js : List Nat}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_class_former`.** -/
theorem Kx.classFormer (x : Kx V G g0 s) (hM : ∃ hi n, x.MsT (s.mem 292057776472) hi n Ms js) (hw : x.Wc) {np k : Nat} (hk : k ≤ 16384) {c : Nat} (hc : c < Ms.length) (hc2 : c < 2 ^ 20) (hok : MjOk G.env np k Ms[c]) {cvf : Nat → Expr} (hcv : ∀ t, t < k → ∃ w, ld32 C s.mem (rwT t + 8) = some w ∧ x.D w (cvf t)) :
    wp (Nm.l_ind_class_former C (nw c)) (fun _ s' => ∃ (y : Kx V G g0 s') (w : W) (T fty : Expr), x.Le x.top (CfZ c) y ∧ ld32 C s'.mem (cxN c + 24) = some w ∧ y.D w T ∧ instPisWith Ms[c].ds fty = some T ∧ FmR G.env cvf k Ms[c] fty) X s := by
  obtain ⟨hi, n, hM⟩ := hM
  obtain ⟨ok1, ok2, ok3, -⟩ := hok
  obtain ⟨⟨cn, cn1, cn2⟩, ⟨lv, lv1, lv2⟩, ⟨-, dsT⟩, ⟨nd1, nd2⟩, -, -, mb1, -, -, -⟩ := hM.2.2.2.2.2 c hc
  have own : ∀ {s2 : St σ} {y : Kx V G g0 s2}, x.Le x.top NoW y → ld64 C s2.mem 292057776472 = some (s.mem 292057776472) := fun {s2 y} l => (y.dm _ _ (by decide)).trans (congrArg some (l.ps _ (by unfold Pst; decide) id))
  dsimp only [Nm.l_ind_class_former, Nm.s_ind_class_former]
  refine wp_ev (own (.refl x)) (wp_ev (a := posW Ms[c].member) (by exact mb1) (wp_retS (wp_seqS ?_)))
  refine wp.imp (Q := fun r s2 => ∃ (y : Kx V G g0 s2) (a f : W) (fty : Expr), x.Le x.top NoW y ∧ r = SR.norm [a, f, nw c] ∧ y.D f fty ∧ FmR G.env cvf k Ms[c] fty) ?_ ?_ fun _ _ _ q => q
  · cases hmb : Ms[c].member with
    | some t =>
      have ht := ok1 t hmb
      obtain ⟨f, f1, f2⟩ := hcv t ht
      refine wp_ite (fun q => absurd (nw_inj (a := t + 1) (b := 0) (by omega) (by decide) q) (Nat.succ_ne_zero _)) fun _ => ?_
      show wp (PM.ev (fun x => ld32 C x.mem (292058824704 + (nw (t + 1) - 1) <<< (6 : Nat) + 8)) _) _ _ _
      rw [show nw (t + 1) - 1 = nw t by rw [← nwA]; exact BitVec.add_sub_cancel ..]
      refine wp_ev (a := f) (by exact f1) (wp_pure ⟨x, _, f, _, .refl _, rfl, f2, fun ops fe formers h1 _ _ _ => ?_⟩)
      unfold classFormerTy; rw [hmb]
      exact congrArg Except.ok (h1 t ht)
    | none =>
      obtain ⟨-, ⟨cv, caps, hI, hln⟩, -⟩ := ok2 hmb
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      refine wp_ev (own (.refl x)) (wp_ev (a := cn) (by exact cn1) ?_)
      obtain ⟨j, rfl, hj, hjn⟩ := id cn2
      obtain ⟨w, w1, w2, -⟩ := x.rowK hj
      refine wp_ev (a := w) (by exact w1) (wp_ev (by exact w2) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun _ => wp_popS (wp_seqS ?_)))
      rw [Fd_ind_family_tele G.hctx]
      refine x.call (x.dec.famTele ((x.le_dec (k := 0) (Z := NoW)).wc hw) ((x.le_dec (k := 0) (Z := NoW)).nm cn2) hI) fun ft s2 y y1 ⟨t', y2, y3⟩ => wp_pure ?_
      obtain ⟨w', w1', -, -, -, w5⟩ := y.rowK hj
      have ej : y.Q.fs.atoms.name j = Ms[c].ind := by
        have h1 := y1.nm cn2
        exact (y.nm_iff ⟨j, rfl, by obtain ⟨j', e, h, -⟩ := h1; rw [nw_inj (a := j) (b := j') (by omega) (by omega) e]; exact h, rfl⟩ h1).1 rfl
      obtain ⟨n', q, -, -, -, -, -, r6, r7, -⟩ := w5 cv caps (by rw [ej]; exact hI)
      obtain ⟨t1, -⟩ := hM.wd y1 (Nat.le_refl _) hc
      show wp _ _ _ _
      refine wp_ev (a := w') (by exact w1') (wp_ev (a := q) (by exact r6) (wp_ev (own y1) (wp_ev (a := lv) ((t1 4 (by decide) (by decide)).trans lv1) ?_)))
      show wp (PM.call (Fd C Nm.prog _ [ft, q, lv]) _ _) _ _ _
      rw [Fd_xo_instlv G.hctx]
      have yd := y.le_dec (k := 0) (Z := NoW)
      refine y.call (y.dec.instlvZ (yd.den y2) (yd.nms r7) (yd.lz (y1.lvs lv2).lz) hln) fun f s3 z z1 z2 => wp_pure ⟨z, _, f, _, y1.then z1, rfl, z2, fun ops fe formers _ h2 h3 h4 => ?_⟩
      unfold classFormerTy; rw [hmb]
      dsimp only
      rw [h3 _ _ hI]
      dsimp only
      rw [y3 ops fe.env h2 h4]; rfl
  rintro _ s2 ⟨y, a, f, fty, y1, rfl, y2, y3⟩
  obtain ⟨t1, t2⟩ := hM.wd y1 (Nat.le_refl _) hc
  show wp _ _ _ _
  refine wp_ev (own y1) (wp_ev (a := nw Ms[c].ds.length) ((t1 16 (by decide) (by decide)).trans nd1) (wp_ev (own y1) (wp_ev (t2 8 (by decide) (by decide)).2 ?_)))
  generalize s.mem (msA (s.mem 292057776472) c + 8) = dp at *
  show wp (PM.call (Fd C Nm.prog _ [nw Ms[c].ds.length, f, dp, 0]) _ _) _ _ _
  rw [Fd_ix_inst_pis G.hctx]
  have y1d := y1.trans (y.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine wp_call ((y.dec.instPis (as := Ms[c].ds) (T := fty) (by omega) ok3 ((y.le_dec (k := 0) (Z := NoW)).den y2) (y1d.ts dsT (Nat.le_refl _)) (.inl rfl) (fun h => absurd rfl h) (k := y.top) (.inl rfl) (Nat.le_refl _)).imp (fun w s3 ⟨u, u1, u2⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨-, D, T, k1, -, k2, -⟩ := u2.resolve_left fun h => w0 h.1
  have xu := y1d.trans (u1.mono (k' := x.top) y1.top fun _ q => q) (Nat.le_refl _)
  have e24 : (cxN c + 24).toNat = 293668388864 + 32 * c + 24 := cxN_nat hc2 (by decide)
  have a8 := align8_toNat (cxN c + 24)
  obtain ⟨m, p1, p2, p3, -, o, o1, -⟩ := u.st32P (k := u.top) (a := cxN c + 24) w (by omega) (by omega) (by omega)
  refine wp_upd (m := m) (by exact p1) (wp_pure ⟨o, w, T, fty, xu.no.trans (o1.mono (Nat.le_refl _) fun q hq => ?_) xu.top, ?_, o1.den k2, by rw [instMax_with, k1]; rfl, y3⟩)
  · unfold CfZ; subst hq; omega
  · rw [p2, lo32_of k2.w32]

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.classFormer
