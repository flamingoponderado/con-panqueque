import ConPanqueque.Lift.Trial.BkLn

/-!
# Trial: stored families at a key

**`Kx.famTele`**: `ind_family_tele` is `familyTelescope`.  **`Kx.spine`**: `ind_spine` is `checkSpineAt`.
**`Kx.keyCheck`**: `ind_family_key_check` is `familyKeyCheck`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open ConLeche.Verify (Res EnvExt StoredFacts)
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_q_has (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [113, 95, 104, 97, 115]) [a, b] = Nm.l_q_has C a b := by unfold Fd; rw [Nm.F_q_has hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- The type of a variable. -/
theorem Kx.D.var {x : Kx V G g0 s} {N : W} {t : Expr} (h : x.D N t) : ∃ (tg : Nat) (b : W), ld8 C s.mem (N <<< (4 : Nat) + 12) = some (nw tg) ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧ (nw tg = 13 → ∃ j U, t = .fvar j U ∧ x.D b U) := by
  obtain ⟨tg, a, b, c, r, hk, v⟩ := Den.view h
  refine ⟨tg, b, r.tg, r.b, fun q => ?_⟩
  have e : tg = 13 := nw_inj (a := tg) (b := 13) (by omega) (by decide) q
  cases v with
  | fvar e1 g1 o1 h1 => exact ⟨_, _, rfl, h1⟩
  | _ => omega

/-- **What `q_has` says, as the reference's test.** -/
theorem hasOk {env env' : Env} {M : Name → List Nat → V} {q : QCtx} {T : Nat → Expr} {cx : Nat → Option Expr} {d d' : Nat} {us : List Level} {a b : Expr} {ps : List Name} {s0 : Level} (h : Asked env M q T cx d 2 us a b) (hQ : Stg q T env env' ps) :
    (semOps V env M s0).hasType env' d' a b = .ok true :=
  semHas.2 ⟨(h.sco (hQ.qin none fun _ e => nomatch e)).2.1, fun _ hx m hM _ φ => (h.says m hM (hQ.has.ext hx) φ).mem (by decide) (by decide) d'⟩

/-- A variable has its own type. -/
theorem hasVar {env env' : Env} {M : Name → List Nat → V} {d i : Nat} {A : Expr} {s0 : Level} (h : A.constsResolve env' = true) : (semOps V env M s0).hasType env' d (.fvar i A) A = .ok true := by
  refine semHas.2 ⟨by simpa [ConLeche.Verify.Res, Expr.constsResolve] using h, fun _ _ m _ _ φ => ?_⟩
  intro _ _ v h1 _ _
  exact ⟨by simp [Sem.WellDenoted], by simpa [Expr.eval] using (h1 (i, A) (by simp [Expr.fvarLeaves])).1⟩

theorem spine_cons {ops : CheckerOps CheckM} {env : Env} {d : Nat} {A B a : Expr} {as : List Expr} (h : ops.hasType env d a A = .ok true) : checkSpineAt ops env d (.forallE A B) (a :: as) = checkSpineAt ops env d (B.instantiate1 a) as := by
  rw [checkSpineAt, h]; rfl

/-- **The run of `checkSpineAt`**, at every model. -/
def SpR (env : Env) (M : Name → List Nat → V) (q : QCtx) (T : Nat → Expr) (E : Expr) (as : List Expr) : Prop :=
  ∀ env' ps s0 d, Stg q T env env' ps → E.constsResolve env' = true → checkSpineAt (semOps V env M s0) env' d E as = .ok ()

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_spine`.** -/
theorem Kx.spine (x : Kx V G g0 s) (Y : Gy G) {q : QCtx} {T : Nat → Expr} {p lpp nlp : W} {Lp : List W} (qb : QB x q T p lpp nlp Lp) {t a : W} {E : Expr} {as : List Expr} (hd : x.D t E) (ha : x.Ts a as) (hl : as.length < 2 ^ 32) (hcl : ∀ a ∈ as, a.looseBVarsBounded 0 = true) :
    wp (Nm.l_ind_spine C t a (nw as.length)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ ∀ m, y.P m → x.P m ∧ SpR G.env m.M q T E as) X s := by
  dsimp only [Nm.l_ind_spine, Nm.s_ind_spine]
  refine wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (i : Nat) (t' : W) (E' : Expr), vs = [nw i, t', a, nw as.length] ∧ i ≤ as.length ∧ x.Le x.top QsW y ∧ y.D t' E' ∧
    ∀ m, y.P m → x.P m ∧ ∀ env' ps s0 d, Stg q T G.env env' ps → E.constsResolve env' = true → E'.constsResolve env' = true ∧ checkSpineAt (semOps V G.env m.M s0) env' d E as = checkSpineAt (semOps V G.env m.M s0) env' d E' (as.drop i)) ?_
    ⟨x, 0, t, E, rfl, Nat.zero_le _, .refl _, hd, fun m hm => ⟨hm, fun _ _ _ _ _ h => ⟨h, rfl⟩⟩⟩))
  rintro vs s2 ⟨y, i, t', E', rfl, hi, xy, hd', hR⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < as.length := fun h => if1.1 z ((nw_ltI (by omega) hl).2 h)
    refine wp_pure ⟨y, xy, fun m hm => ⟨(hR m hm).1, fun env' ps s0 d h1 h2 => ?_⟩⟩
    rw [((hR m hm).2 env' ps s0 d h1 h2).2, List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)]
    cases E' <;> rfl
  have hlt : i < as.length := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) hl).1 h'))
  obtain ⟨tg, g1, g2⟩ := hd'.tag6
  refine wp_ev g1 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun h6 => ?_)
  obtain ⟨A, B, rfl⟩ := g2.1 (Classical.not_not.1 h6)
  obtain ⟨nA, nB, a1, a2, -, -, a3, a4⟩ := hd'.two (.inr (.inr rfl))
  obtain ⟨u, u1, u2⟩ := (xy.ts ha (Nat.le_refl _)).ld hlt
  generalize ea : as[i] = b at u2
  have hb : b.looseBVarsBounded 0 = true := hcl b (ea ▸ List.getElem_mem hlt)
  obtain ⟨tg', nb, g1', gb, g2'⟩ := u2.var
  have yd : y.Le y.top NoW y.dec := y.le_dec
  refine wp_ev (a := u) u1 (wp_ev g1' (wp_popS (wp_seqS ?_)))
  have go : ∀ (dd : W), (dd ≠ 0 → ∃ j, b = .fvar j A) → wp (PM.pure (SR.norm [dd, u, nw i, t', a, nw as.length])) (fun r s3 => ∃ dd : W, r = SR.norm [dd, u, nw i, t', a, nw as.length] ∧ (s3.mem = s2.mem ∧ s3.ffi = s2.ffi) ∧ (dd ≠ 0 → ∃ j, b = .fvar j A)) X s2.dec :=
    fun dd h => wp_pure ⟨dd, rfl, ⟨rfl, rfl⟩, h⟩
  refine wp.imp (Q := fun r s3 => ∃ dd : W, r = SR.norm [dd, u, nw i, t', a, nw as.length] ∧ (s3.mem = s2.mem ∧ s3.ffi = s2.ffi) ∧ (dd ≠ 0 → ∃ j, b = .fvar j A)) ?_ (fun r s3 h => ?_) fun _ _ _ q => q
  · refine wp_ite (fun q => ?_) fun q => go 0 fun h => absurd rfl h
    refine wp_ev gb (wp_ev a1 (wp_ite (fun q2 => go 1 fun _ => ?_) fun q2 => go 0 fun h => absurd rfl h))
    obtain ⟨j, U, rfl, hU⟩ := g2' q
    have : U = A := Bst.D.uniq a3 (q2 ▸ hU)
    exact ⟨j, by rw [this]⟩
  obtain ⟨dd, rfl, ⟨m1, f1⟩, hdd⟩ := h
  -- the test
  have xz : x.Le x.top QsW (y.still m1 f1) := xy.trans (y.le_still m1 f1) xy.top
  have go2 : ∀ {s4 : St σ} (z : Kx V G g0 s4) (r : W), x.Le x.top QsW z → y.Le 0 QsW z → r ≠ 0 → (∀ m, z.P m → y.P m ∧ ∀ env' ps s0 d, Stg q T G.env env' ps → A.constsResolve env' = true → b.constsResolve env' = true ∧ (semOps V G.env m.M s0).hasType env' d b A = .ok true) →
      wp (PM.pure (SR.norm [r, u, nw i, t', a, nw as.length])) (fun r' s5 => ∃ (z : Kx V G g0 s5) (r : W), r' = SR.norm [r, u, nw i, t', a, nw as.length] ∧ x.Le x.top QsW z ∧ y.Le 0 QsW z ∧ (r ≠ 0 → ∀ m, z.P m → y.P m ∧ ∀ env' ps s0 d, Stg q T G.env env' ps → A.constsResolve env' = true → b.constsResolve env' = true ∧ (semOps V G.env m.M s0).hasType env' d b A = .ok true)) X s4 :=
    fun z r h1 h2 _ h3 => wp_pure ⟨z, r, rfl, h1, h2, fun _ => h3⟩
  refine wp_seqS (wp.imp (Q := fun r' s5 => ∃ (z : Kx V G g0 s5) (r : W), r' = SR.norm [r, u, nw i, t', a, nw as.length] ∧ x.Le x.top QsW z ∧ y.Le 0 QsW z ∧ (r ≠ 0 → ∀ m, z.P m → y.P m ∧ ∀ env' ps s0 d, Stg q T G.env env' ps → A.constsResolve env' = true → b.constsResolve env' = true ∧ (semOps V G.env m.M s0).hasType env' d b A = .ok true)) ?_ (fun r s3 h => ?_) fun _ _ _ q => q)
  · refine wp_ite (fun q0 => ?_) fun q0 => go2 (y.still m1 f1) dd xz (y.le_still m1 f1) q0 fun m hm => ⟨(y.le_still (k := 0) (Z := NoW) m1 f1).p m hm, fun env' ps s0 d h1 h2 => ?_⟩
    · refine wp_ev (a := nA) (by show ld32 C s3.mem _ = _; rw [m1]; exact a1) ?_
      show wp (PM.call (Fd C Nm.prog (nm [113, 95, 104, 97, 115]) [u, nA]) _ _) _ _ _
      rw [Fd_q_has G.hctx]
      have xw : x.Le x.top QsW (y.still m1 f1).dec := xz.trans (y.still m1 f1).le_dec xz.top
      have yw : y.Le 0 QsW (y.still m1 f1).dec := (y.le_still m1 f1).trans ((y.still m1 f1).le_dec (k := 0)) (Nat.le_refl _)
      refine wp_call (((y.still m1 f1).dec.qHas Y (qb.move xw (Nat.le_refl _) fun _ q => q.nqb) (yw.den u2) (yw.den a3)).imp (fun r s4 ⟨z, z1, _, z3⟩ => wp_pure ⟨z, r, rfl, xw.trans z1 xw.top, yw.trans z1 (Nat.zero_le _), fun r0 m hm => ⟨yw.p m (z3 m hm).1, fun env' ps s0 d h1 h2 => ?_⟩⟩) fun _ _ _ q => wp_throw q)
      obtain ⟨cx, d', us, hA⟩ := (z3 m hm).2 r0
      exact ⟨(hA.sco (h1.qin none fun _ e => nomatch e)).2.1, hasOk hA h1⟩
    · obtain ⟨j, rfl⟩ := hdd q0
      exact ⟨by simpa [Expr.constsResolve] using h2, hasVar h2⟩
  obtain ⟨w', r, rfl, xw, yw, hr⟩ := h
  show wp (ite (r = 0) _ _) _ _ _
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q0 => ?_
  obtain ⟨nA', nB', b1, b2, -, -, -, b4⟩ := (yw.den hd').two (.inr (.inr rfl))
  have ww : w'.Le w'.top NoW w'.dec := w'.le_dec
  refine wp_ev (a := nB') b2 (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog (nm [120, 111, 95, 105, 110, 115, 116, 49]) [nB', u]) _ _) _ _ _
  rw [Fd_xo_inst1 G.hctx]
  refine wp_call ((w'.dec.inst1 (ww.den b4) (ww.den (yw.den u2))).imp (fun t2 s4 h => ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨z, z1, z2⟩ := h
  refine wp_pure (wp_pure ⟨z, i + 1, t2, _, ?_, hlt, xw.trans ((ww.no.trans z1.no ww.top)) xw.top, z2, fun m hm => ?_⟩)
  · show [nw i + nw 1, _, _, _] = _
    rw [nwA]
  · have hw := (ww.trans z1 ww.top).p m hm
    obtain ⟨k1, k2⟩ := hr q0 m hw
    refine ⟨xw.p m hw, fun env' ps s0 d h1 h2 => ?_⟩
    obtain ⟨n1, n2⟩ := (hR m k1).2 env' ps s0 d h1 h2
    simp only [Expr.constsResolve, Bool.and_eq_true] at n1
    obtain ⟨n3, n4⟩ := k2 env' ps s0 d h1 n1.1
    rw [instLift_one hb]
    exact ⟨ConLeche.Verify.res_instantiate1 n3 _ _ n1.2, by rw [n2, List.drop_eq_getElem_cons hlt, ea, spine_cons n4]⟩

/-! ### The telescope of a stored family -/

/-- `w` is the telescope of the family. -/
def Kx.FamOf (y : Kx V G g0 s) (cv : ConstantVal) (caps : IndCaps) (w : W) : Prop :=
  ∃ t', y.D w t' ∧ ∀ (ops : CheckerOps CheckM) (env' : Env), EnvX G.env env' → ops.whnf = ConLeche.whnf .verified false → familyTelescope ops env' cv caps = .ok t'

theorem Kx.Le.famOf {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {cv : ConstantVal} {caps : IndCaps} {w : W} (hd : x.FamOf cv caps w) : y.FamOf cv caps w := hd.imp fun _ q => ⟨h.den q.1, q.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_family_tele`.** -/
theorem Kx.famTele (x : Kx V G g0 s) (hw : x.Wc) {c : W} {I : Name} (hc : x.Nm c I) {cv : ConstantVal} {caps : IndCaps} (hI : G.env.find? I = some (.indInfo cv caps)) :
    wp (Nm.l_ind_family_tele C c) (x.Ret NoW (fun w _ y => y.FamOf cv caps w)) X s := by
  obtain ⟨j, rfl, hj, rfl⟩ := hc
  obtain ⟨w, w1, -, -, -, w5⟩ := x.rowK hj
  obtain ⟨n, q, r1, r2, r3, r4, r5, -⟩ := w5 cv caps hI
  have hcl : cv.type.looseBVarsBounded 0 = true := (x.Q.inv.ct.wf.consts _ (Env.find?_mem hI)).2.2.2.1
  dsimp only [Nm.l_ind_family_tele, Nm.s_ind_family_tele]
  refine wp_ev w1 (wp_ev r4 (wp_retS ?_))
  refine x.callR (x.dec.piResult ((x.le_dec (k := 0) (Z := NoW)).den r5)) fun u s1 y y1 yt ym hu => ?_
  have hu : y.D u cv.type.piResult := ((x.le_dec (k := 0) (Z := NoW)).den r5 |> fun _ => (y1 0 NoW).den (by exact hu))
  obtain ⟨tg, g1, g2⟩ := hu.tag2
  refine wp_ev g1 (wp_ite (fun q => wp_pure ⟨y, y1 _ _, cv.type, (y1 0 NoW).den r5, fun ops env' _ _ => ?_⟩) fun q => ?_)
  · obtain ⟨v, hv⟩ := g2.1 q
    unfold familyTelescope formerDefHeaded formerResSort; rw [hv]; rfl
  have hns : ∀ u, cv.type.piResult ≠ .sort u := fun u e => q (g2.2 ⟨u, e⟩)
  refine wp_ev (by rw [ym]; exact w1) (wp_ev (by rw [ym]; exact r1) (wp_ev (by rw [ym]; exact w1) (wp_ev (by rw [ym]; exact r2) (wp_popS ?_))))
  rw [nwA, Fd_redFormer G.hctx]
  have xd : x.Le x.top NoW y.dec := (y1 _ _).trans y.le_dec (y1 0 NoW).top
  refine wp_call ((y.dec.redFormer (xd.wc hw) (by omega) (xd.den r5) hcl).imp (fun w s2 ⟨z, z1, t', z2, z3⟩ => wp_pure ⟨z, xd.trans z1 xd.top, t', z2, fun ops env' h1 h2 => ?_⟩) fun _ _ _ q => wp_throw q)
  have e0 : formerDefHeaded cv = true := by
    unfold formerDefHeaded formerResSort
    cases h : cv.type.piResult <;> first | rfl | exact absurd h (hns _)
  unfold familyTelescope
  rw [e0]
  show (do let cvR ← reducedFormer ops env' cv (caps.nparams + caps.nIdx); pure cvR.type) = _
  rw [z3 ops cv env' h1 h2 rfl]; rfl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.spine
#print axioms ConPanqueque.Lift.Front.Kx.famTele
