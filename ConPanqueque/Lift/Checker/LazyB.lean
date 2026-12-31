import ConPanqueque.Lift.Checker.LazyH

/-!
# a round of `cv_lazy`

**`lzBody_wp`**: a round is the model's arm.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM (rankGt)
open NM.L2 (VRec State K VOK rowD AtomOps LvlCmp LitOps convPi2 sortEq2 unfHead2 vdOf headArgs2)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty ty1 : Gh} {b : W} {s s1 : St σ} {I I1 : IdMap} {fs fs1 : State} {N : Nat} {cmp : LvlCmp} {M : LzM}
  {A : Option Nat} {wt : W} {Re : Nat × Nat → K Bool} {n : Nat} {α : Type}

/-! ### Both sides unfold -/

set_option maxHeartbeats 1000000 in
theorem lzBoth_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (nu : unfHead2 fs u ≠ none) (nv : unfHead2 fs v ≠ none)
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt Re 10 Q)
    (hR : ∀ a2 b2 fs1 fs2 r fs', Runs (fun k => M.Uw k u) fs a2 fs1 → Runs (fun k => M.Uw k v) fs1 b2 fs2 → Runs (fun k => M.Lz k a2 b2 A) fs2 r fs' → Runs Re fs r fs') {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 : W} :
    wp (lzBoth C [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, 0, x11, I.V u, I.V v, wt]) Q X s := by
  unfold lzBoth
  refine H.unfC hN h hu nu rfl fun s1 e1 fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (wp_seqS (H.wc.call c1 st1.pre v1 rfl fun s2 a2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure ?_))
  have st2 := st1.trans st2
  have hv2 := vokUp st2.le hv
  refine H.unfC c2 st2.pre hv2 (by rw [unfHead2_le h.wf st2.le hv]; exact nv) (st2.ext.V v hv.2).symm fun s3 e2 fs3 I3 ty3 c3 st3 v3 r3 => wp_popS (H.wc.call c3 st3.pre v3 rfl fun s4 b2 fs4 I4 ty4 c4 st4 v4 r4 => wp_pure ?_)
  have st34 := st3.trans st4
  refine (o.cont s4 a2 b2 fs4 I4 ty4 c4 (st2.trans st34) (vokUp st34.le v2) v4 (fun r fs' hr => hR a2 b2 fs2 fs4 r fs' (r1.bind r2) (r3.bind r4) hr) _ ?_ ?_).2
  · rfl
  show [_, _, _] = [_, _, _]
  rw [st34.ext.V a2 v2.2]

/-! ### `app_rule` under a budget -/

/-- A write to the cells of the budget. -/
theorem EStep.fuel (hV : EnvN (lvlSvc hctx hD hX slot S)) (st : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) {a : W} (ha : FuelA a) (h8 : a.toNat % 8 = 0) (w : W) :
    st64 C s1.mem a w = some (upd1 s1.mem a w) ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 { s1 with mem := upd1 s1.mem a w } I1 fs1 := by
  obtain ⟨e1, e2⟩ := st.pre.fuelW hV ha h8 w
  exact ⟨e1, st.trans e2⟩

/-- What an attempt leaves on the stack. -/
def Tried (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (M : LzM) (nn N : Nat)
    (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (u v : Nat) (R : List W) (n : Nat) (vs : List W) (s' : St σ) : Prop :=
  ∃ (l : List W) (r : Bool) (fs' : State) (I' : IdMap) (ty' : Gh), vs = l ++ bw r :: R ∧ l.length = n ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Ap k u v) fs r fs'

set_option maxHeartbeats 2000000 in
theorem lzAtt_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) {R : List W} (e2 : R.getD 12 0 = I.V u) (e3 : R.getD 13 0 = I.V v) {g f y0 y : W} :
    wp (lzAtt C f g (y0 :: y :: R)) (fun o s' => ∃ vs, o = .norm vs ∧ Tried hctx hD hX slot S T M nn N ty b s I fs u v R 3 vs s') X s := by
  have hV := H.env
  unfold lzAtt
  refine wp_ev (a := s.mem 68719479336) (by exact EPre.fuelRd hV (by decide) (by decide) s.mem) ?_
  generalize s.mem 68719479336 = v6
  obtain ⟨k1, k2⟩ := (EStep.refl h).fuel hV (a := 68719479328) (by decide) (by decide) v6
  refine wp_upd (m := upd1 s.mem 68719479328 v6) (by exact k1) (wp_popS ?_)
  refine wp_seqM (fun vs s' => ∃ (v6 : W) (r : Bool) (fs' : State) (I' : IdMap) (ty' : Gh), vs = v6 :: g :: f :: y0 :: bw r :: R ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Ap k u v) fs r fs')
    (H.app.call (s := { s with mem := upd1 s.mem 68719479328 v6 }) (show s.clock ≤ N from hN) k2.pre hu hv e2 e3 fun s1 r fs1 I1 ty1 c1 st1 r1 => wp_pure ⟨v6, r, fs1, I1, ty1, rfl, c1, k2.trans st1, r1⟩) ?_
  rintro _ s1 ⟨w6, r, fs1, I1, ty1, rfl, c1, st1, r1⟩
  refine wp_seqM (fun vs s' => ∃ (v6 : W), vs = v6 :: g :: f :: y0 :: bw r :: R ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨w6, rfl, c1, st1⟩) ?_
  · refine wp_ev (by exact EPre.fuelRd hV (a := 68719479328) (by decide) (by decide) s1.mem) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨w6, rfl, c1, st1⟩)
    refine wp_ev (by exact EPre.fuelRd hV (a := 68719479344) (by decide) (by decide) s1.mem) ?_
    generalize s1.mem 68719479344 = c
    obtain ⟨j1, j2⟩ := st1.fuel hV (a := 68719479344) (by decide) (by decide) (c + 1)
    refine wp_upd (m := upd1 s1.mem 68719479344 (c + 1)) (by exact j1) (wp_popS (wp_seqM (fun vs s' => ∃ z v6 : W, vs = z :: v6 :: g :: f :: y0 :: bw r :: R ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1)
      (wp_ite (fun _ => wp_pure ⟨_, _, rfl, c1, j2⟩) fun _ => wp_ite (fun _ => wp_pure ⟨_, _, rfl, c1, j2⟩) fun _ => wp_pure ⟨_, _, rfl, c1, j2⟩) ?_))
    rintro _ s2 ⟨z, v6, rfl, c2, st2⟩
    obtain ⟨j3, j4⟩ := st2.fuel hV (a := 68719479336) (by decide) (by decide) v6
    exact wp_upd (m := upd1 s2.mem 68719479336 v6) (by exact j3) (wp_pure ⟨v6, rfl, c2, j4⟩)
  rintro _ s2 ⟨v6, rfl, c2, st2⟩
  obtain ⟨j3, j4⟩ := st2.fuel hV (a := 68719479328) (by decide) (by decide) 18446744073709551615
  exact wp_upd (m := upd1 s2.mem 68719479328 18446744073709551615) (by exact j3) (wp_pure ⟨_, rfl, [g, f, y0], r, fs1, I1, ty1, rfl, rfl, c2, j4, r1⟩)

set_option maxHeartbeats 2000000 in
theorem lzAts_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) {R : List W} (e2 : R.getD 12 0 = I.V u) (e3 : R.getD 13 0 = I.V v) {g f y0 y : W} :
    wp (lzAts C f g (y0 :: y :: R)) (fun o s' => ∃ vs, o = .norm vs ∧ Tried hctx hD hX slot S T M nn N ty b s I fs u v R 3 vs s') X s := by
  have hV := H.env
  unfold lzAts
  refine wp_ev (a := s.mem 68719479352) (by exact EPre.fuelRd hV (by decide) (by decide) s.mem) ?_
  generalize s.mem 68719479352 = v6
  obtain ⟨k1, k2⟩ := (EStep.refl h).fuel hV (a := 68719479328) (by decide) (by decide) v6
  refine wp_upd (m := upd1 s.mem 68719479328 v6) (by exact k1) (wp_popS ?_)
  refine wp_seqM (fun vs s' => ∃ (r : Bool) (fs' : State) (I' : IdMap) (ty' : Gh), vs = v6 :: g :: f :: y0 :: bw r :: R ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Ap k u v) fs r fs')
    (H.app.call (s := { s with mem := upd1 s.mem 68719479328 v6 }) (show s.clock ≤ N from hN) k2.pre hu hv e2 e3 fun s1 r fs1 I1 ty1 c1 st1 r1 => wp_pure ⟨r, fs1, I1, ty1, rfl, c1, k2.trans st1, r1⟩) ?_
  rintro _ s1 ⟨r, fs1, I1, ty1, rfl, c1, st1, r1⟩
  refine wp_ev (by exact EPre.fuelRd hV (a := 68719479328) (by decide) (by decide) s1.mem) ?_
  generalize s1.mem 68719479328 = c
  refine wp_popS (wp_seqM (fun vs s' => ∃ f : W, vs = c :: v6 :: g :: f :: y0 :: bw r :: R ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1)
    (wp_ite (fun _ => wp_pure ⟨_, rfl, c1, st1⟩) fun _ => wp_pure ⟨_, rfl, c1, st1⟩) ?_)
  rintro _ s2 ⟨f, rfl, c2, st2⟩
  refine wp_seqM (fun vs s' => vs = c :: v6 :: g :: f :: y0 :: bw r :: R ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1)
    (wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, c2, st2⟩) fun _ => wp_pure ⟨rfl, c2, st2⟩) fun _ => wp_pure ⟨rfl, c2, st2⟩) ?_
  · obtain ⟨j3, j4⟩ := st2.fuel hV (a := 68719479352) (by decide) (by decide) (v6 >>> 1)
    exact wp_upd (m := upd1 s2.mem 68719479352 (v6 >>> 1)) (by exact j3) (wp_pure ⟨rfl, c2, j4⟩)
  rintro _ s3 ⟨rfl, c3, st3⟩
  obtain ⟨j3, j4⟩ := st3.fuel hV (a := 68719479328) (by decide) (by decide) f
  exact wp_upd (m := upd1 s3.mem 68719479328 f) (by exact j3) (wp_pure ⟨_, rfl, [g, f, y0], r, fs1, I1, ty1, rfl, rfl, c3, j4, r1⟩)

set_option maxHeartbeats 1000000 in
theorem lzNo_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) {R : List W} (e2 : R.getD 12 0 = I.V u) (e3 : R.getD 13 0 = I.V v) {g f y0 y : W} :
    wp (lzNo C f g (y0 :: y :: R)) (fun o s' => ∃ vs, o = .norm vs ∧ Tried hctx hD hX slot S T M nn N ty b s I fs u v R 3 vs s') X s := by
  have hV := H.env
  unfold lzNo
  obtain ⟨k1, k2⟩ := (EStep.refl h).fuel hV (a := 68719479328) (by decide) (by decide) 0
  refine wp_upd (m := upd1 s.mem 68719479328 0) (by exact k1) ?_
  refine wp_seqM (fun vs s' => ∃ (r : Bool) (fs' : State) (I' : IdMap) (ty' : Gh), vs = g :: f :: y0 :: bw r :: R ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Ap k u v) fs r fs')
    (H.app.call (s := { s with mem := upd1 s.mem 68719479328 0 }) (show s.clock ≤ N from hN) k2.pre hu hv e2 e3 fun s1 r fs1 I1 ty1 c1 st1 r1 => wp_pure ⟨r, fs1, I1, ty1, rfl, c1, k2.trans st1, r1⟩) ?_
  rintro _ s1 ⟨r, fs1, I1, ty1, rfl, c1, st1, r1⟩
  obtain ⟨j3, j4⟩ := st1.fuel hV (a := 68719479328) (by decide) (by decide) f
  exact wp_upd (m := upd1 s1.mem 68719479328 f) (by exact j3) (wp_pure ⟨_, rfl, [g, f, y0], r, fs1, I1, ty1, rfl, rfl, c1, j4, r1⟩)

set_option maxHeartbeats 2000000 in
theorem lzApp_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v ca : Nat} (hu : VOK fs u) (hv : VOK fs v) (hca : ca < 2 ^ 27) (hka : (fs.ct ca).kind = 2)
    {R : List W} (e1 : R.getD 3 0 = nw ca) (e2 : R.getD 12 0 = I.V u) (e3 : R.getD 13 0 = I.V v) {y0 y : W} {Q : SR → St σ → Prop}
    (hQ1 : ∀ s' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => M.Ap k u v) fs true fs' → Q (.retv 1) s')
    (hQ0 : ∀ s' fs' I' ty' y0 y, s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => M.Ap k u v) fs false fs' → Q (.norm (y0 :: y :: R)) s') :
    wp (lzApp C (y0 :: y :: R)) Q X s := by
  obtain ⟨w, w3, q'⟩ := H.ct _ _ _ _ _ h.tab ca hca
  obtain ⟨-, -, fl, f1, -⟩ := q'.dfn hka
  unfold lzApp
  refine wp_ev (by exact EPre.fuelRd H.env (a := 68719479328) (by decide) (by decide) s.mem) ?_
  generalize s.mem 68719479328 = f
  refine wp_ev (a := w) (by show ld32 C s.mem (98784247808 + R.getD 3 0 <<< (2 : Nat)) = _; rw [e1]; exact w3) (wp_ev (a := fl) (by exact f1) (wp_popS ?_))
  refine wp_seqM (fun vs s' => Tried hctx hD hX slot S T M nn N ty b s I fs u v R 3 vs s') (wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => ?_) fun _ => ?_) fun _ => ?_) fun _ => ?_) ?_
  · exact (lzAtt_wp H hN h hu hv e2 e3).imp (by rintro _ s' ⟨vs, rfl, q⟩; exact q) fun _ _ _ x => x
  · exact H.app.call hN h hu hv e2 e3 fun s1 r fs1 I1 ty1 c1 st1 r1 => wp_pure ⟨[_, _, _], r, fs1, I1, ty1, rfl, rfl, c1, st1, r1⟩
  · exact (lzAts_wp H hN h hu hv e2 e3).imp (by rintro _ s' ⟨vs, rfl, q⟩; exact q) fun _ _ _ x => x
  · exact (lzNo_wp H hN h hu hv e2 e3).imp (by rintro _ s' ⟨vs, rfl, q⟩; exact q) fun _ _ _ x => x
  rintro _ s1 ⟨l, r, fs1, I1, ty1, rfl, hl, c1, st1, r1⟩
  obtain ⟨g, f, y0, rfl⟩ : ∃ g f y0, l = [g, f, y0] := by
    match l, hl with
    | [g, f, y0], _ => exact ⟨g, f, y0, rfl⟩
  cases r with
  | false => exact wp_ite (fun _ => wp_pure (hQ0 s1 fs1 I1 ty1 _ _ c1 st1 r1)) fun q => absurd rfl q
  | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (hQ1 s1 fs1 I1 ty1 c1 st1 r1)

/-! ### The same head -/

set_option maxHeartbeats 2000000 in
/-- Both sides, unfolded once where the arguments are constructors. -/
theorem lzMeet_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (nu : unfHead2 fs u ≠ none) (nv : unfHead2 fs v ≠ none) (hne : u ≠ v)
    {R : List W} (e2 : R.getD 12 0 = I.V u) (e3 : R.getD 13 0 = I.V v) (w : W) {Q : SR → St σ → Prop}
    (hQ : ∀ s' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => NM.L2.meet2 (M.Uw k) u v) fs true fs' → Q (.retv 1) s') :
    wp (lzMeet C w R) (midQ (fun vs s' => ∃ (y0 : W) (fs' : State) (I' : IdMap) (ty' : Gh), vs = y0 :: 0 :: R ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => NM.L2.meet2 (M.Uw k) u v) fs false fs') Q) X s := by
  unfold lzMeet
  refine wp_ite (fun q => wp_pure ⟨_, fs, I, ty, by rw [q], hN, .refl h, runs_meet_no hne⟩) fun _ => ?_
  refine H.unfC hN h hu nu e2 fun s1 e1 fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (H.wc.call c1 st1.pre v1 rfl fun s2 a2 fs2 I2 ty2 c2 st2 v2 r2 => wp_popS ?_)
  have st2 := st1.trans st2
  have hv2 := vokUp st2.le hv
  refine H.unfC c2 st2.pre hv2 (by rw [unfHead2_le h.wf st2.le hv]; exact nv) (e3.trans (st2.ext.V v hv.2).symm) fun s3 e2 fs3 I3 ty3 c3 st3 v3 r3 => wp_popS (H.wc.call c3 st3.pre v3 rfl fun s4 b2 fs4 I4 ty4 c4 st4 v4 r4 => ?_)
  have st34 := st3.trans st4
  have st := st2.trans st34
  have run : Runs (fun k => NM.L2.meet2 (M.Uw k) u v) fs (decide (a2 = b2)) fs4 := runs_meet 1 1 (runs_un_one (r1.bind r2)) (runs_un_one (r3.bind r4))
  rw [← st34.ext.V a2 v2.2]
  refine wp_ite (fun q => ?_) fun q => ?_
  · rw [decide_eq_true (st34.pre.V_inj (vokUp st34.le v2) v4 q)] at run
    exact wp_pure (hQ s4 fs4 I4 ty4 c4 st run)
  · rw [decide_eq_false fun e => q (by rw [e])] at run
    exact wp_pure ⟨_, fs4, I4, ty4, rfl, c4, st, run⟩

/-- The outcome of the test at the same head. -/
def HdR (M : LzM) (ca cb u v : Nat) (fs : State) (r : Bool) (fs' : State) : Prop := ∃ fsm, Runs (fun k => NM.L2.meet2 (M.Uw k) u v) fs false fsm ∧ Runs (tryR M.At ca cb u v) fsm r fs'

set_option maxHeartbeats 2000000 in
theorem lzHead_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v) (hne : u ≠ v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) {ca cb : Nat} (hca : ca < 2 ^ 27) (hcb : cb < 2 ^ 27) (hka : (fs.ct ca).kind = 2) (nu : unfHead2 fs u ≠ none) (nv : unfHead2 fs v ≠ none) {Q : SR → St σ → Prop}
    (hQ1 : ∀ s' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => NM.L2.meet2 (M.Uw k) u v) fs true fs' → Q (.retv 1) s')
    (hQ : ∀ s' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → HdR M ca cb u v fs true fs' → Q (.retv 1) s') {x0 x1 x4 x5 x6 x7 x11 : W} :
    wp (lzHead C [x0, x1, nw cb, nw ca, x4, x5, x6, x7, tagW rv, tagW ru, 0, x11, I.V u, I.V v, wt]) (midQ (fun vs s' => ∃ fs' I' ty', vs = [x0, x1, nw cb, nw ca, x4, x5, x6, x7, tagW rv, tagW ru, 0, x11, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ HdR M ca cb u v fs false fs') Q) X s := by
  obtain ⟨-, gu⟩ := h.vtag hu.1 hru; obtain ⟨-, gv⟩ := h.vtag hv.1 hrv
  have ku : tagW ru = 11 ↔ ru.kind = 7 := (tagW_kind gu).2.2.1
  have kv : tagW rv = 11 ↔ rv.kind = 7 := (tagW_kind gv).2.2.1
  have no : (ca = cb → ¬ (ru.kind = 7 ∧ rv.kind = 7 ∧ (argsD fs u).length = (argsD fs v).length)) → ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ N →
      ∃ fs' I' ty', [x0, x1, nw cb, nw ca, x4, x5, x6, x7, tagW rv, tagW ru, 0, x11, I.V u, I.V v, wt] = [x0, x1, nw cb, nw ca, x4, x5, x6, x7, tagW rv, tagW ru, 0, x11, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ HdR M ca cb u v fs false fs' := fun e s' m1 m2 c => by
    refine ⟨fs, I, ty, rfl, c, (EStep.refl h).at m1 m2, fs, runs_meet_no hne, ?_⟩
    unfold tryR
    by_cases q : ca = cb
    · simp only [ite_eq_left q]
      exact H.at_ _ _ _ _ _ (H.apn fs u v (by rw [NM.L2.rowD_of hru, NM.L2.rowD_of hrv]; exact e q))
    · simp only [ite_eq_right q]; exact .pure _ _
  unfold lzHead
  refine wp_ite (fun q => ?_) fun q => wp_pure (no (fun e => absurd (by rw [e]; rfl) q) s rfl rfl hN)
  obtain rfl : ca = cb := nw_inj (by omega) (by omega) q
  refine wp_ite (fun q => wp_pure (no (fun _ e => and2_zero.mp q ⟨ku.mpr e.1, kv.mpr e.2.1⟩) s rfl rfl hN)) fun q => ?_
  have q : tagW ru = 11 ∧ tagW rv = 11 := Decidable.not_not.mp fun e => q (and2_zero.mpr e)
  have q1 := ku.mp q.1; have q2 := kv.mp q.2
  obtain ⟨hd, as, rfl⟩ : ∃ hd as, ru = .app hd as := by cases ru <;> first | exact ⟨_, _, rfl⟩ | exact absurd q1 (by simp [VRec.kind])
  obtain ⟨hd', as', rfl⟩ : ∃ hd as, rv = .app hd as := by cases rv <;> first | exact ⟨_, _, rfl⟩ | exact absurd q2 (by simp [VRec.kind])
  obtain ⟨l1, ⟨w1, a1, a2⟩, -⟩ := h.vspine hu.1 hru
  obtain ⟨l2, ⟨w2, a3, a4⟩, -⟩ := h.vspine hv.1 hrv
  have el : (argsD fs u).length = as.length ∧ (argsD fs v).length = as'.length := by unfold argsD; rw [hru, hrv]; exact ⟨rfl, rfl⟩
  refine wp_ev (a := w1) (by exact a1) (wp_ev (a := w2) (by exact a3) (wp_ite (fun q3 => ?_) fun q3 => wp_pure (no (fun _ e => q3 (a2.trans ((by rw [← el.1, ← el.2, e.2.2] : nw as.length = nw as'.length).trans a4.symm))) s rfl rfl hN)))
  refine wp_call ((cv_ctorarg_wp (s := s.dec) H.env H.ct h.dec hu hv hru hrv (nw_inj (by omega) (by omega) ((a2.symm.trans q3).trans a4))).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s1 ⟨m1, m2, m3⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s1 I fs := (EStep.refl h).at m1 m2
  have c1 : s1.clock ≤ N := Nat.le_trans m3 (Nat.le_trans (Nat.sub_le _ _) hN)
  refine wp_popS (wp_seqI _ (lzMeet_wp H c1 st1.pre hu hv nu nv hne rfl rfl w (Q := popQ (fun vs => vs.tail.tail) (midQ _ Q)) fun s2 fs2 I2 ty2 c2 st2 r2 => hQ1 s2 fs2 I2 ty2 c2 (st1.trans st2) r2) ?_)
  rintro _ s2 ⟨y0, fs2, I2, ty2, rfl, c2, st2, r2⟩
  have st2 := st1.trans st2
  have hR : ∀ {r : Bool} {fs' : State}, Runs (fun k => M.Ap k u v) fs2 r fs' → HdR M ca ca u v fs r fs' := fun hr => ⟨fs2, r2, by unfold tryR; simp only [ite_true]; exact H.at_ _ _ _ _ _ hr⟩
  refine lzApp_wp (R := [x0, x1, nw ca, nw ca, x4, x5, x6, x7, tagW (.app hd' as'), tagW (.app hd as), 0, x11, I.V u, I.V v, wt]) H c2 st2.pre (vokUp st2.le hu) (vokUp st2.le hv) hca (by rw [st2.le.ct]; exact hka) rfl (st2.ext.V u hu.2).symm (st2.ext.V v hv.2).symm (fun s3 fs3 I3 ty3 c3 st3 r3 => hQ s3 fs3 I3 ty3 c3 (st2.trans st3) (hR r3)) fun s3 fs3 I3 ty3 y0 y c3 st3 r3 => ?_
  have st3 := st2.trans st3
  exact ⟨fs3, I3, ty3, by rw [st3.ext.V u hu.2, st3.ext.V v hv.2]; rfl, c3, st3, hR r3⟩

/-! ### The ranks -/

theorem rk_lt {ra rb : Option Nat} (ha : ∀ r, ra = some r → r < 18446744073709551615) (hb : ∀ r, rb = some r → r < 18446744073709551615) : rkW rb < rkW ra ↔ rankGt ra rb = true := by
  have e : (18446744073709551615 : W).toNat = 18446744073709551615 := rfl
  cases ra with
  | none =>
    cases rb with
    | none => simp [rkW, rankGt]
    | some y =>
      have := hb y rfl
      simp only [rkW, rankGt, iff_true]
      rw [BitVec.lt_def, e, BitVec.toNat_ofNat]; omega
  | some x =>
    have h1 := ha x rfl
    cases rb with
    | none =>
      simp only [rkW, rankGt, Bool.false_eq_true, iff_false]
      rw [BitVec.lt_def, e, BitVec.toNat_ofNat]; omega
    | some y =>
      have h2 := hb y rfl
      simp only [rkW, rankGt, decide_eq_true_iff]
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 2000000 in
/-- The lower side, unfolded a few times, against the higher one. -/
theorem lzLow_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hne : u ≠ v) (nu : unfHead2 fs u ≠ none) (nv : unfHead2 fs v ≠ none) {ra rb : W} (hr : ra ≠ rb)
    {Q : SR → St σ → Prop} (hQ : ∀ s' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => NM.L2.meet2 (M.Uw k) u v) fs true fs' → Q (.retv 1) s') {x0 x1 x2 x3 x4 x5 x6 x7 x9 : W} :
    wp (lzLow C ra rb [x0, x1, x2, x3, x4, x5, x6, x7, 0, x9, I.V u, I.V v, wt]) (midQ (fun vs s' => ∃ x9 fs' I' ty', vs = [rb, ra, x0, x1, x2, x3, x4, x5, x6, x7, 0, x9, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => NM.L2.meet2 (M.Uw k) u v) fs false fs') Q) X s := by
  have no : ∀ x9', midQ (fun vs s' => ∃ x9 fs' I' ty', vs = [rb, ra, x0, x1, x2, x3, x4, x5, x6, x7, 0, x9, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => NM.L2.meet2 (M.Uw k) u v) fs false fs') Q (.norm [rb, ra, x0, x1, x2, x3, x4, x5, x6, x7, 0, x9', I.V u, I.V v, wt]) s := fun x9' => ⟨x9', fs, I, ty, rfl, hN, .refl h, runs_meet_no hne⟩
  unfold lzLow
  refine wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => wp_ite (fun _ => ?_) fun _ => wp_pure (no 1)) fun _ => wp_ite (fun _ => ?_) fun _ => wp_pure (no 1)) fun q => absurd (Decidable.not_not.mp q) hr) fun _ => wp_pure (no x9)
  · refine wp_callC (N := N) hN (fun _ => cv_low_wp (s := s.dec) H (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hv hu nv (Ne.symm hne) ra) ?_
    rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨⟨m, b2, r1, e⟩, rfl⟩, st1⟩
    have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
    have run := runs_meet (Uw := M.Uw) (u := u) 0 m runs_un_zero r1.runs
    rw [show decide (u = b2) = r from e ▸ decide_eq_decide.mpr eq_comm] at run
    cases r with
    | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (hQ s1 fs1 I1 ty1 c1 st1 run)
    | false => exact wp_ite (fun _ => wp_pure ⟨1, fs1, I1, ty1, by rw [st1.ext.V u hu.2, st1.ext.V v hv.2]; rfl, c1, st1, run⟩) fun q => absurd rfl q
  · refine wp_callC (N := N) hN (fun _ => cv_low_wp (s := s.dec) H (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hu hv nu hne rb) ?_
    rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨⟨m, a2, r1, e⟩, rfl⟩, st1⟩
    have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
    have run := runs_meet (Uw := M.Uw) (v := v) m 0 r1.runs runs_un_zero
    rw [← e] at run
    cases r with
    | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (hQ s1 fs1 I1 ty1 c1 st1 run)
    | false => exact wp_ite (fun _ => wp_pure ⟨1, fs1, I1, ty1, by rw [st1.ext.V u hu.2, st1.ext.V v hv.2]; rfl, c1, st1, run⟩) fun q => absurd rfl q

set_option maxHeartbeats 2000000 in
/-- Different ranks: the higher one unfolds. -/
theorem lzHigh_ne (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (nu : unfHead2 fs u ≠ none) (nv : unfHead2 fs v ≠ none)
    {ra rb : Option Nat} {ca cb : Nat} (g1 : rkW rb < rkW ra ↔ rankGt ra rb = true) (g2 : rkW ra < rkW rb ↔ rankGt rb ra = true) (hr : rkW ra ≠ rkW rb)
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (dlB M.Uw M.At M.Lz ra rb ca cb u v A) 10 Q) {x2 x3 x4 x5 x6 x7 x8 x9 x11 : W} :
    wp (lzHigh C [rkW rb, rkW ra, x2, x3, x4, x5, x6, x7, x8, x9, 0, x11, I.V u, I.V v, wt]) Q X s := by
  have o1 := o.pop
  unfold lzHigh
  by_cases q : rkW rb < rkW ra
  · refine wp_seqS (wp_ite (fun _ => ?_) fun q' => absurd q q')
    refine H.unfC hN h hu nu rfl fun s1 e1 fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (wp_seqS (H.wc.call c1 st1.pre v1 rfl fun s2 a2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure (wp_pure ?_)))
    have st2 := st1.trans st2
    refine (o.cont s2 a2 v fs2 I2 ty2 c2 st2 v2 (vokUp st2.le hv) (fun r fs' hr => runs_dl_gtA (g1.mp q) (r1.bind r2) hr) _ ?_ ?_).1
    · rfl
    show [_, _, _] = [_, _, _]
    rw [st2.ext.V v hv.2]
  refine wp_seqS (wp_ite (fun q' => absurd q' q) fun _ => wp_pure ?_)
  have q' : rkW ra < rkW rb := by
    rw [BitVec.lt_def] at q ⊢
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt q) fun e => hr (BitVec.eq_of_toNat_eq e)
  refine wp_seqS (wp_ite (fun _ => ?_) fun q2 => absurd q' q2)
  refine H.unfC hN h hv nv rfl fun s1 e1 fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (wp_seqS (H.wc.call c1 st1.pre v1 rfl fun s2 a2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure (wp_pure ?_)))
  have st2 := st1.trans st2
  refine (o.cont s2 u a2 fs2 I2 ty2 c2 st2 (vokUp st2.le hu) v2 (fun r fs' hr => runs_dl_gtB (fun e => q (g1.mpr e)) (g2.mp q') (r1.bind r2) hr) _ ?_ ?_).1
  · rfl
  show [_, _, _] = [_, _, _]
  rw [st2.ext.V u hu.2]

set_option maxHeartbeats 2000000 in
theorem lzRank_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v) (hne : u ≠ v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) {ca cb : Nat} (hca : ca < 2 ^ 27) (hcb : cb < 2 ^ 27) (hka : (fs.ct ca).kind = 2) (hkb : (fs.ct cb).kind = 2)
    (nu : unfHead2 fs u = some ((fs.ct ca).rank, (fs.ct ca).reg, ca)) (nv : unfHead2 fs v = some ((fs.ct cb).rank, (fs.ct cb).reg, cb))
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Dl cmp k u v A) 8 Q) {x2 x3 x4 x5 x9 : W} :
    wp (lzRank C [nw cb, nw ca, x2, x3, x4, x5, tagW rv, tagW ru, 0, x9, I.V u, I.V v, wt]) Q X s := by
  obtain ⟨wa, w1, qa⟩ := H.ct _ _ _ _ _ h.tab ca hca
  obtain ⟨wb, w2, qb⟩ := H.ct _ _ _ _ _ h.tab cb hcb
  obtain ⟨a1, a2, -⟩ := qa.dfn hka
  obtain ⟨b1, b2, -⟩ := qb.dfn hkb
  have g1 := rk_lt a2 b2; have g2 := rk_lt b2 a2
  have o2 := o.pop2
  have nu' : unfHead2 fs u ≠ none := by rw [nu]; exact Option.some_ne_none _
  have nv' : unfHead2 fs v ≠ none := by rw [nv]; exact Option.some_ne_none _
  unfold lzRank
  refine wp_ev (a := wa) (by exact w1) (wp_ev (a := rkW (fs.ct ca).rank) (by exact a1) (wp_ev (a := wb) (by exact w2) (wp_ev (a := rkW (fs.ct cb).rank) (by exact b1) (wp_popS ?_))))
  have meet : ∀ s' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => NM.L2.meet2 (M.Uw k) u v) fs true fs' → popQ (fun vs => vs.tail.tail) Q (.retv 1) s' :=
    fun s1 fs1 I1 ty1 c1 st1 r1 => o2.ret s1 true fs1 I1 ty1 c1 st1 (runs_dl_meet nu nv r1)
  by_cases hr : rkW (fs.ct ca).rank = rkW (fs.ct cb).rank
  · -- the same rank
    have q1 : ¬ rkW (fs.ct cb).rank < rkW (fs.ct ca).rank := by rw [hr, BitVec.lt_def]; exact Nat.lt_irrefl _
    have q2 : ¬ rkW (fs.ct ca).rank < rkW (fs.ct cb).rank := by rw [hr, BitVec.lt_def]; exact Nat.lt_irrefl _
    have p1 : ¬ rankGt (fs.ct ca).rank (fs.ct cb).rank = true := fun e => q1 (g1.mpr e)
    have p2 : ¬ rankGt (fs.ct cb).rank (fs.ct ca).rank = true := fun e => q2 (g2.mpr e)
    refine wp_seqI (fun vs s' => vs = [rkW (fs.ct cb).rank, rkW (fs.ct ca).rank, nw cb, nw ca, x2, x3, x4, x5, tagW rv, tagW ru, 0, x9, I.V u, I.V v, wt] ∧ s = s')
      (wp_ite (fun _ => wp_ite (fun q => absurd hr q) fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    unfold lzHigh
    refine wp_seqS (wp_ite (fun q => absurd q q1) fun _ => wp_pure (wp_seqS (wp_ite (fun q => absurd q q2) fun _ => wp_pure ?_)))
    refine wp_seqI _ (lzHead_wp H hN h hu hv hne hru hrv hca hcb hka nu' nv' (Q := popQ (fun vs => vs.tail.tail) Q) meet
      fun s1 fs1 I1 ty1 c1 st1 ⟨fsm, m1, r1⟩ => o2.ret s1 true fs1 I1 ty1 c1 st1 (runs_dl_miss nu nv m1 (runs_dl_yes p1 p2 r1))) ?_
    rintro _ s1 ⟨fs1, I1, ty1, rfl, c1, st1, fsm, m1, r1⟩
    exact lzBoth_wp H c1 st1.pre (vokUp st1.le hu) (vokUp st1.le hv) (by rw [unfHead2_le h.wf st1.le hu]; exact nu') (by rw [unfHead2_le h.wf st1.le hv]; exact nv')
      (Re := fun k => M.Uw k u >>= fun a₂ => M.Uw k v >>= fun b₂ => M.Lz k a₂ b₂ A)
      (o2.step st1 fun r fs2 hr => runs_dl_miss nu nv m1 (runs_dl_both p1 p2 r1 hr)) fun a2 b2 fs1 fs2 r fs' h1 h2 h3 => h1.bind (h2.bind h3)
  · refine wp_seqI _ (lzLow_wp H hN h hu hv hne nu' nv' hr (Q := popQ (fun vs => vs.tail.tail) Q) meet) ?_
    rintro _ s1 ⟨x9, fs1, I1, ty1, rfl, c1, st1, m1⟩
    exact lzHigh_ne H c1 st1.pre (vokUp st1.le hu) (vokUp st1.le hv) (by rw [unfHead2_le h.wf st1.le hu]; exact nu') (by rw [unfHead2_le h.wf st1.le hv]; exact nv') g1 g2 hr
      (o2.step st1 fun r fs2 hr => runs_dl_miss nu nv m1 hr)

/-! ### One side unfolds -/

set_option maxHeartbeats 2000000 in
theorem lzOne_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v) (hne' : u ≠ v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) {ua ub : W} (ha : UnfW fs u ua) (hb : UnfW fs v ub) (hne : ¬ (ua ||| ub) = 0)
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Dl cmp k u v A) 8 Q) {x2 x3 x4 x5 x9 : W} :
    wp (lzOne C [ub, ua, x2, x3, x4, x5, tagW rv, tagW ru, 0, x9, I.V u, I.V v, wt]) Q X s := by
  have nz : ∀ {c : Nat}, 0 < c → c < 2 ^ 27 → nw c ≠ 0 := fun a b e => by have := nw_inj (b := 0) (by omega) (by decide) e; omega
  have o1 := o.pop
  have o2 := o1.pop
  unfold lzOne
  rcases hb with ⟨nv, rfl⟩ | ⟨cb, nv, rfl, c1, c2, c3⟩
  · -- the right side does not
    obtain ⟨ca, nu, rfl, a1, a2, a3⟩ : ∃ c, unfHead2 fs u = some ((fs.ct c).rank, (fs.ct c).reg, c) ∧ ua = nw c ∧ 0 < c ∧ c < 2 ^ 27 ∧ (fs.ct c).kind = 2 := by
      rcases ha with ⟨-, rfl⟩ | ha
      · exact absurd (by decide) hne
      · exact ha
    refine wp_seqS (wp_ite (fun _ => H.oneC hN h hv hu fun s1 oo fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (wp_seqS ?_)) fun q => absurd rfl q)
    have hu1 := vokUp st1.le hu
    have eu := (st1.ext.V u hu.2).symm
    cases oo with
    | some p =>
      refine wp_ite (fun q => absurd q (st1.pre.V_ne (v1 p rfl))) fun _ => wp_pure (wp_pure ?_)
      refine (o1.cont s1 u p fs1 I1 ty1 c1 st1 hu1 (v1 p rfl) (fun r fs' hr => runs_dl_L1 nu nv r1 hr) _ ?_ ?_).1
      · rfl
      show [_, _, _] = [_, _, _]
      rw [← eu]; rfl
    | none =>
      refine wp_ite (fun _ => wp_ite (fun _ => ?_) fun _ => ?_) fun q => absurd rfl q
      · refine H.wh.call c1 st1.pre hu1 eu fun s3 a2 fs3 I3 ty3 c3 st3 v3 r3 => wp_pure (wp_pure (X := X) ?_)
        have st3' := st1.trans st3
        refine (o1.cont s3 a2 v fs3 I3 ty3 c3 st3' v3 (vokUp st3'.le hv) (fun r fs' hr => runs_dl_L2 nu nv r1 (runs_go_all r3) hr) _ ?_ ?_).1
        · rfl
        show [_, _, _] = [_, _, _]
        rw [st3'.ext.V v hv.2]
      refine H.unfC c1 st1.pre hu1 (by rw [unfHead2_le h.wf st1.le hu, nu]; exact Option.some_ne_none _) eu fun s2 e2 fs2 I2 ty2 c2 st2 v2 r2 => wp_popS (H.wc.call c2 st2.pre v2 rfl fun s3 a2 fs3 I3 ty3 c3 st3 v3 r3 => wp_pure (wp_pure (X := X) ?_))
      have st3' := st1.trans (st2.trans st3)
      refine (o2.cont s3 a2 v fs3 I3 ty3 c3 st3' v3 (vokUp st3'.le hv) (fun r fs' hr => runs_dl_L2 nu nv r1 (runs_go_one (r2.bind r3)) hr) _ ?_ ?_).1
      · rfl
      show [_, _, _] = [_, _, _]
      rw [st3'.ext.V v hv.2]
  refine wp_seqS (wp_ite (fun q => absurd q (nz c1 c2)) fun _ => wp_pure ?_)
  rcases ha with ⟨nu, rfl⟩ | ⟨ca, nu, rfl, a1, a2, a3⟩
  · refine wp_seqS (wp_ite (fun _ => H.oneC hN h hu hv fun s1 oo fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (wp_seqS ?_)) fun q => absurd rfl q)
    have hv1 := vokUp st1.le hv
    have ev := (st1.ext.V v hv.2).symm
    cases oo with
    | some p =>
      refine wp_ite (fun q => absurd q (st1.pre.V_ne (v1 p rfl))) fun _ => wp_pure (wp_pure ?_)
      refine (o1.cont s1 p v fs1 I1 ty1 c1 st1 (v1 p rfl) hv1 (fun r fs' hr => runs_dl_R1 nu nv r1 hr) _ ?_ ?_).1
      · rfl
      show [_, _, _] = [_, _, _]
      rw [← ev]; rfl
    | none =>
      refine wp_ite (fun _ => wp_ite (fun _ => ?_) fun _ => ?_) fun q => absurd rfl q
      · refine H.wh.call c1 st1.pre hv1 ev fun s3 a2 fs3 I3 ty3 c3 st3 v3 r3 => wp_pure (wp_pure (X := X) ?_)
        have st3' := st1.trans st3
        refine (o1.cont s3 u a2 fs3 I3 ty3 c3 st3' (vokUp st3'.le hu) v3 (fun r fs' hr => runs_dl_R2 nu nv r1 (runs_go_all r3) hr) _ ?_ ?_).1
        · rfl
        show [_, _, _] = [_, _, _]
        rw [st3'.ext.V u hu.2]
      refine H.unfC c1 st1.pre hv1 (by rw [unfHead2_le h.wf st1.le hv, nv]; exact Option.some_ne_none _) ev fun s2 e2 fs2 I2 ty2 c2 st2 v2 r2 => wp_popS (H.wc.call c2 st2.pre v2 rfl fun s3 a2 fs3 I3 ty3 c3 st3 v3 r3 => wp_pure (wp_pure (X := X) ?_))
      have st3' := st1.trans (st2.trans st3)
      refine (o2.cont s3 u a2 fs3 I3 ty3 c3 st3' (vokUp st3'.le hu) v3 (fun r fs' hr => runs_dl_R2 nu nv r1 (runs_go_one (r2.bind r3)) hr) _ ?_ ?_).1
      · rfl
      show [_, _, _] = [_, _, _]
      rw [st3'.ext.V u hu.2]
  exact wp_seqS (wp_ite (fun q => absurd q (nz a1 a2)) fun _ => wp_pure (lzRank_wp H hN h hu hv hne' hru hrv a2 c2 a3 c3 nu nv o))

/-- The two heads. -/
theorem lzDel_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hne : u ≠ v) {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Dl cmp k u v A) 6 Q) {x2 x3 x4 x5 x9 : W} :
    wp (lzDel C [x2, x3, x4, x5, tagW rv, tagW ru, 0, x9, I.V u, I.V v, wt]) Q X s := by
  unfold lzDel
  refine wp_call ((unfoldable_wp (s := s.dec) H.ct H.more h.dec hu).imp ?_ fun _ _ _ x => wp_throw x)
  rintro ua _ ⟨rfl, ha⟩
  refine wp_popS (wp_call ((unfoldable_wp (s := s.dec.dec) H.ct H.more h.dec.dec hv).imp ?_ fun _ _ _ x => wp_throw x))
  rintro ub _ ⟨rfl, hb⟩
  have cc : s.dec.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hN)
  have st0 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s.dec.dec I fs := (EStep.refl h).at rfl rfl
  have o2 := (o.step st0 (Re1 := fun k => M.Dl cmp k u v A) fun _ _ q => q).pop.pop
  refine wp_popS (wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => wp_pure (lzOne_wp H cc h.dec.dec hu hv hne hru hrv ha hb q o2)))
  have z : ∀ {fs : State} {v : Nat} {x : W}, UnfW fs v x → x = 0 → unfHead2 fs v = none := by
    rintro fs v x (⟨a, -⟩ | ⟨c, -, rfl, a1, a2, -⟩) e
    · exact a
    · exact absurd (nw_inj (b := 0) (by omega) (by decide) e) (by omega)
  obtain ⟨z1, z2⟩ : ua = 0 ∧ ub = 0 := by
    have q := congrArg BitVec.toNat q
    rw [BitVec.toNat_or, show (0 : W).toNat = 0 from rfl] at q
    exact ⟨BitVec.eq_of_toNat_eq (Nat.or_eq_zero_iff.mp q).1, BitVec.eq_of_toNat_eq (Nat.or_eq_zero_iff.mp q).2⟩
  exact o2.brk s.dec.dec u v fs I ty cc (.refl h.dec.dec) hu hv hne (fun r fs' hr => runs_dl_no (z ha z1) (z hb z2) hr) _ rfl rfl

/-! ### Closed sides -/

set_option maxHeartbeats 1000000 in
theorem lzLitB_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hne : u ≠ v) {Q : SR → St σ → Prop}
    (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (reB M.Nc M.Wc M.Lz (M.Dl cmp) u v A) 5 Q) {x3 x4 x5 x9 : W} :
    wp (lzLitB C [x3, x4, x5, tagW rv, tagW ru, 0, x9, I.V u, I.V v, wt]) Q X s := by
  obtain ⟨d1, d2⟩ := h.vdep hv
  have d3 := h.nvals28
  unfold lzLitB
  refine wp_ev (a := nw (vdOf fs v)) (by exact d1) (wp_popS (wp_seqM (fun vs s' => ∃ oo fs' I' ty', vs = [optW I'.V oo, x3, x4, x5, tagW rv, tagW ru, 0, x9, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧ (∀ p, oo = some p → VOK fs' p) ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Nc k v u) fs oo fs') (wp_ite (fun q => ?_) fun q => ?_) ?_))
  · refine H.litC hN h hv fun s1 oo fs1 I1 ty1 c1 st1 v1 r1 => wp_pure ⟨oo, fs1, I1, ty1, by rw [st1.ext.V u hu.2, st1.ext.V v hv.2], c1, v1, st1, runs_nc_cl (nw_inj (b := 0) (by omega) (by decide) q) r1⟩
  · exact wp_pure ⟨none, fs, I, ty, rfl, hN, (fun _ e => nomatch e), .refl h, runs_nc_open fun e => q (by rw [e]; rfl)⟩
  rintro _ s1 ⟨oo, fs1, I1, ty1, rfl, c1, v1, st1, r1⟩
  have hu1 := vokUp st1.le hu; have hv1 := vokUp st1.le hv
  have o1 := o.pop
  cases oo with
  | some p =>
    refine wp_seqS (wp_ite (fun q => absurd q (st1.pre.V_ne (v1 p rfl))) fun _ => wp_seqS (H.wc.call c1 st1.pre (v1 p rfl) rfl fun s2 b2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure (wp_pure ?_)))
    refine (o1.cont s2 u b2 fs2 I2 ty2 c2 (st1.trans st2) (vokUp st2.le hu1) v2 (fun r fs' hr => runs_reB_some r1 r2 hr) _ ?_ ?_).1
    · rfl
    show [_, _, _] = [_, _, _]
    rw [st2.ext.V u hu1.2]
  | none =>
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q)
    exact lzDel_wp H c1 st1.pre hu1 hv1 (st1.le.vals _ _ hru) (st1.le.vals _ _ hrv) hne (o1.step st1 fun r fs2 hr => runs_reB_none r1 hr)

set_option maxHeartbeats 1000000 in
theorem lzLitA_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hne : u ≠ v) {Q : SR → St σ → Prop}
    (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (reR M.Nc M.Wc M.Lz (M.Dl cmp) u v A) 4 Q) {x4 x5 x9 : W} :
    wp (lzLitA C [x4, x5, tagW rv, tagW ru, 0, x9, I.V u, I.V v, wt]) Q X s := by
  obtain ⟨d1, d2⟩ := h.vdep hu
  have d3 := h.nvals28
  unfold lzLitA
  refine wp_ev (a := nw (vdOf fs u)) (by exact d1) (wp_popS (wp_seqM (fun vs s' => ∃ oo fs' I' ty', vs = [optW I'.V oo, x4, x5, tagW rv, tagW ru, 0, x9, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧ (∀ p, oo = some p → VOK fs' p) ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Nc k u v) fs oo fs') (wp_ite (fun q => ?_) fun q => ?_) ?_))
  · refine H.litC hN h hu fun s1 oo fs1 I1 ty1 c1 st1 v1 r1 => wp_pure ⟨oo, fs1, I1, ty1, by rw [st1.ext.V u hu.2, st1.ext.V v hv.2], c1, v1, st1, runs_nc_cl (nw_inj (b := 0) (by omega) (by decide) q) r1⟩
  · exact wp_pure ⟨none, fs, I, ty, rfl, hN, (fun _ e => nomatch e), .refl h, runs_nc_open fun e => q (by rw [e]; rfl)⟩
  rintro _ s1 ⟨oo, fs1, I1, ty1, rfl, c1, v1, st1, r1⟩
  have hu1 := vokUp st1.le hu; have hv1 := vokUp st1.le hv
  have o1 := o.pop
  cases oo with
  | some p =>
    refine wp_seqS (wp_ite (fun q => absurd q (st1.pre.V_ne (v1 p rfl))) fun _ => wp_seqS (H.wc.call c1 st1.pre (v1 p rfl) rfl fun s2 a2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure (wp_pure ?_)))
    refine (o1.cont s2 a2 v fs2 I2 ty2 c2 (st1.trans st2) v2 (vokUp st2.le hv1) (fun r fs' hr => runs_reA_some r1 r2 hr) _ ?_ ?_).1
    · rfl
    show [_, _, _] = [_, _, _]
    rw [st2.ext.V v hv1.2]
  | none =>
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q)
    exact lzLitB_wp H c1 st1.pre hu1 hv1 (st1.le.vals _ _ hru) (st1.le.vals _ _ hrv) hne (o1.step st1 fun r fs2 hr => runs_reA_none r1 hr)

/-- Behind the quick tests. -/
theorem lzRest_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hne : u ≠ v) (hnl : ¬ (ru.kind = 2 ∧ rv.kind = 2)) {Q : SR → St σ → Prop}
    (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Re cmp k u v A) 2 Q) : ∀ x9 : W, wp (lzRest C [tagW rv, tagW ru, 0, x9, I.V u, I.V v, wt]) Q X s := by
  intro x9
  unfold lzRest
  have o2 := o.pop2
  refine wp_popS (wp_seqI _ (lzNat_wp H hN h hu hv hru hrv hnl (Q := popQ (fun vs => vs.tail.tail) Q) fun s' r fs' I' ty' c st hr => o2.ret s' r fs' I' ty' c st (runs_re_some hr)) ?_)
  rintro _ s1 ⟨lb, la, fs1, I1, ty1, rfl, c1, st1, r1⟩
  exact lzLitA_wp H c1 st1.pre (vokUp st1.le hu) (vokUp st1.le hv) (st1.le.vals _ _ hru) (st1.le.vals _ _ hrv) hne (o2.step st1 fun r fs2 hr => runs_re_none r1 hr)

/-! ### A round -/

theorem lit_range {nv nf : Nat} {r : VRec} (h : Rng nv nf nn r) : ((2 : W) ≤ tagW r ∧ tagW r ≤ 5) ↔ r.kind = 2 := by
  cases r with
  | lit k x =>
    have h1 := h.1; have h2 := h.2.1
    simp only [tagW, VRec.kind, iff_true]
    rw [BitVec.le_def, BitVec.le_def, nw_toNat (by omega), show (2 : W).toNat = 2 from rfl, show (5 : W).toNat = 5 from rfl]
    omega
  | none => exact h.elim
  | _ => simp only [tagW, VRec.kind]; decide

set_option maxHeartbeats 2000000 in
/-- **One round**, behind the budget. -/
theorem lzTags_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A) (hne : u ≠ v)
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (M.Tl (lvlOps slot) cmp u v A) 0 Q) : ∀ x9 : W, wp (lzTags C [0, x9, I.V u, I.V v, wt]) Q X s := by
  intro x9
  obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
  obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t1, gu⟩ := h.vtag hu.1 hru
  obtain ⟨t2, gv⟩ := h.vtag hv.1 hrv
  have ku := tagW_sp gu; have kv := tagW_sp gv
  have lu := (tagW_kind gu).1; have lv := (tagW_kind gv).1
  have eu : rowD fs u = ru := NM.L2.rowD_of hru
  have ev : rowD fs v = rv := NM.L2.rowD_of hrv
  unfold lzTags
  refine wp_ev (a := tagW ru) (by exact t1) (wp_ev (a := tagW rv) (by exact t2) (wp_popS (wp_seqI (fun vs s' => vs = [tagW rv, tagW ru, 0, x9, I.V u, I.V v, wt] ∧ s = s' ∧ ∀ j, j = 1 ∨ j = 6 ∨ j = 5 → ¬ (ru.kind = j ∧ rv.kind = j)) ?_ ?_)))
  · refine wp_ite (fun e => ?_) fun e => wp_pure ⟨rfl, rfl, ?_⟩
    · refine wp_ite (fun q1 => ?_) fun q1 => wp_ite (fun q2 => ?_) fun q2 => wp_ite (fun q3 => ?_) fun q3 => wp_pure ⟨rfl, rfl, ?_⟩
      · -- two sorts
        have k1 := ku.1.mp q1; have k2 := kv.1.mp (e ▸ q1)
        obtain ⟨l1, rfl⟩ := NM.L2.row_sort_of_kind k1
        obtain ⟨l2, rfl⟩ := NM.L2.row_sort_of_kind k2
        have b1 : l1 < fs.atoms.nl := h.wf.rows u _ hru
        have b2 : l2 < fs.atoms.nl := h.wf.rows v _ hrv
        obtain ⟨w1, -⟩ := h.vrow hu.1 hru rfl
        obtain ⟨w2, -⟩ := h.vrow hv.1 hrv rfl
        refine wp_ev (a := nw l1) (by exact w1) (wp_ev (a := nw l2) (by exact w2) ?_)
        rw [Nf.Fd_lv_eq hctx]
        refine wp_callC (N := N) hN (fun _ => Nf.lv_eq_wp (s := s.dec) hctx hD hX h.dec.rep.1.lv (H.leq.get h.dec.tab) b1 b2 (by obtain ⟨_, hq, -⟩ := h.dec.far; exact hq.evm.hint)) ?_
        rintro _ s1 c1 ⟨g1, rfl⟩
        have st1 := h.dec.leq H.env H.leq g1
        have es : sortEq2 cmp fs u v = ConLeche.Level.isEquiv (fs.atoms.lvl l1) (fs.atoms.lvl l2) := by
          unfold sortEq2; rw [eu, ev]; exact H.cmpOK.eq _ _ _ b1 b2
        exact wp_pure (o.ret s1 _ fs I ty c1 st1 (es ▸ runs_lz_sort (by rw [eu]; exact k1) (by rw [ev]; exact k2)))
      · have k1 := ku.2.mp q2; have k2 := kv.2.mp (e ▸ q2)
        have k1 : (rowD fs u).kind = 6 := by rw [eu]; exact k1
        have k2 : (rowD fs v).kind = 6 := by rw [ev]; exact k2
        refine wp_callC (N := N) hN (fun hl => H.pi ty b s.dec I fs u v hl h.dec hu hv k1 k2) ?_
        rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
        exact wp_pure (o.ret s1 r fs1 I1 ty1 c1 st1 (runs_lz_pi k1 k2 a1))
      · have k1 := lu.mp q3; have k2 := lv.mp (e ▸ q3)
        exact H.lam.call hN h hu hv hA rfl rfl hw fun s1 r fs1 I1 ty1 c1 st1 a1 => wp_pure (o.ret s1 r fs1 I1 ty1 c1 st1 (runs_lz_lam (by rw [eu]; exact k1) (by rw [ev]; exact k2) a1))
      · rintro j (rfl | rfl | rfl) ⟨a, -⟩
        · exact q1 (ku.1.mpr a)
        · exact q2 (ku.2.mpr a)
        · exact q3 (lu.mpr a)
    · rintro j (rfl | rfl | rfl) ⟨a, c⟩
      · exact e ((ku.1.mpr a).trans (kv.1.mpr c).symm)
      · exact e ((ku.2.mpr a).trans (kv.2.mpr c).symm)
      · exact e ((lu.mpr a).trans (lv.mpr c).symm)
  rintro _ _ ⟨rfl, rfl, k3⟩
  have o2 := o.pop2
  refine wp_seqI (fun vs s' => vs = [tagW rv, tagW ru, 0, x9, I.V u, I.V v, wt] ∧ s = s' ∧ ¬ (ru.kind = 2 ∧ rv.kind = 2)) (wp_ite (fun q => wp_pure ⟨rfl, rfl, fun e => and2_zero.mp q ((lit_range gu).mpr e.1)⟩) fun q1 =>
    wp_ite (fun q => wp_pure ⟨rfl, rfl, fun e => and2_zero.mp q ((lit_range gv).mpr e.2)⟩) fun q2 => wp_pure ?_) ?_
  · have k1 := (lit_range gu).mp (Decidable.not_not.mp fun e => q1 (and2_zero.mpr e))
    have k2 := (lit_range gv).mp (Decidable.not_not.mp fun e => q2 (and2_zero.mpr e))
    exact o2.ret s false fs I ty hN (.refl h) (runs_lz_lit (by rw [eu]; exact k1) (by rw [ev]; exact k2))
  rintro _ _ ⟨rfl, rfl, k4⟩
  exact lzRest_wp H hN h hu hv hru hrv hne k4 (o2.same fun r fs2 hr => runs_lz_rest (by
    rintro j (rfl | rfl | rfl | rfl) <;> rw [eu, ev]
    · exact k3 1 (.inl rfl)
    · exact k3 6 (.inr (.inl rfl))
    · exact k3 5 (.inr (.inr rfl))
    · exact k4) hr) x9

/-- One unit of the budget. -/
theorem lzUnit_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {x : List W} {f : W} {Q : SR → St σ → Prop} (h0 : Q (.retv 0) s)
    (h1 : ∀ s' : St σ, s'.clock = s.clock → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I fs → Q (.norm x) s') : wp (lzUnit C f x) Q X s := by
  unfold lzUnit
  refine wp_ite (fun _ => wp_ite (fun _ => wp_pure h0) fun _ => ?_) fun _ => wp_pure (h1 s rfl (.refl h))
  obtain ⟨k1, k2⟩ := (EStep.refl h).fuel hV (a := 68719479328) (by decide) (by decide) (f - 1)
  exact wp_upd (m := upd1 s.mem 68719479328 (f - 1)) (by exact k1) (wp_pure (h1 _ rfl k2))

set_option maxHeartbeats 1000000 in
/-- **One round.** -/
theorem lzBody_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A)
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Arm (lvlOps slot) cmp k u v A) 0 Q) (x9 : W) : wp (lzBody C [0, x9, I.V u, I.V v, wt]) Q X s := by
  unfold lzBody
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain rfl := h.V_inj hu hv q
    exact wp_pure (o.ret s true fs I ty hN (.refl h) runs_lz_eq)
  have hne : u ≠ v := fun e => q (by rw [e]; rfl)
  refine wp_ev (by exact EPre.fuelRd H.env (a := 68719479328) (by decide) (by decide) s.mem) (wp_seqI (fun vs s1 => vs = [0, x9, I.V u, I.V v, wt] ∧ s1.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s1 I fs)
    (lzUnit_wp H.env h (o.ret s false fs I ty hN (.refl h) (runs_lz_out hne)) fun s1 c1 st1 => ⟨rfl, c1 ▸ hN, st1⟩) ?_)
  rintro _ s1 ⟨rfl, c1, st1⟩
  exact lzTags_wp H c1 st1.pre hu hv hA hw hne (o.step st1 fun r fs2 hr => runs_lz_in hne hr) x9
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lzRest_wp
#print axioms ConPanqueque.Lift.Stores.lzBody_wp
