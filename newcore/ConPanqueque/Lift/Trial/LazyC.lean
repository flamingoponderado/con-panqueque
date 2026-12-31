import ConPanqueque.Lift.Trial.LazyB

/-!
# Trial: the stuck phase, and `cv_lazy`

**`cv_lazy_wp`**: `cv_lazy` is the model's `Lz`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (VRec State K VOK rowD AtomOps LvlCmp LitOps headOk2 headQ etaK extGate2 extMore2 more2)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty ty1 : Gh} {b : W} {s s1 : St σ} {I I1 : IdMap} {fs fs1 : State} {N : Nat} {cmp : LvlCmp} {M : LzM}
  {A : Option Nat} {wt : W} {Re Re1 : Nat × Nat → K Bool} {Q : SR → St σ → Prop}

/-- The verdict of `Re`, handed to `Q`. -/
def Ret (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat)
    (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (Re : Nat × Nat → K Bool) (Q : SR → St σ → Prop) : Prop :=
  ∀ s' r fs' I' ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs Re fs r fs' → Q (.retv (bw r)) s'

theorem Ret.step (o : Ret hctx hD hX slot S T nn ty b s I fs Re Q) (st : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) (h : ∀ r fs2, Runs Re1 fs1 r fs2 → Runs Re fs r fs2) :
    Ret hctx hD hX slot S T nn ty1 b s1 I1 fs1 Re1 Q := fun s' r fs' I' ty' st' hr => o s' r fs' I' ty' (st.trans st') (h r fs' hr)

theorem tyA_ext' (st : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A) : wt = tyA I1 A := by rw [tyA_ext st.ext hA]; exact hw

theorem hA_le (hle : fs.Le fs1) (hA : ∀ t, A = some t → VOK fs t) : ∀ t, A = some t → VOK fs1 t := fun t e => vokUp hle (hA t e)

/-! ### The last rules -/

/-- `seta_rule` both ways, then `unit_rule`. -/
def mr2 (M : LzM) (u v : Nat) (A : Option Nat) (k : Nat × Nat) : K Bool := NM.L2.orElse2 (M.Se k u v) (NM.L2.orElse2 (M.Se k v u) (M.Un k u v A))

theorem lzMore2_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A)
    (o : Ret hctx hD hX slot S T nn ty b s I fs (mr2 M u v A) Q) {x0 x1 x2 x3 x4 x5 : W} : wp (lzMore2 C [x0, x1, x2, x3, x4, x5, I.V u, I.V v, wt]) Q X s := by
  unfold lzMore2
  refine wp_seqS (H.seta.call hN h hu hv rfl rfl fun s1 r fs1 I1 ty1 c1 st1 r1 => ?_)
  cases r with
  | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (o s1 true fs1 I1 ty1 st1 (runs_or_t r1))
  | false =>
  refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
  have o1 := o.step st1 (Re1 := fun k => NM.L2.orElse2 (M.Se k v u) (M.Un k u v A)) fun r fs2 hr => runs_or_f r1 hr
  have hu1 := vokUp st1.le hu; have hv1 := vokUp st1.le hv
  refine wp_seqS (H.seta.call c1 st1.pre hv1 hu1 (st1.ext.V v hv.2).symm (st1.ext.V u hu.2).symm fun s2 r fs2 I2 ty2 c2 st2 r2 => ?_)
  cases r with
  | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (o1 s2 true fs2 I2 ty2 st2 (runs_or_t r2))
  | false =>
  refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
  have o2 := o1.step st2 (Re1 := fun k => M.Un k u v A) fun r fs2 hr => runs_or_f r2 hr
  have st12 := st1.trans st2
  exact H.unit.call c2 st2.pre (vokUp st2.le hu1) (vokUp st2.le hv1) (hA_le st12.le hA) (st12.ext.V u hu.2).symm (st12.ext.V v hv.2).symm (tyA_ext' st12 hA hw) fun s3 r fs3 I3 ty3 c3 st3 r3 => wp_pure (o2 s3 r fs3 I3 ty3 st3 r3)

/-- The rule of the gates. -/
def emR (M : LzM) (ops : AtomOps) (u v : Nat) (A : Option Nat) (k : Nat × Nat) : K Bool := extMore2 ops k.1 (M.Cv k) (M.Cu k) (M.Wh k) (M.Aa k) u v A

set_option maxHeartbeats 2000000 in
theorem lzExt_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A)
    (hQ : ∀ s' fs' I' ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (emR M (lvlOps slot) u v A) fs true fs' → Q (.retv 1) s') {x1 x2 x3 x4 x5 : W} :
    wp (lzExt C [bw (extGate2 fs u || extGate2 fs v), x1, x2, x3, x4, x5, I.V u, I.V v, wt]) (midQ (fun vs s' => ∃ x0 fs' I' ty', vs = [x0, x1, x2, x3, x4, x5, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (emR M (lvlOps slot) u v A) fs false fs') Q) X s := by
  unfold lzExt
  cases hg : extGate2 fs u || extGate2 fs v with
  | false => exact wp_ite (fun _ => wp_pure ⟨_, fs, I, ty, rfl, hN, .refl h, runs_em_no hg⟩) fun q => absurd rfl q
  | true =>
  refine wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_popS (wp_seqM (fun vs s' => ∃ (r : Bool) (fs' : State) (I' : IdMap) (ty' : Gh), vs = bw r :: [1, x1, x2, x3, x4, x5, I.V u, I.V v, wt] ∧ s'.clock ≤ N ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (emR M (lvlOps slot) u v A) fs r fs') ?_ ?_)
  · subst hw
    cases A with
    | none =>
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      exact H.cu.call hN h hu hv rfl rfl fun s1 r fs1 I1 ty1 c1 st1 r1 => wp_pure ⟨r, fs1, I1, ty1, rfl, c1, st1, runs_em_none hg r1⟩
    | some t =>
      have ht := hA t rfl
      obtain ⟨rt, hrt⟩ := NM.L2.get_of_lt ht.2
      obtain ⟨t1, t2⟩ := h.vtag ht.1 hrt
      refine wp_ite (fun q => absurd q (h.V_ne ht)) fun _ => wp_ev (a := tagW rt) (by exact t1) (wp_popS (wp_seqM (fun vs s' => ∃ w fs' I' ty', vs = [I'.V w, 0, 1, x1, x2, x3, x4, x5, I.V u, I.V v, I.V t] ∧ s'.clock ≤ N ∧ VOK fs' w ∧
        EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Wh k t) fs w fs') (wp_ite (fun q => ?_) fun q => ?_) ?_))
      · exact H.wh.call hN h ht rfl fun s1 w fs1 I1 ty1 c1 st1 v1 r1 => wp_pure ⟨w, fs1, I1, ty1, rfl, c1, v1, st1, r1⟩
      · exact wp_pure ⟨t, fs, I, ty, rfl, hN, ht, .refl h, H.whv fs t (by rw [NM.L2.rowD_of hrt]; exact (tagW_sp t2).2.mp (Decidable.not_not.mp q))⟩
      rintro _ s1 ⟨w, fs1, I1, ty1, rfl, c1, v1, st1, r1⟩
      obtain ⟨rw', hrw⟩ := NM.L2.get_of_lt v1.2
      obtain ⟨t3, t4⟩ := st1.pre.vtag v1.1 hrw
      have ek : tagW rw' = 9 ↔ (rowD fs1 w).kind = 6 := by rw [NM.L2.rowD_of hrw]; exact (tagW_sp t4).2
      refine wp_ev (a := tagW rw') (by exact t3) (wp_ite (fun q => ?_) fun q => wp_pure ⟨false, fs1, I1, ty1, rfl, c1, st1, runs_em_npi hg r1 fun e => q (ek.mpr e)⟩)
      exact H.lam.call c1 st1.pre (vokUp st1.le hu) (vokUp st1.le hv) (hA_le st1.le hA) (st1.ext.V u hu.2).symm (st1.ext.V v hv.2).symm (st1.ext.V t ht.2).symm fun s2 r fs2 I2 ty2 c2 st2 r2 =>
        wp_pure ⟨r, fs2, I2, ty2, rfl, c2, st1.trans st2, runs_em_pi hg r1 (ek.mp q) r2⟩
  rintro _ s1 ⟨r, fs1, I1, ty1, rfl, c1, st1, r1⟩
  cases r with
  | false => exact wp_ite (fun _ => wp_pure ⟨_, fs1, I1, ty1, by rw [st1.ext.V u hu.2, st1.ext.V v hv.2]; rfl, c1, st1, r1⟩) fun q => absurd rfl q
  | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (hQ s1 fs1 I1 ty1 st1 r1)

/-- The gates, then the last rules. -/
theorem lzMore_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A)
    (o : Ret hctx hD hX slot S T nn ty b s I fs (fun k => M.Mr (lvlOps slot) k u v A) Q) {x1 x2 x3 x4 x5 : W} : wp (lzMore C [x1, x2, x3, x4, x5, I.V u, I.V v, wt]) Q X s := by
  unfold lzMore
  refine wp_call ((ext_gate_wp (s := s.dec) H.ct h.dec hu).imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s1 ⟨m1, m2, c1, rfl⟩
  have c1 : s1.clock ≤ N := Nat.le_trans c1 (Nat.le_trans (Nat.sub_le _ _) hN)
  have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s1 I fs := (EStep.refl h).at m1 m2
  refine wp_popS (wp_seqM (fun vs s' => vs = [bw (extGate2 fs u || extGate2 fs v), x1, x2, x3, x4, x5, I.V u, I.V v, wt] ∧ s'.clock ≤ N ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
  · cases hg : extGate2 fs u with
    | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure ⟨rfl, c1, m1, m2⟩
    | false =>
      refine wp_ite (fun _ => wp_call ((ext_gate_wp (s := s1.dec) H.ct st1.pre.dec hv).imp ?_ fun _ _ _ x => wp_throw x)) fun q => absurd rfl q
      rintro _ s2 ⟨m3, m4, c2, rfl⟩
      exact wp_pure ⟨rfl, Nat.le_trans c2 (Nat.le_trans (Nat.sub_le _ _) c1), m3.trans m1, m4.trans m2⟩
  rintro _ s2 ⟨rfl, c2, m3, m4⟩
  have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s2 I fs := (EStep.refl h).at m3 m4
  have o2 : Ret hctx hD hX slot S T nn ty b s2 I fs (fun k => M.Mr (lvlOps slot) k u v A) (popQ List.tail Q) := o.step st2 fun _ _ q => q
  refine wp_seqI _ (lzExt_wp H c2 st2.pre hu hv hA hw (Q := popQ List.tail Q) fun s' fs' I' ty' st hr => o2 s' true fs' I' ty' st (runs_or_t hr)) ?_
  rintro _ s3 ⟨x0, fs3, I3, ty3, rfl, c3, st3, r3⟩
  exact lzMore2_wp H c3 st3.pre (vokUp st3.le hu) (vokUp st3.le hv) (hA_le st3.le hA) (tyA_ext' st3 hA hw) (o2.step st3 fun r fs2 hr => runs_or_f r3 hr)

/-! ### η -/

theorem etaK_eq {nv nf : Nat} {ru rv : VRec} (gu : Rng nv nf nn ru) (gv : Rng nv nf nn rv) :
    etaK ru.kind rv.kind = ((decide (tagW ru = 8) && (decide (tagW rv = 11) || decide (tagW rv = 6) || decide (tagW rv = 7) || decide (tagW rv = 12))) ||
      (decide (tagW rv = 8) && (decide (tagW ru = 11) || decide (tagW ru = 6) || decide (tagW ru = 7) || decide (tagW ru = 12)))) := by
  have key : ∀ {r : VRec}, Rng nv nf nn r → (decide (tagW r = 8) = (r.kind == 5)) ∧ (decide (tagW r = 11) = (r.kind == 7)) ∧ (decide (tagW r = 6) = (r.kind == 3)) ∧ (decide (tagW r = 7) = (r.kind == 4)) ∧ (decide (tagW r = 12) = (r.kind == 8)) := by
    intro r h
    cases r with
    | lit k x =>
      have h1 := h.1; have h2 := h.2.1
      have ne : ∀ j : W, 5 < j.toNat → decide (nw k = j) = false := fun j hj => decide_eq_false fun q => by
        have q := congrArg BitVec.toNat q; rw [nw_toNat (by omega)] at q; omega
      exact ⟨ne 8 (by decide), ne 11 (by decide), ne 6 (by decide), ne 7 (by decide), ne 12 (by decide)⟩
    | none => exact h.elim
    | _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := key gu
  obtain ⟨b1, b2, b3, b4, b5⟩ := key gv
  unfold etaK; rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]

set_option maxHeartbeats 2000000 in
theorem lzEta_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A)
    (o : Ret hctx hD hX slot S T nn ty b s I fs (skE (M.Lam (lvlOps slot)) (M.Mr (lvlOps slot)) u v A (etaK ru.kind rv.kind)) Q) {x0 x1 : W} : wp (lzEta C [tagW rv, tagW ru, x0, x1, I.V u, I.V v, wt]) Q X s := by
  obtain ⟨-, gu⟩ := h.vtag hu.1 hru; obtain ⟨-, gv⟩ := h.vtag hv.1 hrv
  rw [etaK_eq gu gv] at o
  unfold lzEta
  refine wp_popS (wp_seqM (fun vs s' => vs = [bw (decide (tagW ru = 8) && (decide (tagW rv = 11) || decide (tagW rv = 6) || decide (tagW rv = 7) || decide (tagW rv = 12))), tagW rv, tagW ru, x0, x1, I.V u, I.V v, wt] ∧ s = s') ?_ ?_)
  · refine wp_ite (fun q => wp_ite (fun q2 => wp_pure ⟨?_, rfl⟩) fun q2 => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
    · have q : tagW ru = 8 := q
      obtain ⟨a1, a2, a3, a4⟩ := or4_zero'.mp q2
      have a1 : tagW rv ≠ 11 := a1; have a2 : tagW rv ≠ 6 := a2; have a3 : tagW rv ≠ 7 := a3; have a4 : tagW rv ≠ 12 := a4
      simp only [q, a1, a2, a3, a4]; rfl
    · have q : tagW ru = 8 := q
      have q2 := mt or4_zero'.mpr q2
      have q2 : ¬ (tagW rv ≠ 11 ∧ tagW rv ≠ 6 ∧ tagW rv ≠ 7 ∧ tagW rv ≠ 12) := q2
      have : (decide (tagW rv = 11) || decide (tagW rv = 6) || decide (tagW rv = 7) || decide (tagW rv = 12)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_iff]
        refine Decidable.byContradiction fun e => q2 ⟨fun c => e ?_, fun c => e ?_, fun c => e ?_, fun c => e ?_⟩
        · exact .inl (.inl (.inl c))
        · exact .inl (.inl (.inr c))
        · exact .inl (.inr c)
        · exact .inr c
      rw [this, decide_eq_true q]; rfl
    · have q : tagW ru ≠ 8 := q
      rw [decide_eq_false q, Bool.false_and]; rfl
  rintro _ _ ⟨rfl, rfl⟩
  generalize (decide (tagW ru = 8) && (decide (tagW rv = 11) || decide (tagW rv = 6) || decide (tagW rv = 7) || decide (tagW rv = 12))) = e1 at o ⊢
  refine wp_seqM (fun vs s' => vs = [bw (e1 || (decide (tagW rv = 8) && (decide (tagW ru = 11) || decide (tagW ru = 6) || decide (tagW ru = 7) || decide (tagW ru = 12)))), tagW rv, tagW ru, x0, x1, I.V u, I.V v, wt] ∧ s = s') ?_ ?_
  · refine wp_ite (fun q => wp_ite (fun q2 => wp_pure ⟨?_, rfl⟩) fun q2 => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
    · obtain ⟨a1, a2, a3, a4⟩ := or4_zero'.mp q2
      have a1 : tagW ru ≠ 11 := a1; have a2 : tagW ru ≠ 6 := a2; have a3 : tagW ru ≠ 7 := a3; have a4 : tagW ru ≠ 12 := a4
      rw [decide_eq_false a1, decide_eq_false a2, decide_eq_false a3, decide_eq_false a4]; simp
    · have q : tagW rv = 8 := q
      have q2 := mt or4_zero'.mpr q2
      have q2 : ¬ (tagW ru ≠ 11 ∧ tagW ru ≠ 6 ∧ tagW ru ≠ 7 ∧ tagW ru ≠ 12) := q2
      have : (decide (tagW ru = 11) || decide (tagW ru = 6) || decide (tagW ru = 7) || decide (tagW ru = 12)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_iff]
        refine Decidable.byContradiction fun e => q2 ⟨fun c => e ?_, fun c => e ?_, fun c => e ?_, fun c => e ?_⟩
        · exact .inl (.inl (.inl c))
        · exact .inl (.inl (.inr c))
        · exact .inl (.inr c)
        · exact .inr c
      rw [this, decide_eq_true q, Bool.and_true, Bool.or_true]; rfl
    · have q : tagW rv ≠ 8 := q
      rw [decide_eq_false q, Bool.false_and, Bool.or_false]
  rintro _ _ ⟨rfl, rfl⟩
  generalize (e1 || (decide (tagW rv = 8) && (decide (tagW ru = 11) || decide (tagW ru = 6) || decide (tagW ru = 7) || decide (tagW ru = 12)))) = e at o ⊢
  have o1 : Ret hctx hD hX slot S T nn ty b s I fs (skE (M.Lam (lvlOps slot)) (M.Mr (lvlOps slot)) u v A e) (popQ List.tail Q) := o
  cases e with
  | false => exact wp_seqS (wp_ite (fun _ => wp_pure (lzMore_wp H hN h hu hv hA hw (o1.step (.refl h) fun r fs2 hr => runs_skE_n hr))) fun q => absurd rfl q)
  | true =>
    refine wp_seqS (wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => H.lam.call hN h hu hv hA rfl rfl hw fun s1 r fs1 I1 ty1 c1 st1 r1 => ?_)
    cases r with
    | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (o1 s1 true fs1 I1 ty1 st1 (runs_skE_t r1))
    | false =>
      refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
      show wp (lzMore C [_, _, _, _, _, I.V u, I.V v, wt]) _ _ _
      rw [← st1.ext.V u hu.2, ← st1.ext.V v hv.2]
      exact lzMore_wp H c1 st1.pre (vokUp st1.le hu) (vokUp st1.le hv) (hA_le st1.le hA) (tyA_ext' st1 hA hw) (o1.step st1 fun r fs2 hr => runs_skE_f r1 hr)

/-- The last rules. -/
theorem lzEnd_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A)
    (o : Ret hctx hD hX slot S T nn ty b s I fs (fun k => M.Fi k u v A) Q) {x0 x1 : W} : wp (lzEnd C [tagW rv, tagW ru, x0, x1, I.V u, I.V v, wt]) Q X s := by
  have o : Ret hctx hD hX slot S T nn ty b s I fs (fun k => M.Fa (lvlOps slot) k u v A) Q := o.step (.refl h) fun r fs2 hr => H.fi _ _ _ _ _ _ hr
  unfold lzEnd
  refine wp_seqS (H.app.call hN h hu hv rfl rfl fun s3 r fs3 I3 ty3 c3 st3 r3 => ?_)
  cases r with
  | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (o s3 true fs3 I3 ty3 st3 (runs_end_t r3))
  | false =>
  refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
  have k1 := st3.le.vals _ _ hru; have k2 := st3.le.vals _ _ hrv
  rw [← st3.ext.V u hu.2, ← st3.ext.V v hv.2]
  refine lzEta_wp H c3 st3.pre (vokUp st3.le hu) (vokUp st3.le hv) k1 k2 (hA_le st3.le hA) (tyA_ext' st3 hA hw) (o.step st3 fun r fs4 hr => runs_end_f r3 ?_)
  rw [NM.L2.rowD_of k1, NM.L2.rowD_of k2]; exact hr

/-! ### The stuck phase -/

set_option maxHeartbeats 2000000 in
theorem lzFull_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v)
    (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A) (o : Ret hctx hD hX slot S T nn ty b s I fs (skR M.Wf M.Fi M.Cv u v A) Q) {t1 t2 x0 x1 : W} :
    wp (lzFull C [t1, t2, x0, x1, I.V u, I.V v, wt]) (midQ (fun vs s' => ∃ fs' I' ty', vs = [t1, t2, x0, x1, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      ∀ r fs2, Runs (fun k => M.Fi k u v A) fs' r fs2 → Runs (skR M.Wf M.Fi M.Cv u v A) fs r fs2) Q) X s := by
  unfold lzFull
  refine H.wf.call hN h hu rfl fun s1 a2 fs1 I1 ty1 c1 st1 v1 r1 => wp_popS ?_
  refine H.wf.call c1 st1.pre (vokUp st1.le hv) (st1.ext.V v hv.2).symm fun s2 b2 fs2 I2 ty2 c2 st2' v2 r2 => ?_
  have st2 := st1.trans st2'
  have hu2 := vokUp st2.le hu; have hv2 := vokUp st2.le hv
  have v1' := vokUp st2'.le v1
  have ea : I1.V a2 = I.V u ↔ a2 = u := by
    rw [← st2'.ext.V a2 v1.2, ← st2.ext.V u hu.2]; exact ⟨fun e => st2.pre.V_inj v1' hu2 e, fun e => by rw [e]⟩
  have eb : I2.V b2 = I.V v ↔ b2 = v := by
    rw [← st2.ext.V v hv.2]; exact ⟨fun e => st2.pre.V_inj v2 hv2 e, fun e => by rw [e]⟩
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain ⟨q1, q2⟩ := or2_zero.mp q
    obtain rfl := ea.mp (Decidable.not_not.mp q1)
    obtain rfl := eb.mp (Decidable.not_not.mp q2)
    exact wp_pure ⟨fs2, I2, ty2, by rw [st2.ext.V a2 hu.2, st2.ext.V b2 hv.2]; rfl, c2, st2, fun r fs3 hr => runs_sk_st r1 r2 hr⟩
  · refine wp_popS (H.cv.call c2 st2.pre v1' v2 (hA_le st2.le hA) (st2'.ext.V a2 v1.2).symm rfl (tyA_ext' st2 hA hw) fun s3 r fs3 I3 ty3 c3 st3 r3 => wp_pure (o s3 r fs3 I3 ty3 (st2.trans st3) (runs_sk_mv r1 r2 ?_ r3)))
    exact fun e => q (or2_zero.mpr ⟨fun c => c (ea.mpr e.1), fun c => c (eb.mpr e.2)⟩)

set_option maxHeartbeats 2000000 in
theorem lzStuck_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v) (hne : u ≠ v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A)
    (o : Ret hctx hD hX slot S T nn ty b s I fs (fun k => M.Sk cmp k u v A) Q) {x0 x1 : W} : wp (lzStuck C (tagW ru) (tagW rv) [x0, x1, I.V u, I.V v, wt]) (midQ (fun vs s' => ∃ fs' I' ty', vs = [tagW rv, tagW ru, x0, x1, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ ∀ r fs2, Runs (fun k => M.Fi k u v A) fs' r fs2 → Runs (fun k => M.Sk cmp k u v A) fs r fs2) Q) X s := by
  obtain ⟨t1, gu⟩ := h.vtag hu.1 hru
  obtain ⟨t2, gv⟩ := h.vtag hv.1 hrv
  have no : ¬ (tagW ru = tagW rv ∧ (tagW ru = 6 ∨ tagW ru = 12)) → Runs (fun k => headOk2 cmp (M.Pj k) u v) fs false fs := fun e => by
    refine runs_hd_yes hne ?_
    unfold headQ; rw [NM.L2.rowD_of hru, NM.L2.rowD_of hrv]
    cases ru <;> cases rv <;> first | rfl | exact absurd ⟨rfl, .inl rfl⟩ e | exact absurd ⟨rfl, .inr rfl⟩ e
  unfold lzStuck
  refine wp_seqI (fun vs s' => ∃ fs' I' ty', vs = [tagW rv, tagW ru, x0, x1, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => headOk2 cmp (M.Pj k) u v) fs false fs') (wp_ite (fun q => wp_ite (fun q2 => ?_) fun q2 => ?_) fun q => ?_) ?_
  · have q2 := or2_zero.mp q2
    exact wp_pure ⟨fs, I, ty, rfl, hN, .refl h, no fun e => e.2.elim q2.1 q2.2⟩
  · refine wp_callC (N := N) hN (fun hl => H.hd ty b s.dec I fs u v hl h.dec hu hv) ?_
    rintro x s1 c1 ⟨r, fs1, I1, ty1, ⟨r1, hx⟩, st1⟩
    refine wp_ite (fun q3 => wp_pure ⟨fs1, I1, ty1, ?_, c1, st1, hx.mp q3 ▸ r1⟩) fun q3 => wp_pure ?_
    · have e1 := st1.ext.V u hu.2; have e2 := st1.ext.V v hv.2
      rw [e1, e2]
    · have : r = true := by cases r with | true => rfl | false => exact absurd (hx.mpr rfl) q3
      subst this
      exact o s1 true fs1 I1 ty1 st1 (runs_sk_yes r1)
  · exact wp_pure ⟨fs, I, ty, rfl, hN, .refl h, no fun e => q e.1⟩
  rintro _ s1 ⟨fs1, I1, ty1, rfl, c1, st1, r1⟩
  refine (lzFull_wp H c1 st1.pre (vokUp st1.le hu) (vokUp st1.le hv) (hA_le st1.le hA) (tyA_ext' st1 hA hw) (o.step st1 fun r fs2 hr => runs_sk_no r1 hr)).imp ?_ fun _ _ _ x => x
  rintro (vs | vs | vs | w) s2 q <;> first | exact q | skip
  obtain ⟨fs2, I2, ty2, rfl, c2, st2, g2⟩ := q
  exact ⟨fs2, I2, ty2, rfl, c2, st1.trans st2, fun r fs3 hr => runs_sk_no r1 (g2 r fs3 hr)⟩

set_option maxHeartbeats 2000000 in
/-- Behind the rounds: stuck, or two rigid sides. -/
theorem lzTail_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A) {x0 x1 : W}
    (o0 : x0 = 0 → u ≠ v ∧ Ret hctx hD hX slot S T nn ty b s I fs (fun k => M.Sk cmp k u v A) Q) (o1 : x0 ≠ 0 → Ret hctx hD hX slot S T nn ty b s I fs (fun k => M.Fi k u v A) Q) :
    wp (lzTail C [x0, x1, I.V u, I.V v, wt]) Q X s := by
  obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
  obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t1, gu⟩ := h.vtag hu.1 hru
  obtain ⟨t2, gv⟩ := h.vtag hv.1 hrv
  unfold lzTail
  refine wp_ev (a := tagW ru) (by exact t1) (wp_ev (a := tagW rv) (by exact t2) (wp_popS (wp_seqI (fun vs s' => ∃ fs' I' ty', vs = [tagW rv, tagW ru, x0, x1, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Ret hctx hD hX slot S T nn ty' b s' I' fs' (fun k => M.Fi k u v A) (popQ (fun vs => vs.tail.tail) Q)) (wp_ite (fun q => ?_) fun q => ?_) ?_)))
  · obtain ⟨hne, o⟩ := o0 q
    have o : Ret hctx hD hX slot S T nn ty b s I fs (fun k => M.Sk cmp k u v A) (popQ (fun vs => vs.tail.tail) Q) := o
    refine (lzStuck_wp H hN h hu hv hne hru hrv hA hw o).imp ?_ fun _ _ _ x => x
    rintro (vs | vs | vs | w) s2 q <;> first | exact q | skip
    obtain ⟨fs2, I2, ty2, rfl, c2, st2, g2⟩ := q
    exact ⟨fs2, I2, ty2, rfl, c2, st2, o.step st2 g2⟩
  · exact wp_pure ⟨fs, I, ty, rfl, hN, .refl h, o1 q⟩
  rintro _ s1 ⟨fs1, I1, ty1, rfl, c1, st1, o2⟩
  exact lzEnd_wp H c1 st1.pre (vokUp st1.le hu) (vokUp st1.le hv) (st1.le.vals _ _ hru) (st1.le.vals _ _ hrv) (hA_le st1.le hA) (tyA_ext' st1 hA hw) o2

/-! ### `cv_lazy` -/

theorem two_words {l : List W} {a b c : W} (h0 : l.getD 0 1 = 0) (h : l.drop 2 = [a, b, c]) : ∃ t, l = [0, t, a, b, c] := by
  match l, h0, h with
  | x :: t :: l, h0, h =>
    obtain rfl : x = 0 := h0
    exact ⟨t, by rw [show l = [a, b, c] from h]⟩

set_option maxHeartbeats 2000000 in
/-- **`cv_lazy`** is the model's `Lz`, for two sides that differ. -/
theorem cv_lazy_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t)
    (hne : u ≠ v) :
    wp (Fd C Nm.prog (nm [99, 118, 95, 108, 97, 122, 121]) [I.V u, I.V v, tyA I A]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => M.Lz k u v A) fs r fs' ∧ x = bw r) s') X s := by
  unfold Fd; rw [Nm.F_cv_lazy hctx]
  show wp (Nm.l_cv_lazy C _ _ _) _ _ _
  rw [lazy_text]
  generalize hw : tyA I A = wt
  refine wp_retS (wp_call ((cv_rigid_wp (s := s.dec) H.env H.ct h.dec hu).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w _ rfl
  have c0 : s.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hN
  have st0 := (EStep.refl h).at (s' := s.dec) rfl rfl
  refine wp_popS (wp_seqM (fun vs s' => ∃ w, vs = [w, 0, I.V u, I.V v, wt] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I fs) (wp_ite (fun _ => wp_pure ⟨w, rfl, c0, st0⟩) fun _ => ?_) ?_)
  · refine wp_call ((cv_rigid_wp (s := s.dec.dec) H.env H.ct h.dec.dec hv).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w _ rfl
    exact wp_pure ⟨w, rfl, Nat.le_trans (Nat.sub_le _ _) c0, (EStep.refl h).at rfl rfl⟩
  rintro _ s0 ⟨w, rfl, c0, st0⟩
  have out : ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => M.Lz k u v A) fs r fs' ∧ (0 : W) = bw r) s0 := ⟨false, fs, I, ty, ⟨H.lz _ _ _ _ _ _ (runs_lz_out hne), rfl⟩, st0⟩
  refine wp_seqI (fun vs s' => vs = [w, 0, I.V u, I.V v, wt] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I fs) (wp_ite (fun _ => wp_pure ⟨rfl, c0, st0⟩) fun _ => ?_) ?_
  · exact wp_ev (by exact EPre.fuelRd H.env (a := 68719479328) (by decide) (by decide) s0.mem) (lzUnit_wp H.env st0.pre out fun s1 c1 st1 => ⟨rfl, c1 ▸ c0, st0.trans st1⟩)
  rintro _ s0 ⟨rfl, c0, st0⟩
  by_cases hw0 : w = 0
  case neg =>
    -- two rigid sides
    refine wp_seqI (fun vs s' => vs = [w, 0, I.V u, I.V v, wt] ∧ s' = s0) (wp_while (fun vs s' => vs = [w, 0, I.V u, I.V v, wt] ∧ s' = s0) ?_ ⟨rfl, rfl⟩) ?_
    · rintro _ _ ⟨rfl, rfl⟩
      exact ⟨if w = 0 then 1 else 0, rfl, fun _ => ⟨rfl, rfl⟩, fun q => absurd (ite_eq_right hw0) q⟩
    rintro _ _ ⟨rfl, rfl⟩
    exact lzTail_wp H c0 st0.pre hu hv hA hw.symm (fun q => absurd q hw0) fun _ s2 r fs2 I2 ty2 st2 hr => ⟨r, fs2, I2, ty2, ⟨H.lz _ _ _ _ _ _ (runs_lz_fin hne hr), rfl⟩, st0.trans st2⟩
  subst hw0
  refine wp_seqI (fun vs s' => ∃ t u' v' fs' I' ty', vs = [0, t, I'.V u', I'.V v', wt] ∧ s'.clock ≤ N ∧ VOK fs' u' ∧ VOK fs' v' ∧ u' ≠ v' ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      ∀ r fs2, Runs (fun k => M.Sk cmp k u' v' A) fs' r fs2 → Runs (fun k => M.Lz k u v A) fs r fs2)
    (wp_while (fun vs s' => ∃ t u' v' fs' I' ty', vs = [0, t, I'.V u', I'.V v', wt] ∧ s'.clock ≤ N ∧ VOK fs' u' ∧ VOK fs' v' ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      ∀ r fs2, Runs (fun k => M.Lz k u' v' A) fs' r fs2 → Runs (fun k => M.Lz k u v A) fs r fs2) ?_ ⟨0, u, v, fs, I, ty, rfl, c0, hu, hv, st0, fun _ _ q => q⟩) ?_
  · rintro _ s1 ⟨t, u1, v1, fs1, I1, ty1, rfl, c1, hu1, hv1, st1, g1⟩
    refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
    refine lzBody_wp (s := s1.dec) H (Nat.le_trans (Nat.sub_le _ _) c1) st1.pre.dec hu1 hv1 (hA_le st1.le hA) (tyA_ext' st1 hA hw.symm) ⟨?_, ?_, ?_⟩ t
    · intro s2 r fs2 I2 ty2 c2 st2 hr
      have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      exact ⟨r, fs2, I2, ty2, ⟨g1 r fs2 (H.lz _ _ _ _ _ _ hr), rfl⟩, st1.trans st2⟩
    · intro s2 u2 v2 fs2 I2 ty2 c2 st2 hu2 hv2 hr l hz hl
      have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      obtain ⟨t', hl⟩ := two_words hz hl
      have hI : ∃ t u' v' fs' I' ty', l = [0, t, I'.V u', I'.V v', wt] ∧ s2.clock ≤ N ∧ VOK fs' u' ∧ VOK fs' v' ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s2 I' fs' ∧
        ∀ r fs2, Runs (fun k => M.Lz k u' v' A) fs' r fs2 → Runs (fun k => M.Lz k u v A) fs r fs2 := ⟨t', u2, v2, fs2, I2, ty2, hl, c2, hu2, hv2, st1.trans st2, fun r fs3 q => g1 r fs3 (H.lz _ _ _ _ _ _ (hr r fs3 q))⟩
      exact ⟨hI, hI⟩
    · intro s2 u2 v2 fs2 I2 ty2 c2 st2 hu2 hv2 hne hr l hz hl
      have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      obtain ⟨t', hl⟩ := two_words hz hl
      exact ⟨t', u2, v2, fs2, I2, ty2, hl, c2, hu2, hv2, hne, st1.trans st2, fun r fs3 q => g1 r fs3 (H.lz _ _ _ _ _ _ (hr r fs3 q))⟩
  rintro _ s1 ⟨t, u1, v1, fs1, I1, ty1, rfl, c1, hu1, hv1, hne, st1, g1⟩
  exact lzTail_wp H c1 st1.pre hu1 hv1 (hA_le st1.le hA) (tyA_ext' st1 hA hw.symm) (fun _ => ⟨hne, fun s2 r fs2 I2 ty2 st2 hr => ⟨r, fs2, I2, ty2, ⟨g1 r fs2 hr, rfl⟩, st1.trans st2⟩⟩) fun q => absurd rfl q
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lzEta_wp
#print axioms ConPanqueque.Lift.Stores.lzStuck_wp
#print axioms ConPanqueque.Lift.Stores.cv_lazy_wp
