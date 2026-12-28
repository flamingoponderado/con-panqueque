import ConPanqueque.Lift.Trial.LazyA

/-!
# Trial: a round of `cv_lazy`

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

/-! ### Calls -/

theorem RedAt.call {f : MlS} {R : Nat × Nat → Nat → K Nat} (H : RedAt hctx hD hX slot S T f R nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) {w : W} (hw : w = I.V v)
    {k : W → PM σ α} {Q : α → St σ → Prop} (hQ : ∀ s' r fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → VOK fs' r → Runs (fun k => R k v) fs r fs' → wp (k (I'.V r)) Q X s') :
    wp ((Fd C Nm.prog f [w]).call k PM.throw) Q X s := by
  subst hw
  refine wp_callC (N := N) hN (fun hl => H ty b s.dec I fs v hl h.dec hv) ?_
  rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
  exact hQ s1 r fs1 I1 ty1 c1 st1 a2 a1

theorem BinAt.call {f : MlS} {R : Bi} (H : BinAt hctx hD hX slot S T f R nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) {w w' : W} (hw : w = I.V u) (hw' : w' = I.V v)
    {k : W → PM σ α} {Q : α → St σ → Prop} (hQ : ∀ s' r fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => R k u v) fs r fs' → wp (k (bw r)) Q X s') :
    wp ((Fd C Nm.prog f [w, w']).call k PM.throw) Q X s := by
  subst hw hw'
  refine wp_callC (N := N) hN (fun hl => H ty b s.dec I fs u v hl h.dec hu hv) ?_
  rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
  exact hQ s1 r fs1 I1 ty1 c1 st1 a1

theorem TriAt.call {f : MlS} {R : Tr} (H : TriAt hctx hD hX slot S T f R nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t)
    {w w' w'' : W} (hw : w = I.V u) (hw' : w' = I.V v) (hw'' : w'' = tyA I A)
    {k : W → PM σ α} {Q : α → St σ → Prop} (hQ : ∀ s' r fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => R k u v A) fs r fs' → wp (k (bw r)) Q X s') :
    wp ((Fd C Nm.prog f [w, w', w'']).call k PM.throw) Q X s := by
  subst hw hw' hw''
  refine wp_callC (N := N) hN (fun hl => H ty b s.dec I fs u v A hl h.dec hu hv hA) ?_
  rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
  exact hQ s1 r fs1 I1 ty1 c1 st1 a1

/-- `unfold` at a head that unfolds. -/
theorem LzCtx.unfC (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) (hu : unfHead2 fs v ≠ none) {w : W} (hw : w = I.V v)
    {k : W → PM σ α} {Q : α → St σ → Prop} (hQ : ∀ s' r fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → VOK fs' r → Runs (fun k => M.Um k v) fs r fs' → wp (k (I'.V r)) Q X s') :
    wp ((Fd C Nm.prog nUnf [w]).call k PM.throw) Q X s := by
  subst hw
  refine wp_callC (N := N) hN (fun hl => H.unf ty b s.dec I fs v hl h.dec hv hu) ?_
  rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
  exact hQ s1 r fs1 I1 ty1 c1 st1 a2 a1

theorem unfHead2_le (hwf : fs.WF) (hle : fs.Le fs1) {v : Nat} (hv : VOK fs v) : unfHead2 fs1 v = unfHead2 fs v := by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  have hd : ∃ rh, fs.vals[(headArgs2 fs v).1]? = some rh := by
    unfold headArgs2; rw [NM.L2.rowD_of hr]
    cases r with
    | app hd as => exact NM.L2.get_of_lt (Nat.lt_trans (hwf.rows v _ hr).1.1.2 hv.2)
    | _ => exact ⟨_, hr⟩
  obtain ⟨rh, hrh⟩ := hd
  unfold unfHead2
  rw [(headArgs_le hle hv).1, NM.L2.rowD_of hrh, NM.L2.rowD_of (hle.vals _ _ hrh), hle.ct]
  cases rh with
  | const c ls => dsimp only; rw [hle.atoms.lvls ls (hwf.rows _ _ hrh)]
  | _ => rfl

theorem rowD_kind_le (hle : fs.Le fs1) {v : Nat} (hv : VOK fs v) : rowD fs1 v = rowD fs v := NM.L2.rowD_le hle hv.2

/-! ### Both sides unfold -/

set_option maxHeartbeats 1000000 in
theorem lzBoth_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (nu : unfHead2 fs u ≠ none) (nv : unfHead2 fs v ≠ none)
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt Re 10 Q)
    (hR : ∀ a2 b2 fs1 fs2 r fs', Runs (fun k => M.Uw k u) fs a2 fs1 → Runs (fun k => M.Uw k v) fs1 b2 fs2 → Runs (fun k => M.Lz k a2 b2 A) fs2 r fs' → Runs Re fs r fs') {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : W} :
    wp (lzBoth C [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, I.V u, I.V v, wt]) Q X s := by
  unfold lzBoth
  refine H.unfC hN h hu nu rfl fun s1 e1 fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (wp_seqS (H.wc.call c1 st1.pre v1 rfl fun s2 a2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure ?_))
  have st2 := st1.trans st2
  have hv2 := vokUp st2.le hv
  refine H.unfC c2 st2.pre hv2 (by rw [unfHead2_le h.wf st2.le hv]; exact nv) (st2.ext.V v hv.2).symm fun s3 e2 fs3 I3 ty3 c3 st3 v3 r3 => wp_popS (H.wc.call c3 st3.pre v3 rfl fun s4 b2 fs4 I4 ty4 c4 st4 v4 r4 => wp_pure ?_)
  have st34 := st3.trans st4
  refine (o.cont s4 a2 b2 fs4 I4 ty4 c4 (st2.trans st34) (vokUp st34.le v2) v4 (fun r fs' hr => hR a2 b2 fs2 fs4 r fs' (r1.bind r2) (r3.bind r4) hr) _ ?_).2
  show [_, _, _] = [_, _, _]
  rw [st34.ext.V a2 v2.2]

/-! ### The same head -/

set_option maxHeartbeats 2000000 in
theorem lzHead_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) {ca cb : Nat} (hca : ca < 2 ^ 27) (hcb : cb < 2 ^ 27) (hka : (fs.ct ca).kind = 2) {Q : SR → St σ → Prop}
    (hQ : ∀ s' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (tryR M.Ap (fs.ct ca).reg ca cb u v) fs true fs' → Q (.retv 1) s') {x0 x1 x4 x5 x6 x7 : W} :
    wp (lzHead C [x0, x1, nw cb, nw ca, x4, x5, x6, x7, tagW rv, tagW ru, I.V u, I.V v, wt]) (midQ (fun vs s' => ∃ fs' I' ty', vs = [x0, x1, nw cb, nw ca, x4, x5, x6, x7, tagW rv, tagW ru, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (tryR M.Ap (fs.ct ca).reg ca cb u v) fs false fs') Q) X s := by
  obtain ⟨-, gu⟩ := h.vtag hu.1 hru; obtain ⟨-, gv⟩ := h.vtag hv.1 hrv
  have ku : tagW ru = 11 ↔ ru.kind = 7 := (tagW_kind gu).2.2.1
  have kv : tagW rv = 11 ↔ rv.kind = 7 := (tagW_kind gv).2.2.1
  have no : (ca = cb → ¬ (ru.kind = 7 ∧ rv.kind = 7 ∧ (argsD fs u).length = (argsD fs v).length)) → ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ N →
      ∃ fs' I' ty', [x0, x1, nw cb, nw ca, x4, x5, x6, x7, tagW rv, tagW ru, I.V u, I.V v, wt] = [x0, x1, nw cb, nw ca, x4, x5, x6, x7, tagW rv, tagW ru, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (tryR M.Ap (fs.ct ca).reg ca cb u v) fs false fs' := fun e s' m1 m2 c => by
    refine ⟨fs, I, ty, rfl, c, (EStep.refl h).at m1 m2, ?_⟩
    unfold tryR
    by_cases q : ca = cb
    · simp only [ite_eq_left q]
      by_cases q2 : (fs.ct ca).reg = true
      · simp only [ite_eq_left q2]
        exact H.apn fs u v (by rw [NM.L2.rowD_of hru, NM.L2.rowD_of hrv]; exact e q)
      · simp only [ite_eq_right q2]
        refine runs_attempt_id fun w => H.apn _ u v ?_
        show ¬ ((rowD fs u).kind = 7 ∧ (rowD fs v).kind = 7 ∧ (argsD fs u).length = (argsD fs v).length)
        rw [NM.L2.rowD_of hru, NM.L2.rowD_of hrv]; exact e q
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
  obtain ⟨w, w3, q'⟩ := H.ct _ _ _ _ _ h.tab ca hca
  obtain ⟨-, -, fl, f1, f2⟩ := q'.dfn hka
  refine wp_ev (a := burnW fs.c.t.burn) (by exact h.cols.burn) (wp_ev (a := w) (by exact w3) (wp_ev (a := fl) (by exact f1) (wp_popS (wp_seqM (fun vs s' => ∃ (r : Bool) (fs' : State) (I' : IdMap) (ty' : Gh), vs = burnW fs.c.t.burn :: bw r :: [x0, x1, nw ca, nw ca, x4, x5, x6, x7, tagW (.app hd' as'), tagW (.app hd as), I.V u, I.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (tryR M.Ap (fs.ct ca).reg ca ca u v) fs r fs') (wp_ite (fun q4 => ?_) fun q4 => ?_) ?_))))
  · -- under the budget of the caller, or without one
    refine H.app.call hN h hu hv rfl rfl fun s1 r fs1 I1 ty1 c1 st1 r1 => wp_pure ⟨r, fs1, I1, ty1, rfl, c1, st1, ?_⟩
    unfold tryR; simp only [ite_true]
    by_cases q2 : (fs.ct ca).reg = true
    · simp only [ite_eq_left q2]; exact r1
    · simp only [ite_eq_right q2]
      exact runs_attempt_some (fun e => and2_zero.mp q4 ⟨f2.mpr (Bool.not_eq_true _ ▸ q2), (burnW_none h.cols.burnLt).mpr e⟩) r1
  · -- an attempt
    have q4 := Decidable.not_not.mp fun e => q4 (and2_zero.mpr e)
    have hreg := f2.mp q4.1
    have hb := (burnW_none h.cols.burnLt).mp q4.2
    obtain ⟨k1, k2⟩ := h.setBurn H.env (some 512) fun k e => by cases e; decide
    refine wp_upd (m := upd1 s.mem GFUEL (burnW (some 512))) (by exact k1) (wp_seqM (fun vs s' => ∃ (r : Bool) (fs' : State) (I' : IdMap) (ty' : Gh), vs = burnW fs.c.t.burn :: bw r :: [x0, x1, nw ca, nw ca, x4, x5, x6, x7, tagW (.app hd' as'), tagW (.app hd as), I.V u, I.V v, wt] ∧ s'.clock ≤ N ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Ap k u v) (NM.L2.setT (fun t => { t with burn := some NM.attemptRounds }) fs) r fs')
      (H.app.call (s := { s with mem := upd1 s.mem GFUEL (burnW (some 512)) }) (show s.clock ≤ N from hN) k2.pre (vokUp k2.le hu) (vokUp k2.le hv) rfl rfl fun s1 r fs1 I1 ty1 c1 st1 r1 => wp_pure ⟨r, fs1, I1, ty1, rfl, c1, k2.trans st1, r1⟩) ?_)
    rintro _ s1 ⟨r, fs1, I1, ty1, rfl, c1, st1, r1⟩
    obtain ⟨k3, k4⟩ := st1.pre.setBurn H.env none fun _ e => nomatch e
    refine wp_upd (m := upd1 s1.mem GFUEL (burnW none)) (by exact k3) (wp_pure ⟨r, _, I1, ty1, rfl, c1, st1.trans k4, ?_⟩)
    unfold tryR; simp only [ite_true, hreg, Bool.false_eq_true, ite_false]
    exact runs_attempt_none hb r1
  rintro _ s1 ⟨r, fs1, I1, ty1, rfl, c1, st1, r1⟩
  cases r with
  | false => exact wp_ite (fun _ => wp_pure ⟨fs1, I1, ty1, by rw [st1.ext.V u hu.2, st1.ext.V v hv.2]; rfl, c1, st1, r1⟩) fun q => absurd rfl q
  | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (hQ s1 fs1 I1 ty1 c1 st1 r1)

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
theorem lzRank_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) {ca cb : Nat} (hca : ca < 2 ^ 27) (hcb : cb < 2 ^ 27) (hka : (fs.ct ca).kind = 2) (hkb : (fs.ct cb).kind = 2)
    (nu : unfHead2 fs u = some ((fs.ct ca).rank, (fs.ct ca).reg, ca)) (nv : unfHead2 fs v = some ((fs.ct cb).rank, (fs.ct cb).reg, cb))
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Dl (lvlOps slot) cmp k u v A) 8 Q) {x2 x3 x4 x5 : W} :
    wp (lzRank C [nw cb, nw ca, x2, x3, x4, x5, tagW rv, tagW ru, I.V u, I.V v, wt]) Q X s := by
  obtain ⟨wa, w1, qa⟩ := H.ct _ _ _ _ _ h.tab ca hca
  obtain ⟨wb, w2, qb⟩ := H.ct _ _ _ _ _ h.tab cb hcb
  obtain ⟨a1, a2, -⟩ := qa.dfn hka
  obtain ⟨b1, b2, -⟩ := qb.dfn hkb
  have g1 := rk_lt a2 b2; have g2 := rk_lt b2 a2
  have o2 := o.pop2
  have nu' : unfHead2 fs u ≠ none := by rw [nu]; exact fun e => nomatch e
  have nv' : unfHead2 fs v ≠ none := by rw [nv]; exact fun e => nomatch e
  unfold lzRank
  refine wp_ev (a := wa) (by exact w1) (wp_ev (a := rkW (fs.ct ca).rank) (by exact a1) (wp_ev (a := wb) (by exact w2) (wp_ev (a := rkW (fs.ct cb).rank) (by exact b1) (wp_popS ?_))))
  refine wp_seqI (fun vs s' => vs = [rkW (fs.ct cb).rank, rkW (fs.ct ca).rank, nw cb, nw ca, x2, x3, x4, x5, tagW rv, tagW ru, I.V u, I.V v, wt] ∧ s = s' ∧ ¬ rankGt (fs.ct ca).rank (fs.ct cb).rank = true) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun e => q (g1.mpr e)⟩) ?_
  · have q := g1.mp q
    refine H.unfC hN h hu nu' rfl fun s1 e1 fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (wp_seqS (H.wc.call c1 st1.pre v1 rfl fun s2 a2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure (wp_pure ?_)))
    have st2 := st1.trans st2
    refine (o2.cont s2 a2 v fs2 I2 ty2 c2 st2 v2 (vokUp st2.le hv) (fun r fs' hr => runs_dl_gtA nu nv q (r1.bind r2) hr) _ ?_).1
    show [_, _, _] = [_, _, _]
    rw [st2.ext.V v hv.2]
  rintro _ _ ⟨rfl, rfl, q1⟩
  refine wp_seqI (fun vs s' => vs = [rkW (fs.ct cb).rank, rkW (fs.ct ca).rank, nw cb, nw ca, x2, x3, x4, x5, tagW rv, tagW ru, I.V u, I.V v, wt] ∧ s = s' ∧ ¬ rankGt (fs.ct cb).rank (fs.ct ca).rank = true) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun e => q (g2.mpr e)⟩) ?_
  · have q := g2.mp q
    refine H.unfC hN h hv nv' rfl fun s1 e1 fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (wp_seqS (H.wc.call c1 st1.pre v1 rfl fun s2 a2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure (wp_pure ?_)))
    have st2 := st1.trans st2
    refine (o2.cont s2 u a2 fs2 I2 ty2 c2 st2 (vokUp st2.le hu) v2 (fun r fs' hr => runs_dl_gtB nu nv q1 q (r1.bind r2) hr) _ ?_).1
    show [_, _, _] = [_, _, _]
    rw [st2.ext.V u hu.2]
  rintro _ _ ⟨rfl, rfl, q2⟩
  refine wp_seqI _ (lzHead_wp H hN h hu hv hru hrv hca hcb hka (Q := popQ (fun vs => vs.tail.tail) Q) fun s1 fs1 I1 ty1 c1 st1 r1 => o2.ret s1 true fs1 I1 ty1 c1 st1 (runs_dl_yes nu nv q1 q2 r1)) ?_
  rintro _ s1 ⟨fs1, I1, ty1, rfl, c1, st1, r1⟩
  exact lzBoth_wp H c1 st1.pre (vokUp st1.le hu) (vokUp st1.le hv) (by rw [unfHead2_le h.wf st1.le hu]; exact nu') (by rw [unfHead2_le h.wf st1.le hv]; exact nv')
    (Re := fun k => M.Uw k u >>= fun a₂ => M.Uw k v >>= fun b₂ => M.Lz k a₂ b₂ A)
    (o2.step st1 fun r fs2 hr => runs_dl_both nu nv q1 q2 r1 hr) fun a2 b2 fs1 fs2 r fs' h1 h2 h3 => h1.bind (h2.bind h3)

/-! ### One side unfolds -/

/-- `one_sided`, called. -/
theorem LzCtx.oneC (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v)
    {k : W → PM σ α} {Q : α → St σ → Prop} (hQ : ∀ s' o fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → (∀ p, o = some p → VOK fs' p) → Runs (fun k => M.Os k u v) fs o fs' → wp (k (optW I'.V o)) Q X s') :
    wp ((Fd C Nm.prog nOne [I.V u, I.V v]).call k PM.throw) Q X s := by
  refine wp_callC (N := N) hN (fun hl => H.one ty b s.dec I fs u v hl h.dec hu hv) ?_
  rintro _ s1 c1 ⟨o, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
  exact hQ s1 o fs1 I1 ty1 c1 st1 a2 a1

/-- `reduce_nat`, called. -/
theorem LzCtx.litC (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u : Nat} (hu : VOK fs u)
    {k : W → PM σ α} {Q : α → St σ → Prop} (hQ : ∀ s' o fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → (∀ p, o = some p → VOK fs' p) → Runs (fun k => M.Lt k u) fs o fs' → wp (k (optW I'.V o)) Q X s') :
    wp ((Fd C Nm.prog nLit [I.V u]).call k PM.throw) Q X s := by
  refine wp_callC (N := N) hN (fun hl => H.lit ty b s.dec I fs u hl h.dec hu) ?_
  rintro _ s1 c1 ⟨o, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
  exact hQ s1 o fs1 I1 ty1 c1 st1 a2 a1

set_option maxHeartbeats 2000000 in
theorem lzOne_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) {ua ub : W} (ha : UnfW fs u ua) (hb : UnfW fs v ub) (hne : ¬ (ua ||| ub) = 0)
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Dl (lvlOps slot) cmp k u v A) 8 Q) {x2 x3 x4 x5 : W} :
    wp (lzOne C [ub, ua, x2, x3, x4, x5, tagW rv, tagW ru, I.V u, I.V v, wt]) Q X s := by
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
    cases oo with
    | some p =>
      refine wp_ite (fun q => absurd q (st1.pre.V_ne (v1 p rfl))) fun _ => wp_pure (wp_pure ?_)
      refine (o1.cont s1 u p fs1 I1 ty1 c1 st1 hu1 (v1 p rfl) (fun r fs' hr => runs_dl_L1 nu nv r1 hr) _ ?_).1
      show [_, _, _] = [_, _, _]
      rw [st1.ext.V u hu.2]; rfl
    | none =>
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      refine H.unfC c1 st1.pre hu1 (by rw [unfHead2_le h.wf st1.le hu, nu]; exact fun e => nomatch e) (st1.ext.V u hu.2).symm fun s2 e2 fs2 I2 ty2 c2 st2 v2 r2 => wp_popS (H.wc.call c2 st2.pre v2 rfl fun s3 a2 fs3 I3 ty3 c3 st3 v3 r3 => wp_pure (wp_pure (X := X) ?_))
      have st3' := st1.trans (st2.trans st3)
      refine (o2.cont s3 a2 v fs3 I3 ty3 c3 st3' v3 (vokUp st3'.le hv) (fun r fs' hr => runs_dl_L2 nu nv r1 (r2.bind r3) hr) _ ?_).1
      show [_, _, _] = [_, _, _]
      rw [st3'.ext.V v hv.2]
  refine wp_seqS (wp_ite (fun q => absurd q (nz c1 c2)) fun _ => wp_pure ?_)
  rcases ha with ⟨nu, rfl⟩ | ⟨ca, nu, rfl, a1, a2, a3⟩
  · refine wp_seqS (wp_ite (fun _ => H.oneC hN h hu hv fun s1 oo fs1 I1 ty1 c1 st1 v1 r1 => wp_popS (wp_seqS ?_)) fun q => absurd rfl q)
    have hv1 := vokUp st1.le hv
    cases oo with
    | some p =>
      refine wp_ite (fun q => absurd q (st1.pre.V_ne (v1 p rfl))) fun _ => wp_pure (wp_pure ?_)
      refine (o1.cont s1 p v fs1 I1 ty1 c1 st1 (v1 p rfl) hv1 (fun r fs' hr => runs_dl_R1 nu nv r1 hr) _ ?_).1
      show [_, _, _] = [_, _, _]
      rw [st1.ext.V v hv.2]; rfl
    | none =>
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      refine H.unfC c1 st1.pre hv1 (by rw [unfHead2_le h.wf st1.le hv, nv]; exact fun e => nomatch e) (st1.ext.V v hv.2).symm fun s2 e2 fs2 I2 ty2 c2 st2 v2 r2 => wp_popS (H.wc.call c2 st2.pre v2 rfl fun s3 a2 fs3 I3 ty3 c3 st3 v3 r3 => wp_pure (wp_pure (X := X) ?_))
      have st3' := st1.trans (st2.trans st3)
      refine (o2.cont s3 u a2 fs3 I3 ty3 c3 st3' (vokUp st3'.le hu) v3 (fun r fs' hr => runs_dl_R2 nu nv r1 (r2.bind r3) hr) _ ?_).1
      show [_, _, _] = [_, _, _]
      rw [st3'.ext.V u hu.2]
  exact wp_seqS (wp_ite (fun q => absurd q (nz a1 a2)) fun _ => wp_pure (lzRank_wp H hN h hu hv hru hrv a2 c2 a3 c3 nu nv o))

/-- The two heads. -/
theorem lzDel_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hne : u ≠ v) {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Dl (lvlOps slot) cmp k u v A) 6 Q) {x2 x3 x4 x5 : W} :
    wp (lzDel C [x2, x3, x4, x5, tagW rv, tagW ru, I.V u, I.V v, wt]) Q X s := by
  unfold lzDel
  refine wp_call ((unfoldable_wp (s := s.dec) H.ct H.more h.dec hu).imp ?_ fun _ _ _ x => wp_throw x)
  rintro ua _ ⟨rfl, ha⟩
  refine wp_popS (wp_call ((unfoldable_wp (s := s.dec.dec) H.ct H.more h.dec.dec hv).imp ?_ fun _ _ _ x => wp_throw x))
  rintro ub _ ⟨rfl, hb⟩
  have cc : s.dec.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hN)
  have st0 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s.dec.dec I fs := (EStep.refl h).at rfl rfl
  have o2 := (o.step st0 (Re1 := fun k => M.Dl (lvlOps slot) cmp k u v A) fun _ _ q => q).pop.pop
  refine wp_popS (wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => wp_pure (lzOne_wp H cc h.dec.dec hu hv hru hrv ha hb q o2)))
  have z : ∀ {fs : State} {v : Nat} {x : W}, UnfW fs v x → x = 0 → unfHead2 fs v = none := by
    rintro fs v x (⟨a, -⟩ | ⟨c, -, rfl, a1, a2, -⟩) e
    · exact a
    · exact absurd (nw_inj (b := 0) (by omega) (by decide) e) (by omega)
  obtain ⟨z1, z2⟩ : ua = 0 ∧ ub = 0 := by
    have q := congrArg BitVec.toNat q
    rw [BitVec.toNat_or, show (0 : W).toNat = 0 from rfl] at q
    exact ⟨BitVec.eq_of_toNat_eq (Nat.or_eq_zero_iff.mp q).1, BitVec.eq_of_toNat_eq (Nat.or_eq_zero_iff.mp q).2⟩
  exact o2.brk s.dec.dec u v fs I ty cc (.refl h.dec.dec) hu hv hne (fun r fs' hr => runs_dl_no (z ha z1) (z hb z2) hr) _ rfl

/-! ### Closed sides -/

set_option maxHeartbeats 1000000 in
theorem lzLitB_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hne : u ≠ v) {Q : SR → St σ → Prop}
    (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (reB M.Nc M.Wc M.Lz (M.Dl (lvlOps slot) cmp) u v A) 5 Q) {x3 x4 x5 : W} :
    wp (lzLitB C [x3, x4, x5, tagW rv, tagW ru, I.V u, I.V v, wt]) Q X s := by
  obtain ⟨d1, d2⟩ := h.vdep hv
  have d3 := h.nvals28
  unfold lzLitB
  refine wp_ev (a := nw (vdOf fs v)) (by exact d1) (wp_popS (wp_seqM (fun vs s' => ∃ oo fs' I' ty', vs = [optW I'.V oo, x3, x4, x5, tagW rv, tagW ru, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧ (∀ p, oo = some p → VOK fs' p) ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Nc k v u) fs oo fs') (wp_ite (fun q => ?_) fun q => ?_) ?_))
  · refine H.litC hN h hv fun s1 oo fs1 I1 ty1 c1 st1 v1 r1 => wp_pure ⟨oo, fs1, I1, ty1, by rw [st1.ext.V u hu.2, st1.ext.V v hv.2], c1, v1, st1, runs_nc_cl (nw_inj (b := 0) (by omega) (by decide) q) r1⟩
  · exact wp_pure ⟨none, fs, I, ty, rfl, hN, (fun _ e => nomatch e), .refl h, runs_nc_open fun e => q (by rw [e]; rfl)⟩
  rintro _ s1 ⟨oo, fs1, I1, ty1, rfl, c1, v1, st1, r1⟩
  have hu1 := vokUp st1.le hu; have hv1 := vokUp st1.le hv
  have o1 := o.pop
  cases oo with
  | some p =>
    refine wp_seqS (wp_ite (fun q => absurd q (st1.pre.V_ne (v1 p rfl))) fun _ => wp_seqS (H.wc.call c1 st1.pre (v1 p rfl) rfl fun s2 b2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure (wp_pure ?_)))
    refine (o1.cont s2 u b2 fs2 I2 ty2 c2 (st1.trans st2) (vokUp st2.le hu1) v2 (fun r fs' hr => runs_reB_some r1 r2 hr) _ ?_).1
    show [_, _, _] = [_, _, _]
    rw [st2.ext.V u hu1.2]
  | none =>
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q)
    exact lzDel_wp H c1 st1.pre hu1 hv1 (st1.le.vals _ _ hru) (st1.le.vals _ _ hrv) hne (o1.step st1 fun r fs2 hr => runs_reB_none r1 hr)

set_option maxHeartbeats 1000000 in
theorem lzLitA_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hne : u ≠ v) {Q : SR → St σ → Prop}
    (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (reR M.Nc M.Wc M.Lz (M.Dl (lvlOps slot) cmp) u v A) 4 Q) {x4 x5 : W} :
    wp (lzLitA C [x4, x5, tagW rv, tagW ru, I.V u, I.V v, wt]) Q X s := by
  obtain ⟨d1, d2⟩ := h.vdep hu
  have d3 := h.nvals28
  unfold lzLitA
  refine wp_ev (a := nw (vdOf fs u)) (by exact d1) (wp_popS (wp_seqM (fun vs s' => ∃ oo fs' I' ty', vs = [optW I'.V oo, x4, x5, tagW rv, tagW ru, I'.V u, I'.V v, wt] ∧ s'.clock ≤ N ∧ (∀ p, oo = some p → VOK fs' p) ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧ Runs (fun k => M.Nc k u v) fs oo fs') (wp_ite (fun q => ?_) fun q => ?_) ?_))
  · refine H.litC hN h hu fun s1 oo fs1 I1 ty1 c1 st1 v1 r1 => wp_pure ⟨oo, fs1, I1, ty1, by rw [st1.ext.V u hu.2, st1.ext.V v hv.2], c1, v1, st1, runs_nc_cl (nw_inj (b := 0) (by omega) (by decide) q) r1⟩
  · exact wp_pure ⟨none, fs, I, ty, rfl, hN, (fun _ e => nomatch e), .refl h, runs_nc_open fun e => q (by rw [e]; rfl)⟩
  rintro _ s1 ⟨oo, fs1, I1, ty1, rfl, c1, v1, st1, r1⟩
  have hu1 := vokUp st1.le hu; have hv1 := vokUp st1.le hv
  have o1 := o.pop
  cases oo with
  | some p =>
    refine wp_seqS (wp_ite (fun q => absurd q (st1.pre.V_ne (v1 p rfl))) fun _ => wp_seqS (H.wc.call c1 st1.pre (v1 p rfl) rfl fun s2 a2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure (wp_pure ?_)))
    refine (o1.cont s2 a2 v fs2 I2 ty2 c2 (st1.trans st2) v2 (vokUp st2.le hv1) (fun r fs' hr => runs_reA_some r1 r2 hr) _ ?_).1
    show [_, _, _] = [_, _, _]
    rw [st2.ext.V v hv1.2]
  | none =>
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q)
    exact lzLitB_wp H c1 st1.pre hu1 hv1 (st1.le.vals _ _ hru) (st1.le.vals _ _ hrv) hne (o1.step st1 fun r fs2 hr => runs_reA_none r1 hr)

/-- Behind the quick tests. -/
theorem lzRest_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} {ru rv : VRec} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some ru) (hrv : fs.vals[v]? = some rv) (hne : u ≠ v) (hnl : ¬ (ru.kind = 2 ∧ rv.kind = 2)) {Q : SR → St σ → Prop}
    (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Re (lvlOps slot) cmp k u v A) 2 Q) : wp (lzRest C [tagW rv, tagW ru, I.V u, I.V v, wt]) Q X s := by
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
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (M.Tl (lvlOps slot) cmp u v A) 0 Q) : wp (lzTags C [I.V u, I.V v, wt]) Q X s := by
  obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
  obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t1, gu⟩ := h.vtag hu.1 hru
  obtain ⟨t2, gv⟩ := h.vtag hv.1 hrv
  have ku := tagW_sp gu; have kv := tagW_sp gv
  have lu := (tagW_kind gu).1; have lv := (tagW_kind gv).1
  have eu : rowD fs u = ru := NM.L2.rowD_of hru
  have ev : rowD fs v = rv := NM.L2.rowD_of hrv
  unfold lzTags
  refine wp_ev (a := tagW ru) (by exact t1) (wp_ev (a := tagW rv) (by exact t2) (wp_popS (wp_seqI (fun vs s' => vs = [tagW rv, tagW ru, I.V u, I.V v, wt] ∧ s = s' ∧ ∀ j, j = 1 ∨ j = 6 ∨ j = 5 → ¬ (ru.kind = j ∧ rv.kind = j)) ?_ ?_)))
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
  refine wp_seqI (fun vs s' => vs = [tagW rv, tagW ru, I.V u, I.V v, wt] ∧ s = s' ∧ ¬ (ru.kind = 2 ∧ rv.kind = 2)) (wp_ite (fun q => wp_pure ⟨rfl, rfl, fun e => and2_zero.mp q ((lit_range gu).mpr e.1)⟩) fun q1 =>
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
    · exact k4) hr)

set_option maxHeartbeats 1000000 in
/-- **One round.** -/
theorem lzBody_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) (hw : wt = tyA I A)
    {Q : SR → St σ → Prop} (o : Out hctx hD hX slot S T cmp M nn N ty b s I fs A wt (fun k => M.Arm (lvlOps slot) cmp k u v A) 0 Q) : wp (lzBody C [I.V u, I.V v, wt]) Q X s := by
  unfold lzBody
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain rfl := h.V_inj hu hv q
    exact wp_pure (o.ret s true fs I ty hN (.refl h) runs_lz_eq)
  have hne : u ≠ v := fun e => q (by rw [e]; rfl)
  refine wp_ev (a := burnW fs.c.t.burn) (by exact h.cols.burn) (wp_seqI (fun vs s1 => ∃ fs1, vs = [I.V u, I.V v, wt] ∧ s1.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s1 I fs1 ∧ Runs (fun _ => NM.L2.round2) fs true fs1)
    (wp_ite (fun q1 => wp_ite (fun q2 => wp_pure (o.ret s false fs I ty hN (.refl h) (runs_lz_out hne (runs_round_zero ((burnW_zero h.cols.burnLt).mp q2))))) fun q2 => ?_)
      fun q1 => wp_pure ⟨fs, rfl, hN, .refl h, runs_round_none ((burnW_none h.cols.burnLt).mp (Decidable.not_not.mp q1))⟩) ?_)
  · obtain ⟨j, hj⟩ : ∃ j, fs.c.t.burn = some (j + 1) := by
      cases e : fs.c.t.burn with
      | none => exact absurd ((burnW_none h.cols.burnLt).mpr e) q1
      | some k => cases k with
        | zero => exact absurd ((burnW_zero h.cols.burnLt).mpr e) q2
        | succ j => exact ⟨j, rfl⟩
    have lj := h.cols.burnLt _ hj
    obtain ⟨k1, k2⟩ := h.setBurn H.env (some j) fun k e => by cases e; omega
    refine wp_upd (m := upd1 s.mem GFUEL (burnW (some j))) (by rw [hj, burnW_pred lj]; exact k1) (wp_pure ⟨_, rfl, hN, k2, runs_round_succ hj⟩)
  rintro _ s1 ⟨fs1, rfl, c1, st1, r1⟩
  exact lzTags_wp H c1 st1.pre (vokUp st1.le hu) (vokUp st1.le hv) (fun t e => vokUp st1.le (hA t e)) hw hne (o.step st1 fun r fs2 hr => runs_lz_in hne r1 hr)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lzRest_wp
#print axioms ConPanqueque.Lift.Stores.lzBody_wp
