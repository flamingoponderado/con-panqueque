import ConPanqueque.Lift.Checker.LazyA
import ConPanqueque.Lift.Checker.CvLit

/-!
# the callees of `cv_lazy`, called; and its small helpers

`cv_rigid`, `cv_hasctor`, `cv_ctorarg` only read, and their answers are heuristic: nothing is claimed of them.  **`cv_low_wp`**: `cv_low` unfolds its first side
a few times and says whether it met the second.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW slot4 slot4_toNat slot4_succ slot4_shift)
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

/-! ### The helpers that only read -/

/-- A cell of the globals. -/
theorem glob_rd (hV : EnvN (lvlSvc hctx hD hX slot S)) {a : W} (h8 : a.toNat % 8 = 0) (h1 : 68719476736 ≤ a.toNat) (h2 : a.toNat < 68719484928) (m : W → W) : ld64 C m a = some (m a) := by
  rw [ld64, ite_eq_left (hV.reg.glob _ h8 h1 h2)]

theorem cv_rigid_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : CtIn hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_cv_rigid C (I.V v)) (fun _ s' => s' = s) X s := by
  obtain ⟨hd, t, -, hhd, ht, hw⟩ := h.headArgs hv
  obtain ⟨rh, hr⟩ := NM.L2.get_of_lt hhd.2
  obtain ⟨th, rngh⟩ := h.vtag hhd.1 hr
  dsimp only [Nm.l_cv_rigid, Nm.s_cv_rigid]
  refine wp_ev (a := t) (by exact ht) (wp_ite (fun _ => wp_pure rfl) fun q => ?_)
  obtain ⟨-, hw⟩ := hw.resolve_right fun e => q e.1
  refine wp_ev (a := I.V hd) (by exact hw) (wp_ev (a := tagW rh) (by exact th) (wp_ite (fun _ => wp_pure rfl) fun _ => wp_ite (fun _ => wp_pure rfl) fun q => ?_))
  obtain ⟨c, ls, rfl⟩ := tagW_const rngh (Decidable.byContradiction q)
  obtain ⟨w1, -⟩ := h.vrow hhd.1 hr rfl
  obtain ⟨w, k1, q'⟩ := hT _ _ _ _ _ h.tab c rngh.1
  refine wp_ev (a := nw c) (by exact w1) (wp_ev (a := w) (by exact k1) (wp_ev (a := nw (fs.ct c).kind) (by exact q'.kind.1) (wp_ite (fun _ => wp_pure rfl) fun _ =>
    wp_ev (by exact glob_rd hV (a := 68719477264) (by decide) (by decide) (by decide) s.mem) (wp_pure rfl))))

set_option maxHeartbeats 1000000 in
theorem cv_hasctor_wp (hT : CtIn hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) (d : W) :
    wp (Nm.l_cv_hasctor C (I.V v) d) (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock) X s := by
  dsimp only [Nm.l_cv_hasctor, Nm.s_cv_hasctor]
  refine wp_retS (wp_seqI (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock)
    (wp_while (fun vs s' => ∃ v d, vs = [I.V v, d] ∧ VOK fs v ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock) ?_ ⟨v, d, rfl, hv, rfl, rfl, Nat.le_refl _⟩) fun _ s' q => wp_pure q)
  rintro _ s1 ⟨v, d, rfl, hv, m1, m2, m3⟩
  refine ⟨d, rfl, fun _ => ⟨m1, m2, m3⟩, fun _ => ?_⟩
  have h := h.at (s' := s1.dec) m1 m2
  have m3 : s1.dec.clock ≤ s.clock := Nat.le_trans (Nat.sub_le _ _) m3
  have m1 : s1.dec.mem = s.mem := m1
  have m2 : s1.dec.ffi = s.ffi := m2
  generalize s1.dec = s1 at h m1 m2 m3
  obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t1, gv⟩ := h.vtag hv.1 hrv
  refine wp_ev (a := tagW rv) (by exact t1) (wp_ite (fun _ => wp_pure ⟨m1, m2, m3⟩) fun q => ?_)
  obtain ⟨hd, as, rfl⟩ := tagW_app gv (Decidable.byContradiction q)
  obtain ⟨hd', t, e, hhd, ht, hw⟩ := h.headArgs hv
  have e11 : t = 11 := Option.some.inj (ht.symm.trans t1)
  obtain ⟨-, hw⟩ := hw.resolve_right fun e => e.1 e11
  obtain ⟨rh, hr⟩ := NM.L2.get_of_lt hhd.2
  obtain ⟨th, rngh⟩ := h.vtag hhd.1 hr
  refine wp_ev (a := I.V hd') (by exact hw) (wp_ev (a := tagW rh) (by exact th) (wp_ite (fun _ => wp_pure ⟨m1, m2, m3⟩) fun q => ?_))
  obtain ⟨c, ls, rfl⟩ := tagW_const rngh (Decidable.byContradiction q)
  obtain ⟨w1, -⟩ := h.vrow hhd.1 hr rfl
  obtain ⟨w, k1, q'⟩ := hT _ _ _ _ _ h.tab c rngh.1
  refine wp_ev (a := nw c) (by exact w1) (wp_ev (a := w) (by exact k1) (wp_ev (a := nw (fs.ct c).kind) (by exact q'.kind.1) (wp_ite (fun _ => wp_pure ⟨m1, m2, m3⟩) fun _ => ?_)))
  -- its first argument
  obtain ⟨⟨-, has⟩, hne, -⟩ := h.wf.rows v _ hrv
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, as = x :: xs := by cases as with | nil => exact absurd rfl hne | cons x xs => exact ⟨x, xs, rfl⟩
  have hx : VOK fs x := ⟨(has x List.mem_cons_self).1, Nat.lt_trans (has x List.mem_cons_self).2 hv.2⟩
  obtain ⟨-, -, p, p1, -, p3⟩ := h.vspine hv.1 hrv
  have p3 := p3 0 x rfl
  rw [slot4_zero] at p3
  obtain ⟨rx, hrx⟩ := NM.L2.get_of_lt hx.2
  obtain ⟨tx, gx⟩ := h.vtag hx.1 hrx
  refine wp_ev (a := p) (by exact p1) (wp_ev (a := I.V x) (by exact p3) (wp_ev (a := tagW rx) (by exact tx) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨x, d - 1, rfl, hx, m1, m2, m3⟩)))
  obtain ⟨c, ls, rfl⟩ := tagW_const gx q
  obtain ⟨w1, -⟩ := h.vrow hx.1 hrx rfl
  obtain ⟨w, k1, q'⟩ := hT _ _ _ _ _ h.tab c gx.1
  exact wp_ev (a := nw c) (by exact w1) (wp_ev (a := w) (by exact k1) (wp_ev (a := nw (fs.ct c).kind) (by exact q'.kind.1) (wp_ite (fun _ => wp_pure ⟨m1, m2, m3⟩) fun _ => wp_pure ⟨m1, m2, m3⟩)))

set_option maxHeartbeats 2000000 in
theorem cv_ctorarg_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : CtIn hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v hu' hv' : Nat} {as bs : List Nat} (hu : VOK fs u) (hv : VOK fs v)
    (hru : fs.vals[u]? = some (.app hu' as)) (hrv : fs.vals[v]? = some (.app hv' bs)) (hl : as.length = bs.length) :
    wp (Nm.l_cv_ctorarg C (I.V u) (I.V v)) (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock) X s := by
  obtain ⟨l1, ⟨w1, a1, a2⟩, p, p1, p2, p3⟩ := h.vspine hu.1 hru
  obtain ⟨l2, -, q, q1, q2, q3⟩ := h.vspine hv.1 hrv
  obtain ⟨⟨-, has⟩, -⟩ := h.wf.rows u _ hru
  obtain ⟨⟨-, hbs⟩, -⟩ := h.wf.rows v _ hrv
  dsimp only [Nm.l_cv_ctorarg, Nm.s_cv_ctorarg]
  refine wp_ev (a := p) (by exact p1) (wp_ev (a := q) (by exact q1) (wp_ev (a := w1) (by exact a1) (wp_retS ?_)))
  rw [a2, slot4_shift, nw_toNat (by omega)]
  refine wp_seqI (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock)
    (wp_while (fun vs s' => ∃ j, j ≤ as.length ∧ vs = [slot4 (p <<< (2 : Nat)) as.length, slot4 (q <<< (2 : Nat)) j, slot4 (p <<< (2 : Nat)) j, I.V u, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock) ?_
      ⟨0, Nat.zero_le _, by rw [slot4_zero, slot4_zero], rfl, rfl, Nat.le_refl _⟩) fun _ s' q => wp_pure q
  rintro _ s1 ⟨j, hj, rfl, m1, m2, m3⟩
  refine ⟨if slot4 (p <<< (2 : Nat)) j ≠ slot4 (p <<< (2 : Nat)) as.length then 1 else 0, rfl, fun _ => ⟨m1, m2, m3⟩, fun e => ?_⟩
  have hj : j < as.length := Nat.lt_of_le_of_ne hj fun c => e (ite_eq_right fun d => d (by rw [c]))
  have h := h.at (s' := s1.dec) m1 m2
  have m3 : s1.dec.clock ≤ s.clock := Nat.le_trans (Nat.sub_le _ _) m3
  have m1 : s1.dec.mem = s.mem := m1
  have m2 : s1.dec.ffi = s.ffi := m2
  generalize s1.dec = s1 at h m1 m2 m3
  have ex := List.getElem?_eq_getElem hj
  have ey := List.getElem?_eq_getElem (hl ▸ hj)
  have hx : VOK fs as[j] := ⟨(has _ (List.getElem_mem hj)).1, Nat.lt_trans (has _ (List.getElem_mem hj)).2 hu.2⟩
  have hy : VOK fs (bs[j]'(hl ▸ hj)) := ⟨(hbs _ (List.getElem_mem (hl ▸ hj))).1, Nat.lt_trans (hbs _ (List.getElem_mem (hl ▸ hj))).2 hv.2⟩
  have p3 := p3 j _ ex; have q3 := q3 j _ ey
  rw [← m1] at p3 q3
  generalize as[j] = x at p3 hx
  generalize bs[j]'(hl ▸ hj) = y at q3 hy
  have fin : ∀ s2 : St σ, s2.mem = s.mem → s2.ffi = s.ffi → s2.clock ≤ s.clock → ∃ j', j' ≤ as.length ∧ [slot4 (p <<< (2 : Nat)) as.length, slot4 (q <<< (2 : Nat)) j + 4, slot4 (p <<< (2 : Nat)) j + 4, I.V u, I.V v] =
      [slot4 (p <<< (2 : Nat)) as.length, slot4 (q <<< (2 : Nat)) j', slot4 (p <<< (2 : Nat)) j', I.V u, I.V v] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ s2.clock ≤ s.clock := fun s2 e1 e2 e3 => ⟨j + 1, hj, by rw [slot4_succ, slot4_succ], e1, e2, e3⟩
  refine wp_ev (a := I.V x) (by exact p3) (wp_ev (a := I.V y) (by exact q3) (wp_popS (wp_seqI (fun vs s' => vs = [I.V y, I.V x, slot4 (p <<< (2 : Nat)) as.length, slot4 (q <<< (2 : Nat)) j, slot4 (p <<< (2 : Nat)) j, I.V u, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock) ?_ ?_)))
  · refine wp_ite (fun _ => ?_) fun _ => ?_
    · obtain ⟨rx, hrx⟩ := NM.L2.get_of_lt hx.2
      obtain ⟨tx, gx⟩ := h.vtag hx.1 hrx
      refine wp_ev (a := tagW rx) (by exact tx) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, m1, m2, m3⟩)
      obtain ⟨c, ls, rfl⟩ := tagW_const gx q
      obtain ⟨w1, -⟩ := h.vrow hx.1 hrx rfl
      obtain ⟨w, k1, q'⟩ := hT _ _ _ _ _ h.tab c gx.1
      exact wp_ev (a := nw c) (by exact w1) (wp_ev (a := w) (by exact k1) (wp_ev (a := nw (fs.ct c).kind) (by exact q'.kind.1) (wp_ite (fun _ => wp_pure ⟨m1, m2, m3⟩) fun _ => wp_pure ⟨rfl, m1, m2, m3⟩)))
    · refine wp_call ((cv_litof_wp (s := s1.dec) hV h.dec hx).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w _ rfl
      refine wp_popS (wp_seqI (fun vs s' => vs = [w, I.V y, I.V x, slot4 (p <<< (2 : Nat)) as.length, slot4 (q <<< (2 : Nat)) j, slot4 (p <<< (2 : Nat)) j, I.V u, I.V v] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock)
        (wp_ite (fun _ => wp_pure ⟨rfl, m1, m2, Nat.le_trans (Nat.sub_le _ _) m3⟩) fun _ => ?_) ?_)
      · refine wp_call ((cv_litof_wp (s := s1.dec.dec) hV h.dec.dec hy).imp ?_ fun _ _ _ x => wp_throw x)
        rintro w' _ rfl
        have c3 : s1.dec.dec.clock ≤ s.clock := Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) m3
        exact wp_ite (fun _ => wp_pure ⟨rfl, m1, m2, c3⟩) fun _ => wp_ite (fun _ => wp_pure ⟨m1, m2, c3⟩) fun _ => wp_pure ⟨rfl, m1, m2, c3⟩
      rintro _ s0 ⟨rfl, z1, z2, z3⟩
      have h0 := h.at (s' := s0.dec) (z1.trans m1.symm) (z2.trans m2.symm)
      refine wp_call ((cv_hasctor_wp (s := s0.dec) hT h0 hx 3).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s2 ⟨e1, e2, e3⟩
      have e3 : s2.clock ≤ s.clock := Nat.le_trans e3 (Nat.le_trans (Nat.sub_le _ _) z3)
      have e1 := e1.trans z1; have e2 := e2.trans z2
      refine wp_ite (fun _ => wp_pure ⟨rfl, e1, e2, e3⟩) fun _ => wp_popS ?_
      have h2 := h.at (s' := s2.dec) (e1.trans m1.symm) (e2.trans m2.symm)
      refine wp_call ((cv_hasctor_wp (s := s2.dec) hT h2 hy 3).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s3 ⟨d1, d2, d3⟩
      have d3 : s3.clock ≤ s.clock := Nat.le_trans d3 (Nat.le_trans (Nat.sub_le _ _) e3)
      exact wp_ite (fun _ => wp_pure ⟨rfl, d1.trans e1, d2.trans e2, d3⟩) fun _ => wp_pure ⟨d1.trans e1, d2.trans e2, d3⟩
  rintro _ s2 ⟨rfl, e1, e2, e3⟩
  exact wp_pure (fin s2 e1 e2 e3)

/-! ### `cv_low` -/

set_option maxHeartbeats 2000000 in
/-- **`cv_low`**: some unfoldings of the first side, and whether they are the second. -/
theorem cv_low_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u z : Nat} (hu : VOK fs u) (hz : VOK fs z) (nu : unfHead2 fs u ≠ none) (hne : u ≠ z) (rk : W) :
    wp (Fd C Nm.prog nLow [I.V u, I.V z, rk]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => (∃ n a2, UnC M.Uw fs u n a2 fs' ∧ r = decide (a2 = z)) ∧ x = bw r) s') X s := by
  unfold Fd; rw [Nm.F_cv_low hctx]
  show wp (Nm.l_cv_low C _ _ _) _ _ _
  dsimp only [Nm.l_cv_low, Nm.s_cv_low]
  refine wp_retS (wp_seqI (fun _ s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => (∃ n a2, UnC M.Uw fs u n a2 fs' ∧ r = decide (a2 = z)) ∧ (0 : W) = bw r) s')
    (wp_while (fun vs s' => ∃ k n a fs1 I1 ty1, vs = [k, I1.V a, I1.V z, rk] ∧ s'.clock ≤ N ∧ VOK fs1 a ∧ unfHead2 fs1 a ≠ none ∧ a ≠ z ∧ UnC M.Uw fs u n a fs1 ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1) ?_ ⟨6, 0, u, fs, I, ty, rfl, hN, hu, nu, hne, ⟨rfl, rfl⟩, .refl h⟩) fun _ s' q => wp_pure q)
  rintro _ s1 ⟨k, n, a, fs1, I1, ty1, rfl, c1, ha, na, hne, r1, st1⟩
  refine ⟨k, rfl, fun _ => ⟨false, fs1, I1, ty1, ⟨⟨n, a, r1, (decide_eq_false hne).symm⟩, rfl⟩, st1⟩, fun _ => ?_⟩
  have st1 := st1.at (s' := s1.dec) rfl rfl
  have c1 : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) c1
  generalize s1.dec = s1 at st1 c1
  refine H.unfC c1 st1.pre ha na rfl fun s2 e2 fs2 I2 ty2 c2 st2 v2 r2 => wp_popS (wp_seqS (H.wc.call c2 st2.pre v2 rfl fun s3 a3 fs3 I3 ty3 c3 st3 v3 r3 => wp_pure ?_))
  have st23 := st2.trans st3
  have st := st1.trans st23
  have hz3 := vokUp st.le hz
  have run : UnC M.Uw fs u (n + 1) a3 fs3 := ⟨a, fs1, r1, r2.bind r3⟩
  have ez : I1.V z = I3.V z := (st23.ext.V z (vokUp st1.le hz).2).symm
  show wp (if I3.V a3 = I1.V z then _ else _) _ _ _
  refine wp_ite (fun q => wp_pure ⟨true, fs3, I3, ty3, ⟨⟨n + 1, a3, run, (decide_eq_true (st.pre.V_inj v3 hz3 (q.trans ez))).symm⟩, rfl⟩, st⟩) fun q => ?_
  have hne3 : a3 ≠ z := fun e => q (by rw [ez, e])
  have no : ∀ s' : St σ, s'.mem = s3.mem → s'.ffi = s3.ffi → ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => (∃ n a2, UnC M.Uw fs u n a2 fs' ∧ r = decide (a2 = z)) ∧ (0 : W) = bw r) s' :=
    fun s' e1 e2 => ⟨false, fs3, I3, ty3, ⟨⟨n + 1, a3, run, (decide_eq_false hne3).symm⟩, rfl⟩, st.at e1 e2⟩
  refine wp_call ((unfoldable_wp (s := s3.dec) H.ct H.more st.pre.dec v3).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w _ ⟨rfl, hw⟩
  refine wp_ite (fun _ => wp_pure (no _ rfl rfl)) fun q => ?_
  obtain ⟨c, nu3, rfl, -, lc, hk⟩ := hw.resolve_left fun e => q e.2
  have st' := st.at (s' := s3.dec) rfl rfl
  obtain ⟨wc, w1, qc⟩ := H.ct _ _ _ _ _ st'.pre.tab c lc
  obtain ⟨d1, -, fl, d2, -⟩ := qc.dfn hk
  refine wp_ev (a := wc) (by exact w1) (wp_ev (a := fl) (by exact d2) (wp_popS (wp_seqI (fun vs s' => vs = [nw c, I2.V e2, k, I3.V a3, I1.V z, rk] ∧ s' = s3.dec) ?_ ?_)))
  · exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_ev (a := wc) (by exact w1) (wp_ev (a := rkW (fs3.ct c).rank) (by exact d1) (wp_ite (fun _ => wp_pure (no _ rfl rfl)) fun _ => wp_pure ⟨rfl, rfl⟩))
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_pure ⟨k - 1, n + 1, a3, fs3, I3, ty3, ?_, Nat.le_trans (Nat.sub_le _ _) c3, v3, by rw [nu3]; exact Option.some_ne_none _, hne3, run, st'⟩
  rw [← ez]; rfl
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cv_rigid_wp
#print axioms ConPanqueque.Lift.Stores.cv_ctorarg_wp
#print axioms ConPanqueque.Lift.Stores.cv_low_wp
