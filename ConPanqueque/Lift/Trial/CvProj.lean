import ConPanqueque.Lift.Trial.LazyC

/-!
# Trial: `cv_proj`

**`cv_proj_wp`**: the comparison of the field `i` of two structures is the model's `projRule2`: the structures are
unfolded in step, tried as applications of the same head, and only at the end is the field taken.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (VRec State K VOK rowD AtomOps LvlCmp LitOps orElse2 try2 projLoop2 projRule2 pick2 unfHead2)

variable {σ : Type}

/-! ### The text -/

section
abbrev nPrC : MlS := nm [114, 101, 100, 117, 99, 101, 95, 112, 114, 111, 106, 95, 99, 111, 114, 101]

/-- `app_rule` where both sides have the same head, on a budget if there was none. -/
noncomputable def pjApp (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 1 0 = x.getD 0 0 then PM.ev (fun s => ld8 C s.mem (x.getD 6 0 <<< 5 + 20)) fun y => if y = 11 then PM.ev (fun s => ld8 C s.mem (x.getD 7 0 <<< 5 + 20)) fun y => if y = 11 then
    PM.ev (fun s => ld32 C s.mem (x.getD 6 0 <<< 5 + 20)) fun y => PM.ev (fun s => ld32 C s.mem (x.getD 7 0 <<< 5 + 20)) fun y_1 => if y >>> 16 = y_1 >>> 16 then
      PM.ev (fun x => ld64 C x.mem 68719479328) fun v => PM.popS List.tail ((if v = 18446744073709551615 then PM.upd (fun x => st64 C x 68719479328 512) (PM.pure (SR.norm (v :: x))) else PM.pure (SR.norm (v :: x))).seqS fun x =>
        (Fd C Nm.prog nApp [x.getD 7 0, x.getD 8 0]).call (fun w => PM.upd (fun x_1 => st64 C x_1 68719479328 (x.getD 0 0)) (if w = 0 then PM.pure (SR.norm x) else PM.pure (SR.retv 1))) PM.throw)
    else PM.pure (SR.norm x) else PM.pure (SR.norm x) else PM.pure (SR.norm x) else PM.pure (SR.norm x)

/-- Which sides are unfolded: the higher rank, or both. -/
noncomputable def pjPick (C : Ctx) (x : List W) : PM σ SR :=
  if ((if x.getD 1 0 ≠ 0 then 1 else 0) &&& if x.getD 0 0 ≠ 0 then (1 : W) else 0) = 0 then PM.pure (SR.norm ((if x.getD 0 0 ≠ 0 then 1 else 0) :: (if x.getD 1 0 ≠ 0 then 1 else 0) :: x))
  else PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 1 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld64 C s.mem (94489280512 + y <<< (7 : Nat) + 56)) fun v =>
    PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 0 0 <<< (2 : Nat))) fun v_1 => PM.ev (fun s => ld64 C s.mem (94489280512 + v_1 <<< (7 : Nat) + 56)) fun v_2 =>
    PM.popS (fun vs => vs.tail.tail) ((if v < v_2 then PM.pure (SR.norm (v_2 :: v :: (if x.getD 0 0 ≠ 0 then 1 else 0) :: 0 :: x)) else PM.pure (SR.norm (v_2 :: v :: (if x.getD 0 0 ≠ 0 then 1 else 0) :: (if x.getD 1 0 ≠ 0 then 1 else 0) :: x))).seqS fun x =>
      if x.getD 0 0 < x.getD 1 0 then PM.pure (SR.norm (x.set 2 0)) else PM.pure (SR.norm x))

/-- The sides, unfolded. -/
noncomputable def pjUnf (C : Ctx) (x : List W) : PM σ SR :=
  (if x.getD 1 0 = 0 then PM.pure (SR.norm x) else (Fd C Nm.prog nUnf [x.getD 8 0]).call (fun w => PM.pure (SR.norm (x.set 8 w))) PM.throw).seqS fun x =>
    if x.getD 0 0 = 0 then PM.pure (SR.norm x) else (Fd C Nm.prog nUnf [x.getD 9 0]).call (fun w => PM.pure (SR.norm (x.set 9 w))) PM.throw

/-- A round. -/
noncomputable def pjBody (C : Ctx) (x : List W) : PM σ SR :=
  ((Fd C Nm.prog nWc [x.getD 4 0]).call (fun w => PM.pure (SR.norm (x.set 4 w))) PM.throw).seqS fun x => ((Fd C Nm.prog nWc [x.getD 5 0]).call (fun w => PM.pure (SR.norm (x.set 5 w))) PM.throw).seqS fun x =>
    if x.getD 4 0 = x.getD 5 0 then PM.pure (SR.retv 1) else (Nm.l_unfoldable C (x.getD 4 0)).call (fun w => PM.popS List.tail ((Nm.l_unfoldable C (x.getD 5 0)).call (fun w_1 => PM.popS List.tail
      ((if w ||| w_1 = 0 then PM.pure (SR.brk (w_1 :: w :: x)) else PM.pure (SR.norm (w_1 :: w :: x))).seqS fun x => (pjApp C x).seqS fun x => PM.popS (fun vs => vs.tail.tail) ((pjPick C x).seqS fun x => pjUnf C x))) PM.throw)) PM.throw

/-- The two fields. -/
noncomputable def pjEnd (C : Ctx) (x : List W) : PM σ SR :=
  (Nm.l_reduce_proj_core C (x.getD 2 0) (x.getD 3 0) (x.getD 4 0)).call (fun w => PM.popS List.tail ((if w = 0 then PM.pure (SR.norm (w :: x)) else (Nm.l_reduce_proj_core C (x.getD 2 0) (x.getD 3 0) (x.getD 5 0)).call (fun w_1 =>
      if w_1 = 0 then PM.pure (SR.norm (w :: x)) else PM.popS List.tail ((Fd C Nm.prog nCv [w, w_1, 0]).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw).seqS fun x =>
    (Fd C Nm.prog nCv [x.getD 2 0, x.getD 1 0, 0]).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw

theorem proj_text (C : Ctx) (a b c d : W) : Nm.l_cv_proj (σ := σ) C a b c d = ((PM.while (fun _ _ => some 1) (pjBody C) [d, c, a, b, c, d]).seqS fun x => pjEnd C x).retS := rfl
end

/-! ### The model -/

section
variable {M : LzM} {sn i a₀ b₀ : Nat} {fs fs1 fs2 fs3 fs4 fs5 fs' : State} {a b a1 b1 a2 b2 n : Nat} {r : Bool}

/-- The loop of the model. -/
noncomputable def Pl (M : LzM) (sn i a₀ b₀ n a b : Nat) : Nat × Nat → K Bool := fun k => projLoop2 (M.Wc k) (M.Um k) (M.At k) (M.Pr k) (M.Cv k) sn i a₀ b₀ n a b

/-- The end of the loop. -/
noncomputable def pjE (M : LzM) (sn i a₀ b₀ a₁ b₁ : Nat) : Nat × Nat → K Bool := fun k =>
  M.Pr k sn i a₁ >>= fun o =>
    match o with
    | none => M.Cv k a₀ b₀ none
    | some x => M.Pr k sn i b₁ >>= fun o =>
      match o with
      | none => M.Cv k a₀ b₀ none
      | some y => M.Cv k x y none

/-- What follows an attempt that failed. -/
noncomputable def pjN (M : LzM) (sn i a₀ b₀ n a₁ b₁ : Nat) : Nat × Nat → K Bool := fun k =>
  orElse2 (try2 (M.At k a₁ b₁)) (pick2 >>= fun c => (if c = 1 then pure a₁ else M.Um k a₁) >>= fun a₂ => (if c = 0 then pure b₁ else M.Um k b₁) >>= fun b₂ => Pl M sn i a₀ b₀ n a₂ b₂ k)

theorem runs_pl_eq (h1 : Runs (fun k => M.Wc k a) fs a1 fs1) (h2 : Runs (fun k => M.Wc k b) fs1 a1 fs2) : Runs (Pl M sn i a₀ b₀ 0 a b) fs true fs2 := by
  refine (h1.bind (g := fun k a₁ => M.Wc k b >>= fun b₁ => if a₁ = b₁ then pure true else pjE M sn i a₀ b₀ a₁ b₁ k) (h2.bind (g := fun k b₁ => if a1 = b₁ then pure true else pjE M sn i a₀ b₀ a1 b₁ k) ?_)).eq fun k => ?_
  · simp only [ite_true]; exact .pure _ _
  · unfold Pl; rw [projLoop2]; rfl

theorem runs_pl_end (h1 : Runs (fun k => M.Wc k a) fs a1 fs1) (h2 : Runs (fun k => M.Wc k b) fs1 b1 fs2) (hne : a1 ≠ b1) (h3 : Runs (pjE M sn i a₀ b₀ a1 b1) fs2 r fs') : Runs (Pl M sn i a₀ b₀ 0 a b) fs r fs' := by
  refine (h1.bind (g := fun k a₁ => M.Wc k b >>= fun b₁ => if a₁ = b₁ then pure true else pjE M sn i a₀ b₀ a₁ b₁ k) (h2.bind (g := fun k b₁ => if a1 = b₁ then pure true else pjE M sn i a₀ b₀ a1 b₁ k) ?_)).eq fun k => ?_
  · simp only [ite_eq_right hne]; exact h3
  · unfold Pl; rw [projLoop2]; rfl

theorem runs_pl_more (h1 : Runs (fun k => M.Wc k a) fs a1 fs1) (h2 : Runs (fun k => M.Wc k b) fs1 b1 fs2) (hne : a1 ≠ b1) (h3 : Runs (pjN M sn i a₀ b₀ n a1 b1) fs2 r fs') : Runs (Pl M sn i a₀ b₀ (n + 1) a b) fs r fs' := by
  refine (h1.bind (g := fun k a₁ => M.Wc k b >>= fun b₁ => if a₁ = b₁ then pure true else pjN M sn i a₀ b₀ n a₁ b₁ k) (h2.bind (g := fun k b₁ => if a1 = b₁ then pure true else pjN M sn i a₀ b₀ n a1 b₁ k) ?_)).eq fun k => ?_
  · simp only [ite_eq_right hne]; exact h3
  · unfold Pl; rw [projLoop2]; rfl

theorem runs_pn_yes (h : Runs (fun k => M.At k a1 b1) fs true fs') : Runs (pjN M sn i a₀ b₀ n a1 b1) fs true fs' := runs_or_t (runs_try h)

theorem runs_pn_go (c : Nat) (h : Runs (fun k => try2 (M.At k a1 b1)) fs false fs1) (h1 : Runs (fun k => if c = 1 then pure a1 else M.Um k a1) fs1 a2 fs2) (h2 : Runs (fun k => if c = 0 then pure b1 else M.Um k b1) fs2 b2 fs3)
    (h3 : Runs (Pl M sn i a₀ b₀ n a2 b2) fs3 r fs') : Runs (pjN M sn i a₀ b₀ n a1 b1) fs r fs' :=
  runs_or_f h (runs_picked (f := fun k c => (if c = 1 then pure a1 else M.Um k a1) >>= fun a₂ => (if c = 0 then pure b1 else M.Um k b1) >>= fun b₂ => Pl M sn i a₀ b₀ n a₂ b₂ k) c
    (h1.bind (g := fun k a₂ => (if c = 0 then pure b1 else M.Um k b1) >>= fun b₂ => Pl M sn i a₀ b₀ n a₂ b₂ k) (h2.bind (g := fun k b₂ => Pl M sn i a₀ b₀ n a2 b₂ k) h3)))

theorem runs_pe_a (h1 : Runs (fun k => M.Pr k sn i a1) fs none fs1) (h2 : Runs (fun k => M.Cv k a₀ b₀ none) fs1 r fs') : Runs (pjE M sn i a₀ b₀ a1 b1) fs r fs' := by
  unfold pjE
  exact h1.bind (g := fun k o => match o with
    | none => M.Cv k a₀ b₀ none
    | some x => M.Pr k sn i b1 >>= fun o =>
      match o with
      | none => M.Cv k a₀ b₀ none
      | some y => M.Cv k x y none) h2

theorem runs_pe_some {x : Nat} {o : Option Nat} (h1 : Runs (fun k => M.Pr k sn i a1) fs (some x) fs1) (h2 : Runs (fun k => M.Pr k sn i b1) fs1 o fs2)
    (h3 : Runs (fun k => match o with
      | none => M.Cv k a₀ b₀ none
      | some y => M.Cv k x y none) fs2 r fs') : Runs (pjE M sn i a₀ b₀ a1 b1) fs r fs' := by
  unfold pjE
  exact h1.bind (g := fun k o => match o with
    | none => M.Cv k a₀ b₀ none
    | some x => M.Pr k sn i b1 >>= fun o =>
      match o with
      | none => M.Cv k a₀ b₀ none
      | some y => M.Cv k x y none) (h2.bind (g := fun k o => match o with
      | none => M.Cv k a₀ b₀ none
      | some y => M.Cv k x y none) h3)
end

/-! ### The program -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty ty1 : Gh} {b : W} {s s1 : St σ} {I I1 : IdMap} {fs fs1 : State} {N : Nat} {cmp : LvlCmp} {M : LzM}

theorem UnfW.zero {fs : State} {v : Nat} {x : W} (h : UnfW fs v x) (e : x = 0) : unfHead2 fs v = none := by
  rcases h with ⟨a, -⟩ | ⟨c, -, rfl, a1, a2, -⟩
  · exact a
  · exact absurd (nw_inj (b := 0) (by omega) (by decide) e) (by omega)
theorem UnfW.pos {fs : State} {v : Nat} {x : W} (h : UnfW fs v x) (e : x ≠ 0) : unfHead2 fs v ≠ none := by
  rcases h with ⟨-, a⟩ | ⟨c, a, -⟩
  · exact absurd a e
  · rw [a]; exact Option.some_ne_none _

set_option maxHeartbeats 2000000 in
theorem pjApp_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) {ua ub x2 x3 x4 x5 : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun k => M.At k u v) fs true fs' → Q (.retv 1) s') :
    wp (pjApp C [ub, ua, x2, x3, x4, x5, I.V u, I.V v]) (midQ (fun vs s' => ∃ fs' I' ty', vs = [ub, ua, x2, x3, x4, x5, I'.V u, I'.V v] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      Runs (fun k => try2 (M.At k u v)) fs false fs') Q) X s := by
  obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
  obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t1, gu⟩ := h.vtag hu.1 hru
  obtain ⟨t2, gv⟩ := h.vtag hv.1 hrv
  have hV := H.env
  have no : midQ (fun vs s' => ∃ fs' I' ty', vs = [ub, ua, x2, x3, x4, x5, I'.V u, I'.V v] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      Runs (fun k => try2 (M.At k u v)) fs false fs') Q (.norm [ub, ua, x2, x3, x4, x5, I.V u, I.V v]) s := ⟨fs, I, ty, rfl, hN, .refl h, runs_try_no _ _⟩
  unfold pjApp
  refine wp_ite (fun _ => wp_ev (a := tagW ru) (by exact t1) (wp_ite (fun q1 => wp_ev (a := tagW rv) (by exact t2) (wp_ite (fun q2 => ?_) fun _ => wp_pure no)) fun _ => wp_pure no)) fun _ => wp_pure no
  have q1 := (tagW_kind gu).2.2.1.mp q1; have q2 := (tagW_kind gv).2.2.1.mp q2
  obtain ⟨hd, as, rfl⟩ : ∃ hd as, ru = .app hd as := by cases ru <;> first | exact ⟨_, _, rfl⟩ | exact absurd q1 (by simp [VRec.kind])
  obtain ⟨hd', as', rfl⟩ : ∃ hd as, rv = .app hd as := by cases rv <;> first | exact ⟨_, _, rfl⟩ | exact absurd q2 (by simp [VRec.kind])
  obtain ⟨l1, ⟨w1, a1, a2⟩, -⟩ := h.vspine hu.1 hru
  obtain ⟨l2, ⟨w2, a3, a4⟩, -⟩ := h.vspine hv.1 hrv
  refine wp_ev (a := w1) (by exact a1) (wp_ev (a := w2) (by exact a3) (wp_ite (fun _ => ?_) fun _ => wp_pure no))
  refine wp_ev (by exact EPre.fuelRd hV (a := 68719479328) (by decide) (by decide) s.mem) ?_
  generalize s.mem 68719479328 = f
  refine wp_popS (wp_seqI (fun vs s' => vs = [f, ub, ua, x2, x3, x4, x5, I.V u, I.V v] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I fs) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, hN, .refl h⟩) ?_)
  · obtain ⟨k1, k2⟩ := (EStep.refl h).fuel hV (a := 68719479328) (by decide) (by decide) 512
    exact wp_upd (m := upd1 s.mem 68719479328 512) (by exact k1) (wp_pure ⟨rfl, hN, k2⟩)
  rintro _ s1 ⟨rfl, c1, st1⟩
  refine H.app.call c1 st1.pre hu hv rfl rfl fun s2 r fs2 I2 ty2 c2 st2 r2 => ?_
  have st2 := st1.trans st2
  obtain ⟨k1, k2⟩ := st2.fuel hV (a := 68719479328) (by decide) (by decide) f
  refine wp_upd (m := upd1 s2.mem 68719479328 f) (by exact k1) ?_
  have r2 := H.at_ _ _ _ _ _ r2
  cases r with
  | false => exact wp_ite (fun _ => wp_pure ⟨fs2, I2, ty2, by rw [st2.ext.V u hu.2, st2.ext.V v hv.2]; rfl, c2, k2, runs_try r2⟩) fun q => absurd rfl q
  | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (hQ _ fs2 I2 ty2 c2 k2 r2)

set_option maxHeartbeats 2000000 in
theorem pjPick_wp (hT : CtIn hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {fs0 : State} (hle : fs0.ct = fs.ct) {u v : Nat} {ua ub : W} (ha : UnfW fs0 u ua) (hb : UnfW fs0 v ub) (hne : ¬ (ua ||| ub) = 0) {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ ga gb, (ga ≠ 0 → ua ≠ 0) → (gb ≠ 0 → ub ≠ 0) → ¬ (ga = 0 ∧ gb = 0) → Q (.norm (gb :: ga :: ub :: ua :: R)) s) : wp (pjPick C (ub :: ua :: R)) Q X s := by
  have hne : ¬ (ua = 0 ∧ ub = 0) := fun ⟨e1, e2⟩ => hne (by rw [e1, e2]; decide)
  have g0 : ∀ x : W, (if x ≠ 0 then (1 : W) else 0) ≠ 0 ↔ x ≠ 0 := fun x => by by_cases e : x = 0 <;> simp [e]
  unfold pjPick
  refine wp_ite (fun q => wp_pure (hQ _ _ (g0 ua).mp (g0 ub).mp ?_)) fun q => ?_
  · rintro ⟨e1, e2⟩
    exact hne ⟨Decidable.not_not.mp fun e => (g0 ua).mpr e e1, Decidable.not_not.mp fun e => (g0 ub).mpr e e2⟩
  have q : ua ≠ 0 ∧ ub ≠ 0 := Decidable.not_not.mp fun e => q (and2_zero.mpr e)
  obtain ⟨ca, -, rfl, a1, a2, a3⟩ := ha.resolve_left fun e => q.1 e.2
  obtain ⟨cb, -, rfl, b1, b2, b3⟩ := hb.resolve_left fun e => q.2 e.2
  rw [hle] at a3 b3
  obtain ⟨wa, w1, qa⟩ := hT _ _ _ _ _ h.tab ca a2
  obtain ⟨wb, w2, qb⟩ := hT _ _ _ _ _ h.tab cb b2
  obtain ⟨p1, -⟩ := qa.dfn a3
  obtain ⟨p2, -⟩ := qb.dfn b3
  refine wp_ev (a := wa) (by exact w1) (wp_ev (a := rkW (fs.ct ca).rank) (by exact p1) (wp_ev (a := wb) (by exact w2) (wp_ev (a := rkW (fs.ct cb).rank) (by exact p2) (wp_popS (wp_seqS (wp_ite (fun q1 => wp_pure ?_) fun q1 => wp_pure ?_))))))
  · refine wp_ite (fun q2 => ?_) fun q2 => wp_pure (hQ 0 _ (fun e => absurd rfl e) (g0 _).mp fun e => (g0 _).mpr q.2 e.2)
    have q1 := BitVec.lt_def.mp q1; have q2 := BitVec.lt_def.mp q2
    exact absurd q1 (Nat.lt_asymm q2)
  · exact wp_ite (fun _ => wp_pure (hQ _ 0 (g0 _).mp (fun e => absurd rfl e) fun e => (g0 _).mpr q.1 e.1)) fun _ => wp_pure (hQ _ _ (g0 _).mp (g0 _).mp fun e => (g0 _).mpr q.1 e.1)

set_option maxHeartbeats 2000000 in
theorem pjUnf_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) {ga gb x2 x3 x4 x5 x6 x7 : W}
    (nu : ga ≠ 0 → unfHead2 fs u ≠ none) (nv : gb ≠ 0 → unfHead2 fs v ≠ none) (hg : ¬ (ga = 0 ∧ gb = 0)) {Q : SR → St σ → Prop}
    (hQ : ∀ s' c a2 b2 fs1 fs2 I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs2 → VOK fs2 a2 → VOK fs2 b2 → Runs (fun k => if c = 1 then pure u else M.Um k u) fs a2 fs1 → Runs (fun k => if c = 0 then pure v else M.Um k v) fs1 b2 fs2 →
      Q (.norm [gb, ga, x2, x3, x4, x5, x6, x7, I'.V a2, I'.V b2]) s') : wp (pjUnf C [gb, ga, x2, x3, x4, x5, x6, x7, I.V u, I.V v]) Q X s := by
  unfold pjUnf
  refine wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => H.unfC hN h hu (nu q) rfl fun s1 a2 fs1 I1 ty1 c1 st1 v1 r1 => wp_pure ?_)
  · refine wp_ite (fun q' => absurd ⟨q, q'⟩ hg) fun q' => H.unfC hN h hv (nv q') rfl fun s1 b2 fs1 I1 ty1 c1 st1 v1 r1 => wp_pure ?_
    have := hQ s1 1 u b2 fs fs1 I1 ty1 c1 st1 (vokUp st1.le hu) v1 (.pure _ _) r1
    rw [st1.ext.V u hu.2] at this; exact this
  · refine wp_ite (fun q' => wp_pure ?_) fun q' => H.unfC c1 st1.pre (vokUp st1.le hv) (by rw [unfHead2_le h.wf st1.le hv]; exact nv q') (st1.ext.V v hv.2).symm fun s2 b2 fs2 I2 ty2 c2 st2 v2 r2 => wp_pure ?_
    · have := hQ s1 0 a2 v fs1 fs1 I1 ty1 c1 st1 v1 (vokUp st1.le hv) r1 (.pure _ _)
      rw [st1.ext.V v hv.2] at this; exact this
    · have := hQ s2 2 a2 b2 fs1 fs2 I2 ty2 c2 (st1.trans st2) (vokUp st2.le v1) v2 r1 r2
      rw [st2.ext.V a2 v1.2] at this; exact this

set_option maxHeartbeats 2000000 in
/-- **A round.** -/
theorem pjBody_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {sn i a₀ b₀ u v : Nat} (hu : VOK fs u) (hv : VOK fs v) {x0 x1 x2 x3 : W} {Q : SR → St σ → Prop}
    (h1 : ∀ s' fs' I' ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → (∃ n, Runs (Pl M sn i a₀ b₀ n u v) fs true fs') → Q (.retv 1) s')
    (h2 : ∀ s' u' v' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → VOK fs' u' → VOK fs' v' → (∀ n r fs2, Runs (Pl M sn i a₀ b₀ n u' v') fs' r fs2 → ∃ n, Runs (Pl M sn i a₀ b₀ n u v) fs r fs2) → Q (.norm [x0, x1, x2, x3, I'.V u', I'.V v']) s')
    (h3 : ∀ s' u' v' fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → VOK fs' u' → VOK fs' v' → (∀ r fs2, Runs (pjE M sn i a₀ b₀ u' v') fs' r fs2 → ∃ n, Runs (Pl M sn i a₀ b₀ n u v) fs r fs2) → Q (.brk [x0, x1, x2, x3, I'.V u', I'.V v']) s') :
    wp (pjBody C [x0, x1, x2, x3, I.V u, I.V v]) Q X s := by
  unfold pjBody
  refine wp_seqS (H.wc.call hN h hu rfl fun s1 a1 fs1 I1 ty1 c1 st1 v1 r1 => wp_pure (wp_seqS (H.wc.call c1 st1.pre (vokUp st1.le hv) (st1.ext.V v hv.2).symm fun s2 b1 fs2 I2 ty2 c2 st2' v2 r2 => wp_pure ?_)))
  have st2 := st1.trans st2'
  have v1' := v1
  have v1 := vokUp st2'.le v1
  rw [show ([x0, x1, x2, x3, I.V u, I.V v].set 4 (I1.V a1)).set 5 (I2.V b1) = [x0, x1, x2, x3, I2.V a1, I2.V b1] by rw [st2'.ext.V a1 (v1'.2)]; rfl]
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain rfl := st2.pre.V_inj v1 v2 q
    exact wp_pure (h1 s2 fs2 I2 ty2 st2 ⟨0, runs_pl_eq r1 r2⟩)
  have hne : a1 ≠ b1 := fun e => q (by rw [e]; rfl)
  refine wp_call ((unfoldable_wp (s := s2.dec) H.ct H.more st2.pre.dec v1).imp ?_ fun _ _ _ x => wp_throw x)
  rintro ua _ ⟨rfl, ha⟩
  refine wp_popS (wp_call ((unfoldable_wp (s := s2.dec.dec) H.ct H.more st2.pre.dec.dec v2).imp ?_ fun _ _ _ x => wp_throw x))
  rintro ub _ ⟨rfl, hb⟩
  have c3 : s2.dec.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) c2)
  have st3 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty2 s2.dec.dec I2 fs2 := st2.at rfl rfl
  refine wp_popS (wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_))
  · exact h3 _ a1 b1 fs2 I2 ty2 c3 st3 v1 v2 fun r fs3 hr => ⟨0, runs_pl_end r1 r2 hne hr⟩
  refine wp_seqI _ (pjApp_wp H c3 st3.pre v1 v2 (Q := popQ List.tail (popQ List.tail Q)) fun s4 fs4 I4 ty4 c4 st4 r4 => h1 s4 fs4 I4 ty4 (st3.trans st4) ⟨1, runs_pl_more r1 r2 hne (runs_pn_yes r4)⟩) ?_
  rintro _ s4 ⟨fs4, I4, ty4, rfl, c4, st4, r4⟩
  refine wp_popS (wp_seqS (pjPick_wp H.ct st4.pre st4.le.ct.symm ha hb q fun ga gb ea eb eg => pjUnf_wp H c4 st4.pre (vokUp st4.le v1) (vokUp st4.le v2) (fun e => by rw [unfHead2_le st3.pre.wf st4.le v1]; exact ha.pos (ea e))
    (fun e => by rw [unfHead2_le st3.pre.wf st4.le v2]; exact hb.pos (eb e)) eg fun s5 c a2 b2 fs5 fs6 I6 ty6 c6 st6 w1 w2 r5 r6 => ?_))
  exact h2 s5 a2 b2 fs6 I6 ty6 c6 (st3.trans (st4.trans st6)) w1 w2 fun n r fs7 hr => ⟨n + 1, runs_pl_more r1 r2 hne (runs_pn_go c r4 r5 r6 hr)⟩

set_option maxHeartbeats 2000000 in
/-- **The two fields.** -/
theorem pjEnd_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {sn i a₀ b₀ u v : Nat} (hs : sn < 2 ^ 27) (hi : i < 2 ^ 32) (h0 : VOK fs a₀) (h0' : VOK fs b₀) (hu : VOK fs u) (hv : VOK fs v)
    {Q : SR → St σ → Prop} (hQ : ∀ s' r fs' I' ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (pjE M sn i a₀ b₀ u v) fs r fs' → Q (.retv (bw r)) s') :
    wp (pjEnd C [I.V b₀, I.V a₀, nw sn, nw i, I.V u, I.V v]) Q X s := by
  unfold pjEnd
  have last : ∀ {s1 : St σ} {fs1 : State} {I1 : IdMap} {ty1 : Gh} {y : W}, s1.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 →
      (∀ r fs2, Runs (fun k => M.Cv k a₀ b₀ none) fs1 r fs2 → Runs (pjE M sn i a₀ b₀ u v) fs r fs2) →
      wp ((Fd C Nm.prog nCv [[y, I.V b₀, I.V a₀, nw sn, nw i, I.V u, I.V v].getD 2 0, [y, I.V b₀, I.V a₀, nw sn, nw i, I.V u, I.V v].getD 1 0, 0]).call (fun w => PM.pure (SR.retv w)) PM.throw) (popQ List.tail Q) X s1 := fun c1 st1 g =>
    H.cv.call (A := none) c1 st1.pre (vokUp st1.le h0) (vokUp st1.le h0') noTy (st1.ext.V a₀ h0.2).symm (st1.ext.V b₀ h0'.2).symm rfl fun s2 r fs2 I2 ty2 c2 st2 r2 => wp_pure (hQ s2 r fs2 I2 ty2 (st1.trans st2) (g r fs2 r2))
  refine wp_callC (N := N) hN (fun _ => H.prj ty b s.dec I fs sn i u h.dec hu hs hi) ?_
  rintro _ s1 c1 ⟨o, fs1, I1, ty1, ⟨r1, v1, rfl⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  cases o with
  | none => exact wp_popS (wp_seqS (wp_ite (fun _ => wp_pure (last c1 st1 fun r fs2 hr => runs_pe_a r1 hr)) fun q => absurd rfl q))
  | some x =>
  have w1 := v1 x rfl
  refine wp_popS (wp_seqS (wp_ite (fun q => absurd q (st1.pre.V_ne w1)) fun _ => ?_))
  refine wp_callC (N := N) c1 (Q' := OptRes (lvlSvc hctx hD hX slot S) T nn ty1 b s1 I1 fs1 fun k => M.Pr k sn i v) (fun _ => ?_) ?_
  · show wp (Nm.l_reduce_proj_core C (nw sn) (nw i) (I.V v)) _ _ _
    rw [← st1.ext.V v hv.2]
    exact H.prj ty1 b s1.dec I1 fs1 sn i v st1.pre.dec (vokUp st1.le hv) hs hi
  rintro _ s2 c2 ⟨o, fs2, I2, ty2, ⟨r2, v2, rfl⟩, st2⟩
  have st2' : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
  have st2 := st1.trans st2'
  cases o with
  | none => exact wp_ite (fun _ => wp_pure (last c2 st2 fun r fs3 hr => runs_pe_some r1 r2 hr)) fun q => absurd rfl q
  | some y =>
    have w2 := v2 y rfl
    exact wp_ite (fun q => absurd q (st2.pre.V_ne w2)) fun _ => wp_popS (H.cv.call (A := none) c2 st2.pre (vokUp st2'.le w1) w2 noTy (st2'.ext.V x w1.2).symm rfl rfl fun s3 r fs3 I3 ty3 c3 st3 r3 =>
      wp_pure (hQ s3 r fs3 I3 ty3 (st2.trans st3) (runs_pe_some r1 r2 r3)))

set_option maxHeartbeats 2000000 in
/-- **`cv_proj`** is the model's `projRule2`. -/
theorem cv_proj_wp (H : LzCtx hctx hD hX slot S Lp Rl T cmp M nn N) :
    PjAt hctx hD hX slot S T (fun k sn i u v => projRule2 (M.Wc k) (M.Um k) (M.At k) (M.Pr k) (M.Cv k) sn i u v) nn (N + 1) := by
  intro ty b s I fs sn i u v hl h hs hi hu hv
  have hN := Nat.le_of_lt_succ hl
  have fin : ∀ {n : Nat} {r : Bool} {fs' : State}, Runs (Pl M sn i u v n u v) fs r fs' → Runs (fun k => projRule2 (M.Wc k) (M.Um k) (M.At k) (M.Pr k) (M.Cv k) sn i u v) fs r fs' := fun {n} _ _ hr =>
    runs_picked (f := fun k n => Pl M sn i u v n u v k) n hr
  unfold Fd; rw [Nm.F_cv_proj hctx]
  show wp (Nm.l_cv_proj C _ _ _ _) _ _ _
  rw [proj_text]
  refine wp_retS (wp_seqI (fun vs s' => ∃ u' v' fs' I' ty', vs = [I.V v, I.V u, nw sn, nw i, I'.V u', I'.V v'] ∧ s'.clock ≤ N ∧ VOK fs' u' ∧ VOK fs' v' ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      ∀ r fs2, Runs (pjE M sn i u v u' v') fs' r fs2 → ∃ n, Runs (Pl M sn i u v n u v) fs r fs2)
    (wp_while (fun vs s' => ∃ u' v' fs' I' ty', vs = [I.V v, I.V u, nw sn, nw i, I'.V u', I'.V v'] ∧ s'.clock ≤ N ∧ VOK fs' u' ∧ VOK fs' v' ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      ∀ n r fs2, Runs (Pl M sn i u v n u' v') fs' r fs2 → ∃ n, Runs (Pl M sn i u v n u v) fs r fs2) ?_ ⟨u, v, fs, I, ty, rfl, hN, hu, hv, .refl h, fun n _ _ q => ⟨n, q⟩⟩) ?_)
  · rintro _ s1 ⟨u1, v1, fs1, I1, ty1, rfl, c1, hu1, hv1, st1, g1⟩
    refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
    refine pjBody_wp (s := s1.dec) (sn := sn) (i := i) (a₀ := u) (b₀ := v) H (Nat.le_trans (Nat.sub_le _ _) c1) st1.pre.dec hu1 hv1 ?_ ?_ ?_
    · rintro s2 fs2 I2 ty2 st2 ⟨n, hr⟩
      have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      obtain ⟨n, hr⟩ := g1 _ _ _ hr
      exact ⟨true, fs2, I2, ty2, ⟨fin hr, rfl⟩, st1.trans st2⟩
    · intro s2 u2 v2 fs2 I2 ty2 c2 st2 hu2 hv2 g2
      have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      exact ⟨u2, v2, fs2, I2, ty2, rfl, c2, hu2, hv2, st1.trans st2, fun n r fs3 q => by obtain ⟨n, q⟩ := g2 n r fs3 q; exact g1 n r fs3 q⟩
    · intro s2 u2 v2 fs2 I2 ty2 c2 st2 hu2 hv2 g2
      have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      exact ⟨u2, v2, fs2, I2, ty2, rfl, c2, hu2, hv2, st1.trans st2, fun r fs3 q => by obtain ⟨n, q⟩ := g2 r fs3 q; exact g1 n r fs3 q⟩
  rintro _ s1 ⟨u1, v1, fs1, I1, ty1, rfl, c1, hu1, hv1, st1, g1⟩
  rw [← st1.ext.V u hu.2, ← st1.ext.V v hv.2]
  refine pjEnd_wp H c1 st1.pre hs hi (vokUp st1.le hu) (vokUp st1.le hv) hu1 hv1 fun s2 r fs2 I2 ty2 st2 hr => ?_
  obtain ⟨n, hr⟩ := g1 r fs2 hr
  exact ⟨r, fs2, I2, ty2, ⟨fin hr, rfl⟩, st1.trans st2⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cv_proj_wp
