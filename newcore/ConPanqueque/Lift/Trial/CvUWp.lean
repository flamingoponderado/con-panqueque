import ConPanqueque.Lift.Trial.CvU

/-! # Trial: `conv_u` is the model's `convUStep2` -/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State K VOK VRec T2 Pend2 rowD vdOf fvdOf nodeRow frMake fresh2 tyQ lamsRule2 convUStep2 dropP2 andThen2 idChk2)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {c : Lsp} {InP : Nat × Nat → Nat → K (T2 × Pend2)}
  {Cv0 : Nat × Nat → Nat → Nat → K Bool} {In : Nat × Nat → Nat → Nat → K T2} {Ck : Nat × Nat → T2 → Nat → K Bool} {Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool} {Cu : Nat × Nat → Nat → Nat → K Bool}

set_option maxHeartbeats 4000000 in
/-- **`conv_u`** is the model's `convUStep2`. -/
theorem conv_u_wp (H : ChkCtx hctx hD hX slot S T nn Cv0 In Ck N) (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hIn : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N)
    (hCv : TriAt hctx hD hX slot S (T.withLsp c) (nm [99, 118]) Cv nn N) (hCu : BinAt hctx hD hX slot S (T.withLsp c) (nm [99, 111, 110, 118, 95, 117]) Cu nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [99, 111, 110, 118, 95, 117]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => convUStep2 (lvlOps slot) k.1 (Cv k) (Cu k) (InP k) (Ck k) u v) fs r fs' ∧ x = bw r) s') X s := by
  have hops := H.ops; have hV := H.env; have hE := H.ev
  unfold Fd; rw [Nm.F_conv_u hctx]
  show wp (Nm.l_conv_u C _ _) _ _ _
  dsimp only [Nm.l_conv_u, Nm.s_conv_u]
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain rfl := h.V_inj hu hv q
    exact wp_pure ⟨true, fs, I, ty, ⟨(Runs.pure true fs).eq fun k => by unfold convUStep2; rw [ite_eq_left rfl], rfl⟩, .refl h⟩
  have hne : u ≠ v := fun e => q (by rw [e])
  -- the two types
  refine wp_retS (wp_seqM (fun vs s1 => ∃ Ta fs1 I1 ty1, vs = [0, tyW I1 Ta, I.V u, I.V v] ∧ s1.clock ≤ N ∧ Runs (fun k => dropP2 (InP k) u) fs Ta fs1 ∧ TyR I1 fs1 Ta ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1) ?_ ?_)
  · refine wp_callC (N := N) hN (fun _ => infer_full_wp (s := s.dec) hG hIn (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hu) ?_
    rintro _ s1 c1 ⟨Ta, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
    exact wp_pure ⟨Ta, fs1, I1, ty1, rfl, c1, a1, a2, st1⟩
  rintro _ s1 ⟨Ta, fs1, I1, ty1, rfl, c1, a1, a2, st1⟩
  refine wp_seqM (fun vs s2 => ∃ Tb fs2 I2 ty2, vs = [tyW I2 Tb, tyW I2 Ta, I.V u, I.V v] ∧ s2.clock ≤ N ∧ Runs (fun k => dropP2 (InP k) v) fs1 Tb fs2 ∧ TyR I2 fs2 Tb ∧ TyR I2 fs2 Ta ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2) ?_ ?_
  · show wp ((Fd C Nm.prog _ [I.V v]).call _ _) _ _ _
    rw [← st1.ext.V v hv.2]
    refine wp_callC (N := N) c1 (fun _ => infer_full_wp (s := s1.dec) hG hIn (Nat.le_trans (Nat.sub_le _ _) c1) st1.pre.dec (vokUp st1.le hv)) ?_
    rintro _ s2 c2 ⟨Tb, fs2, I2, ty2, ⟨a3, a4, rfl⟩, st2⟩
    have st2 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
    obtain ⟨e1, e2⟩ := a2.step st2
    rw [← e2, st1.ext.V v hv.2]
    exact wp_pure ⟨Tb, fs2, I2, ty2, rfl, c2, a3, a4, e1, st1.trans st2⟩
  rintro _ s2 ⟨Tb, fs2, I2, ty2, rfl, c2, a3, a4, a5, st2⟩
  have h2 := st2.pre
  have hu2 := vokUp st2.le hu; have hv2 := vokUp st2.le hv
  -- the sides at a type
  have side : ∀ {Q : SR → St σ → Prop} (_ : ∀ x s', ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
        (fun r fs' _ => Runs (fun k => convUStep2 (lvlOps slot) k.1 (Cv k) (Cu k) (InP k) (Ck k) u v) fs r fs' ∧ x = bw r) s' → Q (SR.retv x) s') (s3 : St σ) (fs3 : State) (I3 : IdMap) (ty3 : Gh) (t : Nat), s3.clock ≤ N → VOK fs2 t → EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 →
      (∀ {r : Bool} {fs' : State}, Runs (fun k => Cv k u v (some t)) fs3 r fs' → Runs (fun k => convUStep2 (lvlOps slot) k.1 (Cv k) (Cu k) (InP k) (Ck k) u v) fs r fs') →
      wp ((Fd C Nm.prog (nm [99, 118]) [I.V u, I.V v, I2.V t]).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s3 := by
    intro Q hQ s3 fs3 I3 ty3 t c3 ht st3 run
    have st := st2.trans st3
    rw [← st.ext.V u hu.2, ← st.ext.V v hv.2, ← st3.ext.V t ht.2]
    refine wp_callC (N := N) c3 (fun hl => hCv ty3 b s3.dec I3 fs3 u v (some t) hl st3.pre.dec (vokUp st.le hu) (vokUp st.le hv) (someTy (vokUp st3.le ht))) ?_
    rintro _ s4 c4 ⟨r, fs4, I4, ty4, ⟨a6, rfl⟩, st4⟩
    exact wp_pure (hQ _ _ ⟨r, fs4, I4, ty4, ⟨run a6, rfl⟩, st.trans st4⟩)
  obtain ⟨dv, -⟩ := h2.vdep hv2
  obtain ⟨du, -⟩ := h2.vdep hu2
  rw [st2.ext.V v hv.2] at dv; rw [st2.ext.V u hu.2] at du
  cases Ta with
  | val t =>
    have ht : VOK fs2 t := a5
    obtain ⟨tg, g1, g2⟩ := h2.tagLt ht
    refine wp_ev (a := tg) (by exact g1) (wp_seqS (wp_ite (fun _ => ?_) fun q => absurd g2 q))
    refine wp_seqS (wp_ite (fun q => ?_) fun q => ?_)
    · refine wp_ev (a := nw (vdOf fs2 v)) (by exact dv) (wp_callC (N := N) c2 (fun _ => check_ty_wp (s := s2.dec) H (Nat.le_trans (Nat.sub_le _ _) c2) h2.dec a4 ht) ?_)
      rintro _ s3 c3 ⟨r, fs3, I3, ty3, ⟨a6, rfl⟩, st3⟩
      have st3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
      have a6 : Runs (fun k => idChk2 (Ck k) Tb t) fs2 r fs3 := by
        cases Tb with
        | val tb => have e : tb ≠ t := fun e => q (by subst e; rfl); exact a6.eq fun k => by unfold idChk2; simp only [ite_eq_right e]
        | lamTy n f => exact a6
      cases r with
      | false => exact wp_ite (fun _ => wp_pure ⟨false, fs3, I3, ty3, ⟨runs_cu_val hne a1 a3 (runs_and_f a6), rfl⟩, st2.trans st3⟩) fun q => absurd rfl q
      | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure (side (fun _ _ q => q) s3 fs3 I3 ty3 t c3 ht st3 fun a7 => runs_cu_val hne a1 a3 (runs_and_t a6 a7))
    · have q := Decidable.not_not.mp q
      refine wp_pure (side (fun _ _ q => q) s2 fs2 I2 ty2 t c2 ht (.refl h2) fun a7 => runs_cu_val hne a1 a3 (runs_and_t (fs1 := fs2) ?_ a7))
      cases Tb with
      | val tb =>
        obtain rfl : t = tb := h2.V_inj ht a4 q
        exact (Runs.pure true fs2).eq fun k => by unfold idChk2; simp only [ite_eq_left]
      | lamTy n f => exact absurd q.symm (h2.TneV a4.1 ht)
  | lamTy n1 f1 =>
  obtain ⟨t1, d1, b1, hn1⟩ := a5
  have R1 := h2.lmRd t1 hn1
  refine wp_ev (a := 10) (by exact R1.tag) (wp_seqS (wp_ite (fun q => absurd rfl q) fun _ => wp_pure ?_))
  cases Tb with
  | val t =>
    have ht : VOK fs2 t := a4
    obtain ⟨tg, g1, g2⟩ := h2.tagLt ht
    refine wp_ev (a := tg) (by exact g1) (wp_seqS (wp_ite (fun _ => ?_) fun q => absurd g2 q))
    refine wp_ev (a := nw (vdOf fs2 u)) (by exact du) (wp_callC (N := N) c2 (fun hl => H.cl c ty2 b s2.dec I2 fs2 _ n1 f1 t hl h2.dec ⟨t1, d1, b1, hn1⟩ ht) ?_)
    rintro _ s3 c3 ⟨r, fs3, I3, ty3, ⟨a6, rfl⟩, st3⟩
    have st3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
    cases r with
    | false => exact wp_ite (fun _ => wp_pure ⟨false, fs3, I3, ty3, ⟨runs_cu_lamval hne a1 a3 hn1 (runs_and_f a6), rfl⟩, st2.trans st3⟩) fun q => absurd rfl q
    | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_popS (side (fun _ _ q => q) s3 fs3 I3 ty3 t c3 ht st3 fun a7 => runs_cu_lamval hne a1 a3 hn1 (runs_and_t a6 a7))
  | lamTy n2 f2 =>
  obtain ⟨t2, d2, b2, hn2⟩ := a4
  have R2 := h2.lmRd t2 hn2
  refine wp_ev (a := 10) (by exact R2.tag) (wp_seqS (wp_ite (fun q => absurd rfl q) fun _ => wp_pure ?_))
  have fin : ∀ {r : Bool} {fs' : State}, Runs (fun k => lamsRule2 (lvlOps slot) k.1 (Cv k) (Cu k) d1 b1 f1 d2 b2 f2) fs2 r fs' → Runs (fun k => convUStep2 (lvlOps slot) k.1 (Cv k) (Cu k) (InP k) (Ck k) u v) fs r fs' :=
    fun q => runs_cu_lam hne a1 a3 hn1 hn2 q
  -- the domains
  obtain ⟨x1, x2, x3, -, -, -, x7, x8, fr1, x9⟩ := EStep.lm h2 (.refl h2) t1 hn1
  obtain ⟨y1, -, -, -, -, -, y7, y8, -⟩ := EStep.lm h2 (.refl h2) t2 hn2
  refine wp_ev (a := I2.N n1) (by exact x1) (wp_ev (a := I2.N n2) (by exact y1) (wp_ev (a := I2.N d1) (by exact x3) (wp_ev (a := I2.F f1) (by exact x2) (wp_popS ?_))))
  rw [Fd_eval hctx]
  refine wp_callC (N := N) c2 (fun _ => eval_eng (s := s2.dec) hops hV hE h2.dec x7 x9) ?_
  rintro _ s3 c3 ⟨da, fs3, I3, ty3, ⟨⟨a6, a7⟩, rfl⟩, st3⟩
  have st3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
  obtain ⟨-, y2, y3, -, -, -, -, -, fr2, y9⟩ := EStep.lm h2 st3 t2 hn2
  refine wp_ev (a := I3.N d2) (by exact y3) (wp_ev (a := I3.F f2) (by exact y2) (wp_popS ?_))
  rw [Fd_eval hctx]
  refine wp_callC (N := N) c3 (fun _ => eval_eng (s := s3.dec) hops hV hE st3.pre.dec y7 y9) ?_
  rintro _ s4 c4 ⟨db, fs4, I4, ty4, ⟨⟨a8, a9⟩, rfl⟩, st4'⟩
  have st4' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := st4'
  have st4 := st3.trans st4'
  refine wp_popS (wp_seqI (fun vs s5 => ∃ fs5 I5 ty5, vs = [I4.V db, I3.V da, I2.N n2, I2.N n1, I2.T n2 f2, I2.T n1 f1, I.V u, I.V v] ∧ s5.clock ≤ N ∧ Runs (fun k => Cv k da db none) fs4 true fs5 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty4 b s4.mem s4.ffi I4 fs4 ty5 s5 I5 fs5) ?_ ?_)
  · refine wp_callC (N := N) c4 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty4 b s4.mem s4.ffi I4 fs4 (fun r fs' _ => Runs (fun k => Cv k da db none) fs4 r fs' ∧ x = bw r) s')
      (fun hl => by rw [← st4'.ext.V da a7.2]; exact hCv ty4 b s4.dec I4 fs4 da db none hl st4.pre.dec (vokUp st4'.le a7) a9 noTy) ?_
    rintro _ s5 c5 ⟨r, fs5, I5, ty5, ⟨b3, rfl⟩, st5⟩
    cases r with
    | false => exact wp_ite (fun _ => wp_pure ⟨false, fs5, I5, ty5, ⟨fin (runs_lams_f a6 a8 b3), rfl⟩, st2.trans (st4.trans st5)⟩) fun q => absurd rfl q
    | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨fs5, I5, ty5, rfl, c5, b3, st5⟩
  rintro _ s5 ⟨fs5, I5, ty5, rfl, c5, a10, st5'⟩
  have st5 := st4.trans st5'
  -- the variable
  obtain ⟨-, -, -, -, x5, x6, -⟩ := EStep.lm h2 st5 t1 hn1
  obtain ⟨-, -, -, -, y5, y6, -⟩ := EStep.lm h2 st5 t2 hn2
  have hnv := st5.pre.nvals28
  obtain ⟨mx1, mx2⟩ := max_nw (a := fvdOf fs5 f1) (b := fvdOf fs5 f2) (by omega) (by omega)
  refine wp_ev (a := nw (fvdOf fs5 f1)) (by exact x5) (wp_ev (a := nw (fvdOf fs5 f2)) (by exact y5) (wp_popS (wp_seqM (fun vs s' => s5 = s' ∧
    vs = [nw (max (fvdOf fs5 f1) (fvdOf fs5 f2)), I4.V db, I3.V da, I2.N n2, I2.N n1, I2.T n2 f2, I2.T n1 f1, I.V u, I.V v]) ?_ ?_)))
  · refine wp_ite (fun q => wp_ev (a := nw (fvdOf fs5 f2)) (by exact y5) (wp_pure ⟨rfl, ?_⟩)) fun q => wp_pure ⟨rfl, ?_⟩
    · rw [mx1 q]
    · rw [mx2 q]
  rintro _ _ ⟨rfl, rfl⟩
  have hf := fresh_wp (s := s5.dec) st5.pre.dec hV (l := max (fvdOf fs5 f1) (fvdOf fs5 f2)) (d := db) (by omega) (vokUp st5'.le a9)
  rw [st5'.ext.V db a9.2] at hf
  refine wp_callC (N := N) c5 (fun _ => hf) ?_
  rintro _ s6 c6 ⟨x, fs6, I6, ty6, ⟨b3, b4, rfl⟩, st6'⟩
  have st6 := st5.trans (st6' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty5 b s5.mem s5.ffi I5 fs5 ty6 s6 I6 fs6)
  -- the frames
  obtain ⟨-, z2, -, z4, -, -, -, -, fr3, z9⟩ := EStep.lm h2 st6 t1 hn1
  refine wp_ev (a := I6.N b1) (by exact z4) (wp_ev (a := I6.F f1) (by exact z2) (wp_popS ?_))
  refine wp_callC (N := N) c6 (fun _ => fr_open_eng (s := s6.dec) hV st6.pre.dec z9 x8 b4) ?_
  rintro _ s7 c7 ⟨g1, fs7, I7, ty7, ⟨⟨b5, fg1, b6⟩, rfl⟩, st7'⟩
  have st7' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty6 b s6.mem s6.ffi I6 fs6 ty7 s7 I7 fs7 := st7'
  have st7 := st6.trans st7'
  obtain ⟨-, w2, -, w4, -, -, -, -, fr4, w9⟩ := EStep.lm h2 st7 t2 hn2
  refine wp_ev (a := I7.N b2) (by exact w4) (wp_ev (a := I7.F f2) (by exact w2) (wp_popS ?_))
  refine wp_callC (N := N) c7 (Q' := fun x' s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty7 b s7.mem s7.ffi I7 fs7 (fun g fs' I' => (frMake f2 b2 [x] fs7 = .ok (g, fs') ∧ ∃ fr, fs'.frames[g]? = some fr) ∧ x' = I'.F g) s')
    (fun _ => by show wp (Nm.l_fr_open C (I7.N b2) (I7.F f2) (I6.V x)) _ _ _; rw [← st7'.ext.V x b4.2]; exact fr_open_eng (s := s7.dec) hV st7.pre.dec w9 y8 (vokUp st7'.le b4)) ?_
  rintro _ s8 c8 ⟨g2, fs8, I8, ty8, ⟨⟨b7, fg2, b8⟩, rfl⟩, st8'⟩
  have st8' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty7 b s7.mem s7.ffi I7 fs7 ty8 s8 I8 fs8 := st8'
  have st8 := st7.trans st8'
  -- the bodies
  obtain ⟨-, -, -, v4, -⟩ := EStep.lm h2 st8 t1 hn1
  have fg1' := st8'.le.frames _ _ b6
  refine wp_ev (a := I8.N b1) (by exact v4) (wp_popS ?_)
  rw [Fd_eval hctx]
  refine wp_callC (N := N) c8 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty8 b s8.mem s8.ffi I8 fs8 (fun v fs' I' => (Evals (lvlOps slot) false b1 g1 fs8 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s')
    (fun _ => by show wp (Nm.l_eval C (I8.N b1) (I7.F g1)) _ _ _; rw [← st8'.ext.F g1 (Array.getElem?_eq_some_iff.mp b6).1]; exact eval_eng (s := s8.dec) hops hV hE st8.pre.dec x8 fg1') ?_
  rintro _ s9 c9 ⟨ca, fs9, I9, ty9, ⟨⟨b9, b10⟩, rfl⟩, st9'⟩
  have st9' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty8 b s8.mem s8.ffi I8 fs8 ty9 s9 I9 fs9 := st9'
  have st9 := st8.trans st9'
  obtain ⟨-, -, -, u4, -⟩ := EStep.lm h2 st9 t2 hn2
  have fg2' := st9'.le.frames _ _ b8
  refine wp_ev (a := I9.N b2) (by exact u4) (wp_popS ?_)
  rw [Fd_eval hctx]
  refine wp_callC (N := N) c9 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty9 b s9.mem s9.ffi I9 fs9 (fun v fs' I' => (Evals (lvlOps slot) false b2 g2 fs9 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s')
    (fun _ => by show wp (Nm.l_eval C (I9.N b2) (I8.F g2)) _ _ _; rw [← st9'.ext.F g2 (Array.getElem?_eq_some_iff.mp b8).1]; exact eval_eng (s := s9.dec) hops hV hE st9.pre.dec y8 fg2') ?_
  rintro _ s10 c10 ⟨cb, fs10, I10, ty10, ⟨⟨d3, d4⟩, rfl⟩, st10'⟩
  have st10' : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty9 b s9.mem s9.ffi I9 fs9 ty10 s10 I10 fs10 := st10'
  have st10 := st9.trans st10'
  refine wp_popS (wp_callC (N := N) c10 (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty10 b s10.mem s10.ffi I10 fs10 (fun r fs' _ => Runs (fun k => Cu k ca cb) fs10 r fs' ∧ x = bw r) s')
    (fun hl => by rw [← st10'.ext.V ca b10.2]; exact hCu ty10 b s10.dec I10 fs10 ca cb hl st10.pre.dec (vokUp st10'.le b10) d4) ?_)
  rintro _ s11 c11 ⟨r, fs11, I11, ty11, ⟨d5, rfl⟩, st11⟩
  exact wp_pure ⟨r, fs11, I11, ty11, ⟨fin (runs_lams a6 a8 a10 b3 b5 b7 b9 d3 d5), rfl⟩, st2.trans (st10.trans st11)⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.conv_u_wp
