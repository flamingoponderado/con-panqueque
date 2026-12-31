import ConPanqueque.Lift.Trial.ApplyOne

/-!
# Trial: the rule at a λ

**`lam_rule_wp`**: `lam_rule` is the model's `lamRule2`: both sides are applied to a fresh variable of the domain, and compared at the codomain.  Without a type it is `conv_u`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State K VOK VRec rowD vdOf piKids domM fresh2 piCod2 lamRule2 extRule2 ensurePi2 whnf2 applyAll2)

variable {σ : Type}

section
variable {ops : AtomOps} {Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool} {Wh : Nat × Nat → Nat → K Nat} {Ap : Nat × Nat → Nat → List Nat → K Nat} {u v t w : Nat} {fs fs1 fs2 fs3 fs4 fs5 fs6 fs' : State} {pd pb pf d x a1 b1 c : Nat}

theorem runs_ensPi2 (h : (rowD fs t).kind = 6 ∧ w = t ∧ fs1 = fs ∨ (rowD fs t).kind ≠ 6 ∧ Runs (fun k => Wh k t) fs w fs1 ∧ (rowD fs1 w).kind = 6) : Runs (fun k => ensurePi2 (Wh k) t) fs w fs1 := by
  unfold ensurePi2
  rcases h with ⟨q, rfl, rfl⟩ | ⟨q, h1, h2⟩
  · refine runs_rd ?_; simp only [ite_eq_left q]; exact Runs.pure _ _
  · refine runs_rd ?_; simp only [ite_eq_right q]
    refine h1.bind (runs_rd ?_); simp only [ite_eq_left h2]; exact Runs.pure _ _

theorem runs_ext {r : Bool} (h1 : Runs (fun k => ensurePi2 (Wh k) t) fs w fs1) (hk : piKids fs1 w = some (pd, pb, pf)) (h2 : Runs (fun k => K.lift (domM ops k.1 (.val w) pd pf)) fs1 d fs2)
    (h3 : fresh2 (max (max (vdOf fs1 u) (vdOf fs1 v)) (vdOf fs1 t)) d fs2 = .ok (x, fs3)) (h4 : Runs (fun k => Ap k u [x]) fs3 a1 fs4) (h5 : Runs (fun k => Ap k v [x]) fs4 b1 fs5)
    (h6 : Runs (fun k => piCod2 ops k.1 pb pf x) fs5 c fs6) (h7 : Runs (fun k => Cv k a1 b1 (some c)) fs6 r fs') : Runs (fun k => extRule2 ops k.1 (Cv k) (Wh k) (Ap k) u v t) fs r fs' := by
  unfold extRule2
  refine h1.bind (runs_rd ?_); simp only [hk]
  exact h2.bind (runs_lf h3 (runs_sn (h4.bind (h5.bind (h6.bind (runs_sn h7))))))
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {Sx : Nat → NM.L2.Steps} {Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool} {Cu : Nat × Nat → Nat → Nat → K Bool}

set_option maxHeartbeats 2000000 in
/-- **`lam_rule`** is the model's `lamRule2`. -/
theorem lam_rule_wp (hops : (lvlOps slot).OK) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    (hCv : TriAt hctx hD hX slot S T (nm [99, 118]) Cv nn N) (hCu : BinAt hctx hD hX slot S T (nm [99, 111, 110, 118, 95, 117]) Cu nn N)
    (hW : WhAt (lvlSvc hctx hD hX slot S) T Sx nn N) (hWn : WnAt (lvlSvc hctx hD hX slot S) T Sx nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {u v : Nat} {A : Option Nat} (hu : VOK fs u) (hv : VOK fs v) (hA : ∀ t, A = some t → VOK fs t) :
    wp (Fd C Nm.prog (nm [108, 97, 109, 95, 114, 117, 108, 101]) [I.V u, I.V v, tyA I A]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => lamRule2 (lvlOps slot) k.1 (Cv k) (Cu k) (whnf2 (lvlOps slot) (Sx k.1) k.2) (applyAll2 (lvlOps slot) (Sx k.1) k.2) u v A) fs r fs' ∧ x = bw r) s') X s := by
  unfold Fd; rw [Nm.F_lam_rule hctx]
  show wp (Nm.l_lam_rule C _ _ _) _ _ _
  dsimp only [Nm.l_lam_rule, Nm.s_lam_rule]
  cases A with
  | none =>
    refine wp_ite (fun _ => wp_retS (wp_callC (N := N) hN (fun hl => hCu ty b s.dec I fs u v hl h.dec hu hv) ?_)) fun q => absurd rfl q
    rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
    exact wp_pure ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
  | some t =>
  have ht := hA t rfl
  obtain ⟨rt, hrt⟩ := NM.L2.get_of_lt ht.2
  obtain ⟨t1, t2⟩ := h.vtag ht.1 hrt
  refine wp_ite (fun q => absurd q (h.V_ne ht)) fun _ => wp_ev (a := tagW rt) (by exact t1) (wp_retS (wp_seqM (fun vs s1 => ∃ w fs1 I1 ty1, vs = [I1.V w, I.V u, I.V v, I.V t] ∧ s1.clock ≤ N ∧ VOK fs1 w ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 ∧ ((rowD fs1 w).kind = 6 → Runs (fun k => ensurePi2 (whnf2 (lvlOps slot) (Sx k.1) k.2) t) fs w fs1)) ?_ ?_))
  · have ek : tagW rt = 9 ↔ (rowD fs t).kind = 6 := by rw [NM.L2.rowD_of hrt]; exact (tagW_sp t2).2
    refine wp_ite (fun q => ?_) fun q => ?_
    · show wp ((Fd C Nm.prog _ [I.V t]).call _ _) _ _ _
      rw [Fd_whnf hctx]
      refine wp_callC (N := N) hN (fun hl => hWn ty b s.dec I fs t hl h.dec ht) ?_
      rintro _ s1 c1 ⟨w, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
      exact wp_pure ⟨w, fs1, I1, ty1, rfl, c1, a2, st1, fun k => runs_ensPi2 (.inr ⟨fun c => q (ek.mpr c), a1, k⟩)⟩
    · exact wp_pure ⟨t, fs, I, ty, rfl, hN, ht, .refl h, fun k => runs_ensPi2 (.inl ⟨k, rfl, rfl⟩)⟩
  rintro _ s1 ⟨w, fs1, I1, ty1, rfl, c1, vw, st1, run1⟩
  obtain ⟨rw', hrw⟩ := NM.L2.get_of_lt vw.2
  obtain ⟨t3, t4⟩ := st1.pre.vtag vw.1 hrw
  refine wp_ev (a := tagW rw') (by exact t3) (wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun q => ?_)
  obtain ⟨pn, pf, rfl⟩ := tagW_pi t4 (Decidable.not_not.mp q)
  have run1 := run1 (by rw [NM.L2.rowD_of hrw]; rfl)
  obtain ⟨pd, pb, R1⟩ := st1.pre.piRd vw hrw
  -- the domain
  refine wp_callC (N := N) c1 (fun _ => pi_dom_wp (s := s1.dec) hctx hops hV hE st1.pre.dec vw hrw ⟨R1.kids, R1.tag, R1.wf, R1.wd, R1.dlt, R1.blt, R1.fr⟩) ?_
  rintro _ s2 c2 ⟨d, fs2, I2, ty2, ⟨a1, a2, rfl⟩, st2'⟩
  have st2' : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2'
  have st2 := st1.trans st2'
  -- the level
  have dep : ∀ {z : Nat}, VOK fs z → ld32 C s2.mem (I.V z <<< (5 : Nat) + 12) = some (nw (vdOf fs1 z)) ∧ vdOf fs1 z < fs2.vals.size := by
    intro z hz
    have := st2.pre.vdep (vokUp st2.le hz)
    rwa [st2.ext.V z hz.2, vdOf_le st1.pre.wf st2'.le (vokUp st1.le hz).2] at this
  obtain ⟨e1, l1⟩ := dep hu; obtain ⟨e2, l2⟩ := dep hv; obtain ⟨e3, l3⟩ := dep ht
  have hnv := st2.pre.nvals28
  obtain ⟨mx1, mx2⟩ := max_nw (a := vdOf fs1 u) (b := vdOf fs1 v) (by omega) (by omega)
  obtain ⟨mx3, mx4⟩ := max_nw (a := max (vdOf fs1 u) (vdOf fs1 v)) (b := vdOf fs1 t) (by omega) (by omega)
  refine wp_ev (a := nw (vdOf fs1 u)) (by exact e1) (wp_ev (a := nw (vdOf fs1 v)) (by exact e2) (wp_popS (wp_seqM (fun vs s' => s2 = s' ∧
    vs = [nw (max (vdOf fs1 u) (vdOf fs1 v)), I2.V d, I1.V w, I.V u, I.V v, I.V t]) ?_ ?_)))
  · refine wp_ite (fun q => wp_ev (a := nw (vdOf fs1 v)) (by exact e2) (wp_pure ⟨rfl, ?_⟩)) fun q => wp_pure ⟨rfl, ?_⟩
    · rw [mx1 q]
    · rw [mx2 q]
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_ev (a := nw (vdOf fs1 t)) (by exact e3) (wp_seqM (fun vs s' => s2 = s' ∧ vs = [nw (max (max (vdOf fs1 u) (vdOf fs1 v)) (vdOf fs1 t)), I2.V d, I1.V w, I.V u, I.V v, I.V t]) ?_ ?_)
  · refine wp_ite (fun q => wp_ev (a := nw (vdOf fs1 t)) (by exact e3) (wp_pure ⟨rfl, ?_⟩)) fun q => wp_pure ⟨rfl, ?_⟩
    · rw [mx3 q]; rfl
    · rw [mx4 q]
  rintro _ _ ⟨rfl, rfl⟩
  -- the variable
  refine wp_callC (N := N) c2 (fun _ => fresh_wp (s := s2.dec) st2.pre.dec hV (l := max (max (vdOf fs1 u) (vdOf fs1 v)) (vdOf fs1 t)) (d := d) (by omega) a2) ?_
  rintro _ s3 c3 ⟨x, fs3, I3, ty3, ⟨a3, a4, rfl⟩, st3'⟩
  have st3' : EStep (lvlSvc hctx hD hX slot S) T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3'
  have st3 := st2.trans st3'
  -- the sides
  refine wp_popS ?_
  show wp ((Fd C Nm.prog _ [I.V u, I3.V x]).call _ _) _ _ _
  rw [← st3.ext.V u hu.2]
  refine wp_callC (N := N) c3 (fun _ => apply_wp (s := s3.dec) hctx hops hV hE hW (Nat.le_trans (Nat.sub_le _ _) c3) st3.pre.dec (vokUp st3.le hu) a4) ?_
  rintro _ s4 c4 ⟨a', fs4, I4, ty4, ⟨a5, a6, rfl⟩, st4'⟩
  have st4' : EStep (lvlSvc hctx hD hX slot S) T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := st4'
  have st4 := st3.trans st4'
  refine wp_popS ?_
  show wp ((Fd C Nm.prog _ [I.V v, I3.V x]).call _ _) _ _ _
  rw [← st4.ext.V v hv.2, ← st4'.ext.V x a4.2]
  refine wp_callC (N := N) c4 (fun _ => apply_wp (s := s4.dec) hctx hops hV hE hW (Nat.le_trans (Nat.sub_le _ _) c4) st4.pre.dec (vokUp st4.le hv) (vokUp st4'.le a4)) ?_
  rintro _ s5 c5 ⟨b', fs5, I5, ty5, ⟨a7, a8, rfl⟩, st5'⟩
  have st5' : EStep (lvlSvc hctx hD hX slot S) T nn ty4 b s4.mem s4.ffi I4 fs4 ty5 s5 I5 fs5 := st5'
  have st5 := st4.trans st5'
  have st35 := st3'.trans (st4'.trans st5')
  have st45 := st4'.trans st5'
  -- the codomain
  have hw5 := vokUp st35.le (vokUp st2'.le vw)
  have hr5 := (st2'.trans st35).le.vals _ _ hrw
  have R5 : PiRd C s5.dec I5 nn fs5 w pd pb pf := by
    obtain ⟨p', q', R⟩ := st5.pre.piRd hw5 hr5
    have := (NM.L2.piKids_le (st2'.trans st35).le R1.kids).symm.trans R.kids
    cases this; exact ⟨R.kids, R.tag, R.wf, R.wd, R.dlt, R.blt, R.fr⟩
  refine wp_popS ?_
  show wp ((Fd C Nm.prog _ [I1.V w, I4.V x]).call _ _) _ _ _
  rw [← (st2'.trans st35).ext.V w vw.2, ← st5'.ext.V x (vokUp st4'.le a4).2]
  refine wp_callC (N := N) c5 (fun _ => pi_cod_wp (s := s5.dec) hctx hops hV hE st5.pre.dec (vokUp st45.le a4) R5) ?_
  rintro _ s6 c6 ⟨c, fs6, I6, ty6, ⟨a9, b1, rfl⟩, st6'⟩
  have st6' : EStep (lvlSvc hctx hD hX slot S) T nn ty5 b s5.mem s5.ffi I5 fs5 ty6 s6 I6 fs6 := st6'
  have st6 := st5.trans st6'
  refine wp_popS ?_
  show wp ((Fd C Nm.prog _ [I4.V a', I5.V b', I6.V c]).call _ _) _ _ _
  rw [← (st5'.trans st6').ext.V a' a6.2, ← st6'.ext.V b' a8.2]
  refine wp_callC (N := N) c6 (fun hl => hCv ty6 b s6.dec I6 fs6 a' b' (some c) hl st6.pre.dec (vokUp (st5'.trans st6').le a6) (vokUp st6'.le a8) (someTy b1)) ?_
  rintro _ s7 c7 ⟨r, fs7, I7, ty7, ⟨b3, rfl⟩, st7⟩
  exact wp_pure ⟨r, fs7, I7, ty7, ⟨runs_ext run1 R1.kids a1 a3 a5 a7 a9 b3, rfl⟩, st6.trans st7⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lam_rule_wp
