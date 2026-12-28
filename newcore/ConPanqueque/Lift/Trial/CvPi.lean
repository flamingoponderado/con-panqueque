import ConPanqueque.Lift.Trial.CvShell

/-!
# Trial: the rule at two `∀`s

**`cv_pi_wp`**: `cv_pi` is the model's `convPi2`, over `cv` for fewer clock units.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State K VOK VRec rowD vdOf piKids domM fresh2 piCod2 convPi2)

variable {σ : Type}

theorem tyA_none (I : IdMap) : tyA I none = 0 := rfl
theorem tyA_some (I : IdMap) (t : Nat) : tyA I (some t) = I.V t := rfl
theorem noTy {fs : State} : ∀ t : Nat, (none : Option Nat) = some t → VOK fs t := fun _ q => nomatch q
theorem someTy {fs : State} {c : Nat} (h : VOK fs c) : ∀ t : Nat, some c = some t → VOK fs t := fun _ q => by cases q; exact h

/-- The larger of two depths, as the program takes it. -/
theorem max_nw {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (nw a < nw b → nw (max a b) = nw b) ∧ (¬ nw a < nw b → nw (max a b) = nw a) := by
  constructor <;> intro q <;> rw [BitVec.lt_def, nw_toNat ha, nw_toNat hb] at q
  · rw [Nat.max_eq_right (by omega)]
  · rw [Nat.max_eq_left (by omega)]

section
variable {ops : AtomOps} {Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool} {u v : Nat} {fs fs1 fs2 fs3 fs4 fs5 fs6 fs' : State} {d1 b1 f1 d2 b2 f2 da db x ca cb : Nat}

theorem runs_pi_ne (k1 : piKids fs u = some (d1, b1, f1)) (k2 : piKids fs v = some (d2, b2, f2)) (h1 : Runs (fun k => K.lift (domM ops k.1 (.val u) d1 f1)) fs da fs1)
    (h2 : Runs (fun k => K.lift (domM ops k.1 (.val v) d2 f2)) fs1 db fs2) (h3 : Runs (fun k => Cv k da db none) fs2 false fs') : Runs (fun k => convPi2 ops k.1 (Cv k) u v) fs false fs' := by
  unfold convPi2; refine runs_rd ?_; simp only [k1, k2]
  exact h1.bind (h2.bind (runs_sn (runs_sn (h3.bind (Runs.pure _ _)))))

theorem runs_pi {r : Bool} (k1 : piKids fs u = some (d1, b1, f1)) (k2 : piKids fs v = some (d2, b2, f2)) (h1 : Runs (fun k => K.lift (domM ops k.1 (.val u) d1 f1)) fs da fs1)
    (h2 : Runs (fun k => K.lift (domM ops k.1 (.val v) d2 f2)) fs1 db fs2) (h3 : Runs (fun k => Cv k da db none) fs2 true fs3) (h4 : fresh2 (max (vdOf fs u) (vdOf fs v)) db fs3 = .ok (x, fs4))
    (h5 : Runs (fun k => piCod2 ops k.1 b1 f1 x) fs4 ca fs5) (h6 : Runs (fun k => piCod2 ops k.1 b2 f2 x) fs5 cb fs6) (h7 : Runs (fun k => Cv k ca cb none) fs6 r fs') :
    Runs (fun k => convPi2 ops k.1 (Cv k) u v) fs r fs' := by
  unfold convPi2; refine runs_rd ?_; simp only [k1, k2]
  exact h1.bind (h2.bind (runs_sn (runs_sn (h3.bind (runs_lf h4 (h5.bind (h6.bind (runs_sn (runs_sn h7)))))))))
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool}

set_option maxHeartbeats 2000000 in
/-- **`cv_pi`** is the model's `convPi2`. -/
theorem cv_pi_wp (hops : (lvlOps slot).OK) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    (hCv : TriAt hctx hD hX slot S T (nm [99, 118]) Cv nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {u v n1 f1 n2 f2 : Nat} (hu : VOK fs u) (hv : VOK fs v) (hru : fs.vals[u]? = some (.pi n1 f1)) (hrv : fs.vals[v]? = some (.pi n2 f2)) :
    wp (Fd C Nm.prog (nm [99, 118, 95, 112, 105]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => convPi2 (lvlOps slot) k.1 (Cv k) u v) fs r fs' ∧ x = bw r) s') X s := by
  obtain ⟨d1, b1, R1⟩ := h.piRd hu hru
  obtain ⟨d2, b2, R2⟩ := h.piRd hv hrv
  unfold Fd; rw [Nm.F_cv_pi hctx]
  show wp (Nm.l_cv_pi C _ _) _ _ _
  dsimp only [Nm.l_cv_pi, Nm.s_cv_pi]
  -- the domains
  refine wp_retS (wp_callC (N := N) hN (fun _ => pi_dom_wp (s := s.dec) hctx hops hV hE h.dec hu hru ⟨R1.kids, R1.tag, R1.wf, R1.wd, R1.dlt, R1.blt, R1.fr⟩) ?_)
  rintro _ s1 c1 ⟨da, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  have hv1 := vokUp st1.le hv
  have hrv1 := st1.le.vals _ _ hrv
  have R2' : PiRd C s1 I1 nn fs1 v d2 b2 f2 := by
    obtain ⟨p, q, R⟩ := st1.pre.piRd hv1 hrv1
    have := (NM.L2.piKids_le st1.le R2.kids).symm.trans R.kids
    cases this; exact R
  refine wp_popS ?_
  rw [← st1.ext.V v hv.2]
  refine wp_callC (N := N) c1 (fun _ => pi_dom_wp (s := s1.dec) hctx hops hV hE st1.pre.dec hv1 hrv1 ⟨R2'.kids, R2'.tag, R2'.wf, R2'.wd, R2'.dlt, R2'.blt, R2'.fr⟩) ?_
  rintro _ s2 c2 ⟨db, fs2, I2, ty2, ⟨a3, a4, rfl⟩, st2'⟩
  have st2' : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2'
  have st2 := st1.trans st2'
  have hda := vokUp st2'.le a2
  -- compared
  refine wp_popS ?_
  rw [← st2'.ext.V da a2.2]
  refine wp_callC (N := N) c2 (fun hl => hCv ty2 b s2.dec I2 fs2 da db none hl st2.pre.dec hda a4 noTy) ?_
  rintro _ s3 c3 ⟨r, fs3, I3, ty3, ⟨a5, rfl⟩, st3'⟩
  have st3' : EStep (lvlSvc hctx hD hX slot S) T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3'
  have st3 := st2.trans st3'
  cases r with
  | false => exact wp_ite (fun _ => wp_pure ⟨false, fs3, I3, ty3, ⟨runs_pi_ne R1.kids R2.kids a1 a3 a5, rfl⟩, st3⟩) fun q => absurd rfl q
  | true =>
  refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
  -- the variable
  have hu3 := vokUp st3.le hu; have hv3 := vokUp st3.le hv
  obtain ⟨e1, l1⟩ := st3.pre.vdep hu3
  obtain ⟨e2, l2⟩ := st3.pre.vdep hv3
  rw [st3.ext.V u hu.2, vdOf_le h.wf st3.le hu.2] at e1
  rw [st3.ext.V v hv.2, vdOf_le h.wf st3.le hv.2] at e2
  rw [vdOf_le h.wf st3.le hu.2] at l1; rw [vdOf_le h.wf st3.le hv.2] at l2
  have hnv := st3.pre.nvals28
  obtain ⟨mx1, mx2⟩ := max_nw (a := vdOf fs u) (b := vdOf fs v) (by omega) (by omega)
  have hdb := vokUp st3'.le a4
  rw [st1.ext.V v hv.2]
  refine wp_ev (a := nw (vdOf fs u)) (by exact e1) (wp_ev (a := nw (vdOf fs v)) (by exact e2) (wp_popS (wp_seqM (fun vs s' => s3 = s' ∧
    vs = [nw (max (vdOf fs u) (vdOf fs v)), bw true, I2.V db, I2.V da, I.V u, I.V v]) ?_ ?_)))
  · refine wp_ite (fun q => wp_ev (a := nw (vdOf fs v)) (by exact e2) (wp_pure ⟨rfl, ?_⟩)) fun q => wp_pure ⟨rfl, ?_⟩
    · rw [mx1 q]
    · rw [mx2 q]
  rintro _ _ ⟨rfl, rfl⟩
  have hf := fresh_wp (s := s3.dec) st3.pre.dec hV (l := max (vdOf fs u) (vdOf fs v)) (d := db) (by omega) hdb
  rw [st3'.ext.V db a4.2] at hf
  refine wp_callC (N := N) c3 (fun _ => hf) ?_
  rintro _ s4 c4 ⟨x, fs4, I4, ty4, ⟨a6, a7, rfl⟩, st4'⟩
  have st4' : EStep (lvlSvc hctx hD hX slot S) T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := st4'
  have st4 := st3.trans st4'
  -- the codomains
  have cod : ∀ {w n f d p : Nat} {s' : St σ} {I' : IdMap} {fs' : State} {ty' : Gh}, VOK fs w → fs.vals[w]? = some (.pi n f) → piKids fs w = some (d, p, f) → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      PiRd C s'.dec I' nn fs' w d p f := by
    intro w n f d p s' I' fs' ty' hw hr hk st
    obtain ⟨p', q', R⟩ := st.pre.piRd (vokUp st.le hw) (st.le.vals _ _ hr)
    have := (NM.L2.piKids_le st.le hk).symm.trans R.kids
    cases this; exact ⟨R.kids, R.tag, R.wf, R.wd, R.dlt, R.blt, R.fr⟩
  refine wp_popS ?_
  show wp ((Fd C Nm.prog _ [I.V u, I4.V x]).call _ _) _ _ _
  rw [← st4.ext.V u hu.2]
  refine wp_callC (N := N) c4 (fun _ => pi_cod_wp (s := s4.dec) hctx hops hV hE st4.pre.dec a7 (cod hu hru R1.kids st4)) ?_
  rintro _ s5 c5 ⟨ca, fs5, I5, ty5, ⟨a8, a9, rfl⟩, st5'⟩
  have st5' : EStep (lvlSvc hctx hD hX slot S) T nn ty4 b s4.mem s4.ffi I4 fs4 ty5 s5 I5 fs5 := st5'
  have st5 := st4.trans st5'
  refine wp_popS ?_
  show wp ((Fd C Nm.prog _ [I.V v, I4.V x]).call _ _) _ _ _
  rw [← st5.ext.V v hv.2, ← st5'.ext.V x a7.2]
  refine wp_callC (N := N) c5 (fun _ => pi_cod_wp (s := s5.dec) hctx hops hV hE st5.pre.dec (vokUp st5'.le a7) (cod hv hrv R2.kids st5)) ?_
  rintro _ s6 c6 ⟨cb, fs6, I6, ty6, ⟨b1', b2', rfl⟩, st6'⟩
  have st6' : EStep (lvlSvc hctx hD hX slot S) T nn ty5 b s5.mem s5.ffi I5 fs5 ty6 s6 I6 fs6 := st6'
  have st6 := st5.trans st6'
  refine wp_popS ?_
  rw [← st6'.ext.V ca a9.2]
  refine wp_callC (N := N) c6 (fun hl => hCv ty6 b s6.dec I6 fs6 ca cb none hl st6.pre.dec (vokUp st6'.le a9) b2' noTy) ?_
  rintro _ s7 c7 ⟨r, fs7, I7, ty7, ⟨b3, rfl⟩, st7⟩
  exact wp_pure ⟨r, fs7, I7, ty7, ⟨runs_pi R1.kids R2.kids a1 a3 a5 a6 a8 b1' b3, rfl⟩, st6.trans st7⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cv_pi_wp
