import ConPanqueque.Lift.Trial.IsPrf
import ConPanqueque.Lift.Trial.CvTie

/-!
# Trial: `is_proof` in the engine
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp} {ι : Type}
  {Tf : ι → List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Tw : ι → W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Tv : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {N : Nat}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp} {ch : W} {InP : Nat × Nat → Nat → K (T2 × Pend2)}

/-- **`infer_val_full`** from any grade. -/
theorem infer_full_any_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hTy : TyIn C Tv) (hIn : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (Tv 0) InP nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) ((Tv ch).withLsp c) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tv ch).withLsp c) nn ty b s.mem s.ffi I fs
      (fun t fs' I' => Runs (fun k => dropP2 (InP k) v) fs t fs' ∧ TyR I' fs' t ∧ x = tyW I' t) s') X s := by
  have hTy := hTy.withLsp (c := c)
  unfold Fd; rw [Nm.F_infer_val_full hctx]
  show wp (Nm.l_infer_val_full C (I.V v)) _ _ _
  dsimp only [Nm.l_infer_val_full, Nm.s_infer_val_full]
  obtain ⟨g1, g2⟩ := h.grade hV hTy 0
  refine wp_ev (a := ch) (by exact h.chp hTy) (wp_upd (m := upd1 s.mem GCHP 0) (by exact g1) (wp_retS (wp_callC (N := N) (by exact hN) (fun hl => hIn c _ _ _ _ _ v hl g2.pre.dec hv) ?_)))
  rintro _ s1 c1 ⟨q, fs1, I1, ty1, ⟨a1, a2, rfl, -⟩, st1⟩
  obtain ⟨g3, g4⟩ := st1.pre.grade hV hTy ch
  exact wp_upd (m := upd1 s1.mem GCHP ch) (by exact g3) (wp_pure ⟨q.1, fs1, I1, ty1, ⟨runs_drop a1, a2, rfl⟩, (g2.trans' st1).trans' g4⟩)

/-- **`fast_class`** is the model's reader. -/
theorem fast_class_wp (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : CtIn hctx hD hX slot S Lp Rl T nn)
    (hA : ArIn T) (hC : ClsIn (lvlSvc hctx hD hX slot S) T nn (lvlInst slot) cmp) (_hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [102, 97, 115, 116, 95, 99, 108, 97, 115, 115]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun _ => fastRd (lvlOps slot) (lvlInst slot) cmp v) fs r fs' ∧ x = tri r) s') X s := by
  refine ((fstAt hctx (lvlOps_ok slot) (lvlInst_ok slot) (lvlOps_stb slot) hcmp hV hcAt_lvl (zclAt_lvl hcmp) (neverAt_lvl hctx hD hX slot S) hT.rd hT.genRd hT.bodRd
    (instAt_lvl hctx hD hX hX1 slot S _) hC (s.clock + 1)).1 ty b s I fs v (Nat.lt_succ_self _) h (hA _ _ _ _ _ h.tab) hv).imp (fun x s' q => ?_) fun _ _ _ q => q
  obtain ⟨r, fs', I', ty', ⟨q1, rfl⟩, q2⟩ := q
  refine ⟨r, fs', I', ty', ⟨(Runs.mk0 (0) [] (fun i _ _ _ => ?_)), rfl⟩, q2⟩
  show K.lift _ fs _ = _
  unfold NM.L2.K.lift; rw [q1 (v + 1) (Nat.lt_succ_self _)]

/-- What `is_proof` does after the reader. -/
noncomputable def pfT (slot : Nat → Nat → Nat) (cmp : LvlCmp) (v : Nat) (i : Nat × Nat) (c : Option Bool) : K Bool := match c with
  | some r => pure r
  | none => memo2 (getPrf2 v) (putPrf2 v) (pfBody cmp (towWc slot cmp true) (towWh slot cmp) (towIv slot cmp) (towP slot cmp) v i)

theorem runs_tpf {fs fs1 fs' : State} {v : Nat} {o : Option Bool} {r : Bool} (h1 : Runs (fun _ => fastRd (lvlOps slot) (lvlInst slot) cmp v) fs o fs1) (h2 : Runs (fun i => pfT slot cmp v i o) fs1 r fs') :
    Runs (fun i => towPf slot cmp i v) fs r fs' := h1.bind (g := pfT slot cmp v) h2

theorem tagLam (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    ∃ t, ld8 C s.mem (I.V v <<< (5 : Nat) + 20) = some t ∧ (t = 8 ↔ isLam2 fs v = true) := by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨h1, h2⟩ := h.vtag hv.1 hr
  refine ⟨_, h1, (tagW_kind h2).1.trans ?_⟩
  unfold isLam2; rw [NM.L2.rowD_of hr]; simp

section
variable (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf Tw nn) (K : CvK hctx hD hX slot S cmp Tw nn N) (i : ι)
include H K

/-- `is_prop_sort`, on the tables of a grade. -/
theorem CvK.sort (h01 : ch = 0 ∨ ch = 1) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 112, 95, 115, 111, 114, 116]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => (∃ w, Runs (fun k => towWh slot cmp k v) fs w fs' ∧ r = sortZero cmp fs' w) ∧ x = bw r) s') X s :=
  is_prop_sort_wp (Wh := towWh slot cmp) (lvZAt_of H.env (H.leq i ch c) H.cmpOK) (K.r i c ch h01).2 (fun _ _ => rfl) hN h hv

set_option maxHeartbeats 4000000 in
/-- **`is_proof_full`**: the verdict in the flags, the cheap filter, the full rows. -/
theorem is_proof_full_wp (h01 : ch = 0 ∨ ch = 1) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 111, 102, 95, 102, 117, 108, 108]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => memo2 (getPrf2 v) (putPrf2 v) (pfBody cmp (towWc slot cmp true) (towWh slot cmp) (towIv slot cmp) (towP slot cmp) v k)) fs r fs' ∧ x = bw r) s') X s := by
  have hTy := (H.ty i).withLsp (c := c)
  unfold Fd; rw [Nm.F_is_proof_full hctx]
  show wp (Nm.l_is_proof_full C _) _ _ _
  dsimp only [Nm.l_is_proof_full, Nm.s_is_proof_full]
  obtain ⟨fl, f1, -, f2, f3⟩ := h.pfRd (H.pf i ch c) hv
  obtain ⟨p0, p1, p2⟩ := pf_rd f2
  refine wp_ev (a := fl) (by exact f1) ?_
  cases ha : NM.assoc v fs.c.t.prf with
  | some r =>
    rw [ha] at f3
    have q : fl &&& 16 ≠ 0 ∧ fl >>> (5 : Nat) &&& 1 = bw r := by cases r with
      | false => exact p1 f3
      | true => exact p2 f3
    exact wp_ite (fun e => absurd e q.1) fun _ => wp_pure ⟨r, fs, I, ty, ⟨runs_pf_hit ha, q.2⟩, .refl h⟩
  | none =>
    rw [ha] at f3
    refine wp_ite (fun _ => ?_) fun e => absurd (p0 f3) e
    obtain ⟨t0, t1, t2⟩ := tagLam h hv
    refine wp_ev (a := t0) (by exact t1) (wp_retS ?_)
    -- the filter
    refine wp_seqM (fun vs s' => ∃ f fs' I' ty', vs = [bw f, fl, I.V v] ∧ s'.clock ≤ N ∧ Runs (fun k => isProofFilter2 cmp (towWc slot cmp true k) (towWh slot cmp k) (towIv slot cmp k) v) fs f fs' ∧
      EStep (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs') (wp_ite (fun e => ?_) fun e => ?_) ?_
    · exact wp_pure ⟨false, fs, I, ty, rfl, hN, runs_fl_lam (t2.mp e), .refl h⟩
    · have n0 : isLam2 fs v = false := by simpa using fun q => e (t2.mpr q)
      rw [Fd_whnf_core hctx]
      refine wp_callC (N := N) hN (fun hl => (K.r i c ch h01).1 ty b s.dec I fs v hl h.dec hv) ?_
      rintro _ s1 c1 ⟨r1, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
      have st1 : EStep (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
      obtain ⟨u0, u1, u2⟩ := tagLam st1.pre a2
      refine wp_ev (a := u0) (by exact u1) (wp_ite (fun e => wp_pure ⟨false, fs1, I1, ty1, rfl, c1, runs_fl_lam1 n0 a1 (u2.mp e), st1⟩) fun e => ?_)
      have n1 : isLam2 fs1 r1 = false := by simpa using fun q => e (u2.mpr q)
      obtain ⟨g1, g2⟩ := st1.pre.grade H.env hTy 1
      refine wp_ev (a := ch) (by exact st1.pre.chp hTy) (wp_upd (m := upd1 s1.mem GCHP 1) (by exact g1) (wp_popS (wp_callC (N := N) (by exact c1) (fun hl => (K.io i c).1 _ _ _ _ _ r1 hl g2.pre.dec a2) ?_)))
      rintro _ s2 c2 ⟨t, fs2, I2, ty2, ⟨b1, b2, rfl⟩, st2⟩
      obtain ⟨tg, k1, k2⟩ := st2.pre.tagLt b2
      refine wp_ev (a := tg) (by exact k1) (wp_popS (wp_seqS (wp_ite (fun q => absurd q k2) fun _ => ?_)))
      refine wp_callC (N := N) c2 (fun hl => (K.io i c).1 _ _ _ _ _ t hl st2.pre.dec b2) ?_
      rintro _ s3 c3 ⟨tt, fs3, I3, ty3, ⟨d1, d2, rfl⟩, st3⟩
      have st3 : EStep (lvlSvc hctx hD hX slot S) ((Tw i 1).withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
      refine wp_popS (wp_callC (N := N) c3 (fun _ => K.sort H i (s := s3.dec) (.inr rfl) (Nat.le_trans (Nat.sub_le _ _) c3) st3.pre.dec d2) ?_)
      rintro _ s4 c4 ⟨_, fs4, I4, ty4, ⟨⟨w, e1, rfl⟩, rfl⟩, st4⟩
      have st4 : EStep (lvlSvc hctx hD hX slot S) ((Tw i 1).withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := st4
      obtain ⟨g3, g4⟩ := st4.pre.grade H.env hTy ch
      have st2 : EStep (lvlSvc hctx hD hX slot S) ((Tw i 1).withLsp c) nn ty1 b (upd1 s1.mem GCHP 1) s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      refine wp_pure (wp_upd (m := upd1 s4.mem GCHP ch) (by exact g3) (wp_pure ?_))
      exact ⟨_, fs4, I4, ty4, rfl, c4, runs_fl n0 a1 n1 b1 d1 e1, st1.trans ((g2.trans' ((st2.trans st3).trans st4)).trans' g4)⟩
    -- the full rows
    rintro _ s1 ⟨f, fs1, I1, ty1, rfl, c1, a1, st1⟩
    have hv1 : VOK fs1 v := vokUp st1.le hv
    have ev1 : I1.V v = I.V v := st1.ext.V v hv.2
    refine wp_seqM (fun vs s' => ∃ r fs' I' ty', vs = [bw r, fl, I.V v] ∧ Runs (pfBody cmp (towWc slot cmp true) (towWh slot cmp) (towIv slot cmp) (towP slot cmp) v) fs r fs' ∧
      EStep (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs') (wp_ite (fun e => ?_) fun e => ?_) ?_
    · obtain rfl := bw_zero.mp (show bw f = 0 from e)
      exact wp_pure ⟨false, fs1, I1, ty1, rfl, runs_pb_f a1, st1⟩
    · obtain rfl : f = true := by
        cases f with
        | false => exact absurd rfl e
        | true => rfl
      show wp ((Fd C Nm.prog _ [I.V v]).call _ _) _ _ _
      rw [← ev1]
      refine wp_callC (N := N) c1 (fun _ => infer_full_any_wp (s := s1.dec) H.env (H.ty i) (K.f i).2.1 (Nat.le_trans (Nat.sub_le _ _) c1) st1.pre.dec hv1) ?_
      rintro _ s2 c2 ⟨t, fs2, I2, ty2, ⟨b1, b2, rfl⟩, st2⟩
      have st2 : EStep (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
      cases t with
      | lamTy n f =>
        obtain ⟨z1, d1, y1, hn1⟩ := b2
        exact wp_ev (a := 10) (by exact (st2.pre.lmRd z1 hn1).tag) (wp_ite (fun _ => wp_pure ⟨false, fs2, I2, ty2, by rw [ev1]; rfl, runs_pb_t a1 (runs_fu_lam b1 ⟨d1, y1, hn1⟩), st1.trans st2⟩) fun q => absurd rfl q)
      | val t =>
        have ht : VOK fs2 t := b2
        obtain ⟨tg, k1, k2⟩ := st2.pre.tagLt ht
        refine wp_ev (a := tg) (by exact k1) (wp_ite (fun q => absurd q k2) fun _ => ?_)
        refine wp_popS (wp_callC (N := N) c2 (fun _ => infer_full_any_wp (s := s2.dec) H.env (H.ty i) (K.f i).2.1 (Nat.le_trans (Nat.sub_le _ _) c2) st2.pre.dec ht) ?_)
        rintro _ s3 c3 ⟨tt, fs3, I3, ty3, ⟨d1, d2, rfl⟩, st3⟩
        have st3 : EStep (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
        cases tt with
        | lamTy n f =>
          obtain ⟨z1, d2, y1, hn1⟩ := d2
          exact wp_ev (a := 10) (by exact (st3.pre.lmRd z1 hn1).tag) (wp_ite (fun _ => wp_pure ⟨false, fs3, I3, ty3, by rw [ev1]; rfl, runs_pb_t a1 (runs_fu_val b1 (runs_prop_lam d1 ⟨d2, y1, hn1⟩)), (st1.trans st2).trans st3⟩) fun q => absurd rfl q)
        | val tt =>
          have htt : VOK fs3 tt := d2
          obtain ⟨tg, k1, k2⟩ := st3.pre.tagLt htt
          refine wp_ev (a := tg) (by exact k1) (wp_ite (fun q => absurd q k2) fun _ => ?_)
          refine wp_popS (wp_callC (N := N) c3 (fun _ => K.sort H i (s := s3.dec) h01 (Nat.le_trans (Nat.sub_le _ _) c3) st3.pre.dec htt) ?_)
          rintro _ s4 c4 ⟨_, fs4, I4, ty4, ⟨⟨w, e1, rfl⟩, rfl⟩, st4⟩
          exact wp_pure ⟨_, fs4, I4, ty4, by rw [ev1]; rfl, runs_pb_t a1 (runs_fu_val b1 (runs_prop_val d1 e1)), ((st1.trans st2).trans st3).trans st4⟩
    -- the verdict is stored
    rintro _ s2 ⟨r, fs2, I2, ty2, rfl, b1, st2⟩
    have hv2 : VOK fs2 v := vokUp st2.le hv
    obtain ⟨fl2, m', ty', x1, x2, x3⟩ := st2.pre.putPf H.env (H.pf i ch c) hv2 r
    rw [st2.ext.V v hv.2] at x1 x2
    refine wp_ev (a := fl2) (by exact x1) (wp_upd (m := m') (by exact x2) (wp_pure ?_))
    exact ⟨r, _, I2, ty', ⟨runs_pf_miss ha b1, rfl⟩, st2.trans x3⟩

/-- **`is_proof`**, with more fuel. -/
theorem pf_succ (c : Lsp) (ch : W) (h01 : ch = 0 ∨ ch = 1) : PrfB hctx hD hX slot S ((Tw i ch).withLsp c) (fun k => (towOr slot cmp k.1).isProof) nn (N + 1) := fun ty b s I fs v hl h hv => by
  have hN := Nat.le_of_lt_succ hl
  unfold Fd; rw [Nm.F_is_proof hctx]
  show wp (Nm.l_is_proof C _) _ _ _
  dsimp only [Nm.l_is_proof, Nm.s_is_proof]
  refine wp_retS (wp_callC (N := N) hN (fun _ => fast_class_wp (s := s.dec) H.cmpOK H.err1 H.env (H.ct i ch c) (H.ar i ch c) (H.cls i ch c) (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hv) ?_)
  rintro _ s1 c1 ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  have fin : ∀ {q : Bool} {fs' : State}, Runs (fun i => towPf slot cmp i v) fs q fs' → Runs (fun k => (towOr slot cmp k.1).isProof v) fs q fs' := fun e => towPf_up slot cmp e
  match r with
  | some true =>
    exact wp_ite (fun _ => wp_pure ⟨true, fs1, I1, ty1, ⟨fin (runs_tpf a1 (Runs.pure _ _)), by decide⟩, st1⟩) fun q => absurd rfl q
  | some false =>
    exact wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun _ => wp_pure ⟨false, fs1, I1, ty1, ⟨fin (runs_tpf a1 (Runs.pure _ _)), by decide⟩, st1⟩) fun q => absurd rfl q
  | none =>
    refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => ?_
    rw [← st1.ext.V v hv.2]
    refine wp_popS (wp_callC (N := N) c1 (fun _ => is_proof_full_wp (s := s1.dec) H K i h01 (Nat.le_trans (Nat.sub_le _ _) c1) st1.pre.dec (vokUp st1.le hv)) ?_)
    rintro _ s2 c2 ⟨q, fs2, I2, ty2, ⟨b1, rfl⟩, st2⟩
    exact wp_pure ⟨q, fs2, I2, ty2, ⟨fin (runs_tpf a1 b1), bw_zero⟩, st1.trans st2⟩
end
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.infer_full_any_wp
#print axioms ConPanqueque.Lift.Stores.fast_class_wp
#print axioms ConPanqueque.Lift.Stores.pf_succ
