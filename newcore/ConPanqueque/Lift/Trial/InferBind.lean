import ConPanqueque.Lift.Trial.InferApp

/-!
# Trial: the arms of `infer` at the full grade

**`ensure_sortT_wp`**: `ensure_sort` at a type, which may be a λ-type.  **`ifLam_wp`**, **`ifPi_wp`**: `infer` at a binder.  **`ifLet_wp`**, **`ifProj_wp`**: at a `let` and at a projection.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec NRec K VOK VRec T2 Pend2 TKey nodeRow whnf2 fvdOf ensureSort2 ensureSortT2 inferLam2 inferPi2 inferLet2 projN2 projType2 guard2 InstOps LvlCmp dropN2 noOg2 freshF frMake fresh2 internV atomM checkT2)

variable {σ : Type}

/-- `infer` at a λ. -/
noncomputable def ifLam (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0)) fun v =>
    PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0 + 4)) fun v_1 =>
      PM.popS (fun vs => vs.tail.tail)
        ((Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [v, x.getD 2 0, 1]).call
          (fun w =>
            PM.popS List.tail
              (((Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 115, 111, 114, 116])
                        [w]).call
                    (fun _x_1 => PM.pure (SR.norm (w :: v_1 :: v :: x))) PM.throw).seqS
                fun x =>
                (Fd C Nm.prog (nm [101, 118, 97, 108]) [x.getD 2 0, x.getD 5 0]).call
                  (fun w =>
                    PM.ev (fun s => ld32 C s.mem (x.getD 5 0 <<< (3 : Nat) + 4)) fun v =>
                      PM.popS List.tail
                        ((Nm.l_fresh C v w).call
                          (fun w_1 =>
                            PM.popS List.tail
                              ((Nm.l_fr_open C (x.getD 1 0) (x.getD 5 0) w_1).call
                                (fun w_2 =>
                                  PM.popS List.tail
                                    (((Fd C Nm.prog (nm [105, 110, 102, 101, 114])
                                              [x.getD 1 0, w_2, 1]).call
                                          (fun _x_1 =>
                                            PM.pure (SR.norm (w_2 :: w_1 :: w :: x)))
                                          PM.throw).seqS
                                      fun x =>
                                      (Nm.l_intern C 10 (x.getD 11 0) (x.getD 8 0) 0).call
                                        (fun w => PM.pure (SR.norm (x.set 6 w))) PM.throw))
                                PM.throw))
                          PM.throw))
                  PM.throw))
          PM.throw)

/-- `infer` at a `∀`. -/
noncomputable def ifPi (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0)) fun v =>
    PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0 + 4)) fun v_1 =>
      PM.popS (fun vs => vs.tail.tail)
        ((Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [v, x.getD 2 0, x.getD 7 0]).call
          (fun w =>
            PM.popS List.tail
              ((Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 115, 111, 114, 116])
                    [w]).call
                (fun w_1 =>
                  PM.popS List.tail
                    ((Fd C Nm.prog (nm [101, 118, 97, 108]) [v, x.getD 2 0]).call
                      (fun w_2 =>
                        PM.ev (fun s => ld32 C s.mem (x.getD 2 0 <<< (3 : Nat) + 4)) fun v_2 =>
                          PM.popS List.tail
                            ((Nm.l_fresh C v_2 w_2).call
                              (fun w_3 =>
                                PM.popS List.tail
                                  ((Nm.l_fr_open C v_1 (x.getD 2 0) w_3).call
                                    (fun w_4 =>
                                      PM.popS List.tail
                                        ((Fd C Nm.prog (nm [105, 110, 102, 101, 114])
                                              [v_1, w_4, x.getD 7 0]).call
                                          (fun w_5 =>
                                            PM.popS List.tail
                                              ((Fd C Nm.prog
                                                    (nm
                                                      [101, 110, 115, 117, 114, 101, 95,
                                                        115, 111, 114, 116])
                                                    [w_5]).call
                                                (fun w_6 =>
                                                  PM.popS List.tail
                                                    ((Nm.l_lv_mk C 3 w_1 w_6).call
                                                      (fun w_7 =>
                                                        PM.popS List.tail
                                                          ((Nm.l_intern C 1 w_7 0 0).call
                                                            (fun w_8 =>
                                                              PM.pure
                                                                (SR.norm
                                                                  (w_7 ::
                                                                    w_6 ::
                                                                      w_5 ::
                                                                        w_4 ::
                                                                          w_3 ::
                                                                            w_2 ::
                                                                              w_1 ::
                                                                                w ::
                                                                                  v_1 ::
                                                                                    v ::
                                                                                      x.set
                                                                                        0
                                                                                        w_8)))
                                                            PM.throw))
                                                      PM.throw))
                                                PM.throw))
                                          PM.throw))
                                    PM.throw))
                              PM.throw))
                      PM.throw))
                PM.throw))
          PM.throw)

/-- `infer` at a `let`. -/
noncomputable def ifLet (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0)) fun v =>
    PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0 + 4)) fun v_1 =>
      PM.popS (fun vs => vs.tail.tail)
        ((Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [v, x.getD 2 0, 1]).call
          (fun w =>
            PM.popS List.tail
              (((Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 115, 111, 114, 116])
                        [w]).call
                    (fun _x_1 => PM.pure (SR.norm (w :: v_1 :: v :: x))) PM.throw).seqS
                fun x =>
                (Fd C Nm.prog (nm [105, 110, 102, 101, 114])
                      [x.getD 1 0, x.getD 5 0, 1]).call
                  (fun w =>
                    PM.popS List.tail
                      ((Fd C Nm.prog (nm [101, 118, 97, 108])
                            [x.getD 2 0, x.getD 5 0]).call
                        (fun w_1 =>
                          PM.ev (fun s => ld8 C s.mem (w <<< (5 : Nat) + 20)) fun v =>
                            PM.popS (fun vs => vs.tail.tail)
                              ((if v = 10 then
                                    (Fd C Nm.prog
                                          (nm [99, 104, 101, 99, 107, 95, 108, 97, 109])
                                          [0, w, w_1]).call
                                      (fun w_2 =>
                                        PM.pure (SR.norm (w_2 :: w_1 :: w :: x)))
                                      PM.throw
                                  else
                                    (Fd C Nm.prog (nm [99, 111, 110, 118]) [w, w_1]).call
                                      (fun w_2 =>
                                        PM.pure (SR.norm (w_2 :: w_1 :: w :: x)))
                                      PM.throw).seqS
                                fun x =>
                                if x.getD 0 0 = 0 then PM.throw (nm [69, 114, 114]) 5
                                else
                                  (Fd C Nm.prog (nm [101, 118, 97, 108])
                                        [x.getD 4 0, x.getD 8 0]).call
                                    (fun w =>
                                      PM.ev
                                        (fun x_1 =>
                                          ld32 C x_1.mem (x.getD 11 0 <<< (4 : Nat) + 8))
                                        fun v =>
                                        PM.popS (fun vs => vs.tail.tail)
                                          ((Nm.l_fr_open C v (x.getD 8 0) w).call
                                            (fun w_2 =>
                                              PM.popS List.tail
                                                ((Fd C Nm.prog
                                                      (nm [105, 110, 102, 101, 114])
                                                      [v, w_2, 1]).call
                                                  (fun w_3 =>
                                                    PM.pure
                                                      (SR.norm
                                                        (w_2 :: v :: w :: x.set 6 w_3)))
                                                  PM.throw))
                                            PM.throw))
                                    PM.throw))
                        PM.throw))
                  PM.throw))
          PM.throw)

/-- `infer` at a projection. -/
noncomputable def ifProj (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0 + 4)) fun v =>
    PM.popS List.tail
      ((Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [v, x.getD 2 0, x.getD 7 0]).call
        (fun w =>
          PM.popS List.tail
            ((Fd C Nm.prog (nm [101, 118, 97, 108]) [v, x.getD 2 0]).call
              (fun w_1 =>
                PM.ev (fun s => ld32 C s.mem (x.getD 5 0 <<< (4 : Nat))) fun v_1 =>
                  PM.ev (fun s => ld32 C s.mem (x.getD 5 0 <<< (4 : Nat) + 8)) fun v_2 =>
                    PM.popS List.tail
                      ((Fd C Nm.prog
                            (nm [105, 110, 102, 101, 114, 95, 112, 114, 111, 106])
                            [v_1, v_2, w, w_1]).call
                        (fun w_2 => PM.pure (SR.norm (w_1 :: w :: v :: x.set 0 w_2)))
                        PM.throw))
              PM.throw))
        PM.throw)

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **`ensure_sort`** at a type: a λ-type is refused. -/
theorem ensure_sortT_wp (hctx : CtxOK C Nm.prog Nm.exns) {N : Nat} (hWn : WnAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {t : T2} (ht : TyR I fs t) :
    wp (Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 115, 111, 114, 116]) [tyW I t]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun l fs' _ => Runs (fun k => ensureSortT2 (fun v => whnf2 ops (Sx k.1) k.2 v) t) fs l fs' ∧ l < fs'.atoms.nl ∧ l < 2 ^ 32 ∧ x = nw l) s') X s := by
  cases t with
  | val v => exact ensure_sort_wp hctx hWn hN h ht
  | lamTy n f =>
    have hXe := h.evc.hX
    obtain ⟨h0, dn, bn, hn⟩ := ht
    have hR := (h.lmRd h0 hn).tag
    unfold Fd; rw [Nm.F_ensure_sort hctx]
    show wp (Nm.l_ensure_sort C (I.T n f)) _ _ _
    dsimp only [Nm.l_ensure_sort, Nm.s_ensure_sort]
    rw [Fd_whnf hctx]
    refine wp_ev (a := 10) (by exact hR) (wp_retS (wp_seqM (fun vs s' => vs = [I.T n f, I.T n f] ∧ s'.mem = s.mem) (wp_ite (fun _ => ?_) fun q => absurd (by decide) q) ?_))
    · refine wp_call ((?_ : wp (Nm.l_whnf C (I.T n f)) (fun x s' => x = I.T n f ∧ s'.mem = s.mem) X s.dec).imp (fun x s' q => wp_pure ⟨by rw [q.1], q.2⟩) fun _ _ _ q => wp_throw q)
      dsimp only [Nm.l_whnf, Nm.s_whnf]
      exact wp_ev (a := 10) (by exact hR) (wp_retS (wp_seqI (fun _ _ => False) (wp_ite (fun _ => wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd (by decide) q) fun q => absurd (by decide) q) fun _ _ q => q.elim))
    rintro _ s1 ⟨rfl, e1⟩
    exact wp_ev (a := 10) (by show ld8 C s1.mem _ = _; rw [e1]; exact hR) (wp_ite (fun _ => wp_throw (hXe _ _)) fun q => absurd (by decide) q)
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp} {N : Nat} {Cv : Nat × Nat → Nat → Nat → K Bool} {In : Nat × Nat → Nat → Nat → K T2} {Ck : Nat × Nat → T2 → Nat → K Bool}
  {Wh : Nat × Nat → Nat → K Nat} {Sx : Nat → NM.L2.Steps}

/-- The variables behind the first. -/
def ifL (I : IdMap) (n g : Nat) (t fw : W) : List W := [pair (I.F g) (I.N n), I.F g, t, I.N n <<< (4 : Nat), I.N n, fw, 1]

theorem runs_inferLam {dn bn n f : Nat} {td : T2} {u1 d x g : Nat} {tb : T2} {fs0 fs1 fs2 fs3 fs4 fs5 fs6 : State} (h1 : Runs (fun k => In k dn f) fs0 td fs1) (h2 : Runs (fun k => ensureSortT2 (Wh k) td) fs1 u1 fs2)
    (h3 : Evals (lvlOps slot) false dn f fs2 d fs3) (h4 : fresh2 (fvdOf fs3 f) d fs3 = .ok (x, fs4)) (h5 : frMake f bn [x] fs4 = .ok (g, fs5)) (h6 : Runs (fun k => In k bn g) fs5 tb fs6) :
    Runs (fun k => inferLam2 (lvlOps slot) k.1 (Wh k) (In k) n dn bn f) fs0 (.lamTy n f) fs6 := by
  unfold inferLam2
  exact runs_sn ((h1.bind (g := fun k t => ensureSortT2 (Wh k) t) h2).bind (g := fun k _ => _ >>= _) (runs_ev h3 (runs_lf h4 (runs_lf h5 (runs_sn (h6.bind (g := fun _ _ => pure (T2.lamTy n f)) (Runs.pure _ _)))))))

theorem runs_inferPi {dn bn f : Nat} {td : T2} {u1 d x g : Nat} {tb : T2} {u2 l t : Nat} {fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 fs8 fs9 : State} (h1 : Runs (fun k => In k dn f) fs0 td fs1) (h2 : Runs (fun k => ensureSortT2 (Wh k) td) fs1 u1 fs2)
    (h3 : Evals (lvlOps slot) false dn f fs2 d fs3) (h4 : fresh2 (fvdOf fs3 f) d fs3 = .ok (x, fs4)) (h5 : frMake f bn [x] fs4 = .ok (g, fs5)) (h6 : Runs (fun k => In k bn g) fs5 tb fs6)
    (h7 : Runs (fun k => ensureSortT2 (Wh k) tb) fs6 u2 fs7) (h8 : atomM (fun a => lvlLo.imax a u1 u2) fs7 = .ok (l, fs8)) (h9 : internV (.sort l) fs8 = .ok (t, fs9)) :
    Runs (fun k => inferPi2 (lvlOps slot) lvlLo k.1 (Wh k) (In k) dn bn f) fs0 (.val t) fs9 := by
  unfold inferPi2
  exact runs_sn ((h1.bind (g := fun k t => ensureSortT2 (Wh k) t) h2).bind (g := fun k _ => _ >>= _) (runs_ev h3 (runs_lf h4 (runs_lf h5 (runs_sn ((h6.bind (g := fun k t => ensureSortT2 (Wh k) t) h7).bind (g := fun k _ => _ >>= _)
    (runs_lf h8 (runs_lf h9 (Runs.pure _ _)))))))))

set_option maxHeartbeats 4000000 in
/-- **`infer` at a λ.** -/
theorem ifLam_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hWn : WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (hN : s.clock ≤ N) {n g dn bn : Nat} {fr1 : FRec} (hnn : n < nn) (hn : nodeRow fs n = some (.lam dn bn)) (hg : fs.frames[g]? = some fr1) {z t fw : W}
    {Q : SR → St σ → Prop} (hQ : ∀ q fs' I' ty' s', s'.clock ≤ N → Runs (fun i => inferLam2 (lvlOps slot) i.1 (Wh i) (In i) n dn bn g) fs q fs' → TyR I' fs' q →
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' → Q (.norm (tyW I' q :: ifL I n g t fw)) s') :
    wp (ifLam C (z :: ifL I n g t fw)) Q X s := by
  have hV := H.env
  obtain rfl : Wh = fun i v => whnf2 (lvlOps slot) (Sx i.1) i.2 v := funext fun i => funext fun v => hWh i v
  have hgl : g < fs.frames.size := (Array.getElem?_eq_some_iff.mp hg).1
  obtain ⟨r, tg, n1, n2, -⟩ := h.ntag hnn
  cases hn.symm.trans n1
  obtain ⟨-, r1, r2, r3, r4⟩ := n2
  unfold ifLam
  refine wp_ev (a := I.N dn) (by exact r1) (wp_ev (a := I.N bn) (by exact r2) (wp_popS ?_))
  refine wp_callC (N := N) hN (fun hc => H.inf _ _ _ _ _ _ dn g fr1 hc h.dec r3 hg) ?_
  rintro _ s3 hc3 ⟨td, fs3, I3, ty3, ⟨a3, htd, rfl⟩, st3⟩
  refine wp_popS (wp_seqM (fun vs s4 => ∃ u1 fs4 I4 ty4, vs = tyW I3 td :: I.N bn :: I.N dn :: z :: ifL I n g t fw ∧ s4.clock ≤ N ∧ Runs (fun k => ensureSortT2 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) td) fs3 u1 fs4 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty4 s4 I4 fs4) ?_ ?_)
  · refine wp_callC (N := N) hc3 (fun _ => ensure_sortT_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc3) st3.pre.dec htd) ?_
    rintro _ s4 hc4 ⟨u1, fs4, I4, ty4, ⟨a4, -⟩, st4⟩
    exact wp_pure ⟨u1, fs4, I4, ty4, rfl, hc4, a4, st3.trans st4⟩
  rintro _ s4 ⟨u1, fs4, I4, ty4, rfl, hc4, a4, st4'⟩
  have hg4 := st4'.le.frames g fr1 hg
  rw [Fd_eval hctx]
  refine wp_callC (N := N) hc4 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty4 b s4.mem s4.ffi I4 fs4 (fun v fs' I' => (Evals (lvlOps slot) false dn g fs4 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') (fun _ => by
    show wp (Nm.l_eval C (I.N dn) (I.F g)) _ _ _
    rw [← st4'.ext.N, ← st4'.ext.F g hgl]; exact eval_eng (s := s4.dec) H.ops hV H.ev st4'.pre.dec r3 hg4) ?_
  rintro _ s5 hc5 ⟨d, fs5, I5, ty5, ⟨⟨a5, hd⟩, rfl⟩, st5⟩
  have st5' := st4'.trans st5
  have hg5 := st5'.le.frames g fr1 hg
  have hgl5 : g < fs5.frames.size := (Array.getElem?_eq_some_iff.mp hg5).1
  obtain ⟨d1, d2⟩ := st5.pre.fdep hgl5
  refine wp_ev (a := nw (fvdOf fs5 g)) (by show ld32 C s5.mem (I.F g <<< (3 : Nat) + 4) = _; rw [← st5'.ext.F g hgl]; exact d1) (wp_popS (wp_callC (N := N) hc5 (fun _ => fresh_wp st5.pre.dec hV d2 hd) ?_))
  rintro _ s6 hc6 ⟨x, fs6, I6, ty6, ⟨a6, hx, rfl⟩, st6⟩
  have st6' := st5'.trans st6
  have hg6 := st6'.le.frames g fr1 hg
  refine wp_popS (wp_callC (N := N) hc6 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty6 b s6.mem s6.ffi I6 fs6 (fun g' fs' I' => (frMake g bn [x] fs6 = .ok (g', fs') ∧ ∃ fr, fs'.frames[g']? = some fr) ∧ y = I'.F g') s') (fun _ => by
    show wp (Nm.l_fr_open C (I.N bn) (I.F g) (I6.V x)) _ _ _
    rw [← st6'.ext.N, ← st6'.ext.F g hgl]; exact fr_open_eng (s := s6.dec) hV st6.pre.dec hg6 r4 hx) ?_)
  rintro _ s7 hc7 ⟨g2, fs7, I7, ty7, ⟨⟨a7, fr2, hg7⟩, rfl⟩, st7⟩
  have st7' := st6'.trans st7
  refine wp_popS (wp_seqM (fun vs s8 => ∃ tb fs8 I8 ty8, vs = I7.F g2 :: I6.V x :: I5.V d :: tyW I3 td :: I.N bn :: I.N dn :: z :: ifL I n g t fw ∧ s8.clock ≤ N ∧ Runs (fun i => In i bn g2) fs7 tb fs8 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty8 s8 I8 fs8) ?_ ?_)
  · refine wp_callC (N := N) hc7 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty7 b s7.mem s7.ffi I7 fs7 (fun t fs' I' => Runs (fun i => In i bn g2) fs7 t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s') (fun hc => by
      show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N bn, I7.F g2, 1]) _ _ _
      rw [← st7'.ext.N]; exact H.inf _ _ _ (s7.dec) _ _ bn g2 fr2 hc st7.pre.dec r4 hg7) ?_
    rintro _ s8 hc8 ⟨tb, fs8, I8, ty8, ⟨a8, -, -⟩, st8⟩
    exact wp_pure ⟨tb, fs8, I8, ty8, rfl, hc8, a8, st7'.trans st8⟩
  rintro _ s8 ⟨tb, fs8, I8, ty8, rfl, hc8, a8, st8⟩
  refine wp_callC (N := N) hc8 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty8 b s8.mem s8.ffi I8 fs8 (fun (_ : Nat) fs' I' => fs' = fs8 ∧ y = I'.T n g ∧ TyR I' fs8 (.lamTy n g)) s') (fun _ => by
    show wp (Nm.l_intern C 10 (I.N n) (I.F g) 0) _ _ _
    rw [← st8.ext.N, ← st8.ext.F g hgl]
    exact lamty_wp (vd := 0) (s := s8.dec) hV st8.pre.dec (nodeRow_le st8.le hn) hnn (Array.getElem?_eq_some_iff.mp (st8.le.frames g fr1 hg)).1) ?_
  rintro _ s9 hc9 ⟨-, _, I9, ty9, ⟨rfl, rfl, hT9⟩, st9⟩
  exact wp_pure (hQ (.lamTy n g) _ I9 ty9 s9 hc9 (runs_inferLam a3 a4 a5 a6 a7 a8) hT9 (st8.trans st9))

set_option maxHeartbeats 4000000 in
/-- **`infer` at a `∀`.** -/
theorem ifPi_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hWn : WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (hN : s.clock ≤ N) {n g dn bn : Nat} {fr1 : FRec} (hnn : n < nn) (hn : nodeRow fs n = some (.pi dn bn)) (hg : fs.frames[g]? = some fr1) {z t fw : W}
    {Q : SR → St σ → Prop} (hQ : ∀ q fs' I' ty' s', s'.clock ≤ N → Runs (fun i => inferPi2 (lvlOps slot) lvlLo i.1 (Wh i) (In i) dn bn g) fs q fs' → TyR I' fs' q →
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' → Q (.norm (tyW I' q :: ifL I n g t fw)) s') :
    wp (ifPi C (z :: ifL I n g t fw)) Q X s := by
  have hV := H.env
  obtain rfl : Wh = fun i v => whnf2 (lvlOps slot) (Sx i.1) i.2 v := funext fun i => funext fun v => hWh i v
  have hgl : g < fs.frames.size := (Array.getElem?_eq_some_iff.mp hg).1
  obtain ⟨r, tg, n1, n2, -⟩ := h.ntag hnn
  cases hn.symm.trans n1
  obtain ⟨-, r1, r2, r3, r4⟩ := n2
  unfold ifPi
  refine wp_ev (a := I.N dn) (by exact r1) (wp_ev (a := I.N bn) (by exact r2) (wp_popS ?_))
  refine wp_callC (N := N) hN (fun hc => H.inf _ _ _ _ _ _ dn g fr1 hc h.dec r3 hg) ?_
  rintro _ s3 hc3 ⟨td, fs3, I3, ty3, ⟨a3, htd, rfl⟩, st3⟩
  refine wp_popS (wp_callC (N := N) hc3 (fun _ => ensure_sortT_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc3) st3.pre.dec htd) ?_)
  rintro _ s4 hc4 ⟨u1, fs4, I4, ty4, ⟨a4, hu1, hu1', rfl⟩, st4⟩
  have st4' := st3.trans st4
  have hg4 := st4'.le.frames g fr1 hg
  rw [Fd_eval hctx]
  refine wp_popS (wp_callC (N := N) hc4 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty4 b s4.mem s4.ffi I4 fs4 (fun v fs' I' => (Evals (lvlOps slot) false dn g fs4 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') (fun _ => by
    show wp (Nm.l_eval C (I.N dn) (I.F g)) _ _ _
    rw [← st4'.ext.N, ← st4'.ext.F g hgl]; exact eval_eng (s := s4.dec) H.ops hV H.ev st4'.pre.dec r3 hg4) ?_)
  rintro _ s5 hc5 ⟨d, fs5, I5, ty5, ⟨⟨a5, hd⟩, rfl⟩, st5⟩
  have st5' := st4'.trans st5
  have hg5 := st5'.le.frames g fr1 hg
  have hgl5 : g < fs5.frames.size := (Array.getElem?_eq_some_iff.mp hg5).1
  obtain ⟨d1, d2⟩ := st5.pre.fdep hgl5
  refine wp_ev (a := nw (fvdOf fs5 g)) (by show ld32 C s5.mem (I.F g <<< (3 : Nat) + 4) = _; rw [← st5'.ext.F g hgl]; exact d1) (wp_popS (wp_callC (N := N) hc5 (fun _ => fresh_wp st5.pre.dec hV d2 hd) ?_))
  rintro _ s6 hc6 ⟨x, fs6, I6, ty6, ⟨a6, hx, rfl⟩, st6⟩
  have st6' := st5'.trans st6
  have hg6 := st6'.le.frames g fr1 hg
  refine wp_popS (wp_callC (N := N) hc6 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty6 b s6.mem s6.ffi I6 fs6 (fun g' fs' I' => (frMake g bn [x] fs6 = .ok (g', fs') ∧ ∃ fr, fs'.frames[g']? = some fr) ∧ y = I'.F g') s') (fun _ => by
    show wp (Nm.l_fr_open C (I.N bn) (I.F g) (I6.V x)) _ _ _
    rw [← st6'.ext.N, ← st6'.ext.F g hgl]; exact fr_open_eng (s := s6.dec) hV st6.pre.dec hg6 r4 hx) ?_)
  rintro _ s7 hc7 ⟨g2, fs7, I7, ty7, ⟨⟨a7, fr2, hg7⟩, rfl⟩, st7⟩
  have st7' := st6'.trans st7
  refine wp_popS (wp_callC (N := N) hc7 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty7 b s7.mem s7.ffi I7 fs7 (fun t fs' I' => Runs (fun i => In i bn g2) fs7 t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s') (fun hc => by
    show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N bn, I7.F g2, 1]) _ _ _
    rw [← st7'.ext.N]; exact H.inf _ _ _ (s7.dec) _ _ bn g2 fr2 hc st7.pre.dec r4 hg7) ?_)
  rintro _ s8 hc8 ⟨tb, fs8, I8, ty8, ⟨a8, htb, rfl⟩, st8⟩
  refine wp_popS (wp_callC (N := N) hc8 (fun _ => ensure_sortT_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc8) st8.pre.dec htb) ?_)
  rintro _ s9 hc9 ⟨u2, fs9, I9, ty9, ⟨a9, hu2, hu2', rfl⟩, st9⟩
  have le49 := ((((st5.le.trans st6.le).trans st7.le).trans st8.le).trans st9.le)
  refine wp_popS (wp_callC (N := N) hc9 (fun _ => lv_imax_eng hV st9.pre.dec (Nat.lt_of_lt_of_le hu1 le49.atoms.nl) hu2) ?_)
  rintro _ s10 hc10 ⟨l, at10, ty10, a10, rfl, hl', hl, st10⟩
  refine wp_popS (wp_callC (N := N) hc10 (fun _ => mk_sort_eng hV st10.pre.dec hl hl') ?_)
  rintro _ s11 hc11 ⟨r, fs11, I11, ty11, ⟨a11, hr, rfl⟩, st11⟩
  exact wp_pure (hQ (.val r) fs11 I11 ty11 s11 hc11 (runs_inferPi a3 a4 a5 a6 a7 a8 a9 a10 a11) hr ((((st7'.trans st8).trans st9).trans st10).trans st11))
theorem runs_inferLet {tn vn bn f : Nat} {tt : T2} {u1 : Nat} {tx : T2} {A x g : Nat} {tb : T2} {fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 fs8 : State} (h1 : Runs (fun k => In k tn f) fs0 tt fs1) (h2 : Runs (fun k => ensureSortT2 (Wh k) tt) fs1 u1 fs2)
    (h3 : Runs (fun k => In k vn f) fs2 tx fs3) (h4 : Evals (lvlOps slot) false tn f fs3 A fs4) (h5 : Runs (fun k => Ck k tx A) fs4 true fs5) (h6 : Evals (lvlOps slot) false vn f fs5 x fs6)
    (h7 : frMake f bn [x] fs6 = .ok (g, fs7)) (h8 : Runs (fun k => In k bn g) fs7 tb fs8) : Runs (fun k => inferLet2 (lvlOps slot) k.1 (Wh k) (In k) (Ck k) tn vn bn f) fs0 tb fs8 := by
  unfold inferLet2
  exact runs_sn (runs_sn ((h1.bind (g := fun k t => ensureSortT2 (Wh k) t) h2).bind (g := fun k _ => _ >>= _) (h3.bind (g := fun k _ => _ >>= _) (runs_ev h4 (runs_chk h5 (runs_ev h6 (runs_lf h7 (runs_sn h8))))))))

set_option maxHeartbeats 4000000 in
/-- **`infer` at a `let`.** -/
theorem ifLet_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hWn : WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (hN : s.clock ≤ N) {n g tn vn bn : Nat} {fr1 : FRec} (hnn : n < nn) (hn : nodeRow fs n = some (.letE tn vn bn)) (hg : fs.frames[g]? = some fr1) {z t fw : W}
    {Q : SR → St σ → Prop} (hQ : ∀ q fs' I' ty' s', s'.clock ≤ N → Runs (fun i => inferLet2 (lvlOps slot) i.1 (Wh i) (In i) (Ck i) tn vn bn g) fs q fs' → TyR I' fs' q →
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' → Q (.norm (tyW I' q :: ifL I n g t fw)) s') :
    wp (ifLet C (z :: ifL I n g t fw)) Q X s := by
  have hV := H.env
  have hXe := h.evc.hX
  obtain rfl : Wh = fun i v => whnf2 (lvlOps slot) (Sx i.1) i.2 v := funext fun i => funext fun v => hWh i v
  have hgl : g < fs.frames.size := (Array.getElem?_eq_some_iff.mp hg).1
  obtain ⟨r, tg, n1, n2, -⟩ := h.ntag hnn
  cases hn.symm.trans n1
  obtain ⟨-, r1, r2, r3, r4, r5, r6⟩ := n2
  -- the callees at this frame, in a later state
  have inf : ∀ {ty' : Gh} {s' : St σ} {I' : IdMap} {fs' : State} {x : Nat}, EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' → x < nn → s'.dec.clock < N →
      wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N x, I.F g, 1]) (fun y s2 => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty' b s'.mem s'.ffi I' fs'
        (fun t fs2 I2 => Runs (fun i => In i x g) fs' t fs2 ∧ TyR I2 fs2 t ∧ y = tyW I2 t) s2) X s'.dec := fun {ty' s' I' fs' x} st hx hc => by
    rw [← st.ext.N, ← st.ext.F g hgl]; exact H.inf _ _ _ s'.dec _ _ x g fr1 hc st.pre.dec hx (st.le.frames g fr1 hg)
  have evl : ∀ {ty' : Gh} {s' : St σ} {I' : IdMap} {fs' : State} {x : Nat}, EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' → x < nn →
      wp (Fd C Nm.prog (nm [101, 118, 97, 108]) [I.N x, I.F g]) (fun y s2 => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty' b s'.mem s'.ffi I' fs'
        (fun v fs2 I2 => (Evals (lvlOps slot) false x g fs' v fs2 ∧ VOK fs2 v) ∧ y = I2.V v) s2) X s'.dec := fun {ty' s' I' fs' x} st hx => by
    rw [Fd_eval hctx, ← st.ext.N, ← st.ext.F g hgl]; exact eval_eng (s := s'.dec) H.ops hV H.ev st.pre.dec hx (st.le.frames g fr1 hg)
  have st0 := EStep.refl h
  unfold ifLet
  refine wp_ev (a := I.N tn) (by exact r1) (wp_ev (a := I.N vn) (by exact r2) (wp_popS ?_))
  refine wp_callC (N := N) hN (fun hc => inf st0 r4 hc) ?_
  rintro _ s3 hc3 ⟨tt, fs3, I3, ty3, ⟨a3, htt, rfl⟩, st3⟩
  have st3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty3 s3 I3 fs3 := st3
  refine wp_popS (wp_seqM (fun vs s4 => ∃ u1 fs4 I4 ty4, vs = tyW I3 tt :: I.N vn :: I.N tn :: z :: ifL I n g t fw ∧ s4.clock ≤ N ∧ Runs (fun k => ensureSortT2 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) tt) fs3 u1 fs4 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty4 s4 I4 fs4) ?_ ?_)
  · refine wp_callC (N := N) hc3 (fun _ => ensure_sortT_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc3) st3.pre.dec htt) ?_
    rintro _ s4 hc4 ⟨u1, fs4, I4, ty4, ⟨a4, -⟩, st4⟩
    exact wp_pure ⟨u1, fs4, I4, ty4, rfl, hc4, a4, st3.trans st4⟩
  rintro _ s4 ⟨u1, fs4, I4, ty4, rfl, hc4, a4, st4⟩
  refine wp_callC (N := N) hc4 (fun hc => inf st4 r5 hc) ?_
  rintro _ s5 hc5 ⟨tx, fs5, I5, ty5, ⟨a5, htx, rfl⟩, st5⟩
  have st5 := st4.trans st5
  refine wp_popS (wp_callC (N := N) hc5 (fun _ => evl st5 r4) ?_)
  rintro _ s6 hc6 ⟨A, fs6, I6, ty6, ⟨⟨a6, hA⟩, rfl⟩, st6⟩
  have st6 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty5 b s5.mem s5.ffi I5 fs5 ty6 s6 I6 fs6 := st6
  obtain ⟨htx6, etx⟩ := htx.step st6
  have st6 := st5.trans st6
  rw [← etx]
  obtain ⟨tg, g1, g2⟩ : ∃ tg, ld8 C s6.mem (tyW I6 tx <<< (5 : Nat) + 20) = some tg ∧ (tg = 10 ↔ ∃ n' f', tx = .lamTy n' f') := by
    cases tx with
    | val v => obtain ⟨tg, g1, g2⟩ := st6.pre.tagLt (v := v) htx6; exact ⟨tg, g1, fun e => absurd e g2, fun ⟨_, _, e⟩ => nomatch e⟩
    | lamTy n' f' => obtain ⟨h0, dn, bn', hl⟩ := id htx6; exact ⟨10, (st6.pre.lmRd h0 hl).tag, fun _ => ⟨n', f', rfl⟩, fun _ => rfl⟩
  refine wp_ev (a := tg) (by exact g1) (wp_popS (wp_seqM (fun vs s7 => ∃ r fs7 I7 ty7, vs = bw r :: I6.V A :: tyW I6 tx :: tyW I3 tt :: I.N vn :: I.N tn :: z :: ifL I n g t fw ∧ s7.clock ≤ N ∧ Runs (fun k => Ck k tx A) fs6 r fs7 ∧
    EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty7 s7 I7 fs7) ?_ ?_))
  · refine wp_ite (fun e => ?_) fun e => ?_
    · obtain ⟨n', f', rfl⟩ := g2.mp e
      refine wp_callC (N := N) hc6 (fun hc => H.cl c ty6 b s6.dec I6 fs6 0 n' f' A hc st6.pre.dec htx6 hA) ?_
      rintro _ s7 hc7 ⟨r, fs7, I7, ty7, ⟨q1, rfl⟩, q2⟩
      exact wp_pure ⟨r, fs7, I7, ty7, rfl, hc7, q1, st6.trans q2⟩
    · cases tx with
      | lamTy n' f' => exact absurd (g2.mpr ⟨n', f', rfl⟩) e
      | val v =>
        refine wp_callC (N := N) hc6 (fun hc => H.cv c ty6 b s6.dec I6 fs6 v A hc st6.pre.dec htx6 hA) ?_
        rintro _ s7 hc7 ⟨r, fs7, I7, ty7, ⟨q1, rfl⟩, q2⟩
        exact wp_pure ⟨r, fs7, I7, ty7, rfl, hc7, H.ckv q1, st6.trans q2⟩
  rintro _ s7 ⟨r, fs7, I7, ty7, rfl, hc7, a7, st7⟩
  refine wp_ite (fun _ => wp_throw (hXe _ _)) fun q => ?_
  obtain rfl : r = true := by cases r with | true => rfl | false => exact absurd rfl q
  refine wp_callC (N := N) hc7 (fun _ => evl st7 r5) ?_
  rintro _ s8 hc8 ⟨x, fs8, I8, ty8, ⟨⟨a8, hx⟩, rfl⟩, st8⟩
  have st8 := st7.trans st8
  have hbn : ld32 C s8.mem (I.N n <<< (4 : Nat) + 8) = some (I.N bn) := by
    obtain ⟨r', _, n1', n2', -⟩ := st8.pre.ntag hnn
    cases (nodeRow_le st8.le hn).symm.trans n1'
    rw [← st8.ext.N]
    exact n2'.2.2.2.1
  refine wp_ev (a := I.N bn) (by exact hbn) (wp_popS (wp_callC (N := N) hc8 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty8 b s8.mem s8.ffi I8 fs8 (fun g' fs' I' => (frMake g bn [x] fs8 = .ok (g', fs') ∧ ∃ fr, fs'.frames[g']? = some fr) ∧ y = I'.F g') s') (fun _ => by
    show wp (Nm.l_fr_open C (I.N bn) (I.F g) (I8.V x)) _ _ _
    rw [← st8.ext.N, ← st8.ext.F g hgl]; exact fr_open_eng (s := s8.dec) hV st8.pre.dec (st8.le.frames g fr1 hg) r6 hx) ?_))
  rintro _ s9 hc9 ⟨g2', fs9, I9, ty9, ⟨⟨a9, fr2, hg9⟩, rfl⟩, st9⟩
  have st9 := st8.trans st9
  refine wp_popS (wp_callC (N := N) hc9 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty9 b s9.mem s9.ffi I9 fs9 (fun t fs' I' => Runs (fun i => In i bn g2') fs9 t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s') (fun hc => by
    show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N bn, I9.F g2', 1]) _ _ _
    rw [← st9.ext.N]; exact H.inf _ _ _ (s9.dec) _ _ bn g2' fr2 hc st9.pre.dec r6 hg9) ?_)
  rintro _ s10 hc10 ⟨tb, fs10, I10, ty10, ⟨a10, htb, rfl⟩, st10⟩
  exact wp_pure (hQ tb fs10 I10 ty10 s10 hc10 (runs_inferLet a3 a4 a5 a6 a7 a8 a9 a10) htb (st9.trans st10))

theorem projType2_fin {γ : Type} (ops : AtomOps) (io : InstOps) (k : Nat) (g2 : Nat → Nat → Nat → K Bool) (wh2 : Nat → K Nat) (fin2 : Nat → K γ) (sn i tp subj : Nat) :
    projType2 ops io k g2 wh2 fin2 sn i tp subj = projType2 ops io k g2 wh2 pure sn i tp subj >>= fin2 := by
  unfold projType2
  rw [kbind_assoc]
  congr 1; funext te
  rw [kbind_assoc]
  congr 1; funext q
  cases q with
  | none => rfl
  | some q =>
    obtain ⟨body, lps, ls, targs⟩ := q
    dsimp only
    simp only [kbind_assoc]
    congr 1; funext hv; congr 1; funext g
    cases g with
    | false => rfl
    | true => dsimp only; simp only [kbind_assoc, kpure_bind]

/-- **`infer_proj`** refuses a subject whose type is a λ-type. -/
theorem infer_proj_lam_wp {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n f : Nat} (ht : TyR I fs (.lamTy n f)) {w1 w2 w4 : W} {Q : W → St σ → Prop} :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 112, 114, 111, 106]) [w1, w2, I.T n f, w4]) Q X s := by
  have hXe := h.evc.hX
  obtain ⟨h0, dn, bn, hn⟩ := ht
  have hR := (h.lmRd h0 hn).tag
  unfold Fd; rw [Nm.F_infer_proj hctx]
  show wp (Nm.l_infer_proj C w1 w2 (I.T n f) w4) _ _ _
  dsimp only [Nm.l_infer_proj, Nm.s_infer_proj]
  rw [Fd_whnf hctx]
  refine wp_retS (wp_call ((?_ : wp (Nm.l_whnf C (I.T n f)) (fun x s' => x = I.T n f ∧ s'.mem = s.mem) X s.dec).imp ?_ fun _ _ _ q => wp_throw q))
  · dsimp only [Nm.l_whnf, Nm.s_whnf]
    exact wp_ev (a := 10) (by exact hR) (wp_retS (wp_seqI (fun _ _ => False) (wp_ite (fun _ => wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd (by decide) q) fun q => absurd (by decide) q) fun _ _ q => q.elim))
  rintro _ s1 ⟨rfl, e1⟩
  have hR1 : ld8 C s1.mem (I.T n f <<< (5 : Nat) + 20) = some 10 := by rw [e1]; exact hR
  refine wp_popS (wp_call ((?_ : wp (Nm.l_head_of C (I.T n f)) (fun x s' => x = I.T n f ∧ s'.mem = s1.mem) X s1.dec).imp ?_ fun _ _ _ q => wp_throw q))
  · dsimp only [Nm.l_head_of, Nm.s_head_of]
    exact wp_ev (a := 10) (by exact hR1) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩)
  rintro _ s2 ⟨rfl, e2⟩
  exact wp_ev (a := 10) (by show ld8 C s2.mem _ = _; rw [e2]; exact hR1) (wp_ite (fun _ => wp_throw (hXe _ _)) fun q => absurd (by decide) q)

variable {cmp : LvlCmp} {Lp : Nat → Nat} {Rl : Nat → W} {Iv : Nat × Nat → Nat → K Nat} {InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)}

/-- The model's projection at the full grade. -/
noncomputable def projFM (slot : Nat → Nat → Nat) (cmp : LvlCmp) (Wh Iv : Nat × Nat → Nat → K Nat) (InN : Nat × Nat → Nat → Nat → K (T2 × Pend2)) (n f : Nat) (k : Nat × Nat) : K (T2 × Pend2) :=
  projN2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (Wh k) (Iv k)) (Wh k) (InN k) n f

theorem runs_projFM {sn i x f n tp subj r : Nat} {fs0 fs1 fs2 fs3 : State} (hn : nodeRow fs0 n = some (.proj sn i x)) (h1 : Runs (fun k => dropN2 (InN k) x f) fs0 (.val tp) fs1) (h2 : Evals (lvlOps slot) false x f fs1 subj fs2)
    (h3 : Runs (fun k => projType2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (Wh k) (Iv k)) (Wh k) pure sn i tp subj) fs2 r fs3) :
    Runs (projFM slot cmp Wh Iv InN n f) fs0 (.val r, none) fs3 := by
  unfold projFM projN2
  refine runs_rd (g := fun s => nodeRow s n) (G := fun k r => match r with
    | some (.proj sn i x) => _
    | _ => K.fail .internal) ?_
  rw [hn]
  unfold noOg2
  refine Runs.bind (a := T2.val r) (fs1 := fs3) ?_ (Runs.pure _ _)
  refine Runs.bind h1 ?_
  dsimp only
  refine runs_ev h2 ?_
  exact (h3.bind (g := fun _ t => pure (T2.val t)) (Runs.pure _ _)).eq fun k => by rw [projType2_fin (fin2 := fun t => pure (T2.val t))]

set_option maxHeartbeats 4000000 in
/-- **`infer` at a projection.** -/
theorem ifProj_wp {Tc : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {ch : W} (H : ChkCtx hctx hD hX slot S T nn Cv (fun i => dropN2 (InN i)) Ck N) (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s)
    (hTc : T.withLsp c = Tc ch) (hTy : TyIn C Tc) (hL : LeqIn C (T.withLsp c)) (hT : CtIn hctx hD hX slot S Lp Rl (T.withLsp c) nn) (hIv : IoPAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Iv nn N)
    (hWn : WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (hN : s.clock ≤ N) {n g sn i x : Nat} {fr1 : FRec} (hnn : n < nn) (hn : nodeRow fs n = some (.proj sn i x)) (hg : fs.frames[g]? = some fr1) {z t fw : W}
    {Q : SR → St σ → Prop} (hQ : ∀ q fs' I' ty' s', s'.clock ≤ N → Runs (projFM slot cmp Wh Iv InN n g) fs (q, none) fs' → TyR I' fs' q →
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' → Q (.norm (tyW I' q :: ifL I n g t fw)) s') :
    wp (ifProj C (z :: ifL I n g t fw)) Q X s := by
  have hV := H.env
  obtain rfl : Wh = fun i v => whnf2 (lvlOps slot) (Sx i.1) i.2 v := funext fun i => funext fun v => hWh i v
  have hgl : g < fs.frames.size := (Array.getElem?_eq_some_iff.mp hg).1
  obtain ⟨r, tg, n1, n2, -⟩ := h.ntag hnn
  cases hn.symm.trans n1
  obtain ⟨-, r1, r2, r3, r5, r6, r7⟩ := n2
  unfold ifProj
  refine wp_ev (a := I.N x) (by exact r2) (wp_popS (wp_callC (N := N) hN (fun hc => H.inf _ _ _ s.dec _ _ x g fr1 hc h.dec r7 hg) ?_))
  rintro _ s3 hc3 ⟨tp, fs3, I3, ty3, ⟨a3, htp, rfl⟩, st3⟩
  have st3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty3 s3 I3 fs3 := st3
  refine wp_popS (wp_callC (N := N) hc3 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3 (fun v fs' I' => (Evals (lvlOps slot) false x g fs3 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') (fun _ => by
    show wp (Fd C Nm.prog (nm [101, 118, 97, 108]) [I.N x, I.F g]) _ _ _
    rw [Fd_eval hctx, ← st3.ext.N, ← st3.ext.F g hgl]; exact eval_eng (s := s3.dec) H.ops hV H.ev st3.pre.dec r7 (st3.le.frames g fr1 hg)) ?_)
  rintro _ s4 hc4 ⟨sb, fs4, I4, ty4, ⟨⟨a4, hsb⟩, rfl⟩, st4⟩
  have st4 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := st4
  obtain ⟨htp4, etp⟩ := htp.step st4
  have st4' := st3.trans st4
  obtain ⟨u1, u3⟩ : ld32 C s4.mem (I.N n <<< (4 : Nat)) = some (nw sn) ∧ ld32 C s4.mem (I.N n <<< (4 : Nat) + 8) = some (nw i) := by
    obtain ⟨r', _, n1', n2', -⟩ := st4'.pre.ntag hnn
    cases (nodeRow_le st4'.le hn).symm.trans n1'
    rw [← st4'.ext.N]
    exact ⟨n2'.2.1, n2'.2.2.2.1⟩
  refine wp_ev (a := nw sn) (by exact u1) (wp_ev (a := nw i) (by exact u3) (wp_popS ?_))
  cases tp with
  | lamTy n' f' =>
    refine wp_callC (N := N) hc4 (Q' := fun _ _ => False) (fun _ => ?_) fun _ _ _ q => q.elim
    show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 112, 114, 111, 106]) [nw sn, nw i, tyW I3 (.lamTy n' f'), I4.V sb]) _ _ _
    rw [← etp]
    exact infer_proj_lam_wp (hctx := hctx) (s := s4.dec) st4.pre.dec htp4
  | val tv =>
    refine wp_callC (N := N) hc4 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty4 b s4.mem s4.ffi I4 fs4 (fun r fs' I' => Runs (fun k => projType2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1
        (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Iv k)) (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) pure sn i tv sb) fs4 r fs' ∧ (NM.L2.rowD fs4 tv).kind ≠ 6 ∧ VOK fs' r ∧ y = I'.V r) s') (fun _ => by
      show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 112, 114, 111, 106]) [nw sn, nw i, tyW I3 (.val tv), I4.V sb]) _ _ _
      rw [← etp]
      have hp4 := st4.pre.dec
      rw [hTc] at hL hT hIv hWn hp4 ⊢
      exact infer_proj_wp (s := s4.dec) hcmp hX1 hV hTy H.ev hL hT hWn hIv (Nat.le_trans (Nat.sub_le _ _) hc4) hp4 r5 r6 htp4 hsb) ?_
    rintro _ s5 hc5 ⟨r, fs5, I5, ty5, ⟨a5, -, hr, rfl⟩, st5⟩
    exact wp_pure (hQ (.val r) fs5 I5 ty5 s5 hc5 (runs_projFM hn a3 a4 a5) hr (st4'.trans st5))
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.ifLam_wp
#print axioms ConPanqueque.Lift.Stores.ifPi_wp
#print axioms ConPanqueque.Lift.Stores.ifLet_wp
#print axioms ConPanqueque.Lift.Stores.ifProj_wp
