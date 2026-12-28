import ConPanqueque.Lift.Trial.InferFull

/-!
# Trial: the walk over the arguments of a spine value (`infer_val_full_x`)

**`ivLoop_wp`**: the loop of `infer_val_full_x` at a `V_APP` row is the model's `walkP2` over the argument values.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State FRec NRec K VOK VRec T2 Pend2 TKey nodeRow WArg valArg walkP2 walkVal2 walkPi2 walkLam2 checkArg2 idChk2 usesVar rowD ensurePi2 whnf2 domM frMake vdOf)

variable {σ : Type}

/-- One argument value of a spine. -/
noncomputable def ivBody (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 8 0 <<< (5 : Nat)))
    fun y =>
    PM.ev (fun s => ld32 C s.mem ((y + x.getD 1 0) <<< (2 : Nat)))
      fun v =>
      PM.popS List.tail
        ((Fd C Nm.prog
              (nm
                [101, 110, 115, 117, 114, 101, 95, 112,
                  105])
              [x.getD 6 0]).call
          (fun w =>
            PM.popS List.tail
              ((Fd C Nm.prog
                    (nm
                      [105, 110, 102, 101, 114, 95, 118,
                        97, 108, 95, 102, 117, 108, 108,
                        95, 120])
                    [v]).call
                (fun w_1 =>
                  PM.popS List.tail
                    ((Fd C Nm.prog
                          (nm
                            [112, 105, 95, 100, 111, 109])
                          [w]).call
                      (fun w_2 =>
                        PM.popS List.tail
                          ((if w_1 ≠ w_2 then
                                PM.ev
                                  (fun s =>
                                    ld32 C s.mem
                                      (v <<< (5 : Nat) + 12))
                                  fun y =>
                                  (Fd C Nm.prog
                                        (nm
                                          [99, 104, 101,
                                            99, 107, 95,
                                            116, 121])
                                        [y, w_1,
                                          w_2]).call
                                    (fun w_3 =>
                                      if w_3 = 0 then
                                        PM.throw
                                          (nm
                                            [69, 114,
                                              114])
                                          4
                                      else
                                        PM.pure
                                          (SR.norm
                                            (w_2 ::
                                              w_1 ::
                                                w ::
                                                  v ::
                                                    x)))
                                    PM.throw
                              else
                                PM.pure
                                  (SR.norm
                                    (w_2 ::
                                      w_1 ::
                                        w ::
                                          v :: x))).seqS
                            fun x =>
                            ((Fd C Nm.prog
                                      (nm
                                        [112, 105, 95, 99,
                                          111, 100, 95,
                                          119, 97, 108,
                                          107])
                                      [x.getD 2 0,
                                        x.getD 3 0,
                                        x.getD 7 0]).call
                                  (fun w =>
                                    PM.pure
                                      (SR.norm
                                        (x.set 10 w)))
                                  PM.throw).seqS
                              fun x =>
                              PM.pure
                                (SR.norm
                                  (x.set 5
                                    (x.getD 5 0 + 1)))))
                      PM.throw))
                PM.throw))
          PM.throw)

/-- The variables of the loop. -/
def vkL (cnt i lsp og o t tg a : W) : List W := [cnt, i, lsp, og, 0, o, t, tg, a]

theorem shl2_add (y z : W) : (y + z) <<< (2 : Nat) = y <<< (2 : Nat) + z <<< (2 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-! ### The model's side -/

/-- The step of the walk at the argument value `a`. -/
def stV (ops : AtomOps) (Wh : Nat × Nat → Nat → K Nat) (In : Nat × Nat → Nat → Nat → K T2) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Ck : Nat × Nat → T2 → Nat → K Bool) (a : Nat) : T2 → Pend2 → Nat × Nat → K (T2 × Pend2)
  | .val t, _, i => walkVal2 ops i.1 (Wh i) (Ck i) (valArg (InP i) a) t fun t p => pure (t, p)
  | .lamTy n f, p, i => walkLam2 ops i.1 (In i) (Ck i) (valArg (InP i) a) n f p fun t p => pure (t, p)

/-- The rest of the walk. -/
def vkM (ops : AtomOps) (Wh : Nat × Nat → Nat → K Nat) (In : Nat × Nat → Nat → Nat → K T2) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Ck : Nat × Nat → T2 → Nat → K Bool) (As : List Nat) (t : T2) (p : Pend2) (i : Nat × Nat) : K (T2 × Pend2) :=
  walkP2 ops i.1 (Wh i) (In i) (Ck i) t p (As.map (valArg (InP i)))

section
variable {ops : AtomOps} {Wh : Nat × Nat → Nat → K Nat} {In : Nat × Nat → Nat → Nat → K T2} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Ck : Nat × Nat → T2 → Nat → K Bool}

theorem vkM_nil (t : T2) (p : Pend2) (i : Nat × Nat) : vkM ops Wh In InP Ck [] t p i = pure (t, p) := by
  unfold vkM; rw [List.map_nil, walkP2]

theorem vkM_cons (a : Nat) (As : List Nat) (t : T2) (p : Pend2) (i : Nat × Nat) :
    vkM ops Wh In InP Ck (a :: As) t p i = stV ops Wh In InP Ck a t p i >>= fun q => vkM ops Wh In InP Ck As q.1 q.2 i := by
  unfold vkM
  rw [List.map_cons]
  cases t with
  | val t =>
    rw [walkP2]; unfold stV walkVal2
    rw [kbind_assoc]
    congr 1; funext w
    rw [walkPi2_eq]
  | lamTy n f =>
    rw [walkP2]; unfold stV
    exact walkLam2_cont ..
end

/-! ### The machine's side -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b og : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp} {N : Nat}
  {Cv : Nat × Nat → Nat → Nat → K Bool} {In : Nat × Nat → Nat → Nat → K T2} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Ck : Nat × Nat → T2 → Nat → K Bool} {Wh : Nat × Nat → Nat → K Nat} {Sx : Nat → NM.L2.Steps}

theorem Fd_check_ty (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [99, 104, 101, 99, 107, 95, 116, 121]) [a0, a1, a2] = Nm.l_check_ty C a0 a1 a2 := by
  unfold Fd; rw [Nm.F_check_ty h]; rfl

/-- **`check_ty`**. -/
theorem check_ty_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {ta : T2} (hta : TyR I fs ta) {d : Nat} (hd : VOK fs d) {w0 : W} :
    wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 116, 121]) [w0, tyW I ta, I.V d]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => Ck i ta d) fs r fs' ∧ x = bw r) s') X s := by
  rw [Fd_check_ty hctx]
  dsimp only [Nm.l_check_ty, Nm.s_check_ty]
  cases ta with
  | val tb =>
    obtain ⟨tg, g1, g2⟩ := h.tagLt hta
    refine wp_ev (a := tg) (by exact g1) (wp_ite (fun q => absurd q g2) fun _ => ?_)
    refine wp_retS (wp_callC (N := N) hN (fun hl => H.cv c ty b s.dec I fs tb d hl h.dec hta hd) ?_)
    rintro _ s1 _ ⟨r, fs1, I1, ty1, ⟨q1, rfl⟩, q2⟩
    exact wp_pure ⟨r, fs1, I1, ty1, ⟨H.ckv q1, rfl⟩, q2⟩
  | lamTy n f =>
    obtain ⟨h0, dn, bn, hn⟩ := id hta
    refine wp_ev (a := 10) (by exact (h.lmRd h0 hn).tag) (wp_ite (fun _ => ?_) fun q => absurd rfl q)
    refine wp_retS (wp_callC (N := N) hN (fun hl => H.cl c ty b s.dec I fs w0 n f d hl h.dec hta hd) ?_)
    rintro _ s1 _ q
    exact wp_pure q

/-- The check of an argument value. -/
theorem valChk_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {a : Nat} (ha : VOK fs a) {ta : T2} (hta : TyR I fs ta) {d : Nat} (hd : VOK fs d)
    {wa wt wd : W} (e1 : wa = I.V a) (e2 : wt = tyW I ta) (e3 : wd = I.V d) {l : List W} :
    wp (if wt ≠ wd then PM.ev (fun s => ld32 C s.mem (wa <<< (5 : Nat) + 12)) fun y => (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 116, 121]) [y, wt, wd]).call
        (fun w_3 => if w_3 = 0 then PM.throw (nm [69, 114, 114]) 4 else PM.pure (SR.norm l)) PM.throw else PM.pure (SR.norm l))
      (normQ fun vs s' => vs = l ∧ s'.clock ≤ N ∧ ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs (fun (_ : Unit) fs' _ => Runs (fun i => checkArg2 (Ck i) (valArg (InP i) a) ta d) fs true fs') s') X s := by
  subst e1 e2 e3
  have hXe := h.evc.hX
  by_cases e : ta = .val d
  · subst e
    refine wp_ite (fun q => absurd rfl q) fun _ => wp_pure ⟨rfl, hN, (), fs, I, ty, ?_, .refl h⟩
    exact (Runs.pure true fs).eq fun i => by unfold checkArg2 idChk2; dsimp only; rw [ite_eq_left rfl]
  refine wp_ite (fun _ => ?_) fun q => absurd (Decidable.not_not.mp q) ?_
  rotate_left
  · cases ta with
    | val tb => exact fun q => e (congrArg T2.val (h.V_inj hta hd q))
    | lamTy n f => exact h.TneV hta.1 hd
  refine wp_ev (a := nw (vdOf fs a)) (by exact (h.vdep ha).1) (wp_callC (N := N) hN (fun hl => check_ty_wp (s := s.dec) H (Nat.le_of_lt hl) h.dec hta hd) ?_)
  rintro _ s1 hc ⟨r, fs1, I1, ty1, ⟨q1, rfl⟩, q2⟩
  refine wp_ite (fun _ => wp_throw (hXe _ _)) fun q => wp_pure ⟨rfl, hc, (), fs1, I1, ty1, ?_, q2⟩
  obtain rfl : r = true := by cases r with | true => rfl | false => exact absurd rfl q
  cases ta with
  | val tb => exact q1.eq fun i => by unfold checkArg2 idChk2; dsimp only; rw [ite_eq_right fun x => e (congrArg T2.val x)]
  | lamTy n f => exact q1.eq fun i => by unfold checkArg2 idChk2 valArg; dsimp only; rw [kpure_bind]

/-- The first half of the step: the argument is typed, the domain made, the two compared. -/
theorem valPre_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hP : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {a : Nat} (ha : VOK fs a) {x wa : W} (ea : wa = I.V a) {Dk : Nat × Nat → K Nat}
    (hDom : ∀ (ty' : Gh) (s' : St σ) (I' : IdMap) (fs' : State), EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      wp (Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [x]) (fun y s2 => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty' b s'.mem s'.ffi I' fs'
        (fun d fs2 I2 => Runs Dk fs' d fs2 ∧ VOK fs2 d ∧ y = I2.V d) s2) X s') {l : List W} {k : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ w1 w2 q d fsa fsb fs2 I2 ty2 s2, s2.clock ≤ N → Runs (fun i => InP i a) fs q fsa → Runs Dk fsa d fsb → Runs (fun i => checkArg2 (Ck i) (valArg (InP i) a) q.1 d) fsb true fs2 →
      EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2 → wp (k (w2 :: w1 :: x :: wa :: l)) (popQ List.tail (popQ List.tail Q)) X s2) :
    wp ((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108, 95, 120]) [wa]).call (fun w_1 =>
      PM.popS List.tail ((Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [x]).call (fun w_2 =>
        PM.popS List.tail ((if w_1 ≠ w_2 then PM.ev (fun s => ld32 C s.mem (wa <<< (5 : Nat) + 12)) fun y => (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 116, 121]) [y, w_1, w_2]).call
          (fun w_3 => if w_3 = 0 then PM.throw (nm [69, 114, 114]) 4 else PM.pure (SR.norm (w_2 :: w_1 :: x :: wa :: l))) PM.throw else PM.pure (SR.norm (w_2 :: w_1 :: x :: wa :: l))).seqS k)) PM.throw)) PM.throw) Q X s := by
  subst ea
  refine wp_callC (N := N) hN (fun hl => hP c ty b s.dec I fs a hl h.dec ha) ?_
  rintro _ s2 hc2 ⟨q, fsa, Ia, tya, ⟨q1, q2, rfl, -⟩, q3⟩
  have q3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs tya s2 Ia fsa := q3
  refine wp_popS (wp_callC (N := N) hc2 (fun _ => hDom tya s2.dec Ia fsa (q3.at rfl rfl)) ?_)
  rintro _ s3 hc3 ⟨d, fsb, Ib, tyb, ⟨u1, u2, rfl⟩, u3⟩
  have u3 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn tya b s2.mem s2.ffi Ia fsa tyb s3 Ib fsb := u3
  have q3b := q3.trans u3
  obtain ⟨v1, v2⟩ := q2.step u3
  refine wp_popS (wp_seqM _ (valChk_wp (InP := InP) H hc3 q3b.pre ⟨ha.1, q3b.le.vlt ha.2⟩ v1 u2 (q3b.ext.V a ha.2).symm v2.symm rfl) ?_)
  rintro _ s4 ⟨rfl, hc4, -, fs2, I2, ty2, w1, w2⟩
  exact hk _ _ q d fsa fsb fs2 I2 ty2 s4 hc4 q1 u1 w1 (q3b.trans w2)

/-- What a value argument runs. -/
theorem runs_valTy {a : Nat} {q : T2 × Pend2} {fs1 : State} (h : Runs (fun i => InP i a) fs q fs1) : Runs (fun i => (valArg (InP i) a).ty) fs q.1 fs1 :=
  (h.bind (g := fun _ p => pure p.1) (Runs.pure q.1 _)).eq fun _ => rfl

set_option maxHeartbeats 4000000 in
/-- **A step of the loop.** -/
theorem ivBody_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hP : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N)
    (hWn : ∀ c, WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hSu : SubIn C T) (hF : LspFree T) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (ho : OgOK og b) {v hd : Nat} {as : List Nat} (hv : VOK fs v) (hr : fs.vals[v]? = some (.app hd as)) {j a : Nat} (hj : as[j]? = some a)
    {t : T2} {p : Pend2} (ht : TyR I fs t) (hO : OgAt C s.mem I fs c.n og t p) {cnt lsp o tg : W} :
    wp (ivBody C (vkL cnt (nw j) lsp og o (tyW I t) tg (I.V v))) (normQ fun vs s2 => ∃ y, vs = vkL cnt (nw (j + 1)) lsp og o y tg (I.V v) ∧ s2.clock ≤ N ∧
      WRes hctx hD hX slot S T nn ty og b s.mem s.ffi I fs c (stV (lvlOps slot) Wh In InP Ck a t p) y s2) X s := by
  have o1 := ho.al; have o2 := ho.lo; have o3 := ho.hi; have o4 := h.top.hi
  have osb : SSBn = 143881404416 := rfl
  have ose : SSE = 148176367616 := rfl
  obtain ⟨w, w', g1, -, -, g4, g5, g6⟩ := h.args hv.1 hr
  have hjl : j < as.length := (List.getElem?_eq_some_iff.mp hj).1
  have ha : VOK fs a := by obtain ⟨q1, q2⟩ := (h.wf.rows v _ hr).1.2 a (List.mem_of_getElem? hj); exact ⟨q1, Nat.lt_trans q2 hv.2⟩
  have hrd : ld32 C s.mem ((w + nw j) <<< (2 : Nat)) = some (I.V a) := by
    rw [shl2_add, slot4_shift, nw_toNat (by omega)]
    exact g4.rd j (I.V a) (by rw [List.getElem?_map, hj]; rfl)
  have ej : nw j + 1 = nw (j + 1) := (BitVec.ofNat_add _ _).symm
  unfold ivBody
  refine wp_ev (a := w) (by exact g1) (wp_ev (a := I.V a) (by exact hrd) ?_)
  cases t with
  | val tv =>
    refine wp_popS (wp_callC (N := N) hN (fun hl => ensure_pi_wp (s := s.dec) hctx (hWn c) hWh (Nat.le_of_lt hl) h.dec ht) ?_)
    rintro _ s1 hc1 ⟨u, fs1, I1, ty1, ⟨r1, hu, ⟨pn, pf, hru⟩, rfl⟩, st1⟩
    have st1 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
    have h1 := st1.pre
    obtain ⟨pd, pb, hnp⟩ : ∃ pd pb, nodeRow fs1 pn = some (.pi pd pb) := by
      obtain ⟨⟨e, pd, pb, he, her⟩, -⟩ := h1.wf.rows u _ hru
      exact ⟨pd, pb, by unfold nodeRow; rw [he]; exact congrArg some her⟩
    refine wp_popS (valPre_wp (Dk := fun i => K.lift (domM (lvlOps slot) i.1 (.val u) pd pf)) H hP hc1 h1 ⟨ha.1, st1.le.vlt ha.2⟩ (st1.ext.V a ha.2).symm (fun ty' s' I' fs' st => ?_) ?_)
    · have hw' : VOK fs' u := ⟨hu.1, st.le.vlt hu.2⟩
      have hr' := st.le.vals u _ hru
      have q := pi_dom_wp hctx H.ops H.env H.ev st.pre hw' hr' (st.pre.piRdOf hw' hr' (nodeRow_le st.le hnp))
      rw [st.ext.V u hu.2] at q; exact q
    intro w1 w2 q d fsa fsb fs2 I2 ty2 s2 hc2 run1 run2 run3 st2
    have st02 := st1.trans st2
    have hu2 : VOK fs2 u := ⟨hu.1, st2.le.vlt hu.2⟩
    rw [Fd_pi_cod_walk hctx]
    refine wp_seqS (wp_callC (N := N) hc2 (Q' := fun y s4 => WRes hctx hD hX slot S T nn ty2 og b s2.mem s2.ffi I2 fs2 c
      (fun i => (K.lift (frMake pf pb [a]) >>= fun f2 => K.hook (NM.L2.eval (lvlOps slot) true i.1 pb f2)) >>= fun c => pure (T2.val c, none)) y s4) (fun _ => by
      show wp (Nm.l_pi_cod_walk C (I1.V u) (I.V a) og) _ _ _
      rw [← st2.ext.V u hu.2]
      exact pi_cod_walk_pi_wp (s := St.dec _) H.ops H.env hG H.ev st2.pre.dec ho hu2 (st2.le.vals u _ hru) (nodeRow_le st2.le hnp) (.inl ⟨⟨ha.1, st02.le.vlt ha.2⟩, (st02.ext.V a ha.2).symm⟩)) ?_)
    rintro y s4 hc4 hW
    refine wp_pure (wp_pure ⟨y, by show vkL _ (nw j + 1) _ _ _ _ _ _ = _; rw [ej], hc4, hW.pre ho h st02 fun r fs' q' => ?_⟩)
    refine (runs_ensPi r1 hru).bind (g := fun i w => walkPi2 (lvlOps slot) i.1 (Ck i) (valArg (InP i) a) w fun t p => pure (t, p)) ?_
    unfold walkPi2
    refine runs_rd (g := fun s => rowD s u) (G := fun i r => match r with
      | .pi pn pf => _
      | _ => K.fail .internal) ?_
    rw [NM.L2.rowD_of hru]
    refine runs_rd (g := fun s => nodeRow s pn) (G := fun i nr => match nr with
      | some (.pi pd pb) => _
      | _ => K.fail .internal) ?_
    rw [hnp]
    refine runs_sn ((runs_valTy run1).bind (g := fun i Ta => _ >>= _) (run2.bind (g := fun i d => _ >>= _) (runs_chk run3 ?_)))
    refine runs_rd (g := fun s => usesVar s pb) (G := fun i u => _ >>= _) (Runs.bind (a := a) (fs1 := fs2) (g := fun i va => _ >>= _) ?_ ?_)
    · exact (Runs.pure a fs2).eq fun i => by unfold valArg; dsimp only; rw [ite_self]
    refine q'.eq fun i => ?_
    simp only [kbind_assoc]
  | lamTy n f0 =>
    have h0 : I.T n f0 ≠ 0 := ht.1
    obtain ⟨-, dn, bn, hn⟩ := id ht
    have hn : nodeRow fs n = some (.lam dn bn) := hn
    have hR := h.lmRd h0 hn
    refine wp_popS (wp_callC (N := N) hN (fun _ => ensure_pi_id_wp (s := s.dec) hctx hR.tag (.inr rfl)) ?_)
    rintro _ s1 hc1 ⟨rfl, e1, e2⟩
    have st1 := (EStep.refl h).at (s' := s1) e1 e2
    refine wp_popS (valPre_wp (Dk := fun i => K.lift (domM (lvlOps slot) i.1 (.lamTy n f0) dn f0)) H hP hc1 st1.pre ha rfl (fun ty' s' I' fs' st => ?_) ?_)
    · have eT := st.ext.T n f0 h0
      have q := pi_dom_lam_wp hctx H.ops H.env H.ev st.pre (st.pre.lmRd (by rw [eT]; exact h0) (nodeRow_le st.le hn))
      rw [eT] at q; exact q
    intro w1 w2 q d fsa fsb fs2 I2 ty2 s2 hc2 run1 run2 run3 st2
    have st02 := st1.trans st2
    have eT2 := st02.ext.T n f0 h0
    have hO2 : OgAt C s2.mem I2 fs2 c.n og (.lamTy n f0) p := hO.keep st02.ext st02.le h.tab.2 st02.pre.tab.2 (.refl _) (fun q q1 q2 q3 => st02.keep q (by omega) q1 (by omega)) o1 (by omega)
    rw [Fd_pi_cod_walk hctx]
    refine wp_seqS (wp_callC (N := N) hc2 (Q' := fun y s4 => WRes hctx hD hX slot S T nn ty2 og b s2.mem s2.ffi I2 fs2 c (fun i => codLam2 (lvlOps slot) i.1 (In i) n dn bn f0 p a) y s4) (fun hl => by
      show wp (Nm.l_pi_cod_walk C (I.T n f0) (I.V a) og) _ _ _
      rw [← eT2, ← st02.ext.V a ha.2]
      exact pi_cod_walk_lam_wp (s := St.dec _) H.ops H.env hSu hF hG H.ev H.inf (Nat.le_of_lt hl) st02.pre.dec ho (by rw [eT2]; exact h0) (nodeRow_le st02.le hn) hO2 ⟨ha.1, st02.le.vlt ha.2⟩) ?_)
    rintro y s4 hc4 hW
    refine wp_pure (wp_pure ⟨y, by show vkL _ (nw j + 1) _ _ _ _ _ _ = _; rw [ej], hc4, hW.pre ho h st02 fun r fs' q' => ?_⟩)
    refine Runs.eq ?_ fun i => congrFun (walkLam2_eq (lvlOps slot) i.1 (In i) (Ck i) (valArg (InP i) a) n f0 p fun t p => pure (t, p)) fs
    refine runs_rd (g := fun s => nodeRow s n) (G := fun i nr => match nr with
      | some (.lam dn bn) => _
      | _ => K.fail .internal) ?_
    rw [hn]
    refine runs_sn ((runs_valTy run1).bind (g := fun i Ta => _ >>= _) (run2.bind (g := fun i d => _ >>= _) (runs_chk run3 (Runs.bind (a := a) (fs1 := fs2) (g := fun i va => _ >>= _) (Runs.pure a fs2) ?_))))
    exact q'.bind (g := fun _ p => pure (p.1, p.2)) (Runs.pure _ _)

/-- **The loop over the arguments.** -/
theorem ivLoop_wp (H : ChkCtx hctx hD hX slot S T nn Cv In Ck N) (hP : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N)
    (hWn : ∀ c, WnAt (lvlSvc hctx hD hX slot S) (T.withLsp c) Sx nn N) (hWh : ∀ i v, Wh i v = whnf2 (lvlOps slot) (Sx i.1) i.2 v)
    (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hSu : SubIn C T) (hF : LspFree T) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) (ho : OgOK og b) {v hd : Nat} {as : List Nat} (hv : VOK fs v) (hr : fs.vals[v]? = some (.app hd as))
    {t : T2} {p : Pend2} (ht : TyR I fs t) (hO : OgAt C s.mem I fs c.n og t p) {lsp o tg : W} {Q : SR → St σ → Prop}
    (hQ : ∀ y s2, s2.clock ≤ N → WRes hctx hD hX slot S T nn ty og b s.mem s.ffi I fs c (vkM (lvlOps slot) Wh In InP Ck as t p) y s2 → Q (.norm (vkL (nw as.length) (nw as.length) lsp og o y tg (I.V v))) s2) :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (ivBody C) (vkL (nw as.length) 0 lsp og o (tyW I t) tg (I.V v))) Q X s := by
  obtain ⟨w, w', -, -, -, -, g5, g6⟩ := h.args hv.1 hr
  refine wp_while (fun vs s2 => ∃ j y t1 p1 fs1 I1 ty1 c1, vs = vkL (nw as.length) (nw j) lsp og o y tg (I.V v) ∧ j ≤ as.length ∧ s2.clock ≤ N ∧
      Goes (vkM (lvlOps slot) Wh In InP Ck as t p) fs (vkM (lvlOps slot) Wh In InP Ck (as.drop j) t1 p1) fs1 ∧ TyR I1 fs1 t1 ∧ y = tyW I1 t1 ∧ c.Le c1 ∧ OgAt C s2.mem I1 fs1 c1.n og t1 p1 ∧
      OMid (lvlSvc hctx hD hX slot S) (T.withLsp c1) nn ty og b s.mem s.ffi I fs ty1 s2 I1 fs1) ?_
    ⟨0, _, t, p, fs, I, ty, c, rfl, Nat.zero_le _, hN, fun _ _ q => q, ht, rfl, .refl _, hO, .refl h ho⟩
  rintro _ s2 ⟨j, y, t1, p1, fs1, I1, ty1, c1, rfl, hj, hc, hgo, ht1, rfl, hle, hO1, hm⟩
  refine ⟨if nw j < nw as.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have q : ¬ nw j < nw as.length := fun e => by rw [ite_eq_left e] at q; exact absurd q (by decide)
    rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    obtain rfl : j = as.length := by omega
    refine hQ _ s2 hc ⟨t1, p1, fs1, I1, ty1, c1, hgo _ _ ?_, ht1, rfl, hle, hO1, hm⟩
    rw [List.drop_length]
    exact (Runs.pure (t1, p1) fs1).eq fun i => congrFun (vkM_nil (ops := lvlOps slot) t1 p1 i) fs1
  · have q : nw j < nw as.length := Decidable.byContradiction fun e => q (ite_eq_right e)
    rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
    have hget := List.getElem?_eq_getElem q
    have hdrop : as.drop j = as[j] :: as.drop (j + 1) := List.drop_eq_getElem_cons q
    have hv1 : VOK fs1 v := ⟨hv.1, hm.mid.le.vlt hv.2⟩
    have B := ivBody_wp (s := s2.dec) (cnt := nw as.length) (lsp := lsp) (o := o) (tg := tg) (Wh := Wh) H hP hWn hWh hG hSu hF (Nat.le_trans (Nat.sub_le _ _) hc) hm.mid.pre.dec ho hv1 (hm.mid.le.vals v _ hr) hget ht1 hO1
    rw [hm.mid.ext.V v hv.2] at B
    refine B.imp ?_ fun _ _ _ x => x
    rintro r s3 q3
    cases r with
    | norm vs =>
      obtain ⟨y, rfl, hc3, t2, p2, fs2, I2, ty2, c2, a1, a2, a3, a4, a5, a6⟩ := q3
      refine ⟨j + 1, y, t2, p2, fs2, I2, ty2, c2, rfl, q, hc3, fun r fs' hr' => hgo r fs' ?_, a2, a3, hle.trans a4, a5, hm.trans a6⟩
      rw [hdrop]
      refine (a1.bind (g := fun i q => vkM (lvlOps slot) Wh In InP Ck (as.drop (j + 1)) q.1 q.2 i) hr').eq fun i => ?_
      rw [vkM_cons]
    | _ => exact q3.elim
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.ivLoop_wp
