import ConPanqueque.Lift.Trial.EngTop
import ConPanqueque.NM.L2.Record

/-!
# Trial: the check of one theorem or definition

**`rec_wp`**: from the invariant of the engine, `nm_check` behind `nm_boundary` returns only if the model's record check `engineRecord2` answers `true`. Everything else it does is
throw.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

variable {σ : Type}

/-! ### The model's -/

/-- Equal, once the first part has run, is enough. -/
theorem Runs.bindEv {α β : Type} {k : Nat × Nat → K α} {g : Nat × Nat → α → K β} {k' : Nat × Nat → K β} {fs fs1 fs2 : State} {a : α} {c : β} (h : Runs k fs a fs1)
    (h2 : Runs (fun i => g i a) fs1 c fs2) (N0 : Nat) (e : ∀ i : Nat × Nat, N0 ≤ i.1 → N0 ≤ i.2 → ∀ L seg, k i fs L = .ok a fs1 seg → k' i fs L = (k i >>= g i) fs L) :
    Runs k' fs c fs2 := by
  obtain ⟨N, seg, l, hl, h⟩ := h
  obtain ⟨N', seg', l', hl', h2⟩ := h2
  refine ⟨max N0 (max N N'), seg ++ seg', l ++ l', by rw [List.length_append, hl, hl', NM.L2.mcount_append], fun i h1 h3 t => ?_⟩
  have q := h i (by omega) (by omega) (l' ++ t)
  rw [List.append_assoc]
  refine (e i (by omega) (by omega) _ _ q).trans ?_
  show NM.L2.K.bind (k i) (g i) fs _ = _
  unfold NM.L2.K.bind
  rw [q]
  dsimp only
  rw [← hl, List.drop_left]
  have q : g i a fs1 (l' ++ t) = _ := h2 i (by omega) (by omega) t
  rw [q]

/-- `ensure_sort`, then the sort's level, is `whnf`, then the row. -/
theorem ens_wh {wh2 : Nat → K Nat} {t l : Nat} {fs fs' : State} {seg : List NM.L2.Snap} {L : List NM.L2.Hint} {F : Nat → Atoms → K Bool} (hs : ∀ l, rowD fs t = .sort l → ∀ L, wh2 t fs L = .ok t fs [])
    (h : ensureSort2 wh2 t fs L = .ok l fs' seg) :
    (wh2 t >>= fun w => K.read (fun s => (rowD s w, s.atoms)) >>= fun q => sortSel2 q.1 (fun l => F l q.2) (pure false)) fs L =
      (ensureSort2 wh2 t >>= fun l => K.read (fun s => s.atoms) >>= fun a => F l a) fs L := by
  rw [bind_at (ensureSort2 wh2 t)]
  unfold NM.L2.K.bind
  rw [h]
  simp only [read_bind]
  unfold ensureSort2 at h
  rw [read_bind] at h
  have gen : (wh2 t >>= fun w => K.read (fun s => rowD s w) >>= fun r' => match r' with
      | .sort l => pure l
      | _ => K.fail .internal) fs L = .ok l fs' seg →
      (wh2 t >>= fun w => K.read (fun s => (rowD s w, s.atoms)) >>= fun q => sortSel2 q.1 (fun l => F l q.2) (pure false)) fs L =
        (match F l fs'.atoms fs' (L.drop (NM.L2.mcount seg)) with
          | .ok b s2 seg2 => .ok b s2 (seg ++ seg2)
          | .out s2 seg2 => .out s2 (seg ++ seg2)
          | .err e => .err e) := by
    intro h
    rw [bind_at] at h ⊢
    unfold NM.L2.K.bind at h ⊢
    cases hw : wh2 t fs L with
    | out s1 g1 => rw [hw] at h; exact nomatch h
    | err e => rw [hw] at h; exact nomatch h
    | ok w s1 g1 =>
      rw [hw] at h
      simp only [read_bind] at h ⊢
      cases hr : rowD s1 w with
      | sort l1 =>
        rw [hr] at h
        have h : Res.ok l1 s1 (g1 ++ []) = Res.ok l fs' seg := h
        injection h with e1 e2 e3
        subst e1 e2 e3
        simp only [List.append_nil]
        rw [show sortSel2 (VRec.sort l1) (fun l => F l s1.atoms) (pure false) = F l1 s1.atoms from rfl]
        cases F l1 s1.atoms s1 (L.drop (NM.L2.mcount g1)) <;> rfl
      | _ => rw [hr] at h; exact nomatch h
  cases hr : rowD fs t with
  | sort l0 =>
    rw [hr] at h
    have h : Res.ok l0 fs [] = Res.ok l fs' seg := h
    injection h with e1 e2 e3
    subst e1 e2 e3
    rw [bind_at]; unfold NM.L2.K.bind
    rw [hs _ hr L]
    simp only [read_bind, hr]
    rw [show sortSel2 (VRec.sort l0) (fun l => F l fs.atoms) (pure false) = F l0 fs.atoms from rfl]
  | pi _ _ => rw [hr] at h; exact nomatch h
  | _ => rw [hr] at h; exact (gen h).trans (by cases F l fs'.atoms fs' (L.drop (NM.L2.mcount seg)) <;> rfl)

/-- What comes behind the sort. -/
def recTail (ops : AtomOps) (cmp : LvlCmp) (inf2 : Nat → Nat → K (T2 × Pend2)) (chk2 : T2 → Nat → K Bool) (k tn vn f0 : Nat) (isThm : Bool) (l : Nat) (a : Atoms) : K Bool :=
  if isThm = true ∧ cmp.zero a l = false then pure false
  else K.lift (eval ops false k tn f0) >>= fun dt => dropN2 inf2 vn f0 >>= fun Tv => chk2 Tv dt

theorem runs_record {ops : AtomOps} {cmp : LvlCmp} {In : Nat × Nat → Nat → Nat → K (T2 × Pend2)} {Wh : Nat × Nat → Nat → K Nat} {Ck : Nat × Nat → T2 → Nat → K Bool} {tn vn f0 t l d : Nat} {isThm r : Bool}
    {Tv : T2} {fs fs1 fs2 fs3 fs4 fs5 fs6 : State} (hW0 : ∀ l, rowD fs2 t = .sort l → ∃ N, ∀ i : Nat × Nat, N ≤ i.1 → N ≤ i.2 → ∀ L, Wh i t fs2 L = .ok t fs2 [])
    (h1 : rootF0 fs = .ok (f0, fs1)) (h2 : Runs (fun i => dropN2 (In i) tn f0) fs1 (.val t) fs2) (h3 : Runs (fun i => ensureSort2 (Wh i) t) fs2 l fs3)
    (hz : isThm = true → cmp.zero fs3.atoms l = true) (h4 : Evals ops false tn f0 fs3 d fs4) (h5 : Runs (fun i => dropN2 (In i) vn f0) fs4 Tv fs5) (h6 : Runs (fun i => Ck i Tv d) fs5 r fs6) :
    Runs (fun i => engineRecord2 ops cmp i.1 (In i) (Wh i) (Ck i) tn vn isThm) fs r fs6 := by
  unfold engineRecord2
  refine runs_lf h1 (h2.bind (g := fun i TT => match TT with
      | .lamTy _ _ => K.fail .internal
      | .val t => Wh i t >>= fun w => K.read (fun s => (rowD s w, s.atoms)) >>= fun q => sortSel2 q.1 (fun l => recTail ops cmp (In i) (Ck i) i.1 tn vn f0 isThm l q.2) (pure false)) ?_)
  have tl : Runs (fun i => K.read (fun s => s.atoms) >>= fun a => recTail ops cmp (In i) (Ck i) i.1 tn vn f0 isThm l a) fs3 r fs6 := by
    refine runs_rd ?_
    have hc : ¬ (isThm = true ∧ cmp.zero fs3.atoms l = false) := fun ⟨q1, q2⟩ => by rw [hz q1] at q2; exact nomatch q2
    refine Runs.eq (k := fun i => K.lift (eval ops false i.1 tn f0) >>= fun dt => dropN2 (In i) vn f0 >>= fun Tv => Ck i Tv dt) (runs_ev h4 (h5.bind (g := fun i Tv => Ck i Tv d) h6)) fun i => ?_
    unfold recTail; rw [ite_eq_right hc]
  by_cases hs : ∃ l, rowD fs2 t = .sort l
  · obtain ⟨l0, hs⟩ := hs
    obtain ⟨N4, hw⟩ := hW0 l0 hs
    exact h3.bindEv (g := fun i l => K.read (fun s => s.atoms) >>= fun a => recTail ops cmp (In i) (Ck i) i.1 tn vn f0 isThm l a) tl N4 fun i i1 i2 L sg q => ens_wh (F := fun l a => recTail ops cmp (In i) (Ck i) i.1 tn vn f0 isThm l a) (fun _ _ => hw i i1 i2) q
  · exact h3.bindEv (g := fun i l => K.read (fun s => s.atoms) >>= fun a => recTail ops cmp (In i) (Ck i) i.1 tn vn f0 isThm l a) tl 0 fun i i1 i2 L sg q => ens_wh (F := fun l a => recTail ops cmp (In i) (Ck i) i.1 tn vn f0 isThm l a) (fun l q => absurd ⟨l, q⟩ hs) q

section
variable (slot : Nat → Nat → Nat) (cmp : LvlCmp)
/-- **The record check at a level of the tower.** -/
noncomputable def towRec (tn vn : Nat) (isThm : Bool) (i : Nat × Nat) : K Bool := engineRecord2 (lvlOps slot) cmp i.1 (towF slot cmp i) (towWh slot cmp i) (towCk slot cmp (i.1, i.2 + 1)) tn vn isThm
end

/-! ### The program's -/

/-- `nm_check` behind its stores. -/
noncomputable def recBody (C : Ctx) (x : List W) : PM σ SR :=
  (Nm.l_fr_root C 0).call (fun w => PM.popS List.tail
    ((Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [x.getD 1 0, w, 1]).call (fun w_1 => PM.popS List.tail
      ((Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 115, 111, 114, 116]) [w_1]).call (fun w_2 => PM.popS List.tail
        ((if x.getD 3 0 = 3 then (Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [w_2, 0]).call
            (fun w_3 => if w_3 = 0 then PM.throw (nm [69, 114, 114]) 13 else PM.pure (SR.norm (w_2 :: w_1 :: w :: x))) PM.throw
          else PM.pure (SR.norm (w_2 :: w_1 :: w :: x))).seqS fun x =>
          (Fd C Nm.prog (nm [101, 118, 97, 108]) [x.getD 4 0, x.getD 2 0]).call (fun w => PM.popS List.tail
            ((Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [x.getD 5 0, x.getD 2 0, 1]).call (fun w_3 => PM.ev (fun s => ld8 C s.mem (w_3 <<< (5 : Nat) + 20)) fun v => PM.popS (fun vs => vs.tail.tail)
              ((if v = 10 then (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 108, 97, 109]) [0, w_3, w]).call (fun w_4 => PM.pure (SR.norm (w_4 :: w_3 :: w :: x))) PM.throw
                else (Fd C Nm.prog (nm [99, 111, 110, 118]) [w_3, w]).call (fun w_4 => PM.pure (SR.norm (w_4 :: w_3 :: w :: x))) PM.throw).seqS fun x =>
                if x.getD 0 0 = 0 then PM.throw (nm [69, 114, 114]) (x.getD 6 0) else PM.pure (SR.retv 0))) PM.throw)) PM.throw)) PM.throw)) PM.throw)) PM.throw

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp} {ι : Type}
  {Tf : ι → List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Tw : ι → W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {N : Nat}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp}

set_option maxHeartbeats 4000000 in
/-- **The check of a record**, from the invariant of the engine. -/
theorem recBody_wp (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf Tw nn) (K : CvK hctx hD hX slot S cmp Tw nn N) (i : ι) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty b s I fs) {tn vn : Nat} (ht : tn < nn) (hv : vn < nn) {c0 kd : W} :
    wp (recBody C [c0, I.N tn, I.N vn, kd]) (retQ fun _ s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty b s.mem s.ffi I fs
      (fun (_ : Unit) fs' _ => Runs (towRec slot cmp tn vn (decide (kd = 3))) fs true fs') s') X s := by
  have hV := H.env
  have G := K.chk H i
  have hXe := h.evc.hX
  have hWn : WnAt (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) (towSx (lvlOps slot) (lvlInst slot) litOps lvlLo cmp) nn N := (K.r i c 0 (.inl rfl)).2
  unfold recBody
  refine wp_callC (N := N) hN (fun _ => fr_root_wp (i := 0) (s := s.dec) hV h.dec (by decide) h.wf.atoms.nin) ?_
  rintro _ s1 hc1 ⟨f0, fs1, I1, ty1, ⟨a1, rfl, hf1⟩, st1⟩
  refine wp_popS (wp_callC (N := N) hc1 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty1 b s1.mem s1.ffi I1 fs1 (fun t fs' I' => Runs (fun i => dropN2 (towF slot cmp i) tn f0) fs1 t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s')
    (fun hl => by
      show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N tn, I1.F f0, 1]) _ _ _
      rw [← st1.ext.N]; exact G.inf c _ _ _ _ _ tn f0 _ hl st1.pre.dec ht hf1) ?_)
  rintro _ s2 hc2 ⟨t, fs2, I2, ty2, ⟨a2, htR, rfl⟩, st2⟩
  refine wp_popS (wp_callC (N := N) hc2 (fun _ => ensure_sortT_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc2) st2.pre.dec htR) ?_)
  rintro _ s3 hc3 ⟨l, fs3, I3, ty3, ⟨a3, hl1, -, rfl⟩, st3⟩
  obtain ⟨t, rfl⟩ : ∃ v, t = .val v := by
    cases t with
    | val v => exact ⟨v, rfl⟩
    | lamTy _ _ => obtain ⟨M, _, _, _, q⟩ := a3; exact nomatch q (M, M) (Nat.le_refl _) (Nat.le_refl _) []
  have st3' := (st1.trans st2).trans st3
  refine wp_popS (wp_seqM (fun vs s4 => ∃ I4 ty4, vs = [nw l, tyW I2 (.val t), I1.F f0, c0, I.N tn, I.N vn, kd] ∧ s4.clock ≤ N ∧ (decide (kd = 3) = true → cmp.zero fs3.atoms l = true) ∧
    EStep (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty b s.mem s.ffi I fs ty4 s4 I4 fs3 ∧ I4.F f0 = I1.F f0) (wp_ite (fun q => ?_) fun q => ?_) ?_)
  · refine wp_callC (N := N) hc3 (fun _ => lvZAt_of hV (H.leq i 0 c) H.cmpOK _ _ (s3.dec) _ _ l st3.pre.dec hl1) ?_
    rintro _ s4 hc4 ⟨q, _, I4, ty4, ⟨rfl, a4, rfl⟩, st4⟩
    refine wp_ite (fun _ => wp_throw (hXe _ _)) fun e => wp_pure ⟨I4, ty4, rfl, hc4, fun _ => ?_, st3'.trans st4, ?_⟩
    · rw [← a4]; cases q with
      | true => rfl
      | false => exact absurd rfl e
    · have e1 := (Array.getElem?_eq_some_iff.mp hf1).1
      exact ((st2.trans st3).trans st4).ext.F f0 e1
  · exact wp_pure ⟨I3, ty3, rfl, hc3, fun e => absurd (of_decide_eq_true e) q, st3', (st2.trans st3).ext.F f0 (Array.getElem?_eq_some_iff.mp hf1).1⟩
  rintro _ s4 ⟨I4, ty4, rfl, hc4, a4, st4, eF⟩
  have hf4 := st3.le.frames f0 _ (st2.le.frames f0 _ hf1)
  rw [Fd_eval hctx]
  refine wp_callC (N := N) hc4 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty4 b s4.mem s4.ffi I4 fs3 (fun v fs' I' => (Evals (lvlOps slot) false tn f0 fs3 v fs' ∧ VOK fs' v) ∧ y = I'.V v) s') (fun _ => by
    show wp (Nm.l_eval C (I.N tn) (I1.F f0)) _ _ _
    rw [← st4.ext.N, ← eF]; exact eval_eng (s := s4.dec) G.ops hV G.ev st4.pre.dec ht hf4) ?_
  rintro _ s5 hc5 ⟨d, fs5, I5, ty5, ⟨⟨a5, hd⟩, rfl⟩, st5⟩
  have hf5 := st5.le.frames f0 _ hf4
  have st5' := st4.trans st5
  have eF5 : I5.F f0 = I1.F f0 := (st5.ext.F f0 (Array.getElem?_eq_some_iff.mp hf4).1).trans eF
  refine wp_popS (wp_callC (N := N) hc5 (Q' := fun y s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty5 b s5.mem s5.ffi I5 fs5 (fun t fs' I' => Runs (fun i => dropN2 (towF slot cmp i) vn f0) fs5 t fs' ∧ TyR I' fs' t ∧ y = tyW I' t) s')
    (fun hl => by
      show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N vn, I1.F f0, 1]) _ _ _
      rw [← st5'.ext.N, ← eF5]; exact G.inf c _ _ _ _ _ vn f0 _ hl st5.pre.dec hv hf5) ?_)
  rintro _ s6 hc6 ⟨Tv, fs6, I6, ty6, ⟨a6, hTv, rfl⟩, st6⟩
  have hd6 : VOK fs6 d := ⟨hd.1, Nat.lt_of_lt_of_le hd.2 st6.grow.vals⟩
  have eD : I6.V d = I5.V d := st6.ext.V d hd.2
  have hW : ∀ l, rowD fs2 t = .sort l → ∃ N, ∀ i : Nat × Nat, N ≤ i.1 → N ≤ i.2 → ∀ L, towWh slot cmp i t fs2 L = .ok t fs2 [] := fun l e => by
    refine ⟨1, fun i _ i2 L => ?_⟩
    obtain ⟨k, n⟩ := i
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 1 ≤ n := i2; omega⟩
    show whnf2 _ _ (n + 1) t fs2 _ = _
    rw [whnf2, read_bind]
    simp only [e]; rfl
  have fin : ∀ {fs7}, Runs (fun i => towCk slot cmp i Tv d) fs6 true fs7 → Runs (towRec slot cmp tn vn (decide (kd = 3))) fs true fs7 := fun q =>
    runs_record hW a1 a2 a3 a4 a5 a6 q.up
  have fin2 : ∀ (x : W) (l : List W) (s7 : St σ), s7.clock ≤ N → ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty6 b s6.mem s6.ffi I6 fs6 (fun r fs' _ => Runs (fun i => towCk slot cmp i Tv d) fs6 r fs' ∧ x = bw r) s7 →
      ∀ Q : SR → St σ → Prop, (∀ s', ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty b s.mem s.ffi I fs
        (fun (_ : Unit) fs' _ => Runs (towRec slot cmp tn vn (decide (kd = 3))) fs true fs') s' → Q (.retv 0) s') →
      wp (if (x :: l).getD 0 0 = 0 then PM.throw (nm [69, 114, 114]) ((x :: l).getD 6 0) else PM.pure (SR.retv 0)) Q X s7 := by
    rintro _ l s7 hc7 ⟨r, fs7, I7, ty7, ⟨a7, rfl⟩, st7⟩ Q hQ
    refine wp_ite (fun _ => wp_throw (hXe _ _)) fun e => ?_
    cases r with
    | false => exact absurd rfl e
    | true => exact wp_pure (hQ _ ⟨(), fs7, I7, ty7, fin a7, (st5'.trans st6).trans st7⟩)
  cases Tv with
  | val tb =>
    obtain ⟨tg, g1, g2⟩ := st6.pre.tagLt hTv
    refine wp_ev (a := tg) (by exact g1) (wp_popS (wp_seqM (fun vs s7 => ∃ x l, vs = x :: l ∧ s7.clock ≤ N ∧ ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty6 b s6.mem s6.ffi I6 fs6
      (fun r fs' _ => Runs (fun i => towCk slot cmp i (.val tb) d) fs6 r fs' ∧ x = bw r) s7) (wp_ite (fun q => absurd q g2) fun _ => ?_) ?_))
    · refine wp_callC (N := N) hc6 (fun hl => by rw [← eD]; exact G.cv c ty6 b s6.dec I6 fs6 tb d hl st6.pre.dec hTv hd6) ?_
      rintro x s7 hc7 q
      exact wp_pure ⟨x, _, rfl, hc7, ERes.imp q fun _ _ _ a => ⟨G.ckv a.1, a.2⟩⟩
    rintro _ s7 ⟨x, l, rfl, hc7, q⟩
    exact fin2 x l s7 hc7 q _ fun _ q => q
  | lamTy n f =>
    obtain ⟨h0, dn, bn, hn⟩ := id hTv
    refine wp_ev (a := 10) (by exact (st6.pre.lmRd h0 hn).tag) (wp_popS (wp_seqM (fun vs s7 => ∃ x l, vs = x :: l ∧ s7.clock ≤ N ∧ ERes (lvlSvc hctx hD hX slot S) ((Tw i 0).withLsp c) nn ty6 b s6.mem s6.ffi I6 fs6
      (fun r fs' _ => Runs (fun i => towCk slot cmp i (.lamTy n f) d) fs6 r fs' ∧ x = bw r) s7) (wp_ite (fun _ => ?_) fun q => absurd rfl q) ?_))
    · refine wp_callC (N := N) hc6 (fun hl => by rw [← eD]; exact G.cl c ty6 b s6.dec I6 fs6 0 n f d hl st6.pre.dec hTv hd6) ?_
      rintro x s7 hc7 q
      exact wp_pure ⟨x, _, rfl, hc7, q⟩
    rintro _ s7 ⟨x, l, rfl, hc7, q⟩
    exact fin2 x l s7 hc7 q _ fun _ q => q
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.recBody_wp
