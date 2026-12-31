import ConPanqueque.Lift.Trial.Proj

/-!
# Trial: `whnf_core_full`

Weak-head reduction without δ that reduces the subject of a projection at the head with full `whnf`.  `whnf` is a contract here (`WnAt`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD applyAll2 whnfCore2 whnf2 Sub)

variable {σ : Type}

theorem Fd_whnf {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [119, 104, 110, 102]) [a0] = Nm.l_whnf C a0 := by
  unfold Fd; rw [Nm.F_whnf h]; rfl

theorem Fd_whnf_core_full {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) :
    Fd (σ := σ) C Nm.prog (nm [119, 104, 110, 102, 95, 99, 111, 114, 101, 95, 102, 117, 108, 108]) [a0] = Nm.l_whnf_core_full C a0 := by
  unfold Fd; rw [Nm.F_whnf_core_full h]; rfl

/-! ### The model's side -/

section
variable {ops : AtomOps} {Sb : Nat → Sub} {St : Nat → NM.L2.Steps} {fs fs1 fs2 fs3 : NM.L2.State} {v r : Nat}

theorem Runs.up {α : Type} {k : Nat × Nat → K α} {a : α} (h : Runs k fs a fs1) : Runs (fun i => k (i.1, i.2 + 1)) fs a fs1 := by
  obtain ⟨N, seg, mh, mhl, h⟩ := h
  exact ⟨N, seg, mh, mhl, fun i h1 h2 t => h (i.1, i.2 + 1) h1 (Nat.le_succ_of_le h2) t⟩

/-- A read at the start. -/
theorem read_bind {α β : Type} (g : NM.L2.State → α) (f : α → K β) (s : NM.L2.State) : (K.read g >>= f) s = f (g s) s := by
  exact NM.L2.K.read_bind g f s

theorem bind_cong {α β : Type} {x y : K α} (f : α → K β) {s : NM.L2.State} (h : x s = y s) : NM.L2.K.bind x f s = NM.L2.K.bind y f s := by
  unfold NM.L2.K.bind; rw [h]

/-- A `pure` in the middle. -/
theorem bind_pure_mid {α β : Type} (m : K α) (t : α → K β) (s : NM.L2.State) :
    NM.L2.K.bind (NM.L2.K.bind m fun a => (Pure.pure a : K α)) t s = NM.L2.K.bind m t s := by
  unfold NM.L2.K.bind
  funext l
  cases m s l with
  | ok a s1 g1 =>
    show (match t a s1 (l.drop (NM.L2.mcount (g1 ++ []))) with
      | .ok b s2 seg2 => NM.L2.Res.ok b s2 ((g1 ++ []) ++ seg2) | .out s2 seg2 => .out s2 ((g1 ++ []) ++ seg2) | .err e => .err e) = _
    rw [List.append_nil]; rfl
  | _ => rfl

theorem pure_bind' {α β : Type} (a : α) (f : α → K β) (s : NM.L2.State) : NM.L2.K.bind (Pure.pure a : K α) f s = f a s := by
  funext l
  show (match f a s l with | .ok b s2 seg2 => NM.L2.Res.ok b s2 ([] ++ seg2) | .out s2 seg2 => .out s2 ([] ++ seg2) | .err e => .err e) = _
  cases f a s l <;> rfl

noncomputable abbrev fwR (ops : AtomOps) (St : Nat → NM.L2.Steps) (v : Nat) (i : Nat × Nat) : K Nat := whnfCore2 ops (St i.1) i.2 false v

/-- What `whnf_core_full` does after `whnf_core`. -/
noncomputable def fullTail (ops : AtomOps) (St : Nat → NM.L2.Steps) (cur : Nat) (i : Nat × Nat) : K Nat :=
  K.read (fun s => NM.L2.projHead2 s cur) >>= fun ph =>
    match ph with
    | some (sn, j, subj, args) =>
      whnf2 ops (St i.1) i.2 subj >>= fun c => (St i.1).proj sn j c >>= fun o =>
        match o with
        | none => pure cur
        | some x => applyAll2 ops (St i.1) i.2 x args >>= fun y => whnfCore2 ops (St i.1) i.2 false y
    | none => pure cur

theorem projHead2_red {s : NM.L2.State} (h : NM.L2.redK (rowD s v).kind = false) : NM.L2.projHead2 s v = none := by
  unfold NM.L2.projHead2
  cases hr : rowD s v <;> first | rfl | (rw [hr] at h; exact absurd h (by simp [VRec.kind, NM.L2.redK]))

theorem runs_full (h1 : Runs (whR ops St v) fs r fs1) {r' : Nat} (h2 : Runs (fullTail ops St r) fs1 r' fs2) : Runs (fwR ops St v) fs r' fs2 := by
  refine Runs.succ ((h1.up.bind (g := fun i cur => fullTail ops St cur i) h2).eq fun i => ?_)
  show whnfCore2 ops (St i.1) (i.2 + 1) false v fs = NM.L2.K.bind (whnfCore2 ops (St i.1) (i.2 + 1) true v) (fun cur => fullTail ops St cur i) fs
  cases hk : NM.L2.redK (rowD fs v).kind with
  | false =>
    have e : ∀ c, whnfCore2 ops (St i.1) (i.2 + 1) c v fs = (Pure.pure v : K Nat) fs := fun c => by
      rw [whnfCore2, read_bind]
      simp only [hk, ite_true]
    rw [e, bind_cong _ (e true), pure_bind']
    unfold fullTail
    rw [read_bind, projHead2_red hk]
  | true =>
    have e : ∀ c, whnfCore2 ops (St i.1) (i.2 + 1) c v fs = NM.L2.K.bind (NM.L2.memo2 (NM.L2.getWcc2 v) (NM.L2.putWcc2 v)
        (coreR ops St v i >>= fun o => match o with
          | some nx => whR ops St nx i
          | none => Pure.pure v)) (fun cur => if c then Pure.pure cur else fullTail ops St cur i) fs := fun c => by
      rw [whnfCore2, read_bind]
      simp only [hk, Bool.true_eq_false, ite_false]
      rfl
    rw [e false, bind_cong _ (e true)]
    exact (bind_pure_mid _ _ _).symm

theorem tail_none (h : NM.L2.projHead2 fs v = none) : Runs (fullTail ops St v) fs v fs := by
  refine (Runs.mk0 (0) [] (fun i _ _ _ => ?_))
  unfold fullTail
  rw [read_bind, h]; rfl

theorem tail_some (hSp : ∀ k, (St k).proj = NM.L2.proj2 (Sb k)) {sn j subj c : Nat} {args : List Nat} (h : NM.L2.projHead2 fs v = some (sn, j, subj, args))
    (h1 : Runs (fun i => whnf2 ops (St i.1) i.2 subj) fs c fs1) {o : Option Nat} (h2 : Runs (fun i => NM.L2.proj2 (Sb i.1) sn j c) fs1 o fs2)
    (h3 : Runs (fun i => match o with
      | none => pure v
      | some x => applyAll2 ops (St i.1) i.2 x args >>= fun y => fwR ops St y i) fs2 r fs3) : Runs (fullTail ops St v) fs r fs3 := by
  refine Runs.bind (a := NM.L2.projHead2 fs v) (g := fun i ph => match ph with
    | some (sn, j, subj, args) =>
      whnf2 ops (St i.1) i.2 subj >>= fun c => (St i.1).proj sn j c >>= fun o =>
        match o with
        | none => pure v
        | some x => applyAll2 ops (St i.1) i.2 x args >>= fun y => whnfCore2 ops (St i.1) i.2 false y
    | none => pure v) (Runs.read (fun s => NM.L2.projHead2 s v) fs) ?_
  rw [h]
  refine h1.bind (g := fun i c => (St i.1).proj sn j c >>= fun o =>
        match o with
        | none => pure v
        | some x => applyAll2 ops (St i.1) i.2 x args >>= fun y => whnfCore2 ops (St i.1) i.2 false y) ?_
  exact Runs.bind (g := fun i o =>
        match o with
        | none => pure v
        | some x => applyAll2 ops (St i.1) i.2 x args >>= fun y => whnfCore2 ops (St i.1) i.2 false y) (h2.eq (k' := fun i => (St i.1).proj sn j c) fun i => by rw [hSp]) h3
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps} {Sb : Nat → Sub}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **What `whnf` does.** -/
def WnAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v →
    wp (Nm.l_whnf C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => whnf2 ops (Sx i.1) i.2 v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s

set_option maxHeartbeats 2000000 in
/-- **`whnf_core_full`** is the model's `whnf_core` with full reduction of a subject. -/
theorem whnf_core_full_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSp : ∀ k, (Sx k).proj = NM.L2.proj2 (Sb k)) (hPj : ProjAt L T Sb nn) {N : Nat} (hW : WhAt L T Sx nn N) (hWn : WnAt L T Sx nn N)
    (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_whnf_core_full C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fwR ops Sx v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  dsimp only [Nm.l_whnf_core_full, Nm.s_whnf_core_full]
  refine wp_retS ?_
  rw [Fd_whnf_core hctx]
  refine wp_callC (N := N) hN (fun hl => hW ty b s.dec I fs v hl h.dec hv) ?_
  rintro w s1 hc1 ⟨cur, fs1, I1, ty1, ⟨q1, q2, rfl⟩, q3⟩
  have q3 : EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := q3
  refine wp_popS (wp_seqI (fun _ _ => False) (wp_while (fun vs s1 => ∃ ty1 I1 fs1 cur, vs = [I1.V cur, I.V v] ∧
      EStep L T nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 ∧ s1.clock ≤ N ∧ VOK fs1 cur ∧
      ∀ r fs', Runs (fullTail ops Sx cur) fs1 r fs' → Runs (fwR ops Sx v) fs r fs') ?_
    ⟨ty1, I1, fs1, cur, rfl, q3, hc1, q2, fun r fs' hr => runs_full q1 hr⟩) fun _ _ q => q.elim)
  rintro vs s1 ⟨ty1, I1, fs1, cur, rfl, hS, hc1, hc, hrun⟩
  refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
  have hS : EStep L T nn ty b s.mem s.ffi I fs ty1 s1.dec I1 fs1 := ⟨hS.sf, hS.ext, hS.nodes, hS.grow, hS.le, hS.gh, hS.pre.dec, hS.keep⟩
  have hc1 : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc1
  have hp := hS.pre
  have hr : fs1.vals[cur]? = some (fs1.vals[cur]'hc.2) := Array.getElem?_eq_getElem hc.2
  generalize fs1.vals[cur]'hc.2 = rr at hr
  obtain ⟨ht, hrng⟩ := hp.vtag hc.1 hr
  have hD : rowD fs1 cur = rr := NM.L2.rowD_of hr
  -- the head and the arguments
  refine wp_ev (a := tagW rr) (by exact ht) (wp_popS (wp_seqI (fun ws s' => s' = s1.dec ∧ ∃ hd, ws = [I1.V hd, I1.V cur, I.V v] ∧ VOK fs1 hd ∧
      (∀ rh, fs1.vals[hd]? = some rh → (∀ sn j c, rh = .proj sn j c → NM.L2.projHead2 fs1 cur = some (sn, j, c, argsD fs1 cur)) ∧
        ((∀ sn j c, rh ≠ .proj sn j c) → NM.L2.projHead2 fs1 cur = none))) (wp_ite (fun t11 => ?_) fun t11 => wp_pure ⟨rfl, cur, rfl, hc, ?_⟩) ?_))
  · have t11 : tagW rr = 11 := t11
    obtain ⟨hd, as, rfl⟩ : ∃ hd as, rr = .app hd as := by
      cases rr with
      | app hd as => exact ⟨hd, as, rfl⟩
      | none => exact hrng.elim
      | lit k x =>
        have t11 := congrArg BitVec.toNat t11
        have := hrng.2.1
        rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega), show (11 : W).toNat = 11 from rfl] at t11; omega
      | _ => simp only [tagW] at t11; exact absurd t11 (by decide)
    refine wp_ev (a := I1.V hd) (by exact hp.vhead hc.1 hr) (wp_pure ⟨rfl, hd, rfl, hrng.1, fun rh hrh => ?_⟩)
    have hA : argsD fs1 cur = as := by unfold argsD; rw [hr]
    rw [hA]
    unfold NM.L2.projHead2
    rw [hD]
    dsimp only
    rw [NM.L2.rowD_of hrh]
    refine ⟨fun sn j c e => by rw [e], fun ne => ?_⟩
    cases rh <;> first | rfl | exact absurd rfl (ne _ _ _)
  · intro rh hrh
    obtain rfl : rr = rh := Option.some.inj (hr.symm.trans hrh)
    unfold NM.L2.projHead2
    rw [hD]
    refine ⟨fun sn j c e => ?_, fun ne => ?_⟩
    · subst e; unfold argsD; rw [hr]
    · cases rr with
      | app => exact absurd rfl t11
      | proj => exact absurd rfl (ne _ _ _)
      | _ => rfl
  rintro ws s2 ⟨rfl, hd, rfl, hdV, hph⟩
  have hrh : fs1.vals[hd]? = some (fs1.vals[hd]'hdV.2) := Array.getElem?_eq_getElem hdV.2
  generalize fs1.vals[hd]'hdV.2 = rh at hrh
  obtain ⟨ph1, ph2⟩ := hph rh hrh
  obtain ⟨th, hrngh⟩ := hp.vtag hdV.1 hrh
  have done : NM.L2.projHead2 fs1 cur = none → ERes L T nn ty b s.mem s.ffi I fs (fun r fs' I' => Runs (fwR ops Sx v) fs r fs' ∧ VOK fs' r ∧ I1.V cur = I'.V r) s1.dec :=
    fun e => ⟨cur, fs1, I1, ty1, ⟨hrun _ _ (tail_none e), hc, rfl⟩, hS⟩
  refine wp_ev (a := tagW rh) (by exact th) (wp_ite (fun t12 => wp_pure (done (ph2 fun sn j c e => t12 (by rw [e]; rfl)))) fun t12 => ?_)
  have t12 : tagW rh = 12 := Decidable.byContradiction t12
  obtain ⟨sn, j, c, rfl⟩ : ∃ sn j c, rh = .proj sn j c := by
    have := (tagW_kind hrngh).2.2.2.1.mp t12
    cases rh <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd this (by simp [VRec.kind])
  have hph := ph1 sn j c rfl
  obtain ⟨g1, g2, g3, g4⟩ := hrngh
  refine wp_ev (a := I1.V c) (by exact (hp.vrow hdV.1 hrh rfl).2.1) ?_
  rw [Fd_whnf hctx]
  refine wp_callC (N := N) hc1 (fun hl => hWn ty1 b s1.dec.dec I1 fs1 c hl hp.dec ⟨g3, g4⟩) ?_
  rintro w s2 hc2 ⟨c', fs2, I2, ty2, ⟨p1, p2, rfl⟩, p3⟩
  have p3 : EStep L T nn ty1 b s1.dec.mem s1.dec.ffi I1 fs1 ty2 s2 I2 fs2 := p3
  obtain ⟨r1, -, r3⟩ := p3.pre.vrow hdV.1 (p3.le.vals hd _ hrh) rfl
  rw [p3.ext.V hd hdV.2] at r1 r3
  refine wp_ev (a := nw sn) (by exact r1) (wp_ev (a := nw j) (by exact r3 rfl) (wp_popS ?_))
  refine wp_callC (N := N) hc2 (fun _ => hPj ty2 b s2.dec I2 fs2 sn j c' p3.pre.dec p2 g1 g2) ?_
  rintro w s3 hc3 ⟨o, fs3, I3, ty3, ⟨u1, u2, rfl⟩, u3⟩
  have u3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := u3
  have hS3 := (hS.trans p3).trans u3
  have hc3V : VOK fs3 cur := (hc.mono p3.le).mono u3.le
  have eV : I3.V cur = I1.V cur := (u3.ext.V cur (hc.mono p3.le).2).trans (p3.ext.V cur hc.2)
  refine wp_ite (fun q => wp_pure ?_) fun q => ?_
  · obtain rfl : o = none := by
      cases o with
      | none => rfl
      | some x => exact absurd q (u3.pre.V_ne (u2 x rfl))
    exact ⟨cur, fs3, I3, ty3, ⟨hrun _ _ (tail_some hSp hph p1 u1 (Runs.pure _ _)), hc3V, eV.symm⟩, hS3⟩
  obtain ⟨x, rfl⟩ : ∃ x, o = some x := by
    cases o with
    | none => exact absurd rfl q
    | some x => exact ⟨x, rfl⟩
  have hA : argsD fs3 cur = argsD fs1 cur := by
    unfold argsD; rw [hr, u3.le.vals cur _ (p3.le.vals cur _ hr)]
  refine wp_popS ?_
  rw [Fd_reapply hctx]
  refine wp_callC (N := N) (Q' := fun y s' => ERes L T nn ty3 b s3.mem s3.ffi I3 fs3
      (fun r fs' I' => Runs (fun i => applyAll2 ops (Sx i.1) i.2 x (argsD fs3 cur)) fs3 r fs' ∧ VOK fs' r ∧ y = I'.V r) s') hc3 (fun _ => ?_) ?_
  · show wp (Nm.l_reapply C (I3.V x) (I1.V cur)) _ X s3.dec
    rw [← eV]
    exact reapply_wp (s := s3.dec) hctx hops hV hE hW (Nat.le_trans (Nat.sub_le _ _) hc3) u3.pre.dec (u2 x rfl) hc3V
  rintro w s4 hc4 ⟨y, fs4, I4, ty4, ⟨z1, z2, rfl⟩, z3⟩
  have z3 : EStep L T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := z3
  rw [hA] at z1
  refine wp_popS ?_
  rw [Fd_whnf_core hctx]
  refine wp_callC (N := N) hc4 (fun hl => hW ty4 b s4.dec I4 fs4 y hl z3.pre.dec z2) ?_
  rintro w s5 hc5 ⟨cur', fs5, I5, ty5, ⟨y1, y2, rfl⟩, y3⟩
  have y3 : EStep L T nn ty4 b s4.mem s4.ffi I4 fs4 ty5 s5 I5 fs5 := y3
  exact wp_pure ⟨ty5, I5, fs5, cur', rfl, (hS3.trans z3).trans y3, hc5, y2, fun r fs' hr => hrun _ _ (tail_some hSp hph p1 u1
    (z1.bind (g := fun i y => fwR ops Sx y i) (runs_full y1 hr)))⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.whnf_core_full_wp
