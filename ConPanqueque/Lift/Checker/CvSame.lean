import ConPanqueque.Lift.Checker.SameRead
import ConPanqueque.Lift.Checker.CvLit

/-!
# `same_closure`

**`same_closure_wp`**: `same_closure` is the model's `same2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair relName ne_of_toNat align8_toNat addK optW pair_lo pair_hi pair_toNat slot4 slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell FRec VRec State K VOK rowD T2 Pend2 fPack slotsShape2 shapeOf closPair orgOf2 orgPair2 same2 loop2 sipGuard2 entriesEq2 pairEq2 andThen2 dropP2 setT vdOf fvdOf NoTrail)

variable {σ : Type}

/-! ### The text -/

/-- Behind the loop over the pairs. -/
noncomputable def scEnd (C : Ctx) (x : List W) : PM σ SR :=
  PM.upd (fun x_1 => st64 C x_1 68719477760 (x.getD 5 0)) (PM.upd (fun x_1 => st64 C x_1 68719477928 (x.getD 3 0)) (PM.pure (SR.retv (x.getD 0 0))))

/-- One pair, behind the two inferences. -/
noncomputable def scPrf (C : Ctx) (x : List W) : PM σ SR :=
  (Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 111, 102]) [x.getD 1 0]).call
    (fun w => PM.popS List.tail
      ((if w = 0 then PM.pure (SR.norm (w :: x)) else
        (Fd C Nm.prog (nm [105, 115, 95, 112, 114, 111, 111, 102]) [x.getD 0 0]).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x =>
          (if x.getD 0 0 = 0 then
            (Fd C Nm.prog (nm [99, 111, 110, 118, 95, 117]) [x.getD 2 0, x.getD 1 0]).call
              (fun w => if w = 0 then PM.pure (SR.brk (x.set 3 0)) else PM.pure (SR.norm x)) PM.throw
          else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 4 (x.getD 4 0 + 1))))) PM.throw

/-- One pair. -/
noncomputable def scPair (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 5 0 + x.getD 1 0 <<< 3)) fun v =>
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 5 0 + x.getD 1 0 <<< 3 + 4)) fun v_6 =>
  PM.popS (fun vs => vs.tail.tail)
    (((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108]) [v]).call (fun _ => PM.pure (SR.norm (v_6 :: v :: x))) PM.throw).seqS fun x =>
      ((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108]) [x.getD 0 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x => scPrf C x)

/-- The pair is pushed, and the entries are compared. -/
noncomputable def scPush (C : Ctx) (x : List W) : PM σ SR :=
  if 1048576 ≤ x.getD 1 0 then PM.throw (nm [69, 114, 114]) 11 else
  PM.upd (fun x_1 => st64 C x_1 (149258502144 + x.getD 1 0 <<< 3) (x.getD 0 0)) (PM.upd (fun x_1 => st64 C x_1 68719477928 (x.getD 1 0 + 1))
    (if 148176367616 < x.getD 3 0 + x.getD 2 0 <<< 3 then PM.throw (nm [69, 114, 114]) 11 else
      PM.upd (fun x_1 => st64 C x_1 68719477760 (x.getD 3 0 + x.getD 2 0 <<< 3)) (PM.popS (fun vs => vs.tail.tail)
        ((PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 4 0 then 1 else 0)) (scPair C) (1 :: 0 :: x)).seqS fun x => scEnd C x))))

/-- The guard. -/
noncomputable def scGuard (C : Ctx) (x : List W) : PM σ SR :=
  if x.getD 0 0 = 0 then PM.pure (SR.retv 1) else
  PM.ev (fun x => ld64 C x.mem 68719477928) fun v => PM.popS (fun vs => vs.tail.tail)
    ((PM.popS (fun vs => vs.tail.tail) (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld64 C s.mem (x.getD 1 0)) fun v => if v = x.getD 2 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 8))))
      ((149258502144 + v <<< 3) :: 149258502144 :: (x.getD 8 0 <<< 32 ||| x.getD 9 0) :: v :: x))).seqS fun x => scPush C x)

/-- One entry of the two frames. -/
noncomputable def scEnt (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 6 0 + 36 + x.getD 1 0)) fun v =>
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 5 0 + 36 + x.getD 1 0)) fun v_6 =>
  PM.popS (fun vs => vs.tail.tail)
    ((if v ≠ v_6 then
        (Nm.l_cv_litof C v).call (fun w => PM.popS List.tail
          ((if w = 0 then PM.pure (SR.norm (w :: v_6 :: v :: x)) else
            (Nm.l_cv_litof C v_6).call (fun w_1 => if w_1 = 0 then PM.pure (SR.norm (w :: v_6 :: v :: x)) else if w ≠ w_1 then PM.pure (SR.retv 0) else PM.pure (SR.norm (w :: v_6 :: v :: x))) PM.throw).seqS fun x =>
              PM.upd (fun x_1 => st32 C x_1 (x.getD 6 0 + x.getD 5 0 <<< 3) (x.getD 2 0)) (PM.upd (fun x_1 => st32 C x_1 (x.getD 6 0 + x.getD 5 0 <<< 3 + 4) (x.getD 1 0))
                (PM.pure (SR.norm (x.set 5 (x.getD 5 0 + 1))))))) PM.throw
      else PM.pure (SR.norm (v_6 :: v :: x))).seqS fun x => PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 4))))

/-- The entries that differ are collected; then the guard. -/
noncomputable def scTail (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 <<< 3 + 20)) fun v =>
  PM.ev (fun x => ld64 C x.mem 68719477760) fun v_5 =>
  PM.popS (fun vs => vs.tail.tail.tail.tail.tail)
    ((PM.popS (fun vs => vs.tail.tail) (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (scEnt C)
      (v <<< 2 :: 0 :: 0 :: v_5 :: v :: x.getD 0 0 <<< 3 :: x.getD 1 0 <<< 3 :: x))).seqS fun x => scGuard C x)

theorem same_text (C : Ctx) (a b : W) : Nm.l_same_closure (σ := σ) C a b =
    (PM.ev (fun x => ld8 C x.mem (a <<< 5 + 20)) fun v => PM.ev (fun s => ld8 C s.mem (b <<< 5 + 20)) fun v_1 =>
      if v ≠ v_1 then PM.pure 0 else ((scSides C a b v).seqS fun x => scTest C (scTail C) x).retS) := by
  dsimp only [Nm.l_same_closure, Nm.s_same_closure]
  rfl

/-! ### The model's side -/

section
variable {fs fs1 fs2 fs3 fs4 fs5 fs' : State} {In : Nat × Nat → Nat → K T2} {Pf : Nat × Nat → Nat → K Bool} {Cu : Nat × Nat → Nat → Nat → K Bool} {p q u v : Nat}

/-- Behind the two inferences. -/
def prR (Pf : Nat × Nat → Nat → K Bool) (Cu : Nat × Nat → Nat → Nat → K Bool) (p q : Nat) (k : Nat × Nat) : K Bool :=
  Pf k p >>= fun r => match r with
    | true => Pf k q >>= fun r' => match r' with
      | true => pure true
      | false => Cu k p q
    | false => Cu k p q

theorem runs_pr_tt (h1 : Runs (fun k => Pf k p) fs true fs1) (h2 : Runs (fun k => Pf k q) fs1 true fs2) : Runs (prR Pf Cu p q) fs true fs2 := by
  unfold prR
  refine h1.bind (g := fun k r => match r with
    | true => Pf k q >>= fun r' => match r' with
      | true => pure true
      | false => Cu k p q
    | false => Cu k p q) ?_
  exact h2.bind (g := fun k r' => match r' with
      | true => pure true
      | false => Cu k p q) (.pure _ _)

theorem runs_pr_tf {r : Bool} (h1 : Runs (fun k => Pf k p) fs true fs1) (h2 : Runs (fun k => Pf k q) fs1 false fs2) (h3 : Runs (fun k => Cu k p q) fs2 r fs3) : Runs (prR Pf Cu p q) fs r fs3 := by
  unfold prR
  refine h1.bind (g := fun k r => match r with
    | true => Pf k q >>= fun r' => match r' with
      | true => pure true
      | false => Cu k p q
    | false => Cu k p q) ?_
  exact h2.bind (g := fun k r' => match r' with
      | true => pure true
      | false => Cu k p q) h3

theorem runs_pr_f {r : Bool} (h1 : Runs (fun k => Pf k p) fs false fs1) (h3 : Runs (fun k => Cu k p q) fs1 r fs2) : Runs (prR Pf Cu p q) fs r fs2 := by
  unfold prR
  exact h1.bind (g := fun k r => match r with
    | true => Pf k q >>= fun r' => match r' with
      | true => pure true
      | false => Cu k p q
    | false => Cu k p q) h3

theorem runs_pairEq {tp tq : T2} {r : Bool} (hne : p ≠ q) (hp : p ≠ 0) (hq : q ≠ 0) (h1 : Runs (fun k => In k p) fs tp fs1) (h2 : Runs (fun k => In k q) fs1 tq fs2) (h3 : Runs (prR Pf Cu p q) fs2 r fs3) :
    Runs (fun k => pairEq2 (In k) (Pf k) (Cu k) p q) fs r fs3 := by
  unfold pairEq2
  have h0 : ¬ (p == 0 || q == 0) = true := by simp [hp, hq]
  simp only [ite_eq_right hne, ite_eq_right h0]
  exact h1.bind (h2.bind h3)

theorem runs_guard_in {c : Nat × Nat → K Bool} (h : (u, v) ∈ fs.c.t.sip) : Runs (fun k => sipGuard2 u v (c k)) fs false fs :=
  (Runs.mk0 (0) [] (fun _ _ _ _ => ite_eq_left h))

theorem runs_scguard {c : Nat × Nat → K Bool} {l : List (Nat × Nat)} {r : Bool} (hl : fs.c.t.sip = l) (h : (u, v) ∉ l) (hc : Runs c (setT (setSip ((u, v) :: l)) fs) r fs1) :
    Runs (fun k => sipGuard2 u v (c k)) fs r (setT (setSip l) fs1) := by
  subst hl
  obtain ⟨N, seg, mh, mhl, hc⟩ := hc
  refine ⟨N, seg, mh, mhl, fun i h1 h2 t => ?_⟩
  have := hc i h1 h2 t
  unfold setSip at this
  unfold sipGuard2; dsimp only
  rw [ite_eq_right h, this]; rfl
end

/-! ### The entries that differ -/

theorem dfs_len (l l' : List Nat) : (dfs l l').length ≤ l.length :=
  Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_zip]; exact Nat.min_le_left _ _)

theorem dfs_take {l l' : List Nat} {k x y : Nat} (hx : l[k]? = some x) (hy : l'[k]? = some y) :
    dfs (l.take (k + 1)) (l'.take (k + 1)) = dfs (l.take k) (l'.take k) ++ if x = y then [] else [(x, y)] := by
  have h1 := (List.getElem?_eq_some_iff.mp hx).1; have h2 := (List.getElem?_eq_some_iff.mp hy).1
  rw [List.take_add_one, List.take_add_one, hx, hy, dfs_app (by rw [List.length_take, List.length_take]; omega)]
  congr 1
  show dfs [x] [y] = _
  rw [dfs_cons]; rfl

theorem dfs_mem {l l' : List Nat} {p : Nat × Nat} (h : p ∈ dfs l l') : p.1 ∈ l ∧ p.2 ∈ l' ∧ p.1 ≠ p.2 := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨(List.of_mem_zip h1).1, (List.of_mem_zip h1).2, of_decide_eq_true h2⟩

/-- **Pairs of values** in memory. -/
def PrsIn (C : Ctx) (m : W → W) (I : IdMap) (b : W) (ds : List (Nat × Nat)) : Prop :=
  ∀ j p, ds[j]? = some p → ld32 C m (s8 b j) = some (I.V p.1) ∧ ld32 C m (s8 b j + 4) = some (I.V p.2)

theorem shlP {j : Nat} (h : j < 2 ^ 32) : nw j <<< (3 : Nat) = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, nw_toNat h, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; congr 1; omega

theorem shl2 {j : Nat} (h : j < 2 ^ 32) : nw j <<< (2 : Nat) = BitVec.ofNat 64 (4 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, nw_toNat h, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; congr 1; omega

theorem s8_eq (p : W) {j : Nat} (h : j < 2 ^ 32) : p + nw j <<< (3 : Nat) = s8 p j := by rw [shlP h]; rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty ty0 : Gh} {b : W} {s s0 : St σ} {I I0 : IdMap} {fs fs0 : State} {N : Nat}

theorem PrsIn.keep {m m' : W → W} {I' : IdMap} {b1 : W} {ds : List (Nat × Nat)} (h : PrsIn C m I b ds) (hk : Keep C b1 m m') (hx : IdExt I I' fs) (hd : ∀ p ∈ ds, p.1 < fs.vals.size ∧ p.2 < fs.vals.size)
    (hb : TopOK b) (hu : b.toNat + 8 * ds.length ≤ b1.toNat) : PrsIn C m' I' b ds := by
  intro j p hp
  obtain ⟨h1, h2⟩ := h j p hp
  have hj := (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨d1, d2⟩ := hd p (List.mem_of_getElem? hp)
  have e1 := hb.lo; have e2 := hb.hi; have e3 := hb.al
  have e4 : SSE = 148176367616 := rfl
  have a0 := s8_nat (p := b) (j := j) (by omega)
  have a4 : (s8 b j + 4).toNat = b.toNat + 8 * j + 4 := by rw [← a0]; exact addK _ 4 (by omega)
  rw [hx.V _ d1, hx.V _ d2, hk _ (by omega) (by omega) (by omega), hk _ (by omega) (by omega) (by omega)]
  exact ⟨h1, h2⟩

set_option maxHeartbeats 1000000 in
/-- **The loop that collects the entries that differ.** -/
theorem scEnt_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hb : TopOK b) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {f g : Nat} {x y : FRec} (hx : fs.frames[f]? = some x) (hy : fs.frames[g]? = some y) (hl : (fPack x.slots).entries.length = (fPack y.slots).entries.length) (r : List W) {Q : SR → St σ → Prop}
    (hQ : ∀ s', s'.clock ≤ N → EMid (lvlSvc hctx hD hX slot S) T nn ty b b s.mem s.ffi I fs ty s' I fs → PrsIn C s'.mem I b (dfs (fPack x.slots).entries (fPack y.slots).entries) →
      Q (.norm (nw (fPack x.slots).entries.length <<< (2 : Nat) :: nw (fPack x.slots).entries.length <<< (2 : Nat) :: nw (dfs (fPack x.slots).entries (fPack y.slots).entries).length :: b :: nw (fPack x.slots).entries.length ::
        I.F g <<< (3 : Nat) :: I.F f <<< (3 : Nat) :: r)) s')
    (hZ : ∀ s', s'.clock ≤ N → EMid (lvlSvc hctx hD hX slot S) T nn ty b b s.mem s.ffi I fs ty s' I fs → Q (.retv 0) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (scEnt C)
      (nw (fPack x.slots).entries.length <<< (2 : Nat) :: 0 :: 0 :: b :: nw (fPack x.slots).entries.length :: I.F g <<< (3 : Nat) :: I.F f <<< (3 : Nat) :: r)) Q X s := by
  have hn : (fPack x.slots).entries.length ≤ 64 := by obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, a, -⟩ := h.frames_test hx hy; exact a
  have hw : (∀ e ∈ (fPack x.slots).entries, e < fs.vals.size) ∧ ∀ e ∈ (fPack y.slots).entries, e < fs.vals.size :=
    ⟨fun e he => (h.wf.frames f x hx).2 e (List.mem_of_mem_take (List.mem_filter.mp he).1), fun e he => (h.wf.frames g y hy).2 e (List.mem_of_mem_take (List.mem_filter.mp he).1)⟩
  have hinj : ∀ {x' y' : Nat}, x' ∈ (fPack x.slots).entries → y' ∈ (fPack y.slots).entries → I.V x' = I.V y' → x' = y' := fun a b e =>
    h.V_inj ⟨Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp a).2), hw.1 _ a⟩ ⟨Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp b).2), hw.2 _ b⟩ e
  have b1 := hb.lo; have b2 := hb.hi; have b3 := hb.al
  have e4 : SSE = 148176367616 := rfl
  generalize hex : (fPack x.slots).entries = ex at *
  generalize hey : (fPack y.slots).entries = ey at *
  refine wp_while (fun vs s' => ∃ k, k ≤ ex.length ∧ vs = nw ex.length <<< (2 : Nat) :: BitVec.ofNat 64 (4 * k) :: nw (dfs (ex.take k) (ey.take k)).length :: b :: nw ex.length ::
      I.F g <<< (3 : Nat) :: I.F f <<< (3 : Nat) :: r ∧ s'.clock ≤ N ∧ EMid (lvlSvc hctx hD hX slot S) T nn ty b b s.mem s.ffi I fs ty s' I fs ∧ PrsIn C s'.mem I b (dfs (ex.take k) (ey.take k))) ?_
    ⟨0, Nat.zero_le _, rfl, hN, .refl h, fun _ _ q => nomatch q⟩
  rintro _ s1 ⟨k, hk, rfl, k1, hm, hp⟩
  have clt : (BitVec.ofNat 64 (4 * k) < nw ex.length <<< (2 : Nat)) ↔ k < ex.length := by
    rw [shl2 (by omega), BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · have hk' : ¬ k < ex.length := fun d => by
      have c : (if BitVec.ofNat 64 (4 * k) < nw ex.length <<< (2 : Nat) then (1 : W) else 0) = 0 := c
      rw [ite_eq_left (clt.mpr d)] at c; exact absurd c (by decide)
    obtain rfl : k = ex.length := by omega
    rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by omega)] at hp ⊢
    rw [show BitVec.ofNat 64 (4 * ex.length) = nw ex.length <<< (2 : Nat) from (shl2 (by omega)).symm]
    exact hQ s1 k1 hm hp
  have hk' : k < ex.length := Decidable.byContradiction fun d => c (ite_eq_right fun e : BitVec.ofNat 64 (4 * k) < nw ex.length <<< (2 : Nat) => d (clt.mp e))
  have gx : ex[k]? = some ex[k] := List.getElem?_eq_getElem hk'
  have gy : ey[k]? = some (ey[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have mx : ex[k] ∈ ex := List.getElem_mem hk'
  have my : (ey[k]'(by omega)) ∈ ey := List.getElem_mem (by omega)
  generalize ex[k] = p at gx mx
  generalize (ey[k]'(by omega)) = q at gy my
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, r1, r2⟩ := hm.pre.frames_test hx hy
  rw [hex] at r1; rw [hey] at r2
  have rp := r1.rd k (I.V p) (by rw [List.getElem?_map, gx]; rfl)
  have rq := r2.rd k (I.V q) (by rw [List.getElem?_map, gy]; rfl)
  have hd := dfs_take gx gy
  have hlen := dfs_len (ex.take k) (ey.take k)
  rw [List.length_take] at hlen
  generalize hD0 : dfs (ex.take k) (ey.take k) = D at *
  have hD28 := h.nvals28
  have v28 : ∀ {z}, z < fs.vals.size → 0 < z → (I.V z).toNat < 2 ^ 32 := fun a b => Nat.lt_trans (h.V28 ⟨b, a⟩) (by decide)
  have pp : VOK fs p := ⟨Nat.pos_of_ne_zero (by rw [← hex] at mx; simpa using (List.mem_filter.mp mx).2), hw.1 p mx⟩
  have pq : VOK fs q := ⟨Nat.pos_of_ne_zero (by rw [← hey] at my; simpa using (List.mem_filter.mp my).2), hw.2 q my⟩
  have k4 : BitVec.ofNat 64 (4 * k) + 4 = BitVec.ofNat 64 (4 * (k + 1)) := (BitVec.ofNat_add (4 * k) 4).symm
  unfold scEnt
  refine wp_ev (a := I.V p) (by exact rp) (wp_ev (a := I.V q) (by exact rq) (wp_popS (wp_seqI (fun vs s' => vs = I.V q :: I.V p :: nw ex.length <<< (2 : Nat) :: BitVec.ofNat 64 (4 * k) ::
      nw (dfs (ex.take (k + 1)) (ey.take (k + 1))).length :: b :: nw ex.length :: I.F g <<< (3 : Nat) :: I.F f <<< (3 : Nat) :: r ∧ s'.clock ≤ N ∧
      EMid (lvlSvc hctx hD hX slot S) T nn ty b b s.mem s.ffi I fs ty s' I fs ∧ PrsIn C s'.mem I b (dfs (ex.take (k + 1)) (ey.take (k + 1)))) (wp_ite (fun ne => ?_) fun e => ?_) ?_)))
  · have hne : p ≠ q := fun e => ne (by rw [e])
    rw [ite_eq_right hne] at hd
    -- two numbers that differ end the comparison
    refine wp_call ((cv_litof_wp (s := s1.dec.dec) hV hm.dec.dec.pre pp).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w _ rfl
    refine wp_popS (wp_seqI (fun vs s' => vs = w :: I.V q :: I.V p :: nw ex.length <<< (2 : Nat) :: BitVec.ofNat 64 (4 * k) :: nw D.length :: b :: nw ex.length :: I.F g <<< (3 : Nat) :: I.F f <<< (3 : Nat) :: r ∧ s'.clock ≤ N ∧
      EMid (lvlSvc hctx hD hX slot S) T nn ty b b s.mem s.ffi I fs ty s' I fs ∧ PrsIn C s'.mem I b D) (wp_ite (fun _ => wp_pure ⟨rfl, Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) k1, hm.dec.dec, hp⟩) fun _ => ?_) ?_)
    · refine wp_call ((cv_litof_wp (s := s1.dec.dec.dec) hV hm.dec.dec.dec.pre pq).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w' _ rfl
      have k3 : s1.dec.dec.dec.clock ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.sub_le _ _)) k1
      exact wp_ite (fun _ => wp_pure ⟨rfl, k3, hm.dec.dec.dec, hp⟩) fun _ => wp_ite (fun _ => wp_pure (hZ _ k3 hm.dec.dec.dec)) fun _ => wp_pure ⟨rfl, k3, hm.dec.dec.dec, hp⟩
    clear hm hp k1 rp rq
    rintro _ s1 ⟨rfl, k1, hm, hp⟩
    have a0 := s8_nat (p := b) (j := D.length) (by omega)
    have a4 : (s8 b D.length + 4).toNat = b.toNat + 8 * D.length + 4 := by rw [← a0]; exact addK _ 4 (by omega)
    obtain ⟨m1, t1, t2, t3, t4⟩ := hm.wr (s1 := s1) hV (p := s8 b D.length) (w := I.V p) (by omega) (by omega) hb.lo (by omega) (v28 pp.2 pp.1)
    obtain ⟨m2, t5, t6, t7, t8⟩ := t2.wr hV (p := s8 b D.length + 4) (w := I.V q) (by omega) (by omega) hb.lo (by omega) (v28 pq.2 pq.1)
    refine wp_upd (m := m1) (by show st32 C s1.mem (b + nw D.length <<< (3 : Nat)) (I.V p) = _; rw [s8_eq _ (by omega)]; exact t1)
      (wp_upd (m := m2) (by show st32 C m1 (b + nw D.length <<< (3 : Nat) + 4) (I.V q) = _; rw [s8_eq _ (by omega)]; exact t5) (wp_pure ⟨?_, k1, t6, ?_⟩))
    · rw [hd, List.length_append]
      show _ :: _ :: _ :: _ :: (nw D.length + 1) :: _ = _
      rw [show nw D.length + 1 = nw (D.length + 1) from (BitVec.ofNat_add _ _).symm]; rfl
    · rw [hd]
      intro j z hz
      by_cases hj : j < D.length
      · rw [List.getElem?_append_left hj] at hz
        obtain ⟨y1, y2⟩ := hp j z hz
        have c0 := s8_nat (p := b) (j := j) (by omega)
        have c4 : (s8 b j + 4).toNat = b.toNat + 8 * j + 4 := by rw [← c0]; exact addK _ 4 (by omega)
        have nn1 : ∀ {q1 q2 : W}, q1.toNat ≠ q2.toNat → q1 ≠ q2 := fun a e => a (by rw [e])
        exact ⟨(t8 _ (by omega) (nn1 (by omega))).trans ((t4 _ (by omega) (nn1 (by omega))).trans y1), (t8 _ (by omega) (nn1 (by omega))).trans ((t4 _ (by omega) (nn1 (by omega))).trans y2)⟩
      · have hj' : j = D.length := by
          have := (List.getElem?_eq_some_iff.mp hz).1
          rw [List.length_append] at this; simp only [List.length_cons, List.length_nil] at this; omega
        subst hj'
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hz
        obtain rfl := Option.some.inj hz
        exact ⟨(t8 _ (by omega) (fun e => by have := congrArg BitVec.toNat e; omega)).trans t3, t7⟩
  · obtain rfl : p = q := hinj mx my (Decidable.byContradiction e)
    rw [ite_eq_left rfl, List.append_nil] at hd
    exact wp_pure ⟨by rw [hd], Nat.le_trans (Nat.sub_le _ _) k1, hm.dec, by rw [hd]; exact hp⟩
  · rintro _ s2 ⟨rfl, c1, c2, c3⟩
    exact wp_pure ⟨k + 1, hk', by rw [← k4]; rfl, c1, c2, c3⟩

/-- **One pair**: both inferences, both proof tests, the comparison. -/
theorem scPair_wp {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Pf : Nat × Nat → Nat → K Bool} {Cu : Nat × Nat → Nat → Nat → K Bool} {c : Lsp}
    (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hIn : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N)
    (hPf : PrfB hctx hD hX slot S (T.withLsp c) Pf nn N) (hCu : BinAt hctx hD hX slot S (T.withLsp c) (nm [99, 111, 110, 118, 95, 117]) Cu nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {p q : Nat} (hp : VOK fs p) (hq : VOK fs q) (hne : p ≠ q) {k w3 w4 w5 b0 : W} {r : List W}
    (h1 : ld32 C s.mem (b0 + k <<< (3 : Nat)) = some (I.V p)) (h2 : ld32 C s.mem (b0 + k <<< (3 : Nat) + 4) = some (I.V q)) {Q : SR → St σ → Prop}
    (hQ : ∀ s' (x : Bool) fs' I' ty', s'.clock ≤ N → EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      Runs (fun i => pairEq2 (fun w => dropP2 (InP i) w) (Pf i) (Cu i) p q) fs x fs' → Q (if x = true then .norm (1 :: (k + 1) :: w3 :: w4 :: w5 :: b0 :: r) else .brk (0 :: k :: w3 :: w4 :: w5 :: b0 :: r)) s') :
    wp (scPair C (1 :: k :: w3 :: w4 :: w5 :: b0 :: r)) Q X s := by
  unfold scPair
  refine wp_ev (a := I.V p) (by exact h1) (wp_ev (a := I.V q) (by exact h2) (wp_popS (wp_seqS (wp_callC (N := N) hN (fun hl => infer_full_wp (s := s.dec) hG hIn (Nat.le_of_lt hl) h.dec hp) ?_))))
  rintro _ s1 k1 ⟨t1, fs1, I1, ty1, ⟨r1, -, -⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  have hq1 := vokUp st1.le hq
  have z := fun (hl : s1.dec.clock < N) => infer_full_wp (s := s1.dec) hG hIn (Nat.le_of_lt hl) st1.pre.dec hq1
  rw [st1.ext.V q hq.2] at z
  refine wp_pure (wp_seqS (wp_callC (N := N) k1 z ?_))
  rintro _ s2 k2 ⟨t2, fs2, I2, ty2, ⟨r2, -, -⟩, st2⟩
  have st2 := st1.trans (s2 := s2) st2
  have hp2 := vokUp st2.le hp; have hq2 := vokUp st2.le hq
  have ep := st2.ext.V p hp.2; have eq' := st2.ext.V q hq.2
  refine wp_pure ?_
  unfold scPrf
  have z := fun (hl : s2.dec.clock < N) => hPf ty2 b s2.dec I2 fs2 p hl st2.pre.dec hp2
  rw [ep] at z
  refine wp_callC (N := N) k2 z ?_
  rintro w s3 k3 ⟨x1, fs3, I3, ty3, ⟨r3, hw⟩, st3⟩
  have st3 := st2.trans (s2 := s3) st3
  refine wp_popS (wp_seqM (fun vs s' => ∃ both : W, vs = [both, I.V q, I.V p, 1, k, w3, w4, w5, b0] ++ r ∧ s'.clock ≤ N ∧ ∃ fs4 I4 ty4, EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty4 s' I4 fs4 ∧
    (both = 0 → ∀ x fs', Runs (fun i => Cu i p q) fs4 x fs' → Runs (fun i => pairEq2 (fun w => dropP2 (InP i) w) (Pf i) (Cu i) p q) fs x fs') ∧
    (both ≠ 0 → Runs (fun i => pairEq2 (fun w => dropP2 (InP i) w) (Pf i) (Cu i) p q) fs true fs4)) (wp_ite (fun w0 => ?_) fun w0 => ?_) ?_)
  · obtain rfl := hw.mp w0
    exact wp_pure ⟨w, rfl, k3, fs3, I3, ty3, st3, fun _ x fs' hc => runs_pairEq hne (Nat.ne_of_gt hp.1) (Nat.ne_of_gt hq.1) r1 r2 (runs_pr_f r3 hc), fun z => absurd w0 z⟩
  · obtain rfl : x1 = true := by
      cases x1 with
      | true => rfl
      | false => exact absurd (hw.mpr rfl) w0
    have hq3 := vokUp st3.le hq
    have z := fun (hl : s3.dec.clock < N) => hPf ty3 b s3.dec I3 fs3 q hl st3.pre.dec hq3
    rw [st3.ext.V q hq.2] at z
    refine wp_callC (N := N) k3 z ?_
    rintro w' s4 k4 ⟨x2, fs4, I4, ty4, ⟨r4, hw'⟩, st4⟩
    have st4 := st3.trans (s2 := s4) st4
    refine wp_pure ⟨w', rfl, k4, fs4, I4, ty4, st4, fun z x fs' hc => ?_, fun z => ?_⟩
    · obtain rfl := hw'.mp z
      exact runs_pairEq hne (Nat.ne_of_gt hp.1) (Nat.ne_of_gt hq.1) r1 r2 (runs_pr_tf r3 r4 hc)
    · obtain rfl : x2 = true := by
        cases x2 with
        | true => rfl
        | false => exact absurd (hw'.mpr rfl) z
      exact runs_pairEq hne (Nat.ne_of_gt hp.1) (Nat.ne_of_gt hq.1) r1 r2 (runs_pr_tt r3 r4)
  rintro _ s4 ⟨both, rfl, k4, fs4, I4, ty4, st4, c0, c1⟩
  have hp4 := vokUp st4.le hp; have hq4 := vokUp st4.le hq
  refine wp_seqS (wp_ite (fun z => ?_) fun z => wp_pure (wp_pure (hQ s4 true fs4 I4 ty4 k4 st4 (c1 z))))
  have z' := fun (hl : s4.dec.clock < N) => hCu ty4 b s4.dec I4 fs4 p q hl st4.pre.dec hp4 hq4
  rw [st4.ext.V p hp.2, st4.ext.V q hq.2] at z'
  refine wp_callC (N := N) k4 z' ?_
  rintro w s5 k5 ⟨x, fs5, I5, ty5, ⟨r5, rfl⟩, st5⟩
  have st5 := st4.trans (s2 := s5) st5
  have R := c0 z x fs5 r5
  cases x with
  | false => exact wp_ite (fun _ => wp_pure (hQ s5 false fs5 I5 ty5 k5 st5 R)) fun q => absurd rfl q
  | true => exact wp_ite (fun q => absurd q (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure (wp_pure (hQ s5 true fs5 I5 ty5 k5 st5 R))

theorem PrsIn.frame {m m' : W → W} {ds : List (Nat × Nat)} (h : PrsIn C m I b ds) (hb : TopOK b) (hl : ds.length ≤ 64) (hm : ∀ a : W, SSBn ≤ a.toNat → a.toNat < 148176371712 → m' a = m a) : PrsIn C m' I b ds := by
  intro j p hp
  obtain ⟨h1, h2⟩ := h j p hp
  have hj := (List.getElem?_eq_some_iff.mp hp).1
  have e1 := hb.lo; have e2 := hb.hi; have e3 := hb.al
  have e4 : SSE = 148176367616 := rfl
  have e5 : SSBn = 143881404416 := rfl
  have a0 := s8_nat (p := b) (j := j) (by omega)
  have a4 : (s8 b j + 4).toNat = b.toNat + 8 * j + 4 := by rw [← a0]; exact addK _ 4 (by omega)
  have q0 := align8_toNat (s8 b j); have q4 := align8_toNat (s8 b j + 4)
  exact ⟨(Memo.ld32_congr (by omega) (hm _ (by omega) (by omega))).trans h1, (Memo.ld32_congr (by omega) (hm _ (by omega) (by omega))).trans h2⟩

/-- The pair is new on the stack. -/
theorem SipRep.push {m : W → W} {l : List (Nat × Nat)} {u v : Nat} (h : SipRep m I fs l) (hl : l.length < 1048576) (hu : VOK fs u) (hv : VOK fs v) :
    SipRep (upd1 (upd1 m (s8 SIPB l.length) (pair (I.V u) (I.V v))) SIPN (nw l.length + 1)) I (setT (setSip ((u, v) :: l)) fs) ((u, v) :: l) where
  eq := rfl
  ok p hp := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hu, hv⟩
    · exact h.ok p hp
  cnt := by rw [upd1_self]; exact (BitVec.ofNat_add _ _).symm
  lt := hl
  prs i p hp := by
    have hS : SIPN.toNat = 68719477928 := rfl
    have hi : i < l.length + 1 := by have := (List.getElem?_eq_some_iff.mp hp).1; simpa using this
    have n1 := sip_nat (i := i) (by omega); have n2 := sip_nat hl
    rw [upd1_ne _ _ (ne_of_toNat (by omega))]
    rw [List.reverse_cons] at hp
    by_cases e : i < l.length
    · rw [List.getElem?_append_left (by simpa using e)] at hp
      rw [upd1_ne _ _ (ne_of_toNat (by omega))]; exact h.prs i p hp
    · obtain rfl : i = l.length := by omega
      rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self] at hp
      obtain rfl := Option.some.inj hp
      exact upd1_self _ _ _

/-- The pair is taken off. -/
theorem SipRep.pop {m : W → W} {l : List (Nat × Nat)} {p : Nat × Nat} (h : SipRep m I fs (p :: l)) : SipRep (upd1 m SIPN (nw l.length)) I (setT (setSip l) fs) l where
  eq := rfl
  ok q hq := h.ok q (List.mem_cons_of_mem _ hq)
  cnt := upd1_self _ _ _
  lt := by have := h.lt; rw [List.length_cons] at this; omega
  prs i q hq := by
    have hS : SIPN.toNat = 68719477928 := rfl
    have hi : i < l.length := by have := (List.getElem?_eq_some_iff.mp hq).1; simpa using this
    have hl := h.lt; rw [List.length_cons] at hl
    have n1 := sip_nat (i := i) (by omega)
    rw [upd1_ne _ _ (ne_of_toNat (by omega))]
    exact h.prs i q (by rw [List.reverse_cons, List.getElem?_append_left (by simpa using hi)]; exact hq)

variable {Tb : RestSvc σ (lvlSvc hctx hD hX slot S).A} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Pf : Nat × Nat → Nat → K Bool} {Cu : Nat × Nat → Nat → Nat → K Bool} {c : Lsp} {l : List (Nat × Nat)}

/-- The loop over the pairs, with the services of the machine. -/
def lpD (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Pf : Nat × Nat → Nat → K Bool) (Cu : Nat × Nat → Nat → Nat → K Bool) (ds : List (Nat × Nat)) (i : Nat × Nat) : K Bool :=
  loopD (fun w => dropP2 (InP i) w) (Pf i) (Cu i) ds

/-- **What `same_closure` calls**, for every stack of pairs in progress. -/
structure SmCtx (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar)
    (Tb : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) (InP : Nat × Nat → Nat → K (T2 × Pend2)) (Pf : Nat × Nat → Nat → K Bool) (Cu : Nat × Nat → Nat → Nat → K Bool) (N : Nat) : Prop where
  env : EnvN (lvlSvc hctx hD hX slot S)
  free : SipFree Tb
  cheap : ∀ {g m φ I fs}, Tb.J g m φ I fs → ld64 C m 68719477808 = some 0
  inv : ∀ l, InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) (Tb.withSip l) InP nn N
  prf : ∀ l c, PrfB hctx hD hX slot S ((Tb.withSip l).withLsp c) Pf nn N
  cu : ∀ l c, BinAt hctx hD hX slot S ((Tb.withSip l).withLsp c) (nm [99, 111, 110, 118, 95, 117]) Cu nn N

set_option maxHeartbeats 2000000 in
/-- **The pair is pushed, the entries are compared, the pair is taken off.** -/
theorem scPush_wp (H : SmCtx hctx hD hX slot S Tb nn InP Pf Cu N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v)
    (hnew : (u, v) ∉ l) {ds : List (Nat × Nat)} (hl : ds.length ≤ 64) (hd : ∀ p ∈ ds, VOK fs p.1 ∧ VOK fs p.2 ∧ p.1 ≠ p.2) (hp : PrsIn C s.mem I b ds) {r : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' x fs' I' ty', EStep (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun i => sipGuard2 u v (lpD InP Pf Cu ds i)) fs x fs' → Q (.retv (bw x)) s') :
    wp (scPush C (pair (I.V u) (I.V v) :: nw l.length :: nw ds.length :: b :: r)) Q X s := by
  have hV := H.env
  have R := h.tab.1.2
  have hS : SIPN.toNat = 68719477928 := rfl
  have e1 := h.top.lo; have e2 := h.top.hi; have e3 := h.top.al
  have e4 : SSE = 148176367616 := rfl
  have e5 : SSBn = 143881404416 := rfl
  have e6 := GSS_nat
  have rl := R.lt
  unfold scPush
  refine wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun q => ?_
  have hlt : l.length < 1048576 := by
    have q : ¬ (1048576 : W) ≤ nw l.length := q
    rw [BitVec.le_def, nw_toNat (by omega), show (1048576 : W).toNat = 1048576 from rfl] at q; omega
  have n1 := sip_nat hlt
  have hs1 : st64 C s.mem (149258502144 + nw l.length <<< (3 : Nat)) (pair (I.V u) (I.V v)) = some (upd1 s.mem (s8 SIPB l.length) (pair (I.V u) (I.V v))) := by
    rw [show (149258502144 : W) + nw l.length <<< (3 : Nat) = s8 SIPB l.length from s8_eq _ (by omega), st64_upd1, ite_eq_left (sip_dom hD hlt)]
  have hs2 : st64 C (upd1 s.mem (s8 SIPB l.length) (pair (I.V u) (I.V v))) 68719477928 (nw l.length + 1) = some (upd1 (upd1 s.mem (s8 SIPB l.length) (pair (I.V u) (I.V v))) SIPN (nw l.length + 1)) := by
    rw [show (68719477928 : W) = SIPN from rfl, st64_upd1, ite_eq_left (sipn_dom hD)]
  have R1 := R.push hlt hu hv
  have hmo : ∀ q, ¬ SipOwn q → upd1 (upd1 s.mem (s8 SIPB l.length) (pair (I.V u) (I.V v))) SIPN (nw l.length + 1) q = s.mem q := fun q hq => by
    rw [upd1_ne _ _ fun e => hq (.inr e), upd1_ne _ _ fun e : q = s8 SIPB l.length => hq (by rw [e]; exact sip_own hlt)]
  refine wp_upd (m := _) (by exact hs1) (wp_upd (m := _) (by exact hs2) ?_)
  generalize upd1 (upd1 s.mem (s8 SIPB l.length) (pair (I.V u) (I.V v))) SIPN (nw l.length + 1) = mP at R1 hmo
  have stP := h.sip (s' := { s with mem := mP }) hV H.free (.refl _) hmo R1
  have hpP : PrsIn C mP I b ds := hp.frame h.top hl fun a a1 a2 => hmo a fun c => by have := c.num; omega
  have a2 := s8_nat (p := b) (j := ds.length) (by omega)
  refine wp_ite (fun _ => wp_throw (stP.pre.evc.hX _ _)) fun q => ?_
  have hb2 : (s8 b ds.length).toNat ≤ 148176367616 := by
    have q : ¬ (148176367616 : W) < b + nw ds.length <<< (3 : Nat) := q
    rw [s8_eq _ (by omega), BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at q; omega
  have hT2 : TopOK (s8 b ds.length) := ⟨by omega, by omega, by omega⟩
  obtain ⟨g1, g2⟩ := (EMid.refl stP.pre).room hV hT2 (by omega)
  refine wp_upd (m := _) (by show st64 C mP GSS (b + nw ds.length <<< (3 : Nat)) = _; rw [s8_eq _ (by omega)]; exact g1) ?_
  have hpP : PrsIn C (upd1 mP GSS (s8 b ds.length)) I b ds := hpP.frame h.top hl fun a a1 a2 => upd1_ne _ _ (ne_of_toNat (by omega))
  have hdP : ∀ p ∈ ds, p.1 < (setT (setSip ((u, v) :: l)) fs).vals.size ∧ p.2 < (setT (setSip ((u, v) :: l)) fs).vals.size := fun p hp => ⟨(vokUp stP.le (hd p hp).1).2, (vokUp stP.le (hd p hp).2.1).2⟩
  have hvP : ∀ p ∈ ds, VOK (setT (setSip ((u, v) :: l)) fs) p.1 ∧ VOK (setT (setSip ((u, v) :: l)) fs) p.2 := fun p hp => ⟨vokUp stP.le (hd p hp).1, vokUp stP.le (hd p hp).2.1⟩
  have hsip : fs.c.t.sip = l := R.eq
  generalize hfP : setT (setSip ((u, v) :: l)) fs = fsP at stP g2 hdP hvP
  refine wp_popS (wp_seqM (fun vs s' => ∃ (x : Bool) (kk : W), vs = bw x :: kk :: pair (I.V u) (I.V v) :: nw l.length :: nw ds.length :: b :: r ∧ ∃ fs1 I1 ty1,
    EMid (lvlSvc hctx hD hX slot S) ((Tb.withSip ((u, v) :: l)).withLsp c) nn ty b (s8 b ds.length) mP s.ffi I fsP ty1 s' I1 fs1 ∧ Runs (lpD InP Pf Cu ds) fsP x fs1)
    (wp_while (fun vs s' => ∃ k, k ≤ ds.length ∧ vs = 1 :: nw k :: pair (I.V u) (I.V v) :: nw l.length :: nw ds.length :: b :: r ∧ s'.clock ≤ N ∧ ∃ fs1 I1 ty1,
      EMid (lvlSvc hctx hD hX slot S) ((Tb.withSip ((u, v) :: l)).withLsp c) nn ty b (s8 b ds.length) mP s.ffi I fsP ty1 s' I1 fs1 ∧ PrsIn C s'.mem I1 b ds ∧
      ∀ x fs', Runs (lpD InP Pf Cu (ds.drop k)) fs1 x fs' → Runs (lpD InP Pf Cu ds) fsP x fs') ?_ ⟨0, Nat.zero_le _, rfl, hN, fsP, I, ty, g2, hpP, fun _ _ q => q⟩) ?_)
  · rintro _ s1 ⟨k, hk, rfl, k1, fs1, I1, ty1, hm, hp1, hgo⟩
    have clt : (nw k < nw ds.length) ↔ k < ds.length := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
    refine ⟨_, rfl, fun cc => ?_, fun cc => ?_⟩
    · have hk' : ¬ k < ds.length := fun d => by
        have cc : (if nw k < nw ds.length then (1 : W) else 0) = 0 := cc
        rw [ite_eq_left (clt.mpr d)] at cc; exact absurd cc (by decide)
      obtain rfl : k = ds.length := by omega
      exact ⟨true, _, rfl, fs1, I1, ty1, hm, hgo true fs1 (by rw [List.drop_length]; exact .pure _ _)⟩
    have hk' : k < ds.length := Decidable.byContradiction fun d => cc (ite_eq_right fun e : nw k < nw ds.length => d (clt.mp e))
    have gk : ds[k]? = some ds[k] := List.getElem?_eq_getElem hk'
    have mk : ds[k] ∈ ds := List.getElem_mem hk'
    rw [List.drop_eq_getElem_cons hk'] at hgo
    generalize ds[k] = p at gk mk hgo
    obtain ⟨p, q⟩ := p
    obtain ⟨m1, m2⟩ := hp1 k _ gk
    refine scPair_wp (s := s1.dec) (T := Tb.withSip ((u, v) :: l)) (fun hj => H.cheap hj.1) (H.inv _) (H.prf _ c) (H.cu _ c) (Nat.le_trans (Nat.sub_le _ _) k1) hm.pre.dec (vokUp hm.le (hvP _ mk).1) (vokUp hm.le (hvP _ mk).2) (hd _ mk).2.2
      (by rw [s8_eq _ (by omega)]; exact m1) (by rw [s8_eq _ (by omega)]; exact m2) ?_
    intro s2 x fs2 I2 ty2 k2 st hr
    have st : EStep (lvlSvc hctx hD hX slot S) ((Tb.withSip ((u, v) :: l)).withLsp c) nn ty1 (s8 b ds.length) s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st
    have hm2 := hm.step st
    cases x with
    | false => exact ⟨false, _, rfl, fs2, I2, ty2, hm2, hgo false fs2 (runs_and_f hr)⟩
    | true =>
      refine ⟨k + 1, hk', ?_, k2, fs2, I2, ty2, hm2, hp1.keep (fs := fs1) st.keep st.ext (fun p hp => ⟨hm.le.vlt (hdP p hp).1, hm.le.vlt (hdP p hp).2⟩) h.top (by omega), fun x fs' h' => hgo x fs' (runs_and_t hr h')⟩
      rw [show nw (k + 1) = nw k + 1 from BitVec.ofNat_add _ _]
  · rintro _ s1 ⟨x, kk, rfl, fs1, I1, ty1, hm, hr⟩
    have st1 := hm.pop hV h.top
    have R2 := st1.pre.tab.1.2.pop
    have hs3 : st64 C (upd1 s1.mem GSS b) 68719477928 (nw l.length) = some (upd1 (upd1 s1.mem GSS b) SIPN (nw l.length)) := by
      rw [show (68719477928 : W) = SIPN from rfl, st64_upd1, ite_eq_left (sipn_dom hD)]
    have st2 := st1.pre.sip (s' := { s1 with mem := upd1 (upd1 s1.mem GSS b) SIPN (nw l.length) }) hV H.free (.refl _) (fun q hq => upd1_ne _ _ fun e => hq (.inr e)) R2
    subst hfP
    unfold scEnd
    refine wp_upd (m := upd1 s1.mem GSS b) (by show st64 C s1.mem GSS b = _; rw [st64_upd1, ite_eq_left hm.pre.ss.2]) (wp_upd (m := _) (by exact hs3) (wp_pure ?_))
    exact hQ _ x _ I1 ty1 ((stP.trans st1).trans' st2) (runs_scguard hsip hnew hr)

set_option maxHeartbeats 1000000 in
/-- **The guard**: a pair in progress is not tried again. -/
theorem scGuard_wp (H : SmCtx hctx hD hX slot S Tb nn InP Pf Cu N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v)
    {ds : List (Nat × Nat)} (h0 : ds ≠ []) (hl : ds.length ≤ 64) (hd : ∀ p ∈ ds, VOK fs p.1 ∧ VOK fs p.2 ∧ p.1 ≠ p.2) (hp : PrsIn C s.mem I b ds) {w2 w3 w4 w5 w6 w7 : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s' x fs' I' ty', EStep (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs' → Runs (fun i => sipGuard2 u v (lpD InP Pf Cu ds i)) fs x fs' → Q (.retv (bw x)) s') :
    wp (scGuard C (nw ds.length :: b :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: I.V u :: I.V v :: [])) Q X s := by
  have R := h.tab.1.2
  have rl := R.lt
  have hS : SIPN.toNat = 68719477928 := rfl
  have h0' : 0 < ds.length := List.length_pos_iff.mpr h0
  unfold scGuard
  refine wp_ite (fun q => absurd (nw_inj (b := 0) (by omega) (by decide) q) (by omega)) fun _ => ?_
  have rn : ld64 C s.mem 68719477928 = some (nw l.length) := by
    show ld64 C s.mem SIPN = _; rw [ld64, ite_eq_left (sipn_dom hD), R.cnt]
  refine wp_ev (a := nw l.length) (by exact rn) (wp_popS (wp_seqI (fun vs s' => vs = pair (I.V u) (I.V v) :: nw l.length :: nw ds.length :: b :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: I.V u :: I.V v :: [] ∧
    s'.clock ≤ N ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (u, v) ∉ l) (wp_popS ?_) ?_))
  · refine wp_while (fun vs s' => ∃ i, i ≤ l.length ∧ vs = s8 SIPB l.length :: s8 SIPB i :: pair (I.V u) (I.V v) :: nw l.length :: nw ds.length :: b :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: I.V u :: I.V v :: [] ∧
      s'.clock ≤ N ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∀ j p, j < i → l.reverse[j]? = some p → p ≠ (u, v)) ?_
      ⟨0, Nat.zero_le _, by rw [← s8_eq SIPB (by omega : l.length < 2 ^ 32)]; rfl, hN, rfl, rfl, fun _ _ q => absurd q (Nat.not_lt_zero _)⟩
    rintro _ s1 ⟨i, hi, rfl, k1, m1, m2, hno⟩
    have hbase : SIPB.toNat = 149258502144 := rfl
    have ni : (s8 SIPB i).toNat = 149258502144 + 8 * i := by rw [s8_nat (by omega)]; rfl
    have nl : (s8 SIPB l.length).toNat = 149258502144 + 8 * l.length := by rw [s8_nat (by omega)]; rfl
    have clt : (s8 SIPB i < s8 SIPB l.length) ↔ i < l.length := by rw [BitVec.lt_def, ni, nl]; omega
    refine ⟨_, rfl, fun cc => ?_, fun cc => ?_⟩
    · have hk' : ¬ i < l.length := fun d => by
        have cc : (if s8 SIPB i < s8 SIPB l.length then (1 : W) else 0) = 0 := cc
        rw [ite_eq_left (clt.mpr d)] at cc; exact absurd cc (by decide)
      obtain rfl : i = l.length := by omega
      refine ⟨rfl, k1, m1, m2, fun hm => ?_⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_reverse.mpr hm)
      exact hno j _ (by simpa using (List.getElem?_eq_some_iff.mp hj).1) hj rfl
    have hk' : i < l.length := Decidable.byContradiction fun d => cc (ite_eq_right fun e : s8 SIPB i < s8 SIPB l.length => d (clt.mp e))
    have gk : l.reverse[i]? = some (l.reverse[i]'(by simpa using hk')) := List.getElem?_eq_getElem _
    generalize l.reverse[i]'(by simpa using hk') = p at gk
    have hpl := R.ok p (List.mem_reverse.mp (List.mem_of_getElem? gk))
    have r1 := R.prs i p gk
    have v32 : ∀ {z}, VOK fs z → (I.V z).toNat < 2 ^ 32 := fun a => Nat.lt_trans (h.V28 a) (by decide)
    refine wp_ev (a := pair (I.V p.1) (I.V p.2)) (by show ld64 C s1.mem (s8 SIPB i) = _; rw [m1, ld64, ite_eq_left (sip_dom hD (by omega)), r1]) (wp_ite (fun q => ?_) fun q => ?_)
    · obtain ⟨q1, q2⟩ := Memo.pair_inj (v32 hpl.1) (v32 hpl.2) (v32 hu) (v32 hv) q
      have e1 := h.V_inj hpl.1 hu q1; have e2 := h.V_inj hpl.2 hv q2
      have hm : (u, v) ∈ l := by rw [← e1, ← e2]; exact List.mem_reverse.mp (List.mem_of_getElem? gk)
      exact wp_pure (hQ s1.dec false fs I ty ((EStep.refl h).at m1 m2) (runs_guard_in (by rw [R.eq]; exact hm)))
    · refine wp_pure ⟨i + 1, hk', by rw [← s8_succ]; rfl, Nat.le_trans (Nat.sub_le _ _) k1, m1, m2, fun j p' hj hp' => ?_⟩
      by_cases e : j = i
      · subst e
        obtain rfl := Option.some.inj (gk.symm.trans hp')
        rintro rfl; exact q rfl
      · exact hno j p' (by omega) hp'
  · rintro _ s1 ⟨rfl, k1, m1, m2, hnew⟩
    refine scPush_wp H k1 (h.at m1 m2) hu hv hnew hl hd (by rw [m1]; exact hp) fun s' x fs' I' ty' st hr => hQ s' x fs' I' ty' ?_ hr
    exact ((EStep.refl h).at m1 m2).trans st

set_option maxHeartbeats 2000000 in
/-- **`same_closure`** at two values that differ.  It may give up: two entries that are different numbers end it. -/
theorem same_closure_wp (H : SmCtx hctx hD hX slot S Tb nn InP Pf Cu N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) (hne : u ≠ v) :
    wp (Nm.l_same_closure C (I.V u) (I.V v)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => NM.L2.try2 (same2 (fun w => dropP2 (InP k) w) (Pf k) (Cu k) u v)) fs r fs' ∧ x = bw r) s') X s := by
  obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2; obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨g1, gu⟩ := h.vtag hu.1 hru; obtain ⟨g2, gv⟩ := h.vtag hv.1 hrv
  have miss : ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → SameAt fs u v none → ERes (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => NM.L2.try2 (same2 (fun w => dropP2 (InP k) w) (Pf k) (Cu k) u v)) fs r fs' ∧ (0 : W) = bw r) s' := fun s' e1 e2 hs =>
    ⟨false, fs, I, ty, ⟨runs_try (runs_same (In := fun k w => dropP2 (InP k) w) h.cok h.cok (.refl _) hu hs (.pure _ _)), rfl⟩, (EStep.refl h).at e1 e2⟩
  rw [same_text]
  refine wp_ev (a := tagW ru) (by exact g1) (wp_ev (a := tagW rv) (by exact g2) (wp_ite (fun q => wp_pure (miss s rfl rfl ?_)) fun q => ?_))
  · have au := isApp_tag hru gu; have av := isApp_tag hrv gv
    refine .inr ⟨?_, ?_⟩
    · unfold closPair
      cases e1 : NM.L2.closOf fs u with
      | none => rfl
      | some k1 =>
        cases e2 : NM.L2.closOf fs v with
        | none => rfl
        | some k2 =>
          obtain ⟨cu0, cu⟩ := h.closRd hu hru; obtain ⟨cv0, cv⟩ := h.closRd hv hrv
          have t1 : tagW ru = 13 ∨ tagW ru = 8 ∨ tagW ru = 9 := Decidable.byContradiction fun z => by rw [cu0 z] at e1; exact nomatch e1
          have t2 : tagW rv = 13 ∨ tagW rv = 8 ∨ tagW rv = 9 := Decidable.byContradiction fun z => by rw [cv0 z] at e2; exact nomatch e2
          obtain ⟨k, n, f, c1, -, -, -, -, c6⟩ := cu t1
          obtain ⟨k', m, g, d1, -, -, -, -, d6⟩ := cv t2
          obtain rfl := Option.some.inj (c1.symm.trans e1); obtain rfl := Option.some.inj (d1.symm.trans e2)
          refine ite_eq_right fun z => q ?_
          have z1 := z.1
          rcases c6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases d6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd z1 (by decide)
    · cases e1 : NM.L2.isAppAt fs u with
      | false => exact orgPair_noapp h.cok e1
      | true =>
        cases e2 : orgOf2 fs v with
        | none => unfold orgPair2; rw [e2]; cases orgOf2 fs u <;> rfl
        | some o => exact absurd ((au.mp e1).trans (av.mp (NM.L2.orgOf2_app h.cok e2)).symm) q
  have ht : tagW ru = tagW rv := Decidable.byContradiction q
  refine wp_retS (wp_seqI _ (scSides_wp hN h hu hv hru hrv ht (Q := retQ _) fun s' e1 e2 hs => miss s' e1 e2 hs) ?_)
  rintro _ s1 ⟨m1, m2, k1, f, g, x, y, hx, hy, rfl, hs, hxy⟩
  have st0 : EStep (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b s.mem s.ffi I fs ty s1 I fs := (EStep.refl h).at m1 m2
  have h1 := st0.pre
  obtain ⟨i1, i2, a1, a2, c1, c2, t1, t2, t3, t4, t5, t6, key, t7, t8, -, -⟩ := h1.frames_test hx hy
  have sh : shapeOf fs f g = if x.inst = y.inst ∧ slotsShape2 x.slots y.slots = true then some (x.slots, y.slots) else none := by unfold shapeOf; rw [hx, hy]
  have bad : ¬ (i1 = i2 ∧ a1 = a2 ∧ c1 = c2) → SameAt fs u v none := fun z => by rw [sh, ite_eq_right fun w => z (key.mpr w)] at hs; exact hs
  unfold scTest
  refine wp_ev (a := i1) (by exact t1) (wp_ev (a := i2) (by exact t2) (wp_ite (fun q => wp_pure (miss s1 m1 m2 (bad fun z => q z.1))) fun q1 => ?_))
  refine wp_ev (a := a1) (by exact t3) (wp_ev (a := a2) (by exact t4) (wp_ite (fun q => wp_pure (miss s1 m1 m2 (bad fun z => q z.2.1))) fun q2 => ?_))
  refine wp_ev (a := c1) (by exact t5) (wp_ev (a := c2) (by exact t6) (wp_ite (fun q => wp_pure (miss s1 m1 m2 (bad fun z => q z.2.2))) fun q3 => ?_))
  obtain ⟨w1, w2⟩ := key.mp ⟨Decidable.byContradiction q1, Decidable.byContradiction q2, Decidable.byContradiction q3⟩
  rw [sh, ite_eq_left ⟨w1, w2⟩] at hs
  have hen := dfs_ents w2
  have hel : (fPack x.slots).entries.length = (fPack y.slots).entries.length := by
    have w2 := w2
    unfold slotsShape2 at w2
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at w2
    refine filter_len ?_
    show List.map _ _ = List.map _ _
    rw [List.map_take, List.map_take]; exact congrArg _ w2.1
  have hds0 : dfs (fPack x.slots).entries (fPack y.slots).entries ≠ [] := fun e => by
    have : x.slots = y.slots := dfs_nil (shape_len w2) (hen.trans e)
    exact hne (hxy (by cases x; cases y; simp only at w1 this; rw [w1, this]))
  have hdl := Nat.le_trans (dfs_len (fPack x.slots).entries (fPack y.slots).entries) t8
  have hdv : ∀ p ∈ dfs (fPack x.slots).entries (fPack y.slots).entries, VOK fs p.1 ∧ VOK fs p.2 ∧ p.1 ≠ p.2 := fun p hp => by
    obtain ⟨z1, z2, z3⟩ := dfs_mem hp
    have y1 := List.mem_filter.mp z1; have y2 := List.mem_filter.mp z2
    exact ⟨⟨Nat.pos_of_ne_zero (by simpa using y1.2), (h.wf.frames f x hx).2 _ (List.mem_of_mem_take y1.1)⟩, ⟨Nat.pos_of_ne_zero (by simpa using y2.2), (h.wf.frames g y hy).2 _ (List.mem_of_mem_take y2.1)⟩, z3⟩
  unfold scTail
  refine wp_ev (a := nw (fPack x.slots).entries.length) (by exact t7) (wp_ev (a := b) (by exact h1.ss.1) (wp_popS (wp_seqI (fun vs s' => vs = nw (dfs (fPack x.slots).entries (fPack y.slots).entries).length :: b ::
      nw (fPack x.slots).entries.length :: I.F g <<< (3 : Nat) :: I.F f <<< (3 : Nat) :: [I.F g, I.F f, tagW ru, I.V u, I.V v] ∧ s'.clock ≤ N ∧ EMid (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b b s1.mem s1.ffi I fs ty s' I fs ∧
      PrsIn C s'.mem I b (dfs (fPack x.slots).entries (fPack y.slots).entries))
    (wp_popS (scEnt_wp H.env h1.top k1 h1 hx hy hel _ (fun s' j1 j2 j3 => ⟨rfl, j1, j2, j3⟩) fun s' _ hm => ⟨false, fs, I, ty, ⟨runs_try_no _ fs, rfl⟩, st0.trans ⟨hm.sf, hm.ext, hm.nodes, hm.grow, hm.le, hm.gh, hm.pre, hm.keep⟩⟩)) ?_)))
  rintro _ s2 ⟨rfl, k2, hm, hp⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) ((Tb.withSip l).withLsp c) nn ty b s.mem s.ffi I fs ty s2 I fs := st0.trans ⟨hm.sf, hm.ext, hm.nodes, hm.grow, hm.le, hm.gh, hm.pre, hm.keep⟩
  refine scGuard_wp H k2 hm.pre hu hv hds0 hdl hdv hp fun s' r fs' I' ty' st hr => ⟨r, fs', I', ty', ⟨runs_try (runs_same (In := fun k w => dropP2 (InP k) w) h.cok st.pre.cok st.le hu hs ?_), rfl⟩, st1.trans st⟩
  refine hr.eq fun k => ?_
  show sipGuard2 u v (entriesEq2 _ _ _ x.slots y.slots) fs = _
  have : entriesEq2 (fun w => dropP2 (InP k) w) (Pf k) (Cu k) x.slots y.slots = lpD InP Pf Cu (dfs (fPack x.slots).entries (fPack y.slots).entries) k := funext fun s => by
    rw [entries_dfs _ _ _ (shape_len w2), hen]; rfl
  rw [this]
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.scPush_wp
#print axioms ConPanqueque.Lift.Stores.scGuard_wp
#print axioms ConPanqueque.Lift.Stores.same_closure_wp

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Start ConPanqueque.Lift.Lvl
open NM.L2 (K T2 Pend2 same2 dropP2)
/-- The contract that `cv_main` asks for. -/
theorem same_ne {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn N : Nat}
    {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {Tb : RestSvc σ (lvlSvc hctx hD hX slot S).A}
    {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Pf : Nat × Nat → Nat → K Bool} {Cu : Nat × Nat → Nat → Nat → K Bool} (H : SmCtx hctx hD hX slot S Tb nn InP Pf Cu N) (l : List (Nat × Nat)) (c : Lsp) :
    BinNe hctx hD hX slot S ((Tb.withSip l).withLsp c) (nm [115, 97, 109, 101, 95, 99, 108, 111, 115, 117, 114, 101]) (fun k u v => NM.L2.try2 (same2 (fun w => dropP2 (InP k) w) (Pf k) (Cu k) u v)) nn N := by
  intro ty b s I fs u v hl h hu hv hne
  unfold Fd; rw [Nm.F_same_closure hctx]
  exact same_closure_wp H (Nat.le_of_lt hl) h hu hv hne
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.same_ne
