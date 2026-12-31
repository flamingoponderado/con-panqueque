import ConPanqueque.Lift.Trial.MRun

/-!
# Trial: `whnf`

`whnf` asks the head machine first (`m_whnf`, a contract: `MwAt`), and leaves the other values to `whnf_g`.
The walk of `whnf_g`: `whnf_core_full`, then the literal readers, then one unfolding, until none of them moves; the ids passed are on the scratch
stack and get the result into their column `VW`.  `reduce_nat` and `unfold` are contracts (`LitAt`, `UnfAt`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD applyAll2 whnfCore2 whnf2 setT Sub)

variable {σ : Type}

theorem Fd_reduce_nat {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) :
    Fd (σ := σ) C Nm.prog (nm [114, 101, 100, 117, 99, 101, 95, 110, 97, 116]) [a0] = Nm.l_reduce_nat C a0 := by
  unfold Fd; rw [Nm.F_reduce_nat h]; rfl

theorem Fd_unfold {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) :
    Fd (σ := σ) C Nm.prog (nm [117, 110, 102, 111, 108, 100]) [a0] = Nm.l_unfold C a0 := by
  unfold Fd; rw [Nm.F_unfold h]; rfl

/-! ### The model's side -/

/-- The cell of `v` can take `r`. -/
def FreeW (fs : NM.L2.State) (v r : Nat) : Prop := NM.assoc v fs.c.t.w = none ∨ NM.assoc v fs.c.t.w = some r

section
variable {ops : AtomOps} {St : Nat → NM.L2.Steps} {fs fs1 fs2 fs3 : NM.L2.State} {v r e1 e2 : Nat}

/-- `reduce_nat` of the model. -/
noncomputable def litR (ops : AtomOps) (St : Nat → NM.L2.Steps) (v : Nat) (i : Nat × Nat) : K (Option Nat) := (St i.1).lit (whnf2 ops (St i.1) i.2) v
/-- `unfold` of the model. -/
noncomputable def unfR (ops : AtomOps) (St : Nat → NM.L2.Steps) (v : Nat) (i : Nat × Nat) : K (Option Nat) :=
  (St i.1).unf v >>= fun u => match u with
    | false => pure none
    | true => NM.L2.memo2 (NM.L2.getRed2 v) (NM.L2.putRed2 v)
        ((St i.1).delta v >>= fun p => applyAll2 ops (St i.1) i.2 p.1 p.2) >>= fun e => pure (some e)

noncomputable def wnBody (ops : AtomOps) (St : Nat → NM.L2.Steps) (v : Nat) (i : Nat × Nat) : K Nat :=
  fwR ops St v i >>= fun e1 => if e1 ≠ v then wnR ops St e1 i else litR ops St v i >>= fun o => match o with
    | some e2 => wnR ops St e2 i
    | none => unfR ops St v i >>= fun u => match u with
      | none => pure v
      | some e2 => wnR ops St e2 i

theorem runs0_wn_val (h : NM.L2.whnfK (rowD fs v).kind = true) : Runs0 (wnR ops St v) fs v fs := by
  refine ⟨1, fun (k, n) _ hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 1 ≤ n := hn; omega⟩
  show whnf2 ops (St k) (n + 1) v fs = _
  rw [whnf2, read_bind]
  simp only [h, ite_true]; rfl

theorem runs_wn_val (h : NM.L2.whnfK (rowD fs v).kind = true) : Runs (wnR ops St v) fs v fs := (runs0_wn_val h).runs

theorem whnf2_succ (h : NM.L2.whnfK (rowD fs v).kind = false) (i : Nat × Nat) :
    whnf2 ops (St i.1) (i.2 + 1) v fs =
      NM.L2.memoM2 (NM.L2.getW2 v) (NM.L2.putW2 v) (NM.L2.mach2 (whnf2 ops (St i.1) i.2) v) (wnBody ops St v i) fs := by
  rw [whnf2, read_bind]
  simp only [h, Bool.false_eq_true, ite_false]
  have e : (unfR ops St v i >>= fun u => match u with
      | none => (pure v : K Nat)
      | some e2 => wnR ops St e2 i) = ((St i.1).unf v >>= fun u => match u with
        | false => pure v
        | true => NM.L2.memo2 (NM.L2.getRed2 v) (NM.L2.putRed2 v)
            ((St i.1).delta v >>= fun p => applyAll2 ops (St i.1) i.2 p.1 p.2) >>= fun e2 => whnf2 ops (St i.1) i.2 e2) := by
    funext s
    unfold unfR
    refine (bind_assoc' _ _ _ s).trans ?_
    show NM.L2.K.bind _ _ s = NM.L2.K.bind _ _ s
    congr 1
    funext u s
    cases u with
    | false => exact pure_bind' _ _ _
    | true =>
      refine (bind_assoc' _ _ _ s).trans ?_
      show NM.L2.K.bind _ _ s = NM.L2.K.bind _ _ s
      congr 1
      funext e s
      exact pure_bind' _ _ _
  unfold wnBody
  rw [e]
  rfl

theorem runs_wn_memo (h : NM.L2.whnfK (rowD fs v).kind = false) (ha : NM.assoc v fs.c.t.w = some r) : Runs (wnR ops St v) fs r fs := by
  refine Runs.succ (Runs.mk0 (0) [] (fun i _ _ _ => ?_))
  show whnf2 ops (St i.1) (i.2 + 1) v fs _ = _
  rw [whnf2_succ h]
  unfold NM.L2.memoM2 NM.L2.getW2
  rw [read_bind, ha]; rfl

/-- The general engine does it: the head machine is not run. -/
theorem runs_mach_none {wh : Nat × Nat → Nat → K Nat} : Runs (fun i => NM.L2.mach2 (wh i) v) fs none fs := by
  refine ⟨0, [.mach none], [none], rfl, fun i _ _ t => ?_⟩
  rfl

/-- A new entry after what the walk gives. -/
theorem runs_wn_new (h : NM.L2.whnfK (rowD fs v).kind = false) (ha : NM.assoc v fs.c.t.w = none) (h1 : Runs (wnBody ops St v) fs r fs2)
    (hf : FreeW fs2 v r) : Runs (wnR ops St v) fs r (setT (putsW [v] r) fs2) := by
  have p : Runs (fun _ => NM.L2.putW2 v r >>= fun _ => (Pure.pure r : K Nat)) fs2 r (setT (putsW [v] r) fs2) := by
    refine Runs.bind (a := ()) (g := fun _ _ => (Pure.pure r : K Nat)) (Runs.mk0 (0) [NM.L2.absOrg fs2] (fun _ _ _ _ => ?_)) (Runs.pure _ _)
    show NM.L2.putW2 v r fs2 _ = _
    unfold NM.L2.putW2
    exact ite_eq_left hf
  refine Runs.succ ((runs_mach_none (v := v) (wh := fun i => whnf2 ops (St i.1) i.2)).bind (g := fun i o => match o with
    | some r => NM.L2.memo2 (NM.L2.getW2 v) (NM.L2.putW2 v) (Pure.pure r)
    | none => wnBody ops St v i >>= fun r => NM.L2.putW2 v r >>= fun _ => (Pure.pure r : K Nat))
    (h1.bind (g := fun _ r => NM.L2.putW2 v r >>= fun _ => (Pure.pure r : K Nat)) p) |>.eq fun i => ?_)
  show whnf2 ops (St i.1) (i.2 + 1) v fs = _
  rw [whnf2_succ h]
  unfold NM.L2.memoM2 NM.L2.getW2
  rw [read_bind, ha]
  show NM.L2.K.bind _ _ fs = NM.L2.K.bind _ _ fs
  congr 1
  funext o
  cases o <;> rfl

theorem body_step (h1 : Runs (fwR ops St v) fs e1 fs1) (hne : e1 ≠ v) (h2 : Runs (wnR ops St e1) fs1 r fs2) : Runs (wnBody ops St v) fs r fs2 :=
  h1.bind (g := fun i e1 => if e1 ≠ v then wnR ops St e1 i else _) (h2.eq fun i => by rw [ite_eq_left hne])

theorem body_lit (h1 : Runs (fwR ops St v) fs v fs1) (h2 : Runs (litR ops St v) fs1 (some e2) fs2) (h3 : Runs (wnR ops St e2) fs2 r fs3) :
    Runs (wnBody ops St v) fs r fs3 := by
  refine h1.bind (g := fun i e1 => if e1 ≠ v then wnR ops St e1 i else _) (Runs.eq (h2.bind (g := fun i o => match o with
    | some e2 => wnR ops St e2 i
    | none => unfR ops St v i >>= fun u => match u with
      | none => pure v
      | some e2 => wnR ops St e2 i) h3) fun i => by rw [ite_eq_right fun q => q rfl])

theorem body_unf (h1 : Runs (fwR ops St v) fs v fs1) (h2 : Runs (litR ops St v) fs1 none fs2) {o : Option Nat} {fs4 : NM.L2.State}
    (h3 : Runs (unfR ops St v) fs2 o fs3) (h4 : Runs (fun i => match o with
      | none => (pure v : K Nat)
      | some e2 => wnR ops St e2 i) fs3 r fs4) : Runs (wnBody ops St v) fs r fs4 := by
  refine h1.bind (g := fun i e1 => if e1 ≠ v then wnR ops St e1 i else _) (Runs.eq (h2.bind (g := fun i o => match o with
    | some e2 => wnR ops St e2 i
    | none => unfR ops St v i >>= fun u => match u with
      | none => pure v
      | some e2 => wnR ops St e2 i) (h3.bind (g := fun i u => match u with
      | none => pure v
      | some e2 => wnR ops St e2 i) h4)) fun i => by rw [ite_eq_right fun q => q rfl])

/-- What the walk from `v` gives, once the cells of `P` have the entry `r`. -/
def WalkW (ops : AtomOps) (Sx : Nat → NM.L2.Steps) (v : Nat) (fs : NM.L2.State) (P : List Nat) (r : Nat) (fs' : NM.L2.State) : Prop :=
  (∀ x ∈ P, FreeW fs' x r) → Runs (wnR ops Sx v) fs r (setT (putsW P r) fs')

theorem WalkW.snoc {P : List Nat} {cur : Nat} {fs' : NM.L2.State} (_hf : FreeW fs' cur r) (h : WalkW ops St v fs P r (setT (putsW [cur] r) fs')) :
    WalkW ops St v fs (P ++ [cur]) r fs' := fun hP => by
  have q := h fun x hx => ?_
  · have e : setT (putsW P r) (setT (putsW [cur] r) fs') = setT (putsW (P ++ [cur]) r) fs' := by
      unfold setT putsW
      simp only [List.map_append, List.append_assoc]
    rwa [e] at q
  · have e : NM.assoc x ((cur, r) :: fs'.c.t.w) = _ := assoc_puts (P := [cur]) x
    show NM.assoc x ((cur, r) :: fs'.c.t.w) = none ∨ NM.assoc x ((cur, r) :: fs'.c.t.w) = some r
    rw [e]
    split
    · exact .inr rfl
    · exact hP x (List.mem_append_left _ hx)
end

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps} {Sb : Nat → Sub}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}
  {b1 : W} {m : W → W} {φ : HolFfiState σ} {s1 s2 : St σ} {I1 I2 : IdMap} {fs1 fs2 : NM.L2.State} {ty1 ty2 : Gh}

/-- `reduce_nat` at a value that is not weak-head normal by its tag. -/
def LitAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → WedV fs v →
    wp (Nm.l_reduce_nat C (I.V v)) (OptRes L T nn ty b s I fs (litR ops Sx v)) X s

/-- `unfold` at such a value. -/
def UnfAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → WedV fs v →
    wp (Nm.l_unfold C (I.V v)) (OptRes L T nn ty b s I fs (unfR ops Sx v)) X s

theorem WedV.mono {v : Nat} (h : WedV fs v) (hle : fs.Le fs1) (hg : Grow fs fs1) : WedV fs1 v :=
  ⟨⟨h.1.1, Nat.lt_of_lt_of_le h.1.2 hg.vals⟩, by rw [NM.L2.rowD_le hle h.1.2]; exact h.2⟩

/-- The tag says whether `whnf` has nothing to do. -/
theorem EPre.tagw (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : ∃ t, ld8 C s.mem (I.V v <<< (5 : Nat) + 20) = some t ∧
    (t < 11 ∧ t ≠ 6 ↔ NM.L2.whnfK (rowD fs v).kind = true) := by
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  rw [NM.L2.rowD_of hr]
  generalize fs.vals[v]'hv.2 = r at hr
  obtain ⟨h1, h2⟩ := h.vtag hv.1 hr
  refine ⟨_, h1, ?_⟩
  cases r with
  | none => exact h2.elim
  | lit k x =>
    have q := h2.2.1
    have e : (nw k).toNat = k := nw_toNat (by omega)
    refine ⟨fun _ => rfl, fun _ => ⟨?_, fun c => ?_⟩⟩
    · show nw k < 11
      rw [BitVec.lt_def, e, show (11 : W).toNat = 11 from rfl]; omega
    · have c := congrArg BitVec.toNat (show nw k = 6 from c)
      rw [e, show (6 : W).toNat = 6 from rfl] at c; omega
  | _ => simp only [tagW, VRec.kind]; decide

/-- The walk: the ids `P` are on the scratch stack. -/
structure WStW (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (b : W) (N : Nat) (m : W → W) (φ : HolFfiState σ) (I : IdMap)
    (fs : NM.L2.State) (ty1 : Gh) (b1 : W) (s1 : St σ) (I1 : IdMap) (fs1 : NM.L2.State) (P : List Nat) : Prop where
  mid : EMid L T nn ty b b1 m φ I fs ty1 s1 I1 fs1
  clk : s1.clock ≤ N
  src : ArgSrc C ty1.sp b1 s1.mem I1 b P
  top : b1.toNat = b.toNat + 4 * P.length
  red : ∀ x ∈ P, WedV fs1 x

theorem WStW.dec {N : Nat} {P : List Nat} (h : WStW L T nn ty b N m φ I fs ty1 b1 s1 I1 fs1 P) : WStW L T nn ty b N m φ I fs ty1 b1 s1.dec I1 fs1 P :=
  ⟨h.mid.dec, Nat.le_trans (Nat.sub_le _ _) h.clk, h.src, h.top, h.red⟩

theorem WStW.step {N : Nat} {P : List Nat} (h : WStW L T nn ty b N m φ I fs ty1 b1 s1 I1 fs1 P)
    (h' : EStep L T nn ty1 b1 s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) (hc : s2.clock ≤ N) : WStW L T nn ty b N m φ I fs ty2 b1 s2 I2 fs2 P := by
  obtain ⟨sp, hp, -⟩ := h.mid.pre.pool
  exact ⟨h.mid.step h', hc, h.src.step (fun x hx => (h.red x hx).1.2) hp h', h.top, fun x hx => (h.red x hx).mono h'.le h'.grow⟩

/-- The end of the walk: `r` is the result. -/
def WEnd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn : Nat) (ty : Gh) (b : W) (N : Nat) (m : W → W) (φ : HolFfiState σ) (I : IdMap)
    (fs : NM.L2.State) (v : Nat) (vs : List W) (s1 : St σ) : Prop :=
  ∃ ty1 b1 I1 fs1 P r c mv vv, vs = [I1.V r, b, c, mv, vv] ∧ WStW L T nn ty b N m φ I fs ty1 b1 s1 I1 fs1 P ∧ VOK fs1 r ∧
    ((NM.L2.FixW fs1 r ∧ WalkW ops Sx v fs P r fs1) ∨ (WedV fs1 r ∧ (FreeW fs1 r r → WalkW ops Sx v fs P r (setT (putsW [r] r) fs1))))

set_option maxHeartbeats 4000000 in
/-- **`whnf_g`** is the model's `whnf`, given what the parts do. -/
theorem whnf_g_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSp : ∀ k, (Sx k).proj = NM.L2.proj2 (Sb k)) (hPj : ProjAt L T Sb nn) {N : Nat} (hW : WhAt L T Sx nn N) (hWf : WfAt L T Sx nn N) (hK : KindRd L T nn)
    (hLi : LitAt L T Sx nn N) (hUn : UnfAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_whnf_g C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => (Runs (wnR ops Sx v) fs r fs' ∧ NM.L2.FixW fs' r) ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have hWn := hWf.wn
  dsimp only [Nm.l_whnf_g, Nm.s_whnf_g]
  have hX : ∀ w s, X (nm [69, 114, 114]) w s := h.evc.hX
  obtain ⟨t, ht, kt⟩ := h.tagw hv
  refine wp_ev (a := t) (by exact ht) (wp_retS (wp_seqI (fun ws s' => ws = [I.V v] ∧ s' = s ∧ WedV fs v) ?_ ?_))
  · have val : t < 11 → t ≠ 6 → ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => (Runs (wnR ops Sx v) fs r fs' ∧ NM.L2.FixW fs' r) ∧ VOK fs' r ∧ I.V v = I'.V r) s := fun q1 q2 =>
      ⟨v, fs, I, ty, ⟨⟨runs_wn_val (kt.mp ⟨q1, q2⟩), .inl (kt.mp ⟨q1, q2⟩)⟩, hv, rfl⟩, EStep.refl h⟩
    have wed : ¬ (t < 11 ∧ t ≠ 6) → WedV fs v := fun q => ⟨hv, (Bool.not_eq_true _).mp fun e => q (kt.mpr e)⟩
    exact wp_ite (fun q1 => wp_ite (fun q2 => wp_pure (val q1 q2)) fun q2 => wp_pure ⟨rfl, rfl, wed fun q => q2 q.2⟩) fun q1 => wp_pure ⟨rfl, rfl, wed fun q => q1 q.1⟩
  rintro ws s' ⟨rfl, rfl, hred0⟩
  obtain ⟨o, ho, ho1, ho2, -⟩ := h.cellW hV hred0
  refine wp_ev (a := o) (by exact ho) (wp_ite (fun q => ?_) fun q => wp_pure ?_)
  rotate_left
  · cases ha : NM.assoc v fs.c.t.w with
    | none => rw [ha] at ho1; exact absurd ho1 q
    | some r =>
      rw [ha] at ho1
      exact ⟨r, fs, I, ty, ⟨⟨runs_wn_memo hred0.2 ha, h.cols.fixW v r ha⟩, (h.cols.rw _ (assoc_in ha)).2, ho1⟩, EStep.refl h⟩
  clear ho1 ho2 ho kt ht hred0 q t
  refine wp_ev (a := b) (by exact h.ss.1) (wp_popS (wp_seqI (fun vs s1 => WEnd L T Sx nn ty b N s'.mem s'.ffi I fs v vs s1)
    (wp_while (fun vs s1 => ∃ ty1 b1 I1 fs1 P cur rs mv vv, vs = [rs, b, I1.V cur, mv, vv] ∧ WStW L T nn ty b N s'.mem s'.ffi I fs ty1 b1 s1 I1 fs1 P ∧ VOK fs1 cur ∧
      ∀ r fs', Runs (wnR ops Sx cur) fs1 r fs' → WalkW ops Sx v fs P r fs') ?_
      ⟨ty, b, I, fs, [], v, 0, o, I.V v, rfl, ⟨EMid.refl h, hN, ⟨⟨h.top.al, ?_, fun j x hj => nomatch hj⟩, .inr ⟨h.top.lo, Nat.le_refl _⟩⟩, rfl, fun x hx => nomatch hx⟩, hv,
        fun r fs' hr _ => hr⟩) ?_))
  · rintro vs s1 ⟨ty1, b1, I1, fs1, P, cur, rs, mv, vv, rfl, hW1, hc, hrun⟩
    refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
    have hW1 := hW1.dec
    obtain ⟨t, ht, kt⟩ := hW1.mid.pre.tagw hc
    have wed : ¬ (t < 11 ∧ t ≠ 6) → WedV fs1 cur := fun q => ⟨hc, (Bool.not_eq_true _).mp fun e => q (kt.mpr e)⟩
    refine wp_ev (a := t) (by exact ht) (wp_seqI (fun vs s2 => vs = [rs, b, I1.V cur, mv, vv] ∧ s2 = s1.dec ∧ WedV fs1 cur)
      (wp_ite (fun q1 => wp_ite (fun q2 => wp_pure ?_) fun q2 => wp_pure ⟨rfl, rfl, wed fun q => q2 q.2⟩) fun q1 => wp_pure ⟨rfl, rfl, wed fun q => q1 q.1⟩) ?_)
    · have hk0 := kt.mp ⟨q1, q2⟩
      exact ⟨ty1, b1, I1, fs1, P, cur, _, _, _, rfl, hW1, hc, .inl ⟨.inl hk0, hrun cur fs1 (runs_wn_val hk0)⟩⟩
    rintro vs s2 ⟨rfl, rfl, hred⟩
    obtain ⟨o, ho, ho1, ho2, -⟩ := hW1.mid.pre.cellW hV hred
    refine wp_ev (a := o) (by exact ho) (wp_popS (wp_seqI (fun vs s2 => vs = [o, rs, b, I1.V cur, mv, vv] ∧ s2 = s1.dec ∧ NM.assoc cur fs1.c.t.w = none)
      (wp_ite (fun q => wp_pure ⟨rfl, rfl, ho2 q⟩) fun q => wp_pure ?_) ?_))
    · cases ha : NM.assoc cur fs1.c.t.w with
      | none => rw [ha] at ho1; exact absurd ho1 q
      | some r =>
        rw [ha] at ho1
        subst ho1
        exact ⟨ty1, b1, I1, fs1, P, r, _, _, _, rfl, hW1, (hW1.mid.pre.cols.rw _ (assoc_in ha)).2,
          .inl ⟨hW1.mid.pre.cols.fixW cur r ha, hrun r fs1 (runs_wn_memo hred.2 ha)⟩⟩
    rintro vs s2 ⟨rfl, rfl, hno⟩
    rw [Fd_whnf_core_full hctx]
    refine wp_callC (N := N) hW1.clk (fun hl => whnf_core_full_wp (s := s1.dec.dec) hctx hops hV hE hSp hPj hW hWn (Nat.le_of_lt hl) hW1.mid.pre.dec hc) ?_
    rintro w s3 hc3 ⟨e1, fs2, I2, ty2, ⟨q1, q2, rfl⟩, q3⟩
    have hW3 := hW1.step (s2 := s3) q3 hc3
    have hred2 := hred.mono q3.le q3.grow
    have eV : I2.V cur = I1.V cur := q3.ext.V cur hc.2
    -- after the step to `nx`
    refine wp_popS (wp_seqI (fun vs s4 => ∃ ty4 I4 fs4 nx, vs = [I4.V nx, o, rs, b, I4.V cur, mv, vv] ∧ WStW L T nn ty b N s'.mem s'.ffi I fs ty4 b1 s4 I4 fs4 P ∧
      WedV fs4 cur ∧ VOK fs4 nx ∧ ∀ r fs', Runs (wnR ops Sx nx) fs4 r fs' → Runs (wnBody ops Sx cur) fs1 r fs') (wp_ite (fun q => ?_) fun q => wp_pure ?_) ?_)
    · obtain rfl : e1 = cur := q3.pre.V_inj q2 hred2.1 (by rw [eV]; exact q)
      rw [Fd_reduce_nat hctx]
      refine wp_seqI (fun vs s4 => ∃ oo ty4 I4 fs4, vs = [optW I4.V oo, o, rs, b, I4.V e1, mv, vv] ∧ WStW L T nn ty b N s'.mem s'.ffi I fs ty4 b1 s4 I4 fs4 P ∧
        WedV fs4 e1 ∧ (∀ r, oo = some r → VOK fs4 r) ∧ Runs (litR ops Sx e1) fs2 oo fs4) ?_ ?_
      · refine wp_callC (N := N) (Q' := OptRes L T nn ty2 b1 s3 I2 fs2 (litR ops Sx e1)) hc3 (fun hl => ?_) ?_
        · show wp (Nm.l_reduce_nat C (I1.V e1)) _ X s3.dec
          rw [← eV]; exact hLi ty2 b1 s3.dec I2 fs2 e1 hl q3.pre.dec hred2
        rintro w s4 hc4 ⟨oo, fs4, I4, ty4, ⟨p1, p2, rfl⟩, p3⟩
        have p3 : EStep L T nn ty2 b1 s3.mem s3.ffi I2 fs2 ty4 s4 I4 fs4 := p3
        exact wp_pure ⟨oo, ty4, I4, fs4, by rw [p3.ext.V e1 hred2.1.2, eV], hW3.step p3 hc4, hred2.mono p3.le p3.grow, p2, p1⟩
      rintro vs s4 ⟨oo, ty4, I4, fs4, rfl, hW4, hred4, hoo, hlit⟩
      refine wp_ite (fun q => ?_) fun q => ?_
      · -- no literal step: unfold
        obtain rfl : oo = none := by
          cases oo with
          | none => rfl
          | some r => exact absurd q (hW4.mid.pre.V_ne (hoo r rfl))
        rw [Fd_unfold hctx]
        refine wp_seqI (fun vs s5 => ∃ o2 ty5 I5 fs5, vs = [optW I5.V o2, o, rs, b, I5.V e1, mv, vv] ∧ WStW L T nn ty b N s'.mem s'.ffi I fs ty5 b1 s5 I5 fs5 P ∧
          WedV fs5 e1 ∧ (∀ r, o2 = some r → VOK fs5 r) ∧ Runs (unfR ops Sx e1) fs4 o2 fs5) ?_ ?_
        · refine wp_callC (N := N) hW4.clk (fun hl => hUn ty4 b1 s4.dec I4 fs4 e1 hl hW4.mid.pre.dec hred4) ?_
          rintro w s5 hc5 ⟨o2, fs5, I5, ty5, ⟨p1, p2, rfl⟩, p3⟩
          have p3 : EStep L T nn ty4 b1 s4.mem s4.ffi I4 fs4 ty5 s5 I5 fs5 := p3
          exact wp_pure ⟨o2, ty5, I5, fs5, by rw [p3.ext.V e1 hred4.1.2]; rfl, hW4.step p3 hc5, hred4.mono p3.le p3.grow, p2, p1⟩
        rintro vs s5 ⟨o2, ty5, I5, fs5, rfl, hW5, hred5, ho2', hunf⟩
        refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_
        · obtain rfl : o2 = none := by
            cases o2 with
            | none => rfl
            | some r => exact absurd q (hW5.mid.pre.V_ne (ho2' r rfl))
          exact ⟨ty5, b1, I5, fs5, P, e1, _, _, _, rfl, hW5, hred5.1, .inr ⟨hred5, fun hf => hrun e1 _ (runs_wn_new hred.2 hno (body_unf q1 hlit hunf (Runs.pure _ _)) hf)⟩⟩
        · obtain ⟨nx, rfl⟩ : ∃ nx, o2 = some nx := by
            cases o2 with
            | none => exact absurd rfl q
            | some nx => exact ⟨nx, rfl⟩
          exact ⟨ty5, I5, fs5, nx, rfl, hW5, hred5, ho2' nx rfl, fun r fs' hr => body_unf q1 hlit hunf hr⟩
      -- a literal step
      obtain ⟨nx, rfl⟩ : ∃ nx, oo = some nx := by
        cases oo with
        | none => exact absurd rfl q
        | some nx => exact ⟨nx, rfl⟩
      have hnx := hoo nx rfl
      obtain ⟨t2, ht2, kt2⟩ := hW4.mid.pre.tagw hnx
      have go : ∀ r fs', Runs (wnR ops Sx nx) fs4 r fs' → Runs (wnBody ops Sx e1) fs1 r fs' := fun r fs' hr => body_lit q1 hlit hr
      refine wp_ev (a := t2) (by exact ht2) (wp_popS ?_)
      refine wp_seqI (fun vs s5 => ∃ l, vs = [l, t2, I4.V nx, o, rs, b, I4.V e1, mv, vv] ∧ s5 = s4 ∧ (l ≠ 0 → t2 = 2)) (wp_ite (fun q => wp_pure ⟨1, by rw [q]; rfl, rfl, fun _ => q⟩)
        fun q => wp_pure ⟨0, rfl, rfl, fun q => absurd rfl q⟩) ?_
      rintro vs s5 ⟨l, rfl, rfl, hl⟩
      refine wp_seqI (fun vs s6 => ∃ l, vs = [l, t2, I4.V nx, o, rs, b, I4.V e1, mv, vv] ∧ s6 = s5 ∧ (l ≠ 0 → t2 = 2 ∨ t2 = 3)) (wp_ite (fun q => wp_pure ⟨1, rfl, rfl, fun _ => .inr q⟩)
        fun q => wp_pure ⟨l, rfl, rfl, fun q => .inl (hl q)⟩) ?_
      clear hl l
      rintro vs s6 ⟨l, rfl, rfl, hl⟩
      refine wp_ite (fun q => wp_pure ⟨ty4, I4, fs4, nx, rfl, hW4, hred4, hnx, go⟩) fun q => ?_
      have hk2 : NM.L2.whnfK (rowD fs4 nx).kind = true := kt2.mp (by rcases hl q with e | e <;> rw [e] <;> decide)
      refine wp_ev (a := b1) (by exact hW4.mid.pre.ss.1) (wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_)
      rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at q
      obtain ⟨m1, u1, u2, u3, u4, u5⟩ := hW4.mid.push hV hW4.src hW4.top (by unfold SSE; omega) h.top hred4.1
      refine wp_upd (by exact u1) (wp_st64 (by exact u2) (wp_pure ?_))
      refine ⟨ty4, b1 + 4, I4, fs4, P ++ [e1], nx, _, _, _, rfl, ⟨u3, hW4.clk, u4, u5, fun x hx => ?_⟩, hnx, .inl ⟨.inl hk2, fun hP => ?_⟩⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact hW4.red x hx
        · rw [List.mem_singleton.mp hx]; exact hred4
      · have hf := hP e1 (List.mem_append_right _ (List.mem_singleton_self _))
        exact WalkW.snoc hf (hrun nx _ (runs_wn_new hred.2 hno (go _ _ (runs_wn_val hk2)) hf)) hP
    · exact ⟨ty2, I2, fs2, e1, by rw [eV], hW3, hred2, q2, fun r fs' hr => body_step q1 (fun e => q (by rw [e]; exact eV)) hr⟩
    rintro vs s4 ⟨ty4, I4, fs4, nx, rfl, hW4, hred4, hnx, go⟩
    refine wp_ev (a := b1) (by exact hW4.mid.pre.ss.1) (wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_)
    rw [BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at q
    obtain ⟨m1, u1, u2, u3, u4, u5⟩ := hW4.mid.push hV hW4.src hW4.top (by unfold SSE; omega) h.top hred4.1
    refine wp_upd (by exact u1) (wp_st64 (by exact u2) (wp_popS ?_))
    have hW5 : WStW L T nn ty b N s'.mem s'.ffi I fs ty4 (b1 + 4) _ I4 fs4 (P ++ [cur]) := ⟨u3, hW4.clk, u4, u5, fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hW4.red x hx
      · rw [List.mem_singleton.mp hx]; exact hred4⟩
    have hrun5 : ∀ r fs', Runs (wnR ops Sx nx) fs4 r fs' → WalkW ops Sx v fs (P ++ [cur]) r fs' := fun r fs' hr hP => by
      have hf := hP cur (List.mem_append_right _ (List.mem_singleton_self _))
      exact WalkW.snoc hf (hrun r _ (runs_wn_new hred.2 hno (go _ _ hr) hf)) hP
    refine wp_call ((m_fits_wp hK hW5.mid.pre.dec hnx).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s6 ⟨rfl, -⟩
    have hW5 := hW5.dec
    refine wp_ite (fun _ => wp_pure ⟨ty4, b1 + 4, I4, fs4, P ++ [cur], nx, _, _, _, rfl, hW5, hnx, hrun5⟩) fun _ => ?_
    -- the machine takes the next value: its result is the result of the walk
    rw [Fd_whnf hctx]
    refine wp_popS (wp_seqI (fun vs s7 => ∃ ty7 I7 fs7 r, vs = [w, b1, I4.V nx, o, I7.V r, b, I4.V nx, mv, vv] ∧ WStW L T nn ty b N s'.mem s'.ffi I fs ty7 (b1 + 4) s7 I7 fs7 (P ++ [cur]) ∧
      VOK fs7 r ∧ NM.L2.FixW fs7 r ∧ WalkW ops Sx v fs (P ++ [cur]) r fs7) ?_ ?_)
    · refine wp_callC (N := N) hW5.clk (fun hl => hWf ty4 (b1 + 4) _ I4 fs4 nx hl hW5.mid.pre.dec hnx) ?_
      rintro w s7 hc7 ⟨r, fs7, I7, ty7, ⟨⟨p1, pf⟩, p2, rfl⟩, p3⟩
      exact wp_pure ⟨ty7, I7, fs7, r, rfl, hW5.step p3 hc7, p2, pf, hrun5 r fs7 p1⟩
    rintro vs s7 ⟨ty7, I7, fs7, r, rfl, hW7, p2, pf, p1⟩
    exact wp_pure ⟨ty7, b1 + 4, I7, fs7, P ++ [cur], r, _, _, _, rfl, hW7, p2, .inl ⟨pf, p1⟩⟩
  · have := h.top.hi; unfold SSE at this; show b.toNat + 4 * 0 < _; omega
  -- the cell of the result
  rintro vs s1 ⟨ty1, b1, I1, fs1, P, cur, c, mv, vv, rfl, hW1, hc, hd⟩
  obtain ⟨t, ht, kt⟩ := hW1.mid.pre.tagw hc
  refine wp_ev (a := t) (by exact ht) (wp_seqI (fun vs s1 => ∃ ty1 b1 I1 fs1 P cur c mv vv, vs = [I1.V cur, b, c, mv, vv] ∧
      WStW L T nn ty b N s'.mem s'.ffi I fs ty1 b1 s1 I1 fs1 P ∧ VOK fs1 cur ∧ NM.L2.FixW fs1 cur ∧ WalkW ops Sx v fs P cur fs1)
    (wp_popS (wp_seqI (fun vs s2 => ∃ f, vs = [f, t, I1.V cur, b, c, mv, vv] ∧ s2 = s1 ∧ (f = 0 ↔ (t < 11 ∧ t ≠ 6)))
      (wp_ite (fun q1 => wp_ite (fun q2 => wp_pure ⟨0, rfl, rfl, fun _ => ⟨q1, q2⟩, fun _ => rfl⟩) fun q2 => wp_pure ⟨1, rfl, rfl, fun q => absurd q (by decide), fun q => absurd q.2 q2⟩)
        fun q1 => wp_pure ⟨1, rfl, rfl, fun q => absurd q (by decide), fun q => absurd q.1 q1⟩) ?_)) ?_)
  · rintro vs s2 ⟨f, rfl, rfl, hf⟩
    refine wp_ite (fun q => wp_pure ?_) fun q => ?_
    · have hk0 := kt.mp (hf.mp q)
      rcases hd with ⟨hfix, hg⟩ | ⟨hR, -⟩
      · exact ⟨ty1, b1, I1, fs1, P, cur, _, _, _, rfl, hW1, hc, hfix, hg⟩
      · rw [hR.2] at hk0; exact nomatch hk0
    have hred : WedV fs1 cur := ⟨hc, (Bool.not_eq_true _).mp fun e => q (hf.mpr (kt.mpr e))⟩
    obtain ⟨o, ho, ho1, ho2, ho3⟩ := hW1.mid.pre.cellW hV hred
    refine wp_ev (a := o) (by exact ho) ?_
    rcases hd with ⟨hfix, hg⟩ | ⟨-, hg⟩
    · have ha : NM.assoc cur fs1.c.t.w = some cur := hfix.resolve_left (by rw [hred.2]; exact fun e => nomatch e)
      rw [ha] at ho1
      subst ho1
      exact wp_ite (fun q => absurd q (hW1.mid.pre.V_ne hc)) fun _ => wp_ite (fun q => absurd rfl q) fun _ =>
        wp_pure ⟨ty1, b1, I1, fs1, P, cur, _, _, _, rfl, hW1, hc, hfix, hg⟩
    · obtain ⟨g1, g2⟩ := ho3 cur hc (.inr rfl)
      have hfix : NM.L2.FixW (setT (putsW [cur] cur) fs1) cur := .inr (by
        show NM.assoc cur ([cur].map (fun v => (v, cur)) ++ fs1.c.t.w) = _
        rw [assoc_puts, ite_eq_left (List.mem_singleton_self _)])
      refine wp_ite (fun q => ?_) fun _ => wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_
      · obtain ⟨m', e1, e2⟩ := g2 q
        exact wp_upd (by exact e1) (wp_pure ⟨_, b1, I1, _, P, cur, _, _, _, rfl, hW1.step e2 hW1.clk, hc, hfix, hg (.inl (ho2 q))⟩)
      · obtain ⟨e1, e2⟩ := g1 (Decidable.byContradiction q)
        exact wp_pure ⟨_, b1, I1, _, P, cur, _, _, _, rfl, hW1.step e2 hW1.clk, hc, hfix, hg (.inr e1)⟩
  clear hd ht kt hW1 hc
  rintro vs s2 ⟨ty1, b1, I1, fs1, P, cur, c, mv, vv, rfl, hW1, hc, hfix, hg⟩
  have hfit := hW1.src.at_.fits
  rw [List.length_map] at hfit
  refine wp_ev (a := b1) (by exact hW1.mid.pre.ss.1) (wp_popS (wp_seqI (fun vs s3 => ∃ ty2, vs = [b1, I1.V cur, b, c, mv, vv] ∧
      WStW L T nn ty b N s'.mem s'.ffi I fs ty2 b1 s3 I1 (setT (putsW P.reverse cur) fs1) P ∧ ∀ x ∈ P, FreeW fs1 x cur)
    (wp_popS (wp_while (fun vs s3 => ∃ ty2 Q R, P = Q ++ R ∧ vs = [slot4 b Q.length, b1, I1.V cur, b, c, mv, vv] ∧
      WStW L T nn ty b N s'.mem s'.ffi I fs ty2 b1 s3 I1 (setT (putsW Q.reverse cur) fs1) P ∧ ∀ x ∈ Q, FreeW fs1 x cur) ?_
      ⟨ty1, [], P, rfl, by rw [show ([] : List Nat).length = 0 from rfl, slot4_zero]; rfl, hW1, fun x hx => nomatch hx⟩)) ?_))
  · rintro vs s3 ⟨ty2, Q, R, hP, rfl, hW1, hQ⟩
    have hlen : P.length = Q.length + R.length := by rw [hP, List.length_append]
    have hq := slot4_toNat (b := b) (n := P.length) hfit (show Q.length ≤ P.length by omega)
    have htop := hW1.top
    refine ⟨_, rfl, fun h0 => ?_, fun h0 => ?_⟩
    · have : ¬ slot4 b Q.length < b1 := fun c => by
        have h0 : (if slot4 b Q.length < b1 then (1 : W) else 0) = 0 := h0
        rw [ite_eq_left c] at h0; exact absurd h0 (by decide)
      rw [BitVec.lt_def] at this
      obtain rfl : R = [] := List.length_eq_zero_iff.mp (by omega)
      rw [List.append_nil] at hP
      subst hP
      exact ⟨ty2, rfl, hW1, hQ⟩
    have hlt : slot4 b Q.length < b1 := Decidable.byContradiction fun c => h0 (ite_eq_right c)
    rw [BitVec.lt_def] at hlt
    obtain ⟨x, R, rfl⟩ : ∃ x R', R = x :: R' := by
      cases R with
      | nil => exact absurd hlt (by have : ([] : List Nat).length = 0 := rfl; omega)
      | cons a rest => exact ⟨a, rest, rfl⟩
    have hW1 := hW1.dec
    have hxP : x ∈ P := by rw [hP]; simp
    have hrd := hW1.src.at_.rd Q.length (I1.V x) (by rw [hP, List.getElem?_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
    obtain ⟨o, ho, ho1, ho2, ho3⟩ := hW1.mid.pre.cellW hV (hW1.red x hxP)
    have hmono : NM.L2.FixW (setT (putsW Q.reverse cur) fs1) cur := hfix.imp id fun q => by
      show NM.assoc cur (Q.reverse.map (fun v => (v, cur)) ++ fs1.c.t.w) = _
      rw [assoc_puts]; split
      · rfl
      · exact q
    obtain ⟨g1, g2⟩ := ho3 cur hc (.inl hmono)
    have hfr : FreeW (setT (putsW Q.reverse cur) fs1) x cur → FreeW fs1 x cur := fun q => by
      by_cases hx : x ∈ Q
      · exact hQ x hx
      · have e : NM.assoc x (setT (putsW Q.reverse cur) fs1).c.t.w = _ := assoc_puts (P := Q.reverse) (r := cur) (l := fs1.c.t.w) x
        unfold FreeW at q
        rw [e, ite_eq_right (by simpa using hx)] at q
        exact q
    refine wp_ev (a := I1.V x) (by exact hrd) (wp_ev (a := o) (by exact ho) (wp_popS (wp_seqI (fun vs s4 => ∃ ty3 a, vs = [o, a, slot4 b Q.length, b1, I1.V cur, b, c, mv, vv] ∧
      WStW L T nn ty b N s'.mem s'.ffi I fs ty3 b1 s4 I1 (setT (putsW (x :: Q.reverse) cur) fs1) P ∧ FreeW fs1 x cur)
      (wp_ite (fun q => ?_) fun _ => wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_) ?_)))
    · obtain ⟨m', e1, e2⟩ := g2 q
      exact wp_upd (by exact e1) (wp_pure ⟨_, _, rfl, hW1.step e2 hW1.clk, hfr (.inl (ho2 q))⟩)
    · obtain ⟨e1, e2⟩ := g1 (Decidable.byContradiction q)
      exact wp_pure ⟨_, _, rfl, hW1.step e2 hW1.clk, hfr (.inr e1)⟩
    rintro vs s4 ⟨ty3, a, rfl, hW4, hx⟩
    refine wp_pure ⟨ty3, Q ++ [x], R, by rw [hP]; simp, ?_, by rw [List.reverse_append]; exact hW4, fun y hy => ?_⟩
    · rw [List.length_append, List.length_singleton, ← slot4_succ]; rfl
    · rcases List.mem_append.mp hy with hy | hy
      · exact hQ y hy
      · rw [List.mem_singleton.mp hy]; exact hx
  rintro vs s3 ⟨ty2, rfl, hW3, hf⟩
  have hex := hW3.mid.pre.toW hV (Q := []) (r := 0) (l := P.map (fun v => (v, cur)) ++ fs1.c.t.w) (fun x hx => nomatch hx)
    (fun k => by
      rw [ite_eq_right (fun e => nomatch e), assoc_puts]
      have e : NM.assoc k (setT (putsW P.reverse cur) fs1).c.t.w = _ := assoc_puts (P := P.reverse) (r := cur) (l := fs1.c.t.w) k
      rw [e]; simp only [List.mem_reverse])
    (fun p hp => hW3.mid.pre.cols.rw p (by
      show p ∈ P.reverse.map (fun v => (v, cur)) ++ fs1.c.t.w
      rw [List.map_reverse, List.mem_append, List.mem_reverse, ← List.mem_append]; exact hp))
    (fun _ _ _ q => q) (fun _ _ => rfl) ⟨rfl, rfl⟩ rfl fun c v => by rw [ite_eq_right fun q => nomatch q.2]
  exact wp_st64 (by exact hW3.mid.pre.ss.2) (wp_pure ⟨cur, setT (putsW P cur) fs1, I1, ty2, ⟨⟨hg hf, hfix.imp id fun q => by
    show NM.assoc cur (P.map (fun v => (v, cur)) ++ fs1.c.t.w) = _
    rw [assoc_puts]; split
    · rfl
    · exact q⟩, hc, rfl⟩, (hW3.mid.step hex).pop hV h.top⟩)

theorem Fd_whnf_g {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [119, 104, 110, 102, 95, 103]) [a0] = Nm.l_whnf_g C a0 := by
  unfold Fd; rw [Nm.F_whnf_g h]; rfl
theorem Fd_m_whnf {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 119, 104, 110, 102]) [a0] = Nm.l_m_whnf C a0 := by
  unfold Fd; rw [Nm.F_m_whnf h]; rfl

theorem Fact.done {v r : Nat} (hr : VOK fs r) (hf : NM.L2.FixW fs r) (h : Fact fs (NM.L2.absV fs v) (NM.L2.absV fs r)) : NM.L2.Done v r (NM.L2.absV fs r) fs :=
  ⟨⟨hr, rfl⟩, hf, fun env hc hi => (h env (.of hi.wf hc)).mono fun _ _ => rowsA_rows2⟩

/-- What the machine's rules lead to is met on the way. -/
theorem Fact.met {v x : Nat} (hx : VOK fs x) (h : Fact fs (NM.L2.absV fs v) (NM.L2.absV fs x)) : NM.L2.Met v x (NM.L2.absV fs x) fs :=
  ⟨⟨hx, rfl⟩, fun env hc hi _ hG hv => hG.red ((h env (.of hi.wf hc)).mono fun _ _ => rowsA_rows2) hv⟩

set_option maxHeartbeats 2000000 in
/-- **`whnf`** is the model's, given what the machine does and what `whnf_g` does. -/
theorem whnf_wp (hctx : CtxOK C Nm.prog Nm.exns) (hV : EnvN L) {N : Nat} (hG : WgAt L T Sx nn N) (hM : MwAt L T Sx nn N) (hK : KindRd L T nn) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs)
    {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_whnf C (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => (Runs (wnR ops Sx v) fs r fs' ∧ NM.L2.FixW fs' r) ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  dsimp only [Nm.l_whnf, Nm.s_whnf]
  obtain ⟨t, ht, kt⟩ := h.tagw hv
  refine wp_ev (a := t) (by exact ht) (wp_retS (wp_seqI (fun ws s' => ws = [I.V v] ∧ s' = s ∧ WedV fs v) ?_ ?_))
  · have val : t < 11 → t ≠ 6 → ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => (Runs (wnR ops Sx v) fs r fs' ∧ NM.L2.FixW fs' r) ∧ VOK fs' r ∧ I.V v = I'.V r) s := fun q1 q2 =>
      ⟨v, fs, I, ty, ⟨⟨runs_wn_val (kt.mp ⟨q1, q2⟩), .inl (kt.mp ⟨q1, q2⟩)⟩, hv, rfl⟩, EStep.refl h⟩
    have wed : ¬ (t < 11 ∧ t ≠ 6) → WedV fs v := fun q => ⟨hv, (Bool.not_eq_true _).mp fun e => q (kt.mpr e)⟩
    exact wp_ite (fun q1 => wp_ite (fun q2 => wp_pure (val q1 q2)) fun q2 => wp_pure ⟨rfl, rfl, wed fun q => q2 q.2⟩) fun q1 => wp_pure ⟨rfl, rfl, wed fun q => q1 q.1⟩
  rintro ws s' ⟨rfl, rfl, hred0⟩
  obtain ⟨o, ho, ho1, ho2, -⟩ := h.cellW hV hred0
  refine wp_ev (a := o) (by exact ho) (wp_ite (fun q => ?_) fun q => wp_pure ?_)
  rotate_left
  · cases ha : NM.assoc v fs.c.t.w with
    | none => rw [ha] at ho1; exact absurd ho1 q
    | some r =>
      rw [ha] at ho1
      exact ⟨r, fs, I, ty, ⟨⟨runs_wn_memo hred0.2 ha, h.cols.fixW v r ha⟩, (h.cols.rw _ (assoc_in ha)).2, ho1⟩, EStep.refl h⟩
  have hno := ho2 q
  clear ho1 ho2 ho kt ht q t
  refine wp_popS (wp_call ((m_fits_wp hK h.dec hv).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s1 ⟨rfl, hfit⟩
  refine wp_popS (wp_seqI (fun vs s2 => vs = [w, o, I.V v] ∧ s2 = s'.dec) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun hw => ?_) ?_)
  rotate_left
  · rintro vs s2 ⟨rfl, rfl⟩
    rw [Fd_whnf_g hctx]
    refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hN) (fun hl => hG ty b _ I fs v hl h.dec.dec hv) ?_
    exact fun w s3 _ q => wp_pure q
  rw [Fd_m_whnf hctx]
  refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hN) (fun hl => hM ty b _ I fs v hl h.dec.dec hred0 (hfit hw)) ?_
  rintro x s2 - ⟨r, fs1, I1, ty1, ⟨hmr, hr, hF, rfl⟩, q3⟩
  have hred1 := hred0.mono q3.le q3.grow
  have eV : I1.V v = I.V v := q3.ext.V v hv.2
  obtain ⟨t, ht, kt⟩ := q3.pre.tagw hr
  -- the result's own cell
  refine wp_ev (a := t) (by exact ht) (wp_popS (wp_seqI (Q := popQ _ _) (fun vs s3 => ∃ ty2 fs2 r2 o', vs = [I1.V r2, w, o', I1.V v] ∧ EStep L T nn ty b s'.mem s'.ffi I fs ty2 s3 I1 fs2 ∧ MR ops Sx v fs fs2 ∧
    VOK fs2 r2 ∧ NM.L2.FixW fs2 r2 ∧ Fact fs2 (NM.L2.absV fs2 v) (NM.L2.absV fs2 r2)) ?_ ?_))
  · refine wp_ite (fun q => wp_pure ⟨ty1, fs1, r, _, by rw [eV], q3, hmr, hr, .inl (kt.mp ?_), hF⟩) fun q => ?_
    · refine ⟨Decidable.byContradiction fun c => ?_, fun c => ?_⟩
      · rw [ite_eq_left (BitVec.not_lt.mp c)] at q
        split at q <;> exact absurd q (by decide)
      · rw [ite_eq_left c] at q
        split at q <;> exact absurd q (by decide)
    have hredr : WedV fs1 r := ⟨hr, (Bool.not_eq_true _).mp fun e => by
      obtain ⟨c1, c2⟩ := kt.mpr e
      exact q (by rw [ite_eq_right (BitVec.not_le.mpr c1), ite_eq_right c2]; rfl)⟩
    obtain ⟨o2, u1, u2, u3, u4⟩ := q3.pre.cellW hV hredr
    refine wp_ev (a := o2) (by exact u1) (wp_ite (fun q => ?_) fun q => wp_pure ?_)
    · obtain ⟨m', e1, e2⟩ := (u4 r hr (.inr rfl)).2 q
      have hl := Later.of_le e2.le
      refine wp_upd (by exact e1) (wp_pure ⟨_, _, r, _, by rw [eV], q3.trans e2, hmr.trans (.mark (hF.met hr) (.inl (u3 q))), hr, .inr ?_, ?_⟩)
      · show NM.assoc r ((r, r) :: fs1.c.t.w) = _
        rw [NM.assoc]; simp
      · rw [hl.absV q3.pre.wf hr.2, hl.absV q3.pre.wf hred1.1.2]; exact hF.later hl q3.pre.wf
    · cases ha : NM.assoc r fs1.c.t.w with
      | none => rw [ha] at u2; exact absurd u2 q
      | some m =>
        rw [ha] at u2
        have hm := (q3.pre.cols.rw _ (assoc_in ha)).2
        exact ⟨ty1, fs1, m, o2, by rw [eV, show I1.V m = o2 from u2.symm], q3, hmr, hm, q3.pre.cols.fixW r m ha, hF.trans fun env _ => .hyp ⟨r, m, hr, hm, ha, rfl, rfl⟩⟩
  rintro vs s3 ⟨ty2, fs2, r2, o', rfl, q4, hmr2, hr2, hfix, hF2⟩
  have hred2 := hred0.mono q4.le q4.grow
  obtain ⟨o3, u1, u2, u3, u4⟩ := q4.pre.cellW hV hred2
  obtain ⟨go1, go2⟩ := runs_wn_mach hred0.2 hno hmr2 (hF2.done hr2 hfix)
  refine wp_ev (a := o3) (by exact u1) (wp_ite (fun q => ?_) fun q => wp_pure ?_)
  · have q : o3 = 0 := q
    obtain ⟨m', e1, e2⟩ := (u4 r2 hr2 (.inl hfix)).2 q
    refine wp_upd (by exact e1) (wp_pure ⟨r2, _, I1, _, ⟨⟨go2 (u3 q), hfix.imp id fun c => ?_⟩, hr2, rfl⟩, q4.trans e2⟩)
    show NM.assoc r2 ((v, r2) :: fs2.c.t.w) = _
    rw [NM.assoc]; split
    · rfl
    · exact c
  · have q : o3 ≠ 0 := q
    cases ha : NM.assoc v fs2.c.t.w with
    | none => rw [ha] at u2; exact absurd u2 q
    | some m =>
      rw [ha] at u2
      exact ⟨m, fs2, I1, ty2, ⟨⟨go1 m ha, q4.pre.cols.fixW v m ha⟩, (q4.pre.cols.rw _ (assoc_in ha)).2, u2⟩, q4⟩

/-- **The recursion closed**: `whnf_core`, `core_step` and `whnf` on all runs, given the contracts of the parts. -/
theorem whnf_knot {M : Nat} (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 ops (Sb k) k) (hSp : ∀ k, (Sx k).proj = NM.L2.proj2 (Sb k)) (hCt : CtRd L T nn) (hLit : ProjLitAt L T Sb nn)
    (hI : ∀ N, N < M → WhAt L T Sx nn N → WnAt L T Sx nn N → IotaAt L T Sx Sb nn N) (hLi : ∀ N, N < M → WhAt L T Sx nn N → WnAt L T Sx nn N → LitAt L T Sx nn N)
    (hUn : ∀ N, N < M → WhAt L T Sx nn N → WnAt L T Sx nn N → UnfAt L T Sx nn N)
    (hMw : ∀ N, N < M → WhAt L T Sx nn N → WfAt L T Sx nn N → WgAt L T Sx nn N → MwAt L T Sx nn N) : ∀ N, N ≤ M → WhAt L T Sx nn N ∧ WnAt L T Sx nn N := by
  have hPj := proj_wp hCt hLit
  have key : ∀ N, N ≤ M → WhAt L T Sx nn N ∧ WfAt L T Sx nn N ∧ WgAt L T Sx nn N := by
    intro N
    induction N with
    | zero => exact fun _ => ⟨fun _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ N ih =>
      intro hM
      have hN : N < M := hM
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_lt hN)
      have h2n := h2.wn
      have hC : CoreAt L T Sx nn (N + 1) := fun ty b s I fs v hl h hv =>
        core_step_wp hctx hops hV hE hSx hCt.kind hPj h1 (hI N hN h1 h2n) (Nat.le_of_lt_succ hl) h hv
      exact ⟨whnf_core_wp hctx hV hC, fun ty b s I fs v hl h hv => whnf_wp hctx hV h3 (hMw N hN h1 h2 h3) hCt.kind (Nat.le_of_lt_succ hl) h hv, fun ty b s I fs v hl h hv =>
        whnf_g_wp hctx hops hV hE hSp hPj h1 h2 hCt.kind (hLi N hN h1 h2n) (hUn N hN h1 h2n) (Nat.le_of_lt_succ hl) h hv⟩
  exact fun N hN => ⟨(key N hN).1, (key N hN).2.1.wn⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.whnf_wp
#print axioms ConPanqueque.Lift.Stores.whnf_g_wp
#print axioms ConPanqueque.Lift.Stores.whnf_knot
