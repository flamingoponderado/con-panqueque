import ConPanqueque.Lift.Trial.BkHt

/-!
# Trial: an outside class

**`Kx.clsOut`**: the branch of `ind_block_classes` for a stored family at an auxiliary type of the block.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_outside_inst (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 111, 117, 116, 115, 105, 100, 101, 95, 105, 110, 115, 116]) [a, b, c, d] = Nm.l_ind_outside_inst C a b c d := by unfold Fd; rw [Nm.F_ind_outside_inst hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat} {s0 : Level}

/-- The cells of the class check after the reading. -/
def ClcZ (q : W) : Prop := QsW q ∨ q = 292057776472

/-- The cells of the class check. -/
def ClbZ (q : W) : Prop := ClcZ q ∨ ClsZ q

theorem ClbZ.sep {q : W} (h : ClbZ q) : (¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q) ∧ ¬ NcZ q ∧ ¬ IaW q ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776384) ∧ q ≠ 292057776672 ∧ q ≠ 292057776680 := by
  have e : q = 292057776688 ∨ q = 292057776448 ∨ q = 292057776456 ∨ q = 292057776464 ∨ q = 292057776480 ∨ q = 292057776536 ∨ q = 292057776472 := by
    rcases h with (h | h) | h
    · exact .inl h
    · simp [h]
    · rcases h with h | h | h | h | h <;> simp [h]
  have k : 292057776384 ≤ q.toNat ∧ q.toNat < 292057776696 ∧ q ≠ 292057776672 ∧ q ≠ 292057776680 := by rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have im : ¬ ImW q := fun a => by have := ownIm a; omega
  refine ⟨⟨?_, im, ?_, ?_⟩, ?_, ?_, by omega, k.2.2⟩
  · intro a
    have h0 : ¬ PhC q := by rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold PhC TbC LpZ ElZ TlC; decide)
    exact h0 a
  · unfold TbA; omega
  · rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold MpC MpA; decide)
  · rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold NcZ; decide)
  · rintro (a | rfl | a)
    · have := ownIa a; omega
    · exact absurd k.1 (by decide)
    · omega

/-- **The state of the stage** goes on over the class check. -/
theorem Kx.Pvs.clb {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Pvs pl B ns F cv tv p cap es b s0) (hl : x.Le x.top ClbZ y) : y.Pvs pl B ns F cv tv p cap es b s0 := by
  have c1 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776384 → s'.mem q = s.mem q := fun q hq => hl.ps q (by unfold Pst; omega) fun z => z.sep.2.2.2.1 hq
  have c2 : s'.mem 292057776672 = s.mem 292057776672 := hl.ps _ (by unfold Pst; decide) fun z => z.sep.2.2.2.2.1 rfl
  have c3 : s'.mem 292057776680 = s.mem 292057776680 := hl.ps _ (by unfold Pst; decide) fun z => z.sep.2.2.2.2.2 rfl
  refine ⟨h.ph.le hl fun q z => z.sep.1, h.nc.move h.ph.mp.b8 ((hl.lt (S := NoW) fun q z => z.sep.1.2.2.1).lw (Nat.le_refl _)) fun q z => z.sep.2.1, ?_, ?_, hl.als (fun q z => z.sep.2.2.1) h.al, (c1 _ (by decide)).trans h.ip⟩
  · unfold QlK; rw [c2, c3, c1 _ (by decide), c1 _ (by decide)]; exact h.ql
  · rw [c1 _ (by decide)]; exact hl.lv h.st

theorem Kx.Pvs.cl {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Pvs pl B ns F cv tv p cap es b s0) (hl : x.Le x.top ClcZ y) : y.Pvs pl B ns F cv tv p cap es b s0 := h.clb (hl.mono (Nat.le_refl _) fun _ q => .inl q)

theorem ClcZ.sep {q : W} (h : ClcZ q) : (¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q) ∧ ¬ NcZ q ∧ ¬ IaW q ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776384) ∧ q ≠ 292057776672 ∧ q ≠ 292057776680 := ClbZ.sep (.inl h)

/-- An array with something in it ends below the top. -/
theorem Kx.Ts.bd {x : Kx V G g0 s} {p : W} {ts : List Expr} (h : x.Ts p ts) (h0 : 0 < ts.length) : p.toNat + 4 * ts.length ≤ x.top := by
  obtain ⟨ws, h1, h2, -⟩ := h
  obtain ⟨⟨-, -, a3⟩, -⟩ := h1 0 (by omega)
  omega

/-- What the later stages know of a class `M`, at `k` members and `np` parameters. -/
def MjOk (env : Env) (np k : Nat) (M : TargetMajor) : Prop :=
  (∀ t, M.member = some t → t < k) ∧ (M.member = none → (∀ a ∈ M.ds, a.looseBVarsBounded 0 = true ∧ a.fvarRange ≤ np) ∧ (∃ cv caps, env.find? M.ind = some (.indInfo cv caps) ∧ M.lvls.length = cv.levelParams.length) ∧ ArOk env M.ind) ∧ (∀ a ∈ M.ds, a.looseBVarsBounded 0 = true) ∧ ∀ c ∈ M.ctors, M.lvls.length = c.1.levelParams.length

/-- **A class at its key, for every model of the state left.** -/
def MjK (env : Env) (M : Name → List Nat → V) (B : BlE) (ns : List Nat) (cv tv : List Expr) (es : List QE) (s0 : Level) (f : Name → Option ConstantInfo) (k : ClassKey) (T : TargetMajor) : Prop :=
  ∀ (fe : FEnv) ps, fe.find? = f → Stg (qC es) (qT es) env fe.env ps → EnvX env fe.env → StoredFacts fe.env → MjR (semOps V env M s0) fe ((B.shc ns cv).withSort s0) tv k T

/-- The counts stay. -/
theorem Kx.Frd.wa {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} (h : x.Frd H s') {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {p : W} {n : Nat} {f : Nat → W} (hw : x.Wa p n f) (ha : Avd H p.toNat n) : y.Wa p n f := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
  have hx := x.th
  refine ⟨⟨h1, h2, Nat.le_trans h3 hl.top⟩, fun j hj => ?_⟩
  have e := ad4_toNat (p := p) (i := j) (by omega)
  exact (h _ (by omega) (by omega) (by omega) (ha _ (by omega) (by omega))).trans (h4 j hj)

/-- A half word of the arena below the top stays. -/
theorem Kx.Le.hw {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) {a : W} (h4 : a.toNat % 4 = 0) (h1 : 283467841536 ≤ a.toNat) (h2 : a.toNat < x.top) : ld32 C s'.mem a = ld32 C s.mem a :=
  hl.frd (H := fun _ => False) hk a h4 h1 h2 fun q => q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **A class of a stored family.**  `r` is the state after the reading, `x` the state now; the first words of the row `a` are written. -/
theorem Kx.clsOut {r : Kx V G g0 s} (h : r.Pvs pl B ns F cv tv p cap es b s0) (Y : Gy G) {f : Name → Option ConstantInfo} (hf : FndX G.env f) {x : Kx V G g0 s'} (rx : r.Le r.top ClcZ x) {a : W} (h8 : a.toNat % 8 = 0) (har : r.top ≤ a.toNat) (hat : a.toNat + 128 ≤ x.top)
    {lo hi : Nat} (hlr : r.top ≤ lo) (hla : lo ≤ a.toNat) (_hah : a.toNat + 128 ≤ hi) (hhi : hi ≤ x.top)
    {iw uw dw : W} {I : Name} {us : List Level} {ds : List Expr} (hc : r.Nm iw I) (hu : r.Ls uw us) (hd : r.Ts dw ds) (hda : Avd (MsH lo hi) dw.toNat ds.length) (hdl : ds.length < 2 ^ 30) (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true)
    {j : Nat} (h0 : ld32 C s'.mem (a + 0) = some iw) (h4 : ld32 C s'.mem (a + 4) = some uw) (h60 : ld32 C s'.mem (a + 60) = some (nw j)) (hm : B.names.findIdx? (· == I) = none)
    {cw sw sn msw nsw ncw okw : W} {w : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s2 (y : Kx V G g0 s2) M nd, x.Le a.toNat QsW y → x.Frd (fun b => a.toNat ≤ b ∧ b < a.toNat + 128) s2 → y.MsO (MsH lo hi) a M j → M.member = none → MjOk G.env B.np B.tys.length M → (∀ m, y.P m → x.P m ∧ MjK G.env m.M B ns cv tv es s0 f ⟨I, us, ds⟩ M) →
      Q (.norm [nd, dw, uw, iw, a, cw, sw, sn, msw, nsw, ncw, okw, nw B.tys.length, nw B.np]) s2) :
    wp ((fun (x : List W) (w : W) => PM.ev (fun s => ld64 C s.mem 68719483624) fun v => if x.getD 3 0 = v then PM.throw (nm [69, 114, 114]) 18 else PM.popS List.tail ((Nm.l_nest_container C (x.getD 3 0)).call (fun w_2 => if w_2 = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.ev (fun x => ld64 C x.mem 68719478576) fun v => PM.ev (fun x => ld64 C x.mem 68719478584) fun v_12 => if x.getD 0 0 < v then PM.throw (nm [69, 114, 114]) 18 else PM.popS (fun vs => vs.tail.tail.tail) ((PM.popS List.tail (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 5 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 6 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.popS List.tail ((Fd C Nm.prog (nm [120, 111, 95, 98, 118, 98]) [v]).call (fun w => if w = 0 then PM.popS List.tail (((Fd C Nm.prog (nm [120, 111, 95, 102, 118, 103, 101]) [v, x.getD 18 0]).call (fun w => PM.pure (SR.norm (w :: v :: x))) PM.throw).seqS fun x => if x.getD 0 0 = 0 then PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))) else PM.throw (nm [69, 114, 114]) 18) else PM.throw (nm [69, 114, 114]) 18) PM.throw)) (0 :: v_12 :: v :: w_2 :: w :: x.set 0 v))).seqS fun x => (PM.popS (fun vs => vs.tail.tail) ((PM.while (fun x1 _x2 => some (if x1.getD 1 0 < x1.getD 6 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 7 0 + x.getD 1 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld64 C s.mem 292057776272) fun y_1 => (Fd C Nm.prog (nm [120, 111, 95, 110, 101, 115, 116, 95, 111, 99, 99]) [y, y_1, x.getD 18 0, 0, 0]).call (fun w => PM.popS List.tail ((if w = 0 then PM.pure (SR.norm (w :: x)) else PM.pure (SR.norm (w :: x.set 0 1))).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) PM.throw) (0 :: 0 :: x)).seqS fun x => if x.getD 0 0 = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm x))).seqS fun x => (Fd C Nm.prog (nm [105, 110, 100, 95, 111, 117, 116, 115, 105, 100, 101, 95, 105, 110, 115, 116]) [x.getD 7 0, x.getD 6 0, x.getD 5 0, x.getD 4 0]).call (fun w => PM.ev (fun x => ld64 C x.mem 68719478576) fun v => PM.ev (fun s => ld64 C s.mem 292057776224) fun v_13 => PM.popS (fun vs => vs.tail.tail) (((Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [w, v_13]).call (fun w_3 => if w_3 = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm (v :: w :: x))) PM.throw).seqS fun x => (Nm.l_xalloc C ((x.getD 2 0 + 1) <<< (4 : Nat))).call (fun w => PM.popS List.tail (((Nm.l_nest_ctor_descs C (x.getD 9 0) w).call (fun _x_1 => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => ((Nm.l_nest_descs_lv C (x.getD 0 0) (x.getD 3 0) (x.getD 9 0)).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 11 0 + 8) (x.getD 8 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 16) (x.getD 7 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 20) (x.getD 4 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 24) (x.getD 1 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 28) 0) (PM.upd (fun x_1 => ConPanqueque.Lift.st64 C x_1 (x.getD 11 0 + 32) (x.getD 0 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 11 0 + 40) (x.getD 3 0)) ((PM.popS List.tail (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 8 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 9 0 + x.getD 0 0 <<< (2 : Nat))) fun v => ((Fd C Nm.prog (nm [105, 120, 101, 95, 99, 104, 101, 99, 107]) [v]).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: x))).seqS fun x => (Fd C Nm.prog (nm [105, 110, 100, 95, 102, 97, 109, 105, 108, 121, 95, 107, 101, 121, 95, 99, 104, 101, 99, 107]) [x.getD 10 0, x.getD 9 0, x.getD 8 0, x.getD 7 0]).call (fun _x_1 => PM.pure (SR.norm x)) PM.throw))))))))) PM.throw)) PM.throw)) PM.throw)) [nw ds.length, dw, uw, iw, a, cw, sw, sn, msw, nsw, ncw, okw, nw B.tys.length, nw B.np] w) Q X s' := by
  have x8 := x.t8; have hxt := x.th; have rl := r.tl
  have hnt := h.ph.ph.tab.ntl
  have hnp := h.nc.np
  have hNl : B.names.length = B.tys.length := List.length_map ..
  have c1 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776384 → s'.mem q = s.mem q := fun q hq => rx.ps q (by unfold Pst; omega) fun z => z.sep.2.2.2.1 hq
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have rm : ∀ (m : W → W) (a : W), 68719478576 ≤ a.toNat ∧ a.toNat < 68719478592 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have hP := h.cl rx
  -- not `Quot`
  obtain ⟨i, i1, i2, i3⟩ := hP.ph.ph.wc 68719483624 quotName (by decide)
  have hbd := x.Q.inv.nam.bd
  have hqn : x.Nm (nw i) quotName := ⟨i, rfl, by omega, i3⟩
  refine wp_ev i2 (wp_ite (fun _ => wp_throw (G.hE _ _)) fun k2 => ?_)
  have hnq : I ≠ quotName := fun e => k2 ((x.nm_iff (rx.nm hc) hqn).2 e)
  -- the family and its constructors
  refine wp_popS (wp_call ((x.dec.container (ctx := ⟨[], [], 0, [], [], .zero, f, [], false⟩) hf ((x.le_dec (k := 0) (Z := NoW)).nm (rx.nm hc))).imp (fun w2 s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q))
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q0 => ?_
  obtain ⟨-, npc, cs, hC, npl, csl, r0, r1, hI, hA⟩ := y3.resolve_left q0
  have xy : x.Le x.top NoW y := x.le_dec.trans (y1 _) (Nat.le_refl _)
  refine wp_ev ((rm _ _ (by decide)).trans (congrArg some r0)) (wp_ev ((rm _ _ (by decide)).trans (congrArg some r1)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => ?_))
  have hle : npc ≤ ds.length := Nat.le_of_not_lt fun q => q1 ((nw_ltI (by omega) npl).2 q)
  have htl : (ds.take npc).length = npc := by rw [List.length_take]; omega
  have hd' : r.Ts dw (ds.take npc) := hd.front (by omega) fun j hj => by rw [List.getElem_take]
  have hsub : ∀ a ∈ ds.take npc, a ∈ ds := fun a ha => List.mem_of_mem_take ha
  -- the parameters are closed
  refine wp_popS (wp_seqS (wp_popS ?_))
  have ry := rx.trans xy.no rx.top
  refine y.guardL (l := [nw cs.length, nw npc, w2, w, nw npc, dw, uw, iw, a, cw, sw, sn, msw, nsw, ncw, okw, nw B.tys.length, nw B.np]) 4 5 17 (ry.ts hd' (Nat.le_refl _)) (np := B.np) (by omega) (by omega) (by rw [htl]; rfl) rfl rfl fun s2 z z1 z2 => ?_
  show wp _ _ _ _
  -- a member occurs
  have rz := ry.trans z1.no ry.top
  have hPz := h.cl rz
  refine wp_seqS (wp_popS (wp_seqS ?_))
  refine z.anyOcc (l := [nw cs.length, nw npc, w2, w, nw npc, dw, uw, iw, a, cw, sw, sn, msw, nsw, ncw, okw, nw B.tys.length, nw B.np]) 4 5 16 (names := B.names) (by obtain ⟨p, p1, p2, -⟩ := hPz.ph.mp.mn; exact ⟨p, p1, p2⟩) (rz.ts hd' (Nat.le_refl _)) (by omega) (by rw [htl]; rfl) rfl (by rw [hNl]; rfl) fun s3 u bw u1 u2 => ?_
  show wp (if bw = 0 then _ else _) _ _ _
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => wp_pure ?_
  -- its instance
  have ru := rz.trans u1.no rz.top
  have hl2 := h.nc
  show wp (PM.call (Fd C Nm.prog _ [iw, uw, dw, nw npc]) _ _) _ _ _
  rw [Fd_ind_outside_inst G.hctx, ← htl]
  have rud := ru.trans (u.le_dec (k := u.top)).no ru.top
  refine wp_call ((u.dec.outInst (h.cl rud).ph.ph.wc (rud.nm hc) (rud.lz hu.lz) (rud.ts hd' (Nat.le_refl _)) (by omega) fun a ha => hdc a (hsub a ha)).imp (fun si s4 ⟨v, n, sl, v1, v2, v3, v4, v5⟩ => ?_) fun _ _ _ q => wp_throw q)
  rw [htl]
  refine wp_ev ((rm _ _ (by decide)).trans (congrArg some v3)) (wp_ev (dm _ _ (by decide)) (wp_popS (wp_seqS ?_)))
  have rv := rud.trans v1.no rud.top
  have hPv := h.cl rv
  refine wp_call ((v.dec.lvEq ((v.le_dec (k := 0) (Z := NoW)).lv v2) ((v.le_dec (k := 0) (Z := NoW)).lv hPv.st)).imp (fun q s5 ⟨e, e1, e2, e3⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun q3 => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have heq : Level.isEquiv sl s0 = true := Classical.byContradiction fun k => q3 (by rw [e3, ite_eq_right k])
  have xe : x.Le x.top NoW e := ((((xy.trans z1 xy.top).trans u1 (by have := xy.top; have := z1.top; omega)).trans (u.le_dec (k := u.top)) (by have := xy.top; have := z1.top; have := u1.top; omega)).trans v1 (by have := xy.top; have := z1.top; have := u1.top; show _ ≤ u.top; omega)).trans (v.le_dec.trans (e1 v.top) (Nat.le_refl _)) (by have := xy.top; have := z1.top; have := u1.top; have : u.top ≤ v.top := v1.top; omega)
  clear v1 v2 v3 e1 e3 hPv rv rud ru rz hPz ry z1 u1 y1 r0 r1
  -- the constructors
  show wp (PM.call (Nm.l_xalloc C ((nw cs.length + 1) <<< (4 : Nat))) _ _) _ _ _
  refine wp_call ((e.dec.room16L (n := cs.length) (by omega)).imp (fun cd s6 ⟨g, g1, g2, g3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have g2 : cd.toNat = e.top := g2
  have g3 : e.top + 16 * (cs.length + 1) ≤ g.top := g3
  have eg : e.Le e.top NoW g := e.le_dec.trans g1 (Nat.le_refl _)
  have e8 := e.t8; have xet := xe.top; have egt := eg.top
  have xg := xe.trans eg xe.top
  have rg := rx.trans xg.no rx.top
  have gd := g.le_dec (k := g.top) (Z := NoW)
  refine wp_call ((g.dec.ctorDescs (ctx := ⟨[], [], 0, [], [], .zero, f, [], false⟩) hf ((rg.trans gd.no rg.top).nm hc) hC hI hA (p := cd) (by omega) (by omega) (by show _ ≤ g.top; omega)).imp (fun q s7 ⟨_, o, o1, o2, o3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have o2 : o.top = g.top := o2
  have xo : x.Le x.top NoW o := xg.trans ((g.le_dec (k := cd.toNat) (Z := NoW)).trans o1 (Nat.le_refl _)) (by omega)
  have ro := rx.trans xo.no rx.top
  show wp (PM.seqS (PM.call (Nm.l_nest_descs_lv C cd (nw cs.length) uw) _ _) _) _ _ _
  refine wp_seqS (wp_call ((o.dec.descsLv (Kx.Dsc.keep (o.le_dec (k := o.top) (Z := NoW)) o3 (by omega) (by have := o.th; omega) (by omega) fun _ _ _ _ => rfl) (by omega) ((ro.trans (o.le_dec (k := o.top)).no ro.top).lz hu.lz)).imp (fun q s8 ⟨k, k1, k2, kL⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q))
  have k2 : k.top = o.top := k2
  have ok := (o.le_dec (k := o.top) (Z := NoW)).trans (k1 o.top) (Nat.le_refl _)
  have xk : x.Le x.top NoW k := xo.trans ok (by omega)
  have k3 : k.Dsc cd cs := ok.dsc (Nat.le_refl _) o3 (by omega) (by omega) (by omega)
  have hkt := k.th
  -- the row
  have dA : ∀ q : W, q.toNat % 8 = 0 → a.toNat ≤ q.toNat → q.toNat < a.toNat + 128 → C.dom q = true := fun q q8 q1 q2 => G.hA q q8 (by omega) (by omega)
  obtain ⟨m1, p1, m2, p2, m3, p3, -, m4, p4, m5, p5, m6, p6, m7, p7, fr, ⟨t0, t4, t60⟩, t8, t16, t20, t24, t28, t32, t40⟩ := rowB7 (C := C) s8.mem h8 dA (by omega) dw (nw npc) (nw npc) (nw n) 0 cd (nw cs.length)
  show wp _ _ _ _
  refine wp_upd p1 (wp_upd p2 (wp_upd p3 (wp_upd p4 (wp_upd p5 (wp_upd p6 (wp_upd p7 ?_))))))
  obtain ⟨o', l1, l2, l3⟩ := k.row128 h8 (by omega) (by omega) fr
  have lk : ∀ n : Nat, n < 2 ^ 32 → lo32 (nw n) = nw n := fun n hn => lo32_of (by rw [nw_toNat hn]; exact hn)
  have xl : x.Le a.toNat NoW o' := (xk.mono (by omega) fun _ q => q).trans l1 (Nat.le_refl _)
  have hFx : x.Frd (fun b => a.toNat ≤ b ∧ b < a.toNat + 128) (⟨m7, s8.clock, s8.ffi⟩ : St σ) := (xk.frd (Nat.le_refl _)).trans l3 xk.top
  have rl' : r.Le r.top ClcZ o' := rx.trans xl.no har
  have hA3 : MsH lo hi = MsH lo hi := rfl
  have hD : o'.Dsc cd cs := Kx.Dsc.keep l1 k3 (by omega) (by omega) (by omega) fun b b4 b1 b2 => l3 b b4 (by omega) (by omega) fun q => by omega
  have hM : o'.MsO (MsH lo hi) a { ind := I, lvls := us, ds := ds.take npc, nPc := npc, nIdx := n, ctors := cs, member := none, pfvs := tv } j := by
    have row : ∀ i : W, i.toNat < 128 → i.toNat % 4 = 0 → ld32 C s8.mem (a + i) = ld32 C s'.mem (a + i) := fun i hi h4 => by
      have e1 := row_off (a := a) (by omega) i hi
      exact xk.hw (Nat.le_refl _) (by omega) (by omega) (by omega)
    refine ⟨⟨iw, t0.trans ((row 0 (by decide) (by decide)).trans h0), rl'.nm hc⟩, ⟨uw, t4.trans ((row 4 (by decide) (by decide)).trans h4), rl'.lvs hu⟩, ?_, ⟨by rw [t16, lk _ npl]; show _ = some (nw (ds.take npc).length); rw [htl], by show (ds.take npc).length < _; omega⟩,
      ⟨by rw [t20, lk _ npl], npl⟩, ⟨by rw [t24, lk _ v4], v4⟩, t28, ?_, ⟨by rw [t40, lk _ (by omega)], csl⟩, t60.trans ((row 60 (by decide) (by decide)).trans h60)⟩
    · show Avd _ (m7 (a + 8)).toNat _ ∧ o'.Ts (m7 (a + 8)) _
      rw [t8]
      exact ⟨fun b b1 b2 => hda b b1 (by rw [htl] at b2; omega), rl'.ts hd' (Nat.le_refl _)⟩
    · show (Avd _ (m7 (a + 32)).toNat _ ∧ (m7 (a + 32)).toNat % 8 = 0 ∧ 283467841536 ≤ (m7 (a + 32)).toNat ∧ (m7 (a + 32)).toNat + 16 * cs.length ≤ o'.top) ∧ o'.Dsc (m7 (a + 32)) _
      rw [t32]
      exact ⟨⟨fun b b1 _ b3 => by unfold MsH at b3; omega, by omega, by omega, by omega⟩, hD⟩
  -- the parameters typed
  have hPo := h.cl rl'
  obtain ⟨Lp, hqb⟩ := hPo.ph.ph.qb hPo.ql
  refine wp_seqS (wp_popS ?_)
  refine o'.ixeL Y hqb (l := [cd, nw n, si, nw cs.length, nw npc, w2, w, nw npc, dw, uw, iw, a, cw, sw, sn, msw, nsw, ncw, okw, nw B.tys.length, nw B.np]) 7 8 (rl'.ts hd' (Nat.le_refl _)) (by omega) (by rw [htl]; rfl) rfl fun s9 e5 f1 f2 => ?_
  show wp (PM.call (Fd C Nm.prog _ [iw, uw, dw, nw npc]) _ _) _ _ _
  rw [Fd_ind_family_key_check G.hctx, ← htl]
  have rf : r.Le r.top ClcZ e5 := rl'.trans (f1.mono (Nat.le_refl _) fun q z => .inl z) rl'.top
  have rfd := rf.trans (e5.le_dec (k := e5.top)).no rf.top
  have hPf := h.cl rfd
  obtain ⟨Lp', hqb'⟩ := hPf.ph.ph.qb hPf.ql
  refine wp_call ((e5.dec.keyCheck Y hPf.ph.ph.wc hqb' hf (rfd.nm hc) (rfd.lz hu.lz) (rfd.ts hd' (Nat.le_refl _)) (by omega) fun a ha => hdc a (hsub a ha)).imp (fun q s10 ⟨e6, f3, _, f4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have oe : o'.Le o'.top QsW e6 := (f1.trans (e5.le_dec (k := e5.top)) f1.top).trans f3 f1.top
  have hot : x.top ≤ o'.top := by omega
  refine hQ _ e6 { ind := I, lvls := us, ds := ds.take npc, nPc := npc, nIdx := n, ctors := cs, member := none, pfvs := tv } _ (xl.no.trans oe (by omega)) (hFx.trans (oe.frd (Nat.le_refl _)) hot) ?_ rfl ⟨fun t ht => (nomatch ht), fun _ => ⟨z2, hI.imp fun cv h => h.imp fun caps h => ⟨h, v5.2 cv caps h⟩, hA⟩, fun a ha => (z2 a ha).1, kL⟩ fun m hmm => ?_
  · refine hM.keep oe (oe.frd (H := fun _ => False) (Nat.le_refl _)) (fun _ q => q.elim) h8 (by omega) fun q q8 q1 q2 => oe.ar q (by unfold Arn; omega) (by omega)
  obtain ⟨m1', m2'⟩ := f4 m hmm
  refine ⟨xl.p m (f2 m ((e5.le_dec (k := 0) (Z := NoW)).p m m1')), fun fe ps e7 h2 h3 h4 => ?_⟩
  have hN : ((B.shc ns cv).withSort s0).memberNames = B.names := BlE.shc_names ns cv
  subst e7
  exact majOut (p := (B.shc ns cv).withSort s0) (by rw [hN]; exact hm) hnq hC hle z2 (by rw [hN]; exact u2 q2) (v5.1 _ fe h3 hf rfl) heq (m2' fe.env ps s0 B.np h2 h3 h4)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.clsOut
