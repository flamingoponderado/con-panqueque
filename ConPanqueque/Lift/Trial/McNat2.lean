import ConPanqueque.Lift.Trial.McNat

/-!
# Trial: `m_nat`

An operation on two references, computed without entering the operands' values in the pool where that can be avoided.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natLitStored natOpResult natName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD mkNatM mkNatK natRes2 rawNat2 bools2)
open NM (MRed Eqv Eqvs clo uses Val natResult)

variable {σ : Type}

theorem LinOp.lt {op : Nat} (h : LinOp op) : op < 14 := by unfold LinOp at h; omega
theorem op_pred {op : Nat} (h : op < 14) : nw (op + 1) - 1 = nw op := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega

/-- The word of a number that `V` has. -/
def NumOK (V : Val) (w : W) (fs : State) : Prop := ∃ R n, Fact fs V R ∧ R.rawNat? = some n ∧ NumL fs.atoms w n

/-- An operand that is itself an operation, with the numbers of its operands. -/
def OpdC (V : Val) (r f hi lo : W) (σm : MSt) (fs : State) : Prop :=
  ∃ op M A1 A0 i, f = nw (op + 1) ∧ LinOp op ∧ opNs[op]? = some M ∧ InnerM V M A1 A0 ∧ i < 2 ^ 29 ∧ r = cref i ∧ σm i = some ⟨.cell V, 2⟩ ∧ NumOK A1 hi fs ∧ NumOK A0 lo fs

/-- An operand: a number, or an operation. -/
def MOpd (V : Val) (r f hi lo x : W) (σm : MSt) (fs : State) : Prop := (f = 0 ∧ NumOK V x fs) ∨ OpdC V r f hi lo σm fs

theorem OpdC.ne {V : Val} {r f hi lo : W} {σm : MSt} {fs : State} (h : OpdC V r f hi lo σm fs) : f ≠ 0 := by
  obtain ⟨op, M, A1, A0, i, rfl, h2, -⟩ := h
  intro e
  have h3 := LinOp.lt h2
  exact absurd (nw_inj (a := op + 1) (b := 0) (by omega) (by decide) e) (Nat.succ_ne_zero _)

/-- The reference of a small number. -/
theorem lit_ref {σm : MSt} {I : IdMap} {fs : State} {n : Nat} (hn : n < 2 ^ 31) : RefM σm I fs (nw n ||| 2147483648) (.lit (.natVal n)) := by
  have e : (nw n ||| 2147483648 : W).toNat = n + 2 ^ 31 := by
    rw [BitVec.toNat_or, nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hn]; omega
  have := RefM.lit (σ := σm) (I := I) (s := fs) (r := nw n ||| 2147483648) (by omega) (by omega)
  rwa [e, Nat.add_sub_cancel] at this

/-- **The value of an operand that is an operation.** -/
theorem inner_fact {fs : State} {op : Nat} {M : Name} (hM : opNs[op]? = some M) (ho : LinOp op) (hn : fs.cfg.natLit = true) {V A1 A0 R1 R0 : Val} {a c : Nat} (hin : InnerM V M A1 A0) (hX : Fact fs A1 R1) (hx : R1.rawNat? = some a)
    (hY : Fact fs A0 R0) (hy : R0.rawNat? = some c) : Fact fs V (.lit (.natVal (binF op a c))) :=
  (hin.eqv fs).fact.trans (op_fact hM hn hX hx hY hy fun _ _ => by rw [lin_op hM (LinOp.no45 ho)]; rfl)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

theorem MStep.dc {kb b1 : W} {ty1 : Gh} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I1 : IdMap} {fs1 : State} (h : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs ty1 b1 s1.dec I1 fs1 := h.trans (h.pre.same (Sx := Sx) (v0 := v0) kb rfl rfl) (Nat.le_refl _)

theorem NumOK.step {V : Val} {w : W} (h : NumOK V w fs) {kb b1 : W} {ty1 : Gh} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I1 : IdMap} {fs1 : State} (hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (hwf : fs.WF) : NumOK V w fs1 := by
  obtain ⟨R, n, h1, h2, h3⟩ := h
  exact ⟨R, n, hm.fact hwf h1, h2, h3.mono hm.later.atoms⟩
theorem MInR.up {V : Val} {r w : W} {σ1 σ2 : MSt} (h : MInR V r w σ1) (hl : σ1.Le σ2) : MInR V r w σ2 := h.imp_right fun ⟨op, M, A1, A0, i, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨op, M, A1, A0, i, h1, h2, h3, h4, h5, h6, hl _ _ h7⟩
theorem OpdC.step {V : Val} {r f hi lo : W} (h : OpdC V r f hi lo ty.pool.ms.at_ fs) {kb b1 : W} {ty1 : Gh} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I1 : IdMap} {fs1 : State} (hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (hwf : fs.WF) :
    OpdC V r f hi lo ty1.pool.ms.at_ fs1 := by
  obtain ⟨op, M, A1, A0, i, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨op, M, A1, A0, i, h1, h2, h3, h4, h5, h6, hm.pm _ _ h7, h8.step hm hwf, h9.step hm hwf⟩
theorem MOpd.step {V : Val} {r f hi lo x : W} (h : MOpd V r f hi lo x ty.pool.ms.at_ fs) {kb b1 : W} {ty1 : Gh} {m : W → W} {φ : HolFfiState σ} {s1 : St σ} {I1 : IdMap} {fs1 : State} (hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty m φ I fs ty1 b1 s1 I1 fs1) (hwf : fs.WF) :
    MOpd V r f hi lo x ty1.pool.ms.at_ fs1 := h.imp (fun c => ⟨c.1, c.2.step hm hwf⟩) fun c => c.step hm hwf

theorem bools_le {fs fs' : State} (h : fs.Le fs') (hb : bools2 fs = true) : bools2 fs' = true := by
  unfold bools2 at hb ⊢; rw [h.ct, h.cfg]; exact hb

/-- **`m_nat`.** -/
theorem nat_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) {c op : Nat} {K : Name} (hop : ld8 C s.mem (272730423296 + nw c) = some (nw (op + 1)))
    (hK : opNs[op]? = some K) {r1 r2 : W} {V1 V2 : Val} (hw1 : ld32 C s.mem (b - 4) = some r1) (hw2 : ld32 C s.mem (b - 8) = some r2) (hr1 : RefM ty.pool.ms.at_ I fs r1 V1) (hr2 : RefM ty.pool.ms.at_ I fs r2 V2)
    (hrea : Rea v0 fs (.app (.const K []) [V1, V2])) :
    wp (Nm.l_m_nat C (nw c) b) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b fun w σm I' fs' => w = 0 ∨ ∃ R, RefM σm I' fs' w R ∧ Fact fs' (.app (.const K []) [V1, V2]) R) X s := by
  have hN := Nat.le_of_lt h.clk
  have hwf := h.wf
  have hP := h.pre.pre
  have ho : op < 14 := (List.getElem?_eq_some_iff.mp hK).1
  have hrea1 : Rea v0 fs V1 := hrea.arg List.mem_cons_self
  have hrea2 : Rea v0 fs V2 := hrea.arg (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  obtain ⟨fl, f1, f2⟩ := (H.cfg hP.tab).natLit
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.pre.open H.ma
  unfold Nm.l_m_nat
  show wp (Nm.s_m_nat C _ _).1 _ _ _
  dsimp only [Nm.s_m_nat]
  have no : MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (fun w σm I' fs' => w = 0 ∨ ∃ R, RefM σm I' fs' w R ∧ Fact fs' (.app (.const K []) [V1, V2]) R) 0 s := ⟨ty, I, fs, h.pre.refl b, .inl rfl⟩
  refine wp_ev (by exact hop) (wp_ev (by exact f1) (wp_ite (fun _ => wp_pure no) fun q0 => ?_))
  have hnl : fs.cfg.natLit = true := by
    cases hn : fs.cfg.natLit with
    | true => rfl
    | false => exact absurd (f2.mpr hn) q0
  have hnl' : ∀ {fs1 : State}, Later fs fs1 → ∀ fs', Later fs1 fs' → fs'.cfg.natLit = true := fun h1 fs' h2 => h2.nat (h1.nat hnl)
  rw [op_pred ho]
  have e45 : ∀ {k : Nat}, k < 14 → (nw op = nw k ↔ op = k) := fun hk => ⟨fun e => nw_inj (by omega) (by omega) e, fun e => by rw [e]⟩
  refine wp_retS (wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ s1.clock ≤ N ∧ ys = [nw op, nw c, b] ∧ (op = 4 ∨ op = 5 → bools2 fs = true)) ?_ ?_)
  · refine wp_ite (fun q => wp_pure ⟨rfl, rfl, hN, rfl, fun c => absurd q ?_⟩) fun _ => ?_
    · rcases c with rfl | rfl <;> decide
    · refine wp_callC hN (fun _ => nat_bool_ok_eng H.cfg H.ct.rd hP.dec) fun w s1 hc1 hw => ?_
      obtain ⟨rfl, hw⟩ := hw
      refine wp_ite (fun _ => wp_pure ⟨ty, I, fs, h.pre.same (Sx := Sx) (v0 := v0) b rfl rfl, .inl rfl⟩) fun q => wp_pure ⟨rfl, rfl, hc1, rfl, fun _ => ?_⟩
      cases hb : bools2 fs with
      | true => rfl
      | false => exact absurd (hw.mpr hb) q
  rintro ys s1 ⟨e1, e2, hc1, rfl, hb2⟩
  have hm1 := h.pre.pin (Sx := Sx) (v0 := v0) (s' := s1) H.env H.ma hle hW hmp e1 e2
  refine wp_ev (by show ld32 C s1.mem _ = _; rw [e1]; exact hw1) (wp_ev (by show ld32 C s1.mem _ = _; rw [e1]; exact hw2) ?_)
  have e64 : (nw op).toNat = op := nw_toNat (by omega)
  refine wp_ite (fun _ => wp_popS ?_) fun q => absurd (show (nw op).toNat < 64 by omega) q
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  simp only [e64]
  -- operands that are operations
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ MInR V1 r1 fa ty1.pool.ms.at_ ∧ MInR V2 r2 fb ty1.pool.ms.at_) ?_ ?_
  · have hr1' := hm1.ref hwf hr1
    have hr2' := hm1.ref hwf hr2
    refine wp_ite (fun q => wp_pure ⟨0, 0, 0, 0, 0, 0, 0, 0, _, I, fs, rfl, hc1, hm1, fun _ => ⟨rfl, rfl⟩, .inl rfl, .inl rfl⟩) fun q => ?_
    have hlo : LinOp op := lin_dec op ho q
    refine wp_ev (by show ld64 C s1.mem _ = _; rw [e1]; exact hmp) (wp_popS (wp_seqS (wp_callC hc1 (fun _ => inner_wp H hm1.dc.pre hr1') fun w s2 hc2 hw => wp_pure ?_)))
    obtain ⟨rfl, hwA⟩ := hw
    refine wp_callC hc2 (fun _ => inner_wp H hm1.dc.dc.pre hr2') fun w' s3 hc3 hw => wp_pure ?_
    obtain ⟨rfl, hwB⟩ := hw
    exact ⟨0, 0, 0, 0, 0, 0, w', w, _, I, fs, rfl, hc3, hm1.dc.dc, fun c => absurd hlo c, hwA, hwB⟩
  clear hm1
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ (fa = 0 ∨ OpdC V1 r1 fa xa xb ty1.pool.ms.at_ fs1) ∧ MInR V2 r2 fb ty1.pool.ms.at_) ?_ ?_
  · -- the numbers of an operand that is an operation
    refine wp_ite (fun q => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, .inl q, hB⟩) fun q => ?_
    obtain ⟨op', M', A1, A0, i, hfa, ho', hM', hin, hi, hri, hσ⟩ := hA.resolve_left q
    refine wp_seqS ?_
    show wp ((Fd C Nm.prog _ [r1, 1]).call _ _) _ _ _
    rw [Fd_minarg hctx, hri]
    refine wp_callC hc1 (fun hc => inarg_wp H M (hm1.dc.ini h.v0 hc) (hnl' hm1.later) hi hσ hin (hm1.rea hwf h.v0 hrea1) (k := 1) (by decide)) fun w s2 hc2 hw => wp_pure ?_
    obtain ⟨ty2, I2, fs2, hm2, hw1⟩ := hw
    have hw1 : NumR A1 w ty2.pool.ms.at_ I2 fs2 := hw1
    have hm12 := hm1.trans hm2 (Nat.le_refl _)
    refine wp_ite (fun q1 => wp_pure ⟨y, x, yb, ya, xb, w, fb, 0, ty2, I2, fs2, rfl, hc2, hm12, (fun q => ⟨rfl, (hln q).2⟩), .inl rfl, hB.up hm2.pm⟩) fun q1 => ?_
    have hw1 := hw1.resolve_left q1
    refine wp_seqS ?_
    show wp ((Fd C Nm.prog _ [cref i, 0]).call _ _) _ _ _
    rw [Fd_minarg hctx]
    refine wp_callC hc2 (fun hc => inarg_wp H M (hm12.dc.ini h.v0 hc) (hnl' hm12.later) hi (hm2.pm _ _ hσ) hin (hm12.rea hwf h.v0 hrea1) (k := 0) (by decide)) fun w0 s3 hc3 hw => wp_pure ?_
    obtain ⟨ty3, I3, fs3, hm3, hw0⟩ := hw
    have hw0 : NumR A0 w0 ty3.pool.ms.at_ I3 fs3 := hw0
    have hm13 := hm12.trans hm3 (Nat.le_refl _)
    have hm23 := hm2.trans hm3 (Nat.le_refl _)
    refine wp_ite (fun q2 => wp_pure ⟨y, x, yb, ya, w0, w, fb, 0, ty3, I3, fs3, rfl, hc3, hm13, (fun q => ⟨rfl, (hln q).2⟩), .inl rfl, hB.up hm23.pm⟩) fun q2 => ?_
    exact wp_pure ⟨y, x, yb, ya, w0, w, fb, fa, ty3, I3, fs3, rfl, hc3, hm13, hln, .inr ⟨op', M', A1, A0, i, hfa, ho', hM', hin, hi, rfl, hm23.pm _ _ hσ, NumOK.step hw1 hm3 hm12.pre.pre.wf, hw0.resolve_left q2⟩, hB.up hm23.pm⟩
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ MOpd V1 r1 fa xa xb x ty1.pool.ms.at_ fs1 ∧ MInR V2 r2 fb ty1.pool.ms.at_) ?_ ?_
  · -- the number of another operand
    refine wp_ite (fun q => ?_) fun q => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, .inr (hA.resolve_left q), hB⟩
    refine wp_seqS ?_
    show wp ((Fd C Nm.prog _ [r1]).call _ _) _ _ _
    rw [Fd_mnum hctx]
    refine wp_callC hc1 (fun hc => num_wp H M (hm1.dc.ini h.v0 hc) (hnl' hm1.later) (hm1.ref hwf hr1) (hm1.rea hwf h.v0 hrea1)) fun w s2 hc2 hw => wp_pure ?_
    obtain ⟨ty2, I2, fs2, hm2, hw⟩ := hw
    have hm12 := hm1.trans hm2 (Nat.le_refl _)
    refine wp_ite (fun q1 => wp_pure ⟨ty2, I2, fs2, hm12, .inl rfl⟩) fun q1 => ?_
    exact wp_pure ⟨y, w, yb, ya, xb, xa, fb, fa, ty2, I2, fs2, rfl, hc2, hm12, hln, .inl ⟨q, hw.resolve_left q1⟩, hB.up hm2.pm⟩
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ MOpd V1 r1 fa xa xb x ty1.pool.ms.at_ fs1 ∧ (fb = 0 ∨ OpdC V2 r2 fb ya yb ty1.pool.ms.at_ fs1)) ?_ ?_
  · -- the numbers of an operand that is an operation
    refine wp_ite (fun q => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, .inl q⟩) fun q => ?_
    obtain ⟨op', M', A1, A0, i, hfa, ho', hM', hin, hi, hri, hσ⟩ := hB.resolve_left q
    refine wp_seqS ?_
    show wp ((Fd C Nm.prog _ [r2, 1]).call _ _) _ _ _
    rw [Fd_minarg hctx, hri]
    refine wp_callC hc1 (fun hc => inarg_wp H M (hm1.dc.ini h.v0 hc) (hnl' hm1.later) hi hσ hin (hm1.rea hwf h.v0 hrea2) (k := 1) (by decide)) fun w s2 hc2 hw => wp_pure ?_
    obtain ⟨ty2, I2, fs2, hm2, hw1⟩ := hw
    have hw1 : NumR A1 w ty2.pool.ms.at_ I2 fs2 := hw1
    have hm12 := hm1.trans hm2 (Nat.le_refl _)
    refine wp_ite (fun q1 => wp_pure ⟨y, x, yb, w, xb, xa, 0, fa, ty2, I2, fs2, rfl, hc2, hm12, (fun q => ⟨(hln q).1, rfl⟩), hA.step hm2 hm1.pre.pre.wf, .inl rfl⟩) fun q1 => ?_
    have hw1 := hw1.resolve_left q1
    refine wp_seqS ?_
    show wp ((Fd C Nm.prog _ [cref i, 0]).call _ _) _ _ _
    rw [Fd_minarg hctx]
    refine wp_callC hc2 (fun hc => inarg_wp H M (hm12.dc.ini h.v0 hc) (hnl' hm12.later) hi (hm2.pm _ _ hσ) hin (hm12.rea hwf h.v0 hrea2) (k := 0) (by decide)) fun w0 s3 hc3 hw => wp_pure ?_
    obtain ⟨ty3, I3, fs3, hm3, hw0⟩ := hw
    have hw0 : NumR A0 w0 ty3.pool.ms.at_ I3 fs3 := hw0
    have hm13 := hm12.trans hm3 (Nat.le_refl _)
    have hm23 := hm2.trans hm3 (Nat.le_refl _)
    refine wp_ite (fun q2 => wp_pure ⟨y, x, w0, w, xb, xa, 0, fa, ty3, I3, fs3, rfl, hc3, hm13, (fun q => ⟨(hln q).1, rfl⟩), hA.step hm23 hm1.pre.pre.wf, .inl rfl⟩) fun q2 => ?_
    exact wp_pure ⟨y, x, w0, w, xb, xa, fb, fa, ty3, I3, fs3, rfl, hc3, hm13, hln, hA.step hm23 hm1.pre.pre.wf, .inr ⟨op', M', A1, A0, i, hfa, ho', hM', hin, hi, rfl, hm23.pm _ _ hσ, NumOK.step hw1 hm3 hm12.pre.pre.wf, hw0.resolve_left q2⟩⟩
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ MOpd V1 r1 fa xa xb x ty1.pool.ms.at_ fs1 ∧ MOpd V2 r2 fb ya yb y ty1.pool.ms.at_ fs1) ?_ ?_
  · -- the number of another operand
    refine wp_ite (fun q => ?_) fun q => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, .inr (hB.resolve_left q)⟩
    refine wp_seqS ?_
    show wp ((Fd C Nm.prog _ [r2]).call _ _) _ _ _
    rw [Fd_mnum hctx]
    refine wp_callC hc1 (fun hc => num_wp H M (hm1.dc.ini h.v0 hc) (hnl' hm1.later) (hm1.ref hwf hr2) (hm1.rea hwf h.v0 hrea2)) fun w s2 hc2 hw => wp_pure ?_
    obtain ⟨ty2, I2, fs2, hm2, hw⟩ := hw
    have hm12 := hm1.trans hm2 (Nat.le_refl _)
    refine wp_ite (fun q1 => wp_pure ⟨ty2, I2, fs2, hm12, .inl rfl⟩) fun q1 => ?_
    exact wp_pure ⟨w, x, yb, ya, xb, xa, fb, fa, ty2, I2, fs2, rfl, hc2, hm12, hln, hA.step hm2 hm1.pre.pre.wf, .inl ⟨q, hw.resolve_left q1⟩⟩
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  -- a sum of two products
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ MOpd V1 r1 fa xa xb x ty1.pool.ms.at_ fs1 ∧ MOpd V2 r2 fb ya yb y ty1.pool.ms.at_ fs1) ?_ ?_
  · refine wp_ite (fun _ => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩) fun q => ?_
    have q : ¬ (((if fa = 3 then (1 : W) else 0) &&& if fb = 3 then (1 : W) else 0) &&& if nw op = 0 then (1 : W) else 0) = 0 := q
    have qa : fa = 3 := Classical.byContradiction fun c => q (by rw [ite_eq_right c]; simp)
    have qb : fb = 3 := Classical.byContradiction fun c => q (by rw [ite_eq_right c]; simp)
    have qo : nw op = 0 := Classical.byContradiction fun c => q (by rw [ite_eq_right c]; simp)
    obtain rfl : op = 0 := (e45 (k := 0) (by decide)).mp qo
    refine wp_ite (fun _ => wp_ite (fun _ => ?_) fun _ => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩) fun _ => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
    have hn1 := hnl' hm1.later _ (.refl _)
    obtain ⟨op1, M1, A1, A0, i, hf1, ho1, hM1, hin1, hi1, hri1, hσ1, ⟨R1, n1, e1, e2, e3⟩, ⟨R0, n0, e4, e5, e6⟩⟩ := hA.resolve_left fun c => absurd (qa.symm.trans c.1) (by decide)
    obtain ⟨op2, M2, B1, B0, j, hf2, ho2, hM2, hin2, hi2, hri2, hσ2, ⟨Q1, k1, g1, g2, g3⟩, ⟨Q0, k0, g4, g5, g6⟩⟩ := hB.resolve_left fun c => absurd (qb.symm.trans c.1) (by decide)
    obtain rfl : op1 = 2 := by
      have := LinOp.lt ho1
      have := nw_inj (a := op1 + 1) (b := 3) (by omega) (by decide) (hf1.symm.trans qa); omega
    obtain rfl : op2 = 2 := by
      have := LinOp.lt ho2
      have := nw_inj (a := op2 + 1) (b := 3) (by omega) (by decide) (hf2.symm.trans qb); omega
    have F1 := inner_fact hM1 ho1 hn1 hin1 e1 e2 e4 e5
    have F2 := inner_fact hM2 ho2 hn1 hin2 g1 g2 g4 g5
    have F : Fact fs1 (.app (.const K []) [V1, V2]) (.lit (.natVal (n1 * n0 + k1 * k0))) :=
      op_fact hK hn1 F1 rfl F2 rfl fun _ _ => by rw [lin_op hK (by decide)]; rfl
    have hRf : Ref X := hP.evc.hX 20
    have hdr : DropOk s1.ffi relName := by obtain ⟨cells, hp, -⟩ := hm1.pre.pre.far; exact hp.evm.hint
    obtain ⟨N0, off, L, keep, b1, b2, b3⟩ := EPre.numL H.env hm1.dc.pre.pre
    refine wp_call ((bg_mul2_wp hD.reg H.dB H.dS hX hRf (s := s1.dec) b1 hdr (b2 _ _ e3) (b2 _ _ e6) (b2 _ _ g3) (b2 _ _ g6)).imp ?_ fun _ _ _ x => wp_throw x)
    intro w s2 hnp
    refine wp_popS (wp_seqS (wp_call ((b3 _ w s2.dec (NPost.post hD.reg hnp (.refl _) fun _ _ => rfl)).imp ?_ fun _ _ _ x => wp_throw x)))
    rintro z s3 ⟨v, fs2, I2, ty2, ⟨h1, h2, rfl⟩, h4⟩
    obtain ⟨p, -, ea⟩ := mkNat_plain hm1.pre.pre.wf hm1.pre.pre.cok h1
    have hmE := MStep.eng (Sx := Sx) (v0 := v0) hm1.dc.pre h4 (.move p.mv)
    have hm2 := hm1.dc.trans hmE (Nat.le_refl _)
    have F' : Fact fs2 (.app (.const K []) [V1, V2]) (absV fs2 v) := by rw [ea]; exact F.later (.of_le p.le) hm1.pre.pre.wf
    rw [hri1, hri2]
    refine wp_pure (wp_seqS (wp_call ((again_wp (Sx := Sx) (v0 := v0) (s := s3.dec) H hm2.dc.pre hi1 (hmE.pm _ _ hσ1)).imp ?_ fun _ _ _ x => wp_throw x)))
    rintro - s4 ⟨⟨ty4, hm4⟩, -, -⟩
    have hm14 := hm2.dc.trans hm4 (Nat.le_refl _)
    refine wp_pure (wp_seqI (fun ys s' => ys = [I2.V v, y, x, yb, ya, xb, xa, fb, fa, cref j, cref i, nw 0, nw c, b] ∧ ∃ ty5, MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty5 b s' I2 fs2) ?_ ?_)
    · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, ty4, hm14⟩
      refine wp_call ((again_wp (Sx := Sx) (v0 := v0) (s := s4.dec) H hm14.dc.pre hi2 (hm4.pm _ _ (hmE.pm _ _ hσ2))).imp ?_ fun _ _ _ x => wp_throw x)
      rintro - s5 ⟨⟨ty5, hm5⟩, -, -⟩
      exact wp_pure ⟨rfl, ty5, hm14.dc.trans hm5 (Nat.le_refl _)⟩
    rintro ys s5 ⟨rfl, ty5, hm5⟩
    refine wp_seqS (wp_call ((litref_wp (Sx := Sx) (v0 := v0) (s := s5.dec) hm5.dc.pre h2 F').imp ?_ fun _ _ _ x => wp_throw x))
    rintro w s6 ⟨ty6, I6, fs6, hm6, hw⟩
    exact wp_pure (wp_pure ⟨ty6, I6, fs6, hm5.dc.trans hm6 (Nat.le_refl _), .inr hw⟩)
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ MOpd V1 r1 fa xa xb x ty1.pool.ms.at_ fs1 ∧ MOpd V2 r2 fb ya yb y ty1.pool.ms.at_ fs1) ?_ ?_
  · -- an operand that is an operation on small numbers
    refine wp_ite (fun q => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩) fun q => wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
    obtain ⟨op', M', A1, A0, i, hfa, ho', hM', hin, hi, hri, hσ, ⟨R1, n1, e1, e2, e3⟩, ⟨R0, n0, e4, e5, e6⟩⟩ := hA.resolve_left fun c => q c.1
    refine wp_seqS ?_
    show wp ((Fd C Nm.prog _ [r1, fa - 1, xa, xb]).call _ _) _ _ _
    rw [Fd_mopnd hctx, hri, hfa, op_pred (LinOp.lt ho')]
    refine wp_callC hc1 (fun _ => opnd_wp (Sx := Sx) (v0 := v0) (s := s1.dec) H hm1.dc.pre (hnl' hm1.later _ (.refl _)) hi hσ hin hM' ho' e3 e6 e1 e2 e4 e5) fun w s2 hc2 hw => wp_pure (wp_pure ?_)
    obtain ⟨ty2, I2, fs2, hm2, hw⟩ := hw
    have hm12 := hm1.trans hm2 (Nat.le_refl _)
    exact ⟨y, w, yb, ya, xb, xa, fb, 0, ty2, I2, fs2, rfl, hc2, hm12, (fun q => ⟨rfl, (hln q).2⟩), .inl ⟨rfl, _, _, hm2.fact hm1.pre.pre.wf (inner_fact hM' ho' (hnl' hm1.later _ (.refl _)) hin e1 e2 e4 e5), rfl, hw⟩, hB.step hm2 hm1.pre.pre.wf⟩
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ MOpd V1 r1 fa xa xb x ty1.pool.ms.at_ fs1 ∧ MOpd V2 r2 fb ya yb y ty1.pool.ms.at_ fs1) ?_ ?_
  · -- an operand that is an operation on small numbers
    refine wp_ite (fun q => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩) fun q => wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
    obtain ⟨op', M', A1, A0, i, hfa, ho', hM', hin, hi, hri, hσ, ⟨R1, n1, e1, e2, e3⟩, ⟨R0, n0, e4, e5, e6⟩⟩ := hB.resolve_left fun c => q c.1
    refine wp_seqS ?_
    show wp ((Fd C Nm.prog _ [r2, fb - 1, ya, yb]).call _ _) _ _ _
    rw [Fd_mopnd hctx, hri, hfa, op_pred (LinOp.lt ho')]
    refine wp_callC hc1 (fun _ => opnd_wp (Sx := Sx) (v0 := v0) (s := s1.dec) H hm1.dc.pre (hnl' hm1.later _ (.refl _)) hi hσ hin hM' ho' e3 e6 e1 e2 e4 e5) fun w s2 hc2 hw => wp_pure (wp_pure ?_)
    obtain ⟨ty2, I2, fs2, hm2, hw⟩ := hw
    have hm12 := hm1.trans hm2 (Nat.le_refl _)
    exact ⟨w, x, yb, ya, xb, xa, 0, fa, ty2, I2, fs2, rfl, hc2, hm12, (fun q => ⟨(hln q).1, rfl⟩), hA.step hm2 hm1.pre.pre.wf, .inl ⟨rfl, _, _, hm2.fact hm1.pre.pre.wf (inner_fact hM' ho' (hnl' hm1.later _ (.refl _)) hin e1 e2 e4 e5), rfl, hw⟩⟩
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ (∃ R n, Fact fs1 V1 R ∧ R.rawNat? = some n ∧ OpW C s1.mem fs1.atoms op x n ∧ (NumL fs1.atoms x n ∨ (LinOp op ∧ x = 1099511627776 ||| nw 0 ∧ RawAt C s1.mem 0 n))) ∧ MOpd V2 r2 fb ya yb y ty1.pool.ms.at_ fs1) ?_ ?_
  · -- the first operand, in the scratch slot 0
    refine wp_ite (fun q => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA.elim (fun ⟨_, R, n, a, b, c⟩ => ⟨R, n, a, b, .inl c, .inl c⟩) fun c => absurd q (OpdC.ne c), hB⟩) fun q => ?_
    obtain ⟨op', M', A1, A0, i, hfa, ho', hM', hin, hi, hri, hσ, ⟨R1, n1, e1, e2, e3⟩, ⟨R0, n0, e4, e5, e6⟩⟩ := hA.resolve_left fun c => q c.1
    have hef : fa - 1 = nw op' := by rw [hfa, op_pred (LinOp.lt ho')]
    show wp ((Fd C Nm.prog _ [r1, fa - 1, xa, xb, 0]).call _ _) _ _ _
    rw [Fd_mopndw hctx, hri, hef]
    refine wp_callC hc1 (fun _ => opndw_wp (Sx := Sx) (v0 := v0) (s := s1.dec) H hm1.dc.pre hi hσ ho' (j := 0) (by decide) e3 e6) fun w s2 hc2 hw => wp_pure ?_
    obtain ⟨⟨ty2, hm2⟩, hw, -⟩ := hw
    have hm12 := hm1.trans hm2 (Nat.le_refl _)
    have hlo : LinOp op := Classical.byContradiction fun c => q (hln c).1
    exact ⟨y, w, yb, ya, xb, xa, fb, fa, ty2, I1, fs1, rfl, hc2, hm12, hln, ⟨_, _, inner_fact hM' ho' (hnl' hm1.later _ (.refl _)) hin e1 e2 e4 e5, rfl, hw.elim (fun c => .inl (by rw [c.2]; exact num32 hm1.pre.pre c.1)) fun c => .inr ⟨hlo, 0, by decide, c.1, c.2⟩, hw.elim (fun c => .inl (by rw [c.2]; exact num32 hm1.pre.pre c.1)) fun c => .inr ⟨hlo, c.1, c.2⟩⟩, hB.step hm2 hm1.pre.pre.wf⟩
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  refine wp_seqI (fun ys s1 => ∃ (y x yb ya xb xa fb fa : W) (ty1 : Gh) (I1 : IdMap) (fs1 : State), ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s1.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 ∧ (¬ LinOp op → fa = 0 ∧ fb = 0) ∧ (∃ R n, Fact fs1 V1 R ∧ R.rawNat? = some n ∧ OpW C s1.mem fs1.atoms op x n ∧ (NumL fs1.atoms x n ∨ (LinOp op ∧ x = 1099511627776 ||| nw 0 ∧ RawAt C s1.mem 0 n))) ∧ (∃ R n, Fact fs1 V2 R ∧ R.rawNat? = some n ∧ OpW C s1.mem fs1.atoms op y n)) ?_ ?_
  · -- the second operand, in the scratch slot 1
    refine wp_ite (fun q => wp_pure ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB.elim (fun ⟨_, R, n, a, b, c⟩ => ⟨R, n, a, b, .inl c⟩) fun c => absurd q (OpdC.ne c)⟩) fun q => ?_
    obtain ⟨op', M', A1, A0, i, hfa, ho', hM', hin, hi, hri, hσ, ⟨R1, n1, e1, e2, e3⟩, ⟨R0, n0, e4, e5, e6⟩⟩ := hB.resolve_left fun c => q c.1
    have hef : fb - 1 = nw op' := by rw [hfa, op_pred (LinOp.lt ho')]
    show wp ((Fd C Nm.prog _ [r2, fb - 1, ya, yb, 1]).call _ _) _ _ _
    rw [Fd_mopndw hctx, hri, hef]
    refine wp_callC hc1 (fun _ => opndw_wp (Sx := Sx) (v0 := v0) (s := s1.dec) H hm1.dc.pre hi hσ ho' (j := 1) (by decide) e3 e6) fun w s2 hc2 hw => wp_pure ?_
    obtain ⟨⟨ty2, hm2⟩, hw, hk⟩ := hw
    have hm12 := hm1.trans hm2 (Nat.le_refl _)
    have hlo : LinOp op := Classical.byContradiction fun c => q (hln c).2
    obtain ⟨R, n, k1, k2, -, k3⟩ := hA
    have k3' : NumL fs1.atoms x n ∨ (LinOp op ∧ x = 1099511627776 ||| nw 0 ∧ RawAt C s2.mem 0 n) := k3.imp_right fun c => ⟨c.1, c.2.1, hk 0 n (by decide) (by decide) c.2.2⟩
    exact ⟨w, x, yb, ya, xb, xa, fb, fa, ty2, I1, fs1, rfl, hc2, hm12, hln, ⟨R, n, k1, k2, k3'.imp_right fun c => ⟨c.1, 0, by decide, c.2.1, c.2.2⟩, k3'⟩, ⟨_, _, inner_fact hM' ho' (hnl' hm1.later _ (.refl _)) hin e1 e2 e4 e5, rfl, hw.elim (fun c => .inl (by rw [c.2]; exact num32 hm1.pre.pre c.1)) fun c => .inr ⟨hlo, 1, by decide, c.1, c.2⟩⟩⟩
  rintro ys s1 ⟨y, x, yb, ya, xb, xa, fb, fa, ty1, I1, fs1, rfl, hc1, hm1, hln, hA, hB⟩
  obtain ⟨R1, n1, a1, a2, a3, -⟩ := hA
  obtain ⟨R2, n2, c1, c2, c3⟩ := hB
  have hn1 := hnl' hm1.later _ (.refl _)
  -- a small result
  have fast : ∀ (n : Nat) (s2 : St σ) (ty2 : Gh), MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty1 s1.mem s1.ffi I1 fs1 ty2 b s2 I1 fs1 → n < 2 ^ 31 → ¬ (op = 4 ∨ op = 5) → binF op n1 n2 = n →
      MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (fun w σm I' fs' => w = 0 ∨ ∃ R, RefM σm I' fs' w R ∧ Fact fs' (.app (.const K []) [V1, V2]) R) (nw n ||| 2147483648) s2 := fun n s2 ty2 hm2 hn h45 e =>
    ⟨ty2, I1, fs1, hm1.trans hm2 (Nat.le_refl _), .inr ⟨_, lit_ref hn, op_fact hK hn1 a1 a2 c1 c2 fun _ _ => by rw [lin_op hK h45, e]; rfl⟩⟩
  refine wp_seqI (fun ys s' => ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s' = s1) ?_ ?_
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    have q : x.toNat < 2 ^ 30 ∧ y.toNat < 2 ^ 30 := by
      rw [BitVec.lt_def, BitVec.toNat_or, show (1073741824 : W).toNat = 2 ^ 30 from rfl] at q
      exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or q, Nat.lt_of_le_of_lt Nat.right_le_or q⟩
    have sm : ∀ {z : W} {n : Nat}, OpW C s1.mem fs1.atoms op z n → z.toNat < 2 ^ 30 → n < 2 ^ 30 ∧ z = nw n := fun {z n} hz hl => by
      rcases hz with hz | ⟨-, j, -, rfl, -⟩
      · have e := NumL.small hm1.pre.pre hz (by omega)
        exact ⟨by omega, BitVec.eq_of_toNat_eq (by rw [e, nw_toNat (by omega)])⟩
      · rw [BitVec.toNat_or, show (1099511627776 : W).toNat = 1099511627776 from rfl] at hl
        have := Nat.left_le_or (n := 1099511627776) (m := (nw j).toNat); omega
    obtain ⟨hx, ex⟩ := sm a3 q.1
    obtain ⟨hy, ey⟩ := sm c3 q.2
    have same : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty1 s1.mem s1.ffi I1 fs1 _ b s1 I1 fs1 := hm1.pre.same (Sx := Sx) (v0 := v0) b rfl rfl
    have tx : x.toNat = n1 := by rw [ex, nw_toNat (by omega)]
    have ty' : y.toNat = n2 := by rw [ey, nw_toNat (by omega)]
    have mk : ∀ {z : W} {n : Nat}, z.toNat = n → z = nw n := fun {z n} e => BitVec.eq_of_toNat_eq (by have := z.isLt; rw [e, nw, BitVec.toNat_ofNat]; omega)
    refine wp_ite (fun q0 => wp_pure ?_) fun _ => wp_ite (fun q1 => ?_) fun _ => ?_
    · obtain rfl : op = 0 := (e45 (k := 0) (by decide)).mp q0
      have := fast _ s1 _ same (show n1 + n2 < 2 ^ 31 by omega) (by decide) rfl
      rw [← mk (z := x + y) (n := n1 + n2) (by rw [BitVec.toNat_add]; omega)] at this
      exact this
    · obtain rfl : op = 1 := (e45 (k := 1) (by decide)).mp q1
      refine wp_ite (fun q2 => wp_pure ?_) fun q2 => wp_pure ?_
      · have q2 : x.toNat ≤ y.toNat := q2
        exact fast 0 s1 _ same (by decide) (by decide) (show n1 - n2 = 0 by omega)
      · have q2 : ¬ x.toNat ≤ y.toNat := q2
        have := fast _ s1 _ same (show n1 - n2 < 2 ^ 31 by omega) (by decide) rfl
        rw [← mk (z := x - y) (n := n1 - n2) (by rw [BitVec.toNat_sub]; omega)] at this
        exact this
    refine wp_seqI (fun ys s' => ys = [y, x, yb, ya, xb, xa, fb, fa, r2, r1, nw op, nw c, b] ∧ s' = s1) ?_ ?_
    · refine wp_ite (fun q2 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
      obtain rfl : op = 2 := (e45 (k := 2) (by decide)).mp q2
      have hmul : (x * y).toNat = n1 * n2 := by
        rw [BitVec.toNat_mul, tx, ty', Nat.mod_eq_of_lt]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hx hy) (by decide)
      refine wp_ite (fun q3 => wp_pure ?_) fun _ => wp_pure ⟨rfl, rfl⟩
      have q3 : (x * y).toNat < 2 ^ 31 := q3
      have := fast _ s1 _ same (show n1 * n2 < 2 ^ 31 by omega) (by decide) rfl
      rw [← mk hmul] at this
      exact this
    rintro ys s' ⟨rfl, rfl⟩
    refine wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun qy => ?_
    have q : ¬ ((if nw op = nw 6 then (1 : W) else 0) ||| if nw op = nw 7 then (1 : W) else 0) = 0 := q
    have h67 : op = 6 ∨ op = 7 := Classical.byContradiction fun c => q (by
      rw [ite_eq_right fun e => c (.inl ((e45 (k := 6) (by decide)).mp e)), ite_eq_right fun e => c (.inr ((e45 (k := 7) (by decide)).mp e))]; rfl)
    have hy0 : 0 < n2 := Nat.pos_of_ne_zero fun e => qy (by rw [ey, e]; rfl)
    rw [ex, ey]
    refine wp_call ((nat_divmod_wp (s := s'.dec) hD.reg (x := n1) (y := n2) (by omega) hy0 (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s2 ⟨rfl, d1, d2, d3, d4⟩
    obtain ⟨ty2, e2⟩ := Lit.EPre.scratch H.env hm1.dc.pre.pre (s' := s2) (by rw [d1]; exact .refl _) fun q hq => d4 q fun e => hq (.inr (.inl (by rw [e]; decide)))
    have hm2 : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b _ s'.mem s'.ffi I1 fs1 ty2 b s2 I1 fs1 := MStep.eng (Sx := Sx) (v0 := v0) hm1.pre e2 .refl
    have hdiv : n1 / n2 < 2 ^ 31 := by have := Nat.div_le_self n1 n2; omega
    have hmod : n1 % n2 < 2 ^ 31 := by have := Nat.mod_le n1 n2; omega
    refine wp_popS (wp_seqS (wp_ite (fun q7 => ?_) fun q7 => wp_pure (wp_pure ?_)))
    · obtain rfl : op = 7 := (e45 (k := 7) (by decide)).mp q7
      refine wp_ev (a := nw (n1 % n2)) (by show ld64 C s2.mem 149253259296 = _; rw [ld64, ite_eq_left d3, d2]) (wp_pure (wp_pure ?_))
      exact fast _ s2 _ hm2 hmod (by decide) rfl
    · obtain rfl : op = 6 := h67.resolve_right fun e => q7 (by rw [e]; rfl)
      exact fast _ s2 _ hm2 hdiv (by decide) rfl
  rintro ys s' ⟨rfl, rfl⟩
  show wp ((Fd C Nm.prog _ [nw op, x, y]).call _ _) _ _ _
  rw [Fd_nat_op hctx]
  refine wp_call ((nat_op_wpW H.env H.cfg H.dB H.dS (s := s'.dec) hm1.pre.pre.dec hK a3 c3 (fun q => (bools_le hm1.le (hb2 q)))).imp ?_ fun _ _ _ x => wp_throw x)
  rintro z s2 ⟨v, fs2, I2, ty2, ⟨h1, h2, rfl⟩, h4⟩
  obtain ⟨p, q⟩ := res_plain hm1.pre.pre.wf hm1.pre.pre.cok h1
  have hm2 := hm1.dc.trans (MStep.eng (Sx := Sx) (v0 := v0) hm1.dc.pre h4 (.move p.mv)) (Nat.le_refl _)
  have hl : Later fs1 fs2 := .of_le p.le
  have F : Fact fs2 (.app (.const K []) [V1, V2]) (absV fs2 v) := op_fact hK (hl.nat hn1) (a1.later hl hm1.pre.pre.wf) a2 (c1.later hl hm1.pre.pre.wf) c2 q
  refine wp_popS (wp_seqS (wp_call ((litref_wp (Sx := Sx) (v0 := v0) hm2.dc.pre h2 F).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro w s3 ⟨ty3, I3, fs3, hm3, hw⟩
  exact wp_pure (wp_pure ⟨ty3, I3, fs3, hm2.dc.trans hm3 (Nat.le_refl _), .inr hw⟩)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.nat_wp
