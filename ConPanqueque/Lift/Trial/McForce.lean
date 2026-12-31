import ConPanqueque.Lift.Trial.McRb
import ConPanqueque.Lift.Trial.McWn

/-!
# Trial: a reference is evaluated

**`force_succ`**: `m_force`, from the functions that it calls below its clock.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (ld32_congr lo32_small slot4 slot4_shift slot4_succ ne_of_toNat slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF absNRow CtOK Atoms AtomOps LvlCmp Inv RCov CovF Met frMake trimGoI rowD)
open NM (MRed Eqv Eqvs EqvD Reach clo uses CloW instFor nmask)

variable {σ : Type}

theorem Fd_mwhnf {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [119, 104, 110, 102]) [a] = Nm.l_whnf C a := by unfold Fd; rw [Nm.F_whnf h]; rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty ty1 : Gh} {b b1 b' kb : W} {s s1 s' : St σ} {I I1 : IdMap} {fs fs1 : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

theorem RedR.fact {V V' : NM.Val} {x : W} {σm : MSt} (h : RedR V' x σm I fs) (e : Fact fs V V') : RedR V x σm I fs := by
  obtain ⟨R, h1, h2⟩ := h; exact ⟨R, h1, fun env q => (e env q).trans (h2 env q)⟩

/-- **`whnf` on a value of the machine**: a step. -/
theorem whnf_step (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) (hW : WfAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) {v : Nat} (hv : VOK fs v) (hr : Rea v0 fs (absV fs v)) :
    wp (Nm.l_whnf C (I.V v)) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b fun x _ I' fs' => ∃ r, VOK fs' r ∧ x = I'.V r ∧ Fact fs' (absV fs v) (absV fs' r)) X s := by
  refine (hW ty b s I fs v h.clk h.pre.pre hv).imp ?_ fun _ _ _ x => x
  rintro x s1 ⟨r, fs1, I1, ty1, ⟨⟨e1, -⟩, e2, e3⟩, e4⟩
  have hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 := .eng h.pre e4 (.red (hr.met ⟨hv, rfl⟩) e1)
  refine ⟨ty1, I1, fs1, hm, r, e2, e3, ?_⟩
  rcases wn_row e1 with q | q
  · subst q; rw [hm.later.absV h.pre.pre.wf hv.2]; exact .refl _ _
  · exact fun env _ => .hyp ⟨v, r, hm.vok hv, e2, q, hm.later.absV h.pre.pre.wf hv.2, rfl⟩

/-- **The end of `m_force` on a value**: a small number becomes a literal reference. -/
theorem num_tail (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {r : Nat} (hr : VOK fs r) {V : NM.Val} (hf : Fact fs V (absV fs r)) {vs : List W} (hvs : vs.getD 1 0 = I.V r) {Q : SR → St σ → Prop}
    (hQ : ∀ w s', MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RedR V) w s' → Q (.retv w) s') :
    wp ((PM.ev (fun s => ld8 C s.mem (vs.getD 1 0 <<< (5 : Nat) + 20)) fun v => (if v = 2 then PM.ev (fun s => ld32 C s.mem (vs.getD 1 0 <<< (5 : Nat))) fun y =>
        if y < 2147483648 then PM.ev (fun s => ld32 C s.mem (vs.getD 1 0 <<< (5 : Nat))) fun y => PM.pure (SR.retv (y ||| 2147483648)) else PM.pure (SR.norm vs)
      else PM.pure (SR.norm vs)).seqS fun x => PM.pure (SR.retv (x.getD 1 0)))) Q X s := by
  have hrow : fs.vals[r]? = some (fs.vals[r]'hr.2) := Array.getElem?_eq_getElem hr.2
  generalize fs.vals[r]'hr.2 = rr at hrow
  obtain ⟨g1, g2⟩ := h.pre.vtag hr.1 hrow
  have dflt : wp (PM.pure (SR.retv (vs.getD 1 0)) : PM σ SR) Q X s := by
    rw [hvs]; exact wp_pure (hQ _ _ ⟨ty, I, fs, h.refl b, _, .val hr rfl, hf⟩)
  refine wp_ev (a := tagW rr) (by rw [hvs]; exact g1) (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure dflt))
  obtain ⟨x, rfl⟩ := Lit.tagW_num (k := 2) g2 (.inl rfl) q
  have hx : x < 2 ^ 32 := g2.2.2
  obtain ⟨r1, -, -⟩ := h.pre.vrow hr.1 hrow rfl
  refine wp_ev (a := nw x) (by rw [hvs]; exact r1) (wp_ite (fun q => ?_) fun _ => wp_pure dflt)
  rw [BitVec.lt_def, nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 from rfl] at q
  refine wp_ev (a := nw x) (by rw [hvs]; exact r1) (wp_pure (hQ _ _ ?_))
  have e : (nw x ||| 2147483648).toNat = x + 2 ^ 31 := by
    rw [BitVec.toNat_or, nw_toNat (by omega), show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt q]; omega
  refine ⟨ty, I, fs, h.refl b, _, .lit (by omega) (by omega), ?_⟩
  rw [e, Nat.add_sub_cancel, ← lit_val h.pre hx hrow]; exact hf

theorem force_succ (H : McE C X hctx hD hX slot S Lp Rl T nn) (hW : WfAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) :
    ForceAt (lvlSvc hctx hD hX slot S) T Sx nn (N + 1) := by
  intro v0 ty b s I fs r V h hr hrea
  have hN : s.clock ≤ N := Nat.lt_succ_iff.mp h.clk
  have hwf := h.wf
  unfold Nm.l_m_force
  show wp (Nm.s_m_force C _).1 _ _ _
  dsimp only [Nm.s_m_force]
  have hsh : ∀ x : W, (x >>> (31 : Nat) = 0 ↔ x.toNat < 2 ^ 31) := fun x => by
    have q : (x >>> (31 : Nat)).toNat = x.toNat / 2 ^ 31 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    constructor
    · intro e; rw [e, show (0 : W).toNat = 0 from rfl] at q; omega
    · intro e; exact BitVec.eq_of_toNat_eq (by rw [q, show (0 : W).toNat = 0 from rfl]; omega)
  have hr0 := hr
  cases hr with
  | lit h1 h2 => exact wp_ite (fun q => absurd ((hsh _).mp q) (by omega)) fun _ => wp_pure ⟨ty, I, fs, h.pre.refl b, _, .lit h1 h2, .refl _ _⟩
  | @val v hv hx =>
    subst hx
    have h28 := h.pre.pre.v28 hv
    refine wp_ite (fun _ => ?_) fun q => absurd ((hsh _).mpr (by omega)) q
    refine wp_retS (wp_seqS (wp_ite (fun _ => ?_) fun q => absurd (show (I.V v).toNat < (268435456 : W).toNat from h28.2) q))
    have hrow : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
    have hD := NM.L2.rowD_of hrow
    generalize fs.vals[v]'hv.2 = rr at hrow hD
    obtain ⟨g1, g2⟩ := h.pre.pre.vtag hv.1 hrow
    refine wp_ev (a := tagW rr) (by exact g1) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure (num_tail (Sx := Sx) (v0 := v0) h.pre hv (.refl _ _) rfl fun _ _ q => q)) fun q => ?_)))
    have hk : NM.L2.whnfK rr.kind = false := by
      clear hD hrow g1
      cases rr with
      | app => rfl
      | proj => rfl
      | thunk => rfl
      | const => rfl
      | lit k x =>
        have h1 := g2.2.1
        have e : tagW (.lit k x) = nw k := rfl
        rw [e] at q
        refine absurd ?_ q
        rw [ite_eq_right (by rw [BitVec.le_def, nw_toNat (by omega), show (11 : W).toNat = 11 from rfl]; omega), ite_eq_right (fun c => by
          have := congrArg BitVec.toNat c; rw [nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at this; omega)]; rfl
      | none => exact g2.elim
      | _ => first | exact (q (by decide : ((if (11 : W) ≤ 1 then 1 else 0 : W) ||| if (1 : W) = 6 then 1 else 0) = 0)).elim | exact (q (by decide : ((if (11 : W) ≤ 7 then 1 else 0 : W) ||| if (7 : W) = 6 then 1 else 0) = 0)).elim | exact (q (by decide : ((if (11 : W) ≤ 8 then 1 else 0 : W) ||| if (8 : W) = 6 then 1 else 0) = 0)).elim | exact (q (by decide : ((if (11 : W) ≤ 9 then 1 else 0 : W) ||| if (9 : W) = 6 then 1 else 0) = 0)).elim
    have hwed : WedV fs v := ⟨hv, by rw [hD]; exact hk⟩
    obtain ⟨o, o1, o2, o3, -⟩ := h.pre.pre.cellW H.env hwed
    refine wp_ev (a := o) (by exact o1) (wp_ite (fun q0 => ?_) fun q0 => ?_)
    · -- no result yet
      refine wp_call ((m_fits_wp (s := s.dec) H.ct.rd.kind h.pre.pre.dec hv).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s1 ⟨rfl, hfit⟩
      refine wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun q1 => wp_seqS ?_))
      · show wp ((Fd C Nm.prog _ [I.V v]).call _ _) _ _ _
        rw [Fd_mwhnf hctx]
        refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hN) (fun hc => whnf_step (Sx := Sx) (v0 := v0) ((h.dec (N' := N + 1) (Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) hN))).dec hc) hW hv hrea) fun w s2 _ hw => ?_
        obtain ⟨ty2, I2, fs2, hm, r, r1, rfl, r2⟩ := hw
        exact wp_pure (num_tail (Sx := Sx) (v0 := v0) hm.pre r1 r2 rfl fun _ _ q => MRes.after hm (Nat.le_refl _) q)
      · rw [Fd_mwref hctx]
        exact wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) hN) (fun hc => M.wref v0 ty b _ I fs v ((h.dec (N' := N + 1) (Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) hN))).dec hc) hwed (hfit q1) hrea) fun w s2 _ hw => wp_pure (wp_pure hw)
    · -- the table's result
      cases hq : NM.assoc v fs.c.t.w with
      | none => rw [hq] at o2; exact absurd o2 q0
      | some r =>
        rw [hq] at o2
        have ho : o = I.V r := o2
        subst ho
        have hrv : VOK fs r := (h.pre.pre.cols.rw _ (assoc_in hq)).2
        exact wp_pure (num_tail (Sx := Sx) (v0 := v0) h.pre hrv (fun env _ => .hyp ⟨v, r, hv, hrv, hq, rfl, rfl⟩) rfl fun _ _ q => q)
  | @cell i _ z hi hx hσ =>
    subst hx
    have ci := cref_toNat (i := i) (by omega)
    obtain ⟨σm, mp, ep, sh, hle, hW1, hmp⟩ := h.pre.open H.ma
    have hσ1 := hle _ _ hσ
    obtain ⟨hob, -, r2, r3⟩ := hW1.at hσ1
    have r2 : 0 < z := r2
    have r3 : i + z ≤ mp := r3
    have hhi := hW1.hi
    have h0 : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b s.dec I fs := h.pre.pin H.env H.ma hle hW1 hmp rfl rfl
    refine wp_ite (fun _ => ?_) fun q => absurd ((hsh _).mpr (by omega)) q
    refine wp_retS (wp_seqS (wp_ite (fun q => absurd (show (cref i).toNat < (268435456 : W).toNat from q) (by rw [ci, show (268435456 : W).toNat = 268435456 from rfl]; omega)) fun _ => wp_pure ?_))
    dsimp only [seqQ, List.getD, List.getElem?_cons_zero, Option.getD]
    rw [madr hi, MA4 hi, MA8 hi, MA12 hi]
    have self : MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RedR V) (cref i) s := ⟨ty, I, fs, h.pre.refl b, V, hr0, .refl _ _⟩
    rcases hob with ⟨rfl, k, x, y, r0, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ | ⟨c, ls, r0, as, Ds, a0, -⟩
    rotate_left
    · exact wp_ev (by exact a0) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure self)
    refine wp_ev (by exact a0) ?_
    rcases a8 with ⟨hk, R, hR, hF⟩ | ⟨rfl, hr5⟩ | ⟨hk, -⟩
    · -- evaluated
      exact wp_ite (fun _ => wp_ev (by exact a3) (wp_pure ⟨_, I, fs, (h.pre.pin H.env H.ma hle hW1 hmp rfl rfl), R, hR, hF⟩)) fun q => absurd (kind_and.1 hk).1 q
    · -- it stands for another reference
      refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_ite (fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q) fun q => absurd rfl q
      refine wp_ev (by exact a3) (wp_popS ?_)
      rw [Fd_mforce hctx]
      exact wp_callC hN (fun hc => M.force v0 _ b s.dec I fs r0 V ⟨hc, h0.pre, h.v0⟩ hr5 hrea) fun w s1 _ hw => wp_pure (MRes.after h0 (Nat.le_refl _) hw)
    · refine wp_ite (fun q => absurd q (kind_and.2 hk).1) fun _ => ?_
      by_cases k1 : k = 1
      · subst k1; exact wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure self
      refine wp_ite (fun _ => wp_ite (fun q => absurd q (kind_and.2 hk).2.1) fun _ => ?_) fun q => absurd (or_ne k1 (kind_and.2 hk).2.2) q
      -- the machine runs
      refine wp_ev (by exact a1) (wp_ev (by exact a2) (wp_popS ?_))
      rw [Fd_mrun hctx]
      have hcl : CloR (ty.mpin ⟨σm, true⟩).pool.ms.at_ I fs x y V := ⟨n, ii, l, a4, a5, a6, a7⟩
      have hap : FEqv fs V (.app V []) := fun _ _ => NM.eqv_nil_app V
      refine wp_callC hN (fun hc => M.run v0 _ b b s.dec I fs 0 0 x y [] V [] ⟨hc, h0.pre, h.v0⟩ rfl (.node hcl) (.nil h.pre.pre.top.lo) rfl h.pre.pre.top ⟨rfl, fun _ _ _ q => by simp at q⟩ (hrea.feqv hap))
        fun w s1 _ hw => ?_
      obtain ⟨ty1, I1, fs1, hm, R, hR, hF⟩ := hw
      have hF1 : Fact fs1 V R := fun env q => ((hm.feqv hap).fact env q).trans (hF env q)
      obtain ⟨σ2, mp2, ep2, sh2, hle2, hW2, hmp2⟩ := hm.pre.open H.ma
      have hσ2 := hle2 _ _ (hm.pm _ _ hσ1)
      obtain ⟨hob2, -, -, r32⟩ := hW2.at hσ2
      have r32 : i + 2 ≤ mp2 := r32
      have hhi2 := hW2.hi
      obtain ⟨k2, b0⟩ : ∃ k2, ld32 C s1.mem (MA i 0) = some k2 := by
        rcases hob2 with ⟨-, h⟩ | h
        · obtain ⟨k1, x, y, r1, n, ii, l, a0, -⟩ := h; exact ⟨_, a0⟩
        · obtain ⟨c, ls, r1, as, Ds, a0, -⟩ := h; exact ⟨_, a0⟩
      have hk3 : lo32 (3 ||| k2) = 3 ||| k2 := by
        have := ld32_lt (MA_al (by omega)) b0
        refine lo32_small ?_
        rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (by decide) this
      have hR2 : RefM σ2 I1 fs1 w R := hR.mono hle2 (fun _ _ => rfl) (.refl _) hm.pre.pre.wf
      obtain ⟨m1, g1, g2, g3, g4⟩ := st32_obj (C := C) H.dom (m := s1.mem) (i := i) (k := 0) (z := 2) hi (by omega) (by omega) (3 ||| k2)
      obtain ⟨m2, j1, j2, j3, j4⟩ := st32_obj (C := C) H.dom (m := m1) (i := i) (k := 3) (z := 2) hi (by omega) (by omega) w
      rw [hk3] at g2
      rw [lo32_small (hm.pre.pre.ref32 hR).1] at j2
      refine wp_ev (by exact b0) (wp_upd (by exact g1) (wp_upd (by exact j1) (wp_pure ?_)))
      have hp := hm.pre.poke (Sx := Sx) (v0 := v0) (s' := { s1 with mem := m2 }) H.env H.ma hle2 hW2 hmp2 hσ2 rfl (fun q hq => (j4 q hq).trans (g4 q hq))
        (hob2.evald b0 ((j3 0 (by decide) (by decide)).trans g2) ((j3 1 (by decide) (by decide)).trans (g3 1 (by decide) (by decide)))
          ((j3 2 (by decide) (by decide)).trans (g3 2 (by decide) (by decide))) j2 hR2 hF1)
      exact ⟨_, I1, fs1, (h0.trans hm (Nat.le_refl _)).trans hp (Nat.le_refl _), R, hR2, hF1⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.force_succ
