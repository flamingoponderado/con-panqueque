import ConPanqueque.Lift.Checker.ShLv

/-!
# a term with its levels and its loose variables filled

**`sc_ipl_wp`** small terms; **`sc_igl_wp`** any term; **`sc_instl_wp`** the whole.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- The levels first, then the loose variables. -/
def inl (I : NM.Inst) (v : Nat → Expr) (n : Nat) (e : Expr) (k : Nat) : Expr := ins v n (lf I e) k

theorem inl_hom (I : NM.Inst) (v : Nat → Expr) (n : Nat) : Hom (inl I v n) := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem bd_lf {I : NM.Inst} {e : Expr} {k : Nat} : (lf I e).looseBVarsBounded k = e.looseBVarsBounded k := Expr.looseBVarsBounded_instantiateLevelParams ..

theorem inl_out {I : NM.Inst} {v : Nat → Expr} {n k : Nat} {e : Expr} (h : e.looseBVarsBounded k = true) : inl I v n e k = lf I e := ins_self (by rw [bd_lf]; exact h)
theorem inl_none {I : NM.Inst} {v : Nat → Expr} {n k : Nat} {e : Expr} (h : e.hasLevelParam = false) : inl I v n e k = ins v n e k := by unfold inl; rw [lf_none h]

theorem nlp_dn : Dn fun e _ => e.hasLevelParam = false := by constructor <;> intros <;> simp_all [Expr.hasLevelParam]

/-- The instance `I` with the number `i` is known. -/
def Lvi (R : (W → W) → Gs → Prop) (i : Nat) (I : NM.Inst) : Prop := ∀ m g, R m g → i < g.A.nin ∧ g.A.inst i = I

section
variable {σ : Type}

noncomputable def iplI (C : Ctx) (q K lv : W) (x : List W) (v h : W) : PM σ SR :=
  if h &&& 255 = 1 then PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (q - v <<< (2 : Nat))) fun v => PM.pure (SR.norm (v :: x))
  else if h &&& 256 = 0 then PM.popS List.tail ((Nm.l_sc_ip C v q K).call (fun w => PM.pure (SR.norm (h :: w :: x))) PM.throw)
  else PM.popS List.tail ((Nm.l_sc_ipl C v q K lv).call (fun w => PM.pure (SR.norm (h :: w :: x))) PM.throw)

noncomputable def iplO (C : Ctx) (lv : W) (x : List W) (v h : W) : PM σ SR :=
  if h &&& 256 = 0 then PM.pure (SR.norm (v :: x)) else PM.popS List.tail ((Nm.l_sc_lv1 C v lv).call (fun w => PM.pure (SR.norm (h :: w :: x))) PM.throw)

theorem Fd_sc_ipl {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 112, 108]) [a0, a1, a2, a3] = Nm.l_sc_ipl C a0 a1 a2 a3 := by
  unfold Fd; rw [Nm.F_sc_ipl h]; rfl

theorem sc_ipl_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 : W) : Nm.l_sc_ipl (σ := σ) C a0 a1 a2 a3 = plP C (ptB C (iplI C) (iplO C)) (ipL C) 4 a0 a1 a2 [a3] := by
  have e : ∀ x0 x1 x2 x3, Nm.l_sc_ipl (σ := σ) C x0 x1 x2 x3 = Fd C Nm.prog (nm [115, 99, 95, 105, 112, 108]) [x0, x1, x2, x3] := fun _ _ _ _ => (Fd_sc_ipl h _ _ _ _).symm
  have e1 : ∀ x0 x1 x2, Nm.l_sc_ip (σ := σ) C x0 x1 x2 = Fd C Nm.prog (nm [115, 99, 95, 105, 112]) [x0, x1, x2] := fun _ _ _ => (Fd_sc_ip h _ _ _).symm
  have e2 : ∀ x0 x1, Nm.l_sc_lv1 (σ := σ) C x0 x1 = Fd C Nm.prog (nm [115, 99, 95, 108, 118, 49]) [x0, x1] := fun _ _ => (Fd_sc_lv1 h _ _).symm
  unfold plP ptB iplI iplO
  simp only [e, e1, e2]
  rw [← e]; rfl

noncomputable def iglP (C : Ctx) (a0 a1 : W) : PM σ W :=
  PM.ev (fun s => ld32 C s.mem (a0 <<< (4 : Nat) + 12)) fun v => if v >>> (16 : Nat) ≤ a1 then
      PM.ev (fun s => ld8 C s.mem (a0 <<< (4 : Nat) + 13)) fun v => if v &&& 1 = 0 then PM.pure a0 else
        PM.ev (fun s => ld64 C s.mem 68720001168) fun v => ((Nm.l_sc_lv1 C a0 v).call (fun w => PM.pure (SR.retv w)) PM.throw).retS
    else PM.ev (fun s => ld8 C s.mem (a0 <<< (4 : Nat) + 13)) fun v => if v &&& 1 = 0 then ((Nm.l_sc_ig C a0 a1).call (fun w => PM.pure (SR.retv w)) PM.throw).retS else
      PM.ev (fun s => ld8 C s.mem (a0 <<< (4 : Nat) + 12)) fun v => PM.ev (fun s => ld64 C s.mem 68720001024) fun g => PM.ev (fun s => ld64 C s.mem (mslot (mkey a0 a1))) fun v1 =>
        ((gmP C (mkey a0 a1) g v1 [v, a0, a1]).seqS fun x => if 65520 ≤ x.getD 5 0 then PM.throw (nm [69, 114, 114]) 22 else
          PM.popS List.tail ((mcB C (Nm.l_sc_igl C) (g1P C) (g4P C) (g5P C) x).seqS (mputP C))).retS

theorem Fd_sc_igl {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 103, 108]) [a0, a1] = Nm.l_sc_igl C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_igl h]; rfl

theorem sc_igl_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Nm.l_sc_igl (σ := σ) C a0 a1 = iglP C a0 a1 := by
  have e1 : Nm.l_sc_igl (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103, 108]) [x0, x1] := by funext x0 x1; exact (Fd_sc_igl h _ _).symm
  have e2 : Nm.l_sc_ig (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ig h _ _).symm
  have e3 : Nm.l_sc_lv1 (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 108, 118, 49]) [x0, x1] := by funext x0 x1; exact (Fd_sc_lv1 h _ _).symm
  unfold iglP mcB g1P g4P g5P
  conv => rhs; rw [e1, e2, e3]
  rfl

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

theorem sc_ipl_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {q0 n i : Nat} {I : NM.Inst} {v : Nat → Expr} (hV : ∀ m g, R m g → Arr m g.D q0 n v) (hI : Lvi R i I) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → e < N1 → k < 65520 → k + 1 ≤ NM.rng E → E.looseBVarsBounded (k + n) = true →
      wp (Nm.l_sc_ipl p.C (nw e) (qq q0 k) (kk k) (nw i)) (Ans p R φ N g (inl I v n E k)) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g k e E hA he e1 hk hr hb
    rw [sc_ipl_eq hctx]
    refine plP_wp (q := qq q0) (lv := nw i) hY hS hR.clo hφ (inl_hom I v n) (bd_dn n) (fun k => ?_) (ptB_ok hY.dm ?_ ?_) ⟨?_, ?_⟩ rfl hA he hk hr hb e1
    · unfold qq; rw [show (4 : W) = nw 4 from rfl, nw_add]; congr 1
    · intro s g k e E h x hA hk he hb e1 hw hr
      unfold iplI
      refine wp_ite (fun c => ?_) fun c => wp_ite (fun c1 => wp_popS ?_) fun _ => wp_popS ?_
      · obtain ⟨i, rfl⟩ := hw.t.1 c
        simp only [NM.rng] at hr; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
        obtain ⟨-, h1, h2⟩ := hA.inv.rdBvar hY.dm he
        obtain ⟨y, h3, h4⟩ := (hV _ _ hA.r).get hY.dm (k := k) (by omega) hb (by omega) h1
        refine wp_ev h2 (wp_ev h3 (wp_pure ⟨_, rfl, g, y, rfl, ?_, hA, Up.refl _⟩))
        show g.D y = some (ins v n (.bvar i) k); rw [ins_bvar (by omega) hb]; exact h4
      · refine wp_callN (Q' := Ans p R φ N g (inl I v n E k)) hA.clk (fun _ => ?_) fun w s' _ h => wp_pure ⟨w, rfl, h⟩
        rw [inl_none (hw.l e1 c1)]
        exact sc_ip_wp hctx hY hS hR.clo hφ hV N s.dec g k e E hA.dec he hk hr hb
      · refine wp_callN (Q' := Ans p R φ N g (inl I v n E k)) hA.clk (fun hc => ?_) fun w s' _ h => wp_pure ⟨w, rfl, h⟩
        exact (ih s.dec.clock hc s.dec g k e E ⟨hA.inv, hA.r, hA.ffi, Nat.le_refl _⟩ he e1 hk hr hb).imp (fun w s' h => h.le (Nat.le_of_lt hc)) fun _ _ _ x => x
    · intro s g k e E h x hA hk he hb e1 hw hr
      unfold iplO
      rw [inl_out hr]
      refine wp_ite (fun c => wp_pure ⟨_, rfl, g, e, rfl, by rw [lf_none (hw.l e1 c)]; exact he, hA, Up.refl _⟩) fun _ => wp_popS ?_
      obtain ⟨j1, j2⟩ := hI _ _ hA.r
      refine wp_callN (Q' := Ans p R φ N g (lf I E)) hA.clk (fun _ => ?_) fun w s' _ h => wp_pure ⟨w, rfl, h⟩
      rw [← j2]; exact sc_lv1_wp hctx hY hS hR hφ hA.dec he e1 j1
    · intro s g k e i y tl K hA he hi hk hb
      simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
      obtain ⟨-, h1, h2⟩ := hA.inv.rdBvar hY.dm he
      obtain ⟨y, h3, h4⟩ := (hV _ _ hA.r).get hY.dm (k := k) (by omega) hb (by omega) h1
      refine wp_pos rfl (wp_ev h2 (wp_ev h3 (wp_pure ⟨g, y, rfl, ?_, hA, Up.refl _⟩)))
      show g.D y = some (ins v n (.bvar i) k); rw [ins_bvar (by omega) hb]; exact h4
    · intro s t x K Q ht h
      exact wp_neg ht h

theorem sc_igl_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {q0 n i : Nat} {I : NM.Inst} {v : Nat → Expr} (hV : Put R q0 n v) (hI : Lvi R i I) (hJ : ∀ m g, R m g → m (nw 68720001168) = nw i) {γ : Nat} (hW : Wkg R γ (inl I v n)) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → e < N1 → k ≤ 65520 → E.looseBVarsBounded (k + n) = true →
      wp (Nm.l_sc_igl p.C (nw e) (nw k)) (Ans p R φ N g (inl I v n E k)) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g k e E hA he e1 hk hb
    have hC := hY.dm
    have rl := NM.rng_le E
    obtain ⟨h, w1, w2⟩ := hA.inv.hw hC he
    obtain ⟨fl, f1, f2, f3, -⟩ := hA.inv.rdFl hC he
    have rt : ∀ w s', Ans p R φ N g (inl I v n E k) w s' → wp (PM.pure (SR.retv w)) (retQ (Ans p R φ N g (inl I v n E k))) X s' := fun _ _ h => wp_pure h
    rw [sc_igl_eq hctx]
    unfold iglP
    refine wp_ev w1 (wp_ite (fun c => ?_) fun c => ?_)
    · rw [w2.r, nw_le (by omega) (by omega)] at c
      have ho : inl I v n E k = lf I E := inl_out (bounded_of_rng (by omega) c)
      refine wp_ev f2 (wp_ite (fun c1 => wp_pure ⟨g, e, rfl, by rw [ho, lf_none ((f3 e1).1 ((nw_bit0 f1).1 c1))]; exact he, hA, Up.refl _⟩) fun _ => ?_)
      obtain ⟨j1, j2⟩ := hI _ _ hA.r
      have hv : ld64 p.C s.mem 68720001168 = some (nw i) := by rw [← hJ _ _ hA.r]; exact ld64_nw hC (k := 68720001168) (by decide) (by decide) (by decide)
      refine wp_ev hv (wp_retS (wp_callN hA.clk (fun _ => ?_) fun w s' _ h => rt w s' h))
      rw [ho, ← j2]; exact sc_lv1_wp hctx hY hS hR hφ hA.dec he e1 j1
    · rw [w2.r, nw_le (by omega) (by omega)] at c
      refine wp_ev f2 (wp_ite (fun c1 => ?_) fun c1 => ?_)
      · have hl := (f3 e1).1 ((nw_bit0 f1).1 c1)
        exact wp_retS (wp_callN hA.clk (fun _ => (sc_ig_wpf (P := fun e _ => e.hasLevelParam = false) ⟨inl_hom I v n, nlp_dn, fun _ _ => rfl, fun _ _ h1 h2 => by rw [inl_out h2, lf_none h1]⟩ hctx hY hS hR.clo hφ hV hW N s.dec g k e E hA.dec he hk (by omega) ⟨hb, hl⟩).1) fun w s' _ h => rt w s' h)
      · have hl : E.hasLevelParam ≠ false := fun h => c1 ((nw_bit0 f1).2 ((f3 e1).2 h))
        have hE : cmp E = true := by
          cases E <;> first | rfl | exact absurd rfl hl | exact absurd (by simp [NM.rng]) c
        obtain ⟨t, -, ht, -⟩ := hA.inv.rdTg hC he
        obtain ⟨v1, h1, h2⟩ := gm_wp (X := X) hC hW hA he (k := k) (by omega)
        refine wp_ev ht (wp_ev (hW.ld hC hA).1 (wp_ev h1 (wp_retS (wp_seqS (h2 _ _ _ (fun _ _ h => h) ?_)))))
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        refine wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (hφ.same hA.ffi))) fun c => ?_
        have c : k < 65520 := by have := mt (nw_le (a := 65520) (b := k) (by omega) (by omega)).2 c; omega
        have rc : RaOk p R φ N X (inl I v n) (fun e k => e.looseBVarsBounded (k + n) = true) N1 (Nm.l_sc_igl p.C) := fun s g k e E h1 h2 h3 h4 h5 h6 =>
          (ih s.dec.clock h2 s.dec g k e E ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h6 h3 h5).imp (fun w s' h => h.le (Nat.le_of_lt h2)) fun _ _ _ x => x
        refine wp_popS (wp_seqS ((mcB_wp hY hS hR.clo hφ (inl_hom I v n) (bd_dn n) rc (g1_ok hY hS hR.clo hφ (inl_hom I v n)) (g4_ok hY hS hR.clo hφ (inl_hom I v n)) (g5_ok hY hS hR.clo hφ (inl_hom I v n)) hA he ht hE c hb e1 _ _ _).imp ?_ fun _ _ _ x => x))
        rintro (l | l | l | w) s' h
        · obtain ⟨_, rfl, g', r, rfl, h3, h4, h5⟩ := h
          exact (mput_wp hY hR.clo hW h4 (h5.D _ _ he) (by omega) h3 _).imp (fun r s' hr => by cases r <;> first | exact hr.elim | exact Ans.up hr h5) fun _ _ _ x => x
        all_goals exact h.elim

/-! ## `sc_instl` -/

theorem Fd_sc_inst {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 110, 115, 116]) [a0, a1, a2] = Nm.l_sc_inst C a0 a1 a2 := by
  unfold Fd; rw [Nm.F_sc_inst h]; rfl

set_option maxHeartbeats 1000000 in
/-- **`sc_instl`**: a permanent term with its levels and its loose variables filled. -/
theorem sc_instl_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clp R) (hs : ∀ m g, R m g → Tp m) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e n b i : Nat} {E : Expr} {v : Nat → Expr} (he : g.D e = some E) (e1 : e < N1) (hv : Arb s.mem g.D b n v) (ht : b + 4 * n ≤ ssp s.mem)
    (h1 : NM.rng E < 65535) (h2 : NM.rng E ≤ n) (hi : i < g.A.nin) : wp (Nm.l_sc_instl p.C (nw e) (nw b) (nw n) (nw i)) (Ans p R φ N g (inl (g.A.inst i) v n E 0)) X s := by
  have hC := hY.dm
  have q := hA.inv.rows.Rng he; have q' := q.ad; unfold Rng at q
  have hv' := hv
  obtain ⟨v1, v2, v3, v4⟩ := hv
  obtain ⟨ok, -, -, c3⟩ := hS.ok _ _ hA.inv
  have bd : E.looseBVarsBounded n = true := Expr.looseBVarsBounded_mono h2 (bounded_of_rng (by omega) (Nat.le_refl _))
  show wp (if nw i = 0 then _ else _) _ _ _
  simp only [Fd_sc_inst hctx, Fd_sc_instlv hctx, Fd_sc_igl hctx, Fd_sc_ipl hctx, Fd_sc_sz hctx]
  have plain : inl (g.A.inst i) v n E 0 = ins v n E 0 → wp (((Nm.l_sc_inst p.C (nw e) (nw b) (nw n)).call (fun w => PM.pure (SR.retv w)) PM.throw).retS) (Ans p R φ N g (inl (g.A.inst i) v n E 0)) X s := fun h =>
    wp_retS (wp_callN hA.clk (fun _ => sc_inst_wp hctx hY hS hR.cla hφ hA.dec he hv' h1 h2) fun w s' _ h' => wp_pure (by show Ans _ _ _ _ _ _ _ _; rw [h]; exact h'))
  refine wp_ite (fun c => plain ?_) fun _ => ?_
  · obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 c
    unfold inl; rw [ok.inst0]; show ins v n (E.instantiateLevelParams [] []) 0 = _; rw [Expr.instantiateLevelParams_nil]
  obtain ⟨h, w1, w2⟩ := hA.inv.hw hC he
  have w3 := w2.r
  have bor : ((if nw n = 0 then 1 else 0) ||| if h >>> (16 : Nat) = 0 then 1 else 0 : W) = 0 ↔ n ≠ 0 ∧ NM.rng E ≠ 0 := by
    have a1 : nw n = 0 ↔ n = 0 := nw_iff (b := 0) (by omega) (by decide)
    have a2 : h >>> (16 : Nat) = 0 ↔ NM.rng E = 0 := by rw [w3]; exact nw_iff (b := 0) (by omega) (by decide)
    by_cases c1 : n = 0
    · rw [ite_eq_left (a1.2 c1)]; refine ⟨fun c => ?_, fun c => absurd c1 c.1⟩; split at c <;> exact absurd c (by decide)
    · rw [ite_eq_right (mt a1.1 c1)]
      by_cases c2 : NM.rng E = 0
      · rw [ite_eq_left (a2.2 c2)]; exact ⟨fun c => absurd c (by decide), fun c => absurd c2 c.2⟩
      · rw [ite_eq_right (mt a2.1 c2)]; exact ⟨fun _ => ⟨c1, c2⟩, fun _ => by decide⟩
  refine wp_ev w1 (wp_ite (fun c => ?_) fun c => ?_)
  rotate_left
  · have c := mt bor.2 c
    have : inl (g.A.inst i) v n E 0 = lf (g.A.inst i) E := by
      by_cases c1 : n = 0
      · subst c1; exact ins_zero _ _
      · exact inl_out (bounded_of_rng (by omega) (by omega))
    rw [this]
    exact wp_retS (wp_callN hA.clk (fun _ => sc_instlv_wp hctx hY hS (hR.clt hs) hφ hA.dec he e1 hi) fun w s' _ h => wp_pure h)
  obtain ⟨n0, r0⟩ := bor.1 c
  obtain ⟨fl, f1, f2, f3, -⟩ := hA.inv.rdFl hC he
  refine wp_ev f2 (wp_ite (fun c => plain (inl_none ((f3 e1).1 ((nw_bit0 f1).1 c)))) fun _ => ?_)
  have eq0 : nw b + (nw n - 1) <<< (2 : Nat) = nw (b + 4 * (n - 1)) := by
    rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega), nw_shl (by omega), nw_add]
  refine wp_ev w1 (wp_retS (wp_seqS ?_))
  rw [eq0, w3]
  refine wp_pos ((nw_le (by omega) (by omega)).2 h2) ?_
  rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS ?_))
  have hR1 : Clp fun m g' => R m g' ∧ Stp s.mem m g g' := fun _ _ _ _ h1 h2 => ⟨hR _ _ _ _ h1.1 h2, h1.2.trans h2⟩
  have hs1 : ∀ m g', (R m g' ∧ Stp s.mem m g g') → Tp m := fun m g' h => hs m g' h.1
  have hsw : ∀ w s', Ans p (fun m g' => R m g' ∧ Stp s.mem m g g') φ N g (inl (g.A.inst i) v n E 0) w s' → Ans p R φ N g (inl (g.A.inst i) v n E 0) w s' := fun w s' ⟨g2, r, h1, h2, h3, h4⟩ => ⟨g2, r, h1, h2, ⟨h3.inv, h3.r.1, h3.ffi, h3.clk⟩, h4⟩
  have arr : ∀ m g', Stp s.mem m g g' → Arr m g'.D (b + 4 * (n - 1)) n v := fun m g' h => Arb.arr (b := b) ⟨v1, v2, v3, fun j hj => by rw [rd_congr (by omega) (h.ss _ (by omega) (by omega) (by omega))]; exact h.D _ _ (v4 j hj)⟩ (Nat.pos_of_ne_zero n0)
  have lvi : ∀ m g', Stp s.mem m g g' → i < g'.A.nin ∧ g'.A.inst i = g.A.inst i := fun m g' h => ⟨Nat.lt_of_lt_of_le hi h.A.nin, h.A.inst i hi⟩
  have go : ∀ (u : W) (s1 : St σ), At p (fun m g' => R m g' ∧ Stp s.mem m g g') φ N s1 g → wp (if [u, nw (b + 4 * (n - 1)), nw e, nw b, nw n, nw i].getD 0 0 < 256 then
        (Nm.l_sc_ipl p.C (nw e) (nw (b + 4 * (n - 1))) 65536 (nw i)).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.pure (SR.norm [u, nw (b + 4 * (n - 1)), nw e, nw b, nw n, nw i]))
      (popQ List.tail (seqQ (fun x => PM.upd (fun m => st64 p.C m 68720001032 (x.getD 0 0)) (PM.upd (fun m => st64 p.C m 68720001040 (x.getD 3 0)) (PM.upd (fun m => st64 p.C m 68720001168 (x.getD 4 0)) (((Nm.l_sc_walk p.C).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
        (Nm.l_sc_igl p.C (x.getD 1 0) 0).call (fun w => PM.pure (SR.retv w)) PM.throw)))) (retQ (Ans p R φ N g (inl (g.A.inst i) v n E 0))) X)) X s1 := fun u s1 hA1 => by
    refine wp_ite (fun _ => wp_callN hA1.clk (fun _ => ?_) fun w s' _ h => wp_pure (hsw w s' h)) fun _ => wp_pure ?_
    · have := sc_ipl_wp hctx hY hS (hR1.clu hs1) hφ (q0 := b + 4 * (n - 1)) (n := n) (i := i) (I := g.A.inst i) (v := v) (fun m g' h => arr m g' h.2) (fun m g' h => lvi m g' h.2) N s1.dec g 0 e E hA1.dec he e1 (by omega) (by omega) (by rw [Nat.zero_add]; exact bd)
      rwa [show qq (b + 4 * (n - 1)) 0 = nw (b + 4 * (n - 1)) from rfl, show kk 0 = 65536 by unfold kk; rfl] at this
    · refine wp_upd (st64_nw hC (k := 68720001032) (nw (b + 4 * (n - 1))) (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001040) (nw n) (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001168) (nw i) (by decide) (by decide) (by decide)) ?_))
      generalize hm : upd1 (upd1 (upd1 s1.mem (nw 68720001032) (nw (b + 4 * (n - 1)))) (nw 68720001040) (nw n)) (nw 68720001168) (nw i) = mm
      have ev : ∀ k, k < 2 ^ 64 → mm (nw k) = if k = 68720001168 then nw i else if k = 68720001040 then nw n else if k = 68720001032 then nw (b + 4 * (n - 1)) else s1.mem (nw k) := fun k hk => by
        rw [← hm, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk]
      refine walk_gu hY (S := Par) (.inl rfl) (hR1.clt hs1) hφ hA1 (fun k hk hn => have hn := fun c => hn ⟨c, c⟩; by rw [ev k hk, ite_eq_right fun c => hn (by unfold Par; omega), ite_eq_right fun c => hn (by unfold Par; omega), ite_eq_right fun c => hn (by unfold Par; omega)]) (inl (g.A.inst i) v n)
        (e := inl (g.A.inst i) v n E 0) (fun w s' h => hsw w s' h) ?_
      intro s2 g2 R2 c2 hA2 hW hV hU
      have st : ∀ m g', R2 m g' → Stp s.mem m g g' := fun m g' h => hA1.r.2.trans (hV m g' h).1
      refine wp_callN hA2.clk (fun _ => sc_igl_wp hctx hY hS c2 hφ (q0 := b + 4 * (n - 1)) ⟨fun m g' h => arr m g' (st m g' h), fun m g' h => ?_, fun m g' h => ?_⟩ (fun m g' h => lvi m g' (st m g' h)) (fun m g' h => ?_) hW N s2.dec g2 0 e E hA2.dec (hU.D _ _ he) e1 (by omega) (by rw [Nat.zero_add]; exact bd)) fun w s' _ h => wp_pure ⟨w, rfl, h⟩
      all_goals rw [(hV m g' h).2.1 _ (by unfold Par; omega) (by decide), ev _ (by decide)]; rfl
  have hA0 : At p (fun m g' => R m g' ∧ Stp s.mem m g g') φ N s g := ⟨hA.inv, ⟨hA.r, Stp.refl _ _⟩, hA.ffi, hA.clk⟩
  refine wp_ite (fun _ => ?_) fun _ => wp_pure (go _ _ hA0)
  refine wp_callN (Q' := SzQ p (fun m g' => R m g' ∧ Stp s.mem m g g') φ N g) hA.clk (fun _ => ?_) fun w s' _ ⟨_, _, _, h⟩ => wp_pure (go _ _ h)
  exact sc_sz_wp hctx hY (hR1.clu hs1).clo N s.dec g e E hA0.dec he (by omega)
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_ipl_wp
#print axioms ConPanqueque.Lift.Sh.sc_igl_wp
#print axioms ConPanqueque.Lift.Sh.sc_instl_wp
