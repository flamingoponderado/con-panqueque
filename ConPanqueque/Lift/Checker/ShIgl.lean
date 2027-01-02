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
  if h &&& 255 = 1 then PM.ev (fun s => ld32 C s.mem (v)) fun v => PM.ev (fun s => ld32 C s.mem (q - v <<< (2 : Nat))) fun v => PM.pure (SR.norm (v :: x))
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

/-! ## Walks that fill levels and loose variables

`sc_igl` and `sc_ill` look at a part before they go into it: without loose variables only its levels are filled, without level parameters only its loose variables (`ig`).  Their texts are one (**`dlB`**), but for the parts. -/

/-- What is done at the part `v` with the word `h`: `D` is what the words of the text are with the result, `T` and `L` the same with more words. -/
noncomputable def dP (C : Ctx) (ig rc : W → W → PM σ W) (BV : PM σ SR) (D : W → List W) (T : List W → List W) (L : W → W → List W) (v h k : W) : PM σ SR :=
  if h >>> (16 : Nat) ≤ k then if h &&& 256 = 0 then PM.pure (SR.norm (D v)) else
      PM.ev (fun s => ld64 C s.mem 68720001168) fun l => PM.popS T ((Nm.l_sc_lv1 C v l).call (fun w => PM.pure (SR.norm (L h w))) PM.throw)
  else if h &&& 255 = 1 then BV
  else if h &&& 256 = 0 then PM.popS T ((ig v k).call (fun w => PM.pure (SR.norm (L h w))) PM.throw)
  else PM.popS T ((rc v k).call (fun w => PM.pure (SR.norm (L h w))) PM.throw)

/-- The new term (`x` is: the key, the slot, the kind, the term, the binders). -/
noncomputable def dlB (C : Ctx) (rc : W → W → PM σ W) (PF : W → W → W → W → List W → PM σ SR) (PY : W → W → W → List W → PM σ SR) (x : List W) : PM σ SR :=
  if x.getD 2 0 = 12 then
    PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 4)) fun y => (rc y (x.getD 4 0)).call (fun w =>
      PM.ev (fun s => ld32 C s.mem (x.getD 3 0)) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 8)) fun v2 =>
        PM.popS List.tail ((Nm.l_sc_mk C 12 v w v2).call (fun w1 => PM.pure (SR.norm (w :: w1 :: x))) PM.throw)) PM.throw
  else PM.ev (fun s => ld32 C s.mem (x.getD 3 0)) fun v => PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail ((PF v h (x.getD 4 0) (x.getD 2 0) (0 :: x)).seqS fun x =>
    PM.ev (fun s => ld32 C s.mem (x.getD 5 0 + 4)) fun v =>
      if x.getD 4 0 = 4 then PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail ((PY v h (x.getD 6 0) x).seqS fun x => (Nm.l_sc_mka C (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.norm (x.set 2 w))) PM.throw)
      else if x.getD 4 0 = 7 then PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail ((PY v h (x.getD 6 0) x).seqS fun x =>
        PM.ev (fun s => ld32 C s.mem (x.getD 6 0 + 8)) fun y => (rc y (x.getD 7 0 + 1)).call (fun w =>
          PM.popS List.tail ((Nm.l_sc_mk C 7 (x.getD 1 0) (x.getD 0 0) w).call (fun w1 => PM.pure (SR.norm (w :: x.set 2 w1))) PM.throw)) PM.throw)
      else PM.popS List.tail (((rc v (x.getD 6 0 + 1)).call (fun w => PM.pure (SR.norm (w :: x))) PM.throw).seqS fun x => (Nm.l_sc_mkb C (x.getD 5 0) (x.getD 1 0) (x.getD 0 0)).call (fun w => PM.pure (SR.norm (x.set 2 w))) PM.throw))

/-- Is the part an application with parameters and loose variables? -/
abbrev isF (h k : W) : W := (if k < h >>> (16 : Nat) then 1 else 0) &&& if h &&& 511 = 4 ||| 256 then 1 else 0

/-- The function of an application, or another first part: `rf` is the walk on the functions of applications. -/
noncomputable def dF (C : Ctx) (rf : W → W → PM σ W) (P : (W → List W) → (List W → List W) → (W → W → List W) → (List W → List W) → (W → W → W → List W) → W → W → W → PM σ SR) (v h k t : W) (x : List W) : PM σ SR :=
  if (isF h k &&& if t = 4 then 1 else 0) = 0 then PM.ev (fun s => ld32 C s.mem (v + 12)) fun h1 =>
    P (fun w => w :: x) (fun vs => vs.tail.tail) (fun h1 w => h1 :: h :: w :: x) (fun vs => vs.tail.tail.tail) (fun a h1 w => a :: h1 :: h :: w :: x) v h1 k
  else PM.popS List.tail ((rf v k).call (fun w => PM.pure (SR.norm (h :: w :: x))) PM.throw)

/-- Another part. -/
noncomputable def dY (P : (W → List W) → (List W → List W) → (W → W → List W) → (List W → List W) → (W → W → W → List W) → W → W → W → PM σ SR) (v h k : W) (x : List W) : PM σ SR :=
  P (fun w => w :: x) List.tail (fun h w => h :: w :: x) (fun vs => vs.tail.tail) (fun a h w => a :: h :: w :: x) v h k

/-- The walk on the functions of applications. -/
noncomputable def dfP (C : Ctx) (rf : W → W → PM σ W) (P : (W → List W) → (List W → List W) → (W → W → List W) → (List W → List W) → (W → W → W → List W) → W → W → W → PM σ SR) (a0 a1 : W) : PM σ W :=
  PM.ev (fun s => ld32 C s.mem (a0)) fun v => PM.ev (fun s => ld32 C s.mem (v + 12)) fun h =>
    ((if isF h a1 = 0 then PM.ev (fun s => ld32 C s.mem (v + 12)) fun h1 =>
        P (fun w => [h, w, a0, a1]) (fun vs => vs.tail.set 0 h) (fun h1 w => [h1, h, w, a0, a1]) (fun vs => vs.tail.tail.set 0 h) (fun a h1 w => [a, h1, h, w, a0, a1]) v h1 a1
      else (rf v a1).call (fun w => PM.pure (SR.norm [h, w, a0, a1])) PM.throw).seqS fun x =>
      PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + 4)) fun v => PM.ev (fun s => ld32 C s.mem (v + 12)) fun h => PM.popS List.tail
        ((P (fun w => w :: x.set 0 (x.getD 0 0)) (fun vs => vs.tail.set 1 (x.getD 0 0)) (fun h w => h :: w :: x) (fun vs => vs.tail.tail.set 1 (x.getD 0 0)) (fun a h w => a :: h :: w :: x) v h (x.getD 3 0)).seqS fun x =>
          (Nm.l_sc_mka C (x.getD 2 0) (x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw)).retS

/-- Such a walk; `ig`: without levels. -/
noncomputable def dlP (C : Ctx) (ig rc rf : W → W → PM σ W) (P : (W → List W) → (List W → List W) → (W → W → List W) → (List W → List W) → (W → W → W → List W) → W → W → W → PM σ SR) (a0 a1 : W) : PM σ W :=
  PM.ev (fun s => ld32 C s.mem (a0 + 12)) fun v => if v >>> (16 : Nat) ≤ a1 then
      PM.ev (fun s => ld8 C s.mem (a0 + 13)) fun v => if v &&& 1 = 0 then PM.pure a0 else
        PM.ev (fun s => ld64 C s.mem 68720001168) fun v => ((Nm.l_sc_lv1 C a0 v).call (fun w => PM.pure (SR.retv w)) PM.throw).retS
    else PM.ev (fun s => ld8 C s.mem (a0 + 13)) fun v => if v &&& 1 = 0 then ((ig a0 a1).call (fun w => PM.pure (SR.retv w)) PM.throw).retS else
      PM.ev (fun s => ld8 C s.mem (a0 + 12)) fun v => PM.ev (fun s => ld64 C s.mem 68720001024) fun g => PM.ev (fun s => ld64 C s.mem (rslot a0 + 8)) fun v1 =>
        if v1 = rkey a1 g then PM.ev (fun s => ld32 C s.mem (rslot a0)) fun v => PM.pure v
        else if 65520 ≤ a1 then PM.throw (nm [69, 114, 114]) 22 else ((dlB C rc (dF C rf P) (dY P) [rkey a1 g, rslot a0, v, a0, a1]).seqS (rputP C)).retS

/-- The term of the array for a loose variable. -/
noncomputable def bvI (C : Ctx) (ig : W → W → PM σ W) (D : W → List W) (T2 : List W → List W) (L2 : W → W → W → List W) (v h k : W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (v)) fun i => PM.ev (fun s => ld64 C s.mem 68720001040) fun n =>
    if i - k < n then PM.ev (fun s => ld64 C s.mem 68720001032) fun q => PM.ev (fun s => ld32 C s.mem (q - (i - k) <<< (2 : Nat))) fun w => PM.pure (SR.norm (D w))
    else PM.popS T2 ((ig v k).call (fun w => PM.pure (SR.norm (L2 (i - k) h w))) PM.throw)

noncomputable def iglQ (C : Ctx) (D : W → List W) (T : List W → List W) (L : W → W → List W) (T2 : List W → List W) (L2 : W → W → W → List W) (v h k : W) : PM σ SR :=
  dP C (Nm.l_sc_ig C) (Nm.l_sc_igl C) (bvI C (Nm.l_sc_ig C) D T2 L2 v h k) D T L v h k

theorem Fd_sc_igl {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 103, 108]) [a0, a1] = Nm.l_sc_igl C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_igl h]; rfl

theorem Fd_sc_iglf {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 103, 108, 102]) [a0, a1] = Nm.l_sc_iglf C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_iglf h]; rfl

theorem sc_igl_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Nm.l_sc_igl (σ := σ) C a0 a1 = dlP C (Nm.l_sc_ig C) (Nm.l_sc_igl C) (Nm.l_sc_iglf C) (iglQ C) a0 a1 := by
  have e1 : Nm.l_sc_igl (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103, 108]) [x0, x1] := by funext x0 x1; exact (Fd_sc_igl h _ _).symm
  have e2 : Nm.l_sc_ig (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ig h _ _).symm
  have e3 : Nm.l_sc_lv1 (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 108, 118, 49]) [x0, x1] := by funext x0 x1; exact (Fd_sc_lv1 h _ _).symm
  have e4 : Nm.l_sc_iglf (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103, 108, 102]) [x0, x1] := by funext x0 x1; exact (Fd_sc_iglf h _ _).symm
  unfold dlP dlB dF dY iglQ dP bvI
  conv => rhs; rw [e1, e2, e3, e4]
  rfl

theorem sc_iglf_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Nm.l_sc_iglf (σ := σ) C a0 a1 = dfP C (Nm.l_sc_iglf C) (iglQ C) a0 a1 := by
  have e1 : Nm.l_sc_igl (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103, 108]) [x0, x1] := by funext x0 x1; exact (Fd_sc_igl h _ _).symm
  have e2 : Nm.l_sc_ig (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ig h _ _).symm
  have e3 : Nm.l_sc_lv1 (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 108, 118, 49]) [x0, x1] := by funext x0 x1; exact (Fd_sc_lv1 h _ _).symm
  have e4 : Nm.l_sc_iglf (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 103, 108, 102]) [x0, x1] := by funext x0 x1; exact (Fd_sc_iglf h _ _).symm
  unfold dfP iglQ dP bvI
  conv => rhs; rw [e1, e2, e3, e4]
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

/-! ### The parts -/

abbrev BD (n : Nat) : Expr → Nat → Prop := fun e k => e.looseBVarsBounded (k + n) = true

/-- **A part below `N1` is done rightly**; its word was read. -/
def PtL (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (P : W → W → W → List W → PM σ SR) : Prop :=
  ∀ (s : St σ) (g : Gs) (k n : Nat) (E : Expr) (h : W) (x : List W), At p R φ N s g → k ≤ 65520 → g.D n = some E → n < N1 → Bd E k → ld32 p.C s.mem (nw n + 12) = some h → Hw n E h → wp (P (nw n) h (nw k) x) (Pt p R φ N g (f E k) x) X s

/-- The same of a text with any words below. -/
def PcL (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop)
    (P : (W → List W) → (List W → List W) → (W → W → List W) → (List W → List W) → (W → W → W → List W) → W → W → W → PM σ SR) : Prop :=
  ∀ (D : W → List W) (T : List W → List W) (L : W → W → List W) (T2 : List W → List W) (L2 : W → W → W → List W), (∀ h w, T (L h w) = D w) → (∀ a h w, T2 (L2 a h w) = D w) →
    ∀ (s : St σ) (g : Gs) (k n : Nat) (E : Expr) (h : W), At p R φ N s g → k ≤ 65520 → g.D n = some E → n < N1 → Bd E k → Hw n E h →
      ∀ Q : SR → St σ → Prop, (∀ w s', Ans p R φ N g (f E k) w s' → Q (.norm (D w)) s') → wp (P D T L T2 L2 (nw n) h (nw k)) Q X s

/-- The walk `rf` is right on applications. -/
def RfL (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (rf : W → W → PM σ W) : Prop :=
  ∀ (s : St σ) (g : Gs) (k n : Nat) (F Y : Expr), At p R φ N s g → s.dec.clock < N → k ≤ 65520 → g.D n = some (.app F Y) → Bd (.app F Y) k → n < N1 → wp (rf (nw n) (nw k)) (Ans p R φ N g (f (.app F Y) k)) X s.dec

/-- The walk `ig` is right without level parameters. -/
def RgL (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (ig : W → W → PM σ W) : Prop :=
  ∀ (s : St σ) (g : Gs) (k n : Nat) (E : Expr), At p R φ N s g → s.dec.clock < N → k ≤ 65520 → g.D n = some E → E.hasLevelParam = false → Bd E k → k + 1 ≤ NM.rng E → wp (ig (nw n) (nw k)) (Ans p R φ N g (f E k)) X s.dec

theorem Hw.le {n : Nat} {E : Expr} {h : W} (hw : Hw n E h) {k : Nat} (hk : k < 2 ^ 32) : h >>> (16 : Nat) ≤ nw k ↔ NM.rng E ≤ k := by
  rw [hw.r, nw_le (by have := NM.rng_le E; omega) (by omega)]

theorem dP_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {n i : Nat} {I : NM.Inst} {v : Nat → Expr} (hI : Lvi R i I) (hJ : ∀ m g, R m g → m (nw 68720001168) = nw i)
    {ig rc : W → W → PM σ W} (hrc : RaOk p R φ N X (inl I v n) (BD n) N1 rc) (hig : RgL p R φ N X (inl I v n) (BD n) ig) {BV : PM σ SR} {D : W → List W} {T : List W → List W} {L : W → W → List W} (hT : ∀ h w, T (L h w) = D w)
    {s : St σ} {g : Gs} {k e : Nat} {E : Expr} {h : W} (hA : At p R φ N s g) (hk : k ≤ 65520) (he : g.D e = some E) (e1 : e < N1) (hb : BD n E k) (hw : Hw e E h) {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g (inl I v n E k) w s' → Q (.norm (D w)) s')
    (hB : ∀ i, E = .bvar i → k ≤ i → i < k + n → wp BV Q X s) : wp (dP p.C ig rc BV D T L (nw e) h (nw k)) Q X s := by
  have hC := hY.dm
  have pc : ∀ {m : PM σ W}, (s.dec.clock < N → wp m (Ans p R φ N g (inl I v n E k)) X s.dec) → wp (PM.popS T (m.call (fun w => PM.pure (SR.norm (L h w))) PM.throw)) Q X s := fun hm =>
    wp_popS (wp_callN hA.clk hm fun w s' _ h' => wp_pure (by show Q (.norm (T (L h w))) s'; rw [hT]; exact hQ w s' h'))
  unfold dP
  refine wp_ite (fun c => ?_) fun c => ?_
  · have c := (hw.le (by omega)).1 c
    have ho : inl I v n E k = lf I E := inl_out (bounded_of_rng (by omega) c)
    refine wp_ite (fun c1 => wp_pure (hQ _ _ ⟨g, e, rfl, by rw [ho, lf_none (hw.l e1 c1)]; exact he, hA, Up.refl _⟩)) fun _ => ?_
    obtain ⟨j1, j2⟩ := hI _ _ hA.r
    have hv : ld64 p.C s.mem 68720001168 = some (nw i) := by rw [← hJ _ _ hA.r]; exact ld64_nw hC (k := 68720001168) (by decide) (by decide) (by decide)
    refine wp_ev hv (pc fun _ => ?_)
    rw [ho, ← j2]; exact sc_lv1_wp hctx hY hS hR hφ hA.dec he e1 j1
  · have c : k + 1 ≤ NM.rng E := by have := mt (hw.le (by omega)).2 c; omega
    refine wp_ite (fun c1 => ?_) fun _ => wp_ite (fun c2 => pc fun hc => hig s g k e E hA hc hk he (hw.l e1 c2) hb c) fun _ => pc fun hc => hrc s g k e E hA hc hk he hb e1
    obtain ⟨j, rfl⟩ := hw.t.1 c1
    have hb' := hb
    simp only [NM.rng] at c; simp only [BD, Expr.looseBVarsBounded, decide_eq_true_eq] at hb'
    exact hB j rfl (by omega) hb'

theorem iglQ_ok (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {q0 n i : Nat} {I : NM.Inst} {v : Nat → Expr} (hV : Put R q0 n v) (hI : Lvi R i I) (hJ : ∀ m g, R m g → m (nw 68720001168) = nw i)
    (hrc : RaOk p R φ N X (inl I v n) (BD n) N1 (Nm.l_sc_igl p.C)) (hig : RgL p R φ N X (inl I v n) (BD n) (Nm.l_sc_ig p.C)) : PcL p R φ N X (inl I v n) (BD n) (iglQ p.C) := by
  intro D T L T2 L2 hT _ s g k e E h hA hk he e1 hb hw Q hQ
  unfold iglQ
  refine dP_wp hctx hY hS hR hφ hI hJ hrc hig hT hA hk he e1 hb hw hQ ?_
  rintro j rfl h1 h2
  obtain ⟨-, i32, r1⟩ := hA.inv.rdBvar hY.dm he
  obtain ⟨q1, y, q2, q3, q4, q5⟩ := hV.get hY.dm hA h1 h2 i32
  exact wp_ev r1 (wp_ev q2 (wp_pos q1 (wp_ev q3 (wp_ev q4 (wp_pure (hQ _ _ ⟨g, y, rfl, q5, hA, Up.refl _⟩))))))

/-- The word of an application with parameters. -/
theorem Inv.app260 (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {n : Nat} {E : Expr} {w : W} (hn : g.D n = some E) (hw : ld32 p.C m (nw n + 12) = some w) (h1 : w &&& 511 = 4 ||| 256) : ∃ F Y, E = .app F Y := by
  obtain ⟨t, fl, r1, h2, h3, r2, -⟩ := h.hd hC hn
  obtain rfl := Option.some.inj (hw.symm.trans r1)
  have hr := NM.rng_le E
  have e : t = 4 := by
    have h1' : nw (t + 256 * fl + 65536 * NM.rng E) &&& nw (2 ^ 9 - 1) = nw 260 := h1
    rw [nw_and (by omega)] at h1'
    have := (nw_iff (by omega) (by omega)).1 h1'; omega
  subst e
  exact h.tag4 hC hn r2

theorem isF_ne {h k : W} (c : isF h k ≠ 0) : k < h >>> (16 : Nat) ∧ h &&& 511 = 4 ||| 256 := by
  unfold isF at c
  by_cases c1 : k < h >>> (16 : Nat) <;> by_cases c2 : h &&& 511 = 4 ||| 256
  · exact ⟨c1, c2⟩
  · rw [ite_eq_right c2] at c; exact absurd (BitVec.and_zero) c
  · rw [ite_eq_right c1] at c; exact absurd (BitVec.zero_and) c
  · rw [ite_eq_right c1] at c; exact absurd (BitVec.zero_and) c

theorem dY_ok {f : Expr → Nat → Expr} {Bd : Expr → Nat → Prop} {P : (W → List W) → (List W → List W) → (W → W → List W) → (List W → List W) → (W → W → W → List W) → W → W → W → PM σ SR} (hP : PcL p R φ N X f Bd P) : PtL p R φ N X f Bd (dY P) :=
  fun s g k n E h x hA hk he e1 hb _ hw => by
    unfold dY
    refine hP _ _ _ _ _ ?_ ?_ s g k n E h hA hk he e1 hb hw _ ?_
    · exact fun _ _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun w _ h => ⟨w, rfl, h⟩

theorem dF_ok (hC : Dm p.C) {f : Expr → Nat → Expr} {Bd : Expr → Nat → Prop} {rf : W → W → PM σ W} (hrf : RfL p R φ N X f Bd rf) {P : (W → List W) → (List W → List W) → (W → W → List W) → (List W → List W) → (W → W → W → List W) → W → W → W → PM σ SR}
    (hP : PcL p R φ N X f Bd P) (t : W) : PtL p R φ N X f Bd fun v h k x => dF p.C rf P v h k t x := by
  intro s g k n E h x hA hk he e1 hb hl hw
  refine wp_ite (fun _ => wp_ev hl ?_) fun c => ?_
  · refine hP _ _ _ _ _ ?_ ?_ s g k n E h hA hk he e1 hb hw _ ?_
    · exact fun _ _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun w _ h => ⟨w, rfl, h⟩
  obtain ⟨-, c2⟩ := isF_ne (h := h) (k := nw k) fun c1 => c (by rw [c1]; exact BitVec.zero_and)
  obtain ⟨F, Y, rfl⟩ := hA.inv.app260 hC he hl c2
  exact wp_popS (wp_callN hA.clk (fun hc => hrf s g k n F Y hA hc hk he hb e1) fun w s' _ h => wp_pure ⟨w, rfl, h⟩)

theorem dlB_wp (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) {Bd : Expr → Nat → Prop} (hD : Dn Bd) {rc : W → W → PM σ W} {PF : W → W → W → W → List W → PM σ SR} {PY : W → W → W → List W → PM σ SR}
    (hrc : RaOk p R φ N X f Bd N1 rc) (hPF : ∀ t, PtL p R φ N X f Bd fun v h k x => PF v h k t x) (hPY : PtL p R φ N X f Bd PY) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e k : Nat} {E : Expr} {t : W} (he : g.D e = some E)
    (ht : ld8 p.C s.mem (nw e + 12) = some t) (hE : cmp E = true) (hk : k < 65520) (hb : Bd E k) (hL : e < N1) (a y : W) :
    wp (dlB p.C rc PF PY [a, y, t, nw e, nw k]) (Pt p R φ N g (f E k) [a, y, t, nw e, nw k]) X s := by
  have hC := hY.dm
  have ok : ∀ {s' : St σ} {g' : Gs}, At p R φ N s' g' → DropOk s'.ffi relName := fun h => hφ.same h.ffi
  have hk1 : nw k + 1 = nw (k + 1) := by rw [show (1 : W) = nw 1 from rfl, nw_add]
  have ne : ∀ {a b : Nat}, a < 2 ^ 8 → b < 2 ^ 8 → a ≠ b → nw a ≠ nw b := fun h1 h2 h => nw_ne (by omega) (by omega) h
  have pu : ∀ {g1 : Gs} {E1 : Expr} {m : PM σ SR} {x : List W} {K : List W → PM σ SR} {Q : SR → St σ → Prop} {s1 : St σ}, wp m (Pt p R φ N g1 E1 x) X s1 → (∀ w s', Ans p R φ N g1 E1 w s' → wp (K (w :: x)) (popQ List.tail Q) X s') →
      wp (PM.popS List.tail (m.seqS K)) Q X s1 := fun h hk => wp_popS (wp_seqS (h.imp (fun r s' hr => by cases r <;> first | exact hr.elim | (obtain ⟨w, rfl, hr⟩ := hr; exact hk w s' hr)) fun _ _ _ x => x))
  unfold dlB
  cases E with
  | fvar | sort | const | lit | bvar => exact nomatch hE
  | proj sn i E =>
    obtain ⟨e1, -, a1, b1, r1, r2, r3, d1, d2, d3, lt⟩ := hA.inv.rdProj hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    refine wp_pos rfl (wp_ev r2 (wp_callN (Q' := Ans p R φ N g (f E k)) hA.clk (fun hc => hrc s g k b1 E hA hc (by omega) d3 (hD.proj hb) (by omega)) ?_))
    rintro _ s1 - ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, i32, a', b', a1', -, a3', d1', d2', -⟩ := x2.inv.rdProj hC (x3.D _ _ he)
    refine wp_ev a1' (wp_ev a3' (wp_popS (mk_push hR x2 (e := f (.proj sn i E) k) ?_ fun w s' h => ⟨w, rfl, h.up x3⟩)))
    rw [hH.proj, d2']; exact mkProj_wp hY hS x2.dec.inv (ok x2.dec) d1' i32 x1
  | app F Y =>
    obtain ⟨e1, a1, b1, c1, r1, r2, r3, d1, d2, d3, lt, -⟩ := hA.inv.rdApp hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2'⟩ := hD.app hb
    obtain ⟨h, q1, q2⟩ := hA.inv.hw hC d1
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_ev q1 (pu (hPF _ s g k a1 F h _ hA (by omega) d1 (by omega) b1' q1 q2) ?_)))
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', c', -, a2', -, -, d2', -, -, lt'⟩ := x2.inv.rdApp hC (x3.D _ _ he)
    obtain ⟨h', q1', q2'⟩ := x2.inv.hw hC d2'
    refine wp_ev a2' (wp_pos rfl (wp_ev q1' (pu (hPY s1 g1 k b' Y h' _ x2 (by omega) d2' (by omega) b2' q1' q2') ?_)))
    rintro _ s2 ⟨g2, y', rfl, y1, y2, y3⟩
    exact mk_push hR y2 (e := f (.app F Y) k) (by rw [hH.app]; exact sc_mka_wp hY hS y2.dec.inv (ok y2.dec) (y3.D _ _ x1) y1) fun w s' h => ⟨w, rfl, h.up (x3.trans y3)⟩
  | lam T B =>
    obtain ⟨e1, a1, b1, r1, r2, d1, d2, lt, -⟩ := hA.inv.rdLam hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2'⟩ := hD.lam hb
    obtain ⟨h, q1, q2⟩ := hA.inv.hw hC d1
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_ev q1 (pu (hPF _ s g k a1 T h _ hA (by omega) d1 (by omega) b1' q1 q2) ?_)))
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', -, a2', -, d2', -, lt'⟩ := x2.inv.rdLam hC (x3.D _ _ he)
    refine wp_ev a2' (wp_neg (ne (by decide) (by decide) (by decide)) (wp_neg (ne (by decide) (by decide) (by decide)) (wp_popS (wp_seqS (wp_callN (Q' := Ans p R φ N g1 (f B (k + 1))) x2.clk (fun hc => ?_) ?_)))))
    · simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hk1]; exact hrc s1 g1 (k + 1) b' B x2 hc (by omega) d2' b2' (by omega)
    rintro _ s2 - ⟨g2, y', rfl, y1, y2, y3⟩
    exact wp_pure (mk_push hR y2 (e := f (.lam T B) k) (by rw [hH.lam]; exact mkLam_wp hY hS y2.dec.inv (ok y2.dec) (y3.D _ _ x1) y1) fun w s' h => ⟨w, rfl, h.up (x3.trans y3)⟩)
  | forallE T B =>
    obtain ⟨e1, a1, b1, r1, r2, d1, d2, lt, -⟩ := hA.inv.rdPi hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2'⟩ := hD.pi hb
    obtain ⟨h, q1, q2⟩ := hA.inv.hw hC d1
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_ev q1 (pu (hPF _ s g k a1 T h _ hA (by omega) d1 (by omega) b1' q1 q2) ?_)))
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', -, a2', -, d2', -, lt'⟩ := x2.inv.rdPi hC (x3.D _ _ he)
    refine wp_ev a2' (wp_neg (ne (by decide) (by decide) (by decide)) (wp_neg (ne (by decide) (by decide) (by decide)) (wp_popS (wp_seqS (wp_callN (Q' := Ans p R φ N g1 (f B (k + 1))) x2.clk (fun hc => ?_) ?_)))))
    · simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hk1]; exact hrc s1 g1 (k + 1) b' B x2 hc (by omega) d2' b2' (by omega)
    rintro _ s2 - ⟨g2, y', rfl, y1, y2, y3⟩
    exact wp_pure (mk_push hR y2 (e := f (.forallE T B) k) (by rw [hH.pi]; exact mkPi_wp hY hS y2.dec.inv (ok y2.dec) (y3.D _ _ x1) y1) fun w s' h => ⟨w, rfl, h.up (x3.trans y3)⟩)
  | letE T V B =>
    obtain ⟨e1, a1, b1, c1, r1, r2, r3, d1, d2, d3, lt, -⟩ := hA.inv.rdLet hC he
    obtain rfl := Option.some.inj (ht.symm.trans e1)
    obtain ⟨b1', b2', b3'⟩ := hD.letE hb
    obtain ⟨h, q1, q2⟩ := hA.inv.hw hC d1
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_ev r1 (wp_ev q1 (pu (hPF _ s g k a1 T h _ hA (by omega) d1 (by omega) b1' q1 q2) ?_)))
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', c', -, a2', -, -, d2', -, -, lt', -⟩ := x2.inv.rdLet hC (x3.D _ _ he)
    obtain ⟨h', q1', q2'⟩ := x2.inv.hw hC d2'
    refine wp_ev a2' (wp_neg (ne (by decide) (by decide) (by decide)) (wp_pos rfl (wp_ev q1' (pu (hPY s1 g1 k b' V h' _ x2 (by omega) d2' (by omega) b2' q1' q2') ?_))))
    rintro _ s2 ⟨g2, y', rfl, y1, y2, y3⟩
    obtain ⟨-, a'', b'', c'', -, -, a3', -, -, d3', -, -, lt''⟩ := y2.inv.rdLet hC (y3.D _ _ (x3.D _ _ he))
    refine wp_ev a3' (wp_callN (Q' := Ans p R φ N g2 (f B (k + 1))) y2.clk (fun hc => ?_) ?_)
    · simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [hk1]; exact hrc s2 g2 (k + 1) c'' B y2 hc (by omega) d3' b3' (by omega)
    rintro _ s3 - ⟨g3, z', rfl, z1, z2, z3⟩
    exact wp_popS (mk_push hR z2 (e := f (.letE T V B) k) (by rw [hH.letE]; exact mkLet_wp hY hS z2.dec.inv (ok z2.dec) (z3.D _ _ (y3.D _ _ x1)) (z3.D _ _ y1) z1) fun w s' h => ⟨w, rfl, h.up ((x3.trans y3).trans z3)⟩)

/-- **The functions of applications.** -/
theorem dfP_wp (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {f : Expr → Nat → Expr} (hH : Hom f) {Bd : Expr → Nat → Prop} (hD : Dn Bd) {rf : W → W → PM σ W} (hrf : RfL p R φ N X f Bd rf) {P : (W → List W) → (List W → List W) → (W → W → List W) → (List W → List W) → (W → W → W → List W) → W → W → W → PM σ SR}
    (hP : PcL p R φ N X f Bd P) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e k : Nat} {F Y : Expr} (he : g.D e = some (.app F Y)) (hk : k ≤ 65520) (hb : Bd (.app F Y) k) (hL : e < N1) : wp (dfP p.C rf P (nw e) (nw k)) (Ans p R φ N g (f (.app F Y) k)) X s := by
  have hC := hY.dm
  unfold dfP
  obtain ⟨-, a1, b1, c1, r1, r2, r3, d1, d2, d3, lt, -⟩ := hA.inv.rdApp hC he
  obtain ⟨b1', b2'⟩ := hD.app hb
  obtain ⟨h, w1, w2⟩ := hA.inv.hw hC d1
  refine wp_ev r1 (wp_ev w1 (wp_retS (wp_seqS ?_)))
  have go : ∀ (w : W) (s1 : St σ), Ans p R φ N g (f F k) w s1 → wp (PM.ev (fun s => ld32 p.C s.mem ([h, w, nw e, nw k].getD 2 0 + 4)) fun v => PM.ev (fun s => ld32 p.C s.mem (v + 12)) fun h1 => PM.popS List.tail
        ((P (fun w1 => w1 :: [h, w, nw e, nw k].set 0 ([h, w, nw e, nw k].getD 0 0)) (fun vs => vs.tail.set 1 ([h, w, nw e, nw k].getD 0 0)) (fun h1 w1 => h1 :: w1 :: [h, w, nw e, nw k]) (fun vs => vs.tail.tail.set 1 ([h, w, nw e, nw k].getD 0 0)) (fun a h1 w1 => a :: h1 :: w1 :: [h, w, nw e, nw k]) v h1 ([h, w, nw e, nw k].getD 3 0)).seqS fun x =>
          (Nm.l_sc_mka p.C (x.getD 2 0) (x.getD 0 0)).call (fun w => PM.pure (SR.retv w)) PM.throw)) (retQ (Ans p R φ N g (f (.app F Y) k))) X s1 := by
    rintro _ s1 ⟨g1, x, rfl, x1, x2, x3⟩
    obtain ⟨-, a', b', c', -, a2', -, -, d2', -, -, lt'⟩ := x2.inv.rdApp hC (x3.D _ _ he)
    obtain ⟨h', w1', w2'⟩ := x2.inv.hw hC d2'
    refine wp_ev a2' (wp_ev w1' (wp_popS (wp_seqS ?_)))
    refine hP _ _ _ _ _ ?_ ?_ s1 g1 k b' Y h' x2 hk d2' (by omega) b2' w2' _ ?_
    · exact fun _ _ => rfl
    · exact fun _ _ _ => rfl
    rintro _ s2 ⟨g2, y', rfl, y1, y2, y3⟩
    exact wp_mk hR y2 (e := f (.app F Y) k) (by rw [hH.app]; exact sc_mka_wp hY hS y2.dec.inv (hφ.same y2.dec.ffi) (y3.D _ _ x1) y1) fun w s' h => wp_pure (h.up (x3.trans y3))
  refine wp_ite (fun _ => wp_ev w1 ?_) fun c => ?_
  · refine hP _ _ _ _ _ ?_ ?_ s g k a1 F h hA hk d1 (by omega) b1' w2 _ ?_
    · exact fun _ _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun w s' h => go w s' h
  obtain ⟨-, c2⟩ := isF_ne c
  obtain ⟨F', Y', rfl⟩ := hA.inv.app260 hC d1 w1 c2
  exact wp_callN hA.clk (fun hc => hrf s g k a1 F' Y' hA hc hk d1 b1' (by omega)) fun w s' _ h => wp_pure (go w s' h)

/-- **Any term with its levels.** -/
theorem dlP_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {n i : Nat} {I : NM.Inst} {v : Nat → Expr} (hI : Lvi R i I) (hJ : ∀ m g, R m g → m (nw 68720001168) = nw i) {γ : Nat} (hW : Wkg R γ (inl I v n))
    {ig rc rf : W → W → PM σ W} (hrc : RaOk p R φ N X (inl I v n) (BD n) N1 rc) (hrf : RfL p R φ N X (inl I v n) (BD n) rf) (hig : RgL p R φ N X (inl I v n) (BD n) ig) {P : (W → List W) → (List W → List W) → (W → W → List W) → (List W → List W) → (W → W → W → List W) → W → W → W → PM σ SR}
    (hP : PcL p R φ N X (inl I v n) (BD n) P) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e k : Nat} {E : Expr} (he : g.D e = some E) (e1 : e < N1) (hk : k ≤ 65520) (hb : BD n E k) : wp (dlP p.C ig rc rf P (nw e) (nw k)) (Ans p R φ N g (inl I v n E k)) X s := by
  have hC := hY.dm
  have rl := NM.rng_le E
  obtain ⟨h, w1, w2⟩ := hA.inv.hw hC he
  obtain ⟨fl, f1, f2, f3, -⟩ := hA.inv.rdFl hC he
  have rt : ∀ w s', Ans p R φ N g (inl I v n E k) w s' → wp (PM.pure (SR.retv w)) (retQ (Ans p R φ N g (inl I v n E k))) X s' := fun _ _ h => wp_pure h
  unfold dlP
  refine wp_ev w1 (wp_ite (fun c => ?_) fun c => ?_)
  · have c := (w2.le (by omega)).1 c
    have ho : inl I v n E k = lf I E := inl_out (bounded_of_rng (by omega) c)
    refine wp_ev f2 (wp_ite (fun c1 => wp_pure ⟨g, e, rfl, by rw [ho, lf_none ((f3 e1).1 ((nw_bit0 f1).1 c1))]; exact he, hA, Up.refl _⟩) fun _ => ?_)
    obtain ⟨j1, j2⟩ := hI _ _ hA.r
    have hv : ld64 p.C s.mem 68720001168 = some (nw i) := by rw [← hJ _ _ hA.r]; exact ld64_nw hC (k := 68720001168) (by decide) (by decide) (by decide)
    refine wp_ev hv (wp_retS (wp_callN hA.clk (fun _ => ?_) fun w s' _ h => rt w s' h))
    rw [ho, ← j2]; exact sc_lv1_wp hctx hY hS hR hφ hA.dec he e1 j1
  · have c : k + 1 ≤ NM.rng E := by have := mt (w2.le (by omega)).2 c; omega
    refine wp_ev f2 (wp_ite (fun c1 => wp_retS (wp_callN hA.clk (fun hc => hig s g k e E hA hc hk he ((f3 e1).1 ((nw_bit0 f1).1 c1)) hb c) fun w s' _ h => rt w s' h)) fun c1 => ?_)
    have hl : E.hasLevelParam ≠ false := fun h => c1 ((nw_bit0 f1).2 ((f3 e1).2 h))
    have hE : cmp E = true := by
      cases E <;> first | rfl | exact absurd rfl hl | exact absurd c (by simp [NM.rng])
    obtain ⟨t, -, ht, -⟩ := hA.inv.rdTg hC he
    obtain ⟨v1, h1, h2⟩ := rm_wp hC hW hA he (by omega) (k := k) (by omega)
    refine wp_ev ht (wp_ev (hW.ld hC hA).1 (wp_ev h1 (wp_ite (fun c => ?_) fun _ => wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (hφ.same hA.ffi))) fun c => ?_)))
    · obtain ⟨w, h3, h4⟩ := h2 c
      exact wp_ev h3 (wp_pure h4)
    have c : k < 65520 := by have := mt (nw_le (a := 65520) (b := k) (by omega) (by omega)).2 c; omega
    refine wp_retS (wp_seqS ((dlB_wp hY hS hR.clo hφ (inl_hom I v n) (bd_dn n) hrc (dF_ok hC hrf hP) (dY_ok hP) hA he ht hE c hb e1 _ _).imp ?_ fun _ _ _ x => x))
    rintro (l | l | l | w) s' h
    · obtain ⟨_, rfl, g', r, rfl, h3, h4, h5⟩ := h
      exact (rput_wp hY hR.clo hW h4 (h5.D _ _ he) (by omega) (by omega) h3 _).imp (fun r s' hr => by cases r <;> first | exact hr.elim | exact Ans.up hr h5) fun _ _ _ x => x
    all_goals exact h.elim

theorem sc_igl_wp2 (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {q0 n i : Nat} {I : NM.Inst} {v : Nat → Expr} (hV : Put R q0 n v) (hI : Lvi R i I) (hJ : ∀ m g, R m g → m (nw 68720001168) = nw i) {γ : Nat} (hW : Wkg R γ (inl I v n)) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → e < N1 → k ≤ 65520 → E.looseBVarsBounded (k + n) = true →
      wp (Nm.l_sc_igl p.C (nw e) (nw k)) (Ans p R φ N g (inl I v n E k)) X s ∧ ((∃ F Y, E = .app F Y) → wp (Nm.l_sc_iglf p.C (nw e) (nw k)) (Ans p R φ N g (inl I v n E k)) X s) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g k e E hA he e1 hk hb
    have rc : RaOk p R φ N X (inl I v n) (BD n) N1 (Nm.l_sc_igl p.C) := fun s g k e E h1 h2 h3 h4 h5 h6 =>
      (ih s.dec.clock h2 s.dec g k e E ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h6 h3 h5).1.imp (fun w s' h => h.le (Nat.le_of_lt h2)) fun _ _ _ x => x
    have rf : RfL p R φ N X (inl I v n) (BD n) (Nm.l_sc_iglf p.C) := fun s g k e F Y h1 h2 h3 h4 h5 h6 =>
      ((ih s.dec.clock h2 s.dec g k e _ ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h4 h6 h3 h5).2 ⟨F, Y, rfl⟩).imp (fun w s' h => h.le (Nat.le_of_lt h2)) fun _ _ _ x => x
    have ig : RgL p R φ N X (inl I v n) (BD n) (Nm.l_sc_ig p.C) := fun s g k e E h1 _ h3 h4 h5 h6 h7 =>
      (sc_ig_wpf (P := fun e _ => e.hasLevelParam = false) ⟨inl_hom I v n, nlp_dn, fun _ _ => rfl, fun _ _ h1 h2 => by rw [inl_out h2, lf_none h1]⟩ hctx hY hS hR.clo hφ hV hW N s.dec g k e E h1.dec h4 h3 h7 ⟨h6, h5⟩).1
    have pc := iglQ_ok hctx hY hS hR hφ hV hI hJ rc ig
    refine ⟨?_, ?_⟩
    · rw [sc_igl_eq hctx]; exact dlP_wp hctx hY hS hR hφ hI hJ hW rc rf ig pc hA he e1 hk hb
    · rintro ⟨F, Y, rfl⟩
      rw [sc_iglf_eq hctx]; exact dfP_wp hY hS hR.clo hφ (inl_hom I v n) (bd_dn n) rf pc hA he hk hb e1

theorem sc_igl_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {q0 n i : Nat} {I : NM.Inst} {v : Nat → Expr} (hV : Put R q0 n v) (hI : Lvi R i I) (hJ : ∀ m g, R m g → m (nw 68720001168) = nw i) {γ : Nat} (hW : Wkg R γ (inl I v n))
    (N : Nat) (s : St σ) (g : Gs) (k e : Nat) (E : Expr) (hA : At p R φ N s g) (he : g.D e = some E) (e1 : e < N1) (hk : k ≤ 65520) (hb : E.looseBVarsBounded (k + n) = true) : wp (Nm.l_sc_igl p.C (nw e) (nw k)) (Ans p R φ N g (inl I v n E k)) X s :=
  (sc_igl_wp2 hctx hY hS hR hφ hV hI hJ hW N s g k e E hA he e1 hk hb).1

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
  rw [show (246960621568 : W) = nw 246960621568 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS ?_))
  have hR1 : Clp fun m g' => R m g' ∧ Stp s.mem m g g' := fun _ _ _ _ h1 h2 => ⟨hR _ _ _ _ h1.1 h2, h1.2.trans h2⟩
  have hs1 : ∀ m g', (R m g' ∧ Stp s.mem m g g') → Tp m := fun m g' h => hs m g' h.1
  have hsw : ∀ w s', Ans p (fun m g' => R m g' ∧ Stp s.mem m g g') φ N g (inl (g.A.inst i) v n E 0) w s' → Ans p R φ N g (inl (g.A.inst i) v n E 0) w s' := fun w s' ⟨g2, r, h1, h2, h3, h4⟩ => ⟨g2, r, h1, h2, ⟨h3.inv, h3.r.1, h3.ffi, h3.clk⟩, h4⟩
  have arr : ∀ m g', Stp s.mem m g g' → Arr m g'.D (b + 4 * (n - 1)) n v := fun m g' h => Arb.arr (b := b) ⟨v1, v2, v3, fun j hj => by rw [rd_congr (by omega) (h.ss _ (by omega) (by omega) (by omega))]; exact h.D _ _ (v4 j hj)⟩ (Nat.pos_of_ne_zero n0)
  have lvi : ∀ m g', Stp s.mem m g g' → i < g'.A.nin ∧ g'.A.inst i = g.A.inst i := fun m g' h => ⟨Nat.lt_of_lt_of_le hi h.A.nin, h.A.inst i hi⟩
  have go : ∀ (u : W) (s1 : St σ), At p (fun m g' => R m g' ∧ Stp s.mem m g g') φ N s1 g → wp (if [u, nw (b + 4 * (n - 1)), nw e, nw b, nw n, nw i].getD 0 0 < 64 then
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
