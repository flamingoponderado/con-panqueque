import ConPanqueque.Lift.Checker.ShPlain

/-!
# `sc_ip`: terms for the loose variables of a small term

**`sc_ip_wp`**.  The terms that go in lie as an array of numbers (`Arr`); what is done at a part is `ptB`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-! ## At a part -/

section
variable {σ : Type}

/-- **What is done at the part at `adr`**: `I` if it has the variable `k` or an outer one, else `O`. -/
noncomputable def ptB (C : Ctx) (I : W → W → W → List W → W → W → PM σ SR) (O : W → List W → W → W → PM σ SR) (q K lv adr : W) (x : List W) (k : List W → PM σ SR) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem adr) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat) + 12)) fun h =>
    PM.popS List.tail ((if K ≤ h then I q K lv x v h else O lv x v h).seqS k)

/-- The part's number is pushed. -/
def Pt (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (e : Expr) (x : List W) : SR → St σ → Prop
  | .norm l, s => ∃ w, l = w :: x ∧ Ans p R φ N g e w s
  | _, _ => False

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-- The word with the kind, the flags and the range, as `ptB` sees it. -/
structure Hw (n : Nat) (E : Expr) (h : W) : Prop where
  k : ∀ k, k < 65536 → (kk k ≤ h ↔ k + 1 ≤ NM.rng E)
  t : h &&& 255 = 1 ↔ ∃ i, E = .bvar i
  l : n < N1 → h &&& 256 = 0 → E.hasLevelParam = false
  r : h >>> (16 : Nat) = nw (NM.rng E)

theorem Hw.of {n t fl rg : Nat} {E : Expr} (ht : t < 256) (hfl : fl < 256) (hr : rg = NM.rng E) (hv : t = 1 ↔ ∃ i, E = .bvar i) (hl : n < N1 → fl % 2 = 0 → E.hasLevelParam = false) : Hw n E (nw (t + 256 * fl + 65536 * rg)) := by
  have := NM.rng_le E
  refine ⟨fun k hk => ?_, ?_, fun h1 h2 => hl h1 ?_, by rw [nw_shr (by omega)]; exact congrArg nw (by omega)⟩
  · unfold kk; rw [nw_le (by omega) (by omega)]; omega
  · rw [show (255 : W) = nw (2 ^ 8 - 1) from rfl, nw_and (by omega), show (1 : W) = nw 1 from rfl, nw_iff (by omega) (by omega), ← hv]; omega
  · have e := congrArg (fun w : W => w.getLsbD 8) h2
    have : (t + 256 * fl + 65536 * rg).testBit 8 = false := by
      have e' : (nw (t + 256 * fl + 65536 * rg)).getLsbD 8 = false := by
        rw [show (nw (t + 256 * fl + 65536 * rg) &&& 256).getLsbD 8 = ((nw (t + 256 * fl + 65536 * rg)).getLsbD 8 && (256 : W).getLsbD 8) from BitVec.getLsbD_and, show (256 : W).getLsbD 8 = true from by decide, Bool.and_true] at e
        rw [e]; decide
      rwa [show nw (t + 256 * fl + 65536 * rg) = BitVec.ofNat 64 _ from rfl, BitVec.getLsbD_ofNat, show decide (8 < 64) = true from rfl, Bool.true_and] at e'
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    have := of_decide_eq_false this; omega

theorem Inv.hw (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {n : Nat} {E : Expr} (hn : g.D n = some E) : ∃ w, ld32 p.C m (nw n <<< (4 : Nat) + 12) = some w ∧ Hw n E w := by
  obtain ⟨t, fl, h1, h2, h3, -, h4, -, h5⟩ := h.hd hC hn
  exact ⟨_, h1, Hw.of h2 h3 rfl h5 fun a => (h4 a).1⟩

/-- What `I` has to do. -/
def InOk (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (L : Nat) (q : Nat → W) (lv : W) (I : W → W → W → List W → W → W → PM σ SR) : Prop :=
  ∀ (s : St σ) (g : Gs) (k n : Nat) (E : Expr) (h : W) (x : List W), At p R φ N s g → k < 65520 → g.D n = some E → Bd E k → n < L → Hw n E h → k + 1 ≤ NM.rng E → wp (I (q k) (kk k) lv x (nw n) h) (Pt p R φ N g (f E k) x) X s

/-- What `O` has to do. -/
def OutOk (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (f : Expr → Nat → Expr) (Bd : Expr → Nat → Prop) (L : Nat) (lv : W) (O : W → List W → W → W → PM σ SR) : Prop :=
  ∀ (s : St σ) (g : Gs) (k n : Nat) (E : Expr) (h : W) (x : List W), At p R φ N s g → k < 65520 → g.D n = some E → Bd E k → n < L → Hw n E h → E.looseBVarsBounded k = true → wp (O lv x (nw n) h) (Pt p R φ N g (f E k) x) X s

theorem ptB_ok (hC : Dm p.C) {f : Expr → Nat → Expr} {Bd : Expr → Nat → Prop} {q : Nat → W} {lv : W} {I : W → W → W → List W → W → W → PM σ SR} {O : W → List W → W → W → PM σ SR}
    {L : Nat} (hI : InOk p R φ N X f Bd L q lv I) (hO : OutOk p R φ N X f Bd L lv O) : PartOk p R φ N X f Bd L q lv (ptB p.C I O) := by
  intro s g k n E adr x K Q hA hk ha hn hb hL hK
  obtain ⟨h, h1, h2⟩ := hA.inv.hw hC hn
  refine wp_ev ha (wp_ev h1 (wp_popS (wp_seqS ?_)))
  have fin : ∀ r s', Pt p R φ N g (f E k) x r s' → seqQ K (popQ List.tail (retQ Q)) X r s' := by
    rintro (l | l | l | w) s' h
    · obtain ⟨w, rfl, h⟩ := h
      exact (hK w s' h).imp (fun r s' hr => by cases r <;> first | exact hr | exact hr.elim) fun _ _ _ x => x
    all_goals exact h.elim
  refine wp_ite (fun c => (hI s g k n E h x hA hk hn hb hL h2 ((h2.k k (by omega)).1 c)).imp fin fun _ _ _ x => x) fun c => (hO s g k n E h x hA hk hn hb hL h2 (bounded_of_rng (by omega) ?_)).imp fin fun _ _ _ x => x
  have := mt (h2.k k (by omega)).2 c; omega

/-! ## The terms that go in -/

/-- Where the value of the variable 0 would be under `k` binders. -/
def qq (q0 k : Nat) : W := nw (q0 + 4 * k)

/-- **The terms that go in**, as an array of numbers in the scratch stack, `v 0` at its end, `q0`. -/
structure Arr (m : W → W) (D : Nat → Option Expr) (q0 n : Nat) (v : Nat → Expr) : Prop where
  al : q0 % 4 = 0
  lo : 143881404416 + 4 * n ≤ q0 + 4
  hi : q0 + 4 ≤ 148176371712
  val : ∀ j, j < n → D (rd m (q0 - 4 * j)) = some (v j)

theorem Arr.mono {m m' : W → W} {D D' : Nat → Option Expr} {q0 n : Nat} {v : Nat → Expr} (h : Arr m D q0 n v) (hD : Le D D') (e : ∀ k, 143881404416 ≤ k → k < 148176371712 → m' (nw k) = m (nw k)) : Arr m' D' q0 n v :=
  ⟨h.al, h.lo, h.hi, fun j hj => by
    have := h.al; have := h.lo; have := h.hi
    rw [rd_congr (by omega) (e _ (by omega) (by omega))]; exact hD _ _ (h.val j hj)⟩

theorem Arr.get (hC : Dm p.C) {m : W → W} {D : Nat → Option Expr} {q0 n : Nat} {v : Nat → Expr} (h : Arr m D q0 n v) {k i : Nat} (h1 : k ≤ i) (h2 : i < k + n) (hk : k < 65536) (hi : i < 2 ^ 32) :
    ∃ x, ld32 p.C m (qq q0 k - nw i <<< (2 : Nat)) = some (nw x) ∧ D x = some (v (i - k)) := by
  have := h.al; have := h.lo; have := h.hi
  refine ⟨_, ?_, h.val (i - k) (by omega)⟩
  unfold qq
  rw [nw_shl (by omega), nw_sub (by omega) (by omega), show q0 + 4 * k - 2 ^ 2 * i = q0 - 4 * (i - k) by omega]
  exact ld32_rd hC (by omega) (by omega) (by omega)

theorem ins_hom (v : Nat → Expr) (n : Nat) : Hom (ins v n) := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem bd_dn (n : Nat) : Dn fun e k => e.looseBVarsBounded (k + n) = true := by
  constructor <;> intros <;> simp_all [Expr.looseBVarsBounded, Nat.add_right_comm, and_assoc]

theorem ins_bvar {v : Nat → Expr} {n i k : Nat} (h1 : k ≤ i) (h2 : i < k + n) : ins v n (.bvar i) k = v (i - k) := by
  rw [ins, ite_eq_right (by omega), ite_eq_left (by omega)]

/-! ## `sc_ip` -/

noncomputable def ipI (C : Ctx) (q K _lv : W) (x : List W) (v h : W) : PM σ SR :=
  if h &&& 255 = 1 then PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (q - v <<< (2 : Nat))) fun v => PM.pure (SR.norm (v :: x))
  else PM.popS List.tail ((Nm.l_sc_ip C v q K).call (fun w => PM.pure (SR.norm (h :: w :: x))) PM.throw)

noncomputable def ipO (_lv : W) (x : List W) (v _h : W) : PM σ SR := PM.pure (SR.norm (v :: x))

noncomputable def ipL (C : Ctx) (x : List W) (k : List W → PM σ SR) : PM σ SR :=
  if x.getD 0 0 = 1 then PM.ev (fun s => ld32 C s.mem (x.getD 2 0 <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 - v <<< (2 : Nat))) fun w => PM.pure (SR.retv w)
  else k x

theorem Fd_sc_ip {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 112]) [a0, a1, a2] = Nm.l_sc_ip C a0 a1 a2 := by
  unfold Fd; rw [Nm.F_sc_ip h]; rfl

theorem sc_ip_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) : Nm.l_sc_ip (σ := σ) C a0 a1 a2 = plP C (ptB C (ipI C) ipO) (ipL C) 4 a0 a1 a2 [] := by
  have e : ∀ x0 x1 x2, Nm.l_sc_ip (σ := σ) C x0 x1 x2 = Fd C Nm.prog (nm [115, 99, 95, 105, 112]) [x0, x1, x2] := fun _ _ _ => (Fd_sc_ip h _ _ _).symm
  unfold plP ptB ipI
  simp only [e]
  rw [← e]; rfl

/-- **Small terms**: the terms of the array go in for the loose variables. -/
theorem sc_ip_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {q0 n : Nat} {v : Nat → Expr} (hV : ∀ m g, R m g → Arr m g.D q0 n v) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (k e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → k < 65520 → k + 1 ≤ NM.rng E → E.looseBVarsBounded (k + n) = true →
      wp (Nm.l_sc_ip p.C (nw e) (qq q0 k) (kk k)) (Ans p R φ N g (ins v n E k)) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g k e E hA he hk hr hb
    rw [sc_ip_eq hctx]
    refine plP_wp (q := qq q0) (lv := 0) hY hS hR hφ (ins_hom v n) (bd_dn n) (fun k => ?_) (ptB_ok hY.dm ?_ ?_) ⟨?_, ?_⟩ rfl hA he hk hr hb (M := 2 ^ 32) (hA.inv.rows.lt32 he)
    · unfold qq; rw [show (4 : W) = nw 4 from rfl, nw_add]; congr 1
    · intro s g k e E h x hA hk he hb _ hw hr
      unfold ipI
      refine wp_ite (fun c => ?_) fun c => wp_popS ?_
      · obtain ⟨i, rfl⟩ := hw.t.1 c
        simp only [NM.rng] at hr; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
        obtain ⟨-, h1, h2⟩ := hA.inv.rdBvar hY.dm he
        obtain ⟨y, h3, h4⟩ := (hV _ _ hA.r).get hY.dm (k := k) (by omega) hb (by omega) h1
        refine wp_ev h2 (wp_ev h3 (wp_pure ⟨_, rfl, g, y, rfl, ?_, hA, Up.refl _⟩))
        rw [ins_bvar (by omega) hb]; exact h4
      · refine wp_callN (Q' := Ans p R φ N g (ins v n E k)) hA.clk (fun hc => ?_) fun w s' _ h => wp_pure ⟨w, rfl, h⟩
        exact (ih s.dec.clock hc s.dec g k e E ⟨hA.inv, hA.r, hA.ffi, Nat.le_refl _⟩ he hk hr hb).imp (fun w s' h => h.le (Nat.le_of_lt hc)) fun _ _ _ x => x
    · intro s g k e E h x hA hk he hb _ hw hr
      exact wp_pure ⟨_, rfl, g, e, rfl, by rw [ins_self hr]; exact he, hA, Up.refl _⟩
    · intro s g k e i y tl K hA he hi hk hb
      simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
      obtain ⟨-, h1, h2⟩ := hA.inv.rdBvar hY.dm he
      obtain ⟨y, h3, h4⟩ := (hV _ _ hA.r).get hY.dm (k := k) (by omega) hb (by omega) h1
      refine wp_pos rfl (wp_ev h2 (wp_ev h3 (wp_pure ⟨g, y, rfl, ?_, hA, Up.refl _⟩)))
      rw [ins_bvar (by omega) hb]; exact h4
    · intro s t x K Q ht h
      exact wp_neg ht h
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_ip_wp
