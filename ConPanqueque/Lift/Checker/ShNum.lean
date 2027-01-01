import ConPanqueque.Lift.Checker.ShGrp

/-!
# numbers and constants: the functions that call nothing of the group

`sc_num`, `sc_nn`, `sc_nbool`, `sc_isctor`, `sc_tick`, `sc_nop`, `sc_cval`, `sc_isop`.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-- The cell of a name. -/
theorem Cts.ldP (hT : Cts σ p) (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {k : Nat} {x : Name} (hk : (k, x) ∈ prms) (k8 : k % 8 = 0) (k1 : 2 ^ 30 ≤ k) (k2 : k < 2 ^ 37) :
    ∃ c, ld64 p.C m (nw k) = some (nw c) ∧ c < 2 ^ 27 ∧ g.A.name c = x := by
  obtain ⟨c, h1, h2, h3⟩ := hT.pr _ _ h _ hk
  exact ⟨c, by rw [ld64_nw hC k8 k1 (by omega), h1], h2, h3⟩

/-- **`sc_num`**: the value of a literal, or no number. -/
theorem sc_num_wp (hY : Hyp p X) (hT : Cts σ p) (hS : Svc σ p) {s : St σ} {g : Gs} (hA : Inv p s.mem g) {e : Nat} {E : Expr} (he : g.D e = some E) :
    wp (Nm.l_sc_num p.C (nw e)) (fun w s' => s' = s ∧ (w = nw 18446744073709551615 ∨ ∃ n, w = nw n ∧ n < 2 ^ 32 ∧ rawNatLit? E = some n)) X s := by
  have hC := hY.dm
  obtain ⟨ok, -⟩ := hS.ok _ _ hA
  obtain ⟨t, a, b, c, r, t1, a1, b1, -, r1, r2, r3, -⟩ := hA.dec hC he
  refine wp_ev r1 (wp_ite (fun q => wp_ev r2 (wp_pure ⟨rfl, .inr ?_⟩)) fun _ => wp_retS (wp_seqS ?_))
  · obtain rfl := (tgt t1 (by decide)).1 q
    cases r; exact ⟨a, rfl, a1, rfl⟩
  have no : ∀ vs, wp (PM.pure (SR.norm vs)) (seqQ (fun _ => PM.pure (SR.retv 18446744073709551615)) (retQ fun w s' => s' = s ∧ (w = nw 18446744073709551615 ∨ ∃ n, w = nw n ∧ n < 2 ^ 32 ∧ rawNatLit? E = some n)) X) X s :=
    fun vs => wp_pure (wp_pure ⟨rfl, .inl rfl⟩)
  refine wp_ite (fun q => ?_) fun _ => no _
  obtain rfl := (tgt t1 (by decide)).1 q
  obtain ⟨z, z1, z2, z3⟩ := hT.ldP hC hA (k := 68719477256) (x := natZeroName) (by simp [prms]) (by decide) (by decide) (by decide)
  refine wp_ev r2 (wp_ev z1 (wp_ite (fun q => wp_ev r3 (wp_ite (fun q2 => wp_pure ⟨rfl, .inr ⟨0, rfl, by decide, ?_⟩⟩) fun _ => no _)) fun _ => no _))
  cases r with | const k1 l1 =>
  obtain rfl := (nw_iff (by omega) (by omega)).1 q
  obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 q2
  rw [z3, ok.lvls0]; rfl

/-- **`sc_nn`**: a literal is made. -/
theorem sc_nn_wp (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {n : Nat} (hn : n < 2 ^ 64) :
    wp (Nm.l_sc_nn p.C (nw n)) (Ans p R φ N g (.lit (.natVal n))) X s := by
  refine wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (hφ.same hA.ffi))) fun q => wp_retS ?_
  have h : n < 2 ^ 32 := by have := mt (nw_le (a := 4294967296) (by decide) hn).2 q; omega
  exact wp_mk hR hA (mkNat_wp hY hS hA.dec.inv (hφ.same hA.dec.ffi) h) fun w s' h => wp_pure h

/-- **`sc_nbool`**: a truth value is made. -/
theorem sc_nbool_wp (hY : Hyp p X) (hS : Svc σ p) (hT : Cts σ p) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) (P : Prop) [Decidable P] :
    wp (Nm.l_sc_nbool p.C (if P then 1 else 0)) (Ans p R φ N g (.const (if P then boolTrueName else boolFalseName) [])) X s := by
  have hC := hY.dm
  obtain ⟨ok, -⟩ := hS.ok _ _ hA.inv
  obtain ⟨f, f1, f2, f3⟩ := hT.ldP hC hA.inv (k := 68719477392) (x := boolFalseName) (by simp [prms]) (by decide) (by decide) (by decide)
  obtain ⟨t, t1, t2, t3⟩ := hT.ldP hC hA.inv (k := 68719477384) (x := boolTrueName) (by simp [prms]) (by decide) (by decide) (by decide)
  have fin : ∀ c x, c < 2 ^ 27 → g.A.name c = x → wp (PM.call (Nm.l_sc_mk p.C 3 (nw c) 0 0) (fun w => PM.pure (SR.retv w)) PM.throw) (retQ (Ans p R φ N g (.const x []))) X s := fun c x h1 h2 => by
    have := mkConst_wp hY hS hA.dec.inv (hφ.same hA.dec.ffi) h1 ok.nls (by decide)
    rw [h2, ok.lvls0] at this
    exact wp_mk hR hA this fun w s' h => wp_pure h
  refine wp_ev f1 (wp_retS (wp_seqS ?_))
  by_cases c : P
  · rw [ite_eq_left c, ite_eq_left c]; exact wp_neg (by decide) (wp_ev t1 (wp_pure (fin t _ t2 t3)))
  · rw [ite_eq_right c, ite_eq_right c]; exact wp_pos rfl (wp_pure (fin f _ f2 f3))

/-- **`sc_isctor`**. -/
theorem sc_isctor_wp (hY : Hyp p X) (hT : Cts σ p) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) :
    wp (Nm.l_sc_isctor p.C (nw e)) (fun w s' => At p R φ N s' g ∧ (w ≠ 0 → ∃ k us cv nP nF T, E.getAppFn = .const k us ∧ p.env.find? k = some (.ctorInfo cv nP nF T))) X s := by
  have hC := hY.dm
  refine wp_retS (wp_callN hA.clk (fun _ => sc_hd_wp hY hA.dec he) ?_)
  rintro _ _ hcl ⟨rfl, h, rfl, hh⟩
  obtain ⟨t, a, b, c, r, t1, a1, b1, -, r1, r2, r3, -⟩ := hA.dec.inv.dec hC hh
  refine wp_ev r1 (wp_ite (fun _ => wp_pure ⟨hA.dec, fun q => absurd rfl q⟩) fun q => ?_)
  obtain rfl := (tgt t1 (by decide)).1 (Classical.not_not.1 q)
  generalize hf : E.getAppFn = F at hh r
  cases r with | const k1 l1 =>
  obtain ⟨Rl, row⟩ := hT.row
  obtain ⟨w, hw⟩ := row _ _ hA.inv a k1
  refine wp_ev r2 (wp_ev hw.ix (wp_ev hw.kd (wp_pure ⟨hA.dec, fun q => ?_⟩)))
  have q : kindOf (p.env.find? (g.A.name a)) = 5 := by
    by_cases c : nw (kindOf (p.env.find? (g.A.name a))) = (5 : W)
    · refine (nw_iff ?_ (by decide)).1 c
      unfold kindOf; split <;> decide
    · exact absurd (ite_eq_right c) q
  cases hi : p.env.find? (g.A.name a) with
  | none => rw [hi] at q; exact absurd q (by decide)
  | some ci =>
    rw [hi] at q
    cases ci with
    | ctorInfo cv nP nF T => exact ⟨_, _, cv, nP, nF, T, rfl, hi⟩
    | _ => exact absurd (show _ = 5 from q) (by show ¬ (_ : Nat) = 5; simp [kindOf])

/-- The two numbers of an operation, and its result. -/
def NopQ (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (c : Name) (x y : Nat) (w : W) (s' : St σ) : Prop := ∃ r, natOpResult c x y = some r ∧ Ans p R φ N g r w s'

/-- The names of the operations, as they are numbered. -/
def nops : List Name := [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, natDivName, natModName, natGcdName, natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName]

theorem nops_mem : ∀ k, k < 14 → nops.getD k default ∈ Rules.natBinOpNames := by decide

theorem land_lt {x y : Nat} (hx : x < 2 ^ 32) : x &&& y < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left hx

/-! ## `sc_nop` -/

/-- A step that is for another operation. -/
theorem stage_skip {x : List W} {v w : W} {m : PM σ SR} {K : List W → PM σ SR} {Q : SR → St σ → Prop} {s : St σ} (h : x.getD 1 0 = v) (c : v ≠ w) (hK : wp (K x) Q X s) :
    wp ((if x.getD 1 0 = w then m else PM.pure (SR.norm x)).seqS K) Q X s := by
  rw [ite_eq_right (by rw [h]; exact c)]; exact wp_seqS (wp_pure hK)

theorem stage_do {x : List W} {v w : W} {m : PM σ SR} {K : List W → PM σ SR} {Q : SR → St σ → Prop} {s : St σ} (h : x.getD 1 0 = v) (c : v = w) (hK : wp m (seqQ K Q X) X s) :
    wp ((if x.getD 1 0 = w then m else PM.pure (SR.norm x)).seqS K) Q X s := by
  rw [ite_eq_left (by rw [h]; exact c)]; exact wp_seqS hK

/-- The end: the number in the first place. -/
theorem nop_fin (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {c : Name} {x y r : Nat} {a b d : W} (hr : r < 2 ^ 64) (h : natOpResult c x y = some (.lit (.natVal r))) :
    wp ((PM.call (Nm.l_sc_nn p.C (nw r)) (fun w => PM.pure (SR.norm [w, a, b, d])) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0))) (retQ (NopQ p R φ N g c x y)) X s :=
  wp_seqS (wp_callN hA.clk (fun _ => sc_nn_wp hY hS hR hφ hA.dec hr) fun _ _ _ q => wp_pure (wp_pure ⟨_, h, q⟩))

theorem nw_land {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : nw x &&& nw y = nw (x &&& y) := by
  apply nw_eq; rw [BitVec.toNat_and, nw64 (by omega), nw64 (by omega)]
theorem nw_lor {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : nw x ||| nw y = nw (x ||| y) := by
  apply nw_eq; rw [BitVec.toNat_or, nw64 (by omega), nw64 (by omega)]
theorem nw_lxor {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : nw x ^^^ nw y = nw (x ^^^ y) := by
  apply nw_eq; rw [BitVec.toNat_xor, nw64 (by omega), nw64 (by omega)]
theorem nw_mul {x y : Nat} : nw x * nw y = nw (x * y) := by unfold nw; rw [BitVec.ofNat_mul]
theorem mul64 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)) (by decide)

/-- **`sc_nop`**: an operation on two numbers. -/
theorem sc_nop_wp (hY : Hyp p X) (hS : Svc σ p) (hT : Cts σ p) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {k x y : Nat} (hk : k < 14) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    wp (Nm.l_sc_nop p.C (nw k) (nw x) (nw y)) (NopQ p R φ N g (nops.getD k default) x y) X s := by
  have hC := hY.dm
  have F := @nop_fin σ p R φ N X hY hS hR hφ
  have B := @sc_nbool_wp σ p R φ
  have dm : ∀ {s : St σ} {x y : Nat}, At p R φ N s g → x < 2 ^ 32 → y < 2 ^ 32 → y ≠ 0 → ∀ {k : W → PM σ SR} {Q : SR → St σ → Prop}, (∀ s', At p R φ N s' g → ld64 p.C s'.mem (149253259264 + 32) = some (nw (x % y)) → wp (k (nw (x / y))) Q X s') →
      wp (PM.call (Nm.l_nat_divmod p.C (nw x) (nw y)) k PM.throw) Q X s := fun hA hx hy y0 _ _ h =>
    wp_callN hA.clk (fun _ => hT.dm X _ g _ _ hY hA.inv hx (by omega) hy) fun w s' hc ⟨h1, h2, h3, h4, h5⟩ => by
      rw [h1]; exact h s' ⟨h3, hR _ _ _ _ hA.r h4, by rw [h5]; exact hA.ffi, hc⟩ (by rw [← h2]; exact ld64_nw hC (k := 149253259296) (by decide) (by decide) (by decide))
  have y0 : nw y = 0 ↔ y = 0 := nw_iff (b := 0) (by omega) (by decide)
  refine wp_retS (wp_seqS ?_)
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  · refine wp_pos rfl (wp_pure ?_)
    iterate 13 refine stage_skip (v := nw 0) rfl (by decide) ?_
    rw [nw_add]; exact F hA (by omega) rfl
  · refine wp_neg (by decide) (wp_pure ?_)
    refine stage_do (v := nw 1) rfl rfl (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_)
    · iterate 12 refine stage_skip (v := nw 1) rfl (by decide) ?_
      have q := (nw_lt (by omega) (by omega)).1 q
      have := F hA (c := natSubName) (x := x) (y := y) (r := x - y) (a := nw 1) (b := nw x) (d := nw y) (by omega) rfl
      rw [← nw_sub (by omega) (by omega)] at this; exact this
    · iterate 12 refine stage_skip (v := nw 1) rfl (by decide) ?_
      have q := mt (nw_lt (by omega) (by omega)).2 q
      exact F hA (c := natSubName) (r := 0) (by omega) (by rw [show 0 = x - y by omega]; rfl)
  · refine wp_neg (by decide) (wp_pure ?_)
    refine stage_skip (v := nw 2) rfl (by decide) ?_
    refine stage_do (v := nw 2) rfl rfl (wp_pure ?_)
    iterate 11 refine stage_skip (v := nw 2) rfl (by decide) ?_
    have := F hA (c := natMulName) (x := x) (y := y) (r := x * y) (a := nw 2) (b := nw x) (d := nw y) (mul64 hx hy) rfl
    rw [← nw_mul] at this; exact this
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 2 refine stage_skip (v := nw 3) rfl (by decide) ?_
    have fin : ∀ {s1 : St σ} {r : Nat} {d : W}, At p R φ N s1 g → r < 2 ^ 64 → r = x ^ y ∨ 2 ^ 32 ≤ r → wp ((PM.call (Nm.l_sc_nn p.C (nw r)) (fun w => PM.pure (SR.norm [w, nw 3, nw x, d])) PM.throw).seqS fun x => PM.pure (SR.retv (x.getD 0 0))) (retQ (NopQ p R φ N g natPowName x y)) X s1 := by
      rintro s1 r d h1 h2 (rfl | h3)
      · exact F h1 h2 rfl
      · refine wp_seqS (wp_callN (Q' := fun _ _ => False) h1.clk (fun _ => wp_pos ((nw_le (a := 4294967296) (by decide) h2).2 h3) (wp_throw (hY.ex _ _ g h1.inv (hφ.same h1.ffi)))) fun _ _ _ q => q.elim)
    refine stage_do (v := nw 3) rfl rfl (wp_while (fun vs s' => ∃ r y', vs = [nw r, nw 3, nw x, nw y'] ∧ r < 2 ^ 32 ∧ y' < 2 ^ 32 ∧ r * x ^ y' = x ^ y ∧ (x ≤ 1 → r = 1) ∧ At p R φ N s' g) ?_ ⟨1, y, rfl, by decide, hy, Nat.one_mul _, fun _ => rfl, hA⟩)
    rintro _ s2 ⟨r, y', rfl, r1, y1, e1, e2, h2⟩
    refine ⟨nw y', rfl, fun q => ?_, fun q => wp_seqS ?_⟩
    · have q := (nw_iff (b := 0) (by omega) (by decide)).1 q
      iterate 10 refine stage_skip (v := nw 3) rfl (by decide) ?_
      refine fin h2 (by omega) (.inl ?_)
      rw [← e1, q, Nat.pow_zero, Nat.mul_one]
    have q : y' ≠ 0 := fun c => q (by rw [c]; rfl)
    have m1 := mul64 r1 hx
    have e3 : r * x * x ^ (y' - 1) = x ^ y := by rw [← e1, Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one, show y' - 1 + 1 = y' by omega]
    show wp (if (4294967296 : W) ≤ nw r * nw x then PM.pure (SR.brk [nw r * nw x, nw 3, nw x, nw y']) else PM.pure (SR.norm [nw r * nw x, nw 3, nw x, nw y'])) _ _ _
    rw [nw_mul]
    refine wp_ite (fun q2 => wp_pure ?_) fun q2 => wp_pure ?_
    · iterate 10 refine stage_skip (v := nw 3) rfl (by decide) ?_
      exact fin h2.dec m1 (.inr ((nw_le (a := 4294967296) (by decide) m1).1 q2))
    have q2 := mt (nw_le (a := 4294967296) (by decide) m1).2 q2
    have e4 : nw y' - 1 = nw (y' - 1) := nw_sub (b := 1) (by omega) (by omega)
    show wp (if nw x ≤ (1 : W) then PM.pure (SR.brk [nw (r * x), nw 3, nw x, nw y' - 1]) else PM.pure (SR.norm [nw (r * x), nw 3, nw x, nw y' - 1])) _ _ _
    rw [e4]
    refine wp_ite (fun q3 => wp_pure ?_) fun q3 => wp_pure ?_
    · iterate 10 refine stage_skip (v := nw 3) rfl (by decide) ?_
      refine fin h2.dec m1 (.inl ?_)
      have q3 := (nw_le (b := 1) (by omega) (by decide)).1 q3
      obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · rw [← e1, Nat.zero_pow (by omega)]
      · rw [← e1, Nat.one_pow]
    · have q3 := mt (nw_le (b := 1) (by omega) (by decide)).2 q3
      exact ⟨r * x, y' - 1, rfl, by omega, by omega, e3, fun c => absurd c q3, h2.dec⟩
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 3 refine stage_skip (v := nw 4) rfl (by decide) ?_
    refine stage_do (v := nw 4) rfl rfl (wp_seqS (wp_callN hA.clk (fun _ => sc_nbool_wp hY hS hT hR hφ hA.dec (nw x = nw y)) fun w s' hc q => wp_pure (wp_pure ⟨_, ?_, q⟩)))
    simp only [nw_iff (show x < 2 ^ 64 by omega) (show y < 2 ^ 64 by omega)]; rfl
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 4 refine stage_skip (v := nw 5) rfl (by decide) ?_
    refine stage_do (v := nw 5) rfl rfl (wp_seqS (wp_callN hA.clk (fun _ => sc_nbool_wp hY hS hT hR hφ hA.dec (nw x ≤ nw y)) fun w s' hc q => wp_pure (wp_pure ⟨_, ?_, q⟩)))
    simp only [nw_le (show x < 2 ^ 64 by omega) (show y < 2 ^ 64 by omega)]; rfl
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 5 refine stage_skip (v := nw 6) rfl (by decide) ?_
    refine stage_do (v := nw 6) rfl rfl (wp_ite (fun q => wp_pure ?_) fun q => dm hA hx hy (mt y0.2 q) fun s1 h1 _ => wp_pure ?_)
    · iterate 7 refine stage_skip (v := nw 6) rfl (by decide) ?_
      obtain rfl := y0.1 q
      exact F hA (c := natDivName) (r := 0) (by omega) (by have : natOpResult natDivName x 0 = some (.lit (.natVal (x / 0))) := rfl; rw [Nat.div_zero] at this; exact this)
    · iterate 7 refine stage_skip (v := nw 6) rfl (by decide) ?_
      exact F h1 (c := natDivName) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) rfl
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 6 refine stage_skip (v := nw 7) rfl (by decide) ?_
    refine stage_do (v := nw 7) rfl rfl (wp_ite (fun q => wp_pure ?_) fun q => wp_seqS (dm hA hx hy (mt y0.2 q) fun s1 h1 h2 => wp_pure (wp_ev h2 (wp_pure ?_))))
    · iterate 6 refine stage_skip (v := nw 7) rfl (by decide) ?_
      obtain rfl := y0.1 q
      exact F hA (c := natModName) (r := x) (by omega) (by have : natOpResult natModName x 0 = some (.lit (.natVal (x % 0))) := rfl; rw [Nat.mod_zero] at this; exact this)
    · iterate 6 refine stage_skip (v := nw 7) rfl (by decide) ?_
      exact F h1 (c := natModName) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)) rfl
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 7 refine stage_skip (v := nw 8) rfl (by decide) ?_
    refine stage_do (v := nw 8) rfl rfl (wp_seqS (wp_while (fun vs s' => ∃ x' y', vs = [nw 0, nw 8, nw x', nw y'] ∧ x' < 2 ^ 32 ∧ y' < 2 ^ 32 ∧ Nat.gcd x' y' = Nat.gcd x y ∧ At p R φ N s' g) ?_ ⟨x, y, rfl, hx, hy, rfl, hA⟩))
    rintro _ s2 ⟨x', y', rfl, x1, y1, e1, h2⟩
    refine ⟨nw y', rfl, fun q => wp_pure ?_, fun q => wp_seqS (dm h2.dec x1 y1 (fun c => q (by rw [c]; rfl)) fun s1 h1 h3 => wp_pure (wp_ev h3 (wp_pure ⟨y', x' % y', rfl, y1, Nat.lt_of_le_of_lt (Nat.mod_le _ _) x1, ?_, h1⟩)))⟩
    · iterate 5 refine stage_skip (v := nw 8) rfl (by decide) ?_
      obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 q
      rw [Nat.gcd_zero_right] at e1
      exact F h2 (c := natGcdName) (r := x') (by omega) (by rw [e1]; rfl)
    · rw [← e1, Nat.gcd_comm y', ← Nat.gcd_rec, Nat.gcd_comm]
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 8 refine stage_skip (v := nw 9) rfl (by decide) ?_
    refine stage_do (v := nw 9) rfl rfl (wp_pure ?_)
    iterate 4 refine stage_skip (v := nw 9) rfl (by decide) ?_
    have := F hA (c := natLandName) (x := x) (y := y) (r := x &&& y) (a := nw 9) (b := nw x) (d := nw y) (by have := land_lt (y := y) hx; omega) rfl
    rw [← nw_land hx hy] at this; exact this
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 9 refine stage_skip (v := nw 10) rfl (by decide) ?_
    refine stage_do (v := nw 10) rfl rfl (wp_pure ?_)
    iterate 3 refine stage_skip (v := nw 10) rfl (by decide) ?_
    have := F hA (c := natLorName) (x := x) (y := y) (r := x ||| y) (a := nw 10) (b := nw x) (d := nw y) (by have := Nat.or_lt_two_pow hx hy; omega) rfl
    rw [← nw_lor hx hy] at this; exact this
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 10 refine stage_skip (v := nw 11) rfl (by decide) ?_
    refine stage_do (v := nw 11) rfl rfl (wp_pure ?_)
    iterate 2 refine stage_skip (v := nw 11) rfl (by decide) ?_
    have := F hA (c := natXorName) (x := x) (y := y) (r := x ^^^ y) (a := nw 11) (b := nw x) (d := nw y) (by have := Nat.xor_lt_two_pow hx hy; omega) rfl
    rw [← nw_lxor hx hy] at this; exact this
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 11 refine stage_skip (v := nw 12) rfl (by decide) ?_
    refine stage_do (v := nw 12) rfl rfl (wp_ite (fun q => wp_pure ?_) fun q => wp_ite (fun _ => wp_throw (hY.ex _ _ g hA.inv (hφ.same hA.ffi))) fun q2 => ?_)
    · refine stage_skip (v := nw 12) rfl (by decide) ?_
      obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 q
      exact F hA (c := natShiftLeftName) (r := 0) (by omega) (by have : natOpResult natShiftLeftName 0 y = some (.lit (.natVal (0 <<< y))) := rfl; rw [Nat.zero_shiftLeft] at this; exact this)
    · have q2 := mt (nw_le (a := 32) (by decide) (by omega)).2 q2
      have l1 : x * 2 ^ y < 2 ^ 64 := Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_right (Nat.two_pow_pos y)).2 hx) (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
      refine wp_pos (by show (nw y).toNat < 64; rw [nw64 (by omega)]; omega) (wp_pure ?_)
      refine stage_skip (v := nw 12) rfl (by decide) ?_
      have := F hA (c := natShiftLeftName) (x := x) (y := y) (r := 2 ^ y * x) (a := nw 12) (b := nw x) (d := nw y) (by rw [Nat.mul_comm]; exact l1) (by rw [Nat.mul_comm, ← Nat.shiftLeft_eq]; rfl)
      rw [← nw_shl l1] at this
      show wp ((PM.call (Nm.l_sc_nn p.C (nw x <<< (nw y).toNat)) _ _).seqS _) _ _ _
      rw [nw64 (show y < 2 ^ 64 by omega)]; exact this
  · refine wp_neg (by decide) (wp_pure ?_)
    iterate 12 refine stage_skip (v := nw 13) rfl (by decide) ?_
    refine stage_do (v := nw 13) rfl rfl (wp_ite (fun q => ?_) fun q => wp_pure ?_)
    · have q := (nw_lt (b := 32) (by omega) (by decide)).1 q
      refine wp_pos (by show (nw y).toNat < 64; rw [nw64 (by omega)]; omega) (wp_pure ?_)
      have := F hA (c := natShiftRightName) (x := x) (y := y) (r := x / 2 ^ y) (a := nw 13) (b := nw x) (d := nw y) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (by rw [← Nat.shiftRight_eq_div_pow]; rfl)
      rw [← nw_shr (by omega)] at this
      show wp ((PM.call (Nm.l_sc_nn p.C (nw x >>> (nw y).toNat)) _ _).seqS _) _ _ _
      rw [nw64 (show y < 2 ^ 64 by omega)]; exact this
    · have q := mt (nw_lt (b := 32) (by omega) (by decide)).2 q
      refine F hA (c := natShiftRightName) (r := 0) (by omega) ?_
      have : x >>> y = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [← this]; rfl

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_nop_wp
