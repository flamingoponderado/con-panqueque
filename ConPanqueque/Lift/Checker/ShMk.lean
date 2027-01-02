import ConPanqueque.Lift.Checker.ShHash

/-!
# a term is made or found

**`Mk`**: what every function that makes a term answers: the number of the term that was asked for.  **`fin_wp`**: the writes that make a term.
**`app_wp`**: an application.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type}

/-- **The answer is the number of the term `E`** (which for a variable depends on the number). -/
def MkN (p : Pm) (s : St σ) (g : Gs) (E : Nat → Expr) (w : W) (s' : St σ) : Prop :=
  ∃ g' n, w = nw n ∧ g'.D n = some (E n) ∧ Inv p s'.mem g' ∧ Stq s.mem s'.mem g g' ∧ s'.ffi = s.ffi

/-- The answer is the number of the term `e`. -/
abbrev Mk (p : Pm) (s : St σ) (g : Gs) (e : Expr) (w : W) (s' : St σ) : Prop := MkN p s g (fun _ => e) w s'

/-- What was there is the answer. -/
theorem MkN.same {p : Pm} {s s' : St σ} {g : Gs} {E : Nat → Expr} {n : Nat} (h : Inv p s.mem g) (hn : g.D n = some (E n)) (e : s'.mem = s.mem) (f : s'.ffi = s.ffi) : MkN p s g E (nw n) s' :=
  ⟨g, n, rfl, hn, by rw [e]; exact h, by rw [e]; exact Stq.refl _ _, f⟩

theorem pair_inj {a b a' b' : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (ha' : a' < 2 ^ 32) (hb' : b' < 2 ^ 32) (h : nw (a + 2 ^ 32 * b) = nw (a' + 2 ^ 32 * b')) : a = a' ∧ b = b' := by
  have := (nw_iff (by omega) (by omega)).1 h; omega

/-- Two halves in one word. -/
theorem pair_or {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : nw a ||| nw b <<< (32 : Nat) = nw (a + 2 ^ 32 * b) := by
  rw [nw_shl (by omega), nw_or ha (by omega)]

/-! ## The writes -/

/-- The end of the functions that make a term: the next number, the row, the cells; the table grows if it is time. -/
noncomputable def finP (C : Ctx) (κ : Kd) (n w1 w2 : W) (i : Nat) (x : List W) : PM σ SR :=
  PM.upd (fun m => st64 C m (nw κ.cn) (n + nw 16))
    (PM.upd (fun m => st64 C m n w1)
      (PM.upd (fun m => st64 C m (n + nw 8) w2)
        (PM.upd (fun m => st64 C m (nw 246960621568 + n) 0)
          (PM.upd (fun m => st64 C m (nw 246960621568 + n + nw 8) 0)
            (PM.ev (fun s => ld64 C s.mem (nw κ.sl)) fun v =>
              (if v ≤ n then (growP C κ).call (fun _ => PM.pure (SR.norm x)) PM.throw else PM.pure (SR.norm x)).seqS
                fun x => PM.pure (SR.retv (x.getD i 0)))))))

theorem fin_wp {p : Pm} {X : MlS → W → St σ → Prop} (hY : Hyp p X) {κ : Kd} {g : Gs} {nx : Nat} (hi : κ.In g nx) {s s0 : St σ} (h : Inv p s0.mem g) (hf0 : s.ffi = s0.ffi) (hf : DropOk s0.ffi relName)
    (hm : s.mem = s0.mem ∨ ∃ j, j < 2 ^ 27 ∧ s.mem = w32 s0.mem (κ.T + 4 * j) (nw nx)) (hx : nx < κ.lo + 134217472)
    {a b c t rg i : Nat} {E : Nat → Expr} {x : List W} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (ht : t < 2 ^ 8) (hr : Rd g.D g.A nx t a b c (E nx)) (hg : rg = NM.rng (E nx)) (hv3 : κ = kN ↔ (E nx).hasFvar = true)
    (hxi : x.getD i 0 = nw nx) {w1 w2 : W} (e1 : w1 = nw (a + 2 ^ 32 * b)) (e2 : w2 = nw (c + 2 ^ 32 * t + 2 ^ 48 * rg)) :
    wp (finP p.C κ (nw nx) w1 w2 i x) (retQ (MkN p s0 g E)) X s := by
  have hC := hY.dm
  obtain ⟨t8, t1, t2, h8, h1, h2, l8, l1, l2, c8, c1, c2, n1, n2, n3, o1, o2⟩ := hi.ok.facts
  obtain ⟨-, x1, x2, -, -, x3⟩ := h.nxt hi
  have hrg : rg < 2 ^ 16 := by have := NM.rng_le (E nx); omega
  subst e1 e2
  unfold finP
  rw [nw_add, nw_add, nw_add, nw_add]
  refine wp_upd (st64_nw hC _ c8 c1 (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) ?_))))
  refine wp_ev (ld64_nw hC l8 l1 (by omega)) ?_
  generalize hM : upd1 (upd1 (upd1 (upd1 (upd1 s.mem (nw κ.cn) (nw (nx + 16))) (nw nx) (nw (a + 2 ^ 32 * b))) (nw (nx + 8)) (nw (c + 2 ^ 32 * t + 2 ^ 48 * rg))) (nw (246960621568 + nx)) 0) (nw (246960621568 + nx + 8)) 0 = M
  have hM' : ∀ k, k < 2 ^ 64 → M (nw k) = if k = 246960621568 + nx + 8 then 0 else if k = 246960621568 + nx then 0 else if k = nx + 8 then nw (c + 2 ^ 32 * t + 2 ^ 48 * rg) else if k = nx then nw (a + 2 ^ 32 * b) else
      if k = κ.cn then nw (nx + 16) else s.mem (nw k) := fun k hk => by
    rw [← hM, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk]
  have hs0 : (∀ q, q < 2 ^ 27 → rd s.mem (κ.T + 4 * q) = rd s0.mem (κ.T + 4 * q) ∨ rd s.mem (κ.T + 4 * q) = nx) ∧ ∀ k, k < 2 ^ 64 → ¬ (κ.T ≤ k ∧ k < κ.T + 536870912) → s.mem (nw k) = s0.mem (nw k) := by
    rcases hm with hm | ⟨j, hj, hm⟩
    · rw [hm]; exact ⟨fun _ _ => .inl rfl, fun _ _ _ => rfl⟩
    · rw [hm]
      refine ⟨fun q hq => ?_, fun k k1 k2 => w32_ne _ (by omega) k1 (by omega)⟩
      by_cases c : q = j
      · subst c; right; rw [rd_self _ (by omega), nw64 (by omega), Nat.mod_eq_of_lt (by omega)]
      · left; exact rd_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have off : ∀ k, k < 2 ^ 64 → k ≠ κ.cn → k ≠ nx → k ≠ nx + 8 → k ≠ col nx → k ≠ col nx + 8 → M (nw k) = s.mem (nw k) := fun k k1 k2 k3 k4 k5 k6 => by
    unfold col at k5 k6
    rw [hM' k k1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right k2]
  have hT : ∀ q, q < 2 ^ 27 → rd M (κ.T + 4 * q) = rd s.mem (κ.T + 4 * q) := fun q hq => rd_congr (by omega) (off _ (by omega) (by omega) (by omega) (by omega) (by unfold col; omega) (by unfold col; omega))
  obtain ⟨i1, q1⟩ := h.push (m' := M) hY.fr hC (n := nx) (e := E nx) (T := κ.T) (cn := κ.cn) (lo := κ.lo) (a := a) (b := b) (c := c) (t := t) (rg := rg)
    (sk' := if κ = kK then g.sk + 16 else g.sk) (sn' := if κ = kK then g.sn else g.sn + 16)
    (by
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [ite_eq_left rfl, ite_eq_left rfl]; refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩; simp only [kK] at hx; omega
      · right; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩; simp only [kN] at hx; omega)
    ⟨by rw [hM' _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), nw64 (by omega)],
      by rw [hM' _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), nw64 (by omega)]; omega, ha, hb, hc, ht, by decide, hrg⟩
    hr hg
    (by
      rw [← hv3]
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [kK] at hx
        exact ⟨fun c => by omega, fun c => absurd c (by decide)⟩
      · exact ⟨fun _ => rfl, fun _ => x1⟩)
    (by unfold col; rw [hM' _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)])
    (by unfold col; rw [hM' _ (by omega), ite_eq_left (by omega)])
    (by rw [hM' _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
    (fun q q2 => by rw [hT q q2]; exact hs0.1 q q2)
    (fun k k1 k2 k3 k4 k5 k6 k7 => by rw [off k k1 k3 k4 k5 k6 k7]; exact hs0.2 k k1 k2)
  have hin : κ.In { g with D := put g.D nx (E nx), sk := if κ = kK then g.sk + 16 else g.sk, sn := if κ = kK then g.sn else g.sn + 16 } (nx + 16) := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by simp⟩
    · exact .inr ⟨rfl, by simp [kK, kN]⟩
  suffices K : ∀ (v : W) (z : St σ), z.mem = M → z.ffi = s.ffi →
      wp ((if v ≤ nw nx then (growP p.C κ).call (fun _ => PM.pure (SR.norm x)) PM.throw else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.retv (x.getD i 0))) (retQ (MkN p s0 g E)) X z from K _ _ rfl rfl
  intro v z hz hzf
  refine wp_seqS (wp_ite (fun _ => wp_call ((grow_wp (s := z.dec) hY hin (by show Inv p z.mem _; rw [hz]; exact i1) (by show DropOk z.ffi _; rw [hzf, hf0]; exact hf)).imp ?_ fun _ _ _ x => wp_throw x)) fun _ => wp_pure ?_)
  · rintro _ s' ⟨f1, i2, q2⟩
    have q2 : Stq z.mem s'.mem _ _ := q2
    rw [hz] at q2
    refine wp_pure (wp_pure ?_)
    show MkN p s0 g E (x.getD i 0) s'
    rw [hxi]
    exact ⟨_, nx, rfl, put_self _ _ _, i2, q1.trans q2, f1.trans (hzf.trans hf0)⟩
  · refine wp_pure ?_
    show MkN p s0 g E (x.getD i 0) _
    rw [hxi]
    exact ⟨_, nx, rfl, put_self _ _ _, by rw [hz]; exact i1, by rw [hz]; exact q1, hzf.trans hf0⟩

theorem w2_or {c t rg : Nat} (hc : c < 2 ^ 32) (ht : t < 2 ^ 8) (hg : rg < 2 ^ 16) : nw (c + 2 ^ 32 * t) ||| nw rg <<< (48 : Nat) = nw (c + 2 ^ 32 * t + 2 ^ 48 * rg) := by
  rw [nw_shl (by omega), nw_or (by omega) (by omega)]

/-- The topmost 16 bits. -/
theorem nw_top {a : Nat} (ha : a < 2 ^ 64) : nw a &&& nw 18446462598732840960 = nw (2 ^ 48 * (a / 2 ^ 48)) := by
  have e : nw a &&& nw 18446462598732840960 = nw a >>> (48 : Nat) <<< (48 : Nat) := by
    have m : ∀ i : Fin 64, (nw 18446462598732840960).getLsbD i = decide (48 ≤ i.val) := by decide
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [BitVec.getLsbD_and, m ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases c : 48 ≤ i
    · rw [show 48 + (i - 48) = i by omega]; simp [hi, c, Nat.not_lt.2 c]
    · simp [c, Nat.lt_of_not_le c]
  rw [e, nw_shr ha, nw_shl (by omega)]

/-- The parts of the second word of a row. -/
theorem w2_parts {c t fl rg : Nat} (hc : c < 2 ^ 32) (ht : t < 2 ^ 8) (hf : fl < 2 ^ 8) (hg : rg < 2 ^ 16) :
    nw (c + 2 ^ 32 * t + 2 ^ 40 * fl + 2 ^ 48 * rg) >>> (32 : Nat) &&& nw 255 = nw t ∧ nw (c + 2 ^ 32 * t + 2 ^ 40 * fl + 2 ^ 48 * rg) &&& nw 4294967295 = nw c ∧
    nw (c + 2 ^ 32 * t + 2 ^ 40 * fl + 2 ^ 48 * rg) >>> (48 : Nat) = nw rg := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nw_shr (by omega)]
    refine (nw_and (k := 8) (by omega)).trans (congrArg nw ?_); omega
  · refine (nw_and (k := 32) (by omega)).trans (congrArg nw ?_); omega
  · rw [nw_shr (by omega)]; refine congrArg nw ?_; omega

/-! ## An application -/

theorem Rd.app_inv {D : Nat → Option Expr} {A : Atoms} {n a b c : Nat} {e F Y : Expr} (h : Rd D A n 4 a b c e) (ha : D a = some F) (hb : D b = some Y) : e = .app F Y := by
  cases h with
  | app h1 h2 _ _ _ _ => rw [ha] at h1; rw [hb] at h2; cases h1; cases h2; rfl

/-- The next slot. -/
noncomputable def appN (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem (nw κ.sh)) fun y =>
    if BitVec.toNat (nw 64 - y) < 64 then
      if (x.set 2 (x.getD 2 0 + nw 4)).getD 2 0 = nw κ.T + nw 4 <<< BitVec.toNat (nw 64 - y) then PM.pure (SR.norm ((x.set 2 (x.getD 2 0 + nw 4)).set 2 (nw κ.T)))
      else PM.pure (SR.norm (x.set 2 (x.getD 2 0 + nw 4)))
    else PM.fault

/-- The term in a slot is looked at. -/
noncomputable def appC (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem (x.getD 0 0)) fun v =>
    PM.popS List.tail
      ((if v = x.getD 3 0 then
          PM.ev (fun s => ld8 C s.mem (x.getD 0 0 + nw 12)) fun y =>
            if y = nw 4 then PM.pure (SR.retv (x.getD 0 0)) else PM.pure (SR.norm (x.getD 0 0 :: x))
        else PM.pure (SR.norm (x.getD 0 0 :: x))).seqS (appN C κ))

/-- One slot is looked at. -/
noncomputable def appB (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 0 0)) fun v =>
    PM.popS List.tail ((if v = 0 then PM.pure (SR.brk (v :: x)) else PM.pure (SR.norm (v :: x))).seqS (appC C κ))

/-- The row of an application with the number `n`, whose parts have the second words `v_1` and `v_2`; the first word is at `i`, behind it the first part. -/
noncomputable def appR (C : Ctx) (κ : Kd) (i : Nat) (v_1 v_2 n : W) (x : List W) : PM σ SR :=
  (if v_2 < v_1 then PM.pure (SR.norm (v_1 :: v_1 :: n :: x)) else PM.pure (SR.norm (v_2 :: v_1 :: n :: x))).seqS fun x =>
    (if x.getD 1 0 >>> (32 : Nat) &&& nw 255 = nw 4 then
        PM.pure (SR.norm ((x.set 0 (x.getD 0 0 &&& nw 18446462598732840960)).set 0 ((x.set 0 (x.getD 0 0 &&& nw 18446462598732840960)).getD 0 0 ||| x.getD 1 0 &&& nw 1099511627775)))
      else PM.pure (SR.norm ((x.set 0 (x.getD 0 0 &&& nw 18446462598732840960)).set 0 ((x.set 0 (x.getD 0 0 &&& nw 18446462598732840960)).getD 0 0 ||| x.getD (i + 4) 0 ||| nw 4 <<< (32 : Nat))))).seqS
      fun x => finP C κ (x.getD 2 0) (x.getD (i + 3) 0) (x.getD 0 0) 2 x

/-- The text of `sk_new` and `sn_new`. -/
noncomputable def newP (C : Ctx) (κ : Kd) (a0 a1 a2 a3 : W) : PM σ W :=
  if nw (κ.lo + 134217472) ≤ a0 then PM.throw (nm [69, 114, 114]) 22
  else
    PM.ev (fun x => ld64 C x.mem (a2 + nw 8)) fun v_1 =>
      PM.ev (fun x => ld64 C x.mem (a3 + nw 8)) fun v_2 => (appR C κ 0 v_1 v_2 a0 [a1, a2, a3]).retS

/-- It is not there: it is made. -/
noncomputable def appE (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem (nw κ.cn)) fun v =>
    if nw (κ.lo + 134217472) ≤ v then PM.throw (nm [69, 114, 114]) 22
    else
      PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) v)
        (PM.ev (fun x_1 => ld64 C x_1.mem (x.getD 3 0 + nw 8)) fun v_1 =>
          PM.ev (fun x_1 => ld64 C x_1.mem (x.getD 4 0 + nw 8)) fun v_2 =>
            PM.popS (fun vs => vs.tail.tail.tail) (appR C κ 2 v_1 v_2 v x))

/-- The text of `sk_appt` and `sn_appt`: the table is searched. -/
noncomputable def aptP (C : Ctx) (κ : Kd) (a0 a1 a2 : W) : PM σ W :=
  PM.ev (fun s => ld64 C s.mem (nw κ.sh)) fun v =>
    if BitVec.toNat v < 64 then
      ((PM.while (fun _ _ => some 1) (appB C κ)
            [nw κ.T + (a0 * 11400714819323198485) >>> BitVec.toNat v <<< (2 : Nat), a0 * 11400714819323198485, a0, a1, a2]).seqS (appE C κ)).retS
    else PM.fault

/-- The text of `sk_app` and `sn_app`. -/
noncomputable def appP (C : Ctx) (κ : Kd) (a0 a1 : W) : PM σ W :=
  ((if a0 < a1 then PM.pure (SR.norm [a1, a0 ||| a1 <<< (32 : Nat), a0, a1]) else PM.pure (SR.norm [a0, a0 ||| a1 <<< (32 : Nat), a0, a1])).seqS
        fun x =>
        PM.ev (fun s => ld64 C s.mem (nw κ.cn)) fun v =>
          if (x.set 0 (x.getD 0 0 + nw 16)).getD 0 0 = v then
            (newP C κ ((x.set 0 (x.getD 0 0 + nw 16)).getD 0 0) (x.getD 1 0) (x.getD 2 0) (x.getD 3 0)).call (fun w => PM.pure (SR.retv w)) PM.throw
          else
            PM.ev (fun s => ld64 C s.mem ((x.set 0 (x.getD 0 0 + nw 16)).getD 0 0)) fun v =>
              (if v = x.getD 1 0 then
                    PM.ev (fun s => ld8 C s.mem ((x.set 0 (x.getD 0 0 + nw 16)).getD 0 0 + nw 12)) fun y =>
                      if y = nw 4 then PM.pure (SR.retv ((x.set 0 (x.getD 0 0 + nw 16)).getD 0 0))
                      else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + nw 16)))
                  else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + nw 16)))).seqS
                fun x => (aptP C κ (x.getD 1 0) (x.getD 2 0) (x.getD 3 0)).call (fun w => PM.pure (SR.retv w)) PM.throw).retS

theorem sk_new_eq (C : Ctx) (n k a b : W) : Nm.l_sk_new (σ := σ) C n k a b = newP C kK n k a b := rfl
theorem sn_new_eq (C : Ctx) (n k a b : W) : Nm.l_sn_new (σ := σ) C n k a b = newP C kN n k a b := rfl
theorem sk_appt_eq (C : Ctx) (k a b : W) : Nm.l_sk_appt (σ := σ) C k a b = aptP C kK k a b := rfl
theorem sn_appt_eq (C : Ctx) (k a b : W) : Nm.l_sn_appt (σ := σ) C k a b = aptP C kN k a b := rfl
theorem sk_app_eq (C : Ctx) (a b : W) : Nm.l_sk_app (σ := σ) C a b = appP C kK a b := rfl
theorem sn_app_eq (C : Ctx) (a b : W) : Nm.l_sn_app (σ := σ) C a b = appP C kN a b := rfl

attribute [irreducible] newP aptP appP

/-- A term of the range by its number. -/
theorem Inv.look {p : Pm} {m : W → W} {g : Gs} {κ : Kd} {nx n : Nat} (h : Inv p m g) (hi : κ.In g nx) (h1 : κ.lo < n) (h2 : n < nx) (h3 : n % 16 = 0) :
    ∃ e a b c t rg, g.D n = some e ∧ Rng n ∧ Rw m n a b c t 0 rg ∧ Rd g.D g.A n t a b c e := by
  obtain ⟨-, -, -, q, -⟩ := h.nxt hi
  obtain ⟨e, he⟩ := q n h1 h2 h3
  obtain ⟨a, b, c, t, fl, rg, w, r, -, -, f⟩ := h.rows.row n e he
  have := hi.ok.facts
  obtain rfl := f (by omega)
  exact ⟨e, a, b, c, t, rg, he, h.rows.Rng he, w, r⟩

/-- A row of the range that has these parts is the application. -/
theorem Inv.hitR {p : Pm} (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {κ : Kd} {nx : Nat} (hi : κ.In g nx) {a b n : Nat} {F Y : Expr} (ha : g.D a = some F) (hb : g.D b = some Y) (q1 : κ.lo < n) (q2 : n < nx) (q0 : n % 16 = 0)
    (q3 : m (nw n) = nw (a + 2 ^ 32 * b)) (q4 : ld8 p.C m (nw (n + 12)) = some (nw 4)) : g.D n = some (.app F Y) := by
  have ra := (h.rows.Rng ha).ad; have rb := (h.rows.Rng hb).ad
  obtain ⟨e, a', b', c', t', rg', r1, r2, r3, r4⟩ := h.look hi q1 q2 q0
  have k2 := r3.rdT hC r2
  rw [show (12 : W) = nw 12 from rfl, nw_add] at k2
  rw [nw_eq r3.w1] at q3
  obtain ⟨rfl, rfl⟩ := pair_inj r3.a r3.b ra.1 rb.1 q3
  obtain rfl := (nw_iff (by omega) (by have := r3.t; omega)).1 (Option.some.inj (q4.symm.trans k2))
  rw [r1, r4.app_inv ha hb]

section
variable {p : Pm} {X : MlS → W → St σ → Prop} {κ : Kd} {g : Gs} {nx : Nat} {a b : Nat} {F Y : Expr}

/-- The row is written. -/
theorem appR_wp (hY : Hyp p X) (hi : κ.In g nx) {s s0 : St σ} (h : Inv p s0.mem g) (hf0 : s.ffi = s0.ffi) (hf : DropOk s0.ffi relName) (hm : s.mem = s0.mem ∨ ∃ j, j < 2 ^ 27 ∧ s.mem = w32 s0.mem (κ.T + 4 * j) (nw nx)) (hx : nx < κ.lo + 134217472)
    (ha : g.D a = some F) (hb : g.D b = some Y) (han : a < nx) (hbn : b < nx) (hv : κ = kN ↔ (Expr.app F Y).hasFvar = true) {i : Nat} {x : List W} (hxi : x.getD i 0 = nw (a + 2 ^ 32 * b)) (hxa : x.getD (i + 1) 0 = nw a) :
    wp (appR p.C κ i (s0.mem (nw (a + 8))) (s0.mem (nw (b + 8))) (nw nx) x) (retQ (Mk p s0 g (.app F Y))) X s := by
  have hC := hY.dm
  obtain ⟨e1, x1, x2, -, -, x3⟩ := h.nxt hi
  have := hi.ok.facts
  have ra := (h.rows.Rng ha).ad; have rb := (h.rows.Rng hb).ad
  obtain ⟨aa, ab, ac, at', afl, arg, aw, ar, aq, -⟩ := h.rows.row a _ ha
  obtain ⟨ba, bb, bc, bt, bfl, brg, bw, br, bq, -⟩ := h.rows.row b _ hb
  rw [nw_eq aw.w2, nw_eq bw.w2]
  have y1 := aw.c; have y2 := aw.t; have y3 := aw.fl; have y4 := aw.rg
  have z1 := bw.c; have z2 := bw.t; have z3 := bw.fl; have z4 := bw.rg
  obtain ⟨p1, -, -⟩ := w2_parts aw.c aw.t aw.fl aw.rg
  unfold appR
  have hA : ac + 2 ^ 32 * at' + 2 ^ 40 * afl + 2 ^ 48 * arg < 2 ^ 64 := by omega
  have hB : bc + 2 ^ 32 * bt + 2 ^ 40 * bfl + 2 ^ 48 * brg < 2 ^ 64 := by omega
  have p2 : nw (ac + 2 ^ 32 * at' + 2 ^ 40 * afl + 2 ^ 48 * arg) &&& nw 1099511627775 = nw (ac + 2 ^ 32 * at') := (nw_and (k := 40) hA).trans (congrArg nw (by omega))
  refine wp_seqM (fun vs s' => ∃ M, M < 2 ^ 64 ∧ M / 2 ^ 48 = max arg brg ∧ vs = nw M :: nw (ac + 2 ^ 32 * at' + 2 ^ 40 * afl + 2 ^ 48 * arg) :: nw nx :: x ∧ s = s') ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨_, hA, ?_, rfl, rfl⟩) fun q => wp_pure ⟨_, hB, ?_, rfl, rfl⟩ <;> rw [nw_lt hB hA] at q <;> omega
  rintro _ _ ⟨M, hM, hM2, rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
  rw [p1, p2, nw_top hM, hM2, hxa]
  refine wp_seqM (fun vs s' => ∃ c, c < nx ∧ c < 2 ^ 32 ∧ g.D c = some F.getAppFn ∧ vs = nw (c + 2 ^ 32 * 4 + 2 ^ 48 * max arg brg) :: nw (ac + 2 ^ 32 * at' + 2 ^ 40 * afl + 2 ^ 48 * arg) :: nw nx :: x ∧ s = s') ?_ ?_
  · refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨a, han, ra.1, ?_, ?_, rfl⟩
    · obtain rfl := (nw_iff (by omega) (by omega)).1 q
      cases ar with
      | app _ _ q3 _ _ q6 => exact ⟨ac, by omega, aw.c, q3, by rw [BitVec.or_comm, nw_or (k := 48) (by omega) (by omega)], rfl⟩
    · rw [ha]
      cases ar with
      | app => exact absurd rfl q
      | _ => rfl
    · rw [BitVec.or_assoc, pair_or ra.1 (by omega), BitVec.or_comm, nw_or (k := 48) (by omega) (by omega)]
  rintro _ _ ⟨c, d1, d2, d3, rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [hxi]
  exact (fin_wp (i := 2) (x := nw (c + 2 ^ 32 * 4 + 2 ^ 48 * max arg brg) :: nw (ac + 2 ^ 32 * at' + 2 ^ 40 * afl + 2 ^ 48 * arg) :: nw nx :: x) (t := 4) (rg := max arg brg) (E := fun _ => .app F Y) hY hi h hf0 hf hm hx ra.1 rb.1 d2 (by decide) (.app ha hb d3 han hbn d1) (by rw [aq, bq]; rfl) hv rfl rfl rfl).imp
    (fun r s' hr => by cases r <;> first | exact hr | exact hr.elim) fun _ _ _ x => x

theorem newA_wp (hY : Hyp p X) (hi : κ.In g nx) {s : St σ} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) (ha : g.D a = some F) (hb : g.D b = some Y) (han : a < nx) (hbn : b < nx) (hv : κ = kN ↔ (Expr.app F Y).hasFvar = true) :
    wp (newP p.C κ (nw nx) (nw (a + 2 ^ 32 * b)) (nw a) (nw b)) (Mk p s g (.app F Y)) X s := by
  have hC := hY.dm
  have x1 := (h.nxt hi).2.1
  have x2 := (h.nxt hi).2.2.1; have x3 := (h.nxt hi).2.2.2.2.2
  have := hi.ok.facts
  have ra := (h.rows.Rng ha).ad; have rb := (h.rows.Rng hb).ad
  unfold newP
  generalize hbd : κ.lo + 134217472 = bd
  refine wp_ite (fun _ => wp_throw (hY.ex _ _ g h hf)) fun hx => ?_
  have hx : nx < κ.lo + 134217472 := by
    by_cases c : nx < κ.lo + 134217472
    · exact c
    · exact absurd ((nw_le (by omega) (by omega)).2 (by omega)) hx
  rw [nw_add, nw_add]
  refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_retS ?_))
  exact appR_wp hY hi h rfl hf (.inl rfl) hx ha hb han hbn hv rfl rfl

theorem apt_wp (hY : Hyp p X) (hi : κ.In g nx) {s : St σ} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) (ha : g.D a = some F) (hb : g.D b = some Y) (han : a < nx) (hbn : b < nx) (hv : κ = kN ↔ (Expr.app F Y).hasFvar = true) :
    wp (aptP p.C κ (nw (a + 2 ^ 32 * b)) (nw a) (nw b)) (Mk p s g (.app F Y)) X s := by
  have hC := hY.dm
  obtain ⟨t8, t1, t2, h8, h1, h2, l8, l1, l2, c8, c1, c2, n1, n2, n3, o1, o2⟩ := hi.ok.facts
  obtain ⟨e1, x1, x2, -, -, x3⟩ := h.nxt hi
  have ra := (h.rows.Rng ha).ad; have rb := (h.rows.Rng hb).ad
  obtain ⟨bits, b1, b2, b3, b4⟩ := (h.hsh hi).ex
  have hp : 2 ^ bits ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) b2
  unfold aptP
  generalize hk0 : nw (a + 2 ^ 32 * b) = k0
  refine wp_ev (ld64_nw hC h8 h1 (by omega)) ?_
  rw [b3, nw64 (by omega), ite_eq_left (by omega)]
  generalize k0 * 11400714819323198485 = hs
  obtain ⟨j0, hj0, ej0⟩ := slot_ix κ.T (by omega) hs (bits := bits) (by omega) b2
  rw [ej0]
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s' => ∃ j, j < 2 ^ bits ∧ vs = [nw (κ.T + 4 * j), hs, k0, nw a, nw b] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨j0, hj0, rfl, rfl, rfl⟩
  rintro _ ⟨m1, c1', f1⟩ ⟨j, hj, rfl, hm1, hf1⟩
  obtain rfl : m1 = s.mem := hm1
  refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
  unfold appB
  simp only [List.getD_cons_zero, List.getD_cons_succ, St.dec]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun h0 => wp_pure ?_)))
  · -- it is not there
    show wp (appE p.C κ [nw (κ.T + 4 * j), hs, k0, nw a, nw b]) _ X _
    unfold appE
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ev (ld64_nw hC c8 c1 (by omega)) ?_
    rw [e1]
    generalize hbd : κ.lo + 134217472 = bd
    refine wp_ite (fun _ => wp_throw (hY.ex' h hf _ rfl hf1)) fun hx => ?_
    have hx : nx < κ.lo + 134217472 := by
      by_cases c : nx < κ.lo + 134217472
      · exact c
      · exact absurd ((nw_le (by omega) (by omega)).2 (by omega)) hx
    rw [nw_add, nw_add]
    refine wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) ?_
    have ea : ∀ {k : Nat} {e : Expr}, g.D k = some e → w32 s.mem (κ.T + 4 * j) (nw nx) (nw (k + 8)) = s.mem (nw (k + 8)) := fun {k e} hk => by
      have := h.rows.Rng hk; unfold Rng at this
      exact w32_ne _ (by omega) (by omega) (by omega)
    refine wp_ev ((ld64_nw hC (by omega) (by omega) (by omega)).trans (congrArg some (ea ha))) (wp_ev ((ld64_nw hC (by omega) (by omega) (by omega)).trans (congrArg some (ea hb))) (wp_popS ?_))
    refine (appR_wp hY hi h (s0 := s) ?_ hf (.inr ⟨j, by omega, ?_⟩) hx ha hb han hbn hv (i := 2) (x := [nw (κ.T + 4 * j), hs, k0, nw a, nw b]) hk0.symm rfl).imp (fun r s' hr => by cases r <;> first | exact hr | exact hr.elim) fun _ _ _ x => x
    · exact hf1
    · rfl
  · -- what the slot names
    obtain ⟨r1, r2⟩ := (b4 j hj).resolve_left fun r => h0 (by rw [r]; rfl)
    generalize rd s.mem (κ.T + 4 * j) = n at r1 r2 ⊢
    show wp (appC p.C κ [nw n, nw (κ.T + 4 * j), hs, k0, nw a, nw b]) _ X _
    unfold appC
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [nw_add]
    refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqI (fun vs s' => vs = [nw n, nw n, nw (κ.T + 4 * j), hs, k0, nw a, nw b] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_))
    · refine wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨rfl, rfl, hf1⟩
      obtain ⟨v8, hv8⟩ : ∃ v, ld8 p.C s.mem (nw (n + 12)) = some v := ⟨_, ld8_nw hC (by omega) (by omega)⟩
      refine wp_ev hv8 (wp_ite (fun q2 => wp_pure ?_) fun _ => wp_pure ⟨rfl, rfl, hf1⟩)
      exact MkN.same h (h.hitR hC hi ha hb r1 r2.1 r2.2 (q1.trans hk0.symm) (by rw [hv8, q2])) rfl hf1
    · rintro _ ⟨m2, c2', f2⟩ ⟨rfl, hm2, hf2⟩
      obtain rfl : m2 = s.mem := hm2
      unfold appN
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, nw_add]
      refine wp_ev ((ld64_nw hC h8 h1 (by omega)).trans (congrArg some b3)) ?_
      rw [nw_sub (by omega) (by omega), show 64 - (64 - bits) = bits by omega, nw64 (by omega), ite_eq_left (by omega), nw_shl (by omega), nw_add]
      refine wp_ite (fun _ => wp_pure ⟨0, by omega, rfl, rfl, hf2⟩) fun q => wp_pure ⟨j + 1, ?_, by rw [show κ.T + 4 * j + 4 = κ.T + 4 * (j + 1) by omega]; rfl, rfl, hf2⟩
      by_cases c' : j + 1 = 2 ^ bits
      · exact absurd (by rw [← c']; congr 1; omega) q
      · omega

/-- **An application**, one part of it of the range. -/
theorem app_wp (hY : Hyp p X) (hi : κ.In g nx) {s : St σ} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) (ha : g.D a = some F) (hb : g.D b = some Y) (han : a < nx) (hbn : b < nx) (hlo : κ.lo < a ∨ κ.lo < b)
    (hv : κ = kN ↔ (Expr.app F Y).hasFvar = true) : wp (appP p.C κ (nw a) (nw b)) (Mk p s g (.app F Y)) X s := by
  have hC := hY.dm
  obtain ⟨t8, t1, t2, h8, h1, h2, l8, l1, l2, c8, c1, c2, n1, n2, n3, o1, o2⟩ := hi.ok.facts
  obtain ⟨e1, x1, x2, -, -, x3⟩ := h.nxt hi
  have ra := (h.rows.Rng ha).ad; have rb := (h.rows.Rng hb).ad
  unfold appP
  rw [pair_or ra.1 rb.1]
  refine wp_retS (wp_seqM (fun vs s' => ∃ y, κ.lo < y ∧ y < nx ∧ y % 16 = 0 ∧ vs = [nw y, nw (a + 2 ^ 32 * b), nw a, nw b] ∧ s = s') ?_ ?_)
  · refine wp_ite (fun q => wp_pure ⟨b, ?_, hbn, rb.2.2.2, rfl, rfl⟩) fun q => wp_pure ⟨a, ?_, han, ra.2.2.2, rfl, rfl⟩ <;> rw [nw_lt (by omega) (by omega)] at q <;> omega
  rintro _ _ ⟨y, y1, y2, y3, rfl, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, nw_add]
  refine wp_ev (ld64_nw hC c8 c1 (by omega)) ?_
  rw [e1]
  refine wp_ite (fun q => wp_call ?_) fun q => ?_
  · rw [q]
    have w := newA_wp (s := s.dec) hY hi h hf ha hb han hbn hv
    exact w.imp (fun _ _ x => wp_pure x) fun _ _ _ x => wp_throw x
  have q : y + 16 < nx := by
    by_cases c : y + 16 = nx
    · exact absurd (by rw [c]) q
    · omega
  refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_seqI (fun vs s' => vs = [nw (y + 16), nw (a + 2 ^ 32 * b), nw a, nw b] ∧ s = s') ?_ ?_)
  · refine wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    obtain ⟨v8, hv8⟩ : ∃ v, ld8 p.C s.mem (nw ((y + 16) + 12)) = some v := ⟨_, ld8_nw hC (by omega) (by omega)⟩
    refine wp_ev hv8 (wp_ite (fun q2 => wp_pure ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    exact MkN.same h (h.hitR hC hi ha hb (by omega) q (by omega) q1 (by rw [hv8, q2])) rfl rfl
  rintro _ _ ⟨rfl, rfl⟩
  exact wp_call ((apt_wp (s := s.dec) hY hi h hf ha hb han hbn hv).imp (fun _ _ x => wp_pure x) fun _ _ _ x => wp_throw x)
end
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.fin_wp
#print axioms ConPanqueque.Lift.Sh.app_wp
