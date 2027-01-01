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
  PM.upd (fun m => st64 C m (nw κ.cn) (n + nw 1))
    (PM.upd (fun m => st64 C m (n <<< (4 : Nat)) w1)
      (PM.upd (fun m => st64 C m (n <<< (4 : Nat) + nw 8) w2)
        (PM.upd (fun m => st64 C m (nw 214748366848 + n <<< (4 : Nat)) 0)
          (PM.upd (fun m => st64 C m (nw 214748366848 + n <<< (4 : Nat) + nw 8) 0)
            (PM.ev (fun s => ld64 C s.mem (nw κ.sl)) fun v =>
              (if v ≤ n then (growP C κ).call (fun _ => PM.pure (SR.norm x)) PM.throw else PM.pure (SR.norm x)).seqS
                fun x => PM.pure (SR.retv (x.getD i 0)))))))

theorem fin_wp {p : Pm} {X : MlS → W → St σ → Prop} (hY : Hyp p X) {κ : Kd} {g : Gs} {nx : Nat} (hi : κ.In g nx) {s s0 : St σ} (h : Inv p s0.mem g) (hf0 : s.ffi = s0.ffi) (hf : DropOk s0.ffi relName)
    {j v : Nat} (hj : j < 2 ^ 27) (hv : v % 2 ^ 26 = nx - κ.lo) (hv2 : v < 2 ^ 32) (hm : s.mem = w32 s0.mem (κ.T + 4 * j) (nw v)) (hx : nx < κ.lo + 8388592)
    {a b c t rg i : Nat} {E : Nat → Expr} {x : List W} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (ht : t < 2 ^ 8) (hr : Rd g.D g.A nx t a b c (E nx)) (hg : rg = NM.rng (E nx)) (hv3 : κ = kN ↔ (E nx).hasFvar = true)
    (hxi : x.getD i 0 = nw nx) {w1 w2 : W} (e1 : w1 = nw (a + 2 ^ 32 * b)) (e2 : w2 = nw (c + 2 ^ 32 * t + 2 ^ 48 * rg)) :
    wp (finP p.C κ (nw nx) w1 w2 i x) (retQ (MkN p s0 g E)) X s := by
  have hC := hY.dm
  obtain ⟨t8, t1, t2, h8, h1, h2, l8, l1, l2, c8, c1, c2, n1, n2, n3, o1, o2⟩ := hi.ok.facts
  obtain ⟨-, x1, x2, -, -⟩ := h.nxt hi
  have hrg : rg < 2 ^ 16 := by have := NM.rng_le (E nx); omega
  subst e1 e2
  unfold finP
  rw [nw_shl (by omega), nw_add, nw_add, nw_add, nw_add]
  refine wp_upd (st64_nw hC _ c8 c1 (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) ?_))))
  refine wp_ev (ld64_nw hC l8 l1 (by omega)) ?_
  generalize hM : upd1 (upd1 (upd1 (upd1 (upd1 s.mem (nw κ.cn) (nw (nx + 1))) (nw (2 ^ 4 * nx)) (nw (a + 2 ^ 32 * b))) (nw (2 ^ 4 * nx + 8)) (nw (c + 2 ^ 32 * t + 2 ^ 48 * rg))) (nw (214748366848 + 2 ^ 4 * nx)) 0) (nw (214748366848 + 2 ^ 4 * nx + 8)) 0 = M
  have hM' : ∀ k, k < 2 ^ 64 → M (nw k) = if k = 214748366848 + 2 ^ 4 * nx + 8 then 0 else if k = 214748366848 + 2 ^ 4 * nx then 0 else if k = 2 ^ 4 * nx + 8 then nw (c + 2 ^ 32 * t + 2 ^ 48 * rg) else if k = 2 ^ 4 * nx then nw (a + 2 ^ 32 * b) else
      if k = κ.cn then nw (nx + 1) else s.mem (nw k) := fun k hk => by
    rw [← hM, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk]
  have off : ∀ k, k < 2 ^ 64 → k ≠ κ.cn → k ≠ 16 * nx → k ≠ 16 * nx + 8 → k ≠ col nx → k ≠ col nx + 8 → M (nw k) = s.mem (nw k) := fun k k1 k2 k3 k4 k5 k6 => by
    unfold col at k5 k6
    rw [hM' k k1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right k2]
  have hT : ∀ q, q < 2 ^ 27 → rd M (κ.T + 4 * q) = rd s.mem (κ.T + 4 * q) := fun q hq => rd_congr (by omega) (off _ (by omega) (by omega) (by omega) (by omega) (by unfold col; omega) (by unfold col; omega))
  obtain ⟨i1, q1⟩ := h.push (m' := M) hY.fr hC (n := nx) (e := E nx) (j := j) (v := v) (T := κ.T) (cn := κ.cn) (lo := κ.lo) (a := a) (b := b) (c := c) (t := t) (rg := rg)
    (sk' := if κ = kK then g.sk + 1 else g.sk) (sn' := if κ = kK then g.sn else g.sn + 1)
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
    hj hv (by rw [hT j hj, hm, rd_self _ (by omega), nw64 (by omega), Nat.mod_eq_of_lt hv2])
    (fun q q1 q2 => by rw [hT q q2, hm, rd_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)])
    (fun k k1 k2 k3 k4 k5 k6 k7 => by rw [off k k1 k3 k4 k5 k6 k7, hm, w32_ne _ (by omega) k1 (by omega)])
  have hin : κ.In { g with D := put g.D nx (E nx), sk := if κ = kK then g.sk + 1 else g.sk, sn := if κ = kK then g.sn else g.sn + 1 } (nx + 1) := by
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

/-- One slot is looked at. -/
noncomputable def appB (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0)) fun v =>
    PM.popS List.tail
      ((if v = 0 then PM.pure (SR.brk (v :: x)) else PM.pure (SR.norm (v :: x))).seqS fun x =>
        (if (x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)).getD 0 0 < nw 16777216 then
              PM.ev (fun s => ld64 C s.mem (((x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)).getD 0 0 + nw κ.lo) <<< (4 : Nat))) fun v =>
                if v = x.getD 5 0 then
                  PM.ev (fun s => ld8 C s.mem (((x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)).getD 0 0 + nw κ.lo) <<< (4 : Nat) + nw 12)) fun v =>
                    if v = nw 4 then PM.pure (SR.retv (((x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)).getD 0 0 + nw κ.lo) <<< (4 : Nat) >>> (4 : Nat)))
                    else PM.pure (SR.norm (x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)))
                else PM.pure (SR.norm (x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)))
            else PM.pure (SR.norm (x.set 0 (x.getD 0 0 ^^^ x.getD 1 0)))).seqS (appN C κ))

/-- It is not there: it is made. -/
noncomputable def appE (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem (nw κ.cn)) fun v =>
    if nw (κ.lo + 8388592) ≤ v then PM.throw (nm [69, 114, 114]) 11
    else
      PM.upd (fun x_1 => st32 C x_1 (x.getD 1 0) (x.getD 0 0 ||| v - nw κ.lo))
        (PM.ev (fun x_1 => ld64 C x_1.mem (x.getD 5 0 <<< (4 : Nat) + nw 8)) fun v_1 =>
          PM.ev (fun x_1 => ld64 C x_1.mem (x.getD 6 0 <<< (4 : Nat) + nw 8)) fun v_2 =>
            PM.popS (fun vs => vs.tail.tail.tail.tail)
              ((if v_1 >>> (32 : Nat) &&& nw 255 = nw 4 then PM.pure (SR.norm ((v_1 &&& nw 4294967295) :: v_2 :: v_1 :: v :: x))
                  else PM.pure (SR.norm (x.getD 5 0 :: v_2 :: v_1 :: v :: x))).seqS
                fun x =>
                PM.popS List.tail
                  ((if x.getD 2 0 >>> (48 : Nat) < x.getD 1 0 >>> (48 : Nat) then PM.pure (SR.norm (x.getD 1 0 >>> (48 : Nat) :: x))
                      else PM.pure (SR.norm (x.getD 2 0 >>> (48 : Nat) :: x))).seqS
                    fun x => finP C κ (x.getD 4 0) (x.getD 9 0) (x.getD 1 0 ||| nw 4 <<< (32 : Nat) ||| x.getD 0 0 <<< (48 : Nat)) 4 x)))

/-- The table is searched. -/
noncomputable def appL (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem (nw κ.sh)) fun v =>
    if BitVec.toNat v < 64 then
      PM.popS (fun vs => vs.tail.tail.tail)
        ((PM.while (fun _ _ => some 1) (appB C κ)
              ((x.getD 1 0 * 11400714819323198485 &&& 63) <<< (26 : Nat) ::
                (nw κ.T + (x.getD 1 0 * 11400714819323198485) >>> BitVec.toNat v <<< (2 : Nat)) :: x.getD 1 0 * 11400714819323198485 :: x)).seqS (appE C κ))
    else PM.fault

/-- The text of `sk_app` and `sn_app`. -/
noncomputable def appP (C : Ctx) (κ : Kd) (a0 a1 : W) : PM σ W :=
  ((if a0 < a1 then PM.pure (SR.norm [a1, a0 ||| a1 <<< (32 : Nat), a0, a1]) else PM.pure (SR.norm [a0, a0 ||| a1 <<< (32 : Nat), a0, a1])).seqS
        fun x =>
        PM.ev (fun s => ld64 C s.mem ((x.set 0 ((x.getD 0 0 + nw 1) <<< (4 : Nat))).getD 0 0)) fun v =>
          (if v = x.getD 1 0 then
                PM.ev (fun s => ld8 C s.mem ((x.set 0 ((x.getD 0 0 + nw 1) <<< (4 : Nat))).getD 0 0 + nw 12)) fun y =>
                  if y = nw 4 then
                    PM.ev (fun s => ld64 C s.mem (nw κ.cn)) fun y =>
                      if (x.set 0 ((x.getD 0 0 + nw 1) <<< (4 : Nat))).getD 0 0 >>> (4 : Nat) < y then
                        if nw κ.lo < (x.set 0 ((x.getD 0 0 + nw 1) <<< (4 : Nat))).getD 0 0 >>> (4 : Nat) then
                          PM.pure (SR.retv ((x.set 0 ((x.getD 0 0 + nw 1) <<< (4 : Nat))).getD 0 0 >>> (4 : Nat)))
                        else PM.pure (SR.norm (x.set 0 ((x.getD 0 0 + nw 1) <<< (4 : Nat))))
                      else PM.pure (SR.norm (x.set 0 ((x.getD 0 0 + nw 1) <<< (4 : Nat))))
                  else PM.pure (SR.norm (x.set 0 ((x.getD 0 0 + nw 1) <<< (4 : Nat))))
              else PM.pure (SR.norm (x.set 0 ((x.getD 0 0 + nw 1) <<< (4 : Nat))))).seqS (appL C κ)).retS

theorem sk_app_eq (C : Ctx) (a b : W) : Nm.l_sk_app (σ := σ) C a b = appP C kK a b := rfl
theorem sn_app_eq (C : Ctx) (a b : W) : Nm.l_sn_app (σ := σ) C a b = appP C kN a b := rfl

/-- A term of the range by its number. -/
theorem Inv.look {p : Pm} {m : W → W} {g : Gs} {κ : Kd} {nx n : Nat} (h : Inv p m g) (hi : κ.In g nx) (h1 : κ.lo < n) (h2 : n < nx) :
    ∃ e a b c t rg, g.D n = some e ∧ Rng n ∧ Rw m n a b c t 0 rg ∧ Rd g.D g.A n t a b c e := by
  obtain ⟨-, -, -, q, -⟩ := h.nxt hi
  obtain ⟨e, he⟩ := q n h1 h2
  obtain ⟨a, b, c, t, fl, rg, w, r, -, -, f⟩ := h.rows.row n e he
  have := hi.ok.facts
  obtain rfl := f (by omega)
  exact ⟨e, a, b, c, t, rg, he, h.rows.Rng he, w, r⟩

theorem app_wp {p : Pm} {X : MlS → W → St σ → Prop} (hY : Hyp p X) {κ : Kd} {g : Gs} {nx : Nat} (hi : κ.In g nx) {s : St σ} (h : Inv p s.mem g) (hf : DropOk s.ffi relName)
    {a b : Nat} {F Y : Expr} (ha : g.D a = some F) (hb : g.D b = some Y) (han : a < nx) (hbn : b < nx) (hv : κ = kN ↔ (Expr.app F Y).hasFvar = true) :
    wp (appP p.C κ (nw a) (nw b)) (Mk p s g (.app F Y)) X s := by
  have hC := hY.dm
  obtain ⟨t8, t1, t2, h8, h1, h2, l8, l1, l2, c8, c1, c2, n1, n2, n3, o1, o2⟩ := hi.ok.facts
  obtain ⟨e1, x1, x2, -, -⟩ := h.nxt hi
  have ra := (h.rows.Rng ha).ad; have rb := (h.rows.Rng hb).ad
  obtain ⟨bits, b1, b2, b3, b4⟩ := (h.hsh hi).ex
  have hp : 2 ^ bits ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) b2
  -- a row that has these parts is the application
  have hit : ∀ n, κ.lo < n → n < nx → s.mem (nw (16 * n)) = nw (a + 2 ^ 32 * b) → ld8 p.C s.mem (nw (16 * n + 12)) = some (nw 4) → g.D n = some (.app F Y) := fun n q1 q2 q3 q4 => by
    obtain ⟨e, a', b', c', t', rg', r1, r2, r3, r4⟩ := h.look hi q1 q2
    have k1 := r3.rd1 hC r2
    have k2 := r3.rdT hC r2
    rw [sh4 r2.ad.1] at k1
    rw [show (12 : W) = nw 12 from rfl, sh4' r2.ad.1] at k2
    rw [ld64_nw hC (by omega) r2.ad.2.1 (by have := r2.ad; omega), q3] at k1
    obtain ⟨rfl, rfl⟩ := pair_inj ra.1 rb.1 r3.a r3.b (Option.some.inj k1)
    obtain rfl := (nw_iff (by omega) (by have := r3.t; omega)).1 (Option.some.inj (q4.symm.trans k2))
    rw [r1, r4.app_inv ha hb]
  unfold appP
  rw [pair_or ra.1 rb.1]
  generalize hk0 : nw (a + 2 ^ 32 * b) = k0
  refine wp_retS (wp_seqM (fun vs s' => ∃ y, (y = a ∨ y = b) ∧ vs = [nw y, k0, nw a, nw b] ∧ s = s') ?_ ?_)
  · exact wp_ite (fun _ => wp_pure ⟨b, .inr rfl, rfl, rfl⟩) fun _ => wp_pure ⟨a, .inl rfl, rfl, rfl⟩
  rintro _ _ ⟨y, hy, rfl, rfl⟩
  have hy1 : y < nx := by rcases hy with rfl | rfl <;> assumption
  have hy2 : y < 2 ^ 32 ∧ 2 ^ 30 ≤ 16 * y ∧ 16 * y + 16 < 335007449088 := by rcases hy with rfl | rfl <;> assumption
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, nw_add]
  rw [nw_shl (by omega), nw_shr (by omega), show 2 ^ 4 * (y + 1) = 16 * (y + 1) by omega, show 16 * (y + 1) / 2 ^ 4 = y + 1 by omega]
  refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_seqI (fun vs s' => vs = [nw (16 * (y + 1)), k0, nw a, nw b] ∧ s = s') ?_ ?_)
  · refine wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    obtain ⟨v8, hv8⟩ : ∃ v, ld8 p.C s.mem (nw (16 * (y + 1) + 12)) = some v := ⟨_, ld8_nw hC (by omega) (by omega)⟩
    rw [nw_add]
    refine wp_ev hv8 (wp_ite (fun q2 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    refine wp_ev (ld64_nw hC c8 c1 (by omega)) ?_
    rw [e1]
    refine wp_ite (fun q3 => wp_ite (fun q4 => wp_pure ?_) fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩
    exact MkN.same h (hit _ ((nw_lt (by omega) (by omega)).1 q4) ((nw_lt (by omega) (by omega)).1 q3) (q1.trans hk0.symm) (by rw [hv8, q2])) rfl rfl
  rintro _ _ ⟨rfl, rfl⟩
  generalize nw (16 * (y + 1)) = yy
  unfold appL
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ev (ld64_nw hC h8 h1 (by omega)) ?_
  rw [b3, nw64 (by omega), ite_eq_left (by omega)]
  generalize k0 * 11400714819323198485 = hs
  obtain ⟨j0, hj0, ej0⟩ := slot_ix κ.T (by omega) hs (bits := bits) (by omega) b2
  rw [ej0]
  refine wp_popS (wp_seqS ?_)
  refine wp_while (fun vs s' => ∃ j, j < 2 ^ bits ∧ vs = [(hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, yy, k0, nw a, nw b] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨j0, hj0, rfl, rfl, rfl⟩
  rintro _ ⟨m1, c1', f1⟩ ⟨j, hj, rfl, hm1, hf1⟩
  obtain rfl : m1 = s.mem := hm1
  refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
  unfold appB
  simp only [List.getD_cons_zero, List.getD_cons_succ, St.dec]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun h0 => wp_pure ?_)))
  · -- it is not there
    show wp (appE p.C κ [(hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, yy, k0, nw a, nw b]) _ X _
    have h63 := Nat.mod_lt hs.toNat (show 0 < 64 by decide)
    unfold appE
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_ev (ld64_nw hC c8 c1 (by omega)) ?_
    rw [e1]
    generalize hbd : κ.lo + 8388592 = bd
    refine wp_ite (fun _ => wp_throw (hY.ex' h hf _ rfl hf1)) fun hx => ?_
    have hx : nx < κ.lo + 8388592 := by
      by_cases c : nx < κ.lo + 8388592
      · exact c
      · exact absurd ((nw_le (by omega) (by omega)).2 (by omega)) hx
    rw [nw_sub (by omega) (by omega), tag_val _ (by omega), sh4' ra.1, sh4' rb.1]
    refine wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) ?_
    obtain ⟨aa, ab, ac, at', afl, arg, aw, ar, aq, -⟩ := h.rows.row a _ ha
    obtain ⟨ba, bb, bc, bt, bfl, brg, bw, br, bq, -⟩ := h.rows.row b _ hb
    have ea : w32 s.mem (κ.T + 4 * j) (nw (nx - κ.lo + 2 ^ 26 * (hs.toNat % 64))) (nw (16 * a + 8)) = nw (ac + 2 ^ 32 * at' + 2 ^ 40 * afl + 2 ^ 48 * arg) := by
      have := h.rows.Rng ha; unfold Rng at this
      rw [w32_ne _ (by omega) (by omega) (by omega)]; exact nw_eq aw.w2
    have eb : w32 s.mem (κ.T + 4 * j) (nw (nx - κ.lo + 2 ^ 26 * (hs.toNat % 64))) (nw (16 * b + 8)) = nw (bc + 2 ^ 32 * bt + 2 ^ 40 * bfl + 2 ^ 48 * brg) := by
      have := h.rows.Rng hb; unfold Rng at this
      rw [w32_ne _ (by omega) (by omega) (by omega)]; exact nw_eq bw.w2
    refine wp_ev ((ld64_nw hC (by omega) (by omega) (by omega)).trans (congrArg some ea)) (wp_ev ((ld64_nw hC (by omega) (by omega) (by omega)).trans (congrArg some eb)) ?_)
    obtain ⟨p1, p2, p3⟩ := w2_parts aw.c aw.t aw.fl aw.rg
    obtain ⟨-, -, p6⟩ := w2_parts bw.c bw.t bw.fl bw.rg
    rw [p1, p2]
    generalize hwa : nw (ac + 2 ^ 32 * at' + 2 ^ 40 * afl + 2 ^ 48 * arg) = wa at p3
    generalize hwb : nw (bc + 2 ^ 32 * bt + 2 ^ 40 * bfl + 2 ^ 48 * brg) = wb at p6
    generalize hs1 : ({ mem := w32 s.mem (κ.T + 4 * j) (nw (nx - κ.lo + 2 ^ 26 * (hs.toNat % 64))), clock := _, ffi := _ } : St σ) = s1
    have m1 : s1.mem = w32 s.mem (κ.T + 4 * j) (nw (nx - κ.lo + 2 ^ 26 * (hs.toNat % 64))) := by rw [← hs1]
    have f1' : s1.ffi = s.ffi := by rw [← hs1]; exact hf1
    refine wp_popS (wp_seqM (fun vs s' => ∃ c, c < nx ∧ c < 2 ^ 32 ∧ g.D c = some F.getAppFn ∧ vs = [nw c, wb, wa, nw nx, (hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, yy, k0, nw a, nw b] ∧ s1 = s') ?_ ?_)
    · refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ⟨a, han, ra.1, ?_, rfl, rfl⟩
      · obtain rfl := (nw_iff (by have := aw.t; omega) (by omega)).1 q
        cases ar with
        | app _ _ q3 _ _ q6 => exact ⟨ac, by omega, aw.c, q3, rfl, rfl⟩
      · rw [ha]
        cases ar with
        | app => exact absurd rfl q
        | _ => rfl
    rintro _ _ ⟨c, d1, d2, d3, rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [p3, p6]
    refine wp_popS (wp_seqM (fun vs s' => vs = [nw (max arg brg), nw c, wb, wa, nw nx, (hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, yy, k0, nw a, nw b] ∧ s1 = s') ?_ ?_)
    · have := aw.rg; have := bw.rg
      refine wp_ite (fun q => wp_pure ⟨?_, rfl⟩) fun q => wp_pure ⟨?_, rfl⟩
      · rw [Nat.max_eq_right (Nat.le_of_lt ((nw_lt (by omega) (by omega)).1 q))]
      · rw [Nat.max_eq_left (by by_cases c : arg < brg; · exact absurd ((nw_lt (by omega) (by omega)).2 c) q
                                · omega)]
    rintro _ _ ⟨rfl, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have := aw.rg; have := bw.rg
    rw [pair_or d2 (by omega), w2_or d2 (by omega) (by omega)]
    refine (fin_wp (i := 4) (x := [nw (max arg brg), nw c, wb, wa, nw nx, (hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, yy, k0, nw a, nw b]) (t := 4) (rg := max arg brg) (E := fun _ => .app F Y) hY hi h f1' hf (j := j) (v := nx - κ.lo + 2 ^ 26 * (hs.toNat % 64)) (by omega) (by omega) (by omega) m1 hx ra.1 rb.1 d2 (by decide) (.app ha hb d3 han hbn d1) (by rw [aq, bq]; rfl) hv rfl hk0.symm rfl).imp (fun r s' hr => by cases r <;> first | exact hr | exact hr.elim) fun _ _ _ x => x
  · -- what the slot names
    refine wp_seqI (fun vs s' => ∃ z, vs = [z, (hs &&& 63) <<< (26 : Nat), nw (κ.T + 4 * j), hs, yy, k0, nw a, nw b] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
    · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero]
      generalize hz : nw (rd s.mem (κ.T + 4 * j)) ^^^ (hs &&& 63) <<< (26 : Nat) = z
      refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨z, rfl, rfl, hf1⟩
      have q := (BitVec.lt_def).1 q
      rw [nw64 (by decide)] at q
      have hd := tag_xor hs (rd_lt s.mem (κ.T + 4 * j)) (hz.trans (nw_self z).symm) (by omega)
      rcases b4 j hj with r | ⟨n, r1, r2, r3⟩
      · exact absurd (by rw [r]; rfl) h0
      have ez : z + nw κ.lo = nw n := by rw [← nw_self z, nw_add]; congr 1; omega
      rw [ez, nw_shl (by omega), nw_shr (by omega), nw_add, show 2 ^ 4 * n / 2 ^ 4 = n by omega, show 2 ^ 4 * n = 16 * n by omega]
      refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨z, rfl, rfl, hf1⟩)
      obtain ⟨v8, hv8⟩ : ∃ v, ld8 p.C s.mem (nw (16 * n + 12)) = some v := ⟨_, ld8_nw hC (by omega) (by omega)⟩
      refine wp_ev hv8 (wp_ite (fun q2 => wp_pure ?_) fun _ => wp_pure ⟨z, rfl, rfl, hf1⟩)
      exact MkN.same h (hit n r1 r2 (q1.trans hk0.symm) (by rw [hv8, q2])) rfl hf1
    · rintro _ ⟨m2, c2', f2⟩ ⟨z, rfl, hm2, hf2⟩
      obtain rfl : m2 = s.mem := hm2
      unfold appN
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, nw_add]
      refine wp_ev ((ld64_nw hC h8 h1 (by omega)).trans (congrArg some b3)) ?_
      rw [nw_sub (by omega) (by omega), show 64 - (64 - bits) = bits by omega, nw64 (by omega), ite_eq_left (by omega), nw_shl (by omega), nw_add]
      refine wp_ite (fun _ => wp_pure ⟨0, by omega, rfl, rfl, hf2⟩) fun q => wp_pure ⟨j + 1, ?_, by rw [show κ.T + 4 * j + 4 = κ.T + 4 * (j + 1) by omega]; rfl, rfl, hf2⟩
      by_cases c' : j + 1 = 2 ^ bits
      · exact absurd (by rw [← c']; congr 1; omega) q
      · omega
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.fin_wp
#print axioms ConPanqueque.Lift.Sh.app_wp
