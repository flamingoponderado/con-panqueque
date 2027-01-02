import ConPanqueque.Lift.Checker.ShPush

/-!
# the hash tables of the terms made on the way

The closed terms and those with a free variable have the same functions with other constants: **`Kd`** holds the constants, and the texts are stated once.
**`clr_wp`**: a table emptied.  **`grow_wp`**: a table made anew with twice the slots.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

theorem upd_nw (m : W → W) {a b : Nat} (v : W) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : upd1 m (nw a) v (nw b) = if b = a then v else m (nw b) := by
  by_cases h : b = a
  · subst h; rw [upd1_self, ite_eq_left rfl]
  · rw [upd1_ne _ _ (nw_ne hb ha h), ite_eq_right h]

theorem nw_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) : nw a - nw b = nw (a - b) := by
  apply nw_eq; rw [BitVec.toNat_sub, nw64 ha, nw64 (by omega)]; omega

theorem rd_zero {m : W → W} {k : Nat} (h : m (nw (k - k % 8)) = 0) (h4 : k % 4 = 0) : rd m k = 0 := by
  unfold rd
  by_cases c : k % 8 = 0
  · rw [c, Nat.sub_zero] at h; rw [ite_eq_left c, h]; rfl
  · rw [show k % 8 = 4 by omega] at h; rw [ite_eq_right c, h]; rfl

/-! ## Slots and their words -/

/-- The home slot of a hash. -/
theorem slot_ix (T : Nat) (hT : T + 536870912 < 2 ^ 64) (h : W) {bits : Nat} (b1 : 1 ≤ bits) (b2 : bits ≤ 27) : ∃ j, j < 2 ^ bits ∧ nw T + h >>> (64 - bits) <<< (2 : Nat) = nw (T + 4 * j) := by
  have hp : 2 ^ bits ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) b2
  have hj : h.toNat / 2 ^ (64 - bits) < 2 ^ bits := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show bits + (64 - bits) = 64 by omega]; exact h.isLt
  refine ⟨h.toNat / 2 ^ (64 - bits), hj, ?_⟩
  rw [← nw_self h, nw_shr h.isLt, nw64 h.isLt, nw_shl (by omega), nw_add]

/-- The constants of a range: its table, the cells with the shift, the number at which it grows, the next number; the number before its first. -/
structure Kd where
  T : Nat
  sh : Nat
  sl : Nat
  cn : Nat
  lo : Nat
  deriving DecidableEq

def kK : Kd := ⟨244813135872, 68720001152, 68720001160, 68720001144, 4026531840⟩
def kN : Kd := ⟨243739394048, 68720001088, 68720001096, 68720001080, 4160749568⟩

/-- One of the two. -/
def Kd.Ok (κ : Kd) : Prop := κ = kK ∨ κ = kN

theorem Kd.Ok.facts {κ : Kd} (h : κ.Ok) : κ.T % 8 = 0 ∧ 243739394048 ≤ κ.T ∧ κ.T + 536870912 ≤ 245350006784 ∧ κ.sh % 8 = 0 ∧ 2 ^ 30 ≤ κ.sh ∧ κ.sh < 68720001168 ∧ κ.sl % 8 = 0 ∧ 2 ^ 30 ≤ κ.sl ∧ κ.sl < 68720001168 ∧
    κ.cn % 8 = 0 ∧ 2 ^ 30 ≤ κ.cn ∧ κ.cn < 68720001168 ∧ κ.sh ≠ κ.sl ∧ κ.sh ≠ κ.cn ∧ κ.sl ≠ κ.cn ∧ 4026531840 ≤ κ.lo ∧ κ.lo ≤ 4160749568 ∧ 68720001024 ≤ κ.sh ∧ 68720001024 ≤ κ.sl ∧ 68720001024 ≤ κ.cn ∧ κ.lo % 16 = 0 := by
  rcases h with rfl | rfl <;> decide

/-- The next number of the range. -/
def Kd.In (κ : Kd) (g : Gs) (nx : Nat) : Prop := (κ = kK ∧ nx = g.sk) ∨ (κ = kN ∧ nx = g.sn)

theorem Kd.In.ok {κ : Kd} {g : Gs} {nx : Nat} (h : κ.In g nx) : κ.Ok := h.imp And.left And.left

section
variable {p : Pm} {m m' : W → W} {g : Gs} {κ : Kd} {nx : Nat}

theorem Inv.hsh (h : Inv p m g) (hi : κ.In g nx) : Hsh m κ.T κ.lo nx κ.sh := by
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.hk
  · exact h.hn

theorem Inv.nxt (h : Inv p m g) (hi : κ.In g nx) : m (nw κ.cn) = nw nx ∧ κ.lo < nx ∧ nx ≤ κ.lo + 134217728 ∧ (∀ n, κ.lo < n → n < nx → n % 16 = 0 → ∃ e, g.D n = some e) ∧ (κ = kK → p.B ≤ N1) ∧ nx % 16 = 0 := by
  have h1 := h.rows.hB; have h2 := h.rows.hk; have h3 := h.rows.hn; have h4 := h.rows.al.2
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h.nk, h2.1, h2.2, fun n q1 q2 q3 => Option.ne_none_iff_exists'.mp (h.rows.all2 n q1 q2 q3), fun _ => h1.2, h4.2.1⟩
  · exact ⟨h.nn, h3.1, h3.2, fun n q1 q2 q3 => Option.ne_none_iff_exists'.mp (h.rows.all3 n q1 q2 q3), fun _ => h1.2, h4.2.2⟩

/-- One hash table changes. -/
theorem Inv.hash1 (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) (hi : κ.In g nx) (e : ∀ k, k < 2 ^ 64 → ¬ (κ.T ≤ k ∧ k < κ.T + 536870912) → k ≠ κ.sh → k ≠ κ.sl → m' (nw k) = m (nw k))
    (hk : Hsh m' κ.T κ.lo nx κ.sh) : Inv p m' g ∧ Stq m m' g g := by
  have hs : Stq m m' g g := Stq.of_eq h fun k k1 k2 => e k k1 (by unfold Par col at k2; rcases hi.ok with rfl | rfl <;> simp only [kK, kN] <;> omega) (by unfold Par col at k2; rcases hi.ok with rfl | rfl <;> simp only [kK, kN] <;> omega)
    (by unfold Par col at k2; rcases hi.ok with rfl | rfl <;> simp only [kK, kN] <;> omega)
  refine ⟨?_, hs⟩
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [kK] at e hk
    refine h.hash hP hC (fun k k1 k2 => ?_) hk (h.hn.congr (Nat.le_refl _) (by decide) (e _ (by decide) (by decide) (by decide) (by decide)) fun j h1 h2 => e j (by omega) (by omega) (by omega) (by omega)) (h.gch.congr fun j h1 h2 => e j (by omega) (by omega) (by omega) (by omega)) (h.lch.congr fun j h1 h2 => e j (by omega) (by omega) (by omega) (by omega))
    unfold HsW at k2; exact e k k1 (by omega) (by omega) (by omega)
  · simp only [kN] at e hk
    refine h.hash hP hC (fun k k1 k2 => ?_) (h.hk.congr (Nat.le_refl _) (by decide) (e _ (by decide) (by decide) (by decide) (by decide)) fun j h1 h2 => e j (by omega) (by omega) (by omega) (by omega)) hk (h.gch.congr fun j h1 h2 => e j (by omega) (by omega) (by omega) (by omega)) (h.lch.congr fun j h1 h2 => e j (by omega) (by omega) (by omega) (by omega))
    unfold HsW at k2; exact e k k1 (by omega) (by omega) (by omega)

/-- A slot is given a number. -/
theorem Hsh.set {T lo nx sh j v : Nat} (h : Hsh m T lo nx sh) (hlo : lo < v) (hn : v < nx) (h16 : v % 16 = 0) (e1 : m' (nw sh) = m (nw sh)) (ej : rd m' (T + 4 * j) = v)
    (e : ∀ i, i ≠ j → i < 2 ^ 27 → rd m' (T + 4 * i) = rd m (T + 4 * i)) : Hsh m' T lo nx sh := by
  obtain ⟨bits, b1, b2, b3, b4⟩ := h.ex
  refine ⟨bits, b1, b2, by rw [e1]; exact b3, fun i hi => ?_⟩
  have hp : 2 ^ bits ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) b2
  by_cases c : i = j
  · subst c; rw [ej]; exact .inr ⟨hlo, hn, h16⟩
  · rw [e i c (by omega)]; exact b4 i hi
end

/-- **What every specification assumes**: the old invariant does not see the core's words, the memory is there, and the handler of errors asks for nothing but the invariant. -/
structure Hyp {σ : Type} (p : Pm) (X : MlS → W → St σ → Prop) : Prop where
  fr : Fr p.P
  dm : Dm p.C
  ex : ∀ e (s : St σ) g, Inv p s.mem g → DropOk s.ffi relName → X (nm [69, 114, 114]) e s
  /-- what the old program throws (a store is full) is thrown on; the handler tells by the number, so it is not 0 -/
  cap : ∀ e (s : St σ), e ≠ 22 ∧ e ≠ 0 → X (nm [69, 114, 114]) e s

/-- The same, where the memory and the world are known to be another state's. -/
theorem Hyp.ex' {σ : Type} {p : Pm} {X : MlS → W → St σ → Prop} (hY : Hyp p X) {s : St σ} {g : Gs} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) {e : W} (z : St σ) (hz : z.mem = s.mem) (hzf : z.ffi = s.ffi) :
    X (nm [69, 114, 114]) e z := hY.ex _ z g (by rw [hz]; exact h) (by rw [hzf]; exact hf)

section
variable {σ : Type}

/-! ## A table emptied -/

/-- The text of `sk_clear` and `sn_clear`. -/
noncomputable def clrP (C : Ctx) (κ : Kd) (a0 : W) : PM σ W :=
  if BitVec.toNat a0 < 64 then
      ((PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
              (fun x =>
                PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0) 0)
                  (PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0 + 8) 0)
                    (PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0 + 16) 0)
                      (PM.upd (fun x_1 => st64 C x_1 (x.getD 1 0 + 24) 0)
                        (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 32))))))))
              [nw κ.T + (4 : W) <<< BitVec.toNat a0, nw κ.T, a0]).seqS
          fun x =>
          PM.upd (fun x_1 => st64 C x_1 (nw κ.sh) (64 - x.getD 2 0))
            (if BitVec.toNat (x.getD 2 0 + 2) < 64 then
              PM.upd (fun x_1 => st64 C x_1 (nw κ.sl) (nw κ.lo + (3 : W) <<< BitVec.toNat (x.getD 2 0 + 2)))
                (PM.pure (SR.retv 0))
            else PM.fault)).retS
    else PM.fault

theorem sk_clear_eq (C : Ctx) (a : W) : Nm.l_sk_clear (σ := σ) C a = clrP C kK a := rfl
theorem sn_clear_eq (C : Ctx) (a : W) : Nm.l_sn_clear (σ := σ) C a = clrP C kN a := rfl

/-- **An empty table** of `2 ^ bits` slots; everything else as it was. -/
structure Clr (κ : Kd) (bits : Nat) (m m' : W → W) : Prop where
  zero : ∀ j, j < 2 ^ bits → rd m' (κ.T + 4 * j) = 0
  sh : m' (nw κ.sh) = nw (64 - bits)
  off : ∀ k, k < 2 ^ 64 → ¬ (κ.T ≤ k ∧ k < κ.T + 536870912) → k ≠ κ.sh → k ≠ κ.sl → m' (nw k) = m (nw k)

theorem clr_wp {C : Ctx} (hC : Dm C) {κ : Kd} (hκ : κ.Ok) {X : MlS → W → St σ → Prop} {s : St σ} {bits : Nat} (b1 : 3 ≤ bits) (b2 : bits ≤ 27) :
    wp (clrP C κ (nw bits)) (fun _ s' => s'.ffi = s.ffi ∧ Clr κ bits s.mem s'.mem) X s := by
  obtain ⟨t8, t1, t2, h8, h1, h2, l8, l1, l2, -, -, -, n1, n2, n3, o1, o2⟩ := hκ.facts
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ bits = 8 * q := ⟨2 ^ (bits - 3), by rw [show bits = 3 + (bits - 3) by omega, Nat.pow_add]; simp⟩
  have hp : 2 ^ bits ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) b2
  have eb : (nw bits).toNat = bits := nw64 (by omega)
  unfold clrP
  rw [eb, ite_eq_left (by omega)]
  have e4 : nw κ.T + (4 : W) <<< bits = nw (κ.T + 32 * q) := by
    rw [show (4 : W) = nw 4 from rfl, nw_shl (by omega), nw_add, hq]; congr 1; omega
  rw [e4]
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s' => ∃ i, i ≤ q ∧ vs = [nw (κ.T + 32 * q), nw (κ.T + 32 * i), nw bits] ∧ s'.ffi = s.ffi ∧ (∀ k, k % 8 = 0 → κ.T ≤ k → k < κ.T + 32 * i → s'.mem (nw k) = 0) ∧
    ∀ k, k < 2 ^ 64 → ¬ (κ.T ≤ k ∧ k < κ.T + 536870912) → s'.mem (nw k) = s.mem (nw k)) ?_ ⟨0, Nat.zero_le _, rfl, rfl, fun k _ _ _ => by omega, fun _ _ _ => rfl⟩
  rintro vs s1 ⟨i, hi, rfl, hf, hz, ho⟩
  refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
  · have hi' : i = q := by
      by_cases c : i < q
      · rw [show ([nw (κ.T + 32 * q), nw (κ.T + 32 * i), nw bits].getD 1 0 : W) = nw (κ.T + 32 * i) from rfl, show ([nw (κ.T + 32 * q), nw (κ.T + 32 * i), nw bits].getD 0 0 : W) = nw (κ.T + 32 * q) from rfl, ite_eq_left ((nw_lt (by omega) (by omega)).2 (by omega))] at e
        exact absurd e (by decide)
      · omega
    subst hi'
    show wp (PM.upd (fun x_1 => st64 C x_1 (nw κ.sh) (64 - nw bits)) (if (nw bits + 2).toNat < 64 then PM.upd (fun x_1 => st64 C x_1 (nw κ.sl) (nw κ.lo + (3 : W) <<< (nw bits + 2).toNat)) (PM.pure (SR.retv 0)) else PM.fault)) _ _ _
    have e1 : (nw bits + 2).toNat = bits + 2 := by rw [show (2 : W) = nw 2 from rfl, nw_add, nw64 (by omega)]
    rw [e1, ite_eq_left (by omega)]
    refine wp_upd (st64_nw hC _ h8 h1 (by omega)) (wp_upd (st64_nw hC _ l8 l1 (by omega)) (wp_pure ⟨hf, ⟨fun j hj => rd_zero ?_ (by omega), ?_, fun k k1 k2 k3 k4 => ?_⟩⟩))
    · show upd1 (upd1 s1.mem _ _) _ _ _ = 0
      rw [upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega), upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega)]
      exact hz _ (by omega) (by omega) (by omega)
    · show upd1 (upd1 s1.mem _ _) _ _ _ = _
      rw [upd_nw _ _ (by omega) (by omega), ite_eq_right n1, upd_nw _ _ (by omega) (by omega), ite_eq_left rfl]
      rw [show (64 : W) = nw 64 from rfl, nw_sub (by omega) (by omega)]
    · show upd1 (upd1 s1.mem _ _) _ _ _ = _
      rw [upd_nw _ _ (by omega) (by omega), ite_eq_right k4, upd_nw _ _ (by omega) (by omega), ite_eq_right k3]
      exact ho k k1 k2
  · have hi' : i < q := by
      by_cases c : i < q
      · exact c
      · rw [show ([nw (κ.T + 32 * q), nw (κ.T + 32 * i), nw bits].getD 1 0 : W) = nw (κ.T + 32 * i) from rfl, show ([nw (κ.T + 32 * q), nw (κ.T + 32 * i), nw bits].getD 0 0 : W) = nw (κ.T + 32 * q) from rfl, ite_eq_right fun c' => c (by have := (nw_lt (by omega) (by omega)).1 c'; omega)] at e
        exact absurd rfl e
    show wp (PM.upd (fun x_1 => st64 C x_1 (nw (κ.T + 32 * i)) 0) (PM.upd (fun x_1 => st64 C x_1 (nw (κ.T + 32 * i) + 8) 0) (PM.upd (fun x_1 => st64 C x_1 (nw (κ.T + 32 * i) + 16) 0) (PM.upd (fun x_1 => st64 C x_1 (nw (κ.T + 32 * i) + 24) 0)
      (PM.pure (SR.norm [nw (κ.T + 32 * q), nw (κ.T + 32 * i) + 32, nw bits])))))) _ _ _
    rw [show (8 : W) = nw 8 from rfl, show (16 : W) = nw 16 from rfl, show (24 : W) = nw 24 from rfl, show (32 : W) = nw 32 from rfl, nw_add, nw_add, nw_add, nw_add]
    refine wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_pure
      ⟨i + 1, hi', by rw [show κ.T + 32 * i + 32 = κ.T + 32 * (i + 1) by omega], hf, fun k k1 k2 k3 => ?_, fun k k1 k2 => ?_⟩))))
    · show upd1 (upd1 (upd1 (upd1 s1.mem _ _) _ _) _ _) _ _ _ = 0
      rw [upd_nw _ _ (by omega) (by omega), upd_nw _ _ (by omega) (by omega), upd_nw _ _ (by omega) (by omega), upd_nw _ _ (by omega) (by omega)]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · rfl
      exact hz k k1 k2 (by omega)
    · show upd1 (upd1 (upd1 (upd1 s1.mem _ _) _ _) _ _) _ _ _ = _
      rw [upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega), upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega), upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega), upd_nw _ _ (by omega) (by omega), ite_eq_right (by omega)]
      exact ho k k1 k2

/-! ## A table made anew -/

/-- The step to the next slot, in all the loops. -/
def nxS (C : Ctx) (κ : Kd) (e : W) (x : List W) : PM σ SR :=
  if (x.set 0 (x.getD 0 0 + nw 4)).getD 0 0 = e then PM.pure (SR.norm ((x.set 0 (x.getD 0 0 + nw 4)).set 0 (nw κ.T)))
  else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + nw 4)))

/-- The number at `x[6]` gets a slot, if it is not the one behind its younger part (`x[0]`). -/
noncomputable def insP (C : Ctx) (κ : Kd) (x : List W) : PM σ SR :=
  (if x.getD 0 0 ≠ x.getD 6 0 then
    if BitVec.toNat (x.getD 4 0) < 64 then
      PM.popS (fun vs => vs.tail.tail)
        ((PM.while (fun x1 x2 => ld32 C x2.mem (x1.getD 0 0)) (fun x => nxS C κ (x.getD 5 0) x)
              ((nw κ.T + ((x.getD 2 0 ^^^ (x.getD 1 0 - nw 4 <<< (32 : Nat)) * 14029467366897019727) * 11400714819323198485) >>> BitVec.toNat (x.getD 4 0) <<< (2 : Nat)) ::
                (x.getD 2 0 ^^^ (x.getD 1 0 - nw 4 <<< (32 : Nat)) * 14029467366897019727) * 11400714819323198485 :: x)).seqS
          fun x => PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) (x.getD 8 0)) (PM.pure (SR.norm x)))
    else PM.fault
  else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 6 (x.getD 6 0 + nw 16)))

/-- The text of `sk_grow` and `sn_grow`. -/
noncomputable def growP (C : Ctx) (κ : Kd) : PM σ W :=
  PM.ev (fun s => ld64 C s.mem (nw κ.sh)) fun v =>
      if nw 27 < nw 64 - v + nw 1 then PM.throw (nm [69, 114, 114]) 22
      else
        PM.ev (fun s => ld64 C s.mem (nw 68719476736)) fun l =>
        if BitVec.toNat (nw 64 - v + nw 1) < 64 then
        if nw 8192 + l >>> (5 : Nat) + nw 0 < nw 1 <<< BitVec.toNat (nw 64 - v + nw 1) then PM.throw (nm [69, 114, 114]) 22
        else
        (((clrP C κ (nw 64 - v + nw 1)).call (fun _ => PM.pure (SR.norm [nw 64 - v + nw 1])) PM.throw).seqS fun x =>
            PM.ev (fun x => ld64 C x.mem (nw κ.cn)) fun v =>
              if BitVec.toNat (x.getD 0 0) < 64 then
                PM.popS (fun vs => vs.tail.tail.tail.tail)
                  ((PM.while (fun x1 _ => some (if x1.getD 3 0 < x1.getD 2 0 then 1 else 0))
                        (fun x =>
                          PM.ev (fun x_1 => ld64 C x_1.mem (x.getD 3 0)) fun v =>
                            PM.ev (fun s => ld64 C s.mem (x.getD 3 0 + nw 8)) fun v_1 =>
                              PM.popS (fun vs => vs.tail.tail.tail)
                                ((if (v_1 &&& 1099511627775) >>> (32 : Nat) = nw 4 then
                                      (if v &&& 4294967295 < v >>> (32 : Nat) then PM.pure (SR.norm (v >>> (32 : Nat) :: nw 4 <<< (32 : Nat) :: v :: x))
                                        else PM.pure (SR.norm ((v &&& 4294967295) :: nw 4 <<< (32 : Nat) :: v :: x))).seqS
                                        fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 16)))
                                    else PM.pure (SR.norm (0 :: (v_1 &&& 1099511627775) :: v :: x))).seqS (insP C κ)))
                        ((nw κ.T + nw 4 <<< BitVec.toNat (x.getD 0 0)) :: (nw 64 - x.getD 0 0) :: v :: (nw κ.lo + nw 16) :: x)).seqS
                    fun _ => PM.pure (SR.retv 0))
              else PM.fault).retS
        else PM.fault

theorem sk_grow_eq (C : Ctx) : Nm.l_sk_grow (σ := σ) C = growP C kK := rfl
theorem sn_grow_eq (C : Ctx) : Nm.l_sn_grow (σ := σ) C = growP C kN := rfl

/-- **A table grows**: nothing else changes. -/
theorem grow_wp {p : Pm} {X : MlS → W → St σ → Prop} (hY : Hyp p X) {κ : Kd} {g : Gs} {nx : Nat} (hi : κ.In g nx) {s : St σ} (h : Inv p s.mem g) (hf : DropOk s.ffi relName) :
    wp (growP p.C κ) (fun _ s' => s'.ffi = s.ffi ∧ Inv p s'.mem g ∧ Stq s.mem s'.mem g g) X s := by
  have hC := hY.dm
  obtain ⟨t8, t1, t2, h8, h1, h2, l8, l1, l2, c8, c1, c2, n1, n2, n3, o1, o2⟩ := hi.ok.facts
  obtain ⟨b0, b1, b2, b3, -⟩ := (h.hsh hi).ex
  obtain ⟨-, x1, x2, -, -, x3⟩ := h.nxt hi
  unfold growP
  refine wp_ev (ld64_nw hC h8 h1 (by omega)) ?_
  rw [b3, nw_sub (by omega) (by omega), nw_add, show 64 - (64 - b0) + 1 = b0 + 1 by omega]
  refine wp_ite (fun _ => wp_throw (hY.ex _ _ g h hf)) fun hb => ?_
  have hb : b0 + 1 ≤ 27 := by
    by_cases c : b0 + 1 ≤ 27
    · exact c
    · exact absurd ((nw_lt (a := 27) (by omega) (by omega)).2 (by omega)) hb
  have hp : 2 ^ (b0 + 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) hb
  have eb : (nw (b0 + 1)).toNat = b0 + 1 := nw64 (by omega)
  -- a table larger than the input allows: the core gives up
  refine wp_ev (ld64_nw hC (k := 68719476736) (by decide) (by decide) (by decide)) ?_
  rw [eb, ite_eq_left (by omega)]
  refine wp_ite (fun _ => wp_throw (hY.ex _ _ g h hf)) fun _ => ?_
  refine wp_retS (wp_seqS (wp_call ((clr_wp hC hi.ok (by omega) hb).imp ?_ fun _ _ _ x => x)))
  rintro _ s1 ⟨hf1, hc⟩
  obtain ⟨i1, q1⟩ := h.hash1 (m' := s1.mem) hY.fr hC hi hc.off ⟨b0 + 1, by omega, hb, hc.sh, fun j hj => .inl (hc.zero j hj)⟩
  have hf1 : s1.ffi = s.ffi := hf1
  refine wp_pure (wp_ev (ld64_nw hC c8 c1 (by omega)) ?_)
  rw [show ([nw (b0 + 1)].getD 0 0 : W) = nw (b0 + 1) from rfl, eb, ite_eq_left (by omega), (i1.nxt hi).1, nw_sub (by omega) (by omega), nw_add, nw_shl (n := 4) (k := b0 + 1) (by omega), nw_add]
  refine wp_popS (wp_seqS ?_)
  refine wp_while (fun vs s' => ∃ id, κ.lo < id ∧ id ≤ nx ∧ id % 16 = 0 ∧ vs = [nw (κ.T + 2 ^ (b0 + 1) * 4), nw (64 - (b0 + 1)), nw nx, nw id, nw (b0 + 1)] ∧ s'.ffi = s.ffi ∧ Inv p s'.mem g ∧ Stq s.mem s'.mem g g) ?_ ⟨κ.lo + 16, by omega, by omega, by omega, rfl, hf1, i1, q1⟩
  rintro vs s2 ⟨id, d1, d2, d3, rfl, hf2, i2, q2⟩
  refine ⟨_, rfl, fun _ => wp_pure ⟨hf2, i2, q2⟩, fun e => ?_⟩
  have hid : id < nx := by
    by_cases c : id < nx
    · exact c
    · exact absurd (ite_eq_right fun c' => c ((nw_lt (by omega) (by omega)).1 c')) e
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [nw_add]
  refine wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_ev (ld64_nw hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS ?_)))
  suffices H : ∀ y a b : W, ∀ z : St σ, z.mem = s2.mem → z.ffi = s2.ffi → wp (insP p.C κ [y, a, b, nw (κ.T + 2 ^ (b0 + 1) * 4), nw (64 - (b0 + 1)), nw nx, nw id, nw (b0 + 1)]) (popQ (fun vs => vs.tail.tail.tail) (loopQ (fun vs s' => ∃ id, κ.lo < id ∧ id ≤ nx ∧ id % 16 = 0 ∧ vs = [nw (κ.T + 2 ^ (b0 + 1) * 4), nw (64 - (b0 + 1)), nw nx, nw id, nw (b0 + 1)] ∧ s'.ffi = s.ffi ∧ Inv p s'.mem g ∧ Stq s.mem s'.mem g g)
      (seqQ (fun _ => PM.pure (SR.retv 0)) (popQ (fun vs => vs.tail.tail.tail.tail) (retQ fun _ s' => s'.ffi = s.ffi ∧ Inv p s'.mem g ∧ Stq s.mem s'.mem g g)) X))) X z by
    exact wp_ite (fun _ => wp_seqS (wp_ite (fun _ => wp_pure (wp_pure (H _ _ _ _ rfl rfl))) fun _ => wp_pure (wp_pure (H _ _ _ _ rfl rfl)))) fun _ => wp_pure (H _ _ _ _ rfl rfl)
  intro y a b z hz hzf
  unfold insP
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (wp_pure ⟨id + 16, by omega, by omega, by omega, by show [_, _, _, nw id + nw 16, _] = _; rw [nw_add], hzf.trans hf2, by rw [hz]; exact i2, by rw [hz]; exact q2⟩))
  rw [nw64 (by omega), ite_eq_left (by omega)]
  generalize (b ^^^ (a - nw 4 <<< (32 : Nat)) * 14029467366897019727) * 11400714819323198485 = hs
  obtain ⟨j0, hj0, ej0⟩ := slot_ix κ.T (by omega) hs (bits := b0 + 1) (by omega) hb
  rw [ej0]
  refine wp_popS (wp_seqS ?_)
  refine wp_while (fun vs s' => ∃ j, j < 2 ^ (b0 + 1) ∧ vs = [nw (κ.T + 4 * j), hs, y, a, b, nw (κ.T + 2 ^ (b0 + 1) * 4), nw (64 - (b0 + 1)), nw nx, nw id, nw (b0 + 1)] ∧ s'.ffi = s2.ffi ∧ s'.mem = s2.mem) ?_ ⟨j0, hj0, rfl, hzf, hz⟩
  rintro vs s3 ⟨j, hj, rfl, hf3, hm3⟩
  refine ⟨_, ld32_rd hC (by omega) (by omega) (by omega), fun _ => ?_, fun _ => ?_⟩
  · show wp (PM.upd (fun x_1 => st32 p.C x_1 (nw (κ.T + 4 * j)) (nw id)) (PM.pure (SR.norm [nw (κ.T + 4 * j), hs, y, a, b, nw (κ.T + 2 ^ (b0 + 1) * 4), nw (64 - (b0 + 1)), nw nx, nw id, nw (b0 + 1)]))) _ _ _
    refine wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (wp_pure ?_)
    show wp (PM.pure (SR.norm [y, a, b, nw (κ.T + 2 ^ (b0 + 1) * 4), nw (64 - (b0 + 1)), nw nx, nw id + nw 16, nw (b0 + 1)])) _ X _
    refine wp_pure ?_
    obtain ⟨i4, q4⟩ := i2.hash1 (m' := w32 s3.mem (κ.T + 4 * j) (nw id)) hY.fr hC hi
      (fun k k1 k2 _ _ => by rw [w32_ne _ (by omega) k1 (by omega), hm3])
      ((i2.hsh hi).set (j := j) (v := id) d1 hid d3 (by rw [w32_ne _ (by omega) (by omega) (by omega), hm3])
        (by rw [rd_self _ (by omega), nw64 (by omega), Nat.mod_eq_of_lt (by omega)]) fun i i1 i2 => by rw [rd_ne _ (by omega) (by omega) (by omega) (by omega) (by omega), hm3])
    exact ⟨id + 16, by omega, by omega, by omega, by show [_, _, _, nw id + nw 16, _] = _; rw [nw_add], hf3.trans hf2, i4, q2.trans q4⟩
  · unfold nxS
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, nw_add]
    refine wp_ite (fun _ => wp_pure ⟨0, by omega, rfl, hf3, hm3⟩) fun c => wp_pure ⟨j + 1, ?_, by rw [show κ.T + 4 * j + 4 = κ.T + 4 * (j + 1) by omega], hf3, hm3⟩
    by_cases c' : j + 1 = 2 ^ (b0 + 1)
    · exact absurd (by rw [← c']; congr 1; omega) c
    · omega
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.clr_wp
#print axioms ConPanqueque.Lift.Sh.grow_wp
