import ConPanqueque.Lift.Trial.BigMul

/-!
# Trial: shifts and lengths

`bg_shl_raw`, `bg_shr_raw`, `bg_len32`, `bg_bits_raw`; `bg_shl`, `bg_shr`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- What an area holds anyway. -/
theorem Arr.any {m : W → W} {d : W} {N : Nat} (hS : Slot C d N) {n : Nat} (hn : n ≤ N) : ∃ l, l.length = n ∧ Arr C m m d N l := by
  have hf := hS.fits; have a8 := hS.al
  have rd : ∀ j, j < N → ∃ x, ld32 C m (d + off4 j) = some (nw x) ∧ x < 2 ^ 32 := fun j hj => by
    have e : (d + off4 j).toNat = d.toNat + 4 * j := slot4_toNat (n := j) (by omega) (Nat.le_refl _)
    rw [ld32_eq C m (by omega), ite_eq_left (hS.dom _ (by omega) (by omega))]
    have hv := (m (align8 (d + off4 j))).isLt
    split
    · exact ⟨_, rfl, by omega⟩
    · exact ⟨_, rfl, by omega⟩
  let f : Nat → Nat := fun j => match ld32 C m (d + off4 j) with | some w => w.toNat | none => 0
  have hfj : ∀ j, j < N → ld32 C m (d + off4 j) = some (nw (f j)) ∧ f j < 2 ^ 32 := fun j hj => by
    obtain ⟨x, h1, h2⟩ := rd j hj
    have : f j = x := by show (match ld32 C m (d + off4 j) with | some w => w.toNat | none => 0) = x; rw [h1]; exact nwT h2
    rw [this]; exact ⟨h1, h2⟩
  refine ⟨(List.range n).map f, by simp, ⟨⟨⟨by omega, by simp; omega, fun j y hy => ?_⟩, fun y hy => ?_⟩, fun _ _ => rfl⟩⟩
  · rw [List.map_map, List.getElem?_map] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
    have hj : j < n := by have := (List.getElem?_eq_some_iff.mp hz).1; simpa using this
    rw [List.getElem?_range hj] at hz
    obtain rfl := Option.some.inj hz
    exact (hfj j (by omega)).1
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact (hfj j (by have := List.mem_range.mp hj; omega)).2

theorem take_set {l : List Nat} {k : Nat} (h : k < l.length) (v : Nat) : (l.set k v).take (k + 1) = l.take k ++ [v] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl _), List.getElem?_set, ite_eq_left rfl, ite_eq_left h]; rfl

theorem drop_set {l : List Nat} {k : Nat} (h : k < l.length) (v : Nat) : (l.set k v).drop k = v :: l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_set]; exact h), List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self _)]

/-- The low limbs are cleared. -/
theorem wp_zero {s : St σ} {m0 : W → W} {pr : W} {N w : Nat} {O : List Nat} (hS : Slot C pr N) (hA : Arr C m0 s.mem pr N O) (hN : O.length ≤ N) (hl : N < 2 ^ 32) (hw : w ≤ O.length)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → List W)
    (hc : ∀ q s, cond (loc q) s = some (if q < off4 w then 1 else 0))
    (hb : ∀ q, body (loc q) = PM.upd (fun m => st32 C m (pr + q) 0) (PM.pure (.norm (loc (q + 4)))))
    {Q : SR → St σ → Prop} (hQ : ∀ s', s'.ffi = s.ffi → Arr C m0 s'.mem pr N (List.replicate w 0 ++ O.drop w) → Q (.norm (loc (off4 w))) s') :
    wp (PM.while cond body (loc 0)) Q X s := by
  refine wp_up (n := w) (lo := 0) (fun k _ => loc (off4 k)) (fun k _ s' => s'.ffi = s.ffi ∧ ∃ O', Arr C m0 s'.mem pr N O' ∧ O'.length = O.length ∧ O'.take k = List.replicate k 0 ∧ O'.drop w = O.drop w)
    (by omega) (fun k _ s => hc _ s) ?_ (fun _ s' ⟨q1, O', q2, q3, q4, q5⟩ => hQ s' q1 (by rw [← q4, ← q5, List.take_append_drop]; exact q2)) (Nat.zero_le _) (c0 := 0)
    ⟨rfl, O, hA, rfl, rfl, rfl⟩
  rintro k _ s1 hk ⟨e1, O', h1, h2, h3, h4⟩
  obtain ⟨m', g1, g2⟩ := h1.set hS (by omega) (j := k) (by omega) 0
  rw [hb]
  refine wp_upd (m := m') (by exact g1) (wp_pure ⟨0, by rw [off4_succ], e1, _, g2, by rw [List.length_set]; exact h2, ?_, ?_⟩)
  · rw [take_set (by omega), h3, List.replicate_succ']; rfl
  · rw [List.drop_set_of_lt hk]; exact h4

theorem shr5 {s : Nat} (h : s < 2 ^ 64) : nw s >>> (5 : Nat) = nw (s / 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

theorem and31 {s : Nat} (h : s < 2 ^ 64) : nw s &&& 31 = nw (s % 32) := by
  apply BitVec.eq_of_toNat_eq
  have e : (31 : W).toNat = 2 ^ 5 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod]
  simp only [nw, BitVec.toNat_ofNat]; omega

theorem nwSub {a c : Nat} (h : c ≤ a) (ha : a < 2 ^ 64) : nw a - nw c = nw (a - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem pow_split {b : Nat} (h : b ≤ 32) : 2 ^ (32 - b) * 2 ^ b = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega

/-- One digit of a shift to the left. -/
theorem shl_word {b x : Nat} {c : W} (hb : b < 32) (hx : x < 2 ^ 32) (hc : c.toNat < 2 ^ b) :
    (nw x <<< b ||| c).toNat = 2 ^ b * x + c.toNat ∧ (2 ^ b * x + c.toNat) / 2 ^ 32 = x / 2 ^ (32 - b) := by
  have hb' : (2 : Nat) ^ b ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · have hm : x * 2 ^ b < 2 ^ 64 := by
      have := Nat.mul_le_mul (Nat.le_of_lt hx) hb'
      omega
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, nwT hx, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hm, Nat.mul_comm x, ← Nat.two_pow_add_eq_or_of_lt hc]
  · rw [← pow_split (Nat.le_of_lt hb), Nat.mul_comm (2 ^ (32 - b)), ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hc, Nat.add_zero]

theorem shl_step {P o c va x t K : Nat} (h : o + P * c = K * va) (h1 : t = K * x + c) : o + P * (t % 2 ^ 32) + P * 2 ^ 32 * (t / 2 ^ 32) = K * (va + P * x) := by
  have := Nat.div_add_mod t (2 ^ 32)
  have e : P * t = P * (2 ^ 32 * (t / 2 ^ 32) + t % 2 ^ 32) := by rw [this]
  grind

theorem shiftTop {l a : List Nat} {w b n : Nat} (hl : Lim l) (hn : l.length = n) (hv : val l = val a * 2 ^ (32 * w + b)) (ta : Top a) (a0 : 0 < a.length) (h : n ≤ a.length + w) : Top l := by
  have g := ta.ge a0
  have g2 : 2 ^ (32 * (a.length - 1)) * 2 ^ (32 * w) ≤ val l := by
    rw [hv]; exact Nat.mul_le_mul g (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← Nat.pow_add] at g2
  have hlt := val_lt hl
  rw [hn] at hlt
  have hlt2 : 32 * (a.length - 1) + 32 * w < 32 * n := by
    rcases Nat.lt_or_ge (32 * (a.length - 1) + 32 * w) (32 * n) with q | q
    · exact q
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) q; omega
  exact Top.of_ge (n := a.length + w - 1) hl (by omega) (by rw [show 32 * (a.length + w - 1) = 32 * (a.length - 1) + 32 * w by omega]; exact g2)

/-- **`bg_shl_raw`**: the shift to the left. -/
theorem bg_shl_raw_wp {s : St σ} {pa pr : W} {N sh : Nat} {a : List Nat} (hS : Slot C pr N) (ha : Src C s.mem pa a) (a0 : 0 < a.length) (hs : sh < 2 ^ 32)
    (hN : a.length + sh / 32 + 1 ≤ N) (hl : N < 2 ^ 32) (aa : Apt pa a.length pr N) :
    wp (Nm.l_bg_shl_raw C pa (nw a.length) (nw sh) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ out n, Arr C s.mem s'.mem pr N out ∧ out.length ≤ a.length + sh / 32 + 1 ∧
      w = nw n ∧ n ≤ out.length ∧ a.length + sh / 32 ≤ n ∧ val (out.take n) = val a * 2 ^ sh ∧ (Top a → Top (out.take n))) X s := by
  show wp (Nm.s_bg_shl_raw C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_shl_raw]
  rw [shr5 (by omega), and31 (by omega)]
  simp only [shl_off4]
  obtain ⟨w, hw⟩ : ∃ w, w = sh / 32 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sh % 32 := ⟨_, rfl⟩
  have hsh : sh = 32 * w + b := by omega
  have hb32 : b < 32 := by omega
  have hw32 : w < 2 ^ 32 := by omega
  rw [← hw, ← hb]
  rw [← hw] at hN
  have enw : nw a.length + nw w = nw (a.length + w) := (BitVec.ofNat_add _ _).symm
  let T : List W := [pr + off4 w, nw b, nw w, pa, nw a.length, nw sh, pr]
  refine wp_retS (wp_seqI (Q := retQ _) (fun vs s' => vs = off4 a.length :: T ∧ s' = s ∧ b ≠ 0) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, fun e => q (by rw [e]; rfl)⟩
    obtain rfl : b = 0 := nw_inj (by omega) (by decide) q
    obtain ⟨O, hO, hA0⟩ := Arr.any (m := s.mem) hS (n := a.length + w) (by omega)
    refine wp_popS (wp_seqI (Q := popQ _ _) (fun vs s' => vs = 0 :: off4 a.length :: T ∧ s'.ffi = s.ffi ∧ ∃ O, O.length = a.length + w ∧ Arr C s.mem s'.mem pr N O ∧ O.drop w = a) ?_ ?_)
    · refine wp_down (n := a.length) (fun k _ => off4 k :: off4 a.length :: T) (fun k _ s' => s'.ffi = s.ffi ∧ ∃ O, O.length = a.length + w ∧ Arr C s.mem s'.mem pr N O ∧ O.drop (w + k) = a.drop k)
        (by omega) (fun _ _ _ => rfl) ?_ (fun _ s' ⟨q1, O, q2, q3, q4⟩ => ⟨rfl, q1, O, q2, q3, q4⟩) (c0 := 0)
        ⟨rfl, O, hO, hA0, by rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (Nat.le_refl _)]⟩
      rintro k _ s1 hk ⟨e1, O, h1, h2, h3⟩
      obtain ⟨x, hx⟩ := get_of hk
      have hxl := ha.lim.get hx
      simp only [T, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, off4_pred]
      obtain ⟨m', g1, g2⟩ := h2.set hS (by omega) (j := w + k) (by omega) (nw x)
      refine wp_ev (a := nw x) (by exact (h2.out hS ha aa).rd hx) (wp_upd (m := m') (by rw [at_at]; exact g1) (wp_pure ⟨0, rfl, e1, _, by rw [List.length_set]; exact h1, g2, ?_⟩))
      rw [drop_set (by omega), nwT hxl, Nat.mod_eq_of_lt hxl, show w + k + 1 = w + (k + 1) by omega, h3]
      obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hx
      exact (List.drop_eq_getElem_cons hk').symm
    · rintro vs s1 ⟨rfl, e1, O, h1, h2, h3⟩
      refine wp_seqI (Q := popQ _ _) (fun vs s' => vs = off4 w :: off4 a.length :: T ∧ s'.ffi = s.ffi ∧ Arr C s.mem s'.mem pr N (List.replicate w 0 ++ a)) ?_ ?_
      · exact wp_zero hS h2 (by omega) hl (by omega) (fun q => q :: off4 a.length :: T) (fun _ _ => by simp only [T, List.getD_cons_zero, List.getD_cons_succ, shl_off4]) (fun _ => rfl)
          fun s' q1 q2 => ⟨rfl, q1.trans e1, by rw [← h3]; exact q2⟩
      · rintro vs s2 ⟨rfl, e2, h4⟩
        have lO : (List.replicate w 0 ++ a).length = a.length + w := by simp [Nat.add_comm]
        have hv : val (List.replicate w 0 ++ a) = val a * 2 ^ sh := by
          rw [val_append, val_zeros, List.length_replicate, Nat.zero_add, Nat.mul_comm, hsh, Nat.add_zero]
        refine wp_pure ⟨e2, _, a.length + w, h4, by omega, enw, by omega, by omega, ?_, fun ta => ?_⟩
        · rw [List.take_of_length_le (by omega)]; exact hv
        · rw [List.take_of_length_le (by omega)]; exact ta.append (List.length_pos_iff.mp a0)
  rintro vs s1 ⟨rfl, rfl, hb0⟩
  obtain ⟨O, hO, hA0⟩ := Arr.any (m := s1.mem) hS (n := a.length + w + 1) hN
  have esb : (32 : W) - nw b = nw (32 - b) := nwSub (a := 32) (by omega) (by decide)
  refine wp_popS (wp_seqI (Q := popQ _ (retQ _)) (fun vs s' => ∃ c : W, vs = off4 a.length :: c :: off4 a.length :: T ∧ s'.ffi = s1.ffi ∧ c.toNat < 2 ^ b ∧ ∃ O, O.length = a.length + w + 1 ∧ Arr C s1.mem s'.mem pr N O ∧
    val ((O.drop w).take a.length) + 2 ^ (32 * a.length) * c.toNat = 2 ^ b * val a) ?_ ?_)
  · refine wp_up (n := a.length) (lo := 0) (fun k c => off4 k :: c :: off4 a.length :: T) (fun k c s' => s'.ffi = s1.ffi ∧ c.toNat < 2 ^ b ∧ ∃ O, O.length = a.length + w + 1 ∧ Arr C s1.mem s'.mem pr N O ∧
      val ((O.drop w).take k) + 2 ^ (32 * k) * c.toNat = 2 ^ b * val (a.take k)) (by omega) (fun _ _ _ => rfl) ?_
      (fun c s' q => ⟨c, rfl, by rw [List.take_length] at q; exact q⟩) (Nat.zero_le _) (c0 := 0) ⟨rfl, Nat.two_pow_pos b, O, hO, hA0, by simp [val]⟩
    rintro k c s2 hk ⟨e1, hc, O, h1, h2, h3⟩
    obtain ⟨x, hx⟩ := get_of hk
    have hxl := ha.lim.get hx
    obtain ⟨t1, t2⟩ := shl_word hb32 hxl hc
    simp only [T, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, esb, nwT (show b < 2 ^ 32 by omega), nwT (show 32 - b < 2 ^ 32 by omega)]
    obtain ⟨m', g1, g2⟩ := h2.set hS (by omega) (j := w + k) (by omega) (nw x <<< b ||| c)
    have lk : k < (O.drop w).length := by rw [List.length_drop]; omega
    refine wp_ev (a := nw x) (by exact (h2.out hS ha aa).rd hx) (wp_ite (fun _ => wp_upd (m := m') (by rw [at_at]; exact g1) (wp_ite (fun _ => wp_pure ⟨nw x >>> (32 - b), ?_, e1, ?_, _, by rw [List.length_set]; exact h1, g2, ?_⟩)
      fun z => absurd (by omega) z)) fun z => absurd (by omega) z)
    · rw [off4_succ]
    · rw [BitVec.toNat_ushiftRight, nwT hxl, Nat.shiftRight_eq_div_pow]
      refine Nat.div_lt_of_lt_mul ?_
      rw [pow_split (Nat.le_of_lt hb32)]; exact hxl
    · have es : (O.set (w + k) ((nw x <<< b ||| c).toNat % 2 ^ 32)).drop w = (O.drop w).set k ((nw x <<< b ||| c).toNat % 2 ^ 32) := by
        rw [List.drop_set, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rw [es, take_set lk, val_snoc, List.length_take, Nat.min_eq_left (Nat.le_of_lt lk), BitVec.toNat_ushiftRight, nwT hxl, Nat.shiftRight_eq_div_pow, ← t2, t1, val_take_succ hx, two_pow32]
      exact shl_step h3 rfl
  rintro vs s2 ⟨c, rfl, e1, hc, O, h1, h2, h3⟩
  simp only [T, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  have hcl : c.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
  have lD : (O.drop w).length = a.length + 1 := by rw [List.length_drop]; omega
  obtain ⟨m', g1, g2⟩ := h2.set hS (by omega) (j := w + a.length) (by omega) c
  rw [Nat.mod_eq_of_lt hcl] at g2
  have es : (O.set (w + a.length) c.toNat).drop w = (O.drop w).take a.length ++ [c.toNat] := by
    rw [List.drop_set, ite_eq_right (by omega), Nat.add_sub_cancel_left, ← take_set (by omega), List.take_of_length_le (by rw [List.length_set]; omega)]
  obtain ⟨D, hD⟩ : ∃ D, D = (O.drop w).take a.length := ⟨_, rfl⟩
  have lD' : D.length = a.length := by rw [hD, List.length_take]; omega
  rw [← hD] at es h3
  refine wp_upd (m := m') (by rw [at_at]; exact g1) ?_
  refine wp_seqI (Q := popQ _ (retQ _)) (fun vs s' => vs = off4 w :: c :: off4 a.length :: T ∧ s'.ffi = s1.ffi ∧ Arr C s1.mem s'.mem pr N (List.replicate w 0 ++ (D ++ [c.toNat]))) ?_ ?_
  · exact wp_zero (s := ⟨m', s2.clock, s2.ffi⟩) hS g2 (by rw [List.length_set]; omega) hl (by rw [List.length_set]; omega) (fun q => q :: c :: off4 a.length :: T)
      (fun _ _ => by simp only [T, List.getD_cons_zero, List.getD_cons_succ, shl_off4]) (fun _ => rfl) fun s' q1 q2 => ⟨rfl, q1.trans e1, by rw [← es]; exact q2⟩
  rintro vs s3 ⟨rfl, e3, h4⟩
  simp only [T, List.getD_cons_zero, List.getD_cons_succ]
  have lO : (List.replicate w 0 ++ (D ++ [c.toNat])).length = a.length + w + 1 := by simp; omega
  have hv : val (List.replicate w 0 ++ (D ++ [c.toNat])) = val a * 2 ^ (32 * w + b) := by
    rw [val_append, val_zeros, List.length_replicate, Nat.zero_add, val_snoc, lD', h3, Nat.pow_add]; grind
  refine wp_ite (fun q => wp_pure ⟨e3, _, a.length + w, h4, by omega, enw, by omega, by omega, ?_⟩) fun q => wp_pure ⟨e3, _, a.length + w + 1, h4, by omega, ?_, by omega, by omega, ?_⟩
  · have hc0 : c.toNat = 0 := by rw [show c = 0 from q]; rfl
    have ht : (List.replicate w 0 ++ (D ++ [c.toNat])).take (a.length + w) = List.replicate w 0 ++ D := by
      rw [← List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
    have hv2 : val (List.replicate w 0 ++ D) = val a * 2 ^ (32 * w + b) := by
      rw [← hv, ← List.append_assoc, val_snoc, hc0, Nat.mul_zero, Nat.add_zero]
    rw [ht, hsh]
    exact ⟨hv2, fun ta => shiftTop (n := a.length + w) (by rw [← ht]; exact h4.src.lim.take _) (by simp; omega) hv2 ta a0 (Nat.le_refl _)⟩
  · rw [enw]; exact (BitVec.ofNat_add _ _).symm
  · rw [List.take_of_length_le (by omega), hsh]
    refine ⟨hv, fun _ e => ?_⟩
    rw [← List.append_assoc, List.getLast?_concat] at e
    exact q (BitVec.eq_of_toNat_eq (Option.some.inj e))

/-! ### To the right -/

/-- One digit of a shift to the right. -/
theorem shr_word {b x y : Nat} (hb : b < 32) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (nw x >>> b ||| nw y <<< (32 - b)).toNat % 2 ^ 32 = x / 2 ^ b + 2 ^ (32 - b) * (y % 2 ^ b) := by
  have hs := pow_split (Nat.le_of_lt hb)
  have hq : x / 2 ^ b < 2 ^ (32 - b) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hs]; exact hx)
  have hb' : (2 : Nat) ^ (32 - b) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : y * 2 ^ (32 - b) < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt_succ (show y < 2 ^ 32 - 1 + 1 by omega)) hb'
    omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, nwT hx, nwT hy, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hm, Nat.or_comm, Nat.mul_comm y,
    ← Nat.two_pow_add_eq_or_of_lt hq]
  have e : 2 ^ (32 - b) * y = 2 ^ (32 - b) * (y % 2 ^ b) + 2 ^ 32 * (y / 2 ^ b) := by
    conv => lhs; rw [← Nat.mod_add_div y (2 ^ b)]
    rw [Nat.mul_add, ← Nat.mul_assoc, hs]
  have hr : 2 ^ (32 - b) * (y % 2 ^ b) + 2 ^ (32 - b) ≤ 2 ^ 32 := by
    have := Nat.mul_le_mul_left (2 ^ (32 - b)) (Nat.mod_lt y (Nat.two_pow_pos b))
    rw [hs, Nat.mul_succ] at this; exact this
  rw [e, Nat.add_right_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.add_comm]

/-- One word of a shift to the right. -/
theorem shr_word64 {b : Nat} {x y : W} (hb : b < 32) : (x >>> b ||| y <<< (1 : Nat) <<< (63 - b)).toNat = x.toNat / 2 ^ b + 2 ^ (64 - b) * (y.toNat % 2 ^ b) := by
  have hs : (2 : Nat) ^ (64 - b) * 2 ^ b = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hx := x.isLt
  have hq : x.toNat / 2 ^ b < 2 ^ (64 - b) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hs]; exact hx)
  have e : (y <<< (1 : Nat) <<< (63 - b)).toNat = 2 ^ (64 - b) * (y.toNat % 2 ^ b) := by
    rw [← BitVec.shiftLeft_add, show 1 + (63 - b) = 64 - b by omega, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    conv => lhs; rw [← hs]
    exact Nat.mul_mod_mul_left _ _ _
  rw [BitVec.toNat_or, e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hq, Nat.add_comm]

theorem wd_mod {l : List Nat} (h : Lim l) (i : Nat) {b : Nat} (hb : b < 32) : (wd l i).toNat % 2 ^ b = l.getD (2 * i) 0 % 2 ^ b := by
  rw [wd_toNat h, ← pow_split (Nat.le_of_lt hb), Nat.mul_comm (2 ^ (32 - b)), Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem shr_step {P o K x r y H va d M : Nat} (h : K * o + r = va + P * (x % K)) (h1 : H * K = M) (h2 : d = x / K + H * (y % K)) :
    K * (o + P * d) + r = (va + P * x) + P * M * (y % K) := by
  have := Nat.div_add_mod x K
  have e : P * (K * (x / K) + x % K) = P * x := by rw [this]
  rw [← h1]; grind

theorem shr_end {K o r va P x v : Nat} (h : K * o + r = va + P * (x % K)) (hr : r < K) (hv : v = va + P * x) : o + P * (x / K) = v / K := by
  have := Nat.div_add_mod x K
  have e : P * (K * (x / K) + x % K) = P * x := by rw [this]
  have e2 : v = r + K * (o + P * (x / K)) := by grind
  rw [e2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem val_shift {a : List Nat} (ha : Lim a) {w : Nat} (hw : w ≤ a.length) (b : Nat) : val a / 2 ^ (32 * w + b) = val (a.drop w) / 2 ^ b := by
  have h1 := val_split a w hw
  have h2 := val_lt (ha.take w)
  rw [List.length_take, Nat.min_eq_left hw] at h2
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, Nat.zero_add]

/-- **`bg_shr_raw`**: the shift to the right, without zero limbs at the top. -/
theorem bg_shr_raw_wp {s : St σ} {pa pr : W} {N sh : Nat} {a : List Nat} (hS : Slot C pr N) (ha : Src C s.mem pa a) (hs : sh < 2 ^ 32)
    (hN : a.length ≤ N) (hl : N < 2 ^ 32) (a8 : pa.toNat % 8 = 0) (aa : Apt pa a.length pr N) :
    wp (Nm.l_bg_shr_raw C pa (nw a.length) (nw sh) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ out n, Arr C s.mem s'.mem pr N out ∧ out.length ≤ a.length ∧
      w = nw n ∧ n ≤ out.length ∧ val (out.take n) = val a / 2 ^ sh ∧ Top (out.take n)) X s := by
  show wp (Nm.s_bg_shr_raw C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_shr_raw]
  rw [shr5 (by omega), and31 (by omega)]
  simp only [shl_off4]
  obtain ⟨w, hw⟩ : ∃ w, w = sh / 32 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sh % 32 := ⟨_, rfl⟩
  have hsh : sh = 32 * w + b := by omega
  have hb32 : b < 32 := by omega
  have hw32 : w < 2 ^ 32 := by omega
  rw [← hw, ← hb]
  refine wp_ite (fun q => wp_pure ⟨rfl, [], 0, .start hS, Nat.zero_le _, rfl, Nat.le_refl _, ?_, by simp [Top]⟩) fun q => ?_
  · have q : (nw a.length).toNat ≤ (nw w).toNat := q
    rw [nwT (by omega), nwT hw32] at q
    have h1 := val_lt ha.lim
    have h2 : 2 ^ (32 * a.length) ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]; rfl
  have q : ¬ (nw a.length).toNat ≤ (nw w).toNat := q
  rw [nwT (by omega), nwT hw32] at q
  obtain ⟨n, hn⟩ : ∃ n, a.length - w = n + 1 := ⟨a.length - w - 1, by omega⟩
  have ds := ha.drop w (by omega)
  obtain ⟨sr, hsr⟩ : ∃ sr, sr = a.drop w := ⟨_, rfl⟩
  have lsr : sr.length = n + 1 := by rw [hsr, List.length_drop]; omega
  rw [← hsr] at ds
  have epw := ha.toNat (j := w) (by omega)
  have aps : Apt (pa + off4 w) sr.length pr N := by
    have := epw
    unfold Apt at aa ⊢; rw [lsr]; omega
  simp only [nwSub (show w ≤ a.length by omega) (show a.length < 2 ^ 64 by omega), hn, nw_pred', shl_off4]
  have hvs : val a / 2 ^ sh = val sr / 2 ^ b := by rw [hsh, hsr]; exact val_shift ha.lim (by omega) b
  let T : List W := [off4 n, pa + off4 w, nw (n + 1), nw b, nw w, pa, nw a.length, nw sh, pr]
  have strip : ∀ (s2 : St σ) (k : W) (out : List Nat), s2.ffi = s.ffi → Arr C s.mem s2.mem pr N out → out.length = n + 1 → val out = val a / 2 ^ sh →
      wp ((PM.while (fun x1 _ => some (x1.getD 3 0)) (fun x => PM.ev (fun x_1 : St σ => ld32 C x_1.mem (x.getD 9 0 + (x.getD 3 0 - 1) <<< (2 : Nat))) fun v =>
        PM.seqS (if v = 0 then PM.pure (SR.norm x) else PM.pure (SR.brk x)) fun x => PM.pure (SR.norm (x.set 3 (x.getD 3 0 - 1)))) (k :: T)).seqS
        fun x => PM.pure (SR.retv (x.getD 3 0))) (retQ (fun w s' => s'.ffi = s.ffi ∧ ∃ out n, Arr C s.mem s'.mem pr N out ∧ out.length ≤ a.length ∧
      w = nw n ∧ n ≤ out.length ∧ val (out.take n) = val a / 2 ^ sh ∧ Top (out.take n))) X s2 := fun s2 k out f1 hA lo hv => by
    refine wp_seqI (fun vs s' => s'.mem = s2.mem ∧ s'.ffi = s2.ffi ∧ ∃ j, j ≤ n + 1 ∧ vs.getD 3 0 = nw j ∧ Top (out.take j) ∧ val (out.take j) = val out) ?_ ?_
    · refine wp_strip hA.src (n := n + 1) (by omega) (by omega) (fun w' => [k, off4 n, pa + off4 w, w', nw b, nw w, pa, nw a.length, nw sh, pr])
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun n' c' h1 h2 h3 => ⟨rfl, rfl, n', h1, rfl, h2, ?_⟩
      rw [h3, ← lo, List.take_length]
    · rintro vs s3 ⟨e1, e2, j, j1, j2, j3, j4⟩
      exact wp_pure ⟨e2.trans f1, out, j, by rw [e1]; exact hA, by omega, j2, by omega, j4.trans hv, j3⟩
  refine wp_retS (wp_seqI (Q := retQ _) (fun vs s' => ∃ k out r x, vs = off4 k :: T ∧ k ≤ n ∧ s'.ffi = s.ffi ∧ Arr C s.mem s'.mem pr N out ∧ out.length = k ∧ sr[k]? = some x ∧ r < 2 ^ b ∧
      2 ^ b * val out + r = val (sr.take k) + 2 ^ (32 * k) * (x % 2 ^ b)) ?_ ?_)
  · obtain ⟨x0, hx0⟩ := get_of (l := sr) (j := 0) (by omega)
    have none : ∃ k out r x, (0 :: T) = off4 k :: T ∧ k ≤ n ∧ s.ffi = s.ffi ∧ Arr C s.mem s.mem pr N out ∧ out.length = k ∧ sr[k]? = some x ∧ r < 2 ^ b ∧
      2 ^ b * val out + r = val (sr.take k) + 2 ^ (32 * k) * (x % 2 ^ b) := ⟨0, [], x0 % 2 ^ b, x0, rfl, Nat.zero_le _, rfl, .start hS, rfl, hx0, Nat.mod_lt _ (Nat.two_pow_pos b), by simp [val]⟩
    refine wp_ite (fun q1 => ?_) fun _ => wp_pure none
    have w2 := (odd_iff hw32).mp q1
    refine wp_ite (fun q2 => ?_) fun _ => wp_pure none
    have q2 : (2 : W).toNat < (nw (n + 1)).toNat := q2
    rw [nwT (by omega), show (2 : W).toNat = 2 from rfl] at q2
    have p8 : (pa + off4 w).toNat % 8 = 0 := by omega
    obtain ⟨J, hJ⟩ : ∃ J, n / 2 = J + 1 := ⟨n / 2 - 1, by omega⟩
    have e1 : nw n >>> (1 : Nat) <<< (3 : Nat) = off4 (2 * J) + 8 := by rw [half8 (by omega), hJ, off8]; rfl
    have e2 : pa + off4 w + nw n >>> (1 : Nat) <<< (3 : Nat) - 8 = pa + off4 w + off4 (2 * J) := by rw [e1, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have e3 : (63 : W) - nw b = nw (63 - b) := nwSub (a := 63) (by omega) (by decide)
    rw [e2, e3]
    have r0 := ds.rd2 p8 (i := 0) (by omega)
    rw [show 2 * 0 = 0 from rfl, at0] at r0
    refine wp_ev (a := wd sr 0) (by exact r0) (wp_popS (wp_seqI (Q := popQ _ _) (fun vs s' => ∃ y1 y2 y3 y4, vs = y1 :: y2 :: y3 :: y4 :: (pa + off4 w + off4 (2 * J)) :: 0 :: T ∧ s'.ffi = s.ffi ∧
      ∃ out, Tgt C s.mem s'.mem pr out ∧ out.length = 2 * J ∧ 2 ^ b * val out + (wd sr 0).toNat % 2 ^ b = val (sr.take (2 * J)) + 2 ^ (32 * (2 * J)) * ((wd sr J).toNat % 2 ^ b)) ?_ ?_))
    · refine wp_it (n := J) (lo := 0) (fun k (_ : Unit) => (pa + off4 w + off4 (2 * J)) :: nw (63 - b) :: wd sr k :: (pr + off4 (2 * k)) :: (pa + off4 w + off4 (2 * k)) :: 0 :: T)
        (fun k _ s' => s'.ffi = s.ffi ∧ ∃ out, Tgt C s.mem s'.mem pr out ∧ out.length = 2 * k ∧ 2 ^ b * val out + (wd sr 0).toNat % 2 ^ b = val (sr.take (2 * k)) + 2 ^ (32 * (2 * k)) * ((wd sr k).toNat % 2 ^ b))
        ?_ ?_ (fun _ s' q => ⟨_, _, _, _, rfl, q⟩) (Nat.zero_le _) (c0 := ()) ⟨rfl, [], .start hS, rfl, by simp [val]⟩ (by rw [Nat.mul_zero, at0, at0])
      · intro k _ s' hk
        refine ⟨_, rfl, c_ne ?_⟩
        show pa + off4 w + off4 (2 * k) = pa + off4 w + off4 (2 * J) ↔ _
        rw [at_inj (by omega) (by omega)]; omega
      · rintro k _ s1 hk ⟨f1, out, hT, lo, hv⟩
        simp only [T, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, nwT (show b < 2 ^ 32 by omega), nwT (show 63 - b < 2 ^ 32 by omega)]
        have e4 : pa + off4 w + off4 (2 * k) + 8 = pa + off4 w + off4 (2 * (k + 1)) := by rw [at8]; rfl
        rw [e4]
        refine wp_ev (a := wd sr (k + 1)) (by exact ((hT.arr (N := N) (by omega)).out hS ds aps).rd2 p8 (by omega)) ?_
        obtain ⟨m', g1, g2⟩ := hT.push2 hS (by omega) (by omega) (wd sr k >>> b ||| wd sr (k + 1) <<< (1 : Nat) <<< (63 - b))
        rw [lo] at g1
        refine wp_ite (fun _ => wp_ite (fun _ => wp_upd (m := m') (by exact g1) (wp_pure ⟨(), ?_, f1, _, g2, by rw [List.length_append, lo]; rfl, ?_⟩)) fun z => absurd (by omega) z) fun z => absurd (by omega) z
        · rw [at8 pr]; rfl
        · rw [val_snoc2, lo, show 2 * (k + 1) = 2 * k + 2 by omega, val_take_w ds.lim, Nat.mul_add 32 (2 * k) 2, Nat.pow_add]
          exact shr_step hv (by rw [← Nat.pow_add]; congr 1; omega) (shr_word64 hb32)
    · rintro vs s1 ⟨y1, y2, y3, y4, rfl, f1, out, hT, lo, hv⟩
      refine wp_pure ⟨2 * J, out, _, _, ?_, by omega, f1, hT.arr (by omega), lo, get_getD (by omega), Nat.mod_lt _ (Nat.two_pow_pos b), by rw [hv, wd_mod ds.lim _ hb32]⟩
      simp only [T, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, List.tail_cons]
      rw [BitVec.add_comm (pa + off4 w), BitVec.add_sub_cancel]
  rintro vs s0 ⟨k0, out0, r0, xk, rfl, hk0, f0, hA0, lo0, hxk, hr0, hv0⟩
  refine wp_seqI (Q := retQ _) (fun vs s' => ∃ k out, vs = k :: T ∧ s'.ffi = s.ffi ∧ Arr C s.mem s'.mem pr N out ∧ out.length = n + 1 ∧ val out = val a / 2 ^ sh) ?_ ?_
  · refine wp_ite (fun z => ?_) fun z => ?_
    · obtain rfl : b = 0 := nw_inj (by omega) (by decide) z
      refine wp_up' (n := n + 1) (lo := k0) (fun k _ => off4 k :: T) (fun k _ s' => s'.ffi = s.ffi ∧ ∃ out, Arr C s.mem s'.mem pr N out ∧ out.length = k ∧ val out = val (sr.take k)) (by omega) (fun k _ s' hk => ?_) ?_
        (fun _ s' ⟨q1, out, q2, q3, q4⟩ => ⟨_, out, rfl, q1, q2, q3, by rw [q4, List.take_of_length_le (by omega), hvs, Nat.pow_zero, Nat.div_one]⟩) (by omega) (c0 := 0)
        ⟨f0, out0, hA0, lo0, by
          rw [Nat.pow_zero] at hv0 hr0
          rw [Nat.mod_one, Nat.mul_zero] at hv0; omega⟩
      · show some (if off4 k ≤ off4 n then (1 : W) else 0) = _
        have : off4 k ≤ off4 n ↔ off4 k < off4 (n + 1) := by
          rw [BitVec.le_def, BitVec.lt_def, off4_toNat (by omega), off4_toNat (by omega), off4, BitVec.toNat_ofNat]; omega
        by_cases c : off4 k ≤ off4 n
        · rw [ite_eq_left c, ite_eq_left (this.mp c)]
        · rw [ite_eq_right c, ite_eq_right fun q => c (this.mpr q)]
      rintro k _ s1 hk ⟨e1, out, hA, rfl, hv⟩
      obtain ⟨x, hx⟩ := get_of (l := sr) (j := out.length) (by omega)
      have hxl := ds.lim.get hx
      obtain ⟨m', g1, g2⟩ := hA.push hS (by omega) (nw x)
      refine wp_ev (a := nw x) (by exact (hA.out hS ds aps).rd hx) (wp_upd (m := m') (by exact g1) (wp_pure ⟨0, ?_, e1, _, g2, List.length_append, ?_⟩))
      · show (off4 out.length + 4) :: T = _
        rw [off4_succ]
      · rw [val_snoc, nwT hxl, Nat.mod_eq_of_lt hxl, val_take_succ hx, hv]
    · have rk := (hA0.out hS ds aps).rd hxk
      have esb : (32 : W) - nw b = nw (32 - b) := nwSub (a := 32) (by omega) (by decide)
      refine wp_ev (a := nw xk) (by exact rk) (wp_popS (wp_seqI (Q := popQ _ _) (fun vs s' => ∃ x out, vs = nw x :: off4 n :: T ∧ s'.ffi = s.ffi ∧ sr[n]? = some x ∧ Arr C s.mem s'.mem pr N out ∧ out.length = n ∧
        2 ^ b * val out + r0 = val (sr.take n) + 2 ^ (32 * n) * (x % 2 ^ b)) ?_ ?_))
      · refine wp_up (n := n) (lo := k0) (fun k c => c :: off4 k :: T) (fun k c s' => s'.ffi = s.ffi ∧ ∃ x out, c = nw x ∧ sr[k]? = some x ∧ Arr C s.mem s'.mem pr N out ∧ out.length = k ∧
          2 ^ b * val out + r0 = val (sr.take k) + 2 ^ (32 * k) * (x % 2 ^ b)) (by omega) (fun _ _ _ => rfl) ?_
          (fun c s' ⟨q1, x, out, q2, q3⟩ => ⟨x, out, by rw [q2], q1, q3⟩) hk0 (c0 := nw xk) ⟨f0, xk, out0, rfl, hxk, hA0, lo0, hv0⟩
        rintro k c s1 hk ⟨e1, x, out, rfl, hx, hA, lo, hv⟩
        subst lo
        obtain ⟨y, hy⟩ := get_of (l := sr) (j := out.length + 1) (by omega)
        have hxl := ds.lim.get hx; have hyl := ds.lim.get hy
        simp only [T, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, esb, nwT (show b < 2 ^ 32 by omega), nwT (show 32 - b < 2 ^ 32 by omega)]
        obtain ⟨m', g1, g2⟩ := hA.push hS (by omega) (nw x >>> b ||| nw y <<< (32 - b))
        rw [shr_word hb32 hxl hyl] at g2
        refine wp_ev (a := nw y) (by rw [BitVec.add_assoc, off4_succ]; exact (hA.out hS ds aps).rd hy)
          (wp_ite (fun _ => wp_ite (fun _ => wp_upd (m := m') (by exact g1) (wp_pure ⟨nw y, by rw [off4_succ], e1, y, _, rfl, hy, g2, List.length_append, ?_⟩)) fun z => absurd (by omega) z) fun z => absurd (by omega) z)
        rw [val_snoc, two_pow32, val_take_succ hx]
        exact shr_step hv (pow_split (Nat.le_of_lt hb32)) rfl
      · rintro vs s1 ⟨x, out, rfl, e1, hx, hA, lo, hv⟩
        subst lo
        have hxl := ds.lim.get hx
        simp only [T, List.getD_cons_zero, List.getD_cons_succ, nwT (show b < 2 ^ 32 by omega)]
        obtain ⟨m', g1, g2⟩ := hA.push hS (by omega) (nw x >>> b)
        have hq : x / 2 ^ b < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxl
        rw [BitVec.toNat_ushiftRight, nwT hxl, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hq] at g2
        refine wp_ite (fun _ => wp_upd (m := m') (by exact g1) (wp_pure ⟨_, _, rfl, e1, g2, List.length_append, ?_⟩)) fun z => absurd (by omega) z
        rw [val_snoc, hvs]
        refine shr_end hv hr0 ?_
        rw [← val_take_succ hx, List.take_of_length_le (by omega)]
  · rintro vs s2 ⟨k, out, rfl, e1, hA, lo, hv⟩
    exact strip s2 k out e1 hA lo hv

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_shl_raw_wp
#print axioms ConPanqueque.Lift.Big.bg_shr_raw_wp
