import ConPanqueque.Lift.Trial.BigNum

/-!
# Trial: products

`bg_mul_raw` and `bg_mul`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem off4_add (p : W) (i k : Nat) : p + off4 i + off4 k = p + off4 (i + k) := by
  rw [BitVec.add_assoc]; refine congrArg (p + ·) ?_
  rw [off4, off4, off4, ← BitVec.ofNat_add]; congr 1; omega

/-- A list whose value needs its top limb. -/
theorem Top.of_ge {l : List Nat} {n : Nat} (hl : Lim l) (h : l.length = n + 1) (hv : 2 ^ (32 * n) ≤ val l) : Top l := by
  obtain ⟨a, x, rfl⟩ : ∃ a x, l = a ++ [x] := ⟨l.dropLast, l.getLast (List.length_pos_iff.mp (by omega)), (List.dropLast_concat_getLast _).symm⟩
  intro e
  rw [List.getLast?_concat] at e
  obtain rfl : x = 0 := Option.some.inj e
  have h1 := val_lt (l := a) fun y hy => hl y (List.mem_append_left _ hy)
  rw [List.length_append, List.length_singleton] at h
  rw [val_snoc, Nat.mul_zero, Nat.add_zero] at hv
  obtain rfl : a.length = n := by omega
  omega

theorem mul_word {c : W} {x y o : Nat} (hc : c.toNat < 2 ^ 32) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (ho : o < 2 ^ 32) :
    (c + nw x * nw y + nw o).toNat = c.toNat + x * y + o ∧ (c.toNat + x * y + o) / 2 ^ 32 < 2 ^ 32 := by
  have h : x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, nwT hx, nwT hy, nwT ho]; omega

theorem mul_step {P Q R vs v o t c x y v0 ak : Nat} (h1 : vs + P * o = v + P * (t % 2 ^ 32)) (h2 : t = c + x * y + o) (h3 : v + P * c = v0 + Q * y * ak) (h4 : P = Q * R) :
    vs + P * 2 ^ 32 * (t / 2 ^ 32) = v0 + Q * y * (ak + R * x) := by
  have := Nat.div_add_mod t (2 ^ 32)
  have e : P * t = P * (2 ^ 32 * (t / 2 ^ 32) + t % 2 ^ 32) := by rw [this]
  grind

/-- **`bg_mul_raw`**: the product. -/
theorem bg_mul_raw_wp {s : St σ} {pa pb pr : W} {N : Nat} {a b : List Nat} (hS : Slot C pr N) (ha : Src C s.mem pa a) (hb : Src C s.mem pb b)
    (a0 : 0 < a.length) (b0 : 0 < b.length) (hN : a.length + b.length ≤ N) (hl : N < 2 ^ 32) (aa : Apt pa a.length pr N) (ab : Apt pb b.length pr N) :
    wp (Nm.l_bg_mul_raw C pa (nw a.length) pb (nw b.length) pr) (fun w s' => s'.ffi = s.ffi ∧ ∃ out n, Arr C s.mem s'.mem pr N out ∧ out.length ≤ a.length + b.length ∧
      w = nw n ∧ n ≤ out.length ∧ val (out.take n) = val a * val b ∧ (Top a → Top b → Top (out.take n))) X s := by
  show wp (Nm.s_bg_mul_raw C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_mul_raw]
  simp only [shl_off4]
  let T : List W := [off4 a.length, pa, nw a.length, pb, nw b.length, pr]
  refine wp_retS (wp_seqI (fun vs s' => vs = T ∧ s'.ffi = s.ffi ∧ Arr C s.mem s'.mem pr N (List.replicate a.length 0)) (wp_popS ?_) ?_)
  · refine wp_up (n := a.length) (lo := 0) (fun k _ => off4 k :: T) (fun k _ s' => s'.ffi = s.ffi ∧ Arr C s.mem s'.mem pr N (List.replicate k 0)) (by omega)
      (fun _ _ _ => rfl) ?_ (fun _ _ q => ⟨rfl, q⟩) (Nat.zero_le _) (c0 := 0) ⟨rfl, .start hS⟩
    rintro k _ s1 hk ⟨e1, hA⟩
    obtain ⟨m', g1, g2⟩ := hA.push hS (by rw [List.length_replicate]; omega) 0
    rw [List.length_replicate] at g1
    refine wp_upd (m := m') (by exact g1) (wp_pure ⟨0, ?_, e1, ?_⟩)
    · show (off4 k + 4) :: T = _
      rw [off4_succ]
    · rw [List.replicate_succ']; exact g2
  rintro vs s0 ⟨rfl, f0, hA0⟩
  refine wp_popS (wp_seqI (Q := popQ _ (retQ _)) (fun vs s' => vs = nw b.length :: T ∧ s'.ffi = s.ffi ∧ ∃ out, Arr C s.mem s'.mem pr N out ∧ out.length = a.length + b.length ∧ val out = val a * val b) ?_ ?_)
  · refine wp_while (fun vs s' => ∃ i, i ≤ b.length ∧ vs = nw i :: T ∧ s'.ffi = s.ffi ∧ ∃ out, Arr C s.mem s'.mem pr N out ∧ out.length = a.length + i ∧ val out = val a * val (b.take i)) ?_
      ⟨0, Nat.zero_le _, rfl, f0, _, hA0, List.length_replicate, by rw [val_zeros, List.take_zero]; rfl⟩
    rintro vs s1 ⟨i, hi, rfl, e1, out, hA, hol, hv⟩
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · obtain rfl : i = b.length := by
        by_cases c : i < b.length
        · have : (if nw i < nw b.length then (1 : W) else 0) = 1 := ite_eq_left (by rw [BitVec.lt_def, nwT (by omega), nwT (by omega)]; exact c)
          exact absurd (this.symm.trans q) (by decide)
        · omega
      rw [List.take_length] at hv
      exact ⟨rfl, e1, out, hA, hol, hv⟩
    have hib : i < b.length := by
      by_cases c : i < b.length
      · exact c
      · exact absurd (ite_eq_right (by show ¬ nw i < nw b.length; rw [BitVec.lt_def, nwT (by omega), nwT (by omega)]; exact c)) q
    obtain ⟨y, hy⟩ := get_of hib
    have hyl := hb.lim.get hy
    simp only [T, List.getD_cons_zero, List.getD_cons_succ, shl_off4]
    refine wp_ev (a := nw y) (by exact (hA.out hS hb ab).rd hy) (wp_popS ?_)
    let U : List W := (pr + off4 i) :: nw y :: nw i :: T
    refine wp_seqI (fun vs s' => ∃ c : W, vs = c :: U ∧ s'.ffi = s.ffi ∧ c.toNat < 2 ^ 32 ∧ ∃ out', Arr C s.mem s'.mem pr N out' ∧ out'.length = a.length + i ∧
      val out' + 2 ^ (32 * (i + a.length)) * c.toNat = val out + 2 ^ (32 * i) * y * val a) ?_ ?_
    · refine wp_ite (fun z => wp_pure ⟨0, rfl, e1, by decide, out, hA, hol, ?_⟩) fun z => wp_popS ?_
      · obtain rfl : y = 0 := nw_inj hyl (by decide) z
        simp
      · refine wp_up (n := a.length) (lo := 0) (fun k c => off4 k :: c :: U) (fun k c s' => s'.ffi = s.ffi ∧ c.toNat < 2 ^ 32 ∧ ∃ out', Arr C s.mem s'.mem pr N out' ∧ out'.length = a.length + i ∧
          val out' + 2 ^ (32 * (i + k)) * c.toNat = val out + 2 ^ (32 * i) * y * val (a.take k)) (by omega) (fun _ _ _ => rfl) ?_
          (fun c s' q => ⟨c, rfl, by rw [List.take_length] at q; exact q⟩) (Nat.zero_le _) (c0 := 0) ⟨e1, by decide, out, hA, hol, by simp [val]⟩
        rintro k c s2 hk ⟨e2, hc, out', hA', hol', hv'⟩
        obtain ⟨x, hx⟩ := get_of hk
        obtain ⟨o, ho⟩ := get_of (l := out') (j := i + k) (by omega)
        have hxl := ha.lim.get hx; have hol2 := hA'.src.lim.get ho
        obtain ⟨t1, t2⟩ := mul_word hc hxl hyl hol2
        simp only [U, T, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
        refine wp_ev (a := nw x) (by exact (hA'.out hS ha aa).rd hx) (wp_ev (a := nw o) (by rw [off4_add]; exact hA'.rd ho) ?_)
        obtain ⟨m', g1, g2⟩ := hA'.set hS (by omega) (j := i + k) (by omega) (c + nw x * nw y + nw o)
        refine wp_upd (m := m') (by rw [off4_add]; exact g1) (wp_pure ⟨(c + nw x * nw y + nw o) >>> (32 : Nat), ?_, e2, ?_, _, g2, by rw [List.length_set]; exact hol', ?_⟩)
        · show (off4 k + 4) :: _ = _
          rw [off4_succ]
        · rw [shr32, t1]; exact t2
        · rw [shr32, t1, val_take_succ hx, ← Nat.add_assoc, two_pow32]
          exact mul_step (val_set _ ho) rfl hv' (by rw [Nat.mul_add, Nat.pow_add])
    · rintro vs s2 ⟨c, rfl, e2, hc, out', hA', hol', hv'⟩
      simp only [U, T, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      obtain ⟨m', g1, g2⟩ := hA'.push hS (by omega) c
      refine wp_upd (m := m') (by rw [off4_add, Nat.add_comm i, ← hol']; exact g1) (wp_pure ⟨i + 1, hib, ?_, e2, _, g2, ?_, ?_⟩)
      · show (nw i + 1) :: T = _
        rw [show nw i + 1 = nw (i + 1) from (BitVec.ofNat_add _ _).symm]
      · rw [List.length_append, hol']; rfl
      · rw [val_snoc, hol', Nat.mod_eq_of_lt hc, Nat.add_comm a.length i, hv', hv, val_take_succ hy]
        grind
  rintro vs ⟨m1, c1, f1⟩ ⟨rfl, e1, out, hA, hol, hv⟩
  have hA : Arr C s.mem m1 pr N out := hA
  simp only [T, List.getD_cons_zero, List.getD_cons_succ]
  have en : nw a.length + nw b.length = nw (a.length + b.length) := (BitVec.ofNat_add _ _).symm
  obtain ⟨n, hn⟩ : ∃ n, a.length + b.length = n + 1 := ⟨a.length + b.length - 1, by omega⟩
  obtain ⟨z, hz⟩ := get_of (l := out) (j := n) (by omega)
  rw [en, hn, nw_pred', shl_off4]
  have hzl := hA.src.lim.get hz
  have hf : out = out.take n ++ [z] := by
    have : out.take (n + 1) = out := List.take_of_length_le (by omega)
    conv => lhs; rw [← this, List.take_add_one, hz]
    rfl
  have h2 := val_take_succ hz
  rw [List.take_of_length_le (by omega)] at h2
  refine wp_ev (a := nw z) (by exact hA.rd hz) (wp_popS (wp_seqI (fun vs s' => s'.mem = m1 ∧ s'.ffi = f1 ∧ ∃ n, vs.getD 0 0 = nw n ∧ n ≤ out.length ∧
    val (out.take n) = val a * val b ∧ (Top a → Top b → Top (out.take n))) ?_ ?_))
  · refine wp_ite (fun q => wp_pure ⟨rfl, rfl, n, rfl, by omega, ?_, fun ta tb => ?_⟩) fun q => wp_pure ⟨rfl, rfl, n + 1, rfl, by omega, ?_, fun ta tb => ?_⟩
    · obtain rfl : z = 0 := nw_inj hzl (by decide) q
      rw [← hv, h2]; simp
    · obtain rfl : z = 0 := nw_inj hzl (by decide) q
      refine Top.of_ge (n := n - 1) (hA.src.lim.take n) (by rw [List.length_take]; omega) ?_
      have g1 := ta.ge a0; have g2 := tb.ge b0
      have g3 := Nat.mul_le_mul g1 g2
      rw [← Nat.pow_add, ← hv, h2, Nat.mul_zero, Nat.add_zero, ← Nat.mul_add, show a.length - 1 + (b.length - 1) = n - 1 by omega] at g3
      exact g3
    · rw [List.take_of_length_le (by omega)]; exact hv
    · rw [List.take_of_length_le (by omega), hf]
      intro e
      rw [List.getLast?_concat] at e
      exact q (by rw [Option.some.inj e]; rfl)
  · rintro vs ⟨m2, c2, f2⟩ ⟨q1, q2, n, g1, g2, g3, g4⟩
    obtain rfl : m2 = m1 := q1
    obtain rfl : f2 = f1 := q2
    exact wp_pure ⟨e1, out, n, hA, by omega, g1, g2, g3, g4⟩

/-- **`bg_mul`** -/
theorem bg_mul_wp {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hR : Ref X) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) : wp (Nm.l_bg_mul C x y) (NPost C N off L keep (a * b) s) X s := by
  show wp (Nm.s_bg_mul C _ _).1 _ _ _
  dsimp only [Nm.s_bg_mul]
  have lx := hx.lt h; have ly := hy.lt h
  have zero : ∀ {n}, n = 0 → NPost C N off L keep n s 0 s := fun e => ⟨.refl _, fun _ _ _ => rfl, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h, .inl ⟨by omega, by rw [e]; rfl⟩⟩
  refine wp_ite (fun q => ?_) fun q => wp_ite (fun q1 => wp_pure (zero ?_)) fun q1 => wp_ite (fun q2 => wp_pure (zero ?_)) fun q2 => ?_
  · obtain ⟨c1, c2⟩ := or_lt32.mp q
    have ha := lx.1.mp c1; have hb := ly.1.mp c2
    rw [lx.2 ha, ly.2 hb]
    have := bg_from_u64_wp (X := X) (s := s.dec) hC hB hD hX h hf (nw a * nw b)
    have hm : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [show (nw a * nw b).toNat = a * b by rw [BitVec.toNat_mul, nwT ha, nwT hb]; omega] at this
    exact wp_retS (wp_call (this.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
  · rw [(hx.eq h (y := 0) (b := 0) (.inl ⟨by decide, rfl⟩)).mp q1, Nat.zero_mul]
  · rw [(hy.eq h (y := 0) (b := 0) (.inl ⟨by decide, rfl⟩)).mp q2, Nat.mul_zero]
  have na : a ≠ 0 := fun e => q1 ((hx.eq h (y := 0) (b := 0) (.inl ⟨by decide, rfl⟩)).mpr e)
  have nb : b ≠ 0 := fun e => q2 ((hy.eq h (y := 0) (b := 0) (.inl ⟨by decide, rfl⟩)).mpr e)
  refine wp_retS (wp_ld2 (f := fun x => x.getD 1 0) hC hB h hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  have h2 := slot2 hD
  have la0 : 0 < la.length := List.length_pos_iff.mpr fun e => na (by rw [← t.va, e]; rfl)
  have lb0 : 0 < lb.length := List.length_pos_iff.mpr fun e => nb (by rw [← t.vb, e]; rfl)
  refine wp_ev (by exact t.na) (wp_ev (by exact t.nb) (wp_ite (fun _ => wp_throw (hR _)) fun z => ?_))
  have z : ¬ ((33554432 : W) + 1).toNat < (nw la.length + nw lb.length).toNat := z
  rw [show ((33554432 : W) + 1).toNat = 33554433 from rfl, show nw la.length + nw lb.length = nw (la.length + lb.length) from (BitVec.ofNat_add _ _).symm, nwT (by omega)] at z
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.rb) (wp_popS ?_))
  refine wp_call ((bg_mul_raw_wp (s := s1.dec) h2 t.sa t.sb la0 lb0 (by omega) (by decide) (t.pla.apt (k := 2) (by decide) (by decide)) (t.plb.apt (k := 2) (by decide) (by decide))).imp ?_
    fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨e1, out, n, hA, e2, rfl, e3, e4, -⟩
  refine wp_ite (fun _ => wp_throw (hR _)) fun _ => ?_
  have := mk2 (X := X) (s2 := s2.dec) hC hB hX hB1 hf t e1 hA e3 (by omega)
  rw [e4, t.va, t.vb] at this
  exact wp_popS (wp_call (this.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_mul_raw_wp
#print axioms ConPanqueque.Lift.Big.bg_mul_wp
