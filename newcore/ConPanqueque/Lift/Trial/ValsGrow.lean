import ConPanqueque.Lift.Trial.ValsNew

/-!
# Trial: growth of the value index (`vt_grow_ret`), and `intern_new`, `intern`

The index is rebuilt from the rows: the hash of every row is computed again from its words.
-/

namespace ConPanqueque.Lift.Vals
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Memo (M IdxAt Two Buf Apart ZeroFrom slot4 cell slot4_succ slot4_toNat addK
  align8_toNat ne_of_toNat ld32_congr rtab_double_wp rtab_enter_wp relName b2w)

variable {σ : Type}

/-- The two functions of the memo trial are the same text. -/
theorem l_double_eq (C : Ctx) (d : W) :
    l_rtab_double (σ := σ) C d = Memo.l_rtab_double C d := rfl
theorem l_enter_eq (C : Ctx) (d h e : W) :
    l_rtab_enter (σ := σ) C d h e = Memo.l_rtab_enter C d h e := rfl

theorem join_toNat {a b : W} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (b <<< (32 : Nat) ||| a).toNat = b.toNat * 2 ^ 32 + a.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt ha]

theorem lo32_join {a b : W} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    lo32 (b <<< (32 : Nat) ||| a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [lo32, join_toNat ha hb, BitVec.toNat_ofNat]; omega
theorem hi32_join {a b : W} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    hi32 (b <<< (32 : Nat) ||| a) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [hi32, join_toNat ha hb, BitVec.toNat_ofNat]; omega

/-- The two halves of the first word of a plain row. -/
theorem row_ab {C : Ctx} {m : W → W} {i a b : W} (hi : i.toNat < 2 ^ 28)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32)
    (h : ld64 C m (rowV i) = some (b <<< (32 : Nat) ||| a)) :
    ld32 C m (rowV i) = some a ∧ ld32 C m (rowV i + 4) = some b := by
  have r0 := rowV_toNat hi
  have r4 : (rowV i + 4).toNat = 32 * i.toNat + 4 := by rw [← r0]; exact addK _ 4 (by omega)
  have a0 : align8 (rowV i) = rowV i := align8_lo (by omega)
  have a4 : align8 (rowV i + 4) = rowV i := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  unfold ld64 at h
  split at h
  · rename_i hd
    have e := Option.some.inj h
    rw [ld32_eq C _ (by omega), ld32_eq C _ (by omega), a0, a4, ite_eq_left hd, ite_eq_left hd, e,
      ite_eq_left (by omega), ite_eq_right (by omega), lo32_join ha hb, hi32_join ha hb]
    exact ⟨rfl, rfl⟩
  · exact nomatch h

theorem homeV_lt {bits : Nat} (h : bits ≤ 64) (k : VKey) : homeV bits k < 2 ^ bits := by
  rw [homeV, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show bits + (64 - bits) = 64 by omega]
  exact BitVec.isLt _

/-- What growth may write: the descriptor and the two slot areas. -/
def IxOwn (S : ValSt) (a : W) : Prop :=
  (VT.toNat ≤ a.toNat ∧ a.toNat < VT.toNat + 64) ∨
    (S.b.toNat ≤ a.toNat ∧ a.toNat < S.b.toNat + 4 * 2 ^ S.cap) ∨
    (S.nb.toNat ≤ a.toNat ∧ a.toNat < S.nb.toNat + 4 * 2 ^ S.cap)

/-- There is room for another row before the index has to grow. -/
def SlackV (S : ValSt) : Prop := S.n - 2 ^ 27 - 1 < 2 ^ (S.bits - 1)

/-- One step of the hash of a spine. -/
def hstep (h x : W) : W := (h ^^^ x) * 14029467366897019727

theorem foldl_take_succ {l : List W} {j : Nat} {x : W} (h : l[j]? = some x) (z : W) :
    (l.take (j + 1)).foldl hstep z = hstep ((l.take j).foldl hstep z) x := by
  rw [List.take_add_one, h, List.foldl_append]; rfl

/-- **`vt_grow_ret`**: the index is rebuilt with twice the slots; the rows and their ids stay. -/
theorem vt_grow_wp {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : ValSt} {r : W}
    (h : ValRep C s.mem S) (hfull : S.n - 2 ^ 27 - 1 ≤ 2 ^ (S.bits - 1))
    (hf : HintOk s.ffi relName) :
    wp (l_vt_grow_ret C r) (fun w s' => w = r ∧ SameF s.ffi s'.ffi ∧
      (∃ slots, ValRep C s'.mem { S with b := S.nb, nb := S.b, bits := S.bits + 1, slots := slots } ∧
        SlackV { S with b := S.nb, nb := S.b, bits := S.bits + 1, slots := slots }) ∧
      ∀ a, ¬ IxOwn S a → s'.mem a = s.mem a) X s := by
  have eVT : VT.toNat = 68719481216 := rfl
  have eVT24 : (VT + 24).toNat = 68719481240 := rfl
  have eVN : VN.toNat = 68719477768 := rfl
  have eSP : SPP.toNat = 68719477776 := rfl
  have v0 : V0.toNat = 2 ^ 27 := rfl
  have n0 := h.n0; have n1 := h.n1; have sp1 := h.sp1
  have hbh := h.lb.hi; have hbv := h.lb.vn; have hbd := h.two.db
  have hnh := h.lnb.hi; have hnv := h.lnb.vn; have hnd := h.two.dn; have hap := h.two.ap
  have hb0 := h.idx.bits_pos
  simp only [Apart, eVT] at hbv hbd hnv hnd hap
  refine wp_retS (wp_seqS (wp_call ?_))
  rw [l_double_eq]
  refine (rtab_double_wp (s := s.dec) hX h.two hf).imp ?_ fun _ _ _ hx => wp_throw hx
  rintro w ⟨m1, c1, f1⟩ ⟨hf1, two1, zero1, hcnt, hfr⟩
  have hf1 : SameF s.ffi f1 := hf1
  have two1 : Two C m1 VT S.nb S.b (S.bits + 1) S.cap := two1
  have zero1 : ZeroFrom m1 S.nb 0 S.cap := zero1
  have hcnt : m1 (VT + 24) = s.mem (VT + 24) := hcnt
  have hfr : ∀ a : W, (a.toNat < VT.toNat ∨ VT.toNat + 64 ≤ a.toNat) →
    (a.toNat < S.b.toNat ∨ S.b.toNat + 4 * 2 ^ S.cap ≤ a.toNat) → m1 a = s.mem a := hfr
  have hle1 := two1.le
  have hpc : 2 ^ (S.bits + 1) ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) two1.le
  have hp3 : 2 ^ 3 ≤ 2 ^ (S.bits - 1) := Nat.pow_le_pow_right (by decide) (by have := h.two.lo; omega)
  have hp1 : 2 ^ (S.bits + 1) = 2 * 2 ^ S.bits := Nat.pow_succ'
  have hp0 : 2 ^ S.bits = 2 * 2 ^ (S.bits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hcap28 := two1.cap_le
  have hnf := two1.b1.fits; have hna := two1.b1.al
  have low1 : ∀ a : W, a.toNat < 2 ^ 33 → m1 a = s.mem a := fun a ha => hfr a (by omega) (by omega)
  have hVN : m1 VN = BitVec.ofNat 64 S.n := (hfr VN (by omega) (by omega)).trans h.nxt
  have rows1 : ∀ (m2 : W → W), (∀ a : W, a.toNat < 2 ^ 33 → m2 a = s.mem a) →
      ∀ i : W, 2 ^ 27 < i.toNat → i.toNat < S.n → RowAt C m2 S.sp i (S.key i) :=
    fun m2 hm i i1 i2 => (h.rows i i1 i2).frame (by omega) (Nat.le_refl _) sp1
      (fun a a1 a2 a3 => ld32_congr a1 (hm _ (by rw [align8_toNat]; omega)))
      (fun a a1 a2 => hm a (by omega))
  refine wp_pure (wp_ev (a := BitVec.ofNat 64 S.n)
    (by show ld64 C m1 VN = _; rw [ld64, ite_eq_left h.dom.vn, hVN]) (wp_popS ?_))
  refine wp_seqM (fun vs s' => ∃ slots,
    vs = [BitVec.ofNat 64 S.n, BitVec.ofNat 64 S.n, r] ∧ SameF s.ffi s'.ffi ∧
    IdxAt C s'.mem VT S.nb (S.bits + 1) (encV S.key) slots ∧
    OA.Inv S.key (homeV (S.bits + 1)) slots ∧ OA.load slots = S.n - 2 ^ 27 - 1 ∧
    (∀ x : W, (∃ j : Nat, slots[j]? = some (some x)) ↔ 2 ^ 27 < x.toNat ∧ x.toNat < S.n) ∧
    ∀ a : W, (a.toNat < S.nb.toNat ∨ S.nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
      s'.mem a = m1 a) ?_ ?_
  · refine wp_while (fun vs s' => ∃ i slots, 2 ^ 27 < i ∧ i ≤ S.n ∧
      vs = [BitVec.ofNat 64 S.n, BitVec.ofNat 64 i, r] ∧ SameF s.ffi s'.ffi ∧
      IdxAt C s'.mem VT S.nb (S.bits + 1) (encV S.key) slots ∧
      OA.Inv S.key (homeV (S.bits + 1)) slots ∧ OA.load slots = i - 2 ^ 27 - 1 ∧
      (∀ x : W, (∃ j : Nat, slots[j]? = some (some x)) ↔ 2 ^ 27 < x.toNat ∧ x.toNat < i) ∧
      ∀ a : W, (a.toNat < S.nb.toNat ∨ S.nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
        s'.mem a = m1 a) ?_
      ⟨2 ^ 27 + 1, _, by omega, by omega, rfl, hf1, two1.empty zero1 _,
        OA.Inv.empty (Nat.two_pow_pos _) (fun k => homeV_lt (by omega) k),
        by rw [OA.load_replicate],
        fun x => ⟨fun ⟨j, hj⟩ => absurd hj OA.replicate_get, fun h => by omega⟩, fun _ _ => rfl⟩
    rintro vs ⟨m2, c2, f2⟩ ⟨i, slots, i0, hi, rfl, hf2, idx, inv, hload, hids, hkeep⟩
    have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
    have hii : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
    have hf2 : SameF s.ffi f2 := hf2
    have idx : IdxAt C m2 VT S.nb (S.bits + 1) (encV S.key) slots := idx
    have hkeep : ∀ a : W, (a.toNat < S.nb.toNat ∨ S.nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
      m2 a = m1 a := hkeep
    refine ⟨_, rfl, fun h0 => ?_, fun h1 => ?_⟩
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 S.n := b2w.mp h0
      rw [BitVec.lt_def, hin, hii] at this
      obtain rfl : i = S.n := by omega
      exact ⟨slots, rfl, hf2, idx, inv, hload, hids, hkeep⟩
    · have hlt : BitVec.ofNat 64 i < BitVec.ofNat 64 S.n :=
        Decidable.byContradiction fun hc => h1 (b2w.mpr hc)
      rw [BitVec.lt_def, hin, hii] at hlt
      generalize hx : BitVec.ofNat 64 i = x at hii ⊢
      have hrow := rows1 m2 (fun a ha => (hkeep a (by omega)).trans (low1 a ha)) x (by omega) (by omega)
      have hnew : ∀ (j : Nat) y, slots[j]? = some (some y) → S.key y ≠ S.key x := by
        intro j y hy hk
        obtain ⟨y1, y2⟩ := (hids y).mp ⟨j, hy⟩
        obtain ⟨j1, hj1⟩ := (h.ids y).mpr ⟨y1, by omega⟩
        obtain ⟨j2, hj2⟩ := (h.ids x).mpr ⟨by omega, by omega⟩
        obtain rfl := h.inv.uniq j1 j2 y x hj1 hj2 hk
        rw [hj1] at hj2
        obtain rfl := Option.some.inj (Option.some.inj hj2); omega
      -- the hash of the row, from its words
      have tagOk : ∃ t, ld8 C m2 (rowV x + 20) = some t := by
        cases hk : S.key x with
        | row t a b k => rw [hk] at hrow; exact ⟨t, hrow.2.2.1⟩
        | app hd as => rw [hk] at hrow; obtain ⟨p, -, -, -, -, h3, -⟩ := hrow; exact ⟨11, h3⟩
      obtain ⟨t, ht⟩ := tagOk
      refine wp_ev ht (wp_popS (wp_seqM (fun vs s' =>
        vs = [(S.key x).hash, t, rowV x, BitVec.ofNat 64 S.n, x, r] ∧ s'.mem = m2 ∧ s'.ffi = f2)
        ?_ ?_))
      · cases hk : S.key x with
        | row t' a b k =>
          rw [hk] at hrow
          obtain ⟨⟨q1, q2, q3, q4, q5, q6⟩, w0, w1, w2⟩ := hrow
          obtain rfl : t' = t := Option.some.inj (w1.symm.trans ht)
          obtain ⟨ha, hb⟩ := row_ab (by omega) q3 q4 w0
          refine wp_ite (fun e => absurd e q2) fun _ => wp_ev ha (wp_ev hb (wp_popS (wp_seqM
            (fun vs s' => vs = [k, b, a, 0, t', rowV x, BitVec.ofNat 64 S.n, x, r] ∧
              s'.mem = m2 ∧ s'.ffi = f2) (wp_ite (fun e => ?_) fun e => ?_) ?_)))
          · exact wp_ev (w2 e) (wp_pure ⟨rfl, rfl, rfl⟩)
          · rw [q6 e]; exact wp_pure ⟨rfl, rfl, rfl⟩
          · rintro _ ⟨m3, c3, f3⟩ ⟨rfl, hm, hf3⟩
            exact wp_pure ⟨rfl, hm, hf3⟩
        | app hd as =>
          rw [hk] at hrow
          obtain ⟨p, p0, p1, h1, h2, h3, h4, hl, ⟨w, h5, hw⟩, h6, -⟩ := hrow
          obtain rfl : (11 : W) = t := Option.some.inj (h3.symm.trans ht)
          refine wp_ite (fun _ => ?_) fun e => absurd rfl e
          refine wp_ev h5 (wp_ev h4 (wp_ev h1 (wp_popS ?_)))
          rw [hw]
          have hln : (BitVec.ofNat 64 as.length).toNat = as.length := by
            rw [BitVec.toNat_ofNat]; omega
          have hpn : (p <<< (2 : Nat)).toNat = 4 * p.toNat := by
            simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
          have sl : ∀ j, j ≤ as.length → (slot4 (p <<< (2 : Nat)) j).toNat = 4 * p.toNat + 4 * j :=
            fun j hj => by rw [slot4_toNat (n := as.length) (by omega) hj, hpn]
          have hend : p <<< (2 : Nat) + BitVec.ofNat 64 as.length <<< (2 : Nat) =
              slot4 (p <<< (2 : Nat)) as.length := by rw [Memo.slot4_shift, hln]
          rw [hend]
          generalize hz : (hd ^^^ BitVec.ofNat 64 as.length <<< (40 : Nat) ^^^ 181) *
            11400714819323198485 = z
          refine wp_seqM (fun vs s' => vs = [slot4 (p <<< (2 : Nat)) as.length,
            slot4 (p <<< (2 : Nat)) as.length, BitVec.ofNat 64 as.length, as.foldl hstep z, 11,
            rowV x, BitVec.ofNat 64 S.n, x, r] ∧ s'.mem = m2 ∧ s'.ffi = f2) ?_ ?_
          · refine wp_while (fun vs s' => ∃ j, j ≤ as.length ∧
              vs = [slot4 (p <<< (2 : Nat)) as.length, slot4 (p <<< (2 : Nat)) j,
                BitVec.ofNat 64 as.length, (as.take j).foldl hstep z, 11, rowV x,
                BitVec.ofNat 64 S.n, x, r] ∧ s'.mem = m2 ∧ s'.ffi = f2) ?_
              ⟨0, Nat.zero_le _, by simp [slot4, rowV], rfl, rfl⟩
            rintro vs ⟨m3, c3, f3⟩ ⟨j, hj, rfl, hm, hf3⟩
            obtain rfl : m3 = m2 := hm
            obtain rfl : f3 = f2 := hf3
            have s1 := sl j hj; have s2 := sl _ (Nat.le_refl as.length)
            refine ⟨_, rfl, fun e0 => ?_, fun e1 => ?_⟩
            · have : ¬ slot4 (p <<< (2 : Nat)) j < slot4 (p <<< (2 : Nat)) as.length := b2w.mp e0
              rw [BitVec.lt_def, s1, s2] at this
              obtain rfl : j = as.length := by omega
              exact ⟨by rw [List.take_length], rfl, rfl⟩
            · have : slot4 (p <<< (2 : Nat)) j < slot4 (p <<< (2 : Nat)) as.length :=
                Decidable.byContradiction fun hc => e1 (b2w.mpr hc)
              rw [BitVec.lt_def, s1, s2] at this
              have hjl : j < as.length := by omega
              have hget : as[j]? = some as[j] := List.getElem?_eq_getElem hjl
              refine wp_ev (h6 j _ hget) (wp_pure ⟨j + 1, hjl, ?_, rfl, rfl⟩)
              rw [foldl_take_succ hget, ← slot4_succ]; rfl
          · rintro _ ⟨m3, c3, f3⟩ ⟨rfl, hm, hf3⟩
            refine wp_pure ⟨?_, hm, hf3⟩
            subst hz; rfl
      · rintro _ ⟨m3, c3, f3⟩ ⟨rfl, hm, hf3⟩
        obtain rfl : m3 = m2 := hm
        obtain rfl : f3 = f2 := hf3
        refine wp_seqS (wp_call ?_)
        rw [l_enter_eq]
        have hx0 : x ≠ V0 := ne_of_toNat (by omega)
        refine (rtab_enter_wp (s := St.dec ⟨m3, c3, f3⟩) (d := VT) (hh := (S.key x).hash)
          (e := encV S.key) idx inv x rfl hnew
          (encV_ne hx0 (by omega) (by omega)) (encV_lo (by omega) (by omega))).imp ?_
          fun _ _ _ hx => hx.elim
        rintro w ⟨m4, c4, f4⟩ ⟨-, hf4, idx4, j, hj, -, hw4⟩
        obtain rfl : f4 = f3 := hf4
        have hroom : OA.load slots + 1 < slots.length := by
          rw [idx.len, hload]
          have : 2 ^ 1 ≤ 2 ^ S.bits := Nat.pow_le_pow_right (by decide) hb0
          omega
        obtain ⟨inv4, -, hm4⟩ := OA.put_inv inv x hroom
        obtain ⟨j', hp'⟩ : ∃ j', OA.probe S.key slots (homeV (S.bits + 1) (S.key x)) (S.key x)
            slots.length 0 = some (j', none) :=
          (OA.probe_miss inv hnew).elim fun _ h => ⟨_, h.2.1⟩
        have hput : OA.put S.key (homeV (S.bits + 1)) slots x = slots.set j' (some x) := by
          rw [OA.put, hp']
        refine wp_pure (wp_pure ⟨i + 1, _, by omega, by omega, ?_, hf2, idx4, inv4, ?_, fun y => ?_,
          fun a ha => ?_⟩)
        · have : x + 1 = BitVec.ofNat 64 (i + 1) := by
            rw [← hx]; apply BitVec.eq_of_toNat_eq
            have h1w : (1 : W).toNat = 1 := rfl
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
          exact congrArg (fun z => [BitVec.ofNat 64 S.n, z, r]) this
        · rw [hput, OA.load_set_none _ _ (OA.probe_sound _ _ hp').1, hload]; omega
        · rw [hm4 y]
          constructor
          · rintro (rfl | ⟨-, hy⟩)
            · omega
            · have := (hids y).mp hy; omega
          · rintro ⟨y1, y2⟩
            by_cases hy : y.toNat = i
            · exact .inl (BitVec.eq_of_toNat_eq (by omega))
            · obtain ⟨j', hj'⟩ := (hids y).mpr ⟨y1, by omega⟩
              exact .inr ⟨hnew j' y hj', j', hj'⟩
        · have q := slot4_toNat (b := S.nb) (j := j) (n := 2 ^ (S.bits + 1)) (by omega) (by omega)
          have q2 := align8_toNat (slot4 S.nb j)
          exact (hw4 a (ne_of_toNat (by omega))).trans (hkeep a ha)
  · rintro _ ⟨m2, c2, f2⟩ ⟨slots, rfl, hf2, idx, inv, hload, hids, hkeep⟩
    have hkeep : ∀ a : W, (a.toNat < S.nb.toNat ∨ S.nb.toNat + 4 * 2 ^ (S.bits + 1) ≤ a.toNat) →
      m2 a = m1 a := hkeep
    have low2 : ∀ a : W, a.toNat < 2 ^ 33 → m2 a = s.mem a :=
      fun a ha => (hkeep a (by omega)).trans (low1 a ha)
    refine wp_pure ⟨rfl, hf2, ⟨slots, {
      dom := h.dom
      lb := h.lnb
      lnb := h.lb
      two := two1.frame (fun a a1 a2 a3 => hkeep a (by omega)) (fun a a1 a2 => hkeep a (by omega))
        (fun a a1 a2 => hkeep a (by omega))
      idx := idx
      inv := inv
      nxt := (hkeep VN (by omega)).trans hVN
      n0 := n0
      n1 := n1
      spw := ((hkeep SPP (by omega)).trans (hfr SPP (by omega) (by omega))).trans h.spw
      sp0 := h.sp0
      sp1 := sp1
      cnt := ((hkeep (VT + 24) (by omega)).trans hcnt).trans h.cnt
      room := hload
      ids := hids
      rows := rows1 m2 low2 }, ?_⟩, fun a ha => ?_⟩
    · show S.n - 2 ^ 27 - 1 < 2 ^ (S.bits + 1 - 1)
      rw [Nat.add_sub_cancel]
      have := Nat.two_pow_pos (S.bits - 1); omega
    · simp only [IxOwn] at ha
      exact (hkeep a (by omega)).trans (hfr a (by omega) (by omega))

/-! ### `intern_new` and `intern` -/

/-- The depth a new row gets, as the program reads it. -/
def VdIs (C : Ctx) (m : W → W) (tag a b vd : W) : Prop :=
  (tag = 7 → vd = a + 1) ∧ (tag = 12 → ld32 C m (b <<< (5 : Nat) + 12) = some vd) ∧
    (8 ≤ tag → tag ≠ 12 → ld32 C m (b <<< (3 : Nat) + 4) = some vd) ∧
    (tag ≠ 7 → ¬ 8 ≤ tag → vd = 0)

/-- `m'` is `m` with a new row for `k`: its id is the old `S.n`, its words are `w1` (head and
depth) and `w2` (tag, flags, argument count), its memo columns are empty, and nothing else changed
but the index and the counters. -/
def Fresh (C : Ctx) (m m' : W → W) (S : ValSt) (k : VKey) (w1 w2 : W) : Prop :=
  (∃ S', ValRep C m' S' ∧ SlackV S' ∧ S'.n = S.n + 1 ∧ S'.sp = S.sp ∧ S'.cap = S.cap ∧
    S'.key = updK S.key (BitVec.ofNat 64 S.n) k ∧ ∀ a, IxOwn S' a ↔ IxOwn S a) ∧
  m' (rowV (BitVec.ofNat 64 S.n) + 8) = w1 ∧ m' (rowV (BitVec.ofNat 64 S.n) + 16) = w2 ∧
  m' (rowV (BitVec.ofNat 64 S.n) + 24) = 0 ∧
  m' (auxV (BitVec.ofNat 64 S.n)) = 0 ∧ m' (auxV (BitVec.ofNat 64 S.n) + 8) = 0 ∧
  ld32 C m' (tyA (BitVec.ofNat 64 S.n)) = some 0 ∧
  (∀ a : W, a.toNat % 4 = 0 → 312995741696 + 2 ^ 29 ≤ a.toNat →
    a.toNat < 312995741696 + 2 ^ 30 → a ≠ tyA (BitVec.ofNat 64 S.n) → ld32 C m' a = ld32 C m a) ∧
  ∀ a, ¬ IxOwn S a → a ≠ VN → a ≠ align8 (tyA (BitVec.ofNat 64 S.n)) →
    ¬ (16 * S.n ≤ a.toNat ∧ a.toNat < 16 * S.n + 16) →
    ¬ (32 * S.n ≤ a.toNat ∧ a.toNat < 32 * S.n + 32) → m' a = m a

theorem lo32_or_shl {k v : W} (hk : k.toNat < 2 ^ 32) : lo32 (k ||| v <<< (32 : Nat)) = k := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (v <<< (32 : Nat)).toNat % 2 ^ 32 = 0 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h2 : (4294967296 : Nat) = 2 ^ 32 := rfl
  rw [lo32, BitVec.toNat_ofNat, h2, BitVec.toNat_or, Nat.or_mod_two_pow, h1, Nat.or_zero]; omega

/-! The projections of the new store, by rewriting: comparing the two stores by evaluation would
make the kernel run the hash function. -/

theorem ixOwn_push {S : ValSt} {k : VKey} {sp : Nat} {a : W} :
    IxOwn (S.push k sp) a ↔ IxOwn S a := by simp only [IxOwn, ValSt.push]

theorem ixOwn_swap {S T : ValSt} {a : W} (hb : T.b = S.nb) (hn : T.nb = S.b)
    (hc : T.cap = S.cap) : IxOwn T a ↔ IxOwn S a := by
  simp only [IxOwn, hb, hn, hc]; exact or_congr Iff.rfl Or.comm

theorem key_push {S : ValSt} {k : VKey} {sp : Nat} :
    (S.push k sp).key = updK S.key (BitVec.ofNat 64 S.n) k := by simp only [ValSt.push]

/-- The address of the type column, as the text computes it. -/
theorem tyA_text (i : W) :
    68719476736 + (312995741696 - 68719476736) + i <<< (2 : Nat) = tyA i := by
  rw [show (68719476736 + (312995741696 - 68719476736) : W) = TYB from by decide, tyA]

theorem slack_push {S : ValSt} {k : VKey} {sp x : Nat} (hx : x = S.n - 2 ^ 27) (h0 : 2 ^ 27 < S.n)
    (h : x < 2 ^ (S.bits - 1)) : SlackV (S.push k sp) := by
  simp only [SlackV, ValSt.push]; omega

theorem full_push {S : ValSt} {k : VKey} {sp : Nat} (h : S.n - 2 ^ 27 - 1 < 2 ^ (S.bits - 1))
    (h0 : 2 ^ 27 < S.n) :
    (S.push k sp).n - 2 ^ 27 - 1 ≤ 2 ^ ((S.push k sp).bits - 1) := by
  simp only [ValSt.push]; omega

theorem intern_new_wp {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : ValSt} {tag a b k vd : W} {j : Nat}
    (h : ValRep C s.mem S) (hs : SlackV S) (hp : Plain tag a b k)
    (hvd : VdIs C s.mem tag a b vd)
    (hpr : OA.probe S.key S.slots (homeV S.bits (.row tag a b k)) (.row tag a b k)
      S.slots.length 0 = some (j, none))
    (hf : HintOk s.ffi relName) :
    wp (l_intern_new C tag a b k (slot4 S.b j) (hrow tag a b k &&& M))
      (fun w s' => w = BitVec.ofNat 64 S.n ∧ SameF s.ffi s'.ffi ∧
        Fresh C s.mem s'.mem S (.row tag a b k) (k ||| vd <<< (32 : Nat)) (tag <<< (32 : Nat))) X s := by
  have eVT : VT.toNat = 68719481216 := rfl
  have eVN : VN.toNat = 68719477768 := rfl
  have eSP : SPP.toNat = 68719477776 := rfl
  have n0 := h.n0; have n1 := h.n1; have sp1 := h.sp1
  have hbh := h.lb.hi; have hbv := h.lb.vn; have hbd := h.two.db; have hbt := h.lb.ty
  have hnh := h.lnb.hi; have hnv := h.lnb.vn; have hnd := h.two.dn; have hnt := h.lnb.ty
  simp only [Apart, eVT] at hbv hbd hbt hnv hnd hnt
  have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) h.two.le
  have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  obtain ⟨d1, d2, d3, d4⟩ := hvd
  refine wp_ev (a := BitVec.ofNat 64 S.n)
    (by show ld64 C s.mem VN = _; rw [ld64, ite_eq_left h.dom.vn, h.nxt])
    (wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_)
  have hcap : S.n + 1 < 2 ^ 28 := by
    have hc : ¬ (268435455 : W) ≤ BitVec.ofNat 64 S.n := hcap
    have e : (268435455 : W).toNat = 268435455 := rfl
    rw [BitVec.le_def, hin, e] at hc; omega
  refine wp_retS (wp_seqM (fun vs s' => vs = [k, vd, BitVec.ofNat 64 S.n, 68719476736, tag, a, b, k,
    slot4 S.b j, hrow tag a b k &&& M] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
  · refine wp_ite (fun e => ?_) fun e => wp_ite (fun e2 => wp_ite (fun e3 => ?_) fun e3 => ?_) fun e2 => ?_
    · rw [d1 e, p6 (by rw [e]; decide)]; exact wp_pure ⟨rfl, rfl, rfl⟩
    · exact wp_ev (d2 e3) (wp_pure ⟨rfl, rfl, rfl⟩)
    · rw [p6 e3]; exact wp_ev (d3 e2 e3) (wp_pure ⟨rfl, rfl, rfl⟩)
    · rw [d4 e e2, p6 (fun e3 => e2 (by rw [e3]; decide))]; exact wp_pure ⟨rfl, rfl, rfl⟩
  rintro _ ⟨m0, c0, f0⟩ ⟨rfl, hm, hf0⟩
  obtain rfl : m0 = s.mem := hm
  obtain rfl : f0 = s.ffi := hf0
  generalize hi : BitVec.ofNat 64 S.n = i at hin ⊢
  have r0 := rowV_toNat (i := i) (by omega)
  have r8 : (rowV i + 8).toNat = 32 * S.n + 8 := by rw [← hin, ← r0]; exact addK _ 8 (by omega)
  have r16 : (rowV i + 16).toNat = 32 * S.n + 16 := by
    rw [← hin, ← r0]; exact addK _ 16 (by omega)
  have r20 : (rowV i + 20).toNat = 32 * S.n + 20 := by
    rw [← hin, ← r0]; exact addK _ 20 (by omega)
  have r24 : (rowV i + 24).toNat = 32 * S.n + 24 := by
    rw [← hin, ← r0]; exact addK _ 24 (by omega)
  refine wp_st64 (h.dom.lo (rowV i) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (h.dom.lo (rowV i + 8) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (h.dom.lo (rowV i + 16) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (h.dom.lo (rowV i + 24) (by omega) (by omega) (by omega)) ?_
  show wp _ _ _ ⟨upd1 (upd1 (upd1 (upd1 s.mem (rowV i) (a ||| b <<< (32 : Nat)))
    (rowV i + 8) (k ||| vd <<< (32 : Nat))) (rowV i + 16) (tag <<< (32 : Nat)))
    (rowV i + 24) 0, c0, s.ffi⟩
  generalize hm3 : upd1 _ (rowV i + 24) _ = m3
  have x0 : m3 (rowV i) = a ||| b <<< (32 : Nat) := by
    subst hm3
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)),
      upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have x8 : m3 (rowV i + 8) = k ||| vd <<< (32 : Nat) := by
    subst hm3
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have x16 : m3 (rowV i + 16) = tag <<< (32 : Nat) := by
    subst hm3; rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have x24 : m3 (rowV i + 24) = 0 := by subst hm3; rw [upd1_self]
  have xo : ∀ c : W, (c.toNat < 32 * S.n ∨ 32 * S.n + 32 ≤ c.toNat) → m3 c = s.mem c :=
    fun c hc => by
      subst hm3
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)),
        upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
  clear hm3
  have hrow : RowAt C m3 S.sp i (.row tag a b k) := by
    refine ⟨⟨p1, p2, p3, p4, p5, p6⟩, ?_, ?_, fun _ => ?_⟩
    · rw [ld64, ite_eq_left (h.dom.lo (rowV i) (by omega) (by omega) (by omega)), x0, BitVec.or_comm]
    · have w20 : align8 (rowV i + 20) = rowV i + 16 :=
        BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
      rw [ld8_eq, w20, ite_eq_left (h.dom.lo (rowV i + 16) (by omega) (by omega) (by omega)), x16,
        show (rowV i + 20).toNat % 8 = 4 by omega]
      refine congrArg some (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    · have w8 : align8 (rowV i + 8) = rowV i + 8 := align8_lo (by omega)
      rw [ld32_eq C _ (by omega), w8,
        ite_eq_left (h.dom.lo (rowV i + 8) (by omega) (by omega) (by omega)),
        ite_eq_left (by omega), x8, lo32_or_shl p5]
  have hP := h.push (m3 := m3) (k := .row tag a b k) (sp := S.sp) hcap hs (Nat.le_refl _) sp1 hpr
    (fun c _ hc _ => xo c hc) (fun c c1 c2 c3 => ld32_congr c1 (xo _ (by rw [align8_toNat]; omega)))
    ((xo SPP (by omega)).trans h.spw) (by rw [hi]; exact hrow)
  rw [hi] at hP
  obtain ⟨m4, m5, m6, m7, m8, m9, e4, e5, e6, e7, e8, ec, e9, hR, z0, z8, zt, gt, fr⟩ := hP
  rw [show (VKey.row tag a b k).hash = Vals.hrow tag a b k from rfl] at e8
  rw [← tyA_text] at e6
  refine wp_upd (m := m4) e4 (wp_upd (m := m5) e5 (wp_upd (m := m6) e6 (wp_upd (m := m7) e7
    (wp_upd (m := m8) e8 (wp_ev ec (wp_upd (m := m9) e9 ?_))))))
  -- the row's own words are as written
  have row9 : ∀ c : W, 32 * S.n ≤ c.toNat → c.toNat < 32 * S.n + 32 → m9 c = m3 c :=
    fun c c1 c2 => fr c (by
      have q := tyA_toNat (i := i) (by omega)
      have q2 := align8_toNat (tyA i)
      have q3 : (VT + 24).toNat = 68719481240 := rfl
      unfold Post; rw [hi]
      rintro (rfl | rfl | ⟨u1, u2⟩ | rfl | ⟨u1, u2⟩) <;> omega)
  have out9 : ∀ c : W, ¬ IxOwn S c → c ≠ VN → c ≠ align8 (tyA i) →
      ¬ (16 * S.n ≤ c.toNat ∧ c.toNat < 16 * S.n + 16) →
      ¬ (32 * S.n ≤ c.toNat ∧ c.toNat < 32 * S.n + 32) → m9 c = s.mem c :=
    fun c c1 c2 c3 c4 c5 => by
      simp only [IxOwn, eVT] at c1
      refine (fr c ?_).trans (xo c (by omega))
      have q3 : (VT + 24).toNat = 68719481240 := rfl
      unfold Post; rw [hi]
      rintro (rfl | rfl | ⟨u1, u2⟩ | rfl | ⟨u1, u2⟩)
      · exact c2 rfl
      · omega
      · omega
      · exact c3 rfl
      · omega
  have hlim : ld64 C m9 (VT + 32) = some (BitVec.ofNat 64 (2 ^ (S.bits - 1))) := by
    rw [ld64, ite_eq_left (hR.two.d_dom _ (by decide) (by decide) (by decide))]
    exact congrArg some hR.two.p4
  have hin1 : (BitVec.ofNat 64 (S.n - 2 ^ 27 - 1) + 1).toNat = S.n - 2 ^ 27 := by
    have h1w : (1 : W).toNat = 1 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
  have hl2 : (BitVec.ofNat 64 (2 ^ (S.bits - 1))).toNat = 2 ^ (S.bits - 1) := by
    have : 2 ^ (S.bits - 1) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide)
      (by have := h.idx.bits_le; omega)
    have h0 := Nat.two_pow_pos (S.bits - 1)
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold SlackV at hs
  refine wp_ev hlim (wp_ite (fun hge => ?_) fun hlt => ?_)
  · -- the index is full: it grows
    have hfull : (S.push (.row tag a b k) S.sp).n - 2 ^ 27 - 1 ≤
        2 ^ ((S.push (.row tag a b k) S.sp).bits - 1) := full_push hs n0
    refine wp_popS (wp_call ((vt_grow_wp (s := St.dec ⟨m9, c0, s.ffi⟩) (r := i) hX hR hfull hf).imp
      ?_ fun _ _ _ hx => wp_throw hx))
    rintro w ⟨m10, c10, f10⟩ ⟨rfl, hf10, ⟨slots, hR', hS'⟩, hfr⟩
    have hfr : ∀ c, ¬ IxOwn S c → m10 c = m9 c := fun c hc => hfr c fun h => hc (ixOwn_push.mp h)
    have away : ∀ c : W, c.toNat < 2 ^ 33 → ¬ IxOwn S c := fun c hc => by
      simp only [IxOwn, eVT]; omega
    have q := tyA_toNat (i := w) (by omega)
    have tyaway : ∀ c : W, 312995741696 + 2 ^ 29 ≤ c.toNat → c.toNat < 312995741696 + 2 ^ 30 →
        ¬ IxOwn S (align8 c) := fun c c1 c2 => by
      have := align8_toNat c
      simp only [IxOwn, eVT]; omega
    have a0 := auxV_toNat (i := w) (by omega)
    have a8 : (auxV w + 8).toNat = 16 * S.n + 8 := by rw [← hin, ← a0]; exact addK _ 8 (by omega)
    refine wp_pure ⟨rfl, hf10, ?_⟩
    unfold Fresh; rw [hi]
    refine ⟨⟨_, hR', hS', rfl, rfl, rfl, by rw [← hi]; exact key_push (sp := S.sp), fun c => ixOwn_swap rfl rfl rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      fun c c1 c2 c3 c4 => ?_, fun c c1 c2 c3 c4 c5 => (hfr c c1).trans (out9 c c1 c2 c3 c4 c5)⟩
    · show m10 _ = _; rw [hfr _ (away _ (by omega)), row9 _ (by omega) (by omega), x8]
    · show m10 _ = _; rw [hfr _ (away _ (by omega)), row9 _ (by omega) (by omega), x16]
    · show m10 _ = _; rw [hfr _ (away _ (by omega)), row9 _ (by omega) (by omega), x24]
    · show m10 _ = _; rw [hfr _ (away _ (by omega)), z0]
    · show m10 _ = _; rw [hfr _ (away _ (by omega)), z8]
    · exact (ld32_congr (by omega) (hfr _ (tyaway _ (by omega) (by omega)))).trans zt
    · exact ((ld32_congr c1 (hfr _ (tyaway _ c2 c3))).trans (gt c c1 c2 c3 c4)).trans
        (ld32_congr c1 (xo _ (by rw [align8_toNat]; omega)))
  · have hlt : ¬ BitVec.ofNat 64 (2 ^ (S.bits - 1)) ≤ BitVec.ofNat 64 (S.n - 2 ^ 27 - 1) + 1 := hlt
    rw [BitVec.le_def, hin1, hl2] at hlt
    refine wp_pure ⟨rfl, SameF.refl _, ?_⟩
    show Fresh C s.mem m9 S _ _ _
    unfold Fresh; rw [hi]
    refine ⟨⟨_, hR, ?_, rfl, rfl, rfl, by rw [← hi]; exact key_push, fun c => ixOwn_push⟩, ?_, ?_, ?_, z0, z8, zt,
      fun c c1 c2 c3 c4 => (gt c c1 c2 c3 c4).trans
        (ld32_congr c1 (xo _ (by rw [align8_toNat]; omega))), out9⟩
    · exact slack_push rfl n0 (Nat.lt_of_not_le hlt)
    · show m9 _ = _; rw [row9 _ (by omega) (by omega), x8]
    · show m9 _ = _; rw [row9 _ (by omega) (by omega), x16]
    · show m9 _ = _; rw [row9 _ (by omega) (by omega), x24]

/-- **`intern`**: the id of the row with these words if there is one (nothing changes), else a new
row, whose id is the next one. -/
theorem intern_spec {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : ValSt} {tag a b k vd : W}
    (h : ValRep C s.mem S) (hs : SlackV S) (hp : Plain tag a b k)
    (hvd : VdIs C s.mem tag a b vd) (hf : HintOk s.ffi relName) :
    wp (l_intern C tag a b k) (fun w s' => SameF s.ffi s'.ffi ∧
      ((s'.mem = s.mem ∧ 2 ^ 27 < w.toNat ∧ w.toNat < S.n ∧ S.key w = .row tag a b k) ∨
        ((∀ i : W, 2 ^ 27 < i.toNat → i.toNat < S.n → S.key i ≠ .row tag a b k) ∧
          w = BitVec.ofNat 64 S.n ∧ Fresh C s.mem s'.mem S (.row tag a b k)
            (k ||| vd <<< (32 : Nat)) (tag <<< (32 : Nat))))) X s := by
  refine intern_wp h.toIdx hp (fun i c hg => ?_) fun j c _ hpr => ?_
  · obtain ⟨hj, hk⟩ := (OA.get_some_iff h.inv).mp hg
    obtain ⟨i1, i2⟩ := (h.ids i).mp hj
    exact ⟨SameF.refl _, .inl ⟨rfl, i1, i2, hk⟩⟩
  · have hnone : OA.get S.key (homeV S.bits) S.slots (.row tag a b k) = none := by rw [OA.get, hpr]
    have habs := (OA.get_none_iff h.inv).mp hnone
    refine (intern_new_wp (s := ⟨s.mem, c, s.ffi⟩) hX h hs hp hvd hpr hf).imp ?_ fun _ _ _ hx => hx
    rintro w s' ⟨hw, hf', hF⟩
    refine ⟨hf', .inr ⟨fun i i1 i2 => ?_, hw, hF⟩⟩
    obtain ⟨j', hj'⟩ := (h.ids i).mpr ⟨i1, i2⟩
    exact habs j' i hj'

end ConPanqueque.Lift.Vals

#print axioms ConPanqueque.Lift.Vals.vt_grow_wp
#print axioms ConPanqueque.Lift.Vals.intern_spec
