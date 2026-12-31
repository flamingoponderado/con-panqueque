import ConPanqueque.Lift.Trial.LnCls
import ConPanqueque.Lift.Trial.ByteSt

/-!
# Trial: characters written as UTF-8

The loop of `fe_name_slow`: the characters at `FE_SCR` are encoded into the name pool.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche.Json

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- One more byte. -/
theorem bt_put (hA : DomAll C) {m : W → W} {a : W} {l : List UInt8} (h : Ats (Bt m a) 0 l) (a1 : 2 ^ 31 ≤ a.toNat) (a2 : a.toNat + l.length < 335007449088) {w : W} {v : Nat} (hw : w = nw v) (hv : v < 256) :
    ∃ m', st8 C m (a + nw l.length) w = some m' ∧ Ats (Bt m' a) 0 (l ++ [UInt8.ofNat v]) ∧ ∀ c, c ≠ align8 (a + nw l.length) → m' c = m c := by
  subst hw
  have en : ∀ k, k ≤ l.length → (a + nw k).toNat = a.toNat + k := fun k hk => off_nat (by omega)
  have d : ∀ k, k ≤ l.length → C.dom (align8 (a + nw k)) = true := fun k hk => by
    have := en k hk; have := align8_toNat (a + nw k)
    exact hA _ (by omega) (by omega) (by omega)
  obtain ⟨m', e1, e2, e3, e4, -⟩ := st8_frame (C := C) (m := m) (a := a + nw l.length) (nw v) (d _ (Nat.le_refl _))
  refine ⟨m', e1, ?_, e3⟩
  refine Ats.app' (l' := [UInt8.ofNat v]) (e := l.length) (fun i hi => ?_) (.one ?_) (Nat.zero_add _).symm
  · rw [← h i hi, Nat.zero_add]
    have := e4 (a + nw i) fun c => by have := congrArg BitVec.toNat c; rw [en i (Nat.le_of_lt hi), en _ (Nat.le_refl _)] at this; omega
    rw [ld8_bt _ (d i (Nat.le_of_lt hi)), ld8_bt _ (d i (Nat.le_of_lt hi))] at this
    have b1 := Bt_lt m' a i; have b2 := Bt_lt m a i
    exact (nw_eq (by omega) (by omega)).1 (Option.some.inj this)
  · rw [ld8_bt _ (d _ (Nat.le_refl _)), nw64 (by omega), Nat.mod_eq_of_lt hv] at e2
    have b1 := Bt_lt m' a l.length
    rw [u8_nat hv]; exact (nw_eq (by omega) (by omega)).1 (Option.some.inj e2)

theorem or_lead : (∀ x, x < 32 → (192 : W) ||| nw x = nw (x + 192)) ∧ (∀ x, x < 16 → (224 : W) ||| nw x = nw (x + 224)) ∧ (∀ x, x < 8 → (240 : W) ||| nw x = nw (x + 240)) ∧ ∀ x, x < 64 → (128 : W) ||| nw x = nw (x + 128) := by
  decide +kernel

theorem shr_nw {v : Nat} (hv : v < 2 ^ 64) (k : Nat) : nw v >>> k = nw (v / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, nw64 hv, nw64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv), Nat.shiftRight_eq_div_pow]

theorem and63 {v : Nat} (hv : v < 2 ^ 64) : nw v &&& 63 = nw (v % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nw64 hv, nw64 (by omega), show (63 : W).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The state of the encoding after `cs`. -/
structure EnS (C : Ctx) (a : W) (s s' : St σ) (cs : List Char) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, (q.toNat < a.toNat ∨ a.toNat + 4 * cs.length + 8 ≤ q.toNat) → s'.mem q = s.mem q
  txt : Ats (Bt s'.mem a) 0 (cs.flatMap String.utf8EncodeChar)
  len : (cs.flatMap String.utf8EncodeChar).length ≤ 4 * cs.length

theorem enc_wp (hA : DomAll C) {s : St σ} {cs : List Char} {a : W} {R : List W} (h : ArgsAt C s.mem 132070244352 ((cs.map Char.toNat).map nw)) (hl : cs.length ≤ 268435452) (a8 : a.toNat % 8 = 0) (a1 : 2 ^ 31 ≤ a.toNat)
    (a2 : a.toNat + 4 * cs.length + 16 < 119185342464) {Q : SR → St σ → Prop}
    (hK : ∀ s', EnS C a s s' cs → Q (.norm (nw cs.length :: (a + nw (cs.flatMap String.utf8EncodeChar).length) :: a :: nw cs.length :: R)) s') :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 3 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (132070244352 + x.getD 0 0 <<< 2)) fun v => PM.popS List.tail
      ((if v < 128 then PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0) v) (PM.pure (SR.norm (v :: x.set 1 (x.getD 1 0 + 1))))
        else if v < 2048 then PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0) (192 ||| v >>> 6)) (PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0 + 1) (128 ||| v &&& 63)) (PM.pure (SR.norm (v :: x.set 1 (x.getD 1 0 + 2)))))
        else if v < 65536 then PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0) (224 ||| v >>> 12)) (PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0 + 1) (128 ||| v >>> 6 &&& 63)) (PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0 + 2) (128 ||| v &&& 63)) (PM.pure (SR.norm (v :: x.set 1 (x.getD 1 0 + 3))))))
        else PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0) (240 ||| v >>> 18)) (PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0 + 1) (128 ||| v >>> 12 &&& 63)) (PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0 + 2) (128 ||| v >>> 6 &&& 63))
          (PM.upd (fun x_1 => st8 C x_1 (x.getD 1 0 + 3) (128 ||| v &&& 63)) (PM.pure (SR.norm (v :: x.set 1 (x.getD 1 0 + 4)))))))).seqS fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))))
      (0 :: a :: a :: nw cs.length :: R)) Q X s := by
  refine wp_while (fun vs s' => ∃ j, j ≤ cs.length ∧ vs = nw j :: (a + nw ((cs.take j).flatMap String.utf8EncodeChar).length) :: a :: nw cs.length :: R ∧ EnS C a s s' (cs.take j)) ?_
    ⟨0, Nat.zero_le _, by rw [show a + nw ((cs.take 0).flatMap String.utf8EncodeChar).length = a from BitVec.add_zero a]; rfl, rfl, fun _ _ => rfl, .nil _ _, Nat.zero_le _⟩
  rintro _ ⟨m1, k1, f1⟩ ⟨j, hj, rfl, J⟩
  refine ⟨if j < cs.length then 1 else 0, by simp only [List.getD_cons_zero, List.getD_cons_succ, nw_lt (a := j) (b := cs.length) (by omega) (by omega)], fun c => ?_, fun c => ?_⟩
  · have : ¬ j < cs.length := fun z => by rw [ite_eq_left z] at c; exact absurd c (by decide)
    obtain rfl : j = cs.length := by omega
    rw [List.take_length] at J ⊢
    exact hK _ J
  have jl : j < cs.length := Decidable.not_not.mp fun z => c (ite_eq_right z)
  obtain ⟨c, hc⟩ : ∃ c, cs[j]? = some c := ⟨_, List.getElem?_eq_getElem jl⟩
  have et : cs.take (j + 1) = cs.take j ++ [c] := by rw [List.take_add_one, hc]; rfl
  have lt : (cs.take j).length = j := by rw [List.length_take]; omega
  obtain ⟨jf, js, jt, jl4⟩ := J
  rw [lt] at js jl4
  dsimp only at jf js jt
  have e1 : (132070244352 + nw j <<< (2 : Nat) : W) = slot4 132070244352 j := slot4_shl _ _
  have hv : ld32 C m1 (132070244352 + nw j <<< (2 : Nat)) = some (nw c.toNat) := by
    have ha := h.rd j (nw c.toNat) (by rw [List.getElem?_map, List.getElem?_map, hc]; rfl)
    have t4 : (slot4 132070244352 j).toNat = 132070244352 + 4 * j := slot4_toNat (n := j) (by rw [show (132070244352 : W).toNat = 132070244352 from rfl]; omega) (Nat.le_refl _)
    have := align8_toNat (slot4 132070244352 j)
    rw [e1, ← ha]; exact ConPanqueque.Lift.Memo.ld32_congr (by omega) (js _ (by omega))
  show wp _ _ _ _
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  refine wp_ev hv (wp_popS (wp_seqS ?_))
  have cv : c.toNat < 0x110000 := by have := c.valid; rcases this with h | h <;> · have : c.toNat = c.val.toNat := rfl; omega
  generalize hl0 : (cs.take j).flatMap String.utf8EncodeChar = l at jt jl4
  have he := ConLeche.Model.Utf8Cert.enc c
  obtain ⟨o1, o2, o3, o4⟩ := or_lead
  -- what is left when the bytes are written
  have fin : ∀ (m' : W → W) (ck : Nat) (b : List UInt8) (u : W), String.utf8EncodeChar c = b → b.length ≤ 4 → Ats (Bt m' a) 0 (l ++ b) → (∀ q : W, (q.toNat < a.toNat ∨ a.toNat + l.length + b.length + 7 ≤ q.toNat) → m' q = m1 q) →
      ∃ j', j' ≤ cs.length ∧ (nw j + 1) :: (a + nw (l.length + b.length)) :: a :: nw cs.length :: R = nw j' :: (a + nw ((cs.take j').flatMap String.utf8EncodeChar).length) :: a :: nw cs.length :: R ∧ EnS C a s ⟨m', ck, f1⟩ (cs.take j') := by
    intro m' ck b u hb b4 ht hm
    have ef : (cs.take (j + 1)).flatMap String.utf8EncodeChar = l ++ b := by rw [et, List.flatMap_append, hl0]; show l ++ (_ ++ []) = _; rw [List.append_nil, hb]
    have l1 : (cs.take (j + 1)).length = j + 1 := by rw [List.length_take]; omega
    refine ⟨j + 1, jl, ?_, jf, fun q hq => ?_, by rw [ef]; exact ht, by rw [ef, l1, List.length_append]; omega⟩
    · rw [ef, List.length_append, show nw j + 1 = nw (j + 1) from (BitVec.ofNat_add _ _).symm]
    · rw [l1] at hq
      exact (hm q (by omega)).trans (js q (by omega))
  have ne : ∀ (q : W) i, i ≤ 3 → (q.toNat < a.toNat ∨ a.toNat + l.length + i + 8 ≤ q.toNat) → q ≠ align8 (a + nw (l.length + i)) := fun q i hi hq z => by
    have e := off_nat (p := a) (k := l.length + i) (by omega)
    have := align8_toNat (a + nw (l.length + i))
    rw [← z] at this; omega
  refine wp_ite (fun q1 => ?_) fun q1 => ?_
  · have q1 : c.toNat < 128 := (nw_lt (by omega) (by decide)).1 q1
    obtain ⟨p0, u0, t0, r0⟩ := bt_put hA (m := m1) (l := l) jt a1 (by omega) (v := c.toNat) rfl (by omega)
    refine wp_upd u0 ?_
    refine wp_pure ?_
    show wp _ _ _ _
    refine wp_pure ?_
    rw [show a + nw l.length + 1 = a + nw (l.length + 1) from nw_add a _ 1]
    exact fin p0 _ [UInt8.ofNat (c.toNat)] 0 (by rw [he, ite_eq_left (by omega)]) (by simp only [List.length_cons, List.length_nil]; omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using t0) fun q hq => r0 q (ne q 0 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega))
  have q1 : 128 ≤ c.toNat := Nat.not_lt.mp fun h => q1 ((nw_lt (by omega) (by decide)).2 h)
  refine wp_ite (fun q2 => ?_) fun q2 => ?_
  · have q2 : c.toNat < 2048 := (nw_lt (by omega) (by decide)).1 q2
    obtain ⟨p0, u0, t0, r0⟩ := bt_put hA (m := m1) (l := l) jt a1 (by omega) (w := 192 ||| nw c.toNat >>> (6 : Nat)) (v := c.toNat / 64 % 32 + 192) (by rw [shr_nw (by omega)]; exact (o1 _ (by omega)).trans (congrArg nw (by omega))) (by omega)
    obtain ⟨p1, u1, t1, r1⟩ := bt_put hA (m := p0) (l := (l ++ [UInt8.ofNat (c.toNat / 64 % 32 + 192)])) t0 a1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (w := 128 ||| nw c.toNat &&& 63) (v := c.toNat % 64 + 128) (by rw [and63 (by omega)]; exact o4 _ (by omega)) (by omega)
    rw [show ((l ++ [UInt8.ofNat (c.toNat / 64 % 32 + 192)])).length = l.length + 1 by simp only [List.length_append, List.length_cons, List.length_nil]] at u1 r1
    refine wp_upd u0 ?_
    refine wp_upd (by rw [show a + nw l.length + 1 = a + nw (l.length + 1) from nw_add a _ 1]; exact u1) ?_
    refine wp_pure ?_
    show wp _ _ _ _
    refine wp_pure ?_
    rw [show a + nw l.length + 2 = a + nw (l.length + 2) from nw_add a _ 2]
    exact fin p1 _ [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)] 0 (by rw [he, ite_eq_right (by omega), ite_eq_left (by omega)]) (by simp only [List.length_cons, List.length_nil]; omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using t1) fun q hq => (r1 q (ne q 1 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega))).trans (r0 q (ne q 0 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega)))
  have q2 : 2048 ≤ c.toNat := Nat.not_lt.mp fun h => q2 ((nw_lt (by omega) (by decide)).2 h)
  refine wp_ite (fun q3 => ?_) fun q3 => ?_
  · have q3 : c.toNat < 65536 := (nw_lt (by omega) (by decide)).1 q3
    obtain ⟨p0, u0, t0, r0⟩ := bt_put hA (m := m1) (l := l) jt a1 (by omega) (w := 224 ||| nw c.toNat >>> (12 : Nat)) (v := c.toNat / 4096 % 16 + 224) (by rw [shr_nw (by omega)]; exact (o2 _ (by omega)).trans (congrArg nw (by omega))) (by omega)
    obtain ⟨p1, u1, t1, r1⟩ := bt_put hA (m := p0) (l := (l ++ [UInt8.ofNat (c.toNat / 4096 % 16 + 224)])) t0 a1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (w := 128 ||| nw c.toNat >>> (6 : Nat) &&& 63) (v := c.toNat / 64 % 64 + 128) (by rw [shr_nw (by omega), and63 (by omega)]; exact o4 _ (by omega)) (by omega)
    rw [show ((l ++ [UInt8.ofNat (c.toNat / 4096 % 16 + 224)])).length = l.length + 1 by simp only [List.length_append, List.length_cons, List.length_nil]] at u1 r1
    obtain ⟨p2, u2, t2, r2⟩ := bt_put hA (m := p1) (l := ((l ++ [UInt8.ofNat (c.toNat / 4096 % 16 + 224)]) ++ [UInt8.ofNat (c.toNat / 64 % 64 + 128)])) t1 a1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (w := 128 ||| nw c.toNat &&& 63) (v := c.toNat % 64 + 128) (by rw [and63 (by omega)]; exact o4 _ (by omega)) (by omega)
    rw [show (((l ++ [UInt8.ofNat (c.toNat / 4096 % 16 + 224)]) ++ [UInt8.ofNat (c.toNat / 64 % 64 + 128)])).length = l.length + 2 by simp only [List.length_append, List.length_cons, List.length_nil]] at u2 r2
    refine wp_upd u0 ?_
    refine wp_upd (by rw [show a + nw l.length + 1 = a + nw (l.length + 1) from nw_add a _ 1]; exact u1) ?_
    refine wp_upd (by rw [show a + nw l.length + 2 = a + nw (l.length + 2) from nw_add a _ 2]; exact u2) ?_
    refine wp_pure ?_
    show wp _ _ _ _
    refine wp_pure ?_
    rw [show a + nw l.length + 3 = a + nw (l.length + 3) from nw_add a _ 3]
    exact fin p2 _ [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] 0 (by rw [he, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]) (by simp only [List.length_cons, List.length_nil]; omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using t2) fun q hq => (r2 q (ne q 2 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega))).trans ((r1 q (ne q 1 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega))).trans (r0 q (ne q 0 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega))))
  · have q3 : 65536 ≤ c.toNat := Nat.not_lt.mp fun h => q3 ((nw_lt (by omega) (by decide)).2 h)
    obtain ⟨p0, u0, t0, r0⟩ := bt_put hA (m := m1) (l := l) jt a1 (by omega) (w := 240 ||| nw c.toNat >>> (18 : Nat)) (v := c.toNat / 262144 % 8 + 240) (by rw [shr_nw (by omega)]; exact (o3 _ (by omega)).trans (congrArg nw (by omega))) (by omega)
    obtain ⟨p1, u1, t1, r1⟩ := bt_put hA (m := p0) (l := (l ++ [UInt8.ofNat (c.toNat / 262144 % 8 + 240)])) t0 a1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (w := 128 ||| nw c.toNat >>> (12 : Nat) &&& 63) (v := c.toNat / 4096 % 64 + 128) (by rw [shr_nw (by omega), and63 (by omega)]; exact o4 _ (by omega)) (by omega)
    rw [show ((l ++ [UInt8.ofNat (c.toNat / 262144 % 8 + 240)])).length = l.length + 1 by simp only [List.length_append, List.length_cons, List.length_nil]] at u1 r1
    obtain ⟨p2, u2, t2, r2⟩ := bt_put hA (m := p1) (l := ((l ++ [UInt8.ofNat (c.toNat / 262144 % 8 + 240)]) ++ [UInt8.ofNat (c.toNat / 4096 % 64 + 128)])) t1 a1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (w := 128 ||| nw c.toNat >>> (6 : Nat) &&& 63) (v := c.toNat / 64 % 64 + 128) (by rw [shr_nw (by omega), and63 (by omega)]; exact o4 _ (by omega)) (by omega)
    rw [show (((l ++ [UInt8.ofNat (c.toNat / 262144 % 8 + 240)]) ++ [UInt8.ofNat (c.toNat / 4096 % 64 + 128)])).length = l.length + 2 by simp only [List.length_append, List.length_cons, List.length_nil]] at u2 r2
    obtain ⟨p3, u3, t3, r3⟩ := bt_put hA (m := p2) (l := (((l ++ [UInt8.ofNat (c.toNat / 262144 % 8 + 240)]) ++ [UInt8.ofNat (c.toNat / 4096 % 64 + 128)]) ++ [UInt8.ofNat (c.toNat / 64 % 64 + 128)])) t2 a1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (w := 128 ||| nw c.toNat &&& 63) (v := c.toNat % 64 + 128) (by rw [and63 (by omega)]; exact o4 _ (by omega)) (by omega)
    rw [show ((((l ++ [UInt8.ofNat (c.toNat / 262144 % 8 + 240)]) ++ [UInt8.ofNat (c.toNat / 4096 % 64 + 128)]) ++ [UInt8.ofNat (c.toNat / 64 % 64 + 128)])).length = l.length + 3 by simp only [List.length_append, List.length_cons, List.length_nil]] at u3 r3
    refine wp_upd u0 ?_
    refine wp_upd (by rw [show a + nw l.length + 1 = a + nw (l.length + 1) from nw_add a _ 1]; exact u1) ?_
    refine wp_upd (by rw [show a + nw l.length + 2 = a + nw (l.length + 2) from nw_add a _ 2]; exact u2) ?_
    refine wp_upd (by rw [show a + nw l.length + 3 = a + nw (l.length + 3) from nw_add a _ 3]; exact u3) ?_
    refine wp_pure ?_
    show wp _ _ _ _
    refine wp_pure ?_
    rw [show a + nw l.length + 4 = a + nw (l.length + 4) from nw_add a _ 4]
    exact fin p3 _ [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128), UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] 0 (by rw [he, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]) (by simp only [List.length_cons, List.length_nil]; omega) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using t3) fun q hq => (r3 q (ne q 3 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega))).trans ((r2 q (ne q 2 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega))).trans ((r1 q (ne q 1 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega))).trans (r0 q (ne q 0 (by decide) (by simp only [List.length_cons, List.length_nil] at hq; omega)))))

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.bt_put
#print axioms ConPanqueque.Lift.Txt.enc_wp
