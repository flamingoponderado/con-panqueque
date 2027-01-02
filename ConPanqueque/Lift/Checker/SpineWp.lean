import ConPanqueque.Lift.Checker.Whole
import ConPanqueque.Lift.Loops

/-!
# `mk_app`, the lookup of a spine

`mk_app f more n` is the neutral application of `f` to the `n` values at `more`; if `f` is a spine
it is extended.  `mkNew` is the text after the lookup, as lifted (a new spine is built).
-/

namespace ConPanqueque.Lift.Vals
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Memo (M IdxAt slot4 slot4_succ slot4_toNat slot4_shift slot4_next addK
  align8_toNat ne_of_toNat tag_eq tag_lt low_and_not lo32_small)

variable {σ : Type}

noncomputable def mkNew (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun x_1 => ld64 C (St.mem x_1) (List.getD x 7 0 + (68719477768 - 68719476736)))
    fun v =>
    if 402653184 - 1 ≤ v then PM.throw (nm [69, 114, 114]) 11
    else
      PM.ev (fun s => ld64 C (St.mem s) (List.getD x 7 0 + (68719477776 - 68719476736)))
        fun v_2 =>
        PM.popS (fun vs => List.tail (List.tail (List.tail (List.tail vs))))
          (PM.seqS
            (if List.getD x 4 0 = 0 then
              PM.pure (SR.norm (0 :: v_2 <<< 2 :: v_2 <<< 2 :: v :: x))
            else
              if List.getD x 5 0 + List.getD x 4 0 <<< 2 = v_2 <<< 2 then
                PM.pure (SR.norm (1 :: v_2 <<< 2 :: v_2 <<< 2 :: v :: x))
              else PM.pure (SR.norm (0 :: v_2 <<< 2 :: v_2 <<< 2 :: v :: x)))
            fun x =>
            PM.seqS
              (if List.getD x 0 0 = 0 then
                PM.popS (fun vs => List.tail (List.tail vs))
                  (PM.seqS
                    (PM.while
                      (fun x1 x2 =>
                        some (if List.getD x1 1 0 < List.getD x1 0 0 then 1 else 0))
                      (fun x =>
                        PM.ev
                          (fun x_1 =>
                            ld32 C (St.mem x_1) (List.getD x 11 0 + List.getD x 1 0))
                          fun v =>
                          PM.upd
                            (fun x_1 => st32 C x_1 (List.getD x 4 0 + List.getD x 1 0) v)
                            (PM.pure (SR.norm (List.set x 1 (List.getD x 1 0 + 4)))))
                      (List.getD x 8 0 <<< 2 :: 0 :: x))
                    fun x =>
                    PM.pure (SR.norm (List.set x 4 (List.getD x 4 0 + List.getD x 0 0))))
              else PM.pure (SR.norm (List.set x 1 (List.getD x 9 0))))
              fun x =>
              PM.ev (fun x_1 => ld32 C (St.mem x_1) (List.getD x 12 0 <<< 5 + 12)) fun v =>
                PM.popS List.tail
                  (PM.seqS
                    (PM.popS (fun vs => List.tail (List.tail vs))
                      (PM.seqS
                        (PM.while
                          (fun x1 x2 =>
                            some (if List.getD x1 1 0 < List.getD x1 0 0 then 1 else 0))
                          (fun x =>
                            PM.ev
                              (fun x_1 =>
                                ld32 C (St.mem x_1) (List.getD x 16 0 + List.getD x 1 0))
                              fun v =>
                              PM.upd
                                (fun x_1 =>
                                  st32 C x_1 (List.getD x 5 0 + List.getD x 1 0) v)
                                (PM.ev (fun x => ld32 C (St.mem x) (v <<< 5 + 12))
                                  fun v_3 =>
                                  PM.popS (fun vs => List.tail (List.tail vs))
                                    (PM.seqS
                                      (if List.getD x 2 0 < v_3 then
                                        PM.pure (SR.norm (v_3 :: v :: List.set x 2 v_3))
                                      else PM.pure (SR.norm (v_3 :: v :: x)))
                                      fun x =>
                                      PM.pure
                                        (SR.norm (List.set x 3 (List.getD x 3 0 + 4))))))
                          (List.getD x 14 0 <<< 2 :: 0 :: v :: x))
                        fun x =>
                        PM.pure
                          (SR.norm (List.set x 5 (List.getD x 5 0 + List.getD x 0 0)))))
                    fun x =>
                    if 7 * 1073741824 - 4096 ≤ List.getD x 3 0 then
                      PM.throw (nm [69, 114, 114]) 11
                    else
                      PM.upd
                        (fun x_1 =>
                          st64 C x_1 (List.getD x 12 0 + (68719477776 - 68719476736))
                            (List.getD x 3 0 >>> 2))
                        (PM.ev
                          (fun s =>
                            ld32 C (St.mem s)
                              (List.getD x 14 0 + (List.getD x 15 0 - 1) <<< 2))
                          fun v =>
                          PM.upd
                            (fun x_1 =>
                              st64 C x_1 (List.getD x 4 0 <<< 5)
                                (List.getD x 2 0 >>> 2 ||| v <<< 32))
                            (PM.upd
                              (fun x_1 =>
                                st64 C x_1 (List.getD x 4 0 <<< 5 + 8)
                                  (List.getD x 11 0 ||| List.getD x 0 0 <<< 32))
                              (PM.upd
                                (fun x_1 =>
                                  st64 C x_1 (List.getD x 4 0 <<< 5 + 16)
                                    ((11 ||| List.getD x 8 0 <<< 16) <<< 32))
                                (PM.upd
                                  (fun x_1 => st64 C x_1 (List.getD x 4 0 <<< 5 + 24) 0)
                                  (PM.upd (fun x_1 => st64 C x_1 (List.getD x 4 0 <<< 4) 0)
                                    (PM.upd
                                      (fun x_1 => st64 C x_1 (List.getD x 4 0 <<< 4 + 8) 0)
                                      (PM.upd
                                        (fun x_1 =>
                                          st32 C x_1
                                            (List.getD x 12 0 +
                                                (312458870784 - 68719476736) +
                                              List.getD x 4 0 <<< 2)
                                            0)
                                        (PM.upd
                                          (fun x_1 =>
                                            st64 C x_1
                                              (List.getD x 12 0 +
                                                (68719477768 - 68719476736))
                                              (List.getD x 4 0 + 1))
                                          (PM.upd
                                            (fun x_1 =>
                                              st32 C x_1 (List.getD x 5 0)
                                                (List.getD x 6 0 |||
                                                  List.getD x 4 0 - 268435456))
                                            (PM.ev
                                              (fun s =>
                                                ld64 C (St.mem s)
                                                  (List.getD x 12 0 +
                                                      (68719481216 - 68719476736) +
                                                    24))
                                              fun v =>
                                              PM.upd
                                                (fun x_1 =>
                                                  st64 C x_1
                                                    (List.getD x 12 0 +
                                                        (68719481216 - 68719476736) +
                                                      24)
                                                    (v + 1))
                                                (PM.ev
                                                  (fun s =>
                                                    ld64 C (St.mem s)
                                                      (List.getD x 12 0 +
                                                          (68719481216 - 68719476736) +
                                                        32))
                                                  fun v_3 =>
                                                  if v_3 ≤ v + 1 then
                                                    PM.popS
                                                      (fun vs => List.tail (List.tail vs))
                                                      (PM.call
                                                        (l_vt_grow_ret C (List.getD x 4 0))
                                                        (fun w => PM.pure (SR.retv w))
                                                        PM.throw)
                                                  else
                                                    PM.pure
                                                      (SR.retv
                                                        (List.getD x 4 0)))))))))))))))

/-! ### Words -/

theorem ld32_lt {C : Ctx} {m : W → W} {a x : W} (ha : a.toNat % 4 = 0)
    (h : ld32 C m a = some x) : x.toNat < 2 ^ 32 := by
  rw [ld32_eq C m ha] at h
  have := (m (align8 a)).isLt
  split at h
  · obtain rfl := Option.some.inj h
    split
    · rw [lo32, BitVec.toNat_ofNat]; omega
    · rw [hi32, BitVec.toNat_ofNat]; omega
  · exact nomatch h

theorem _root_.ConPanqueque.Lift.ArgsAt.lo {C : Ctx} {m : W → W} {p : W} {l : List W} (h : ArgsAt C m p l) :
    ∀ x ∈ l, lo32 x = x := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have q := h.toNat (Nat.le_of_lt hj); have := h.al
  exact lo32_small (ld32_lt (by omega) (h.rd j _ (List.getElem?_eq_getElem hj)))

theorem _root_.ConPanqueque.Lift.ArgsAt.take {C : Ctx} {m : W → W} {p : W} {l : List W} (h : ArgsAt C m p l) (n : Nat) :
    ArgsAt C m p (l.take n) := by
  have := h.fits
  refine ⟨h.al, by rw [List.length_take]; omega, fun j x hx => ?_⟩
  rw [List.getElem?_take] at hx
  split at hx
  · exact h.rd j x hx
  · exact nomatch hx

theorem _root_.ConPanqueque.Lift.ArgsAt.drop {C : Ctx} {m : W → W} {p : W} {l : List W} (h : ArgsAt C m p l) {n : Nat}
    (hn : n ≤ l.length) : ArgsAt C m (slot4 p n) (l.drop n) := by
  have q := h.toNat hn; have := h.al; have := h.fits
  refine ⟨by omega, by rw [List.length_drop]; omega, fun j x hx => ?_⟩
  rw [List.getElem?_drop] at hx
  have e : slot4 (slot4 p n) j = slot4 p (n + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e]; exact h.rd _ x hx

theorem _root_.ConPanqueque.Lift.ArgsAt.uniq {C : Ctx} {m : W → W} {p : W} {l l' : List W} (h : ArgsAt C m p l)
    (h' : ArgsAt C m p l') (e : l.length = l'.length) : l = l' :=
  List.ext_getElem e fun j h1 h2 => Option.some.inj
    ((h.rd j _ (List.getElem?_eq_getElem h1)).symm.trans (h'.rd j _ (List.getElem?_eq_getElem h2)))

theorem shl_off4 (n : Nat) : BitVec.ofNat 64 n <<< (2 : Nat) = off4 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [off4, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem join16 {a b : W} (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 48) :
    (a ||| b <<< (16 : Nat)).toNat = b.toNat * 2 ^ 16 + a.toNat := by
  rw [BitVec.or_comm, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt ha]

theorem and255 (w : W) : (w &&& 255).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 8

/-- The tag byte and the argument count of a tag word. -/
theorem mask_split {w : W} (hw : w.toNat < 2 ^ 32) :
    w &&& 4294902015 = (w &&& 255) ||| (w >>> (16 : Nat)) <<< (16 : Nat) := by
  have e : w &&& 4294901760 = (w >>> (16 : Nat)) <<< (16 : Nat) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (4294901760 : W).toNat = (2 ^ 16 - 1) <<< 16 := rfl
    have h2 : w.toNat = (w.toNat >>> 16) <<< 16 ||| w.toNat % 2 ^ 16 := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.shiftRight_eq_div_pow,
        ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]; omega
    have h3 : w.toNat >>> 16 < 2 ^ 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [BitVec.toNat_and, h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by
      rw [Nat.shiftLeft_eq]; omega)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : 16 ≤ i
    · rw [show 16 + (i - 16) = i by omega]
      by_cases h32 : i < 32
      · simp [hi, show i - 16 < 16 by omega]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
          (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ i)))]; simp
    · simp [hi]
  rw [show (4294902015 : W) = 255 ||| 4294901760 from by decide, BitVec.and_or_distrib_left, e]

theorem mask_iff {w : W} (hw : w.toNat < 2 ^ 32) {n : W} (hn : n.toNat < 2 ^ 16) :
    w &&& 4294902015 = 11 ||| n <<< (16 : Nat) ↔ w &&& 255 = 11 ∧ w >>> (16 : Nat) = n := by
  rw [mask_split hw]
  refine ⟨fun e => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have e := congrArg BitVec.toNat e
  have q := and255 w
  have h11 : (11 : W).toNat = 11 := rfl
  have q2 : (w >>> (16 : Nat)).toNat = w.toNat / 2 ^ 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [join16 (by omega) (by omega), join16 (by omega) (by omega)] at e
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

/-- The tag word of a row, from its tag byte. -/
theorem tagw {C : Ctx} {m : W → W} {i t : W} (hi : i.toNat < 402653184)
    (h : ld8 C m (rowV i + 20) = some t) :
    ∃ w, ld32 C m (rowV i + 20) = some w ∧ w.toNat < 2 ^ 32 ∧ w &&& 255 = t := by
  have r0 := rowV_toNat hi
  have r20 : (rowV i + 20).toNat = 32 * i.toNat + 20 := by rw [← r0]; exact addK _ 20 (by omega)
  rw [ld8_eq] at h
  split at h
  · rename_i hd
    have hv := (m (align8 (rowV i + 20))).isLt
    refine ⟨_, by rw [ld32_eq C m (by omega), ite_eq_left hd, ite_eq_right (by omega)], ?_, ?_⟩
    · rw [hi32, BitVec.toNat_ofNat]; omega
    · obtain rfl := Option.some.inj h
      apply BitVec.eq_of_toNat_eq
      rw [and255, hi32, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (rowV i + 20).toNat % 8 = 4 by omega]
      omega
  · exact nomatch h

/-! ### The spine that is extended -/

/-- Head and arguments of a value: a value that is no spine is its own head. -/
def spineOf (key : W → VKey) (f : W) : W × List W :=
  match key f with
  | .row .. => (f, [])
  | .app h as => (h, as)

theorem pool_toNat {p : W} (h : p.toNat ≤ 1879048192) : (p <<< (2 : Nat)).toNat = 4 * p.toNat := by
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- **The lookup of `mk_app`**: the id of the spine if there is one, or `mkNew` at the free slot. -/
theorem mk_app_wp {C : Ctx} {s : St σ} {bs : W} {bits : Nat} {slots : List (Option W)}
    {key : W → VKey} {f more : W} {xs : List W} {sp : Nat} (h : ValIdx C s.mem sp bs bits slots key)
    (hsp : sp ≤ 1879048192) (hf : RowAt C s.mem sp f (key f)) (hx : ArgsAt C s.mem more xs)
    (hne : xs ≠ []) {Q : W → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    (hit : ∀ i c, ((spineOf key f).2 ++ xs).length ≤ 65535 →
      OA.get key (homeV bits) slots (.app (spineOf key f).1 ((spineOf key f).2 ++ xs)) = some i →
      Q i ⟨s.mem, c, s.ffi⟩)
    (miss : ∀ (j c : Nat) (off : W), ((spineOf key f).2 ++ xs).length ≤ 65535 →
      slots[j]? = some none →
      OA.probe key slots (homeV bits (.app (spineOf key f).1 ((spineOf key f).2 ++ xs)))
        (.app (spineOf key f).1 ((spineOf key f).2 ++ xs)) slots.length 0 = some (j, none) →
      ArgsAt C s.mem off (spineOf key f).2 →
      off.toNat + 4 * (spineOf key f).2.length ≤ 4 * sp →
      ((spineOf key f).2 ≠ [] → 6442450944 ≤ off.toNat) →
      wp (mkNew C [slot4 bs j, happ (spineOf key f).1 ((spineOf key f).2 ++ xs) &&& M,
        happ (spineOf key f).1 ((spineOf key f).2 ++ xs),
        BitVec.ofNat 64 ((spineOf key f).2 ++ xs).length, BitVec.ofNat 64 (spineOf key f).2.length,
        off, (spineOf key f).1, 68719476736, f, more, BitVec.ofNat 64 xs.length])
        (fun r s' => ∃ w, r = .retv w ∧ Q w s') X ⟨s.mem, c, s.ffi⟩) :
    wp (Nm.l_mk_app C f more (BitVec.ofNat 64 xs.length)) Q X s := by
  have h0 := h.idx.bits_pos; have h28 := h.idx.bits_le
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by
    rw [BitVec.toNat_ofNat]; omega
  have hxf := hx.fits
  have hxl : 0 < xs.length := List.length_pos_iff.mpr hne
  have hnx : (BitVec.ofNat 64 xs.length).toNat = xs.length := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ite (fun e => absurd (congrArg BitVec.toNat e) (by
    rw [hnx]; show xs.length ≠ 0; omega)) fun _ => ?_
  generalize hsv : spineOf key f = sv at hit miss
  obtain ⟨hd, as⟩ := sv
  simp only at hit miss
  obtain ⟨t, ht⟩ : ∃ t, ld8 C s.mem (rowV f + 20) = some t := by
    cases hk : key f with
    | row t a b k => rw [hk] at hf; exact ⟨t, hf.2.2.1⟩
    | app h' as' => rw [hk] at hf; obtain ⟨p, -, -, -, -, h3, -⟩ := hf; exact ⟨11, h3⟩
  refine wp_ev ht (wp_retS (wp_seqM (fun vs s' => ∃ off,
    vs = [BitVec.ofNat 64 as.length, off, hd, 68719476736, f, more, BitVec.ofNat 64 xs.length] ∧
    s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ArgsAt C s.mem off as ∧ as.length < 2 ^ 16 ∧
    off.toNat + 4 * as.length ≤ 4 * sp ∧ (as ≠ [] → 6442450944 ≤ off.toNat)) ?_ ?_))
  · cases hk : key f with
    | row t' a b k =>
      simp only [spineOf, hk] at hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsv
      rw [hk] at hf
      obtain ⟨⟨-, p2, -⟩, -, w1, -⟩ := hf
      obtain rfl : t' = t := Option.some.inj (w1.symm.trans ht)
      exact wp_ite (fun e => absurd e p2) fun _ => wp_pure ⟨0, rfl, rfl, rfl,
        ⟨rfl, by decide, fun j x hj => by simp at hj⟩, by decide, Nat.zero_le _, fun e => absurd rfl e⟩
    | app h' as' =>
      simp only [spineOf, hk] at hsv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsv
      rw [hk] at hf
      obtain ⟨p, p0, p1, h1, h2, h3, h4, hl, ⟨w, h5, hw⟩, h6⟩ := hf
      obtain rfl : (11 : W) = t := Option.some.inj (h3.symm.trans ht)
      have hpn := pool_toNat (p := p) (by omega)
      refine wp_ite (fun _ => ?_) fun e => absurd rfl e
      refine wp_ev h4 (wp_ev h1 (wp_ev h5 (wp_pure ⟨p <<< (2 : Nat), ?_, rfl, rfl,
        ⟨by omega, by omega, h6.1⟩, hl, by omega, fun _ => by omega⟩)))
      rw [hw]
  rintro _ ⟨m0, c0, f0⟩ ⟨off, rfl, hm, hf0, hoff, hal, hob, hol⟩
  obtain rfl : m0 = s.mem := hm
  obtain rfl : f0 = s.ffi := hf0
  have hnn : BitVec.ofNat 64 as.length + BitVec.ofNat 64 xs.length =
      BitVec.ofNat 64 (as ++ xs).length := by rw [List.length_append, BitVec.ofNat_add]
  have hna : (BitVec.ofNat 64 as.length).toNat = as.length := by rw [BitVec.toNat_ofNat]; omega
  have hnl : (BitVec.ofNat 64 (as ++ xs).length).toNat = (as ++ xs).length := by
    rw [BitVec.toNat_ofNat, List.length_append]; omega
  show wp (if 65535 < BitVec.ofNat 64 as.length + BitVec.ofNat 64 xs.length then _ else _) _ _ _
  rw [hnn]
  refine wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_
  have hcap : (as ++ xs).length ≤ 65535 := by
    have e : (65535 : W).toNat = 65535 := rfl
    rw [BitVec.lt_def, hnl, e] at hcap; omega
  have hlen := List.length_append (as := as) (bs := xs)
  replace hit := fun i c => hit i c hcap
  replace miss := fun j c off => miss j c off hcap
  generalize hz : (hd ^^^ BitVec.ofNat 64 (as ++ xs).length <<< (40 : Nat) ^^^ 181) *
    11400714819323198485 = z
  -- the hash
  refine wp_popS (wp_seqS (wp_popS ?_))
  have ea : off + BitVec.ofNat 64 as.length <<< (2 : Nat) = slot4 off as.length := by
    rw [slot4_shift, hna]
  have ex : more + BitVec.ofNat 64 xs.length <<< (2 : Nat) = slot4 more xs.length := by
    rw [slot4_shift, hnx]
  show wp (PM.while _ _ ((off + BitVec.ofNat 64 as.length <<< (2 : Nat)) :: off ::
    ((hd ^^^ (BitVec.ofNat 64 as.length + BitVec.ofNat 64 xs.length) <<< (40 : Nat) ^^^ 181) *
      11400714819323198485) :: (BitVec.ofNat 64 as.length + BitVec.ofNat 64 xs.length) :: _)) _ _ _
  rw [ea, hnn, hz]
  refine wp_fold (s := ⟨s.mem, c0, s.ffi⟩) hoff (fun q a => [slot4 off as.length, q, a,
    BitVec.ofNat 64 (as ++ xs).length, BitVec.ofNat 64 as.length, off, hd, 68719476736, f, more,
    BitVec.ofNat 64 xs.length]) (fun _ _ _ => rfl) (fun _ _ => rfl) fun c1 => ?_
  refine wp_seqS (wp_popS ?_)
  show wp (PM.while _ _ ((more + BitVec.ofNat 64 xs.length <<< (2 : Nat)) :: more :: _)) _ _ _
  rw [ex]
  refine wp_fold (s := ⟨s.mem, c1, s.ffi⟩) hx (fun q a => [slot4 more xs.length, q, a,
    BitVec.ofNat 64 (as ++ xs).length, BitVec.ofNat 64 as.length, off, hd, 68719476736, f, more,
    BitVec.ofNat 64 xs.length]) (fun _ _ _ => rfl) (fun _ _ => rfl) fun c2 => ?_
  have hu : (xs.foldl hstep (as.foldl hstep z) ^^^ xs.foldl hstep (as.foldl hstep z) >>> (29 : Nat)) *
      1609587929392839161 = happ hd (as ++ xs) := by
    rw [← List.foldl_append, ← hz]; rfl
  refine wp_ev (a := bs) h.idx.base (wp_ev (a := BitVec.ofNat 64 (64 - bits)) h.idx.sh
    (wp_ite (fun _ => ?_) (fun hn => absurd (by rw [hsh]; omega) hn)))
  show wp (PM.popS _ (PM.seqS (PM.while _ _ ((bs + ((xs.foldl hstep (as.foldl hstep z) ^^^
    xs.foldl hstep (as.foldl hstep z) >>> (29 : Nat)) * 1609587929392839161) >>>
      (BitVec.ofNat 64 (64 - bits)).toNat <<< (2 : Nat)) ::
    (((xs.foldl hstep (as.foldl hstep z) ^^^ xs.foldl hstep (as.foldl hstep z) >>> (29 : Nat)) *
      1609587929392839161) &&& 4160749568) ::
    ((xs.foldl hstep (as.foldl hstep z) ^^^ xs.foldl hstep (as.foldl hstep z) >>> (29 : Nat)) *
      1609587929392839161) :: _)) _)) _ _ _
  rw [hu, hsh, slot4_shift]
  generalize hK : VKey.app hd (as ++ xs) = K at hit miss
  have hKh : K.hash = happ hd (as ++ xs) := by rw [← hK]; rfl
  generalize huu : happ hd (as ++ xs) = u at miss hKh ⊢
  have hhome : (u >>> (64 - bits)).toNat = homeV bits K := by rw [homeV, hKh]
  rw [hhome]
  refine wp_popS (wp_seqS ?_)
  refine wp_probeC (s := ⟨s.mem, c2, s.ffi⟩) h.inv K
    (fun j => [slot4 bs j, u &&& M, u, BitVec.ofNat 64 (as ++ xs).length,
      BitVec.ofNat 64 as.length, off, hd, 68719476736, f, more, BitVec.ofNat 64 xs.length])
    (fun s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨rfl, rfl⟩
  rintro i o ⟨m', c', f'⟩ ⟨hm, hf⟩ ho hg
  obtain rfl : m' = s.mem := hm
  obtain rfl : f' = s.ffi := hf
  have hi : i < 2 ^ bits := h.idx.len ▸ (List.getElem?_eq_some_iff.mp ho).1
  refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => wp_ev (h.idx.rd i o ho) (wp_popS ?_)⟩
  cases o with
  | none =>
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun hn => absurd rfl hn)
    refine (miss i _ off ho (hg fun _ e => nomatch e) hoff hob hol).imp ?_ fun _ _ _ q => q
    rintro r s' ⟨w, rfl, hq⟩
    exact hq
  | some x =>
    obtain ⟨x0, x1, x2⟩ := h.ids i x ho
    have hr := h.rows i x ho
    refine wp_seqS (wp_ite (fun e => absurd e (encV_ne x0 x1 x2)) fun _ => wp_pure ?_)
    refine wp_seqI (fun vs s' => ∃ y, vs = [y, slot4 bs i, u &&& M, u,
      BitVec.ofNat 64 (as ++ xs).length, BitVec.ofNat 64 as.length, off, hd, 68719476736, f, more,
      BitVec.ofNat 64 xs.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ key x ≠ K)
      (wp_ite (fun hlt => ?_) (fun hge => ?_)) ?_
    · have ht : (key x).hash &&& M = u &&& M := tag_lt (sub_V0 x1 x2).2 hlt
      have hy : (encV key x ^^^ (u &&& M)) + V0 = x := encV_xor x1 x2 ht
      have hq : ∀ z : W, ((encV key x ^^^ (u &&& M)) + V0) <<< (5 : Nat) + z =
          rowV x + z := fun z => by rw [hy]; rfl
      have hq0 : ((encV key x ^^^ (u &&& M)) + V0) <<< (5 : Nat) = rowV x := by
        rw [hy]; rfl
      have hres : ((encV key x ^^^ (u &&& M)) + V0) <<< (5 : Nat) >>> (5 : Nat) = x := by
        rw [hq0]; exact shl_shr x2
      have hnl16 : (BitVec.ofNat 64 (as ++ xs).length).toNat < 2 ^ 16 := by omega
      cases hkx : key x with
      | row t' a' b' k' =>
        have hk : VKey.row t' a' b' k' ≠ K := by rw [← hK]; nofun
        rw [hkx] at hr
        obtain ⟨⟨-, r2, -⟩, -, w1, -⟩ := hr
        obtain ⟨w, hw, hwl, hwt⟩ := tagw x2 w1
        refine wp_ev (a := w) ((congrArg _ (hq 20)).trans hw)
          (wp_ite (fun e => ?_) fun _ => wp_pure ⟨_, rfl, rfl, rfl, hk⟩)
        exact absurd (hwt.symm.trans ((mask_iff hwl hnl16).mp e).1) r2
      | app hd' as' =>
        rw [hkx] at hr
        obtain ⟨p, p0, p1, h1, h2, h3, h4, hl, ⟨w', h5, hw'⟩, h6⟩ := hr
        obtain ⟨w, hw, hwl, hwt⟩ := tagw x2 h3
        obtain rfl : w = w' := Option.some.inj (hw.symm.trans h5)
        have hpn := pool_toNat (p := p) (by omega)
        have hA' : ArgsAt C s.mem (p <<< (2 : Nat)) as' := ⟨by omega, by omega, h6.1⟩
        refine wp_ev (a := w) ((congrArg _ (hq 20)).trans hw) (wp_ite (fun e => ?_) fun e => ?_)
        · have hll : as'.length = (as ++ xs).length := by
            have q := congrArg BitVec.toNat (hw'.symm.trans ((mask_iff hwl hnl16).mp e).2)
            rw [hnl, BitVec.toNat_ofNat] at q; omega
          refine wp_ev (a := hd') ((congrArg _ (hq 8)).trans h4) (wp_ite (fun e1 => ?_) fun e1 => ?_)
          · obtain rfl : hd' = hd := e1
            refine wp_ev (a := p) ((congrArg _ hq0).trans h1) (wp_popS ?_)
            have hlt' : (as'.take as.length).length = as.length := by rw [List.length_take]; omega
            have hld : (as'.drop as.length).length = xs.length := by rw [List.length_drop]; omega
            have split : as' = as ++ xs ↔ as'.take as.length = as ∧ as'.drop as.length = xs := by
              constructor
              · rintro rfl; exact ⟨List.take_left, List.drop_left⟩
              · rintro ⟨e1, e2⟩; rw [← List.take_append_drop as.length as', e1, e2]
            have keyE : VKey.app hd' as' = K ↔ as' = as ++ xs := by
              rw [← hK]; exact ⟨fun e => by injection e, fun e => by rw [e]⟩
            refine wp_seqI (fun vs s' => vs = [if as'.take as.length = as then 1 else 0,
              p <<< (2 : Nat), ((encV key x ^^^ (u &&& M)) + V0) <<< (5 : Nat),
              encV key x ^^^ (u &&& M), slot4 bs i, u &&& M, u,
              BitVec.ofNat 64 (as ++ xs).length, BitVec.ofNat 64 as.length, off, hd', 68719476736, f,
              more, BitVec.ofNat 64 xs.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
            · refine wp_ite (fun _ => wp_popS ?_) fun e2 => wp_pure ⟨?_, rfl, rfl⟩
              · show wp (PM.while _ _ (BitVec.ofNat 64 as.length <<< (2 : Nat) :: 0 :: _)) _ _ _
                rw [shl_off4, ← hlt']
                refine wp_cmp' (f0 := 1) (k := fun x => PM.pure (.norm (x.set 1 (x.getD 1 0 + 4)))) (hA'.take as.length) hoff hlt' (fun j a => [
                  off4 (as'.take as.length).length, j, a, p <<< (2 : Nat),
                  ((encV key x ^^^ (u &&& M)) + V0) <<< (5 : Nat), encV key x ^^^ (u &&& M),
                  slot4 bs i, u &&& M, u, BitVec.ofNat 64 (as ++ xs).length,
                  BitVec.ofNat 64 (as'.take as.length).length, off, hd', 68719476736, f, more,
                  BitVec.ofNat 64 xs.length]) ?_ ?_ ?_ ?_
                  (fun e j c => ?_) (fun e j c => ?_)
                · exact rfl
                · exact fun _ _ _ => rfl
                · exact fun _ _ => rfl
                · exact fun _ _ => rfl
                · refine ⟨?_, rfl, rfl⟩
                  rw [hlt', ite_eq_left e]; rfl
                · refine ⟨?_, rfl, rfl⟩
                  rw [hlt', ite_eq_right e]; rfl
              · have e2 : p <<< (2 : Nat) = off := Decidable.byContradiction e2
                rw [ite_eq_left ((hA'.take as.length).uniq (e2 ▸ hoff) hlt')]; rfl
            · rintro _ ⟨m1, c3, f1⟩ ⟨rfl, hm, hf1⟩
              obtain rfl : m1 = s.mem := hm
              obtain rfl : f1 = s.ffi := hf1
              by_cases e2 : as'.take as.length = as
              · rw [ite_eq_left e2]
                refine wp_ite (fun e => absurd e (show (1 : W) ≠ 0 by decide)) fun _ => wp_popS (wp_seqS ?_)
                show wp (PM.while _ _ ((p <<< (2 : Nat) + BitVec.ofNat 64 as.length <<< (2 : Nat)) ::
                  BitVec.ofNat 64 xs.length <<< (2 : Nat) :: 0 :: _)) _ _ _
                rw [slot4_shift, hna, shl_off4, ← hld]
                refine wp_cmp' (f0 := 1) (k := fun x => PM.pure (.norm (x.set 2 (x.getD 2 0 + 4)))) (hA'.drop (n := as.length) (by omega)) hx hld (fun j a => [
                  slot4 (p <<< (2 : Nat)) as.length, off4 (as'.drop as.length).length, j, a,
                  p <<< (2 : Nat),
                  ((encV key x ^^^ (u &&& M)) + V0) <<< (5 : Nat), encV key x ^^^ (u &&& M),
                  slot4 bs i, u &&& M, u, BitVec.ofNat 64 (as ++ xs).length,
                  BitVec.ofNat 64 as.length, off, hd', 68719476736, f, more,
                  BitVec.ofNat 64 (as'.drop as.length).length]) ?_ ?_
                  ?_ ?_ (fun e j c => ?_) (fun e j c => ?_)
                · exact rfl
                · exact fun _ _ _ => rfl
                · exact fun _ _ => rfl
                · exact fun _ _ => rfl
                · refine wp_ite (fun e => absurd e (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure ?_
                  show Q (((encV key x ^^^ (u &&& M)) + V0) <<< (5 : Nat) >>> (5 : Nat)) _
                  rw [hres]
                  refine hit x c ?_
                  rw [OA.get, hg fun y ey => Option.some.inj ey ▸
                    hkx.trans (keyE.mpr (split.mpr ⟨e2, e⟩))]
                · refine wp_ite (fun _ => wp_pure ?_) fun e => absurd rfl e
                  rw [hld]
                  exact ⟨_, rfl, rfl, rfl, fun ek => e (split.mp (keyE.mp ek)).2⟩
              · rw [ite_eq_right e2]
                refine wp_ite (fun _ => wp_pure ?_) fun e => absurd rfl e
                exact ⟨_, rfl, rfl, rfl, fun ek => e2 (split.mp (keyE.mp ek)).1⟩
          · exact wp_pure ⟨_, rfl, rfl, rfl, by rw [← hK]; intro e; injection e with e; exact e1 e⟩
        · refine wp_pure ⟨_, rfl, rfl, rfl, fun ek => e ((mask_iff hwl hnl16).mpr ⟨hwt, ?_⟩)⟩
          rw [hw', (VKey.app.inj (ek.trans hK.symm)).2]
    · refine wp_pure ⟨_, rfl, rfl, rfl, fun hk => hge ?_⟩
      show (encV key x ^^^ (u &&& M)).toNat < _
      rw [encV, hk, hKh, tag_eq, low_and_not (sub_V0 x1 x2).2]
      exact (sub_V0 x1 x2).2
    · rintro _ ⟨m', c2, f'⟩ ⟨y, rfl, hm, hf, hk⟩
      obtain rfl : m' = s.mem := hm
      obtain rfl : f' = s.ffi := hf
      obtain ⟨n1, n2⟩ := slot4_next h.idx hi
      refine wp_ev (a := slot4 bs (2 ^ bits)) h.idx.lim (wp_ite (fun he =>
        wp_ev (a := bs) h.idx.base (wp_pure ?_)) fun he => wp_pure ?_)
      · exact ⟨congrArg (fun z => [z, u &&& M, u, BitVec.ofNat 64 (as ++ xs).length,
          BitVec.ofNat 64 as.length, off, hd, 68719476736, f, more, BitVec.ofNat 64 xs.length])
          (n1 he), ⟨rfl, rfl⟩, x, rfl, hk⟩
      · exact ⟨congrArg (fun z => [z, u &&& M, u, BitVec.ofNat 64 (as ++ xs).length,
          BitVec.ofNat 64 as.length, off, hd, 68719476736, f, more, BitVec.ofNat 64 xs.length])
          (n2 he), ⟨rfl, rfl⟩, x, rfl, hk⟩

end ConPanqueque.Lift.Vals

#print axioms ConPanqueque.Lift.Vals.mk_app_wp
