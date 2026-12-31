import ConPanqueque.Lift.Trial.LnPost

/-!
# Trial: the words of a node built in line

The second word of an application and of a binder is computed from the second words of the parts, without taking them apart; the mask of a node whose parts have narrow masks is not cut at the range,
since it fits already (`nmask_fit`).
-/

namespace NM
open ConLeche

theorem Mask.clip_clip (m : Mask) (r : Nat) : (m.clip r).clip r = m.clip r := by
  unfold Mask.clip
  by_cases h : r ≤ 63
  · simp only [h, ite_true, Nat.and_assoc, Nat.and_self]
  · simp only [h, ite_false]

/-- **A mask fits the range.** -/
theorem nmask_fit : ∀ e : Expr, (nmask e).clip (rng e) = nmask e := by
  intro e
  cases e with
  | bvar i => exact ConPanqueque.Lift.Nd.clip_bvar i
  | fvar _ _ => exact ConPanqueque.Lift.Nd.clip_empty
  | sort _ => exact ConPanqueque.Lift.Nd.clip_empty
  | const _ _ => exact ConPanqueque.Lift.Nd.clip_empty
  | lit _ => exact ConPanqueque.Lift.Nd.clip_empty
  | app f a => rw [nmask_app, Mask.clip_clip]
  | lam ty b => rw [nmask_lam, Mask.clip_clip]
  | forallE ty b => rw [nmask_pi, Mask.clip_clip]
  | letE ty v b => rw [nmask_letE, Mask.clip_clip]
  | proj s i e => rw [nmask_proj, Mask.clip_clip]
end NM

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms)

/-- A narrow mask lies below the range. -/
theorem narrow_lt {t : Expr} {M : W} (h : ow M = NM.nmask t) (h31 : M.toNat < 2 ^ 31) (hr : NM.rng t ≤ 63) : M.toNat < 2 ^ NM.rng t := by
  have e := NM.nmask_fit t
  rw [← h, ← ow_clip1 hr] at e
  have e := congrArg NM.Mask.low e
  have p : 2 ^ NM.rng t ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hr
  have p0 : 0 < 2 ^ NM.rng t := Nat.two_pow_pos _
  have e1 : ((1 : W) <<< NM.rng t - 1).toNat = 2 ^ NM.rng t - 1 := by
    rw [BitVec.toNat_sub, one_shl hr, show (1 : W).toNat = 1 from rfl]; omega
  have e2 : (M &&& ((1 : W) <<< NM.rng t - 1)).toNat = M.toNat % 2 ^ NM.rng t := by rw [BitVec.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod]
  have e : (M &&& ((1 : W) <<< NM.rng t - 1)).toNat % 2 ^ 63 = M.toNat % 2 ^ 63 := e
  have := Nat.mod_lt M.toNat p0
  rw [e2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : M.toNat < 2 ^ 63)] at e
  omega

/-- A narrow mask below the range is not cut. -/
theorem clip_id {M : W} {r : Nat} (h31 : M.toNat < 2 ^ 31) (h : r ≤ 63 → M.toNat < 2 ^ r) : ow M = (ow M).clip r := by
  by_cases hr : r ≤ 63
  · rw [← ow_clip1 hr]
    have p0 : 0 < 2 ^ r := Nat.two_pow_pos _
    have p : 2 ^ r ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hr
    have e1 : ((1 : W) <<< r - 1).toNat = 2 ^ r - 1 := by
      rw [BitVec.toNat_sub, one_shl hr, show (1 : W).toNat = 1 from rfl]; omega
    refine congrArg ow (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (h hr)]
  · exact ow_clip2 hr M

/-- **The mask of an application with narrow parts.** -/
theorem clip_app {f a : Expr} {Mf Ma : W} (hf : ow Mf = NM.nmask f) (ha : ow Ma = NM.nmask a) (f1 : Mf.toNat < 2 ^ 31) (a1 : Ma.toNat < 2 ^ 31) : (Mf ||| Ma).toNat < 2 ^ 31 ∧ ow (Mf ||| Ma) = (ow (Mf ||| Ma)).clip (max (NM.rng f) (NM.rng a)) := by
  have h : (Mf ||| Ma).toNat < 2 ^ 31 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow f1 a1
  refine ⟨h, clip_id h fun hr => ?_⟩
  rw [BitVec.toNat_or]
  exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (narrow_lt hf f1 (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.lt_of_lt_of_le (narrow_lt ha a1 (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **The mask of a binder with narrow parts.** -/
theorem clip_bind {t b : Expr} {Mt Mb : W} (ht : ow Mt = NM.nmask t) (hb : ow Mb = NM.nmask b) (t1 : Mt.toNat < 2 ^ 31) (b1 : Mb.toNat < 2 ^ 31) (fr : Nat) :
    (Mb >>> (1 : Nat) ||| Mt).toNat < 2 ^ 31 ∧ ow (Mb >>> (1 : Nat)) = (ow Mb).down fr ∧ ow (Mb >>> (1 : Nat) ||| Mt) = (ow (Mt ||| Mb >>> (1 : Nat))).clip (max (NM.rng t) (dr (NM.rng b))) := by
  have sb : (Mb >>> (1 : Nat)).toNat = Mb.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h : (Mb >>> (1 : Nat) ||| Mt).toNat < 2 ^ 31 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (by omega) t1
  refine ⟨h, ow_down1 (by omega) _, ?_⟩
  rw [BitVec.or_comm Mt]
  refine clip_id h fun hr => ?_
  have rb := NM.rng_le b
  rw [BitVec.toNat_or]
  refine Nat.or_lt_two_pow ?_ (Nat.lt_of_lt_of_le (narrow_lt ht t1 (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  rw [sb]
  by_cases r64 : NM.rng b ≤ 63
  · have q := narrow_lt hb b1 r64
    by_cases r0 : NM.rng b = 0
    · rw [r0] at q ⊢; show _ < 2 ^ dr 0; have : 2 ^ dr 0 = 1 := by decide
      omega
    · have e : dr (NM.rng b) = NM.rng b - 1 := by unfold dr; omega
      obtain ⟨r, hr'⟩ : ∃ r, NM.rng b = r + 1 := ⟨NM.rng b - 1, by omega⟩
      rw [e, hr', Nat.add_sub_cancel]; rw [hr', Nat.pow_succ] at q; omega
  · have e : 63 ≤ dr (NM.rng b) := by unfold dr; omega
    have := Nat.pow_le_pow_right (n := 2) (by decide) e
    omega

/-- The bits of the flags in the second word. -/
theorem bit_if (x : W) (j : Nat) (hj : j < 64) : x &&& ((1 : W) <<< j) = if x.getLsbD j then (1 : W) <<< j else 0 := by
  have := BitVec.and_twoPow x j
  rw [BitVec.twoPow_eq] at this
  exact this

theorem flw_b0 (p o v : Bool) : (flw p o v).getLsbD 0 = p := by revert p o v; decide
theorem flw_b1 (p o v : Bool) : (flw p o v).getLsbD 1 = o := by revert p o v; decide

/-- The flags of a word. -/
theorem fl_bits {x fl : W} (h : x >>> (40 : Nat) &&& 255 = fl) : x.getLsbD 40 = fl.getLsbD 0 ∧ x.getLsbD 41 = fl.getLsbD 1 := by
  subst h
  constructor <;> simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]

/-- **The flags of a node with two parts**, from the second words of the parts. -/
theorem flags2 {x y : W} {p o p' o' : Bool} (hx : x >>> (40 : Nat) &&& 255 = flw p o false) (hy : y >>> (40 : Nat) &&& 255 = flw p' o' false) :
    ((x ||| y) &&& (1 : W) <<< (40 : Nat)) ||| (x &&& y &&& (2 : W) <<< (40 : Nat)) = (((flw p o false ||| flw p' o' false) &&& 5) ||| (flw p o false &&& flw p' o' false &&& 2)) <<< (40 : Nat) := by
  obtain ⟨x0, x1⟩ := fl_bits hx; obtain ⟨y0, y1⟩ := fl_bits hy
  rw [flw_b0] at x0 y0; rw [flw_b1] at x1 y1
  rw [show (2 : W) <<< (40 : Nat) = (1 : W) <<< (41 : Nat) from by decide, bit_if _ 40 (by decide), bit_if _ 41 (by decide), BitVec.getLsbD_or, BitVec.getLsbD_and, x0, x1, y0, y1, flw_join]
  clear x0 x1 y0 y1 hx hy
  revert p o p' o'; decide

/-- **The second word of a node, as the reader takes it apart.** -/
structure WdOf (w : W) (k r : Nat) (fl c : W) : Prop where
  rg : w >>> (48 : Nat) = nw r
  fl : w >>> (40 : Nat) &&& 255 = fl
  tg : w >>> (32 : Nat) &&& 255 = nw k
  lo : w &&& 4294967295 = c

theorem wd_of {C : Ctx} (hA : DomAll C) {m : W → W} {B : Nat} {N a b c fl w : W} {k r : Nat} (h : Row C m B N k a b c) (hf : ld8 C m (N <<< (4 : Nat) + 13) = some fl) (hw : ld32 C m (N <<< (4 : Nat) + 12) = some w)
    (hr : w >>> (16 : Nat) = nw r) : ld64 C m (N <<< (4 : Nat) + 8) = some (m (w1A N)) ∧ WdOf (m (w1A N)) k r fl c := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := row_rd (C := C) m h.hi (dom_w1 hA h.lo h.hi).1
  have t1 := Option.some.inj (r1.symm.trans h.tg)
  have t2 := Option.some.inj (r2.symm.trans hf)
  have t3 := Option.some.inj (r3.symm.trans h.c)
  have t4 := Option.some.inj (r4.symm.trans hw)
  have lt := (m (w1A N)).isLt
  have e255 : ∀ x : W, (x &&& 255).toNat = x.toNat % 256 := fun x => by rw [BitVec.toNat_and, show (255 : W).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨r5, ?_, ?_, ?_, ?_⟩
  · rw [← hr, ← t4]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
  · rw [← t2]
    refine BitVec.eq_of_toNat_eq ?_
    rw [e255, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · rw [← t1]
    refine BitVec.eq_of_toNat_eq ?_
    rw [e255, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · rw [← t3]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_and, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]; omega

/-- The flags of a closed term. -/
theorem fl_closed {env : Env} {t : Expr} {fl : W} (h : FlOf env t fl) (hc : t.hasFvar = false) : ∃ p o, fl = flw p o false := by
  obtain ⟨o, h, -⟩ := h
  exact ⟨_, o, by rw [h, hc]⟩
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.wd_of
#print axioms NM.nmask_fit
#print axioms ConPanqueque.Lift.Nd.clip_app
#print axioms ConPanqueque.Lift.Nd.clip_bind
#print axioms ConPanqueque.Lift.Nd.flags2
