import ConPanqueque.Lift.Trial.LnSlow
import ConPanqueque.Lift.Trial.BlobNew
import ConPanqueque.Lift.Trial.TabLim

/-!
# Trial: the hash of a name's component

`fe_name_intern(pre, a, len)`: the component is `len` bytes at `a`, or the number `a` when `len` is all ones.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- A component: the bytes of a string, or a number. -/
inductive Cmpt where
  | str (l : List UInt8)
  | num (v : Nat)

def Cmpt.lenW : Cmpt → W
  | .str l => nw l.length
  | .num _ => 4294967295

/-- The first word of a name's row. -/
def nmW0 (pre : Nat) (c : Cmpt) : W := nw pre ||| c.lenW <<< (32 : Nat)

/-- The bytes, and zeros after them. -/
def lb (l : List UInt8) (k : Nat) : Nat := (l.getD k 0).toNat

theorem lb_lt (l : List UInt8) (k : Nat) : lb l k < 256 := (l.getD k 0).toNat_lt
theorem lb_out {l : List UInt8} {k : Nat} (h : l.length ≤ k) : lb l k = 0 := by unfold lb; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
theorem lb_in {l : List UInt8} {k : Nat} (h : k < l.length) : lb l k = (l[k]).toNat := by unfold lb; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- The hash after `j` full words. -/
def hsF (l : List UInt8) (z : W) : Nat → W
  | 0 => z
  | j + 1 => lstep (hsF l z j) (nw (W8 (lb l) (8 * j)))

def hsC (z : W) : Cmpt → W
  | .num v => lstep z (nw v)
  | .str l => if 8 * (l.length / 8) < l.length then lstep (hsF l z (l.length / 8)) (nw (W8 (lb l) (8 * (l.length / 8)))) else hsF l z (l.length / 8)

/-- The hash of a name. -/
def nhash (pre : Nat) (c : Cmpt) : W :=
  let z := hsC (nmW0 pre c * 11400714819323198485) c
  ((z ^^^ z >>> (29 : Nat)) * 1609587929392839161) >>> (32 : Nat)

theorem nhash_lt (pre : Nat) (c : Cmpt) : (nhash pre c).toNat < 2 ^ 32 := by
  unfold nhash; dsimp only
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))

/-- The bytes `l` stand at `a`. -/
structure SrcB (C : Ctx) (m : W → W) (a : W) (l : List UInt8) : Prop where
  rd : RdOk C a (l.length + 16)
  txt : Ats (Bt m a) 0 l

/-- The component is what the arguments say. -/
def SrcC (C : Ctx) (m : W → W) (a : W) : Cmpt → Prop
  | .str l => SrcB C m a l ∧ l.length < 4294967295
  | .num v => a = nw v ∧ v < 2 ^ 48

theorem SrcB.bt {m : W → W} {a : W} {l : List UInt8} (h : SrcB C m a l) {k : Nat} (hk : k < l.length) : Bt m a k = lb l k := by
  have := h.txt k hk; rw [Nat.zero_add] at this; rw [lb_in hk]; exact this

theorem W8_congr {B B' : Nat → Nat} {d : Nat} (h : ∀ k, k < 8 → B (d + k) = B' (d + k)) : W8 B d = W8 B' d := by
  unfold W8
  rw [show B d = B' d from h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem wn_congr {B B' : Nat → Nat} : ∀ k d, (∀ i, i < k → B (d + i) = B' (d + i)) → wn B d k = wn B' d k
  | 0, _, _ => rfl
  | k + 1, d, h => by
    show B d + 256 * wn B (d + 1) k = B' d + 256 * wn B' (d + 1) k
    rw [show B d = B' d from h 0 (by omega), wn_congr (B := B) (B' := B') k (d + 1) fun i hi => by have := h (i + 1) (by omega); rwa [show d + (i + 1) = d + 1 + i by omega] at this]

theorem wn_zero {B : Nat → Nat} : ∀ k d, (∀ i, i < k → B (d + i) = 0) → wn B d k = 0
  | 0, _, _ => rfl
  | k + 1, d, h => by
    show B d + 256 * wn B (d + 1) k = 0
    rw [show B d = 0 from h 0 (by omega), wn_zero k (d + 1) fun i hi => by have := h (i + 1) (by omega); rwa [show d + (i + 1) = d + 1 + i by omega] at this]

theorem wn_split {B : Nat → Nat} : ∀ j k d, wn B d (j + k) = wn B d j + 256 ^ j * wn B (d + j) k
  | 0, k, d => by rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul]; exact (Nat.zero_add _).symm
  | j + 1, k, d => by
    rw [show j + 1 + k = (j + k) + 1 by omega]
    show B d + 256 * wn B (d + 1) (j + k) = B d + 256 * wn B (d + 1) j + _
    rw [wn_split j k (d + 1), show d + 1 + j = d + (j + 1) by omega, Nat.pow_succ, Nat.mul_add, Nat.mul_comm (256 ^ j) 256, Nat.mul_assoc, Nat.add_assoc]

/-- The last window, masked. -/
theorem tail_win {m : W → W} {a : W} {l : List UInt8} (h : SrcB C m a l) {x : W} {d r : Nat} (hx : x.toNat = W8 (Bt m a) d) (hr : d + r = l.length) (h0 : 0 < r) (h8 : r < 8) :
    x &&& ((1 : W) <<< (8 * r) - 1) = nw (W8 (lb l) d) := by
  have hp : 2 ^ (8 * r) = 256 ^ r := by rw [Nat.pow_mul]
  have p56 : 2 ^ (8 * r) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  have p0 := Nat.two_pow_pos (8 * r)
  have hc : ((1 : W) <<< (8 * r) - 1).toNat = (2 ^ (8 * r) - 1) * 2 ^ 0 := by
    have e : ((1 : W) <<< (8 * r)).toNat = 2 ^ (8 * r) := by rw [BitVec.toNat_shiftLeft, show (1 : W).toNat = 1 from rfl, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, e, show (1 : W).toNat = 1 from rfl]; omega
  have e1 : W8 (lb l) d = wn (lb l) d r := by
    have s := wn_split (B := lb l) r (8 - r) d
    rw [show r + (8 - r) = 8 by omega, wn_zero (8 - r) (d + r) fun i _ => lb_out (by omega), Nat.mul_zero, Nat.add_zero] at s
    rw [W8_wn, s]
  have e2 : W8 (Bt m a) d % 256 ^ r = wn (Bt m a) d r := by
    have s := wn_mod (Bt_lt m a) r (8 - r) d
    rw [show r + (8 - r) = 8 by omega] at s; rw [W8_wn, s]
  apply BitVec.eq_of_toNat_eq
  rw [msk_nat x 0 (8 * r) hc, hx, Nat.pow_zero, Nat.div_one, Nat.mul_one, hp, e2, e1, wn_congr r d fun i hi => h.bt (by omega)]
  refine (nw64 ?_).symm
  have := wn_mod (lb_lt l) r 0 d
  rw [Nat.add_zero] at this
  rw [← this]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)

theorem W8_lt {B : Nat → Nat} (hB : ∀ k, B k < 256) (d : Nat) : W8 B d < 2 ^ 64 := by
  have := hB d; have := hB (d + 1); have := hB (d + 2); have := hB (d + 3); have := hB (d + 4); have := hB (d + 5); have := hB (d + 6); have := hB (d + 7)
  unfold W8; omega

/-- **The hash of the component.** -/
theorem hash_wp {s : St σ} {a : W} {c : Cmpt} (hs : SrcC C s.mem a c) (z w p : W) {Q : SR → St σ → Prop}
    (hK : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → Q (.norm [hsC z c, w, p, a, c.lenW]) s') :
    wp (if c.lenW = 4294967295 then PM.pure (SR.norm [((z <<< (23 : Nat) ||| z >>> (41 : Nat)) ^^^ a) * 14029467366897019727, w, p, a, c.lenW])
      else PM.popS (fun vs => vs.tail.tail)
        ((PM.while (fun x1 _ => some (if x1.getD 1 0 + 8 ≤ x1.getD 0 0 then 1 else 0))
          (fun x => PM.ev (fun s => ld64 C s.mem (x.getD 1 0 &&& 18446744073709551608)) fun v =>
            if ((x.getD 1 0 &&& 7) <<< (3 : Nat)).toNat < 64 then
              PM.ev (fun s => ld64 C s.mem ((x.getD 1 0 &&& 18446744073709551608) + 8)) fun v_1 =>
                if BitVec.toNat (63 ^^^ (x.getD 1 0 &&& 7) <<< (3 : Nat)) < 64 then
                  PM.pure (SR.norm ((x.set 2 (((x.getD 2 0 <<< (23 : Nat) ||| x.getD 2 0 >>> (41 : Nat)) ^^^ (v >>> ((x.getD 1 0 &&& 7) <<< (3 : Nat)).toNat ||| v_1 <<< (1 : Nat) <<< BitVec.toNat (63 ^^^ (x.getD 1 0 &&& 7) <<< (3 : Nat)))) * 14029467366897019727)).set 1 (x.getD 1 0 + 8)))
                else PM.fault
            else PM.fault)
          [a + c.lenW, a, z, w, p, a, c.lenW]).seqS fun x =>
          if x.getD 1 0 < x.getD 0 0 then
            PM.ev (fun s => ld64 C s.mem (x.getD 1 0 &&& 18446744073709551608)) fun y =>
              if ((x.getD 1 0 &&& 7) <<< (3 : Nat)).toNat < 64 then
                PM.ev (fun s => ld64 C s.mem ((x.getD 1 0 &&& 18446744073709551608) + 8)) fun y_1 =>
                  if BitVec.toNat (63 ^^^ (x.getD 1 0 &&& 7) <<< (3 : Nat)) < 64 then
                    if ((x.getD 0 0 - x.getD 1 0) <<< (3 : Nat)).toNat < 64 then
                      PM.pure (SR.norm (x.set 2 (((x.getD 2 0 <<< (23 : Nat) ||| x.getD 2 0 >>> (41 : Nat)) ^^^ (y >>> ((x.getD 1 0 &&& 7) <<< (3 : Nat)).toNat ||| y_1 <<< (1 : Nat) <<< BitVec.toNat (63 ^^^ (x.getD 1 0 &&& 7) <<< (3 : Nat))) &&& (1 : W) <<< ((x.getD 0 0 - x.getD 1 0) <<< (3 : Nat)).toNat - 1) * 14029467366897019727)))
                    else PM.fault
                  else PM.fault
              else PM.fault
          else PM.pure (SR.norm x))) Q X s := by
  cases c with
  | num v =>
    obtain ⟨rfl, -⟩ := hs
    exact wp_ite (fun _ => wp_pure (hK s rfl rfl)) fun h => absurd rfl h
  | str l =>
    obtain ⟨hs, hl⟩ := hs
    have hlt := hs.rd.lt
    have eL : (nw l.length).toNat = l.length := nw64 (by omega)
    refine wp_ite (fun h => ?_) fun _ => ?_
    · have := congrArg BitVec.toNat (show nw l.length = 4294967295 from h)
      rw [eL, show (4294967295 : W).toNat = 4294967295 from rfl] at this; omega
    refine wp_popS (wp_seqI (fun vs s' => vs = [a + nw l.length, a + nw (8 * (l.length / 8)), hsF l z (l.length / 8), w, p, a, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
    · refine wp_while (fun vs s' => ∃ j, 8 * j ≤ l.length ∧ vs = [a + nw l.length, a + nw (8 * j), hsF l z j, w, p, a, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_
        ⟨0, Nat.zero_le _, by rw [show a + nw (8 * 0) = a from BitVec.add_zero a]; rfl, rfl, rfl⟩
      rintro _ ⟨m1, k1, f1⟩ ⟨j, hj, rfl, m2, f2⟩
      dsimp only at m2 f2
      subst m2 f2
      have cc : a + nw (8 * j) + 8 ≤ a + nw l.length ↔ 8 * j + 8 ≤ l.length := by
        rw [show a + nw (8 * j) + 8 = a + nw (8 * j + 8) from nw_add a _ 8, BitVec.le_def, off_nat (by omega), off_nat (by omega)]; omega
      refine ⟨if 8 * j + 8 ≤ l.length then 1 else 0, by simp only [List.getD_cons_zero, List.getD_cons_succ, cc], fun h => ?_, fun h => ?_⟩
      · have : ¬ 8 * j + 8 ≤ l.length := fun y => by rw [ite_eq_left y] at h; exact absurd h (by decide)
        obtain rfl : j = l.length / 8 := by omega
        exact ⟨rfl, rfl, rfl⟩
      have jl : 8 * j + 8 ≤ l.length := Decidable.not_not.mp fun y => h (ite_eq_right y)
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      refine wp_ev (hs.rd.w0 (m := s.mem) rfl (by omega)) (wp_g (sg1 _) (wp_ev (hs.rd.w (m := s.mem) rfl 8 rfl rfl (by omega)) (wp_g (sg2 _) (wp_pure ⟨j + 1, by omega, ?_, rfl, rfl⟩))))
      have hw := hs.rd.win (m := s.mem) (d := 8 * j) rfl 0 8 rfl rfl (by omega)
      have ew : (wd s.mem a (8 * j) 0 >>> ((a + nw (8 * j) &&& 7) <<< (3 : Nat)).toNat ||| wd s.mem a (8 * j) 8 <<< (1 : Nat) <<< (63 ^^^ (a + nw (8 * j) &&& 7) <<< (3 : Nat)).toNat) = nw (W8 (lb l) (8 * j)) := by
        apply BitVec.eq_of_toNat_eq
        rw [hw, nw64 (W8_lt (lb_lt l) _)]
        exact W8_congr fun k hk => hs.bt (by omega)
      rw [ew, show a + nw (8 * j) + 8 = a + nw (8 * (j + 1)) from nw_add a _ 8]; rfl
    · rintro _ ⟨m1, k1, f1⟩ ⟨rfl, m2, f2⟩
      dsimp only at m2 f2
      subst m2 f2
      obtain ⟨J, hJ⟩ : ∃ J, J = l.length / 8 := ⟨_, rfl⟩
      have eH : hsC z (.str l) = if 8 * J < l.length then lstep (hsF l z J) (nw (W8 (lb l) (8 * J))) else hsF l z J := by rw [hJ]; rfl
      rw [← hJ]
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
      have cc : a + nw (8 * J) < a + nw l.length ↔ 8 * J < l.length := by
        rw [BitVec.lt_def, off_nat (by omega), off_nat (by omega)]; omega
      refine wp_ite (fun h => ?_) fun h => ?_
      · have h := cc.1 h
        have es : ((a + nw l.length - (a + nw (8 * J))) <<< (3 : Nat)).toNat = 8 * (l.length - 8 * J) := by
          rw [show l.length = 8 * J + (l.length - 8 * J) by omega, nw_sub, shl_nat, nw64 (by omega)]; omega
        refine wp_ev (hs.rd.w0 (m := s.mem) rfl (by omega)) (wp_g (sg1 _) (wp_ev (hs.rd.w (m := s.mem) rfl 8 rfl rfl (by omega)) (wp_g (sg2 _) (wp_g (by rw [es]; omega) (wp_pure ?_)))))
        have hw := hs.rd.win (m := s.mem) (d := 8 * J) rfl 0 8 rfl rfl (by omega)
        rw [es, tail_win hs (r := l.length - 8 * J) hw (by omega) (by omega) (by omega)]
        have := hK ⟨s.mem, k1, s.ffi⟩ rfl rfl
        rw [eH, ite_eq_left h] at this; exact this
      · have h := fun y => h (cc.2 y)
        have := hK ⟨s.mem, k1, s.ffi⟩ rfl rfl
        rw [eH, ite_eq_right h] at this
        exact wp_pure this

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.tail_win
#print axioms ConPanqueque.Lift.Txt.nhash_lt
#print axioms ConPanqueque.Lift.Txt.hash_wp
