import ConPanqueque.Lift.Trial.LnNum
import ConPanqueque.Lift.Trial.LnMisc

/-!
# Trial: the forms of the line readers

What the templates of the line functions expand to: a text compared eight bytes at a time through aligned words, and a number after it. `RdOk C p n`: the `n` bytes from `p` can be read.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

/-- The bytes at `p` can be read, as many as a line without a string needs. -/
structure RdOk (C : Ctx) (p : W) (n : Nat) : Prop where
  lt : p.toNat + n + 64 < 2 ^ 64
  dom : ∀ k, k < n → C.dom (align8 (p + nw k)) = true

theorem al_add {q : W} {o : Nat} (ho : o % 8 = 0) (hq : q.toNat + o < 2 ^ 64) : align8 q + nw o = align8 (q + nw o) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := align8_toNat q
  have h2 := align8_toNat (q + nw o)
  have h3 := off_nat (p := q) (k := o) hq
  rw [h2, h3, off_nat (by omega), h1]; omega

/-- The aligned word at the offset `o` of the window at `d`. -/
def wd (m : W → W) (p : W) (d o : Nat) : W := m (align8 (p + nw d) + nw o)

section
variable {C : Ctx} {m : W → W} {p : W} {n : Nat}

theorem RdOk.w (h : RdOk C p n) {q : W} {d : Nat} (hq : q = p + nw d) {c : W} (o : Nat) (hc : c = nw o) (ho : o % 8 = 0) (hd : d + o < n) :
    ld64 C m ((q &&& 18446744073709551608) + c) = some (wd m p d o) := by
  subst hq hc
  have := h.lt
  have e1 := off_nat (p := p) (k := d) (by omega)
  have e : align8 (p + nw d) + nw o = align8 (p + nw (d + o)) := by rw [al_add ho (by omega), nw_add]
  rw [al_eq]
  unfold ld64 wd
  rw [ite_eq_left (by rw [e]; exact h.dom _ hd)]

theorem RdOk.w0 (h : RdOk C p n) {q : W} {d : Nat} (hq : q = p + nw d) (hd : d < n) : ld64 C m (q &&& 18446744073709551608) = some (wd m p d 0) := by
  have := h.w (m := m) hq (c := 0) 0 rfl rfl hd
  rwa [show (q &&& 18446744073709551608) + (0 : W) = q &&& 18446744073709551608 from BitVec.add_zero _] at this

theorem RdOk.b (h : RdOk C p n) {q : W} {d : Nat} (hq : q = p + nw d) (hd : d < n) : ld8 C m q = some (nw (Bt m p d)) := by
  subst hq; exact ld8_bt m (h.dom d hd)

theorem sg1 (q : W) : ((q &&& 7) <<< (3 : Nat)).toNat < 64 := by rw [sh_nat]; have := Nat.mod_lt q.toNat (show 0 < 8 by decide); omega
theorem sg2 (q : W) : (63 ^^^ (q &&& 7) <<< (3 : Nat)).toNat < 64 := by rw [sh_nat']; omega

/-- The window from the words. -/
theorem RdOk.win (h : RdOk C p n) {q : W} {d : Nat} (hq : q = p + nw d) (o o' : Nat) (ho : o % 8 = 0) (e : o' = o + 8) (hd : d + o < n) :
    (wd m p d o >>> ((q &&& 7) <<< (3 : Nat)).toNat ||| wd m p d o' <<< (1 : Nat) <<< (63 ^^^ (q &&& 7) <<< (3 : Nat)).toNat).toNat = W8 (Bt m p) (d + o) := by
  subst hq e; have := h.lt
  exact wnd (by omega) ho rfl rfl

end

/-! ### Rules -/

theorem wp_g {α : Type} {p : Prop} [Decidable p] {m n : PM σ α} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : p) (h1 : wp m Q X s) : wp (if p then m else n) Q X s := by rwa [ite_eq_left h]

/-- The guards of the two shifts. -/
theorem wp_gg {α : Type} {q : W} {m : PM σ α} {n n' : PM σ α} {Q : α → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h1 : wp m Q X s) :
    wp (if ((q &&& 7) <<< (3 : Nat)).toNat < 64 then (if (63 ^^^ (q &&& 7) <<< (3 : Nat)).toNat < 64 then m else n) else n') Q X s := wp_g (sg1 q) (wp_g (sg2 q) h1)

/-! ### Literals -/

/-- The `k` low bytes of `c`. -/
def bs : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, c => UInt8.ofNat (c % 256) :: bs k (c / 256)

theorem bs_len : ∀ k c, (bs k c).length = k
  | 0, _ => rfl
  | k + 1, c => congrArg (· + 1) (bs_len k (c / 256))

def wn (B : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | d, k + 1 => B d + 256 * wn B (d + 1) k

theorem wn_ats {B : Nat → Nat} (hB : ∀ k, B k < 256) : ∀ k d c, wn B d k = c → Ats B d (bs k c)
  | 0, _, _, _ => .nil _ _
  | k + 1, d, c, h => by
    have h : B d + 256 * wn B (d + 1) k = c := h
    have := hB d
    refine .app (l := [UInt8.ofNat (c % 256)]) (.one ?_) (wn_ats hB k (d + 1) (c / 256) (by omega))
    rw [u8_nat (Nat.mod_lt _ (by decide))]; omega

theorem wn_mod {B : Nat → Nat} (hB : ∀ k, B k < 256) : ∀ k j d, wn B d (k + j) % 256 ^ k = wn B d k
  | 0, _, _ => Nat.mod_one _
  | k + 1, j, d => by
    have h := wn_mod hB k j (d + 1)
    show wn B d (k + 1 + j) % _ = _
    rw [show k + 1 + j = (k + j) + 1 by omega]
    show (B d + 256 * wn B (d + 1) (k + j)) % 256 ^ (k + 1) = B d + 256 * wn B (d + 1) k
    have h0 := hB d
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k), Nat.mod_mul, show (B d + 256 * wn B (d + 1) (k + j)) % 256 = B d by omega, show (B d + 256 * wn B (d + 1) (k + j)) / 256 = wn B (d + 1) (k + j) by omega, h]

theorem W8_wn (B : Nat → Nat) (d : Nat) : W8 B d = wn B d 8 := by
  show _ = B d + 256 * (B (d + 1) + 256 * (B (d + 2) + 256 * (B (d + 3) + 256 * (B (d + 4) + 256 * (B (d + 5) + 256 * (B (d + 6) + 256 * (B (d + 7) + 256 * 0)))))))
  unfold W8; omega

/-- **A comparison of eight bytes.** -/
theorem lit8 {B : Nat → Nat} (hB : ∀ k, B k < 256) {x c : W} {d : Nat} (hx : x.toNat = W8 B d) (h : x = c) : Ats B d (bs 8 c.toNat) := wn_ats hB 8 d _ (by rw [← h, hx, W8_wn])

/-- **A comparison of `k` bytes under a mask.** -/
theorem litk {B : Nat → Nat} (hB : ∀ k, B k < 256) {x c c' : W} {d : Nat} (hx : x.toNat = W8 B d) (k : Nat) (hk : k ≤ 8) (hc : c'.toNat = (2 ^ (8 * k) - 1) * 2 ^ 0) (h : x &&& c' = c) : Ats B d (bs k c.toNat) := by
  refine wn_ats hB k d _ ?_
  rw [← h, msk_nat x 0 (8 * k) hc, hx, W8_wn, Nat.pow_zero, Nat.div_one, Nat.mul_one, show (2 : Nat) ^ (8 * k) = 256 ^ k by rw [Nat.pow_mul], show (8 : Nat) = k + (8 - k) by omega]
  rw [show 8 - k = 8 - k from rfl, show k + (8 - k) = k + (8 - k) from rfl]
  exact (wn_mod hB k (8 - k) d).symm

/-- One byte. -/
theorem lit1 {m : W → W} {p : W} {d : Nat} {c : W} (c' : UInt8) (hc : c.toNat = c'.toNat) (h : nw (Bt m p d) = c) : Ats (Bt m p) d [c'] := .one (by rw [← hc, ← h, nw_toNat (Nat.lt_trans (Bt_lt m p d) (by decide))])

theorem Ats.app' {B : Nat → Nat} {d e : Nat} {l l' : List UInt8} (h : Ats B d l) (h' : Ats B e l') (he : e = d + l.length) : Ats B d (l ++ l') := by subst he; exact h.app h'

/-! ### The failure -/

/-- A line that is refused. -/
theorem bad_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (p : W) {Q : W → St σ → Prop} {s : St σ} : wp (Nm.l_fe_bad C p) Q X s := by
  dsimp only [Nm.l_fe_bad, Nm.s_fe_bad]
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  exact wp_throw (hP _)

theorem bad_call {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (p : W) {Q : SR → St σ → Prop} {s : St σ} :
    wp ((Nm.l_fe_bad C p).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s := wp_call ((bad_wp (Q := fun _ _ => False) hA hP p).imp (fun _ _ h => h.elim) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.RdOk.w
#print axioms ConPanqueque.Lift.Txt.litk
#print axioms ConPanqueque.Lift.Txt.bad_call
