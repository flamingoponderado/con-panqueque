import ConPanqueque.Lift.Checker.HdRd
import ConPanqueque.Lift.Checker.JsPerm

/-!
# the re-spelling's work area

The text of the line grows at 273804165120 (255 GiB); the spans of the values that are being read are on a stack at 278099132416 (259 GiB).  **`cp_wp`**, **`out_wp`**: bytes are added.  **`push_wp`**, **`sift_wp`**, **`join_wp`**: a span goes on the stack, sinks to its place (the spans are permuted, nothing more is said), and the spans above a mark become one.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt

variable {σ : Type}

/-- What the reading of a line for its re-spelling writes. -/
def CanW (q : W) : Prop := q.toNat = 68719483392 ∨ (273804165120 ≤ q.toNat ∧ q.toNat < 281320357912)

/-- The end of the text and of the stack. -/
structure Cn (m : W → W) (o t : Nat) : Prop where
  eo : m 281320357888 = 273804165120 + nw o
  ol : o ≤ 4294967296
  et : m 281320357896 = 278099132416 + nw (16 * t)
  tl : t ≤ 67108864

/-- The text before `o` and the spans before `t` stay. -/
structure CS (s s' : St σ) (o t : Nat) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q, ¬ CanW q → s'.mem q = s.mem q
  txt : ∀ k, k < o → Bt s'.mem 273804165120 k = Bt s.mem 273804165120 k
  stk : ∀ q : W, 278099132416 ≤ q.toNat → q.toNat < 278099132416 + 16 * t → s'.mem q = s.mem q

theorem CS.refl (s : St σ) (o t : Nat) : CS s s o t := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem CS.still {s s' s'' : St σ} {o t : Nat} (h : CS s s' o t) (h1 : s''.mem = s'.mem) (h2 : s''.ffi = s'.ffi) : CS s s'' o t := ⟨h2.trans h.ffi, by rw [h1]; exact h.same, by rw [h1]; exact h.txt, by rw [h1]; exact h.stk⟩
theorem CS.trans {s s' s'' : St σ} {o t o' t' : Nat} (h : CS s s' o t) (h' : CS s' s'' o' t') (ho : o ≤ o') (ht : t ≤ t') : CS s s'' o t :=
  ⟨h'.ffi.trans h.ffi, fun q hq => (h'.same q hq).trans (h.same q hq), fun k hk => (h'.txt k (by omega)).trans (h.txt k hk), fun q a b => (h'.stk q a (by omega)).trans (h.stk q a b)⟩

/-- `S` was added to the text. -/
structure App (s s' : St σ) (o t : Nat) (S : List UInt8) : Prop where
  cs : CS s s' o t
  cn : Cn s'.mem (o + S.length) t
  ats : Ats (Bt s'.mem 273804165120) o S
  st : s'.mem 281320357904 = s.mem 281320357904

theorem _root_.ConPanqueque.Lift.Txt.Ats.keep {B B' : Nat → Nat} {d : Nat} {l : List UInt8} (h : Ats B d l) (e : ∀ k, k < d + l.length → B' k = B k) : Ats B' d l := fun i hi => (e _ (by omega)).trans (h i hi)

theorem App.trans {s s' s'' : St σ} {o t : Nat} {S S' : List UInt8} (h : App s s' o t S) (h' : App s' s'' (o + S.length) t S') : App s s'' o t (S ++ S') :=
  ⟨h.cs.trans h'.cs (by omega) (Nat.le_refl _), by rw [List.length_append, ← Nat.add_assoc]; exact h'.cn, (h.ats.keep h'.cs.txt).app h'.ats, h'.st.trans h.st⟩

theorem App.still {s s' s'' : St σ} {o t : Nat} {S : List UInt8} (h : App s s' o t S) (h1 : s''.mem = s'.mem) (h2 : s''.ffi = s'.ffi) : App s s'' o t S :=
  ⟨h.cs.still h1 h2, by rw [h1]; exact h.cn, by rw [h1]; exact h.ats, by rw [h1]; exact h.st⟩

theorem App.of_still {s s' s'' : St σ} {o t : Nat} {S : List UInt8} (h : App s' s'' o t S) (h1 : s'.mem = s.mem) (h2 : s'.ffi = s.ffi) : App s s'' o t S :=
  ⟨(CS.still (CS.refl s o t) h1 h2).trans h.cs (Nat.le_refl _) (Nat.le_refl _), h.cn, h.ats, by rw [h.st, h1]⟩

theorem iz {p : Prop} [Decidable p] (h : (if p then (1 : W) else 0) = 0) : ¬ p := fun c => by rw [ite_eq_left c] at h; exact absurd h (by decide)
theorem inz {p : Prop} [Decidable p] (h : (if p then (1 : W) else 0) ≠ 0) : p := Decidable.byContradiction fun c => h (ite_eq_right c)

theorem tN {k : Nat} (h : k ≤ 4294967296) : (273804165120 + nw k : W).toNat = 273804165120 + k := off_nat (p := 273804165120) (by rw [show (273804165120 : W).toNat = 273804165120 from rfl]; omega)
theorem pN {k : Nat} (h : k ≤ 2147483648) : (278099132416 + nw k : W).toNat = 278099132416 + k := off_nat (p := 278099132416) (by rw [show (278099132416 : W).toNat = 278099132416 from rfl]; omega)
theorem sbN {a b : W} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by rw [BitVec.toNat_sub]; have := a.isLt; have := b.isLt; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {o t : Nat}

/-- **A byte is written.** -/
theorem put (hA : DomAll C) (m : W → W) {a : W} (h1 : 2 ^ 30 + 8 ≤ a.toNat) (h2 : a.toNat < 335007449088) (w : W) : ∃ m', st8 C m a w = some m' ∧ byt m' a = w.toNat % 256 ∧
    (∀ (b : W) k, 2 ^ 30 + 8 ≤ b.toNat → b.toNat + k < 335007449088 → b.toNat + k ≠ a.toNat → Bt m' b k = Bt m b k) ∧ (∀ q : W, q.toNat ≠ a.toNat / 8 * 8 → m' q = m q) := by
  have a8 := align8_toNat a
  have hd : C.dom (align8 a) = true := hA _ (by omega) (by omega) (by omega)
  obtain ⟨m', e1, e2, e3, e4, -⟩ := st8_frame (m := m) w hd
  refine ⟨m', e1, ?_, fun b k b1 b2 b3 => Bt_st8 hA b1 (by omega) e4 b2 b3, fun q hq => e3 q fun c => hq (by rw [c, a8])⟩
  have z : a + nw 0 = a := BitVec.add_zero a
  have := ld8_bt (C := C) m' (p := a) (k := 0) (by rw [z]; exact hd)
  rw [z, e2] at this
  have l := Bt_lt m' a 0
  have := nw_inj' (i := w.toNat % 256) (by omega) (by omega) (Option.some.inj this)
  unfold Bt at this; rw [z] at this; exact this.symm

/-- **`can_out`**, with the words that stay. -/
theorem outF_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : Cn s.mem o t) {c : W} (c' : UInt8) (hc : c.toNat = c'.toNat) :
    wp (Nm.l_can_out C c) (fun _ s' => App s s' o t [c'] ∧ ∀ q : W, 278099132416 ≤ q.toNat → q.toNat ≠ 281320357888 → s'.mem q = s.mem q) X s := by
  have pT : (273804165120 : W).toNat = 273804165120 := rfl
  have ol := h.ol
  have en := tN ol
  dsimp only [Nm.l_can_out, Nm.s_can_out]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.eo]
  refine wp_ite (fun _ => wp_throw (hE _ _)) fun k => ?_
  have k : o < 4294967296 := by rw [BitVec.le_def, en, show (278099132416 : W).toNat = 278099132416 from rfl] at k; omega
  obtain ⟨m', e1, e2, e3, e4⟩ := put hA s.mem (a := 273804165120 + nw o) (by omega) (by omega) c
  refine wp_upd e1 (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_))
  have n1 : ∀ q : W, q.toNat ≠ 281320357888 → upd1 m' 281320357888 (273804165120 + nw o + 1) q = m' q := fun q hq => upd1_ne _ _ fun c => hq (by rw [c]; rfl)
  have b1 : ∀ k, k ≤ o → Bt (upd1 m' 281320357888 (273804165120 + nw o + 1)) 273804165120 k = Bt m' 273804165120 k := fun k hk => by
    have := tN (k := k) (by omega); have a8 := align8_toNat (273804165120 + nw k)
    unfold Bt byt; rw [n1 _ (by omega)]
  refine ⟨⟨⟨rfl, fun q hq => ?_, fun k hk => (b1 k (by omega)).trans (e3 _ _ (by decide) (by omega) (by omega)), fun q q1 q2 => ?_⟩, ⟨?_, by show o + 1 ≤ _; omega, ?_, h.tl⟩, .one ?_, ?_⟩, fun q q1 q2 => (n1 q q2).trans (e4 q (by omega))⟩
  · unfold CanW at hq; exact (n1 q (by omega)).trans (e4 q (by omega))
  · have := h.tl; exact (n1 q (by omega)).trans (e4 q (by omega))
  · exact (upd1_self m' 281320357888 _).trans (nw_add _ o 1)
  · exact (n1 _ (by decide)).trans ((e4 _ (by rw [show (281320357896 : W).toNat = 281320357896 from rfl]; omega)).trans h.et)
  · refine (b1 o (Nat.le_refl _)).trans (e2.trans ?_)
    rw [hc]; exact Nat.mod_eq_of_lt c'.toNat_lt
  · exact (n1 281320357904 (by decide)).trans (e4 _ (by rw [show (281320357904 : W).toNat = 281320357904 from rfl]; omega))

/-- **`can_out`.** -/
theorem out_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : Cn s.mem o t) {c : W} (c' : UInt8) (hc : c.toNat = c'.toNat) : wp (Nm.l_can_out C c) (fun _ s' => App s s' o t [c']) X s :=
  (outF_wp hA hE h c' hc).imp (fun _ _ x => x.1) fun _ _ _ x => x

/-- **`can_cp`**: the bytes `S` at `A`, which are the input's or the work area's. -/
theorem cp_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h : Cn s.mem o t) {A b : W} {S : List UInt8} (h1 : 2 ^ 30 + 8 ≤ A.toNat) (h2 : A.toNat + S.length ≤ 273804165120 + o) (hS : Ats (Bt s.mem A) 0 S) (hb : b = A + nw S.length) :
    wp (Nm.l_can_cp C A b) (fun _ s' => App s s' o t S) X s := by
  subst hb
  have pT : (273804165120 : W).toNat = 273804165120 := rfl
  have ol := h.ol
  have en := tN ol
  have eb := off_nat (p := A) (k := S.length) (by omega)
  dsimp only [Nm.l_can_cp, Nm.s_can_cp]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.eo]
  refine wp_ite (fun _ => wp_throw (hE _ _)) fun k => ?_
  have k : o + S.length ≤ 4294967296 := by
    rw [BitVec.lt_def, sbN (by rw [en]; exact Nat.add_le_add_left ol _), sbN (by rw [eb]; omega), en, eb, show (278099132416 : W).toNat = 278099132416 from rfl] at k; omega
  let I : Nat → St σ → Prop := fun i s' => s'.ffi = s.ffi ∧ (∀ (b : W) k, 2 ^ 30 + 8 ≤ b.toNat → b.toNat + k < 273804165120 + o → Bt s'.mem b k = Bt s.mem b k) ∧
    (∀ j (hj : j < S.length), j < i → Bt s'.mem 273804165120 (o + j) = S[j].toNat) ∧ ∀ q : W, ¬ (273804165120 ≤ q.toNat ∧ q.toNat < 278099132416) → s'.mem q = s.mem q
  refine wp_retS (wp_seqM (fun vs s' => vs.getD 0 0 = 273804165120 + nw (o + S.length) ∧ I S.length s') (wp_while (fun vs s' => ∃ i, vs = [273804165120 + nw (o + i), A + nw i, A + nw S.length] ∧ i ≤ S.length ∧ I i s') ?_
    ⟨0, by rw [Nat.add_zero, show A + nw 0 = A from BitVec.add_zero A], Nat.zero_le _, rfl, fun _ _ _ _ => rfl, fun _ _ c => absurd c (Nat.not_lt_zero _), fun _ _ => rfl⟩) ?_)
  · rintro _ s1 ⟨i, rfl, hi, f1, i1, i2, i3⟩
    have ei := off_nat (p := A) (k := i) (by omega)
    have et := tN (k := o + i) (by omega)
    refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
    · have c : ¬ (A + nw i < A + nw S.length) := iz c
      rw [BitVec.lt_def, ei, eb] at c
      obtain rfl : i = S.length := by omega
      exact ⟨rfl, f1, i1, i2, i3⟩
    · have c : A + nw i < A + nw S.length := inz c
      rw [BitVec.lt_def, ei, eb] at c
      have c : i < S.length := by omega
      have a8 := align8_toNat (A + nw i)
      refine wp_ev (ld8_bt (C := C) s1.mem (p := A) (k := i) (hA _ (by omega) (by omega) (by omega))) ?_
      have eS : Bt s1.mem A i = S[i].toNat := (i1 A i h1 (by omega)).trans (by have := hS i c; rwa [Nat.zero_add] at this)
      have l256 := Bt_lt s1.mem A i
      obtain ⟨m', e1, e2, e3, e4⟩ := put hA s1.mem (a := 273804165120 + nw (o + i)) (by omega) (by omega) (nw (Bt s1.mem A i))
      refine wp_upd e1 (wp_pure ⟨i + 1, ?_, by omega, f1, fun b k b1 b2 => (e3 b k b1 (by omega) (by omega)).trans (i1 b k b1 b2), fun j hj hji => ?_, fun q hq => (e4 q (by omega)).trans (i3 q hq)⟩)
      · show [273804165120 + nw (o + i) + 1, A + nw i + 1, _] = _
        rw [show 273804165120 + nw (o + i) + 1 = 273804165120 + nw (o + (i + 1)) from nw_add _ _ 1, show A + nw i + 1 = A + nw (i + 1) from nw_add _ _ 1]
      · by_cases ej : j = i
        · subst ej
          refine Eq.trans ?_ eS
          refine Eq.trans (show Bt m' 273804165120 (o + j) = byt m' (273804165120 + nw (o + j)) from rfl) (e2.trans ?_)
          rw [nw64 (by omega)]; exact Nat.mod_eq_of_lt l256
        · exact (e3 _ _ (by decide) (by omega) (by omega)).trans (i2 j hj (by omega))
  · rintro vs s1 ⟨ev, f1, i1, i2, i3⟩
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
    rw [ev]
    have n1 : ∀ q : W, q.toNat ≠ 281320357888 → upd1 s1.mem 281320357888 (273804165120 + nw (o + S.length)) q = s1.mem q := fun q hq => upd1_ne _ _ fun c => hq (by rw [c]; rfl)
    have b1 : ∀ k, k < 4294967296 → Bt (upd1 s1.mem 281320357888 (273804165120 + nw (o + S.length))) 273804165120 k = Bt s1.mem 273804165120 k := fun k hk => by
      have := tN (k := k) (by omega); have a8 := align8_toNat (273804165120 + nw k)
      unfold Bt byt; rw [n1 _ (by omega)]
    refine ⟨⟨f1, fun q hq => ?_, fun k hk => (b1 k (by omega)).trans (i1 _ _ (by decide) (by omega)), fun q q1 q2 => ?_⟩, ⟨upd1_self s1.mem 281320357888 _, k, ?_, h.tl⟩, fun j hj => (b1 _ (by omega)).trans (i2 j hj hj), ?_⟩
    · unfold CanW at hq; exact (n1 q (by omega)).trans (i3 q (by omega))
    · have := h.tl; exact (n1 q (by omega)).trans (i3 q (by omega))
    · exact (n1 281320357896 (by decide)).trans ((i3 _ (by decide)).trans h.et)
    · exact (n1 281320357904 (by decide)).trans (i3 _ (by decide))

/-! ### The stack -/

/-- The spans of the texts `Ls` are on the stack from `t0` on; the texts are before `o`. -/
def Stk (m : W → W) (t0 o : Nat) (Ls : List (List UInt8)) : Prop := ∀ i (h : i < Ls.length), ∃ a, m (278099132416 + nw (16 * (t0 + i))) = 273804165120 + nw a ∧ m (278099132416 + nw (16 * (t0 + i) + 8)) = 273804165120 + nw (a + Ls[i].length) ∧
  a + Ls[i].length ≤ o ∧ Ats (Bt m 273804165120) a Ls[i]

theorem Stk.nil (m : W → W) (t0 o : Nat) : Stk m t0 o [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem Stk.keep {s s' : St σ} {t0 o o' : Nat} {Ls : List (List UInt8)} (h : Stk s.mem t0 o Ls) (hs : CS s s' o (t0 + Ls.length)) (ho : o ≤ o') (ht : t0 + Ls.length ≤ 67108864) : Stk s'.mem t0 o' Ls := fun i hi => by
  obtain ⟨a, a1, a2, a3, a4⟩ := h i hi
  have p1 := pN (k := 16 * (t0 + i)) (by omega)
  have p2 := pN (k := 16 * (t0 + i) + 8) (by omega)
  exact ⟨a, (hs.stk _ (by omega) (by omega)).trans a1, (hs.stk _ (by omega) (by omega)).trans a2, by omega, a4.keep fun k hk => hs.txt k (by omega)⟩

/-- **`can_push`.** -/
theorem push_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {a t0 o1 : Nat} {S : List UInt8} {Ls : List (List UInt8)} (h : Cn s.mem (a + S.length) (t0 + Ls.length)) (hs : s.mem 281320357904 = 273804165120 + nw a) (ha : Ats (Bt s.mem 273804165120) a S) (hL : Stk s.mem t0 o1 Ls) (ho : o1 ≤ a) :
    wp (Nm.l_can_push C) (fun _ s' => CS s s' (a + S.length) t0 ∧ Cn s'.mem (a + S.length) (t0 + (Ls ++ [S]).length) ∧ Stk s'.mem t0 (a + S.length) (Ls ++ [S])) X s := by
  have ol := h.ol
  have tl := h.tl
  have et := pN (k := 16 * (t0 + Ls.length)) (by omega)
  have et8 := pN (k := 16 * (t0 + Ls.length) + 8) (by omega)
  dsimp only [Nm.l_can_push, Nm.s_can_push]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.et]
  refine wp_ite (fun _ => wp_throw (hE _ _)) fun k => ?_
  have k : t0 + Ls.length < 67108864 := by rw [BitVec.le_def, et, show (279172874240 : W).toNat = 279172874240 from rfl] at k; omega
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_))
  rw [show (278099132416 + nw (16 * (t0 + Ls.length)) + 8 : W) = 278099132416 + nw (16 * (t0 + Ls.length) + 8) from nw_add _ _ 8]
  refine wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_))
  have cO : (281320357888 : W).toNat = 281320357888 := rfl
  have cP : (281320357896 : W).toNat = 281320357896 := rfl
  have e0 : upd1 s.mem (278099132416 + nw (16 * (t0 + Ls.length))) (s.mem 281320357904) 281320357888 = 273804165120 + nw (a + S.length) := (upd1_ne _ _ (ne_of_toNat (by omega))).trans h.eo
  dsimp only
  rw [e0, hs]
  obtain ⟨m', em⟩ : ∃ m', m' = upd1 (upd1 (upd1 s.mem (278099132416 + nw (16 * (t0 + Ls.length))) (273804165120 + nw a)) (278099132416 + nw (16 * (t0 + Ls.length) + 8)) (273804165120 + nw (a + S.length))) 281320357896 (278099132416 + nw (16 * (t0 + Ls.length)) + 16) := ⟨_, rfl⟩
  rw [← em]
  have n1 : ∀ q : W, q.toNat ≠ 278099132416 + 16 * (t0 + Ls.length) → q.toNat ≠ 278099132416 + (16 * (t0 + Ls.length) + 8) → q.toNat ≠ 281320357896 → m' q = s.mem q := fun q q1 q2 q3 => by
    rw [em, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
  have b1 : ∀ k, k < 4294967296 → Bt m' 273804165120 k = Bt s.mem 273804165120 k := fun k hk => by
    have := tN (k := k) (by omega); have a8 := align8_toNat (273804165120 + nw k)
    unfold Bt byt; rw [n1 _ (by omega) (by omega) (by omega)]
  have cs : CS s ⟨m', s.clock, s.ffi⟩ (a + S.length) (t0 + Ls.length) := ⟨rfl, fun q hq => by unfold CanW at hq; exact n1 q (by omega) (by omega) (by omega), fun k hk => b1 k (by omega), fun q q1 q2 => n1 q (by omega) (by omega) (by omega)⟩
  refine ⟨⟨rfl, cs.same, cs.txt, fun q q1 q2 => cs.stk q q1 (by omega)⟩, ⟨(n1 _ (by omega) (by omega) (by decide)).trans h.eo, ol, ?_, by rw [List.length_append]; exact k⟩, fun i hi => ?_⟩
  · show m' _ = _
    rw [em, upd1_self, show (278099132416 + nw (16 * (t0 + Ls.length)) + 16 : W) = 278099132416 + nw (16 * (t0 + Ls.length) + 16) from nw_add _ _ 16, List.length_append]; rfl
  · by_cases c : i < Ls.length
    · rw [List.getElem_append_left c]; exact (hL.keep (o' := a + S.length) (s' := ⟨m', s.clock, s.ffi⟩) ⟨cs.ffi, cs.same, fun k hk => cs.txt k (by omega), cs.stk⟩ (by omega) tl) i c
    · obtain rfl : i = Ls.length := by rw [List.length_append] at hi; exact Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.not_lt.1 c)
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      refine ⟨a, ?_, ?_, Nat.le_refl _, ha.keep fun k hk => b1 k (by omega)⟩
      · show m' _ = _
        rw [em, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
      · show m' _ = _
        rw [em, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]

/-- **`can_keylt`** only reads. -/
theorem keylt_wp (hA : DomAll C) {a b e : W} (ha : 273804165120 ≤ a.toNat) (ha' : a.toNat ≤ 278099132416) (hb : 273804165120 ≤ b.toNat) (hb' : b.toNat ≤ 278099132416) (he : e.toNat ≤ 278099132416) :
    wp (Nm.l_can_keylt C a b e) (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  dsimp only [Nm.l_can_keylt, Nm.s_can_keylt]
  let Q : SR → St σ → Prop := retQ fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi
  refine wp_retS (wp_seqI (Q := Q) (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) (wp_while (fun vs s' => ∃ a b : W, vs = [a, b, e] ∧ 273804165120 ≤ a.toNat ∧ a.toNat ≤ 278099132416 ∧ 273804165120 ≤ b.toNat ∧ b.toNat ≤ 278099132416 ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨a, b, rfl, ha, ha', hb, hb', rfl, rfl⟩) fun _ _ h => wp_pure h)
  rintro _ s1 ⟨a, b, rfl, a1, a2, b1, b2, h⟩
  refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
  have ea : (a + 1).toNat = a.toNat + 1 := off_nat (p := a) (k := 1) (by omega)
  have eb : (b + 1).toNat = b.toNat + 1 := off_nat (p := b) (k := 1) (by omega)
  refine wp_seqS (wp_ite (fun _ => wp_pure h) fun k1 => wp_pure (wp_seqS (wp_ite (fun _ => wp_pure h) fun k2 => wp_pure ?_)))
  have k1 : ¬ e ≤ a + 1 := k1
  have k2 : ¬ e ≤ b + 1 := k2
  rw [BitVec.le_def, ea] at k1
  rw [BitVec.le_def, eb] at k2
  have rd : ∀ q : W, 273804165120 ≤ q.toNat → q.toNat ≤ 278099132416 → ∃ w, ld8 C s1.dec.mem q = some w := fun q q1 q2 => by
    have a8 := align8_toNat q
    have z : q + nw 0 = q := BitVec.add_zero q
    exact ⟨_, by have := ld8_bt (C := C) s1.dec.mem (p := q) (k := 0) (by rw [z]; exact hA _ (by omega) (by omega) (by omega)); rwa [z] at this⟩
  obtain ⟨x, hx⟩ := rd (a + 1) (by omega) (by omega)
  obtain ⟨y, hy⟩ := rd (b + 1) (by omega) (by omega)
  refine wp_ev hx (wp_ev hy (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure h) fun _ => wp_pure ?_))))
  refine wp_ite (fun _ => wp_pure h) fun _ => wp_ite (fun _ => wp_ite (fun _ => wp_pure h) fun _ => wp_pure h) fun _ => wp_pure ⟨a + 1, b + 1, rfl, by omega, by omega, by omega, by omega, h⟩

theorem Bt_ge {m m' : W → W} (h : ∀ q : W, q.toNat < 278099132416 → m' q = m q) {k : Nat} (hk : k < 4294967296) : Bt m' 273804165120 k = Bt m 273804165120 k := by
  have := tN (k := k) (by omega); have a8 := align8_toNat (273804165120 + nw k)
  unfold Bt byt; rw [h _ (by omega)]

set_option maxRecDepth 4000 in
/-- **`can_sift`**: the spans are permuted. -/
theorem sift_wp (hA : DomAll C) {t0 o : Nat} {Ls : List (List UInt8)} (h : Cn s.mem o (t0 + Ls.length)) (hL : Stk s.mem t0 o Ls) (h0 : Ls ≠ []) :
    wp (Nm.l_can_sift C (278099132416 + nw (16 * t0))) (fun _ s' => CS s s' o t0 ∧ Cn s'.mem o (t0 + Ls.length) ∧ ∃ Ls', Ls'.Perm Ls ∧ Stk s'.mem t0 o Ls') X s := by
  have ol := h.ol
  have tl := h.tl
  have l0 : 0 < Ls.length := List.length_pos_iff.2 h0
  have eo := tN ol
  dsimp only [Nm.l_can_sift, Nm.s_can_sift]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_)
  rw [h.et, h.eo]
  let I : St σ → List (List UInt8) → Prop := fun s' Ls' => CS s s' o t0 ∧ Cn s'.mem o (t0 + Ls.length) ∧ Ls'.Perm Ls ∧ Stk s'.mem t0 o Ls'
  have fin : ∀ s' Ls', I s' Ls' → wp (PM.pure (SR.retv 0)) (retQ fun _ s' => CS s s' o t0 ∧ Cn s'.mem o (t0 + Ls.length) ∧ ∃ Ls', Ls'.Perm Ls ∧ Stk s'.mem t0 o Ls') X s' := fun s' Ls' ⟨a, b, c, d⟩ => wp_pure ⟨a, b, Ls', c, d⟩
  refine wp_retS (wp_seqM (fun _ s' => ∃ Ls', I s' Ls') (wp_while (fun vs s' => ∃ j Ls', vs = [273804165120 + nw o, 278099132416 + nw (16 * (t0 + j)), 278099132416 + nw (16 * t0)] ∧ j < Ls.length ∧ I s' Ls') ?_
    ⟨Ls.length - 1, Ls, ?_, by omega, .refl _ _ _, h, .refl _, hL⟩) fun _ s' ⟨Ls', q⟩ => fin s' Ls' q)
  · rintro _ s1 ⟨j, Ls', rfl, hj, c1, c2, c3, c4⟩
    have ej := pN (k := 16 * (t0 + j)) (by omega)
    have e0 := pN (k := 16 * t0) (by omega)
    refine ⟨_, rfl, fun _ => ⟨Ls', c1, c2, c3, c4⟩, fun c => ?_⟩
    have c : (278099132416 + nw (16 * t0) : W) < 278099132416 + nw (16 * (t0 + j)) := inz c
    rw [BitVec.lt_def, e0, ej] at c
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have len := c3.length_eq
    obtain ⟨a, a1, a2, a3, a4⟩ := c4 (k + 1) (by omega)
    obtain ⟨b, b1, b2, b3, b4⟩ := c4 k (by omega)
    have ek := pN (k := 16 * (t0 + k)) (by omega)
    have ej8 := pN (k := 16 * (t0 + (k + 1)) + 8) (by omega)
    have ek8 := pN (k := 16 * (t0 + k) + 8) (by omega)
    have x1 : (278099132416 + nw (16 * (t0 + (k + 1))) - 16 : W) = 278099132416 + nw (16 * (t0 + k)) := BitVec.eq_of_toNat_eq (by rw [sbN (by rw [ej]; show 16 ≤ _; omega), ej, ek]; show _ - 16 = _; omega)
    have x2 : (278099132416 + nw (16 * (t0 + (k + 1))) - 8 : W) = 278099132416 + nw (16 * (t0 + k) + 8) := BitVec.eq_of_toNat_eq (by rw [sbN (by rw [ej]; show 8 ≤ _; omega), ej, ek8]; show _ - 8 = _; omega)
    have x3 : (278099132416 + nw (16 * (t0 + (k + 1))) + 8 : W) = 278099132416 + nw (16 * (t0 + (k + 1)) + 8) := nw_add _ _ 8
    nrm
    rw [x1]
    refine wp_ev ((glb hA _ _ (by omega) (by omega) (by omega)).trans (congrArg some a1)) (wp_ev ((glb hA _ _ (by omega) (by omega) (by omega)).trans (congrArg some b1)) (wp_popS ?_))
    have ta := tN (k := a) (by omega); have tb := tN (k := b) (by omega)
    refine wp_call ((keylt_wp hA (by omega) (by omega) (by omega) (by omega) (by omega)).imp (fun w s2 ⟨m2, f2⟩ => ?_) fun _ _ _ x => wp_throw x)
    have m2 : s2.mem = s1.mem := m2
    have f2 : s2.ffi = s1.ffi := f2
    refine wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun _ => wp_pure ?_))
    · exact ⟨Ls', c1.still m2 f2, by rw [m2]; exact c2, c3, by rw [m2]; exact c4⟩
    show wp _ _ _ _
    nrm
    rw [x1, x2, x3]
    refine wp_ev ((glb hA _ _ (by omega) (by omega) (by omega)).trans (congrArg some ((congrFun m2 _).trans a2))) (wp_ev ((glb hA _ _ (by omega) (by omega) (by omega)).trans (congrArg some ((congrFun m2 _).trans b2))) ?_)
    refine wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_st64 (hA _ (by omega) (by omega) (by omega)) (wp_pure ?_))))
    dsimp only
    rw [m2]
    obtain ⟨m', em⟩ : ∃ m', m' = upd1 (upd1 (upd1 (upd1 s1.mem (278099132416 + nw (16 * (t0 + (k + 1)))) (273804165120 + nw b)) (278099132416 + nw (16 * (t0 + (k + 1)) + 8)) (273804165120 + nw (b + Ls'[k].length))) (278099132416 + nw (16 * (t0 + k))) (273804165120 + nw a))
      (278099132416 + nw (16 * (t0 + k) + 8)) (273804165120 + nw (a + Ls'[k + 1].length)) := ⟨_, rfl⟩
    rw [← em]
    have n1 : ∀ q : W, ¬ (278099132416 + 16 * (t0 + k) ≤ q.toNat ∧ q.toNat < 278099132416 + 16 * (t0 + k) + 32) → m' q = s1.mem q := fun q hq => by
      rw [em, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
    have b' : ∀ k, k < 4294967296 → Bt m' 273804165120 k = Bt s1.mem 273804165120 k := fun k hk => Bt_ge (fun q hq => n1 q (by omega)) hk
    have cs : CS s1 ⟨m', s2.clock, s2.ffi⟩ o t0 := ⟨f2, fun q hq => by unfold CanW at hq; exact n1 q (by omega), fun k hk => b' k (by omega), fun q q1 q2 => n1 q (by omega)⟩
    have hp : ((Ls'.set (k + 1) Ls'[k]).set k Ls'[k + 1]).Perm Ls' := List.set_set_perm (as := Ls') (i := k + 1) (j := k) (by omega) (by omega)
    refine ⟨k, (Ls'.set (k + 1) Ls'[k]).set k Ls'[k + 1], rfl, by omega, c1.trans cs (Nat.le_refl _) (Nat.le_refl _),
      ⟨(n1 _ (by rw [show (281320357888 : W).toNat = 281320357888 from rfl]; omega)).trans c2.eo, ol, (n1 _ (by rw [show (281320357896 : W).toNat = 281320357896 from rfl]; omega)).trans c2.et, tl⟩, hp.trans c3, fun i hi => ?_⟩
    rw [List.length_set, List.length_set] at hi
    have v1 : m' (278099132416 + nw (16 * (t0 + k))) = 273804165120 + nw a := by rw [em, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
    have v2 : m' (278099132416 + nw (16 * (t0 + k) + 8)) = 273804165120 + nw (a + Ls'[k + 1].length) := by rw [em, upd1_self]
    have v3 : m' (278099132416 + nw (16 * (t0 + (k + 1)))) = 273804165120 + nw b := by rw [em, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
    have v4 : m' (278099132416 + nw (16 * (t0 + (k + 1)) + 8)) = 273804165120 + nw (b + Ls'[k].length) := by rw [em, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
    by_cases i1 : i = k
    · subst i1
      rw [List.getElem_set_self]
      exact ⟨a, v1, v2, a3, a4.keep fun k hk => b' k (by omega)⟩
    by_cases i2 : i = k + 1
    · subst i2
      rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      exact ⟨b, v3, v4, b3, b4.keep fun k hk => b' k (by omega)⟩
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      obtain ⟨c, d1, d2, d3, d4⟩ := c4 i hi
      have i8 := pN (k := 16 * (t0 + i)) (by omega); have i9 := pN (k := 16 * (t0 + i) + 8) (by omega)
      exact ⟨c, (n1 _ (by omega)).trans d1, (n1 _ (by omega)).trans d2, d3, d4.keep fun k hk => b' k (by omega)⟩
  · have e1 := pN (k := 16 * (t0 + Ls.length)) (by omega); have e2 := pN (k := 16 * (t0 + (Ls.length - 1))) (by omega)
    rw [show (278099132416 + nw (16 * (t0 + Ls.length)) - 16 : W) = 278099132416 + nw (16 * (t0 + (Ls.length - 1))) from BitVec.eq_of_toNat_eq (by rw [sbN (by rw [e1]; show 16 ≤ _; omega), e1, e2]; show _ - 16 = _; omega)]

/-- The texts with commas between them. -/
def jn : List (List UInt8) → List UInt8
  | [] => []
  | S :: L => S ++ (L.map (44 :: ·)).flatten

theorem jn_snoc : ∀ (L : List (List UInt8)) (S : List UInt8), L ≠ [] → jn (L ++ [S]) = jn L ++ 44 :: S
  | [], _, h => absurd rfl h
  | T :: L, S, _ => by simp [jn]

set_option maxRecDepth 4000 in
/-- **`can_join`**: the spans become one text. -/
theorem join_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {t0 o : Nat} {Ls : List (List UInt8)} (h : Cn s.mem o (t0 + Ls.length)) (hL : Stk s.mem t0 o Ls) {x y : W} (x' y' : UInt8) (hx : x.toNat = x'.toNat) (hy : y.toNat = y'.toNat) :
    wp (Nm.l_can_join C (278099132416 + nw (16 * t0)) x y) (fun _ s' => CS s s' o t0 ∧ Cn s'.mem (o + (x' :: jn Ls ++ [y']).length) t0 ∧ s'.mem 281320357904 = 273804165120 + nw o ∧ Ats (Bt s'.mem 273804165120) o (x' :: jn Ls ++ [y'])) X s := by
  have ol := h.ol
  have tl := h.tl
  dsimp only [Nm.l_can_join, Nm.s_can_join]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_)
  rw [h.et, h.eo]
  have e0 := pN (k := 16 * t0) (by omega)
  have eT := pN (k := 16 * (t0 + Ls.length)) (by omega)
  let V : Nat → List W := fun i => [278099132416 + nw (16 * (t0 + i)), 278099132416 + nw (16 * (t0 + Ls.length)), 273804165120 + nw o, 278099132416 + nw (16 * t0), x, y]
  refine wp_retS (wp_seqS (wp_call ((out_wp (s := s.dec) hA hE h x' hx).imp (fun _ s1 a1 => wp_pure ?_) fun _ _ _ x => wp_throw x)))
  have a1 : App s s1 o (t0 + Ls.length) [x'] := a1.of_still rfl rfl
  refine wp_seqM (fun vs s2 => vs = V Ls.length ∧ App s s2 o (t0 + Ls.length) (x' :: jn Ls)) (wp_while (fun vs s2 => ∃ i, vs = V i ∧ i ≤ Ls.length ∧ App s s2 o (t0 + Ls.length) (x' :: jn (Ls.take i))) ?_ ⟨0, rfl, Nat.zero_le _, a1⟩) ?_
  · rintro _ s2 ⟨i, rfl, hi, a2⟩
    have ei := pN (k := 16 * (t0 + i)) (by omega)
    have ei8 := pN (k := 16 * (t0 + i) + 8) (by omega)
    refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
    · have c : ¬ (278099132416 + nw (16 * (t0 + i)) : W) < 278099132416 + nw (16 * (t0 + Ls.length)) := iz c
      rw [BitVec.lt_def, ei, eT] at c
      obtain rfl : i = Ls.length := by omega
      rw [List.take_length] at a2
      exact ⟨rfl, a2⟩
    have c : (278099132416 + nw (16 * (t0 + i)) : W) < 278099132416 + nw (16 * (t0 + Ls.length)) := inz c
    rw [BitVec.lt_def, ei, eT] at c
    have c : i < Ls.length := by omega
    refine wp_seqM (fun vs s3 => vs = V i ∧ App s s3 o (t0 + Ls.length) (x' :: (if i = 0 then [] else jn (Ls.take i) ++ [44]))) (wp_ite (fun k => ?_) fun k => wp_pure ⟨rfl, ?_⟩) ?_
    · have k : ¬ (278099132416 + nw (16 * (t0 + i)) : W) = 278099132416 + nw (16 * t0) := k
      have i0 : i ≠ 0 := fun c => k (by rw [c]; rfl)
      refine wp_call ((out_wp (s := s2.dec.dec) (c := (44 : W)) hA hE a2.cn 44 rfl).imp (fun _ s3 a3 => wp_pure ⟨rfl, ?_⟩) fun _ _ _ x => wp_throw x)
      rw [ite_eq_right i0]
      exact a2.trans (a3.of_still rfl rfl)
    · have k : (278099132416 + nw (16 * (t0 + i)) : W) = 278099132416 + nw (16 * t0) := Decidable.not_not.1 k
      obtain rfl : i = 0 := by have := congrArg BitVec.toNat k; rw [ei, e0] at this; omega
      exact a2.still rfl rfl
    rintro _ s3 ⟨rfl, a3⟩
    have hL3 := hL.keep a3.cs (Nat.le_refl _) tl
    obtain ⟨a, b1, b2, b3, b4⟩ := hL3 i c
    show wp (PM.ev (fun s => ld64 C s.mem (278099132416 + nw (16 * (t0 + i)))) fun v => PM.ev (fun s => ld64 C s.mem (278099132416 + nw (16 * (t0 + i)) + 8)) _) _ _ _
    rw [show (278099132416 + nw (16 * (t0 + i)) + 8 : W) = 278099132416 + nw (16 * (t0 + i) + 8) from nw_add _ _ 8]
    refine wp_ev ((glb hA _ _ (by omega) (by omega) (by omega)).trans (congrArg some b1)) (wp_ev ((glb hA _ _ (by omega) (by omega) (by omega)).trans (congrArg some b2)) ?_)
    have ta := tN (k := a) (by omega)
    refine wp_seqS (wp_call ((cp_wp (s := s3.dec) (A := 273804165120 + nw a) (S := Ls[i]) hA hE a3.cn (by omega) (by omega) b4.off (nw_add _ _ _).symm).imp (fun _ s4 a4 => wp_pure (wp_pure ⟨i + 1, ?_, c, ?_⟩)) fun _ _ _ x => wp_throw x))
    · show (278099132416 + nw (16 * (t0 + i)) + 16 : W) :: _ = _
      rw [show (278099132416 + nw (16 * (t0 + i)) + 16 : W) = 278099132416 + nw (16 * (t0 + (i + 1))) from nw_add _ _ 16]
    · have a5 := a3.trans (a4.of_still rfl rfl)
      have e : x' :: jn (Ls.take (i + 1)) = x' :: (if i = 0 then [] else jn (Ls.take i) ++ [44]) ++ Ls[i] := by
        rw [← List.take_append_getElem c]
        by_cases i0 : i = 0
        · subst i0; simp [jn]
        · rw [ite_eq_right i0, jn_snoc _ _ (by intro c'; have := congrArg List.length c'; rw [List.length_take] at this; simp only [List.length_nil] at this; omega)]; simp
      rw [e]; exact a5
  · rintro _ s2 ⟨rfl, a2⟩
    refine wp_seqS (wp_call ((out_wp (s := s2.dec) hA hE a2.cn y' hy).imp (fun _ s3 a3 => wp_pure ?_) fun _ _ _ x => wp_throw x))
    have a4 := a2.trans (a3.of_still rfl rfl)
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_))
    obtain ⟨m', em⟩ : ∃ m', m' = upd1 (upd1 s3.mem 281320357904 (273804165120 + nw o)) 281320357896 (278099132416 + nw (16 * t0)) := ⟨_, rfl⟩
    show CS s ⟨upd1 (upd1 s3.mem 281320357904 (273804165120 + nw o)) 281320357896 (278099132416 + nw (16 * t0)), s3.clock, s3.ffi⟩ o t0 ∧ Cn (upd1 (upd1 s3.mem 281320357904 (273804165120 + nw o)) 281320357896 (278099132416 + nw (16 * t0))) _ t0 ∧
      upd1 (upd1 s3.mem 281320357904 (273804165120 + nw o)) 281320357896 (278099132416 + nw (16 * t0)) 281320357904 = _ ∧ Ats (Bt (upd1 (upd1 s3.mem 281320357904 (273804165120 + nw o)) 281320357896 (278099132416 + nw (16 * t0))) _) _ _
    rw [← em]
    have n1 : ∀ q : W, q.toNat ≠ 281320357904 → q.toNat ≠ 281320357896 → m' q = s3.mem q := fun q q1 q2 => by
      rw [em, upd1_ne _ _ fun c => q2 (by rw [c]; rfl), upd1_ne _ _ fun c => q1 (by rw [c]; rfl)]
    have ol4 := a4.cn.ol
    have b1 : ∀ k, k < 4294967296 → Bt m' 273804165120 k = Bt s3.mem 273804165120 k := fun k hk => Bt_ge (fun q hq => n1 q (by omega) (by omega)) hk
    refine ⟨⟨a4.cs.ffi, fun q hq => ?_, fun k hk => (b1 k (by omega)).trans (a4.cs.txt k hk), fun q q1 q2 => (n1 q (by omega) (by omega)).trans (a4.cs.stk q q1 (by omega))⟩,
      ⟨(n1 _ (by decide) (by decide)).trans a4.cn.eo, ol4, by rw [em, upd1_self], by omega⟩, ?_, a4.ats.keep fun k hk => b1 k (by omega)⟩
    · refine (n1 q ?_ ?_).trans (a4.cs.same q hq) <;> (unfold CanW at hq; omega)
    · rw [em, upd1_ne _ _ (by decide), upd1_self]
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.sift_wp
#print axioms ConPanqueque.Lift.Front.join_wp
