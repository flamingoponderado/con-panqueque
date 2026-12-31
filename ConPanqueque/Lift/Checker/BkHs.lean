import ConPanqueque.Lift.Checker.BkHr

/-!
# the rows of the class table

A row (128 bytes) is written in two parts: `rowA3`, `rowB7`.  **`Kx.MsT`**: the table holds the classes.  **`Kx.mbDescs`**: a member's constructors, written out.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- Row `c` of the table at `ms`. -/
def msA (ms : W) (c : Nat) : W := ms + nw c <<< (7 : Nat)

theorem msA_nat {p : W} {i : Nat} (hi : i < 2 ^ 32) (hp : p.toNat < 2 ^ 39) : (msA p i).toNat = p.toNat + 128 * i := by
  show (p + nw i <<< (7 : Nat)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat hi, Nat.shiftLeft_eq]
  omega

/-- The addresses of the table and of the counts behind it. -/
def MsH (ms hi : Nat) (a : Nat) : Prop := ms ≤ a ∧ a < hi

/-- A half word stays when another half word is written, and when a word elsewhere is. -/
theorem st32_one {m : W → W} {a : W} (v : W) (h4 : a.toNat % 4 = 0) (hd : C.dom (align8 a) = true) :
    ∃ m', ConPanqueque.Lift.st32 C m a v = some m' ∧ ld32 C m' a = some (lo32 v) ∧ (∀ b : W, b.toNat % 4 = 0 → b.toNat ≠ a.toNat → ld32 C m' b = ld32 C m b) ∧ ∀ q : W, q.toNat ≠ (align8 a).toNat → m' q = m q := by
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := m) (a := a) v h4 hd
  exact ⟨m', e1, e2, fun b hb hn => e3 b hb fun q => hn (congrArg _ q), fun q hq => e4 q fun e => hq (congrArg _ e)⟩

theorem st64_one {m : W → W} {a : W} (v : W) (hd : C.dom a = true) :
    ∃ m', ConPanqueque.Lift.st64 C m a v = some m' ∧ m' a = v ∧ (∀ b : W, b.toNat % 4 = 0 → (align8 b).toNat ≠ a.toNat → ld32 C m' b = ld32 C m b) ∧ ∀ q : W, q.toNat ≠ a.toNat → m' q = m q :=
  ⟨upd1 m a v, st64_dom hd, upd1_self m a v, fun b hb hn => ld32_congr hb (upd1_ne _ _ fun q => hn (congrArg _ q)), fun q hq => upd1_ne _ _ fun e => hq (congrArg _ e)⟩

section
variable {a : W}

theorem row_off (hh : a.toNat < 2 ^ 39) (i : W) (hi : i.toNat < 128) : (a + i).toNat = a.toNat + i.toNat := by rw [BitVec.toNat_add]; omega

set_option maxHeartbeats 2000000 in
/-- **The first three words.** -/
theorem rowA3 (m : W → W) (h8 : a.toNat % 8 = 0) (hd : ∀ q : W, q.toNat % 8 = 0 → a.toNat ≤ q.toNat → q.toNat < a.toNat + 128 → C.dom q = true) (hh : a.toNat < 2 ^ 39) (v0 v4 v60 : W) :
    ∃ m1, ConPanqueque.Lift.st32 C m a v0 = some m1 ∧ ∃ m2, ConPanqueque.Lift.st32 C m1 (a + 4) v4 = some m2 ∧ ∃ m3, ConPanqueque.Lift.st32 C m2 (a + 60) v60 = some m3 ∧
      (∀ q : W, q.toNat < a.toNat ∨ a.toNat + 128 ≤ q.toNat → m3 q = m q) ∧ ld32 C m3 (a + 0) = some (lo32 v0) ∧ ld32 C m3 (a + 4) = some (lo32 v4) ∧ ld32 C m3 (a + 60) = some (lo32 v60) := by
  have e4 : (a + 4).toNat = a.toNat + 4 := row_off hh 4 (by decide)
  have e60 : (a + 60).toNat = a.toNat + 60 := row_off hh 60 (by decide)
  have a0 : (align8 a).toNat = a.toNat := by rw [align8_toNat]; omega
  have a4 : (align8 (a + 4)).toNat = a.toNat := by rw [align8_toNat, e4]; omega
  have a60 : (align8 (a + 60)).toNat = a.toNat + 56 := by rw [align8_toNat, e60]; omega
  obtain ⟨m1, p1, r1, f1, w1⟩ := st32_one (C := C) (m := m) (a := a) v0 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m2, p2, r2, f2, w2⟩ := st32_one (C := C) (m := m1) (a := a + 4) v4 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m3, p3, r3, f3, w3⟩ := st32_one (C := C) (m := m2) (a := a + 60) v60 (by omega) (hd _ (by omega) (by omega) (by omega))
  refine ⟨m1, p1, m2, p2, m3, p3, fun q hq => ?_, ?_, ?_, r3⟩
  · rw [w3 q (by omega), w2 q (by omega), w1 q (by omega)]
  · rw [show a + 0 = a from BitVec.add_zero a, f3 a (by omega) (by omega), f2 a (by omega) (by omega), r1]
  · rw [f3 _ (by omega) (by omega), r2]

set_option maxHeartbeats 8000000 in
/-- **The other seven.** -/
theorem rowB7 (m : W → W) (h8 : a.toNat % 8 = 0) (hd : ∀ q : W, q.toNat % 8 = 0 → a.toNat ≤ q.toNat → q.toNat < a.toNat + 128 → C.dom q = true) (hh : a.toNat < 2 ^ 39) (v8 v16 v20 v24 v28 v32 v40 : W) :
    ∃ m1, ConPanqueque.Lift.st64 C m (a + 8) v8 = some m1 ∧ ∃ m2, ConPanqueque.Lift.st32 C m1 (a + 16) v16 = some m2 ∧ ∃ m3, ConPanqueque.Lift.st32 C m2 (a + 20) v20 = some m3 ∧ (∀ q : W, q.toNat < a.toNat ∨ a.toNat + 128 ≤ q.toNat → m3 q = m q) ∧
      ∃ m4, ConPanqueque.Lift.st32 C m3 (a + 24) v24 = some m4 ∧ ∃ m5, ConPanqueque.Lift.st32 C m4 (a + 28) v28 = some m5 ∧ ∃ m6, ConPanqueque.Lift.st64 C m5 (a + 32) v32 = some m6 ∧ ∃ m7, ConPanqueque.Lift.st32 C m6 (a + 40) v40 = some m7 ∧
      (∀ q : W, q.toNat < a.toNat ∨ a.toNat + 128 ≤ q.toNat → m7 q = m q) ∧ (ld32 C m7 (a + 0) = ld32 C m (a + 0) ∧ ld32 C m7 (a + 4) = ld32 C m (a + 4) ∧ ld32 C m7 (a + 60) = ld32 C m (a + 60)) ∧
      m7 (a + 8) = v8 ∧ ld32 C m7 (a + 16) = some (lo32 v16) ∧ ld32 C m7 (a + 20) = some (lo32 v20) ∧ ld32 C m7 (a + 24) = some (lo32 v24) ∧ ld32 C m7 (a + 28) = some (lo32 v28) ∧ m7 (a + 32) = v32 ∧ ld32 C m7 (a + 40) = some (lo32 v40) := by
  have e0 : (a + 0).toNat = a.toNat + 0 := row_off hh 0 (by decide)
  have e4 : (a + 4).toNat = a.toNat + 4 := row_off hh 4 (by decide)
  have e8 : (a + 8).toNat = a.toNat + 8 := row_off hh 8 (by decide)
  have e16 : (a + 16).toNat = a.toNat + 16 := row_off hh 16 (by decide)
  have e20 : (a + 20).toNat = a.toNat + 20 := row_off hh 20 (by decide)
  have e24 : (a + 24).toNat = a.toNat + 24 := row_off hh 24 (by decide)
  have e28 : (a + 28).toNat = a.toNat + 28 := row_off hh 28 (by decide)
  have e32 : (a + 32).toNat = a.toNat + 32 := row_off hh 32 (by decide)
  have e40 : (a + 40).toNat = a.toNat + 40 := row_off hh 40 (by decide)
  have e60 : (a + 60).toNat = a.toNat + 60 := row_off hh 60 (by decide)
  have a0 : (align8 (a + 0)).toNat = a.toNat + 0 := by rw [align8_toNat, e0]; omega
  have a4 : (align8 (a + 4)).toNat = a.toNat + 0 := by rw [align8_toNat, e4]; omega
  have a16 : (align8 (a + 16)).toNat = a.toNat + 16 := by rw [align8_toNat, e16]; omega
  have a20 : (align8 (a + 20)).toNat = a.toNat + 16 := by rw [align8_toNat, e20]; omega
  have a24 : (align8 (a + 24)).toNat = a.toNat + 24 := by rw [align8_toNat, e24]; omega
  have a28 : (align8 (a + 28)).toNat = a.toNat + 24 := by rw [align8_toNat, e28]; omega
  have a40 : (align8 (a + 40)).toNat = a.toNat + 40 := by rw [align8_toNat, e40]; omega
  have a60 : (align8 (a + 60)).toNat = a.toNat + 56 := by rw [align8_toNat, e60]; omega
  have h4 : a.toNat % 4 = 0 := by omega
  obtain ⟨m1, p1, r1, f1, w1⟩ := st64_one (C := C) (m := m) (a := a + 8) v8 (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m2, p2, r2, f2, w2⟩ := st32_one (C := C) (m := m1) (a := a + 16) v16 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m3, p3, r3, f3, w3⟩ := st32_one (C := C) (m := m2) (a := a + 20) v20 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m4, p4, r4, f4, w4⟩ := st32_one (C := C) (m := m3) (a := a + 24) v24 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m5, p5, r5, f5, w5⟩ := st32_one (C := C) (m := m4) (a := a + 28) v28 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m6, p6, r6, f6, w6⟩ := st64_one (C := C) (m := m5) (a := a + 32) v32 (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m7, p7, r7, f7, w7⟩ := st32_one (C := C) (m := m6) (a := a + 40) v40 (by omega) (hd _ (by omega) (by omega) (by omega))
  have F3 : ∀ q : W, q.toNat < a.toNat ∨ a.toNat + 128 ≤ q.toNat → m3 q = m q := fun q hq => by rw [w3 q (by omega), w2 q (by omega), w1 q (by omega)]
  refine ⟨m1, p1, m2, p2, m3, p3, F3, m4, p4, m5, p5, m6, p6, m7, p7, fun q hq => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, r7⟩
  · rw [w7 q (by omega), w6 q (by omega), w5 q (by omega), w4 q (by omega)]; exact F3 q hq
  · rw [f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega), f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), f2 _ (by omega) (by omega), f1 _ (by omega) (by omega)]
  · rw [f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega), f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), f2 _ (by omega) (by omega), f1 _ (by omega) (by omega)]
  · rw [f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega), f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), f2 _ (by omega) (by omega), f1 _ (by omega) (by omega)]
  · rw [w7 _ (by omega), w6 _ (by omega), w5 _ (by omega), w4 _ (by omega), w3 _ (by omega), w2 _ (by omega), r1]
  · rw [f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega), f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), r2]
  · rw [f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega), f4 _ (by omega) (by omega), r3]
  · rw [f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega), r4]
  · rw [f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), r5]
  · rw [w7 _ (by omega), r6]
end

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The state after a row is written.** -/
theorem Kx.row128 (x : Kx V G g0 s) {a : W} (h8 : a.toNat % 8 = 0) (hlo : 283467841536 ≤ a.toNat) (hhi : a.toNat + 128 ≤ x.top) {m7 : W → W} (hm : ∀ q : W, q.toNat < a.toNat ∨ a.toNat + 128 ≤ q.toNat → m7 q = s.mem q) :
    ∃ y : Kx V G g0 (⟨m7, s.clock, s.ffi⟩ : St σ), x.Le a.toNat NoW y ∧ y.top = x.top ∧ x.Frd (fun b => a.toNat ≤ b ∧ b < a.toNat + 128) (⟨m7, s.clock, s.ffi⟩ : St σ) := by
  have ht := x.th
  obtain ⟨y, l1, l2, -⟩ := x.pln (s' := ⟨m7, s.clock, s.ffi⟩) (Z := fun q => a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + 128) (k := a.toNat) (.refl _) (fun q hq => hm q (by omega)) (fun q hq => by unfold Pln Cel BvW; omega) fun q hq _ => hq.1
  refine ⟨y, { l1 with ps := fun q q1 _ => l1.ps q q1 fun e => by unfold Pst at q1; omega, se := fun _ => l1.se fun e => by have hs : (292057776656 : W).toNat = 292057776656 := rfl; omega }, l2, fun b b4 b1 b2 b3 => ?_⟩
  have := align8_toNat b
  exact ld32_congr b4 (hm _ (by omega))

/-- **A class in its row**: the arrays lie outside the table's addresses `H`. -/
structure Kx.MsO (x : Kx V G g0 s) (H : Nat → Prop) (a : W) (M : TargetMajor) (j : Nat) : Prop where
  nm : ∃ w, ld32 C s.mem (a + 0) = some w ∧ x.Nm w M.ind
  lv : ∃ w, ld32 C s.mem (a + 4) = some w ∧ x.Ls w M.lvls
  ds : Avd H (s.mem (a + 8)).toNat M.ds.length ∧ x.Ts (s.mem (a + 8)) M.ds
  nd : ld32 C s.mem (a + 16) = some (nw M.ds.length) ∧ M.ds.length < 2 ^ 30
  np : ld32 C s.mem (a + 20) = some (nw M.nPc) ∧ M.nPc < 2 ^ 32
  ni : ld32 C s.mem (a + 24) = some (nw M.nIdx) ∧ M.nIdx < 2 ^ 32
  mb : ld32 C s.mem (a + 28) = some (posW M.member)
  cd : (Avd H (s.mem (a + 32)).toNat (4 * M.ctors.length) ∧ (s.mem (a + 32)).toNat % 8 = 0 ∧ 283467841536 ≤ (s.mem (a + 32)).toNat ∧ (s.mem (a + 32)).toNat + 16 * M.ctors.length ≤ x.top) ∧ x.Dsc (s.mem (a + 32)) M.ctors
  nc : ld32 C s.mem (a + 40) = some (nw M.ctors.length) ∧ M.ctors.length < 2 ^ 28
  sl : ld32 C s.mem (a + 60) = some (nw j)

/-- **The table**: `n` rows are reserved, the classes `Ms` stand in the first ones, with their motives' slots `js`. -/
def Kx.MsT (x : Kx V G g0 s) (ms : W) (hi n : Nat) (Ms : List TargetMajor) (js : List Nat) : Prop :=
  ms.toNat % 8 = 0 ∧ 283467841536 ≤ ms.toNat ∧ (ms.toNat + 128 * n ≤ hi ∧ hi ≤ x.top) ∧ Ms.length ≤ n ∧ js.length = Ms.length ∧ ∀ c (h : c < Ms.length), x.MsO (MsH ms.toNat hi) (msA ms c) Ms[c] (js.getD c 0)

set_option maxHeartbeats 2000000 in
/-- A row stays where its words and the arrays do. -/
theorem Kx.MsO.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} {H H' : Nat → Prop} (hl : x.Le k Z y) (hF : x.Frd H' s') (hH : ∀ b, H' b → H b) {a : W} {M : TargetMajor} {j : Nat} (h : x.MsO H a M j) (h8 : a.toNat % 8 = 0) (ha : a.toNat < 2 ^ 39)
    (e : ∀ q : W, q.toNat % 8 = 0 → a.toNat ≤ q.toNat → q.toNat < a.toNat + 128 → s'.mem q = s.mem q) : y.MsO H a M j := by
  have hx := x.th
  have r : ∀ i : W, i.toNat < 128 → i.toNat % 4 = 0 → ld32 C s'.mem (a + i) = ld32 C s.mem (a + i) := fun i hi h4 => by
    have e1 := row_off ha i hi; have e2 := align8_toNat (a + i)
    exact ld32_congr (by omega) (e _ (by omega) (by omega) (by omega))
  have r8 : s'.mem (a + 8) = s.mem (a + 8) := by have e1 : (a + 8).toNat = a.toNat + 8 := row_off ha 8 (by decide); exact e _ (by omega) (by omega) (by omega)
  have r32 : s'.mem (a + 32) = s.mem (a + 32) := by have e1 : (a + 32).toNat = a.toNat + 32 := row_off ha 32 (by decide); exact e _ (by omega) (by omega) (by omega)
  obtain ⟨⟨w0, n1, n2⟩, ⟨w4, l1, l2⟩, ⟨d1, d2⟩, h16, h20, h24, h28, ⟨⟨c1, c2, c3, c4⟩, c5⟩, h40, h60⟩ := h
  have hn := h40.2
  refine ⟨⟨w0, (r 0 (by decide) (by decide)).trans n1, hl.nm n2⟩, ⟨w4, (r 4 (by decide) (by decide)).trans l1, hl.lvs l2⟩, by rw [r8]; exact ⟨d1, hF.ts hl d2 (d1.mono hH)⟩, ⟨(r 16 (by decide) (by decide)).trans h16.1, h16.2⟩,
    ⟨(r 20 (by decide) (by decide)).trans h20.1, h20.2⟩, ⟨(r 24 (by decide) (by decide)).trans h24.1, h24.2⟩, (r 28 (by decide) (by decide)).trans h28, ?_, ⟨(r 40 (by decide) (by decide)).trans h40.1, h40.2⟩, (r 60 (by decide) (by decide)).trans h60⟩
  rw [r32]
  exact ⟨⟨c1, c2, c3, Nat.le_trans c4 hl.top⟩, Kx.Dsc.keep hl c5 (by omega) (by omega) (by omega) fun b b4 b1 b2 => hF b b4 (by omega) (by omega) fun q => c1 _ b1 (by omega) (hH _ q)⟩

/-- The table stays. -/
theorem Kx.Le.msT {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) {ms : W} {hi n : Nat} {Ms : List TargetMajor} {js : List Nat} (h : x.MsT ms hi n Ms js) : y.MsT ms hi n Ms js := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have ht := x.th
  refine ⟨h1, h2, ⟨h3.1, Nat.le_trans h3.2 hl.top⟩, h4, h5, fun c hc => ?_⟩
  have e := msA_nat (p := ms) (i := c) (by omega) (by omega)
  exact (h6 c hc).keep hl (H' := fun _ => False) (hl.frd hk) (fun _ q => q.elim) (by omega) (by omega) fun q _ q1 q2 => hl.ar q (by unfold Arn; omega) (by omega)

set_option maxHeartbeats 2000000 in
/-- **One more class**: its row is written, and the counts. -/
theorem Kx.MsT.snoc {x : Kx V G g0 s} {y : Kx V G g0 s'} {ms : W} {hi n : Nat} {Ms : List TargetMajor} {js : List Nat} (h : x.MsT ms hi n Ms js) (hn : Ms.length < n) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : (msA ms Ms.length).toNat ≤ k)
    (hF : x.Frd (fun b => (msA ms Ms.length).toNat ≤ b ∧ b < hi) s') {M : TargetMajor} {j : Nat} (hM : y.MsO (MsH ms.toNat hi) (msA ms Ms.length) M j) :
    y.MsT ms hi n (Ms ++ [M]) (js ++ [j]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have ht := x.th
  have el := msA_nat (p := ms) (i := Ms.length) (by omega) (by omega)
  refine ⟨h1, h2, ⟨h3.1, Nat.le_trans h3.2 hl.top⟩, by rw [List.length_append]; exact hn, by rw [List.length_append, List.length_append, h5]; rfl, fun c hc => ?_⟩
  rw [List.length_append, List.length_singleton] at hc
  by_cases q : c < Ms.length
  · have e := msA_nat (p := ms) (i := c) (by omega) (by omega)
    rw [List.getElem_append_left q, show (js ++ [j]).getD c 0 = js.getD c 0 by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]]
    exact (h6 c q).keep hl hF (fun b hb => by unfold MsH; omega) (by omega) (by omega) fun r r8 r1 r2 => hl.ar r (by unfold Arn; omega) (by omega)
  · obtain rfl : c = Ms.length := by omega
    rw [List.getElem_concat_length rfl, show (js ++ [j]).getD Ms.length 0 = j by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h5, Nat.sub_self]; rfl]
    exact hM

variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The constructors of member `i`**, written out at the top `ou` of the state `x`. -/
theorem Kx.Phs.mbDescs {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) {i : Nat} (hi : i < B.tys.length) {a : Kx V G g0 s'} (xa : x.Le x.top NoW a) {ou : W} (a2 : ou.toNat = x.top) (a3 : ou.toNat + 16 * (gpu B.gm B.cts.length i).length ≤ a.top) {l : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ s2 (z : Kx V G g0 s2), x.Le x.top NoW z → z.top = a.top → z.Dsc ou ((gpu B.gm B.cts.length i).map B.ctv) → Q (.norm (nw (gpu B.gm B.cts.length i).length :: ou :: nw (gpu B.gm B.cts.length i).length :: plP (pl + gpo B.gm B.cts.length i) :: l)) s2) :
    wp (PM.while (fun x1 x2 => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 3 0 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.ev (fun x => ld32 C x.mem (292066164736 + v <<< (6 : Nat) + 0)) fun v_12 => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat)) v_12) (PM.ev (fun x => ld32 C x.mem (292066164736 + v <<< (6 : Nat) + 4)) fun v_13 => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 4) v_13) (PM.ev (fun x => ld32 C x.mem (292066164736 + v <<< (6 : Nat) + 8)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 8) v) (PM.ev (fun x => ld64 C x.mem 292057776176) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (4 : Nat) + 12) v) (PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))))))) (0 :: ou :: nw (gpu B.gm B.cts.length i).length :: plP (pl + gpo B.gm B.cts.length i) :: l)) Q X s' := by
  have hnc := h.tab.ncl
  have hbd := h.bd
  have x8 := x.t8; have xl := x.tl
  have hgn : (gpu B.gm B.cts.length i).length ≤ B.cts.length := Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  have hgo : gpo B.gm B.cts.length i ≤ B.cts.length := gpo_le
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hah := a.th
  refine wp_count (a := 0) (b := 2) (n := (gpu B.gm B.cts.length i).length) (by omega) (fun k vs s2 => k ≤ (gpu B.gm B.cts.length i).length ∧ vs = nw k :: ou :: nw (gpu B.gm B.cts.length i).length :: plP (pl + gpo B.gm B.cts.length i) :: l ∧ ∃ z : Kx V G g0 s2, x.Le x.top NoW z ∧ z.top = a.top ∧ z.Dsc ou (((gpu B.gm B.cts.length i).map B.ctv).take k))
    (fun i vs s2 ⟨h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, a, xa, rfl, fun k c h => nomatch h⟩
  · rintro k vs s2 hk ⟨-, rfl, z', z1', z2', z3'⟩
    obtain ⟨z, z1, z2, z3⟩ : ∃ z : Kx V G g0 s2.dec, x.Le x.top NoW z ∧ z.top = a.top ∧ z.Dsc ou (((gpu B.gm B.cts.length i).map B.ctv).take k) := ⟨z'.dec, z1'.trans z'.le_dec (Nat.le_refl _), z2', z3'⟩
    clear z1' z2' z3' z'
    have hz := h.no z1
    have hj : (gpu B.gm B.cts.length i)[k] < B.cts.length := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hk)).1
    have hr := hz.pg i hi k hk
    have hat : ((gpu B.gm B.cts.length i).map B.ctv)[k]? = some (B.ctv (gpu B.gm B.cts.length i)[k]) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    have hll : ((gpu B.gm B.cts.length i).map B.ctv).length = (gpu B.gm B.cts.length i).length := List.length_map ..
    generalize (gpu B.gm B.cts.length i)[k] = j at hr hj hat
    have ect : B.ctv j = (⟨B.cts[j].nm, B.lps, B.cts[j].ty⟩, B.cts[j].nf) := by
      rw [← h.eC _ (List.getElem_mem hj)]
      show ((⟨(B.cts.getD j default).nm, (B.cts.getD j default).lps, (B.cts.getD j default).ty⟩ : ConstantVal), (B.cts.getD j default).nf) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    show wp (PM.ev (fun s => ld32 C s.mem (plP (pl + gpo B.gm B.cts.length i) + nw k <<< (2 : Nat))) _) _ _ _
    rw [pl_add (by omega)]
    refine wp_ev hr ?_
    clear hr
    -- the four words
    have a0 : (ou + nw k <<< (4 : Nat) : W).toNat = ou.toNat + 16 * k := kyA_nat (b := ou) (i := k) (by omega) (by omega)
    have ao : ∀ o : W, o.toNat < 16 → (ou + nw k <<< (4 : Nat) + o).toNat = ou.toNat + 16 * k + o.toNat := fun o o1 => by rw [BitVec.toNat_add, a0]; omega
    have a4 := ao 4 (by decide); have a8 := ao 8 (by decide); have a12 := ao 12 (by decide)
    rw [show (4 : W).toNat = 4 from rfl] at a4; rw [show (8 : W).toNat = 8 from rfl] at a8; rw [show (12 : W).toNat = 12 from rfl] at a12
    have hzh := z.th
    obtain ⟨w0, r1, r2, -⟩ := (hz.tab.ct j hj).nm
    have w0l : w0.toNat < 2 ^ 32 := by obtain ⟨j0, rfl, j1, -⟩ := r2; rw [nw_toNat (by omega)]; omega
    refine wp_ev r1 ?_
    obtain ⟨m1, k1, l1, f1, y1, u1, g1, -⟩ := z.st32 (Z := NoW) (k := x.top) (a := ou + nw k <<< (4 : Nat)) w0 (by omega) (by omega) (by omega) (by omega)
    refine wp_upd k1 ?_
    have x1 := z1.trans u1 (Nat.le_refl _)
    obtain ⟨tn, t1, t2⟩ := ((h.no x1).tab.ct j hj).ty
    refine wp_ev t1 ?_
    obtain ⟨m2, k2, l2, f2, y2, u2, g2, -⟩ := y1.st32 (Z := NoW) (k := x.top) (a := ou + nw k <<< (4 : Nat) + 4) tn (by omega) (by omega) (by omega) (by omega)
    refine wp_upd k2 ?_
    have x2 := x1.trans u2 (Nat.le_refl _)
    obtain ⟨n1, n2⟩ := ((h.no x2).tab.ct j hj).nf
    refine wp_ev n1 ?_
    obtain ⟨m3, k3, l3, f3, y3, u3, g3, -⟩ := y2.st32 (Z := NoW) (k := x.top) (a := ou + nw k <<< (4 : Nat) + 8) (nw B.cts[j].nf) (by omega) (by omega) (by omega) (by omega)
    refine wp_upd k3 ?_
    have x3 := x2.trans u3 (Nat.le_refl _)
    have q1 := (h.no x3).lps.nms
    refine wp_ev (dm _ _ (by decide)) ?_
    have q2 : (m3 292057776176).toNat < 2 ^ 32 := by
      obtain ⟨j0, e, j1⟩ := q1
      have j2 := (y3.Q.view.2 _ _ j1).1
      have j3 := nls_lt y3.Q
      show (m3 292057776176).toNat < _; rw [show m3 292057776176 = nw j0 from e, nw_toNat (by omega)]; omega
    obtain ⟨m4, k4, l4, f4, y4, u4, g4, -⟩ := y3.st32 (Z := NoW) (k := x.top) (a := ou + nw k <<< (4 : Nat) + 12) (m3 292057776176) (by omega) (by omega) (by omega) (by omega)
    refine wp_upd k4 (wp_pure ⟨hk, by rw [← e1]; rfl, y4, x3.trans u4 (Nat.le_refl _), by omega, ?_⟩)
    have u14 := (u1.trans u2 (Nat.le_refl _)).trans (u3.trans u4 (Nat.le_refl _)) (Nat.le_refl _)
    have tl : (((gpu B.gm B.cts.length i).map B.ctv).take k).length = k := by rw [List.length_take]; omega
    have old : y4.Dsc ou (((gpu B.gm B.cts.length i).map B.ctv).take k) := Kx.Dsc.keep u14 z3 (by omega) (by omega) (by omega) fun a h4 ha1 ha2 => by
      rw [tl] at ha2
      have ne : ∀ b : W, ou.toNat + 16 * k ≤ b.toNat → a ≠ b := fun b hb e => by subst e; omega
      exact (f4 a h4 (ne _ (by omega))).trans ((f3 a h4 (ne _ (by omega))).trans ((f2 a h4 (ne _ (by omega))).trans (f1 a h4 (ne _ (by omega)))))
    have ne : ∀ {a b : W} {m : Nat}, a.toNat = m → b.toNat ≠ m → a ≠ b := fun h h' e => h' (e ▸ h)
    rw [List.take_add_one, hat]
    intro i' c hc
    by_cases hi' : i' < k
    · exact old i' c (by rwa [List.getElem?_append_left (by omega)] at hc)
    rw [List.getElem?_append_right (by omega), tl] at hc
    have hi2 : i' = k := by
      have := (List.getElem?_eq_some_iff.1 hc).1
      simp only [Option.toList_some, List.length_singleton] at this; omega
    subst hi2
    rw [Nat.sub_self] at hc
    obtain rfl := Option.some.inj hc
    rw [ect]
    refine ⟨w0, tn, m3 292057776176, ?_, u14.nm r2, ?_, (u2.trans (u3.trans u4 (Nat.le_refl _)) (Nat.le_refl _)).den t2, ?_, by show B.cts[j].nf < _; omega, ?_, u4.nms q1⟩
    · rw [f4 _ (by omega) (ne a0 (by omega)), f3 _ (by omega) (ne a0 (by omega)), f2 _ (by omega) (ne a0 (by omega)), l1, lo32_of w0l]
    · rw [f4 _ (by omega) (ne a4 (by omega)), f3 _ (by omega) (ne a4 (by omega)), l2, lo32_of (y1.args_lt _ t2).2]
    · rw [f4 _ (by omega) (ne a8 (by omega)), l3, lo32_of (by rw [nw_toNat (by omega)]; omega)]
    · rw [l4, lo32_of q2]
  rintro vs s2 ⟨-, rfl, z, z1, z2, z3⟩
  rw [List.take_of_length_le (Nat.le_of_eq (List.length_map ..))] at z3
  exact hQ _ z z1 z2 z3
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.MsT.snoc
#print axioms ConPanqueque.Lift.Front.Kx.Le.msT
#print axioms ConPanqueque.Lift.Front.rowB7
#print axioms ConPanqueque.Lift.Front.Kx.Phs.mbDescs
