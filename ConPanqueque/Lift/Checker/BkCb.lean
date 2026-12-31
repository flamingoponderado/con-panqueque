import ConPanqueque.Lift.Checker.BkCa

/-!
# what `nest_ctors` stores

**`Kx.nfPut`**: one more recorded constructor.  **`Kx.OsA`**: the rows of the answers; **`Kx.outPut`**: one more row.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 : St σ}

/-- **A store to the arrays of the walk.** -/
theorem Kx.stp32 (x : Kx V G g0 s) {a : W} (v : W) (h4 : a.toNat % 4 = 0) (h1 : 293131517952 ≤ a.toNat) (h2 : a.toNat < 293332844544) : ∃ m', ConPanqueque.Lift.st32 C s.mem a v = some m' ∧
    ld32 C m' a = some (lo32 v) ∧ (∀ b : W, b.toNat % 4 = 0 → b ≠ a → ld32 C m' b = ld32 C s.mem b) ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k (fun q => q = align8 a) y) ∧ y.top = x.top := by
  have e := align8_toNat a
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s.mem) (a := a) v h4 (G.hA _ (by omega) (by omega) (by omega))
  have p := fun k => x.pln (s' := ⟨m', s.clock, s.ffi⟩) (Z := fun q => q = align8 a) (k := k) (.refl _) (fun q hq => e4 q hq) (fun q hq => by subst hq; unfold Pln Cel BvW; omega) fun q hq h => by subst hq; unfold Arn at h; omega
  obtain ⟨y, h3, h5, -⟩ := p x.top
  exact ⟨m', e1, e2, e3, y, fun k => { h3 with ar := fun q q1 _ => e4 q fun e => by subst e; unfold Arn at q1; omega }, h5⟩

/-- **A word store to the arena.** -/
theorem Kx.sta64 (x : Kx V G g0 s) {a : W} (v : W) (h8 : a.toNat % 8 = 0) (h1 : 283467841536 ≤ a.toNat) (h2 : a.toNat < 287762808832) : ConPanqueque.Lift.st64 C s.mem a v = some (upd1 s.mem a v) ∧
    ∃ y : Kx V G g0 (⟨upd1 s.mem a v, s.clock, s.ffi⟩ : St σ), x.Le a.toNat NoW y ∧ y.top = x.top := by
  refine ⟨st64_dom (G.hA a h8 (by omega) (by omega)), ?_⟩
  obtain ⟨y, h3, h5, -⟩ := x.pln (s' := ⟨upd1 s.mem a v, s.clock, s.ffi⟩) (Z := fun q => q = a) (k := a.toNat) (.refl _) (fun q hq => upd1_ne _ _ hq) (fun q hq => by subst hq; unfold Pln Cel BvW; omega) fun q hq _ => by subst hq; omega
  exact ⟨y, { h3 with ps := fun q q1 _ => h3.ps q q1 fun e => by subst e; unfold Pst at q1; omega, se := fun _ => h3.se fun e => by have hs : (292057776656 : W).toNat = 292057776656 := rfl; rw [e] at hs; omega }, h5⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **One more recorded constructor.** -/
theorem Kx.nfPut (x : Kx V G g0 s) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (hK : x.Wks H st l t) (hn : st.ctorNfs.size < 2 ^ 20) {k : NestCtorNf} {c u da dn im : W} (h1 : x.Nm c k.ctor) (h2 : x.Lz u k.lvls) (h3 : x.Ts da k.ds) (h3' : Avd H da.toNat k.ds.length)
    (h4 : k.ds.length < 2 ^ 32) (h5 : x.D im k.ty) {n : Nat} (hN : n = st.ctorNfs.size) :
    ∃ m1, ConPanqueque.Lift.st32 C s.mem (nfA n) c = some m1 ∧ ∃ m2, ConPanqueque.Lift.st32 C m1 (nfA n + 4) u = some m2 ∧ ∃ m3, ConPanqueque.Lift.st64 C m2 (nfA n + 8) da = some m3 ∧ ∃ m4, ConPanqueque.Lift.st32 C m3 (nfA n + 16) (nw k.ds.length) = some m4 ∧
      ∃ m5, ConPanqueque.Lift.st32 C m4 (nfA n + 20) im = some m5 ∧ ∃ m6, ConPanqueque.Lift.st32 C m5 (nfA n + 24) dn = some m6 ∧ ∃ m7, ConPanqueque.Lift.st32 C m6 (nfA n + 28) 0 = some m7 ∧ ∃ m8, ConPanqueque.Lift.st64 C m7 292057776400 (nw n + 1) = some m8 ∧
      ∃ y : Kx V G g0 (⟨m8, s.clock, s.ffi⟩ : St σ), x.Le x.top (WkZ t) y ∧ y.top = x.top ∧ y.Wks H { st with ctorNfs := st.ctorNfs.push k } l t := by
  subst hN
  obtain ⟨n, hN⟩ : ∃ n, n = st.ctorNfs.size := ⟨_, rfl⟩
  rw [← hN] at hn ⊢
  have e := nfA_nat (i := n) (by omega)
  have eo : ∀ o : W, o.toNat < 32 → (nfA n + o).toNat = 293198626816 + 32 * n + o.toNat := fun o ho => by rw [BitVec.toNat_add, e]; omega
  have o4 := eo 4 (by decide); have o8 := eo 8 (by decide); have o16 := eo 16 (by decide); have o20 := eo 20 (by decide); have o24 := eo 24 (by decide); have o28 := eo 28 (by decide)
  rw [show (4 : W).toNat = 4 from rfl] at o4; rw [show (8 : W).toNat = 8 from rfl] at o8; rw [show (16 : W).toNat = 16 from rfl] at o16; rw [show (20 : W).toNat = 20 from rfl] at o20
  rw [show (24 : W).toNat = 24 from rfl] at o24; rw [show (28 : W).toNat = 28 from rfl] at o28
  have ne : ∀ {a b : W}, a.toNat ≠ b.toNat → a ≠ b := fun h q => h (congrArg _ q)
  -- a store within the row
  have Zr : ∀ {a : W}, 293198626816 + 32 * n ≤ a.toNat → a.toNat < 293198626816 + 32 * n + 32 → ∀ q, q = align8 a → (293198626816 + 32 * n ≤ q.toNat ∧ q.toNat < 293198626816 + 32 * n + 32) := fun {a} a1 a2 q hq => by
    subst hq; have := align8_toNat a; omega
  obtain ⟨m1, p1, r1, f1, x1, l1, t1⟩ := x.stp32 (a := nfA n) c (by omega) (by omega) (by omega)
  obtain ⟨m2, p2, r2, f2, x2, l2, t2⟩ := x1.stp32 (a := nfA n + 4) u (by omega) (by omega) (by omega)
  obtain ⟨p3, x3, l3, t3, -⟩ := x2.st64 (Z := fun q => q = nfA n + 8) (k := x.top) (a := nfA n + 8) (v := da) (by omega) (by unfold Pln Cel BvW; omega) (by unfold Arn; omega) fun _ => rfl
  obtain ⟨m4, p4, r4, f4, x4, l4, t4⟩ := x3.stp32 (a := nfA n + 16) (nw k.ds.length) (by omega) (by omega) (by omega)
  obtain ⟨m5, p5, r5, f5, x5, l5, t5⟩ := x4.stp32 (a := nfA n + 20) im (by omega) (by omega) (by omega)
  obtain ⟨m6, p6, r6, f6, x6, l6, t6⟩ := x5.stp32 (a := nfA n + 24) dn (by omega) (by omega) (by omega)
  obtain ⟨m7, p7, r7, f7, x7, l7, t7⟩ := x6.stp32 (a := nfA n + 28) 0 (by omega) (by omega) (by omega)
  obtain ⟨p8, x8, l8, t8, -⟩ := x7.st64 (Z := fun q => q = 292057776400) (k := x.top) (a := 292057776400) (v := nw n + 1) (by decide) (by unfold Pln Cel BvW; decide) (by unfold Arn; decide) fun _ => rfl
  refine ⟨m1, p1, m2, p2, _, p3, m4, p4, m5, p5, m6, p6, m7, p7, _, p8, x8, ?_⟩
  obtain ⟨ZZ, hZZ⟩ : ∃ ZZ : W → Prop, ZZ = fun q => (293198626816 + 32 * n ≤ q.toNat ∧ q.toNat < 293198626816 + 32 * n + 32) ∨ q = 292057776400 := ⟨_, rfl⟩
  have inR : ∀ {a : W}, 293198626816 + 32 * n ≤ a.toNat → a.toNat < 293198626816 + 32 * n + 32 → ∀ q, q = align8 a → ZZ q := fun a1 a2 q hq => by rw [hZZ]; exact .inl (Zr a1 a2 q hq)
  have L : x.Le x.top ZZ x8 := by
    have a1 := (l1 x.top).mono (Nat.le_refl _) (inR (a := nfA n) (by omega) (by omega))
    have a2 := (l2 x.top).mono (Nat.le_refl _) (inR (a := nfA n + 4) (by omega) (by omega))
    have a3 := l3.mono (Nat.le_refl _) (Z' := ZZ) fun q hq => by rw [hZZ]; subst hq; exact .inl (by omega)
    have a4 := (l4 x.top).mono (Nat.le_refl _) (inR (a := nfA n + 16) (by omega) (by omega))
    have a5 := (l5 x.top).mono (Nat.le_refl _) (inR (a := nfA n + 20) (by omega) (by omega))
    have a6 := (l6 x.top).mono (Nat.le_refl _) (inR (a := nfA n + 24) (by omega) (by omega))
    have a7 := (l7 x.top).mono (Nat.le_refl _) (inR (a := nfA n + 28) (by omega) (by omega))
    have a8 := l8.mono (Nat.le_refl _) (Z' := ZZ) fun q hq => by rw [hZZ]; exact .inr hq
    have r := Nat.le_refl x.top
    exact ((((((a1.trans a2 r).trans a3 r).trans a4 r).trans a5 r).trans a6 r).trans a7 r).trans a8 r
  subst hZZ
  have hn8 : ∀ {q : W}, ((293198626816 + 32 * n ≤ q.toNat ∧ q.toNat < 293198626816 + 32 * n + 32) ∨ q = 292057776400) → (293198626816 + 32 * n ≤ q.toNat ∧ q.toNat < 293198626816 + 32 * n + 32) ∨ q.toNat = 292057776400 := fun h => h.imp id fun h => congrArg _ h
  have F3 : ∀ b : W, b.toNat % 4 = 0 → (b.toNat < 293198626816 + 32 * n + 8 ∨ 293198626816 + 32 * n + 16 ≤ b.toNat) → ld32 C (upd1 m2 (nfA n + 8) da) b = ld32 C m2 b := fun b b4 hb =>
    ld32_congr b4 (upd1_ne _ _ (ne (by have := align8_toNat b; omega)))
  have F8 : ∀ b : W, b.toNat % 4 = 0 → 293131517952 ≤ b.toNat → ld32 C (upd1 m7 292057776400 (nw n + 1)) b = ld32 C m7 b := fun b b4 hb =>
    ld32_congr b4 (upd1_ne _ _ (ne (by have := align8_toNat b; rw [show (292057776400 : W).toNat = 292057776400 from rfl]; omega)))
  have xt : ∀ {y : Nat}, y = x.top → y = x.top := id
  refine ⟨L.mono (Nat.le_refl _) fun q hq => ?_, by omega, ?_⟩
  · have := hn8 hq
    rcases hq with hq | rfl
    · unfold WkZ; omega
    · exact .inr (.inl (by decide))
  have M8 : (upd1 m7 292057776400 (nw n + 1)) 292057776400 = nw (st.ctorNfs.push k).size := by rw [upd1_self, show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm, Array.size_push, ← hN]
  refine hK.moveN L (fun q hq h => ?_) M8 (by rw [Array.size_push]; omega) (fun i hi => ?_) ?_
  · have := hn8 hq; omega
  · rw [Array.size_push] at hi
    by_cases q : i < n
    · rw [Array.getElem_push_lt (by omega)]
      have ei := nfA_nat (i := i) (by omega)
      refine (hK.nf i (by omega)).keep L (L.frd (Nat.le_refl _)) (fun o o1 o2 => ?_) (L.ps _ (by unfold Pst; rw [BitVec.toNat_add, ei, show (8 : W).toNat = 8 from rfl]; omega) fun z => ?_)
      · have eq : (nfA i + o).toNat = 293198626816 + 32 * i + o.toNat := by rw [BitVec.toNat_add, ei]; omega
        exact L.half (by omega) (by omega) fun q hq => by have := hn8 hq; omega
      · have := hn8 z
        rw [BitVec.toNat_add, ei, show (8 : W).toNat = 8 from rfl] at this; omega
    · obtain rfl : i = n := by omega
      rw [show (st.ctorNfs.push k)[i]'(by rw [Array.size_push]; exact hi) = k by simp [hN]]
      have w8 : (upd1 m7 292057776400 (nw i + 1)) (nfA i + 8) = da := by
        have g : ∀ {a : W}, a.toNat % 4 = 0 → 293198626816 + 32 * i + 16 ≤ a.toNat → nfA i + 8 ≠ align8 a := fun {a} a4 h => ne (by have := align8_toNat a; omega)
        have p0 : Pst (nfA i + 8) := by unfold Pst; omega
        have h8 : (upd1 m7 292057776400 (nw i + 1)) (nfA i + 8) = m7 (nfA i + 8) := upd1_ne _ _ (ne (by rw [o8, show (292057776400 : W).toNat = 292057776400 from rfl]; omega))
        have h7 : m7 (nfA i + 8) = m6 (nfA i + 8) := (l7 0).ps _ p0 (g (by omega) (by omega))
        have h6 : m6 (nfA i + 8) = m5 (nfA i + 8) := (l6 0).ps _ p0 (g (by omega) (by omega))
        have h5 : m5 (nfA i + 8) = m4 (nfA i + 8) := (l5 0).ps _ p0 (g (by omega) (by omega))
        have h4 : m4 (nfA i + 8) = (upd1 m2 (nfA i + 8) da) (nfA i + 8) := (l4 0).ps _ p0 (g (by omega) (by omega))
        rw [h8, h7, h6, h5, h4]
        exact upd1_self m2 (nfA i + 8) da
      have l32 : ∀ {w : W} {t : Expr}, x.D w t → lo32 w = w := fun h => lo32_small h.lt32
      refine ⟨c, u, nw k.ds.length, im, lo32 dn, ?_, L.nm h1, ?_, L.lz h2, by
        show Avd H (upd1 m7 292057776400 (nw i + 1) (nfA i + 8)).toNat _ ∧ x8.Ts (upd1 m7 292057776400 (nw i + 1) (nfA i + 8)) _
        rw [w8]; exact ⟨h3', L.ts h3 (Nat.le_refl _)⟩, ⟨?_, rfl, h4⟩, ?_, L.den h5, ?_⟩
      · rw [F8 _ (by omega) (by omega), f7 _ (by omega) (ne (by omega)), f6 _ (by omega) (ne (by omega)), f5 _ (by omega) (ne (by omega)), f4 _ (by omega) (ne (by omega)), F3 _ (by omega) (by omega), f2 _ (by omega) (ne (by omega)), r1, lo32_small h1.lt]
      · rw [F8 _ (by omega) (by omega), f7 _ (by omega) (ne (by omega)), f6 _ (by omega) (ne (by omega)), f5 _ (by omega) (ne (by omega)), f4 _ (by omega) (ne (by omega)), F3 _ (by omega) (by omega), r2, lo32_small (by obtain ⟨j, rfl, hj, -⟩ := h2; have := nls_lt x.Q; rw [nw_toNat (by omega)]; omega)]
      · rw [F8 _ (by omega) (by omega), f7 _ (by omega) (ne (by omega)), f6 _ (by omega) (ne (by omega)), f5 _ (by omega) (ne (by omega)), r4, lo32_small (by rw [nw_toNat h4]; exact h4)]
      · rw [F8 _ (by omega) (by omega), f7 _ (by omega) (ne (by omega)), f6 _ (by omega) (ne (by omega)), r5, l32 h5]
      · rw [F8 _ (by omega) (by omega), f7 _ (by omega) (ne (by omega)), r6]
  · obtain ⟨a, n', q1, q2, q3, q4, q5⟩ := hK.ph
    refine ⟨a, n', (L.ps _ (by unfold Pst; decide) fun z => ?_).trans q1, (L.ps _ (by unfold Pst; decide) fun z => ?_).trans q2, q3, L.ts q4 (Nat.le_refl _), q5⟩ <;>
    · have := hn8 z
      have e1 : (292057776432 : W).toNat = 292057776432 := rfl
      have e2 : (292057776440 : W).toNat = 292057776440 := rfl
      omega

/-! ### The rows of the answers -/

/-- The address of a row of 16 bytes. -/
def orA (p : W) (i : Nat) : W := p + nw i <<< (4 : Nat)

/-- **The answers `os` lie at `p`**: the kinds of the fields, the closed term, the number of fields; the arrays of the kinds from `lo` on. -/
def Kx.OsA (x : Kx V G g0 s) (p : W) (lo : Nat) (os : List (List NestFieldKind × Expr)) : Prop := ∀ i (h : i < os.length), ∃ kp c : W, s.mem (orA p i) = kp ∧ ld32 C s.mem (orA p i + 8) = some c ∧
  ld32 C s.mem (orA p i + 12) = some (nw os[i].1.length) ∧ x.D c os[i].2 ∧ x.KsA kp os[i].1 ∧ lo ≤ kp.toNat

/-- The rows stay where their words and the arrays do. -/
theorem Kx.OsA.keep {x : Kx V G g0 s} {y : Kx V G g0 s0} {p : W} {lo : Nat} {os : List (List NestFieldKind × Expr)} (h : x.OsA p lo os) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {H : Nat → Prop} (hF : x.Frd H s0) (hH : ∀ a, lo ≤ a → ¬ H a)
    (e : ∀ i, i < os.length → s0.mem (orA p i) = s.mem (orA p i) ∧ ld32 C s0.mem (orA p i + 8) = ld32 C s.mem (orA p i + 8) ∧ ld32 C s0.mem (orA p i + 12) = ld32 C s.mem (orA p i + 12)) : y.OsA p lo os := fun i hi => by
  obtain ⟨kp, c, a1, a2, a3, a4, a5, a6⟩ := h i hi
  obtain ⟨e1, e2, e3⟩ := e i hi
  exact ⟨kp, c, e1.trans a1, e2.trans a2, e3.trans a3, hl.den a4, hF.ksA hl a5 fun a q1 _ => hH a (by omega), a6⟩

theorem orA_nat {p : W} {i : Nat} (hi : i < 2 ^ 28) (hp : p.toNat < 2 ^ 39) : (orA p i).toNat = p.toNat + 16 * i := kyA_nat (b := p) (i := i) hi (by omega)

/-- **The rows stay** in a later state. -/
theorem Kx.OsA.le {x : Kx V G g0 s} {y : Kx V G g0 s0} {p : W} {lo : Nat} {os : List (List NestFieldKind × Expr)} (h : x.OsA p lo os) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) (h8 : p.toNat % 8 = 0) (h1 : 283467841536 ≤ p.toNat) (h2 : p.toNat + 16 * os.length ≤ x.top) : y.OsA p lo os := by
  have ht := x.th
  refine h.keep hl (H := fun _ => False) (hl.frd hk) (fun _ _ q => q) fun i hi => ?_
  have e := orA_nat (p := p) (i := i) (by omega) (by omega)
  have eo : ∀ o : W, o.toNat < 16 → (orA p i + o).toNat = p.toNat + 16 * i + o.toNat := fun o ho => by rw [BitVec.toNat_add, e]; omega
  have o8 := eo 8 (by decide); have o12 := eo 12 (by decide)
  rw [show (8 : W).toNat = 8 from rfl] at o8; rw [show (12 : W).toNat = 12 from rfl] at o12
  refine ⟨hl.ar _ (by unfold Arn; omega) (by omega), ld32_congr (by omega) (hl.ar _ ?_ ?_), ld32_congr (by omega) (hl.ar _ ?_ ?_)⟩
  · have := align8_toNat (orA p i + 8); unfold Arn; omega
  · have := align8_toNat (orA p i + 8); omega
  · have := align8_toNat (orA p i + 12); unfold Arn; omega
  · have := align8_toNat (orA p i + 12); omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **One more row.** -/
theorem Kx.outPut (x : Kx V G g0 s) {p : W} {n lo : Nat} {os : List (List NestFieldKind × Expr)} (h : x.OsA p lo os) (h8 : p.toNat % 8 = 0) (h1 : 283467841536 ≤ p.toNat) (h2 : p.toNat + 16 * n ≤ lo) (h3 : lo ≤ x.top) {i : Nat} (hi : i = os.length) (hn : i < n)
    {kp c : W} {ks : List NestFieldKind} {cl : Expr} (hk : x.KsA kp ks) (hkl : lo ≤ kp.toNat) (hc : x.D c cl) (hl : ks.length < 2 ^ 32) :
    ∃ m1, ConPanqueque.Lift.st64 C s.mem (p + nw i <<< (4 : Nat)) kp = some m1 ∧ ∃ m2, ConPanqueque.Lift.st32 C m1 (p + nw i <<< (4 : Nat) + 8) c = some m2 ∧ ∃ m3, ConPanqueque.Lift.st32 C m2 (p + nw i <<< (4 : Nat) + 12) (nw ks.length) = some m3 ∧
      ∃ y : Kx V G g0 (⟨m3, s.clock, s.ffi⟩ : St σ), x.Le p.toNat NoW y ∧ y.top = x.top ∧ x.Frd (fun a => p.toNat ≤ a ∧ a < p.toNat + 16 * n) (⟨m3, s.clock, s.ffi⟩ : St σ) ∧ y.OsA p lo (os ++ [(ks, cl)]) := by
  have ht := x.th
  have ne : ∀ {a b : W}, a.toNat ≠ b.toNat → a ≠ b := fun h q => h (congrArg _ q)
  have e := orA_nat (p := p) (i := i) (by omega) (by omega)
  have eo : ∀ o : W, o.toNat < 16 → (orA p i + o).toNat = p.toNat + 16 * i + o.toNat := fun o ho => by rw [BitVec.toNat_add, e]; omega
  have o8 := eo 8 (by decide); have o12 := eo 12 (by decide)
  rw [show (8 : W).toNat = 8 from rfl] at o8; rw [show (12 : W).toNat = 12 from rfl] at o12
  obtain ⟨p1, x1, l1, t1⟩ := x.sta64 (a := orA p i) kp (by omega) (by omega) (by omega)
  obtain ⟨m2, p2, r2, f2, x2, l2, t2, -⟩ := x1.st32 (Z := NoW) (k := orA p i |>.toNat) (a := orA p i + 8) c (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m3, p3, r3, f3, x3, l3, t3, -⟩ := x2.st32 (Z := NoW) (k := orA p i |>.toNat) (a := orA p i + 12) (nw ks.length) (by omega) (by omega) (by omega) (by omega)
  have F1 : ∀ b : W, b.toNat % 4 = 0 → (b.toNat < p.toNat + 16 * i ∨ p.toNat + 16 * i + 8 ≤ b.toNat) → ld32 C (upd1 s.mem (orA p i) kp) b = ld32 C s.mem b := fun b b4 hb => ld32_congr b4 (upd1_ne _ _ (ne (by have := align8_toNat b; omega)))
  have F : ∀ b : W, b.toNat % 4 = 0 → (b.toNat < p.toNat + 16 * i ∨ p.toNat + 16 * i + 16 ≤ b.toNat) → ld32 C m3 b = ld32 C s.mem b := fun b b4 hb => (f3 b b4 (ne (by omega))).trans ((f2 b b4 (ne (by omega))).trans (F1 b b4 (by omega)))
  have L : x.Le (orA p i).toNat NoW x3 := (l1.trans l2 (Nat.le_refl _)).trans l3 (Nat.le_refl _)
  -- the word of the row itself: the later stores lie in the next word
  have W3 : ∀ j, j ≤ i → m3 (orA p j) = (upd1 s.mem (orA p i) kp) (orA p j) := fun j hj => by
    have ej := orA_nat (p := p) (i := j) (by omega) (by omega)
    obtain ⟨m2', q2, -, -, y2, k2, -, -⟩ := x1.st32 (Z := NoW) (k := p.toNat + 16 * i + 8) (a := orA p i + 8) c (by omega) (by omega) (by omega) (by omega)
    obtain rfl : m2' = m2 := Option.some.inj (q2.symm.trans p2)
    obtain ⟨m3', q3, -, -, y3, k3, -, -⟩ := x2.st32 (Z := NoW) (k := p.toNat + 16 * i + 8) (a := orA p i + 12) (nw ks.length) (by omega) (by omega) (by omega) (by omega)
    obtain rfl : m3' = m3 := Option.some.inj (q3.symm.trans p3)
    exact (k3.ar (orA p j) (by unfold Arn; omega) (by omega)).trans (k2.ar (orA p j) (by unfold Arn; omega) (by omega))
  have hF : x.Frd (fun a => p.toNat ≤ a ∧ a < p.toNat + 16 * n) (⟨m3, s.clock, s.ffi⟩ : St σ) := fun a a4 _ _ a3 => F a a4 (by omega)
  refine ⟨_, p1, m2, p2, m3, p3, x3, L.mono (by omega) fun _ q => q, by omega, hF, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  have ej := orA_nat (p := p) (i := j) (by omega) (by omega)
  have eo' : ∀ o : W, o.toNat < 16 → (orA p j + o).toNat = p.toNat + 16 * j + o.toNat := fun o ho => by rw [BitVec.toNat_add, ej]; omega
  have j8 := eo' 8 (by decide); have j12 := eo' 12 (by decide)
  rw [show (8 : W).toNat = 8 from rfl] at j8; rw [show (12 : W).toNat = 12 from rfl] at j12
  by_cases q : j < os.length
  · rw [List.getElem_append_left q]
    obtain ⟨kp', c', a1, a2, a3, a4, a5, a6⟩ := h j q
    exact ⟨kp', c', (W3 j (by omega)).trans ((upd1_ne _ _ (ne (by omega))).trans a1), (F _ (by omega) (by omega)).trans a2, (F _ (by omega) (by omega)).trans a3, L.den a4, hF.ksA L a5 fun a b1 _ b3 => by omega, a6⟩
  · obtain rfl : j = os.length := by omega
    subst hi
    rw [List.getElem_concat_length rfl]
    refine ⟨kp, c, (W3 _ (Nat.le_refl _)).trans (upd1_self s.mem _ kp), ?_, ?_, L.den hc, hF.ksA L hk fun a b1 _ b3 => by omega, hkl⟩
    · rw [f3 _ (by omega) (ne (by omega)), r2, lo32_small hc.lt32]
    · rw [r3, lo32_small (by rw [nw_toNat hl]; exact hl)]
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.nfPut
#print axioms ConPanqueque.Lift.Front.Kx.outPut
#print axioms ConPanqueque.Lift.Front.Kx.OsA.le
