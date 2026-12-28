import ConPanqueque.Lift.Trial.BigAdd

/-!
# Trial: numbers

A number is a word: itself below 2^32, else 2^32 and the id of a stored one (`NRep`).  An operation answers with a number, in the store as it was or
with one number more (`NPost`).  `bg_mk`, `bg_from_u64`, `bg_ld`, `bg_cmp`, `bg_add`, `bg_sub`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The scratch slots are memory. -/
def DomS (C : Ctx) : Prop := ∀ a : W, a.toNat % 8 = 0 → 138781130752 ≤ a.toNat → a.toNat < 139854905344 → C.dom a = true

/-- The working words of the arithmetic. -/
def SOwn (q : W) : Prop := (68719478048 ≤ q.toNat ∧ q.toNat < 68719478136) ∨ (138781130752 ≤ q.toNat ∧ q.toNat < 139854905344)

theorem SOwn.out {q : W} (h : SOwn q) : ¬ BigOwn q := fun c => by have := bigOwn_range c; unfold SOwn at h; omega

theorem slotS (hD : DomS C) {d : W} {k : Nat} (hk : k < 8) (e : d.toNat = 138781130752 + 134221824 * k) : Slot C d 33555456 :=
  ⟨by omega, by omega, fun a a1 a2 => hD _ (by have := align8_toNat a; omega) (by have := align8_toNat a; omega) (by have := align8_toNat a; omega)⟩

theorem BigC.frame {m m' : W → W} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} (hC : Region.Dom C) (h : BigC C m N off L keep)
    (e : ∀ q, BigOwn q → m' q = m q) : BigC C m' N off L keep := by
  refine ⟨h.rep.frame hC e, fun i i1 i2 k x hx => ?_, h.sz, h.dis⟩
  obtain ⟨y1, y2⟩ := h.el i i1 i2 k x hx
  have := (List.getElem?_eq_some_iff.mp hx).1
  have := h.rep.bnd i1 i2; have := h.rep.pool
  have eb := BLA_toNat (o := off i + k) (by omega)
  have := align8_toNat (BLA (off i + k))
  exact ⟨(ld32_congr (by omega) (e _ (.inl (.inr (.inr (.inr (by omega))))))).trans y1, y2⟩

/-- The word of a number. -/
def NRep (N : Nat) (L : Nat → List Nat) (x : W) (n : Nat) : Prop :=
  (n < 2 ^ 32 ∧ x = nw n) ∨ ∃ i, 1 ≤ i ∧ i < N ∧ x = 4294967296 ||| nw i ∧ val (L i) = n

/-- The store as it was, or with the number `n` at its end. -/
def Grew (N : Nat) (off : Nat → Nat) (L : Nat → List Nat) (n N' : Nat) (off' : Nat → Nat) (L' : Nat → List Nat) : Prop :=
  (N' = N ∧ off' = off ∧ L' = L) ∨ (N' = N + 1 ∧ (∀ i, i ≤ N → off' i = off i) ∧ (∀ i, i ≠ N → L' i = L i) ∧ val (L' N) = n ∧ 2 ^ 32 ≤ n ∧
    ∀ i, 1 ≤ i → i < N → val (L i) ≠ n)

/-- The answer of an operation: the number `n`. -/
def NPost (C : Ctx) (N : Nat) (off : Nat → Nat) (L : Nat → List Nat) (keep n : Nat) (s : St σ) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ (∀ q, ¬ InOwn q → ¬ SOwn q → s'.mem q = s.mem q) ∧
    ∃ N' off' L', Grew N off L n N' off' L' ∧ BigC C s'.mem N' off' L' keep ∧ NRep N' L' w n

theorem big_nat {i : Nat} (h : i < 2 ^ 32) : ((4294967296 : W) ||| nw i).toNat = 2 ^ 32 + i := by
  have e : (4294967296 : W) = nw 1 <<< (32 : Nat) := by decide
  rw [e]
  exact (pair_toNat (f := nw 1) (n := nw i) (by decide) (by rw [nwT h]; exact h)).trans (by rw [nwT h, nwT (by decide)])

theorem big_low {i : Nat} (h : i < 2 ^ 32) : ((4294967296 : W) ||| nw i) &&& 4294967295 = nw i := by
  have e : (4294967296 : W) = nw 1 <<< (32 : Nat) := by decide
  rw [e]
  exact ConPanqueque.Lift.Memo.pair_lo (f := nw 1) (n := nw i) (by decide) (by rw [nwT h]; exact h)

section
variable {m : W → W} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat}

theorem BigC.lim (h : BigC C m N off L keep) {i : Nat} (h1 : 1 ≤ i) (h2 : i < N) : Lim (L i) := fun x hx => by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
  exact (h.el i h1 h2 k x hk).2

theorem BigC.val_ge (h : BigC C m N off L keep) {i : Nat} (h1 : 1 ≤ i) (h2 : i < N) : 2 ^ 32 ≤ val (L i) := by
  obtain ⟨a, b, c⟩ := h.sz i h1 h2
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Top.ge c (by omega))

theorem BigC.val_inj (h : BigC C m N off L keep) {i j : Nat} (h1 : 1 ≤ i) (h2 : i < N) (h3 : 1 ≤ j) (h4 : j < N) (e : val (L i) = val (L j)) : i = j :=
  h.dis i j h1 h2 h3 h4 (canon_inj (h.lim h1 h2) (h.lim h3 h4) (h.sz i h1 h2).2.2 (h.sz j h3 h4).2.2 e)

theorem NRep.lt (h : BigC C m N off L keep) {x : W} {n : Nat} (hx : NRep N L x n) : (x < 4294967296 ↔ n < 2 ^ 32) ∧ (n < 2 ^ 32 → x = nw n) := by
  have e : (4294967296 : W).toNat = 2 ^ 32 := rfl
  rcases hx with ⟨h1, rfl⟩ | ⟨i, i1, i2, rfl, h3⟩
  · exact ⟨by rw [BitVec.lt_def, nwT h1, e], fun _ => rfl⟩
  · have := h.val_ge i1 i2
    have hN := h.rep.n1
    have q := big_nat (i := i) (by omega)
    exact ⟨by rw [BitVec.lt_def, q, e]; omega, fun _ => by omega⟩

/-- Equal numbers are equal words. -/
theorem NRep.eq (h : BigC C m N off L keep) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) : x = y ↔ a = b := by
  have hN := h.rep.n1
  constructor
  · rintro rfl
    rcases hx with ⟨h1, h2⟩ | ⟨i, i1, i2, h2, h3⟩ <;> rcases hy with ⟨g1, g2⟩ | ⟨j, j1, j2, g2, g3⟩
    · exact nw_inj h1 g1 (h2.symm.trans g2)
    · have := congrArg BitVec.toNat (h2.symm.trans g2); rw [nwT h1, big_nat (by omega)] at this; omega
    · have := congrArg BitVec.toNat (h2.symm.trans g2); rw [nwT g1, big_nat (by omega)] at this; omega
    · have := congrArg BitVec.toNat (h2.symm.trans g2); rw [big_nat (by omega), big_nat (by omega)] at this
      obtain rfl : i = j := by omega
      exact h3.symm.trans g3
  · rintro rfl
    rcases hx with ⟨h1, h2⟩ | ⟨i, i1, i2, h2, h3⟩ <;> rcases hy with ⟨g1, g2⟩ | ⟨j, j1, j2, g2, g3⟩
    · rw [h2, g2]
    · have := h.val_ge j1 j2; omega
    · have := h.val_ge i1 i2; omega
    · rw [h2, g2, h.val_inj i1 i2 j1 j2 (h3.trans g3.symm)]
end

theorem or_lt32 {a b : W} : a ||| b < 4294967296 ↔ a < 4294967296 ∧ b < 4294967296 := by
  have e : (4294967296 : W).toNat = 2 ^ 32 := rfl
  rw [BitVec.lt_def, BitVec.lt_def, BitVec.lt_def, e, BitVec.toNat_or]
  refine ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩, fun h => Nat.or_lt_two_pow h.1 h.2⟩

section
variable {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat}

/-- **`bg_mk`**: the number whose limbs are at `p`. -/
theorem bg_mk_wp (hC : Region.Dom C) (hB : DomB C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (h : BigC C s.mem N off L keep) (hf : DropOk s.ffi relName)
    {p : W} {l : List Nat} (hp : Src C s.mem p l) {n : Nat} (hn : n ≤ l.length) (hap : 138781130752 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 139854905344) :
    wp (Nm.l_bg_mk C p (nw n)) (NPost C N off L keep (val (l.take n)) s) X s := by
  show wp (Nm.s_bg_mk C _ _).1 _ _ _
  dsimp only [Nm.s_bg_mk]
  refine wp_retS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ j, j ≤ n ∧ vs = [p, nw j] ∧ Top (l.take j) ∧ val (l.take j) = val (l.take n)) ?_ ?_)
  · exact wp_strip hp hn (by omega) (fun w => [p, w]) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun n' c' h1 h2 h3 => ⟨rfl, rfl, n', h1, rfl, h2, h3⟩
  rintro vs ⟨m1, c1, f1⟩ ⟨e1, e2, j, hj, rfl, ht, hv⟩
  obtain rfl : m1 = s.mem := e1
  obtain rfl : f1 = s.ffi := e2
  have hlj : (l.take j).length = j := by rw [List.length_take]; omega
  have old : ∀ {n x}, NRep N L x n → NPost C N off L keep n s x ⟨s.mem, c1, s.ffi⟩ := fun hx => ⟨.refl _, fun _ _ _ => rfl, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h, hx⟩
  rw [← hv]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ite (fun q => wp_pure ?_) fun q0 => wp_ite (fun q => ?_) fun q1 => ?_
  · obtain rfl : j = 0 := nw_inj (by omega) (by decide) q
    exact old (.inl ⟨by simp [val], by simp only [List.take_zero, val]; exact q.symm⟩)
  · obtain rfl : j = 1 := nw_inj (by omega) (by decide) q
    obtain ⟨x, hx⟩ := get_of (l := l) (j := 0) (by omega)
    have hr := hp.rd hx
    rw [off4_zero, show p + 0 = p from BitVec.add_zero p] at hr
    refine wp_ev (a := nw x) (by exact hr) (wp_pure ?_)
    have hv1 := val_take_succ hx
    rw [List.take_zero] at hv1
    have hv1 : val (l.take 1) = x := by simpa [val] using hv1
    rw [hv1]
    exact old (.inl ⟨hp.lim.get hx, rfl⟩)
  · have h2 : 2 ≤ j := by
      have : j ≠ 0 := fun e => q0 (by rw [e]; rfl)
      have : j ≠ 1 := fun e => q1 (by rw [e]; rfl)
      omega
    have hs := hp.take j
    have hb := bg_intern_wp (s := St.dec ⟨s.mem, c1, s.ffi⟩) hC hB hX h hf hs.at_ (by omega) (by omega) hs.lim ht (by omega)
    rw [hlj] at hb
    refine wp_call (hb.imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s2 ⟨g1, g2, g3⟩
    refine wp_pure ⟨g1, fun q q1 _ => g2 q q1, ?_⟩
    rcases g3 with ⟨i, i1, i2, i3, rfl, g4⟩ | ⟨g3, rfl, g5, g6⟩
    · exact ⟨N, off, L, .inl ⟨rfl, rfl, rfl⟩, g4, .inr ⟨i, i1, i2, rfl, by rw [i3]⟩⟩
    · have eN : (if N = N then l.take j else L N) = l.take j := ite_eq_left rfl
      have n0 := h.rep.n0
      refine ⟨_, _, _, .inr ⟨rfl, fun i hi => ite_eq_right (by omega), fun i hi => ite_eq_right hi, congrArg val eN, ?_, fun i i1 i2 e => ?_⟩, g6,
        .inr ⟨N, n0, by omega, rfl, congrArg val eN⟩⟩
      · have := g6.val_ge n0 (Nat.lt_succ_self N)
        exact Nat.le_trans this (Nat.le_of_eq (congrArg val eN))
      · exact g3 i i1 i2 (canon_inj (h.lim i1 i2) hs.lim (h.sz i i1 i2).2.2 ht e)

theorem NPost.at {n : Nat} {s s1 s' : St σ} {w : W} (h : NPost C N off L keep n s1 w s') (e : SameF s.ffi s1.ffi) (hm : ∀ q, ¬ InOwn q → ¬ SOwn q → s1.mem q = s.mem q) :
    NPost C N off L keep n s w s' := ⟨e.trans h.1, fun q q1 q2 => (h.2.1 q q1 q2).trans (hm q q1 q2), h.2.2⟩

/-- **`bg_from_u64`** -/
theorem bg_from_u64_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (h : BigC C s.mem N off L keep) (hf : DropOk s.ffi relName)
    (v : W) : wp (Nm.l_bg_from_u64 C v) (NPost C N off L keep v.toNat s) X s := by
  show wp (Nm.s_bg_from_u64 C _).1 _ _ _
  dsimp only [Nm.s_bg_from_u64]
  have hv := v.isLt
  refine wp_ite (fun q => wp_pure ⟨.refl _, fun _ _ _ => rfl, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h, .inl ⟨?_, ?_⟩⟩) fun _ => ?_
  · exact q
  · exact BitVec.eq_of_toNat_eq (by rw [nw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  have hS : Slot C 139049574400 33555456 := slotS hD (k := 2) (by decide) (by decide)
  obtain ⟨m1, g1, a1⟩ := (Arr.start (m := s.mem) hS).push hS (by decide) v
  obtain ⟨m2, g2, a2⟩ := a1.push hS (by simp) (v >>> (32 : Nat))
  refine wp_upd (m := m1) (by exact g1) (wp_upd (m := m2) (by exact g2) (wp_retS ?_))
  have e : (139049574400 : W).toNat = 139049574400 := rfl
  have o : ∀ q, ¬ SOwn q → m2 q = s.mem q := fun q hq => a2.same q (by unfold SOwn at hq; omega)
  have hb := bg_mk_wp (X := X) (s := St.dec ⟨m2, s.clock, s.ffi⟩) hC hB hX (h.frame hC fun q hq => o q fun c => c.out hq) hf a2.src (n := 2) (by simp) (by rw [e]; simp)
  refine wp_call (hb.imp (fun w s' hw => wp_pure ?_) fun _ _ _ x => wp_throw x)
  have ev : val (List.take 2 (([] ++ [v.toNat % 2 ^ 32]) ++ [(v >>> (32 : Nat)).toNat % 2 ^ 32])) = v.toNat := by
    rw [shr32]; simp only [List.nil_append, List.cons_append, List.take_succ_cons, List.take_nil, val]; omega
  rw [ev] at hw
  exact hw.at (.refl _) fun q _ q2 => o q q2

/-! ### Operands -/

/-- Where the limbs of an operand can be. -/
def Place (p : W) (n : Nat) : Prop := (317827579904 ≤ p.toNat ∧ p.toNat + 4 * n ≤ 335007449088) ∨ (68719478080 ≤ p.toNat ∧ p.toNat + 4 * n ≤ 68719478096 )

theorem Place.apt {p : W} {n : Nat} (h : Place p n) {d : W} {k : Nat} (hk : k < 8) (e : d.toNat = 138781130752 + 134221824 * k) : Apt p n d 33555456 := by
  unfold Place at h; unfold Apt; omega

/-- Operand `k` is the number `n`. -/
def Opd (C : Ctx) (m : W → W) (k : Nat) (n : Nat) : Prop :=
  ∃ p l, m (68719478048 + nw (16 * k)) = p ∧ m (68719478056 + nw (16 * k)) = nw l.length ∧ Src C m p l ∧ Top l ∧ val l = n ∧ l.length ≤ 2 ^ 25 ∧
    ((317827579904 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 335007449088) ∨ (p.toNat = 68719478080 + 8 * k ∧ l.length ≤ 1))

theorem opA {k : Nat} (h : k < 2) : ((68719478048 : W) + nw (16 * k)).toNat = 68719478048 + 16 * k ∧ ((68719478056 : W) + nw (16 * k)).toNat = 68719478056 + 16 * k ∧
    ((68719478080 : W) + nw (8 * k)).toNat = 68719478080 + 8 * k := by
  have a := addK 68719478048 (16 * k) (by have : (68719478048 : W).toNat = 68719478048 := rfl; omega)
  have b := addK 68719478056 (16 * k) (by have : (68719478056 : W).toNat = 68719478056 := rfl; omega)
  have c := addK 68719478080 (8 * k) (by have : (68719478080 : W).toNat = 68719478080 := rfl; omega)
  exact ⟨a, b, c⟩

theorem shl4 (k : Nat) : nw k <<< (4 : Nat) = nw (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
theorem shl3 (k : Nat) : nw k <<< (3 : Nat) = nw (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem one_src {m : W → W} {p : W} {x : Nat} (ha : p.toNat % 4 = 0) (hf : p.toNat + 4 < 2 ^ 64) (hx : x < 2 ^ 32) (hr : ld32 C m p = some (nw x)) :
    Src C m p [x] := by
  refine ⟨⟨ha, by simpa using hf, fun j y hy => ?_⟩, .one hx⟩
  have hj : j = 0 := by
    have := (List.getElem?_eq_some_iff.mp hy).1; simp only [List.map_cons, List.map_nil, List.length_singleton] at this; omega
  subst hj
  obtain rfl : nw x = y := by simpa using hy
  rw [slot4_zero]; exact hr

/-- **`bg_ld`**: operand `k` is loaded. -/
theorem bg_ld_wp (hC : Region.Dom C) (hB : DomB C) {s : St σ} (h : BigC C s.mem N off L keep) {k : Nat} (hk : k < 2) {x : W} {n : Nat} (hx : NRep N L x n) :
    wp (Nm.l_bg_ld C x (nw k)) (fun _ s' => s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 + 16 * k ≤ q.toNat ∧ q.toNat < 68719478064 + 16 * k) → q.toNat ≠ 68719478080 + 8 * k →
      s'.mem q = s.mem q) ∧ Opd C s'.mem k n) X s := by
  show wp (Nm.s_bg_ld C _ _).1 _ _ _
  dsimp only [Nm.s_bg_ld]
  obtain ⟨a1, a2, a3⟩ := opA hk
  have g : ∀ q : W, q.toNat % 8 = 0 → 68719478048 ≤ q.toNat → q.toNat < 68719478096 → C.dom q = true := fun q q1 q2 q3 => hC.glob q q1 (by omega) (by omega)
  have e8 : (68719478048 : W) + nw (16 * k) + 8 = 68719478056 + nw (16 * k) := by
    rw [BitVec.add_assoc, BitVec.add_comm (nw (16 * k)), ← BitVec.add_assoc]; rfl
  rw [shl4, shl3, e8]
  have hlt := (hx.lt h).1
  have hN := h.rep.n1
  refine wp_ite (fun q => ?_) fun q => ?_
  · rcases hx with ⟨h1, rfl⟩ | ⟨i, i1, i2, rfl, h3⟩
    · exact absurd (hlt.mpr h1) (by rw [BitVec.not_lt]; exact q)
    rw [big_low (by omega)]
    have rB := rowB_toNat (i := i) (by omega)
    have rB8 := rowB_8 (i := i) (by omega)
    have rBs : 138512695296 + nw i <<< (4 : Nat) = rowB i := by rw [shl4]; rfl
    rw [rBs]
    have hr := h.rep
    have bn := hr.bnd i1 i2; have pl := hr.pool
    obtain ⟨z1, z2, z3⟩ := h.sz i i1 i2
    have eb := BLA_toNat (o := off i) (by omega)
    refine wp_ev (a := nw (off i)) (by
      show ld64 C s.mem _ = _
      rw [ld64, ite_eq_left (hB.rows _ (by omega) (by omega) (by omega)), hr.r0 i i1 i2]; rfl) ?_
    refine wp_st64 (g _ (by omega) (by omega) (by omega)) ?_
    refine wp_ev (a := nw (L i).length) (by
      show ld32 C (upd1 _ _ _) _ = _
      rw [ld32_lo C _ _ (by omega), ite_eq_left (hB.rows _ (by omega) (by omega) (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), hr.r1 i i1 i2]
      refine congrArg some (BitVec.eq_of_toNat_eq ?_)
      rw [lo32, bw_toNat (show (bhash (L i)).toNat < 2 ^ 32 from lhash_lt false _) (by omega), BitVec.toNat_ofNat, nw_toNat (by omega)]; omega) ?_
    refine wp_st64 (g _ (by omega) (by omega) (by omega)) (wp_pure ⟨rfl, fun q q1 q2 => ?_, BLA (off i), L i, ?_, ?_, ?_, z3, h3, z2, .inl (by omega)⟩)
    · exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans (upd1_ne _ _ (ne_of_toNat (by omega)))
    · exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans (upd1_self _ _ _)
    · exact upd1_self _ _ _
    · refine Src.congr (m := s.mem) ⟨⟨by omega, by rw [List.length_map]; omega, fun j y hy => ?_⟩, h.lim i1 i2⟩ fun a b1 b2 b3 => ld32_congr b1 ?_
      · rw [List.getElem?_map] at hy
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
        have := (List.getElem?_eq_some_iff.mp hz).1
        rw [slot4_BLA (by omega)]; exact (h.el i i1 i2 j z hz).1
      · have := align8_toNat a
        exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans (upd1_ne _ _ (ne_of_toNat (by omega)))
  · have hn : n < 2 ^ 32 := hlt.mp (BitVec.not_le.mp q)
    obtain rfl : x = nw n := (hx.lt h).2 hn
    have al3 : align8 (68719478080 + nw (8 * k)) = 68719478080 + nw (8 * k) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
    obtain ⟨m1, u1, u2, u3, u4⟩ := st32_frame (C := C) (m := s.mem) (a := 68719478080 + nw (8 * k)) (nw n) (by omega) (by rw [al3]; exact g _ (by omega) (by omega) (by omega))
    rw [al3] at u4
    refine wp_upd (m := m1) (by exact u1) (wp_st64 (g _ (by omega) (by omega) (by omega)) ?_)
    have key : ∀ (c : W) (l : List Nat), c = nw l.length → l.length ≤ 1 → Top l → val l = n → (∀ (j : Nat) y, l[j]? = some y → j = 0 ∧ y = n) →
        ∀ s' : St σ, s'.ffi = s.ffi → s'.mem = upd1 (upd1 m1 (68719478048 + nw (16 * k)) (68719478080 + nw (8 * k))) (68719478056 + nw (16 * k)) c →
        s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 + 16 * k ≤ q.toNat ∧ q.toNat < 68719478064 + 16 * k) → q.toNat ≠ 68719478080 + 8 * k → s'.mem q = s.mem q) ∧
          Opd C s'.mem k n := by
      rintro c l rfl hl ht hv he s' f1 f2
      refine ⟨f1, fun q q1 q2 => ?_, 68719478080 + nw (8 * k), l, ?_, ?_, ⟨⟨by omega, by rw [List.length_map]; omega, fun j y hy => ?_⟩, fun y hy => ?_⟩, ht, hv, by omega, .inr ⟨a3, hl⟩⟩
      · rw [f2]; exact ((upd1_ne _ _ (ne_of_toNat (by omega))).trans (upd1_ne _ _ (ne_of_toNat (by omega)))).trans (u4 q (ne_of_toNat (by omega)))
      · rw [f2]; exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans (upd1_self _ _ _)
      · rw [f2]; exact upd1_self _ _ _
      · rw [List.getElem?_map] at hy
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
        obtain ⟨rfl, rfl⟩ := he j z hz
        rw [slot4_zero, f2, ld32_congr (m := m1) (by omega) (by rw [al3]; exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans (upd1_ne _ _ (ne_of_toNat (by omega)))), u2, lo32_small (by rw [nwT hn]; exact hn)]
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
        obtain ⟨-, rfl⟩ := he j y hj
        exact hn
    refine wp_retS (wp_seqI (fun _ s' => s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 + 16 * k ≤ q.toNat ∧ q.toNat < 68719478064 + 16 * k) → q.toNat ≠ 68719478080 + 8 * k →
      s'.mem q = s.mem q) ∧ Opd C s'.mem k n) (wp_ite (fun z => ?_) fun z => ?_) fun _ _ q => wp_pure q)
    · obtain rfl : n = 0 := nw_inj hn (by decide) z
      exact wp_st64 (g _ (by omega) (by omega) (by omega)) (wp_pure (key 0 [] rfl (by decide) (by simp [Top]) rfl (fun _ _ q => nomatch q) _ rfl rfl))
    · have n0 : n ≠ 0 := fun e => z (by rw [e]; rfl)
      exact wp_st64 (g _ (by omega) (by omega) (by omega)) (wp_pure (key 1 [n] rfl (Nat.le_refl 1) (by simp [Top, n0]) (val_one n) (fun j y q => by
        have hj : j = 0 := by
          have := (List.getElem?_eq_some_iff.mp q).1; simp only [List.length_singleton] at this; omega
        subst hj
        exact ⟨rfl, by simpa using q.symm⟩) _ rfl rfl))

/-- Both operands, as the operations read them. -/
structure Two (C : Ctx) (s s' : St σ) (a b : Nat) (pa pb : W) (la lb : List Nat) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478096) → s'.mem q = s.mem q
  ra : ld64 C s'.mem 68719478048 = some pa
  na : ld64 C s'.mem 68719478056 = some (nw la.length)
  rb : ld64 C s'.mem 68719478064 = some pb
  nb : ld64 C s'.mem 68719478072 = some (nw lb.length)
  sa : Src C s'.mem pa la
  sb : Src C s'.mem pb lb
  ta : Top la
  tb : Top lb
  va : val la = a
  vb : val lb = b
  ka : la.length ≤ 2 ^ 25
  kb : lb.length ≤ 2 ^ 25
  pla : Place pa la.length
  plb : Place pb lb.length

/-- **Both operands are loaded.** -/
theorem wp_ld2 (hC : Region.Dom C) (hB : DomB C) {s : St σ} (h : BigC C s.mem N off L keep) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b)
    {V : List W} {f : List W → W} (hfv : f V = y) {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' pa pb la lb, Two C s s' a b pa pb la lb → BigC C s'.mem N off L keep → wp (K V) Q X s') :
    wp (((Nm.l_bg_ld C x 0).call (fun _ => PM.pure (SR.norm V)) PM.throw).seqS fun x =>
      ((Nm.l_bg_ld C (f x) 1).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS K) Q X s := by
  have dg : ∀ q : W, q.toNat % 8 = 0 → 68719478048 ≤ q.toNat → q.toNat < 68719478096 → C.dom q = true := fun q q1 q2 q3 => hC.glob q q1 (by omega) (by omega)
  refine wp_seqI (fun vs s' => vs = V ∧ s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478064) → q.toNat ≠ 68719478080 → s'.mem q = s.mem q) ∧ Opd C s'.mem 0 a) ?_ ?_
  · refine wp_call ((bg_ld_wp (k := 0) (s := s.dec) hC hB h (by decide) hx).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s1 ⟨h1, h2, h3⟩
    exact wp_pure ⟨rfl, h1, h2, h3⟩
  rintro vs s1 ⟨rfl, e1, e2, pa, la, a1, a2, a3, a4, a5, a6, a7⟩
  have hB1 : BigC C s1.mem N off L keep := h.frame hC fun q hq => by
    have := bigOwn_range hq; exact e2 q (by omega) (by omega)
  refine wp_seqI (fun vs' s' => vs' = vs ∧ s'.ffi = s1.ffi ∧ (∀ q : W, ¬ (68719478064 ≤ q.toNat ∧ q.toNat < 68719478080) → q.toNat ≠ 68719478088 → s'.mem q = s1.mem q) ∧ Opd C s'.mem 1 b) ?_ ?_
  · rw [hfv]
    refine wp_call ((bg_ld_wp (k := 1) (s := s1.dec) hC hB hB1 (by decide) hy).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s2 ⟨h1, h2, h3⟩
    exact wp_pure ⟨rfl, h1, h2, h3⟩
  rintro vs' s2 ⟨rfl, g1, g2, pb, lb, b1, b2, b3, b4, b5, b6, b7⟩
  have a1 : s1.mem 68719478048 = pa := a1
  have a2 : s1.mem 68719478056 = nw la.length := a2
  have b1 : s2.mem 68719478064 = pb := b1
  have b2 : s2.mem 68719478072 = nw lb.length := b2
  have r : ∀ (q : W) v, C.dom q = true → s2.mem q = v → ld64 C s2.mem q = some v := fun q v q1 q2 => by rw [ld64, ite_eq_left q1, q2]
  refine hk s2 pa pb la lb
    { ffi := g1.trans e1
      same := fun q hq => (g2 q (by omega) (by omega)).trans (e2 q (by omega) (by omega))
      ra := r _ _ (dg _ (by decide) (by decide) (by decide)) ((g2 _ (by decide) (by decide)).trans a1)
      na := r _ _ (dg _ (by decide) (by decide) (by decide)) ((g2 _ (by decide) (by decide)).trans a2)
      rb := r _ _ (dg _ (by decide) (by decide) (by decide)) b1
      nb := r _ _ (dg _ (by decide) (by decide) (by decide)) b2
      sa := a3.congr fun q q1 q2 q3 => ld32_congr q1 (by
        have := align8_toNat q
        exact g2 _ (by omega) (by omega))
      sb := b3, ta := a4, tb := b4, va := a5, vb := b5, ka := a6, kb := b6
      pla := by unfold Place; omega
      plb := by unfold Place; omega } (hB1.frame hC fun q hq => by
    have := bigOwn_range hq; exact g2 q (by omega) (by omega))

theorem Two.out {s s' : St σ} {a b : Nat} {pa pb : W} {la lb : List Nat} (h : Two C s s' a b pa pb la lb) {q : W} (hq : ¬ SOwn q) : s'.mem q = s.mem q :=
  h.same q fun c => hq (.inl (by omega))

/-- **`bg_cmp`** -/
theorem bg_cmp_wp (hC : Region.Dom C) (hB : DomB C) {s : St σ} (h : BigC C s.mem N off L keep) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) :
    wp (Nm.l_bg_cmp C x y) (fun w s' => s'.ffi = s.ffi ∧ (∀ q, ¬ SOwn q → s'.mem q = s.mem q) ∧ w = cmpW a b) X s := by
  show wp (Nm.s_bg_cmp C _ _).1 _ _ _
  dsimp only [Nm.s_bg_cmp]
  have lx := hx.lt h; have ly := hy.lt h
  refine wp_ite (fun q => wp_pure ⟨rfl, fun _ _ => rfl, (cmpW_eq ((hx.eq h hy).mp q)).symm⟩) fun q0 => ?_
  have ne : a ≠ b := fun e => q0 ((hx.eq h hy).mpr e)
  refine wp_ite (fun q => ?_) fun q1 => wp_ite (fun q2 => ?_) fun q2 => wp_ite (fun q3 => ?_) fun q3 => ?_
  · obtain ⟨c1, c2⟩ := or_lt32.mp q
    have ha := lx.1.mp c1; have hb := ly.1.mp c2
    rw [lx.2 ha, ly.2 hb]
    refine wp_ite (fun z => wp_pure ⟨rfl, fun _ _ => rfl, (cmpW_lt ?_).symm⟩) fun z => wp_pure ⟨rfl, fun _ _ => rfl, (cmpW_gt ?_).symm⟩
    · have z : (nw a).toNat < (nw b).toNat := z
      rwa [nwT ha, nwT hb] at z
    · have z : ¬ (nw a).toNat < (nw b).toNat := z
      rw [nwT ha, nwT hb] at z; omega
  · have ha := lx.1.mp q2
    have hb : ¬ b < 2 ^ 32 := fun e => q1 (or_lt32.mpr ⟨q2, ly.1.mpr e⟩)
    exact wp_pure ⟨rfl, fun _ _ => rfl, (cmpW_lt (by omega)).symm⟩
  · have hb := ly.1.mp q3
    have ha : ¬ a < 2 ^ 32 := fun e => q2 (lx.1.mpr e)
    exact wp_pure ⟨rfl, fun _ _ => rfl, (cmpW_gt (by omega)).symm⟩
  · refine wp_retS (wp_ld2 (f := fun x => x.getD 1 0) hC hB h hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
    have ka := t.ka; have kb := t.kb
    refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_ev (by exact t.rb) (wp_ev (by exact t.nb) ?_)))
    refine wp_call ((bg_cmp_raw_wp (s := s1.dec) t.sa t.sb (by omega) (by omega) t.ta t.tb).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s2 ⟨e1, e2, e3⟩
    refine wp_pure ⟨e2.trans t.ffi, fun q hq => ?_, by rw [e3, t.va, t.vb]⟩
    rw [e1]; exact t.out hq

/-- Scratch slot 2, where the results are built. -/
theorem slot2 (hD : DomS C) : Slot C 139049574400 33555456 := slotS hD (k := 2) (by decide) (by decide)

/-- The refusal of a number that is too large. -/
def Ref (X : MlS → W → St σ → Prop) : Prop := ∀ s, X (nm [69, 114, 114]) 20 s

/-- A result of `n` limbs in slot 2 becomes a number. -/
theorem mk2 (hC : Region.Dom C) (hB : DomB C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s s1 s2 : St σ} (h : BigC C s1.mem N off L keep) (hf : DropOk s.ffi relName)
    {pa pb : W} {la lb : List Nat} {a b : Nat} (t : Two C s s1 a b pa pb la lb) {out : List Nat} (e : s2.ffi = s1.ffi) (hA : Arr C s1.mem s2.mem 139049574400 33555456 out)
    {n : Nat} (hn : n ≤ out.length) (hl : out.length ≤ 33555456) :
    wp (Nm.l_bg_mk C 139049574400 (nw n)) (NPost C N off L keep (val (out.take n)) s) X s2 := by
  have e2 : (139049574400 : W).toNat = 139049574400 := rfl
  have o : ∀ q, ¬ SOwn q → s2.mem q = s1.mem q := fun q hq => hA.same q (by unfold SOwn at hq; omega)
  refine (bg_mk_wp hC hB hX (h.frame hC fun q hq => o q fun c => c.out hq) (by rw [e, t.ffi]; exact hf) hA.src hn (by rw [e2]; omega)).imp (fun w s' hw => ?_) fun _ _ _ x => x
  exact hw.at (by rw [e, t.ffi]; exact .refl _) fun q _ q2 => (o q q2).trans (t.out q2)

/-- **`bg_add`** -/
theorem bg_add_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hR : Ref X) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) : wp (Nm.l_bg_add C x y) (NPost C N off L keep (a + b) s) X s := by
  show wp (Nm.s_bg_add C _ _).1 _ _ _
  dsimp only [Nm.s_bg_add]
  have lx := hx.lt h; have ly := hy.lt h
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain ⟨c1, c2⟩ := or_lt32.mp q
    have ha := lx.1.mp c1; have hb := ly.1.mp c2
    rw [lx.2 ha, ly.2 hb]
    have := bg_from_u64_wp (X := X) (s := s.dec) hC hB hD hX h hf (nw a + nw b)
    rw [show (nw a + nw b).toNat = a + b by rw [BitVec.toNat_add, nwT ha, nwT hb]; omega] at this
    exact wp_retS (wp_call (this.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
  refine wp_retS (wp_ld2 (f := fun x => x.getD 1 0) hC hB h hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  have h2 := slot2 hD
  refine wp_ev (by exact t.na) (wp_ev (by exact t.nb) (wp_popS (wp_seqI (fun vs s' => s'.ffi = s1.ffi ∧ ∃ out, Arr C s1.mem s'.mem 139049574400 33555456 out ∧
    vs.getD 0 0 = nw out.length ∧ out.length ≤ 2 ^ 25 + 1 ∧ val out = a + b) ?_ ?_)))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have q : (nw lb.length).toNat ≤ (nw la.length).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q
      refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_ev (by exact t.rb) (wp_ev (by exact t.nb) ?_)))
      refine wp_call ((bg_add_raw_wp (s := s1.dec) h2 t.sa t.sb q (by omega) (by decide) (t.pla.apt (k := 2) (by decide) (by decide)) (t.plb.apt (k := 2) (by decide) (by decide))).imp ?_
        fun _ _ _ x => wp_throw x)
      rintro w s2 ⟨e1, out, hA, rfl, e3, e4⟩
      exact wp_pure ⟨e1, out, hA, rfl, by omega, by rw [e4, t.va, t.vb]⟩
    · have q : ¬ (nw lb.length).toNat ≤ (nw la.length).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q
      refine wp_ev (by exact t.rb) (wp_ev (by exact t.nb) (wp_ev (by exact t.ra) (wp_ev (by exact t.na) ?_)))
      refine wp_call ((bg_add_raw_wp (s := s1.dec) h2 t.sb t.sa (by omega) (by omega) (by decide) (t.plb.apt (k := 2) (by decide) (by decide)) (t.pla.apt (k := 2) (by decide) (by decide))).imp ?_
        fun _ _ _ x => wp_throw x)
      rintro w s2 ⟨e1, out, hA, rfl, e3, e4⟩
      exact wp_pure ⟨e1, out, hA, rfl, by omega, by rw [e4, t.va, t.vb, Nat.add_comm]⟩
  · rintro vs s2 ⟨e1, out, hA, e2, e3, e4⟩
    rw [e2]
    refine wp_ite (fun _ => wp_throw (hR _)) fun _ => ?_
    have := mk2 (X := X) (s2 := s2.dec) hC hB hX hB1 hf t e1 hA (Nat.le_refl _) (by omega)
    rw [List.take_length, e4] at this
    exact wp_call (this.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)

/-- **`bg_sub`** -/
theorem bg_sub_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) : wp (Nm.l_bg_sub C x y) (NPost C N off L keep (a - b) s) X s := by
  show wp (Nm.s_bg_sub C _ _).1 _ _ _
  dsimp only [Nm.s_bg_sub]
  refine wp_retS (wp_call ((bg_cmp_wp (s := s.dec) hC hB h hx hy).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s0 ⟨e1, e2, rfl⟩
  have h0 : BigC C s0.mem N off L keep := h.frame hC fun q hq => e2 q fun c => c.out hq
  have old : ∀ {n x}, NRep N L x n → NPost C N off L keep n s x s0 := fun hx => ⟨by rw [e1]; exact .refl _, fun q _ q2 => e2 q q2, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h0, hx⟩
  refine wp_ite (fun q => wp_pure ?_) fun q => ?_
  · have hle : a ≤ b := by
      rcases Nat.lt_or_ge b a with c | c
      · exact absurd (cmpW_gt c) q
      · exact c
    rw [Nat.sub_eq_zero_of_le hle]; exact old (.inl ⟨by decide, rfl⟩)
  have hlt : b < a := by
    rcases Nat.lt_trichotomy a b with c | c | c
    · exact absurd (cmpW_lt c) fun e => q (by rw [e]; decide)
    · exact absurd (cmpW_eq c) fun e => q (by rw [e]; decide)
    · exact c
  have lx := hx.lt h0; have ly := hy.lt h0
  refine wp_ite (fun z => wp_pure ?_) fun z => ?_
  · have ha := lx.1.mp z
    rw [lx.2 ha, ly.2 (by omega)]
    refine old (.inl ⟨by omega, BitVec.eq_of_toNat_eq ?_⟩)
    rw [BitVec.toNat_sub, nwT ha, nwT (by omega), nwT (by omega)]; omega
  refine wp_popS (wp_ld2 (f := fun x => x.getD 2 0) hC hB h0 hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  have h2 := slot2 hD
  have hle : lb.length ≤ la.length := by
    rcases Nat.lt_or_ge la.length lb.length with c | c
    · have := t.tb.len t.sa.lim c; rw [t.va, t.vb] at this; omega
    · exact c
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_ev (by exact t.rb) (wp_ev (by exact t.nb) ?_)))
  refine wp_call ((bg_sub_raw_wp (s := s1.dec) h2 t.sa t.sb hle (by omega) (by decide) (t.pla.apt (k := 2) (by decide) (by decide)) (t.plb.apt (k := 2) (by decide) (by decide))
    (by rw [t.va, t.vb]; omega)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨g1, out, ⟨n, g2, rfl, -, g4⟩, hA, g5⟩
  have := mk2 (X := X) (s2 := s2.dec) hC hB hX hB1 (by rw [e1]; exact hf) t g1 hA g2 (by omega)
  rw [g4, t.va, t.vb] at this
  refine wp_popS (wp_call (this.imp (fun _ _ q => wp_pure ?_) fun _ _ _ x => wp_throw x))
  exact q.at (by rw [e1]; exact .refl _) fun q _ q2 => e2 q q2

end

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_mk_wp
#print axioms ConPanqueque.Lift.Big.bg_from_u64_wp
#print axioms ConPanqueque.Lift.Big.bg_cmp_wp
#print axioms ConPanqueque.Lift.Big.bg_add_wp
#print axioms ConPanqueque.Lift.Big.bg_sub_wp
