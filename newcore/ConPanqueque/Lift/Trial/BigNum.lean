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
def SOwn (q : W) : Prop := (68719478048 ≤ q.toNat ∧ q.toNat < 68719478136) ∨ (138781130752 ≤ q.toNat ∧ q.toNat < 139854905344) ∨ (68719479424 ≤ q.toNat ∧ q.toNat < 68719479440)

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

/-- What lies behind the last number of the pool may change. -/
theorem BigC.frame' {m m' : W → W} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} (hC : Region.Dom C) (h : BigC C m N off L keep)
    (e : ∀ q, BigOwn q → ¬ (317827579904 + 4 * off N ≤ q.toNat ∧ q.toNat < 335007449088) → m' q = m q) : BigC C m' N off L keep := by
  -- first the words outside the pool
  let m1 : W → W := fun q => if 317827579904 + 4 * off N ≤ q.toNat ∧ q.toNat < 335007449088 then m q else m' q
  have h1 : BigC C m1 N off L keep := h.frame hC fun q hq => by
    show (if _ then _ else _) = _
    split
    · rfl
    · rename_i z; exact e q hq z
  have o : ∀ q : W, ¬ (317827579904 + 4 * off N ≤ q.toNat ∧ q.toNat < 335007449088) → m' q = m1 q := fun q hq => (ite_eq_right hq).symm
  have hr := h1.rep
  have hn := hr.n1; have hp := hr.pool
  obtain ⟨ib, b, nb, bits, slots, t1, t2⟩ := hr.tab
  refine ⟨{ hr with
    bgn := (o _ fun c => absurd c.1 (by have : (68719478032 : W).toNat = 68719478032 := rfl; omega)).trans hr.bgn
    lp := (o _ fun c => absurd c.1 (by have : (68719478040 : W).toNat = 68719478040 := rfl; omega)).trans hr.lp
    kp := (o _ fun c => absurd c.1 (by have : (68719478152 : W).toNat = 68719478152 := rfl; omega)).trans hr.kp
    r0 := fun i a b => (o _ fun c => absurd c.1 (by have := rowB_toNat (i := i) (by omega); omega)).trans (hr.r0 i a b)
    r1 := fun i a b => (o _ fun c => absurd c.1 (by have := rowB_8 (i := i) (by omega); omega)).trans (hr.r1 i a b)
    tab := ⟨ib, b, nb, bits, slots, t1.frame (layB hC) fun q hq => o q fun c => by have := ownB hq; omega, t2⟩ }, fun i i1 i2 k x hx => ?_, h.sz, h.dis⟩
  obtain ⟨y1, y2⟩ := h1.el i i1 i2 k x hx
  have := (List.getElem?_eq_some_iff.mp hx).1
  have := hr.bnd i1 i2
  have eb := BLA_toNat (o := off i + k) (by omega)
  have := align8_toNat (BLA (off i + k))
  exact ⟨(ld32_congr (by omega) (o _ fun c => by omega)).trans y1, y2⟩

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
    {p : W} {l : List Nat} (hp : Src C s.mem p l) {n : Nat} (hn : n ≤ l.length) (hl : l.length < 2 ^ 32) (hp8 : p.toNat % 8 = 0) (hap : (138781130752 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 139854905344) ∨ p = BLA (off N)) :
    wp (Nm.l_bg_mk C p (nw n)) (NPost C N off L keep (val (l.take n)) s) X s := by
  show wp (Nm.s_bg_mk C _ _).1 _ _ _
  dsimp only [Nm.s_bg_mk]
  refine wp_retS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ j, j ≤ n ∧ vs = [p, nw j] ∧ Top (l.take j) ∧ val (l.take j) = val (l.take n)) ?_ ?_)
  · exact wp_strip hp hn hl (fun w => [p, w]) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun n' c' h1 h2 h3 => ⟨rfl, rfl, n', h1, rfl, h2, h3⟩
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
    have hb := bg_intern_wp (s := St.dec ⟨s.mem, c1, s.ffi⟩) hC hB hX h hf hs (by omega) (by omega) ht hp8 (hap.imp (fun _ => ⟨by omega, by omega⟩) id)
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
  have hb := bg_mk_wp (X := X) (s := St.dec ⟨m2, s.clock, s.ffi⟩) hC hB hX (h.frame hC fun q hq => o q fun c => c.out hq) hf a2.src (n := 2) (by simp) (by simp) (by decide) (.inl (by rw [e]; simp))
  refine wp_call (hb.imp (fun w s' hw => wp_pure ?_) fun _ _ _ x => wp_throw x)
  have ev : val (List.take 2 (([] ++ [v.toNat % 2 ^ 32]) ++ [(v >>> (32 : Nat)).toNat % 2 ^ 32])) = v.toNat := by
    rw [shr32]; simp only [List.nil_append, List.cons_append, List.take_succ_cons, List.take_nil, val]; omega
  rw [ev] at hw
  exact hw.at (.refl _) fun q _ q2 => o q q2

/-! ### Operands -/

/-- Where the limbs of a number can be. -/
def Place (p : W) (n : Nat) : Prop := (317827579904 ≤ p.toNat ∧ p.toNat + 4 * n ≤ 335007449088) ∨ (68719478080 ≤ p.toNat ∧ p.toNat + 4 * n ≤ 68719478096 )

theorem Place.apt {p : W} {n : Nat} (h : Place p n) {d : W} {k : Nat} (hk : k < 8) (e : d.toNat = 138781130752 + 134221824 * k) : Apt p n d 33555456 := by
  unfold Place at h; unfold Apt; omega

/-- Where the limbs of an operand can be: in the pool, whose first `e` limbs are in use, in the cells of the small operands, and, if `R`, in scratch
slot 4 or 5. -/
def Pl (e : Nat) (R : Prop) (p : W) (n : Nat) : Prop := (317827579904 ≤ p.toNat ∧ p.toNat + 4 * n ≤ 317827579904 + 4 * e) ∨
  (68719478080 ≤ p.toNat ∧ p.toNat + 4 * n ≤ 68719478096) ∨ (R ∧ (p.toNat = 139318018048 ∨ p.toNat = 139452239872) ∧ n ≤ 2 ^ 25)

theorem Pl.place {e n : Nat} {p : W} (he : e ≤ 2 ^ 32) (h : Pl e False p n) : Place p n := by
  rcases h with h | h | h
  · exact .inl (by omega)
  · exact .inr h
  · exact h.1.elim

/-- The number `n` lies in scratch slot `4 + j`. -/
def RawAt (C : Ctx) (m : W → W) (j n : Nat) : Prop :=
  ∃ l, m (68719479424 + nw (8 * j)) = nw l.length ∧ Src C m (139318018048 + nw j * 134221824) l ∧ Top l ∧ val l = n ∧ 2 ≤ l.length ∧ l.length ≤ 2 ^ 25

/-- The word of an operand: a number, or, if `R`, one of the scratch slots 4 and 5. -/
def ORep (C : Ctx) (m : W → W) (N : Nat) (L : Nat → List Nat) (R : Prop) (x : W) (n : Nat) : Prop :=
  NRep N L x n ∨ (R ∧ ∃ j, j < 2 ∧ x = 1099511627776 ||| nw j ∧ RawAt C m j n)

theorem raw_nat {j : Nat} (h : j < 2) : ((1099511627776 : W) ||| nw j).toNat = 2 ^ 40 + j ∧ ((1099511627776 : W) ||| nw j) &&& 1 = nw j ∧
    ((1099511627776 : W) ||| nw j) &&& 4294967295 = nw j ∧ ((139318018048 : W) + nw j * 134221824).toNat = 139318018048 + 134221824 * j ∧
    ((68719479424 : W) + nw (8 * j)).toNat = 68719479424 + 8 * j := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · decide
  · decide

theorem RawAt.frame {m m' : W → W} {j n : Nat} (hj : j < 2) (h : RawAt C m j n) (e : ∀ q : W, q.toNat = 68719479424 + 8 * j ∨
    (139318018048 + 134221824 * j ≤ q.toNat ∧ q.toNat < 139318018048 + 134221824 * (j + 1)) → m' q = m q) : RawAt C m' j n := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨-, -, -, r1, r2⟩ := raw_nat hj
  refine ⟨l, (e _ (.inl (by omega))).trans h1, h2.congr fun a a1 a2 a3 => ld32_congr a1 (e _ (.inr ?_)), h3, h4, h5, h6⟩
  have := align8_toNat a; omega

theorem RawAt.big {m : W → W} {j n : Nat} (h : RawAt C m j n) : 2 ^ 32 ≤ n := by
  obtain ⟨l, h1, h2, h3, rfl, h5, h6⟩ := h
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (h3.ge (by omega))

theorem ORep.lt {m m' : W → W} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat} {R : Prop} (h : BigC C m N off L keep) {x : W} {n : Nat} (hx : ORep C m' N L R x n) :
    (x < 4294967296 ↔ n < 2 ^ 32) ∧ (n < 2 ^ 32 → x = nw n) := by
  rcases hx with hx | ⟨-, j, hj, rfl, hr⟩
  · exact hx.lt h
  · have := hr.big
    have e := (raw_nat hj).1
    exact ⟨by rw [BitVec.lt_def, e, show (4294967296 : W).toNat = 2 ^ 32 from rfl]; omega, fun _ => by omega⟩

theorem ORep.frame {m m' : W → W} {N : Nat} {L : Nat → List Nat} {R : Prop} {x : W} {n : Nat} (hx : ORep C m N L R x n)
    (e : ∀ q : W, (68719479424 ≤ q.toNat ∧ q.toNat < 68719479440) ∨ (139318018048 ≤ q.toNat ∧ q.toNat < 139586461696) → m' q = m q) : ORep C m' N L R x n :=
  hx.imp id fun ⟨h1, j, h2, h3, h4⟩ => ⟨h1, j, h2, h3, h4.frame h2 fun q hq => e q (by omega)⟩

/-- Operand `k` is the number `n`. -/
def Opd (C : Ctx) (m : W → W) (e : Nat) (R : Prop) (k : Nat) (n : Nat) : Prop :=
  ∃ p l, m (68719478048 + nw (16 * k)) = p ∧ m (68719478056 + nw (16 * k)) = nw l.length ∧ Src C m p l ∧ Top l ∧ val l = n ∧ l.length ≤ 2 ^ 25 ∧ p.toNat % 8 = 0 ∧
    ((317827579904 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 317827579904 + 4 * e) ∨ (p.toNat = 68719478080 + 8 * k ∧ l.length ≤ 1) ∨
      (R ∧ (p.toNat = 139318018048 ∨ p.toNat = 139452239872)))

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
theorem bg_ld_wp (hC : Region.Dom C) (hB : DomB C) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep) {k : Nat} (hk : k < 2) {x : W} {n : Nat} (hx : ORep C s.mem N L R x n) :
    wp (Nm.l_bg_ld C x (nw k)) (fun _ s' => s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 + 16 * k ≤ q.toNat ∧ q.toNat < 68719478064 + 16 * k) → q.toNat ≠ 68719478080 + 8 * k →
      s'.mem q = s.mem q) ∧ Opd C s'.mem (off N) R k n) X s := by
  show wp (Nm.s_bg_ld C _ _).1 _ _ _
  dsimp only [Nm.s_bg_ld]
  obtain ⟨a1, a2, a3⟩ := opA hk
  have g : ∀ q : W, q.toNat % 8 = 0 → 68719478048 ≤ q.toNat → q.toNat < 68719478096 → C.dom q = true := fun q q1 q2 q3 => hC.glob q q1 (by omega) (by omega)
  have e8 : (68719478048 : W) + nw (16 * k) + 8 = 68719478056 + nw (16 * k) := by
    rw [BitVec.add_assoc, BitVec.add_comm (nw (16 * k)), ← BitVec.add_assoc]; rfl
  rw [shl4, e8]
  have hlt := (hx.lt h).1
  have hN := h.rep.n1
  refine wp_retS (wp_seqI (fun vs s' => vs = [68719478048 + nw (16 * k), x, nw k] ∧ s' = s ∧ n < 2 ^ 32) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, hlt.mp (BitVec.not_le.mp q)⟩
    rcases hx with (⟨h1, rfl⟩ | ⟨i, i1, i2, rfl, h3⟩) | ⟨hR, j, hj, rfl, hraw⟩
    · exact absurd (hlt.mpr h1) (by rw [BitVec.not_lt]; exact q)
    · rw [big_low (by omega)]
      have rB := rowB_toNat (i := i) (by omega)
      have rB8 := rowB_8 (i := i) (by omega)
      have rBs : 138512695296 + nw i <<< (4 : Nat) = rowB i := by rw [shl4]; rfl
      rw [rBs]
      have hr := h.rep
      have bn := hr.bnd i1 i2; have pl := hr.pool; have ev := hr.even i1 (Nat.le_of_lt i2)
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
        rw [lo32, bw_toNat (show (bhash (L i)).toNat < 2 ^ 32 from bhash_lt _) (by omega), BitVec.toNat_ofNat, nw_toNat (by omega)]; omega) ?_
      refine wp_st64 (g _ (by omega) (by omega) (by omega)) (wp_popS (wp_seqI (fun _ s' => s' = ⟨upd1 (upd1 s.mem (68719478048 + nw (16 * k)) (BLA (off i))) (68719478056 + nw (16 * k)) (nw (L i).length), s.clock, s.ffi⟩) ?_ ?_))
      · refine wp_ite (fun z => absurd z ?_) fun _ => wp_pure rfl
        show ¬ (1099511627776 : W) ≤ 4294967296 ||| nw i
        rw [BitVec.le_def, big_nat (by omega), show (1099511627776 : W).toNat = 2 ^ 40 from rfl]; omega
      rintro vs s' rfl
      refine wp_pure ⟨rfl, fun q q1 q2 => ?_, BLA (off i), L i, ?_, ?_, ?_, z3, h3, z2, by omega, .inl (by omega)⟩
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
    · -- an operand in a scratch slot
      obtain ⟨r0, r1, r2, r3, r4⟩ := raw_nat hj
      rw [r1, r2, shl3]
      have rB := rowB_toNat (i := j) (by omega)
      have rB8 := rowB_8 (i := j) (by omega)
      have rBs : 138512695296 + nw j <<< (4 : Nat) = rowB j := by rw [shl4]; rfl
      rw [rBs]
      obtain ⟨l, l1, l2, l3, l4, l5, l6⟩ := hraw
      have dr := hB.rows (rowB j) (by omega) (by omega) (by omega)
      have dr8 := hB.rows (rowB j + 8) (by omega) (by omega) (by omega)
      refine wp_ev (a := s.mem (rowB j)) (by show ld64 C s.mem _ = _; rw [ld64, ite_eq_left dr]) ?_
      refine wp_st64 (g _ (by omega) (by omega) (by omega)) ?_
      refine wp_ev (a := _) (by
        show ld32 C (upd1 _ _ _) _ = _
        rw [ld32_lo C _ _ (by omega), ite_eq_left dr8]) ?_
      refine wp_st64 (g _ (by omega) (by omega) (by omega)) (wp_popS (wp_seqI (fun _ s' => s'.ffi = s.ffi ∧ s'.mem (68719478048 + nw (16 * k)) = 139318018048 + nw j * 134221824 ∧
        s'.mem (68719478056 + nw (16 * k)) = nw l.length ∧ ∀ q, q ≠ 68719478048 + nw (16 * k) → q ≠ 68719478056 + nw (16 * k) → s'.mem q = s.mem q) ?_ ?_))
      · refine wp_ite (fun _ => ?_) fun z => absurd ?_ z
        · refine wp_st64 (g _ (by omega) (by omega) (by omega)) (wp_ev (a := nw l.length) ?_ (wp_st64 (g _ (by omega) (by omega) (by omega)) (wp_pure ⟨rfl, ?_, upd1_self _ _ _, fun q q1 q2 => ?_⟩)))
          · show ld64 C (upd1 (upd1 (upd1 _ _ _) _ _) _ _) _ = _
            rw [ld64, ite_eq_left (hC.glob _ (by omega) (by omega) (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)),
              upd1_ne _ _ (ne_of_toNat (by omega)), l1]
          · exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans (upd1_self _ _ _)
          · exact (upd1_ne _ _ q2).trans ((upd1_ne _ _ q1).trans ((upd1_ne _ _ q2).trans (upd1_ne _ _ q1)))
        · show (1099511627776 : W) ≤ 1099511627776 ||| nw j
          rw [BitVec.le_def, r0, show (1099511627776 : W).toNat = 2 ^ 40 from rfl]; omega
      rintro vs s' ⟨f1, f2, f3, f4⟩
      refine wp_pure ⟨f1, fun q q1 q2 => f4 q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), _, l, f2, f3, l2.congr fun a b1 b2 b3 => ld32_congr b1 ?_, l3, l4, l6, by omega,
        .inr (.inr ⟨hR, by omega⟩)⟩
      have := align8_toNat a
      exact f4 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  rintro vs s1 ⟨rfl, hs, hn⟩
  obtain rfl : s = s1 := hs.symm
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [shl3, e8]
  · obtain rfl : x = nw n := (hx.lt h).2 hn
    have al3 : align8 (68719478080 + nw (8 * k)) = 68719478080 + nw (8 * k) := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
    obtain ⟨m1, u1, u2, u3, u4⟩ := st32_frame (C := C) (m := s.mem) (a := 68719478080 + nw (8 * k)) (nw n) (by omega) (by rw [al3]; exact g _ (by omega) (by omega) (by omega))
    rw [al3] at u4
    refine wp_upd (m := m1) (by exact u1) (wp_st64 (g _ (by omega) (by omega) (by omega)) ?_)
    have key : ∀ (c : W) (l : List Nat), c = nw l.length → l.length ≤ 1 → Top l → val l = n → (∀ (j : Nat) y, l[j]? = some y → j = 0 ∧ y = n) →
        ∀ s' : St σ, s'.ffi = s.ffi → s'.mem = upd1 (upd1 m1 (68719478048 + nw (16 * k)) (68719478080 + nw (8 * k))) (68719478056 + nw (16 * k)) c →
        s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 + 16 * k ≤ q.toNat ∧ q.toNat < 68719478064 + 16 * k) → q.toNat ≠ 68719478080 + 8 * k → s'.mem q = s.mem q) ∧
          Opd C s'.mem (off N) R k n := by
      rintro c l rfl hl ht hv he s' f1 f2
      refine ⟨f1, fun q q1 q2 => ?_, 68719478080 + nw (8 * k), l, ?_, ?_, ⟨⟨by omega, by rw [List.length_map]; omega, fun j y hy => ?_⟩, fun y hy => ?_⟩, ht, hv, by omega, by omega, .inr (.inl ⟨a3, hl⟩)⟩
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
    refine wp_popS (wp_seqI (fun _ s' => s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 + 16 * k ≤ q.toNat ∧ q.toNat < 68719478064 + 16 * k) → q.toNat ≠ 68719478080 + 8 * k →
      s'.mem q = s.mem q) ∧ Opd C s'.mem (off N) R k n) (wp_ite (fun z => ?_) fun z => ?_) fun _ _ q => wp_pure q)
    · obtain rfl : n = 0 := nw_inj hn (by decide) z
      exact wp_st64 (g _ (by omega) (by omega) (by omega)) (wp_pure (key 0 [] rfl (by decide) (by simp [Top]) rfl (fun _ _ q => nomatch q) _ rfl rfl))
    · have n0 : n ≠ 0 := fun e => z (by rw [e]; rfl)
      exact wp_st64 (g _ (by omega) (by omega) (by omega)) (wp_pure (key 1 [n] rfl (Nat.le_refl 1) (by simp [Top, n0]) (val_one n) (fun j y q => by
        have hj : j = 0 := by
          have := (List.getElem?_eq_some_iff.mp q).1; simp only [List.length_singleton] at this; omega
        subst hj
        exact ⟨rfl, by simpa using q.symm⟩) _ rfl rfl))

/-- Both operands, as the operations read them; `P` says where they lie. -/
structure TwoP (P : W → Nat → Prop) (C : Ctx) (s s' : St σ) (a b : Nat) (pa pb : W) (la lb : List Nat) : Prop where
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
  a8 : pa.toNat % 8 = 0
  b8 : pb.toNat % 8 = 0
  pla : P pa la.length
  plb : P pb lb.length

/-- Both operands are numbers of the pool or small. -/
abbrev Two (C : Ctx) (s s' : St σ) (a b : Nat) (pa pb : W) (la lb : List Nat) : Prop := TwoP Place C s s' a b pa pb la lb

/-- **Both operands are loaded.** -/
theorem wp_ldP (hC : Region.Dom C) (hB : DomB C) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep) {x y : W} {a b : Nat} (hx : ORep C s.mem N L R x a) (hy : ORep C s.mem N L R y b)
    {V : List W} {f : List W → W} (hfv : f V = y) {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' pa pb la lb, TwoP (Pl (off N) R) C s s' a b pa pb la lb → BigC C s'.mem N off L keep → wp (K V) Q X s') :
    wp (((Nm.l_bg_ld C x 0).call (fun _ => PM.pure (SR.norm V)) PM.throw).seqS fun x =>
      ((Nm.l_bg_ld C (f x) 1).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS K) Q X s := by
  have dg : ∀ q : W, q.toNat % 8 = 0 → 68719478048 ≤ q.toNat → q.toNat < 68719478096 → C.dom q = true := fun q q1 q2 q3 => hC.glob q q1 (by omega) (by omega)
  refine wp_seqI (fun vs s' => vs = V ∧ s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478064) → q.toNat ≠ 68719478080 → s'.mem q = s.mem q) ∧ Opd C s'.mem (off N) R 0 a) ?_ ?_
  · refine wp_call ((bg_ld_wp (k := 0) (s := s.dec) hC hB h (by decide) hx).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s1 ⟨h1, h2, h3⟩
    exact wp_pure ⟨rfl, h1, h2, h3⟩
  rintro vs s1 ⟨rfl, e1, e2, pa, la, a1, a2, a3, a4, a5, a6, a7, a8⟩
  have hB1 : BigC C s1.mem N off L keep := h.frame hC fun q hq => by
    have := bigOwn_range hq; exact e2 q (by omega) (by omega)
  have hy1 : ORep C s1.mem N L R y b := hy.frame fun q hq => e2 q (by omega) (by omega)
  refine wp_seqI (fun vs' s' => vs' = vs ∧ s'.ffi = s1.ffi ∧ (∀ q : W, ¬ (68719478064 ≤ q.toNat ∧ q.toNat < 68719478080) → q.toNat ≠ 68719478088 → s'.mem q = s1.mem q) ∧ Opd C s'.mem (off N) R 1 b) ?_ ?_
  · rw [hfv]
    refine wp_call ((bg_ld_wp (k := 1) (s := s1.dec) hC hB hB1 (by decide) hy1).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s2 ⟨h1, h2, h3⟩
    exact wp_pure ⟨rfl, h1, h2, h3⟩
  rintro vs' s2 ⟨rfl, g1, g2, pb, lb, b1, b2, b3, b4, b5, b6, b7, b8⟩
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
      sb := b3, ta := a4, tb := b4, va := a5, vb := b5, ka := a6, kb := b6, a8 := a7, b8 := b7
      pla := by
             rcases a8 with c | c | c
             · exact .inl c
             · exact .inr (.inl (by omega))
             · exact .inr (.inr ⟨c.1, c.2, a6⟩)
      plb := by
             rcases b8 with c | c | c
             · exact .inl c
             · exact .inr (.inl (by omega))
             · exact .inr (.inr ⟨c.1, c.2, b6⟩) } (hB1.frame hC fun q hq => by
    have := bigOwn_range hq; exact g2 q (by omega) (by omega))

theorem TwoP.mono {P P' : W → Nat → Prop} {s s' : St σ} {a b : Nat} {pa pb : W} {la lb : List Nat} (h : TwoP P C s s' a b pa pb la lb) (e : ∀ p n, P p n → P' p n) :
    TwoP P' C s s' a b pa pb la lb := { h with pla := e _ _ h.pla, plb := e _ _ h.plb }

/-- **Both operands are loaded**, two numbers. -/
theorem wp_ld2 (hC : Region.Dom C) (hB : DomB C) {s : St σ} (h : BigC C s.mem N off L keep) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b)
    {V : List W} {f : List W → W} (hfv : f V = y) {K : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hk : ∀ s' pa pb la lb, Two C s s' a b pa pb la lb → BigC C s'.mem N off L keep → wp (K V) Q X s') :
    wp (((Nm.l_bg_ld C x 0).call (fun _ => PM.pure (SR.norm V)) PM.throw).seqS fun x =>
      ((Nm.l_bg_ld C (f x) 1).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS K) Q X s :=
  wp_ldP hC hB h (.inl hx : ORep C s.mem N L False x a) (.inl hy) hfv fun s' pa pb la lb t hB1 => hk s' pa pb la lb (t.mono fun _ _ q => q.place h.rep.pool) hB1

theorem TwoP.out {P : W → Nat → Prop} {s s' : St σ} {a b : Nat} {pa pb : W} {la lb : List Nat} (h : TwoP P C s s' a b pa pb la lb) {q : W} (hq : ¬ SOwn q) : s'.mem q = s.mem q :=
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

/-! ### Where a result is made -/

/-- The place `d` of a result: room, apart from the operands (of which `Pl e R` says where they are), and not in the way of the store. -/
structure Dst (C : Ctx) (e : Nat) (R : Prop) (d : W) : Prop where
  slot : Slot C d 33555456
  ap : ∀ p n, Pl e R p n → Apt p n d 33555456
  own : (138781130752 ≤ d.toNat ∧ d.toNat + 4 * 33555456 ≤ 139854905344) ∨ (d = BLA e ∧ e + 33555456 ≤ 2 ^ 32)

theorem Apt.ov {p d : W} {n N : Nat} (h : Apt p n d N) : Ov p n d N := .inl (h.imp id fun h => by omega)

theorem Dst.s2 (hD : DomS C) {e : Nat} {R : Prop} (_he : e ≤ 2 ^ 32) : Dst C e R 139049574400 := by
  have q : (139049574400 : W).toNat = 139049574400 := rfl
  refine ⟨slot2 hD, fun p n h => ?_, .inl (by rw [q]; omega)⟩
  unfold Pl at h; unfold Apt; rw [q]; omega

theorem Dst.pool (hB : DomB C) {e : Nat} {R : Prop} (he : e + 33555456 ≤ 2 ^ 32) (h2 : e % 2 = 0) : Dst C e R (BLA e) := by
  have q := BLA_toNat (o := e) (by omega)
  refine ⟨⟨by omega, by omega, fun a a1 a2 => ?_⟩, fun p n h => ?_, .inr ⟨rfl, he⟩⟩
  · have := align8_toNat a
    exact hB.pool _ (by omega) (by omega) (by omega)
  · unfold Pl at h; unfold Apt; omega

/-- Scratch slot `4 + j` for operands that are not in the scratch slots. -/
theorem Dst.opnd (hD : DomS C) {e j : Nat} (hj : j < 2) : Dst C e False (139318018048 + nw j * 134221824) := by
  obtain ⟨-, -, -, q, -⟩ := raw_nat hj
  refine ⟨slotS hD (k := 4 + j) (by omega) (by omega), fun p n h => ?_, .inl (by omega)⟩
  unfold Apt
  rcases h with h | h | h
  · omega
  · omega
  · exact h.1.elim

/-- **`bg_out`** -/
theorem bg_out_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep) :
    wp (Nm.l_bg_out C) (fun d s' => s' = s ∧ Dst C (off N) R d ∧ (d.toNat + 4 * 33555456 ≤ 139720683520 ∨ 139854905344 ≤ d.toNat)) X s := by
  show wp (Nm.s_bg_out C).1 _ _ _
  dsimp only [Nm.s_bg_out]
  have hp := h.rep.pool
  refine wp_ev (a := nw (off N)) (by
    show ld64 C s.mem 68719478040 = _
    rw [ld64, ite_eq_left (hC.glob _ (by decide) (by decide) (by decide)), h.rep.lp]; rfl) ?_
  have hc : (4294967296 : W).toNat = 4294967296 := rfl
  have hc2 : ((134221824 : W) >>> (2 : Nat)).toNat = 33555456 := by decide
  generalize (4294967296 : W) = c at hc ⊢
  generalize (134221824 : W) >>> (2 : Nat) = c2 at hc2 ⊢
  refine wp_ite (fun _ => wp_pure ⟨rfl, .s2 hD hp, .inl (by decide)⟩) fun q => wp_pure ⟨rfl, .pool hB ?_ (h.rep.even h.rep.n0 (Nat.le_refl _)), .inr (by show _ ≤ (BLA (off N)).toNat; have := BLA_toNat (o := off N) hp; omega)⟩
  have q : ¬ c.toNat < (nw (off N) + c2).toNat := q
  rw [BitVec.toNat_add, hc, hc2, nw, BitVec.toNat_ofNat] at q
  omega

/-- The limbs of the number `r` were written at `d`, the answer is their count. -/
def LPost (C : Ctx) (d : W) (r : Nat) (s : St σ) (w : W) (s' : St σ) : Prop :=
  s'.ffi = s.ffi ∧ (∀ q : W, ¬ (68719478048 ≤ q.toNat ∧ q.toNat < 68719478096) → ¬ (139720683520 ≤ q.toNat ∧ q.toNat < 139854905344) →
      ¬ (d.toNat ≤ q.toNat ∧ q.toNat < d.toNat + 4 * 33555456) → s'.mem q = s.mem q) ∧
    ∃ out n, Src C s'.mem d out ∧ n ≤ out.length ∧ out.length ≤ 33555456 ∧ w = nw n ∧ n ≤ 2 ^ 25 ∧ val (out.take n) = r

theorem LPost.big (hC : Region.Dom C) {R : Prop} {d w : W} {r : Nat} {s s' : St σ} (h : LPost C d r s w s') (hd : Dst C (off N) R d) (hb : BigC C s.mem N off L keep) : BigC C s'.mem N off L keep :=
  hb.frame' hC fun q hq hn => by
    have := bigOwn_range hq
    refine h.2.1 q (by omega) (by omega) fun c => ?_
    rcases hd.own with o | ⟨rfl, o⟩
    · omega
    · have := BLA_toNat (o := off N) (by omega); omega

/-- The limbs at `d` become a number. -/
theorem LPost.mk (hC : Region.Dom C) (hB : DomB C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {R : Prop} {d w : W} {r : Nat} {s s1 s2 : St σ} (h : LPost C d r s1 w s2) (hd : Dst C (off N) R d)
    (hb : BigC C s1.mem N off L keep) (hf : DropOk s.ffi relName) (e : s1.ffi = s.ffi) (o : ∀ q, ¬ SOwn q → s1.mem q = s.mem q) :
    wp (Nm.l_bg_mk C d w) (NPost C N off L keep r s) X s2 := by
  have hb2 := h.big hC hd hb
  obtain ⟨h1, h2, out, n, h3, h4, h5, rfl, h7, rfl⟩ := h
  refine (bg_mk_wp hC hB hX hb2 (by rw [h1, e]; exact hf) h3 h4 (by omega) hd.slot.al (hd.own.imp (fun q => ⟨q.1, by omega⟩) (·.1))).imp (fun w s' hw => ?_) fun _ _ _ x => x
  refine hw.at (by rw [h1, e]; exact .refl _) fun q q1 q2 => (h2 q ?_ ?_ ?_).trans (o q q2)
  · exact fun c => q2 (.inl (by omega))
  · exact fun c => q2 (.inr (.inl (by omega)))
  · intro c
    rcases hd.own with z | ⟨rfl, z⟩
    · exact q2 (.inr (.inl (by omega)))
    · have := BLA_toNat (o := off N) (by omega)
      exact q1 (.inl (.inr (.inr (.inr (by omega)))))

/-- What the limbs of a result are, for an array written apart from everything. -/
theorem TwoP.res {P : W → Nat → Prop} {s s1 s2 : St σ} {a b r : Nat} {pa pb d : W} {la lb out : List Nat} {n : Nat} (t : TwoP P C s s1 a b pa pb la lb) (e : s2.ffi = s1.ffi)
    (hA : Arr C s1.mem s2.mem d 33555456 out) (hl : out.length ≤ 33555456) (hn : n ≤ out.length) (h25 : n ≤ 2 ^ 25) (hv : val (out.take n) = r) : LPost C d r s (nw n) s2 :=
  ⟨e.trans t.ffi, fun q q1 _ q3 => (hA.same q (by omega)).trans (t.same q q1), out, n, hA.src, hn, hl, rfl, h25, hv⟩

/-- **`bg_add`** -/
theorem bg_add_wp (hC : Region.Dom C) (hB : DomB C) (hR : Ref X) {R : Prop} {s : St σ} (h : BigC C s.mem N off L keep)
    {x y d : W} {a b : Nat} (hx : ORep C s.mem N L R x a) (hy : ORep C s.mem N L R y b) (hd : Dst C (off N) R d) : wp (Nm.l_bg_add C x y d) (LPost C d (a + b) s) X s := by
  show wp (Nm.s_bg_add C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_add]
  refine wp_retS (wp_ldP (f := fun x => x.getD 1 0) hC hB h hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  have aa := (hd.ap _ _ t.pla).ov; have ab := (hd.ap _ _ t.plb).ov
  refine wp_ev (by exact t.na) (wp_ev (by exact t.nb) (wp_popS (wp_seqI (fun vs s' => s'.ffi = s1.ffi ∧ ∃ out, Arr C s1.mem s'.mem d 33555456 out ∧
    vs.getD 0 0 = nw out.length ∧ out.length ≤ 2 ^ 25 + 1 ∧ val out = a + b) ?_ ?_)))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have q : (nw lb.length).toNat ≤ (nw la.length).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q
      refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_ev (by exact t.rb) (wp_ev (by exact t.nb) ?_)))
      refine wp_call ((bg_add_raw_wp (s := s1.dec) hd.slot t.sa t.sb q (by omega) (.inl (by omega)) (by decide) t.a8 t.b8 aa ab).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s2 ⟨e1, out, hA, rfl, -, e3, e5, e4⟩
      exact wp_pure ⟨e1, out, hA.arr e5, rfl, by omega, by rw [e4, t.va, t.vb]⟩
    · have q : ¬ (nw lb.length).toNat ≤ (nw la.length).toNat := q
      rw [nwT (by omega), nwT (by omega)] at q
      refine wp_ev (by exact t.rb) (wp_ev (by exact t.nb) (wp_ev (by exact t.ra) (wp_ev (by exact t.na) ?_)))
      refine wp_call ((bg_add_raw_wp (s := s1.dec) hd.slot t.sb t.sa (by omega) (by omega) (.inl (by omega)) (by decide) t.b8 t.a8 ab aa).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s2 ⟨e1, out, hA, rfl, -, e3, e5, e4⟩
      exact wp_pure ⟨e1, out, hA.arr e5, rfl, by omega, by rw [e4, t.va, t.vb, Nat.add_comm]⟩
  · rintro vs s2 ⟨e1, out, hA, e2, e3, e4⟩
    rw [e2]
    refine wp_ite (fun _ => wp_throw (hR _)) fun z => wp_pure (t.res e1 hA (by omega) (Nat.le_refl _) ?_ (by rw [List.take_length]; exact e4))
    have z : ¬ (33554432 : W).toNat < (nw out.length).toNat := z
    rw [nwT (by omega), show (33554432 : W).toNat = 33554432 from rfl] at z; omega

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
  refine wp_popS (wp_ldP (R := False) (f := fun x => x.getD 2 0) hC hB h0 (.inl hx) (.inl hy) rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  refine wp_call ((bg_out_wp (R := False) (s := s1.dec) hC hB hD hB1).imp ?_ fun _ _ _ x => wp_throw x)
  rintro d s1' ⟨rfl, hd, -⟩
  have hle : lb.length ≤ la.length := by
    rcases Nat.lt_or_ge la.length lb.length with c | c
    · have := t.tb.len t.sa.lim c; rw [t.va, t.vb] at this; omega
    · exact c
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_ev (by exact t.rb) (wp_ev (by exact t.nb) (wp_popS ?_))))
  refine wp_call ((bg_sub_raw_wp (s := St.dec s1.dec) hd.slot t.sa t.sb hle (by omega) (by decide) t.a8 t.b8 (hd.ap _ _ t.pla).ov (hd.ap _ _ t.plb).ov
    (by rw [t.va, t.vb]; omega)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨g1, out, ⟨n, g2, rfl, -, g4⟩, hA, g5⟩
  have p : LPost C d (a - b) s0 (nw n) s2.dec := t.res (s2 := s2.dec) g1 (hA.arr (by omega)) (by omega) g2 (by omega) (by rw [g4, t.va, t.vb])
  exact wp_popS (wp_call ((p.mk (s := s) hC hB hX hd h0 hf e1 e2).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))

end

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_mk_wp
#print axioms ConPanqueque.Lift.Big.bg_from_u64_wp
#print axioms ConPanqueque.Lift.Big.bg_cmp_wp
#print axioms ConPanqueque.Lift.Big.bg_add_wp
#print axioms ConPanqueque.Lift.Big.bg_sub_wp
