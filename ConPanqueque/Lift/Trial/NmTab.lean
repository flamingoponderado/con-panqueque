import ConPanqueque.Lift.Trial.NmHash

/-!
# Trial: the table of the names

Name `i` has the prefix `(K i).1` and the component `(K i).2`; `A i` is where its bytes are, or its number.  **`fe_name_intern_wp`**.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Big (home_bw or_bw bw bw_toNat)
open ConPanqueque.Lift.Blob (bw_pair)
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat pair_hi pair_lo pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

def aN : W := 68719482880
def pN : W := 172603998208

/-- The row of name `i`. -/
def nmr (i : Nat) : W := 115964116992 + nw i <<< (4 : Nat)

theorem nmr_nat {i : Nat} (h : i ≤ 2 ^ 27) : (nmr i).toNat = 115964116992 + 16 * i ∧ (nmr i + 8).toNat = 115964116992 + 16 * i + 8 := by
  have e : (nmr i).toNat = 115964116992 + 16 * i := by
    unfold nmr; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw64 (by omega), show (115964116992 : W).toNat = 115964116992 from rfl]; omega
  exact ⟨e, by rw [BitVec.toNat_add, e, show (8 : W).toNat = 8 from rfl]; omega⟩

/-- The index: the set `P` of `n` words.  Its limit is its own, so `T8.Rep` is said of the memory with another limit. -/
def IxN (C : Ctx) (m : W → W) (P : W → Prop) (n : Nat) : Prop :=
  ∃ ib b nb bits slots L, T8.Rep C (upd1 m (aN + 32) (BitVec.ofNat 64 (2 ^ (bits - 1)))) aN pN 28 ib b nb bits slots ∧ m (aN + 32) = BitVec.ofNat 64 L ∧ OA.load slots ≤ L ∧ L ≤ 3 * 2 ^ (bits - 2) ∧
    n = OA.load slots ∧ ∀ x, P x ↔ ∃ j : Nat, slots[j]? = some (some x)

/-- Where a component is, or what it is. -/
def CmpAt (m : W → W) (e : Nat) (A : Nat) : Cmpt → Prop
  | .str l => l.length ≤ 1073741824 ∧ 118111600640 ≤ A ∧ A + l.length ≤ e ∧ Ats (Bt m (nw A)) 0 l
  | .num v => A = v ∧ v < 2 ^ 48

/-- **The names `1 .. nn - 1`**; the pool of their bytes is filled up to `e`. -/
structure NmT (C : Ctx) (m : W → W) (nn : Nat) (K : Nat → Nat × Cmpt) (A : Nat → Nat) (e : Nat) : Prop where
  n0 : 1 ≤ nn
  n1 : nn ≤ 2 ^ 27
  cn : m 68719476784 = nw nn
  pf : m 68719483416 = nw e
  e0 : 118111600640 ≤ e
  e1 : e % 8 = 0
  e2 : e ≤ 119185342464
  w0 : ∀ i, 1 ≤ i → i < nn → m (nmr i) = nmW0 (K i).1 (K i).2
  w1 : ∀ i, 1 ≤ i → i < nn → m (nmr i + 8) &&& 281474976710655 = nw (A i)
  pr : ∀ i, 1 ≤ i → i < nn → (K i).1 < i
  at_ : ∀ i, 1 ≤ i → i < nn → CmpAt m e (A i) (K i).2
  dis : ∀ i j, 1 ≤ i → i < nn → 1 ≤ j → j < nn → K i = K j → i = j
  tab : IxN C m (fun x => ∃ i, 1 ≤ i ∧ i < nn ∧ x = bw (nhash (K i).1 (K i).2).toNat i) (nn - 1)
  al : ∀ i, 1 ≤ i → i < nn → ∀ l, (K i).2 = .str l → A i % 8 = 0

/-- The words of the names. -/
def NmOwn (q : W) : Prop := q.toNat = 68719476784 ∨ q.toNat = 68719483416 ∨ T8.Own aN pN 28 q ∨ (115964116992 ≤ q.toNat ∧ q.toNat < 119185342464)

theorem layN (hA : DomAll C) : T8.Lay C aN pN 28 := by
  have e1 : aN.toNat = 68719482880 := rfl
  have e2 : pN.toNat = 172603998208 := rfl
  exact ⟨by decide, by decide, by decide, fun a a1 a2 a3 => hA a a1 (by omega) (by omega), by decide, by decide, fun a a1 a2 a3 => hA a a1 (by omega) (by omega), by unfold Memo.Apart; decide⟩

theorem ownN {a : W} (h : T8.Own aN pN 28 a) : (68719482880 ≤ a.toNat ∧ a.toNat < 68719482944) ∨ (172603998208 ≤ a.toNat ∧ a.toNat < 176898965504) := by
  have e1 : aN.toNat = 68719482880 := rfl
  have e2 : pN.toNat = 172603998208 := rfl
  unfold T8.Own at h; omega

section
variable {m m' : W → W} {nn e : Nat} {K : Nat → Nat × Cmpt} {A : Nat → Nat}

theorem IxN.frame (hA : DomAll C) {P : W → Prop} {n : Nat} (h : IxN C m P n) (o : ∀ q, T8.Own aN pN 28 q → m' q = m q) : IxN C m' P n := by
  obtain ⟨ib, b, nb, bits, slots, L, r1, r2, r3⟩ := h
  refine ⟨ib, b, nb, bits, slots, L, r1.frame (layN hA) fun q hq => ?_, (o _ (.inl (by decide))).trans r2, r3⟩
  by_cases c : q = aN + 32
  · rw [c, upd1_self, upd1_self]
  · rw [upd1_ne _ _ c, upd1_ne _ _ c]; exact o q hq

/-- Bytes that stay. -/
theorem ats_move {a : Nat} {l : List UInt8} (ha : a + l.length < 2 ^ 64) (h : Ats (Bt m (nw a)) 0 l) (o : ∀ q : W, a ≤ q.toNat + 7 → q.toNat < a + l.length → m' q = m q) : Ats (Bt m' (nw a)) 0 l := fun i hi => by
  have := h i hi
  rw [← this]
  have e1 := off_nat (p := nw a) (k := 0 + i) (by rw [nw64 (by omega)]; omega)
  rw [nw64 (by omega)] at e1
  have e2 := align8_toNat (nw a + nw (0 + i))
  show byt _ _ = byt _ _
  unfold byt
  rw [o _ (by omega) (by omega)]

theorem CmpAt.move {a e' : Nat} {c : Cmpt} (h : CmpAt m e a c) (he : e ≤ e') (h2 : e ≤ 119185342464) (o : ∀ q : W, 118111600640 ≤ q.toNat + 7 → q.toNat < e → m' q = m q) : CmpAt m' e' a c := by
  cases c with
  | num v => exact h
  | str l =>
    obtain ⟨h1, h2', h3, h4⟩ := h
    exact ⟨h1, h2', by omega, ats_move (by omega) h4 fun q q1 q2 => o q (by omega) (by omega)⟩

/-- Nothing of the names changes but the index. -/
theorem NmT.move (h : NmT C m nn K A e) (o : ∀ q, NmOwn q → ¬ T8.Own aN pN 28 q → m' q = m q)
    (ht : IxN C m' (fun x => ∃ i, 1 ≤ i ∧ i < nn ∧ x = bw (nhash (K i).1 (K i).2).toNat i) (nn - 1)) : NmT C m' nn K A e := by
  have h1 := h.n1; have h2 := h.e2
  have pn : ∀ q : W, 115964116992 ≤ q.toNat → q.toNat < 119185342464 → m' q = m q := fun q q1 q2 => o q (.inr (.inr (.inr ⟨q1, q2⟩))) fun c => by have := ownN c; omega
  refine ⟨h.n0, h.n1, (o _ (.inl rfl) fun c => absurd (ownN c) (by decide)).trans h.cn, (o _ (.inr (.inl rfl)) fun c => absurd (ownN c) (by decide)).trans h.pf, h.e0, h.e1, h.e2,
    fun i i0 i1 => ?_, fun i i0 i1 => ?_, h.pr, fun i i0 i1 => (h.at_ i i0 i1).move (Nat.le_refl _) h.e2 fun q q1 q2 => pn q (by omega) (by omega), h.dis, ht, h.al⟩
  · have := nmr_nat (i := i) (by omega); exact (pn _ (by omega) (by omega)).trans (h.w0 i i0 i1)
  · have := nmr_nat (i := i) (by omega); rw [pn _ (by omega) (by omega)]; exact h.w1 i i0 i1

theorem NmT.frame (hA : DomAll C) (h : NmT C m nn K A e) (o : ∀ q, NmOwn q → m' q = m q) : NmT C m' nn K A e :=
  h.move (fun q q1 _ => o q q1) (h.tab.frame hA fun q hq => o q (.inr (.inr (.inl hq))))
end

/-! ### The rows -/

theorem nmW0_nat {pre : Nat} {c : Cmpt} (h : pre < 2 ^ 32) (hc : ∀ l, c = .str l → l.length < 2 ^ 32) : (nmW0 pre c).toNat = pre + 2 ^ 32 * c.lenW.toNat := by
  have e : nmW0 pre c = pair c.lenW (nw pre) := BitVec.or_comm _ _
  have hl : c.lenW.toNat < 2 ^ 32 := by
    cases c with
    | num v => show (4294967295 : W).toNat < 2 ^ 32; decide
    | str l => have := hc l rfl; show (nw l.length).toNat < _; rw [nw64 (by omega)]; exact this
  rw [e, pair_toNat hl (by rw [nw64 (by omega)]; exact h), nw64 (by omega)]; omega

theorem nmW0_inj {p p' : Nat} {c c' : Cmpt} (h : p < 2 ^ 32) (h' : p' < 2 ^ 32) (hc : ∀ l, c = .str l → l.length < 2 ^ 32) (hc' : ∀ l, c' = .str l → l.length < 2 ^ 32) (e : nmW0 p c = nmW0 p' c') : p = p' ∧ c.lenW = c'.lenW := by
  have := congrArg BitVec.toNat e
  rw [nmW0_nat h hc, nmW0_nat h' hc'] at this
  exact ⟨by omega, BitVec.eq_of_toNat_eq (by omega)⟩

theorem ats_inj {B : Nat → Nat} {d : Nat} {l l' : List UInt8} (h : Ats B d l) (h' : Ats B d l') (e : l.length = l'.length) : l = l' :=
  List.ext_getElem e fun i h1 h2 => UInt8.toNat_inj.mp ((h i h1).symm.trans (h' i h2))

/-! ### The comparison -/

theorem lb_ext {l l' : List UInt8} (e : l.length = l'.length) (h : ∀ k, k < l.length → lb l k = lb l' k) : l = l' :=
  List.ext_getElem e fun i h1 h2 => UInt8.toNat_inj.mp (by have := h i h1; rwa [lb_in h1, lb_in h2] at this)

theorem wp_cmpB {s : St σ} {p q : W} {l l' : List UInt8} (h : ∀ k, k < l.length → ld8 C s.mem (p + nw k) = some (nw (lb l k))) (h' : ∀ k, k < l.length → ld8 C s.mem (q + nw k) = some (nw (lb l' k)))
    (hl : l.length = l'.length) (h32 : l.length < 2 ^ 32) {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → W → List W) (f0 : W)
    (hc : ∀ j a s, cond (loc j a) s = some (if j < nw l.length then 1 else 0)) {k : List W → PM σ SR}
    (hb : ∀ j a, body (loc j a) = PM.ev (fun s => ld8 C s.mem (p + j)) fun v => PM.ev (fun s => ld8 C s.mem (q + j)) fun w =>
        PM.seqS (if v ≠ w then PM.pure (.brk (loc j 0)) else PM.pure (.norm (loc j a))) k)
    (hk : ∀ j a, k (loc j a) = PM.pure (.norm (loc (j + 1) a))) {Q : SR → St σ → Prop}
    (heq : l = l' → ∀ j c, Q (.norm (loc j f0)) ⟨s.mem, c, s.ffi⟩) (hne : l ≠ l' → ∀ j c, Q (.norm (loc j 0)) ⟨s.mem, c, s.ffi⟩) :
    wp (PM.while cond body (loc 0 f0)) Q X s := by
  refine wp_while (fun vs s' => ∃ j, j ≤ l.length ∧ vs = loc (nw j) f0 ∧ (∀ i, i < j → lb l i = lb l' i) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨0, Nat.zero_le _, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), rfl, rfl⟩
  rintro _ ⟨m1, k1, f1⟩ ⟨j, hj, rfl, ht, m2, f2⟩
  dsimp only at m2 f2
  subst m2 f2
  refine ⟨if j < l.length then 1 else 0, by rw [hc]; simp only [nw_lt (a := j) (b := l.length) (by omega) (by omega)], fun y => ?_, fun y => ?_⟩
  · have : ¬ j < l.length := fun z => by rw [ite_eq_left z] at y; exact absurd y (by decide)
    exact heq (lb_ext hl fun k hk => ht k (by omega)) _ _
  have jl : j < l.length := Decidable.not_not.mp fun z => y (ite_eq_right z)
  rw [hb]
  refine wp_ev (h j jl) (wp_ev (h' j jl) (wp_seqS (wp_ite (fun n => ?_) fun n => ?_)))
  · exact wp_pure (hne (fun el => n (by rw [el])) _ _)
  · have e := nw_inj (by have := lb_lt l j; omega) (by have := lb_lt l' j; omega) (Decidable.not_not.mp n)
    refine wp_pure ?_
    show wp (k (loc (nw j) f0)) _ _ _
    rw [hk]
    exact wp_pure ⟨j + 1, jl, by rw [show nw j + 1 = nw (j + 1) from (BitVec.ofNat_add j 1).symm], fun i hi => by
      by_cases c : i = j
      · rw [c]; exact e
      · exact ht i (by omega), rfl, rfl⟩

/-! ### The interning -/

/-- What an interning leaves as it was. -/
structure NmF (s s' : St σ) (nn : Nat) : Prop where
  ffi : SameF s.ffi s'.ffi
  same : ∀ q, ¬ NmOwn q → s'.mem q = s.mem q
  rows : ∀ i, i < nn → s'.mem (nmr i + 8) = s.mem (nmr i + 8)

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.NmT.frame
#print axioms ConPanqueque.Lift.Txt.nmW0_inj
#print axioms ConPanqueque.Lift.Txt.wp_cmpB
