import ConPanqueque.Lift.Checker.NmInit

/-!
# the start of the level store and of the big numbers

`lvl_init_wp`, `bg_init_wp`: from untouched table space their tables are empty and the counters have their first
values.
-/

namespace ConPanqueque.Lift

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact in
/-- A byte written: the word it lies in, and nothing else, changes; the byte reads back. -/
theorem st8_word (C : Ctx) (m : W → W) {a : W} (w : W) (hd : C.dom (align8 a) = true) :
    ∃ v, st8 C m a w = some (upd1 m (align8 a) v) ∧
      ld8 C (upd1 m (align8 a) v) a = some (BitVec.ofNat 64 (w.toNat % 256)) ∧
      (m (align8 a) = 0 → v.toNat = w.toNat % 256 * 256 ^ (a.toNat % 8)) := by
  refine ⟨panSetByteHOL a (BitVec.ofNat 64 (BitVec.ofNat 8 w.toNat).toNat) (m (align8 a)) false, ?_, ?_, fun h0 => ?_⟩
  · rw [st8_def]
    simp only [panMemStoreByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, ite_true, Option.map_some]
    congr 1
    funext c
    by_cases hc : c = align8 a <;> simp [hc, unwM, wrapM, upd1]
  · rw [ld8_eq, ite_eq_left hd, upd1_self, setByte_toNat a _ _ _ rfl]
    have hc := (m (align8 a)).isLt
    generalize (m (align8 a)).toNat = c at hc
    rw [show (BitVec.ofNat 64 (BitVec.ofNat 8 w.toNat).toNat).toNat = w.toNat % 256 by
      simp only [BitVec.toNat_ofNat]; omega]
    have : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
    generalize a.toNat % 8 = i at this
    congr 2
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reducePow, Nat.reduceMul] <;> omega
  · rw [setByte_toNat a _ _ _ rfl, h0, show (0 : W).toNat = 0 from rfl,
      show (BitVec.ofNat 64 (BitVec.ofNat 8 w.toNat).toNat).toNat = w.toNat % 256 by simp only [BitVec.toNat_ofNat]; omega]
    have : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
    generalize a.toNat % 8 = i at this
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reducePow, Nat.reduceMul] <;> omega

end ConPanqueque.Lift

namespace ConPanqueque.Lift.Start
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Checker ConPanqueque.Lift.Memo
open ConPanqueque.Lift.Stores (TABP TABB tabP)
open ConPanqueque.Lift.Region
open ConPanqueque.Lift.Vals (ld8_congr)

variable {σ : Type}

theorem Virgin.upd {m : W → W} {p a w : W} (h : Virgin m p) (h1 : a ≠ TABP) (h2 : a.toNat < p.toNat) :
    Virgin (upd1 m a w) p :=
  ⟨by unfold tabP; rw [upd1_ne _ _ (Ne.symm h1)]; exact h.ptr, fun b b1 b2 b3 =>
    (upd1_ne _ _ (ne_of_toNat (by omega))).trans (h.zero b b1 b2 b3)⟩

/-- A cell that belongs to no table is written. -/
theorem Made.upd {C : Ctx} (hG : Region.Dom C) {m0 : W → W} {f0 : HolFfiState σ} {p : W} {L : List NT} {s : St σ}
    (h : Made C m0 f0 p L s) {a w : W} (h1 : a ≠ TABP) (h2 : a.toNat < 68719484928) (h3 : 148176371712 ≤ p.toNat)
    (h4 : ∀ t ∈ L, t.Good ∧ ¬ (t.d.toNat ≤ a.toNat ∧ a.toNat < t.d.toNat + 64)) :
    Made C (upd1 m0 a w) f0 p L { s with mem := upd1 s.mem a w } where
  same := h.same
  virgin := h.virgin.upd h1 (by omega)
  fresh := fun t ht => (h.fresh t ht).frame hG (h4 t ht).1 fun b hb => upd1_ne _ _ (ne_of_toNat (by
    obtain ⟨⟨g1, g2, g3, g4, -⟩, g⟩ := h4 t ht
    omega))
  out := fun b b1 b2 => by
    show upd1 s.mem a w b = upd1 m0 a w b
    by_cases e : b = a
    · subst e; rw [upd1_self, upd1_self]
    · rw [upd1_ne _ _ e, upd1_ne _ _ e]; exact h.out b b1 b2
  base := fun t ht => by
    obtain ⟨-, g⟩ := h4 t ht
    exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans (h.base t ht)

/-! ### Levels -/

def nLV : NT := ⟨68719480832, 153545080832, 28, 4⟩
def nLL : NT := ⟨68719480896, 162135015424, 26, 3⟩
def nINST : NT := ⟨68719480960, 163208757248, 26, 4⟩
def nLVNF : NT := ⟨68719481984, 165356240896, 26, 4⟩
def nLINST : NT := ⟨68719481024, 167503724544, 26, 4⟩
def nLSINST : NT := ⟨68719481088, 169651208192, 26, 4⟩
def nLVEQ : NT := ⟨68719481152, 171798691840, 24, 4⟩

def lvlTabs : List NT := [nLVEQ, nLSINST, nLINST, nLVNF, nINST, nLL, nLV]

/-- The words `lvl_init` writes: seven cells, the word with the byte of level 1, the pointer, the descriptors. -/
def LvlOwn (a : W) : Prop :=
  a.toNat = 68719477760 ∨ a.toNat = 86973087752 ∨ a.toNat = 68719476752 ∨ a.toNat = 68719476760 ∨
    a.toNat = 68719476768 ∨ a.toNat = 68719476776 ∨ a.toNat = 68719477904 ∨ a.toNat = 68719476832 ∨
    (68719480832 ≤ a.toNat ∧ a.toNat < 68719481216) ∨ (68719481984 ≤ a.toNat ∧ a.toNat < 68719482048)

theorem lvlTabs_desc : ∀ t ∈ lvlTabs, t.Good ∧ ((68719480832 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719481216) ∨
    (68719481984 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719482048)) := by decide

structure LvlStart (C : Ctx) (m : W → W) : Prop where
  ss : m 68719477760 = 143881404416
  lvn : m 68719476752 = 1
  lln : m 68719476760 = 1
  llp : m 68719476768 = 1
  insn : m 68719476776 = 1
  lnfp : m 68719477904 = 149786984456
  zero : ld8 C m 86973087753 = some 2
  tabs : ∀ t ∈ lvlTabs, Fresh' C m t

/-- Reads a cell off a list of stores. -/
macro "upds" : tactic =>
  `(tactic| repeat (first | exact upd1_self _ _ _ | refine (upd1_ne _ _ (by decide)).trans ?_))

/-- **`lvl_init`**: the empty level store. -/
theorem lvl_init_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} (hC : Region.Dom C)
    (hD : C.dom 86973087752 = true) (hv : Virgin s.mem 153545080832) :
    wp (Nm.l_lvl_init C) (fun _ s' => SameF s.ffi s'.ffi ∧ LvlStart C s'.mem ∧ Virgin s'.mem 172335562752 ∧
      (∀ a, ¬ LvlOwn a → s'.mem a = s.mem a) ∧ (s.mem 86973087752 = 0 → s'.mem 86973087752 = 512)) X s := by
  have D : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → C.dom a = true := fun a a1 a2 a3 => hC.glob a a1 a2 (by omega)
  obtain ⟨v, e1, e2, e3⟩ := st8_word C (upd1 s.mem 68719477760 143881404416) (a := 86973087753) 2 hD
  have ea : align8 86973087753 = 86973087752 := by decide
  rw [ea] at e1 e2 e3
  show wp (Nm.s_lvl_init C).1 _ _ _
  dsimp only [Nm.s_lvl_init]
  refine wp_st64 (D _ (by decide) (by decide) (by decide)) (wp_upd e1 ?_)
  refine wp_st64 (D _ (by decide) (by decide) (by decide)) (wp_st64 (D _ (by decide) (by decide) (by decide))
    (wp_st64 (D _ (by decide) (by decide) (by decide)) (wp_st64 (D _ (by decide) (by decide) (by decide)) ?_)))
  dsimp only
  generalize hM : upd1 (upd1 (upd1 (upd1 (upd1 (upd1 s.mem 68719477760 143881404416) 86973087752 v) 68719476752 1)
    68719476760 1) 68719476768 1) 68719476776 1 = M
  have hvM : Virgin M 153545080832 := by
    subst hM
    exact ((((((hv.upd (by decide) (by decide)).upd (by decide) (by decide)).upd (by decide) (by decide)).upd
      (by decide) (by decide)).upd (by decide) (by decide)).upd (by decide) (by decide))
  have q1 : M 68719477760 = 143881404416 := by subst hM; upds
  have q2 : M 68719476752 = 1 := by subst hM; upds
  have q3 : M 68719476760 = 1 := by subst hM; upds
  have q4 : M 68719476768 = 1 := by subst hM; upds
  have q5 : M 68719476776 = 1 := by subst hM; upds
  have q6 : ld8 C M 86973087753 = some 2 := by
    refine Eq.trans ?_ e2
    refine ld8_congr ?_
    rw [ea]; subst hM
    iterate 4 refine (upd1_ne _ _ (by decide)).trans ?_
    rfl
  have q8 : s.mem 86973087752 = 0 → M 86973087752 = 512 := fun h => by
    have hv : v = 512 := BitVec.eq_of_toNat_eq (e3 ((upd1_ne _ _ (by decide)).trans h))
    subst hM
    iterate 4 refine (upd1_ne _ _ (by decide)).trans ?_
    rw [upd1_self]; exact hv
  have q7 : ∀ a, ¬ LvlOwn a → M a = s.mem a := fun a ha => by
    simp only [LvlOwn, not_or] at ha
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := ha
    subst hM
    exact (upd1_ne _ _ (ne_of_toNat a6)).trans ((upd1_ne _ _ (ne_of_toNat a5)).trans ((upd1_ne _ _ (ne_of_toNat a4)).trans
      ((upd1_ne _ _ (ne_of_toNat a3)).trans ((upd1_ne _ _ (ne_of_toNat a2)).trans (upd1_ne _ _ (ne_of_toNat a1))))))
  clear hM e1 e2 e3
  refine wp_retS ?_
  have h0 : Made C M s.ffi nLV.p [] ⟨M, s.clock, s.ffi⟩ :=
    ⟨SameF.refl _, hvM, (fun _ h => nomatch h), (fun _ _ _ => rfl), fun _ h => nomatch h⟩
  refine h0.new hC nLV 12 nLL.p (by decide) fun s1 h1 => ?_
  refine h1.new hC nLL 12 nINST.p (by decide) fun s2 h2 => ?_
  refine h2.new hC nINST 12 nLVNF.p (by decide) fun s3 h3 => ?_
  refine wp_st64 (D _ (by decide) (by decide) (by decide)) ?_
  have h3 := h3.upd hC (a := 68719477904) (w := 149786984448 + 8) (by decide) (by decide) (by decide) (by decide)
  refine h3.new hC nLVNF 10 nLINST.p (by decide) fun s4 h4 => ?_
  refine h4.new hC nLINST 12 nLSINST.p (by decide) fun s5 h5 => ?_
  refine h5.new hC nLSINST 12 nLVEQ.p (by decide) fun s6 h6 => ?_
  refine h6.new hC nLVEQ 10 172335562752 (by decide) fun s7 h7 => ?_
  clear h0 h1 h2 h3 h4 h5 h6
  have h7 : Made C (upd1 M 68719477904 (149786984448 + 8)) s.ffi 172335562752 lvlTabs s7 := h7
  have o : ∀ a : W, a.toNat ≠ 68719476832 → ¬ (68719480832 ≤ a.toNat ∧ a.toNat < 68719481216) →
      ¬ (68719481984 ≤ a.toNat ∧ a.toNat < 68719482048) → s7.mem a = upd1 M 68719477904 (149786984448 + 8) a :=
    fun a a1 a2 a3 => h7.out a (ne_of_toNat a1) fun t ht q => by
      obtain ⟨-, g⟩ := lvlTabs_desc t ht; omega
  have o' : ∀ a : W, a.toNat ≠ 68719477904 → a.toNat ≠ 68719476832 → ¬ (68719480832 ≤ a.toNat ∧ a.toNat < 68719481216) →
      ¬ (68719481984 ≤ a.toNat ∧ a.toNat < 68719482048) → s7.mem a = M a :=
    fun a a0 a1 a2 a3 => (o a a1 a2 a3).trans (upd1_ne _ _ (ne_of_toNat a0))
  refine wp_pure ⟨h7.same, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h7.fresh⟩, h7.virgin, fun a ha => ?_, fun h => (o' _ (by decide) (by decide) (by decide) (by decide)).trans (q8 h)⟩
  · exact (o' _ (by decide) (by decide) (by decide) (by decide)).trans q1
  · exact (o' _ (by decide) (by decide) (by decide) (by decide)).trans q2
  · exact (o' _ (by decide) (by decide) (by decide) (by decide)).trans q3
  · exact (o' _ (by decide) (by decide) (by decide) (by decide)).trans q4
  · exact (o' _ (by decide) (by decide) (by decide) (by decide)).trans q5
  · exact (o _ (by decide) (by decide) (by decide)).trans (upd1_self _ _ _)
  · refine (ld8_congr ?_).trans q6
    rw [ea]; exact o' _ (by decide) (by decide) (by decide) (by decide)
  · have ha' := ha
    simp only [LvlOwn, not_or] at ha'
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ha'
    exact (o' a a7 a8 a9 a10).trans (q7 a ha)

/-! ### Big numbers -/

def nBIG : NT := ⟨68719482048, 172335562752, 24, 3⟩

/-- **`bg_init`**: no big number, whatever names later ones will get. -/
theorem bg_init_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} (hC : Region.Dom C)
    (hv : Virgin s.mem 172335562752) :
    wp (Nm.l_bg_init C) (fun _ s' => SameF s.ffi s'.ffi ∧ s'.mem 68719478032 = 1 ∧ s'.mem 68719478040 = 0 ∧
      T8.Set8 C s'.mem Big.aB Big.pB 24 (fun _ => False) 0 ∧ Virgin s'.mem 172603998208 ∧
      ∀ a : W, a.toNat ≠ 68719478032 → a.toNat ≠ 68719478040 → a.toNat ≠ 68719476832 →
        ¬ (68719482048 ≤ a.toNat ∧ a.toNat < 68719482112) → s'.mem a = s.mem a) X s := by
  have D : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → C.dom a = true := fun a a1 a2 a3 => hC.glob a a1 a2 (by omega)
  show wp (Nm.s_bg_init C).1 _ _ _
  dsimp only [Nm.s_bg_init]
  refine wp_st64 (D _ (by decide) (by decide) (by decide)) (wp_st64 (D _ (by decide) (by decide) (by decide)) ?_)
  dsimp only
  have h0 : Made C (upd1 (upd1 s.mem 68719478032 1) 68719478040 0) s.ffi nBIG.p []
      ⟨upd1 (upd1 s.mem 68719478032 1) 68719478040 0, s.clock, s.ffi⟩ :=
    ⟨SameF.refl _, (hv.upd (by decide) (by decide)).upd (by decide) (by decide), (fun _ h => nomatch h), (fun _ _ _ => rfl), fun _ h => nomatch h⟩
  refine wp_retS (h0.new hC nBIG 10 172603998208 (by decide) fun s1 h1 => ?_)
  have o : ∀ a : W, a.toNat ≠ 68719476832 → ¬ (68719482048 ≤ a.toNat ∧ a.toNat < 68719482112) →
      s1.mem a = upd1 (upd1 s.mem 68719478032 1) 68719478040 0 a := fun a a1 a2 =>
    h1.out a (ne_of_toNat a1) fun t ht q => by
      obtain rfl := List.mem_singleton.mp ht
      have e : nBIG.d.toNat = 68719482048 := rfl
      rw [e] at q; omega
  refine wp_pure ⟨h1.same, ?_, ?_, h1.fresh nBIG List.mem_cons_self, h1.virgin, fun a a1 a2 a3 a4 => ?_⟩
  · exact (o _ (by decide) (by decide)).trans ((upd1_ne _ _ (by decide)).trans (upd1_self _ _ _))
  · exact (o _ (by decide) (by decide)).trans (upd1_self _ _ _)
  · exact (o a a3 a4).trans ((upd1_ne _ _ (ne_of_toNat a2)).trans (upd1_ne _ _ (ne_of_toNat a1)))

/-- The empty store of big numbers is what `region_reset` keeps. -/
theorem kept_start {C : Ctx} {m : W → W} (h1 : m 68719478032 = 1) (h2 : m 68719478040 = 0) (h3 : m 68719478152 = 0)
    (h : T8.Set8 C m Big.aB Big.pB 24 (fun _ => False) 0) :
    Big.Kept C (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 (fun _ => none) m := by
  refine ⟨1, by decide, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  exact {
    n0 := by decide
    n1 := by decide
    bgn := h1
    lp := h2
    kp := h3
    kn := by decide
    off1 := rfl
    step := fun i a b => by omega
    pool := by decide
    hlt := fun i a b => by omega
    r0 := fun i a b => by omega
    r1 := fun i a b => by omega
    tab := by
      obtain ⟨ib, b, nb, bits, slots, r1, r2, r3, r4⟩ := h
      exact ⟨ib, b, nb, bits, slots, r1, r2, r3, fun x => ⟨fun ⟨i, a, b, _⟩ => by omega, fun q => ((r4 x).mpr q).elim⟩⟩ }

end ConPanqueque.Lift.Start

#print axioms ConPanqueque.Lift.Start.lvl_init_wp
#print axioms ConPanqueque.Lift.Start.bg_init_wp
#print axioms ConPanqueque.Lift.Start.kept_start
