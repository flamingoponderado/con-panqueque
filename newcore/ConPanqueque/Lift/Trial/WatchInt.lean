import ConPanqueque.Lift.Trial.WatchIni

/-!
# Trial: the watched names are interned (`fe_wintern_wp`)
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The id of row `i` in the list of the watched names. -/
def widA (i : Nat) : W := 300647776256 + nw i <<< (2 : Nat)

theorem widA_nat {i : Nat} (h : i < 2 ^ 20) : (widA i).toNat = 300647776256 + 4 * i := by
  unfold widA
  rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (300647776256 : W).toNat = 300647776256 from rfl]; omega

/-- What the interning of the watched names writes. -/
def WnW (q : W) : Prop := NmOwn q ∨ CellW q ∨ (300647776256 ≤ q.toNat ∧ q.toNat < 300647776576)

/-- **The first `j` watched names have the ids `1 .. j`.** -/
structure WnI (C : Ctx) (m0 : W → W) (φ : HolFfiState σ) (j : Nat) (s : St σ) : Prop where
  tab : ∃ A e, NmT C s.mem (j + 1) Kw A e
  wt : WtT s.mem
  cnt : s.mem 68719483488 = nw 78
  ids : ∀ i, 1 ≤ i → i ≤ j → ld32 C s.mem (widA i) = some (nw i)
  cell : ∀ i r, i < j → WL[i]? = some r → s.mem r.cell = nw (i + 1)
  wat : ∀ i, 1 ≤ i → i ≤ j → s.mem (nmr i + 8) >>> (48 : Nat) = nw i
  same : ∀ q, ¬ WnW q → s.mem q = m0 q
  ffi : SameF φ s.ffi

theorem own_cell {q : W} (h : NmOwn q) : ¬ CellW q ∧ ¬ (300647776256 ≤ q.toNat ∧ q.toNat < 300647776576) ∧ ¬ (136367308800 ≤ q.toNat ∧ q.toNat < 136367312640) ∧ q.toNat ≠ 68719483488 := by
  unfold NmOwn at h
  unfold CellW
  rcases h with h | h | h | h
  · omega
  · omega
  · have := ownN h; omega
  · omega

/-- A mark in the high bits of a name's row. -/
theorem NmT.mark (hA : DomAll C) {m : W → W} {nn e : Nat} {K : Nat → Nat × Cmpt} {A : Nat → Nat} (h : NmT C m nn K A e) {i : Nat} (hi : i < nn) {v : W} (hv : v &&& 281474976710655 = m (nmr i + 8) &&& 281474976710655) : NmT C (upd1 m (nmr i + 8) v) nn K A e := by
  have h1 := h.n1; have h2 := h.e2
  obtain ⟨n0, n1⟩ := nmr_nat (i := i) (by omega)
  have o : ∀ q : W, q.toNat ≠ 115964116992 + 16 * i + 8 → upd1 m (nmr i + 8) v q = m q := fun q hq => upd1_ne _ _ (ne_of_toNat (by omega))
  refine ⟨h.n0, h.n1, (o _ (by rw [show (68719476784 : W).toNat = 68719476784 from rfl]; omega)).trans h.cn, (o _ (by rw [show (68719483416 : W).toNat = 68719483416 from rfl]; omega)).trans h.pf, h.e0, h.e1, h.e2,
    fun k k0 k1 => ?_, fun k k0 k1 => ?_, h.pr, fun k k0 k1 => (h.at_ k k0 k1).move (Nat.le_refl _) h.e2 fun q q1 q2 => o q (by omega), h.dis, h.tab.frame hA fun q hq => o q (by have := ownN hq; omega), h.al⟩
  · have := nmr_nat (i := k) (by omega); exact (o _ (by omega)).trans (h.w0 k k0 k1)
  · by_cases c : k = i
    · subst c; rw [upd1_self, hv]; exact h.w1 k k0 k1
    · have := nmr_nat (i := k) (by omega); rw [o _ (by omega)]; exact h.w1 k k0 k1

/-- The bytes of a row's component stand in the row. -/
theorem wt_src (hA : DomAll C) {m : W → W} (h : WtT m) {j : Nat} {r : WE} (hr : WL[j]? = some r) : SrcB C m (wtA (j + 1) + 16) r.by := by
  have hj : j < 78 := (List.getElem?_eq_some_iff.mp hr).1
  have b2 := wtA_off (k := j + 1) (c := 16) (o := 16) (by omega) rfl (by omega)
  have b3 := wtA_off (k := j + 1) (c := 24) (o := 24) (by omega) rfl (by omega)
  obtain ⟨r', r1, -, r3, -⟩ := wl_at hj
  obtain rfl : r' = r := Option.some.inj (r1.symm.trans hr)
  have hl : r'.by.length = r'.len := by unfold WE.by; rw [List.length_map, List.length_range]
  obtain ⟨-, -, a3, a4, -⟩ := h j r' hr
  refine ⟨RdOk.ofA hA (by omega) (by omega), fun i hi => ?_⟩
  have e1 := off_nat (p := wtA (j + 1) + 16) (k := 0 + i) (by omega)
  have ei : r'.by[i] = UInt8.ofNat (if i < 8 then r'.w0.toNat / 256 ^ i % 256 else r'.w1.toNat / 256 ^ (i - 8) % 256) := by
    simp only [WE.by, List.getElem_map, List.getElem_range]
  rw [ei]
  show byt _ _ = _
  unfold byt
  by_cases c : i < 8
  · rw [show align8 (wtA (j + 1) + 16 + nw (0 + i)) = wtA (j + 1) + 16 from BitVec.eq_of_toNat_eq (by rw [align8_toNat, e1]; omega), e1, show ((wtA (j + 1) + 16).toNat + (0 + i)) % 8 = i by omega, a3, ite_eq_left c]
    exact (UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))).symm
  · rw [show align8 (wtA (j + 1) + 16 + nw (0 + i)) = wtA (j + 1) + 24 from BitVec.eq_of_toNat_eq (by rw [align8_toNat, e1]; omega), e1, show ((wtA (j + 1) + 16).toNat + (0 + i)) % 8 = i - 8 by omega, a4, ite_eq_right c]
    exact (UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))).symm

theorem Kw_at {j : Nat} {r : WE} (hr : WL[j]? = some r) : Kw (j + 1) = (r.pw, .str r.by) := by unfold Kw; rw [Nat.add_sub_cancel, hr]

theorem Kw_ne {i j : Nat} (hi : i < 78) (hj : j < 78) (hne : i ≠ j) : Kw (i + 1) ≠ Kw (j + 1) := by
  obtain ⟨r, h⟩ : ∃ q, WL[i]? = some q := ⟨_, List.getElem?_eq_getElem (by rw [wl_len]; omega)⟩
  obtain ⟨r', h'⟩ : ∃ q, WL[j]? = some q := ⟨_, List.getElem?_eq_getElem (by rw [wl_len]; omega)⟩
  rw [Kw_at h, Kw_at h']
  intro e
  have e1 : r.pw = r'.pw := congrArg Prod.fst e
  have e2 : r.by = r'.by := Cmpt.str.inj (congrArg Prod.snd e)
  have w := List.all_eq_true.1 wl_win r (List.mem_of_getElem? h)
  have w' := List.all_eq_true.1 wl_win r' (List.mem_of_getElem? h')
  simp only [Bool.and_eq_true, decide_eq_true_eq] at w w'
  exact (wl_ne hi hj hne h h').2 ⟨e1, by rw [← w.1.2, ← w'.1.2, e2], by rw [w.1.1.1, w'.1.1.1, e2], by rw [w.1.1.2, w'.1.1.2, e2]⟩

theorem mark_low (x y : W) : (x ||| y <<< (48 : Nat)) &&& 281474976710655 = x &&& 281474976710655 := by
  have e : y <<< (48 : Nat) &&& 281474976710655 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [msk_nat (y <<< (48 : Nat)) 0 48 rfl, shl_nat, show (0 : W).toNat = 0 from rfl]; omega
  rw [BitVec.and_comm, BitVec.and_or_distrib_left, BitVec.and_comm 281474976710655 (y <<< (48 : Nat)), e, show (281474976710655 &&& x ||| 0 : W) = 281474976710655 &&& x from BitVec.or_zero, BitVec.and_comm]

/-- **After the watch of the new name** the invariant holds for one more. -/
theorem WnI.next (hA : DomAll C) {m0 : W → W} {φ : HolFfiState σ} {j : Nat} {s s1 s2 : St σ} (h : WnI C m0 φ j s) {r : WE} (hr : WL[j]? = some r) {a e : Nat} {A : Nat → Nat} (hF : NmF s s1 (j + 1)) (hT : NmT C s1.mem (j + 1 + 1) Kw A e)
    (ha : s1.mem (nmr (j + 1) + 8) = nw a) (h48 : a < 2 ^ 48) (hm : s2.mem = upd1 (upd1 s1.mem (nmr (j + 1) + 8) (s1.mem (nmr (j + 1) + 8) ||| nw (j + 1) <<< (48 : Nat))) r.cell (nw (j + 1))) (hf : s2.ffi = s1.ffi) :
    ∃ m3, st32 C s2.mem (widA (j + 1)) (nw (j + 1)) = some m3 ∧ ∀ c, WnI C m0 φ (j + 1) (⟨m3, c, s2.ffi⟩ : St σ) := by
  have hj : j < 78 := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨hcell, hc8⟩ := wl_cell r (List.mem_of_getElem? hr)
  have w := widA_nat (i := j + 1) (by omega)
  have wa := align8_toNat (widA (j + 1))
  obtain ⟨m3, g1, g2, g3, g4⟩ := st32_frame (C := C) (m := s2.mem) (a := widA (j + 1)) (nw (j + 1)) (by omega) (hA _ (by omega) (by omega) (by omega))
  obtain ⟨n0, n1⟩ := nmr_nat (i := j + 1) (by omega)
  have hcu := hcell
  unfold CellW at hcu
  -- the memory outside of the three words
  have out : ∀ q : W, q.toNat ≠ 115964116992 + 16 * (j + 1) + 8 → q.toNat ≠ r.cell.toNat → ¬ (300647776256 ≤ q.toNat ∧ q.toNat < 300647776576) → m3 q = s1.mem q := fun q q1 q2 q3 => by
    rw [g4 q (ne_of_toNat (by omega)), hm, upd1_ne _ _ (ne_of_toNat q2), upd1_ne _ _ (ne_of_toNat (by omega))]
  have old : ∀ q : W, ¬ NmOwn q → q.toNat ≠ r.cell.toNat → ¬ (300647776256 ≤ q.toNat ∧ q.toNat < 300647776576) → m3 q = s.mem q := fun q q1 q2 q3 =>
    (out q (fun c => q1 (.inr (.inr (.inr (by omega))))) q2 q3).trans (hF.same q q1)
  have mk : m3 (nmr (j + 1) + 8) = nw a ||| nw (j + 1) <<< (48 : Nat) := by
    rw [g4 _ (ne_of_toNat (by omega)), hm, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self, ha]
  have ea := nw64 (k := a) (by omega)
  refine ⟨m3, g1, fun c => ⟨⟨A, e, ?_⟩, ?_, ?_, fun i i1 i2 => ?_, fun i q i1 i2 => ?_, fun i i1 i2 => ?_, fun q hq => ?_, ?_⟩⟩
  · have t := NmT.mark hA hT (i := j + 1) (by omega) (v := s1.mem (nmr (j + 1) + 8) ||| nw (j + 1) <<< (48 : Nat)) (mark_low _ _)
    refine t.frame hA fun q hq => ?_
    obtain ⟨c1, c2, -⟩ := own_cell hq
    show m3 q = _
    rw [g4 q (ne_of_toNat (by omega)), hm, upd1_ne _ _ (ne_of_toNat fun x => c1 (by unfold CellW; rw [x]; exact hcu))]
  · exact h.wt.frame fun q q1 q2 => old q (fun x => (own_cell x).2.2.1 ⟨q1, q2⟩) (by omega) (by omega)
  · exact (old _ (fun x => (own_cell x).2.2.2 rfl) (by rw [show (68719483488 : W).toNat = 68719483488 from rfl]; omega) (by decide)).trans h.cnt
  · by_cases ci : i = j + 1
    · subst ci; exact g2.trans (congrArg some (Memo.lo32_small (by rw [nw64 (by omega)]; omega)))
    · have wi := widA_nat (i := i) (by omega)
      have wai := align8_toNat (widA i)
      refine (g3 _ (by omega) (ne_of_toNat (by omega))).trans ((ld32_congr (by omega) ?_).trans (h.ids i i1 (by omega)))
      rw [hm, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
      exact hF.same _ fun x => (own_cell x).2.1 (by omega)
  · by_cases ci : i = j
    · subst ci
      obtain rfl : r = q := Option.some.inj (hr.symm.trans i2)
      show m3 r.cell = _
      rw [g4 _ (ne_of_toNat (by omega)), hm, upd1_self]
    · obtain ⟨qc, -⟩ := wl_cell q (List.mem_of_getElem? i2)
      have ne := (wl_ne (by omega) hj ci i2 hr).1
      have qcu := qc
      unfold CellW at qcu
      exact (old _ (fun x => (own_cell x).1 qc) (fun x => ne (BitVec.eq_of_toNat_eq x)) (by omega)).trans (h.cell i q (by omega) i2)
  · by_cases ci : i = j + 1
    · subst ci
      show m3 (nmr (j + 1) + 8) >>> (48 : Nat) = _
      have en := nw64 (k := j + 1) (by omega)
      have es : (nw (j + 1) <<< (48 : Nat)).toNat = 2 ^ 48 * (j + 1) := by rw [shl_nat, en]; omega
      rw [mk]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, ea, es, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h48, Nat.shiftRight_eq_div_pow, en]; omega
    · have ni := nmr_nat (i := i) (by omega)
      show m3 (nmr i + 8) >>> (48 : Nat) = _
      rw [out _ (by omega) (by omega) (by omega), hF.rows i (by omega)]; exact h.wat i i1 (by omega)
  · refine (old q (fun x => hq (.inl x)) (fun x => hq (.inr (.inl ?_))) fun x => hq (.inr (.inr x))).trans (h.same q hq)
    unfold CellW; rw [x]; exact hcu
  · show SameF φ s2.ffi
    rw [hf]; exact h.ffi.trans hF.ffi

/-- What `fe_wintern` leaves. -/
structure WnE (C : Ctx) (m0 : W → W) (φ : HolFfiState σ) (s : St σ) : Prop where
  tab : ∃ A e, NmT C s.mem 79 Kw A e
  w0 : s.mem 68719483488 = 0
  cell : ∀ i r, WL[i]? = some r → s.mem r.cell = nw (i + 1)
  wat : ∀ i, 1 ≤ i → i < 79 → s.mem (nmr i + 8) >>> (48 : Nat) = nw i
  same : ∀ q, ¬ WnW q → q.toNat ≠ 68719478824 → q.toNat ≠ 68719483488 → s.mem q = m0 q
  ffi : SameF φ s.ffi

set_option maxHeartbeats 4000000 in
/-- **The watched names get the ids `1 .. 78`.** -/
theorem fe_wintern_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (hf : DropOk s.ffi relName) (hT : WtT s.mem) (hc : s.mem 68719483488 = nw 78) {A0 : Nat → Nat} {e0 : Nat} (h0 : NmT C s.mem 1 Kw A0 e0)
    {Q : W → St σ → Prop} (hK : ∀ s', WnE C s.mem s.ffi s' → Q 0 s') : wp (Nm.l_fe_wintern C) Q X s := by
  dsimp only [Nm.l_fe_wintern, Nm.s_fe_wintern]
  have hI : WnI C s.mem s.ffi 0 s := ⟨⟨A0, e0, h0⟩, hT, hc, fun i i1 i2 => absurd i2 (by omega), fun i r i1 => absurd i1 (Nat.not_lt_zero i), fun i i1 i2 => absurd i2 (by omega), fun _ _ => rfl, .refl _⟩
  refine wp_ev (a := nw 78) (by show ld64 C s.mem 68719483488 = _; rw [ld64, ite_eq_left (hA _ (by decide) (by decide) (by decide)), hc]) ?_
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s' => ∃ j, j ≤ 78 ∧ vs = [nw (j + 1), nw 78] ∧ WnI C s.mem s.ffi j s') ?_ ⟨0, by decide, rfl, hI⟩
  rintro _ s1 ⟨j, hj, rfl, h⟩
  refine ⟨if j < 78 then 1 else 0, by show some (if nw (j + 1) ≤ nw 78 then (1 : W) else 0) = _; simp only [Txt.nw_le (a := j + 1) (b := 78) (by omega) (by omega)]; rfl, fun y => ?_, fun y => ?_⟩
  · have hj : j = 78 := Decidable.byContradiction fun z => by rw [ite_eq_left (by omega)] at y; exact absurd y (by decide)
    subst hj
    refine wp_st64 (hA 68719478824 (by decide) (by decide) (by decide)) (wp_st64 (hA 68719483488 (by decide) (by decide) (by decide)) (wp_pure (hK _ ?_)))
    show WnE C s.mem s.ffi (⟨upd1 (upd1 s1.mem 68719478824 (nw 78)) 68719483488 0, _, s1.ffi⟩ : St σ)
    have o : ∀ q : W, q.toNat ≠ 68719478824 → q.toNat ≠ 68719483488 → upd1 (upd1 s1.mem 68719478824 (nw 78)) 68719483488 0 q = s1.mem q := fun q q1 q2 => by
      rw [upd1_ne _ _ (ne_of_toNat q2), upd1_ne _ _ (ne_of_toNat q1)]
    have ow : ∀ {q : W}, NmOwn q → q.toNat ≠ 68719478824 := fun {q} x => by
      unfold NmOwn at x
      rcases x with x | x | x | x
      · omega
      · omega
      · have := ownN x; omega
      · omega
    obtain ⟨A, e, t⟩ := h.tab
    refine ⟨⟨A, e, t.frame hA fun q hq => o q (ow hq) (own_cell hq).2.2.2⟩, by show upd1 (upd1 s1.mem 68719478824 (nw 78)) 68719483488 0 68719483488 = 0; exact upd1_self _ _ _, fun i r hr => ?_, fun i i1 i2 => ?_, fun q q1 q2 q3 => (o q q2 q3).trans (h.same q q1), h.ffi⟩
    · obtain ⟨qc, -⟩ := wl_cell r (List.mem_of_getElem? hr)
      unfold CellW at qc
      exact (o _ (by omega) (by omega)).trans (h.cell i r (List.getElem?_eq_some_iff.mp hr).1 hr)
    · have ni := nmr_nat (i := i) (by omega)
      show upd1 (upd1 s1.mem 68719478824 (nw 78)) 68719483488 0 (nmr i + 8) >>> (48 : Nat) = _
      rw [o _ (by omega) (by omega)]; exact h.wat i i1 (by omega)
  have hj : j < 78 := Decidable.not_not.mp fun z => y (ite_eq_right z)
  obtain ⟨r, hr⟩ : ∃ q, WL[j]? = some q := ⟨_, List.getElem?_eq_getElem (by rw [wl_len]; omega)⟩
  obtain ⟨r', r1, r2, r3, r4, -⟩ := wl_at hj
  obtain rfl : r' = r := Option.some.inj (r1.symm.trans hr)
  have hl : r'.by.length = r'.len := by unfold WE.by; rw [List.length_map, List.length_range]
  obtain ⟨a1, a2, -, -, -⟩ := h.wt j r' hr
  have b0 := wtA_nat (k := j + 1) (by omega)
  have b1 := wtA_off (k := j + 1) (c := 8) (o := 8) (by omega) rfl (by omega)
  have b2 := wtA_off (k := j + 1) (c := 16) (o := 16) (by omega) rfl (by omega)
  obtain ⟨A, e, t⟩ := h.tab
  refine wp_ev (a := nw r'.pw) (by show ld64 C s1.mem (wtA (j + 1)) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega)), a1]) (wp_popS (wp_seqI (fun vs s' => vs = [nw r'.pw, nw r'.pw, wtA (j + 1), nw (j + 1), nw 78] ∧ s' = s1.dec) ?_ ?_))
  · refine wp_ite (fun g => wp_pure ⟨by rw [g]; rfl, rfl⟩) fun g => ?_
    have p0 : 1 ≤ r'.pw := Nat.pos_of_ne_zero fun z => g (by rw [z]; rfl)
    refine wp_ev (a := nw r'.pw) (h.ids r'.pw p0 (by omega)) (wp_pure ⟨rfl, rfl⟩)
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_ev (a := nw r'.by.length) (by show ld64 C s1.mem (wtA (j + 1) + 8) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega)), a2, hl]) (wp_call ?_)
  have ks := Kw_at hr
  refine wp.imp (Q := fun w => wp (PM.upd (fun x => st32 C x (widA (j + 1)) w) (PM.pure (SR.norm [nw r'.pw, nw r'.pw, wtA (j + 1), nw (j + 1) + 1, nw 78])))
      (popQ (fun vs => vs.tail.tail.tail) (loopQ (fun vs s' => ∃ j, j ≤ 78 ∧ vs = [nw (j + 1), nw 78] ∧ WnI C s.mem s.ffi j s') (seqQ (fun x => PM.upd (fun x_1 => st64 C x_1 68719478824 (x.getD 1 0)) (PM.upd (fun x => st64 C x 68719483488 0) (PM.pure (SR.retv 0)))) (retQ Q) X))) X) (X := X) ?_ (fun _ _ x => x) fun _ _ _ x => wp_throw x
  refine fe_name_intern_wp hA hX (s := s1.dec.dec) (nn := j + 1) (K := Kw) (A := A) (e := e) t (hf.same h.ffi) (q := r'.pw) (by omega) (a := wtA (j + 1) + 16) (c := .str r'.by) ⟨wt_src hA h.wt hr, by omega⟩ ⟨by omega, .inr (.inr ⟨by omega, by omega⟩)⟩
    (fun s' i i1 i2 e1 => absurd (e1.trans ks.symm) ?_) fun s' a' e' hn n27 hF ha ha8 hT' => ?_
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact Kw_ne (by omega) hj (by omega)
  have eK : (fun i => if i = j + 1 then (r'.pw, Cmpt.str r'.by) else Kw i) = Kw := funext fun i => by
    by_cases c : i = j + 1
    · rw [ite_eq_left c, c, ks]
    · exact ite_eq_right c
  rw [eK] at hT'
  have at' := hT'.at_ (j + 1) (by omega) (by omega)
  rw [ks, ite_eq_left rfl] at at'
  obtain ⟨t1, t2, t3, t4⟩ := at'
  have he2 := hT'.e2
  have fr : ∀ q : W, ¬ NmOwn q → s'.mem q = s1.mem q := hF.same
  have wt' : WtT s'.mem := h.wt.frame fun q q1 q2 => fr q fun x => (own_cell x).2.2.1 ⟨q1, q2⟩
  have ct' : s'.mem 68719483488 = nw 78 := (fr _ fun x => (own_cell x).2.2.2 rfl).trans h.cnt
  have key : ∀ v, v = nw r'.pw → wp (Nm.l_fe_watch C (nw (j + 1)) v (nw a') (nw r'.by.length)) (fun _ s2 => wp (PM.upd (fun x_1 => st32 C x_1 (widA (j + 1)) (nw (j + 1))) (PM.pure (SR.norm [nw r'.pw, nw r'.pw, wtA (j + 1), nw (j + 1) + 1, nw 78])))
      (popQ (fun vs => vs.tail.tail.tail) (loopQ (fun vs s' => ∃ j, j ≤ 78 ∧ vs = [nw (j + 1), nw 78] ∧ WnI C s.mem s.ffi j s') (seqQ (fun x => PM.upd (fun x_1 => st64 C x_1 68719478824 (x.getD 1 0)) (PM.upd (fun x => st64 C x 68719483488 0) (PM.pure (SR.retv 0)))) (retQ Q) X))) X s2) X s' := by
    intro v hv
    subst hv
    refine fe_watch_row_wp hA wt' ct' hr (id := j + 1) (a := a') (by omega) (ha8 _ rfl) (by omega) (by omega) ⟨RdOk.ofA hA (by rw [nw64 (by omega)]; omega) (by rw [nw64 (by omega)]; omega), t4⟩ fun w s2 f2 m2 => ?_
    obtain ⟨m3, u1, u2⟩ := WnI.next hA (s2 := s2) h hr (s1 := s') ⟨hF.ffi, hF.same, hF.rows⟩ hT' ha (by omega) m2 f2
    refine wp_upd u1 (wp_pure ⟨j + 1, by omega, ?_, u2 _⟩)
    show [nw (j + 1) + 1, nw 78] = _
    rw [show nw (j + 1) + 1 = nw (j + 1 + 1) from (BitVec.ofNat_add (j + 1) 1).symm]
  refine ⟨fun z => ?_, fun z => ?_⟩
  · exact key 0 (by rw [z]; rfl)
  · have w := h.wat r'.pw (by omega) (by omega)
    have ew : s'.mem (nmr r'.pw + 8) >>> (48 : Nat) = nw r'.pw := by rw [hF.rows r'.pw (by omega)]; exact w
    have np : nw r'.pw ≠ 0 := fun c => z (nw_inj' (by omega) (by decide) (show nw r'.pw = nw 0 from c))
    refine ⟨fun c => absurd (ew.symm.trans c) np, fun _ => ?_⟩
    exact key _ ew

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.WnI.next
#print axioms ConPanqueque.Lift.Front.fe_wintern_wp
