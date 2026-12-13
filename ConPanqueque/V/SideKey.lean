import ConPanqueque.V.KwFill
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic

/-!
# Side keys: memory form and list form

`KWat` (memory only) and `SideOK` (the probe's form, against the proof-only rows and slots) agree on a
table of two-word keys: `kwat_sideok`, `sideok_kwat`. `sideok_ins` is the side array after an insert
that stored the new key at its slot.
-/

namespace ConPanqueque.V

section
variable {σ : Type} {α : Type}

theorem words2 {t : PanSemStateFiniteExact 64 σ} {P k0 k1 : BitVec 64} {l : List (BitVec 64)}
    (hw : Words t P l) (h2 : l.length = 2) (h0 : t.memory P = .word k0) (h1 : t.memory (P + 8) = .word k1) :
    l = [k0, k1] := by
  match l, h2 with
  | [x0, x1], _ =>
    have e0 := (hw 0 (by simp)).2
    have e1 := (hw 1 (by simp)).2
    simp only [Nat.mul_zero, BitVec.add_zero] at e0
    rw [show P + BitVec.ofNat 64 (8 * 1) = P + 8 from rfl] at e1
    rw [h0] at e0; rw [h1] at e1
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1
    injection e0 with e0; injection e1 with e1
    rw [e0, e1]

theorem words2_mem {t : PanSemStateFiniteExact 64 σ} {P k0 k1 : BitVec 64}
    (hw : Words t P [k0, k1]) : t.memory P = .word k0 ∧ t.memory (P + 8) = .word k1 := by
  have e0 := (hw 0 (by simp)).2
  have e1 := (hw 1 (by simp)).2
  simp only [Nat.mul_zero, BitVec.add_zero] at e0
  rw [show P + BitVec.ofNat 64 (8 * 1) = P + 8 from rfl] at e1
  exact ⟨e0, e1⟩

theorem sideok_congr {t u : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {rows : List α}
    {slots : List Nat} {n : Nat} {W : BitVec 64} (h : SideOK t enc rows slots n W)
    (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) : SideOK u enc rows slots n W := by
  intro j i hj hs
  obtain ⟨k0, k1, a1, a2, a3, a4, a5⟩ := h j i hj hs
  exact ⟨k0, k1, by rw [hd]; exact a1, by rw [hd]; exact a2, by rw [hm]; exact a3, by rw [hm]; exact a4, a5⟩

/-- The memory form gives the list form. -/
theorem kwat_sideok {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat} {W : BitVec 64}
    (hT : VT t enc rows ders slots g hu) (h2 : ∀ y, (enc y).length = 2) (hk : KWat t g W (g.n - 1)) :
    SideOK t enc rows slots g.n W := by
  intro j i hj hs
  obtain ⟨v, hv, hv60, _, hsm⟩ := hT.slot j hj
  rw [hs] at hv; injection hv with hv; subst hv
  have hne : BitVec.ofNat 64 (i + 1) ≠ 0 := fun e => by have := congrArg BitVec.toNat e; simp at this; omega
  obtain ⟨k0, k1, ⟨P, a1, a2, a3, a4⟩, b1, b2⟩ := hk.2 j _ (by omega) hsm hne
  have hi1 : (BitVec.ofNat 64 (i + 1)).toNat - 1 = i := by simp; omega
  rw [hi1] at a1 a2
  refine ⟨k0, k1, (hk.1 j (by omega)).1, (hk.1 j (by omega)).2, b1, b2, fun hi => ?_⟩
  obtain ⟨P', _, _, c3, _, c5, _⟩ := hT.row i hi
  rw [a1] at c3; injection c3 with e; subst e
  exact words2 c5 (h2 _) a3 a4

/-- The list form gives the memory form. -/
theorem sideok_kwat {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat} {W : BitVec 64}
    (hT : VT t enc rows ders slots g hu) (h2 : ∀ y, (enc y).length = 2) (hs : SideOK t enc rows slots g.n W)
    (hnamed : ∀ (j i : Nat), slots[j]? = some (i + 1) → i < rows.length) (hpos : 0 < g.n)
    (hadd : ∀ j, j ≤ g.n - 1 → t.memaddrs (W + BitVec.ofNat 64 (16 * j)) ∧
      t.memaddrs (W + BitVec.ofNat 64 (16 * j) + 8)) :
    KWat t g W (g.n - 1) := by
  refine ⟨hadd, fun j w hj hsm hw => ?_⟩
  obtain ⟨v, hv, hv60, _, hsm'⟩ := hT.slot j (by omega)
  rw [hsm] at hsm'; injection hsm' with e; subst e
  obtain ⟨i, rfl⟩ : ∃ i, v = i + 1 := ⟨v - 1, by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; exact absurd rfl hw
    · omega⟩
  have hil := hnamed j i hv
  obtain ⟨k0, k1, _, _, a3, a4, a5⟩ := hs j i (by omega) hv
  have hi1 : (BitVec.ofNat 64 (i + 1)).toNat - 1 = i := by simp; omega
  rw [hi1]
  obtain ⟨P, _, _, c3, c4, c5, _⟩ := hT.row i hil
  have he := a5 hil
  rw [he] at c5 c4
  obtain ⟨m0, m1⟩ := words2_mem c5
  exact ⟨k0, k1, ⟨P, c3, by rw [c4]; rfl, m0, m1⟩, a3, a4⟩

/-- After an insert of `x` (row `rows.length`) at the empty slot `j`, with `x`'s key stored at `W + 16j` and the
other side entries unchanged. -/
theorem sideok_ins {t u : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {rows : List α}
    {slots : List Nat} {n : Nat} {W : BitVec 64} (h : SideOK t enc rows slots n W)
    (hnamed : ∀ (j i : Nat), slots[j]? = some (i + 1) → i < rows.length)
    (x : α) (a0 a1 : BitVec 64) (hx : enc x = [a0, a1]) (j : Nat) (hjn : j < n)
    (hd : u.memaddrs = t.memaddrs)
    (hjd : t.memaddrs (W + BitVec.ofNat 64 (16 * j)) ∧ t.memaddrs (W + BitVec.ofNat 64 (16 * j) + 8))
    (hj0 : u.memory (W + BitVec.ofNat 64 (16 * j)) = .word a0)
    (hj1 : u.memory (W + BitVec.ofNat 64 (16 * j) + 8) = .word a1)
    (hoth : ∀ j', j' < n → j' ≠ j → u.memory (W + BitVec.ofNat 64 (16 * j')) = t.memory (W + BitVec.ofNat 64 (16 * j')) ∧
      u.memory (W + BitVec.ofNat 64 (16 * j') + 8) = t.memory (W + BitVec.ofNat 64 (16 * j') + 8)) :
    SideOK u enc (rows ++ [x]) (slots.set j (rows.length + 1)) n W := by
  intro j' i hj' hs
  by_cases e : j' = j
  · subst e
    rw [List.getElem?_set_self'] at hs
    have hi : i = rows.length := by
      rcases Nat.lt_or_ge j' slots.length with h' | h'
      · simp [h'] at hs; omega
      · simp [List.getElem?_eq_none h'] at hs
    subst hi
    exact ⟨a0, a1, by rw [hd]; exact hjd.1, by rw [hd]; exact hjd.2, hj0, hj1, fun _ => by simp [hx]⟩
  · rw [List.getElem?_set_ne (Ne.symm e)] at hs
    obtain ⟨k0, k1, a1', a2', a3', a4', a5'⟩ := h j' i hj' hs
    have hil := hnamed j' i hs
    obtain ⟨o0, o1⟩ := hoth j' hj' e
    refine ⟨k0, k1, by rw [hd]; exact a1', by rw [hd]; exact a2', by rw [o0]; exact a3', by rw [o1]; exact a4',
      fun _ => ?_⟩
    rw [List.getElem_append_left hil]; exact a5' hil

end

end ConPanqueque.V
