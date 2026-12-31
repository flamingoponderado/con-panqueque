import ConPanqueque.Lift.Trial.NfModel
import ConPanqueque.Lift.Trial.IotaParts

/-!
# Trial: normal forms in memory, `nf_subset` and `nf_add`

A normal form at `p`: the length of the terms in bytes, then the terms (`enc`), each with its atom, offset, length of the guard and guard.
**`nf_subset_wp`**: `nf_subset` is `sub`.  **`nf_add_wp`**: `nf_add` is `add`; nothing changes below the normal form or behind the pool.
-/

namespace ConPanqueque.Lift.Nf
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_succ slot4_toNat slot4_shift slot4_inj addK align8_toNat ne_of_toNat lo32_small)
open ConPanqueque.Lift.Stores (snoc_at Copied CopiedL wp_copyK wp_callC)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

theorem nw_toNat {n : Nat} (h : n < 2 ^ 32) : (nw n).toNat = n := by simp only [nw, BitVec.toNat_ofNat]; omega
theorem nw_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : nw a = nw b ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [nw_toNat ha, nw_toNat hb] at this, fun h => h ▸ rfl⟩
theorem nw_le {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : nw a ≤ nw b ↔ a ≤ b := by rw [BitVec.le_def, nw_toNat ha, nw_toNat hb]
theorem nw_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : nw a < nw b ↔ a < b := by rw [BitVec.lt_def, nw_toNat ha, nw_toNat hb]

theorem slot4_add (p : W) (i j : Nat) : slot4 (slot4 p i) j = slot4 p (i + j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem slot4_4 (p : W) : p + 4 = slot4 p 1 := rfl
theorem slot4_8 (p : W) : p + 8 = slot4 p 2 := rfl
theorem slot4_12 (p : W) : p + 12 = slot4 p 3 := rfl

def tmW (t : Tm) : List W := nw t.a :: nw t.k :: nw t.g.length :: t.g.map nw
def enc (l : List Tm) : List W := l.flatMap tmW

theorem tmW_len (t : Tm) : (tmW t).length = 3 + t.g.length := by simp [tmW]; omega
theorem enc_append (l l' : List Tm) : enc (l ++ l') = enc l ++ enc l' := List.flatMap_append
theorem enc_cons (t : Tm) (l : List Tm) : enc (t :: l) = tmW t ++ enc l := rfl

/-- The words of a term in the middle. -/
theorem at_term {C : Ctx} {m : W → W} {p : W} {l1 l2 : List Tm} {t : Tm} (h : ArgsAt C m p (enc (l1 ++ t :: l2))) :
    ld32 C m (slot4 p (enc l1).length) = some (nw t.a) ∧ ld32 C m (slot4 p (enc l1).length + 4) = some (nw t.k) ∧
    ld32 C m (slot4 p (enc l1).length + 8) = some (nw t.g.length) ∧ ArgsAt C m (slot4 p (enc l1).length + 12) (t.g.map nw) := by
  rw [enc_append, enc_cons] at h
  have h1 := h.drop (n := (enc l1).length) (by rw [List.length_append]; omega)
  rw [List.drop_left] at h1
  have h2 := h1.take (tmW t).length
  rw [List.take_left] at h2
  refine ⟨?_, h2.rd 1 _ rfl, h2.rd 2 _ rfl, ?_⟩
  · have := h2.rd 0 _ rfl; rwa [slot4_zero] at this
  · exact h2.drop (n := 3) (by rw [tmW_len]; omega)

/-- One word of a list is set. -/
theorem set_at {C : Ctx} {m : W → W} {p v x : W} {l l' : List W} (h : ArgsAt C m p (l ++ x :: l')) (hv : lo32 v = v)
    (hd : C.dom (align8 (slot4 p l.length)) = true) :
    ∃ m', st32 C m (slot4 p l.length) v = some m' ∧ ArgsAt C m' p (l ++ v :: l') ∧
      (∀ a : W, a.toNat % 4 = 0 → a ≠ slot4 p l.length → ld32 C m' a = ld32 C m a) ∧ ∀ a : W, a ≠ align8 (slot4 p l.length) → m' a = m a := by
  have r := h.toNat (j := l.length) (by simp); have al := h.al; have f := h.fits
  obtain ⟨m', e, w, g, k⟩ := st32_frame (C := C) (m := m) v (a := slot4 p l.length) (by omega) hd
  refine ⟨m', e, ⟨al, by simpa using f, fun j y hy => ?_⟩, g, k⟩
  by_cases hj : j = l.length
  · subst hj
    obtain rfl : v = y := by simpa using hy
    rw [w, hv]
  · have hj2 : j < (l ++ x :: l').length := by have := (List.getElem?_eq_some_iff.mp hy).1; simpa using this
    have rj := h.toNat (Nat.le_of_lt hj2)
    rw [g _ (by omega) (ne_of_toNat (by omega))]
    refine h.rd j y ?_
    rw [← hy]
    rcases Nat.lt_or_gt_of_ne hj with q | q
    · rw [List.getElem?_append_left q, List.getElem?_append_left q]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      obtain ⟨n, hn⟩ : ∃ n, j - l.length = n + 1 := ⟨j - l.length - 1, by omega⟩
      rw [hn]; rfl

/-! ### `nf_subset` -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ}

theorem map_getElem {l : List Nat} {i : Nat} (hi : i < l.length) : (l.map nw)[i]? = some (nw l[i]) := by simp [hi]

/-- **`nf_subset`** is `sub`. -/
theorem nf_subset_wp {p q na nb : W} {g g' : List Nat} (h : ArgsAt C s.mem p (g.map nw)) (h' : ArgsAt C s.mem q (g'.map nw)) (hn : na = nw g.length)
    (hn' : nb = nw g'.length) (hg : ∀ z ∈ g, z < 2 ^ 32) (hg' : ∀ z ∈ g', z < 2 ^ 32) (hl : g.length < 2 ^ 32) (hl' : g'.length < 2 ^ 32) :
    wp (Nm.l_nf_subset C p na q nb) (fun x s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (x = 0 ↔ sub g g' = false)) X s := by
  subst hn hn'
  have f1 := h.fits; have f2 := h'.fits
  rw [List.length_map] at f1 f2
  show wp (Nm.s_nf_subset C p (nw g.length) q (nw g'.length)).1 _ _ _
  dsimp only [Nm.s_nf_subset]
  rw [slot4_shift, slot4_shift, nw_toNat hl, nw_toNat hl']
  refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ i j, i ≤ g.length ∧ j ≤ g'.length ∧
    vs = [slot4 q g'.length, slot4 p g.length, slot4 p i, nw g.length, slot4 q j, nw g'.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
    sub (g.drop i) (g'.drop j) = sub g g') ?_ ⟨0, 0, Nat.zero_le _, Nat.zero_le _, by rw [slot4_zero, slot4_zero], rfl, rfl, rfl⟩))
  rintro vs s1 ⟨i, j, hi, hj, rfl, hm, hf, hs⟩
  have ei := slot4_toNat f1 hi; have eg := slot4_toNat f1 (Nat.le_refl _)
  have ej := slot4_toNat f2 hj; have eg' := slot4_toNat f2 (Nat.le_refl _)
  have c1 : slot4 p i < slot4 p g.length ↔ i < g.length := by rw [BitVec.lt_def, ei, eg]; omega
  have c2 : slot4 q g'.length ≤ slot4 q j ↔ ¬ j < g'.length := by rw [BitVec.le_def, ej, eg']; omega
  refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
  · have hi' : ¬ i < g.length := fun hi' => by
      have : (if slot4 p i < slot4 p g.length then (1 : W) else 0) = 0 := e
      rw [ite_eq_left (c1.mpr hi')] at this; exact absurd this (by decide)
    have : g.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [this, sub] at hs
    exact wp_pure ⟨hm, hf, fun q => absurd q (by decide), fun q => by rw [← hs] at q; exact nomatch q⟩
  · have hi' : i < g.length := Decidable.byContradiction fun hi' => e (by
      show (if slot4 p i < slot4 p g.length then (1 : W) else 0) = 0
      rw [ite_eq_right fun q => hi' (c1.mp q)])
    rw [List.drop_eq_getElem_cons hi'] at hs
    refine wp_ite (fun c => ?_) fun c => ?_
    · have : g'.drop j = [] := List.drop_eq_nil_of_le (by have := c2.mp c; omega)
      rw [this, sub] at hs
      exact wp_pure ⟨hm, hf, fun _ => hs.symm, fun _ => rfl⟩
    have hj' : j < g'.length := Decidable.byContradiction fun q => c (c2.mpr q)
    rw [List.drop_eq_getElem_cons hj', sub] at hs
    have b1 := hg _ (List.getElem_mem hi'); have b2 := hg' _ (List.getElem_mem hj')
    refine wp_ev (a := nw g[i]) (by show ld32 C s1.mem _ = _; rw [hm]; exact h.rd i _ (map_getElem hi'))
      (wp_ev (a := nw g'[j]) (by show ld32 C s1.mem _ = _; rw [hm]; exact h'.rd j _ (map_getElem hj')) ?_)
    refine wp_ite (fun c => wp_pure ?_) fun c => wp_ite (fun c' => wp_pure ?_) fun c' => wp_pure ?_
    · rw [ite_eq_left ((nw_eq b1 b2).mp c)] at hs
      exact ⟨i + 1, j + 1, hi', hj', by rw [← slot4_succ, ← slot4_succ]; rfl, hm, hf, hs⟩
    · rw [ite_eq_right fun q => c ((nw_eq b1 b2).mpr q), ite_eq_left ((nw_lt b2 b1).mp c')] at hs
      exact ⟨i, j + 1, hi, hj', by rw [← slot4_succ]; rfl, hm, hf, by rw [List.drop_eq_getElem_cons hi']; exact hs⟩
    · rw [ite_eq_right fun q => c ((nw_eq b1 b2).mpr q), ite_eq_right fun q => c' ((nw_lt b2 b1).mpr q)] at hs
      exact ⟨hm, hf, fun _ => hs.symm, fun _ => rfl⟩
end
end ConPanqueque.Lift.Nf
#print axioms ConPanqueque.Lift.Nf.nf_subset_wp
