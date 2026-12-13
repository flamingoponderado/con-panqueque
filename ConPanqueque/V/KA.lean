import ConPanqueque.V.Two
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Packed app keys

Every app key is two words, appended to the key heap in row order, so row `i`'s key is at
`KH + 16·i` and the key-heap top is `KH + 16·count`. `KA` states this on memory alone (the count
word, the top word, the rows' key pointers); with the table's `VT` it gives each row's key words at
`KH + 16·i` (`ka_vt`). The app probe and node reads then compute a key's address instead of loading
the row's pointer: `KH` is `top − 16·count` (`lKa`), and row `i` is `KH + 16·i` (`keyAE`).
-/

namespace ConPanqueque.V

/-- The local holding `KH`, the app tier's key-heap base. -/
def lKa := ofString "cka"

/-- `KH` from the table's count and top words: `top − (count << 4)`. -/
def kaE : ExpHOL 64 :=
  .op .sub [.load .one (.op .add [vv lC0, .const 8]), .shift .lsl (.load .one (vv lC0)) (.const 4)]

/-- The app probe's key length: always two words. -/
def lenAE : ExpHOL 64 := .const 2

/-- The app probe's key address for the row named by `cv`: `KH + ((cv − 1) << 4)`. -/
def keyAE : ExpHOL 64 := .op .add [vv lKa, .shift .lsl (.op .sub [vv lV, .const 1]) (.const 4)]

section
variable {σ : Type}

/-- Packed keys: `n` rows, the top at `KH + 16n`, row `i`'s key pointer `KH + 16i`. -/
def KA (t : PanSemStateFiniteExact 64 σ) (g : VGeo) : Prop :=
  ∃ n, n ≤ g.cap ∧ t.memory g.C = .word (BitVec.ofNat 64 n) ∧
    t.memory (g.C + 8) = .word (g.KH + BitVec.ofNat 64 (16 * n)) ∧
    ∀ i, i < n → t.memory (g.R + BitVec.ofNat 64 (16 * i)) = .word (g.KH + BitVec.ofNat 64 (16 * i))

/-- `KA` reads only the count, top and row words. -/
theorem ka_mem {t u : PanSemStateFiniteExact 64 σ} {g : VGeo} (h : KA t g)
    (hlay : g.R.toNat + 16 * g.cap < 2 ^ 64)
    (hm : ∀ c, c = g.C ∨ c = g.C + 8 ∨ g.R.toNat ≤ c.toNat → u.memory c = t.memory c) : KA u g := by
  obtain ⟨n, hn, h1, h2, h3⟩ := h
  refine ⟨n, hn, by rw [hm _ (Or.inl rfl)]; exact h1, by rw [hm _ (Or.inr (Or.inl rfl))]; exact h2, fun i hi => ?_⟩
  rw [hm _ (Or.inr (Or.inr (by rw [tn _ _ (by omega)]; omega)))]; exact h3 i hi

/-- `KA` is unchanged by writes outside the table's region. -/
theorem ka_frame {t u : PanSemStateFiniteExact 64 σ} {g : VGeo} (h : KA t g)
    (lC : g.C.toNat + 16 ≤ g.R.toNat) (lR : g.R.toNat + 16 * g.cap ≤ g.KH.toNat)
    (lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64)
    (hm : ∀ c, inR g c → u.memory c = t.memory c) : KA u g := by
  obtain ⟨n, hn, h1, h2, h3⟩ := h
  have e8 : (g.C + 8).toNat = g.C.toNat + 8 := tn8 _ (by omega)
  refine ⟨n, hn, by rw [hm _ ⟨Nat.le_refl _, by omega⟩]; exact h1,
    by rw [hm _ ⟨by rw [e8]; omega, by rw [e8]; omega⟩]; exact h2, fun i hi => ?_⟩
  have eR : (g.R + BitVec.ofNat 64 (16 * i)).toNat = g.R.toNat + 16 * i := tn _ _ (by omega)
  rw [hm _ ⟨by rw [eR]; omega, by rw [eR]; omega⟩]; exact h3 i hi

/-- An empty table: count `0`, top at `KH`. -/
theorem ka_zero {t : PanSemStateFiniteExact 64 σ} {g : VGeo} (h1 : t.memory g.C = .word 0)
    (h2 : t.memory (g.C + 8) = .word g.KH) : KA t g :=
  ⟨0, Nat.zero_le _, by rw [h1]; rfl, by rw [h2]; simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

variable {α : Type}

/-- With the table's `VT` (at any live size): `hu` is twice the row count, and row `i`'s key words are
at `KH + 16i`. -/
theorem ka_vt {t : PanSemStateFiniteExact 64 σ} {g g' : VGeo} {enc : α → List (BitVec 64)} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat} (h : KA t g)
    (hT : VT t enc rows ders slots g' hu) (hC : g'.C = g.C) (hR : g'.R = g.R) (hK : g'.KH = g.KH)
    (hcap : g'.cap = g.cap) :
    hu = 2 * rows.length ∧ ∀ i (hi : i < rows.length), Words t (g.KH + BitVec.ofNat 64 (16 * i)) (enc rows[i]) := by
  obtain ⟨n, hn, h1, h2, h3⟩ := h
  have lR := hT.layR; have lD := hT.layD; have lK := hT.layK; have hule := hT.hu_le; have hle := hT.le
  rw [hR, hcap] at lR; rw [hcap, hK] at lD; rw [hK] at lK; rw [hcap] at hle
  have hnl : n = rows.length := by
    have e := hT.cnt.2; rw [hC, h1] at e; injection e with e
    have := congrArg BitVec.toNat e; simp at this
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := rows.length) (by omega)] at this; exact this
  subst hnl
  refine ⟨?_, fun i hi => ?_⟩
  · have e := hT.top.2; rw [hC, h2, hK] at e; injection e with e
    have e2 := (BitVec.add_right_inj g.KH).mp e
    have e' := congrArg BitVec.toNat e2; simp at e'
    rw [Nat.mod_eq_of_lt (a := 8 * hu) (by omega), Nat.mod_eq_of_lt (a := 16 * rows.length) (by omega)] at e'; omega
  · obtain ⟨P, _, _, hP, _, hW, _⟩ := hT.row i hi
    rw [hR, h3 i hi] at hP; injection hP with hP; rw [hP]; exact hW

/-- After an append of a two-word key: the old rows kept, the new row at the old top. -/
theorem ka_ins {t u : PanSemStateFiniteExact 64 σ} {g : VGeo} (h : KA t g) (n : Nat) (hn : n + 1 ≤ g.cap)
    (hnk : u.memory g.C = .word (BitVec.ofNat 64 (n + 1)))
    (hc : t.memory g.C = .word (BitVec.ofNat 64 n)) (hcap : g.cap < 2 ^ 60)
    (htop : u.memory (g.C + 8) = .word (g.KH + BitVec.ofNat 64 (16 * n) + 16))
    (hold : ∀ i, i < n → u.memory (g.R + BitVec.ofNat 64 (16 * i)) = t.memory (g.R + BitVec.ofNat 64 (16 * i)))
    (hnew : u.memory (g.R + BitVec.ofNat 64 (16 * n)) = .word (g.KH + BitVec.ofNat 64 (16 * n))) : KA u g := by
  obtain ⟨n0, hn0, h1, _, h3⟩ := h
  have e : n0 = n := by
    rw [hc] at h1; injection h1 with h1
    have := congrArg BitVec.toNat h1; simp at this
    rw [Nat.mod_eq_of_lt (a := n0) (by omega), Nat.mod_eq_of_lt (a := n) (by omega)] at this; omega
  subst e
  refine ⟨n0 + 1, hn, hnk, by rw [htop, BitVec.add_assoc]; congr 2; apply BitVec.eq_of_toNat_eq; simp; omega,
    fun i hi => ?_⟩
  rcases Nat.lt_or_ge i n0 with h' | h'
  · rw [hold i h']; exact h3 i h'
  · have : i = n0 := by omega
    subst this; exact hnew

end

section
variable {σ : Type} {α : Type}

theorem eval_keyAE (s : PanSemStateFiniteExact 64 σ) (KH : BitVec 64) (i : Nat) (hi : i + 1 < 2 ^ 60)
    (hk : s.locals.lookup lKa = some (.val (.word KH)))
    (hV : s.locals.lookup lV = some (.val (.word (BitVec.ofNat 64 (i + 1))))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) keyAE =
      some (.val (.word (KH + BitVec.ofNat 64 (16 * i)))) := by
  simp [keyAE, vv, evalHOLExact, evalListHOLExact, hV, hk, wordOpHOL, wordOp, valueIsWord, valueWord, wordShiftHOL]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, Nat.shiftLeft_eq]
  omega

/-- The app probe's row access, from packed keys. -/
theorem rowE_A (t0 : PanSemStateFiniteExact 64 σ) (g g' : VGeo) (enc : α → List (BitVec 64)) (rows : List α)
    (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (n : Nat) (S R K : BitVec 64) (L : Nat)
    (h : KA t0 g) (hT : VT t0 enc rows ders slots g' hu) (hC : g'.C = g.C) (hR : g'.R = g.R) (hK : g'.KH = g.KH)
    (hcap : g'.cap = g.cap) (h2 : ∀ y, (enc y).length = 2)
    (lka : t0.locals.lookup lKa = some (.val (.word g.KH))) (hka : lKa ∉ scr) :
    RowE t0 enc rows n S R K L lenAE keyAE := by
  have hW := (ka_vt h hT hC hR hK hcap).2
  intro s i hi hi60 hB hV
  refine ⟨?_, g.KH + BitVec.ofNat 64 (16 * i), eval_keyAE s g.KH i hi60 (by rw [hB.fr _ hka]; exact lka) hV, hW i hi⟩
  rw [h2]; rfl

end

end ConPanqueque.V
