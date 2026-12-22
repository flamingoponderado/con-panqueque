import ConPanqueque.T.Ind.IndParams

/-!
# Allocate a heap block and write a list of words into it

`allocWr C x es rest`: a block for the values of `es`, stored in order, its address in `x`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

set_option autoImplicit false

open ConPanqueque.T ConPanqueque.T.Decl

/-! ## Allocate and write (the front end's `allocWr`, at this level) -/

/-- The image after the first `i` stores of `ws` from `o`. -/
def pkcH (H : List (BitVec 64)) (o : Nat) (ws : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => H
  | i + 1 => (pkcH H o ws i).set (o + i) (ws.getD i 0)

theorem pkcH_length (H : List (BitVec 64)) (o : Nat) (ws : List (BitVec 64)) :
    ∀ i, (pkcH H o ws i).length = H.length
  | 0 => rfl
  | i + 1 => by simp [pkcH, pkcH_length H o ws i]

theorem pkcH_get (H : List (BitVec 64)) (o : Nat) (ws : List (BitVec 64)) :
    ∀ i c, (pkcH H o ws i)[c]? = if o ≤ c ∧ c < o + i ∧ c < H.length then some (ws.getD (c - o) 0) else H[c]?
  | 0, c => by simp [pkcH]; omega
  | i + 1, c => by
    simp only [pkcH, List.getElem?_set, pkcH_length]
    rw [pkcH_get H o ws i c]
    by_cases e : o + i = c
    · subst e; by_cases hl : o + i < H.length <;> simp [hl]
    · simp only [e, ite_false]
      by_cases h1 : o ≤ c ∧ c < o + i ∧ c < H.length
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem pprefix_set_ge {l L : List (BitVec 64)} (h : l <+: L) (c : Nat) (hc : l.length ≤ c) (w : BitVec 64) :
    l <+: L.set c w := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨r.set (c - l.length) w, ?_⟩
  rw [List.set_append_right _ _ (by omega)]

theorem pprefix_kcH {l H : List (BitVec 64)} (h : l <+: H) (o : Nat) (ho : l.length ≤ o) (ws : List (BitVec 64)) :
    ∀ n, l <+: pkcH H o ws n
  | 0 => h
  | n + 1 => pprefix_set_ge (pprefix_kcH h o ho ws n) _ (by omega) _

def pstoresP (kb : MlS) : Nat → List (ExpHOL 64) → ProgHOL 64 → ProgHOL 64
  | _, [], rest => rest
  | j, e :: es, rest => .seq (.store (.op .add [vv kb, .const (BitVec.ofNat 64 (8 * j))]) e) (pstoresP kb (j + 1) es rest)

/-- Allocate a block for `es` and store them in order; its address in `x`. -/
def allocWr (C : Ctx) (x : MlS) (es : List (ExpHOL 64)) (rest : ProgHOL 64) : ProgHOL 64 :=
  allocP C x (.const (BitVec.ofNat 64 (8 * es.length))) (pstoresP x 0 es rest)

theorem pcellA_add (C : Ctx) (j k : Nat) : cellA C (j + k) = cellA C j + BitVec.ofNat 64 (8 * k) := by
  unfold cellA
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mul_add, Nat.add_mod]

section
variable {σ : Type}

theorem pstoresP_spec {α : Type} (C : Ctx) (hok : CtxOK C) (s : AState) (Γ : Env) (D : List MlS) (kb : MlS)
    (r : Nat) (hkb : Γ.get kb = some (cellA C r)) (ws : List (BitVec 64)) {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (rest : ProgHOL 64) :
    ∀ (es : List (ExpHOL 64)) (j : Nat) (H : List (BitVec 64)), j + es.length ≤ ws.length →
      r + ws.length ≤ H.length → 8 * (r + ws.length) < 2 ^ 64 →
      (∀ i (hi : i < es.length), sev Γ es[i] = some (ws.getD (j + i) 0)) →
      SpecR (Inv (ctxH C (pkcH H r ws (j + es.length))) s Γ [] D) rest s m R →
      SpecR (Inv (ctxH C (pkcH H r ws j)) s Γ [] D) (pstoresP kb j es rest) s m R
  | [], j, H, _, _, _, _, h => h
  | e :: es, j, H, hl, hH, h8, he, h => by
    simp only [List.length_cons] at hl
    have hlen : (pkcH H r ws j).length = H.length := pkcH_length _ _ _ _
    refine specR_heapStoreI (C := ctxH C (pkcH H r ws j)) (ctxOK_H hok _) _ e (r + j) (by simp only [ctxH]; omega)
      (ws.getD j 0)
      (by simp only [sev, vv, hkb, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          rw [← pcellA_add]; rfl)
      (by have := he 0 (by simp); simpa using this) ?_
    refine pstoresP_spec C hok s Γ D kb r hkb ws rest es (j + 1) H (by omega) hH h8
      (fun i hi => by have := he (i + 1) (by simp; omega); simpa [show j + (i + 1) = j + 1 + i by omega] using this)
      (by simpa [show j + 1 + es.length = j + (es.length + 1) by omega] using h)

theorem specR_allocWrI {α : Type} (C : Ctx) (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (hx : x ∈ D) (es : List (ExpHOL 64)) (ws : List (BitVec 64)) (hl : es.length = ws.length)
    (h8 : 8 * ws.length < 2 ^ 60)
    (hes : ∀ v i (hi : i < es.length), sev ((x, v) :: Γ) es[i] = some (ws.getD i 0))
    (hk : ∀ (H' : List (BitVec 64)) (r : Nat), C.H <+: H' → C.H.length ≤ r → r + ws.length ≤ H'.length →
      (∀ i (hi : i < ws.length), H'[r + i]? = some ws[i]) →
      SpecR (Inv (ctxH C H') s ((x, cellA C r) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (allocWr C x es rest) s m R := by
  have hlay := hok.heapLay
  unfold allocWr
  refine specR_allocI (C := C) x _ ws.length (by omega) hx (fun v => by rw [hl]; rfl)
    (fun H2 wsR hp2 hwl2 hcap2 => ?_)
  refine specR_dropMem ?_
  let r := H2.length
  have hkx : Env.get ((x, cellA C r) :: Γ) x = some (cellA C r) := by simp [Env.get_cons]
  refine pstoresP_spec C hok s _ D x r hkx ws rest es 0 (H2 ++ wsR) (by omega) (by simp [hwl2, r])
    (by have : H2.length + ws.length ≤ C.HN := hcap2; omega)
    (fun i hi => by simpa using hes (cellA C r) i hi) ?_
  have hp0 : C.H <+: H2 ++ wsR := hp2.trans (List.prefix_append _ _)
  refine hk _ r (pprefix_kcH hp0 r (by have := hp2.length_le; omega) ws _) (hp2.length_le)
    (by simp [pkcH_length, hwl2, r]) (fun i hi => ?_)
  rw [show (0 : Nat) + es.length = ws.length by omega, pkcH_get, ite_eq_left ⟨by omega, by omega, by simp [hwl2]; omega⟩,
    show r + i - r = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

end

end ConPanqueque.T.Ind
