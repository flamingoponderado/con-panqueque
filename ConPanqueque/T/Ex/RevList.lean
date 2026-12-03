import ConPanqueque.T.LvlMk
import ConPanqueque.T.LoopT
import ConPanqueque.T.Ex.StripPis
import ConPanqueque.T.Knot
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Accumulators as cons lists

A tail-recursive worker that builds `acc ++ [x]` with `appendWord` copies its accumulator at every step
(`n²/2` words for `n` steps, the value heap being append-only). Building the accumulator as a cons list of
two-cell nodes `[x, next]` (newest first, `0` empty) costs two words a step and never writes an old cell; at the
end `revBlk` turns the list into the block of its reversal: one pass to count, one exact allocation, one pass to
fill the block from its end.
-/

namespace ConPanqueque.T.ExRL

open ConPanqueque.T ConPanqueque.T.Ex

/-- A cons list at `p`: `[x₀, next]`, …, newest first; `0` is empty. -/
def RL (C : Ctx) (H : List (BitVec 64)) : BitVec 64 → List (BitVec 64) → Prop
  | p, [] => p = 0
  | p, x :: xs => ∃ o nx, p = cellA C o ∧ o < C.HN ∧ H[o]? = some x ∧ H[o + 1]? = some nx ∧ RL C H nx xs

theorem rl_agree {C : Ctx} {H H' : List (BitVec 64)} (ha : ∀ j, j < H.length → H'[j]? = H[j]?) :
    ∀ {p : BitVec 64} {xs : List (BitVec 64)}, RL C H p xs → RL C H' p xs
  | _, [], h => h
  | _, _ :: _, ⟨o, nx, h1, h2, h3, h4, h5⟩ =>
    ⟨o, nx, h1, h2, by rw [ha o (List.getElem?_eq_some_iff.mp h3).1]; exact h3,
      by rw [ha (o + 1) (List.getElem?_eq_some_iff.mp h4).1]; exact h4, rl_agree ha h5⟩

theorem rl_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {p : BitVec 64} {xs : List (BitVec 64)}
    (h : RL C H p xs) : RL C H' p xs :=
  rl_agree (fun j hj => by obtain ⟨r, rfl⟩ := hp; exact List.getElem?_append_left hj) h

theorem rl_H {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {p : BitVec 64} {xs : List (BitVec 64)}, RL (ctxH C H') H p xs → RL C H p xs
  | _, [], h => h
  | _, _ :: _, ⟨o, nx, h1, h2, h3, h4, h5⟩ => ⟨o, nx, h1, h2, h3, h4, rl_H h5⟩

theorem rl_toH {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {p : BitVec 64} {xs : List (BitVec 64)}, RL C H p xs → RL (ctxH C H') H p xs
  | _, [], h => h
  | _, _ :: _, ⟨o, nx, h1, h2, h3, h4, h5⟩ => ⟨o, nx, h1, h2, h3, h4, rl_toH h5⟩

theorem rl_empty (C : Ctx) (H : List (BitVec 64)) : RL C H 0 [] := rfl

/-! ## `revBlk` -/

def rvP := ofString "rv_p"
def rvN := ofString "rv_n"
def rvQ := ofString "rv_q"
def rvO := ofString "rv_o"
def rvI := ofString "rv_i"
def rvX := ofString "rv_x"
def fRvb := ofString "revBlk"

def rvbParams : List MlS := [rvP]
def rvbLocals : List MlS := [rvN, rvQ, rvO, rvI, rvX]

def rvCount : ProgHOL 64 :=
  .while (.cmp .notEqual (vv rvQ) (.const 0))
    (.seq (.assign .local rvN (.op .add [vv rvN, .const 1])) (.assign .local rvQ (.load .one (.op .add [vv rvQ, .const 8]))))

def rvFill : ProgHOL 64 :=
  .while (.cmp .notEqual (vv rvQ) (.const 0))
    (.seq (.assign .local rvX (.load .one (vv rvQ)))
    (.seq (.store (.op .add [vv rvO, .shift .lsl (vv rvI) (.const 3)]) (vv rvX))
    (.seq (.assign .local rvI (.op .sub [vv rvI, .const 1])) (.assign .local rvQ (.load .one (.op .add [vv rvQ, .const 8]))))))

def rvbCore (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local rvN (.const 0)) (.seq (.assign .local rvQ (vv rvP)) (.seq rvCount
  (.ite (.shift .lsr (vv rvN) (.const 58)) hang
  (allocP C rvO (.shift .lsl (.op .add [vv rvN, .const 1]) (.const 3))
  (.seq (.store (vv rvO) (vv rvN))
  (.seq (.assign .local rvI (vv rvN)) (.seq (.assign .local rvQ (vv rvP)) (.seq rvFill (.return (vv rvO))))))))))

def rvbBody (C : Ctx) : ProgHOL 64 := prologue rvbLocals (rvbCore C)

/-- The image after writing the first `k` of `xs` (`|xs| = n`) at `o + n`, `o + n - 1`, …. -/
def wrH (B : List (BitVec 64)) (o : Nat) (xs : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => B
  | k + 1 => (wrH B o xs k).set (o + xs.length - k) (xs.getD k 0)

theorem wrH_length (B : List (BitVec 64)) (o : Nat) (xs : List (BitVec 64)) : ∀ k, (wrH B o xs k).length = B.length
  | 0 => rfl
  | k + 1 => by simp [wrH, wrH_length B o xs k]

theorem wrH_get (B : List (BitVec 64)) (o : Nat) (xs : List (BitVec 64)) : ∀ k, k ≤ xs.length → ∀ c,
    (wrH B o xs k)[c]? = if o + xs.length - k < c ∧ c ≤ o + xs.length ∧ c < B.length then some (xs.getD (o + xs.length - c) 0)
      else B[c]?
  | 0, _, c => by simp [wrH]; omega
  | k + 1, hk, c => by
    simp only [wrH, List.getElem?_set, wrH_length]
    rw [wrH_get B o xs k (by omega) c]
    by_cases e : o + xs.length - k = c
    · subst e
      rw [if_pos rfl]
      by_cases hl : o + xs.length - k < B.length
      · rw [if_pos hl, if_pos ⟨by omega, by omega, hl⟩]; congr 2; omega
      · rw [if_neg hl, if_neg (by omega)]; exact (List.getElem?_eq_none (by omega)).symm
    · rw [if_neg e]
      by_cases h1 : o + xs.length - k < c ∧ c ≤ o + xs.length ∧ c < B.length
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

section
variable {σ : Type}

theorem hm_shl3' (i : Nat) (hi : 8 * i < 2 ^ 64) : BitVec.ofNat 64 i <<< (3 : Nat) = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq]
  have : i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

/-- `revBlk`'s answer: the reversal as a fresh block. -/
def PostRV (C : Ctx) (xs : List (BitVec 64)) (_ : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ BlkAt H' o xs.reverse ∧ SR (ctxH C H') s' st

theorem postRV_locals (C : Ctx) (xs : List (BitVec 64)) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostRV C xs a w s' st → PostRV C xs a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, h1, h2, h3, h4⟩ => ⟨H', o, h1, h2, h3, sr_of_eq h4 rfl rfl rfl rfl⟩

theorem rvb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rvbLocals → (ctxEnv C ++ rvbParams.zip vals).get x = none :=
  Knot.params_none C rvbLocals rvbParams vals (by decide) (by decide)

theorem rl_ne0 {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {p x : BitVec 64} {xs : List (BitVec 64)}
    (h : RL C H p (x :: xs)) : p ≠ 0 := by
  obtain ⟨o, _, rfl, ho, _⟩ := h
  exact ExSP.cellA_ne0 C hok o ho

theorem sev_ne0 (Γ : Env) (x : MlS) (w : BitVec 64) (hx : Γ.get x = some w) :
    sev Γ (.cmp .notEqual (vv x) (.const 0)) = some (if w ≠ 0 then 1 else 0) := by
  simp only [sev, vv, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1
  by_cases h : w = 0 <;> simp [h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]

theorem step_heapLoadW {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (x : MlS) (e : ExpHOL 64)
    (j : Nat) (w : BitVec 64) (hw : C.H[j]? = some w) (hx : x ∈ D) (he : sev Γ e = some (cellA C j)) :
    Step (Inv (σ := σ) C s Γ M D) (.assign .local x (.load .one e)) (Inv C s ((x, w) :: Γ) M D) := by
  obtain ⟨hj, hjw⟩ := List.getElem?_eq_some_iff.mp hw
  exact hjw ▸ step_heapLoadI x e j hj hx he

/-- The counting loop: afterwards `rvN = |xs|`. -/
theorem count_spec {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (s : AState) (Γ : Env) (D : List MlS) (hD : rvN ∈ D ∧ rvQ ∈ D)
    (xs : List (BitVec 64)) (p : BitVec 64) (hl : xs.length < 2 ^ 62) (hrl : RL C C.H p xs)
    (hN : Γ.get rvN = some 0) (hQ : Γ.get rvQ = some p)
    (hk : ∀ Γ' : Env, Γ'.get rvN = some (BitVec.ofNat 64 xs.length) → (∀ y, y ≠ rvN → y ≠ rvQ → Γ'.get y = Γ.get y) →
      SpecR (Inv C s Γ' [] D) rest s m R) :
    SpecR (Inv C s Γ [] D) (.seq rvCount rest) s m R := by
  let P : LoopPt α → Prop := fun pt => pt.s = s ∧ pt.m = m ∧ pt.C = C ∧ ∃ k q, k ≤ xs.length ∧
    pt.Γ.get rvN = some (BitVec.ofNat 64 k) ∧ pt.Γ.get rvQ = some q ∧ RL C C.H q (xs.drop k) ∧
    ∀ y, y ≠ rvN → y ≠ rvQ → pt.Γ.get y = Γ.get y
  have hp0 : P ⟨C, s, Γ, m⟩ := ⟨rfl, rfl, rfl, 0, p, by omega, hN, hQ, by simpa using hrl, fun _ _ _ => rfl⟩
  refine (specR_whileT (σ := σ) (D := D) P ⟨C, s, Γ, m⟩ hp0 ?_ : _)
  intro pt ⟨hps, hpm, hpC, k, q, hk', hpn, hpq, hrq, hpo⟩ _
  refine ⟨_, sev_ne0 _ rvQ q hpq, fun hw => ?_, fun hw => ?_⟩
  · have hq0 : q = 0 := by
      by_cases h : q = 0
      · exact h
      · simp at hw; exact absurd hw h
    have hkl : k = xs.length := by
      refine Classical.byContradiction fun h => ?_
      have : xs.drop k ≠ [] := by simp; omega
      obtain ⟨x, xs', e⟩ := List.exists_cons_of_ne_nil this
      rw [e] at hrq
      exact rl_ne0 hok hrq hq0
    rw [hps, hpm, hpC]
    exact hk pt.Γ (by rw [hpn, hkl]) hpo
  · have hq0 : q ≠ 0 := by intro h; simp [h] at hw
    have hne : xs.drop k ≠ [] := by intro e; rw [e] at hrq; exact hq0 hrq
    obtain ⟨x, xs', e⟩ := List.exists_cons_of_ne_nil hne
    rw [e] at hrq
    obtain ⟨o, nx, rfl, ho, h3, h4, h5⟩ := hrq
    have hkl : k < xs.length := by
      refine Classical.byContradiction fun h => ?_
      have : xs.drop k = [] := by simp; omega
      rw [this] at e; simp at e
    rw [hpC, hps]
    refine step_mono (step_seq (step_assignI rvN (.op .add [vv rvN, .const 1]) (BitVec.ofNat 64 (k + 1)) hD.1 ?_)
      (step_heapLoadW (C := C) rvQ (.op .add [vv rvQ, .const 8]) (o + 1) nx h4 hD.2 ?_)) (fun t ht => ht) ?_
    · simp only [sev, vv, hpn, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
    · simp +decide [sev, Env.get_cons, hpq]; exact cellA_add8 C o
    · intro t' ht'
      refine ⟨⟨C, s, (rvQ, nx) :: (rvN, BitVec.ofNat 64 (k + 1)) :: pt.Γ, m⟩,
        ⟨rfl, rfl, rfl, k + 1, nx, by omega, by simp +decide [Env.get_cons], by simp [Env.get_cons], ?_,
          fun y h1 h2 => by simp only [Env.get_cons, ite_eq_right h1, ite_eq_right h2]; exact hpo y h1 h2⟩,
        by rw [hpm], ht'⟩
      have : xs.drop (k + 1) = xs' := by
        rw [← List.drop_drop, e]; rfl
      rw [this]; exact h5

theorem rv_addr (C : Ctx) (o i : Nat) (h : 8 * (o + i) < 2 ^ 64) :
    cellA C o + BitVec.ofNat 64 i <<< (3 : Nat) = cellA C (o + i) := by
  have e : BitVec.ofNat 64 i <<< (3 : Nat) = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
  rw [e]; simp only [cellA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

/-- The filling loop over the image `C.H` (the block's header at `o`, the list's nodes below `o`). -/
theorem fill_spec {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (s : AState) (Γ : Env) (D : List MlS) (hD : rvX ∈ D ∧ rvI ∈ D ∧ rvQ ∈ D)
    (xs : List (BitVec 64)) (p : BitVec 64) (o : Nat) (H0 : List (BitVec 64)) (hH0 : H0.length ≤ o)
    (hagr : ∀ j, j < H0.length → C.H[j]? = H0[j]?) (hrl : RL C H0 p xs) (hfit : o + xs.length < C.H.length)
    (hHN : C.H.length ≤ C.HN)
    (hO : Γ.get rvO = some (cellA C o)) (hI : Γ.get rvI = some (BitVec.ofNat 64 xs.length)) (hQ : Γ.get rvQ = some p)
    (hk : ∀ Γ' : Env, (∀ y, y ≠ rvX → y ≠ rvI → y ≠ rvQ → Γ'.get y = Γ.get y) →
      SpecR (Inv (ctxH C (wrH C.H o xs xs.length)) s Γ' [] D) rest s m R) :
    SpecR (Inv C s Γ [] D) (.seq rvFill rest) s m R := by
  let P : LoopPt α → Prop := fun pt => pt.s = s ∧ pt.m = m ∧ ∃ k q, k ≤ xs.length ∧
    pt.C = ctxH C (wrH C.H o xs k) ∧ pt.Γ.get rvI = some (BitVec.ofNat 64 (xs.length - k)) ∧
    pt.Γ.get rvQ = some q ∧ RL C H0 q (xs.drop k) ∧ ∀ y, y ≠ rvX → y ≠ rvI → y ≠ rvQ → pt.Γ.get y = Γ.get y
  have e0 : ctxH C (wrH C.H o xs 0) = C := by cases C; rfl
  have hp0 : P ⟨ctxH C (wrH C.H o xs 0), s, Γ, m⟩ :=
    ⟨rfl, rfl, 0, p, by omega, rfl, by simpa using hI, hQ, by simpa using hrl, fun _ _ _ _ => rfl⟩
  rw [← e0]
  refine (specR_whileT (σ := σ) (D := D) P ⟨ctxH C (wrH C.H o xs 0), s, Γ, m⟩ hp0 ?_ : _)
  intro pt ⟨hps, hpm, k, q, hk', hpC, hpi, hpq, hrq, hpo⟩ _
  have hwl := wrH_length C.H o xs k
  refine ⟨_, sev_ne0 _ rvQ q hpq, fun hw => ?_, fun hw => ?_⟩
  · have hq0 : q = 0 := by
      by_cases h : q = 0
      · exact h
      · simp at hw; exact absurd hw h
    have hkl : k = xs.length := by
      refine Classical.byContradiction fun h => ?_
      have : xs.drop k ≠ [] := by simp; omega
      obtain ⟨x, xs', e⟩ := List.exists_cons_of_ne_nil this
      rw [e] at hrq
      exact rl_ne0 hok hrq hq0
    subst hkl
    rw [hps, hpm, hpC]
    exact hk pt.Γ hpo
  · have hq0 : q ≠ 0 := by intro h; simp [h] at hw
    have hne : xs.drop k ≠ [] := by intro e; rw [e] at hrq; exact hq0 hrq
    obtain ⟨x, xs', e⟩ := List.exists_cons_of_ne_nil hne
    rw [e] at hrq
    obtain ⟨oq, nx, rfl, hoq, h3, h4, h5⟩ := hrq
    have hkl : k < xs.length := by
      refine Classical.byContradiction fun h => ?_
      have : xs.drop k = [] := by simp; omega
      rw [this] at e; simp at e
    have hxk : xs.getD k 0 = x := by
      have := congrArg List.head? e
      rw [List.head?_drop] at this
      simp [List.getD, this]
    have hoqH : oq + 1 < H0.length := (List.getElem?_eq_some_iff.mp h4).1
    have hcur : ∀ j, j < H0.length → (wrH C.H o xs k)[j]? = H0[j]? := by
      intro j hj; rw [wrH_get C.H o xs k (by omega) j, ite_eq_right (by omega)]; exact hagr j hj
    rw [hpC, hps]
    refine step_mono (step_seq (step_heapLoadW (C := ctxH C (wrH C.H o xs k)) rvX (vv rvQ) oq x
        (by show (wrH C.H o xs k)[oq]? = _; rw [hcur oq (by omega)]; exact h3) hD.1 (by simp [sev, vv, hpq]; rfl))
      (step_seq (step_heapStoreI (C := ctxH C (wrH C.H o xs k)) (ctxOK_H hok _)
        (.op .add [vv rvO, .shift .lsl (vv rvI) (.const 3)]) (vv rvX) (o + xs.length - k)
        (by show _ < (wrH C.H o xs k).length; omega) x ?_ (by simp [sev, vv, Env.get_cons]))
      (step_seq (step_assignI rvI (.op .sub [vv rvI, .const 1]) (BitVec.ofNat 64 (xs.length - (k + 1))) hD.2.1 ?_)
        (step_heapLoadW (C := ctxH C ((wrH C.H o xs k).set (o + xs.length - k) x)) rvQ (.op .add [vv rvQ, .const 8])
          (oq + 1) nx ?_ hD.2.2 ?_)))) (fun t ht => ht) ?_
    · have hfit' : 8 * (o + (xs.length - k)) < 2 ^ 64 := by have := hok.heapLay; omega
      have hO' : pt.Γ.get rvO = some (cellA C o) := by rw [hpo rvO (by decide) (by decide) (by decide)]; exact hO
      have e1 : cellA C o + BitVec.ofNat 64 (xs.length - k) <<< (3 : Nat) = cellA C (o + xs.length - k) := by
        rw [rv_addr C o _ hfit']; congr 1; omega
      have e2 : sev ((rvX, x) :: pt.Γ) (.op .add [vv rvO, .shift .lsl (vv rvI) (.const 3)]) =
          some (cellA C o + BitVec.ofNat 64 (xs.length - k) <<< (3 : BitVec 64).toNat) := by
        simp only [sev, vv, Env.get_cons]
        simp +decide only [ite_false, hO', hpi, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
          show (3 : BitVec 64).toNat < 64 by decide, ite_true]
      rw [e2]; exact congrArg some e1
    · simp only [sev, vv, Env.get_cons, hpi, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      simp +decide only [ite_false, ite_true, hpi, Option.bind_some, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub]; omega
    · show ((wrH C.H o xs k).set (o + xs.length - k) x)[oq + 1]? = _
      rw [List.getElem?_set_ne (by omega), hcur (oq + 1) hoqH]; exact h4
    · simp +decide [sev, Env.get_cons, hpq]; exact cellA_add8 C oq
    · intro t' ht'
      refine ⟨⟨ctxH C (wrH C.H o xs (k + 1)), s, (rvQ, nx) :: (rvI, BitVec.ofNat 64 (xs.length - (k + 1))) ::
          (rvX, x) :: pt.Γ, m⟩,
        ⟨rfl, rfl, k + 1, nx, by omega, rfl, by simp +decide [Env.get_cons], by simp [Env.get_cons], ?_,
          fun y h1 h2 h3 => by simp only [Env.get_cons, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; exact hpo y h1 h2 h3⟩,
        by rw [hpm], ?_⟩
      · have : xs.drop (k + 1) = xs' := by rw [← List.drop_drop, e]; rfl
        rw [this]; exact h5
      · have ew : wrH C.H o xs (k + 1) = (wrH C.H o xs k).set (o + xs.length - k) x := by
          simp only [wrH, hxk]
        rw [ew]; exact ht'

/-- **`revBlk`**: the reversal of the cons list at `p`, as a fresh block. -/
theorem rvb_spec (C : Ctx) (hok : CtxOK C) (s : AState) (H : List (BitVec 64)) (p : BitVec 64)
    (xs : List (BitVec 64)) (hrl : RL C H p xs) (hl : xs.length < 2 ^ 62) :
    SpecR (σ := σ) (Pre (ctxH C H) s (rvbParams.zip [p])) (rvbBody C) s (pure ()) (PostRV (ctxH C H) xs) := by
  refine specR_prologue (postRV_locals _ _) (rvb_none _ _) ?_
  unfold rvbCore
  have hD : rvN ∈ ctxLocals ++ rvbLocals ∧ rvQ ∈ ctxLocals ++ rvbLocals ∧ rvO ∈ ctxLocals ++ rvbLocals ∧
      rvI ∈ ctxLocals ++ rvbLocals ∧ rvX ∈ ctxLocals ++ rvbLocals := by decide
  refine specR_assignI rvN (.const 0) 0 hD.1 rfl ?_
  refine specR_assignI rvQ (vv rvP) p hD.2.1 (by simp +decide [sev, Env.get, rvbParams, ctxEnv]) ?_
  refine specR_dropMem ?_
  refine count_spec (ctxH C H) (ctxOK_H hok H) s _ _ ⟨hD.1, hD.2.1⟩ xs p (by omega) (rl_toH hrl)
    (by simp +decide [Env.get]) (by simp +decide [Env.get]) (fun Γ1 hN1 hΓ1 => ?_)
  refine specR_ifI _ (BitVec.ofNat 64 xs.length >>> (58 : Nat)) (by simp [sev, vv, hN1]) (fun _ => specR_hangI)
    (fun h58 => ?_)
  have hl58 : xs.length < 2 ^ 58 := by
    have := congrArg BitVec.toNat h58
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)] at this
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [h0] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 58)).mp this
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : H.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  refine specR_fact (F := 8 * (xs.length + 1) < 2 ^ 64) (fun _ _ => by omega) (fun h8 => ?_)
  refine specR_allocI (C := ctxH C H) rvO (.shift .lsl (.op .add [vv rvN, .const 1]) (.const 3)) (xs.length + 1) h8 hD.2.2.1
    (fun w => by
      simp only [sev, vv, Env.get_cons, show (3 : BitVec 64).toNat = 3 from rfl, show (3 : Nat) < 64 by decide, ite_true]
      simp +decide only [ite_false, hN1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat, hm_shl3' _ (by omega)])
    (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : H <+: H1 := hp1
  have hroom' : H1.length + (xs.length + 1) ≤ C.HN := hroom
  have hL1 := hp1'.length_le
  change SpecR (Inv (ctxH C (H1 ++ ws)) s ((rvO, cellA C H1.length) :: Γ1) _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (vv rvO) (vv rvN) H1.length (by show _ < (H1 ++ ws).length; simp; omega)
    (BitVec.ofNat 64 xs.length) (by simp <;> rfl) (by simp [sev, vv, Env.get_cons]; rw [ite_eq_right (by decide)]; exact hN1) ?_
  refine specR_assignI rvI (vv rvN) (BitVec.ofNat 64 xs.length) hD.2.2.2.1
    (by simp [sev, vv, Env.get_cons]; rw [ite_eq_right (by decide)]; exact hN1) ?_
  refine specR_assignI rvQ (vv rvP) p hD.2.1 (by
    simp [sev, vv, Env.get_cons]; rw [ite_eq_right (by decide), ite_eq_right (by decide),
      hΓ1 rvP (by decide) (by decide)]; simp +decide [Env.get, rvbParams, ctxEnv]) ?_
  have hB : ((H1 ++ ws).set H1.length (BitVec.ofNat 64 xs.length)).length = H1.length + (xs.length + 1) := by simp [hws]
  have hBa : ∀ j, j < H.length → ((H1 ++ ws).set H1.length (BitVec.ofNat 64 xs.length))[j]? = H[j]? := by
    intro j hj
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega)]
    obtain ⟨r, rfl⟩ := hp1'; exact List.getElem?_append_left hj
  refine fill_spec (ctxH C ((H1 ++ ws).set H1.length (BitVec.ofNat 64 xs.length))) (ctxOK_H hok _) s _ _
    ⟨hD.2.2.2.2, hD.2.2.2.1, hD.2.1⟩ xs p H1.length H (by omega) hBa (rl_toH hrl)
    (by show H1.length + xs.length < ((H1 ++ ws).set H1.length (BitVec.ofNat 64 xs.length)).length; rw [hB]; omega)
    (by show ((H1 ++ ws).set H1.length (BitVec.ofNat 64 xs.length)).length ≤ C.HN; rw [hB]; omega)
    (by simp +decide [Env.get_cons]; rfl) (by simp +decide [Env.get_cons]) (by simp +decide [Env.get_cons]) (fun Γ2 hΓ2 => ?_)
  generalize hB0 : (H1 ++ ws).set H1.length (BitVec.ofNat 64 xs.length) = B0 at hB hBa
  change SpecR (Inv (ctxH C (wrH B0 H1.length xs xs.length)) s Γ2 [] _) _ _ _ _
  have hwg := wrH_get B0 H1.length xs xs.length (Nat.le_refl _)
  have hwl := wrH_length B0 H1.length xs xs.length
  have hgl : (wrH B0 H1.length xs xs.length).length = H1.length + (xs.length + 1) := by rw [hwl, hB]
  have hL1' : H.length ≤ H1.length := hp1'.length_le
  refine specR_returnI _ (cellA C H1.length)
    (by simp only [sev, vv]; rw [hΓ2 rvO (by decide) (by decide) (by decide)]; simp +decide [Env.get_cons]) (fun t ht => ?_)
  refine ⟨wrH B0 H1.length xs xs.length, H1.length, img_prefix H _ (by omega)
    (fun j hj => by rw [hwg, ite_eq_right (by omega)]; exact hBa j hj), rfl, ⟨?_, fun i hi => ?_⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  · rw [hwg, ite_eq_right (by omega), ← hB0, List.getElem?_set_self (by simp [hws])]; simp
  · simp only [List.length_reverse] at hi
    rw [hwg, ite_eq_left (by omega), List.getElem_reverse]
    simp only [List.getD_eq_getElem?_getD, Option.some.injEq]
    rw [List.getElem?_eq_getElem (by omega)]; simp; congr 1; omega

end

end ConPanqueque.T.ExRL
