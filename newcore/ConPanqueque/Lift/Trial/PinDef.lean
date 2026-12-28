import ConPanqueque.Lift.Trial.SortStep

/-!
# Trial: the pinned tables

What the memory holds of con-leche's basis blocks (`PbAt`, one constant a row) and of the pins of the Nat operations (`PaI`); `D w e`: the word `w` stands for the term `e`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche

theorem nw64' {k : Nat} (h : k < 2 ^ 64) : (nw k).toNat = k := by unfold nw; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The constant, but for its capabilities. -/
def noCaps : ConstantInfo → ConstantInfo
  | .indInfo v _ => .indInfo v {}
  | c => c

/-- The pinned blocks of the text, in its order. -/
def kinds : List BasisKind := [.eqK, .natK, .emptyK, .falseK]

/-- The place of the pinned block `k`. -/
def pbP (k : Nat) : Nat := 301721452544 + 268435456 * k

/-- **A constant's name, level parameters and type**, in a packed row. -/
structure PbCv (C : Ctx) (nl : Nat → List Name → Prop) (f : Nat → Name) (nnm : Nat) (m : W → W) (D : W → Expr → Prop) (a kd : Nat) (cv : ConstantVal) : Prop where
  kind : ld32 C m (nw a) = some (nw kd)
  name : ∃ i, i < nnm ∧ f i = cv.name ∧ ld32 C m (nw (a + 4)) = some (nw i)
  lps : ∃ q, q < 2 ^ 28 ∧ nl q cv.levelParams ∧ ld32 C m (nw (a + 8)) = some (nw q)
  nlps : ld32 C m (nw (a + 12)) = some (nw cv.levelParams.length)
  type : ∃ w, ld32 C m (nw (a + 16)) = some w ∧ D w cv.type

/-! ## The rows -/

/-- A name's id in a cell. -/
def IdAt (C : Ctx) (f : Nat → Name) (nnm : Nat) (m : W → W) (a : Nat) (n : Name) : Prop := ∃ i, i < nnm ∧ f i = n ∧ ld32 C m (nw a) = some (nw i)

/-- A packed rule. -/
structure PbRu (C : Ctx) (f : Nat → Name) (nnm : Nat) (m : W → W) (D : W → Expr → Prop) (a : Nat) (u : RecRule) : Prop where
  ctor : IdAt C f nnm m a u.ctor
  nf : ld32 C m (nw (a + 4)) = some (nw u.nfields)
  nfl : u.nfields < 2 ^ 32
  rhs : ∃ w, ld32 C m (nw (a + 8)) = some w ∧ D w u.rhs
  plain : u.fire = .plain

/-- **A packed row**; `Ru y u`: rule `y` of the block is `u`. -/
def PbRow (C : Ctx) (nl : Nat → List Name → Prop) (f : Nat → Name) (nnm : Nat) (m : W → W) (D : W → Expr → Prop) (Ru : Nat → RecRule → Prop) (a : Nat) : ConstantInfo → Prop
  | .indInfo cv _ => PbCv C nl f nnm m D a 4 cv
  | .ctorInfo cv nP nF T => PbCv C nl f nnm m D a 5 cv ∧ ld32 C m (nw (a + 20)) = some (nw nP) ∧ nP < 2 ^ 32 ∧ ld32 C m (nw (a + 24)) = some (nw nF) ∧ nF < 2 ^ 32 ∧ IdAt C f nnm m (a + 32) T
  | .recInfo cv mI rP isK rules => PbCv C nl f nnm m D a 6 cv ∧ ld32 C m (nw (a + 20)) = some (nw mI) ∧ mI < 2 ^ 32 ∧ ld32 C m (nw (a + 24)) = some (nw rP) ∧ rP < 2 ^ 32 ∧ ld32 C m (nw (a + 28)) = some (if isK then 1 else 0) ∧
      ld32 C m (nw (a + 36)) = some (nw rules.length) ∧ ∃ r0, ld32 C m (nw (a + 40)) = some (nw r0) ∧ r0 + rules.length ≤ 1048576 ∧ ∀ x (h : x < rules.length), Ru (r0 + x) rules[x]
  | _ => False

/-- **A packed block.** -/
structure PbAt (C : Ctx) (nl : Nat → List Name → Prop) (f : Nat → Name) (nnm : Nat) (m : W → W) (D : W → Expr → Prop) (base : Nat) (cs : List ConstantInfo) : Prop where
  n : m (nw base) = nw cs.length
  nle : cs.length ≤ 98304
  row : ∀ i (h : i < cs.length), PbRow C nl f nnm m D (fun y => PbRu C f nnm m D (base + 67108864 + 12 * y)) (base + 64 + 64 * i) cs[i]

/-- A closed term that the memory holds. -/
def DenK (C : Ctx) (m : W → W) (A : NM.L2.Atoms) (B : Nat) (w : W) (e : Expr) : Prop := Den C m A B w e ∧ e.hasFvar = false

/-- The bytes of slot `k` of set `s`. -/
def ptB (s k : Nat) : Nat := 300648759296 + 65536 * s + 4096 * k

/-- **An entry of the table**: the pin (or 0), the proofs, the constants whose types are asked for. -/
structure PtE (C : Ctx) (m : W → W) (D : W → Expr → Prop) (b : Nat) : Prop where
  pin : ∃ w, ld32 C m (nw b) = some w ∧ (w = 0 ∨ ∃ e, D w e)
  prf : ∃ n, n ≤ 120 ∧ ld32 C m (nw (b + 4)) = some (nw n) ∧ ∀ j, j < n → ∃ w e, ld32 C m (nw (b + (16 + 4 * j))) = some w ∧ D w e
  tys : ∃ n, n ≤ 440 ∧ ld32 C m (nw (b + 8)) = some (nw n) ∧ ∀ j, j < n → ∃ c w e, c < 2 ^ 27 ∧ ld32 C m (nw (b + (512 + 8 * j))) = some (nw c) ∧ ld32 C m (nw (b + (516 + 8 * j))) = some w ∧ D w e

/-- **The table**, its counter and the slot being filled. -/
structure PaI (C : Ctx) (m : W → W) (D : W → Expr → Prop) : Prop where
  tab : ∀ s k, s < 64 → k < 11 → PtE C m D (ptB s k)
  ns : ∃ n, n ≤ 64 ∧ m 68719478848 = nw n
  sl : ∃ k, m 68719478864 = nw k ∧ (k < 11 ∨ k = 4294967295)

/-- The words that `pa_value` writes. -/
def PaW (q : W) : Prop := q.toNat = 68719478848 ∨ q.toNat = 68719478864 ∨ (300648759296 ≤ q.toNat ∧ q.toNat < 300652953600)

section
variable {C : Ctx} {m m' : W → W} {D D' : W → Expr → Prop}

theorem PbCv.keep {nl nl' : Nat → List Name → Prop} {f : Nat → Name} {nnm a kd : Nat} {cv : ConstantVal} (h : PbCv C nl f nnm m D a kd cv) (hn : ∀ p ps, nl p ps → nl' p ps) (hd : ∀ w e, D w e → D' w e)
    (o : ∀ i, i % 4 = 0 → i < 20 → ld32 C m' (nw (a + i)) = ld32 C m (nw (a + i))) : PbCv C nl' f nnm m' D' a kd cv := by
  obtain ⟨h0, ⟨i, a1, a2, a3⟩, ⟨q, b1, b2, b3⟩, c1, ⟨w, d1, d2⟩⟩ := h
  exact ⟨(o 0 (by decide) (by decide)).trans h0, ⟨i, a1, a2, (o 4 (by decide) (by decide)).trans a3⟩, ⟨q, b1, hn _ _ b2, (o 8 (by decide) (by decide)).trans b3⟩, (o 12 (by decide) (by decide)).trans c1, ⟨w, (o 16 (by decide) (by decide)).trans d1, hd _ _ d2⟩⟩

theorem PbRow.keep {nl nl' : Nat → List Name → Prop} {f : Nat → Name} {Ru Ru' : Nat → RecRule → Prop} {nnm a : Nat} {ci : ConstantInfo} (h : PbRow C nl f nnm m D Ru a ci) (hn : ∀ p ps, nl p ps → nl' p ps) (hd : ∀ w e, D w e → D' w e)
    (o : ∀ i, i % 4 = 0 → i < 64 → ld32 C m' (nw (a + i)) = ld32 C m (nw (a + i))) (hr : ∀ y u, y < 1048576 → Ru y u → Ru' y u) : PbRow C nl' f nnm m' D' Ru' a ci := by
  have o' : ∀ i, i % 4 = 0 → i < 20 → ld32 C m' (nw (a + i)) = ld32 C m (nw (a + i)) := fun i i4 hi => o i i4 (by omega)
  cases ci with
  | indInfo cv caps => exact PbCv.keep h hn hd o'
  | ctorInfo cv nP nF T =>
    obtain ⟨h0, h1, h2, h3, h4, ⟨i, i1, i2, i3⟩⟩ := h
    exact ⟨h0.keep hn hd o', (o 20 (by decide) (by decide)).trans h1, h2, (o 24 (by decide) (by decide)).trans h3, h4, ⟨i, i1, i2, (o 32 (by decide) (by decide)).trans i3⟩⟩
  | recInfo cv mI rP isK rules =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, ⟨r0, i1, i2, i3⟩⟩ := h
    exact ⟨h0.keep hn hd o', (o 20 (by decide) (by decide)).trans h1, h2, (o 24 (by decide) (by decide)).trans h3, h4, (o 28 (by decide) (by decide)).trans h5, (o 36 (by decide) (by decide)).trans h6, ⟨r0, (o 40 (by decide) (by decide)).trans i1, i2, fun x hx => hr _ _ (by omega) (i3 x hx)⟩⟩
  | _ => exact h

theorem PtE.keep {b : Nat} (h : PtE C m D b) (hd : ∀ w e, D w e → D' w e) (o : ∀ i, i % 4 = 0 → i < 4096 → ld32 C m' (nw (b + i)) = ld32 C m (nw (b + i))) : PtE C m' D' b := by
  obtain ⟨⟨w, a1, a2⟩, ⟨n, b1, b2, b3⟩, ⟨k, c1, c2, c3⟩⟩ := h
  refine ⟨⟨w, (o 0 rfl (by decide)).trans a1, a2.imp id fun ⟨e, x⟩ => ⟨e, hd _ _ x⟩⟩, ⟨n, b1, (o 4 rfl (by decide)).trans b2, fun j hj => ?_⟩, ⟨k, c1, (o 8 rfl (by decide)).trans c2, fun j hj => ?_⟩⟩
  · obtain ⟨w, e, x1, x2⟩ := b3 j hj
    exact ⟨w, e, (o _ (by omega) (by omega)).trans x1, hd _ _ x2⟩
  · obtain ⟨c, w, e, x0, x1, x2, x3⟩ := c3 j hj
    exact ⟨c, w, e, x0, (o _ (by omega) (by omega)).trans x1, (o _ (by omega) (by omega)).trans x2, hd _ _ x3⟩

theorem PaI.keep (h : PaI C m D) (hd : ∀ w e, D w e → D' w e) (o : ∀ q, PaW q → m' q = m q) : PaI C m' D' := by
  refine ⟨fun s k hs hk => (h.tab s k hs hk).keep hd fun i i4 hi => ?_, ?_, ?_⟩
  · have e : (nw (ptB s k + i)).toNat = ptB s k + i := nw64' (by unfold ptB; omega)
    have := align8_toNat (nw (ptB s k + i))
    unfold ptB at e this
    exact ld32_congr (by unfold ptB; omega) (o _ (by unfold PaW ptB; omega))
  · obtain ⟨n, a, b⟩ := h.ns; exact ⟨n, a, (o _ (.inl rfl)).trans b⟩
  · obtain ⟨n, a, b⟩ := h.sl; exact ⟨n, (o _ (.inr (.inl rfl))).trans a, b⟩

end

section
variable {C : Ctx} {nl nl' : Nat → List Name → Prop} {f : Nat → Name} {nnm base : Nat} {m m' : W → W} {D D' : W → Expr → Prop} {cs ds : List ConstantInfo}

/-- A packed row does not say what the capabilities are. -/
theorem PbRow.caps {Ru : Nat → RecRule → Prop} {a : Nat} {c d : ConstantInfo} (e : noCaps c = noCaps d) (h : PbRow C nl f nnm m D Ru a c) : PbRow C nl f nnm m D Ru a d := by
  cases c <;> cases d <;> first | (cases e; done) | (cases e; exact h)

theorem PbAt.caps (h : PbAt C nl f nnm m D base cs) (e : cs.map noCaps = ds.map noCaps) : PbAt C nl f nnm m D base ds := by
  have l : cs.length = ds.length := by simpa using congrArg List.length e
  refine ⟨by rw [← l]; exact h.n, by rw [← l]; exact h.nle, fun i hi => (h.row i (by omega)).caps ?_⟩
  have := congrArg (fun x => x[i]?) e
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < cs.length by omega)] at this
  exact Option.some.inj this

/-- A packed block stays. -/
theorem PbAt.keep (h : PbAt C nl f nnm m D base cs) (b8 : base % 8 = 0) (b1 : base + 268435456 < 2 ^ 60) (hn : ∀ p ps, nl p ps → nl' p ps) (hd : ∀ w e, D w e → D' w e) (o : ∀ q : W, base ≤ q.toNat → q.toNat < base + 268435456 → m' q = m q) :
    PbAt C nl' f nnm m' D' base cs := by
  have nle := h.nle
  have w : ∀ a : Nat, a % 4 = 0 → base ≤ a → a < base + 268435456 → ld32 C m' (nw a) = ld32 C m (nw a) := fun a a4 a1 a2 => by
    have e : (nw a).toNat = a := nw64' (by omega)
    have := align8_toNat (nw a)
    exact ld32_congr (by omega) (o _ (by omega) (by omega))
  refine ⟨(o _ (by rw [nw64' (by omega)]; exact Nat.le_refl _) (by rw [nw64' (by omega)]; omega)).trans h.n, nle, fun i hi => (h.row i hi).keep hn hd (fun j j4 hj => w _ (by omega) (by omega) (by omega)) fun y u hy hu => ?_⟩
  obtain ⟨⟨i, i1, i2, i3⟩, h2, h3, ⟨x, x1, x2⟩, h5⟩ := hu
  exact ⟨⟨i, i1, i2, (w _ (by omega) (by omega) (by omega)).trans i3⟩, (w _ (by omega) (by omega) (by omega)).trans h2, h3, ⟨x, (w _ (by omega) (by omega) (by omega)).trans x1, hd _ _ x2⟩, h5⟩

/-- No free variables. -/
def ciCl : ConstantInfo → Bool
  | .indInfo cv _ => !cv.type.hasFvar
  | .ctorInfo cv _ _ _ => !cv.type.hasFvar
  | .recInfo cv _ _ _ rules => !cv.type.hasFvar && rules.all fun u => !u.rhs.hasFvar
  | _ => true

theorem PbCv.map {nnm' a kd : Nat} {cv : ConstantVal} (h : PbCv C nl f nnm m D a kd cv) (hle : nnm ≤ nnm') (hn : ∀ p ps, nl p ps → nl' p ps) (hd : ∀ w e, D w e → e.hasFvar = false → D' w e) (hc : (!cv.type.hasFvar) = true) : PbCv C nl' f nnm' m D' a kd cv := by
  obtain ⟨h0, ⟨i, a1, a2, a3⟩, ⟨q, b1, b2, b3⟩, c1, ⟨w, d1, d2⟩⟩ := h
  exact ⟨h0, ⟨i, Nat.lt_of_lt_of_le a1 hle, a2, a3⟩, ⟨q, b1, hn _ _ b2, b3⟩, c1, ⟨w, d1, hd _ _ d2 (by simpa using hc)⟩⟩

/-- **A closed block, read with other terms.** -/
theorem PbAt.map {nnm' : Nat} (h : PbAt C nl f nnm m D base cs) (hle : nnm ≤ nnm') (hn : ∀ p ps, nl p ps → nl' p ps) (hd : ∀ w e, D w e → e.hasFvar = false → D' w e) (hc : cs.all ciCl = true) : PbAt C nl' f nnm' m D' base cs := by
  have ida : ∀ {a n}, IdAt C f nnm m a n → IdAt C f nnm' m a n := fun ⟨i, a1, a2, a3⟩ => ⟨i, Nat.lt_of_lt_of_le a1 hle, a2, a3⟩
  refine ⟨h.n, h.nle, fun i hi => ?_⟩
  have r := h.row i hi
  have c := List.all_eq_true.1 hc _ (List.getElem_mem hi)
  revert r c
  generalize cs[i] = ci
  intro r c
  cases ci with
  | indInfo cv caps => exact PbCv.map r hle hn hd c
  | ctorInfo cv nP nF T =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := r
    exact ⟨h0.map hle hn hd c, h1, h2, h3, h4, ida h5⟩
  | recInfo cv mI rP isK rules =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, ⟨r0, i1, i2, i3⟩⟩ := r
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 c
    refine ⟨h0.map hle hn hd c1, h1, h2, h3, h4, h5, h6, ⟨r0, i1, i2, fun x hx => ?_⟩⟩
    obtain ⟨a1, a2, a3, ⟨w, a4, a5⟩, a6⟩ := i3 x hx
    exact ⟨ida a1, a2, a3, ⟨w, a4, hd _ _ a5 (by simpa using List.all_eq_true.1 c2 _ (List.getElem_mem hx))⟩, a6⟩
  | _ => exact r

theorem kinds_cl : ∀ j (h : j < kinds.length), kinds[j].decls.all ciCl = true := by
  have h : ∀ k ∈ kinds, k.decls.all ciCl = true := by decide +kernel
  exact fun j hj => h _ (List.getElem_mem hj)
end

end ConPanqueque.Lift.Front
