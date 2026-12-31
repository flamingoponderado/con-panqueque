import ConPanqueque.Lift.Trial.RcDc1
import ConPanqueque.Lift.Trial.RdSt

/-!
# Trial: the saved records

A declaration's line is copied when it is read, and read again when it is checked.  **`SvRow`**: a saved record: its text, what con-leche makes of it, and the nodes of its expressions.  **`Saved`**: there is one for every declaration of con-leche's state.  Both stay when the tables grow (`SvZ.keep`), and a record's line adds one (`Saved.push`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- con-leche's tables have grown. -/
structure StLe (a b : StateD) : Prop where
  names : ∀ i x, a.names.get? i = some x → b.names.get? i = some x
  levels : ∀ i x, a.levels.get? i = some x → b.levels.get? i = some x
  exprs : ∀ i x, a.exprs.get? i = some x → b.exprs.get? i = some x

theorem StLe.refl (a : StateD) : StLe a a := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
theorem StLe.trans {a b c : StateD} (h : StLe a b) (h' : StLe b c) : StLe a c :=
  ⟨fun i x e => h'.names i x (h.names i x e), fun i x e => h'.levels i x (h.levels i x e), fun i x e => h'.exprs i x (h.exprs i x e)⟩

/-- The expressions of a declaration's line, in the order of the text. -/
def dcEs : DeclRec → List Nat
  | .ax cv _ => [cv.type]
  | .quot cv _ => [cv.type]
  | .thm cv v => [cv.type, v]
  | .defn cv v _ _ => [cv.type, v]
  | .opaq cv v _ => [cv.type, v]
  | .ind tys cts rcs => cts.map (·.cv.type) ++ (rcs.flatMap fun r => r.rules.map (·.rhs) ++ [r.cv.type]) ++ tys.map (·.cv.type)

def rkrA (r : Nat) : W := 309237645312 + nw r <<< (5 : Nat)
def rkxoA (r : Nat) : W := 313398394880 + nw r <<< (2 : Nat)

theorem rkrA_nat {r : Nat} (h : r ≤ 33554432) : (rkrA r).toNat = 309237645312 + 32 * r := by
  unfold rkrA; rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (309237645312 : W).toNat = 309237645312 from rfl]; omega
theorem rkxoA_nat {r : Nat} (h : r ≤ 33554432) : (rkxoA r).toNat = 313398394880 + 4 * r := by
  unfold rkxoA; rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (313398394880 : W).toNat = 313398394880 from rfl]; omega

/-- **A saved record**: row `r` stands for the declaration `D`; its text is below `lf`, its pairs are below `x`; it is not marked as built-in, and its text is what `Ok` says. -/
def SvRow (C : Ctx) (Ok : List UInt8 → Prop) (m : W → W) (A : Atoms) (B : Nat) (st : StateD) (lf x r : Nat) (D : Declaration) : Prop :=
  ∃ (a k : Nat) (l : List UInt8) (d : DeclRec) (st0 : StateD),
    Ok l ∧ (∃ fl, ld32 C m (rkrA r + 28) = some fl ∧ fl &&& 256 = 0) ∧ m (rkrA r) = nw a ∧ 314606354432 ≤ a ∧ a % 8 = 0 ∧ a + l.length + 9 ≤ lf ∧ LnAt m (nw a) l (.decl d) ∧ Bt m (nw a) (l.length + 1) = 0 ∧
    StLe st0 st ∧ declOf st0.lk d = .ok (.inl D) ∧
    ld32 C m (rkxoA r) = some (nw k) ∧ ld32 C m (rkxoA (r + 1)) = some (nw (k + (dcEs d).length)) ∧ k + (dcEs d).length ≤ x ∧
    ∀ j (h : j < (dcEs d).length), ∃ w e, m (pxA (k + j)) = pairW (dcEs d)[j] w ∧ st0.exprs.get? (dcEs d)[j] = some e ∧ Den C m A B w e

/-- **The saved records**: `nb` built-in ones, then con-leche's declarations. -/
structure Saved (C : Ctx) (Ok : List UInt8 → Prop) (nb : Nat) (m : W → W) (A : Atoms) (B : Nat) (st : StateD) : Prop where
  n : m 68719478368 = nw (nb + st.decls.size)
  cap : nb + st.decls.size ≤ 33554431
  /-- the next record's pairs begin where the last one's end -/
  bd : ld32 C m (rkxoA (nb + st.decls.size)) = some (m 68719479176)
  ex : ∃ lf x, m 68719478408 = nw lf ∧ lf % 8 = 0 ∧ 314606354432 ≤ lf ∧ lf ≤ 317827579904 ∧ m 68719479176 = nw x ∧ x ≤ 33554416 ∧
    ∀ r (h : r < st.decls.size), SvRow C Ok m A B st lf x (nb + r) st.decls[r]

/-- The words of the saved records. -/
def SvW (q : W) : Prop := q.toNat = 68719478368 ∨ q.toNat = 68719478408 ∨ q.toNat = 68719479176 ∨ (309237645312 ≤ q.toNat ∧ q.toNat < 310311387136) ∨ (312995741696 ≤ q.toNat ∧ q.toNat < 313532612608) ∨ (314606354432 ≤ q.toNat ∧ q.toNat < 317827579904)

section
variable {C : Ctx} {Ok : List UInt8 → Prop} {m m' : W → W} {A A' : Atoms} {B B' nb : Nat} {st st' : StateD} {lf x lf' x' r : Nat} {D : Declaration}

/-- A row does not see what lies beyond it. -/
theorem SvRow.keep (h : SvRow C Ok m A B st lf x r D) (_hr : r < 33554432) (_hx : x ≤ 33554416) (hlf : lf ≤ 317827579904) (hs : StLe st st') (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e) (h0 : ld32 C m' (rkrA r + 28) = ld32 C m (rkrA r + 28)) (h1 : m' (rkrA r) = m (rkrA r))
    (h2 : ld32 C m' (rkxoA r) = ld32 C m (rkxoA r)) (h2' : ld32 C m' (rkxoA (r + 1)) = ld32 C m (rkxoA (r + 1))) (h3 : ∀ j, j < x → m' (pxA j) = m (pxA j)) (h4 : ∀ q : W, 314606354432 ≤ q.toNat → q.toNat < lf → m' q = m q) (l1 : lf ≤ lf') (l2 : x ≤ x') : SvRow C Ok m' A' B' st' lf' x' r D := by
  obtain ⟨a, k, l, d, st0, ok, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a9', a10, a11⟩ := h
  have b : ∀ j, j < l.length + 9 → Bt m' (nw a) j = Bt m (nw a) j := fun j hj => by
    have an : (nw a).toNat = a := nw64 (by omega)
    have e := off_nat (p := nw a) (k := j) (by omega)
    have a8 := align8_toNat (nw a + nw j)
    unfold Bt byt; rw [h4 _ (by omega) (by omega)]
  refine ⟨a, k, l, d, st0, ok, by rw [h0]; exact a0, h1.trans a1, a2, a3, by omega, { a5 with ats := fun i hi => ?_ }, (b _ (by omega)).trans a6, a7.trans hs, a8, h2.trans a9, h2'.trans a9', by omega, fun j hj => ?_⟩
  · have := a5.ats i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [Nat.zero_add] at this ⊢
    rw [b _ (by omega)]; exact this
  · obtain ⟨w, e, b1, b2, b3⟩ := a11 j hj
    exact ⟨w, e, (h3 _ (by omega)).trans b1, b2, hd _ _ b3⟩

/-- **One more record.** -/
theorem Saved.push (h : Saved C Ok nb m A B st) {lf x : Nat} (e1 : m 68719478408 = nw lf) (e3 : lf ≤ 317827579904) (e5 : m 68719479176 = nw x) (hN : nb + st.decls.size < 33554431) (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e)
    (n' : m' 68719478368 = nw (nb + st.decls.size + 1)) (l1 : lf ≤ lf') (l2 : lf' % 8 = 0) (l3 : lf' ≤ 317827579904) (l4 : m' 68719478408 = nw lf') (x1 : x ≤ x') (x2 : x' ≤ 33554416) (x3 : m' 68719479176 = nw x')
    (o0 : ∀ r, r < nb + st.decls.size → ld32 C m' (rkrA r + 28) = ld32 C m (rkrA r + 28)) (o1 : ∀ r, r < nb + st.decls.size → m' (rkrA r) = m (rkrA r)) (o2 : ∀ r, r ≤ nb + st.decls.size → ld32 C m' (rkxoA r) = ld32 C m (rkxoA r)) (b' : ld32 C m' (rkxoA (nb + st.decls.size + 1)) = some (nw x')) (o3 : ∀ j, j < x → m' (pxA j) = m (pxA j)) (o4 : ∀ q : W, 314606354432 ≤ q.toNat → q.toNat < lf → m' q = m q)
    {st' : StateD} (hs : StLe st st') (hD : st'.decls = st.decls.push D) (hr : SvRow C Ok m' A' B' st' lf' x' (nb + st.decls.size) D) : Saved C Ok nb m' A' B' st' := by
  obtain ⟨lf0, x0, f1, f2, f3, f4, f5, f6, f7⟩ := h.ex
  obtain rfl : lf0 = lf := nw_inj' (by omega) (by omega) (f1.symm.trans e1)
  have hx : x < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans x1 x2) (by decide)
  obtain rfl : x0 = x := nw_inj' (by omega) hx (f5.symm.trans e5)
  have sz : st'.decls.size = st.decls.size + 1 := by rw [hD, Array.size_push]
  refine ⟨by rw [sz]; exact n', by omega, by rw [sz, x3]; exact b', lf', x', l4, l2, by omega, l3, x3, x2, fun r hr' => ?_⟩
  by_cases c : r < st.decls.size
  · have := (f7 r c).keep (m' := m') (st' := st') (A' := A') (B' := B') (lf' := lf') (x' := x') (by omega) f6 f4 hs hd (o0 _ (by omega)) (o1 _ (by omega)) (o2 _ (by omega)) (o2 _ (by omega)) o3 o4 l1 x1
    simpa only [hD, Array.getElem_push_lt c] using this
  · obtain rfl : r = st.decls.size := by omega
    simpa only [hD, Array.getElem_push_eq] using hr

/-- What the built-in records' words are: their rows, their pairs, their text. -/
structure PvW (C : Ctx) (nb x0 y0 : Nat) (m m' : W → W) : Prop where
  row : ∀ q : W, 309237645312 ≤ q.toNat → q.toNat < 309237645312 + 32 * nb → m' q = m q
  xo : ∀ r, r ≤ nb → ld32 C m' (rkxoA r) = ld32 C m (rkxoA r)
  px : ∀ j, j < x0 → m' (pxA j) = m (pxA j)
  txt : ∀ q : W, 314606354432 ≤ q.toNat → q.toNat < y0 → m' q = m q

/-- **What the driver keeps of the records**: the saved ones, whatever `Pv` says of the built-in ones, and a cell. -/
structure SvZ (C : Ctx) (Ok : List UInt8 → Prop) (nb x0 y0 : Nat) (Pv : (W → W) → Atoms → Nat → Prop) (m : W → W) (A : Atoms) (B : Nat) (st : StateD) : Prop where
  sv : Saved C Ok nb m A B st
  x0 : x0 ≤ (m 68719479176).toNat
  y0 : y0 ≤ (m 68719478408).toNat
  pv : Pv m A B
  nn : (m 68719478376).toNat ≤ 134217728

/-- The words of all that. -/
def ZW (q : W) : Prop := SvW q ∨ q.toNat = 68719478376

theorem SvZ.keepP {x0 y0 : Nat} {Pv : (W → W) → Atoms → Nat → Prop} (hP : ∀ m m' A A' B B', A.Ext A' → (∀ w e, Den C m A B w e → Den C m' A' B' w e) → PvW C nb x0 y0 m m' → Pv m A B → Pv m' A' B')
    (h : SvZ C Ok nb x0 y0 Pv m A B st) (ha : A.Ext A') (hs : StLe st st') (hD : st'.decls = st.decls) (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e) (o : ∀ q, ZW q → ¬ RcP q → m' q = m q) (px : ∀ j, j < (m 68719479176).toNat → m' (pxA j) = m (pxA j)) :
    SvZ C Ok nb x0 y0 Pv m' A' B' st' := by
  have k0 : (68719479184 : W).toNat = 68719479184 := rfl
  have o : ∀ q, ZW q → q.toNat ≠ 68719479184 → ¬ (312995741696 ≤ q.toNat ∧ q.toNat < 313264177152) → m' q = m q := fun q h1 h2 h3 => o q h1 fun c => c.elim (fun c => h2 (by rw [c]; exact k0)) h3
  have ex := o 68719479176 (.inl (.inr (.inr (.inl rfl)))) (by decide) (by decide)
  have enn := o 68719478376 (.inr rfl) (by decide) (by decide)
  have hc := h.sv.cap
  obtain ⟨lf, x, e1, e2, e3, e4, e5, e6, e7⟩ := h.sv.ex
  have hx0 := h.x0
  have hy0 := h.y0
  have elf := o 68719478408 (.inl (.inr (.inl rfl))) (by decide) (by decide)
  rw [e5, nw64 (by omega)] at hx0 px
  have hsv : Saved C Ok nb m' A' B' st' := by
    refine ⟨by rw [hD]; exact (o _ (.inl (.inl rfl)) (by decide) (by decide)).trans h.sv.n, by rw [hD]; exact hc, ?_, lf, x, (o _ (.inl (.inr (.inl rfl))) (by decide) (by decide)).trans e1, e2, e3, e4, ex.trans e5, e6, fun r hr => ?_⟩
    · have r2 := rkxoA_nat (r := nb + st.decls.size) (by omega)
      have r3 := align8_toNat (rkxoA (nb + st.decls.size))
      rw [hD, ex]; exact (ld32_congr (by omega) (o _ (by unfold ZW SvW; omega) (by omega) (by omega))).trans h.sv.bd
    have hr' : r < st.decls.size := by rw [hD] at hr; exact hr
    have r2' := rkxoA_nat (r := nb + r + 1) (by omega)
    have r3' := align8_toNat (rkxoA (nb + r + 1))
    have r1 := rkrA_nat (r := nb + r) (by omega)
    have r2 := rkxoA_nat (r := nb + r) (by omega)
    have r3 := align8_toNat (rkxoA (nb + r))
    have r4 : (rkrA (nb + r) + 28).toNat = 309237645312 + 32 * (nb + r) + 28 := by rw [BitVec.toNat_add, r1, show (28 : W).toNat = 28 from rfl]; omega
    have r5 := align8_toNat (rkrA (nb + r) + 28)
    have := (e7 r hr').keep (m' := m') (st' := st') (A' := A') (B' := B') (lf' := lf) (x' := x) (by omega) e6 e4 hs hd (ld32_congr (by rw [r4]; omega) (o _ (by unfold ZW SvW; omega) (by omega) (by omega))) (o _ (by unfold ZW SvW; omega) (by omega) (by omega))
      (ld32_congr (by omega) (o _ (by unfold ZW SvW; omega) (by omega) (by omega))) (ld32_congr (by omega) (o _ (by unfold ZW SvW; omega) (by omega) (by omega))) px (fun q q1 q2 => o q (by unfold ZW SvW; omega) (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _)
    simpa only [hD] using this
  refine ⟨hsv, by rw [ex]; exact h.x0, by rw [elf]; exact h.y0, hP _ _ _ _ _ _ ha hd ⟨fun q q1 q2 => o q (by unfold ZW SvW; omega) (by omega) (by omega), fun r hr => ?_, fun j hj => px j (by omega), fun q q1 q2 => o q (by rw [e1, nw64 (by omega)] at hy0; unfold ZW SvW; omega) (by omega) (by omega)⟩ h.pv,
    by rw [enn]; exact h.nn⟩
  have r2 := rkxoA_nat (r := r) (by omega)
  have r3 := align8_toNat (rkxoA r)
  exact ld32_congr (by omega) (o _ (by unfold ZW SvW; omega) (by omega) (by omega))

theorem SvZ.keep {x0 y0 : Nat} {Pv : (W → W) → Atoms → Nat → Prop} (hP : ∀ m m' A A' B B', A.Ext A' → (∀ w e, Den C m A B w e → Den C m' A' B' w e) → PvW C nb x0 y0 m m' → Pv m A B → Pv m' A' B')
    (h : SvZ C Ok nb x0 y0 Pv m A B st) (ha : A.Ext A') (hs : StLe st st') (hD : st'.decls = st.decls) (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e) (o : ∀ q, ZW q → m' q = m q) : SvZ C Ok nb x0 y0 Pv m' A' B' st' :=
  h.keepP hP ha hs hD hd (fun q hq _ => o q hq) fun j hj => o _ (by
    obtain ⟨lf, x, e1, e2, e3, e4, e5, e6, e7⟩ := h.sv.ex
    rw [e5, nw64 (by omega)] at hj
    have := pxA_nat (k := j) (by omega); unfold ZW SvW; omega)

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.Saved.push
#print axioms ConPanqueque.Lift.Front.SvZ.keep
