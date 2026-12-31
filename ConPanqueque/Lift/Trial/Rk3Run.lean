import ConPanqueque.Lift.Trial.Rk3Ax
import ConPanqueque.Lift.Trial.Rk3Lit
import ConPanqueque.Lift.Trial.RkAdd

/-!
# Trial: the third phase, `rk_run`

**`Ru3`**: the driver's cells between two records.  **`run3_wp`**: `rk_run` checks one saved record: it sets the reader up for the record's pairs, reads the text again (`hR`: what that does, by the kind), brings the literals' flags up to date and gives back the text of
the records before this one.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State)

variable {σ : Type}

/-- **The driver's cells between two records.** -/
structure Ru3 (m : W → W) : Prop where
  ph : m 68719478344 = 3
  nn : (m 68719483144).toNat ≤ 268435456
  rl : 314606354432 ≤ (m 68719478440).toNat ∧ (m 68719478440).toNat ≤ 317827579904

/-- The words that `rk_run` leaves alone: the text below the record at `a` may be given back. -/
def Kr3 (a : Nat) (q : W) : Prop := Kp3 q ∧ ¬ (68719478432 ≤ q.toNat ∧ q.toNat < 68719478448) ∧ ¬ (68719479168 ≤ q.toNat ∧ q.toNat < 68719479216) ∧ q.toNat ≠ 68719483560 ∧ ¬ (314606354432 ≤ q.toNat ∧ q.toNat < a)

/-- The words that the preparation of a reading writes. -/
def Pr3 (q : W) : Prop := q.toNat = 68719478432 ∨ q.toNat = 68719483496 ∨ q.toNat = 68719483560 ∨ q.toNat = 68719477984 ∨ q.toNat = 68719479200 ∨ q.toNat = 68719479192 ∨ q.toNat = 68719479208 ∨ q.toNat = 68719479168 ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483480

theorem Pr3.sc {q : W} (h : Pr3 q) : Sc3 q := by unfold Pr3 at h; unfold Sc3; exact .inr (.inr (.inr (by omega)))

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s s' : St σ} {m m' : W → W} {r a k : Nat} {l : List UInt8} {d : DeclRec} {st : StateD} {D : Declaration}

/-- The words of a saved record whose text is the `n` bytes at `a`; the word with the flags is not one of them. -/
def RwA (a n : Nat) (q : W) : Prop := (114890375168 ≤ q.toNat ∧ q.toNat < 115964116992) ∨ (309237645312 ≤ q.toNat ∧ q.toNat < 310311387136 ∧ q.toNat % 32 = 0) ∨ (312995741696 ≤ q.toNat ∧ q.toNat < 313264177152) ∨ (313398394880 ≤ q.toNat ∧ q.toNat < 313532612608) ∨ (a ≤ q.toNat + 7 ∧ q.toNat < a + n + 9)

/-- A saved record depends on its words only. -/
theorem Rw3.same (h : Rw3 R m r D a k l d st) (hr : r < 33554431) (o : ∀ q : W, q.toNat % 8 = 0 → RwA a l.length q → m' q = m q) : Rw3 R m' r D a k l d st := by
  have r1 := rkrA_nat (r := r) (by omega)
  have r2 := rkxoA_nat (r := r) (by omega)
  have r3 := rkxoA_nat (r := r + 1) (by omega)
  have r4 : (rkrA r + 28).toNat = 309237645312 + 32 * r + 28 := by rw [BitVec.toNat_add, r1, show (28 : W).toNat = 28 from rfl]; omega
  have a1 := align8_toNat (rkrA r + 28); have a2 := align8_toNat (rkxoA r); have a3 := align8_toNat (rkxoA (r + 1))
  have cp := h.cap; have h1 := h.hi; have h2 := h.lo
  have an : (nw a).toNat = a := nw64 (by omega)
  have b : ∀ j, j < l.length + 9 → Bt m' (nw a) j = Bt m (nw a) j := fun j hj => by
    have e := off_nat (p := nw a) (k := j) (by omega)
    have a8 := align8_toNat (nw a + nw j)
    unfold Bt byt; rw [o _ (by omega) (by unfold RwA; omega)]
  have k0 : (114890375168 : W).toNat = 114890375168 := rfl
  have nr : ∀ u w, u < 268435456 → ld32 C m' (114890375168 + nw u <<< (2 : Nat)) = some w → ld32 C m (114890375168 + nw u <<< (2 : Nat)) = some w := fun u w hu hw => by
    have e : (114890375168 + nw u <<< (2 : Nat) : W).toNat = 114890375168 + 4 * u := by rw [BitVec.toNat_add, shl_nat, nw64 (by omega), k0]; omega
    have a8 := align8_toNat (114890375168 + nw u <<< (2 : Nat))
    exact (ld32_congr (by omega) (o _ (by omega) (by unfold RwA; omega))).symm.trans hw
  have hf : ∃ fl, ld32 C m' (rkrA r + 28) = some fl := by
    obtain ⟨fl, e⟩ := h.fl
    have h4 : (rkrA r + 28).toNat % 4 = 0 := by omega
    rw [ld32_eq C _ h4] at e
    by_cases hd : C.dom (align8 (rkrA r + 28)) = true
    · exact ⟨_, by rw [ld32_eq C _ h4, ite_eq_left hd]⟩
    · rw [ite_eq_right hd] at e; cases e
  refine ⟨hf, (o _ (by omega) (by unfold RwA; omega)).trans h.adr, h.lo, h.hi, { h.ln with ats := fun i hi => ?_ }, (b _ (by omega)).trans h.z, h.dc, fun cv hc u hu => ?_,
    (ld32_congr (by omega) (o _ (by omega) (by unfold RwA; omega))).trans h.x0, (ld32_congr (by omega) (o _ (by omega) (by unfold RwA; omega))).trans h.x1, h.cap, h.idx, fun j hj => ?_, fun u w hu hw => h.nmb u w hu (nr u w hu hw), fun u w hu hw => h.nmu u w hu (nr u w hu hw), fun a b c e => (h.nmk a b c e).imp fun _ q => ⟨q.1, fun u n w hp hn hu hw => q.2 u n w hp hn hu (nr u w hu hw)⟩, h.fv⟩
  · have := h.ln.ats i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [Nat.zero_add] at this ⊢
    rw [b _ (by omega)]; exact this
  · obtain ⟨u1, u2⟩ := h.nms cv hc u hu
    refine ⟨u1, fun w hw => u2 w (Eq.trans (ld32_congr ?_ (o _ ?_ ?_)).symm hw)⟩
    · rw [BitVec.toNat_add, shl_nat, nw64 (by omega), k0]; omega
    · rw [align8_toNat]; omega
    · have e : (114890375168 + nw u <<< (2 : Nat) : W).toNat = 114890375168 + 4 * u := by rw [BitVec.toNat_add, shl_nat, nw64 (by omega), k0]; omega
      have := align8_toNat (114890375168 + nw u <<< (2 : Nat)); unfold RwA; omega
  · obtain ⟨n, n1, n2, n3⟩ := h.prs j hj
    exact ⟨n, n1, (o _ (by have := pxA_nat (k := k + j) (by omega); omega) (by have := pxA_nat (k := k + j) (by omega); unfold RwA; omega)).trans n2, n3⟩

/-- … not on those of the preparation … -/
theorem Rw3.pre (h : Rw3 R m r D a k l d st) (hr : r < 33554431) (o : ∀ q, ¬ Pr3 q → m' q = m q) : Rw3 R m' r D a k l d st :=
  h.same hr fun q _ hq => o q (by have := h.lo; unfold RwA at hq; unfold Pr3; omega)

/-- … nor on the text before it. -/
theorem Rw3.kr {b : Nat} (h : Rw3 R m r D a k l d st) (hr : r < 33554431) (hb : a + l.length + 9 ≤ 313532612608 ∨ (b ≤ a ∧ 314606354432 ≤ a ∧ a % 8 = 0 ∧ a + l.length + 9 ≤ 317827579904)) (o : ∀ q : W, Kr3 b q → m' q = m q) :
    Rw3 R m' r D a k l d st :=
  h.same hr fun q q8 hq => o q (by have := h.lo; unfold RwA at hq; unfold Kr3 Kp3; omega)

/-- … nor on the flags. -/
theorem Rw3.flg {j : Nat} {v : W} (h : Rw3 R m r D a k l d st) (hr : r < 33554431) (hj : j < 33554431) (hh : a + l.length + 9 ≤ 317827579904 ∧ (a + l.length + 9 ≤ 313532612608 ∨ 314606354432 ≤ a)) (e : m' = upd1 m (rkrA j + 24) v) : Rw3 R m' r D a k l d st :=
  h.same hr fun q _ hq => by
    have := h.lo; have r1 := rkrA_nat (r := j) (by omega)
    have r4 : (rkrA j + 24).toNat = 309237645312 + 32 * j + 24 := by rw [BitVec.toNat_add, r1, show (24 : W).toNat = 24 from rfl]; omega
    rw [e]; exact upd1_ne _ _ (ne_of_toNat (by unfold RwA at hq; omega))

/-- What a saved record stands for: its declaration, where its text is, where its pairs begin, the text, the record that was read, and the reader's state then. -/
structure RowD where
  D : Declaration
  a : Nat
  k : Nat
  l : List UInt8
  d : DeclRec
  st : StateD

/-- **The saved records during the last phase**; `b`: the text below may have been given back.  Every record whose text is still there can be read, and a record that is marked as checked is one of the declarations of the run. -/
structure RowsI (R : Tb3 σ C X) (T : Nat → RowD) (nb n b : Nat) (Ds : List Declaration) (m : W → W) : Prop where
  num : m 68719478368 = nw n
  bas : m 68719478448 = nw nb
  le : nb ≤ n
  cap : n ≤ 33554431
  plc : ∀ r, r < n → (T r).a + (T r).l.length + 9 ≤ 313532612608 ∨ (314606354432 ≤ (T r).a ∧ (T r).a % 8 = 0 ∧ (T r).a + (T r).l.length + 9 ≤ 317827579904)
  adr : ∀ r, r < n → m (rkrA r) = nw (T r).a
  row : ∀ r, r < n → ((T r).a < 314606354432 ∨ b ≤ (T r).a) → Rw3 R m r (T r).D (T r).a (T r).k (T r).l (T r).d (T r).st
  don : ∀ r, nb ≤ r → r < n → ∀ fl, ld32 C m (rkrA r + 28) = some fl → fl &&& 2048 ≠ 0 → (T r).D ∈ Ds

theorem rkrA_24 (hr : r < 33554431) : (rkrA r + 24).toNat = 309237645312 + 32 * r + 24 := by
  rw [BitVec.toNat_add, rkrA_nat (r := r) (by omega), show (24 : W).toNat = 24 from rfl]; omega

theorem rkrA_28 (hr : r < 33554431) : (rkrA r + 28).toNat = 309237645312 + 32 * r + 28 := by
  rw [BitVec.toNat_add, rkrA_nat (r := r) (by omega), show (28 : W).toNat = 28 from rfl]; omega

/-- One record is checked and marked, and more text may be given back. -/
theorem RowsI.step {T : Nat → RowD} {nb n L b : Nat} {Ds : List Declaration} {v : W} (h : RowsI R T nb n L Ds m) (hr : r < n) (hD : (T r).D = D) (hL : L ≤ b) (o : ∀ q, Kr3 b q → m' q = upd1 m (rkrA r + 24) v q) : RowsI R T nb n b (Ds ++ [D]) m' := by
  have cp := h.cap
  have e4 := rkrA_24 (r := r) (by omega)
  have o' : ∀ q : W, Kr3 b q → q.toNat ≠ 309237645312 + 32 * r + 24 → m' q = m q := fun q hq hn => (o q hq).trans (upd1_ne _ _ (ne_of_toNat (by rw [e4]; exact hn)))
  refine ⟨(o' _ (by unfold Kr3 Kp3; have : (68719478368 : W).toNat = 68719478368 := rfl; omega) (by have : (68719478368 : W).toNat = 68719478368 := rfl; omega)).trans h.num,
    (o' _ (by unfold Kr3 Kp3; have : (68719478448 : W).toNat = 68719478448 := rfl; omega) (by have : (68719478448 : W).toNat = 68719478448 := rfl; omega)).trans h.bas, h.le, h.cap, h.plc, fun j hj => ?_, fun j hj hb => ?_, fun j h1 h2 fl hfl hne => ?_⟩
  · have r1 := rkrA_nat (r := j) (by omega)
    exact (o' _ (by unfold Kr3 Kp3; omega) (by omega)).trans (h.adr j hj)
  · have pl := h.plc j hj
    have w := (h.row j hj (by omega)).flg (j := r) (v := v) (m' := upd1 m (rkrA r + 24) v) (by omega) (by omega) (by omega) rfl
    exact w.kr (b := b) (by omega) (by omega) o
  · by_cases e : j = r
    · rw [e, hD]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · have e8 := rkrA_28 (r := j) (by omega)
      have a8 := align8_toNat (rkrA j + 28)
      refine List.mem_append_left _ (h.don j h1 h2 fl ?_ hne)
      rw [← hfl]
      exact ld32_congr (by omega) (o' _ (by unfold Kr3 Kp3; omega) (by omega)).symm

/-- **When every record of the input is marked, every declaration of the input is in the run.** -/
theorem RowsI.all {T : Nat → RowD} {nb n b : Nat} {Ds : List Declaration} (h : RowsI R T nb n b Ds m) (hm : ∀ r, nb ≤ r → r < n → ∃ fl, ld32 C m (rkrA r + 28) = some fl ∧ fl &&& 2048 ≠ 0) : ∀ r, nb ≤ r → r < n → (T r).D ∈ Ds :=
  fun r h1 h2 => by obtain ⟨fl, f1, f2⟩ := hm r h1 h2; exact h.don r h1 h2 fl f1 f2

/-- What the end of `rk_run` leaves. -/
structure Rn3 (R : Tb3 σ C X) (a : Nat) (env : Env) (g : State) (s0 s : St σ) : Prop where
  iv : Iv3 R env g s
  ru : Ru3 s.mem
  sf : SameF s0.ffi s.ffi
  kp : ∀ q, Kr3 a q → s.mem q = s0.mem q

/-- The invariant gives what the call that gives memory back needs. -/
theorem Iv3.dropOk (h : Iv3 R env g s) : DropOk s.ffi relName := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h6⟩ := h; exact h6.drop

/-- The driver's own words do not disturb the invariant: `RK_LREL`, the rows, the saved text. -/
theorem Iv3.rk (h : Iv3 R env g s) (hφ : SameF s.ffi s'.ffi) (o : ∀ q : W, q.toNat ≠ 68719478440 → ¬ (309237645312 ≤ q.toNat ∧ q.toNat < 310311387136) → ¬ (314606354432 ≤ q.toNat ∧ q.toNat < 317827579904) → s'.mem q = s.mem q) : Iv3 R env g s' := by
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, i1, i2, i3, i4, i5, io, ix, i6⟩ := h
  exact ⟨slot, B, Rl, nn, { S with fe := s'.mem }, Lp, ty, b, I, fs, l, c, i1, i2, i3, i4, i5.keep (fun q hq => o q (by unfold PinA at hq; omega) (by unfold PinA at hq; omega) (by unfold PinA at hq; omega)) rfl (fun _ _ => rfl) rfl (fun _ _ x => x), io.keep R.hA io.of fun q hq => o q (by omega) (by omega) (by omega),
    ix.keep R.hA fun q hq => o q (by unfold ExW at hq; omega) (by unfold ExW at hq; omega) (by unfold ExW at hq; omega),
    i6.namesU hφ (fun q hq => o q (fun c => hq (by unfold NmU RkW; omega)) (fun c => hq (by unfold NmU RkW; omega)) fun c => hq (by unfold NmU RkW; omega)) (i6.nam.move rfl fun q q1 q2 => o q (by omega) (by omega) (by omega))⟩

/-- `RK_LREL` moves to `a`, or the text below `a` is given back. -/
theorem Rn3.upd {s0 : St σ} (h : Rn3 R a env g s0 s) (hφ : SameF s.ffi s'.ffi) (h2 : a ≤ 317827579904) (o : ∀ q, q.toNat ≠ 68719478440 → ¬ (314606354432 ≤ q.toNat ∧ q.toNat < a) → s'.mem q = s.mem q)
    (hr : 314606354432 ≤ (s'.mem 68719478440).toNat ∧ (s'.mem 68719478440).toNat ≤ 317827579904) : Rn3 R a env g s0 s' :=
  ⟨h.iv.rk hφ fun q q1 _ q3 => o q q1 fun x => q3 ⟨x.1, by omega⟩, ⟨(o _ (by decide) (fun c => absurd c.1 (by decide))).trans h.ru.ph, by rw [o _ (by decide) (fun c => absurd c.1 (by decide))]; exact h.ru.nn, hr⟩, h.sf.trans hφ,
    fun q hq => (o q (fun c => hq.2.1 (by omega)) hq.2.2.2.2).trans (h.kp q hq)⟩

/-- Less is said when more text may be gone. -/
theorem Rn3.mono {s0 : St σ} {b : Nat} (h : Rn3 R a env g s0 s) (hb : a ≤ b) : Rn3 R b env g s0 s :=
  ⟨h.iv, h.ru, h.sf, fun q hq => h.kp q ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, fun x => hq.2.2.2.2 ⟨x.1, by omega⟩⟩⟩

/-- A page's first address. -/
theorem pg_nat (x : W) : (x &&& (0 - 4096)).toNat = x.toNat / 4096 * 4096 := by
  have e : x &&& (0 - 4096) = (x >>> (12 : Nat)) <<< (12 : Nat) := by
    rw [show (0 - 4096 : W) = BitVec.allOnes 64 <<< (12 : Nat) by decide]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, BitVec.getElem_allOnes]
    by_cases c : i < 12
    · simp [c]
    · have : 12 + (i - 12) = i := by omega
      simp [c, this, BitVec.getLsbD_eq_getElem hi]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem four (m : W → W) (x y z w : W) :
    upd1 (upd1 (upd1 (upd1 m 68719479200 x) 68719479192 y) 68719479208 z) 68719479168 w 68719479200 = x ∧
    upd1 (upd1 (upd1 (upd1 m 68719479200 x) 68719479192 y) 68719479208 z) 68719479168 w 68719479192 = y ∧
    upd1 (upd1 (upd1 (upd1 m 68719479200 x) 68719479192 y) 68719479208 z) 68719479168 w 68719479208 = z ∧
    upd1 (upd1 (upd1 (upd1 m 68719479200 x) 68719479192 y) 68719479208 z) 68719479168 w 68719479168 = w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [upd1]

/-- The memory while a reading is prepared. -/
structure Pq3 (m0 m : W → W) : Prop where
  out : ∀ q, ¬ Pr3 q → m q = m0 q
  nn : m 68719483144 = m0 68719483144
  fe : m 68719483480 = m0 68719483480

theorem Pq3.set {m0 m : W → W} (h : Pq3 m0 m) {c v : W} (hc : Pr3 c) (h1 : c ≠ 68719483144) (h2 : c ≠ 68719483480) : Pq3 m0 (upd1 m c v) :=
  ⟨fun q hq => (upd1_ne _ _ fun e => hq (by rw [e]; exact hc)).trans (h.out q hq), (upd1_ne _ _ (Ne.symm h1)).trans h.nn, (upd1_ne _ _ (Ne.symm h2)).trans h.fe⟩

set_option maxRecDepth 8000 in
/-- **`rk_run`.** -/
theorem run3_wp {K : Env → State → Declaration → Env → State → Prop} {T : Nat → RowD} {nb n : Nat} {Ds : List Declaration} {w : W} {Q : W → St σ → Prop} (h : Iv3 R env g s) (hc : Ru3 s.mem) (hI : RowsI R T nb n (s.mem 68719478440).toNat Ds s.mem)
    (hR : ∀ r, r < n → w = nw r → ∀ s1 kd, Iv3 R env g s1 → Rw3 R s1.mem r (T r).D (T r).a (T r).k (T r).l (T r).d (T r).st → P3 s1.mem (T r).k ((T r).k + (dcEs (T r).d).length) → (∀ q, ¬ Pr3 q → s1.mem q = s.mem q) → (∃ fl, ld32 C s.mem (rkrA r + 28) = some fl ∧ kd = fl &&& 255) →
      wp (Nm.l_fe_rread C (nw (T r).a) kd) (fun _ s2 => ∃ env' g', K env g (T r).D env' g' ∧ Iv3 R env' g' s2 ∧ SameF s1.ffi s2.ffi ∧ ∀ q, Kp3 q → s2.mem q = s1.mem q) X s1)
    (hQ : ∀ r, r < n → w = nw r → ∀ s' env' g', K env g (T r).D env' g' → Iv3 R env' g' s' → Ru3 s'.mem → SameF s.ffi s'.ffi → RowsI R T nb n (s'.mem 68719478440).toNat (Ds ++ [(T r).D]) s'.mem →
      (∀ q : W, Kr3 (s'.mem 68719478440).toNat q → ¬ (309237645312 ≤ q.toNat ∧ q.toNat < 310311387136) → s'.mem q = s.mem q) → Q 0 s') : wp (Nm.l_rk_run C w) Q X s := by
  have hA := R.hA
  have cn := hI.cap
  dsimp only [Nm.l_rk_run, Nm.s_rk_run]
  -- the entry is a record
  refine wp_ev (a := nw n) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some hI.num)) ?_
  refine wp_ite (fun _ => wp_throw (R.hE _ _)) fun c => ?_
  have hwn : w.toNat < n := by
    have := nw64 (k := n) (by omega)
    exact Nat.lt_of_not_le fun x => c (BitVec.le_def.2 (by omega))
  obtain ⟨r, rfl, hrn⟩ : ∃ r, w = nw r ∧ r < n := ⟨w.toNat, (BitVec.eq_of_toNat_eq (nw64 w.isLt)).symm, hwn⟩
  clear c
  clear hwn
  have hr : r < 33554431 := by omega
  have hR := hR r hrn rfl
  have hQ := hQ r hrn rfl
  have pl := hI.plc r hrn
  have ha := hI.adr r hrn
  have hro := hI.row r hrn
  obtain ⟨t, et⟩ : ∃ t, t = T r := ⟨_, rfl⟩
  rw [← et] at hR hQ pl ha hro
  obtain ⟨D, a, k, l, d, st⟩ := t
  dsimp only at hR hQ pl ha hro
  have eD : (T r).D = D := by rw [← et]
  clear et
  have r1 := rkrA_nat (r := r) (by omega)
  have r4 := rkrA_24 hr
  have r8 := rkrA_28 hr
  have r9 := align8_toNat (rkrA r + 28)
  have an : (nw a).toNat = a := nw64 (by omega)
  obtain ⟨fl, hfl⟩ : ∃ fl, ld32 C s.mem (rkrA r + 28) = some fl := ⟨_, by rw [ld32_eq C _ (by omega), ite_eq_left (hA _ (by omega) (by omega) (by omega))]⟩
  refine wp_ev (a := nw a) ((ld64_dom (hA (rkrA r) (by omega) (by omega) (by omega))).trans (congrArg some ha)) (wp_ev (a := fl) hfl ?_)
  -- its text is still there
  refine wp_retS ?_
  refine wp_seqI (fun vs s0 => (vs = [fl, nw a, rkrA r, nw r] ∧ s = s0) ∧ (a < 314606354432 ∨ (s.mem 68719478440).toNat ≤ a)) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun c => ?_
    · refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
      refine wp_ite (fun _ => wp_throw (R.hE _ _)) fun c => ?_
      exact wp_pure ⟨⟨rfl, rfl⟩, .inr (Nat.le_of_not_lt fun x => c (BitVec.lt_def.2 (by rw [an]; exact x)))⟩
    · exact wp_pure ⟨⟨rfl, rfl⟩, .inl (Nat.lt_of_not_le fun x => c (BitVec.le_def.2 (by rw [an]; exact x)))⟩
  rintro vs s0 ⟨⟨rfl, rfl⟩, hcd⟩
  nrm
  have hw := hro hcd
  have r2 := rkxoA_nat (r := r) (by omega)
  have r3 := rkxoA_nat (r := r + 1) (by omega)
  have cp := hw.cap
  have hh := hw.hi
  have rx : ∀ {m : W → W} {j : Nat}, Pq3 s.mem m → j ≤ r + 1 → ld32 C m (rkxoA j) = ld32 C s.mem (rkxoA j) := fun {m j} hm hj => by
    have e := rkxoA_nat (r := j) (by omega); have a8 := align8_toNat (rkxoA j)
    exact ld32_congr (by omega) (hm.out _ (by unfold Pr3; omega))
  have p0 : Pq3 s.mem s.mem := ⟨fun _ _ => rfl, rfl, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = (s.mem 68719478440).toNat := ⟨_, rfl⟩
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)))
  refine wp_popS ?_
  refine wp_seqI (fun vs s1 => vs = [1, fl, nw a, rkrA r, nw r] ∧ s1.ffi = s.ffi ∧ Pq3 s.mem s1.mem) ?_ ?_
  · have q1 := (((p0.set (c := 68719478432) (v := nw r + 1) (by unfold Pr3; decide) (by decide) (by decide)).set (c := 68719483496) (v := nw a) (by unfold Pr3; decide) (by decide) (by decide)).set (c := 68719483560) (v := 1) (by unfold Pr3; decide) (by decide) (by decide)).set
      (c := 68719477984) (v := 7) (by unfold Pr3; decide) (by decide) (by decide)
    exact wp_ite (fun _ => wp_pure ⟨rfl, rfl, q1⟩) fun _ => wp_pure ⟨rfl, rfl, q1⟩
  rintro vs s1 ⟨rfl, f1, p1⟩
  nrm
  -- the record's pairs
  refine wp_seqI (fun vs s2 => vs = [1, fl, nw a, rkrA r, nw r] ∧ s2.ffi = s.ffi ∧ Pq3 s.mem s2.mem ∧ s2.mem 68719479200 = nw k ∧ s2.mem 68719479192 = nw k ∧ s2.mem 68719479208 = nw (k + (dcEs d).length) ∧ s2.mem 68719479168 = 3) ?_ ?_
  · refine wp_ev (a := nw k) ((rx p1 (Nat.le_succ _)).trans hw.x0) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
    have p2 := p1.set (c := 68719479200) (v := nw k) (by unfold Pr3; decide) (by decide) (by decide)
    refine wp_ev (a := nw k) ((rx p2 (Nat.le_succ _)).trans hw.x0) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
    have p3 := p2.set (c := 68719479192) (v := nw k) (by unfold Pr3; decide) (by decide) (by decide)
    have e1 : (313398394880 + (nw r + 1) <<< (2 : Nat) : W) = rkxoA (r + 1) := by unfold rkxoA; rw [Txt.nw_succ]
    have E4 := four s1.mem (nw k) (nw k) (nw (k + (dcEs d).length)) 3
    refine wp_ev (a := nw (k + (dcEs d).length)) (by
      show ld32 C (upd1 (upd1 s1.mem 68719479200 (nw k)) 68719479192 (nw k)) (313398394880 + (nw r + 1) <<< (2 : Nat)) = _
      rw [e1]; exact (rx p3 (Nat.le_refl _)).trans hw.x1) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, f1, ?_, E4.1, E4.2.1, E4.2.2.1, E4.2.2.2⟩)))
    · exact (p3.set (c := 68719479208) (v := nw (k + (dcEs d).length)) (by unfold Pr3; decide) (by decide) (by decide)).set (c := 68719479168) (v := 3) (by unfold Pr3; decide) (by decide) (by decide)
  rintro vs s2 ⟨rfl, f2, p2, b1, b2, b3, b4⟩
  nrm
  -- a built-in record's names have large indices
  refine wp_ev ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some p2.nn)) (wp_popS ?_)
  refine wp_seqI (fun vs s3 => vs = [s.mem 68719483144, 1, fl, nw a, rkrA r, nw r] ∧ s3.ffi = s.ffi ∧ (∀ q, ¬ Pr3 q → s3.mem q = s.mem q) ∧ s3.mem 68719483480 = s.mem 68719483480 ∧ (s3.mem 68719483144).toNat ≤ 268435456 ∧
      s3.mem 68719479200 = nw k ∧ s3.mem 68719479192 = nw k ∧ s3.mem 68719479208 = nw (k + (dcEs d).length) ∧ s3.mem 68719479168 = 3) ?_ ?_
  · have u : ∀ c : W, c ≠ 68719483144 → upd1 s2.mem 68719483144 268435455 c = s2.mem c := fun c hc => upd1_ne _ _ hc
    refine wp_ite (fun _ => wp_pure ⟨rfl, f2, p2.out, p2.fe, by rw [p2.nn]; exact hc.nn, b1, b2, b3, b4⟩) fun _ => wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, f2, fun q hq => ?_, (u 68719483480 (by decide)).trans p2.fe, ?_,
      (u 68719479200 (by decide)).trans b1, (u 68719479192 (by decide)).trans b2, (u 68719479208 (by decide)).trans b3, (u 68719479168 (by decide)).trans b4⟩)
    · exact (upd1_ne _ _ fun e => hq (by rw [e]; unfold Pr3; decide)).trans (p2.out q hq)
    · show (upd1 s2.mem 68719483144 268435455 68719483144).toNat ≤ _; rw [upd1_self]; decide
  rintro vs s3 ⟨rfl, f3, o3, c1, c2, c3, c4, c5, c6⟩
  nrm
  refine wp_ev ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some c1)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_popS ?_))
  refine wp_gen (P := fun s4 => s4.mem = upd1 s3.mem 68719483480 (0 - 1) ∧ s4.ffi = s3.ffi) ⟨rfl, rfl⟩ fun s4 ⟨m4, f4⟩ => ?_
  have o4 : ∀ q, ¬ Pr3 q → s4.mem q = s.mem q := fun q hq => by rw [m4]; exact (upd1_ne _ _ fun e => hq (by rw [e]; unfold Pr3; decide)).trans (o3 q hq)
  have g4 : ∀ c : W, c ≠ 68719483480 → s4.mem c = s3.mem c := fun c hc => by rw [m4]; exact upd1_ne _ _ hc
  have h4 : Iv3 R env g s4 := h.scr (by rw [f4, f3]; exact .refl _) fun q hq => o4 q fun x => hq x.sc
  have q4 : P3 s4.mem k (k + (dcEs d).length) := ⟨by rw [g4 _ (by decide)]; exact c2, (g4 _ (by decide)).trans c6, (g4 _ (by decide)).trans c3, (g4 _ (by decide)).trans c5, ⟨k, Nat.le_refl _, Nat.le_add_right _ _, (g4 _ (by decide)).trans c4⟩, by omega,
    (o4 _ (by unfold Pr3; decide)).trans hc.ph⟩
  refine wp_seqI (fun vs s5 => vs = [s.mem 68719483480, s.mem 68719483144, 1, fl, nw a, rkrA r, nw r] ∧ ∃ env' g', K env g D env' g' ∧ Iv3 R env' g' s5 ∧ SameF s4.ffi s5.ffi ∧ ∀ q, Kp3 q → s5.mem q = s4.mem q) ?_ ?_
  · rw [Fd_fe_rread R.hctx]
    exact wp_call ((hR s4.dec (fl &&& 255) (h4.scr (s' := s4.dec) (.refl _) fun _ _ => rfl) (hw.pre hr o4) q4 o4 ⟨fl, hfl, rfl⟩).imp (fun _ s5 q => wp_pure ⟨rfl, q⟩) fun _ _ _ x => wp_throw x)
  rintro vs s5 ⟨rfl, env', g', hS, h5, f5, k5⟩
  nrm
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_))
  refine wp_gen (P := fun s6 => s6.mem = upd1 (upd1 (upd1 s5.mem 68719483480 (s.mem 68719483480)) 68719483144 (s.mem 68719483144)) 68719479168 0 ∧ s6.ffi = s5.ffi) ⟨rfl, rfl⟩ fun s6 ⟨m6, f6⟩ => ?_
  have g6 : ∀ c : W, c ≠ 68719483480 → c ≠ 68719483144 → c ≠ 68719479168 → s6.mem c = s5.mem c := fun c h1 h2 h3 => by rw [m6]; exact (upd1_ne _ _ h3).trans ((upd1_ne _ _ h2).trans (upd1_ne _ _ h1))
  have h6 : Iv3 R env' g' s6 := h5.scr (by rw [f6]; exact .refl _) fun q hq => g6 q (fun e => hq (by rw [e]; unfold Sc3; exact .inr (.inr (.inr (by decide))))) (fun e => hq (by rw [e]; unfold Sc3; exact .inr (.inr (.inr (by decide)))))
    fun e => hq (by rw [e]; unfold Sc3; exact .inr (.inr (.inr (by decide))))
  have k6 : ∀ q, Kr3 b q → s6.mem q = s.mem q := fun q hq => by
    obtain ⟨u1, u2, u3, u4, u5⟩ := hq
    by_cases w1 : q = 68719483480
    · rw [w1, m6]; exact (upd1_ne _ _ (by decide)).trans ((upd1_ne _ _ (by decide)).trans (upd1_self _ _ _))
    by_cases w2 : q = 68719483144
    · rw [w2, m6]; exact (upd1_ne _ _ (by decide)).trans (upd1_self _ _ _)
    have w1' : q.toNat ≠ 68719483480 := fun e => w1 (BitVec.eq_of_toNat_eq e)
    have w2' : q.toNat ≠ 68719483144 := fun e => w2 (BitVec.eq_of_toNat_eq e)
    refine (g6 q w1 w2 (ne_of_toNat (by show q.toNat ≠ 68719479168; omega))).trans ((k5 q u1).trans (o4 q ?_))
    unfold Pr3; unfold Kp3 at u1; omega
  have r6 : s6.mem 68719478440 = s.mem 68719478440 := (g6 _ (by decide) (by decide) (by decide)).trans ((k5 _ (by unfold Kp3; decide)).trans (o4 _ (by unfold Pr3; decide)))
  have n6 : Rn3 R b env' g' s s6 := ⟨h6, ⟨(g6 _ (by decide) (by decide) (by decide)).trans ((k5 _ (by unfold Kp3; decide)).trans q4.ph), 
    by rw [show s6.mem 68719483144 = s.mem 68719483144 by rw [m6]; exact (upd1_ne _ _ (by decide)).trans (upd1_self _ _ _)]; exact hc.nn, by rw [r6]; exact hc.rl⟩, by rw [f6]; rw [f4, f3] at f5; exact f5, k6⟩
  clear m6 f6 g6 h6 k6 h5 k5 q4 h4 o4 g4 m4
  -- the literals' flags
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  refine wp_seqI (fun vs s7 => vs = [s.mem 68719483480, s.mem 68719483144, 1, fl, nw a, rkrA r, nw r] ∧ Rn3 R b env' g' s s7 ∧ s7.mem 68719478440 = s.mem 68719478440) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, n6, r6⟩) ?_
  · refine wp_call ((Iv3.litsUpd (Q := fun _ s7 => Iv3 R env' g' s7 ∧ s7.ffi = s6.ffi ∧ ∀ q, ¬ LitC q → s7.mem q = s6.mem q) (s := s6.dec) (n6.iv.scr (s' := s6.dec) (.refl _) fun _ _ => rfl)
      fun w s7 i7 f7 o7 => ⟨i7, f7, o7⟩).imp (fun w s7 ⟨i7, f7, o7⟩ => wp_pure ⟨rfl, ⟨i7, ?_, ?_, ?_⟩, (o7 _ (by unfold LitC; decide)).trans r6⟩) fun _ _ _ x => wp_throw x)
    · have z : ∀ c : W, ¬ LitC c → s7.mem c = s6.mem c := o7
      exact ⟨(z _ (by unfold LitC; decide)).trans n6.ru.ph, by rw [z _ (by unfold LitC; decide)]; exact n6.ru.nn, by rw [z _ (by unfold LitC; decide)]; exact n6.ru.rl⟩
    · rw [f7]; exact n6.sf
    · intro q hq
      refine (o7 q ?_).trans (n6.kp q hq)
      have u := hq.1
      rintro (rfl | rfl | rfl) <;> revert u <;> unfold Kp3 <;> decide
  rintro vs s7 ⟨rfl, n7, r7⟩
  nrm
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  refine wp_gen (P := fun s8 => Rn3 R b env' g' s s8 ∧ s8.mem 68719478440 = s.mem 68719478440) ⟨?_, (show upd1 s7.mem 68719483560 0 68719478440 = _ by rw [upd1_ne _ _ (show (68719478440 : W) ≠ 68719483560 by decide)]; exact r7)⟩ fun s8 ⟨n8, r8'⟩ => ?_
  · have z : ∀ c : W, c ≠ 68719483560 → upd1 s7.mem 68719483560 0 c = s7.mem c := fun c hc => upd1_ne _ _ hc
    refine ⟨n7.iv.scr (.refl _) fun q hq => z q fun e => hq (by rw [e]; unfold Sc3; exact .inr (.inr (.inr (by decide)))), ⟨(z _ (by decide)).trans n7.ru.ph, ?_, ?_⟩, n7.sf, fun q hq => (z q fun e => hq.2.2.2.1 (by rw [e]; rfl)).trans (n7.kp q hq)⟩
    · show (upd1 s7.mem 68719483560 0 68719483144).toNat ≤ _; rw [z _ (by decide)]; exact n7.ru.nn
    · show _ ≤ (upd1 s7.mem 68719483560 0 68719478440).toNat ∧ (upd1 s7.mem 68719483560 0 68719478440).toNat ≤ _; rw [z _ (by decide)]; exact n7.ru.rl
  clear n6 n7
  -- the record is marked
  obtain ⟨m9, e9, -, -, o9⟩ := st32_frame (C := C) (m := s8.mem) (a := rkrA r + 28) (fl ||| 2048) (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m9) e9 ?_
  have al : align8 (rkrA r + 28) = rkrA r + 24 := BitVec.eq_of_toNat_eq (by omega)
  rw [al] at o9
  have ne : ∀ c : W, c.toNat < 309237645312 → m9 c = s8.mem c := fun c hc => o9 c (ne_of_toNat (by omega))
  obtain ⟨s0, e0⟩ : ∃ s0 : St σ, s0 = { s with mem := upd1 s.mem (rkrA r + 24) (m9 (rkrA r + 24)) } := ⟨_, rfl⟩
  refine wp_gen (P := fun s9 => Rn3 R b env' g' s0 s9 ∧ s9.mem 68719478440 = s.mem 68719478440) ⟨⟨n8.iv.rk (.refl _) fun q _ q2 _ => o9 q (ne_of_toNat (by omega)), ⟨(ne _ (by decide)).trans n8.ru.ph, ?_, ?_⟩, by rw [e0]; exact n8.sf, fun q hq => ?_⟩, (ne _ (by decide)).trans r8'⟩ fun s9 ⟨n9, l9⟩ => ?_
  · show (m9 68719483144).toNat ≤ _; rw [ne _ (by decide)]; exact n8.ru.nn
  · show _ ≤ (m9 68719478440).toNat ∧ (m9 68719478440).toNat ≤ _; rw [ne _ (by decide)]; exact n8.ru.rl
  · rw [e0]
    show m9 q = upd1 s.mem (rkrA r + 24) (m9 (rkrA r + 24)) q
    by_cases e : q = rkrA r + 24
    · rw [e, upd1_self]
    · rw [upd1_ne _ _ e, o9 q e]; exact n8.kp q hq
  clear n8 r8' e9 ne
  -- the text before this record is given back
  refine wp_seqI (fun _ t => Rn3 R (t.mem 68719478440).toNat env' g' s0 t ∧ b ≤ (t.mem 68719478440).toNat) ?_ fun _ t ⟨nt, bt⟩ => wp_pure ?_
  rotate_left
  · have kt := nt.kp
    rw [e0] at kt
    refine hQ t env' g' hS nt.iv nt.ru (by have := nt.sf; rw [e0] at this; exact this) (hI.step hrn eD (by rw [← eb]; exact bt) kt) fun q q1 q2 => (kt q q1).trans (upd1_ne _ _ (ne_of_toNat (by omega)))
  have u9 : Rn3 R (s9.mem 68719478440).toNat env' g' s0 s9 ∧ b ≤ (s9.mem 68719478440).toNat := by rw [l9, ← eb]; exact ⟨n9, Nat.le_refl _⟩
  refine wp_ite (fun _ => ?_) fun _ => wp_pure u9
  refine wp_ite (fun lo => ?_) fun _ => wp_pure u9
  refine wp_ite (fun hi => ?_) fun _ => wp_pure u9
  have lo' : 314606354432 ≤ a := by have := BitVec.le_def.1 lo; rw [an] at this; exact this
  have hi' : a < 317827579904 := by have := BitVec.lt_def.1 hi; rw [an] at this; exact this
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => ?_) fun _ => wp_pure u9)
  have ab : b ≤ a := by omega
  have na := n9.mono ab
  obtain ⟨v, ev⟩ : ∃ v, v = s9.mem 68719478440 := ⟨_, rfl⟩
  have vl := n9.ru.rl
  rw [← ev] at vl ⊢
  have e1 : (v + 4095 &&& (0 - 4096)).toNat = (v.toNat + 4095) / 4096 * 4096 := by rw [pg_nat, BitVec.toNat_add, show (4095 : W).toNat = 4095 from rfl, Nat.mod_eq_of_lt (by omega)]
  have e2 : (nw a &&& (0 - 4096)).toNat = a / 4096 * 4096 := by rw [pg_nat, an]
  refine wp_popS (wp_seqI (fun vs t => vs = [nw a &&& (0 - 4096), v + 4095 &&& (0 - 4096), v, s.mem 68719483480, s.mem 68719483144, 1, fl, nw a, rkrA r, nw r] ∧ Rn3 R a env' g' s0 t) (wp_ite (fun c => ?_) fun _ => wp_pure ⟨rfl, na⟩) ?_)
  · have c' : (v + 4095 &&& (0 - 4096)).toNat < (nw a &&& (0 - 4096)).toNat := BitVec.lt_def.1 c
    have ln : ((nw a &&& (0 - 4096)) - (v + 4095 &&& (0 - 4096))).toNat = (nw a &&& (0 - 4096)).toNat - (v + 4095 &&& (0 - 4096)).toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega))
    refine wp_call_drop na.iv.dropOk ⟨by rw [ln]; omega, fun t t1 t2 => ?_⟩ fun m' f' q1 _ q2 => wp_pure ⟨rfl, ?_⟩
    · rw [ln] at t2; have := align8_toNat t; exact hA _ (by omega) (by omega) (by omega)
    · have o9 : ∀ q : W, ¬ (314606354432 ≤ q.toNat ∧ q.toNat < a) → m' q = s9.mem q := fun q hq => q2 q fun x x1 x2 e => hq (by
        rw [ln] at x2; have := align8_toNat x; rw [← e]; omega)
      exact na.upd q1 (by omega) (fun q _ hq => o9 q hq) (by
        show _ ≤ (m' 68719478440).toNat ∧ (m' 68719478440).toNat ≤ _
        rw [o9 68719478440 fun x => absurd x.1 (by decide)]; exact na.ru.rl)
  rintro vs t ⟨rfl, nt⟩
  nrm
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
  show Rn3 R (upd1 t.mem 68719478440 (nw a) 68719478440).toNat env' g' s0 { t with mem := upd1 t.mem 68719478440 (nw a) } ∧ b ≤ (upd1 t.mem 68719478440 (nw a) 68719478440).toNat
  rw [upd1_self, an]
  exact ⟨nt.upd (.refl _) (by omega) (fun q hq _ => upd1_ne _ _ fun e => hq (by rw [e]; rfl)) (by
    show _ ≤ (upd1 t.mem 68719478440 (nw a) 68719478440).toNat ∧ (upd1 t.mem 68719478440 (nw a) 68719478440).toNat ≤ _
    rw [upd1_self, an]; omega), ab⟩

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.pg_nat
#print axioms ConPanqueque.Lift.Front.RowsI.step
#print axioms ConPanqueque.Lift.Front.run3_wp
