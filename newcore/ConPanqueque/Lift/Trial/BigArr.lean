import ConPanqueque.Lift.Trial.LvlList
import ConPanqueque.Lift.BigArith

/-!
# Trial: arrays of limbs

A scratch area of limbs being written (`Arr`), the arrays it is computed from (`Src`), and the loops over limbs: upwards (`wp_up`), downwards
(`wp_down`), and the one that drops the zero limbs at the top (`wp_strip`).
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

theorem off4_eq (j : Nat) : off4 j = nw (4 * j) := rfl
theorem off4_zero : off4 0 = 0 := rfl
theorem off4_lt {i j : Nat} (hi : 4 * i < 2 ^ 64) (hj : 4 * j < 2 ^ 64) : off4 i < off4 j ↔ i < j := by
  rw [BitVec.lt_def, off4_toNat hi, off4_toNat hj]; omega

/-- An array of limbs in memory. -/
structure Src (C : Ctx) (m : W → W) (p : W) (l : List Nat) : Prop where
  at_ : ArgsAt C m p (l.map nw)
  lim : Lim l

/-- An area for `N` limbs. -/
structure Slot (C : Ctx) (d : W) (N : Nat) : Prop where
  al : d.toNat % 8 = 0
  fits : d.toNat + 4 * N < 2 ^ 63
  dom : ∀ a : W, d.toNat ≤ a.toNat → a.toNat < d.toNat + 4 * N → C.dom (align8 a) = true

/-- The area holds `l`; outside it the memory is `m0`. -/
structure Arr (C : Ctx) (m0 m : W → W) (d : W) (N : Nat) (l : List Nat) : Prop where
  src : Src C m d l
  same : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 4 * N ≤ a.toNat) → m a = m0 a

section
variable {C : Ctx} {m0 m : W → W} {p d : W} {N : Nat} {l : List Nat}

theorem Src.rd (h : Src C m p l) {j x : Nat} (hx : l[j]? = some x) : ld32 C m (p + off4 j) = some (nw x) :=
  h.at_.rd j (nw x) (by rw [List.getElem?_map, hx]; rfl)

theorem Src.toNat (h : Src C m p l) {j : Nat} (hj : j ≤ l.length) : (p + off4 j).toNat = p.toNat + 4 * j :=
  h.at_.toNat (by rw [List.length_map]; exact hj)

theorem Src.fits (h : Src C m p l) : p.toNat + 4 * l.length < 2 ^ 64 := by have := h.at_.fits; rwa [List.length_map] at this

theorem Src.congr {m' : W → W} (h : Src C m p l) (e : ∀ a : W, a.toNat % 4 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 4 * l.length → ld32 C m' a = ld32 C m a) : Src C m' p l :=
  ⟨h.at_.congr fun a a1 a2 a3 => e a a1 a2 (by rwa [List.length_map] at a3), h.lim⟩

/-- An array apart from the area stays. -/
theorem Src.keep {m' : W → W} (h : Src C m p l) (e : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 4 * N ≤ a.toNat) → m' a = m a) (h8 : d.toNat % 8 = 0)
    (ap : p.toNat + 4 * l.length ≤ d.toNat ∨ d.toNat + 4 * N + 4 ≤ p.toNat) : Src C m' p l :=
  h.congr fun a a1 a2 a3 => ld32_congr a1 (e _ (by have := align8_toNat a; omega))

theorem Src.take (h : Src C m p l) (j : Nat) : Src C m p (l.take j) := by
  refine ⟨⟨h.at_.al, ?_, fun i x hx => h.at_.rd i x ?_⟩, h.lim.take j⟩
  · have := h.fits; rw [List.length_map, List.length_take]; omega
  · rw [List.map_take, List.getElem?_take] at hx
    split at hx
    · exact hx
    · exact nomatch hx

theorem Src.drop (h : Src C m p l) (j : Nat) (hj : j ≤ l.length) : Src C m (p + off4 j) (l.drop j) := by
  have e := h.toNat hj
  have hf := h.fits; have al := h.at_.al
  refine ⟨⟨by omega, by rw [List.length_map, List.length_drop]; omega, fun i x hx => ?_⟩, h.lim.drop j⟩
  rw [List.map_drop, List.getElem?_drop] at hx
  have hi := (List.getElem?_eq_some_iff.mp hx).1
  rw [List.length_map] at hi
  have : slot4 (p + off4 j) i = slot4 p (j + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [slot4_toNat (n := i) (by omega) (Nat.le_refl _), e, slot4_toNat (n := j + i) (by omega) (Nat.le_refl _)]; omega
  rw [this]; exact h.at_.rd _ _ hx

theorem Arr.start (hS : Slot C d N) : Arr C m m d N [] :=
  ⟨⟨⟨by have := hS.al; omega, by have := hS.fits; simp only [List.map_nil, List.length_nil]; omega, fun _ _ h => nomatch h⟩, fun _ h => nomatch h⟩, fun _ _ => rfl⟩

theorem mod32 (w : W) : lo32 w = nw (w.toNat % 2 ^ 32) := rfl

/-- One more limb. -/
theorem Arr.push (hS : Slot C d N) (h : Arr C m0 m d N l) (hl : l.length < N) (w : W) :
    ∃ m', st32 C m (d + off4 l.length) w = some m' ∧ Arr C m0 m' d N (l ++ [w.toNat % 2 ^ 32]) := by
  have hf := hS.fits; have a8 := hS.al
  have e := h.src.toNat (Nat.le_refl _)
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := m) (a := d + off4 l.length) w (by omega) (hS.dom _ (by omega) (by omega))
  have q := align8_toNat (d + off4 l.length)
  refine ⟨m', e1, ⟨⟨?_, h.src.lim.append (.one (Nat.mod_lt _ (by decide)))⟩, fun a ha => (e4 a (ne_of_toNat (by omega))).trans (h.same a ha)⟩⟩
  rw [List.map_append]
  refine (h.src.congr fun a a1 a2 a3 => e3 a a1 (ne_of_toNat (by omega))).at_.append ?_
  rw [List.length_map]
  have e' : (slot4 d l.length).toNat = d.toNat + 4 * l.length := e
  refine ⟨by omega, by simp only [List.map_cons, List.map_nil, List.length_singleton]; omega, fun j y hy => ?_⟩
  have hj : j = 0 := by
    have := (List.getElem?_eq_some_iff.mp hy).1; simp only [List.map_cons, List.map_nil, List.length_singleton] at this; omega
  subst hj
  obtain rfl : nw (w.toNat % 2 ^ 32) = y := by simpa using hy
  rw [slot4_zero]; exact e2

/-- A limb is replaced. -/
theorem Arr.set (hS : Slot C d N) (h : Arr C m0 m d N l) (hl : l.length ≤ N) {j : Nat} (hj : j < l.length) (w : W) :
    ∃ m', st32 C m (d + off4 j) w = some m' ∧ Arr C m0 m' d N (l.set j (w.toNat % 2 ^ 32)) := by
  have hf := hS.fits; have a8 := hS.al
  have e := h.src.toNat (Nat.le_of_lt hj)
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := m) (a := d + off4 j) w (by omega) (hS.dom _ (by omega) (by omega))
  have q := align8_toNat (d + off4 j)
  refine ⟨m', e1, ⟨⟨⟨h.src.at_.al, by have := h.src.at_.fits; rwa [List.length_map, List.length_set, ← List.length_map (f := nw)], fun i x hx => ?_⟩,
    h.src.lim.set j (Nat.mod_lt _ (by decide))⟩, fun a ha => (e4 a (ne_of_toNat (by omega))).trans (h.same a ha)⟩⟩
  rw [List.getElem?_map] at hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hi := (List.getElem?_eq_some_iff.mp hy).1
  rw [List.length_set] at hi
  have ei := h.src.toNat (Nat.le_of_lt hi)
  rw [List.getElem?_set] at hy
  by_cases c : j = i
  · subst c
    rw [ite_eq_left rfl, ite_eq_left hj] at hy
    obtain rfl := Option.some.inj hy
    exact e2
  · rw [ite_eq_right c] at hy
    exact (e3 _ (by show (d + off4 i).toNat % 4 = 0; omega) (ne_of_toNat (by show (d + off4 i).toNat ≠ _; omega))).trans (h.src.rd hy)

theorem Arr.rd (h : Arr C m0 m d N l) {j x : Nat} (hx : l[j]? = some x) : ld32 C m (d + off4 j) = some (nw x) := h.src.rd hx

theorem Arr.out (h : Arr C m0 m d N l) (hS : Slot C d N) {l' : List Nat} (h' : Src C m0 p l')
    (ap : p.toNat + 4 * l'.length ≤ d.toNat ∨ d.toNat + 4 * N + 4 ≤ p.toNat) : Src C m p l' := h'.keep h.same hS.al ap
end

/-! ### Loops -/

/-- **A loop over the limbs `lo .. n - 1`**, `c` what is carried along. -/
theorem wp_upG {τ : Type} {cond : List W → St σ → Option W} {body : List W → PM σ SR} {n lo : Nat} (loc : Nat → τ → List W) (J : Nat → τ → St σ → Prop)
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (hn : 4 * n < 2 ^ 64)
    (hc : ∀ k c s, k ≤ n → cond (loc k c) s = some (if off4 k < off4 n then 1 else 0))
    (hstep : ∀ k c s, k < n → J k c s → wp (body (loc k c)) (loopQ (fun vs s' => ∃ c', vs = loc (k + 1) c' ∧ J (k + 1) c' s') Q) X s.dec)
    (hend : ∀ c s, J n c s → Q (.norm (loc n c)) s) {c0 : τ} {s : St σ} (h0 : lo ≤ n) (hJ : J lo c0 s) :
    wp (PM.while cond body (loc lo c0)) Q X s := by
  refine wp_while (fun vs s' => ∃ k c, k ≤ n ∧ vs = loc k c ∧ J k c s') ?_ ⟨lo, c0, h0, rfl, hJ⟩
  rintro vs s1 ⟨k, c, hk, rfl, hj⟩
  have e := off4_lt (i := k) (j := n) (by omega) hn
  refine ⟨_, hc k c s1 hk, fun q => ?_, fun q => ?_⟩
  · have : ¬ k < n := fun z => by rw [ite_eq_left (e.mpr z)] at q; exact absurd q (by decide)
    obtain rfl : k = n := by omega
    exact hend c s1 hj
  · have hk' : k < n := by
      by_cases z : k < n
      · exact z
      · rw [ite_eq_right fun y => z (e.mp y)] at q; exact absurd rfl q
    refine (hstep k c s1 hk' hj).imp (fun o s' h => ?_) fun _ _ _ x => x
    cases o with
    | norm vs => obtain ⟨c', h1, h2⟩ := h; exact ⟨k + 1, c', hk', h1, h2⟩
    | cont vs => obtain ⟨c', h1, h2⟩ := h; exact ⟨k + 1, c', hk', h1, h2⟩
    | brk vs => exact h
    | retv w => exact h

/-- **A loop over the limbs `lo .. n - 1`**, `c` the word carried along. -/
theorem wp_up' {cond : List W → St σ → Option W} {body : List W → PM σ SR} {n lo : Nat} (loc : Nat → W → List W) (J : Nat → W → St σ → Prop)
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (hn : 4 * n < 2 ^ 64)
    (hc : ∀ k c s, k ≤ n → cond (loc k c) s = some (if off4 k < off4 n then 1 else 0))
    (hstep : ∀ k c s, k < n → J k c s → wp (body (loc k c)) (loopQ (fun vs s' => ∃ c', vs = loc (k + 1) c' ∧ J (k + 1) c' s') Q) X s.dec)
    (hend : ∀ c s, J n c s → Q (.norm (loc n c)) s) {c0 : W} {s : St σ} (h0 : lo ≤ n) (hJ : J lo c0 s) :
    wp (PM.while cond body (loc lo c0)) Q X s := wp_upG loc J hn hc hstep hend h0 hJ

/-- The same when the condition is the literal one. -/
theorem wp_up {cond : List W → St σ → Option W} {body : List W → PM σ SR} {n lo : Nat} (loc : Nat → W → List W) (J : Nat → W → St σ → Prop)
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (hn : 4 * n < 2 ^ 64)
    (hc : ∀ k c s, cond (loc k c) s = some (if off4 k < off4 n then 1 else 0))
    (hstep : ∀ k c s, k < n → J k c s → wp (body (loc k c)) (loopQ (fun vs s' => ∃ c', vs = loc (k + 1) c' ∧ J (k + 1) c' s') Q) X s.dec)
    (hend : ∀ c s, J n c s → Q (.norm (loc n c)) s) {c0 : W} {s : St σ} (h0 : lo ≤ n) (hJ : J lo c0 s) :
    wp (PM.while cond body (loc lo c0)) Q X s := wp_up' loc J hn (fun k c s _ => hc k c s) hstep hend h0 hJ

/-- **A loop over the limbs `n - 1 .. 0`.** -/
theorem wp_down {cond : List W → St σ → Option W} {body : List W → PM σ SR} {n : Nat} (loc : Nat → W → List W) (J : Nat → W → St σ → Prop)
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (hn : 4 * n < 2 ^ 64) (hc : ∀ k c s, cond (loc k c) s = some (off4 k))
    (hstep : ∀ k c s, k < n → J (k + 1) c s → wp (body (loc (k + 1) c)) (loopQ (fun vs s' => ∃ c', vs = loc k c' ∧ J k c' s') Q) X s.dec)
    (hend : ∀ c s, J 0 c s → Q (.norm (loc 0 c)) s) {c0 : W} {s : St σ} (hJ : J n c0 s) :
    wp (PM.while cond body (loc n c0)) Q X s := by
  refine wp_while (fun vs s' => ∃ k c, k ≤ n ∧ vs = loc k c ∧ J k c s') ?_ ⟨n, c0, Nat.le_refl _, rfl, hJ⟩
  rintro vs s1 ⟨k, c, hk, rfl, hj⟩
  refine ⟨_, hc k c s1, fun q => ?_, fun q => ?_⟩
  · obtain rfl : k = 0 := by
      have := congrArg BitVec.toNat q
      rw [off4_toNat (by omega)] at this
      have e0 : (0 : W).toNat = 0 := rfl
      omega
    exact hend c s1 hj
  · obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by
      have : k ≠ 0 := fun e => q (by rw [e]; rfl)
      omega⟩
    refine (hstep k c s1 hk hj).imp (fun o s' h => ?_) fun _ _ _ x => x
    cases o with
    | norm vs => obtain ⟨c', h1, h2⟩ := h; exact ⟨k, c', by omega, h1, h2⟩
    | cont vs => obtain ⟨c', h1, h2⟩ := h; exact ⟨k, c', by omega, h1, h2⟩
    | brk vs => exact h
    | retv w => exact h

theorem off4_pred (k : Nat) : off4 (k + 1) - 4 = off4 k := by
  rw [← off4_succ, BitVec.add_sub_cancel]

theorem nw_pred' (k : Nat) : nw (k + 1) - 1 = nw k := by
  rw [show nw (k + 1) = nw k + 1 from BitVec.ofNat_add _ _, BitVec.add_sub_cancel]

theorem shl_off4 {n : Nat} : nw n <<< (2 : Nat) = off4 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, off4, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- **The zero limbs at the top are dropped.** -/
theorem wp_strip {C : Ctx} {m : W → W} {c : Nat} {fi : HolFfiState σ} {p : W} {l : List Nat} (h : Src C m p l) {n : Nat} (hn : n ≤ l.length) (hl : l.length < 2 ^ 32)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → List W) {k : List W → PM σ SR}
    (hc : ∀ w s, cond (loc w) s = some w)
    (hb : ∀ w, body (loc w) = PM.ev (fun s => ld32 C s.mem (p + (w - 1) <<< (2 : Nat))) fun v =>
      PM.seqS (if v = 0 then PM.pure (.norm (loc w)) else PM.pure (.brk (loc w))) k)
    (hk : ∀ w, k (loc w) = PM.pure (.norm (loc (w - 1))))
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hQ : ∀ n' c', n' ≤ n → Top (l.take n') → val (l.take n') = val (l.take n) → Q (.norm (loc (nw n'))) ⟨m, c', fi⟩) :
    wp (PM.while cond body (loc (nw n))) Q X ⟨m, c, fi⟩ := by
  refine wp_while (fun vs s' => s'.mem = m ∧ s'.ffi = fi ∧ ∃ j, j ≤ n ∧ vs = loc (nw j) ∧ val (l.take j) = val (l.take n)) ?_ ⟨rfl, rfl, n, Nat.le_refl _, rfl, rfl⟩
  rintro vs ⟨m1, c1, f1⟩ ⟨e1, e2, j, hj, rfl, hv⟩
  obtain rfl : m1 = m := e1
  obtain rfl : f1 = fi := e2
  refine ⟨_, hc _ _, fun q => ?_, fun q => ?_⟩
  · obtain rfl : j = 0 := nw_inj (by omega) (by decide) q
    exact hQ 0 c1 hj (by simp [Top]) hv
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by
      have : j ≠ 0 := fun e => q (by rw [e]; rfl)
      omega⟩
    have hi : i < l.length := by omega
    have hx : l[i]? = some l[i] := List.getElem?_eq_getElem hi
    have hxl := h.lim.get hx
    rw [hb, nw_pred', shl_off4]
    refine wp_ev (a := nw l[i]) (by exact h.rd hx) ?_
    have hs := val_take_succ hx
    by_cases c : l[i] = 0
    · refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun z => absurd (by rw [c]; rfl) z)
      show wp (k (loc (nw (i + 1)))) _ _ _
      rw [hk, nw_pred']
      refine wp_pure ⟨rfl, rfl, i, by omega, rfl, ?_⟩
      rw [← hv, hs, c, Nat.mul_zero, Nat.add_zero]
    · refine wp_seqS (wp_ite (fun z => absurd (nw_inj hxl (by decide) z) c) fun _ => wp_pure ?_)
      refine hQ (i + 1) _ hj ?_ hv
      intro z
      rw [List.take_add_one, hx] at z
      have z : (l.take i ++ [l[i]]).getLast? = some 0 := z
      rw [List.getLast?_concat] at z
      exact c (Option.some.inj z)

end ConPanqueque.Lift.Big
