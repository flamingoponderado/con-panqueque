import ConPanqueque.Lift.Checker.ValsGrow

/-!
# Loops over a list of 32-bit words

`ArgsAt C m p l`: the memory holds the words `l` from `p` on.  Three loops that the constructors of
rows share: hash a list (`wp_fold`), compare two lists (`wp_cmp`), copy a list (`wp_copy`).  The
locals are given by a function `loc` of the ones the loop changes, so the position of a local in the
frame of a particular function does not matter.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact
open ConPanqueque.Lift.Memo (slot4 slot4_succ slot4_toNat addK align8_toNat ne_of_toNat ld32_congr b2w)
open ConPanqueque.Lift.Vals (hstep foldl_take_succ)

variable {σ : Type}

structure ArgsAt (C : Ctx) (m : W → W) (p : W) (l : List W) : Prop where
  al : p.toNat % 4 = 0
  fits : p.toNat + 4 * l.length < 2 ^ 64
  rd : ∀ (j : Nat) x, l[j]? = some x → ld32 C m (slot4 p j) = some x

theorem slot4_zero (p : W) : slot4 p 0 = p := by simp [slot4]

theorem ArgsAt.toNat {C : Ctx} {m : W → W} {p : W} {l : List W} (h : ArgsAt C m p l) {j : Nat}
    (hj : j ≤ l.length) : (slot4 p j).toNat = p.toNat + 4 * j := slot4_toNat h.fits hj

/-- Words that are as they were still hold the list. -/
theorem ArgsAt.congr {C : Ctx} {m m' : W → W} {p : W} {l : List W} (h : ArgsAt C m p l)
    (hm : ∀ a : W, a.toNat % 4 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 4 * l.length →
      ld32 C m' a = ld32 C m a) : ArgsAt C m' p l :=
  { h with
    rd := fun j x hx => by
      have hj : j < l.length := (List.getElem?_eq_some_iff.mp hx).1
      have q := h.toNat (Nat.le_of_lt hj)
      have := h.al
      rw [hm _ (by omega) (by omega) (by omega)]; exact h.rd j x hx }

/-- Two lists one after the other. -/
theorem ArgsAt.append {C : Ctx} {m : W → W} {p : W} {l l' : List W} (h : ArgsAt C m p l)
    (h' : ArgsAt C m (slot4 p l.length) l') : ArgsAt C m p (l ++ l') := by
  have q := h.toNat (Nat.le_refl _)
  have f' := h'.fits
  refine ⟨h.al, by rw [List.length_append]; omega, fun j x hx => ?_⟩
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left hj] at hx; exact h.rd j x hx
  · rw [List.getElem?_append_right (by omega)] at hx
    have e : slot4 p j = slot4 (slot4 p l.length) (j - l.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e]; exact h'.rd _ x hx

/-- **The hash loop.** -/
theorem wp_fold {C : Ctx} {s : St σ} {p z : W} {l : List W} (h : ArgsAt C s.mem p l)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → W → List W)
    (hc : ∀ q a s, cond (loc q a) s = some (if q < slot4 p l.length then 1 else 0))
    (hb : ∀ q a, body (loc q a) = PM.ev (fun s => ld32 C s.mem q) fun v =>
      PM.pure (.norm (loc (q + 4) (hstep a v))))
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hQ : ∀ c, Q (.norm (loc (slot4 p l.length) (l.foldl hstep z))) ⟨s.mem, c, s.ffi⟩) :
    wp (PM.while cond body (loc p z)) Q X s := by
  refine wp_while (fun vs s' => ∃ j, j ≤ l.length ∧
    vs = loc (slot4 p j) ((l.take j).foldl hstep z) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_
    ⟨0, Nat.zero_le _, by rw [slot4_zero]; rfl, rfl, rfl⟩
  rintro vs ⟨m, c, f⟩ ⟨j, hj, rfl, hm, hf⟩
  obtain rfl : m = s.mem := hm
  obtain rfl : f = s.ffi := hf
  have q1 := h.toNat hj; have q2 := h.toNat (Nat.le_refl _)
  refine ⟨_, hc _ _ _, fun e => ?_, fun e => ?_⟩
  · have e := b2w.mp e
    rw [BitVec.lt_def, q1, q2] at e
    obtain rfl : j = l.length := by omega
    rw [List.take_length]; exact hQ c
  · have e : slot4 p j < slot4 p l.length := Decidable.byContradiction fun hn => e (b2w.mpr hn)
    rw [BitVec.lt_def, q1, q2] at e
    have hjl : j < l.length := by omega
    have hg : l[j]? = some l[j] := List.getElem?_eq_getElem hjl
    rw [hb]
    refine wp_ev (h.rd j _ hg) (wp_pure ⟨j + 1, hjl, ?_, rfl, rfl⟩)
    rw [foldl_take_succ hg, slot4_succ]

theorem take_ext {l l' : List W} {j : Nat} (h : l.take j = l'.take j) {x : W}
    (h1 : l[j]? = some x) (h2 : l'[j]? = some x) : l.take (j + 1) = l'.take (j + 1) := by
  rw [List.take_add_one, List.take_add_one, h, h1, h2]

/-- An offset in bytes. -/
def off4 (j : Nat) : W := BitVec.ofNat 64 (4 * j)
theorem off4_succ (j : Nat) : off4 j + 4 = off4 (j + 1) := by
  have h4 : (4 : W).toNat = 4 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [off4, BitVec.toNat_add, BitVec.toNat_ofNat, h4]; omega
theorem off4_toNat {j : Nat} (h : 4 * j < 2 ^ 64) : (off4 j).toNat = 4 * j := by
  rw [off4, BitVec.toNat_ofNat]; omega

/-- **The comparison loop**: the flag stays if the lists are equal, and is 0 if they are not. -/
theorem wp_cmp {C : Ctx} {s : St σ} {p q f0 : W} {l l' : List W} (h : ArgsAt C s.mem p l)
    (h' : ArgsAt C s.mem q l') (hlen : l.length = l'.length)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → W → List W)
    (hc : ∀ j a s, cond (loc j a) s = some (if j < off4 l.length then 1 else 0))
    {k : List W → PM σ SR}
    (hb : ∀ j a, body (loc j a) = PM.ev (fun s => ld32 C s.mem (p + j)) fun v =>
      PM.ev (fun s => ld32 C s.mem (q + j)) fun w =>
        PM.seqS (if v ≠ w then PM.pure (.brk (loc j 0)) else PM.pure (.norm (loc j a))) k)
    (hk : ∀ j a, k (loc j a) = PM.pure (.norm (loc (j + 4) a)))
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (heq : l = l' → ∀ j c, Q (.norm (loc j f0)) ⟨s.mem, c, s.ffi⟩)
    (hne : l ≠ l' → ∀ j c, Q (.norm (loc j 0)) ⟨s.mem, c, s.ffi⟩) :
    wp (PM.while cond body (loc 0 f0)) Q X s := by
  refine wp_while (fun vs s' => ∃ j, j ≤ l.length ∧ vs = loc (off4 j) f0 ∧ l.take j = l'.take j ∧
    s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨0, Nat.zero_le _, rfl, rfl, rfl, rfl⟩
  rintro vs ⟨m, c, f⟩ ⟨j, hj, rfl, ht, hm, hf⟩
  obtain rfl : m = s.mem := hm
  obtain rfl : f = s.ffi := hf
  have hfit := h.fits
  have q1 := off4_toNat (j := j) (by omega)
  have q2 := off4_toNat (j := l.length) (by omega)
  refine ⟨_, hc _ _ _, fun e => ?_, fun e => ?_⟩
  · have e := b2w.mp e
    rw [BitVec.lt_def, q1, q2] at e
    obtain rfl : j = l.length := by omega
    exact heq (by rw [List.take_length, hlen, List.take_length] at ht; exact ht) _ c
  · have e : off4 j < off4 l.length := Decidable.byContradiction fun hn => e (b2w.mpr hn)
    rw [BitVec.lt_def, q1, q2] at e
    have hjl : j < l.length := by omega
    have hg : l[j]? = some l[j] := List.getElem?_eq_getElem hjl
    have hg' : l'[j]? = some (l'[j]'(hlen ▸ hjl)) := List.getElem?_eq_getElem (hlen ▸ hjl)
    rw [hb]
    refine wp_ev (h.rd j _ hg) (wp_ev (h'.rd j _ hg') (wp_seqS (wp_ite (fun n => ?_) fun n => ?_)))
    · refine wp_pure (hne (fun el => n ?_) _ _)
      subst el; exact Option.some.inj (hg.symm.trans hg')
    · have n : l[j] = l'[j]'(hlen ▸ hjl) := Decidable.byContradiction n
      refine wp_pure ?_
      show wp (k (loc (off4 j) f0)) _ _ _
      rw [hk]
      exact wp_pure ⟨j + 1, hjl, by rw [off4_succ], take_ext ht hg (by rw [n]; exact hg'), rfl, rfl⟩

/-- `wp_cmp` with the parts of the state apart, for unification. -/
theorem wp_cmp' {C : Ctx} {m : W → W} {cl : Nat} {fi : HolFfiState σ} {p q f0 : W} {l l' : List W}
    (h : ArgsAt C m p l) (h' : ArgsAt C m q l') (hlen : l.length = l'.length)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → W → List W)
    {vs : List W} {k : List W → PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hvs : vs = loc 0 f0)
    (hc : ∀ j a s, cond (loc j a) s = some (if j < off4 l.length then 1 else 0))
    (hb : ∀ j a, body (loc j a) = PM.ev (fun s => ld32 C s.mem (p + j)) fun v =>
      PM.ev (fun s => ld32 C s.mem (q + j)) fun w =>
        PM.seqS (if v ≠ w then PM.pure (.brk (loc j 0)) else PM.pure (.norm (loc j a))) k)
    (hk : ∀ j a, k (loc j a) = PM.pure (.norm (loc (j + 4) a)))
    (heq : l = l' → ∀ j c, Q (.norm (loc j f0)) ⟨m, c, fi⟩)
    (hne : l ≠ l' → ∀ j c, Q (.norm (loc j 0)) ⟨m, c, fi⟩) :
    wp (PM.while cond body vs) Q X ⟨m, cl, fi⟩ :=
  hvs ▸ wp_cmp (s := ⟨m, cl, fi⟩) h h' hlen loc hc hb hk heq hne

/-- **The copy loop**: the words from `d` on become the list at `p`; no other word changes.  The two
areas do not meet. -/
theorem wp_copy {C : Ctx} {s : St σ} {p d : W} {l : List W} (h : ArgsAt C s.mem p l)
    (hlo : ∀ x ∈ l, lo32 x = x) (da : d.toNat % 4 = 0) (df : d.toNat + 4 * l.length < 2 ^ 64)
    (hd : ∀ j, j < l.length → C.dom (align8 (slot4 d j)) = true)
    (hap : p.toNat + 4 * l.length ≤ d.toNat ∨ d.toNat + 4 * l.length ≤ p.toNat)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → List W)
    (hc : ∀ j s, cond (loc j) s = some (if j < off4 l.length then 1 else 0))
    (hb : ∀ j, body (loc j) = PM.ev (fun s => ld32 C s.mem (p + j)) fun v =>
      PM.upd (fun m => st32 C m (d + j) v) (PM.pure (.norm (loc (j + 4)))))
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hQ : ∀ m' c, ArgsAt C m' d l →
      (∀ a : W, a.toNat % 4 = 0 → (a.toNat < d.toNat ∨ d.toNat + 4 * l.length ≤ a.toNat) →
        ld32 C m' a = ld32 C s.mem a) →
      (∀ a : W, (∀ j, j < l.length → a ≠ align8 (slot4 d j)) → m' a = s.mem a) →
      Q (.norm (loc (off4 l.length))) ⟨m', c, s.ffi⟩) :
    wp (PM.while cond body (loc 0)) Q X s := by
  have sd : ∀ j, j ≤ l.length → (slot4 d j).toNat = d.toNat + 4 * j := fun j hj => slot4_toNat df hj
  refine wp_while (fun vs s' => ∃ j, j ≤ l.length ∧ vs = loc (off4 j) ∧ s'.ffi = s.ffi ∧
    (∀ (i : Nat) x, i < j → l[i]? = some x → ld32 C s'.mem (slot4 d i) = some x) ∧
    (∀ a : W, a.toNat % 4 = 0 → (a.toNat < d.toNat ∨ d.toNat + 4 * l.length ≤ a.toNat) →
      ld32 C s'.mem a = ld32 C s.mem a) ∧
    (∀ a : W, (∀ j, j < l.length → a ≠ align8 (slot4 d j)) → s'.mem a = s.mem a)) ?_
    ⟨0, Nat.zero_le _, rfl, rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl,
      fun _ _ => rfl⟩
  rintro vs ⟨m, c, f⟩ ⟨j, hj, rfl, hf, hw, ho, ho8⟩
  obtain rfl : f = s.ffi := hf
  have hw : ∀ (i : Nat) x, i < j → l[i]? = some x → ld32 C m (slot4 d i) = some x := hw
  have q1 := off4_toNat (j := j) (by omega)
  have q2 := off4_toNat (j := l.length) (by omega)
  refine ⟨_, hc _ _, fun e => ?_, fun e => ?_⟩
  · have e := b2w.mp e
    rw [BitVec.lt_def, q1, q2] at e
    obtain rfl : j = l.length := by omega
    exact hQ m c ⟨da, df, fun i x hx => hw i x (List.getElem?_eq_some_iff.mp hx).1 hx⟩ ho ho8
  · have e : off4 j < off4 l.length := Decidable.byContradiction fun hn => e (b2w.mpr hn)
    rw [BitVec.lt_def, q1, q2] at e
    have hjl : j < l.length := by omega
    have hg : l[j]? = some l[j] := List.getElem?_eq_getElem hjl
    have r1 := h.toNat (Nat.le_of_lt hjl); have r2 := sd j hj; have r3 := h.al
    rw [hb]
    refine wp_ev (a := l[j]) ((ho (slot4 p j) (by omega) (by omega)).trans (h.rd j _ hg)) ?_
    obtain ⟨m2, e2, w2, g2, k2⟩ := st32_frame (C := C) (m := m) l[j] (a := slot4 d j) (by omega)
      (hd j hjl)
    refine wp_upd (m := m2) e2 (wp_pure ⟨j + 1, hjl, by rw [off4_succ], rfl, fun i x hi hx => ?_,
      fun a a1 a2 => ?_, fun a a1 => ?_⟩)
    · by_cases hij : i = j
      · subst hij
        obtain rfl := Option.some.inj (hg.symm.trans hx)
        rw [show ld32 C m2 (slot4 d i) = _ from w2, hlo _ (List.getElem_mem hjl)]
      · have r4 := sd i (by omega)
        exact (g2 _ (by omega) (ne_of_toNat (by omega))).trans (hw i x (by omega) hx)
    · exact (g2 a a1 (ne_of_toNat (by omega))).trans (ho a a1 a2)
    · exact (k2 a (a1 j hjl)).trans (ho8 a a1)

/-- One step of a running maximum of `g`. -/
def mstep (g : W → W) (v x : W) : W := if v < g x then g x else v

/-- **The copy loop with a maximum**: as `wp_copy`, and the largest `g` of the words is kept. -/
theorem wp_copyMax {C : Ctx} {s : St σ} {p d z : W} {l : List W} {g : W → W} {adr : W → W} (h : ArgsAt C s.mem p l)
    (hlo : ∀ x ∈ l, lo32 x = x) (da : d.toNat % 4 = 0) (df : d.toNat + 4 * l.length < 2 ^ 64)
    (hd : ∀ j, j < l.length → C.dom (align8 (slot4 d j)) = true)
    (hap : p.toNat + 4 * l.length ≤ d.toNat ∨ d.toNat + 4 * l.length ≤ p.toNat)
    (hg : ∀ x ∈ l, ∀ m' : W → W, (∀ a : W, (∀ j, j < l.length → a ≠ align8 (slot4 d j)) →
      m' a = s.mem a) → ld32 C m' (adr x) = some (g x))
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → W → List W) {k : W → W → W → W → PM σ SR}
    (hc : ∀ j v s, cond (loc j v) s = some (if j < off4 l.length then 1 else 0))
    (hb : ∀ j v, body (loc j v) = PM.ev (fun s => ld32 C s.mem (p + j)) fun x =>
      PM.upd (fun m => st32 C m (d + j) x) (PM.ev (fun s => ld32 C s.mem (adr x)) (k j v x)))
    (hk : ∀ j v x s (Q : SR → St σ → Prop) (X : MlS → W → St σ → Prop),
      Q (.norm (loc (j + 4) (mstep g v x))) s → wp (k j v x (g x)) Q X s)
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hQ : ∀ m' c, ArgsAt C m' d l →
      (∀ a : W, a.toNat % 4 = 0 → (a.toNat < d.toNat ∨ d.toNat + 4 * l.length ≤ a.toNat) →
        ld32 C m' a = ld32 C s.mem a) →
      (∀ a : W, (∀ j, j < l.length → a ≠ align8 (slot4 d j)) → m' a = s.mem a) →
      Q (.norm (loc (off4 l.length) (l.foldl (mstep g) z))) ⟨m', c, s.ffi⟩) :
    wp (PM.while cond body (loc 0 z)) Q X s := by
  have sd : ∀ j, j ≤ l.length → (slot4 d j).toNat = d.toNat + 4 * j := fun j hj => slot4_toNat df hj
  refine wp_while (fun vs s' => ∃ j, j ≤ l.length ∧ vs = loc (off4 j) ((l.take j).foldl (mstep g) z) ∧ s'.ffi = s.ffi ∧
    (∀ (i : Nat) x, i < j → l[i]? = some x → ld32 C s'.mem (slot4 d i) = some x) ∧
    (∀ a : W, a.toNat % 4 = 0 → (a.toNat < d.toNat ∨ d.toNat + 4 * l.length ≤ a.toNat) →
      ld32 C s'.mem a = ld32 C s.mem a) ∧
    (∀ a : W, (∀ j, j < l.length → a ≠ align8 (slot4 d j)) → s'.mem a = s.mem a)) ?_
    ⟨0, Nat.zero_le _, rfl, rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl,
      fun _ _ => rfl⟩
  rintro vs ⟨m, c, f⟩ ⟨j, hj, rfl, hf, hw, ho, ho8⟩
  obtain rfl : f = s.ffi := hf
  have hw : ∀ (i : Nat) x, i < j → l[i]? = some x → ld32 C m (slot4 d i) = some x := hw
  have q1 := off4_toNat (j := j) (by omega)
  have q2 := off4_toNat (j := l.length) (by omega)
  refine ⟨_, hc _ _ _, fun e => ?_, fun e => ?_⟩
  · have e := b2w.mp e
    rw [BitVec.lt_def, q1, q2] at e
    obtain rfl : j = l.length := by omega
    rw [List.take_length]
    exact hQ m c ⟨da, df, fun i x hx => hw i x (List.getElem?_eq_some_iff.mp hx).1 hx⟩ ho ho8
  · have e : off4 j < off4 l.length := Decidable.byContradiction fun hn => e (b2w.mpr hn)
    rw [BitVec.lt_def, q1, q2] at e
    have hjl : j < l.length := by omega
    have hg' : l[j]? = some l[j] := List.getElem?_eq_getElem hjl
    have r1 := h.toNat (Nat.le_of_lt hjl); have r2 := sd j hj; have r3 := h.al
    rw [hb]
    refine wp_ev (a := l[j]) ((ho (slot4 p j) (by omega) (by omega)).trans (h.rd j _ hg')) ?_
    obtain ⟨m2, e2, w2, g2, k2⟩ := st32_frame (C := C) (m := m) l[j] (a := slot4 d j) (by omega)
      (hd j hjl)
    have ho2 : ∀ a : W, (∀ j, j < l.length → a ≠ align8 (slot4 d j)) → m2 a = s.mem a :=
      fun a a1 => (k2 a (a1 j hjl)).trans (ho8 a a1)
    refine wp_upd (m := m2) e2 (wp_ev (hg _ (List.getElem_mem hjl) m2 ho2) (hk _ _ _ _ _ _
      ⟨j + 1, hjl, by rw [off4_succ, List.take_add_one, hg', List.foldl_append]; rfl, rfl,
        fun i x hi hx => ?_, fun a a1 a2 => ?_, ho2⟩))
    · by_cases hij : i = j
      · subst hij
        obtain rfl := Option.some.inj (hg'.symm.trans hx)
        rw [show ld32 C m2 (slot4 d i) = _ from w2, hlo _ (List.getElem_mem hjl)]
      · have r4 := sd i (by omega)
        exact (g2 _ (by omega) (ne_of_toNat (by omega))).trans (hw i x (by omega) hx)
    · exact (g2 a a1 (ne_of_toNat (by omega))).trans (ho a a1 a2)

/-- **The maximum of a list**, without a copy. -/
theorem wp_max {C : Ctx} {s : St σ} {p z : W} {l : List W} {g : W → W} {adr : W → W}
    (h : ArgsAt C s.mem p l) (hg : ∀ x ∈ l, ld32 C s.mem (adr x) = some (g x))
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → W → List W)
    {k : W → W → W → W → PM σ SR}
    (hc : ∀ q v s, cond (loc q v) s = some (if q < slot4 p l.length then 1 else 0))
    (hb : ∀ q v, body (loc q v) = PM.ev (fun s => ld32 C s.mem q) fun x =>
      PM.ev (fun s => ld32 C s.mem (adr x)) (k q v x))
    (hk : ∀ q v x s (Q : SR → St σ → Prop) (X : MlS → W → St σ → Prop),
      Q (.norm (loc (q + 4) (mstep g v x))) s → wp (k q v x (g x)) Q X s)
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (hQ : ∀ c, Q (.norm (loc (slot4 p l.length) (l.foldl (mstep g) z))) ⟨s.mem, c, s.ffi⟩) :
    wp (PM.while cond body (loc p z)) Q X s := by
  refine wp_while (fun vs s' => ∃ j, j ≤ l.length ∧
    vs = loc (slot4 p j) ((l.take j).foldl (mstep g) z) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_
    ⟨0, Nat.zero_le _, by rw [slot4_zero]; rfl, rfl, rfl⟩
  rintro vs ⟨m, c, f⟩ ⟨j, hj, rfl, hm, hf⟩
  obtain rfl : m = s.mem := hm
  obtain rfl : f = s.ffi := hf
  have q1 := h.toNat hj; have q2 := h.toNat (Nat.le_refl _)
  refine ⟨_, hc _ _ _, fun e => ?_, fun e => ?_⟩
  · have e := b2w.mp e
    rw [BitVec.lt_def, q1, q2] at e
    obtain rfl : j = l.length := by omega
    rw [List.take_length]; exact hQ c
  · have e : slot4 p j < slot4 p l.length := Decidable.byContradiction fun hn => e (b2w.mpr hn)
    rw [BitVec.lt_def, q1, q2] at e
    have hjl : j < l.length := by omega
    have hg' : l[j]? = some l[j] := List.getElem?_eq_getElem hjl
    rw [hb]
    refine wp_ev (h.rd j _ hg') (wp_ev (hg _ (List.getElem_mem hjl)) (hk _ _ _ _ _ _
      ⟨j + 1, hjl, ?_, rfl, rfl⟩))
    rw [slot4_succ, List.take_add_one, hg', List.foldl_append]; rfl

end ConPanqueque.Lift

#print axioms ConPanqueque.Lift.wp_fold
#print axioms ConPanqueque.Lift.wp_cmp
#print axioms ConPanqueque.Lift.wp_copy
#print axioms ConPanqueque.Lift.wp_copyMax
#print axioms ConPanqueque.Lift.wp_max
