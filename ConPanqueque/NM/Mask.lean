import ConPanqueque.NM.Value

/-!
# NM/Mask: free-index masks, and frame trimming

A node's mask is the prototype's 64-bit word (PROTOTYPE-SPEC Part C §1.4): bit `i ≤ 62` says
that index `i` may occur loose, bit 63 (`ovf`) that some index `≥ 63` may.  With the overflow bit goes a lower bound of those indices (`nfar`).  It is an
OVER-approximation of `Expr.hasLooseBVar` (`nmask_sound`); nothing else about it is used by the
soundness proof.  The definition follows the prototype bit for bit, because the mask decides
which slots a closure keeps, hence the identity of values in the flat layer.

`trimFor e fr` is `fr_make(fr, nmask e, NF_LP e, push = 0)`: the frame restricted to the slots
the mask keeps (a dropped slot holds `dummy`; trailing `dummy` slots are removed), with the
identity instance when the node mentions no level parameter.  `trimFor_rb`: a trimmed frame
reads the node back as the frame did.
-/

namespace NM
open ConLeche

/-- The prototype's mask word: `low` are bits 0..62, `ovf` is bit 63. -/
structure Mask where
  low : Nat
  ovf : Bool

namespace Mask

/-- Does the mask keep the binding of index `i`? -/
def keep (m : Mask) (i : Nat) : Bool := if i < 63 then m.low.testBit i else m.ovf

def empty : Mask := ⟨0, false⟩

def bvar (i : Nat) : Mask := if i < 63 then ⟨1 <<< i, false⟩ else ⟨0, true⟩

def or (a b : Mask) : Mask := ⟨a.low ||| b.low, a.ovf || b.ovf⟩

/-- `MSHIFT`: the mask of a binder body, seen from outside the binder.  `fr` is a lower bound of the indices
from 63 on: only if it is 63 can the index 63 occur, which becomes 62; others may remain above. -/
def down (m : Mask) (fr : Nat) : Mask := ⟨(m.low >>> 1) ||| (if m.ovf && fr == 63 then 1 <<< 62 else 0), m.ovf⟩

/-- `NOFAR`: there is no index from 63 on. -/
def nofar : Nat := 4294967295

/-- `FSHIFT`: the bound, seen from outside the binder. -/
def fdown (m : Mask) (fr : Nat) : Nat := if m.ovf then (if fr = 63 then 63 else fr - 1) else nofar

/-- The final cut: a node whose range is at most 63 has an exact mask below its range. -/
def clip (r : Nat) (m : Mask) : Mask := if r ≤ 63 then ⟨m.low &&& (2 ^ r - 1), false⟩ else m

@[simp] theorem keep_empty (i : Nat) : empty.keep i = false := by
  simp [keep, empty]

theorem keep_bvar (i : Nat) : (bvar i).keep i = true := by
  by_cases h : i < 63
  · simp [keep, bvar, h, Nat.testBit_shiftLeft]
  · simp [keep, bvar, h]

theorem keep_or (a b : Mask) (i : Nat) : (a.or b).keep i = (a.keep i || b.keep i) := by
  by_cases h : i < 63 <;> simp [keep, Mask.or, h, Nat.testBit_or]

/-- After the cut, the bound counts only with the overflow bit. -/
def cut (r : Nat) (m : Mask) (fr : Nat) : Mask × Nat := (m.clip r, if (m.clip r).ovf then fr else nofar)

theorem keep_down {m : Mask} {fr i : Nat} (h : m.keep (i + 1) = true) (hf : 63 ≤ i + 1 → fr ≤ i + 1) (h63 : 63 ≤ fr) : (m.down fr).keep i = true := by
  by_cases h1 : i + 1 < 63
  · have h2 : i < 63 := by omega
    simp only [keep, h1, ↓reduceIte] at h
    simp only [keep, down, h2, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
    left; rw [Nat.add_comm]; exact h
  · simp only [keep, h1, ↓reduceIte] at h
    by_cases h2 : i < 63
    · have : i = 62 := by omega
      subst this
      obtain rfl : fr = 63 := by have := hf (by omega); omega
      simp [keep, down, h, Nat.testBit_or]
      exact Or.inr (by decide)
    · simp [keep, down, h2, h]

theorem keep_clip {m : Mask} {r i : Nat} (hi : i < r) (h : m.keep i = true) :
    (m.clip r).keep i = true := by
  by_cases hr : r ≤ 63
  · have h2 : i < 63 := by omega
    simp only [keep, h2, ↓reduceIte] at h
    simp [keep, clip, hr, h2, h, hi]
  · simp only [clip, hr, ↓reduceIte]; exact h

theorem keep_clip' {m : Mask} {r i : Nat} (hi : i < r ∨ 65535 ≤ r) (h : m.keep i = true) :
    (m.clip r).keep i = true := by
  rcases hi with hi | hi
  · exact keep_clip hi h
  · simp only [clip, show ¬ r ≤ 63 by omega, ↓reduceIte]; exact h

end Mask

/-- A node's range: one more than its largest loose index (`0` = closed), as the machine keeps it: it stops at `65535`, and
a range of `65535` stays under binders (`r - 1 + r / 65535`). -/
def rng : Expr → Nat
  | .bvar i => min (i + 1) 65535
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a => max (rng f) (rng a)
  | .lam ty b | .forallE ty b => max (rng ty) (rng b - 1 + rng b / 65535)
  | .letE ty v b => max (max (rng ty) (rng v)) (rng b - 1 + rng b / 65535)
  | .proj _ _ e => rng e

/-- A range fits 16 bits. -/
theorem rng_le : ∀ e : Expr, rng e ≤ 65535 := by
  intro e
  induction e with
  | bvar j => simp only [rng]; omega
  | app f a ihf iha => simp only [rng]; omega
  | lam ty b iht ihb => simp only [rng]; omega
  | forallE ty b iht ihb => simp only [rng]; omega
  | letE ty v b iht ihv ihb => simp only [rng]; omega
  | proj _ _ e ih => exact ih
  | _ => simp only [rng]; omega

/-- **A node's mask, and the lower bound of its indices from 63 on** (`nd_new`). -/
def nmaskF : Expr → Mask × Nat
  | .bvar i => (Mask.bvar i, if i < 63 then Mask.nofar else min i 4294967294)
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => (Mask.empty, Mask.nofar)
  | .app f a => Mask.cut (rng (.app f a)) ((nmaskF f).1.or (nmaskF a).1) (min (nmaskF f).2 (nmaskF a).2)
  | .lam ty b => Mask.cut (rng (.lam ty b)) ((nmaskF ty).1.or ((nmaskF b).1.down (nmaskF b).2)) (min (nmaskF ty).2 ((nmaskF b).1.fdown (nmaskF b).2))
  | .forallE ty b => Mask.cut (rng (.forallE ty b)) ((nmaskF ty).1.or ((nmaskF b).1.down (nmaskF b).2)) (min (nmaskF ty).2 ((nmaskF b).1.fdown (nmaskF b).2))
  | .letE ty v b => Mask.cut (rng (.letE ty v b)) (((nmaskF ty).1.or (nmaskF v).1).or ((nmaskF b).1.down (nmaskF b).2))
      (min (min (nmaskF ty).2 (nmaskF v).2) ((nmaskF b).1.fdown (nmaskF b).2))
  | .proj s i e => Mask.cut (rng (.proj s i e)) (nmaskF e).1 (nmaskF e).2

/-- **A node's mask** (`nmask`). -/
def nmask (e : Expr) : Mask := (nmaskF e).1
/-- The lower bound of its indices from 63 on. -/
def nfar (e : Expr) : Nat := (nmaskF e).2

theorem nmask_bvar (i : Nat) : nmask (.bvar i) = Mask.bvar i := rfl
theorem nmask_app (f a : Expr) : nmask (.app f a) = ((nmask f).or (nmask a)).clip (rng (.app f a)) := rfl
theorem nmask_lam (ty b : Expr) : nmask (.lam ty b) = ((nmask ty).or ((nmask b).down (nfar b))).clip (rng (.lam ty b)) := rfl
theorem nmask_pi (ty b : Expr) : nmask (.forallE ty b) = ((nmask ty).or ((nmask b).down (nfar b))).clip (rng (.forallE ty b)) := rfl
theorem nmask_letE (ty v b : Expr) : nmask (.letE ty v b) = (((nmask ty).or (nmask v)).or ((nmask b).down (nfar b))).clip (rng (.letE ty v b)) := rfl
theorem nmask_proj (s : Name) (i : Nat) (e : Expr) : nmask (.proj s i e) = (nmask e).clip (rng (.proj s i e)) := rfl

theorem Mask.cut_ge {r : Nat} {m : Mask} {fr : Nat} (h : 63 ≤ fr ∧ fr ≤ nofar) : 63 ≤ (Mask.cut r m fr).2 ∧ (Mask.cut r m fr).2 ≤ nofar := by
  unfold Mask.cut nofar at *; dsimp only; split <;> omega
theorem Mask.fdown_ge {m : Mask} {fr : Nat} (h : 63 ≤ fr ∧ fr ≤ nofar) : 63 ≤ m.fdown fr ∧ m.fdown fr ≤ nofar := by
  unfold Mask.fdown nofar at *; split
  · split <;> omega
  · omega

/-- The bound is one of indices from 63 on. -/
theorem nfar_ge : ∀ e : Expr, 63 ≤ nfar e ∧ nfar e ≤ Mask.nofar := by
  intro e
  induction e with
  | bvar i => unfold nfar nmaskF Mask.nofar; dsimp only; split <;> omega
  | app f a ihf iha => unfold nfar at *; exact Mask.cut_ge (by omega)
  | lam ty b iht ihb => unfold nfar at *; have := Mask.fdown_ge (m := (nmaskF b).1) ihb; exact Mask.cut_ge (by omega)
  | forallE ty b iht ihb => unfold nfar at *; have := Mask.fdown_ge (m := (nmaskF b).1) ihb; exact Mask.cut_ge (by omega)
  | letE ty v b iht ihv ihb => unfold nfar at *; have := Mask.fdown_ge (m := (nmaskF b).1) ihb; exact Mask.cut_ge (by omega)
  | proj _ _ e ih => unfold nfar at *; exact Mask.cut_ge ih
  | _ => unfold nfar nmaskF Mask.nofar; dsimp only; omega

/-- Without the overflow bit there is no bound. -/
theorem nfar_no {e : Expr} (h : (nmask e).ovf = false) : nfar e = Mask.nofar := by
  unfold nmask at h; unfold nfar
  cases e with
  | bvar i =>
    unfold nmaskF Mask.bvar at h ⊢; dsimp only at h ⊢
    by_cases c : i < 63
    · rw [ite_eq_left c]
    · rw [ite_eq_right c] at h; exact nomatch h
  | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ | proj _ _ _ =>
    unfold nmaskF Mask.cut at h ⊢; dsimp only at h ⊢; rw [h]; rfl
  | _ => rfl

/-- A loose index lies below the range, or the range is full. -/
theorem lt_rng : ∀ (e : Expr) (i : Nat), e.hasLooseBVar i = true → i < rng e ∨ 65535 ≤ rng e := by
  intro e
  induction e with
  | bvar j => intro i h; simp [Expr.hasLooseBVar] at h; simp only [rng]; omega
  | fvar _ _ => intro i h; simp [Expr.hasLooseBVar] at h
  | sort _ => intro i h; simp [Expr.hasLooseBVar] at h
  | const _ _ => intro i h; simp [Expr.hasLooseBVar] at h
  | lit _ => intro i h; simp [Expr.hasLooseBVar] at h
  | app f a ihf iha =>
    intro i h
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    simp only [rng]
    rcases h with h | h
    · have := ihf i h; omega
    · have := iha i h; omega
  | lam ty b iht ihb =>
    intro i h
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    simp only [rng]
    rcases h with h | h
    · have := iht i h; omega
    · have := ihb _ h; omega
  | forallE ty b iht ihb =>
    intro i h
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    simp only [rng]
    rcases h with h | h
    · have := iht i h; omega
    · have := ihb _ h; omega
  | letE ty v b iht ihv ihb =>
    intro i h
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    simp only [rng]
    rcases h with (h | h) | h
    · have := iht i h; omega
    · have := ihv i h; omega
    · have := ihb _ h; omega
  | proj _ _ e ih => intro i h; simp only [Expr.hasLooseBVar] at h; exact ih i h

/-- The index `i` is allowed by a mask and a bound. -/
def MaskS (p : Mask × Nat) (i : Nat) : Prop := p.1.keep i = true ∧ (63 ≤ i → p.2 ≤ i)

theorem MaskS.left {p q : Mask × Nat} {i : Nat} (h : MaskS p i) : MaskS (p.1.or q.1, min p.2 q.2) i :=
  ⟨by rw [Mask.keep_or, h.1, Bool.true_or], fun x => Nat.le_trans (Nat.min_le_left _ _) (h.2 x)⟩
theorem MaskS.right {p q : Mask × Nat} {i : Nat} (h : MaskS q i) : MaskS (p.1.or q.1, min p.2 q.2) i :=
  ⟨by rw [Mask.keep_or, h.1, Bool.or_true], fun x => Nat.le_trans (Nat.min_le_right _ _) (h.2 x)⟩
theorem MaskS.cut {m : Mask} {fr r i : Nat} (hi : i < r ∨ 65535 ≤ r) (h : MaskS (m, fr) i) : MaskS (Mask.cut r m fr) i := by
  have k := Mask.keep_clip' hi h.1
  refine ⟨k, fun x => ?_⟩
  have o : (m.clip r).ovf = true := by rw [Mask.keep, ite_eq_right (by omega)] at k; exact k
  show (if (m.clip r).ovf = true then fr else _) ≤ i
  rw [ite_eq_left o]; exact h.2 x
theorem MaskS.down {p : Mask × Nat} {i : Nat} (h : MaskS p (i + 1)) (h63 : 63 ≤ p.2) : MaskS (p.1.down p.2, p.1.fdown p.2) i := by
  refine ⟨Mask.keep_down h.1 h.2 h63, fun x => ?_⟩
  have k := h.1
  have o : p.1.ovf = true := by rw [Mask.keep, ite_eq_right (by omega)] at k; exact k
  have := h.2 (by omega)
  show (if p.1.ovf = true then _ else _) ≤ i
  rw [ite_eq_left o]; split <;> omega

/-- **The mask and the bound allow every loose index.** -/
theorem nmaskF_sound : ∀ (e : Expr) (i : Nat), e.hasLooseBVar i = true → MaskS (nmaskF e) i := by
  intro e
  induction e with
  | bvar j =>
    intro i h; simp [Expr.hasLooseBVar] at h; subst h
    refine ⟨Mask.keep_bvar _, fun x => ?_⟩
    show (if _ then _ else _) ≤ _
    rw [ite_eq_right (by omega)]; omega
  | fvar _ _ => intro i h; simp [Expr.hasLooseBVar] at h
  | sort _ => intro i h; simp [Expr.hasLooseBVar] at h
  | const _ _ => intro i h; simp [Expr.hasLooseBVar] at h
  | lit _ => intro i h; simp [Expr.hasLooseBVar] at h
  | app f a ihf iha =>
    intro i h
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    refine MaskS.cut (lt_rng _ i (by simp only [Expr.hasLooseBVar, Bool.or_eq_true]; exact h)) ?_
    rcases h with h | h
    · exact (ihf i h).left (q := nmaskF a)
    · exact (iha i h).right (p := nmaskF f)
  | lam ty b iht ihb =>
    intro i h
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    refine MaskS.cut (lt_rng _ i (by simp only [Expr.hasLooseBVar, Bool.or_eq_true]; exact h)) ?_
    rcases h with h | h
    · exact (iht i h).left (q := ((nmaskF b).1.down (nmaskF b).2, (nmaskF b).1.fdown (nmaskF b).2))
    · exact ((ihb _ h).down (nfar_ge b).1).right (p := nmaskF ty)
  | forallE ty b iht ihb =>
    intro i h
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    refine MaskS.cut (lt_rng _ i (by simp only [Expr.hasLooseBVar, Bool.or_eq_true]; exact h)) ?_
    rcases h with h | h
    · exact (iht i h).left (q := ((nmaskF b).1.down (nmaskF b).2, (nmaskF b).1.fdown (nmaskF b).2))
    · exact ((ihb _ h).down (nfar_ge b).1).right (p := nmaskF ty)
  | letE ty v b iht ihv ihb =>
    intro i h
    simp only [Expr.hasLooseBVar, Bool.or_eq_true] at h
    refine MaskS.cut (lt_rng _ i (by simp only [Expr.hasLooseBVar, Bool.or_eq_true]; exact h)) ?_
    rcases h with (h | h) | h
    · exact ((iht i h).left (q := nmaskF v)).left (q := ((nmaskF b).1.down (nmaskF b).2, (nmaskF b).1.fdown (nmaskF b).2))
    · exact ((ihv i h).right (p := nmaskF ty)).left (q := ((nmaskF b).1.down (nmaskF b).2, (nmaskF b).1.fdown (nmaskF b).2))
    · exact ((ihb _ h).down (nfar_ge b).1).right (p := ((nmaskF ty).1.or (nmaskF v).1, min (nmaskF ty).2 (nmaskF v).2))
  | proj _ _ e ih =>
    intro i h
    refine MaskS.cut (lt_rng _ i h) ?_
    simp only [Expr.hasLooseBVar] at h
    exact ih i h

/-- **The mask over-approximates the loose indices.** -/
theorem nmask_sound (e : Expr) (i : Nat) (h : e.hasLooseBVar i = true) : (nmask e).keep i = true := (nmaskF_sound e i h).1

/-! ## Trimming -/

/-- The slots from index `k` on, restricted to those the mask keeps; trailing `dummy` slots
are removed. -/
def trimGo (m : Mask) : Nat → List Val → List Val
  | _, [] => []
  | k, v :: vs =>
    let r := trimGo m (k + 1) vs
    let x := if m.keep k then v else Val.dummy
    if r.isEmpty && x.isDummy then [] else x :: r

/-- **The frame for a node, read out of `fr`** (`fr_make` with `push = 0`). -/
def trimFor (e : Expr) (fr : Frame) : Frame :=
  ⟨if e.hasLevelParam then fr.inst else Inst.id, trimGo (nmask e) 0 fr.slots⟩

/-- A kept slot holding a value survives trimming. -/
theorem trimGo_get {m : Mask} : ∀ {env : List Val} {k i : Nat} {v : Val},
    env[i]? = some v → v.isDummy = false → m.keep (k + i) = true →
    (trimGo m k env)[i]? = some v
  | [], _, _, _, h, _, _ => nomatch h
  | x :: xs, k, 0, v, h, hd, hk => by
    obtain rfl : x = v := by simpa using h
    simp only [trimGo, Nat.add_zero] at hk ⊢
    simp [hk, hd]
  | x :: xs, k, i + 1, v, h, hd, hk => by
    have h' : xs[i]? = some v := by simpa using h
    have ih := trimGo_get (m := m) (k := k + 1) h' hd (by rw [← hk]; congr 1; omega)
    have hne : (trimGo m (k + 1) xs).isEmpty = false := by
      cases hr : trimGo m (k + 1) xs with
      | nil => rw [hr] at ih; exact nomatch ih
      | cons _ _ => rfl
    simp only [trimGo, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ]
    exact ih

/-- A slot of a trimmed environment holds the original value or `dummy`. -/
theorem trimGo_mem {m : Mask} : ∀ {env : List Val} {k : Nat} {v : Val},
    v ∈ trimGo m k env → v ∈ env ∨ v = Val.dummy
  | [], _, _, h => nomatch h
  | x :: xs, k, v, h => by
    have key : ∀ (c : Bool) (y : Val) (r : List Val),
        v ∈ (if c = true then [] else y :: r) → v = y ∨ v ∈ r := by
      intro c y r h
      cases c
      · simpa using h
      · exact nomatch h
    simp only [trimGo] at h
    rcases key _ _ _ h with rfl | h
    · split
      · exact Or.inl List.mem_cons_self
      · exact Or.inr rfl
    · exact (trimGo_mem h).imp (List.mem_cons_of_mem _) id

theorem trimGo_WFs {m : Mask} {env : List Val} {k : Nat} (h : WFs env) : WFs (trimGo m k env) := by
  rw [WFs_iff] at *
  intro v hv
  rcases trimGo_mem hv with hv | rfl
  · exact h v hv
  · simp [Val.WF]

theorem trimFor_covers {e : Expr} {fr : Frame} (h : Covers e fr.slots) :
    Covers e (trimFor e fr).slots := by
  intro i hi
  obtain ⟨v, hv, hd⟩ := h i hi
  exact ⟨v, trimGo_get hv hd (by rw [Nat.zero_add]; exact nmask_sound e i hi), hd⟩

theorem trimFor_WF {e : Expr} {fr : Frame} (h : fr.WF e) : (trimFor e fr).WF e :=
  ⟨trimGo_WFs h.slots, trimFor_covers h.covers⟩

/-- Dropping the instance of a node that mentions no level parameter. -/
theorem instLevels_trim (e : Expr) (i : Inst) :
    e.instantiateLevelParams (if e.hasLevelParam then i else Inst.id).ps
        (if e.hasLevelParam then i else Inst.id).us = e.instantiateLevelParams i.ps i.us := by
  cases h : e.hasLevelParam with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Expr.instantiateLevelParams_eq_self h, Expr.instantiateLevelParams_eq_self h]

/-- **Frame trimming is correct**: the trimmed frame reads the node back as the frame did. -/
theorem trimFor_rb {e : Expr} {fr : Frame} (h : fr.WF e) : (trimFor e fr).rb e = fr.rb e := by
  have hc := rbs_closed _ h.slots
  show clos e _ _ = clos e _ _
  unfold clos
  rw [show (trimFor e fr).inst = (if e.hasLevelParam then fr.inst else Inst.id) from rfl,
    instLevels_trim]
  refine instantiateList_congr _ 0 _ _ fun i hi => ?_
  rw [Nat.zero_add, Expr.hasLooseBVar_instantiateLevelParams] at hi
  obtain ⟨v, hv, hd⟩ := h.covers i hi
  have hg : (rbs fr.slots)[i]? = some v.rb := by rw [rbs_getElem?, hv]; rfl
  refine ⟨v.rb, ?_, hg, hc _ (List.mem_of_getElem? hg)⟩
  rw [rbs_getElem?, show (trimFor e fr).slots = trimGo (nmask e) 0 fr.slots from rfl,
    trimGo_get hv hd (by rw [Nat.zero_add]; exact nmask_sound e i hi)]
  rfl

end NM
