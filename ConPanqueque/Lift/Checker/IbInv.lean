import ConPanqueque.Lift.Checker.RcDc1
import ConPanqueque.Lift.Checker.IndTxt

/-!
# the arrays of an inductive block, as read

A row is 64 bytes: `RowK` says what its sixteen half words are.  **`IbI`**: the arrays hold the records read so far.  **`Mid`**: and one more row is being written.  The reader is the same in both readings of a block; what differs is how an expression's index is looked up, and `IbK` abstracts it.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem ld32_rg {m m' : W → W} {a : W} (h4 : a.toNat % 4 = 0) (h : ∀ q : W, q.toNat ≤ a.toNat → a.toNat < q.toNat + 8 → m' q = m q) : ld32 C m' a = ld32 C m a :=
  ConPanqueque.Lift.Memo.ld32_congr h4 (h _ (by have := align8_toNat a; omega) (by have := align8_toNat a; omega))

/-! ### Rows -/

/-- Row `k` of a table of 64-byte rows. -/
def rwA (T : W) (k : Nat) : W := T + nw k <<< (6 : Nat)
/-- Place `k` of a table of 32-bit words. -/
def plA (k : Nat) : W := 292326211584 + nw k <<< (2 : Nat)
/-- Rule `k`. -/
def ruA (k : Nat) : W := 292074553344 + nw k <<< (4 : Nat)

theorem rwA_nat {T : W} {k : Nat} (hk : k < 1048576) (hT : T.toNat < 2 ^ 40) : (rwA T k).toNat = T.toNat + 64 * k := by
  unfold rwA; rw [BitVec.toNat_add, shl_nat, nw64 (by omega)]; omega
theorem plA_nat {k : Nat} (hk : k < 1073741824) : (plA k).toNat = 292326211584 + 4 * k := by
  unfold plA; rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (292326211584 : W).toNat = 292326211584 from rfl]; omega
theorem ruA_nat {k : Nat} (hk : k < 1073741824) : (ruA k).toNat = 292074553344 + 16 * k := by
  unfold ruA; rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (292074553344 : W).toNat = 292074553344 from rfl]; omega

/-- Half word `i` set. -/
def setF (f : Nat → W) (i : Nat) (v : W) : Nat → W := fun j => if j = i then v else f j

/-- The half words of a row. -/
def RowK (C : Ctx) (m : W → W) (a : W) (f : Nat → W) : Prop := ∀ i, i < 16 → ld32 C m (a + nw (4 * i)) = some (f i)

theorem fld_nat {a : W} (h : a.toNat < 2 ^ 41) {i : Nat} (hi : i < 16) : (a + nw (4 * i)).toNat = a.toNat + 4 * i := by
  rw [BitVec.toNat_add, nw64 (by omega)]; omega

theorem RowK.congr {m m' : W → W} {a : W} {f : Nat → W} (h : RowK C m a f) (a8 : a.toNat % 8 = 0) (h2 : a.toNat < 2 ^ 41) (o : ∀ q : W, a.toNat ≤ q.toNat → q.toNat < a.toNat + 64 → m' q = m q) : RowK C m' a f := fun i hi => by
  have e := fld_nat h2 hi
  have b := align8_toNat (a + nw (4 * i))
  rw [← h i hi]
  exact ConPanqueque.Lift.Memo.ld32_congr (by omega) (o _ (by omega) (by omega))

theorem RowK.st (hA : DomAll C) {m : W → W} {a : W} {f : Nat → W} (h : RowK C m a f) (a8 : a.toNat % 8 = 0) (h1 : 2 ^ 30 ≤ a.toNat) (h2 : a.toNat + 64 ≤ 335007449088) {i : Nat} (hi : i < 16) (v : W) :
    ∃ m', st32 C m (a + nw (4 * i)) v = some m' ∧ RowK C m' a (setF f i (lo32 v)) ∧ ∀ q : W, ¬ (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + 64) → m' q = m q := by
  have e := fld_nat (a := a) (by omega) hi
  have b := align8_toNat (a + nw (4 * i))
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := m) (a := a + nw (4 * i)) v (by omega) (hA _ (by omega) (by omega) (by omega))
  refine ⟨m', e1, fun j hj => ?_, fun q hq => e4 q fun c => hq (by rw [c]; omega)⟩
  unfold setF
  by_cases c : j = i
  · subst c; rw [ite_eq_left rfl]; exact e2
  · rw [ite_eq_right c, ← h j hj]
    have ej := fld_nat (a := a) (by omega) hj
    exact e3 _ (by omega) (ne_of_toNat (by omega))

/-- A row of zeros. -/
theorem RowK.zero (hA : DomAll C) {m : W → W} {a : W} (a8 : a.toNat % 8 = 0) (h1 : 2 ^ 30 ≤ a.toNat) (h2 : a.toNat + 64 ≤ 335007449088) (h : ∀ k, k < 8 → m (a + nw (8 * k)) = 0) : RowK C m a (fun _ => 0) := fun i hi => by
  have e := fld_nat (a := a) (by omega) hi
  have b := align8_toNat (a + nw (4 * i))
  have k : align8 (a + nw (4 * i)) = a + nw (8 * (i / 2)) := BitVec.eq_of_toNat_eq (by
    rw [b, e, BitVec.toNat_add, nw64 (by omega)]; omega)
  rw [ld32_eq C m (by omega), ite_eq_left (hA _ (by omega) (by omega) (by omega)), k, h _ (by omega)]
  split <;> rfl

/-- The eight stores that clear a row. -/
def zro (m : W → W) (a : W) : W → W := upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 m a 0) (a + 8) 0) (a + 16) 0) (a + 24) 0) (a + 32) 0) (a + 40) 0) (a + 48) 0) (a + 56) 0

theorem zro_in (m : W → W) (a : W) : ∀ k, k < 8 → zro m a (a + nw (8 * k)) = 0 := by
  have e : ∀ (m : W → W) (b c : W), m c = 0 → upd1 m b 0 c = 0 := fun m b c h => by
    by_cases q : c = b
    · rw [q, upd1_self]
    · rw [upd1_ne _ _ q, h]
  intro k hk
  unfold zro
  match k, hk with
  | 0, _ => rw [show a + nw (8 * 0) = a from BitVec.add_zero a]; exact e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (upd1_self _ _ _)))))))
  | 1, _ => exact e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (upd1_self _ _ _))))))
  | 2, _ => exact e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (upd1_self _ _ _)))))
  | 3, _ => exact e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (upd1_self _ _ _))))
  | 4, _ => exact e _ _ _ (e _ _ _ (e _ _ _ (upd1_self _ _ _)))
  | 5, _ => exact e _ _ _ (e _ _ _ (upd1_self _ _ _))
  | 6, _ => exact e _ _ _ (upd1_self _ _ _)
  | 7, _ => exact upd1_self _ _ _

theorem zro_out (m : W → W) {a : W} (h : a.toNat < 2 ^ 41) {q : W} (hq : ¬ (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + 64)) : zro m a q = m q := by
  have n : ∀ (c : W) (k : Nat), c.toNat = k → k < 64 → q ≠ a + c := fun c k hc hk => ne_of_toNat (by rw [BitVec.toNat_add, hc]; omega)
  unfold zro
  rw [upd1_ne _ _ (n 56 56 rfl (by decide)), upd1_ne _ _ (n 48 48 rfl (by decide)), upd1_ne _ _ (n 40 40 rfl (by decide)), upd1_ne _ _ (n 32 32 rfl (by decide)), upd1_ne _ _ (n 24 24 rfl (by decide)),
    upd1_ne _ _ (n 16 16 rfl (by decide)), upd1_ne _ _ (n 8 8 rfl (by decide)), upd1_ne _ _ (ne_of_toNat (by omega))]

/-- The stores, in the text of the program. -/
theorem wp_zro {α : Type} (hA : DomAll C) {a : W} (a8 : a.toNat % 8 = 0) (h1 : 2 ^ 30 ≤ a.toNat) (h2 : a.toNat + 64 ≤ 335007449088) {k : PM σ α} {Q : α → St σ → Prop} {s : St σ} (h : wp k Q X { s with mem := zro s.mem a }) :
    wp (PM.upd (fun m => st64 C m a 0) (PM.upd (fun m => st64 C m (a + 8) 0) (PM.upd (fun m => st64 C m (a + 16) 0) (PM.upd (fun m => st64 C m (a + 24) 0) (PM.upd (fun m => st64 C m (a + 32) 0) (PM.upd (fun m => st64 C m (a + 40) 0)
      (PM.upd (fun m => st64 C m (a + 48) 0) (PM.upd (fun m => st64 C m (a + 56) 0) k)))))))) Q X s := by
  have d : ∀ (c : W) (k : Nat), c.toNat = k → k < 64 → k % 8 = 0 → C.dom (a + c) = true := fun c k hc hk k8 => by
    have e : (a + c).toNat = a.toNat + k := by rw [BitVec.toNat_add, hc]; omega
    exact hA _ (by omega) (by omega) (by omega)
  exact wp_st64 (hA _ a8 h1 (by omega)) (wp_st64 (d 8 8 rfl (by decide) rfl) (wp_st64 (d 16 16 rfl (by decide) rfl) (wp_st64 (d 24 24 rfl (by decide) rfl) (wp_st64 (d 32 32 rfl (by decide) rfl)
    (wp_st64 (d 40 40 rfl (by decide) rfl) (wp_st64 (d 48 48 rfl (by decide) rfl) (wp_st64 (d 56 56 rfl (by decide) rfl) h)))))))

/-! ### What a row says -/

/-- The id `w` of the name with the index `u`. -/
structure NidR (C : Ctx) (m0 : W → W) (u : Nat) (w : W) : Prop where
  lt : u < (m0 68719483144).toNat
  rd : ld32 C m0 (114890375168 + nw u <<< (2 : Nat)) = some w
  nz : w ≠ 0

/-- A list of names in the pool, at the place `o`. -/
structure LsR (C : Ctx) (m0 m : W → W) (pl o : Nat) (us : List Nat) : Prop where
  fit : o + us.length ≤ pl
  len : us.length < 16777216
  ex : ∃ ws, TabL C m0 114890375168 us ws ∧ ArgsAt C m (plA o) ws
  lt : ∀ u ∈ us, u < (m0 68719483144).toNat

/-- A key `cidx`, as kept. -/
def CixW : Option Nat → W → Prop
  | none, w => w = 0
  | some k, w => k < 1073741824 ∧ w = nw (k + 1)

/-- A key `induct`, as kept. -/
def IduW (C : Ctx) (m0 : W → W) : Option Nat → W → Prop
  | none, w => w = 0
  | some u, w => ∃ x, NidR C m0 u x ∧ x ≠ 0 ∧ x.toNat < 134217728 ∧ w = x + 1

/-- A truth value, as kept. -/
def bW (b : Bool) : W := if b then 1 else 0

/-- A flag, as kept: its value and that it is there. -/
def flS (f : W) (bit : Nat) : Option Bool → W
  | none => f
  | some b => f ||| bW b <<< bit ||| (1 : W) <<< (bit + 8)

/-- The flags of a type. -/
def flW (t : IndTypeRec) : W := flS (flS (flS (flS (flS 0 3 t.hasEta) 4 t.hasLargeElim) 2 t.hasProjections) 0 t.isImpredicative) 1 t.isK

section
variable (C : Ctx) (m0 : W → W) (Ex : Nat → W → Prop)

/-- The half words of a constructor's row. -/
structure CtF (c : IndCtorRec) (o : Nat) (f : Nat → W) : Prop where
  nm : NidR C m0 c.cv.name (f 0)
  n0 : f 0 ≠ 0
  ty : Ex c.cv.type (f 1)
  nf : f 2 = nw c.numFields
  nfl : c.numFields < 1073741824
  np : f 3 = nw c.numParams
  npl : c.numParams < 1073741824
  lo : f 4 = nw o
  ln : f 5 = nw c.cv.levelParams.length
  cx : CixW c.cidx (f 6)
  iu : IduW C m0 c.induct (f 7)
  z8 : f 8 = 0
  z9 : f 9 = 0
  us : f 10 = bW c.isUnsafe

/-- The half words of a recursor's row. -/
structure RcF (c : IndRecRec) (o a r0 : Nat) (f : Nat → W) : Prop where
  nm : NidR C m0 c.cv.name (f 0)
  n0 : f 0 ≠ 0
  ty : Ex c.cv.type (f 1)
  np : f 2 = nw c.numParams
  npl : c.numParams < 1073741824
  mo : f 3 = nw c.numMotives
  mol : c.numMotives < 1073741824
  mi : f 4 = nw c.numMinors
  mil : c.numMinors < 1073741824
  ix : f 5 = nw c.numIndices
  ixl : c.numIndices < 1073741824
  lo : f 6 = nw o
  ln : f 7 = nw c.cv.levelParams.length
  ru : f 8 = nw r0
  rn : f 9 = nw c.rules.length
  al : f 10 = nw a
  an : f 11 = nw c.all.length
  k : f 12 = bW c.k

/-- The half words of a type's row. -/
structure TyF (t : IndTypeRec) (o c a : Nat) (f : Nat → W) : Prop where
  nm : NidR C m0 t.cv.name (f 0)
  n0 : f 0 ≠ 0
  ty : Ex t.cv.type (f 1)
  ty' : f 2 = f 1
  lo : f 4 = nw o
  ln : f 5 = nw t.cv.levelParams.length
  co : f 6 = nw c
  cn : f 7 = nw t.ctors.length
  al : f 8 = nw a
  an : f 9 = nw t.all.length
  fl : f 10 = flW t
  us : f 11 = bW t.isUnsafe
  np : f 12 = nw t.numParams
  npl : t.numParams < 1073741824
  nn : f 13 = nw t.numNested
  nnl : t.numNested < 1073741824

/-- A constructor's row. -/
def CtRow (m : W → W) (pl i : Nat) (c : IndCtorRec) : Prop := ∃ f o, RowK C m (rwA 292061970432 i) f ∧ CtF C m0 Ex c o f ∧ LsR C m0 m pl o c.cv.levelParams

/-- A rule's row. -/
structure RuRow (m : W → W) (i : Nat) (r : RuleRec) : Prop where
  nm : ∃ w, ld32 C m (ruA i) = some w ∧ NidR C m0 r.ctor w ∧ w ≠ 0
  nf : ld32 C m (ruA i + 4) = some (nw r.nfields)
  nfl : r.nfields < 1073741824
  rh : ∃ e, ld32 C m (ruA i + 8) = some e ∧ Ex r.rhs e

/-- A recursor's row. -/
def RcRow (m : W → W) (nrl pl i : Nat) (c : IndRecRec) : Prop := ∃ f o a r0, RowK C m (rwA 292059873280 i) f ∧ RcF C m0 Ex c o a r0 f ∧ LsR C m0 m pl o c.cv.levelParams ∧ LsR C m0 m pl a c.all ∧ r0 + c.rules.length ≤ nrl ∧ ∀ x (h : x < c.rules.length), RuRow C m0 Ex m (r0 + x) c.rules[x]

/-- A type's row. -/
def TyRow (m : W → W) (pl i : Nat) (t : IndTypeRec) : Prop := ∃ f o c a, RowK C m (rwA 292058824704 i) f ∧ TyF C m0 Ex t o c a f ∧ LsR C m0 m pl o t.cv.levelParams ∧ LsR C m0 m pl c t.ctors ∧ LsR C m0 m pl a t.all
end

/-- The words of the arrays that are in use. -/
def IbR (nt nc nr nrl pl : Nat) (q : W) : Prop := (292058824704 ≤ q.toNat ∧ q.toNat < 292058824704 + 64 * nt) ∨ (292061970432 ≤ q.toNat ∧ q.toNat < 292061970432 + 64 * nc) ∨ (292059873280 ≤ q.toNat ∧ q.toNat < 292059873280 + 64 * nr) ∨
  (292074553344 ≤ q.toNat ∧ q.toNat < 292074553344 + 16 * nrl) ∨ (292326211584 ≤ q.toNat ∧ q.toNat < 292326211584 + 4 * pl)

theorem LsR.keep {m0 m m' : W → W} {pl pl' o : Nat} {us : List Nat} (h : LsR C m0 m pl o us) (hp : pl ≤ pl') (hl : pl ≤ 134217728) (o' : ∀ q : W, 292326211584 ≤ q.toNat → q.toNat < 292326211584 + 4 * pl → m' q = m q) : LsR C m0 m' pl' o us := by
  obtain ⟨ws, t, a⟩ := h.ex
  have f := h.fit
  have tl := t.len
  have e := plA_nat (k := o) (by omega)
  exact ⟨by omega, h.len, ⟨ws, t, argsAt_congr a fun b b4 b1 b2 => by
    have := align8_toNat b
    exact ConPanqueque.Lift.Memo.ld32_congr b4 (o' _ (by omega) (by omega))⟩, h.lt⟩

section
variable {m0 m m' : W → W} {Ex : Nat → W → Prop} {nt nc nr nrl nrl' pl pl' i : Nat}

theorem CtRow.keep {c : IndCtorRec} (h : CtRow C m0 Ex m pl i c) (hi : i < nc) (hc : nc ≤ 65536) (hp : pl ≤ pl') (hl : pl ≤ 134217728) (o : ∀ q, IbR nt nc nr nrl pl q → m' q = m q) : CtRow C m0 Ex m' pl' i c := by
  obtain ⟨f, x, h1, h2, h3⟩ := h
  have k : (292061970432 : W).toNat = 292061970432 := rfl
  have e := rwA_nat (T := 292061970432) (k := i) (by omega) (by decide)
  exact ⟨f, x, h1.congr (by omega) (by omega) fun q q1 q2 => o q (.inr (.inl ⟨by omega, by omega⟩)), h2, h3.keep hp hl fun q q1 q2 => o q (.inr (.inr (.inr (.inr ⟨q1, q2⟩))))⟩

theorem RuRow.keep {r : RuleRec} (h : RuRow C m0 Ex m i r) (hi : i < nrl) (hc : nrl ≤ 1048576) (o : ∀ q, IbR nt nc nr nrl pl q → m' q = m q) : RuRow C m0 Ex m' i r := by
  have e := ruA_nat (k := i) (by omega)
  have e4 : (ruA i + 4).toNat = 292074553344 + 16 * i + 4 := by rw [BitVec.toNat_add, e, show (4 : W).toNat = 4 from rfl]; omega
  have e8 : (ruA i + 8).toNat = 292074553344 + 16 * i + 8 := by rw [BitVec.toNat_add, e, show (8 : W).toNat = 8 from rfl]; omega
  have w : ∀ a : W, 292074553344 + 16 * i ≤ a.toNat → a.toNat < 292074553344 + 16 * i + 16 → a.toNat % 4 = 0 → ld32 C m' a = ld32 C m a := fun a a1 a2 a4 => by
    have := align8_toNat a
    exact ConPanqueque.Lift.Memo.ld32_congr a4 (o _ (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))))
  obtain ⟨x, x1, x2⟩ := h.nm
  obtain ⟨y, y1, y2⟩ := h.rh
  exact ⟨⟨x, (w _ (by omega) (by omega) (by omega)).trans x1, x2⟩, (w _ (by omega) (by omega) (by omega)).trans h.nf, h.nfl, y, (w _ (by omega) (by omega) (by omega)).trans y1, y2⟩

theorem RcRow.keep {c : IndRecRec} (h : RcRow C m0 Ex m nrl pl i c) (hi : i < nr) (hc : nr ≤ 16384) (hr : nrl ≤ nrl') (hrl : nrl ≤ 1048576) (hp : pl ≤ pl') (hl : pl ≤ 134217728) (o : ∀ q, IbR nt nc nr nrl pl q → m' q = m q) : RcRow C m0 Ex m' nrl' pl' i c := by
  obtain ⟨f, x, a, r0, h1, h2, h3, h4, h5, h6⟩ := h
  have k : (292059873280 : W).toNat = 292059873280 := rfl
  have e := rwA_nat (T := 292059873280) (k := i) (by omega) (by decide)
  exact ⟨f, x, a, r0, h1.congr (by omega) (by omega) fun q q1 q2 => o q (.inr (.inr (.inl ⟨by omega, by omega⟩))), h2, h3.keep hp hl fun q q1 q2 => o q (.inr (.inr (.inr (.inr ⟨q1, q2⟩)))),
    h4.keep hp hl fun q q1 q2 => o q (.inr (.inr (.inr (.inr ⟨q1, q2⟩)))), by omega, fun y hy => (h6 y hy).keep (by omega) hrl o⟩

theorem TyRow.keep {t : IndTypeRec} (h : TyRow C m0 Ex m pl i t) (hi : i < nt) (hc : nt ≤ 16384) (hp : pl ≤ pl') (hl : pl ≤ 134217728) (o : ∀ q, IbR nt nc nr nrl pl q → m' q = m q) : TyRow C m0 Ex m' pl' i t := by
  obtain ⟨f, x, c, a, h1, h2, h3, h4, h5⟩ := h
  have k : (292058824704 : W).toNat = 292058824704 := rfl
  have e := rwA_nat (T := 292058824704) (k := i) (by omega) (by decide)
  have o5 : ∀ q : W, 292326211584 ≤ q.toNat → q.toNat < 292326211584 + 4 * pl → m' q = m q := fun q q1 q2 => o q (.inr (.inr (.inr (.inr ⟨q1, q2⟩))))
  exact ⟨f, x, c, a, h1.congr (by omega) (by omega) fun q q1 q2 => o q (.inl ⟨by omega, by omega⟩), h2, h3.keep hp hl o5, h4.keep hp hl o5, h5.keep hp hl o5⟩
end

/-! ### The state of the arrays -/

/-- **What the reader of a block is given**: the text, the names' table, and how expressions are looked up (`Ex`), with what is kept about them (`J`) and the words that this writes (`Pw`). -/
structure IbK (C : Ctx) (X : MlS → W → St σ → Prop) (F : W → Prop) (p : W) (n z : Nat) (s : St σ) (Ex : Nat → W → Prop) (J : List Nat → St σ → Prop) (Pw : W → Prop) : Prop where
  rc : RcC C X F p n z s
  hS : ∀ q, RcS q → F q
  hI : ∀ q, IdW q → F q
  nn : (s.mem 68719483144).toNat ≤ 268435456
  nmo : ∀ q, F q → q.toNat ≠ 68719483144 ∧ ¬ (114890375168 ≤ q.toNat ∧ q.toNat < 115964116992)
  nmb : ∀ u w, NidR C s.mem u w → w.toNat < 134217728
  pw : ∀ q, Pw q → F q ∧ ¬ RcS q ∧ ¬ IdW q
  move : ∀ es s1 s2, J es s1 → s2.ffi = s1.ffi → (∀ q, ¬ (RcS q ∨ IdW q) → s2.mem q = s1.mem q) → J es s2
  step : ∀ es (s1 : St σ) a (Q : W → St σ → Prop), J es s1 → FF F s s1 → a < 100000000000000 →
    (∀ w s2, Ex a w → w.toNat < 2 ^ 32 → J (es ++ [a]) s2 → s2.ffi = s1.ffi → (∀ q, ¬ Pw q → s2.mem q = s1.mem q) → Q w s2) → wp (Nm.l_fe_expr_of C (nw a)) Q X s1

/-- What has been read: the records, the expressions in the order of the lookups, the number of rules (and the one in the cell), the pool's words in use, and the pool's fill. -/
structure RdB where
  cts : List IndCtorRec := []
  rcs : List IndRecRec := []
  tys : List IndTypeRec := []
  es : List Nat := []
  nrl : Nat := 0
  rc : Nat := 0
  pl : Nat := 2
  pc : Nat := 2

section
variable {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop}

/-- **The arrays hold what has been read.** -/
structure IbI (C : Ctx) (F : W → Prop) (s : St σ) (Ex : Nat → W → Prop) (J : List Nat → St σ → Prop) (D : RdB) (s' : St σ) : Prop where
  ff : FF F s s'
  j : J D.es s'
  nt : s'.mem 292057776128 = nw D.tys.length
  nc : s'.mem 292057776136 = nw D.cts.length
  nr : s'.mem 292057776144 = nw D.rcs.length
  rl : s'.mem 292057776152 = nw D.rc
  pc : s'.mem 292057776160 = nw D.pc
  ntl : D.tys.length ≤ 16384
  ncl : D.cts.length ≤ 65536
  nrl : D.rcs.length ≤ 16384
  rll : D.nrl ≤ 1048576
  rcl : D.rc ≤ D.nrl
  pll : D.pl ≤ D.pc
  pcl : D.pc ≤ 134217728
  pe : D.pc % 2 = 0
  ct : ∀ i (h : i < D.cts.length), CtRow C s.mem Ex s'.mem D.pl i D.cts[i]
  rc : ∀ i (h : i < D.rcs.length), RcRow C s.mem Ex s'.mem D.nrl D.pl i D.rcs[i]
  ty : ∀ i (h : i < D.tys.length), TyRow C s.mem Ex s'.mem D.pl i D.tys[i]

variable {D : RdB} {s' s2 : St σ}

/-- Writes elsewhere. -/
theorem IbI.keep (h : IbI C F s Ex J D s') {es : List Nat} {nrl pl pc : Nat} (ff : FF F s s2) (j : J es s2) (cl : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776160 → s2.mem q = s'.mem q) (hc : s2.mem 292057776160 = nw pc)
    (h1 : D.pl ≤ pl) (h2 : pl ≤ pc) (h3 : pc ≤ 134217728) (h4 : pc % 2 = 0) (o : ∀ q, IbR D.tys.length D.cts.length D.rcs.length D.nrl D.pl q → s2.mem q = s'.mem q) (r1 : D.nrl ≤ nrl) (r2 : nrl ≤ 1048576) :
    IbI C F s Ex J { D with es := es, nrl := nrl, pl := pl, pc := pc } s2 := by
  have hl : D.pl ≤ 134217728 := by omega
  exact { ff, j, nt := (cl _ (by decide) (by decide)).trans h.nt, nc := (cl _ (by decide) (by decide)).trans h.nc, nr := (cl _ (by decide) (by decide)).trans h.nr, rl := (cl _ (by decide) (by decide)).trans h.rl, pc := hc
          ntl := h.ntl, ncl := h.ncl, nrl := h.nrl, rll := r2, rcl := Nat.le_trans h.rcl r1, pll := h2, pcl := h3, pe := h4
          ct := fun i hi => (h.ct i hi).keep hi h.ncl h1 hl o, rc := fun i hi => (h.rc i hi).keep hi h.nrl r1 h.rll h1 hl o, ty := fun i hi => (h.ty i hi).keep hi h.ntl h1 hl o }

/-- The row that is written is a new one. -/
inductive Fr (D : RdB) : W → Nat → Prop
  | ct : D.cts.length < 65536 → Fr D 292061970432 D.cts.length
  | rc : D.rcs.length < 16384 → Fr D 292059873280 D.rcs.length
  | ty : D.tys.length < 16384 → Fr D 292058824704 D.tys.length

/-- What else has been written for the row: lists in the pool, the rules from `r0` on, and half words of the next rule. -/
structure Ext where
  ls : List (Nat × List Nat) := []
  r0 : Nat := 0
  ru : List RuleRec := []
  pr : List (Nat × W) := []

/-- **A row is being written**: its half words are `f`, and `E` belongs to it. -/
structure Mid (C : Ctx) (F : W → Prop) (s : St σ) (Ex : Nat → W → Prop) (J : List Nat → St σ → Prop) (D : RdB) (T : W) (k : Nat) (f : Nat → W) (E : Ext) (s' : St σ) : Prop where
  ib : IbI C F s Ex J D s'
  row : RowK C s'.mem (rwA T k) f
  fr : Fr D T k
  ls : ∀ x ∈ E.ls, LsR C s.mem s'.mem D.pl x.1 x.2
  rl : E.r0 + E.ru.length ≤ D.nrl
  ru : ∀ x (h : x < E.ru.length), RuRow C s.mem Ex s'.mem (E.r0 + x) E.ru[x]
  pr : ∀ x ∈ E.pr, x.1 < 4 ∧ ld32 C s'.mem (ruA D.nrl + nw (4 * x.1)) = some x.2

variable {T : W} {k : Nat} {f : Nat → W} {E : Ext}

/-- Where the new row is. -/
theorem Fr.num (h : Fr D T k) : (rwA T k).toNat % 8 = 0 ∧ 292058824704 ≤ (rwA T k).toNat ∧ (rwA T k).toNat + 64 ≤ 292066164736 ∧
    ∀ q : W, (rwA T k).toNat ≤ q.toNat → q.toNat < (rwA T k).toNat + 64 → ¬ ∃ nrl pl, D.tys.length ≤ 16384 ∧ D.cts.length ≤ 65536 ∧ D.rcs.length ≤ 16384 ∧ IbR D.tys.length D.cts.length D.rcs.length nrl pl q := by
  cases h with
  | ct h =>
    have k : (292061970432 : W).toNat = 292061970432 := rfl
    have e := rwA_nat (T := 292061970432) (k := D.cts.length) (by omega) (by decide)
    refine ⟨by omega, by omega, by omega, fun q q1 q2 ⟨a, b, c1, c2, c3, c⟩ => ?_⟩
    unfold IbR at c; omega
  | rc h =>
    have k : (292059873280 : W).toNat = 292059873280 := rfl
    have e := rwA_nat (T := 292059873280) (k := D.rcs.length) (by omega) (by decide)
    refine ⟨by omega, by omega, by omega, fun q q1 q2 ⟨a, b, c1, c2, c3, c⟩ => ?_⟩
    unfold IbR at c; omega
  | ty h =>
    have k : (292058824704 : W).toNat = 292058824704 := rfl
    have e := rwA_nat (T := 292058824704) (k := D.tys.length) (by omega) (by decide)
    refine ⟨by omega, by omega, by omega, fun q q1 q2 ⟨a, b, c1, c2, c3, c⟩ => ?_⟩
    unfold IbR at c; omega

theorem IbI.num' (h : IbI C F s Ex J D s') {q : W} (hq : IbR D.tys.length D.cts.length D.rcs.length D.nrl D.pl q) : 292058824704 ≤ q.toNat ∧ q.toNat < 292863082496 := by
  have := h.ntl; have := h.ncl; have := h.nrl; have := h.rll; have := h.pll; have := h.pcl
  unfold IbR at hq; omega

theorem Fr.es (h : Fr D T k) (es : List Nat) (nrl rc pl pc : Nat) : Fr { D with es := es, nrl := nrl, rc := rc, pl := pl, pc := pc } T k := by
  cases h with
  | ct h => exact .ct h
  | rc h => exact .rc h
  | ty h => exact .ty h

theorem pr_nat {k i : Nat} (hk : k ≤ 1048576) (hi : i < 4) : (ruA k + nw (4 * i)).toNat = 292074553344 + 16 * k + 4 * i := by
  rw [BitVec.toNat_add, ruA_nat (by omega), nw64 (by omega)]; omega

/-- Writes outside the arrays in use, and outside this row. -/
theorem Mid.keepG (h : Mid C F s Ex J D T k f E s') {es : List Nat} {pl pc : Nat} (ff : FF F s s2) (j : J es s2) (cl : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776160 → s2.mem q = s'.mem q) (hc : s2.mem 292057776160 = nw pc)
    (h1 : D.pl ≤ pl) (h2 : pl ≤ pc) (h3 : pc ≤ 134217728) (h4 : pc % 2 = 0) (o : ∀ q : W, 292058824704 ≤ q.toNat → q.toNat < 292326211584 + 4 * D.pl → s2.mem q = s'.mem q) : Mid C F s Ex J { D with es := es, pl := pl, pc := pc } T k f E s2 := by
  obtain ⟨a1, a2, a3, a4⟩ := h.fr.num
  have hr := h.ib.rll
  have hl := h.rl
  have hpl : D.pl ≤ 134217728 := by omega
  have o' : ∀ q, IbR D.tys.length D.cts.length D.rcs.length D.nrl D.pl q → s2.mem q = s'.mem q := fun q hq => by
    have h1 := h.ib.ntl; have h2 := h.ib.ncl; have h3 := h.ib.nrl
    unfold IbR at hq; exact o q (by omega) (by omega)
  refine ⟨h.ib.keep ff j cl hc h1 h2 h3 h4 o' (Nat.le_refl _) hr, h.row.congr a1 (by omega) fun q q1 q2 => o q (by omega) (by omega), h.fr.es ..,
    fun x hx => (h.ls x hx).keep h1 hpl fun q q1 q2 => o q (by omega) q2, hl, fun x (hx : x < E.ru.length) => (h.ru x hx).keep (nrl := D.nrl) (by omega) hr o', fun x hx => ?_⟩
  obtain ⟨b1, b2⟩ := h.pr x hx
  have e := pr_nat hr b1
  have b := align8_toNat (ruA D.nrl + nw (4 * x.1))
  show _ ∧ ld32 C s2.mem (ruA D.nrl + nw (4 * x.1)) = some x.2
  exact ⟨b1, (ConPanqueque.Lift.Memo.ld32_congr (by omega) (o _ (by omega) (by omega))).trans b2⟩

/-- Writes outside the arrays (a number that is read, an expression that is noted). -/
theorem Mid.keep (h : Mid C F s Ex J D T k f E s') {es : List Nat} (ff : FF F s s2) (j : J es s2) (o : ∀ q, IdW q → s2.mem q = s'.mem q) : Mid C F s Ex J { D with es := es } T k f E s2 := by
  have := h.ib.pll; have := h.ib.pcl
  exact h.keepG ff j (fun q q1 q2 => o q (by unfold IdW; omega)) ((o _ (by unfold IdW; decide)).trans h.ib.pc) (Nat.le_refl _) h.ib.pll h.ib.pcl h.ib.pe fun q q1 q2 => o q (by unfold IdW; omega)

/-- The same memory. -/
theorem Mid.same (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') (hm : s2.mem = s'.mem) (hf : s2.ffi = s'.ffi) : Mid C F s Ex J D T k f E s2 :=
  h.keep ⟨hf.trans h.ib.ff.ffi, fun q hq => by rw [hm]; exact h.ib.ff.same q hq⟩ (K.move _ _ _ h.ib.j hf fun q _ => by rw [hm]) fun q _ => by rw [hm]

/-- After a write at `FE_Q`. -/
theorem Mid.q (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') (ff : FF F s s2) (hf : s2.ffi = s'.ffi) (o : ∀ q, q ≠ 68719483392 → s2.mem q = s'.mem q) : Mid C F s Ex J D T k f E s2 :=
  h.keep ff (K.move _ _ _ h.ib.j hf fun q hq => o q fun c => hq (.inl (.inl c))) fun q hq => o q fun c => by rw [c] at hq; revert hq; unfold IdW; decide

/-- **A field of the row.** -/
theorem Mid.st (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') {i : Nat} (hi : i < 16) (v w b : W) (hb : b = rwA T k + nw (4 * i)) (hv : lo32 v = w) :
    ∃ m', st32 C s'.mem b v = some m' ∧ m' 68719483392 = s'.mem 68719483392 ∧ m' 132070244352 = s'.mem 132070244352 ∧ ∀ s2 : St σ, s2.mem = m' → s2.ffi = s'.ffi → Mid C F s Ex J D T k (setF f i w) E s2 := by
  subst hb hv
  obtain ⟨a1, a2, a3, a4⟩ := h.fr.num
  obtain ⟨m', e1, e2, e3⟩ := h.row.st K.rc.A a1 (by omega) (by omega) hi v
  have e1' : (68719483392 : W).toNat = 68719483392 := rfl
  have e2' : (132070244352 : W).toNat = 132070244352 := rfl
  refine ⟨m', e1, e3 _ (by omega), e3 _ (by omega), fun s2 hm hf => ?_⟩
  have e3 : ∀ q : W, ¬ ((rwA T k).toNat ≤ q.toNat ∧ q.toNat < (rwA T k).toNat + 64) → s2.mem q = s'.mem q := fun q hq => by rw [hm]; exact e3 q hq
  have ff : FF F s s2 := ⟨hf.trans h.ib.ff.ffi, fun q hq => (e3 q fun c => hq (K.hI q (by unfold IdW; omega))).trans (h.ib.ff.same q hq)⟩
  have j := K.move _ _ s2 h.ib.j hf fun q hq => e3 q fun c => hq (.inr (by unfold IdW; omega))
  have k1 : (292057776160 : W).toNat = 292057776160 := rfl
  have hr := h.ib.rll
  have hl := h.rl
  have o' : ∀ q, IbR D.tys.length D.cts.length D.rcs.length D.nrl D.pl q → s2.mem q = s'.mem q := fun q hq => e3 q fun c => a4 q c.1 c.2 ⟨_, _, h.ib.ntl, h.ib.ncl, h.ib.nrl, hq⟩
  refine ⟨h.ib.keep ff j (fun q q1 q2 => e3 q (by omega)) ((e3 _ (by omega)).trans h.ib.pc) (Nat.le_refl _) h.ib.pll h.ib.pcl h.ib.pe o' (Nat.le_refl _) hr,
    by rw [hm]; exact e2, h.fr, fun x hx => (h.ls x hx).keep (Nat.le_refl _) (Nat.le_trans h.ib.pll h.ib.pcl) fun q q1 q2 => e3 q (by omega), hl, fun x (hx : x < E.ru.length) => (h.ru x hx).keep (nrl := D.nrl) (by omega) hr o', fun x hx => ?_⟩
  obtain ⟨b1, b2⟩ := h.pr x hx
  have e := pr_nat hr b1
  have b := align8_toNat (ruA D.nrl + nw (4 * x.1))
  show _ ∧ ld32 C s2.mem (ruA D.nrl + nw (4 * x.1)) = some x.2
  exact ⟨b1, (ConPanqueque.Lift.Memo.ld32_congr (by omega) (e3 _ (by omega))).trans b2⟩

/-- **A field of the next rule.** -/
theorem Mid.stR (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') {i : Nat} (hi : i < 4) (hn : D.nrl < 1048576) (hf : ∀ x ∈ E.pr, x.1 ≠ i) (v w b : W) (hb : b = ruA D.nrl + nw (4 * i)) (hv : lo32 v = w) :
    ∃ m', st32 C s'.mem b v = some m' ∧ m' 68719483392 = s'.mem 68719483392 ∧ ∀ s2 : St σ, s2.mem = m' → s2.ffi = s'.ffi → Mid C F s Ex J D T k f { E with pr := (i, w) :: E.pr } s2 := by
  subst hb hv
  have ei := pr_nat (k := D.nrl) (by omega) hi
  have ai := align8_toNat (ruA D.nrl + nw (4 * i))
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s'.mem) (a := ruA D.nrl + nw (4 * i)) v (by omega) (K.rc.A _ (by omega) (by omega) (by omega))
  have k0 : (68719483392 : W).toNat = 68719483392 := rfl
  refine ⟨m', e1, e4 _ (ne_of_toNat (by omega)), fun s2 hm hf' => ?_⟩
  have e5 : ∀ q : W, ¬ (292074553344 + 16 * D.nrl ≤ q.toNat ∧ q.toNat < 292074553344 + 16 * D.nrl + 16) → s2.mem q = s'.mem q := fun q hq => by rw [hm]; exact e4 q (ne_of_toNat (by omega))
  have ff : FF F s s2 := ⟨hf'.trans h.ib.ff.ffi, fun q hq => (e5 q fun c => hq (K.hI q (by unfold IdW; omega))).trans (h.ib.ff.same q hq)⟩
  have j := K.move _ _ s2 h.ib.j hf' fun q hq => e5 q fun c => hq (.inr (by unfold IdW; omega))
  have k1 : (292057776160 : W).toNat = 292057776160 := rfl
  have hr := h.ib.rll
  have hl := h.rl
  obtain ⟨a1, a2, a3, a4⟩ := h.fr.num
  have o' : ∀ q, IbR D.tys.length D.cts.length D.rcs.length D.nrl D.pl q → s2.mem q = s'.mem q := fun q hq => e5 q fun c => by
    have h1 := h.ib.ntl; have h2 := h.ib.ncl; have h3 := h.ib.nrl
    unfold IbR at hq; omega
  refine ⟨h.ib.keep ff j (fun q q1 q2 => e5 q (by omega)) ((e5 _ (by omega)).trans h.ib.pc) (Nat.le_refl _) h.ib.pll h.ib.pcl h.ib.pe o' (Nat.le_refl _) hr,
    h.row.congr a1 (by omega) fun q q1 q2 => e5 q (by omega), h.fr, fun x hx => (h.ls x hx).keep (Nat.le_refl _) (Nat.le_trans h.ib.pll h.ib.pcl) fun q q1 q2 => e5 q (by omega), hl, fun x (hx : x < E.ru.length) => (h.ru x hx).keep (nrl := D.nrl) (by omega) hr o', fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hi, by rw [hm]; exact e2⟩
  · obtain ⟨b1, b2⟩ := h.pr x hx
    have e := pr_nat (k := D.nrl) (by omega) b1
    have := hf x hx
    exact ⟨b1, by rw [hm, e3 _ (by omega) (ne_of_toNat (by omega))]; exact b2⟩

/-- **A rule is complete.** -/
theorem Mid.rule (h : Mid C F s Ex J D T k f E s') {r : RuleRec} (hn : D.nrl < 1048576) (he : E.r0 + E.ru.length = D.nrl) (hr : RuRow C s.mem Ex s'.mem D.nrl r) : Mid C F s Ex J { D with nrl := D.nrl + 1 } T k f { E with ru := E.ru ++ [r], pr := [] } s' := by
  refine ⟨h.ib.keep h.ib.ff h.ib.j (fun _ _ _ => rfl) h.ib.pc (Nat.le_refl _) h.ib.pll h.ib.pcl h.ib.pe (fun _ _ => rfl) (Nat.le_succ _) hn, h.row, h.fr.es .., h.ls, by simp only [List.length_append, List.length_singleton]; omega, fun x hx => ?_, fun _ hx => absurd hx List.not_mem_nil⟩
  simp only [List.length_append, List.length_singleton] at hx
  by_cases c : x < E.ru.length
  · simp only [List.getElem_append_left c]; exact h.ru x c
  · obtain rfl : x = E.ru.length := by omega
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    rw [he]; exact hr

/-- A new row, cleared. -/
theorem IbI.new (K : IbK C X F p n z s Ex J Pw) (h : IbI C F s Ex J D s') (fr : Fr D T k) (hm : s2.mem = zro s'.mem (rwA T k)) (hf : s2.ffi = s'.ffi) : Mid C F s Ex J D T k (fun _ => 0) {} s2 := by
  obtain ⟨a1, a2, a3, a4⟩ := fr.num
  have e3 : ∀ q : W, ¬ ((rwA T k).toNat ≤ q.toNat ∧ q.toNat < (rwA T k).toNat + 64) → s2.mem q = s'.mem q := fun q hq => by rw [hm]; exact zro_out _ (by omega) hq
  have ff : FF F s s2 := ⟨hf.trans h.ff.ffi, fun q hq => (e3 q fun c => hq (K.hI q (by unfold IdW; omega))).trans (h.ff.same q hq)⟩
  have j := K.move _ _ s2 h.j hf fun q hq => e3 q fun c => hq (.inr (by unfold IdW; omega))
  have k1 : (292057776160 : W).toNat = 292057776160 := rfl
  exact ⟨h.keep ff j (fun q q1 q2 => e3 q (by omega)) ((e3 _ (by omega)).trans h.pc) (Nat.le_refl _) h.pll h.pcl h.pe (fun q hq => e3 q fun c => a4 q c.1 c.2 ⟨_, _, h.ntl, h.ncl, h.nrl, hq⟩) (Nat.le_refl _) h.rll,
    .zero K.rc.A a1 (by omega) (by omega) (by rw [hm]; exact zro_in _ _), fr, fun _ hx => absurd hx List.not_mem_nil, Nat.zero_le _, fun _ hx => absurd hx (Nat.not_lt_zero _), fun _ hx => absurd hx List.not_mem_nil⟩

/-- An expression's index. -/
theorem Mid.exp (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') {a : Nat} (ha : a < 100000000000000) {Q : W → St σ → Prop}
    (hK : ∀ w s2, Ex a w → w.toNat < 2 ^ 32 → Mid C F s Ex J { D with es := D.es ++ [a] } T k f E s2 → s2.mem 68719483392 = s'.mem 68719483392 → Q w s2) : wp (Nm.l_fe_expr_of C (nw a)) Q X s' :=
  K.step _ _ _ _ h.ib.j h.ib.ff ha fun w s2 e1 e2 e3 e4 e5 => hK w s2 e1 e2 (h.keep ⟨e4.trans h.ib.ff.ffi, fun q hq => (e5 q fun c => hq (K.pw q c).1).trans (h.ib.ff.same q hq)⟩ e3 fun q hq => e5 q fun c => (K.pw q c).2.2 hq)
    (e5 _ fun c => (K.pw _ c).2.1 (.inl rfl))

theorem get_snoc {α : Type} {P : Nat → α → Prop} {l : List α} {a : α} (h : ∀ i (hi : i < l.length), P i l[i]) (h' : P l.length a) : ∀ i (hi : i < (l ++ [a]).length), P i (l ++ [a])[i] := fun i hi => by
  simp only [List.length_append, List.length_singleton] at hi
  by_cases c : i < l.length
  · simp only [List.getElem_append_left c]; exact h i c
  · obtain rfl : i = l.length := by omega
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]; exact h'

/-- A counter's cell. -/
theorem Mid.cell (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') {a v : W} (ha : 292057776128 ≤ a.toNat ∧ a.toNat < 292057776160) (hm : s2.mem = upd1 s'.mem a v) (hf : s2.ffi = s'.ffi) :
    FF F s s2 ∧ J D.es s2 ∧ ∀ q, q ≠ a → s2.mem q = s'.mem q := by
  have o : ∀ q, q ≠ a → s2.mem q = s'.mem q := fun q hq => by rw [hm, upd1_ne _ _ hq]
  exact ⟨⟨hf.trans h.ib.ff.ffi, fun q hq => (o q fun c => hq (K.hI q (by rw [c]; unfold IdW; omega))).trans (h.ib.ff.same q hq)⟩, K.move _ _ _ h.ib.j hf fun q hq => o q fun c => hq (.inr (by rw [c]; unfold IdW; omega)), o⟩

theorem IbR.ne {a b c d e : Nat} {q x : W} (h : IbR a b c d e q) (hx : x.toNat < 292058824704) : q ≠ x := ne_of_toNat (by unfold IbR at h; omega)

/-- **One more constructor.** -/
theorem Mid.addC (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D 292061970432 D.cts.length f E s') (hn : D.cts.length < 65536) {c : IndCtorRec} {o : Nat} (hc : CtF C s.mem Ex c o f) (hl : (o, c.cv.levelParams) ∈ E.ls)
    (hm : s2.mem = upd1 s'.mem 292057776136 (nw D.cts.length + 1)) (hf : s2.ffi = s'.ffi) : IbI C F s Ex J { D with cts := D.cts ++ [c] } s2 := by
  obtain ⟨ff, j, o'⟩ := h.cell K (a := 292057776136) ⟨by decide, by decide⟩ hm hf
  have ho : ∀ q, IbR D.tys.length D.cts.length D.rcs.length D.nrl D.pl q → s2.mem q = s'.mem q := fun q hq => o' q (hq.ne (by decide))
  have hpl := Nat.le_trans h.ib.pll h.ib.pcl
  have a1 : (rwA 292061970432 D.cts.length).toNat = 292061970432 + 64 * D.cts.length := rwA_nat (by omega) (by decide)
  have k1 : (292057776136 : W).toNat = 292057776136 := rfl
  refine { ff, j, nt := (o' _ (by decide)).trans h.ib.nt, nc := ?_, nr := (o' _ (by decide)).trans h.ib.nr, rl := (o' _ (by decide)).trans h.ib.rl, pc := (o' _ (by decide)).trans h.ib.pc
           ntl := h.ib.ntl, ncl := by simp only [List.length_append, List.length_singleton]; omega, nrl := h.ib.nrl, rll := h.ib.rll, rcl := h.ib.rcl, pll := h.ib.pll, pcl := h.ib.pcl, pe := h.ib.pe
           ct := get_snoc (P := fun i c => CtRow C s.mem Ex s2.mem D.pl i c) (fun i hi => (h.ib.ct i hi).keep hi h.ib.ncl (Nat.le_refl _) hpl ho) ?_
           rc := fun i hi => (h.ib.rc i hi).keep hi h.ib.nrl (Nat.le_refl _) h.ib.rll (Nat.le_refl _) hpl ho, ty := fun i hi => (h.ib.ty i hi).keep hi h.ib.ntl (Nat.le_refl _) hpl ho }
  · rw [hm, upd1_self, nw_succ, List.length_append, List.length_singleton]
  · exact ⟨f, o, h.row.congr (by omega) (by omega) fun q q1 q2 => o' q (ne_of_toNat (by omega)), hc, (h.ls _ hl).keep (Nat.le_refl _) hpl fun q q1 q2 => o' q (ne_of_toNat (by omega))⟩

/-- **One more recursor.** -/
theorem Mid.addR (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D 292059873280 D.rcs.length f E s') (hn : D.rcs.length < 16384) {c : IndRecRec} {o a : Nat} (hc : RcF C s.mem Ex c o a E.r0 f) (hl : (o, c.cv.levelParams) ∈ E.ls) (hl' : (a, c.all) ∈ E.ls) (hr : c.rules = E.ru)
    (hm : s2.mem = upd1 s'.mem 292057776144 (nw D.rcs.length + 1)) (hf : s2.ffi = s'.ffi) : IbI C F s Ex J { D with rcs := D.rcs ++ [c] } s2 := by
  obtain ⟨ff, j, o'⟩ := h.cell K (a := 292057776144) ⟨by decide, by decide⟩ hm hf
  have ho : ∀ q, IbR D.tys.length D.cts.length D.rcs.length D.nrl D.pl q → s2.mem q = s'.mem q := fun q hq => o' q (hq.ne (by decide))
  have hpl := Nat.le_trans h.ib.pll h.ib.pcl
  have a1 : (rwA 292059873280 D.rcs.length).toNat = 292059873280 + 64 * D.rcs.length := rwA_nat (by omega) (by decide)
  have k1 : (292057776144 : W).toNat = 292057776144 := rfl
  have hp : ∀ x ∈ E.ls, LsR C s.mem s2.mem D.pl x.1 x.2 := fun x hx => (h.ls _ hx).keep (Nat.le_refl _) hpl fun q q1 q2 => o' q (ne_of_toNat (by omega))
  have hrl := h.rl
  refine { ff, j, nt := (o' _ (by decide)).trans h.ib.nt, nr := ?_, nc := (o' _ (by decide)).trans h.ib.nc, rl := (o' _ (by decide)).trans h.ib.rl, pc := (o' _ (by decide)).trans h.ib.pc
           ntl := h.ib.ntl, nrl := by simp only [List.length_append, List.length_singleton]; omega, ncl := h.ib.ncl, rll := h.ib.rll, rcl := h.ib.rcl, pll := h.ib.pll, pcl := h.ib.pcl, pe := h.ib.pe
           rc := get_snoc (P := fun i c => RcRow C s.mem Ex s2.mem D.nrl D.pl i c) (fun i hi => (h.ib.rc i hi).keep hi h.ib.nrl (Nat.le_refl _) h.ib.rll (Nat.le_refl _) hpl ho) ?_
           ct := fun i hi => (h.ib.ct i hi).keep hi h.ib.ncl (Nat.le_refl _) hpl ho, ty := fun i hi => (h.ib.ty i hi).keep hi h.ib.ntl (Nat.le_refl _) hpl ho }
  · rw [hm, upd1_self, nw_succ, List.length_append, List.length_singleton]
  · refine ⟨f, o, a, E.r0, h.row.congr (by omega) (by omega) fun q q1 q2 => o' q (ne_of_toNat (by omega)), hc, hp _ hl, hp _ hl', by rw [hr]; exact hrl, fun x hx => ?_⟩
    have R := h.ru x (by rw [← hr]; exact hx)
    simp only [hr]
    exact R.keep (nrl := D.nrl) (by rw [hr] at hx; omega) h.ib.rll ho

/-- **One more type.** -/
theorem Mid.addT (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D 292058824704 D.tys.length f E s') (hn : D.tys.length < 16384) {t : IndTypeRec} {o c a : Nat} (hc : TyF C s.mem Ex t o c a f) (hl : (o, t.cv.levelParams) ∈ E.ls) (hl' : (c, t.ctors) ∈ E.ls) (hl'' : (a, t.all) ∈ E.ls)
    (hm : s2.mem = upd1 s'.mem 292057776128 (nw D.tys.length + 1)) (hf : s2.ffi = s'.ffi) : IbI C F s Ex J { D with tys := D.tys ++ [t] } s2 := by
  obtain ⟨ff, j, o'⟩ := h.cell K (a := 292057776128) ⟨by decide, by decide⟩ hm hf
  have ho : ∀ q, IbR D.tys.length D.cts.length D.rcs.length D.nrl D.pl q → s2.mem q = s'.mem q := fun q hq => o' q (hq.ne (by decide))
  have hpl := Nat.le_trans h.ib.pll h.ib.pcl
  have a1 : (rwA 292058824704 D.tys.length).toNat = 292058824704 + 64 * D.tys.length := rwA_nat (by omega) (by decide)
  have k1 : (292057776128 : W).toNat = 292057776128 := rfl
  have hp : ∀ x ∈ E.ls, LsR C s.mem s2.mem D.pl x.1 x.2 := fun x hx => (h.ls _ hx).keep (Nat.le_refl _) hpl fun q q1 q2 => o' q (ne_of_toNat (by omega))
  refine { ff, j, nc := (o' _ (by decide)).trans h.ib.nc, nt := ?_, nr := (o' _ (by decide)).trans h.ib.nr, rl := (o' _ (by decide)).trans h.ib.rl, pc := (o' _ (by decide)).trans h.ib.pc
           ncl := h.ib.ncl, ntl := by simp only [List.length_append, List.length_singleton]; omega, nrl := h.ib.nrl, rll := h.ib.rll, rcl := h.ib.rcl, pll := h.ib.pll, pcl := h.ib.pcl, pe := h.ib.pe
           ty := get_snoc (P := fun i t => TyRow C s.mem Ex s2.mem D.pl i t) (fun i hi => (h.ib.ty i hi).keep hi h.ib.ntl (Nat.le_refl _) hpl ho) ?_
           rc := fun i hi => (h.ib.rc i hi).keep hi h.ib.nrl (Nat.le_refl _) h.ib.rll (Nat.le_refl _) hpl ho, ct := fun i hi => (h.ib.ct i hi).keep hi h.ib.ncl (Nat.le_refl _) hpl ho }
  · rw [hm, upd1_self, nw_succ, List.length_append, List.length_singleton]
  · exact ⟨f, o, c, a, h.row.congr (by omega) (by omega) fun q q1 q2 => o' q (ne_of_toNat (by omega)), hc, hp _ hl, hp _ hl', hp _ hl''⟩

/-- The rules' counter. -/
theorem Mid.rcell (K : IbK C X F p n z s Ex J Pw) (h : Mid C F s Ex J D T k f E s') (hm : s2.mem = upd1 s'.mem 292057776152 (nw D.nrl)) (hf : s2.ffi = s'.ffi) : Mid C F s Ex J { D with rc := D.nrl } T k f E s2 := by
  obtain ⟨ff, j, o'⟩ := h.cell K (a := 292057776152) ⟨by decide, by decide⟩ hm hf
  have ho : ∀ q, IbR D.tys.length D.cts.length D.rcs.length D.nrl D.pl q → s2.mem q = s'.mem q := fun q hq => o' q (hq.ne (by decide))
  have hpl := Nat.le_trans h.ib.pll h.ib.pcl
  obtain ⟨a1, a2, a3, a4⟩ := h.fr.num
  have k1 : (292057776152 : W).toNat = 292057776152 := rfl
  have hr := h.ib.rll
  have hl := h.rl
  refine ⟨{ ff, j, nc := (o' _ (by decide)).trans h.ib.nc, nt := (o' _ (by decide)).trans h.ib.nt, nr := (o' _ (by decide)).trans h.ib.nr, rl := by rw [hm, upd1_self], pc := (o' _ (by decide)).trans h.ib.pc
            ncl := h.ib.ncl, ntl := h.ib.ntl, nrl := h.ib.nrl, rll := h.ib.rll, rcl := Nat.le_refl _, pll := h.ib.pll, pcl := h.ib.pcl, pe := h.ib.pe
            ty := fun i hi => (h.ib.ty i hi).keep hi h.ib.ntl (Nat.le_refl _) hpl ho
            rc := fun i hi => (h.ib.rc i hi).keep hi h.ib.nrl (Nat.le_refl _) h.ib.rll (Nat.le_refl _) hpl ho, ct := fun i hi => (h.ib.ct i hi).keep hi h.ib.ncl (Nat.le_refl _) hpl ho },
    h.row.congr a1 (by omega) fun q q1 q2 => o' q (ne_of_toNat (by omega)), h.fr.es .., fun x hx => (h.ls x hx).keep (Nat.le_refl _) hpl fun q q1 q2 => o' q (ne_of_toNat (by omega)), hl, fun x hx => (h.ru x hx).keep (nrl := D.nrl) (by omega) hr ho, fun x hx => ?_⟩
  obtain ⟨b1, b2⟩ := h.pr x hx
  have e := pr_nat hr b1
  have b := align8_toNat (ruA D.nrl + nw (4 * x.1))
  show _ ∧ ld32 C s2.mem (ruA D.nrl + nw (4 * x.1)) = some x.2
  exact ⟨b1, (ConPanqueque.Lift.Memo.ld32_congr (by omega) (o' _ (ne_of_toNat (by omega)))).trans b2⟩

/-- The names' table is the one at the beginning. -/
theorem IbK.nmr (K : IbK C X F p n z s Ex J Pw) (h : FF F s s') : s'.mem 68719483144 = s.mem 68719483144 ∧ ∀ u, u < 268435456 → ld32 C s'.mem (114890375168 + nw u <<< (2 : Nat)) = ld32 C s.mem (114890375168 + nw u <<< (2 : Nat)) := by
  refine ⟨h.same _ fun c => (K.nmo _ c).1 rfl, fun u hu => ?_⟩
  have e : (114890375168 + nw u <<< (2 : Nat) : W).toNat = 114890375168 + 4 * u := by
    rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (114890375168 : W).toNat = 114890375168 from rfl]; omega
  have := align8_toNat (114890375168 + nw u <<< (2 : Nat))
  exact ConPanqueque.Lift.Memo.ld32_congr (by omega) (h.same _ fun c => (K.nmo _ c).2 ⟨by omega, by omega⟩)

/-- A declared name's index. -/
theorem nameR_wp (K : IbK C X F p n z s Ex J Pw) (h : FF F s s') {a : Nat} (ha : a < 100000000000000) {Q : W → St σ → Prop} (hK : ∀ w, NidR C s.mem a w → w ≠ 0 → w.toNat < 134217728 → Q w s') : wp (Nm.l_fe_name_of C (nw a)) Q X s' := by
  obtain ⟨n1, n2⟩ := K.nmr h
  have nn := K.nn
  refine nmOf_wp K.rc.A K.rc.P ha (by rw [n1]; exact nn) fun w w1 w2 w3 => ?_
  rw [n1] at w1
  have r : NidR C s.mem a w := ⟨w1, (n2 a (by omega)).symm.trans w2, w3⟩
  exact hK w r w3 (K.nmb _ _ r)
end
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.Mid.st
#print axioms ConPanqueque.Lift.Txt.IbI.new
#print axioms ConPanqueque.Lift.Txt.Mid.exp
#print axioms ConPanqueque.Lift.Txt.nameR_wp
#print axioms ConPanqueque.Lift.Txt.Mid.addC
#print axioms ConPanqueque.Lift.Txt.Mid.addR
#print axioms ConPanqueque.Lift.Txt.Mid.addT
#print axioms ConPanqueque.Lift.Txt.Mid.rcell
#print axioms ConPanqueque.Lift.Txt.Mid.stR
