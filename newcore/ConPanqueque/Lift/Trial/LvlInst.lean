import ConPanqueque.Lift.Trial.LvlRep
import ConPanqueque.Lift.Trial.EvalWp

/-!
# Trial: lists, instances, and `linst`

`LsRep`: the rows, the pool and the index of the level lists and the name lists, and the rows of the instances.  `MemL`, `MemLs`: the
two memo tables.  **`linst_wp`**: `linst` is the model's.
-/

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-! ### Lists -/

def LLA (j : Nat) : W := 91268055040 + nw j <<< (4 : Nat)
def LEA (o : Nat) : W := 92341796864 + nw o <<< (2 : Nat)
def INA (i : Nat) : W := 93415538688 + nw i <<< (3 : Nat)

theorem LLA_toNat {j : Nat} (h : j < 2 ^ 26) : (LLA j).toNat = 91268055040 + 16 * j ∧ (LLA j + 4).toNat = 91268055040 + 16 * j + 4 ∧
    (LLA j + 8).toNat = 91268055040 + 16 * j + 8 := by
  have e : (91268055040 : W).toNat = 91268055040 := rfl
  have h0 : (LLA j).toNat = 91268055040 + 16 * j := by
    simp only [LLA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega
  exact ⟨h0, by rw [show (LLA j + 4).toNat = (LLA j).toNat + 4 from addK _ 4 (by omega), h0], by
    rw [show (LLA j + 8).toNat = (LLA j).toNat + 8 from addK _ 8 (by omega), h0]⟩

theorem LEA_toNat {o : Nat} (h : o < 2 ^ 28) : (LEA o).toNat = 92341796864 + 4 * o := by
  have e : (92341796864 : W).toNat = 92341796864 := rfl
  simp only [LEA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega

theorem INA_toNat {i : Nat} (h : i < 2 ^ 27) : (INA i).toNat = 93415538688 + 8 * i ∧ (INA i + 4).toNat = 93415538688 + 8 * i + 4 := by
  have e : (93415538688 : W).toNat = 93415538688 := rfl
  have h0 : (INA i).toNat = 93415538688 + 8 * i := by
    simp only [INA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega
  exact ⟨h0, by rw [show (INA i + 4).toNat = (INA i).toNat + 4 from addK _ 4 (by omega), h0]⟩

/-- A list: names or levels, the elements, where they are in the pool. -/
structure LsK where
  nm : Bool
  l : List Nat
  off : Nat

def bitL (Ls : List Level) : W := if Ls.any Level.hasParam then 1 else 0
def bitN (b : Bool) : W := if b then 1 else 0

structure LsRow (C : Ctx) (m : W → W) (a : Atoms) (j : Nat) (k : LsK) : Prop where
  w0 : ld32 C m (LLA j) = some (nw k.off)
  w4 : ld32 C m (LLA j + 4) = some (nw k.l.length)
  w8 : ld32 C m (LLA j + 8) = some ((if k.nm then 0 else bitL (a.lvls j)) ||| bitN k.nm <<< (8 : Nat))
  el : ∀ (i : Nat) x, k.l[i]? = some x → ld32 C m (LEA (k.off + i)) = some (nw x) ∧ x < 2 ^ 32

/-- What a list denotes.  A list of names has no levels; the model's store gives its id a value of the same length that no list of stored
levels has. -/
def LsDen (a : Atoms) (V : List Level) (k : LsK) : Prop :=
  (k.nm = false ∧ (∀ x ∈ k.l, x < a.nl) ∧ V = k.l.map a.lvl) ∨ (k.nm = true ∧ ∃ p, (∀ i, a.name i ≠ p) ∧ k.l ≠ [] ∧ V = List.replicate k.l.length (.param p))

def lstep (h x : W) : W := ((h <<< (23 : Nat) ||| h >>> (41 : Nat)) ^^^ x) * 14029467366897019727

/-- The hash of a list. -/
def lhash (nm : Bool) (l : List Nat) : W :=
  let z := (l.map nw).foldl lstep ((nw l.length ||| bitN nm <<< (40 : Nat)) * 11400714819323198485)
  ((z ^^^ z >>> (29 : Nat)) * 1609587929392839161) >>> (32 : Nat)

def lslot (k : LsK) (j : Nat) : W := lhash k.nm k.l <<< (32 : Nat) ||| nw j

/-- The lists `r` of the store; `P`: how far the pool is filled. -/
structure Lists (C : Ctx) (m : W → W) (a : Atoms) (r : Nat → LsK) (P : Nat) : Prop where
  cnt : m 68719476760 = nw a.nls
  fil : m 68719476768 = nw P
  pos : 0 < a.nls
  cap : a.nls ≤ P ∧ P ≤ 2 ^ 28
  r0 : (r 0).nm = false ∧ (r 0).l = []
  rows : ∀ j, j < a.nls → LsRow C m a j (r j)
  den : ∀ j, j < a.nls → LsDen a (a.lvls j) (r j)
  room : ∀ j, j < a.nls → (r j).off + (r j).l.length ≤ P
  ne : ∀ j, 0 < j → j < a.nls → (r j).l ≠ []
  dis : ∀ i j, i < a.nls → j < a.nls → (r i).nm = (r j).nm → (r i).l = (r j).l → i = j
  inj : ∀ i j, i < a.nls → j < a.nls → a.lvls i = a.lvls j → i = j
  tab : T8.Set8 C m nLL.d nLL.p 26 (fun x => ∃ j, 0 < j ∧ j < a.nls ∧ x = lslot (r j) j) (a.nls - 1)

/-- The instances over the lists `r`. -/
structure Insts (C : Ctx) (m : W → W) (a : Atoms) (r : Nat → LsK) : Prop where
  cnt : m 68719476776 = nw a.nin
  pos : 0 < a.nin
  cap : a.nin ≤ 2 ^ 27
  id : a.inst 0 = NM.Inst.id
  rows : ∀ i, 0 < i → i < a.nin → ∃ p u, ld32 C m (INA i) = some (nw p) ∧ ld32 C m (INA i + 4) = some (nw u) ∧ p < a.nls ∧ u < a.nls ∧
    (r p).nm = true ∧ (r u).nm = false ∧ a.inst i = ⟨(r p).l.map a.name, a.lvls u⟩

def LsRep (C : Ctx) (m : W → W) (a : Atoms) : Prop := ∃ r P, P < 2 ^ 28 ∧ a.nls < 2 ^ 26 ∧ Lists C m a r P ∧ Insts C m a r

/-! ### Frames -/

def LsOwn (q : W) : Prop :=
  (68719476760 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (91268055040 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ T8.Own nLL.d nLL.p 26 q

theorem layLL {C : Ctx} (hD : DomL C) : T8.Lay C nLL.d nLL.p 26 := lay8 hD.reg (by decide)

theorem LsRow.frame {C : Ctx} {m m' : W → W} {a a' : Atoms} {j P : Nat} {k : LsK} (h : LsRow C m a j k) (hj : j < 2 ^ 26)
    (hP : k.off + k.l.length ≤ P) (hP2 : P ≤ 2 ^ 28) (hl : a'.lvls j = a.lvls j)
    (e : ∀ b : W, b.toNat % 4 = 0 → (91268055040 + 16 * j ≤ b.toNat ∧ b.toNat < 91268055040 + 16 * j + 16) ∨
      (92341796864 ≤ b.toNat ∧ b.toNat < 92341796864 + 4 * P) → ld32 C m' b = ld32 C m b) : LsRow C m' a' j k := by
  obtain ⟨e0, e4, e8⟩ := LLA_toNat hj
  refine ⟨(e _ (by omega) (.inl (by omega))).trans h.w0, (e _ (by omega) (.inl (by omega))).trans h.w4,
    by rw [hl]; exact (e _ (by omega) (.inl (by omega))).trans h.w8, fun i x hx => ?_⟩
  have hi : i < k.l.length := (List.getElem?_eq_some_iff.mp hx).1
  have eo := LEA_toNat (o := k.off + i) (by omega)
  exact ⟨(e _ (by omega) (.inr (by omega))).trans (h.el i x hx).1, (h.el i x hx).2⟩

theorem LsDen.ext {a a' : Atoms} {V : List Level} {k : LsK} (h : LsDen a V k) (hx : a.Ext a') : LsDen a' V k := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, p, h2, h3⟩
  · refine .inl ⟨h1, fun x q => Nat.lt_of_lt_of_le (h2 x q) hx.nl, ?_⟩
    rw [h3]
    exact List.map_congr_left fun x q => (hx.lvl x (h2 x q)).symm
  · exact .inr ⟨h1, p, by rw [hx.name]; exact h2, h3⟩

theorem LsRep.frame {C : Ctx} (hD : DomL C) {m m' : W → W} {a a' : Atoms} (h : LsRep C m a) (hx : LExt a a')
    (e : ∀ q, LsOwn q → m' q = m q) : LsRep C m' a' := by
  obtain ⟨r, P, hP, h26, h1, h2⟩ := h
  have hc := h1.cap; have hc2 := h2.cap
  have e32 : ∀ b : W, b.toNat % 4 = 0 → 91268055040 ≤ b.toNat → b.toNat < 94489280512 → ld32 C m' b = ld32 C m b := fun b b1 b2 b3 =>
    ld32_congr b1 (e _ (.inr (.inl (by rw [align8_toNat]; omega))))
  refine ⟨r, P, hP, by rw [hx.nls]; exact h26, ⟨?_, ?_, ?_, ?_, h1.r0, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, fun i i0 i1 => ?_⟩⟩
  · rw [hx.nls, e _ (.inl (by decide))]; exact h1.cnt
  · rw [e _ (.inl (by decide))]; exact h1.fil
  · rw [hx.nls]; exact h1.pos
  · rw [hx.nls]; exact h1.cap
  · rw [hx.nls] at hj
    exact (h1.rows j hj).frame (by omega) (h1.room j hj) hc.2 (by rw [hx.lvls]) fun b b1 b2 => e32 b b1 (by omega) (by omega)
  · rw [hx.nls] at hj; rw [hx.lvls]; exact (h1.den j hj).ext hx.ext
  · rw [hx.nls]; exact h1.room
  · rw [hx.nls]; exact h1.ne
  · rw [hx.nls]; exact h1.dis
  · rw [hx.nls, hx.lvls]; exact h1.inj
  · rw [hx.nls]
    obtain ⟨ib, b, nb, bits, slots, hR, k⟩ := h1.tab
    exact ⟨ib, b, nb, bits, slots, hR.frame (layLL hD) fun q hq => e q (.inr (.inr hq)), k⟩
  · rw [hx.nin, e _ (.inl (by decide))]; exact h2.cnt
  · rw [hx.nin]; exact h2.pos
  · rw [hx.nin]; exact h2.cap
  · rw [hx.inst]; exact h2.id
  · rw [hx.nin] at i1
    obtain ⟨p, u, g1, g2, g3⟩ := h2.rows i i0 i1
    obtain ⟨q0, q4⟩ := INA_toNat (i := i) (by omega)
    refine ⟨p, u, (e32 _ (by omega) (by omega) (by omega)).trans g1, (e32 _ (by omega) (by omega) (by omega)).trans g2, ?_⟩
    rw [hx.nls, hx.inst, hx.lvls, hx.ext.name]; exact g3

/-! ### The memo tables -/

/-- Every entry of the memo table of `linst` is right. -/
def MemL (C : Ctx) (m : W → W) (a : Atoms) : Prop :=
  ∃ f, T64.Map64 C m nLINST.d nLINST.p 26 f ∧ ∀ k, f k ≠ 0 → ∃ i l r, i < a.nin ∧ l < a.nl ∧ r < a.nl ∧ k = pair (nw i) (nw l + 1) ∧
    f k = nw r + 1 ∧ a.lvl r = atI a i (a.lvl l)

def MemLs (C : Ctx) (m : W → W) (a : Atoms) : Prop :=
  ∃ f, T64.Map64 C m nLSINST.d nLSINST.p 26 f ∧ ∀ k, f k ≠ 0 → ∃ i l r, i < a.nin ∧ l < a.nls ∧ r < a.nls ∧ k = pair (nw i) (nw l + 1) ∧
    f k = nw r + 1 ∧ a.lvls r = (a.lvls l).map (atI a i) ∧ ∃ xs : List Nat, (∀ x ∈ xs, x < a.nl) ∧ a.lvls r = xs.map a.lvl

theorem layLI {C : Ctx} (hD : DomL C) : T64.Lay C nLINST.d nLINST.p 26 := lay16 hD.reg (by decide)
theorem layLSI {C : Ctx} (hD : DomL C) : T64.Lay C nLSINST.d nLSINST.p 26 := lay16 hD.reg (by decide)

theorem atI_ext {a a' : Atoms} (hx : a.Ext a') {i : Nat} (hi : i < a.nin) (L : Level) : atI a' i L = atI a i L := by
  unfold atI; rw [hx.inst i hi]

theorem MemL.frame {C : Ctx} (hD : DomL C) {m m' : W → W} {a a' : Atoms} (h : MemL C m a) (hx : a.Ext a')
    (e : ∀ q, T64.Own nLINST.d nLINST.p 26 q → m' q = m q) : MemL C m' a' := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨f, h1.frame (layLI hD) e, fun k hk => ?_⟩
  obtain ⟨i, l, r, g1, g2, g3, g4, g5, g6⟩ := h2 k hk
  exact ⟨i, l, r, Nat.lt_of_lt_of_le g1 hx.nin, Nat.lt_of_lt_of_le g2 hx.nl, Nat.lt_of_lt_of_le g3 hx.nl, g4, g5, by
    rw [hx.lvl r g3, hx.lvl l g2, atI_ext hx g1]; exact g6⟩

theorem MemLs.frame {C : Ctx} (hD : DomL C) {m m' : W → W} {a a' : Atoms} (h : MemLs C m a) (hx : a.Ext a')
    (e : ∀ q, T64.Own nLSINST.d nLSINST.p 26 q → m' q = m q) : MemLs C m' a' := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨f, h1.frame (layLSI hD) e, fun k hk => ?_⟩
  obtain ⟨i, l, r, g1, g2, g3, g4, g5, g6, xs, g7, g8⟩ := h2 k hk
  refine ⟨i, l, r, Nat.lt_of_lt_of_le g1 hx.nin, Nat.lt_of_lt_of_le g2 hx.nls, Nat.lt_of_lt_of_le g3 hx.nls, g4, g5, ?_, xs,
    fun x q => Nat.lt_of_lt_of_le (g7 x q) hx.nl, ?_⟩
  · rw [hx.lvls r g3, hx.lvls l g2, g6]
    exact List.map_congr_left fun L _ => (atI_ext hx g1 L).symm
  · rw [hx.lvls r g3, g8]
    exact List.map_congr_left fun x q => (hx.lvl x (g7 x q)).symm

/-- The words of the instances and of their table. -/
def IOwn (q : W) : Prop := (93415538688 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ T64.Own nINST.d nINST.p 26 q

/-- Row `i` of the instances: a name list and a level list. -/
def InRow (C : Ctx) (m : W → W) (i p u : Nat) : Prop := ld32 C m (INA i) = some (nw p) ∧ ld32 C m (INA i + 4) = some (nw u)

/-- The table of the instances: exactly the rows. -/
def MemI (C : Ctx) (m : W → W) (a : Atoms) : Prop :=
  ∃ f, T64.Map64 C m nINST.d nINST.p 26 f ∧ (∀ k, f k ≠ 0 → ∃ i p u, 0 < i ∧ i < a.nin ∧ InRow C m i p u ∧ p < a.nls ∧ u < a.nls ∧
    k = pair (nw p) (nw u) ∧ f k = nw i) ∧ ∀ i, 0 < i → i < a.nin → ∃ p u, InRow C m i p u ∧ p < a.nls ∧ u < a.nls ∧ f (pair (nw p) (nw u)) = nw i

theorem layIN {C : Ctx} (hD : DomL C) : T64.Lay C nINST.d nINST.p 26 := lay16 hD.reg (by decide)

theorem InRow.frame {C : Ctx} {m m' : W → W} {i p u : Nat} (h : InRow C m i p u) (hi : i < 2 ^ 27) (e : ∀ q, IOwn q → m' q = m q) : InRow C m' i p u := by
  obtain ⟨q0, q4⟩ := INA_toNat hi
  have e32 : ∀ b : W, b.toNat % 4 = 0 → 93415538688 ≤ b.toNat → b.toNat < 94489280512 → ld32 C m' b = ld32 C m b := fun b b1 b2 b3 =>
    ld32_congr b1 (e _ (.inl (by rw [align8_toNat]; omega)))
  exact ⟨(e32 _ (by omega) (by omega) (by omega)).trans h.1, (e32 _ (by omega) (by omega) (by omega)).trans h.2⟩

theorem MemI.frame {C : Ctx} (hD : DomL C) {m m' : W → W} {a a' : Atoms} (h : MemI C m a) (hc : a.nin ≤ 2 ^ 27) (hn : a'.nin = a.nin) (hl : a.nls ≤ a'.nls)
    (e : ∀ q, IOwn q → m' q = m q) : MemI C m' a' := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨f, h1.frame (layIN hD) fun q c => e q (.inr c), fun k hk => ?_, fun i i0 i1 => ?_⟩
  · obtain ⟨i, p, u, g1, g2, g3, g4, g5, g6⟩ := h2 k hk
    exact ⟨i, p, u, g1, by rw [hn]; exact g2, g3.frame (by omega) e, Nat.lt_of_lt_of_le g4 hl, Nat.lt_of_lt_of_le g5 hl, g6⟩
  · rw [hn] at i1
    obtain ⟨p, u, g3, g4, g5, g6⟩ := h3 i i0 i1
    exact ⟨p, u, g3.frame (by omega) e, Nat.lt_of_lt_of_le g4 hl, Nat.lt_of_lt_of_le g5 hl, g6⟩

theorem LsRep.nin {C : Ctx} {m : W → W} {a : Atoms} (h : LsRep C m a) : a.nin ≤ 2 ^ 27 := by
  obtain ⟨_, _, -, -, -, h2⟩ := h; exact h2.cap

/-- **The level store in memory**, with the tables of the instances and of the two memos. -/
structure Reps (C : Ctx) (m : W → W) (a : Atoms) : Prop where
  lv : LvRep C m a
  ls : LsRep C m a
  ml : MemL C m a
  mls : MemLs C m a
  mi : MemI C m a

/-- What `linst` may write. -/
def LiOwn (q : W) : Prop := LvOwn q ∨ T64.Own nLINST.d nLINST.p 26 q

theorem LvOwn.sep {q : W} (h : LvOwn q) : ¬ LsOwn q ∧ ¬ T64.Own nLINST.d nLINST.p 26 q ∧ ¬ T64.Own nLSINST.d nLSINST.p 26 q := by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  have e3 : nLL.d.toNat = 68719480896 := rfl
  have e4 : nLL.p.toNat = 162135015424 := rfl
  have e5 : nLINST.d.toNat = 68719481024 := rfl
  have e6 : nLINST.p.toNat = 167503724544 := rfl
  have e7 : nLSINST.d.toNat = 68719481088 := rfl
  have e8 : nLSINST.p.toNat = 169651208192 := rfl
  unfold LvOwn at h; unfold LsOwn; unfold T64.Own at *; unfold T8.Own; omega

theorem LiT.sep {q : W} (h : T64.Own nLINST.d nLINST.p 26 q) : ¬ LsOwn q ∧ ¬ LvOwn q ∧ ¬ T64.Own nLSINST.d nLSINST.p 26 q := by
  have e3 : nLL.d.toNat = 68719480896 := rfl
  have e4 : nLL.p.toNat = 162135015424 := rfl
  have e5 : nLINST.d.toNat = 68719481024 := rfl
  have e6 : nLINST.p.toNat = 167503724544 := rfl
  have e7 : nLSINST.d.toNat = 68719481088 := rfl
  have e8 : nLSINST.p.toNat = 169651208192 := rfl
  refine ⟨?_, fun q => q.sep.2.1 h, ?_⟩
  · unfold LsOwn; unfold T64.Own at *; unfold T8.Own; omega
  · unfold T64.Own at *; omega

theorem IOwn.sep {q : W} (h : IOwn q) : ¬ LvOwn q ∧ ¬ T64.Own nLINST.d nLINST.p 26 q ∧ ¬ T64.Own nLSINST.d nLSINST.p 26 q := by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  have e3 : nINST.d.toNat = 68719480960 := rfl
  have e4 : nINST.p.toNat = 163208757248 := rfl
  have e5 : nLINST.d.toNat = 68719481024 := rfl
  have e6 : nLINST.p.toNat = 167503724544 := rfl
  have e7 : nLSINST.d.toNat = 68719481088 := rfl
  have e8 : nLSINST.p.toNat = 169651208192 := rfl
  unfold IOwn at h; unfold LvOwn; unfold T64.Own at *; omega

theorem not_of {p q : W → Prop} (h : ∀ x, q x → ¬ p x) : ∀ x, p x → ¬ q x := fun x a b => h x b a

/-- The levels grow. -/
theorem Reps.lvl {C : Ctx} (hD : DomL C) {m m' : W → W} {a a' : Atoms} (h : Reps C m a) (h' : LvRep C m' a') (hx : LExt a a')
    (e : ∀ q, ¬ LvOwn q → m' q = m q) : Reps C m' a' :=
  ⟨h', h.ls.frame hD hx fun q hq => e q fun c => c.sep.1 hq, h.ml.frame hD hx.ext fun q hq => e q fun c => c.sep.2.1 hq,
    h.mls.frame hD hx.ext fun q hq => e q fun c => c.sep.2.2 hq, h.mi.frame hD h.ls.nin hx.nin hx.ext.nls fun q hq => e q hq.sep.1⟩

/-- An entry is added to the memo table of `linst`. -/
theorem Reps.memo {C : Ctx} (hD : DomL C) {m m' : W → W} {a : Atoms} (h : Reps C m a) (h' : MemL C m' a)
    (e : ∀ q, ¬ T64.Own nLINST.d nLINST.p 26 q → m' q = m q) : Reps C m' a :=
  ⟨h.lv.frame hD fun q hq => e q hq.sep.2.1, h.ls.frame hD (.refl _) fun q hq => e q fun c => (LiT.sep c).1 hq, h',
    h.mls.frame hD (.refl _) fun q hq => e q fun c => (LiT.sep c).2.2 hq, h.mi.frame hD h.ls.nin rfl (Nat.le_refl _) fun q hq => e q hq.sep.2.1⟩

/-! ### `linst` -/

theorem Fd_linst {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) :
    Fd (σ := σ) C Nm.prog (nm [108, 105, 110, 115, 116]) [a0, a1] = Nm.l_linst C a0 a1 := by
  unfold Fd; rw [Nm.F_linst h]; rfl

/-- What storing `L` leaves. -/
def LiPost (C : Ctx) (a : Atoms) (L : Level) (s : St σ) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ ∃ j a', addLvl L a = (j, a') ∧ w = nw j ∧ Reps C s'.mem a' ∧ ∀ q, ¬ LiOwn q → s'.mem q = s.mem q

theorem go_nil (ps : List Name) (n : Name) : Level.subst.go ps [] n = .param n := by cases ps <;> rfl

theorem Reps.nl {C : Ctx} {m : W → W} {a : Atoms} (h : Reps C m a) : a.nl ≤ 2 ^ 28 ∧ a.nin ≤ 2 ^ 27 := by
  obtain ⟨r, P, -, -, -, h2⟩ := h.ls
  exact ⟨h.lv.cap, h2.cap⟩

theorem nw_succ {n : Nat} (_h : n < 2 ^ 32) : nw n + 1 = nw (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

theorem linst_step (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {N : Nat}
    (IH : ∀ (s : St σ) a l i, Reps C s.mem a → l < a.nl → i < a.nin → DropOk s.ffi relName → s.clock < N →
      wp (Nm.l_linst C (nw l) (nw i)) (LiPost C a (atI a i (a.lvl l)) s) X s)
    {s : St σ} {a : Atoms} {l i : Nat} (h : Reps C s.mem a) (hl : l < a.nl) (hi : i < a.nin) (hf : DropOk s.ffi relName) (hN : s.clock ≤ N) :
    wp (Nm.l_linst C (nw l) (nw i)) (LiPost C a (atI a i (a.lvl l)) s) X s := by
  obtain ⟨c1, c2⟩ := h.nl
  have hok := h.lv.ok
  have hself : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → atI a i (a.lvl l) = a.lvl l → LiPost C a (atI a i (a.lvl l)) s (nw l) s' :=
    fun s' e1 e2 e => ⟨by rw [e2]; exact .refl _, l, a, by rw [e]; exact addLvl_stored _ hok l hl rfl, rfl, by rw [e1]; exact h, fun q _ => by rw [e1]⟩
  unfold Nm.l_linst
  show wp (Nm.s_linst C _ _).1 _ _ _
  dsimp only [Nm.s_linst]
  refine wp_ite (fun q => wp_pure (hself s rfl rfl ?_)) fun hi0 => ?_
  · obtain rfl : i = 0 := nw_inj (by omega) (by decide) q
    obtain ⟨r, P, -, -, -, h2⟩ := h.ls
    unfold atI; rw [h2.id]; exact subst_nil _
  have i0 : 0 < i := Nat.pos_of_ne_zero fun q => hi0 (by rw [q]; rfl)
  obtain ⟨fl, a1, a2, a3, -⟩ := h.lv.flags hl
  refine wp_ev (a := fl) (by exact a1) (wp_ite (fun q => wp_pure (hself s rfl rfl (atI_noParam a i ?_))) fun hp => ?_)
  · rw [a3] at q
    unfold bitP at q
    cases hb : (a.lvl l).hasParam with
    | false => rfl
    | true => rw [hb] at q; exact absurd q (by decide)
  have hnz : a.lvl l ≠ .zero := fun q => hp (by rw [a3, q]; rfl)
  obtain ⟨t, x, y, b1, b2, b3, hd⟩ := h.lv.row hl hnz
  have hdb := hd.bd (by omega)
  obtain ⟨f, m1, m2⟩ := h.ml
  have kn : (pair (nw i) (nw l + 1)).toNat = i * 2 ^ 32 + (l + 1) := by
    rw [nw_succ (by omega), pair_toNat (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat (by omega)]; omega), nw_toNat (by omega), nw_toNat (by omega)]
  have k0 : pair (nw i) (nw l + 1) ≠ 0 := fun q => by
    rw [q] at kn; have e : (0 : W).toNat = 0 := rfl; omega
  refine wp_ev (a := nw t) (by exact b1) (wp_retS (wp_seqS (wp_ite (fun ht => ?_) fun ht => wp_pure ?_)))
  · -- a parameter
    have e1 : s.mem = s.mem := rfl
    have e2 : s.ffi = s.ffi := rfl
    have hc1 := hN
    obtain rfl : t = 4 := nw_inj (by omega) (by decide) ht
    obtain ⟨rfl, -, hLx⟩ : y = 0 ∧ x < 2 ^ 28 ∧ a.lvl l = .param (a.name x) := by
      rcases hd with h | h | h | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact h.2
    obtain ⟨r, P, hP, h26, L1, L2⟩ := h.ls
    obtain ⟨p, u, g1, g2, g3, g4, g5, g6, g7⟩ := L2.rows i i0 hi
    have rp := L1.rows p g3; have ru := L1.rows u g4
    have op := L1.room p g3; have ou := L1.room u g4
    have hc := L1.cap
    have hus : (∀ x ∈ (r u).l, x < a.nl) ∧ a.lvls u = (r u).l.map a.lvl := by
      rcases L1.den u g4 with h | h
      · exact h.2
      · rw [g6] at h; exact absurd h.1 (by decide)
    have hat : atI a i (a.lvl l) = Level.subst.go ((r p).l.map a.name) ((r u).l.map a.lvl) (a.name x) := by
      unfold atI; rw [g7, hLx, hus.2]; rfl
    refine wp_ev (a := nw p) (by rw [e1]; exact g1) (wp_ev (a := nw u) (by rw [e1]; exact g2) (wp_ev (a := nw (r p).l.length) (by rw [e1]; exact rp.w4)
      (wp_ev (a := nw x) (by rw [e1]; exact b2) (wp_popS (wp_seqI (fun vs s' => ∃ j k, vs = [nw x, nw k, nw (r p).l.length, nw u, nw p, nw j, nw 4, nw l, nw i] ∧
        LiPost C a (atI a i (a.lvl l)) s (nw j) s') ?_ ?_)))))
    case refine_2 =>
      rintro vs s2 ⟨j, k, rfl, hq⟩
      exact wp_pure hq
    have fin : ∀ (s' : St σ) j, s'.mem = s.mem → s'.ffi = s.ffi → j < a.nl → a.lvl j = atI a i (a.lvl l) → LiPost C a (atI a i (a.lvl l)) s (nw j) s' :=
      fun s' j q1 q2 q3 q4 => ⟨by rw [q2]; exact .refl _, j, a, addLvl_stored _ hok j q3 q4, rfl, by rw [q1]; exact h, fun q _ => by rw [q1]⟩
    have el : ∀ {o k : Nat}, o + k < 2 ^ 28 → 92341796864 + (nw o + nw k) <<< (2 : Nat) = LEA (o + k) := by
      intro o k hk
      have : nw o + nw k = nw (o + k) := by
        apply BitVec.eq_of_toNat_eq
        simp only [nw, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; rfl
    refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧ ∃ k, k ≤ (r p).l.length ∧
      vs = [nw x, nw k, nw (r p).l.length, nw u, nw p, nw l, nw 4, nw l, nw i] ∧
      Level.subst.go ((r p).l.map a.name) ((r u).l.map a.lvl) (a.name x) =
        Level.subst.go (((r p).l.drop k).map a.name) (((r u).l.drop k).map a.lvl) (a.name x)) ?_ ⟨e1, e2, hc1, 0, Nat.zero_le _, rfl, rfl⟩
    rintro vs s2 ⟨q1, q2, q3, k, hk, rfl, hgo⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hlt : (nw k < nw (r p).l.length) ↔ k < (r p).l.length := by
      rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have hk' : k = (r p).l.length := by
        by_cases c : k < (r p).l.length
        · rw [ite_eq_left (hlt.mpr c)] at q; exact absurd q (by decide)
        · omega
      refine ⟨l, k, rfl, fin s2 l q1 q2 hl ?_⟩
      rw [hat, hgo, hk', List.drop_length, hLx]; rfl
    have hk' : k < (r p).l.length := by
      by_cases c : k < (r p).l.length
      · exact c
      · rw [ite_eq_right (fun z => c (hlt.mp z))] at q; exact absurd rfl q
    obtain ⟨z, hz⟩ : ∃ z, (r p).l[k]? = some z := ⟨_, List.getElem?_eq_getElem hk'⟩
    have hz2 := rp.el k z hz
    have dz : (r p).l.drop k = z :: (r p).l.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hk']; congr 1
      exact Option.some.inj ((List.getElem?_eq_getElem hk').symm.trans hz)
    have m2' : s2.dec.mem = s.mem := q1
    refine wp_ev (a := nw (r p).off) (by rw [m2']; exact rp.w0) (wp_ev (a := nw z) (by rw [m2']; rw [el (by omega)]; exact hz2.1) ?_)
    refine wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧ z ≠ x ∧
      vs = [nw x, nw k, nw (r p).l.length, nw u, nw p, nw l, nw 4, nw l, nw i]) ?_ ?_
    · have hc3 : s2.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) q3
      refine wp_ite (fun hzx => ?_) fun hzx => wp_pure ⟨q1, q2, hc3, fun c => hzx (by rw [c]), rfl⟩
      obtain rfl : z = x := nw_inj hz2.2 (by omega) hzx
      refine wp_ev (a := nw (r u).l.length) (by rw [m2']; exact ru.w4) ?_
      have hltu : (nw k < nw (r u).l.length) ↔ k < (r u).l.length := by
        rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
      refine wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧ ∃ j, j < a.nl ∧ a.lvl j = atI a i (a.lvl l) ∧
        vs = [nw z, nw k, nw (r p).l.length, nw u, nw p, nw j, nw 4, nw l, nw i]) ?_ ?_
      · refine wp_ite (fun hku => ?_) fun hku => wp_pure ⟨q1, q2, hc3, l, hl, ?_, rfl⟩
        · have hku := hltu.mp hku
          obtain ⟨v, hv⟩ : ∃ v, (r u).l[k]? = some v := ⟨_, List.getElem?_eq_getElem hku⟩
          have dv : (r u).l.drop k = v :: (r u).l.drop (k + 1) := by
            rw [List.drop_eq_getElem_cons hku]; congr 1
            exact Option.some.inj ((List.getElem?_eq_getElem hku).symm.trans hv)
          refine wp_ev (a := nw (r u).off) (by rw [m2']; exact ru.w0) (wp_ev (a := nw v) (by rw [m2']; rw [el (by omega)]; exact (ru.el k v hv).1) (wp_pure
            ⟨q1, q2, hc3, v, hus.1 v (List.mem_of_getElem? hv), ?_, rfl⟩))
          rw [hat, hgo, dz, dv, List.map_cons, List.map_cons, Level.subst.go, ite_eq_left rfl]
        · have : (r u).l.drop k = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt fun c => hku (hltu.mpr c))
          rw [hat, hgo, this, List.map_nil, go_nil, hLx]
      · rintro vs s3 ⟨w1, w2, w3, j, w4, w5, rfl⟩
        exact wp_pure ⟨j, k, rfl, fin s3 j w1 w2 w4 w5⟩
    · rintro vs s3 ⟨w1, w2, w3, hzx, rfl⟩
      refine wp_pure ⟨w1, w2, w3, k + 1, hk', ?_, ?_⟩
      · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
        rw [nw_succ (by omega)]
      · rw [hgo, dz, List.map_cons]
        by_cases hku : k < (r u).l.length
        · rw [List.drop_eq_getElem_cons hku, List.map_cons, Level.subst.go, ite_eq_right fun c => hzx (h.lv.name _ _ c)]
        · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hku), List.drop_eq_nil_of_le (Nat.le_succ_of_le (Nat.le_of_not_lt hku)), List.map_nil, go_nil, go_nil]
  · -- a level with children
    have ht4 : t ≠ 4 := fun e => ht (by rw [e]; rfl)
    refine wp_popS ?_
    refine wp_callC (Q' := fun w s' => w = f (pair (nw i) (nw l + 1)) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) hN
      (fun _ => T64.tab_get_wp (s := s.dec) (layLI hD) m1 k0) ?_
    rintro w s1 hc1 ⟨rfl, e1, e2⟩
    refine wp_ite (fun hw => ?_) fun hw => wp_pure ?_
    case refine_2 =>
      obtain ⟨i', l', r, g1, g2, g3, g4, g5, g6⟩ := m2 _ hw
      have hk := congrArg BitVec.toNat g4
      rw [kn, nw_succ (by omega), pair_toNat (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat (by omega)]; omega), nw_toNat (by omega), nw_toNat (by omega)] at hk
      obtain ⟨rfl, rfl⟩ : i = i' ∧ l = l' := by omega
      refine ⟨by rw [e2]; exact .refl _, r, a, addLvl_stored _ hok r g3 g6, ?_, by rw [e1]; exact h, fun q _ => by rw [e1]⟩
      show f _ - 1 = _
      rw [g5]; exact BitVec.add_sub_cancel _ _
    have hxl : x < l := by rcases hd with h | h | h | h <;> omega
    refine wp_ev (a := nw x) (by rw [e1]; exact b2) (wp_popS ?_)
    have hs1 : Reps C s1.mem a := by rw [e1]; exact h
    have hf1 : DropOk s1.ffi relName := by rw [e2]; exact hf
    refine wp_callC (Q' := LiPost C a (atI a i (a.lvl x)) s1.dec) hc1 (fun hc => by
      rw [Fd_linst hctx]; exact IH s1.dec a x i hs1 (by omega) hi hf1 hc) ?_
    rintro w s2 hc2 ⟨hf2, j, a1, p1, rfl, p3, p4⟩
    have sp1 := addLvl_spec (atI a i (a.lvl x)) hok
    rw [p1] at sp1
    have x1 : LExt a a1 := sp1.ext
    have j1 : j < a1.nl := sp1.lt
    have v1 : a1.lvl j = atI a i (a.lvl x) := sp1.eq
    have p4 : ∀ q, ¬ LiOwn q → s2.mem q = s.mem q := fun q hq => (p4 q hq).trans (by show s1.mem q = _; rw [e1])
    have hf2 : SameF s.ffi s2.ffi := by rw [← e2]; exact hf2
    refine wp_popS (wp_seqI (fun vs s' => s'.clock ≤ N ∧ ∃ cc j, vs = [cc, f (pair (nw i) (nw l + 1)), pair (nw i) (nw l + 1), nw j, nw t, nw l, nw i] ∧
      LiPost C a (atI a i (a.lvl l)) s (nw j) s') ?_ ?_)
    case refine_2 =>
      clear hf2 p1 p4 p3 sp1 x1 j1 v1 hc2
      rintro vs s2 ⟨hc2, cc, j, rfl, hf2, j', a', p1, p2, p3, p4⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have hsp := addLvl_spec (atI a i (a.lvl l)) hok
      rw [p1] at hsp
      have q3 := p3.nl.1
      have hlt : j' < a'.nl := hsp.lt
      obtain ⟨g, n1, n2⟩ := p3.ml
      refine wp_seqI (fun vs s' => ∃ j, vs = [cc, f (pair (nw i) (nw l + 1)), pair (nw i) (nw l + 1), nw j, nw t, nw l, nw i] ∧
        LiPost C a (atI a i (a.lvl l)) s (nw j) s') (wp_call ((T64.tab_put_wp (s := s2.dec) hX (layLI hD) n1 k0
          (hf.same hf2)).imp ?_ fun _ _ _ x => wp_throw x)) ?_
      · rintro _ s3 ⟨y1, y2, y3⟩
        refine wp_pure ⟨j, rfl, hf2.trans y1, j', a', p1, p2, p3.memo hD ⟨_, y2, fun k hk => ?_⟩ y3, fun q hq => ?_⟩
        · unfold T64.fset at hk ⊢
          split at hk
          · rename_i e
            rw [ite_eq_left e]
            refine ⟨i, l, j', Nat.lt_of_lt_of_le hi hsp.ext.ext.nin, Nat.lt_of_lt_of_le hl hsp.ext.ext.nl, hlt, e, ?_, ?_⟩
            · rw [p2, nw_succ (by omega)]
              exact lo32_small (by rw [nw_toNat (by omega)]; omega)
            · rw [hsp.eq, hsp.ext.ext.lvl l hl, atI_ext hsp.ext.ext hi]
          · rename_i e
            rw [ite_eq_right e]; exact n2 k hk
        · simp only [LiOwn, not_or] at hq
          exact (y3 q hq.2).trans (p4 q (by simp only [LiOwn, not_or]; exact hq))
      · rintro vs s3 ⟨j, rfl, hq⟩
        exact wp_pure hq
    refine wp_ite (fun ht1 => ?_) fun ht1 => ?_
    · obtain rfl : t = 1 := nw_inj (by omega) (by decide) ht1
      obtain ⟨rfl, -, hLx⟩ : y = 0 ∧ x < l ∧ a.lvl l = .succ (a.lvl x) := by
        rcases hd with h | h | h | h
        · exact h.2
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
      have hat : atI a i (a.lvl l) = .succ (atI a i (a.lvl x)) := by unfold atI; rw [hLx]; rfl
      refine (wp_callC (Q' := fun w s' => SameF s2.dec.ffi s'.ffi ∧ ∃ j3 a3, putLvl a1 (.succ (atI a i (a.lvl x))) = (j3, a3) ∧ w = nw j3 ∧ LvRep C s'.mem a3 ∧
        ∀ q, ¬ LvOwn q → s'.mem q = s2.dec.mem q) hc2 (fun _ => lv_mk_wp (t := 1) (x := j) (y := 0) (s := s2.dec) hD hX p3.lv (hf.same hf2)
          (.inl ⟨rfl, rfl, j1, by rw [v1]⟩)) ?_)
      rintro w s3 hc3 ⟨hf3, j3, a3, r1, rfl, r3, r4⟩
      have sp3 := putLvl_spec sp1.ok (L := .succ (atI a i (a.lvl x))) sp1.st
      rw [r1] at sp3
      refine wp_pure ⟨hc3, _, j3, rfl, hf2.trans hf3, j3, a3, ?_, rfl, p3.lvl hD r3 sp3.ext r4, fun q hq => (r4 q fun c => hq (.inl c)).trans (p4 q hq)⟩
      rw [hat, addLvl, p1]; exact r1
    · have ht1 : t ≠ 1 := fun e => ht1 (by rw [e]; rfl)
      have hyl : y < l := by rcases hd with h | h | h | h <;> omega
      have y32 : ld32 C s2.mem (LVA l + 4) = some (nw y) := by
        obtain ⟨t', x', y', b1', b2', b3', hd'⟩ := p3.lv.row (Nat.lt_of_lt_of_le hl x1.ext.nl) (by rw [x1.ext.lvl l hl]; exact hnz)
        rw [x1.ext.lvl l hl] at hd'
        obtain ⟨-, -, rfl⟩ := hd'.inj p3.lv.name (fun p q hp hq => p3.lv.ok.inj p q (Nat.lt_of_lt_of_le (Nat.lt_trans hp hl) x1.ext.nl)
          (Nat.lt_of_lt_of_le (Nat.lt_trans hq hl) x1.ext.nl)) (hd.ext (Nat.le_of_lt hl) x1.ext)
        exact b3'
      refine wp_ev (a := nw y) (by exact y32) ?_
      refine wp_callC (Q' := LiPost C a1 (atI a1 i (a1.lvl y)) s2.dec) hc2 (fun hc => by
        rw [Fd_linst hctx]; exact IH s2.dec a1 y i p3 (Nat.lt_of_lt_of_le (Nat.lt_trans hyl hl) x1.ext.nl) (Nat.lt_of_lt_of_le hi x1.ext.nin) (hf.same hf2) hc) ?_
      rintro w s3 hc3 ⟨hf3, j3, a3, r1, rfl, r3, r4⟩
      rw [atI_ext x1.ext hi, x1.ext.lvl y (Nat.lt_trans hyl hl)] at r1
      have sp3 := addLvl_spec (atI a i (a.lvl y)) sp1.ok
      rw [r1] at sp3
      have x3 : LExt a1 a3 := sp3.ext
      have j3' : j3 < a3.nl := sp3.lt
      have v3 : a3.lvl j3 = atI a i (a.lvl y) := sp3.eq
      have v3' : a3.lvl j = atI a i (a.lvl x) := (x3.ext.lvl j j1).trans v1
      obtain ⟨L', hL', hden, hadd⟩ : ∃ L', L' = atI a i (a.lvl l) ∧ LvDen a3 a3.nl t j j3 L' ∧ addLvl L' a = putLvl a3 L' := by
        have j13 : j < a3.nl := Nat.lt_of_lt_of_le j1 x3.ext.nl
        rcases hd with h | ⟨rfl, -, -, h⟩ | ⟨rfl, -, -, h⟩ | h
        · exact absurd h.1 ht1
        · refine ⟨.max (atI a i (a.lvl x)) (atI a i (a.lvl y)), by unfold atI; rw [h]; rfl, .inr (.inl ⟨rfl, j13, j3', by rw [v3, v3']⟩), ?_⟩
          rw [addLvl, p1]; dsimp only; rw [r1]
        · refine ⟨.imax (atI a i (a.lvl x)) (atI a i (a.lvl y)), by unfold atI; rw [h]; rfl, .inr (.inr (.inl ⟨rfl, j13, j3', by rw [v3, v3']⟩)), ?_⟩
          rw [addLvl, p1]; dsimp only; rw [r1]
        · exact absurd h.1 ht4
      refine wp_popS (wp_callC (Q' := fun w s' => SameF s3.dec.ffi s'.ffi ∧ ∃ j4 a4, putLvl a3 L' = (j4, a4) ∧ w = nw j4 ∧ LvRep C s'.mem a4 ∧
        ∀ q, ¬ LvOwn q → s'.mem q = s3.dec.mem q) hc3 (fun _ => lv_mk_wp (s := s3.dec) hD hX r3.lv (hf.same (hf2.trans hf3)) hden) ?_)
      rintro w s4 hc4 ⟨hf4, j4, a4, z1, rfl, z3, z4⟩
      have sp4 := putLvl_spec sp3.ok (hden.kids (Nat.le_refl _))
      rw [z1] at sp4
      refine wp_pure ⟨hc4, _, j4, rfl, (hf2.trans hf3).trans hf4, j4, a4, ?_, rfl, r3.lvl hD z3 sp4.ext z4, fun q hq =>
        ((z4 q fun c => hq (.inl c)).trans (r4 q hq)).trans (p4 q hq)⟩
      rw [← hL', hadd, z1]

/-- **`linst`** stores the substituted level. -/
theorem linst_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) : ∀ (N : Nat) (s : St σ) a l i,
    Reps C s.mem a → l < a.nl → i < a.nin → DropOk s.ffi relName → s.clock < N →
      wp (Nm.l_linst C (nw l) (nw i)) (LiPost C a (atI a i (a.lvl l)) s) X s
  | 0, _, _, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, _, _, _, _, h, hl, hi, hf, hc => linst_step hctx hD hX (linst_wp hctx hD hX N) h hl hi hf (Nat.le_of_lt_succ hc)

end

end ConPanqueque.Lift.Lvl
#print axioms ConPanqueque.Lift.Lvl.linst_wp
