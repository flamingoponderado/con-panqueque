import ConPanqueque.Lift.Trial.OfI
import ConPanqueque.Lift.Trial.NmAdd
import ConPanqueque.NM.Blk.PosRun

/-!
# Trial: the block checker's tables between two records

**`Ex3`**: what the driver's invariant keeps for the inductive blocks: the memo tables of the rewriters (`T_IX`, `T_IX2`), the block's small map (`T_IMEM`), the recorded blocks of the stored families (`AlsR`), the rows of the names.
**`Tx0`**: the tables at the start.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front ConPanqueque.Lift.Nd

variable {C : Ctx} {nn e : Nat} {K : Nat → Nat × Cmpt}

/-- **The rows and the bytes of the names** `1 .. nn - 1`. -/
structure NmQ (m : W → W) (nn : Nat) (K : Nat → Nat × Cmpt) (A : Nat → Nat) (e : Nat) : Prop where
  n1 : nn ≤ 2 ^ 27
  e2 : e ≤ 119185342464
  w0 : ∀ i, 1 ≤ i → i < nn → m (nmr i) = nmW0 (K i).1 (K i).2
  w1 : ∀ i, 1 ≤ i → i < nn → m (nmr i + 8) &&& 281474976710655 = nw (A i)
  pr : ∀ i, 1 ≤ i → i < nn → (K i).1 < i
  at_ : ∀ i, 1 ≤ i → i < nn → CmpAt m e (A i) (K i).2
  al : ∀ i, 1 ≤ i → i < nn → ∀ l, (K i).2 = .str l → A i % 8 = 0

theorem NmT.rows {m : W → W} {A : Nat → Nat} (h : NmT C m nn K A e) : NmQ m nn K A e := ⟨h.n1, h.e2, h.w0, h.w1, h.pr, h.at_, h.al⟩

theorem NmQ.frame {m m' : W → W} {A : Nat → Nat} (h : NmQ m nn K A e) (o : ∀ q : W, 115964116992 ≤ q.toNat → q.toNat < 119185342464 → m' q = m q) : NmQ m' nn K A e := by
  have h1 := h.n1; have h2 := h.e2
  refine ⟨h1, h2, fun i i0 i1 => ?_, fun i i0 i1 => ?_, h.pr, fun i i0 i1 => (h.at_ i i0 i1).move (Nat.le_refl _) h2 fun q q1 q2 => o q (by omega) (by omega), h.al⟩
  · have := nmr_nat (i := i) (by omega); exact (o _ (by omega) (by omega)).trans (h.w0 i i0 i1)
  · have := nmr_nat (i := i) (by omega); rw [o _ (by omega) (by omega)]; exact h.w1 i i0 i1

end ConPanqueque.Lift.Txt

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.Blk (mates)

/-- The block's small map, `T_IMEM`. -/
def imT : T64.Tb := ⟨68719482560, 227098492928, 22⟩

theorem imLay {C : Ctx} (hD : DomAll C) : T64.Lay C imT.d imT.p imT.cap := by
  have a1 : (68719482560 : W).toNat = 68719482560 := rfl
  have a2 : (227098492928 : W).toNat = 227098492928 := rfl
  exact (⟨by decide, by decide, by rw [a2]; decide, fun a b1 b2 b3 => hD a b1 (by omega) (by omega), by decide, by rw [a1]; decide, fun a b1 b2 b3 => hD a b1 (by omega) (by omega), by unfold Memo.Apart; omega⟩ : T64.Lay C 68719482560 227098492928 22)

theorem ownIm {q : W} (h : T64.Own imT.d imT.p imT.cap q) : (68719482560 ≤ q.toNat ∧ q.toNat < 68719482624) ∨ (227098492928 ≤ q.toNat ∧ q.toNat < 227232710656) := by
  have a1 : (68719482560 : W).toNat = 68719482560 := rfl
  have a2 : (227098492928 : W).toNat = 227098492928 := rfl
  unfold T64.Own imT at h; dsimp only at h; omega

/-- The map of the recorded blocks. -/
def iaT : T64.Tb := ⟨68719482688, 227769581568, 22⟩

theorem iaLay {C : Ctx} (hD : DomAll C) : T64.Lay C iaT.d iaT.p iaT.cap := by
  have a1 : (68719482688 : W).toNat = 68719482688 := rfl
  have a2 : (227769581568 : W).toNat = 227769581568 := rfl
  exact (⟨by decide, by decide, by rw [a2]; decide, fun a b1 b2 b3 => hD a b1 (by omega) (by omega), by decide, by rw [a1]; decide, fun a b1 b2 b3 => hD a b1 (by omega) (by omega), by unfold Memo.Apart; omega⟩ : T64.Lay C 68719482688 227769581568 22)

theorem ownIa {q : W} (h : T64.Own iaT.d iaT.p iaT.cap q) : (68719482688 ≤ q.toNat ∧ q.toNat < 68719482752) ∨ (227769581568 ≤ q.toNat ∧ q.toNat < 227903799296) := by
  have a1 : (68719482688 : W).toNat = 68719482688 := rfl
  have a2 : (227769581568 : W).toNat = 227769581568 := rfl
  unfold T64.Own iaT at h; dsimp only at h; omega

/-- The words of the recorded blocks: the map, the count, the pool. -/
def IaW (q : W) : Prop := T64.Own iaT.d iaT.p iaT.cap q ∨ q = 68719478624 ∨ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)

/-- The word `o` of the pool of the lists. -/
def iaA (o : Nat) : W := 293399953408 + nw o <<< (2 : Nat)

theorem iaA_nat {o : Nat} (h : o < 2 ^ 26) : (iaA o).toNat = 293399953408 + 4 * o := by
  unfold iaA
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (293399953408 : W).toNat = 293399953408 from rfl]; omega

/-- **The entry `v` records the list `l`** of the family `J`; `al` words of the pool are in use. -/
def AllR (C : Ctx) (m : W → W) (f : Nat → Name) (al : Nat) (v : W) (J : Name) (l : List Name) : Prop :=
  (v = 0 ∧ mates J l = []) ∨ (v ≠ 0 ∧ ∃ o : Nat, v = nw o ∧ o + l.length + 1 ≤ al ∧ ld32 C m (iaA o) = some (nw l.length) ∧
    ∀ j (h : j < l.length), ∃ i, ld32 C m (iaA (o + 1 + j)) = some (nw i) ∧ i < 2 ^ 27 ∧ f i = l[j])

/-- **The recorded blocks of the stored families**, `f` the names; a name that is no family's has none. -/
def AlsR (C : Ctx) (m : W → W) (f : Nat → Name) (env : Env) : Prop := ∃ (g : W → W) (al : Nat), m 68719478624 = nw al ∧ al ≤ 2 ^ 26 ∧ T64.Map64 C m iaT.d iaT.p iaT.cap g ∧
  (∀ j, j < 2 ^ 27 → (∀ cv caps, env.find? (f j) ≠ some (.indInfo cv caps)) → g (nw j) = 0) ∧ ∀ j cv caps, j < 2 ^ 27 → env.find? (f j) = some (.indInfo cv caps) → AllR C m f al (g (nw j)) (f j) caps.all ∧ j ≠ 0

theorem mates_one (a : Name) : mates a [a] = [] := by simp [mates, List.eraseDups_cons]

theorem AllR.keep {m m' : W → W} {f : Nat → Name} {al al' : Nat} {v : W} {J : Name} {l : List Name} (h : AllR C m f al v J l) (ha : al ≤ al') (_h26 : al ≤ 2 ^ 26) (e : ∀ o, o < al → ld32 C m' (iaA o) = ld32 C m (iaA o)) : AllR C m' f al' v J l := by
  refine h.imp id fun ⟨v0, o, k1, k2, k3, k4⟩ => ⟨v0, o, k1, by omega, (e o (by omega)).trans k3, fun j hj => ?_⟩
  obtain ⟨i, i1, i2⟩ := k4 j hj
  exact ⟨i, (e _ (by omega)).trans i1, i2⟩

/-- While the pool is empty nothing is recorded. -/
theorem AlsR.zero {C : Ctx} {m : W → W} {f : Nat → Name} {env : Env} {g : W → W} (h0 : ∀ j, j < 2 ^ 27 → (∀ cv caps, env.find? (f j) ≠ some (.indInfo cv caps)) → g (nw j) = 0)
    (h4 : ∀ j cv caps, j < 2 ^ 27 → env.find? (f j) = some (.indInfo cv caps) → AllR C m f 0 (g (nw j)) (f j) caps.all ∧ j ≠ 0) (j : Nat) (hj : j < 2 ^ 27) : g (nw j) = 0 := by
  by_cases c : ∃ cv caps, env.find? (f j) = some (.indInfo cv caps)
  · obtain ⟨cv, caps, c⟩ := c
    rcases (h4 j cv caps hj c).1 with ⟨v, -⟩ | ⟨-, o, -, k, -⟩
    · exact v
    · omega
  · exact h0 j hj fun cv caps e => c ⟨cv, caps, e⟩

/-- Storing a constant that is no family, or a family whose list says nothing. -/
theorem AlsR.cons {C : Ctx} {m : W → W} {f : Nat → Name} {env : Env} (h : AlsR C m f env) {ci : ConstantInfo} (hfr : env.find? ci.name = none) (hci : ∀ cv caps, ci = .indInfo cv caps → mates cv.name caps.all = [] ∧ f 0 ≠ cv.name) : AlsR C m f (env.consC ci) := by
  obtain ⟨g, al, h1, h2, h3, h0, h4⟩ := h
  have fnd : ∀ n, (env.consC ci).find? n = if ci.name = n then some ci else env.find? n := fun n => Env.find?_cons
  refine ⟨g, al, h1, h2, h3, fun j hj hn => h0 j hj fun cv caps e => ?_, fun j cv caps hj hf => ?_⟩
  · refine hn cv caps ((fnd _).trans ?_)
    rw [ite_eq_right]
    · exact e
    · intro x; rw [← x, hfr] at e; exact nomatch e
  · rw [fnd] at hf
    split at hf
    · rename_i x
      obtain rfl := Option.some.inj hf
      have z : g (nw j) = 0 := h0 j hj fun cv' caps' e => by rw [← x, hfr] at e; exact nomatch e
      have x : cv.name = f j := x
      exact ⟨.inl ⟨z, by rw [← x]; exact (hci _ _ rfl).1⟩, fun e => (hci _ _ rfl).2 (by rw [x, e])⟩
    · exact h4 j cv caps hj hf

theorem AlsR.move {m m' : W → W} {f : Nat → Name} {env : Env} (h : AlsR C m f env) (hD : DomAll C) (e : ∀ q, IaW q → m' q = m q) : AlsR C m' f env := by
  obtain ⟨g, al, h1, h2, h3, h0, h4⟩ := h
  refine ⟨g, al, (e _ (.inr (.inl rfl))).trans h1, h2, h3.frame (iaLay hD) fun a ha => e a (.inl ha), h0, fun j cv caps hj hf => ⟨(h4 j cv caps hj hf).1.keep (Nat.le_refl _) h2 fun o ho => ?_, (h4 j cv caps hj hf).2⟩⟩
  have := iaA_nat (o := o) (by omega)
  have := align8_toNat (iaA o)
  exact ld32_congr (by omega) (e _ (.inr (.inr (by omega))))

/-- The words of the tables that a block needs, and of the names. -/
def ExW (q : W) : Prop := (68719482496 ≤ q.toNat ∧ q.toNat < 68719482752) ∨ (226561622016 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ q.toNat = 68719478624 ∨ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864) ∨
  (115964116992 ≤ q.toNat ∧ q.toNat < 119185342464)

theorem layIx {C : Ctx} (hD : DomAll C) : T64.Lay C 68719482496 226561622016 24 := by
  have a1 : (68719482496 : W).toNat = 68719482496 := rfl
  have a2 : (226561622016 : W).toNat = 226561622016 := rfl
  exact ⟨by omega, by omega, by omega, fun a x1 x2 x3 => hD a x1 (by omega) (by omega), by omega, by omega, fun a x1 x2 x3 => hD a x1 (by omega) (by omega), by unfold Apart; omega⟩

theorem layIx2 {C : Ctx} (hD : DomAll C) : T64.Lay C 68719482624 227232710656 24 := by
  have a1 : (68719482624 : W).toNat = 68719482624 := rfl
  have a2 : (227232710656 : W).toNat = 227232710656 := rfl
  exact ⟨by omega, by omega, by omega, fun a x1 x2 x3 => hD a x1 (by omega) (by omega), by omega, by omega, fun a x1 x2 x3 => hD a x1 (by omega) (by omega), by unfold Apart; omega⟩

theorem ownIx {q : W} (h : T64.Own 68719482496 226561622016 24 q) : (68719482496 ≤ q.toNat ∧ q.toNat < 68719482560) ∨ (226561622016 ≤ q.toNat ∧ q.toNat < 227098492928) := by
  unfold T64.Own at h
  have a1 : (68719482496 : W).toNat = 68719482496 := rfl
  have a2 : (226561622016 : W).toNat = 226561622016 := rfl
  omega

theorem ownIx2 {q : W} (h : T64.Own 68719482624 227232710656 24 q) : (68719482624 ≤ q.toNat ∧ q.toNat < 68719482688) ∨ (227232710656 ≤ q.toNat ∧ q.toNat < 227769581568) := by
  unfold T64.Own at h
  have a1 : (68719482624 : W).toNat = 68719482624 := rfl
  have a2 : (227232710656 : W).toNat = 227232710656 := rfl
  omega

theorem IaW.ex {q : W} (h : IaW q) : ExW q := by
  rcases h with h | rfl | h
  · have := ownIa h; unfold ExW; omega
  · unfold ExW; decide
  · unfold ExW; omega

/-- **The tables of the blocks, between two records.** -/
structure Ex3 (C : Ctx) (env : Env) (f : Nat → Name) (nnm : Nat) (m : W → W) : Prop where
  ix : ∃ g, T64.Map64 C m 68719482496 226561622016 24 g
  ix2 : ∃ g, T64.Map64 C m 68719482624 227232710656 24 g
  im : ∃ g, T64.Map64 C m imT.d imT.p imT.cap g
  al : AlsR C m f env
  nt : ∃ K A e, Txt.NmQ m nnm K A e ∧ Txt.NmD K nnm f
  inj : ∀ i j, f i = f j → i = j

theorem Ex3.keep {C : Ctx} (hD : DomAll C) {env : Env} {f : Nat → Name} {nnm : Nat} {m m' : W → W} (h : Ex3 C env f nnm m) (o : ∀ q, ExW q → m' q = m q) : Ex3 C env f nnm m' :=
  ⟨h.ix.imp fun _ q => q.frame (layIx hD) fun q hq => o q (by have := ownIx hq; unfold ExW; omega), h.ix2.imp fun _ q => q.frame (layIx2 hD) fun q hq => o q (by have := ownIx2 hq; unfold ExW; omega),
    h.im.imp fun _ q => q.frame (imLay hD) fun q hq => o q (by have := ownIm hq; unfold ExW; omega), h.al.move hD fun q hq => o q hq.ex,
    by obtain ⟨K, A, e, h1, h2⟩ := h.nt; exact ⟨K, A, e, h1.frame fun q q1 q2 => o q (by unfold ExW; omega), h2⟩, h.inj⟩

/-- A constant is stored that is no family, or a family whose list says nothing. -/
theorem Ex3.cons {C : Ctx} {env : Env} {f : Nat → Name} {nnm : Nat} {m : W → W} (h : Ex3 C env f nnm m) {ci : ConstantInfo} (hfr : env.find? ci.name = none) (hci : ∀ cv caps, ci = .indInfo cv caps → caps.all = [] ∧ ∀ v, cv.name ≠ .num .anonymous v) : Ex3 C (env.consC ci) f nnm m :=
  ⟨h.ix, h.ix2, h.im, h.al.cons hfr fun cv caps e => ⟨by rw [(hci cv caps e).1]; rfl, by obtain ⟨_, _, _, -, d⟩ := h.nt; obtain ⟨v, hv⟩ := d.z0; rw [hv]; exact Ne.symm ((hci cv caps e).2 v)⟩, h.nt, h.inj⟩

/-- **The tables at the start.** -/
structure Tx0 (C : Ctx) (m : W → W) : Prop where
  ix : ∃ g, T64.Map64 C m 68719482496 226561622016 24 g
  ix2 : ∃ g, T64.Map64 C m 68719482624 227232710656 24 g
  im : ∃ g, T64.Map64 C m imT.d imT.p imT.cap g
  ia : T64.Map64 C m iaT.d iaT.p iaT.cap fun _ => 0
  al : m 68719478624 = 0

/-- The words of the tables. -/
def TxQ (q : W) : Prop := (68719482496 ≤ q.toNat ∧ q.toNat < 68719482752) ∨ (226561622016 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ q.toNat = 68719478624

theorem Tx0.keep {C : Ctx} (hD : DomAll C) {m m' : W → W} (h : Tx0 C m) (o : ∀ q, TxQ q → m' q = m q) : Tx0 C m' :=
  ⟨h.ix.imp fun _ q => q.frame (layIx hD) fun q hq => o q (by have := ownIx hq; unfold TxQ; omega), h.ix2.imp fun _ q => q.frame (layIx2 hD) fun q hq => o q (by have := ownIx2 hq; unfold TxQ; omega),
    h.im.imp fun _ q => q.frame (imLay hD) fun q hq => o q (by have := ownIm hq; unfold TxQ; omega), h.ia.frame (iaLay hD) fun q hq => o q (by have := ownIa hq; unfold TxQ; omega), (o _ (by unfold TxQ; decide)).trans h.al⟩

/-- Nothing is stored yet. -/
theorem Tx0.ex {C : Ctx} {f : Nat → Name} {nnm : Nat} {m : W → W} (h : Tx0 C m) (hn : ∃ K A e, Txt.NmQ m nnm K A e ∧ Txt.NmD K nnm f) (hi : ∀ i j, f i = f j → i = j) : Ex3 C Env.empty f nnm m :=
  ⟨h.ix, h.ix2, h.im, ⟨_, 0, h.al, by decide, h.ia, fun _ _ _ => rfl, fun j cv caps _ e => nomatch (show (none : Option ConstantInfo) = some (.indInfo cv caps) from e)⟩, hn, hi⟩
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.Ex3.keep
#print axioms ConPanqueque.Lift.Front.Ex3.cons
#print axioms ConPanqueque.Lift.Front.Tx0.ex
