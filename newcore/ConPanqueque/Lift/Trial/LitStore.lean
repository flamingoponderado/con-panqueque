import ConPanqueque.Lift.Trial.BigNum
import ConPanqueque.Lift.Trial.BlobNew
import ConPanqueque.NM.L2.Lit

/-!
# Trial: the literals in memory

`putLit`, `litOps`: the services for literals (`LitOps`): a literal has the id it has, or the least unused one of its store.  `LitRep`: the numbers and
the blobs in memory are the literals in use.
-/

namespace ConPanqueque.Lift
/-- What the level store is asked to keep for the front end: the lists of names `nm`, the bound `keep` of the numbers that nodes refer to, and the words `fe` of its own memory. -/
structure SPar where
  nm : Nat → List ConLeche.Name → Prop
  keep : Nat
  /-- what the front end's memory holds, which the engine leaves alone -/
  fe : W → W
instance : CoeFun SPar fun _ => Nat → List ConLeche.Name → Prop := ⟨SPar.nm⟩
end ConPanqueque.Lift

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps)

/-! ### The model's side -/

/-- The new literal `v` at `(k, x)`. -/
def pushLit (a : Atoms) (k x : Nat) (v : Literal) : Atoms :=
  { a with lit := fun k' x' => if k' = k ∧ x' = x then v else a.lit k' x', litR := fun k' x' => (k' = k ∧ x' = x) ∨ a.litR k' x' }

/-- The least unused id of the store `U`. -/
def Least (U : Nat → Prop) (x : Nat) : Prop := 1 ≤ x ∧ ¬ U x ∧ ∀ y, 1 ≤ y → y < x → U y

open Classical in
/-- The literal `v`: where it is, or at the least unused id. -/
noncomputable def putLit (a : Atoms) (k : Nat) (U : Nat → Prop) (v : Literal) : Except NM.L2.Err ((Nat × Nat) × Atoms) :=
  if h : ∃ p : Nat × Nat, a.litR p.1 p.2 ∧ a.lit p.1 p.2 = v then .ok (Classical.choose h, a)
  else if h : ∃ x, Least U x then .ok ((k, Classical.choose h), pushLit a k (Classical.choose h) v)
  else .error .internal

theorem Least.uniq {U : Nat → Prop} {x y : Nat} (h : Least U x) (h' : Least U y) : x = y := by
  rcases Nat.lt_trichotomy x y with c | c | c
  · exact absurd (h'.2.2 x h.1 c) h.2.1
  · exact c
  · exact absurd (h.2.2 y h'.1 c) h'.2.1

theorem pushLit_ok {a : Atoms} {k x : Nat} {v : Literal} (hu : ¬ a.litR k x) (hn : ¬ ∃ p : Nat × Nat, a.litR p.1 p.2 ∧ a.lit p.1 p.2 = v) :
    a.Ext (pushLit a k x v) ∧ (pushLit a k x v).litR k x ∧ (pushLit a k x v).lit k x = v ∧ (a.Inj → (pushLit a k x v).Inj) := by
  have old : ∀ k' x', a.litR k' x' → (pushLit a k x v).lit k' x' = a.lit k' x' := fun k' x' h =>
    ite_eq_right fun e => hu (by rw [← e.1, ← e.2]; exact h)
  have new : (pushLit a k x v).lit k x = v := ite_eq_left ⟨rfl, rfl⟩
  refine ⟨⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, rfl, fun k' x' h => ⟨.inr h, old k' x' h⟩⟩, .inl ⟨rfl, rfl⟩, new,
    fun hI => ⟨hI.lvl, hI.lvls, hI.inst, hI.name, fun k1 x1 k2 x2 h1 h2 e => ?_⟩⟩
  rcases h1 with ⟨rfl, rfl⟩ | h1 <;> rcases h2 with ⟨rfl, rfl⟩ | h2
  · exact ⟨rfl, rfl⟩
  · rw [new, old _ _ h2] at e; exact absurd ⟨(k2, x2), h2, e.symm⟩ hn
  · rw [new, old _ _ h1] at e; exact absurd ⟨(k1, x1), h1, e⟩ hn
  · rw [old _ _ h1, old _ _ h2] at e; exact hI.lit _ _ _ _ h1 h2 e

theorem putLit_ok {a a' : Atoms} {k : Nat} {U : Nat → Prop} {v : Literal} {p : Nat × Nat} (hU : ∀ x, a.litR k x → U x) (h : putLit a k U v = .ok (p, a')) :
    a.Ext a' ∧ a'.litR p.1 p.2 ∧ a'.lit p.1 p.2 = v ∧ (a.Inj → a'.Inj) := by
  unfold putLit at h
  split at h
  · rename_i q
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨h1, h2⟩ := Classical.choose_spec q
    exact ⟨.refl _, h1, h2, id⟩
  · rename_i hn
    split at h
    · rename_i q
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact pushLit_ok (fun c => (Classical.choose_spec q).2.1 (hU _ c)) hn
    · exact nomatch h

theorem putLit_old {a : Atoms} {k k' x : Nat} {U : Nat → Prop} {v : Literal} (hI : a.Inj) (h1 : a.litR k' x) (h2 : a.lit k' x = v) :
    putLit a k U v = .ok ((k', x), a) := by
  unfold putLit
  have q : ∃ p : Nat × Nat, a.litR p.1 p.2 ∧ a.lit p.1 p.2 = v := ⟨(k', x), h1, h2⟩
  rw [dite_eq_left_of_eq_true (eq_true q)]
  obtain ⟨g1, g2⟩ := Classical.choose_spec q
  obtain ⟨e1, e2⟩ := hI.lit _ _ _ _ g1 h1 (g2.trans h2.symm)
  exact congrArg (fun p => Except.ok (p, a)) (Prod.ext e1 e2)

theorem putLit_new {a : Atoms} {k x : Nat} {U : Nat → Prop} {v : Literal} (hn : ∀ k' x', a.litR k' x' → a.lit k' x' ≠ v) (h : Least U x) :
    putLit a k U v = .ok ((k, x), pushLit a k x v) := by
  unfold putLit
  rw [dite_eq_right_of_eq_false (eq_false fun ⟨p, h1, h2⟩ => hn _ _ h1 h2)]
  have q : ∃ x, Least U x := ⟨x, h⟩
  rw [dite_eq_left_of_eq_true (eq_true q), (Classical.choose_spec q).uniq h]

/-- The ids of the blobs. -/
def blobU (a : Atoms) (x : Nat) : Prop := a.litR 4 x ∨ a.litR 5 x

open Classical in
/-- **The services for literals.** -/
noncomputable def litOps : LitOps where
  mkNat a m := putLit a 3 (a.litR 3) (.natVal m)
  zeroList a := if 0 < a.nl ∧ a.lvl 0 = .zero ∧ (∀ i j, i < a.nls → j < a.nls → a.lvls i = a.lvls j → i = j) then .ok (putLvls a [.zero]) else .error .internal
  strBytes a k x := match a.lit k x with
    | .strVal s => putLit a 5 (blobU a) (.byteArrayVal s.toUTF8)
    | _ => .error .internal

theorem litOps_ok : litOps.OK where
  mkNat a a' m k x h := putLit_ok (fun _ h => h) h
  zeroList a a' l h := by
    dsimp only [litOps] at h
    split at h
    · rename_i q
      obtain ⟨q1, q2, q3⟩ := q
      have h := Except.ok.inj h
      unfold putLvls at h
      split at h
      · rename_i j hf
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨h1, h2⟩ := findLvls_some hf
        exact ⟨.refl _, h1, h2, id⟩
      · rename_i hf
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have hno := findLvls_none hf
        have new : (fun j => if j = a.nls then [Level.zero] else a.lvls j) a.nls = [Level.zero] := ite_eq_left rfl
        have old : ∀ i, i < a.nls → (fun j => if j = a.nls then [Level.zero] else a.lvls j) i = a.lvls i := fun i hi => ite_eq_right (by omega)
        refine ⟨⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_succ _, old, Nat.le_refl _, fun _ _ => rfl, rfl, fun _ _ h => ⟨h, rfl⟩⟩, Nat.lt_succ_self _, new,
          fun hI => ⟨hI.lvl, fun i j hi hj e => ?_, hI.inst, hI.name, hI.lit⟩⟩
        have hi : i < a.nls + 1 := hi
        have hj : j < a.nls + 1 := hj
        have e : (fun j => if j = a.nls then [Level.zero] else a.lvls j) i = (fun j => if j = a.nls then [Level.zero] else a.lvls j) j := e
        by_cases c1 : i = a.nls <;> by_cases c2 : j = a.nls
        · omega
        · rw [c1, new, old j (by omega)] at e; exact absurd e.symm (hno j (by omega))
        · rw [c2, new, old i (by omega)] at e; exact absurd e (hno i (by omega))
        · rw [old i (by omega), old j (by omega)] at e; exact q3 i j (by omega) (by omega) e
    · exact nomatch h
  strBytes a a' k x k' x' h := by
    dsimp only [litOps] at h
    split at h
    · rename_i s hs
      obtain ⟨h1, h2, h3, h4⟩ := putLit_ok (fun _ h => .inr h) h
      exact ⟨h1, h2, h4, fun str e => by rw [hs] at e; rw [← Literal.strVal.inj e]; exact h3⟩
    · exact nomatch h

/-! ### In memory -/

/-- The literals in use are the numbers `L` and the blobs `B`. -/
structure LitA (a : Atoms) (N : Nat) (L : Nat → List Nat) (nb : Nat) (F : Nat → Bool) (B : Nat → List Nat) : Prop where
  nat : ∀ x, a.litR 2 x ↔ x < 2 ^ 32
  natV : ∀ x, x < 2 ^ 32 → a.lit 2 x = .natVal x
  big : ∀ x, a.litR 3 x ↔ 1 ≤ x ∧ x < N
  bigV : ∀ x, 1 ≤ x → x < N → a.lit 3 x = .natVal (val (L x))
  str : ∀ x, a.litR 4 x ↔ (1 ≤ x ∧ x < nb) ∧ F x = false
  strV : ∀ x, 1 ≤ x → x < nb → F x = false → ∃ s, a.lit 4 x = .strVal s ∧ B x = s.toList.map Char.toNat
  byt : ∀ x, a.litR 5 x ↔ (1 ≤ x ∧ x < nb) ∧ F x = true
  bytV : ∀ x, 1 ≤ x → x < nb → F x = true → ∃ b, a.lit 5 x = .byteArrayVal b ∧ B x = b.data.toList.map UInt8.toNat
  oth : ∀ k x, a.litR k x → k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5

/-- **The numbers and the blobs in memory**; the nodes refer to numbers below `keep` only. -/
def LitRep (C : Ctx) (keep : Nat) (m : W → W) (a : Atoms) : Prop :=
  ∃ N off L nb P F B e, BigC C m N off L keep ∧ BlobC C m nb P F B e ∧ LitA a N L nb F B

/-- The words of the literals, with the working words of their functions. -/
def LtA (q : W) : Prop := BigOwn q ∨ SOwn q ∨ BlOwn q ∨ (149251162112 ≤ q.toNat ∧ q.toNat < 149253259328) ∨ (149254307840 ≤ q.toNat ∧ q.toNat < 149258502144)

theorem LtA.num {q : W} (h : LtA q) : (68719478032 ≤ q.toNat ∧ q.toNat < 68719478160) ∨ (68719482048 ≤ q.toNat ∧ q.toNat < 68719482112) ∨
    (68719483008 ≤ q.toNat ∧ q.toNat < 68719483072) ∨ q.toNat = 68719483232 ∨ q.toNat = 68719483408 ∨ (126701535232 ≤ q.toNat ∧ q.toNat < 132070244352) ∨
    (138512695296 ≤ q.toNat ∧ q.toNat < 139854905344) ∨ (149251162112 ≤ q.toNat ∧ q.toNat < 149253259328) ∨ (149254307840 ≤ q.toNat ∧ q.toNat < 149258502144) ∨
    (172335562752 ≤ q.toNat ∧ q.toNat < 172603998208) ∨ (176901062656 ≤ q.toNat ∧ q.toNat < 179048546304) ∨ (317827579904 ≤ q.toNat ∧ q.toNat < 317827579904 + 2 ^ 34) ∨ (68719479424 ≤ q.toNat ∧ q.toNat < 68719479440) := by
  rcases h with ((h | h | h | h) | h | h) | h | (h | h | h | h) | h | h
  · omega
  · omega
  · have := ownB h; omega
  · omega
  · omega
  · omega
  · unfold SOwn at h; omega
  · omega
  · omega
  · have := ownL h; omega
  · omega
  · omega
  · omega

/-- The word of the literals' cells that is the front end's. -/
theorem LtA.nhl {q : W} (h : LtA q) : q.toNat ≠ 68719478144 := by
  rcases h with h | h | (h | h | h | h) | h | h
  · have := bigOwn_range h; omega
  · unfold SOwn at h; omega
  all_goals first | omega | (have := ownL h; omega)

theorem LitA.at {a a' : Atoms} {N : Nat} {L : Nat → List Nat} {nb : Nat} {F : Nat → Bool} {B : Nat → List Nat} (h : LitA a N L nb F B) (e1 : a'.lit = a.lit) (e2 : a'.litR = a.litR) :
    LitA a' N L nb F B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  constructor <;> (try rw [e1]) <;> (try rw [e2]) <;> assumption

theorem LitRep.frame {C : Ctx} (hC : Region.Dom C) {keep : Nat} {m m' : W → W} {a a' : Atoms} (h : LitRep C keep m a) (e1 : a'.lit = a.lit) (e2 : a'.litR = a.litR) (e : ∀ q, LtA q → m' q = m q) :
    LitRep C keep m' a' := by
  obtain ⟨N, off, L, nb, P, F, B, t, h1, h2, h3⟩ := h
  exact ⟨N, off, L, nb, P, F, B, t, h1.frame hC fun q hq => e q (.inl hq), h2.frame hC fun q hq => e q (.inr (.inr (.inl hq))), h3.at e1 e2⟩

end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.litOps_ok
#print axioms ConPanqueque.Lift.Lit.LitRep.frame
