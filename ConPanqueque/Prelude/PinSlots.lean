import ConPanqueque.Prelude.Keep
import ConPanqueque.T.Decl.PinDec3

/-! # The pin records' registry slots

After the pin file's parse, its records are the registry entries past the prelude's.  The registry count is
cut back before the fold, but the slots and the records stay in the image: `PinSlots` keeps them through the
count's store and the override pass, and gives the decoding's `RegRd`. -/

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T ConPanqueque.T.Decl ConRon.Arena

/-- The records `ds` at the slots after `base`, each encoded at or above the frontier. -/
def PinSlots (C : Ctx) (F : Nat) (H : List (BitVec 64)) (base : Nat) (ds : List IDeclaration) : Prop :=
  ∀ k (hk : k < ds.length), ∃ o, H[base + 1 + k]? = some (cellA C o) ∧ RecEnc C F H o ds[k]

theorem pinSlots_of_declsRel {C : Ctx} {F rb capD : Nat} {H : List (BitVec 64)} {A B : Array IDeclaration}
    (h : DeclsRel C F rb capD H (A ++ B)) : PinSlots C F H (rb + A.size) B.toList := by
  intro k hk
  obtain ⟨-, -, -, -, h5⟩ := h
  have hk' : A.size + k < (A ++ B).size := by simp at hk ⊢; omega
  obtain ⟨o, ho, hr⟩ := h5 (A.size + k) hk'
  refine ⟨o, by rw [show rb + A.size + 1 + k = rb + 1 + (A.size + k) by omega]; exact ho, ?_⟩
  have e : (A ++ B)[A.size + k]'hk' = B.toList[k] := by
    rw [Array.getElem_append_right (by omega)]; simp
  rw [e] at hr; exact hr

/-- The slots survive any change that keeps them and every cell at or above the frontier. -/
theorem pinSlots_keep {C : Ctx} {F : Nat} {H H' : List (BitVec 64)} {base : Nat} {ds : List IDeclaration}
    (h : PinSlots C F H base ds) (hs : ∀ k, k < ds.length → H'[base + 1 + k]? = H[base + 1 + k]?)
    (hk : KeepsAbove F H H') : PinSlots C F H' base ds := fun k hk' => by
  obtain ⟨o, h1, h2⟩ := h k hk'
  exact ⟨o, by rw [hs k hk']; exact h1, recEnc_keeps h2 hk⟩

theorem regRd_of_pinSlots {C : Ctx} {F : Nat} {H : List (BitVec 64)} {base : Nat} {ds : List IDeclaration}
    (h : PinSlots C F H base ds) : RegRd C H base ds := fun k hk => by
  obtain ⟨o, h1, h2⟩ := h k hk
  refine ⟨o, h1, ?_⟩
  generalize ds[k] = d at h2
  cases d with
  | opaqueDecl cv v =>
    obtain ⟨-, h0, ⟨ol, -, g1, g2, g3, g4, g5⟩, -⟩ := h2
    refine ⟨3, h0, fun _ => ⟨cv, v, ol, rfl, g1, by simpa [Nat.add_assoc] using g2, by simpa [Nat.add_assoc] using g3,
      g4, g5⟩, fun h => absurd rfl h⟩
  | defnDecl cv v hint =>
    obtain ⟨-, h0, -⟩ := h2
    exact ⟨1, h0, fun h => absurd h (by decide), fun _ _ _ e => by cases e⟩
  | thmDecl cv v =>
    obtain ⟨-, h0, -⟩ := h2
    exact ⟨2, h0, fun h => absurd h (by decide), fun _ _ _ e => by cases e⟩
  | indDecl b n =>
    obtain ⟨-, -, h0, -⟩ := h2
    exact ⟨4, h0, fun h => absurd h (by decide), fun _ _ _ e => by cases e⟩
  | axiomDecl cv =>
    obtain ⟨-, h0, -⟩ := h2
    exact ⟨5, h0, fun h => absurd h (by decide), fun _ _ _ e => by cases e⟩
  | quotDecl k cv =>
    obtain ⟨-, h0, -⟩ := h2
    exact ⟨6, h0, fun h => absurd h (by decide), fun _ _ _ e => by cases e⟩

theorem packed_prefix {H H' : List (BitVec 64)} (hp : H <+: H') {j0 : Nat} {bs : List UInt8} (h : Packed H j0 bs) :
    Packed H' j0 bs := fun i hi => by
  obtain ⟨w, hw, hb⟩ := h i hi
  exact ⟨w, get_prefix hw hp, hb⟩

/-- The front end's state survives a grown heap. -/
theorem frontSt_prefix {C : Ctx} {F rb capD jN jL jE cap bufJ : Nat} {b : ByteArray} {pX : PinX}
    {H H' : List (BitVec 64)} {st : ConRon.Arena.Frontend.StateD} (H0 : List (BitVec 64))
    (h : FrontSt (ctxH C H0) F rb capD jN jL jE cap bufJ b pX H st) (hp : H <+: H') :
    FrontSt (ctxH C H') F rb capD jN jL jE cap bufJ b pX H' st := by
  obtain ⟨L, tN, tL, tE, dr, buf, pin⟩ := h
  refine ⟨L, ⟨fun i hi => get_prefix (tN.1 i hi) hp, tN.2⟩, ⟨fun i hi => get_prefix (tL.1 i hi) hp, tL.2⟩,
    ⟨fun i hi => get_prefix (tE.1 i hi) hp, tE.2⟩, ConPanqueque.Front.declsRel_prefix dr hp, ?_,
    ⟨packed_prefix hp pin.1, pin.2⟩⟩
  exact ⟨packed_prefix hp buf.pk, buf.al, Nat.lt_of_lt_of_le buf.len hp.length_le, buf.plat, buf.small⟩

theorem ofNat_add_sub (a b : Nat) : BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem cellA_mul8 (C : Ctx) (rb n : Nat) : cellA C rb + BitVec.ofNat 64 n * (8 : BitVec 64) = cellA C (rb + n) := by
  unfold cellA
  rw [BitVec.add_assoc]
  congr 1
  rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
  congr 1
  omega

end ConPanqueque.Prelude
