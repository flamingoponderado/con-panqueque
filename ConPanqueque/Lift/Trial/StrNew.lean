import ConPanqueque.Lift.Trial.StrBytes

/-!
# Trial: a new string in the literal store
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat slot4 slot4_shift slot4_toNat addK ld32_congr lo32_small)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps LitCfg VRec VOK K rowD internV strBytesM)

variable {σ : Type}

/-- **A new string is what `putLit` gives.** -/
theorem LitA.strs {C : Ctx} {m : W → W} {a : Atoms} {N keep nb e : Nat} {off : Nat → Nat} {L : Nat → List Nat} {P : Nat → Nat} {F : Nat → Bool} {B : Nat → List Nat}
    (h : LitA a N L nb F B) (hB : BigC C m N off L keep) (hL : BlobC C m nb P F B e) {d : String} {s s' : St σ} {w : W} (hs : s.mem = m)
    (hp : BlPost C nb P F B e false (d.toList.map Char.toNat) s w s') :
    ∃ x a' nb' P' F' B' e', putLit a 4 (blobU a) (.strVal d) = .ok ((4, x), a') ∧ w = nw x ∧ x < 2 ^ 32 ∧ a'.litR 4 x ∧ LitA a' N L nb' F' B' ∧ BlobC C s'.mem nb' P' F' B' e' ∧
      (a' = a ∨ ∃ v, a' = pushLit a 4 x v) := by
  subst hs
  have hn0 := hL.n0; have hn1 := hL.n1
  have hI := fun k x k' x' (h1 : a.litR k x) (h2 : a.litR k' x') q => h.inj hB hL h1 h2 q
  obtain ⟨-, -, ⟨j, j0, j1, j2, j3, rfl, j4⟩ | ⟨g1, rfl, g2, e', g3⟩⟩ := hp
  · obtain ⟨d', d1, d2⟩ := h.strV j j0 j1 j2
    have hr := (h.str j).mpr ⟨⟨j0, j1⟩, j2⟩
    have : d' = d := by
      rw [d2] at j3
      exact String.toList_inj.mp (map_toNat_inj j3)
    exact ⟨j, a, nb, P, F, B, e, putLit_old' hI hr (by rw [d1, this]), rfl, by omega, hr, h, j4, .inl rfl⟩
  · have hU : Least (blobU a) nb := ⟨hn0, fun c => by
      rcases c with c | c
      · have := ((h.str _).mp c).1; omega
      · have := ((h.byt _).mp c).1; omega, fun y y0 y1 => by
      cases c : F y with
      | true => exact .inr ((h.byt y).mpr ⟨⟨y0, y1⟩, c⟩)
      | false => exact .inl ((h.str y).mpr ⟨⟨y0, y1⟩, c⟩)⟩
    have hno : ∀ k' x', a.litR k' x' → a.lit k' x' ≠ .strVal d := fun k' x' c1 c2 => by
      rcases h.oth _ _ c1 with rfl | rfl | rfl | rfl
      · rw [h.natV _ ((h.nat _).mp c1)] at c2; exact nomatch c2
      · have := (h.big _).mp c1; rw [h.bigV _ this.1 this.2] at c2; exact nomatch c2
      · obtain ⟨q1, q2⟩ := (h.str _).mp c1
        obtain ⟨z, z1, z2⟩ := h.strV _ q1.1 q1.2 q2
        rw [z1] at c2
        obtain rfl := Literal.strVal.inj c2
        exact g1 x' q1.1 q1.2 ⟨q2, z2⟩
      · obtain ⟨q1, q2⟩ := (h.byt _).mp c1
        obtain ⟨z, z1, -⟩ := h.bytV _ q1.1 q1.2 q2
        rw [z1] at c2; exact nomatch c2
    refine ⟨nb, _, nb + 1, _, _, _, e', putLit_new hno hU, rfl, by omega, .inl ⟨rfl, rfl⟩, ?_, g3, .inr ⟨_, rfl⟩⟩
    have old : ∀ k' x', ¬ (k' = 4 ∧ x' = nb) → (pushLit a 4 nb (.strVal d)).lit k' x' = a.lit k' x' ∧ ((pushLit a 4 nb (.strVal d)).litR k' x' ↔ a.litR k' x') := fun k' x' q =>
      ⟨ite_eq_right q, ⟨fun c => c.resolve_left q, .inr⟩⟩
    have new : (pushLit a 4 nb (.strVal d)).lit 4 nb = .strVal d := ite_eq_left ⟨rfl, rfl⟩
    constructor
    · exact fun x => (old 2 x (by omega)).2.trans (h.nat x)
    · exact fun x hx => (old 2 x (by omega)).1.trans (h.natV x hx)
    · exact fun x => (old 3 x (by omega)).2.trans (h.big x)
    · exact fun x h1 h2 => (old 3 x (by omega)).1.trans (h.bigV x h1 h2)
    · intro x
      by_cases c : x = nb
      · subst c; rw [ite_eq_left rfl]; exact ⟨fun _ => ⟨by omega, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩
      · rw [(old 4 x (by omega)).2, h.str, ite_eq_right c]; exact ⟨fun ⟨q, q'⟩ => ⟨by omega, q'⟩, fun ⟨q, q'⟩ => ⟨by omega, q'⟩⟩
    · intro x h1 h2 h3
      by_cases c : x = nb
      · subst c; exact ⟨d, new, ite_eq_left rfl⟩
      · rw [ite_eq_right c] at h3 ⊢
        rw [(old 4 x (by omega)).1]; exact h.strV x h1 (by omega) h3
    · intro x
      rw [(old 5 x (by omega)).2, h.byt]
      by_cases c : x = nb
      · subst c; simp
      · rw [ite_eq_right c]; exact ⟨fun ⟨q, q'⟩ => ⟨by omega, q'⟩, fun ⟨q, q'⟩ => ⟨by omega, q'⟩⟩
    · intro x h1 h2 h3
      by_cases c : x = nb
      · subst c; rw [ite_eq_left rfl] at h3; exact nomatch h3
      · rw [ite_eq_right c] at h3 ⊢
        rw [(old 5 x (by omega)).1]; exact h.bytV x h1 (by omega) h3
    · intro k' x' c
      rcases c with ⟨rfl, -⟩ | c
      · exact .inr (.inr (.inl rfl))
      · exact h.oth k' x' c

end ConPanqueque.Lift.Lit

#print axioms ConPanqueque.Lift.Lit.LitA.strs
