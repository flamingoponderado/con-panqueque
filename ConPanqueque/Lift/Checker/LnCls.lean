import ConPanqueque.Lift.Checker.LnU64

/-!
# a run of plain characters

The loop of `fe_name` over the bytes 32 .. 127 without the quote and the backslash, by the table at `FE_CLS`.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche.Json

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

def Plain (b : Nat) : Prop := 32 ≤ b ∧ b < 128 ∧ b ≠ 34 ∧ b ≠ 92

instance (b : Nat) : Decidable (Plain b) := by unfold Plain; infer_instance

/-- The table of the plain characters. -/
def ClsT (C : Ctx) (m : W → W) : Prop := ∀ b, b < 256 → ld8 C m (136366260224 + nw b) = some (if Plain b then 1 else 0)

/-- The condition of the loop. -/
noncomputable abbrev clC (C : Ctx) (vs : List W) (s : St σ) : Option W :=
  ((((ld8 C s.mem (vs.getD 3 0)).bind fun x => some [x]).bind fun xs => some (136366260224 :: xs)).bind (Flapjack.wordOpHOL Flapjack.BinOp.add)).bind (ld8 C s.mem)

theorem clsT_congr {C : Ctx} {m m' : W → W} (h : ClsT C m) (o : ∀ q : W, 136366260224 ≤ q.toNat → q.toNat < 136366260480 → m' q = m q) : ClsT C m' := fun b hb => by
  have e : (136366260224 + nw b : W).toNat = 136366260224 + b := by rw [BitVec.toNat_add, nw64 (by omega), show (136366260224 : W).toNat = 136366260224 from rfl]; omega
  have a := align8_toNat (136366260224 + nw b)
  exact (ld8_congr (o _ (by omega) (by omega))).trans (h b hb)

theorem cls_wp {s : St σ} {p : W} {n z : Nat} (hr : RdOk C p n) (hc : ClsT C s.mem) (hz : Bt s.mem p z = 0) (hzn : z < n) {d : Nat} (hd : d ≤ z) {q : W} (hq : q = p + nw d) (u v w : W) (R : List W) {Q : SR → St σ → Prop}
    (hK : ∀ s' k, s'.mem = s.mem → s'.ffi = s.ffi → (∀ i, i < k → Plain (Bt s.mem p (d + i))) → d + k ≤ z → Q (.norm (u :: v :: w :: (p + nw (d + k)) :: R)) s') :
    wp (PM.while (clC C) (fun x => PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 1)))) (u :: v :: w :: q :: R)) Q X s := by
  subst hq
  refine wp_while (fun vs s' => ∃ k, s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ vs = u :: v :: w :: (p + nw (d + k)) :: R ∧ ∀ i, i < k → Plain (Bt s.mem p (d + i))) ?_ ⟨0, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rintro vs s1 ⟨k, m1, f1, rfl, hk⟩
  have hdz : d + k ≤ z := by
    refine Nat.not_lt.mp fun c => ?_
    have := hk (z - d) (by omega)
    rw [show d + (z - d) = z by omega, hz] at this
    exact absurd this (by decide)
  have h1 : ld8 C s1.mem (p + nw (d + k)) = some (nw (Bt s.mem p (d + k))) := by rw [m1]; exact hr.b rfl (by omega)
  have h2 : clC C (u :: v :: w :: (p + nw (d + k)) :: R) s1 = some (if Plain (Bt s.mem p (d + k)) then 1 else 0) := by
    show ((((ld8 C s1.mem (p + nw (d + k))).bind _).bind _).bind _).bind _ = _
    rw [h1]
    show ld8 C s1.mem (136366260224 + (nw _ + 0)) = _
    rw [show nw (Bt s.mem p (d + k)) + 0 = nw (Bt s.mem p (d + k)) from BitVec.add_zero _, m1]
    exact hc _ (Bt_lt _ _ _)
  refine ⟨_, h2, fun _ => hK s1 k m1 f1 hk hdz, fun c => ?_⟩
  have c : Plain (Bt s.mem p (d + k)) := Decidable.not_not.mp fun h => c (ite_eq_right h)
  refine wp_pure ⟨k + 1, m1, f1, ?_, fun i hi => ?_⟩
  · show u :: v :: w :: (p + nw (d + k) + 1) :: R = _
    rw [show p + nw (d + k) + 1 = p + nw (d + k + 1) from nw_add p _ 1]; rfl
  · by_cases h : i = k
    · subst h; exact c
    · exact hk i (by omega)

/-- The bytes of `y` in UTF-8, `k` of them, stand at `d`. -/
def Utf (B : Nat → Nat) (d k : Nat) (y : String) : Prop := ∃ l, l = y.toList.flatMap String.utf8EncodeChar ∧ l.length = k ∧ Ats B d l

/-- A run of plain characters is a string's contents, and its own encoding. -/
theorem plain_str {B : Nat → Nat} {d : Nat} : ∀ k, (∀ i, i < k → Plain (B (d + i))) →
    ∃ (Y : List UInt8) (cs : List Char), StrChars Y cs ∧ Y.length = k ∧ Ats B d Y ∧ (∀ x ∈ Y, x ≠ 0 ∧ x ≠ 10) ∧ cs.flatMap String.utf8EncodeChar = Y
  | 0, _ => ⟨[], [], .nil, rfl, .nil _ _, (fun _ h => nomatch h), rfl⟩
  | k + 1, h => by
    obtain ⟨Y, cs, a1, a2, a3, a4, a5⟩ := plain_str k fun i hi => h i (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := h k (Nat.lt_succ_self k)
    generalize hb : B (d + k) = b at *
    obtain ⟨c, rfl⟩ := char_ex (v := b) (by omega)
    have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by rw [ConLeche.Model.Utf8Cert.enc, ite_eq_left (by omega)]
    have hc : StrChar [UInt8.ofNat c.toNat] c := by
      rw [← he]
      refine .unescaped (UInt32.le_iff_toNat_le.mpr g1) ?_ ?_
      · rintro rfl; exact g3 rfl
      · rintro rfl; exact g4 rfl
    refine ⟨Y ++ [UInt8.ofNat c.toNat], cs ++ [c], strChars_snoc a1 hc, by rw [List.length_append, a2]; rfl, a3.app' (.one (by rw [u8_nat (by omega)]; exact hb)) (by rw [a2]), ok_app a4 fun x hx => ?_, ?_⟩
    · rw [List.mem_singleton.mp hx]; exact u8_ok (by omega) g1
    · rw [List.flatMap_append, a5]; show _ ++ (_ ++ []) = _; rw [List.append_nil, he]

theorem plain_txt {B : Nat → Nat} {d k : Nat} (h : ∀ i, i < k → Plain (B (d + i))) :
    ∃ (Y : List UInt8) (y : String), StringText (34 :: Y ++ [34]) y ∧ Y.length = k ∧ Ats B d Y ∧ (∀ x ∈ Y, x ≠ 0 ∧ x ≠ 10) ∧ Utf B d k y := by
  obtain ⟨Y, cs, a1, a2, a3, a4, a5⟩ := plain_str k h
  exact ⟨Y, _, .mk a1, a2, a3, a4, Y, by rw [String.toList_ofList]; exact a5.symm, a2, a3⟩

theorem Ats.split {B : Nat → Nat} {e : Nat} {l l' : List UInt8} (h : Ats B e (l ++ l')) : Ats B e l ∧ Ats B (e + l.length) l' := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]
  · rw [Nat.add_assoc, h (l.length + i) (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
    congr 2; omega

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.cls_wp
#print axioms ConPanqueque.Lift.Txt.plain_txt
