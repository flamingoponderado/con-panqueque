import ConPanqueque.Lift.Trial.NmIntern

/-!
# Trial: `fe_name_add`, and what the names denote
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat ld32_congr addK ne_of_toNat relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- Once the watched names are interned, the scan does nothing. -/
theorem fe_watch0_wp (hA : DomAll C) {s : St σ} (h0 : s.mem 68719483488 = 0) (id pw : W) {a n : Nat} (ha : a % 8 = 0) (h1 : 2 ^ 30 ≤ a) (h2 : a + 16 ≤ 335007449088) (hn : n < 2 ^ 32) {Q : W → St σ → Prop}
    (hK : ∀ w s', s'.mem = s.mem → s'.ffi = s.ffi → Q w s') : wp (Nm.l_fe_watch C id pw (nw a) (nw n)) Q X s := by
  have ea := nw64 (k := a) (by omega)
  have en := nw64 (k := n) (by omega)
  have e8 : (nw a + 8).toNat = a + 8 := by rw [BitVec.toNat_add, ea, show (8 : W).toNat = 8 from rfl]; omega
  have k8 : (8 : W).toNat = 8 := rfl
  have k16 : (16 : W).toNat = 16 := rfl
  dsimp only [Nm.l_fe_watch, Nm.s_fe_watch]
  refine wp_ite (fun _ => wp_pure (hK _ s rfl rfl)) fun c => ?_
  have c : n ≤ 16 := by have c : ¬ (16 : W).toNat < (nw n).toNat := c; omega
  refine wp_ev (a := s.mem (nw a)) (by show ld64 C s.mem _ = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega))]) ?_
  refine wp_retS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
  · refine wp_ite (fun g => ?_) fun g => ?_
    · have g : n < 8 := by have g : (nw n).toNat < (8 : W).toNat := g; omega
      exact wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun z => absurd (by rw [shl_nat, en]; omega) z
    · refine wp_ite (fun g => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
      have g : 8 < n := by have g : (8 : W).toNat < (nw n).toNat := g; omega
      refine wp_ev (a := s.mem (nw a + 8)) (by show ld64 C s.mem _ = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega))]) ?_
      refine wp_ite (fun g2 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
      have g2 : n < 16 := by have g : (nw n).toNat < (16 : W).toNat := g2; omega
      refine wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun z => absurd ?_ z
      have e3 : (nw n - 8).toNat = n - 8 := by rw [BitVec.toNat_sub, en, k8]; omega
      rw [shl_nat, e3]; omega
  · rintro vs ⟨m1, c1, f1⟩ ⟨m2, f2⟩
    dsimp only at m2 f2
    subst m2 f2
    refine wp_ev (a := (0 : W)) (by show ld64 C s.mem 68719483488 = _; rw [ld64, ite_eq_left (hA _ (by decide) (by decide) (by decide)), h0]) (wp_popS (wp_seqS ?_))
    refine wp_while (fun vs s' => vs.getD 1 0 = 0 ∧ vs.getD 2 0 = 1 ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨rfl, rfl, rfl, rfl⟩
    rintro vs s' ⟨v1, v2, m2, f2⟩
    refine ⟨0, by rw [v1, v2]; rfl, fun _ => wp_pure (hK _ _ m2 f2), fun z => absurd rfl z⟩

/-! ### What the names denote -/

/-- The bytes of a string. -/
def sby (y : String) : List UInt8 := y.toList.flatMap String.utf8EncodeChar

theorem sby_inj {y y' : String} (h : sby y = sby y') : y = y' := by
  have e : ∀ y : String, y.toUTF8.data.toList = sby y := fun y => by rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode]; rfl
  refine String.toByteArray_inj.mp ?_
  rw [← String.toUTF8_eq_toByteArray, ← String.toUTF8_eq_toByteArray]
  exact ByteArray.ext (Array.toList_inj.mp ((e y).trans (h.trans (e y').symm)))

/-- The name with the prefix `p` and the component `c`. -/
def CmpD (p : Name) : Cmpt → Name → Prop
  | .str l, n => ∃ y, l = sby y ∧ n = .str p y
  | .num v, n => n = .num p v

/-- `f` is what the ids below `nn` denote: 1 is the anonymous name, whose component is no string's; 0 is no name (`f` gives it one that no other id has). -/
structure NmD (K : Nat → Nat × Cmpt) (nn : Nat) (f : Nat → Name) : Prop where
  z : f 1 = .anonymous
  k1 : 1 < nn → (K 1).2 = .str [255]
  z0 : ∃ v, f 0 = .num .anonymous v
  ne0 : ∀ i, 1 ≤ i → i < nn → f i ≠ f 0
  st : ∀ i, 2 ≤ i → i < nn → (K i).1 < i ∧ CmpD (f (K i).1) (K i).2 (f i)

theorem CmpD.inj {p p' : Name} {c c' : Cmpt} {n : Name} (h : CmpD p c n) (h' : CmpD p' c' n) : p = p' ∧ c = c' := by
  cases c <;> cases c'
  · obtain ⟨y, rfl, rfl⟩ := h; obtain ⟨y', rfl, e⟩ := h'
    obtain ⟨e1, e2⟩ := Name.str.inj e; exact ⟨e1, by rw [e2]⟩
  · obtain ⟨y, rfl, rfl⟩ := h; exact nomatch h'
  · obtain ⟨y, rfl, e⟩ := h'; exact nomatch (show Name.num _ _ = Name.str _ _ from h.symm.trans e)
  · obtain ⟨e1, e2⟩ := Name.num.inj (h.symm.trans h'); exact ⟨e1, by rw [e2]⟩

theorem CmpD.ne {p : Name} {c : Cmpt} {n : Name} (h : CmpD p c n) : n ≠ .anonymous := by
  cases c with
  | str l => obtain ⟨y, -, rfl⟩ := h; exact nofun
  | num v => rw [show n = _ from h]; exact nofun

/-- The component of the anonymous name's row is no string's. -/
theorem sby_ne (y : String) : ([255] : List UInt8) ≠ sby y := by
  unfold sby
  cases e : y.toList with
  | nil => exact nofun
  | cons c l =>
    intro h
    rw [List.flatMap_cons] at h
    have h0 := congrArg (·[0]?) h
    unfold String.utf8EncodeChar at h0
    have hc : c.val.toNat < 1114112 := by have := c.valid; unfold UInt32.isValidChar Nat.isValidChar at this; omega
    have k : ∀ n : Nat, n < 255 → (some (255 : UInt8)) = some n.toUInt8 → False := fun n hn q => by
      have q := congrArg UInt8.toNat (Option.some.inj q)
      have q : 255 = n % 256 := q
      omega
    simp only at h0
    split at h0
    · refine k c.val.toNat ?_ h0; omega
    · split at h0
      · refine k _ ?_ h0; omega
      · split at h0
        · refine k _ ?_ h0; omega
        · refine k _ ?_ h0; omega

/-- Different ids are different names. -/
theorem NmD.inj {K : Nat → Nat × Cmpt} {nn : Nat} {f : Nat → Name} (h : NmD K nn f) (hd : ∀ i j, 1 ≤ i → i < nn → 1 ≤ j → j < nn → K i = K j → i = j) : ∀ i j, i < nn → j < nn → f i = f j → i = j := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro j hi hj e
    by_cases i0 : i = 0
    · subst i0
      exact Decidable.byContradiction fun c => h.ne0 j (by omega) hj e.symm
    by_cases j0 : j = 0
    · subst j0; exact absurd e (h.ne0 i (by omega) hi)
    by_cases i1 : i = 1
    · subst i1
      exact Decidable.byContradiction fun c => (h.st j (by omega) hj).2.ne (e.symm.trans h.z)
    by_cases j1 : j = 1
    · subst j1; exact absurd (e.trans h.z) (h.st i (by omega) hi).2.ne
    obtain ⟨a1, a2⟩ := h.st i (by omega) hi
    obtain ⟨b1, b2⟩ := h.st j (by omega) hj
    rw [← e] at b2
    obtain ⟨c1, c2⟩ := a2.inj b2
    exact hd i j (by omega) hi (by omega) hj (Prod.ext (ih _ a1 _ (by omega) (by omega) c1) c2)

/-- Fewer names. -/
theorem NmD.less {K K' : Nat → Nat × Cmpt} {nn nn' : Nat} {f : Nat → Name} (h : NmD K' nn' f) (hn : nn ≤ nn') (hK : ∀ i, i < nn → K' i = K i) : NmD K nn f :=
  ⟨h.z, fun c => by have := h.k1 (by omega); rwa [hK 1 c] at this, h.z0, fun i i0 i1 => h.ne0 i i0 (by omega), fun i i0 i1 => by have := h.st i i0 (by omega); rwa [hK i i1] at this⟩

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.fe_watch0_wp
#print axioms ConPanqueque.Lift.Txt.sby_inj
#print axioms ConPanqueque.Lift.Txt.NmD.inj
