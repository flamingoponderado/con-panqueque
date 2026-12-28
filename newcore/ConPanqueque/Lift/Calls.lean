import ConPanqueque.Lift.Hint

/-!
# Lift kit: calls to the runtime in general

Two assumptions, weaker and stronger than `HintOk`:
* `RetOk`: the call returns, the outside world is the same but for the event log, and the array
  has the same length.  Its bytes may be anything, so only what lies outside the array is known to
  be unchanged (`wp_call_any`).  This is `@release` on an area that still holds data.
* `KeepOk`: the array comes back as it was (`wp_call_keep`): `@huge`, `@stat`.

Both buffers must be mapped; a buffer of length 0 may be anywhere.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

def RetOk (f : HolFfiState σ) (name : MlS) : Prop :=
  ∀ st c bs, ∃ nb, f.oracle (.extCall name) st c bs = .ret st nb ∧ nb.length = bs.length

def KeepOk (f : HolFfiState σ) (name : MlS) : Prop :=
  ∀ st c bs, f.oracle (.extCall name) st c bs = .ret st bs

theorem HintOk.ret {f : HolFfiState σ} {name : MlS} (h : HintOk f name) : RetOk f name :=
  fun st c bs => let ⟨nb, h1, h2, _⟩ := h st c bs; ⟨nb, h1, h2⟩

theorem RetOk.same {f f' : HolFfiState σ} {name : MlS} (h : RetOk f name) (s : SameF f f') :
    RetOk f' name := by unfold RetOk; rw [s.1]; exact h

theorem KeepOk.same {f f' : HolFfiState σ} {name : MlS} (h : KeepOk f name) (s : SameF f f') :
    KeepOk f' name := by unfold KeepOk; rw [s.1]; exact h

/-- The `n` bytes at `a` are mapped. -/
def MapB (C : Ctx) (a : W) (n : Nat) : Prop :=
  a.toNat + n < 2 ^ 64 ∧ ∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → C.dom (align8 x) = true

theorem MapB.zero (C : Ctx) (a : W) : MapB C a 0 := ⟨by have := a.isLt; omega, fun _ _ _ => by omega⟩

theorem succ_toNat {a : W} {n : Nat} (h : a.toNat + (n + 1) < 2 ^ 64) : (a + 1).toNat = a.toNat + 1 := by
  have h1 : (1 : W).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1]; omega

theorem MapB.tail {C : Ctx} {a : W} {n : Nat} (h : MapB C a (n + 1)) : MapB C (a + 1) n := by
  have h1 := succ_toNat h.1
  exact ⟨by have := h.1; omega, fun x h2 h3 => h.2 x (by omega) (by omega)⟩

/-- The bytes of an area. -/
def bytesAt (m : W → W) : W → Nat → List (BitVec 8)
  | _, 0 => []
  | a, n + 1 => panGetByteWord8HOL a (m (align8 a)) false :: bytesAt m (a + 1) n

theorem bytesAt_length (m : W → W) : ∀ (n : Nat) (a : W), (bytesAt m a n).length = n
  | 0, _ => rfl
  | n + 1, a => by rw [bytesAt, List.length_cons, bytesAt_length m n]

theorem read_bytes {C : Ctx} {m : W → W} : ∀ (n : Nat) (a : W), MapB C a n →
    readBytearrayWordHOL (byteWidth := 8) a n
      (@panMemLoadByteWord8HOL 64 _ (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false) =
      some (bytesAt m a n)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have hd := h.2 a (Nat.le_refl _) (by omega)
    rw [readBytearrayWordHOL, read_bytes n _ h.tail]
    simp [panMemLoadByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, bytesAt]

/-- Writing bytes changes only the words they lie in. -/
theorem write_any {C : Ctx} {m : W → W} : ∀ (bs : List (BitVec 8)) (a : W), MapB C a bs.length →
    ∃ m', @panWriteBytearrayWord8HOL 64 _ a bs (wrapM m) (Dom C)
        (fun _ => Classical.propDecidable _) false = wrapM m' ∧
      ∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + bs.length → align8 x ≠ c) → m' c = m c
  | [], _, _ => ⟨m, rfl, fun _ _ => rfl⟩
  | b :: bs, a, h => by
    rw [List.length_cons] at h
    have h1 := succ_toNat h.1
    have hd := h.2 a (Nat.le_refl _) (by omega)
    obtain ⟨m', e, ho⟩ := write_any bs _ h.tail
    refine ⟨fun c => if c = align8 a then panSetByteHOL a (BitVec.ofNat 64 b.toNat) (m' (align8 a)) false
      else m' c, ?_, fun c hc => ?_⟩
    · rw [panWriteBytearrayWord8HOL, e]
      simp only [panMemStoreByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, ite_true]
      funext c
      by_cases hc : c = align8 a <;> simp only [hc, ite_true, ite_false, wrapM]
    · rw [List.length_cons] at hc
      have : c ≠ align8 a := fun e => hc a (Nat.le_refl _) (by omega) e.symm
      simp only [this, ite_false]
      exact ho c fun x x1 x2 => hc x (by omega) (by omega)

theorem set_get (a w : W) :
    panSetByteHOL a (BitVec.ofNat 64 (panGetByteWord8HOL a w false).toNat) w false = w := by
  have k : ∀ c P : Nat, c < 2 ^ 64 →
      (c % P + c / P % 256 % 256 * P + c / (P * 256) * (P * 256)) % 2 ^ 64 = c := fun c P hc => by
    have h1 := Nat.div_add_mod c P
    have h2 := Nat.div_add_mod (c / P) 256
    rw [Nat.div_div_eq_div_mul] at h2
    have h3 : c / (P * 256) * (P * 256) = P * (256 * (c / (P * 256))) := by
      rw [Nat.mul_comm, Nat.mul_assoc]
    have h4 : P * (c / P) = P * (256 * (c / (P * 256))) + c / P % 256 * P := by
      conv => lhs; rw [← h2]
      rw [Nat.mul_add, Nat.mul_comm P (c / P % 256)]
    rw [Nat.mod_mod, h3]
    have : c % P + c / P % 256 * P + P * (256 * (c / (P * 256))) = c := by omega
    rw [this, Nat.mod_eq_of_lt hc]
  have hb : (BitVec.ofNat 64 (panGetByteWord8HOL a w false).toNat).toNat =
      w.toNat / 256 ^ (a.toNat % 8) % 256 := by
    have hi : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
    generalize hg : a.toNat % 8 = i at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [panGetByteWord8HOL, hg] <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [setByte_toNat a _ w _ rfl, hb]
  exact k w.toNat _ w.isLt

theorem write_same {C : Ctx} {m : W → W} : ∀ (n : Nat) (a : W), MapB C a n →
    @panWriteBytearrayWord8HOL 64 _ a (bytesAt m a n) (wrapM m) (Dom C)
      (fun _ => Classical.propDecidable _) false = wrapM m
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have hd := h.2 a (Nat.le_refl _) (by omega)
    rw [bytesAt, panWriteBytearrayWord8HOL, write_same n _ h.tail]
    simp only [panMemStoreByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, ite_true, set_get]
    funext c
    by_cases hc : c = align8 a <;> simp only [hc, ite_true, ite_false, wrapM]

/-- **A call whose array may come back with any bytes.** -/
theorem wp_call_any {C : Ctx} {name : MlS} {a1 l1 a l : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hf : RetOk s.ffi name)
    (h1 : MapB C a1 l1.toNat) (h2 : MapB C a l.toNat)
    (h : ∀ m' f', SameF s.ffi f' →
      (∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + l.toNat → align8 x ≠ c) →
        m' c = s.mem c) → wp k Q X { s with mem := m', ffi := f' }) :
    wp (PM.ffi C name a1 l1 a l k) Q X s := by
  have hc : ∃ f' nb, callFFIHOL s.ffi (.extCall name) (bytesAt s.mem a1 l1.toNat)
      (bytesAt s.mem a l.toNat) = .ret f' nb ∧ SameF s.ffi f' ∧ nb.length = l.toNat := by
    obtain ⟨nb, e1, e2⟩ := hf s.ffi.ffiState (bytesAt s.mem a1 l1.toNat) (bytesAt s.mem a l.toNat)
    unfold callFFIHOL
    split
    · exact ⟨_, _, rfl, SameF.refl _, bytesAt_length _ _ _⟩
    · rw [e1]; simp only [e2, ite_true]
      exact ⟨_, _, rfl, ⟨rfl, rfl⟩, e2.trans (bytesAt_length _ _ _)⟩
  obtain ⟨f', nb, e1, e2, e3⟩ := hc
  obtain ⟨m', e4, e5⟩ := write_any (m := s.mem) nb a (by rw [e3]; exact h2)
  have := h m' f' e2 (by rw [← e3]; exact e5)
  unfold wp at this ⊢
  simp only [PM.ffi, read_bytes _ _ h1, read_bytes _ _ h2, e1, e4, unwM_wrapM]
  exact this

/-- **A call that returns its array as it was** changes only the event log. -/
theorem wp_call_keep {C : Ctx} {name : MlS} {a1 l1 a l : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hf : KeepOk s.ffi name)
    (h1 : MapB C a1 l1.toNat) (h2 : MapB C a l.toNat)
    (h : ∀ f', SameF s.ffi f' → wp k Q X { s with ffi := f' }) :
    wp (PM.ffi C name a1 l1 a l k) Q X s := by
  have hc : ∃ f', callFFIHOL s.ffi (.extCall name) (bytesAt s.mem a1 l1.toNat)
      (bytesAt s.mem a l.toNat) = .ret f' (bytesAt s.mem a l.toNat) ∧ SameF s.ffi f' := by
    unfold callFFIHOL
    split
    · exact ⟨_, rfl, SameF.refl _⟩
    · rw [hf s.ffi.ffiState]; simp only [ite_true]
      exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  obtain ⟨f', e1, e2⟩ := hc
  have := h f' e2
  unfold wp at this ⊢
  simp only [PM.ffi, read_bytes _ _ h1, read_bytes _ _ h2, e1, write_same _ _ h2, unwM_wrapM]
  exact this

/-! ### An area that may be dropped -/

/-- Every byte is as it was, or zero. -/
def DropL : List (BitVec 8) → List (BitVec 8) → Prop
  | [], [] => True
  | b :: bs, c :: cs => (c = b ∨ c = 0) ∧ DropL bs cs
  | _, _ => False

theorem DropL.refl : ∀ l, DropL l l
  | [] => trivial
  | _ :: l => ⟨.inl rfl, DropL.refl l⟩

theorem DropL.length : ∀ {l l' : List (BitVec 8)}, DropL l l' → l'.length = l.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.length_cons, List.length_cons, h.2.length]

/-- `@release`: pages of the array may be given back, and then read zero. -/
def DropOk (f : HolFfiState σ) (name : MlS) : Prop :=
  ∀ st c bs, ∃ nb, f.oracle (.extCall name) st c bs = .ret st nb ∧ DropL bs nb

theorem DropOk.same {f f' : HolFfiState σ} {name : MlS} (h : DropOk f name) (s : SameF f f') :
    DropOk f' name := by unfold DropOk; rw [s.1]; exact h

theorem DropL.zero : ∀ {l l' : List (BitVec 8)}, DropL l l' → (∀ b ∈ l, b = 0) → ∀ b ∈ l', b = 0
  | [], [], _, _, _, hb => nomatch hb
  | b :: l, c :: l', h, hz, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases h.1 with e | e
      · rw [e]; exact hz b List.mem_cons_self
      · exact e
    · exact h.2.zero (fun y hy => hz y (List.mem_cons_of_mem _ hy)) x hx

theorem DropOk.hint {f : HolFfiState σ} {name : MlS} (h : DropOk f name) : HintOk f name :=
  fun st c bs => let ⟨nb, h1, h2⟩ := h st c bs; ⟨nb, h1, h2.length, h2.zero⟩

theorem write_drop {C : Ctx} {m : W → W} : ∀ (bs : List (BitVec 8)) (a : W), MapB C a bs.length →
    DropL (bytesAt m a bs.length) bs →
    ∃ m', @panWriteBytearrayWord8HOL 64 _ a bs (wrapM m) (Dom C)
        (fun _ => Classical.propDecidable _) false = wrapM m' ∧ (∀ c, m c = 0 → m' c = 0) ∧
      ∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + bs.length → align8 x ≠ c) → m' c = m c
  | [], _, _, _ => ⟨m, rfl, fun _ h => h, fun _ _ => rfl⟩
  | b :: bs, a, h, hb => by
    rw [List.length_cons] at h hb
    obtain ⟨hb1, hb2⟩ := hb
    have h1 := succ_toNat h.1
    have hd := h.2 a (Nat.le_refl _) (by omega)
    obtain ⟨m', e, hz, ho⟩ := write_drop bs _ h.tail hb2
    refine ⟨fun c => if c = align8 a then panSetByteHOL a (BitVec.ofNat 64 b.toNat) (m' (align8 a)) false
      else m' c, ?_, fun c hc => ?_, fun c hc => ?_⟩
    · rw [panWriteBytearrayWord8HOL, e]
      simp only [panMemStoreByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, ite_true]
      funext c
      by_cases hc : c = align8 a <;> simp only [hc, ite_true, ite_false, wrapM]
    · by_cases e2 : c = align8 a
      · subst e2
        have : b = 0 := by
          rcases hb1 with e3 | e3
          · rw [e3, hc]; exact getZ a
          · exact e3
        simp only [ite_true, this, hz _ hc]; exact setZ a
      · simp only [e2, ite_false]; exact hz c hc
    · rw [List.length_cons] at hc
      have : c ≠ align8 a := fun e => hc a (Nat.le_refl _) (by omega) e.symm
      simp only [this, ite_false]
      exact ho c fun x x1 x2 => hc x (by omega) (by omega)

/-- **An area given back**: a word that was zero is zero, and nothing changes outside. -/
theorem wp_call_drop {C : Ctx} {name : MlS} {a l : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hf : DropOk s.ffi name) (h2 : MapB C a l.toNat)
    (h : ∀ m' f', SameF s.ffi f' → (∀ c, s.mem c = 0 → m' c = 0) →
      (∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + l.toNat → align8 x ≠ c) →
        m' c = s.mem c) → wp k Q X { s with mem := m', ffi := f' }) :
    wp (PM.ffi C name 0 0 a l k) Q X s := by
  have hc : ∃ f' nb, callFFIHOL s.ffi (.extCall name) [] (bytesAt s.mem a l.toNat) = .ret f' nb ∧
      SameF s.ffi f' ∧ DropL (bytesAt s.mem a l.toNat) nb := by
    obtain ⟨nb, e1, e2⟩ := hf s.ffi.ffiState [] (bytesAt s.mem a l.toNat)
    unfold callFFIHOL
    split
    · exact ⟨_, _, rfl, SameF.refl _, DropL.refl _⟩
    · rw [e1]; simp only [e2.length, ite_true]
      exact ⟨_, _, rfl, ⟨rfl, rfl⟩, e2⟩
  obtain ⟨f', nb, e1, e2, e3⟩ := hc
  have hl : nb.length = l.toNat := e3.length.trans (bytesAt_length _ _ _)
  obtain ⟨m', e4, e5, e6⟩ := write_drop (m := s.mem) nb a (by rw [hl]; exact h2) (by rw [hl]; exact e3)
  have := h m' f' e2 e5 (by rw [← hl]; exact e6)
  unfold wp at this ⊢
  have h0 : readBytearrayWordHOL (byteWidth := 8) (0 : W) (0 : W).toNat
      (@panMemLoadByteWord8HOL 64 _ (wrapM s.mem) (Dom C) (fun _ => Classical.propDecidable _) false)
      = some [] := rfl
  simp only [PM.ffi, h0, read_bytes _ _ h2, e1, e4, unwM_wrapM]
  exact this

end ConPanqueque.Lift

#print axioms ConPanqueque.Lift.wp_call_any
#print axioms ConPanqueque.Lift.wp_call_keep
#print axioms ConPanqueque.Lift.wp_call_drop
