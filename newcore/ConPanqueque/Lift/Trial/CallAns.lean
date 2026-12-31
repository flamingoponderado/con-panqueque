import ConPanqueque.Lift.Calls

/-!
# A call with a known answer

`FstOk`: the first word of the array comes back as a given byte.  `AnsOk`: it is a function of what the first word was, and the process is ended if the second word is not a certain one (`claim`: whether a position is this process's own, by the position; the second word is
the number of positions, which the runtime knows).  `wp_call_fst`, `wp_call_ans`: the word in the
memory after the call.  `TwoOk`: the process is ended unless the two words of the array are as the other
side wants them (`agree`, `spawn`); `wp_call_two`: after such a call they were.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact

variable {σ : Type}

/-- The call leaves the world alone, and the first word of the array is `b` when it returns. -/
def FstOk (b : BitVec 8) (f : HolFfiState σ) (name : MlS) : Prop :=
  ∀ st c bs, 8 ≤ bs.length → ∃ nb : List (BitVec 8), f.oracle (.extCall name) st c bs = .ret st ([b, 0, 0, 0, 0, 0, 0, 0] ++ nb) ∧ nb.length + 8 = bs.length

theorem FstOk.same {b : BitVec 8} {f f' : HolFfiState σ} {name : MlS} (h : FstOk b f name) (s : SameF f f') : FstOk b f' name := by unfold FstOk; rw [s.1]; exact h

/-- The bytes of a word. -/
def leB (w : W) : List (BitVec 8) := bytesAt (fun _ => w) 0 8

/-- **The answers to two words `w` and `v`**: if `v` is `N`, the call leaves the world alone and the first word is `ans w` when it returns; else it does not return. -/
def AnsOk (ans : W → BitVec 8) (N : W) (f : HolFfiState σ) (name : MlS) : Prop :=
  ∀ st c bs w v, bs.length = 16 → bs.take 8 = leB w → bs.drop 8 = leB v →
    (v = N → ∃ nb : List (BitVec 8), f.oracle (.extCall name) st c bs = .ret st ([ans w, 0, 0, 0, 0, 0, 0, 0] ++ nb) ∧ nb.length + 8 = bs.length) ∧ (v ≠ N → ∃ o, f.oracle (.extCall name) st c bs = .final o)

theorem AnsOk.same {ans : W → BitVec 8} {N : W} {f f' : HolFfiState σ} {name : MlS} (h : AnsOk ans N f name) (s : f'.oracle = f.oracle) : AnsOk ans N f' name := by unfold AnsOk; rw [s]; exact h

theorem bytesAt_drop (m : W → W) (n : Nat) : ∀ (k : Nat) (a : W), (bytesAt m a (k + n)).drop k = bytesAt m (a + BitVec.ofNat 64 k) n
  | 0, a => by rw [List.drop_zero, Nat.zero_add, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  | k + 1, a => by
    rw [show k + 1 + n = (k + n) + 1 by omega, bytesAt, List.drop_succ_cons, bytesAt_drop m n k]
    exact congrArg (bytesAt m · n) (by rw [BitVec.add_assoc]; congr 1; rw [Nat.add_comm k 1, BitVec.ofNat_add]; rfl)

theorem bytesAt_take (m : W → W) (n : Nat) : ∀ (k : Nat) (a : W), (bytesAt m a (k + n)).take k = bytesAt m a k
  | 0, _ => by rw [List.take_zero]; rfl
  | k + 1, a => by rw [show k + 1 + n = (k + n) + 1 by omega, bytesAt, List.take_succ_cons, bytesAt_take m n k, bytesAt]

theorem bytesAt_word {m : W → W} {w : W} : ∀ (n : Nat) (a b : W), a.toNat % 8 = b.toNat % 8 → a.toNat % 8 + n ≤ 8 → (0 < n → m (align8 a) = w) → bytesAt m a n = bytesAt (fun _ => w) b n
  | 0, _, _, _, _, _ => rfl
  | n + 1, a, b, h1, h2, h3 => by
    have e1 : panGetByteWord8HOL a w false = panGetByteWord8HOL b w false := by
      simp only [panGetByteWord8HOL, h1, show (64 / 8 : Nat) = 8 from rfl]
    rw [bytesAt, bytesAt, h3 (Nat.succ_pos _), e1]
    refine congrArg _ ?_
    cases n with
    | zero => rfl
    | succ n =>
      have a1 : (a + 1).toNat = a.toNat + 1 := by rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega
      have b1 : (b + 1).toNat = b.toNat + 1 := by rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega
      refine bytesAt_word (n + 1) _ _ (by omega) (by omega) fun _ => ?_
      rw [← h3 (Nat.succ_pos _)]
      exact congrArg m (by unfold align8; rw [a1]; congr 1; omega)

theorem take_word {m : W → W} {a : W} {n : Nat} (ha : a.toNat % 8 = 0) (hn : 8 ≤ n) : (bytesAt m a n).take 8 = leB (m a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [bytesAt_take]
  refine bytesAt_word 8 a 0 (by rw [ha]; rfl) (by omega) fun _ => congrArg m (BitVec.eq_of_toNat_eq ?_)
  show (BitVec.ofNat 64 (a.toNat / 8 * 8)).toNat = _
  rw [BitVec.toNat_ofNat]; have := a.isLt; omega

theorem drop_word {m : W → W} {a : W} (ha : a.toNat % 8 = 0) (hb : a.toNat + 16 < 2 ^ 64) : (bytesAt m a 16).drop 8 = leB (m (a + 8)) := by
  rw [show 16 = 8 + 8 from rfl, bytesAt_drop]
  have e : (a + BitVec.ofNat 64 8).toNat = a.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine bytesAt_word 8 _ 0 (by rw [e]; simp; omega) (by omega) fun _ => congrArg m (BitVec.eq_of_toNat_eq ?_)
  show (BitVec.ofNat 64 ((a + BitVec.ofNat 64 8).toNat / 8 * 8)).toNat = (a + BitVec.ofNat 64 8).toNat
  rw [e, BitVec.toNat_ofNat]; omega

/-- One byte in front of an array that has been written. -/
theorem write_cons {C : Ctx} {m m' : W → W} {b : BitVec 8} {bs : List (BitVec 8)} {a : W} (hd : C.dom (align8 a) = true)
    (e : @panWriteBytearrayWord8HOL 64 _ (a + 1) bs (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false = wrapM m') :
    @panWriteBytearrayWord8HOL 64 _ a (b :: bs) (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false =
      wrapM (upd1 m' (align8 a) (panSetByteHOL a (BitVec.ofNat 64 b.toNat) (m' (align8 a)) false)) := by
  rw [panWriteBytearrayWord8HOL, e]
  simp only [panMemStoreByteWord8HOL, panByteAlign_eq, wrapM, Dom, hd, ite_true]
  funext c
  by_cases hc : c = align8 a <;> simp only [hc, ite_true, ite_false, wrapM, upd1]

/-- A byte below the ones that are 0 already. -/
theorem set_zero {a w : W} {i : Nat} (hi : i < 8) (ha : a.toNat % 8 = i) (hw : w.toNat < 256 ^ (i + 1)) : (panSetByteHOL a (BitVec.ofNat 64 (0 : BitVec 8).toNat) w false).toNat < 256 ^ i := by
  rw [setByte_toNat a _ w i ha]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have z : (BitVec.ofNat 64 (0 : BitVec 8).toNat).toNat = 0 := rfl
  rw [z]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hw ⊢ <;> omega

theorem set_fst {a w : W} {b : BitVec 8} (ha : a.toNat % 8 = 0) (hw : w.toNat < 256) : panSetByteHOL a (BitVec.ofNat 64 b.toNat) w false = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [setByte_toNat a _ w 0 ha]
  have hb := b.isLt
  have z : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by rw [BitVec.toNat_ofNat]; omega
  rw [z]
  simp; omega

/-- One 0 in front. -/
theorem write_byte0 {C : Ctx} {m m1 : W → W} {bs : List (BitVec 8)} {a : W} {i : Nat} (ha : a.toNat % 8 = 0) (hb : a.toNat + 8 < 2 ^ 64) (hi : i < 8) (hd : C.dom a = true)
    (e : @panWriteBytearrayWord8HOL 64 _ (a + BitVec.ofNat 64 (i + 1)) bs (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false = wrapM m1) (h : (m1 a).toNat < 256 ^ (i + 1)) :
    ∃ m2, @panWriteBytearrayWord8HOL 64 _ (a + BitVec.ofNat 64 i) ((0 : BitVec 8) :: bs) (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false = wrapM m2 ∧ (m2 a).toNat < 256 ^ i ∧ ∀ c, c ≠ a → m2 c = m1 c := by
  have n1 : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have al : align8 (a + BitVec.ofNat 64 i) = a := BitVec.eq_of_toNat_eq (by
    show (BitVec.ofNat 64 ((a + BitVec.ofNat 64 i).toNat / 8 * 8)).toNat = _
    rw [n1, BitVec.toNat_ofNat]; omega)
  have e1 : a + BitVec.ofNat 64 i + 1 = a + BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, n1, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
  refine ⟨_, write_cons (by rw [al]; exact hd) (by rw [e1]; exact e), ?_, fun c hc => ?_⟩
  · rw [al, upd1_self]
    exact set_zero hi (by omega) h
  · rw [al]; exact upd1_ne _ _ hc

/-- **The bytes of a small word.** -/
theorem write_fst {b : BitVec 8} {C : Ctx} {m : W → W} {bs : List (BitVec 8)} {a : W} (ha : a.toNat % 8 = 0) (hm : MapB C a (bs.length + 8)) :
    ∃ m', @panWriteBytearrayWord8HOL 64 _ a ([b, 0, 0, 0, 0, 0, 0, 0] ++ bs) (wrapM m) (Dom C) (fun _ => Classical.propDecidable _) false = wrapM m' ∧ m' a = BitVec.ofNat 64 b.toNat ∧
      ∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + (bs.length + 8) → align8 x ≠ c) → m' c = m c := by
  have hb := hm.1
  have n8 : (a + BitVec.ofNat 64 8).toNat = a.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have aa : align8 a = a := BitVec.eq_of_toNat_eq (by
    show (BitVec.ofNat 64 (a.toNat / 8 * 8)).toNat = _
    rw [BitVec.toNat_ofNat]; omega)
  have hd : C.dom a = true := by have := hm.2 a (Nat.le_refl _) (by omega); rw [aa] at this; exact this
  obtain ⟨m8, e8, o8⟩ := write_any (C := C) (m := m) bs (a + BitVec.ofNat 64 8) ⟨by omega, fun x x1 x2 => hm.2 x (by omega) (by omega)⟩
  obtain ⟨m7, e7, l7, o7⟩ := write_byte0 (i := 7) ha (by omega) (by decide) hd e8 (by have := (m8 a).isLt; omega)
  obtain ⟨m6, e6, l6, o6⟩ := write_byte0 (i := 6) ha (by omega) (by decide) hd e7 l7
  obtain ⟨m5, e5, l5, o5⟩ := write_byte0 (i := 5) ha (by omega) (by decide) hd e6 l6
  obtain ⟨m4, e4, l4, o4⟩ := write_byte0 (i := 4) ha (by omega) (by decide) hd e5 l5
  obtain ⟨m3, e3, l3, o3⟩ := write_byte0 (i := 3) ha (by omega) (by decide) hd e4 l4
  obtain ⟨m2, e2, l2, o2⟩ := write_byte0 (i := 2) ha (by omega) (by decide) hd e3 l3
  obtain ⟨m1, e1, l1, o1⟩ := write_byte0 (i := 1) ha (by omega) (by decide) hd e2 l2
  refine ⟨_, write_cons (by rw [aa]; exact hd) e1, ?_, fun c hc => ?_⟩
  · rw [aa, upd1_self]
    exact set_fst ha (by omega)
  · have ne : c ≠ a := fun x => hc a (Nat.le_refl _) (by omega) (by rw [aa, x])
    rw [aa, upd1_ne _ _ ne, o1 c ne, o2 c ne, o3 c ne, o4 c ne, o5 c ne, o6 c ne, o7 c ne]
    exact o8 c fun x x1 x2 => hc x (by omega) (by omega)

/-- **A call whose answer to these arrays is known.** -/
theorem wp_call_pt {b : BitVec 8} {C : Ctx} {name : MlS} {a1 l1 a l : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ}
    (hf : ∃ nb : List (BitVec 8), s.ffi.oracle (.extCall name) s.ffi.ffiState (bytesAt s.mem a1 l1.toNat) (bytesAt s.mem a l.toNat) = .ret s.ffi.ffiState ([b, 0, 0, 0, 0, 0, 0, 0] ++ nb) ∧ nb.length + 8 = (bytesAt s.mem a l.toNat).length)
    (hn : name ≠ Flapjack.Basis.Pure.MlString.MlString.implode [])
    (h1 : MapB C a1 l1.toNat) (h2 : MapB C a l.toNat) (ha : a.toNat % 8 = 0) (_hl : 8 ≤ l.toNat)
    (h : ∀ m' f', SameF s.ffi f' → m' a = BitVec.ofNat 64 b.toNat →
      (∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + l.toNat → align8 x ≠ c) →
        m' c = s.mem c) → wp k Q X { s with mem := m', ffi := f' }) :
    wp (PM.ffi C name a1 l1 a l k) Q X s := by
  obtain ⟨nb, e1, e2⟩ := hf
  rw [bytesAt_length] at e2
  have hc : ∃ f', callFFIHOL s.ffi (.extCall name) (bytesAt s.mem a1 l1.toNat)
      (bytesAt s.mem a l.toNat) = .ret f' ([b, 0, 0, 0, 0, 0, 0, 0] ++ nb) ∧ SameF s.ffi f' := by
    unfold callFFIHOL
    split
    · rename_i c; exact absurd c (by simpa using hn)
    · rw [e1]
      have : ([b, 0, 0, 0, 0, 0, 0, 0] ++ nb : List (BitVec 8)).length = (bytesAt s.mem a l.toNat).length := by rw [bytesAt_length, List.length_append]; show 8 + nb.length = _; omega
      simp only [this, ite_true]
      exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  obtain ⟨f', e3, e4⟩ := hc
  obtain ⟨m', e5, e6, e7⟩ := write_fst (C := C) (m := s.mem) (bs := nb) ha (by rw [e2]; exact h2)
  have := h m' f' e4 e6 (by rw [← e2]; exact e7)
  unfold wp at this ⊢
  simp only [PM.ffi, read_bytes _ _ h1, read_bytes _ _ h2, e3, e5, unwM_wrapM]
  exact this

/-- **A call whose answer is known.** -/
theorem wp_call_fst {b : BitVec 8} {C : Ctx} {name : MlS} {a1 l1 a l : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hf : FstOk b s.ffi name) (hn : name ≠ Flapjack.Basis.Pure.MlString.MlString.implode [])
    (h1 : MapB C a1 l1.toNat) (h2 : MapB C a l.toNat) (ha : a.toNat % 8 = 0) (hl : 8 ≤ l.toNat)
    (h : ∀ m' f', SameF s.ffi f' → m' a = BitVec.ofNat 64 b.toNat →
      (∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + l.toNat → align8 x ≠ c) →
        m' c = s.mem c) → wp k Q X { s with mem := m', ffi := f' }) :
    wp (PM.ffi C name a1 l1 a l k) Q X s := wp_call_pt (hf _ _ _ (by rw [bytesAt_length]; exact hl)) hn h1 h2 ha hl h

/-- **A call whose answer depends on the first word**, if the second is as the other side knows it. -/
theorem wp_call_ans {ans : W → BitVec 8} {N : W} {C : Ctx} {name : MlS} {a : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hf : AnsOk ans N s.ffi name) (hn : name ≠ Flapjack.Basis.Pure.MlString.MlString.implode [])
    (h2 : MapB C a 16) (ha : a.toNat % 8 = 0)
    (h : s.mem (a + 8) = N → ∀ m' f', SameF s.ffi f' → m' a = BitVec.ofNat 64 (ans (s.mem a)).toNat →
      (∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + 16 → align8 x ≠ c) →
        m' c = s.mem c) → wp k Q X { s with mem := m', ffi := f' }) :
    wp (PM.ffi C name 0 0 a 16 k) Q X s := by
  have hq := hf s.ffi.ffiState (bytesAt s.mem 0 (0 : W).toNat) (bytesAt s.mem a 16) (s.mem a) (s.mem (a + 8)) (bytesAt_length ..) (take_word ha (by decide)) (drop_word ha h2.1)
  by_cases e : s.mem (a + 8) = N
  · exact wp_call_pt (hq.1 e) hn (MapB.zero C 0) h2 ha (by decide) (h e)
  · obtain ⟨o, ho⟩ := hq.2 e
    have hc := callFFIHOL_final s.ffi (.extCall name) (bytesAt s.mem 0 (0 : W).toNat) (bytesAt s.mem a (16 : W).toNat) o (by simpa using hn) ho
    unfold wp
    have h2' : MapB C a (16 : W).toNat := h2
    have h1' : MapB C 0 (0 : W).toNat := MapB.zero C 0
    unfold PM.ffi
    rw [read_bytes _ _ h1', read_bytes _ _ h2']
    dsimp only
    rw [hc]
    trivial

/-- **A call that lets two words pass or ends the process**: if they are as `P` says it leaves the world alone and returns as many bytes as there were; else it does not return. -/
def TwoOk (P : W → W → Prop) (f : HolFfiState σ) (name : MlS) : Prop :=
  ∀ st c bs w v, bs.length = 16 → bs.take 8 = leB w → bs.drop 8 = leB v →
    (P w v → ∃ nb : List (BitVec 8), f.oracle (.extCall name) st c bs = .ret st nb ∧ nb.length = bs.length) ∧ (¬ P w v → ∃ o, f.oracle (.extCall name) st c bs = .final o)

theorem TwoOk.same {P : W → W → Prop} {f f' : HolFfiState σ} {name : MlS} (h : TwoOk P f name) (s : f'.oracle = f.oracle) : TwoOk P f' name := by unfold TwoOk; rw [s]; exact h

/-- **After a call that lets two words pass** they were as the other side wants them; the array may hold anything. -/
theorem wp_call_two {P : W → W → Prop} {C : Ctx} {name : MlS} {a : W} {k : PM σ SR} {Q : SR → St σ → Prop}
    {X : MlS → W → St σ → Prop} {s : St σ} (hf : TwoOk P s.ffi name) (hn : name ≠ Flapjack.Basis.Pure.MlString.MlString.implode [])
    (h2 : MapB C a 16) (ha : a.toNat % 8 = 0)
    (h : P (s.mem a) (s.mem (a + 8)) → ∀ m' f', SameF s.ffi f' →
      (∀ c, (∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + 16 → align8 x ≠ c) →
        m' c = s.mem c) → wp k Q X { s with mem := m', ffi := f' }) :
    wp (PM.ffi C name 0 0 a 16 k) Q X s := by
  have hq := hf s.ffi.ffiState (bytesAt s.mem 0 (0 : W).toNat) (bytesAt s.mem a 16) (s.mem a) (s.mem (a + 8)) (bytesAt_length ..) (take_word ha (by decide)) (drop_word ha h2.1)
  have h2' : MapB C a (16 : W).toNat := h2
  have h1' : MapB C 0 (0 : W).toNat := MapB.zero C 0
  by_cases e : P (s.mem a) (s.mem (a + 8))
  · obtain ⟨nb, e1, e2⟩ := hq.1 e
    have e3 : nb.length = 16 := e2.trans (bytesAt_length ..)
    have hc : ∃ f', callFFIHOL s.ffi (.extCall name) (bytesAt s.mem 0 (0 : W).toNat) (bytesAt s.mem a (16 : W).toNat) = .ret f' nb ∧ SameF s.ffi f' := by
      unfold callFFIHOL
      split
      · rename_i c; exact absurd c (by simpa using hn)
      · rw [show (16 : W).toNat = 16 from rfl, e1]
        simp only [e2, ite_true]
        exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
    obtain ⟨f', c1, c2⟩ := hc
    obtain ⟨m', e4, e5⟩ := write_any (C := C) (m := s.mem) nb a (by rw [e3]; exact h2)
    have := h e m' f' c2 (by rw [← e3]; exact e5)
    unfold wp at this ⊢
    simp only [PM.ffi, read_bytes _ _ h1', read_bytes _ _ h2', c1, e4, unwM_wrapM]
    exact this
  · obtain ⟨o, ho⟩ := hq.2 e
    have hc := callFFIHOL_final s.ffi (.extCall name) (bytesAt s.mem 0 (0 : W).toNat) (bytesAt s.mem a (16 : W).toNat) o (by simpa using hn) ho
    unfold wp
    unfold PM.ffi
    rw [read_bytes _ _ h1', read_bytes _ _ h2']
    dsimp only
    rw [hc]
    trivial

end ConPanqueque.Lift

#print axioms ConPanqueque.Lift.wp_call_two
#print axioms ConPanqueque.Lift.wp_call_fst
#print axioms ConPanqueque.Lift.wp_call_ans
