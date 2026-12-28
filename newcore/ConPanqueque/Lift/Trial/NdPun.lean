import ConPanqueque.Lift.Trial.NdPset
import ConPanqueque.Lift.Trial.NodePar

/-!
# Trial: the union of two parameter sets, `fe_pun`

`PunC`: the cache of unions.  **`pun_wp`**: the answer is a set with the names of both.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl

variable {σ : Type}

/-- All words of `L` are in `M`. -/
def SubL (L M : List W) : Prop := ∀ x ∈ L, x ∈ M

theorem ld32_lt {C : Ctx} {m : W → W} {q v : W} (h4 : q.toNat % 4 = 0) (h : ld32 C m q = some v) : v.toNat < 2 ^ 32 := by
  rw [ld32_eq C m h4] at h
  split at h
  · obtain rfl := Option.some.inj h
    split
    · unfold lo32; rw [BitVec.toNat_ofNat]; omega
    · unfold hi32; rw [BitVec.toNat_ofNat]; omega
  · cases h

/-- One more word at the end of a list. -/
theorem snoc_st {C : Ctx} (hA : DomAll C) {m : W → W} {p v : W} {M : List W} (h : ArgsAt C m p M) (hv : v.toNat < 2 ^ 32) (h1 : 2 ^ 31 ≤ p.toNat) (h2 : p.toNat + 4 * M.length + 4 ≤ 335007449088) :
    ∃ m', st32 C m (slot4 p M.length) v = some m' ∧ ArgsAt C m' p (M ++ [v]) ∧ ∀ q, q ≠ align8 (slot4 p M.length) → m' q = m q := by
  have a := h.toNat (Nat.le_refl _); have al := h.al; have q8 := align8_toNat (slot4 p M.length)
  have hf : p.toNat + 4 * (M ++ [v]).length < 2 ^ 64 := by rw [List.length_append, List.length_singleton]; omega
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := m) (a := slot4 p M.length) v (by omega) (hA _ (by omega) (by omega) (by omega))
  refine ⟨m', e1, ⟨al, hf, fun j x hx => ?_⟩, e4⟩
  by_cases c : j < M.length
  · rw [List.getElem?_append_left c] at hx
    have b := h.toNat (j := j) (by omega)
    rw [e3 _ (by omega) (ne_of_toNat (by omega))]; exact h.rd j x hx
  · have hj := (List.getElem?_eq_some_iff.mp hx).1
    rw [List.length_append, List.length_singleton] at hj
    obtain rfl : j = M.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hx
    obtain rfl : v = x := Option.some.inj hx
    rw [e2, lo32_small hv]

theorem take_mem {L : List W} {i : Nat} (hi : i < L.length) {x : W} (h : x ∈ L.take (i + 1)) : x ∈ L.take i ∨ x = L[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi] at h
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  · exact .inr (List.mem_singleton.1 h)

/-- The word of a cache entry. -/
def pkey (a b r : Nat) : W := nw a <<< (32 : Nat) ||| nw b <<< (16 : Nat) ||| nw r

theorem pkey_nat {a b r : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (hr : r < 2 ^ 16) : (pkey a b r).toNat = 2 ^ 32 * a + 2 ^ 16 * b + r := by
  have e1 : (nw a <<< (32 : Nat)).toNat = 2 ^ 32 * a := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have e2 : (nw b <<< (16 : Nat)).toNat = 2 ^ 16 * b := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  unfold pkey
  rw [BitVec.toNat_or, BitVec.toNat_or, e1, e2, nw_toNat (by omega), ← Nat.two_pow_add_eq_or_of_lt (by omega), show 2 ^ 32 * a + 2 ^ 16 * b = 2 ^ 16 * (2 ^ 16 * a + b) by omega,
    ← Nat.two_pow_add_eq_or_of_lt hr]

/-- A cell of the cache. -/
def ceA (k : Nat) : W := 136365211648 + nw k <<< (3 : Nat)

theorem ceA_nat {k : Nat} (h : k < 4096) : (ceA k).toNat = 136365211648 + 8 * k := by
  unfold ceA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (136365211648 : W).toNat = 136365211648 from rfl]; omega

/-- **The cache of unions.** -/
def PunC (m : W → W) (ps : Nat → List W) (n : Nat) : Prop :=
  ∀ k, k < 4096 → m (ceA k) = 0 ∨ ∃ a b r, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ r < n ∧ m (ceA k) = pkey a b r ∧ SubL (ps a) (ps r) ∧ SubL (ps b) (ps r)

theorem PunC.mono {m m' : W → W} {ps ps' : Nat → List W} {n n' : Nat} (h : PunC m ps n) (hn : n ≤ n') (hp : ∀ j, j < n → ps' j = ps j) (e : ∀ k, k < 4096 → m' (ceA k) = m (ceA k)) : PunC m' ps' n' := fun k hk => by
  rw [e k hk]
  refine (h k hk).imp id fun ⟨a, b, r, a0, a1, b0, b1, r1, h1, h2, h3⟩ => ⟨a, b, r, a0, by omega, b0, by omega, by omega, h1, ?_, ?_⟩
  · rw [hp a a1, hp r r1]; exact h2
  · rw [hp b b1, hp r r1]; exact h3

/-- The scratch area. -/
def InArg (q : W) : Prop := 136368357376 ≤ q.toNat ∧ q.toNat < 137438953472

/-- The words a union may write. -/
def PuOwn (q : W) : Prop := PsOwn q ∨ InArg q ∨ (136365211648 ≤ q.toNat ∧ q.toNat < 136365244416) ∨ q = 68719483216

/-- **What a call on the sets does.** -/
structure PuRes (C : Ctx) (ps : Nat → List W) (n P : Nat) (s s' : St σ) (ps' : Nat → List W) (n' P' : Nat) : Prop where
  ffi : SameF s.ffi s'.ffi
  fr : ∀ q, ¬ PuOwn q → s'.mem q = s.mem q
  nn : n ≤ n'
  pp : P ≤ P'
  ext : ∀ j, j < n → ps' j = ps j
  sets : PsC C s'.mem ps' n' P'
  pun : PunC s'.mem ps' n'

theorem PuRes.refl {C : Ctx} {ps : Nat → List W} {n P : Nat} {s : St σ} (h : PsC C s.mem ps n P) (h' : PunC s.mem ps n) : PuRes C ps n P s s ps n P :=
  ⟨.refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, h, h'⟩

theorem PuRes.trans {C : Ctx} {ps ps' ps'' : Nat → List W} {n n' n'' P P' P'' : Nat} {s s' s'' : St σ} (h : PuRes C ps n P s s' ps' n' P') (h' : PuRes C ps' n' P' s' s'' ps'' n'' P'') :
    PuRes C ps n P s s'' ps'' n'' P'' :=
  ⟨h.ffi.trans h'.ffi, fun q hq => (h'.fr q hq).trans (h.fr q hq), Nat.le_trans h.nn h'.nn, Nat.le_trans h.pp h'.pp,
    fun j hj => (h'.ext j (Nat.lt_of_lt_of_le hj h.nn)).trans (h.ext j hj), h'.sets, h'.pun⟩

theorem psown_apart {q : W} (h : PsOwn q) : ¬ InArg q ∧ ¬ (136365211648 ≤ q.toNat ∧ q.toNat < 136365244416) ∧ q ≠ 68719483216 := by
  have e : (68719483216 : W).toNat = 68719483216 := rfl
  unfold InArg
  rcases h with rfl | rfl | h | h
  · decide
  · decide
  · exact ⟨by omega, by omega, ne_of_toNat (by omega)⟩
  · have := ownPS h; exact ⟨by omega, by omega, ne_of_toNat (by omega)⟩

/-- The step of the merge. -/
noncomputable def mstep (C : Ctx) : List W → PM σ SR := fun x =>
  (if x.getD 4 0 < x.getD 3 0 then
      if x.getD 2 0 < x.getD 1 0 then
        PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0)) fun v => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0)) fun v_4 =>
          if v < v_4 then PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) v) (PM.pure (SR.norm (x.set 4 (x.getD 4 0 + 4))))
          else PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) v_4)
            (if v = v_4 then PM.pure (SR.norm ((x.set 2 (x.getD 2 0 + 4)).set 4 (x.getD 4 0 + 4))) else PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 4))))
      else PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 4 0)) fun v => PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) v) (PM.pure (SR.norm (x.set 4 (x.getD 4 0 + 4))))
    else
      if x.getD 2 0 < x.getD 1 0 then
        PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0)) fun v => PM.upd (fun x_1 => st32 C x_1 (x.getD 0 0) v) (PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 4))))
      else PM.pure (SR.brk x)).seqS fun x => PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 4)))

theorem slot4_next {p : W} {i n : Nat} (h : p.toNat + 4 * n < 2 ^ 64) (hi : i < n) : slot4 p i + 4 = slot4 p (i + 1) :=
  BitVec.eq_of_toNat_eq (by
    have a := slot4_toNat (b := p) (j := i) (n := n) h (by omega); have b := slot4_toNat (b := p) (j := i + 1) (n := n) h hi
    rw [show (slot4 p i + 4).toNat = (slot4 p i).toNat + 4 from addK _ 4 (by omega), a, b]; omega)

/-- **The merge**: a list with the words of both. -/
theorem merge_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} {s : St σ} {pa pb : W} {La Lb : List W} (ha : ArgsAt C s.mem pa La) (hb : ArgsAt C s.mem pb Lb)
    (ra : 123481358336 ≤ pa.toNat ∧ pa.toNat + 4 * La.length ≤ 124554051584) (rb : 123481358336 ≤ pb.toNat ∧ pb.toNat + 4 * Lb.length ≤ 124554051584) (hlen : La.length + Lb.length ≤ 267386880) {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ M m' c x1 x2 x3 x4, ArgsAt C m' 136368357376 M → (∀ x ∈ M, x.toNat < 2 ^ 32) → M.length ≤ La.length + Lb.length → SubL La M → SubL Lb M → (∀ q, ¬ InArg q → m' q = s.mem q) →
      Q (.norm (slot4 136368357376 M.length :: x1 :: x2 :: x3 :: x4 :: R)) ⟨m', c, s.ffi⟩) :
    wp (PM.while (fun _ _ => some 1) (mstep C) (136368357376 :: slot4 pb Lb.length :: pb :: slot4 pa La.length :: pa :: R)) Q X s := by
  have eA : (136368357376 : W).toNat = 136368357376 := rfl
  refine wp_while (fun vs s' => s'.ffi = s.ffi ∧ (∀ q, ¬ InArg q → s'.mem q = s.mem q) ∧ ∃ i j M, i ≤ La.length ∧ j ≤ Lb.length ∧ M.length ≤ i + j ∧ ArgsAt C s'.mem 136368357376 M ∧ (∀ x ∈ M, x.toNat < 2 ^ 32) ∧
    (∀ x ∈ La.take i, x ∈ M) ∧ (∀ x ∈ Lb.take j, x ∈ M) ∧ vs = slot4 136368357376 M.length :: slot4 pb Lb.length :: slot4 pb j :: slot4 pa La.length :: slot4 pa i :: R) ?_
    ⟨rfl, fun _ _ => rfl, 0, 0, [], Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, ⟨by decide, by decide, fun j x hx => (by cases hx)⟩, fun x hx => (by cases hx), fun x hx => (by cases hx), fun x hx => (by cases hx), by
      rw [slot4_zero, slot4_zero, List.length_nil, slot4_zero]⟩
  rintro vs s1 ⟨f1, o1, i, j, M, hi, hj, hM, hG, h32, sa, sb, rfl⟩
  refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => ?_⟩
  have ai := ha.toNat hi; have ae := ha.toNat (Nat.le_refl _); have bi := hb.toNat hj; have be := hb.toNat (Nat.le_refl _)
  have aal := ha.al; have bal := hb.al
  have rd : ∀ {p : W} {L : List W} {k : Nat} (hk : k < L.length), ArgsAt C s.mem p L → 123481358336 ≤ p.toNat ∧ p.toNat + 4 * L.length ≤ 124554051584 → ld32 C s1.mem (slot4 p k) = some L[k] ∧ L[k].toNat < 2 ^ 32 := fun {p L k} hk h r => by
    have e := h.rd k _ (List.getElem?_eq_getElem hk)
    have a := h.toNat (Nat.le_of_lt hk); have al := h.al; have q8 := align8_toNat (slot4 p k)
    exact ⟨(ld32_congr (by omega) (o1 _ (by unfold InArg; omega))).trans e, ld32_lt (by omega) e⟩
  -- a word more in the list
  have put : ∀ {v : W}, v.toNat < 2 ^ 32 → i + j < La.length + Lb.length → ∃ m', st32 C s1.mem (slot4 136368357376 M.length) v = some m' ∧ ArgsAt C m' 136368357376 (M ++ [v]) ∧ (∀ x ∈ M ++ [v], x.toNat < 2 ^ 32) ∧
      (∀ q, ¬ InArg q → m' q = s.mem q) := fun {v} hv hij => by
    obtain ⟨m', e1, e2, e3⟩ := snoc_st hA hG hv (by omega) (by omega)
    have a := hG.toNat (Nat.le_refl _); have q8 := align8_toNat (slot4 136368357376 M.length)
    refine ⟨m', e1, e2, fun x hx => ?_, fun q hq => (e3 q fun e => hq ?_).trans (o1 q hq)⟩
    · rcases List.mem_append.1 hx with h | h
      · exact h32 x h
      · rw [List.mem_singleton.1 h]; exact hv
    · rw [e]; unfold InArg; omega
  have nx : i + j < La.length + Lb.length → ∀ v : W, slot4 136368357376 M.length + 4 = slot4 136368357376 (M ++ [v]).length := fun h v => by
    rw [List.length_append, List.length_singleton]; exact slot4_next (n := M.length + 1) (by omega) (Nat.lt_succ_self _)
  have na : i < La.length → slot4 pa i + 4 = slot4 pa (i + 1) := slot4_next (by omega)
  have nb : j < Lb.length → slot4 pb j + 4 = slot4 pb (j + 1) := slot4_next (by omega)
  unfold mstep
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_seqS (wp_ite (fun g1 => wp_ite (fun g2 => ?_) fun g2 => ?_) fun g1 => wp_ite (fun g2 => ?_) fun g2 => ?_) <;> rw [BitVec.lt_def, ai, ae] at g1 <;> rw [BitVec.lt_def, bi, be] at g2
  · have i1 : i < La.length := by omega
    have j1 : j < Lb.length := by omega
    obtain ⟨r1, t1⟩ := rd i1 ha ra; obtain ⟨r2, t2⟩ := rd j1 hb rb
    refine wp_ev r1 (wp_ev r2 (wp_ite (fun _ => ?_) fun g3 => ?_))
    · obtain ⟨m', e1, e2, e3, e4⟩ := put t1 (by omega)
      refine wp_upd (m := m') e1 (wp_pure ?_)
      show wp _ _ _ _
      refine wp_pure ⟨f1, e4, i + 1, j, M ++ [La[i]], i1, hj, by rw [List.length_append, List.length_singleton]; omega, e2, e3, fun x hx => ?_, fun x hx => List.mem_append_left _ (sb x hx), ?_⟩
      · rcases take_mem i1 hx with h | rfl
        · exact List.mem_append_left _ (sa x h)
        · exact List.mem_append_right _ (List.mem_singleton_self _)
      · rw [← nx (by omega), ← na i1]; rfl
    · obtain ⟨m', e1, e2, e3, e4⟩ := put t2 (by omega)
      refine wp_upd (m := m') e1 (wp_ite (fun g4 => wp_pure ?_) fun g4 => wp_pure ?_) <;> show wp _ _ _ _
      · refine wp_pure ⟨f1, e4, i + 1, j + 1, M ++ [Lb[j]], i1, j1, by rw [List.length_append, List.length_singleton]; omega, e2, e3, fun x hx => ?_, fun x hx => ?_, ?_⟩
        · rcases take_mem i1 hx with h | rfl
          · exact List.mem_append_left _ (sa x h)
          · rw [g4]; exact List.mem_append_right _ (List.mem_singleton_self _)
        · rcases take_mem j1 hx with h | rfl
          · exact List.mem_append_left _ (sb x h)
          · exact List.mem_append_right _ (List.mem_singleton_self _)
        · rw [← nx (by omega), ← na i1, ← nb j1]; rfl
      · refine wp_pure ⟨f1, e4, i, j + 1, M ++ [Lb[j]], hi, j1, by rw [List.length_append, List.length_singleton]; omega, e2, e3, fun x hx => List.mem_append_left _ (sa x hx), fun x hx => ?_, ?_⟩
        · rcases take_mem j1 hx with h | rfl
          · exact List.mem_append_left _ (sb x h)
          · exact List.mem_append_right _ (List.mem_singleton_self _)
        · rw [← nx (by omega), ← nb j1]; rfl
  · have i1 : i < La.length := by omega
    obtain ⟨r1, t1⟩ := rd i1 ha ra
    obtain ⟨m', e1, e2, e3, e4⟩ := put t1 (by omega)
    refine wp_ev r1 (wp_upd (m := m') e1 (wp_pure ?_))
    show wp _ _ _ _
    refine wp_pure ⟨f1, e4, i + 1, j, M ++ [La[i]], i1, hj, by rw [List.length_append, List.length_singleton]; omega, e2, e3, fun x hx => ?_, fun x hx => List.mem_append_left _ (sb x hx), ?_⟩
    · rcases take_mem i1 hx with h | rfl
      · exact List.mem_append_left _ (sa x h)
      · exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [← nx (by omega), ← na i1]; rfl
  · have j1 : j < Lb.length := by omega
    obtain ⟨r2, t2⟩ := rd j1 hb rb
    obtain ⟨m', e1, e2, e3, e4⟩ := put t2 (by omega)
    refine wp_ev r2 (wp_upd (m := m') e1 (wp_pure ?_))
    show wp _ _ _ _
    refine wp_pure ⟨f1, e4, i, j + 1, M ++ [Lb[j]], hi, j1, by rw [List.length_append, List.length_singleton]; omega, e2, e3, fun x hx => List.mem_append_left _ (sa x hx), fun x hx => ?_, ?_⟩
    · rcases take_mem j1 hx with h | rfl
      · exact List.mem_append_left _ (sb x h)
      · exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [← nx (by omega), ← nb j1]; rfl
  · have i1 : i = La.length := by omega
    have j1 : j = Lb.length := by omega
    subst i1 j1
    rw [List.take_length] at sa sb
    refine wp_pure ?_
    have := hQ M s1.mem s1.dec.clock (slot4 pb Lb.length) (slot4 pb Lb.length) (slot4 pa La.length) (slot4 pa La.length) hG h32 hM sa sb o1
    rw [← f1] at this
    exact this

/-- What a union answers. -/
def UnP (C : Ctx) (ps : Nat → List W) (n P : Nat) (La Lb : List W) (s : St σ) (w : W) (s' : St σ) : Prop :=
  ∃ r ps' n' P', w = nw r ∧ r < n' ∧ PuRes C ps n P s s' ps' n' P' ∧ SubL La (ps' r) ∧ SubL Lb (ps' r)

theorem and4095 (w : W) : (w &&& 4095).toNat < 4096 := by
  rw [BitVec.toNat_and, show (4095 : W).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem ceA_puown {k : Nat} (h : k < 4096) : PuOwn (ceA k) ∧ ¬ PsOwn (ceA k) := by
  have e := ceA_nat h
  exact ⟨.inr (.inr (.inl (by omega))), fun c => (psown_apart c).2.1 (by omega)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **`fe_pun_slow`.** -/
theorem pun_slow_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {ps : Nat → List W} {n P : Nat} (hf : DropOk s.ffi relName)
    (h : PsC C s.mem ps n P) (hu : PunC s.mem ps n) {a b : Nat} (a0 : 0 < a) (a1 : a < n) (b0 : 0 < b) (b1 : b < n) :
    wp (Nm.l_fe_pun_slow C (nw a) (nw b)) (UnP C ps n P (ps a) (ps b) s) X s := by
  have hc := h.cap; have hPb := h.hP
  dsimp only [Nm.l_fe_pun_slow, Nm.s_fe_pun_slow]
  refine wp_retS ?_
  -- the smaller id first
  refine wp_seqI (fun vs s' => (∃ c d, vs = [nw c, nw d] ∧ 0 < c ∧ c < n ∧ 0 < d ∧ d < n ∧ ∀ M, SubL (ps c) M → SubL (ps d) M → SubL (ps a) M ∧ SubL (ps b) M) ∧ Still s s') ?_ ?_
  · exact wp_ite (fun _ => wp_pure ⟨⟨b, a, rfl, b0, b1, a0, a1, fun M x y => ⟨y, x⟩⟩, rfl, rfl⟩) fun _ => wp_pure ⟨⟨a, b, rfl, a0, a1, b0, b1, fun M x y => ⟨x, y⟩⟩, rfl, rfl⟩
  rintro vs s1 ⟨⟨c, d, rfl, c0, c1, d0, d1, hcd⟩, m1, f1⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hk := and4095 (nw c * 40503 ^^^ nw d)
  generalize hkk : (nw c * 40503 ^^^ nw d) &&& 4095 = kk at hk
  have ek : (136365211648 + kk <<< (3 : Nat) : W) = ceA kk.toNat := by unfold ceA nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ek]
  have ce := ceA_nat hk
  have hdc := hA (ceA kk.toNat) (by omega) (by omega) (by omega)
  have key0 := pkey_nat (a := c) (b := d) (r := 0) (by omega) (by omega) (by omega)
  have kz : pkey c d 0 = nw c <<< (32 : Nat) ||| nw d <<< (16 : Nat) := by unfold pkey; exact BitVec.or_zero
  rw [← kz]
  refine wp_ev (a := s.mem (ceA kk.toNat)) (by show ld64 C s1.mem _ = _; rw [m1]; exact ld64_dom hdc) (wp_ite (fun g => ?_) fun _ => ?_)
  · -- a cached answer
    have g := congrArg BitVec.toNat g
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, key0, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at g
    rcases hu _ hk with e | ⟨a', b', r, p0, p1, q0, q1, r1, e, t1, t2⟩
    · rw [e, show (0 : W).toNat = 0 from rfl] at g; omega
    · have en := pkey_nat (a := a') (b := b') (r := r) (by omega) (by omega) (by omega)
      rw [e, en] at g
      obtain rfl : a' = c := by omega
      obtain rfl : b' = d := by omega
      obtain ⟨u1, u2⟩ := hcd _ t1 t2
      have er : s.mem (ceA kk.toNat) &&& 65535 = nw r := BitVec.eq_of_toNat_eq (by
        rw [e, BitVec.toNat_and, en, show (65535 : W).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega)]; omega)
      rw [er]
      refine wp_pure ⟨r, ps, n, P, rfl, r1, ?_, u1, u2⟩
      exact ⟨by show SameF s.ffi s1.ffi; rw [f1]; exact .refl _, fun q _ => by show s1.mem q = _; rw [m1], Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, by show PsC C s1.mem _ _ _; rw [m1]; exact h, by show PunC s1.mem _ _; rw [m1]; exact hu⟩
  -- merged
  have dc : C.dom 68719483216 = true := hA _ (by decide) (by decide) (by decide)
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = upd1 s.mem 68719483216 (s.mem 68719483216 + 1) := ⟨_, rfl⟩
  refine wp_ev (a := s.mem 68719483216) (by show ld64 C s1.mem _ = _; rw [m1]; exact ld64_dom dc) (wp_upd (m := m2) (by show st64 C s1.mem _ _ = _; rw [m1, st64_upd1, ite_eq_left dc, hm2]) ?_)
  have o2 : ∀ q, q ≠ 68719483216 → m2 q = s.mem q := fun q hq => by rw [hm2, upd1_ne _ _ hq]
  have h2 : PsC C m2 ps n P := h.keep hA fun q hq => o2 q (psown_apart hq).2.2
  have hu2 : PunC m2 ps n := hu.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => o2 _ (ne_of_toNat (by rw [ceA_nat hk, show (68719483216 : W).toNat = 68719483216 from rfl]; omega))
  obtain ⟨oa, a2, a3, a4, a5⟩ := h2.row c c0 c1
  obtain ⟨ob, b2, b3, b4, b5⟩ := h2.row d d0 d1
  refine wp_ev (a := nw (ps c).length) (by exact a4) (wp_ev (a := nw (ps d).length) (by exact b4) (wp_ite (fun _ => wp_throw (hX _)) fun g => ?_))
  have hlen : (ps c).length + (ps d).length ≤ 267386880 := by
    rw [BitVec.lt_def, BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), show (267386880 : W).toNat = 267386880 from rfl] at g; omega
  have aP := PSP_nat (o := oa) (by omega); have bP := PSP_nat (o := ob) (by omega)
  refine wp_ev (a := nw oa) (by exact a3) (wp_ev (a := nw (ps c).length) (by exact a4) (wp_ev (a := nw ob) (by exact b3) (wp_ev (a := nw (ps d).length) (by exact b4) (wp_popS (wp_seqS ?_)))))
  rw [off4_shl (n := (ps c).length) (by omega), off4_shl (n := (ps d).length) (by omega)]
  refine merge_wp (s := ⟨m2, _, s1.ffi⟩) hA a5 b5 (by omega) (by omega) hlen fun M m3 c3 x1 x2 x3 x4 q1 q2 q3 q4 q5 q6 => ?_
  show wp _ _ _ _
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have ea := q1.toNat (Nat.le_refl _)
  rw [show (136368357376 : W).toNat = 136368357376 from rfl] at ea
  have en : (slot4 136368357376 M.length - 136368357376) >>> (2 : Nat) = nw M.length := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, ea, nw_toNat (by omega), Nat.shiftRight_eq_div_pow, show (136368357376 : W).toNat = 136368357376 from rfl]; omega)
  rw [en]
  have h3 : PsC C m3 ps n P := h2.keep hA fun q hq => q6 q (psown_apart hq).1
  have ac : ∀ k, k < 4096 → ¬ InArg (ceA k) := fun k hk => by have := ceA_nat hk; unfold InArg; omega
  have hu3 : PunC m3 ps n := hu2.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => q6 _ (ac k hk)
  refine wp_call ((ps_intern_wp (s := St.dec ⟨m3, c3, s1.ffi⟩) hA hX (by show DropOk s1.ffi _; rw [f1]; exact hf) h3 q1 q2 (by rw [show (136368357376 : W).toNat = 136368357376 from rfl]; omega) (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w ⟨m4, c4, f4⟩ ⟨t1, t2, r, ps', n', P', rfl, t3, t4, t5, t6, t7, t8⟩
  have t1 : SameF s1.ffi f4 := t1
  have t2 : ∀ q, ¬ PsOwn q → m4 q = m3 q := t2
  have t8 : PsC C m4 ps' n' P' := t8
  have hc' := t8.cap
  have hu4 : PunC m4 ps' n' := hu3.mono t5 t7 fun k hk => t2 _ (ceA_puown hk).2
  have ekr : pkey c d 0 ||| nw r = pkey c d r := by rw [kz]; rfl
  show wp (PM.upd (fun x_1 => st64 C x_1 (ceA kk.toNat) (pkey c d 0 ||| nw r)) (PM.pure (SR.retv (nw r)))) _ _ _
  rw [ekr]
  obtain ⟨u1, u2⟩ := hcd (ps' r) (by rw [t4]; exact q4) (by rw [t4]; exact q5)
  refine wp_upd (m := upd1 m4 (ceA kk.toNat) (pkey c d r)) (by show st64 C m4 _ _ = _; rw [st64_upd1, ite_eq_left hdc]) (wp_pure ⟨r, ps', n', P', rfl, t3, ⟨by rw [← f1]; exact t1, fun q hq => ?_, t5, t6, t7, ?_, fun k hk' => ?_⟩, u1, u2⟩)
  · show upd1 m4 _ _ q = _
    simp only [PuOwn, not_or] at hq
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), t2 q hq.1, q6 q hq.2.1]; exact o2 q hq.2.2.2
  · exact t8.keep hA fun q hq => upd1_ne _ _ fun e => (ceA_puown hk).2 (by rw [← e]; exact hq)
  · show upd1 m4 _ _ (ceA k) = 0 ∨ _
    by_cases e : k = kk.toNat
    · subst e
      refine .inr ⟨c, d, r, c0, by omega, d0, by omega, t3, upd1_self _ _ _, ?_, ?_⟩
      · rw [t7 c c1, t4]; exact q4
      · rw [t7 d d1, t4]; exact q5
    · have := hu4 k hk'
      have e2 : upd1 m4 (ceA kk.toNat) (pkey c d r) (ceA k) = m4 (ceA k) := upd1_ne _ _ (ne_of_toNat (by rw [ceA_nat hk', ce]; omega))
      show upd1 m4 (ceA kk.toNat) (pkey c d r) (ceA k) = 0 ∨ ∃ a b r', 0 < a ∧ a < n' ∧ 0 < b ∧ b < n' ∧ r' < n' ∧ upd1 m4 (ceA kk.toNat) (pkey c d r) (ceA k) = pkey a b r' ∧ _
      rw [e2]; exact this

/-- **`fe_pun`.** -/
theorem pun_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {ps : Nat → List W} {n P : Nat} (hf : DropOk s.ffi relName)
    (h : PsC C s.mem ps n P) (hu : PunC s.mem ps n) {a b : Nat} (a1 : a < n) (b1 : b < n) :
    wp (Nm.l_fe_pun C (nw a) (nw b)) (UnP C ps n P (ps a) (ps b) s) X s := by
  have hc := h.cap
  have sub0 : ∀ L, SubL [] L := fun L x hx => by cases hx
  have hr : ∀ r, r < n → SubL (ps a) (ps r) → SubL (ps b) (ps r) → UnP C ps n P (ps a) (ps b) s (nw r) s := fun r r1 x y => ⟨r, ps, n, P, rfl, r1, .refl h hu, x, y⟩
  dsimp only [Nm.l_fe_pun, Nm.s_fe_pun]
  refine wp_ite (fun e => ?_) fun _ => wp_ite (fun e => ?_) fun hb => wp_ite (fun e => ?_) fun ha => ?_
  · obtain rfl := nw_inj (by omega) (by omega) e
    exact wp_pure (hr a a1 (fun _ x => x) fun _ x => x)
  · obtain rfl : b = 0 := nw_inj (by omega) (by decide) e
    exact wp_pure (hr a a1 (fun _ x => x) (by rw [h.z]; exact sub0 _))
  · obtain rfl : a = 0 := nw_inj (by omega) (by decide) e
    exact wp_pure (hr b b1 (by rw [h.z]; exact sub0 _) fun _ x => x)
  · refine wp_retS (wp_call ((pun_slow_wp (s := s.dec) hA hX hf h hu (Nat.pos_of_ne_zero fun e => ha (by rw [e]; rfl)) a1 (Nat.pos_of_ne_zero fun e => hb (by rw [e]; rfl)) b1).imp ?_ fun _ _ _ x => wp_throw x))
    rintro w s' ⟨r, ps', n', P', rfl, r1, t, u1, u2⟩
    exact wp_pure ⟨r, ps', n', P', rfl, r1, ⟨t.ffi, t.fr, t.nn, t.pp, t.ext, t.sets, t.pun⟩, u1, u2⟩
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.merge_wp
#print axioms ConPanqueque.Lift.Nd.pun_wp
