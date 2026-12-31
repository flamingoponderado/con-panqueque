import ConPanqueque.Lift.Checker.RcRd
import ConPanqueque.Lift.Checker.NdMask

/-!
# the lookups of the records' readers

**`nmOf_wp`**: the id of a declared name.  **`nmMap_wp`**: the ids of the level parameters.  **`exNote_wp`**: the node of an expression, noted with the record (first reading).  **`exBack_wp`**: the same node from the notes (second reading).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {Q : W → St σ → Prop} {s : St σ}

/-- Words of a table at the indices `us`. -/
inductive TabL (C : Ctx) (m : W → W) (T : W) : List Nat → List W → Prop
  | nil : TabL C m T [] []
  | cons {u : Nat} {v : W} {us : List Nat} {vs : List W} : ld32 C m (T + nw u <<< (2 : Nat)) = some v ∧ v ≠ 0 → TabL C m T us vs → TabL C m T (u :: us) (v :: vs)

theorem TabL.len {m : W → W} {T : W} : ∀ {us : List Nat} {vs : List W}, TabL C m T us vs → vs.length = us.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.len

theorem TabL.snoc {m : W → W} {T : W} {u : Nat} {v : W} (h : ld32 C m (T + nw u <<< (2 : Nat)) = some v ∧ v ≠ 0) : ∀ {us : List Nat} {vs : List W}, TabL C m T us vs → TabL C m T (us ++ [u]) (vs ++ [v])
  | _, _, .nil => .cons h .nil
  | _, _, .cons h1 h2 => .cons h1 (h2.snoc h)

theorem TabL.of {m m' : W → W} {T : W} : ∀ {us : List Nat} {vs : List W}, TabL C m T us vs → (∀ u ∈ us, ld32 C m' (T + nw u <<< (2 : Nat)) = ld32 C m (T + nw u <<< (2 : Nat))) → TabL C m' T us vs
  | _, _, .nil, _ => .nil
  | _, _, .cons h h', o => .cons ⟨(o _ (List.mem_cons_self ..)).trans h.1, h.2⟩ (h'.of fun u hu => o u (List.mem_cons_of_mem _ hu))

theorem nmOf_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {a : Nat} (ha : a < 100000000000000) (hn : (s.mem 68719483144).toNat ≤ 268435456)
    (hK : ∀ w, a < (s.mem 68719483144).toNat → ld32 C s.mem (114890375168 + nw a <<< (2 : Nat)) = some w → w ≠ 0 → Q w s) : wp (Nm.l_fe_name_of C (nw a)) Q X s := by
  dsimp only [Nm.l_fe_name_of, Nm.s_fe_name_of]
  refine wp_ev (glb hA s.mem 68719483144 (by decide) (by decide) (by decide)) (wp_ite (fun _ => ?_) fun c1 => ?_)
  · refine wp_ev (glb hA s.mem 68719483496 (by decide) (by decide) (by decide)) ?_
    opn; exact bad_call hA hP _
  have la : a < (s.mem 68719483144).toNat := by rw [BitVec.le_def, nw64 (k := a) (by omega)] at c1; exact Nat.not_le.mp c1
  obtain ⟨w, hw⟩ := tab_ex hA s.mem 114890375168 (by decide) (show a < 1000000000 by omega)
  refine wp_ev hw (wp_ite (fun _ => ?_) fun c2 => wp_pure (hK w la hw c2))
  refine wp_ev (glb hA s.mem 68719483496 (by decide) (by decide) (by decide)) ?_
  opn; exact bad_call hA hP _

/-- **The level parameters**: the indices at `o` become ids. -/
theorem nmMapAt_wp {o : W} (o8 : o.toNat % 8 = 0) (o1 : 132070244352 ≤ o.toNat) (o2 : o.toNat + 67108864 ≤ 335007449088) (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {ps : List Nat} (hl : ps.length < 16777216) (hp : ∀ u ∈ ps, u < 1073741824) (ha : ArgsAt C s.mem o (ps.map nw)) (hn : (s.mem 68719483144).toNat ≤ 268435456)
    (hK : ∀ s' ws, TabL C s.mem 114890375168 ps ws → (∀ u ∈ ps, u < (s.mem 68719483144).toNat) → ArgsAt C s'.mem o ws → s'.ffi = s.ffi →
      (∀ q : W, ¬ (o.toNat ≤ q.toNat ∧ q.toNat < o.toNat + 67108864) → s'.mem q = s.mem q) → Q 0 s') : wp (Nm.l_fe_map_names C o (nw ps.length)) Q X s := by
  dsimp only [Nm.l_fe_map_names, Nm.s_fe_map_names]
  have aN : ∀ i, i ≤ ps.length → (o + nw i <<< (2 : Nat) : W).toNat = o.toNat + 4 * i := fun i hi => by
    rw [BitVec.toNat_add, shl_nat, nw64 (by omega)]; omega
  opn
  refine wp_ev (glb hA s.mem 68719483144 (by decide) (by decide) (by decide)) ?_
  opn
  refine wp_while (fun vs s1 => ∃ i ws, i ≤ ps.length ∧ vs = [o + nw ps.length <<< (2 : Nat), s.mem 68719483144, o + nw i <<< (2 : Nat), nw ps.length] ∧ TabL C s.mem 114890375168 (ps.take i) ws ∧ (∀ u ∈ ps.take i, u < (s.mem 68719483144).toNat) ∧
      ArgsAt C s1.mem o (ws ++ (ps.drop i).map nw) ∧ s1.ffi = s.ffi ∧ ∀ q : W, ¬ (o.toNat ≤ q.toNat ∧ q.toNat < o.toNat + 67108864) → s1.mem q = s.mem q) ?_
    ⟨0, [], Nat.zero_le _, congrArg (fun x => [o + nw ps.length <<< (2 : Nat), s.mem 68719483144, x, nw ps.length]) (show o = o + nw 0 <<< (2 : Nat) from (BitVec.add_zero o).symm), .nil, fun _ h => absurd h List.not_mem_nil, ha, rfl, fun _ _ => rfl⟩
  rintro _ s1 ⟨i, ws, hi, rfl, h1, h2, h3, h4, h5⟩
  have lw := h1.len
  rw [List.length_take, Nat.min_eq_left hi] at lw
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · have e : i = ps.length := by
      by_cases c' : i = ps.length
      · exact c'
      · exfalso
        have lt : (o + nw i <<< (2 : Nat) : W) < o + nw ps.length <<< (2 : Nat) := by rw [BitVec.lt_def, aN i hi, aN _ (Nat.le_refl _)]; omega
        simp only [List.getD_cons_succ, List.getD_cons_zero, lt, ite_true] at c
        exact absurd c (by decide)
    subst e
    rw [List.take_length] at h1 h2
    rw [List.drop_length, List.map_nil, List.append_nil] at h3
    exact wp_pure (hK _ ws h1 h2 h3 h4 h5)
  · have li : i < ps.length := by
      refine Nat.not_le.mp fun c' => c ?_
      have nl : ¬ (o + nw i <<< (2 : Nat) : W) < o + nw ps.length <<< (2 : Nat) := by rw [BitVec.lt_def, aN i hi, aN _ (Nat.le_refl _)]; omega
      simp only [List.getD_cons_succ, List.getD_cons_zero, nl, ite_false]
    nrm
    have hu := hp _ (List.getElem_mem li)
    have rd : ld32 C s1.mem (o + nw i <<< (2 : Nat)) = some (nw ps[i]) := by
      have := h3.rd i (nw ps[i]) (by rw [List.getElem?_append_right (by omega), lw, Nat.sub_self, List.getElem?_map, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem li]; rfl)
      rwa [← slot4_shl] at this
    refine wp_ev rd (wp_ite (fun _ => ?_) fun c1 => ?_)
    · refine wp_ev (glb hA s1.mem 68719483496 (by decide) (by decide) (by decide)) ?_
      opn; exact bad_call hA hP _
    have lu : ps[i] < (s.mem 68719483144).toNat := by rw [BitVec.le_def, nw64 (k := ps[i]) (by omega)] at c1; exact Nat.not_le.mp c1
    obtain ⟨w, hw⟩ := tab_ex hA s1.mem 114890375168 (by decide) (show ps[i] < 1000000000 by omega)
    have an : (114890375168 + nw ps[i] <<< (2 : Nat) : W).toNat = 114890375168 + 4 * ps[i] := by
      rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (114890375168 : W).toNat = 114890375168 from rfl]; omega
    have hw' : ld32 C s.mem (114890375168 + nw ps[i] <<< (2 : Nat)) = some w := by
      rw [← hw]; exact (ConPanqueque.Lift.Memo.ld32_congr (by omega) (h5 _ (by have := align8_toNat (114890375168 + nw ps[i] <<< (2 : Nat)); omega))).symm
    refine wp_ev hw (wp_ite (fun _ => ?_) fun w0 => ?_)
    · refine wp_ev (glb hA s1.mem 68719483496 (by decide) (by decide) (by decide)) ?_
      opn; exact bad_call hA hP _
    have ai := aN i hi
    have a8 := align8_toNat (o + nw i <<< (2 : Nat))
    obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s1.mem) (a := o + nw i <<< (2 : Nat)) w (by omega) (hA _ (by omega) (by omega) (by omega))
    refine wp_upd e1 ?_
    have wl := ld32_lt (by omega) hw
    have nx : (o + nw i <<< (2 : Nat) : W) + 4 = o + nw (i + 1) <<< (2 : Nat) := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, ai, aN _ (by omega), show (4 : W).toNat = 4 from rfl]; omega)
    rw [nx]
    have tk : ps.take (i + 1) = ps.take i ++ [ps[i]] := by rw [List.take_add_one, List.getElem?_eq_getElem li]; rfl
    refine wp_pure ⟨i + 1, ws ++ [w], li, rfl, by rw [tk]; exact h1.snoc ⟨hw', w0⟩, fun u hu => ?_, ?_, h4, fun q hq => (e4 q fun c => hq (by rw [c]; omega)).trans (h5 q hq)⟩
    · rw [tk] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact h2 u hu
      · rw [List.mem_singleton.mp hu]; exact lu
    · refine ⟨h3.al, by have := h3.fits; simp only [List.length_append, List.length_map, List.length_drop, List.length_singleton, lw] at this ⊢; omega, fun j x hx => ?_⟩
      have sj : ∀ j, j < ps.length → (slot4 o j).toNat = o.toNat + 4 * j := fun j hj => by rw [← slot4_shl]; exact aN j (by omega)
      have lj : j < ps.length := by
        have := (List.getElem?_eq_some_iff.mp hx).1
        simp only [List.length_append, List.length_map, List.length_drop, List.length_singleton, lw] at this; omega
      by_cases c : j = i
      · subst c
        rw [List.getElem?_append_left (by rw [List.length_append, lw]; simp), List.getElem?_append_right (by omega), lw, Nat.sub_self] at hx
        have : w = x := Option.some.inj hx
        rw [← slot4_shl, e2, Nd.lo32_of wl, this]
      · rw [e3 _ (by have := sj j lj; omega) (ne_of_toNat (by rw [sj j lj, ai]; omega))]
        refine h3.rd j x ?_
        rw [← hx]
        by_cases c' : j < i
        · rw [List.getElem?_append_left (by omega), List.append_assoc, List.getElem?_append_left (by omega)]
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [List.length_append, lw]; simp; omega)]
          simp only [List.getElem?_map, List.getElem?_drop, List.length_append, List.length_singleton, lw]
          congr 2; omega

/-- **The level parameters** at `FE_SCR2`. -/
theorem nmMap_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {ps : List Nat} (hl : ps.length < 16777216) (hp : ∀ u ∈ ps, u < 1073741824) (ha : ArgsAt C s.mem 133143986176 (ps.map nw)) (hn : (s.mem 68719483144).toNat ≤ 268435456)
    (hK : ∀ s' ws, TabL C s.mem 114890375168 ps ws → (∀ u ∈ ps, u < (s.mem 68719483144).toNat) → ArgsAt C s'.mem 133143986176 ws → s'.ffi = s.ffi →
      (∀ q : W, ¬ (133143986176 ≤ q.toNat ∧ q.toNat < 133211095040) → s'.mem q = s.mem q) → Q 0 s') : wp (Nm.l_fe_map_names C 133143986176 (nw ps.length)) Q X s :=
  nmMapAt_wp (o := 133143986176) (by decide) (by decide) (by decide) hA hP hl hp ha hn hK

/-- A pair of the notes: an expression's index and its node. -/
def pairW (i : Nat) (w : W) : W := nw i <<< (32 : Nat) ||| w

theorem pairW_nat {i : Nat} {w : W} (hi : i < 2 ^ 32) (hw : w.toNat < 2 ^ 32) : (pairW i w).toNat = 4294967296 * i + w.toNat := by
  unfold pairW
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, nw64 (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm, show (4294967296 : Nat) = 2 ^ 32 from rfl]
  exact (Nat.two_pow_add_eq_or_of_lt hw i).symm

theorem pairW_out {i : Nat} {w : W} (hi : i < 2 ^ 32) (hw : w.toNat < 2 ^ 32) : pairW i w >>> (32 : Nat) = nw i ∧ pairW i w &&& 4294967295 = w := by
  have e := pairW_nat hi hw
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_ushiftRight, e, nw64 (by omega), Nat.shiftRight_eq_div_pow]; omega
  · rw [BitVec.toNat_and, e, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

/-! ### The nodes of the expressions -/

/-- The words of the notes (names, nodes) of the record that is read. -/
def RcN (q : W) : Prop := q = 68719478392 ∨ q = 68719478400 ∨ (310311387136 ≤ q.toNat ∧ q.toNat < 311385128960)

theorem noteName_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {c : W} (hK : ∀ s' : St σ, s'.ffi = s.ffi → (∀ q, ¬ RcN q → s'.mem q = s.mem q) → (s'.mem 68719478392).toNat ≤ 134217728 → Q 0 s') : wp (Nm.l_rk_note_name C c) Q X s := by
  dsimp only [Nm.l_rk_note_name, Nm.s_rk_note_name]
  refine wp_ev (glb hA s.mem 68719478392 (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hX _)) fun c1 => ?_)
  generalize s.mem 68719478392 = k at c1
  have k1 : k.toNat < 134217712 := by rw [BitVec.le_def] at c1; exact Nat.not_le.mp c1
  have e : (310311387136 + k <<< (2 : Nat) : W).toNat = 310311387136 + 4 * k.toNat := by
    rw [BitVec.toNat_add, shl_nat, show (310311387136 : W).toNat = 310311387136 from rfl]; omega
  have a8 := align8_toNat (310311387136 + k <<< (2 : Nat))
  obtain ⟨m', e1, -, -, e4⟩ := st32_frame (C := C) (m := s.mem) (a := 310311387136 + k <<< (2 : Nat)) c (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd e1 (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure (hK _ rfl (fun q hq => ?_) ?_)))
  · exact (upd1_ne _ _ fun c => hq (.inl c)).trans (e4 q fun c => hq (.inr (.inr (by rw [c]; omega))))
  · show (upd1 m' 68719478392 (k + 1) 68719478392).toNat ≤ _
    rw [upd1_self, BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega

theorem noteExpr_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {c : W} (hK : ∀ s' : St σ, s'.ffi = s.ffi → (∀ q, ¬ RcN q → s'.mem q = s.mem q) → s'.mem 68719478392 = s.mem 68719478392 → Q 0 s') : wp (Nm.l_rk_note_expr C c) Q X s := by
  dsimp only [Nm.l_rk_note_expr, Nm.s_rk_note_expr]
  refine wp_ev (glb hA s.mem 68719478400 (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hX _)) fun c1 => ?_)
  generalize s.mem 68719478400 = k at c1
  have k1 : k.toNat < 134217712 := by rw [BitVec.le_def] at c1; exact Nat.not_le.mp c1
  have e : (310848258048 + k <<< (2 : Nat) : W).toNat = 310848258048 + 4 * k.toNat := by
    rw [BitVec.toNat_add, shl_nat, show (310848258048 : W).toNat = 310848258048 from rfl]; omega
  have a8 := align8_toNat (310848258048 + k <<< (2 : Nat))
  obtain ⟨m', e1, -, -, e4⟩ := st32_frame (C := C) (m := s.mem) (a := 310848258048 + k <<< (2 : Nat)) c (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd e1 (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure (hK _ rfl (fun q hq => ?_) ?_)))
  · exact (upd1_ne _ _ fun c => hq (.inr (.inl c))).trans (e4 q fun c => hq (.inr (.inr (by rw [c]; omega))))
  · exact (upd1_ne m' (a := 68719478400) (c := 68719478392) (k + 1) (by decide)).trans (e4 _ fun c => by have c := congrArg BitVec.toNat c; rw [show (68719478392 : W).toNat = 68719478392 from rfl] at c; omega)

/-- The place of the pair `k`. -/
def pxA (k : Nat) : W := 312995741696 + nw k <<< (3 : Nat)
theorem pxA_nat {k : Nat} (h : k < 33554432) : (pxA k).toNat = 312995741696 + 8 * k := by
  unfold pxA; rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (312995741696 : W).toNat = 312995741696 from rfl]; omega

/-- **An expression, first reading**: its node, and the pair is kept. -/
theorem exNote_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {a k : Nat} (ha : a < 100000000000000) (hn : (s.mem 68719483136).toNat ≤ 1000000000) (hm : s.mem 68719479168 = 1) (hk : s.mem 68719479184 = nw k) (k1 : k < 2 ^ 32)
    (hK : ∀ w (s' : St σ), a < (s.mem 68719483136).toNat → ld32 C s.mem (108447924224 + nw a <<< (2 : Nat)) = some w → w ≠ 0 → k < 33554416 → s'.ffi = s.ffi → s'.mem = upd1 (upd1 s.mem (pxA k) (pairW a w)) 68719479184 (nw (k + 1)) → Q w s') : wp (Nm.l_fe_expr_of C (nw a)) Q X s := by
  dsimp only [Nm.l_fe_expr_of, Nm.s_fe_expr_of]
  refine wp_ev (glb hA s.mem 68719479168 (by decide) (by decide) (by decide)) ?_
  rw [hm]
  refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
  refine wp_ev (glb hA s.mem 68719483136 (by decide) (by decide) (by decide)) (wp_ite (fun _ => ?_) fun c1 => ?_)
  · refine wp_ev (glb hA s.mem 68719483496 (by decide) (by decide) (by decide)) ?_
    opn; exact bad_call hA hP _
  have la : a < (s.mem 68719483136).toNat := by rw [BitVec.le_def, nw64 (k := a) (by omega)] at c1; exact Nat.not_le.mp c1
  obtain ⟨w, hw⟩ := tab_ex hA s.mem 108447924224 (by decide) (show a < 1000000000 by omega)
  refine wp_ev hw (wp_ite (fun _ => ?_) fun w0 => ?_)
  · refine wp_ev (glb hA s.mem 68719483496 (by decide) (by decide) (by decide)) ?_
    opn; exact bad_call hA hP _
  opn
  refine wp_ite (fun _ => ?_) fun c => absurd rfl c
  refine wp_call ?_
  dsimp only [Nm.l_rk_xnote, Nm.s_rk_xnote]
  refine wp_ev (glb hA _ 68719479184 (by decide) (by decide) (by decide)) ?_
  rw [show s.dec.mem 68719479184 = nw k from hk]
  refine wp_ite (fun _ => wp_throw (wp_throw (hX _))) fun c2 => ?_
  have k2 : k < 33554416 := by rw [BitVec.le_def, nw64 (k := k) (by omega)] at c2; exact Nat.not_le.mp c2
  have pk := pxA_nat (k := k) (by omega)
  refine wp_st64 (hA _ (by rw [show (312995741696 + nw k <<< (3 : Nat) : W).toNat = _ from pk]; omega) (by rw [show (312995741696 + nw k <<< (3 : Nat) : W).toNat = _ from pk]; omega) (by rw [show (312995741696 + nw k <<< (3 : Nat) : W).toNat = _ from pk]; omega)) ?_
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure (wp_pure (X := X) ?_))
  refine wp_pure ?_
  refine hK w _ la hw w0 k2 rfl ?_
  show upd1 _ _ (nw k + 1) = _
  rw [show nw k + 1 = nw (k + 1) from by unfold nw; rw [BitVec.ofNat_add]; rfl]; rfl

theorem upd1_id (m : W → W) (a : W) : upd1 m a (m a) = m := funext fun q => by
  by_cases c : q = a
  · rw [c, upd1_self]
  · rw [upd1_ne _ _ c]

theorem lt_nw {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : nw a < nw b ↔ a < b := by rw [BitVec.lt_def, nw64 ha, nw64 hb]
theorem nw_succ (k : Nat) : nw k + 1 = nw (k + 1) := by unfold nw; rw [BitVec.ofNat_add]; rfl

/-- **An expression, second reading**: a pair of the record's with its index. -/
theorem exBack_wp (hA : DomAll C) (hI : ∀ s, X (nm [69, 114, 114]) 1 s) {a : W} {b x e : Nat} (hm : s.mem 68719479168 = 3) (hb : s.mem 68719479200 = nw b) (hx : s.mem 68719479192 = nw x) (he : s.mem 68719479208 = nw e) (h1 : b ≤ x) (h2 : x ≤ e) (h3 : e ≤ 33554432)
    (hK : ∀ k x' (s' : St σ), b ≤ k → k < e → s.mem (pxA k) >>> (32 : Nat) = a → b ≤ x' → x' ≤ e → s'.ffi = s.ffi → s'.mem = upd1 s.mem 68719479192 (nw x') → Q (s.mem (pxA k) &&& 4294967295) s') : wp (Nm.l_fe_expr_of C a) Q X s := by
  dsimp only [Nm.l_fe_expr_of, Nm.s_fe_expr_of]
  refine wp_ev (glb hA s.mem 68719479168 (by decide) (by decide) (by decide)) ?_
  rw [hm]
  refine wp_ite (fun _ => ?_) fun c => absurd rfl c
  opn
  refine wp_call ?_
  dsimp only [Nm.l_rk_xreplay, Nm.s_rk_xreplay]
  have ld : ∀ k (m : W → W), k < 33554432 → ld64 C m (312995741696 + nw k <<< (3 : Nat)) = some (m (pxA k)) := fun k m hk => by
    have pk := pxA_nat hk
    exact glb hA m (pxA k) (by omega) (by omega) (by omega)
  refine wp_ev (glb hA _ 68719479192 (by decide) (by decide) (by decide)) (wp_ev (glb hA _ 68719479208 (by decide) (by decide) (by decide)) ?_)
  rw [show s.dec.mem 68719479192 = nw x from hx, show s.dec.mem 68719479208 = nw e from he]
  opn
  refine wp_while (fun vs s1 => ∃ k, x ≤ k ∧ k ≤ e ∧ vs = [nw e, nw k, a] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_ ⟨x, Nat.le_refl _, h2, rfl, rfl, rfl⟩
  rintro _ s1 ⟨k, k1, k2, rfl, m1, f1⟩
  refine ⟨_, rfl, fun _ => ?_, fun c => ?_⟩
  · show wp _ _ _ _
    nrm
    refine wp_ev (glb hA _ 68719479200 (by decide) (by decide) (by decide)) (wp_ev (glb hA _ 68719479192 (by decide) (by decide) (by decide)) ?_)
    rw [m1, hb, hx]
    opn
    refine wp_while (fun vs s1 => ∃ k, b ≤ k ∧ k ≤ x ∧ vs = [nw x, nw k, a] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_ ⟨b, Nat.le_refl _, h1, rfl, m1, f1⟩
    rintro _ s2 ⟨k, k1, k2, rfl, m2, f2⟩
    refine ⟨_, rfl, fun _ => ?_, fun c => ?_⟩
    · show wp _ _ _ _
      exact wp_throw (wp_throw (hI _))
    · have lk : k < x := Nat.not_le.mp fun c' => c (ite_eq_right (show ¬ nw k < nw x by rw [lt_nw (by omega) (by omega)]; omega))
      nrm
      refine wp_ev (ld k _ (by omega)) (wp_ite (fun c1 => ?_) fun _ => ?_)
      · rw [show s2.dec.mem = s.mem from m2] at c1 ⊢
        have r := hK k x s2.dec k1 (by omega) c1 h1 h2 f2 (m2.trans (by rw [← hx, upd1_id]))
        refine wp_pure ?_
        exact wp_pure (X := X) r
      · rw [nw_succ]
        exact wp_pure ⟨k + 1, by omega, lk, rfl, m2, f2⟩
  · have lk : k < e := Nat.not_le.mp fun c' => c (ite_eq_right (show ¬ nw k < nw e by rw [lt_nw (by omega) (by omega)]; omega))
    nrm
    refine wp_ev (ld k _ (by omega)) (wp_ite (fun c1 => ?_) fun _ => ?_)
    · rw [show s1.dec.mem = s.mem from m1] at c1 ⊢
      refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure (wp_pure (X := X) ?_))
      rw [nw_succ]
      exact hK k (k + 1) _ (by omega) lk c1 (by omega) lk f1 (congrArg (fun m => upd1 m _ _) m1)
    · rw [nw_succ]
      exact wp_pure ⟨k + 1, by omega, lk, rfl, m1, f1⟩

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.nmOf_wp
#print axioms ConPanqueque.Lift.Txt.nmMap_wp
#print axioms ConPanqueque.Lift.Txt.pairW_out
#print axioms ConPanqueque.Lift.Txt.noteName_wp
#print axioms ConPanqueque.Lift.Txt.noteExpr_wp
#print axioms ConPanqueque.Lift.Txt.exNote_wp
#print axioms ConPanqueque.Lift.Txt.exBack_wp
