import ConPanqueque.Lift.Trial.McBase
import ConPanqueque.Lift.Trial.FastTy

/-!
# Trial: addresses of the machine, `m_new`, `m_peek`, `m_look`

**`m_new_wp`**: the next free index moves; memory is taken.  **`m_peek_wp`**: the entry `i` of an environment, 0 for none.  **`m_look_wp`**: the same where there is one.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF CtOK Atoms AtomOps Inv RCov CovF Met frLookup)
open NM (MRed Eqv Eqvs Reach clo slot uses CloW)

variable {σ : Type}

/-! ## Addresses -/

theorem MA_zero {i : Nat} (h : i < 2 ^ 29) : (265214230528 : W) + nw i <<< (3 : Nat) = MA i 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [MA_toNat (by omega)]
  have e0 : (265214230528 : W).toNat = 265214230528 := rfl
  simp only [nw, e0, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega

theorem MA_add {i k d : Nat} (h : 8 * i + 4 * (k + d) < 2 ^ 33) : MA i k + BitVec.ofNat 64 (4 * d) = MA i (k + d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, MA_toNat h, MA_toNat (by omega), BitVec.toNat_ofNat]; omega

theorem MA4 {i : Nat} (h : i < 2 ^ 29) : MA i 0 + 4 = MA i 1 := MA_add (d := 1) (by omega)
theorem MA8 {i : Nat} (h : i < 2 ^ 29) : MA i 0 + 8 = MA i 2 := MA_add (d := 2) (by omega)
theorem MA12 {i : Nat} (h : i < 2 ^ 29) : MA i 0 + 12 = MA i 3 := MA_add (d := 3) (by omega)
theorem MA16 {i : Nat} (h : i < 2 ^ 29) : MA i 0 + 16 = MA i 4 := MA_add (d := 4) (by omega)
theorem MA20 {i : Nat} (h : i < 2 ^ 29) : MA i 0 + 20 = MA i 5 := MA_add (d := 5) (by omega)

theorem MA_idx {i k j : Nat} (h : 8 * i + 4 * (k + j) < 2 ^ 33) : MA i k + nw j <<< (2 : Nat) = MA i (k + j) := by
  rw [← MA_add h]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega

/-- The index in a reference. -/
theorem cref_and {i : Nat} (h : i < 2 ^ 29) : cref i &&& 1073741823 = nw i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, cref_toNat (by omega), show (1073741823 : W).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega)]; omega

/-- `MADR`. -/
theorem madr {i : Nat} (h : i < 2 ^ 29) : (265214230528 : W) + (cref i &&& 1073741823) <<< (3 : Nat) = MA i 0 := by rw [cref_and h, MA_zero h]

theorem cref_or {i : Nat} (h : i < 2 ^ 29) : nw i ||| 1073741824 = cref i := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (nw i).toNat = i := nw_toNat (by omega)
  rw [BitVec.toNat_or, h1, cref_toNat (by omega), show (1073741824 : W).toNat = 2 ^ 30 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

theorem MA_al {i k : Nat} (h : 8 * i + 4 * k < 2 ^ 33) : (MA i k).toNat % 4 = 0 := by rw [MA_toNat h]; omega

/-! ## The next free index -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ}

/-- **`m_new`**: the next free index moves by `z` (8 bytes each). -/
theorem m_new_wp (hX : ∀ w s, X (nm [69, 114, 114]) w s) {mp : Nat} (hp : ld64 C s.mem MPc = some (nw mp)) (hmp : mp ≤ 520093760) {a : W} (ha : a.toNat < 2 ^ 34) :
    wp (Nm.l_m_new C a) (fun w s' => ∃ z, z = (a.toNat + 7) / 8 ∧ w = cref mp ∧ mp + z ≤ 520093696 ∧ s'.mem = upd1 s.mem MPc (nw (mp + z)) ∧ s'.ffi = s.ffi) X s := by
  have hd : C.dom MPc = true := by
    unfold ld64 at hp; by_cases c : C.dom MPc = true
    · exact c
    · rw [ite_eq_right c] at hp; exact nomatch hp
  have e7 : (7 : W).toNat = 7 := rfl
  have eM : (520093696 : W).toNat = 520093696 := rfl
  have e1 : (nw mp).toNat = mp := nw_toNat (by omega)
  have e2 : nw mp + (a + 7) >>> (3 : Nat) = nw (mp + (a.toNat + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [nw_toNat (by omega), BitVec.toNat_add, e1, BitVec.toNat_ushiftRight, BitVec.toNat_add, e7, Nat.shiftRight_eq_div_pow]; omega
  have e3 : (nw (mp + (a.toNat + 7) / 8)).toNat = mp + (a.toNat + 7) / 8 := nw_toNat (by omega)
  unfold Nm.l_m_new
  show wp (Nm.s_m_new C _).1 _ _ _
  dsimp only [Nm.s_m_new]
  refine wp_ev hp ?_
  rw [e2]
  refine wp_ite (fun _ => wp_throw (hX _ _)) fun hc => ?_
  have hc : ¬ (520093696 < mp + (a.toNat + 7) / 8) := fun q => hc (by show (520093696 : W).toNat < _; rw [eM, e3]; exact q)
  exact wp_st64 hd (wp_pure ⟨_, rfl, cref_or (by omega), by omega, rfl, rfl⟩)
end

/-! ## Entries of an environment -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot' : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot' S).A} {ty : Gh} {b b' kb : W} {s s' : St σ} {I : IdMap} {fs : State}

/-- The object behind a reference. -/
theorem MW.at {σm : MSt} {mp : Nat} {ep sh : W} {m : W → W} (h : MW C σm mp ep sh m I fs) {i : Nat} {e : MEnt} (hi : σm i = some e) : ObjOK C σm m I fs i e ∧ 229376 ≤ i ∧ 0 < e.sz ∧ i + e.sz ≤ mp :=
  ⟨h.obj.ok i e hi, h.obj.rng i e hi⟩

/-- An entry of a list of entries. -/
theorem EntsM.get {σm : MSt} {es : List W} {Es : List NM.Val} (h : EntsM σm I fs es Es) {j : Nat} (hj : j < es.length) : ∃ w, es[j]? = some w ∧ EntM σm I fs w (Es.getD j .dummy) := by
  refine ⟨es[j], List.getElem?_eq_getElem hj, h.2 j _ _ (List.getElem?_eq_getElem hj) ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := h.1; omega)]; rfl

theorem slot_append_left {l l' : List NM.Val} {k : Nat} (h : k < l.length) : slot (l ++ l') k = slot l k := by
  unfold NM.slot; rw [List.getElem?_append_left h]
theorem slot_append_right {l l' : List NM.Val} {k : Nat} (h : l.length ≤ k) : slot (l ++ l') k = slot l' (k - l.length) := by
  unfold NM.slot; rw [List.getElem?_append_right h]

/-- A slot of a frame. -/
theorem slot_absF {fs : State} (hwf : fs.WF) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (k : Nat) : slot (absF fs f).slots k = absV fs (frLookup fs f k) := by
  unfold NM.slot frLookup
  rw [NM.L2.absF_of hf, NM.L2.kidsF_of hf]
  simp only [List.getElem?_map]
  cases fr.slots[k]? with
  | none => exact (NM.L2.absV_zero hwf).symm
  | some x => rfl

theorem slot_nil (k : Nat) : slot [] k = .dummy := by unfold NM.slot; simp
theorem slot_rev {Es : List NM.Val} {k : Nat} (h : k < Es.length) : slot Es.reverse k = Es.getD (Es.length - 1 - k) .dummy := by
  unfold NM.slot; rw [List.getD_eq_getElem?_getD, List.getElem?_reverse h]

/-- **`m_peek`**: the entry `k` of an environment. -/
theorem m_peek_wp (h : EPre (lvlSvc hctx hD hX slot' S) T nn ty b s I fs) {σm : MSt} {mp : Nat} {ep sh : W} (hM : MW C σm mp ep sh s.mem I fs) {k : W} {y : W} {ii : Nat} {l : List NM.Val}
    (hk : k.toNat < 2 ^ 32) (hy : EnvM σm I fs y ii l) :
    wp (Nm.l_m_peek C k y) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ EntM σm I fs w (slot l k.toNat)) X s := by
  have eF : (2147483648 : W).toNat = 2147483648 := rfl
  have e0 : (0 : W).toNat = 0 := rfl
  have hid := h.wf
  unfold Nm.l_m_peek
  show wp (Nm.s_m_peek C _ _).1 _ _ _
  dsimp only [Nm.s_m_peek]
  refine wp_retS (wp_seqS (wp_while (fun vs s1 => ∃ (k1 y1 : W) (ii1 : Nat) (l1 : List NM.Val), vs = [k1, y1] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ k1.toNat < 2 ^ 32 ∧ EnvM σm I fs y1 ii1 l1 ∧
    slot l1 k1.toNat = slot l k.toNat) ?_ ⟨k, y, ii, l, rfl, rfl, rfl, hk, hy, rfl⟩))
  rintro vs s1 ⟨k1, y1, ii1, l1, rfl, hm, hf, hk1, hy1, he⟩
  refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
  have hm : s1.dec.mem = s.mem := hm
  have hf : s1.dec.ffi = s.ffi := hf
  generalize hs2 : s1.dec = s2 at hm hf ⊢
  show wp (if (2147483648 : W) ≤ y1 then _ else _) _ _ _
  rw [← he]
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S1, F1, hMa⟩ := hp.evm.mach
  cases hy1 with
  | nil hy0 =>
    subst hy0
    rw [slot_nil]
    refine wp_ite (fun q => absurd (show (2147483648 : W).toNat ≤ (0 : W).toNat from q) (by rw [eF, e0]; omega)) fun _ => ?_
    show wp (if (0 : W) = 0 then _ else _) _ _ _
    rw [ite_eq_left rfl]
    exact wp_pure ⟨hm, hf, .inl ⟨rfl, rfl⟩⟩
  | @frame f fr hfr hy0 =>
    subst hy0
    obtain ⟨-, i1, i2, i3⟩ := hMa.st.fr_id (Array.getElem?_eq_some_iff.mp hfr).1
    refine wp_ite (fun _ => ?_) fun q => absurd (show (2147483648 : W).toNat ≤ (I.F f).toNat by rw [eF]; omega) q
    show wp ((Nm.l_fr_lookup C (I.F f) k1).call _ _) _ _ _
    refine wp_call ((lookup_eng (s := s2.dec) ((h.at (s' := s2.dec) hm hf)) hfr k1).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s3 ⟨q1, q2, rfl⟩
    refine wp_pure ⟨q1.trans hm, q2.trans hf, ?_⟩
    have hsl : slot (absF fs f).slots k1.toNat = absV fs (frLookup fs f k1.toNat) := slot_absF hid hfr _
    rw [hsl]
    by_cases c : frLookup fs f k1.toNat = 0
    · left; rw [c]; exact ⟨h.v0, NM.L2.absV_zero hid⟩
    · exact .inr (.val ⟨Nat.pos_of_ne_zero c, NM.L2.frLookup_lt hid hfr _⟩ rfl)
  | @chunk i _ _ z hi hy0 h1 hσ =>
    subst hy0
    have ci := cref_toNat (i := i) (by omega)
    refine wp_ite (fun q => absurd (show (2147483648 : W).toNat ≤ (cref i).toNat from q) (by rw [eF, ci]; omega)) fun _ => ?_
    show wp (if cref i = 0 then _ else _) _ _ _
    rw [ite_eq_right fun q => by have := congrArg BitVec.toNat q; rw [ci, e0] at this; omega]
    obtain ⟨⟨es, p, jj, l0, Es, a0, a1, a2, a3, b1, b2, b3, b4, b5, b6, -⟩, r1, r2, r3⟩ := hM.at hσ
    have r3 : i + z ≤ mp := r3
    have hhi := hM.hi
    have hel := b4.1
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [madr hi, MA4 hi, MA12 hi, MA8 hi]
    refine wp_ev (by rw [hm]; exact a1) ?_
    have hn : (nw es.length).toNat = es.length := nw_toNat (by omega)
    refine wp_ite (fun q => ?_) fun q => ?_
    · have q : k1.toNat < es.length := by have : k1.toNat < (nw es.length).toNat := q; rwa [hn] at this
      have hj : es.length - 1 - k1.toNat < es.length := by omega
      obtain ⟨w, w1, w2⟩ := b4.get hj
      have ea : nw es.length - 1 - k1 = nw (es.length - 1 - k1.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [nw_toNat (by omega), BitVec.toNat_sub, BitVec.toNat_sub, hn, show (1 : W).toNat = 1 from rfl]; omega
      rw [ea, MA_idx (by omega)]
      refine wp_ev (by rw [hm]; exact a3 _ w w1) (wp_pure ⟨hm, hf, ?_⟩)
      rw [b6, slot_append_left (by rw [List.length_reverse]; omega), slot_rev (by omega), ← hel]; exact w2
    · have q : es.length ≤ k1.toNat := by
        have : ¬ k1.toNat < (nw es.length).toNat := q
        rw [hn] at this; omega
      refine wp_ev (by rw [hm]; exact a2) (wp_pure ⟨_, _, jj, l0, rfl, hm, hf, ?_, b5, ?_⟩)
      · rw [BitVec.toNat_sub, hn]; omega
      · rw [b6, slot_append_right (by rw [List.length_reverse]; omega), List.length_reverse, ← hel]
        congr 1
        rw [BitVec.toNat_sub, hn]; omega
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.m_peek_wp
