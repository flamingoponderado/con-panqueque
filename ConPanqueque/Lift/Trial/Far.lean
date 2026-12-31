import ConPanqueque.Lift.Trial.Mach

/-!
# Trial: reading a frame

`FarRep`: the far cells in memory (32 B each: value, next cell, skip pointer, length, depth).
**`far_lookup_wp`**: `far_lookup` reads the list a far id denotes.  **`fr_lookup_wp`**: `fr_lookup` is `frLookup`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (FRec FW FCell FRep FarOK farL farL_cell farL_zero farGo get_of_lt)

variable {σ : Type}

structure FarRow (C : Ctx) (m : W → W) (I : IdMap) (nv c : Nat) (x : FCell) : Prop where
  v : ld32 C m (rowC c) = some (I.V x.v)
  next : ld32 C m (rowC c + 4) = some (nw x.next)
  jump : ld32 C m (rowC c + 8) = some (nw x.jump)
  len : ld32 C m (rowC c + 12) = some (nw x.len)
  vd : ∃ d, ld32 C m (rowC c + 16) = some d
  lt : x.v < nv

structure FarRep (C : Ctx) (m : W → W) (I : IdMap) (nv : Nat) (cells : Array FCell) : Prop where
  sz : cells.size ≤ 2 ^ 25
  row : ∀ c x, 0 < c → cells[c]? = some x → FarRow C m I nv c x

theorem farL_len {cells : Array FCell} (c : Nat) : (farL cells c).length ≤ c := by
  have : ∀ (n c : Nat), (farGo cells n c).length ≤ n := by
    intro n
    induction n with
    | zero => intro c; exact Nat.le_refl _
    | succ n ih =>
      intro c
      unfold farGo
      split
      · exact Nat.zero_le _
      · split
        · exact Nat.zero_le _
        · rename_i x _; have := ih x.next; simp only [List.length_cons]; omega
  exact this c c

/-- **`far_lookup`** reads the far list. -/
theorem far_lookup_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {I : IdMap} {nv : Nat} {cells : Array FCell}
    (h : FarRep C s.mem I nv cells) (hok : FarOK cells) (h0 : I.V 0 = 0) {c : Nat} (hc : c < cells.size) (k : W) :
    wp (Nm.l_far_lookup C (nw c) k) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
      w = I.V ((farL cells c).getD k.toNat 0)) X s := by
  have hsz := h.sz
  have small : ∀ x : Nat, x < 2 ^ 32 → (nw x).toNat = x := fun x hx => nw_toNat hx
  have nz : ∀ x : Nat, x < 2 ^ 32 → 0 < x → nw x ≠ 0 := fun x hx h1 e => by
    have := congrArg BitVec.toNat e; rw [small x hx] at this
    have z : (0 : W).toNat = 0 := rfl
    omega
  unfold Nm.l_far_lookup
  show wp (Nm.s_far_lookup C _ _).1 _ _ _
  dsimp only [Nm.s_far_lookup]
  refine wp_ite (fun e => wp_pure ⟨rfl, rfl, ?_⟩) fun hne => ?_
  · have : c = 0 := by
      have := congrArg BitVec.toNat e; rw [small c (by omega)] at this; exact this
    subst this; rw [farL_zero]; exact h0.symm
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun e => hne (by subst e; rfl)
  obtain ⟨x, hx⟩ := get_of_lt hc
  have hlen := hok.len c x hx hc0
  have hll := farL_len (cells := cells) c
  refine wp_ev (a := nw x.len) (h.row c x hc0 hx).len ?_
  refine wp_ite (fun hle => wp_pure ⟨rfl, rfl, ?_⟩) fun hgt => ?_
  · have hle : (nw x.len).toNat ≤ k.toNat := hle
    rw [small _ (by omega)] at hle
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact h0.symm
  have hgt : ¬ (nw x.len).toNat ≤ k.toNat := hgt
  rw [small _ (by omega)] at hgt
  have esub : nw x.len - k = nw (x.len - k.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [small _ (by omega), BitVec.toNat_sub, small _ (by omega)]
    omega
  rw [esub]
  refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ (t c' : Nat) (y : W), vs = [nw t, y, nw c', k] ∧
      s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ 0 < c' ∧ c' < cells.size ∧ 1 ≤ t ∧ t ≤ (farL cells c').length ∧
      (farL cells c').getD ((farL cells c').length - t) 0 = (farL cells c).getD k.toNat 0) ?_
    ⟨_, c, _, rfl, rfl, rfl, hc0, hc, by omega, by omega, by congr 1; omega⟩))
  rintro vs ⟨m', clk, f'⟩ ⟨t, c', y, rfl, rfl, rfl, c0, c1, t1, t2, hR⟩
  refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => ?_⟩
  obtain ⟨z, hz⟩ := get_of_lt c1
  have hr := h.row c' z c0 hz
  have hzl := hok.len c' z hz c0
  have hzll := farL_len (cells := cells) c'
  have hdec := hok.dec c' z hz c0
  have hL := farL_cell hok.dec hz c0
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine wp_ev (a := nw z.len) hr.len (wp_ite (fun e => ?_) fun hne => ?_)
  · have e := congrArg BitVec.toNat e
    rw [small _ (by omega), small _ (by omega)] at e
    refine wp_ev (a := I.V z.v) hr.v (wp_pure ⟨rfl, rfl, ?_⟩)
    rw [← hR, ← e, hzl, Nat.sub_self, hL]; rfl
  have hne' : z.len ≠ t := fun e => hne (by rw [e])
  -- the next cell
  have hnext : 0 < z.next ∧ z.next < cells.size ∧ t ≤ (farL cells z.next).length ∧
      (farL cells z.next).getD ((farL cells z.next).length - t) 0 = (farL cells c).getD k.toNat 0 := by
    have hnl : (farL cells z.next).length = (farL cells c').length - 1 := by rw [hL]; simp
    refine ⟨Nat.pos_of_ne_zero fun e => ?_, by omega, by omega, ?_⟩
    · rw [e, farL_zero] at hnl; simp at hnl; omega
    · rw [← hR, hnl, show (farL cells c').length - t = ((farL cells c').length - 1 - t) + 1 by omega, hL]; simp
  refine wp_ev (a := nw z.jump) hr.jump (wp_popS ?_)
  have go : ∀ st : St σ, st.mem = s.mem → st.ffi = s.ffi → wp (PM.ev (fun s => ld32 C s.mem (rowC c' + 4)) fun v =>
      PM.pure (SR.norm [0, nw z.jump, nw t, y, v, k])) (popQ (fun vs => vs.tail.tail) (loopQ
        (fun vs s' => ∃ (t c' : Nat) (y : W), vs = [nw t, y, nw c', k] ∧
          s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ 0 < c' ∧ c' < cells.size ∧ 1 ≤ t ∧ t ≤ (farL cells c').length ∧
          (farL cells c').getD ((farL cells c').length - t) 0 = (farL cells c).getD k.toNat 0)
        (seqQ (fun _ => PM.pure (SR.retv 0)) (retQ fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
          w = I.V ((farL cells c).getD k.toNat 0)) X))) X st := by
    intro st e1 e2
    refine wp_ev (a := nw z.next) (by rw [e1]; exact hr.next) (wp_pure ⟨t, z.next, y, rfl, e1, e2, hnext.1, hnext.2.1, t1,
      hnext.2.2.1, hnext.2.2.2⟩)
  refine wp_seqS (wp_ite (fun _ => wp_pure (go _ rfl rfl)) fun hj => ?_)
  have hj0 : 0 < z.jump := Nat.pos_of_ne_zero fun e => hj (by rw [e]; rfl)
  obtain ⟨hjc, d, hd, hjl⟩ := (hok.jump c' z hz c0).resolve_left (by omega)
  obtain ⟨j, hj'⟩ := get_of_lt (show z.jump < cells.size by omega)
  have hjr := h.row _ j hj0 hj'
  have hjlen := hok.len _ j hj' hj0
  have hjll := farL_len (cells := cells) z.jump
  refine wp_ev (a := nw j.len) hjr.len (wp_ite (fun hle => wp_pure ?_) fun _ => wp_pure (go _ rfl rfl))
  have hle : (nw t).toNat ≤ (nw j.len).toNat := hle
  rw [small _ (by omega), small _ (by omega)] at hle
  refine wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => wp_pure ⟨t, z.jump, y, rfl, rfl, rfl, hj0, by omega, t1, by omega, ?_⟩
  have hdl : (farL cells z.jump).length = (farL cells c').length - d := by rw [hjl]; simp
  rw [← hR, hdl, hjl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2; omega

/-! ### The lookup in a frame -/

open NM.L2 (fPack fLookupW popLoop popBelow lowClr maskLow popLoop_eq popBelow_lowClr popBelow_le popBelow_mod
  popBelow_maskLow testBit_maskLow word_mod fLookupW_pack fPack_word_lt frLookup kidsF kidsF_of) in
/-- The entry of a slot that is present is one of the row's. -/
theorem ent_lt (slots : List Nat) {i : Nat} (hi : i < 63) (hb : ((fPack slots).word >>> i) &&& 1 ≠ 0) :
    popLoop 64 ((fPack slots).word &&& ((1 <<< i) - 1)) < (fPack slots).entries.length := by
  have hbit : (fPack slots).low.testBit i = true := by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at hb
    have h1 : (fPack slots).word / 2 ^ i % 2 = (fPack slots).low / 2 ^ i % 2 := by
      have e1 := word_mod (p := fPack slots) (i := i + 1) (by omega)
      have a1 : (fPack slots).word % 2 ^ (i + 1) / 2 ^ i = (fPack slots).word / 2 ^ i % 2 := by
        rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self _ _ _
      have a2 : (fPack slots).low % 2 ^ (i + 1) / 2 ^ i = (fPack slots).low / 2 ^ i % 2 := by
        rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self _ _ _
      rw [← a1, ← a2, e1]
    rw [h1] at hb
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_two_eq_zero_or_one ((fPack slots).low / 2 ^ i)
    simp only [decide_eq_true_eq]; omega
  have hcnt : popLoop 64 ((fPack slots).word &&& ((1 <<< i) - 1)) = popBelow (fPack slots).low i := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, word_mod (by omega)]
    have hlt : (fPack slots).low % 2 ^ i < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos i)) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [popLoop_eq 64 _ 64 hlt (popBelow_le 64 _), popBelow_mod i 64 _ (by omega)]
  rw [hcnt]
  have key : ∀ (xs : List Nat) (i : Nat), (maskLow xs).testBit i = true →
      popBelow (maskLow xs) i < (xs.filter (· ≠ 0)).length := by
    intro xs i h
    rw [testBit_maskLow, decide_eq_true_eq] at h
    have hl : i < xs.length := Decidable.byContradiction fun hn => h (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hd : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hl
    have hv : xs[i] ≠ 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at h; exact h
    rw [popBelow_maskLow]
    conv => rhs; rw [← List.take_append_drop i xs, List.filter_append, List.length_append, hd]
    rw [List.filter_cons_of_pos (by simpa using hv), List.length_cons]; omega
  exact key _ _ hbit

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- The row of a frame in use. -/
theorem Mach.row {m : W → W} (h : Mach C m I S F cells nn fs ty) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) :
    ∃ w, FRep cells w fr ∧ FRow C m (I.F f) (fkey I w) := by
  obtain ⟨w, hw, hk⟩ := h.st.ff.row f fr hf
  obtain ⟨hi, -⟩ := h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  exact ⟨w, hw, hk ▸ h.st.fra.rows _ hi⟩

open NM.L2 (fPack fLookupW popLoop popBelow lowClr popLoop_eq popBelow_lowClr popBelow_le fLookupW_pack
  fPack_word_lt frLookup kidsF_of) in
/-- **`fr_lookup`** is `frLookup`. -/
theorem fr_lookup_wp {s : St σ} (h : Mach C s.mem I S F cells nn fs ty) (hfar : FarRep C s.mem I fs.vals.size cells)
    {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (i : W) :
    wp (Nm.l_fr_lookup C (I.F f) i) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
      w = I.V (frLookup fs f i.toNat)) X s := by
  obtain ⟨w, ⟨w1, w2, w3, w4, w5⟩, hrow⟩ := h.row hf
  obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  have r0 : (rowF (I.F f)).toNat = 8 * (I.F f).toNat := rowF_toNat (by omega)
  have hlook : frLookup fs f i.toNat = fLookupW w.mask w.ents (farL cells w.far) i.toNat := by
    rw [w2, w3, w5, fLookupW_pack]
    unfold frLookup; rw [kidsF_of hf, List.getD_eq_getElem?_getD]
  have hmask : (BitVec.ofNat 64 w.mask).toNat = w.mask := by
    rw [BitVec.toNat_ofNat, w2, Nat.mod_eq_of_lt (fPack_word_lt _)]
  rw [hlook]
  unfold Nm.l_fr_lookup
  show wp (Nm.s_fr_lookup C _ _).1 _ _ _
  dsimp only [Nm.s_fr_lookup]
  have e63 : (63 : W).toNat = 63 := rfl
  refine wp_retS (wp_seqS (wp_ite (fun hi => ?_) fun hi => wp_pure ?_))
  · have hi : i.toNat < 63 := hi
    refine wp_ev (a := BitVec.ofNat 64 w.mask) hrow.fm ?_
    refine wp_ite (fun _ => ?_) fun hn => absurd (show i.toNat < 64 by omega) hn
    have hbit : ((BitVec.ofNat 64 w.mask >>> i.toNat) &&& 1 = 0) ↔ ((w.mask >>> i.toNat) &&& 1 = 0) := by
      constructor
      · intro e; have := congrArg BitVec.toNat e
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hmask] at this; exact this
      · intro e; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hmask]; exact e
    unfold fLookupW
    rw [ite_eq_left hi]
    refine wp_ite (fun e => wp_pure ⟨rfl, rfl, ?_⟩) fun hne => ?_
    · rw [ite_eq_left (hbit.mp e)]; exact h.v0.symm
    have hne' := fun e => hne (hbit.mpr e)
    rw [ite_eq_right hne']
    refine wp_ite (fun _ => ?_) fun hn => absurd (show i.toNat < 64 by omega) hn
    have hcl := ent_lt fr.slots hi (w2 ▸ hne')
    rw [← w2, ← w3] at hcl
    have hle := hrow.len
    simp only [fkey, List.length_map] at hle
    have hents := hrow.ents
    have p36 : (rowF (I.F f) + 36).toNat = 8 * (I.F f).toNat + 36 := by rw [← r0]; exact addK _ 36 (by omega)
    generalize hx0 : w.mask &&& ((1 <<< i.toNat) - 1) = x0 at hcl ⊢
    have hxlt : x0 < 2 ^ 64 := by
      rw [← hx0]; exact Nat.lt_of_le_of_lt Nat.and_le_left (by rw [← hmask]; exact BitVec.isLt _)
    have hpop := popLoop_eq 64 x0 64 hxlt (popBelow_le 64 _)
    -- the count gets a name: otherwise Lean evaluates it
    obtain ⟨cnt, hc0, hc1, hc2⟩ : ∃ cnt : Nat → Nat, popBelow x0 64 = cnt x0 ∧ cnt 0 = 0 ∧
        ∀ x, 0 < x → x < 2 ^ 64 → cnt x = 1 + cnt (lowClr x) :=
      ⟨fun x => popBelow x 64, rfl, NM.L2.popBelow_zero 64, fun x h1 h2 => popBelow_lowClr 64 x h1 h2⟩
    rw [hpop, hc0] at hcl ⊢
    clear hpop hc0
    have hxw : (BitVec.ofNat 64 w.mask &&& (1 : W) <<< i.toNat - 1).toNat = x0 := by
      have e1 : (1 : W).toNat = 1 := rfl
      have hp : 2 ^ i.toNat < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) hi
      have hp0 := Nat.two_pow_pos i.toNat
      have e2 : ((1 : W) <<< i.toNat).toNat = 2 ^ i.toNat := by
        rw [BitVec.toNat_shiftLeft, e1, Nat.shiftLeft_eq]; omega
      rw [BitVec.toNat_and, hmask, ← hx0, Nat.one_shiftLeft]
      congr 1
      rw [BitVec.toNat_sub, e2, e1]; omega
    refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ (j : Nat) (x : W), vs = [slot4 (rowF (I.F f) + 36) j, x,
        BitVec.ofNat 64 w.mask, I.F f, i] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ cnt x.toNat + j = cnt x0) ?_
      ⟨0, _, by rw [slot4_zero]; rfl, rfl, rfl, by rw [hxw, Nat.add_zero]⟩))
    rintro vs ⟨m', clk, f'⟩ ⟨j, x, rfl, rfl, rfl, hj⟩
    refine ⟨x, rfl, fun e => ?_, fun hx => wp_pure ?_⟩
    · subst e
      have hz : cnt (0 : W).toNat = 0 := hc1
      have hjj : j = cnt x0 := by omega
      subst hjj
      have hg : (w.ents.map I.V)[cnt x0]? = some (I.V (w.ents.getD (cnt x0) 0)) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hcl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl]; rfl
      exact wp_ev (a := I.V (w.ents.getD (cnt x0) 0)) (hents.rd _ _ hg) (wp_pure ⟨rfl, rfl, rfl⟩)
    · have hx' : 0 < x.toNat := Nat.pos_of_ne_zero fun e => hx (BitVec.eq_of_toNat_eq e)
      have hs := hc2 x.toNat hx' x.isLt
      have el : (x &&& x - 1).toNat = lowClr x.toNat := by
        have e1 : (1 : W).toNat = 1 := rfl
        have := x.isLt
        unfold lowClr
        rw [BitVec.toNat_and, BitVec.toNat_sub, e1]; congr 1; omega
      refine ⟨j + 1, x &&& x - 1, ?_, rfl, rfl, by rw [el]; omega⟩
      have : slot4 (rowF (I.F f) + 36) j + 4 = slot4 (rowF (I.F f) + 36) (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        have e4 : (4 : W).toNat = 4 := rfl
        simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat, e4]; omega
      rw [← this]; rfl
  · have hi : ¬ i.toNat < 63 := hi
    unfold fLookupW
    rw [ite_eq_right hi]
    show wp _ _ _ _
    refine wp_ev (a := nw w.far) hrow.far (wp_call ((far_lookup_wp (s := s.dec) hfar h.st.ff.far h.v0 w4 (i - 63)).imp ?_
      fun _ _ _ x => wp_throw x))
    rintro r s' ⟨e1, e2, rfl⟩
    refine wp_pure ⟨e1, e2, ?_⟩
    have : (i - 63).toNat = i.toNat - 63 := by rw [BitVec.toNat_sub, e63]; have := i.isLt; omega
    rw [this]

end

end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.far_lookup_wp
#print axioms ConPanqueque.Lift.Stores.fr_lookup_wp
