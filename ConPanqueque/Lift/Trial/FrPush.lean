import ConPanqueque.Lift.Trial.FarCons

/-!
# Trial: the frame with a new innermost binding

`FRep.push`: the row `fr_make_slow` builds for a new innermost slot holds the trimmed frame.
`Mach.far_grow`: the machine stays when the far cells grow; `FarTab.frame`: the table of the cells stays when its words do.
-/

namespace NM.L2

/-- `fPack_trim` for a list whose far part is canonical. -/
theorem fPack_trim' (m : Mask) {xs : List Nat} (hn : m.ovf = true → NoTrail (xs.drop 63)) :
    (fPack (trimGoI m 0 xs)).low = m.low &&& (fPack xs).low ∧
    (fPack (trimGoI m 0 xs)).entries = (keepL m.low (xs.take 63)).filter (· ≠ 0) ∧
    (fPack (trimGoI m 0 xs)).far = (if m.ovf then xs.drop 63 else []) := by
  have hslot : ∀ i, ((trimGoI m 0 xs).take 63).getD i 0 =
      if i < 63 then (if m.low.testBit i then xs.getD i 0 else 0) else 0 := by
    intro i
    rw [take_getD, trimGoI_getD, Nat.zero_add]
    by_cases hi : i < 63
    · simp only [hi, ↓reduceIte, Mask.keep]
    · simp only [hi, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · unfold fPack
    dsimp only
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [testBit_maskLow, Nat.testBit_and, testBit_maskLow, hslot, take_getD]
    by_cases hi : i < 63
    · simp only [hi, ↓reduceIte]
      cases m.low.testBit i <;> simp
    · simp only [hi, ↓reduceIte]
      simp
  · unfold fPack
    dsimp only
    refine filter_congr_getD _ _ fun i => ?_
    rw [hslot, keepL_getD, take_getD]
    by_cases hi : i < 63
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      split <;> rfl
  · refine ext_getD _ _ ((trimGoI_noTrail m xs 0).drop 63) ?_ fun i => ?_
    · split
      · rename_i q; exact hn q
      · exact NoTrail.nil
    · show ((trimGoI m 0 xs).drop 63).getD i 0 = _
      rw [drop_getD, trimGoI_getD, Nat.zero_add]
      have hk : m.keep (63 + i) = m.ovf := by
        unfold Mask.keep; rw [ite_eq_right (by omega)]
      rw [hk]
      cases m.ovf
      · simp
      · simp

/-- The far list under one more slot. -/
theorem drop62 {xs : List Nat} (hn : NoTrail xs) :
    xs.drop 62 = if xs.getD 62 0 = 0 ∧ xs.drop 63 = [] then [] else xs.getD 62 0 :: xs.drop 63 := by
  have h1 := drop_getD xs 62 0
  have h2 : (xs.drop 62).drop 1 = xs.drop 63 := by rw [List.drop_drop]
  have h3 := hn.drop 62
  cases hd : xs.drop 62 with
  | nil => rw [hd] at h1 h2; rw [← h2, ← h1]; simp
  | cons y ys =>
    rw [hd] at h1 h2 h3
    simp only [Nat.add_zero, List.getD_cons_zero] at h1
    simp only [List.drop_succ_cons, List.drop_zero] at h2
    rw [← h2, ← h1]
    split
    · rename_i q
      obtain ⟨rfl, rfl⟩ := q
      exact absurd rfl h3
    · rfl

/-- Slot 62 of a row: the last entry, where the mask has bit 62. -/
theorem slot62 (xs : List Nat) : (maskLow (xs.take 63)).testBit 62 = decide (xs.getD 62 0 ≠ 0) ∧
    (xs.getD 62 0 ≠ 0 → 0 < ((xs.take 63).filter (· ≠ 0)).length ∧
      ((xs.take 63).filter (· ≠ 0))[((xs.take 63).filter (· ≠ 0)).length - 1]? = some (xs.getD 62 0)) := by
  refine ⟨by rw [testBit_maskLow, take_getD, ite_eq_left (by decide)], fun h => ?_⟩
  have hl : 62 < xs.length := Nat.lt_of_not_le fun c => h (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none c]; rfl)
  have e : xs.take 63 = xs.take 62 ++ [xs.getD 62 0] := by
    rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  have e2 : (xs.take 63).filter (· ≠ 0) = (xs.take 62).filter (· ≠ 0) ++ [xs.getD 62 0] := by
    rw [e, List.filter_append, List.filter_cons (xs := []), ite_eq_left (decide_eq_true h)]; rfl
  rw [e2]
  refine ⟨by simp, by simp⟩

/-- **The row `fr_make_slow` hands to `fr_commit` for a new innermost slot `z`.** -/
def fPushW (nm : Nat) (lp : Bool) (z far : Nat) (w : FW) : FW where
  inst := if lp then w.inst else 0
  mask := (if far ≠ 0 then 2 ^ 63 else 0) + 2 * ((nm % 2 ^ 63) / 2 &&& w.mask % 2 ^ 63) + (if z = 0 then 0 else nm % 2)
  far := far
  ents := (if z ≠ 0 ∧ nm % 2 = 1 then [z] else []) ++ selE 63 (w.mask % 2 ^ 63) ((nm % 2 ^ 63) / 2) w.ents

theorem FRep.push {cells cells' : Array FCell} (hc' : FarOK cells') {w : FW} {fr : FRec}
    (h : FRep cells w fr) (hn : NoTrail fr.slots) (nm : Nat) (lp : Bool) {z far : Nat}
    (hf : far < cells'.size) (hl : farL cells' far = if 2 ^ 63 ≤ nm then fr.slots.drop 62 else []) :
    FRep cells' (fPushW nm lp z far w)
      ⟨if lp then fr.inst else 0, trimGoI (Mask.ofWord nm) 0 (z :: fr.slots)⟩ := by
  obtain ⟨h1, h2, h3, -, -⟩ := h
  generalize fr.slots = xs at *
  obtain ⟨t1, t2, t3⟩ := fPack_trim' (Mask.ofWord nm) (xs := z :: xs) (fun _ => by
    rw [List.drop_succ_cons]; exact hn.drop 62)
  rw [List.drop_succ_cons] at t3
  rw [List.take_succ_cons] at t2
  have hlow : w.mask % 2 ^ 63 = maskLow (xs.take 63) := by
    rw [h2]; exact FPk.word_low (fPack_low_lt _)
  have ho : (Mask.ofWord nm).ovf = decide (2 ^ 63 ≤ nm) := rfl
  have hml : (Mask.ofWord nm).low = nm % 2 ^ 63 := rfl
  have hlt : nm % 2 ^ 63 / 2 < 2 ^ 62 := by omega
  have hfar : farL cells' far = (fPack (trimGoI (Mask.ofWord nm) 0 (z :: xs))).far := by
    rw [hl, t3, ho]; simp
  have hov : (fPack (trimGoI (Mask.ofWord nm) 0 (z :: xs))).ovf = decide (far ≠ 0) := by
    show (!(fPack (trimGoI (Mask.ofWord nm) 0 (z :: xs))).far.isEmpty) = _
    rw [← hfar]
    by_cases h0 : far = 0
    · subst h0; simp [farL_zero]
    · have := hc'.ne_nil hf (Nat.pos_of_ne_zero h0)
      cases hq : farL cells' far with
      | nil => exact absurd hq this
      | cons _ _ => simp [h0]
  refine ⟨by simp only [fPushW]; rw [h1], ?_, ?_, hf, hfar⟩
  · show (if far ≠ 0 then 2 ^ 63 else 0) + 2 * ((nm % 2 ^ 63) / 2 &&& w.mask % 2 ^ 63) + (if z = 0 then 0 else nm % 2) = _
    unfold FPk.word
    have hx : (fPack (z :: xs)).low = (if z = 0 then 0 else 1) + 2 * maskLow (xs.take 62) := by
      show maskLow ((z :: xs).take 63) = _
      rw [List.take_succ_cons]; rfl
    have hand : (nm % 2 ^ 63) / 2 &&& maskLow (xs.take 62) = (nm % 2 ^ 63) / 2 &&& maskLow (xs.take 63) := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, Nat.testBit_and, testBit_maskLow, testBit_maskLow, take_getD, take_getD]
      by_cases hi : i < 62
      · rw [ite_eq_left hi, ite_eq_left (show i < 63 by omega)]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    rw [t1, hov, hml, hx, and_split (nm % 2 ^ 63) (_ + _), hlow, ← hand]
    have a1 : ((if z = 0 then 0 else 1) + 2 * maskLow (xs.take 62)) / 2 = maskLow (xs.take 62) := by split <;> omega
    have a2 : (nm % 2 ^ 63) % 2 * (((if z = 0 then 0 else 1) + 2 * maskLow (xs.take 62)) % 2) = if z = 0 then 0 else nm % 2 := by
      split
      · rw [show (0 + 2 * maskLow (xs.take 62)) % 2 = 0 by omega, Nat.mul_zero]
      · rw [show (1 + 2 * maskLow (xs.take 62)) % 2 = 1 by omega, Nat.mul_one]; omega
    rw [a1, a2]
    by_cases h0 : far = 0 <;> simp [h0] <;> omega
  · show (if z ≠ 0 ∧ nm % 2 = 1 then [z] else []) ++ selE 63 (w.mask % 2 ^ 63) ((nm % 2 ^ 63) / 2) w.ents = _
    have hs : selE 63 (w.mask % 2 ^ 63) ((nm % 2 ^ 63) / 2) w.ents = (keepL ((nm % 2 ^ 63) / 2) (xs.take 62)).filter (· ≠ 0) := by
      rw [hlow, h3]
      show selE 63 _ _ ((xs.take 63).filter (· ≠ 0)) = _
      rw [selE_eq _ 63 _ (by simp; omega)]
      refine filter_congr_getD _ _ fun i => ?_
      rw [keepL_getD, keepL_getD, take_getD, take_getD]
      by_cases hi : i < 62
      · rw [ite_eq_left hi, ite_eq_left (show i < 63 by omega)]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    rw [t2, hs, hml, keepL, List.filter_cons]
    have q : (nm % 2 ^ 63) % 2 = nm % 2 := by omega
    rw [q]
    by_cases hz : z = 0
    · subst hz; simp
    · by_cases hb : nm % 2 = 1 <;> simp [hz, hb]

end NM.L2

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FW FCell FRep FarOK farL internF trimGoI trimGoI_mem trimGoI_noTrail fPack_word_lt FPk.word_low fPack_low_lt)

variable {σ : Type}

/-- **The machine stays when the far cells grow.** -/
theorem Mach.far_grow {C : Ctx} {m m' : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells cells' : Array FCell} {nn : Nat} {fs : NM.L2.State}
    {ty : Gh} (h : Mach C m I S F cells nn fs ty) (hc : FarOK cells') (hs : cells.size ≤ cells'.size)
    (hs' : cells'.size ≤ 2 ^ 32) (hl : ∀ c, c < cells.size → farL cells' c = farL cells c) (hm : ∀ a, AreaS a → m' a = m a)
    (hd : ∀ dv, DvOK C m I fs.vals.size dv → FarD C m cells fs.vals.size dv → FarD C m' cells' fs.vals.size dv) : Mach C m' I S F cells' nn fs ty :=
  h.own_dep hm { h.st.ff with
      csz := hs'
      far := hc
      row := fun f fr hf => by
        obtain ⟨w, h1, h2⟩ := h.st.ff.row f fr hf
        exact ⟨w, h1.mono hs hl, h2⟩ } (by
    obtain ⟨dv, df, d1, d2⟩ := h.dep
    exact ⟨dv, df, d1.frame h.st (.refl _ _) rfl rfl fun a ha => hm a (by
        rcases ha with ha | ⟨f, hf, rfl⟩
        · exact .inl (.inl (by omega))
        · obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf
          obtain ⟨r0, -, -⟩ := h.st.fw_al hf
          exact .inr (.inl (.inl (by omega)))),
      hd dv ⟨d1.z, fun v hv => d1.lt h.st hv, fun v v0 v1 => d1.vw v (Nat.pos_of_ne_zero v0) v1⟩ d2⟩)

theorem Mach.dvok {C : Ctx} {m m' : W → W} {I : IdMap} {S : ValSt} {F : FrSt} {cells : Array FCell} {nn : Nat} {fs : NM.L2.State}
    {ty : Gh} (h : Mach C m I S F cells nn fs ty) (hm : ∀ a, AreaS a → m' a = m a) {dv : Nat → Nat} (q : DvOK C m I fs.vals.size dv) :
    DvOK C m' I fs.vals.size dv :=
  ⟨q.z, q.lt, fun v v0 v1 => by
    obtain ⟨r12, a1, a2⟩ := h.st.vw_al (Nat.pos_of_ne_zero v0) v1
    have q8 := align8_toNat (rowV (I.V v) + 12)
    exact (ld32_congr (a := rowV (I.V v) + 12) (by omega) (hm _ (.inl (.inl (by omega))))).trans (q.rd v v0 v1)⟩

/-- The table of the cells stays when its words do. -/
theorem FarTab.frame {C : Ctx} (hG : Region.Dom C) {m m' : W → W} {I I' : IdMap} {nv : Nat} {cells : Array FCell} (h : FarTab C m I cells)
    (hR : FarRep C m I nv cells) (hV : ∀ v, v < nv → I'.V v = I.V v) (hm : ∀ q, q = GFC ∨ T64.Own nFAR.d nFAR.p 25 q → m' q = m q) :
    FarTab C m' I' cells := by
  obtain ⟨h1, f, h2, h3, h4⟩ := h
  have hk : ∀ c x, 0 < c → cells[c]? = some x → farK I' x.v x.next = farK I x.v x.next := fun c x hc hx => by
    unfold farK; rw [hV _ (hR.row c x hc hx).lt]
  refine ⟨(hm _ (.inl rfl)).trans h1, f, h2.frame (layFAR hG) fun q hq => hm q (.inr hq), fun k e => ?_, fun c x hc hx => ?_⟩
  · obtain ⟨c, x, c1, c2, c3, c4⟩ := h3 k e
    exact ⟨c, x, c1, c2, c3.trans (hk c x c1 c2).symm, c4⟩
  · rw [hk c x hc hx]; exact h4 c x hc hx

/-- The words of the table and the counter are no words of the stores, the caches, the cells or the scratch stack. -/
theorem fcTab_out {q : W} (h : q = GFC ∨ T64.Own nFAR.d nFAR.p 25 q) :
    ¬ (AreaS q ∨ AreaC q ∨ AreaN q ∨ AreaFC q ∨ AreaL q ∨ AreaK q ∨ AreaT q ∨ q = GSS ∨ q = GEP) := by
  have e0 : GFC.toNat = 68719477792 := rfl
  have e3 : nFAR.d.toNat = 68719481856 := rfl
  have e4 : nFAR.p.toNat = 220924477440 := rfl
  have e1 := GSS_nat; have e2 := GEP_nat
  have hq : q.toNat = 68719477792 ∨ (68719481856 ≤ q.toNat ∧ q.toNat < 68719481920) ∨ (220924477440 ≤ q.toNat ∧ q.toNat < 221998219264) := by
    rcases h with rfl | h
    · exact .inl e0
    · unfold T64.Own at h; omega
  rintro (c | c | c | c | c | c | c | rfl | rfl)
  · have := c.cases; omega
  all_goals first | (unfold AreaC at c; omega) | (unfold AreaN at c; omega) | (unfold AreaFC at c; omega) | (unfold AreaL at c; omega) |
    (unfold AreaK at c; omega) | (unfold AreaT SSBn at c; omega) | omega

/-- The new cells' words are no words of the stores. -/
theorem FcOwn.notS {q : W} (h : FcOwn q) : ¬ AreaS q := fun c => by
  rcases h with h | h
  · have := c.cases; unfold AreaFC at h; omega
  · exact fcTab_out h (.inl c)

theorem bit62 {x : W} : (x >>> (62 : Nat) &&& 1 = 0) ↔ x.toNat.testBit 62 = false := by
  have e1 : (1 : W).toNat = 1 := rfl
  have key : (x >>> (62 : Nat) &&& 1).toNat = x.toNat / 2 ^ 62 % 2 := by
    rw [BitVec.toNat_and, e1, Nat.and_one_is_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  constructor
  · intro e; rw [e] at key
    have z : (0 : W).toNat = 0 := rfl
    exact decide_eq_false (by omega)
  · intro e
    have := of_decide_eq_false e
    exact BitVec.eq_of_toNat_eq (by rw [key, show (0 : W).toNat = 0 from rfl]; omega)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

theorem Mach.vids {m : W → W} (h : Mach C m I S F cells nn fs ty) : VIds I fs.vals.size :=
  ⟨h.v0, fun v hv => by
    rcases Nat.eq_zero_or_pos v with rfl | h0
    · rw [h.v0]; decide
    · have := h.st.vf.ids.V_hi v h0 hv; omega, fun _ _ hu hv e => h.V_inj' hu hv e⟩

/-- The word of a value's row beside its type is mapped. -/
theorem Mach.vdw {m : W → W} (h : Mach C m I S F cells nn fs ty) {x : Nat} (x0 : x ≠ 0) (x1 : x < fs.vals.size) :
    ld32 C m (rowV (I.V x) + 12) = some ((ld32 C m (rowV (I.V x) + 12)).getD 0) := by
  have v1 := h.st.vf.ids.V_lo x (Nat.pos_of_ne_zero x0) x1
  have v2 := h.st.vf.ids.V_hi x (Nat.pos_of_ne_zero x0) x1
  have q0 : (rowV (I.V x)).toNat = 32 * (I.V x).toNat := by
    simp only [rowV, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have q12 : (rowV (I.V x) + 12).toNat = 32 * (I.V x).toNat + 12 := by rw [← q0]; exact addK _ 12 (by omega)
  have q8 := align8_toNat (rowV (I.V x) + 12)
  rw [ld32_eq C _ (by omega), ite_eq_left (h.st.val.dom.lo _ (by omega) (by omega) (by omega))]; rfl

/-- What the far phase leaves: the far list of the new frame. -/
structure FarDone (C : Ctx) (s s' : St σ) (I : IdMap) (nv : Nat) (cells cells' : Array FCell) (far : Nat) (l : List Nat) : Prop where
  ffi : SameF s.ffi s'.ffi
  rep : FarRep C s'.mem I nv cells'
  tab : FarTab C s'.mem I cells'
  ok : FarOK cells'
  le : cells.size ≤ cells'.size
  old : ∀ i, i < cells.size → farL cells' i = farL cells i
  lt : far < cells'.size
  den : farL cells' far = l
  dep : ∀ dv, DvOK C s.mem I nv dv → FarD C s.mem cells nv dv → FarD C s'.mem cells' nv dv
  out : ∀ q, ¬ FcOwn q → s'.mem q = s.mem q

/-- **`fr_make_slow` with a new innermost slot `z`**: a value (`p = 1`), or none (`p = 2`). -/
theorem fr_make_slow1_wp {s : St σ} (hG : Region.Dom C) (hF : ∀ a : W, a.toNat % 8 = 0 → AreaFC a → C.dom a = true)
    (hX : ∀ w s, X (nm [69, 114, 114]) w s) (h : Mach C s.mem I S F cells nn fs ty)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hT : FarTab C s.mem I cells) (hh : DropOk s.ffi relName)
    {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (m lp p pv : W) {z : Nat} (hzl : z < fs.vals.size)
    (hp : (p = 1 ∧ pv = I.V z ∧ z ≠ 0) ∨ (p = 2 ∧ z = 0)) :
    wp (Nm.l_fr_make_slow C (I.F f) m lp p pv) (fun x s' => SameF s.ffi s'.ffi ∧ ∃ f' fs' I' F' cells',
      internF ⟨if lp ≠ 0 then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord m.toNat) 0 (z :: fr.slots)⟩ fs = .ok (f', fs') ∧
        x = I'.F f' ∧ IdExt I I' fs ∧ I'.V = I.V ∧ Mach C s'.mem I' S F' cells' nn fs' ty ∧
        FarRep C s'.mem I' fs'.vals.size cells' ∧ FarTab C s'.mem I' cells' ∧
        ∀ a, ¬ AreaS a → ¬ FcOwn a → s'.mem a = s.mem a) X s := by
  obtain ⟨w, hw, hrow⟩ := h.row hf
  obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  have hok := h.st.ff.ok f fr hf
  have hz := hw.far_zero h.st.ff.far
  have hw0 := hw
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have r0 : (rowF (I.F f)).toNat = 8 * (I.F f).toNat := rowF_toNat (by omega)
  have hmask : (BitVec.ofNat 64 w.mask).toNat = w.mask := by
    rw [BitVec.toNat_ofNat, w2, Nat.mod_eq_of_lt (fPack_word_lt _)]
  have hlow : w.mask % 2 ^ 63 = NM.L2.maskLow (fr.slots.take 63) := by rw [w2]; exact FPk.word_low (fPack_low_lt _)
  unfold Nm.l_fr_make_slow
  show wp (Nm.s_fr_make_slow C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_fr_make_slow]
  have hfm : ld64 C s.mem (I.F f <<< (3 : Nat) + 8) = some (BitVec.ofNat 64 w.mask) := hrow.fm
  have hinst : ld32 C s.mem (I.F f <<< (3 : Nat)) = some (nw w.inst) := hrow.inst
  have hfarw : ld32 C s.mem (I.F f <<< (3 : Nat) + 16) = some (nw w.far) := hrow.far
  have hcnt : ld32 C s.mem (I.F f <<< (3 : Nat) + 20) = some (BitVec.ofNat 64 w.ents.length) := by
    have := hrow.cnt; simp only [fkey, List.length_map] at this; exact this
  have hents : ArgsAt C s.mem (I.F f <<< (3 : Nat) + 36) (w.ents.map I.V) := hrow.ents
  have hel : w.ents.length ≤ 64 := by have := hrow.len; simp only [fkey, List.length_map] at this; exact this
  have hfl : w.far < 2 ^ 32 := by have := h.st.ff.csz; omega
  have hp0 : p ≠ 0 := by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  refine wp_ev (a := BitVec.ofNat 64 w.mask) hfm ?_
  refine wp_retS ?_
  generalize hIN : (if decide (lp ≠ 0) then w.inst else 0) = inn
  -- the instance
  refine wp_seqM (fun vs s' => s = s' ∧ vs = [nw inn, BitVec.ofNat 64 w.mask,
    I.F f <<< (3 : Nat), I.F f, m, lp, p, pv]) (wp_ite (fun e => wp_pure ⟨rfl, by subst e hIN; rfl⟩) fun e =>
    wp_ev (a := nw w.inst) (by exact hinst) (wp_pure ⟨rfl, by
      have : decide (lp ≠ 0) = true := decide_eq_true e
      subst hIN; rw [this]; rfl⟩)) ?_
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_popS (wp_seqS (wp_ite (fun e => absurd e hp0) fun _ => wp_pure ?_))
  -- the far list and the overflow bit
  have slots0 : ∀ {x}, x ∈ fr.slots → x < fs.vals.size := fun hx => hok.slots _ hx
  have gz : ∀ i, fr.slots.getD i 0 ≠ 0 → fr.slots.getD i 0 ∈ fr.slots := fun i hi => by
    rw [List.getD_eq_getElem?_getD] at hi ⊢
    cases hq : fr.slots[i]? with
    | none => rw [hq] at hi; exact absurd rfl hi
    | some y => exact List.mem_of_getElem? hq
  have hv62l : fr.slots.getD 62 0 < fs.vals.size := by
    by_cases c : fr.slots.getD 62 0 = 0
    · rw [c]; exact h.st.vpos
    · exact slots0 (gz 62 c)
  have h62 := NM.L2.drop62 hok.canon
  obtain ⟨b1, b2⟩ := NM.L2.slot62 fr.slots
  have hbit : (BitVec.ofNat 64 w.mask).toNat.testBit 62 = decide (fr.slots.getD 62 0 ≠ 0) := by
    rw [hmask, ← b1, ← hlow, Nat.testBit_mod_two_pow]; rfl
  have hfar0 : w.far = 0 ↔ fr.slots.drop 63 = [] := by
    have w5' : farL cells w.far = fr.slots.drop 63 := w5
    rw [← w5']
    constructor
    · intro e; rw [e]; rfl
    · intro e; exact Decidable.byContradiction fun c => h.st.ff.far.ne_nil w4 (Nat.pos_of_ne_zero c) e
  refine wp_popS (wp_seqM (fun vs s' => ∃ cells' far, FarDone C s s' I fs.vals.size cells cells' far
      (if 2 ^ 63 ≤ m.toNat then fr.slots.drop 62 else []) ∧
    vs = [if far ≠ 0 then 9223372036854775808 else 0, nw far, 1, nw inn, BitVec.ofNat 64 w.mask, I.F f <<< (3 : Nat), I.F f, m, lp, p, pv]) ?_ ?_)
  · have same : ∀ far l, far < cells.size → farL cells far = l → FarDone C s s I fs.vals.size cells cells far l := fun far l a b =>
      ⟨.refl _, hfar, hT, h.st.ff.far, Nat.le_refl _, fun _ _ => rfl, a, b, fun _ _ q => q, fun _ _ => rfl⟩
    refine wp_ite (fun e => wp_pure ⟨cells, 0, same _ _ h.st.ff.far.pos ?_, rfl⟩) fun e => ?_
    · rw [ite_eq_right ((and_ovf m).mp e)]; rfl
    have e : 2 ^ 63 ≤ m.toNat := Decidable.byContradiction fun hn => e ((and_ovf m).mpr hn)
    rw [ite_eq_left e]
    refine wp_ev (a := nw w.far) (by exact hfarw) ?_
    refine wp_seqM (fun vs s' => ∃ cells' far, FarDone C s s' I fs.vals.size cells cells' far (fr.slots.drop 62) ∧
      vs = [0, nw far, 1, nw inn, BitVec.ofNat 64 w.mask, I.F f <<< (3 : Nat), I.F f, m, lp, p, pv]) ?_ ?_
    · refine wp_ite (fun c => absurd (show (1 : W) = 0 from c) (by decide)) fun _ => wp_popS ?_
      refine wp_seqM (fun vs s' => s = s' ∧ vs = [I.V (fr.slots.getD 62 0), 0, nw w.far, 1, nw inn, BitVec.ofNat 64 w.mask,
        I.F f <<< (3 : Nat), I.F f, m, lp, p, pv]) ?_ ?_
      · refine wp_ite (fun c => wp_pure ⟨rfl, ?_⟩) fun c => ?_
        · have c := hbit.symm.trans (bit62.mp c)
          have : fr.slots.getD 62 0 = 0 := Decidable.byContradiction fun q => absurd c (by rw [decide_eq_true q]; decide)
          rw [this, h.v0]
        · have c62 : fr.slots.getD 62 0 ≠ 0 := fun q => c (bit62.mpr (hbit.trans (by rw [q]; rfl)))
          obtain ⟨c1, c2⟩ := b2 c62
          have c3 : w.ents = (fr.slots.take 63).filter (· ≠ 0) := w3
          rw [← c3] at c1 c2
          refine wp_ev (a := BitVec.ofNat 64 w.ents.length) (by exact hcnt) (wp_ev (a := I.V (fr.slots.getD 62 0)) ?_ (wp_pure ⟨rfl, rfl⟩))
          have ea : BitVec.ofNat 64 w.ents.length - 1 = BitVec.ofNat 64 (w.ents.length - 1) := by
            have o1 : (1 : W).toNat = 1 := rfl
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, o1]; omega
          show ld32 C s.mem (I.F f <<< (3 : Nat) + 36 + (BitVec.ofNat 64 w.ents.length - 1) <<< (2 : Nat)) = _
          rw [ea, shl_off4]
          exact hents.rd _ _ (by rw [List.getElem?_map, c2]; rfl)
      rintro vs s' ⟨rfl, rfl⟩
      have v32 := h.V_lt' hv62l
      refine wp_ite (fun c => wp_pure ⟨cells, w.far, same _ _ w4 ?_, rfl⟩) fun c => ?_
      · have c : I.V (fr.slots.getD 62 0) ||| nw w.far = 0 := c
        have c' := BitVec.or_eq_zero_iff.mp c
        have q1 : fr.slots.getD 62 0 = 0 := h.V_inj' hv62l h.st.vpos (c'.1.trans h.v0.symm)
        have q2 : w.far = 0 := nw_inj hfl (by decide) c'.2
        rw [q2, h62, ite_eq_left ⟨q1, hfar0.mp q2⟩]; rfl
      · have key := far_cons_wp (C := C) (X := X) (s := s.dec) hG hF (fun s => hX _ s) h.vids hfar h.st.ff.far hT hh hv62l w4
          (fun c0 => ⟨_, h.vdw c0 hv62l⟩)
        refine wp_call (key.imp ?_ fun _ _ _ x => wp_throw x)
        rintro x s' ⟨u1, c1, cells', rfl, u3, u4, u5, u6, u7, u8, u9, u10, ud, u11⟩
        refine wp_pure ⟨cells', c1, ⟨u1, u9, u10, u8, u6, u7, u4, ?_, ud, u11⟩, rfl⟩
        have w5' : farL cells w.far = fr.slots.drop 63 := w5
        rw [u5, w5', h62, ite_eq_right]
        rintro ⟨q1, q2⟩
        exact c (by
          show I.V (fr.slots.getD 62 0) ||| nw w.far = 0
          rw [q1, h.v0, hfar0.mpr q2]; rfl)
    · rintro vs s' ⟨cells', far, hd, rfl⟩
      have hfl' : far < 2 ^ 32 := by have := hd.rep.sz; have := hd.lt; omega
      refine wp_ite (fun c => wp_pure ⟨cells', far, hd, ?_⟩) fun c => wp_pure ⟨cells', far, hd, ?_⟩
      · have : far = 0 := nw_inj hfl' (by decide) c
        rw [ite_eq_right (fun q => q this)]
      · have : far ≠ 0 := fun q => c (by rw [q]; rfl)
        rw [ite_eq_left this]; rfl
  rintro vs s1 ⟨cells', far, hd, rfl⟩
  -- the machine over the new cells
  have hsz' := hd.rep.sz
  have hS1 : ∀ a, AreaS a → s1.mem a = s.mem a := fun a ha => hd.out a fun q => q.notS ha
  have h1 : Mach C s1.mem I S F cells' nn fs ty := h.far_grow hd.ok hd.le (by omega) hd.old hS1 hd.dep
  obtain ⟨w', hw', hrow'⟩ := h1.row hf
  obtain rfl : w' = w := FRep.det hd.ok hw' (hw0.mono hd.le hd.old)
  have hcnt : ld32 C s1.mem (I.F f <<< (3 : Nat) + 20) = some (BitVec.ofNat 64 w'.ents.length) := by
    have := hrow'.cnt; simp only [fkey, List.length_map] at this; exact this
  have hents : ArgsAt C s1.mem (I.F f <<< (3 : Nat) + 36) (w'.ents.map I.V) := hrow'.ents
  have hh1 : DropOk s1.ffi relName := hh.same hd.ffi
  have htr := hw0.push hd.ok hok.canon m.toNat (decide (lp ≠ 0)) (z := z) hd.lt hd.den
  generalize hK : NM.L2.fPushW m.toNat (decide (lp ≠ 0)) z far w' = K at htr
  have hKi : K.inst = inn := by subst hK hIN; rfl
  have hKf : K.far = far := by subst hK; rfl
  have hWm : K.mask = (if far ≠ 0 then 2 ^ 63 else 0) + 2 * ((m.toNat % 2 ^ 63) / 2 &&& w'.mask % 2 ^ 63) +
    (if z = 0 then 0 else m.toNat % 2) := by subst hK; rfl
  have hKe : K.ents = (if z ≠ 0 ∧ m.toNat % 2 = 1 then [z] else []) ++
    NM.L2.selE 63 (w'.mask % 2 ^ 63) ((m.toNat % 2 ^ 63) / 2) w'.ents := by subst hK; rfl
  generalize hov : (if far ≠ 0 then (9223372036854775808 : W) else 0) = ov
  -- the new entry's bit
  have hlowm := and_low m
  have hlows := and_low (BitVec.ofNat 64 w'.mask)
  rw [hmask] at hlows
  generalize hEX : (1 : W) &&& (m &&& 9223372036854775807) = EX
  have hEXn : EX.toNat = m.toNat % 2 := by
    rw [← hEX, BitVec.toNat_and, hlowm, show (1 : W).toNat = 1 from rfl, Nat.one_and_eq_mod_two]; omega
  let R : List W := [EX, m &&& 9223372036854775807, ov, nw far, 1, nw inn, BitVec.ofNat 64 w'.mask, I.F f <<< (3 : Nat), I.F f, m, lp, p, pv]
  refine wp_popS (wp_seqM (fun vs s' => s1 = s' ∧ (m.toNat % 2 = 1 → z ≠ 0) ∧ vs = R) ?_ ?_)
  · refine wp_ite (fun c => wp_pure ⟨rfl, fun q => ?_, ?_⟩) fun c => ?_
    · have c : (1 : W) &&& (m &&& 9223372036854775807) = 0 := c
      rw [hEX] at c; rw [c, show (0 : W).toNat = 0 from rfl] at hEXn; omega
    · simp only [List.getD_cons_zero, List.getD_cons_succ, hEX]; rfl
    · refine wp_ite (fun _ => wp_throw (hX _ _)) fun c2 => wp_pure ⟨rfl, fun _ => ?_, ?_⟩
      · have c2 : p = 1 := Decidable.byContradiction c2
        rcases hp with ⟨-, -, q⟩ | ⟨q, -⟩
        · exact q
        · rw [q] at c2; exact absurd c2 (by decide)
      · simp only [List.getD_cons_zero, List.getD_cons_succ, hEX]; rfl
  rintro vs s' ⟨rfl, hzb, rfl⟩
  refine wp_ite (fun _ => ?_) fun hn => absurd (show (1 : W).toNat < 64 by decide) hn
  refine wp_ite (fun _ => ?_) fun hn => absurd (show (1 : W).toNat < 64 by decide) hn
  have hD := h1.st.fra.dom
  have n1 := h1.st.fra.n1
  have n0 := chain_le h1.st.fra.chain
  have f0 : F0.toNat = 2147483648 := rfl
  have hn : (BitVec.ofNat 64 F.n).toNat = F.n := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev (a := BitVec.ofNat 64 F.n)
    (by show ld64 C _ FWP = _; rw [ld64, ite_eq_left hD.fw, h1.st.fra.nxt]) (wp_popS ?_)
  -- the mask word and the start of the hash
  generalize hSM : BitVec.ofNat 64 w'.mask &&& 9223372036854775807 = SM at hlows
  generalize hTK : (m &&& 9223372036854775807) >>> (1 : W).toNat &&& SM = TK
  have hTKn : TK.toNat = (m.toNat % 2 ^ 63) / 2 &&& w'.mask % 2 ^ 63 := by
    rw [← hTK, BitVec.toNat_and, hlows, BitVec.toNat_ushiftRight, hlowm, show (1 : W).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have hTKlt : TK.toNat < 2 ^ 62 := by
    rw [hTKn]; exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  have hbz : (if z = 0 then 0 else m.toNat % 2) = m.toNat % 2 := by
    split
    · rename_i q; exact Decidable.byContradiction fun c => hzb (by omega) q
    · rfl
  have hFM : ov ||| TK <<< (1 : W).toNat ||| EX = BitVec.ofNat 64 K.mask := by
    have y1 : (TK <<< (1 : W).toNat ||| EX).toNat = 2 * TK.toNat + m.toNat % 2 := by
      rw [BitVec.toNat_or, hEXn, show (1 : W).toNat = 1 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := m.toNat % 2) (by omega) TK.toNat).symm
    rw [BitVec.or_assoc]
    apply BitVec.eq_of_toNat_eq
    rw [hWm, hbz, ← hTKn, ← hov]
    split
    · rw [or_ovf (by omega), y1, BitVec.toNat_ofNat]; omega
    · rw [zor, y1, BitVec.toNat_ofNat]; omega
  let H0 : W := (BitVec.ofNat 64 K.mask ^^^ nw inn <<< (32 : Nat) ^^^ nw far) * 11400714819323198485
  let d : W := BitVec.ofNat 64 F.n <<< (3 : Nat) + 36
  have r8 : (rowF (BitVec.ofNat 64 F.n)).toNat = 8 * F.n := by
    rw [rowF_toNat (by omega), hn]
  have hd36 : d.toNat = 8 * F.n + 36 := by
    show (rowF (BitVec.ofNat 64 F.n) + 36).toNat = _
    rw [← r8]; exact addK _ 36 (by omega)
  have p36 : (I.F f <<< (3 : Nat) + 36).toNat = 8 * (I.F f).toNat + 36 := by
    show (rowF (I.F f) + 36).toNat = _; rw [← r0]; exact addK _ 36 (by omega)
  have hrowN : (I.F f).toNat + fsize (F.key (I.F f)) ≤ F.n := by
    have := (chain_mem h1.st.fra.chain (h1.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1).1).2
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hdd : ∀ j, j < 64 → C.dom (align8 (slot4 d j)) = true := fun j hj => by
    have q := align8_toNat (slot4 d j)
    have q2 : (slot4 d j).toNat = d.toNat + 4 * j := by
      simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact hD.reg _ (by omega) (by omega) (by omega)
  have hc0 : Copied C s1.mem s1.mem d 64 [] :=
    ⟨⟨by omega, by simp only [List.length_nil]; omega, fun j x hx => by simp at hx⟩, fun _ _ => rfl⟩
  have hd0 : slot4 d ([] : List W).length = d := slot4_zero d
  generalize hO : (if z ≠ 0 ∧ m.toNat % 2 = 1 then [z] else []) = O at hKe
  have hOl : O.length ≤ 1 := by rw [← hO]; split <;> simp
  -- the new entry
  refine wp_seqM (fun vs s' => SameF s1.ffi s'.ffi ∧ Copied C s1.mem s'.mem d 64 (O.map I.V) ∧
    vs = d :: slot4 d (O.map I.V).length :: (O.map I.V).foldl hstep H0 :: BitVec.ofNat 64 K.mask :: TK :: SM :: R) ?_ ?_
  · refine wp_ite (fun c => wp_pure ?_) fun c => ?_
    · have c : EX = 0 := c
      have q : m.toNat % 2 = 0 := by rw [← hEXn, c]; rfl
      have : O = [] := by rw [← hO, ite_eq_right (fun x => by omega)]
      subst this
      refine ⟨.refl _, hc0, ?_⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ, hSM, hTK, hFM, R]; rw [show slot4 d ([].map I.V).length = d from hd0]; rfl
    · have c : EX ≠ 0 := c
      have q : m.toNat % 2 = 1 := by
        have : EX.toNat ≠ 0 := fun e => c (BitVec.eq_of_toNat_eq e)
        omega
      have z0 := hzb q
      have : O = [z] := by rw [← hO, ite_eq_left ⟨z0, q⟩]
      subst this
      have hpv : pv = I.V z := by
        rcases hp with ⟨-, q, -⟩ | ⟨-, q⟩
        · exact q
        · exact absurd q z0
      obtain ⟨m2, g1, g2, g3⟩ := snoc_at (x := I.V z) hc0.at_ (lo32_small (h1.V_lt' hzl)) (by simp only [List.length_nil]; omega) (hdd 0 (by decide))
      rw [hd0] at g1
      refine wp_upd (m := m2) (by subst hpv; exact g1) (wp_pure ⟨.refl _, ⟨g2, fun a ha => g3 a ?_⟩, ?_⟩)
      · simp only [List.length_nil]; omega
      · simp only [List.getD_cons_zero, List.getD_cons_succ, hSM, hTK, hFM, R]
        rw [show slot4 d ([z].map I.V).length = d + 4 from by
          have := slot4_succ d 0; rw [slot4_zero] at this; exact this.symm]
        subst hpv; rfl
  rintro vs s2 ⟨hsf0, hcO, rfl⟩
  have hTe : NM.L2.selE 63 (w'.mask % 2 ^ 63) ((m.toNat % 2 ^ 63) / 2) w'.ents = NM.L2.selE 64 SM.toNat TK.toNat w'.ents := by
    have q1 : SM.toNat < 2 ^ 63 := by rw [hlows]; exact Nat.mod_lt _ (Nat.two_pow_pos 63)
    rw [NM.L2.selE_more 63 _ _ _ q1, hTKn, hlows, NM.L2.selE_and]
  rw [hTe] at hKe
  have hcn : w'.ents.length = NM.L2.popBelow SM.toNat 64 := by
    rw [w3, NM.L2.ents_len, hlows, hlow]; rfl
  have hfr' : FrOK fs.vals.size ⟨if decide (lp ≠ 0) then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord m.toNat) 0 (z :: fr.slots)⟩ := by
    refine ⟨trimGoI_noTrail _ _ _, fun x hx => ?_, ?_⟩
    · rcases trimGoI_mem hx with rfl | hx
      · exact h.st.vpos
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hzl
        · exact hok.slots x hx
    · show (if _ then _ else _) < _
      split
      · exact hok.inst
      · decide
  have hKslot : ∀ x ∈ K.ents, x ≠ 0 ∧ x < fs.vals.size := fun x hx => by
    rw [htr.2.2.1] at hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    exact ⟨by simpa using hx2, hfr'.slots x (List.mem_of_mem_take hx1)⟩
  have hwslot : ∀ x ∈ w'.ents, lo32 (I.V x) = I.V x := fun x hx =>
    hents.lo _ (List.mem_map_of_mem hx)
  have hKl : K.ents.length ≤ 64 := by
    rw [htr.2.2.1, NM.L2.ents_len]; exact NM.L2.popBelow_le 64 _
  have hfd36 : 36 + 4 * w'.ents.length ≤ 8 * fsize (F.key (I.F f)) := by
    obtain ⟨w2', hw2', hk'⟩ := h1.st.ff.row f fr hf
    obtain rfl := FRep.det h1.st.ff.far hw2' hw'
    rw [hk']; unfold fsize fkey; simp only [List.length_map]; omega
  have hKm : K.ents.map I.V = O.map I.V ++ (NM.L2.selE 64 SM.toNat TK.toNat w'.ents).map I.V := by rw [hKe, List.map_append]
  have hKl2 : O.length + (NM.L2.selE 64 SM.toNat TK.toNat w'.ents).length ≤ 64 := by rw [hKe, List.length_append] at hKl; exact hKl
  -- the copy
  refine wp_popS (wp_seqM (fun vs s' => SameF s1.ffi s'.ffi ∧ Copied C s1.mem s'.mem d 64 (K.ents.map I.V) ∧
    ∃ q tk sm, vs = q :: d :: slot4 d (K.ents.map I.V).length :: (K.ents.map I.V).foldl hstep H0 ::
      BitVec.ofNat 64 K.mask :: tk :: sm :: R) ?_ ?_)
  · rw [hKm]
    refine wp_ite (fun e => ?_) fun e => ?_
    · have e : TK = SM := e
      have hall : NM.L2.selE 64 SM.toNat TK.toNat w'.ents = w'.ents := by
        rw [e]; exact NM.L2.selE_all 64 _ _ _ (Nat.and_self _) (Nat.le_of_eq hcn)
      rw [hall] at hKl2 ⊢
      refine wp_ev (a := BitVec.ofNat 64 w'.ents.length) ?_ (wp_popS ?_)
      · refine (ld32_congr ?_ (hcO.same _ (.inl ?_))).trans hcnt
        all_goals
          have q20 : (I.F f <<< (3 : Nat) + 20).toNat = 8 * (I.F f).toNat + 20 := by
            show (rowF (I.F f) + 20).toNat = _; rw [← r0]; exact addK _ 20 (by omega)
          have q8 := align8_toNat (I.F f <<< (3 : Nat) + 20)
        · show (I.F f <<< (3 : Nat) + 20).toNat % 4 = 0
          omega
        · show (align8 (I.F f <<< (3 : Nat) + 20)).toNat < _
          omega
      have hsl : (I.F f <<< (3 : Nat) + 36 + BitVec.ofNat 64 w'.ents.length <<< (2 : Nat)) =
          slot4 (I.F f <<< (3 : Nat) + 36) (w'.ents.map I.V).length := by rw [shl_off4, List.length_map]; rfl
      have key := wp_copyH (X := X) (h0 := H0) (N := 64) hcO hents (fun x hx => hents.lo x hx)
        (by simp only [List.length_map]; omega) (by omega) hdd
        (by rw [List.length_map]; omega)
        (cond := fun x1 x2 => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
        (body := fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0)) fun v =>
          PM.upd (fun x_1 => st32 C x_1 (x.getD 3 0) v) (PM.pure (SR.norm
            (((x.set 4 ((x.getD 4 0 ^^^ v) * 14029467366897019727)).set 3 (x.getD 3 0 + 4)).set 1 (x.getD 1 0 + 4)))))
        (fun q e h => slot4 (I.F f <<< (3 : Nat) + 36) (w'.ents.map I.V).length :: q :: d :: e :: h ::
          BitVec.ofNat 64 K.mask :: TK :: SM :: R) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
        (Q := popQ List.tail (normQ fun vs s' => SameF s1.ffi s'.ffi ∧ Copied C s1.mem s'.mem d 64 (O.map I.V ++ w'.ents.map I.V) ∧
          ∃ q tk sm, vs = q :: d :: slot4 d (O.map I.V ++ w'.ents.map I.V).length :: (O.map I.V ++ w'.ents.map I.V).foldl hstep H0 ::
            BitVec.ofNat 64 K.mask :: tk :: sm :: R))
        (fun m' c hcp => ⟨hsf0, hcp, _, _, _, rfl⟩)
      rw [← hsl] at key
      exact key
    · have hsub : NM.L2.SubB TK.toNat SM.toNat := by
        show TK.toNat &&& SM.toNat = TK.toNat
        rw [hTKn, hlows, Nat.and_assoc, Nat.and_self]
      refine wp_sel (X := X) (h0 := H0) (N := 64) (V := I.V) hcO hents hwslot
        (by rw [List.length_map]; exact hKl2) (by omega) hsub hcn hdd (by omega)
        (fun q e h t u => q :: d :: e :: h :: BitVec.ofNat 64 K.mask :: t :: u :: R)
        (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun m' c q u hcp => ⟨hsf0, hcp, _, _, _, rfl⟩)
  rintro vs ⟨m', c', f'⟩ ⟨hsf, hcp, q, tk', sm', rfl⟩
  have hcp : Copied C s1.mem m' d 64 (K.ents.map I.V) := hcp
  have hM' : Mach C m' I S F cells' nn fs ty := h1.scratch fun a ha => hcp.same a (by omega)
  have hlenq : (slot4 d (K.ents.map I.V).length - d) >>> (2 : Nat) = BitVec.ofNat 64 K.ents.length := by
    apply BitVec.eq_of_toNat_eq
    have q2 : (slot4 d (K.ents.map I.V).length).toNat = d.toNat + 4 * K.ents.length := by
      simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat, List.length_map]; omega
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, q2, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  obtain ⟨fd, hfd⟩ : ∃ fd, nw K.far ≠ 0 → ld32 C m' (142807662592 + nw K.far <<< (5 : Nat) + 16) = some fd := by
    by_cases h0 : K.far = 0
    · exact ⟨0, fun hn => absurd (by rw [h0]; rfl) hn⟩
    · obtain ⟨x, hx⟩ := NM.L2.get_of_lt (show K.far < cells'.size from htr.2.2.2.1)
      have hlt := (Array.getElem?_eq_some_iff.mp hx).1
      obtain ⟨vd, hvd⟩ := (hd.rep.row K.far x (Nat.pos_of_ne_zero h0) hx).vd
      have q0 := rowC_toNat (c := K.far) (by omega)
      have q16 : (rowC K.far + 16).toNat = 142807662592 + 32 * K.far + 16 := by rw [← q0]; exact addK _ 16 (by omega)
      have q8 := align8_toNat (rowC K.far + 16)
      have e1 : ld32 C m' (rowC K.far + 16) = ld32 C s1.mem (rowC K.far + 16) := ld32_congr (by omega) (hcp.same _ (.inr (by omega)))
      exact ⟨vd, fun _ => e1.trans hvd⟩
  have key := fr_commit_mach (s := St.dec ⟨m', c', f'⟩) (g := fun a => (ld32 C m' (rowV a + 12)).getD 0) (fun s => hX _ s) hM' htr hfr'
    hcp.at_ hfd (fun x hx => hM'.vdw (hKslot x hx).1 (hKslot x hx).2) (hh1.same hsf).hint
  rw [hKi, hKf] at key
  show wp (PM.call (Nm.l_fr_commit C ((slot4 d (K.ents.map I.V).length - d) >>> (2 : Nat)) (nw inn)
    (BitVec.ofNat 64 K.mask) (nw far) ((K.ents.map I.V).foldl hstep H0)) _ _) _ _ _
  rw [hlenq]
  have epre : (fkey I K).pre = (K.ents.map I.V).foldl hstep H0 := by
    show (K.ents.map I.V).foldl hstep ((BitVec.ofNat 64 K.mask ^^^ nw K.inst <<< (32 : Nat) ^^^ nw K.far) * 11400714819323198485) = _
    rw [hKi, hKf]
  rw [epre] at key
  refine wp_call (key.imp ?_ fun _ _ _ x => wp_throw x)
  rintro x s' ⟨e1, f1, fs', I', F', e2, e3, e4, e5, e6, e7⟩
  simp only [decide_eq_true_eq] at e2
  have o1 : ∀ a, ¬ AreaS a → s'.mem a = s1.mem a := fun a ha => (e7 a ha).trans (hcp.same a (by
    have : ¬ (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) := fun q => ha (.inr (.inl (.inl q)))
    omega))
  have hgr := (internF_grow e2).1
  refine wp_pure ⟨hd.ffi.trans (hsf.trans e1), f1, fs', I', F', cells', e2, e3, e4, e5, e6,
    hd.rep.frame (fun v _ => by rw [e5]) hgr.vals fun a ha => o1 a (FcOwn.notS (.inl ha)),
    hd.tab.frame hG hd.rep (fun v _ => by rw [e5]) fun a ha => o1 a (FcOwn.notS (.inr ha)), fun a ha hb => (o1 a ha).trans (hd.out a hb)⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.fr_make_slow1_wp
