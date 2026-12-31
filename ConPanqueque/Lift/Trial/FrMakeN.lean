import ConPanqueque.Lift.Trial.FrOpen

/-!
# Trial: `fr_make_n`

**`fr_make_n_wp`**: the frame of a node under several new bindings, given as words in memory (outermost first, 0 for none), is `frMake`.
-/

namespace NM.L2

/-- The row `fr_make_n` builds: `M` the mask word (no overflow bit), `ys` the new slots, innermost first. -/
def fPushN (M : Nat) (lp : Bool) (ys : List Nat) (w : FW) : FW where
  inst := if lp then w.inst else 0
  mask := 2 ^ ys.length * (M / 2 ^ ys.length &&& w.mask % 2 ^ 63) + M % 2 ^ ys.length
  far := 0
  ents := (keepL (M % 2 ^ ys.length) ys).filter (· ≠ 0) ++ selE 63 (w.mask % 2 ^ 63) (M / 2 ^ ys.length) w.ents

theorem keepL_length : ∀ (zs : List Nat) (tk : Nat), (keepL tk zs).length = zs.length
  | [], _ => rfl
  | z :: zs, tk => by rw [keepL, List.length_cons, List.length_cons, keepL_length zs]

theorem append_getD (as bs : List Nat) (i : Nat) :
    (as ++ bs).getD i 0 = if i < as.length then as.getD i 0 else bs.getD (i - as.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [List.getElem?_append_left h]
  · rename_i h; rw [List.getElem?_append_right (by omega)]

theorem big_bit {M i : Nat} (hM : M < 2 ^ 63) (h : 63 ≤ i) : M.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) h))

theorem FRep.pushN {cells : Array FCell} (hc : FarOK cells) {w : FW} {fr : FRec}
    (h : FRep cells w fr) {M : Nat} (hM : M < 2 ^ 63) (lp : Bool) (ys : List Nat)
    (hy : ∀ j, j < ys.length → M.testBit j = true → ys.getD j 0 ≠ 0) :
    FRep cells (fPushN M lp ys w) ⟨if lp then fr.inst else 0, trimGoI (Mask.ofWord M) 0 (ys ++ fr.slots)⟩ := by
  obtain ⟨h1, h2, h3, -, -⟩ := h
  generalize fr.slots = xs at *
  have ho : (Mask.ofWord M).ovf = false := decide_eq_false (by omega)
  have hml : (Mask.ofWord M).low = M := Nat.mod_eq_of_lt hM
  have hlow : w.mask % 2 ^ 63 = maskLow (xs.take 63) := by
    rw [h2]; exact FPk.word_low (fPack_low_lt _)
  obtain ⟨t1, t2, -⟩ := fPack_trim' (Mask.ofWord M) (xs := ys ++ xs) (fun q => by rw [ho] at q; exact nomatch q)
  have hfar : (trimGoI (Mask.ofWord M) 0 (ys ++ xs)).drop 63 = [] := by
    refine ext_getD _ _ ((trimGoI_noTrail _ _ 0).drop 63) NoTrail.nil fun i => ?_
    have hk : (Mask.ofWord M).keep (63 + i) = false := by
      unfold Mask.keep; rw [ite_eq_right (by omega), ho]
    rw [drop_getD, trimGoI_getD, Nat.zero_add, hk]; simp
  have hrange : M % 2 ^ ys.length < 2 ^ ys.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨by simp only [fPushN]; rw [h1], ?_, ?_, hc.pos, by rw [show (fPack _).far = _ from hfar]; rfl⟩
  · show 2 ^ ys.length * (M / 2 ^ ys.length &&& w.mask % 2 ^ 63) + M % 2 ^ ys.length = _
    have hov : (fPack (trimGoI (Mask.ofWord M) 0 (ys ++ xs))).ovf = false := by
      show (!((trimGoI (Mask.ofWord M) 0 (ys ++ xs)).drop 63).isEmpty) = _
      rw [hfar]; rfl
    unfold FPk.word
    rw [hov, t1, hml, hlow]
    refine Eq.trans ?_ (Nat.add_zero _).symm
    refine Nat.eq_of_testBit_eq fun i => ?_
    show _ = (M &&& maskLow ((ys ++ xs).take 63)).testBit i
    rw [Nat.testBit_and, testBit_maskLow, take_getD, append_getD]
    by_cases hi : i < ys.length
    · rw [Nat.testBit_two_pow_mul_add _ hrange, ite_eq_left hi, Nat.testBit_mod_two_pow, decide_eq_true hi]
      by_cases hb : M.testBit i = true
      · have h63 : i < 63 := Nat.lt_of_not_le fun c => by rw [big_bit hM c] at hb; exact nomatch hb
        rw [ite_eq_left h63, ite_eq_left hi, decide_eq_true (hy i hi hb), hb]
      · rw [Bool.not_eq_true] at hb; rw [hb]; rfl
    · rw [Nat.testBit_two_pow_mul_add _ hrange, ite_eq_right hi, Nat.testBit_and, Nat.testBit_div_two_pow,
        testBit_maskLow, take_getD, show i - ys.length + ys.length = i by omega]
      by_cases h63 : i < 63
      · rw [ite_eq_left h63, ite_eq_right hi, ite_eq_left (show i - ys.length < 63 by omega)]
      · rw [big_bit hM (by omega)]; rfl
  · show (keepL (M % 2 ^ ys.length) ys).filter (· ≠ 0) ++ selE 63 (w.mask % 2 ^ 63) (M / 2 ^ ys.length) w.ents = _
    have hs : selE 63 (w.mask % 2 ^ 63) (M / 2 ^ ys.length) w.ents = (keepL (M / 2 ^ ys.length) (xs.take 63)).filter (· ≠ 0) := by
      rw [hlow, h3]; exact selE_eq _ 63 _ (by simp; omega)
    rw [t2, hs, hml, ← List.filter_append]
    refine filter_congr_getD _ _ fun i => ?_
    rw [append_getD, keepL_length, keepL_getD, keepL_getD, keepL_getD, take_getD, take_getD, append_getD]
    by_cases hi : i < ys.length
    · rw [ite_eq_left hi, ite_eq_left hi, Nat.testBit_mod_two_pow, decide_eq_true hi]
      by_cases h63 : i < 63
      · rw [ite_eq_left h63]; rfl
      · rw [big_bit hM (by omega)]; rfl
    · rw [ite_eq_right hi, ite_eq_right hi, Nat.testBit_div_two_pow, show i - ys.length + ys.length = i by omega]
      by_cases h63 : i < 63
      · rw [ite_eq_left h63, ite_eq_left (show i - ys.length < 63 by omega)]
      · rw [big_bit hM (by omega)]; rfl

end NM.L2

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FW FCell FRep FarOK farL internF trimGoI trimGoI_mem trimGoI_noTrail fPack_word_lt FPk.word_low fPack_low_lt keepL)

variable {σ : Type}

theorem xz (x : W) : x ^^^ (0 : W) = x := BitVec.xor_zero

/-- The entries among the first `i` new slots that the mask `lw` keeps. -/
def lowE (lw : Nat) (ys : List Nat) (i : Nat) : List Nat := ((keepL lw ys).take i).filter (· ≠ 0)

theorem lowE_succ {lw i : Nat} {ys : List Nat} (hi : i < ys.length) (h : lw.testBit i = true → ys.getD i 0 ≠ 0) :
    lowE lw ys (i + 1) = lowE lw ys i ++ if lw.testBit i then [ys.getD i 0] else [] := by
  have hl : i < (keepL lw ys).length := by rw [NM.L2.keepL_length]; exact hi
  have hg : (keepL lw ys)[i]? = some (if lw.testBit i then ys.getD i 0 else 0) := by
    have := NM.L2.keepL_getD ys lw i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at this
    rw [List.getElem?_eq_getElem hl]; exact congrArg some this
  unfold lowE
  rw [List.take_add_one, hg, List.filter_append]
  congr 1
  cases hb : lw.testBit i with
  | false => rfl
  | true =>
    show [ys.getD i 0].filter (· ≠ 0) = [ys.getD i 0]
    rw [List.filter_cons, ite_eq_left (decide_eq_true (h hb))]; rfl

theorem lowE_all {lw i : Nat} {ys : List Nat} (h : lw / 2 ^ i = 0) : lowE lw ys i = (keepL lw ys).filter (· ≠ 0) := by
  refine NM.L2.filter_congr_getD _ _ fun j => ?_
  rw [NM.L2.take_getD, NM.L2.keepL_getD]
  split
  · rfl
  · have : lw.testBit j = false := by
      have := Nat.testBit_div_two_pow (n := i) lw (j - i)
      rw [h, Nat.zero_testBit, show j - i + i = j by omega] at this; exact this.symm
    rw [this]; rfl

theorem lowE_len (lw : Nat) (ys : List Nat) (i : Nat) : (lowE lw ys i).length ≤ i :=
  Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- **The loop over the new slots**: the used ones are copied, innermost first. -/
theorem wp_low {s : St σ} {m0 : W → W} {pend q0 d h0 lw : W} {P : List Nat} {V : Nat → W} {N : Nat}
    (hc : Copied C m0 s.mem d N []) (hl : ArgsAt C m0 pend (P.map V)) (hlo : ∀ x ∈ P, lo32 (V x) = V x)
    (hV0 : ∀ x ∈ P, x = 0 → V x = 0) (hP : 0 < P.length) (hq : q0 = slot4 pend (P.length - 1))
    (hlw : lw.toNat < 2 ^ P.length) (hl63 : lw.toNat < 2 ^ 63) (hN : 63 ≤ N) (df : d.toNat + 4 * N < 2 ^ 64)
    (hd : ∀ j, j < N → C.dom (align8 (slot4 d j)) = true)
    (hap : pend.toNat + 4 * P.length ≤ d.toNat - d.toNat % 8 ∨ d.toNat + 4 * N ≤ pend.toNat - pend.toNat % 8)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} {k : List W → PM σ SR} {e1 : MlS} {e2 : W}
    (loc : W → W → W → W → List W)
    (hcd : ∀ q e h t s, cond (loc q e h t) s = some t)
    (hb : ∀ q e h t, body (loc q e h t) = PM.seqS (if t &&& 1 = 0 then PM.pure (.norm (loc q e h t)) else
      PM.ev (fun s => ld32 C s.mem q) fun v => if v = 0 then PM.throw e1 e2 else
        PM.upd (fun m => st32 C m e v) (PM.pure (.norm (loc q (e + 4) (hstep h v) t)))) k)
    (hk : ∀ q e h t, k (loc q e h t) = PM.pure (.norm (loc (q - 4) e h (t >>> (1 : Nat)))))
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (hX : ∀ s, X e1 e2 s)
    (hQ : ∀ m' c q, Copied C m0 m' d N (((keepL lw.toNat P.reverse).filter (· ≠ 0)).map V) →
      (∀ j, j < P.length → lw.toNat.testBit j = true → P.reverse.getD j 0 ≠ 0) →
      Q (.norm (loc q (slot4 d (((keepL lw.toNat P.reverse).filter (· ≠ 0)).map V).length)
        ((((keepL lw.toNat P.reverse).filter (· ≠ 0)).map V).foldl hstep h0) 0)) ⟨m', c, s.ffi⟩) :
    wp (PM.while cond body (loc q0 d h0 lw)) Q X s := by
  have hrl : P.reverse.length = P.length := List.length_reverse
  let o : Nat → List W := fun i => (lowE lw.toNat P.reverse i).map V
  have ol : ∀ i, (o i).length ≤ i := fun i => by
    show ((lowE lw.toNat P.reverse i).map V).length ≤ i
    rw [List.length_map]; exact lowE_len _ _ _
  refine wp_while (fun vs s' => ∃ i q, i ≤ P.length ∧ (i < P.length → q = slot4 pend (P.length - 1 - i)) ∧
      vs = loc q (slot4 d (o i).length) ((o i).foldl hstep h0) (lw >>> i) ∧ s'.ffi = s.ffi ∧ Copied C m0 s'.mem d N (o i) ∧
      ∀ j, j < i → lw.toNat.testBit j = true → P.reverse.getD j 0 ≠ 0) ?_
    ⟨0, q0, Nat.zero_le _, fun _ => hq, by
      show _ = loc q0 (slot4 d 0) h0 (lw >>> (0 : Nat)); rw [slot4_zero]; exact congrArg (loc q0 d h0) (BitVec.ushiftRight_zero lw).symm, rfl, hc, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  rintro vs ⟨m, c, f⟩ ⟨i, q, hi, hqi, rfl, hf, hcm, hnz⟩
  obtain rfl : f = s.ffi := hf
  have hcm : Copied C m0 m d N (o i) := hcm
  have tn : (lw >>> i).toNat = lw.toNat / 2 ^ i := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨_, hcd _ _ _ _ _, fun e => ?_, fun e => ?_⟩
  · rw [e, show (0 : W).toNat = 0 from rfl] at tn
    have hall : o i = ((keepL lw.toNat P.reverse).filter (· ≠ 0)).map V := by
      show (lowE lw.toNat P.reverse i).map V = _; rw [lowE_all tn.symm]
    rw [hall] at hcm ⊢
    rw [e]
    refine hQ m c q hcm fun j hj hb => hnz j (Nat.lt_of_not_le fun c => ?_) hb
    have := Nat.testBit_div_two_pow (n := i) lw.toNat (j - i)
    rw [← tn, Nat.zero_testBit, show j - i + i = j by omega, hb] at this
    exact nomatch this
  · have hpos : 0 < lw.toNat / 2 ^ i := by
      refine Nat.pos_of_ne_zero fun c => e (BitVec.eq_of_toNat_eq ?_); rw [tn, c]; rfl
    have hle : 2 ^ i ≤ lw.toNat := by
      refine Nat.le_of_not_lt fun c => ?_
      rw [Nat.div_eq_of_lt c] at hpos; exact absurd hpos (Nat.lt_irrefl _)
    have hiP : i < P.length := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (Nat.lt_of_le_of_lt hle hlw)
    have hi63 : i < 63 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (Nat.lt_of_le_of_lt hle hl63)
    have hqe := hqi hiP
    have oli := ol i
    have hlen : (P.map V).length = P.length := List.length_map _
    have fits := hl.fits
    have qn : q.toNat = pend.toNat + 4 * (P.length - 1 - i) := by rw [hqe]; exact hl.toNat (by omega)
    have hq4 : i + 1 < P.length → q - 4 = slot4 pend (P.length - 1 - (i + 1)) := fun h => by
      have q2 : (slot4 pend (P.length - 1 - (i + 1))).toNat = _ := hl.toNat (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [q2, BitVec.toNat_sub, qn, show (4 : W).toNat = 4 from rfl]; omega
    have hsh : (lw >>> i) >>> (1 : Nat) = lw >>> (i + 1) := by rw [BitVec.shiftRight_add]
    have hbit : (lw >>> i &&& 1 = 0) ↔ lw.toNat.testBit i = false := by
      have e1 : (1 : W).toNat = 1 := rfl
      have key : (lw >>> i &&& 1).toNat = lw.toNat / 2 ^ i % 2 := by rw [BitVec.toNat_and, e1, Nat.and_one_is_mod, tn]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      constructor
      · intro e; rw [e, show (0 : W).toNat = 0 from rfl] at key; exact decide_eq_false (by omega)
      · intro e
        have := of_decide_eq_false e
        exact BitVec.eq_of_toNat_eq (by rw [key, show (0 : W).toNat = 0 from rfl]; omega)
    rw [hb]
    refine wp_seqM (fun vs s' => vs = loc q (slot4 d (o (i + 1)).length) ((o (i + 1)).foldl hstep h0) (lw >>> i) ∧ s'.ffi = s.ffi ∧
      Copied C m0 s'.mem d N (o (i + 1)) ∧ (lw.toNat.testBit i = true → P.reverse.getD i 0 ≠ 0)) ?_ ?_
    · refine wp_ite (fun c => wp_pure ?_) fun c => ?_
      · have hbf := hbit.mp c
        have : o (i + 1) = o i := by
          show (lowE _ _ (i + 1)).map V = (lowE _ _ i).map V
          rw [lowE_succ (by omega) (fun q => by rw [hbf] at q; exact nomatch q), hbf]; simp
        rw [this]
        exact ⟨rfl, rfl, hcm, fun q => by rw [hbf] at q; exact nomatch q⟩
      · have hbt : lw.toNat.testBit i = true := by
          cases hq : lw.toNat.testBit i with
          | true => rfl
          | false => exact absurd (hbit.mpr hq) c
        have hgx : P[P.length - 1 - i]? = some (P.reverse.getD i 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_reverse hiP, List.getElem?_eq_getElem (by omega)]; rfl
        generalize hx : P.reverse.getD i 0 = x at hgx
        have hxm : x ∈ P := List.mem_of_getElem? hgx
        have hrd : ld32 C m q = some (V x) := by
          have q8 := align8_toNat q
          have al := hl.al
          refine (ld32_congr (by omega) (hcm.same _ (by omega))).trans ?_
          rw [hqe]; exact hl.rd _ _ (by rw [List.getElem?_map, hgx]; rfl)
        refine wp_ev (a := V x) hrd (wp_ite (fun _ => wp_throw (hX _)) fun hv => ?_)
        have hx0 : x ≠ 0 := fun c => hv (hV0 x hxm c)
        obtain ⟨m2, g1, g2, g3⟩ := snoc_at hcm.at_ (hlo x hxm) (by omega) (hd _ (by omega))
        have ho : o (i + 1) = o i ++ [V x] := by
          show (lowE _ _ (i + 1)).map V = (lowE _ _ i).map V ++ _
          rw [lowE_succ (by omega) (fun _ => by rw [hx]; exact hx0), hbt, List.map_append, hx]; rfl
        refine wp_upd (m := m2) g1 (wp_pure ⟨?_, rfl, ?_, fun _ => hx0⟩)
        · rw [ho, List.length_append, List.foldl_append, slot4_succ]; rfl
        · rw [ho]; exact ⟨g2, fun a ha => (g3 a (by omega)).trans (hcm.same a ha)⟩
    · rintro vs ⟨m', c', f'⟩ ⟨rfl, hf', hcm', hx'⟩
      rw [hk]
      refine wp_pure ⟨i + 1, q - 4, hiP, hq4, by rw [hsh], hf', hcm', fun j hj hb => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hnz j hj hb
      · exact hx' hb

/-- Changes of the words of the frame store only keep what the constructors keep. -/
theorem FrGot.of_S {s s' : St σ} {g : Except NM.L2.Err (Nat × NM.L2.State)} {x : W} (hG : Region.Dom C)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hT : FarTab C s.mem I cells) (hc : FrcOK C s.mem I fs) (hs : SameF s.ffi s'.ffi)
    {f' : Nat} {fs' : NM.L2.State} {I' : IdMap} {F' : FrSt} (e1 : g = .ok (f', fs')) (hgr : Grow fs fs') (e2 : x = I'.F f')
    (e3 : IdExt I I' fs) (e4 : I'.V = I.V) (e5 : Mach C s'.mem I' S F' cells nn fs' ty) (e6 : ∀ a, ¬ AreaS a → s'.mem a = s.mem a) :
    FrGot C s I S nn fs ty g x s' := by
  have hCS : ∀ a, AreaC a → ¬ AreaS a := fun a ha q => by have := q.cases; unfold AreaC at ha; omega
  exact ⟨hs, f', fs', I', F', cells, e1, e2, e3, e4, e5, hc.frame e3 hgr fun a ha => e6 a (hCS a ha),
    hfar.frame (fun _ _ => by rw [e4]) hgr.vals fun a ha => e6 a (FcOwn.notS (.inl ha)),
    hT.frame hG hfar (fun _ _ => by rw [e4]) fun a ha => e6 a (FcOwn.notS (.inr ha)), fun a ha _ _ => e6 a ha⟩

/-- **`fr_make_n`** is `frMake`. -/
theorem fr_make_n_wp {s : St σ} (hG : Region.Dom C) (hF : ∀ a : W, a.toNat % 8 = 0 → AreaFC a → C.dom a = true)
    (hX : ∀ w s, X (nm [69, 114, 114]) w s) (h : Mach C s.mem I S F cells nn fs ty)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hT : FarTab C s.mem I cells) (hc : FrcOK C s.mem I fs) (hh : DropOk s.ffi relName)
    (hdom : ∀ a : W, a.toNat % 8 = 0 → AreaC a → C.dom a = true) (hN : NodeRep C s.mem I nn fs.nodes)
    {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) {n : Nat} {e : NM.L2.NEnt} (hn : fs.nodes[n]? = some e)
    {pend : W} {P : List Nat} (hPv : ∀ x ∈ P, x < fs.vals.size) (hPl : P.length < 2 ^ 64) (hPa : ArgsAt C s.mem pend (P.map I.V))
    (hPo : pend.toNat + 4 * P.length ≤ 2 ^ 34 ∨ 2 ^ 34 + 2 ^ 31 ≤ pend.toNat) :
    wp (Nm.l_fr_make_n C (I.F f) (I.N n) pend (BitVec.ofNat 64 P.length)) (FrGot C s I S nn fs ty (NM.L2.frMake f n P fs)) X s := by
  obtain ⟨-, ⟨fl, hfl, hfl'⟩, M, ⟨mw, hmw, hM⟩, hkeep⟩ := hN.row n e hn
  have hff : NM.L2.frMake f n P fs =
      internF ⟨if e.lp then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord M.toNat) 0 (P.reverse ++ fr.slots)⟩ fs := by
    unfold NM.L2.frMake
    simp only [hn, hf]
    rw [NM.L2.trimGoI_congr hkeep]
  have hlo : ∀ x ∈ P, lo32 (I.V x) = I.V x := fun x hx => lo32_small (h.V_lt' (hPv x hx))
  have kn : (BitVec.ofNat 64 P.length).toNat = P.length := by rw [BitVec.toNat_ofNat]; omega
  have kinj : ∀ j, j < 2 ^ 64 → BitVec.ofNat 64 P.length = BitVec.ofNat 64 j → P.length = j := fun j hj q => by
    have := congrArg BitVec.toNat q; rw [kn, BitVec.toNat_ofNat] at this; omega
  unfold Nm.l_fr_make_n
  show wp (Nm.s_fr_make_n C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_fr_make_n]
  refine wp_ev (a := mw) (by exact hmw) (wp_retS (wp_seqM (fun vs s' => s = s' ∧ vs = [M, I.F f, I.N n, pend, BitVec.ofNat 64 P.length]) ?_ ?_))
  · rcases hM with ⟨h1, rfl⟩ | ⟨h1, -, h2, -⟩
    · exact wp_ite (fun e => absurd e h1) fun _ => wp_pure ⟨rfl, rfl⟩
    · exact wp_ite (fun _ => wp_ev (a := M) (by exact h2) (wp_pure ⟨rfl, rfl⟩)) fun e => absurd h1 e
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_ite (fun c => ?_) fun hk0 => ?_
  · -- no new binding
    have hP0 : P = [] := List.length_eq_zero_iff.mp (kinj 0 (by decide) c)
    subst hP0
    have hfm : NM.L2.frMake f n [] fs = NM.L2.frFor f n fs := by unfold NM.L2.frMake NM.L2.frFor; simp only [hn, hf]; rfl
    rw [hfm]
    refine wp_call ((fr_for_wp (s := s.dec) (fun s => hX _ s) h hfar hc hh.hint hdom hN hf hn).imp ?_ fun _ _ _ x => wp_throw x)
    rintro x s' ⟨u1, f', fs', I', F', u2, u3, u4, u5, u6, u7, u8⟩
    have hgr : Grow fs fs' := by
      unfold NM.L2.frFor at u2; simp only [hn, hf] at u2; exact (internF_grow u2).1
    have hA : ∀ a, FcOwn a → ¬ AreaS a ∧ ¬ AreaC a := fun a ha => ⟨ha.notS, fun q => by
      rcases ha with ha | ha
      · unfold AreaC at q; unfold AreaFC at ha; omega
      · exact fcTab_out ha (.inr (.inl q))⟩
    exact wp_pure ⟨u1, f', fs', I', F', cells, u2, u3, u4, u5, u6, u7,
      hfar.frame (fun _ _ => by rw [u5]) hgr.vals fun a ha => u8 a (hA a (.inl ha)).1 (hA a (.inl ha)).2,
      hT.frame hG hfar (fun _ _ => by rw [u5]) fun a ha => u8 a (hA a (.inr ha)).1 (hA a (.inr ha)).2, fun a a1 a2 _ => u8 a a1 a2⟩
  have hP0 : P.length ≠ 0 := fun q => hk0 (by
    show BitVec.ofNat 64 P.length = 0
    rw [q]; rfl)
  rw [hff]
  refine wp_seqI (fun vs s' => s = s' ∧ vs = [M, I.F f, I.N n, pend, BitVec.ofNat 64 P.length]) (wp_ite (fun c => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
  · -- one new binding
    obtain ⟨v, rfl⟩ : ∃ v, P = [v] := List.length_eq_one_iff.mp (kinj 1 (by decide) c)
    have hv := hPv v List.mem_cons_self
    refine wp_seqI (fun vs s' => s = s' ∧ M &&& 1 = 0 ∧ vs = [M, I.F f, I.N n, pend, BitVec.ofNat 64 [v].length])
      (wp_ite (fun c => wp_pure ⟨rfl, c, rfl⟩) fun _ => ?_) ?_
    · have hrd : ld32 C s.mem pend = some (I.V v) := by have := hPa.rd 0 (I.V v) rfl; rwa [slot4_zero] at this
      refine wp_ev (a := I.V v) (by exact hrd) (wp_ite (fun _ => wp_throw (hX _ _)) fun c2 => wp_ev (a := fl) (by exact hfl) ?_)
      rw [hfl']
      have hv0 : v ≠ 0 := fun q => c2 (by rw [q]; exact h.v0)
      exact wp_popS (wp_call ((fr_make_c1_wp (s := s.dec) hG hF hX h hfar hT hc hh hdom hf M e.lp (k := 1) hv (.inl ⟨rfl, hv0⟩)).imp
        (fun x s' q => wp_pure q) fun _ _ _ x => wp_throw x))
    · rintro vs s' ⟨rfl, c, rfl⟩
      refine wp_ev (a := fl) (by exact hfl) ?_
      rw [hfl']
      show wp _ (midQ _ (retQ (FrGot C s I S nn fs ty (internF ⟨_, trimGoI _ 0 (v :: fr.slots)⟩ fs)))) X s
      rw [NM.L2.trimGoI_drop0 (bit0.mp c)]
      have key := fr_make_c1_wp (s := s.dec) hG hF hX h hfar hT hc hh hdom hf M e.lp (k := 2) (z := 0) h.st.vpos (.inr ⟨rfl, rfl⟩)
      rw [h.v0] at key
      exact wp_call (key.imp (fun x s' q => wp_pure q) fun _ _ _ x => wp_throw x)
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_ite (fun c => ?_) fun _ => wp_throw (hX _ _)
  have hM63 : M.toNat < 2 ^ 63 := Nat.lt_of_not_le ((and_ovf M).mp c)
  clear c
  obtain ⟨w, hw, hrow⟩ := h.row hf
  obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  have hok := h.st.ff.ok f fr hf
  have hw0 := hw
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have r0 : (rowF (I.F f)).toNat = 8 * (I.F f).toNat := rowF_toNat (by omega)
  have hmask : (BitVec.ofNat 64 w.mask).toNat = w.mask := by
    rw [BitVec.toNat_ofNat, w2, Nat.mod_eq_of_lt (fPack_word_lt _)]
  have hlow : w.mask % 2 ^ 63 = NM.L2.maskLow (fr.slots.take 63) := by rw [w2]; exact FPk.word_low (fPack_low_lt _)
  have hfm : ld64 C s.mem (I.F f <<< (3 : Nat) + 8) = some (BitVec.ofNat 64 w.mask) := hrow.fm
  have hinst : ld32 C s.mem (I.F f <<< (3 : Nat)) = some (nw w.inst) := hrow.inst
  have hcnt : ld32 C s.mem (I.F f <<< (3 : Nat) + 20) = some (BitVec.ofNat 64 w.ents.length) := by
    have := hrow.cnt; simp only [fkey, List.length_map] at this; exact this
  have hents : ArgsAt C s.mem (I.F f <<< (3 : Nat) + 36) (w.ents.map I.V) := hrow.ents
  have hel : w.ents.length ≤ 64 := by have := hrow.len; simp only [fkey, List.length_map] at this; exact this
  have hlows := and_low (BitVec.ofNat 64 w.mask)
  rw [hmask] at hlows
  refine wp_ev (a := BitVec.ofNat 64 w.mask) (by exact hfm) (wp_ev (a := fl) (by exact hfl) (wp_popS ?_))
  generalize hSM : BitVec.ofNat 64 w.mask &&& 9223372036854775807 = SM at hlows
  generalize hIN : (if e.lp then w.inst else 0) = inn
  let R2 : List W := [I.F f <<< (3 : Nat), M, I.F f, I.N n, pend, BitVec.ofNat 64 P.length]
  -- the instance
  refine wp_seqM (fun vs s' => s = s' ∧ vs = nw inn :: SM :: R2) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_ev (a := nw w.inst) (by exact hinst) (wp_pure ⟨rfl, ?_⟩)
    all_goals
      rw [hfl'] at q
      cases hl : e.lp <;> rw [hl] at q hIN
    · rw [← hIN, ← hSM]; rfl
    · exact absurd q (by decide)
    · exact absurd rfl q
    · rw [← hIN, ← hSM]; rfl
  rintro vs s' ⟨rfl, rfl⟩
  -- the parts of the mask
  have pk0 := Nat.two_pow_pos P.length
  have hbig : ¬ P.length < 63 → M.toNat / 2 ^ P.length = 0 ∧ M.toNat % 2 ^ P.length = M.toNat := fun q => by
    have : 2 ^ 63 ≤ 2 ^ P.length := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  have c63 : (BitVec.ofNat 64 P.length < 63) ↔ P.length < 63 := by
    rw [BitVec.lt_def, kn]; exact Iff.rfl
  refine wp_popS (wp_seqM (fun vs s' => s = s' ∧ ∃ LW TK : W, LW.toNat = M.toNat % 2 ^ P.length ∧
    TK.toNat = M.toNat / 2 ^ P.length &&& SM.toNat ∧ vs = LW :: TK :: nw inn :: SM :: R2) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have q : P.length < 63 := c63.mp q
      have q64 : (BitVec.ofNat 64 P.length).toNat < 64 := by rw [kn]; omega
      refine wp_ite (fun _ => wp_ite (fun _ => wp_pure ⟨rfl, _, _, ?_, ?_, rfl⟩) fun c => absurd q64 c) fun c => absurd q64 c
      · show (M &&& (1 : W) <<< (BitVec.ofNat 64 P.length).toNat - 1).toNat = _
        have p63 : 2 ^ P.length < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) q
        have e1 : (1 : W).toNat = 1 := rfl
        have : ((1 : W) <<< (BitVec.ofNat 64 P.length).toNat - 1).toNat = 2 ^ P.length - 1 := by
          rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, kn, e1, Nat.shiftLeft_eq, Nat.one_mul]; omega
        rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
      · show (M >>> (BitVec.ofNat 64 P.length).toNat &&& SM).toNat = _
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, kn, Nat.shiftRight_eq_div_pow]
    · have q := hbig fun c => q (c63.mpr c)
      refine wp_pure ⟨rfl, M, 0, q.2.symm, ?_, rfl⟩
      rw [q.1, Nat.zero_and]; rfl
  rintro vs s' ⟨rfl, LW, TK, hLW, hTK0, rfl⟩
  have hTKn : TK.toNat = M.toNat / 2 ^ P.length &&& w.mask % 2 ^ 63 := by rw [hTK0, hlows]
  let FM : W := BitVec.ofNat 64 (2 ^ P.length * (M.toNat / 2 ^ P.length &&& w.mask % 2 ^ 63) + M.toNat % 2 ^ P.length)
  have hm1 : 2 ^ P.length * (M.toNat / 2 ^ P.length &&& w.mask % 2 ^ 63) ≤ 2 ^ P.length * (M.toNat / 2 ^ P.length) :=
    Nat.mul_le_mul_left _ Nat.and_le_left
  have hm2 := Nat.div_add_mod M.toNat (2 ^ P.length)
  have hFMn : FM.toNat = 2 ^ P.length * (M.toNat / 2 ^ P.length &&& w.mask % 2 ^ 63) + M.toNat % 2 ^ P.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine wp_popS (wp_seqM (fun vs s' => s = s' ∧ vs = FM :: LW :: TK :: nw inn :: SM :: R2) ?_ ?_)
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, ?_⟩
    · have q : P.length < 63 := c63.mp q
      have q64 : (BitVec.ofNat 64 P.length).toNat < 64 := by rw [kn]; omega
      refine wp_ite (fun _ => wp_pure ⟨rfl, ?_⟩) fun c => absurd q64 c
      have : TK <<< (BitVec.ofNat 64 P.length).toNat ||| LW = FM := by
        apply BitVec.eq_of_toNat_eq
        have hsl : 2 ^ P.length * TK.toNat < 2 ^ 64 := by rw [hTKn]; omega
        rw [hFMn, ← hTKn, BitVec.toNat_or, BitVec.toNat_shiftLeft, kn, Nat.shiftLeft_eq, Nat.mul_comm TK.toNat, Nat.mod_eq_of_lt hsl, hLW,
          ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ pk0)]
      exact congrArg (· :: LW :: TK :: nw inn :: SM :: R2) this
    · have q := hbig fun c => q (c63.mpr c)
      have : LW = FM := by
        apply BitVec.eq_of_toNat_eq
        rw [hFMn, q.1, q.2, Nat.zero_and, Nat.mul_zero, Nat.zero_add, hLW, q.2]
      exact congrArg (· :: LW :: TK :: nw inn :: SM :: R2) this
  rintro vs s' ⟨rfl, rfl⟩
  have hD := h.st.fra.dom
  have n1 := h.st.fra.n1
  have n0 := chain_le h.st.fra.chain
  have f0 : F0.toNat = 2147483648 := rfl
  have hFn : (BitVec.ofNat 64 F.n).toNat = F.n := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev (a := BitVec.ofNat 64 F.n)
    (by show ld64 C _ FWP = _; rw [ld64, ite_eq_left hD.fw, h.st.fra.nxt]) (wp_popS ?_)
  let H0 : W := (FM ^^^ nw inn <<< (32 : Nat)) * 11400714819323198485
  let d : W := BitVec.ofNat 64 F.n <<< (3 : Nat) + 36
  have r8 : (rowF (BitVec.ofNat 64 F.n)).toNat = 8 * F.n := by
    rw [rowF_toNat (by omega), hFn]
  have hd36 : d.toNat = 8 * F.n + 36 := by
    show (rowF (BitVec.ofNat 64 F.n) + 36).toNat = _
    rw [← r8]; exact addK _ 36 (by omega)
  have p36 : (I.F f <<< (3 : Nat) + 36).toNat = 8 * (I.F f).toNat + 36 := by
    show (rowF (I.F f) + 36).toNat = _; rw [← r0]; exact addK _ 36 (by omega)
  have hrowN : (I.F f).toNat + fsize (F.key (I.F f)) ≤ F.n := by
    have := (chain_mem h.st.fra.chain (h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1).1).2
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hdd : ∀ j, j < 64 → C.dom (align8 (slot4 d j)) = true := fun j hj => by
    have q := align8_toNat (slot4 d j)
    have q2 : (slot4 d j).toNat = d.toNat + 4 * j := by
      simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact hD.reg _ (by omega) (by omega) (by omega)
  have hc0 : Copied C s.mem s.mem d 64 [] :=
    ⟨⟨by omega, by simp only [List.length_nil]; omega, fun j x hx => by simp at hx⟩, fun _ _ => rfl⟩
  have hrl : P.reverse.length = P.length := List.length_reverse
  -- the new slots
  refine wp_seqM (fun vs s' => SameF s.ffi s'.ffi ∧ (∀ j, j < P.length → LW.toNat.testBit j = true → P.reverse.getD j 0 ≠ 0) ∧
    Copied C s.mem s'.mem d 64 (((keepL LW.toNat P.reverse).filter (· ≠ 0)).map I.V) ∧
    vs = d :: slot4 d (((keepL LW.toNat P.reverse).filter (· ≠ 0)).map I.V).length ::
      (((keepL LW.toNat P.reverse).filter (· ≠ 0)).map I.V).foldl hstep H0 :: FM :: 0 :: TK :: nw inn :: SM :: R2) ?_ ?_
  · refine wp_popS ?_
    have hq0 : pend + (BitVec.ofNat 64 P.length - 1) <<< (2 : Nat) = slot4 pend (P.length - 1) := by
      have : BitVec.ofNat 64 P.length - 1 = BitVec.ofNat 64 (P.length - 1) := by
        have o1 : (1 : W).toNat = 1 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, kn, BitVec.toNat_ofNat, o1]; omega
      rw [this, shl_off4]; rfl
    have hmlt : M.toNat % 2 ^ P.length ≤ M.toNat := Nat.mod_le _ _
    exact wp_low (N := 64) (V := I.V) hc0 hPa hlo (fun x _ q => by rw [q]; exact h.v0) (by omega) hq0 (by rw [hLW]; exact Nat.mod_lt _ pk0)
      (by omega) (by decide) (by omega) hdd (by omega)
      (fun q e h t => q :: d :: e :: h :: FM :: t :: TK :: nw inn :: SM :: R2)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun s => hX _ s)
      (fun m' c q hcp hnz => ⟨.refl _, hnz, hcp, rfl⟩)
  rintro vs s2 ⟨hsf0, hnz, hcO, rfl⟩
  rw [hLW] at hnz hcO ⊢
  have htr := hw0.pushN h.st.ff.far hM63 e.lp P.reverse (by
    rw [hrl]; intro j hj hb
    exact hnz j hj (by rw [Nat.testBit_mod_two_pow, decide_eq_true hj, hb]; rfl))
  generalize hK : NM.L2.fPushN M.toNat e.lp P.reverse w = K at htr
  have hKi : K.inst = inn := by subst hK hIN; rfl
  have hKf : K.far = 0 := by subst hK; rfl
  have hKm0 : BitVec.ofNat 64 K.mask = FM := by subst hK; unfold NM.L2.fPushN; dsimp only; rw [hrl]
  have hKe : K.ents = (keepL (M.toNat % 2 ^ P.length) P.reverse).filter (· ≠ 0) ++
    NM.L2.selE 63 (w.mask % 2 ^ 63) (M.toNat / 2 ^ P.length) w.ents := by subst hK; unfold NM.L2.fPushN; dsimp only; rw [hrl]
  generalize hO : (keepL (M.toNat % 2 ^ P.length) P.reverse).filter (· ≠ 0) = O at hKe hcO ⊢
  have hTe : NM.L2.selE 63 (w.mask % 2 ^ 63) (M.toNat / 2 ^ P.length) w.ents = NM.L2.selE 64 SM.toNat TK.toNat w.ents := by
    have q1 : SM.toNat < 2 ^ 63 := by rw [hlows]; exact Nat.mod_lt _ (Nat.two_pow_pos 63)
    rw [NM.L2.selE_more 63 _ _ _ q1, hTKn, hlows, NM.L2.selE_and]
  rw [hTe] at hKe
  have hcn : w.ents.length = NM.L2.popBelow SM.toNat 64 := by
    rw [w3, NM.L2.ents_len, hlows, hlow]; rfl
  have hfr' : FrOK fs.vals.size ⟨if e.lp then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord M.toNat) 0 (P.reverse ++ fr.slots)⟩ := by
    refine ⟨trimGoI_noTrail _ _ _, fun x hx => ?_, ?_⟩
    · rcases trimGoI_mem hx with rfl | hx
      · exact h.st.vpos
      · rcases List.mem_append.mp hx with hx | hx
        · exact hPv x (List.mem_reverse.mp hx)
        · exact hok.slots x hx
    · show (if _ then _ else _) < _
      split
      · exact hok.inst
      · decide
  have hKslot : ∀ x ∈ K.ents, x ≠ 0 ∧ x < fs.vals.size := fun x hx => by
    rw [htr.2.2.1] at hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    exact ⟨by simpa using hx2, hfr'.slots x (List.mem_of_mem_take hx1)⟩
  have hwslot : ∀ x ∈ w.ents, lo32 (I.V x) = I.V x := fun x hx =>
    hents.lo _ (List.mem_map_of_mem hx)
  have hKl : K.ents.length ≤ 64 := by
    rw [htr.2.2.1, NM.L2.ents_len]; exact NM.L2.popBelow_le 64 _
  have hfd36 : 36 + 4 * w.ents.length ≤ 8 * fsize (F.key (I.F f)) := by
    obtain ⟨w2', hw2', hk'⟩ := h.st.ff.row f fr hf
    obtain rfl := FRep.det h.st.ff.far hw2' hw0
    rw [hk']; unfold fsize fkey; simp only [List.length_map]; omega
  have hKm : K.ents.map I.V = O.map I.V ++ (NM.L2.selE 64 SM.toNat TK.toNat w.ents).map I.V := by rw [hKe, List.map_append]
  have hKl2 : O.length + (NM.L2.selE 64 SM.toNat TK.toNat w.ents).length ≤ 64 := by rw [hKe, List.length_append] at hKl; exact hKl
  -- the copy
  refine wp_popS (wp_seqM (fun vs s' => SameF s.ffi s'.ffi ∧ Copied C s.mem s'.mem d 64 (K.ents.map I.V) ∧
    ∃ q tk sm, vs = q :: d :: slot4 d (K.ents.map I.V).length :: (K.ents.map I.V).foldl hstep H0 ::
      FM :: 0 :: tk :: nw inn :: sm :: R2) ?_ ?_)
  · rw [hKm]
    refine wp_ite (fun e => ?_) fun e => ?_
    · have e : TK = SM := e
      have hall : NM.L2.selE 64 SM.toNat TK.toNat w.ents = w.ents := by
        rw [e]; exact NM.L2.selE_all 64 _ _ _ (Nat.and_self _) (Nat.le_of_eq hcn)
      rw [hall] at hKl2 ⊢
      refine wp_ev (a := BitVec.ofNat 64 w.ents.length) ?_ (wp_popS ?_)
      · refine (ld32_congr ?_ (hcO.same _ (.inl ?_))).trans hcnt
        all_goals
          have q20 : (I.F f <<< (3 : Nat) + 20).toNat = 8 * (I.F f).toNat + 20 := by
            show (rowF (I.F f) + 20).toNat = _; rw [← r0]; exact addK _ 20 (by omega)
          have q8 := align8_toNat (I.F f <<< (3 : Nat) + 20)
        · show (I.F f <<< (3 : Nat) + 20).toNat % 4 = 0
          omega
        · show (align8 (I.F f <<< (3 : Nat) + 20)).toNat < _
          omega
      have hsl : (I.F f <<< (3 : Nat) + 36 + BitVec.ofNat 64 w.ents.length <<< (2 : Nat)) =
          slot4 (I.F f <<< (3 : Nat) + 36) (w.ents.map I.V).length := by rw [shl_off4, List.length_map]; rfl
      have key := wp_copyH (X := X) (h0 := H0) (N := 64) hcO hents (fun x hx => hents.lo x hx)
        (by simp only [List.length_map]; omega) (by omega) hdd
        (by rw [List.length_map]; omega)
        (cond := fun x1 x2 => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
        (body := fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0)) fun v =>
          PM.upd (fun x_1 => st32 C x_1 (x.getD 3 0) v) (PM.pure (SR.norm
            (((x.set 4 ((x.getD 4 0 ^^^ v) * 14029467366897019727)).set 3 (x.getD 3 0 + 4)).set 1 (x.getD 1 0 + 4)))))
        (fun q e h => slot4 (I.F f <<< (3 : Nat) + 36) (w.ents.map I.V).length :: q :: d :: e :: h ::
          FM :: 0 :: TK :: nw inn :: SM :: R2) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
        (Q := popQ List.tail (normQ fun vs s' => SameF s.ffi s'.ffi ∧ Copied C s.mem s'.mem d 64 (O.map I.V ++ w.ents.map I.V) ∧
          ∃ q tk sm, vs = q :: d :: slot4 d (O.map I.V ++ w.ents.map I.V).length :: (O.map I.V ++ w.ents.map I.V).foldl hstep H0 ::
            FM :: 0 :: tk :: nw inn :: sm :: R2))
        (fun m' c hcp => ⟨hsf0, hcp, _, _, _, rfl⟩)
      rw [← hsl] at key
      exact key
    · have hsub : NM.L2.SubB TK.toNat SM.toNat := by
        show TK.toNat &&& SM.toNat = TK.toNat
        rw [hTKn, hlows, Nat.and_assoc, Nat.and_self]
      refine wp_sel (X := X) (h0 := H0) (N := 64) (V := I.V) hcO hents hwslot
        (by rw [List.length_map]; exact hKl2) (by omega) hsub hcn hdd (by omega)
        (fun q e h t u => q :: d :: e :: h :: FM :: 0 :: t :: nw inn :: u :: R2)
        (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun m' c q u hcp => ⟨hsf0, hcp, _, _, _, rfl⟩)
  rintro vs ⟨m', c', f'⟩ ⟨hsf, hcp, q, tk', sm', rfl⟩
  have hcp : Copied C s.mem m' d 64 (K.ents.map I.V) := hcp
  have hM' : Mach C m' I S F cells nn fs ty := h.scratch fun a ha => hcp.same a (by omega)
  have hlenq : (slot4 d (K.ents.map I.V).length - d) >>> (2 : Nat) = BitVec.ofNat 64 K.ents.length := by
    apply BitVec.eq_of_toNat_eq
    have q2 : (slot4 d (K.ents.map I.V).length).toNat = d.toNat + 4 * K.ents.length := by
      simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat, List.length_map]; omega
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, q2, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have key := fr_commit_mach (s := St.dec ⟨m', c', f'⟩) (fd := 0) (g := fun a => (ld32 C m' (rowV a + 12)).getD 0) (fun s => hX _ s) hM' htr hfr'
    hcp.at_ (fun q => absurd (by rw [hKf]; rfl) q) (fun x hx => hM'.vdw (hKslot x hx).1 (hKslot x hx).2) (hh.same hsf).hint
  rw [hKi, hKf, hKm0] at key
  show wp (PM.call (Nm.l_fr_commit C ((slot4 d (K.ents.map I.V).length - d) >>> (2 : Nat)) (nw inn)
    FM 0 ((K.ents.map I.V).foldl hstep H0)) _ _) _ _ _
  rw [hlenq]
  have epre : (fkey I K).pre = (K.ents.map I.V).foldl hstep H0 := by
    show (K.ents.map I.V).foldl hstep ((BitVec.ofNat 64 K.mask ^^^ nw K.inst <<< (32 : Nat) ^^^ nw K.far) * 11400714819323198485) = _
    rw [hKi, hKf, hKm0, show nw 0 = (0 : W) from rfl, xz]
  rw [epre] at key
  refine wp_call (key.imp ?_ fun _ _ _ x => wp_throw x)
  rintro x s' ⟨e1, f1, fs', I', F', e2, e3, e4, e5, e6, e7⟩
  exact wp_pure (FrGot.of_S hG hfar hT hc (hsf.trans e1) e2 (internF_grow e2).1 e3 e4 e5 e6 fun a ha => (e7 a ha).trans (hcp.same a (by
    have : ¬ (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) := fun q => ha (.inr (.inl (.inl q)))
    omega)))

end
end ConPanqueque.Lift.Stores
#print axioms NM.L2.FRep.pushN
#print axioms ConPanqueque.Lift.Stores.wp_low
#print axioms ConPanqueque.Lift.Stores.fr_make_n_wp
