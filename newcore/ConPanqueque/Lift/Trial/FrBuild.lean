import ConPanqueque.Lift.Trial.FrMakeN
import ConPanqueque.NM.L2.Iota

/-!
# Trial: `fr_build`

**`fr_build_wp`**: the frame of a node under explicit bindings, given as words in memory (outermost first), is `frBuild`.
-/

namespace NM.L2

/-- The row `fr_build` builds: `M` the mask word, `xs` the slots, innermost first. -/
def fBuildW (M : Nat) (lp : Bool) (i far : Nat) (xs : List Nat) : FW where
  inst := if lp then i else 0
  mask := (M % 2 ^ 63 &&& maskLow (xs.take 63)) + if far ≠ 0 then 2 ^ 63 else 0
  far := far
  ents := (keepL (M % 2 ^ 63) (xs.take 63)).filter (· ≠ 0)

theorem FRep.build {cells : Array FCell} (hc : FarOK cells) (M : Nat) (lp : Bool) (i : Nat) {far : Nat} {xs : List Nat} (hn : NoTrail xs)
    (hf : far < cells.size) (hd : farL cells far = if 2 ^ 63 ≤ M then xs.drop 63 else []) :
    FRep cells (fBuildW M lp i far xs) ⟨if lp then i else 0, trimGoI (Mask.ofWord M) 0 xs⟩ := by
  obtain ⟨t1, t2, t3⟩ := fPack_trim' (Mask.ofWord M) (xs := xs) fun _ => hn.drop 63
  have t3 : (fPack (trimGoI (Mask.ofWord M) 0 xs)).far = if 2 ^ 63 ≤ M then xs.drop 63 else [] := by
    rw [t3]; unfold Mask.ofWord; simp only [decide_eq_true_eq]
  refine ⟨rfl, ?_, t2.symm, hf, hd.trans t3.symm⟩
  unfold FPk.word
  rw [t1]
  have ho : (fPack (trimGoI (Mask.ofWord M) 0 xs)).ovf = !(fPack (trimGoI (Mask.ofWord M) 0 xs)).far.isEmpty := rfl
  rw [ho, t3, ← hd]
  show _ + _ = _ + _
  congr 1
  by_cases h0 : far = 0
  · subst h0; rfl
  · have := hc.ne_nil hf (Nat.pos_of_ne_zero h0)
    cases hq : farL cells far with
    | nil => exact absurd hq this
    | cons a l => rw [ite_eq_left h0]; rfl

theorem noTrail_of_ne {xs : List Nat} (h : ∀ x ∈ xs, x ≠ 0) : NoTrail xs := fun q => h 0 (List.mem_of_getLast? q) rfl

end NM.L2

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FW FCell FRep FarOK farL internF trimGoI fPack_word_lt keepL maskLow fBuildW)

variable {σ : Type}

theorem lowE_big {lw i : Nat} {xs : List Nat} (h : xs.length ≤ i) : lowE lw xs (i + 1) = lowE lw xs i := by
  unfold lowE
  rw [List.take_of_length_le (by rw [NM.L2.keepL_length]; omega), List.take_of_length_le (by rw [NM.L2.keepL_length]; omega)]

/-- The entries of the first 63 slots. -/
theorem lowE_63 (lw : Nat) (xs : List Nat) : lowE lw xs 63 = (keepL lw (xs.take 63)).filter (· ≠ 0) := by
  refine NM.L2.filter_congr_getD _ _ fun j => ?_
  rw [NM.L2.take_getD, NM.L2.keepL_getD, NM.L2.keepL_getD, NM.L2.take_getD]
  by_cases h : j < 63
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; split <;> rfl

/-- The mask of the first `i` slots. -/
def fmN (lw : Nat) (xs : List Nat) (i : Nat) : Nat := (lw &&& maskLow (xs.take 63)) % 2 ^ i

theorem fmN_bit (lw : Nat) (xs : List Nat) (i j : Nat) : (fmN lw xs i).testBit j = (decide (j < i) && (lw.testBit j && decide (j < 63 ∧ xs.getD j 0 ≠ 0))) := by
  unfold fmN
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, NM.L2.testBit_maskLow, NM.L2.take_getD]
  by_cases h : j < 63 <;> simp [h]

theorem fmN_lt (lw : Nat) (xs : List Nat) (i : Nat) : fmN lw xs i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem fmN_all {lw i : Nat} {xs : List Nat} (h : i = 63 ∨ lw / 2 ^ i = 0) : fmN lw xs i = lw &&& maskLow (xs.take 63) := by
  unfold fmN
  refine Nat.mod_eq_of_lt ?_
  rcases h with rfl | h
  · have := NM.L2.maskLow_lt (xs.take 63)
    have h2 : 2 ^ (xs.take 63).length ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; omega)
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  · have : lw < 2 ^ i := by
      rcases Nat.div_eq_zero_iff.mp h with q | q
      · exact absurd q (Nat.ne_of_gt (Nat.two_pow_pos i))
      · exact q
    exact Nat.lt_of_le_of_lt Nat.and_le_left this

theorem lowE_same {lw j : Nat} {xs : List Nat} (h : lw.testBit j = false ∨ xs.length ≤ j) : lowE lw xs (j + 1) = lowE lw xs j := by
  by_cases hj : j < xs.length
  · have hb := h.resolve_right (by omega)
    rw [lowE_succ hj (fun q => by rw [hb] at q; exact nomatch q), hb]; simp
  · exact lowE_big (by omega)

theorem fmN_same {lw j : Nat} {xs : List Nat} (h : lw.testBit j = false ∨ xs.length ≤ j) : fmN lw xs (j + 1) = fmN lw xs j := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [fmN_bit, fmN_bit]
  by_cases hk : k = j
  · subst hk
    rcases h with h | h
    · rw [h]; simp
    · simp [List.getElem?_eq_none h]
  · have : (k < j + 1) ↔ k < j := by omega
    simp only [this]

theorem fmN_new {lw j : Nat} {xs : List Nat} (hb : lw.testBit j = true) (hj : j < 63) (hx : xs.getD j 0 ≠ 0) :
    BitVec.ofNat 64 (fmN lw xs j) ||| (1 : W) <<< j = BitVec.ofNat 64 (fmN lw xs (j + 1)) := by
  have l0 := fmN_lt lw xs j; have l1 := fmN_lt lw xs (j + 1)
  have p0 : 2 ^ j ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have p1 : 2 ^ (j + 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : fmN lw xs (j + 1) < 2 ^ 64),
    show (1 : W).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_or, fmN_bit, fmN_bit, Nat.testBit_two_pow]
  by_cases hk : j = k
  · subst hk
    rw [List.getD_eq_getElem?_getD] at hx
    simp [hb, hj, hx]
  · have : (k < j + 1) ↔ k < j := by omega
    simp only [this, hk, decide_false, Bool.or_false]

theorem bitAt {lw : W} {j : Nat} : (lw >>> j &&& 1 = 0) ↔ lw.toNat.testBit j = false := by
  have e1 : (1 : W).toNat = 1 := rfl
  have key : (lw >>> j &&& 1).toNat = lw.toNat / 2 ^ j % 2 := by
    rw [BitVec.toNat_and, e1, Nat.and_one_is_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  constructor
  · intro e; rw [e, show (0 : W).toNat = 0 from rfl] at key; exact decide_eq_false (by omega)
  · intro e
    have := of_decide_eq_false e
    exact BitVec.eq_of_toNat_eq (by rw [key, show (0 : W).toNat = 0 from rfl]; omega)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- **The hash of a list in memory.** -/
theorem wp_hash {s : St σ} {d e h0 : W} {l : List W} {cond : List W → St σ → Option W} {body : List W → PM σ SR} (hl : ArgsAt C s.mem d l) (he : e = slot4 d l.length)
    (loc : W → W → List W) (hcd : ∀ q h s, cond (loc q h) s = some (if q < e then 1 else 0))
    (hb : ∀ q h, body (loc q h) = PM.ev (fun s => ld32 C s.mem q) fun v => PM.pure (.norm (loc (q + 4) (hstep h v))))
    {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (hQ : ∀ c, Q (.norm (loc e (l.foldl hstep h0))) ⟨s.mem, c, s.ffi⟩) :
    wp (PM.while cond body (loc d h0)) Q X s := by
  refine wp_while (fun vs s' => ∃ j, j ≤ l.length ∧ vs = loc (slot4 d j) ((l.take j).foldl hstep h0) ∧ s'.ffi = s.ffi ∧ s'.mem = s.mem) ?_
    ⟨0, Nat.zero_le _, by rw [slot4_zero]; rfl, rfl, rfl⟩
  rintro vs ⟨m, c, f⟩ ⟨j, hj, rfl, hf, hm⟩
  obtain rfl : f = s.ffi := hf
  obtain rfl : m = s.mem := hm
  have q1 := hl.toNat hj
  have q2 := hl.toNat (Nat.le_refl l.length)
  refine ⟨_, hcd _ _ _, fun h => ?_, fun h => ?_⟩
  · have : ¬ slot4 d j < e := fun c => by rw [ite_eq_left c] at h; exact absurd h (by decide)
    rw [he, BitVec.lt_def] at this
    obtain rfl : j = l.length := by omega
    rw [List.take_length, ← he]
    exact hQ c
  · have : slot4 d j < e := Decidable.byContradiction fun c => h (ite_eq_right c)
    rw [he, BitVec.lt_def] at this
    have hj' : j < l.length := by omega
    have hx : l[j]? = some l[j] := List.getElem?_eq_getElem hj'
    rw [hb]
    exact wp_ev (a := l[j]) (hl.rd j _ hx) (wp_pure ⟨j + 1, hj', by rw [foldl_take_succ hx, ← slot4_succ], rfl, rfl⟩)

set_option maxHeartbeats 2000000 in
/-- **`fr_build`** is `frBuild`. -/
theorem fr_build_wp {s : St σ} (hG : Region.Dom C) (hF : ∀ a : W, a.toNat % 8 = 0 → AreaFC a → C.dom a = true)
    (hX : ∀ w s, X (nm [69, 114, 114]) w s) (h : Mach C s.mem I S F cells nn fs ty)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hT : FarTab C s.mem I cells) (hc : FrcOK C s.mem I fs) (hh : DropOk s.ffi relName)
    (hN : NodeRep C s.mem I nn fs.nodes) {i : Nat} (hi : i < 2 ^ 32) {n : Nat} {e : NM.L2.NEnt} (hn : fs.nodes[n]? = some e)
    {vp : W} {P : List Nat} (hPv : ∀ x ∈ P, x < fs.vals.size ∧ x ≠ 0) (hPa : ArgsAt C s.mem vp (P.map I.V))
    (hPo : (2 ^ 30 ≤ vp.toNat ∧ vp.toNat + 4 * P.length ≤ 2 ^ 34) ∨ (SSBn ≤ vp.toNat ∧ vp.toNat + 4 * P.length ≤ 148176371712)) :
    wp (Nm.l_fr_build C (nw i) vp (BitVec.ofNat 64 P.length) (I.N n)) (FrGot C s I S nn fs ty (NM.L2.frBuild n i P fs)) X s := by
  obtain ⟨-, ⟨fl, hfl, hfl'⟩, M, ⟨mw, hmw, hM⟩, hkeep⟩ := hN.row n e hn
  have hff : NM.L2.frBuild n i P fs = internF ⟨if e.lp then i else 0, trimGoI (NM.L2.Mask.ofWord M.toNat) 0 P.reverse⟩ fs := by
    unfold NM.L2.frBuild
    simp only [hn]
    rw [NM.L2.trimGoI_congr hkeep]
  rw [hff]
  have hs0 : SSBn = 143881404416 := rfl
  have hPl : P.length < 2 ^ 33 := by omega
  have kn : (BitVec.ofNat 64 P.length).toNat = P.length := by rw [BitVec.toNat_ofNat]; omega
  generalize hxs : P.reverse = xs
  have hxl : xs.length = P.length := by rw [← hxs, List.length_reverse]
  have hxv : ∀ x ∈ xs, x < fs.vals.size ∧ x ≠ 0 := fun x hx => hPv x (List.mem_reverse.mp (hxs ▸ hx))
  have hnt : NM.L2.NoTrail xs := NM.L2.noTrail_of_ne fun x hx => (hxv x hx).2
  have hPo' : ∀ a : W, a.toNat % 4 = 0 → vp.toNat ≤ a.toNat → a.toNat + 4 ≤ vp.toNat + 4 * P.length → ¬ FcOwn (align8 a) := fun a a1 a2 a3 q => by
    have q8 := align8_toNat a
    rcases q with q | q
    · unfold AreaFC at q; omega
    · have e1 : nFAR.d.toNat = 68719481856 := rfl
      have e2 : nFAR.p.toNat = 220924477440 := rfl
      have e3 : GFC.toNat = 68719477792 := rfl
      rcases q with q | q
      · rw [q] at q8; omega
      · unfold T64.Own at q; omega
  unfold Nm.l_fr_build
  show wp (Nm.s_fr_build C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_fr_build]
  refine wp_ev (a := mw) (by exact hmw) (wp_retS (wp_seqM (fun vs s' => s = s' ∧ vs = [M, nw i, vp, BitVec.ofNat 64 P.length, I.N n]) ?_ ?_))
  · rcases hM with ⟨h1, rfl⟩ | ⟨h1, -, h2, -⟩
    · exact wp_ite (fun e => absurd e h1) fun _ => wp_pure ⟨rfl, rfl⟩
    · exact wp_ite (fun _ => wp_ev (a := M) (by exact h2) (wp_pure ⟨rfl, rfl⟩)) fun e => absurd h1 e
  rintro vs s' ⟨rfl, rfl⟩
  generalize hIN : (if e.lp then i else 0) = inn
  refine wp_ev (a := fl) (by exact hfl) (wp_seqM (fun vs s' => s = s' ∧ vs = [M, nw inn, vp, BitVec.ofNat 64 P.length, I.N n]) ?_ ?_)
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
    all_goals
      rw [hfl'] at q
      cases hl : e.lp <;> rw [hl] at q hIN
    · rw [← hIN]; rfl
    · exact absurd q (by decide)
    · exact absurd rfl q
    · rw [← hIN]; rfl
  rintro vs s' ⟨rfl, rfl⟩
  -- the far list
  refine wp_popS (wp_seqM (fun vs s' => s = s' ∧ ∃ bg : W, (bg = 0 ↔ ¬ (2 ^ 63 ≤ M.toNat ∧ 63 < P.length)) ∧
    vs = [bg, 0, M, nw inn, vp, BitVec.ofNat 64 P.length, I.N n]) ?_ ?_)
  · refine wp_ite (fun q => wp_pure ⟨rfl, 0, ⟨fun _ c => (and_ovf M).mp q c.1, fun _ => rfl⟩, rfl⟩) fun q => ?_
    have q : 2 ^ 63 ≤ M.toNat := Decidable.byContradiction fun c => q ((and_ovf M).mpr c)
    have c63 : ((63 : W) < BitVec.ofNat 64 P.length) ↔ 63 < P.length := by rw [BitVec.lt_def, kn]; exact Iff.rfl
    exact wp_ite (fun c => wp_pure ⟨rfl, 1, ⟨fun c => absurd c (by decide), fun d => absurd ⟨q, c63.mp c⟩ d⟩, rfl⟩) fun c =>
      wp_pure ⟨rfl, 0, ⟨fun _ d => c (c63.mpr d.2), fun _ => rfl⟩, rfl⟩
  rintro vs s' ⟨rfl, bg, hbg, rfl⟩
  have same : FarDone C s s I fs.vals.size cells cells 0 [] := ⟨.refl _, hfar, hT, h.st.ff.far, Nat.le_refl _, fun _ _ => rfl, h.st.ff.far.pos, rfl, fun _ _ q => q, fun _ _ => rfl⟩
  have hR : ∀ {s1 cells' far l}, FarDone C s s1 I fs.vals.size cells cells' far l → Mach C s1.mem I S F cells' nn fs ty := fun hd =>
    h.far_grow hd.ok hd.le (by have := hd.rep.sz; omega) hd.old (fun a ha => hd.out a fun q => q.notS ha) hd.dep
  have hrd : ∀ {s1 cells' far l}, FarDone C s s1 I fs.vals.size cells cells' far l → ArgsAt C s1.mem vp (P.map I.V) := fun hd =>
    ⟨hPa.al, hPa.fits, fun j x hx => by
      have hj : j < P.length := by have := (List.getElem?_eq_some_iff.mp hx).1; rwa [List.length_map] at this
      have q := hPa.toNat (j := j) (by rw [List.length_map]; omega)
      have al := hPa.al
      exact (ld32_congr (by omega) (hd.out _ (hPo' _ (by omega) (by omega) (by omega)))).trans (hPa.rd j x hx)⟩
  refine wp_seqM (fun vs s' => ∃ cells' far, FarDone C s s' I fs.vals.size cells cells' far (if 2 ^ 63 ≤ M.toNat then xs.drop 63 else []) ∧
    vs = [bg, nw far, M, nw inn, vp, BitVec.ofNat 64 P.length, I.N n]) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨cells, 0, ?_, rfl⟩) fun q => ?_
    · have : (if 2 ^ 63 ≤ M.toNat then xs.drop 63 else []) = [] := by
        split
        · rename_i c
          exact List.drop_eq_nil_of_le (by have := Nat.le_of_not_lt fun d => hbg.mp q ⟨c, d⟩; omega)
        · rfl
      rw [this]; exact same
    · obtain ⟨b1, b2⟩ : 2 ^ 63 ≤ M.toNat ∧ 63 < P.length := Decidable.byContradiction fun c => q (hbg.mpr c)
      rw [ite_eq_left b1]
      refine wp_popS (wp_while (fun vs s' => ∃ k cells' far, k ≤ P.length - 63 ∧ FarDone C s s' I fs.vals.size cells cells' far (P.take k).reverse ∧
        vs = [BitVec.ofNat 64 k, bg, nw far, M, nw inn, vp, BitVec.ofNat 64 P.length, I.N n]) ?_ ⟨0, cells, 0, Nat.zero_le _, same, rfl⟩)
      rintro vs s1 ⟨k, cells', far, hk, hd, rfl⟩
      have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
      have el : (BitVec.ofNat 64 P.length - 63).toNat = P.length - 63 := by
        rw [BitVec.toNat_sub, kn, show (63 : W).toNat = 63 from rfl]; omega
      have clt : (BitVec.ofNat 64 k < BitVec.ofNat 64 P.length - 63) ↔ k < P.length - 63 := by rw [BitVec.lt_def, ek, el]
      refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
      · have : ¬ k < P.length - 63 := fun d => by
          have c : (if BitVec.ofNat 64 k < BitVec.ofNat 64 P.length - 63 then (1 : W) else 0) = 0 := c
          rw [ite_eq_left (clt.mpr d)] at c; exact absurd c (by decide)
        obtain rfl : k = P.length - 63 := by omega
        refine ⟨cells', far, ?_, rfl⟩
        rw [← hxs, List.drop_reverse]; exact hd
      · have hk' : k < P.length - 63 := Decidable.byContradiction fun d => c (ite_eq_right fun q => d (clt.mp q))
        have hkP : k < P.length := by omega
        have hx : P[k]? = some P[k] := List.getElem?_eq_getElem hkP
        generalize P[k] = x at hx
        obtain ⟨hx1, hx0⟩ := hPv x (List.mem_of_getElem? hx)
        have hM1 := hR hd
        refine wp_ev (a := I.V x) (by
          show ld32 C s1.mem (vp + BitVec.ofNat 64 k <<< (2 : Nat)) = _
          rw [shl_off4]; exact (hrd hd).rd k _ (by rw [List.getElem?_map, hx]; rfl)) ?_
        have key := far_cons_wp (C := C) (X := X) (s := s1.dec.dec) hG hF (fun s => hX _ s) h.vids hd.rep hd.ok hd.tab (hh.same hd.ffi) hx1 hd.lt
          (fun c0 => ⟨_, hM1.vdw c0 hx1⟩)
        refine wp_seqS (wp_call (key.imp ?_ fun _ _ _ x => wp_throw x))
        rintro y s2 ⟨u1, c1, cells2, rfl, u3, u4, u5, u6, u7, u8, u9, u10, ud, u11⟩
        refine wp_pure (wp_pure ⟨k + 1, cells2, c1, hk', ⟨hd.ffi.trans u1, u9, u10, u8, Nat.le_trans hd.le u6,
          fun i hi => (u7 i (Nat.lt_of_lt_of_le hi hd.le)).trans (hd.old i hi), u4, ?_,
          fun dv q1 q2 => ud dv (h.dvok (fun a ha => hd.out a fun q => q.notS ha) q1) (hd.dep dv q1 q2), fun q hq => (u11 q hq).trans (hd.out q hq)⟩, ?_⟩)
        · rw [u5, hd.den, List.take_add_one, hx, List.reverse_append]; rfl
        · have : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, ek, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]
          rw [← this]; rfl
  rintro vs s1 ⟨cells', far, hd, rfl⟩
  have h1 := hR hd
  have hP1 := hrd hd
  have hsz' := hd.rep.sz
  have hfl32 : far < 2 ^ 32 := by have := hd.lt; omega
  have hh1 : DropOk s1.ffi relName := hh.same hd.ffi
  have htr := NM.L2.FRep.build hd.ok M.toNat e.lp i hnt hd.lt hd.den
  -- the entries
  have hD := h1.st.fra.dom
  have n1 := h1.st.fra.n1
  have n0 := chain_le h1.st.fra.chain
  have f0 : F0.toNat = 2147483648 := rfl
  have hFn : (BitVec.ofNat 64 F.n).toNat = F.n := by rw [BitVec.toNat_ofNat]; omega
  have r8 : (rowF (BitVec.ofNat 64 F.n)).toNat = 8 * F.n := by rw [rowF_toNat (by omega), hFn]
  have hd36 : (rowF (BitVec.ofNat 64 F.n) + 36).toNat = 8 * F.n + 36 := by rw [← r8]; exact addK _ 36 (by omega)
  refine wp_ev (a := BitVec.ofNat 64 F.n)
    (by show ld64 C _ FWP = _; rw [ld64, ite_eq_left hD.fw, h1.st.fra.nxt]) (wp_popS ?_)
  have hLW := and_low M
  generalize hLWe : M &&& 9223372036854775807 = LW at hLW
  generalize hde : rowF (BitVec.ofNat 64 F.n) + 36 = d at hd36
  have hde' : BitVec.ofNat 64 F.n <<< (3 : Nat) + 36 = d := hde
  let R : List W := [bg, nw far, LW, nw inn, vp, BitVec.ofNat 64 P.length, I.N n]
  let o : Nat → List W := fun j => (lowE LW.toNat xs j).map I.V
  let st : Nat → List W := fun j => 0 :: BitVec.ofNat 64 j :: d :: slot4 d (o j).length :: BitVec.ofNat 64 (fmN LW.toNat xs j) :: R
  have ol : ∀ j, (o j).length ≤ j := fun j => by
    show ((lowE LW.toNat xs j).map I.V).length ≤ j
    rw [List.length_map]; exact lowE_len _ _ _
  have hdd : ∀ j, j < 64 → C.dom (align8 (slot4 d j)) = true := fun j hj => by
    have q := align8_toNat (slot4 d j)
    have q2 : (slot4 d j).toNat = d.toNat + 4 * j := by simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact hD.reg _ (by omega) (by omega) (by omega)
  refine wp_seqM (fun vs s' => ∃ j, (j = 63 ∨ LW.toNat / 2 ^ j = 0) ∧ vs = st j ∧ s'.ffi = s1.ffi ∧ Copied C s1.mem s'.mem d 64 (o j)) ?_ ?_
  · refine wp_while (fun vs s' => ∃ j, j ≤ 63 ∧ vs = st j ∧ s'.ffi = s1.ffi ∧ Copied C s1.mem s'.mem d 64 (o j)) ?_
      ⟨0, Nat.zero_le _, ?_, rfl, ⟨⟨by omega, by show _ + 4 * 0 < _; omega, fun j x hx => by simp [o, lowE] at hx⟩, fun _ _ => rfl⟩⟩
    · rintro vs ⟨m, c, f⟩ ⟨j, hj, rfl, hf, hcm⟩
      obtain rfl : f = s1.ffi := hf
      have hcm : Copied C s1.mem m d 64 (o j) := hcm
      have ej : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
      have clt : (BitVec.ofNat 64 j < 63) ↔ j < 63 := by rw [BitVec.lt_def, ej]; exact Iff.rfl
      refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
      · have : ¬ j < 63 := fun d => by
          have c : (if BitVec.ofNat 64 j < 63 then (1 : W) else 0) = 0 := c
          rw [ite_eq_left (clt.mpr d)] at c; exact absurd c (by decide)
        exact ⟨j, .inl (by omega), rfl, rfl, hcm⟩
      have hj' : j < 63 := Decidable.byContradiction fun d => c (ite_eq_right fun q => d (clt.mp q))
      clear c
      have e1 : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, ej, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]
      have ej1 : (BitVec.ofNat 64 (j + 1)).toNat = j + 1 := by rw [BitVec.toNat_ofNat]; omega
      have oj := ol j
      refine wp_ite (fun _ => ?_) fun c => absurd (show (BitVec.ofNat 64 j).toNat < 64 by omega) c
      refine wp_seqM (fun vs s' => vs = 0 :: BitVec.ofNat 64 j :: d :: slot4 d (o (j + 1)).length :: BitVec.ofNat 64 (fmN LW.toNat xs (j + 1)) :: R ∧ s'.ffi = s1.ffi ∧
        Copied C s1.mem s'.mem d 64 (o (j + 1))) ?_ ?_
      · have hsame : LW.toNat.testBit j = false ∨ xs.length ≤ j → st j = 0 :: BitVec.ofNat 64 j :: d :: slot4 d (o (j + 1)).length ::
            BitVec.ofNat 64 (fmN LW.toNat xs (j + 1)) :: R ∧ o (j + 1) = o j := fun q => by
          have : o (j + 1) = o j := congrArg (List.map I.V) (lowE_same q)
          exact ⟨by rw [this, fmN_same q], this⟩
        refine wp_ite (fun c => ?_) fun c => ?_
        · have c : LW >>> (BitVec.ofNat 64 j).toNat &&& 1 = 0 := c
          rw [ej] at c
          obtain ⟨g1, g2⟩ := hsame (.inl (bitAt.mp c))
          exact wp_pure ⟨g1, rfl, by rw [g2]; exact hcm⟩
        have hbt : LW.toNat.testBit j = true := by
          cases hq : LW.toNat.testBit j with
          | true => rfl
          | false => exact absurd (by show LW >>> (BitVec.ofNat 64 j).toNat &&& 1 = 0; rw [ej]; exact bitAt.mpr hq) c
        refine wp_ite (fun c => ?_) fun c => ?_
        · have c : BitVec.ofNat 64 j < BitVec.ofNat 64 P.length := c
          rw [BitVec.lt_def, ej, kn] at c
          have hgx : P[P.length - 1 - j]? = some (xs.getD j 0) := by
            rw [← hxs, List.getD_eq_getElem?_getD, List.getElem?_reverse c, List.getElem?_eq_getElem (by omega)]; rfl
          generalize hx : xs.getD j 0 = x at hgx
          obtain ⟨hx1, hx0⟩ := hPv x (List.mem_of_getElem? hgx)
          have ea : BitVec.ofNat 64 P.length - 1 - BitVec.ofNat 64 j = BitVec.ofNat 64 (P.length - 1 - j) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub, BitVec.toNat_sub, kn, ej, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega
          have hrdx : ld32 C m (vp + (BitVec.ofNat 64 P.length - 1 - BitVec.ofNat 64 j) <<< (2 : Nat)) = some (I.V x) := by
            rw [ea, shl_off4]
            have q := hP1.toNat (j := P.length - 1 - j) (by rw [List.length_map]; omega)
            have al := hP1.al
            have q8 := align8_toNat (slot4 vp (P.length - 1 - j))
            have e2 : ld32 C m (slot4 vp (P.length - 1 - j)) = ld32 C s1.mem (slot4 vp (P.length - 1 - j)) := ld32_congr (by omega) (hcm.same _ (by omega))
            exact e2.trans (hP1.rd _ _ (by rw [List.getElem?_map, hgx]; rfl))
          obtain ⟨m2, g1, g2, g3⟩ := snoc_at hcm.at_ (lo32_small (h1.V_lt' hx1)) (by omega) (hdd _ (by omega))
          have ho : o (j + 1) = o j ++ [I.V x] := by
            show (lowE _ _ (j + 1)).map I.V = (lowE _ _ j).map I.V ++ _
            rw [lowE_succ (by omega) (fun _ => by rw [hx]; exact hx0), hbt, List.map_append, hx]; rfl
          refine wp_ev (a := I.V x) (by exact hrdx) (wp_upd (m := m2) (by exact g1) (wp_ite (fun _ => wp_pure ⟨?_, rfl, ?_⟩)
            fun c => absurd (show (BitVec.ofNat 64 j).toNat < 64 by omega) c))
          · show 0 :: BitVec.ofNat 64 j :: d :: (slot4 d (o j).length + 4) :: (BitVec.ofNat 64 (fmN LW.toNat xs j) ||| (1 : W) <<< (BitVec.ofNat 64 j).toNat) :: R = _
            rw [ej, fmN_new hbt hj' (by rw [hx]; exact hx0), ho, List.length_append, slot4_succ]; rfl
          · rw [ho]; exact ⟨g2, fun a ha => (g3 a (by omega)).trans (hcm.same a ha)⟩
        · have c : ¬ BitVec.ofNat 64 j < BitVec.ofNat 64 P.length := c
          rw [BitVec.lt_def, ej, kn] at c
          obtain ⟨g1, g2⟩ := hsame (.inr (by omega))
          exact wp_pure ⟨g1, rfl, by rw [g2]; exact hcm⟩
      · rintro vs s2 ⟨rfl, hf2, hc2⟩
        refine wp_ite (fun _ => wp_ite (fun q => wp_pure ?_) fun _ => wp_pure ?_) fun c => absurd (show (BitVec.ofNat 64 j + 1).toNat < 64 by rw [e1, ej1]; omega) c
        · have q : LW >>> (BitVec.ofNat 64 j + 1).toNat = 0 := q
          rw [e1, ej1] at q
          refine ⟨j + 1, .inr ?_, by show 0 :: (BitVec.ofNat 64 j + 1) :: _ = _; rw [e1], hf2, hc2⟩
          rw [← Nat.shiftRight_eq_div_pow, ← BitVec.toNat_ushiftRight, q]; rfl
        · exact ⟨j + 1, hj', by show 0 :: (BitVec.ofNat 64 j + 1) :: _ = _; rw [e1], hf2, hc2⟩
    · show 0 :: 0 :: (BitVec.ofNat 64 F.n <<< (3 : Nat) + 36) :: (BitVec.ofNat 64 F.n <<< (3 : Nat) + 36) :: 0 :: [bg, nw far, M &&& 9223372036854775807, nw inn, vp, BitVec.ofNat 64 P.length, I.N n] = st 0
      rw [hde', hLWe]
      have e0 : o 0 = [] := rfl
      have e2 : fmN LW.toNat xs 0 = 0 := Nat.mod_one _
      show _ = 0 :: BitVec.ofNat 64 0 :: d :: slot4 d (o 0).length :: BitVec.ofNat 64 (fmN LW.toNat xs 0) :: R
      rw [e0, e2, List.length_nil, slot4_zero]; rfl
  rintro vs ⟨m', c', f'⟩ ⟨j, hj, rfl, hf', hcp⟩
  obtain rfl : f' = s1.ffi := hf'
  generalize hK : fBuildW M.toNat e.lp i far xs = K at htr
  have hKi : K.inst = inn := by subst hK hIN; rfl
  have hKf : K.far = far := by subst hK; rfl
  have hKe : K.ents = lowE LW.toNat xs j := by
    have e63 : lowE LW.toNat xs j = lowE LW.toNat xs 63 := by
      rcases hj with rfl | hj
      · rfl
      · rw [lowE_all hj, lowE_all]
        have := M.isLt
        exact Nat.div_eq_of_lt (by rw [hLW]; omega)
    rw [e63, lowE_63, hLW]; subst hK; rfl
  have hKm : K.mask = fmN LW.toNat xs j + if far ≠ 0 then 2 ^ 63 else 0 := by
    rw [fmN_all hj, hLW]; subst hK; rfl
  have hml : fmN LW.toNat xs j < 2 ^ 63 := by
    rw [fmN_all hj, hLW]; exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  have hoe : o j = K.ents.map I.V := by rw [hKe]
  have hcp : Copied C s1.mem m' d 64 (K.ents.map I.V) := by rw [← hoe]; exact hcp
  have hst : st j = 0 :: BitVec.ofNat 64 j :: d :: slot4 d (K.ents.map I.V).length :: BitVec.ofNat 64 (fmN LW.toNat xs j) :: R := by
    show _ :: _ :: _ :: slot4 d (o j).length :: _ = _; rw [hoe]
  rw [hst]
  have hKl : K.ents.length ≤ 63 := by
    rw [hKe]; rcases hj with rfl | hj
    · exact lowE_len _ _ _
    · rw [lowE_all hj, ← lowE_all (i := 63) (Nat.div_eq_of_lt (by rw [hLW]; exact Nat.mod_lt _ (by decide)))]; exact lowE_len _ _ _
  refine wp_seqM (fun vs s' => s' = ⟨m', c', s1.ffi⟩ ∧ vs = 0 :: BitVec.ofNat 64 j :: d :: slot4 d (K.ents.map I.V).length :: BitVec.ofNat 64 K.mask :: R) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
    · have : far = 0 := nw_inj hfl32 (by decide) (show nw far = 0 from q)
      show 0 :: BitVec.ofNat 64 j :: d :: slot4 d (K.ents.map I.V).length :: BitVec.ofNat 64 (fmN LW.toNat xs j) :: R = _
      rw [hKm, ite_eq_right (fun c => c this), Nat.add_zero]
    · have : far ≠ 0 := fun c => q (by show nw far = 0; rw [c]; rfl)
      have em : (BitVec.ofNat 64 (fmN LW.toNat xs j)).toNat = fmN LW.toNat xs j := by rw [BitVec.toNat_ofNat]; omega
      have : BitVec.ofNat 64 (fmN LW.toNat xs j) ||| 9223372036854775808 = BitVec.ofNat 64 K.mask := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.or_comm, or_ovf (by rw [em]; exact hml), em, hKm, ite_eq_left this, BitVec.toNat_ofNat]; omega
      rw [← this]; rfl
  rintro vs s' ⟨rfl, rfl⟩
  let H0 : W := (BitVec.ofNat 64 K.mask ^^^ nw inn <<< (32 : Nat) ^^^ nw far) * 11400714819323198485
  let R3 : List W := 0 :: BitVec.ofNat 64 j :: d :: slot4 d (K.ents.map I.V).length :: BitVec.ofNat 64 K.mask :: R
  refine wp_popS (wp_seqM (fun vs s' => (∃ c, s' = ⟨m', c, s1.ffi⟩) ∧ vs = (K.ents.map I.V).foldl hstep H0 :: R3) (wp_popS ?_) ?_)
  · exact wp_hash (s := ⟨m', c', s1.ffi⟩) (e := slot4 d (K.ents.map I.V).length) (h0 := H0) hcp.at_ rfl (fun q h => q :: h :: R3) (fun _ _ _ => rfl) (fun _ _ => rfl) fun c => ⟨⟨c, rfl⟩, rfl⟩
  rintro vs s' ⟨⟨c2, rfl⟩, rfl⟩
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
  have hKs : ∀ x ∈ K.ents, x ≠ 0 ∧ x < fs.vals.size := fun x hx => by
    rw [hKe] at hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    have hx0 : x ≠ 0 := by simpa using hx2
    refine ⟨hx0, ?_⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take hx1)
    have q := NM.L2.keepL_getD xs LW.toNat k
    rw [List.getD_eq_getElem?_getD, hk] at q
    have q : x = if LW.toNat.testBit k then xs.getD k 0 else 0 := q
    split at q
    · rw [List.getD_eq_getElem?_getD] at q
      cases hg : xs[k]? with
      | none => rw [hg] at q; exact absurd q hx0
      | some y => rw [hg] at q; exact q ▸ (hxv y (List.mem_of_getElem? hg)).1
    · exact absurd q hx0
  have hfr' : FrOK fs.vals.size ⟨if e.lp then i else 0, trimGoI (NM.L2.Mask.ofWord M.toNat) 0 xs⟩ :=
    ⟨NM.L2.trimGoI_noTrail _ _ 0, fun x hx => by
      rcases NM.L2.trimGoI_mem hx with q | q
      · rw [q]; exact h1.st.vpos
      · exact (hxv x q).1, by show (if e.lp then i else 0) < _; split <;> omega⟩
  have key := fr_commit_mach (s := St.dec ⟨m', c2, s1.ffi⟩) (g := fun a => (ld32 C m' (rowV a + 12)).getD 0) (fun s => hX _ s) hM' htr hfr'
    (by rw [hde]; exact hcp.at_) hfd (fun x hx => hM'.vdw (hKs x hx).1 (hKs x hx).2) hh1.hint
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
  have o1 : ∀ a, ¬ AreaS a → s'.mem a = s1.mem a := fun a ha => (e7 a ha).trans (hcp.same a (by
    have : ¬ (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) := fun q => ha (.inr (.inl (.inl q)))
    omega))
  have hgr := (internF_grow e2).1
  refine wp_pure ⟨hd.ffi.trans e1, f1, fs', I', F', cells', by rw [← hIN]; exact e2, e3, e4, e5, e6, hc.frame e4 hgr fun a ha => ?_,
    hd.rep.frame (fun v _ => by rw [e5]) hgr.vals fun a ha => o1 a (FcOwn.notS (.inl ha)),
    hd.tab.frame hG hd.rep (fun v _ => by rw [e5]) fun a ha => o1 a (FcOwn.notS (.inr ha)), fun a ha _ hb => (o1 a ha).trans (hd.out a hb)⟩
  have hA : ¬ AreaS a ∧ ¬ FcOwn a := ⟨fun q => by have := q.cases; unfold AreaC at ha; omega, fun q => by
    rcases q with q | q
    · unfold AreaC at ha; unfold AreaFC at q; omega
    · exact fcTab_out q (.inr (.inl ha))⟩
  exact (o1 a hA.1).trans (hd.out a hA.2)

end
end ConPanqueque.Lift.Stores
#print axioms NM.L2.FRep.build
#print axioms ConPanqueque.Lift.Stores.fr_build_wp
