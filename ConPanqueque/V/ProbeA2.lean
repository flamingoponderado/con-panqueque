import ConPanqueque.V.Probe1
import ConPanqueque.V.TwoA
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl ConPanqueque.VTag
open ConRon.Arena

/-!
# Probing an app tier with the key in registers

`probeA2` is `probeVA` (the packed-key app probe) in `probeV1`'s shape: the two key words are held in
`wb`/`wa` (not re-read through a pointer at every row), the hash is straight-line, a row is compared on its
two packed words, and the loop runs on the fuel `cc` alone (`nextP1`), leaving the answer in `cv`. Its loop
reuses `probeV1`'s invariant `I1` (`wa` and `ka` ride along in `B1.fr`). `probeA2_spec` concludes exactly as
`probeVA_spec`. The generic probe costs ~250 instructions on an `internApp` hit, this one ~140.
-/

namespace ConPanqueque.V

def probeA2Body : ProgHOL 64 :=
  .seq (.assign .local lV (.load .one (.op .add [vv lS, .shift .lsl (vv lJ) (.const 3)])))
   (.ite (.cmp .equal (vv lV) (.const 0)) (.assign .local lC (.const 0))
     (.ite (tagChk lV lWh) nextP1
      (.seq (.assign .local lV (lowE lV))
       (.ite (.cmp .equal (.load .one keyAE) (vv lWb))
         (.ite (.cmp .equal (.load .one (.op .add [keyAE, .const 8])) (vv lWa)) (.assign .local lC (.const 0)) nextP1)
         nextP1))))

def probeA2Loop : ProgHOL 64 := .while (vv lC) probeA2Body

def probeA2 : ProgHOL 64 :=
  .dec lWb .one (.load .one (vv lK)) (.dec lWa .one (.load .one (.op .add [vv lK, .const 8]))
  (.dec lWh .one (finE (.op .add [.panop .mul [vv lWb, .const hM], vv lWa])) (.dec lJ .one (vv lWh)
  (.dec lC .one (.op .add [vv lM, .const 1]) (.dec lV .one (.const 0)
  (.seq (.assign .local lJ (.op .and [vv lJ, vv lM]))
  (.seq probeA2Loop
   (.ite (.cmp .notEqual (vv lV) (.const 0)) (.return (hE (.op .sub [vv lV, .const 1]))) .skip))))))))

def probeA2K : ProgHOL 64 := .dec lKa .one kaE probeA2

section
variable {σ : Type} {α : Type} [DecidableEq α]

theorem eval_finE (s : PanSemStateFiniteExact 64 σ) (e : ExpHOL 64) (w : BitVec 64)
    (he : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) e = some (.val (.word w))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (finE e) =
      some (.val (.word (finW w))) := by
  simp [finE, finW, evalListHOLExact, evalHOLExact, he, panOpHOL, wordOpHOL, wordOp, valueIsWord,
    valueWord, wordShiftHOL]

theorem p2_step (t0 : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (rows : List α)
    (slots : List Nat) (n b : Nat) (S R W W1 KH : BitVec 64) (a : α) (ans : Option Nat)
    (hn : n = 2 ^ b) (hb : b ≤ 60) (hmem : VMem t0 enc (khD enc) rows slots n S R) (ha : enc a = [W, W1])
    (hkw : ∀ i (hi : i < rows.length), Words t0 (KH + BitVec.ofNat 64 (32 * i)) (enc rows[i]))
    (_hrl : rows.length < 2 ^ 58) (h2 : ∀ y, (enc y).length = 2)
    (lwa : t0.locals.lookup lWa = some (.val (.word W1))) (lka : t0.locals.lookup lKa = some (.val (.word KH)))
    (hnamed : ∀ (j i : Nat), slots[j]? = some (i + 1) → i < rows.length) (hinj : ∀ x y, enc x = enc y → x = y)
    (hWh : t0.locals.lookup lWh = some (.val (.word (hashW (enc a)))))
    (u : PanSemStateFiniteExact 64 σ) (hI : I1 t0 rows slots n S R W a ans u)
    (hgo : ∀ f, u.locals.lookup lC = some (.val (.word (BitVec.ofNat 64 f))) → f ≠ 0) :
    Stop (evaluateHOLFiniteState (decClockHOLFinite u) probeA2Body).1 ∨
      ((evaluateHOLFiniteState (decClockHOLFinite u) probeA2Body).1 = none ∧
        I1 t0 rows slots n S R W a ans (evaluateHOLFiniteState (decClockHOLFinite u) probeA2Body).2) := by
  obtain ⟨hB, f, j, hj, hlC, hlJ, hlV, br⟩ := hI
  have hf0 := hgo f hlC
  obtain ⟨_, hfn, hprobe⟩ := br.resolve_right (fun ⟨h, _⟩ => hf0 h)
  have hn60 : n ≤ 2 ^ 60 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  let v := decClockHOLFinite u
  have hBv : B1 t0 v n S R W := b1_dec hB
  unfold probeA2Body
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  -- load the slot
  obtain ⟨vs, hvs, hvs60, hsd, hsm⟩ := hmem.slot j hj
  have hsaddr := eval_slotAddr v S j (by omega) hBv.s (by lk [v]; exact hlJ)
  have hload : @evalHOLExact 64 σ _ v.toExact (fun a => Classical.propDecidable (v.memaddrs a))
      (.load .one (.op .add [vv lS, .shift .lsl (vv lJ) (.const 3)])) = some (.val (.word (slotW (khD enc) rows vs))) := by
    rw [eval_load_word v _ _ hsaddr (by show u.memaddrs _; rw [hB.addrs]; exact hsd)]
    show some (ValueHOL.val (u.memory _)) = _; rw [hB.mem, hsm]
  obtain ⟨w0, hlV⟩ := hlV
  rw [seq_normal _ (ConsLoop.assign_local v lV _ _ w0 hload (by lk [v]; exact hlV))]
  let vT := setVarHOLFinite lV (.val (.word (slotW (khD enc) rows vs))) v
  have hBT : B1 t0 vT n S R W := b1_set hBv _ (Or.inr (Or.inr rfl)) _
  have hvTV : vT.locals.lookup lV = some (.val (.word (slotW (khD enc) rows vs))) := lookup_setVar_same _ _ _
  have hvTC : vT.locals.lookup lC = some (.val (.word (BitVec.ofNat 64 (f' + 1)))) := by lk [vT, v]; exact hlC
  have hvTJ : vT.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))) := by lk [vT, v]; exact hlJ
  rw [ite_word vT _ _ _ _ (eval_eq0S vT lV enc rows vs hvs60 hvTV)]
  by_cases hv0 : vs = 0
  · subst hv0
    simp only [bw, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    rw [ConsLoop.assign_local vT lC (.const 0) 0 _ (by simp [evalHOLExact]) hvTC]
    have hans : ans = none := by rw [← hprobe]; simp [probe, hvs]
    refine Or.inr ⟨rfl, b1_set hBT _ (Or.inr (Or.inl rfl)) _, 0, j, hj, by lk; rfl, by lk; exact hvTJ,
      ⟨_, by lk; exact hvTV⟩, Or.inr ⟨rfl, by lk; rw [hvTV, hans]; rfl⟩⟩
  obtain ⟨i, rfl⟩ : ∃ i, vs = i + 1 := ⟨vs - 1, by omega⟩
  simp only [bw, show ¬ (i + 1 = 0) from by omega, ↓reduceIte, ne_eq, not_true_eq_false]
  have hi := hnamed j i hvs
  -- the tag test
  have hWT : vT.locals.lookup lWh = some (.val (.word (hashW (enc a)))) := by
    lk [vT, v]; rw [hB.fr lWh (by decide) (by decide) (by decide)]; exact hWh
  rw [ite_word vT _ _ _ _ (eval_tagChk vT lV lWh _ _ hvTV hWT)]
  by_cases htg : (slotW (khD enc) rows (i + 1) ^^^ (hashW (enc a) <<< (32 : Nat))) >>> (32 : Nat) ≠ 0
  · rw [ite_eq_left htg]
    have hne := tag_fail (khD enc) rows a i hi (by omega) htg
    have hnx : probe rows slots n a (f' + 1) j = probe rows slots n a f' ((j + 1) % n) := by
      have : rows[i]? ≠ some a := by simp [hi]; exact hne
      simp [probe, hvs, this]
    obtain ⟨u', e, hu'⟩ := p1_next t0 rows slots n b S R W a ans hn hb vT hBT f' j hj hvTC hvTJ ⟨_, hvTV⟩
      (by rw [← hnx]; exact hprobe) hfn
    rw [e]; exact Or.inr ⟨rfl, hu'⟩
  rw [ite_eq_right htg]
  rw [seq_normal _ (ConsLoop.assign_local vT lV _ (BitVec.ofNat 64 (i + 1)) _
    (by rw [eval_lowE vT lV _ hvTV, slotW_and (khD enc) rows _ (by omega)]) hvTV)]
  let v1 := setVarHOLFinite lV (.val (.word (BitVec.ofNat 64 (i + 1)))) vT
  have hB1 : B1 t0 v1 n S R W := b1_set hBT _ (Or.inr (Or.inr rfl)) _
  have hv1V : v1.locals.lookup lV = some (.val (.word (BitVec.ofNat 64 (i + 1)))) := lookup_setVar_same _ _ _
  have hv1C : v1.locals.lookup lC = some (.val (.word (BitVec.ofNat 64 (f' + 1)))) := by lk [v1]; exact hvTC
  have hv1J : v1.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))) := by lk [v1]; exact hvTJ
  have hka1 : v1.locals.lookup lKa = some (.val (.word KH)) := by
    rw [hB1.fr _ (by decide) (by decide) (by decide)]; exact lka
  have hwa1 : v1.locals.lookup lWa = some (.val (.word W1)) := by
    rw [hB1.fr _ (by decide) (by decide) (by decide)]; exact lwa
  have hkey := eval_keyAE v1 KH i (by omega) hka1 hv1V
  obtain ⟨x0, x1, hx⟩ : ∃ x0 x1, enc rows[i] = [x0, x1] := by
    have hl := h2 rows[i]
    generalize enc rows[i] = xs at hl
    match xs, hl with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  have hw := hkw i hi
  have e0 := hw 0 (by rw [hx]; simp)
  have e1 := hw 1 (by rw [hx]; simp)
  simp only [Nat.mul_zero, BitVec.add_zero] at e0
  have hnext : rows[i] ≠ a → probe rows slots n a (f' + 1) j = probe rows slots n a f' ((j + 1) % n) := by
    intro hne; have : rows[i]? ≠ some a := by simp [hi]; exact hne
    simp [probe, hvs, this]
  have go_next : rows[i] ≠ a →
      Stop (evaluateHOLFiniteState v1 nextP1).1 ∨ ((evaluateHOLFiniteState v1 nextP1).1 = none ∧
        I1 t0 rows slots n S R W a ans (evaluateHOLFiniteState v1 nextP1).2) := by
    intro hne
    obtain ⟨u', e, hu'⟩ := p1_next t0 rows slots n b S R W a ans hn hb v1 hB1 f' j hj hv1C hv1J ⟨_, hv1V⟩
      (by rw [← hnext hne]; exact hprobe) hfn
    rw [e]; exact Or.inr ⟨rfl, hu'⟩
  have hw0 : @evalHOLExact 64 σ _ v1.toExact (fun c => Classical.propDecidable (v1.memaddrs c))
      (.load .one keyAE) = some (.val (.word x0)) := by
    rw [eval_load_word v1 _ _ hkey (by rw [hB1.addrs]; exact e0.1), hB1.mem, e0.2]
    simp [hx]
  rw [ite_word v1 _ _ _ _ (ConsLoop.eval_cmp_of v1 .equal _ _ _ W hw0 (eval_vv v1 lWb _ hB1.w))]
  by_cases hxw : x0 = W
  · subst hxw
    have hc3 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal x0 x0 = true := by
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    simp only [hc3, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    have hw1 : @evalHOLExact 64 σ _ v1.toExact (fun c => Classical.propDecidable (v1.memaddrs c))
        (.load .one (.op .add [keyAE, .const 8])) = some (.val (.word x1)) := by
      rw [eval_load_word v1 _ _ (eval_add2 v1 _ _ _ _ hkey (eval_const v1 8)) (by rw [hB1.addrs]; exact e1.1),
        hB1.mem]
      rw [show KH + BitVec.ofNat 64 (32 * i) + 8 = KH + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * 1) from rfl,
        e1.2]
      simp [hx]
    rw [ite_word v1 _ _ _ _ (ConsLoop.eval_cmp_of v1 .equal _ _ _ W1 hw1 (eval_vv v1 lWa _ hwa1))]
    by_cases hxw1 : x1 = W1
    · subst hxw1
      have hc4 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal x1 x1 = true := by
        simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      simp only [hc4, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
      rw [ConsLoop.assign_local v1 lC (.const 0) 0 _ (by simp [evalHOLExact]) hv1C]
      have heq : rows[i] = a := hinj _ _ (by rw [hx, ha])
      have hans : ans = some i := by rw [← hprobe]; simp [probe, hvs, hi, heq]
      refine Or.inr ⟨rfl, b1_set hB1 _ (Or.inr (Or.inl rfl)) _, 0, j, hj, by lk; rfl, by lk; exact hv1J,
        ⟨_, by lk; exact hv1V⟩, Or.inr ⟨rfl, by lk; rw [hv1V, hans]; rfl⟩⟩
    · have hc2 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal x1 W1 = false := by
        simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hxw1]
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
      exact go_next (fun e => hxw1 (by
        have h3 : enc rows[i] = enc a := by rw [e]
        rw [hx, ha] at h3; simp at h3; exact h3))
  · have hc2 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal x0 W = false := by
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hxw]
    simp only [hc2, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    exact go_next (fun e => hxw (by
      have h3 : enc rows[i] = enc a := by rw [e]
      rw [hx, ha] at h3; exact List.head_eq_of_cons_eq h3))

theorem p2Loop_spec (t0 : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (rows : List α)
    (slots : List Nat) (n b : Nat) (S R W W1 KH : BitVec 64) (a : α) (ans : Option Nat)
    (hn : n = 2 ^ b) (hb : b ≤ 60) (hmem : VMem t0 enc (khD enc) rows slots n S R) (ha : enc a = [W, W1])
    (hkw : ∀ i (hi : i < rows.length), Words t0 (KH + BitVec.ofNat 64 (32 * i)) (enc rows[i]))
    (hrl : rows.length < 2 ^ 58) (h2 : ∀ y, (enc y).length = 2)
    (lwa : t0.locals.lookup lWa = some (.val (.word W1))) (lka : t0.locals.lookup lKa = some (.val (.word KH)))
    (hnamed : ∀ (j i : Nat), slots[j]? = some (i + 1) → i < rows.length) (hinj : ∀ x y, enc x = enc y → x = y)
    (hWh : t0.locals.lookup lWh = some (.val (.word (hashW (enc a)))))
    (u0 : PanSemStateFiniteExact 64 σ) (hI : I1 t0 rows slots n S R W a ans u0) :
    Stop (evaluateHOLFiniteState u0 probeA2Loop).1 ∨ ((evaluateHOLFiniteState u0 probeA2Loop).1 = none ∧
      I1 t0 rows slots n S R W a ans (evaluateHOLFiniteState u0 probeA2Loop).2 ∧
      (evaluateHOLFiniteState u0 probeA2Loop).2.locals.lookup lC = some (.val (.word 0))) := by
  have := while_stop (vv lC) probeA2Body (I1 t0 rows slots n S R W a ans)
    (fun u => I1 t0 rows slots n S R W a ans u ∧ u.locals.lookup lC = some (.val (.word 0)))
    (fun u hu => by
      obtain ⟨_, f, j, _, hlC, _, _, br⟩ := id hu
      refine ⟨BitVec.ofNat 64 f, by simp [evalHOLFinite, vv, evalHOLExact, hlC], fun h0 => ⟨hu, ?_⟩,
        fun h0 _ => p2_step t0 enc rows slots n b S R W W1 KH a ans hn hb hmem ha hkw hrl h2 lwa lka hnamed hinj hWh u hu ?_⟩
      · rw [hlC, h0]
      · intro f' hf' e; subst e
        rw [hlC] at hf'
        have h3 : BitVec.ofNat 64 f = BitVec.ofNat 64 0 := by
          injection hf' with h1; injection h1 with h2; injection h2
        exact h0 h3)
    u0 hI
  rcases this with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3⟩

end

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

theorem probeA2_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64))
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (K : BitVec 64)
    (hn : g.n = 2 ^ g.b) (hb : g.b ≤ 56) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hT : VT t enc rows ders slots g hu) (hinv : Inv (α := α) (homeV (khD enc) g.b) rows slots g.n)
    (hrel : TblRel tb rows mkI) (hK : Words t K (enc x))
    (lK' : t.locals.lookup lK = some (.val (.word K)))
    (lm : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (g.n - 1)))))
    (ls : t.locals.lookup lS = some (.val (.word g.S))) (lr : t.locals.lookup lR = some (.val (.word g.R)))
    (lhb : t.locals.lookup lHb = some (.val (.word base)))
    (h2 : ∀ y, (enc y).length = 2) (hKA : KA t g) (lka : t.locals.lookup lKa = some (.val (.word g.KH))) :
    PResV [] t hwd tb x (evaluateHOLFiniteState t probeA2) := by
  have hpos : 0 < g.n := hinv.pos
  have hxn : homeV (khD enc) g.b x < g.n := hinv.home_lt x
  obtain ⟨W, W1, hW⟩ : ∃ W W1, enc x = [W, W1] := by
    have hl := h2 x
    generalize enc x = xs at hl
    match xs, hl with
    | [w, w1], _ => exact ⟨w, w1, rfl⟩
  have e0 := hK 0 (by rw [hW]; simp)
  have e1 := hK 1 (by rw [hW]; simp)
  simp only [Nat.mul_zero, BitVec.add_zero] at e0
  have hWv : @evalHOLExact 64 σ _ t.toExact (fun a => Classical.propDecidable (t.memaddrs a))
      (.load .one (vv lK)) = some (.val (.word W)) := by
    rw [eval_load_word t _ _ (eval_vv t lK _ lK') e0.1, e0.2]; simp [hW]
  unfold probeA2
  rw [dec_word_eq t lWb _ W _ hWv]; apply presV_dec (v := W)
  let t1 := setVarHOLFinite lWb (.val (.word W)) t
  have hW1v : @evalHOLExact 64 σ _ t1.toExact (fun a => Classical.propDecidable (t1.memaddrs a))
      (.load .one (.op .add [vv lK, .const 8])) = some (.val (.word W1)) := by
    rw [eval_load_word t1 _ _ (eval_add_c t1 lK K 8 (by lk [t1]; exact lK')) e1.1]
    show some (ValueHOL.val (t.memory _)) = _
    rw [show K + 8 = K + BitVec.ofNat 64 (8 * 1) from rfl, e1.2]; simp [hW]
  rw [dec_word_eq t1 lWa _ W1 _ hW1v]; apply presV_dec (v := W1)
  let t2 := setVarHOLFinite lWa (.val (.word W1)) t1
  have hhv : @evalHOLExact 64 σ _ t2.toExact (fun a => Classical.propDecidable (t2.memaddrs a))
      (finE (.op .add [.panop .mul [vv lWb, .const hM], vv lWa])) = some (.val (.word (hashW [W, W1]))) := by
    have hF : hashF [W, W1] = W * hM + W1 := by simp [hashF]
    rw [hashW, hF]
    exact eval_finE t2 _ _ (eval_muladd t2 lWb _ W hM W1 (by lk [t2, t1]) (eval_vv t2 lWa _ (by lk [t2])))
  rw [dec_word_eq t2 lWh _ _ _ hhv]; apply presV_dec (v := hashW [W, W1])
  let t2h := setVarHOLFinite lWh (.val (.word (hashW [W, W1]))) t2
  rw [dec_word_eq t2h lJ (vv lWh) _ _ (eval_vv t2h lWh _ (lookup_setVar_same _ _ _))]; apply presV_dec (v := hashW [W, W1])
  let t3 := setVarHOLFinite lJ (.val (.word (hashW [W, W1]))) t2h
  have lM3 : t3.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (g.n - 1)))) := by lk [t3, t2h, t2, t1]; exact lm
  rw [dec_word_eq t3 lC (.op .add [vv lM, .const 1]) (BitVec.ofNat 64 g.n) _
    (by rw [eval_add2 t3 _ _ _ _ (eval_vv t3 lM _ lM3) (eval_const t3 1)]
        congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)]
  apply presV_dec (v := BitVec.ofNat 64 g.n)
  let t4 := setVarHOLFinite lC (.val (.word (BitVec.ofNat 64 g.n))) t3
  rw [dec_word_eq t4 lV (.const 0) 0 _ (eval_const t4 0)]; apply presV_dec (v := 0)
  let t5 := setVarHOLFinite lV (.val (.word 0)) t4
  have hhome : homeV (khD enc) g.b x = (hashW [W, W1]).toNat % 2 ^ g.b := by
    simp only [homeV, khD, hW]
  have hJv : @evalHOLExact 64 σ _ t5.toExact (fun a => Classical.propDecidable (t5.memaddrs a))
      (.op .and [vv lJ, vv lM]) = some (.val (.word (BitVec.ofNat 64 (homeV (khD enc) g.b x)))) := by
    have hj5 : t5.locals.lookup lJ = some (.val (.word (hashW [W, W1]))) := by lk [t5, t4, t3]
    have hm5 : t5.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (g.n - 1)))) := by lk [t5, t4]; exact lM3
    simp [vv, evalHOLExact, evalListHOLExact, hj5, hm5, wordOpHOL, wordOp, valueIsWord, valueWord]
    rw [show (g.n - 1) = 2 ^ g.b - 1 by rw [hn]]
    show _ &&& (_ &&& (18446744073709551615#64)) = _
    rw [show (18446744073709551615#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes, mask_home _ _ hb,
      hhome]
  rw [seq_normal _ (ConsLoop.assign_local t5 lJ _ _ (hashW [W, W1]) hJv (by lk [t5, t4, t3]))]
  let u0 := setVarHOLFinite lJ (.val (.word (BitVec.ofNat 64 (homeV (khD enc) g.b x)))) t5
  have hT0 : VT u0 enc rows ders slots g hu := vt_of_eq hT rfl rfl
  have hkw : ∀ i (hi : i < rows.length), Words u0 (g.KH + BitVec.ofNat 64 (32 * i)) (enc rows[i]) :=
    (ka_vt (show KA u0 g from ka_congr hKA (fun _ => rfl) rfl) hT0 rfl rfl rfl rfl).2
  let ans := probe rows slots g.n x g.n (homeV (khD enc) g.b x)
  have hB0 : B1 u0 u0 g.n g.S g.R W :=
    ⟨rfl, rfl, rfl, rfl, rfl, by lk [u0, t5, t4, t3, t2h, t2, t1]; exact ls, by lk [u0, t5, t4, t3, t2h, t2, t1]; exact lr,
      by lk [u0, t5, t4]; exact lM3, by lk [u0, t5, t4, t3, t2h, t2, t1], fun _ _ _ _ => rfl⟩
  have hI0 : I1 u0 rows slots g.n g.S g.R W x ans u0 :=
    ⟨hB0, g.n, homeV (khD enc) g.b x, hxn, by lk [u0, t5, t4], by lk [u0], ⟨0, by lk [u0, t5]⟩,
      Or.inl ⟨hpos, Nat.le_refl _, rfl⟩⟩
  rcases p2Loop_spec u0 enc rows slots g.n g.b g.S g.R W W1 g.KH x ans hn (by omega) hT0.vmem hW hkw (by have := hT.le; omega) h2
      (by lk [u0, t5, t4, t3, t2h, t2]) (by lk [u0, t5, t4, t3, t2h, t2, t1]; exact lka) hinv.named hinj
      (by lk [u0, t5, t4, t3, t2h]; rw [hW]) u0 hI0
    with hs | ⟨hn6, hI6, hc6⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  generalize hp : evaluateHOLFiniteState u0 probeA2Loop = pst at hn6 hI6 hc6
  obtain ⟨p1, u⟩ := pst
  simp only at hn6 hI6 hc6; subst hn6
  rw [seq_normal _ hp]
  obtain ⟨hB6, f, j, hj, hC6, hJ6, hV6, br⟩ := hI6
  have hfn : f ≤ g.n := by rcases br with ⟨_, h, _⟩ | ⟨h, _⟩ <;> omega
  have hf0 : f = 0 := by
    rw [hC6] at hc6
    have h0 : BitVec.ofNat 64 f = 0 := by
      injection hc6 with h1; injection h1 with h2; injection h2
    have h := congrArg BitVec.toNat h0
    have : g.n < 2 ^ 64 := by rw [hn]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    simp at h; omega
  obtain ⟨_, hres6⟩ := br.resolve_left (fun ⟨h, _⟩ => by omega)
  have hfind := find_probe (homeV (khD enc) g.b) tb rows slots g.n mkI hrel hinv x
  have hlhb : u.locals.lookup lHb = some (.val (.word base)) := by
    rw [hB6.fr _ (by decide) (by decide) (by decide)]; lk [u0, t5, t4, t3, t2h, t2, t1]; exact lhb
  cases hto : ans with
  | some i =>
    rw [hto] at hres6
    simp only [Option.map_some, Option.getD_some] at hres6
    have hi : rows[i]? = some x := (probe_correct (homeV (khD enc) g.b) rows slots g.n hinv x).1 i hto
    have hil : i < rows.length := (List.getElem?_eq_some_iff.mp hi).1
    have hcapl := hT.le
    have hne : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (.cmp .notEqual (vv lV) (.const 0)) = some (.val (.word 1)) := by
      rw [ConsLoop.eval_cmp_of u .notEqual _ _ _ 0 (eval_vv u lV _ hres6) (eval_const u 0)]
      have : ¬ BitVec.ofNat 64 (i + 1) = 0 := fun e => by have := congrArg BitVec.toNat e; simp at this; omega
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact this
    rw [ite_word u _ _ _ _ hne]
    simp only [ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true, ↓reduceIte]
    have hw : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (hE (.op .sub [vv lV, .const 1])) = some (.val (.word (hwd (mkI i)))) := by
      rw [hmk i (by omega)]
      unfold hE
      rw [eval_add2 u _ _ _ _ (eval_vv u lHb _ hlhb) (eval_sub2 u _ _ _ _ (eval_vv u lV _ hres6) (eval_const u 1))]
      congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
    have eret : evaluateHOLFiniteState u (.return (hE (.op .sub [vv lV, .const 1]))) =
        (some (.returned (.val (.word (hwd (mkI i))))), emptyLocalsHOLFinite u) := by
      rw [evaluateHOLFiniteState_eq_evaluate_def]; simp only [hw]; simp [shapeOfHOLExact]
    rw [eret]
    have hfi : tb.find? x = some (mkI i) := by rw [hfind]; show (ans).map mkI = _; rw [hto]; rfl
    exact Or.inr ⟨hB6.mem, hB6.addrs, hB6.code, hB6.globals, hB6.top, Or.inl ⟨_, hfi, rfl⟩⟩
  | none =>
    rw [hto] at hres6
    simp only [Option.map_none, Option.getD_none] at hres6
    have hne : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (.cmp .notEqual (vv lV) (.const 0)) = some (.val (.word 0)) := by
      rw [ConsLoop.eval_cmp_of u .notEqual _ _ _ 0 (eval_vv u lV _ hres6) (eval_const u 0)]
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    rw [ite_word u _ _ _ _ hne]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rw [skip_evalV]
    have hfi : tb.find? x = none := by rw [hfind]; show (ans).map mkI = _; rw [hto]; rfl
    refine Or.inr ⟨hB6.mem, hB6.addrs, hB6.code, hB6.globals, hB6.top, Or.inr ⟨hfi, rfl, fun y hy => ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨h1, h2, h3, _⟩ := hy
    rw [hB6.fr y h3 h2 h1]
    show (setVarHOLFinite lJ _ t5).locals.lookup y = t5.locals.lookup y
    exact lookup_setVar_other _ _ h3

theorem probeA2_run (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (lK' : u.locals.lookup lK = some (.val (.word K)))
    (h2 : ∀ y, (enc y).length = 2) (hKA : KA u g) :
    PResV [] u hwd tb x (evaluateHOLFiniteState u (withGeoS gn probeA2K)) := by
  obtain ⟨b', hb0, hbb, hT, hinv, hC1, hC2⟩ := hR.live
  have hb : g.b ≤ 56 := hR.geo.2.1
  exact withGeoS_lift (fun s r => PResV [] s hwd tb x r)
    (fun _ y _ _ h => presV_dec (presV_mono (B := [y]) (fun _ h => absurd h (List.not_mem_nil)) h)) u gn G g
    (BitVec.ofNat 64 (2 ^ b' - 1)) base probeA2K hg hgn hdesc ⟨hC1, hC2⟩ (by
      unfold probeA2K
      rw [dec_word_eq _ lKa _ _ _ (eval_kaE (geoStateS u g (BitVec.ofNat 64 (2 ^ b' - 1)) base) g hKA (by omega)
        hT.cnt.1 hT.top.1 (by lk [geoStateS]))]
      apply presV_dec
      exact presV_mono (A := []) (fun _ h => absurd h List.not_mem_nil)
        (probeA2_spec _ enc hwd mkI base icap hmk hinj tb rows ders slots hu (g.live b') x K rfl
          (show b' ≤ 56 by omega) hcap hci (vt_of_eq hT rfl rfl) hinv hR.rel hK
          (by lk [geoStateS]; exact lK') (by lk [geoStateS]) (by lk [geoStateS])
          (by lk [geoStateS]) (by lk [geoStateS]) h2 hKA (lookup_setVar_same _ _ _)))

end

end ConPanqueque.V
