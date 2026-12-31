import ConPanqueque.V.Probe1
import ConPanqueque.V.Grow
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl ConPanqueque.VTag
open ConRon.Arena

/-!
# Interning a one-word key

`internV1` is `internV` (with `cdv` already holding the derived word) for a key of one word, in the shape
of `probeV1`: the key word held in `wb`, a straight-line hash, rows compared by their count and one word, and
a loop on the fuel `cc` alone. A hit or an empty slot sets `cc := 0` (the slot index `cj` kept); running out
of fuel stops, as `internV` does on a full table. After the loop `cv` is the hit's `i + 1`, or `0` with `cj`
the empty slot, where the generic insertion (`insBody`) appends. Most memo keys are one handle, and
`internV`'s generic probe keeps enough locals live that cake spills on every insert.
`internVGB` takes `growChk` then `internV1` for a one-word key, `internVG` otherwise (the branch before the
growth check, so the two paths share no join point: cake allocates registers better that way);
`internVGB_spec` concludes as `internVG_spec`, through `internVGP_spec` (`growChk` then any interning program).
-/

namespace ConPanqueque.V

/-- To the next slot; on exhausting the fuel, stop (a full table). -/
def nextI1 : ProgHOL 64 :=
  .seq nextP (.ite (.cmp .equal (vv lC) (.const 0)) hang .skip)

def ins1Body : ProgHOL 64 :=
  .seq (.assign .local lV (.load .one (.op .add [vv lS, .shift .lsl (vv lJ) (.const 3)])))
   (.ite (.cmp .equal (vv lV) (.const 0)) (.assign .local lC (.const 0))
     (.ite (tagChk lV lWh) nextI1
      (.seq (.assign .local lV (lowE lV))
       (.ite (.cmp .equal rowLenE (.const 1))
         (.ite (.cmp .equal (.load .one rowKeyE) (vv lWb)) (.assign .local lC (.const 0)) nextI1)
         nextI1))))

def ins1Loop : ProgHOL 64 := .while (vv lC) ins1Body

def internV1 : ProgHOL 64 :=
  .dec lWb .one (.load .one (vv lK)) (.dec lWh .one (finE (vv lWb)) (.dec lJ .one (vv lWh)
  (.dec lC .one (.op .add [vv lM, .const 1])
  (.dec lV .one (.const 0)
  (.seq (.assign .local lJ (.op .and [vv lJ, vv lM]))
  (.seq ins1Loop
   (.ite (.cmp .notEqual (vv lV) (.const 0)) (.return (hE (.op .sub [vv lV, .const 1])))
    (.dec lWa .one (.const 0) (.dec lWn .one (.const 0) (.dec lWeq .one (.const 0) (.dec lWg .one (.const 0)
     (.dec lI .one (.load .one (vv lC0)) (.seq insBody (.return (hE (vv lI))))))))))))))))

section
variable {σ : Type} {α : Type} [DecidableEq α]

/-- The loop's invariant: fuel `f` at slot `j`, still going (`f > 0`), or done with `cv` the answer and
`cj` the empty slot on a miss. -/
def J1 (t0 : PanSemStateFiniteExact 64 σ) (rows : List α) (slots : List Nat) (n : Nat) (S R W : BitVec 64)
    (a : α) (ans : PR) (u : PanSemStateFiniteExact 64 σ) : Prop :=
  B1 t0 u n S R W ∧ ∃ f j, j < n ∧ u.locals.lookup lC = some (.val (.word (BitVec.ofNat 64 f))) ∧
    u.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))) ∧ (∃ v, u.locals.lookup lV = some (.val (.word v))) ∧
    ((0 < f ∧ f ≤ n ∧ probeR rows slots n a f j = ans) ∨
     (f = 0 ∧ u.locals.lookup lV = some (.val (.word (BitVec.ofNat 64 ((ans.toOpt.map (· + 1)).getD 0)))) ∧
       (∀ jj, ans = .empty jj → jj = j) ∧ ans ≠ .full))

/-- Past a row that is not the key: to the next slot, or a stop when the fuel runs out. -/
theorem j1_next (t0 : PanSemStateFiniteExact 64 σ) (rows : List α) (slots : List Nat)
    (n b : Nat) (S R W : BitVec 64) (a : α) (ans : PR) (hn : n = 2 ^ b) (hb : b ≤ 60)
    (x : PanSemStateFiniteExact 64 σ) (hB : B1 t0 x n S R W) (f j : Nat) (hj : j < n)
    (hC : x.locals.lookup lC = some (.val (.word (BitVec.ofNat 64 (f + 1)))))
    (hJ : x.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))))
    (hV : ∃ w, x.locals.lookup lV = some (.val (.word w)))
    (hpr : probeR rows slots n a f ((j + 1) % n) = ans) (hf : f + 1 ≤ n) :
    Stop (evaluateHOLFiniteState x nextI1).1 ∨
      ((evaluateHOLFiniteState x nextI1).1 = none ∧ J1 t0 rows slots n S R W a ans (evaluateHOLFiniteState x nextI1).2) := by
  have hjn : j < 2 ^ b := by rw [← hn]; exact hj
  have hn60 : n ≤ 2 ^ 60 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  unfold nextI1 nextP
  rw [seq_normal _ (show evaluateHOLFiniteState x (.seq (.assign .local lJ (.op .and [.op .add [vv lJ, .const 1], vv lM]))
      (.assign .local lC (.op .sub [vv lC, .const 1]))) = _ from by
    rw [seq_normal _ (ConsLoop.assign_local x lJ _ (BitVec.ofNat 64 ((j + 1) % n)) _
      (by simp [vv, evalHOLExact, evalListHOLExact, hJ, hB.m, wordOpHOL, wordOp, valueIsWord, valueWord]
          rw [hn]; rw [← ConsLoop.and_mask j b hb hjn]; congr 1
          · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
          · show _ &&& (18446744073709551615#64) = _
            rw [show (18446744073709551615#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]) hJ)]
    have hC1 : (setVarHOLFinite lJ (.val (.word (BitVec.ofNat 64 ((j + 1) % n)))) x).locals.lookup lC =
        some (.val (.word (BitVec.ofNat 64 (f + 1)))) := by lk; exact hC
    exact ConsLoop.assign_local _ lC _ (BitVec.ofNat 64 f) _
      (by rw [eval_sub_c _ lC _ _ hC1]; congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega) hC1)]
  let x2 := setVarHOLFinite lC (.val (.word (BitVec.ofNat 64 f)))
    (setVarHOLFinite lJ (.val (.word (BitVec.ofNat 64 ((j + 1) % n)))) x)
  have hB2 : B1 t0 x2 n S R W := b1_set (b1_set hB _ (Or.inl rfl) _) _ (Or.inr (Or.inl rfl)) _
  have hC2 : x2.locals.lookup lC = some (.val (.word (BitVec.ofNat 64 f))) := by lk [x2]
  have hJ2 : x2.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 ((j + 1) % n)))) := by lk [x2]
  obtain ⟨w, hV⟩ := hV
  have hV2 : x2.locals.lookup lV = some (.val (.word w)) := by lk [x2]; exact hV
  have hj' : (j + 1) % n < n := Nat.mod_lt _ (by omega)
  rw [ite_word x2 _ _ _ _ (eval_eq0 x2 lC f (by omega) hC2)]
  by_cases hf0 : f = 0
  · subst hf0
    simp only [bw, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    exact Or.inl (hang_stop x2)
  · simp only [bw, hf0, ↓reduceIte, ne_eq, not_true_eq_false]
    rw [skip_evalV]
    exact Or.inr ⟨rfl, hB2, f, (j + 1) % n, hj', hC2, hJ2, ⟨w, hV2⟩, Or.inl ⟨by omega, by omega, hpr⟩⟩

theorem j1_step (t0 : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (rows : List α)
    (slots : List Nat) (n b : Nat) (S R W : BitVec 64) (a : α) (ans : PR)
    (hn : n = 2 ^ b) (hb : b ≤ 60) (hmem : VMem t0 enc (khD enc) rows slots n S R) (ha : enc a = [W])
    (hnamed : ∀ (j i : Nat), slots[j]? = some (i + 1) → i < rows.length) (hinj : ∀ x y, enc x = enc y → x = y)
    (hWh : t0.locals.lookup lWh = some (.val (.word (hashW (enc a)))))
    (u : PanSemStateFiniteExact 64 σ) (hI : J1 t0 rows slots n S R W a ans u)
    (hgo : ∀ f, u.locals.lookup lC = some (.val (.word (BitVec.ofNat 64 f))) → f ≠ 0) :
    Stop (evaluateHOLFiniteState (decClockHOLFinite u) ins1Body).1 ∨
      ((evaluateHOLFiniteState (decClockHOLFinite u) ins1Body).1 = none ∧
        J1 t0 rows slots n S R W a ans (evaluateHOLFiniteState (decClockHOLFinite u) ins1Body).2) := by
  obtain ⟨hB, f, j, hj, hlC, hlJ, hlV, br⟩ := hI
  have hf0 := hgo f hlC
  obtain ⟨_, hfn, hprobe⟩ := br.resolve_right (fun ⟨h, _⟩ => hf0 h)
  have hn60 : n ≤ 2 ^ 60 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  let v := decClockHOLFinite u
  have hBv : B1 t0 v n S R W := b1_dec hB
  unfold ins1Body
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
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
    have hans : ans = .empty j := by rw [← hprobe]; simp [probeR, hvs]
    refine Or.inr ⟨rfl, b1_set hBT _ (Or.inr (Or.inl rfl)) _, 0, j, hj, by lk; rfl, by lk; exact hvTJ,
      ⟨_, by lk; exact hvTV⟩, Or.inr ⟨rfl, by lk; rw [hvTV, hans]; rfl, fun jj e => (by rw [hans] at e; cases e; rfl),
        by rw [hans]; intro e; cases e⟩⟩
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
    have hnx : probeR rows slots n a (f' + 1) j = probeR rows slots n a f' ((j + 1) % n) := by
      have : rows[i]? ≠ some a := by simp [hi]; exact hne
      simp [probeR, hvs, this]
    exact j1_next t0 rows slots n b S R W a ans hn hb vT hBT f' j hj hvTC hvTJ ⟨_, hvTV⟩
      (by rw [← hnx]; exact hprobe) hfn
  rw [ite_eq_right htg]
  rw [seq_normal _ (ConsLoop.assign_local vT lV _ (BitVec.ofNat 64 (i + 1)) _
    (by rw [eval_lowE vT lV _ hvTV, slotW_and (khD enc) rows _ (by omega)]) hvTV)]
  let v1 := setVarHOLFinite lV (.val (.word (BitVec.ofNat 64 (i + 1)))) vT
  have hB1 : B1 t0 v1 n S R W := b1_set hBT _ (Or.inr (Or.inr rfl)) _
  have hv1V : v1.locals.lookup lV = some (.val (.word (BitVec.ofNat 64 (i + 1)))) := lookup_setVar_same _ _ _
  have hv1C : v1.locals.lookup lC = some (.val (.word (BitVec.ofNat 64 (f' + 1)))) := by lk [v1]; exact hvTC
  have hv1J : v1.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))) := by lk [v1]; exact hvTJ
  obtain ⟨P, rd1, rd2, rm1, rm2, hPw⟩ := hmem.row i hi
  have hraddr := eval_rowAddr v1 R i (by omega) hB1.r hv1V
  have hlen : @evalHOLExact 64 σ _ v1.toExact (fun c => Classical.propDecidable (v1.memaddrs c)) rowLenE =
      some (.val (.word (BitVec.ofNat 64 (enc rows[i]).length))) := by
    rw [rowLenE, eval_load_word v1 _ (R + BitVec.ofNat 64 (16 * i) + 8)
      (by simp only [evalHOLExact, evalListHOLExact]; rw [hraddr]; simp [wordOpHOL, wordOp, valueIsWord, valueWord])
      (by rw [hB1.addrs]; exact rd2)]
    rw [hB1.mem, rm2]
  have hkey : @evalHOLExact 64 σ _ v1.toExact (fun c => Classical.propDecidable (v1.memaddrs c)) rowKeyE =
      some (.val (.word P)) := by
    rw [rowKeyE, eval_load_word v1 _ _ hraddr (by rw [hB1.addrs]; exact rd1)]
    rw [hB1.mem, rm1]
  have hnext : rows[i] ≠ a → probeR rows slots n a (f' + 1) j = probeR rows slots n a f' ((j + 1) % n) := by
    intro hne; have : rows[i]? ≠ some a := by simp [hi]; exact hne
    simp [probeR, hvs, this]
  have go_next : rows[i] ≠ a →
      Stop (evaluateHOLFiniteState v1 nextI1).1 ∨ ((evaluateHOLFiniteState v1 nextI1).1 = none ∧
        J1 t0 rows slots n S R W a ans (evaluateHOLFiniteState v1 nextI1).2) := by
    intro hne
    exact j1_next t0 rows slots n b S R W a ans hn hb v1 hB1 f' j hj hv1C hv1J ⟨_, hv1V⟩
      (by rw [← hnext hne]; exact hprobe) hfn
  rw [ite_word v1 _ _ _ _ (ConsLoop.eval_cmp_of v1 .equal _ _ _ 1 hlen (by simp [evalHOLExact]))]
  by_cases hl1 : (enc rows[i]).length = 1
  · have hc : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal (BitVec.ofNat 64 (enc rows[i]).length) 1 = true := by
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hl1]
    simp only [hc, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    obtain ⟨x0, hx0⟩ : ∃ x0, enc rows[i] = [x0] := by
      generalize enc rows[i] = xs at hl1
      match xs, hl1 with
      | [x0], _ => exact ⟨x0, rfl⟩
    have e0 := hPw 0 (by rw [hx0]; simp)
    simp only [Nat.mul_zero, BitVec.add_zero] at e0
    have hw0 : @evalHOLExact 64 σ _ v1.toExact (fun c => Classical.propDecidable (v1.memaddrs c))
        (.load .one rowKeyE) = some (.val (.word x0)) := by
      rw [eval_load_word v1 _ _ hkey (by rw [hB1.addrs]; exact e0.1), hB1.mem, e0.2]
      simp [hx0]
    rw [ite_word v1 _ _ _ _ (ConsLoop.eval_cmp_of v1 .equal _ _ _ W hw0 (eval_vv v1 lWb _ hB1.w))]
    by_cases hxw : x0 = W
    · subst hxw
      have hc3 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal x0 x0 = true := by
        simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      simp only [hc3, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
      rw [ConsLoop.assign_local v1 lC (.const 0) 0 _ (by simp [evalHOLExact]) hv1C]
      have heq : rows[i] = a := hinj _ _ (by rw [hx0, ha])
      have hans : ans = .hit i := by rw [← hprobe]; simp [probeR, hvs, hi, heq]
      refine Or.inr ⟨rfl, b1_set hB1 _ (Or.inr (Or.inl rfl)) _, 0, j, hj, by lk; rfl, by lk; exact hv1J,
        ⟨_, by lk; exact hv1V⟩, Or.inr ⟨rfl, by lk; rw [hv1V, hans]; rfl, fun jj e => (by rw [hans] at e; cases e),
          by rw [hans]; intro e; cases e⟩⟩
    · have hc2 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal x0 W = false := by
        simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hxw]
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
      exact go_next (fun e => hxw (by
        have h2 : enc rows[i] = enc a := by rw [e]
        rw [hx0, ha] at h2; exact List.head_eq_of_cons_eq h2))
  · have hne1 : ¬ BitVec.ofNat 64 (enc rows[i]).length = 1 := by
      intro e
      have h2 := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hmem.short i hi; omega)] at h2
      exact hl1 h2
    have hc : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal (BitVec.ofNat 64 (enc rows[i]).length) 1 = false := by
      simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact decide_eq_false hne1
    simp only [hc, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    exact go_next (fun e => hl1 (by rw [e, ha]; rfl))

theorem j1Loop_spec (t0 : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (rows : List α)
    (slots : List Nat) (n b : Nat) (S R W : BitVec 64) (a : α) (ans : PR)
    (hn : n = 2 ^ b) (hb : b ≤ 60) (hmem : VMem t0 enc (khD enc) rows slots n S R) (ha : enc a = [W])
    (hnamed : ∀ (j i : Nat), slots[j]? = some (i + 1) → i < rows.length) (hinj : ∀ x y, enc x = enc y → x = y)
    (hWh : t0.locals.lookup lWh = some (.val (.word (hashW (enc a)))))
    (u0 : PanSemStateFiniteExact 64 σ) (hI : J1 t0 rows slots n S R W a ans u0) :
    Stop (evaluateHOLFiniteState u0 ins1Loop).1 ∨ ((evaluateHOLFiniteState u0 ins1Loop).1 = none ∧
      J1 t0 rows slots n S R W a ans (evaluateHOLFiniteState u0 ins1Loop).2 ∧
      (evaluateHOLFiniteState u0 ins1Loop).2.locals.lookup lC = some (.val (.word 0))) := by
  have := while_stop (vv lC) ins1Body (J1 t0 rows slots n S R W a ans)
    (fun u => J1 t0 rows slots n S R W a ans u ∧ u.locals.lookup lC = some (.val (.word 0)))
    (fun u hu => by
      obtain ⟨_, f, j, _, hlC, _, _, br⟩ := id hu
      have hfn : f ≤ n := by rcases br with ⟨_, h, _⟩ | ⟨h, _⟩ <;> omega
      refine ⟨BitVec.ofNat 64 f, by simp [evalHOLFinite, vv, evalHOLExact, hlC], fun h0 => ⟨hu, ?_⟩,
        fun h0 _ => j1_step t0 enc rows slots n b S R W a ans hn hb hmem ha hnamed hinj hWh u hu ?_⟩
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

theorem internV1_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (d : δ) (K : BitVec 64)
    (hn : g.n = 2 ^ g.b) (hb : g.b ≤ 56) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hT : VT t enc rows ders slots g hu) (hinv : Inv (α := α) (homeV (khD enc) g.b) rows slots g.n)
    (hrel : TblRel tb rows mkI) (hder : tb.der.toList.map dW = ders)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (lK' : t.locals.lookup lK = some (.val (.word K)))
    (ll : t.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc x).length))))
    (lm : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (g.n - 1)))))
    (ls : t.locals.lookup lS = some (.val (.word g.S))) (lr : t.locals.lookup lR = some (.val (.word g.R)))
    (lc : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))))
    (ld : t.locals.lookup lD = some (.val (.word g.D)))
    (ldv : t.locals.lookup lDv = some (.val (.word (dW d).1)))
    (ldv2 : t.locals.lookup lDv2 = some (.val (.word (dW d).2)))
    (lke : t.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lhb : t.locals.lookup lHb = some (.val (.word base))) (hx1 : (enc x).length = 1) :
    VRes t enc (khD enc) dW hwd mkI tb g x d (evaluateHOLFiniteState t internV1) := by
  have hn56 : g.n ≤ 2 ^ 56 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  have hpos : 0 < g.n := hinv.pos
  have hxn : homeV (khD enc) g.b x < g.n := hinv.home_lt x
  obtain ⟨W, hW⟩ : ∃ W, enc x = [W] := by
    generalize enc x = xs at hx1
    match xs, hx1 with
    | [w], _ => exact ⟨w, rfl⟩
  have e0 := hK 0 (by rw [hW]; simp)
  simp only [Nat.mul_zero, BitVec.add_zero] at e0
  have hWv : @evalHOLExact 64 σ _ t.toExact (fun a => Classical.propDecidable (t.memaddrs a))
      (.load .one (vv lK)) = some (.val (.word W)) := by
    rw [eval_load_word t _ _ (eval_vv t lK _ lK') e0.1, e0.2]; simp [hW]
  unfold internV1
  obtain ⟨L1, e1⟩ := dec_word' t lWb _ W _ hWv
  rw [e1]; apply vres_locals
  let t1 := setVarHOLFinite lWb (.val (.word W)) t
  obtain ⟨L2h, e2h⟩ := dec_word' t1 lWh (finE (vv lWb)) (finW W) _ (eval_fin t1 lWb W (by lk [t1]))
  rw [e2h]; apply vres_locals
  let t1h := setVarHOLFinite lWh (.val (.word (finW W))) t1
  obtain ⟨L2, e2⟩ := dec_word' t1h lJ (vv lWh) (finW W) _ (eval_vv t1h lWh _ (by lk [t1h]))
  rw [e2]; apply vres_locals
  let t2 := setVarHOLFinite lJ (.val (.word (finW W))) t1h
  have lM2 : t2.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (g.n - 1)))) := by lk [t2, t1h, t1]; exact lm
  obtain ⟨L3, e3⟩ := dec_word' t2 lC (.op .add [vv lM, .const 1]) (BitVec.ofNat 64 g.n) _
    (by rw [eval_add2 t2 _ _ _ _ (eval_vv t2 lM _ lM2) (eval_const t2 1)]
        congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
  rw [e3]; apply vres_locals
  let t3 := setVarHOLFinite lC (.val (.word (BitVec.ofNat 64 g.n))) t2
  obtain ⟨L4, e4⟩ := dec_word' t3 lV (.const 0) 0 _ (eval_const t3 0)
  rw [e4]; apply vres_locals
  let t4 := setVarHOLFinite lV (.val (.word 0)) t3
  have hhome : homeV (khD enc) g.b x = (finW W).toNat % 2 ^ g.b := by
    simp only [homeV, hW, hashW]; congr 2; simp [hashF]
  have hJv : @evalHOLExact 64 σ _ t4.toExact (fun a => Classical.propDecidable (t4.memaddrs a))
      (.op .and [vv lJ, vv lM]) = some (.val (.word (BitVec.ofNat 64 (homeV (khD enc) g.b x)))) := by
    have hj4 : t4.locals.lookup lJ = some (.val (.word (finW W))) := by lk [t4, t3, t2]
    have hm4 : t4.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (g.n - 1)))) := by lk [t4, t3]; exact lM2
    simp [vv, evalHOLExact, evalListHOLExact, hj4, hm4, wordOpHOL, wordOp, valueIsWord, valueWord]
    rw [show (g.n - 1) = 2 ^ g.b - 1 by rw [hn]]
    show _ &&& (_ &&& (18446744073709551615#64)) = _
    rw [show (18446744073709551615#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes, mask_home _ _ hb,
      hhome]
  rw [seq_normal _ (ConsLoop.assign_local t4 lJ _ _ (finW W) hJv (by lk [t4, t3, t2]))]
  let u0 := setVarHOLFinite lJ (.val (.word (BitVec.ofNat 64 (homeV (khD enc) g.b x)))) t4
  have hT0 : VT u0 enc rows ders slots g hu := vt_of_eq hT rfl rfl
  let ans := probeR rows slots g.n x g.n (homeV (khD enc) g.b x)
  have hB0 : B1 u0 u0 g.n g.S g.R W :=
    ⟨rfl, rfl, rfl, rfl, rfl, by lk [u0, t4, t3, t2, t1h, t1]; exact ls, by lk [u0, t4, t3, t2, t1h, t1]; exact lr,
      by lk [u0, t4, t3]; exact lM2, by lk [u0, t4, t3, t2, t1h, t1], fun _ _ _ _ => rfl⟩
  have hI0 : J1 u0 rows slots g.n g.S g.R W x ans u0 :=
    ⟨hB0, g.n, homeV (khD enc) g.b x, hxn, by lk [u0, t4, t3], by lk [u0], ⟨0, by lk [u0, t4]⟩,
      Or.inl ⟨hpos, Nat.le_refl _, rfl⟩⟩
  have hWh0 : u0.locals.lookup lWh = some (.val (.word (hashW (enc x)))) := by
    lk [u0, t4, t3, t2, t1h]; rw [hW, show hashW [W] = finW W by simp [hashW, hashF]]
  rcases j1Loop_spec u0 enc rows slots g.n g.b g.S g.R W x ans hn (by omega) hT0.vmem hW hinv.named hinj hWh0 u0 hI0
    with hs | ⟨hn6, hI6, hc6⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  generalize hp : evaluateHOLFiniteState u0 ins1Loop = pst at hn6 hI6 hc6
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
  obtain ⟨_, hres6, hemp, hnfull⟩ := br.resolve_left (fun ⟨h, _⟩ => by omega)
  have hprobe := probeR_toOpt rows slots g.n x g.n (homeV (khD enc) g.b x)
  have hfind := find_probe (homeV (khD enc) g.b) tb rows slots g.n mkI hrel hinv x
  have uback : ∀ y, y ≠ lJ → y ≠ lC → y ≠ lV → y ≠ lWb → y ≠ lWh → u.locals.lookup y = t.locals.lookup y := by
    intro y a1 a2 a3 a4 a5
    rw [hB6.fr y a1 a2 a3]; lk [u0, t4, t3, t2, t1h, t1]
  have hmu : u.memory = t.memory := hB6.mem
  have hdu : u.memaddrs = t.memaddrs := hB6.addrs
  have hcu : u.code = t.code := hB6.code
  have hgu : u.globals = t.globals := hB6.globals
  have htu : u.topAddr = t.topAddr := hB6.top
  have hlhb : u.locals.lookup lHb = some (.val (.word base)) := by
    rw [uback _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lhb
  cases hto : ans.toOpt with
  | some i =>
    rw [hto] at hres6
    simp only [Option.map_some, Option.getD_some] at hres6
    have hi : rows[i]? = some x := (probe_correct (homeV (khD enc) g.b) rows slots g.n hinv x).1 i (by rw [← hprobe]; exact hto)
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
    have hfi : tb.find? x = some (mkI i) := by rw [hfind, ← hprobe, hto]; rfl
    have htA : tierInt tb x d mkI = (tb, mkI i) := by simp only [tierInt, hfi]
    unfold VRes; rw [htA]
    exact Or.inr ⟨rfl, rows, ders, slots, hu, vt_of_eq hT hmu hdu, hinv, hrel, hder,
      hcu, hgu, hdu, htu,
      fun c _ => by rw [show (emptyLocalsHOLFinite u).memory = u.memory from rfl, hmu],
      fun _ => by rw [show (emptyLocalsHOLFinite u).memory = u.memory from rfl, hmu]⟩
  | none =>
    rw [hto] at hres6
    simp only [Option.map_none, Option.getD_none] at hres6
    have hne : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
        (.cmp .notEqual (vv lV) (.const 0)) = some (.val (.word 0)) := by
      rw [ConsLoop.eval_cmp_of u .notEqual _ _ _ 0 (eval_vv u lV _ hres6) (eval_const u 0)]
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    rw [ite_word u _ _ _ _ hne]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨j0, hans⟩ : ∃ j0, ans = .empty j0 := by
      cases hA : ans with
      | hit i => rw [hA] at hto; simp [PR.toOpt] at hto
      | empty j0 => exact ⟨j0, rfl⟩
      | full => exact absurd hA hnfull
    have hjj : j0 = j := hemp j0 hans
    obtain ⟨La, ea⟩ := dec_word' u lWa (.const 0) 0 _ (eval_const u 0)
    rw [ea]; apply vres_locals
    let ua := setVarHOLFinite lWa (.val (.word 0)) u
    obtain ⟨Lb, eb⟩ := dec_word' ua lWn (.const 0) 0 _ (eval_const ua 0)
    rw [eb]; apply vres_locals
    let ub := setVarHOLFinite lWn (.val (.word 0)) ua
    obtain ⟨Lc, ec⟩ := dec_word' ub lWeq (.const 0) 0 _ (eval_const ub 0)
    rw [ec]; apply vres_locals
    let uc := setVarHOLFinite lWeq (.val (.word 0)) ub
    obtain ⟨Ld, ed⟩ := dec_word' uc lWg (.const 0) 0 _ (eval_const uc 0)
    rw [ed]; apply vres_locals
    let ud := setVarHOLFinite lWg (.val (.word 0)) uc
    have dback : ∀ y, y ≠ lJ → y ≠ lC → y ≠ lV → y ≠ lWb → y ≠ lWa → y ≠ lWn → y ≠ lWeq → y ≠ lWg → y ≠ lWh →
        ud.locals.lookup y = t.locals.lookup y := by
      intro y a1 a2 a3 a4 a5 a6 a7 a8 a9; lk [ud, uc, ub, ua]; exact uback y a1 a2 a3 a4 a9
    have hcnt : ud.memaddrs g.C ∧ ud.memory g.C = .word (BitVec.ofNat 64 rows.length) := by
      show u.memaddrs g.C ∧ u.memory g.C = _
      rw [hmu, hdu]; exact hT.cnt
    have hld : @evalHOLExact 64 σ _ ud.toExact (fun a => Classical.propDecidable (ud.memaddrs a))
        (.load .one (vv lC0)) = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
      rw [eval_load_word ud _ _ (eval_vv ud lC0 _ (by
        rw [dback _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact lc)) hcnt.1, hcnt.2]
    obtain ⟨L12, e12⟩ := dec_word' ud lI _ _ _ hld
    rw [e12]; apply vres_locals
    let w0 := setVarHOLFinite lI (.val (.word (BitVec.ofNat 64 rows.length))) ud
    have wback : ∀ y, y ∉ scr → y ≠ lI → y ≠ lWh → w0.locals.lookup y = t.locals.lookup y := by
      intro y h1 h3 h4
      simp only [scr, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := h1
      lk [w0]; exact dback y n1 n2 n5 n7 n6 n8 n9 n10 h4
    have hxr : x ∉ rows := (probe_correct (homeV (khD enc) g.b) rows slots g.n hinv x).2.mp (by rw [← hprobe]; exact hto)
    have hmu1 : w0.memory = t.memory := hmu
    have hdu1 : w0.memaddrs = t.memaddrs := hdu
    have hK0 : Words w0 K (enc x) := fun k hk => by rw [hmu1, hdu1]; exact hK k hk
    rcases ins_spec w0 g enc rows ders slots hu x (dW d).1 (dW d).2 K j (vt_of_eq hT hmu1 hdu1) hj hcap hn56
        hK0 hKl (Or.inl hKout)
        (by rw [wback _ (by decide) (by decide) (by decide)]; exact lc)
        (by rw [wback _ (by decide) (by decide) (by decide)]; exact lcap)
        (by rw [wback _ (by decide) (by decide) (by decide)]; exact lr) (by rw [wback _ (by decide) (by decide) (by decide)]; exact ld)
        (by rw [wback _ (by decide) (by decide) (by decide)]; exact ls) (by lk [w0, ud, uc, ub, ua]; exact hJ6)
        (by rw [wback _ (by decide) (by decide) (by decide)]; exact lK') (by rw [wback _ (by decide) (by decide) (by decide)]; exact ll)
        (by rw [wback _ (by decide) (by decide) (by decide)]; exact ldv)
        (by rw [wback _ (by decide) (by decide) (by decide)]; exact ldv2)
        (by rw [wback _ (by decide) (by decide) (by decide)]; exact lke)
        (by lk [w0, ud, uc, ub, ua]; rw [hB6.fr _ (by decide) (by decide) (by decide)]; exact hWh0)
        (fun y hy => by
          simp only [cscr, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by lk [w0, ud, uc, ub, ua]⟩
          · exact ⟨W, by lk [w0, ud, uc, ub, ua]; rw [hB6.fr _ (by decide) (by decide) (by decide)]; lk [u0, t4, t3, t2, t1h, t1]⟩
          · exact ⟨0, by lk [w0, ud, uc, ub]⟩
          · exact ⟨0, by lk [w0, ud, uc]⟩
          · exact ⟨0, by lk [w0, ud]⟩)
      with hs | ⟨hn7, hlt, hVT, hd7, hc7, hg7, ht7, hm7, hl7, hC7, -⟩
    · exact Or.inl (seq_stop _ _ _ hs)
    generalize hiw : evaluateHOLFiniteState w0 insBody = ist at hn7 hVT hd7 hc7 hg7 ht7 hm7 hl7 hC7
    obtain ⟨i1, w⟩ := ist
    simp only at hn7 hVT hd7 hc7 hg7 ht7 hm7 hl7 hC7; subst hn7
    rw [seq_normal _ hiw]
    have wI : w.locals.lookup lI = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
      rw [hl7 _ (by simp) (by decide)]; lk [w0]
    have wHb : w.locals.lookup lHb = some (.val (.word base)) := by
      rw [hl7 _ (by simp) (by decide), wback _ (by decide) (by decide) (by decide)]; exact lhb
    have hw : @evalHOLExact 64 σ _ w.toExact (fun a => Classical.propDecidable (w.memaddrs a)) (hE (vv lI)) =
        some (.val (.word (hwd (mkI rows.length)))) := by
      rw [hmk _ (by have := hT.le; omega)]; unfold hE; rw [eval_add2 w _ _ _ _ (eval_vv w lHb _ wHb) (eval_vv w lI _ wI)]
    have eret : evaluateHOLFiniteState w (.return (hE (vv lI))) =
        (some (.returned (.val (.word (hwd (mkI rows.length))))), emptyLocalsHOLFinite w) := by
      rw [evaluateHOLFiniteState_eq_evaluate_def]; simp only [hw]; simp [shapeOfHOLExact]
    rw [eret]
    have hfi : tb.find? x = none := by rw [hfind, ← hprobe, hto]; rfl
    have hsz : tb.size = rows.length := by show tb.nodes.size = _; rw [← hrel.1, Array.length_toList]
    have htA : tierInt tb x d mkI = (tb.push x d (mkI rows.length), mkI rows.length) := by
      simp only [tierInt, hfi, hsz]
    have hpe : probeR rows slots g.n x g.n (at_ g.n (homeV (khD enc) g.b x) 0) = .empty j0 := by
      rw [show at_ g.n (homeV (khD enc) g.b x) 0 = homeV (khD enc) g.b x by simp only [at_, Nat.add_zero]; exact Nat.mod_eq_of_lt hxn]
      exact hans
    obtain ⟨d', hd', hjd⟩ := probeR_empty rows slots g.n (homeV (khD enc) g.b x) x hpos g.n 0 j0 hpe
    unfold VRes; rw [htA]
    refine Or.inr ⟨rfl, rows ++ [x], ders ++ [((dW d).1, (dW d).2)], slots.set j (rows.length + 1), hu + (enc x).length,
      vt_of_eq hVT rfl rfl, ?_, push_rel tb rows mkI hrel x d hxr, by simp [Tbl.push, ← hder], hc7.trans hcu,
      hg7.trans hgu, hd7.trans hdu1, ht7.trans htu,
      fun c hc => by rw [show (emptyLocalsHOLFinite w).memory = w.memory from rfl, hm7 c hc]; exact congrFun hmu1 c,
      fun h24 => by rw [show (emptyLocalsHOLFinite w).memory = w.memory from rfl, hC7 h24]; exact congrFun hmu1 _⟩
    rw [← hjj, hjd]; exact insert_inv (homeV (khD enc) g.b) rows slots g.n hinv x hxr d' hd'

end

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

omit [LawfulBEq α] in
/-- `growChk` then any program `P` that interns as `internV` does (`VRes`) at every live size:
`internVGE_spec`'s argument, for `P` in place of `internVE`. -/
theorem internVGP_spec (P : ProgHOL 64)
    (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (b' : Nat) (x : α) (d : δ) (K : BitVec 64)
    (hgeo : GeoOK g) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hL : LiveT t enc g rows ders slots hu b') (hroom : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)))
    (hK : Words t K (enc x))
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (lK' : t.locals.lookup lK = some (.val (.word K)))
    (ll : t.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc x).length))))
    (lm : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))))
    (ls : t.locals.lookup lS = some (.val (.word g.S))) (lr : t.locals.lookup lR = some (.val (.word g.R)))
    (lc : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))))
    (ld : t.locals.lookup lD = some (.val (.word g.D)))
    (ldv : t.locals.lookup lDv = some (.val (.word (dW d).1)))
    (ldv2 : t.locals.lookup lDv2 = some (.val (.word (dW d).2)))
    (lke : t.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lhb : t.locals.lookup lHb = some (.val (.word base)))
    (hP : ∀ (s : PanSemStateFiniteExact 64 σ) (gg : VGeo) (sl : List Nat), gg.n = 2 ^ gg.b → gg.b ≤ 56 →
      gg.cap < 2 ^ 30 → gg.cap ≤ icap →
      VT s enc rows ders sl gg hu → Inv (α := α) (homeV (khD enc) gg.b) rows sl gg.n → Words s K (enc x) →
      (∀ i, i < (enc x).length → ¬ inR gg (K + BitVec.ofNat 64 (8 * i))) →
      s.locals.lookup lK = some (.val (.word K)) →
      s.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc x).length))) →
      s.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (gg.n - 1)))) →
      s.locals.lookup lS = some (.val (.word gg.S)) → s.locals.lookup lR = some (.val (.word gg.R)) →
      s.locals.lookup lC0 = some (.val (.word gg.C)) →
      s.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 gg.cap))) →
      s.locals.lookup lD = some (.val (.word gg.D)) →
      s.locals.lookup lDv = some (.val (.word (dW d).1)) →
      s.locals.lookup lDv2 = some (.val (.word (dW d).2)) →
      s.locals.lookup lKe = some (.val (.word (gg.KH + BitVec.ofNat 64 (8 * gg.kcap)))) →
      s.locals.lookup lHb = some (.val (.word base)) →
      VRes s enc (khD enc) dW hwd mkI tb gg x d (evaluateHOLFiniteState s P)) :
    VResG t enc (khD enc) dW hwd mkI tb g x d (evaluateHOLFiniteState t (.seq growChk P)) := by
  have hgeo' := hgeo
  obtain ⟨hn, hb, h2cap, hlayC, hlayS⟩ := hgeo'
  have hL' := hL
  obtain ⟨hb0, hbb, hT, hinv, hC16d, hC16⟩ := hL'
  rcases growChk_spec t g enc rows ders slots hu b' hgeo hcap hL hroom lm ls lr lc lcap with hs | ⟨hn1, hsame | ⟨b2, hlt2, hbg, hG⟩⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  · -- no grow
    generalize hq : evaluateHOLFiniteState t growChk = q at hn1 hsame
    obtain ⟨q1, s1⟩ := q
    simp only at hn1 hsame; subst hn1
    rw [seq_normal _ hq]
    obtain ⟨m1, d1, c1, g1, ta1, l1⟩ := hsame
    rcases hP s1 (g.live b') slots rfl (show b' ≤ 56 by omega) hcap hci
        (vt_of_eq hT m1 d1) hinv (fun k hk => by rw [m1, d1]; exact hK k hk) hKout
        (by rw [l1]; exact lK') (by rw [l1]; exact ll) (by rw [l1]; exact lm) (by rw [l1]; exact ls)
        (by rw [l1]; exact lr) (by rw [l1]; exact lc) (by rw [l1]; exact lcap) (by rw [l1]; exact ld)
        (by rw [l1]; exact ldv) (by rw [l1]; exact ldv2) (by rw [l1]; exact lke) (by rw [l1]; exact lhb) with
      h | ⟨hr, rows', ders', slots', hu', hT', hi', hrel', hd', e1, e2, e3, e4, e5, e6⟩
    · exact Or.inl h
    · exact Or.inr ⟨hr, rows', ders', slots', hu', b', ⟨hb0, hbb, hT', hi', by rw [e3, d1]; exact hC16d,
        by rw [e6 hlayC, m1]; exact hC16⟩, hrel', hd', e1.trans c1, e2.trans g1, e3.trans d1, e4.trans ta1,
        fun c hc => by rw [e5 c hc, m1]⟩
  · -- grown to `b2`
    generalize hq : evaluateHOLFiniteState t growChk = q at hn1 hG
    obtain ⟨q1, s1⟩ := q
    simp only at hn1 hG; subst hn1
    rw [seq_normal _ hq]
    obtain ⟨⟨sl, hT1, hi1⟩, hm1, hM1, hl1, d1, c1, g1, ta1, hfr1, -⟩ := hG
    have l1 : ∀ y, y ≠ lM → s1.locals.lookup y = t.locals.lookup y := fun y hy => hl1 y hy List.not_mem_nil
    have hK1 : Words s1 K (enc x) := fun k hk => by
      obtain ⟨a1, a2⟩ := hK k hk
      exact ⟨by rw [d1]; exact a1, by rw [hfr1 _ (hKout k hk)]; exact a2⟩
    rcases hP s1 (g.live b2) sl rfl (show b2 ≤ 56 by omega) hcap hci hT1 hi1 hK1 hKout
        (by rw [l1 _ (by decide)]; exact lK') (by rw [l1 _ (by decide)]; exact ll) hM1
        (by rw [l1 _ (by decide)]; exact ls) (by rw [l1 _ (by decide)]; exact lr) (by rw [l1 _ (by decide)]; exact lc)
        (by rw [l1 _ (by decide)]; exact lcap) (by rw [l1 _ (by decide)]; exact ld)
        (by rw [l1 _ (by decide)]; exact ldv) (by rw [l1 _ (by decide)]; exact ldv2)
        (by rw [l1 _ (by decide)]; exact lke) (by rw [l1 _ (by decide)]; exact lhb) with
      h | ⟨hr, rows', ders', slots', hu', hT', hi', hrel', hd', e1, e2, e3, e4, e5, e6⟩
    · exact Or.inl h
    · exact Or.inr ⟨hr, rows', ders', slots', hu', b2, ⟨by omega, hbg, hT', hi', by rw [e3, d1]; exact hC16d,
        by rw [e6 hlayC]; exact hm1⟩, hrel', hd', e1.trans c1, e2.trans g1, e3.trans d1, e4.trans ta1,
        fun c hc => by rw [e5 c hc, hfr1 c hc]⟩

end

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

theorem len1_cmp (L : Nat) (hL : L < 2 ^ 61) :
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal (BitVec.ofNat 64 L) 1 = decide (L = 1) := by
  by_cases h : L = 1
  · subst h; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · have hne : ¬ BitVec.ofNat 64 L = 1 := by
      intro e
      have h2 := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      exact h h2
    simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, h, decide_false]
    exact decide_eq_false hne

/-- `internVGB`: for a one-word key, `growChk` then `internV1`; else `internVG`. -/
def internVGB : ProgHOL 64 := .ite (.cmp .equal (vv lL) (.const 1)) (.seq growChk internV1) internVG

theorem internVGB_spec
    (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (b' : Nat) (x : α) (d : δ) (K : BitVec 64)
    (hgeo : GeoOK g) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hL : LiveT t enc g rows ders slots hu b') (hroom : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)))
    (hrel : TblRel tb rows mkI) (hder : tb.der.toList.map dW = ders)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (lK' : t.locals.lookup lK = some (.val (.word K)))
    (ll : t.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc x).length))))
    (lm : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))))
    (ls : t.locals.lookup lS = some (.val (.word g.S))) (lr : t.locals.lookup lR = some (.val (.word g.R)))
    (lc : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))))
    (ld : t.locals.lookup lD = some (.val (.word g.D)))
    (ldv : t.locals.lookup lDv = some (.val (.word (dW d).1)))
    (ldv2 : t.locals.lookup lDv2 = some (.val (.word (dW d).2)))
    (lke : t.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lhb : t.locals.lookup lHb = some (.val (.word base))) :
    VResG t enc (khD enc) dW hwd mkI tb g x d (evaluateHOLFiniteState t internVGB) := by
  unfold internVGB
  rw [ite_word t _ _ _ _ (ConsLoop.eval_cmp_of t .equal _ _ _ 1 (eval_vv t lL _ ll) (by simp [evalHOLExact])),
    len1_cmp _ hKl]
  by_cases hx1 : (enc x).length = 1
  · simp only [hx1, decide_true, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    exact internVGP_spec internV1 t enc dW hwd mkI base icap tb rows ders slots hu g b' x d K hgeo hcap hci hL hroom
      hK hKout lK' ll lm ls lr lc lcap ld ldv ldv2 lke lhb
      (fun s gg sl hn' hb' hcap' hci' hT' hi' hK' hKout' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
        internV1_spec s enc dW hwd mkI base icap hmk hinj tb rows ders sl hu gg x d K hn' hb' hcap' hci' hT' hi'
          hrel hder hK' hKl hKout' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hx1)
  · simp only [hx1, decide_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    exact internVG_spec t enc dW hwd mkI base icap hmk hinj tb rows ders slots hu g b' x d K hgeo hcap hci hL hroom
      hrel hder hK hKl hKout lK' ll lm ls lr lc lcap ld ldv ldv2 lke lhb

end

end ConPanqueque.V
