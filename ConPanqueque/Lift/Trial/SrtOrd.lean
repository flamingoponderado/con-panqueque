import ConLeche.Verify.Frontend.ApplyLine
import ConLeche.Verify.Frontend.Lines
import ConPanqueque.Lift.Trial.RkScan

/-!
# Trial: an order that is the input's

A process that was told to stop reading works on the beginning of the input.  Its order of the records is the beginning of the order of the whole input if both are as `SrtO` says (a record of the input in each built-in slot, behind them the others as in the input) and have the same
records in the built-in slots: **`SrtO.pre`**.  **`srt_wp`**: what `rk_srt` finds out.  **`decls_pre`**: a parse that goes on only adds declarations at the end.
-/

namespace ConPanqueque.Lift.EvalJ
open ConLeche ConLeche.Frontend ConLeche.Json

theorem bnd_ok {α β : Type} {m : M α} {f : α → M β} {b : β} (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Other records leave the declarations. -/
theorem decls_rec {st st1 : StateD} {r : LineRec} (ha : applyRecord st r = .ok (.inl st1)) (hd : ∀ d, r ≠ .decl d) : st1.decls = st.decls := by
  cases r with
  | header => cases ha; rfl
  | decl d => exact absurd rfl (hd d)
  | name i r =>
    obtain ⟨st2, h1, h2⟩ := bnd_ok ha
    cases h2
    obtain ⟨n, a1, h2⟩ := bnd_ok h1
    obtain ⟨u, a2, h3⟩ := bnd_ok h2
    cases h3; rfl
  | level i r =>
    obtain ⟨st2, h1, h2⟩ := bnd_ok ha
    cases h2
    obtain ⟨u, a2, h2⟩ := bnd_ok h1
    obtain ⟨n, a1, h3⟩ := bnd_ok h2
    cases h3; rfl
  | expr i r =>
    obtain ⟨st2, h1, h2⟩ := bnd_ok ha
    cases h2
    obtain ⟨u, a2, h2⟩ := bnd_ok h1
    obtain ⟨n, a1, h3⟩ := bnd_ok h2
    cases h3; rfl

end ConPanqueque.Lift.EvalJ

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend

/-! ## Orders -/

/-- The records behind the built-in slots: all of the input but those in these slots. -/
def restO (rd : Nat → Nat) (nb n : Nat) : List Nat := (List.range' nb (n - nb)).filter fun j => decide (∀ b, b < nb → rd b ≠ j)

/-- **The order is the input's**: a record of the input in each of the `nb` slots, behind them the others in the order of the input, and that is all. -/
structure SrtO (rd : Nat → Nat) (nb n M : Nat) : Prop where
  bd : ∀ b, b < nb → nb ≤ rd b ∧ rd b < n
  cnt : M = nb + (restO rd nb n).length
  rst : ∀ i (h : i < (restO rd nb n).length), rd (nb + i) = (restO rd nb n)[i]

variable {rd rd' : Nat → Nat} {nb n n' M M' : Nat}

theorem restO_app (h1 : nb ≤ n) (h2 : n ≤ n') (h : ∀ b, b < nb → rd b = rd' b) : ∃ l, restO rd' nb n' = restO rd nb n ++ l := by
  refine ⟨(List.range' n (n' - n)).filter fun j => decide (∀ b, b < nb → rd' b ≠ j), ?_⟩
  unfold restO
  have e : List.range' nb (n' - nb) = List.range' nb (n - nb) ++ List.range' n (n' - n) := by
    have := List.range'_append_1 (s := nb) (m := n - nb) (n := n' - n)
    rw [show nb + (n - nb) = n by omega, show n - nb + (n' - n) = n' - nb by omega] at this
    exact this.symm
  rw [e, List.filter_append]
  refine congrArg (· ++ _) (List.filter_congr fun j _ => ?_)
  exact decide_eq_decide.2 ⟨fun q b hb => (h b hb) ▸ q b hb, fun q b hb => (h b hb).symm ▸ q b hb⟩

theorem SrtO.congr (h : SrtO rd nb n M) (e : ∀ i, i < M → rd i = rd' i) : SrtO rd' nb n M := by
  have c := h.cnt
  have er : restO rd' nb n = restO rd nb n := List.filter_congr fun j _ => decide_eq_decide.2 ⟨fun q b hb => (e b (by omega)).symm ▸ q b hb, fun q b hb => (e b (by omega)) ▸ q b hb⟩
  exact ⟨fun b hb => by rw [← e b (by omega)]; exact h.bd b hb, by rw [er]; exact c, fun i hi => by simp only [er]; rw [er] at hi; rw [← e _ (by omega)]; exact h.rst i hi⟩

theorem SrtO.lt (h : SrtO rd nb n M) {i : Nat} (hi : i < M) : nb ≤ rd i ∧ rd i < n := by
  by_cases c : i < nb
  · exact h.bd i c
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp c)
    have hj : j < (restO rd nb n).length := by have := h.cnt; omega
    rw [h.rst j hj]
    have := List.mem_range'_1.1 (List.mem_filter.1 (List.getElem_mem hj)).1
    omega

/-- Every record of the input has a position. -/
theorem SrtO.all (h : SrtO rd nb n M) {r : Nat} (h1 : nb ≤ r) (h2 : r < n) : ∃ i, i < M ∧ rd i = r := by
  have c := h.cnt
  by_cases e : ∀ b, b < nb → rd b ≠ r
  · have hm : r ∈ restO rd nb n := List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨h1, by omega⟩, decide_eq_true e⟩
    obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hm
    exact ⟨nb + j, by omega, (h.rst j hj).trans ej⟩
  · obtain ⟨b, hb⟩ := Classical.not_forall.1 e
    obtain ⟨b1, b2⟩ := Classical.not_imp.1 hb
    exact ⟨b, by omega, Classical.not_not.1 b2⟩

/-- **The order of a part of the input is the beginning of the order of the whole.** -/
theorem SrtO.pre (h : SrtO rd nb n M) (h' : SrtO rd' nb n' M') (hn : nb ≤ n) (hle : n ≤ n') (hb : ∀ b, b < nb → rd b = rd' b) : M ≤ M' ∧ ∀ i, i < M → rd i = rd' i := by
  obtain ⟨l, e⟩ := restO_app hn hle hb
  have el : (restO rd' nb n').length = (restO rd nb n).length + l.length := by rw [e, List.length_append]
  have c1 := h.cnt; have c2 := h'.cnt
  refine ⟨by omega, fun i hi => ?_⟩
  by_cases c : i < nb
  · exact hb i c
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp c)
    have hj : j < (restO rd nb n).length := by omega
    rw [h.rst j hj, h'.rst j (by omega)]
    simp only [e, List.getElem_append_left hj]

/-! ## Declarations -/

/-- One line adds at most one declaration, at the end. -/
theorem decls_line {st st1 : StateD} {r : LineRec} {n : Nat} (h : applyLine st r n = .ok (.inl st1)) : ∃ ds, st1.decls.toList = st.decls.toList ++ ds := by
  have ha : applyRecord st r = .ok (.inl st1) := by
    unfold applyLine at h
    split at h
    · exact h
    · cases h
  by_cases c : ∃ d, r = .decl d
  · obtain ⟨d, rfl⟩ := c
    obtain ⟨x, -, rfl⟩ := processLineCoreD_ok ha
    exact ⟨[x], Array.toList_push⟩
  · rw [EvalJ.decls_rec ha fun d e => c ⟨d, e⟩]; exact ⟨[], (List.append_nil _).symm⟩

theorem decls_reach {st st1 : StateD} (h : Reach st st1) : ∃ ds, st1.decls.toList = st.decls.toList ++ ds := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | step r h _ ih =>
    obtain ⟨a, ha⟩ := decls_line h
    obtain ⟨b, hb⟩ := ih
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

/-- **What has been read stays**: the declarations of a parse that goes on begin with those that there were. -/
theorem decls_pre {st st1 : StateD} {l : List UInt8} {n : Nat} (h : parseLines st l n = some st1) : st.decls.size ≤ st1.decls.size ∧ ∀ j (h1 : j < st.decls.size) (h2 : j < st1.decls.size), st1.decls[j] = st.decls[j] := by
  obtain ⟨ds, e⟩ := decls_reach (parseLines_reach _ l (Nat.le_refl _) st st1 n h)
  have el := congrArg List.length e
  rw [List.length_append, Array.length_toList, Array.length_toList] at el
  refine ⟨by omega, fun j h1 h2 => ?_⟩
  rw [← Array.getElem_toList h1, ← Array.getElem_toList h2]
  simp only [e]
  rw [List.getElem_append_left]
/-! ## The test -/

theorem rd32 {C : Ctx} (hA : DomAll C) (m : W → W) {a : W} (h4 : a.toNat % 4 = 0) (h1 : 2 ^ 31 ≤ a.toNat) (h2 : a.toNat < 335007449088) : ∃ v, ld32 C m a = some v ∧ v.toNat < 2 ^ 32 := by
  have a8 := align8_toNat a
  have hd : C.dom (align8 a) = true := hA _ (by omega) (by omega) (by omega)
  have e : ∃ v, ld32 C m a = some v := ⟨_, by rw [ld32_eq C _ h4, ite_eq_left hd]⟩
  obtain ⟨v, e⟩ := e
  exact ⟨v, e, Txt.ld32_lt h4 e⟩

/-- The record at a position of the order, as the memory has it. -/
noncomputable def rdO (C : Ctx) (m : W → W) (i : Nat) : Nat := ((ld32 C m (311921999872 + nw i <<< (2 : Nat))).getD 0).toNat

theorem roA_nat {i : Nat} (hi : i < 33554432) : (311921999872 + nw i <<< (2 : Nat) : W).toNat = 311921999872 + 4 * i := by
  rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (311921999872 : W).toNat = 311921999872 from rfl]; omega

theorem rdO_ld {C : Ctx} (hA : DomAll C) (m : W → W) {i : Nat} (hi : i < 33554432) : ld32 C m (311921999872 + nw i <<< (2 : Nat)) = some (nw (rdO C m i)) ∧ rdO C m i < 2 ^ 32 := by
  have e := roA_nat hi
  obtain ⟨v, h1, h2⟩ := rd32 hA m (a := 311921999872 + nw i <<< (2 : Nat)) (by omega) (by omega) (by omega)
  have : rdO C m i = v.toNat := by unfold rdO; rw [h1]; rfl
  rw [this]
  exact ⟨h1.trans (congrArg some (BitVec.eq_of_toNat_eq (by rw [nw64 (by omega)]))), h2⟩

theorem rdO_congr {C : Ctx} {m m' : W → W} {i : Nat} (hi : i < 33554432) (o : ∀ q : W, 311921999872 ≤ q.toNat → q.toNat < 312056217600 → m' q = m q) : rdO C m' i = rdO C m i := by
  have e := roA_nat hi
  have a := align8_toNat (311921999872 + nw i <<< (2 : Nat))
  unfold rdO; rw [ld32_congr (by omega) (o _ (by omega) (by omega))]

theorem restO_succ {j : Nat} (h : nb ≤ j) : restO rd nb (j + 1) = restO rd nb j ++ if (∀ b, b < nb → rd b ≠ j) then [j] else [] := by
  unfold restO
  have e : List.range' nb (j + 1 - nb) = List.range' nb (j - nb) ++ [j] := by
    rw [show j + 1 - nb = (j - nb) + 1 by omega, List.range'_1_concat, show nb + (j - nb) = j by omega]
  rw [e, List.filter_append]
  by_cases c : ∀ b, b < nb → rd b ≠ j
  · rw [ite_eq_left c]; exact congrArg (List.append _) (List.filter_cons_of_pos (decide_eq_true c))
  · rw [ite_eq_right c]; exact congrArg (List.append _) (List.filter_cons_of_neg (by rw [decide_eq_false c]; decide))

section
variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {Q : W → St σ → Prop}

theorem lt_ww {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (nw a < nw b) ↔ a < b := by rw [BitVec.lt_def, nw64 ha, nw64 hb]

/-- **`rk_srt`**: it answers 0, or 1 and the order is the input's. -/
theorem srt_wp (hA : DomAll C) (hb : s.mem 68719478448 = nw nb) (hn : s.mem 68719478368 = nw n) (hle : nb ≤ n) (hcap : n ≤ 33554432) {m : W} (hm : m.toNat ≤ 33554432)
    (hK : ∀ v s', s'.mem = s.mem → s'.ffi = s.ffi → (v = 0 ∨ v = 1 ∧ SrtO (rdO C s.mem) nb n m.toNat) → Q v s') : wp (Nm.l_rk_srt C m) Q X s := by
  obtain ⟨M, eM⟩ : ∃ M, M = m.toNat := ⟨_, rfl⟩
  obtain rfl : m = nw M := BitVec.eq_of_toNat_eq (by rw [nw64 (by omega)]; exact eM.symm)
  rw [← eM] at hm hK
  clear eM
  dsimp only [Nm.l_rk_srt, Nm.s_rk_srt]
  refine wp_ev ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some hb)) (wp_ev ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some hn)) ?_)
  refine wp_ite (fun _ => wp_pure (hK _ _ rfl rfl (.inl rfl))) fun hmb => ?_
  rw [lt_ww (by omega) (by omega)] at hmb
  refine wp_retS ?_
  refine wp_seqI (fun vs t => vs = [nw n, nw nb, nw M] ∧ t.mem = s.mem ∧ t.ffi = s.ffi ∧ ∀ b, b < nb → nb ≤ rdO C s.mem b ∧ rdO C s.mem b < n) ?_ ?_
  · -- the built-in slots
    refine wp_popS (wp_while (fun vs t => ∃ i, vs = [nw i, nw n, nw nb, nw M] ∧ i ≤ nb ∧ t.mem = s.mem ∧ t.ffi = s.ffi ∧ ∀ b, b < i → nb ≤ rdO C s.mem b ∧ rdO C s.mem b < n) ?_ ⟨0, rfl, Nat.zero_le _, rfl, rfl, fun b hb => absurd hb (Nat.not_lt_zero _)⟩)
    rintro _ t ⟨i, rfl, hi, m1, f1, h1⟩
    refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
    · have : ¬ i < nb := fun c => by simp [(lt_ww (by omega) (by omega)).2 c] at e
      obtain rfl : i = nb := by omega
      exact ⟨rfl, m1, f1, h1⟩
    · have hi : i < nb := by
        by_cases c : nw i < nw nb
        · exact (lt_ww (by omega) (by omega)).1 c
        · simp [c] at e
      obtain ⟨w1, w2⟩ := rdO_ld hA s.mem (i := i) (by omega)
      nrm
      refine wp_ev (a := nw (rdO C s.mem i)) (by rw [show t.dec.mem = s.mem from m1]; exact w1) (wp_ite (fun _ => wp_pure (hK _ _ m1 f1 (.inl rfl))) fun c1 => wp_ite (fun _ => wp_pure (hK _ _ m1 f1 (.inl rfl))) fun c2 => wp_pure ?_)
      rw [lt_ww (by omega) (by omega)] at c1
      rw [BitVec.le_def, nw64 (by omega), nw64 (by omega)] at c2
      refine ⟨i + 1, ?_, hi, m1, f1, fun b hb => ?_⟩
      · show [nw i + 1, nw n, nw nb, nw M] = _; rw [Txt.nw_succ]
      · by_cases e : b = i
        · subst e; omega
        · exact h1 b (by omega)
  rintro _ t1 ⟨rfl, m1, f1, bd⟩
  -- the others
  refine wp_popS (wp_seqI (fun vs t => ∃ i, vs = [nw n, nw i, nw n, nw nb, nw M] ∧ i ≤ n ∧ t.mem = s.mem ∧ t.ffi = s.ffi ∧ i = nb + (restO (rdO C s.mem) nb n).length ∧
    ∀ k (h : k < (restO (rdO C s.mem) nb n).length), rdO C s.mem (nb + k) = (restO (rdO C s.mem) nb n)[k]) ?_ ?_)
  · refine wp_while (fun vs t => ∃ j i, vs = [nw j, nw i, nw n, nw nb, nw M] ∧ nb ≤ j ∧ j ≤ n ∧ i ≤ j ∧ t.mem = s.mem ∧ t.ffi = s.ffi ∧ i = nb + (restO (rdO C s.mem) nb j).length ∧
      ∀ k (h : k < (restO (rdO C s.mem) nb j).length), rdO C s.mem (nb + k) = (restO (rdO C s.mem) nb j)[k]) ?_ ?_
    rotate_left
    · have e0 : restO (rdO C s.mem) nb nb = [] := by unfold restO; rw [Nat.sub_self]; rfl
      exact ⟨nb, nb, rfl, Nat.le_refl _, hle, Nat.le_refl _, m1, f1, by rw [e0]; rfl, fun k h => by rw [e0] at h; exact absurd h (Nat.not_lt_zero _)⟩
    rintro _ t ⟨j, i, rfl, j1, j2, j3, m2, f2, ei, hk⟩
    refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
    · have : ¬ j < n := fun c => by simp [(lt_ww (by omega) (by omega)).2 c] at e
      obtain rfl : j = n := by omega
      exact ⟨i, rfl, j3, m2, f2, ei, hk⟩
    have hj : j < n := by
      by_cases c : nw j < nw n
      · exact (lt_ww (by omega) (by omega)).1 c
      · simp [c] at e
    clear e
    refine wp_popS (wp_seqI (fun vs t => ∃ pk : W, vs = [pk, nw j, nw i, nw n, nw nb, nw M] ∧ t.mem = s.mem ∧ t.ffi = s.ffi ∧ (pk = 0 ∧ (∀ b, b < nb → rdO C s.mem b ≠ j) ∨ pk ≠ 0 ∧ ¬ ∀ b, b < nb → rdO C s.mem b ≠ j)) ?_ ?_)
    · refine wp_popS (wp_while (fun vs t => ∃ b, vs = [nw b, 0, nw j, nw i, nw n, nw nb, nw M] ∧ b ≤ nb ∧ t.mem = s.mem ∧ t.ffi = s.ffi ∧ ∀ b', b' < b → rdO C s.mem b' ≠ j) ?_ ⟨0, rfl, Nat.zero_le _, m2, f2, fun b hb => absurd hb (Nat.not_lt_zero _)⟩)
      rintro _ u ⟨b, rfl, hb', m3, f3, h3⟩
      refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
      · have : ¬ b < nb := fun c => by simp [(lt_ww (by omega) (by omega)).2 c] at e
        obtain rfl : b = nb := by omega
        exact ⟨_, rfl, m3, f3, .inl ⟨rfl, h3⟩⟩
      · have hb1 : b < nb := by
          by_cases c : nw b < nw nb
          · exact (lt_ww (by omega) (by omega)).1 c
          · simp [c] at e
        obtain ⟨w1, w2⟩ := rdO_ld hA s.mem (i := b) (by omega)
        nrm
        refine wp_ev (a := nw (rdO C s.mem b)) (by rw [show u.dec.mem = s.mem from m3]; exact w1) (wp_seqS (wp_ite (fun c => wp_pure ?_) fun c => wp_pure (wp_pure ?_)))
        · have c : rdO C s.mem b = j := nw_inj (by omega) (by omega) c
          exact ⟨1, rfl, m3, f3, .inr ⟨by decide, fun x => x b hb1 c⟩⟩
        · refine ⟨b + 1, ?_, hb1, m3, f3, fun b' hb2 => ?_⟩
          · show [nw b + 1, 0, nw j, nw i, nw n, nw nb, nw M] = _; rw [Txt.nw_succ]
          · by_cases e : b' = b
            · subst e; exact fun x => c (by rw [x])
            · exact h3 b' (by omega)
    rintro _ u ⟨pk, rfl, m3, f3, hpk⟩
    have rs := restO_succ (rd := rdO C s.mem) j1
    refine wp_seqI (fun vs v => ∃ i', vs = [pk, nw j, nw i', nw n, nw nb, nw M] ∧ i' ≤ j + 1 ∧ v.mem = s.mem ∧ v.ffi = s.ffi ∧ i' = nb + (restO (rdO C s.mem) nb (j + 1)).length ∧
      ∀ k (h : k < (restO (rdO C s.mem) nb (j + 1)).length), rdO C s.mem (nb + k) = (restO (rdO C s.mem) nb (j + 1))[k]) ?_ ?_
    · refine wp_ite (fun c => ?_) fun c => ?_
      · have c : pk = 0 := c
        have hp : ∀ b, b < nb → rdO C s.mem b ≠ j := hpk.elim (·.2) fun x => absurd c x.1
        rw [ite_eq_left hp] at rs
        refine wp_ite (fun _ => wp_pure (hK _ _ m3 f3 (.inl rfl))) fun _ => ?_
        obtain ⟨w1, w2⟩ := rdO_ld hA s.mem (i := i) (by omega)
        refine wp_ev (a := nw (rdO C s.mem i)) (by rw [m3]; exact w1) (wp_ite (fun _ => wp_pure (hK _ _ m3 f3 (.inl rfl))) fun c2 => wp_pure ?_)
        have c2 : rdO C s.mem i = j := nw_inj (by omega) (by omega) (Decidable.not_not.mp c2)
        refine ⟨i + 1, ?_, by omega, m3, f3, by rw [rs, List.length_append]; show i + 1 = nb + (_ + 1); omega, fun k hk' => ?_⟩
        · show [pk, nw j, nw i + 1, nw n, nw nb, nw M] = _; rw [Txt.nw_succ]
        · simp only [rs]
          rw [rs, List.length_append, List.length_singleton] at hk'
          by_cases e : k < (restO (rdO C s.mem) nb j).length
          · rw [List.getElem_append_left e]; exact hk k e
          · obtain rfl : k = (restO (rdO C s.mem) nb j).length := by omega
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            rw [← ei]; exact c2
      · have c : pk ≠ 0 := c
        have hp : ¬ ∀ b, b < nb → rdO C s.mem b ≠ j := hpk.elim (fun x => absurd x.1 c) (·.2)
        rw [ite_eq_right hp, List.append_nil] at rs
        exact wp_pure ⟨i, rfl, by omega, m3, f3, by rw [rs]; exact ei, fun k hk' => by simp only [rs]; rw [rs] at hk'; exact hk k hk'⟩
    rintro _ v ⟨i', rfl, i1, m4, f4, i2, i3⟩
    refine wp_pure ⟨j + 1, i', ?_, by omega, hj, i1, m4, f4, i2, i3⟩
    show [nw j + 1, nw i', nw n, nw nb, nw M] = _; rw [Txt.nw_succ]
  rintro _ t2 ⟨i, rfl, hi, m2, f2, ei, hk⟩
  refine wp_ite (fun _ => wp_pure (hK _ _ m2 f2 (.inl rfl))) fun c => wp_pure (hK _ _ m2 f2 (.inr ⟨rfl, bd, ?_, hk⟩))
  have c : i = M := nw_inj (by omega) (by omega) (Decidable.not_not.mp c)
  rw [← c]; exact ei
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.srt_wp
#print axioms ConPanqueque.Lift.Front.SrtO.pre
#print axioms ConPanqueque.Lift.Front.decls_pre
