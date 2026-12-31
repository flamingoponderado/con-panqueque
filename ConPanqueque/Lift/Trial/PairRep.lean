import ConPanqueque.Lift.Trial.PairTab

/-!
# Trial: the tables of pairs in memory

**`PrRep`**: `T_POS`, `T_NEG`, the cells of numbers and `T_PX` hold the model's `pos` and `neg`.  **`pair_hit_wp`**: `pair_hit` is `posHit2` and `negHit2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM (assoc2All)
open NM.L2 (FCell State VOK VRec Tabs setT posHit2 negHit2)

variable {σ : Type}

/-- The next number. -/
def PDN : W := 68719477832

/-- The table of a verdict. -/
def prT (neg : Bool) : NT := if neg then nNEG else nPOS

/-- The words of the pairs. -/
def PrOwn (q : W) : Prop := T64.Own nPOS.d nPOS.p 27 q ∨ T64.Own nNEG.d nNEG.p 27 q ∨ T64.Own nPX.d nPX.p 26 q ∨ (150323855360 ≤ q.toNat ∧ q.toNat < 151397597184) ∨ q = PDN

theorem PrOwn.num {q : W} (h : PrOwn q) : (68719481472 ≤ q.toNat ∧ q.toNat < 68719481600) ∨ (68719481728 ≤ q.toNat ∧ q.toNat < 68719481792) ∨ (205355220992 ≤ q.toNat ∧ q.toNat < 213945155584) ∨
    (216629510144 ≤ q.toNat ∧ q.toNat < 218776993792) ∨ (150323855360 ≤ q.toNat ∧ q.toNat < 151397597184) ∨ q.toNat = 68719477832 := by
  have e1 : nPOS.d.toNat = 68719481472 := rfl
  have e2 : nPOS.p.toNat = 205355220992 := rfl
  have e3 : nNEG.d.toNat = 68719481536 := rfl
  have e4 : nNEG.p.toNat = 209650188288 := rfl
  have e5 : nPX.d.toNat = 68719481728 := rfl
  have e6 : nPX.p.toNat = 216629510144 := rfl
  have e7 : PDN.toNat = 68719477832 := rfl
  unfold PrOwn T64.Own at h
  rcases h with h | h | h | h | rfl <;> omega

theorem layPr {C : Ctx} (hD : DomL C) (neg : Bool) : T64.Lay C (prT neg).d (prT neg).p 27 := by
  cases neg
  · exact lay16 (d := nPOS.d) (p := nPOS.p) hD.reg (by decide)
  · exact lay16 (d := nNEG.d) (p := nNEG.p) hD.reg (by decide)
theorem layPX {C : Ctx} (hD : DomL C) : T64.Lay C nPX.d nPX.p 26 := lay16 hD.reg (by decide)

/-- The model's list of a verdict. -/
def prL (neg : Bool) (t : Tabs) : List PEnt := if neg then t.neg else t.pos

/-- The word of a cell. -/
noncomputable def pdW (C : Ctx) (m : W → W) (p : W) : W := (ld32 C m (pdA (p &&& 2147483647))).getD 0

structure PrRep (C : Ctx) (m : W → W) (I : IdMap) (fs : State) : Prop where
  ok : ∀ neg, ∀ p ∈ prL neg fs.c.t, VOK fs p.1.1 ∧ VOK fs p.1.2 ∧ ∀ t, p.2 = some t → VOK fs t
  map : ∃ (h : Bool → W → W) (hx : W → W) (d : Nat), (∀ neg, T64.Map64 C m (prT neg).d (prT neg).p 27 (h neg)) ∧ T64.Map64 C m nPX.d nPX.p 26 hx ∧
    ld64 C m PDN = some (nw d) ∧ 1 ≤ d ∧ d ≤ 268435456 ∧
    (∀ neg k (u : W), u ≠ 0 → u.toNat < 2 ^ 31 → hitW neg hx (h neg k) (pdW C m (h neg k)) u (decide (u = 1)) = hitWL neg (wordsOf I (prL neg fs.c.t) k) u) ∧
    (∀ neg k, h neg k >>> (31 : Nat) ≠ 0 → 1 ≤ (h neg k &&& 2147483647).toNat ∧ (h neg k &&& 2147483647).toNat < d) ∧
    (∀ neg k neg' k', h neg k >>> (31 : Nat) ≠ 0 → h neg' k' >>> (31 : Nat) ≠ 0 → h neg k &&& 2147483647 = h neg' k' &&& 2147483647 → neg = neg' ∧ k = k') ∧
    (∀ q t : W, q.toNat < 2 ^ 32 → t.toNat < 2 ^ 32 → hx (pair q t) ≠ 0 → q.toNat < d)

/-! ### In the engine -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

theorem EPre.V28 (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : (I.V v).toNat < 2 ^ 28 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  exact hM.st.vf.ids.V_hi v hv.1 hv.2

theorem EPre.tyWs (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) : TyWs I fs := by
  have hs : ∀ {t}, VOK fs t → (I.V t + 1).toNat = (I.V t).toNat + 1 := fun ht => by
    have := h.V28 ht; rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega
  have hz : ∀ {t}, VOK fs t → (I.V t).toNat ≠ 0 := fun ht e => h.V_ne ht (BitVec.eq_of_toNat_eq e)
  refine ⟨fun B hB => ?_, fun B B' hB hB' e => ?_⟩
  · cases B with
    | none => exact ⟨show (1 : W).toNat < 2 ^ 31 by decide, show (1 : W) ≠ 0 by decide⟩
    | some t =>
      have := h.V28 (hB t rfl); have e := hs (hB t rfl)
      exact ⟨by show (I.V t + 1).toNat < _; omega, fun q => by have q := congrArg BitVec.toNat (show I.V t + 1 = 0 from q); rw [e, show (0 : W).toNat = 0 from rfl] at q; omega⟩
  · have e := congrArg BitVec.toNat e
    cases B with
    | none =>
      cases B' with
      | none => rfl
      | some t => rw [show (tyP I (some t)).toNat = _ from hs (hB' t rfl), show (tyP I none).toNat = 1 from rfl] at e; have := hz (hB' t rfl); omega
    | some t =>
      cases B' with
      | none => rw [show (tyP I (some t)).toNat = _ from hs (hB t rfl), show (tyP I none).toNat = 1 from rfl] at e; have := hz (hB t rfl); omega
      | some t' =>
        rw [show (tyP I (some t)).toNat = _ from hs (hB t rfl), show (tyP I (some t')).toNat = _ from hs (hB' t' rfl)] at e
        exact congrArg some (h.V_inj (hB t rfl) (hB' t' rfl) (BitVec.eq_of_toNat_eq (by omega)))

/-- The key names the pair. -/
theorem EPre.pk_inj (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {x y x' y' : Nat} (hx : VOK fs x) (hy : VOK fs y) (hx' : VOK fs x') (hy' : VOK fs y') (e : pkW I x y = pkW I x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  unfold pkW at e
  split at e <;> split at e
  · obtain ⟨a, b⟩ := pair_inj (h.vlt hy) (h.vlt hx) (h.vlt hy') (h.vlt hx') e; exact .inl ⟨h.V_inj hx hx' b, h.V_inj hy hy' a⟩
  · obtain ⟨a, b⟩ := pair_inj (h.vlt hy) (h.vlt hx) (h.vlt hx') (h.vlt hy') e; exact .inr ⟨h.V_inj hx hy' b, h.V_inj hy hx' a⟩
  · obtain ⟨a, b⟩ := pair_inj (h.vlt hx) (h.vlt hy) (h.vlt hy') (h.vlt hx') e; exact .inr ⟨h.V_inj hx hy' a, h.V_inj hy hx' b⟩
  · obtain ⟨a, b⟩ := pair_inj (h.vlt hx) (h.vlt hy) (h.vlt hx') (h.vlt hy') e; exact .inl ⟨h.V_inj hx hx' a, h.V_inj hy hy' b⟩

theorem EPre.pk_ne (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {x y : Nat} (hx : VOK fs x) (hy : VOK fs y) : pkW I x y ≠ 0 := by
  have a : ∀ {u v}, VOK fs u → VOK fs v → pair (I.V u) (I.V v) ≠ 0 := fun hu hv q => by
    have q := congrArg BitVec.toNat q
    rw [pair_toNat (h.vlt hu) (h.vlt hv), show (0 : W).toNat = 0 from rfl] at q
    exact h.V_ne hv (BitVec.eq_of_toNat_eq (by rw [show (0 : W).toNat = 0 from rfl]; omega))
  unfold pkW; split
  · exact a hy hx
  · exact a hx hy

/-- **The words of a pair answer as the model's list.** -/
theorem EPre.wordsOf_hit (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {neg : Bool} {x y : Nat} {A : Option Nat} (hx : VOK fs x) (hy : VOK fs y) (hA : ∀ t, A = some t → VOK fs t) :
    ∀ {l : List PEnt}, (∀ p ∈ l, VOK fs p.1.1 ∧ VOK fs p.1.2 ∧ ∀ t, p.2 = some t → VOK fs t) → hitWL neg (wordsOf I l (pkW I x y)) (tyP I A) = hitL neg (assoc2All x y l) A
  | [], _ => by unfold hitWL hitL; cases neg <;> cases A <;> simp [wordsOf, assoc2All, posHit2, negHit2]
  | ((u, v), B) :: l, hl => by
    obtain ⟨g1, g2, g3⟩ := hl _ List.mem_cons_self
    have ih := h.wordsOf_hit (neg := neg) hx hy hA fun p hp => hl p (List.mem_cons_of_mem _ hp)
    unfold wordsOf assoc2All
    by_cases q : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have e : pkW I u v = pkW I x y := by
        rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact pkW_comm
      rw [ite_eq_left e, ite_eq_left q, hitWL_cons, hitL_cons, ih, h.tyWs.oneW g3 hA]
    · rw [ite_eq_right fun e => q (h.pk_inj g1 g2 hx hy e), ite_eq_right q, ih]

/-- The type as the program passes it. -/
def tyA (I : IdMap) : Option Nat → W
  | none => 0
  | some t => I.V t

theorem tyA_one (A : Option Nat) : tyA I A + 1 = tyP I A := by cases A <;> rfl

theorem EPre.tyA_zero (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {A : Option Nat} (hA : ∀ t, A = some t → VOK fs t) : (tyA I A = 0) = (A.isNone = true) := by
  cases A with
  | none => simp [tyA]
  | some t => simp only [Option.isNone_some, Bool.false_eq_true, eq_iff_iff, iff_false]; exact h.V_ne (hA t rfl)

/-- A cell is a word of the area. -/
theorem pdA_nat {q : W} (hq : q.toNat < 268435456) : (pdA q).toNat = 150323855360 + 4 * q.toNat := by
  unfold pdA
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (150323855360 : W).toNat = 150323855360 from rfl]; omega

theorem bor_w {P Q : Prop} [Decidable P] [Decidable Q] : ((if P then (1 : W) else 0) ||| if Q then 1 else 0) = if (decide P || decide Q) = true then 1 else 0 := by
  by_cases a : P <;> by_cases b : Q <;> simp only [a, b, ite_true, ite_false, decide_true, decide_false, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_eq_true] <;> decide

set_option maxHeartbeats 1000000 in
/-- **`pair_hit`** answers as the model's list does. -/
theorem pair_hit_wp (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hR : PrRep C s.mem I fs) {neg : Bool} {x y : Nat} {A : Option Nat}
    (hx : VOK fs x) (hy : VOK fs y) (hA : ∀ t, A = some t → VOK fs t) :
    wp (Nm.l_pair_hit C (prT neg).d (if neg then 1 else 0) (pkW I x y) (tyA I A)) (fun r s' => (r = if hitL neg (assoc2All x y (prL neg fs.c.t)) A then 1 else 0) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  obtain ⟨H, hx1, d, m1, m2, m3, d1, d2, c1, c3, c4, c5⟩ := hR.map
  have hT := h.tyWs
  have hc := (c1 neg (pkW I x y) _ (hT.lt A hA).2 (hT.lt A hA).1).trans (h.wordsOf_hit hx hy hA (hR.ok neg))
  rw [← hc]
  have h0 : (tyA I A = 0) = (tyP I A = 1) := by rw [h.tyA_zero hA, hT.one hA]; simp
  obtain ⟨t31, tne⟩ := hT.lt A hA
  generalize hk : pkW I x y = k at hc ⊢
  have hkn : k ≠ 0 := hk ▸ h.pk_ne hx hy
  show wp (Nm.s_pair_hit C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pair_hit]
  refine wp_retS (wp_call ((T64.tab_get_wp (X := X) (s := s.dec) (layPr hD neg) (m1 neg) hkn).imp ?_ ?_))
  rotate_left
  · exact fun _ _ _ x => wp_throw x
  rintro p s1 ⟨rfl, e1, e2⟩
  have e1 : s1.mem = s.mem := e1
  have e2 : s1.ffi = s.ffi := e2
  rw [tyA_one]
  have hr := c3 neg k
  generalize H neg k = p at hc hr ⊢
  unfold hitW
  refine wp_ite (fun q => wp_pure ⟨by rw [ite_eq_left q]; rfl, e1, e2⟩) fun q => ?_
  rw [ite_eq_right q]
  refine wp_ite (fun q1 => ?_) fun q1 => ?_
  · rw [ite_eq_left q1]
    cases neg
    · exact wp_ite (fun _ => wp_pure ⟨bor_w, e1, e2⟩) fun e => absurd rfl e
    · refine wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => wp_pure ⟨?_, e1, e2⟩
      rw [bor_w]; simp only [h0, ite_true]
  · rw [ite_eq_right q1]
    obtain ⟨r1, r2⟩ := hr q1
    have hq28 : (p &&& 2147483647).toNat < 268435456 := by omega
    have hrd : ld32 C s1.mem (pdA (p &&& 2147483647)) = some (pdW C s.mem p) := by
      have hn := pdA_nat hq28
      have a8 := align8_toNat (pdA (p &&& 2147483647))
      rw [e1]; unfold pdW
      have hd := hD.reg.misc (align8 (pdA (p &&& 2147483647))) (by omega) (by omega) (by omega)
      rw [ld32_eq C s.mem (show (pdA (p &&& 2147483647)).toNat % 4 = 0 by omega), ite_eq_left hd]; rfl
    generalize pdW C s.mem p = c at hrd ⊢
    have fin : ∀ {r : W} {q : Bool}, (r = if q then 1 else 0) → q = (if neg then decide (tyP I A = 1) || decide (c = tyP I A) || decide (hx1 (pair (p &&& 2147483647) (tyP I A)) ≠ 0)
        else decide (c = 1) || (!decide (tyP I A = 1) && (decide (c = tyP I A) || decide (hx1 (pair (p &&& 2147483647) (tyP I A)) ≠ 0)))) →
        (r = if (if neg then decide (tyP I A = 1) || decide (c = tyP I A) || decide (hx1 (pair (p &&& 2147483647) (tyP I A)) ≠ 0)
        else decide (c = 1) || (!decide (tyP I A = 1) && (decide (c = tyP I A) || decide (hx1 (pair (p &&& 2147483647) (tyP I A)) ≠ 0)))) then 1 else 0) := fun a b => by rw [← b]; exact a
    -- the last two tests
    have rest : ∀ {Q : W → St σ → Prop}, (c = tyP I A → Q 1 s1) → (c ≠ tyP I A → ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → Q (if decide (hx1 (pair (p &&& 2147483647) (tyP I A)) ≠ 0) then 1 else 0) s') →
        wp ((fun x : List W => if x.getD 0 0 = x.getD 2 0 then PM.pure (SR.retv 1) else (Nm.l_tab_get C 68719481728 (x.getD 1 0 <<< (32 : Nat) ||| x.getD 2 0)).call (fun w => PM.pure (SR.retv (if w ≠ 0 then 1 else 0))) PM.throw)
          [c, p &&& 2147483647, tyP I A, p, (prT neg).d, if neg then 1 else 0, k, tyA I A]) (popQ (fun vs => vs.tail.tail.tail.tail) (retQ Q)) X s1 := by
      intro Q q1 q2
      refine wp_ite (fun e => wp_pure (q1 e)) fun e => ?_
      refine wp_call ((T64.tab_get_wp (X := X) (s := s1.dec) (d := nPX.d) (k := pair (p &&& 2147483647) (tyP I A)) (layPX hD) (e1 ▸ m2) fun q => ?_).imp ?_ ?_)
      · have q := congrArg BitVec.toNat q
        rw [pair_toNat (by omega) (by omega), show (0 : W).toNat = 0 from rfl] at q; omega
      rotate_left
      · exact fun _ _ _ x => wp_throw x
      · rintro w s2 ⟨rfl, f1, f2⟩
        have f1 : s2.mem = s1.mem := f1
        have f2 : s2.ffi = s1.ffi := f2
        refine wp_pure ?_
        have g := q2 e s2 (f1.trans e1) (f2.trans e2)
        by_cases a : hx1 (pair (p &&& 2147483647) (tyP I A)) = 0 <;> simp only [a, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false, ite_true, ite_false] at g ⊢ <;> exact g
    refine wp_ev (a := c) (by exact hrd) (wp_popS (wp_seqS ?_))
    cases neg
    · refine wp_ite (fun _ => ?_) fun e => absurd rfl e
      refine wp_ite (fun a => wp_pure ⟨fin (q := true) rfl (by simp [a]), e1, e2⟩) fun a => ?_
      refine wp_ite (fun a' => wp_pure ⟨fin (q := false) rfl (by rw [h0] at a'; simp only [decide_eq_false a, decide_eq_true a', ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true]), e1, e2⟩) fun a' => wp_pure ?_
      rw [h0] at a'
      exact rest (fun e => ⟨fin (q := true) rfl (by simp [a', e]), e1, e2⟩) fun e s' f1 f2 => ⟨fin rfl (by simp only [decide_eq_false a, decide_eq_false a', decide_eq_false e, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true]), f1, f2⟩
    · refine wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => ?_
      refine wp_ite (fun a' => wp_pure ⟨fin (q := true) rfl (by rw [h0] at a'; simp [a']), e1, e2⟩) fun a' => wp_pure ?_
      rw [h0] at a'
      exact rest (fun e => ⟨fin (q := true) rfl (by simp [e]), e1, e2⟩) fun e s' f1 f2 => ⟨fin rfl (by simp only [decide_eq_false a', decide_eq_false e, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true]), f1, f2⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.pair_hit_wp
