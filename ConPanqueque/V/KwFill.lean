import ConPanqueque.V.ProbeW
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic

/-!
# Rebuilding the side keys

After a table grows its slots move, so its side array is rebuilt: `kwFill` walks the live slots
`0 … m` and, for each slot naming row `v − 1`, copies the row's two key words (through its key
pointer) to `W + 16j`. Everything it reads lies below `W` and everything it writes lies in
`[W, W + 16(m + 1))`, so the reads are those of the starting state. `kwFill_spec`: a stop, or every
live slot's side key is its row's key, with memory outside the side array unchanged.
-/

namespace ConPanqueque.V

def lFj := ofString "kfj"
def lFv := ofString "kfv"
def lFp := ofString "kfp"

def kfSlot : ExpHOL 64 := .op .add [vv lS, .shift .lsl (vv lFj) (.const 3)]
def kfW : ExpHOL 64 := .op .add [vv lKw, .shift .lsl (vv lFj) (.const 4)]
def kfRow : ExpHOL 64 := .op .add [vv lR, .shift .lsl (.op .sub [vv lFv, .const 1]) (.const 4)]

def kwFillBody : ProgHOL 64 :=
  .seq (.assign .local lFv (.load .one kfSlot))
   (.seq (.ite (vv lFv)
      (.seq (.assign .local lFp (.load .one kfRow))
       (.seq (.store kfW (.load .one (vv lFp)))
        (.store (.op .add [kfW, .const 8]) (.load .one (.op .add [vv lFp, .const 8])))))
      .skip)
    (.assign .local lFj (.op .add [vv lFj, .const 1])))

def kwFill : ProgHOL 64 :=
  .seq (.assign .local lFj (.const 0))
    (.while (.cmp .lower (vv lFj) (.op .add [vv lM, .const 1])) kwFillBody)

section
variable {σ : Type}

/-- Slot `j`'s row key in `t`: the slot word `w ≠ 0`, row `w − 1`'s key pointer `P`, and the two words there. -/
def SlotKey (t : PanSemStateFiniteExact 64 σ) (S R W : BitVec 64) (j : Nat) (k0 k1 : BitVec 64) : Prop :=
  ∃ w P : BitVec 64, t.memory (S + BitVec.ofNat 64 (8 * j)) = .word w ∧ w ≠ 0 ∧
    t.memory (R + BitVec.ofNat 64 (16 * (w.toNat - 1))) = .word P ∧ t.memory P = .word k0 ∧ t.memory (P + 8) = .word k1

/-- What `kwFill` needs of its start state `t`: the locals, and every word it reads addressable and below `W`. -/
structure FillPre (t : PanSemStateFiniteExact 64 σ) (S R W : BitVec 64) (m : Nat) : Prop where
  s : t.locals.lookup lS = some (.val (.word S))
  r : t.locals.lookup lR = some (.val (.word R))
  kw : t.locals.lookup lKw = some (.val (.word W))
  msk : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 m)))
  fj : ∃ w, t.locals.lookup lFj = some (.val (.word w))
  fv : ∃ w, t.locals.lookup lFv = some (.val (.word w))
  fp : ∃ w, t.locals.lookup lFp = some (.val (.word w))
  m60 : m < 2 ^ 60
  wov : W.toNat + 16 * (m + 1) ≤ 2 ^ 64
  slot : ∀ j, j ≤ m → (S + BitVec.ofNat 64 (8 * j)).toNat < W.toNat ∧ t.memaddrs (S + BitVec.ofNat 64 (8 * j)) ∧
    ∃ w : BitVec 64, t.memory (S + BitVec.ofNat 64 (8 * j)) = .word w ∧ w.toNat < 2 ^ 60
  row : ∀ j (w : BitVec 64), j ≤ m → t.memory (S + BitVec.ofNat 64 (8 * j)) = .word w → w ≠ 0 →
    ∃ P k0 k1 : BitVec 64, (R + BitVec.ofNat 64 (16 * (w.toNat - 1))).toNat < W.toNat ∧
      t.memaddrs (R + BitVec.ofNat 64 (16 * (w.toNat - 1))) ∧
      t.memory (R + BitVec.ofNat 64 (16 * (w.toNat - 1))) = .word P ∧
      P.toNat < W.toNat ∧ (P + 8).toNat < W.toNat ∧ t.memaddrs P ∧ t.memaddrs (P + 8) ∧
      t.memory P = .word k0 ∧ t.memory (P + 8) = .word k1
  wd : ∀ j, j ≤ m → t.memaddrs (W + BitVec.ofNat 64 (16 * j)) ∧ t.memaddrs (W + BitVec.ofNat 64 (16 * j) + 8)

/-- The locals `kwFill` writes. -/
def kfScr : List MlS := [lFj, lFv, lFp]

/-- The loop's invariant after `j0` slots. -/
def FillInv (t : PanSemStateFiniteExact 64 σ) (S R W : BitVec 64) (m : Nat) (u : PanSemStateFiniteExact 64 σ) : Prop :=
  u.memaddrs = t.memaddrs ∧ u.code = t.code ∧ u.globals = t.globals ∧ u.topAddr = t.topAddr ∧
  (∀ y, y ∉ kfScr → u.locals.lookup y = t.locals.lookup y) ∧
  (∃ w, u.locals.lookup lFv = some (.val (.word w))) ∧ (∃ w, u.locals.lookup lFp = some (.val (.word w))) ∧
  (∀ c : BitVec 64, (c.toNat < W.toNat ∨ W.toNat + 16 * (m + 1) ≤ c.toNat) → u.memory c = t.memory c) ∧
  ∃ j0, j0 ≤ m + 1 ∧ u.locals.lookup lFj = some (.val (.word (BitVec.ofNat 64 j0))) ∧
    ∀ j k0 k1, j < j0 → SlotKey t S R W j k0 k1 →
      u.memory (W + BitVec.ofNat 64 (16 * j)) = .word k0 ∧ u.memory (W + BitVec.ofNat 64 (16 * j) + 8) = .word k1

end

section
variable {σ : Type}

theorem tnA (X : BitVec 64) (k : Nat) (h : X.toNat + k < 2 ^ 64) : (X + BitVec.ofNat 64 k).toNat = X.toNat + k := tn X k h

theorem eval_addShl3 (s : PanSemStateFiniteExact 64 σ) (x y : MlS) (X : BitVec 64) (j : Nat) (hj : j < 2 ^ 60)
    (hx : s.locals.lookup x = some (.val (.word X))) (hy : s.locals.lookup y = some (.val (.word (BitVec.ofNat 64 j)))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a))
      (.op .add [vv x, .shift .lsl (vv y) (.const 3)]) = some (.val (.word (X + BitVec.ofNat 64 (8 * j)))) := by
  simp [vv, evalHOLExact, evalListHOLExact, hx, hy, wordOpHOL, wordOp, valueIsWord, valueWord, wordShiftHOL]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem eval_addShl4 (s : PanSemStateFiniteExact 64 σ) (x y : MlS) (X : BitVec 64) (j : Nat) (hj : j < 2 ^ 60)
    (hx : s.locals.lookup x = some (.val (.word X))) (hy : s.locals.lookup y = some (.val (.word (BitVec.ofNat 64 j)))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a))
      (.op .add [vv x, .shift .lsl (vv y) (.const 4)]) = some (.val (.word (X + BitVec.ofNat 64 (16 * j)))) := by
  simp [vv, evalHOLExact, evalListHOLExact, hx, hy, wordOpHOL, wordOp, valueIsWord, valueWord, wordShiftHOL]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem eval_inc (s : PanSemStateFiniteExact 64 σ) (x : MlS) (j : Nat) (hj : j + 1 < 2 ^ 64)
    (hx : s.locals.lookup x = some (.val (.word (BitVec.ofNat 64 j)))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (.op .add [vv x, .const 1]) =
      some (.val (.word (BitVec.ofNat 64 (j + 1)))) := by
  simp [vv, evalHOLExact, evalListHOLExact, hx, wordOpHOL, wordOp, valueIsWord, valueWord]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem eval_kfRow (s : PanSemStateFiniteExact 64 σ) (R w : BitVec 64) (hw0 : w ≠ 0) (hw : w.toNat < 2 ^ 60)
    (hr : s.locals.lookup lR = some (.val (.word R))) (hv : s.locals.lookup lFv = some (.val (.word w))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) kfRow =
      some (.val (.word (R + BitVec.ofNat 64 (16 * (w.toNat - 1))))) := by
  have hpos : 0 < w.toNat := by
    rcases Nat.eq_zero_or_pos w.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hw0
    · exact h
  simp [kfRow, vv, evalHOLExact, evalListHOLExact, hr, hv, wordOpHOL, wordOp, valueIsWord, valueWord, wordShiftHOL]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, Nat.shiftLeft_eq]
  omega

end

section
variable {σ : Type}

theorem fill_step (t : PanSemStateFiniteExact 64 σ) (S R W : BitVec 64) (m : Nat) (hP : FillPre t S R W m)
    (u : PanSemStateFiniteExact 64 σ) (hI : FillInv t S R W m u) (j0 : Nat) (hj0 : j0 ≤ m)
    (hJ : u.locals.lookup lFj = some (.val (.word (BitVec.ofNat 64 j0)))) :
    (evaluateHOLFiniteState (decClockHOLFinite u) kwFillBody).1 = none ∧
      FillInv t S R W m (evaluateHOLFiniteState (decClockHOLFinite u) kwFillBody).2 ∧
      (evaluateHOLFiniteState (decClockHOLFinite u) kwFillBody).2.locals.lookup lFj =
        some (.val (.word (BitVec.ofNat 64 (j0 + 1)))) := by
  obtain ⟨hd, hc, hg, htop, hfr, ⟨wv0, hlv⟩, ⟨wp0, hlp⟩, hmem, j1, hj1, hJ1, hdone⟩ := hI
  have ej : j1 = j0 := by
    rw [hJ] at hJ1; injection hJ1 with e; injection e with e; injection e with e
    have := congrArg BitVec.toNat e; simp at this; have := hP.m60; omega
  subst ej
  have m60 := hP.m60
  have wov := hP.wov
  let v := decClockHOLFinite u
  have vS : v.locals.lookup lS = some (.val (.word S)) := by
    show u.locals.lookup lS = _; rw [hfr _ (by decide)]; exact hP.s
  have vR : v.locals.lookup lR = some (.val (.word R)) := by
    show u.locals.lookup lR = _; rw [hfr _ (by decide)]; exact hP.r
  have vW : v.locals.lookup lKw = some (.val (.word W)) := by
    show u.locals.lookup lKw = _; rw [hfr _ (by decide)]; exact hP.kw
  have vJ : v.locals.lookup lFj = some (.val (.word (BitVec.ofNat 64 j1))) := hJ
  obtain ⟨sb, sd, ws, sm, ws60⟩ := hP.slot j1 hj0
  have hslotE : @evalHOLExact 64 σ _ v.toExact (fun a => Classical.propDecidable (v.memaddrs a)) (.load .one kfSlot) =
      some (.val (.word ws)) := by
    simp only [kfSlot]
    rw [eval_load_word v _ _ (eval_addShl3 v lS lFj S j1 (by omega) vS vJ) (by show u.memaddrs _; rw [hd]; exact sd)]
    show some (ValueHOL.val (u.memory _)) = _; rw [hmem _ (Or.inl sb), sm]
  unfold kwFillBody
  rw [seq_normal _ (ConsLoop.assign_local v lFv _ ws wv0 hslotE hlv)]
  let v1 := setVarHOLFinite lFv (.val (.word ws)) v
  have v1v : v1.locals.lookup lFv = some (.val (.word ws)) := lookup_setVar_same _ _ _
  have hWj : (W + BitVec.ofNat 64 (16 * j1)).toNat = W.toNat + 16 * j1 := tnA W _ (by omega)
  have hWj8 : (W + BitVec.ofNat 64 (16 * j1) + 8).toNat = W.toNat + 16 * j1 + 8 := by
    rw [tn8 _ (by omega), hWj]
  by_cases hw0 : ws = 0
  · subst hw0
    rw [seq_normal _ (show evaluateHOLFiniteState v1 (.ite (vv lFv) _ .skip) = (none, v1) from by
      rw [ite_word v1 _ _ _ _ (eval_vv v1 lFv _ v1v)]; simp [skip_evalV])]
    rw [ConsLoop.assign_local v1 lFj _ (BitVec.ofNat 64 (j1 + 1)) _ (eval_inc v1 lFj j1 (by omega) (by lk [v1]; exact vJ))
      (by lk [v1]; exact vJ)]
    refine ⟨rfl, ⟨hd, hc, hg, htop, fun y hy => ?_, ⟨0, by lk [v1]⟩, ⟨wp0, by lk [v1]; exact hlp⟩, hmem,
      j1 + 1, by omega, by lk, fun j k0 k1 hj hk => ?_⟩, by lk⟩
    · simp only [kfScr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [lookup_setVar_other _ _ hy.1, lookup_setVar_other _ _ hy.2.1]; exact hfr y (by simp [kfScr]; exact hy)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hdone j k0 k1 hj hk
      · exfalso; obtain ⟨w, P, a1, a2, _⟩ := hk; rw [sm] at a1; injection a1 with e; exact a2 e.symm
  -- a live slot: copy its row's key
  obtain ⟨P, k0, k1, rb, rd, rm, pb, p8b, pd, p8d, pm, p8m⟩ := hP.row j1 ws hj0 sm hw0
  have hrowE : @evalHOLExact 64 σ _ v1.toExact (fun a => Classical.propDecidable (v1.memaddrs a)) (.load .one kfRow) =
      some (.val (.word P)) := by
    rw [eval_load_word v1 _ _ (eval_kfRow v1 R ws hw0 ws60 (by lk [v1]; exact vR) v1v)
      (by show u.memaddrs _; rw [hd]; exact rd)]
    show some (ValueHOL.val (u.memory _)) = _; rw [hmem _ (Or.inl rb), rm]
  have e1 := ConsLoop.assign_local v1 lFp _ P wp0 hrowE (by lk [v1]; exact hlp)
  let v2 := setVarHOLFinite lFp (.val (.word P)) v1
  have v2p : v2.locals.lookup lFp = some (.val (.word P)) := lookup_setVar_same _ _ _
  have v2W : v2.locals.lookup lKw = some (.val (.word W)) := by lk [v2, v1]; exact vW
  have v2J : v2.locals.lookup lFj = some (.val (.word (BitVec.ofNat 64 j1))) := by lk [v2, v1]; exact vJ
  have hkfW : @evalHOLExact 64 σ _ v2.toExact (fun a => Classical.propDecidable (v2.memaddrs a)) kfW =
      some (.val (.word (W + BitVec.ofNat 64 (16 * j1)))) := eval_addShl4 v2 lKw lFj W j1 (by omega) v2W v2J
  have hk0 : @evalHOLExact 64 σ _ v2.toExact (fun a => Classical.propDecidable (v2.memaddrs a)) (.load .one (vv lFp)) =
      some (.val (.word k0)) := by
    rw [eval_load_word v2 _ _ (eval_vv v2 lFp _ v2p) (by show u.memaddrs _; rw [hd]; exact pd)]
    show some (ValueHOL.val (u.memory _)) = _; rw [hmem _ (Or.inl pb), pm]
  have e2 := store_word v2 _ _ _ _ hkfW hk0 (by show u.memaddrs _; rw [hd]; exact (hP.wd j1 hj0).1)
  let v3 : PanSemStateFiniteExact 64 σ :=
    { v2 with memory := fun c => if c = W + BitVec.ofNat 64 (16 * j1) then .word k0 else v2.memory c }
  have hne1 : ¬ (P + 8 = W + BitVec.ofNat 64 (16 * j1)) := fun e => by
    have := congrArg BitVec.toNat e; rw [hWj] at this; omega
  have hk1 : @evalHOLExact 64 σ _ v3.toExact (fun a => Classical.propDecidable (v3.memaddrs a))
      (.load .one (.op .add [vv lFp, .const 8])) = some (.val (.word k1)) := by
    rw [eval_load_word v3 _ _ (eval_add8 v3 _ _ (eval_vv v3 lFp _ v2p)) (by show u.memaddrs _; rw [hd]; exact p8d)]
    show some (ValueHOL.val (if _ = _ then _ else _)) = _
    rw [if_neg hne1]; show some (ValueHOL.val (u.memory _)) = _; rw [hmem _ (Or.inl p8b), p8m]
  have hkfW3 : @evalHOLExact 64 σ _ v3.toExact (fun a => Classical.propDecidable (v3.memaddrs a)) kfW =
      some (.val (.word (W + BitVec.ofNat 64 (16 * j1)))) := eval_addShl4 v3 lKw lFj W j1 (by omega) v2W v2J
  have e3 := store_word v3 _ _ _ _ (eval_add8 v3 _ _ hkfW3) hk1 (by show u.memaddrs _; rw [hd]; exact (hP.wd j1 hj0).2)
  let v4 : PanSemStateFiniteExact 64 σ :=
    { v3 with memory := fun c => if c = W + BitVec.ofNat 64 (16 * j1) + 8 then .word k1 else v3.memory c }
  have hA : evaluateHOLFiniteState v1 (.ite (vv lFv)
      (.seq (.assign .local lFp (.load .one kfRow))
       (.seq (.store kfW (.load .one (vv lFp)))
        (.store (.op .add [kfW, .const 8]) (.load .one (.op .add [vv lFp, .const 8]))))) .skip) = (none, v4) := by
    rw [ite_word v1 _ _ _ _ (eval_vv v1 lFv _ v1v)]
    simp only [hw0, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [seq_normal _ e1, seq_normal _ e2, e3]
  rw [seq_normal _ hA]
  rw [ConsLoop.assign_local v4 lFj _ (BitVec.ofNat 64 (j1 + 1)) _ (eval_inc v4 lFj j1 (by omega) v2J) v2J]
  have v4m : ∀ c, v4.memory c = if c = W + BitVec.ofNat 64 (16 * j1) + 8 then .word k1 else
      if c = W + BitVec.ofNat 64 (16 * j1) then .word k0 else u.memory c := fun c => rfl
  refine ⟨rfl, ⟨hd, hc, hg, htop, fun y hy => ?_, ⟨ws, by lk [v4, v3, v2]; exact v1v⟩, ⟨P, by lk [v4, v3]; exact v2p⟩,
    fun c hc' => ?_, j1 + 1, by omega, by lk, fun j q0 q1 hj hk => ?_⟩, by lk⟩
  · simp only [kfScr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    show (setVarHOLFinite lFj _ v4).locals.lookup y = _
    rw [lookup_setVar_other _ _ hy.1]
    show v2.locals.lookup y = _
    rw [lookup_setVar_other _ _ hy.2.2, lookup_setVar_other _ _ hy.2.1]
    exact hfr y (by simp [kfScr]; exact hy)
  · show v4.memory c = _
    rw [v4m, if_neg (fun e => by rw [e, hWj8] at hc'; omega), if_neg (fun e => by rw [e, hWj] at hc'; omega)]
    exact hmem c hc'
  · show v4.memory _ = _ ∧ v4.memory _ = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · have n1 : ¬ (W + BitVec.ofNat 64 (16 * j) = W + BitVec.ofNat 64 (16 * j1) + 8) := fun e => by
        have := congrArg BitVec.toNat e; rw [hWj8, tnA W _ (by omega)] at this; omega
      have n2 : ¬ (W + BitVec.ofNat 64 (16 * j) = W + BitVec.ofNat 64 (16 * j1)) := fun e => by
        have := congrArg BitVec.toNat e; rw [hWj, tnA W _ (by omega)] at this; omega
      have hj8 : (W + BitVec.ofNat 64 (16 * j) + 8).toNat = W.toNat + 16 * j + 8 := by
        rw [tn8 _ (by rw [tnA W _ (by omega)]; omega), tnA W _ (by omega)]
      have n3 : ¬ (W + BitVec.ofNat 64 (16 * j) + 8 = W + BitVec.ofNat 64 (16 * j1) + 8) := fun e => by
        have := congrArg BitVec.toNat e; rw [hWj8, hj8] at this; omega
      have n4 : ¬ (W + BitVec.ofNat 64 (16 * j) + 8 = W + BitVec.ofNat 64 (16 * j1)) := fun e => by
        have := congrArg BitVec.toNat e; rw [hWj, hj8] at this; omega
      rw [v4m, v4m, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
      exact hdone j q0 q1 hj hk
    · rw [hj] at hk ⊢
      obtain ⟨w, P', a1, _, a3, a4, a5⟩ := hk
      rw [sm] at a1; injection a1 with e; subst e
      rw [rm] at a3; injection a3 with e; subst e
      rw [pm] at a4; injection a4 with e; subst e
      rw [p8m] at a5; injection a5 with e; subst e
      have n0 : ¬ (W + BitVec.ofNat 64 (16 * j1) = W + BitVec.ofNat 64 (16 * j1) + 8) := fun e => by
        have := congrArg BitVec.toNat e; rw [hWj8, hWj] at this; omega
      rw [v4m, v4m, if_neg n0]; simp

end

section
variable {σ : Type}

theorem eval_ltM (s : PanSemStateFiniteExact 64 σ) (j m : Nat) (hj : j < 2 ^ 61) (hm : m < 2 ^ 60)
    (hJ : s.locals.lookup lFj = some (.val (.word (BitVec.ofNat 64 j))))
    (hM : s.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 m)))) :
    @evalHOLFinite 64 σ _ s (fun a => Classical.propDecidable (s.memaddrs a))
      (.cmp .lower (vv lFj) (.op .add [vv lM, .const 1])) =
      some (.val (.word (if j < m + 1 then 1 else 0))) := by
  have h1 := eval_inc s lM m (by omega) hM
  have h0 := eval_vv s lFj _ hJ
  have := ConsLoop.eval_cmp_of s .lower _ _ _ _ h0 h1
  simp only [evalHOLFinite]
  rw [this]
  have e : (BitVec.ofNat 64 j < BitVec.ofNat 64 (m + 1)) ↔ j < m + 1 := by
    rw [BitVec.lt_def]; simp; omega
  by_cases hc : j < m + 1
  · simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hc, e.mpr hc]
  · have : ¬ (BitVec.ofNat 64 j < BitVec.ofNat 64 (m + 1)) := fun h => hc (e.mp h)
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hc, this]

/-- **`kwFill`**: a stop, or every live slot's side key is its row's key, memory outside the side array unchanged. -/
theorem kwFill_spec (t : PanSemStateFiniteExact 64 σ) (S R W : BitVec 64) (m : Nat) (hP : FillPre t S R W m) :
    Stop (evaluateHOLFiniteState t kwFill).1 ∨ ((evaluateHOLFiniteState t kwFill).1 = none ∧
      FillInv t S R W m (evaluateHOLFiniteState t kwFill).2 ∧
      (evaluateHOLFiniteState t kwFill).2.locals.lookup lFj = some (.val (.word (BitVec.ofNat 64 (m + 1))))) := by
  obtain ⟨wj, hwj⟩ := hP.fj
  unfold kwFill
  rw [seq_normal _ (ConsLoop.assign_local t lFj (.const 0) 0 wj (by simp [evalHOLExact]) hwj)]
  let u0 := setVarHOLFinite lFj (.val (.word 0)) t
  have hI0 : FillInv t S R W m u0 := by
    obtain ⟨a, ha⟩ := hP.fv; obtain ⟨b, hb⟩ := hP.fp
    refine ⟨rfl, rfl, rfl, rfl, fun y hy => ?_, ⟨a, by lk [u0]; exact ha⟩, ⟨b, by lk [u0]; exact hb⟩,
      fun _ _ => rfl, 0, by omega, by lk [u0]; rfl, fun j _ _ hj _ => absurd hj (by omega)⟩
    simp only [kfScr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    exact lookup_setVar_other _ _ hy.1
  have m60 := hP.m60
  exact while_stop _ kwFillBody (FillInv t S R W m)
    (fun u => FillInv t S R W m u ∧ u.locals.lookup lFj = some (.val (.word (BitVec.ofNat 64 (m + 1)))))
    (fun u hu => by
      obtain ⟨_, _, _, _, hfr, _, _, _, j0, hj0, hJ, _⟩ := id hu
      have hM : u.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 m))) := by rw [hfr _ (by decide)]; exact hP.msk
      refine ⟨_, eval_ltM u j0 m (by omega) m60 hJ hM, fun h0 => ⟨hu, ?_⟩, fun hne _ => ?_⟩
      · have : ¬ j0 < m + 1 := fun h => by simp [h] at h0
        rw [hJ]; congr 4; omega
      · have hlt : j0 < m + 1 := by
          rcases Nat.lt_or_ge j0 (m + 1) with h | h
          · exact h
          · simp [Nat.not_lt.mpr h] at hne
        obtain ⟨a, b, -⟩ := fill_step t S R W m hP u hu j0 (by omega) hJ
        exact Or.inr ⟨a, b⟩)
    u0 hI0

end

end ConPanqueque.V
