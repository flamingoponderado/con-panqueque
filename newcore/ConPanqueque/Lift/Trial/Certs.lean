import ConPanqueque.Lift.Trial.PrepKnot

/-!
# Trial: the loops of `iota_certs`

**`conv_loop_wp`**: a loop that compares two lists of values is the model's `convAll2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName slot4 slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FCell AtomOps InstOps LvlCmp Atoms VRec K VOK rowD Orc6 RuleEnt CEnt piKids piCod2 whnfCore2 convAll2 pinsConv2 certWalk2 certsEnd2 certsRest2 certs2 instFrame)

variable {σ : Type}

theorem slot4_shl (p : W) (k : Nat) : p + nw k <<< (2 : Nat) = slot4 p k := by
  unfold slot4
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [nw, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega

theorem slot4_slot4 (p : W) (i j : Nat) : slot4 (slot4 p i) j = slot4 p (i + j) := by
  unfold slot4; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-! ### The text of `iota_certs` in parts -/

/-- The loop over the pins of a nested rule. `x` is the index and the variables of `iota_certs`. -/
noncomputable def certsPinsT (C : Ctx) : List W → PM σ SR :=
  PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 6 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (104152956928 + x.getD 12 0 <<< (5 : Nat) + 20)) fun y =>
  PM.ev (fun s => ld32 C s.mem (103079215104 + (y + x.getD 0 0) <<< (2 : Nat))) fun v => PM.popS List.tail ((Nm.l_fr_build C (x.getD 14 0) (x.getD 3 0) (x.getD 4 0) v).call
  (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [101, 118, 97, 108]) [v, w]).call (fun w_2 => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat))) fun
  v_14 => PM.popS List.tail ((Fd C Nm.prog (nm [99, 111, 110, 118]) [v_14, w_2]).call (fun w_3 => if w_3 = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (w_2 :: w :: v
  :: x.set 0 (x.getD 0 0 + 1)))) PM.throw)) PM.throw)) PM.throw))

/-- The walk of the constructor's type. -/
noncomputable def certsWalkT (C : Ctx) : List W → PM σ SR :=
  PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 4 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 5 0 + x.getD 0 0 <<< (2 : Nat))) fun v =>
  PM.ev (fun x_1 => ld8 C x_1.mem (x.getD 1 0 <<< (5 : Nat) + 20)) fun v_14 => PM.popS (fun vs => vs.tail.tail) ((if v_14 ≠ 9 then if v_14 ≠ 10 then PM.pure (SR.retv 0)
  else PM.pure (SR.norm (v_14 :: v :: x)) else PM.pure (SR.norm (v_14 :: v :: x))).seqS fun x => (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117,
  108, 108]) [x.getD 1 0]).call (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [112, 105, 95, 100, 111, 109]) [x.getD 3 0]).call (fun w_4 => PM.ev (fun s => ld32 C s.mem
  (x.getD 1 0 <<< (5 : Nat) + 12)) fun v => PM.popS List.tail ((Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 116, 121, 95, 111]) [v, w, w_4]).call (fun w_5 => if w_5 = 0
  then PM.pure (SR.retv 0) else PM.popS List.tail (((Fd C Nm.prog (nm [112, 105, 95, 99, 111, 100]) [x.getD 3 0, x.getD 1 0]).call (fun w_6 => PM.pure (SR.norm (w_5 :: w_4
  :: w :: x.set 3 w_6))) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 5 (x.getD 5 0 + 1))))) PM.throw)) PM.throw)) PM.throw))

/-- The indices. -/
noncomputable def certsEndT (C : Ctx) (x : List W) : PM σ SR :=
  (if x.getD 7 0 ≠ x.getD 6 0 then ((Fd C Nm.prog (nm [119, 104, 110, 102, 95, 99, 111, 114, 101]) [x.getD 0 0]).call (fun w => if w ≠ x.getD 0 0 then PM.throw (nm [69,
  114, 114]) 1 else PM.pure (SR.norm x)) PM.throw).seqS fun x => ((Nm.l_head_of C (x.getD 0 0)).call (fun w => PM.ev (fun s => ld8 C s.mem (w <<< (5 : Nat) + 20)) fun v =>
  if v ≠ 6 then PM.pure (SR.retv 0) else PM.pure (SR.norm x)) PM.throw).seqS fun x => (Nm.l_nargs_of C (x.getD 0 0)).call (fun w => if w < x.getD 8 0 then PM.pure (SR.retv
  0) else if w - x.getD 8 0 ≠ x.getD 7 0 - x.getD 6 0 then PM.pure (SR.retv 0) else PM.ev (fun s => ld32 C s.mem (x.getD 0 0 <<< (5 : Nat))) fun v => PM.popS (fun vs =>
  vs.tail.tail.tail) (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 10 0 - x1.getD 9 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + (x.getD
  11 0 + x.getD 0 0) <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (x.getD 8 0 + (x.getD 9 0 + x.getD 0 0) <<< (2 : Nat))) fun y_2 => (Fd C Nm.prog (nm [99, 111,
  110, 118]) [y, y_2]).call (fun w => if w = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) PM.throw) (0 :: v <<< (2 : Nat) :: w :: x)))
  PM.throw else PM.pure (SR.norm x)).seqS fun _x => PM.pure (SR.retv 1)

/-- After the parameters. -/
noncomputable def certsRestT (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (98784247808 + x.getD 6 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (94489280512 + y <<< (7 : Nat) + 12)) fun y => PM.ev (fun s
  => ld32 C s.mem (x.getD 7 0 <<< (5 : Nat) + 4)) fun y_1 => (Nm.l_inst_mk C y y_1).call (fun w => PM.popS List.tail ((Nm.l_fr_root C w).call (fun w_2 => PM.ev (fun s =>
  ld32 C s.mem (98784247808 + x.getD 6 0 <<< (2 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (94489280512 + v <<< (7 : Nat) + 4)) fun v => PM.popS List.tail ((Fd C
  Nm.prog (nm [101, 118, 97, 108]) [v, w_2]).call (fun w_3 => PM.popS List.tail ((PM.popS List.tail (certsWalkT C (0 :: w_3 :: w_2 :: w :: x))).seqS fun x => certsEndT C
  x)) PM.throw)) PM.throw)) PM.throw

/-- After the comparison of the levels. -/
noncomputable def certsMidT (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 7 0 <<< (5 : Nat) + 4)) fun v => PM.ev (fun s => ld32 C s.mem (91268055040 + v <<< (4 : Nat) + 4)) fun v => PM.ev (fun s => ld32 C
  s.mem (98784247808 + x.getD 6 0 <<< (2 : Nat))) fun v_12 => PM.ev (fun s => ld32 C s.mem (94489280512 + v_12 <<< (7 : Nat) + 16)) fun v_13 => if v ≠ v_13 then PM.pure
  (SR.retv 0) else PM.ev (fun s => ld32 C s.mem (104152956928 + x.getD 11 0 <<< (5 : Nat) + 12)) fun v => (if v = 1 then PM.ev (fun s => ld32 C s.mem (104152956928 + x.getD
  11 0 <<< (5 : Nat) + 24)) fun v => if v ≠ x.getD 5 0 then PM.pure (SR.retv 0) else PM.popS List.tail (certsPinsT C (0 :: x)) else if x.getD 4 0 + 1 < x.getD 5 0 then
  PM.pure (SR.retv 0) else PM.popS List.tail (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 6 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 2 0 +
  x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + x.getD 0 0 <<< (2 : Nat))) fun y_1 => (Fd C Nm.prog (nm [99, 111, 110, 118]) [y, y_1]).call
  (fun w => if w = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) PM.throw) (0 :: x))).seqS fun x => certsRestT C x

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {O : Nat × Nat → Orc6} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- Conversion of values, `conv`. -/
def CnvAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (O : Nat × Nat → Orc6) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (u v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs u → VOK fs v →
    wp (Fd C Nm.prog (nm [99, 111, 110, 118]) [I.V u, I.V v]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => (O i).conv u v) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s

/-- **Two lists compared.** -/
theorem conv_loop_wp {N n : Nat} (hCn : CnvAt L T O nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {P Q : List Nat} {p q : W} (hPl : P.length = n) (hQl : Q.length = n)
    (hn : n < 2 ^ 32) (hP : 0 < n → ArgSrc C ty.sp b s.mem I p P) (hQ : 0 < n → ArgSrc C ty.sp b s.mem I q Q) (hPv : ∀ x ∈ P, VOK fs x) (hQv : ∀ x ∈ Q, VOK fs x) {R : List W}
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} {A B : Nat → W}
    (hcd : ∀ k s, cond (nw k :: R) s = some (if nw k < nw n then 1 else 0))
    (hb : ∀ k, body (nw k :: R) = PM.ev (fun s => ld32 C s.mem (A k)) fun y => PM.ev (fun s => ld32 C s.mem (B k)) fun y1 =>
      (Fd C Nm.prog (nm [99, 111, 110, 118]) [y, y1]).call (fun w => if w = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm ((nw k + 1) :: R))) PM.throw)
    (hA : ∀ k, A k = slot4 p k) (hB : ∀ k, B k = slot4 q k) {Post : SR → St σ → Prop}
    (hno : ∀ (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) (ty' : Gh), s'.clock ≤ N → Runs (fun i => convAll2 (O i).conv P Q) fs false fs' →
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Post (.retv 0) s')
    (hyes : ∀ (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) (ty' : Gh), s'.clock ≤ N → Runs (fun i => convAll2 (O i).conv P Q) fs true fs' →
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Post (.norm (nw n :: R)) s') :
    wp (PM.while cond body (0 :: R)) Post X s := by
  obtain ⟨sp, hpool, -⟩ := h.pool
  refine wp_while (fun vs s' => ∃ k I' fs' ty', k ≤ n ∧ vs = nw k :: R ∧ s'.clock ≤ N ∧ EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      ∀ r fs'', Runs (fun i => convAll2 (O i).conv (P.drop k) (Q.drop k)) fs' r fs'' → Runs (fun i => convAll2 (O i).conv P Q) fs r fs'') ?_
    ⟨0, I, fs, ty, Nat.zero_le _, rfl, hN, EStep.refl h, fun _ _ q => q⟩
  rintro _ s1 ⟨k, I1, fs1, ty1, hk, rfl, hc1, st, run⟩
  have lt : nw k < nw n ↔ k < n := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
  refine ⟨_, hcd _ _, fun c => ?_, fun c => ?_⟩
  · have hk' : ¬ k < n := fun q => by rw [ite_eq_left (lt.mpr q)] at c; exact absurd c (by decide)
    obtain rfl : k = n := by omega
    refine hyes s1 I1 fs1 ty1 hc1 (run _ _ ?_) st
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    exact Runs.pure _ _
  have hk' : k < n := Decidable.byContradiction fun q => c (ite_eq_right fun e => q (lt.mp e))
  have hkP : k < P.length := by omega
  have hkQ : k < Q.length := by omega
  have hdP : P.drop k = P[k] :: P.drop (k + 1) := List.drop_eq_getElem_cons hkP
  have hdQ : Q.drop k = Q[k] :: Q.drop (k + 1) := List.drop_eq_getElem_cons hkQ
  have r1 := ((hP (by omega)).step (fun x hx => (hPv x hx).2) hpool st).at_.rd k (I1.V P[k]) (by rw [List.getElem?_map, List.getElem?_eq_getElem hkP]; rfl)
  have r2 := ((hQ (by omega)).step (fun x hx => (hQv x hx).2) hpool st).at_.rd k (I1.V Q[k]) (by rw [List.getElem?_map, List.getElem?_eq_getElem hkQ]; rfl)
  have v1 := hPv _ (List.getElem_mem hkP)
  have v2 := hQv _ (List.getElem_mem hkQ)
  have hc1' : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc1
  rw [hb]
  refine wp_ev (a := I1.V P[k]) (by rw [hA]; exact r1) (wp_ev (a := I1.V Q[k]) (by rw [hB]; exact r2) ?_)
  refine wp_callC (N := N) hc1' (fun hlt => hCn ty1 b s1.dec.dec I1 fs1 _ _ hlt st.pre.dec.dec ⟨v1.1, st.le.vlt v1.2⟩ ⟨v2.1, st.le.vlt v2.2⟩) ?_
  rintro x s2 hc2 ⟨r, fs2, I2, ty2, ⟨a1, a2⟩, a3⟩
  have a3 : EStep L T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := a3
  have run2 : ∀ r' fs'', Runs (fun i => (match r with
      | true => convAll2 (O i).conv (P.drop (k + 1)) (Q.drop (k + 1))
      | false => pure false : K Bool)) fs2 r' fs'' → Runs (fun i => convAll2 (O i).conv P Q) fs r' fs'' := fun r' fs'' z => run r' fs'' (by
    rw [hdP, hdQ]
    exact a1.bind (g := fun i r => match r with
      | true => convAll2 (O i).conv (P.drop (k + 1)) (Q.drop (k + 1))
      | false => pure false) z)
  refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_
  · obtain rfl := a2.mp q
    exact hno s2 I2 fs2 ty2 hc2 (run2 _ _ (Runs.pure _ _)) (st.trans a3)
  · obtain rfl : r = true := by
      cases r with
      | true => rfl
      | false => exact absurd (a2.mpr rfl) q
    exact ⟨k + 1, I2, fs2, ty2, hk', by rw [show nw (k + 1) = nw k + 1 from BitVec.ofNat_add _ _], hc2, st.trans a3, fun r' fs'' z => run2 r' fs'' z⟩
set_option maxHeartbeats 1000000 in
/-- **The pins of a nested rule** are compared as `pinsConv2` does it. -/
theorem pins_loop_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N n rp i : Nat} (hCn : CnvAt L T O nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {re : RuleEnt} {as ms : List Nat} {mp ap r : W} (hf1 : re.fire = 1)
    (hre : ∀ (ty' : Gh) (b' : W) (s' : St σ) (I' : IdMap) (fs' : NM.L2.State), EPre L T nn ty' b' s' I' fs' → fs'.ct = fs.ct → RuleRow C s'.mem I' nn r re)
    (hpl : re.pins.length = n) (hml : ms.length = n) (hn : n < 2 ^ 32) (hal : as.length = rp) (hi : i < fs.atoms.nin) (hi32 : i < 2 ^ 32) (hsp : ty.sp ≤ 2 ^ 29)
    (hA : ArgSrc C ty.sp b s.mem I ap as) (hM : 0 < n → ArgSrc C ty.sp b s.mem I mp ms) (hav : ∀ x ∈ as, VOK fs x) (hmv : ∀ x ∈ ms, VOK fs x) {x0 x5 x6 x7 x8 x9 x10 x12 x14 : W}
    {Post : SR → St σ → Prop}
    (hno : ∀ (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) (ty' : Gh), s'.clock ≤ N → Runs (fun j => pinsConv2 ops j.1 (O j).conv i as re.pins ms) fs false fs' →
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Post (.retv 0) s')
    (hyes : ∀ (s' : St σ) (I' : IdMap) (fs' : NM.L2.State) (ty' : Gh), s'.clock ≤ N → Runs (fun j => pinsConv2 ops j.1 (O j).conv i as re.pins ms) fs true fs' →
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Post (.norm [nw n, x0, mp, ap, nw rp, x5, nw n, x6, x7, x8, x9, x10, r, x12, nw i, x14]) s') :
    wp (certsPinsT C [0, x0, mp, ap, nw rp, x5, nw n, x6, x7, x8, x9, x10, r, x12, nw i, x14]) Post X s := by
  obtain ⟨sp, hpool, -⟩ := h.pool
  unfold certsPinsT
  refine wp_while (fun vs s' => ∃ k I' fs' ty', k ≤ n ∧ vs = [nw k, x0, mp, ap, nw rp, x5, nw n, x6, x7, x8, x9, x10, r, x12, nw i, x14] ∧ s'.clock ≤ N ∧
      EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
      ∀ q fs'', Runs (fun j => pinsConv2 ops j.1 (O j).conv i as (re.pins.drop k) (ms.drop k)) fs' q fs'' → Runs (fun j => pinsConv2 ops j.1 (O j).conv i as re.pins ms) fs q fs'') ?_
    ⟨0, I, fs, ty, Nat.zero_le _, rfl, hN, EStep.refl h, fun _ _ q => q⟩
  rintro _ s1 ⟨k, I1, fs1, ty1, hk, rfl, hc1, st, run⟩
  have lt : nw k < nw n ↔ k < n := by rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)]
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · have c : (if nw k < nw n then (1 : W) else 0) = 0 := c
    have hk' : ¬ k < n := fun q => by rw [ite_eq_left (lt.mpr q)] at c; exact absurd c (by decide)
    obtain rfl : k = n := by omega
    refine hyes s1 I1 fs1 ty1 hc1 (run _ _ ?_) st
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    exact Runs.pure _ _
  have c : ¬ (if nw k < nw n then (1 : W) else 0) = 0 := c
  have hk' : k < n := Decidable.byContradiction fun q => c (ite_eq_right fun e => q (lt.mp e))
  have hkP : k < re.pins.length := by omega
  have hkQ : k < ms.length := by omega
  have hdP : re.pins.drop k = re.pins[k] :: re.pins.drop (k + 1) := List.drop_eq_getElem_cons hkP
  have hdQ : ms.drop k = ms[k] :: ms.drop (k + 1) := List.drop_eq_getElem_cons hkQ
  have hc1' : s1.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) hc1
  have hp1 := st.pre.dec
  obtain ⟨off, o1, -, o3, o4⟩ := (hre _ _ _ _ _ hp1 st.le.ct).pins hf1
  obtain ⟨o5, o6⟩ := o4 k _ (List.getElem?_eq_getElem hkP)
  generalize re.pins[k] = pn at hdP o5 o6
  have hA1 := hA.step (fun x hx => (hav x hx).2) hpool st
  have eA := hA1.loc
  have eg := st.gh.1
  have hrp : (BitVec.ofNat 64 as.length : W) = nw rp := by rw [hal]; rfl
  refine wp_ev (a := nw off) (by exact o1) (wp_ev (a := I1.N pn) (by rw [show nw (off + k) = nw off + nw k from BitVec.ofNat_add _ _] at o5; exact o5) (wp_popS ?_))
  have hfb := fr_build_eng (X := X) (T := T) hV hp1.dec (i := i) (n := pn) (vp := ap) (P := as) (Nat.lt_of_lt_of_le hi st.le.atoms.nin) hi32 o6
    (fun x hx => ⟨(hav x hx).1, st.le.vlt (hav x hx).2⟩) hA1.at_ (by
      have := hp1.top.hi; have e : SSE = 148176367616 := rfl
      rcases eA with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact .inl ⟨q1, by omega⟩
      · exact .inr ⟨q1, by omega⟩)
  rw [hrp] at hfb
  refine wp_callC (N := N) hc1' (fun _ => hfb) ?_
  rintro _ s2 hc2 ⟨f, fs2, I2, ty2, ⟨⟨a1, fr, a2⟩, rfl⟩, a3⟩
  have a3 : EStep L T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := a3
  refine wp_popS ?_
  rw [← a3.ext.N, Fd_eval hctx]
  refine wp_callC (N := N) hc2 (fun _ => eval_eng hops hV hE a3.pre.dec o6 a2) ?_
  rintro _ s3 hc3 ⟨pv, fs3, I3, ty3, ⟨⟨⟨K0, b1⟩, b2⟩, rfl⟩, b3⟩
  have b3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := b3
  have st3 := (st.trans a3).trans b3
  have r2 := ((hM (by omega)).step (fun x hx => (hmv x hx).2) hpool st3).at_.rd k (I3.V ms[k]) (by rw [List.getElem?_map, List.getElem?_eq_getElem hkQ]; rfl)
  have v2 := hmv _ (List.getElem_mem hkQ)
  generalize ms[k] = m at hdQ r2 v2
  refine wp_ev (a := I3.V m) (by rw [← slot4_shl] at r2; exact r2) (wp_popS ?_)
  refine wp_callC (N := N) hc3 (fun hlt => hCn ty3 b s3.dec I3 fs3 _ _ hlt b3.pre.dec ⟨v2.1, st3.le.vlt v2.2⟩ b2) ?_
  rintro x s4 hc4 ⟨q, fs4, I4, ty4, ⟨d1, d2⟩, d3⟩
  have d3 : EStep L T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := d3
  have run2 : ∀ r' fs'', Runs (fun j => (match q with
      | true => pinsConv2 ops j.1 (O j).conv i as (re.pins.drop (k + 1)) (ms.drop (k + 1))
      | false => pure false : K Bool)) fs4 r' fs'' → Runs (fun j => pinsConv2 ops j.1 (O j).conv i as re.pins ms) fs r' fs'' := fun r' fs'' z => run r' fs'' (by
    rw [hdP, hdQ]
    exact (runs_lift (m := fun _ => NM.L2.frBuild pn i as) (K0 := 0) fun _ _ => a1).bind
      (g := fun j fr => K.lift (NM.L2.eval ops false j.1 pn fr) >>= fun pv => (O j).conv m pv >>= fun r => match r with
        | true => pinsConv2 ops j.1 (O j).conv i as (re.pins.drop (k + 1)) (ms.drop (k + 1))
        | false => pure false)
      ((runs_lift (m := fun k => NM.L2.eval ops false k pn f) b1).bind
        (g := fun j pv => (O j).conv m pv >>= fun r => match r with
          | true => pinsConv2 ops j.1 (O j).conv i as (re.pins.drop (k + 1)) (ms.drop (k + 1))
          | false => pure false)
        (d1.bind (g := fun j r => match r with
          | true => pinsConv2 ops j.1 (O j).conv i as (re.pins.drop (k + 1)) (ms.drop (k + 1))
          | false => pure false) z)))
  refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_
  · obtain rfl := d2.mp q
    exact hno s4 I4 fs4 ty4 hc4 (run2 _ _ (Runs.pure _ _)) (st3.trans d3)
  · obtain rfl : _ = true := by
      cases z : ‹Bool› with
      | true => exact z
      | false => exact absurd (d2.mpr z) q
    exact ⟨k + 1, I4, fs4, ty4, hk', by rw [show nw (k + 1) = nw k + 1 from BitVec.ofNat_add _ _]; rfl, hc4, st3.trans d3, fun r' fs'' z => run2 r' fs'' z⟩

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.conv_loop_wp
#print axioms ConPanqueque.Lift.Stores.pins_loop_wp
