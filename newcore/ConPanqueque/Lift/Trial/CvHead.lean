import ConPanqueque.Lift.Trial.CvUWp

/-!
# Trial: the heads of two sides, and the gate of the extensionality rules

**`head_ok_wp`**: `head_ok` is the model's `headOk2`.  **`ext_gate_wp`**: `ext_gate` is `extGate2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State K VOK VRec LvlCmp rowD headOk2 headQ extGate2 headArgs2)

variable {σ : Type}

section
variable {cmp : LvlCmp} {Pj : Nat × Nat → Nat → Nat → Nat → Nat → K Bool} {u v : Nat} {fs fs' : State}

theorem runs_hd_yes {r : Bool} (hne : u ≠ v) (h : headQ cmp fs u v = .yes r) : Runs (fun k => headOk2 cmp (Pj k) u v) fs r fs := by
  unfold headOk2; simp only [ite_eq_right hne]
  refine runs_rd ?_; rw [h]; exact Runs.pure _ _
theorem runs_hd_sub {r : Bool} {sn i x x' : Nat} (hne : u ≠ v) (h : headQ cmp fs u v = .sub sn i x x') (h1 : Runs (fun k => Pj k sn i x x') fs r fs') : Runs (fun k => headOk2 cmp (Pj k) u v) fs r fs' := by
  unfold headOk2; simp only [ite_eq_right hne]
  refine runs_rd ?_; rw [h]; exact h1
end

/-- `headQ` on the two rows. -/
def hdRow (cmp : LvlCmp) (a : NM.L2.Atoms) : VRec → VRec → NM.L2.HdQ
  | .const c ls, .const c' ls' => .yes (decide (c = c') && cmp.eqs a ls ls')
  | .proj sn i x, .proj sn' i' x' => if sn = sn' ∧ i = i' then .sub sn i x x' else .yes false
  | _, _ => .yes false

theorem headQ_eq {cmp : LvlCmp} {u v : Nat} {fs : State} {r r' : VRec} (h : fs.vals[u]? = some r) (h' : fs.vals[v]? = some r') : headQ cmp fs u v = hdRow cmp fs.atoms r r' := by
  unfold headQ; rw [NM.L2.rowD_of h, NM.L2.rowD_of h']; unfold hdRow; cases r <;> cases r' <;> rfl

theorem tagW_6 {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) (e : tagW r = 6) : ∃ c ls, r = .const c ls := by
  cases r with
  | const c ls => exact ⟨c, ls, rfl⟩
  | lit k x => exact absurd (congrArg BitVec.toNat e) (by have := h.1; have := h.2.1; show (nw k).toNat ≠ 6; rw [nw_toNat (by omega)]; omega)
  | none => exact h.elim
  | _ => exact absurd e (by simp only [tagW]; decide)

theorem tagW_12 {nv nf nn : Nat} {r : VRec} (h : Rng nv nf nn r) (e : tagW r = 12) : ∃ sn i x, r = .proj sn i x := by
  cases r with
  | proj sn i x => exact ⟨sn, i, x, rfl⟩
  | lit k x => exact absurd (congrArg BitVec.toNat e) (by have := h.1; have := h.2.1; show (nw k).toNat ≠ 12; rw [nw_toNat (by omega)]; omega)
  | none => exact h.elim
  | _ => exact absurd e (by simp only [tagW]; decide)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {cmp : LvlCmp} {Pj : Nat × Nat → Nat → Nat → Nat → Nat → K Bool}

/-- `cv_proj`: the field `i` of two structures. -/
def PjAt (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A)
    (Pj : Nat × Nat → Nat → Nat → Nat → Nat → K Bool) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (sn i u v : Nat), s.clock < N → EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs → sn < 2 ^ 27 → i < 2 ^ 32 → VOK fs u → VOK fs v →
    wp (Fd C Nm.prog (nm [99, 118, 95, 112, 114, 111, 106]) [nw sn, nw i, I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => Pj k sn i u v) fs r fs' ∧ x = bw r) s') X s

set_option maxHeartbeats 2000000 in
/-- **`head_ok`** is the model's `headOk2`. -/
theorem head_ok_wp (hEq : LvsEqAt (lvlSvc hctx hD hX slot S) T cmp nn) (hPj : PjAt hctx hD hX slot S T Pj nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [104, 101, 97, 100, 95, 111, 107]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => headOk2 cmp (Pj k) u v) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s := by
  obtain ⟨ru, hru⟩ := NM.L2.get_of_lt hu.2
  obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t1, g1⟩ := h.vtag hu.1 hru
  obtain ⟨t2, g2⟩ := h.vtag hv.1 hrv
  unfold Fd; rw [Nm.F_head_ok hctx]
  show wp (Nm.l_head_ok C _ _) _ _ _
  dsimp only [Nm.l_head_ok, Nm.s_head_ok]
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain rfl := h.V_inj hu hv q
    exact wp_pure ⟨true, fs, I, ty, ⟨(Runs.pure true fs).eq fun k => by unfold headOk2; rw [ite_eq_left rfl], by decide⟩, .refl h⟩
  have hne : u ≠ v := fun e => q (by rw [e])
  have no : headQ cmp fs u v = .yes false → ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => headOk2 cmp (Pj k) u v) fs r fs' ∧ ((0 : W) = 0 ↔ r = false)) s :=
    fun e => ⟨false, fs, I, ty, ⟨runs_hd_yes hne e, by simp⟩, .refl h⟩
  have hq := headQ_eq (cmp := cmp) hru hrv
  refine wp_ev (a := tagW ru) (by exact t1) (wp_ev (a := tagW rv) (by exact t2) (wp_ite (fun q => wp_pure (no ?_)) fun q => ?_))
  · rw [hq]
    cases ru <;> cases rv <;> first | rfl | exact absurd rfl q
  have q := Decidable.not_not.mp q
  refine wp_ite (fun q6 => ?_) fun q6 => ?_
  · obtain ⟨c, ls, rfl⟩ := tagW_6 g1 q6
    obtain ⟨c', ls', rfl⟩ := tagW_6 g2 (q ▸ q6)
    obtain ⟨r1, r2, -⟩ := h.vrow hu.1 hru rfl
    obtain ⟨r3, r4, -⟩ := h.vrow hv.1 hrv rfl
    have r1 : ld32 C s.mem (I.V u <<< (5 : Nat)) = some (nw c) := r1
    have r2 : ld32 C s.mem (I.V u <<< (5 : Nat) + 4) = some (nw ls) := r2
    have r3 : ld32 C s.mem (I.V v <<< (5 : Nat)) = some (nw c') := r3
    have r4 : ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (nw ls') := r4
    refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := nw c') (by exact r3) (wp_ite (fun q => wp_pure (no ?_)) fun q => ?_))
    · rw [hq]
      have : c ≠ c' := fun e => q (by rw [e])
      show NM.L2.HdQ.yes (decide (c = c') && _) = _
      rw [decide_eq_false this]; rfl
    · obtain rfl : c = c' := nw_inj (by have := g1.1; omega) (by have := g2.1; omega) (Decidable.not_not.mp q)
      refine wp_ev (a := nw ls) (by exact r2) (wp_ev (a := nw ls') (by exact r4) (wp_retS (wp_call ((hEq ty b s.dec I fs ls ls' h.dec (h.wf.rows u _ hru) (h.wf.rows v _ hrv) g1.2 g2.2).imp ?_ fun _ _ _ x => wp_throw x))))
      rintro x s1 ⟨r, fs1, I1, ty1, ⟨rfl, rfl, e⟩, st1⟩
      refine wp_pure ⟨_, _, I1, ty1, ⟨runs_hd_yes hne ?_, e⟩, st1⟩
      rw [hq]
      show NM.L2.HdQ.yes (decide (c = c) && _) = _
      rw [decide_eq_true rfl, Bool.true_and]
  refine wp_retS (wp_seqS (wp_ite (fun q12 => ?_) fun q12 => wp_pure (wp_pure (no ?_))))
  · obtain ⟨sn, i, x, rfl⟩ := tagW_12 g1 q12
    obtain ⟨sn', i', x', rfl⟩ := tagW_12 g2 (q ▸ q12)
    obtain ⟨r1, r2, r0⟩ := h.vrow hu.1 hru rfl
    obtain ⟨r3, r4, r5⟩ := h.vrow hv.1 hrv rfl
    refine wp_ev (by exact r0 rfl) (wp_ev (by exact r5 rfl) (wp_ite (fun q => wp_pure (no ?_)) fun q => wp_ev (by exact r1) (wp_ev (by exact r3) (wp_ite (fun q' => wp_pure (no ?_)) fun q' => ?_))))
    · rw [hq]; exact ite_eq_right fun e => q (by rw [e.2])
    · rw [hq]; exact ite_eq_right fun e => q' (by rw [e.1])
    · have e1 : i = i' := nw_inj (by have := g1.2.1; omega) (by have := g2.2.1; omega) (Decidable.not_not.mp q)
      have e2 : sn = sn' := nw_inj (by have := g1.1; omega) (by have := g2.1; omega) (Decidable.not_not.mp q')
      refine wp_ev (by exact r1) (wp_ev (by exact r0 rfl) (wp_ev (by exact r2) (wp_ev (by exact r4) (wp_callC (N := N) hN (fun hl => hPj ty b s.dec I fs sn i x x' hl h.dec (by have := g1.1; omega) (by have := g1.2.1; omega) ⟨g1.2.2.1, g1.2.2.2⟩ ⟨g2.2.2.1, g2.2.2.2⟩) ?_))))
      rintro _ s1 _ ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
      exact wp_pure ⟨r, fs1, I1, ty1, ⟨runs_hd_sub hne (by rw [hq]; exact ite_eq_left ⟨e2, e1⟩) a1, bw_zero⟩, st1⟩
  · rw [hq]
    cases ru <;> cases rv <;> first | rfl | exact absurd rfl q6 | exact absurd rfl q12

/-- The row of the head of a value, with its reads. -/
theorem EPre.headRow (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : ∃ r, fs.vals[(headArgs2 fs v).1]? = some r ∧ VOK fs (headArgs2 fs v).1 ∧
    ld8 C s.mem (I.V (headArgs2 fs v).1 <<< (5 : Nat) + 20) = some (tagW r) ∧ Rng fs.vals.size fs.frames.size nn r ∧ (headArgs2 fs v).2 = argsD fs v := by
  obtain ⟨hd, t, e, a1, -⟩ := h.headArgs hv
  rw [e]
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt a1.2
  obtain ⟨t1, t2⟩ := h.vtag a1.1 hr
  exact ⟨r, hr, a1, t1, t2, rfl⟩

set_option maxHeartbeats 2000000 in
/-- **`ext_gate`** is the model's `extGate2`. -/
theorem ext_gate_wp (hT : CtIn hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_ext_gate C (I.V v)) (fun x s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ s.clock ∧ x = bw (extGate2 fs v)) X s := by
  obtain ⟨r, hr, a1, t1, t2, ea⟩ := h.headRow hv
  dsimp only [Nm.l_ext_gate, Nm.s_ext_gate]
  refine wp_retS (wp_call ((head_of_wp (s := s.dec) h.dec hv).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ _ ⟨rfl, rfl⟩
  have hc : s.dec.clock ≤ s.clock := Nat.sub_le _ _
  refine wp_ev (a := tagW r) (by exact t1) (wp_ite (fun q => wp_pure ⟨rfl, rfl, hc, ?_⟩) fun q => ?_)
  · unfold extGate2; rw [NM.L2.rowD_of hr]; cases r <;> first | rfl | exact absurd rfl q
  obtain ⟨c, ls, rfl⟩ := tagW_6 t2 (Decidable.not_not.mp q)
  obtain ⟨r1, r2, -⟩ := h.vrow a1.1 hr rfl
  have r1 : ld32 C s.mem (I.V (headArgs2 fs v).1 <<< (5 : Nat)) = some (nw c) := r1
  obtain ⟨w, w1, q'⟩ := hT _ _ _ _ _ h.tab c t2.1
  obtain ⟨k1, k2⟩ := q'.kind
  have hq : extGate2 fs v = if (fs.ct c).kind = 6 then decide ((argsD fs v).length ≤ (fs.ct c).mi) else if (fs.ct c).kind = 5 then decide ((argsD fs v).length < (fs.ct c).cnp + (fs.ct c).cnf) else false := by
    unfold extGate2; rw [NM.L2.rowD_of hr, ea]
  refine wp_ev (a := nw c) (by exact r1) (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact k1) (wp_popS (wp_call ((nargs_of_wp (s := s.dec.dec) h.dec.dec hv).imp ?_ fun _ _ _ x => wp_throw x)))))
  rintro _ _ ⟨rfl, rfl, hl⟩
  have hc : s.dec.dec.clock ≤ s.clock := Nat.le_trans (Nat.sub_le _ _) hc
  have ek : ∀ j : Nat, j < 256 → (nw (fs.ct c).kind = nw j ↔ (fs.ct c).kind = j) := fun j hj => ⟨fun e => nw_inj (by omega) (by omega) e, fun e => by rw [e]⟩
  refine wp_ite (fun q6 => ?_) fun q6 => ?_
  · have q6 : (fs.ct c).kind = 6 := (ek 6 (by decide)).mp q6
    obtain ⟨m1, -, -, m2, -⟩ := q'.recu q6
    refine wp_ev (by exact w1) (wp_ev (by exact m2) (wp_pure ⟨rfl, rfl, hc, ?_⟩))
    rw [hq, ite_eq_left q6]
    unfold bw
    simp only [decide_eq_true_eq]
    congr 1
    rw [eq_iff_iff, BitVec.le_def, nw_toNat m1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have q6 : (fs.ct c).kind ≠ 6 := fun e => q6 ((ek 6 (by decide)).mpr e)
  refine wp_ite (fun q5 => ?_) fun q5 => wp_pure ⟨rfl, rfl, hc, ?_⟩
  · have q5 : (fs.ct c).kind = 5 := (ek 5 (by decide)).mp q5
    obtain ⟨m1, -, m2, -⟩ := q'.ctor q5
    obtain ⟨m3, m4⟩ := q'.ctnf q5
    refine wp_ev (by exact w1) (wp_ev (by exact m2) (wp_ev (by exact w1) (wp_ev (by exact m4) (wp_pure ⟨rfl, rfl, hc, ?_⟩))))
    rw [hq, ite_eq_right q6, ite_eq_left q5]
    unfold bw
    simp only [decide_eq_true_eq]
    congr 1
    rw [eq_iff_iff, BitVec.lt_def, BitVec.toNat_add, nw_toNat m1, nw_toNat m3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [hq, ite_eq_right q6, ite_eq_right fun e => q5 ((ek 5 (by decide)).mpr e)]; rfl
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.head_ok_wp
#print axioms ConPanqueque.Lift.Stores.ext_gate_wp
