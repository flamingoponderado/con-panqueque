import ConPanqueque.Lift.Trial.CvHead

/-!
# Trial: `η` for structures

**`seta_with_wp`**: `seta_with` makes the tests of `setaTbl`, compares the parameters, and the fields with the projections.  **`seta_rule_wp`**: `seta_rule` is the model's `seta2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Memo (slot4_shift)
open NM.L2 (FCell AtomOps State K VOK VRec LvlCmp CTab rowD headArgs2 convArgs2 etaArgs2 setaTbl setaHead seta2 andThen2 internV)

variable {σ : Type}

/-- **What the front end gives of the table** beside the words of each row: the counts in a structure's row are those of its constructor; two lists of parameters are the same list exactly when they are the
same list in the store; there is no constant at the anonymous name. -/
structure CtMore (Lp : Nat → Nat) (ct : CTab) : Prop where
  cnt : ∀ T tc np nf nl, (ct T).tbl = some (tc, np, nf, nl) → (ct tc).kind = 5 → (ct tc).cnp = np ∧ (ct tc).cnf = nf
  lps : ∀ c d, c < 2 ^ 27 → d < 2 ^ 27 → ((ct c).lps = (ct d).lps ↔ Lp c = Lp d)
  lpLt : ∀ c, c < 2 ^ 27 → Lp c < 2 ^ 32
  zero : (ct 0).kind = 0

section
variable {Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool} {fs fs1 fs2 fs3 fs' : State} {a b T j n p : Nat} {as bs : List Nat}

theorem runs_cargs_nil : Runs (fun k => convArgs2 (Cv k) [] []) fs true fs := (Runs.pure _ _).eq fun _ => rfl
theorem runs_cargs_t {r : Bool} (h : Runs (fun k => Cv k a b none) fs true fs1) (h' : Runs (fun k => convArgs2 (Cv k) as bs) fs1 r fs') : Runs (fun k => convArgs2 (Cv k) (a :: as) (b :: bs)) fs r fs' := by
  simp only [convArgs2]; exact h.bind h'
theorem runs_cargs_f (h : Runs (fun k => Cv k a b none) fs false fs1) : Runs (fun k => convArgs2 (Cv k) (a :: as) (b :: bs)) fs false fs1 := by
  simp only [convArgs2]; exact h.bind (Runs.pure _ _)

theorem runs_eta_nil : Runs (fun k => etaArgs2 (Cv k) T b j 0 []) fs true fs := (Runs.pure _ _).eq fun _ => by rw [etaArgs2]
theorem runs_eta_t {r : Bool} (h0 : internV (.proj T j b) fs = .ok (p, fs1)) (h : Runs (fun k => Cv k a p none) fs1 true fs2) (h' : Runs (fun k => etaArgs2 (Cv k) T b (j + 1) n as) fs2 r fs') :
    Runs (fun k => etaArgs2 (Cv k) T b j (n + 1) (a :: as)) fs r fs' := by
  simp only [etaArgs2]; exact runs_lf h0 (h.bind h')
theorem runs_eta_f (h0 : internV (.proj T j b) fs = .ok (p, fs1)) (h : Runs (fun k => Cv k a p none) fs1 false fs2) :
    Runs (fun k => etaArgs2 (Cv k) T b j (n + 1) (a :: as)) fs false fs2 := by
  simp only [etaArgs2]; exact runs_lf h0 (h.bind (Runs.pure _ _))
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {cmp : LvlCmp} {Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool}

/-- One argument of a spine. -/
theorem EPre.argRd (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    (argsD fs v).length < 2 ^ 30 ∧ ∀ j a, (argsD fs v)[j]? = some a → VOK fs a ∧ ∃ w, ld32 C s.mem (I.V v <<< (5 : Nat)) = some w ∧ ld32 C s.mem ((w + nw j) <<< (2 : Nat)) = some (I.V a) := by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  unfold argsD
  rw [hr]
  cases r with
  | app hd as =>
    obtain ⟨w, w', g1, -, -, g4, g5, g6⟩ := h.args hv.1 hr
    refine ⟨by show as.length < _; omega, fun j a hj => ?_⟩
    have hj : as[j]? = some a := hj
    have hjl : j < as.length := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨by obtain ⟨q1, q2⟩ := (h.wf.rows v _ hr).1.2 a (List.mem_of_getElem? hj); exact ⟨q1, Nat.lt_trans q2 hv.2⟩, w, g1, ?_⟩
    rw [shl2_add, slot4_shift, nw_toNat (by omega)]
    exact g4.rd j (I.V a) (by rw [List.getElem?_map, hj]; rfl)
  | _ => exact ⟨by show 0 < _; decide, fun j a hj => nomatch hj⟩

theorem lt_nw {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : nw a < nw b ↔ a < b := by rw [BitVec.lt_def, nw_toNat ha, nw_toNat hb]

theorem if01 {P : Prop} [Decidable P] : (if P then (1 : W) else 0) = 0 ↔ ¬ P := by by_cases h : P <;> simp [h]

set_option maxHeartbeats 2000000 in
/-- **The parameters.** -/
theorem cargs_wp (hCv : TriAt hctx hD hX slot S T (nm [99, 118]) Cv nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {u w n : Nat} (hu : VOK fs u) (hw : VOK fs w) (hn : (argsD fs w).length = n) (hnu : n ≤ (argsD fs u).length) {x1 x3 x4 x5 x6 x8 : W} {Q : SR → St σ → Prop}
    (h0 : ∀ s' I' fs' ty', Runs (fun k => convArgs2 (Cv k) ((argsD fs u).take n) (argsD fs w)) fs false fs' → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Q (.retv 0) s')
    (h1 : ∀ s' I' fs' ty', s'.clock ≤ N → Runs (fun k => convArgs2 (Cv k) ((argsD fs u).take n) (argsD fs w)) fs true fs' → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' →
      Q (.norm [nw n, x1, nw n, x3, x4, x5, x6, I.V u, x8, I.V w]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 7 0 <<< (5 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem ((y + x.getD 0 0) <<< (2 : Nat))) fun y =>
        PM.ev (fun s => ld32 C s.mem (x.getD 9 0 <<< (5 : Nat))) fun y_1 => PM.ev (fun s => ld32 C s.mem ((y_1 + x.getD 0 0) <<< (2 : Nat))) fun y_2 =>
          (Fd C Nm.prog (nm [99, 118]) [y, y_2, 0]).call (fun w => if w = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) PM.throw)
      [0, x1, nw n, x3, x4, x5, x6, I.V u, x8, I.V w]) Q X s := by
  have hnl : n < 2 ^ 30 := by have := (h.argRd hw).1; omega
  refine wp_while (fun vs s' => ∃ j I' fs' ty', j ≤ n ∧ vs = [nw j, x1, nw n, x3, x4, x5, x6, I.V u, x8, I.V w] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
    ∀ r fs2, Runs (fun k => convArgs2 (Cv k) (((argsD fs u).take n).drop j) ((argsD fs w).drop j)) fs' r fs2 → Runs (fun k => convArgs2 (Cv k) ((argsD fs u).take n) (argsD fs w)) fs r fs2)
    ?_ ⟨0, I, fs, ty, Nat.zero_le _, rfl, hN, .refl h, fun _ _ q => q⟩
  rintro _ s1 ⟨j, I1, fs1, ty1, hj, rfl, c1, st1, run⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have z : ¬ nw j < nw n := if01.mp z
    rw [lt_nw (by omega) (by omega)] at z
    obtain rfl : j = n := by omega
    refine h1 s1 I1 fs1 ty1 c1 (run _ _ ?_) st1
    rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.drop_eq_nil_of_le (by omega)]
    exact runs_cargs_nil
  have z : nw j < nw n := Decidable.byContradiction fun c => z (if01.mpr c)
  rw [lt_nw (by omega) (by omega)] at z
  obtain ⟨x, hx⟩ : ∃ x, (argsD fs u)[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨y, hy⟩ : ∃ y, (argsD fs w)[j]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hu1 := vokUp st1.le hu; have hw1 := vokUp st1.le hw
  obtain ⟨vx, p1, a1, a2⟩ := (st1.pre.argRd hu1).2 j x (by rw [(headArgs_le st1.le hu).2]; exact hx)
  obtain ⟨vy, p2, a3, a4⟩ := (st1.pre.argRd hw1).2 j y (by rw [(headArgs_le st1.le hw).2]; exact hy)
  rw [st1.ext.V u hu.2] at a1; rw [st1.ext.V w hw.2] at a3
  have e1 : ((argsD fs u).take n).drop j = x :: ((argsD fs u).take n).drop (j + 1) := by
    have : ((argsD fs u).take n)[j]? = some x := by rw [List.getElem?_take, ite_eq_left z]; exact hx
    obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.mp this
    rw [List.drop_eq_getElem_cons l1, l2]
  have e2 : (argsD fs w).drop j = y :: (argsD fs w).drop (j + 1) := by
    obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.mp hy
    rw [List.drop_eq_getElem_cons l1, l2]
  rw [e1, e2] at run
  refine wp_ev (by exact a1) (wp_ev (by exact a2) (wp_ev (by exact a3) (wp_ev (by exact a4) (wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) c1) (fun hl => hCv ty1 b s1.dec.dec I1 fs1 x y none hl st1.pre.dec.dec vx vy noTy) ?_))))
  rintro _ s2 c2 ⟨r, fs2, I2, ty2, ⟨b1, rfl⟩, st2⟩
  have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2 := st2
  cases r with
  | false => exact wp_ite (fun _ => wp_pure (h0 s2 I2 fs2 ty2 (run _ _ (runs_cargs_f b1)) (st1.trans st2))) fun q => absurd rfl q
  | true =>
    refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨j + 1, I2, fs2, ty2, by omega, ?_, c2, st1.trans st2, fun r fs3 q => run _ _ (runs_cargs_t b1 q)⟩
    show [nw j + 1, _, _, _, _, _, _, _, _, _] = _
    rw [show nw j + 1 = nw (j + 1) from (BitVec.ofNat_add _ _).symm]

set_option maxHeartbeats 2000000 in
/-- **The fields.** -/
theorem eargs_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hCv : TriAt hctx hD hX slot S T (nm [99, 118]) Cv nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {u v t np n : Nat} (hu : VOK fs u) (hv : VOK fs v) (ht : t < 2 ^ 27) (hn : (argsD fs u).length = np + n) {x1 x4 x6 x7 x10 : W} {Q : SR → St σ → Prop}
    (h1 : ∀ r s' I' fs' ty' vs, Runs (fun k => etaArgs2 (Cv k) t v 0 n ((argsD fs u).drop np)) fs r fs' → EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' → Q (if r = true then .norm vs else .retv 0) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0))
      (fun x => (Nm.l_intern C 12 (x.getD 5 0) (x.getD 9 0) (x.getD 0 0)).call (fun w => PM.ev (fun s => ld32 C s.mem (x.getD 8 0 <<< (5 : Nat))) fun v =>
        PM.ev (fun s => ld32 C s.mem ((v + x.getD 3 0 + x.getD 0 0) <<< (2 : Nat))) fun v => PM.popS List.tail
          ((Fd C Nm.prog (nm [99, 118]) [v, w, 0]).call (fun w_2 => if w_2 = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (w :: x.set 0 (x.getD 0 0 + 1)))) PM.throw)) PM.throw)
      [0, x1, nw n, nw np, x4, nw t, x6, x7, I.V u, I.V v, x10]) Q X s := by
  have hnl : np + n < 2 ^ 30 := by have := (h.argRd hu).1; omega
  refine wp_while (fun vs s' => ∃ j I' fs' ty', j ≤ n ∧ vs = [nw j, x1, nw n, nw np, x4, nw t, x6, x7, I.V u, I.V v, x10] ∧ s'.clock ≤ N ∧ EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs' ∧
    ∀ r fs2, Runs (fun k => etaArgs2 (Cv k) t v j (n - j) ((argsD fs u).drop (np + j))) fs' r fs2 → Runs (fun k => etaArgs2 (Cv k) t v 0 n ((argsD fs u).drop np)) fs r fs2)
    ?_ ⟨0, I, fs, ty, Nat.zero_le _, rfl, hN, .refl h, fun _ _ q => q⟩
  rintro _ s1 ⟨j, I1, fs1, ty1, hj, rfl, c1, st1, run⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have z : ¬ nw j < nw n := if01.mp z
    rw [lt_nw (by omega) (by omega)] at z
    obtain rfl : j = n := by omega
    refine h1 true s1 I1 fs1 ty1 _ (run _ _ ?_) st1
    rw [List.drop_eq_nil_of_le (by omega), Nat.sub_self]
    exact runs_eta_nil
  have z : nw j < nw n := Decidable.byContradiction fun c => z (if01.mpr c)
  rw [lt_nw (by omega) (by omega)] at z
  obtain ⟨x, hx⟩ : ∃ x, (argsD fs u)[np + j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hv1 := vokUp st1.le hv
  have e1 : (argsD fs u).drop (np + j) = x :: (argsD fs u).drop (np + (j + 1)) := by
    obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.mp hx
    rw [List.drop_eq_getElem_cons l1, l2]; rfl
  rw [e1, show n - j = (n - (j + 1)) + 1 by omega] at run
  refine wp_callC (N := N) (Nat.le_trans (Nat.sub_le _ _) c1) (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty1 b s1.mem s1.ffi I1 fs1 (fun p fs' I' => internV (.proj t j v) fs1 = .ok (p, fs') ∧ VOK fs' p ∧ x = I'.V p) s')
    (fun _ => by have q := proj_eng (s := s1.dec.dec) hV st1.pre.dec.dec ht (show j < 2 ^ 32 by omega) hv1; rw [st1.ext.V v hv.2] at q; exact q) ?_
  rintro _ s2 c2 ⟨p, fs2, I2, ty2, ⟨b1, b2, rfl⟩, st2'⟩
  have st2 := st1.trans st2'
  have hu2 := vokUp st2.le hu
  obtain ⟨vx, p1, a1, a2⟩ := (st2.pre.argRd hu2).2 (np + j) x (by rw [(headArgs_le st2.le hu).2]; exact hx)
  rw [st2.ext.V u hu.2] at a1
  rw [show p1 + nw (np + j) = p1 + nw np + nw j by rw [BitVec.add_assoc, show nw (np + j) = nw np + nw j from BitVec.ofNat_add _ _]] at a2
  refine wp_ev (by exact a1) (wp_ev (by exact a2) (wp_popS (wp_callC (N := N) c2 (fun hl => hCv ty2 b s2.dec I2 fs2 x p none hl st2.pre.dec vx b2 noTy) ?_)))
  rintro _ s3 c3 ⟨r, fs3, I3, ty3, ⟨b3, rfl⟩, st3⟩
  have st3 : EStep (lvlSvc hctx hD hX slot S) T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := st3
  cases r with
  | false => exact wp_ite (fun _ => wp_pure (h1 false s3 I3 fs3 ty3 [] (run _ _ (runs_eta_f b1 b3)) (st2.trans st3))) fun q => absurd rfl q
  | true =>
    refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨j + 1, I3, fs3, ty3, by omega, ?_, c3, st2.trans st3, fun r fs4 q => run _ _ (runs_eta_t b1 b3 q)⟩
    show [nw j + 1, _, _, _, _, _, _, _, _, _, _] = _
    rw [show nw j + 1 = nw (j + 1) from (BitVec.ofNat_add _ _).symm]

/-- The tests of `seta_with`, at the row of the family. -/
theorem setaTbl_eq {c ls w t ls' tc np nf nl : Nat} (hr : rowD fs (headArgs2 fs w).1 = .const t ls') (ht : (fs.ct t).tbl = some (tc, np, nf, nl)) (ha : (headArgs2 fs w).2 = argsD fs w) :
    setaTbl cmp fs c ls w = if (fs.ct t).kind = 4 ∧ (fs.ct t).eta = true ∧ tc = c ∧ (argsD fs w).length = np ∧ (fs.atoms.lvls ls').length = (fs.ct t).nlps ∧ (fs.ct c).lps = (fs.ct t).lps ∧
      cmp.eqs fs.atoms ls ls' = true then some (t, np, nf, argsD fs w) else none := by
  unfold setaTbl; rw [hr]; dsimp only; rw [ht, ha]

theorem setaTbl_none {c ls w t ls' : Nat} (hr : rowD fs (headArgs2 fs w).1 = .const t ls') (ht : (fs.ct t).tbl = none ∨ (fs.ct t).kind ≠ 4 ∨ (fs.ct t).eta = false) : setaTbl cmp fs c ls w = none := by
  unfold setaTbl; rw [hr]; dsimp only
  cases h : (fs.ct t).tbl with
  | none => rfl
  | some q =>
    obtain ⟨tc, np, nf, nl⟩ := q
    refine ite_eq_right fun e => ?_
    rcases ht with q | q | q
    · rw [h] at q; exact nomatch q
    · exact q e.1
    · rw [q] at e; exact absurd e.2.1 (by decide)

/-- What `seta_with` computes. -/
def setaRest (cmp : LvlCmp) (Cv : Nat → Nat → Option Nat → K Bool) (fs : State) (c ls : Nat) (as : List Nat) (v w : Nat) : K Bool :=
  match setaTbl cmp fs c ls w with
  | none => pure false
  | some (T, np, nf, targs) => andThen2 (convArgs2 Cv (as.take np) targs) (etaArgs2 Cv T v 0 nf (as.drop np))

theorem kW {k j : Nat} (h : k < 256) (hj : j < 256) : nw k = nw j ↔ k = j := ⟨fun e => nw_inj (by omega) (by omega) e, fun e => by rw [e]⟩

set_option maxHeartbeats 4000000 in
/-- **`seta_with`**: the tests, the parameters, the fields. -/
theorem seta_with_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hM : ∀ {g m φ I fs}, T.J g m φ I fs → CtMore Lp fs.ct) (hEq : LvsEqAt (lvlSvc hctx hD hX slot S) T cmp nn)
    (hCv : TriAt hctx hD hX slot S T (nm [99, 118]) Cv nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v w c ls : Nat} (hu : VOK fs u) (hv : VOK fs v) (hw : VOK fs w)
    (hru : fs.vals[(headArgs2 fs u).1]? = some (.const c ls)) (hk : (fs.ct c).kind = 5) (hlu : (argsD fs u).length = (fs.ct c).cnp + (fs.ct c).cnf) :
    wp (Fd C Nm.prog (nm [115, 101, 116, 97, 95, 119, 105, 116, 104]) [I.V u, I.V v, I.V w]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => setaRest cmp (Cv k) fs c ls (argsD fs u) v w) fs r fs' ∧ x = bw r) s') X s := by
  obtain ⟨_, hr1, a1, t1, t2, ea⟩ := h.headRow hu
  rw [hru] at hr1; obtain rfl := Option.some.inj hr1
  obtain ⟨rw', hrw, a2, t3, t4, ew⟩ := h.headRow hw
  obtain ⟨r1, r2, -⟩ := h.vrow a1.1 hru rfl
  have r1 : ld32 C s.mem (I.V (headArgs2 fs u).1 <<< (5 : Nat)) = some (nw c) := r1
  have r2 : ld32 C s.mem (I.V (headArgs2 fs u).1 <<< (5 : Nat) + 4) = some (nw ls) := r2
  have no : setaTbl cmp fs c ls w = none → ∀ {s' : St σ} {ty' : Gh} {I' : IdMap}, EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs →
      ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => setaRest cmp (Cv k) fs c ls (argsD fs u) v w) fs r fs' ∧ (0 : W) = bw r) s' :=
    fun e _ _ _ st => ⟨false, fs, _, _, ⟨(Runs.pure false fs).eq fun k => by unfold setaRest; rw [e], rfl⟩, st⟩
  unfold Fd; rw [Nm.F_seta_with hctx]
  show wp (Nm.l_seta_with C _ _ _) _ _ _
  dsimp only [Nm.l_seta_with, Nm.s_seta_with]
  refine wp_retS (wp_call ((head_of_wp (s := s.dec) h.dec hu).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_popS (wp_call ((head_of_wp (s := s.dec.dec) h.dec.dec hw).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ _ ⟨rfl, rfl⟩
  have st0 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s.dec.dec I fs := (EStep.refl h).at rfl rfl
  have c0 : s.dec.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hN)
  refine wp_ev (a := tagW rw') (by exact t3) (wp_ite (fun q => wp_pure (no ?_ st0)) fun q => ?_)
  · unfold setaTbl; rw [NM.L2.rowD_of hrw]; cases rw' <;> first | rfl | exact absurd rfl q
  obtain ⟨t, ls', rfl⟩ := tagW_6 t4 (Decidable.not_not.mp q)
  have hrd := NM.L2.rowD_of hrw
  obtain ⟨r3, r4, -⟩ := h.vrow a2.1 hrw rfl
  have r3 : ld32 C s.mem (I.V (headArgs2 fs w).1 <<< (5 : Nat)) = some (nw t) := r3
  have r4 : ld32 C s.mem (I.V (headArgs2 fs w).1 <<< (5 : Nat) + 4) = some (nw ls') := r4
  have hc : c < 2 ^ 27 := t2.1
  have ht : t < 2 ^ 27 := t4.1
  obtain ⟨wt, w1, qt⟩ := hT _ _ _ _ _ h.tab t ht
  obtain ⟨wc, w2, qc⟩ := hT _ _ _ _ _ h.tab c hc
  have M := hM h.tab
  refine wp_ev (a := nw t) (by exact r3) (wp_ev (a := wt) (by exact w1) (wp_ev (a := nw (fs.ct t).kind) (by exact qt.kind.1) (wp_ite (fun q => wp_pure (no (setaTbl_none hrd (.inr (.inl fun e => q ?_))) st0)) fun q => ?_)))
  · rw [e]; rfl
  have k4 : (fs.ct t).kind = 4 := (kW qt.kind.2 (by decide)).mp (Decidable.not_not.mp q)
  obtain ⟨fl, f1, f2, -⟩ := qt.flags
  obtain ⟨⟨fl', f3, -, f4⟩, -⟩ := qt.ind k4
  obtain rfl : fl = fl' := Option.some.inj (f1.symm.trans f3)
  refine wp_ev (by exact w1) (wp_ev (a := fl) (by exact f1) (wp_ite (fun q => wp_pure (no (setaTbl_none hrd (.inl (f2.mp q))) st0)) fun q1 => wp_ite (fun q => wp_pure (no (setaTbl_none hrd (.inr (.inr (f4.mp q)))) st0)) fun q2 => ?_))
  have he : (fs.ct t).eta = true := by rw [← Bool.not_eq_false]; exact fun e => q2 (f4.mpr e)
  obtain ⟨⟨tc, np, nf, nl⟩, htb⟩ : ∃ q, (fs.ct t).tbl = some q := Option.ne_none_iff_exists'.mp fun e => q1 (f2.mpr e)
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := qt.tbl tc np nf nl htb
  have heq := setaTbl_eq (cmp := cmp) (c := c) (ls := ls) hrd htb ew
  refine wp_ev (by exact w1) (wp_ev (by exact b5) (wp_ev (by exact w1) (wp_ev (by exact b6) (wp_ev (by exact w1) (wp_ev (by exact b4) (wp_ev (by exact r1) (wp_ite (fun q => wp_pure (no ?_ st0)) fun q => wp_popS ?_)))))))
  · rw [heq]; exact ite_eq_right fun e => q (by rw [e.2.2.1])
  obtain rfl : tc = c := nw_inj (by omega) (by omega) (Decidable.not_not.mp q)
  obtain ⟨n1, n2⟩ := M.cnt t tc np nf nl htb hk
  -- the arguments of the type
  refine wp_seqI (fun vs s' => s' = s.dec.dec.dec ∧ vs = [nw nf, nw np, fl, nw t, I.V (headArgs2 fs w).1, I.V (headArgs2 fs u).1, I.V u, I.V v, I.V w] ∧ (argsD fs w).length = np) ?_ ?_
  · refine wp_call ((nargs_of_wp (s := s.dec.dec.dec) h.dec.dec.dec hw).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ _ ⟨rfl, rfl, hl⟩
    refine wp_ite (fun q => wp_pure (no ?_ (st0.at rfl rfl))) fun q => wp_pure ⟨rfl, rfl, nw_inj hl (by omega) (Decidable.not_not.mp q)⟩
    rw [heq]; exact ite_eq_right fun e => q (by rw [e.2.2.2.1]; rfl)
  rintro _ _ ⟨rfl, rfl, hlw⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s.dec.dec.dec I fs := st0.at rfl rfl
  have c1 : s.dec.dec.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) c0
  -- the level parameters
  have hls : ls < fs.atoms.nls := h.wf.rows _ _ hru
  have hls' : ls' < fs.atoms.nls := h.wf.rows _ _ hrw
  obtain ⟨l1, l2⟩ := hT.rd.len _ _ _ _ _ ls' h hls'
  refine wp_ev (by exact r4) (wp_ev (by exact l1) (wp_ev (by exact w1) (wp_ev (by exact qt.nlps.1) (wp_ite (fun q => wp_pure (no ?_ st1)) fun q => ?_))))
  · rw [heq]; exact ite_eq_right fun e => q (by rw [e.2.2.2.2.1])
  have hnl := nw_inj l2 qt.nlps.2 (Decidable.not_not.mp q)
  refine wp_ev (by exact r1) (wp_ev (by exact w2) (wp_ev (by exact qc.lps.1) (wp_ev (by exact w1) (wp_ev (by exact qt.lps.1) (wp_ite (fun q => wp_pure (no ?_ st1)) fun q => ?_)))))
  · rw [heq]; exact ite_eq_right fun e => q (by rw [(M.lps tc t hc ht).mp e.2.2.2.2.2.1])
  have hlp := (M.lps tc t hc ht).mpr (nw_inj (M.lpLt _ hc) (M.lpLt _ ht) (Decidable.not_not.mp q))
  -- the levels
  refine wp_ev (by exact r2) (wp_ev (by exact r4) (wp_seqI (fun vs s' => ∃ I' ty', vs = [nw nf, nw np, fl, nw t, I.V (headArgs2 fs w).1, I.V (headArgs2 fs u).1, I.V u, I.V v, I.V w] ∧ s'.clock ≤ N ∧
    EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I' fs ∧ cmp.eqs fs.atoms ls ls' = true) ?_ ?_))
  · refine wp_callC (N := N) c1 (fun _ => hEq ty b s.dec.dec.dec.dec I fs ls ls' h.dec.dec.dec.dec hls hls' t2.2 t4.2) ?_
    rintro x s2 c2 ⟨r, fs2, I2, ty2, ⟨rfl, rfl, e⟩, st2⟩
    have st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I _ ty2 s2 I2 _ := st2
    refine wp_ite (fun q => wp_pure (no ?_ st2)) fun q => wp_pure ⟨I2, ty2, rfl, c2, st2, by rw [← Bool.not_eq_false]; exact fun c => q (e.mpr c)⟩
    rw [heq]; exact ite_eq_right fun e' => by have := e.mp q; rw [e'.2.2.2.2.2.2] at this; exact nomatch this
  rintro _ s2 ⟨I2, ty2, rfl, c2, st2, hle⟩
  have hsome : setaTbl cmp fs tc ls w = some (t, np, nf, argsD fs w) := by rw [heq]; exact ite_eq_left ⟨k4, he, rfl, hlw, hnl, hlp, hle⟩
  have run : ∀ {r fs'}, Runs (fun k => andThen2 (convArgs2 (Cv k) ((argsD fs u).take np) (argsD fs w)) (etaArgs2 (Cv k) t v 0 nf ((argsD fs u).drop np))) fs r fs' →
      Runs (fun k => setaRest cmp (Cv k) fs tc ls (argsD fs u) v w) fs r fs' := fun q => q.eq fun k => by unfold setaRest; rw [hsome]
  -- the count
  have eu := st2.ext.V u hu.2; have ev := st2.ext.V v hv.2; have ew' := st2.ext.V w hw.2; have eh := st2.ext.V _ a1.2
  obtain ⟨r5, -⟩ := st2.pre.vrow a1.1 hru rfl
  rw [eh] at r5
  have r5 : ld32 C s2.mem (I.V (headArgs2 fs u).1 <<< (5 : Nat)) = some (nw tc) := r5
  obtain ⟨wc', w3, qc'⟩ := hT _ _ _ _ _ st2.pre.tab tc hc
  obtain ⟨m1, -, m2, -⟩ := qc'.ctor hk
  obtain ⟨m3, m4⟩ := qc'.ctnf hk
  refine wp_seqI (fun vs s' => s' = s2.dec ∧ vs = [nw nf, nw np, fl, nw t, I.V (headArgs2 fs w).1, I.V (headArgs2 fs u).1, I.V u, I.V v, I.V w]) ?_ ?_
  · have B := nargs_of_wp (s := s2.dec) st2.pre.dec hu
    rw [eu] at B
    refine wp_call (B.imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ _ ⟨rfl, rfl, hl⟩
    have es : BitVec.ofNat 64 (argsD fs u).length = nw (fs.ct tc).cnp + nw (fs.ct tc).cnf := by rw [hlu]; exact BitVec.ofNat_add _ _
    refine wp_ev (by exact r5) (wp_ev (by exact w3) (wp_ev (by exact m2) (wp_ev (by exact r5) (wp_ev (by exact w3) (wp_ev (by exact m4) (wp_ite (fun q => absurd es q) fun _ => wp_ite (fun q => absurd ?_ q) fun _ => wp_pure ⟨rfl, rfl⟩))))))
    rw [es, n1, n2]; rfl
  rintro _ _ ⟨rfl, rfl⟩
  have c3 : s2.dec.clock ≤ N := Nat.le_trans (Nat.sub_le _ _) c2
  -- the parameters
  rw [← eu, ← ew']
  refine wp_popS (wp_seqS (cargs_wp (Cv := Cv) hCv c3 st2.pre.dec hu hw hlw (by omega) ?_ ?_))
  · intro s4 I4 fs4 ty4 a4 st4
    exact ⟨false, fs4, I4, ty4, ⟨run (runs_and_f a4), rfl⟩, st2.trans st4⟩
  intro s4 I4 fs4 ty4 c4 a4 st4
  have st4 : EStep (lvlSvc hctx hD hX slot S) T nn ty2 b s2.mem s2.ffi I2 fs ty4 s4 I4 fs4 := st4
  -- the fields
  have ha4 := (headArgs_le st4.le hu).2
  rw [← st4.ext.V u hu.2, ← ev, ← st4.ext.V v hv.2]
  refine wp_popS (wp_seqS (eargs_wp (Cv := Cv) hV hCv c4 st4.pre (vokUp st4.le hu) (vokUp st4.le hv) ht (np := np) (n := nf) (by rw [ha4]; omega) ?_))
  intro r s5 I5 fs5 ty5 vs a5 st5
  rw [ha4] at a5
  cases r with
  | false => exact ⟨false, fs5, I5, ty5, ⟨run (runs_and_t a4 a5), rfl⟩, st2.trans (st4.trans st5)⟩
  | true => exact wp_pure ⟨true, fs5, I5, ty5, ⟨run (runs_and_t a4 a5), rfl⟩, st2.trans (st4.trans st5)⟩

theorem runs_seta_no {Wh Io : Nat × Nat → Nat → K Nat} {u v : Nat} (h : setaHead fs u = none ∨ (rowD fs v).kind = 5) : Runs (fun k => seta2 cmp (Cv k) (Wh k) (Io k) u v) fs false fs := by
  unfold seta2; refine runs_rd ?_
  rcases h with h | h
  · rw [h]; exact Runs.pure _ _
  · cases setaHead fs u with
    | none => exact Runs.pure _ _
    | some q => obtain ⟨c, ls, as⟩ := q; simp only [ite_eq_left h]; exact Runs.pure _ _

theorem runs_seta_pi {Wh Io : Nat × Nat → Nat → K Nat} {u v c ls tb : Nat} {as : List Nat} {fs1 : State} (h : setaHead fs u = some (c, ls, as)) (h5 : (rowD fs v).kind ≠ 5) (h1 : Runs (fun k => Io k v) fs tb fs1) (h6 : (rowD fs1 tb).kind = 6) :
    Runs (fun k => seta2 cmp (Cv k) (Wh k) (Io k) u v) fs false fs1 := by
  unfold seta2; refine runs_rd ?_
  rw [h]; simp only [ite_eq_right h5]
  refine h1.bind (runs_rd ?_); simp only [ite_eq_left h6]; exact Runs.pure _ _

theorem runs_seta {Wh Io : Nat × Nat → Nat → K Nat} {u v c ls tb wtb : Nat} {as : List Nat} {r : Bool} {fs1 fs2 fs3 : State} (h : setaHead fs u = some (c, ls, as)) (h5 : (rowD fs v).kind ≠ 5) (h1 : Runs (fun k => Io k v) fs tb fs1) (h6 : (rowD fs1 tb).kind ≠ 6)
    (h2 : Runs (fun k => Wh k tb) fs1 wtb fs2) (h3 : Runs (fun k => setaRest cmp (Cv k) fs2 c ls as v wtb) fs2 r fs3) : Runs (fun k => seta2 cmp (Cv k) (Wh k) (Io k) u v) fs r fs3 := by
  unfold seta2; refine runs_rd ?_
  rw [h]; simp only [ite_eq_right h5]
  refine h1.bind (runs_rd ?_); simp only [ite_eq_right h6]
  refine h2.bind (runs_rd ?_)
  unfold setaRest at h3
  cases hq : setaTbl cmp fs2 c ls wtb with
  | none => rw [hq] at h3; exact h3
  | some q => obtain ⟨t, np, nf, targs⟩ := q; rw [hq] at h3; exact h3

set_option maxHeartbeats 4000000 in
/-- **`seta_rule`** is the model's `seta2`. -/
theorem seta_rule_wp {Iv : Nat × Nat → Nat → K Nat} {Sx : Nat → NM.L2.Steps} (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hM : ∀ {g m φ I fs}, T.J g m φ I fs → CtMore Lp fs.ct)
    (hEq : LvsEqAt (lvlSvc hctx hD hX slot S) T cmp nn) (hCv : TriAt hctx hD hX slot S T (nm [99, 118]) Cv nn N) (hWn : WnAt (lvlSvc hctx hD hX slot S) T Sx nn N) (hIo : IoPAt (lvlSvc hctx hD hX slot S) T Iv nn N)
    (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [115, 101, 116, 97, 95, 114, 117, 108, 101]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun k => seta2 cmp (Cv k) (NM.L2.whnf2 (lvlOps slot) (Sx k.1) k.2) (Iv k) u v) fs r fs' ∧ x = bw r) s') X s := by
  obtain ⟨ru, hru, a1, t1, t2, ea⟩ := h.headRow hu
  unfold Fd; rw [Nm.F_seta_rule hctx]
  show wp (Nm.l_seta_rule C _ _) _ _ _
  dsimp only [Nm.l_seta_rule, Nm.s_seta_rule]
  have no : setaHead fs u = none ∨ (rowD fs v).kind = 5 → ∀ {s' : St σ}, s'.mem = s.mem → s'.ffi = s.ffi →
      ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' _ => Runs (fun k => seta2 cmp (Cv k) (NM.L2.whnf2 (lvlOps slot) (Sx k.1) k.2) (Iv k) u v) fs r fs' ∧ (0 : W) = bw r) s' :=
    fun e _ e1 e2 => ⟨false, fs, _, _, ⟨runs_seta_no e, rfl⟩, (EStep.refl h).at e1 e2⟩
  refine wp_retS (wp_call ((head_of_wp (s := s.dec) h.dec hu).imp ?_ fun _ _ _ x => wp_throw x))
  rintro _ _ ⟨rfl, rfl⟩
  refine wp_ev (a := tagW ru) (by exact t1) (wp_ite (fun q => wp_pure (no (.inl ?_) rfl rfl)) fun q => ?_)
  · unfold setaHead; rw [NM.L2.rowD_of hru]; cases ru <;> first | rfl | exact absurd rfl q
  obtain ⟨c, ls, rfl⟩ := tagW_6 t2 (Decidable.not_not.mp q)
  obtain ⟨r1, -⟩ := h.vrow a1.1 hru rfl
  have r1 : ld32 C s.mem (I.V (headArgs2 fs u).1 <<< (5 : Nat)) = some (nw c) := r1
  obtain ⟨w, w1, qc⟩ := hT _ _ _ _ _ h.tab c t2.1
  have hq : setaHead fs u = if (fs.ct c).kind = 5 ∧ (argsD fs u).length = (fs.ct c).cnp + (fs.ct c).cnf then some (c, ls, argsD fs u) else none := by unfold setaHead; rw [NM.L2.rowD_of hru, ea]
  refine wp_ev (by exact r1) (wp_ev (by exact w1) (wp_ev (by exact qc.kind.1) (wp_ite (fun q => wp_pure (no (.inl ?_) rfl rfl)) fun q => wp_popS ?_)))
  · rw [hq]; exact ite_eq_right fun e => q (by rw [e.1]; rfl)
  have k5 : (fs.ct c).kind = 5 := (kW qc.kind.2 (by decide)).mp (Decidable.not_not.mp q)
  obtain ⟨m1, -, m2, -⟩ := qc.ctor k5
  obtain ⟨m3, m4⟩ := qc.ctnf k5
  refine wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ s'.clock ≤ N ∧ vs = [nw c, I.V (headArgs2 fs u).1, I.V u, I.V v] ∧ (argsD fs u).length = (fs.ct c).cnp + (fs.ct c).cnf) ?_ ?_
  · refine wp_call ((nargs_of_wp (s := s.dec.dec) h.dec.dec hu).imp ?_ fun _ _ _ x => wp_throw x)
    rintro _ _ ⟨rfl, rfl, hl⟩
    have e3 : (BitVec.ofNat 64 (argsD fs u).length = nw (fs.ct c).cnp + nw (fs.ct c).cnf) ↔ (argsD fs u).length = (fs.ct c).cnp + (fs.ct c).cnf := by
      rw [show nw (fs.ct c).cnp + nw (fs.ct c).cnf = nw ((fs.ct c).cnp + (fs.ct c).cnf) from (BitVec.ofNat_add _ _).symm]
      refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
      have := congrArg BitVec.toNat e
      simp only [nw, BitVec.toNat_ofNat] at this; omega
    refine wp_ev (by exact w1) (wp_ev (by exact m2) (wp_ev (by exact w1) (wp_ev (by exact m4) (wp_ite (fun q => wp_pure (no (.inl ?_) rfl rfl)) fun q => wp_pure ⟨rfl, rfl, Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hN), rfl, e3.mp (Decidable.not_not.mp q)⟩))))
    rw [hq]; exact ite_eq_right fun e => q (e3.mpr e.2)
  rintro _ s1 ⟨e1, e2, c1, rfl, hl⟩
  have hh : setaHead fs u = some (c, ls, argsD fs u) := by rw [hq]; exact ite_eq_left ⟨k5, hl⟩
  have st1 := (EStep.refl h).at (s' := s1) e1 e2
  obtain ⟨rv, hrv⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨t3, t4⟩ := st1.pre.vtag hv.1 hrv
  have k8 : tagW rv = 8 ↔ (rowD fs v).kind = 5 := by rw [NM.L2.rowD_of hrv]; exact (tagW_kind t4).1
  refine wp_ev (a := tagW rv) (by exact t3) (wp_ite (fun q => wp_pure (no (.inr (k8.mp q)) e1 e2)) fun q => ?_)
  have h5 : (rowD fs v).kind ≠ 5 := fun e => q (k8.mpr e)
  -- the type
  refine wp_callC (N := N) c1 (fun hl => hIo ty b s1.dec I fs v hl st1.pre.dec hv) ?_
  rintro _ s2 c2 ⟨tb, fs2, I2, ty2, ⟨b1, b2, rfl⟩, st2⟩
  have st2 := st1.trans (st2 : EStep (lvlSvc hctx hD hX slot S) T nn ty b s1.mem s1.ffi I fs ty2 s2 I2 fs2)
  obtain ⟨rt, hrt⟩ := NM.L2.get_of_lt b2.2
  obtain ⟨t5, t6⟩ := st2.pre.vtag b2.1 hrt
  have k9 : tagW rt = 9 ↔ (rowD fs2 tb).kind = 6 := by rw [NM.L2.rowD_of hrt]; exact (tagW_sp t6).2
  refine wp_ev (a := tagW rt) (by exact t5) (wp_ite (fun q => wp_pure ⟨false, fs2, I2, ty2, ⟨runs_seta_pi hh h5 b1 (k9.mp q), rfl⟩, st2⟩) fun q9 => wp_ite (fun q => absurd q (tagW_ne10 t6)) fun _ => wp_popS ?_)
  have h6 : (rowD fs2 tb).kind ≠ 6 := fun e => q9 (k9.mpr e)
  refine wp_seqI (fun vs s' => s2 = s' ∧ vs = [tagW rt, I2.V tb, nw c, I.V (headArgs2 fs u).1, I.V u, I.V v]) ?_ ?_
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    -- a thunk stands at an application or a `let`
    have : rt.kind = 9 := (tagW_kind t6).2.1.mp q
    cases rt with
    | thunk n f =>
      obtain ⟨⟨e, he, hal⟩, -⟩ := st2.pre.wf.rows _ _ hrt
      obtain ⟨r2, -⟩ := st2.pre.vrow b2.1 hrt rfl
      have hnr := st2.pre.nrow he
      have : ∃ g, ld8 C s2.mem (I2.N n <<< (4 : Nat) + 12) = some g ∧ (g = 4 ∨ g = 7) := by
        cases hr : e.row with
        | app a b c => rw [hr] at hnr; exact ⟨4, hnr.1, .inl rfl⟩
        | letE a b c => rw [hr] at hnr; exact ⟨7, hnr.1, .inr rfl⟩
        | _ => rw [hr] at hal; exact absurd hal Bool.false_ne_true
      obtain ⟨g, g1, g2⟩ := this
      refine wp_ev (by exact r2) (wp_ev (by exact g1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd ?_ q))
      rcases g2 with rfl | rfl <;> rfl
    | _ => exact absurd this (by simp only [VRec.kind]; first | decide | (have := t6.1; have := t6.2.1; omega))
  rintro _ _ ⟨rfl, rfl⟩
  -- its normal form
  show wp ((Fd C Nm.prog _ [I2.V tb]).call _ _) _ _ _
  rw [Fd_whnf hctx]
  refine wp_callC (N := N) c2 (fun hl => hWn ty2 b s2.dec I2 fs2 tb hl st2.pre.dec b2) ?_
  rintro _ s3 c3 ⟨wt, fs3, I3, ty3, ⟨b3, b4, rfl⟩, st3⟩
  have st3 := st2.trans (st3 : EStep (lvlSvc hctx hD hX slot S) T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3)
  obtain ⟨g1, g2⟩ := headArgs_le st3.le hu
  refine wp_popS ?_
  show wp ((Fd C Nm.prog _ [I.V u, I.V v, I3.V wt]).call _ _) _ _ _
  rw [← st3.ext.V u hu.2, ← st3.ext.V v hv.2]
  refine wp_callC (N := N) c3 (fun _ => seta_with_wp (s := s3.dec) (Cv := Cv) hV hT hM hEq hCv (Nat.le_trans (Nat.sub_le _ _) c3) st3.pre.dec (vokUp st3.le hu) (vokUp st3.le hv) b4 (c := c) (ls := ls)
    (by rw [g1]; exact st3.le.vals _ _ hru) (by rw [st3.le.ct]; exact k5) (by rw [g2, st3.le.ct]; exact hl)) ?_
  rintro _ s4 c4 ⟨r, fs4, I4, ty4, ⟨b5, rfl⟩, st4⟩
  rw [g2] at b5
  exact wp_pure ⟨r, fs4, I4, ty4, ⟨runs_seta hh h5 b1 h6 b3 b5, rfl⟩, st3.trans st4⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cargs_wp
#print axioms ConPanqueque.Lift.Stores.eargs_wp
#print axioms ConPanqueque.Lift.Stores.seta_with_wp
#print axioms ConPanqueque.Lift.Stores.seta_rule_wp
