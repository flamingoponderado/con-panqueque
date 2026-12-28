import ConPanqueque.Lift.Trial.Whnf

/-!
# Trial: one unfolding (`unfold`)

The columns `VUNF` and `VRED`, the evaluation of the stored value and the application to the arguments.  The instance and the
root frame are contracts (`InstAt`, `RootAt`), and so is the row of a definition (`DefRd`).

**`EPre.setBurn`**: a write of the budget cell (`G_FUEL`) is the model's change of `burn`; `runs_round_*`, `runs_spent`, `runs_withBurn`, `runs_attempt_*` are the model's side.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps InstOps Atoms VRec NEnt K VOK rowD applyAll2 whnfCore2 whnf2 setT Sub)

variable {σ : Type}

/-! ### The columns `red` and `unf`, and the budget -/

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

theorem assoc_cons {x r k : Nat} {l : List (Nat × Nat)} : NM.assoc k ((x, r) :: l) = if k = x then some r else NM.assoc k l := by
  rw [NM.assoc]
  by_cases q : x = k
  · rw [ite_eq_left (by simpa using q), ite_eq_left q.symm]
  · rw [ite_eq_right (by simpa using q), ite_eq_right fun e => q e.symm]

theorem EPre.vlt (h : EPre L T nn ty b s I fs) {r : Nat} (hr : VOK fs r) : (I.V r).toNat < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  exact hMa.V_lt hr.1 hr.2

/-- What a column other than `wcc` and `w` holds is read. -/
theorem EPre.colRd (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) (c : Nat) : rowW C s.mem (I.V v) c = some (ty.col c v) := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  exact hMa.col.rd v hv.1 hv.2 c

/-- **One word of column `c`** (`red` 4 or `unf` 0) and one entry of its table. -/
theorem EPre.putC (hV : EnvN L) (h : EPre L T nn ty b s I fs) {c x r : Nat} (hc : c ≤ 5) (hx : VOK fs x) (hr : VOK fs r) (f : NM.L2.Tabs → NM.L2.Tabs)
    (hrt : restT (f fs.c.t) = restT fs.c.t) (gr : GhRest fs ty (ty.put c x (I.V r)))
    (hcol : ∀ m', m' GFUEL = s.mem GFUEL → Cols C (ty.put c x (I.V r)) m' I (setT f fs)) (e1 : (f fs.c.t).wcc = fs.c.t.wcc) (e2 : (f fs.c.t).w = fs.c.t.w)
    (hd : ∀ p ∈ (f fs.c.t).dom, p ∈ fs.c.t.dom ∨ NM.L2.DomRow fs p.1 p.2 := by exact fun _ h => .inl h) :
    ∃ m', st32 C s.mem (colA c (I.V x)) (I.V r) = some m' ∧ EStep L T nn ty b s.mem s.ffi I fs (ty.put c x (I.V r)) { s with mem := m' } I (setT f fs) := by
  obtain ⟨cells, hp, hT⟩ := h.far
  obtain ⟨S, F, hMa⟩ := hp.evm.mach
  obtain ⟨m', u1, -, u3⟩ := hMa.putCol hc hx.1 hx.2 (h.vlt hr)
  obtain ⟨-, a2, a3, a4⟩ := hMa.st.aux hx.1 hx.2
  have hn := colA_nat (i := I.V x) (by omega) c
  have r3 := align8_toNat (colA c (I.V x))
  have eF : GFUEL.toNat = 68719477800 := rfl
  have hne : ∀ a, ¬ MemoA a → m' a = s.mem a := fun a ha => u3 a fun q => ha (by rw [q]; unfold MemoA; omega)
  refine ⟨m', u1, h.tabs hV f (fun S F cells q => ?_) hne ⟨rfl, rfl⟩ gr hrt (fun k r q => by rw [e1]; exact q) (fun k r q => by rw [e2]; exact q)
    (hcol m' (u3 _ (ne_of_toNat (by omega)))) hd⟩
  obtain ⟨m2, f1, f2, -⟩ := q.putCol hc hx.1 hx.2 (h.vlt hr)
  obtain rfl := Option.some.inj (f1.symm.trans u1)
  exact f2

theorem fuel_congr {m m' : W → W} {w : W} (e : m' GFUEL = m GFUEL) (h : ld64 C m GFUEL = some w) : ld64 C m' GFUEL = some w := by
  rw [ld64] at h ⊢; rw [e]; exact h

theorem EPre.putRed (hV : EnvN L) (h : EPre L T nn ty b s I fs) {x r : Nat} (hx : VOK fs x) (hr : VOK fs r) :
    ∃ m', st32 C s.mem (I.V x <<< (4 : Nat) + 12) (I.V r) = some m' ∧
      EStep L T nn ty b s.mem s.ffi I fs (ty.put 4 x (I.V r)) { s with mem := m' } I (setT (fun t => { t with red := (x, r) :: t.red }) fs) := by
  have hCo := h.cols
  have oth : ∀ c v, c ≠ 4 → (ty.put 4 x (I.V r)).col c v = ty.col c v := fun c v q => ite_eq_right fun e => q e.1
  refine h.putC hV (c := 4) (by decide) hx hr (fun t => { t with red := (x, r) :: t.red }) rfl
    ⟨rfl, fun c v _ _ _ q => oth c v q, fun v _ _ _ _ => oth 1 v (by decide), fun v _ _ _ => oth 2 v (by decide)⟩ (fun m' hf => ?_) rfl rfl
  exact { hCo with
    zero := fun c v hv => by
      show (if c = 4 ∧ v = x then _ else _) = _
      rw [ite_eq_right fun e => absurd hx.2 (by rw [← e.2]; exact Nat.not_lt.mpr hv)]; exact hCo.zero c v hv
    wcc := fun v rr v0 h1 h2 => (oth 1 v (by decide)).trans (hCo.wcc v rr v0 h1 h2)
    dom := fun v n f h1 => (oth 1 v (by decide)).trans (hCo.dom v n f h1)
    w := fun v rr v0 h1 h2 => (oth 2 v (by decide)).trans (hCo.w v rr v0 h1 h2)
    unf := fun v h1 => (oth 0 v (by decide)).trans (hCo.unf v h1)
    red := fun v h1 => by
      show (if 4 = 4 ∧ v = x then _ else _) = optW I.V (NM.assoc v ((x, r) :: fs.c.t.red))
      rw [assoc_cons]
      by_cases q : v = x
      · rw [ite_eq_left ⟨rfl, q⟩, ite_eq_left q]; rfl
      · rw [ite_eq_right fun e => q e.2, ite_eq_right q]; exact hCo.red v h1
    rred := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hx, hr⟩
      · exact hCo.rred p hp
    fixC := fun k y hy => (hCo.fixC k y hy).imp id id
    fixW := fun k y hy => (hCo.fixW k y hy).imp id id
    burn := fuel_congr hf hCo.burn }

theorem EPre.putUnf (hV : EnvN L) (h : EPre L T nn ty b s I fs) {x r : Nat} (hx : VOK fs x) (hr : VOK fs r) :
    ∃ m', st32 C s.mem (I.V x <<< (5 : Nat) + 16) (I.V r) = some m' ∧
      EStep L T nn ty b s.mem s.ffi I fs (ty.put 0 x (I.V r)) { s with mem := m' } I (setT (fun t => { t with unf := (x, r) :: t.unf }) fs) := by
  have hCo := h.cols
  have oth : ∀ c v, c ≠ 0 → (ty.put 0 x (I.V r)).col c v = ty.col c v := fun c v q => ite_eq_right fun e => q e.1
  refine h.putC hV (c := 0) (by decide) hx hr (fun t => { t with unf := (x, r) :: t.unf }) rfl
    ⟨rfl, fun c v q _ _ _ => oth c v q, fun v _ _ _ _ => oth 1 v (by decide), fun v _ _ _ => oth 2 v (by decide)⟩ (fun m' hf => ?_) rfl rfl
  exact { hCo with
    zero := fun c v hv => by
      show (if c = 0 ∧ v = x then _ else _) = _
      rw [ite_eq_right fun e => absurd hx.2 (by rw [← e.2]; exact Nat.not_lt.mpr hv)]; exact hCo.zero c v hv
    wcc := fun v rr v0 h1 h2 => (oth 1 v (by decide)).trans (hCo.wcc v rr v0 h1 h2)
    dom := fun v n f h1 => (oth 1 v (by decide)).trans (hCo.dom v n f h1)
    w := fun v rr v0 h1 h2 => (oth 2 v (by decide)).trans (hCo.w v rr v0 h1 h2)
    red := fun v h1 => (oth 4 v (by decide)).trans (hCo.red v h1)
    unf := fun v h1 => by
      show (if 0 = 0 ∧ v = x then _ else _) = optW I.V (NM.assoc v ((x, r) :: fs.c.t.unf))
      rw [assoc_cons]
      by_cases q : v = x
      · rw [ite_eq_left ⟨rfl, q⟩, ite_eq_left q]; rfl
      · rw [ite_eq_right fun e => q e.2, ite_eq_right q]; exact hCo.unf v h1
    runf := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hx, hr⟩
      · exact hCo.runf p hp
    fixC := fun k y hy => (hCo.fixC k y hy).imp id id
    fixW := fun k y hy => (hCo.fixW k y hy).imp id id
    burn := fuel_congr hf hCo.burn }

/-- The empty budget: the program throws, and this must be an allowed end. -/
def ProbeOk (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State), EPre L T nn ty b s I fs → fs.c.t.burn = some 0 →
    X (nm [69, 114, 114]) 11 s

/-- **The budget cell is written.** -/
theorem EPre.setBurn (hV : EnvN L) (h : EPre L T nn ty b s I fs) (w : Option Nat) (hw : ∀ k, w = some k → k < 2 ^ 63) :
    st64 C s.mem GFUEL (burnW w) = some (upd1 s.mem GFUEL (burnW w)) ∧
      EStep L T nn ty b s.mem s.ffi I fs ty { s with mem := upd1 s.mem GFUEL (burnW w) } I (setT (fun t => { t with burn := w }) fs) := by
  have hCo := h.cols
  have hd : C.dom GFUEL = true := by
    have := hCo.burn; rw [ld64] at this; split at this
    · assumption
    · exact nomatch this
  have eF : GFUEL.toNat = 68719477800 := rfl
  refine ⟨(st64_upd1 C s.mem GFUEL _).trans (ite_eq_left hd), ?_⟩
  have hne : ∀ a, a ≠ GFUEL → upd1 s.mem GFUEL (burnW w) a = s.mem a := fun a q => upd1_ne _ _ q
  refine h.tabs hV (fun t => { t with burn := w }) (fun S F cells hM => ?_) (fun a ha => hne a fun e => ha (.inr (.inr e))) ⟨rfl, rfl⟩ (.refl _ _) rfl
    (fun _ _ q => q) (fun _ _ q => q) { hCo with
      fixC := fun k y hy => (hCo.fixC k y hy).imp id id
      fixW := fun k y hy => (hCo.fixW k y hy).imp id id
      burn := by
        show ld64 C (upd1 s.mem GFUEL (burnW w)) GFUEL = some (burnW w)
        rw [ld64, ite_eq_left hd, upd1_self]
      burnLt := hw }
  exact hM.own_same fun a ha => hne a fun e => by
    rcases ha with ha | ha
    · have := ha.cases; rw [e, eF] at this; omega
    · unfold AreaFC at ha; rw [e, eF] at ha; omega

/-- What the word of a budget says. -/
theorem burnW_zero {w : Option Nat} (hw : ∀ k, w = some k → k < 2 ^ 63) : burnW w = 0 ↔ w = some 0 := by
  cases w with
  | none => exact ⟨fun q => absurd q (by decide), fun q => nomatch q⟩
  | some k =>
    have := hw k rfl
    constructor
    · intro q
      have q := congrArg BitVec.toNat (show BitVec.ofNat 64 k = 0 from q)
      rw [BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl] at q
      rw [show k = 0 by omega]
    · intro q; cases q; rfl
theorem burnW_none {w : Option Nat} (hw : ∀ k, w = some k → k < 2 ^ 63) : burnW w = 18446744073709551615 ↔ w = none := by
  cases w with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some k =>
    have := hw k rfl
    refine ⟨fun q => ?_, fun q => nomatch q⟩
    have q := congrArg BitVec.toNat (show BitVec.ofNat 64 k = 18446744073709551615 from q)
    rw [BitVec.toNat_ofNat, show (18446744073709551615 : W).toNat = 18446744073709551615 from rfl] at q; omega
theorem burnW_pred {j : Nat} (h : j + 1 < 2 ^ 63) : burnW (some (j + 1)) - 1 = burnW (some j) := BitVec.eq_of_toNat_eq (by
  show (BitVec.ofNat 64 (j + 1) - 1).toNat = (BitVec.ofNat 64 j).toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega)

end

/-! ### The model's side -/

section
variable {α : Type} {fs fs' : NM.L2.State} {c : Nat × Nat → K α} {r : α}
theorem runs_round_none (h : fs.c.t.burn = none) : Runs (fun _ => NM.L2.round2) fs true fs := ⟨0, [], fun _ _ _ => by show NM.L2.round2 fs = _; unfold NM.L2.round2; rw [h]⟩
theorem runs_round_zero (h : fs.c.t.burn = some 0) : Runs (fun _ => NM.L2.round2) fs false fs := ⟨0, [], fun _ _ _ => by show NM.L2.round2 fs = _; unfold NM.L2.round2; rw [h]⟩
theorem runs_round_succ {j : Nat} (h : fs.c.t.burn = some (j + 1)) : Runs (fun _ => NM.L2.round2) fs true (setT (fun t => { t with burn := some j }) fs) :=
  ⟨0, [], fun _ _ _ => by show NM.L2.round2 fs = _; unfold NM.L2.round2; rw [h]⟩
theorem runs_spent (fs : NM.L2.State) : Runs (fun _ => NM.L2.spent2) fs (decide (fs.c.t.burn = some 0)) fs := ⟨0, [], fun _ _ _ => rfl⟩
theorem runs_withBurn {w : Option Nat} (h : Runs c (setT (fun t => { t with burn := w }) fs) r fs') :
    Runs (fun i => NM.L2.withBurn2 w (c i)) fs r (setT (fun t => { t with burn := fs.c.t.burn }) fs') := by
  obtain ⟨N, seg, h⟩ := h
  refine ⟨N, seg, fun i h1 h2 => ?_⟩
  show NM.L2.withBurn2 w (c i) fs = _
  unfold NM.L2.withBurn2; rw [h i h1 h2]
theorem runs_attempt_none {c : Nat × Nat → K Bool} {r : Bool} (hb : fs.c.t.burn = none) (h : Runs c (setT (fun t => { t with burn := some NM.attemptRounds }) fs) r fs') :
    Runs (fun i => NM.L2.attempt2 (c i)) fs r (setT (fun t => { t with burn := none }) fs') := by
  have q := runs_withBurn h
  rw [hb] at q
  exact q.eq fun i => by unfold NM.L2.attempt2; rw [hb]
theorem runs_attempt_some {c : Nat × Nat → K Bool} {r : Bool} (hb : fs.c.t.burn ≠ none) (h : Runs c fs r fs') : Runs (fun i => NM.L2.attempt2 (c i)) fs r fs' :=
  h.eq fun i => by
    unfold NM.L2.attempt2
    cases e : fs.c.t.burn with
    | none => exact absurd e hb
    | some _ => rfl
theorem runs_outside_none {c : Nat × Nat → K Bool} {r : Bool} (hb : fs.c.t.burn = none) (h : Runs c fs r fs') : Runs (fun i => NM.L2.outside2 (c i)) fs r fs' :=
  h.eq fun i => by unfold NM.L2.outside2; rw [hb]
theorem runs_outside_some {c : Nat × Nat → K Bool} (hb : fs.c.t.burn ≠ none) : Runs (fun i => NM.L2.outside2 (c i)) fs false fs := ⟨0, [], fun i _ _ => by
  show NM.L2.outside2 (c i) fs = _
  unfold NM.L2.outside2
  cases e : fs.c.t.burn with
  | none => exact absurd e hb
  | some _ => rfl⟩
/-- An attempt that calls nothing. -/
theorem runs_attempt_id {c : Nat × Nat → K Bool} {r : Bool} (h : ∀ w, Runs c (setT (fun t => { t with burn := w }) fs) r (setT (fun t => { t with burn := w }) fs)) : Runs (fun i => NM.L2.attempt2 (c i)) fs r fs := by
  by_cases hb : fs.c.t.burn = none
  · have q := runs_attempt_none hb (h _)
    have e : setT (fun t => { t with burn := none }) (setT (fun t => { t with burn := some NM.attemptRounds }) fs) = fs := by
      show { fs with c := { fs.c with t := { fs.c.t with burn := none } } } = fs
      rw [← hb]
    rwa [e] at q
  · exact runs_attempt_some hb (h fs.c.t.burn)
end

section
variable {ops : AtomOps} {io : InstOps} {Sx : Nat → NM.L2.Steps} {fs fs1 fs2 fs3 : NM.L2.State} {v r : Nat}

theorem runs_unf_no (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (h : NM.L2.unfRow fs (rowD fs (NM.L2.headArgs2 fs v).1) = false) : Runs (unfR ops Sx v) fs none fs := by
  refine ⟨0, [], fun i _ _ => ?_⟩
  unfold unfR
  rw [hSu]; unfold NM.L2.unf2
  rw [read_bind, h]; rfl

/-- The case of an unfoldable head, after the test. -/
theorem runs_unf_yes (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (h : NM.L2.unfRow fs (rowD fs (NM.L2.headArgs2 fs v).1) = true)
    (hr : Runs (fun i => NM.L2.memo2 (NM.L2.getRed2 v) (NM.L2.putRed2 v)
        ((Sx i.1).delta v >>= fun p => applyAll2 ops (Sx i.1) i.2 p.1 p.2)) fs r fs1) : Runs (unfR ops Sx v) fs (some r) fs1 := by
  refine (hr.bind (g := fun _ e => (Pure.pure (some e) : K (Option Nat))) (Runs.pure _ _)).eq fun i => ?_
  unfold unfR
  rw [hSu]; unfold NM.L2.unf2
  rw [read_bind, h]

theorem runs_unf_memo (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (h : NM.L2.unfRow fs (rowD fs (NM.L2.headArgs2 fs v).1) = true)
    (ha : NM.assoc v fs.c.t.red = some r) : Runs (unfR ops Sx v) fs (some r) fs := by
  refine runs_unf_yes hSu h ⟨0, [], fun i _ _ => ?_⟩
  show NM.L2.memo2 _ _ _ fs = _
  unfold NM.L2.memo2 NM.L2.getRed2
  rw [read_bind, ha]; rfl

theorem runs_unf_new (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (h : NM.L2.unfRow fs (rowD fs (NM.L2.headArgs2 fs v).1) = true)
    (ha : NM.assoc v fs.c.t.red = none) {p : Nat × List Nat}
    (h2 : Runs (fun i => (Sx i.1).delta v) fs p fs2) (h3 : Runs (fun i => applyAll2 ops (Sx i.1) i.2 p.1 p.2) fs2 r fs3) :
    Runs (unfR ops Sx v) fs (some r) (setT (fun t => { t with red := (v, r) :: t.red }) fs3) := by
  have q : Runs (fun _ => NM.L2.putRed2 v r >>= fun _ => (Pure.pure r : K Nat)) fs3 r (setT (fun t => { t with red := (v, r) :: t.red }) fs3) :=
    Runs.bind (a := ()) (g := fun _ _ => (Pure.pure r : K Nat)) ⟨0, [NM.L2.absOrg fs3], fun _ _ _ => rfl⟩ (Runs.pure _ _)
  refine runs_unf_yes hSu h (Runs.eq ((h2.bind (g := fun i p => applyAll2 ops (Sx i.1) i.2 p.1 p.2) h3).bind (g := fun _ r => NM.L2.putRed2 v r >>= fun _ => (Pure.pure r : K Nat)) q) fun i => ?_)
  unfold NM.L2.memo2 NM.L2.getRed2
  rw [read_bind, ha]

theorem runs_delta_memo {hd c ls body : Nat} {as : List Nat} (hh : NM.L2.headArgs2 fs v = (hd, as)) (hr : rowD fs hd = .const c ls)
    (ha : NM.assoc hd fs.c.t.unf = some body) : Runs (fun i => NM.L2.delta2 ops io i.1 v) fs (body, as) fs := by
  refine Runs.eq (k := fun _ => NM.L2.K.snap >>= fun _ => (Pure.pure (body, as) : K _)) (Runs.bind (g := fun _ _ => (Pure.pure (body, as) : K _)) (runs_snap fs) (Runs.pure _ _)) fun i => ?_
  unfold NM.L2.delta2
  rw [read_bind]
  simp only [hh, hr, ha]

theorem runs_delta_new {hd c ls body f : Nat} {as : List Nat} (hh : NM.L2.headArgs2 fs v = (hd, as)) (hr : rowD fs hd = .const c ls)
    (ha : NM.assoc hd fs.c.t.unf = none) (h1 : NM.L2.rootFrame io (fs.ct c).lps ls fs = .ok (f, fs1))
    (h2 : Evals ops true (fs.ct c).val f fs1 body fs2) :
    Runs (fun i => NM.L2.delta2 ops io i.1 v) fs (body, as) (setT (fun t => { t with unf := (hd, body) :: t.unf }) fs2) := by
  refine Runs.eq (k := fun i => NM.L2.K.lift (NM.L2.rootFrame io (fs.ct c).lps ls) >>= fun fr => NM.L2.K.hook (NM.L2.eval ops true i.1 (fs.ct c).val fr) >>= fun body =>
    NM.L2.putUnf2 hd body >>= fun _ => (Pure.pure (body, as) : K _)) ?_ fun i => ?_
  · refine Runs.bind (a := f) (fs1 := fs1) (g := fun i fr => NM.L2.K.hook (NM.L2.eval ops true i.1 (fs.ct c).val fr) >>= fun body =>
      NM.L2.putUnf2 hd body >>= fun _ => (Pure.pure (body, as) : K _)) ⟨0, [], fun _ _ _ => ?_⟩ ?_
    · show NM.L2.K.lift _ _ = _
      unfold NM.L2.K.lift; rw [h1]
    · refine Runs.bind (g := fun _ body => NM.L2.putUnf2 hd body >>= fun _ => (Pure.pure (body, as) : K _)) (runs_hook (k := fun k => NM.L2.eval ops true k (fs.ct c).val f) h2.choose_spec) ?_
      exact Runs.bind (a := ()) (g := fun _ _ => (Pure.pure (body, as) : K _)) ⟨0, [], fun _ _ _ => rfl⟩ (Runs.pure _ _)
  · unfold NM.L2.delta2
    rw [read_bind]
    simp only [hh, hr, ha]
end

/-! ### The instance and the root frame -/

section
variable {C : Ctx} {ops : AtomOps} {io : InstOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **`inst_mk`** at a list `p` of level parameters and a level list; `IP` is what it needs of them. -/
def InstAt (L : LvlSvc σ C ops X) (io : InstOps) (IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop) : Prop :=
  ∀ (s : St σ) (a : Atoms) (p ls : Nat) (ps : List ConLeche.Name), L.Rep s.mem a → IP s.mem a p ps ls → DropOk s.ffi relName →
    wp (Nm.l_inst_mk C (nw p) (nw ls)) (fun x s' => SameF s.ffi s'.ffi ∧ ∃ i a', io.instMk a ps ls = .ok (i, a') ∧ x = nw i ∧ i < 2 ^ 32 ∧
      L.Rep s'.mem a' ∧ ∀ q, ¬ L.A q → s'.mem q = s.mem q) X s

/-- **The row of a definition.** -/
def DefRd (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (IP : (W → W) → Atoms → Nat → List ConLeche.Name → Nat → Prop) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (c : Nat), EPre L T nn ty b s I fs → c < 2 ^ 27 → (fs.ct c).kind = 2 →
    ∃ w p, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 16) = some (nw (fs.ct c).nlps) ∧
      (fs.ct c).nlps < 2 ^ 32 ∧ ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 12) = some (nw p) ∧
      ld32 C s.mem (94489280512 + w <<< (7 : Nat) + 8) = some (I.N (fs.ct c).val) ∧ (fs.ct c).val < nn ∧
      ∀ ls, ls < fs.atoms.nls → (fs.ct c).nlps = (fs.atoms.lvls ls).length → IP s.mem fs.atoms p (fs.ct c).lps ls

/-- After `inst_mk`, the engine's invariant holds with the new atoms. -/
theorem inst_eng (hio : io.OK) (hV : EnvN L) (hIn : InstAt L io IP) (h : EPre L T nn ty b s I fs) {p ls : Nat} {ps : List ConLeche.Name}
    (hls : ls < fs.atoms.nls) (hp : IP s.mem fs.atoms p ps ls) :
    wp (Nm.l_inst_mk C (nw p) (nw ls)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun i fs' I' => I' = I ∧ x = nw i ∧ i < 2 ^ 32 ∧ i < fs'.atoms.nin ∧ ∃ a', io.instMk fs.atoms ps ls = .ok (i, a') ∧ fs' = { fs with atoms := a' }) s') X s := by
  obtain ⟨⟨cells, hq, hT⟩, hCo, hJ⟩ := h
  refine (hIn s fs.atoms p ls ps hq.evm.lvl hp hq.evm.hint).imp ?_ fun _ _ _ x => x
  rintro x s' ⟨e1, i, a', e2, e3, e4, e5, e6⟩
  obtain ⟨x1, x2, -, -⟩ := hio.instMk _ _ _ _ _ hls e2
  have hG : ¬ L.A GSS := fun q => L.sep _ q (by simp)
  have hAT : ∀ q, AreaT q → ¬ L.A q := fun q hq c => L.sep _ c (by simp [hq])
  obtain ⟨g1, g2⟩ := hq.evm.lvlStep e1 e5 ((e6 _ hG).trans hq.evm.ss) (Keep.of_out (by have := hq.top.hi; have hs2 : SSE = 148176367616 := rfl; omega) fun a ha => e6 a (hAT a ha))
    fun a a1 _ _ => e6 a a1
  obtain ⟨l1, l2⟩ := hq.wf.setAtoms x1
  refine Res.eng hV hCo hJ hq.evc hq.top hq.evm.far hT
    ⟨e1, i, { fs with atoms := a' }, I, ⟨rfl, e3, e4, x2, a', e2, rfl⟩, IdExt.refl _ _, rfl, Grow.of_eq rfl rfl, g1, g2⟩ ?_
  rintro v fs' I' ⟨-, -, -, -, a2, q1, rfl⟩
  obtain ⟨rfl⟩ : a2 = a' := (Prod.mk.inj (Except.ok.inj (q1.symm.trans e2))).2
  exact ⟨l1, l2, hq.cok.mono hq.wf l1 rfl, rfl⟩

/-- **`fr_root`** is `internF` of the frame without bindings. -/
theorem fr_root_wp (hV : EnvN L) (h : EPre L T nn ty b s I fs) {i : Nat} (hi : i < 2 ^ 32) (hin : i < fs.atoms.nin) :
    wp (Nm.l_fr_root C (nw i)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun f fs' I' => NM.L2.internF ⟨i, []⟩ fs = .ok (f, fs') ∧ x = I'.F f ∧ fs'.frames[f]? = some ⟨i, []⟩) s') X s := by
  obtain ⟨⟨cells, hq, hT⟩, hCo, hJ⟩ := h
  obtain ⟨S, F, hM⟩ := hq.evm.mach
  have hW : NM.L2.FRep cells ⟨i, 0, 0, []⟩ ⟨i, []⟩ := ⟨rfl, rfl, rfl, hM.st.ff.far.pos, rfl⟩
  dsimp only [Nm.l_fr_root, Nm.s_fr_root]
  have hpre : nw i <<< (32 : Nat) * 11400714819323198485 = (fkey I ⟨i, 0, 0, []⟩).pre := by
    show _ = ((0 : W) ^^^ nw i <<< (32 : Nat) ^^^ 0) * 11400714819323198485
    simp only [show (0 : W) = 0#64 from rfl, BitVec.zero_xor, BitVec.xor_zero]
  have n1 := hM.st.fra.n1
  have n0 := chain_le hM.st.fra.chain
  have f0 : F0.toNat = 2147483648 := rfl
  have hn : (BitVec.ofNat 64 F.n).toNat = F.n := by rw [BitVec.toNat_ofNat]; omega
  have r8 : (rowF (BitVec.ofNat 64 F.n)).toNat = 8 * F.n := by rw [rowF_toNat (by omega), hn]
  have r9 : (rowF (BitVec.ofNat 64 F.n) + 36).toNat = 8 * F.n + 36 := by rw [← r8]; exact addK _ 36 (by omega)
  refine wp_retS ?_
  rw [hpre]
  refine wp_call ((fr_commit_mach (s := s.dec) (g := fun _ => 0) (fd := 0) (fun s => hq.evc.hX _ s) hM hW ⟨NM.L2.NoTrail.nil, (fun _ hx => nomatch hx), hi⟩ ⟨by omega, by show _ + 4 * 0 < _; omega, fun _ _ hx => nomatch hx⟩
    (fun q => absurd rfl q) (fun _ hx => nomatch hx) hq.evm.hint.hint).imp ?_ fun _ _ _ x => wp_throw x)
  rintro x s' ⟨e1, f, fs', I', F', e2, e3, e4, e5, e6, e7⟩
  obtain ⟨g1, g2⟩ := internF_grow e2
  obtain ⟨n1, n2⟩ := internF_all e2
  have n3 := NM.L2.internF_c e2
  obtain ⟨l1, l2, l3, -⟩ := NM.L2.internF_spec hq.wf hin (fun _ (hx : _ ∈ ([] : List Nat)) => nomatch hx) NM.L2.NoTrail.nil e2
  obtain ⟨q1, q2⟩ := hq.evm.step hq.top ⟨S, F', e6⟩ e4 g1 n1 n2 (by rw [n3]) (by rw [n3]) (hq.evm.frc.frame e4 g1 fun a ha => e7 a fun q => by
    have := q.cases; unfold AreaC at ha; omega) e1 fun a a1 _ => e7 a a1
  refine wp_pure (Res.eng hV hCo hJ hq.evc hq.top hq.evm.far hT ⟨e1, f, fs', I', ⟨e2, e3, g2⟩, e4, n1, g1, q1, q2⟩ ?_)
  rintro v fs2 I2 ⟨r1, -, -⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (e2.symm.trans r1))
  exact ⟨l1, l2, hq.cok.mono hq.wf l1 n3, by rw [n3]⟩

/-! ### `unfold` -/

variable {Sx : Nat → NM.L2.Steps}

theorem tagW_const {nv nf : Nat} {r : VRec} (h : Rng nv nf nn r) (q : tagW r = 6) : ∃ c ls, r = .const c ls := by
  cases r with
  | const c ls => exact ⟨c, ls, rfl⟩
  | lit k x =>
    have h2 := h.2.1
    have q := congrArg BitVec.toNat (show nw k = 6 from q)
    rw [nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at q; omega
  | _ => exact absurd q (by simp only [tagW]; decide)

/-- The head and the arguments of a value, as the program reads them. -/
theorem EPre.headArgs (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : ∃ hd t, NM.L2.headArgs2 fs v = (hd, argsD fs v) ∧ VOK fs hd ∧
    ld8 C s.mem (I.V v <<< (5 : Nat) + 20) = some t ∧ ((t = 11 ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 8) = some (I.V hd)) ∨ (t ≠ 11 ∧ hd = v)) := by
  obtain ⟨r, t, hr, ht, -, -, k11, -⟩ := h.tag hv
  have hw := h.wf.rows v r hr
  unfold NM.L2.headArgs2 argsD
  rw [NM.L2.rowD_of hr, hr]
  cases r with
  | app hd as =>
    obtain ⟨⟨hhd, -⟩, -, -⟩ := hw
    exact ⟨hd, t, rfl, ⟨hhd.1, Nat.lt_trans hhd.2 hv.2⟩, ht, .inl ⟨k11.mpr rfl, h.vhead hv.1 hr⟩⟩
  | _ => exact ⟨v, t, rfl, hv, ht, .inr ⟨fun q => absurd (k11.mp q) (by simp [VRec.kind]), rfl⟩⟩

theorem headArgs_le {fs fs' : NM.L2.State} (hle : fs.Le fs') {v : Nat} (hv : VOK fs v) : NM.L2.headArgs2 fs' v = NM.L2.headArgs2 fs v ∧ argsD fs' v = argsD fs v := by
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  constructor
  · unfold NM.L2.headArgs2; rw [NM.L2.rowD_le hle hv.2]
  · unfold argsD; rw [hr, hle.vals v _ hr]

set_option maxHeartbeats 2000000 in
/-- **`unfold`** is the model's δ step. -/
theorem unfold_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (hSd : ∀ k, (Sx k).delta = NM.L2.delta2 ops io k)
    (hB : ProbeOk L T nn) (hCt : CtRd L T nn) (hDf : DefRd L T nn IP) (hIn : InstAt L io IP)
    {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_unfold C (I.V v)) (OptRes L T nn ty b s I fs (unfR ops Sx v)) X s := by
  obtain ⟨hd, t, hh, hhd, ht, hw⟩ := h.headArgs hv
  have hr : fs.vals[hd]? = some (fs.vals[hd]'hhd.2) := Array.getElem?_eq_getElem hhd.2
  generalize fs.vals[hd]'hhd.2 = rh at hr
  obtain ⟨th, rngh⟩ := h.vtag hhd.1 hr
  have none_ : NM.L2.unfRow fs rh = false → OptRes L T nn ty b s I fs (unfR ops Sx v) 0 s := fun q =>
    ⟨none, fs, I, ty, ⟨runs_unf_no hSu (by rw [hh, NM.L2.rowD_of hr]; exact q), (fun _ e => nomatch e), rfl⟩, EStep.refl h⟩
  dsimp only [Nm.l_unfold, Nm.s_unfold]
  refine wp_ev (a := t) (by exact ht) (wp_retS (wp_seqI (fun vs s' => s = s' ∧ vs = [I.V hd, I.V v]) ?_ ?_))
  · rcases hw with ⟨q, hw⟩ | ⟨q, rfl⟩
    · exact wp_ite (fun _ => wp_ev (a := I.V hd) (by exact hw) (wp_pure ⟨rfl, rfl⟩)) fun e => absurd q e
    · exact wp_ite (fun e => absurd e q) fun _ => wp_pure ⟨rfl, rfl⟩
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_ev (a := tagW rh) (by exact th) (wp_ite (fun q => wp_pure (none_ (by
    cases rh with
    | const c ls => exact absurd rfl q
    | _ => rfl))) fun q => ?_)
  obtain ⟨c, ls, rfl⟩ := tagW_const rngh (Decidable.byContradiction q)
  have hc : c < 2 ^ 27 := rngh.1
  have hls : ls < fs.atoms.nls := h.wf.rows hd _ hr
  obtain ⟨w1, w2, -⟩ := h.vrow hhd.1 hr rfl
  obtain ⟨w, k1, k2, k3, -⟩ := hCt.row ty b s I fs c h hc
  refine wp_ev (a := nw c) (by exact w1) (wp_ev (a := w) (by exact k1) (wp_ev (a := nw (fs.ct c).kind) (by exact k2)
    (wp_ite (fun q => wp_pure (none_ ?_)) fun q => ?_)))
  · have : (fs.ct c).kind ≠ 2 := fun e => q (by rw [e]; rfl)
    unfold NM.L2.unfRow; simp [this]
  have hk : (fs.ct c).kind = 2 := nw_inj (by omega) (by decide) (Decidable.byContradiction q)
  obtain ⟨w', p, r1, r2, r3, -⟩ := hDf ty b s I fs c h hc hk
  obtain ⟨n1, n2⟩ := hCt.len ty b s I fs ls h hls
  refine wp_ev (a := w') (by exact r1) (wp_ev (a := nw (fs.ct c).nlps) (by exact r2) (wp_ev (a := nw ls) (by exact w2)
    (wp_ev (a := nw (fs.atoms.lvls ls).length) (by exact n1) (wp_ite (fun q => wp_pure (none_ ?_)) fun q => ?_))))
  · have : (fs.ct c).nlps ≠ (fs.atoms.lvls ls).length := fun e => q (by rw [e])
    unfold NM.L2.unfRow; simp [this]
  have hl : (fs.ct c).nlps = (fs.atoms.lvls ls).length := nw_inj r3 n2 (Decidable.byContradiction q)
  have hyes : NM.L2.unfRow fs (rowD fs (NM.L2.headArgs2 fs v).1) = true := by
    rw [hh, NM.L2.rowD_of hr]; unfold NM.L2.unfRow; simp [hk, hl]
  clear none_ r1 r2 r3 n1 n2 k1 k2 k3 w p w'
  refine wp_ev (a := optW I.V (NM.assoc v fs.c.t.red)) (by rw [← h.cols.red v hv]; exact h.colRd hv 4) ?_
  cases hred : NM.assoc v fs.c.t.red with
  | some r =>
    have hrv := (h.cols.rred _ (assoc_in hred)).2
    exact wp_ite (fun q => absurd q (h.V_ne hrv)) fun _ =>
      wp_pure ⟨some r, fs, I, ty, ⟨runs_unf_memo hSu hyes hred, fun _ e => Option.some.inj e ▸ hrv, rfl⟩, EStep.refl h⟩
  | none =>
    refine wp_ite (fun _ => ?_) fun q => absurd rfl q
    have t7 := EStep.refl h
    have hc1 := hN
    have hh1 := hh
    refine (wp_ev (a := optW I.V (NM.assoc hd fs.c.t.unf)) (by rw [← t7.pre.cols.unf hd hhd]; exact t7.pre.colRd hhd 0) (wp_popS
      (wp_seqI (fun vs s2 => ∃ body fs2 I2 ty2, vs = [I2.V body, 0, nw c, I.V hd, I.V v] ∧ s2.clock ≤ N ∧
        EStep L T nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2 ∧ VOK fs2 body ∧ Runs (fun i => NM.L2.delta2 ops io i.1 v) fs (body, argsD fs v) fs2) ?_ ?_)))
    · cases hu : NM.assoc hd fs.c.t.unf with
      | some body =>
        have hbv := (t7.pre.cols.runf _ (assoc_in hu)).2
        exact wp_ite (fun q => absurd q (t7.pre.V_ne hbv)) fun _ => wp_pure ⟨body, fs, I, ty, rfl, hc1, EStep.refl t7.pre, hbv,
          runs_delta_memo hh1 (NM.L2.rowD_of hr) hu⟩
      | none =>
        refine wp_ite (fun _ => ?_) fun q => absurd rfl q
        obtain ⟨w, p, r1, r2, r3, r4, r5, r6, r7⟩ := hDf ty b s I fs c t7.pre hc hk
        obtain ⟨-, w2, -⟩ := t7.pre.vrow hhd.1 hr rfl
        have hls1 := hls
        refine wp_ev (a := w) (by exact r1) (wp_ev (a := nw p) (by exact r4) (wp_ev (a := nw ls) (by exact w2) ?_))
        refine wp_callC (N := N) hc1 (fun _ => inst_eng hio hV hIn t7.pre.dec hls1 (r7 ls hls1 hl)) ?_
        rintro x s2 hc2 ⟨i, fs2, I2, ty2, ⟨rfl, rfl, i1, i2, a', i3, i4⟩, i5⟩
        have i5 : EStep L T nn ty b s.mem s.ffi I2 fs ty2 s2 I2 fs2 := i5
        refine wp_popS (wp_callC (N := N) hc2 (fun _ => fr_root_wp hV i5.pre.dec i1 i2) ?_)
        rintro x s3 hc3 ⟨f, fs3, I3, ty3, ⟨j1, rfl, j2⟩, j3⟩
        have j3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := j3
        have j4 := i5.trans j3
        have ect3 : fs3.ct = fs.ct := j4.le.ct
        obtain ⟨w3, p3, g1, -, -, -, g5, g6, -⟩ := hDf ty3 b s3 I3 fs3 c j3.pre hc (by rw [ect3]; exact hk)
        refine wp_ev (a := w3) (by exact g1) (wp_ev (a := I3.N (fs3.ct c).val) (by exact g5) (wp_popS (wp_seqS ?_)))
        rw [Fd_evalw hctx]
        refine wp_callC (N := N) hc3 (fun _ => evalw_eng hops hV hE j3.pre.dec g6 j2) ?_
        rintro x s4 hc4 ⟨body, fs4, I4, ty4, ⟨⟨e1, e2⟩, rfl⟩, e3⟩
        have e3 : EStep L T nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s4 I4 fs4 := e3
        have e4 := j4.trans e3
        have hhd4 : VOK fs4 hd := ⟨hhd.1, Nat.lt_of_lt_of_le hhd.2 e4.grow.vals⟩
        refine wp_pure ?_
        obtain ⟨m', p1, p2⟩ := e3.pre.putUnf hV hhd4 e2
        rw [e4.ext.V hd hhd.2] at p1
        refine wp_upd (m := m') (by exact p1) (wp_pure ⟨body, setT (fun t => { t with unf := (hd, body) :: t.unf }) fs4, I4, _, rfl, hc4, e4.trans p2, e2, ?_⟩)
        refine runs_delta_new hh1 (NM.L2.rowD_of hr) hu (f := f) (fs1 := fs3) ?_ (by rw [← ect3]; exact e1)
        unfold NM.L2.rootFrame
        rw [i3]
        rw [i4] at j1
        exact j1
    · rintro vs s2 ⟨body, fs2, I2, ty2, rfl, hc2, d1, d2, d3⟩
      have hv2 : VOK fs2 v := ⟨hv.1, Nat.lt_of_lt_of_le hv.2 d1.grow.vals⟩
      have eV := d1.ext.V v hv.2
      have eA : argsD fs2 v = argsD fs v := (headArgs_le (t7.le.trans d1.le) hv).2
      rw [Fd_reapply hctx]
      refine wp_seqS (wp_callC (N := N) hc2 (fun hlt => by
        show wp (Nm.l_reapply C (I2.V body) (I.V v)) _ _ _
        rw [← eV]
        exact reapply_wp hctx hops hV hE hW (Nat.le_of_lt hlt) d1.pre.dec d2 hv2) ?_)
      rintro x s3 hc3 ⟨r, fs3, I3, ty3, ⟨a1, a2, rfl⟩, a3⟩
      have a3 : EStep L T nn ty2 b s2.mem s2.ffi I2 fs2 ty3 s3 I3 fs3 := a3
      have a4 := t7.trans (d1.trans a3)
      have hv3 : VOK fs3 v := ⟨hv.1, Nat.lt_of_lt_of_le hv.2 a4.grow.vals⟩
      refine wp_pure ?_
      obtain ⟨m', p1, p2⟩ := a3.pre.putRed hV hv3 a2
      rw [a4.ext.V v hv.2] at p1
      rw [eA] at a1
      refine wp_upd (by exact p1) (wp_pure ⟨some r, _, I3, _, ⟨runs_unf_new hSu hyes hred (d3.eq fun i => by rw [hSd]) a1,
        fun _ e => Option.some.inj e ▸ a2, rfl⟩, a4.trans p2⟩)

theorem unf_at (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hio : io.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (hSd : ∀ k, (Sx k).delta = NM.L2.delta2 ops io k)
    (hB : ProbeOk L T nn) (hCt : CtRd L T nn) (hDf : DefRd L T nn IP) (hIn : InstAt L io IP) (N : Nat) (hW : WhAt L T Sx nn N) : UnfAt L T Sx nn N :=
  fun _ _ _ _ _ _ hN h hv => unfold_wp hctx hops hio hV hE hSu hSd hB hCt hDf hIn hW (Nat.le_of_lt hN) h hv.1

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.setBurn
#print axioms ConPanqueque.Lift.Stores.EPre.putUnf
#print axioms ConPanqueque.Lift.Stores.EPre.putRed
#print axioms ConPanqueque.Lift.Stores.inst_eng
#print axioms ConPanqueque.Lift.Stores.fr_root_wp
#print axioms ConPanqueque.Lift.Stores.runs_delta_new
#print axioms ConPanqueque.Lift.Stores.unf_at
