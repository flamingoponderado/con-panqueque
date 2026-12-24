import ConPanqueque.NM.L2.Infer

/-!
# NM/L2/Ensure: `ensure_sort`, `ensure_pi` on the flat stores (U5; L2-ARCH 9.6 item 10)

L1's rules test the inferred type with `Val.neverPi` ("visibly no `∀`") before they reduce it:
`sortOfS`, `piOfS`, `inferProjIOS`, `rowOkS`.  The flat machine tests tags (`ensure_sort`,
`ensure_pi`, `infer_proj` of `nm-pancake/src/13_tc.pk:3-22,505`).

* `neverPi_abs`: **on a value of the store, `neverPi` is "the row is not a `∀` row"**.  A thunk
  row suspends an application or a `let` (`RowOK`), and an application row has arguments, so
  the two cases where `neverPi` is `false` off a `∀` do not occur.
* `ensureSort2`, `sim_ensureSort`: `ensure_sort` is L1's `sortOfS` over `whnf`.
* `ensurePi2`, `sim_ensurePi`: `ensure_pi` is L1's `piOfS` over `whnf`, and returns a `∀` row.

In both the test of the `∀` tag comes first and fails; `13_tc.pk` calls `whnf` on a `∀` there,
which returns it at its first line (`12_red.pk:88`) and then throws.  `V_LAMTY` (the second tag
`ensure_pi` accepts) has no row here: L2-ARCH decision 15 and its obligation in §10.
-/

namespace NM.L2
open ConLeche

/-- **`neverPi` on a stored value is the tag test.** -/
theorem neverPi_abs {s : State} (hwf : s.WF) {v : Nat} {r : VRec} (hr : s.vals[v]? = some r) :
    (absV s v).neverPi = (r.kind != 6) := by
  cases r with
  | lam n f => obtain ⟨ty, b, h⟩ := absV_lam hwf hr; rw [h]; rfl
  | pi n f => obtain ⟨ty, b, h⟩ := absV_pi hwf hr; rw [h]; rfl
  | app h args =>
    rw [hwf.absV_eq hr]
    obtain ⟨-, hne, -⟩ := hwf.rows v _ hr
    cases args with
    | nil => exact absurd rfl hne
    | cons x xs => rfl
  | thunk n f =>
    rw [hwf.absV_eq hr]
    obtain ⟨⟨e, he, hal⟩, -⟩ := hwf.rows v _ hr
    simp only [absRow]
    rw [absN_eq (hwf.nodes.kids n e he) he]
    cases hrow : e.row <;> simp only [hrow, NRec.isAL, Bool.false_eq_true] at hal <;> rfl
  | _ => rw [hwf.absV_eq hr]; rfl

theorem VR.neverPi {s : State} {v : Nat} {X : Val} (hI : Inv s) (h : VR s v X) :
    X.neverPi = ((rowD s v).kind != 6) := by
  obtain ⟨r, hr⟩ := get_of_lt h.1.2
  rw [rowD_of hr, ← h.2, neverPi_abs hI.wf hr]

section
variable {env : Env} {tr : Nat → Option Snap}

/-- A level id of the store against a level. -/
def LvR (s : State) (l : Nat) (u : Level) : Prop := l < s.atoms.nl ∧ s.atoms.lvl l = u

/-- **`ensure_sort`** (`13_tc.pk:3-8`): the level of a sort row, else of the `whnf`. -/
def ensureSort2 (wh2 : Nat → K Nat) (t : Nat) : K Nat :=
  K.read (fun s => rowD s t) >>= fun r =>
    match r with
    | .sort l => pure l
    | .pi _ _ => K.fail .internal
    | _ => wh2 t >>= fun w => K.read (fun s => rowD s w) >>= fun r' =>
        match r' with
        | .sort l => pure l
        | _ => K.fail .internal

theorem VR.sort {s : State} {v l : Nat} {X : Val} (hI : Inv s) (h : VR s v X)
    (hr : rowD s v = .sort l) : X = .sort (s.atoms.lvl l) ∧ l < s.atoms.nl := by
  obtain ⟨r, hr'⟩ := get_of_lt h.1.2
  rw [rowD_of hr'] at hr
  subst hr
  exact ⟨by rw [← h.2, hI.wf.absV_eq hr']; rfl, hI.wf.rows v _ hr'⟩

/-- L1's `sortOfS` when the reduction returns the value in place. -/
theorem sortOfS_fix {σ : Type} {wh : Val → NM.M σ Val} {u : Level} {t : σ}
    (h : wh (.sort u) t = .ok (.sort u) t) : sortOfS wh (.sort u) t = .ok u t := by
  unfold sortOfS
  simp only [Val.neverPi, ↓reduceIte]
  show M.bind (wh (.sort u)) _ t = _
  unfold M.bind
  rw [h]
  rfl

/-- **`ensure_sort` is L1's `sortOfS` over `whnf`.** -/
theorem sim_ensureSort {O : OracleS St} {n : Nat} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 (whnfS (Policy.trace tr) O env n)) (t : Nat) (T : Val) :
    Sim env tr (fun s => VR s t T) (ensureSort2 wh2 t)
      (sortOfS (whnfS (Policy.trace tr) O env n) T) LvR := by
  unfold ensureSort2
  refine Sim.readL fun s0 hI0 hp0 => ?_
  have hnp := hp0.neverPi hI0
  cases hr : rowD s0 t with
  | sort l =>
    obtain ⟨rfl, hl⟩ := hp0.sort hI0 hr
    refine Sim.stepS (mS' := Pure.pure (s0.atoms.lvl l)) (fun s t' _ _ _ =>
      sortOfS_fix (whnfS_fix (.inl rfl))) ?_
    exact Sim.pure (by rintro s hI rfl; exact ⟨hl, rfl⟩)
  | pi n f => exact Sim.fail
  | _ =>
    all_goals
      rw [hr] at hnp
      have hnp' : T.neverPi = true := hnp
      unfold sortOfS
      simp only [hnp', ↓reduceIte]
      refine Sim.bind ((hwh t T).pre (by rintro s hI rfl; exact hp0)) fun w W => ?_
      refine Sim.readL fun s1 hI1 ⟨hw, _⟩ => ?_
      cases hr1 : rowD s1 w with
      | sort l =>
        obtain ⟨rfl, hl⟩ := hw.sort hI1 hr1
        exact Sim.pure (by rintro s hI rfl; exact ⟨hl, rfl⟩)
      | _ => exact Sim.fail

/-- **`ensure_pi`** (`13_tc.pk:9-22`): a `∀` row, else the `whnf` when it is one. -/
def ensurePi2 (wh2 : Nat → K Nat) (t : Nat) : K Nat :=
  K.read (fun s => (rowD s t).kind) >>= fun k =>
    if k = 6 then pure t
    else wh2 t >>= fun w => K.read (fun s => (rowD s w).kind) >>= fun k' =>
      if k' = 6 then pure w else K.fail .internal

theorem M.bind_pure' {σ α : Type} (m : NM.M σ α) : (m >>= fun a => pure a) = m := by
  funext t
  show M.bind m _ t = m t
  unfold M.bind
  cases m t <;> rfl

theorem piOfS_pi {σ : Type} {wh : Val → NM.M σ Val} {T : Val} (h : kindV T = 6) :
    piOfS wh T = pure T := by
  cases T <;> first | rfl | exact absurd h (by simp [kindV])

theorem piOfS_neverPi {σ : Type} {wh : Val → NM.M σ Val} {T : Val} (h : T.neverPi = true) :
    piOfS wh T = wh T := by
  unfold piOfS
  split
  · exact nomatch h
  · simp only [h, ↓reduceIte]

/-- **`ensure_pi` is L1's `piOfS` over `whnf`**, and what it returns is a `∀` row. -/
theorem sim_ensurePi {whS : Val → NM.M St Val} {wh2 : Nat → K Nat}
    (hwh : RedSim env tr wh2 whS) (t : Nat) (T : Val) :
    Sim env tr (fun s => VR s t T) (ensurePi2 wh2 t) (piOfS whS T)
      fun s w W => VR s w W ∧ (rowD s w).kind = 6 := by
  unfold ensurePi2
  refine Sim.readL fun s0 hI0 hp0 => ?_
  by_cases hk : (rowD s0 t).kind = 6
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), piOfS_pi (by rw [hp0.kind hI0]; exact hk)]
    exact Sim.pure (by rintro s hI rfl; exact ⟨hp0, hk⟩)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), piOfS_neverPi (by rw [hp0.neverPi hI0]; simpa using hk)]
    refine Sim.eqS (M.bind_pure' _).symm ?_
    refine Sim.bind ((hwh t T).pre (by rintro s hI rfl; exact hp0)) fun w W => ?_
    refine Sim.readL fun s1 hI1 ⟨hw, _⟩ => ?_
    by_cases hk1 : (rowD s1 w).kind = 6
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk1)]; exact Sim.pure (by rintro s hI rfl; exact ⟨hw, hk1⟩)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk1)]; exact Sim.fail

end

end NM.L2

#print axioms NM.L2.neverPi_abs
#print axioms NM.L2.sim_ensureSort
#print axioms NM.L2.sim_ensurePi
