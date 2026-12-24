import ConPanqueque.NM.S.Lit

/-!
# NM/S/Rescue: the major's preparation of the stateful machine

`peekCtor`, `rescueK`, `rescueEta`, `majorToCtor` of `NM/Rescue.lean` with their reduction
functions and the oracle stateful.  Same control flow, same order of calls.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-- `peek_ctor` (`peekCtor`), stateful. -/
def peekCtorS (env : Env) (wc : Val → M σ Val) (v : Val) : M σ Val :=
  match v with
  | .thunk e _ _ =>
    match e.getAppFn with
    | .const k _ => if isCtorName env k then wc v else pure v
    | _ => pure v
  | _ => pure v

/-- **The K rule** (`rescueK`), stateful. -/
def rescueKS (O : OracleS σ) (wh : Val → M σ Val) (major : Val) (ctor : Name)
    (cvj : ConstantVal) (cnP : Nat) (T : Name) : M σ Val := do
  let tm ← O.inferIO major
  let tmaj ← wh tm
  match tmaj.headArgs with
  | (.const T' ust, targs) =>
    if T' = T ∧ cvj.levelParams.length = ust.length ∧ cnP ≤ targs.length then do
      let tf ← O.inferIO (mkApp (.const ctor ust) (targs.take cnP))
      let b ← O.conv tmaj tf
      match b with
      | false => pure major
      | true => do
        let p ← O.isProof major
        match p with
        | false => pure major
        | true => pure (mkApp (.const ctor ust) (targs.take cnP))
    else pure major
  | _ => pure major

/-- **The structure-η rescue** (`rescueEta`), stateful. -/
def rescueEtaS (O : OracleS σ) (wh : Val → M σ Val) (major : Val) (T : Name)
    (cvT : ConstantVal) (tbl : ProjTable) : M σ Val := do
  let tm ← O.inferIO major
  if tm.neverPi = false then pure major
  else do
    let tmaj ← wh tm
    match tmaj.headArgs with
    | (.const T' ust, targs) =>
      if T' = T ∧ targs.length = tbl.numParams ∧ ust.length = cvT.levelParams.length then
        pure (mkApp (.const tbl.ctor ust) (targs ++ etaProjVals T major tbl.numFields))
      else pure major
    | _ => pure major

/-- **`major_to_ctor`** (`majorToCtor`), stateful. -/
def majorToCtorS (O : OracleS σ) (env : Env) (wc wh : Val → M σ Val) (c : Name)
    (major0 : Val) : M σ Val := do
  let major ← peekCtorS env wc major0
  if major.isCtorApp env then pure major
  else
    match env.find? c with
    | some (.recInfo _ _ _ isK [rl]) =>
      match env.find? rl.ctor with
      | some (.ctorInfo cvj cnP _ T) =>
        match env.find? T with
        | some (.indInfo cvT caps) =>
          if isK then rescueKS O wh major rl.ctor cvj cnP T
          else
            match etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps with
            | some tbl => rescueEtaS O wh major T cvT tbl
            | none => pure major
        | _ => pure major
      | _ => pure major
    | _ => pure major

/-! ## Soundness -/

theorem rescueKS_sound {O : OracleS σ} {env : Env} (m : EnvModel V env) {I : σ → Prop}
    (hO : O.Sound m d I) {wh : Val → M σ Val} {major : Val} {ctor : Name} {cvj : ConstantVal}
    {cnP : Nat} {T : Name} (hmaj : major.GoodAt env d) (hctor : (env.find? ctor).isSome = true)
    (hwh : RedFnS m d I wh) :
    Triple I (rescueKS O wh major ctor cvj cnP T) fun r =>
      RedAt m.M d major.rb r.rb ∧ r.GoodAt env d := by
  have refl : RedAt m.M d major.rb major.rb ∧ major.GoodAt env d := ⟨fun _ => Red.refl_sound, hmaj⟩
  unfold rescueKS
  refine Triple.bind (hO.inferIO hmaj) fun tm ⟨hio, htmG⟩ => ?_
  refine Triple.bind (hwh tm htmG) fun tmaj ⟨hred, htmajG⟩ => ?_
  split
  case h_2 => exact Triple.pure refl
  rename_i T' ust targs hha
  obtain ⟨-, htargs⟩ := Val.headArgs_good htmajG hha
  split
  case isFalse => exact Triple.pure refl
  have hfabG : (mkApp (.const ctor ust) (targs.take cnP)).GoodAt env d :=
    mkApp_good (const_good hctor ust) (htargs.take cnP)
  refine Triple.bind (hO.inferIO hfabG) fun tf ⟨_, htfG⟩ => ?_
  refine Triple.bind (hO.conv htmajG htfG) fun b _ => ?_
  split
  · exact Triple.pure refl
  refine Triple.bind (hO.isProof hmaj) fun p hp => ?_
  split
  · exact Triple.pure refl
  refine Triple.pure ⟨rescueK_row (hp rfl) fun hfM => ?_, hfabG⟩
  obtain ⟨hft, hsub, -⟩ := hio (fun _ => 0) hfM
  obtain ⟨hft', hsub', -⟩ := hred (fun _ => 0) hft
  rw [rb_mkApp]
  refine frame_fab ctor ust fun x hx => ?_
  have hx' : x ∈ tmaj.rb.getAppArgs := by
    rw [Val.rb_of_headArgs hha]
    show x ∈ (Expr.mkAppN (.const T' ust) (rbs targs)).getAppArgs
    rw [getAppArgs_const_spine]
    rw [rbs_eq_map] at hx ⊢
    rw [List.map_take] at hx
    exact List.mem_of_mem_take hx
  obtain ⟨h1, h2⟩ := Frame.spine hft' x hx'
  exact ⟨h1, LeavesSub.trans (LeavesSub.trans h2 hsub') hsub⟩

theorem rescueEtaS_sound {O : OracleS σ} {env : Env} (m : EnvModel V env) {I : σ → Prop}
    (hO : O.Sound m d I) {wh : Val → M σ Val} {major : Val} {recName : Name} {cv : ConstantVal}
    {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal} {cnP cnF : Nat} {T : Name}
    {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable} (hmaj : major.GoodAt env d)
    (hrec : env.find? recName = some (.recInfo cv mI rP isK [rl]))
    (hctor : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (hind : env.find? T = some (.indInfo cvT caps))
    (heta : etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps = some tbl)
    (hwh : RedFnS m d I wh) :
    Triple I (rescueEtaS O wh major T cvT tbl) fun r =>
      RedAt m.M d major.rb r.rb ∧ r.GoodAt env d := by
  have refl : RedAt m.M d major.rb major.rb ∧ major.GoodAt env d := ⟨fun _ => Red.refl_sound, hmaj⟩
  unfold rescueEtaS
  refine Triple.bind (hO.inferIO hmaj) fun tm ⟨hio, htmG⟩ => ?_
  split
  · exact Triple.pure refl
  rename_i hnp
  have hnp : tm.neverPi = true := by
    cases hb : tm.neverPi with
    | true => rfl
    | false => exact absurd hb hnp
  refine Triple.bind (hwh tm htmG) fun tmaj ⟨hred, htmajG⟩ => ?_
  split
  case h_2 => exact Triple.pure refl
  rename_i T' ust targs hha
  obtain ⟨-, htargs⟩ := Val.headArgs_good htmajG hha
  split
  case isFalse => exact Triple.pure refl
  rename_i hc
  obtain ⟨rfl, hlen, hlv⟩ := hc
  obtain ⟨-, -, hectr, -⟩ := etaRescueTable?_inv heta
  have hTs : (env.find? T').isSome = true := by rw [hind]; rfl
  have hprojs : Goods env d (etaProjVals T' major tbl.numFields) := by
    intro x hx
    simp only [etaProjVals, List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact ⟨⟨by rw [Val.WF]; exact ⟨hmaj.wf, hmaj.nd⟩, rfl, by rw [Val.Res]; exact ⟨hTs, hmaj.res⟩⟩,
      by rw [Val.Below]; exact hmaj.below⟩
  have hfabG : (mkApp (.const tbl.ctor ust)
      (targs ++ etaProjVals T' major tbl.numFields)).GoodAt env d :=
    mkApp_good (const_good (by rw [hectr, hctor]; rfl) ust) (htargs.append hprojs)
  refine Triple.pure ⟨fun φ hfM => ?_, hfabG⟩
  have htrb : tmaj.rb = Expr.mkAppN (.const T' ust) (rbs targs) := Val.rb_of_headArgs hha
  have hga : tmaj.rb.getAppArgs = rbs targs := by rw [htrb]; exact getAppArgs_const_spine _ _ _
  have hfabrb : (mkApp (.const tbl.ctor ust) (targs ++ etaProjVals T' major tbl.numFields)).rb =
      Expr.mkAppN (.const tbl.ctor ust)
        (etaFabArgsE T' tmaj.rb.getAppArgs major.rb tbl.numFields) := by
    rw [rb_mkApp, rbs_append, rbs_etaProjVals, hga]; rfl
  have hio' : InferSemIO m.M φ d major.rb tmaj.rb :=
    InferSemIO.red (hio φ) (hred φ) (Val.neverPi_rb hnp)
  obtain ⟨hft', hsub', -⟩ := hio' hfM
  -- the fabrication's frame
  obtain ⟨hfF, hsubF⟩ : Sem.Frame d (Expr.mkAppN (.const tbl.ctor ust)
        (etaFabArgsE T' tmaj.rb.getAppArgs major.rb tbl.numFields)) ∧
      LeavesSub (Expr.mkAppN (.const tbl.ctor ust)
        (etaFabArgsE T' tmaj.rb.getAppArgs major.rb tbl.numFields)) major.rb := by
    refine frame_fab _ _ fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2⟩ := Frame.spine hft' x hx
      exact ⟨h1, LeavesSub.trans h2 hsub'⟩
    · simp only [etaProjs, List.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact frame_proj hfM T' j
  rw [hfabrb]
  exact Red.rescueEta_sound m hrec hctor hind heta hio' Red.refl_sound Rules.Red.refl
    (by rw [htrb]; exact getAppFn_const_spine _ _ _) (by rw [hga, rbs_length]; exact hlen) hlv rfl
    (ConLeche.Expr.WScoped.to_wscopedB hfF.1) hfF.2.1
    (List.all_eq_true.mpr fun l hl => by simpa using hsubF l hl) hfM

theorem peekCtorS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wc : Val → M σ Val}
    {v : Val} (hv : v.GoodAt env d) (hwc : RedFnS m d I wc) :
    Triple I (peekCtorS env wc v) fun r => RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  have refl : RedAt m.M d v.rb v.rb ∧ v.GoodAt env d := ⟨fun _ => Red.refl_sound, hv⟩
  unfold peekCtorS
  split
  · split
    · split
      · exact hwc _ hv
      · exact Triple.pure refl
    · exact Triple.pure refl
  · exact Triple.pure refl

/-- **`major_to_ctor` is sound**, stateful. -/
theorem majorToCtorS_sound {O : OracleS σ} {env : Env} (m : EnvModel V env) {I : σ → Prop}
    (hO : O.Sound m d I) {wc wh : Val → M σ Val} {c : Name} {v : Val} (hv : v.GoodAt env d)
    (hwc : RedFnS m d I wc) (hwh : RedFnS m d I wh) :
    Triple I (majorToCtorS O env wc wh c v) fun r =>
      RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold majorToCtorS
  refine Triple.bind (peekCtorS_sound m hv hwc) fun major ⟨hrow, hmaj⟩ => ?_
  have refl : RedAt m.M d v.rb major.rb ∧ major.GoodAt env d := ⟨hrow, hmaj⟩
  have step : ∀ r' : Val, (RedAt m.M d major.rb r'.rb ∧ r'.GoodAt env d) →
      RedAt m.M d v.rb r'.rb ∧ r'.GoodAt env d := fun r' hr => ⟨hrow.trans hr.1, hr.2⟩
  split
  · exact Triple.pure refl
  split
  case h_2 => exact Triple.pure refl
  rename_i cv mI rP isK rl hrec
  split
  case h_2 => exact Triple.pure refl
  rename_i cvj cnP cnF T hctor
  split
  case h_2 => exact Triple.pure refl
  rename_i cvT caps hind
  split
  · exact Triple.mono (rescueKS_sound m hO hmaj (by rw [hctor]; rfl) hwh) step
  split
  · rename_i tbl heta
    exact Triple.mono (rescueEtaS_sound m hO hmaj hrec hctor hind heta hwh) step
  · exact Triple.pure refl

end NM

#print axioms NM.majorToCtorS_sound
