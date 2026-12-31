import ConPanqueque.NM.Lit

/-!
# NM/Rescue: the major's preparation — `peek_ctor`, the K rule, the structure-η rescue

`majorToCtor` is `major_to_ctor` of PROTOTYPE-SPEC Part C §3.7; `wc` is cheap `whnf_core`, `wh`
is `whnf`.  A major that is no constructor application, at a recursor with exactly one rule
whose constructor's family is stored, is replaced by a fabricated constructor application:

* K (`rescueK`): the constructor at the parameters of the major's weak-head normal type.  The
  comparison of that type with the fabrication's type is KEPT (it decides whether the rule
  fires; the model reads it nowhere), and the major must be a proof (`Oracle.isProof`), which
  is the whole soundness: a reduction claims nothing of the point (`rescueK_row`).
* structure η (`rescueEta`): the constructor at the type's arguments and the major's
  projections; row `Red.rescueEta_sound`.

**Deviation recorded in PROOF-ARCH §9**: `Red.rescueEta_sound` wants a `Rules.Red` DERIVATION
from the io-inferred type to its weak-head normal form (it reads only "a ∀ reduces to itself"
off it).  The machine has a row, not a derivation.  `rescueEta` therefore runs the rescue only
when the inferred type value is visibly no Π (`Val.neverPi`, which is "tag ≠ V_PI" on canonical
values, where the prototype's later test fails anyway), and the model lemma is applied at the
NORMAL FORM of the type with the reflexive derivation (`InferSemIO.red`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-! ## Values that do not read back as a Π -/

/-- A sufficient test for "the readback is no `∀`". -/
def Val.neverPi : Val → Bool
  | .pi .. => false
  | .thunk (.app ..) _ _ => true
  | .thunk (.letE ..) _ _ => true
  | .thunk .. => false
  | .app _ [] => false
  | _ => true

theorem mkAppN_cons_ne_forallE (f a : Expr) (as : List Expr) (ty b : Expr) :
    Expr.mkAppN f (a :: as) ≠ .forallE ty b := by
  intro h
  have := congrArg Expr.getAppArgs h
  rw [Expr.getAppArgs_mkAppN] at this
  simp [Expr.getAppArgs] at this

theorem Val.neverPi_rb {v : Val} (h : v.neverPi = true) (ty b : Expr) : v.rb ≠ .forallE ty b := by
  unfold Val.neverPi at h
  split at h
  · exact nomatch h
  · intro heq; simp [Val.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList] at heq
  · intro heq; simp [Val.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList] at heq
  · exact nomatch h
  · exact nomatch h
  · rename_i h1 h2 h3 h4 h5
    cases v with
    | pi ty' b' i e => exact absurd rfl (h1 ty' b' i e)
    | thunk e i s => exact absurd rfl (h4 e i s)
    | app hd args =>
      cases args with
      | nil => exact absurd rfl (h5 hd)
      | cons a as => rw [Val.rb, rbs]; exact mkAppN_cons_ne_forallE _ _ _ _ _
    | lam ty' b' i e =>
      intro heq; simp [Val.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList] at heq
    | dummy => intro heq; exact nomatch heq
    | sort _ => intro heq; exact nomatch heq
    | lit _ => intro heq; exact nomatch heq
    | const _ _ => intro heq; exact nomatch heq
    | var _ _ => intro heq; exact nomatch heq
    | proj _ _ _ => intro heq; exact nomatch heq

/-! ## Model-side adapters -/

/-- **The io row at the type's reduct**, where the inferred type is no `∀`: the claim is then
the point or a membership, and a membership moves along the reduction of its type. -/
theorem InferSemIO.red {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {e t t' : Expr}
    (h : InferSemIO M φ d e t) (hr : RedSem M φ d t t') (hnp : ∀ ty b, t ≠ .forallE ty b) :
    InferSemIO M φ d e t' := by
  intro hf
  obtain ⟨hft, hsub, hX⟩ := h hf
  obtain ⟨hft', hsub', hY⟩ := hr hft
  refine ⟨hft', LeavesSub.trans hsub' hsub, fun σ hσ hw => ?_⟩
  rcases IORel.of_not_forallE (hX σ hσ hw).1 hnp with hpt | ⟨hwt, hmem⟩
  · rw [hpt]; exact IORelN.pt
  · obtain ⟨hwt', heq⟩ := hY σ (hσ.of_subset hsub) hwt.1 hwt.2.ne_pt
    exact IORelN.of_mem ⟨hwt', heq ▸ hwt.2⟩ (heq ▸ hmem)

theorem frame_const (d : Nat) (c : Name) (us : List Level) :
    Sem.Frame d (.const c us) ∧ ∀ x : Expr, LeavesSub (.const c us) x :=
  frame_atom (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])

theorem frame_proj {d : Nat} {e : Expr} (h : Sem.Frame d e) (s : Name) (i : Nat) :
    Sem.Frame d (.proj s i e) ∧ LeavesSub (.proj s i e) e :=
  ⟨⟨by simpa [Expr.WScoped] using h.1, by simpa [Expr.looseBVarsBounded] using h.2.1,
    fun l hl => h.2.2 l (by simpa [Expr.fvarLeaves] using hl)⟩,
   fun l hl => by simpa [Expr.fvarLeaves] using hl⟩

/-- A constant applied to framed arguments whose leaves are the subject's. -/
theorem frame_fab {d : Nat} {major : Expr} (c : Name) (us : List Level) {xs : List Expr}
    (hxs : ∀ x ∈ xs, Sem.Frame d x ∧ LeavesSub x major) :
    Sem.Frame d (Expr.mkAppN (.const c us) xs) ∧ LeavesSub (Expr.mkAppN (.const c us) xs) major := by
  refine ⟨Frame.mkAppN (frame_const d c us).1 fun x hx => (hxs x hx).1, fun l hl => ?_⟩
  rcases ConLeche.fvarLeaves_mkAppN hl with hl' | ⟨y, hy, hly⟩
  · exact (frame_const d c us).2 major l hl'
  · exact (hxs y hy).2 l hly

/-- **The K rule's row**: the major is a proof, so the reduction claims nothing beyond the
fabrication's frame. -/
theorem rescueK_row {M : Name → List Nat → V} {major fab : Expr} (hpt : PtAt M d major)
    (hfab : Sem.Frame d major → Sem.Frame d fab ∧ LeavesSub fab major) : RedAt M d major fab := by
  intro φ hfM
  obtain ⟨hfF, hsub⟩ := hfab hfM
  exact ⟨hfF, hsub, fun σ hσ hg hne => absurd (hpt φ hfM σ hσ hg) hne⟩

/-! ## The machine's steps -/

/-- The constant is a stored constructor. -/
def isCtorName (env : Env) (k : Name) : Bool :=
  match env.find? k with
  | some (.ctorInfo ..) => true
  | _ => false

/-- `is_ctor_app`. -/
def Val.isCtorApp (env : Env) (v : Val) : Bool :=
  match v.headArgs.1 with
  | .const k _ => isCtorName env k
  | _ => false

/-- `peek_ctor`: a thunk whose node's head is a constructor is forced. -/
def peekCtor (env : Env) (wc : Val → Option Val) (v : Val) : Option Val :=
  match v with
  | .thunk e _ _ =>
    match e.getAppFn with
    | .const k _ => if isCtorName env k then wc v else some v
    | _ => some v
  | _ => some v

/-- The major's projections, as values. -/
def etaProjVals (T : Name) (major : Val) (nF : Nat) : List Val :=
  (List.range nF).map fun j => Val.proj T j major

theorem rbs_etaProjVals (T : Name) (major : Val) (nF : Nat) :
    rbs (etaProjVals T major nF) = etaProjs T major.rb nF := by
  simp [etaProjVals, etaProjs, rbs_eq_map, Val.rb]

/-- **The K rule** (`major_to_ctor`, K branch). -/
def rescueK (O : Oracle) (wh : Val → Option Val) (major : Val) (ctor : Name) (cvj : ConstantVal)
    (cnP : Nat) (T : Name) : Option Val :=
  match O.inferIO major with
  | none => none
  | some tm =>
    match wh tm with
    | none => none
    | some tmaj =>
      match tmaj.headArgs with
      | (.const T' ust, targs) =>
        if T' = T ∧ cvj.levelParams.length = ust.length ∧ cnP ≤ targs.length then
          let fab := mkApp (.const ctor ust) (targs.take cnP)
          match O.inferIO fab with
          | none => none
          | some tf =>
            match O.conv tmaj tf with
            | none => none
            | some false => some major
            | some true =>
              match O.isProof major with
              | none => none
              | some false => some major
              | some true => some fab
        else some major
      | _ => some major

/-- **The structure-η rescue** (`major_to_ctor`, η branch). -/
def rescueEta (O : Oracle) (wh : Val → Option Val) (major : Val) (T : Name) (cvT : ConstantVal)
    (tbl : ProjTable) : Option Val :=
  match O.inferIO major with
  | none => none
  | some tm =>
    if tm.neverPi = false then some major
    else
      match wh tm with
      | none => none
      | some tmaj =>
        match tmaj.headArgs with
        | (.const T' ust, targs) =>
          if T' = T ∧ targs.length = tbl.numParams ∧ ust.length = cvT.levelParams.length then
            some (mkApp (.const tbl.ctor ust) (targs ++ etaProjVals T major tbl.numFields))
          else some major
        | _ => some major

/-- **`major_to_ctor`**: the major unchanged when no rescue applies. -/
def majorToCtor (O : Oracle) (env : Env) (wc wh : Val → Option Val) (c : Name) (major0 : Val) :
    Option Val :=
  match peekCtor env wc major0 with
  | none => none
  | some major =>
    if major.isCtorApp env then some major
    else
      match env.find? c with
      | some (.recInfo _ _ _ isK [rl]) =>
        match env.find? rl.ctor with
        | some (.ctorInfo cvj cnP _ T) =>
          match env.find? T with
          | some (.indInfo cvT caps) =>
            if isK then rescueK O wh major rl.ctor cvj cnP T
            else
              match etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps with
              | some tbl => rescueEta O wh major T cvT tbl
              | none => some major
          | _ => some major
        | _ => some major
      | _ => some major

/-! ## Soundness -/

theorem const_good {env : Env} {c : Name} (h : (env.find? c).isSome = true) (us : List Level) :
    (Val.const c us).GoodAt env d := ⟨⟨trivial, rfl, h⟩, trivial⟩

theorem mkApp_good {env : Env} {f : Val} {more : List Val} (hf : f.GoodAt env d)
    (hm : Goods env d more) : (mkApp f more).GoodAt env d :=
  ⟨⟨WF_mkApp hf.wf hf.nd hm.wfs hm.nd, isDummy_mkApp hf.nd, Res_mkApp hf.res hm.ress⟩,
    Below_mkApp hf.below hm.belows⟩

theorem rescueK_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hO : O.Sound m d)
    {wh : Val → Option Val} {major r : Val} {ctor : Name} {cvj : ConstantVal} {cnP : Nat}
    {T : Name} (hmaj : major.GoodAt env d) (hctor : (env.find? ctor).isSome = true)
    (hwh : ∀ x y, x.GoodAt env d → wh x = some y → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d)
    (h : rescueK O wh major ctor cvj cnP T = some r) :
    RedAt m.M d major.rb r.rb ∧ r.GoodAt env d := by
  have refl : RedAt m.M d major.rb major.rb ∧ major.GoodAt env d := ⟨fun _ => Red.refl_sound, hmaj⟩
  unfold rescueK at h
  split at h
  · exact nomatch h
  rename_i tm htm
  obtain ⟨hio, htmG⟩ := hO.inferIO hmaj htm
  split at h
  · exact nomatch h
  rename_i tmaj htmaj
  obtain ⟨hred, htmajG⟩ := hwh tm tmaj htmG htmaj
  split at h
  case h_2 => obtain rfl := Option.some.inj h; exact refl
  rename_i T' ust targs hha
  obtain ⟨-, htargs⟩ := Val.headArgs_good htmajG hha
  split at h
  case isFalse => obtain rfl := Option.some.inj h; exact refl
  dsimp only at h
  split at h
  · exact nomatch h
  split at h
  · exact nomatch h
  · obtain rfl := Option.some.inj h; exact refl
  split at h
  · exact nomatch h
  · obtain rfl := Option.some.inj h; exact refl
  rename_i hprf
  obtain rfl := Option.some.inj h
  have hfabG : (mkApp (.const ctor ust) (targs.take cnP)).GoodAt env d :=
    mkApp_good (const_good hctor ust) (htargs.take cnP)
  refine ⟨rescueK_row (hO.isProof hmaj hprf) fun hfM => ?_, hfabG⟩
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

theorem rescueEta_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hO : O.Sound m d)
    {wh : Val → Option Val} {major r : Val} {recName : Name} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rl : RecRule} {cvj : ConstantVal} {cnP cnF : Nat} {T : Name}
    {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable} (hmaj : major.GoodAt env d)
    (hrec : env.find? recName = some (.recInfo cv mI rP isK [rl]))
    (hctor : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (hind : env.find? T = some (.indInfo cvT caps))
    (heta : etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps = some tbl)
    (hwh : ∀ x y, x.GoodAt env d → wh x = some y → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d)
    (h : rescueEta O wh major T cvT tbl = some r) :
    RedAt m.M d major.rb r.rb ∧ r.GoodAt env d := by
  have refl : RedAt m.M d major.rb major.rb ∧ major.GoodAt env d := ⟨fun _ => Red.refl_sound, hmaj⟩
  unfold rescueEta at h
  split at h
  · exact nomatch h
  rename_i tm htm
  obtain ⟨hio, htmG⟩ := hO.inferIO hmaj htm
  split at h
  · obtain rfl := Option.some.inj h; exact refl
  rename_i hnp
  have hnp : tm.neverPi = true := by
    cases hb : tm.neverPi with
    | true => rfl
    | false => exact absurd hb hnp
  split at h
  · exact nomatch h
  rename_i tmaj htmaj
  obtain ⟨hred, htmajG⟩ := hwh tm tmaj htmG htmaj
  split at h
  case h_2 => obtain rfl := Option.some.inj h; exact refl
  rename_i T' ust targs hha
  obtain ⟨-, htargs⟩ := Val.headArgs_good htmajG hha
  split at h
  case isFalse => obtain rfl := Option.some.inj h; exact refl
  rename_i hc
  obtain ⟨rfl, hlen, hlv⟩ := hc
  obtain rfl := Option.some.inj h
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
  refine ⟨fun φ hfM => ?_, hfabG⟩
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

theorem peekCtor_sound {env : Env} (M : Name → List Nat → V) {wc : Val → Option Val} {v r : Val}
    (hv : v.GoodAt env d)
    (hwc : ∀ x y, x.GoodAt env d → wc x = some y → RedAt M d x.rb y.rb ∧ y.GoodAt env d)
    (h : peekCtor env wc v = some r) : RedAt M d v.rb r.rb ∧ r.GoodAt env d := by
  have refl : RedAt M d v.rb v.rb ∧ v.GoodAt env d := ⟨fun _ => Red.refl_sound, hv⟩
  unfold peekCtor at h
  split at h
  · split at h
    · split at h
      · exact hwc _ _ hv h
      · obtain rfl := Option.some.inj h; exact refl
    · obtain rfl := Option.some.inj h; exact refl
  · obtain rfl := Option.some.inj h; exact refl

/-- **`major_to_ctor` is sound.** -/
theorem majorToCtor_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hO : O.Sound m d)
    {wc wh : Val → Option Val} {c : Name} {v r : Val} (hv : v.GoodAt env d)
    (hwc : ∀ x y, x.GoodAt env d → wc x = some y → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d)
    (hwh : ∀ x y, x.GoodAt env d → wh x = some y → RedAt m.M d x.rb y.rb ∧ y.GoodAt env d)
    (h : majorToCtor O env wc wh c v = some r) : RedAt m.M d v.rb r.rb ∧ r.GoodAt env d := by
  unfold majorToCtor at h
  split at h
  · exact nomatch h
  rename_i major hpeek
  obtain ⟨hrow, hmaj⟩ := peekCtor_sound m.M hv hwc hpeek
  have refl : RedAt m.M d v.rb major.rb ∧ major.GoodAt env d := ⟨hrow, hmaj⟩
  have step : ∀ r' : Val, (RedAt m.M d major.rb r'.rb ∧ r'.GoodAt env d) →
      RedAt m.M d v.rb r'.rb ∧ r'.GoodAt env d := fun r' hr => ⟨hrow.trans hr.1, hr.2⟩
  split at h
  · obtain rfl := Option.some.inj h; exact refl
  split at h
  case h_2 => obtain rfl := Option.some.inj h; exact refl
  rename_i cv mI rP isK rl hrec
  split at h
  case h_2 => obtain rfl := Option.some.inj h; exact refl
  rename_i cvj cnP cnF T hctor
  split at h
  case h_2 => obtain rfl := Option.some.inj h; exact refl
  rename_i cvT caps hind
  split at h
  · exact step r (rescueK_sound m hO hmaj (by rw [hctor]; rfl) hwh h)
  split at h
  · rename_i tbl heta
    exact step r (rescueEta_sound m hO hmaj hrec hctor hind heta hwh h)
  · obtain rfl := Option.some.inj h; exact refl

end NM

#print axioms NM.majorToCtor_sound
