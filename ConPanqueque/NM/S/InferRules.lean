import ConPanqueque.NM.S.Kit

/-!
# NM/S/InferRules: the rules of full-grade inference, stateful

`ensureSort`, `inferPi`, `inferLam`, `walkM`, `inferLet`, `checkLam` of `NM/InferRules.lean`
with their function arguments stateful.  `litType`, `constType`, `TVal`, `TClaim`, `Clo`,
`lamLevel` and the lemmas are the pure ones.

`inferLetS_sound` takes two hypotheses `inferLet_sound` did not need (`RedFnS` of `wh`, `ChkFnS`
of `chk`): the pure proof ignored the results of the sort test of the declared type and of the
check, but the stateful calls must keep the invariant.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-! ## `ensure_sort` -/

/-- `ensure_sort` (`ensureSort`), stateful. -/
def ensureSortS (wh : Val → M σ Val) : TVal → M σ Level
  | .val t => do
    let w ← wh t
    match w with
    | .sort u => pure u
    | _ => M.fail
  | .lamTy .. => M.fail

theorem ensureSortS_sound {env : Env} {m : EnvModel V env} {I : σ → Prop} {wh : Val → M σ Val}
    (hwh : RedFnS m d I wh) {e : Expr} {T : TVal} (hT : TClaim m.M d e T)
    (hG : T.GoodAt env d) :
    Triple I (ensureSortS wh T) fun u =>
      ∃ s : Expr, InferAt m.M d e s ∧ RedAt m.M d s (.sort u) := by
  cases T with
  | lamTy ty b inst slots => exact Triple.fail
  | val t =>
    unfold ensureSortS
    refine Triple.bind (hwh t hG) fun w ⟨hred, _⟩ => ?_
    split
    · exact Triple.pure ⟨t.rb, hT, hred⟩
    · exact Triple.fail

theorem bind_ensureSortS {env : Env} {m : EnvModel V env} {I : σ → Prop} {wh : Val → M σ Val}
    {c : M σ TVal} (hwh : RedFnS m d I wh) {v : Val}
    (hc : Triple I c fun T => TClaim m.M d v.rb T ∧ T.GoodAt env d) :
    Triple I (c >>= ensureSortS wh) fun u =>
      ∃ s : Expr, InferAt m.M d v.rb s ∧ RedAt m.M d s (.sort u) :=
  Triple.bind hc fun _ ⟨h1, h2⟩ => ensureSortS_sound hwh h1 h2

/-! ## Binders -/

/-- A `∀`-closure (`inferPi`), stateful. -/
def inferPiS (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (inf : Expr → Frame → Val → M σ TVal)
    (ty b : Expr) (inst : Inst) (slots : List Val) : M σ TVal :=
  match eval ty ⟨inst, slots⟩ with
  | none => M.fail
  | some dom =>
    rc ty ⟨inst, slots⟩ >>= fun _ =>
    (inf ty ⟨inst, slots⟩ dom >>= ensureSortS wh) >>= fun u =>
      match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
      | none => M.fail
      | some body =>
        rc b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) >>= fun _ =>
        (inf b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) body >>= ensureSortS wh) >>=
          fun w => pure (.val (.sort (.imax u w)))

/-- A λ-closure (`inferLam`), stateful. -/
def inferLamS (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (inf : Expr → Frame → Val → M σ TVal)
    (ty b : Expr) (inst : Inst) (slots : List Val) : M σ TVal :=
  match eval ty ⟨inst, slots⟩ with
  | none => M.fail
  | some dom =>
    rc ty ⟨inst, slots⟩ >>= fun _ =>
    (inf ty ⟨inst, slots⟩ dom >>= ensureSortS wh) >>= fun _ =>
      match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
      | none => M.fail
      | some body =>
        rc b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) >>= fun _ =>
          inf b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) body >>= fun _ =>
            pure (.lamTy ty b inst slots)

theorem inferPiS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} {wh : Val → M σ Val}
    {inf : Expr → Frame → Val → M σ TVal} (hrc : RecFnS env I rc) (hwh : ∀ d, RedFnS m d I wh)
    (hinf : ∀ d, InfEFnS m d I inf)
    {ty b : Expr} {inst : Inst} {slots : List Val}
    (hv : (Val.pi ty b inst slots).GoodAt env d) :
    Triple I (inferPiS rc wh inf ty b inst slots) fun T =>
      TClaim m.M d (Val.pi ty b inst slots).rb T ∧ T.GoodAt env d := by
  have hld : vds slots ≤ d := by
    have := hv.below.vd_le; rwa [Val.vd] at this
  have hvl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
    have := hv.at_vd; rwa [Val.vd] at this
  have hc := Clo.of_pi hvl
  unfold inferPiS
  split
  · exact Triple.fail
  rename_i dom hdom
  obtain ⟨hd1, hdG⟩ := hc.dom hdom
  refine Triple.bind (hrc _ _ _ hc.evOkDom) fun _ _ => ?_
  refine Triple.bind (bind_ensureSortS (hwh _) (hinf _ _ _ _ hc.evOkDom hdom hdG))
    fun u ⟨s, hs1, hs2⟩ => ?_
  split
  · exact Triple.fail
  rename_i body hbody
  obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody
  refine Triple.bind (hrc _ _ _ ((hc.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim)
    fun _ _ => ?_
  refine Triple.bind (bind_ensureSortS (hwh _) (hinf _ _ _ _
    ((hc.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim hbody hbG)) fun w ⟨bs, hbs1, hbs2⟩ => ?_
  refine Triple.pure ⟨?_, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  have hrb : (Val.pi ty b inst slots).rb = .forallE dom.rb
      ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
    rw [Val.rb, clos_forallE, hd1]
  rw [hb1, fresh_rb] at hbs1
  refine InferAt.mono (l := vds slots) (fun φ => ?_) (hvl.below.wscoped _) hld
  rw [hrb]
  exact Infer.forallE_sound (hs1 φ) (hs2 φ) (hbs1 φ) (hbs2 φ)

theorem inferLamS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} {wh : Val → M σ Val}
    {inf : Expr → Frame → Val → M σ TVal} (hrc : RecFnS env I rc) (hwh : ∀ d, RedFnS m d I wh)
    (hinf : ∀ d, InfEFnS m d I inf)
    {ty b : Expr} {inst : Inst} {slots : List Val}
    (hv : (Val.lam ty b inst slots).GoodAt env d) :
    Triple I (inferLamS rc wh inf ty b inst slots) fun T =>
      TClaim m.M d (Val.lam ty b inst slots).rb T ∧ T.GoodAt env d := by
  have hld : vds slots ≤ d := by
    have := hv.below.vd_le; rwa [Val.vd] at this
  have hvl : (Val.lam ty b inst slots).GoodAt env (vds slots) := by
    have := hv.at_vd; rwa [Val.vd] at this
  have hc := Clo.of_lam hvl
  unfold inferLamS
  split
  · exact Triple.fail
  rename_i dom hdom
  obtain ⟨hd1, hdG⟩ := hc.dom hdom
  refine Triple.bind (hrc _ _ _ hc.evOkDom) fun _ _ => ?_
  refine Triple.bind (bind_ensureSortS (hwh _) (hinf _ _ _ _ hc.evOkDom hdom hdG))
    fun u ⟨s, hs1, hs2⟩ => ?_
  split
  · exact Triple.fail
  rename_i body hbody
  obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody
  refine Triple.bind (hrc _ _ _ (lam_body_evOk hv hdom).trim) fun _ _ => ?_
  refine Triple.bind (hinf _ _ _ body (lam_body_evOk hv hdom).trim hbody hbG) fun Tb ⟨hTb1, _⟩ => ?_
  refine Triple.pure ⟨?_, hv⟩
  have hrb : (Val.lam ty b inst slots).rb = .lam dom.rb
      ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
    rw [Val.rb, clos_lam, hd1]
  have hgr := hTb1.graded
  rw [hb1, fresh_rb] at hgr
  refine SameAt.mono (l := vds slots) (fun φ => ?_) (hvl.below.wscoped _) hld
  rw [hrb]
  exact GradedSem.same (GradedSem.lam (hs1 φ) (hs2 φ) (hgr φ))

/-! ## The telescope walk -/

/-- **The type of a head applied to argument values** (`walkP`), stateful. -/
def walkPS (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (inf : Expr → Frame → Val → M σ TVal)
    (chk : Val → TVal → Val → M σ Bool) :
    TVal → Pend → List (Val × M σ TVal) → M σ (TVal × Pend)
  | T, og, [] => pure (T, og)
  | .val t, _, a :: as =>
    wh t >>= fun w =>
      match w with
      | .pi ty b inst slots =>
        match eval ty ⟨inst, slots⟩ with
        | none => M.fail
        | some dom =>
          rc ty ⟨inst, slots⟩ >>= fun _ =>
          a.2 >>= fun Ta =>
            idChk chk a.1 Ta dom >>= fun r =>
              match r with
              | true =>
                match eval b (trimFor b ⟨inst, a.1 :: slots⟩) with
                | some t' =>
                  rc b (trimFor b ⟨inst, a.1 :: slots⟩) >>= fun _ =>
                    walkPS rc wh inf chk (.val t') none as
                | none => M.fail
              | false => M.fail
      | _ => M.fail
  | .lamTy ty b inst slots, og, a :: as =>
    match eval ty ⟨inst, slots⟩ with
    | none => M.fail
    | some dom =>
      rc ty ⟨inst, slots⟩ >>= fun _ =>
      a.2 >>= fun Ta =>
        idChk chk a.1 Ta dom >>= fun r =>
          match r with
          | true =>
            match eval ty ⟨inst, (og.getD (slots, [])).1⟩ with
            | some dom0 =>
              match eval b (trimFor b ⟨inst, fresh (vds (og.getD (slots, [])).1) dom0 ::
                  (og.getD (slots, [])).1⟩) with
              | some body =>
                rc b (trimFor b ⟨inst, fresh (vds (og.getD (slots, [])).1) dom0 ::
                  (og.getD (slots, [])).1⟩) >>= fun _ =>
                inf b (trimFor b ⟨inst, fresh (vds (og.getD (slots, [])).1) dom0 ::
                  (og.getD (slots, [])).1⟩) body >>= fun Tb =>
                  match Tb with
                  | .val t =>
                    walkPS rc wh inf chk
                      (.val (substVs
                        ((vds (og.getD (slots, [])).1, a.1) :: (og.getD (slots, [])).2) t))
                      none as
                  | .lamTy ty' b' inst' slots' =>
                    walkPS rc wh inf chk
                      (.lamTy ty' b' inst' (substVss
                        ((vds (og.getD (slots, [])).1, a.1) :: (og.getD (slots, [])).2) slots'))
                      (some (slots',
                        (vds (og.getD (slots, [])).1, a.1) :: (og.getD (slots, [])).2)) as
              | none => M.fail
            | none => M.fail
          | false => M.fail

/-- The walk from a head's type value and its origin (PROOF-ARCH §20.2); the result keeps
the origin the walk ends with. -/
def walkS (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (inf : Expr → Frame → Val → M σ TVal)
    (chk : Val → TVal → Val → M σ Bool) (T : TVal × Pend) (as : List (Val × M σ TVal)) :
    M σ (TVal × Pend) :=
  walkPS rc wh inf chk T.1 T.2 as

theorem walkPS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} {wh : Val → M σ Val}
    {inf : Expr → Frame → Val → M σ TVal} {chk : Val → TVal → Val → M σ Bool}
    (hrc : RecFnS env I rc) (hwh : RedFnS m d I wh) (hinf : ∀ d, InfEFnS m d I inf)
    (hchk : ChkFnS m d I chk) :
    ∀ (as : List (Val × M σ TVal)) (T : TVal) (og : Pend) (f : Expr), TClaim m.M d f T →
      T.GoodAt env d → PendInv m d f T og → ArgsOk m d I as →
      Triple I (walkPS rc wh inf chk T og as) fun T' =>
        TClaim m.M d (Expr.mkAppN f (rbs (as.map (·.1)))) T'.1 ∧ T'.1.GoodAt env d ∧
          PendInv m d (Expr.mkAppN f (rbs (as.map (·.1)))) T'.1 T'.2
  | [], T, og, f, hT, hG, hI, _ => by
    cases T <;> (rw [walkPS]; exact Triple.pure ⟨hT, hG, hI⟩)
  | a :: as, .val t, og, f, hT, hG, _, has => by
    obtain ⟨ha, hia⟩ := has a List.mem_cons_self
    have hrest : ArgsOk m d I as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    obtain ⟨a, ia⟩ := a
    rw [walkPS]
    refine Triple.bind (hwh t hG) fun w ⟨hred, hpG⟩ => ?_
    split
    · rename_i ty b inst slots _
      have hc := Clo.of_pi hpG
      split
      · exact Triple.fail
      rename_i dom hdom
      obtain ⟨hd1, hdG⟩ := hc.dom hdom
      refine Triple.bind (hrc _ _ _ hc.evOkDom) fun _ _ => ?_
      refine Triple.bind hia fun Ta ⟨hTa1, hTa2⟩ => ?_
      refine Triple.bind (idChk_fn hchk a Ta dom ha hdG hTa1 hTa2) fun r hr => ?_
      split
      · have hcA := hr rfl
        split
        · rename_i t' ht'
          obtain ⟨hb1, hbG⟩ := hc.body ha ht'
          have hrb : (Val.pi ty b inst slots).rb = .forallE dom.rb
              ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
            rw [Val.rb, clos_forallE, hd1]
          rw [hrb] at hred
          have hrow : TClaim m.M d (.app f a.rb) (.val t') := by
            show InferAt m.M d (.app f a.rb) t'.rb
            rw [hb1]
            exact fun φ => Infer.app_chk (hT φ) (hred φ) (hcA φ)
          refine Triple.bind (hrc _ _ _ (hc.evOk ha).trim) fun _ _ => ?_
          exact walkPS_sound m hrc hwh hinf hchk as (.val t') none (.app f a.rb) hrow hbG trivial
            hrest
        · exact Triple.fail
      · exact Triple.fail
    · exact Triple.fail
  | a :: as, .lamTy ty b inst slots, og, f, hT, hG, hI, has => by
    obtain ⟨ha, hia⟩ := has a List.mem_cons_self
    have hrest : ArgsOk m d I as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    obtain ⟨a, ia⟩ := a
    have hc := Clo.of_lam hG
    rw [walkPS]
    generalize hog : og.getD (slots, []) = p
    obtain ⟨s0, ps⟩ := p
    have hP : PendOk m d f ty b inst slots s0 ps := pend_get m hT hG hI hog
    split
    · exact Triple.fail
    rename_i dom hdom
    obtain ⟨hd1, hdG⟩ := hc.dom hdom
    refine Triple.bind (hrc _ _ _ hc.evOkDom) fun _ _ => ?_
    refine Triple.bind hia fun Ta ⟨hTa1, hTa2⟩ => ?_
    refine Triple.bind (idChk_fn hchk a Ta dom ha hdG hTa1 hTa2) fun r hr => ?_
    split
    · have hcA := hr rfl
      split
      · rename_i dom0 hdom0
        split
        · rename_i body hbody
          refine Triple.bind (hrc _ _ _ (lam_body_evOk hP.root hdom0).trim) fun _ _ => ?_
          refine Triple.bind (hinf _ _ _ body (lam_body_evOk hP.root hdom0).trim hbody
            (lamTy_body hP.root hdom0 hbody)) fun Tb ⟨hTb1, hTb2⟩ => ?_
          cases Tb with
          | val t =>
            obtain ⟨h1, h2⟩ := lamTy_substs_val m hT hG hP ha hdom hcA hdom0 hbody hTb1 hTb2
            exact walkPS_sound m hrc hwh hinf hchk as (.val _) none (.app f a.rb) h1 h2 trivial
              hrest
          | lamTy ty' b' inst' slots' =>
            obtain ⟨h1, h2, h3⟩ :=
              lamTy_substs_lam m hT hG hP ha hdom hcA hdom0 hbody hTb1 hTb2
            exact walkPS_sound m hrc hwh hinf hchk as (.lamTy _ _ _ _) (some (_, _)) (.app f a.rb)
              h1 h2 h3 hrest
        · exact Triple.fail
      · exact Triple.fail
    · exact Triple.fail

theorem walkS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} {wh : Val → M σ Val}
    {inf : Expr → Frame → Val → M σ TVal} {chk : Val → TVal → Val → M σ Bool}
    (hrc : RecFnS env I rc) (hwh : RedFnS m d I wh) (hinf : ∀ d, InfEFnS m d I inf)
    (hchk : ChkFnS m d I chk)
    (as : List (Val × M σ TVal)) (T : TVal × Pend) (f : Expr) (hT : TClaim m.M d f T.1)
    (hG : T.1.GoodAt env d) (hI : PendInv m d f T.1 T.2) (has : ArgsOk m d I as) :
    Triple I (walkS rc wh inf chk T as) fun T' =>
      TClaim m.M d (Expr.mkAppN f (rbs (as.map (·.1)))) T'.1 ∧ T'.1.GoodAt env d ∧
        PendInv m d (Expr.mkAppN f (rbs (as.map (·.1)))) T'.1 T'.2 :=
  walkPS_sound m hrc hwh hinf hchk as T.1 T.2 f hT hG hI has

/-! ## `let` -/

/-- A thunk over `let _ : ty := v; b` (`inferLet`), stateful: the value is typed, the declared
type is typed and its type reduced to a sort, the value is checked, the body is typed. -/
def inferLetS (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (inf : Expr → Frame → Val → M σ TVal)
    (chk : Val → TVal → Val → M σ Bool)
    (ty v b : Expr) (inst : Inst) (slots : List Val) : M σ TVal :=
  match eval v ⟨inst, slots⟩, eval ty ⟨inst, slots⟩ with
  | some x, some A =>
    rc v ⟨inst, slots⟩ >>= fun _ =>
    rc ty ⟨inst, slots⟩ >>= fun _ =>
    (inf ty ⟨inst, slots⟩ A >>= ensureSortS wh) >>= fun _ =>
      inf v ⟨inst, slots⟩ x >>= fun Tx =>
        chk x Tx A >>= fun r =>
          match r with
          | true =>
            match eval b (trimFor b ⟨inst, x :: slots⟩) with
            | some body =>
              rc b (trimFor b ⟨inst, x :: slots⟩) >>= fun _ =>
                inf b (trimFor b ⟨inst, x :: slots⟩) body
            | none => M.fail
          | false => M.fail
  | _, _ => M.fail

theorem inferLetS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} {wh : Val → M σ Val}
    {inf : Expr → Frame → Val → M σ TVal} {chk : Val → TVal → Val → M σ Bool}
    (hrc : RecFnS env I rc) (hwh : RedFnS m d I wh)
    (hinf : InfEFnS m d I inf) (hchk : ChkFnS m d I chk)
    {ty v b : Expr} {inst : Inst} {slots : List Val}
    (hv : (Val.thunk (.letE ty v b) inst slots).GoodAt env d) :
    Triple I (inferLetS rc wh inf chk ty v b inst slots) fun T =>
      TClaim m.M d (Val.thunk (.letE ty v b) inst slots).rb T ∧ T.GoodAt env d := by
  have hwf := hv.wf
  have hres := hv.res
  have hbl := hv.below
  rw [Val.WF] at hwf
  rw [Val.Res] at hres
  rw [Val.Below] at hbl
  have hr := hres.1
  simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
  have hF := hbl.1
  simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
  unfold inferLetS
  split
  · rename_i x A hx hA
    obtain ⟨hx1, hxG⟩ := eval_good (fr := ⟨inst, slots⟩) ⟨hwf.2, hwf.1.letVal⟩ hr.1.2 hF.1.2
      hres.2 hbl.2 hx
    obtain ⟨-, hAG⟩ := eval_good (fr := ⟨inst, slots⟩)
      ⟨hwf.2, hwf.1.mono fun i hi => by simp [Expr.hasLooseBVar, hi]⟩ hr.1.1 hF.1.1
      hres.2 hbl.2 hA
    have hev := EvOk.of_thunk hv
    refine Triple.bind (hrc _ _ _ hev.letVal) fun _ _ => ?_
    refine Triple.bind (hrc _ _ _ hev.letTy) fun _ _ => ?_
    refine Triple.bind (bind_ensureSortS hwh (hinf _ _ _ hev.letTy hA hAG)) fun _ _ => ?_
    refine Triple.bind (hinf _ _ _ hev.letVal hx hxG) fun Tx ⟨hTx1, hTx2⟩ => ?_
    refine Triple.bind (hchk x Tx A hxG hAG hTx1 hTx2) fun r _ => ?_
    split
    · split
      · rename_i body hbody
        obtain ⟨hb1, hbG⟩ := evalTrim_good (fr := ⟨inst, x :: slots⟩)
          ⟨by rw [WFs]; exact ⟨hxG.wf, hwf.2⟩, hwf.1.letBody hxG.nd⟩ hr.2 hF.2
          (by rw [Ress]; exact ⟨hxG.res, hres.2⟩) (by rw [Belows]; exact ⟨hxG.below, hbl.2⟩)
          hbody
        refine Triple.bind (hrc _ _ _ (hev.letBody hxG).trim) fun _ _ => ?_
        refine Triple.mono (hinf _ _ _ (hev.letBody hxG).trim hbody hbG) fun T ⟨hT1, hT2⟩ => ?_
        refine ⟨?_, hT2⟩
        have hb1' : body.rb = ((b.instantiateLevelParams inst.ps inst.us).instantiateList
            (rbs slots) 1).instantiate1 x.rb := by
          rw [hb1]
          show clos b inst (rbs (x :: slots)) = _
          rw [rbs, clos_cons]
        have hrb : (Val.thunk (.letE ty v b) inst slots).rb = .letE (clos ty inst (rbs slots))
            x.rb ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
          rw [Val.rb, clos_letE, hx1]; rfl
        have hgb := hT1.graded
        rw [hb1'] at hgb
        refine TClaim.transport (e' := body.rb) ?_ hT1
        rw [hrb, hb1']
        exact fun φ => SameSem.zeta (hTx1.graded φ) (hgb φ)
      · exact Triple.fail
    · exact Triple.fail
  · exact Triple.fail

/-! ## Checking a λ against a `∀` -/

/-- **A subject whose type is that of a λ-closure, against a type** (`checkLam`), stateful. -/
def checkLamS (rc : Expr → Frame → M σ Unit) (cv : Val → Val → M σ Bool) (wh : Val → M σ Val)
    (inf : Expr → Frame → Val → M σ TVal)
    (rec : Val → TVal → Val → M σ Bool) (a : Val) (ty b : Expr) (inst : Inst)
    (slots : List Val) (A : Val) : M σ Bool :=
  wh A >>= fun w =>
    match w with
    | .pi ty' b' inst' slots' =>
      match eval ty ⟨inst, slots⟩, eval ty' ⟨inst', slots'⟩ with
      | some dom, some dom' =>
        rc ty ⟨inst, slots⟩ >>= fun _ =>
        rc ty' ⟨inst', slots'⟩ >>= fun _ =>
        idConv cv dom dom' >>= fun r =>
          match r with
          | true =>
            match eval b (trimFor b ⟨inst, fresh (lamLevel a A slots) dom :: slots⟩),
                eval b' (trimFor b' ⟨inst', fresh (lamLevel a A slots) dom :: slots'⟩) with
            | some body, some cod =>
              rc b (trimFor b ⟨inst, fresh (lamLevel a A slots) dom :: slots⟩) >>= fun _ =>
              rc b' (trimFor b' ⟨inst', fresh (lamLevel a A slots) dom :: slots'⟩) >>= fun _ =>
              inf b (trimFor b ⟨inst, fresh (lamLevel a A slots) dom :: slots⟩) body >>= fun Tb =>
                idChk rec body Tb cod
            | _, _ => M.fail
          | false => pure false
      | _, _ => M.fail
    | _ => pure false

theorem checkLamS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit}
    {cv : Val → Val → M σ Bool} {wh : Val → M σ Val} {inf : Expr → Frame → Val → M σ TVal}
    {rec : Val → TVal → Val → M σ Bool} (hrc : RecFnS env I rc)
    (hcv : ∀ d, ConvFnS m d I cv) (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, InfEFnS m d I inf)
    (hrec : ∀ d, ChkFnS m d I rec) {a A : Val} {ty b : Expr} {inst : Inst} {slots : List Val}
    (ha : a.GoodAt env d) (hA : A.GoodAt env d)
    (hT : SameAt m.M d a.rb (Val.lam ty b inst slots).rb)
    (hG : (Val.lam ty b inst slots).GoodAt env d) :
    Triple I (checkLamS rc cv wh inf rec a ty b inst slots A) fun r =>
      r = true → ChkAt m.M d a.rb A.rb := by
  have hl : lamLevel a A slots ≤ d := by
    have h1 := ha.below.vd_le
    have h2 := hA.below.vd_le
    have h3 := hG.below.vd_le
    rw [Val.vd] at h3
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, h2⟩, h3⟩
  have hal : a.GoodAt env (lamLevel a A slots) :=
    ha.at_vd.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hAl : A.GoodAt env (lamLevel a A slots) :=
    hA.at_vd.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hGl : (Val.lam ty b inst slots).GoodAt env (lamLevel a A slots) := by
    have := hG.at_vd
    rw [Val.vd] at this
    exact this.mono (Nat.le_max_right _ _)
  have hc := Clo.of_lam hGl
  unfold checkLamS
  refine Triple.bind (hwh _ A hAl) fun w ⟨hred, hpG⟩ => ?_
  split
  · rename_i ty' b' inst' slots' _
    have hc' := Clo.of_pi hpG
    split
    · rename_i dom dom' hdom hdom'
      obtain ⟨hd1, hdG⟩ := hc.dom hdom
      obtain ⟨hd1', hdG'⟩ := hc'.dom hdom'
      refine Triple.bind (hrc _ _ _ hc.evOkDom) fun _ _ => ?_
      refine Triple.bind (hrc _ _ _ hc'.evOkDom) fun _ _ => ?_
      refine Triple.bind (idConv_fn (hcv _) dom dom' hdG hdG') fun r hr => ?_
      split
      · have hconv' := hr rfl
        split
        · rename_i body cod hbody hcod
          obtain ⟨hb1, hbG⟩ := (hc.mono (Nat.le_succ _)).body (fresh_good hdG) hbody
          obtain ⟨hcd1, hcdG⟩ := (hc'.mono (Nat.le_succ _)).body (fresh_good hdG) hcod
          refine Triple.bind (hrc _ _ _ ((hc.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim)
            fun _ _ => ?_
          refine Triple.bind (hrc _ _ _ ((hc'.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim)
            fun _ _ => ?_
          refine Triple.bind (hinf _ _ _ body
            ((hc.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim hbody hbG) fun Tb ⟨hTb1, hTb2⟩ => ?_
          refine Triple.mono (idChk_fn (hrec _) body Tb cod hbG hcdG hTb1 hTb2) fun r' hr' h => ?_
          have hck := hr' h
          rw [hb1, hcd1, fresh_rb] at hck
          have hrb : (Val.lam ty b inst slots).rb = .lam dom.rb
              ((b.instantiateLevelParams inst.ps inst.us).instantiateList (rbs slots) 1) := by
            rw [Val.rb, clos_lam, hd1]
          have hrb' : (Val.pi ty' b' inst' slots').rb = .forallE dom'.rb
              ((b'.instantiateLevelParams inst'.ps inst'.us).instantiateList (rbs slots')
                1) := by
            rw [Val.rb, clos_forallE, hd1']
          have hsl := SameAt.lower hT (hGl.below.wscoped _) hl
          rw [hrb] at hsl
          rw [hrb'] at hred
          exact ChkAt.mono (l := lamLevel a A slots)
            (fun φ => ChkSem.red (hred φ) (ChkSem.lam (hsl φ) (hconv' φ) (hck φ)))
            (hal.below.wscoped _) (hAl.below.wscoped _) hl
        · exact Triple.fail
      · exact Triple.pure fun h => nomatch h
    · exact Triple.fail
  · exact Triple.pure fun h => nomatch h

end NM

#print axioms NM.ensureSortS_sound
#print axioms NM.inferPiS_sound
#print axioms NM.inferLamS_sound
#print axioms NM.walkS_sound
#print axioms NM.inferLetS_sound
#print axioms NM.checkLamS_sound
