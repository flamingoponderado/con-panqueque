import ConPanqueque.NM.S.Proj

/-!
# NM/S/InferIO: the cheap grade of inference, stateful

`piOf`, `sortOf`, `walkIO`, `inferPiIO`, `inferProjIO`, `inferIOStep` of `NM/InferIO.lean` with
their function arguments stateful.  The fuel knot is elsewhere.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {σ : Type} {d : Nat}

/-! ## The type as a `∀`, as a sort -/

/-- `ensure_pi` at the io grade (`piOf`), stateful. -/
def piOfS (wh : Val → M σ Val) (t : Val) : M σ Val :=
  match t with
  | .pi .. => pure t
  | _ => if t.neverPi = true then wh t else M.fail

theorem piOfS_sound {env : Env} {m : EnvModel V env} {I : σ → Prop} {wh : Val → M σ Val}
    (hwh : RedFnS m d I wh) {e : Expr} {t : Val} (ht : t.GoodAt env d)
    (hrow : InferIOAt m.M d e t.rb) :
    Triple I (piOfS wh t) fun w => InferIOAt m.M d e w.rb ∧ w.GoodAt env d := by
  unfold piOfS
  split
  · exact Triple.pure ⟨hrow, ht⟩
  · split
    · rename_i hnp
      exact Triple.mono (hwh t ht) fun w ⟨hred, hG⟩ =>
        ⟨fun φ => InferSemIO.red (hrow φ) (hred φ) (Val.neverPi_rb hnp), hG⟩
    · exact Triple.fail

/-- `ensure_sort` at the io grade (`sortOf`), stateful. -/
def sortOfS (wh : Val → M σ Val) (t : Val) : M σ Level :=
  if t.neverPi = true then do
    let w ← wh t
    match w with
    | .sort u => pure u
    | _ => M.fail
  else M.fail

theorem sortOfS_sound {env : Env} {m : EnvModel V env} {I : σ → Prop} {wh : Val → M σ Val}
    (hwh : RedFnS m d I wh) {e : Expr} {t : Val} (ht : t.GoodAt env d)
    (hrow : InferIOAt m.M d e t.rb) :
    Triple I (sortOfS wh t) fun u => InferIOAt m.M d e (.sort u) := by
  unfold sortOfS
  split
  · rename_i hnp
    refine Triple.bind (hwh t ht) fun w hw => ?_
    split
    · exact Triple.pure fun φ => InferSemIO.red (hrow φ) (hw.1 φ) (Val.neverPi_rb hnp)
    · exact Triple.fail
  · exact Triple.fail

/-! ## The telescope walk, arguments not looked at (`tel_apply`) -/

/-- `walkIO`, stateful. -/
def walkIOS (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val) : Val → List Val → M σ Val
  | t, [] => pure t
  | t, a :: as => do
    let p ← piOfS wh t
    match p with
    | .pi _ b inst slots =>
      match eval b (trimFor b ⟨inst, a :: slots⟩) with
      | some t' => rc b (trimFor b ⟨inst, a :: slots⟩) >>= fun _ => walkIOS rc wh t' as
      | none => M.fail
    | _ => M.fail

theorem walkIOS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {wh : Val → M σ Val}
    (hwh : RedFnS m d I wh) : ∀ (as : List Val) (t : Val) (f : Expr),
    InferIOAt m.M d f t.rb → t.GoodAt env d → Goods env d as →
    Triple I (walkIOS rc wh t as) fun t' =>
      InferIOAt m.M d (Expr.mkAppN f (rbs as)) t'.rb ∧ t'.GoodAt env d
  | [], t, f, hT, hG, _ => by
    rw [walkIOS]; exact Triple.pure ⟨hT, hG⟩
  | a :: as, t, f, hT, hG, has => by
    have ha := has a List.mem_cons_self
    have hrest : Goods env d as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    rw [walkIOS]
    refine Triple.bind (piOfS_sound hwh hG hT) fun p hp => ?_
    split
    · rename_i ty b inst slots
      obtain ⟨hrow, hpG⟩ := hp
      have hc := Clo.of_pi hpG
      split
      · rename_i t₁ ht₁
        obtain ⟨hb1, hbG⟩ := hc.body ha ht₁
        rw [Val.rb, clos_forallE] at hrow
        have hstep : InferIOAt m.M d (.app f a.rb) t₁.rb := by
          rw [hb1]
          exact fun φ => Infer.app_soundIO (env := env) (hrow φ) Red.refl_sound .refl
        refine Triple.bind (hrc _ _ _ (hc.evOk ha).trim) fun _ _ => ?_
        exact walkIOS_sound m hrc hwh as t₁ (.app f a.rb) hstep hbG hrest
      · exact Triple.fail
    · exact Triple.fail

/-- The claim of a cheap inference function that is told which node, under which frame, its
subject is the value of (the node walk `infer(n, env, 0)` types the node; L2-ARCH 9.6 item 4). -/
def IoEFnS {env : Env} (m : EnvModel V env) (d : Nat) (I : σ → Prop)
    (inf : Expr → Frame → Val → M σ Val) : Prop :=
  ∀ e fr v, EvOk env d e fr → eval e fr = some v → v.GoodAt env d →
    Triple I (inf e fr v) fun t => InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d

/-- The value walk: the node is ignored. -/
theorem IoFnS.toE {env : Env} {m : EnvModel V env} {d : Nat} {I : σ → Prop}
    {inf : Val → M σ Val} (h : IoFnS m d I inf) : IoEFnS m d I fun _ _ v => inf v :=
  fun _ _ v _ _ hv => h v hv

/-! ## A `∀`-closure -/

/-- `inferPiIO`, stateful. -/
def inferPiIOS (rc : Expr → Frame → M σ Unit) (wh : Val → M σ Val)
    (inf : Expr → Frame → Val → M σ Val) (ty b : Expr) (inst : Inst) (slots : List Val) : M σ Val :=
  match eval ty ⟨inst, slots⟩ with
  | none => M.fail
  | some dom => do
    rc ty ⟨inst, slots⟩
    let td ← inf ty ⟨inst, slots⟩ dom
    let u ← sortOfS wh td
    match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
    | none => M.fail
    | some body => do
      rc b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩)
      let tb ← inf b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) body
      let w ← sortOfS wh tb
      pure (.sort (.imax u w))

theorem inferPiIOS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop}
    {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc) {wh : Val → M σ Val}
    {inf : Expr → Frame → Val → M σ Val} (hwh : ∀ d, RedFnS m d I wh)
    (hinf : ∀ d, IoEFnS m d I inf)
    {ty b : Expr} {inst : Inst} {slots : List Val}
    (hv : (Val.pi ty b inst slots).GoodAt env d) :
    Triple I (inferPiIOS rc wh inf ty b inst slots) fun t =>
      InferIOAt m.M d (Val.pi ty b inst slots).rb t.rb ∧ t.GoodAt env d := by
  have hld : vds slots ≤ d := by
    have := hv.below.vd_le; rwa [Val.vd] at this
  have hvl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
    have := hv.at_vd; rwa [Val.vd] at this
  have hc := Clo.of_pi hvl
  unfold inferPiIOS
  split
  · exact Triple.fail
  rename_i dom hdom
  obtain ⟨-, hdG⟩ := hc.dom hdom
  refine Triple.bind (hrc _ _ _ hc.evOkDom) fun _ _ => ?_
  refine Triple.bind (hinf _ _ _ dom hc.evOkDom hdom hdG) fun td ⟨h1, h2⟩ => ?_
  refine Triple.bind (sortOfS_sound (hwh _) h2 h1) fun u hs => ?_
  split
  · exact Triple.fail
  rename_i body hbody
  obtain ⟨hrb, -, hcrb, hbG⟩ := pi_open hvl hdom hbody
  refine Triple.bind (hrc _ _ _ ((hc.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim)
    fun _ _ => ?_
  refine Triple.bind (hinf _ _ _ body
    ((hc.mono (Nat.le_succ _)).evOk (fresh_good hdG)).trim hbody hbG) fun tb ⟨h3, h4⟩ => ?_
  refine Triple.bind (sortOfS_sound (hwh _) h4 h3) fun w hbs => ?_
  refine Triple.pure ⟨?_, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  rw [hcrb] at hbs
  refine InferIOAt.mono (l := vds slots) (fun φ => ?_) (hvl.below.wscoped _) hld
  rw [hrb]
  exact Infer.forallE_soundG (env := env) (g := .io) (hs φ) Red.refl_sound (fun _ => .refl)
    (hbs φ) Red.refl_sound (fun _ => .refl)

/-! ## A projection -/

/-- `inferProjIO`, stateful. -/
def inferProjIOS (env : Env) (wh : Val → M σ Val) (inf : Val → M σ Val)
    (guard : ProjEntry → List Level → M σ Bool) (s : Name) (i : Nat) (subj : Val) :
    M σ Val := do
  let tp ← inf subj
  if tp.neverPi = true then do
    let te ← wh tp
    match te.headArgs with
    | (.const sn us, targs) =>
      match env.findProj? s i with
      | some entry =>
        if sn = s ∧ targs.length = entry.numParams ∧
            us.length = entry.levelParams.length then do
          let g ← guard entry us
          match g with
          | true =>
            M.lift (eval entry.body (trimFor entry.body
              ⟨Inst.mk' entry.levelParams us, subj :: targs.reverse⟩))
          | false => M.fail
        else M.fail
      | none => M.fail
    | _ => M.fail
  else M.fail

theorem inferProjIOS_sound {env : Env} (m : EnvModel V env) {I : σ → Prop} {wh : Val → M σ Val}
    {inf : Val → M σ Val} {guard : ProjEntry → List Level → M σ Bool}
    (hwh : RedFnS m d I wh) {s : Name} {i : Nat} {subj : Val}
    (hinf : Triple I (inf subj) fun tp => InferIOAt m.M d subj.rb tp.rb ∧ tp.GoodAt env d)
    (hguard : ∀ entry us, env.findProj? s i = some entry →
      Triple I (guard entry us) fun r => r = true → ∀ φ, ProjGuardSem env m.M φ entry us)
    (hv : (Val.proj s i subj).GoodAt env d) :
    Triple I (inferProjIOS env wh inf guard s i subj) fun t =>
      InferIOAt m.M d (Val.proj s i subj).rb t.rb ∧ t.GoodAt env d := by
  have hsubj := proj_good_inv hv
  unfold inferProjIOS
  refine Triple.bind hinf fun tp ⟨hrow, htpG⟩ => ?_
  split
  · rename_i hnp
    refine Triple.bind (hwh tp htpG) fun te ⟨hred, hteG⟩ => ?_
    split
    · rename_i sn us targs hha
      obtain ⟨-, htargs⟩ := Val.headArgs_good hteG hha
      have hterb : te.rb = Expr.mkAppN (.const sn us) (rbs targs) := Val.rb_of_headArgs hha
      split
      · rename_i entry hent
        split
        · rename_i hc
          obtain ⟨rfl, hlen, hus⟩ := hc
          refine Triple.bind (hguard entry us hent) fun g hg => ?_
          split
          · refine Triple.lift fun t h => ?_
            obtain ⟨hbF, -, hbres, hbcl⟩ := projEntry_body_wf m.wf hent
            have hall : Goods env d (subj :: targs.reverse) :=
              Goods.cons hsubj htargs.reverse
            obtain ⟨hrb, hG⟩ := evalTrim_good
              (fr := ⟨Inst.mk' entry.levelParams us, subj :: targs.reverse⟩)
              ⟨hall.wfs, Covers.of_bounded hbcl (by simp [hlen]) hall.nd⟩ hbres hbF
              hall.ress hall.belows h
            refine ⟨?_, hG⟩
            have hrb' : t.rb = entry.typeAt us te.rb.getAppArgs subj.rb := by
              rw [hrb, hterb, getAppArgs_const_spine]
              show clos entry.body (Inst.mk' entry.levelParams us)
                (rbs (subj :: targs.reverse)) = _
              rw [clos, Inst.mk'_inst _ hus, rbs, rbs_reverse]
              rfl
            rw [hrb', Val.rb]
            exact fun φ => Infer.proj_soundIO m
              (InferSemIO.red (hrow φ) (hred φ) (Val.neverPi_rb hnp)) Red.refl_sound .refl
              (by rw [hterb, getAppFn_const_spine]) hent
              (by rw [hterb, getAppArgs_const_spine, rbs_length]; exact hlen) hus
              (hg rfl φ)
          · exact Triple.fail
        · exact Triple.fail
      · exact Triple.fail
    · exact Triple.fail
  · exact Triple.fail

/-! ## The machine -/

/-- **One step of cheap inference** (`inferIOStep`), stateful. -/
def inferIOStepS (rc : Expr → Frame → M σ Unit) (env : Env)
    (gm : Val → Nat → M σ Bool → M σ Bool) (wc wh : Val → M σ Val) (inf : Val → M σ Val) :
    Val → M σ Val
  | .dummy => M.fail
  | .sort u => pure (.sort (.succ u))
  | .lit l => M.lift (litType env l)
  | .const c us => M.lift (constType env c us)
  | .var _ ty => pure ty
  | .lam .. => M.fail
  | .pi ty b inst slots => inferPiIOS rc wh (fun _ _ => inf) ty b inst slots
  | .proj s i subj =>
    inferProjIOS env wh inf (memoGuard env gm wh inf s i) s i subj
  | v =>
    match v.spine? with
    | some (h, args) =>
      if h.ioHead = true then do
        let t ← inf h
        walkIOS rc wh t args
      else if h.redHead = true then do
        let r ← wc v
        if (h.redHead0 || r.neutTag) = true then inf r else M.fail
      else M.fail
    | none => M.fail

theorem inferIOStepS_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {I : σ → Prop} {rc : Expr → Frame → M σ Unit} (hrc : RecFnS env I rc)
    {gm : Val → Nat → M σ Bool → M σ Bool} (hgm : GmFnS m I gm)
    {wc wh : Val → M σ Val} {inf : Val → M σ Val}
    (hwc : ∀ d, RedFnS m d I wc) (hwh : ∀ d, RedFnS m d I wh) (hinf : ∀ d, IoFnS m d I inf)
    {v : Val} (hv : v.GoodAt env d) :
    Triple I (inferIOStepS rc env gm wc wh inf v) fun t =>
      InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d := by
  have spine : ∀ w : Val, w.GoodAt env d →
      Triple I (match w.spine? with
        | some (h, args) =>
          if h.ioHead = true then do
            let t ← inf h
            walkIOS rc wh t args
          else if h.redHead = true then do
            let r ← wc w
            if (h.redHead0 || r.neutTag) = true then inf r else M.fail
          else M.fail
        | none => M.fail) fun t => InferIOAt m.M d w.rb t.rb ∧ t.GoodAt env d := by
    intro w hw
    split
    · rename_i hd args hs
      obtain ⟨hrb, hhd, hargs⟩ := Val.spine?_good hw hs
      split
      · refine Triple.bind (hinf d hd hhd) fun th ⟨h1, h2⟩ => ?_
        rw [hrb]
        exact walkIOS_sound m hrc (hwh d) args th hd.rb h1 h2 hargs
      · split
        · rename_i hred
          refine Triple.bind (hwc d w hw) fun r ⟨hrow, hrG⟩ => ?_
          split
          · rename_i hc
            rw [hrb] at hrow ⊢
            exact Triple.mono (hinf d r hrG) fun t ⟨h1, h2⟩ => ⟨ioExpand_ok hc hrow h1, h2⟩
          · exact Triple.fail
        · exact Triple.fail
    · exact Triple.fail
  unfold inferIOStepS
  split
  · exact Triple.fail
  · exact Triple.pure
      ⟨InferAt.toIO fun φ => Infer.sort_sound, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  · refine Triple.lift fun t h => ?_
    obtain ⟨h1, h2⟩ := litType_sound m hin h
    exact ⟨InferAt.toIO h1, h2⟩
  · refine Triple.lift fun t h => ?_
    obtain ⟨h1, h2⟩ := constType_sound m h
    exact ⟨InferAt.toIO h1, h2⟩
  · rename_i l ty
    have hwf := hv.wf
    have hres := hv.res
    have hbl := hv.below
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    rw [Val.Below] at hbl
    refine Triple.pure
      ⟨InferAt.toIO fun φ => ?_, ⟨⟨hwf.1, hwf.2, hres⟩, hbl.2.mono (Nat.le_of_lt hbl.1) _⟩⟩
    rw [Val.rb]
    exact Infer.fvar_sound hbl.1
  · exact Triple.fail
  · exact inferPiIOS_sound m hrc hwh (fun d => (hinf d).toE) hv
  · exact inferProjIOS_sound m (hwh d) (hinf d _ (proj_good_inv hv))
      (fun entry us hent => memoGuard_sound m hgm hwh hinf entry us hent) hv
  · exact spine _ hv

end NM

#print axioms NM.piOfS_sound
#print axioms NM.sortOfS_sound
#print axioms NM.walkIOS_sound
#print axioms NM.inferPiIOS_sound
#print axioms NM.inferProjIOS_sound
#print axioms NM.inferIOStepS_sound
