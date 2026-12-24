import ConPanqueque.NM.Eval
import ConLeche.Model.Rules.RedSound
import ConLeche.Model.Rules.RedSoundLit
import ConLeche.Verify.Rules.RedBridge

/-!
# NM/Step: the weak-head steps β (multi-binder), ζ, δ, projection of a constructor

Each step is a pure function on values (the piece of `apply_all`, `core_step`, `unfold`,
`reduce_proj_core` of PROTOTYPE-SPEC Part C §3.3–3.6 that does not recurse into `whnf`), with
its soundness as a directed row between READBACKS, in the form `MachineSound.whnf` /
`MachineSound.unfold` compose (`Red.trans_sound`, `Red.appSpine_sound`, `Red.projArg_sound`):

* `betaStep_sound`   — `RedRow`, by `Red.betaSpine_sound`;
* `zetaStep_sound`   — `RedRowU`, by `Red.zeta_soundU`;
* `deltaBody_sound`  — `RedRowU`, by `Red.delta_soundU`;
* `projStep_sound`   — `RedRow`, by `Red.proj_sound` and `teleArity_sound`.

The model lemmas are con-leche's, unchanged; what is proved here is that the machine's frames
compute the reducts those lemmas speak about.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules

universe w
variable {V : Type w} [SetTheory V]

theorem RedRowU.cond {M : Name → List Nat → V} {e e' : Expr} (h : RedRowU M e e') :
    RedRow M e e' := fun φ d => (h φ d).cond

theorem RedRow.trans {M : Name → List Nat → V} {a b c : Expr} (h₁ : RedRow M a b)
    (h₂ : RedRow M b c) : RedRow M a c := fun φ d => Red.trans_sound (h₁ φ d) (h₂ φ d)

/-- Head congruence along a spine of readbacks. -/
theorem RedRow.spine {M : Name → List Nat → V} {f f' : Expr} (h : RedRow M f f')
    (xs : List Expr) : RedRow M (Expr.mkAppN f xs) (Expr.mkAppN f' xs) :=
  fun φ d => Red.appSpine_sound (h φ d) xs

/-- Subject congruence of a projection. -/
theorem RedRow.proj {M : Name → List Nat → V} {e e' : Expr} (h : RedRow M e e') (s : Name)
    (i : Nat) : RedRow M (.proj s i e) (.proj s i e') := fun φ d => Red.projArg_sound (h φ d)

/-! ## β, several binders at once -/

/-- Peel at most `n` further leading λs: how many, and the body under them. -/
def peelLams : Nat → Expr → Nat × Expr
  | n + 1, .lam _ b => ((peelLams n b).1 + 1, (peelLams n b).2)
  | _, b => (0, b)

theorem peelLams_spec : ∀ (n : Nat) (e : Expr),
    (peelLams n e).1 ≤ n ∧ ∃ bs, e.stripLams (peelLams n e).1 = some (bs, (peelLams n e).2)
  | 0, e => ⟨Nat.le_refl _, [], by cases e <;> rfl⟩
  | n + 1, .lam ty b => by
    obtain ⟨h1, bs, h2⟩ := peelLams_spec n b
    refine ⟨by simp only [peelLams]; omega, ty :: bs, ?_⟩
    simp only [peelLams, Expr.stripLams, h2, Option.map_some]
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _ | _ + 1, .app _ _
  | _ + 1, .forallE _ _ | _ + 1, .letE _ _ _ | _ + 1, .lit _ | _ + 1, .proj _ _ _ =>
    ⟨Nat.zero_le _, [], rfl⟩

/-- How many FURTHER binders the multi-binder β step opens beyond the first, and the body it
enters: as many leading λs of the body as there are further arguments; none if the body reached
has the overflow bit in its mask (`NM_MBETA`). -/
def betaTarget (b : Expr) (nrest : Nat) : Nat × Expr :=
  let p := peelLams nrest b
  if p.1 ≠ 0 ∧ (nmask p.2).ovf = true then (0, b) else p

theorem betaTarget_spec (b : Expr) (n : Nat) :
    (betaTarget b n).1 ≤ n ∧ ∃ bs, b.stripLams (betaTarget b n).1 = some (bs, (betaTarget b n).2) := by
  unfold betaTarget
  dsimp only
  split
  · exact ⟨Nat.zero_le _, [], rfl⟩
  · exact peelLams_spec n b

/-- **The β step** of the closure of `.lam ty b` under `(inst, env)` on the arguments
`a :: rest`: the value of the body reached, under the frame extended with the consumed
arguments (innermost first) and trimmed for that body, and the arguments left. -/
def betaStep (b : Expr) (inst : Inst) (env : List Val) (a : Val) (rest : List Val) :
    Option (Val × List Val) :=
  let t := betaTarget b rest.length
  (eval t.2 (trimFor t.2 ⟨inst, (rest.take t.1).reverse ++ a :: env⟩)).map (·, rest.drop t.1)

/-- **β is sound**: the application of the closure's readback to the arguments' readbacks
reduces to the application of the result's readback to the remaining ones. -/
theorem betaStep_sound (M : Name → List Nat → V) {ty b : Expr} {inst : Inst} {env : List Val}
    {a : Val} {rest : List Val} {v : Val} {rest' : List Val}
    (hf : (Val.lam ty b inst env).WF) (ha : a.WF) (had : a.isDummy = false) (hr : WFs rest)
    (hrd : ∀ x ∈ rest, x.isDummy = false) (h : betaStep b inst env a rest = some (v, rest')) :
    RedRow M (Expr.mkAppN (Val.lam ty b inst env).rb (rbs (a :: rest)))
        (Expr.mkAppN v.rb (rbs rest')) ∧
      v.WF ∧ v.isDummy = false ∧ WFs rest' ∧ ∀ x ∈ rest', x.isDummy = false := by
  rw [Val.WF] at hf
  obtain ⟨hcov, henv⟩ := hf
  unfold betaStep at h
  dsimp only at h
  obtain ⟨hj, bs, hs⟩ := betaTarget_spec b rest.length
  generalize betaTarget b rest.length = t at h hj hs
  obtain ⟨j, b'⟩ := t
  dsimp only at h hj hs
  rw [Option.map_eq_some_iff] at h
  obtain ⟨w, hw, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  -- the consumed arguments, in order
  let xs : List Val := a :: rest.take j
  have hxl : xs.length = j + 1 := by simp [xs]; omega
  have hslots : (rest.take j).reverse ++ a :: env = xs.reverse ++ env := by simp [xs]
  have hsplit : a :: rest = xs ++ rest.drop j := by simp [xs]
  have hxs : WFs xs := by
    rw [WFs_iff] at hr ⊢
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hr x (List.mem_of_mem_take hx)
  have hxd : ∀ x ∈ xs, x.isDummy = false := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact had
    · exact hrd x (List.mem_of_mem_take hx)
  have hstrip : (Expr.lam ty b).stripLams xs.reverse.length = some (ty :: bs, b') := by
    rw [List.length_reverse, hxl]; simp only [Expr.stripLams, hs, Option.map_some]
  -- the frame of the body reached
  have hfr : (Frame.mk inst (xs.reverse ++ env)).WF b' :=
    ⟨(WFs_iff.mpr fun x hx => WFs_iff.mp hxs x (List.mem_reverse.mp hx)).append henv,
      Covers.stripLams hstrip hcov fun x hx => hxd x (List.mem_reverse.mp hx)⟩
  rw [hslots] at hw
  obtain ⟨h1, h2, h3⟩ := eval_rb (trimFor_WF hfr) hw
  rw [trimFor_rb hfr] at h1
  refine ⟨fun φ d => ?_, h2, h3, WFs_iff.mpr fun x hx => WFs_iff.mp hr x (List.mem_of_mem_drop hx),
    fun x hx => hrd x (List.mem_of_mem_drop hx)⟩
  rw [hsplit, rbs_append, mkAppN_append]
  refine Red.appSpine_sound ?_ _
  -- the λ-telescope of the closure's readback
  have hstrip' : (Expr.lam ty b).stripLams (rbs xs).length = some (ty :: bs, b') := by
    rw [rbs_length, ← List.length_reverse]; exact hstrip
  have hsl : ((Expr.lam ty b).instantiateLevelParams inst.ps inst.us).stripLams (rbs xs).length =
      some ((ty :: bs).map (·.instantiateLevelParams inst.ps inst.us),
        b'.instantiateLevelParams inst.ps inst.us) := by
    rw [stripLams_instantiateLevelParams, hstrip']; rfl
  obtain ⟨bs', hsl'⟩ := stripLams_instantiateList (rbs env) _ _ 0 hsl
  have hred := Red.betaSpine_sound (M := M) (φ := φ) (d := d) (rbs xs)
    (f := (Val.lam ty b inst env).rb) (by rw [Val.rb]; exact hsl')
  have hrb : w.rb = ((b'.instantiateLevelParams inst.ps inst.us).instantiateList (rbs env)
      (0 + (rbs xs).length)).instantiateList (rbs xs).reverse := by
    rw [h1]
    show clos b' inst (rbs (xs.reverse ++ env)) = _
    rw [clos, rbs_append, rbs_reverse, instantiateList_append, List.length_reverse]
  rw [hrb]
  exact hred

/-! ## ζ -/

/-- **The ζ step** of a thunk over `let _ := v; b` under `fr`. -/
def zetaStep (v b : Expr) (fr : Frame) : Option Val :=
  match eval v fr with
  | some x => eval b (trimFor b ⟨fr.inst, x :: fr.slots⟩)
  | none => none

/-- **ζ is sound**, unconditionally. -/
theorem zetaStep_sound (M : Name → List Nat → V) {ty v b : Expr} {fr : Frame} {r : Val}
    (hwf : fr.WF (.letE ty v b)) (h : zetaStep v b fr = some r) :
    RedRowU M (fr.rb (.letE ty v b)) r.rb ∧ r.WF ∧ r.isDummy = false := by
  unfold zetaStep at h
  split at h
  · rename_i x hx
    obtain ⟨hx1, hx2, hx3⟩ := eval_rb ⟨hwf.slots, hwf.covers.letVal⟩ hx
    have hfr : (Frame.mk fr.inst (x :: fr.slots)).WF b :=
      ⟨by rw [WFs]; exact ⟨hx2, hwf.slots⟩, hwf.covers.letBody hx3⟩
    obtain ⟨h1, h2, h3⟩ := eval_rb (trimFor_WF hfr) h
    rw [trimFor_rb hfr] at h1
    refine ⟨fun φ d => ?_, h2, h3⟩
    have hrb : r.rb = (((b.instantiateLevelParams fr.inst.ps fr.inst.us).instantiateList
        (rbs fr.slots) 1).instantiate1 (fr.rb v)) := by
      rw [h1]
      show clos b fr.inst (rbs (x :: fr.slots)) = _
      rw [clos, rbs, Expr.instantiateList_cons, hx1]
    rw [hrb]
    have hlet : fr.rb (.letE ty v b) = .letE (fr.rb ty) (fr.rb v)
        ((b.instantiateLevelParams fr.inst.ps fr.inst.us).instantiateList (rbs fr.slots) 1) := by
      simp [Frame.rb, clos, Expr.instantiateLevelParams, Expr.instantiateList]
    rw [hlet]
    exact Red.zeta_soundU
  · exact nomatch h

/-! ## δ -/

/-- **The body a constant unfolds to** (`unfold`, and the cache `Val.unf`): the stored
definition's value under the root frame of the instance of its level parameters at the
constant's levels.  Only definitions unfold; the level count must match. -/
def deltaBody (env : Env) (c : Name) (us : List Level) : Option Val :=
  match env.find? c with
  | some (.defnInfo cv value _) =>
    if us.length = cv.levelParams.length then eval value (Frame.root (Inst.mk' cv.levelParams us))
    else none
  | _ => none

theorem Inst.mk'_inst (e : Expr) {ps : List Name} {us : List Level} (h : us.length = ps.length) :
    e.instantiateLevelParams (Inst.mk' ps us).ps (Inst.mk' ps us).us =
      e.instantiateLevelParams ps us := by
  cases ps with
  | nil =>
    obtain rfl : us = [] := List.length_eq_zero_iff.mp h
    rfl
  | cons _ _ => rfl

/-- **δ is sound**, unconditionally, on any spine of the constant. -/
theorem deltaBody_sound {env : Env} (m : EnvModel V env) {c : Name} {us : List Level} {body : Val}
    (h : deltaBody env c us = some body) (xs : List Expr) :
    RedRowU m.M (Expr.mkAppN (.const c us) xs) (Expr.mkAppN body.rb xs) ∧ body.WF ∧
      body.isDummy = false := by
  unfold deltaBody at h
  split at h
  · rename_i cv value hint hfind
    split at h
    · rename_i hlen
      have hcl := (unfoldDefinition_value_wf m.wf hfind us).2
      rw [Expr.looseBVarsBounded_instantiateLevelParams] at hcl
      have hfr : (Frame.root (Inst.mk' cv.levelParams us)).WF value :=
        ⟨trivial, Covers.of_closed hcl _⟩
      obtain ⟨h1, h2, h3⟩ := eval_rb hfr h
      refine ⟨fun φ d => ?_, h2, h3⟩
      have hrb : body.rb = value.instantiateLevelParams cv.levelParams us := by
        rw [h1]
        show clos value (Inst.mk' cv.levelParams us) (rbs []) = _
        rw [clos, rbs, Expr.instantiateList_nil, Inst.mk'_inst _ hlen]
      refine Red.delta_soundU m ?_
      unfold unfoldDefinition
      rw [Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
      simp only [Expr.getAppFn, hfind, hlen, ↓reduceIte, Expr.getAppArgs, List.nil_append, hrb]
    · exact nomatch h
  · exact nomatch h

/-! ## Projection of a constructor application -/

/-- The head and the arguments of a value (`head_of`, `app_args`). -/
def Val.headArgs : Val → Val × List Val
  | .app h args => (h, args)
  | v => (v, [])

theorem Val.rb_headArgs (v : Val) : v.rb = Expr.mkAppN v.headArgs.1.rb (rbs v.headArgs.2) := by
  cases v <;> first | rfl | rw [Val.rb]; rfl

/-- **The projection step** (`reduce_proj_core`, constructor case) on the reduced subject `c`:
the structure's table names the constructor at the subject's head, the field exists, the
spine has exactly the parameters and the fields, the level count matches, and the stored
constructor's type has at least that many leading Πs. -/
def projStep (env : Env) (s : Name) (i : Nat) (c : Val) : Option Val :=
  match c.headArgs with
  | (.const k us, args) =>
    match env.findProj? s i with
    | some entry =>
      match env.find? entry.ctor with
      | some (.ctorInfo cvC _ _ _) =>
        if k = entry.ctor ∧ i < entry.numFields ∧
            args.length = entry.numParams + entry.numFields ∧
            us.length = entry.levelParams.length ∧
            (Expr.peelPis args.length cvC.type).isSome = true then
          args[entry.numParams + i]?
        else none
      | _ => none
    | none => none
  | _ => none

/-- **The projection step is sound.** -/
theorem projStep_sound {env : Env} (m : EnvModel V env) {s : Name} {i : Nat} {c r : Val}
    (hc : c.WF) (h : projStep env s i c = some r) :
    RedRow m.M (Val.proj s i c).rb r.rb ∧ r.WF ∧ r.isDummy = false := by
  unfold projStep at h
  split at h
  · rename_i k us args hha
    have hrbc : c.rb = Expr.mkAppN (.const k us) (rbs args) := by
      rw [c.rb_headArgs, hha]; rfl
    have hargs : WFs args ∧ ∀ x ∈ args, x.isDummy = false := by
      cases c with
      | app h as =>
        rw [Val.WF] at hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hha
        exact ⟨hc.1.2, hc.2.2⟩
      | _ =>
        obtain ⟨-, rfl⟩ := Prod.mk.inj hha
        exact ⟨trivial, fun _ hx => nomatch hx⟩
    split at h
    · rename_i entry hent
      split at h
      · rename_i cvC nP nF cT hctor
        split at h
        · rename_i hcond
          obtain ⟨rfl, hi, hlen, hus, hpi⟩ := hcond
          have hmem := List.mem_of_getElem? h
          refine ⟨fun φ d => ?_, WFs_iff.mp hargs.1 r hmem, hargs.2 r hmem⟩
          have hga : c.rb.getAppArgs = rbs args := by
            rw [hrbc, Expr.getAppArgs_mkAppN]; rfl
          have hred := Red.proj_sound (φ := φ) (d := d) m (e := c.rb) (us := us) hent
            (by rw [hrbc, Expr.getAppFn_mkAppN]; rfl) hi
            (by rw [hga, rbs_length]; exact hlen) hus hctor
            (teleArity_sound (by
              rw [hga, rbs_length]
              exact ConLeche.Rules.peelPis_isSome_instantiateLevelParams _ _ _ hpi))
          have hget : (rbs args).getD (entry.numParams + i) (.bvar 0) = r.rb := by
            rw [List.getD_eq_getElem?_getD, rbs_getElem?, h]; rfl
          rw [hga, hget] at hred
          rw [Val.rb]
          exact hred
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

end NM
