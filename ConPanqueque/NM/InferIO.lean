import ConPanqueque.NM.Proj
import ConLeche.Model.Rules.InferSoundG

/-!
# NM/InferIO: the cheap grade of inference (`infer_val`, `full = false`)

`inferIOM O env n v` is the type VALUE of `v` computed without looking at argument types,
binder domains of λ-closures or `let` values.  Its claim is con-leche's io row (`InferSemIO`):
where the subject is graded, its value is the point, a member of the type, or hereditarily one.

con-leche's io rules take a `Rules.Red` derivation of the head type's reduction to a `∀`
(`Infer.app_soundIO`), to the structure (`Infer.proj_soundIO`) and to a sort (`sortSem_ofG`),
used only through "a `∀` reduces to itself".  The machine has a row.  No lemma is restated:
the io row is first moved to the type's normal form (`InferSemIO.red`, which needs the type
to be visibly no `∀`: `Val.neverPi`) and the rule is then applied with the reflexive
derivation.  So the machine's rule at each of these points is: *the type value is a `∀`
closure as it stands, or it is `neverPi` and is reduced* (`piOf`, `sortOf`); anything else is
an error.

A subject that is not io-neutral (a spine whose head is a λ-closure, a `let`) has no io rule
of its own: it is reduced by the cheap `whnf_core` (β, ζ) and the reduct is typed
(`InferSemIO.expand`: an io row moves back along a reduction row when the subject is not
neutral).  A bare λ-closure has no type value (`none`).
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-! ## Model side -/

/-- An io row moves back along a reduction of a subject that is not io-neutral. -/
theorem InferSemIO.expand {M : Name → List Nat → V} {φ : Name → Nat} {e e' t : Expr}
    (hr : RedSem M φ d e e') (hn : e.ioNeutral = false) (h : InferSemIO M φ d e' t) :
    InferSemIO M φ d e t := by
  intro hf
  obtain ⟨hf', hsub, hY⟩ := hr hf
  obtain ⟨hft, hsubt, hX⟩ := h hf'
  refine ⟨hft, LeavesSub.trans hsubt hsub, fun σ hσ hw => ?_⟩
  by_cases hpt : Sem.eval M φ σ ρ₀ e = pt
  · rw [hpt]; exact IORelN.pt
  · obtain ⟨hw', heq⟩ := hY σ hσ hw hpt
    rw [heq]
    exact ⟨(hX σ (hσ.of_subset hsub) hw').1, fun hne => by rw [hn] at hne; exact nomatch hne⟩

/-- The same along a reduction that keeps io-neutrality (a neutral subject whose reduct is
neutral: the reduct's member clause is the subject's). -/
theorem InferSemIO.expandN {M : Name → List Nat → V} {φ : Name → Nat} {e e' t : Expr}
    (hr : RedSem M φ d e e') (hn : e.ioNeutral = true → e'.ioNeutral = true)
    (h : InferSemIO M φ d e' t) : InferSemIO M φ d e t := by
  intro hf
  obtain ⟨hf', hsub, hY⟩ := hr hf
  obtain ⟨hft, hsubt, hX⟩ := h hf'
  refine ⟨hft, LeavesSub.trans hsubt hsub, fun σ hσ hw => ?_⟩
  by_cases hpt : Sem.eval M φ σ ρ₀ e = pt
  · rw [hpt]; exact IORelN.pt
  · obtain ⟨hw', heq⟩ := hY σ hσ hw hpt
    rw [heq]
    exact ⟨(hX σ (hσ.of_subset hsub) hw').1, fun hne => (hX σ (hσ.of_subset hsub) hw').2 (hn hne)⟩

/-! ## The type as a `∀`, as a sort -/

/-- `ensure_pi` at the io grade: a `∀`-closure as it stands, else the reduct of a type value
that is visibly no `∀`. -/
def piOf (wh : Val → Option Val) (t : Val) : Option Val :=
  match t with
  | .pi .. => some t
  | _ => if t.neverPi = true then wh t else none

theorem piOf_sound {env : Env} {m : EnvModel V env} {wh : Val → Option Val}
    (hwh : RedFn m d wh) {e : Expr} {t w : Val} (ht : t.GoodAt env d)
    (hrow : InferIOAt m.M d e t.rb) (h : piOf wh t = some w) :
    InferIOAt m.M d e w.rb ∧ w.GoodAt env d := by
  unfold piOf at h
  split at h
  · obtain rfl := Option.some.inj h; exact ⟨hrow, ht⟩
  · split at h
    · rename_i hnp
      obtain ⟨hred, hG⟩ := hwh t w ht h
      exact ⟨fun φ => InferSemIO.red (hrow φ) (hred φ) (Val.neverPi_rb hnp), hG⟩
    · exact nomatch h

/-- `ensure_sort` at the io grade. -/
def sortOf (wh : Val → Option Val) (t : Val) : Option Level :=
  if t.neverPi = true then
    match wh t with
    | some (.sort u) => some u
    | _ => none
  else none

theorem sortOf_sound {env : Env} {m : EnvModel V env} {wh : Val → Option Val}
    (hwh : RedFn m d wh) {e : Expr} {t : Val} {u : Level} (ht : t.GoodAt env d)
    (hrow : InferIOAt m.M d e t.rb) (h : sortOf wh t = some u) :
    InferIOAt m.M d e (.sort u) := by
  unfold sortOf at h
  split at h
  · rename_i hnp
    split at h
    · rename_i u' hw
      obtain rfl := Option.some.inj h
      obtain ⟨hred, -⟩ := hwh t _ ht hw
      exact fun φ => InferSemIO.red (hrow φ) (hred φ) (Val.neverPi_rb hnp)
    · exact nomatch h
  · exact nomatch h

/-! ## The telescope walk, arguments not looked at (`tel_apply`) -/

def walkIO (wh : Val → Option Val) : Val → List Val → Option Val
  | t, [] => some t
  | t, a :: as =>
    match piOf wh t with
    | some (.pi _ b inst slots) =>
      match eval b (trimFor b ⟨inst, a :: slots⟩) with
      | some t' => walkIO wh t' as
      | none => none
    | _ => none

theorem walkIO_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    (hwh : RedFn m d wh) : ∀ (as : List Val) (t t' : Val) (f : Expr),
    InferIOAt m.M d f t.rb → t.GoodAt env d → Goods env d as → walkIO wh t as = some t' →
    InferIOAt m.M d (Expr.mkAppN f (rbs as)) t'.rb ∧ t'.GoodAt env d
  | [], t, t', f, hT, hG, _, h => by
    rw [walkIO] at h; obtain rfl := Option.some.inj h; exact ⟨hT, hG⟩
  | a :: as, t, t', f, hT, hG, has, h => by
    have ha := has a List.mem_cons_self
    have hrest : Goods env d as := fun x hx => has x (List.mem_cons_of_mem _ hx)
    rw [walkIO] at h
    split at h
    · rename_i ty b inst slots hp
      obtain ⟨hrow, hpG⟩ := piOf_sound hwh hG hT hp
      have hc := Clo.of_pi hpG
      split at h
      · rename_i t₁ ht₁
        obtain ⟨hb1, hbG⟩ := hc.body ha ht₁
        rw [Val.rb, clos_forallE] at hrow
        have hstep : InferIOAt m.M d (.app f a.rb) t₁.rb := by
          rw [hb1]
          exact fun φ => Infer.app_soundIO (env := env) (hrow φ) Red.refl_sound .refl
        exact walkIO_sound m hwh as t₁ t' (.app f a.rb) hstep hbG hrest h
      · exact nomatch h
    · exact nomatch h

/-! ## A `∀`-closure -/

def inferPiIO (wh : Val → Option Val) (inf : Val → Option Val) (ty b : Expr) (inst : Inst)
    (slots : List Val) : Option Val :=
  match eval ty ⟨inst, slots⟩ with
  | none => none
  | some dom =>
    match (inf dom).bind (sortOf wh) with
    | none => none
    | some u =>
      match eval b (trimFor b ⟨inst, fresh (vds slots) dom :: slots⟩) with
      | none => none
      | some body =>
        match (inf body).bind (sortOf wh) with
        | none => none
        | some w => some (.sort (.imax u w))

theorem bind_sortOf {env : Env} {m : EnvModel V env} {wh : Val → Option Val}
    {inf : Val → Option Val} (hwh : RedFn m d wh) (hinf : IoFn m d inf) {v : Val} {u : Level}
    (hv : v.GoodAt env d) (h : (inf v).bind (sortOf wh) = some u) :
    InferIOAt m.M d v.rb (.sort u) := by
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, hs⟩ := h
  obtain ⟨h1, h2⟩ := hinf v t hv ht
  exact sortOf_sound hwh h2 h1 hs

theorem inferPiIO_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option Val} (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, IoFn m d inf)
    {ty b : Expr} {inst : Inst} {slots : List Val} {t : Val}
    (hv : (Val.pi ty b inst slots).GoodAt env d) (h : inferPiIO wh inf ty b inst slots = some t) :
    InferIOAt m.M d (Val.pi ty b inst slots).rb t.rb ∧ t.GoodAt env d := by
  have hld : vds slots ≤ d := by
    have := hv.below.vd_le; rwa [Val.vd] at this
  have hvl : (Val.pi ty b inst slots).GoodAt env (vds slots) := by
    have := hv.at_vd; rwa [Val.vd] at this
  unfold inferPiIO at h
  split at h
  · exact nomatch h
  rename_i dom hdom
  split at h
  · exact nomatch h
  rename_i u hu
  split at h
  · exact nomatch h
  rename_i body hbody
  obtain ⟨hrb, hdG, hcrb, hbG⟩ := pi_open hvl hdom hbody
  have hs := bind_sortOf (hwh _) (hinf _) hdG hu
  split at h
  · exact nomatch h
  rename_i w hw
  have hbs := bind_sortOf (hwh _) (hinf _) hbG hw
  obtain rfl := Option.some.inj h
  refine ⟨?_, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  rw [hcrb] at hbs
  refine InferIOAt.mono (l := vds slots) (fun φ => ?_) (hvl.below.wscoped _) hld
  rw [hrb]
  exact Infer.forallE_soundG (env := env) (g := .io) (hs φ) Red.refl_sound (fun _ => .refl)
    (hbs φ) Red.refl_sound (fun _ => .refl)

/-! ## A projection -/

def inferProjIO (env : Env) (wh : Val → Option Val) (inf : Val → Option Val)
    (guard : ProjEntry → List Level → Option Bool) (s : Name) (i : Nat) (subj : Val) :
    Option Val :=
  match inf subj with
  | some tp =>
    if tp.neverPi = true then
      match wh tp with
      | some te =>
        match te.headArgs with
        | (.const sn us, targs) =>
          match env.findProj? s i with
          | some entry =>
            if sn = s ∧ targs.length = entry.numParams ∧
                us.length = entry.levelParams.length then
              match guard entry us with
              | some true =>
                eval entry.body (trimFor entry.body
                  ⟨Inst.mk' entry.levelParams us, subj :: targs.reverse⟩)
              | _ => none
            else none
          | none => none
        | _ => none
      | none => none
    else none
  | none => none

theorem inferProjIO_sound {env : Env} (m : EnvModel V env) {wh : Val → Option Val}
    {inf : Val → Option Val} {guard : ProjEntry → List Level → Option Bool}
    (hwh : RedFn m d wh) (hinf : IoFn m d inf)
    (hguard : ∀ entry us, guard entry us = some true → ∀ φ, ProjGuardSem env m.M φ entry us)
    {s : Name} {i : Nat} {subj : Val} {t : Val} (hv : (Val.proj s i subj).GoodAt env d)
    (h : inferProjIO env wh inf guard s i subj = some t) :
    InferIOAt m.M d (Val.proj s i subj).rb t.rb ∧ t.GoodAt env d := by
  have hsubj := proj_good_inv hv
  unfold inferProjIO at h
  split at h
  · rename_i tp htp
    obtain ⟨hrow, htpG⟩ := hinf subj _ hsubj htp
    split at h
    · rename_i hnp
      split at h
      · rename_i te hte
        obtain ⟨hred, hteG⟩ := hwh tp te htpG hte
        split at h
        · rename_i sn us targs hha
          obtain ⟨-, htargs⟩ := Val.headArgs_good hteG hha
          have hterb : te.rb = Expr.mkAppN (.const sn us) (rbs targs) := Val.rb_of_headArgs hha
          split at h
          · rename_i entry hent
            split at h
            · rename_i hc
              obtain ⟨rfl, hlen, hus⟩ := hc
              split at h
              · rename_i hg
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
                  (hguard entry us hg φ)
              · exact nomatch h
            · exact nomatch h
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-! ## The machine -/

/-- A head the walk starts from: its type is a value. -/
def Val.ioHead : Val → Bool
  | .const .. | .var .. | .proj .. | .sort .. | .lit .. => true
  | _ => false

/-- A head that makes the spine a redex of the cheap `whnf_core` with a readback that is not
io-neutral: a λ-closure, a `let`. -/
def Val.redHead0 : Val → Bool
  | .lam .. => true
  | .thunk (.letE ..) _ _ => true
  | _ => false

/-- A head the cheap `whnf_core` moves: a λ-closure or ANY thunk (repair F2: a head bound to an
application thunk). -/
def Val.redHead : Val → Bool
  | .lam .. | .thunk .. => true
  | _ => false

/-- The value is io-neutral by its tag: not a λ-closure, not a thunk, not a raw spine.  Every
result of `whnf_core` that is not a λ-closure has this tag. -/
def Val.neutTag : Val → Bool
  | .lam .. | .thunk .. => false
  | .app h _ => h.ioHead
  | _ => true

theorem Val.redHead0_rb {h : Val} (hh : h.redHead0 = true) (xs : List Expr) :
    (Expr.mkAppN h.rb xs).ioNeutral = false := by
  unfold Val.redHead0 at hh
  split at hh
  · simp [Expr.ioNeutral, Expr.getAppFn_mkAppN, Val.rb, clos_lam, Expr.getAppFn]
  · simp [Expr.ioNeutral, Expr.getAppFn_mkAppN, Val.rb, clos_letE, Expr.getAppFn]
  · exact nomatch hh

theorem Val.neutTag_rb {r : Val} (hr : r.neutTag = true) : r.rb.ioNeutral = true := by
  cases r with
  | lam _ _ _ _ => exact nomatch hr
  | thunk _ _ _ => exact nomatch hr
  | app h args =>
    have hh : h.ioHead = true := hr
    cases h <;> simp [Val.ioHead] at hh <;>
      simp [Expr.ioNeutral, Expr.getAppFn_mkAppN, Val.rb, Expr.getAppFn]
  | pi _ _ _ _ => simp [Expr.ioNeutral, Val.rb, clos_forallE, Expr.getAppFn]
  | _ => simp [Expr.ioNeutral, Val.rb, Expr.getAppFn]

/-- The reduct of a spine at a `redHead` may be typed in its place: the head is a λ or a `let`
(the subject is not io-neutral), or the reduct is io-neutral by tag. -/
theorem ioExpand_ok {M : Name → List Nat → V} {h r : Val} {xs : List Expr} {t : Expr}
    (hc : (h.redHead0 || r.neutTag) = true)
    (hrow : RedAt M d (Expr.mkAppN h.rb xs) r.rb) (ht : InferIOAt M d r.rb t) :
    InferIOAt M d (Expr.mkAppN h.rb xs) t := by
  intro φ
  cases h0 : h.redHead0 with
  | true => exact InferSemIO.expand (hrow φ) (Val.redHead0_rb h0 _) (ht φ)
  | false =>
    rw [h0, Bool.false_or] at hc
    exact InferSemIO.expandN (hrow φ) (fun _ => Val.neutTag_rb hc) (ht φ)

/-- **One step of cheap inference**, by the shape of the value. -/
def inferIOStep (env : Env) (wc wh : Val → Option Val) (inf : Val → Option Val) :
    Val → Option Val
  | .dummy => none
  | .sort u => some (.sort (.succ u))
  | .lit l => litType env l
  | .const c us => constType env c us
  | .var _ ty => some ty
  | .lam .. => none
  | .pi ty b inst slots => inferPiIO wh inf ty b inst slots
  | .proj s i subj =>
    inferProjIO env wh inf (projGuardM env wh (guardRows env wh inf)) s i subj
  | v =>
    match v.spine? with
    | some (h, args) =>
      if h.ioHead = true then
        match inf h with
        | some t => walkIO wh t args
        | none => none
      else if h.redHead = true then
        match wc v with
        | some r => if (h.redHead0 || r.neutTag) = true then inf r else none
        | none => none
      else none
    | none => none

theorem inferIOStep_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {wc wh : Val → Option Val} {inf : Val → Option Val} (hwc : ∀ d, RedFn m d wc)
    (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, IoFn m d inf) {v t : Val} (hv : v.GoodAt env d)
    (h : inferIOStep env wc wh inf v = some t) :
    InferIOAt m.M d v.rb t.rb ∧ t.GoodAt env d := by
  have spine : ∀ w : Val, w.GoodAt env d →
      (match w.spine? with
        | some (h, args) =>
          if h.ioHead = true then
            match inf h with
            | some t => walkIO wh t args
            | none => none
          else if h.redHead = true then
            match wc w with
            | some r => if (h.redHead0 || r.neutTag) = true then inf r else none
            | none => none
          else none
        | none => none) = some t → InferIOAt m.M d w.rb t.rb ∧ t.GoodAt env d := by
    intro w hw h
    split at h
    · rename_i hd args hs
      obtain ⟨hrb, hhd, hargs⟩ := Val.spine?_good hw hs
      split at h
      · split at h
        · rename_i th hth
          obtain ⟨h1, h2⟩ := hinf d hd th hhd hth
          rw [hrb]
          exact walkIO_sound m (hwh d) args th t hd.rb h1 h2 hargs h
        · exact nomatch h
      · split at h
        · rename_i hred
          split at h
          · rename_i r hr
            obtain ⟨hrow, hrG⟩ := hwc d w r hw hr
            split at h
            · rename_i hc
              obtain ⟨h1, h2⟩ := hinf d r t hrG h
              rw [hrb] at hrow ⊢
              exact ⟨ioExpand_ok hc hrow h1, h2⟩
            · exact nomatch h
          · exact nomatch h
        · exact nomatch h
    · exact nomatch h
  unfold inferIOStep at h
  split at h
  · exact nomatch h
  · obtain rfl := Option.some.inj h
    exact ⟨InferAt.toIO fun φ => Infer.sort_sound, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  · obtain ⟨h1, h2⟩ := litType_sound m hin h
    exact ⟨InferAt.toIO h1, h2⟩
  · obtain ⟨h1, h2⟩ := constType_sound m h
    exact ⟨InferAt.toIO h1, h2⟩
  · rename_i l ty
    obtain rfl := Option.some.inj h
    have hwf := hv.wf
    have hres := hv.res
    have hbl := hv.below
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    rw [Val.Below] at hbl
    refine ⟨InferAt.toIO fun φ => ?_, ⟨⟨hwf.1, hwf.2, hres⟩, hbl.2.mono (Nat.le_of_lt hbl.1) _⟩⟩
    rw [Val.rb]
    exact Infer.fvar_sound hbl.1
  · exact nomatch h
  · exact inferPiIO_sound m hwh hinf hv h
  · exact inferProjIO_sound m (hwh d) (hinf d)
      (fun entry us hg φ => projGuardM_sound m hwh (guardRows_fn m hwh hinf) hg φ) hv h
  · exact spine _ hv h

section Machine
variable (O : Oracle) (env : Env)

/-- **`infer_val`**, without memo: the cheap grade. -/
def inferIOM : Nat → Val → Option Val
  | 0, _ => none
  | n + 1, v => inferIOStep env (whnfCoreM O env n true) (whnfM O env n) (inferIOM n) v

end Machine

/-- **Cheap inference is sound** at the io grade, at every fuel and at every depth. -/
theorem inferIO_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d) : ∀ (n d : Nat), IoFn m d (inferIOM O env n)
  | 0, _ => fun _ _ _ h => by rw [inferIOM] at h; exact nomatch h
  | n + 1, d => fun v t hv h => by
    rw [inferIOM] at h
    exact inferIOStep_sound m hin (fun d => (machine_sound m d hin (hO d) n).2.1 true)
      (fun d => (machine_sound m d hin (hO d) n).2.2) (fun d => inferIO_sound m hin hO n d) hv h

end NM

#print axioms NM.inferIO_sound
