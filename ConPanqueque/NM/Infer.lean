import ConPanqueque.NM.InferIO

/-!
# NM/Infer: type inference of the memo-free machine, at the full grade

`inferM O env n v` is the type value of the VALUE `v` and `checkM O env n a Ta A` compares an
inferred type value with a type; both over fuel, mutually, from the rules of
`NM/InferRules.lean` and `NM/Proj.lean`.  `infer_check_sound`: sound at every fuel and at every
depth, relative to an oracle sound at every depth.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V] {d : Nat}

/-! ## The machine -/

section Machine
variable (O : Oracle) (env : Env)

/-- **One step of inference**, by the shape of the value. -/
def inferStep (wh : Val → Option Val) (inf : Val → Option TVal)
    (chk : Val → TVal → Val → Option Bool) (infv : Val → Option Val) : Val → Option TVal
  | .dummy => none
  | .sort u => some (.val (.sort (.succ u)))
  | .lit l => (litType env l).map .val
  | .const c us => (constType env c us).map .val
  | .var _ ty => some (.val ty)
  | .pi ty b inst slots => inferPi wh inf ty b inst slots
  | .lam ty b inst slots => inferLam wh inf ty b inst slots
  | .app h args =>
    match inf h with
    | some Th => walkM wh inf chk Th args
    | none => none
  | .proj s i subj => inferProj env wh inf (projGuardM env wh (guardRows env wh infv)) s i subj
  | .thunk (.letE ty v b) inst slots => inferLet wh inf chk ty v b inst slots
  | .thunk e inst slots =>
    match evalHeadArgs e ⟨inst, slots⟩ with
    | some (h, args) =>
      match inf h with
      | some Th => walkM wh inf chk Th args
      | none => none
    | none => none

mutual
/-- **`infer_val_full`**, without memo: the type value of a value, every check run. -/
def inferM : Nat → Val → Option TVal
  | 0, _ => none
  | n + 1, v => inferStep env (whnfM O env n) (inferM n) (checkM n) (inferIOM O env n) v
/-- **The comparison of an inferred type value with a type** (`check_arg`): conversion, or the
λ-against-`∀` check. -/
def checkM : Nat → Val → TVal → Val → Option Bool
  | 0, _, _, _ => none
  | _ + 1, _, .val ta, A => O.conv ta A
  | n + 1, a, .lamTy ty b inst slots, A =>
    checkLam O.conv (whnfM O env n) (inferM n) (checkM n) a ty b inst slots A
end

end Machine

theorem inferStep_sound {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    {wh : Val → Option Val} {inf : Val → Option TVal} {chk : Val → TVal → Val → Option Bool}
    {infv : Val → Option Val}
    (hwh : ∀ d, RedFn m d wh) (hinf : ∀ d, InfFn m d inf) (hchk : ∀ d, ChkFn m d chk)
    (hinfv : ∀ d, IoFn m d infv)
    {v : Val} {T : TVal} (hv : v.GoodAt env d) (h : inferStep env wh inf chk infv v = some T) :
    TClaim m.M d v.rb T ∧ T.GoodAt env d := by
  have spine : ∀ (hd : Val) (args : List Val), v.rb = Expr.mkAppN hd.rb (rbs args) →
      hd.GoodAt env d → Goods env d args →
      (match inf hd with
        | some Th => walkM wh inf chk Th args
        | none => none) = some T → TClaim m.M d v.rb T ∧ T.GoodAt env d := by
    intro hd args hrb hhd hargs h
    split at h
    · rename_i Th hTh
      obtain ⟨h1, h2⟩ := hinf d hd Th hhd hTh
      rw [hrb]
      exact walkM_sound m (hwh d) (hinf d) (hchk d) args Th T hd.rb h1 h2 hargs h
    · exact nomatch h
  unfold inferStep at h
  split at h
  · exact nomatch h
  · obtain rfl := Option.some.inj h
    exact ⟨fun φ => Infer.sort_sound, ⟨⟨trivial, rfl, trivial⟩, trivial⟩⟩
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact litType_sound m hin ht
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact constType_sound m ht
  · rename_i l ty
    obtain rfl := Option.some.inj h
    have hwf := hv.wf
    have hres := hv.res
    have hbl := hv.below
    rw [Val.WF] at hwf
    rw [Val.Res] at hres
    rw [Val.Below] at hbl
    refine ⟨fun φ => ?_, ⟨⟨hwf.1, hwf.2, hres⟩, hbl.2.mono (Nat.le_of_lt hbl.1) _⟩⟩
    rw [Val.rb]
    exact Infer.fvar_sound hbl.1
  · exact inferPi_sound m hwh hinf hv h
  · exact inferLam_sound m hwh hinf hv h
  · rename_i hd args
    obtain ⟨h1, h2⟩ := app_good_inv hv
    exact spine hd args (by rw [Val.rb]) h1 h2 h
  · exact inferProj_sound m (hwh d) (hinf d)
      (fun entry us hg φ => projGuardM_sound m hwh (guardRows_fn m hwh hinfv) hg φ) hv h
  · exact inferLet_sound m (hinf d) hv h
  · rename_i e inst slots _
    split at h
    · rename_i hd args hs
      obtain ⟨h1, h2, h3⟩ := Val.spine?_good (v := .thunk e inst slots) hv hs
      exact spine hd args h1 h2 h3 h
    · exact nomatch h

/-- **Inference and checking are sound**, at every fuel and at every depth, relative to an
oracle sound at every depth. -/
theorem infer_check_sound {O : Oracle} {env : Env} (m : EnvModel V env)
    (hin : ∀ φ, RulesInputs m φ) (hO : ∀ d, O.Sound m d) : ∀ n : Nat,
    (∀ d, InfFn m d (inferM O env n)) ∧ (∀ d, ChkFn m d (checkM O env n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun d v T _ h => ?_, fun d a Ta A _ _ _ _ h => ?_⟩
    · rw [inferM] at h; exact nomatch h
    · rw [checkM] at h; exact nomatch h
  | succ n ih =>
    obtain ⟨ihI, ihC⟩ := ih
    have hwh : ∀ d, RedFn m d (whnfM O env n) := fun d x y hx hxy =>
      whnf_sound m hin (hO d) hx hxy
    refine ⟨fun d v T hv h => ?_, fun d a Ta A ha hA hT hG h => ?_⟩
    · rw [inferM] at h
      exact inferStep_sound m hin hwh ihI ihC (inferIO_sound m hin hO n) hv h
    · cases Ta with
      | val ta =>
        rw [checkM] at h
        exact fun φ => ChkSem.of_infer (hT φ) ((hO d).conv hG hA h φ)
      | lamTy ty b inst slots =>
        rw [checkM] at h
        exact checkLam_sound m (fun d a b ha hb hab => (hO d).conv ha hb hab) hwh ihI ihC ha hA
          hT hG h

theorem inferM_sound {O : Oracle} {env : Env} (m : EnvModel V env) (hin : ∀ φ, RulesInputs m φ)
    (hO : ∀ d, O.Sound m d) {n : Nat} {v : Val} {T : TVal} (hv : v.GoodAt env d)
    (h : inferM O env n v = some T) : TClaim m.M d v.rb T ∧ T.GoodAt env d :=
  (infer_check_sound m hin hO n).1 d v T hv h

end NM

#print axioms NM.infer_check_sound
