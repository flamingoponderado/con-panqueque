import ConPanqueque.T.Core.Unfold
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `recMajorEta`, `rulesNeverZero`: a flag of the family a recursor's rules build

Both read the first rule's constructor's family record; `recMajorEta` answers its η flag and wants exactly one rule,
`rulesNeverZero` its never-zero flag and wants at least one. One Pancake body with a static switch; the argument is
the block of rule pointers. Two environment lookups, no knot call.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot
open ConPanqueque.V.Enc

def rmfR := ofString "rfl_r"
def rmfN := ofString "rfl_n"
def rmfP := ofString "rfl_p"
def rmfC := ofString "rfl_c"
def rmfW := ofString "rfl_w"
def rmfQ := ofString "rfl_q"
def rmfT := ofString "rfl_t"
def rmfX := ofString "rfl_x"
def fRme := ofString "recMajorEta"
def fRnz := ofString "rulesNeverZero"

def rmfParams : List MlS := [rmfR]
def rmfLocals : List MlS := [rmfN, rmfP, rmfC, rmfW, rmfQ, rmfT, rmfX]

/-- `x := EH[q + i]; rest`. -/
def rmfLoad (x q : MlS) (i : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.op .add [vv q, .const (BitVec.ofNat 64 (8 * i))]))) rest

/-- `one`: exactly one rule and the η flag (`recMajorEta`); else the never-zero flag (`rulesNeverZero`). -/
def rmfBody (one : Bool) (C : Ctx) : ProgHOL 64 := prologue rmfLocals
  (rmfLoad rmfN rmfR 0
  (.ite (if one then .cmp .notEqual (vv rmfN) (.const 1) else .cmp .equal (vv rmfN) (.const 0)) (.return (.const 0))
  (rmfLoad rmfP rmfR 1 (rmfLoad rmfC rmfP 0
  (envFindP C rmfW (vv rmfC)
  (.ite (.cmp .equal (vv rmfW) (.const 0)) (.return (.const 0))
  (.seq (.assign .local rmfQ (.op .sub [vv rmfW, .const 1]))
  (rmfLoad rmfT rmfQ 0
  (.ite (.cmp .notEqual (vv rmfT) (.const 4)) (.return (.const 0))
  (rmfLoad rmfC rmfQ 6
  (envFindP C rmfW (vv rmfC)
  (.ite (.cmp .equal (vv rmfW) (.const 0)) (.return (.const 0))
  (.seq (.assign .local rmfQ (.op .sub [vv rmfW, .const 1]))
  (rmfLoad rmfT rmfQ 0
  (.ite (.cmp .notEqual (vv rmfT) (.const 3)) (.return (.const 0))
  (rmfLoad rmfX rmfQ (if one then 4 else 9) (.return (vv rmfX))))))))))))))))))

abbrev rmeBody (C : Ctx) : ProgHOL 64 := rmfBody true C
abbrev rnzBody (C : Ctx) : ProgHOL 64 := rmfBody false C

/-- The twin's reader, one definition. -/
def rmfTwin (one : Bool) (fe : IFEnv) (rules : List IRecRule) : Bool :=
  if one then recMajorEta fe rules else rulesNeverZero fe rules

theorem rmfTwin_nil (one : Bool) (fe : IFEnv) : rmfTwin one fe [] = false := by cases one <;> rfl

theorem rmfTwin_two (fe : IFEnv) (a b : IRecRule) (l : List IRecRule) : rmfTwin true fe (a :: b :: l) = false := rfl

theorem rmfTwin_cons (one : Bool) (fe : IFEnv) (rl : IRecRule) (rs : List IRecRule) (h : one = true → rs = []) :
    rmfTwin one fe (rl :: rs) = match fe.find? rl.ctor with
      | some (.ctorInfo _ _ _ T) => match fe.find? T with
        | some (.indInfo _ caps) => if one then caps.eta else caps.neverZero
        | _ => false
      | _ => false := by
  cases one
  · simp only [rmfTwin, Bool.false_eq_true, ↓reduceIte, rulesNeverZero]
    rcases fe.find? rl.ctor with _ | ci
    · rfl
    cases ci
    case ctorInfo cv np nf T =>
      dsimp only [ctorFamily]
      rcases fe.find? T with _ | ci2
      · rfl
      · cases ci2 <;> rfl
    all_goals rfl
  · rw [h rfl]; rfl

section
variable {σ : Type}

theorem rmf_loadI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (x q : MlS) (o i : Nat) (w : BitVec 64)
    (hx : x ∈ D) (hq : Γ.get q = some (ecell C o)) (hw : C.EH[o + i]? = some w)
    (hk : SpecR (Inv C s ((x, w) :: Γ) M D) rest s m R) : SpecR (Inv C s Γ M D) (rmfLoad x q i rest) s m R := by
  unfold rmfLoad
  exact specR_envLoadI x _ (o + i) w hx (by simp only [sev, sev_vv, hq]; exact congrArg some (ecell_add C o i)) hw hk

theorem rmf_spec (one : Bool) (C : Ctx) (hok : CtxOK C)
    (hmg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one))
    (hmp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one))
    (s : AState) (rw : BitVec 64) (rules : List IRecRule) (hr : RulesE C.EB C.EH rw rules) :
    SpecR (σ := σ) (Pre C s (rmfParams.zip [rw])) (rmfBody one C) s (pure (rmfTwin one C.fe rules)) (PostB C) := by
  refine specR_prologue (postB_locals C) (Knot.params_none C rmfLocals rmfParams _ (by decide) (by decide)) ?_
  obtain ⟨o, rfl, h0, hrs⟩ := hr
  have hret : ∀ (b : Bool) {Γ : Env} {M : Mem} {D : List MlS} (e : ExpHOL 64), sev Γ e = some (boolW b) →
      SpecR (σ := σ) (Inv C s Γ M D) (.return e) s (pure b) (PostB C) :=
    fun b Γ M D e he => specR_returnI _ (boolW b) he
      (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine rmf_loadI rmfN rmfR o 0 _ (by decide) (by simp +decide [Env.get, rmfParams, ctxEnv]; rfl) h0 ?_
  have hlen : rules.length < 2 ^ 63 ∨ rules.length ≥ 2 ^ 63 := by omega
  refine specR_atEntry fun t ht => ?_
  have hsmall : rules.length < 2 ^ 61 := by
    have h2 := ht.sr.env.1.len; have h3 := hok.envLay
    rcases Nat.eq_zero_or_pos rules.length with h | h
    · omega
    · obtain ⟨q, hq, _⟩ := hrs (rules.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp hq).1; omega
  rcases rules with _ | ⟨rl, rs⟩
  · rw [rmfTwin_nil]
    refine specR_ifI _ 1 (by cases one <;> simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact hret false _ rfl
  by_cases h1 : one = true ∧ rs ≠ []
  · obtain ⟨rfl, hne⟩ := h1
    obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [rmfTwin_two]
    have hn : BitVec.ofNat 64 (rl :: b :: l).length ≠ 1#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this hsmall; omega
    refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; simpa using hn)
      (fun _ => hret false _ rfl) (fun h => absurd h (by decide))
  have h1' : one = true → rs = [] := fun h => Classical.byContradiction fun hc => h1 ⟨h, hc⟩
  have hn : BitVec.ofNat 64 (rl :: rs).length ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e; simp at this hsmall; omega
  refine specR_ifI _ 0 (by
    cases one
    · simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; simpa using hn
    · simp [sev, h1' rfl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
  obtain ⟨p, hp, hrl, _⟩ := hrs 0 (by simp)
  refine rmf_loadI rmfP rmfR o 1 _ (by decide) (by simp +decide [Env.get, rmfParams, ctxEnv]; rfl) (by simpa using hp) ?_
  refine rmf_loadI rmfC rmfP p 0 _ (by decide) (by simp; rfl) hrl ?_
  rw [rmfTwin_cons one C.fe rl rs h1']
  dsimp only [List.getElem_cons_zero]
  refine specR_envFindI hok hmg hmp rmfW (vv rmfC) rl.ctor (by decide) (by simp) (by simp +decide [Env.get, rmfParams, ctxEnv] <;> rfl) ?_
  have hrel := find_rel hok rl.ctor
  revert hrel
  rcases hfind : C.fe.find? rl.ctor with _ | ci
  · intro hrel; simp only at hrel; rw [hrel]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact hret false _ rfl
  intro ⟨q, hm, hci⟩
  rw [hm]
  have hoE : q < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI rmfQ _ (ecell C q) (by decide) (by simp [sev, optWG]; exact BitVec.add_sub_cancel _ _) ?_
  refine rmf_loadI rmfT rmfQ q 0 _ (by decide) (by simp) (UD.cie_tag hci) ?_
  cases ci
  case ctorInfo cv np nf T =>
    refine specR_ifI _ 0 (by simp [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    obtain ⟨_, _, _, _, hT⟩ := hci
    refine rmf_loadI rmfC rmfQ q 6 _ (by decide) (by simp +decide [Env.get]) hT ?_
    dsimp only
    refine specR_envFindI hok hmg hmp rmfW (vv rmfC) T (by decide) (by simp) (by simp +decide [Env.get, rmfParams, ctxEnv] <;> rfl) ?_
    have hrel := find_rel hok T
    revert hrel
    rcases hfind2 : C.fe.find? T with _ | ci2
    · intro hrel; simp only at hrel; rw [hrel]
      refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      exact hret false _ rfl
    intro ⟨q2, hm2, hci2⟩
    rw [hm2]
    have hoE2 : q2 < C.EN := Nat.lt_of_lt_of_le (cie_lt hci2) ht.sr.env.1.len
    refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE2)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI rmfQ _ (ecell C q2) (by decide) (by simp [sev, optWG]; exact BitVec.add_sub_cancel _ _) ?_
    refine rmf_loadI rmfT rmfQ q2 0 _ (by decide) (by simp) (UD.cie_tag hci2) ?_
    cases ci2
    case indInfo cvT caps =>
      refine specR_ifI _ 0 (by simp [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
        (fun _ => ?_)
      obtain ⟨_, _, het, _, _, _, _, hnz⟩ := hci2
      dsimp only
      cases one
      · refine rmf_loadI rmfX rmfQ q2 9 _ (by decide) (by simp +decide [Env.get]) hnz ?_
        exact hret _ _ (by simp)
      · refine rmf_loadI rmfX rmfQ q2 4 _ (by decide) (by simp +decide [Env.get]) het ?_
        exact hret _ _ (by simp)
    all_goals
      refine specR_ifI _ 1 (by simp [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
        (fun h => absurd h (by decide))
      exact hret false _ rfl
  all_goals
    refine specR_ifI _ 1 (by simp [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact hret false _ rfl

end

end ConPanqueque.T.WC
