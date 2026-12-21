import ConPanqueque.T.ViewAW
import ConRon.Arena.ExprOps
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# A first translated function: `getAppFn`

The twin's `getAppFn` (the head of an application spine, by fuel):

    | 0, _ => fail …
    | fuel + 1, h => do
      if h.tag == ETag.app then
        match ← viewApp h with
        | none => failDanglingE
        | some (f, _) => getAppFn fuel f
      else pure h

as a Pancake function `getAppFn(fu, h0)`, refined by hand with the `Spec` combinators. It is a loop down
the function positions (`specR_whileT`): while the handle is wide (an `app`), the fuel test, the wide-app
decode `eViewAW` and one step to the function; at the head, the fuel test and the dangling narrow-`app` test.
-/

namespace ConPanqueque.T.Ex

def fGetAppFn := ofString "getAppFn"
def pFu := ofString "fu"
def pH := ofString "h0"
def lX := ofString "x"

/-- Nonzero iff the handle word's tag is `app`: bit 30 (wide), or the narrow tag field 4. -/
def isAppE (e : ExpHOL 64) : ExpHOL 64 :=
  .op .or [.op .and [.shift .lsr e (.const 30), .const 1],
    .cmp .equal (.op .and [.shift .lsr e (.const 26), .const 31]) (.const 4)]

def isAppW (w : BitVec 64) : BitVec 64 := ((w >>> (30 : Nat)) &&& 1) ||| bw ((w >>> (26 : Nat)) &&& 31 = 4)

theorem isApp_iff (h : EIdx) : isAppW (Enc.idxW h) ≠ 0 ↔ h.tag = 4 := by
  have hw : (Enc.idxW h).toNat = h.word.toNat := by simp [Enc.idxW]
  have hlt : h.word.toNat < 2 ^ 32 := h.word.toNat_lt
  have e30 : ((Enc.idxW h >>> (30 : Nat)) &&& 1) = 0 ↔ ¬ (h.word.toNat / 1073741824 % 2 = 1) := by
    constructor
    · intro e c; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, hw, Nat.shiftRight_eq_div_pow] at this
      have e1 : (1 : BitVec 64).toNat = 2 ^ 1 - 1 := rfl
      rw [e1, Nat.and_two_pow_sub_one_eq_mod] at this; simp at this; omega
    · intro c; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, hw, Nat.shiftRight_eq_div_pow]
      have e1 : (1 : BitVec 64).toNat = 2 ^ 1 - 1 := rfl
      rw [e1, Nat.and_two_pow_sub_one_eq_mod]; simp; omega
  have hwide : h.isWide = true ↔ h.word.toNat / 1073741824 % 2 = 1 := by
    simp only [Idx.isWide, beq_iff_eq]
    constructor
    · intro c; have := congrArg UInt32.toNat c; simpa [UInt32.toNat_div, UInt32.toNat_mod] using this
    · intro c; apply UInt32.toNat_inj.mp; simpa [UInt32.toNat_div, UInt32.toNat_mod] using c
  have hn := narrow_app_iff h
  unfold isAppW
  rw [Ne, show (0 : BitVec 64) = 0#64 from rfl, BitVec.or_eq_zero_iff, ← show (0 : BitVec 64) = 0#64 from rfl, e30]
  by_cases hb : h.word.toNat / 1073741824 % 2 = 1
  · have hw' : h.isWide = true := hwide.mpr hb
    have ht : h.tag = 4 := by simp [Idx.tag, hw']
    simp [hb, ht]
  · have hw' : h.isWide = false := by cases c : h.isWide; rfl; exact absurd (hwide.mp c) hb
    by_cases h4 : (Enc.idxW h >>> (26 : Nat)) &&& 31 = 4
    · have e : bw ((Enc.idxW h >>> (26 : Nat)) &&& 31 = 4) = 1 := ite_eq_left h4
      rw [e]; simp [hb, (hn.mp h4).2]
    · have : ¬ h.tag = 4 := fun c => h4 (hn.mpr ⟨hw', c⟩)
      have e : bw ((Enc.idxW h >>> (26 : Nat)) &&& 31 = 4) = 0 := ite_eq_right h4
      rw [e]; simp [hb, this]

theorem eval_isApp {σ : Type} (t : PanSemStateFiniteExact 64 σ) (x : MlS) (w : BitVec 64)
    (hx : t.locals.lookup x = some (.val (.word w))) : T.EV t (isAppE (vv x)) = some (.val (.word (isAppW w))) := by
  unfold isAppE isAppW T.EV
  rw [eval_or2 t _ _ _ _ (eval_and2' t _ _ _ _ (eval_shr t _ _ _ (eval_vv t x _ hx) (by decide)) (eval_const t 1))
    (ConsLoop.eval_cmp_of t .equal _ _ _ 4 (eval_and2' t _ _ _ _ (eval_shr t _ _ _ (eval_vv t x _ hx) (by decide))
      (eval_const t 31)) (eval_const t 4))]
  simp only [show (30 : BitVec 64).toNat = 30 from rfl, show (26 : BitVec 64).toNat = 26 from rfl]
  by_cases h : (w >>> (26 : Nat)) &&& 31 = 4
  · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]

def getAppFnCore : ProgHOL 64 :=
  .ite (.cmp .equal (vv pFu) (.const 0)) hang
   (.ite (isAppE (vv pH))
     (.seq (.assign .local lFl (vv lFle))
     (.seq (.assign .local lDh (vv pH))
     (.seq eViewP
     (.seq (.assign .local lX (.load .one (vv lRp)))
     (.seq (.call (some (some (.local, lX), none)) fGetAppFn [.op .sub [vv pFu, .const 1], vv lX])
       (.return (vv lX)))))))
     (.return (vv pH)))

/-- The recursive core this function had before the loop (kept: `T/Ex/GetAppFn2.lean` proves it again in the
`Inv` style, as an example). -/
def getAppFnLocalsR : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, lX]

/-! ## The loop

`getAppFn(fu, h0)`: walk the function positions while the handle is wide (an `app`), viewing each with
`eViewAW`, counting the fuel down; then the twin's tests on the head (fuel left, not a narrow `app` handle, which
is dangling). -/

def lGk := ofString "gk"
def getAppFnLocals : List MlS := [lDh, lGk, lDt, lDi, lDc, lDn, lRp]

def eqZW (x : MlS) : ExpHOL 64 := .cmp .equal (vv x) (.const 0)
def wideE (x : MlS) : ExpHOL 64 := .op .and [.shift .lsr (vv x) (.const 30), .const 1]
def narrowAppE (x : MlS) : ExpHOL 64 := .cmp .equal (.op .and [.shift .lsr (vv x) (.const 26), .const 31]) (.const 4)

def getAppFnLoop : ProgHOL 64 :=
  .seq (.assign .local lDh (vv pH)) (.seq (.assign .local lGk (vv pFu))
  (.seq (.while (wideE lDh) (.seq (.ite (eqZW lGk) hang .skip) (.seq eViewAW
      (.seq (.assign .local lDh (.load .one (vv lRp))) (.assign .local lGk (.op .sub [vv lGk, .const 1]))))))
  (.seq (.ite (eqZW lGk) hang .skip)
  (.seq (.ite (narrowAppE lDh) hang .skip)
    (.return (vv lDh))))))

def getAppFnBody : ProgHOL 64 := prologue getAppFnLocals getAppFnLoop

section
variable {σ : Type}

def Entry (C : Ctx) (s : AState) (fuel : Nat) (h : EIdx) (u : PState σ) : Prop :=
  SR C s u ∧ u.locals.lookup pFu = some (.val (.word (BitVec.ofNat 64 fuel))) ∧
    u.locals.lookup pH = some (.val (.word (Enc.idxW h)))

def Post (C : Ctx) (s : AState) (a : EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  w = Enc.idxW a ∧ s' = s ∧ SR C s st

theorem post_locals (C : Ctx) (s : AState) : ∀ (a : EIdx) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    Post C s a w s' st → Post C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, sr_of_eq h3 rfl rfl rfl rfl⟩

theorem ofNat_succ_sub_one (n : Nat) : BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n := by
  rw [← BitVec.ofNat_add_ofNat]; exact BitVec.add_sub_cancel _ _

theorem ofNat_ne_zero (n : Nat) (h0 : n ≠ 0) (h : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0 := by
  intro e; have := congrArg BitVec.toNat e; simp at this; omega

theorem sev_eqZ (Γ : Env) (x : MlS) (k : Nat) (hk : k < 2 ^ 64) (hx : Γ.get x = some (BitVec.ofNat 64 k)) :
    sev Γ (eqZW x) = some (if k = 0 then 1 else 0) := by
  simp only [eqZW, sev, vv, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases h : k = 0
  · subst h; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · have := ofNat_ne_zero k h hk
    simp [h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact this

/-- `if x = 0 then hang`: afterwards `k ≠ 0`. -/
theorem step_nz {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (x : MlS) (k : Nat) (hk : k < 2 ^ 64)
    (hx : Γ.get x = some (BitVec.ofNat 64 k)) :
    Step (Inv (σ := σ) C s Γ M D) (.ite (eqZW x) hang .skip) (fun t => Inv C s Γ M D t ∧ k ≠ 0) :=
  step_ifW _ _ (sev_eqZ Γ x k hk hx) (fun _ => step_hangW)
    (fun hz => step_mono' step_skipW (fun t ht => ⟨ht, fun e => by simp [e] at hz⟩))

theorem specR_pure {α : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} {p : Prop} (h : p → SpecR P c s m R) :
    SpecR (fun t => P t ∧ p) c s m R := fun t ⟨ht, hp⟩ => h hp t ht

theorem inv_dropMemW {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {t : PState σ}
    (h : Inv C s Γ M D t) : Inv C s Γ [] D t := ⟨h.sr, h.env, fun _ _ h => absurd h (by simp), h.decl⟩

theorem getAppFn_wide (k : Nat) (h f a : EIdx) (s : AState) (hw : h.isWide = true)
    (hv : s.store.viewApp h = some (f, a)) : getAppFn (k + 1) h s = getAppFn k f s := by
  rw [getAppFn]
  have ht : (h.tag == ETag.app) = true := by simp [wide_tag h hw, ETag.app]
  simp only [ht, ↓reduceIte]
  show (ConRon.Arena.viewApp h >>= fun r => match r with
    | none => failDanglingE
    | some (f, _) => getAppFn k f) s = _
  simp only [bind, StateT.bind, viewApp_run, hv]
  rfl

theorem getAppFn_head (k : Nat) (h : EIdx) (s : AState) (ht : h.tag ≠ 4) : getAppFn (k + 1) h s = .ok (h, s) := by
  rw [getAppFn]
  have : (h.tag == ETag.app) = false := by simp [ETag.app, ht]
  simp only [this, Bool.false_eq_true, ↓reduceIte]; rfl

abbrev DF : List MlS := ctxLocals ++ getAppFnLocals

/-- The loop's points: the fuel `k` and the handle `h'` still to walk, `getAppFn k h'` still to run. -/
def LP (C : Ctx) (s : AState) (pt : LoopPt EIdx) : Prop :=
  C = pt.C ∧ s = pt.s ∧ ∃ k h', k < 2 ^ 64 ∧ pt.m = getAppFn k h' ∧ pt.Γ.get lFle = some C.FLe ∧
    pt.Γ.get lDir = some C.L.DIR ∧ pt.Γ.get lDh = some (Enc.idxW h') ∧ pt.Γ.get lGk = some (BitVec.ofNat 64 k)

theorem getAppFn_spec (C : Ctx)
    (_hcode : C.code.lookup fGetAppFn = some ([(pFu, .one), (pH, .one)], getAppFnBody, .one)) :
    ∀ fuel (h : EIdx) (s : AState), fuel < 2 ^ 64 →
      SpecR (Entry (σ := σ) C s fuel h) getAppFnBody s (getAppFn fuel h) (Post C s) := by
  intro fuel h s hf
  let Γp : Env := [(pFu, BitVec.ofNat 64 fuel), (pH, Enc.idxW h)]
  have hpre : ∀ t, Entry (σ := σ) C s fuel h t → Pre C s Γp t := by
    intro t ⟨hsr, hfu, hh⟩
    refine ⟨hsr, fun x v hx => ?_⟩
    simp only [Γp, Env.get] at hx
    split at hx
    · rename_i e; subst e; simp at hx; subst hx; exact hfu
    split at hx
    · rename_i e; subst e; simp at hx; subst hx; exact hh
    · simp at hx
  refine specR_mono (P := Pre C s Γp) ?_ hpre (fun _ _ _ _ h => h)
  refine specR_prologue (post_locals C s) (fun x hx => ?_) ?_
  · simp only [getAppFnLocals, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide [ctxEnv, Env.get, Γp]
  let Γ0 : Env := ctxEnv C ++ Γp
  have g0 : ∀ x, x ∈ [lFle, lDir] → Γ0.get x = (ctxEnv C).get x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp +decide [Γ0, ctxEnv, Env.get]
  unfold getAppFnLoop
  refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) (by simp +decide [Γ0, ctxEnv, Env.get, Γp, sev, vv]) ?_
  refine specR_assignI lGk (vv pFu) (BitVec.ofNat 64 fuel) (by decide)
    (by simp +decide [Γ0, ctxEnv, Env.get, Γp, sev, vv]) ?_
  let Γ1 : Env := (lGk, BitVec.ofNat 64 fuel) :: (lDh, Enc.idxW h) :: Γ0
  have hp0 : LP C s ⟨C, s, Γ1, getAppFn fuel h⟩ :=
    ⟨rfl, rfl, fuel, h, hf, rfl, by simp +decide [Γ1, Γ0, ctxEnv, Env.get], by simp +decide [Γ1, Γ0, ctxEnv, Env.get],
      by simp +decide [Γ1, Env.get], by simp +decide [Γ1, Env.get]⟩
  refine (specR_whileT (σ := σ) (D := DF) (LP C s) ⟨C, s, Γ1, getAppFn fuel h⟩ hp0 ?_ : _)
  rintro ⟨pC, ps, pΓ, pm⟩ ⟨hC, hs, k, h', hk, hm, gfl, gdir, gdh, ggk⟩ _
  simp only at hC hs hm gfl gdir gdh ggk ⊢
  subst hC hs hm
  have hwv : sev pΓ (wideE lDh) = some (bw (h'.isWide = true)) := by
    simp only [wideE, sev, vv, gdh, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      show (30 : BitVec 64).toNat < 64 from by decide, ↓reduceIte, Option.map_some]
    rw [idxW_wide]
  refine ⟨_, hwv, fun hw0 => ?_, fun hw1 => ?_⟩
  · -- the head: not wide
    have hnw : h'.isWide = false := by
      cases c : h'.isWide
      · rfl
      · simp [bw, c] at hw0
    refine specR_step (step_nz lGk k hk ggk) (specR_pure fun hk0 => ?_)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hna : sev pΓ (narrowAppE lDh) = some (bw ((Enc.idxW h' >>> (26 : Nat)) &&& 31 = 4)) := by
      simp only [narrowAppE, sev, vv, gdh, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        show (26 : BitVec 64).toNat < 64 from by decide, ↓reduceIte, Option.map_some]
      by_cases e : (Enc.idxW h' >>> (26 : Nat)) &&& 31 = 4
      · simp [e, bw, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      · simp [e, bw, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    refine specR_step (step_ifW _ _ hna (fun _ => step_hangW) (fun hz => step_mono' step_skipW
      (fun t ht => (⟨ht, hz⟩ : Inv C s pΓ [] DF t ∧ _)))) (specR_pure fun hz => ?_)
    have hn4 : ¬ ((Enc.idxW h' >>> (26 : Nat)) &&& 31 = 4) := by
      intro e; unfold bw at hz; rw [if_pos e] at hz; exact absurd hz (by decide)
    have ht4 : h'.tag ≠ 4 := fun e => hn4 ((narrow_app_iff h').mpr ⟨hnw, e⟩)
    refine specR_congr (m' := pure h') (getAppFn_head k' h' s ht4) ?_
    exact specR_returnI (vv lDh) (Enc.idxW h') (by simp [sev, vv, gdh])
      (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · -- an `app`: one step down the function position
    have hw : h'.isWide = true := by
      cases c : h'.isWide
      · simp [bw, c] at hw1
      · rfl
    refine step_seq (step_nz lGk k hk ggk) (step_pure fun hk0 => ?_)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine step_seq (step_viewAW h' hw gdh gfl gdir (by decide)) ?_
    rintro t ⟨f, a, P, hv, ht⟩
    let Γv : Env := (lRp, P) :: pΓ.kill awOut
    have gk : ∀ y, y ∉ awOut → y ≠ lRp → Γv.get y = pΓ.get y := by
      intro y h1 h2; simp only [Γv, Env.get, if_neg h2]; exact Env.get_kill_of _ _ _ h1
    let Γa : Env := (lDh, Enc.idxW f) :: Γv
    have s1 := step_loadI (C := C) (s := s) (Γ := Γv) (M := (P, Enc.idxW f) :: (P + 8, Enc.idxW a) :: [])
      (D := DF) (σ := σ) lDh (vv lRp) P (Enc.idxW f) (by decide) (by simp [sev, vv, Γv, Env.get]) (by simp)
    have s2 := step_assignI (C := C) (s := s) (Γ := Γa) (M := (P, Enc.idxW f) :: (P + 8, Enc.idxW a) :: [])
      (D := DF) (σ := σ) lGk (.op .sub [vv lGk, .const 1]) (BitVec.ofNat 64 k') (by decide) (by
        simp only [sev, vv, Γa, Env.get, show lGk ≠ lDh from by decide, ↓reduceIte, Option.bind_eq_bind,
          Option.pure_def]
        rw [gk _ (by decide) (by decide), ggk]; simp only [Option.bind_some, Option.some.injEq]
        exact ofNat_succ_sub_one k')
    rcases (step_seq s1 s2) t ht with hst | ⟨hn, hq⟩
    · exact Or.inl hst
    refine Or.inr ⟨hn, ⟨C, s, (lGk, BitVec.ofNat 64 k') :: Γa, getAppFn k' f⟩, ⟨rfl, rfl, k', f, by omega, rfl, ?_, ?_, ?_, ?_⟩,
      (getAppFn_wide k' h' f a s hw hv).symm, inv_dropMemW hq⟩
    · simp only [Γa, Env.get, show lFle ≠ lGk from by decide, show lFle ≠ lDh from by decide, ↓reduceIte]
      rw [gk _ (by decide) (by decide)]; exact gfl
    · simp only [Γa, Env.get, show lDir ≠ lGk from by decide, show lDir ≠ lDh from by decide, ↓reduceIte]
      rw [gk _ (by decide) (by decide)]; exact gdir
    · simp [Γa, Env.get, show lDh ≠ lGk from by decide]
    · simp [Env.get]

end

end ConPanqueque.T.Ex
