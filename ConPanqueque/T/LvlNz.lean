import ConPanqueque.T.LvlComb
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `isNeverZero`, and the split parameter

`lvlNz(l)`: con-leche's `isNeverZero`. `lvlSpl(l)`: `0` when `l` has no `imax`, else one more than the name
handle of the parameter `leqX` splits on; `lvlZp` finds it below the `imax`, and stops where there is none.
-/

namespace ConPanqueque.T.LLeq
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExM ConPanqueque.T.LEq
open ConPanqueque.T.LComb

section
variable {σ : Type}

def PostNat (C : Ctx) (a : Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  w = BitVec.ofNat 64 a ∧ SR C s' st

theorem postNat_locals (C : Ctx) : ∀ (a : Nat) w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostNat C a w s' st → PostNat C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩

theorem callNat_spec {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Nat → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs) (o : Nat)
    (hspec : SpecR (Pre (σ := σ) C s (ps.zip vs)) B s (pure o) (PostNat C))
    (hk : SpecR (Inv C s ((x, BitVec.ofNat 64 o) :: Γ) [] D) rest s (k o) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s (pure o >>= k) R := by
  refine specR_callNIM x f ps es B vs hnd hl hx hC hes (fun a w s' st => s' = s ∧ a = o ∧ PostNat C a w s' st)
    (fun _ _ _ _ hp => hp.2.2.2)
    (fun u hu _ hlk => by
      have H0 : SpecR (· = u) B s (pure o : AM Nat) (PostNat C) :=
        fun w hw => by subst hw; exact hspec _ (pre_of_lookups hu ps vs hl hlk)
      refine specR_mono (specR_run H0) (fun _ h => h) (fun a w s' st hp => ?_)
      obtain ⟨hrun, hp⟩ := hp
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      exact ⟨hrun.2.symm, hrun.1.symm, hp⟩)
    (fun a w s' st ⟨hs, ha, hw, _⟩ => by subst hs ha hw; exact hk)

end

def eqC (x : MlS) (k : Nat) : ExpHOL 64 := .cmp .equal (vv x) (.const (BitVec.ofNat 64 k))

section
variable {σ : Type}

theorem specR_ifEq {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (a b : Nat) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (hx : Γ.get x = some (BitVec.ofNat 64 a))
    (h1 : a = b → SpecR (Inv C s Γ M D) c1 s m R) (h2 : a ≠ b → SpecR (Inv C s Γ M D) c2 s m R) :
    SpecR (Inv C s Γ M D) (.ite (eqC x b) c1 c2) s m R := by
  by_cases e : a = b
  · subst e
    exact specR_ifI _ 1 (by simp [eqC, sev, hx, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => h1 rfl)
      (fun h => absurd h (by decide))
  · exact specR_ifI _ 0 (by simp [eqC, sev, hx, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, word_eq_iff a b ha hb, e])
      (fun h => absurd rfl h) (fun _ => h2 e)

theorem params_noneS (va : BitVec 64) (C : Ctx) :
    ∀ x, x ∈ lvlLocals → (ctxEnv C ++ [(pLa, va)]).get x = none := by
  intro x hx
  simp only [lvlLocals, inst1Locals, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end

def fNz := ofString "lvlNz"
def fZp := ofString "lvlZp"
def fSpl := ofString "lvlSpl"

/-- `return f(child)` for the child at `lY + off`. -/
def tailKid (f : MlS) (off : Nat) : ProgHOL 64 :=
  .seq (.assign .local lD1 (.load .one (.op .add [vv lY, .const (BitVec.ofNat 64 (8 * off))])))
  (.seq (.call (some (some (.local, lW), none)) f [vv lD1]) (.return (vv lW)))

def viewBody (rest : ProgHOL 64) : ProgHOL 64 :=
  prologue lvlLocals (.seq (.assign .local lQ (vv pLa)) (lvViewP rest))

/-- Both children: `f` at the first, and at the second when the first answers `0`. -/
def orKids (f : MlS) : ProgHOL 64 :=
  .seq (.assign .local lD1 (.load .one (.op .add [vv lY, .const (BitVec.ofNat 64 (8 * 0))])))
  (.seq (.assign .local lB (.load .one (.op .add [vv lY, .const (BitVec.ofNat 64 (8 * 1))])))
  (.seq (.call (some (some (.local, lW), none)) f [vv lD1])
  (.ite (eqC lW 0) (.seq (.call (some (some (.local, lW), none)) f [vv lB]) (.return (vv lW))) (.return (vv lW)))))

def nzBody : ProgHOL 64 :=
  viewBody (.ite (eqC lX 1) (.return (.const 1))
    (.ite (eqC lX 2) (orKids fNz) (.ite (eqC lX 3) (tailKid fNz 1) (.return (.const 0)))))

def zpBody : ProgHOL 64 :=
  viewBody (.ite (eqC lX 4) (.seq (.assign .local lD1 (.load .one (vv lY))) (.return (.op .add [vv lD1, .const 1])))
    (.ite (eqC lX 2) (tailKid fZp 0) (.ite (eqC lX 3) (tailKid fZp 1) hang)))

def splBody : ProgHOL 64 :=
  viewBody (.ite (eqC lX 1) (tailKid fSpl 0)
    (.ite (eqC lX 2) (orKids fSpl) (.ite (eqC lX 3) (tailKid fZp 1) (.return (.const 0)))))

section
variable {σ : Type}

/-- A word-valued function whose answer satisfies `Q`. -/
def PostW (C : Ctx) (Q : BitVec 64 → Prop) (_ : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  Q w ∧ SR C s' st

theorem postW_locals (C : Ctx) (Q : BitVec 64 → Prop) : ∀ (a : Unit) w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostW C Q a w s' st → PostW C Q a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩

theorem callW_spec {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (Q : BitVec 64 → Prop)
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hspec : SpecR (Pre (σ := σ) C s (ps.zip vs)) B s (pure ()) (PostW C Q))
    (hk : ∀ w, Q w → SpecR (Inv C s ((x, w) :: Γ) [] D) rest s k R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s k R := by
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => k) (by simp) ?_
  refine specR_callNIM x f ps es B vs hnd hl hx hC hes (fun a w s' st => s' = s ∧ PostW C Q a w s' st)
    (fun _ _ _ _ hp => hp.2.2)
    (fun u hu _ hlk => by
      have H0 : SpecR (· = u) B s (pure () : AM Unit) (PostW C Q) :=
        fun w hw => by subst hw; exact hspec _ (pre_of_lookups hu ps vs hl hlk)
      refine specR_mono (specR_run H0) (fun _ h => h) (fun a w s' st hp => ?_)
      obtain ⟨hrun, hp⟩ := hp
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      exact ⟨hrun.2.symm, hp⟩)
    (fun a w s' st ⟨hs, hw, _⟩ => by subst hs; exact hk w hw)

theorem viewBody_spec (C : Ctx) (hok : CtxOK C) (H : List (BitVec 64)) (w : BitVec 64) (l : ConLeche.Level)
    (s : AState) (hl : LRep C.HB H s.store.ls w l) (rest : ProgHOL 64) (Q : BitVec 64 → Prop)
    (hk : ∀ (Γ1 : Env) (M1 : Mem) (Pc : BitVec 64), Γ1.get lX = some (BitVec.ofNat 64 (ltag l)) →
      Γ1.get lY = some Pc → LKids C.HB H s.store.ls Pc M1 l →
      SpecR (Inv (σ := σ) (ctxH C H) s Γ1 M1 DL) rest s (pure ()) (PostW (ctxH C H) Q)) :
    SpecR (Pre (σ := σ) (ctxH C H) s [(pLa, w)]) (viewBody rest) s (pure ()) (PostW (ctxH C H) Q) := by
  refine specR_prologue (postW_locals _ _) (params_noneS _ _) ?_
  refine specR_assignI lQ (vv pLa) w (by decide) (by simp +decide [ctxEnv]) ?_
  exact specR_lvViewI (C := ctxH C H) (ctxOK_H hok H) w l (by simp) hl (by simp +decide [ctxEnv] <;> rfl)
    (by simp +decide [ctxEnv] <;> rfl) lvScratch_DL (fun Γ1 M1 Pc _ hx1 hy1 _ hk1 => hk Γ1 M1 Pc hx1 hy1 hk1)

theorem tailKid_spec {C : Ctx} {s : AState} {Γ : Env} {M : Mem} (f : MlS) (B : ProgHOL 64) (off : Nat)
    (hC : C.code.lookup f = some ([(pLa, .one)], B, .one)) (Pc wk : BitVec 64) (hy : Γ.get lY = some Pc)
    (hm : (Pc + BitVec.ofNat 64 (8 * off), wk) ∈ M) (Q Q' : BitVec 64 → Prop)
    (hspec : SpecR (Pre (σ := σ) C s [(pLa, wk)]) B s (pure ()) (PostW C Q')) (hq : ∀ w, Q' w → Q w) :
    SpecR (Inv (σ := σ) C s Γ M DL) (tailKid f off) s (pure ()) (PostW C Q) := by
  unfold tailKid
  refine specR_loadI' lD1 _ (Pc + BitVec.ofNat 64 (8 * off)) _ wk (by decide) (by simp [sev, hy]) rfl hm ?_
  refine callW_spec Q' lW f [pLa] [vv lD1] B [wk] (by decide) rfl (by decide) hC ⟨by simp, trivial⟩ hspec
    (fun w hw => ?_)
  exact specR_returnI (vv lW) w (by simp) (fun t ht => ⟨hq w hw, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem orKids_spec {C : Ctx} {s : AState} {Γ : Env} {M : Mem} (f : MlS) (B : ProgHOL 64)
    (hC : C.code.lookup f = some ([(pLa, .one)], B, .one)) (Pc w1 w2 : BitVec 64) (hy : Γ.get lY = some Pc)
    (h1 : (Pc + BitVec.ofNat 64 (8 * 0), w1) ∈ M) (h2 : (Pc + BitVec.ofNat 64 (8 * 1), w2) ∈ M)
    (Q Q1 Q2 : BitVec 64 → Prop)
    (s1 : SpecR (Pre (σ := σ) C s [(pLa, w1)]) B s (pure ()) (PostW C Q1))
    (s2 : SpecR (Pre (σ := σ) C s [(pLa, w2)]) B s (pure ()) (PostW C Q2))
    (hq1 : ∀ w, w ≠ 0 → Q1 w → Q w) (hq2 : ∀ w, Q1 0 → Q2 w → Q w) :
    SpecR (Inv (σ := σ) C s Γ M DL) (orKids f) s (pure ()) (PostW C Q) := by
  unfold orKids
  refine specR_loadI' lD1 _ (Pc + BitVec.ofNat 64 (8 * 0)) _ w1 (by decide) (by simp [sev, hy]) rfl h1 ?_
  refine specR_loadI' lB _ (Pc + BitVec.ofNat 64 (8 * 1)) _ w2 (by decide) (by simp +decide [sev, hy]) rfl h2 ?_
  refine callW_spec Q1 lW f [pLa] [vv lD1] B [w1] (by decide) rfl (by decide) hC ⟨by simp +decide, trivial⟩ s1
    (fun w hw => ?_)
  by_cases e : w = 0
  · subst e
    refine specR_ifI _ 1 (by simp [eqC, sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    refine callW_spec Q2 lW f [pLa] [vv lB] B [w2] (by decide) rfl (by decide) hC ⟨by simp +decide, trivial⟩ s2
      (fun w' hw' => ?_)
    exact specR_returnI (vv lW) w' (by simp) (fun t ht => ⟨hq2 w' hw hw', sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  · refine specR_ifI _ 0 (by simp [eqC, sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact e) (fun h => absurd rfl h)
      (fun _ => ?_)
    exact specR_returnI (vv lW) w (by simp) (fun t ht => ⟨hq1 w e hw, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem ret_postW {C : Ctx} {s : AState} {Γ : Env} {M : Mem} (e : ExpHOL 64) (w : BitVec 64) (he : sev Γ e = some w)
    {Q : BitVec 64 → Prop} (hq : Q w) :
    SpecR (Inv (σ := σ) C s Γ M DL) (.return e) s (pure ()) (PostW C Q) :=
  specR_returnI e w he (fun _t ht => ⟨hq, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem nzW_spec (C : Ctx) (hok : CtxOK C) (hcZn : C.code.lookup fNz = some ([(pLa, .one)], nzBody, .one)) :
    ∀ (l : ConLeche.Level) (H : List (BitVec 64)) (w : BitVec 64) (s : AState), LRep C.HB H s.store.ls w l →
      SpecR (Pre (σ := σ) (ctxH C H) s [(pLa, w)]) nzBody s (pure ())
        (PostW (ctxH C H) (· = BitVec.ofNat 64 (ConLeche.Level.isNeverZero l).toNat)) := by
  intro l
  induction l with
  | zero | param _ =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 1 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 2 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 3 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    exact ret_postW (.const 0) 0 rfl rfl
  | succ u ih =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 1 (by simp +decide [ltag]) (by decide) hx (fun _ => ?_) (fun e => by simp [ltag] at e)
    exact ret_postW (.const 1) 1 rfl rfl
  | max u v ihu ihv =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 1 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 2 (by simp +decide [ltag]) (by decide) hx (fun _ => ?_) (fun e => by simp [ltag] at e)
    obtain ⟨wu, wv, m1, m2, r1, r2⟩ := hk
    refine orKids_spec (C := ctxH C H) fNz nzBody hcZn Pc wu wv hy m1 m2 _ _ _ (ihu H wu s r1) (ihv H wv s r2)
      (fun w hw e => ?_) (fun w e e' => ?_)
    · subst e; simp only [ConLeche.Level.isNeverZero]
      cases hu : ConLeche.Level.isNeverZero u
      · rw [hu] at hw; exact absurd rfl hw
      · rfl
    · simp only [ConLeche.Level.isNeverZero]; subst e'
      cases hu : ConLeche.Level.isNeverZero u
      · simp
      · rw [hu] at e; exact absurd e (by decide)
  | imax u v ihu ihv =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 1 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 2 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 3 (by simp +decide [ltag]) (by decide) hx (fun _ => ?_) (fun e => by simp [ltag] at e)
    obtain ⟨wu, wv, m1, m2, r1, r2⟩ := hk
    exact tailKid_spec (C := ctxH C H) fNz nzBody 1 hcZn Pc wv hy m2 _ _ (ihv H wv s r2) (fun w h => h)

/-- One more than the handle of `p`. -/
def IsNm (s : AState) (p : ConLeche.Name) (w : BitVec 64) : Prop :=
  ∃ (nh : NIdx) (f : Nat), w = Enc.idxW nh + 1 ∧ denoteNAux s.store.ls.ns f nh = some p

theorem isNm_ne {s : AState} {p : ConLeche.Name} {w : BitVec 64} (h : IsNm s p w) : w ≠ 0 := by
  obtain ⟨nh, f, rfl, -⟩ := h
  have := idxW_lt32 nh
  intro e
  have e' := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, show (0 : BitVec 64).toNat = 0 from rfl] at e'
  omega

theorem zpW_spec (C : Ctx) (hok : CtxOK C) (hcZp : C.code.lookup fZp = some ([(pLa, .one)], zpBody, .one)) :
    ∀ (l : ConLeche.Level) (H : List (BitVec 64)) (w : BitVec 64) (s : AState), LRep C.HB H s.store.ls w l →
      SpecR (Pre (σ := σ) (ctxH C H) s [(pLa, w)]) zpBody s (pure ())
        (PostW (ctxH C H) (fun w => ∃ p, LvlAlg.zeroParam l = some p ∧ IsNm s p w)) := by
  intro l
  induction l with
  | zero | succ _ _ =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 4 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 2 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 3 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    exact specR_hangI
  | param p =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 4 (by simp +decide [ltag]) (by decide) hx (fun _ => ?_) (fun e => by simp [ltag] at e)
    obtain ⟨nh, f, m1, hd⟩ := hk
    refine specR_loadI' lD1 (vv lY) Pc (Pc + BitVec.ofNat 64 (8 * 0)) _ (by decide) (by simp [hy]) (by simp) m1 ?_
    exact ret_postW _ (Enc.idxW nh + 1) (by simp [sev]) ⟨p, rfl, nh, f, rfl, hd⟩
  | max u v ihu ihv =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 4 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 2 (by simp +decide [ltag]) (by decide) hx (fun _ => ?_) (fun e => by simp [ltag] at e)
    obtain ⟨wu, wv, m1, m2, r1, r2⟩ := hk
    exact tailKid_spec (C := ctxH C H) fZp zpBody 0 hcZp Pc wu hy m1 _ _ (ihu H wu s r1) (fun w h => h)
  | imax u v ihu ihv =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 4 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 2 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 3 (by simp +decide [ltag]) (by decide) hx (fun _ => ?_) (fun e => by simp [ltag] at e)
    obtain ⟨wu, wv, m1, m2, r1, r2⟩ := hk
    exact tailKid_spec (C := ctxH C H) fZp zpBody 1 hcZp Pc wv hy m2 _ _ (ihv H wv s r2) (fun w h => h)

/-- What `lvlSpl` answers. -/
def SplQ (s : AState) (l : ConLeche.Level) (w : BitVec 64) : Prop :=
  (w = 0 ∧ LvlAlg.hasImax l = false) ∨ (LvlAlg.hasImax l = true ∧ ∃ p, LvlAlg.splitParam l = some p ∧ IsNm s p w)

theorem splW_spec (C : Ctx) (hok : CtxOK C) (hcZp : C.code.lookup fZp = some ([(pLa, .one)], zpBody, .one))
    (hcSp : C.code.lookup fSpl = some ([(pLa, .one)], splBody, .one)) :
    ∀ (l : ConLeche.Level) (H : List (BitVec 64)) (w : BitVec 64) (s : AState), LRep C.HB H s.store.ls w l →
      SpecR (Pre (σ := σ) (ctxH C H) s [(pLa, w)]) splBody s (pure ()) (PostW (ctxH C H) (SplQ s l)) := by
  intro l
  induction l with
  | zero | param _ =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 1 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 2 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 3 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    exact ret_postW (.const 0) 0 rfl (Or.inl ⟨rfl, rfl⟩)
  | succ u ih =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 1 (by simp +decide [ltag]) (by decide) hx (fun _ => ?_) (fun e => by simp [ltag] at e)
    obtain ⟨wu, m1, r1⟩ := hk
    exact tailKid_spec (C := ctxH C H) fSpl splBody 0 hcSp Pc wu hy m1 _ _ (ih H wu s r1) (fun w h => h)
  | max u v ihu ihv =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 1 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 2 (by simp +decide [ltag]) (by decide) hx (fun _ => ?_) (fun e => by simp [ltag] at e)
    obtain ⟨wu, wv, m1, m2, r1, r2⟩ := hk
    refine orKids_spec (C := ctxH C H) fSpl splBody hcSp Pc wu wv hy m1 m2 _ _ _ (ihu H wu s r1) (ihv H wv s r2)
      (fun w hw e => ?_) (fun w e e' => ?_)
    · rcases e with ⟨e, -⟩ | ⟨h1, p, h2, h3⟩
      · exact absurd e hw
      · exact Or.inr ⟨by simp [LvlAlg.hasImax, h1], p, by simp [LvlAlg.splitParam, h1, h2], h3⟩
    · have h0 : LvlAlg.hasImax u = false := by
        rcases e with ⟨-, h⟩ | ⟨-, p, -, h⟩
        · exact h
        · exact absurd rfl (isNm_ne h)
      rcases e' with ⟨e1, h1⟩ | ⟨h1, p, h2, h3⟩
      · exact Or.inl ⟨e1, by simp [LvlAlg.hasImax, h0, h1]⟩
      · exact Or.inr ⟨by simp [LvlAlg.hasImax, h1], p, by simp [LvlAlg.splitParam, h0, h2], h3⟩
  | imax u v ihu ihv =>
    intro H w s hl
    refine viewBody_spec C hok H w _ s hl _ _ (fun Γ M Pc hx hy hk => ?_)
    refine specR_ifEq lX _ 1 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 2 (by simp +decide [ltag]) (by decide) hx (fun e => by simp [ltag] at e) (fun _ => ?_)
    refine specR_ifEq lX _ 3 (by simp +decide [ltag]) (by decide) hx (fun _ => ?_) (fun e => by simp [ltag] at e)
    obtain ⟨wu, wv, m1, m2, r1, r2⟩ := hk
    exact tailKid_spec (C := ctxH C H) fZp zpBody 1 hcZp Pc wv hy m2 _ _ (zpW_spec C hok hcZp v H wv s r2)
      (fun w ⟨p, h1, h2⟩ => Or.inr ⟨rfl, p, h1, h2⟩)

end

end ConPanqueque.T.LLeq
