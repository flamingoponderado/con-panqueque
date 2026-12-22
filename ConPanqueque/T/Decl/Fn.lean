import ConPanqueque.T.Decl.Build
import ConPanqueque.T.Ex.StripPis
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Callees by their specs

`Fn C f vs m R`: the function `f` of the code table, called with the words `vs`, refines `m` with post `R`.
The certificate checks take what they call in this form, so they do not depend on how it is written.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Knot
open ConPanqueque.V.Enc

set_option autoImplicit false

section
variable {σ : Type}

/-- `f(vs)` refines `m`. -/
def Fn {α : Type} (C : Ctx) (f : MlS) (vs : List (BitVec 64)) (m : AM α)
    (R : α → BitVec 64 → AState → PState σ → Prop) : Prop :=
  ∃ (ps : List MlS) (B : ProgHOL 64), C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one) ∧
    ps.Nodup ∧ vs.length = ps.length ∧ ∀ s, Callee C ps vs B s m R

theorem fn_of {α : Type} {C : Ctx} {f : MlS} {vs : List (BitVec 64)} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (ps : List MlS) (B : ProgHOL 64)
    (hc : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one)) (hn : ps.Nodup)
    (hl : vs.length = ps.length) (h : ∀ s, SpecR (Pre C s (ps.zip vs)) B s m R) : Fn C f vs m R :=
  ⟨ps, B, hc, hn, hl, fun s => callee_of_pre hl (h s)⟩

theorem fn_congr {α : Type} {C : Ctx} {f : MlS} {vs : List (BitVec 64)} {m m' : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (e : m = m') (h : Fn C f vs m R) : Fn C f vs m' R := e ▸ h

/-- The answer's word and heap, whatever they are. -/
def PostQ {α : Type} (C : Ctx) (Q : α → BitVec 64 → List (BitVec 64) → Prop) (a : α) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop := ∃ H', C.H <+: H' ∧ Q a w H' ∧ SR (ctxH C H') s' st

theorem specR_fnQ {α β : Type} {C : Ctx} {f : MlS} {vs : List (BitVec 64)} {m : AM α}
    {Q : α → BitVec 64 → List (BitVec 64) → Prop} (hf : Fn (σ := σ) C f vs m (PostQ C Q)) {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : α → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (es : List (ExpHOL 64)) (hx : x ∈ D) (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hk : ∀ a w s' H', C.H <+: H' → Q a w H' → SpecR (Inv (ctxH C H') s' ((x, w) :: Γ) [] D) rest s' (k a) R) :
    SpecR (Inv C s Γ M D) (callX x f es rest) s (m >>= k) R := by
  obtain ⟨ps, B, hc, hn, hl, hB⟩ := hf
  exact specR_callNIH x f ps es B vs hn hl hx hc hes (PostQ C Q) (fun a w _ H' => Q a w H')
    (fun a w s' st ⟨H', h1, h2, h3⟩ => ⟨H', h1, h2, h3⟩)
    (fun u hu _ hlk => hB s u hu (fun i hi _ => hlk i hi)) hk

/-- A call the twin does not make: `f` computes a pure value. -/
theorem specR_fnN {α β : Type} {C : Ctx} {f : MlS} {vs : List (BitVec 64)} {d : α}
    {Q : α → BitVec 64 → List (BitVec 64) → Prop} (hf : Fn (σ := σ) C f vs (pure d) (PostQ C Q)) {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (es : List (ExpHOL 64)) (hx : x ∈ D) (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hk : ∀ a w s' H', C.H <+: H' → Q a w H' → SpecR (Inv (ctxH C H') s' ((x, w) :: Γ) [] D) rest s' m R) :
    SpecR (Inv C s Γ M D) (callX x f es rest) s m R :=
  specR_congr (m' := pure d >>= fun _ => m) (by simp only [pure_bind]) (specR_fnQ hf x es hx hes hk)

theorem specR_fnB {β : Type} {C : Ctx} {f : MlS} {vs : List (BitVec 64)} {m : AM Bool}
    (hf : Fn (σ := σ) C f vs m (PostB C)) {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (es : List (ExpHOL 64)) (hx : x ∈ D) (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hk : ∀ b s' H', C.H <+: H' → SpecR (Inv (ctxH C H') s' ((x, boolW b) :: Γ) [] D) rest s' (k b) R) :
    SpecR (Inv C s Γ M D) (callX x f es rest) s (m >>= k) R :=
  specR_fnQ (Q := fun b w _ => w = boolW b) hf x es hx hes (fun b w s' H' hp hw => by subst hw; exact hk b s' H' hp)

theorem specR_fnK {β : Type} {C : Ctx} {f : MlS} {vs : List (BitVec 64)} {m : AM EIdx}
    (hf : Fn (σ := σ) C f vs m (PostK C)) {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : EIdx → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (es : List (ExpHOL 64)) (hx : x ∈ D) (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hk : ∀ a s' H', C.H <+: H' → SpecR (Inv (ctxH C H') s' ((x, Enc.idxW a) :: Γ) [] D) rest s' (k a) R) :
    SpecR (Inv C s Γ M D) (callX x f es rest) s (m >>= k) R :=
  specR_fnQ (Q := fun b w _ => w = Enc.idxW b) hf x es hx hes (fun b w s' H' hp hw => by subst hw; exact hk b s' H' hp)

/-- `if (x == 0) return 0; rest` against `if b then m else pure false`. -/
theorem specR_guardI {C : Ctx} {H0 H : List (BitVec 64)} (hp : H0 <+: H) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {b : Bool} {m : AM Bool} (x : MlS) (hx : Γ.get x = some (boolW b))
    (h : b = true → SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) rest s m (PostB (ctxH C H0))) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.ite (.cmp .equal (vv x) (.const 0)) (.return (.const 0)) rest) s
      (if b = true then m else pure false) (PostB (ctxH C H0)) := by
  cases b
  · refine specR_ifI _ 1 (by simp [sev, hx, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_retF (C := ctxH C H0) H hp
  · refine specR_ifI _ 0 (by simp [sev, hx, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    exact h rfl

/-- `if (x == 0) return 0; rest` against `if !b then pure false else m`. -/
theorem specR_guardNI {C : Ctx} {H0 H : List (BitVec 64)} (hp : H0 <+: H) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {b : Bool} {m : AM Bool} (x : MlS) (hx : Γ.get x = some (boolW b))
    (h : b = true → SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) rest s m (PostB (ctxH C H0))) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.ite (.cmp .equal (vv x) (.const 0)) (.return (.const 0)) rest) s
      (if (!b) = true then pure false else m) (PostB (ctxH C H0)) := by
  refine specR_congr (m' := if b = true then m else pure false) (by cases b <;> rfl) ?_
  exact specR_guardI hp x hx h

/-- Return the Boolean in `x`. -/
theorem specR_retBI {C : Ctx} {H0 H : List (BitVec 64)} (hp : H0 <+: H) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {b : Bool} (x : MlS) (hx : Γ.get x = some (boolW b)) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (.return (vv x)) s (pure b) (PostB (ctxH C H0)) :=
  specR_returnI _ _ (by rw [sev_vv]; exact hx) (fun _ ht => ⟨H, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- A tail call: return what the callee returns. -/
theorem specR_tailB {C : Ctx} {H0 H : List (BitVec 64)} (hp : H0 <+: H) {f : MlS} {vs : List (BitVec 64)} {m : AM Bool}
    (hf : Fn (σ := σ) (ctxH C H) f vs m (PostB (ctxH C H))) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (x : MlS) (es : List (ExpHOL 64)) (hx : x ∈ D) (hes : EvAll (fun e v => sev Γ e = some v) es vs) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (callX x f es (.return (vv x))) s m (PostB (ctxH C H0)) := by
  refine specR_congr (m' := m >>= fun b => pure b) (by simp) ?_
  exact specR_fnB hf x es hx hes (fun b s' H' hp' => specR_retBI (C := C) (List.IsPrefix.trans hp hp') x Gen.get_cons_eq)

theorem specR_tailK {C : Ctx} {H0 H : List (BitVec 64)} (hp : H0 <+: H) {f : MlS} {vs : List (BitVec 64)} {m : AM EIdx}
    (hf : Fn (σ := σ) (ctxH C H) f vs m (PostK (ctxH C H))) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (x : MlS) (es : List (ExpHOL 64)) (hx : x ∈ D) (hes : EvAll (fun e v => sev Γ e = some v) es vs) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (callX x f es (.return (vv x))) s m (PostK (ctxH C H0)) := by
  refine specR_congr (m' := m >>= fun b => pure b) (by simp) ?_
  exact specR_fnK hf x es hx hes (fun b s' H' hp' => specR_returnI _ _ (by rw [sev_vv]; exact Gen.get_cons_eq)
    (fun _ ht => ⟨H', List.IsPrefix.trans hp hp', rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩))

/-- `if (x == 0) c1 else c2` at a list word: empty or a cell. -/
theorem cell_ne {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} (hHN : H.length ≤ C.HN) {o : Nat} {v : BitVec 64}
    (h : H[o]? = some v) : cellA C o ≠ 0 :=
  ExSP.cellA_ne0 C hok o (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 hHN)

theorem specR_ifZ {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) (hx : Γ.get x = some 0)
    (h : SpecR (Inv C s Γ M D) c1 s m R) : SpecR (Inv C s Γ M D) (.ite (.cmp .equal (vv x) (.const 0)) c1 c2) s m R :=
  specR_ifI _ 1 (by simp [sev, hx, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => h) (fun h => absurd h (by decide))

theorem specR_ifNZ {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (x : MlS) {w : BitVec 64} (hx : Γ.get x = some w) (hw : w ≠ 0)
    (h : SpecR (Inv C s Γ M D) c2 s m R) : SpecR (Inv C s Γ M D) (.ite (.cmp .equal (vv x) (.const 0)) c1 c2) s m R :=
  specR_ifI _ 0 (by simp [sev, hx, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw) (fun h => absurd rfl h) (fun _ => h)

/-- `x := load (y + 8 j)` at the cell in `y`. -/
theorem specR_ldCI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (x y : MlS) (o j : Nat) (w : BitVec 64) (hx : x ∈ D)
    (hy : Γ.get y = some (cellA C o)) (hw : C.H[o + j]? = some w)
    (h : SpecR (Inv C s ((x, w) :: Γ) M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.assign .local x (.load .one (.op .add [vv y, .const (BitVec.ofNat 64 (8 * j))]))) rest) s m R :=
  UD.specR_heapLoadI' x _ (o + j) w hw hx (by
    simp only [sev, sev_vv, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact congrArg some (cellA_add_ofNat C o j)) h

end

/-- `x := load (y + 8 j); rest`. -/
abbrev ldC (x y : MlS) (j : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local x (.load .one (.op .add [vv y, .const (BitVec.ofNat 64 (8 * j))]))) rest

/-- `if (x == 0) return 0; rest`. -/
abbrev orF (x : MlS) (rest : ProgHOL 64) : ProgHOL 64 := .ite (.cmp .equal (vv x) (.const 0)) (.return (.const 0)) rest

/-- Read a local off a literal environment. -/
macro "env_get" : tactic => `(tactic| (
  simp +decide only [sev_vv, Env.get, List.cons_append, List.nil_append, ctxEnv, List.zip_cons_cons, List.zip_nil_right, ite_true, ite_false] <;> first | done | rfl))

end ConPanqueque.T.Decl
