import ConPanqueque.NM.S.Kit

/-!
# NM/S/State: the machine's tables as explicit state, their invariant, retention and flush

`St` is the state of the stateful machine (PROOF-ARCH §15): the memo tables, the pair caches
and the probe budget, as association lists keyed by VALUES (the flat layer turns a key into a
value id; "the id determines the value" is that layer's interning invariant).

| table | key | value | row |
|---|---|---|---|
| `wcc` | value | value | `RedRowS`: the key reduces to the value (cheap `whnf_core`) |
| `w` | value | value | `RedRowS` (`whnf`) |
| `red` | constant-headed spine | value | `RedRowS` (`unfold`: δ, then `apply_all`) |
| `tyio` | value | type value | `IoRowS`: the io row (`infer_val`, cheap grade) |
| `tyf` | value (a thunk or closure is "node + trimmed frame") | `TVal` | `TyRowS`: the full claim |
| `pos` | unordered pair | `none` / a type value | `PosRowS`: `TcAt` at no type / at that type |
| `neg` | unordered pair | `none` / a type value | nothing (a negative entry is no fact) |
| `prf` | value | verdict | `true`: `PtAt`; `false`: nothing |
| `burn` | | probe budget | nothing |

**No depth is stored and none is computed.**  A row says: the key is `Good` (so its readback
has its support in the environment), and at EVERY depth at which the key is in scope
(`Val.Below d`) the claim holds at that depth with a result in scope there.  A reader at depth
`d` has the key in scope at `d` and instantiates; a writer obtains the claim at every depth at
once because the operation that produced the result does not depend on the depth and is sound
at each (`Triple.all`).

* `St.Inv.weaken` — **flush**: any state whose tables are sub-lists (as sets) of an invariant
  state's is invariant.  So every flush or eviction policy is sound; the machine takes one as
  a parameter (`Policy`) and applies it at each write.
* `St.Inv.stable` — rows read the model only at stored names (`AgreeOn`).
* `St.Inv.mono` — rows survive the push of fresh constants.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

/-! ## A rule of the triple: the claim at every index at once -/

theorem Triple.all {σ α ι : Type} {I : σ → Prop} {c : M σ α} {Q₀ : α → Prop} {P : ι → Prop}
    {Q : ι → α → Prop} (h₀ : Triple I c Q₀) (h : ∀ x, P x → Triple I c (Q x)) :
    Triple I c fun a => Q₀ a ∧ ∀ x, P x → Q x a := by
  intro st hI
  have a0 := h₀ st hI
  cases hc : c st with
  | ok a st' =>
    rw [hc] at a0
    refine ⟨⟨a0.1, fun x hx => ?_⟩, a0.2⟩
    have := h x hx st hI
    rw [hc] at this
    exact this.1
  | out st' => rw [hc] at a0; exact a0
  | err => trivial

/-! ## Association lists -/

/-- The first value stored under a key. -/
def assoc {κ ν : Type} [DecidableEq κ] (k : κ) : List (κ × ν) → Option ν
  | [] => none
  | (k', v) :: l => if k' = k then some v else assoc k l

theorem assoc_mem {κ ν : Type} [DecidableEq κ] {k : κ} {v : ν} :
    ∀ {l : List (κ × ν)}, assoc k l = some v → (k, v) ∈ l
  | [], h => nomatch h
  | (k', v') :: l, h => by
    rw [assoc] at h
    split at h
    · rename_i hk
      obtain rfl := Option.some.inj h
      rw [hk]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (assoc_mem h)

/-- The first value stored under an unordered pair. -/
def assoc2 {κ ν : Type} [DecidableEq κ] (a b : κ) : List ((κ × κ) × ν) → Option ν
  | [] => none
  | ((x, y), v) :: l => if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then some v else assoc2 a b l

theorem assoc2_mem {κ ν : Type} [DecidableEq κ] {a b : κ} {v : ν} :
    ∀ {l : List ((κ × κ) × ν)}, assoc2 a b l = some v → ((a, b), v) ∈ l ∨ ((b, a), v) ∈ l
  | [], h => nomatch h
  | ((x, y), v') :: l, h => by
    rw [assoc2] at h
    split at h
    · rename_i hk
      obtain rfl := Option.some.inj h
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl List.mem_cons_self
      · exact .inr List.mem_cons_self
    · exact (assoc2_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-! ## The state -/

/-- **The state of the stateful machine.** -/
structure St where
  /-- cheap `whnf_core` memo -/
  wcc : List (Val × Val) := []
  /-- `whnf` memo -/
  w : List (Val × Val) := []
  /-- `unfold` memo: a constant-headed spine ↦ δ then `apply_all` -/
  red : List (Val × Val) := []
  /-- `infer_val` memo, cheap (io) grade -/
  tyio : List (Val × Val) := []
  /-- full-grade type memo (`VF_FULL` + `ty` for values, `tyt` for thunks and closures) -/
  tyf : List (Val × TVal) := []
  /-- positive pair cache: `none` an untyped verdict, `some T` a verdict at the type `T` -/
  pos : List ((Val × Val) × Option Val) := []
  /-- negative pair cache (no claim) -/
  neg : List ((Val × Val) × Option Val) := []
  /-- `is_proof` memo -/
  prf : List (Val × Bool) := []
  /-- the probe budget: `none` outside a probe -/
  burn : Option Nat := none

/-! ## The rows -/

section Rows
variable (env : Env) (M : Name → List Nat → V)

/-- A reduction entry. -/
def RedRowS (v r : Val) : Prop :=
  v.Good env ∧ ∀ d, v.Below d → RedAt M d v.rb r.rb ∧ r.GoodAt env d

/-- An io-grade type entry. -/
def IoRowS (v t : Val) : Prop :=
  v.Good env ∧ ∀ d, v.Below d → InferIOAt M d v.rb t.rb ∧ t.GoodAt env d

/-- A full-grade type entry. -/
def TyRowS (v : Val) (T : TVal) : Prop :=
  v.Good env ∧ ∀ d, v.Below d → TClaim M d v.rb T ∧ T.GoodAt env d

/-- A positive pair entry: a verdict at no type, or at the stored type. -/
def PosRowS (a b : Val) (A : Option Val) : Prop :=
  a.Good env ∧ b.Good env ∧ (∀ T, A = some T → T.Good env) ∧
    ∀ d, a.Below d → b.Below d → (∀ T, A = some T → T.Below d) →
      TcAt M d a.rb b.rb (A.map Val.rb)

/-- An `is_proof` entry: only `true` is a fact. -/
def PrfRowS (v : Val) (r : Bool) : Prop :=
  r = true → v.Good env ∧ ∀ d, v.Below d → PtAt M d v.rb

/-- **The state invariant**: every entry of every table satisfies its row. -/
structure St.Inv (st : St) : Prop where
  wcc : ∀ p ∈ st.wcc, RedRowS env M p.1 p.2
  w : ∀ p ∈ st.w, RedRowS env M p.1 p.2
  red : ∀ p ∈ st.red, RedRowS env M p.1 p.2
  tyio : ∀ p ∈ st.tyio, IoRowS env M p.1 p.2
  tyf : ∀ p ∈ st.tyf, TyRowS env M p.1 p.2
  pos : ∀ p ∈ st.pos, PosRowS env M p.1.1 p.1.2 p.2
  prf : ∀ p ∈ st.prf, PrfRowS env M p.1 p.2

end Rows

/-- The tables of `st'` are contained in those of `st` (as sets of entries). -/
structure St.Sub (st' st : St) : Prop where
  wcc : ∀ p ∈ st'.wcc, p ∈ st.wcc
  w : ∀ p ∈ st'.w, p ∈ st.w
  red : ∀ p ∈ st'.red, p ∈ st.red
  tyio : ∀ p ∈ st'.tyio, p ∈ st.tyio
  tyf : ∀ p ∈ st'.tyf, p ∈ st.tyf
  pos : ∀ p ∈ st'.pos, p ∈ st.pos
  prf : ∀ p ∈ st'.prf, p ∈ st.prf

theorem St.Sub.refl (st : St) : st.Sub st :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => h⟩

/-- **Flush is sound, whatever is dropped and whenever**: a state with fewer entries (and any
negative cache, any budget) satisfies the invariant. -/
theorem St.Inv.weaken {env : Env} {M : Name → List Nat → V} {st st' : St}
    (h : St.Inv env M st) (hs : st'.Sub st) : St.Inv env M st' :=
  ⟨fun p hp => h.wcc p (hs.wcc p hp), fun p hp => h.w p (hs.w p hp),
    fun p hp => h.red p (hs.red p hp), fun p hp => h.tyio p (hs.tyio p hp),
    fun p hp => h.tyf p (hs.tyf p hp), fun p hp => h.pos p (hs.pos p hp),
    fun p hp => h.prf p (hs.prf p hp)⟩

theorem St.Inv.init (env : Env) (M : Name → List Nat → V) : St.Inv env M {} :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => (nomatch h)⟩

/-- **A flush / eviction policy**: any function that only drops entries.  The machine applies
it at every table write. -/
structure Policy where
  f : St → St
  sub : ∀ st, (f st).Sub st

/-- The policy that keeps everything. -/
def Policy.keep : Policy := ⟨id, St.Sub.refl⟩

/-! ## Rows survive a change of the model off the stored names -/

section Agree
variable {env : Env} {M M' : Name → List Nat → V}

omit [SetTheory V] in
theorem AgreeOn.symm' (h : AgreeOn env M M') : AgreeOn env M' M := fun n hn => (h n hn).symm

theorem wdTy_congr (hM : AgreeOn env M M') {φ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
    {T : Expr} (hT : T.constsResolve env = true) (h : WellDenotedTy M φ σ ρ T) :
    WellDenotedTy M' φ σ ρ T :=
  ⟨(WD_congr_M hM ρ hT).mp h.1, by rw [← eval_congr_M hM ρ hT]; exact h.2⟩

theorem ioHered_congr (hM : AgreeOn env M M') {φ : Name → Nat} {σ : Nat → V} :
    ∀ (T : Expr) (ρ : BVarIdx → V) (v : V), T.constsResolve env = true →
      IOHered M φ σ ρ T v → IOHered M' φ σ ρ T v := by
  intro T
  induction T with
  | forallE ty body _ ihb =>
    intro ρ v hT h
    simp only [Expr.constsResolve, Bool.and_eq_true] at hT
    rw [IOHered_forallE] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    have he := eval_congr_M (φ := φ) (σ := σ) hM ρ hT.1
    refine ⟨wdTy_congr hM hT.1 h1, he ▸ h2, he ▸ h3, fun x hx => ?_⟩
    rcases h4 x (he ▸ hx) with h5 | h5 | h5
    · exact .inl h5
    · exact .inr (.inl ⟨wdTy_congr hM hT.2 h5.1, by
        rw [← eval_congr_M hM _ hT.2]; exact h5.2⟩)
    · exact .inr (.inr (ihb _ _ hT.2 h5))
  | _ => intro ρ v _ h; simp [IOHered] at h

theorem ioRel_congr (hM : AgreeOn env M M') {φ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
    {T : Expr} {v : V} (hT : T.constsResolve env = true) (h : IORel M φ σ ρ T v) :
    IORel M' φ σ ρ T v := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨wdTy_congr hM hT h.1, by rw [← eval_congr_M hM _ hT]; exact h.2⟩)
  · exact .inr (.inr (ioHered_congr hM _ _ _ hT h))

theorem RedAt.agree (hM : AgreeOn env M M') {d : Nat} {e e' : Expr} (he : Supp env e)
    (he' : Supp env e') (h : RedAt M d e e') : RedAt M' d e e' := by
  intro φ hf
  obtain ⟨hf', hsub, hr⟩ := h φ hf
  refine ⟨hf', hsub, fun σ hσ hw hne => ?_⟩
  rw [← eval_congr_M hM ρ₀ he.1] at hne ⊢
  obtain ⟨hw', heq⟩ := hr σ ((fvarsOk_congr hM he).mpr hσ) ((WD_congr_M hM ρ₀ he.1).mpr hw) hne
  exact ⟨(WD_congr_M hM ρ₀ he'.1).mp hw', by rw [heq, eval_congr_M hM ρ₀ he'.1]⟩

theorem InferAt.agree (hM : AgreeOn env M M') {d : Nat} {e t : Expr} (he : Supp env e)
    (ht : Supp env t) (h : InferAt M d e t) : InferAt M' d e t := by
  intro φ hf
  obtain ⟨hf', hsub, hr⟩ := h φ hf
  refine ⟨hf', hsub, fun σ hσ => ?_⟩
  obtain ⟨hw, hwt, hm⟩ := hr σ ((fvarsOk_congr hM he).mpr hσ)
  refine ⟨(WD_congr_M hM ρ₀ he.1).mp hw, wdTy_congr hM ht.1 hwt, ?_⟩
  rw [← eval_congr_M hM ρ₀ he.1, ← eval_congr_M hM ρ₀ ht.1]; exact hm

theorem SameAt.agree (hM : AgreeOn env M M') {d : Nat} {e e' : Expr} (he : Supp env e)
    (he' : Supp env e') (h : SameAt M d e e') : SameAt M' d e e' := by
  intro φ hf
  obtain ⟨hf', hsub, hr⟩ := h φ hf
  refine ⟨hf', hsub, fun σ hσ => ?_⟩
  obtain ⟨hw, hw', heq⟩ := hr σ ((fvarsOk_congr hM he).mpr hσ)
  refine ⟨(WD_congr_M hM ρ₀ he.1).mp hw, (WD_congr_M hM ρ₀ he'.1).mp hw', ?_⟩
  rw [← eval_congr_M hM ρ₀ he.1, ← eval_congr_M hM ρ₀ he'.1]; exact heq

theorem InferIOAt.agree (hM : AgreeOn env M M') {d : Nat} {e t : Expr} (he : Supp env e)
    (ht : Supp env t) (h : InferIOAt M d e t) : InferIOAt M' d e t := by
  intro φ hf
  obtain ⟨hf', hsub, hr⟩ := h φ hf
  refine ⟨hf', hsub, fun σ hσ hw => ?_⟩
  obtain ⟨h1, h2⟩ := hr σ ((fvarsOk_congr hM he).mpr hσ) ((WD_congr_M hM ρ₀ he.1).mpr hw)
  rw [← eval_congr_M hM ρ₀ he.1]
  refine ⟨ioRel_congr hM ht.1 h1, fun hn => ?_⟩
  rcases h2 hn with h3 | h3
  · exact .inl h3
  · exact .inr ⟨wdTy_congr hM ht.1 h3.1, by rw [← eval_congr_M hM _ ht.1]; exact h3.2⟩

theorem ConvAt.agree (hM : AgreeOn env M M') {d : Nat} {a b : Expr} (ha : Supp env a)
    (hb : Supp env b) (h : ConvAt M d a b) : ConvAt M' d a b := by
  intro φ hfa hfb σ hσa hσb hwa hwb hna hnb
  rw [← eval_congr_M hM ρ₀ ha.1] at hna ⊢
  rw [← eval_congr_M hM ρ₀ hb.1] at hnb ⊢
  exact h φ hfa hfb σ ((fvarsOk_congr hM ha).mpr hσa) ((fvarsOk_congr hM hb).mpr hσb)
    ((WD_congr_M hM ρ₀ ha.1).mpr hwa) ((WD_congr_M hM ρ₀ hb.1).mpr hwb) hna hnb

theorem TcAt.agree (hM : AgreeOn env M M') {d : Nat} {a b : Expr} {A : Option Expr}
    (ha : Supp env a) (hb : Supp env b) (hA : ∀ T, A = some T → Supp env T)
    (h : TcAt M d a b A) : TcAt M' d a b A := by
  cases A with
  | none => exact ConvAt.agree hM ha hb h
  | some T =>
    have hT := hA T rfl
    have hM' := AgreeOn.symm' hM
    intro φ hfa hfb hfT σ hσa hσb hσT hwa hwb hwT hma hmb
    rw [← eval_congr_M hM ρ₀ ha.1, ← eval_congr_M hM ρ₀ hb.1]
    refine h φ hfa hfb hfT σ ((fvarsOk_congr hM ha).mpr hσa) ((fvarsOk_congr hM hb).mpr hσb)
      ((fvarsOk_congr hM hT).mpr hσT) ((WD_congr_M hM ρ₀ ha.1).mpr hwa)
      ((WD_congr_M hM ρ₀ hb.1).mpr hwb) (wdTy_congr hM' hT.1 hwT) ?_ ?_
    · rw [eval_congr_M hM ρ₀ ha.1, eval_congr_M hM ρ₀ hT.1]; exact hma
    · rw [eval_congr_M hM ρ₀ hb.1, eval_congr_M hM ρ₀ hT.1]; exact hmb

theorem PtAt.agree (hM : AgreeOn env M M') {d : Nat} {e : Expr} (he : Supp env e)
    (h : PtAt M d e) : PtAt M' d e := by
  intro φ hf σ hσ hw
  rw [← eval_congr_M hM ρ₀ he.1]
  exact h φ hf σ ((fvarsOk_congr hM he).mpr hσ) ((WD_congr_M hM ρ₀ he.1).mpr hw)

theorem TClaim.agree (hM : AgreeOn env M M') {d : Nat} {e : Expr} {T : TVal} (he : Supp env e)
    (hT : T.GoodAt env d) (h : TClaim M d e T) : TClaim M' d e T := by
  cases T with
  | val t => exact InferAt.agree hM he hT.res.supp h
  | lamTy ty b inst slots =>
    exact SameAt.agree hM he (show (Val.lam ty b inst slots).GoodAt env d from hT).res.supp h

/-- **`Core.stable`**: the invariant reads the model only at stored names. -/
theorem St.Inv.stable {st : St} (hM : AgreeOn env M M') (h : St.Inv env M st) :
    St.Inv env M' st where
  wcc p hp := let ⟨g, r⟩ := h.wcc p hp
    ⟨g, fun d hb => ⟨RedAt.agree hM g.supp (r d hb).2.res.supp (r d hb).1, (r d hb).2⟩⟩
  w p hp := let ⟨g, r⟩ := h.w p hp
    ⟨g, fun d hb => ⟨RedAt.agree hM g.supp (r d hb).2.res.supp (r d hb).1, (r d hb).2⟩⟩
  red p hp := let ⟨g, r⟩ := h.red p hp
    ⟨g, fun d hb => ⟨RedAt.agree hM g.supp (r d hb).2.res.supp (r d hb).1, (r d hb).2⟩⟩
  tyio p hp := let ⟨g, r⟩ := h.tyio p hp
    ⟨g, fun d hb => ⟨InferIOAt.agree hM g.supp (r d hb).2.res.supp (r d hb).1, (r d hb).2⟩⟩
  tyf p hp := let ⟨g, r⟩ := h.tyf p hp
    ⟨g, fun d hb => ⟨TClaim.agree hM g.supp (r d hb).2 (r d hb).1, (r d hb).2⟩⟩
  pos p hp := let ⟨ga, gb, gA, r⟩ := h.pos p hp
    ⟨ga, gb, gA, fun d ha hb hA => TcAt.agree hM ga.supp gb.supp
      (fun T hT => by
        cases hp2 : p.2 with
        | none => rw [hp2] at hT; exact nomatch hT
        | some T' =>
          rw [hp2] at hT
          obtain rfl := Option.some.inj hT
          exact (gA T' hp2).supp)
      (r d ha hb hA)⟩
  prf p hp := fun ht => let ⟨g, r⟩ := h.prf p hp ht
    ⟨g, fun d hb => PtAt.agree hM g.supp (r d hb)⟩

end Agree

/-! ## Rows survive the push of fresh constants -/

section Mono
variable {env env' : Env} {M : Name → List Nat → V}

theorem Val.Good.push (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    {v : Val} (h : v.Good env) : v.Good env' := ⟨h.wf, h.nd, h.res.mono hf v⟩

theorem Val.GoodAt.push (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    {d : Nat} {v : Val} (h : v.GoodAt env d) : v.GoodAt env' d :=
  ⟨h.toGood.push hf, h.below⟩

theorem TVal.GoodAt.push (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    {d : Nat} {T : TVal} (h : T.GoodAt env d) : T.GoodAt env' d := by
  cases T with
  | val t => exact Val.GoodAt.push hf h
  | lamTy ty b inst slots => exact Val.GoodAt.push (v := .lam ty b inst slots) hf h

/-- The invariant is monotone in the environment's lookups. -/
theorem St.Inv.push (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    {st : St} (h : St.Inv env M st) : St.Inv env' M st where
  wcc p hp := let ⟨g, r⟩ := h.wcc p hp
    ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.push hf⟩⟩
  w p hp := let ⟨g, r⟩ := h.w p hp
    ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.push hf⟩⟩
  red p hp := let ⟨g, r⟩ := h.red p hp
    ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.push hf⟩⟩
  tyio p hp := let ⟨g, r⟩ := h.tyio p hp
    ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.push hf⟩⟩
  tyf p hp := let ⟨g, r⟩ := h.tyf p hp
    ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.push hf⟩⟩
  pos p hp := let ⟨ga, gb, gA, r⟩ := h.pos p hp
    ⟨ga.push hf, gb.push hf, fun T hT => (gA T hT).push hf, r⟩
  prf p hp := fun ht => let ⟨g, r⟩ := h.prf p hp ht
    ⟨g.push hf, r⟩

/-- **`Core.mono`**: the invariant survives the push of constants and tables. -/
theorem St.Inv.mono {env : Env} {L : List ConstantInfo} {Q : List ProjTable} {st : St}
    (h : St.Inv env M st) : St.Inv (env.pushDelta L Q) M st :=
  h.push fun n hn => by
    unfold Env.find? Env.pushDelta at *
    simp only [List.find?_isSome, List.mem_append, List.mem_reverse, beq_iff_eq] at hn ⊢
    obtain ⟨c, hc, he⟩ := hn
    exact ⟨c, .inr hc, he⟩

end Mono

/-! ## Table operations -/

section Ops
variable (P : Policy)

def getWcc (v : Val) : M St (Option Val) := fun st => .ok (assoc v st.wcc) st
def putWcc (v r : Val) : M St Unit := M.modify fun st => P.f { st with wcc := (v, r) :: st.wcc }
def getW (v : Val) : M St (Option Val) := fun st => .ok (assoc v st.w) st
def putW (v r : Val) : M St Unit := M.modify fun st => P.f { st with w := (v, r) :: st.w }
def getRed (v : Val) : M St (Option Val) := fun st => .ok (assoc v st.red) st
def putRed (v r : Val) : M St Unit := M.modify fun st => P.f { st with red := (v, r) :: st.red }
def getTyio (v : Val) : M St (Option Val) := fun st => .ok (assoc v st.tyio) st
def putTyio (v t : Val) : M St Unit :=
  M.modify fun st => P.f { st with tyio := (v, t) :: st.tyio }
def getTyf (v : Val) : M St (Option TVal) := fun st => .ok (assoc v st.tyf) st
def putTyf (v : Val) (T : TVal) : M St Unit :=
  M.modify fun st => P.f { st with tyf := (v, T) :: st.tyf }
def getPos (a b : Val) : M St (Option (Option Val)) := fun st => .ok (assoc2 a b st.pos) st
def putPos (a b : Val) (A : Option Val) : M St Unit :=
  M.modify fun st => P.f { st with pos := ((a, b), A) :: st.pos }
def getNeg (a b : Val) : M St (Option (Option Val)) := fun st => .ok (assoc2 a b st.neg) st
def putNeg (a b : Val) (A : Option Val) : M St Unit :=
  M.modify fun st => P.f { st with neg := ((a, b), A) :: st.neg }
def getPrf (v : Val) : M St (Option Bool) := fun st => .ok (assoc v st.prf) st
def putPrf (v : Val) (r : Bool) : M St Unit :=
  M.modify fun st => P.f { st with prf := (v, r) :: st.prf }

variable {env : Env} {M : Name → List Nat → V} {P}

theorem getWcc_spec (v : Val) :
    Triple (St.Inv env M) (getWcc v) fun o => ∀ r, o = some r → RedRowS env M v r :=
  fun _ hI => ⟨fun _ h => hI.wcc _ (assoc_mem h), hI⟩
theorem getW_spec (v : Val) :
    Triple (St.Inv env M) (getW v) fun o => ∀ r, o = some r → RedRowS env M v r :=
  fun _ hI => ⟨fun _ h => hI.w _ (assoc_mem h), hI⟩
theorem getRed_spec (v : Val) :
    Triple (St.Inv env M) (getRed v) fun o => ∀ r, o = some r → RedRowS env M v r :=
  fun _ hI => ⟨fun _ h => hI.red _ (assoc_mem h), hI⟩
theorem getTyio_spec (v : Val) :
    Triple (St.Inv env M) (getTyio v) fun o => ∀ r, o = some r → IoRowS env M v r :=
  fun _ hI => ⟨fun _ h => hI.tyio _ (assoc_mem h), hI⟩
theorem getTyf_spec (v : Val) :
    Triple (St.Inv env M) (getTyf v) fun o => ∀ r, o = some r → TyRowS env M v r :=
  fun _ hI => ⟨fun _ h => hI.tyf _ (assoc_mem h), hI⟩
theorem getPos_spec (a b : Val) :
    Triple (St.Inv env M) (getPos a b) fun o => ∀ A, o = some A →
      PosRowS env M a b A ∨ PosRowS env M b a A :=
  fun _ hI => ⟨fun _ h => (assoc2_mem h).imp (hI.pos _) (hI.pos _), hI⟩
theorem getNeg_spec (a b : Val) : Triple (St.Inv env M) (getNeg a b) fun _ => True :=
  fun _ hI => ⟨trivial, hI⟩
theorem getPrf_spec (v : Val) :
    Triple (St.Inv env M) (getPrf v) fun o => ∀ r, o = some r → PrfRowS env M v r :=
  fun _ hI => ⟨fun _ h => hI.prf _ (assoc_mem h), hI⟩

theorem mem_cons_elim {α : Type} {p x : α} {l : List α} {Q : α → Prop} (hx : Q x)
    (hl : ∀ q ∈ l, Q q) (hp : p ∈ x :: l) : Q p := by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hx
  · exact hl p hp

theorem putWcc_spec {v r : Val} (h : RedRowS env M v r) :
    Triple (St.Inv env M) (putWcc P v r) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with wcc := (v, r) :: st.wcc })
    { hI with wcc := fun _ hp => mem_cons_elim (Q := fun p => RedRowS env M p.1 p.2) h hI.wcc hp }
    (P.sub _)
theorem putW_spec {v r : Val} (h : RedRowS env M v r) :
    Triple (St.Inv env M) (putW P v r) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with w := (v, r) :: st.w })
    { hI with w := fun _ hp => mem_cons_elim (Q := fun p => RedRowS env M p.1 p.2) h hI.w hp }
    (P.sub _)
theorem putRed_spec {v r : Val} (h : RedRowS env M v r) :
    Triple (St.Inv env M) (putRed P v r) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with red := (v, r) :: st.red })
    { hI with red := fun _ hp => mem_cons_elim (Q := fun p => RedRowS env M p.1 p.2) h hI.red hp }
    (P.sub _)
theorem putTyio_spec {v r : Val} (h : IoRowS env M v r) :
    Triple (St.Inv env M) (putTyio P v r) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with tyio := (v, r) :: st.tyio })
    { hI with
      tyio := fun _ hp => mem_cons_elim (Q := fun p => IoRowS env M p.1 p.2) h hI.tyio hp }
    (P.sub _)
theorem putTyf_spec {v : Val} {T : TVal} (h : TyRowS env M v T) :
    Triple (St.Inv env M) (putTyf P v T) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with tyf := (v, T) :: st.tyf })
    { hI with tyf := fun _ hp => mem_cons_elim (Q := fun p => TyRowS env M p.1 p.2) h hI.tyf hp }
    (P.sub _)
theorem putPos_spec {a b : Val} {A : Option Val} (h : PosRowS env M a b A) :
    Triple (St.Inv env M) (putPos P a b A) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with pos := ((a, b), A) :: st.pos })
    { hI with
      pos := fun _ hp => mem_cons_elim (Q := fun p => PosRowS env M p.1.1 p.1.2 p.2) h hI.pos hp }
    (P.sub _)
theorem putNeg_spec (a b : Val) (A : Option Val) :
    Triple (St.Inv env M) (putNeg P a b A) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with neg := ((a, b), A) :: st.neg })
    { hI with } (P.sub _)
theorem putPrf_spec {v : Val} {r : Bool} (h : PrfRowS env M v r) :
    Triple (St.Inv env M) (putPrf P v r) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with prf := (v, r) :: st.prf })
    { hI with prf := fun _ hp => mem_cons_elim (Q := fun p => PrfRowS env M p.1 p.2) h hI.prf hp }
    (P.sub _)

end Ops

end NM

#print axioms NM.St.Inv.stable
#print axioms NM.St.Inv.mono
#print axioms NM.St.Inv.weaken
