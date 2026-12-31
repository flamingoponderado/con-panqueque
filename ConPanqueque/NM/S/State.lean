import ConPanqueque.NM.S.Kit

/-!
# NM/S/State: the machine's tables as explicit state, their invariant, retention and flush

`St` is the state of the stateful machine (PROOF-ARCH §15): the memo tables and the pair caches, as association lists keyed by VALUES (the flat layer turns a key into a
value id; "the id determines the value" is that layer's interning invariant).

| table | key | value | row |
|---|---|---|---|
| `wcc` | value | value | `RedRowS`: the key reduces to the value (cheap `whnf_core`) |
| `w` | value | value | `RedRowS` (`whnf`) |
| `red` | constant-headed spine | value | `RedRowS` (`unfold`: δ, then `apply_all`) |
| `tyio` | value | type value | `IoRowS`: the io row (`infer_val`, cheap grade) |
| `tyf` | value (a thunk or closure is "node + trimmed frame") | `TVal × Pend` | `TyRowS`: the full claim, and the origin of a λ-type (`PendRow`) |
| `pos` | unordered pair, SEVERAL entries | `none` / a type value | `PosRowS`: `TcAt` at no type / at that type |
| `neg` | unordered pair, SEVERAL entries | `none` / a type value | nothing (a negative entry is no fact) |
| `prf` | value | verdict | `true`: `PtAt`; `false`: nothing |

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

/-- EVERY entry of an unordered pair (the pair caches keep one verdict per type: `NM_PAIR2`). -/
def assoc2All {κ ν : Type} [DecidableEq κ] (a b : κ) : List ((κ × κ) × ν) → List ν
  | [] => []
  | ((x, y), v) :: l =>
    if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then v :: assoc2All a b l else assoc2All a b l

theorem assoc2All_mem {κ ν : Type} [DecidableEq κ] {a b : κ} {v : ν} :
    ∀ {l : List ((κ × κ) × ν)}, v ∈ assoc2All a b l → ((a, b), v) ∈ l ∨ ((b, a), v) ∈ l
  | ((x, y), w) :: l, h => by
    rw [assoc2All] at h
    split at h
    · rename_i hk
      rcases List.mem_cons.mp h with rfl | h
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl List.mem_cons_self
        · exact .inr List.mem_cons_self
      · exact (assoc2All_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · exact (assoc2All_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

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
  tyf : List (Val × (TVal × Pend)) := []
  /-- positive pair cache: `none` an untyped verdict, `some T` a verdict at the type `T`;
  a pair may have several entries, one per type, and all are read (`NM_PAIR2`) -/
  pos : List ((Val × Val) × Option Val) := []
  /-- negative pair cache (no claim) -/
  neg : List ((Val × Val) × Option Val) := []
  /-- `is_proof` memo -/
  prf : List (Val × Bool) := []
  /-- verdict memo of the λ-against-`∀` check: (λ-closure, type) ↦ verdict -/
  chk : List ((Val × Val) × Bool) := []
  /-- origins (`org`): an evaluated application ↦ a node and trimmed frame it is the value of -/
  org : List (Val × (Expr × Inst × List Val)) := []
  /-- the pairs whose closure-congruence attempt is running (`sip`; no claim) -/
  sip : List (Val × Val) := []
  /-- two memos of one table (`T_GUARD`): at `i + 1` the structure's constant with its levels,
  for whose field `i` `check_proj_guard` ran to its end; at `0` a type that is unit-like -/
  guard : List (Val × Nat) := []
  /-- the in-progress guard is on (the prototype's `NM_SIP`; `false` only for measurement) -/
  sipOn : Bool := true
  /-- a clock the machine never reads or writes (no row, not in `St.Sub`): a `Policy` may count
  its own applications in it, so that what it drops at a write can depend on WHICH write it is
  (`Policy.trace`; the flat layer's choice of the origins it records, PROOF-ARCH §21.4 item 3) -/
  clk : Nat := 0

/-! ## The check of a closure, its grading a premise

`ChkAt` of a λ-closure against a type cannot be the row of the verdict memo of `check_lam`:
`ChkAt` CONCLUDES that the closure is well denoted, and a closure is well denoted only where
its SUBJECT is (the subject's free variables may be what makes the closure's frame meaningful;
`SameAt subject closure` gives the closure's grading only under the subject's `FvarsOk`).  The
row is the membership with the closure's grading as a PREMISE; a subject's own `SameAt` claim
supplies the premise and transports the membership (`ChkPSem.transport`). -/

/-- Membership of a graded term in a graded type; the term's grading is a premise. -/
def ChkPSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e A : Expr) : Prop :=
  Sem.Frame d e → Sem.Frame d A → ∀ σ : Nat → V, FvarsOk M φ σ e → FvarsOk M φ σ A →
    WellDenoted M φ σ ρ₀ e → WellDenotedTy M φ σ ρ₀ A →
    Sem.eval M φ σ ρ₀ e ∈ˢ Sem.eval M φ σ ρ₀ A

/-- `ChkPSem` at every level valuation. -/
def ChkPAt (M : Name → List Nat → V) (d : Nat) (e A : Expr) : Prop := ∀ φ, ChkPSem M φ d e A

theorem ChkPSem.transport {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {e e' A : Expr}
    (h : SameSem M φ d e e') (hp : ChkPSem M φ d e' A) : ChkSem M φ d e A := by
  intro hfe hfA σ hσ hσA hA
  obtain ⟨hfl, hsub, hX⟩ := h hfe
  obtain ⟨hwe, hwl, heq⟩ := hX σ hσ
  exact ⟨hwe, heq ▸ hp hfl hfA σ (hσ.of_subset hsub) hσA hwl hA⟩

theorem ChkPSem.red {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {e A A' : Expr}
    (hr : RedSem M φ d A A') (h : ChkPSem M φ d e A') : ChkPSem M φ d e A := by
  intro hf hfA σ hσ hσA hw hA
  obtain ⟨hfA', hsub, hX⟩ := hr hfA
  obtain ⟨hw', heq⟩ := hX σ hσA hA.1 hA.2.ne_pt
  have x2 := h hf hfA' σ hσ (hσA.of_subset hsub) hw ⟨hw', heq ▸ hA.2⟩
  rw [heq]; exact x2

/-- **The λ rule for a closure**: `ChkSem.lam` with the λ itself as the subject and its
grading a premise. -/
theorem ChkPSem.lam {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {ty b ty' b' : Expr}
    (hd : DefEqSem M φ d ty ty')
    (hc : ChkSem M φ (d + 1) (b.instantiate1 (.fvar d ty)) (b'.instantiate1 (.fvar d ty))) :
    ChkPSem M φ d (.lam ty b) (.forallE ty' b') := by
  intro hfl hfP σ hσl hσP hwl hP
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inl rfl) hfl
  obtain ⟨hfty', hwb', hbb', hLb', hsty', hsb'⟩ := Frame.binder (Or.inr rfl) hfP
  rw [WD_lam] at hwl
  obtain ⟨hwty, hTty, hwbody⟩ := hwl
  have hP' := hP.1
  rw [WD_forallE] at hP'
  obtain ⟨hwty', hTty', hwb'x, hTb'x⟩ := hP'
  have hdom : Sem.eval M φ σ ρ₀ ty = Sem.eval M φ σ ρ₀ ty' :=
    hd hfty hfty' σ (hσl.of_subset hsty) (hσP.of_subset hsty') hwty hwty' hTty.ne_pt hTty'.ne_pt
  have hT : WellDenotedTy M φ σ ρ₀ ty := ⟨hwty, hTty⟩
  have key : ∀ x, x ∈ˢ Sem.eval M φ σ ρ₀ ty →
      Sem.eval M φ σ (push x ρ₀) b ∈ˢ Sem.eval M φ σ (push x ρ₀) b' := by
    intro x hx
    have hx' : x ∈ˢ Sem.eval M φ σ ρ₀ ty' := hdom ▸ hx
    have hσb := FvarsOk.open (hσl.of_subset hsty) (hσl.of_subset hsb) hfty.1 hwb hx hT
    have hσb' := FvarsOk.open (hσl.of_subset hsty) (hσP.of_subset hsb') hfty.1 hwb' hx hT
    have h1 := hc (Frame.open hfty hwb hbb hLb) (Frame.open hfty hwb' hbb' hLb') (setF σ d x)
      hσb hσb' ⟨(WD_open hwb'.fvarsBelow x ρ₀).mpr (hwb'x x hx'),
        by rw [eval_open hwb'.fvarsBelow]; exact hTb'x x hx'⟩
    rw [eval_open hwb.fvarsBelow, eval_open hwb'.fvarsBelow] at h1
    exact h1.2
  rw [eval_lam, eval_forallE, ← hdom]
  exact lamV_mem key (fun x hx => hTb'x x (hdom ▸ hx))

theorem ChkPAt.mono {M : Name → List Nat → V} {d l : Nat} {e A : Expr} (h : ChkPAt M l e A)
    (hw : Expr.WScoped l e) (hwA : Expr.WScoped l A) : ChkPAt M d e A := fun φ hf hfA =>
  h φ (frame_lower hf hw) (frame_lower hfA hwA)

/-! ## The rows -/

/-- **The environment grew**: a stored constant is still the same constant, and a stored
structure still has the same projection table. -/
def EnvLeT (env env' : Env) : Prop :=
  (∀ n ci, env.find? n = some ci → env'.find? n = some ci) ∧
    ∀ T, (env.find? T).isSome = true → env'.findTable? T = env.findTable? T

theorem EnvLeT.refl (env : Env) : EnvLeT env env := ⟨fun _ _ h => h, fun _ _ => rfl⟩

theorem EnvLeT.isSome {env env' : Env} (h : EnvLeT env env') {n : Name}
    (hn : (env.find? n).isSome = true) : (env'.find? n).isSome = true := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
  rw [h.1 n ci hci]; rfl

theorem EnvLeT.trans {a b c : Env} (h1 : EnvLeT a b) (h2 : EnvLeT b c) : EnvLeT a c :=
  ⟨fun n ci h => h2.1 n ci (h1.1 n ci h), fun T hT => by
    rw [h2.2 T (h1.isSome hT), h1.2 T hT]⟩

/-- A push of fresh constants, with tables at pushed names only, is a growth. -/
theorem EnvLeT.push {env : Env} {L : List ConstantInfo} {Q : List ProjTable}
    (hfr : ∀ c ∈ L, env.find? c.name = none) (hQ : ∀ t ∈ Q, ∃ c ∈ L, c.name = t.structName) :
    EnvLeT env (env.pushDelta L Q) := by
  refine ⟨fun _ _ h => ConLeche.Model.find?_pushDelta_of_fresh hfr h, fun T hT => ?_⟩
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hT
  have hT' : ((env.pushDelta L Q).find? T).isSome = true := by
    rw [ConLeche.Model.find?_pushDelta_of_fresh hfr hci]; rfl
  rw [Env.findTable?_of_isSome hT', Env.findTable?_of_isSome hT]
  show (Q.reverse ++ env.tables).find? _ = _
  rw [List.find?_append, List.find?_eq_none.mpr fun t ht he => by
    obtain ⟨c, hc, hn⟩ := hQ t (List.mem_reverse.mp ht)
    have hst : t.structName = T := by simpa using he
    have h0 := hfr c hc
    rw [hn, hst, hci] at h0; exact nomatch h0]
  rfl

section Rows
variable (env : Env) (M : Name → List Nat → V)

/-- A reduction entry. -/
def RedRowS (v r : Val) : Prop :=
  v.Good env ∧ ∀ d, v.Below d → RedAt M d v.rb r.rb ∧ r.GoodAt env d

/-- An io-grade type entry. -/
def IoRowS (v t : Val) : Prop :=
  v.Good env ∧ ∀ d, v.Below d → InferIOAt M d v.rb t.rb ∧ t.GoodAt env d

/-- **The origin of a stored λ-type** (PROOF-ARCH §20.2): the walk's invariant `PendOk`, over a
model function: the stored closure is the ROOT closure `(ty, b, inst, s0)` under the pending
arguments `σ`, for THIS subject. -/
def PendRow (d : Nat) (e : Expr) : TVal → Pend → Prop
  | .lamTy ty b inst slots, some p =>
    rbs slots = (rbs p.1).map (replFs (rbσ p.2)) ∧
      (Val.lam ty b inst p.1).GoodAt env (vds p.1) ∧ (∀ q ∈ p.2, q.2.GoodAt env d) ∧
      Cov p.2 (vds p.1) d ∧ KOk p.2 (vds p.1) ∧
      ∀ φ, PSem M φ d e (Val.lam ty b inst p.1).rb (rbσ p.2)
  | _, _ => True

/-- A full-grade type entry: the type value and the origin of a λ-type. -/
def TyRowS (v : Val) (T : TVal × Pend) : Prop :=
  v.Good env ∧ ∀ d, v.Below d →
    TClaim M d v.rb T.1 ∧ T.1.GoodAt env d ∧ PendRow env M d v.rb T.1 T.2

/-- A positive pair entry: a verdict at no type, or at the stored type. -/
def PosRowS (a b : Val) (A : Option Val) : Prop :=
  a.Good env ∧ b.Good env ∧ (∀ T, A = some T → T.Good env) ∧
    ∀ d, a.Below d → b.Below d → (∀ T, A = some T → T.Below d) →
      TcAt M d a.rb b.rb (A.map Val.rb)

/-- An `is_proof` entry: only `true` is a fact. -/
def PrfRowS (v : Val) (r : Bool) : Prop :=
  r = true → v.Good env ∧ ∀ d, v.Below d → PtAt M d v.rb

/-- A row of the λ-check memo: a `true` is the closure's membership, its grading a premise. -/
def ChkRowS (L A : Val) (r : Bool) : Prop :=
  r = true → L.Good env ∧ A.Good env ∧ ∀ d, L.Below d → A.Below d → ChkPAt M d L.rb A.rb

/-- An origin entry: the recorded thunk is good at its own depth.  (That the value is the
evaluation of the node in the frame is NOT in the row: the reader re-evaluates.) -/
def OrgRowS (o : Expr × Inst × List Val) : Prop :=
  (Val.thunk o.1 o.2.1 o.2.2).GoodAt env (vds o.2.2)

/-- A unit-like type. -/
def UnitRowS (v : Val) : Prop :=
  v.Good env ∧ ∀ d, v.Below d → ∀ φ, UnitLikeSem M φ d v.rb

/-- **A row of the guard memo** (`T_GUARD`): the guard of field `i` of the structure at these
levels holds, at every environment that grew from this one (`EnvLeT`) and at every model that
agrees with this one on the stored names.  The row is closed under both by its form; what it
costs is paid once, at the write (`guardRow_of_sem`). -/
def GuardRowS (v : Val) (j : Nat) : Prop :=
  (j = 0 → UnitRowS env M v) ∧
  ∀ i, j = i + 1 → ∀ s us, v = .const s us → ∀ (env' : Env) (M' : Name → List Nat → V),
    EnvLeT env env' → AgreeOn env M M' → ∀ entry, env'.findProj? s i = some entry →
      ∀ φ, ProjGuardSem env' M' φ entry us

/-- **The state invariant**: every entry of every table satisfies its row. -/
structure St.Inv (st : St) : Prop where
  wcc : ∀ p ∈ st.wcc, RedRowS env M p.1 p.2
  w : ∀ p ∈ st.w, RedRowS env M p.1 p.2
  red : ∀ p ∈ st.red, RedRowS env M p.1 p.2
  tyio : ∀ p ∈ st.tyio, IoRowS env M p.1 p.2
  tyf : ∀ p ∈ st.tyf, TyRowS env M p.1 p.2
  pos : ∀ p ∈ st.pos, PosRowS env M p.1.1 p.1.2 p.2
  prf : ∀ p ∈ st.prf, PrfRowS env M p.1 p.2
  chk : ∀ p ∈ st.chk, ChkRowS env M p.1.1 p.1.2 p.2
  org : ∀ p ∈ st.org, OrgRowS env p.2
  guard : ∀ p ∈ st.guard, GuardRowS env M p.1 p.2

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
  chk : ∀ p ∈ st'.chk, p ∈ st.chk
  org : ∀ p ∈ st'.org, p ∈ st.org
  guard : ∀ p ∈ st'.guard, p ∈ st.guard

theorem St.Sub.refl (st : St) : st.Sub st :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- **Flush is sound, whatever is dropped and whenever**: a state with fewer entries (and any
negative cache, any budget) satisfies the invariant. -/
theorem St.Inv.weaken {env : Env} {M : Name → List Nat → V} {st st' : St}
    (h : St.Inv env M st) (hs : st'.Sub st) : St.Inv env M st' :=
  ⟨fun p hp => h.wcc p (hs.wcc p hp), fun p hp => h.w p (hs.w p hp),
    fun p hp => h.red p (hs.red p hp), fun p hp => h.tyio p (hs.tyio p hp),
    fun p hp => h.tyf p (hs.tyf p hp), fun p hp => h.pos p (hs.pos p hp),
    fun p hp => h.prf p (hs.prf p hp), fun p hp => h.chk p (hs.chk p hp),
    fun p hp => h.org p (hs.org p hp), fun p hp => h.guard p (hs.guard p hp)⟩

theorem St.Inv.init (env : Env) (M : Name → List Nat → V) : St.Inv env M {} :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => (nomatch h)⟩

/-- A step that the head machine leaves to the general engine: a value that is its own weak head
normal form is recorded as such, a value is reduced by `whnf`, or a closure is evaluated, whose origins are recorded. -/
inductive MCmd where
  | mark (K : Val)
  | red (X : Val)
  | org (e : Expr) (i : Inst) (l : List Val)

/-- What a run of the head machine is told: nothing (the general engine is to do it), or the
steps that it leaves to the general engine and its result. -/
abbrev MEv := Option (List MCmd × Val)

/-- A number that the policy tells (`pickS`): a result without steps, a numeral. -/
def MEv.num : MEv → Nat
  | some ([], .lit (.natVal n)) => n
  | _ => 0

/-- An event of a trace: the origins that a table write keeps, or a run of the head machine. -/
inductive Ev where
  | org (l : List (Val × (Expr × Inst × List Val)))
  | mach (e : MEv)

/-- **A flush / eviction policy**: any function that only drops entries.  The machine applies
it at every table write. -/
structure Policy where
  f : St → St
  sub : ∀ st, (f st).Sub st
  /-- what the head machine is told at a clock (`machS`, NM/S/Whnf.lean); sound whatever it is -/
  ev : Nat → MEv := fun _ => none

/-- The policy that keeps everything. -/
def Policy.keep : Policy := { f := id, sub := St.Sub.refl }

/-- **The policy of a trace**: at its `j`-th application the origin table becomes `tr j`,
provided that only drops entries (`tr j = none`, or a list that is not contained in the table:
nothing is dropped); every other table is kept.  The policy counts its applications in `clk`.
With it, "which of the origins of an evaluation are recorded, and in which order" is a
parameter of the machine: the origin write appends all of them (`putOrgs`) and the policy
keeps the ones the trace names. -/
def Policy.trace (tr : Nat → Option Ev) : Policy where
  f st :=
    { st with
      clk := st.clk + 1
      org := match tr st.clk with
        | some (.org l) => if ∀ p ∈ l, p ∈ st.org then l else st.org
        | _ => st.org }
  ev c := match tr c with
    | some (.mach e) => e
    | _ => none
  sub st :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h, fun p hp => by
        dsimp only at hp
        split at hp
        · split at hp
          · rename_i h; exact h p hp
          · exact hp
        · exact hp, fun _ h => h⟩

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

theorem UnitLikeSem.agree (hM : AgreeOn env M M') {φ : Name → Nat} {d : Nat} {T : Expr}
    (hT : Supp env T) (h : UnitLikeSem M φ d T) : UnitLikeSem M' φ d T := by
  intro hf σ hσ hw x y
  rw [← eval_congr_M hM ρ₀ hT.1]
  exact h hf σ ((fvarsOk_congr hM hT).mpr hσ) (wdTy_congr (AgreeOn.symm' hM) hT.1 hw) x y

theorem ChkPAt.agree (hM : AgreeOn env M M') {d : Nat} {e A : Expr} (he : Supp env e)
    (hA : Supp env A) (h : ChkPAt M d e A) : ChkPAt M' d e A := by
  intro φ hf hfA σ hσ hσA hw hwA
  rw [← eval_congr_M hM ρ₀ he.1, ← eval_congr_M hM ρ₀ hA.1]
  exact h φ hf hfA σ ((fvarsOk_congr hM he).mpr hσ) ((fvarsOk_congr hM hA).mpr hσA)
    ((WD_congr_M hM ρ₀ he.1).mpr hw) (wdTy_congr (AgreeOn.symm' hM) hA.1 hwA)

theorem TClaim.agree (hM : AgreeOn env M M') {d : Nat} {e : Expr} {T : TVal} (he : Supp env e)
    (hT : T.GoodAt env d) (h : TClaim M d e T) : TClaim M' d e T := by
  cases T with
  | val t => exact InferAt.agree hM he hT.res.supp h
  | lamTy ty b inst slots =>
    exact SameAt.agree hM he (show (Val.lam ty b inst slots).GoodAt env d from hT).res.supp h

theorem PSem.agree (hM : AgreeOn env M M') {φ : Name → Nat} {d : Nat} {e L : Expr}
    {σ : List (Nat × Expr)} (he : Supp env e) (hL : Supp env L) (hσ : ∀ p ∈ σ, Supp env p.2)
    (h : PSem M φ d e L σ) : PSem M' φ d e L σ := by
  intro hfr
  obtain ⟨h1, h2, h3, h4, h5⟩ := h hfr
  refine ⟨h1, h2, h3, h4, fun σv hσv => ?_⟩
  obtain ⟨h6, h7⟩ := h5 σv ((fvarsOk_congr hM he).mpr hσv)
  have hu : updS M φ σv σ = updS M' φ σv σ := by
    funext lv
    simp only [updS]
    cases hl : look σ lv with
    | none => rfl
    | some a => exact eval_congr_M hM ρ₀ (hσ _ (look_mem hl)).1
  exact ⟨hu ▸ (fvarsOk_congr hM hL).mp h6,
    fun p hp => (WD_congr_M hM ρ₀ (hσ p hp).1).mp (h7 p hp)⟩

theorem PendRow.agree (hM : AgreeOn env M M') {d : Nat} {e : Expr} {T : TVal} {og : Pend}
    (he : Supp env e) (h : PendRow env M d e T og) : PendRow env M' d e T og := by
  cases T with
  | val t => cases og <;> trivial
  | lamTy ty b inst slots =>
    cases og with
    | none => trivial
    | some p =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨h1, h2, h3, h4, h5, fun φ => PSem.agree hM he h2.res.supp (fun q hq => ?_) (h6 φ)⟩
      rw [rbσ, List.mem_map] at hq
      obtain ⟨q0, hq0, rfl⟩ := hq
      exact (h3 q0 hq0).res.supp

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
    ⟨g, fun d hb => ⟨TClaim.agree hM g.supp (r d hb).2.1 (r d hb).1, (r d hb).2.1,
      PendRow.agree hM g.supp (r d hb).2.2⟩⟩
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
  chk p hp := fun ht => let ⟨g, gA, r⟩ := h.chk p hp ht
    ⟨g, gA, fun d hb hbA => ChkPAt.agree hM g.supp gA.supp (r d hb hbA)⟩
  org := h.org
  guard p hp := ⟨fun h0 => let ⟨g, r⟩ := (h.guard p hp).1 h0
      ⟨g, fun d hb φ => UnitLikeSem.agree hM g.supp (r d hb φ)⟩,
    fun i hi s us hv env' M'' hle hag =>
      (h.guard p hp).2 i hi s us hv env' M'' hle fun n hn => (hM n hn).trans (hag n hn)⟩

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

theorem PendRow.push (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    {d : Nat} {e : Expr} {T : TVal} {og : Pend} (h : PendRow env M d e T og) :
    PendRow env' M d e T og := by
  cases T with
  | val t => cases og <;> trivial
  | lamTy ty b inst slots =>
    cases og with
    | none => trivial
    | some p =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨h1, h2.push hf, fun q hq => (h3 q hq).push hf, h4, h5, h6⟩

/-- The invariant is monotone in the environment's lookups. -/
theorem St.Inv.push (hle : EnvLeT env env') {st : St} (h : St.Inv env M st) :
    St.Inv env' M st :=
  have hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true :=
    fun _ hn => hle.isSome hn
  { wcc := fun p hp => let ⟨g, r⟩ := h.wcc p hp
      ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.push hf⟩⟩
    w := fun p hp => let ⟨g, r⟩ := h.w p hp
      ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.push hf⟩⟩
    red := fun p hp => let ⟨g, r⟩ := h.red p hp
      ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.push hf⟩⟩
    tyio := fun p hp => let ⟨g, r⟩ := h.tyio p hp
      ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.push hf⟩⟩
    tyf := fun p hp => let ⟨g, r⟩ := h.tyf p hp
      ⟨g.push hf, fun d hb => ⟨(r d hb).1, (r d hb).2.1.push hf, (r d hb).2.2.push hf⟩⟩
    pos := fun p hp => let ⟨ga, gb, gA, r⟩ := h.pos p hp
      ⟨ga.push hf, gb.push hf, fun T hT => (gA T hT).push hf, r⟩
    prf := fun p hp => fun ht => let ⟨g, r⟩ := h.prf p hp ht
      ⟨g.push hf, r⟩
    chk := fun p hp => fun ht => let ⟨g, gA, r⟩ := h.chk p hp ht
      ⟨g.push hf, gA.push hf, r⟩
    org := fun p hp => Val.GoodAt.push hf (h.org p hp)
    guard := fun p hp => ⟨fun h0 => let ⟨g, r⟩ := (h.guard p hp).1 h0
        ⟨g.push hf, r⟩,
      fun i hi s us hv env'' M'' hle' hag =>
        (h.guard p hp).2 i hi s us hv env'' M'' (hle.trans hle') fun n hn => hag n (hf n hn)⟩ }


/-- **`Core.mono`**: the invariant survives the push of fresh constants, and of tables at
their names. -/
theorem St.Inv.mono {env : Env} {L : List ConstantInfo} {Q : List ProjTable} {st : St}
    (hfr : ∀ c ∈ L, env.find? c.name = none) (hQ : ∀ t ∈ Q, ∃ c ∈ L, c.name = t.structName)
    (h : St.Inv env M st) : St.Inv (env.pushDelta L Q) M st :=
  h.push (EnvLeT.push hfr hQ)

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
def getTyf (v : Val) : M St (Option (TVal × Pend)) := fun st => .ok (assoc v st.tyf) st
def putTyf (v : Val) (T : TVal × Pend) : M St Unit :=
  M.modify fun st => P.f { st with tyf := (v, T) :: st.tyf }
def getPos (a b : Val) : M St (List (Option Val)) := fun st => .ok (assoc2All a b st.pos) st
def putPos (a b : Val) (A : Option Val) : M St Unit :=
  M.modify fun st => P.f { st with pos := ((a, b), A) :: st.pos }
def getNeg (a b : Val) : M St (List (Option Val)) := fun st => .ok (assoc2All a b st.neg) st
def putNeg (a b : Val) (A : Option Val) : M St Unit :=
  M.modify fun st => P.f { st with neg := ((a, b), A) :: st.neg }
/-- The origin of a value, if one is recorded AND its frame is in scope where the value is
(`vd(frame) <= vd(value)`: the read-side test for `OrgOk`). -/
def St.orgOf (st : St) (v : Val) : Option (Expr × Inst × List Val) :=
  match assoc v st.org with
  | some o => if vds o.2.2 ≤ v.vd then some o else none
  | none => none
def getOrg : M St (Val → Option (Expr × Inst × List Val)) := fun st => .ok st.orgOf st
/-- **The origin write**: the origins of one evaluation, in evaluation order, AFTER the entries
already there (the first origin recorded for a value is the one read, as in the prototype).
The policy is applied at EVERY call, also when the evaluation has no origin: the number of
policy applications of a run is then a function of its call sequence, which is what lets the
flat layer name each of them (`Policy.trace`, `L2/Tab`). -/
def putOrgs (l : List OrgE) : M St Unit :=
  M.modify fun st => P.f { st with org := st.org ++ l }
def getPrf (v : Val) : M St (Option Bool) := fun st => .ok (assoc v st.prf) st
def putPrf (v : Val) (r : Bool) : M St Unit :=
  M.modify fun st => P.f { st with prf := (v, r) :: st.prf }
/-- **A choice**: a number that the policy tells.  Conversion asks it where several ways to go on
are sound and which one is taken is a matter of speed: how many steps are allowed, whether a rule
is tried, how far a side is unfolded.  Nothing is claimed of the number; `0` is the plain way. -/
def pickS : M St Nat := fun st => .ok (P.ev st.clk).num (P.f st)
/-- The guard memo read (`tab_get(T_GUARD, key)`). -/
def getGuard (v : Val) (j : Nat) : M St Bool := fun st => .ok (decide ((v, j) ∈ st.guard)) st
/-- The guard memo written (`tab_put(T_GUARD, key, …)`). -/
def putGuard (v : Val) (j : Nat) : M St Unit :=
  M.modify fun st => P.f { st with guard := (v, j) :: st.guard }
/-- A hit answers `true` and skips the computation; a computation that ran to its end with
`true` is recorded. -/
def onceS (v : Val) (j : Nat) (c : M St Bool) : M St Bool :=
  getGuard v j >>= fun hit =>
    match hit with
    | true => pure true
    | false => c >>= fun r =>
      match r with
      | true => putGuard P v j >>= fun _ => pure true
      | false => pure false
/-- **The memo of `check_proj_guard`** at the field `i`. -/
def guardMemoS (v : Val) (i : Nat) (c : M St Bool) : M St Bool := onceS P v (i + 1) c
/-- **The memo of `unit_like`** at a head normal form. -/
def unitMemoS (v : Val) (c : M St Bool) : M St Bool := onceS P v 0 c

def getChk (L A : Val) : M St (Option Bool) := fun st => .ok (assoc (L, A) st.chk) st
def putChk (L A : Val) (r : Bool) : M St Unit :=
  M.modify fun st => P.f { st with chk := ((L, A), r) :: st.chk }

variable {env : Env} {M : Name → List Nat → V} {P}

theorem getChk_spec (L A : Val) :
    Triple (St.Inv env M) (getChk L A) fun o => ∀ r, o = some r → ChkRowS env M L A r :=
  fun _ hI => ⟨fun _ h => hI.chk _ (assoc_mem h), hI⟩
/-! ### Choices -/

theorem pickS_spec : Triple (St.Inv env M) (pickS P) fun _ => True :=
  fun st hI => ⟨trivial, hI.weaken (P.sub st)⟩

/-! ### The in-progress guard of the closure congruence (PROOF-ARCH §21.2)

`sip` is the stack of the pairs whose congruence attempt (the entry loop of `same_closure`) is
running.  An attempt on a pair that is on the stack answers `false`: "not established by this
rule".  The stack is restored when the attempt ends, also when it ends "out of budget".  The
invariant does not mention `sip`, and a `false` of the congruence carries no claim, so the
guard has no proof obligation beyond keeping the invariant. -/

theorem St.Inv.sip {st : St} (h : St.Inv env M st) (l : List (Val × Val)) :
    St.Inv env M { st with sip := l } :=
  h.weaken ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- **Run a congruence attempt on the pair `(a, b)` under the in-progress guard.** -/
def sipGuard (a b : Val) (c : NM.M St Bool) : NM.M St Bool := fun st =>
  if st.sipOn = false then c st
  else if (a, b) ∈ st.sip then .ok false st
  else
    match c { st with sip := (a, b) :: st.sip } with
    | .ok r st' => .ok r { st' with sip := st.sip }
    | .out st' => .out { st' with sip := st.sip }
    | .err => .err

theorem sipGuard_spec {a b : Val} {c : NM.M St Bool} {Q : Prop}
    (h : Triple (St.Inv env M) c fun r => r = true → Q) :
    Triple (St.Inv env M) (sipGuard a b c) fun r => r = true → Q := by
  intro st hI
  unfold sipGuard
  split
  · exact h st hI
  · split
    · exact ⟨fun h => (nomatch h), hI⟩
    · have h' := h { st with sip := (a, b) :: st.sip } (hI.sip _)
      split
      · rename_i r st' he
        rw [he] at h'
        exact ⟨h'.1, h'.2.sip _⟩
      · rename_i st' he
        rw [he] at h'
        exact St.Inv.sip h' _
      · trivial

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
theorem putTyf_spec {v : Val} {T : TVal × Pend} (h : TyRowS env M v T) :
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

theorem putChk_spec {L A : Val} {r : Bool} (h : ChkRowS env M L A r) :
    Triple (St.Inv env M) (putChk P L A r) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with chk := ((L, A), r) :: st.chk })
    { hI with chk := fun _ hp =>
        mem_cons_elim (Q := fun p => ChkRowS env M p.1.1 p.1.2 p.2) h hI.chk hp }
    (P.sub _)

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
    Triple (St.Inv env M) (getPos a b) fun o => ∀ A, A ∈ o →
      PosRowS env M a b A ∨ PosRowS env M b a A :=
  fun _ hI => ⟨fun _ h => (assoc2All_mem h).imp (hI.pos _) (hI.pos _), hI⟩
theorem getNeg_spec (a b : Val) : Triple (St.Inv env M) (getNeg a b) fun _ => True :=
  fun _ hI => ⟨trivial, hI⟩
theorem putOrgs_spec {l : List OrgE} {d : Nat} (h : ∀ p ∈ l, OrgGood env d p) :
    Triple (St.Inv env M) (putOrgs P l) fun _ => True :=
  Triple.modify fun st hI => by
    refine St.Inv.weaken (st := { st with org := st.org ++ l })
      { hI with org := fun p hp => ?_ } (P.sub _)
    rcases List.mem_append.mp hp with hp | hp
    · exact hI.org p hp
    · have := (h p hp).at_vd
      rwa [Val.vd] at this
/-- The origins read are in scope wherever their values are (`OrgOk`, at every depth). -/
theorem getOrg_spec : Triple (St.Inv env M) getOrg fun org =>
    ∀ d v e i s, org v = some (e, i, s) → v.GoodAt env d → (Val.thunk e i s).GoodAt env d := by
  intro st hI
  refine ⟨fun d v e i s ho hv => ?_, hI⟩
  unfold St.orgOf at ho
  split at ho
  · rename_i o ho2
    split at ho
    · rename_i hle
      obtain rfl := Option.some.inj ho
      exact (hI.org _ (assoc_mem ho2)).mono (Nat.le_trans hle hv.below.vd_le)
    · exact nomatch ho
  · exact nomatch ho
theorem getPrf_spec (v : Val) :
    Triple (St.Inv env M) (getPrf v) fun o => ∀ r, o = some r → PrfRowS env M v r :=
  fun _ hI => ⟨fun _ h => hI.prf _ (assoc_mem h), hI⟩

theorem getGuard_spec (v : Val) (i : Nat) :
    Triple (St.Inv env M) (getGuard v i) fun hit => hit = true → GuardRowS env M v i :=
  fun _ hI => ⟨fun h => hI.guard (v, i) (of_decide_eq_true h), hI⟩
theorem putGuard_spec {v : Val} {i : Nat} (h : GuardRowS env M v i) :
    Triple (St.Inv env M) (putGuard P v i) fun _ => True :=
  Triple.modify fun st hI => St.Inv.weaken (st := { st with guard := (v, i) :: st.guard })
    { hI with
      guard := fun _ hp => mem_cons_elim (Q := fun p => GuardRowS env M p.1 p.2) h hI.guard hp }
    (P.sub _)

/-- **The write of a guard row**: at a stored entry, the guard's claim holds at every grown
environment and every model that agrees on the stored names (the entry is the same entry, its
constructor and its structure the same constants, and the claim reads the model at their
types only). -/
theorem guardRow_of_sem {env : Env} (m : EnvModel V env) {s : Name} {us : List Level} {i : Nat}
    {entry : ProjEntry} (hent : env.findProj? s i = some entry)
    (h : ∀ φ, ProjGuardSem env m.M φ entry us) : GuardRowS env m.M (.const s us) (i + 1) := by
  refine ⟨(fun h => nomatch h), ?_⟩
  intro i' hi' s' us' hv env' M' hle hag entry' hent' φ
  cases hi'
  cases hv
  have hs : (env.find? s).isSome = true := by
    obtain ⟨tbl, hf', -, -⟩ := Env.findProj?_some hent
    exact (Env.findTable?_mem hf').2.2
  have he : entry' = entry := by
    unfold Env.findProj? at hent hent'
    rw [hle.2 s hs] at hent'
    exact Option.some.inj (hent'.symm.trans hent)
  subst he
  obtain ⟨-, -, -, -, -, cvC0, T0, hC0, -, -⟩ := m.laws.proj_ok.towerHead hent
  intro cvC nP nF iT hfC hlen hlT
  rw [hle.1 _ _ hC0] at hfC
  cases hfC
  have hg := h φ cvC0 _ _ _ hC0 hlen fun cvT caps hf => hlT cvT caps (hle.1 _ _ hf)
  have hCr := constsResolve_storedType m.wf hC0 us
  simp only [ConstantInfo.toConstantVal] at hCr
  have hrows : ∀ u, RowsAt m.M φ entry' us cvC0 u → RowsAt M' φ entry' us cvC0 u :=
    fun u hr hs => towerRowsAtS_back (AgreeOn.symm' hag) hCr (hr hs)
  rcases hg with ⟨cvT, caps, s0, hf, hres, hz⟩ | hr | ⟨cvT, caps, u, hf, htow, hor⟩
  · exact .inl ⟨cvT, caps, s0, hle.1 _ _ hf, hres, hz⟩
  · exact .inr (.inl (hrows 0 hr))
  · have hTr := constsResolve_storedType m.wf hf us
    simp only [ConstantInfo.toConstantVal] at hTr
    refine .inr (.inr ⟨cvT, caps, u, hle.1 _ _ hf, ?_, hor.imp_right (hrows u)⟩)
    unfold evalS
    rw [← eval_congr_M hag _ hTr]
    exact htow

/-- **The memo of the guard is sound**: a hit is a row, read at this environment and model;
a `true` of the guard is written as a row. -/
theorem guardMemoS_spec {env : Env} (m : EnvModel V env) {s : Name} {us : List Level} {i : Nat}
    {entry : ProjEntry} {c : NM.M St Bool} (hent : env.findProj? s i = some entry)
    (hc : Triple (St.Inv env m.M) c fun r => r = true → ∀ φ, ProjGuardSem env m.M φ entry us) :
    Triple (St.Inv env m.M) (guardMemoS P (.const s us) i c) fun r => r = true →
      ∀ φ, ProjGuardSem env m.M φ entry us := by
  unfold guardMemoS onceS
  refine Triple.bind (getGuard_spec _ _) fun hit hhit => ?_
  cases hit with
  | true =>
    exact Triple.pure fun _ φ =>
      (hhit rfl).2 i rfl s us rfl env m.M (EnvLeT.refl env) (fun _ _ => rfl) entry hent φ
  | false =>
    refine Triple.bind hc fun r hr => ?_
    cases r with
    | true =>
      exact Triple.bind (putGuard_spec (guardRow_of_sem m hent (hr rfl)))
        fun _ _ => Triple.pure fun _ => hr rfl
    | false => exact Triple.pure fun h => nomatch h

/-- **The memo of `unit_like` is sound.** -/
theorem unitMemoS_spec {env : Env} (m : EnvModel V env) {T : Val} {c : NM.M St Bool}
    (hc : ∀ d, T.GoodAt env d →
      Triple (St.Inv env m.M) c fun r => r = true → ∀ φ, UnitLikeSem m.M φ d T.rb)
    (d : Nat) (hT : T.GoodAt env d) :
    Triple (St.Inv env m.M) (unitMemoS P T c) fun r => r = true → ∀ φ, UnitLikeSem m.M φ d T.rb := by
  unfold unitMemoS onceS
  refine Triple.bind (getGuard_spec _ _) fun hit hhit => ?_
  cases hit with
  | true => exact Triple.pure fun _ => ((hhit rfl).1 rfl).2 d hT.below
  | false =>
    refine Triple.bind (Triple.all (hc d hT) hc) fun r hr => ?_
    cases r with
    | true =>
      exact Triple.bind (putGuard_spec ⟨fun _ => ⟨hT.toGood, fun d' hb => hr.2 d' ⟨hT.toGood, hb⟩ rfl⟩,
        (fun _ h => nomatch h)⟩) fun _ _ => Triple.pure fun _ => hr.1 rfl
    | false => exact Triple.pure fun h => nomatch h

end Ops

end NM

#print axioms NM.St.Inv.stable
#print axioms NM.St.Inv.mono
#print axioms NM.St.Inv.weaken
