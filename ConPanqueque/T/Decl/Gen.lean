import ConPanqueque.T.PinRead
import ConRon.Arena.DeclCheck
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Straight-line term building

The certificate statements are fixed terms over the pinned names and a few given terms.  The port builds one by
a straight-line program: a block of *registers* in the value heap holds the terms built so far, and each `Op`
interns one node over earlier registers and appends it.  A generator `G α` writes such a program while it
computes the registers of its answer; `Sim` relates it to the twin's builder, one twin `do` line at a time.
The program refines the twin once and for all (`GenSpec`'s `specR_opsI`).
-/

namespace ConPanqueque.T.Decl.Gen

open ConPanqueque.T

set_option autoImplicit false

/-! ## Programs over registers -/

inductive Op where
  /-- The pinned constant at no levels. -/
  | cst (p : Nat)
  /-- The pinned constant at `[0]`. -/
  | cst0 (p : Nat)
  /-- The pinned constant at `[1]`. -/
  | cst1 (p : Nat)
  | app (a b : Nat)
  | all (a b : Nat)
  /-- The numeral `k`, `0 < k < 2^64`. -/
  | lit (k : Nat)
  /-- The free variable `i` at the type in register `a`. -/
  | fv (i a : Nat)
  /-- Field `0` of the pinned structure. -/
  | proj (p a : Nat)
  /-- `Sort 0`. -/
  | prop

/-- The operation is over registers below `n` (and in the machine's ranges). -/
def Op.ok (n : Nat) : Op → Bool
  | .cst p | .cst0 p | .cst1 p => decide (p < pinCount)
  | .app a b | .all a b => decide (a < n) && decide (b < n)
  | .lit k => decide (0 < k) && decide (k < 2 ^ 64)
  | .fv i a => decide (i < 2 ^ 63) && decide (a < n)
  | .proj p a => decide (p < pinCount) && decide (a < n)
  | .prop => true

def opsOK : Nat → List Op → Bool
  | _, [] => true
  | n, o :: r => o.ok n && opsOK (n + 1) r

/-- What an operation interns, over the registers `rg`. -/
def runOp (P : Pins) (rg : List EIdx) : Op → AM EIdx
  | .cst p => internE (.const P.names[p]! P.emptyLevels)
  | .cst0 p => do
    let zs ← internLsNode [P.zeroLevel]
    internE (.const P.names[p]! zs)
  | .cst1 p => do
    let one ← internLNode (.succ P.zeroLevel)
    let us ← internLsNode [one]
    internE (.const P.names[p]! us)
  | .app a b => internE (.app (rg.getD a default) (rg.getD b default))
  | .all a b => internE (.forallE (rg.getD a default) (rg.getD b default))
  | .lit k => internE (.lit (.natVal k))
  | .fv i a => internE (.fvar i (rg.getD a default))
  | .proj p a => internE (.proj P.names[p]! 0 (rg.getD a default))
  | .prop => internE (.sort P.zeroLevel)

def runOps (P : Pins) : List Op → List EIdx → AM (List EIdx)
  | [], rg => pure rg
  | o :: r, rg => do
    let e ← runOp P rg o
    runOps P r (rg ++ [e])

/-! ## Interning keeps the pin table -/

/-- A computation that does not touch the pin table. -/
def KeepsPins {α : Type} (m : AM α) : Prop := ∀ s a s', m s = .ok (a, s') → s'.pins = s.pins

theorem bind_ok {α β : Type} {m : AM α} {k : α → AM β} {s : AState} {b : β} {s' : AState}
    (h : (m >>= k) s = .ok (b, s')) : ∃ a s1, m s = .ok (a, s1) ∧ k a s1 = .ok (b, s') := by
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · exact absurd h (by simp)
  · rename_i r hr; exact ⟨r.1, r.2, hr, h⟩

theorem bind_run {α β : Type} {m : AM α} {k : α → AM β} {s : AState} {a : α} {s1 : AState}
    (h : m s = .ok (a, s1)) : (m >>= k) s = k a s1 := by
  simp only [bind, StateT.bind, Except.bind, h]

theorem keeps_bind {α β : Type} {m : AM α} {k : α → AM β} (hm : KeepsPins m) (hk : ∀ a, KeepsPins (k a)) :
    KeepsPins (m >>= k) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  exact (hk a _ _ _ h2).trans (hm _ _ _ h1)

theorem keeps_pure {α : Type} (a : α) : KeepsPins (pure a : AM α) := by
  intro s b s' h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]

theorem keeps_of {α : Type} {m : AM α}
    (h : ∀ s : AState, (∃ a, m s = .ok (a, s)) ∨ (∃ a st, m s = .ok (a, { s with store := st })) ∨ ∃ e, m s = .error e) :
    KeepsPins m := by
  intro s a s' h'
  rcases h s with ⟨b, hb⟩ | ⟨b, st, hb⟩ | ⟨e, hb⟩ <;> rw [hb] at h'
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h'; rw [← h'.2]
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h'; rw [← h'.2]
  · exact absurd h' (by simp)

theorem keeps_internNodeE (v : ENodeView) : KeepsPins (internNodeE v) := keeps_of fun s => by
  unfold internNodeE
  rcases hf : s.store.find? v with _ | x
  · by_cases hc : (if s.store.scratchOn then s.store.scr.sizeOf v else s.store.pers.sizeOf v) < v.cap
    · exact Or.inr (Or.inl ⟨_, _, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, StateT.pure, Except.pure, hf, hc, ite_true]; rfl⟩)
    · exact Or.inr (Or.inr ⟨_, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, Except.pure, hf, hc, ite_false]; rfl⟩)
  · exact Or.inl ⟨x, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
      pure, StateT.pure, Except.pure, hf]⟩

theorem keeps_internLamE (a b : EIdx) : KeepsPins (internLamE a b) := keeps_of fun s => by
  unfold internLamE
  rcases hf : s.store.findBind ETag.lam a b with _ | x
  · by_cases hc : (if s.store.scratchOn then s.store.scr.bindSizeOf ETag.lam
        else s.store.pers.bindSizeOf ETag.lam) < Idx.idxCap
    · exact Or.inr (Or.inl ⟨_, _, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, StateT.pure, Except.pure, hf, hc, ite_true]; rfl⟩)
    · exact Or.inr (Or.inr ⟨_, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, Except.pure, hf, hc, ite_false]; rfl⟩)
  · exact Or.inl ⟨x, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
      pure, StateT.pure, Except.pure, hf]⟩

theorem keeps_internForallEE (a b : EIdx) : KeepsPins (internForallEE a b) := keeps_of fun s => by
  unfold internForallEE
  rcases hf : s.store.findBind ETag.forallE a b with _ | x
  · by_cases hc : (if s.store.scratchOn then s.store.scr.bindSizeOf ETag.forallE
        else s.store.pers.bindSizeOf ETag.forallE) < Idx.idxCap
    · exact Or.inr (Or.inl ⟨_, _, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, StateT.pure, Except.pure, hf, hc, ite_true]; rfl⟩)
    · exact Or.inr (Or.inr ⟨_, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, Except.pure, hf, hc, ite_false]; rfl⟩)
  · exact Or.inl ⟨x, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
      pure, StateT.pure, Except.pure, hf]⟩

theorem keeps_internLNode (v : LNodeView) : KeepsPins (internLNode v) := keeps_of fun s => by
  unfold internLNode
  rcases hf : s.store.ls.find? v with _ | x
  · by_cases hc : (if s.store.ls.scratchOn then s.store.ls.scr.sizeOf v else s.store.ls.pers.sizeOf v) < Idx.idxCap
    · exact Or.inr (Or.inl ⟨_, _, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, StateT.pure, Except.pure, hf, hc, ite_true]; rfl⟩)
    · exact Or.inr (Or.inr ⟨_, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, Except.pure, hf, hc, ite_false]; rfl⟩)
  · exact Or.inl ⟨x, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
      pure, StateT.pure, Except.pure, hf]⟩

theorem keeps_internLsNode (v : LsNodeView) : KeepsPins (internLsNode v) := keeps_of fun s => by
  unfold internLsNode
  rcases hf : s.store.lss.find? v with _ | x
  · by_cases hc : (if s.store.lss.scratchOn then s.store.lss.scr.sizeOf v else s.store.lss.pers.sizeOf v) < Idx.idxCap
    · exact Or.inr (Or.inl ⟨_, _, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, StateT.pure, Except.pure, hf, hc, ite_true]; rfl⟩)
    · exact Or.inr (Or.inr ⟨_, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
        pure, Except.pure, hf, hc, ite_false]; rfl⟩)
  · exact Or.inl ⟨x, by simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
      pure, StateT.pure, Except.pure, hf]⟩

theorem keeps_internE (v : ENodeView) : KeepsPins (internE v) := by
  cases v <;> first
    | exact keeps_internNodeE _
    | exact keeps_internLamE _ _
    | exact keeps_internForallEE _ _

theorem keeps_runOp (P : Pins) (rg : List EIdx) (o : Op) : KeepsPins (runOp P rg o) := by
  cases o <;> simp only [runOp] <;> first
    | exact keeps_internE _
    | exact keeps_bind (keeps_internLsNode _) (fun _ => keeps_internE _)
    | exact keeps_bind (keeps_internLNode _) (fun _ => keeps_bind (keeps_internLsNode _) (fun _ => keeps_internE _))

/-! ## Generators and their simulation -/

/-- A generator: from the number of registers in use, the answer and the operations to append. -/
def G (α : Type) := Nat → α × List Op

instance : Monad G where
  pure a := fun _ => (a, [])
  bind g h := fun n => ((h (g n).1 (n + (g n).2.length)).1, (g n).2 ++ (h (g n).1 (n + (g n).2.length)).2)

/-- One operation; its register. -/
def emit (o : Op) : G Nat := fun n => (n, [o])

theorem runOps_append (P : Pins) : ∀ (a b : List Op) (rg : List EIdx),
    runOps P (a ++ b) rg = (runOps P a rg >>= fun rg' => runOps P b rg')
  | [], _, _ => by simp [runOps]
  | o :: a, b, rg => by simp [runOps, runOps_append P a b]

/-- Register `x` holds `e`. -/
def At (rg : List EIdx) (x : Nat) (e : EIdx) : Prop := rg[x]? = some e

theorem At.mono {rg rg' : List EIdx} {x : Nat} {e : EIdx} (h : At rg x e) (hp : rg <+: rg') : At rg' x e := by
  obtain ⟨r, rfl⟩ := hp
  have hl : x < rg.length := (List.getElem?_eq_some_iff.mp h).1
  unfold At; rw [List.getElem?_append_left hl]; exact h

theorem At.getD {rg : List EIdx} {x : Nat} {e : EIdx} (h : At rg x e) : rg.getD x default = e := by
  simp [List.getD, show rg[x]? = some e from h]

/-- Two lists related entry by entry. -/
def Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Rel2 R as bs
  | _, _ => False

theorem Rel2.imp {α β : Type} {R R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) :
    ∀ {as : List α} {bs : List β}, Rel2 R as bs → Rel2 R' as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, h2.imp h⟩

theorem Rel2.append {α β : Type} {R : α → β → Prop} : ∀ {as as' : List α} {bs bs' : List β},
    Rel2 R as bs → Rel2 R as' bs' → Rel2 R (as ++ as') (bs ++ bs')
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, h2.append h⟩

theorem Rel2.length {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, Rel2 R as bs →
    as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h2⟩ => by simp [h2.length]

abbrev Ats (rg : List EIdx) : List Nat → List EIdx → Prop := Rel2 (At rg)

theorem Ats.mono {rg rg' : List EIdx} {xs : List Nat} {es : List EIdx} (h : Ats rg xs es) (hp : rg <+: rg') :
    Ats rg' xs es := Rel2.imp (fun _ _ h => h.mono hp) h

/-- A run of the generated operations is a run of the twin's builder, and the answers match. -/
def Sim {α β : Type} (P : Pins) (rg : List EIdx) (g : G α) (m : AM β) (Q : List EIdx → α → β → Prop) : Prop :=
  ∀ s rg' s', s.pins = P → runOps P (g rg.length).2 rg s = .ok (rg', s') →
    ∃ b, m s = .ok (b, s') ∧ s'.pins = P ∧ rg <+: rg' ∧ rg'.length = rg.length + (g rg.length).2.length ∧
      Q rg' (g rg.length).1 b

section
variable {α β γ δ : Type} {P : Pins} {rg : List EIdx}

theorem sim_pure {a : α} {b : β} {Q : List EIdx → α → β → Prop} (h : Q rg a b) :
    Sim P rg (pure a) (pure b) Q := by
  intro s rg' s' hp hr
  simp only [pure, runOps, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨b, rfl, hp, List.prefix_refl _, rfl, h⟩

theorem sim_bind {g : G α} {m : AM β} {Q : List EIdx → α → β → Prop} {h : α → G γ} {k : β → AM δ}
    {Q' : List EIdx → γ → δ → Prop} (h1 : Sim P rg g m Q)
    (h2 : ∀ rg' a b, rg <+: rg' → Q rg' a b → Sim P rg' (h a) (k b) Q') : Sim P rg (g >>= h) (m >>= k) Q' := by
  intro s rg2 s2 hp hr
  change runOps P ((g rg.length).2 ++ (h (g rg.length).1 (rg.length + (g rg.length).2.length)).2) rg s = _ at hr
  rw [runOps_append] at hr
  obtain ⟨rg1, s1, hr1, hr2⟩ := bind_ok hr
  obtain ⟨b, hb, hp1, hpre, hlen, hq⟩ := h1 s rg1 s1 hp hr1
  rw [← hlen] at hr2
  obtain ⟨d, hd, hp2, hpre2, hlen2, hq2⟩ := h2 rg1 _ b hpre hq s1 rg2 s2 hp1 hr2
  refine ⟨d, by rw [bind_run hb]; exact hd, hp2, hpre.trans hpre2, ?_, ?_⟩
  · change _ = rg.length + ((g rg.length).2 ++ (h (g rg.length).1 (rg.length + (g rg.length).2.length)).2).length
    rw [List.length_append, hlen2, ← hlen]; omega
  · change Q' rg2 (h (g rg.length).1 (rg.length + (g rg.length).2.length)).1 d
    rw [← hlen]; exact hq2

theorem sim_mono {g : G α} {m : AM β} {Q Q' : List EIdx → α → β → Prop} (h : Sim P rg g m Q)
    (hq : ∀ rg' a b, rg <+: rg' → Q rg' a b → Q' rg' a b) : Sim P rg g m Q' := by
  intro s rg' s' hp hr
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := h s rg' s' hp hr
  exact ⟨b, h1, h2, h3, h4, hq _ _ _ h3 h5⟩

/-- A twin-side read of a known value. -/
theorem sim_read {g : G α} {r : AM γ} {v : γ} {k : γ → AM β} {Q : List EIdx → α → β → Prop}
    (hr : ∀ s : AState, s.pins = P → r s = .ok (v, s)) (h : Sim P rg g (k v) Q) : Sim P rg g (r >>= k) Q := by
  intro s rg' s' hp hr'
  obtain ⟨b, h1, h2⟩ := h s rg' s' hp hr'
  exact ⟨b, by rw [bind_run (hr s hp)]; exact h1, h2⟩

/-- One operation against the twin's own way to intern the node. -/
theorem sim_emit {o : Op} {m : AM EIdx}
    (h : ∀ s, s.pins = P → ∀ a s', runOp P rg o s = .ok (a, s') → m s = .ok (a, s')) :
    Sim P rg (emit o) m At := by
  intro s rg' s' hp hr
  simp only [emit, runOps] at hr
  obtain ⟨e, s1, h1, h2⟩ := bind_ok hr
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨e, h s hp _ _ h1, (keeps_runOp P rg o _ _ _ h1).trans hp, List.prefix_append _ _, by simp [emit],
    by simp [At, emit]⟩

end

/-! ### The pin table's reads -/

/-- A full pin table. -/
def PinsFull (P : Pins) : Prop := P.names.size = pinCount

section
variable {α β : Type} {P : Pins} {rg : List EIdx}

theorem pinAt_ok (hP : PinsFull P) (i : Nat) (hi : i < pinCount) (s : AState) (hp : s.pins = P) :
    pinAt i s = .ok (P.names[i]!, s) := by
  have hi' : i < P.names.size := by rw [hP]; exact hi
  simp [pinAt, hp, hi', get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure, StateT.pure,
    Except.bind, Except.pure]

theorem emptyLevels_ok (hP : PinsFull P) (s : AState) (hp : s.pins = P) :
    pinEmptyLevels s = .ok (P.emptyLevels, s) := by
  have : pinsReady s = true := by simp [pinsReady, hp, show P.names.size = pinCount from hP]
  simp [pinEmptyLevels, this, hp, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    pure, StateT.pure, Except.bind, Except.pure]

theorem zeroLevel_ok (hP : PinsFull P) (s : AState) (hp : s.pins = P) :
    pinZeroLevel s = .ok (P.zeroLevel, s) := by
  have : pinsReady s = true := by simp [pinsReady, hp, show P.names.size = pinCount from hP]
  simp [pinZeroLevel, this, hp, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    pure, StateT.pure, Except.bind, Except.pure]

theorem sim_pin {g : G α} {k : NIdx → AM β} {Q : List EIdx → α → β → Prop} (hP : PinsFull P) (i : Nat)
    (hi : i < pinCount) (h : Sim P rg g (k P.names[i]!) Q) : Sim P rg g (pinAt i >>= k) Q :=
  sim_read (pinAt_ok hP i hi) h

theorem sim_zero {g : G α} {k : LIdx → AM β} {Q : List EIdx → α → β → Prop} (hP : PinsFull P)
    (h : Sim P rg g (k P.zeroLevel) Q) : Sim P rg g (zeroLevel >>= k) Q :=
  sim_read (zeroLevel_ok hP) h

/-! ### The nodes -/

theorem sim_cst (hP : PinsFull P) (p : Nat) : Sim P rg (emit (.cst p)) (constE P.names[p]!) At :=
  sim_emit fun s hp a s' h => by
    unfold constE emptyLevels; rw [bind_run (emptyLevels_ok hP s hp)]; exact h

theorem sim_cst0 (hP : PinsFull P) (p : Nat) : Sim P rg (emit (.cst0 p)) (constEZero P.names[p]!) At :=
  sim_emit fun s hp a s' h => by
    unfold constEZero zeroLevel; rw [bind_run (zeroLevel_ok hP s hp)]; exact h

theorem sim_app {a b : Nat} {ea eb : EIdx} (ha : At rg a ea) (hb : At rg b eb) :
    Sim P rg (emit (.app a b)) (internE (.app ea eb)) At :=
  sim_emit fun s hp x s' h => by simp only [runOp, ha.getD, hb.getD] at h; exact h

theorem sim_all {a b : Nat} {ea eb : EIdx} (ha : At rg a ea) (hb : At rg b eb) :
    Sim P rg (emit (.all a b)) (internE (.forallE ea eb)) At :=
  sim_emit fun s hp x s' h => by simp only [runOp, ha.getD, hb.getD] at h; exact h

theorem sim_lit (k : Nat) : Sim P rg (emit (.lit k)) (internE (.lit (.natVal k))) At :=
  sim_emit fun _ _ _ _ h => h

theorem sim_fv {i a : Nat} {ea : EIdx} (ha : At rg a ea) :
    Sim P rg (emit (.fv i a)) (internE (.fvar i ea)) At :=
  sim_emit fun s hp x s' h => by simp only [runOp, ha.getD] at h; exact h

theorem sim_proj {p a : Nat} {ea : EIdx} (ha : At rg a ea) :
    Sim P rg (emit (.proj p a)) (internE (.proj P.names[p]! 0 ea)) At :=
  sim_emit fun s hp x s' h => by simp only [runOp, ha.getD] at h; exact h

theorem sim_prop : Sim P rg (emit .prop) (internE (.sort P.zeroLevel)) At :=
  sim_emit fun _ _ _ _ h => h

end

/-- `At` (and `Ats`) facts carried to a longer register list. -/
syntax "at_tac" : tactic
macro_rules
  | `(tactic| at_tac) => `(tactic| first
      | assumption
      | (refine At.mono ?_ (by assumption); at_tac)
      | (refine Ats.mono ?_ (by assumption); at_tac))

end ConPanqueque.T.Decl.Gen
