import ConPanqueque.Lift.Trial.BkHh

/-!
# Trial: the classes read over the block's own parameters

con-leche reads the classes of a recursor family off the first recursor's type opened at fresh
variables, and moves their parameters to the block's afterwards. The program opens the type at
the block's parameters at once. **`classRead_of`**: the same reading.
-/

namespace ConPanqueque.Lift.Front
open ConLeche ConLeche.Verify

/-- Equal, but for what the variables carry; and those of `g` stand as `g` has them on the
right. -/
inductive Er (g : Nat → Option Expr) : Expr → Expr → Prop
  | bvar (i) : Er g (.bvar i) (.bvar i)
  | fvar (i t t') (h : ∀ p, g i = some p → p = .fvar i t') : Er g (.fvar i t) (.fvar i t')
  | sort (u) : Er g (.sort u) (.sort u)
  | const (c us) : Er g (.const c us) (.const c us)
  | lit (l) : Er g (.lit l) (.lit l)
  | app {a a' b b'} (h1 : Er g a a') (h2 : Er g b b') : Er g (.app a b) (.app a' b')
  | lam {a a' b b'} (h1 : Er g a a') (h2 : Er g b b') : Er g (.lam a b) (.lam a' b')
  | pi {a a' b b'} (h1 : Er g a a') (h2 : Er g b b') : Er g (.forallE a b) (.forallE a' b')
  | letE {a a' b b' c c'} (h1 : Er g a a') (h2 : Er g b b') (h3 : Er g c c') : Er g (.letE a b c) (.letE a' b' c')
  | proj (s i) {e e'} (h : Er g e e') : Er g (.proj s i e) (.proj s i e')

inductive Ers (g : Nat → Option Expr) : List Expr → List Expr → Prop
  | nil : Ers g [] []
  | cons {a a' as as'} (h : Er g a a') (t : Ers g as as') : Ers g (a :: as) (a' :: as')

variable {g : Nat → Option Expr}

theorem Er.same : ∀ (e : Expr), e.hasFvar = false → Er g e e
  | .bvar i, _ => .bvar i
  | .fvar _ _, h => by simp [Expr.hasFvar] at h
  | .sort u, _ => .sort u
  | .const c us, _ => .const c us
  | .lit l, _ => .lit l
  | .app a b, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .app (Er.same a h.1) (Er.same b h.2)
  | .lam a b, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .lam (Er.same a h.1) (Er.same b h.2)
  | .forallE a b, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .pi (Er.same a h.1) (Er.same b h.2)
  | .letE a b c, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .letE (Er.same a h.1.1) (Er.same b h.1.2) (Er.same c h.2)
  | .proj s i e, h => by
    simp only [Expr.hasFvar] at h
    exact .proj s i (Er.same e h)

theorem Er.inst1 {e e' a a' : Expr} (h : Er g e e') (ha : Er g a a') : ∀ d, Er g (e.instantiate1 a d) (e'.instantiate1 a' d) := by
  induction h with
  | bvar i =>
    intro d
    simp only [Expr.instantiate1]
    split
    · exact ha
    · split <;> exact .bvar _
  | fvar i t t' h => exact fun d => .fvar i t t' h
  | sort u => exact fun d => .sort u
  | const c us => exact fun d => .const c us
  | lit l => exact fun d => .lit l
  | app _ _ i1 i2 => exact fun d => .app (i1 d) (i2 d)
  | lam _ _ i1 i2 => exact fun d => .lam (i1 d) (i2 (d + 1))
  | pi _ _ i1 i2 => exact fun d => .pi (i1 d) (i2 (d + 1))
  | letE _ _ _ i1 i2 i3 => exact fun d => .letE (i1 d) (i2 d) (i3 (d + 1))
  | proj s i _ ih => exact fun d => .proj s i (ih d)

/-- What stands over `g` only is the left term moved. -/
theorem Er.canon {N : Nat} (hg : ∀ i, i < N → ∃ p, g i = some p) {e e' : Expr} (h : Er g e e') : e'.fvarRange ≤ N → e.replaceFVars g = e' := by
  induction h with
  | bvar _ | sort _ | const _ _ | lit _ => exact fun _ => rfl
  | fvar i t t' h =>
    intro hr
    obtain ⟨p, hp⟩ := hg i hr
    unfold Expr.replaceFVars
    rw [hp, h p hp]; rfl
  | app _ _ i1 i2 | lam _ _ i1 i2 | pi _ _ i1 i2 =>
    intro hr
    simp only [Expr.fvarRange, Nat.max_le] at hr
    simp only [Expr.replaceFVars, i1 hr.1, i2 hr.2]
  | letE _ _ _ i1 i2 i3 =>
    intro hr
    simp only [Expr.fvarRange, Nat.max_le] at hr
    simp only [Expr.replaceFVars, i1 hr.1.1, i2 hr.1.2, i3 hr.2]
  | proj s i _ ih =>
    intro hr
    simp only [Expr.fvarRange] at hr
    simp only [Expr.replaceFVars, ih hr]

theorem Er.fn {e e' : Expr} (h : Er g e e') : Er g e.getAppFn e'.getAppFn := by
  induction h with
  | app _ _ i1 _ => exact i1
  | _ => constructor <;> assumption

theorem Ers.app {as as' bs bs' : List Expr} (h : Ers g as as') (h2 : Ers g bs bs') : Ers g (as ++ bs) (as' ++ bs') := by
  induction h with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem Er.args {e e' : Expr} (h : Er g e e') : Ers g e.getAppArgs e'.getAppArgs := by
  induction h with
  | app _ h2 i1 _ => exact i1.app (.cons h2 .nil)
  | _ => exact .nil

theorem Ers.len {as as' : List Expr} (h : Ers g as as') : as.length = as'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem Ers.take {as as' : List Expr} (h : Ers g as as') : ∀ n, Ers g (as.take n) (as'.take n) := by
  induction h with
  | nil => intro n; cases n <;> exact .nil
  | cons h _ ih =>
    intro n
    cases n with
    | zero => exact .nil
    | succ n => exact .cons h (ih n)

theorem Ers.last {as as' : List Expr} (h : Ers g as as') : ∀ a', as'.getLast? = some a' → ∃ a, as.getLast? = some a ∧ Er g a a' := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons h t ih =>
    intro a' ha
    cases t with
    | nil => cases ha; exact ⟨_, rfl, h⟩
    | cons h2 t2 =>
      rw [List.getLast?_cons_cons] at ha ⊢
      exact ih a' ha

theorem Ers.lastNone {as as' : List Expr} (h : Ers g as as') (e : as'.getLast? = none) : as.getLast? = none := by
  rw [List.getLast?_eq_none_iff] at e ⊢
  exact List.length_eq_zero_iff.1 (h.len.trans (congrArg List.length e))

theorem Ers.canon {N : Nat} (hg : ∀ i, i < N → ∃ p, g i = some p) {as as' : List Expr} (h : Ers g as as') : (∀ a ∈ as', a.fvarRange ≤ N) → as.map (Expr.replaceFVars g) = as' := by
  induction h with
  | nil => exact fun _ => rfl
  | cons h _ ih => exact fun hr => by rw [List.map_cons, h.canon hg (hr _ (List.mem_cons_self ..)), ih fun a ha => hr a (List.mem_cons_of_mem _ ha)]

theorem Er.pis {e e' : Expr} (h : Er g e e') : Ers g e.piBinders.1 e'.piBinders.1 ∧ Er g e.piBinders.2 e'.piBinders.2 := by
  induction h with
  | pi h1 _ _ i2 => exact ⟨.cons h1 i2.1, i2.2⟩
  | _ => exact ⟨.nil, by constructor <;> assumption⟩

theorem Er.res {e e' : Expr} (h : Er g e e') : Er g e.piResult e'.piResult := by
  induction h with
  | pi _ _ _ i2 => exact i2
  | _ => constructor <;> assumption

/-- Opened at the same fresh variables. -/
theorem Er.open : ∀ (n : Nat) {e e' : Expr} (_ : Er g e e') (d : Nat) (_ : ∀ i, d ≤ i → g i = none) {fvs' : List Expr} {r' : Expr}, openPisAtFvars n e' d = some (fvs', r') →
    ∃ fvs r, openPisAtFvars n e d = some (fvs, r) ∧ fvs.length = fvs'.length ∧ Er g r r' ∧ ∀ q, Er g (fvs.getD q default).fvarTypeD (fvs'.getD q default).fvarTypeD
  | 0, e, e', h, d, _, fvs', r', ho => by
    cases ho
    exact ⟨[], e, rfl, rfl, h, fun q => .same _ rfl⟩
  | n + 1, _, _, .pi (a := a) (a' := a') h1 h2, d, hd, fvs', r', ho => by
    unfold openPisAtFvars at ho
    have hv : Er g (.fvar d a) (.fvar d a') := .fvar d a a' fun p hp => by rw [hd d (Nat.le_refl _)] at hp; exact nomatch hp
    dsimp only at ho
    split at ho
    · rename_i fs e2 h3
      cases ho
      obtain ⟨gs, r, k1, k2, k3, k4⟩ := Er.open n (h2.inst1 hv 0) (d + 1) (fun i hi => hd i (by omega)) h3
      refine ⟨_, r, by unfold openPisAtFvars; dsimp only; rw [k1], congrArg (· + 1) k2, k3, fun q => ?_⟩
      cases q with
      | zero => exact h1
      | succ q => exact k4 q
    · exact nomatch ho
  | n + 1, _, _, .bvar _, _, _, _, _, ho | n + 1, _, _, .fvar .., _, _, _, _, ho | n + 1, _, _, .sort _, _, _, _, _, ho | n + 1, _, _, .const .., _, _, _, _, ho | n + 1, _, _, .lit _, _, _, _, _, ho
  | n + 1, _, _, .app .., _, _, _, _, ho | n + 1, _, _, .lam .., _, _, _, _, ho | n + 1, _, _, .letE .., _, _, _, _, ho | n + 1, _, _, .proj .., _, _, _, _, ho => nomatch ho

/-- A slot read twice. -/
inductive SlR (g : Nat → Option Expr) : ClassSlot → ClassSlot → Prop
  | motive (I us) {ds ds'} (h : Ers g ds ds') : SlR g (.motive ⟨I, us, ds⟩) (.motive ⟨I, us, ds'⟩)
  | minor (c C ihs) : SlR g (.minor c C ihs) (.minor c C ihs)

inductive SlRs (g : Nat → Option Expr) : List ClassSlot → List ClassSlot → Prop
  | nil : SlRs g [] []
  | cons {a a' as as'} (h : SlR g a a') (t : SlRs g as as') : SlRs g (a :: as) (a' :: as')

theorem classReadMinor_er {np : Nat} {mp : List Nat} {d : Nat} (hd : ∀ i, d ≤ i → g i = none) {e e' : Expr} (h : Er g e e') {sl : ClassSlot} (hs : classReadMinor np mp d e' = some sl) :
    classReadMinor np mp d e = some sl ∧ ∃ c C ihs, sl = .minor c C ihs := by
  unfold classReadMinor at hs ⊢
  simp only [bind, Option.bind_eq_some_iff] at hs
  obtain ⟨⟨fvs', r'⟩, h1, hs⟩ := hs
  obtain ⟨fvs, r, k1, k2, k3, k4⟩ := h.open _ d hd h1
  rw [h.pis.1.len]
  simp only [bind, k1, Option.bind_some]
  have f := k3.fn
  dsimp only at hs ⊢
  generalize r'.getAppFn = q' at f hs
  generalize r.getAppFn = q at f ⊢
  cases f with
  | fvar p t t' _ =>
    dsimp only at hs ⊢
    simp only [Option.bind_eq_some_iff] at hs
    obtain ⟨c, c1, a', a1, hs⟩ := hs
    obtain ⟨a, a2, a3⟩ := k3.args.last a' a1
    simp only [c1, a2, Option.bind_some]
    have f := a3.fn
    generalize a'.getAppFn = q' at f hs
    generalize a.getAppFn = q at f ⊢
    cases f with
    | const C us =>
      dsimp only at hs ⊢
      rw [k2]
      cases hs
      refine ⟨?_, _, _, _, rfl⟩
      refine congrArg (fun f => some (ClassSlot.minor c C (List.filterMap f (List.range fvs'.length)))) (funext fun q => ?_)
      have w := (k4 q).res
      generalize (fvs'.getD q default).fvarTypeD.piResult = w' at w
      generalize (fvs.getD q default).fvarTypeD.piResult = w0 at w
      have wf := w.fn
      have wa := w.args
      generalize w'.getAppFn = q' at wf
      generalize w0.getAppFn = q at wf
      cases wf with
      | fvar p' t1 t2 _ =>
        dsimp only
        cases classOfMotiveVar np mp p' with
        | none => rfl
        | some t =>
          dsimp only
          cases hl : w'.getAppArgs.getLast? with
          | none => rw [wa.lastNone hl]
          | some b' =>
            obtain ⟨b, b1, b2⟩ := wa.last b' hl
            rw [b1]
            dsimp only
            have bf := b2.fn
            generalize b'.getAppFn = q' at bf
            generalize b.getAppFn = q at bf
            cases bf <;> rfl
      | _ => rfl
    | _ => exact nomatch hs
  | _ => exact nomatch hs

/-- One slot. -/
def slotRead (nPc : Name → Nat) (np : Nat) (mp : List Nat) (d : Nat) (dom : Expr) : Option ClassSlot :=
  match dom.piResult with
  | .sort _ => dom.piBinders.1.getLast?.bind fun mdom => match mdom.getAppFn with
    | .const I us => some (.motive ⟨I, us, mdom.getAppArgs.take (nPc I)⟩)
    | _ => none
  | _ => classReadMinor np mp d dom

/-- The motives read so far. -/
def motNext (np : Nat) (mp : List Nat) (d : Nat) : ClassSlot → List Nat
  | .motive _ => mp ++ [d - np]
  | _ => mp

theorem classReadSlots_eq (nPc : Name → Nat) (np n : Nat) (mp : List Nat) (d : Nat) (a b : Expr) : classReadSlots nPc np (n + 1) mp d (.forallE a b) =
    (slotRead nPc np mp d a).bind fun slot => (classReadSlots nPc np n (motNext np mp d slot) (d + 1) (b.instantiate1 (.fvar d a))).bind fun rest => some (slot :: rest) := by
  conv => lhs; unfold classReadSlots
  unfold slotRead
  cases a.piResult with
  | sort u =>
    simp only [bind]
    cases a.piBinders.1.getLast? with
    | none => rfl
    | some m =>
      simp only [Option.bind_some]
      cases m.getAppFn <;> rfl
  | _ => rfl

theorem classReadSlots_er {nPc : Name → Nat} {np : Nat} : ∀ (n : Nat) (mp : List Nat) (d : Nat) (_ : ∀ i, d ≤ i → g i = none) {e e' : Expr} (_ : Er g e e') {sl' : List ClassSlot}, classReadSlots nPc np n mp d e' = some sl' →
    ∃ sl, classReadSlots nPc np n mp d e = some sl ∧ SlRs g sl sl'
  | 0, _, _, _, _, _, _, _, hs => by cases hs; exact ⟨[], rfl, .nil⟩
  | n + 1, mp, d, hd, _, _, .pi (a := a) (a' := a') h1 h2, sl', hs => by
    rw [classReadSlots_eq] at hs ⊢
    simp only [Option.bind_eq_some_iff] at hs
    obtain ⟨s', e1, rest', e2, e3⟩ := hs
    cases e3
    have hv : Er g (.fvar d a) (.fvar d a') := .fvar d a a' fun p hp => by rw [hd d (Nat.le_refl _)] at hp; exact nomatch hp
    have key : ∃ s, slotRead nPc np mp d a = some s ∧ SlR g s s' := by
      have w := h1.res
      have mk := fun h => classReadMinor_er (g := g) (np := np) (mp := mp) hd h1 (sl := s') h
      unfold slotRead at e1 ⊢
      generalize a'.piResult = q' at w e1
      generalize a.piResult = q at w ⊢
      cases w with
      | sort u =>
        dsimp only at e1 ⊢
        simp only [Option.bind_eq_some_iff] at e1 ⊢
        obtain ⟨m', m1, e1⟩ := e1
        obtain ⟨m, m2, m3⟩ := h1.pis.1.last m' m1
        have f := m3.fn
        have as := m3.args
        generalize m'.getAppFn = q' at f e1
        generalize hq : m.getAppFn = q at f
        cases f with
        | const I us =>
          cases e1
          exact ⟨_, ⟨m, m2, by rw [hq]⟩, .motive I us (as.take _)⟩
        | _ => exact nomatch e1
      | _ =>
        obtain ⟨k1, c, C, ihs, rfl⟩ := mk e1
        exact ⟨_, k1, .minor c C ihs⟩
    obtain ⟨s, s1, s2⟩ := key
    have hm : motNext np mp d s = motNext np mp d s' := by cases s2 <;> rfl
    obtain ⟨rest, r1, r2⟩ := classReadSlots_er n _ (d + 1) (fun i hi => hd i (by omega)) (h2.inst1 hv 0) e2
    refine ⟨s :: rest, ?_, .cons s2 r2⟩
    rw [s1, Option.bind_some, hm, r1]; rfl
  | n + 1, _, _, _, _, _, .bvar _, _, hs | n + 1, _, _, _, _, _, .fvar .., _, hs | n + 1, _, _, _, _, _, .sort _, _, hs | n + 1, _, _, _, _, _, .const .., _, hs | n + 1, _, _, _, _, _, .lit _, _, hs
  | n + 1, _, _, _, _, _, .app .., _, hs | n + 1, _, _, _, _, _, .lam .., _, hs | n + 1, _, _, _, _, _, .letE .., _, hs | n + 1, _, _, _, _, _, .proj .., _, hs => nomatch hs

/-- Opened at given variables, or at fresh ones of the same numbers. -/
theorem Er.instPis : ∀ (ps : List Expr) (d : Nat) (_ : ∀ i p, ps[i]? = some p → ∃ t, p = .fvar (d + i) t ∧ ∀ q, g (d + i) = some q → q = p) {e e' r' : Expr} (_ : Er g e e'), instPisWith ps e' = some r' →
    ∃ fvs r, openPisAtFvars ps.length e d = some (fvs, r) ∧ Er g r r'
  | [], _, _, _, _, _, h, ho => by cases ho; exact ⟨[], _, rfl, h⟩
  | p :: ps, d, hp, _, _, r', .pi (a := a) h1 h2, ho => by
    obtain ⟨t, rfl, ht⟩ := hp 0 p rfl
    obtain ⟨fvs, r, k1, k2⟩ := Er.instPis ps (d + 1) (fun i q hq => by
      obtain ⟨u, u1, u2⟩ := hp (i + 1) q hq
      rw [show d + (i + 1) = d + 1 + i by omega] at u1 u2
      exact ⟨u, u1, u2⟩) (h2.inst1 (.fvar (d + 0) a t ht) 0) ho
    exact ⟨_, r, by show openPisAtFvars (ps.length + 1) _ _ = _; unfold openPisAtFvars; dsimp only; rw [show Expr.fvar d a = .fvar (d + 0) a from rfl, k1], k2⟩
  | _ :: _, _, _, _, _, _, .bvar _, ho | _ :: _, _, _, _, _, _, .fvar .., ho | _ :: _, _, _, _, _, _, .sort _, ho | _ :: _, _, _, _, _, _, .const .., ho | _ :: _, _, _, _, _, _, .lit _, ho
  | _ :: _, _, _, _, _, _, .app .., ho | _ :: _, _, _, _, _, _, .lam .., ho | _ :: _, _, _, _, _, _, .letE .., ho | _ :: _, _, _, _, _, _, .proj .., ho => nomatch ho

/-- The slots of the motives. -/
def motPos (sl : List ClassSlot) : List Nat := (List.range sl.length).filter fun s => match sl[s]? with | some (.motive _) => true | _ => false

theorem SlRs.len {a b : List ClassSlot} (h : SlRs g a b) : a.length = b.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem SlRs.kind {a b : List ClassSlot} (h : SlRs g a b) : ∀ s : Nat, (match a[s]? with | some (ClassSlot.motive _) => true | _ => false) = (match b[s]? with | some (ClassSlot.motive _) => true | _ => false) := by
  induction h with
  | nil => exact fun _ => rfl
  | cons h _ ih =>
    intro s
    cases s with
    | zero => cases h <;> rfl
    | succ s => exact ih s

theorem SlRs.motPos {a b : List ClassSlot} (h : SlRs g a b) : motPos a = motPos b := by
  unfold Front.motPos
  rw [h.len]
  exact congrArg (fun p => List.filter p _) (funext h.kind)

/-- The keys, moved, are the ones over the parameters. -/
theorem SlRs.keys {params : List Expr} {np : Nat} (hl : params.length = np) {a b : List ClassSlot} (h : SlRs (fun i => params[i]?) a b) :
    (∀ k ∈ ClassRead.classes ⟨b, []⟩, ∀ x ∈ k.ds, x.looseBVarsBounded 0 = true ∧ x.fvarRange ≤ np) → (ClassRead.classes ⟨a, []⟩).mapM (classKeyOf (m := CheckM) np params) = .ok (ClassRead.classes ⟨b, []⟩) := by
  induction h with
  | nil => exact fun _ => rfl
  | @cons s s' as as' h t ih =>
    cases h with
    | minor c C ihs => exact ih
    | @motive I us ds ds' hd =>
      intro hk
      have e1 : ClassRead.classes ⟨.motive ⟨I, us, ds⟩ :: as, []⟩ = ⟨I, us, ds⟩ :: ClassRead.classes ⟨as, []⟩ := rfl
      have e2 : ClassRead.classes ⟨.motive ⟨I, us, ds'⟩ :: as', []⟩ = ⟨I, us, ds'⟩ :: ClassRead.classes ⟨as', []⟩ := rfl
      rw [e2] at hk
      rw [e1, e2, List.mapM_cons, ih fun k hk' => hk k (List.mem_cons_of_mem _ hk')]
      have hk0 := hk ⟨I, us, ds'⟩ (List.mem_cons_self ..)
      have hc : ds.map (targetCanonParams params) = ds' := hd.canon (N := np) (fun i hi => ⟨params[i]'(by omega), List.getElem?_eq_getElem _⟩) fun a ha => (hk0 a ha).2
      have hok : classKeyOf (m := CheckM) np params ⟨I, us, ds⟩ = .ok ⟨I, us, ds'⟩ := by
        unfold classKeyOf classKeyCanon
        simp only [hc]
        rw [ite_eq_left (List.all_eq_true.2 fun x hx => by
          have := hk0 x hx
          rw [Expr.bvarB_eq, Expr.fvarB_eq, Bool.and_eq_true]
          exact ⟨beq_iff_eq.2 (Nat.le_zero.1 (Expr.looseBVarsBounded_iff.1 this.1)), decide_eq_true this.2⟩)]
        rfl
      rw [hok]; rfl

/-- **The classes read over the block's parameters.** -/
theorem classRead_of {nP : Nat} {nPc : Name → Nat} {params : List Expr} (hl : params.length = nP) (hv : ∀ (i : Nat) (p : Expr), params[i]? = some p → ∃ t, p = .fvar i t) {rc0 : RecShape} {rcs : List RecShape} (hf : rc0.cvR.type.hasFvar = false) {body : Expr} (hb : instPisWith params rc0.cvR.type = some body)
    {sl' : List ClassSlot} (hs : classReadSlots nPc nP (rc0.rP - nP) [] nP body = some sl') {cls : List Nat}
    (hr : (rc0 :: rcs).mapM (fun rc => do
      let (_, concl) ← openPisAtFvars (rc.mI + 1) rc.cvR.type 0
      let .fvar p _ := concl.getAppFn | none
      classOfMotiveVar nP (motPos sl') p) = some cls) :
    ∃ sl, classRead nP nPc (rc0 :: rcs) = some ⟨sl, cls⟩ ∧ SlRs (fun i => params[i]?) sl sl' := by
  obtain ⟨fvs, r, k1, k2⟩ := Er.instPis (g := fun i => params[i]?) params 0 (fun i p hp => by
    obtain ⟨t, rfl⟩ := hv i p hp
    refine ⟨t, by rw [Nat.zero_add], fun q hq => ?_⟩
    simp only [Nat.zero_add] at hq
    rw [hp] at hq; exact (Option.some.inj hq).symm) (.same _ hf) hb
  obtain ⟨sl, s1, s2⟩ := classReadSlots_er _ [] nP (fun i hi => List.getElem?_eq_none (by omega)) k2 hs
  refine ⟨sl, ?_, s2⟩
  rw [hl] at k1
  rw [← s2.motPos] at hr
  unfold classRead
  simp only [bind, List.head?_cons, Option.bind_some, k1, s1]
  exact congrArg (fun o => Option.bind o fun c => some (ClassRead.mk sl c)) hr
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.classRead_of
#print axioms ConPanqueque.Lift.Front.SlRs.keys
