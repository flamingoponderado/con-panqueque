import ConPanqueque.NM.S.Core

/-!
# NM/S/Ctx: a judgement below a λ-telescope (`nm_ctx`), stateful

`ctxWalkS`: two λ-telescopes with the same domains are walked together; each domain is typed, its
type reduced to a sort, and the bodies go on under one fresh variable, whose level is the index of
the binder.  `engineCtxS`: then the first body is typed (mode 0), both are typed and compared
(mode 1), or the second is a type and the first has it (mode 2).

**`engineCtxS_sound`**: the rows of the opened telescopes (`openLams`), at the depth of each.
-/

namespace NM
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open ConLeche.Model.Rules ConLeche.Rules

universe w
variable {V : Type w} [SetTheory V]

/-- **The first `n` binders of a λ-telescope opened at the free variables from `i` on**: the
domains, and the body. -/
def openLams : Nat → Nat → Expr → Option (List Expr × Expr)
  | 0, _, e => some ([], e)
  | n + 1, i, .lam ty b =>
    (openLams n (i + 1) (b.instantiate1 (.fvar i ty))).map fun p => (ty :: p.1, p.2)
  | _ + 1, _, _ => none

/-- The walk of two telescopes. -/
def ctxWalkS (infS : Expr → Frame → M St (TVal × Pend)) (whS : Val → M St Val) :
    Nat → Nat → Expr → Expr → Frame → Frame → M St (List Level × (Expr × Frame) × (Expr × Frame))
  | 0, _, a, b, fa, fb => pure ([], (a, fa), (b, fb))
  | n + 1, i, .lam ty a, .lam ty' b, fa, fb =>
    if ty' = ty then
      match eval ty fa with
      | none => M.fail
      | some dom =>
        (dropN infS ty fa >>= ensureSortS whS) >>= fun u =>
          ctxWalkS infS whS n (i + 1) a b (trimFor a ⟨fa.inst, fresh i dom :: fa.slots⟩)
            (trimFor b ⟨fb.inst, fresh i dom :: fb.slots⟩) >>= fun r => pure (u :: r.1, r.2)
    else M.fail
  | _ + 1, _, _, _, _, _ => M.fail

/-- What is asked at the end of the walk. -/
def ctxEndS (infS : Expr → Frame → M St (TVal × Pend)) (whS : Val → M St Val)
    (cvS : Val → Val → M St Bool) (chkS : Val → TVal → Val → M St Bool) (mode : Nat)
    (a : Expr) (fa : Frame) (b : Expr) (fb : Frame) : M St Bool :=
  dropN infS a fa >>= fun Ta =>
    if mode = 0 then pure true
    else
      dropN infS b fb >>= fun Tb =>
        if mode = 1 then
          match eval a fa, eval b fb with
          | some va, some vb => cvS va vb
          | _, _ => M.fail
        else
          ensureSortS whS Tb >>= fun _ =>
            match eval a fa, eval b fb with
            | some va, some vb => chkS va Ta vb
            | _, _ => M.fail

/-- **`nm_ctx`**, over a node walk, a reduction, a conversion and a check. -/
def ctxS (infS : Expr → Frame → M St (TVal × Pend)) (whS : Val → M St Val)
    (cvS : Val → Val → M St Bool) (chkS : Val → TVal → Val → M St Bool) (n : Nat) (a b : Expr)
    (mode : Nat) : M St (List Level × Bool) :=
  ctxWalkS infS whS n 0 a b (Frame.root Inst.id) (Frame.root Inst.id) >>= fun r =>
    ctxEndS infS whS cvS chkS mode r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2 >>= fun q => pure (r.1, q)

/-- `nm_ctx` over the stateful machine. -/
def engineCtxS (P : Policy) (env : Env) (k m : Nat) (n : Nat) (a b : Expr) (mode : Nat) :
    M St (List Level × Bool) :=
  ctxS (inferNS P (machineOracleS P env k) env m) (whnfS P (machineOracleS P env k) env m)
    (machineOracleS P env k).conv (checkS P (machineOracleS P env k) env (m + 1)) n a b mode

/-! ## Rows -/

/-- **A type at a depth**: inferred, its type a sort. -/
def SortAt (M : Name → List Nat → V) (d : Nat) (e : Expr) (u : Level) : Prop :=
  ∃ s : Expr, InferAt M d e s ∧ RedAt M d s (.sort u)

/-- **What the end of the walk says** of the two bodies. -/
def CtxEnd (M : Name → List Nat → V) (d : Nat) (mode : Nat) (a b : Expr) : Prop :=
  GradedAt M d a ∧
    (mode ≠ 0 → GradedAt M d b ∧
      (mode = 1 → ConvAt M d a b) ∧
      (mode ≠ 1 → (∃ u, SortAt M d b u) ∧ ChkAt M d a b))

/-- **The rows of a judgement below two telescopes.** -/
def CtxRows (M : Name → List Nat → V) (n : Nat) (A B : Expr) (mode : Nat) (us : List Level) : Prop :=
  ∃ (ds : List Expr) (a b : Expr), openLams n 0 A = some (ds, a) ∧ openLams n 0 B = some (ds, b) ∧
    ds.length = n ∧ us.length = n ∧
    (∀ j, j < n → SortAt M j (ds.getD j default) (us.getD j .zero)) ∧ CtxEnd M n mode a b

/-! ## The walk -/

theorem trimFor_id {e : Expr} {fr : Frame} (h : fr.inst = Inst.id) : (trimFor e fr).inst = Inst.id := by
  show (if e.hasLevelParam then fr.inst else Inst.id) = Inst.id
  split
  · exact h
  · rfl

/-- One node of the walk under its frame: good at the depth, and read back over the terms `vs`. -/
structure WalkOk (env : Env) (i : Nat) (vs : List Expr) (a : Expr) (fa : Frame) : Prop where
  ok : EvOk env i a fa
  inst : fa.inst = Inst.id
  rb : fa.rb a = clos a Inst.id vs

theorem WalkOk.step {env : Env} {i : Nat} {vs : List Expr} {ty a : Expr} {fa : Frame}
    (h : WalkOk env i vs (.lam ty a) fa) {x : Val} (hx : x.GoodAt env (i + 1)) :
    EvOk env i ty fa ∧ fa.rb ty = clos ty Inst.id vs ∧
      WalkOk env (i + 1) (x.rb :: vs) a (trimFor a ⟨fa.inst, x :: fa.slots⟩) := by
  have hc : Clo env i ty a fa.slots := by
    have g := h.ok
    have hr := g.res
    simp only [Verify.Res, Expr.constsResolve, Bool.and_eq_true] at hr
    have hF := g.nf
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hF
    exact ⟨g.wf.slots, g.wf.covers.mono fun i hi => by simp [Expr.hasLooseBVar, hi],
      fun x hx => Covers.cons (fun i hi => by simp [Expr.hasLooseBVar, hi]) g.wf.covers hx,
      hr.1, hr.2, hF.1, hF.2, g.ress, g.belows⟩
  have hrb := h.rb
  rw [show fa.rb (.lam ty a) = clos (.lam ty a) fa.inst (rbs fa.slots) from rfl, h.inst, clos_lam,
    clos_lam] at hrb
  obtain ⟨e1, e2⟩ := Expr.lam.inj hrb
  have hb : EvOk env (i + 1) a ⟨fa.inst, x :: fa.slots⟩ := (hc.mono (Nat.le_succ _)).evOk hx
  refine ⟨hc.evOkDom, ?_, hb.trim, trimFor_id h.inst, ?_⟩
  · rw [show fa.rb ty = clos ty fa.inst (rbs fa.slots) from rfl, h.inst]; exact e1
  · rw [trimFor_rb hb.wf, show Frame.rb ⟨fa.inst, x :: fa.slots⟩ a = clos a fa.inst (rbs (x :: fa.slots)) from rfl,
      h.inst, rbs, clos_cons, clos_cons, e2]

section
variable {env : Env} (m : EnvModel V env) {I : St → Prop}
  {infS : Expr → Frame → M St (TVal × Pend)} {whS : Val → M St Val}
  (hinf : ∀ d, InfNFnS m d I infS) (hwh : ∀ d, RedFnS m d I whS)
include hinf hwh

theorem ctxWalkS_sound : ∀ (n i : Nat) (a b : Expr) (fa fb : Frame) (vs : List Expr),
    WalkOk env i vs a fa → WalkOk env i vs b fb →
    Triple I (ctxWalkS infS whS n i a b fa fb) fun r => ∃ (ds : List Expr) (vs' : List Expr),
      openLams n i (clos a Inst.id vs) = some (ds, clos r.2.1.1 Inst.id vs') ∧
      openLams n i (clos b Inst.id vs) = some (ds, clos r.2.2.1 Inst.id vs') ∧
      ds.length = n ∧ r.1.length = n ∧
      (∀ j, j < n → SortAt m.M (i + j) (ds.getD j default) (r.1.getD j .zero)) ∧
      WalkOk env (i + n) vs' r.2.1.1 r.2.1.2 ∧ WalkOk env (i + n) vs' r.2.2.1 r.2.2.2
  | 0, i, a, b, fa, fb, vs, ha, hb => by
    unfold ctxWalkS
    exact Triple.pure ⟨[], vs, rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), ha, hb⟩
  | n + 1, i, a, b, fa, fb, vs, ha, hb => by
    unfold ctxWalkS
    split
    · exact absurd ‹_› (Nat.succ_ne_zero _)
    · rename_i i fa' fb' _ _ _ _ _ _ n' ty a' ty' b' e0
      obtain rfl := Nat.succ.inj e0
      split
      · rename_i ety
        obtain rfl := ety.symm
        split
        · exact Triple.fail
        rename_i dom hdom
        obtain ⟨hd0, hdr, -⟩ := ha.step (x := fresh i (.sort .zero)) (fresh_good (l := i) (dom := .sort .zero)
          ⟨⟨trivial, rfl, trivial⟩, trivial⟩)
        obtain ⟨hdrb, hdG⟩ := eval_good hd0.wf hd0.res hd0.nf hd0.ress hd0.belows hdom
        have hxG := fresh_good hdG
        have hxr : (fresh i dom).rb = .fvar i (clos ty Inst.id vs) := by rw [fresh_rb, hdrb, hdr]
        obtain ⟨-, -, ha'⟩ := ha.step hxG
        obtain ⟨-, -, hb'⟩ := hb.step hxG
        refine Triple.bind (Triple.bind ((hinf i).drop hd0) fun T ⟨h1, h2⟩ =>
          ensureSortS_sound (hwh i) h1 h2) fun u hu => ?_
        rw [hdr] at hu
        refine Triple.bind (ctxWalkS_sound n (i + 1) a' b' _ _ _ ha' hb') fun r hr => ?_
        obtain ⟨ds, vs', o1, o2, l1, l2, hs, w1, w2⟩ := hr
        rw [clos_cons, hxr] at o1 o2
        refine Triple.pure ⟨clos ty Inst.id vs :: ds, vs', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [clos_lam, openLams, o1]; rfl
        · rw [clos_lam, openLams, o2]; rfl
        · rw [List.length_cons, l1]
        · rw [List.length_cons, l2]
        · intro j hj
          cases j with
          | zero => exact hu
          | succ j =>
            rw [show i + (j + 1) = i + 1 + j by omega]
            exact hs j (by omega)
        · rw [show i + (n + 1) = i + 1 + n by omega]; exact w1
        · rw [show i + (n + 1) = i + 1 + n by omega]; exact w2
      · exact Triple.fail
    · exact Triple.fail

theorem ctxEndS_sound {d : Nat} {cvS : Val → Val → M St Bool}
    {chkS : Val → TVal → Val → M St Bool} (hcv : ConvFnS m d I cvS) (hchk : ChkFnS m d I chkS)
    {mode : Nat} {a b : Expr} {fa fb : Frame} {vs : List Expr}
    (ha : WalkOk env d vs a fa) (hb : WalkOk env d vs b fb) :
    Triple I (ctxEndS infS whS cvS chkS mode a fa b fb) fun r => (r = true ∨ mode = 0) →
      CtxEnd m.M d mode (clos a Inst.id vs) (clos b Inst.id vs) := by
  unfold ctxEndS
  refine Triple.bind ((hinf d).drop ha.ok) fun Ta ⟨hTa, hTaG⟩ => ?_
  rw [ha.rb] at hTa
  split
  · rename_i h0
    exact Triple.pure fun _ => ⟨hTa.graded, fun h => absurd h0 h⟩
  rename_i h0
  refine Triple.bind ((hinf d).drop hb.ok) fun Tb ⟨hTb, hTbG⟩ => ?_
  rw [hb.rb] at hTb
  split
  · rename_i h1
    split
    · rename_i va vb hva hvb
      obtain ⟨ea, ga⟩ := eval_good ha.ok.wf ha.ok.res ha.ok.nf ha.ok.ress ha.ok.belows hva
      obtain ⟨eb, gb⟩ := eval_good hb.ok.wf hb.ok.res hb.ok.nf hb.ok.ress hb.ok.belows hvb
      refine Triple.mono (hcv va vb ga gb) fun r hr h => ?_
      have := hr (h.resolve_right h0)
      rw [ea, eb, ha.rb, hb.rb] at this
      exact ⟨hTa.graded, fun _ => ⟨hTb.graded, fun _ => this, fun h => absurd h1 h⟩⟩
    · exact Triple.fail
  · rename_i h1
    refine Triple.bind (ensureSortS_sound (hwh d) hTb hTbG) fun u hu => ?_
    split
    · rename_i va vb hva hvb
      obtain ⟨ea, ga⟩ := eval_good ha.ok.wf ha.ok.res ha.ok.nf ha.ok.ress ha.ok.belows hva
      obtain ⟨eb, gb⟩ := eval_good hb.ok.wf hb.ok.res hb.ok.nf hb.ok.ress hb.ok.belows hvb
      refine Triple.mono (hchk va Ta vb ga gb (by rw [ea, ha.rb]; exact hTa) hTaG) fun r hr h => ?_
      have := hr (h.resolve_right h0)
      rw [ea, eb, ha.rb, hb.rb] at this
      exact ⟨hTa.graded, fun _ => ⟨hTb.graded, fun h => absurd h h1, fun _ => ⟨⟨u, hu⟩, this⟩⟩⟩
    · exact Triple.fail
end

/-- **A judgement below two telescopes is sound.** -/
theorem engineCtxS_sound {P : Policy} {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M)
    {k f n mode : Nat} {A B : Expr} (gA : tyB env A = true) (gB : tyB env B = true) :
    Triple (St.Inv env m.M) (engineCtxS P env k f n A B mode) fun r => (r.2 = true ∨ mode = 0) →
      CtxRows m.M n A B mode r.1 := by
  have hin : ∀ φ, RulesInputs m φ := fun φ => rulesInputsS_of m hoff φ
  have hO := fun d => machineOracleS_sound (P := P) m hin k d
  have hN := (inferNPCheckS_sound (P := P) m hin hO f).2.1
  have hW := fun d => (machineS_sound (P := P) m hin hO f d).2.2
  have root : ∀ {e : Expr}, tyB env e = true → WalkOk env 0 [] e (Frame.root Inst.id) := fun g => by
    obtain ⟨gc, gf, gr⟩ := tyB_sound g
    exact ⟨⟨⟨trivial, Covers.of_closed gc _⟩, gr, gf, trivial, trivial⟩, rfl, rfl⟩
  have hid : ∀ e : Expr, clos e Inst.id [] = e := fun e => by
    rw [clos, Expr.instantiateList_nil]; exact Expr.instantiateLevelParams_nil e
  unfold engineCtxS ctxS
  refine Triple.bind (ctxWalkS_sound m hN hW n 0 A B _ _ [] (root gA) (root gB)) fun r hr => ?_
  obtain ⟨ds, vs', o1, o2, l1, l2, hs, w1, w2⟩ := hr
  rw [Nat.zero_add] at w1 w2
  rw [hid] at o1 o2
  refine Triple.bind (ctxEndS_sound m hN hW (fun a b ga gb => (hO n).conv ga gb)
    ((inferNPCheckS_sound (P := P) m hin hO (f + 1)).2.2 n) w1 w2) fun q hq => ?_
  exact Triple.pure fun h => ⟨ds, _, _, o1, o2, l1, l2, fun j hj => by simpa using hs j hj, hq h⟩

#print axioms NM.engineCtxS_sound
end NM
