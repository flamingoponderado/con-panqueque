import ConPanqueque.Lift.Trial.CvSame
import ConPanqueque.Lift.Trial.CvOne
import ConPanqueque.Lift.Trial.CvUnitR

/-!
# Trial: the model of `cv_lazy`, step by step

The arm of the model over any callees, and one lemma for each way through it.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM (rankGt)
open NM.L2 (VRec State K VOK rowD AtomOps LvlCmp LitOps lazyStep2 lazyRest2 natRule2 natClosed2 deltaPhase2 stuck2 headOk2 more2 orElse2 extMore2 extRule2 lamRule2 extGate2 sortEq2 unfHead2 etaK natLit2 isZeroC succArg mkNatM vdOf headQ pick2 try2 unfoldN2 meet2 go2 end2 first2 projLoop2)

abbrev Bi := Nat × Nat → Nat → Nat → K Bool
abbrev Tr := Nat × Nat → Nat → Nat → Option Nat → K Bool

section
variable {fs fs1 fs2 fs3 fs4 fs' : State} {u v a2 b2 a3 b3 x p : Nat} {A : Option Nat} {r : Bool}

/-! ### The quick tests -/

section
variable {cmp : LvlCmp} {Pi : Bi} {Lam Fi Re : Tr}

theorem runs_lz_eq : Runs (fun k => lazyStep2 cmp (Pi k) (Lam k) (Fi k) (Re k) u u A) fs true fs :=
  (Runs.pure true fs).eq fun k => by unfold lazyStep2; rw [ite_eq_left rfl]

/-- Behind the budget and the test for two rigid sides. -/
def lzT (cmp : LvlCmp) (Pi : Bi) (Lam Re : Tr) (u v : Nat) (A : Option Nat) (k : Nat × Nat) : K Bool :=
  K.read (fun s => ((rowD s u).kind, (rowD s v).kind, sortEq2 cmp s u v)) >>= fun q =>
    if q.1 = 1 ∧ q.2.1 = 1 then pure q.2.2
    else if q.1 = 6 ∧ q.2.1 = 6 then Pi k u v
    else if q.1 = 5 ∧ q.2.1 = 5 then Lam k u v A
    else if q.1 = 2 ∧ q.2.1 = 2 then pure false
    else Re k u v A

/-- Behind the budget. -/
def lzE (cmp : LvlCmp) (Pi : Bi) (Lam Fi Re : Tr) (u v : Nat) (A : Option Nat) (k : Nat × Nat) : K Bool :=
  pick2 >>= fun e => if e ≠ 0 then Fi k u v A else lzT cmp Pi Lam Re u v A k

theorem runs_lz_go (hne : u ≠ v) (h : Runs (lzE cmp Pi Lam Fi Re u v A) fs r fs') : Runs (fun k => lazyStep2 cmp (Pi k) (Lam k) (Fi k) (Re k) u v A) fs r fs' := by
  unfold lazyStep2; simp only [ite_eq_right hne]
  exact runs_picked (f := fun k stop => if stop ≠ 0 then pure false else lzE cmp Pi Lam Fi Re u v A k) 0 (runs_el (by decide) h)

/-- A round that the budget allows. -/
theorem runs_lz_in (hne : u ≠ v) (h : Runs (lzT cmp Pi Lam Re u v A) fs r fs') : Runs (fun k => lazyStep2 cmp (Pi k) (Lam k) (Fi k) (Re k) u v A) fs r fs' :=
  runs_lz_go hne (runs_picked (f := fun k e => if e ≠ 0 then Fi k u v A else lzT cmp Pi Lam Re u v A k) 0 (runs_el (by decide) h))

/-- Two rigid sides: the last rules at once. -/
theorem runs_lz_fin (hne : u ≠ v) (h : Runs (fun k => Fi k u v A) fs r fs') : Runs (fun k => lazyStep2 cmp (Pi k) (Lam k) (Fi k) (Re k) u v A) fs r fs' :=
  runs_lz_go hne (runs_picked (f := fun k e => if e ≠ 0 then Fi k u v A else lzT cmp Pi Lam Re u v A k) 1 (runs_if (by decide) h))

/-- The budget is used up. -/
theorem runs_lz_out (hne : u ≠ v) : Runs (fun k => lazyStep2 cmp (Pi k) (Lam k) (Fi k) (Re k) u v A) fs false fs := by
  unfold lazyStep2; simp only [ite_eq_right hne]
  exact runs_picked (f := fun k stop => if stop ≠ 0 then pure false else lzE cmp Pi Lam Fi Re u v A k) 1 (runs_if (by decide) (.pure _ _))

theorem runs_lz_sort (h1 : (rowD fs u).kind = 1) (h2 : (rowD fs v).kind = 1) : Runs (lzT cmp Pi Lam Re u v A) fs (sortEq2 cmp fs u v) fs :=
  runs_rd (g := fun s => ((rowD s u).kind, (rowD s v).kind, sortEq2 cmp s u v)) (by dsimp only; exact runs_if ⟨h1, h2⟩ (.pure _ _))

theorem runs_lz_pi (h1 : (rowD fs u).kind = 6) (h2 : (rowD fs v).kind = 6) (h : Runs (fun k => Pi k u v) fs r fs') : Runs (lzT cmp Pi Lam Re u v A) fs r fs' :=
  runs_rd (g := fun s => ((rowD s u).kind, (rowD s v).kind, sortEq2 cmp s u v)) (by dsimp only; exact runs_el (by rw [h1]; exact fun e => absurd e.1 (by decide)) (runs_if ⟨h1, h2⟩ h))

theorem runs_lz_lam (h1 : (rowD fs u).kind = 5) (h2 : (rowD fs v).kind = 5) (h : Runs (fun k => Lam k u v A) fs r fs') : Runs (lzT cmp Pi Lam Re u v A) fs r fs' :=
  runs_rd (g := fun s => ((rowD s u).kind, (rowD s v).kind, sortEq2 cmp s u v)) (by
    dsimp only; exact runs_el (by rw [h1]; exact fun e => absurd e.1 (by decide)) (runs_el (by rw [h1]; exact fun e => absurd e.1 (by decide)) (runs_if ⟨h1, h2⟩ h)))

theorem runs_lz_lit (h1 : (rowD fs u).kind = 2) (h2 : (rowD fs v).kind = 2) : Runs (lzT cmp Pi Lam Re u v A) fs false fs :=
  runs_rd (g := fun s => ((rowD s u).kind, (rowD s v).kind, sortEq2 cmp s u v)) (by
    dsimp only
    exact runs_el (by rw [h1]; exact fun e => absurd e.1 (by decide)) (runs_el (by rw [h1]; exact fun e => absurd e.1 (by decide)) (runs_el (by rw [h1]; exact fun e => absurd e.1 (by decide)) (runs_if ⟨h1, h2⟩ (.pure _ _)))))

theorem runs_lz_rest (h : ∀ j, j = 1 ∨ j = 6 ∨ j = 5 ∨ j = 2 → ¬ ((rowD fs u).kind = j ∧ (rowD fs v).kind = j)) (hr : Runs (fun k => Re k u v A) fs r fs') : Runs (lzT cmp Pi Lam Re u v A) fs r fs' :=
  runs_rd (g := fun s => ((rowD s u).kind, (rowD s v).kind, sortEq2 cmp s u v)) (by
    dsimp only; exact runs_el (h 1 (by decide)) (runs_el (h 6 (by decide)) (runs_el (h 5 (by decide)) (runs_el (h 2 (by decide)) hr))))
end

/-! ### The rule of `Nat` -/

section
variable {lo : LitOps} {Cv : Tr}

theorem runs_nr_no (h : (natLit2 fs u = none ∧ natLit2 fs v = none) ∨ (natLit2 fs u = some 0 ∧ natLit2 fs v = none ∧ isZeroC fs v = false) ∨ (natLit2 fs u = none ∧ natLit2 fs v = some 0 ∧ isZeroC fs u = false) ∨
    (natLit2 fs u = none ∧ (∃ n, natLit2 fs v = some (n + 1)) ∧ succArg fs u = none)) : Runs (fun k => natRule2 lo (Cv k) u v) fs none fs := by
  unfold natRule2
  refine runs_rd (g := fun s => (natLit2 s u, natLit2 s v, isZeroC s u, isZeroC s v, succArg s u, succArg s v)) ?_
  dsimp only
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, ⟨n, h2⟩, h3⟩
  · rw [h1, h2]; exact .pure _ _
  · rw [h1, h2, h3]; exact .pure _ _
  · rw [h1, h2, h3]; exact .pure _ _
  · rw [h1, h2, h3]; exact .pure _ _

theorem runs_nr_zero (h : (natLit2 fs u = some 0 ∧ natLit2 fs v = none ∧ isZeroC fs v = true) ∨ (natLit2 fs u = none ∧ natLit2 fs v = some 0 ∧ isZeroC fs u = true)) :
    Runs (fun k => natRule2 lo (Cv k) u v) fs (some true) fs := by
  unfold natRule2
  refine runs_rd (g := fun s => (natLit2 s u, natLit2 s v, isZeroC s u, isZeroC s v, succArg s u, succArg s v)) ?_
  dsimp only
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> exact .pure _ _

theorem runs_nr_left_no {n : Nat} (h1 : natLit2 fs u = some (n + 1)) (h2 : natLit2 fs v = none) (h3 : succArg fs v = none) (hp : mkNatM lo n fs = .ok (p, fs1)) : Runs (fun k => natRule2 lo (Cv k) u v) fs none fs1 := by
  unfold natRule2
  refine runs_rd (g := fun s => (natLit2 s u, natLit2 s v, isZeroC s u, isZeroC s v, succArg s u, succArg s v)) ?_
  dsimp only
  rw [h1, h2, h3]; exact runs_lf hp (.pure _ _)

theorem runs_nr_left {n : Nat} (h1 : natLit2 fs u = some (n + 1)) (h2 : natLit2 fs v = none) (h3 : succArg fs v = some x) (hp : mkNatM lo n fs = .ok (p, fs1)) (h : Runs (fun k => Cv k p x none) fs1 r fs') :
    Runs (fun k => natRule2 lo (Cv k) u v) fs (some r) fs' := by
  unfold natRule2
  refine runs_rd (g := fun s => (natLit2 s u, natLit2 s v, isZeroC s u, isZeroC s v, succArg s u, succArg s v)) ?_
  dsimp only
  rw [h1, h2, h3]; exact runs_lf hp (h.bind (.pure _ _))

theorem runs_nr_right {n : Nat} (h1 : natLit2 fs u = none) (h2 : natLit2 fs v = some (n + 1)) (h3 : succArg fs u = some x) (hp : mkNatM lo n fs = .ok (p, fs1)) (h : Runs (fun k => Cv k x p none) fs1 r fs') :
    Runs (fun k => natRule2 lo (Cv k) u v) fs (some r) fs' := by
  unfold natRule2
  refine runs_rd (g := fun s => (natLit2 s u, natLit2 s v, isZeroC s u, isZeroC s v, succArg s u, succArg s v)) ?_
  dsimp only
  rw [h1, h2, h3]; exact runs_lf hp (h.bind (.pure _ _))
end

/-! ### Closed literals -/

section
variable {Nr : Nat × Nat → Nat → Nat → K (Option Bool)} {Nc : Nat × Nat → Nat → Nat → K (Option Nat)} {Wc : Nat × Nat → Nat → K Nat} {Lz Dl : Tr} {Lt : Nat × Nat → Nat → K (Option Nat)}

/-- Behind the rule of `Nat`. -/
def reR (Nc : Nat × Nat → Nat → Nat → K (Option Nat)) (Wc : Nat × Nat → Nat → K Nat) (Lz Dl : Tr) (u v : Nat) (A : Option Nat) (k : Nat × Nat) : K Bool :=
  Nc k u v >>= fun oa => match oa with
    | some a₂ => Wc k a₂ >>= fun a₃ => Lz k a₃ v A
    | none => Nc k v u >>= fun ob => match ob with
      | some b₂ => Wc k b₂ >>= fun b₃ => Lz k u b₃ A
      | none => Dl k u v A

theorem runs_re_some (h : Runs (fun k => Nr k u v) fs (some r) fs') : Runs (fun k => lazyRest2 (Nr k) (Nc k) (Wc k) (Lz k) (Dl k) u v A) fs r fs' := by
  unfold lazyRest2
  exact h.bind (g := fun k o => match o with
    | some r => pure r
    | none => reR Nc Wc Lz Dl u v A k) (.pure _ _)

theorem runs_re_none (h : Runs (fun k => Nr k u v) fs none fs1) (h' : Runs (reR Nc Wc Lz Dl u v A) fs1 r fs') : Runs (fun k => lazyRest2 (Nr k) (Nc k) (Wc k) (Lz k) (Dl k) u v A) fs r fs' := by
  unfold lazyRest2
  exact h.bind (g := fun k o => match o with
    | some r => pure r
    | none => reR Nc Wc Lz Dl u v A k) h'

/-- Behind the left side. -/
def reB (Nc : Nat × Nat → Nat → Nat → K (Option Nat)) (Wc : Nat × Nat → Nat → K Nat) (Lz Dl : Tr) (u v : Nat) (A : Option Nat) (k : Nat × Nat) : K Bool :=
  Nc k v u >>= fun ob => match ob with
      | some b₂ => Wc k b₂ >>= fun b₃ => Lz k u b₃ A
      | none => Dl k u v A

theorem runs_reA_some (h : Runs (fun k => Nc k u v) fs (some a2) fs1) (h1 : Runs (fun k => Wc k a2) fs1 a3 fs2) (h2 : Runs (fun k => Lz k a3 v A) fs2 r fs') : Runs (reR Nc Wc Lz Dl u v A) fs r fs' := by
  unfold reR
  exact h.bind (g := fun k oa => match oa with
    | some a₂ => Wc k a₂ >>= fun a₃ => Lz k a₃ v A
    | none => reB Nc Wc Lz Dl u v A k) (h1.bind h2)

theorem runs_reA_none (h : Runs (fun k => Nc k u v) fs none fs1) (h2 : Runs (reB Nc Wc Lz Dl u v A) fs1 r fs') : Runs (reR Nc Wc Lz Dl u v A) fs r fs' := by
  unfold reR
  exact h.bind (g := fun k oa => match oa with
    | some a₂ => Wc k a₂ >>= fun a₃ => Lz k a₃ v A
    | none => reB Nc Wc Lz Dl u v A k) h2

theorem runs_reB_some (h : Runs (fun k => Nc k v u) fs (some b2) fs1) (h1 : Runs (fun k => Wc k b2) fs1 b3 fs2) (h2 : Runs (fun k => Lz k u b3 A) fs2 r fs') : Runs (reB Nc Wc Lz Dl u v A) fs r fs' := by
  unfold reB
  exact h.bind (g := fun k oa => match oa with
    | some b₂ => Wc k b₂ >>= fun b₃ => Lz k u b₃ A
    | none => Dl k u v A) (h1.bind h2)

theorem runs_reB_none (h : Runs (fun k => Nc k v u) fs none fs1) (h2 : Runs (fun k => Dl k u v A) fs1 r fs') : Runs (reB Nc Wc Lz Dl u v A) fs r fs' := by
  unfold reB
  exact h.bind (g := fun k oa => match oa with
    | some b₂ => Wc k b₂ >>= fun b₃ => Lz k u b₃ A
    | none => Dl k u v A) h2

theorem runs_nc_open (h : vdOf fs u ≠ 0) : Runs (fun k => natClosed2 (Lt k) u v) fs none fs := by
  unfold natClosed2; exact runs_rd (g := fun s => vdOf s u) (runs_el h (.pure _ _))
theorem runs_nc_cl {o : Option Nat} (h : vdOf fs u = 0) (h' : Runs (fun k => Lt k u) fs o fs') : Runs (fun k => natClosed2 (Lt k) u v) fs o fs' := by
  unfold natClosed2; exact runs_rd (g := fun s => vdOf s u) (runs_if h h')
end

/-! ### Unfolding as told -/

section
variable {Uw Wh : Nat × Nat → Nat → K Nat} {j n m c : Nat}

theorem runs_un_zero : Runs (fun k => unfoldN2 (Uw k) 0 u) fs u fs := .pure _ _

theorem runs_un_one (h : Runs (fun k => Uw k u) fs a2 fs') : Runs (fun k => unfoldN2 (Uw k) 1 u) fs a2 fs' :=
  h.bind (g := fun k => unfoldN2 (Uw k) 0) (.pure _ _)

/-- `n` unfoldings of `u`, told from the end. -/
def UnC (Uw : Nat × Nat → Nat → K Nat) (fs : State) (u : Nat) : Nat → Nat → State → Prop
  | 0, a, fs' => a = u ∧ fs' = fs
  | n + 1, a, fs' => ∃ a1 fs1, UnC Uw fs u n a1 fs1 ∧ Runs (fun k => Uw k a1) fs1 a fs'

theorem UnC.more : ∀ {n m a : Nat} {fs1 : State}, UnC Uw fs u n a fs1 → ∀ {c : Nat}, Runs (fun k => unfoldN2 (Uw k) m a) fs1 c fs' → Runs (fun k => unfoldN2 (Uw k) (n + m) u) fs c fs'
  | 0, _, _, _, ⟨rfl, rfl⟩, _, h => by rw [Nat.zero_add]; exact h
  | n + 1, m, _, _, ⟨a1, fs1, h1, h2⟩, _, h => by
    have := h1.more (m := m + 1) (h2.bind (g := fun k => unfoldN2 (Uw k) m) h)
    rwa [show n + 1 + m = n + (m + 1) by omega]

theorem UnC.runs {a : Nat} (h : UnC Uw fs u n a fs1) : Runs (fun k => unfoldN2 (Uw k) n u) fs a fs1 := h.more (m := 0) (.pure _ _)

/-- **The two sides, unfolded as told, are compared.** -/
theorem runs_meet (n m : Nat) (h1 : Runs (fun k => unfoldN2 (Uw k) n u) fs a2 fs1) (h2 : Runs (fun k => unfoldN2 (Uw k) m v) fs1 b2 fs') : Runs (fun k => meet2 (Uw k) u v) fs (decide (a2 = b2)) fs' := by
  unfold meet2
  exact runs_picked (f := fun k j => pick2 >>= fun l => unfoldN2 (Uw k) j u >>= fun a' => unfoldN2 (Uw k) l v >>= fun b' => pure (decide (a' = b'))) n
    (runs_picked (f := fun k l => unfoldN2 (Uw k) n u >>= fun a' => unfoldN2 (Uw k) l v >>= fun b' => pure (decide (a' = b'))) m
      (h1.bind (g := fun k a' => unfoldN2 (Uw k) m v >>= fun b' => pure (decide (a' = b'))) (h2.bind (g := fun _ b' => pure (decide (a2 = b'))) (.pure _ _))))

/-- No test at all. -/
theorem runs_meet_no (hne : u ≠ v) : Runs (fun k => meet2 (Uw k) u v) fs false fs := by
  have := runs_meet (Uw := Uw) (fs := fs) 0 0 (runs_un_zero (u := u)) (runs_un_zero (u := v))
  rwa [decide_eq_false hne] at this

theorem runs_go_one (h : Runs (fun k => Uw k u) fs a2 fs') : Runs (fun k => go2 (Uw k) (Wh k) u) fs a2 fs' :=
  runs_picked (f := fun k c => if c = 0 then Uw k u else Wh k u) 0 (runs_if rfl h)
theorem runs_go_all (h : Runs (fun k => Wh k u) fs a2 fs') : Runs (fun k => go2 (Uw k) (Wh k) u) fs a2 fs' :=
  runs_picked (f := fun k c => if c = 0 then Uw k u else Wh k u) 1 (runs_el (by decide) h)
end

/-! ### The last rules -/

section
variable {R K1 : Nat × Nat → K Bool}
theorem runs_or_t (h : Runs R fs true fs') : Runs (fun k => orElse2 (R k) (K1 k)) fs true fs' := by
  unfold orElse2
  exact h.bind (g := fun k x => match x with
    | true => pure true
    | false => K1 k) (.pure _ _)
theorem runs_or_f (h : Runs R fs false fs1) (h' : Runs K1 fs1 r fs') : Runs (fun k => orElse2 (R k) (K1 k)) fs r fs' := by
  unfold orElse2
  exact h.bind (g := fun k x => match x with
    | true => pure true
    | false => K1 k) h'
end

/-! ### δ -/

section
variable {Sk Lz : Tr} {Os : Nat × Nat → Nat → Nat → K (Option Nat)} {Uw Wh : Nat × Nat → Nat → K Nat} {Ap : Bi} {ra rb : Option Nat} {ga gb : Bool} {ca cb : Nat}

theorem runs_dl_no (h1 : unfHead2 fs u = none) (h2 : unfHead2 fs v = none) (h : Runs (fun k => Sk k u v A) fs r fs') : Runs (fun k => deltaPhase2 (Sk k) (Os k) (Uw k) (Wh k) (Ap k) (Lz k) u v A) fs r fs' := by
  unfold deltaPhase2; refine runs_rd (g := fun s => (unfHead2 s u, unfHead2 s v)) ?_
  dsimp only; rw [h1, h2]; exact h

theorem runs_dl_L1 {w : Option Nat × Bool × Nat} (h1 : unfHead2 fs u = some w) (h2 : unfHead2 fs v = none) (h : Runs (fun k => Os k v u) fs (some b2) fs1) (h' : Runs (fun k => Lz k u b2 A) fs1 r fs') :
    Runs (fun k => deltaPhase2 (Sk k) (Os k) (Uw k) (Wh k) (Ap k) (Lz k) u v A) fs r fs' := by
  unfold deltaPhase2; refine runs_rd (g := fun s => (unfHead2 s u, unfHead2 s v)) ?_
  dsimp only; rw [h1, h2]
  exact h.bind (g := fun k o => match o with
        | some b₂ => Lz k u b₂ A
        | none => go2 (Uw k) (Wh k) u >>= fun a₂ => Lz k a₂ v A) h'

theorem runs_dl_L2 {w : Option Nat × Bool × Nat} (h1 : unfHead2 fs u = some w) (h2 : unfHead2 fs v = none) (h : Runs (fun k => Os k v u) fs none fs1) (h' : Runs (fun k => go2 (Uw k) (Wh k) u) fs1 a2 fs2) (h3 : Runs (fun k => Lz k a2 v A) fs2 r fs') :
    Runs (fun k => deltaPhase2 (Sk k) (Os k) (Uw k) (Wh k) (Ap k) (Lz k) u v A) fs r fs' := by
  unfold deltaPhase2; refine runs_rd (g := fun s => (unfHead2 s u, unfHead2 s v)) ?_
  dsimp only; rw [h1, h2]
  exact h.bind (g := fun k o => match o with
        | some b₂ => Lz k u b₂ A
        | none => go2 (Uw k) (Wh k) u >>= fun a₂ => Lz k a₂ v A) (h'.bind h3)

theorem runs_dl_R1 {w : Option Nat × Bool × Nat} (h1 : unfHead2 fs u = none) (h2 : unfHead2 fs v = some w) (h : Runs (fun k => Os k u v) fs (some a2) fs1) (h' : Runs (fun k => Lz k a2 v A) fs1 r fs') :
    Runs (fun k => deltaPhase2 (Sk k) (Os k) (Uw k) (Wh k) (Ap k) (Lz k) u v A) fs r fs' := by
  unfold deltaPhase2; refine runs_rd (g := fun s => (unfHead2 s u, unfHead2 s v)) ?_
  dsimp only; rw [h1, h2]
  exact h.bind (g := fun k o => match o with
        | some a₂ => Lz k a₂ v A
        | none => go2 (Uw k) (Wh k) v >>= fun b₂ => Lz k u b₂ A) h'

theorem runs_dl_R2 {w : Option Nat × Bool × Nat} (h1 : unfHead2 fs u = none) (h2 : unfHead2 fs v = some w) (h : Runs (fun k => Os k u v) fs none fs1) (h' : Runs (fun k => go2 (Uw k) (Wh k) v) fs1 b2 fs2) (h3 : Runs (fun k => Lz k u b2 A) fs2 r fs') :
    Runs (fun k => deltaPhase2 (Sk k) (Os k) (Uw k) (Wh k) (Ap k) (Lz k) u v A) fs r fs' := by
  unfold deltaPhase2; refine runs_rd (g := fun s => (unfHead2 s u, unfHead2 s v)) ?_
  dsimp only; rw [h1, h2]
  exact h.bind (g := fun k o => match o with
        | some a₂ => Lz k a₂ v A
        | none => go2 (Uw k) (Wh k) v >>= fun b₂ => Lz k u b₂ A) (h'.bind h3)

/-- The attempt at the same head. -/
def tryR (Ap : Bi) (ca cb u v : Nat) (k : Nat × Nat) : K Bool := if ca = cb then Ap k u v else pure false

/-- Both unfold, behind the test whether they meet. -/
def dlB (Uw : Nat × Nat → Nat → K Nat) (Ap : Bi) (Lz : Tr) (ra rb : Option Nat) (ca cb u v : Nat) (A : Option Nat) (k : Nat × Nat) : K Bool :=
  if rankGt ra rb then Uw k u >>= fun a₂ => Lz k a₂ v A
  else if rankGt rb ra then Uw k v >>= fun b₂ => Lz k u b₂ A
  else orElse2 (tryR Ap ca cb u v k) (Uw k u >>= fun a₂ => Uw k v >>= fun b₂ => Lz k a₂ b₂ A)

/-- They meet. -/
theorem runs_dl_meet (h1 : unfHead2 fs u = some (ra, ga, ca)) (h2 : unfHead2 fs v = some (rb, gb, cb)) (h : Runs (fun k => meet2 (Uw k) u v) fs true fs') :
    Runs (fun k => deltaPhase2 (Sk k) (Os k) (Uw k) (Wh k) (Ap k) (Lz k) u v A) fs true fs' := by
  unfold deltaPhase2; refine runs_rd (g := fun s => (unfHead2 s u, unfHead2 s v)) ?_
  dsimp only; rw [h1, h2]; exact runs_or_t (K1 := dlB Uw Ap Lz ra rb ca cb u v A) h

theorem runs_dl_miss (h1 : unfHead2 fs u = some (ra, ga, ca)) (h2 : unfHead2 fs v = some (rb, gb, cb)) (h : Runs (fun k => meet2 (Uw k) u v) fs false fs1) (h' : Runs (dlB Uw Ap Lz ra rb ca cb u v A) fs1 r fs') :
    Runs (fun k => deltaPhase2 (Sk k) (Os k) (Uw k) (Wh k) (Ap k) (Lz k) u v A) fs r fs' := by
  unfold deltaPhase2; refine runs_rd (g := fun s => (unfHead2 s u, unfHead2 s v)) ?_
  dsimp only; rw [h1, h2]; exact runs_or_f h h'

theorem runs_dl_gtA (hg : rankGt ra rb = true) (h : Runs (fun k => Uw k u) fs a2 fs1) (h' : Runs (fun k => Lz k a2 v A) fs1 r fs') : Runs (dlB Uw Ap Lz ra rb ca cb u v A) fs r fs' := by
  unfold dlB; exact runs_if hg (h.bind h')

theorem runs_dl_gtB (hg : ¬ rankGt ra rb = true) (hg' : rankGt rb ra = true) (h : Runs (fun k => Uw k v) fs b2 fs1) (h' : Runs (fun k => Lz k u b2 A) fs1 r fs') : Runs (dlB Uw Ap Lz ra rb ca cb u v A) fs r fs' := by
  unfold dlB; exact runs_el hg (runs_if hg' (h.bind h'))

theorem runs_dl_yes (hg : ¬ rankGt ra rb = true) (hg' : ¬ rankGt rb ra = true) (h : Runs (tryR Ap ca cb u v) fs true fs') : Runs (dlB Uw Ap Lz ra rb ca cb u v A) fs true fs' := by
  unfold dlB; exact runs_el hg (runs_el hg' (runs_or_t h))

theorem runs_dl_both (hg : ¬ rankGt ra rb = true) (hg' : ¬ rankGt rb ra = true) (h : Runs (tryR Ap ca cb u v) fs false fs1)
    (h3 : Runs (fun k => Uw k u >>= fun a₂ => Uw k v >>= fun b₂ => Lz k a₂ b₂ A) fs1 r fs') : Runs (dlB Uw Ap Lz ra rb ca cb u v A) fs r fs' := by
  unfold dlB; exact runs_el hg (runs_el hg' (runs_or_f h h3))
end

/-! ### The stuck phase -/

section
variable {Hd Ap : Bi} {Wf : Nat × Nat → Nat → K Nat} {Lam Mr Cv Fi : Tr}

/-- Behind `head_ok`. -/
def skR (Wf : Nat × Nat → Nat → K Nat) (Fi Cv : Tr) (u v : Nat) (A : Option Nat) (k : Nat × Nat) : K Bool :=
  Wf k u >>= fun a₂ => Wf k v >>= fun b₂ => if a₂ = u ∧ b₂ = v then Fi k u v A else Cv k a₂ b₂ A

theorem runs_sk_yes (h : Runs (fun k => Hd k u v) fs true fs') : Runs (fun k => stuck2 (Hd k) (Wf k) (Fi k) (Cv k) u v A) fs true fs' := by
  unfold stuck2; exact runs_or_t h

theorem runs_sk_no (h : Runs (fun k => Hd k u v) fs false fs1) (h' : Runs (skR Wf Fi Cv u v A) fs1 r fs') : Runs (fun k => stuck2 (Hd k) (Wf k) (Fi k) (Cv k) u v A) fs r fs' := by
  unfold stuck2; exact runs_or_f h h'

theorem runs_sk_mv (h1 : Runs (fun k => Wf k u) fs a2 fs1) (h2 : Runs (fun k => Wf k v) fs1 b2 fs2) (hn : ¬ (a2 = u ∧ b2 = v)) (h : Runs (fun k => Cv k a2 b2 A) fs2 r fs') : Runs (skR Wf Fi Cv u v A) fs r fs' := by
  unfold skR; exact h1.bind (h2.bind (runs_el hn h))

theorem runs_sk_st (h1 : Runs (fun k => Wf k u) fs u fs1) (h2 : Runs (fun k => Wf k v) fs1 v fs2) (h : Runs (fun k => Fi k u v A) fs2 r fs') : Runs (skR Wf Fi Cv u v A) fs r fs' := by
  unfold skR; exact h1.bind (h2.bind (runs_if ⟨rfl, rfl⟩ h))

/-- η, then the rest. -/
def skE (Lam Mr : Tr) (u v : Nat) (A : Option Nat) (e : Bool) (k : Nat × Nat) : K Bool :=
  orElse2 (if e = true then Lam k u v A else pure false) (Mr k u v A)

theorem runs_end_t (h : Runs (fun k => Ap k u v) fs true fs') : Runs (fun k => end2 (Ap k) (Lam k) (Mr k) u v A) fs true fs' := by
  unfold end2; exact runs_or_t h

theorem runs_end_f (h : Runs (fun k => Ap k u v) fs false fs1) (h' : Runs (skE Lam Mr u v A (etaK (rowD fs1 u).kind (rowD fs1 v).kind)) fs1 r fs') : Runs (fun k => end2 (Ap k) (Lam k) (Mr k) u v A) fs r fs' := by
  unfold end2
  refine runs_or_f h (h'.eq fun k => ?_)
  unfold skE orElse2
  have q := bind_assoc' (K.read fun s => etaK (rowD s u).kind (rowD s v).kind) (fun e => if e = true then Lam k u v A else pure false) (fun x => match x with
    | true => pure true
    | false => Mr k u v A) fs1
  exact q.trans (NM.L2.K.read_bind _ _ fs1)

theorem runs_skE_t (h : Runs (fun k => Lam k u v A) fs true fs') : Runs (skE Lam Mr u v A true) fs true fs' := by
  unfold skE; simp only [ite_true]; exact runs_or_t h
theorem runs_skE_f (h : Runs (fun k => Lam k u v A) fs false fs1) (h' : Runs (fun k => Mr k u v A) fs1 r fs') : Runs (skE Lam Mr u v A true) fs r fs' := by
  unfold skE; simp only [ite_true]; exact runs_or_f h h'
theorem runs_skE_n (h' : Runs (fun k => Mr k u v A) fs r fs') : Runs (skE Lam Mr u v A false) fs r fs' := by
  unfold skE; simp only [Bool.false_eq_true, ite_false]; exact runs_or_f (Runs.pure false fs) h'
end

/-! ### η at an argument that is missing -/

section
variable {ops : AtomOps} {Cv : Tr} {Cu : Bi} {Wh : Nat × Nat → Nat → K Nat} {Aa : Nat × Nat → Nat → List Nat → K Nat} {t w : Nat}

theorem runs_em_no (h : (extGate2 fs u || extGate2 fs v) = false) : Runs (fun k => extMore2 ops k.1 (Cv k) (Cu k) (Wh k) (Aa k) u v A) fs false fs := by
  unfold extMore2; refine runs_rd (g := fun s => extGate2 s u || extGate2 s v) (runs_el (by rw [h]; exact Bool.false_ne_true) (.pure _ _))
theorem runs_em_none (h : (extGate2 fs u || extGate2 fs v) = true) (h' : Runs (fun k => Cu k u v) fs r fs') : Runs (fun k => extMore2 ops k.1 (Cv k) (Cu k) (Wh k) (Aa k) u v none) fs r fs' := by
  unfold extMore2; exact runs_rd (g := fun s => extGate2 s u || extGate2 s v) (runs_if h h')
theorem runs_em_npi (h : (extGate2 fs u || extGate2 fs v) = true) (h1 : Runs (fun k => Wh k t) fs w fs1) (hk : (rowD fs1 w).kind ≠ 6) : Runs (fun k => extMore2 ops k.1 (Cv k) (Cu k) (Wh k) (Aa k) u v (some t)) fs false fs1 := by
  unfold extMore2; exact runs_rd (g := fun s => extGate2 s u || extGate2 s v) (runs_if h (h1.bind (runs_rd (g := fun s => (rowD s w).kind) (runs_el hk (.pure _ _)))))
theorem runs_em_pi (h : (extGate2 fs u || extGate2 fs v) = true) (h1 : Runs (fun k => Wh k t) fs w fs1) (hk : (rowD fs1 w).kind = 6)
    (h' : Runs (fun k => lamRule2 ops k.1 (Cv k) (Cu k) (Wh k) (Aa k) u v (some t)) fs1 r fs') : Runs (fun k => extMore2 ops k.1 (Cv k) (Cu k) (Wh k) (Aa k) u v (some t)) fs r fs' := by
  unfold extMore2; exact runs_rd (g := fun s => extGate2 s u || extGate2 s v) (runs_if h (h1.bind (runs_rd (g := fun s => (rowD s w).kind) (runs_if hk h'))))
end
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.runs_em_pi
