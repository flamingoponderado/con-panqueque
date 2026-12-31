import ConPanqueque.Lift.Trial.NdEng
import ConPanqueque.Lift.Trial.NdMk

/-!
# Trial: the model's record of a node, from its row

**`rec_of_view`**: a row whose term has no free variable is a record of the model.  **`nodeRep_of`**: the rows, with what `NdAll` says about them, are the engine's nodes.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (Atoms NEnt NRec absN absNRow NodesOK)

variable {σ : Type} {C : Ctx} {m m' : W → W} {I I' : IdMap} {A : Atoms} {ns : Array NEnt} {nn nn' : Nat}

/-- A row elsewhere, with more nodes. -/
theorem NRow.tr {N : W} {r : NRec} (h : NRow C m I nn N r) (hnn : nn ≤ nn') (hN : ∀ n, n < nn → I'.N n = I.N n)
    (e : ld8 C m' (N <<< (4 : Nat) + 12) = ld8 C m (N <<< (4 : Nat) + 12) ∧ ld32 C m' (N <<< (4 : Nat) + 8) = ld32 C m (N <<< (4 : Nat) + 8) ∧
      ld32 C m' (N <<< (4 : Nat)) = ld32 C m (N <<< (4 : Nat)) ∧ ld32 C m' (N <<< (4 : Nat) + 4) = ld32 C m (N <<< (4 : Nat) + 4)) : NRow C m' I' nn' N r := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  have lt : ∀ {x}, x < nn → x < nn' := fun q => Nat.lt_of_lt_of_le q hnn
  cases r <;> simp only [NRow] at h ⊢ <;> simp only [e1, e2, e3, e4]
  case app f x hd => obtain ⟨a1, a2, a3, a4, b1, b2, b3⟩ := h; rw [hN _ b1, hN _ b2, hN _ b3]; exact ⟨a1, a2, a3, a4, lt b1, lt b2, lt b3⟩
  case lam t b => obtain ⟨a1, a2, a3, b1, b2⟩ := h; rw [hN _ b1, hN _ b2]; exact ⟨a1, a2, a3, lt b1, lt b2⟩
  case pi t b => obtain ⟨a1, a2, a3, b1, b2⟩ := h; rw [hN _ b1, hN _ b2]; exact ⟨a1, a2, a3, lt b1, lt b2⟩
  case letE t v b => obtain ⟨a1, a2, a3, a4, b1, b2, b3⟩ := h; rw [hN _ b1, hN _ b2, hN _ b3]; exact ⟨a1, a2, a3, a4, lt b1, lt b2, lt b3⟩
  case proj s i x => obtain ⟨a1, a2, a3, a4, b1, b2, b3⟩ := h; rw [hN _ b3]; exact ⟨a1, a2, a3, a4, b1, b2, lt b3⟩
  all_goals exact h

/-- The range of a stored term is the same for all atoms. -/
theorem rng_absN {ns : Array NEnt} (hk : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → ∀ j ∈ e.row.kids, j < n) (A B : Atoms) : ∀ n, NM.rng (absN A ns n) = NM.rng (absN B ns n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases q : ns[n]? with _ | e
    · rw [absN, absN]; simp only [q]
    · rw [NM.L2.absN_eq (hk n e q) q, NM.L2.absN_eq (hk n e q) q]
      have h := hk n e q
      cases r : e.row <;> rw [r] at h <;> simp only [NRec.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h <;>
        simp only [absNRow, NM.rng]
      case app => rw [ih _ h.1, ih _ h.2]
      case lam => rw [ih _ h.1, ih _ h.2]
      case pi => rw [ih _ h.1, ih _ h.2]
      case letE => rw [ih _ h.1, ih _ h.2.1, ih _ h.2.2]
      case proj => rw [ih _ h]

/-- **The nodes in memory, from what is stored about their terms.** -/
theorem nodeRep_of (hA : DomAll C) {B : Nat} {env : Env} {ps : Nat → List W} {n0 : Nat} (hsz : ns.size = nn) (hcap : nn ≤ 2 ^ 32) (hlo : ∀ n, n < nn → 2 ^ 31 ≤ (I.N n).toNat)
    (hr : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → NRow C m I nn (I.N n) e.row) (hd : ∀ n, n < nn → Den C m A B (I.N n) (absN A ns n))
    (hall : NdAll C m A B env ps n0) (hw : WmN m) (hok : NodesOK A ns) : NodeRep C m I nn ns := by
  have lt : ∀ {n e}, ns[n]? = some e → n < nn := fun q => hsz ▸ (Array.getElem?_eq_some_iff.mp q).1
  refine ⟨hsz, hcap, hlo, fun n e he => ?_, fun n e he => ?_, fun n e he ho => ?_, fun n hn => by
    obtain ⟨-, ⟨w, f1, f2⟩, -, -⟩ := hall _ _ (hd n hn)
    exact ⟨w, f1, fun A' => by rw [f2, rng_absN (fun n e q => hok.kids n e q) A' A n]⟩⟩ <;> obtain ⟨⟨w, f1, o, f2, -⟩, -, ⟨M, F, g1, g2, g3⟩, -⟩ := hall _ _ (hd n (lt he)) <;>
    have em : e.mask = ow M := (hok.mask n e he).trans g2.symm
  · refine ⟨hr n e he, ⟨w, f1, ?_⟩, M, g1.at hA hw, fun i => by rw [em]; rfl⟩
    rw [f2, flw_lp, hok.lp n e he]
  · obtain ⟨w', x1, x2, x3⟩ := g1.bits hw
    refine ⟨w', x1, ?_, ?_⟩
    · rw [x2, em]; unfold ow NM.L2.Mask.ofWord; simp
    · rw [x3, em]; unfold ow NM.L2.Mask.ofWord NM.Mask.keep; simp [Nat.testBit_zero]
  · obtain ⟨w', x1, x2, x3⟩ := g1.farAt hw (ow_ovf.1 (by rw [← em]; exact ho))
    have ef : F = nw e.far := BitVec.eq_of_toNat_eq (by
      have := g1.2.1
      have g : F.toNat = e.far := g3.trans (hok.far n e he).symm
      rw [← g, nw_toNat (by omega)])
    exact ⟨w', x1, by rw [← ef]; exact x2, x3⟩

/-- The heads of the spines. -/
theorem head_at (hok : NodesOK A ns) (hsz : ns.size = nn) (hrow : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → NRow C m I nn (I.N n) e.row) {f : Nat} (hf : f < nn) {c' : W}
    (h : ∃ kt, ld8 C m (I.N f <<< (4 : Nat) + 12) = some kt ∧ (kt = 4 → ld32 C m (I.N f <<< (4 : Nat) + 8) = some c') ∧ (kt ≠ 4 → c' = I.N f)) :
    ∃ hd, hd < nn ∧ c' = I.N hd ∧ absN A ns hd = (absN A ns f).getAppFn := by
  obtain ⟨e, he⟩ : ∃ e, ns[f]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [hsz]; exact hf)⟩
  have hr := hrow f e he
  obtain ⟨kt, k1, k2, k3⟩ := h
  have ab := NM.L2.absN_eq (a := A) (hok.kids f e he) he
  cases q : e.row with
  | app g x hd =>
    rw [q] at hr ab
    obtain ⟨a1, -, -, a4, -, -, b3⟩ := hr
    obtain rfl := Option.some.inj (k1.symm.trans a1)
    refine ⟨hd, b3, Option.some.inj ((k2 rfl).symm.trans a4), ?_⟩
    rw [(hok.head f e g x hd he q).2, ab]; rfl
  | _ =>
    rw [q] at hr ab
    refine ⟨f, hf, k3 ?_, by rw [ab]; rfl⟩
    rintro rfl
    have := k1.symm.trans hr.1
    first
      | exact absurd (Option.some.inj this) (by decide)
      | (have z := nw_inj32 (a := 4) (by decide) (by have := hr.2.2.1; omega) (Option.some.inj this); have := hr.2.1; omega)

/-- **The record of a row** whose term has no free variable. -/
theorem rec_of_view {B B' : Nat} {N a b c c' : W} {k : Nat} {t : Expr} (hok : NodesOK A ns) (hsz : ns.size = nn) (hrow : ∀ (n : Nat) (e : NEnt), ns[n]? = some e → NRow C m I nn (I.N n) e.row)
    (hden : ∀ n, n < nn → Den C m A B (I.N n) (absN A ns n)) (sur : ∀ N t, Den C m A B N t → t.hasFvar = false → ∃ n, n < nn ∧ I.N n = N)
    (hr : Row C m' B' N k a b c') (hv : View A (Den C m A B) N a b c k t) (hc : Ch C m k a c c') (hf : t.hasFvar = false) :
    ∃ r : NRec, NRow C m' I nn N r ∧ (∀ j ∈ r.kids, j < nn) ∧ r.AtomsOK A ∧ absNRow A (absN A ns) r = t ∧
      (∀ f x hd, r = .app f x hd → hd < nn ∧ absN A ns hd = (absN A ns f).getAppFn) ∧ ∀ x, r = .lit 3 x → k = 9 ∧ a = nw x ∧ x < 2 ^ 32 := by
  have kid : ∀ {M : W} {T : Expr}, Den C m A B M T → T.hasFvar = false → ∃ j, j < nn ∧ M = I.N j ∧ absN A ns j = T := fun d q => by
    obtain ⟨j, j1, j2⟩ := sur _ _ d q
    exact ⟨j, j1, j2.symm, (hden j j1).uniq (by rw [j2]; exact d)⟩
  have cc : k ≠ 4 → c' = c := hc.1
  cases hv with
  | @bvar i e h => subst e; exact ⟨.bvar i, ⟨hr.tg, hr.a, h⟩, fun _ q => (nomatch q), trivial, rfl, fun _ _ _ q => (nomatch q), fun _ q => (nomatch q)⟩
  | @sort l e h h1 => subst e; exact ⟨.sort l, ⟨hr.tg, hr.a, h, _, hr.b⟩, fun _ q => (nomatch q), h1, rfl, fun _ _ _ q => (nomatch q), fun _ q => (nomatch q)⟩
  | @const j l e e' h h1 h2 => subst e e'; exact ⟨.const j l, ⟨hr.tg, hr.a, hr.b, h, h1⟩, fun _ q => (nomatch q), h2, rfl, fun _ _ _ q => (nomatch q), fun _ q => (nomatch q)⟩
  | @app F X o1 o2 h1 h2 =>
    have hf : (F.hasFvar || X.hasFvar) = false := hf
    rw [Bool.or_eq_false_iff] at hf
    obtain ⟨f, f1, rfl, f3⟩ := kid h1 hf.1
    obtain ⟨x, x1, rfl, x3⟩ := kid h2 hf.2
    obtain ⟨hd, d1, rfl, d3⟩ := head_at hok hsz hrow f1 (hc.2 rfl)
    refine ⟨.app f x hd, ⟨hr.tg, hr.a, hr.b, hr.c, f1, x1, d1⟩, fun j q => ?_, trivial, by show Expr.app _ _ = _; rw [f3, x3], fun f' x' hd' q => ?_, fun _ q => (nomatch q)⟩
    · simp only [NRec.kids, List.mem_cons, List.not_mem_nil, or_false] at q; rcases q with rfl | rfl <;> assumption
    · injection q with q1 q2 q3; subst q1 q3; exact ⟨d1, d3⟩
  | @lam F X o1 o2 h1 h2 =>
    have hf : (F.hasFvar || X.hasFvar) = false := hf
    rw [Bool.or_eq_false_iff] at hf
    obtain ⟨f, f1, rfl, f3⟩ := kid h1 hf.1
    obtain ⟨x, x1, rfl, x3⟩ := kid h2 hf.2
    refine ⟨.lam f x, ⟨hr.tg, hr.a, hr.b, f1, x1⟩, fun j q => ?_, trivial, by show Expr.lam _ _ = _; rw [f3, x3], fun _ _ _ q => (nomatch q), fun _ q => (nomatch q)⟩
    simp only [NRec.kids, List.mem_cons, List.not_mem_nil, or_false] at q; rcases q with rfl | rfl <;> assumption
  | @pi F X o1 o2 h1 h2 =>
    have hf : (F.hasFvar || X.hasFvar) = false := hf
    rw [Bool.or_eq_false_iff] at hf
    obtain ⟨f, f1, rfl, f3⟩ := kid h1 hf.1
    obtain ⟨x, x1, rfl, x3⟩ := kid h2 hf.2
    refine ⟨.pi f x, ⟨hr.tg, hr.a, hr.b, f1, x1⟩, fun j q => ?_, trivial, by show Expr.forallE _ _ = _; rw [f3, x3], fun _ _ _ q => (nomatch q), fun _ q => (nomatch q)⟩
    simp only [NRec.kids, List.mem_cons, List.not_mem_nil, or_false] at q; rcases q with rfl | rfl <;> assumption
  | @letE F X Y o1 o2 o3 h1 h2 h3 =>
    have hf : (F.hasFvar || X.hasFvar || Y.hasFvar) = false := hf
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hf
    obtain rfl := cc (by decide)
    obtain ⟨f, f1, rfl, f3⟩ := kid h1 hf.1.1
    obtain ⟨x, x1, rfl, x3⟩ := kid h2 hf.1.2
    obtain ⟨y, y1, rfl, y3⟩ := kid h3 hf.2
    refine ⟨.letE f x y, ⟨hr.tg, hr.a, hr.b, hr.c, f1, x1, y1⟩, fun j q => ?_, trivial, by show Expr.letE _ _ _ = _; rw [f3, x3, y3], fun _ _ _ q => (nomatch q), fun _ q => (nomatch q)⟩
    simp only [NRec.kids, List.mem_cons, List.not_mem_nil, or_false] at q; rcases q with rfl | rfl | rfl <;> assumption
  | @lit _ j x e e' h1 h2 h3 h4 =>
    subst e e'
    exact ⟨.lit j x, ⟨hr.tg, h1, h2, hr.a, h3⟩, fun _ q => (nomatch q), h4, rfl, fun _ _ _ q => (nomatch q), fun _ q => by injection q with q1 q2; subst q1 q2; exact ⟨rfl, rfl, h3⟩⟩
  | @proj s i E e e' h1 h2 o h =>
    subst e e'
    obtain rfl := cc (by decide)
    obtain ⟨f, f1, rfl, f3⟩ := kid h hf
    refine ⟨.proj s i f, ⟨hr.tg, hr.a, hr.b, hr.c, h1, h2, f1⟩, fun j q => ?_, trivial, by show Expr.proj _ _ _ = _; rw [f3], fun _ _ _ q => (nomatch q), fun _ q => (nomatch q)⟩
    simp only [NRec.kids, List.mem_cons, List.not_mem_nil, or_false] at q; subst q; assumption
  | fvar e h o h1 => exact nomatch hf

end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.rec_of_view
#print axioms ConPanqueque.Lift.Front.nodeRep_of
