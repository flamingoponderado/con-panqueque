import ConPanqueque.Lift.Trial.BasFill
import ConPanqueque.Lift.Trial.AuxRead

/-!
# Trial: the basis pins are con-leche's constants

**`BasI.pins`**: every row that the checks compare with has the name, the level parameters and the type of con-leche's constant.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend EvalJ
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

theorem nmA_ok {t : IdTable Name} {N : List (Nat × Name)} (h : Cv t N) {i : Nat} {n : Name} (e : nmA N i n = true) : t.get? i = some n := by
  obtain ⟨x, h1, h2⟩ := lkK_ok e
  rw [← eqN_ok h2]; exact h _ h1

theorem lpA_ok {t : IdTable Name} {N : List (Nat × Name)} (h : Cv t N) : ∀ {is : List Nat} {ns : List Name}, lpA N is ns = true → is.map (fun i => t.get? i) = ns.map some
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | i :: is, n :: ns, e => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 e
    rw [List.map_cons, List.map_cons, nmA_ok h h1, lpA_ok h h2]

theorem lkSome {t : IdTable α} {L : List (Nat × α)} {p : α → Bool} (h : Cv t L) {i : Nat} (e : lkK L i p = true) : (t.get? i).isSome = true := by
  obtain ⟨x, h1, -⟩ := lkK_ok e
  rw [h _ h1]; rfl

/-- What the text gives for `bas_fill`. -/
theorem bas_req {st' : StateD} (h : parseLines StateD.init basT 1 = some st') : ∃ T, Cov st' T ∧ basC T = true ∧ (basR.all fun r => (st'.exprs.get? r.2.2.1).isSome) = true ∧ (basVs.all fun v => (st'.exprs.get? v.2).isSome) = true := by
  have c0 : Cov StateD.init T0 := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => nomatch hx⟩ <;> · rcases List.mem_singleton.1 hx with rfl; rfl
  obtain ⟨T, h1, h2⟩ := evK_ok 300 (by decide) c0 h basV
  refine ⟨T, h1, h2, ?_⟩
  unfold basC at h2
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨⟨⟨⟨a1, -⟩, -⟩, -⟩, a5⟩, a6⟩ := h2
  refine ⟨List.all_eq_true.2 fun r hr => ?_, ?_⟩
  · have := List.all_eq_true.1 a1 r hr
    unfold basOk at this
    simp only [Bool.and_eq_true] at this
    exact lkSome h1.E this.1.2
  · show ((st'.exprs.get? 230).isSome && ((st'.exprs.get? 229).isSome && true)) = true
    rw [lkSome h1.E a5, lkSome h1.E a6]; rfl

/-- The two values. -/
theorem bas_vals {st' : StateD} {T : Tbs} (hC : Cov st' T) (hb : basC T = true) : st'.exprs.get? 229 = some reduceNatDeclPin ∧ st'.exprs.get? 230 = some reduceBoolDeclPin := by
  unfold basC at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨x, x1, x2⟩ := lkK_ok hb.1.2
  obtain ⟨y, y1, y2⟩ := lkK_ok hb.2
  exact ⟨by rw [← eqE_ok x2]; exact hC.E _ x1, by rw [← eqE_ok y2]; exact hC.E _ y1⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {s0 s : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P0 P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs0 fs : State}
  {NE NL : Nat} {vs : List (Nat × Nat)}

/-- **The rows are con-leche's constants.** -/
theorem BasI.pins {st' : StateD} {T : Tbs} (h : BasI R S s0 slot B P0 nn ty I fs0 NE NL st'.exprs st'.levels basR.reverse vs s P fs) (hN : IdR st'.names S.N fun i => R.f (S.ix i)) (hC : Cov st' T) (hb : basC T = true) {a : W} {p : ConstantVal} (hp : (a, p) ∈ cvPins) :
    ∃ k i, a = pcvA k ∧ k < 24 ∧ i < S.nn ∧ R.f i = p.name ∧ PinAt C P.nm s.mem fs.atoms B k i p.levelParams p.type := by
  obtain ⟨r, r1, r2⟩ := basR_all _ hp
  have r2 : a = pcvA r.1 := r2
  unfold basC at hb
  simp only [Bool.and_eq_true] at hb
  have h1 := List.all_eq_true.1 hb.1.1.1.1.1 r r1
  unfold basOk at h1
  simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 _ hp
  have ne : (a != pcvA r.1) = false := by rw [r2]; simp
  simp only [ne, Bool.false_or, Bool.and_eq_true] at h2
  obtain ⟨⟨a1, a2⟩, a3⟩ := h2
  have hk : r.1 < 24 ∧ r.2.1 < 268435456 := (by decide : ∀ r ∈ basR, r.1 < 24 ∧ r.2.1 < 268435456) r r1
  have val : ∀ {i n}, st'.names.get? i = some n → R.f (S.ix i) = n := fun hx => (idR_lt hN hx).2
  obtain ⟨t, t1, t2⟩ := h.rows r (List.mem_reverse.2 r1)
  obtain ⟨e, e1, e2⟩ := lkK_ok a2
  obtain rfl : t = p.type := by rw [← eqE_ok e2]; exact Option.some.inj (t1.symm.trans (hC.E _ e1))
  have hl := lpA_ok hC.N a3
  have hls : (([r.2.2.2.2.1, r.2.2.2.2.2].take r.2.2.2.1).map fun j => R.f (S.ix j)) = p.levelParams := by
    revert hl
    generalize [r.2.2.2.2.1, r.2.2.2.2.2].take r.2.2.2.1 = is
    generalize p.levelParams = ns
    intro hl
    induction is generalizing ns with
    | nil => cases ns with
      | nil => rfl
      | cons => cases hl
    | cons i is ih => cases ns with
      | nil => cases hl
      | cons n ns =>
        obtain ⟨b1, b2⟩ := List.cons.inj hl
        rw [List.map_cons, val b1, ih ns b2]
  exact ⟨r.1, S.ix r.2.1, r2, hk.1, (h.bs.ix _ hk.2).2, val (nmA_ok hC.N a1), hls ▸ t2⟩
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.BasI.pins
#print axioms ConPanqueque.Lift.Front.bas_req
