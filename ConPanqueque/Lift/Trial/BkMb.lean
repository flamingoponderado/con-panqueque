import ConPanqueque.Lift.Trial.BkMa

/-!
# Trial: `ind_rules_shape`

**`Kx.rulesShape`**: an accepting run shows that the rules of a recursor name the constructors of its class, with their numbers of fields
(what `streamRulesShape` asks, by `shape_of`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_rules_shape (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 114, 117, 108, 101, 115, 95, 115, 104, 97, 112, 101]) [a, b, c, d] = Nm.l_ind_rules_shape C a b c d := by unfold Fd; rw [Nm.F_ind_rules_shape hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_rules_shape`.** -/
theorem Kx.rulesShape (x : Kx V G g0 s) (hT : x.Tab pl B) {r : Nat} (hr : r < B.rcs.length) {cd : W} {cs : List (ConstantVal × Nat)} (hcl : cs.length < 2 ^ 32) (hcs : x.Dsc cd cs) :
    wp (Nm.l_ind_rules_shape C (nw r) (nw B.rcs[r].rules.length) (nw cs.length) cd) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ y.top = x.top ∧ s'.mem = s.mem ∧
      B.rcs[r].rules.length = cs.length ∧ ∀ i (h : i < B.rcs[r].rules.length) (h' : i < cs.length), B.rcs[r].rules[i].ctor = cs[i].1.name ∧ B.rcs[r].rules[i].nfields = cs[i].2) X s := by
  obtain ⟨r0, a0, -, a2, a3⟩ := (hT.rc r hr).ru
  dsimp only [Nm.l_ind_rules_shape, Nm.s_ind_rules_shape]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => ?_
  have hl : B.rcs[r].rules.length = cs.length := nwInj (by omega) (by omega) (Classical.not_not.1 q)
  refine wp_retS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 2) (n := B.rcs[r].rules.length) (by omega) (fun i vs s5 => i ≤ B.rcs[r].rules.length ∧ vs = [nw i, nw r, nw B.rcs[r].rules.length, nw cs.length, cd] ∧ (∃ u : Kx V G g0 s5, x.Le x.top NoW u ∧ u.top = x.top ∧ s5.mem = s.mem) ∧
      ∀ j (h : j < B.rcs[r].rules.length) (h' : j < cs.length), j < i → B.rcs[r].rules[j].ctor = cs[j].1.name ∧ B.rcs[r].rules[j].nfields = cs[j].2)
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨x, .refl _, rfl, rfl⟩, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi ⟨-, rfl, ⟨u, u1, u2, u3⟩, u4⟩
    have um : s5.dec.mem = s.mem := u3
    have hi' : i < cs.length := by omega
    obtain ⟨⟨w, b1, b2, -⟩, ⟨b4, b5⟩, -, -⟩ := a3 i hi
    obtain ⟨n, _, _, c1, c2, -, -, c3, c4, -⟩ := hcs i cs[i] (List.getElem?_eq_getElem hi')
    have ea : (292074553344 : W) + (nw r0 + nw i) <<< (4 : Nat) = rwU (r0 + i) := by rw [nwA]
    refine wp_ev (a := nw r0) (by rw [um]; exact a0) (wp_ev (a := w) (by rw [um]; show ld32 C s.mem (292074553344 + (nw r0 + nw i) <<< (4 : Nat)) = _; rw [ea, ← show rwU (r0 + i) + 0 = rwU (r0 + i) from BitVec.add_zero _]; exact b1)
      (wp_ev (a := n) (by rw [um]; exact c1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => ?_)))
    refine wp_ev (a := nw B.rcs[r].rules[i].nfields) (by rw [um]; show ld32 C s.mem (292074553344 + (nw r0 + nw i) <<< (4 : Nat) + 4) = _; rw [ea]; exact b4) (wp_ev (a := nw cs[i].2) (by rw [um]; exact c3) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q2 => wp_pure ?_))
    have q1 := Classical.not_not.1 q1
    subst q1
    refine ⟨hi, ?_, ⟨u.dec, u1.trans (u.le_dec (k := x.top)) (Nat.le_refl _), u2, u3⟩, fun j h h' hj => ?_⟩
    · show [nw i + 1, _, _, _, _] = _; rw [nw_succ]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · exact u4 j h h' c
      · exact ⟨b2.uniq c2, nwInj (by omega) (by omega) (Classical.not_not.1 q2)⟩
  · rintro vs s5 ⟨-, rfl, ⟨u, u1, u2, u3⟩, u4⟩
    exact wp_pure (X := X) ⟨u, u1, u2, u3, hl, fun i h h' => u4 i h h' h⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.rulesShape
