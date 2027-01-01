import ConPanqueque.Lift.Checker.ShG10

/-!
# the group: types, by the kind of the term

`sc_inf1`: here all terms but applications (ShG12) and binders (ShG13).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- A term of these kinds is left to the other files. -/
def isAB : Expr → Bool | .app .. | .lam .. | .forallE .. => true | _ => false

section
variable {σ α : Type} {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop} {op : List Nat} {t : Nat}

theorem step_inf1_rest (K : Kx p φ X) (ih : ∀ M, M < N → Grp p φ X M) (hG : Cg R op t) (s : St σ) (g : Gs) (e : Nat) (E : Expr) (f : Bool) (hA : At p R φ N s g) (he : g.D e = some E) (hE : Sb op E) (hab : isAB E = false) :
    wp (Nm.l_sc_inf1 p.C (nw e) (fw f)) (Fc p R φ N g E (.ty f E ·)) X s := by
  have hC := K.hY.dm
  have hc := hG.cl.cla.clo
  have tk := hG.ok
  have bad : ∀ {s1 : St σ} {g1 : Gs} {R1 : (W → W) → Gs → Prop}, At p R1 φ N s1 g1 → X (nm [69, 114, 114]) 22 s1 := fun h => K.hY.ex _ _ _ h.inv (K.hφ.same h.ffi)
  have e32 := hA.inv.rows.lt32 he
  obtain ⟨Rl, row⟩ := K.hT.row
  show wp (PM.ev _ _) _ _ _
  fds K.ctx
  obtain ⟨tg, a, b, c, rr, t1, a1, b1, c1, r1, r2, r3, r4⟩ := hA.inv.dec hC he
  refine wp_ev r1 (wp_retS ?_)
  have hp := K.hT.pr _ _ hA.inv
  have hlit := K.hT.lit _ _ hA.inv
  -- a constant without levels
  have cst : ∀ {k : Nat} {n : Name} {s1 : St σ} {g1 : Gs} {Q : SR → St σ → Prop}, At p R φ N s1 g1 → Up g g1 → k < 2 ^ 27 → g1.A.name k = n → Der p.env (.ty f E (.const n [])) → (∀ w s', Fc p R φ N g E (.ty f E ·) w s' → Q (.retv w) s') →
      wp ((Nm.l_sc_mk p.C 3 (nw k) 0 0).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s1 := fun h1 u1 k1 k2 d hq => by
    obtain ⟨ok, -⟩ := K.hS.ok _ _ h1.inv
    refine wp_mk hc h1 (mkConst_wp K.hY K.hS h1.dec.inv (K.hφ.same h1.dec.ffi) k1 ok.ls0.1 (by decide)) ?_
    rintro _ s' ⟨g', n, rfl, n1, h2, u2⟩
    refine wp_pure (hq _ _ ⟨g', n, rfl, ⟨_, n1, ?_, fun _ q => ?_, rfl⟩, h2, u1.trans u2⟩)
    · rw [ok.ls0.2, k2]; exact d
    · rw [Expr.fvarLeaves] at q; exact nomatch q
  cases rr with
  | app | lam | pi => exact nomatch hab
  | bvar => exact absurd hE.1 (by sorry)
  | sort h1 => sorry
  | const h1 h2 => sorry
  | letE => sorry
  | nat => sorry
  | big => sorry
  | str => sorry
  | bytes => sorry
  | proj => sorry
  | fvar d1 d2 => sorry

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.step_inf1_rest
