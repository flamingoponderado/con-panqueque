import ConPanqueque.Lift.Checker.BkCn

/-!
# equal terms are the same node

**`Kx.D.same`**: from the table of the nodes (no key twice), the empty unused fields and the atom stores (no atom twice).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- Equal rows are one node. -/
theorem row_id (hD : DomAll C) {m : W → W} {sl : Nat → W} {cnt hn : Nat} (hT : NdT C m sl cnt hn) (hB : cnt ≤ 117440512) (z : ld8 C m ((2147483648 : W) + 12) = some 0)
    {N M a b c c' : W} {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ 13) (r : Row C m (2 ^ 31 + 16 * cnt) N k a b c) (r' : Row C m (2 ^ 31 + 16 * cnt) M k a b c') (hc : k ≠ 4 → c = c') : N = M := by
  have hz : ∀ {N a b c : W}, Row C m (2 ^ 31 + 16 * cnt) N k a b c → ∃ i, 0 < i ∧ i < cnt ∧ N = nid i := fun {N a b c} r => by
    have l := r.lo; have u := r.bd; have al := r.al
    refine ⟨(N.toNat - 2 ^ 31) / 16, ?_, by omega, ?_⟩
    · refine Nat.pos_of_ne_zero fun e => ?_
      have : N = 2147483648 := BitVec.eq_of_toNat_eq (by rw [show (2147483648 : W).toNat = 2 ^ 31 from rfl]; omega)
      subst this
      have := nw_inj32 (by omega) (by omega) (Option.some.inj (r.tg.symm.trans z) : nw k = nw 0); omega
    · exact BitVec.eq_of_toNat_eq (by rw [nid_nat (by omega)]; omega)
  obtain ⟨i, i0, i1, rfl⟩ := hz r
  obtain ⟨j, j0, j1, rfl⟩ := hz r'
  have e := hT.tab.uq i j i0 i1 j0 j1 (by
    rw [r.key hD (by omega) hk, r'.key hD (by omega) hk]; unfold mkey
    by_cases q : k = 4
    · simp only [q, ite_true]
    · rw [hc q])
  rw [e]

theorem Den.same (hD : DomAll C) {m : W → W} {A : Atoms} {sl : Nat → W} {cnt hn : Nat} (hT : NdT C m sl cnt hn) (hB : cnt ≤ 117440512) (z : ld8 C m ((2147483648 : W) + 12) = some 0) (hA : A.Inj) (hC : RowC C m (2 ^ 31 + 16 * cnt)) :
    ∀ (n : Nat) {N M : W} {t t' : Expr}, N.toNat = n → Den C m A (2 ^ 31 + 16 * cnt) N t → Den C m A (2 ^ 31 + 16 * cnt) M t' → t = t' → N = M := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro N M t t' hn h h' ht
    obtain ⟨k, a, b, c, r, hk, v⟩ := h.view
    obtain ⟨k', a', b', c', r', hk', v'⟩ := h'.view
    have lo : ∀ {N a b c : W} {k : Nat}, 1 ≤ k → k ≤ 13 → Row C m (2 ^ 31 + 16 * cnt) N k a b c → Canon k b c := fun {N a b c k} h1 hk r => hC N k a b c (by
      refine Nat.lt_of_le_of_ne r.lo fun e => ?_
      have : N = 2147483648 := BitVec.eq_of_toNat_eq e.symm
      subst this
      have := nw_inj32 (by omega) (by omega) (Option.some.inj (r.tg.symm.trans z) : nw k = nw 0); omega) hk r
    have id' := fun {c c' : W} {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ 13) (r : Row C m (2 ^ 31 + 16 * cnt) N k a b c) (r' : Row C m (2 ^ 31 + 16 * cnt) M k a b c') (hc : k ≠ 4 → c = c') => row_id hD hT hB z h1 hk r r' hc
    subst hn
    cases v <;> cases v' <;> first | (simp only [reduceCtorEq] at ht; done) | skip
    case bvar.bvar e h _ e' h' =>
      cases ht; subst e e'
      obtain ⟨q1, q2⟩ := lo (by decide) hk r; obtain ⟨q1', q2'⟩ := lo (by decide) hk r'
      have w1 := q1 (by omega); have w1' := q1' (by omega); have w2 := q2 (by decide) (by decide) (by decide); have w2' := q2' (by decide) (by decide) (by decide)
      subst w1 w1' w2 w2'
      exact id' (by decide) hk r r' fun _ => rfl
    case sort.sort l e h h1 l' e' h' h1' =>
      have q := hA.lvl _ _ h1 h1' (Expr.sort.inj ht)
      subst q e e'
      obtain ⟨q1, q2⟩ := lo (by decide) hk r; obtain ⟨q1', q2'⟩ := lo (by decide) hk r'
      have w1 := q1 (by omega); have w1' := q1' (by omega); have w2 := q2 (by decide) (by decide) (by decide); have w2' := q2' (by decide) (by decide) (by decide)
      subst w1 w1' w2 w2'
      exact id' (by decide) hk r r' fun _ => rfl
    case const.const e1 e2 h h1 h2 _ _ e1' e2' h' h1' h2' =>
      obtain ⟨p1, p2⟩ := Expr.const.inj ht
      have q := hA.name _ _ p1; have q' := hA.lvls _ _ h2 h2' p2
      subst q q' e1 e2 e1' e2'
      obtain ⟨-, q2⟩ := lo (by decide) hk r; obtain ⟨-, q2'⟩ := lo (by decide) hk r'
      exact id' (by decide) hk r r' fun _ => (q2 (by decide) (by decide) (by decide)).trans (q2' (by decide) (by decide) (by decide)).symm
    case app.app o1 o2 h1 h2 _ _ o1' o2' h1' h2' =>
      obtain ⟨p1, p2⟩ := Expr.app.inj ht
      obtain rfl := ih _ o1 rfl h1 h1' p1; obtain rfl := ih _ o2 rfl h2 h2' p2
      exact id' (by decide) hk r r' fun q => absurd rfl q
    case lam.lam o1 o2 h1 h2 _ _ o1' o2' h1' h2' =>
      obtain ⟨p1, p2⟩ := Expr.lam.inj ht
      obtain rfl := ih _ o1 rfl h1 h1' p1; obtain rfl := ih _ o2 rfl h2 h2' p2
      obtain ⟨-, q2⟩ := lo (by decide) hk r; obtain ⟨-, q2'⟩ := lo (by decide) hk r'
      exact id' (by decide) hk r r' fun _ => (q2 (by decide) (by decide) (by decide)).trans (q2' (by decide) (by decide) (by decide)).symm
    case pi.pi o1 o2 h1 h2 _ _ o1' o2' h1' h2' =>
      obtain ⟨p1, p2⟩ := Expr.forallE.inj ht
      obtain rfl := ih _ o1 rfl h1 h1' p1; obtain rfl := ih _ o2 rfl h2 h2' p2
      obtain ⟨-, q2⟩ := lo (by decide) hk r; obtain ⟨-, q2'⟩ := lo (by decide) hk r'
      exact id' (by decide) hk r r' fun _ => (q2 (by decide) (by decide) (by decide)).trans (q2' (by decide) (by decide) (by decide)).symm
    case letE.letE o1 o2 o3 h1 h2 h3 _ _ _ o1' o2' o3' h1' h2' h3' =>
      obtain ⟨p1, p2, p3⟩ := Expr.letE.inj ht
      obtain rfl := ih _ o1 rfl h1 h1' p1; obtain rfl := ih _ o2 rfl h2 h2' p2; obtain rfl := ih _ o3 rfl h3 h3' p3
      exact id' (by decide) hk r r' fun _ => rfl
    case lit.lit e1 h1 h2 h3 h4 e _ _ e1' h1' h2' h3' h4' e' =>
      obtain ⟨p1, p2⟩ := hA.lit _ _ _ _ h4 h4' (Expr.lit.inj ht)
      subst e1 e1' e e' p1 p2
      obtain ⟨q1, q2⟩ := lo (by omega) hk r; obtain ⟨q1', q2'⟩ := lo (by omega) hk r'
      have w1 := q1 (by omega); have w1' := q1' (by omega); have w2 := q2 (by omega) (by omega) (by omega); have w2' := q2' (by omega) (by omega) (by omega)
      subst w1 w1' w2 w2'
      exact id' (by omega) hk r r' fun _ => rfl
    case proj.proj e1 e2 h1 h2 o h3 _ _ _ e1' e2' h1' h2' o' h3' =>
      obtain ⟨p1, p2, p3⟩ := Expr.proj.inj ht
      have q := hA.name _ _ p1
      subst q p2 e1 e2 e1' e2'
      obtain rfl := ih _ o rfl h3 h3' p3
      exact id' (by decide) hk r r' fun _ => rfl
    case fvar.fvar e h1 o h2 _ _ e' h1' o' h2' =>
      obtain ⟨p1, p2⟩ := Expr.fvar.inj ht
      subst p1 e e'
      obtain rfl := ih _ o rfl h2 h2' p2
      obtain ⟨-, q2⟩ := lo (by decide) hk r; obtain ⟨-, q2'⟩ := lo (by decide) hk r'
      exact id' (by decide) hk r r' fun _ => (q2 (by decide) (by decide) (by decide)).trans (q2' (by decide) (by decide) (by decide)).symm

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s : St σ}

/-- **Equal terms are the same node.** -/
theorem Kx.D.same {x : Kx V G g0 s} {N M : W} {t : Expr} (h : x.D N t) (h' : x.D M t) : N = M := by
  obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := x.Q.inv.nd
  have hB := q.b
  have h : Den C s.mem x.Q.fs.atoms x.Q.B N t := h
  have h' : Den C s.mem x.Q.fs.atoms x.Q.B M t := h'
  have hC := x.Q.inv.cano
  rw [hB] at h h' hC
  exact Den.same G.hA q.t.toNdT q.t.tab.cap x.Q.inv.z x.Q.inv.inj hC _ rfl h h' rfl

/-- The list of levels of a node of a constant, by its number. -/
theorem Kx.Lz.iff (x : Kx V G g0 s) {w w' : W} {us us' : List Level} (h : x.Lz w us) (h' : x.Lz w' us') : w = w' ↔ us = us' := by
  obtain ⟨p, rfl, p1, rfl⟩ := h
  obtain ⟨q, rfl, q1, rfl⟩ := h'
  have hc := (Reps_ls0 x.Q.inv.pre.rep.1).1
  exact ⟨fun e => by rw [nw_inj (by omega) (by omega) e], fun e => by rw [x.Q.inv.inj.lvls _ _ p1 q1 e]⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.D.same
#print axioms ConPanqueque.Lift.Front.Kx.Lz.iff
