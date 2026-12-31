import ConPanqueque.Lift.Trial.GtSu
import ConPanqueque.Lift.Trial.PinDef

/-!
# Trial: the pinned certificates

**`certs_wp`** (`pg_certs`): if the answer is not 0, every statement of the array holds in the model and is closed.  **`set_wp`** (`pg_set`), **`loop_wp`** (`pg_loop`): the same, for the pin sets.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State ClB CtOK')

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}
universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d : W} {F T E Y : Expr} {l : List (List W × W)} {sts : List (List Expr × Expr)} {prs : List W}

/-! ### The words -/

/-- The array of the proofs. -/
def GtPW (q : W) : Prop := 300648005632 ≤ q.toNat ∧ q.toNat < 300648006144
/-- What the check of the certificates writes. -/
def PlW (q : W) : Prop := EqW q ∨ StaW q ∨ GtPW q ∨ BuW q

theorem GcW.num' {q : W} (h : GcW q) : q.toNat ≠ 68719478896 := by
  rcases h with (h | h | h) | h
  · have := h.num; omega
  · have := h.num; omega
  · omega
  · subst h; decide
theorem EqW.sta {q : W} (h : EqW q) : ¬ StaW q := fun x => by
  rcases h with h | h | h
  · have h1 := h.num; have h2 := h.num'; unfold StaW at x; omega
  · rcases h with h | h | h
    · subst h; unfold StaW at x; revert x; decide
    · subst h; unfold StaW at x; revert x; decide
    · exact x.out.2.1 h
  · unfold DmW at h; unfold StaW at x; omega
theorem EqW.pr {q : W} (h : EqW q) (h1 : 300648005600 ≤ q.toNat) (h2 : q.toNat < 300648006144) : False := by
  rcases h with h | h | h
  · have := h.num; omega
  · rcases h with h | h | h
    · subst h; revert h1; decide
    · subst h; revert h1; decide
    · have := ownXO h; omega
  · unfold DmW at h; omega

theorem prA_nat : (300648005632 : W).toNat = 300648005632 := rfl

theorem StaA.keptE : Kept EqW (StaA (G := G) l) := StaA.kept fun _ x => x.sta
theorem StaA.keptP : Kept GtPW (StaA (G := G) l) := StaA.kept fun _ x y => by unfold GtPW at x; unfold StaW at y; omega
theorem prs_keptE (h : prs.length ≤ 120) : Kept EqW (RAr (G := G) 300648005632 prs) :=
  RAr.keptZ (by decide) (by rw [prA_nat]; omega) (by decide) fun q h1 h2 x => by rw [prA_nat] at h1 h2; exact x.pr (by omega) (by omega)
theorem XoT.keptG : Kept GcW (XoT (G := G)) := XoT.kept fun _ x => x.num.1
theorem XoT.keptP : Kept GtPW (XoT (G := G)) := XoT.kept fun q x y => by have := ownXO y; unfold GtPW at x; omega

/-! ### The certificates -/

theorem StD.at (h : StD L l sts) {j : Nat} {p : List W × W} (hp : l[j]? = some p) : ∃ q, sts[j]? = some q ∧ TyD L p.1 q.1 ∧ (p.2, q.2) ∈ L := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hp
  have h3 : j < sts.length := by rw [← h.1]; exact h1
  refine ⟨sts[j], List.getElem?_eq_getElem h3, h.2 (p, sts[j]) ?_⟩
  exact List.mem_iff_getElem?.2 ⟨j, by rw [List.getElem?_zip_eq_some]; exact ⟨hp, List.getElem?_eq_getElem h3⟩⟩

theorem check_wp' (Y : Gy G) [hK : Kept GcW R] (hz : ∀ q, GcW q → Z q) (h : Blt V Z R Q0 P L s') {stmt proof : Expr} (ha : (a, stmt) ∈ L) (hb : (b, proof) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 99, 104, 101, 99, 107]) [a, b]) (fun r s2 => (r ≠ 0 → ClB G.env stmt) ∧ Blt V Z R Q0 (fun m => P m ∧ (r ≠ 0 → NM.Thm m.M stmt)) L s2) X s' := by
  unfold Fd; rw [Nm.F_pg_check G.hctx]
  exact pg_check_wp Y hz h ha hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pg_certs`.** -/
theorem certs_wp (Y : Gy G) [hK : Kept EqW R] (hz : ∀ q, EqW q → Z q) (h : Blt V Z (And2 (And2 (And2 R (StaA l)) (RAr 300648005632 prs)) XoT) Q0 P L s') (hD : StD L l sts) (hp : ∀ x ∈ prs, ∃ t, (x, t) ∈ L) (hn : prs.length ≤ 120) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 99, 101, 114, 116, 115]) [nw prs.length]) (fun r s2 => Blt V Z (And2 (And2 (And2 R (StaA l)) (RAr 300648005632 prs)) XoT) Q0 (fun m => P m ∧ (r ≠ 0 → ∀ q ∈ sts, Crt G.env m.M q.1 q.2)) L s2) X s' := by
  have kS : Kept EqW (StaA (G := G) l) := StaA.keptE
  have kP : Kept EqW (RAr (G := G) 300648005632 prs) := prs_keptE hn
  have kA : Kept EqW (And2 (And2 R (StaA l)) (RAr (G := G) 300648005632 prs)) := inferInstance
  have kX : Kept XaW (And2 (And2 R (StaA l)) (RAr (G := G) 300648005632 prs)) := kA.sub fun _ x => .inr (.inl x)
  have kG : Kept GcW (And2 (And2 R (StaA l)) (RAr (G := G) 300648005632 prs)) := kA.sub fun _ x => .inl x
  have kN : Kept NoW (And2 (And2 R (StaA l)) (RAr (G := G) 300648005632 prs)) := kA.no
  have kT : Kept GcW (XoT (G := G)) := XoT.keptG
  have zX : ∀ q, XaW q → Z q := fun q x => hz q (.inr (.inl x))
  have zG : ∀ q, GcW q → Z q := fun q x => hz q (.inl x)
  unfold Fd; rw [Nm.F_pg_certs G.hctx]
  show wp (Nm.l_pg_certs C _) _ _ _
  dsimp only [Nm.l_pg_certs, Nm.s_pg_certs]
  have M : StaM C s'.mem l := h.stm
  have hl := M.le
  refine wp_ev M.n (wp_ite (fun _ => wp_pure (h.monoP fun _ x => ⟨x, fun y => absurd rfl y⟩)) fun q => ?_)
  have hlen : l.length = prs.length := nw_inj (by omega) (by omega) (Classical.byContradiction q)
  refine wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ j, j ≤ l.length ∧ vs = [nw j, nw l.length, nw prs.length] ∧
    Blt V Z (And2 (And2 (And2 R (StaA l)) (RAr 300648005632 prs)) XoT) Q0 (fun m => P m ∧ ∀ i q, i < j → sts[i]? = some q → Crt G.env m.M q.1 q.2) L s2) ?_
    ⟨0, Nat.zero_le _, rfl, h.monoP fun _ x => ⟨x, fun _ _ y => absurd y (Nat.not_lt_zero _)⟩⟩))
  rintro vs s1 ⟨j, hj, rfl, h⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · nrm at z
    have hge : ¬ j < l.length := fun x => by
      rw [ite_eq_left ((nwLt (by omega) (by omega)).2 x)] at z; exact absurd z (by decide)
    show wp _ _ _ _
    refine wp_pure (h.monoP fun _ x => ⟨x.1, fun _ q hq => ?_⟩)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
    have := (List.getElem?_eq_some_iff.mp hi).1
    exact x.2 i q (by rw [← hD.1] at this; omega) hi
  · nrm at z
    have hlt : j < l.length := Classical.byContradiction fun x => z (ite_eq_right fun y => x ((nwLt (by omega) (by omega)).1 y))
    nrm
    obtain ⟨p, hp0⟩ : ∃ p, l[j]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨q, hq0, hT, hE⟩ := hD.at hp0
    have M1 : StaM C s1.mem l := h.stm
    have r := M1.row j p hp0
    refine wp_ev r.n (wp_ev r.c (wp_popS ?_))
    refine callT (xo_close_wp' (tag := 6) (mk := .forallE) (i := 0) (tw := p.1) (tys := q.1) (body := q.2) kX zX (.inl ⟨rfl, rfl⟩) (congrArg nw hT.1) hT.1 (by have := hT.1; have := r.le; omega)
      (fun _ _ _ x k y hy => (x.1.2.row j p hp0).t k y hy) h.dec.dec hE hT.2) fun w1 s2 h => ?_
    rw [closeR_tele0] at h
    obtain ⟨x, hx⟩ : ∃ x, prs[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨t, ht⟩ := hp x (List.mem_of_getElem? hx)
    have rd : ld32 C s2.mem (300648005632 + nw j <<< (2 : Nat)) = some x := by
      obtain ⟨_, _, _, -, -, r1, -⟩ := h
      rw [slot4_shl]; exact r1.1.2 j x hx
    refine wp_ev rd (wp_popS (callT (check_wp' Y zG h.dec (.head _) (.tail _ ht)) fun w2 s3 ⟨c1, h⟩ => ?_))
    refine wp_ite (fun _ => wp_pure ((h.sub fun _ hp => .tail _ hp).monoP fun _ x => ⟨x.1.1, fun y => absurd rfl y⟩)) fun w0 => wp_pure ⟨j + 1, hlt, by show [nw j + 1, _, _] = _; rw [show nw j + 1 = nw (j + 1) from nw_add _ 1], (h.sub fun _ hp => .tail _ hp).monoP fun _ x => ⟨x.1.1, fun i q' hi hq' => ?_⟩⟩
    by_cases e : i = j
    · subst e
      obtain rfl : q = q' := Option.some.inj (hq0.symm.trans hq')
      exact ⟨c1 w0, x.2 w0⟩
    · exact x.1.2 i q' (by omega) hq'
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.certs_wp
