import ConPanqueque.Lift.Trial.BkKi

/-!
# Trial: the binder of a slot

**`Kx.genSlot`** (`ind_gen_slot`): the motive, or the minor premise of the constructor that the slot names.  **`Kx.formers`**: the first loop of `ind_gen_prefix`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- **`E` is the binder of the slot `s`**, at the depth `d`. -/
def SlE (Ms : List TargetMajor) (js : List Nat) (ty : Nat → Expr) (nP : Nat) (el : Level) (Y : Nat → ClassCtor) (sl : List ClassSlot) (s d : Nat) (E : Expr) : Prop :=
  match sl[s]? with
  | some (.motive _) => ∃ ds r, openPisAtFvars (Ms.getD (motPos (sl.take s)).length default).nIdx (ty (motPos (sl.take s)).length) d = some (fvL ds, r) ∧
      E = closeB .forallE d ((fvL ds).map Expr.fvarTypeD) 0 (.forallE (mjE (Ms.getD (motPos (sl.take s)).length default) (fvL ds)) (.sort el))
  | some (.minor c K _) => ∃ j, j < (Ms.getD c default).ctors.length ∧ (Y (cB Ms c + j)).cv.name = K ∧ (∀ i, i < j → (Y (cB Ms c + i)).cv.name ≠ K) ∧ MinT Ms js nP (js.getD c 0) (Ms.getD c default) (Y (cB Ms c + j)) d E
  | none => False

theorem motC_take_le : ∀ (l : List ClassSlot) (j : Nat), motC (l.take j) ≤ motC l
  | [], j => by rw [List.take_nil]; exact Nat.le_refl _
  | a :: l, 0 => Nat.zero_le _
  | a :: l, j + 1 => Nat.add_le_add_left (motC_take_le l j) _

/-- The cells of the formers' types. -/
def CfsZ (q : W) : Prop := ∃ c, c < 2 ^ 20 ∧ CfZ c q

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_gen_slot (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 115, 108, 111, 116]) [a, b] = Nm.l_ind_gen_slot C a b := by unfold Fd; rw [Nm.F_ind_gen_slot hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s0 : St σ}
variable {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level}

theorem Kx.CtG.no {x : Kx V G g0 s} {y : Kx V G g0 s'} {names : List Name} {tv : List Expr} {tbl : List NestCtorNf} {sl : List ClassSlot} {Q : Nat} {Y : Nat → ClassCtor} {N : Nat → Nat × List (Nat × Nat)} (h : x.CtG names tv tbl Ms sl Q Y N) (hQ : Q ≤ 2 ^ 20) (hl : x.Le x.top NoW y) : y.CtG names tv tbl Ms sl Q Y N :=
  h.keep hQ hl (Nat.le_refl _) fun _ _ _ q => q

set_option maxHeartbeats 8000000 in
/-- **`ind_gen_slot`.** -/
theorem Kx.genSlot (x : Kx V G g0 s) {sl : List ClassSlot} (h : x.GnS Ms (motPos sl) ty nP el) {lo : Nat} {p : W} (hq : s.mem 292057776448 = p) (hS : x.SlT lo p sl) (hml : (motPos sl).length = Ms.length) (hB : IhB Ms.length sl)
    {names : List Name} {tv : List Expr} {tbl : List NestCtorNf} {Y : Nat → ClassCtor} {N : Nat → Nat × List (Nat × Nat)} (hG : x.CtG names tv tbl Ms sl (cB Ms Ms.length) Y N) (hQ : cB Ms Ms.length < 2 ^ 20) (h16 : ∀ c, c < Ms.length → ld32 C s.mem (cxN c + 16) = some (nw (cB Ms c)))
    {i d : Nat} (hi : i < sl.length) (hd : d < 2 ^ 28) :
    wp (Nm.l_ind_gen_slot C (nw i) (nw d)) (x.Ret NoW fun w _ y => ∃ E, y.D w E ∧ SlE Ms (motPos sl) ty nP el Y sl i d E) X s := by
  have own : ld64 C s.mem 292057776448 = some p := (x.dm _ _ (by decide)).trans (congrArg some hq)
  have hSo := hS.2.2.2.2 i hi
  have esl : sl[i]? = some sl[i] := List.getElem?_eq_getElem hi
  have eM : ∀ {c} (h : c < Ms.length), Ms.getD c default = Ms[c] := fun {c} h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  dsimp only [Nm.l_ind_gen_slot, Nm.s_ind_gen_slot]
  cases hk : sl[i] with
  | motive k =>
    rw [hk] at hSo
    obtain ⟨s1, -, -, s2, -⟩ := hSo
    have hc : (motPos (sl.take i)).length < Ms.length := by
      rw [← hml]
      have e := motPos_snoc (sl.take i) sl[i]
      have e2 : sl.take i ++ [sl[i]] = sl.take (i + 1) := by rw [List.take_add_one, esl]; rfl
      rw [e2, hk] at e
      have : ∀ j, (motPos (sl.take j)).length ≤ (motPos sl).length := fun j => by
        rw [← motC_eq, ← motC_eq]
        exact motC_take_le sl j
      have h2 := this (i + 1)
      rw [e, List.length_append] at h2
      exact h2
    refine wp_ev own (wp_ev (a := 0) (by exact s1) (wp_ite (fun _ => ?_) fun q => absurd rfl q))
    refine wp_ev own (wp_ev (a := nw (motPos (sl.take i)).length) (by exact s2) (wp_retS ?_))
    rw [Fd_ind_gen_motive_ty G.hctx]
    refine x.call (x.dec.genMotive (h.no x.le_dec) hc (d := d) (by omega)) fun w s1 y y1 ⟨ds, r, y2, y3⟩ => wp_pure ⟨y, y1, _, y3, ?_⟩
    unfold SlE; rw [esl, hk]; dsimp only
    rw [eM hc]; exact ⟨ds, r, y2, rfl⟩
  | minor c K ihs =>
    rw [hk] at hSo
    obtain ⟨s1, s2, ⟨nW, s3, s4⟩, -⟩ := hSo
    have hc := (hB c K ihs (hk ▸ List.getElem_mem hi)).1
    obtain ⟨H, r, -, -⟩ := h.row hc
    have hQ2 := cB_le (Ms := Ms) (c := c + 1) (d := Ms.length) hc (Nat.le_refl _)
    rw [cB_succ hc] at hQ2
    refine wp_ev own (wp_ev (a := 1) (by exact s1) (wp_ite (fun q => absurd q (by decide)) fun _ => ?_))
    refine wp_ev own (wp_ev (a := nw c) (by exact s2) (wp_ev own (wp_ev (a := nW) (by exact s3) (wp_ev (x.dm _ _ (by decide)) (wp_ev (a := nw Ms[c].ctors.length) (by exact r.nc.1) (wp_ev (by exact h16 c hc) (wp_retS (wp_seqS ?_))))))))
    refine wp_count (a := 0) (b := 2) (n := Ms[c].ctors.length) (by omega) (fun j vs s2 => j ≤ Ms[c].ctors.length ∧ vs = [nw j, ccN (cB Ms c + j), nw Ms[c].ctors.length, nW, nw c, nw i, nw d] ∧ (∃ y : Kx V G g0 s2, x.Le x.top NoW y) ∧ ∀ i, i < j → (Y (cB Ms c + i)).cv.name ≠ K)
      (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨x, .refl _⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    rotate_left
    · rintro vs s2 -; exact wp_throw (G.hE _ _)
    rintro j vs s2 hj ⟨-, rfl, ⟨y, y1⟩, y2⟩
    have yd := y1.trans (y.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
    obtain ⟨g1, -, -, g4, -⟩ := (hG.no (by omega) yd) c hc j hj (by omega)
    obtain ⟨nW', n1, n2⟩ := g1.nm
    refine wp_ev (a := nW') (by exact n1) (wp_ite (fun q => ?_) fun q => wp_pure ⟨hj, ?_, ⟨y.dec, yd⟩, fun i' hi' => ?_⟩)
    · have q : nW' = nW := q
      subst q
      show wp (PM.call (Fd C Nm.prog _ [nw c, ccN (cB Ms c + j), nw d]) _ _) _ _ _
      rw [Fd_ind_gen_minor_ty G.hctx]
      have ydd := yd.trans (y.dec.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
      refine y.dec.call (y.dec.dec.genMinor (h.no ydd) hc (by omega) (g1.no (by omega) y.dec.le_dec) g4 hd) fun w s3 z z1 ⟨E, z2, z3⟩ => wp_pure ⟨z, yd.trans z1 yd.top, E, z2, ?_⟩
      unfold SlE; rw [esl, hk]; dsimp only
      rw [eM hc]
      exact ⟨j, hj, (y.dec.nm_iff n2 (yd.nm s4)).1 rfl, y2, z3⟩
    · show [nw j + 1, ccN (cB Ms c + j) + 32, _, _, _, _, _] = _
      have e1 : nw j + 1 = nw (j + 1) := by rw [← nwA]; rfl
      have e2 : ccN (cB Ms c + j) + 32 = ccN (cB Ms c + (j + 1)) := by
        refine BitVec.eq_of_toNat_eq ?_
        have a := ccN_nat (i := cB Ms c + (j + 1)) (by omega) (o := 0) (by decide)
        rw [show ccN (cB Ms c + (j + 1)) + 0 = ccN (cB Ms c + (j + 1)) from BitVec.add_zero _, show (0 : W).toNat = 0 from rfl] at a
        have b := ccN_nat (i := cB Ms c + j) (by omega) (o := 0) (by decide)
        rw [show ccN (cB Ms c + j) + 0 = ccN (cB Ms c + j) from BitVec.add_zero _, show (0 : W).toNat = 0 from rfl] at b
        rw [a, BitVec.toNat_add, b, show (32 : W).toNat = 32 from rfl]; omega
      rw [e1, e2]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
      · exact y2 i' h
      · exact fun e => q ((y.dec.nm_iff n2 (yd.nm s4)).2 e)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.genSlot
