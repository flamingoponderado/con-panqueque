import ConPanqueque.Lift.Trial.BkAq
import ConPanqueque.Lift.Trial.BkIr
import ConPanqueque.Lift.Trial.CkRun
import ConPanqueque.Lift.Trial.CkA

/-!
# Trial: the readings of a block

**`Kx.Phb.blockReads`**: `ind_block_reads` passes only a block all whose recursors read.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat}

theorem Fd_ind_rec_reads (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 114, 101, 99, 95, 114, 101, 97, 100, 115]) [a] = Nm.l_ind_rec_reads C a := by unfold Fd; rw [Nm.F_ind_rec_reads hctx]; rfl

/-- A member of a group. -/
theorem BlE.gm_lt {B : BlE} (_h0 : 0 < B.tys.length) {j m : Nat} (h : B.gm j = some m) : m < B.tys.length := by
  unfold BlE.gm at h
  by_cases c : B.tys.length = 1
  · rw [ite_eq_left c] at h; injection h with h; omega
  · rw [ite_eq_right c] at h; exact cm_lt h

/-- The constructors of the shape are in the table. -/
theorem CtIn.of {B : BlE} {cv : List Expr} {s0 : Level} {f : Name → Option ConstantInfo} (h0 : 0 < B.tys.length) (h : ∀ c ∈ blockCtors (ckP B ns cv s0), f c.name = some c) : CtIn B f := fun j i hj hi => by
  have hl := B.gm_lt h0 hi
  have hm : j ∈ B.grp i := by rw [BlE.grp_eq hl]; exact List.mem_filter.2 ⟨List.mem_range.2 hj, by simp [hi]⟩
  exact ⟨_, h _ ((ctL_mem rfl).2 ⟨i, j, hl, hm, rfl⟩)⟩

set_option maxHeartbeats 4000000 in
/-- **`ind_block_reads`.** -/
theorem Kx.Phb.blockReads {x : Kx V G g0 s} (h : x.Phb pl B ns) (him : ∃ F, x.Im F) {f : Name → Option ConstantInfo} (hG : FndG G.env f) (hO : CtIn B f) {P : BlockShape} (hPk : P.k = B.tys.length) :
    wp (Nm.l_ind_block_reads C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top ImW y ∧ (∃ F, y.Im F) ∧ ∀ r (hr : r < B.rcs.length), RrR f P B B.rcs[r]) X s := by
  have hT := h.tab
  have hnt := hT.ntl; have hnc := hT.ncl; have hnr := hT.nrl; have hbd := h.bd
  have dm : ∀ (m : W → W) (a : W), (292057776128 ≤ a.toNat ∧ a.toNat < 292058824704) ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have hgo : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
  have hPhk : ∀ q, ImW q → ¬ PhK q ∧ ¬ TbA q := fun q hq => ⟨ImW.phk hq, fun c => by have := ownIm hq; unfold TbA at c; omega⟩
  dsimp only [Nm.l_ind_block_reads, Nm.s_ind_block_reads]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.al)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some h.na)) (wp_retS ?_))
  refine wp_seqI (fun vs s1 => ∃ y : Kx V G g0 s1, vs = [] ∧ x.Le x.top ImW y ∧ ∃ F, y.Im F) ?_ ?_
  · refine wp_popS (wp_while (fun vs s1 => ∃ (y : Kx V G g0 s1) (k : Nat), vs = [nw k, nw (gpo B.gm B.cts.length B.tys.length), plP pl] ∧ k ≤ gpo B.gm B.cts.length B.tys.length ∧ x.Le x.top ImW y ∧ ∃ F, y.Im F) ?_ ⟨x, 0, rfl, Nat.zero_le _, .refl _, him⟩)
    rintro vs s1 ⟨y, k, rfl, hk, xy, F, hF⟩
    refine ⟨_, rfl, fun q => ⟨y, rfl, xy, F, hF⟩, fun q => ?_⟩
    have hlt : k < gpo B.gm B.cts.length B.tys.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    obtain ⟨i, hi, a, ha, e⟩ := gpo_split hlt
    have hy := h.le (xy.trans (y.le_dec (Z := ImW)) xy.top) hPhk
    have hpg := hy.pg i hi a ha
    have hj : (gpu B.gm B.cts.length i)[a] < B.cts.length := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem ha)).1
    generalize (gpu B.gm B.cts.length i)[a] = j at hpg hj
    refine wp_ev (a := nw j) ?_ ?_
    · show ld32 C s1.mem (plP pl + nw k <<< (2 : Nat)) = _
      rw [pl_add (by omega), e, ← Nat.add_assoc]; exact hpg
    obtain ⟨w, w1, w2, -⟩ := (hy.tab.ct j hj).nm
    refine wp_ev w1 (wp_popS (wp_seqS ?_))
    show wp (PM.call (Nm.l_ind_tput C w (nw 9) (nw j + nw 1)) _ _) _ _ _
    rw [nwA]
    refine wp_call ((y.dec.dec.tput ((y.dec.le_dec (k := 0) (Z := NoW)).im ((y.le_dec (k := 0) (Z := NoW)).im hF noImW) noImW) ((y.dec.le_dec (k := 0) (Z := NoW)).nm w2) (by decide) (by decide) (v := nw (j + 1)) (by rw [nw_toNat (by omega)]; omega)).imp
      (fun _ s2 ⟨z, z1, z2, z3⟩ => wp_pure (wp_pure ⟨z, k + 1, ?_, hlt, ((xy.trans y.le_dec xy.top).trans y.dec.le_dec xy.top).trans (z1 x.top) (Nat.le_refl _), _, z3⟩)) fun _ _ _ q => wp_throw q)
    show [nw k + nw 1, _, _] = _
    rw [nwA]
  rintro vs s1 ⟨x1, rfl, l1, F, hF⟩
  have h1 := h.le l1 hPhk
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h1.tab.nr)) ?_
  refine wp_seqI (fun vs s2 => ∃ y : Kx V G g0 s2, x1.Le x1.top NoW y ∧ ∀ r (hr : r < B.rcs.length), RrR f P B B.rcs[r]) ?_ ?_
  · refine wp_popS (wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (r : Nat), vs = [nw r, nw B.rcs.length] ∧ r ≤ B.rcs.length ∧ x1.Le x1.top NoW y ∧ ∀ r' (hr : r' < B.rcs.length), r' < r → RrR f P B B.rcs[r']) ?_
      ⟨x1, 0, rfl, Nat.zero_le _, .refl _, fun _ _ q => absurd q (Nat.not_lt_zero _)⟩)
    rintro vs s2 ⟨y, r, rfl, hr, xy, hI⟩
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have hge : ¬ r < B.rcs.length := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
      exact ⟨y, xy, fun r' hr' => hI r' hr' (by omega)⟩
    · have hlt : r < B.rcs.length := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
      have xy1 := (xy.trans y.le_dec xy.top).trans (y.dec.le_dec (Z := NoW)) xy.top
      refine wp_seqS ?_
      show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 114, 101, 99, 95, 114, 101, 97, 100, 115]) [nw r]) _ _) _ _ _
      rw [Fd_ind_rec_reads G.hctx]
      refine wp_call (((h1.no xy1).recReads (xy1.im hF noImW) hG hO hlt hPk).imp (fun _ s3 ⟨z, z1, z2⟩ => wp_pure (wp_pure ⟨z, r + 1, ?_, hlt, xy1.trans z1 xy1.top, fun r' hr' hl => ?_⟩)) fun _ _ _ q => wp_throw q)
      · show [nw r + nw 1, _] = _
        rw [nwA]
      · by_cases c : r' < r
        · exact hI r' hr' c
        · obtain rfl : r' = r := by omega
          exact z2
  rintro vs s2 ⟨y, xy, hh⟩
  exact wp_pure ⟨y, l1.trans (xy.mono (Nat.le_refl _) fun _ q => q.elim) l1.top, ⟨F, xy.im hF noImW⟩, hh⟩
end
end ConPanqueque.Lift.Front
