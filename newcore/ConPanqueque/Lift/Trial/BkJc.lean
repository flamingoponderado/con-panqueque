import ConPanqueque.Lift.Trial.BkJb

/-!
# Trial: the memory of the recursor stage

The stage writes its own cells and tables (`RsZ`) and marks in the small map (tags other than 1 and 8): the state of the block stays (**`Kx.Pvs.rs`**), and so do the classes (**`Kx.ClT.rs`**) and the walk's table (**`Kx.Wks.rs`**).
**`Kx.NfI`**: a class's entries, as the list of their places in the walk's table.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The cells and the tables of the recursor stage. -/
def RsZ (q : W) : Prop := QsW q ∨ (292057776496 ≤ q.toNat ∧ q.toNat < 292057776528) ∨ q = 292057776552 ∨ (293668388864 ≤ q.toNat ∧ q.toNat < 293936824320)

/-- Those, and the small map. -/
def RsI (q : W) : Prop := RsZ q ∨ ImW q

theorem RsZ.num {q : W} (h : RsZ q) : 292057776496 ≤ q.toNat ∧ (q.toNat < 292057776696 ∨ 293668388864 ≤ q.toNat) ∧ q.toNat < 293936824320 ∧ (q.toNat < 292057776528 ∨ q.toNat = 292057776552 ∨ q.toNat = 292057776688 ∨ 293668388864 ≤ q.toNat) := by
  rcases h with h | h | h | h
  · obtain rfl : q = _ := h; decide
  · omega
  · subst h; decide
  · omega

theorem RsI.num {q : W} (h : RsI q) : (68719482560 ≤ q.toNat ∧ q.toNat < 68719482624) ∨ (227098492928 ≤ q.toNat ∧ q.toNat < 227232710656) ∨ (292057776496 ≤ q.toNat ∧ q.toNat < 292057776528) ∨ q.toNat = 292057776552 ∨ q.toNat = 292057776688 ∨ (293668388864 ≤ q.toNat ∧ q.toNat < 293936824320) := by
  rcases h with h | h
  · have := h.num; omega
  · have := ownIm h; omega

theorem RsI.sep {q : W} (h : RsI q) : (¬ PhC q ∧ ¬ TbA q ∧ ¬ MpC q) ∧ ¬ NcZ q ∧ ¬ IaW q ∧ ¬ (292057776128 ≤ q.toNat ∧ q.toNat < 292057776384) ∧ q ≠ 292057776672 ∧ q ≠ 292057776680 := by
  have n := h.num
  refine ⟨⟨fun k => ?_, fun k => ?_, fun k => ?_⟩, fun k => ?_, fun k => ?_, fun k => by omega, fun k => ?_, fun k => ?_⟩
  · unfold PhC TbC LpZ ElZ TlC at k
    rcases k with (k | k | k | k | k) | (k | k | k | k) | (k | k | k) | (k | k) | k | k | k <;> (subst k; revert n; decide)
  · unfold TbA at k; omega
  · unfold MpC MpA at k
    rcases k with (k | k) | k | k <;> (subst k; revert n; decide)
  · unfold NcZ at k
    rcases k with k | k | k | k <;> (subst k; revert n; decide)
  · rcases k with k | k | k
    · have := ownIa k; omega
    · subst k; revert n; decide
    · omega
  · subst k; revert n; decide
  · subst k; revert n; decide

theorem RsI.cls {q : W} (h : RsI q) : ¬ ClsZ q ∧ q ≠ 292057776472 := by
  have n := h.num
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rcases k with k | k | k | k | k <;> (subst k; revert n; decide)
  · subst k; revert n; decide

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F F' : Name → Nat → W} {cv tv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat} {s0 : Level}

/-- **The state of the block, with new marks.** -/
theorem Kx.Phw.reF {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Phw pl B ns F cv p cap es b) (hl : x.Le x.top RsI y) (hi : y.Im F') (f1 : ∀ n, F' n 1 = F n 1) (f8 : ∀ n, F' n 8 = F n 8) : y.Phw pl B ns F' cv p cap es b := by
  have hnt := h.ph.tab.ntl
  have lt : x.Lt x.top RsI (fun _ => False) y := hl.lt fun q z => z.sep.1.2.1
  have c : ∀ q, Pst q → (q = 292057776672 ∨ q = 292057776680 ∨ LpZ q) → s'.mem q = s.mem q := fun q q1 q2 => hl.ps q q1 fun z => by
    rcases q2 with q2 | q2 | q2
    · exact z.sep.1.2.2 (.inr (.inl q2))
    · exact z.sep.1.2.2 (.inr (.inr q2))
    · exact z.sep.1.1 (.inr (.inl q2))
  refine ⟨h.ph.moveG lt (fun q z k => z.sep.1.1 k.ph) (fun _ q => q.elim) h.ph.cvl (fun i hi => ?_) hi (fun n => (f1 n).trans (h.ph.f1 n)) (fun n => (f8 n).trans (h.ph.f8 n))
      (h.ph.tl.move lt.le h.ph.tl.pl.2.2 fun a ha k => ha.elim (fun z => z.sep.1.1 (.inr (.inr (.inr (.inl k))))) fun ha => (PhC.ntb (.inr (.inr (.inr (.inl k))))).2.1 ha),
    h.mp.move (lt.lw (Nat.le_refl _)) (fun q q1 q2 => hl.ar q q1 (by have := h.mp.tb; have := h.mp.bt; omega)) fun q z k => z.sep.1.2.2 (.inl k), fun q => ⟨?_, ?_⟩⟩
  · have hi' : i < B.tys.length := h.ph.cvl ▸ hi
    obtain ⟨w, w1, w2⟩ := h.ph.cv i hi
    have n := row_num (T := 292058824704) (i := i) (o := 8) (.inl rfl) (by omega) (fun _ => by omega) (by decide)
    exact ⟨w, (lt.hw _ (n.2.1 (by decide)) n.2.2 fun q => q.elim).trans w1, hl.den w2⟩
  · exact (c _ (by unfold Pst; decide) (.inl rfl)).trans ((h.ql q).1.trans (c _ (by unfold Pst; decide) (.inr (.inr (.inr (.inr (.inl rfl)))))).symm)
  · exact (c _ (by unfold Pst; decide) (.inr (.inl rfl))).trans ((h.ql q).2.trans (c _ (by unfold Pst; decide) (.inr (.inr (.inr (.inr (.inr rfl)))))).symm)

theorem Kx.Pvs.rs {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Pvs pl B ns F cv tv p cap es b s0) (hl : x.Le x.top RsI y) (hi : y.Im F') (f1 : ∀ n, F' n 1 = F n 1) (f8 : ∀ n, F' n 8 = F n 8) : y.Pvs pl B ns F' cv tv p cap es b s0 := by
  have c1 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776384 → s'.mem q = s.mem q := fun q hq => hl.ps q (by unfold Pst; omega) fun z => z.sep.2.2.2.1 hq
  have c2 : s'.mem 292057776672 = s.mem 292057776672 := hl.ps _ (by unfold Pst; decide) fun z => z.sep.2.2.2.2.1 rfl
  have c3 : s'.mem 292057776680 = s.mem 292057776680 := hl.ps _ (by unfold Pst; decide) fun z => z.sep.2.2.2.2.2 rfl
  refine ⟨h.ph.reF hl hi f1 f8, h.nc.move h.ph.mp.b8 ((hl.lt (S := NoW) fun q z => z.sep.1.2.1).lw (Nat.le_refl _)) fun q z => z.sep.2.1, ?_, ?_, hl.als (fun q z => z.sep.2.2.1) h.al, (c1 _ (by decide)).trans h.ip⟩
  · unfold QlK; rw [c2, c3, c1 _ (by decide), c1 _ (by decide)]; exact h.ql
  · rw [c1 _ (by decide)]; exact hl.lv h.st

/-- Without new marks. -/
theorem Kx.Pvs.rz {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Pvs pl B ns F cv tv p cap es b s0) (hl : x.Le x.top RsZ y) : y.Pvs pl B ns F cv tv p cap es b s0 :=
  h.rs (hl.mono (Nat.le_refl _) fun _ => .inl) (hl.im h.ph.ph.im fun q z i => by have := z.num; have := ownIm i; omega) (fun _ => rfl) fun _ => rfl

theorem Kx.ClT.rs {x : Kx V G g0 s} {y : Kx V G g0 s'} {env : Env} {k b : Nat} {tv : List Expr} {sl0 sl : List ClassSlot} {cls : List Nat} {Ms : List TargetMajor} (h : x.ClT env k b tv sl0 sl cls Ms) (hl : x.Le x.top RsI y) : y.ClT env k b tv sl0 sl cls Ms :=
  h.keep hl (fun _q a z => z.cls.1 a) fun z => z.cls.2 rfl

theorem Kx.Wks.rs {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) (hl : x.Le x.top RsI y) : y.Wks H st l t :=
  h.move hl (Nat.le_refl _) fun q z => by
    rcases z with z | z
    · by_cases c : q = 292057776688
      · exact .inr (.inl c)
      by_cases c2 : 293265735680 ≤ q.toNat
      · exact .inr (.inr c2)
      · refine .inl fun k => ?_
        have := z.num
        rcases k with k | k | k | k | k | k
        · exact c k
        · omega
        · subst k; revert this; decide
        · subst k; revert this; decide
        · omega
        · omega
    · refine .inl fun k => ?_
      have := ownIm z
      rcases k with k | k | k | k | k | k
      · subst k; revert this; decide
      · omega
      · subst k; revert this; decide
      · subst k; revert this; decide
      · omega
      · omega

/-! ### The classes' entries -/

/-- The places in the walk's table of a class's entries. -/
def nfIx (tv : List Expr) (tbl : List NestCtorNf) (M : TargetMajor) (n : Nat) : List Nat := (List.range n).filter fun i => nfE tv M (tbl.getD i default)

theorem nfIx_succ (tv : List Expr) (tbl : List NestCtorNf) (M : TargetMajor) (n : Nat) : nfIx tv tbl M (n + 1) = nfIx tv tbl M n ++ if nfE tv M (tbl.getD n default) = true then [n] else [] := by
  unfold nfIx
  rw [List.range_succ, List.filter_append, List.filter_cons]; rfl

theorem nfIx_lt {tv : List Expr} {tbl : List NestCtorNf} {M : TargetMajor} {n : Nat} : ∀ i ∈ nfIx tv tbl M n, i < n := fun _i h => List.mem_range.1 (List.mem_filter.1 h).1

theorem nfIx_len {tv : List Expr} {tbl : List NestCtorNf} {M : TargetMajor} {n : Nat} : (nfIx tv tbl M n).length ≤ n := by
  have := (List.filter_sublist (p := fun i => nfE tv M (tbl.getD i default)) (l := List.range n)).length_le
  rwa [List.length_range] at this

theorem range_getD {α : Type} [Inhabited α] : ∀ l : List α, (List.range l.length).map (fun i => l.getD i default) = l := fun l => by
  refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

theorem nfIx_eq (tv : List Expr) (tbl : List NestCtorNf) (M : TargetMajor) : tbl.filter (nfE tv M) = (nfIx tv tbl M tbl.length).map fun i => tbl.getD i default := by
  conv => lhs; rw [← range_getD tbl, List.filter_map]
  rfl

/-- The row of a class among the stage's results. -/
abbrev cxN (c : Nat) : W := 293668388864 + nw c <<< (5 : Nat)

theorem cxN_nat {c : Nat} (hc : c < 2 ^ 20) {o : W} (ho : o.toNat < 32) : (cxN c + o).toNat = 293668388864 + 32 * c + o.toNat := by
  have : (nw c <<< (5 : Nat) : W).toNat = 32 * c := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have e : (293668388864 : W).toNat = 293668388864 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, this]; omega

/-- **The entries of a class**, as places in the walk's table. -/
def Kx.NfI (x : Kx V G g0 s) (c : Nat) (ix : List Nat) : Prop := ld32 C s.mem (cxN c) = some (nw ix.length) ∧ ix.length ≤ 2 ^ 20 ∧ x.Wa (s.mem (cxN c + 8)) ix.length fun j => nw (ix.getD j 0)

/-- A class's row stays while no cell of it is written. -/
theorem Kx.NfI.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {c : Nat} {ix : List Nat} (h : x.NfI c ix) (hc : c < 2 ^ 20) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q : W, 293668388864 + 32 * c ≤ q.toNat → q.toNat < 293668388864 + 32 * c + 16 → ¬ Z q) : y.NfI c ix := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 := cxN_nat hc (o := 0) (by decide)
  have e8 := cxN_nat hc (o := 8) (by decide)
  have a0 := align8_toNat (cxN c)
  rw [show cxN c + 0 = cxN c from BitVec.add_zero _] at e0
  have z0 : (0 : W).toNat = 0 := rfl
  have z8 : (8 : W).toNat = 8 := rfl
  have m8 : s'.mem (cxN c + 8) = s.mem (cxN c + 8) := hl.ps _ (by unfold Pst; omega) (hZ _ (by omega) (by omega))
  refine ⟨(ld32_congr (by omega) (hl.ps _ (by unfold Pst; omega) (hZ _ (by omega) (by omega)))).trans h1, h2, ?_⟩
  rw [m8]; exact hl.wa h3 hk

end
end ConPanqueque.Lift.Front
