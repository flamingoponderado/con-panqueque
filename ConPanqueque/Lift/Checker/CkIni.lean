import ConPanqueque.Lift.Checker.BkHy
import ConPanqueque.Lift.Checker.BkKt
import ConPanqueque.Lift.Checker.BkRd
import ConPanqueque.Lift.Checker.BkIn
import ConPanqueque.Lift.Checker.AllPut

/-!
# the start of `ind_check_block`

The functions that the block check calls, **`Kx.Shp.phb`** (what `ind_read_block` leaves is what the phases ask for), and **`Kx.Xt`**: the facts that no phase
uses before the recursors, with how they stay.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_block_is_rec (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 105, 115, 95, 114, 101, 99]) [] = Nm.l_ind_block_is_rec C := by unfold Fd; rw [Nm.F_ind_block_is_rec hctx]; rfl
theorem Fd_ind_block_inds (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 105, 110, 100, 115]) [] = Nm.l_ind_block_inds C := by unfold Fd; rw [Nm.F_ind_block_inds hctx]; rfl
theorem Fd_ind_block_ctors (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 99, 116, 111, 114, 115]) [a] = Nm.l_ind_block_ctors C a := by unfold Fd; rw [Nm.F_ind_block_ctors hctx]; rfl
theorem Fd_ind_nest_ctx (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 110, 101, 115, 116, 95, 99, 116, 120]) [] = Nm.l_ind_nest_ctx C := by unfold Fd; rw [Nm.F_ind_nest_ctx hctx]; rfl
theorem Fd_ind_block_classes (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 99, 108, 97, 115, 115, 101, 115]) [] = Nm.l_ind_block_classes C := by unfold Fd; rw [Nm.F_ind_block_classes hctx]; rfl
theorem Fd_ind_block_positivity (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 112, 111, 115, 105, 116, 105, 118, 105, 116, 121]) [] = Nm.l_ind_block_positivity C := by unfold Fd; rw [Nm.F_ind_block_positivity hctx]; rfl
theorem Fd_ind_class_seeds (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 108, 97, 115, 115, 95, 115, 101, 101, 100, 115]) [] = Nm.l_ind_class_seeds C := by unfold Fd; rw [Nm.F_ind_class_seeds hctx]; rfl
theorem Fd_ind_flags_check (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 102, 108, 97, 103, 115, 95, 99, 104, 101, 99, 107]) [] = Nm.l_ind_flags_check C := by unfold Fd; rw [Nm.F_ind_flags_check hctx]; rfl
theorem Fd_ind_block_idx_sorts (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 98, 108, 111, 99, 107, 95, 105, 100, 120, 95, 115, 111, 114, 116, 115]) [] = Nm.l_ind_block_idx_sorts C := by unfold Fd; rw [Nm.F_ind_block_idx_sorts hctx]; rfl
theorem Fd_ind_gen_rec_check (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 103, 101, 110, 95, 114, 101, 99, 95, 99, 104, 101, 99, 107]) [] = Nm.l_ind_gen_rec_check C := by unfold Fd; rw [Nm.F_ind_gen_rec_check hctx]; rfl
theorem Fd_ind_stream_recs (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 115, 116, 114, 101, 97, 109, 95, 114, 101, 99, 115]) [] = Nm.l_ind_stream_recs C := by unfold Fd; rw [Nm.F_ind_stream_recs hctx]; rfl
theorem Fd_ind_prep (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 112, 114, 101, 112]) [] = Nm.l_ind_prep C := by unfold Fd; rw [Nm.F_ind_prep hctx]; rfl
theorem Fd_ind_check_block (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 104, 101, 99, 107, 95, 98, 108, 111, 99, 107]) [] = Nm.l_ind_check_block C := by unfold Fd; rw [Nm.F_ind_check_block hctx]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat}

/-- **The block read** is what the phases ask for. -/
theorem Kx.Shp.phb {x : Kx V G g0 s} (h : x.Shp pl B ns) (hS : x.S0) (hW : x.Wc) (hN : NmB C s.mem G.nnm B) : x.Phb pl B ns :=
  { tab := h.tab, nt0 := h.nt0, eT := h.eT, eC := h.eC, eN := h.eN, nb := hN, lps := h.lps, tg := h.tg, ix := h.ix, il := fun i hi => (h.cnt.2 i hi).2
    mb := h.gp.mb, of := h.gp.of, ln := h.gp.ln, pg := h.gp.el, al := h.gp.al, na := h.gp.na, bd := h.gp.bd, elm := h.elm, s0 := hS, wc := hW }

/-- **What waits**: the recursors' level parameter lists, the names of their rows, the name table, the map of the `all` lists, and the block's `is_rec`. -/
structure Kx.Xt (x : Kx V G g0 s) (B : BlE) (iw : W) : Prop where
  n60 : x.NmC 292059873280 60 B.rcs.length fun r => (B.rcs.map (·.lps)).getD r []
  rn : NmRc C s.mem G.nnm B
  nt : x.Nt
  al : AlsR C s.mem x.Q.fs.atoms.name G.env
  ir : s.mem 292057776248 = iw

theorem IaW.pst {q : W} (h : IaW q) : Pst q ∧ ¬ TbA q := by
  rcases h with h | rfl | h
  · have := ownIa h; unfold Pst TbA; omega
  · unfold Pst TbA; decide
  · unfold Pst TbA; omega

/-- The names of the recursors' rows stay where the rows do. -/
theorem NmRc.lt {x : Kx V G g0 s} (h : NmRc C s.mem G.nnm B) (ht : x.Tab pl B) {k : Nat} {Z S : W → Prop} {y : Kx V G g0 s'} (hl : x.Lt k Z S y) (hS : ∀ b, S b → ¬ StA pl b) : NmRc C s'.mem G.nnm B := by
  have hnr := ht.nrl
  have row : ∀ {r} (o : W), r < B.rcs.length → o.toNat ≤ 48 → o.toNat % 4 = 0 → ld32 C s'.mem (rwR r + o) = ld32 C s.mem (rwR r + o) := fun {r} o hr ho h4 => by
    have e : (rwR r + o).toNat = 292059873280 + 64 * r + o.toNat := rw_at (T := 292059873280) (i := r) (by decide) (by omega) (by omega)
    exact hl.hw _ (by omega) (by unfold TbA; omega) fun q => hS _ q (.inr (.inl ⟨r, o.toNat, by omega, ⟨ho, h4⟩, e⟩))
  refine ⟨fun r hr w hw => h.nm r hr w ((row 0 hr (by decide) (by decide)).symm.trans hw), fun r hr o ho j hj w hw => ?_⟩
  have ho := (row 24 hr (by decide) (by decide)).symm.trans ho
  refine h.lp r hr o ho j hj w ((hl.hw _ ?_ ?_ fun q => hS _ q ?_).symm.trans hw) <;>
  · obtain ⟨o', n, l1, -, k, rfl, l2, l3, -⟩ := (ht.rc r hr).lp
    obtain rfl : o = nw k := Option.some.inj (ho.symm.trans l1)
    have := ht.pll
    have eR : B.rcD r = B.rcs[r] := by show B.rcs.getD r _ = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
    rw [eR] at hj
    have e := pl_at (o := k + j) (by omega)
    rw [pl_add (o := k) (j := j) (by omega)]
    first | omega | (unfold TbA; omega) | exact .inr (.inr (.inr (.inr ⟨k + j, by omega, by omega, e⟩)))

/-- **It stays.** -/
theorem Kx.Xt.move {x : Kx V G g0 s} {iw : W} (h : x.Xt B iw) (ht : x.Tab pl B) {k : Nat} {Z S : W → Prop} {y : Kx V G g0 s'} (hl : x.Lt k Z S y) (hZ : ∀ q, Z q → ¬ IaW q ∧ q ≠ 292057776248)
    (hS : ∀ b, S b → ¬ StA pl b ∧ ¬ Col 292059873280 60 B.rcs.length b) : y.Xt B iw where
  n60 := h.n60.move hl (.inr (.inl rfl)) (by have := ht.nrl; omega) (fun _ => ht.nrl) (by decide) fun i hi q => (hS _ q).2 ⟨i, hi, rw_at (T := 292059873280) (i := i) (o := 60) (by decide) (by have := ht.nrl; omega) (by decide)⟩
  rn := h.rn.lt ht hl fun b q => (hS b q).1
  nt := hl.le.nt h.nt
  al := by rw [hl.le.q.name]; exact h.al.move G.hA fun q hq => hl.cel hq.pst.1 hq.pst.2 fun z => (hZ q z).1 hq
  ir := (hl.cel (by unfold Pst; decide) (by unfold TbA; decide) fun z => (hZ _ z).2 rfl).trans h.ir

theorem Kx.Xt.le {x : Kx V G g0 s} {iw : W} (h : x.Xt B iw) (ht : x.Tab pl B) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hZ : ∀ q, Z q → ¬ IaW q ∧ q ≠ 292057776248 ∧ ¬ TbA q) : y.Xt B iw :=
  h.move ht (hl.lt (S := fun _ => False) fun q hq => (hZ q hq).2.2) (fun q hq => ⟨(hZ q hq).1, (hZ q hq).2.1⟩) fun _ q => q.elim
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Shp.phb
#print axioms ConPanqueque.Lift.Front.Kx.Xt.le
