import ConPanqueque.Lift.Trial.CkC

/-!
# Trial: the block is read, for the block check

**`Kx.rdBlk`**: after `ind_read_block` all that `ind_check_block` asks for (`Kx.Rdy`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat}

/-- The names of the types' and the constructors' rows stay where the rows do. -/
theorem NmB.lt {x : Kx V G g0 s} (h : NmB C s.mem G.nnm B) (ht : x.Tab pl B) (h0 : 0 < B.tys.length) {k : Nat} {Z S : W → Prop} {y : Kx V G g0 s'} (hl : x.Lt k Z S y) (hS : ∀ b, S b → ¬ StA pl b) : NmB C s'.mem G.nnm B := by
  have hnt := ht.ntl
  have hnc := ht.ncl
  have rd : ∀ b, StA pl b → ld32 C s'.mem b = ld32 C s.mem b := fun b hb => hl.hw b hb.num.1 hb.num.2.1 fun q => hS b q hb
  have aT : ∀ {i} (o : W) (o' : Nat), o.toNat = o' → (o' = 0 ∨ o' = 4 ∨ o' = 16 ∨ o' = 20 ∨ o' = 40) → i < B.tys.length → StA pl (rwT i + o) := fun {i} o o' e ho hi =>
    .inl ⟨i, o', by omega, ho, by rw [(row_num (T := 292058824704) (i := i) (o := o) (.inl rfl) (by omega) (fun _ => by omega) (by omega)).1, e]; rfl⟩
  have aC : ∀ {i}, i < B.cts.length → StA pl (rwC i + 0) := fun {i} hi =>
    .inr (.inr (.inl ⟨i, 0, by omega, .inl ⟨by omega, rfl⟩, (row_num (T := 292066164736) (i := i) (o := 0) (.inr (.inr rfl)) (by omega) (fun q => absurd rfl q) (by decide)).1⟩))
  have elp : (B.tys[0]'h0).lps = B.lps := by unfold BlE.lps; rw [BlE.tv0 h0]; rfl
  refine ⟨fun i hi w hw => h.ty i hi w ((rd _ (aT 0 0 rfl (.inl rfl) hi)).symm.trans hw), fun i hi w hw => h.ct i hi w ((rd _ (aC hi)).symm.trans hw), fun o ho j hj w hw => ?_⟩
  have ho := (rd _ (aT 16 16 rfl (by omega) h0)).symm.trans ho
  refine h.lp o ho j hj w ((rd _ ?_).symm.trans hw)
  obtain ⟨o', n, l1, -, k, rfl, -, l3, -⟩ := (ht.ty 0 h0).lp
  obtain rfl : o = nw k := Option.some.inj (ho.symm.trans l1)
  rw [elp] at l3
  have := ht.pll
  rw [pl_add (o := k) (j := j) (by omega)]
  exact .inr (.inr (.inr (.inr ⟨k + j, by omega, by omega, pl_at (by omega)⟩)))

/-- **The block is read**: what `ind_check_block` asks for. -/
structure Kx.Rdy (x : Kx V G g0 s) (pl : Nat) (B : BlE) (ns : List Nat) (iw : W) : Prop where
  ph : x.Phb pl B ns
  mn : x.Nma (s.mem 292057776272) B.names
  im : x.Im (memF B.names)
  xt : x.Xt B iw
  rd : readBlock B.np B.block = .ok (B.shp ns)
  nr0 : 0 < B.rcs.length

theorem Kx.rdBlk (x : Kx V G g0 s) (hT : x.Tab pl B) (him : x.Im fun _ _ => 0) (hP : s.mem 292057776160 = nw pl) (hC : x.CtL B) (hS : x.S0) (hW : x.Wc) (hN : NmB C s.mem G.nnm B) {iw : W} (hX : x.Xt B iw) :
    wp (Nm.l_ind_read_block C) (fun _ s' => ∃ (y : Kx V G g0 s') (ns : List Nat), x.Le 0 CkZ y ∧ y.Rdy pl B ns iw) X s := by
  refine (x.rdBlock hT him hP hC).imp ?_ fun _ _ _ q => q
  rintro _ s1 ⟨y, ns, l1, h⟩
  have zn : ∀ q, RdZ q → FsZ q := fun q hq => by
    rcases hq with (rfl | hq) | (rfl | rfl | rfl | rfl) | (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · right; decide
    · exact .inl hq
    all_goals (right; decide)
  have sn : ∀ b, RdS B pl b → ¬ StA pl b := fun b hb => RdS.sta hT.ntl hT.nrl hT.ncl hb
  have s0 : y.S0 := l1.le.s0 (fun q => q.elim (fun q => by
    rcases zn _ q with k | k
    · have := ownIm k; revert this; decide
    · revert k; decide) fun q => absurd q (by unfold TbA; decide)) hS
  refine ⟨y, ns, l1.le.mono (Nat.zero_le _) fun q hq => hq.elim (fun q1 => (zn q q1).ck) fun q1 => by right; unfold TbA at q1; omega, h.phb s0 (l1.le.wc hW) (hN.lt hT h.nt0 l1 sn), h.mn, h.im, ?_, h.rd, h.nr0⟩
  refine hX.move hT l1 (fun q hq => ⟨(zn q hq).xt.1, (zn q hq).xt.2.1⟩) fun b hb => ⟨sn b hb, ?_⟩
  rintro ⟨i, hi, e⟩
  have := hT.nrl; have := hT.ntl; have := hT.ncl
  rcases hb with ⟨j, hj, e'⟩ | ⟨j, hj, e'⟩ | ⟨j, hj, e'⟩ | (⟨j, hj, e'⟩ | ⟨j, hj, e'⟩) | hb
  · omega
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨o, -, -, e'⟩ := hb
    omega
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.rdBlk
