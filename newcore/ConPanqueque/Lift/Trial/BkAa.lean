import ConPanqueque.Lift.Trial.BkTk
import ConPanqueque.Lift.Trial.BkCc
import ConPanqueque.Lift.Trial.GtSh

/-!
# Trial: names and parameters by their rows

Read by the checks of a block and by the comparison with a pinned block.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem shl_dist (a b : W) : (a + b) <<< (2 : Nat) = a <<< (2 : Nat) + b <<< (2 : Nat) := BitVec.shiftLeft_add_distrib

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Kx.Nj.uniq {x : Kx V G g0 s} {v : W} {n n' : Name} (h : x.Nj v n) (h' : x.Nj v n') : n = n' := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨j', h1', h2', h3'⟩ := h'
  obtain rfl : j = j' := nw_inj (by omega) (by omega) (h1.symm.trans h1')
  exact h3.symm.trans h3'

theorem Kx.Le.nj {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {w : W} {n : Name} (hd : x.Nj w n) : y.Nj w n := by
  obtain ⟨j, h1, h2, h3⟩ := hd
  exact ⟨j, h1, h2, by rw [h.q.name]; exact h3⟩

/-- A parameter. -/
theorem Kx.lvpj (x : Kx V G g0 s) {a : W} {n : Name} (h : x.Nj a n) : wp (Nm.l_lv_mk C 4 a 0) (x.Ret NoW fun w _ y => y.Lv w (.param n)) X s := by
  obtain ⟨k, rfl, hk, rfl⟩ := h
  refine ((Blt.lvparam (Q0 := x.Q) (p := k) hk (x.via (Z := NoW) (L := []) (fun _ h => nomatch h)))).imp (fun w s2 q => ?_) fun _ _ _ h => h
  obtain ⟨y, h1, -, -, -, h5⟩ := x.backQ q (fun _ h => h.elim) fun _ _ _ h => h.1.2
  exact ⟨y, h1 _, h5.2⟩

/-- One name of a list, by the row that has the list. -/
theorem Kx.lpAt (x : Kx V G g0 s) {ps : List Name} {q : W} (hq : x.Nms q ps) {i : Nat} (hi : i < ps.length) : ∃ o v : W, ld32 C s.mem (91268055040 + q <<< (4 : Nat)) = some o ∧ ld32 C s.mem (92341796864 + (o + nw i) <<< (2 : Nat)) = some v ∧ x.Nj v ps[i] := by
  obtain ⟨o, o1, -, -, o4⟩ := x.nmsRow hq
  obtain ⟨v, v1, v2⟩ := o4 i hi
  refine ⟨o, v, o1, ?_, v2⟩
  rw [show 92341796864 + (o + nw i) <<< (2 : Nat) = ad4 (92341796864 + o <<< (2 : Nat)) i by unfold ad4; rw [shl_dist, BitVec.add_assoc]]
  exact v1

end
end ConPanqueque.Lift.Front
