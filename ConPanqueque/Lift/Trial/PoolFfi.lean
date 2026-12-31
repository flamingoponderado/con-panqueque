import ConPanqueque.Lift.Trial.Rk3Main
import ConPanqueque.Lift.Trial.SameRun

/-!
# Trial: the invariant under another process's outside

The invariant of the record loop holds in the same memory with the outside of another process (**`Iv3.ffi`**, **`Rdy.ffi`**), if that one is as asked.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State LvlCmp)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

theorem FInv.ffi (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hm : s'.mem = s.mem) (hd : DropOk s'.ffi relName) (hk : KpF s'.ffi) :
    FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s' I fs g l c0 := by
  obtain ⟨m, k, φ⟩ := s
  obtain ⟨m', k', φ'⟩ := s'
  obtain rfl : m' = m := hm
  refine { h with pre := ?_, drop := hd, stat := hk }
  obtain ⟨⟨cells, p1, p2⟩, p3, p4⟩ := h.pre
  refine ⟨⟨cells, ⟨{ p1.evm with hint := hd }, p1.evc, p1.top, p1.wf, p1.cok⟩, p2⟩, p3, ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩, q11⟩, q12⟩, q13⟩ := p4
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, { q9 with instr := hk.free _ (by simp [freeNames, instrName]) }⟩, q10⟩, q11⟩, q12⟩, q13⟩
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s s' : St σ}

theorem Iv3.ffi (h : Iv3 R env g s) (hm : s'.mem = s.mem) (hd : DropOk s'.ffi relName) (hk : KpF s'.ffi) : Iv3 R env g s' := by
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, i1, i2, i3, i4, i5, i6, i7, i8⟩ := h
  exact ⟨slot, B, Rl, nn, S, Lp, ty, b, I, fs, l, c, i1, i2, i3, i4, by rw [hm]; exact i5, by rw [hm]; exact i6, by rw [hm]; exact i7, i8.ffi hm hd hk⟩

theorem Rdy.ffi {f : Nat → Name} {T : Nat → RowD} {nb n : Nat} {Dx : List Declaration} {st : StateD} (h : Rdy R f T nb n Dx st s) (hm : s'.mem = s.mem) (hd : DropOk s'.ffi relName) (hk : KpF s'.ffi) : Rdy R f T nb n Dx st s' :=
  ⟨h.inj, h.iv.ffi hm hd hk, by rw [hm]; exact h.nnm, by rw [hm]; exact h.rows, by rw [hm]; exact h.cnt, h.num, h.dcl⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Iv3.ffi
#print axioms ConPanqueque.Lift.Front.Rdy.ffi
