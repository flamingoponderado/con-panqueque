import ConPanqueque.Lift.Trial.PoolRun

/-!
# Trial: what an accepted run means, for one process

**`main_sound`**: a process that is told of every position that it is its own, and that may not go on if it has stopped reading, gives the code `0` only for a sound input, and never goes wrong.  (`pool_sound`, in PoolRun, is the theorem for a pool.)
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Model ConLeche.SetModel SetTheory
open NM NM.L2

universe w
variable {V : Type w} [SetTheory V] {σ : Type}

/-- **The program is sound**: from a blank memory with the two texts it does not go wrong and ends in no exception, it gives at most one verdict, and that one is "accepted" only for a sound input. -/
theorem main_sound {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hS : Start.DomS C) {s : St σ} {l pl : List UInt8} (hm : InMem s.mem l pl) (hf : FfiOk s.ffi) {N : W} (h1 : AnsOk (fun _ => 1) N s.ffi claimN)
    {PA : W → W → Prop} (hag : TwoOk PA s.ffi agreeN) (hsp : TwoOk (fun _ f => f = 0 ∨ f = 1) s.ffi spawnN) :
    vwp s.ffi (Sound V l) (Nm.l_main C) (fun _ s' => Vd s.ffi (Sound V l) s'.ffi) s := by
  let X : MlS → W → St σ → Prop := fun i _ _ => i = nm [69, 114, 114]
  have hp := wp_eqn (prep_wp (X := X) (s := s.dec.dec) hctx hA hS (fun _ _ => rfl) (fun _ => rfl) hm hf)
  refine main_of hctx hA ?_
  by_cases hn : ∃ a t, (Nm.l_prep C : PM σ W) s.dec.dec = .ret a t
  · obtain ⟨a, t0, e0⟩ := hn
    obtain ⟨R, f, T, n, Dx, st, l1, k0, k00, hhd, hpa, hl1, hc, hR⟩ : Prd (C := C) (X := X) l t0 := by
      unfold wp at hp; rw [e0] at hp; exact hp.1.1
    refine (run_one (V := V) (X := X) (s := s.dec) hctx hA hS (fun _ _ => rfl) hm hf hR hc (fun a' t' e => ?_) h1 hag hsp fun _ _ _ _ c => absurd c (by decide)).imp (fun _ _ ⟨⟨_, v, hv, hF⟩, i, _, _, b3, b4, b5⟩ => ?_) fun _ _ _ x => x
    · rw [e0] at e; cases e; rfl
    · rcases b3 with e | ⟨-, c⟩
      · have z : t0.mem 68719484776 = 0 := Classical.byContradiction fun c => by
          rcases (ann_flag (hv.imp id (·.1)) rfl).2.1 c with h | h <;> rcases hF with q | q <;> rw [h] at q <;> exact absurd q (by decide)
        obtain rfl := hl1 z
        exact ⟨st, _, (parse_hd hhd _).trans (by rw [← hpa]; unfold parseLines; rfl), b5 e, NM.L2.good_isModel b4, all_good b4⟩
      · exact absurd (show (1 : BitVec 8) = 2 from c) (by decide)
  · dsimp only [Nm.l_run, Nm.s_run]
    rw [Fd_prep hctx]
    exact wp_retS (wp_seqS (wp_call (hp.imp (fun a t ⟨_, e⟩ => absurd ⟨a, t, e⟩ hn) fun _ _ _ x => wp_throw x)))
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.main_sound
