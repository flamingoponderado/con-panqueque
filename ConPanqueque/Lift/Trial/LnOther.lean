import ConPanqueque.Lift.Trial.LnLine

/-!
# Trial: the last of the dispatchers

**`fe_other_wp`**: `fe_other` passes on the lines of the constants, the variables, the levels and the bytes, ends at the end of the text, and leaves the rest to `fe_record`.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

theorem pass {m : PM σ W} {Q : W → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (h : wp m Q X s.dec) : wp ((m.call (fun w => PM.pure (SR.retv w)) PM.throw).retS) Q X s :=
  wp_retS (wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x))

theorem fe_other_wp {C : Ctx} (hA : DomAll C) {X : MlS → W → St σ → Prop} {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {Q : W → St σ → Prop} {s : St σ}
    (hconst : wp (Fd C Nm.prog (nm [102, 101, 95, 99, 111, 110, 115, 116]) [p]) Q X s.dec)
    (hbvar : At (Bt s.mem p) [123, 34, 98, 118, 97, 114, 34, 58] 8 → wp (Fd C Nm.prog (nm [102, 101, 95, 98, 118, 97, 114]) [p]) Q X s.dec)
    (hlevel : At (Bt s.mem p) [123, 34, 105, 108, 34, 58] 6 → wp (Fd C Nm.prog (nm [102, 101, 95, 108, 101, 118, 101, 108]) [p]) Q X s.dec)
    (hend : p = s.mem 68719483480 → Q 0 s)
    (hbytes : p ≠ s.mem 68719483480 → wp (Fd C Nm.prog (nm [102, 101, 95, 98, 121, 116, 101, 115]) [p]) Q X s.dec)
    (hrec : p ≠ s.mem 68719483480 → wp (Fd C Nm.prog (nm [102, 101, 95, 114, 101, 99, 111, 114, 100]) [p]) (fun w s' => (s'.mem 68719484776 ≠ 0 → Q 0 s') ∧ (s'.mem 68719484776 = 0 → wp (Nd.goLine C w) Q X s'.dec)) X s.dec) :
    wp (Nm.l_fe_other C p) Q X s := by
  have q0 : p = p + nw 0 := (BitVec.add_zero p).symm
  have hB := Bt_lt s.mem p
  dsimp only [Nm.l_fe_other, Nm.s_fe_other]
  lds q0
  have hw := hr.win (m := s.mem) q0 0 8 rfl rfl (by omega)
  refine wp_ite (fun _ => pass hconst) fun _ => ?_
  refine wp_ite (fun c => pass (hbvar ((At.nil _).lit (lit8 hB hw c) [123, 34, 98, 118, 97, 114, 34, 58] (by decide) rfl))) fun _ => ?_
  refine wp_ite (fun c => pass (hlevel ((At.nil _).lit (litk hB hw 6 (by decide) (by decide) c) [123, 34, 105, 108, 34, 58] (by decide) rfl))) fun _ => ?_
  refine wp_ev (glb hA s.mem 68719483480 (by decide) (by decide) (by decide)) (wp_ite (fun c => wp_pure (hend c)) fun c => ?_)
  refine wp_ite (fun _ => pass (hbytes c)) fun _ => ?_
  refine wp_retS (wp_call ((hrec c).imp (fun w s' ⟨h1, h2⟩ => ?_) fun _ _ _ x => wp_throw x))
  refine wp_ev (glb hA s'.mem 68719484776 (by decide) (by decide) (by decide)) (wp_ite (fun c => wp_pure (h1 c)) fun c => ?_)
  exact wp_popS (wp_call ((h2 (Decidable.not_not.mp c)).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x))

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_other_wp
