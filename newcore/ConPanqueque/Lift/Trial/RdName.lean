import ConPanqueque.Lift.Trial.RdLevel
import ConPanqueque.Lift.Trial.NmStep

/-!
# Trial: the name lines in the loop

**`RdI.names`**: `fe_name`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s0 : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL n : Nat} {Q : W → St σ → Prop}

/-- **`fe_name`.** -/
theorem RdI.names (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) (T0 : At (Bt s.mem p) [123, 34, 105, 110, 34, 58] 6) : wp (Nm.l_fe_name C p) Q X s0 := by
  have h0 := h.at hm hf
  obtain ⟨r1, r2, r3, r4⟩ := h.txt.rd R.hA
  obtain ⟨A, e, hM⟩ := h0.nms.mem
  refine name_line_wp R.hctx R.hA R.hP R.hX r1 r2 r3 h.txt.lo r4 h0.txt.z h0.cls (by rw [hm]; exact T0) hM h0.inv.drop h0.nms.w0 fun s' ln r q c nn' K' A' e' ix' hl hq hnew => ?_
  obtain ⟨l', rfl, hT⟩ := h0.txt.line hl
  obtain ⟨st', a1, a2, a3, a4, a5, a6⟩ := name_after h0.inv h0.name h0.nms hl.rc hl.nl hq hnew hn
  have o : ∀ q, ¬ NmV q → s'.mem q = s0.mem q := fun q hq => hnew.fr.same q fun x => hq (.of x)
  have hden : ∀ w e, Den C s0.mem fs.atoms B w e → Den C s'.mem fs.atoms B w e := fun w e hd => Nd.den_mem (fun q q1 q2 => o q (by unfold NmV; omega)) hd
  have hle : StLe st st' := ⟨tab_le h0.nms.st a5.st (Nat.le_succ _) fun i hi => congrArg R.f (ite_eq_right (Nat.ne_of_lt hi)), by rw [a2]; exact fun _ _ h => h, by rw [a3]; exact fun _ _ h => h⟩
  refine hN.go h hn rfl hl.rc hl.nl a1 ⟨slot, B, _, nn, ty, I, fs, NE, NL, a6, h0.name, a5, ?_, ?_, clsT_congr h0.cls fun q q1 q2 => o q (by unfold NmV; omega), hT.congr fun q hq => o q ?_, R.hZ (.refl _) hle hden a4 (fun q hq => o q (by unfold ZW SvW at hq; unfold NmV; omega)) h0.z, fun q hq => (o q (by unfold KpW at hq; unfold NmV; omega)).trans (h0.kw q hq), h0.nl, fun i i1 i2 => (hnew.high i (Nat.lt_of_succ_le i1) i2).trans (h0.hi i (Nat.le_of_succ_le i1) i2), Nat.le_trans h0.le (by show S.nn ≤ (S.add _).nn; unfold Sm.add; dsimp only; split <;> omega), by rw [o _ (by unfold NmV; decide)]; exact h0.rl, fun q q1 q2 => (o q (by have := h0.rl; have := h0.txt.rel.2; have := h0.txt.hi; unfold NmV; omega)).trans (h0.kt q q1 q2), R.hGd _ _ _ _ h0.gd hl.rc hl.nl⟩
  · rw [a3]
    exact h0.ex.congr hden fun q hq => o q (by
      rcases hq with hq | rfl
      · unfold NmV; omega
      · unfold NmV; decide)
  · rw [a2]
    exact h0.lv.congr (.refl _) fun q hq => o q (by
      rcases hq with hq | rfl
      · unfold NmV; omega
      · unfold NmV; decide)
  · rcases hq with hq | rfl | rfl
    · unfold NmV; omega
    · unfold NmV; decide
    · unfold NmV; decide

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.names
