import ConPanqueque.V.Key
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic

/-!
# The key hash of a two-word key, straight-line

`hashLoop2` computes what `hashLoop` computes when the key has two words (the
app tiers' packed keys): `wh := w0·M + w1`, then `wh := finW wh`, and `wg := 0`.
`hashLoop2_spec` concludes exactly as `hashLoop_spec` (with `wa`, `wn` left at
their start values), so the callers change only in which loop they run.
-/

namespace ConPanqueque.V

def hashLoop2 : ProgHOL 64 :=
  .seq (.assign .local lWh (.load .one (vv lWa)))
  (.seq (.assign .local lWh (.op .add [.panop .mul [vv lWh, .const hM], .load .one (.op .add [vv lWa, .const 8])]))
  (.seq (.assign .local lWh (finE (vv lWh))) (.assign .local lWg (.const 0))))

section
variable {σ : Type}

theorem hashLoop2_spec (t : PanSemStateFiniteExact 64 σ) (A : BitVec 64) (xs : List (BitVec 64))
    (h2 : xs.length = 2) (hA : Words t A xs)
    (la : t.locals.lookup lWa = some (.val (.word A)))
    (ln : t.locals.lookup lWn = some (.val (.word (BitVec.ofNat 64 xs.length))))
    (lh : t.locals.lookup lWh = some (.val (.word 0))) (lg : t.locals.lookup lWg = some (.val (.word 1))) :
    Stop (evaluateHOLFiniteState t hashLoop2).1 ∨ ((evaluateHOLFiniteState t hashLoop2).1 = none ∧
      HI t A xs (evaluateHOLFiniteState t hashLoop2).2 ∧
      (evaluateHOLFiniteState t hashLoop2).2.locals.lookup lWh = some (.val (.word (hashW xs)))) := by
  right
  obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a, b] := by
    match xs, h2 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have e0 := hA 0 (by simp)
  have e1 := hA 1 (by simp)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at e0
  simp only [Nat.mul_one, List.getElem_cons_succ, List.getElem_cons_zero] at e1
  have ha : @evalHOLExact 64 σ _ t.toExact (fun c => Classical.propDecidable (t.memaddrs c))
      (.load .one (vv lWa)) = some (.val (.word a)) := by
    rw [eval_load_word t _ _ (eval_vv t lWa _ la) e0.1, e0.2]
  have hF : hashF [a, b] = a * hM + b := by simp [hashF]
  unfold hashLoop2
  rw [seq_normal _ (ConsLoop.assign_local t lWh _ a _ ha lh)]
  let v0 := setVarHOLFinite lWh (.val (.word a)) t
  have lh0 : v0.locals.lookup lWh = some (.val (.word a)) := by lk [v0]
  have la0 : v0.locals.lookup lWa = some (.val (.word A)) := by lk [v0]; exact la
  have hb0 : @evalHOLExact 64 σ _ v0.toExact (fun c => Classical.propDecidable (v0.memaddrs c))
      (.load .one (.op .add [vv lWa, .const 8])) = some (.val (.word b)) := by
    rw [eval_load_word v0 _ _ (eval_add_c v0 lWa A 8 la0) e1.1]; exact congrArg (fun m => some (ValueHOL.val m)) e1.2
  rw [seq_normal _ (ConsLoop.assign_local v0 lWh _ (a * hM + b) _ (eval_muladd v0 lWh _ a hM b lh0 hb0) lh0)]
  let v1 := setVarHOLFinite lWh (.val (.word (a * hM + b))) v0
  have lh1 : v1.locals.lookup lWh = some (.val (.word (a * hM + b))) := by lk [v1]
  rw [seq_normal _ (ConsLoop.assign_local v1 lWh _ (hashW [a, b]) _
    (by rw [hashW, hF]; exact eval_fin v1 lWh _ lh1) lh1)]
  let v2 := setVarHOLFinite lWh (.val (.word (hashW [a, b]))) v1
  have lg2 : v2.locals.lookup lWg = some (.val (.word 1)) := by lk [v2, v1, v0]; exact lg
  rw [ConsLoop.assign_local v2 lWg (.const 0) 0 1 (by simp [evalHOLExact]) lg2]
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun y a1 a2 a3 a4 => by lk [v2, v1, v0], 0, Nat.zero_le _,
    by simpa using (show _ from by lk [v2, v1, v0]; exact la), by lk [v2, v1, v0]; exact ln,
    Or.inr ⟨by lk [v2, v1, v0], by lk [v2, v1, v0]⟩⟩, by lk [v2, v1, v0]⟩

end

end ConPanqueque.V
