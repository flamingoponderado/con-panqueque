import ConPanqueque.V.Probe
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic

/-!
# Comparing two-word keys, straight-line

`cmpLoop2` compares the two words at `wa` with the two at `wb` without a loop:
`weq := (wa[0] = wb[0]) & (wa[1] = wb[1])`, `wg := 0`. `cmpLoop2_cs`: it meets the
probe's `CmpSpec` whenever the key has two words (the app tiers' packed keys).
-/

namespace ConPanqueque.V

def cmpLoop2 : ProgHOL 64 :=
  .seq (.assign .local lWeq (.op .and [.cmp .equal (.load .one (vv lWa)) (.load .one (vv lWb)),
      .cmp .equal (.load .one (.op .add [vv lWa, .const 8])) (.load .one (.op .add [vv lWb, .const 8]))]))
    (.assign .local lWg (.const 0))

section
variable {σ : Type}

theorem words2 (v : PanSemStateFiniteExact 64 σ) (P : BitVec 64) (x0 x1 : BitVec 64) (w : MlS)
    (hW : Words v P [x0, x1]) (lw : v.locals.lookup w = some (.val (.word P))) :
    @evalHOLExact 64 σ _ v.toExact (fun c => Classical.propDecidable (v.memaddrs c)) (.load .one (vv w)) =
      some (.val (.word x0)) ∧
    @evalHOLExact 64 σ _ v.toExact (fun c => Classical.propDecidable (v.memaddrs c))
      (.load .one (.op .add [vv w, .const 8])) = some (.val (.word x1)) := by
  have e0 := hW 0 (by simp)
  have e1 := hW 1 (by simp)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at e0
  simp only [Nat.mul_one, List.getElem_cons_succ, List.getElem_cons_zero] at e1
  refine ⟨?_, ?_⟩
  · rw [eval_load_word v _ _ (eval_vv v w _ lw) e0.1]; exact congrArg (fun m => some (ValueHOL.val m)) e0.2
  · rw [eval_load_word v _ _ (eval_add_c v w P 8 lw) e1.1]; exact congrArg (fun m => some (ValueHOL.val m)) e1.2

theorem cmpLoop2_cs {α : Type} (enc : α → List (BitVec 64)) (a : α) (h2 : (enc a).length = 2) :
    CmpSpec σ enc a cmpLoop2 := by
  intro v P K xs hle hW1 hW2 la lb ln leq lg
  right
  obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, xs = [x0, x1] := by
    match xs, (show xs.length = 2 by omega) with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  generalize hy : enc a = ys at hW2 ⊢
  obtain ⟨y0, y1, rfl⟩ : ∃ y0 y1, ys = [y0, y1] := by
    match ys, (show ys.length = 2 by rw [← hy]; exact h2) with
    | [y0, y1], _ => exact ⟨y0, y1, rfl⟩
  obtain ⟨ha0, ha1⟩ := words2 v P x0 x1 lWa hW1 la
  obtain ⟨hb0, hb1⟩ := words2 v K y0 y1 lWb hW2 lb
  have hc0 := ConsLoop.eval_cmp_of v .equal _ _ _ _ ha0 hb0
  have hc1 := ConsLoop.eval_cmp_of v .equal _ _ _ _ ha1 hb1
  have hE : @evalHOLExact 64 σ _ v.toExact (fun c => Classical.propDecidable (v.memaddrs c))
      (.op .and [.cmp .equal (.load .one (vv lWa)) (.load .one (vv lWb)),
        .cmp .equal (.load .one (.op .add [vv lWa, .const 8])) (.load .one (.op .add [vv lWb, .const 8]))]) =
      some (.val (.word (bw ([x0, x1] = [y0, y1])))) := by
    rw [evalHOLExact]; simp only [evalListHOLExact, hc0, hc1]
    by_cases e0 : x0 = y0 <;> by_cases e1 : x1 = y1 <;>
      simp [e0, e1, bw, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, wordOpHOL, wordOp, valueIsWord, valueWord]
    all_goals decide
  unfold cmpLoop2
  rw [seq_normal _ (ConsLoop.assign_local v lWeq _ _ 1 hE leq)]
  let v1 := setVarHOLFinite lWeq (.val (.word (bw ([x0, x1] = [y0, y1])))) v
  have lg1 : v1.locals.lookup lWg = some (.val (.word 1)) := by lk [v1]; exact lg
  rw [ConsLoop.assign_local v1 lWg (.const 0) 0 1 (by simp [evalHOLExact]) lg1]
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun y a1 a2 a3 a4 a5 => by lk [v1], 0, Nat.zero_le _,
    by simpa using (show _ from by lk [v1]; exact la), by simpa using (show _ from by lk [v1]; exact lb),
    by lk [v1]; exact ln, rfl, Or.inr ⟨by lk [v1], by lk [v1]⟩⟩, by lk [v1]⟩

end

end ConPanqueque.V
