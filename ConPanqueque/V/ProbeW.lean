import ConPanqueque.V.KW
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel

/-!
# The probe loop through the side keys

`probeWBody` is `probeBody` with its hit test replaced: instead of comparing the row's key count and
then its key words (through the row's key pointer), it compares the two side-key words at `W + 16j`
with the probed key's two words at `vk`, `vk + 8`. Given side keys that agree with the rows
(`hside`, from `KW`), the test is `rows[i] = a`, the generic probe's, so `probeWLoop_spec` gives the
same answer as `probeLoop_spec` (the model's `probeR`).
-/

namespace ConPanqueque.V

/-- The side array's base, a local the probe reads. -/
def lKw := ofString "ckw"

def kwAddr : ExpHOL 64 := .op .add [vv lKw, .shift .lsl (vv lJ) (.const 4)]

/-- Both side-key words equal the probed key's. -/
def kwTest : ExpHOL 64 :=
  .op .and [.cmp .equal (.load .one kwAddr) (.load .one (vv lK)),
    .cmp .equal (.load .one (.op .add [kwAddr, .const 8])) (.load .one (.op .add [vv lK, .const 8]))]

def probeWBody : ProgHOL 64 :=
  .ite (.cmp .equal (vv lC) (.const 0)) (.assign .local lG (.const 0))
   (.seq (.assign .local lV (.load .one (.op .add [vv lS, .shift .lsl (vv lJ) (.const 3)])))
    (.ite (.cmp .equal (vv lV) (.const 0)) (.assign .local lG (.const 0))
     (.ite kwTest (.seq (.assign .local lRes (vv lV)) (.assign .local lG (.const 0))) nextP)))

def probeWLoop : ProgHOL 64 := .while (vv lG) probeWBody

section
variable {σ : Type} {α : Type} [DecidableEq α]

theorem eval_kwAddr (s : PanSemStateFiniteExact 64 σ) (W : BitVec 64) (j : Nat)
    (hw : s.locals.lookup lKw = some (.val (.word W)))
    (hJ : s.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j)))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) kwAddr =
      some (.val (.word (W + BitVec.ofNat 64 (16 * j)))) := by
  simp [kwAddr, vv, evalHOLExact, evalListHOLExact, hw, hJ, wordOpHOL, wordOp, valueIsWord, valueWord, wordShiftHOL]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem eval_add8 (s : PanSemStateFiniteExact 64 σ) (e : ExpHOL 64) (a : BitVec 64)
    (he : @evalHOLExact 64 σ _ s.toExact (fun x => Classical.propDecidable (s.memaddrs x)) e = some (.val (.word a))) :
    @evalHOLExact 64 σ _ s.toExact (fun x => Classical.propDecidable (s.memaddrs x)) (.op .add [e, .const 8]) =
      some (.val (.word (a + 8))) := by
  simp [evalHOLExact, evalListHOLExact, he, wordOpHOL, wordOp, valueIsWord, valueWord]

/-- The hit test's value: nonzero exactly when the side key at `j` is the probed key. -/
theorem eval_kwTest (s : PanSemStateFiniteExact 64 σ) (W K : BitVec 64) (j : Nat) (k0 k1 a0 a1 : BitVec 64)
    (hw : s.locals.lookup lKw = some (.val (.word W)))
    (hJ : s.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))))
    (hk : s.locals.lookup lK = some (.val (.word K)))
    (d0 : s.memaddrs (W + BitVec.ofNat 64 (16 * j))) (d1 : s.memaddrs (W + BitVec.ofNat 64 (16 * j) + 8))
    (m0 : s.memory (W + BitVec.ofNat 64 (16 * j)) = .word k0) (m1 : s.memory (W + BitVec.ofNat 64 (16 * j) + 8) = .word k1)
    (e0 : s.memaddrs K) (e1 : s.memaddrs (K + 8)) (n0 : s.memory K = .word a0) (n1 : s.memory (K + 8) = .word a1) :
    ∃ x, @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) kwTest = some (.val (.word x)) ∧
      (x ≠ 0 ↔ (k0 = a0 ∧ k1 = a1)) := by
  have hA := eval_kwAddr s W j hw hJ
  have l0 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (.load .one kwAddr) =
      some (.val (.word k0)) := by rw [eval_load_word s _ _ hA d0, m0]
  have l1 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a))
      (.load .one (.op .add [kwAddr, .const 8])) = some (.val (.word k1)) := by
    rw [eval_load_word s _ _ (eval_add8 s _ _ hA) d1, m1]
  have hK := eval_vv s lK _ hk
  have r0 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (.load .one (vv lK)) =
      some (.val (.word a0)) := by rw [eval_load_word s _ _ hK e0, n0]
  have r1 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a))
      (.load .one (.op .add [vv lK, .const 8])) = some (.val (.word a1)) := by
    rw [eval_load_word s _ _ (eval_add8 s _ _ hK) e1, n1]
  refine ⟨_, eval_andV s _ _ _ _ (ConsLoop.eval_cmp_of s .equal _ _ _ _ l0 r0) (ConsLoop.eval_cmp_of s .equal _ _ _ _ l1 r1), ?_⟩
  by_cases c0 : k0 = a0 <;> by_cases c1 : k1 = a1 <;>
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, c0, c1]

end

section
variable {σ : Type} {α : Type} [DecidableEq α]

/-- The side keys agree with the rows: a slot naming row `i` has row `i`'s two key words at `W + 16j`. -/
def SideOK (t0 : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (rows : List α) (slots : List Nat)
    (n : Nat) (W : BitVec 64) : Prop :=
  ∀ j i, j < n → slots[j]? = some (i + 1) → ∃ k0 k1, t0.memaddrs (W + BitVec.ofNat 64 (16 * j)) ∧
    t0.memaddrs (W + BitVec.ofNat 64 (16 * j) + 8) ∧ t0.memory (W + BitVec.ofNat 64 (16 * j)) = .word k0 ∧
    t0.memory (W + BitVec.ofNat 64 (16 * j) + 8) = .word k1 ∧ ∀ hi : i < rows.length, enc rows[i] = [k0, k1]

theorem probeW_step (t0 : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (rows : List α)
    (slots : List Nat) (n b : Nat) (S R K W : BitVec 64) (a : α) (ans : PR) (a0 a1 : BitVec 64)
    (hn : n = 2 ^ b) (hb : b ≤ 60) (hmem : VMem t0 enc rows slots n S R)
    (hKa : enc a = [a0, a1]) (kd0 : t0.memaddrs K) (kd1 : t0.memaddrs (K + 8))
    (km0 : t0.memory K = .word a0) (km1 : t0.memory (K + 8) = .word a1)
    (hwl : t0.locals.lookup lKw = some (.val (.word W))) (hside : SideOK t0 enc rows slots n W)
    (hnamed : ∀ (j i : Nat), slots[j]? = some (i + 1) → i < rows.length) (hinj : ∀ x y, enc x = enc y → x = y)
    (u : PanSemStateFiniteExact 64 σ) (hI : LInv t0 enc rows slots n S R K a ans u)
    (hgo : u.locals.lookup lG = some (.val (.word 1))) :
    Stop (evaluateHOLFiniteState (decClockHOLFinite u) probeWBody).1 ∨
      ((evaluateHOLFiniteState (decClockHOLFinite u) probeWBody).1 = none ∧
        LInv t0 enc rows slots n S R K a ans (evaluateHOLFiniteState (decClockHOLFinite u) probeWBody).2) := by
  obtain ⟨hB, f, j, hj, hlC, hlJ, hlV, br⟩ := hI
  obtain ⟨_, hlRes, hprobe, hfn⟩ := br.resolve_right (fun ⟨hlG0, _⟩ => by rw [hgo] at hlG0; cases hlG0)
  have hn60 : n ≤ 2 ^ 60 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  let v := decClockHOLFinite u
  have hBv : Base t0 v n S R K (enc a).length := base_dec hB
  unfold probeWBody
  rw [ite_word v _ _ _ _ (eval_eq0 v lC f (by omega) hlC)]
  by_cases hf0 : f = 0
  · subst hf0
    simp only [bw, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    rw [ConsLoop.assign_local v lG (.const 0) 0 1 (by simp [evalHOLExact]) hgo]
    have hans : ans = .full := by rw [← hprobe]; rfl
    obtain ⟨w, hlV⟩ := hlV
    refine Or.inr ⟨rfl, base_set hBv _ (by decide) _, 0, j, hj, by lk [v]; exact hlC, by lk [v]; exact hlJ,
      ⟨w, by lk [v]; exact hlV⟩, Or.inr ⟨by lk, by lk [v]; rw [hlRes, hans]; rfl,
        fun jj e => (by rw [hans] at e; cases e), ⟨fun _ => rfl, fun _ => hans⟩⟩⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp only [bw, show ¬ (f' + 1 = 0) from by omega, ↓reduceIte, ne_eq, not_true_eq_false]
  obtain ⟨vs, hvs, hvs60, hsd, hsm⟩ := hmem.slot j hj
  have hsaddr := eval_slotAddr v S j (by omega) hB.s hlJ
  have hload : @evalHOLExact 64 σ _ v.toExact (fun a => Classical.propDecidable (v.memaddrs a))
      (.load .one (.op .add [vv lS, .shift .lsl (vv lJ) (.const 3)])) = some (.val (.word (BitVec.ofNat 64 vs))) := by
    rw [eval_load_word v _ _ hsaddr (by show u.memaddrs _; rw [hB.addrs]; exact hsd)]
    show some (ValueHOL.val (u.memory _)) = _; rw [hB.mem, hsm]
  obtain ⟨w0, hlV⟩ := hlV
  rw [seq_normal _ (ConsLoop.assign_local v lV _ _ w0 hload hlV)]
  let v1 := setVarHOLFinite lV (.val (.word (BitVec.ofNat 64 vs))) v
  have hB1 : Base t0 v1 n S R K (enc a).length := base_set hBv _ (by decide) _
  have hv1V : v1.locals.lookup lV = some (.val (.word (BitVec.ofNat 64 vs))) := lookup_setVar_same _ _ _
  rw [ite_word v1 _ _ _ _ (eval_eq0 v1 lV vs (by omega) hv1V)]
  by_cases hv0 : vs = 0
  · subst hv0
    simp only [bw, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    rw [ConsLoop.assign_local v1 lG (.const 0) 0 1 (by simp [evalHOLExact]) (by lk [v1, v]; exact hgo)]
    have hans : ans = .empty j := by rw [← hprobe]; simp [probeR, hvs]
    refine Or.inr ⟨rfl, base_set hB1 _ (by decide) _, f' + 1, j, hj, by lk [v1, v]; exact hlC,
      by lk [v1, v]; exact hlJ, ⟨BitVec.ofNat 64 0, by lk [v1]⟩, Or.inr ⟨by lk, by lk [v1, v]; rw [hlRes, hans]; rfl,
        fun jj e => (by rw [hans] at e; cases e; rfl), ⟨fun e => (by rw [hans] at e; cases e), fun e => by omega⟩⟩⟩
  obtain ⟨i, rfl⟩ : ∃ i, vs = i + 1 := ⟨vs - 1, by omega⟩
  simp only [bw, show ¬ (i + 1 = 0) from by omega, ↓reduceIte, ne_eq, not_true_eq_false]
  have hi := hnamed j i hvs
  obtain ⟨k0, k1, sd0, sd1, sm0, sm1, senc⟩ := hside j i hj hvs
  have hW1 : v1.locals.lookup lKw = some (.val (.word W)) := by
    rw [hB1.fr lKw (by decide)]; exact hwl
  have hJ1 : v1.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))) := by lk [v1, v]; exact hlJ
  have hm1 : v1.memory = t0.memory := hB1.mem
  have hd1 : v1.memaddrs = t0.memaddrs := hB1.addrs
  obtain ⟨x, hx, hxiff⟩ := eval_kwTest v1 W K j k0 k1 a0 a1 hW1 hJ1 hB1.k (by rw [hd1]; exact sd0) (by rw [hd1]; exact sd1)
    (by rw [hm1]; exact sm0) (by rw [hm1]; exact sm1) (by rw [hd1]; exact kd0) (by rw [hd1]; exact kd1)
    (by rw [hm1]; exact km0) (by rw [hm1]; exact km1)
  have hiff : (k0 = a0 ∧ k1 = a1) ↔ rows[i] = a := by
    constructor
    · rintro ⟨e0, e1⟩; apply hinj; rw [senc hi, hKa, e0, e1]
    · intro e; have := senc hi; rw [e, hKa] at this; simp at this; exact ⟨this.1.symm, this.2.symm⟩
  rw [ite_word v1 _ _ _ _ hx]
  have hnext : rows[i] ≠ a → probeR rows slots n a (f' + 1) j = probeR rows slots n a f' ((j + 1) % n) := by
    intro hne; have : rows[i]? ≠ some a := by simp [hi]; exact hne
    simp [probeR, hvs, this]
  by_cases he : rows[i] = a
  · have hx0 : x ≠ 0 := hxiff.mpr (hiff.mpr he)
    simp only [hx0, ne_eq, not_false_eq_true, ↓reduceIte]
    have hans : ans = .hit i := by rw [← hprobe]; simp [probeR, hvs, hi, he]
    rw [seq_normal _ (ConsLoop.assign_local v1 lRes (vv lV) (BitVec.ofNat 64 (i + 1)) 0 (eval_vv v1 lV _ hv1V)
      (by lk [v1, v]; exact hlRes))]
    rw [ConsLoop.assign_local _ lG (.const 0) 0 1 (by simp [evalHOLExact]) (by lk [v1, v]; exact hgo)]
    exact Or.inr ⟨rfl, base_set (base_set hB1 _ (by decide) _) _ (by decide) _, f' + 1, j, hj,
      by lk [v1, v]; exact hlC, by lk [v1, v]; exact hlJ, ⟨BitVec.ofNat 64 (i + 1), by lk [v1]⟩,
      Or.inr ⟨by lk, by lk; rw [hans]; rfl,
        fun jj e => (by rw [hans] at e; cases e), ⟨fun e => (by rw [hans] at e; cases e), fun e => by omega⟩⟩⟩
  · have hx0 : ¬ x ≠ 0 := fun h => he (hiff.mp (hxiff.mp h))
    simp only [hx0, ↓reduceIte]
    obtain ⟨u', e, hu'⟩ := adv t0 enc rows slots n b S R K a ans hn hb v1 hB1 f' j hj (by lk [v1, v]; exact hlC)
      hJ1 ⟨_, hv1V⟩ (by lk [v1, v]; exact hgo) (by lk [v1, v]; exact hlRes) (by rw [← hnext he]; exact hprobe) hfn
    rw [e]; exact Or.inr ⟨rfl, hu'⟩

theorem probeWLoop_spec (t0 : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (rows : List α)
    (slots : List Nat) (n b : Nat) (S R K W : BitVec 64) (a : α) (ans : PR) (a0 a1 : BitVec 64)
    (hn : n = 2 ^ b) (hb : b ≤ 60) (hmem : VMem t0 enc rows slots n S R)
    (hKa : enc a = [a0, a1]) (kd0 : t0.memaddrs K) (kd1 : t0.memaddrs (K + 8))
    (km0 : t0.memory K = .word a0) (km1 : t0.memory (K + 8) = .word a1)
    (hwl : t0.locals.lookup lKw = some (.val (.word W))) (hside : SideOK t0 enc rows slots n W)
    (hnamed : ∀ (j i : Nat), slots[j]? = some (i + 1) → i < rows.length) (hinj : ∀ x y, enc x = enc y → x = y)
    (u0 : PanSemStateFiniteExact 64 σ) (hI : LInv t0 enc rows slots n S R K a ans u0) :
    Stop (evaluateHOLFiniteState u0 probeWLoop).1 ∨ ((evaluateHOLFiniteState u0 probeWLoop).1 = none ∧
      LInv t0 enc rows slots n S R K a ans (evaluateHOLFiniteState u0 probeWLoop).2 ∧
      (evaluateHOLFiniteState u0 probeWLoop).2.locals.lookup lG = some (.val (.word 0))) := by
  have := while_stop (vv lG) probeWBody (LInv t0 enc rows slots n S R K a ans)
    (fun u => LInv t0 enc rows slots n S R K a ans u ∧ u.locals.lookup lG = some (.val (.word 0)))
    (fun u hu => by
      obtain ⟨_, f, j, _, _, _, _, br⟩ := id hu
      rcases br with ⟨hgo, _⟩ | ⟨hg0, _⟩
      · exact ⟨1, by simp [evalHOLFinite, vv, evalHOLExact, hgo], fun h => absurd h (by decide),
          fun _ _ => probeW_step t0 enc rows slots n b S R K W a ans a0 a1 hn hb hmem hKa kd0 kd1 km0 km1 hwl hside
            hnamed hinj u hu hgo⟩
      · exact ⟨0, by simp [evalHOLFinite, vv, evalHOLExact, hg0], fun _ => ⟨hu, hg0⟩, fun h => absurd rfl h⟩)
    u0 hI
  rcases this with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3⟩

end

end ConPanqueque.V
