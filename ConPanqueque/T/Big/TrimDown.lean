import ConPanqueque.T.Big.Add
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# Trimming a result block from the top limb down

The big operations write `N` result limbs and then find the canonical length. A forward scan reads every limb;
`trimDown` starts at the top limb and steps down while the limb is zero, so it reads only the zero limbs above
the length and one more. Then `trimRet` stores the length in the block's first cell and returns the block.
-/

namespace ConPanqueque.T.Big.TrimDown

open ConPanqueque.T ConPanqueque.T.Big
open ConPanqueque.V.Enc

/-- `L := top; Q := 1; while Q { if L = 0 then Q := 0 else { U := [O + 8L]; if U = 0 then L := L - 1 else Q := 0 } }`. -/
def trimLoop (L Q U O : MlS) : ProgHOL 64 :=
  .while (vv Q)
    (.ite (.cmp .equal (vv L) (.const 0)) (.assign .local Q (.const 0))
      (.seq (.assign .local U (.load .one (.op .add [vv O, .shift .lsl (vv L) (.const 3)])))
        (.ite (.cmp .equal (vv U) (.const 0)) (.assign .local L (.op .sub [vv L, .const 1]))
          (.assign .local Q (.const 0)))))

def trimRet (L Q U O : MlS) (top : ExpHOL 64) : ProgHOL 64 :=
  .seq (.assign .local L top) (.seq (.assign .local Q (.const 1)) (.seq (trimLoop L Q U O)
    (.seq (.store (vv O) (vv L)) (.return (vv O)))))

section
variable {σ : Type}

theorem step_ifW {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64}
    {Q : PState σ → Prop} (e : ExpHOL 64) (w : BitVec 64) (he : sev Γ e = some w)
    (h1 : w ≠ 0 → Step (Inv C s Γ M D) c1 Q) (h2 : w = 0 → Step (Inv C s Γ M D) c2 Q) :
    Step (Inv C s Γ M D) (.ite e c1 c2) Q := by
  intro t ht
  rw [ite_word t e c1 c2 w (inv_ev ht he)]
  by_cases hw : w ≠ 0
  · rw [ite_eq_left hw]; exact h1 hw t ht
  · rw [ite_eq_right hw]; exact h2 (by simpa using hw) t ht

theorem eqz_word (d : Nat) (hd : d < B) :
    (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal (BitVec.ofNat 64 d) 0 then (1 : BitVec 64) else 0) ≠ 0 ↔
      d = 0 := by
  by_cases h : d = 0
  · subst h; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · have : BitVec.ofNat 64 d ≠ 0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; rw [Nat.mod_eq_of_lt hd] at this; exact h this
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, h]; exact this

theorem cell_shl (C : Ctx) (od k : Nat) (hk : 8 * k < 2 ^ 64) :
    cellA C od + (BitVec.ofNat 64 k <<< (3 : Nat)) = cellA C (od + k) := by
  have e : BitVec.ofNat 64 k <<< (3 : Nat) = BitVec.ofNat 64 (8 * k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]; omega
  rw [e]; unfold cellA; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

/-- A number below `B ^ N` has no digit at or above its length. -/
theorem digit_hi (n j : Nat) (hj : (limbs n).length ≤ j) : n / B ^ j % B = 0 := by
  have h := (limbs_length_lt_iff n j).mp hj
  rw [Nat.div_eq_of_lt h]; rfl

/-- The top digit of a nonzero number is not zero. -/
theorem digit_top (n : Nat) (h0 : 0 < (limbs n).length) : n / B ^ ((limbs n).length - 1) % B ≠ 0 := by
  have h1 := (limbs_length_lt_iff n (limbs n).length).mp (Nat.le_refl _)
  have h2 : ¬ (limbs n).length ≤ (limbs n).length - 1 := by omega
  rw [limbs_length_lt_iff] at h2
  generalize hk : (limbs n).length - 1 = k at h2
  have e : (limbs n).length = k + 1 := by omega
  rw [e, Nat.pow_succ] at h1
  have hq : n / B ^ k < B := Nat.div_lt_of_lt_mul h1
  have hp : 1 ≤ n / B ^ k := (Nat.le_div_iff_mul_le (pow_pos' k)).mpr (by omega)
  rw [Nat.mod_eq_of_lt hq]; omega

theorem get_kill_ne (Γ : Env) (U y : MlS) (hy : y ≠ U) : (Γ.kill [U]).get y = Γ.get y := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    obtain ⟨z, v⟩ := p
    by_cases hz : z = U
    · subst hz; simp [Env.kill, List.filter, hy] at ih ⊢; exact ih
    · simp [Env.kill, List.filter, hz] at ih ⊢; rw [ih]

theorem get_kill_self (Γ : Env) (U : MlS) : (Γ.kill [U]).get U = none := by
  cases h : (Γ.kill [U]).get U with
  | none => rfl
  | some w => exact absurd (Env.get_kill Γ [U] U w h).1 (by simp)

/-- The trim, the length stored, the block returned: `PostH` for `n` from its `N` digits at `od + 1`. -/
theorem trim_ret {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS} (L Q U O : MlS) (top : ExpHOL 64)
    (Bf : List (BitVec 64)) (n N od : Nat)
    (hpre : C.H <+: Bf) (hod : C.H.length ≤ od) (hlen : od + 1 + N ≤ Bf.length)
    (hW : ∀ k, k < N → Bf[od + 1 + k]? = some (BitVec.ofNat 64 (n / B ^ k % B)))
    (hn : n < B ^ N) (hN : N < 2 ^ 60)
    (hL : L ∈ D) (hQ : Q ∈ D) (hU : U ∈ D) (hLQ : L ≠ Q) (hLU : L ≠ U) (hQU : Q ≠ U)
    (hOL : O ≠ L) (hOQ : O ≠ Q) (hOU : O ≠ U)
    (hO : Γ.get O = some (cellA C od)) (htop : sev Γ top = some (BitVec.ofNat 64 N)) :
    SpecR (Inv (σ := σ) (ctxH C Bf) s Γ [] D) (trimRet L Q U O top) s (pure n : AM Nat) (PostH C s) := by
  have hle : (limbs n).length ≤ N := (limbs_length_lt_iff n N).mpr hn
  generalize hlen' : (limbs n).length = len at hle
  unfold trimRet
  refine specR_assignI L top (BitVec.ofNat 64 N) hL htop ?_
  -- the loop's scratch word `U` out of the environment
  refine specR_envWeak (Γb := (L, BitVec.ofNat 64 N) :: Γ.kill [U]) (fun z v hz => ?_) ?_
  · simp only [Env.get_cons] at hz ⊢
    split
    · simpa [*] using hz
    · rename_i h; simp only [h, ite_false] at hz; exact (Env.get_kill Γ [U] z v hz).2
  have hUn : (Γ.kill [U]).get U = none := get_kill_self Γ U
  have hO' : (Γ.kill [U]).get O = some (cellA C od) := by rw [get_kill_ne Γ U O hOU]; exact hO
  clear hO htop
  generalize Γ.kill [U] = Γ at hUn hO'
  refine specR_assignI Q (.const 1) 1 hQ rfl ?_
  let G : Nat → Env := fun i => if i ≤ N - len then (Q, 1) :: (L, BitVec.ofNat 64 (N - i)) :: Γ
    else (Q, 0) :: (L, BitVec.ofNat 64 len) :: Γ
  have hG0 : G 0 = (Q, 1) :: (L, BitVec.ofNat 64 N) :: Γ := by simp [G]
  rw [← hG0]
  refine specR_forI (σ := σ) (D := D) (M := []) _ _ _ (N - len + 1) (fun _ => ctxH C Bf) G
    (fun i hi => ⟨if i ≤ N - len then 1 else 0, by simp only [G]; split <;> simp [Env.get], by split <;> simp <;> omega⟩)
    (fun i hi => ?_) ?_
  · -- one step down
    have hi' : i ≤ N - len := by omega
    have gi : G i = (Q, 1) :: (L, BitVec.ofNat 64 (N - i)) :: Γ := by simp [G, hi']
    rw [gi]
    have gL : Env.get ((Q, (1 : BitVec 64)) :: (L, BitVec.ofNat 64 (N - i)) :: Γ) L = some (BitVec.ofNat 64 (N - i)) := by
      simp [Env.get_cons, hLQ]
    refine step_ifW _ (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal (BitVec.ofNat 64 (N - i)) 0 then 1 else 0)
      (by simp [sev, Env.get_cons, hLQ]) (fun hz => ?_) (fun hz => ?_)
    · -- L = 0: done, the number is 0
      have e0 : N - i = 0 := (eqz_word (N - i) (by unfold B; omega)).mp hz
      have hl0 : len = 0 := by omega
      refine step_mono (step_assignI Q (.const 0) 0 hQ rfl) (fun _ h => h)
        (fun t ht => inv_envMono ht (fun z v hz => ?_))
      have g1 : G (i + 1) = (Q, 0) :: (L, BitVec.ofNat 64 len) :: Γ := by simp [G]; omega
      rw [g1] at hz
      simp only [Env.get_cons] at hz ⊢
      by_cases e1 : z = Q
      · simpa [e1] using hz
      by_cases e2 : z = L
      · subst e2; simp [e1] at hz ⊢; rw [← hz, e0, hl0]
      simp [e1, e2] at hz ⊢; exact hz
    · have e0 : N - i ≠ 0 := fun h => (eqz_word (N - i) (by unfold B; omega)).mpr h hz
      have hj : od + 1 + (N - i - 1) = od + (N - i) := by omega
      have hcell : (ctxH C Bf).H[od + (N - i)]? = some (BitVec.ofNat 64 (n / B ^ (N - i - 1) % B)) := by
        show Bf[_]? = _; rw [← hj]; exact hW _ (by omega)
      refine step_seq (step_heapLoadI' (C := ctxH C Bf) U _ (od + (N - i)) _ hcell hU
        (by simp [sev, hO', Env.get_cons, hOQ, hOL, hLQ]; exact cell_shl C od (N - i) (by omega))) ?_
      have hd := Nat.mod_lt (n / B ^ (N - i - 1)) Bpos
      have gU : Env.get ((U, BitVec.ofNat 64 (n / B ^ (N - i - 1) % B)) :: (Q, (1 : BitVec 64)) ::
          (L, BitVec.ofNat 64 (N - i)) :: Γ) U = some (BitVec.ofNat 64 (n / B ^ (N - i - 1) % B)) := by
        simp [Env.get_cons]
      refine step_ifW _ (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal
          (BitVec.ofNat 64 (n / B ^ (N - i - 1) % B)) 0 then 1 else 0) (by simp [sev, Env.get_cons]) (fun hz2 => ?_) (fun hz2 => ?_)
      · -- a zero limb: step down
        have hlt : i < N - len := by
          have hz' := (eqz_word _ hd).mp hz2
          rcases Nat.lt_or_ge i (N - len) with h | h
          · exact h
          · exfalso
            have : i = N - len := by omega
            subst this
            have hl : 0 < len := by omega
            have := digit_top n (by omega)
            rw [hlen'] at this
            exact this (by rw [show len - 1 = N - (N - len) - 1 by omega]; exact hz')
        refine step_mono (step_assignI L _ (BitVec.ofNat 64 (N - (i + 1))) hL ?_) (fun _ h => h)
          (fun t ht => inv_envMono ht (fun z v hz => ?_))
        · simp [sev, Env.get_cons, hLU, hLQ]
          rw [show N - (i + 1) = N - i - 1 by omega]
          apply BitVec.eq_of_toNat_eq; simp; omega
        have g1 : G (i + 1) = (Q, 1) :: (L, BitVec.ofNat 64 (N - (i + 1))) :: Γ := by simp [G]; omega
        rw [g1] at hz
        simp only [Env.get_cons] at hz ⊢
        by_cases e2 : z = L
        · simpa [e2, hLQ] using hz
        by_cases e1 : z = Q
        · subst e1; simp [e2, hQU] at hz ⊢; exact hz
        by_cases e3 : z = U
        · subst e3; simp [e1, e2] at hz; rw [hUn] at hz; simp at hz
        simp [e1, e2, e3] at hz ⊢; exact hz
      · -- the top limb: stop
        have hnz : n / B ^ (N - i - 1) % B ≠ 0 := fun h => (eqz_word _ hd).mpr h hz2
        have heq : i = N - len := by
          rcases Nat.lt_or_ge i (N - len) with h | h
          · exfalso; exact hnz (digit_hi n _ (by omega))
          · omega
        refine step_mono (step_assignI Q (.const 0) 0 hQ rfl) (fun _ h => h)
          (fun t ht => inv_envMono ht (fun z v hz => ?_))
        have g1 : G (i + 1) = (Q, 0) :: (L, BitVec.ofNat 64 len) :: Γ := by simp [G]; omega
        rw [g1] at hz
        simp only [Env.get_cons] at hz ⊢
        by_cases e1 : z = Q
        · simpa [e1] using hz
        by_cases e3 : z = U
        · subst e3; simp [e1, Ne.symm hLU] at hz; rw [hUn] at hz; simp at hz
        by_cases e2 : z = L
        · subst e2; simp [e1, e3] at hz ⊢; rw [← hz, heq]; congr 1; omega
        simp [e1, e2, e3] at hz ⊢; exact hz
  · -- store the length, return the block
    have gN : G (N - len + 1) = (Q, 0) :: (L, BitVec.ofNat 64 len) :: Γ := by simp [G]
    rw [gN]
    have hj : od < (ctxH C Bf).H.length := by show od < Bf.length; omega
    refine specR_heapStoreI (ctxOK_H hok _) (vv O) (vv L) od hj (BitVec.ofNat 64 len)
      (by simp [Env.get_cons, hOQ, hOL, hO']; rfl) (by simp [Env.get_cons, hLQ]) ?_
    refine specR_returnI _ (cellA C od) (by simp [Env.get_cons, hOQ, hOL, hO']) (fun t ht => ?_)
    refine ⟨_, od, prefix_set_ge hpre od hod _, rfl, ⟨?_, fun i hi => ?_⟩, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩
    · rw [List.getElem?_set_self (by omega), hlen']
    · rw [List.getElem?_set_ne (by omega), hW i (by omega), limbs_getElem n i hi]

end

end ConPanqueque.T.Big.TrimDown
