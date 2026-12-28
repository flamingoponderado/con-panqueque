import ConPanqueque.Lift.Trial.BigPow

/-!
# Trial: the operation table

`bg_binop`: the 14 binary operations in the order of `G_P_OPS`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat}

/-- What operation `op` computes (`beq` and `ble` give 0 or 1). -/
def binF (op a b : Nat) : Nat :=
  match op with
  | 0 => a + b
  | 1 => a - b
  | 2 => a * b
  | 3 => a ^ b
  | 4 => if a = b then 1 else 0
  | 5 => if a ≤ b then 1 else 0
  | 6 => a / b
  | 7 => a % b
  | 8 => Nat.gcd a b
  | 9 => a &&& b
  | 10 => a ||| b
  | 11 => a ^^^ b
  | 12 => a * 2 ^ b
  | _ => a / 2 ^ b

/-- **`bg_binop`** -/
theorem bg_binop_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hR : Ref X) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {op : Nat} (ho : op < 14) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) :
    wp (Nm.l_bg_binop C (nw op) x y) (NPost C N off L keep (binF op a b) s) X s := by
  show wp (Nm.s_bg_binop C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_binop]
  have sm : ∀ {p : Prop} [Decidable p] {s' : St σ}, BigC C s'.mem N off L keep → s'.ffi = s.ffi → (∀ q, ¬ SOwn q → s'.mem q = s.mem q) →
      NPost C N off L keep (if p then 1 else 0) s (if p then 1 else 0) s' := fun {p} _ {s'} h1 h2 h3 =>
    ⟨by rw [h2]; exact .refl _, fun q _ q2 => h3 q q2, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h1, by split <;> exact .inl ⟨by decide, rfl⟩⟩
  have go : ∀ {n : Nat} {M : PM σ W}, wp M (NPost C N off L keep n s) X s.dec → wp ((M.call (fun w => PM.pure (SR.retv w)) PM.throw).retS) (NPost C N off L keep n s) X s := fun h =>
    wp_retS (wp_call (h.imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
  have hd : BigC C s.dec.mem N off L keep := h
  have hf' : DropOk s.dec.ffi relName := hf
  have T : ∀ {P : Prop} [Decidable P] {A B : PM σ W} {Q : W → St σ → Prop}, P → wp A Q X s → wp (if P then A else B) Q X s := fun hp h => by rw [ite_eq_left hp]; exact h
  have F : ∀ {P : Prop} [Decidable P] {A B : PM σ W} {Q : W → St σ → Prop}, ¬ P → wp B Q X s → wp (if P then A else B) Q X s := fun hp h => by rw [ite_eq_right hp]; exact h
  match op, ho with
  | 0, _ => exact T (by decide) (T (by decide) (go (bg_add_wp hC hB hD hX hR hd hf' hx hy)))
  | 1, _ => exact T (by decide) (F (by decide) (T (by decide) (go (bg_sub_wp hC hB hD hX hd hf' hx hy))))
  | 2, _ => exact T (by decide) (F (by decide) (F (by decide) (T (by decide) (go (bg_mul_wp hC hB hD hX hR hd hf' hx hy)))))
  | 3, _ => exact T (by decide) (F (by decide) (F (by decide) (F (by decide) (go (bg_pow_wp hC hB hD hX hR hd hf' hx hy)))))
  | 4, _ =>
    refine F (by decide) (T (by decide) (T (by decide) (wp_pure ?_)))
    have : (if x = y then (1 : W) else 0) = if a = b then 1 else 0 := by simp only [hx.eq h hy]
    rw [this]; exact sm h rfl fun _ _ => rfl
  | 5, _ =>
    refine F (by decide) (T (by decide) (F (by decide) (T (by decide) (wp_retS (wp_call ((bg_cmp_wp (s := s.dec) hC hB h hx hy).imp ?_ fun _ _ _ x => wp_throw x))))))
    rintro w s1 ⟨e1, e2, rfl⟩
    have : (if cmpW a b < 2 then (1 : W) else 0) = if a ≤ b then 1 else 0 := by
      rcases Nat.lt_trichotomy a b with c | c | c
      · rw [cmpW_lt c, ite_eq_left (show a ≤ b by omega)]; rfl
      · rw [cmpW_eq c, ite_eq_left (show a ≤ b by omega)]; rfl
      · rw [cmpW_gt c, ite_eq_right (show ¬ a ≤ b by omega)]; rfl
    refine wp_pure ?_
    show NPost C N off L keep _ s (if cmpW a b < 2 then (1 : W) else 0) s1
    rw [this]; exact sm (h.frame hC fun q hq => e2 q fun c => c.out hq) e1 e2
  | 6, _ => exact F (by decide) (T (by decide) (F (by decide) (F (by decide) (T (by decide) (go (bg_divmod_wp hC hB hD hX hd hf' hx hy 0))))))
  | 7, _ => exact F (by decide) (T (by decide) (F (by decide) (F (by decide) (F (by decide) (go (bg_divmod_wp hC hB hD hX hd hf' hx hy 1))))))
  | 8, _ => exact F (by decide) (F (by decide) (T (by decide) (go (bg_gcd_wp hC hB hD hX hd hf' hx hy))))
  | 9, _ => exact F (by decide) (F (by decide) (F (by decide) (F (by decide) (F (by decide) (go (bg_bitop_wp hC hB hD hX hd hf' 0 hx hy))))))
  | 10, _ => exact F (by decide) (F (by decide) (F (by decide) (F (by decide) (F (by decide) (go (bg_bitop_wp hC hB hD hX hd hf' 1 hx hy))))))
  | 11, _ => exact F (by decide) (F (by decide) (F (by decide) (F (by decide) (F (by decide) (go (bg_bitop_wp hC hB hD hX hd hf' 2 hx hy))))))
  | 12, _ => exact F (by decide) (F (by decide) (F (by decide) (T (by decide) (go (bg_shl_wp hC hB hD hX hR hd hf' hx hy)))))
  | 13, _ => exact F (by decide) (F (by decide) (F (by decide) (F (by decide) (T (by decide) (go (bg_shr_wp hC hB hD hX hd hf' hx hy))))))

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_binop_wp
