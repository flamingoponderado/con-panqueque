/-!
# Numbers as lists of 32-bit limbs

The value `val l` of a list of limbs, least significant first, and the pure steps of the digit loops.
-/

namespace ConPanqueque.Lift.Big

def val : List Nat → Nat
  | [] => 0
  | x :: l => x + 2 ^ 32 * val l

/-- All limbs are below 2^32. -/
def Lim (l : List Nat) : Prop := ∀ x ∈ l, x < 2 ^ 32

theorem Lim.append {l l' : List Nat} (h : Lim l) (h' : Lim l') : Lim (l ++ l') := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (h' x)
theorem Lim.one {x : Nat} (h : x < 2 ^ 32) : Lim [x] := fun y hy => by rw [List.mem_singleton.mp hy]; exact h
theorem Lim.take {l : List Nat} (h : Lim l) (j : Nat) : Lim (l.take j) := fun x hx => h x (List.mem_of_mem_take hx)
theorem Lim.drop {l : List Nat} (h : Lim l) (j : Nat) : Lim (l.drop j) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem Lim.get {l : List Nat} (h : Lim l) {j x : Nat} (hx : l[j]? = some x) : x < 2 ^ 32 := h x (List.mem_of_getElem? hx)
theorem Lim.set {l : List Nat} (h : Lim l) (j : Nat) {v : Nat} (hv : v < 2 ^ 32) : Lim (l.set j v) := fun x hx =>
  (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ hv

theorem val_append : ∀ l l' : List Nat, val (l ++ l') = val l + 2 ^ (32 * l.length) * val l'
  | [], l' => by simp [val]
  | x :: l, l' => by
    rw [List.cons_append, val, val, val_append l l', List.length_cons, Nat.mul_add 32, Nat.pow_add, Nat.mul_one, Nat.mul_comm (2 ^ (32 * l.length)) (2 ^ 32),
      Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem val_one (x : Nat) : val [x] = x := by simp [val]

theorem val_snoc (l : List Nat) (x : Nat) : val (l ++ [x]) = val l + 2 ^ (32 * l.length) * x := by rw [val_append, val_one]

theorem val_lt : ∀ {l : List Nat}, Lim l → val l < 2 ^ (32 * l.length)
  | [], _ => by simp [val]
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := val_lt (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [val, List.length_cons, Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.mul_comm (2 ^ (32 * l.length))]
    have := Nat.mul_le_mul_left (2 ^ 32) (Nat.succ_le_of_lt h2)
    rw [Nat.mul_succ] at this; omega

theorem val_take_succ {l : List Nat} {j x : Nat} (hx : l[j]? = some x) : val (l.take (j + 1)) = val (l.take j) + 2 ^ (32 * j) * x := by
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [List.take_add_one, hx]
  show val (l.take j ++ [x]) = _
  rw [val_snoc, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]

theorem val_split (l : List Nat) (j : Nat) (hj : j ≤ l.length) : val l = val (l.take j) + 2 ^ (32 * j) * val (l.drop j) := by
  conv => lhs; rw [← List.take_append_drop j l]
  rw [val_append, List.length_take, Nat.min_eq_left hj]

theorem val_set : ∀ {l : List Nat} {j x : Nat} (v : Nat), l[j]? = some x → val (l.set j v) + 2 ^ (32 * j) * x = val l + 2 ^ (32 * j) * v
  | [], _, _, _, h => nomatch h
  | y :: l, 0, x, v, h => by
    obtain rfl : y = x := by simpa using h
    simp only [List.set_cons_zero, val, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]; omega
  | y :: l, j + 1, x, v, h => by
    have ih := val_set (l := l) (j := j) (x := x) v (by simpa using h)
    simp only [List.set_cons_succ, val]
    rw [Nat.mul_add 32, Nat.pow_add, Nat.mul_one, Nat.mul_comm (2 ^ (32 * j))]
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega

theorem val_zeros : ∀ n, val (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, val, val_zeros n]

/-- Lists of the same length with the same value are equal. -/
theorem val_inj : ∀ {l l' : List Nat}, Lim l → Lim l' → l.length = l'.length → val l = val l' → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h
  | x :: l, y :: l', h, h', hl, e => by
    have h1 := h x List.mem_cons_self
    have h2 := h' y List.mem_cons_self
    simp only [val] at e
    obtain rfl : x = y := by omega
    rw [val_inj (fun z hz => h z (List.mem_cons_of_mem _ hz)) (fun z hz => h' z (List.mem_cons_of_mem _ hz)) (Nat.succ.inj hl) (by omega)]

/-- The top limb is not zero. -/
def Top (l : List Nat) : Prop := l.getLast? ≠ some 0

theorem Top.ge {l : List Nat} (h : Top l) (h0 : 0 < l.length) : 2 ^ (32 * (l.length - 1)) ≤ val l := by
  obtain ⟨a, x, rfl⟩ : ∃ a x, l = a ++ [x] := ⟨l.dropLast, l.getLast (List.length_pos_iff.mp h0), (List.dropLast_concat_getLast _).symm⟩
  have hx : x ≠ 0 := fun e => h (by rw [e]; simp)
  rw [val_snoc, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx)) (Nat.le_add_left _ _)

theorem Top.len {l l' : List Nat} (h : Lim l) (h' : Top l') (hl : l.length < l'.length) : val l < val l' :=
  Nat.lt_of_lt_of_le (val_lt h) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (h'.ge (by omega)))

theorem canon_inj {l l' : List Nat} (h : Lim l) (h' : Lim l') (t : Top l) (t' : Top l') (e : val l = val l') : l = l' := by
  refine val_inj h h' ?_ e
  rcases Nat.lt_trichotomy l.length l'.length with q | q | q
  · exact absurd e (Nat.ne_of_lt (t'.len h q))
  · exact q
  · exact absurd e.symm (Nat.ne_of_lt (t.len h' q))

theorem Top.append {l l' : List Nat} (h : Top l') (h0 : l' ≠ []) : Top (l ++ l') := by
  obtain ⟨a, x, rfl⟩ : ∃ a x, l' = a ++ [x] := ⟨l'.dropLast, l'.getLast h0, (List.dropLast_concat_getLast _).symm⟩
  intro e; apply h; rw [← List.append_assoc] at e; simp only [List.getLast?_concat] at e ⊢; exact e

/-! ### The steps of the digit loops -/

theorem add_step {P o x y c a b : Nat} (h : o + P * c = a + b) :
    (o + P * ((c + x + y) % 2 ^ 32)) + P * 2 ^ 32 * ((c + x + y) / 2 ^ 32) = (a + P * x) + (b + P * y) := by
  have := Nat.div_add_mod (c + x + y) (2 ^ 32)
  have e : P * (c + x + y) = P * (2 ^ 32 * ((c + x + y) / 2 ^ 32) + (c + x + y) % 2 ^ 32) := by rw [this]
  grind
end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.canon_inj
#print axioms ConPanqueque.Lift.Big.add_step
