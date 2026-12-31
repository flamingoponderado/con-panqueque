import ConPanqueque.Lift.Wp

/-!
# the numbers of a stream

An export numbers its names, levels and expressions, and need not give the numbers in order.  The program keeps a table with an entry for every number (0: not taken) and a counter that is above every number taken.  **`nxN`**: the counter after a line; **`nxI`**: the entries, when the numbers that were passed over are set to 0.
-/

namespace ConPanqueque.Lift

/-- The counter after a line with the number `n`. -/
def nxN (N n : Nat) : Nat := if n < N then N else n + 1

/-- The entries after a line with the number `n`, whose entry is `j`. -/
def nxI (N : Nat) (ix : Nat → Nat) (n j : Nat) : Nat → Nat := fun i => if i = n then j else if N ≤ i ∧ i < n then 0 else ix i

theorem nxN_le {N n : Nat} : N ≤ nxN N n ∧ n < nxN N n := by unfold nxN; split <;> omega

theorem nxN_lt {N n L : Nat} (h : N ≤ L) (h' : n < L) : nxN N n ≤ L := by unfold nxN; split <;> omega

/-- The counter below or at a line's number. -/
theorem nxN_of {N n : Nat} (h : n ≤ N) : nxN N n = if n = N then N + 1 else N := by unfold nxN; split <;> split <;> omega

/-- The step in two parts: first the counter comes to `n`, then the number is taken. -/
theorem nxN_two {N n : Nat} : nxN (if n < N then N else n) n = nxN N n := by unfold nxN; split <;> simp_all

end ConPanqueque.Lift
