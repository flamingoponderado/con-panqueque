import ConPanqueque.Lift.Trial.BkRw
import ConPanqueque.NM.Blk.Walk

/-!
# Trial: the memo of `rw_go`

`rw_go(op, e, c)` notes its answers in `T_XO` under `e | c << 32 | op << 60`.  In `RwM` the cursor of that
memo is `cur op c = op * 2^28 + c`, so one table holds the notes of several operations.
**`WkΨ F`**: the notes of the operation `op` are answers in the sense of `F op`; other notes say nothing.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The cursor of the memo. -/
def cur (op c : Nat) : Nat := op * 2 ^ 28 + c

/-- The key of the memo, at a node and a cursor. -/
def rkey (e : W) (n : Nat) : W := BitVec.ofNat 64 (2 ^ 32 * n + e.toNat)

theorem rkey_nat {e : W} {n : Nat} (he : e.toNat < 2 ^ 32) (hn : n < 2 ^ 32) : (rkey e n).toNat = 2 ^ 32 * n + e.toNat := by
  unfold rkey; rw [BitVec.toNat_ofNat]; omega

theorem rkeyOk : KeyOk rkey (· < 2 ^ 32) where
  ne := fun h1 h2 hn e => by
    have := congrArg BitVec.toNat e
    rw [rkey_nat h2 hn, show (0 : W).toNat = 0 from rfl] at this; omega
  inj := fun h1 h2 n1 n2 e => by
    have := congrArg BitVec.toNat e
    rw [rkey_nat h1 n1, rkey_nat h2 n2] at this
    exact ⟨BitVec.eq_of_toNat_eq (by omega), by omega⟩

/-- **The key of the program.** -/
theorem rkey_eq {e c op : W} (he : e.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 28) (ho : op.toNat < 16) : e ||| c <<< (32 : Nat) ||| op <<< (60 : Nat) = rkey e (cur op.toNat c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h := pair_nat he (b := c) (by omega)
  have hx : (e ||| c <<< (32 : Nat)).toNat < 2 ^ 60 := by rw [h]; omega
  rw [rkey_nat he (by unfold cur; omega), BitVec.toNat_or, Nat.or_comm, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, h]
  unfold cur; omega

theorem cur_lt {op c : Nat} (ho : op < 16) (hc : c < 2 ^ 28) : cur op c < 2 ^ 32 := by unfold cur; omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X}

/-- **What the notes say**: those of `op` are answers for `F op`. -/
def WkΨ (F : Nat → Option (Nat → Expr → Expr → Prop)) (n : Nat) (t : Expr) (w : W) (g : State) (s : St σ) (Q : Bst G g s) : Prop :=
  match F (n / 2 ^ 28) with
  | some Φ => NodeV Φ (n % 2 ^ 28) t w g s Q
  | none => True

instance {Z : W → Prop} {F : Nat → Option (Nat → Expr → Expr → Prop)} {n : Nat} {t : Expr} {w : W} : Kept Z (WkΨ (G := G) F n t w) := ⟨fun Q Q' h r => by
  unfold WkΨ at r ⊢
  split at r
  · exact Kept.keep Q Q' h r
  · trivial⟩

theorem wkΨ_at {F : Nat → Option (Nat → Expr → Expr → Prop)} {Φ : Nat → Expr → Expr → Prop} {op c : Nat} (h : F op = some Φ) (hc : c < 2 ^ 28) (t : Expr) (w : W) : WkΨ (G := G) F (cur op c) t w = NodeV Φ c t w := by
  funext g s Q
  unfold WkΨ
  rw [show cur op c / 2 ^ 28 = op by unfold cur; omega, show cur op c % 2 ^ 28 = c by unfold cur; omega, h]

/-- The table. -/
def tXO : T64.Tb := ⟨68719482176, 224145702912, 24⟩

/-- **The memo of the walks**, with their parameters. -/
def Wk (F : Nat → Option (Nat → Expr → Expr → Prop)) (prm : List (W × W)) : ∀ (g : State) (s : St σ), Bst G g s → Prop := RwM tXO rkey (· < 2 ^ 32) prm (WkΨ F)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.rkey_eq
