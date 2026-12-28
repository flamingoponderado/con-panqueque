import ConPanqueque.Lift.Trial.CtxRun
import ConPanqueque.Lift.Trial.CtxArn
import ConPanqueque.Lift.Trial.RecTop

/-!
# Trial: small facts for `nm_ctx`

**`EPre.lamTag`**: a node with the tag of a λ is one.  **`EPre.freshLt`**: the level after a fresh variable's
is that of a value.  **`Bnd`**-free facts of the tables that the engine keeps (`KeptT`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (State NRec AtomOps VOK nodeRow fresh2 vdOf)

variable {σ : Type}

theorem NRow.lamOf {C : Ctx} {m : W → W} {I : IdMap} {nn : Nat} {N : W} {r : NRec} (h : NRow C m I nn N r)
    (ht : ld8 C m (N <<< (4 : Nat) + 12) = some 5) : ∃ d b, r = .lam d b := by
  cases r with
  | lam d b => exact ⟨d, b, rfl⟩
  | lit k x =>
    have e := Option.some.inj (h.1.symm.trans ht)
    have h3 := h.2.2.1
    have e := congrArg BitVec.toNat e
    rw [nw_toNat (by omega)] at e
    exact absurd e (by show k + 6 ≠ 5; omega)
  | _ => exact absurd (Option.some.inj (h.1.symm.trans ht)) (by decide)

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs fs1 : State}

/-- The tag of a node, with the test for a λ. -/
theorem EPre.lamTag (h : EPre L T nn ty b s I fs) {n : Nat} (hn : n < nn) : ∃ t, ld8 C s.mem (I.N n <<< (4 : Nat) + 12) = some t ∧
    (t = 5 → ∃ d e, nodeRow fs n = some (.lam d e) ∧ ld32 C s.mem (I.N n <<< (4 : Nat)) = some (I.N d) ∧ ld32 C s.mem (I.N n <<< (4 : Nat) + 4) = some (I.N e) ∧ d < nn ∧ e < nn) := by
  obtain ⟨r, t, h1, h2, h3, -⟩ := h.ntag hn
  refine ⟨t, h3, fun e => ?_⟩
  subst e
  obtain ⟨d, e, rfl⟩ := NRow.lamOf h2 h3
  exact ⟨d, e, h1, h2.2⟩

/-- The level after a fresh variable's is the depth of the variable, which is a value's index. -/
theorem EPre.freshLt (h : EPre L T nn ty b s I fs1) {l d x : Nat} (hw : fs.WF) (hd : VOK fs d) (hx : fresh2 l d fs = .ok (x, fs1)) : l + 1 < fs1.vals.size := by
  obtain ⟨-, -, -, -, c5, c6⟩ := NM.L2.fresh2_spec hw hd hx
  obtain ⟨-, d2⟩ := h.vdep c5
  have e : vdOf fs1 x = max l (NM.L2.absV fs d).vd + 1 := by
    show (NM.L2.absV fs1 x).vd = _
    rw [c6, NM.L2.fresh_vd]
  have := Nat.le_max_left l (NM.L2.absV fs d).vd
  omega
end
end ConPanqueque.Lift.Stores
