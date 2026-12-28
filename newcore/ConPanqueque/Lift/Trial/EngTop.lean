import ConPanqueque.Lift.Trial.Entry
import ConPanqueque.Lift.Trial.Tabs

/-!
# Trial: the engine on its tables

**`engine_ok`**: at every clock, the functions of the engine are the model's, on the tables `tb`. What is assumed: the code (`CtxOK`), the memory (`DomAll`), and that the two exceptions of the runtime are allowed.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

variable {σ : Type}

/-- **The memory of the program**: the words from the arenas to the end of the limb pool. -/
def DomAll (C : Ctx) : Prop := ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true

section
variable {C : Ctx} (h : DomAll C)
include h
theorem DomAll.reg : Region.Dom C := ⟨fun a a1 a2 a3 => h a a1 (by omega) (by omega), fun a a1 a2 a3 => h a a1 (by omega) (by omega), fun a a1 a2 a3 => h a a1 (by omega) (by omega), fun a a1 a2 a3 => h a a1 (by omega) (by omega)⟩
theorem DomAll.domL : DomL C := ⟨h.reg, fun a a1 a2 a3 => h a a1 (by have e : SSBn = 143881404416 := rfl; omega) (by omega), fun a a1 a2 a3 => h a a1 (by omega) (by omega)⟩
theorem DomAll.domB : Big.DomB C := ⟨fun a a1 a2 a3 => h a a1 (by omega) (by omega), fun a a1 a2 a3 => h a a1 (by omega) (by omega)⟩
theorem DomAll.domBl : Blob.DomBl C := ⟨fun a a1 a2 a3 => h a a1 (by omega) (by omega)⟩
theorem DomAll.domS : Big.DomS C := fun a a1 a2 a3 => h a a1 (by omega) (by omega)
theorem DomAll.ct : ∀ a, AreaCt a → a.toNat % 8 = 0 → C.dom a = true := fun a a1 a2 => h a a2 (by unfold AreaCt at a1; omega) (by unfold AreaCt at a1; omega)
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp}

theorem envN_of (h : DomAll C) : EnvN (lvlSvc hctx h.domL hX slot S) where
  reg := h.reg
  far a a1 a2 := h a a1 (by unfold AreaFC at a2; omega) (by unfold AreaFC at a2; omega)
  sep a ha := by
    have e1 : nFAR.d.toNat = 68719481856 := rfl
    have e2 : nFAR.p.toNat = 220924477440 := rfl
    have e3 : GFC.toNat = 68719477792 := rfl
    have := (show AtA a from ha).imp LvA.num Lit.LtA.num
    rintro (c | c)
    · subst c; omega
    · unfold T64.Own at c; omega
  fuel ha := by
    have := (show AtA (68719477800 : W) from ha).imp LvA.num Lit.LtA.num
    have e : (68719477800 : W).toNat = 68719477800 := rfl
    omega

/-- **The engine**, on its tables. -/
theorem engine_ok (h : DomAll C) (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s) (N : Nat) :
    CvK hctx h.domL hX slot S cmp (fun l ch => (tb C h.domL S Lp Rl nn slot cmp ch []).withSip l) nn N :=
  engine (Tb := fun ch => tb C h.domL S Lp Rl nn slot cmp ch []) (cvTabs_of hcmp hX1 hXp (envN_of h) h.domB h.domBl h.domS h.ct) (sipFree_tb 0 []) tb_cheap N
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.engine_ok
