import ConPanqueque.Lift.Trial.InsAll

/-!
# Trial: the flags of the literals after a block

**`ins_lits`**: `fe_lits_upd` at the end of an installation makes the flags of the literals those of the environment with the block.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (EnvLe CfgIs find_uniq push_new State Atoms CTab LitCfg LvlCmp NEnt RuleEnt absN CtOK CtOK' typeLeaf2 peelN sortOf NR RowOf RowG RowB RulesR kindOf)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S0 S : SPar}
  {Lp0 Lp : Nat → Nat} {Rl0 Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}
  {D : List (Nat × ConstantInfo)} {T : Nat → Option ProjTable} {L : List ConstantInfo} {Q : List ProjTable} {ct : CTab}

theorem litS_le {env env' : Env} (h : EnvLe env env') : (natLitStored env = true → natLitStored env' = true) ∧ (byteLitStored env = true → byteLitStored env' = true) ∧ (strLitStored env = true → strLitStored env' = true) := by
  have k : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true := fun n hn => by
    obtain ⟨ci, e⟩ := Option.isSome_iff_exists.1 hn
    rw [h n ci e]; rfl
  have kn : natLitStored env = true → natLitStored env' = true := fun q => by
    simp only [natLitStored, Bool.and_eq_true] at q ⊢
    exact ⟨⟨k _ q.1.1, k _ q.1.2⟩, k _ q.2⟩
  have kb : byteLitStored env = true → byteLitStored env' = true := fun q => by
    rw [byteNs_all, Bool.and_eq_true, List.all_eq_true] at q ⊢
    exact ⟨kn q.1, fun N hN => k _ (q.2 N hN)⟩
  refine ⟨kn, kb, fun q => ?_⟩
  simp only [strLitStored, Bool.and_eq_true] at q ⊢
  exact ⟨⟨kb q.1.1, k _ q.1.2⟩, k _ q.2⟩

theorem LitI.many {A : Atoms} {m m2 : W → W} {env env' : Env} (h : LitI m A env) (hle : EnvLe env env') (hm : ∀ q : W, 68719476792 ≤ q.toNat → q.toNat < 68719477496 → q.toNat ≠ 68719476848 → q.toNat ≠ 68719476816 → q.toNat ≠ 68719476824 → m2 q = m q) : LitO m2 A env' :=
  have k := litS_le hle
  ⟨fun x => k.1 (h.fN.1 (by rw [← hm _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact x)), fun x => k.2.1 (h.fB.1 (by rw [← hm _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact x)),
    fun x => k.2.2 (h.fS.1 (by rw [← hm _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact x)), fun p N hp => by have := litCells_num hp; rw [hm _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.cell p N hp⟩

/-- **The flags of the literals after a block.** -/
theorem ins_lits (h : FInv hctx hA hX slot cmp B nnm env S0 Lp0 Rl0 nn ty b s I fs g l c0) {a : Atoms} {pb rb : Nat} (hM : InsM C S0 I nn fs s.mem s'.mem S Lp Rl a ct pb rb)
    (hT : InsT fs ct D T) (hR : InsB env fs D T L Q) (hwf : EnvWF (env.pushDelta L Q)) :
    wp (Nm.l_fe_lits_upd C) (fun _ s2 => s2.ffi = s'.ffi ∧ (∃ m0 : W → W, (∀ q : W, ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → m0 q = s.mem q) ∧ InsM C S0 I nn fs m0 s2.mem S Lp Rl a ct pb rb) ∧ LitI s2.mem fs.atoms (env.pushDelta L Q) ∧ ∀ q, ¬ LitC q → s2.mem q = s'.mem q) X s' := by
  obtain ⟨ok, -⟩ := hR.ok h.ct h.inj.name hT hwf
  have hnm := hM.more.ext.name
  have hK : Kinds C s'.mem fs.atoms (env.pushDelta L Q) := by
    have := kinds_of hM.ctt (env := env.pushDelta L Q) (A := a) (fun c => by rw [hnm]; exact ok.kind c)
    unfold Kinds at this ⊢; rw [hnm] at this; exact this
  have hO : LitO s'.mem fs.atoms (env.pushDelta L Q) := h.fr.dep.lits.many (EnvLe.push hR.fr) fun q q1 q2 q3 q4 q5 => hM.out q (by unfold InsW; omega) fun x => by have := llnm x; omega
  refine (lits_upd_wp (X := X) hA hK hO).imp (fun _ s2 ⟨f1, u1, o1, x1⟩ => ⟨f1, hM.lits hA.domL fun q hq => u1 q fun c => hq ?_, o1.toI x1, u1⟩) fun _ _ _ q => q
  rcases c with rfl | rfl | rfl <;> decide
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.ins_lits
