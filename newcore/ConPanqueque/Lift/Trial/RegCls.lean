import ConPanqueque.Lift.Trial.ClsLater

/-!
# Trial: the classes of the constants in a new region

A new region drops the values, the frames and the numbers no node names. The class of a constant is computed from the nodes, the constants and the levels: **`CCls.reset`**, it is what it was.
`mix a b`: the levels, lists, instances and names of `a` with the literals of `b`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift ConPanqueque.Lift.Lvl
open NM.L2 ConLeche

/-- The levels of `a`, the literals of `b`. -/
def mix (a b : NM.L2.Atoms) : NM.L2.Atoms := { a with lit := b.lit, litR := b.litR }

section
variable {a b : NM.L2.Atoms}

theorem Kids.mix {L : Level} : Kids (mix a b) L ↔ Kids a L := by cases L <;> exact Iff.rfl

theorem LvOK.mix : LvOK (mix a b) ↔ LvOK a :=
  ⟨fun h => ⟨h.inj, fun j hj => Kids.mix.mp (h.kids j hj)⟩, fun h => ⟨h.inj, fun j hj => Kids.mix.mpr (h.kids j hj)⟩⟩

theorem HC.mix (h : HC a) : HC (mix a b) := ⟨LvOK.mix.mpr h.lv, h.lvls, h.inst, h.pos, h.id⟩

theorem putLvl_mix (L : Level) : putLvl (mix a b) L = ((putLvl a L).1, Stores.mix (putLvl a L).2 b) := by
  unfold putLvl
  rw [show findLvl (Stores.mix a b) L = findLvl a L from rfl]
  cases findLvl a L <;> rfl

theorem addLvl_mix : ∀ (L : Level) (a : NM.L2.Atoms), addLvl L (mix a b) = ((addLvl L a).1, Stores.mix (addLvl L a).2 b)
  | .zero, a => putLvl_mix _
  | .param n, a => putLvl_mix _
  | .succ l, a => by rw [addLvl, addLvl, addLvl_mix l a]; exact putLvl_mix _
  | .max l r, a => by rw [addLvl, addLvl, addLvl_mix l a]; dsimp only; rw [addLvl_mix r]; exact putLvl_mix _
  | .imax l r, a => by rw [addLvl, addLvl, addLvl_mix l a]; dsimp only; rw [addLvl_mix r]; exact putLvl_mix _

theorem addLvlL_mix : ∀ (Ls : List Level) (a : NM.L2.Atoms), addLvlL Ls (mix a b) = ((addLvlL Ls a).1, Stores.mix (addLvlL Ls a).2 b)
  | [], a => rfl
  | L :: Ls, a => by rw [addLvlL, addLvlL, addLvl_mix L a]; dsimp only; rw [addLvlL_mix Ls]

theorem putLvls_mix (L : List Level) : putLvls (mix a b) L = ((putLvls a L).1, Stores.mix (putLvls a L).2 b) := by
  unfold putLvls
  rw [show findLvls (Stores.mix a b) L = findLvls a L from rfl]
  cases findLvls a L <;> rfl

theorem addLs_mix (ls : Nat) (V : List Level) : addLs (mix a b) ls V = ((addLs a ls V).1, Stores.mix (addLs a ls V).2 b) := by
  unfold addLs
  by_cases h : V = a.lvls ls
  · rw [ite_eq_left h, ite_eq_left (show V = (Stores.mix a b).lvls ls from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ V = (Stores.mix a b).lvls ls from h), addLvlL_mix]; exact putLvls_mix _

theorem addInst_mix (ps : List Name) (u : Nat) : addInst (mix a b) ps u = ((addInst a ps u).1, Stores.mix (addInst a ps u).2 b) := by
  unfold addInst
  by_cases h : ps = []
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    unfold putInst
    rw [show ((List.range (Stores.mix a b).nin).find? fun j => decide ((Stores.mix a b).inst j = ⟨ps, (Stores.mix a b).lvls u⟩)) =
      (List.range a.nin).find? fun j => decide (a.inst j = ⟨ps, a.lvls u⟩) from rfl]
    cases (List.range a.nin).find? fun j => decide (a.inst j = ⟨ps, a.lvls u⟩) <;> rfl
end

/-- The services do not look at the literals. -/
structure MixOK (ops : AtomOps) (io : InstOps) (cmp : LvlCmp) : Prop where
  linst : ∀ (a a' b : NM.L2.Atoms) (l i l' : Nat), ops.linst a l i = .ok (l', a') → ops.linst (mix a b) l i = .ok (l', mix a' b)
  lsinst : ∀ (a a' b : NM.L2.Atoms) (l i l' : Nat), ops.lsinst a l i = .ok (l', a') → ops.lsinst (mix a b) l i = .ok (l', mix a' b)
  instMk : ∀ (a a' b : NM.L2.Atoms) (ps : List Name) (l i : Nat), io.instMk a ps l = .ok (i, a') → io.instMk (mix a b) ps l = .ok (i, mix a' b)
  zero : ∀ (a b : NM.L2.Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l

theorem lvlOps_mix (slot : Nat → Nat → Nat) {cmp : LvlCmp} (hz : ∀ (a b : NM.L2.Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l) :
    MixOK (lvlOps slot) (lvlInst slot) cmp where
  linst a a' b l i l' h := by
    dsimp only [lvlOps] at h ⊢
    split at h
    · rename_i k
      rw [ite_eq_left (LvOK.mix.mpr k)]
      have h := Except.ok.inj h
      show Except.ok (addLvl (atI a i (a.lvl l)) (mix a b)) = _
      rw [addLvl_mix, h]
    · exact nomatch h
  lsinst a a' b l i l' h := by
    dsimp only [lvlOps] at h ⊢
    split at h
    · rename_i k
      rw [ite_eq_left (LvOK.mix.mpr k)]
      have h := Except.ok.inj h
      show Except.ok (addLs (mix a b) l ((a.lvls l).map (atI a i))) = _
      rw [addLs_mix, h]
    · exact nomatch h
  instMk a a' b ps l i h := by
    dsimp only [lvlInst, instOps] at h ⊢
    split at h
    · rename_i k
      rw [ite_eq_left (show 0 < (mix a b).nin ∧ (mix a b).inst 0 = NM.Inst.id from k), addInst_mix, Except.ok.inj h]
    · exact nomatch h
  zero := hz

/-! ### The class -/

/-- The same nodes, constants and levels. -/
structure SameL (s t : State) : Prop where
  nodes : t.nodes = s.nodes
  ct : t.ct = s.ct
  atoms : t.atoms = mix s.atoms t.atoms

/-- The answer of `F` does not depend on the literals, values and frames. -/
def Blind {α : Type} (F : M α) : Prop := ∀ s t r s', SameL s t → F s = .ok (r, s') → F t = .ok (r, { t with atoms := mix s'.atoms t.atoms })

theorem SameL.eta {s t : State} (h : SameL s t) : { t with atoms := mix s.atoms t.atoms } = t := by rw [← h.atoms]

theorem Blind.ret {α : Type} (r : α) : Blind fun s => .ok (r, s) := fun s t r' s' G h => by
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  rw [G.eta, h1]

theorem Blind.atom {α : Type} {f : NM.L2.Atoms → Except Err (Nat × NM.L2.Atoms)} {g : Nat → M α}
    (hf : ∀ a a' b l, f a = .ok (l, a') → f (mix a b) = .ok (l, mix a' b)) (hg : ∀ l, Blind (g l)) : Blind (mbind (atomM f) g) := fun s t r s' G e => by
  obtain ⟨l, s1, e1, e2⟩ := mbind_ok e
  obtain ⟨a', e3, rfl⟩ := atomM_ok e1
  have q := hg l { s with atoms := a' } { t with atoms := mix a' t.atoms } r s' ⟨G.nodes, G.ct, rfl⟩ e2
  unfold mbind atomM
  rw [G.atoms, hf _ _ _ _ e3]
  exact q

section
variable {ops : AtomOps} {io : InstOps} {cmp : LvlCmp}

theorem SameL.peelSort {s t : State} (G : SameL s t) : ∀ k n, NM.L2.peelSort t k n = NM.L2.peelSort s k n := by
  have hp : ∀ k n, NM.L2.peelN t k n = NM.L2.peelN s k n := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro n; rw [NM.L2.peelN, NM.L2.peelN, nodeRow_nodes G.nodes]; split <;> first | exact ih _ | rfl
  intro k n
  unfold NM.L2.peelSort NM.L2.sortOf
  simp only [hp, nodeRow_nodes G.nodes]

variable (hm : MixOK ops io cmp)
include hm

theorem zcl2_blind (u i : Nat) : Blind (zcl2 ops cmp u i) := .atom (fun a a' b l => hm.linst a a' b u i l) fun l s t r s' G e => by
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  rw [G.eta, ← h1]
  have q : cmp.zero t.atoms l = cmp.zero s.atoms l := by rw [G.atoms]; exact hm.zero _ _ _
  show Except.ok (some (cmp.zero t.atoms l), t) = _
  rw [q]

theorem headTC2_blind (c ls n : Nat) : Blind (headTC2 ops io cmp c ls n) := fun s t r s' G e => by
  have er : resAt t c n = resAt s c n := by unfold resAt; rw [G.ct, G.peelSort]
  have el : t.atoms.lvls ls = s.atoms.lvls ls := by rw [G.atoms]; rfl
  have ec : t.ct c = s.ct c := by rw [G.ct]
  unfold headTC2 at e ⊢
  rw [ec, el, er]
  split at e
  · rename_i k; rw [ite_eq_left k]; exact Blind.ret _ s t r s' G e
  rename_i k; rw [ite_eq_right k]
  split at e
  · rename_i k; rw [ite_eq_left k]
    split at e
    · rename_i k; rw [ite_eq_left k]
      split at e
      · rename_i q; try rw [q]
        exact Blind.ret _ s t r s' G e
      · rename_i u q; try rw [q]
        exact Blind.atom (fun a a' b l => hm.instMk a a' b _ ls l) (fun i => zcl2_blind hm u i) s t r s' G e
    · rename_i k; rw [ite_eq_right k]; exact Blind.ret _ s t r s' G e
  · rename_i k; rw [ite_eq_right k]; exact Blind.ret _ s t r s' G e

theorem leafTC2_blind (i : Nat) (l : TLeaf2) : Blind (leafTC2 ops io cmp i l) := by
  cases l with
  | const c ls n => exact .atom (fun a a' b l => hm.lsinst a a' b ls i l) fun l => headTC2_blind hm c l n
  | bound dm n =>
    intro s t r s' G e
    dsimp only [leafTC2] at e ⊢
    rw [G.peelSort]
    split at e
    · rename_i u q; try rw [q]
      exact zcl2_blind hm u i s t r s' G e
    · rename_i q; try rw [q]
      exact Blind.ret _ s t r s' G e
  | never => exact Blind.ret _
  | slot _ _ => exact Blind.ret _
  | unk => exact Blind.ret _

theorem constTC2_blind (c ls : Nat) : Blind (constTC2 ops io cmp c ls) := fun s t r s' G e => by
  have el : t.atoms.lvls ls = s.atoms.lvls ls := by rw [G.atoms]; rfl
  have ec : t.ct c = s.ct c := by rw [G.ct]
  unfold constTC2 at e ⊢
  rw [ec, el]
  split at e
  · rename_i k; rw [ite_eq_left k]; exact Blind.ret _ s t r s' G e
  rename_i k; rw [ite_eq_right k]
  split at e
  · rename_i k; rw [ite_eq_left k]
    refine Blind.atom (fun a a' b l => hm.instMk a a' b _ ls l) (fun i s t r s' G e => ?_) s t r s' G e
    unfold typeNode2 at e ⊢
    rw [typeLeaf_nodes G.nodes]
    split at e
    · rename_i q; try rw [q]
      exact Blind.ret _ s t r s' G e
    · rename_i q
      exact leafTC2_blind hm i _ s t r s' G e
  · rename_i k; rw [ite_eq_right k]; exact Blind.ret _ s t r s' G e

/-- **The class of a constant in the new region**: `s0` has the nodes, constants and levels of `s`. -/
theorem CCls.reset {s s0 : State} {c : Nat} {r : Option Bool} (h : CCls ops io cmp s c r) (hn : s0.nodes = s.nodes) (hc : s0.ct = s.ct) (_hg : s0.cfg = s.cfg)
    (ha : s0.atoms = mix s.atoms s0.atoms) : CCls ops io cmp s0 c r := fun u hu hu' ls hls h1 => by
  have hx := hu.le.atoms
  rw [ha] at hx
  let w : State := { s with atoms := mix u.atoms s.atoms }
  have hw : UpS s w := UpS.atoms ⟨hx.nl, hx.lvl, hx.nls, hx.lvls, hx.nin, hx.inst, hx.name, fun _ _ q => ⟨q, rfl⟩⟩
  have q := constTC2_blind hm c ls w u r w ⟨hu.nodes.trans hn, hu.le.ct.trans hc, rfl⟩ (h w hw (HC.mix hu') ls hls h1)
  exact q
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.lvlOps_mix
#print axioms ConPanqueque.Lift.Stores.CCls.reset
