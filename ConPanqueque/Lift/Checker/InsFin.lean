import ConPanqueque.Lift.Checker.InsTb
import ConPanqueque.Lift.Checker.GtIn

/-!
# the end of an installation

**`ins_fin`**: when every row of the block is written and the flags of the literals are up to date, the invariant holds at the environment with the block.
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

/-- **What the rows of the block have to do with the reference's constants and tables.** -/
structure InsB (env : Env) (fs : State) (D : List (Nat × ConstantInfo)) (T : Nat → Option ProjTable) (L : List ConstantInfo) (Q : List ProjTable) : Prop where
  fst : ∀ x ∈ D, fs.atoms.name x.1 = x.2.name ∧ x.1 < 2 ^ 27 ∧ x.1 ≠ 0
  mem : ∀ ci, ci ∈ L ↔ ci ∈ D.map (·.2)
  nd : (L.map (·.name)).Nodup
  fr : ∀ ci ∈ L, env.find? ci.name = none
  qnd : (Q.map (·.structName)).Nodup
  qL : ∀ t ∈ Q, t.structName ∈ L.map (·.name)
  tab : ∀ x ∈ D, match T x.1 with | some t => t ∈ Q ∧ t.structName = x.2.name | none => x.2.name ∉ Q.map (·.structName)
  ctor : ∀ t ∈ Q, ∃ cv ind, .ctorInfo cv t.numParams t.numFields ind ∈ L ∧ cv.name = t.ctor

/-- **The table of constants against the new environment.** -/
theorem InsB.ok (hR : InsB env fs D T L Q) (hc : CtOK' env fs.ct fs.cfg fs.atoms fs.nodes) (hj : ∀ i j, fs.atoms.name i = fs.atoms.name j → i = j) (hT : InsT fs ct D T) (hwf : EnvWF (env.pushDelta L Q)) :
    CtOK' (env.pushDelta L Q) ct (cfgF fs.cfg (env.pushDelta L Q)) fs.atoms fs.nodes ∧ ∀ k, ∀ ci ∈ L, fs.atoms.name k = ci.name → (k, ci) ∈ D := by
  have hg := CtOK'.cfgIs hc
  have d1 : CfgIs (env.pushDelta L Q) (cfgF fs.cfg (env.pushDelta L Q)) fs.atoms :=
    ⟨rfl, rfl, rfl, rfl, hg.natTy, hg.strTy, hg.bytesTy, hg.boolT, hg.boolF, ⟨rfl, hg.lits.2⟩, hg.natC⟩
  -- a number of a name of the block is in the list
  have back : ∀ k, ∀ ci ∈ L, fs.atoms.name k = ci.name → (k, ci) ∈ D := fun k ci hci e => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hR.mem ci).1 hci)
    have : k = x.1 := hj _ _ (e.trans (hR.fst x hx).1.symm)
    subst this; exact hx
  have inL : ∀ x ∈ D, x.2 ∈ L := fun x hx => (hR.mem _).2 (List.mem_map_of_mem hx)
  refine ⟨CtOK'.block hc hwf d1 hR.nd hR.fr hR.qnd hR.qL (fun k hk => ?_) fun k ci hci e => ?_, back⟩
  · refine hT.old k fun x => hk ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 x
    rw [(hR.fst y hy).1]; exact List.mem_map_of_mem (inL y hy)
  · have := back k ci hci e
    exact ⟨T k, hR.tab _ this, hT.row _ this⟩

theorem ins_fin (h : FInv hctx hA hX slot cmp B nnm env S0 Lp0 Rl0 nn ty b s I fs g l c0) {a : Atoms} {pb rb : Nat} {m0 : W → W} (hM : InsM C S0 I nn fs m0 s'.mem S Lp Rl a ct pb rb) (hm0 : ∀ q : W, ¬ (68719476792 ≤ q.toNat ∧ q.toNat < 68719476816) → m0 q = s.mem q) (hφ : SameF s.ffi s'.ffi)
    (hT : InsT fs ct D T) (hR : InsB env fs D T L Q)
    (hwf : EnvWF (env.pushDelta L Q)) (ho : OfI (env.pushDelta L Q)) (hL : LitI s'.mem fs.atoms (env.pushDelta L Q)) :
    FInv hctx hA hX slot cmp B nnm (env.pushDelta L Q) ⟨S.nm, S.keep, s'.mem⟩ Lp Rl nn ty b s' I (feSt ct (cfgF fs.cfg (env.pushDelta L Q)) a fs) g l c0 := by
  have hct := h.pre.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcfg⟩, hmo⟩, -⟩, -⟩, -⟩ := hct
  obtain ⟨ok, back⟩ := hR.ok h.ct h.inj.name hT hwf
  have hin : ∀ c, c ∈ D.map (·.1) → c < 2 ^ 27 ∧ c ≠ 0 := fun c hc => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    exact (hR.fst y hy).2
  refine hM.fin h hm0 hφ ?_ (fun c tc np nf nl e => ?_) (fun c hc => hT.old c fun x => by have := (hin c x).1; omega) ok
    (CfgTab.anew hcfg.toCfgTab hφ hM.more.ext (fun q hq' hn => ?_) hL h.inj.name ok ho) hL (EnvLe.push hR.fr) (NM.EnvLeT.push hR.fr fun t ht => List.mem_map.1 (hR.qL t ht))
  · rw [hT.old 0 fun x => (hin 0 x).2 rfl]; exact hmo.zero
  · by_cases hc : c ∈ D.map (·.1)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
      have r := (hT.row y hy).tbl
      have t := hR.tab y hy
      rw [e] at r
      cases z : T y.1 with
      | none => rw [z] at r; exact r.elim
      | some t' =>
        rw [z] at r t
        obtain ⟨r1, r2, r3, -⟩ := r
        obtain ⟨cv, ind, c1, c2⟩ := hR.ctor t' t.1
        have := hT.row _ (back tc _ c1 (r1.trans c2.symm))
        have g := this.base.ctor _ _ _ _ rfl
        have k5 : (ct tc).kind = 5 := this.base.kind
        exact ⟨by rw [k5]; decide, fun _ => ⟨g.1.trans r2.symm, g.2.1.trans r3.symm⟩⟩
    · rw [hT.old c hc] at e
      obtain ⟨_, -, -, -, z4⟩ := h.rul
      have k0 := z4 c tc np nf nl e
      have kt : ct tc = fs.ct tc := by
        by_cases h27 : tc < 2 ^ 27
        · obtain ⟨w, w1, -⟩ := (show CtTab C S0 Lp0 Rl0 nn s.mem I fs.atoms fs.ct from h.pre.tab.1.1.1.1.1.2) tc h27
          exact (hM.oldAt (m1 := s.mem) (fun q x => (hm0 q x).symm) tc w h27 k0 w1).1
        · exact hT.old tc fun x => h27 (hin tc x).1
      rw [kt]; exact ⟨k0, fun k5 => hmo.cnt c tc np nf nl e k5⟩
  · unfold AreaCf at hq'
    refine (hM.out q ?_ fun x => ?_).trans (hm0 q ?_)
    rotate_left 2
    · have := hn; omega
    · unfold InsW; omega
    · have := (show LvA q from .inr (.inl x.ls)).num; omega
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.ins_fin
