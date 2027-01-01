import ConPanqueque.Lift.Checker.RecInv
import ConPanqueque.Lift.Checker.NdEnv

/-!
# the arena of the block checker

**`EPre.arena`**: the engine's invariant survives writes to the arena (`XOB` in `60_xo.pk`), with the
memory of the front end as it then is.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK kindOf Bnd)

variable {σ : Type}

/-- **The words of the arena.** -/
def Arn (q : W) : Prop := 283467841536 ≤ q.toNat ∧ q.toNat < 287762808832

theorem Arn.g {q : W} (h : Arn q) : AreaG q := by unfold Arn at h; unfold AreaG; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Lp : Nat → Nat} {Rl : Nat → W} {cmp : LvlCmp} {A : Atoms} {env : Env}

/-- The literals' cells are not in the arena. -/
theorem LitI.arn {m m' : W → W} (hL : LitI m A env) (hm : ∀ q, ¬ Arn q → m' q = m q) : LitI m' A env :=
  ConPanqueque.Lift.Nd.LitI_keep hL fun q q1 _ q3 => hm q fun x => by unfold Arn at x; omega

/-- **The engine's invariant after writes to the arena.** -/
theorem EPre.arena (hA : DomAll C) {l : List (Nat × Nat)} {c : Lsp} (h : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp l c) nn ty b s I fs)
    (hφ : SameF s.ffi s'.ffi) (hm : ∀ q, ¬ Arn q → s'.mem q = s.mem q) (hL : LitI s.mem A env) (hz : ∀ c, (fs.ct c).kind = 0 → (fs.ct c).tbl = none)
    (hd : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → TOk fs.ct (NM.L2.typeLeaf2 fs (fs.ct c).ty)) :
    EPre (lvlSvc hctx hA.domL hX slot { S with fe := s'.mem }) (recSvc hctx hA hX slot { S with fe := s'.mem } Lp Rl nn cmp l c) nn ty b s' I fs := by
  obtain ⟨cells, hp, -⟩ := h.far
  have hJ := h.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := hJ
  obtain ⟨Sv, F, hM⟩ := hp.evm.mach
  have hS := hp.evm.lvl
  have ct : ∀ q, AreaCt q → s'.mem q = s.mem q := fun q hq => hm q fun x => by unfold Arn at x; unfold AreaCt at hq; omega
  have fr : ∀ q, AtA q → s'.mem q = s.mem q := fun q hq => hm q fun x => by
    unfold Arn at x; have := hq.imp LvA.num LtA.num; omega
  have e32 : ∀ c, c < 2 ^ 27 → ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) := fun c hc => by
    have q := cxA hc
    exact ld32_congr (by omega) (ct _ (by have := align8_toNat (98784247808 + nw c <<< (2 : Nat) : W); unfold AreaCt; omega))
  refine h.front (S' := { S with fe := s'.mem }) (Lp' := Lp) (Rl' := Rl) (ct' := fs.ct) (cfg' := fs.cfg) (a' := fs.atoms) (envN_of hA) hφ
    (fun q q1 _ _ => hm q fun x => q1 x.g.c) (NodeRep.frame hp.evm.nod (fun n hn => hM.idr.N_lt n hn) rfl fun q hq => hm q fun x => by unfold Arn at x; unfold AreaN at hq; omega) (.refl _) ?_ (fun c hc => by
      obtain ⟨w, w1, q⟩ := hct.keep (m' := s'.mem) (I' := I) rfl (.refl _) ct c hc
      exact ⟨w, w1, { q with pool := by rw [show poolE { S with fe := s'.mem } = poolE S from congrArg BitVec.toNat ((hm _ (by unfold Arn; decide)).trans (hcfg.fe _ (by unfold AreaGc; decide)))]; exact q.pool }⟩)
    ⟨cfg_step hcfg.toCfgTab hφ (.refl _) hL (hL.arn hm) fun q q1 q2 => hm q fun x => by unfold Arn at x; omega, fun _ _ => rfl⟩ hmo ?_
  · exact ⟨hS.1.frame hA.domL fun q hq => fr q (.inl hq), fun p ps q => (hS.2.1 p ps q).frame hS.1.n26 (.refl _) fun x hx => fr x (.inl (.inr (.inl hx.ls))), hS.2.2.frame hA.domL.reg rfl rfl fun q hq => fr q (.inr hq)⟩
  · refine ⟨⟨fun _ _ => rfl, hz⟩, hd, fun c w hc hk w1 => ⟨(e32 c hc).trans w1, ?_⟩, fun c _ h1 h2 => absurd h1 h2, fun c c' w hc hc' k1 k2 w1 w2 => ?_, hcls.ar⟩
    · obtain ⟨w', y, w1', -, w3, -⟩ := hcls.c c hc hk
      obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
      have := ctA w3 (k := 2) (by decide); have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); have : (2 : W).toNat = 2 := rfl
      exact ld8_congr (ct _ (by unfold AreaCt; omega))
    · exact hcls.ci c c' w hc hc' k1 k2 ((e32 c hc).symm.trans w1) ((e32 c' hc').symm.trans w2)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.EPre.arena
