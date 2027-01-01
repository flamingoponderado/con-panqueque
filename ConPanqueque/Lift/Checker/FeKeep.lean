import ConPanqueque.Lift.Checker.FastCt

/-!
# the engine's state across a write of the front end

**`EPre.front`**: between two records the front end marks nodes, writes its own memory, stores lists of level parameters and installs constants.  The engine's invariant
holds afterwards at the new table of constants, with everything the engine has cached.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ld32_congr)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConPanqueque.Lift.Nf (LeqRep LeqOwn)
open scoped ConPanqueque.Lift.Nf
open NM.L2 (State Atoms CTab LitCfg setCt LvlCmp typeLeaf2)

variable {σ : Type}

/-- The state after the front end's step. -/
def feSt (ct : CTab) (cfg : LitCfg) (a : Atoms) (fs : State) : State := setCt ct cfg { fs with atoms := a }

section
variable {C : Ctx} {ch : W} {g : Gh} {m : W → W} {I : IdMap} {fs : State} {ct : CTab} {cfg : LitCfg} {e : List Ent} {l : List (Nat × Nat)}

theorem TyRep.setCt (h : TyRep C ch g m I fs) : TyRep C ch g m I (NM.L2.setCt ct cfg fs) := { h with }
theorem PfRep.setCt (h : PfRep g fs) : PfRep g (NM.L2.setCt ct cfg fs) := { h with }
theorem PrRep.setCt (h : PrRep C m I fs) : PrRep C m I (NM.L2.setCt ct cfg fs) := { h with }
theorem EntOK.setCt {q : Ent} (h : EntOK I fs q) : EntOK I (NM.L2.setCt ct cfg fs) q := by
  obtain ⟨k, t, p⟩ := q
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases k <;> exact h1
  · cases t <;> exact h2
  · cases p with
    | none => trivial
    | some p => obtain ⟨n0, f0, τ⟩ := p; cases k <;> exact h3
theorem FyRep.setCt (h : FyRep C g m I fs e) : FyRep C g m I (NM.L2.setCt ct cfg fs) e := { h with kok := fun q hq => (h.kok q hq).setCt }
theorem ChRep.setCt (h : ChRep C m I fs) : ChRep C m I (NM.L2.setCt ct cfg fs) := { h with }
theorem SipRep.setCt (h : SipRep m I fs l) : SipRep m I (NM.L2.setCt ct cfg fs) l := { h with }
theorem Cols.setCt (h : Cols C g m I fs) : Cols C g m I (NM.L2.setCt ct cfg fs) := { h with }
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S S' : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {ty : Gh} {b : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Lp Lp' : Nat → Nat} {Rl Rl' : Nat → W} {cmp : LvlCmp} {ch : W} {e : List Ent} {ct' : CTab} {cfg' : LitCfg} {a' : Atoms}

/-- **What the front end leaves of the table of constants**: old constants keep their rows and the classes in them, new ones have rows of their own and no class. -/
structure CtNew (C : Ctx) (m m' : W → W) (fs : State) (ct' : CTab) : Prop where
  up : CtUp fs.ct ct'
  hd : ∀ c, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → TOk fs.ct (typeLeaf2 fs (fs.ct c).ty)
  old : ∀ c w, c < 2 ^ 27 → (fs.ct c).kind ≠ 0 → ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w → ld32 C m' (98784247808 + nw c <<< (2 : Nat)) = some w ∧
    ld8 C m' (94489280512 + w <<< (7 : Nat) + 2) = ld8 C m (94489280512 + w <<< (7 : Nat) + 2)
  new : ∀ c, c < 2 ^ 27 → (fs.ct c).kind = 0 → (ct' c).kind ≠ 0 → ∃ w, ld32 C m' (98784247808 + nw c <<< (2 : Nat)) = some w ∧ w ≠ 0 ∧ w.toNat < 2 ^ 25 ∧
    ld8 C m' (94489280512 + w <<< (7 : Nat) + 2) = some 0
  inj : ∀ c c' w, c < 2 ^ 27 → c' < 2 ^ 27 → (ct' c).kind ≠ 0 → (ct' c').kind ≠ 0 → ld32 C m' (98784247808 + nw c <<< (2 : Nat)) = some w →
    ld32 C m' (98784247808 + nw c' <<< (2 : Nat)) = some w → c = c'
  ar : ArOK (NM.L2.setCt ct' fs.cfg fs)

theorem ClsRep.front {g : Gh} {m m' : W → W} (h : ClsRep C (lvlOps slot) (lvlInst slot) cmp g m fs) (hx : fs.atoms.Ext a') (hn : CtNew C m m' fs ct') :
    ClsRep C (lvlOps slot) (lvlInst slot) cmp g m' (feSt ct' cfg' a' fs) where
  vz := h.vz
  v v h0 hv := (h.v v h0 hv).elim .inl fun ⟨r, r1, r2⟩ => by
    cases r with
    | none => exact .inl r1
    | some b => exact .inr ⟨some b, r1, VCls.inst (s := { fs with atoms := a' }) hn.up (r2.up (UpS.atoms hx))⟩
  c c hc hk := by
    by_cases k0 : (fs.ct c).kind = 0
    · obtain ⟨w, w1, w2, w3, w4⟩ := hn.new c hc k0 hk
      exact ⟨w, 0, w1, w2, w3, w4, .inl rfl⟩
    · obtain ⟨w, y, w1, w2, w3, w4, w5⟩ := h.c c hc k0
      obtain ⟨o1, o2⟩ := hn.old c w hc k0 w1
      refine ⟨w, y, o1, w2, w3, o2.trans w4, w5.imp_right fun ⟨r, r1, r2⟩ => ⟨r, r1, CCls.inst (s := { fs with atoms := a' }) hn.up k0 ?_ (r2.up (UpS.atoms hx))⟩⟩
      rw [typeLeaf_nodes (s := fs) (t := { fs with atoms := a' }) rfl]; exact hn.hd c hc k0
  ci := hn.inj
  ar c hc hk n hn' := by
    obtain ⟨t, ht⟩ := hn.ar c hc hk n hn'
    exact ⟨t, (peelN_nodes (s := NM.L2.setCt ct' fs.cfg fs) (t := feSt ct' cfg' a' fs) rfl _ _).trans ht⟩

/-- **The engine's state after the front end's step.** -/
theorem EPre.front (hV : EnvN (lvlSvc hctx hD hX slot S)) {l : List (Nat × Nat)} {c : Lsp}
    (h : EPre (lvlSvc hctx hD hX slot S) (((tb C hD S Lp Rl nn slot cmp ch e).withSip l).withLsp c) nn ty b s I fs) (hφ : SameF s.ffi s'.ffi)
    (hm : ∀ q, ¬ AreaGc q → ¬ AreaCt q → ¬ LvA q → s'.mem q = s.mem q) (hN : NodeRep C s'.mem I nn fs.nodes) (hx : fs.atoms.Ext a') (hR : RepsN C S' s'.mem a')
    (hct : CtTab C S' Lp' Rl' nn s'.mem I a' ct') (hcfg : CfgRep C S'.fe s'.mem s'.ffi a' cfg' ct') (hmo : CtMore Lp' ct') (hcn : CtNew C s.mem s'.mem fs ct')
    (hnl : fs.cfg.natLit = true → cfg'.natLit = true := by exact id) :
    EPre (lvlSvc hctx hD hX slot S') (((tb C hD S' Lp' Rl' nn slot cmp ch e).withSip l).withLsp c) nn ty b s' I (feSt ct' cfg' a' fs) := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hma⟩, hpf⟩, hpr⟩, hfy⟩, hch⟩, hsub⟩, leq⟩, -⟩, -⟩, -⟩, hcls⟩, hsip⟩, hlsp⟩ := hJ
  have hv := hp.evm
  obtain ⟨Sv, F, hM⟩ := hv.mach
  have hG : Region.Dom C := hD.reg
  have n1 := GSS_nat
  have n2 := GEP_nat
  have n4 : GFC.toNat = 68719477792 := rfl
  have n5 : nFAR.d.toNat = 68719481856 := rfl
  have n6 : nFAR.p.toNat = 220924477440 := rfl
  -- a word that is none of the front end's
  have o : ∀ q : W, (AreaGc q ∨ AreaCt q ∨ LvA q → False) → s'.mem q = s.mem q := fun q hq => hm q (fun x => hq (.inl x)) (fun x => hq (.inr (.inl x))) fun x => hq (.inr (.inr x))
  have nu : ∀ q : W, AreaGc q ∨ AreaCt q ∨ LvA q → (AreaGc q ∨ (94489280512 ≤ q.toNat ∧ q.toNat < 105226698752)) ∨ ((68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨
      (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840)) := fun q hq => by
    rcases hq with x | x | x
    · exact .inl (.inl x)
    · exact .inl (.inr x.nu)
    · exact .inr x.num
  have hle : fs.Le { fs with atoms := a' } := (hp.wf.setAtoms hx).1
  have hwf := (hp.wf.setAtoms hx).2
  have hcok : ({ fs with atoms := a' } : State).COK := hp.cok.mono hp.wf hle rfl
  have aS : ∀ q, AreaS q ∨ AreaFC q → s'.mem q = s.mem q := fun q hq => o q fun x => by
    have := nu _ x; unfold AreaGc at this
    rcases hq with c | c
    · have := c.cases; omega
    · unfold AreaFC at c; omega
  have hev : EvM (lvlSvc hctx hD hX slot S') cells nn ty b s'.mem s'.ffi I (feSt ct' cfg' a' fs) :=
    ⟨⟨Sv, F, (hM.own_same aS).cong rfl rfl rfl rfl⟩,
      hv.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => aS a (.inr ha),
      hv.frc.frame (IdExt.refl _ _) (Grow.of_eq rfl rfl) fun a ha => o a fun x => by have := nu _ x; unfold AreaGc at this; unfold AreaC at ha; omega,
      hN,
      hv.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a fun x => by have := nu _ x; unfold AreaGc at this; unfold AreaL at ha; omega,
      hv.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => o a fun x => by
        have := nu _ x; unfold AreaGc at this
        rcases ha with ha | ha
        · unfold AreaK at ha; omega
        · rw [ha] at this; omega,
      hR, (o _ fun x => by have := nu _ x; unfold AreaGc at this; omega).trans hv.ss, hv.hint.same hφ⟩
  refine ⟨⟨cells, ⟨hev, ⟨hp.evc.hX, hp.evc.dom, hp.evc.slot⟩, hp.top, hwf.setCt ct' cfg', hcok.setCt ct' cfg'⟩, ?_⟩, (hCo.keep (IdExt.refl _ _) hle (Nat.le_refl _) rfl).setCt,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hct⟩, hcfg⟩, hmo⟩, hcls.front hx hcn⟩, ?_⟩, ?_⟩⟩
  · refine hT.frame hV.reg hv.far (fun _ _ => rfl) fun q hq => o q fun x => ?_
    have := nu _ x; unfold AreaGc at this
    rcases hq with rfl | hq
    · omega
    · unfold T64.Own at hq; omega
  · exact (TyRep.keep hD hty (IdExt.refl _ _) hle rfl rfl rfl (fun _ => rfl) fun q hq => o q fun x => by have := nu _ x; unfold AreaGc at this; have := TyOwn.num hq; omega).setCt
  · exact hma.keep (IdExt.refl _ _) ⟨hx, fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, fun c x => hcn.up.old c (x.elim id fun x y => x (hcn.up.tbl c y)), hnl⟩ fun q hq => o q fun x => by
      have := nu _ x; unfold AreaGc at this; have := hq.num; omega
  · exact (hpf.keep hle rfl fun _ => rfl).setCt
  · exact (hpr.keep hD (IdExt.refl _ _) hle (fun neg => by cases neg <;> rfl) fun q hq => o q fun x => by have := nu _ x; unfold AreaGc at this; have := PrOwn.num hq; omega).setCt
  · exact (hfy.keep hD (IdExt.refl _ _) hle rfl rfl (fun _ => rfl) rfl fun q hq => o q fun x => by have := nu _ x; unfold AreaGc at this; have := FyOwn.num hq; omega).setCt
  · exact (hch.keep hD (IdExt.refl _ _) hle rfl fun q hq => o q fun x => by have := nu _ x; unfold AreaGc at this; have := ChOwn.num hq; omega).setCt
  · exact hsub.frame hD fun q hq => o q fun x => by have := nu _ x; unfold AreaGc at this; have := SubOwn.num hq; omega
  · refine leq.frame hD hx fun q hq => hm q (fun x => ?_) (fun x => ?_) fun x => (leqOwn_sep hq).2.1 (.inl x)
    · unfold AreaGc at x; have := LeqOwn.nu hq; omega
    · have := x.nu; have := LeqOwn.nu hq; omega
  · exact (hsip.keep (IdExt.refl _ _) hle rfl fun q hq => o q fun x => by have := nu _ x; unfold AreaGc at this; have := SipOwn.num hq; omega).setCt
  · exact hlsp.frame fun q hq => o q fun x => by have := nu _ x; unfold AreaGc at this; have := LspOwn.num hq; omega
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.front
