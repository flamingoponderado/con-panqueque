import ConPanqueque.Lift.Checker.Restart
import ConPanqueque.Lift.Checker.RecInst

/-!
# a list of names is made between two texts

**`FInv.addN`**: `ll_mk` with a list of names keeps the engine's invariant, and the store knows the new list.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)
open Classical in
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK CtOK' kindOf Bnd NR RowOf PlainC typeLeaf2 Carry EnvLe)
open ConPanqueque.Lift.Memo (relName ld32_congr align8_toNat addK lo32_small ne_of_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (State Atoms CTab LitCfg LvlCmp RuleEnt peelN sortOf nodeRow NEnt typeLeaf2)
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM (typeLeaf headLeaf headLeafH piCount TLeaf hintRank)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK CtOK' kindOf Bnd NR RowOf PlainC typeLeaf2 TLR Carry EnvLe sortOf hintReg)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty ty' : Gh} {b b' : W} {s s' : St σ} {I I' : IdMap} {fs fs' g : State} {l : List (Nat × Nat)} {c c' : Lsp}

/-- **More atoms keep the invariant**, with more lists of names. -/
theorem FInv.atomsN {S' : SPar} (hK' : S'.keep = S.keep) (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hmc : ∀ q, AreaGc q → s'.mem q = s.mem q)
    (hx : fs.atoms.Ext fs'.atoms) (hin : fs'.atoms.Inj) (e1 : fs'.nodes = fs.nodes) (e2 : fs'.ct = fs.ct) (e3 : fs'.cfg = fs.cfg) (e5 : fs'.vals = fs.vals) (e6 : fs'.frames = fs.frames) (e7 : fs'.c = fs.c) (e4 : I'.N = I.N)
    (hp : EPre (lvlSvc hctx hA.domL hX slot S') (recSvc hctx hA hX slot S' Lp Rl nn cmp l c) nn ty' b s' I' fs') :
    FInv hctx hA hX slot cmp B nnm env S' Lp Rl nn ty' b s' I' fs' g l c := by
  have hm : ∀ q, AreaG q → s'.mem q = s.mem q := fun q hq => hmc q hq.c
  have hw := h.pre.wf
  have hnm : fs'.atoms.name = fs.atoms.name := hx.name
  have okc : NodesOK fs.atoms fs.nodes := hw.nodes
  have ab : ∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n := fun n hn => by
    obtain ⟨cells, hp0, -⟩ := h.pre.far
    obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [hp0.evm.nod.sz]; exact hn)⟩
    exact (NM.L2.absN_ext okc hx (fun _ _ q => q) n e he)
  have ct : CtOK env fs' := by
    have hle : fs.Le { fs with atoms := fs'.atoms } := (hw.setAtoms hx).1
    have := CtOK.mono (env := env) (s := fs) h.ct hw hle
    unfold CtOK at this ⊢
    rw [e1, e2, e3]; exact this
  obtain ⟨cells, hp1, -⟩ := hp.far
  have hJ := hp.tab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hJ
  have hK : Kinds C s'.mem fs.atoms env := by
    have := kinds_of hct ct.kind
    unfold Kinds at this ⊢; rw [hnm] at this; exact this
  have nod : NodeRep C s'.mem I nn fs.nodes := by
    have q := hp1.evm.nod
    rw [e1] at q
    refine ⟨q.sz, q.cap, by rw [← e4]; exact q.lo, by rw [← e4]; exact q.al, fun n e he => ?_, by rw [← e4]; exact q.ovf, by rw [← e4]; exact q.far, by rw [← e4]; exact q.rng⟩
    obtain ⟨r1, r2, r3⟩ := q.row n e he
    rw [e4] at r1 r2 r3
    refine ⟨?_, r2, r3⟩
    generalize e.row = r at r1 ⊢
    cases r <;> (simp only [NRow] at r1 ⊢; (try rw [e4] at r1); exact r1)
  have zz : ld8 C s'.mem ((2147483648 : W) + 12) = some 0 :=
    (ld8_congr (hm _ (by unfold AreaG; have e : (align8 ((2147483648 : W) + 12)).toNat = 2147483656 := by decide
                         omega))).trans h.z
  have mn : ∀ q : W, 2 ^ 31 ≤ q.toNat → q.toNat < 2 ^ 32 → s'.mem q = s.mem q := fun q q1 q2 => hmc q (by unfold AreaGc; omega)
  have hden : Nd.DenC C s'.mem fs.atoms B := fun N h1 h2 h0 => (h.dens N h1 h2 h0).imp fun _ => Nd.den_mem mn
  have hbk : ∀ N t, Den C s'.mem fs'.atoms B N t → Den C s'.mem fs.atoms B N t := fun _ _ => Nd.den_back2 zz hden (.refl _) hx
  have mn' : ∀ {N t}, Den C s'.mem fs.atoms B N t → Den C s.mem fs.atoms B N t := Nd.den_mem fun q q1 q2 => (mn q q1 q2).symm
  have hF : FrS C s'.mem fs'.atoms B env := (h.fr.same hA h.bN (fun q hq => hm q hq.g) hK (fun _ q => q) rfl rfl rfl).atoms hbk (fun _ _ q => q.keep hx (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) hnm
  refine ⟨hp, hF, ct, hin, by rw [e1, hK']; exact h.lt, h.nam.move hnm fun q q1 q2 => hm q (by unfold AreaG; omega), by have := h.room; unfold NameRoom at this ⊢; rw [hnm]; exact this,
    h.cin.keep (hm _ (by unfold AreaG; decide)) fun q q1 q2 => hm q (by unfold AreaG; omega), ?_, by rw [e2]; exact h.tbl0, h.bB, by rw [e4]; exact h.hi, by rw [e4]; exact h.mono,
    fun N h1 h2 h0 => by rw [hK']; exact (h.den N h1 h2 h0).imp fun _ hd => (Nd.den_mem mn hd).keep (cutN_mono hx) (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun N t hd => by rw [e4]; exact h.sur N t (mn' (hbk N t hd)),
    by
      obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
      exact ⟨cnt, ps, n, P, sl, hn, q.move hA (fun q hq => hm q hq.g) (fun q q1 q2 => .inl (mn q q1 (by omega))) hnm ⟨hx.nl, hx.lvl⟩ ⟨hx.nls, hx.lvls⟩ (fun N t hd => mn' (hbk N t hd)) hF.dep.ok fun _ x => x⟩, zz, h.cano.mem mn, ⟨h.near.atoms.trans hx, fun n e q => by rw [e1]; exact h.near.nodes n e q, e5.trans h.near.vals, e6.trans h.near.frames, e7.trans h.near.c⟩, h.car, h.drop.same hφ, h.stat.same hφ,
    h.xo.keep hA fun q hq => hm q hq.g, by rw [e2]; exact h.rul.keep (hm _ (by unfold AreaG; decide)), by rw [hm _ (by unfold AreaG; decide)]; exact h.cxn,
    h.core.step (fun q hq => hmc q hq.c) (.refl _) (.of hx) (Nat.le_refl _) fun _ _ q => (Nd.den_mem mn q).keep hx (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro c0 h0 hk
    rw [e2] at hk ⊢
    rw [typeLeaf_nodes (s := fs) (t := fs') e1]
    exact h.tok c0 h0 hk

/-- **A new list of names keeps the engine's invariant.** -/
theorem FInv.addN (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {p : W} {xs : List Nat} (hp : ArgsAt C s.mem p (xs.map nw)) (hxs : ∀ x ∈ xs, x < 2 ^ 28) (hlen : xs.length < 2 ^ 28)
    (p1 : 94489280512 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 148176371712 ∨ (171798691840 ≤ p.toNat ∧ p.toNat + 4 * xs.length ≤ 335007449088)) :
    wp (Nm.l_ll_mk C p (nw xs.length) 1) (fun w s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ LlOwn q → s'.mem q = s.mem q) ∧ ∃ j a', w = nw j ∧ j < 2 ^ 26 ∧ MoreLs fs.atoms a' ∧
      FInv hctx hA hX slot cmp B nnm env (S.add j (xs.map fs.atoms.name) s'.mem) Lp Rl nn ty b s' I { fs with atoms := a' } g l c) X s := by
  refine (names_wp hA.domL hX h.pre.rep h.drop h.room hp hxs hlen p1 p2).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨hφ, o, j, a', rfl, j26, hm, hR⟩
  refine ⟨hφ, o, j, a', rfl, j26, hm, ?_⟩
  have la : ∀ q, LlOwn q → LvA q := fun q x => .inr (.inl x.ls)
  have og : ∀ q, AreaGc q → s'.mem q = s.mem q := fun q hq => o q fun x => by have := (la q x).num; unfold AreaGc at hq; omega
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, hcfg⟩, hmo⟩, hcls⟩, -⟩, -⟩ := h.pre.tab
  obtain ⟨Sv, F, hM⟩ := hp0.evm.mach
  have hR := hR s'.mem
  refine FInv.atomsN (S := S) (S' := S.add j (xs.map fs.atoms.name) s'.mem) rfl h (fs' := { fs with atoms := a' }) (I' := I) hφ og hm.ext (hm.inj h.inj) rfl rfl rfl rfl rfl rfl rfl ?_
  have oc : ∀ q : W, 94489280512 ≤ q.toNat → q.toNat < 105226698752 → s'.mem q = s.mem q := fun q q1 q2 => o q fun x => by have := (la q x).num; omega
  have hct' : CtTab C (S.add j (xs.map fs.atoms.name) s'.mem) Lp Rl nn s'.mem I a' fs.ct := fun c' h' => by
    obtain ⟨w, w1, q⟩ := hct c' h'
    have hw := q.lt
    refine ⟨w, (ld32_congr (by have := cxC_nat h'; unfold cxC at this; omega) (oc _ ?_ ?_)).trans w1, ?_⟩
    · have := cxC_nat h'; have := align8_toNat (cxC c'); unfold cxC at *; omega
    · have := cxC_nat h'; have := align8_toNat (cxC c'); unfold cxC at *; omega
    refine q.keep (Nat.le_of_eq (congrArg BitVec.toNat ((og _ (by unfold AreaGc; decide)).trans (hcfg.fe _ (by unfold AreaGc; decide))).symm)) (fun _ _ => .inl) hm.ext (fun k k1 k2 _ => ?_) (fun k k1 => ?_) (fun q q1 q2 q3 => ?_) (ld64_congr' ?_)
    · have := ctA hw k1; have := align8_toNat (94489280512 + w <<< (7 : Nat) + k)
      exact ld32_congr (by omega) (oc _ (by omega) (by omega))
    · have := ctA hw (k := k) (by omega); have := align8_toNat (94489280512 + w <<< (7 : Nat) + k)
      exact ld8_congr (oc _ (by omega) (by omega))
    · have := align8_toNat q
      exact ld32_congr q1 (oc _ (by omega) (by omega))
    · have := ctA hw (k := 56) (by decide); have e56 : (56 : W).toNat = 56 := rfl
      exact oc _ (by omega) (by omega)
  refine EPre.front (S' := S.add j (xs.map fs.atoms.name) s'.mem) (envN_of hA) h.pre hφ (fun q q1 q2 q3 => o q fun x => q3 (la q x)) (hp0.evm.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun q hq' => ?_) hm.ext hR hct' ⟨?_, fun _ _ => rfl⟩ ?_ ?_
  · unfold AreaN at hq'
    exact o q fun x => by have := (la q x).num; omega
  · refine CfgTab.move hcfg.toCfgTab hφ hm.ext (fun q hq' => ?_) rfl rfl rfl rfl rfl
    unfold AreaCf at hq'
    exact o q fun x => by have := (la q x).num; omega
  · refine ⟨hmo.cnt, fun x y hx hy => ?_, hmo.lpLt, hmo.zero⟩
    obtain ⟨_, _, g1⟩ := hct' x hx
    obtain ⟨_, _, g2⟩ := hct' y hy
    exact names_iff hR.1 (by rw [hm.ext.name]; exact h.inj.name) (hR.2.1 _ _ g1.lps.2) (hR.2.1 _ _ g2.lps.2)
  · have ec : ∀ x, x < 2 ^ 27 → ld32 C s'.mem (98784247808 + nw x <<< (2 : Nat)) = ld32 C s.mem (98784247808 + nw x <<< (2 : Nat)) := fun x hx => by
      have a1 := cxC_nat hx; have a2 := align8_toNat (cxC x); unfold cxC at a1 a2
      exact ld32_congr (by omega) (oc _ (by omega) (by omega))
    refine ⟨⟨fun _ _ => rfl, h.tbl0⟩, h.tok, fun x w hx z w1 => ⟨(ec x hx).trans w1, ?_⟩, fun x _ z1 z2 => absurd z1 z2, fun x y w hx hy z1 z2 w1 w2 => hcls.ci x y w hx hy z1 z2 ((ec x hx).symm.trans w1) ((ec y hy).symm.trans w2), ?_⟩
    · obtain ⟨w', w1', q⟩ := hct x hx
      obtain rfl : w = w' := Option.some.inj (w1.symm.trans w1')
      have := ctA q.lt (k := 2) (by decide); have := align8_toNat (94489280512 + w <<< (7 : Nat) + 2); have : (2 : W).toNat = 2 := rfl; have := q.lt
      exact ld8_congr (oc _ (by omega) (by omega))
    · exact hcls.ar
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.FInv.addN
