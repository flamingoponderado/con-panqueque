import ConPanqueque.Lift.Checker.NmStep
import ConPanqueque.Lift.Checker.LnMisc

/-!
# a step of the level store or of the literals, and the driver's invariant

**`FInv.atoms`** (the steps of `FInv.check`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt NRec absN NodesOK CtOK CtOK' kindOf Bnd NR RowOf PlainC typeLeaf2 Carry EnvLe)

variable {σ : Type}

theorem AreaGc.nat {q : W} (h : AreaGc q) : ¬ AtA q := fun c => by
  unfold AreaGc at h
  rcases c with c | c
  · have := c.num; omega
  · have := c.num; have := c.nhl; omega

theorem AreaG.nat {q : W} (h : AreaG q) : ¬ AtA q := AreaGc.nat h.c

theorem cutN_mono {a a' : Atoms} (h : a.Ext a') {N : Nat} : (cutN a N).Ext (cutN a' N) :=
  ⟨h.nl, h.lvl, h.nls, h.lvls, h.nin, h.inst, h.name, fun k x q => ⟨⟨(h.lit k x q.1).1, q.2⟩, (h.lit k x q.1).2⟩⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty ty' : Gh} {b b' : W} {s s' : St σ} {I I' : IdMap} {fs fs' g : State} {l : List (Nat × Nat)} {c c' : Lsp}

/-- **A new level, list of levels, or literal keeps the invariant.** -/
theorem FInv.atoms (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) (hφ : SameF s.ffi s'.ffi) (hmc : ∀ q, AreaGc q → s'.mem q = s.mem q)
    (hx : fs.atoms.Ext fs'.atoms) (hin : fs'.atoms.Inj) (e1 : fs'.nodes = fs.nodes) (e2 : fs'.ct = fs.ct) (e3 : fs'.cfg = fs.cfg) (e5 : fs'.vals = fs.vals) (e6 : fs'.frames = fs.frames) (e7 : fs'.c = fs.c) (e4 : I'.N = I.N)
    (hp : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp l c) nn ty' b s' I' fs') :
    FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty' b s' I' fs' g l c := by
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
  refine ⟨hp, hF, ct, hin, by rw [e1]; exact h.lt, h.nam.move hnm fun q q1 q2 => hm q (by unfold AreaG; omega), by have := h.room; unfold NameRoom at this ⊢; rw [hnm]; exact this,
    h.cin.keep (hm _ (by unfold AreaG; decide)) fun q q1 q2 => hm q (by unfold AreaG; omega), ?_, by rw [e2]; exact h.tbl0, h.bB, by rw [e4]; exact h.hi, by rw [e4]; exact h.mono,
    fun N h1 h2 h0 => (h.den N h1 h2 h0).imp fun _ hd => (Nd.den_mem mn hd).keep (cutN_mono hx) (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun N t hd => by rw [e4]; exact h.sur N t (mn' (hbk N t hd)),
    by
      obtain ⟨cnt, ps, n, P, sl, hn, q⟩ := h.nd
      exact ⟨cnt, ps, n, P, sl, hn, q.move hA (fun q hq => hm q hq.g) (fun q q1 q2 => .inl (mn q q1 (by omega))) hnm ⟨hx.nl, hx.lvl⟩ ⟨hx.nls, hx.lvls⟩ (fun N t hd => mn' (hbk N t hd)) hF.dep.ok fun _ x => x⟩, zz, h.cano.mem mn, ⟨h.near.atoms.trans hx, fun n e q => by rw [e1]; exact h.near.nodes n e q, e5.trans h.near.vals, e6.trans h.near.frames, e7.trans h.near.c⟩, h.car, h.drop.same hφ, h.stat.same hφ,
    h.xo.keep hA fun q hq => hm q hq.g, by rw [e2]; exact h.rul.keep (hm _ (by unfold AreaG; decide)), by rw [hm _ (by unfold AreaG; decide)]; exact h.cxn,
    h.core.step (fun q hq => hmc q hq.c) (.refl _) (.of hx) (Nat.le_refl _) fun _ _ q => (Nd.den_mem mn q).keep hx (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro c0 h0 hk
    rw [e2] at hk ⊢
    rw [typeLeaf_nodes (s := fs) (t := fs') e1]
    exact h.tok c0 h0 hk

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.FInv.atoms
