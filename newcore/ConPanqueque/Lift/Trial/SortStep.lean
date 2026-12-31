import ConPanqueque.Lift.Trial.XeSort
import ConPanqueque.Lift.Trial.RecInst

/-!
# Trial: the type of an axiom is a type

**`sort_step_wp`**: `xe_sort_of` at a closed term of the environment is the model's judgement `Ty2`, and the invariant of the driver holds after it.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche ConLeche.Model
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN NodesOK CtOK Bnd NR Carry EnvLe Ty2 recStart Snap)

variable {σ : Type}

/-- **From the engine's run to the model's judgement.** -/
theorem ty_of_sort {slot : Nat → Nat → Nat} {cmp : LvlCmp} {env : Env} {fs fs' : State} {t : Expr} {tn l : Nat} (hg : NM.tyB env t = true) (hct : CtOK env fs)
    (ht : NR fs tn t) (h : SortRun slot cmp tn (recStart fs) l fs') : ∃ seg, Ty2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs fs' t seg := by
  obtain ⟨f0, fs1, T, fs2, h1, h2, h3⟩ := h
  have q : Runs (fun i => NM.L2.engineTy2 (towF slot cmp i) (towWh slot cmp i) tn) (recStart fs) l fs' := runs_lf h1 (h2.bind h3)
  obtain ⟨N, seg, mh, mhl, q⟩ := q
  exact ⟨seg, hg, tn, N, N, N, l, mh ++ [], hct, ht, q (N, N) (Nat.le_refl _) (Nat.le_refl _) []⟩

/-- **A judgement continues the chain.** -/
theorem ty_carry {slot : Nat → Nat → Nat} {cmp : LvlCmp} (hcmp : cmp.OK) {env : Env} {g fs0 fs' : State} {t : Expr} {seg : List Snap}
    (hr : Ty2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs0 fs' t seg) (hb : Bnd g fs0) (hc : ∃ t, Carry env g t) : ∃ t, Carry env fs' t := by
  obtain ⟨t, hc⟩ := hc
  obtain ⟨hI0, t0, -, -, hT0⟩ := hb.rel hc
  obtain ⟨_, _, _, st', -, -, -, -, hI, hT⟩ := NM.L2.ty2_run (lvlOps_ok slot) (lvlOps_keepsInj slot) (lvlInst_ok slot) litOps_ok lvlLo_ok hcmp hr hI0 hT0 (fun j => seg[j - t0.clk]?)
    fun i x hx => by show seg[t0.clk + i - t0.clk]? = _; rw [Nat.add_sub_cancel_left]; exact hx
  exact ⟨st', hI, env, EnvLe.refl _, hT⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

set_option maxRecDepth 4000 in
theorem sort_step_wp (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {tn : Nat} (ht : tn < nn) (hg : NM.tyB env (absN fs.atoms fs.nodes tn) = true) :
    wp (Fd C Nm.prog (nm [120, 101, 95, 115, 111, 114, 116, 95, 111, 102]) [I.N tn]) (fun _ s' => SameF s.ffi s'.ffi ∧ (∀ q, AreaG q → ¬ XoR q → s'.mem q = s.mem q) ∧
      ∃ fs' I' ty' b' c' S' seg, I'.N = I.N ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ n, n < nn → NR fs' n (absN fs.atoms fs.nodes n)) ∧ Bnd g fs ∧
        Ty2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs fs' (absN fs.atoms fs.nodes tn) seg ∧ S'.nm = S.nm ∧ FInv hctx hA hX slot cmp B nnm env S' Lp Rl nn ty' b' s' I' fs' fs' [] c') X s := by
  refine (xe_sort_of_wp hcmp hX1 hXp h ht (NM.tyB_sound hg).2.1).imp (fun w s' q => ?_) fun _ _ _ x => x
  obtain ⟨a1, a2, -, k, fs', I', ty', b', c', S1, s1, -, -, hr, e1, e2, e3, e4, e5, h1, e6, e60, e7, e8, hp⟩ := q
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have hw := h.pre.wf
  have nr : ∀ n, n < nn → NR fs n (absN fs.atoms fs.nodes n) := fun n hn => ⟨by rw [hp0.evm.nod.sz]; exact hn, rfl⟩
  obtain ⟨seg, hT⟩ := ty_of_sort (cmp := cmp) hg h.ct (nr tn ht) hr
  have hb : Bnd g fs := h.near.bnd (.keep (.refl _) (fun _ _ x => x) rfl rfl rfl hw h.inj)
  have hx : (cutN fs.atoms S1.keep).Ext fs'.atoms := (cutN_ext _ _).trans e1
  exact ⟨a1, a2, fs', I', ty', b', c', S1, seg, e5, e2, e1.name, fun n hn => ⟨by rw [e2]; exact (nr n hn).1, by
      obtain ⟨e, he⟩ : ∃ e, fs.nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (nr n hn).1⟩
      rw [e2]; exact NM.L2.absN_ext hw.nodes e1 (fun _ _ x => x) n e he⟩, hb, hT, e60, h1.check e7 e8 hx e2 e3 e4 e5 hp (ty_carry hcmp hT hb h.car)⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.sort_step_wp
