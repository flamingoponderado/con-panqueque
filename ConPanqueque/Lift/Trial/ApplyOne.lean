import ConPanqueque.Lift.Trial.CvPi

/-!
# Trial: `apply`

**`apply_wp`**: `apply` is the model's `applyAll2` at one argument.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State K VOK VRec rowD applyAll2 applyHead2 forceThunk2 whnfCore2 mkApp2 frMake betaTarget2 peelLams2)

variable {σ : Type}

theorem betaTarget2_zero (fs : State) (bn : Nat) : betaTarget2 fs bn 0 = (0, bn) := by
  unfold betaTarget2
  have : peelLams2 fs 0 bn = (0, bn) := by unfold peelLams2; rfl
  rw [this]
  dsimp only
  split
  · rfl
  · rfl

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

set_option maxHeartbeats 2000000 in
/-- **`apply`** is the model's `applyAll2` at one argument. -/
theorem apply_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {f a : Nat} (hf : VOK fs f) (ha : VOK fs a) :
    wp (Fd C Nm.prog (nm [97, 112, 112, 108, 121]) [I.V f, I.V a]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => applyAll2 ops (Sx i.1) i.2 f [a]) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  unfold Fd; rw [Nm.F_apply hctx]
  show wp (Nm.l_apply C _ _) _ _ _
  dsimp only [Nm.l_apply, Nm.s_apply]
  obtain ⟨r1, t1, hr1, ht1, -, k13, -⟩ := h.tag hf
  have hk1 : (rowD fs f).kind = r1.kind := by rw [NM.L2.rowD_of hr1]
  refine wp_ev (a := t1) (by exact ht1) (wp_retS (wp_seqM (fun vs s2 => ∃ ty2 I2 fs2 f2, vs = [I2.V f2, I.V a] ∧
    EStep L T nn ty b s.mem s.ffi I fs ty2 s2 I2 fs2 ∧ s2.clock ≤ N ∧ VOK fs2 f2 ∧ Runs (fun i => forceThunk2 (whnfCore2 ops (Sx i.1) i.2 true) f) fs f2 fs2) ?_ ?_))
  · refine wp_ite (fun q => ?_) fun q => ?_
    · rw [Fd_whnf_core hctx]
      refine wp_callC (N := N) hN (fun hl => hW ty b s.dec I fs f hl h.dec hf) ?_
      rintro _ s2 hc ⟨f2, fs2, I2, ty2, ⟨q1, q2, rfl⟩, q3⟩
      exact wp_pure ⟨ty2, I2, fs2, f2, rfl, q3, hc, q2, runs_force (.inl ⟨by rw [hk1]; exact k13.mp q, q1⟩)⟩
    · exact wp_pure ⟨ty, I, fs, f, rfl, .refl h, hN, hf, runs_force (.inr ⟨by rw [hk1]; exact fun c => q (k13.mpr c), rfl, rfl⟩)⟩
  rintro _ s2 ⟨ty2, I2, fs2, f2, rfl, h2, hc2, v2, run2⟩
  have a2 := vokUp h2.le ha
  rw [← h2.ext.V a ha.2]
  obtain ⟨r2, t2, hr2, ht2, k8, -⟩ := h2.pre.tag v2
  have hk : (rowD fs2 f2).kind = r2.kind := by rw [NM.L2.rowD_of hr2]
  have nil : ∀ {v : Nat} {fs3 : State}, Runs (fun i => applyAll2 ops (Sx i.1) i.2 v []) fs3 v fs3 := (Runs.pure _ _).eq fun n => by rw [applyAll2_nil]
  refine wp_ev (a := t2) (by exact ht2) (wp_seqS (wp_ite (fun q => ?_) fun q => wp_pure ?_))
  · -- a closure
    obtain ⟨nd, frm, rfl⟩ := NM.L2.row_lam_of_kind (k8.mp q)
    obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h2.pre
    obtain ⟨S2, F2, hM⟩ := hp.evm.mach
    obtain ⟨c1, c2, hnd, hfr⟩ := hM.vclo v2.1 hr2
    obtain ⟨⟨en, tn, bn, hen, hrow⟩, frr, hfrr, -⟩ := hp.wf.rows f2 _ hr2
    have hnr := (hp.evm.nod.row nd en hen).row
    rw [hrow] at hnr
    obtain ⟨-, -, n3, -, n5⟩ := hnr
    obtain ⟨eb, heb⟩ : ∃ eb, fs2.nodes[bn]? = some eb := ⟨_, Array.getElem?_eq_getElem (hp.evm.nod.sz ▸ n5)⟩
    have hdomC : ∀ x : W, x.toNat % 8 = 0 → AreaC x → C.dom x = true := fun x a1 a2 => hp.evc.dom x a1 (.inl a2)
    refine wp_ev (a := I2.N nd) (by exact c1) (wp_ev (a := I2.N bn) (by exact n3) (wp_ev (a := I2.F frm) (by exact c2) (wp_popS ?_)))
    refine wp_callC (N := N) hc2 (Q' := FrGot C s2 I2 S2 nn fs2 ty2 (frMake frm bn [a] fs2))
      (fun _ => fr_open_wp (s := St.dec s2) (S := S2) hV.reg hV.far hp.evc.hX hM hp.evm.far hT hp.evm.frc hp.evm.hint hdomC hp.evm.nod hfrr heb a2.2 (Nat.pos_iff_ne_zero.mp a2.1)) ?_
    intro x s4 hc4 hg
    refine wp_popS ?_
    rw [Fd_evalw hctx]
    refine wp_callC (N := N) hc4 (fun _ => beta_body hops hV hE h2.pre hfrr n5 (fun x hx => by rw [List.mem_singleton.mp hx]; exact a2.2) hg rfl rfl) ?_
    rintro _ s5 hc5 ⟨v, fs3, I3, ty3, ⟨⟨g, fsm, q1, q2, q3⟩, rfl⟩, q5⟩
    refine wp_pure ⟨v, fs3, I3, ty3, ⟨runs_cons run2 (runs_beta (rest := []) (v := v) (fs2 := fs3) hr2 hen hrow (g := g) (fs1 := fsm) ?_ ?_ ?_), q3, rfl⟩, h2.trans q5⟩
    · rw [List.length_nil, betaTarget2_zero]; exact q1
    · rw [List.length_nil, betaTarget2_zero]; exact q2
    · rw [List.drop_nil]; exact nil
  · -- a neutral application
    refine wp_callC (N := N) hc2 (fun _ => mk_app1_eng (s := s2.dec) hV h2.pre.dec v2 a2) ?_
    rintro _ s3 hc3 ⟨v, fs3, I3, ty3, ⟨q1, q2, rfl⟩, q3⟩
    exact wp_pure ⟨v, fs3, I3, ty3, ⟨runs_cons run2 (runs_spine (by rw [hk]; exact fun c => q (k8.mpr c)) q1), q2, rfl⟩, h2.trans q3⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.apply_wp
