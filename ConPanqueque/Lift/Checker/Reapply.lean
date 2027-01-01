import ConPanqueque.Lift.Checker.Apply

/-!
# the arguments of a spine applied to another head (`reapply`)

The arguments are read in place, from the pool: the caller pins the pool (`EPre.pin`) and takes the pin off afterwards (`EStep.unpin`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FCell AtomOps Atoms VRec NEnt K VOK rowD applyAll2)

variable {σ : Type}

theorem Fd_apply_all (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) :
    Fd (σ := σ) C Nm.prog (nm [97, 112, 112, 108, 121, 95, 97, 108, 108]) [a0, a1, a2] = Nm.l_apply_all C a0 a1 a2 := by
  unfold Fd; rw [Nm.F_apply_all h]; rfl

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

theorem EvM.reghost {cells : Array FCell} {ty' : Gh} {m : W → W} {φ : HolFfiState σ} (h : EvM L cells nn ty b m φ I fs)
    (hm : ∀ S F, Mach C m I S F cells nn fs ty → Mach C m I S F cells nn fs ty') : EvM L cells nn ty' b m φ I fs :=
  ⟨by obtain ⟨S, F, q⟩ := h.mach; exact ⟨S, F, hm S F q⟩, h.far, h.frc, h.nod, h.lc, h.kv, h.lvl, h.ss, h.hint⟩

/-- The columns do not name the pool. -/
theorem Cols.repool {g : Gh} {m : W → W} {sp : Nat} {p : W → W} (h : Cols C g m I fs) : Cols C (g.pin sp p) m I fs := { h with }

/-- **Pinning the pool as it is.**  With it, the arguments of every spine are arguments that a call leaves alone. -/
theorem EPre.pin (h : EPre L T nn ty b s I fs) : ∃ sp p, EPre L T nn (ty.pin sp p) b s I fs ∧ ty.sp ≤ sp ∧
    (∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * ty.sp → p a = ty.pool a) ∧
    ∀ v hd as, 0 < v → fs.vals[v]? = some (.app hd as) → ∃ w w', ld32 C s.mem (I.V v <<< (5 : Nat)) = some w ∧
      ld32 C s.mem (I.V v <<< (5 : Nat) + 20) = some w' ∧ w' >>> (16 : Nat) = BitVec.ofNat 64 as.length ∧ ArgSrc C sp b s.mem I (w <<< (2 : Nat)) as := by
  obtain ⟨⟨cells, h1, h2⟩, h3, h4⟩ := h
  obtain ⟨S, F, hM⟩ := h1.evm.mach
  have hsp1 := hM.st.val.sp1
  have hp : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * S.sp → ld32 C s.mem a = some ((ld32 C s.mem a).getD 0) := by
    intro a a1 a2 a3
    have q := align8_toNat a
    rw [ld32_eq C _ a1, ite_eq_left (hM.st.val.dom.pool _ (by omega) (by omega) (by omega))]; rfl
  refine ⟨S.sp, fun a => (ld32 C s.mem a).getD 0, ⟨⟨cells, ⟨⟨⟨S, F, hM.pin _ hp⟩, h1.evm.far, h1.evm.frc, h1.evm.nod, h1.evm.lc, h1.evm.kv, h1.evm.lvl,
    h1.evm.ss, h1.evm.hint⟩, h1.evc, h1.top, h1.wf, h1.cok⟩, h2⟩, h3.repool, T.pool h4⟩, hM.pool.le, fun a a1 a2 a3 => ?_, fun v hd as v0 hv => ?_⟩
  · show (ld32 C s.mem a).getD 0 = _
    rw [hM.pool.rd a a1 a2 a3]; rfl
  · have hl := (Array.getElem?_eq_some_iff.mp hv).1
    have v1 := hM.st.vf.ids.V_lo v v0 hl
    have hrow := hM.st.val.rows (I.V v) (by omega) (hM.st.vf.lt v v0 hl)
    rw [hM.st.vf.row v _ v0 hv] at hrow
    obtain ⟨p, p1, p2, p3, -, -, -, p4, ⟨w, w1, w2⟩, p5, -⟩ := hrow
    rw [List.length_map] at p2 w2
    have e : (p <<< (2 : Nat)).toNat = 4 * p.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    exact ⟨p, w, p3, w1, w2, ⟨by omega, by rw [List.length_map]; omega, p5⟩, .inl (by omega)⟩

/-- **The pin taken off.** -/
theorem EStep.unpin {sp : Nat} {p : W → W} {m : W → W} {φ : HolFfiState σ} {ty' : Gh} {s' : St σ} {I' : IdMap} {fs' : NM.L2.State}
    (hs : ty.sp ≤ sp) (hp : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * ty.sp → p a = ty.pool a)
    (h : EStep L T nn (ty.pin sp p) b m φ I fs ty' s' I' fs') : EStep L T nn ty b m φ I fs (ty'.pin ty.sp ty.pool) s' I' fs' := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨g1, g2⟩, ⟨⟨cells, q1, q2⟩, q3, q4⟩, h7⟩ := h
  have g1 : ty'.sp = sp := g1
  have g2 : ty'.pool = ⟨p, ty.pool.ms⟩ := g2
  refine ⟨h1, h2, h3, h4, h5, ⟨rfl, by show Pinned.mk ty.pool.w ty'.pool.ms = ty.pool; rw [g2]⟩, ⟨⟨cells, ⟨q1.evm.reghost fun S F hM => { hM with col := ⟨hM.col.rd, hM.col.zero, hM.col.lrd⟩, pool := ?_ }, q1.evc, q1.top, q1.wf, q1.cok⟩, q2⟩, q3.repool, T.pool q4⟩, h7⟩
  refine ⟨Nat.le_trans hs (g1 ▸ hM.pool.le), fun a a1 a2 a3 => ?_⟩
  have a3 : a.toNat < 4 * ty.sp := a3
  rw [hM.pool.rd a a1 a2 (by omega), g2]; exact congrArg some (hp a a1 a2 a3)

theorem ERes.unpin {sp : Nat} {p : W → W} {m : W → W} {φ : HolFfiState σ} {P : Nat → NM.L2.State → IdMap → Prop} {s' : St σ}
    (hs : ty.sp ≤ sp) (hp : ∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * ty.sp → p a = ty.pool a)
    (h : ERes L T nn (ty.pin sp p) b m φ I fs P s') : ERes L T nn ty b m φ I fs P s' := by
  obtain ⟨v, fs', I', ty', h1, h2⟩ := h
  exact ⟨v, fs', I', _, h1, h2.unpin hs hp⟩

/-- The arguments of a row that is a spine, none otherwise. -/
def argsD (fs : NM.L2.State) (v : Nat) : List Nat := match fs.vals[v]? with | some (.app _ as) => as | _ => []

/-- The arguments of a spine are values. -/
theorem args_ok (hwf : fs.WF) {v : Nat} (hv : v < fs.vals.size) : ∀ x ∈ argsD fs v, VOK fs x := by
  unfold argsD
  split
  · rename_i hd as hr
    obtain ⟨⟨-, ha⟩, -⟩ := hwf.rows v _ hr
    exact fun x hx => ⟨(ha x hx).1, Nat.lt_trans (ha x hx).2 hv⟩
  · exact fun x hx => nomatch hx

/-- **`reapply`** applies the head to the arguments of the old spine. -/
theorem reapply_wp (hctx : CtxOK C Nm.prog Nm.exns) (hops : ops.OK) (hV : EnvN L)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt L cells nn ty wr N (lEval C wr))
    {N : Nat} (hW : WhAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {f v : Nat} (hf : VOK fs f) (hv : VOK fs v) :
    wp (Nm.l_reapply C (I.V f) (I.V v)) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => applyAll2 ops (Sx i.1) i.2 f (argsD fs v)) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  obtain ⟨r, t, hr, ht, -, -, k11, -⟩ := h.tag hv
  dsimp only [Nm.l_reapply, Nm.s_reapply]
  refine wp_ev (a := t) (by exact ht) (wp_ite (fun q => wp_pure ?_) fun q => ?_)
  · have ha : argsD fs v = [] := by
      unfold argsD; rw [hr]
      cases r with
      | app hd as => exact absurd (k11.mpr rfl) q
      | _ => rfl
    rw [ha]
    exact ⟨f, fs, I, ty, ⟨(Runs.pure _ _).eq fun n => by rw [applyAll2_nil], hf, rfl⟩, EStep.refl h⟩
  · obtain ⟨hd, as, rfl⟩ : ∃ hd as, r = .app hd as := by
      have := k11.mp (Decidable.byContradiction q)
      cases r <;> first | exact ⟨_, _, rfl⟩ | exact absurd this (by simp [VRec.kind])
    have ha : argsD fs v = as := by unfold argsD; rw [hr]
    obtain ⟨sp, p, h1, h2, h3, h4⟩ := h.pin
    obtain ⟨w, w', q1, q2, q3, q4⟩ := h4 v hd as hv.1 hr
    refine wp_ev (a := w) (by exact q1) (wp_ev (a := w') (by exact q2) (wp_retS ?_))
    rw [Fd_apply_all hctx, q3, ← ha]
    refine wp_call ((apply_all_wp (s := s.dec) hctx hops hV hE hW (Nat.le_trans (Nat.sub_le _ _) hN) h1.dec hf (args_ok h.wf hv.2) (by rw [ha]; exact q4)).imp ?_
      fun _ _ _ x => wp_throw x)
    exact fun x s' hx => wp_pure (hx.unpin h2 h3)

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.reapply_wp
