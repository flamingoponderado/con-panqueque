import ConPanqueque.Lift.Trial.InferRuns

/-!
# Trial: `infer(n, env, 0)`

**`ensure_sort_wp`**, **`infer_val_wp`** (the dispatch on the grade), **`infer0_wp`**: the cheap type of a node is the model's `inferIONode2`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr ne_of_toNat relName slot4 slot4_toNat slot4_shift lo32_small pair optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2 (FCell AtomOps InstOps LvlOps LvlCmp Atoms VRec FRec NRec K VOK TKey internV atomM whnf2 rowD nodeRow frLookup setT ensureSort2 memo2 getTyio2 putTyio2
  inferIONode2 nodeStepIO2 ioProj2 projType2 guard2 leaf2 fvdOf)

variable {σ : Type}

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A} {Sx : Nat → NM.L2.Steps}
  {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- Two steps, the first with other tables. -/
theorem EStep.trans' {T1 : RestSvc σ L.A} {m : W → W} {φ : HolFfiState σ} {s1 s2 : St σ} {I1 I2 : IdMap} {fs1 fs2 : NM.L2.State} {ty1 ty2 : Gh}
    (h : EStep L T1 nn ty b m φ I fs ty1 s1 I1 fs1) (h' : EStep L T nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) : EStep L T nn ty b m φ I fs ty2 s2 I2 fs2 :=
  ⟨h.sf.trans h'.sf, h.ext.trans h'.ext h.grow, h'.nodes.trans h.nodes, h.grow.trans h'.grow, h.le.trans h'.le,
    ⟨h'.gh.1.trans h.gh.1, h'.gh.2.trans h.gh.2⟩, h'.pre, fun a a1 a2 a3 => (h'.keep a a1 a2 a3).trans (h.keep a a1 a2 a3)⟩

/-- The depth of a frame. -/
theorem EPre.fdep (h : EPre L T nn ty b s I fs) {f : Nat} (hf : f < fs.frames.size) :
    ld32 C s.mem (I.F f <<< (3 : Nat) + 4) = some (nw (fvdOf fs f)) ∧ fvdOf fs f < fs.vals.size := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨dv, df, h1, -⟩ := hM.dep
  have e := (h1.eq h.wf).2 f hf
  rw [← e]
  refine ⟨h1.fw f hf, ?_⟩
  obtain ⟨fr, hfr⟩ := NM.L2.get_of_lt hf
  have h0 := NM.L2.lt_of_get h.wf.v0
  rw [h1.fr f fr hfr]
  have : depL dv fr.slots ≤ fs.vals.size - 1 := depL_le fun x hx => by
    have q := (h.wf.frames f fr hfr).2 x hx
    have := h1.le x q; omega
  omega

/-- `infer_val_io`. -/
def IoVAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Io : Nat × Nat → Nat → K Nat) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (v : Nat), s.clock < N → EPre L T nn ty b s I fs → VOK fs v →
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 105, 111]) [I.V v]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => Io i v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s

/-- `infer(n, env, 0)`. -/
def IoNAt (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (In : Nat × Nat → Nat → Nat → K Nat) (nn N : Nat) : Prop :=
  ∀ (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : NM.L2.State) (n f : Nat) (fr : FRec), s.clock < N → EPre L T nn ty b s I fs → n < nn → fs.frames[f]? = some fr →
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N n, I.F f, 0]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => In i n f) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s

/-- **`ensure_sort`**. -/
theorem ensure_sort_wp (hctx : CtxOK C Nm.prog Nm.exns) {N : Nat} (hWn : WnAt L T Sx nn N) (hN : s.clock ≤ N) (h : EPre L T nn ty b s I fs) {t : Nat} (ht : VOK fs t) :
    wp (Fd C Nm.prog (nm [101, 110, 115, 117, 114, 101, 95, 115, 111, 114, 116]) [I.V t]) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs
      (fun l fs' _ => Runs (fun k => ensureSort2 (fun v => whnf2 ops (Sx k.1) k.2 v) t) fs l fs' ∧ l < fs'.atoms.nl ∧ l < 2 ^ 32 ∧ x = nw l) s') X s := by
  have hX := h.evc.hX
  unfold Fd; rw [Nm.F_ensure_sort hctx]
  show wp (Nm.l_ensure_sort C (I.V t)) _ _ _
  dsimp only [Nm.l_ensure_sort, Nm.s_ensure_sort]
  rw [Fd_whnf hctx]
  have hr : fs.vals[t]? = some (fs.vals[t]'ht.2) := Array.getElem?_eq_getElem ht.2
  generalize fs.vals[t]'ht.2 = r at hr
  obtain ⟨g1, g2⟩ := h.vtag ht.1 hr
  have hrD : rowD fs t = r := NM.L2.rowD_of hr
  refine wp_ev (a := tagW r) (by exact g1) (wp_retS (wp_seqI (fun vs s' => ∃ w l fs1 I1 ty1, vs = [I1.V w, I.V t] ∧ s'.clock ≤ N ∧ EStep L T nn ty b s.mem s.ffi I fs ty1 s' I1 fs1 ∧ VOK fs1 w ∧
    (fs1.vals[w]? = some (.sort l) → Runs (fun k => ensureSort2 (fun v => whnf2 ops (Sx k.1) k.2 v) t) fs l fs1) ∧ (tagW (rowD fs1 w) = 1 → fs1.vals[w]? = some (.sort l))) (wp_ite (fun q1 => ?_) fun q1 => ?_) ?_))
  · refine wp_callC (N := N) hN (fun hc => hWn _ _ _ _ _ t hc h.dec ht) ?_
    rintro _ s1 hc1 ⟨w, fs1, I1, ty1, ⟨r1, hw, rfl⟩, st1⟩
    have hwr : fs1.vals[w]? = some (fs1.vals[w]'hw.2) := Array.getElem?_eq_getElem hw.2
    generalize fs1.vals[w]'hw.2 = rw' at hwr
    have hwD : rowD fs1 w = rw' := NM.L2.rowD_of hwr
    obtain ⟨-, g3⟩ := st1.pre.vtag hw.1 hwr
    have nos : ∀ l, rowD fs t ≠ .sort l := fun l e => q1 (by rw [← hrD, e]; rfl)
    have nop : ∀ l, fs1.vals[w]? = some (.sort l) → ∀ n f, rowD fs t ≠ .pi n f := fun l e n f ep => by
      obtain ⟨rfl, rfl⟩ := Runs.det r1 (runs0_wn_val (St := Sx) (ops := ops) (v := t) (fs := fs) (by rw [ep]; rfl))
      rw [hr] at e
      rw [hrD, Option.some.inj e] at ep; exact nomatch ep
    by_cases e : tagW rw' = 1
    · obtain ⟨l, rfl⟩ := tagW_sort g3 e
      exact wp_pure ⟨w, l, fs1, I1, ty1, rfl, hc1, st1, hw, fun q => runs_es_wh nos (nop l q) r1 (NM.L2.rowD_of q), fun _ => hwr⟩
    · exact wp_pure ⟨w, 0, fs1, I1, ty1, rfl, hc1, st1, hw, fun q => runs_es_wh nos (nop 0 q) r1 (NM.L2.rowD_of q), fun q => absurd (by rw [← hwD]; exact q) e⟩
  · obtain ⟨l, rfl⟩ := tagW_sort g2 (Decidable.byContradiction q1)
    exact wp_pure ⟨t, l, fs, I, ty, rfl, hN, EStep.refl h, ht, fun _ => runs_es_sort hrD, fun _ => hr⟩
  rintro _ s1 ⟨w, l, fs1, I1, ty1, rfl, hc1, st1, hw, run, hl⟩
  have hwr : fs1.vals[w]? = some (fs1.vals[w]'hw.2) := Array.getElem?_eq_getElem hw.2
  obtain ⟨g3, -⟩ := st1.pre.vtag hw.1 hwr
  rw [← NM.L2.rowD_of hwr] at g3
  refine wp_ev (a := tagW (rowD fs1 w)) (by exact g3) (wp_ite (fun _ => wp_throw (hX _ _)) fun q => ?_)
  have hs := hl (Decidable.byContradiction q)
  refine wp_ev (a := nw l) (by exact (st1.pre.vrow hw.1 hs rfl).1) (wp_pure ⟨l, fs1, I1, ty1, ⟨run hs, st1.pre.wf.rows _ _ hs, (st1.pre.vtag hw.1 hs).2, rfl⟩, st1⟩)
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {Sx : Nat → NM.L2.Steps} {Io : Nat × Nat → Nat → K Nat} {In : Nat × Nat → Nat → Nat → K Nat} {cmp : LvlCmp}
  {Tf : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {ch : W} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- **`infer_val`** at the cheap grade. -/
theorem infer_val_wp (hTy : TyIn C Tf) (hch : ch ≠ 0) {N : Nat} (hIo : IoVAt (lvlSvc hctx hD hX slot S) (Tf ch) Io nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s I fs)
    {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => Io i v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  unfold Fd; rw [Nm.F_infer_val hctx]
  show wp (Nm.l_infer_val C (I.V v)) _ _ _
  dsimp only [Nm.l_infer_val, Nm.s_infer_val]
  exact wp_ev (a := ch) (by exact h.chp hTy) (wp_ite (fun q => absurd q hch) fun _ => wp_retS (wp_callC (N := N) hN (fun hc => hIo _ _ _ _ _ v hc h.dec hv) fun x s' _ q => wp_pure q))

/-- **`infer_val_p`**: the value is typed at the cheap grade. -/
theorem infer_val_p_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hTy : TyIn C Tf) (h1 : ch = 0 ∨ ch = 1) {N : Nat} (hIo : IoVAt (lvlSvc hctx hD hX slot S) (Tf 1) Io nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 112]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun i => Io i v) fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  unfold Fd; rw [Nm.F_infer_val_p hctx]
  show wp (Nm.l_infer_val_p C (I.V v)) _ _ _
  dsimp only [Nm.l_infer_val_p, Nm.s_infer_val_p]
  refine wp_ev (a := ch) (by exact h.chp hTy) (wp_ite (fun q => ?_) fun q => ?_)
  · have q : ch = 0 := q
    subst q
    obtain ⟨g1, g2⟩ := h.grade hV hTy 1
    refine wp_upd (m := upd1 s.mem GCHP 1) (by exact g1) (wp_retS (wp_callC (N := N) (by exact hN) (fun hc => hIo _ _ _ _ _ v hc g2.pre.dec hv) ?_))
    rintro _ s1 hc1 ⟨r, fs1, I1, ty1, ⟨r1, hr, rfl⟩, st1⟩
    obtain ⟨g3, g4⟩ := st1.pre.grade hV hTy 0
    refine wp_upd (m := upd1 s1.mem GCHP 0) (by exact g3) (wp_pure ⟨r, fs1, I1, ty1, ⟨r1, hr, rfl⟩, ?_⟩)
    exact (g2.trans' st1).trans' g4
  · obtain rfl : ch = 1 := h1.resolve_left q
    exact wp_retS (wp_callC (N := N) hN (fun hc => hIo _ _ _ _ _ v hc h.dec hv) fun x s' _ q => wp_pure q)

set_option maxHeartbeats 8000000 in
/-- **`infer(n, env, 0)`** is the model's `inferIONode2`. -/
theorem infer0_wp (hcmp : cmp.OK) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hTy : TyIn C Tf) (hch : ch ≠ 0)
    (hE : ∀ (wr : Bool) (cells : Array FCell) (ty : Gh) (N : Nat), EvalAt (lvlSvc hctx hD hX slot S) cells nn ty wr N (lEval C wr))
    (hG : CfgIn C (Tf ch)) (hL : LeqIn C (Tf ch)) (hT : CtIn hctx hD hX slot S Lp Rl (Tf ch) nn)
    {N : Nat} (hWn : WnAt (lvlSvc hctx hD hX slot S) (Tf ch) Sx nn N) (hIo : IoVAt (lvlSvc hctx hD hX slot S) (Tf ch) Io nn N) (hIp : IoPAt (lvlSvc hctx hD hX slot S) (Tf ch) Io nn N)
    (hIn : IoNAt (lvlSvc hctx hD hX slot S) (Tf ch) In nn N) (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s I fs) {n f : Nat} {fr : FRec} (hn : n < nn)
    (hf : fs.frames[f]? = some fr) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I.N n, I.F f, 0]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun k => inferIONode2 (lvlOps slot) (leaf2 (lvlOps slot) lvlLo) k.1 (Io k) (nodeStepIO2 (lvlOps slot) lvlLo k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k)
        (ioProj2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Io k)) (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k))) n f)
        fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
  have hops := lvlOps_ok slot
  have hio := lvlInst_ok slot
  have hX' := h.evc.hX
  obtain ⟨e, he, heD, hrw, -, hat⟩ := h.node hn
  have hfl : f < fs.frames.size := (Array.getElem?_eq_some_iff.mp hf).1
  obtain ⟨cells, hq, -⟩ := id h.far
  obtain ⟨SS, FF, hM⟩ := hq.evm.mach
  unfold Fd; rw [Nm.F_infer hctx]
  show wp (Nm.l_infer C (I.N n) (I.F f) 0) _ _ _
  dsimp only [Nm.l_infer, Nm.s_infer]
  have main : ∀ t : W, ld8 C s.mem (I.N n <<< (4 : Nat) + 12) = some t → ((∃ a x hd, e.row = .app a x hd ∧ t = 4) ∨ (∃ a x, e.row = .lam a x ∧ t = 5) ∨ (∃ a x, e.row = .pi a x ∧ t = 6) ∨
      (∃ a x hd, e.row = .letE a x hd ∧ t = 7) ∨ ∃ a x c, e.row = .proj a x c ∧ t = 12) → wp (Nm.s_infer C (I.N n) (I.F f) 0).1 (fun x s' => ERes (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun k => inferIONode2 (lvlOps slot) (leaf2 (lvlOps slot) lvlLo) k.1 (Io k) (nodeStepIO2 (lvlOps slot) lvlLo k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k)
        (ioProj2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Io k)) (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k))) n f)
        fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := by
    intro t ht hrow
    have ht' : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 12 := by
      rcases hrow with ⟨_, _, _, _, q⟩ | ⟨_, _, _, q⟩ | ⟨_, _, _, q⟩ | ⟨_, _, _, _, q⟩ | ⟨_, _, _, _, q⟩ <;> simp [q]
    dsimp only [Nm.s_infer]
    refine wp_ev (a := t) (by exact ht) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show t ≤ 3 from q) (by rcases ht' with rfl | rfl | rfl | rfl | rfl <;> decide)) fun _ => wp_pure ?_)))
    refine wp_seqI (fun vs s' => s = s' ∧ vs = [t, I.N n <<< (4 : Nat), I.N n, I.F f, 0]) (wp_ite (fun q => wp_ite (fun q' => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
    · have q : 8 ≤ t := q
      have q' : t ≠ 12 := q'
      rcases ht' with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd q (by decide) | exact absurd rfl q'
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_callC (N := N) hN (fun _ => fr_for_eng hV h.dec hf hn) ?_
    rintro _ s1 hc1 ⟨g, fs1, I1, ty1, ⟨⟨e1, fr1, hg⟩, rfl⟩, st1⟩
    have hgl : g < fs1.frames.size := (Array.getElem?_eq_some_iff.mp hg).1
    have eN : I.N = I1.N := st1.ext.N.symm
    have he1 : fs1.nodes[n]? = some e := by rw [st1.nodes]; exact he
    refine wp_popS (wp_seqI (fun vs s' => ((∃ a x, e.row = .pi a x ∧ t = 6) ∨ ∃ a x c, e.row = .proj a x c ∧ t = 12) ∧ vs = [0, tyKey I1 n g, I1.F g, t, I.N n <<< (4 : Nat), I.N n, I.F f, 0] ∧ s'.clock ≤ N ∧
      s'.mem = s1.mem ∧ s'.ffi = s1.ffi ∧ NM.assoc (.node n g) fs1.c.t.tyio = none) (wp_ite (fun _ => wp_ite (fun _ => wp_throw (hX' _ _)) fun q5 => ?_) fun q => absurd rfl q) ?_)
    · have q5 : t ≠ 5 := q5
      have ekey : I1.F g <<< (32 : Nat) ||| I.N n = tyKey I1 n g := by rw [eN]; rfl
      -- an application or a `let`: through its value
      have val : ((∃ a x hd, nodeRow fs n = some (.app a x hd)) ∨ ∃ a x hd, nodeRow fs n = some (.letE a x hd)) → ∀ Q : SR → St σ → Prop, (∀ x s', ERes (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs
          (fun r fs' I' => Runs (fun k => inferIONode2 (lvlOps slot) (leaf2 (lvlOps slot) lvlLo) k.1 (Io k) (nodeStepIO2 (lvlOps slot) lvlLo k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k)
            (ioProj2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Io k)) (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k))) n f)
          fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s' → Q (.retv x) s') →
          wp ((Fd C Nm.prog (nm [101, 118, 97, 108]) [I.N n, I1.F g]).call (fun w => PM.popS List.tail ((Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 105, 111]) [w]).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw) Q X s1 := by
        intro hrw Q hQ
        rw [Fd_eval hctx]
        refine wp_callC (N := N) hc1 (fun _ => by
          show wp (Nm.l_eval C (I.N n) (I1.F g)) _ _ _
          rw [eN]; exact eval_eng hops hV hE st1.pre.dec hn hg) ?_
        rintro _ s2 hc2 ⟨v, fs2, I2, ty2, ⟨⟨e2, hv⟩, rfl⟩, st2⟩
        refine wp_popS (wp_callC (N := N) hc2 (fun hc => hIo _ _ _ _ _ v hc st2.pre.dec hv) ?_)
        rintro x s3 hc3 ⟨r, fs3, I3, ty3, ⟨e3, hr, rfl⟩, st3⟩
        exact wp_pure (hQ _ _ ⟨r, fs3, I3, ty3, ⟨runs_in_val hrw e1 e2 e3, hr, rfl⟩, (st1.trans st2).trans st3⟩)
      refine wp_seqI (fun vs s' => ((∃ a x, e.row = .pi a x ∧ t = 6) ∨ ∃ a x c, e.row = .proj a x c ∧ t = 12) ∧ vs = [0, tyKey I1 n g, I1.F g, t, I.N n <<< (4 : Nat), I.N n, I.F f, 0] ∧ s1 = s') ?_ ?_
      · rcases hrow with ⟨a, x, hd, q, rfl⟩ | ⟨a, x, q, rfl⟩ | ⟨a, x, q, rfl⟩ | ⟨a, x, hd, q, rfl⟩ | ⟨a, x, c, q, rfl⟩
        · refine wp_ite (fun q => absurd q (by show ¬ ((if (4 : W) = 4 then (1 : W) else 0) ||| if (4 : W) = 7 then 1 else 0) = 0; decide)) fun _ => val (.inl ⟨a, x, hd, by rw [heD, q]⟩) _ fun _ _ q => q
        · exact absurd rfl q5
        · refine wp_ite (fun _ => wp_pure ⟨.inl ⟨a, x, q, rfl⟩, ?_, rfl⟩) fun q => absurd (by show ((if (6 : W) = 4 then (1 : W) else 0) ||| if (6 : W) = 7 then 1 else 0) = 0; decide) q
          show [0, I1.F g <<< (32 : Nat) ||| I.N n, I1.F g, 6, I.N n <<< (4 : Nat), I.N n, I.F f, 0] = _; rw [ekey]
        · refine wp_ite (fun q => absurd q (by show ¬ ((if (7 : W) = 4 then (1 : W) else 0) ||| if (7 : W) = 7 then 1 else 0) = 0; decide)) fun _ => val (.inr ⟨a, x, hd, by rw [heD, q]⟩) _ fun _ _ q => q
        · refine wp_ite (fun _ => wp_pure ⟨.inr ⟨a, x, c, q, rfl⟩, ?_, rfl⟩) fun q => absurd (by show ((if (12 : W) = 4 then (1 : W) else 0) ||| if (12 : W) = 7 then 1 else 0) = 0; decide) q
          show [0, I1.F g <<< (32 : Nat) ||| I.N n, I1.F g, 12, I.N n <<< (4 : Nat), I.N n, I.F f, 0] = _; rw [ekey]
      rintro _ _ ⟨hrow2, rfl, rfl⟩
      have hK : KNode fs1 n := by
        rcases hrow2 with ⟨a, x, q, -⟩ | ⟨a, x, c, q, -⟩
        · exact ⟨e, he1, .inl ⟨a, x, q⟩⟩
        · exact ⟨e, he1, .inr ⟨a, x, c, q⟩⟩
      refine wp_seqI (fun vs s' => vs = [optW I1.V (NM.assoc (.node n g) fs1.c.t.tyio), tyKey I1 n g, I1.F g, t, I.N n <<< (4 : Nat), I.N n, I.F f, 0] ∧ s'.clock ≤ N ∧ s'.mem = s1.mem ∧ s'.ffi = s1.ffi)
        (wp_callC (N := N) hc1 (fun _ => tyi_get_wp hTy st1.pre.dec hK hgl) ?_) ?_
      · rintro _ s2 hc2 ⟨rfl, m1, m2⟩
        exact wp_pure ⟨rfl, hc2, m1, m2⟩
      rintro _ s2 ⟨rfl, hc2, m1, m2⟩
      cases ha : NM.assoc (.node n g) fs1.c.t.tyio with
      | none => exact wp_ite (fun _ => wp_pure ⟨hrow2, rfl, hc2, m1, m2, rfl⟩) fun q => absurd rfl q
      | some r =>
        have hr : VOK fs1 r := ((hTy.get st1.pre.tab).kok _ (NM.assoc_mem ha)).1
        have hKr : (∃ a b, nodeRow fs n = some (.pi a b)) ∨ ∃ a b c, nodeRow fs n = some (.proj a b c) := by
          rcases hrow2 with ⟨a, x, q, -⟩ | ⟨a, x, c, q, -⟩
          · exact .inl ⟨a, x, by rw [heD, q]⟩
          · exact .inr ⟨a, x, c, by rw [heD, q]⟩
        refine wp_ite (fun q => absurd q (st1.pre.V_ne hr)) fun _ => wp_pure ⟨r, fs1, I1, ty1, ⟨runs_in_node hKr e1 (runs_ty_hit ha), hr, rfl⟩, st1.at m1 m2⟩
    rintro _ s2 ⟨hrow2, rfl, hc2, m1, m2, hmiss⟩
    have st2 := st1.at (s' := s2) m1 m2
    have hK : KNode fs1 n := by
      rcases hrow2 with ⟨a, x, q, -⟩ | ⟨a, x, c, q, -⟩
      · exact ⟨e, he1, .inl ⟨a, x, q⟩⟩
      · exact ⟨e, he1, .inr ⟨a, x, c, q⟩⟩
    have hKr : (∃ a b, nodeRow fs n = some (.pi a b)) ∨ ∃ a b c, nodeRow fs n = some (.proj a b c) := by
      rcases hrow2 with ⟨a, x, q, -⟩ | ⟨a, x, c, q, -⟩
      · exact .inl ⟨a, x, by rw [heD, q]⟩
      · exact .inr ⟨a, x, c, by rw [heD, q]⟩
    refine wp_seqI (fun vs s' => ∃ r fs3 I3 ty3, vs = [I3.V r, tyKey I1 n g, I1.F g, t, I.N n <<< (4 : Nat), I.N n, I.F f, 0] ∧ s'.clock ≤ N ∧ VOK fs3 r ∧ EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty1 b s2.mem s2.ffi I1 fs1 ty3 s' I3 fs3 ∧
      Runs (fun k => (nodeStepIO2 (lvlOps slot) lvlLo k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k)
        (ioProj2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Io k)) (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k))) n g) fs1 r fs3) ?_ ?_
    · have h2 := st2.pre
      have hr1 := h2.nrow he1
      rw [← eN] at hr1
      have heD1 : nodeRow fs1 n = some e.row := by unfold NM.L2.nodeRow; rw [he1]; rfl
      rcases hrow2 with ⟨dn, bn, q, rfl⟩ | ⟨sn, i, x, q, rfl⟩
      · rw [q] at hr1 heD1
        obtain ⟨-, r1, r2, r3, r4⟩ := hr1
        refine wp_ite (fun q => absurd (show (6 : W) = 4 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (6 : W) = 5 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q
        refine wp_ev (a := I1.N dn) (by exact r1) (wp_ev (a := I1.N bn) (by exact r2) (wp_popS ?_))
        refine wp_callC (N := N) hc2 (fun hc => hIn _ _ _ _ _ dn g fr1 hc h2.dec r3 hg) ?_
        rintro _ s3 hc3 ⟨td, fs3, I3, ty3, ⟨a3, htd, rfl⟩, st3⟩
        refine wp_popS (wp_callC (N := N) hc3 (fun _ => ensure_sort_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc3) st3.pre.dec htd) ?_)
        rintro _ s4 hc4 ⟨u1, fs4, I4, ty4, ⟨a4, hu1, hu1', rfl⟩, st4⟩
        have st4' := st3.trans st4
        have hg4 := st4'.le.frames g fr1 hg
        have eF4 : I1.F g = I4.F g := (st4'.ext.F g hgl).symm
        have eN4 : I1.N = I4.N := st4'.ext.N.symm
        rw [Fd_eval hctx]
        refine wp_popS (wp_callC (N := N) hc4 (fun _ => by
          show wp (Nm.l_eval C (I1.N dn) (I1.F g)) _ _ _
          rw [eN4, eF4]; exact eval_eng hops hV hE st4.pre.dec r3 hg4) ?_)
        rintro _ s5 hc5 ⟨d, fs5, I5, ty5, ⟨⟨a5, hd⟩, rfl⟩, st5⟩
        have st5' := st4'.trans st5
        have hg5 := st5'.le.frames g fr1 hg
        have hgl5 : g < fs5.frames.size := (Array.getElem?_eq_some_iff.mp hg5).1
        have eF5 : I1.F g = I5.F g := (st5'.ext.F g hgl).symm
        obtain ⟨d1, d2⟩ := st5.pre.fdep hgl5
        refine wp_ev (a := nw (fvdOf fs5 g)) (by show ld32 C s5.mem (I1.F g <<< (3 : Nat) + 4) = _; rw [eF5]; exact d1) (wp_popS (wp_callC (N := N) hc5 (fun _ => fresh_wp st5.pre.dec hV d2 hd) ?_))
        rintro _ s6 hc6 ⟨x, fs6, I6, ty6, ⟨a6, hx, rfl⟩, st6⟩
        have st6' := st5'.trans st6
        have hg6 := st6'.le.frames g fr1 hg
        have eF6 : I1.F g = I6.F g := (st6'.ext.F g hgl).symm
        have eN6 : I1.N = I6.N := st6'.ext.N.symm
        refine wp_popS (wp_callC (N := N) hc6 (fun _ => by
          show wp (Nm.l_fr_open C (I1.N bn) (I1.F g) (I6.V x)) _ _ _
          rw [eN6, eF6]; exact fr_open_eng hV st6.pre.dec hg6 r4 hx) ?_)
        rintro _ s7 hc7 ⟨g2, fs7, I7, ty7, ⟨⟨a7, fr2, hg7⟩, rfl⟩, st7⟩
        have st7' := st6'.trans st7
        have eN7 : I1.N = I7.N := st7'.ext.N.symm
        refine wp_popS (wp_callC (N := N) hc7 (fun hc => by
          show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114]) [I1.N bn, I7.F g2, 0]) _ _ _
          rw [eN7]; exact hIn _ _ _ _ _ bn g2 fr2 hc st7.pre.dec r4 hg7) ?_)
        rintro _ s8 hc8 ⟨tb, fs8, I8, ty8, ⟨a8, htb, rfl⟩, st8⟩
        refine wp_popS (wp_callC (N := N) hc8 (fun _ => ensure_sort_wp hctx hWn (by exact Nat.le_trans (Nat.sub_le _ _) hc8) st8.pre.dec htb) ?_)
        rintro _ s9 hc9 ⟨u2, fs9, I9, ty9, ⟨a9, hu2, hu2', rfl⟩, st9⟩
        have le49 := ((((st5.le.trans st6.le).trans st7.le).trans st8.le).trans st9.le)
        refine wp_popS (wp_callC (N := N) hc9 (fun _ => lv_imax_eng hV st9.pre.dec (Nat.lt_of_lt_of_le hu1 le49.atoms.nl) hu2) ?_)
        rintro _ s10 hc10 ⟨l, at10, ty10, a10, rfl, hl, hl', st10⟩
        refine wp_popS (wp_callC (N := N) hc10 (fun _ => mk_sort_eng hV st10.pre.dec hl' hl) ?_)
        rintro _ s11 hc11 ⟨r, fs11, I11, ty11, ⟨a11, hr, rfl⟩, st11⟩
        exact wp_pure ⟨r, fs11, I11, ty11, rfl, hc11, hr, (((st7'.trans st8).trans st9).trans st10).trans st11, runs_st_pi heD1 a3 a4 a5 a6 a7 a8 a9 a10 a11⟩
      · rw [q] at hr1 heD1
        obtain ⟨-, r1, r2, r3, r5, r6, r7⟩ := hr1
        refine wp_ite (fun q => absurd (show (12 : W) = 4 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (12 : W) = 5 from q) (by decide)) fun _ =>
          wp_ite (fun q => absurd (show (12 : W) = 6 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (12 : W) = 7 from q) (by decide)) fun _ => ?_
        have rx : ld32 C s2.mem (I.N n <<< (4 : Nat) + 4) = some (I1.N x) := r2
        refine wp_ev (a := I1.N x) (by exact rx) (wp_popS ?_)
        refine wp_callC (N := N) hc2 (fun hc => hIn _ _ _ _ _ x g fr1 hc h2.dec r7 hg) ?_
        rintro _ s3 hc3 ⟨tp, fs3, I3, ty3, ⟨a3, htp, rfl⟩, st3⟩
        have hg3 := st3.le.frames g fr1 hg
        have eF3 : I1.F g = I3.F g := (st3.ext.F g hgl).symm
        have eN3 : I1.N = I3.N := st3.ext.N.symm
        rw [Fd_eval hctx]
        refine wp_popS (wp_callC (N := N) hc3 (fun _ => by
          show wp (Nm.l_eval C (I1.N x) (I1.F g)) _ _ _
          rw [eN3, eF3]; exact eval_eng hops hV hE st3.pre.dec r7 hg3) ?_)
        rintro _ s4 hc4 ⟨sb, fs4, I4, ty4, ⟨⟨a4, hsb⟩, rfl⟩, st4⟩
        have st4' := st3.trans st4
        have htp4 : VOK fs4 tp := ⟨htp.1, st4.le.vlt htp.2⟩
        have hr4 := st4.pre.nrow (n := n) (e := e) (by rw [st4'.nodes]; exact he1)
        rw [q, st4'.ext.N, ← eN] at hr4
        obtain ⟨-, u1, -, u3, -⟩ := hr4
        have etp : I3.V tp = I4.V tp := (st4.ext.V tp htp.2).symm
        refine wp_ev (a := nw sn) (by exact u1) (wp_ev (a := nw i) (by exact u3) (wp_popS (wp_callC (N := N) hc4 (fun _ => by
          show wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 112, 114, 111, 106]) [nw sn, nw i, I3.V tp, I4.V sb]) _ _ _
          rw [etp]; exact infer_proj_wp hcmp hX1 hV hTy hE hL hT hWn hIp (by exact Nat.le_trans (Nat.sub_le _ _) hc4) st4.pre.dec r5 r6 htp4 hsb) ?_)))
        rintro _ s5 hc5 ⟨r, fs5, I5, ty5, ⟨a5, k6, hr, rfl⟩, st5⟩
        exact wp_pure ⟨r, fs5, I5, ty5, rfl, hc5, hr, st4'.trans st5, runs_st_proj heD1 a3 a4 k6 a5⟩
    rintro _ s3 ⟨r, fs3, I3, ty3, rfl, hc3, hr, st3, run⟩
    refine wp_seqI (fun vs s' => ∃ ty4, vs = [I3.V r, tyKey I1 n g, I1.F g, t, I.N n <<< (4 : Nat), I.N n, I.F f, 0] ∧ EStep (lvlSvc hctx hD hX slot S) (Tf ch) nn ty3 b s3.mem s3.ffi I3 fs3 ty4 s' I3 (setT (addTy (.node n g) r) fs3)) ?_ ?_
    · refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      have ek : tyKey I1 n g = tyKey I3 n g := by unfold tyKey; rw [st3.ext.F g hgl, st3.ext.N]
      have hK3 : KNode fs3 n := by obtain ⟨e, x1, x2⟩ := hK; exact ⟨e, by rw [st3.nodes]; exact x1, x2⟩
      have hgl3 : g < fs3.frames.size := (Array.getElem?_eq_some_iff.mp (st3.le.frames g fr1 hg)).1
      refine wp_callC (N := N) hc3 (fun _ => by
        show wp (Nm.l_tab_put C 68719483904 (tyKey I1 n g) (I3.V r)) _ _ _
        rw [ek]; exact tyi_put_wp hV hTy st3.pre.dec hK3 hgl3 hr) ?_
      intro _ s4 _ st4
      exact wp_pure ⟨ty3, rfl, st4⟩
    rintro _ s4 ⟨ty4, rfl, st4⟩
    exact wp_pure ⟨r, _, I3, ty4, ⟨runs_in_node hKr e1 (runs_ty_miss hmiss run), hr, rfl⟩, (st2.trans st3).trans st4⟩
  cases hrow : e.row with
  | app a x hd => rw [hrow] at hrw; exact main 4 hrw.1 (.inl ⟨a, x, hd, hrow, rfl⟩)
  | lam a x => rw [hrow] at hrw; exact main 5 hrw.1 (.inr (.inl ⟨a, x, hrow, rfl⟩))
  | pi a x => rw [hrow] at hrw; exact main 6 hrw.1 (.inr (.inr (.inl ⟨a, x, hrow, rfl⟩)))
  | letE a x hd => rw [hrow] at hrw; exact main 7 hrw.1 (.inr (.inr (.inr (.inl ⟨a, x, hd, hrow, rfl⟩))))
  | proj a x c => rw [hrow] at hrw; exact main 12 hrw.1 (.inr (.inr (.inr (.inr ⟨a, x, c, hrow, rfl⟩))))
  | bvar i =>
    rw [hrow] at hrw heD
    obtain ⟨t1, t2, t3⟩ := hrw
    refine wp_ev (a := 1) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun _ => wp_seqS (wp_ite (fun _ => ?_) fun q => absurd rfl q)) fun q => absurd (show (1 : W) ≤ 3 by decide) q)))
    refine wp_ev (a := nw i) (by exact t2) (wp_callC (N := N) hN (fun _ => fr_lookup_wp (s := s.dec) hM hq.evm.far hf (nw i)) ?_)
    rintro _ s1 hc1 ⟨m1, m2, rfl⟩
    rw [nw_toNat t3]
    refine wp_ite (fun _ => wp_throw (hX' _ _)) fun h0 => ?_
    have st1 := (EStep.refl h).at (s' := s1) m1 m2
    have hv0 : frLookup fs f i ≠ 0 := fun q => h0 (by rw [q]; exact h.v0)
    have hv : VOK fs (frLookup fs f i) := by
      rcases frLookup_mem hf i with q | q
      · exact absurd q hv0
      · exact ⟨Nat.pos_of_ne_zero hv0, (h.wf.frames f fr hf).2 _ q⟩
    refine wp_popS (wp_callC (N := N) hc1 (fun _ => infer_val_wp hTy hch hIo (by exact Nat.le_trans (Nat.sub_le _ _) hc1) st1.pre.dec hv) ?_)
    rintro _ s2 hc2 ⟨r, fs2, I2, ty2, ⟨a2, hr, rfl⟩, st2⟩
    exact wp_pure ⟨r, fs2, I2, ty2, ⟨runs_in_bvar heD hv0 a2, hr, rfl⟩, st1.trans st2⟩
  | sort l =>
    rw [hrow] at hrw heD hat
    obtain ⟨t1, t2, -, -⟩ := hrw
    refine wp_ev (a := 2) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun _ => wp_seqS (wp_ite (fun q => absurd (show (2 : W) = 1 from q) (by decide)) fun _ => wp_pure ?_)) fun q => absurd (show (2 : W) ≤ 3 by decide) q)))
    refine wp_seqS (wp_ite (fun _ => ?_) fun q => absurd rfl q)
    refine wp_ev (a := nw l) (by exact t2) (wp_ev (a := nw fr.inst) (by exact (hq.evm.inst hf).1) (wp_callC (N := N) hN (fun _ => linst_eng hops hV h.dec hat (h.wf.frames f fr hf).1) ?_))
    rintro _ s1 hc1 ⟨l1, at1, ty1, a1, rfl, -, -, hl1, st1⟩
    refine wp_popS (wp_callC (N := N) hc1 (fun _ => lv_succ_eng hV st1.pre.dec hl1) ?_)
    rintro _ s2 hc2 ⟨l2, at2, ty2, a2, rfl, hl2, hl2', st2⟩
    refine wp_popS (wp_callC (N := N) hc2 (fun _ => mk_sort_eng hV st2.pre.dec hl2' hl2) ?_)
    rintro _ s3 hc3 ⟨r, fs3, I3, ty3, ⟨a3, hr, rfl⟩, st3⟩
    exact wp_pure ⟨r, fs3, I3, ty3, ⟨runs_in_sort heD hf (by unfold atomM; dsimp only; rw [a1]) a2 a3, hr, rfl⟩, (st1.trans st2).trans st3⟩
  | const c ls =>
    rw [hrow] at hrw heD
    obtain ⟨t1, -⟩ := hrw
    refine wp_ev (a := 3) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun _ => wp_seqS (wp_ite (fun q => absurd (show (3 : W) = 1 from q) (by decide)) fun _ => wp_pure ?_)) fun q => absurd (show (3 : W) ≤ 3 by decide) q)))
    refine wp_seqS (wp_ite (fun q => absurd (show (3 : W) = 2 from q) (by decide)) fun _ => wp_pure ?_)
    show wp ((Fd C Nm.prog (nm [101, 118, 97, 108]) [I.N n, I.F f]).call _ _) _ _ _
    rw [Fd_eval hctx]
    refine wp_callC (N := N) hN (fun _ => eval_eng hops hV hE h.dec hn hf) ?_
    rintro _ s1 hc1 ⟨v, fs1, I1, ty1, ⟨⟨a1, hv⟩, rfl⟩, st1⟩
    refine wp_popS (wp_callC (N := N) hc1 (fun _ => infer_val_wp hTy hch hIo (by exact Nat.le_trans (Nat.sub_le _ _) hc1) st1.pre.dec hv) ?_)
    rintro _ s2 hc2 ⟨r, fs2, I2, ty2, ⟨a2, hr, rfl⟩, st2⟩
    exact wp_pure ⟨r, fs2, I2, ty2, ⟨runs_in_const heD a1 a2, hr, rfl⟩, st1.trans st2⟩
  | lit k x =>
    rw [hrow] at hrw heD hat
    obtain ⟨t1, -⟩ := hrw
    have hl : fs.atoms.litR k x := hat
    have hKc := hT.rd
    obtain ⟨_, _, _, _, _, _, _, _, -, -, h3⟩ := h.rep.2.2
    have num : ∀ {m : Nat}, (k = 2 ∨ k = 3) → fs.atoms.lit k x = .natVal m → wp (Nm.s_infer C (I.N n) (I.F f) 0).1 (fun x s' => ERes (lvlSvc hctx hD hX slot S) (Tf ch) nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun k => inferIONode2 (lvlOps slot) (leaf2 (lvlOps slot) lvlLo) k.1 (Io k) (nodeStepIO2 (lvlOps slot) lvlLo k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k)
        (ioProj2 (lvlOps slot) (lvlInst slot) k.1 (guard2 (lvlOps slot) (lvlInst slot) cmp k.1 (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (Io k)) (fun v => whnf2 (lvlOps slot) (Sx k.1) k.2 v) (In k))) n f)
        fs r fs' ∧ VOK fs' r ∧ x = I'.V r) s') X s := fun {m} hk e => by
      dsimp only [Nm.s_infer]
      refine wp_ev (a := nw (k + 6)) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show nw (k + 6) ≤ 3 from q) (by rcases hk with rfl | rfl <;> decide)) fun _ => wp_pure ?_)))
      refine wp_seqS (wp_ite (fun _ =>
        wp_ite (fun _ => wp_ite (fun _ => ?_) fun q => absurd (show nw (k + 6) ≤ 9 by rcases hk with rfl | rfl <;> decide) q) fun q => absurd (show nw (k + 6) ≠ 12 by rcases hk with rfl | rfl <;> decide) q)
        fun q => absurd (show 8 ≤ nw (k + 6) by rcases hk with rfl | rfl <;> decide) q)
      refine wp_callC (N := N) hN (fun _ => nat_type_wp hV hG h.dec) fun _ s1 _ q => wp_pure (q.imp ?_)
      rintro t fs' I' ⟨p1, p2, p3, p4⟩
      exact ⟨runs_in_lit heD (runs_litTy e (Runs.eq (runs_lift (m := fun _ => internV (.const fs.cfg.natTy 0)) (K0 := 0) fun _ _ => p2) fun _ => by dsimp only [litTyG]; rw [ite_eq_left p1])), p3, p4⟩
    rcases h3.oth k x hl with rfl | rfl | rfl | rfl
    · exact num (.inl rfl) (h3.natV x ((h3.nat x).mp hl))
    · obtain ⟨x0, x1⟩ := (h3.big x).mp hl
      exact num (.inr rfl) (h3.bigV x x0 x1)
    · obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.str x).mp hl
      obtain ⟨z, z1, -⟩ := h3.strV x x0 x1 x2
      refine wp_ev (a := 10) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show (10 : W) ≤ 3 from q) (by decide)) fun _ => wp_pure ?_)))
      refine wp_seqS (wp_ite (fun _ =>
        wp_ite (fun _ => wp_ite (fun q => absurd (show (10 : W) ≤ 9 from q) (by decide)) fun _ => wp_ite (fun _ => ?_) fun q => absurd rfl q) fun q => absurd (show (10 : W) ≠ 12 by decide) q)
        fun q => absurd (show (8 : W) ≤ 10 by decide) q)
      refine wp_callC (N := N) hN (fun _ => str_type_wp hV hG hKc h.dec) fun _ s1 _ q => wp_pure (q.imp ?_)
      rintro t fs' I' ⟨p1, p2, p3, p4⟩
      exact ⟨runs_in_lit heD (runs_litTy z1 (Runs.eq (runs_lift (m := fun _ => internV (.const fs.cfg.strTy 0)) (K0 := 0) fun _ _ => p2) fun _ => by dsimp only [litTyG]; rw [ite_eq_left p1])), p3, p4⟩
    · obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.byt x).mp hl
      obtain ⟨z, z1, -⟩ := h3.bytV x x0 x1 x2
      refine wp_ev (a := 11) (by exact t1) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show (11 : W) ≤ 3 from q) (by decide)) fun _ => wp_pure ?_)))
      refine wp_seqS (wp_ite (fun _ =>
        wp_ite (fun _ => wp_ite (fun q => absurd (show (11 : W) ≤ 9 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (11 : W) = 10 from q) (by decide)) fun _ => ?_) fun q => absurd (show (11 : W) ≠ 12 by decide) q)
        fun q => absurd (show (8 : W) ≤ 11 by decide) q)
      refine wp_callC (N := N) hN (fun _ => bytes_type_wp hV hG hKc h.dec) fun _ s1 _ q => wp_pure (q.imp ?_)
      rintro t fs' I' ⟨p1, p2, p3, p4⟩
      exact ⟨runs_in_lit heD (runs_litTy z1 (Runs.eq (runs_lift (m := fun _ => internV (.const fs.cfg.bytesTy 0)) (K0 := 0) fun _ _ => p2) fun _ => by dsimp only [litTyG]; rw [ite_eq_left p1])), p3, p4⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.infer0_wp
