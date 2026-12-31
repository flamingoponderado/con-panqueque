import ConPanqueque.Lift.Trial.RecReset
import ConPanqueque.Lift.Trial.RecChk
import ConPanqueque.NM.L2.Bound

/-!
# Trial: `nm_check`

**`boundary_wp`**: `nm_boundary`, a step `Bnd` of the model. **`nm_check_wp`**: from the invariant that a record leaves, `nm_check` returns only if the model's record check, started where
`Bnd` says, answers `true`; and it leaves the invariant, and the memory of the front end as it was.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (addK relName ld32_congr pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open NM.L2 (State NEnt recStart setT Bnd)

variable {σ : Type}

theorem ld64_dom {C : Ctx} {m : W → W} {a : W} (h : C.dom a = true) : ld64 C m a = some (m a) := by rw [ld64, ite_eq_left h]
theorem st64_dom {C : Ctx} {m : W → W} {a w : W} (h : C.dom a = true) : st64 C m a w = some (upd1 m a w) := by rw [st64, ite_eq_left h]; rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Lp : Nat → Nat} {Rl : Nat → W} {cmp : NM.L2.LvlCmp}

/-- The tables between two records. -/
noncomputable def recSvc (hctx : CtxOK C Nm.prog Nm.exns) (h : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat)
    (cmp : NM.L2.LvlCmp) (l : List (Nat × Nat)) (c : Lsp) : RestSvc σ (lvlSvc hctx h.domL hX slot S).A := ((tb C h.domL S Lp Rl nn slot cmp 0 []).withSip l).withLsp c

/-- The atoms without the numbers from `N` on are among those with more numbers. -/
theorem cutN_mono {a : NM.L2.Atoms} {N N' : Nat} (h : N ≤ N') : (cutN a N).Ext (cutN a N') :=
  ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, rfl, fun _ _ q => ⟨⟨q.1, fun e => Nat.lt_of_lt_of_le (q.2 e) h⟩, rfl⟩⟩

/-- **`nm_boundary`.** -/
theorem boundary_wp (hA : DomAll C) (hz : ∀ (a b : NM.L2.Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l) {l : List (Nat × Nat)} {c : Lsp}
    (h : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp l c) nn ty b s I fs) (hl : LitLt fs.nodes S.keep) (hinj : fs.atoms.Inj)
    (hst : KeepOk s.ffi Region.statName) :
    wp (Nm.l_nm_boundary C) (fun _ s' => SameF s.ffi s'.ffi ∧ ∃ fs0 I0 ty0, Bnd fs fs0 ∧ (cutN fs.atoms S.keep).Ext fs0.atoms ∧ fs0.nodes = fs.nodes ∧ fs0.ct = fs.ct ∧ fs0.cfg = fs.cfg ∧ I0.N = I.N ∧
      ∀ (s2 : St σ) (b' : W) (c0 : Lsp), TopOK b' → SameF s'.ffi s2.ffi → (∀ q, ¬ Few q → q ≠ GCHP → s2.mem q = s'.mem q) → s2.mem GSS = b' → s2.mem SIPN = 0 →
        s2.mem LSPN = 0 → s2.mem GCHP = 0 → c0.n = 0 → EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp [] c0) nn ty0 b' s2 I0 (recStart fs0)) X s := by
  have hV : EnvN (lvlSvc hctx hA.domL hX slot S) := envN_of hA
  have gl := hA.reg.glob
  show wp (Nm.s_nm_boundary C).1 _ _ _
  dsimp only [Nm.s_nm_boundary]
  refine wp_upd (m := upd1 s.mem 68719479312 0) (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) ?_
  obtain ⟨s1, hs⟩ : ∃ s1 : St σ, s1 = ⟨upd1 s.mem 68719479312 0, s.clock, s.ffi⟩ := ⟨_, rfl⟩
  have ef : s1.ffi = s.ffi := by rw [hs]
  have fm : ∀ q, q ≠ MDc → s1.mem q = s.mem q := fun q hq => by rw [hs]; exact upd1_ne _ _ hq
  have e6 : s1.mem MDc = 0 := by rw [hs]; exact upd1_self s.mem 68719479312 0
  have hI : MIn C (recSvc hctx hA hX slot S Lp Rl nn cmp l c) := ((mIn_tb 0 []).withSip).withLsp
  replace h := h.mput (s' := s1) (ms := noMS) hV hI (by rw [ef]; exact .refl _) (fun q hq => fm q fun x => hq (by rw [x]; unfold MaOwn; decide))
    ((hI.get h.tab).unpin h.wf (fun q _ hq => fm q hq) e6)
  rw [← ef] at hst ⊢
  show wp _ _ _ (⟨upd1 s.mem 68719479312 0, s.clock, s1.ffi⟩ : St σ)
  rw [ef, ← hs, ← ef]
  have chp : s1.mem GCHP = 0 := by
    have q := h.tab.1.1.1.1.1.1.1.1.1.1.1.1.1.chp
    exact Option.some.inj ((ld64_dom (gl _ (by decide) (by decide) (by decide))).symm.trans q)
  refine wp_ev (a := s1.mem 68719477856) (by exact ld64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (m := upd1 s1.mem 68719477856 (s1.mem 68719477856 + 1)) (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) ?_)
  generalize hm1 : upd1 s1.mem 68719477856 (s1.mem 68719477856 + 1) = m1
  have f1 : ∀ q, ¬ Few q → m1 q = s1.mem q := fun q hq => by
    rw [← hm1, upd1_ne]; intro x; subst x; exact hq (.inr (.inr (.inr (.inl rfl))))
  refine wp_ev (a := m1 68719477768) (by exact ld64_dom (gl _ (by decide) (by decide) (by decide))) (wp_retS (wp_seqM (fun _ s' => s' = ⟨m1, s1.clock, s1.ffi⟩) (wp_ite (fun _ => wp_pure rfl) fun _ => wp_pure rfl) ?_))
  rintro x _ rfl
  refine wp_ev (a := m1 68719477784) (by exact ld64_dom (gl _ (by decide) (by decide) (by decide))) (wp_seqM (fun _ s' => s' = ⟨m1, s1.clock, s1.ffi⟩) (wp_ite (fun _ => wp_pure rfl) fun _ => wp_pure rfl) ?_)
  rintro x _ rfl
  refine wp_seqS (wp_ite (fun _ => wp_pure (wp_pure ?_)) fun _ => ?_)
  · -- the region is kept
    refine ⟨.refl _, fs, I, ty.mpin noMS, .keep (.refl _) (fun _ _ q => q) rfl rfl rfl h.wf hinj, cutN_ext _ _, rfl, rfl, rfl, rfl, fun s2 b' c0 hb hφ hm e1 e3 e4 e5 h0 => ?_⟩
    refine rec_keep hV h hb hφ (fun q hq => ?_) e1 e3 e4 h0
    by_cases q0 : q = GCHP
    · subst q0; exact e5.trans chp.symm
    · exact (hm q hq q0).trans (f1 q hq)
  · -- a new region
    refine wp_ev (a := m1 68719477864) (by exact ld64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (m := upd1 m1 68719477864 (m1 68719477864 + 1)) (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) ?_)
    generalize hm2 : upd1 m1 68719477864 (m1 68719477864 + 1) = m2
    have f2 : ∀ q, ¬ (q.toNat = 68719477856 ∨ q.toNat = 68719477864) → m2 q = s1.mem q := fun q hq => by
      rw [← hm2, upd1_ne, ← hm1, upd1_ne]
      · intro x; subst x; exact hq (.inl rfl)
      · intro x; subst x; exact hq (.inr rfl)
    have f2' : ∀ q, ¬ Few q → m2 q = s1.mem q := fun q hq => f2 q fun x => hq (by unfold Few; omega)
    have n1 := GSS_nat
    have n2 := GEP_nat
    have st1 := (EPre.own (T' := tb C hA.domL S Lp Rl nn slot cmp 0 []) (s' := ⟨m2, (s1.clock - 1), s1.ffi⟩) hV h (.refl _) (O := fun q => q.toNat = 68719477856 ∨ q.toNat = 68719477864) (fun q f => by
      have e0 : GFC.toNat = 68719477792 := rfl
      have e3 : nFAR.d.toNat = 68719481856 := rfl
      have e4 : nFAR.p.toNat = 220924477440 := rfl
      refine ⟨?_, fun c => ?_, ?_, fun c => by omega⟩
      · rintro (c | c | c | c | c | c | c | rfl | rfl)
        · have := c.cases; omega
        · unfold AreaC at c; omega
        · unfold AreaN at c; omega
        · unfold AreaFC at c; omega
        · unfold AreaL at c; omega
        · unfold AreaK at c; omega
        · unfold AreaT SSBn at c; omega
        · omega
        · omega
      · have := c.imp LvA.num Lit.LtA.num; omega
      · rintro (c | rfl | c)
        · unfold AreaFC at c; omega
        · omega
        · unfold T64.Own at c; omega) f2 (tb_few' h.tab.1.1 (.refl _) f2' (.inl rfl) (.refl _))).pre
    obtain ⟨nv, nf, ne, hpre⟩ := region_pre st1
    have hev := st1.far
    obtain ⟨cells, hp, -⟩ := hev
    refine wp_call ((region_reset_atoms (s := ⟨m2, s1.clock - 1, s1.ffi⟩) hA.domL hA.domB hpre hp.evm.lvl hp.evm.hint hst hX).imp ?_ fun _ _ _ q => wp_throw q)
    rintro _ s' ⟨r1, r2, ⟨N, r3, r4⟩, r5⟩
    refine wp_pure (wp_pure ⟨r1, regState fs N, idN I, gh0, .reset (regState_inv h.wf hinj fun n e x q r => Nat.lt_of_lt_of_le (hl n e x q r) r3) rfl, cutN_mono r3, rfl, rfl, rfl, rfl,
      fun s2 b' c0 hb hφ hm e1 e3 e4 e5 h0 => ?_⟩)
    exact rec_reset hA hz h hl f2' r2 r3 r4 r5 hb (r1.trans hφ) hm e1 e3 e4 e5 h0 e6

/-- **The check of a theorem or definition.** -/
theorem nm_check_wp (hA : DomAll C) (hcmp : cmp.OK) (hz : ∀ (a b : NM.L2.Atoms) (l : Nat), cmp.zero (mix a b) l = cmp.zero a l)
    (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s) {l : List (Nat × Nat)} {c : Lsp}
    (h : EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp l c) nn ty b s I fs) (hl : LitLt fs.nodes S.keep) (hinj : fs.atoms.Inj)
    (hst : KeepOk s.ffi Region.statName) {tn vn : Nat} (ht : tn < nn) (hv : vn < nn) {c0 kd : W} :
    wp (Nm.l_nm_check C c0 (I.N tn) (I.N vn) kd) (fun _ s' => SameF s.ffi s'.ffi ∧ ∃ fs0 fs' I' ty' b' c', Bnd fs fs0 ∧ ((cutN fs.atoms S.keep).Ext fs0.atoms ∧ fs0.nodes = fs.nodes ∧ fs0.ct = fs.ct ∧ fs0.cfg = fs.cfg) ∧ Runs (towRec slot cmp tn vn (decide (kd = 3))) (recStart fs0) true fs' ∧ (cutN fs.atoms S.keep).Ext fs'.atoms ∧
      fs'.nodes = fs.nodes ∧ fs'.ct = fs.ct ∧ fs'.cfg = fs.cfg ∧ I'.N = I.N ∧ EPre (lvlSvc hctx hA.domL hX slot S) (recSvc hctx hA hX slot S Lp Rl nn cmp [] c') nn ty' b' s' I' fs' ∧
      ∀ q, AreaG q → s'.mem q = s.mem q) X s := by
  have gl := hA.reg.glob
  show wp (Nm.s_nm_check C c0 (I.N tn) (I.N vn) kd).1 _ _ _
  dsimp only [Nm.s_nm_check]
  refine wp_retS (wp_seqS (wp_call ((boundary_wp hA hz h.dec hl hinj hst).imp ?_ fun _ _ _ q => wp_throw q)))
  rintro _ s1 ⟨r1, fs0, I0, ty0, r2, r8, r3, r4, r5, r6, r7⟩
  refine wp_pure ?_
  refine wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) (wp_upd (by exact st64_dom (gl _ (by decide) (by decide) (by decide))) ?_)))))))
  generalize hm : upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 s1.mem 68719477760 143881404416) 68719477808 0) 68719479336 65536) 68719479344 0) 68719479352 512) 68719479328 18446744073709551615) 68719477848 0) 68719477928 0 = m
  have hp := r7 ⟨m, s1.clock, s1.ffi⟩ 143881404416 ⟨0, fun _ => 0⟩ ⟨by decide, by decide, by decide⟩ (.refl _) (fun q q1 q2 => by
      show m q = _
      rw [← hm, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne, upd1_ne]
      · intro x; subst x; exact q1 (by unfold Few; decide)
      · exact q2
      all_goals intro x; subst x; exact q1 (by unfold Few; decide)) (by rw [← hm]; rfl) (by rw [← hm]; rfl) (by rw [← hm]; rfl) (by rw [← hm]; rfl) rfl
  have H := cvTabs_of (Lp := Lp) (Rl := Rl) (cmp := cmp) (nn := nn) hcmp hX1 hXp (envN_of (hctx := hctx) (hX := hX) (slot := slot) (S := S) hA) hA.domB hA.domBl hA.domS hA.ct
  have q := recBody_wp (s := ⟨m, s1.clock, s1.ffi⟩) H (engine_ok hA hcmp hX1 hXp s1.clock) [] (Nat.le_refl _) hp ht hv (c0 := c0) (kd := kd)
  rw [r6] at q
  refine wp.imp q (fun r s' a => ?_) fun _ _ _ x => x
  cases r with
  | retv w =>
    obtain ⟨_, fs', I', ty', a1, a2⟩ := a
    exact ⟨r1.trans a2.sf, fs0, fs', I', ty', _, _, r2, ⟨r8, r3, r4, r5⟩, a1, r8.trans a2.le.atoms, a2.nodes.trans r3, a2.le.ct.trans r4, a2.le.cfg.trans r5, a2.ext.N.trans r6, a2.pre,
      fun q hq => (a2.pre.tab.1.1.1.1.2.fe q hq).trans (h.tab.1.1.1.1.2.fe q hq).symm⟩
  | _ => exact a
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.nm_check_wp
