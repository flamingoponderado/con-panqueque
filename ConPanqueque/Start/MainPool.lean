import ConPanqueque.Start.Main4
import ConPanqueque.Prelude.PoolPost

/-! # The pool program and its verdict

`mainBodyPoolP`: the sequential program (`mainBody3P`) with the fold's call replaced by the pool's
(`ConPanqueque/Front/PoolCall.lean`): after the front end, the C side is told the record count (FFI
`spawn`, which forks the worker processes; every process returns from it), and each process walks the
records (`checkJobsGo`), asking at each position whether it is its own (FFI `claim`).

`main_pool_process`: if one process's run returns, its trace holds the input's and the pin file's reads,
the spawn event with the prepared stream's length, and its claim answers; and at every position it claimed,
con-leche's pure step accepts the record at the environment of the records before it, provided con-leche
accepts every prefix up to it (`ProcOK`).

`main_pipeline_pool`: if every process returns, and the pool's runs satisfy `ParallelAll` (one input, one pin
file, every position below the announced count claimed by some process), con-leche's pure fold accepts the
input prepared with con-leche's built-in prelude — the conclusion of `main_pipeline_prelude`.  `ParallelAll` is
the C harness's claim about the processes, in the shape of con-ron's `ParallelAll` (`Capstone.lean`). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.T ConPanqueque.T.Decl ConPanqueque.Code ConRon.Arena ConRon.Bridge

namespace ConPanqueque.Start

open ConPanqueque.Front ConPanqueque.Scan

variable {σ : Type}

set_option maxRecDepth 100000

/-- The pool program's body after the declarations: the sequential program's, ending in the pool's call. -/
def mainCorePool : ProgHOL 64 := mainCore3G (poolCallP Cprog (vv ConPanqueque.Prelude.kPS))

/-- The pool program's `main`, as proved. -/
def mainBodyPoolP : ProgHOL 64 := decsZ mainLocals3 mainCorePool

theorem Cprog_HB_al : Cprog.HB.toNat % 8 = 0 := by
  show (BitVec.ofNat 64 (base + H0)).toNat % 8 = 0
  addr_tac'

/-- The pool's call meets the last piece's specification (`poolCall_spec`). -/
theorem poolFC (ra : ConPanqueque.Hash.RuntimeAssumptions) : ∀ C : Ctx, CtxOK C → FrontOK C → ScrLay C →
    FoldCodes .verified C → JobsCodes C → C.side = false → C.saved = none → C.fe = feStart C.pins →
    ConPanqueque.T.Decl.BasisInv C → C.code = codeTP → C.HB = Cprog.HB → C.HN = Cprog.HN →
    ConPanqueque.Prelude.FCSpec (σ := σ) C mainLocals3 (poolCallP Cprog (vv ConPanqueque.Prelude.kPS))
      (fun _ _ => (pure () : AM Unit)) (fun pins L s => PoolQ pins L s) := by
  intro C hok hf hsl _ hjc hs hpl hfe hbi _ hHB hHN
  intro pins H s3 Γ7 st F rb capD jN jL jE cap bufJ b pX wPS pinsP hfs hd hlen hRB7 hPS hA3 hpo3 hpp3 hpinsD hrep
  exact poolCall_spec pins ra (ctxH C H) (ctxOK_ctxH hok) (jobsCodes_H hjc H) (frontOK_ctxH hf)
    ⟨hsl.sep, hsl.fld, hsl.flm⟩ (by show C.HB.toNat % 8 = 0; rw [hHB]; exact Cprog_HB_al) hs hpl hfe s3 hA3 Γ7
    mainLocals3 (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)
    st hfs hd hlen hRB7 hpo3 hpp3 pinsP hpinsD hbi ConPanqueque.Prelude.kPS (by decide) wPS hPS hrep
    (Cp := Cprog) hHB.symm hHN.symm

/-- The verdict one process's return carries, on the bytes the reads returned. -/
def PoolV (nb nbP : List (BitVec 8)) (st : PState σ) : Prop :=
  ConPanqueque.Prelude.PoolVerdict (inputOf nb (leNat (nb.take 8))) (inputOf nbP (leNat (nbP.take 8))) st

set_option maxHeartbeats 4000000 in
/-- **One pool process**: the body after the declarations. -/
theorem core_pool (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeTP) (hbe : t.be = false)
    (hloc : ∀ x ∈ mainLocals3, ∃ w, t.locals.lookup x = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState t mainCorePool).1 ∨
      ((∃ w, (evaluateHOLFiniteState t mainCorePool).1 = some (.returned (.val (.word w)))) ∧
        ∃ nb bs : List (BitVec 8), nb.length = 8 * (Lw - LwP) ∧ bs.length = nb.length ∧
          ⟨.extCall fRead, [], bs.zip nb⟩ ∈ (evaluateHOLFiniteState t mainCorePool).2.ffi.ioEvents ∧
          ∃ nbP bsP : List (BitVec 8), nbP.length = 8 * LwP ∧ bsP.length = nbP.length ∧
            ⟨.extCall fReadPins, [], bsP.zip nbP⟩ ∈ (evaluateHOLFiniteState t mainCorePool).2.ffi.ioEvents ∧
            PoolV nb nbP (evaluateHOLFiniteState t mainCorePool).2) := by
  have hsz' : ∀ nb' : List (BitVec 8), nb'.length ≤ 8 * Lw → (inputOf nb' (leNat (nb'.take 8))).size < USize.size := by
    intro nb' hl'
    have h1 : (inputOf nb' (leNat (nb'.take 8))).size ≤ nb'.length := by simp [inputOf, ByteArray.size]
    have h2 : 8 * Lw < 2 ^ 64 := by simp [Lw]
    rw [USize.size_eq_two_pow, hbits]; omega
  exact core_verdict3G ra hbits t hm hg hbe hloc (poolCallP Cprog (vv ConPanqueque.Prelude.kPS))
    (fun _ _ => (pure () : AM Unit)) (fun pins L s => PoolQ pins L s) (poolFC ra) PoolV
    (fun s' nb nbP a w s4 st hokP hoff hpo _ hl hlP hpost =>
      ConPanqueque.Prelude.post3_pool (w := w) (s4 := s4) hokP hoff hpo (hsz' nb (by rw [hl]; omega))
        (hsz' nbP (by rw [hlP]; simp [LwP, Lw])) (by cases a; exact hpost))

/-- **One pool process**, the whole program as proved. -/
theorem main_pool_P (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeTP) (hbe : t.be = false) (w : BitVec 64)
    (hret : (evaluateHOLFiniteState t mainBodyPoolP).1 = some (.returned (.val (.word w)))) :
    ∃ nb bs : List (BitVec 8), nb.length = 8 * (Lw - LwP) ∧ bs.length = nb.length ∧
      ⟨.extCall fRead, [], bs.zip nb⟩ ∈ (evaluateHOLFiniteState t mainBodyPoolP).2.ffi.ioEvents ∧
      ∃ nbP bsP : List (BitVec 8), nbP.length = 8 * LwP ∧ bsP.length = nbP.length ∧
        ⟨.extCall fReadPins, [], bsP.zip nbP⟩ ∈ (evaluateHOLFiniteState t mainBodyPoolP).2.ffi.ioEvents ∧
        PoolV nb nbP (evaluateHOLFiniteState t mainBodyPoolP).2 := by
  obtain ⟨t', L, h1, h2, h3, h4, h5, h6, -, e⟩ := decsZ_eval mainCorePool mainLocals3 t
  unfold mainBodyPoolP at hret ⊢
  rw [e] at hret ⊢
  have hm' : InitMem t' := ⟨fun a hal hb1 hb2 => by rw [h1, h2]; exact hm.zero a hal hb1 hb2⟩
  have hg' : InitGlobals t' codeTP := by
    obtain ⟨c, d, n1, n2, n3, n4, k, ht, eo, lit, et⟩ := hg
    exact ⟨by rw [h4]; exact c, by rw [h3]; exact d, by rw [h3]; exact n1, by rw [h3]; exact n2, by rw [h3]; exact n3,
      by rw [h3]; exact n4, by rw [h3]; exact k, by rw [h3]; exact ht, by rw [h3]; exact eo, by rw [h3]; exact lit,
      by rw [h3]; exact et⟩
  rcases core_pool ra hbits t' hm' hg' (by rw [h5]; exact hbe) h6 with
    hs | ⟨-, nb, bs, hl, hbl, hev, nbP, bsP, hlP, hblP, hevP, hv⟩
  · exact absurd hret (stop_ne_returned hs _)
  refine ⟨nb, bs, hl, hbl, hev, nbP, bsP, hlP, hblP, hevP, ?_⟩
  obtain ⟨rc, hrc, pre, hpre, rP, pins, hrP, hps, hsp, as, ha, hd, hpk⟩ := hv
  exact ⟨rc, hrc, pre, hpre, rP, pins, hrP, hps, hsp, as, ha, hd, hpk⟩


end ConPanqueque.Start
