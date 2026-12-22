import ConPanqueque.Start.Main3
import ConPanqueque.Prelude.Rest3
import ConPanqueque.Front.PoolCall
import ConPanqueque.Code.Pool
import ConPanqueque.Logic.Die
import ConPanqueque.Logic.Narrow
import Flapjack.Pancake.Semantics.PanProps.EvalInvariant

/-! # The whole program, with con-leche's built-in prelude

`mainCore3`: the pin file's read (FFI `readpins`) into the top `LwP` words of the input buffer, the
stream's read (FFI `read`) below it, `Bool.rec`, the pins, the basis blocks, with `restP3` as the
rest: the two length guards, the stream's parse, the built-in prelude's bytes and parse into the
same registry, the pin file's parse (its records dropped from the registry again), the override
pass, the hoist check and the fold (`ConPanqueque/Prelude/Rest3.lean`).
`main_pipeline_prelude_P`: if the proved `main` (`mainBody3P`, code table `codeTP`) returns, the read
input parses (as con-leche's one-chunk parse `parseChunks`), con-leche's built-in prelude parses, and
con-leche's pure fold accepts the input prepared with it (`preparePrelude`) — the form of con-leche's
accepting outcome (`checkMainG_ndjson_accept`), at a pin list that is empty or decoded (`decodePins`)
from the parse of the bytes the pin read returned (con-leche's theorems hold at every pin list).
`main_pipeline_prelude`: the same for the emitted program (`mainBody3`, code table `codeT`: every
`hang` a tail call to the one function `die`, see `ConPanqueque/Logic/Die.lean`). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.T ConPanqueque.T.Decl ConPanqueque.Code ConRon.Arena ConRon.Bridge

namespace ConPanqueque.Start

open ConPanqueque.Front ConPanqueque.Scan

variable {σ : Type}

set_option maxRecDepth 100000

open ConPanqueque.Prelude in
def mainLocals3 : List MlS := [ConPanqueque.Prelude.kNQ, ConPanqueque.Prelude.kNP, ConPanqueque.Prelude.kPN,
  ConPanqueque.Prelude.kPA, ConPanqueque.Prelude.kRP, ConPanqueque.Prelude.kRPM, ConPanqueque.Prelude.kSB,
  ConPanqueque.Prelude.kPM, ConPanqueque.Prelude.kPS] ++ ovVars ++ hzVars ++ mainLocals2

/-- The body after the declarations. -/
theorem cellA_aligned_add (C : Ctx) (j k : Nat) (hal : (cellA C j).toNat % 8 = 0)
    (hov : (cellA C j).toNat + 8 * k < 2 ^ 64) : (cellA C (j + k)).toNat % 8 = 0 := by
  rw [cellA_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h8 : 8 * k % 2 ^ 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
  rw [h8, Nat.mod_eq_of_lt hov]; omega

/-- The pin file's read (the C driver's `ffireadpins`). -/
def fReadPins := ofString "readpins"

theorem fReadPins_ne : fReadPins ≠ MlString.implode [] := by decide

/-- The frontend's locals, as `frontAssigns`, with the stream's length bound at its part of the input
buffer, the pin file's length bound and its buffer's address. -/
def frontAssigns3 (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kZb (.const (cA 0)))
  (.seq (.assign .local kZn (.const (BitVec.ofNat 64 (3 * capF))))
  (.seq (.assign .local fTN (.const (cA 0)))
  (.seq (.assign .local fTL (.const (cA capF)))
  (.seq (.assign .local fTE (.const (cA (2 * capF))))
  (.seq (.assign .local fCap (.const (BitVec.ofNat 64 capF)))
  (.seq (.assign .local kRB (.const (cA rbF)))
  (.seq (.assign .local kCapD (.const (BitVec.ofNat 64 capD)))
  (.seq (.assign .local kZL (.const 0))
  (.seq (.assign .local kRM (.const (BitVec.ofNat 64 (8 * (Lw - LwP) - 16))))
  (.seq (.assign .local ConPanqueque.Prelude.kRPM (.const (BitVec.ofNat 64 (8 * LwP - 16))))
  (.seq (.assign .local ConPanqueque.Prelude.kRP (.const (cA jP)))
    rest)))))))))))

theorem eval_be (p : ProgHOL 64) (t : PState σ) : (evaluateHOLFiniteState t p).2.be = t.be := by
  classical
  have hevalProps : PanPropsEvalStateFiniteExact.evaluateHOLFinitePair
      (PanPropsEvalStateFiniteExact.ofPanSemFinite t) p =
      ((evaluateHOLFiniteState t p).1, PanPropsEvalStateFiniteExact.ofPanSemFinite (evaluateHOLFiniteState t p).2) := by
    simpa [PanPropsEvalStateFiniteExact.evaluateHOLFinitePair] using
      congrArg (fun pair => (pair.1, PanPropsEvalStateFiniteExact.ofPanSemFinite pair.2))
        (rfl : evaluateHOLFiniteState t p = evaluateHOLFiniteState t p)
  have hinv := evaluateInvariantsHOLFinite p (PanPropsEvalStateFiniteExact.ofPanSemFinite t) _ _ hevalProps
  exact hinv.2.2.1

theorem cA_j0F_al : (cA j0F).toNat % 8 = 0 := by simp only [cA]; addr_tac'
theorem cA_j0F_ov : (cA j0F).toNat + 8 * Lw + 8 < 2 ^ 64 := by simp only [cA]; addr_tac'
theorem cA_jP_al : (cA jP).toNat % 8 = 0 := by simp only [cA]; addr_tac'
theorem cA_jP_ov : (cA jP).toNat + 8 * LwP < 2 ^ 64 := by simp only [cA]; addr_tac'

/-- The body after the declarations: the initial image, the pin file's read into the top of the
input buffer, the stream's read below it, `Bool.rec`, the pins, the basis blocks, the rest. -/
def mainCore3G (fcP : ProgHOL 64) : ProgHOL 64 :=
  .seq (storesP initL)
  (.seq (.assign .local kRA (.const (cA jP)))
  (.seq (.assign .local kRL (.const (BitVec.ofNat 64 (8 * LwP))))
  (.seq (.extCall fReadPins (.const 0) (.const 0) (vv kRA) (vv kRL))
  (.seq (.assign .local kRA (.const (cA j0F)))
  (.seq (.assign .local kRL (.const (BitVec.ofNat 64 (8 * (Lw - LwP)))))
  (.seq (.extCall fRead (.const 0) (.const 0) (vv kRA) (vv kRL))
    (nameP Cprog boolRecCs
      (.seq (.assign .local vBr (vv vPn))
      (pinsP Cprog
        (envAllocP Cprog vPb (.const (BitVec.ofNat 64 8))
          (.seq (.store (vv vPb) (vv vBr)) (offCheckP Cprog (ConPanqueque.T.Lit.basisP Cprog ConPanqueque.T.Lit.basisKinds (frontAssigns3 (ConPanqueque.Prelude.restP3G fcP Cprog capF)))))))))))))))

/-- The body after the declarations, with the fold's call. -/
def mainCore3 : ProgHOL 64 := mainCore3G (ConPanqueque.Front.foldCallP (vv ConPanqueque.Prelude.kPS))

/-- `main`, as proved (each failure exit an inline `hang`). -/
def mainBody3P : ProgHOL 64 := decsZ mainLocals3 mainCore3

/-- The verdict the program's return carries. -/
def Verdict3' (nb nbP : List (BitVec 8)) : Prop :=
  ConPanqueque.Prelude.Verdict3 (inputOf nb (leNat (nb.take 8))) (inputOf nbP (leNat (nbP.take 8)))

/-- The read as a step, with the FFI event it records and the length of the bytes it read. -/
theorem read_step'
    (C : Ctx) (hok : CtxOK C) (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (j0 Lw : Nat) (f : MlS)
    (hal : (cellA C j0).toNat % 8 = 0) (hcells : j0 + Lw ≤ C.H.length) (hov : (cellA C j0).toNat + 8 * Lw < 2 ^ 64)
    (hRA : Γ.get kRA = some (cellA C j0)) (hRL : Γ.get kRL = some (BitVec.ofNat 64 (8 * Lw)))
    (hf : f ≠ MlString.implode []) (t : PState σ) (ht : Inv C s Γ M D t) (hbe : t.be = false) :
    Stop (evaluateHOLFiniteState t (.extCall f (.const 0) (.const 0) (vv kRA) (vv kRL))).1 ∨
      ((evaluateHOLFiniteState t (.extCall f (.const 0) (.const 0) (vv kRA) (vv kRL))).1 = none ∧
        ∃ (nb bs : List (BitVec 8)), nb.length = 8 * Lw ∧ bs.length = 8 * Lw ∧
          (evaluateHOLFiniteState t (.extCall f (.const 0) (.const 0) (vv kRA) (vv kRL))).2.ffi.ioEvents =
            t.ffi.ioEvents ++ [⟨.extCall f, [], bs.zip nb⟩] ∧
          Inv (ctxH C (writeH C.H (cellA C j0) j0 0 nb)) s Γ [] D
            (evaluateHOLFiniteState t (.extCall f (.const 0) (.const 0) (vv kRA) (vv kRL))).2) := by
  rw [evaluateHOLFiniteState_extCall_source]
  have e1 : @evalHOLFinite 64 σ _ t (fun a => Classical.propDecidable (t.memaddrs a)) (.const 0) =
      some (.val (.word 0)) := by simp only [evalHOLFinite]; exact inv_ev ht rfl
  have e3 : @evalHOLFinite 64 σ _ t (fun a => Classical.propDecidable (t.memaddrs a)) (vv kRA) =
      some (.val (.word (cellA C j0))) := by simp only [evalHOLFinite]; exact inv_ev ht (by simpa [sev, vv] using hRA)
  have e4 : @evalHOLFinite 64 σ _ t (fun a => Classical.propDecidable (t.memaddrs a)) (vv kRL) =
      some (.val (.word (BitVec.ofNat 64 (8 * Lw)))) := by
    simp only [evalHOLFinite]; exact inv_ev ht (by simpa [sev, vv] using hRL)
  rw [e1, e3, e4]
  simp only
  have hL : (BitVec.ofNat 64 (8 * Lw)).toNat = 8 * Lw := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hload : ∀ i, i < 8 * Lw → (@panMemLoadByteWord8HOL 64 _ t.memory t.memaddrs
      (fun a => Classical.propDecidable (t.memaddrs a)) t.be (cellA C j0 + BitVec.ofNat 64 i)).isSome := by
    intro i hi
    have hc := heap_cell ht.sr (j0 + i / 8) (by omega)
    have hal' : panByteAlignHOL (cellA C j0 + BitVec.ofNat 64 i) = cellA C (j0 + i / 8) := by
      rw [ConPanqueque.Front.align_cell _ _ hal (by omega), cellA_add]
    unfold panMemLoadByteWord8HOL
    simp only [hal', hc.2]
    rw [ite_eq_left (by rw [hal']; exact hc.1)]; rfl
  obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.mp
    (ConPanqueque.Front.readBA_isSome _ (8 * Lw) (cellA C j0) hload)
  have hbl := ConPanqueque.Front.readBA_length _ _ _ _ hbs2
  have h0 : ∀ g, readBytearrayWordHOL (byteWidth := 8) (0 : BitVec 64) (BitVec.toNat (0 : BitVec 64)) g = some [] :=
    fun g => rfl
  rw [hL, hbs2, h0]
  simp only
  cases hffi : callFFIHOL t.ffi (.extCall f) [] bs2 with
  | final ev => simp only; exact Or.inl (Or.inr ⟨ev, rfl⟩)
  | ret ffi' nb =>
    simp only
    have hnl : nb.length = 8 * Lw := by rw [ConPanqueque.Front.callFFI_ret_length hffi, hbl]
    refine Or.inr ⟨trivial, nb, bs2, hnl, hbl, ?_, ?_, fun x v hx => ht.env x v hx, fun _ _ h => absurd h (by simp),
      fun x hx => ht.decl x hx⟩
    · show ffi'.ioEvents = _
      unfold callFFIHOL at hffi
      rw [ite_eq_right (by intro h; exact hf (HolFfiName.extCall.inj h))] at hffi
      split at hffi
      · split at hffi
        · simp only [HolFfiResult.ret.injEq] at hffi; rw [← hffi.1, ← hffi.2]
        · cases hffi
      · cases hffi
    have hw := ConPanqueque.Front.sr_write (σ := σ) hok j0 hal nb 0 t (inst := fun a => Classical.propDecidable (t.memaddrs a)) ht.sr
      (by omega) (by omega)
    rw [BitVec.add_zero] at hw
    refine sr_of_eq hw ?_ rfl rfl rfl
    show (@panWriteBytearrayWord8HOL 64 _ (cellA C j0) nb t.memory t.memaddrs
      (fun a => Classical.propDecidable (t.memaddrs a)) t.be) = _
    rw [hbe]


set_option maxHeartbeats 4000000 in
/-- The body after the declarations. -/
theorem core_verdict3G (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeTP) (hbe : t.be = false)
    (hloc : ∀ x ∈ mainLocals3, ∃ w, t.locals.lookup x = some (.val (.word w)))
    {α : Type} (fcP : ProgHOL 64) (Tw : List INatOpPinSet → List IDeclaration → AM α)
    (Q : List INatOpPinSet → List IDeclaration → AState → α → BitVec 64 → AState → PState σ → Prop)
    (hFC : ∀ C : Ctx, CtxOK C → FrontOK C → ScrLay C → FoldCodes .verified C → ConPanqueque.T.Decl.JobsCodes C →
      C.side = false →
      C.saved = none → C.fe = feStart C.pins → ConPanqueque.T.Decl.BasisInv C → C.code = codeTP →
      C.HB = Cprog.HB → C.HN = Cprog.HN → ConPanqueque.Prelude.FCSpec (σ := σ) C mainLocals3 fcP Tw Q)
    (V : List (BitVec 8) → List (BitVec 8) → PState σ → Prop)
    (hV : ∀ (s' : AState) (nb nbP : List (BitVec 8)) (a : α) (w : BitVec 64) (s4 : AState) (st : PState σ),
      StateOK s' → s'.store.scratchOn = false → PinsOK s' → PersPins s' → nb.length = 8 * (Lw - LwP) →
      nbP.length = 8 * LwP →
      ConPanqueque.Prelude.Post3G Tw Q s' (inputOf nb (leNat (nb.take 8))) (inputOf nbP (leNat (nbP.take 8)))
        a w s4 st → V nb nbP st) :
    Stop (evaluateHOLFiniteState t (mainCore3G fcP)).1 ∨
      ((∃ w, (evaluateHOLFiniteState t (mainCore3G fcP)).1 = some (.returned (.val (.word w)))) ∧
        ∃ nb bs : List (BitVec 8), nb.length = 8 * (Lw - LwP) ∧ bs.length = nb.length ∧
          ⟨.extCall fRead, [], bs.zip nb⟩ ∈ (evaluateHOLFiniteState t (mainCore3G fcP)).2.ffi.ioEvents ∧
          ∃ nbP bsP : List (BitVec 8), nbP.length = 8 * LwP ∧ bsP.length = nbP.length ∧
            ⟨.extCall fReadPins, [], bsP.zip nbP⟩ ∈ (evaluateHOLFiniteState t (mainCore3G fcP)).2.ffi.ioEvents ∧
            V nb nbP (evaluateHOLFiniteState t (mainCore3G fcP)).2) := by
  have hD : ∀ x ∈ mainLocals3, x ∈ mainLocals3 := fun x h => h
  have hLL : LwP ≤ Lw := by simp [LwP, Lw]
  unfold mainCore3G
  -- the initial image
  generalize hR1 : (ProgHOL.seq (.assign .local kRA (.const (cA jP)))
    (.seq (.assign .local kRL (.const (BitVec.ofNat 64 (8 * LwP))))
    (.seq (.extCall fReadPins (.const 0) (.const 0) (vv kRA) (vv kRL))
    (.seq (.assign .local kRA (.const (cA j0F)))
    (.seq (.assign .local kRL (.const (BitVec.ofNat 64 (8 * (Lw - LwP)))))
    (.seq (.extCall fRead (.const 0) (.const 0) (vv kRA) (vv kRL))
      (nameP Cprog boolRecCs
        (.seq (.assign .local vBr (vv vPn))
        (pinsP Cprog (envAllocP Cprog vPb (.const (BitVec.ofNat 64 8))
          (.seq (.store (vv vPb) (vv vBr)) (offCheckP Cprog (ConPanqueque.T.Lit.basisP Cprog ConPanqueque.T.Lit.basisKinds (frontAssigns3 (ConPanqueque.Prelude.restP3G fcP Cprog capF))))))))))))))) = R1
  have e0 : evaluateHOLFiniteState t (.seq (storesP initL) R1) = evaluateHOLFiniteState (tI t) R1 :=
    seq_normal _ (storesP_spec initL t (fun p hp => (hm.zero p.1 (initL_dom p hp).1 (initL_dom p hp).2.1
      (initL_dom p hp).2.2).1))
  rw [e0, ← hR1]
  have hinv0 : Inv (C0 codeTP) (sBoot P0) [] [] mainLocals3 (tI t) :=
    ⟨sr_init hm codeTP hg, fun x v h => absurd h (by simp [T.Env.get]), fun _ _ h => absurd h (by simp),
      fun x hx => hloc x hx⟩
  -- the pin file's buffer: address and size
  obtain ⟨wa, hwa⟩ := hloc kRA (by decide)
  obtain ⟨wl, hwl⟩ := hloc kRL (by decide)
  let t1 := setVarHOLFinite kRA (.val (.word (cA jP))) (tI t)
  let t2 := setVarHOLFinite kRL (.val (.word (BitVec.ofNat 64 (8 * LwP)))) t1
  have ea1 : evaluateHOLFiniteState (tI t) (.assign .local kRA (.const (cA jP))) = (none, t1) :=
    ConsLoop.assign_local _ _ _ _ wa (by simp [evalHOLExact]) hwa
  have ea2 : evaluateHOLFiniteState t1 (.assign .local kRL (.const (BitVec.ofNat 64 (8 * LwP)))) = (none, t2) :=
    ConsLoop.assign_local _ _ _ _ wl (by simp [evalHOLExact])
      (by simp only [t1]; rw [lookup_setVar_other _ _ (by decide)]; exact hwl)
  rw [seq_normal _ ea1, seq_normal _ ea2]
  let ΓP : Env := [(kRL, BitVec.ofNat 64 (8 * LwP)), (kRA, cA jP)]
  have hinv2 : Inv (C0 codeTP) (sBoot P0) ΓP [] mainLocals3 t2 := inv_set (inv_set hinv0 kRA _) kRL _
  have hbe2 : t2.be = false := hbe
  -- the pin file's read
  have halP : (cellA (C0 codeTP) jP).toNat % 8 = 0 := cA_jP_al
  have hovP : (cellA (C0 codeTP) jP).toNat + 8 * LwP < 2 ^ 64 := cA_jP_ov
  have hcellsP : jP + LwP ≤ (C0 codeTP).H.length := by
    show jP + LwP ≤ Himg.length; rw [Himg_length]; simp only [NH, jP]; omega
  rcases read_step' (C0 codeTP) (ctxOK_init codeTP) (sBoot P0) ΓP [] mainLocals3 jP LwP fReadPins halP hcellsP hovP
      (by simp [ΓP, T.Env.get_cons]; rfl) (by simp [ΓP, T.Env.get_cons]) fReadPins_ne t2 hinv2 hbe2 with
    hs3 | ⟨hn3, nbP, bsP, hlP, hblP, hioP, hinv3⟩
  · exact Or.inl (seq_stop _ _ _ hs3)
  generalize ht3 : (evaluateHOLFiniteState t2 (.extCall fReadPins (.const 0) (.const 0) (vv kRA) (vv kRL))).2 = t3
    at hinv3 hioP
  have hbe3 : t3.be = false := by rw [← ht3, eval_be]; exact hbe2
  rw [seq_normal (s := t2) (s₁ := t3) _ (by rw [← hn3, ← ht3])]
  let HP := writeH Himg (cA jP) jP 0 nbP
  have hinv3' : Inv (ctxH (C0 codeTP) HP) (sBoot P0) ΓP [] mainLocals3 t3 := hinv3
  -- the stream's buffer: address and size
  have hwa3 : t3.locals.lookup kRA = some (.val (.word (cA jP))) := hinv3'.env kRA _ (by simp (config := {decide := true}) [ΓP, T.Env.get_cons])
  have hwl3 : t3.locals.lookup kRL = some (.val (.word (BitVec.ofNat 64 (8 * LwP)))) :=
    hinv3'.env kRL _ (by simp (config := {decide := true}) [ΓP, T.Env.get_cons])
  let t4 := setVarHOLFinite kRA (.val (.word (cA j0F))) t3
  let t5 := setVarHOLFinite kRL (.val (.word (BitVec.ofNat 64 (8 * (Lw - LwP))))) t4
  have ea3 : evaluateHOLFiniteState t3 (.assign .local kRA (.const (cA j0F))) = (none, t4) :=
    ConsLoop.assign_local _ _ _ _ _ (by simp [evalHOLExact]) hwa3
  have ea4 : evaluateHOLFiniteState t4 (.assign .local kRL (.const (BitVec.ofNat 64 (8 * (Lw - LwP))))) = (none, t5) :=
    ConsLoop.assign_local _ _ _ _ _ (by simp [evalHOLExact])
      (by simp only [t4]; rw [lookup_setVar_other _ _ (by decide)]; exact hwl3)
  rw [seq_normal _ ea3, seq_normal _ ea4]
  let Γ2 : Env := (kRL, BitVec.ofNat 64 (8 * (Lw - LwP))) :: (kRA, cA j0F) :: ΓP
  have hinv5 : Inv (ctxH (C0 codeTP) HP) (sBoot P0) Γ2 [] mainLocals3 t5 := inv_set (inv_set hinv3' kRA _) kRL _
  have hbe5 : t5.be = false := hbe3
  -- the stream's read
  have hal : (cellA (ctxH (C0 codeTP) HP) j0F).toNat % 8 = 0 := cA_j0F_al
  have hov : (cellA (ctxH (C0 codeTP) HP) j0F).toNat + 8 * Lw + 8 < 2 ^ 64 := cA_j0F_ov
  have hcells : j0F + (Lw - LwP) ≤ (ctxH (C0 codeTP) HP).H.length := by
    show j0F + (Lw - LwP) ≤ HP.length; rw [writeH_length, Himg_length]; simp only [NH]; omega
  rcases read_step' (ctxH (C0 codeTP) HP) (ctxOK_ctxH (ctxOK_init codeTP)) (sBoot P0) Γ2 [] mainLocals3 j0F (Lw - LwP)
      fRead hal hcells (by omega) (by simp [Γ2, T.Env.get_cons]; rfl) (by simp [Γ2, T.Env.get_cons]) fRead_ne t5
      hinv5 hbe5 with
    hs6 | ⟨hn6, nb, bs, hl, hbl, hio, hinv6⟩
  · exact Or.inl (seq_stop _ _ _ hs6)
  generalize ht6 : (evaluateHOLFiniteState t5 (.extCall fRead (.const 0) (.const 0) (vv kRA) (vv kRL))).2 = t6
    at hio hinv6
  rw [seq_normal (s := t5) (s₁ := t6) _ (by rw [← hn6, ← ht6])]
  let H' := writeH HP (cA j0F) j0F 0 nb
  have hinv6' : Inv (Cb codeTP H' EH0) (sBoot P0) Γ2 [] mainLocals3 t6 := hinv6
  rw [show Cprog = Cb emptyCode [] EH0 from rfl,
    nameP_congr (C := Cb emptyCode [] EH0) (C' := Cb codeTP H' EH0) rfl rfl]
  have hmono := evaluateHOLFiniteState_ioEvents_mono (nameP (Cb codeTP H' EH0) boolRecCs
    (.seq (.assign .local vBr (vv vPn)) (pinsP Cprog (envAllocP Cprog vPb (.const (BitVec.ofNat 64 8))
      (.seq (.store (vv vPb) (vv vBr)) (offCheckP Cprog (ConPanqueque.T.Lit.basisP Cprog ConPanqueque.T.Lit.basisKinds (frontAssigns3 (ConPanqueque.Prelude.restP3G fcP Cprog capF))))))))) t6 _ _ rfl
  have hev : (⟨.extCall fRead, [], bs.zip nb⟩ : _) ∈ t6.ffi.ioEvents := by rw [hio]; simp
  have hevP : (⟨.extCall fReadPins, [], bsP.zip nbP⟩ : _) ∈ t6.ffi.ioEvents := by
    rw [hio]
    have : t5.ffi.ioEvents = t3.ffi.ioEvents := rfl
    rw [this, hioP]; simp
  -- after the pins: the `Bool.rec` cell, the frontend's locals, the rest
  have hk2 : ∀ (bh : NIdx) (s1 : AState) (Γ1 : Env), StateOK s1 → s1.store.scratchOn = false →
      denoteN s1.store.ns default = some .anonymous →
      denoteN s1.store.ns bh = some boolRecName → PersN bh → Γ1.get vBr = some (Enc.idxW bh) →
      (∀ y, y ∉ [vPn, vKa, vBr] → Γ1.get y = Γ2.get y) →
      ∀ sP (EH' : List (BitVec 64)) (Γ' : Env), internReservedPins s1 = .ok ((), sP) →
      PinBlock EH' sP.pins → sP.pins.zeroLevel = default → EH'.length = 165 →
      (∀ y, y ∉ [vPn, vKa, vPb, vRs] → Γ'.get y = Γ1.get y) →
      SpecR (σ := σ) (Inv (C1 codeTP H' EH' sP.pins) sP Γ' [] mainLocals3)
        (envAllocP Cprog vPb (.const (BitVec.ofNat 64 8)) (.seq (.store (vv vPb) (vv vBr)) (offCheckP Cprog (ConPanqueque.T.Lit.basisP Cprog ConPanqueque.T.Lit.basisKinds (frontAssigns3 (ConPanqueque.Prelude.restP3G fcP Cprog capF))))))
        sP (ConPanqueque.T.Lit.basisTwin ConPanqueque.T.Lit.basisKinds >>= fun _ => (pure () : AM Unit))
        (fun _ _ _ st => V nb nbP st) := by
    intro bh s1 Γ1 hok1 hoff1 hA1 hbd1 hbp hbr hag1 sP EH' Γ' hrun hb hz hlen hag
    obtain ⟨hokP, hextP, hpo, hpp, hoff, -, -⟩ := internReservedPins_run hok1 hoff1 hrun
    have hr16 : sP.pins.reserved.length ≤ 16 := by
      rw [(denoteNL_get hpo.reserved).1, reserved_length]
    rw [envAllocP_congr (C := Cprog) (C' := C1 codeTP H' EH' sP.pins) rfl rfl]
    refine specR_envAllocI vPb _ 1 (by decide) (hD _ (by decide)) (fun v => rfl) (fun ws hws hroom => ?_)
    show SpecR (Inv (C1 codeTP H' (EH' ++ ws) sP.pins) sP _ [] mainLocals3) _ sP _ _
    have hag2 : ∀ j, j < 165 → (EH' ++ ws)[j]? = EH'[j]? := fun j hj => List.getElem?_append_left (by omega)
    have hb2 := pinBlock_agree hb hr16 hag2
    have hl2 : (EH' ++ ws).length = 166 := by simp [hlen, hws]
    refine specR_envStoreI (ctxOK_C1 _ _ _ _ hb2) (vv vPb) (vv vBr) 165 (by rw [C1_EH, hl2]; omega) (Enc.idxW bh)
      (by simp only [sev, vv, T.Env.get_cons, ite_true, C1_EH, hlen]; rfl)
      (by simp only [sev, vv, T.Env.get_cons, show vBr ≠ vPb by decide, ite_false]
          rw [hag _ (by decide), hbr]) ?_
    show SpecR (Inv (C1 codeTP H' ((EH' ++ ws).set 165 (Enc.idxW bh)) sP.pins) sP _ [] mainLocals3) _ sP _ _
    let EH3 := (EH' ++ ws).set 165 (Enc.idxW bh)
    have hb3 : PinBlock EH3 sP.pins := pinBlock_agree hb2 hr16 (fun j hj => by
      simp only [EH3]; rw [List.getElem?_set, ite_eq_right (by omega)])
    have hB3 : EH3[165]? = some (Enc.idxW bh) := List.getElem?_set_self (by omega)
    have hbdP : denoteN sP.store.ns bh = some boolRecName := denoteN_ext hbd1 hextP
    let C := C1 codeTP H' EH3 sP.pins
    have hC : C.code = codeMap (codeEntries C) := code_C1 _ _ _
    have hag' : ∀ y, y ∉ [vPn, vKa, vPb, vRs, vBr] → T.Env.get ((vPb, ecell (C1 codeTP H' EH' sP.pins) EH'.length) :: Γ') y
        = Γ2.get y := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp only [T.Env.get_cons, ite_eq_right hy.2.2.1]
      rw [hag y (by simp [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1]), hag1 y (by simp [hy.1, hy.2.1, hy.2.2.2.2])]
    -- the scratch tier off, then the pinned blocks interned
    refine specR_offCheckI (C := C) ⟨by decide, by decide, by decide, by decide⟩ (fun hoffA => ?_)
    rw [show ConPanqueque.T.Lit.basisP Cprog = ConPanqueque.T.Lit.basisP C from by
      funext ks r; exact basisP_congr (C := Cprog) (C' := C) rfl rfl ks r]
    have G : ConPanqueque.T.Lit.GenEnv C mainLocals3 12 :=
      ⟨ctxOK_C1 _ _ _ _ hb3, frontOK_C1 _ _ _ _, (boot_ok P0).2.2.1, ecodes_ok C hC, by decide, by decide,
        fun c hc j hj => List.mem_append_right _ (List.mem_append_right _ (gv_mem_basisLocals hc hj))⟩
    rw [show C = ctxH C C.H from (ctxH_self C).symm]
    refine ConPanqueque.T.Lit.basisP_spec ra G _ C.H _ _ [] sP (fun s' Γ4 H'' hpH ag4 hrun => ?_)
    obtain ⟨hist, hoff', -, hall⟩ := ConPanqueque.T.Lit.basisTwin_step _ hokP hoffA hrun
    have hpins' : s'.pins = sP.pins := hist.pins
    have hokP' := hist.ok
    have hpo' : PinsOK s' := hpo.mono hist.ext hist.pins
    have hbiS : ConPanqueque.T.Decl.BasisSt s'.store sP.pins.reserved := by
      rw [← hpins']; exact basisSt_of_twin hokP' hpo' hall
    have hpp' : PersPins s' := hpp.mono hist.pins
    have hb3' : PinBlock EH3 s'.pins := by rw [hpins']; exact hb3
    have hbd' : denoteN s'.store.ns bh = some boolRecName := denoteN_ext hbdP hist.ext
    obtain ⟨extra, hextra⟩ := hpH
    unfold frontAssigns3
    refine specR_assignI kZb _ (cA 0) (by decide) rfl ?_
    refine specR_assignI kZn _ (BitVec.ofNat 64 (3 * capF)) (by decide) rfl ?_
    refine specR_assignI fTN _ (cA 0) (by decide) rfl ?_
    refine specR_assignI fTL _ (cA capF) (by decide) rfl ?_
    refine specR_assignI fTE _ (cA (2 * capF)) (by decide) rfl ?_
    refine specR_assignI fCap _ (BitVec.ofNat 64 capF) (by decide) rfl ?_
    refine specR_assignI kRB _ (cA rbF) (by decide) rfl ?_
    refine specR_assignI kCapD _ (BitVec.ofNat 64 capD) (by decide) rfl ?_
    refine specR_assignI kZL _ 0 (by decide) rfl ?_
    refine specR_assignI kRM _ (BitVec.ofNat 64 (8 * (Lw - LwP) - 16)) (by decide) rfl ?_
    refine specR_assignI ConPanqueque.Prelude.kRPM _ (BitVec.ofNat 64 (8 * LwP - 16)) (by decide) rfl ?_
    refine specR_assignI ConPanqueque.Prelude.kRP _ (cA jP) (by decide) rfl ?_
    intro tf htf
    have g4 : ∀ y, y ≠ vPn → y ≠ vKa → (∀ c j, 0 ≤ j → y ≠ ConPanqueque.T.Lit.gv c j) →
        Γ4.get y = T.Env.get ((ocD, 0) :: (ocC, 0) :: (ocB, 0) :: (ocA, 0) ::
          (vPb, ecell (C1 codeTP H' EH' sP.pins) EH'.length) :: Γ') y :=
      fun y h1 h2 h3 => ag4 y h3 h1 h2
    have gvNe : ∀ (m : MlS), m.explode.head? ≠ some (BitVec.ofNat 8 'g'.toNat) → ∀ c j, 0 ≤ j → m ≠ ConPanqueque.T.Lit.gv c j :=
      fun m hm c j _ e => ConPanqueque.T.Lit.gv_ne_of hm e.symm
    have gRA : Γ4.get kRA = some (cA j0F) := by
      rw [g4 kRA (by decide) (by decide) (gvNe _ (by simp [kRA, ofString]))]
      simp (config := {decide := true}) only [T.Env.get_cons, ite_false]
      rw [hag _ (by decide), hag1 _ (by decide)]; decide
    have hHimg : (ctxH C H'').H = writeH (writeH (Himg ++ extra) (cellA (ctxH C H'') (j0F + (Lw - LwP)))
        (j0F + (Lw - LwP)) 0 nbP) (cellA (ctxH C H'') j0F) j0F 0 nb := by
      show H'' = _
      rw [← hextra]
      have e1 : writeH (Himg ++ extra) (cA jP) jP 0 nbP = HP ++ extra :=
        writeH_append Himg extra (cA jP) jP 0 nbP (fun b _ hb => by
          rw [Himg_length]; simp only [NH, jP]; rw [hlP] at hb; omega)
      have e2 : writeH (HP ++ extra) (cA j0F) j0F 0 nb = H' ++ extra :=
        writeH_append HP extra (cA j0F) j0F 0 nb (fun b _ hb => by
          rw [writeH_length, Himg_length]; simp only [NH]; rw [hl] at hb; omega)
      show H' ++ extra = writeH (writeH (Himg ++ extra) (cA jP) jP 0 nbP) (cA j0F) j0F 0 nb
      rw [e1, e2]
    have hal2 : (cellA (ctxH C H'') (j0F + 4096 + 1 + capD)).toNat % 8 = 0 :=
      cellA_aligned_add _ j0F (4096 + 1 + capD) hal (by
        have hov' : (cA j0F).toNat + 8 * Lw + 8 < 2 ^ 64 := hov
        have hL : 4096 + 1 + capD ≤ Lw := by simp [Lw, capD]
        show (cA j0F).toNat + 8 * (4096 + 1 + capD) < 2 ^ 64; omega)
    have hsz' : ∀ nb' : List (BitVec 8), nb'.length ≤ 8 * Lw → (inputOf nb' (leNat (nb'.take 8))).size < USize.size := by
      intro nb' hl'
      have h1 : (inputOf nb' (leNat (nb'.take 8))).size ≤ nb'.length := by simp [inputOf, ByteArray.size]
      have h2 : 8 * Lw < 2 ^ 64 := by simp [Lw]
      rw [USize.size_eq_two_pow, hbits]; omega
    rcases ConPanqueque.Prelude.rest_spec3G (hbi := hbiS) ra (ctxSt (ctxH C H'') s'.store)
        (ctxOK_St (ctxOK_H (ctxOK_C1 _ _ _ _ hb3) H'') _)
        (by ctx_tr (frontOK_C1 codeTP H' EH3 sP.pins))
        (let h := scrLay_C1 codeTP H' EH3 sP.pins; ⟨h.sep, h.fld, h.flm⟩)
        (frontCodes_St (frontCodes_ctxH (front_ok σ C hC)) _) (foldCodes_St (foldCodes_ctxH (fold_ok C hC (litsPinned_start _)) H'') _) rfl rfl rfl
        (feed_ok C hC) (fun _ => rfl) rfl rfl s' hokP' hoff'.1 hpo' hpp' trivial
        (ConRon.Bridge.denoteN_ext (ConRon.Bridge.denoteN_ext hA1 hextP) hist.ext) hb3' _ [] mainLocals3
        (fun x hx => by
          have h1 : ∀ y ∈ ConPanqueque.Prelude.ovVars, y ∈ mainLocals3 := fun y hy => by simp [mainLocals3, hy]
          have h2 : ∀ y ∈ ConPanqueque.Prelude.hzVars, y ∈ mainLocals3 := fun y hy => by simp [mainLocals3, hy]
          simp only [ConPanqueque.Prelude.rest3Vars, List.mem_append] at hx
          rcases hx with ((hx | hx) | hx) | hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · exact h1 x hx
          · exact h2 x hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; decide)
        rbF capD 0 capF j0F (Lw - LwP) LwP (by simp [capF]) (by simp [rbF]) (by simp [capF, natCap])
        (by simp [j0F]; omega) (by simp [Lw, LwP, capD])
        (by show j0F + (Lw - LwP) + LwP ≤ (ctxH C H'').H.length
            rw [hHimg, writeH_length, writeH_length, List.length_append, Himg_length]; simp only [NH]; omega)
        (by simp [LwP]) (by simp [Lw, LwP]) hal
        (by show (cA j0F).toNat + 8 * (Lw - LwP + LwP) + 8 < 2 ^ 64; rw [Nat.sub_add_cancel hLL]; exact hov) hbits
        (by simp [j0F, rbF, capF, capD]) hal2
        (by simp (config := {decide := true}) [T.Env.get_cons]; rfl)
        (by simp (config := {decide := true}) [T.Env.get_cons]; rfl)
        (by simp (config := {decide := true}) [T.Env.get_cons]; rfl)
        (by simp (config := {decide := true}) [T.Env.get_cons])
        (by simp (config := {decide := true}) [T.Env.get_cons, hpins', hz])
        (by simp (config := {decide := true}) [T.Env.get_cons]; rw [gRA]; rfl)
        (by simp (config := {decide := true}) [T.Env.get_cons])
        (by simp (config := {decide := true}) [T.Env.get_cons]; rfl)
        (by simp (config := {decide := true}) [T.Env.get_cons])
        nb hl nbP hlP (Himg ++ extra)
        (by show _ = (ctxH C H'').H.length; rw [hHimg, writeH_length, writeH_length]) hHimg
        (fcP := fcP) (Tw := Tw) (Q := Q)
        (hFC _ (ctxOK_St (ctxOK_H (ctxOK_C1 _ _ _ _ hb3) H'') _) (by ctx_tr (frontOK_C1 codeTP H' EH3 sP.pins))
          (let h := scrLay_C1 codeTP H' EH3 sP.pins; ⟨h.sep, h.fld, h.flm⟩)
          (foldCodes_St (foldCodes_ctxH (fold_ok C hC (litsPinned_start _)) H'') _)
          (ConPanqueque.Front.jobsCodes_St (ConPanqueque.T.Decl.jobsCodes_H (ConPanqueque.Code.pool_ok C hC (litsPinned_start _)) H'') _)
          rfl rfl rfl hbiS rfl rfl rfl)
        tf ⟨sr_raise htf.sr, htf.env, htf.mem, htf.decl⟩ with
        hs | ⟨w, hret, a, s3, -, hpost⟩
    · exact Or.inl hs
    · exact Or.inr ⟨w, hret, (), s', rfl, hV s' nb nbP a w s3 _ hokP' hoff'.1 hpo' hpp' hl hlP hpost⟩
  -- `Bool.rec`, then the pins
  have hk1 : ∀ (bh : NIdx) (s1 : AState) (Γ1 : Env), (∀ y, y ≠ vPn → y ≠ vKa → Γ1.get y = Γ2.get y) →
      Γ1.get vPn = some (Enc.idxW bh) → internName boolRecName (sBoot P0) = .ok (bh, s1) →
      SpecR (σ := σ) (Inv (Cb codeTP H' EH0) s1 Γ1 [] mainLocals3)
        (.seq (.assign .local vBr (vv vPn)) (pinsP Cprog (envAllocP Cprog vPb (.const (BitVec.ofNat 64 8))
          (.seq (.store (vv vPb) (vv vBr)) (offCheckP Cprog (ConPanqueque.T.Lit.basisP Cprog ConPanqueque.T.Lit.basisKinds (frontAssigns3 (ConPanqueque.Prelude.restP3G fcP Cprog capF)))))))) s1
        ((fun _ => internReservedPins >>= fun _ =>
          ConPanqueque.T.Lit.basisTwin ConPanqueque.T.Lit.basisKinds >>= fun _ => (pure () : AM Unit)) bh)
        (fun _ _ _ st => V nb nbP st) := by
    intro bh s1 Γ1 hag1 hpn hr
    obtain ⟨st1, hden1⟩ := ConRon.Bridge.Frontend.internName_sstep (boot_ok P0).1 hr
    have hoff1 : s1.store.scratchOn = false := by rw [st1.scratch]; exact (boot_ok P0).2.1
    have hbp := ConRon.Bridge.Frontend.PersN_of_denote st1.ok.wf hoff1 hden1
    refine specR_assignI vBr (vv vPn) (Enc.idxW bh) (hD _ (by decide)) (by simpa [sev, vv] using hpn) ?_
    rw [show Cprog = Cb emptyCode [] EH0 from rfl, pinsP_Cb emptyCode codeTP [] EH0 H' EH0]
    refine pins_spec ra codeTP pinCodes_T mainLocals3 (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide) H' s1 _ []
      (fun _ => ConPanqueque.T.Lit.basisTwin ConPanqueque.T.Lit.basisKinds >>= fun _ => pure ())
      (fun sP EH' Γ' hrun hb hz hlen hag => hk2 bh s1 _ st1.ok hoff1
        (ConRon.Bridge.denoteN_ext (boot_ok P0).2.2.1 st1.ext) hden1 hbp (by simp [T.Env.get_cons])
        (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
          simp only [T.Env.get_cons, ite_eq_right hy.2.2]; exact hag1 y hy.1 hy.2.1) sP EH' Γ' hrun hb hz hlen hag)
  rcases name_spec ra (Cb codeTP H' EH0) (ctxOK_Cb codeTP H' EH0 (fun _ _ => rfl)) (frontOK_Cb codeTP H' EH0)
      pinCodes_T.nstr mainLocals3 (hD _ (by decide)) (hD _ (by decide)) boolRecName boolRecCs (by decide)
      (fun c hc => by simp only [boolRecCs, List.mem_cons, List.not_mem_nil, or_false] at hc
                      rcases hc with rfl | rfl <;> decide) (sBoot P0) (boot_ok P0).1 (boot_ok P0).2.2.1 Γ2 [] _ hk1 t6 hinv6' with
    hs4 | ⟨w, hret, -, -, -, hv⟩
  · exact Or.inl hs4
  · exact Or.inr ⟨⟨w, hret⟩, nb, bs, hl, by rw [hbl, hl], hmono.subset hev, nbP, bsP, hlP, by rw [hblP, hlP],
      hmono.subset hevP, hv⟩


set_option maxHeartbeats 4000000 in
/-- The body after the declarations, with the fold's call. -/
theorem core_verdict3 (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeTP) (hbe : t.be = false)
    (hloc : ∀ x ∈ mainLocals3, ∃ w, t.locals.lookup x = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState t mainCore3).1 ∨
      ((∃ w, (evaluateHOLFiniteState t mainCore3).1 = some (.returned (.val (.word w)))) ∧
        ∃ nb bs : List (BitVec 8), nb.length = 8 * (Lw - LwP) ∧
          ⟨.extCall fRead, [], bs.zip nb⟩ ∈ (evaluateHOLFiniteState t mainCore3).2.ffi.ioEvents ∧
          ∃ nbP : List (BitVec 8), Verdict3' nb nbP) := by
  have hsz' : ∀ nb' : List (BitVec 8), nb'.length ≤ 8 * Lw → (inputOf nb' (leNat (nb'.take 8))).size < USize.size := by
    intro nb' hl'
    have h1 : (inputOf nb' (leNat (nb'.take 8))).size ≤ nb'.length := by simp [inputOf, ByteArray.size]
    have h2 : 8 * Lw < 2 ^ 64 := by simp [Lw]
    rw [USize.size_eq_two_pow, hbits]; omega
  rcases core_verdict3G ra hbits t hm hg hbe hloc (ConPanqueque.Front.foldCallP (vv ConPanqueque.Prelude.kPS))
      (ConPanqueque.Bridge.checkDeclsPureB .verified) (fun _ _ _ _ _ _ _ => True)
      (fun C hok hf hsl hc _ hs hpl hfe hbi _ _ _ => ConPanqueque.Prelude.foldFC ra C hok hf hsl hc hs hpl hfe mainLocals3
        (fun x hx => by
          have h1 : ∀ y ∈ ConPanqueque.Prelude.ovVars, y ∈ mainLocals3 := fun y hy => by simp [mainLocals3, hy]
          have h2 : ∀ y ∈ ConPanqueque.Prelude.hzVars, y ∈ mainLocals3 := fun y hy => by simp [mainLocals3, hy]
          simp only [ConPanqueque.Prelude.rest3Vars, List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · exact h1 x hx
          · exact h2 x hx) hbi)
      (fun nb nbP _ => Verdict3' nb nbP)
      (fun s' nb nbP a w s4 st hokP hoff hpo hpp hl hlP hpost =>
        ConPanqueque.Prelude.post3_verdict hokP hoff hpo hpp trivial
          (hsz' nb (by rw [hl]; omega)) (hsz' nbP (by rw [hlP]; simp [LwP, Lw])) hpost) with
    hs | ⟨hr, nb, bs, hl, -, hev, nbP, -, -, -, -, hv⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hr, nb, bs, hl, hev, nbP, hv⟩

/-- **The whole program's verdict.** -/
theorem main_verdict3 (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeTP) (hbe : t.be = false) :
    Stop (evaluateHOLFiniteState t mainBody3P).1 ∨
      ((∃ w, (evaluateHOLFiniteState t mainBody3P).1 = some (.returned (.val (.word w)))) ∧
        ∃ nb bs : List (BitVec 8), nb.length = 8 * (Lw - LwP) ∧
          ⟨.extCall fRead, [], bs.zip nb⟩ ∈ (evaluateHOLFiniteState t mainBody3P).2.ffi.ioEvents ∧
          ∃ nbP : List (BitVec 8), Verdict3' nb nbP) := by
  obtain ⟨t', L, h1, h2, h3, h4, h5, h6, -, e⟩ := decsZ_eval mainCore3 mainLocals3 t
  unfold mainBody3P
  rw [e]
  have hm' : InitMem t' := ⟨fun a hal hb1 hb2 => by rw [h1, h2]; exact hm.zero a hal hb1 hb2⟩
  have hg' : InitGlobals t' codeTP := by
    obtain ⟨c, d, n1, n2, n3, n4, k, ht, eo, lit, et⟩ := hg
    exact ⟨by rw [h4]; exact c, by rw [h3]; exact d, by rw [h3]; exact n1, by rw [h3]; exact n2, by rw [h3]; exact n3,
      by rw [h3]; exact n4, by rw [h3]; exact k, by rw [h3]; exact ht, by rw [h3]; exact eo, by rw [h3]; exact lit,
      by rw [h3]; exact et⟩
  exact core_verdict3 ra hbits t' hm' hg' (by rw [h5]; exact hbe) h6

/-- The wholesale parse's result is the one-chunk parse's: con-leche states the two parses' agreement on results only. -/
theorem parseChunks_one {b : ByteArray} {r : ConLeche.Frontend.ParseResultD} (hsz : b.size < USize.size)
    (h : ConLeche.Frontend.parseBytes b = .ok r) : ConLeche.Frontend.parseChunks [b] = .ok r := by
  have e := ConLeche.Frontend.parseChunks_toOption_parseBytes [b] (by simpa [ConLeche.Frontend.concatBytes] using hsz)
  rw [show ConLeche.Frontend.concatBytes [b] = b by simp [ConLeche.Frontend.concatBytes], h] at e
  cases hp : ConLeche.Frontend.parseChunks [b] with
  | error x => rw [hp] at e; simp [Except.toOption] at e
  | ok x => rw [hp] at e; simp [Except.toOption] at e; rw [e]

/-- **con-leche's fold accepts what the program accepts, at con-leche's built-in prelude.**  If
`main` returns, the read input parses (con-leche's one-chunk parse `parseChunks`), con-leche's
built-in prelude parses, and con-leche's pure fold accepts the input prepared with that prelude
(`preparePrelude`: the prelude's records first, the stream's identical copies of them dropped). -/
theorem main_pipeline_prelude_P (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeTP) (hbe : t.be = false) (w : BitVec 64)
    (hret : (evaluateHOLFiniteState t mainBody3P).1 = some (.returned (.val (.word w)))) :
    ∃ nb bs : List (BitVec 8), ⟨.extCall fRead, [], bs.zip nb⟩ ∈ (evaluateHOLFiniteState t mainBody3P).2.ffi.ioEvents ∧
      ∃ r, ConLeche.Frontend.parseChunks [inputOf nb (leNat (nb.take 8))] = .ok r ∧
        ∃ pre, ConLeche.Frontend.builtinPreludeE = .ok pre ∧
          ∃ nbP : List (BitVec 8), ∃ pins, (pins = [] ∨ ∃ rP, ConLeche.Frontend.parseBytes
              (inputOf nbP (leNat (nbP.take 8))) = .ok rP ∧ ConPanqueque.Prelude.decodePins rP.decls.toList = some pins) ∧
            ∃ E, ConLeche.PureRun pins (ConLeche.Frontend.preparePrelude pre r.decls).toList ConLeche.Env.empty E := by
  rcases main_verdict3 ra hbits t hm hg hbe with hs | ⟨-, nb, bs, hl, hev, nbP, rc, hrc, hpre⟩
  · exact absurd hret (stop_ne_returned hs _)
  refine ⟨nb, bs, hev, rc, ?_, hpre.imp fun _ h => ⟨h.1, nbP, h.2⟩⟩
  have hsz : (inputOf nb (leNat (nb.take 8))).size < USize.size := by
    have h1 : (inputOf nb (leNat (nb.take 8))).size ≤ nb.length := by
      simp [inputOf, ByteArray.size]
    rw [USize.size_eq_two_pow, hbits]; rw [hl] at h1; simp [Lw, LwP] at h1; omega
  exact parseChunks_one hsz hrc

/-! ## The emitted program

The program `scripts/Emit.lean` prints is the proved one with two emit-time rewrites:

* every failure exit `hang` replaced by the tail call `return die();` (`dieT`,
  `ConPanqueque/Logic/Die.lean`), and the function `die` (body `hang`) added to the code table;
  by `dieT_sim` this only adds ways to stop;
* then the scope of every constant declaration narrowed (`narrowT`,
  `ConPanqueque/Logic/NarrowDefs.lean`), in `main` and in every body of the table; by
  `narrowT_sim` the result and the FFI trace are those of the program before narrowing.

So the theorem carries over. -/

/-- `main` with the failure exits replaced. -/
def mainBody3D : ProgHOL 64 := dieT mainBody3P

/-- The code table with `die` added and the failure exits replaced. -/
noncomputable def codeD : Code := codeMap (dieEntries (codeEntries Cg))

/-- `main`, as emitted. -/
def mainBody3 : ProgHOL 64 := narrowT mainBody3D

/-- The emitted code table. -/
noncomputable def codeT : Code := codeMap (narrowEntries (dieEntries (codeEntries Cg)))

set_option maxRecDepth 100000 in
theorem codeEntries_die_none : (codeEntries Cg).lookup fDie = none := by kernel_rfl

theorem codeRel_D : CodeRel codeTP codeD where
  none := by rw [codeTP, codeMap_lookup]; exact codeEntries_die_none
  die := by rw [codeD, codeMap_lookup, dieEntries_lookup, ite_eq_left rfl]
  other f hf := by rw [codeD, codeTP, codeMap_lookup, codeMap_lookup, dieEntries_lookup, ite_eq_right hf]

theorem nCode_T : NCode codeD codeT := fun f => by
  rw [codeT, codeD, codeMap_lookup, codeMap_lookup, narrowEntries_lookup]

/-- The theorem for the program before narrowing. -/
theorem main_pipeline_prelude_D (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeD) (hbe : t.be = false) (w : BitVec 64)
    (hret : (evaluateHOLFiniteState t mainBody3D).1 = some (.returned (.val (.word w)))) :
    ∃ nb bs : List (BitVec 8), ⟨.extCall fRead, [], bs.zip nb⟩ ∈ (evaluateHOLFiniteState t mainBody3D).2.ffi.ioEvents ∧
      ∃ r, ConLeche.Frontend.parseChunks [inputOf nb (leNat (nb.take 8))] = .ok r ∧
        ∃ pre, ConLeche.Frontend.builtinPreludeE = .ok pre ∧
          ∃ nbP : List (BitVec 8), ∃ pins, (pins = [] ∨ ∃ rP, ConLeche.Frontend.parseBytes
              (inputOf nbP (leNat (nbP.take 8))) = .ok rP ∧ ConPanqueque.Prelude.decodePins rP.decls.toList = some pins) ∧
            ∃ E, ConLeche.PureRun pins (ConLeche.Frontend.preparePrelude pre r.decls).toList ConLeche.Env.empty E := by
  -- the same start with the proved code table
  let t0 : PState σ := { t with code := codeTP }
  have ht : t = { t0 with code := codeD } := by
    obtain ⟨c, _⟩ := hg
    cases t; simp only at c; subst c; rfl
  have hg0 : InitGlobals t0 codeTP := by
    obtain ⟨_, d, n1, n2, n3, n4, k, hh, eo, lit, et⟩ := hg
    exact ⟨rfl, d, n1, n2, n3, n4, k, hh, eo, lit, et⟩
  have hsim := dieT_sim t0 (c' := codeD) codeRel_D mainBody3P
  rw [← ht] at hsim
  unfold mainBody3D at hret ⊢
  rcases hsim with hs | he
  · exact absurd hret (stop_ne_returned hs _)
  rw [he] at hret ⊢
  exact main_pipeline_prelude_P ra hbits t0 ⟨hm.zero⟩ hg0 hbe w hret

/-- **con-leche's fold accepts what the program accepts, at con-leche's built-in prelude.**  If
`main` returns, the read input parses (con-leche's one-chunk parse `parseChunks`), con-leche's
built-in prelude parses, and con-leche's pure fold accepts the input prepared with that prelude
(`preparePrelude`: the prelude's records first, the stream's identical copies of them dropped). -/
theorem main_pipeline_prelude (ra : ConPanqueque.Hash.RuntimeAssumptions) (hbits : System.Platform.numBits = 64)
    (t : PState σ) (hm : InitMem t) (hg : InitGlobals t codeT) (hbe : t.be = false) (w : BitVec 64)
    (hret : (evaluateHOLFiniteState t mainBody3).1 = some (.returned (.val (.word w)))) :
    ∃ nb bs : List (BitVec 8), ⟨.extCall fRead, [], bs.zip nb⟩ ∈ (evaluateHOLFiniteState t mainBody3).2.ffi.ioEvents ∧
      ∃ r, ConLeche.Frontend.parseChunks [inputOf nb (leNat (nb.take 8))] = .ok r ∧
        ∃ pre, ConLeche.Frontend.builtinPreludeE = .ok pre ∧
          ∃ nbP : List (BitVec 8), ∃ pins, (pins = [] ∨ ∃ rP, ConLeche.Frontend.parseBytes
              (inputOf nbP (leNat (nbP.take 8))) = .ok rP ∧ ConPanqueque.Prelude.decodePins rP.decls.toList = some pins) ∧
            ∃ E, ConLeche.PureRun pins (ConLeche.Frontend.preparePrelude pre r.decls).toList ConLeche.Env.empty E := by
  -- the same start with the table before narrowing
  let t1 : PState σ := { t with code := codeD }
  have ht : t = { t1 with code := codeT } := by
    obtain ⟨c, _⟩ := hg
    cases t; simp only at c; subst c; rfl
  have hg1 : InitGlobals t1 codeD := by
    obtain ⟨_, d, n1, n2, n3, n4, k, hh, eo, lit, et⟩ := hg
    exact ⟨rfl, d, n1, n2, n3, n4, k, hh, eo, lit, et⟩
  obtain ⟨h1, h2⟩ := narrowT_sim t1 (c' := codeT) nCode_T mainBody3D
  rw [← ht] at h1 h2
  unfold mainBody3 at hret ⊢
  rw [h1] at hret
  rw [h2]
  exact main_pipeline_prelude_D ra hbits t1 ⟨hm.zero⟩ hg1 hbe w hret

end ConPanqueque.Start
