import ConPanqueque.T.Decl.StepDefn
import ConPanqueque.T.Decl.GenSpec
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# One kind of a one-constant record: the name's stop, the flush, the kind's check

`stepKind`: a record of one constant whose name is the pinned `String` stops the program. The twin fails at every
such record: its gate after the check (`strGateAfter`) needs `String`'s projection table, which only an inductive
block installs. At every other name the twin's string gates do nothing.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- The flush of `checkDeclStep` (caches, then fresh memos). -/
theorem stepFlush_run (s : AState) :
    (flushCaches >>= fun _ => (get : AM AState) >>= fun s' => set { s' with memos := Memos.empty }) s =
      .ok ((), flushedS true s) := by
  simp [flushCaches, flushedS, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

def stQ := ofString "st_q"
def stT := ofString "st_t"
def stN := ofString "st_n"
def stA := ofString "st_a"
def stV := ofString "st_v"
def stH := ofString "st_h"
def stR := ofString "st_r"
def stS := ofString "st_s"
def stLocals : List MlS := [stT, stN, stA, stV, stH, stR, lJ0]

/-- The hint word of a record: at `o + 5` for a definition, else `0`. -/
def hintE (hint : Bool) : ExpHOL 64 := if hint then .load .one (.op .add [vv stQ, .const 40]) else .const 0

/-- A stop at the name `String`, then the flush, then the kind's check `kf` (value word at `o + 4`, hint at
`o + 5` when `hint`). -/
def stepKind (C : Ctx) (kf : MlS) (hint : Bool) (ex : List (ExpHOL 64) := []) : ProgHOL 64 :=
  .seq (.assign .local stN (.load .one (.op .add [vv stQ, .const 8])))
  (.seq (.assign .local stA (.load .one (.const (ecell C (C.PO + PIN_STRING)))))
  (.ite (.cmp .equal (vv stN) (vv stA)) hang
  (flushCode C (flushRegions true)
  (.seq (.assign .local stV (.load .one (.op .add [vv stQ, .const 32])))
  (.seq (.assign .local stH (hintE hint))
  (.seq (.call (some (some (.local, stR), none)) kf (.op .add [vv stQ, .const 8] :: vv stV :: vv stH :: ex))
  (.return (vv stR))))))))

section
variable {σ : Type}

theorem st_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ stLocals → (ctxEnv C ++ [stQ, stS].zip vals).get x = none :=
  Knot.params_none C stLocals [stQ, stS] vals (by decide) (by decide)

set_option maxHeartbeats 1000000 in
/-- **`stepKind`** at a record whose constant's name is `n`, from the kind's check at a name that is not `String`. -/
theorem stepKind_spec (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (C : Ctx) (hok : CtxOK C)
    (hpl : C.saved = none) (o : Nat) (wS wT : BitVec 64) (d : IDeclaration) (n : NIdx) (wv wh : BitVec 64)
    (kf : MlS) (hint : Bool) (ex : List (ExpHOL 64)) (exv : List (BitVec 64)) (ps : List MlS) (B : ProgHOL 64)
    (hn : C.H[o + 1]? = some (Enc.idxW n)) (hv : C.H[o + 4]? = some wv)
    (hh : if hint then C.H[o + 5]? = some wh else wh = 0)
    (hex : (ex = [] ∧ exv = []) ∨ (ex = [vv stS] ∧ exv = [wS]))
    (hnd : ps.Nodup) (hlen : (cellA C (o + 1) :: wv :: wh :: exv).length = ps.length)
    (hcode : C.code.lookup kf = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one)) (s : AState)
    (hB : n ≠ C.pins.names[PIN_STRING]! → ∀ s', SpecR (σ := σ) (Pre C s' (ps.zip (cellA C (o + 1) :: wv :: wh :: exv))) B s'
      (checkDecl mode pins C.fe d) (PostStep C)) :
    SpecR (σ := σ) (Inv C s ((stT, wT) :: (ctxEnv C ++ [stQ, stS].zip [cellA C o, wS])) [] (ctxLocals ++ stLocals))
      (stepKind C kf hint ex) s (checkDeclStep mode pins C.fe d) (PostStep C) := by
  unfold stepKind
  refine UD.specR_heapLoadI' (C := C) stN _ (o + 1) _ hn (by decide)
    (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add8 C o) ?_
  refine specR_envLoadI stA _ (C.PO + PIN_STRING) _ (by decide) rfl (Gen.name_cell hok PIN_STRING (by decide)) ?_
  refine Str.specR_boolI _ (n == C.pins.names[PIN_STRING]!) (Str.sev_eqB (v1 := Enc.idxW n)
    (v2 := Enc.idxW C.pins.names[PIN_STRING]!) (by simp +decide [Env.get]) (by simp +decide [Env.get]; try rfl) (Str.idx_eqB _ _))
    (fun _ => specR_hangI) (fun hne => ?_)
  have hstr : n ≠ C.pins.names[PIN_STRING]! := by simpa using hne
  unfold checkDeclStep
  refine specR_congr (m' := (flushCaches >>= fun _ => (get : AM AState) >>= fun s' =>
    set { s' with memos := Memos.empty }) >>= fun _ => checkDecl mode pins C.fe d >>= fun fe => pure fe)
    (by simp only [bind_assoc, bind_pure]) ?_
  refine specR_flushTopI (C := C) hok hpl true _ (stepFlush_run s) (by decide) ?_
  refine UD.specR_heapLoadI' (C := C) stV _ (o + 4) _ hv (by decide)
    (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ctxEnv]; exact cellA_add_ofNat C o 4) ?_
  have hcall : ∀ s', SpecR (σ := σ) (Inv C s' ((stH, wh) :: (stV, wv) :: Env.kill ((stA, Enc.idxW C.pins.names[PIN_STRING]!) ::
      (stN, Enc.idxW n) :: (stT, wT) :: (ctxEnv C ++ [stQ, stS].zip [cellA C o, wS])) [lJ0]) [] (ctxLocals ++ stLocals))
      (.seq (.call (some (some (.local, stR), none)) kf (.op .add [vv stQ, .const 8] :: vv stV :: vv stH :: ex))
        (.return (vv stR))) s' (checkDecl mode pins C.fe d >>= fun fe => pure fe) (PostStep C) := by
    intro s'
    refine specR_callNC (C := C) (D := ctxLocals ++ stLocals) stR kf ps _ B (cellA C (o + 1) :: wv :: wh :: exv) hnd hlen
      (by decide) hcode ?_ (PostStep C)
      (fun a w s' C' => ∃ EH envM tblM H, C' = ctxNewT C a EH envM tblM H ∧ C.EH <+: EH ∧ C.H <+: H ∧ CtxOK C' ∧
        TblGate a ∧ FlagsOK a ∧ LitsPinned a C.pins)
      (fun a w s' st ⟨EH, envM, tblM, H, hpE, hpH, hokN, hsr, hgt, hfl, hlp⟩ =>
        ⟨ctxNewT C a EH envM tblM H, ⟨EH, envM, tblM, H, rfl, hpE, hpH, hokN, hgt, hfl, hlp⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ps _ hlen hlk) (hB hstr s'))
      (fun a w s5 C5 ⟨EH, envM, tblM, H, eC, hpE, hpH, hokN, hgt, hfl, hlp⟩ => ?_)
    · refine ⟨by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ctxEnv]; exact cellA_add8 C o,
        by simp +decide [Env.get], by simp +decide [Env.get], ?_⟩
      rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · trivial
      · exact ⟨by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ctxEnv], trivial⟩
    subst eC
    exact specR_returnI _ w (by simp +decide [Env.get])
      (fun t ht => ⟨EH, envM, tblM, H, hpE, hpH, hokN, sr_of_eq ht.sr rfl rfl rfl rfl, hgt, hfl, hlp⟩)
  cases hint
  · simp only [Bool.false_eq_true, ite_false] at hh
    subst hh
    exact specR_assignI stH (.const 0) 0 (by decide) rfl (hcall _)
  · simp only [ite_true] at hh
    exact UD.specR_heapLoadI' (C := C) stH _ (o + 5) _ hh (by decide)
      (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ctxEnv]; exact cellA_add_ofNat C o 5) (hcall _)

end

end ConPanqueque.T.Decl
