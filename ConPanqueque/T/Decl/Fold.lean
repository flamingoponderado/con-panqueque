import ConPanqueque.T.Decl.Step
import ConPanqueque.T.Decl.PinDec3
import ConPanqueque.T.HeapMark
import ConPanqueque.T.Decl.Scratch
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The fold over the records: `checkDeclsPureGo`

The records are a block of pointers in the value heap; each is checked by `checkDeclStep` in the context the
previous one left, which keeps every code fact (`ctx_tr`), the records' encodings (they lie below the heap mark,
the floor stays), and the fold's invariants.

The value heap is reclaimed per record: the fold reads the heap top before the step (`fo_m`, `specR_markI`) and
puts it back after (`specR_resetI`). Everything that outlives a record is outside the value heap (the stores, the
memos and caches, the environment heap and its tables), or below the mark (the records, the pin sets), so the
step's allocations are all garbage once it returns.

The fold refines the bracketed twin `checkDeclsBGo` (`Bridge/ScratchFold.lean`): at each record's boundary
the scratch tier must be closed (`scrOnE`, a stop otherwise); a value record's step runs inside the scratch
tier (`openK` before it, `closeK` after it, `T/Decl/Scratch.lean`), so the expressions it builds are dropped
with the tier instead of filling the persistent tables.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- The level comparison's code. -/
structure LvlCodes (C : Ctx) : Prop where
  sub : C.code.lookup LSub.fSubst = some (LSub.substParams.map (fun p => (p, ShapeHOL.one)), LSub.substBody C, .one)
  neq : C.code.lookup NEq.fNeq = some ([(NEq.pNa, .one), (NEq.pNb, .one)], NEq.neqBody, .one)
  simp : C.code.lookup LSimp.fSimp = some ([(LEq.pLa, .one)], LSimp.simpBody C, .one)
  nz : C.code.lookup LLeq.fNz = some ([(LEq.pLa, .one)], LLeq.nzBody, .one)
  comb : C.code.lookup LComb.fComb = some ([(LEq.pLa, .one), (LEq.pLb, .one)], LComb.combBody C, .one)
  byc : C.code.lookup LLeq.fByC = some (LLeq.bcParams.map (fun p => (p, ShapeHOL.one)), LLeq.bcBody C, .one)
  itag : C.code.lookup LLeq.fITag = some ([(LEq.pLa, .one)], LLeq.itagBody, .one)
  imax : C.code.lookup LLeq.fImax = some (LLeq.leqParams.map (fun p => (p, ShapeHOL.one)), LLeq.imBody C, .one)
  eq : C.code.lookup LEq.fLvlEq = some ([(LEq.pLa, .one), (LEq.pLb, .one)], LEq.lvlEqBody, .one)
  rest : C.code.lookup LLeq.fRest = some (LLeq.leqParams.map (fun p => (p, ShapeHOL.one)), LLeq.restBody, .one)
  leq : C.code.lookup LLeq.fLeq = some (LLeq.leqParams.map (fun p => (p, ShapeHOL.one)), LLeq.leqBody, .one)
  x : LLeq.LvlXC C

section
variable {σ : Type}

/-- The level comparison's spec, as `thm_spec` takes it. -/
theorem eqvS_of {C : Ctx} (hok : CtxOK C) (hl : LvlCodes C) :
    ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostLB (ctxH C H) o w s' st) := fun H u v s lu lv hu hv hco =>
  specR_mono (LLeq.lvlEqQ_spec C hok hl.sub hl.neq hl.simp hl.nz hl.comb hl.byc hl.itag hl.imax hl.eq hl.rest hl.leq hl.x H u v s
    lu lv hu hv hco.rl hco.le) (fun _ h => h) (fun _ _ _ _ h => h.2.2)

/-- The level comparison's spec at every context laid out as `C`, as the inductive step takes it. -/
theorem eqvA_of {C : Ctx} (hl : LvlCodes C) :
    ∀ (C' : Ctx), SameLay C C' → CtxOK C' → ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState)
      (lu lv : ConLeche.Level), denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C' H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostLB (ctxH C' H) o w s' st) := by
  intro C' hsl hok'
  have hl' : LvlCodes C' := by rw [hsl]; ctx_tr hl
  exact eqvS_of hok' hl'

/-- The level comparison's spec at a denoting pair, the caches read off the entry state. -/
theorem hLE_of {C : Ctx} (hok : CtxOK C) (hl : LvlCodes C) :
    ∀ (H : List (BitVec 64)) s1 (u v : LIdx), C.H <+: H → (denoteL s1.store.ls u).isSome = true →
      (denoteL s1.store.ls v).isSome = true →
      SpecR (σ := σ) (Pre (ctxH C H) s1 [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s1 (lvlEq? u v)
        (LLeq.PostLB (ctxH C H)) := by
  intro H s1 u v _ hu hv
  refine specR_atEntry fun t ht => ?_
  obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp hv
  exact eqvS_of hok hl H u v s1 lu lv hlu hlv ht.1.cok

/-! ## A memory-neutral external call

`@f(0, 0, 0, 0)` reads and writes no bytes: either the oracle ends the run (a stop) or the call returns with
memory, locals, globals and code as they were (only the FFI state moves). The fold uses it (`fRel`) so the
C side can give the kernel back the pages of the emptied memo and cache tables that read all zero; such a
page reads zero again afterwards, so no value the program can read changes. -/

theorem callFFI_ret_nil {st : HolFfiState σ} {nm : HolFfiName} {c : List (BitVec 8)} {st' : HolFfiState σ}
    {nb : List (BitVec 8)} (h : callFFIHOL st nm c [] = .ret st' nb) : nb = [] := by
  unfold callFFIHOL at h
  split at h
  · simp only [HolFfiResult.ret.injEq] at h; rw [← h.2]
  · split at h
    · split at h
      · simp only [HolFfiResult.ret.injEq] at h; rw [← h.2]; apply List.eq_nil_of_length_eq_zero; assumption
      · cases h
    · cases h

/-- `@f(0, 0, 0, 0); rest`: the continuation runs from the same invariant. -/
theorem specR_ffiNopI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (f : MlS)
    (h : SpecR (Inv C s Γ M D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.extCall f (.const 0) (.const 0) (.const 0) (.const 0)) rest) s m R := by
  refine specR_step (Q := Inv C s Γ M D) ?_ h
  intro t ht
  rw [evaluateHOLFiniteState_extCall_source]
  have e0 : @evalHOLFinite 64 σ _ t (fun a => Classical.propDecidable (t.memaddrs a)) (.const 0) =
      some (.val (.word 0)) := by simp only [evalHOLFinite]; exact inv_ev ht rfl
  rw [e0]
  have h0 : ∀ g, readBytearrayWordHOL (byteWidth := 8) (0 : BitVec 64) (BitVec.toNat (0 : BitVec 64)) g = some [] :=
    fun g => rfl
  simp only [h0]
  cases hffi : callFFIHOL t.ffi (.extCall f) [] [] with
  | final ev => exact Or.inl (Or.inr ⟨ev, rfl⟩)
  | ret ffi' nb =>
    have hnb : nb = [] := callFFI_ret_nil hffi
    subst hnb
    refine Or.inr ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, fun x v hx => ht.env x v hx, fun a v hav => ht.mem a v hav,
      fun x hx => ht.decl x hx⟩

end


def foP := ofString "fo_p"
def foI := ofString "fo_i"
def foN := ofString "fo_n"
def foQ := ofString "fo_q"
def foR := ofString "fo_r"
def fFold := ofString "checkDeclsGo"
def foS := ofString "fo_s"
/-- The heap mark: the heap top before the record's step, put back after it. -/
def foM := ofString "fo_m"
/-- The record's kind tag. -/
def foT := ofString "fo_t"
def foParams : List MlS := [foP, foI, foN, foS]
def foLocals : List MlS := [foQ, foR, foM, foT, lJ0]
/-- The page-release call (`pancake/ffi_checker.c`'s `ffirelease`): after the heap reset, the emptied memo
and cache tables' all-zero pages go back to the kernel. -/
def fRel := ofString "release"

/-- After a record: the heap reset, the page release, the next records. -/
def foldTail : ProgHOL 64 :=
  .seq (.assign .global gHt (vv foM))
  (.seq (.extCall fRel (.const 0) (.const 0) (.const 0) (.const 0))
  (.seq (.call (some (some (.local, foR), none)) fFold [vv foP, .op .add [vv foI, .const 1], vv foN, vv foS])
    (.return (vv foR))))

/-- The record's step, then `rest`. -/
def stepCallP (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, foR), none)) fStep [vv foQ, vv foS]) rest

/-- A bracketed record's tag: 1 (definition) or 2 (theorem). -/
def valE : ExpHOL 64 := .cmp .lower (.op .sub [vv foT, .const 1]) (.const 2)

/-- Check records `i …` of the pointer block at `foP`; the value heap is reset after each record, and a definition
or theorem is checked inside the scratch tier. -/
def foldBody (C : Ctx) : ProgHOL 64 := prologue foLocals
  (.ite (.cmp .lower (vv foI) (vv foN))
    (.seq (.assign .local foQ (.load .one (.op .add [vv foP, .op .add [.panop .mul [vv foI, .const 8], .const 8]])))
    (.seq (.assign .local foM (.var .global gHt))
    (.seq (.assign .local foT (.load .one (vv foQ)))
    (.seq (.ite scrOnE hang .skip)
    (.ite valE (openK C (stepCallP (closeK C foldTail))) (stepCallP foldTail))))))
    (.return (.const 0)))

/-- Every function the fold calls. -/
structure FoldCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  dc : DeclCodes mode C
  lc : LvlCodes C
  step : C.code.lookup fStep = some ([stQ, stS].map (fun p => (p, ShapeHOL.one)), stepBody C, .one)
  fold : C.code.lookup fFold = some (foParams.map (fun p => (p, ShapeHOL.one)), foldBody C, .one)
  kd : C.code.lookup fKd = some (kddParams.map (fun p => (p, ShapeHOL.one)), kdBody C, .one)
  kt : C.code.lookup fKt = some (kdParams.map (fun p => (p, ShapeHOL.one)), ktBody C, .one)
  ko : C.code.lookup fKo = some (kdParams.map (fun p => (p, ShapeHOL.one)), koBody C, .one)
  ka : C.code.lookup fKa = some (kdParams.map (fun p => (p, ShapeHOL.one)), kaBody C, .one)
  ic : IndCodes mode C
  kq : C.code.lookup Quot.fKq = some (kdParams.map (fun p => (p, ShapeHOL.one)), Quot.kqBody C, .one)
  qc : Quot.QCodes mode C
  dec : DecCodes C
  dk : DmKdCodes mode C
  rp : RpCodes mode C

set_option maxRecDepth 8000 in
/-- The inductive record's code at the next record's context, at any store floor. -/
theorem kiCodes_newS {mode : ConLeche.CheckMode} {C : Ctx} (hc : Ind.KICodes mode C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (St : EStore) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : Ind.KICodes mode (ctxNewS C St fe EH envM tblM H) where
  bh := by rw [← fe_setLits hb]; ctx_tr hc.bh
  bp := by rw [← fe_setLits hb]; ctx_tr hc.bp
  rbf := by rw [← fe_setLits hb]; ctx_tr hc.rbf
  ipo := by rw [← fe_setLits hb]; ctx_tr hc.ipo
  pst := by rw [← fe_setLits hb]; ctx_tr hc.pst
  br := by rw [← fe_setLits hb]; ctx_tr hc.br
  brS := by rw [← fe_setLits hb]; ctx_tr hc.brS
  cbk := by rw [← fe_setLits hb]; ctx_tr hc.cbk
  spk := by rw [← fe_setLits hb]; ctx_tr hc.spk
  bsq := by rw [← fe_setLits hb]; ctx_tr hc.bsq
  self := by rw [← fe_setLits hb]; ctx_tr hc.self
  bg := bgCodes_newS hc.bg hb St EH envM tblM H

set_option maxRecDepth 8000 in
theorem foldCodes_newS {mode : ConLeche.CheckMode} {C : Ctx} (hc : FoldCodes mode C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (St : EStore) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : FoldCodes mode (ctxNewS C St fe EH envM tblM H) where
  dc := by rw [← fe_setLits hb]; ctx_tr hc.dc
  lc := by ctx_tr hc.lc
  step := by ctx_tr hc.step
  fold := by ctx_tr hc.fold
  kd := by ctx_tr hc.kd
  kt := by ctx_tr hc.kt
  ko := by ctx_tr hc.ko
  ka := by ctx_tr hc.ka
  ic := ⟨by ctx_tr hc.ic.ki, kiCodes_newS hc.ic.kc hb St EH envM tblM H⟩
  kq := by ctx_tr hc.kq
  qc := by rw [← fe_setLits hb]; ctx_tr hc.qc
  dec := by ctx_tr hc.dec
  dk := ⟨by rw [← fe_setLits hb]; ctx_tr hc.dk.dmm, by ctx_tr hc.dk.fdmm, dgCodes_newS hc.dk.dg hb St EH envM tblM H⟩
  rp := by rw [← fe_setLits hb]; ctx_tr hc.rp

theorem foldCodes_new {mode : ConLeche.CheckMode} {C : Ctx} (hc : FoldCodes mode C) {fe : IFEnv}
    (hb : fe.base.lits = C.fe.base.lits) (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64))
    (H : List (BitVec 64)) : FoldCodes mode (ctxNewT C fe EH envM tblM H) := foldCodes_newS hc hb C.St EH envM tblM H

theorem recCV_new {C : Ctx} {q : Nat} {cv : IConstantVal} (h : RecCV C q cv) {fe : IFEnv} {EH : List (BitVec 64)}
    {envM tblM : Std.HashMap NIdx (BitVec 64)} {H : List (BitVec 64)} (hp : C.H <+: H) :
    RecCV (ctxNewT C fe EH envM tblM H) q cv := by
  obtain ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩ := h
  exact ⟨ol, ks, get_prefix hn hp, get_prefix hl hp, get_prefix ht hp, blkAt_mono hb hp, hlen, hkl, hks, htyD⟩

theorem recOK_new {C : Ctx} {o : Nat} {d : IDeclaration} (h : RecOK C o d) {fe : IFEnv} {EH : List (BitVec 64)}
    {envM tblM : Std.HashMap NIdx (BitVec 64)} {H : List (BitVec 64)} (hp : C.H <+: H) :
    RecOK (ctxNewT C fe EH envM tblM H) o d := by
  cases d with
  | defnDecl cv v hint =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨get_prefix h1 hp, recCV_new h2 hp, get_prefix h3 hp, get_prefix h4 hp, h5, h6⟩
  | thmDecl cv v =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨get_prefix h1 hp, recCV_new h2 hp, get_prefix h3 hp⟩
  | opaqueDecl cv v =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨get_prefix h1 hp, recCV_new h2 hp, get_prefix h3 hp⟩
  | axiomDecl cv =>
    obtain ⟨h1, h2, w, h3⟩ := h
    exact ⟨get_prefix h1 hp, recCV_new h2 hp, w, get_prefix h3 hp⟩
  | indDecl b n =>
    obtain ⟨h1, hi, ob, h2, h3, h4, h5⟩ := h
    exact ⟨get_prefix h1 hp, by ctx_tr hi, ob, get_prefix h2 hp, get_prefix h3 hp, Ind.indBlk_mono h4 hp, h5⟩
  | quotDecl k cv =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨get_prefix h1 hp, recCV_new h2 hp, get_prefix h3 hp⟩

section
variable {σ : Type}

theorem fo_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ foLocals → (ctxEnv C ++ foParams.zip vals).get x = none :=
  Knot.params_none C foLocals foParams vals (by decide) (by decide)

/-- The fold's answer: some context relates the end state. -/
def PostFold (_ : IFEnv) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop := ∃ C', SR C' s' st

/-- A record's kind tag (`RecOK`'s first word). -/
def tagOf : IDeclaration → Nat
  | .defnDecl .. => 1
  | .thmDecl .. => 2
  | .opaqueDecl .. => 3
  | .indDecl .. => 4
  | .axiomDecl .. => 5
  | .quotDecl .. => 6

theorem recOK_tag {C : Ctx} {o : Nat} {d : IDeclaration} (h : RecOK C o d) :
    C.H[o]? = some (BitVec.ofNat 64 (tagOf d)) := by
  cases d <;> exact h.1

theorem specR_valE {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (d : IDeclaration)
    (hT : Γ.get foT = some (BitVec.ofNat 64 (tagOf d)))
    (h1 : ConPanqueque.Bridge.isValueB d = true → SpecR (Inv C s Γ M D) c1 s m R)
    (h2 : ConPanqueque.Bridge.isValueB d = false → SpecR (Inv C s Γ M D) c2 s m R) :
    SpecR (Inv C s Γ M D) (.ite valE c1 c2) s m R := by
  have hw : sev Γ valE =
      some (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 (tagOf d) - 1) 2 then 1 else 0) := by
    show (do let x ← (do let x ← Γ.get foT; let y ← some 1; pure (x - y)); let y ← some 2; pure _) = _
    rw [hT]; rfl
  refine specR_ifI valE _ hw (fun h0 => h1 ?_) (fun h0 => h2 ?_) <;> revert h0 <;>
    cases d <;> simp +decide [tagOf, ConPanqueque.Bridge.isValueB, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]

theorem get_kill1 (Γ : Env) (y : MlS) (hy : y ≠ lJ0) : (Γ.kill [lJ0]).get y = Γ.get y :=
  ConPanqueque.T.ExP.Env.get_kill_of_not_mem Γ [lJ0] y (by simp [hy])

theorem get_kk (Γ : Env) (w : BitVec 64) (y : MlS) (h1 : y ≠ lJ0) (h2 : y ≠ foR) :
    Env.get (Env.kill (Env.kill ((foR, w) :: Env.kill Γ [lJ0]) [lJ0]) [lJ0]) y = Γ.get y := by
  rw [get_kill1 _ _ h1, get_kill1 _ _ h1]
  simp only [Env.get, h2, ↓reduceIte]
  exact get_kill1 _ _ h1

theorem sev_vv (Γ : Env) (x : MlS) : sev Γ (vv x) = Γ.get x := rfl

theorem scrLay_new {C : Ctx} (h : ScrLay C) (fe : IFEnv) (EH : List (BitVec 64))
    (envM tblM : Std.HashMap NIdx (BitVec 64)) (H : List (BitVec 64)) : ScrLay (ctxNewT C fe EH envM tblM H) :=
  ⟨h.sep, h.fld, h.flm⟩

/-- **The fold** over records `i …`: the bracketed twin `checkDeclsBGo`. -/
theorem fold_spec (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (ra : ConPanqueque.Hash.RuntimeAssumptions)
    (rs : List (Nat × IDeclaration)) (ob : Nat) (hlenR : rs.length < 2 ^ 62) (hmode : mode = .verified)
    (wS : BitVec 64) :
    ∀ k i (C : Ctx) (s : AState), CtxOK C → FoldCodes mode C → ConPanqueque.Front.FrontOK C → ScrLay C →
      ((StoreWF C.St ∧ C.St.scratchOn = false) ∨ C.St = s.store) →
      (wS = 0 ∨ SetsRep C.HB C.H wS pins) →
      denoteN C.St.ns default = some .anonymous → C.side = false → C.saved = none →
      TblGate C.fe → FlagsOK C.fe → LitsPinned C.fe C.pins → BlkAt C.H ob (rs.map (fun r => cellA C r.1)) →
      (∀ j (hj : j < rs.length), i ≤ j → RecOK C rs[j].1 rs[j].2) → rs.length - i = k → i ≤ rs.length →
      (∃ (env : ConLeche.Env) (pinsP : List ConLeche.NatOpPinSet), ConPanqueque.Bridge.SeqOK env C.fe s ∧
        PinsDenote s.store pins pinsP ∧ ∀ j (hj : j < rs.length), i ≤ j →
          (∃ d, Frontend.denoteDecl s.store rs[j].2 = some d) ∧ ConPanqueque.Bridge.IsChecked s.store.ns rs[j].2) →
      SpecR (σ := σ) (Pre C s (foParams.zip [cellA C ob, BitVec.ofNat 64 i, BitVec.ofNat 64 rs.length, wS]))
        (foldBody C) s (ConPanqueque.Bridge.checkDeclsBGo mode pins C.fe ((rs.drop i).map Prod.snd)) PostFold := by
  intro k
  induction k with
  | zero =>
    intro i C s hok hc hfr hsl hSt hS hA hs hpl hg hF hL hb hrec hk hi _
    have hil : i = rs.length := by omega
    subst hil
    refine specR_prologue (fun _ _ _ _ _ ⟨C', h⟩ => ⟨C', sr_of_eq h rfl rfl rfl rfl⟩) (fo_none C _) ?_
    have hlw := nd_lt_iff rs.length rs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, foParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [List.drop_length, List.map_nil, ConPanqueque.Bridge.checkDeclsBGo]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ k ih =>
    intro i C s hok hc hfr hsl hSt hS hA hs hpl hg hF hL hb hrec hk hi hinv
    obtain ⟨env, pinsP, hseq, hpins, hdj⟩ := hinv
    have hil : i < rs.length := by omega
    obtain ⟨⟨di, hdi⟩, hvi⟩ := hdj i hil (le_refl _)
    refine specR_prologue (fun _ _ _ _ _ ⟨C', h⟩ => ⟨C', sr_of_eq h rfl rfl rfl rfl⟩) (fo_none C _) ?_
    have hlw := nd_lt_iff i rs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, foParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hw : C.H[ob + 1 + i]? = some (cellA C rs[i].1) := by
      have := hb.2 i (by simp; omega); simpa using this
    refine UD.specR_heapLoadI' (C := C) foQ _ (ob + 1 + i) _ hw (by decide)
      (by simp +decide [sev, Env.get, foParams, ctxEnv]; exact cellA_idx C ob i) ?_
    rw [List.drop_eq_getElem_cons hil, List.map_cons]
    -- the heap mark: the step runs in the context whose image is the whole current heap `H0`
    refine specR_markI foM (by decide) (fun H0 hp0 => ?_)
    let C0 := ctxNewT C C.fe C.EH C.envM C.tblM H0
    have hok0 : CtxOK C0 := ctxOK_H hok H0
    have hc0 : FoldCodes mode C0 := foldCodes_new hc (fe := C.fe) rfl C.EH C.envM C.tblM H0
    have hfr0 : ConPanqueque.Front.FrontOK C0 := by ctx_tr hfr
    have hsl0 : ScrLay C0 := scrLay_new hsl C.fe C.EH C.envM C.tblM H0
    have hS0 : wS = 0 ∨ SetsRep C0.HB C0.H wS pins := hS.imp id (setsRep_mono hp0 pins wS)
    have hrec0 : ∀ j (hj : j < rs.length), i ≤ j → RecOK C0 rs[j].1 rs[j].2 :=
      fun j hj hij => recOK_new (hrec j hj hij) hp0
    -- the record's kind tag
    refine UD.specR_heapLoadI' (C := C0) foT (vv foQ) rs[i].1 _ (recOK_tag (hrec0 i hil (le_refl _))) (by decide)
      (by simp +decide [sev, Env.get]; rfl) ?_
    -- after the record: the reset, the release, the next records
    have common : ∀ (Γ' : Env) (a : IFEnv) (s2 : AState) (EH : List (BitVec 64))
        (envM tblM : Std.HashMap NIdx (BitVec 64)) (H1 : List (BitVec 64)),
        Γ'.get foM = some (cellA C H0.length) →
        EvAll (fun e v => sev Γ' e = some v) [vv foP, .op .add [vv foI, .const 1], vv foN, vv foS]
          [cellA C ob, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rs.length, wS] →
        H0 <+: H1 → CtxOK (ctxNewT C0 a EH envM tblM H1) → TblGate a → FlagsOK a → LitsPinned a C.pins →
        ConPanqueque.Bridge.checkDeclStepB mode pins C.fe rs[i].2 s = .ok (a, s2) →
        SpecR (σ := σ) (Inv (ctxNewT C0 a EH envM tblM H1) s2 Γ' [] (ctxLocals ++ foLocals)) foldTail s2
          (ConPanqueque.Bridge.checkDeclsBGo mode pins a (List.map Prod.snd (List.drop (i + 1) rs))) PostFold := by
      intro Γ' a s2 EH envM tblM H1 hM hev hpH hokN hgt hfl hlp hrunB
      -- the heap reset: back to the mark, the step's allocations freed
      refine specR_resetI foM H0 hpH hM ?_
      -- the page release: memory as it was
      refine specR_ffiNopI fRel ?_
      have hokN0 : CtxOK (ctxNewT C0 a EH envM tblM H0) := ctxOK_H hokN H0
      have hinv1 : ∃ (env : ConLeche.Env) (pinsP : List ConLeche.NatOpPinSet),
          ConPanqueque.Bridge.SeqOK env (ctxNewT C0 a EH envM tblM H0).fe s2 ∧ PinsDenote s2.store pins pinsP ∧
          ∀ j (hj : j < rs.length), i + 1 ≤ j →
            (∃ d, Frontend.denoteDecl s2.store rs[j].2 = some d) ∧ ConPanqueque.Bridge.IsChecked s2.store.ns rs[j].2 := by
        subst hmode
        obtain ⟨hout, hseq1⟩ := ConPanqueque.Bridge.step_valueB ConRon.Bridge.CoreSpec.of_core
          ConRon.Bridge.Inductives.indSpec_of_bridge hseq hpins hdi hvi hrunB
        refine ⟨_, pinsP, hseq1, PinsDenote.mono hout.ext _ _ hpins, fun j hj hij => ?_⟩
        obtain ⟨⟨dj, hdj'⟩, hvj⟩ := hdj j hj (by omega)
        exact ⟨⟨dj, Frontend.denoteDecl_ext hout.ext hdj'⟩, ConPanqueque.Bridge.isChecked_ext hout.ext hvj⟩
      have hSt1 : StoreWF C.St ∧ C.St.scratchOn = false := by
        rcases hSt with h | e
        · exact h
        · have h0 := hrunB
          obtain ⟨u0, s0', h00, -⟩ := AM.bind_ok h0
          obtain ⟨hoff, -⟩ := ConPanqueque.Bridge.requireOff_ok h00
          rw [e]; exact ⟨hseq.state.wf, hoff⟩
      refine specR_bindPure ?_
      refine specR_callNC (C := ctxNewT C0 a EH envM tblM H0) (D := ctxLocals ++ foLocals) foR fFold foParams
        [vv foP, .op .add [vv foI, .const 1], vv foN, vv foS] (foldBody (ctxNewT C0 a EH envM tblM H0))
        [cellA C ob, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rs.length, wS] (by decide) rfl (by decide)
        (foldCodes_new hc0 (fe := a) (hlp.trans hL.symm) EH envM tblM H0).fold hev PostFold
        (fun _ _ _ _ => True) (fun a w s' st ⟨C', h⟩ => ⟨C', trivial, h⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu foParams _ rfl hlk)
          (ih (i + 1) (ctxNewT C0 a EH envM tblM H0) s2 hokN0 (foldCodes_new hc0 (fe := a) (hlp.trans hL.symm) EH envM tblM H0) (by ctx_tr hfr)
            (scrLay_new hsl0 a EH envM tblM H0) (Or.inl hSt1) hS0 hA hs hpl
            hgt hfl hlp
            (blkAt_mono hb hp0) (fun j hj hij => recOK_new (hrec0 j hj (by omega)) (List.prefix_refl _)) (by omega)
            (by omega) hinv1))
        (fun _ w s2' C2 _ => ?_)
      exact specR_returnI _ w (by simp +decide [Env.get]) (fun t ht => ⟨C2, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    -- the step's call, at the twin state `s'` the boundary leaves
    have stepAt : ∀ (s' : AState) (Γ : Env) (rest : ProgHOL 64) {β : Type} (kk : IFEnv → AM β)
        (R : β → BitVec 64 → AState → PState σ → Prop),
        sev Γ (vv foQ) = some (cellA C rs[i].1) → sev Γ (vv foS) = some wS → foR ∈ ctxLocals ++ foLocals →
        ConPanqueque.Bridge.SeqOK env C.fe s' → (∃ d, Frontend.denoteDecl s'.store rs[i].2 = some d) → PinsDenote s'.store pins pinsP →
        (∀ a w s1 EH envM tblM H1, checkDeclStep mode pins C.fe rs[i].2 s' = .ok (a, s1) → H0 <+: H1 →
          CtxOK (ctxNewT C0 a EH envM tblM H1) → TblGate a → FlagsOK a → LitsPinned a C.pins →
          SpecR (σ := σ) (Inv (ctxNewT C0 a EH envM tblM H1) s1 ((foR, w) :: Γ) [] (ctxLocals ++ foLocals)) rest s1
            (kk a) R) →
        SpecR (σ := σ) (Inv C0 s' Γ [] (ctxLocals ++ foLocals)) (stepCallP rest) s' (checkDeclStep mode pins C.fe rs[i].2 >>= kk) R := by
      intro s' Γ rest β kk R hq hs' hR hseq' hden' hpins' hk'
      refine specR_callNC (C := C0) (D := ctxLocals ++ foLocals) foR fStep [stQ, stS] [vv foQ, vv foS] (stepBody C0)
        [cellA C rs[i].1, wS]
        (by decide) rfl hR hc0.step ⟨hq, hs', trivial⟩
        (fun a w s1 st => checkDeclStep mode pins C.fe rs[i].2 s' = .ok (a, s1) ∧ PostStep C0 a w s1 st)
        (fun a w s1 C' => checkDeclStep mode pins C.fe rs[i].2 s' = .ok (a, s1) ∧
          ∃ EH envM tblM H, C' = ctxNewT C0 a EH envM tblM H ∧ H0 <+: H ∧ CtxOK C' ∧ TblGate a ∧
          FlagsOK a ∧ LitsPinned a C.pins)
        (fun a w s1 st ⟨hstr, EH, envM, tblM, H, hpE, hpH, hokN, hsr, hgt, hfl, hlp⟩ =>
          ⟨ctxNewT C0 a EH envM tblM H, ⟨hstr, EH, envM, tblM, H, rfl, hpH, hokN, hgt, hfl, hlp⟩, hsr⟩)
        (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu [stQ, stS] _ rfl hlk)
          (step_spec mode pins C0 hok0 hc0.dc hc0.dk ra hs hpl hg hF hL hc0.kd hc0.kt hc0.ko hc0.ka (eqvS_of hok0 hc0.lc)
            hc0.ic hc0.kq hc0.qc hfr0 hc0.rp hA (eqvA_of hc0.lc)
            (hLE_of hok0 hc0.lc) rs[i].1 rs[i].2
            (hrec0 i hil (le_refl _)) s' hmode env hseq' hden' wS hS0 pinsP hpins')))
        (fun a w s1 C1 ⟨hstr, EH, envM, tblM, H1, eC, hpH, hokN, hgt, hfl, hlp⟩ => ?_)
      subst eC
      exact hk' a w s1 EH envM tblM H1 hstr hpH hokN hgt hfl hlp
    cases hv : ConPanqueque.Bridge.isValueB rs[i].2 with
    | true =>
      rw [ConPanqueque.Bridge.checkDeclsBGo_cons_value _ _ _ _ _ hv]
      refine specR_requireOffI (fun hoff => ?_)
      have hSt' : StoreWF C.St ∧ C.St.scratchOn = false := by
        rcases hSt with h | e
        · exact h
        · rw [e]; exact ⟨hseq.state.wf, hoff⟩
      refine specR_valE rs[i].2 (by simp [Env.get]) (fun _ => ?_) (fun h0 => absurd hv (by simp [h0]))
      refine specR_openI hok0 hsl0 (by decide) hoff ?_
      have hxo := ConPanqueque.Bridge.ext_open hseq.state hoff
      refine stepAt _ _ _ _ _ (by rw [sev_vv, get_kill1 _ foQ (by decide)]; simp +decide [Env.get])
        (by rw [sev_vv, get_kill1 _ foS (by decide)]; simp +decide [Env.get, foParams, ctxEnv])
        (by decide) (ConPanqueque.Bridge.seqOK_open hseq hoff) ⟨di, Frontend.denoteDecl_ext hxo hdi⟩
        (PinsDenote.mono hxo _ _ hpins) ?_
      intro a w1 s1 EH envM tblM H1 hstr hpH hokN hgt hfl hlp
      have hout1 := (ConPanqueque.Bridge.step_value (pinsP := pinsP) (by subst hmode; exact ConRon.Bridge.CoreSpec.of_core)
        ConRon.Bridge.Inductives.indSpec_of_bridge (ConPanqueque.Bridge.seqOK_open hseq hoff)
        (PinsDenote.mono hxo _ _ hpins) (Frontend.denoteDecl_ext hxo hdi)
        (ConPanqueque.Bridge.isChecked_ext hxo hvi) (by subst hmode; exact hstr)).1
      refine specR_closeI hokN (scrLay_new hsl0 a EH envM tblM H1) hpl (by decide)
        (ConPanqueque.Bridge.persFE_after hseq hoff hdi hv hstr) (hseq.persPins.mono hout1.pins) hSt'.1 hSt'.2 ?_
      refine common _ a _ EH envM tblM H1 ?_ ?_ hpH hokN hgt hfl hlp
        (ConPanqueque.Bridge.stepB_value hv hoff hstr)
      · rw [get_kk _ _ foM (by decide) (by decide)]
        simp +decide [Env.get]
      · refine ⟨?_, ?_, ?_, ?_, trivial⟩
        · dsimp only; rw [sev_vv, get_kk _ _ foP (by decide) (by decide)]; simp +decide [Env.get, foParams, ctxEnv]
        · dsimp only; simp only [sev, sev_vv]; rw [get_kk _ _ foI (by decide) (by decide)]
          simp +decide [Env.get, foParams, ctxEnv]; exact word_add1_eq i
        · dsimp only; rw [sev_vv, get_kk _ _ foN (by decide) (by decide)]; simp +decide [Env.get, foParams, ctxEnv]
        · dsimp only; rw [sev_vv, get_kk _ _ foS (by decide) (by decide)]; simp +decide [Env.get, foParams, ctxEnv]
    | false =>
      rw [ConPanqueque.Bridge.checkDeclsBGo_cons_other _ _ _ _ _ hv]
      refine specR_requireOffI (fun hoff => ?_)
      refine specR_valE rs[i].2 (by simp [Env.get]) (fun h0 => absurd hv (by simp [h0])) (fun _ => ?_)
      refine stepAt _ _ _ _ _ (by simp +decide [sev, Env.get]) (by simp +decide [sev, Env.get, foParams, ctxEnv])
        (by decide) hseq ⟨di, hdi⟩ hpins ?_
      intro a w1 s1 EH envM tblM H1 hstr hpH hokN hgt hfl hlp
      refine common _ a _ EH envM tblM H1 (by simp +decide [Env.get]) ?_ hpH hokN hgt hfl hlp
        (ConPanqueque.Bridge.stepB_other hv hoff hstr)
      exact ⟨by simp +decide [sev, Env.get, foParams, ctxEnv],
        by simp +decide [sev, Env.get, foParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get, foParams, ctxEnv], by simp +decide [sev, Env.get, foParams, ctxEnv], trivial⟩

end

end ConPanqueque.T.Decl
