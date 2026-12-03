import ConPanqueque.T.Decl.Step
import ConPanqueque.T.Decl.PinDec3
import ConPanqueque.T.HeapMark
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
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- The level comparison's code. -/
structure LvlCodes (C : Ctx) : Prop where
  sub : C.code.lookup LSub.fSubst = some (LSub.substParams.map (fun p => (p, ShapeHOL.one)), LSub.substBody C, .one)
  neq : C.code.lookup NEq.fNeq = some ([(NEq.pNa, .one), (NEq.pNb, .one)], NEq.neqBody, .one)
  simp : C.code.lookup LSimp.fSimp = some ([(LEq.pLa, .one)], LSimp.simpBody C, .one)
  comb : C.code.lookup LComb.fComb = some ([(LEq.pLa, .one), (LEq.pLb, .one)], LComb.combBody C, .one)
  byc : C.code.lookup LLeq.fByC = some (LLeq.bcParams.map (fun p => (p, ShapeHOL.one)), LLeq.bcBody C, .one)
  itag : C.code.lookup LLeq.fITag = some ([(LEq.pLa, .one)], LLeq.itagBody, .one)
  imax : C.code.lookup LLeq.fImax = some (LLeq.leqParams.map (fun p => (p, ShapeHOL.one)), LLeq.imBody C, .one)
  eq : C.code.lookup LEq.fLvlEq = some ([(LEq.pLa, .one), (LEq.pLb, .one)], LEq.lvlEqBody, .one)
  rest : C.code.lookup LLeq.fRest = some (LLeq.leqParams.map (fun p => (p, ShapeHOL.one)), LLeq.restBody, .one)
  leq : C.code.lookup LLeq.fLeq = some (LLeq.leqParams.map (fun p => (p, ShapeHOL.one)), LLeq.leqBody, .one)

section
variable {σ : Type}

/-- The level comparison's spec, as `thm_spec` takes it. -/
theorem eqvS_of {C : Ctx} (hok : CtxOK C) (hl : LvlCodes C) :
    ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostOB (ctxH C H) o w s' st) := fun H u v s lu lv hu hv hco =>
  specR_mono (LLeq.lvlEqQ_spec C hok hl.sub hl.neq hl.simp hl.comb hl.byc hl.itag hl.imax hl.eq hl.rest hl.leq H u v s
    lu lv hu hv hco.rl hco.le) (fun _ h => h) (fun _ _ _ _ h => h.2.2)

/-- The level comparison's spec at every context laid out as `C`, as the inductive step takes it. -/
theorem eqvA_of {C : Ctx} (hl : LvlCodes C) :
    ∀ (C' : Ctx), SameLay C C' → CtxOK C' → ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState)
      (lu lv : ConLeche.Level), denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C' H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostOB (ctxH C' H) o w s' st) := by
  intro C' hsl hok'
  have hl' : LvlCodes C' := by rw [hsl]; ctx_tr hl
  exact eqvS_of hok' hl'

/-- The level comparison's spec at a denoting pair, the caches read off the entry state. -/
theorem hLE_of {C : Ctx} (hok : CtxOK C) (hl : LvlCodes C) :
    ∀ (H : List (BitVec 64)) s1 (u v : LIdx), C.H <+: H → (denoteL s1.store.ls u).isSome = true →
      (denoteL s1.store.ls v).isSome = true →
      SpecR (σ := σ) (Pre (ctxH C H) s1 [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s1 (lvlEq? u v)
        (LLeq.PostOB (ctxH C H)) := by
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
def foParams : List MlS := [foP, foI, foN, foS]
def foLocals : List MlS := [foQ, foR, foM]
/-- The page-release call (`pancake/ffi_checker.c`'s `ffirelease`): after the heap reset, the emptied memo
and cache tables' all-zero pages go back to the kernel. -/
def fRel := ofString "release"

/-- Check records `i …` of the pointer block at `foP`; the value heap is reset after each record. -/
def foldBody : ProgHOL 64 := prologue foLocals
  (.ite (.cmp .lower (vv foI) (vv foN))
    (.seq (.assign .local foQ (.load .one (.op .add [vv foP, .op .add [.panop .mul [vv foI, .const 8], .const 8]])))
    (.seq (.assign .local foM (.var .global gHt))
    (.seq (.call (some (some (.local, foR), none)) fStep [vv foQ, vv foS])
    (.seq (.assign .global gHt (vv foM))
    (.seq (.extCall fRel (.const 0) (.const 0) (.const 0) (.const 0))
    (.seq (.call (some (some (.local, foR), none)) fFold [vv foP, .op .add [vv foI, .const 1], vv foN, vv foS])
      (.return (vv foR))))))))
    (.return (.const 0)))

/-- Every function the fold calls. -/
structure FoldCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  dc : DeclCodes mode C
  lc : LvlCodes C
  step : C.code.lookup fStep = some ([stQ, stS].map (fun p => (p, ShapeHOL.one)), stepBody C, .one)
  fold : C.code.lookup fFold = some (foParams.map (fun p => (p, ShapeHOL.one)), foldBody, .one)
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
theorem foldCodes_new {mode : ConLeche.CheckMode} {C : Ctx} (hc : FoldCodes mode C) (fe : IFEnv)
    (EH : List (BitVec 64)) (envM tblM : Std.HashMap NIdx (BitVec 64)) (H : List (BitVec 64)) :
    FoldCodes mode (ctxNewT C fe EH envM tblM H) := by ctx_tr hc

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

/-- **The fold** over records `i …`. -/
theorem fold_spec (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (ra : ConPanqueque.Hash.RuntimeAssumptions)
    (rs : List (Nat × IDeclaration)) (ob : Nat) (hlenR : rs.length < 2 ^ 62) (hmode : mode = .verified)
    (wS : BitVec 64) :
    ∀ k i (C : Ctx) (s : AState), CtxOK C → FoldCodes mode C → ConPanqueque.Front.FrontOK C →
      (wS = 0 ∨ SetsRep C.HB C.H wS pins) →
      denoteN C.St.ns default = some .anonymous → C.side = false → C.saved = none →
      TblGate C.fe → FlagsOK C.fe → LitsPinned C.fe C.pins → BlkAt C.H ob (rs.map (fun r => cellA C r.1)) →
      (∀ j (hj : j < rs.length), i ≤ j → RecOK C rs[j].1 rs[j].2) → rs.length - i = k → i ≤ rs.length →
      (∃ (env : ConLeche.Env) (pinsP : List ConLeche.NatOpPinSet), ConPanqueque.Bridge.SeqOK env C.fe s ∧
        PinsDenote s.store pins pinsP ∧ ∀ j (hj : j < rs.length), i ≤ j →
          (∃ d, Frontend.denoteDecl s.store rs[j].2 = some d) ∧ ConPanqueque.Bridge.IsChecked s.store.ns rs[j].2) →
      SpecR (σ := σ) (Pre C s (foParams.zip [cellA C ob, BitVec.ofNat 64 i, BitVec.ofNat 64 rs.length, wS])) foldBody s
        (checkDeclsPureGo mode pins C.fe ((rs.drop i).map Prod.snd)) PostFold := by
  intro k
  induction k with
  | zero =>
    intro i C s hok hc hfr hS hA hs hpl hg hF hL hb hrec hk hi _
    have hil : i = rs.length := by omega
    subst hil
    refine specR_prologue (fun _ _ _ _ _ ⟨C', h⟩ => ⟨C', sr_of_eq h rfl rfl rfl rfl⟩) (fo_none C _) ?_
    have hlw := nd_lt_iff rs.length rs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, foParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [List.drop_length, List.map_nil, checkDeclsPureGo]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ k ih =>
    intro i C s hok hc hfr hS hA hs hpl hg hF hL hb hrec hk hi hinv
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
    rw [List.drop_eq_getElem_cons hil, List.map_cons, checkDeclsPureGo]
    -- the heap mark: the step runs in the context whose image is the whole current heap `H0`
    refine specR_markI foM (by decide) (fun H0 hp0 => ?_)
    let C0 := ctxNewT C C.fe C.EH C.envM C.tblM H0
    have hok0 : CtxOK C0 := ctxOK_H hok H0
    have hc0 : FoldCodes mode C0 := foldCodes_new hc C.fe C.EH C.envM C.tblM H0
    have hfr0 : ConPanqueque.Front.FrontOK C0 := by ctx_tr hfr
    have hS0 : wS = 0 ∨ SetsRep C0.HB C0.H wS pins := hS.imp id (setsRep_mono hp0 pins wS)
    have hrec0 : ∀ j (hj : j < rs.length), i ≤ j → RecOK C0 rs[j].1 rs[j].2 :=
      fun j hj hij => recOK_new (hrec j hj hij) hp0
    refine specR_callNC (C := C0) (D := ctxLocals ++ foLocals) foR fStep [stQ, stS] [vv foQ, vv foS] (stepBody C0)
      [cellA C rs[i].1, wS]
      (by decide) rfl (by decide) hc0.step ?_
      (fun a w s' st => checkDeclStep mode pins C.fe rs[i].2 s = .ok (a, s') ∧ PostStep C0 a w s' st)
      (fun a w s' C' => checkDeclStep mode pins C.fe rs[i].2 s = .ok (a, s') ∧
        ∃ EH envM tblM H, C' = ctxNewT C0 a EH envM tblM H ∧ H0 <+: H ∧ CtxOK C' ∧ TblGate a ∧
        FlagsOK a ∧ LitsPinned a C.pins)
      (fun a w s' st ⟨hstr, EH, envM, tblM, H, hpE, hpH, hokN, hsr, hgt, hfl, hlp⟩ =>
        ⟨ctxNewT C0 a EH envM tblM H, ⟨hstr, EH, envM, tblM, H, rfl, hpH, hokN, hgt, hfl, hlp⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu [stQ, stS] _ rfl hlk)
        (step_spec mode pins C0 hok0 hc0.dc hc0.dk ra hs hpl hg hF hL hc0.kd hc0.kt hc0.ko hc0.ka (eqvS_of hok0 hc0.lc)
          hc0.ic hc0.kq hc0.qc hfr0 hc0.rp hA (eqvA_of hc0.lc)
          (hLE_of hok0 hc0.lc) rs[i].1 rs[i].2
          (hrec0 i hil (le_refl _)) s hmode env hseq ⟨di, hdi⟩ wS hS0)))
      (fun a w s1 C1 ⟨hstr, EH, envM, tblM, H1, eC, hpH, hokN, hgt, hfl, hlp⟩ => ?_)
    · exact ⟨by simp +decide [Env.get], by simp +decide [Env.get, foParams, ctxEnv], trivial⟩
    subst eC
    -- the heap reset: back to the mark, the step's allocations freed
    refine specR_resetI foM H0 hpH (by simp +decide [Env.get]; rfl) ?_
    -- the page release: memory as it was
    refine specR_ffiNopI fRel ?_
    have hokN0 : CtxOK (ctxNewT C0 a EH envM tblM H0) := ctxOK_H hokN H0
    have hinv1 : ∃ (env : ConLeche.Env) (pinsP : List ConLeche.NatOpPinSet),
        ConPanqueque.Bridge.SeqOK env (ctxNewT C0 a EH envM tblM H0).fe s1 ∧ PinsDenote s1.store pins pinsP ∧
        ∀ j (hj : j < rs.length), i + 1 ≤ j →
          (∃ d, Frontend.denoteDecl s1.store rs[j].2 = some d) ∧ ConPanqueque.Bridge.IsChecked s1.store.ns rs[j].2 := by
      subst hmode
      obtain ⟨hout, hseq1⟩ := ConPanqueque.Bridge.step_value ConRon.Bridge.CoreSpec.of_core
        ConRon.Bridge.Inductives.indSpec_of_bridge hseq hpins hdi hvi hstr
      refine ⟨_, pinsP, hseq1, PinsDenote.mono hout.ext _ _ hpins, fun j hj hij => ?_⟩
      obtain ⟨⟨dj, hdj'⟩, hvj⟩ := hdj j hj (by omega)
      exact ⟨⟨dj, Frontend.denoteDecl_ext hout.ext hdj'⟩, ConPanqueque.Bridge.isChecked_ext hout.ext hvj⟩
    refine specR_bindPure ?_
    refine specR_callNC (C := ctxNewT C0 a EH envM tblM H0) (D := ctxLocals ++ foLocals) foR fFold foParams
      [vv foP, .op .add [vv foI, .const 1], vv foN, vv foS] foldBody
      [cellA C ob, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 rs.length, wS] (by decide) rfl (by decide) hc.fold ?_ PostFold
      (fun _ _ _ _ => True) (fun a w s' st ⟨C', h⟩ => ⟨C', trivial, h⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu foParams _ rfl hlk)
        (ih (i + 1) (ctxNewT C0 a EH envM tblM H0) s1 hokN0 (foldCodes_new hc0 a EH envM tblM H0) (by ctx_tr hfr)
          hS0 hA hs hpl
          hgt hfl hlp
          (blkAt_mono hb hp0) (fun j hj hij => recOK_new (hrec0 j hj (by omega)) (List.prefix_refl _)) (by omega) (by omega)
          hinv1))
      (fun _ w s2 C2 _ => ?_)
    · exact ⟨by simp +decide [Env.get, foParams, ctxEnv], by simp +decide [sev, Env.get, foParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [Env.get, foParams, ctxEnv], by simp +decide [Env.get, foParams, ctxEnv], trivial⟩
    exact specR_returnI _ w (by simp +decide [Env.get]) (fun t ht => ⟨C2, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
