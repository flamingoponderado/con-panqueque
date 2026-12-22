import ConPanqueque.T.Floor
import ConPanqueque.Front.IndGNest

/-! # The inductive line, general

`indLinePG C` refines the twin's `processLineCoreD st (.ind tys cts rcs)` on unnested blocks of any number
of types and recursors (else it hangs): the type records safe and unnested at one parameter count, the
constructor records in block order (type `i`'s at the running offset `tyOff tys i`) with distinct names,
every recursor at the block's counts with its index count against every type its name prefixes; every count,
level-parameter list and telescope below `2⁵⁵`.  It writes the pointer block (`types ++ ctors ++ recs`), the
stored constants (`indTypeLoop`, `indCtorLoopG`, `indRecLoop`) and the record `[4, nP, block]`, appended to
the registry (`indLineG_spec`). -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan
open ConLeche.Frontend (IdTable CVRec DeclRec IndTypeRec IndCtorRec IndRecRec RuleRec scanRules scanIndDecl
  scanIndTypes scanIndCtors scanIndRecs)

set_option autoImplicit false

variable {σ : Type}

/-! ## Offsets -/

theorem tyOff_cover : ∀ (tys : List IndTypeRec) (g : Nat), g < tyOff tys tys.length →
    ∃ i, ∃ hi : i < tys.length, ∃ j, j < tys[i].ctors.length ∧ g = tyOff tys i + j
  | [], g, h => by simp [tyOff] at h
  | t :: ts, g, h => by
    simp only [List.length_cons, tyOff_cons_succ] at h
    by_cases hg : g < t.ctors.length
    · exact ⟨0, by simp, g, by simpa using hg, by simp [tyOff_zero]⟩
    · obtain ⟨i, hi, j, hj, e⟩ := tyOff_cover ts (g - t.ctors.length) (by omega)
      refine ⟨i + 1, by simp; omega, j, by simpa using hj, ?_⟩
      rw [tyOff_cons_succ]; omega

theorem flatten_tyOff {α : Type} (f : IndTypeRec → List α) (hf : ∀ t, (f t).length = t.ctors.length) :
    ∀ (tys : List IndTypeRec) i (hi : i < tys.length) j (hj : j < tys[i].ctors.length)
      (hg : tyOff tys i + j < ((tys.map f).flatten).length),
      ((tys.map f).flatten)[tyOff tys i + j] = (f tys[i])[j]'(by rw [hf]; exact hj)
  | [], i, hi, _, _, _ => by simp at hi
  | t :: ts, i, hi, j, hj, hg => by
    rcases i with _ | i
    · simp only [tyOff_zero, Nat.zero_add, List.map_cons, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf]; simpa using hj)]
    · simp only [tyOff_cons_succ, List.map_cons, List.flatten_cons, List.getElem_cons_succ] at hg hj ⊢
      rw [List.getElem_append_right (by rw [hf]; omega)]
      have e : t.ctors.length + tyOff ts i + j - (f t).length = tyOff ts i + j := by rw [hf]; omega
      simp only [e]
      exact flatten_tyOff f hf ts i (by simpa using hi) j hj _

theorem length_flatten_tyOff {α : Type} (f : IndTypeRec → List α) (hf : ∀ t, (f t).length = t.ctors.length) :
    ∀ (tys : List IndTypeRec), ((tys.map f).flatten).length = tyOff tys tys.length
  | [] => by simp [tyOff]
  | t :: ts => by
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, tyOff_cons_succ, hf]
    rw [length_flatten_tyOff f hf ts]

theorem namesFrom_zero (st : StateD) (tys : List IndTypeRec) :
    namesFrom st tys 0 = ((tys.map fun t => t.ctors.map fun x => (st.names.get? x).getD default).flatten).map
      Enc.idxW := by
  simp [namesFrom, tWords, List.map_flatten, Function.comp_def]

/-! ## The code -/

structure ILCodesG (σ : Type) (C : Ctx) : Prop where
  il : ILCodes σ C
  cL : C.code.lookup fCtorLoopG = some (ctorPsG.map (fun p => (p, ShapeHOL.one)), prologue ctorLG (ctorCoreG C), .one)
  cT : C.code.lookup fTypeLoop = some (tyPsG.map (fun p => (p, ShapeHOL.one)), prologue tyLG (tyCoreG C), .one)
  cR : C.code.lookup fRecLoop = some (recPsG.map (fun p => (p, ShapeHOL.one)), prologue recLG (recCoreG C), .one)
  cX : C.code.lookup fRecIdx = some (rxPs.map (fun p => (p, ShapeHOL.one)), prologue rxL rxCore, .one)
  cNP : C.code.lookup T.Ind.fNmPre = some ([(T.Ex.pH, .one)], T.Ind.nmpreBody, .one)
  cat : T.Ind.CatCodes C
  cN : C.code.lookup fNestAny = some (naPs.map (fun p => (p, ShapeHOL.one)), prologue naL naCore, .one)
  cF : C.code.lookup fFlagsOf = some (ffPs.map (fun p => (p, ShapeHOL.one)), prologue ffL ffCore, .one)
  ac : AllCodes C
  cTA : C.code.lookup fTypesAll = some (taPs.map (fun p => (p, ShapeHOL.one)), prologue taL taCore, .one)

theorem ILCodesG.toH {C : Ctx} (cc : ILCodesG σ C) (H : List (BitVec 64)) : ILCodesG σ (ctxH C H) :=
  ⟨cc.il.toH H, cc.cL, cc.cT, cc.cR, cc.cX, cc.cNP, ⟨cc.cat.app, cc.cat.self, cc.cat.bc⟩, cc.cN, cc.cF,
    ⟨cc.ac.cmp, cc.ac.self⟩, cc.cTA⟩


/-- After the type loop: the names fit, are distinct; the recursors; the record and the push. -/
def indTailG0 (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local ilCB (vv ilZ))
  (.seq (.assign .local ilNL (.load .one (vv ilCB)))
  (.ite (.cmp .notEqual (vv ilNL) (vv ilNc)) hang
  (distP
  (.seq (.call (some (some (.local, ilNs), none)) fNestAny [vv kBA, vv kBN, vv ilTpz, .const 0, vv ilNt])
  (.seq (.call (some (some (.local, ilZ), none)) fRecLoop (recArgsG (.const 0)))
  (allocWr C kR [.const 4, vv ilP, vv ilOT] regPushP))))))

/-- The type records' `all` lists against the type names, then the rest. -/
def indTailG (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, ilX), none)) fTypesAll
    [vv kBA, vv kBN, vv fTN, vv fCap, vv ilTpz, .const 0, vv ilNt, vv ilOT]) (indTailG0 C)

/-- The pointer block, the empty block, the empty name block, the bases; the type loop. -/
def indAllocG (C : Ctx) : ProgHOL 64 :=
  allocP C ilOT (.shift .lsl (.op .add [vv ilX, .const 1]) (.const 3))
  (.seq (.store (vv ilOT) (vv ilX))
  (allocWr C ilEz [.const 0]
  (allocWr C ilFB [.const 0]
  (.seq (.assign .local ilA (.op .sub [vv ilNt, .const 1]))
  (.seq (.assign .local ilOB (slotE ilOT ilA 0))
  (.seq (.assign .local ilY (.op .add [vv ilNt, vv ilNc]))
  (.seq (.assign .local ilOR (slotE ilOT ilY 0))
  (.seq (.call (some (some (.local, ilZ), none)) fTypeLoop (tyArgsG (.const 0) (vv ilFB)))
  (indTailG C)))))))))

/-- The inductive line's procedure (its fields read from the payload position `kPos`). -/
def indLinePG (C : Ctx) : ProgHOL 64 :=
  .seq (callTo ilTpz (fIdF 2) [vv kBA, vv kBN, vv kPos])
  (.seq (callTo ilCp (fIdF 0) [vv kBA, vv kBN, vv kPos])
  (.seq (callTo ilRpz (fIdF 1) [vv kBA, vv kBN, vv kPos])
  (.seq (callTo ilNt fIndTypesN [vv kBA, vv kBN, vv ilTpz])
  (.ite (.cmp .equal (vv ilNt) (.const 0)) hang
  (.seq (callTo ilQ fIndTypesAt [vv kBA, vv kBN, vv ilTpz, .const 0])
  (.seq (callTo ilP (fItF 8) [vv kBA, vv kBN, vv ilQ])
  (.ite (.cmp .lower (vv ilP) (.const b55W))
    (.seq (callTo ilNc fIndCtorsN [vv kBA, vv kBN, vv ilCp])
    (.seq (callTo ilNr fIndRecsN [vv kBA, vv kBN, vv ilRpz])
    (.seq (.assign .local ilX (.op .add [.op .add [vv ilNt, vv ilNc], vv ilNr]))
    (.ite (.cmp .lower (vv ilX) (.const b55W)) (indAllocG C) hang))))
    hang)))))))

def indModsG : List MlS := [ilTpz, ilCp, ilRpz, ilNt, ilQ, ilP, ilNc, ilNr, ilX, ilOT, ilEz, ilFB, ilOB, ilOR, ilZ,
  ilCB, ilNL, ilA, ilB, ilY, kR, kCnt, ilNs]

/-! ## The block -/

theorem nodup_of_mapG {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_mapG f h.2⟩

/-- A pointer block whose slots point at robust stored constants gives `IndBlk` in every image keeping the
cells at or above `F`. -/
theorem indBlk_cells {C : Ctx} {H : List (BitVec 64)} {ob X F : Nat} {blk : List IConstantInfo} (hFob : F ≤ ob)
    (hFX : F ≤ X) (h0 : H[ob]? = some (BitVec.ofNat 64 blk.length))
    (hk : ∀ k (hk : k < blk.length), ∃ o, H[ob + 1 + k]? = some (cellA C o) ∧ RCIE X C H o blk[k]) :
    ∀ H', KeepsAbove F H H' → T.Ind.IndBlk C H' ob blk := by
  intro H' hk'
  let os : List Nat := List.ofFn (fun k : Fin blk.length => Classical.choose (hk k.1 k.2))
  have hos : ∀ k (hk1 : k < blk.length) (hk2 : k < os.length), H[ob + 1 + k]? = some (cellA C os[k]) ∧
      RCIE X C H os[k] blk[k] := by
    intro k hk1 hk2
    have := Classical.choose_spec (hk k hk1)
    simp only [os, List.getElem_ofFn]
    exact this
  have hosl : os.length = blk.length := by simp [os]
  refine indBlk_of (X := F) hosl ⟨by simpa [hosl] using h0, fun i hi => ?_⟩ (fun i hi ho => rcie_mono (hos i hi ho).2 hFX)
    H' hk' hFob
  simp only [List.length_map] at hi
  simpa using (hos i (by omega) hi).1

/-- The bounds of the general block. -/
theorem indBlockG_bounds (st : StateD) (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec)
    (Ts : List NIdx) (nP : Nat) (hnP : nP < B55) (hK : tys.length + cts.length + rcs.length < B55)
    (hTl : Ts.length = tys.length) (hoff : tyOff tys tys.length = cts.length)
    (hT : ∀ t ∈ tys, t.cv.levelParams.length < B55)
    (hC : ∀ c ∈ cts, c.cv.levelParams.length < B55 ∧ c.numParams < B55 ∧ c.numFields < B55)
    (hR : ∀ r ∈ rcs, r.cv.levelParams.length < B55 ∧ r.numParams + r.numMotives + r.numMinors + r.numIndices < 2 ^ 56 ∧
      r.rules.length < B55 ∧ ∀ ru ∈ r.rules, ru.nfields < B55) :
    IndBoundsP (indBlockG st tys cts rcs Ts) nP := by
  have hB : B55 = 2 ^ 55 := rfl
  have hcl := ctorsOf_length tys Ts cts hTl hoff
  refine ⟨by rw [← hB]; exact hnP, by simp [indBlockG, hcl]; unfold B55 at hK; omega, fun ci hci => ?_,
    fun ci hci cv np nf T' e => ?_, fun ci hci cv mi rp k rules e => ?_⟩
  · simp only [indBlockG, List.mem_append, List.mem_map] at hci
    rcases hci with (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨r, hr, rfl⟩
    · simp only [IConstantInfo.toConstantVal, cvOfD, List.length_map]; rw [← hB]; exact hT t ht
    · simp only [IConstantInfo.toConstantVal, cvOfD, List.length_map]; rw [← hB]
      exact (hC p.1 (ctorsOf_mem tys Ts cts p hp)).1
    · simp only [recInfoT, IConstantInfo.toConstantVal, cvOfD, List.length_map]; rw [← hB]; exact (hR r hr).1
  · simp only [indBlockG, List.mem_append, List.mem_map] at hci
    rcases hci with (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨r, hr, rfl⟩
    · cases e
    · simp only [IConstantInfo.ctorInfo.injEq] at e
      obtain ⟨-, rfl, rfl, -⟩ := e
      have := hC p.1 (ctorsOf_mem tys Ts cts p hp); rw [← hB]; exact ⟨this.2.1, this.2.2⟩
    · simp [recInfoT] at e
  · simp only [indBlockG, List.mem_append, List.mem_map] at hci
    rcases hci with (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨r, hr, rfl⟩
    · cases e
    · cases e
    · simp only [recInfoT, IConstantInfo.recInfo.injEq] at e
      obtain ⟨-, rfl, rfl, -, rfl⟩ := e
      obtain ⟨h1, h2, h3, h4⟩ := hR r hr
      unfold B55 at h3
      refine ⟨h2, by omega, by simpa using h3, fun ru hru => ?_⟩
      simp only [List.mem_map] at hru
      obtain ⟨ru0, hru0, rfl⟩ := hru
      have := h4 ru0 hru0; unfold B55 at this; simpa [ruleOfD] using this

/-! ## After the type loop -/

/-- The flags are all or none on every record, and the records agree: the twin's flag check passes. -/
theorem blockFlags_ok (tys : List IndTypeRec) (hp : ∀ i (hi : i < tys.length), indTypeRecFlagsPartial tys[i] = false)
    (hs : ∀ i (hi : i < tys.length), (indTypeRecFlags tys[i]).isSome = flSome tys) : blockFlagsErrD tys = none := by
  have h1 : tys.any indTypeRecFlagsPartial = false := by
    rw [List.any_eq_false]; intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; simp [hp i hi]
  unfold blockFlagsErrD
  rw [h1]
  cases hf : flSome tys with
  | true =>
    have h2 : tys.all (fun t => (indTypeRecFlags t).isSome) = true := by
      rw [List.all_eq_true]; intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; rw [hs i hi, hf]
    simp [h2]
  | false =>
    have h2 : tys.all (fun t => (indTypeRecFlags t).isNone) = true := by
      rw [List.all_eq_true]; intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have := hs i hi; rw [hf] at this; simpa using this
    simp [h2]

set_option maxHeartbeats 800000 in
theorem indTailG0_spec (C : Ctx) (hok : CtxOK C) (cc : ILCodesG σ C)
    (hrL : C.code.lookup fRuleLoop = some (rulePs.map (fun p => (p, ShapeHOL.one)), prologue ruleL (ruleCore C), .one))
    (s : AState) (Γ : Env) (D : List MlS) (hD : ∀ x ∈ indModsG, x ∈ D)
    (st : StateD) (F rb capD jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C.H jN cap st.names) (hrele : TblRel C.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C bufJ b) (hdr : DeclsRel C F rb capD C.H st.decls)
    (hcapD : 8 * (rb + 1 + capD) < 2 ^ 64)
    (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) (pR eRs : USize)
    (hpR : scanIndRecs b pR = .ok rcs eRs) (pT eT : USize) (hpT : scanIndTypes b pT = .ok tys eT)
    (nP : Nat) (hne : tys ≠ []) (hnP : nP < B55)
    (hK : tys.length + cts.length + rcs.length < B55)
    (H : List (BitVec 64)) (hp0 : C.H <+: H) (ob ofb X : Nat) (hob : C.H.length ≤ ob)
    (hX : X = ob + 1 + tys.length + cts.length + rcs.length) (hXH : X ≤ H.length)
    (hob0 : H[ob]? = some (BitVec.ofNat 64 (tys.length + cts.length + rcs.length)))
    (hfb : BlkAt H ofb (namesFrom st tys 0)) (hfit : tyOff tys tys.length ≤ cts.length)
    (htys : ∀ i (hi : i < tys.length), ∃ o, X ≤ o ∧ H[ob + 1 + i]? = some (cellA C o) ∧
      RCIE X C H o (.indInfo (cvOfD st tys[i].cv) { flags := indTypeRecFlags tys[i] }) ∧ TyOKG st (flSome tys) nP tys[i])
    (hcts : ∀ i (hi : i < tys.length) j (hj : j < tys[i].ctors.length) (hg : tyOff tys i + j < cts.length),
      ∃ o, X ≤ o ∧ H[ob + 1 + tys.length + (tyOff tys i + j)]? = some (cellA C o) ∧
      RCIE X C H o (.ctorInfo (cvOfD st cts[tyOff tys i + j].cv) cts[tyOff tys i + j].numParams
        cts[tyOff tys i + j].numFields (tyName st tys[i])) ∧
      CtorOK st s tys[i] (tyName st tys[i]) cts[tyOff tys i + j] j ((st.names.get? tys[i].ctors[j]).getD default))
    (hallT : ∀ t ∈ tys, AllIs st (tys.map (tyName st)) t.all)
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hTN : Γ.get fTN = some (cellA C jN)) (hTE : Γ.get fTE = some (cellA C jE))
    (hC : Γ.get fCap = some (BitVec.ofNat 64 cap)) (hRB : Γ.get kRB = some (cellA C rb))
    (hCD : Γ.get kCapD = some (BitVec.ofNat 64 capD)) (hRp : Γ.get ilRpz = some (BitVec.ofNat 64 pR.toNat))
    (hNr : Γ.get ilNr = some (BitVec.ofNat 64 rcs.length)) (hNt : Γ.get ilNt = some (BitVec.ofNat 64 tys.length))
    (hNc : Γ.get ilNc = some (BitVec.ofNat 64 cts.length)) (hP : Γ.get ilP = some (BitVec.ofNat 64 nP))
    (hOT : Γ.get ilOT = some (cellA C ob)) (hOR : Γ.get ilOR = some (cellA C (ob + tys.length + cts.length)))
    (hZ : Γ.get ilZ = some (cellA C ofb)) (hTp : Γ.get ilTpz = some (BitVec.ofNat 64 pT.toNat)) :
    SpecR (Inv (σ := σ) (ctxH C H) s Γ [] D) (indTailG0 C) s (processLineCoreD st (.ind tys cts rcs))
      (fun a w s' t' => ∃ blk nP', DeclPost C F rb capD C.H st (.indDecl blk nP') a w s' t') := by
  have hB : B55 = 2 ^ 55 := rfl
  have hnT : tys.length < B55 := by omega
  have hnC : cts.length < B55 := by omega
  have hnR : rcs.length < B55 := by omega
  have hokH := ctxOK_H hok H
  have hlay := hok.heapLay
  have hFl : F ≤ C.H.length := hdr.2.2.2.1
  have hlnm : (namesFrom st tys 0).length = tyOff tys tys.length := by
    rw [namesFrom_zero, List.length_map, length_flatten_tyOff _ (fun t => by simp)]
  unfold indTailG0
  refine specR_assignI ilCB (vv ilZ) (cellA C ofb) (hD ilCB (by decide)) (by simp only [sev, vv]; exact hZ) ?_
  refine specR_heapLoadV (C := ctxH C H) ilNL (vv ilCB) ofb (BitVec.ofNat 64 (namesFrom st tys 0).length) hfb.1
    (hD ilNL (by decide)) (by simp only [sev, vv]; envg; rfl) ?_
  refine specR_eqGuardI ilNL ilNc (BitVec.ofNat 64 (namesFrom st tys 0).length) (BitVec.ofNat 64 cts.length)
    (by envg) (by envg; exact hNc) (fun hle => ?_)
  have hoff : tyOff tys tys.length = cts.length := by
    rw [hlnm] at hle; exact ofNat_inj64 (by unfold B55 at hnC; omega) (by unfold B55 at hnC; omega) hle
  refine distP_spec (ctxH C H) s _ [] D (fun x hx => hD x (by simp only [distMods, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl|rfl|rfl <;> decide)) ofb
    (namesFrom st tys 0) hfb (by rw [hlnm, hoff]; exact hnC) (by envg; rfl) (by rw [hlnm, hoff]; envg; exact hNc) _
    (fun Γ2 hnd hk2 => ?_)
  have g2 : ∀ y, y ∉ distMods → y ∉ [ilNL, ilCB] → Γ2.get y = Γ.get y := fun y h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    rw [hk2 y h1]; simp only [ConPanqueque.T.Env.get_cons, ite_eq_right h2.1, ite_eq_right h2.2]
  -- the twin's handles
  let Ts : List NIdx := tys.map (tyName st)
  let tyhs : List EIdx := tys.map fun t => (st.exprs.get? t.cv.type).getD default
  have hTl : Ts.length = tys.length := by simp [Ts]
  have hyl : tyhs.length = tys.length := by simp [tyhs]
  have hcell : ∀ i (hi : i < tys.length), ∃ o, X ≤ o ∧ H[ob + 1 + i]? = some (cellA C o) ∧
      H[o + 1]? = some (Enc.idxW (Ts[i]'(by omega))) ∧ H[o + 3]? = some (Enc.idxW (tyhs[i]'(by omega))) := by
    intro i hi
    obtain ⟨o, hXo, hsl, hrc, htk⟩ := htys i hi
    have hcie := (hrc H (keepsAbove_refl _ _)).1
    obtain ⟨h1, -, h3⟩ := hcie.1
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp htk.nm
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp htk.ty
    refine ⟨o, hXo, hsl, ?_, ?_⟩
    · simpa [Ts, tyName, hT, cvOfD, IConstantInfo.toConstantVal] using h1
    · have := h3; simp only [IConstantInfo.toConstantVal, cvOfD, hty, Option.getD_some] at this
      simpa [tyhs, hty, Nat.add_assoc] using this
  -- the nested bit
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => processLineCoreD st (.ind tys cts rcs)) rfl ?_
  refine specR_protoCall (C := ctxH C H) ilNs fNestAny naPs (by decide) naL naCore
    [vv kBA, vv kBN, vv ilTpz, .const 0, vv ilNt] (naVals (ctxH C H) bufJ b.size pT.toNat 0 tys.length) rfl
    (hD ilNs (by decide)) cc.cN ?_ (naL_none (ctxH C H) bufJ b.size pT.toNat 0 tys.length)
    (NaPost (ctxH C H) s tys 0)
    (fun _ _ _ _ _ ⟨h0, h1, h2⟩ => ⟨h0, sr_of_eq h1 rfl rfl rfl rfl, h2⟩)
    (naCore_spec (ctxH C H) hokH (cc.il.toH H) cc.cN s bufJ b (bufOK_prefix hbuf hp0) tys pT eT hpT hnT
      tys.length 0 (by omega) (Nat.zero_le _))
    (fun _ w s'' H'' => s'' = s ∧ H'' = H ∧ w = bw (nestFrom tys 0 = true))
    (fun a w s'' u ⟨h0, h1, h2⟩ => ⟨H, ⟨h0, rfl, h2⟩, by rw [ctxH_ctxH, h0]; exact h1⟩) ?_
  · simp only [EvAll, naVals, sev, vv]
    refine ⟨?_, ?_, ?_, rfl, ?_, trivial⟩ <;> rw [g2 _ (by decide) (by decide)] <;> assumption
  intro a w s'' H' ⟨h0, h1, h2⟩
  subst s''; subst H'; subst w
  rw [ctxH_ctxH]
  let Γ3 : Env := (ilNs, bw (nestFrom tys 0 = true)) :: Γ2
  have g3 : ∀ y, y ∉ distMods → y ∉ [ilNs, ilNL, ilCB] → Γ3.get y = Γ.get y := fun y h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    simp only [Γ3, ConPanqueque.T.Env.get_cons, ite_eq_right h2.1]
    exact g2 y h1 (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact h2.2)
  -- the recursors
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => processLineCoreD st (.ind tys cts rcs)) rfl ?_
  refine specR_protoCall (C := ctxH C H) ilZ fRecLoop recPsG (by decide) recLG (recCoreG C) (recArgsG (.const 0))
    (recValsG (ctxH C H) bufJ b.size jN jE cap pR.toNat 0 rcs.length tys.length cts.length nP ob
      (ob + tys.length + cts.length) (nestFrom tys 0)) rfl (hD ilZ (by decide)) cc.cR ?_
    (recLG_none (ctxH C H) bufJ b.size jN jE cap pR.toNat 0 rcs.length tys.length cts.length nP ob
      (ob + tys.length + cts.length) (nestFrom tys 0))
    (RecPostG (ctxH C H) s st Ts tyhs nP tys.length cts.length (nestFrom tys 0) rcs (ob + tys.length + cts.length) X 0)
    (fun _ _ _ _ _ ⟨h0, H'', h1, h2⟩ => ⟨h0, H'', sr_of_eq h1 rfl rfl rfl rfl, h2⟩)
    (recCoreG_spec C hok cc.il cc.ac hrL cc.cX cc.cNP cc.cR s st jN jE cap bufJ b hreln hrele hcap hcapN hbuf Ts tyhs nP
      tys.length cts.length (nestFrom tys 0) hTl hyl hnP hnT hnC rcs pR eRs hpR hnR ob (ob + tys.length + cts.length) X (by omega)
      (by omega) (by omega) rcs.length 0 H (by omega) (Nat.zero_le _) hp0 hXH hcell)
    (fun _ _ s'' H'' => s'' = s ∧ RecFactsG (ctxH C H) s st Ts tyhs nP tys.length cts.length (nestFrom tys 0) rcs
      (ob + tys.length + cts.length) X 0 H'')
    (fun a w s'' u ⟨h0, H'', h1, h2⟩ => ⟨H'', ⟨h0, h2⟩, by rw [h0]; exact h1⟩) ?_
  · simp only [EvAll, recArgsG, recValsG, sev, vv]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by envg, trivial⟩ <;>
    rw [g3 _ (by decide) (by decide)] <;> assumption
  intro a w s'' H1 ⟨h0, hl1, hpres1, hrecs1⟩
  subst s''
  have hl1' : H.length ≤ H1.length := hl1
  have hpres1' : ∀ c v, H[c]? = some v → (c < ob + tys.length + cts.length + 1 + 0 ∨
      ob + tys.length + cts.length + 1 + rcs.length ≤ c) → H1[c]? = some v := hpres1
  have k1 : KeepsAbove X H H1 := fun c hc v hv => hpres1' c v hv (Or.inr (by omega))
  have hp01 : C.H <+: H1 := prefix_of_agree (by have := hp0.length_le; omega) (fun c hc => by
    obtain ⟨v, hv⟩ : ∃ v, C.H[c]? = some v := ⟨C.H[c], List.getElem?_eq_getElem hc⟩
    rw [hv, hpres1' c v (getElem?_prefix hp0 hv) (by omega)])
  -- the record
  refine specR_allocWrI (ctxH C H1) (ctxOK_H hok H1) kR (hD kR (by decide))
    [.const 4, vv ilP, vv ilOT] [BitVec.ofNat 64 4, BitVec.ofNat 64 nP, cellA C ob] rfl (by simp)
    (fun v i hi => ?_) (fun H2 r0 hp2 hr2 hlen2 hw2 => ?_)
  · simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getD_cons_succ, List.getD_cons_zero, sev, vv]
    · rfl
    · rw [ConPanqueque.T.Env.get_cons, ite_eq_right (by decide), ConPanqueque.T.Env.get_cons, ite_eq_right (by decide),
        g3 _ (by decide) (by decide)]; exact hP
    · rw [ConPanqueque.T.Env.get_cons, ite_eq_right (by decide), ConPanqueque.T.Env.get_cons, ite_eq_right (by decide),
        g3 _ (by decide) (by decide)]; exact hOT
  have hp2' : H1 <+: H2 := hp2
  have hr2' : H1.length ≤ r0 := hr2
  have hp02 : C.H <+: H2 := hp01.trans hp2'
  have k2 : KeepsAbove X H H2 := keepsAbove_trans k1 (keepsAbove_prefix hp2')
  -- the constructors, each at its type
  have hcg : ∀ g (hg : g < cts.length), ∃ i, ∃ hi : i < tys.length, ∃ j, ∃ hj : j < tys[i].ctors.length,
      g = tyOff tys i + j := by
    intro g hg
    obtain ⟨i, hi, j, hj, e⟩ := tyOff_cover tys g (by omega)
    exact ⟨i, hi, j, hj, e⟩
  have hcok : ∀ g (hg : g < cts.length), cts[g].cv.levelParams.length < B55 ∧ cts[g].numParams < B55 ∧
      cts[g].numFields < B55 ∧ (st.exprs.get? cts[g].cv.type).isSome ∧
      ∀ x ∈ cts[g].cv.levelParams, (st.names.get? x).isSome := by
    intro g hg
    obtain ⟨i, hi, j, hj, rfl⟩ := hcg g hg
    obtain ⟨o, -, -, -, hok'⟩ := hcts i hi j hj hg
    obtain ⟨ch, h1, -, -⟩ := hok'.ty
    exact ⟨hok'.lpl, hok'.np, hok'.nf, by simp [h1], hok'.lps⟩
  -- the twin
  let ns : List NIdx := (tys.map fun t => t.ctors.map fun x => (st.names.get? x).getD default).flatten
  have hnsl : ns.length = tyOff tys tys.length := length_flatten_tyOff _ (fun t => by simp) tys
  have hnsget : ∀ i (hi : i < tys.length) j (hj : j < tys[i].ctors.length) (hg : tyOff tys i + j < ns.length),
      ns[tyOff tys i + j] = (st.names.get? tys[i].ctors[j]).getD default := by
    intro i hi j hj hg
    have := flatten_tyOff (fun t => t.ctors.map fun x => (st.names.get? x).getD default) (fun t => by simp) tys i hi j hj hg
    simpa using this
  have hrecs : ∀ R (hR : R < rcs.length), ∃ o, X ≤ o ∧ H1[ob + tys.length + cts.length + 1 + R]? = some (cellA C o) ∧
      RCIE X C H1 o (recInfoT st rcs[R]) ∧ RecOKG st s Ts tyhs nP tys.length cts.length (nestFrom tys 0) rcs[R] ∧
      AllIs st Ts rcs[R].all :=
    fun R hR => hrecs1 R (Nat.zero_le _) hR
  have hm : processLineCoreD st (.ind tys cts rcs) s =
      (pure (.inl { st with decls := st.decls.push (.indDecl (indBlockG st tys cts rcs Ts) nP) }) :
        AM (StateD ⊕ RecordVerdict)) s := by
    rw [processIndG_ok st s tys cts rcs Ts tyhs ns nP hne
      (fun t ht => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; exact (htys i hi).choose_spec.2.2.2.u)
      (fun t ht => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; exact (htys i hi).choose_spec.2.2.2.np)
      hTl hyl
      (fun i hi => by
        have htk := (htys i hi).choose_spec.2.2.2
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp htk.nm
        obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp htk.ty
        exact ⟨by simp [Ts, tyName, hT], by simp [tyhs, hty], htk.lps⟩)
      hoff (by omega)
      (fun i hi j hj hg => by
        obtain ⟨o, -, -, -, hok'⟩ := hcts i hi j hj hg
        have htk := (htys i hi).choose_spec.2.2.2
        obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp (htk.cn j hj)
        refine ⟨by rw [hnsget i hi j hj (by omega), hh]; rfl, ⟨hok'.cidx, fun iw hiw => by
          rw [hok'.ind iw hiw]; simp [Ts], ?_, ?_⟩⟩
        · have h1 := hok'.nf; have h2 := htk.np; unfold B55 at hnP h1; omega
        obtain ⟨ch, h1, h2, -⟩ := hok'.ty
        exact ⟨ch, h1, by rw [← htk.np]; exact h2⟩)
      (fun g hg => by
        obtain ⟨i, hi, j, hj, rfl⟩ := hcg g hg
        obtain ⟨o, -, -, -, hok'⟩ := hcts i hi j hj hg
        refine ⟨by rw [hok'.nm, hnsget i hi j hj (by omega)], (hcok _ hg).2.2.2.1, (hcok _ hg).2.2.2.2⟩)
      (by have := hnd; rw [namesFrom_zero] at this; exact nodup_of_mapG _ this)
      (fun r hr => by
        obtain ⟨R, hR, rfl⟩ := List.getElem_of_mem hr
        obtain ⟨-, -, -, -, hrk, -⟩ := hrecs R hR
        exact ⟨fun h => hrk.tw (by simpa [nestFrom] using h), hrk.nm, hrk.ty, hrk.lps, hrk.rules,
          Nat.lt_trans hrk.mi (by decide)⟩)
      (blockFlags_ok tys (fun i hi => (htys i hi).choose_spec.2.2.2.fp) (fun i hi => (htys i hi).choose_spec.2.2.2.fs))
      hallT
      (fun r hr => by
        obtain ⟨R, hR, rfl⟩ := List.getElem_of_mem hr
        exact (hrecs R hR).choose_spec.2.2.2.2)]
    rfl
  refine specR_congr hm ?_
  -- the record's encoding
  have hcl := ctorsOf_length tys Ts cts hTl hoff
  have hblen : (indBlockG st tys cts rcs Ts).length = tys.length + cts.length + rcs.length := by
    simp [indBlockG, hcl]; omega
  have hslots : ∀ k (hk : k < (indBlockG st tys cts rcs Ts).length), ∃ o, H2[ob + 1 + k]? = some (cellA C o) ∧
      RCIE X C H2 o (indBlockG st tys cts rcs Ts)[k] := by
    intro k hk0
    have hk : k < tys.length + cts.length + rcs.length := by rw [← hblen]; exact hk0
    by_cases h1 : k < tys.length
    · obtain ⟨o, -, hsl, hrc, -⟩ := htys k h1
      refine ⟨o, getElem?_prefix hp2' (hpres1' _ _ hsl (Or.inl (by omega))), ?_⟩
      have e : (indBlockG st tys cts rcs Ts)[k]'hk0 = .indInfo (cvOfD st tys[k].cv) { flags := indTypeRecFlags tys[k] } := by
        simp only [indBlockG]
        rw [List.getElem_append_left (by simp [hcl]; omega), List.getElem_append_left (by simp; omega)]
        simp
      rw [e]; exact rcie_keep hrc k2
    · by_cases h2 : k < tys.length + cts.length
      · obtain ⟨i, hi, j, hj, eg⟩ := hcg (k - tys.length) (by omega)
        obtain ⟨o, -, hsl, hrc, -⟩ := hcts i hi j hj (by omega)
        simp only [← eg] at hsl hrc
        have hsl' : H[ob + 1 + k]? = some (cellA C o) := by
          rw [show ob + 1 + k = ob + 1 + tys.length + (k - tys.length) by omega]; exact hsl
        refine ⟨o, getElem?_prefix hp2' (hpres1' _ _ hsl' (Or.inl (by omega))), ?_⟩
        have e : (indBlockG st tys cts rcs Ts)[k]'hk0 =
            .ctorInfo (cvOfD st cts[k - tys.length].cv) cts[k - tys.length].numParams cts[k - tys.length].numFields
              (tyName st tys[i]) := by
          simp only [indBlockG]
          rw [List.getElem_append_left (by simp [hcl]; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map, List.length_map]
          have := ctorsOf_get tys Ts cts hTl hoff i hi j hj (by omega) (by omega)
          simp only [← eg] at this
          rw [this]; simp [Ts]
        rw [e]
        exact rcie_keep hrc k2
      · obtain ⟨o, -, hsl, hrc, -⟩ := hrecs (k - tys.length - cts.length) (by omega)
        have hsl' : H1[ob + 1 + k]? = some (cellA C o) := by
          rw [show ob + 1 + k = ob + tys.length + cts.length + 1 + (k - tys.length - cts.length) by omega]; exact hsl
        refine ⟨o, getElem?_prefix hp2' hsl', ?_⟩
        have e : (indBlockG st tys cts rcs Ts)[k]'hk0 = recInfoT st (rcs[k - tys.length - cts.length]'(by omega)) := by
          simp only [indBlockG]
          rw [List.getElem_append_right (by simp [hcl]; omega)]
          simp only [List.length_append, List.length_map, hcl, List.getElem_map]
          congr 2; omega
        rw [e]; exact rcie_keep hrc (keepsAbove_prefix hp2')
  have hbounds := indBlockG_bounds st tys cts rcs Ts nP hnP hK hTl hoff
    (fun t ht => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; exact (htys i hi).choose_spec.2.2.2.lpl)
    (fun c hc => by obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hc; exact ⟨(hcok g hg).1, (hcok g hg).2.1, (hcok g hg).2.2.1⟩)
    (fun r hr => by
      obtain ⟨R, hR, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨-, -, -, -, hrk, -⟩ := hrecs R hR
      exact ⟨hrk.lpl, hrk.mi, hrk.nr, hrk.nf⟩)
  have hFob : F ≤ ob := by omega
  refine specR_mono (regPush_spec C hok s _ D (hD kCnt (by decide)) F rb capD C.H H2 st
    (.indDecl (indBlockG st tys cts rcs Ts) nP) r0
    (fun c hc _ => by obtain ⟨q, hq⟩ := hp02; rw [← hq, List.getElem?_append_left (by omega)])
    hp02.length_le (declsRel_prefix hdr hp02) ?_ hcapD
    (by envg; rw [g2 _ (by decide) (by decide)]; exact hRB) (by envg; rw [g2 _ (by decide) (by decide)]; exact hCD)
    (by envg; rfl)) (fun u hu => hu) (fun a w s' u h => ⟨_, _, h⟩)
  refine ⟨hbounds, by omega, by simpa using hw2 0 (by simp), by simpa using hw2 1 (by simp), ob, hFob,
    by simpa using hw2 2 (by simp), indBlk_cells hFob (by omega) (by rw [hblen]; exact getElem?_prefix hp2' (hpres1' _ _ hob0 (Or.inl (by omega)))) hslots,
    by rw [hblen]; unfold B55 at hK; omega, by unfold B55 at hnP; omega, fun i hi => ?_⟩
  have := hbounds.lps _ (List.getElem_mem hi)
  omega

theorem indTailG_spec (C : Ctx) (hok : CtxOK C) (cc : ILCodesG σ C)
    (hrL : C.code.lookup fRuleLoop = some (rulePs.map (fun p => (p, ShapeHOL.one)), prologue ruleL (ruleCore C), .one))
    (s : AState) (Γ : Env) (D : List MlS) (hD : ∀ x ∈ indModsG, x ∈ D)
    (st : StateD) (F rb capD jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C.H jN cap st.names) (hrele : TblRel C.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C bufJ b) (hdr : DeclsRel C F rb capD C.H st.decls)
    (hcapD : 8 * (rb + 1 + capD) < 2 ^ 64)
    (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) (pR eRs : USize)
    (hpR : scanIndRecs b pR = .ok rcs eRs) (pT eT : USize) (hpT : scanIndTypes b pT = .ok tys eT)
    (nP : Nat) (hne : tys ≠ []) (hnP : nP < B55)
    (hK : tys.length + cts.length + rcs.length < B55)
    (H : List (BitVec 64)) (hp0 : C.H <+: H) (ob ofb X : Nat) (hob : C.H.length ≤ ob)
    (hX : X = ob + 1 + tys.length + cts.length + rcs.length) (hXH : X ≤ H.length)
    (hob0 : H[ob]? = some (BitVec.ofNat 64 (tys.length + cts.length + rcs.length)))
    (hfb : BlkAt H ofb (namesFrom st tys 0)) (hfit : tyOff tys tys.length ≤ cts.length)
    (htys : ∀ i (hi : i < tys.length), ∃ o, X ≤ o ∧ H[ob + 1 + i]? = some (cellA C o) ∧
      RCIE X C H o (.indInfo (cvOfD st tys[i].cv) { flags := indTypeRecFlags tys[i] }) ∧ TyOKG st (flSome tys) nP tys[i])
    (hcts : ∀ i (hi : i < tys.length) j (hj : j < tys[i].ctors.length) (hg : tyOff tys i + j < cts.length),
      ∃ o, X ≤ o ∧ H[ob + 1 + tys.length + (tyOff tys i + j)]? = some (cellA C o) ∧
      RCIE X C H o (.ctorInfo (cvOfD st cts[tyOff tys i + j].cv) cts[tyOff tys i + j].numParams
        cts[tyOff tys i + j].numFields (tyName st tys[i])) ∧
      CtorOK st s tys[i] (tyName st tys[i]) cts[tyOff tys i + j] j ((st.names.get? tys[i].ctors[j]).getD default))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hTN : Γ.get fTN = some (cellA C jN)) (hTE : Γ.get fTE = some (cellA C jE))
    (hC : Γ.get fCap = some (BitVec.ofNat 64 cap)) (hRB : Γ.get kRB = some (cellA C rb))
    (hCD : Γ.get kCapD = some (BitVec.ofNat 64 capD)) (hRp : Γ.get ilRpz = some (BitVec.ofNat 64 pR.toNat))
    (hNr : Γ.get ilNr = some (BitVec.ofNat 64 rcs.length)) (hNt : Γ.get ilNt = some (BitVec.ofNat 64 tys.length))
    (hNc : Γ.get ilNc = some (BitVec.ofNat 64 cts.length)) (hP : Γ.get ilP = some (BitVec.ofNat 64 nP))
    (hOT : Γ.get ilOT = some (cellA C ob)) (hOR : Γ.get ilOR = some (cellA C (ob + tys.length + cts.length)))
    (hZ : Γ.get ilZ = some (cellA C ofb)) (hTp : Γ.get ilTpz = some (BitVec.ofNat 64 pT.toNat)) :
    SpecR (Inv (σ := σ) (ctxH C H) s Γ [] D) (indTailG C) s (processLineCoreD st (.ind tys cts rcs))
      (fun a w s' t' => ∃ blk nP', DeclPost C F rb capD C.H st (.indDecl blk nP') a w s' t') := by
  have hB : B55 = 2 ^ 55 := rfl
  have hnT : tys.length < B55 := by omega
  unfold indTailG
  have hTN' : TyNames C H ob (tys.map (tyName st)) := by
    intro i hi
    have hi' : i < tys.length := by simpa using hi
    obtain ⟨o, hXo, hsl, hrc, htk⟩ := htys i hi'
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp htk.nm
    refine ⟨o, hsl, ?_⟩
    have h1 := (hrc H (keepsAbove_refl _ _)).1.1.1
    simpa [tyName, hT, cvOfD, IConstantInfo.toConstantVal] using h1
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => processLineCoreD st (.ind tys cts rcs)) rfl ?_
  refine specR_protoCall (C := ctxH C H) ilX fTypesAll taPs (by decide) taL taCore
    [vv kBA, vv kBN, vv fTN, vv fCap, vv ilTpz, .const 0, vv ilNt, vv ilOT]
    (taVals (ctxH C H) bufJ b.size jN cap pT.toNat 0 tys.length ob) rfl (hD ilX (by decide)) cc.cTA
    (by simp only [EvAll, taVals, sev, vv]; exact ⟨hBA, hBN, hTN, hC, hTp, rfl, hNt, hOT, trivial⟩)
    (Knot.params_none _ taL taPs _ (by decide) (by decide)) (TaPost (ctxH C H) s st (tys.map (tyName st)) tys 0)
    (fun _ _ _ _ _ ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨h0, ⟨H'', h1, sr_of_eq h2 rfl rfl rfl rfl⟩, h3⟩)
    (taCore_spec (ctxH C H) (ctxOK_H hok H) (cc.il.toH H) ⟨cc.ac.cmp, cc.ac.self⟩ cc.cTA s st jN cap bufJ b
      (tblRel_prefix hreln hp0) hcap hcapN (bufOK_prefix hbuf hp0) tys pT eT hpT hnT (tys.map (tyName st)) (by simp) ob
      hTN' tys.length 0 H (by omega) (Nat.zero_le _) (List.prefix_refl _))
    (fun _ w s'' H'' => s'' = s ∧ H <+: H'' ∧ ∀ i (_ : 0 ≤ i) (hi : i < tys.length),
      AllIs st (tys.map (tyName st)) tys[i].all)
    (fun a w s'' u ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨H'', ⟨h0, h1, h3⟩, by rw [h0]; exact h2⟩) ?_
  intro a w s'' H1 ⟨h0, hp1, hall⟩
  subst s''
  have hl1 := hp1.length_le
  have hk1 : KeepsAbove X H H1 := keepsAbove_prefix hp1
  have g : ∀ y, y ≠ ilX → Env.get ((ilX, w) :: Γ) y = Γ.get y := fun y h => by
    simp only [ConPanqueque.T.Env.get_cons, ite_eq_right h]
  exact indTailG0_spec C hok cc hrL s _ D hD st F rb capD jN jE cap bufJ b hreln hrele hcap hcapN hbuf hdr hcapD tys cts
    rcs pR eRs hpR pT eT hpT nP hne hnP hK H1 (hp0.trans hp1) ob ofb X hob hX (by omega) (getElem?_prefix hp1 hob0)
    (blkAt_mono hfb hp1) hfit
    (fun i hi => let ⟨o, h1, h2, h3, h4⟩ := htys i hi; ⟨o, h1, getElem?_prefix hp1 h2, rcie_keep h3 hk1, h4⟩)
    (fun i hi j hj hg => let ⟨o, h1, h2, h3, h4⟩ := hcts i hi j hj hg
      ⟨o, h1, getElem?_prefix hp1 h2, rcie_keep h3 hk1, h4⟩)
    (fun t ht => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; exact hall i (Nat.zero_le _) hi)
    ((g _ (by decide)).trans hBA) ((g _ (by decide)).trans hBN) ((g _ (by decide)).trans hTN) ((g _ (by decide)).trans hTE)
    ((g _ (by decide)).trans hC) ((g _ (by decide)).trans hRB) ((g _ (by decide)).trans hCD) ((g _ (by decide)).trans hRp)
    ((g _ (by decide)).trans hNr) ((g _ (by decide)).trans hNt) ((g _ (by decide)).trans hNc) ((g _ (by decide)).trans hP)
    ((g _ (by decide)).trans hOT) ((g _ (by decide)).trans hOR) ((g _ (by decide)).trans hZ) ((g _ (by decide)).trans hTp)

/-! ## The line -/

theorem indLineG_spec (C : Ctx) (hok : CtxOK C) (cc : ILCodesG σ C)
    (hrL : C.code.lookup fRuleLoop = some (rulePs.map (fun p => (p, ShapeHOL.one)), prologue ruleL (ruleCore C), .one))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ indModsG, x ∈ D)
    (st : StateD) (F rb capD jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C.H jN cap st.names) (hrele : TblRel C.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C bufJ b) (hdr : DeclsRel C F rb capD C.H st.decls)
    (hcapD : 8 * (rb + 1 + capD) < 2 ^ 64)
    (pos e : USize) (hpos : pos.toNat ≤ b.size) (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec)
    (hd : scanIndDecl b pos = .ok (.ind tys cts rcs) e)
    (hTN : Γ.get fTN = some (cellA C jN)) (hTE : Γ.get fTE = some (cellA C jE))
    (hC : Γ.get fCap = some (BitVec.ofNat 64 cap)) (hPos : Γ.get kPos = some (BitVec.ofNat 64 pos.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hRB : Γ.get kRB = some (cellA C rb)) (hCD : Γ.get kCapD = some (BitVec.ofNat 64 capD)) :
    SpecR (Inv (σ := σ) C s Γ M D) (indLinePG C) s (processLineCoreD st (.ind tys cts rcs))
      (fun a w s' t' => ∃ blk nP, DeclPost C F rb capD C.H st (.indDecl blk nP) a w s' t') := by
  have hplat := hbuf.plat
  have hsm := hbuf.small
  have hlay := hok.heapLay
  have hFl : F ≤ C.H.length := hdr.2.2.2.1
  have hB : B55 = 2 ^ 55 := rfl
  have ic := cc.il
  unfold indLinePG
  -- the three lists
  refine specR_scan3 hok bufJ b hbuf ilTpz (fIdF 2) kPos _ pos.toNat _ (hD ilTpz (by decide))
    (ic.declF 2 (by decide)) hBA hBN hPos
    (fun u hb hu l1 l2 l3 => indDeclField_sound u _ b hplat hb (ic.sc u hu) (ic.ic u hu) pos hpos l1 l2 l3 2 (by decide)
      tys cts rcs e hd) (fun wT hwT => ?_)
  simp only [IndDeclField] at hwT
  obtain ⟨pT, eT, rfl, hpT⟩ := hwT
  refine specR_scan3 hok bufJ b hbuf ilCp (fIdF 0) kPos _ pos.toNat _ (hD ilCp (by decide))
    (ic.declF 0 (by decide)) (by envg; exact hBA) (by envg; exact hBN) (by envg; exact hPos)
    (fun u hb hu l1 l2 l3 => indDeclField_sound u _ b hplat hb (ic.sc u hu) (ic.ic u hu) pos hpos l1 l2 l3 0 (by decide)
      tys cts rcs e hd) (fun wC hwC => ?_)
  simp only [IndDeclField] at hwC
  obtain ⟨pC, eC, rfl, hpC⟩ := hwC
  refine specR_scan3 hok bufJ b hbuf ilRpz (fIdF 1) kPos _ pos.toNat _ (hD ilRpz (by decide))
    (ic.declF 1 (by decide)) (by envg; exact hBA) (by envg; exact hBN) (by envg; exact hPos)
    (fun u hb hu l1 l2 l3 => indDeclField_sound u _ b hplat hb (ic.sc u hu) (ic.ic u hu) pos hpos l1 l2 l3 1 (by decide)
      tys cts rcs e hd) (fun wR hwR => ?_)
  simp only [IndDeclField] at hwR
  obtain ⟨pRs, eRs, rfl, hpRs⟩ := hwR
  -- the counts
  refine specR_scan3 hok bufJ b hbuf ilNt fIndTypesN ilTpz _ pT.toNat _ (hD ilNt (by decide)) ic.typesN
    (by envg; exact hBA) (by envg; exact hBN) (by envg)
    (fun u hb hu l1 l2 l3 => indTypeCount_sound u _ b hplat hb (ic.sc u hu) (ic.ic u hu) pT eT tys hpT l1 l2 l3)
    (fun wn ⟨hwn, hnb⟩ => ?_)
  subst hwn
  refine specR_ifI _ _ (sev_eq_c' _ ilNt (BitVec.ofNat 64 tys.length) 0 (by envg)) (fun _ => specR_hangI) (fun h0 => ?_)
  have hne : tys ≠ [] := by
    intro e0; subst e0; simp [bw] at h0
  have h0l : 0 < tys.length := List.length_pos_iff.mpr hne
  refine specR_scan4 hok bufJ b hbuf ilQ fIndTypesAt ilTpz (.const 0) _ pT.toNat 0 _ (hD ilQ (by decide))
    ic.typesAt (by envg; exact hBA) (by envg; exact hBN) (by envg) rfl
    (fun u hb hu l1 l2 l3 l4 => indTypeAt_sound u _ b hplat hb (ic.sc u hu) (ic.ic u hu) pT eT tys hpT 0 (by decide)
      l1 l2 l3 l4) (fun wq hq => ?_)
  obtain ⟨q, eq, rfl, hqb, hsq⟩ := hq h0l
  refine specR_scan3 hok bufJ b hbuf ilP (fItF 8) ilQ _ q.toNat _ (hD ilP (by decide)) (ic.typeF 8 (by decide))
    (by envg; exact hBA) (by envg; exact hBN) (by envg)
    (fun u hb hu l1 l2 l3 => indTypeField_sound u _ b hplat hb (ic.sc u hu) q hqb l1 l2 l3 8 (by decide) _ eq hsq)
    (fun w8 hw8 => ?_)
  simp only [IndTypeField] at hw8; subst hw8
  refine specR_ltGuardI ilP (Scan.natW tys[0].numParams) b55W (by envg) (fun hl8 => ?_)
  obtain ⟨hnP, hnPw⟩ := natW_small (by rw [b55W_toNat] at hl8; exact hl8)
  rw [hnPw]
  refine specR_scan3 hok bufJ b hbuf ilNc fIndCtorsN ilCp _ pC.toNat _ (hD ilNc (by decide)) ic.ctorsN
    (by envg; exact hBA) (by envg; exact hBN) (by envg)
    (fun u hb hu l1 l2 l3 => indCtorCount_sound u _ b hplat hb (ic.sc u hu) (ic.ic u hu) pC eC cts hpC l1 l2 l3)
    (fun wc ⟨hwc, hcb⟩ => ?_)
  subst hwc
  refine specR_scan3 hok bufJ b hbuf ilNr fIndRecsN ilRpz _ pRs.toNat _ (hD ilNr (by decide)) ic.recsN
    (by envg; exact hBA) (by envg; exact hBN) (by envg)
    (fun u hb hu l1 l2 l3 => indRecCount_sound u _ b hplat hb (ic.sc u hu) (ic.ic u hu) pRs eRs rcs hpRs l1 l2 l3)
    (fun wr ⟨hwr, hrb⟩ => ?_)
  subst hwr
  refine specR_assignI ilX (.op .add [.op .add [vv ilNt, vv ilNc], vv ilNr])
    (BitVec.ofNat 64 (tys.length + cts.length + rcs.length)) (hD ilX (by decide)) (by
      simp only [sev, vv]; envg
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) ?_
  refine specR_ltGuardI ilX (BitVec.ofNat 64 (tys.length + cts.length + rcs.length)) b55W (by envg) (fun hlK => ?_)
  have hK : tys.length + cts.length + rcs.length < B55 := lt_b55 rfl (by omega) hlK
  have hnT : tys.length < B55 := by omega
  have hnC : cts.length < B55 := by omega
  have hnR : rcs.length < B55 := by omega
  -- the pointer block
  unfold indAllocG
  refine specR_allocI (C := C) ilOT (.shift .lsl (.op .add [vv ilX, .const 1]) (.const 3))
    (tys.length + cts.length + rcs.length + 1) (by unfold B55 at hK; omega) (hD ilOT (by decide)) (fun v => by
      simp only [sev, vv]; envg
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
        show (3 : BitVec 64).toNat = 3 from rfl, show (3 : Nat) < 64 by decide, ite_true]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]; unfold B55 at hK; omega)
    (fun H2 wsR hp2 hwl hcap2 => ?_)
  have hob : C.H.length ≤ H2.length := hp2.length_le
  let ob := H2.length
  let K := tys.length + cts.length + rcs.length
  refine specR_heapStoreI (C := ctxH C (H2 ++ wsR)) (ctxOK_H hok _) (vv ilOT) (vv ilX) ob
    (by show H2.length < (H2 ++ wsR).length; simp [hwl]) (BitVec.ofNat 64 K)
    (by simp [sev, vv, ConPanqueque.T.Env.get_cons]; rfl)
    (by simp only [sev, vv]; envg; rfl) ?_
  let X := ob + K + 1
  let H2' := (H2 ++ wsR).set ob (BitVec.ofNat 64 K)
  have hl2' : H2'.length = X := by simp [H2', hwl, X, ob, K]; omega
  have hp2' : C.H <+: H2' := prefix_set_ge (hp2.trans (List.prefix_append _ _)) ob hob _
  have hob2 : H2'[ob]? = some (BitVec.ofNat 64 K) := by simp [H2', List.getElem?_set, hwl, ob]
  -- the empty block and the empty name block
  refine specR_allocWrI (ctxH C H2') (ctxOK_H hok H2') ilEz (hD ilEz (by decide)) [.const 0] [0] rfl (by simp)
    (fun v i hi => by simp at hi; subst hi; rfl) (fun H3 oe hp3 hoe _ hw3 => ?_)
  have hoe' : X ≤ oe := by have : H2'.length ≤ oe := hoe; omega
  have he3 : H3[oe]? = some 0 := by simpa using hw3 0 (by simp)
  have hp3' : H2' <+: H3 := hp3
  refine specR_allocWrI (ctxH C H3) (ctxOK_H hok H3) ilFB (hD ilFB (by decide)) [.const 0] [0] rfl (by simp)
    (fun v i hi => by simp at hi; subst hi; rfl) (fun H4 ofb hp4 hofb _ hw4 => ?_)
  have hp4' : H3 <+: H4 := hp4
  have hofb' : H3.length ≤ ofb := hofb
  have hl3 := hp3'.length_le
  have hl4 := hp4'.length_le
  have hfb4 : BlkAt H4 ofb [] := ⟨by simpa using hw4 0 (by simp), fun i hi => absurd hi (by simp)⟩
  have hp04 : C.H <+: H4 := hp2'.trans (hp3'.trans hp4')
  -- the bases
  refine specR_assignI ilA (.op .sub [vv ilNt, .const 1]) (BitVec.ofNat 64 (tys.length - 1)) (hD ilA (by decide))
    (by
      simp only [sev, vv]; envg
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
      unfold B55 at hnT; omega) ?_
  refine specR_assignI ilOB (slotE ilOT ilA 0) (cellA C (ob + 0 + (tys.length - 1))) (hD ilOB (by decide))
    (sev_slot _ C ilOT ilA ob (tys.length - 1) 0 (by envg; rfl) (by envg) (by unfold B55 at hnT; omega)) ?_
  refine specR_assignI ilY (.op .add [vv ilNt, vv ilNc]) (BitVec.ofNat 64 (tys.length + cts.length))
    (hD ilY (by decide)) (by
      simp only [sev, vv]; envg
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) ?_
  refine specR_assignI ilOR (slotE ilOT ilY 0) (cellA C (ob + 0 + (tys.length + cts.length))) (hD ilOR (by decide))
    (sev_slot _ C ilOT ilY ob (tys.length + cts.length) 0 (by envg; rfl) (by envg) (by unfold B55 at hK; omega)) ?_
  -- the types
  let obC := ob + 0 + (tys.length - 1)
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => processLineCoreD st (.ind tys cts rcs)) rfl ?_
  refine specR_protoCall (C := ctxH C H4) ilZ fTypeLoop tyPsG (by decide) tyLG (tyCoreG C)
    (tyArgsG (.const 0) (vv ilFB))
    (tyValsG (ctxH C H4) bufJ b.size jN jE cap pT.toNat pC.toNat 0 tys.length cts.length ob obC oe tys[0].numParams ofb)
    rfl (hD ilZ (by decide)) cc.cT ?_
    (tyLG_none (ctxH C H4) bufJ b.size jN jE cap pT.toNat pC.toNat 0 tys.length cts.length ob obC oe tys[0].numParams ofb)
    (TyPostG (ctxH C H4) s st tys cts tys[0].numParams ob obC X 0 [])
    (fun _ _ _ _ _ ⟨h0, H'', h1, h2, h3⟩ => ⟨h0, H'', sr_of_eq h1 rfl rfl rfl rfl, h2, h3⟩)
    (tyCoreG_spec C hok cc.il cc.cL cc.cT cc.cat cc.cF s st jN jE cap bufJ b hreln hrele hcap hcapN hbuf tys pT eT hpT cts pC eC
      hpC hnT hnC tys[0].numParams hnP ob obC oe X (by simp only [obC]; omega) hob (by simp only [obC, X, K]; omega)
      hoe' tys.length 0 H4 [] ofb (by omega) (Nat.zero_le _) hp04 (by omega) hfb4 (by omega) (by simp [tyOff_zero])
      (by simp [tyOff_zero]) (getElem?_prefix hp4' he3))
    (fun _ w s'' H'' => s'' = s ∧ TyFactsG (ctxH C H4) s st tys cts tys[0].numParams ob obC X 0 H'' ∧
      ∃ o, w = cellA C o ∧ BlkAt H'' o ([] ++ namesFrom st tys 0))
    (fun a w s'' u ⟨h0, H'', h1, h2, h3⟩ => ⟨H'', ⟨h0, h2, h3⟩, by rw [h0]; exact h1⟩) ?_
  · simp only [EvAll, tyArgsG, tyValsG, sev, vv]
    refine ⟨by envg; exact hBA, by envg; exact hBN, by envg; exact hTN, by envg; exact hTE, by envg; exact hC,
      by envg, by envg, rfl, by envg, by envg, by envg; rfl, by envg; rfl, by envg; rfl, by envg, by envg; rfl, trivial⟩
  intro a w s'' H5 ⟨h0, ⟨hl5, hpres5, htys5, hcts5, hfit5⟩, o5, hw5, hb5⟩
  subst s''; subst hw5
  have hpres5' : ∀ c v, H4[c]? = some v → (c < ob + 1 + 0 ∨ ob + 1 + tys.length ≤ c) →
      (c < obC + 2 + tyOff tys 0 ∨ obC + 2 + cts.length ≤ c) → H5[c]? = some v := hpres5
  have hl5' : H4.length ≤ H5.length := hl5
  have hp05 : C.H <+: H5 := prefix_of_agree (by have := hp04.length_le; omega) (fun c hc => by
    obtain ⟨v, hv⟩ : ∃ v, C.H[c]? = some v := ⟨C.H[c], List.getElem?_eq_getElem hc⟩
    rw [hv, hpres5' c v (getElem?_prefix hp04 hv) (Or.inl (by omega)) (Or.inl (by omega))])
  simp only [List.nil_append] at hb5
  refine indTailG_spec C hok cc hrL s _ D hD st F rb capD jN jE cap bufJ b hreln hrele hcap hcapN hbuf hdr hcapD tys cts
    rcs pRs eRs hpRs pT eT hpT tys[0].numParams hne hnP hK H5 hp05 ob o5 X hob (by simp only [X, K]; omega) (by omega)
    (hpres5' _ _ (getElem?_prefix (hp3'.trans hp4') hob2) (Or.inl (by omega)) (Or.inl (by omega))) hb5 hfit5
    (fun i hi => htys5 i (Nat.zero_le _) hi)
    (fun i hi j hj hg => by
      obtain ⟨o, hXo, hsl, hrc, hok'⟩ := hcts5 i (Nat.zero_le _) hi j hj hg
      refine ⟨o, hXo, ?_, hrc, hok'⟩
      rw [show ob + 1 + tys.length + (tyOff tys i + j) = obC + 2 + (tyOff tys i + j) by simp only [obC]; omega]
      exact hsl)
    (by envg; exact hBA) (by envg; exact hBN) (by envg; exact hTN) (by envg; exact hTE) (by envg; exact hC)
    (by envg; exact hRB) (by envg; exact hCD) (by envg) (by envg) (by envg) (by envg) (by envg) (by envg; rfl)
    (by envg; congr 2; omega) (by envg) (by envg)

/-- The inductive line's procedure. -/
def indLineP (C : Ctx) : ProgHOL 64 := indLinePG C

theorem ILCodesG.toSt {C : Ctx} (cc : ILCodesG σ C) (St : EStore) : ILCodesG σ (ctxSt C St) :=
  ⟨⟨cc.il.nc, cc.il.sc, cc.il.ic, cc.il.cN, cc.il.cI, cc.il.cP, cc.il.cV, cc.il.rulesN, cc.il.ctorsN, cc.il.recsN,
    cc.il.typesN, cc.il.rulesAt, cc.il.ctorsAt, cc.il.recsAt, cc.il.typesAt, cc.il.declF, cc.il.typeF, cc.il.ctorF,
    cc.il.recF, cc.il.ruleF⟩, cc.cL, cc.cT, cc.cR, cc.cX, cc.cNP, ⟨cc.cat.app, cc.cat.self, cc.cat.bc⟩, cc.cN, cc.cF,
    ⟨cc.ac.cmp, cc.ac.self⟩, cc.cTA⟩

end ConPanqueque.Front
