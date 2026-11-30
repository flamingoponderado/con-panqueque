import ConPanqueque.T.Ind.StreamTail
import ConPanqueque.T.Ind.RecInstall
import ConPanqueque.T.Ind.RecPush
import ConPanqueque.T.Ind.GenFire

/-!
# The generated family pushed around the stream's recursor checks

The twin checks the stream's recursors (`streamRecsCheck`) at the environment holding the generated recursors
(`consBlockRecsTemp (blockRecInfosTF …)`, every rule firing `.plain`), then pops them.

`rgwBody`: the generated recursor's rules (`sumRules ctors rhss`) as environment records, their pointers into a
value-heap block. `grqBody`: the generated recursor's environment record. `gpsBody`: recursor `i`'s generated
record pushed (a name already present hangs), the rest recursively, then the push undone; past the last, the flush
and `sqr`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Decl

theorem sumRules_length : ∀ (cs : List (IConstantVal × Nat)) (rhss : List EIdx), rhss.length = cs.length →
    (sumRules cs rhss).length = cs.length
  | [], [], _ => rfl
  | _ :: cs, _ :: rhss, h => by simp only [sumRules, List.length_cons]; rw [sumRules_length cs rhss (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem sumRules_getElem : ∀ (cs : List (IConstantVal × Nat)) (rhss : List EIdx) (h : rhss.length = cs.length)
    (j : Nat) (hj : j < cs.length),
    (sumRules cs rhss)[j]'(by rw [sumRules_length cs rhss h]; exact hj) =
      { ctor := cs[j].1.name, nfields := cs[j].2, fire := .plain, rhs := rhss[j]'(by omega) }
  | [], _, _, _, hj => absurd hj (by simp)
  | c :: cs, [], h, _, _ => by simp at h
  | c :: cs, r :: rhss, h, 0, _ => rfl
  | c :: cs, r :: rhss, h, j + 1, hj => by
    simp only [sumRules, List.getElem_cons_succ]
    exact sumRules_getElem cs rhss (by simpa using h) j (by simpa using hj)

theorem sumRules_plain : ∀ (cs : List (IConstantVal × Nat)) (rhss : List EIdx),
    ∀ rl ∈ sumRules cs rhss, rl.fire = .plain
  | [], _, _, h => by simp [sumRules] at h
  | _ :: _, [], _, h => by simp [sumRules] at h
  | c :: cs, r :: rhss, rl, h => by
    simp only [sumRules, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact sumRules_plain cs rhss rl h

/-! ## The rules' environment records -/

theorem sumRules_fire_getElem (cs : List (IConstantVal × Nat)) (rhss : List EIdx) (h : rhss.length = cs.length)
    (f : IRecRuleFire) (j : Nat) (hj : j < cs.length) :
    ((sumRules cs rhss).map (fun r => { r with fire := f }))[j]'(by rw [List.length_map, sumRules_length cs rhss h]; exact hj) =
      { ctor := cs[j].1.name, nfields := cs[j].2, fire := f, rhs := rhss[j]'(by omega) } := by
  simp only [List.getElem_map]; rw [sumRules_getElem cs rhss h j hj]

def rgC := ofString "rg_c"
def rgH := ofString "rg_h"
def rgD := ofString "rg_d"
def rgI := ofString "rg_i"
def rgN := ofString "rg_n"
def rgQ := ofString "rg_q"
def rgCt := ofString "rg_ct"
def rgNf := ofString "rg_nf"
def rgRh := ofString "rg_rh"
def rgX := ofString "rg_x"
def rgR := ofString "rg_r"
def rgTg := ofString "rg_tg"
def rgLv := ofString "rg_lv"
def rgPs := ofString "rg_ps"
def fRgw := ofString "genRulesEnvFill"

def rgwParams : List MlS := [rgC, rgH, rgD, rgI, rgN, rgTg, rgLv, rgPs]
def rgwLocals : List MlS := [rgQ, rgCt, rgNf, rgRh, rgX, rgR]

/-- Rule `i` from the constructor block at `rgC` (pointer, field count pairs) and the right-hand sides at `rgH`, as an
environment record `[ctor, nfields, 0, 0, 0, rhs]` (firing `.plain`), its pointer into the value-heap block at `rgD`. -/
def rgwBody (C : Ctx) : ProgHOL 64 := prologue rgwLocals
  (.ite (.cmp .lower (vv rgI) (vv rgN))
    (.seq (.assign .local rgQ (.load .one (.op .add [vv rgC, .op .add [.panop .mul [vv rgI, .const 16], .const 8]])))
    (.seq (.assign .local rgCt (.load .one (vv rgQ)))
    (.seq (.assign .local rgNf (.load .one (.op .add [vv rgC, .op .add [.panop .mul [vv rgI, .const 16], .const 16]])))
    (.seq (.assign .local rgRh (.load .one (.op .add [vv rgH, .op .add [.panop .mul [vv rgI, .const 8], .const 8]])))
    (envRecP C rgX [vv rgCt, vv rgNf, vv rgTg, vv rgLv, vv rgPs, vv rgRh]
    (.seq (.store (.op .add [vv rgD, .op .add [.panop .mul [vv rgI, .const 8], .const 8]]) (vv rgX))
    (.seq (.call (some (some (.local, rgR), none)) fRgw
      [vv rgC, vv rgH, vv rgD, .op .add [vv rgI, .const 1], vv rgN, vv rgTg, vv rgLv, vv rgPs])
      (.return (.const 0)))))))))
    (.return (.const 0)))

section
variable {σ : Type}

def PostRG (C : Ctx) (Hc EH : List (BitVec 64)) (od : Nat) (cs : List (IConstantVal × Nat)) (rhss : List EIdx)
    (f : IRecRuleFire) (i : Nat) (_ : Unit) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' EH', Hc <+: H' ∧ EH <+: EH' ∧ SR (ctxE (ctxH C H') EH') s' st ∧
    ∀ j (hj : j < cs.length) (hj' : j < rhss.length), i ≤ j → ∃ q, H'[od + 1 + j]? = some (ecell C q) ∧
      RuleE C.EB EH' q { ctor := cs[j].1.name, nfields := cs[j].2, fire := f, rhs := rhss[j] }

theorem postRG_locals (C : Ctx) (Hc EH : List (BitVec 64)) (od : Nat) (cs : List (IConstantVal × Nat))
    (rhss : List EIdx) (f : IRecRuleFire) (i : Nat) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostRG C Hc EH od cs rhss f i a w s' st → PostRG C Hc EH od cs rhss f i a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', EH', h1, h2, h3, h4⟩ => ⟨H', EH', h1, h2, sr_of_eq h3 rfl rfl rfl rfl, h4⟩

theorem rgw_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rgwLocals → (ctxEnv C ++ rgwParams.zip vals).get x = none :=
  Knot.params_none C rgwLocals rgwParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **The generated rules' environment records** from position `i`. -/
theorem rgw_spec (C : Ctx) (hok : CtxOK C)
    (hcode : C.code.lookup fRgw = some (rgwParams.map (fun p => (p, ShapeHOL.one)), rgwBody C, .one))
    (cs : List (IConstantVal × Nat)) (rhss : List EIdx) (oc orh od : Nat) (H0 : List (BitVec 64))
    (hcs : CtorsRep C H0 oc cs) (hrh : BlkAt H0 orh (rhss.map Enc.idxW)) (hlen : rhss.length = cs.length)
    (hcl : cs.length < 2 ^ 58) (f : IRecRuleFire) (tg lvw psw : BitVec 64) :
    ∀ k i (H Hc EH : List (BitVec 64)) (s : AState), cs.length - i = k → i ≤ cs.length → H0 <+: Hc →
      Hc.length ≤ od + 1 + i → Hc <+: H → od + 1 + cs.length ≤ H.length → C.EH <+: EH →
      FireW C.EB EH tg lvw psw f →
      SpecR (Pre (σ := σ) (ctxE (ctxH C H) EH) s (rgwParams.zip [cellA C oc, cellA C orh, cellA C od,
        BitVec.ofNat 64 i, BitVec.ofNat 64 cs.length, tg, lvw, psw])) (rgwBody C) s (pure ())
        (PostRG C Hc EH od cs rhss f i) := by
  intro k
  induction k with
  | zero =>
    intro i H Hc EH s hk hi h0 hHc hp hl hpe hfw
    refine specR_prologue (postRG_locals _ _ _ _ _ _ _ _) (rgw_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get, rgwParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega) (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, EH, hp, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl,
      fun j hj _ hij => by omega⟩)
  | succ k ih =>
    intro i H Hc EH s hk hi h0 hHc hp hl hpe hfw
    have hil : i < cs.length := by omega
    refine specR_prologue (postRG_locals _ _ _ _ _ _ _ _) (rgw_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := ConPanqueque.T.Decl.nd_lt_iff i cs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, rgwParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have h0H := h0.trans hp
    obtain ⟨occ, hocc, hccv, hcnf⟩ := hcs.2 i hil
    have hrhi := hrh.2 i (by simp; omega)
    simp only [List.getElem_map] at hrhi
    refine UD.specR_heapLoadI' (C := ctxE (ctxH C H) EH) rgQ _ (oc + 1 + 2 * i) _ (get_prefix hocc h0H) (by decide)
      (by simp +decide [sev, Env.get, rgwParams, ctxEnv]; exact cellA_pair1 C oc i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxE (ctxH C H) EH) rgCt (vv rgQ) occ _ (get_prefix hccv.1 h0H) (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxE (ctxH C H) EH) rgNf _ (oc + 2 + 2 * i) _ (get_prefix hcnf.1 h0H) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv]; exact cellA_pair2 C oc i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxE (ctxH C H) EH) rgRh _ (orh + 1 + i) _ (get_prefix hrhi h0H) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv]; exact cellA_mulIdx C orh i (by omega)) ?_
    have hokE : CtxOK (ctxE (ctxH C H) EH) := ctxOK_E (ctxOK_H hok H) hpe
    refine specR_envRecI hokE rgX [vv rgCt, vv rgNf, vv rgTg, vv rgLv, vv rgPs, vv rgRh]
      [Enc.idxW cs[i].1.name, BitVec.ofNat 64 cs[i].2, tg, lvw, psw, Enc.idxW (rhss[i]'(by omega))]
      (by decide) rfl (by decide)
      (fun w j hj hj' => by
        rcases j with _ | _ | _ | _ | _ | _ | j <;>
          first | (simp +decide [sev, Env.get, rgwParams, ctxEnv]; done) | (simp at hj; omega))
      (fun EH1 hp1 hl1 hv1 => ?_)
    have hq0 : ∀ j (hj : j < 6), EH1[EH.length + j]? = some ([Enc.idxW cs[i].1.name, BitVec.ofNat 64 cs[i].2,
        tg, lvw, psw, Enc.idxW (rhss[i]'(by omega))] : List (BitVec 64))[j] := fun j hj => hv1 j (by simpa using hj)
    have hrE : RuleE C.EB EH1 EH.length
        { ctor := cs[i].1.name, nfields := cs[i].2, fire := f, rhs := rhss[i]'(by omega) } :=
      ⟨hq0 0 (by decide), ⟨hq0 1 (by decide), hcnf.2⟩,
        fireE_of_fireW (hq0 2 (by decide)) (hq0 3 (by decide)) (hq0 4 (by decide)) (fireW_mono hp1 hfw),
        hq0 5 (by decide)⟩
    have hj : od + 1 + i < (ctxH (ctxE (ctxH C H) EH1) H).H.length := by show od + 1 + i < H.length; omega
    refine specR_heapStoreI (ctxOK_E (ctxOK_H hok H) (hpe.trans hp1)) _ (vv rgX) (od + 1 + i) hj (ecell C EH.length)
      (by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv]; exact cellA_mulIdx C od i (by omega))
      (by simp [sev, Env.get_cons]; rfl) ?_
    change SpecR (Inv (ctxE (ctxH C (H.set (od + 1 + i) (ecell C EH.length))) EH1) _ _ _ _) _ _ _ _
    generalize hB : H.set (od + 1 + i) (ecell C EH.length) = B
    have hBl : B.length = H.length := by rw [← hB]; simp
    have hBi : B[od + 1 + i]? = some (ecell C EH.length) := by rw [← hB, List.getElem?_set_self (by omega)]
    have hpB : Hc <+: B := by
      refine prefix_of_get? (by have := hp.length_le; omega) (fun j hj => ?_)
      rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hj]
      exact get_prefix (List.getElem?_eq_getElem hj) hp
    let Hc' := B.take (od + 2 + i)
    have hpc' : Hc' <+: B := List.take_prefix _ _
    have hHcc : Hc <+: Hc' := by
      refine prefix_of_get? (by simp [Hc']; have := hp.length_le; omega) (fun j hj => ?_)
      simp only [Hc']; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
      exact get_prefix (List.getElem?_eq_getElem hj) hpB
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
    refine specR_callNC (C := ctxE (ctxH C B) EH1) rgR fRgw rgwParams
      [vv rgC, vv rgH, vv rgD, .op .add [vv rgI, .const 1], vv rgN, vv rgTg, vv rgLv, vv rgPs] (rgwBody C)
      [cellA C oc, cellA C orh, cellA C od, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 cs.length, tg, lvw, psw]
      (by decide) rfl (by decide) hcode ?_
      (fun a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧ PostRG C Hc' EH1 od cs rhss f (i + 1) a w s' st)
      (fun a w s' C' => s' = s ∧ ∃ H' EH', C' = ctxE (ctxH C H') EH' ∧ Hc' <+: H' ∧ EH1 <+: EH' ∧
        ∀ j (hj : j < cs.length) (hj' : j < rhss.length), i + 1 ≤ j → ∃ q, H'[od + 1 + j]? = some (ecell C q) ∧
          RuleE C.EB EH' q { ctor := cs[j].1.name, nfields := cs[j].2, fire := f, rhs := rhss[j] })
      (fun a w s' st ⟨hr, H', EH', hp', hpe', hs', hc'⟩ => by
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact ⟨_, ⟨rfl, H', EH', rfl, hp', hpe', hc'⟩, hs'⟩)
      (fun u hu _ hlk => specR_run (fun w hw => by
        subst hw
        exact ih (i + 1) B Hc' EH1 s (by omega) (by omega) (h0.trans hHcc) (by simp [Hc']; omega) hpc' (by omega)
          (hpe.trans hp1) (fireW_mono hp1 hfw) _ (pre_of_lookups hu rgwParams _ rfl hlk)))
      (fun a w s' C' ⟨hs', H', EH', eC, hp', hpe', hc'⟩ => ?_)
    · exact ⟨by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, rgwParams, ctxEnv], trivial⟩
    subst eC hs'
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H', EH', hHcc.trans hp', hp1.trans hpe', sr_of_eq ht.sr rfl rfl rfl rfl,
      fun j hj hj' hij => by
        rcases Nat.lt_or_ge i j with h | h
        · exact hc' j hj hj' (by omega)
        · have e : j = i := by omega
          subst e
          refine ⟨EH.length, ?_, ruleE_mono' hpe' hrE⟩
          exact get_prefix (show Hc'[od + 1 + j]? = some (ecell C EH.length) by
            simp only [Hc']; rw [List.getElem?_take_of_lt (by omega)]; exact hBi) hp'⟩)

end

/-! ## The generated recursor's environment record -/

def gqCv := ofString "gq_cv"
def gqMi := ofString "gq_mi"
def gqRp := ofString "gq_rp"
def gqIk := ofString "gq_ik"
def gqC := ofString "gq_c"
def gqH := ofString "gq_h"
def gqN := ofString "gq_n"
def gqD := ofString "gq_d"
def gqX := ofString "gq_x"
def gqB := ofString "gq_b"
def gqO := ofString "gq_o"
def gqTg := ofString "gq_tg"
def gqLv := ofString "gq_lv"
def gqPs := ofString "gq_ps"
def fGrq := ofString "genRecRecW"

def grqParams : List MlS := [gqCv, gqMi, gqRp, gqIk, gqC, gqH, gqN, gqTg, gqLv, gqPs]
def grqLocals : List MlS := [gqD, gqX, gqB, gqO]

def grqBody (C : Ctx) : ProgHOL 64 := prologue grqLocals
  (guardP gqN 58
  (allocP C gqD (.shift .lsl (.op .add [vv gqN, .const 1]) (.const 3))
  (.seq (.store (vv gqD) (vv gqN))
  (.seq (.call (some (some (.local, gqX), none)) fRgw [vv gqC, vv gqH, vv gqD, .const 0, vv gqN, vv gqTg, vv gqLv, vv gqPs])
  (envBlkP C gqB gqD gqN gqX
  (.seq (.call (some (some (.local, gqO), none)) fConstRec
    [vv gqCv, .const 5, vv gqMi, vv gqRp, vv gqIk, vv gqB, .const 0, .const 0])
    (.return (vv gqO))))))))

section
variable {σ : Type}

theorem grq_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ grqLocals → (ctxEnv C ++ grqParams.zip vals).get x = none :=
  Knot.params_none C grqLocals grqParams vals (by decide) (by decide)

set_option maxHeartbeats 32000000 in
/-- **The generated recursor's record**: `.recInfo cv mI rP isK (sumRules cs rhss)`. -/
theorem grq_spec (C : Ctx) (hok : CtxOK C)
    (hcp : C.code.lookup fCpy = some (cpParams.map (fun p => (p, ShapeHOL.one)), cpyBody, .one))
    (hcr : C.code.lookup fRgw = some (rgwParams.map (fun p => (p, ShapeHOL.one)), rgwBody C, .one))
    (hcw : C.code.lookup fConstRec = some (cwParams.map (fun p => (p, ShapeHOL.one)), cwBody C, .one))
    (cv : IConstantVal) (ocv : Nat) (hcv : CVRep C C.H ocv cv) (hlps : cv.levelParams.length < 2 ^ 60)
    (mI rP : Nat) (hmI : mI < 2 ^ 63) (hrP : rP < 2 ^ 63) (isK : Bool)
    (cs : List (IConstantVal × Nat)) (rhss : List EIdx) (oc orh : Nat) (hcs : CtorsRep C C.H oc cs)
    (hrh : BlkAt C.H orh (rhss.map Enc.idxW)) (hlen : rhss.length = cs.length)
    (f : IRecRuleFire) (tg lvw psw : BitVec 64) (hfw : FireW C.EB C.EH tg lvw psw f) (s : AState) :
    SpecR (σ := σ) (Pre C s (grqParams.zip [cellA C ocv, BitVec.ofNat 64 mI, BitVec.ofNat 64 rP, boolW isK,
      cellA C oc, cellA C orh, BitVec.ofNat 64 cs.length, tg, lvw, psw])) (grqBody C) s (pure ())
      (PostRQ C (.recInfo cv mI rP isK ((sumRules cs rhss).map (fun r => { r with fire := f }))) s) := by
  refine specR_prologue (postRQ_locals _ _ _) (grq_none _ _) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : C.H.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  have hcsl := ctorsRep_len hcs
  refine specR_guardI gqN cs.length 58 (by decide) (by simp +decide [Env.get, grqParams, ctxEnv]) (by omega)
    (fun hn58 => ?_)
  -- the value-heap block of rule pointers
  refine specR_allocI (C := C) gqD _ (cs.length + 1) (by omega) (by decide) (fun v => ?_)
    (fun H2 ws hp2 hws hroom => ?_)
  · simp +decide [sev, Env.get, grqParams, ctxEnv]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hp2' : C.H <+: H2 := hp2
  change SpecR (Inv (ctxH C (H2 ++ ws)) _ _ _ _) _ _ _ _
  have hq0 : H2.length < (ctxH C (H2 ++ ws)).H.length := by show H2.length < (H2 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok (H2 ++ ws)) (vv gqD) (vv gqN) H2.length hq0
    (BitVec.ofNat 64 cs.length) (by simp +decide [Env.get] <;> rfl) (by simp +decide [Env.get, grqParams, ctxEnv]) ?_
  change SpecR (Inv (ctxH C ((H2 ++ ws).set H2.length (BitVec.ofNat 64 cs.length))) _ _ _ _) _ _ _ _
  generalize hB : (H2 ++ ws).set H2.length (BitVec.ofNat 64 cs.length) = B
  have hBlen : B.length = H2.length + (cs.length + 1) := by rw [← hB]; simp [hws]
  have hB0 : B[H2.length]? = some (BitVec.ofNat 64 cs.length) := by
    rw [← hB, List.getElem?_set_self (by simp; omega)]
  have hpB : H2 <+: B := by
    refine prefix_of_get? (by omega) (fun j hj => ?_)
    rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_append_left hj]
  let Hc := B.take (H2.length + 1)
  have hpc : H2 <+: Hc := by
    refine prefix_of_get? (by simp [Hc]; omega) (fun j hj => ?_)
    simp only [Hc]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
    exact get_prefix (List.getElem?_eq_getElem hj) hpB
  have hHc0 : Hc[H2.length]? = some (BitVec.ofNat 64 cs.length) := by
    simp only [Hc]; rw [List.getElem?_take_of_lt (by omega)]; exact hB0
  -- the rules
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
  refine specR_callNC (C := ctxE (ctxH C B) C.EH) gqX fRgw rgwParams
    [vv gqC, vv gqH, vv gqD, .const 0, vv gqN, vv gqTg, vv gqLv, vv gqPs] (rgwBody C)
    [cellA C oc, cellA C orh, cellA C H2.length, BitVec.ofNat 64 0, BitVec.ofNat 64 cs.length, tg, lvw, psw]
    (by decide) rfl (by decide) hcr
    ⟨by simp +decide [sev, Env.get, grqParams, ctxEnv], by simp +decide [sev, Env.get, grqParams, ctxEnv],
      by simp +decide [sev, Env.get] <;> rfl, rfl, by simp +decide [sev, Env.get, grqParams, ctxEnv],
      by simp +decide [sev, Env.get, grqParams, ctxEnv], by simp +decide [sev, Env.get, grqParams, ctxEnv],
      by simp +decide [sev, Env.get, grqParams, ctxEnv], trivial⟩
    (fun a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧ PostRG C Hc C.EH H2.length cs rhss f 0 a w s' st)
    (fun a w s' C' => s' = s ∧ ∃ H3 EH2, C' = ctxE (ctxH C H3) EH2 ∧ Hc <+: H3 ∧ C.EH <+: EH2 ∧
      ∀ j (hj : j < cs.length) (hj' : j < rhss.length), 0 ≤ j → ∃ q, H3[H2.length + 1 + j]? = some (ecell C q) ∧
        RuleE C.EB EH2 q { ctor := cs[j].1.name, nfields := cs[j].2, fire := f, rhs := rhss[j] })
    (fun a w s' st ⟨hr, H3, EH2, h1, h2, h3, h4⟩ =>
      ⟨_, ⟨pure_run_unit _ _ _ hr, H3, EH2, rfl, h1, h2, h4⟩, h3⟩)
    (fun u hu _ hlk => specR_run (fun w' hw' => by
      subst hw'
      exact rgw_spec C hok hcr cs rhss oc orh H2.length C.H hcs hrh hlen hn58 f tg lvw psw _ 0 B Hc C.EH s rfl (Nat.zero_le _)
        (hp2'.trans hpc) (by simp [Hc]) (List.take_prefix _ _) (by omega) (List.prefix_refl _) hfw _
        (pre_of_lookups hu rgwParams _ rfl hlk)))
    (fun _ w4 s2 C2 ⟨hs2, H3, EH2, eC2, hp3, hpe2, hrs3⟩ => ?_)
  subst eC2; subst s2
  have hrsl : ((sumRules cs rhss).map (fun r => { r with fire := f })).length = cs.length := by
    rw [List.length_map]; exact sumRules_length cs rhss hlen
  -- the pointer block, copied
  let xs : List (BitVec 64) := (List.range cs.length).map (fun j => (H3[H2.length + 1 + j]?).getD 0)
  have hxsl : xs.length = cs.length := by simp [xs]
  have hxs : ∀ j (hj : j < xs.length), ∃ q, xs[j] = ecell C q ∧
      RuleE C.EB EH2 q (((sumRules cs rhss).map (fun r => { r with fire := f }))[j]'(by omega)) := by
    intro j hj
    obtain ⟨q, hq, hre⟩ := hrs3 j (by omega) (by omega) (Nat.zero_le _)
    refine ⟨q, by simp [xs, hq], ?_⟩
    rw [sumRules_fire_getElem cs rhss hlen f j (by omega)]; exact hre
  have hbx : BlkAt H3 H2.length xs := by
    refine ⟨by rw [hxsl]; exact get_prefix hHc0 hp3, fun j hj => ?_⟩
    obtain ⟨q, hq, -⟩ := hrs3 j (by omega) (by omega) (Nat.zero_le _)
    simp [xs, hq]
  have hok3 : CtxOK (ctxE (ctxH C H3) EH2) := ctxOK_E (ctxOK_H hok H3) hpe2
  refine specR_envBlkI hok3 hcp gqB gqD gqN gqX H2.length xs hbx (by omega) (by decide) (by decide)
    (by decide) (by decide) (by simp +decide [Env.get] <;> rfl) (by simp +decide [Env.get, grqParams, ctxEnv, hxsl])
    (fun EH3 w5 hpe3 hebx => ?_)
  -- the constant record
  have hok4 : CtxOK (ctxE (ctxH C H3) EH3) := ctxOK_E (ctxOK_H hok H3) (hpe2.trans hpe3)
  have hpH3 : C.H <+: H3 := (hp2'.trans hpc).trans hp3
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
  refine specR_callNC (C := ctxE (ctxH C H3) EH3) gqO fConstRec cwParams
    [vv gqCv, .const 5, vv gqMi, vv gqRp, vv gqIk, vv gqB, .const 0, .const 0] (cwBody C)
    [cellA C ocv, 5, BitVec.ofNat 64 mI, BitVec.ofNat 64 rP, boolW isK, ecell C EH2.length, 0, 0]
    (by decide) rfl (by decide) hcw
    ⟨by simp +decide [sev, Env.get, grqParams, ctxEnv], rfl, by simp +decide [sev, Env.get, grqParams, ctxEnv],
      by simp +decide [sev, Env.get, grqParams, ctxEnv],
      by simp +decide [sev, Env.get, grqParams, ctxEnv], by simp +decide [sev, Env.get] <;> rfl, rfl, rfl, trivial⟩
    (fun a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧
      PostCW (ctxE (ctxH C H3) EH3) cv 5 [BitVec.ofNat 64 mI, BitVec.ofNat 64 rP, boolW isK,
        ecell C EH2.length, 0, 0] s a w s' st)
    (fun a w s' C' => s' = s ∧ ∃ EH4 o, C' = ctxE (ctxH C H3) EH4 ∧ EH3 <+: EH4 ∧ EH3.length ≤ o ∧ w = ecell C o ∧
      CVE C.EB EH4 (o + 1) cv ∧ EH4[o]? = some 5 ∧
      (∀ j (hj : j < 6), EH4[o + 4 + j]? = some ([BitVec.ofNat 64 mI, BitVec.ofNat 64 rP, boolW isK,
        ecell C EH2.length, 0, 0] : List (BitVec 64))[j]))
    (fun a w s' st ⟨hr, h0, EH4, o, h1, h2, h3, h4, h5, h6, h7⟩ =>
      ⟨_, ⟨pure_run_unit _ _ _ hr, EH4, o, rfl, h1, h2, h3, h4, h5, fun j hj => h6 j (by simpa using hj)⟩,
        by rw [pure_run_unit _ _ _ hr]; exact h7⟩)
    (fun u hu _ hlk => specR_run (fun w' hw' => by
      subst hw'
      exact cw_spec (ctxE (ctxH C H3) EH3) hok4 hcp cv ocv (cvRep_mono hpH3 hcv) hlps 5 _ _ _ _ _ _ s _
        (pre_of_lookups hu cwParams _ rfl hlk)))
    (fun _ w6 s3 C3 ⟨hs3, EH4, o, eC3, hpe4, hol, hw6, hcve, htg, hfs⟩ => ?_)
  subst eC3 hw6; subst s3
  have hpeA : C.EH <+: EH4 := (hpe2.trans hpe3).trans hpe4
  have hl2 := hpe2.length_le
  have hl3 := hpe3.length_le
  have hol' : EH3.length ≤ o := hol
  have hl2' : C.EH.length ≤ EH2.length := hl2
  have hl3' : EH2.length ≤ EH3.length := hl3
  exact specR_returnI _ _ (by simp +decide [Env.get] <;> rfl)
    (fun t ht => ⟨rfl, H3, EH4, o, hpH3, hpeA, by omega, rfl,
      ⟨hcve, htg, ⟨by simpa using hfs 0 (by decide), hmI⟩, ⟨by simpa using hfs 1 (by decide), hrP⟩,
        by simpa using hfs 2 (by decide),
        ⟨ecell C EH2.length, by simpa using hfs 3 (by decide), EH2.length, rfl,
          by
            have h0 : EH4[EH2.length]? = some (BitVec.ofNat 64 xs.length) := (eblk_mono hebx hpe4).1
            simpa [hxsl, hrsl] using h0,
          fun i hi => by
            obtain ⟨q, hq, hre⟩ := hxs i (by omega)
            refine ⟨q, ?_, ruleE_mono' (hpe3.trans hpe4) hre⟩
            have this : EH4[EH2.length + 1 + i]? = some xs[i] := (eblk_mono hebx hpe4).2 i (by omega)
            rw [this, hq]; rfl⟩⟩,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## The pushes, the checks, the pops -/

/-- The checked family's records when every major is a member. -/
def recInfosL (p : BlockShape) : Nat → List (IConstantVal × TargetMajor × List EIdx) → List IConstantInfo
  | _, [] => []
  | m, (cv, M, rhss) :: rest => .recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) (recKExpected p M)
      (sumRules M.ctors rhss) :: recInfosL p (m + 1) rest

theorem consBlockRecsTemp_fst : ∀ (cs : List IConstantInfo) (fe : IFEnv) (prevs prevs' : List (NIdx × Option IConstantInfo)),
    (consBlockRecsTemp cs fe prevs).1 = (consBlockRecsTemp cs fe prevs').1
  | [], _, _, _ => rfl
  | ci :: rest, fe, prevs, prevs' => by
    simp only [consBlockRecsTemp]
    exact consBlockRecsTemp_fst rest _ _ _

/-- The checks from recursor `i` on: the pushes left, the flush, the stream's recursors. -/
def gpsM (mode : ConLeche.CheckMode) (p : BlockShape) (out : List (IConstantVal × TargetMajor × List EIdx))
    (i : Nat) (fe : IFEnv) : AM (List IConstantInfo) := do
  let infos ← blockRecInfosTF p i (out.drop i)
  flushCaches
  streamRecsCheck mode (consBlockRecsTemp infos fe []).1 p.recs out
  pure infos

/-- Recursor `i`'s generated record at the firing mode `f`. -/
def gpsCi (p : BlockShape) (out : List (IConstantVal × TargetMajor × List EIdx)) (i : Nat) (hi : i < out.length)
    (f : IRecRuleFire) : IConstantInfo :=
  .recInfo out[i].1 (p.majorIdxAt i) (p.rulePrefixAt i) (recKExpected p out[i].2.1)
    ((sumRules out[i].2.1.ctors out[i].2.2).map (fun r => { r with fire := f }))

theorem gpsM_succ (mode : ConLeche.CheckMode) (p : BlockShape) (out : List (IConstantVal × TargetMajor × List EIdx))
    (i : Nat) (fe : IFEnv) (hi : i < out.length) :
    gpsM mode p out i fe = generatedFire out[i].2.1 (p.rulePrefixAt i) >>= fun f =>
      gpsM mode p out (i + 1) (fe.push (gpsCi p out i hi f)) >>= fun infos => pure (gpsCi p out i hi f :: infos) := by
  unfold gpsM
  rw [List.drop_eq_getElem_cons hi]
  simp only [blockRecInfosTF, generatedRules_eq, bind_assoc, pure_bind]
  congr 1; funext f; congr 1; funext infos
  simp only [consBlockRecsTemp, gpsCi]
  rw [consBlockRecsTemp_fst _ _ _ []]

theorem gpsM_end (mode : ConLeche.CheckMode) (p : BlockShape) (out : List (IConstantVal × TargetMajor × List EIdx))
    (fe : IFEnv) : gpsM mode p out out.length fe =
      (do flushCaches; streamRecsCheck mode fe p.recs out; pure ([] : List IConstantInfo)) := by
  unfold gpsM; rw [List.drop_length]; simp only [blockRecInfosTF, pure_bind]; rfl

theorem enlist_eq {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} (hH : H.length ≤ C.HN) {w : BitVec 64}
    {xs ys : List NIdx} (hx : ENList C.HB H w xs) (hy : ENList C.HB H w ys) : xs = ys := by
  obtain ⟨ox, hox, hbx⟩ := enlist_cell hx
  obtain ⟨oy, hoy, hby⟩ := enlist_cell hy
  have hlay := hok.heapLay
  have hoxl : ox < H.length := (List.getElem?_eq_some_iff.mp hbx.1).1
  have hoyl : oy < H.length := (List.getElem?_eq_some_iff.mp hby.1).1
  have e1 : ox = oy := cellA_inj' C hok (by omega) (by omega) (hox.symm.trans hoy)
  subst e1
  have hxl := blkAt_len_le (show BlkAt H ox (xs.map Enc.idxW) from hbx)
  have hyl := blkAt_len_le (show BlkAt H ox (ys.map Enc.idxW) from hby)
  simp only [List.length_map] at hxl hyl
  exact Enc.map_inj (fun a b h => Enc.idxW_inj h) _ _ (eblk_unique hbx hby (by simp; omega) (by simp; omega))

def gsOr := ofString "gs_or"
def gsOo := ofString "gs_oo"
def gsI := ofString "gs_i"
def gsN := ofString "gs_n"
def gsRr := ofString "gs_rr"
def gsT := ofString "gs_t"
def gsOrh := ofString "gs_orh"
def gsOcv := ofString "gs_ocv"
def gsOm := ofString "gs_om"
def gsOc := ofString "gs_oc"
def gsNc := ofString "gs_nc"
def gsNh := ofString "gs_nh"
def gsTy := ofString "gs_ty"
def gsCr := ofString "gs_cr"
def gsLg := ofString "gs_lg"
def gsLr := ofString "gs_lr"
def gsNm := ofString "gs_nm"
def gsY := ofString "gs_y"
def gsRp := ofString "gs_rp"
def gsMi := ofString "gs_mi"
def gsIk := ofString "gs_ik"
def gsX := ofString "gs_x"
def gsRi := ofString "gs_ri"
def gsFl := ofString "gs_fl"
def gsR := ofString "gs_r"
def fGps := ofString "streamRecsPushed"
def gsFw := ofString "gs_fw"
def gsTg := ofString "gs_tg"
def gsFl2 := ofString "gs_fl2"
def gsFp := ofString "gs_fp"

def gpsParams : List MlS := [gsOr, gsOo, gsI, gsN]
def gpsLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, gsRr, gsT, gsOrh, gsOcv, gsOm, gsOc, gsNc, gsNh, gsTy,
  gsCr, gsLg, gsLr, gsNm, gsY, gsRp, gsMi, gsIk, gsX, gsRi, gsFl, gsR, lJ0, gsFw, gsTg, gsFl2, gsFp]

/-- Recursor `i`'s generated record pushed, the rest recursively, the push undone. -/
def gpsStep (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local gsRr (.load .one (.op .add [vv gsOr, .op .add [.panop .mul [vv gsI, .const 8], .const 8]])))
  (.seq (.assign .local gsT (.load .one (.op .add [vv gsOo, .op .add [.panop .mul [vv gsI, .const 8], .const 8]])))
  (.seq (.assign .local gsOrh (.load .one (vv gsT)))
  (.seq (.assign .local gsOcv (.load .one (.op .add [vv gsT, .const 8])))
  (.seq (.assign .local gsOm (.load .one (.op .add [vv gsT, .const 16])))
  (.seq (.assign .local gsOc (.load .one (.op .add [vv gsOm, .const 8])))
  (.seq (.assign .local gsNc (.load .one (vv gsOc)))
  (.seq (.assign .local gsNh (.load .one (vv gsOrh)))
  (.ite (.cmp .notEqual (vv gsNh) (vv gsNc)) hang
  (.seq (.assign .local gsTy (.load .one (.op .add [vv gsOcv, .const 16])))
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv gsTy)) (.seq eViewP
  (.seq (.assign .local gsCr (.load .one (vv gsRr)))
  (.seq (.assign .local gsLg (.load .one (.op .add [vv gsOcv, .const 8])))
  (.seq (.assign .local gsLr (.load .one (.op .add [vv gsCr, .const 8])))
  (.ite (.cmp .notEqual (vv gsLg) (vv gsLr)) hang
  (.seq (.assign .local gsNm (.load .one (vv gsOcv)))
  (envFindP C gsY (vv gsNm)
  (.ite (.cmp .notEqual (vv gsY) (.const 0)) hang
  (.seq (.assign .local gsRp (.load .one (.op .add [vv gsRr, .const 8])))
  (.seq (.assign .local gsMi (.load .one (.op .add [vv gsRr, .const 16])))
  (.seq (.assign .local gsIk (.load .one (.op .add [vv gsRr, .const 40])))
  (.seq (.call (some (some (.local, gsFw), none)) fGfw [vv gsOm, vv gsRp])
  (.seq (.assign .local gsTg (.load .one (vv gsFw)))
  (.seq (.assign .local gsFl2 (.load .one (.op .add [vv gsFw, .const 8])))
  (.seq (.assign .local gsFp (.load .one (.op .add [vv gsFw, .const 16])))
  (.seq (.call (some (some (.local, gsX), none)) fGrq
      [vv gsOcv, vv gsMi, vv gsRp, vv gsIk, vv gsOc, vv gsOrh, vv gsNc, vv gsTg, vv gsFl2, vv gsFp])
  (idxInsP C (vv gsNm) (vv gsX) gsRi
  (.seq (.call (some (some (.local, gsFl), none)) fFlags [])
  (.seq (.call (some (some (.local, gsR), none)) fGps
      [vv gsOr, vv gsOo, .op .add [vv gsI, .const 1], vv gsN])
  (undoCode (C.mg .env) (vv gsNm)
  (.seq (.call (some (some (.local, gsFl), none)) fFlags [])
  (.return (.const 0))))))))))))))))))))))))))))))))))

def gpsBody (C : Ctx) : ProgHOL 64 := prologue gpsLocals
  (.ite (.cmp .lower (vv gsI) (vv gsN))
    (gpsStep C)
    (flushCode C (flushRegions false)
    (.seq (.call (some (some (.local, gsR), none)) fSqr [vv gsOr, vv gsOo, .const 0, vv gsN])
    (.return (.const 0)))))

structure GPSCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  csc : CSCCodes C
  rgw : C.code.lookup fRgw = some (rgwParams.map (fun p => (p, ShapeHOL.one)), rgwBody C, .one)
  grq : C.code.lookup fGrq = some (grqParams.map (fun p => (p, ShapeHOL.one)), grqBody C, .one)
  gfw : GFWCodes C
  sqr : SQRCodes mode C
  self : C.code.lookup fGps = some (gpsParams.map (fun p => (p, ShapeHOL.one)), gpsBody C, .one)

section
variable {σ : Type}

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
    ∀ i (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]
  | _, _, .nil, _, h1, _ => absurd h1 (by simp)
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ t, i + 1, h1, h2 => forall₂_getElem t i (by simpa using h1) (by simpa using h2)

theorem gps_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ gpsLocals → (ctxEnv C ++ gpsParams.zip vals).get x = none :=
  Knot.params_none C gpsLocals gpsParams vals (by decide) (by decide)

/-- Back at the entry environment (heaps grown, the constant map answering alike). -/
def PostGS {α : Type} (C : Ctx) (_ : α) (_ : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ EH envM H, C.EH <+: EH ∧ C.H <+: H ∧ (∀ n : NIdx, envM[n]? = C.envM[n]?) ∧
    CtxOK (ctxNew C C.fe EH envM H) ∧ SR (ctxNew C C.fe EH envM H) s' st

theorem postGS_locals {α : Type} (C : Ctx) : ∀ (a : α) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostGS C a w s' st → PostGS C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨EH, envM, H, h1, h2, h3, h4, h5⟩ => ⟨EH, envM, H, h1, h2, h3, h4, sr_of_eq h5 rfl rfl rfl rfl⟩

set_option maxHeartbeats 64000000 in
/-- **The pushes from recursor `i` on, the stream's checks, the pops** (`gpsM`), the context's environment the one
with the generated recursors `0 … i-1` pushed. -/
theorem gps_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions)
    (p : BlockShape) (out : List (IConstantVal × TargetMajor × List EIdx)) (orr oo : Nat)
    (hlen : p.recs.length = out.length) (hout : ∀ t ∈ out, OutOK t)
    (hisK : List.Forall₂ (fun rc t => rc.isK = recKExpected p t.2.1) p.recs out)
    (hrl : ∀ rc ∈ p.recs, rc.rules.length < 2 ^ 58) (hlr : ∀ rc ∈ p.recs, rc.cvR.levelParams.length < 2 ^ 59) :
    ∀ f i (C : Ctx) (s : AState), out.length - i = f → i ≤ out.length → CtxOK C → C.side = false →
      C.saved = none → GPSCodes mode C → TblGate C.fe → FlagsOK C.fe → LitsPinned C.fe C.pins →
      (∀ rc ∈ p.recs, ∃ ks : List ConLeche.Name, ∃ _ : ks.length = rc.cvR.levelParams.length,
        ∀ j (hj : j < rc.cvR.levelParams.length), denoteN C.St.ns rc.cvR.levelParams[j] = some (ks[j]'(by omega))) →
      PtrsRep C C.H orr (RecRep C C.H) p.recs → PRep C C.H oo (fun H o t => RRRep C H o t) out →
      SpecR (σ := σ) (Pre C s (gpsParams.zip [cellA C orr, cellA C oo, BitVec.ofNat 64 i,
        BitVec.ofNat 64 out.length])) (gpsBody C) s (gpsM mode p out i C.fe) (PostGS C) := by
  intro f
  induction f with
  | zero =>
    intro i C s hf hi hok hs hpl hc hg hF hL hks hR hO
    have hin : i = out.length := by omega
    subst hin
    refine specR_prologue (postGS_locals _) (gps_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : C.H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hol : out.length < 2 ^ 61 := by
      rw [← hlen]
      rcases Nat.eq_zero_or_pos p.recs.length with h0 | hpos
      · omega
      · obtain ⟨o', h1, -⟩ := hR.2 (p.recs.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp h1).1; omega
    have hlw := nd_lt_iff out.length out.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, gpsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [gpsM_end]
    refine specR_flushTopI hok hpl false flushCaches rfl (by decide) ?_
    refine specR_congr (m' := streamRecsCheck mode C.fe p.recs out >>= fun _ => (pure [] : AM (List IConstantInfo))) rfl ?_
    refine specR_callNIH (C := C) gsR fSqr sqrParams [vv gsOr, vv gsOo, .const 0, vv gsN] sqrBody
      [cellA C orr, cellA C oo, BitVec.ofNat 64 0, BitVec.ofNat 64 p.recs.length] (by decide) rfl (by decide) hc.sqr.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv], rfl,
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv, hlen], trivial⟩
      (Decl.PostU C) (fun _ _ _ _ => True)
      (fun a w s' st ⟨H', hp', hsr⟩ => ⟨H', hp', trivial, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu sqrParams _ rfl hlk)
        (by
          have h := sqr_spec (σ := σ) mode ra C hok hs hc.sqr p.recs orr hR out oo hO hlen hout hrl hlr hks _ 0 C.H
            (flushedS false s) rfl (Nat.zero_le _) (List.prefix_refl _)
          simp only [List.drop_zero] at h
          exact h))
      (fun _ w s1 H1 hp1 _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨C.EH, C.envM, H1, List.prefix_refl _, hp1,
      fun _ => rfl, ctxOK_H hok H1, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i C s hf hi hok hs hpl hc hg hF hL hks hR hO
    have hio : i < out.length := by omega
    have hir : i < p.recs.length := by omega
    refine specR_prologue (postGS_locals _) (gps_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : C.H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hol : out.length < 2 ^ 61 := by
      rw [← hlen]
      obtain ⟨o', h1, -⟩ := hR.2 (p.recs.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
    have hlw := nd_lt_iff i out.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, gpsParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hio])
      (fun _ => ?_) (fun h => absurd h (by decide))
    unfold gpsStep
    rw [gpsM_succ mode p out i C.fe hio]
    obtain ⟨ori, hori, hrr⟩ := hR.2 i hir
    obtain ⟨os, hosl, hosb, hosr⟩ := id hO
    have hio' : i < os.length := by omega
    have hot : C.H[oo + 1 + i]? = some (cellA C os[i]) := by
      have := hosb.2 i (by simp; omega); simpa [List.getElem_map] using this
    obtain ⟨orh, ocv, omj, horh, hrh, hocv, hcv, hom2, htm⟩ := hosr i hio hio'
    obtain ⟨oa, -, -, -, -, -, -, ⟨oc, hoc, hcr⟩, -, -⟩ := id htm
    obtain ⟨⟨ocr, hocr, hcvr⟩, hrp, hmi, -, -, hik⟩ := id hrr
    refine UD.specR_heapLoadI' (C := C) gsRr _ (orr + 1 + i) _ hori (by decide)
      (by simp +decide [sev, Env.get, gpsParams, ctxEnv]; exact cellA_mulIdx C orr i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) gsT _ (oo + 1 + i) _ hot (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, gpsParams, ctxEnv]; exact cellA_mulIdx C oo i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) gsOrh (vv gsT) os[i] _ horh (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := C) gsOcv _ (os[i] + 1) _ hocv (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C os[i]) ?_
    refine UD.specR_heapLoadI' (C := C) gsOm _ (os[i] + 2) _ hom2 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C os[i] 2) ?_
    refine UD.specR_heapLoadI' (C := C) gsOc _ (omj + 1) _ hoc (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C omj) ?_
    refine UD.specR_heapLoadI' (C := C) gsNc (vv gsOc) oc _ hcr.1 (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    have hnh : C.H[orh]? = some (BitVec.ofNat 64 out[i].2.2.length) := by simpa using hrh.1
    refine UD.specR_heapLoadI' (C := C) gsNh (vv gsOrh) orh _ hnh (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    have hcl2 := ctorsRep_len hcr
    have hrhb : out[i].2.2.length < 2 ^ 61 := by
      have := blkAt_len_le hrh; simp at this; omega
    by_cases hlen1 : out[i].2.2.length = out[i].2.1.ctors.length
    swap
    · refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        intro h; apply hlen1
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact this) (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlen1])
      (fun h => absurd rfl h) (fun _ => ?_)
    -- the generated type denotes
    refine UD.specR_heapLoadI' (C := C) gsTy _ (ocv + 2) _ hcv.2.2 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ocv 2) ?_
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv gsTy) (Enc.idxW out[i].1.type) (by decide) (by simp +decide [Env.get_cons]) ?_
    refine Big.specR_viewP (C := C) out[i].1.type (by simp) (by simp +decide [Env.get] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, ctxEnv] <;> rfl) (by decide) (fun v P hv _ _ => ?_)
    refine Big.specR_dropM ?_
    refine specR_atEntry fun tv htv => ?_
    have htyD : (denoteE s.store out[i].1.type).isSome = true := denoteE_total' htv.sr.twf (by rw [hv]; rfl)
    -- the level parameters are the record's
    obtain ⟨wg, hwg, hlg⟩ := hcv.2.1
    obtain ⟨wlr, hwlr, hllr⟩ := hcvr.2.1
    refine UD.specR_heapLoadI' (C := C) gsCr (vv gsRr) ori _ hocr (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := C) gsLg _ (ocv + 1) _ hwg (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ocv) ?_
    refine UD.specR_heapLoadI' (C := C) gsLr _ (ocr + 1) _ hwlr (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ocr) ?_
    by_cases hw : wg = wlr
    swap
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw)
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hw])
      (fun h => absurd rfl h) (fun _ => ?_)
    subst hw
    have hlpsE : out[i].1.levelParams = p.recs[i].cvR.levelParams := enlist_eq hok hHN' hlg hllr
    obtain ⟨ks, hkl, hksi⟩ := hks p.recs[i] (List.getElem_mem hir)
    have hlri := hlr p.recs[i] (List.getElem_mem hir)
    have hdi : CVDen out[i].1 s.store := by
      refine ⟨fun n hn => ?_, htyD, by rw [hlpsE]; omega⟩
      rw [hlpsE] at hn
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hn
      rw [denoteN_ext (hksi j hj) htv.sr.floor]; rfl
    -- the name must be new
    refine UD.specR_heapLoadI' (C := C) gsNm (vv gsOcv) ocv _ hcv.1 (by decide)
      (by simp +decide [sev, Env.get_cons] <;> rfl) ?_
    refine specR_envFindI hok hc.csc.k.g hc.csc.k.p gsY (vv gsNm) out[i].1.name (by decide)
      (by simp +decide [sev, Env.get_cons]) (by simp +decide [Env.get_cons, Env.get, gpsParams, ctxEnv]) ?_
    have hrel := find_rel hok out[i].1.name
    revert hrel
    rcases hfn : C.fe.find? out[i].1.name with _ | ci0
    swap
    · intro ⟨o', hm, hci⟩
      rw [hm]
      refine specR_atEntry fun t ht => ?_
      have hoE : o' < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
      exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    intro hrel
    simp only at hrel
    rw [hrel]
    refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    -- recursor `i`'s generated record
    refine UD.specR_heapLoadI' (C := C) gsRp _ (ori + 1) _ hrp.1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, gpsParams, ctxEnv]; exact cellA_add8 C ori) ?_
    refine UD.specR_heapLoadI' (C := C) gsMi _ (ori + 2) _ hmi.1 (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, gpsParams, ctxEnv]; exact cellA_add_ofNat C ori 2) ?_
    refine UD.specR_heapLoadI' (C := C) gsIk _ (ori + 5) _ hik (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, gpsParams, ctxEnv]; exact cellA_add_ofNat C ori 5) ?_
    have hmaj : p.majorIdxAt i = p.recs[i].mI := by simp [BlockShape.majorIdxAt, List.getElem?_eq_getElem hir]
    have hrpe : p.rulePrefixAt i = p.recs[i].rP := by simp [BlockShape.rulePrefixAt, List.getElem?_eq_getElem hir]
    have hKi : p.recs[i].isK = recKExpected p out[i].2.1 := forall₂_getElem hisK i hir hio
    rw [hrpe]
    -- the firing words at the major
    refine specR_callNC (C := C) (D := ctxLocals ++ gpsLocals) gsFw fGfw gfwParams [vv gsOm, vv gsRp] (gfwBody C)
      [cellA C omj, BitVec.ofNat 64 p.recs[i].rP] (by decide) rfl (by decide) hc.gfw.self
      ⟨by simp +decide [sev, Env.get_cons] <;> rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (fun f w s' st => PostGF C f w s' st ∧ Ext s.store s'.store)
      (fun f w s' C' => ∃ H1 EH1 o tg lvw psw, C' = ctxE (ctxH C H1) EH1 ∧ C.H <+: H1 ∧ C.EH <+: EH1 ∧
        w = cellA C o ∧ H1[o]? = some tg ∧ H1[o + 1]? = some lvw ∧ H1[o + 2]? = some psw ∧
        FireW C.EB EH1 tg lvw psw f ∧ FireDenL f s'.store ∧ Ext s.store s'.store)
      (fun f w s' st ⟨⟨H1, EH1, o, tg, lvw, psw, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hx⟩ =>
        ⟨_, ⟨H1, EH1, o, tg, lvw, psw, rfl, h1, h2, h3, h4, h5, h6, h7, h9, hx⟩, h8⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu gfwParams _ rfl hlk)
        (gfw_spec ra C hok hc.gfw out[i].2.1 omj htm p.recs[i].rP hrp.2 s))
      (fun f w s1 C1 ⟨H1, EH1, ofw, tg, lvw, psw, eC1, hp1, hpe1, hw1, htg, hlv, hps, hfw, hfd, hx1⟩ => ?_)
    subst eC1 hw1
    have hok1 : CtxOK (ctxE (ctxH C H1) EH1) := ctxOK_E (ctxOK_H hok H1) hpe1
    refine UD.specR_heapLoadI' (C := ctxE (ctxH C H1) EH1) gsTg (vv gsFw) ofw _ htg (by decide)
      (by simp [sev, Env.get_cons] <;> rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxE (ctxH C H1) EH1) gsFl2 _ (ofw + 1) _ hlv (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ofw) ?_
    refine UD.specR_heapLoadI' (C := ctxE (ctxH C H1) EH1) gsFp _ (ofw + 2) _ hps (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C ofw 2) ?_
    have hdi1 : CVDen out[i].1 s1.store := cvDen_ext hdi hx1
    set ci : IConstantInfo := gpsCi p out i hio f with hci
    have hcin : ci.name = out[i].1.name := rfl
    have hciE : (IConstantInfo.recInfo out[i].1 p.recs[i].mI p.recs[i].rP p.recs[i].isK
        ((sumRules out[i].2.1.ctors out[i].2.2).map (fun r => { r with fire := f }))) = ci := by
      rw [hci, gpsCi, hmaj, hrpe, hKi]
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => _) (by rw [pure_bind]) ?_
    refine specR_callNC (C := ctxE (ctxH C H1) EH1) (D := ctxLocals ++ gpsLocals) gsX fGrq grqParams
      [vv gsOcv, vv gsMi, vv gsRp, vv gsIk, vv gsOc, vv gsOrh, vv gsNc, vv gsTg, vv gsFl2, vv gsFp] (grqBody C)
      [cellA C ocv, BitVec.ofNat 64 p.recs[i].mI, BitVec.ofNat 64 p.recs[i].rP, boolW p.recs[i].isK, cellA C oc,
        cellA C orh, BitVec.ofNat 64 out[i].2.1.ctors.length, tg, lvw, psw]
      (by decide) rfl (by decide) hc.grq
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons],
        by simp +decide [sev, Env.get_cons], trivial⟩
      (PostRQ (ctxE (ctxH C H1) EH1) ci s1)
      (fun _ w s' C' => s' = s1 ∧ ∃ H' EH o, C' = ctxE (ctxH C H') EH ∧ C.H <+: H' ∧ C.EH <+: EH ∧ w = ecell C o ∧
        CIE C.EB EH o ci)
      (fun _ w s' st ⟨hs', H', EH, o, hpH, hpE, _, hw, hcie, hsr⟩ => by
        subst hs'; exact ⟨_, ⟨rfl, H', EH, o, rfl, hp1.trans hpH, hpe1.trans hpE, hw, hcie⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu grqParams _ rfl hlk)
        (by
          have h := grq_spec (σ := σ) (ctxE (ctxH C H1) EH1) hok1 (by ctx_tr hc.csc.cp) hc.rgw (by ctx_tr hc.csc.cw)
            out[i].1 ocv (cvRep_mono hp1 hcv) (by rw [hlpsE]; omega) p.recs[i].mI p.recs[i].rP hmi.2 hrp.2
            p.recs[i].isK out[i].2.1.ctors out[i].2.2 oc orh (ctorsRep_mono hp1 hcr) (blkAt_mono hrh hp1) hlen1
            f tg lvw psw hfw s1
          rw [hciE] at h
          exact h))
      (fun _ w s3 C3 ⟨hs3, H2, EH2, ox, eC, hpH2, hpE2, hw, hcie⟩ => ?_)
    subst eC hw s3
    have hok2 := ctxOK_H hok H2
    have hdn : NewDen ci s1.store := by
      refine ⟨hdi1.1, hdi1.2.1, hdi1.2.2, fun _ _ _ h => (by simp [hci, gpsCi] at h),
        fun _ _ h => (by simp [hci, gpsCi] at h)⟩
    have hnew : (ctxH C H2).fe.find? ci.name = none := hfn
    refine specR_idxInsIF (C := ctxH C H2) hok2 hc.csc.k.s hc.csc.k.i hg ci hnew EH2 ox hpE2 hdn
      (fun _ _ _ _ _ h rl hrl => by
        simp only [hci, gpsCi, IConstantInfo.recInfo.injEq] at h
        obtain ⟨-, -, -, -, rfl⟩ := h
        obtain ⟨r0, -, rfl⟩ := List.mem_map.mp hrl
        exact hfd)
      (vv gsNm) (vv gsX) gsRi (by decide)
      (by simp +decide [sev, Env.get_cons]; rfl) (by simp +decide [sev, Env.get_cons]; rfl)
      (by simp +decide [Env.get_cons, Env.get, gpsParams, ctxEnv]; rfl) (fun wr2 => ?_)
    have hokI := ctxOK_ins hok2 hpE2 hcie (pushOld_find C.fe ci) (pushOld_findTable hg ci hnew)
    have hfP : ∀ n, (C.fe.push ci).find? n = (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit)
        EH2 (C.envM.insert ci.name (ecell C ox))).fe.find? n := fun n => (IFEnv.setFlags_find? _ _ _ n).symm
    have htP : ∀ n, (C.fe.push ci).findTable? n = (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit
        C.fe.strLit) EH2 (C.envM.insert ci.name (ecell C ox))).fe.findTable? n := fun n => by
      show _ = ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit).findTable? n
      unfold IFEnv.findTable?; rw [IFEnv.setFlags_find?, IFEnv.setFlags_rawTable?]
    obtain ⟨hfn', hfs'⟩ := push_flags_found (C := ctxH C H2) hF hL ci ox EH2
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => _) (by rw [pure_bind]) ?_
    refine specR_callNC (C := ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH2
        (C.envM.insert ci.name (ecell C ox))) (D := ctxLocals ++ gpsLocals) gsFl fFlags [] [] Decl.flBody []
      (by decide) rfl (by decide) hc.csc.flags trivial
      (fun a w s1' st => PostFl (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH2
        (C.envM.insert ci.name (ecell C ox))) (C.fe.push ci) a w s1' st ∧ s1' = s1)
      (fun _ w s1' C' => s1' = s1 ∧ ∃ H6, C' = ctxFe (ctxH (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit
        C.fe.strLit) EH2 (C.envM.insert ci.name (ecell C ox))) H6) (C.fe.push ci) ∧ H2 <+: H6)
      (fun a w s1' st ⟨⟨H6, hp6, hsr⟩, hs'⟩ => ⟨_, ⟨hs', H6, rfl, hp6⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [] _ rfl hlk)
        (specR_pureState (fl_spec _ hokI (by ctx_tr hc.csc.natF) (by ctx_tr hc.csc.strF) (by ctx_tr hc.csc.k.g)
          (by ctx_tr hc.csc.k.p) s1 hfP htP hfn' hfs')))
      (fun _ w s5 C5 ⟨hs5, H6, eC, hp6⟩ => ?_)
    subst eC s5
    have hokF := ctxOK_fe (ctxOK_H hokI H6) (fe := C.fe.push ci) (fun n => hfP n) (fun n => htP n)
    have hpC6 : C.H <+: H6 := hpH2.trans hp6
    set C' := ctxFe (ctxH (ctxIns (ctxH C H2) ((C.fe.push ci).setFlags C.fe.natLit C.fe.strLit) EH2
        (C.envM.insert ci.name (ecell C ox))) H6) (C.fe.push ci) with hC'
    -- the rest, recursively
    refine specR_callNC (C := C') (D := ctxLocals ++ gpsLocals) gsR fGps gpsParams
      [vv gsOr, vv gsOo, .op .add [vv gsI, .const 1], vv gsN] (gpsBody C)
      [cellA C orr, cellA C oo, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 out.length]
      (by decide) rfl (by decide) hc.self
      ⟨by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv], trivial⟩
      (PostGS C')
      (fun _ w s1' C'' => ∃ EH3 envM3 H3, C'' = ctxNew C' C'.fe EH3 envM3 H3 ∧ C'.EH <+: EH3 ∧ C'.H <+: H3 ∧
        (∀ n : NIdx, envM3[n]? = C'.envM[n]?) ∧ CtxOK (ctxNew C' C'.fe EH3 envM3 H3))
      (fun _ w s1' st ⟨EH3, envM3, H3, h1, h2, h3, h4, h5⟩ => ⟨_, ⟨EH3, envM3, H3, rfl, h1, h2, h3, h4⟩, h5⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu gpsParams _ rfl hlk)
        (ih (i + 1) C' s1 (by omega) (by omega) hokF hs hpl (by ctx_tr hc) (TblGate.push hg ci) (hF.push ci)
          (by show LitsPinned (C.fe.push ci) C.pins; unfold LitsPinned; rw [IFEnv.push_base]; exact hL) hks
          (ptrsRep_mono hpC6 (fun _ _ => recRep_mono hpC6) hR)
          (pRep_mono hpC6 (fun _ _ => rrRep_mono hpC6) hO)))
      (fun _ w s8 C8 ⟨EH3, envM3, H3, eC, hpE3, hp3, hm3, hok3⟩ => ?_)
    subst eC
    have hp3' : H6 <+: H3 := hp3
    -- the push undone
    refine specR_atEntry fun t8 ht8 => ?_
    have hden8 : EnvDen (feMid C.fe ci) C.pins s8.store := by
      refine envDen_sub (fe := C.fe.push ci) (fun n ci' h => ?_) (fun n => by rw [feMid_findTable, push_findTable hg ci hfn])
        ht8.sr.envd
      rw [feMid_find] at h
      rw [IFEnv.find?_push]
      by_cases hb : (ci.name == n) = true
      · have : out[i].1.name = n := by simpa [hcin] using hb
        subst this; rw [hfn] at h; cases h
      · rw [if_neg hb]; exact h
    refine specR_envUndoI (C := ctxNew C' C'.fe EH3 envM3 H3) hok3 out[i].1.name (feMid C.fe ci) rfl hden8 (vv gsNm)
      (by simp +decide [sev, Env.get_cons, Env.get, Env.kill, gpsParams, ctxEnv]) (by decide) ?_
    have hm : ∀ n : NIdx, (envM3.erase out[i].1.name)[n]? = C.envM[n]? := by
      intro n
      rw [Std.HashMap.getElem?_erase, hm3 n, hC']
      by_cases h : out[i].1.name = n
      · subst h; simp [hrel]
      · simp only [ctxFe, ctxH, ctxIns, Std.HashMap.getElem?_insert]
        simp [hcin, h]
    have hEH : C.EH <+: EH3 := hpE2.trans hpE3
    have hokV : CtxOK (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)) :=
      ctxOK_insEq (ctxOK_H hok H3) hEH (feMid_find _ _) (feMid_findTable _ _) hm
    set fe2 := (feMid C.fe ci).setFlags C.fe.natLit C.fe.strLit with hfe2
    have hfV : ∀ n, fe2.find? n = (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)).fe.find? n :=
      fun n => IFEnv.setFlags_find? _ _ _ n
    have htV : ∀ n, fe2.findTable? n = (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)).fe.findTable? n :=
      fun n => by
        show (feMid C.fe ci |>.setFlags C.fe.natLit C.fe.strLit).findTable? n = (feMid C.fe ci).findTable? n
        unfold IFEnv.findTable?; rw [IFEnv.setFlags_find?, IFEnv.setFlags_rawTable?]
    have hnV : fe2.natLit = pinsFound (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)) natPins := by
      show C.fe.natLit = _
      rw [hF.nat, natLitStoredBy_pins hL]
      unfold pinsFound ctxIns
      simp only [feMid_find]; rfl
    have hsV : fe2.strLit = pinsFound (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)) strPins := by
      show C.fe.strLit = _
      rw [hF.str, strLitStoredBy_pins hL]
      unfold pinsFound ctxIns
      simp only [feMid_find]; rfl
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => _) (by rw [pure_bind]) ?_
    refine specR_callNC (C := ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name))
      (D := ctxLocals ++ gpsLocals) gsFl fFlags [] [] Decl.flBody []
      (by decide) rfl (by decide) hc.csc.flags trivial
      (fun a w s1' st => PostFl (ctxIns (ctxH C H3) (feMid C.fe ci) EH3 (envM3.erase out[i].1.name)) fe2 a w s1' st ∧ s1' = s8)
      (fun _ w s1' C' => s1' = s8 ∧ ∃ H9, C' = ctxFe (ctxH (ctxIns (ctxH C H3) (feMid C.fe ci) EH3
        (envM3.erase out[i].1.name)) H9) fe2 ∧ H3 <+: H9)
      (fun a w s1' st ⟨⟨H9, hp9, hsr⟩, hs'⟩ => ⟨_, ⟨hs', H9, rfl, hp9⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [] _ rfl hlk)
        (specR_pureState (fl_spec _ hokV (by ctx_tr hc.csc.natF) (by ctx_tr hc.csc.strF) (by ctx_tr hc.csc.k.g)
          (by ctx_tr hc.csc.k.p) s8 hfV htV hnV hsV)))
      (fun _ w s9 C9 ⟨hs9, H9, eC, hp9⟩ => ?_)
    subst eC s9
    have hp9' : H3 <+: H9 := hp9
    -- back at the entry environment
    refine specR_atEntry fun t9 ht9 => ?_
    have hfE : ∀ n, C.fe.find? n = fe2.find? n := fun n => (fe2_find C.fe ci n).symm
    have htE : ∀ n, C.fe.findTable? n = fe2.findTable? n := fun n => (fe2_findTable C.fe ci n).symm
    refine specR_feI (fe := C.fe) rfl (envDen_congr hfE htE ht9.sr.envd) ?_
    exact specR_returnI _ 0 rfl (fun t ht => ⟨EH3, envM3.erase out[i].1.name, H9,
      hEH, hpC6.trans (hp3'.trans hp9'), hm,
      ctxOK_fe (ctxOK_H hokV H9) (fe := C.fe) (fun n => (feMid_find C.fe ci n).symm)
        (fun n => (feMid_findTable C.fe ci n).symm),
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
