import ConPanqueque.Front.IndGChk

/-! # The inductive line, general: a recursor's rules and record

`recRulesG`: the recursor record `ilRq`'s `k`, its rules (`indRuleLoop`), its stored constant
`[5, name, lps, type, mi, rp, k, rules]` (`mi`, `rp` from `nP + nT + nC`, its index count) and the pointer to
it in slot `Ri + 1` of the recursor area at `ilOR`. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan
open ConLeche.Frontend (IdTable CVRec IndTypeRec IndCtorRec IndRecRec RuleRec scanRules scanRule scanIndRec scanIndRecs)

set_option autoImplicit false

variable {σ : Type}

def ilOR := ofString "il_or"
def ilRi := ofString "il_ri"
def ilRpP := ofString "il_rpp"
def ilRpM := ofString "il_rpm"
def ilRpN := ofString "il_rpn"

def recModsG : List MlS := [fU, fW3, fV2, ilX, ilA, ilD, ilY, ilK, ilRl, ilNu, ilRP, ilZ, ilB, ilR, ilRpP, ilRpM, ilRpN] ++
  cvMods

def recRulesG (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo ilK (fIrF 1) [vv kBA, vv kBN, vv ilRq])
  (.seq (callTo ilRl (fIrF 8) [vv kBA, vv kBN, vv ilRq])
  (.seq (callTo ilNu fRulesN [vv kBA, vv kBN, vv ilRl])
  (.ite (.cmp .lower (vv ilNu) (.const b55W))
    (allocP C ilRP (.shift .lsl (.op .add [vv ilNu, .const 1]) (.const 3))
    (.seq (.store (vv ilRP) (vv ilNu))
    (.seq (.call (some (some (.local, ilZ), none)) fRuleLoop (ruleArgs (.const 0)))
    (.seq (.assign .local ilA (.op .add [.op .add [vv ilRpP, vv ilRpM], vv ilRpN]))
    (.seq (.assign .local ilB (.op .add [vv ilA, vv ilD]))
    (.ite (.cmp .lower (vv ilB) (.const b56W))
    (allocWr C ilR [.const 5, vv fy, vv kKA0, vv fz, vv ilB, vv ilA, vv ilK, vv ilRP]
    (.seq (.store (slotE ilOR ilRi 1) (vv ilR)) rest)) hang)))))) hang)))

theorem recRulesG_spec {α : Type} (C0 : Ctx) (hok : CtxOK C0) (cc : ILCodes σ C0)
    (hrL : C0.code.lookup fRuleLoop = some (rulePs.map (fun p => (p, ShapeHOL.one)), prologue ruleL (ruleCore C0), .one))
    (s : AState) (Γ : Env) (D : List MlS) (hD : ∀ x ∈ recModsG, x ∈ D)
    (st : StateD) (jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C0.H jN cap st.names) (hrele : TblRel C0.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C0 bufJ b)
    (r : IndRecRec) (qR eR : USize) (hqR : qR.toNat ≤ b.size)
    (hsR : scanIndRec b qR = .ok r eR)
    (hnP : r.numParams < B55) (hnT : r.numMotives < B55) (hnC : r.numMinors < B55) (hni : r.numIndices < B55)
    (Hc : List (BitVec 64)) (hpc0 : C0.H <+: Hc) (X oR0 Ri : Nat) (hXc : X ≤ Hc.length) (hslotX : oR0 + 1 + Ri < X)
    (hRi : Ri < B55)
    (rn : NIdx) (rty : EIdx) (hrn : st.names.get? r.cv.name = some rn) (hrty : st.exprs.get? r.cv.type = some rty)
    (ol : Nat) (hol : X ≤ ol) (hblk : BlkAt Hc ol (tWords st.names r.cv.levelParams))
    (hBA : Γ.get kBA = some (cellA C0 bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hTN : Γ.get fTN = some (cellA C0 jN)) (hTE : Γ.get fTE = some (cellA C0 jE))
    (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hRq : Γ.get ilRq = some (BitVec.ofNat 64 qR.toNat)) (hP : Γ.get ilRpP = some (BitVec.ofNat 64 r.numParams))
    (hNt : Γ.get ilRpM = some (BitVec.ofNat 64 r.numMotives))
    (hNc : Γ.get ilRpN = some (BitVec.ofNat 64 r.numMinors)) (hOR : Γ.get ilOR = some (cellA C0 oR0))
    (hRiw : Γ.get ilRi = some (BitVec.ofNat 64 Ri))
    (hDd : Γ.get ilD = some (BitVec.ofNat 64 r.numIndices))
    (hy : Γ.get fy = some (Enc.idxW rn)) (hz : Γ.get fz = some (Enc.idxW rty)) (hK0 : Γ.get kKA0 = some (cellA C0 ol))
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (rest : ProgHOL 64)
    (hk : ∀ (H' : List (BitVec 64)) (Γ' : Env) (o : Nat),
      (∀ c v, Hc[c]? = some v → c ≠ oR0 + 1 + Ri → H'[c]? = some v) → Hc.length ≤ H'.length →
      Hc.length ≤ o → H'[oR0 + 1 + Ri]? = some (cellA C0 o) → RCIE X C0 H' o (recInfoT st r) →
      (∀ ru ∈ r.rules, RuleOK st ru) → r.rules.length < B55 →
      r.numParams + r.numMotives + r.numMinors + r.numIndices < 2 ^ 56 →
      (∀ y, y ∉ recModsG → Γ'.get y = Γ.get y) →
      SpecR (Inv (ctxH C0 H') s Γ' [] D) rest s m R) :
    SpecR (Inv (σ := σ) (ctxH C0 Hc) s Γ [] D) (recRulesG C0 rest) s m R := by
  have hplat := hbuf.plat
  have hokc := ctxOK_H hok Hc
  have hbufc := bufOK_prefix hbuf hpc0
  have hlay := hok.heapLay
  unfold recRulesG
  refine specR_scan3 hokc bufJ b hbufc ilK (fIrF 1) ilRq _ qR.toNat _ (hD ilK (by simp [recModsG])) (cc.recF 1 (by decide))
    hBA hBN hRq
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 1 (by decide) _ eR hsR)
    (fun wk hwk => ?_)
  simp only [IndRecField] at hwk; subst hwk
  refine specR_scan3 hokc bufJ b hbufc ilRl (fIrF 8) ilRq _ qR.toNat _ (hD ilRl (by simp [recModsG])) (cc.recF 8 (by decide))
    (by envg; exact hBA) (by envg; exact hBN) (by envg; exact hRq)
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 8 (by decide) _ eR hsR)
    (fun wl hwl => ?_)
  simp only [IndRecField] at hwl
  obtain ⟨pR, eRu, rfl, hpR⟩ := hwl
  have hpRb : pR.toNat ≤ b.size := Nat.le_of_lt (objListOpen_pos hplat (by rw [← scanRules_objList]; exact hpR))
  refine specR_scan3 hokc bufJ b hbufc ilNu fRulesN ilRl _ pR.toNat _ (hD ilNu (by simp [recModsG])) cc.rulesN
    (by envg; exact hBA) (by envg; exact hBN) (by envg)
    (fun u hb hu l1 l2 l3 => ruleCount_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) pR eRu r.rules hpR l1 l2 l3)
    (fun wn ⟨hwn, hnb⟩ => ?_)
  subst hwn
  refine specR_ltGuardI ilNu (BitVec.ofNat 64 r.rules.length) b55W (by envg) (fun hlu => ?_)
  have hnU : r.rules.length < B55 := lt_b55 rfl (by have := hbuf.small; omega) hlu
  have hsm := hbuf.small
  unfold B55 at hnU hnP hnC hni hnT hRi
  -- the rule block
  let Γ3 : Env := (ilNu, BitVec.ofNat 64 r.rules.length) :: (ilRl, BitVec.ofNat 64 pR.toNat) ::
    (ilK, bw (r.k = true)) :: Γ
  refine specR_allocI (C := ctxH C0 Hc) ilRP (.shift .lsl (.op .add [vv ilNu, .const 1]) (.const 3)) (r.rules.length + 1)
    (by omega) (hD ilRP (by simp [recModsG])) (fun v => by
      simp only [sev, vv, ConPanqueque.T.Env.get_cons, show (ilNu = ilRP) = False from by decide, ite_false,
        ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
        show (3 : BitVec 64).toNat = 3 from rfl, show (3 : Nat) < 64 by decide]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]; omega)
    (fun H4 wsR hp4 hwl hcap4 => ?_)
  have hcH4 : Hc.length ≤ H4.length := hp4.length_le
  let rp := H4.length
  refine specR_heapStoreI (C := ctxH C0 (H4 ++ wsR)) (ctxOK_H hok _) (vv ilRP) (vv ilNu) rp
    (by show H4.length < (H4 ++ wsR).length; simp [hwl]) (BitVec.ofNat 64 r.rules.length) (by simp [sev, vv, ConPanqueque.T.Env.get_cons]; rfl)
    (by simp [sev, vv, ConPanqueque.T.Env.get_cons, show ilNu ≠ ilRP from by decide]) ?_
  let H4' := (H4 ++ wsR).set rp (BitVec.ofNat 64 r.rules.length)
  have hl4' : H4'.length = H4.length + (r.rules.length + 1) := by simp [H4', hwl]
  have hp4' : Hc <+: H4' := prefix_set_ge (hp4.trans (List.prefix_append _ _)) rp (by show Hc.length ≤ H4.length; omega) _
  have hrp4 : H4'[rp]? = some (BitVec.ofNat 64 r.rules.length) := by simp [H4', List.getElem?_set, hwl, rp]
  -- the rules
  let Γ4 : Env := (ilRP, cellA C0 rp) :: Γ3
  have g4 : ∀ y, y ∉ [ilRP, ilNu, ilRl, ilK] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Γ3, ConPanqueque.T.Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1,
      ite_eq_right hy.2.2.2]
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => m) rfl ?_
  refine specR_protoCall (C := ctxH C0 H4') ilZ fRuleLoop rulePs (by decide) ruleL (ruleCore C0) (ruleArgs (.const 0))
    (ruleVals (ctxH C0 H4') bufJ b.size jN jE cap pR.toNat 0 r.rules.length rp) rfl (hD ilZ (by simp [recModsG])) hrL ?_
    (ruleL_none (ctxH C0 H4') bufJ b.size jN jE cap pR.toNat 0 r.rules.length rp)
    (RulePost (ctxH C0 H4') s st r.rules rp (rp + r.rules.length + 1) 0)
    (fun _ _ _ _ _ ⟨h0, H'', h1, h2⟩ => ⟨h0, H'', sr_of_eq h1 rfl rfl rfl rfl, h2⟩)
    (ruleCore_spec C0 hok cc hrL s st jN jE cap bufJ b hreln hrele hcap hcapN hbuf r.rules pR eRu hpR hnU rp
      (by have := hpc0.length_le; omega) r.rules.length 0 H4' (by omega) (Nat.zero_le _) (hpc0.trans hp4') (by omega))
    (fun _ _ s'' H'' => s'' = s ∧ RuleFacts (ctxH C0 H4') st r.rules rp (rp + r.rules.length + 1) 0 H'')
    (fun a w s'' u ⟨h0, H'', h1, h2⟩ => ⟨H'', ⟨h0, h2⟩, by rw [h0]; exact h1⟩) ?_
  · simp only [EvAll, ruleArgs, ruleVals, sev, vv]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, trivial⟩
    · exact (g4 kBA (by decide)).trans hBA
    · exact (g4 kBN (by decide)).trans hBN
    · exact (g4 fTN (by decide)).trans hTN
    · exact (g4 fTE (by decide)).trans hTE
    · exact (g4 fCap (by decide)).trans hC
    · envg
    · envg
    · envg; rfl
  intro a w s'' H5 ⟨h0, hl5, hpres5, hall5⟩
  subst s''
  have hl5' : H4'.length ≤ H5.length := hl5
  have hpres5' : ∀ c v, H4'[c]? = some v → (c < rp + 1 + 0 ∨ rp + r.rules.length + 1 ≤ c) → H5[c]? = some v := hpres5
  have hp5 : Hc <+: H5 := prefix_of_agree (by omega) (fun c hc => by
    obtain ⟨v, hv⟩ : ∃ v, Hc[c]? = some v := ⟨Hc[c], List.getElem?_eq_getElem hc⟩
    rw [hv, hpres5' c v (getElem?_prefix hp4' hv) (by omega)])
  have hrp5 : H5[rp]? = some (BitVec.ofNat 64 r.rules.length) := hpres5' _ _ hrp4 (by omega)
  -- the rule pointers
  let ors : List Nat := List.ofFn (fun j : Fin r.rules.length => Classical.choose (hall5 j.1 (Nat.zero_le _) j.2))
  have hors : ∀ j (hj : j < r.rules.length) (ho : j < ors.length), rp + r.rules.length + 1 ≤ ors[j] ∧
      H5[rp + 1 + j]? = some (cellA C0 ors[j]) ∧
      RRule (rp + r.rules.length + 1) C0 H5 ors[j] (ruleOfD st r.rules[j]) ∧ RuleOK st r.rules[j] := by
    intro j hj ho
    have := Classical.choose_spec (hall5 j (Nat.zero_le _) hj)
    simp only [ors, List.getElem_ofFn]
    exact this
  have horsl : ors.length = r.rules.length := by simp [ors]
  have hrok : ∀ ru ∈ r.rules, RuleOK st ru := fun ru hru => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hru
    rw [← e]; exact (hors j hj (by omega)).2.2.2
  -- counts into the recursor's record
  let Γ5 : Env := (ilZ, w) :: Γ4
  have g5 : ∀ y, y ∉ [ilZ, ilRP, ilNu, ilRl, ilK] → Γ5.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ5, ConPanqueque.T.Env.get_cons, ite_eq_right hy.1]
    exact g4 y (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hy.2)
  refine specR_assignI ilA (.op .add [.op .add [vv ilRpP, vv ilRpM], vv ilRpN])
    (BitVec.ofNat 64 (r.numParams + r.numMotives + r.numMinors)) (hD ilA (by simp [recModsG])) (by
      simp only [sev, vv, Γ5, Γ4, Γ3]; envg; rw [hP, hNt, hNc]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) ?_
  refine specR_assignI ilB (.op .add [vv ilA, vv ilD])
    (BitVec.ofNat 64 (r.numParams + r.numMotives + r.numMinors + r.numIndices)) (hD ilB (by simp [recModsG])) (by
      simp only [sev, vv]; envg; rw [hDd]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) ?_
  refine specR_ltGuardI ilB (BitVec.ofNat 64 (r.numParams + r.numMotives + r.numMinors + r.numIndices)) b56W (by envg)
    (fun hlB => ?_)
  -- the recursor's record
  have hcvR := cvOfD_eq st r.cv rn rty hrn hrty
  have hmi : r.numParams + r.numMotives + r.numMinors + r.numIndices =
      r.numParams + r.numMotives + r.numMinors + r.numIndices := rfl
  have hmi56 : r.numParams + r.numMotives + r.numMinors + r.numIndices < 2 ^ 56 := by
    rw [hmi]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlB
    exact hlB
  have hrp' : r.numParams + r.numMotives + r.numMinors = r.numParams + r.numMotives + r.numMinors := rfl
  refine specR_allocWrI (ctxH C0 H5) (ctxOK_H hok H5) ilR (hD ilR (by simp [recModsG]))
    [.const 5, vv fy, vv kKA0, vv fz, vv ilB, vv ilA, vv ilK, vv ilRP]
    [BitVec.ofNat 64 5, Enc.idxW rn, cellA C0 ol, Enc.idxW rty,
      BitVec.ofNat 64 (r.numParams + r.numMotives + r.numMinors + r.numIndices),
      BitVec.ofNat 64 (r.numParams + r.numMotives + r.numMinors), bw (r.k = true), cellA C0 rp] rfl (by simp)
    (fun v i hi => ?_) (fun H6 oR hp6 hr6 hlen6 hw6 => ?_)
  · simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getD_cons_succ, List.getD_cons_zero, sev, vv] <;>
    envg
    · exact hy
    · exact hK0
    · exact hz
    · rfl
  have hl6 : H5.length ≤ H6.length := hp6.length_le
  have hr6' : H5.length ≤ oR := hr6
  have hcH5 : Hc.length ≤ H5.length := hp5.length_le
  have hslot6 : oR0 + 1 + Ri < H6.length := by omega
  refine specR_heapStoreI (C := ctxH (ctxH C0 H5) H6) (ctxOK_H hok H6) (slotE ilOR ilRi 1) (vv ilR)
    (oR0 + 1 + Ri) (by show oR0 + 1 + Ri < H6.length; omega) (cellA C0 oR)
    (sev_slot _ (ctxH (ctxH C0 H5) H6) ilOR ilRi oR0 Ri 1 (by envg; exact hOR) (by envg; exact hRiw) (by omega))
    (by simp only [sev, vv, ConPanqueque.T.Env.get_cons, ite_true] <;> rfl) ?_
  have hrecR : RCIE X C0 H6 oR (recInfoT st r) := by
    unfold recInfoT
    refine rcie_rec _ C0 H6 oR ol rp (cvOfD st r.cv) _ _ r.k (r.rules.map (ruleOfD st)) ors (by omega) (by omega)
      (by show X ≤ H4.length; omega) (by rw [hmi]; omega) (by rw [hrp']; omega)
      (fun i hi => ?_) ?_ (by simp [horsl]) ⟨?_, fun i hi => ?_⟩ (fun i hi ho => ?_)
    · rw [hcvR, hmi, hrp', ← bw_boolW]; have := hw6 i (by simpa using hi); simpa using this
    · rw [tWords_cvOfD]; exact blkAt_mono hblk (hp5.trans hp6)
    · simpa [horsl] using getElem?_prefix hp6 hrp5
    · simp only [List.length_map] at hi
      have := (hors i (by omega) hi).2.1
      simpa using getElem?_prefix hp6 this
    · have := (hors i (by simpa using hi) ho).2.2.1
      simpa using rrule_keep (rrule_mono this (by show X ≤ H4.length + r.rules.length + 1; omega))
        (keepsAbove_prefix hp6)
  have hnU' : r.rules.length < B55 := by unfold B55; omega
  refine hk (H6.set (oR0 + 1 + Ri) (cellA C0 oR)) _ oR (fun c v hc hne => ?_) (by simp; omega) (by omega)
    (by simp [List.getElem?_set]; omega) (rcie_keep hrecR (keepsAbove_set_lt (by omega) _)) hrok hnU' hmi56
    (fun y hy => ?_)
  · rw [List.getElem?_set, ite_eq_right (by omega)]; exact getElem?_prefix (hp5.trans hp6) hc
  · have h1 : y ≠ ilR := fun e => hy (by rw [e]; simp [recModsG])
    have h2 : y ≠ ilB := fun e => hy (by rw [e]; simp [recModsG])
    have h3 : y ≠ ilA := fun e => hy (by rw [e]; simp [recModsG])
    rw [ConPanqueque.T.Env.get_cons, ite_eq_right h1, ConPanqueque.T.Env.get_cons, ite_eq_right h2,
      ConPanqueque.T.Env.get_cons, ite_eq_right h3]
    exact g5 y (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hy (by rw [e]; simp [recModsG]), fun e => hy (by rw [e]; simp [recModsG]),
        fun e => hy (by rw [e]; simp [recModsG]), fun e => hy (by rw [e]; simp [recModsG]),
        fun e => hy (by rw [e]; simp [recModsG])⟩)

end ConPanqueque.Front

/-! ## The recursor record -/

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan
open ConLeche.Frontend (IdTable CVRec IndTypeRec IndCtorRec IndRecRec RuleRec scanRules scanRule scanIndRec scanIndRecs)

set_option autoImplicit false

variable {σ : Type}

def ilNs := ofString "il_ns"

/-- The count checks at an unnested block (`ilNs = 0`), then the rules and the record. -/
def recChkG (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .ite (.cmp .notEqual (vv ilNs) (.const 0)) (recRulesG C rest)
  (.ite (.cmp .notEqual (vv ilRpP) (vv ilP)) hang
  (.ite (.cmp .notEqual (vv ilRpM) (vv ilNt)) hang
  (.ite (.cmp .notEqual (vv ilRpN) (vv ilNc)) hang
  (.seq (.assign .local ilY (.op .add [.op .add [vv ilP, vv ilD], .const 1]))
  (.seq (.call (some (some (.local, ilZ), none)) fRecIdx [vv ilOT, .const 0, vv ilNt, vv ilX, vv ilY])
    (recRulesG C rest))))))

def recBodyG0 (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo fU (fIrF 3) [vv kBA, vv kBN, vv ilRq])
  (.seq (callTo fW3 (fIrF 9) [vv kBA, vv kBN, vv ilRq])
  (.seq (callTo fV2 (fIrF 2) [vv kBA, vv kBN, vv ilRq])
  (cvP C
  (.seq (.call (some (some (.local, ilX), none)) T.Ind.fNmPre [vv fy])
  (.seq (callTo ilRpP (fIrF 7) [vv kBA, vv kBN, vv ilRq])
  (.ite (.cmp .lower (vv ilRpP) (.const b55W))
  (.seq (callTo ilRpM (fIrF 6) [vv kBA, vv kBN, vv ilRq])
  (.ite (.cmp .lower (vv ilRpM) (.const b55W))
  (.seq (callTo ilRpN (fIrF 5) [vv kBA, vv kBN, vv ilRq])
  (.ite (.cmp .lower (vv ilRpN) (.const b55W))
  (.seq (callTo ilD (fIrF 4) [vv kBA, vv kBN, vv ilRq])
  (.ite (.cmp .lower (vv ilD) (.const b55W)) (recChkG C rest) hang))
  hang))
  hang))
  hang))))))

/-- A recursor record's twin facts and bounds (the count facts only at an unnested block). -/
structure RecOKG (st : StateD) (s : AState) (Ts : List NIdx) (tyhs : List EIdx) (nP nT nC : Nat) (ns : Bool)
    (r : IndRecRec) : Prop where
  tw : ns = false → RecTw st s Ts tyhs nP nT nC r
  nm : (st.names.get? r.cv.name).isSome
  ty : (st.exprs.get? r.cv.type).isSome
  lps : ∀ x ∈ r.cv.levelParams, (st.names.get? x).isSome
  rules : ∀ ru ∈ r.rules, (st.names.get? ru.ctor).isSome ∧ (st.exprs.get? ru.rhs).isSome
  ni : r.numIndices < B55
  nr : r.rules.length < B55
  nf : ∀ ru ∈ r.rules, ru.nfields < B55
  lpl : r.cv.levelParams.length < B55
  mi : r.numParams + r.numMotives + r.numMinors + r.numIndices < 2 ^ 56

theorem recBodyG0_spec {α : Type} (C : Ctx) (hok : CtxOK C) (cc : ILCodes σ C)
    (hrL : C.code.lookup fRuleLoop = some (rulePs.map (fun p => (p, ShapeHOL.one)), prologue ruleL (ruleCore C), .one))
    (hcX : C.code.lookup fRecIdx = some (rxPs.map (fun p => (p, ShapeHOL.one)), prologue rxL rxCore, .one))
    (hcNP : C.code.lookup T.Ind.fNmPre = some ([(T.Ex.pH, .one)], T.Ind.nmpreBody, .one))
    (s : AState) (Γ : Env) (D : List MlS) (hD : ∀ x ∈ recModsG, x ∈ D)
    (st : StateD) (jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C.H jN cap st.names) (hrele : TblRel C.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C bufJ b)
    (Ts : List NIdx) (tyhs : List EIdx) (nP nT nC : Nat) (ns : Bool) (hTl : Ts.length = nT) (hyl : tyhs.length = nT)
    (r : IndRecRec) (qR eR : USize) (hqR : qR.toNat ≤ b.size) (hsR : scanIndRec b qR = .ok r eR)
    (hnP : nP < B55) (hnT : nT < B55) (hnC : nC < B55)
    (ob oR0 Ri : Nat) (hslot : oR0 + 1 + Ri < C.H.length) (hRi : Ri < B55)
    (hcell : ∀ i (hi : i < nT), ∃ o, C.H[ob + 1 + i]? = some (cellA C o) ∧
      C.H[o + 1]? = some (Enc.idxW (Ts[i]'(by omega))) ∧ C.H[o + 3]? = some (Enc.idxW (tyhs[i]'(by omega))))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hTN : Γ.get fTN = some (cellA C jN)) (hTE : Γ.get fTE = some (cellA C jE))
    (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hRq : Γ.get ilRq = some (BitVec.ofNat 64 qR.toNat)) (hP : Γ.get ilP = some (BitVec.ofNat 64 nP))
    (hNt : Γ.get ilNt = some (BitVec.ofNat 64 nT)) (hNc : Γ.get ilNc = some (BitVec.ofNat 64 nC))
    (hOT : Γ.get ilOT = some (cellA C ob)) (hOR : Γ.get ilOR = some (cellA C oR0))
    (hRiw : Γ.get ilRi = some (BitVec.ofNat 64 Ri)) (hNs : Γ.get ilNs = some (bw (ns = true)))
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (rest : ProgHOL 64)
    (hk : ∀ (H' : List (BitVec 64)) (Γ' : Env) (o : Nat),
      (∀ c v, C.H[c]? = some v → c ≠ oR0 + 1 + Ri → H'[c]? = some v) → C.H.length ≤ H'.length →
      C.H.length ≤ o → H'[oR0 + 1 + Ri]? = some (cellA C o) → RCIE C.H.length C H' o (recInfoT st r) →
      RecOKG st s Ts tyhs nP nT nC ns r →
      (∀ y, y ∉ recModsG → Γ'.get y = Γ.get y) →
      SpecR (Inv (ctxH C H') s Γ' [] D) rest s m R) :
    SpecR (Inv (σ := σ) C s Γ [] D) (recBodyG0 C rest) s m R := by
  have hplat := hbuf.plat
  have hsm := hbuf.small
  unfold recBodyG0
  refine specR_scan3 hok bufJ b hbuf fU (fIrF 3) ilRq _ qR.toNat _ (hD fU (by simp [recModsG])) (cc.recF 3 (by decide))
    hBA hBN hRq
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 3 (by decide) _ eR hsR)
    (fun w3 hw3 => ?_)
  simp only [IndRecField] at hw3; subst hw3
  refine specR_scan3 hok bufJ b hbuf fW3 (fIrF 9) ilRq _ qR.toNat _ (hD fW3 (by simp [recModsG])) (cc.recF 9 (by decide))
    (by envg; exact hBA) (by envg; exact hBN) (by envg; exact hRq)
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 9 (by decide) _ eR hsR)
    (fun w9 hw9 => ?_)
  simp only [IndRecField] at hw9; subst hw9
  refine specR_scan3 hok bufJ b hbuf fV2 (fIrF 2) ilRq _ qR.toNat _ (hD fV2 (by simp [recModsG])) (cc.recF 2 (by decide))
    (by envg; exact hBA) (by envg; exact hBN) (by envg; exact hRq)
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 2 (by decide) _ eR hsR)
    (fun w2 hw2 => ?_)
  simp only [IndRecField] at hw2
  refine cvP_spec C hok cc.nc cc.cN cc.cI s _ [] D (fun x hx => hD x (by simp [recModsG, hx])) st jN jE cap
    bufJ b hreln hrele hcap hcapN hbuf r.cv w2 hw2
    (by envg; exact hTN) (by envg; exact hTE) (by envg; exact hC) (by envg) (by envg) (by envg)
    (by envg; exact hBA) (by envg; exact hBN) _
    (fun Hc ol Γ1 rn rty n hpc hol hblk hrn hrty hlps hlpl hn hrun hden h1y h1z h1T h1K h1k => ?_)
  have g1 : ∀ y, y ∉ cvMods → y ∉ [fV2, fW3, fU] → Γ1.get y = Γ.get y := fun y hy hy' => by
    rw [h1k y hy]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
    simp only [ConPanqueque.T.Env.get_cons, ite_eq_right hy'.1, ite_eq_right hy'.2.1, ite_eq_right hy'.2.2]
  refine T.Ind.specR_nmpreI (ctxH C Hc) hcNP ilX fy rn (hD ilX (by simp [recModsG])) h1y
    (fun H2 P nm hp2 hview => ?_)
  have hp2' : Hc <+: H2 := hp2
  have hokc2 := ctxOK_H hok H2
  have hbufc2 := bufOK_prefix hbuf (hpc.trans hp2')
  have gg : ∀ y, y ∉ cvMods → y ∉ [ilX, fV2, fW3, fU] → Env.get ((ilX, Enc.idxW P) :: Γ1) y = Γ.get y := fun y hy hy' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
    rw [ConPanqueque.T.Env.get_cons, ite_eq_right hy'.1]
    exact g1 y hy (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hy'.2)
  -- the four counts, each below `2 ^ 55`
  refine specR_scan3 hokc2 bufJ b hbufc2 ilRpP (fIrF 7) ilRq _ qR.toNat _ (hD ilRpP (by simp [recModsG]))
    (cc.recF 7 (by decide)) ((gg _ (by decide) (by decide)).trans hBA) ((gg _ (by decide) (by decide)).trans hBN)
    ((gg _ (by decide) (by decide)).trans hRq)
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 7 (by decide) _ eR hsR)
    (fun w7 hw7 => ?_)
  simp only [IndRecField] at hw7; subst hw7
  refine specR_ltGuardI ilRpP (Scan.natW r.numParams) b55W (by envg) (fun hl7 => ?_)
  obtain ⟨hrpB, hrpw⟩ := natW_small (by rw [b55W_toNat] at hl7; exact hl7)
  rw [hrpw]
  refine specR_scan3 hokc2 bufJ b hbufc2 ilRpM (fIrF 6) ilRq _ qR.toNat _ (hD ilRpM (by simp [recModsG]))
    (cc.recF 6 (by decide)) (by envg; exact (gg _ (by decide) (by decide)).trans hBA)
    (by envg; exact (gg _ (by decide) (by decide)).trans hBN) (by envg; exact (gg _ (by decide) (by decide)).trans hRq)
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 6 (by decide) _ eR hsR)
    (fun w6 hw6 => ?_)
  simp only [IndRecField] at hw6; subst hw6
  refine specR_ltGuardI ilRpM (Scan.natW r.numMotives) b55W (by envg) (fun hl6 => ?_)
  obtain ⟨hrmB, hrmw⟩ := natW_small (by rw [b55W_toNat] at hl6; exact hl6)
  rw [hrmw]
  refine specR_scan3 hokc2 bufJ b hbufc2 ilRpN (fIrF 5) ilRq _ qR.toNat _ (hD ilRpN (by simp [recModsG]))
    (cc.recF 5 (by decide)) (by envg; exact (gg _ (by decide) (by decide)).trans hBA)
    (by envg; exact (gg _ (by decide) (by decide)).trans hBN) (by envg; exact (gg _ (by decide) (by decide)).trans hRq)
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 5 (by decide) _ eR hsR)
    (fun w5 hw5 => ?_)
  simp only [IndRecField] at hw5; subst hw5
  refine specR_ltGuardI ilRpN (Scan.natW r.numMinors) b55W (by envg) (fun hl5 => ?_)
  obtain ⟨hrnB, hrnw⟩ := natW_small (by rw [b55W_toNat] at hl5; exact hl5)
  rw [hrnw]
  refine specR_scan3 hokc2 bufJ b hbufc2 ilD (fIrF 4) ilRq _ qR.toNat _ (hD ilD (by simp [recModsG]))
    (cc.recF 4 (by decide)) (by envg; exact (gg _ (by decide) (by decide)).trans hBA)
    (by envg; exact (gg _ (by decide) (by decide)).trans hBN) (by envg; exact (gg _ (by decide) (by decide)).trans hRq)
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 4 (by decide) _ eR hsR)
    (fun w4 hw4 => ?_)
  simp only [IndRecField] at hw4; subst hw4
  refine specR_ltGuardI ilD (Scan.natW r.numIndices) b55W (by envg) (fun hl4 => ?_)
  obtain ⟨hni, hniw⟩ := natW_small (by rw [b55W_toNat] at hl4; exact hl4)
  rw [hniw]
  have hB : B55 = 2 ^ 55 := rfl
  let Γ5 : Env := (ilD, BitVec.ofNat 64 r.numIndices) :: (ilRpN, BitVec.ofNat 64 r.numMinors) ::
      (ilRpM, BitVec.ofNat 64 r.numMotives) :: (ilRpP, BitVec.ofNat 64 r.numParams) ::
      (ilX, Enc.idxW P) :: Γ1
  have gq : ∀ y, y ∉ cvMods → y ∉ [ilD, ilRpN, ilRpM, ilRpP, ilX, fV2, fW3, fU] → Γ5.get y = Γ.get y :=
    fun y hy hy' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
      simp only [Γ5, ConPanqueque.T.Env.get_cons, ite_eq_right hy'.1, ite_eq_right hy'.2.1, ite_eq_right hy'.2.2.1,
        ite_eq_right hy'.2.2.2.1]
      exact gg y hy (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hy'.2.2.2.2)
  have hpc2 : C.H <+: H2 := hpc.trans hp2'
  -- the rules and the record, from any image extending `H2` and any environment keeping `Γ5`'s words
  have fin : ∀ (H3 : List (BitVec 64)) (Γ' : Env), H2 <+: H3 →
      (∀ y, y ∉ recModsG → Γ'.get y = Γ.get y) →
      Γ'.get ilRpP = some (BitVec.ofNat 64 r.numParams) → Γ'.get ilRpM = some (BitVec.ofNat 64 r.numMotives) →
      Γ'.get ilRpN = some (BitVec.ofNat 64 r.numMinors) → Γ'.get ilD = some (BitVec.ofNat 64 r.numIndices) →
      Γ'.get fy = some (Enc.idxW rn) → Γ'.get fz = some (Enc.idxW rty) → Γ'.get kKA0 = some (cellA C ol) →
      (ns = false → RecTw st s Ts tyhs nP nT nC r) →
      SpecR (Inv (ctxH C H3) s Γ' [] D) (recRulesG C rest) s m R := by
    intro H3 Γ' hp3 hmods e1 e2 e3 e4 e5 e6 e7 tw
    have hpc3 : C.H <+: H3 := hpc2.trans hp3
    exact recRulesG_spec C hok cc hrL s _ D hD st jN jE cap bufJ b hreln hrele hcap hcapN hbuf r qR eR hqR hsR
      hrpB hrmB hrnB hni H3 hpc3 C.H.length oR0 Ri hpc3.length_le hslot hRi rn rty hrn hrty ol hol
      (blkAt_mono hblk (hp2'.trans hp3)) ((hmods _ (by decide)).trans hBA) ((hmods _ (by decide)).trans hBN)
      ((hmods _ (by decide)).trans hTN) ((hmods _ (by decide)).trans hTE) ((hmods _ (by decide)).trans hC)
      ((hmods _ (by decide)).trans hRq) e1 e2 e3 ((hmods _ (by decide)).trans hOR) ((hmods _ (by decide)).trans hRiw)
      e4 e5 e6 e7 rest
      (fun H' Γ'' o hpres hlen ho hsl hrc hru hnu hmi hΓ => hk H' Γ'' o
        (fun c v hc hne => hpres c v (getElem?_prefix hpc3 hc) hne) (by have := hpc3.length_le; omega)
        (by have := hpc3.length_le; omega) hsl hrc
        ⟨tw, by simp [hrn], by simp [hrty], fun x hx => by obtain ⟨j, hj, e⟩ := List.getElem_of_mem hx; rw [← e]; exact hlps j hj,
          fun ru hru' => ⟨(hru ru hru').ctor, (hru ru hru').rhs⟩, hni, hnu, fun ru hru' => (hru ru hru').nf, hlpl, hmi⟩
        (fun y hy => (hΓ y hy).trans (hmods y hy)))
  have m5 : ∀ y, y ∉ recModsG → Γ5.get y = Γ.get y := fun y hy =>
    gq y (fun hc => hy (by simp [recModsG, hc])) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hy (by rw [e]; simp [recModsG]), fun e => hy (by rw [e]; simp [recModsG]),
        fun e => hy (by rw [e]; simp [recModsG]), fun e => hy (by rw [e]; simp [recModsG]),
        fun e => hy (by rw [e]; simp [recModsG]), fun e => hy (by rw [e]; simp [recModsG]),
        fun e => hy (by rw [e]; simp [recModsG]), fun e => hy (by rw [e]; simp [recModsG])⟩)
  have q1 : Γ5.get ilRpP = some (BitVec.ofNat 64 r.numParams) := by simp only [Γ5]; envg
  have q2 : Γ5.get ilRpM = some (BitVec.ofNat 64 r.numMotives) := by simp only [Γ5]; envg
  have q3 : Γ5.get ilRpN = some (BitVec.ofNat 64 r.numMinors) := by simp only [Γ5]; envg
  have q4 : Γ5.get ilD = some (BitVec.ofNat 64 r.numIndices) := by simp only [Γ5]; envg
  have q5 : Γ5.get fy = some (Enc.idxW rn) := by simp only [Γ5]; envg; exact h1y
  have q6 : Γ5.get fz = some (Enc.idxW rty) := by simp only [Γ5]; envg; exact h1z
  have q7 : Γ5.get kKA0 = some (cellA C ol) := by simp only [Γ5]; envg; exact h1K
  unfold recChkG
  refine specR_ifI _ (bw (bw (ns = true) ≠ 0)) (sev_ne_c _ ilNs _ 0 ((m5 _ (by decide)).trans hNs))
    (fun hw => ?_) (fun hw => ?_)
  · -- a nested block: no count checks
    have hns : ns = true := bw_ne0 (bw_ne0 hw)
    exact fin H2 Γ5 (List.prefix_refl _) m5 q1 q2 q3 q4 q5 q6 q7 (fun h => by rw [h] at hns; cases hns)
  have hns : ns = false := by
    have h1 : ¬ (bw (ns = true) ≠ 0) := bw_eq0 hw
    have h2 : ¬ (ns = true) := bw_eq0 (by simpa using h1)
    simpa using h2
  refine specR_eqGuardI ilRpP ilP (BitVec.ofNat 64 r.numParams) (BitVec.ofNat 64 nP) q1
    ((m5 _ (by decide)).trans hP) (fun he7 => ?_)
  have hrp : r.numParams = nP := natW_eq_small hnP (by rw [hrpw]; exact he7)
  refine specR_eqGuardI ilRpM ilNt (BitVec.ofNat 64 r.numMotives) (BitVec.ofNat 64 nT) q2
    ((m5 _ (by decide)).trans hNt) (fun he6 => ?_)
  have hrm : r.numMotives = nT := natW_eq_small hnT (by rw [hrmw]; exact he6)
  refine specR_eqGuardI ilRpN ilNc (BitVec.ofNat 64 r.numMinors) (BitVec.ofNat 64 nC) q3
    ((m5 _ (by decide)).trans hNc) (fun he5 => ?_)
  have hrmin : r.numMinors = nC := natW_eq_small hnC (by rw [hrnw]; exact he5)
  refine specR_assignI ilY (.op .add [.op .add [vv ilP, vv ilD], .const 1])
    (BitVec.ofNat 64 (nP + r.numIndices + 1)) (hD ilY (by simp [recModsG])) (by
      simp only [sev, vv]; rw [(m5 _ (by decide)).trans hP, q4]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) ?_
  let Γ6 : Env := (ilY, BitVec.ofNat 64 (nP + r.numIndices + 1)) :: Γ5
  have m6 : ∀ y, y ∉ recModsG → Γ6.get y = Γ.get y := fun y hy => by
    have h0 : y ≠ ilY := fun e => hy (by rw [e]; simp [recModsG])
    simp only [Γ6, ConPanqueque.T.Env.get_cons, ite_eq_right h0]; exact m5 y hy
  -- the index counts against the types the name prefixes
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => m) rfl ?_
  refine specR_protoCall (C := ctxH C H2) ilZ fRecIdx rxPs (by decide) rxL rxCore
    [vv ilOT, .const 0, vv ilNt, vv ilX, vv ilY] (rxVals (ctxH C H2) ob 0 nT P (nP + r.numIndices + 1)) rfl
    (hD ilZ (by simp [recModsG])) hcX ?_ (rxL_none (ctxH C H2) ob 0 nT P (nP + r.numIndices + 1))
    (RxPost (ctxH C H2) s Ts tyhs P nP r.numIndices 0)
    (fun _ _ _ _ _ ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨h0, ⟨H'', h1, sr_of_eq h2 rfl rfl rfl rfl⟩, h3⟩)
    (rxCore_spec C hok hcX cc.cP s Ts tyhs nT hTl hyl hnT P nP r.numIndices (by unfold B55 at hnP hni; omega) ob hcell
      nT 0 H2 (by omega) (Nat.zero_le _) hpc2)
    (fun _ _ s'' H'' => s'' = s ∧ H2 <+: H'' ∧ ∀ i (hi : 0 ≤ i) (hT : i < Ts.length) (hy : i < tyhs.length),
      Ts[i] = P → ∃ o, piSortTeleLen? (s.store.nodeCount + 1) tyhs[i] s = .ok (o, s) ∧ ∀ n, o = some n → nP + r.numIndices = n)
    (fun a w s'' u ⟨h0, ⟨H'', h1, h2⟩, h3⟩ => ⟨H'', ⟨h0, h1, h3⟩, by rw [h0]; exact h2⟩) ?_
  · simp only [EvAll, rxVals, sev, vv]
    refine ⟨(m6 _ (by decide)).trans hOT, rfl, (m6 _ (by decide)).trans hNt, by envg,
      by envg, trivial⟩
  intro a w s'' H3 ⟨h0, hp3, hidx⟩
  subst s''
  have tw : RecTw st s Ts tyhs nP nT nC r := by
    refine ⟨⟨rn, _, hrn, hview, fun T x hv p hp hpT => ?_⟩, hrp, by omega, hrm, hrmin⟩
    simp only [NNodeView.str.injEq] at hv
    obtain ⟨rfl, -⟩ := hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip] at hi
    simp only [List.getElem_zip] at hpT ⊢
    exact hidx i (Nat.zero_le _) (by omega) (by omega) hpT
  have m7 : ∀ y, y ∉ recModsG → Env.get ((ilZ, w) :: Γ6) y = Γ.get y := fun y hy => by
    have h0 : y ≠ ilZ := fun e => hy (by rw [e]; simp [recModsG])
    rw [ConPanqueque.T.Env.get_cons, ite_eq_right h0]; exact m6 y hy
  have r7 : ∀ y, y ≠ ilZ → y ≠ ilY → Env.get ((ilZ, w) :: Γ6) y = Γ5.get y := fun y h1 h2 => by
    simp only [Γ6, ConPanqueque.T.Env.get_cons, ite_eq_right h1, ite_eq_right h2]
  exact fin H3 _ hp3 m7 ((r7 _ (by decide) (by decide)).trans q1) ((r7 _ (by decide) (by decide)).trans q2)
    ((r7 _ (by decide) (by decide)).trans q3) ((r7 _ (by decide) (by decide)).trans q4)
    ((r7 _ (by decide) (by decide)).trans q5) ((r7 _ (by decide) (by decide)).trans q6)
    ((r7 _ (by decide) (by decide)).trans q7) (fun _ => tw)

/-- The recursor's `all` list against the type names, then the rest. -/
def recBodyG (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo fV2 (fIrF 10) [vv kBA, vv kBN, vv ilRq])
  (.seq (.call (some (some (.local, ilZ), none)) fAllEq [vv kBA, vv kBN, vv fTN, vv fCap, vv fV2, vv ilOT, vv ilNt])
    (recBodyG0 C rest))

theorem recBodyG_spec {α : Type} (C : Ctx) (hok : CtxOK C) (cc : ILCodes σ C) (ac : AllCodes C)
    (hrL : C.code.lookup fRuleLoop = some (rulePs.map (fun p => (p, ShapeHOL.one)), prologue ruleL (ruleCore C), .one))
    (hcX : C.code.lookup fRecIdx = some (rxPs.map (fun p => (p, ShapeHOL.one)), prologue rxL rxCore, .one))
    (hcNP : C.code.lookup T.Ind.fNmPre = some ([(T.Ex.pH, .one)], T.Ind.nmpreBody, .one))
    (s : AState) (Γ : Env) (D : List MlS) (hD : ∀ x ∈ recModsG, x ∈ D)
    (st : StateD) (jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C.H jN cap st.names) (hrele : TblRel C.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C bufJ b)
    (Ts : List NIdx) (tyhs : List EIdx) (nP nT nC : Nat) (ns : Bool) (hTl : Ts.length = nT) (hyl : tyhs.length = nT)
    (r : IndRecRec) (qR eR : USize) (hqR : qR.toNat ≤ b.size) (hsR : scanIndRec b qR = .ok r eR)
    (hnP : nP < B55) (hnT : nT < B55) (hnC : nC < B55)
    (ob oR0 Ri : Nat) (hslot : oR0 + 1 + Ri < C.H.length) (hRi : Ri < B55)
    (hcell : ∀ i (hi : i < nT), ∃ o, C.H[ob + 1 + i]? = some (cellA C o) ∧
      C.H[o + 1]? = some (Enc.idxW (Ts[i]'(by omega))) ∧ C.H[o + 3]? = some (Enc.idxW (tyhs[i]'(by omega))))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hTN : Γ.get fTN = some (cellA C jN)) (hTE : Γ.get fTE = some (cellA C jE))
    (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hRq : Γ.get ilRq = some (BitVec.ofNat 64 qR.toNat)) (hP : Γ.get ilP = some (BitVec.ofNat 64 nP))
    (hNt : Γ.get ilNt = some (BitVec.ofNat 64 nT)) (hNc : Γ.get ilNc = some (BitVec.ofNat 64 nC))
    (hOT : Γ.get ilOT = some (cellA C ob)) (hOR : Γ.get ilOR = some (cellA C oR0))
    (hRiw : Γ.get ilRi = some (BitVec.ofNat 64 Ri)) (hNs : Γ.get ilNs = some (bw (ns = true)))
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (rest : ProgHOL 64)
    (hk : ∀ (H' : List (BitVec 64)) (Γ' : Env) (o : Nat),
      (∀ c v, C.H[c]? = some v → c ≠ oR0 + 1 + Ri → H'[c]? = some v) → C.H.length ≤ H'.length →
      C.H.length ≤ o → H'[oR0 + 1 + Ri]? = some (cellA C o) → RCIE C.H.length C H' o (recInfoT st r) →
      RecOKG st s Ts tyhs nP nT nC ns r → AllIs st Ts r.all →
      (∀ y, y ∉ recModsG → Γ'.get y = Γ.get y) →
      SpecR (Inv (ctxH C H') s Γ' [] D) rest s m R) :
    SpecR (Inv (σ := σ) C s Γ [] D) (recBodyG C rest) s m R := by
  have hplat := hbuf.plat
  unfold recBodyG
  refine specR_scan3 hok bufJ b hbuf fV2 (fIrF 10) ilRq _ qR.toNat _ (hD fV2 (by simp [recModsG])) (cc.recF 10 (by decide))
    hBA hBN hRq
    (fun u hb hu l1 l2 l3 => indRecField_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) qR hqR l1 l2 l3 10 (by decide) _ eR hsR)
    (fun wA hwA => ?_)
  simp only [IndRecField] at hwA
  refine specR_allEqI C hok cc ac st jN cap bufJ b hreln hcap hcapN hbuf r.all wA hwA Ts (by omega) ob
    (fun i hi => let ⟨o, h1, h2, _⟩ := hcell i (by omega); ⟨o, h1, h2⟩) ilZ (hD ilZ (by simp [recModsG]))
    (by envg; exact hBA) (by envg; exact hBN) (by envg; exact hTN) (by envg; exact hC) (by envg) (by envg; exact hOT)
    (by envg; rw [hTl]; exact hNt) _ (fun H0 w0 hp0 hall => ?_)
  have g : ∀ y, y ∉ recModsG → Env.get ((ilZ, w0) :: (fV2, wA) :: Γ) y = Γ.get y := fun y hy => by
    simp only [ConPanqueque.T.Env.get_cons, ite_eq_right (show y ≠ ilZ from fun e => hy (by rw [e]; simp [recModsG])),
      ite_eq_right (show y ≠ fV2 from fun e => hy (by rw [e]; simp [recModsG]))]
  have hl0 := hp0.length_le
  exact recBodyG0_spec (ctxH C H0) (ctxOK_H hok H0) (cc.toH H0) hrL hcX hcNP s _ D hD st jN jE cap bufJ b
    (tblRel_prefix hreln hp0) (tblRel_prefix hrele hp0) hcap hcapN (bufOK_prefix hbuf hp0) Ts tyhs nP nT nC ns hTl hyl r
    qR eR hqR hsR hnP hnT hnC ob oR0 Ri (by show oR0 + 1 + Ri < H0.length; omega) hRi
    (fun i hi => let ⟨o, h1, h2, h3⟩ := hcell i hi
      ⟨o, getElem?_prefix hp0 h1, getElem?_prefix hp0 h2, getElem?_prefix hp0 h3⟩)
    ((g _ (by decide)).trans hBA) ((g _ (by decide)).trans hBN) ((g _ (by decide)).trans hTN) ((g _ (by decide)).trans hTE)
    ((g _ (by decide)).trans hC) ((g _ (by decide)).trans hRq) ((g _ (by decide)).trans hP) ((g _ (by decide)).trans hNt)
    ((g _ (by decide)).trans hNc) ((g _ (by decide)).trans hOT) ((g _ (by decide)).trans hOR)
    ((g _ (by decide)).trans hRiw) ((g _ (by decide)).trans hNs) rest
    (fun H' Γ' o hpres hlen ho hsl hrc hrk hΓ => hk H' Γ' o
      (fun c v hc hne => hpres c v (getElem?_prefix hp0 hc) hne) (Nat.le_trans hl0 hlen) (Nat.le_trans hl0 ho) hsl
      (rcie_mono hrc hl0) hrk hall (fun y hy => (hΓ y hy).trans (g y hy)))

/-! ## The recursor loop -/

def fRecLoop := ofString "indRecLoop"
def ilNr := ofString "il_nr"
def ilRpz := ofString "il_rpz"

def recPsG : List MlS := [kBA, kBN, fTN, fTE, fCap, ilRpz, ilRi, ilNr, ilNt, ilNc, ilP, ilOT, ilOR, ilNs]
def recLG : List MlS := ilRq :: recModsG

def recArgsG (eR : ExpHOL 64) : List (ExpHOL 64) :=
  [vv kBA, vv kBN, vv fTN, vv fTE, vv fCap, vv ilRpz, eR, vv ilNr, vv ilNt, vv ilNc, vv ilP, vv ilOT, vv ilOR, vv ilNs]

def recCoreG (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .lower (vv ilRi) (vv ilNr))
    (.seq (callTo ilRq fIndRecsAt [vv kBA, vv kBN, vv ilRpz, vv ilRi])
    (recBodyG C (.seq (.call (some (some (.local, ilZ), none)) fRecLoop (recArgsG (.op .add [vv ilRi, .const 1])))
      (.return (vv ilZ)))))
    (.return (.const 0))

def recValsG (C : Ctx) (bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 : Nat) (ns : Bool) : List (BitVec 64) :=
  [cellA C bufJ, BitVec.ofNat 64 bsz, cellA C jN, cellA C jE, BitVec.ofNat 64 cap, BitVec.ofNat 64 pR,
    BitVec.ofNat 64 Ri, BitVec.ofNat 64 nR, BitVec.ofNat 64 nT, BitVec.ofNat 64 nC, BitVec.ofNat 64 nP, cellA C ob,
    cellA C oR0, bw (ns = true)]

section
variable (C : Ctx) (bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 : Nat) (ns : Bool)

abbrev recEnvG : Env := ctxEnv C ++ recPsG.zip (recValsG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns)

theorem recEnvG_get :
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get kBA = some (cellA C bufJ) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get kBN = some (BitVec.ofNat 64 bsz) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get fTN = some (cellA C jN) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get fTE = some (cellA C jE) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get fCap = some (BitVec.ofNat 64 cap) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get ilRpz = some (BitVec.ofNat 64 pR) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get ilRi = some (BitVec.ofNat 64 Ri) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get ilNr = some (BitVec.ofNat 64 nR) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get ilNt = some (BitVec.ofNat 64 nT) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get ilNc = some (BitVec.ofNat 64 nC) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get ilP = some (BitVec.ofNat 64 nP) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get ilOT = some (cellA C ob) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get ilOR = some (cellA C oR0) ∧
    (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get ilNs = some (bw (ns = true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp +decide [recEnvG, ctxEnv, recPsG, recValsG, Env.get]

theorem recLG_none : ∀ y, y ∈ recLG → (recEnvG C bufJ bsz jN jE cap pR Ri nR nT nC nP ob oR0 ns).get y = none :=
  Knot.params_none C recLG recPsG _ (by decide) (by decide)

end

/-- After the loop from `R`: an image keeping every cell outside the recursor slots `R …`, and the recursors
`R …` stored with their twin facts. -/
def RecFactsG (C : Ctx) (s : AState) (st : StateD) (Ts : List NIdx) (tyhs : List EIdx) (nP nT nC : Nat) (ns : Bool)
    (rcs : List IndRecRec) (oR0 X R : Nat) (H' : List (BitVec 64)) : Prop :=
  C.H.length ≤ H'.length ∧
    (∀ c v, C.H[c]? = some v → (c < oR0 + 1 + R ∨ oR0 + 1 + rcs.length ≤ c) → H'[c]? = some v) ∧
    ∀ j (hj : R ≤ j) (hjn : j < rcs.length), ∃ o, X ≤ o ∧ H'[oR0 + 1 + j]? = some (cellA C o) ∧
      RCIE X C H' o (recInfoT st rcs[j]) ∧ RecOKG st s Ts tyhs nP nT nC ns rcs[j] ∧ AllIs st Ts rcs[j].all

def RecPostG (C : Ctx) (s : AState) (st : StateD) (Ts : List NIdx) (tyhs : List EIdx) (nP nT nC : Nat) (ns : Bool)
    (rcs : List IndRecRec) (oR0 X R : Nat) : Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ _ s' u => s' = s ∧ ∃ H', SR (ctxH C H') s u ∧ RecFactsG C s st Ts tyhs nP nT nC ns rcs oR0 X R H'

theorem recCoreG_spec (C0 : Ctx) (hok : CtxOK C0) (cc : ILCodes σ C0) (ac : AllCodes C0)
    (hrL : C0.code.lookup fRuleLoop = some (rulePs.map (fun p => (p, ShapeHOL.one)), prologue ruleL (ruleCore C0), .one))
    (hcX : C0.code.lookup fRecIdx = some (rxPs.map (fun p => (p, ShapeHOL.one)), prologue rxL rxCore, .one))
    (hcNP : C0.code.lookup T.Ind.fNmPre = some ([(T.Ex.pH, .one)], T.Ind.nmpreBody, .one))
    (hcR : C0.code.lookup fRecLoop = some (recPsG.map (fun p => (p, ShapeHOL.one)), prologue recLG (recCoreG C0), .one))
    (s : AState) (st : StateD) (jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C0.H jN cap st.names) (hrele : TblRel C0.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C0 bufJ b)
    (Ts : List NIdx) (tyhs : List EIdx) (nP nT nC : Nat) (ns : Bool) (hTl : Ts.length = nT) (hyl : tyhs.length = nT)
    (hnP : nP < B55) (hnT : nT < B55) (hnC : nC < B55)
    (rcs : List IndRecRec) (pR eRs : USize) (hpR : scanIndRecs b pR = .ok rcs eRs) (hnR : rcs.length < B55)
    (ob oR0 X : Nat) (hob : C0.H.length ≤ oR0) (hoR : ob + nT ≤ oR0) (hXR : oR0 + 1 + rcs.length ≤ X) :
    ∀ n Ri (H : List (BitVec 64)), rcs.length - Ri = n → Ri ≤ rcs.length → C0.H <+: H → X ≤ H.length →
      (∀ i (hi : i < nT), ∃ o, X ≤ o ∧ H[ob + 1 + i]? = some (cellA C0 o) ∧
        H[o + 1]? = some (Enc.idxW (Ts[i]'(by omega))) ∧ H[o + 3]? = some (Enc.idxW (tyhs[i]'(by omega)))) →
      SpecR (Inv (σ := σ) (ctxH C0 H) s (recEnvG (ctxH C0 H) bufJ b.size jN jE cap pR.toNat Ri rcs.length nT nC nP ob oR0 ns)
          [] (ctxLocals ++ recLG)) (recCoreG C0) s (pure ())
        (RecPostG (ctxH C0 H) s st Ts tyhs nP nT nC ns rcs oR0 X Ri) := by
  have hplat := hbuf.plat
  have hpRb : pR.toNat ≤ b.size := Nat.le_of_lt (objListOpen_pos hplat (by rw [← scanIndRecs_objList]; exact hpR))
  intro n
  induction n with
  | zero =>
    intro Ri H hn hRi hp hX hcell
    have hRi' : Ri = rcs.length := by omega
    subst hRi'
    obtain ⟨-, -, -, -, -, -, gR, gN, -, -, -, -, -, -⟩ := recEnvG_get (ctxH C0 H) bufJ b.size jN jE cap pR.toNat rcs.length
      rcs.length nT nC nP ob oR0 ns
    unfold recCoreG
    refine specR_ifI _ _ (sev_lower_nat _ ilRi ilNr _ _ gR gN (by unfold B55 at hnR; omega) (by unfold B55 at hnR; omega))
      (fun hw => absurd (bw_ne0 hw) (Nat.lt_irrefl _)) (fun _ => ?_)
    exact specR_returnI (.const 0) 0 rfl (fun u hu => ⟨rfl, H, sr_of_eq hu.sr rfl rfl rfl rfl, Nat.le_refl _,
      fun c v hc _ => hc, fun j hj hjn => absurd hjn (by omega)⟩)
  | succ n ih =>
    intro Ri H hn hRi hp hX hcell
    have hRn : Ri < rcs.length := by omega
    obtain ⟨gBA, gBN, gTN, gTE, gC, gRp, gR, gN, gNt, gNc, gP, gOT, gOR, gNs⟩ := recEnvG_get (ctxH C0 H) bufJ b.size jN jE
      cap pR.toNat Ri rcs.length nT nC nP ob oR0 ns
    unfold recCoreG
    refine specR_ifI _ _ (sev_lower_nat _ ilRi ilNr _ _ gR gN (by unfold B55 at hnR; omega) (by unfold B55 at hnR; omega))
      (fun _ => ?_) (fun hw => absurd hRn (bw_eq0 hw))
    have hD : ∀ x ∈ recLG, x ∈ ctxLocals ++ recLG := fun x hx => by simp [hx]
    have hokH := ctxOK_H hok H
    have hbufH := bufOK_prefix hbuf hp
    refine specR_scan4 hokH bufJ b hbufH ilRq fIndRecsAt ilRpz (vv ilRi) _ pR.toNat Ri _ (hD ilRq (by simp [recLG]))
      cc.recsAt gBA gBN gRp (by simpa [sev, vv] using gR)
      (fun u hb hu l1 l2 l3 l4 => indRecAt_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) pR eRs rcs hpR Ri
        (by unfold B55 at hnR; omega) l1 l2 l3 l4) (fun wq hq => ?_)
    obtain ⟨qR, eR, rfl, hqR, hsR⟩ := hq hRn
    let Γ0 : Env := (ilRq, BitVec.ofNat 64 qR.toNat) ::
      recEnvG (ctxH C0 H) bufJ b.size jN jE cap pR.toNat Ri rcs.length nT nC nP ob oR0 ns
    have g0 : ∀ y, y ≠ ilRq → Γ0.get y =
        (recEnvG (ctxH C0 H) bufJ b.size jN jE cap pR.toNat Ri rcs.length nT nC nP ob oR0 ns).get y := fun y h => by
      simp only [Γ0, ConPanqueque.T.Env.get_cons, ite_eq_right h]
    refine recBodyG_spec (ctxH C0 H) hokH (cc.toH H) ⟨ac.cmp, ac.self⟩ hrL hcX hcNP s Γ0 _ (fun x hx => hD x (by simp [recLG, hx])) st
      jN jE cap bufJ b (tblRel_prefix hreln hp) (tblRel_prefix hrele hp) hcap hcapN hbufH Ts tyhs nP nT nC ns hTl hyl
      rcs[Ri] qR eR hqR hsR hnP hnT hnC ob oR0 Ri (by show oR0 + 1 + Ri < H.length; omega) (by unfold B55 at *; omega)
      (fun i hi => let ⟨o, _, h1, h2, h3⟩ := hcell i hi; ⟨o, h1, h2, h3⟩)
      ((g0 _ (by decide)).trans gBA) ((g0 _ (by decide)).trans gBN) ((g0 _ (by decide)).trans gTN)
      ((g0 _ (by decide)).trans gTE) ((g0 _ (by decide)).trans gC) (by simp [Γ0, Env.get_cons])
      ((g0 _ (by decide)).trans gP) ((g0 _ (by decide)).trans gNt) ((g0 _ (by decide)).trans gNc)
      ((g0 _ (by decide)).trans gOT) ((g0 _ (by decide)).trans gOR) ((g0 _ (by decide)).trans gR)
      ((g0 _ (by decide)).trans gNs) _
      (fun H1 Γ' o hpres hlen1 ho hslot hrc hrok hrall hΓ => ?_)
    have hpres1 : ∀ c v, H[c]? = some v → c ≠ oR0 + 1 + Ri → H1[c]? = some v := hpres
    have hp1 : C0.H <+: H1 := prefix_of_agree (by have := hp.length_le; simp only [ctxH] at hlen1; omega)
      (fun c hc => by
        have hv : H[c]? = C0.H[c]? := by obtain ⟨r, hr⟩ := hp; rw [← hr, List.getElem?_append_left hc]
        obtain ⟨v, hv'⟩ : ∃ v, C0.H[c]? = some v := ⟨C0.H[c], List.getElem?_eq_getElem hc⟩
        rw [hv', hpres1 c v (by rw [hv, hv']) (by omega)])
    have look : ∀ y, y ∉ recLG → Γ'.get y =
        (recEnvG (ctxH C0 H) bufJ b.size jN jE cap pR.toNat Ri rcs.length nT nC nP ob oR0 ns).get y := fun y hy => by
      rw [hΓ y (fun h => hy (by simp [recLG, h]))]; exact g0 y (fun e => hy (by rw [e]; simp [recLG]))
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) rfl ?_
    refine specR_protoCall (C := ctxH (ctxH C0 H) H1) ilZ fRecLoop recPsG (by decide) recLG (recCoreG C0)
      (recArgsG (.op .add [vv ilRi, .const 1]))
      (recValsG (ctxH C0 H1) bufJ b.size jN jE cap pR.toNat (Ri + 1) rcs.length nT nC nP ob oR0 ns) rfl
      (by simp [recLG, recModsG]) hcR ?_
      (recLG_none (ctxH C0 H1) bufJ b.size jN jE cap pR.toNat (Ri + 1) rcs.length nT nC nP ob oR0 ns)
      (RecPostG (ctxH C0 H1) s st Ts tyhs nP nT nC ns rcs oR0 X (Ri + 1))
      (fun _ _ _ _ _ ⟨h0, H'', h1, h2⟩ => ⟨h0, H'', sr_of_eq h1 rfl rfl rfl rfl, h2⟩)
      (ih (Ri + 1) H1 (by omega) (by omega) hp1 (by simp only [ctxH] at hlen1; omega)
        (fun i hi => let ⟨o, hXo, h1, h2, h3⟩ := hcell i hi
          ⟨o, hXo, hpres1 _ _ h1 (by omega), hpres1 _ _ h2 (by omega), hpres1 _ _ h3 (by omega)⟩))
      (fun _ _ s'' H'' => s'' = s ∧ RecFactsG (ctxH C0 H1) s st Ts tyhs nP nT nC ns rcs oR0 X (Ri + 1) H'')
      (fun a w s'' u ⟨h0, H'', h1, h2⟩ => ⟨H'', ⟨h0, h2⟩, by rw [h0]; exact h1⟩) ?_
    · simp only [EvAll, recArgsG, recValsG, sev, vv]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · rw [look _ (by decide)]; exact gBA
      · rw [look _ (by decide)]; exact gBN
      · rw [look _ (by decide)]; exact gTN
      · rw [look _ (by decide)]; exact gTE
      · rw [look _ (by decide)]; exact gC
      · rw [look _ (by decide)]; exact gRp
      · rw [look _ (by decide), gR]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      · rw [look _ (by decide)]; exact gN
      · rw [look _ (by decide)]; exact gNt
      · rw [look _ (by decide)]; exact gNc
      · rw [look _ (by decide)]; exact gP
      · rw [look _ (by decide)]; exact gOT
      · rw [look _ (by decide)]; exact gOR
      · rw [look _ (by decide)]; exact gNs
    · intro a w s'' H'' ⟨h0, hl2, hpres2, hall2⟩
      subst s''
      refine specR_returnI (vv ilZ) w (by simp [sev, vv, ConPanqueque.T.Env.get_cons]) (fun u hu => ?_)
      have hl1 : H.length ≤ H1.length := hlen1
      have hl2' : H1.length ≤ H''.length := hl2
      have hpres2' : ∀ c v, H1[c]? = some v → (c < oR0 + 1 + (Ri + 1) ∨ oR0 + 1 + rcs.length ≤ c) →
          H''[c]? = some v := hpres2
      refine ⟨rfl, H'', sr_of_eq hu.sr rfl rfl rfl rfl, by show H.length ≤ H''.length; omega,
        fun c v hc hcr => hpres2' c v (hpres1 c v hc (by omega)) (by omega), fun j hj hjn => ?_⟩
      by_cases e : j = Ri
      · subst e
        refine ⟨o, by have : H.length ≤ o := ho; omega,
          hpres2' _ _ hslot (by omega), rcie_keep (rcie_mono hrc (by show X ≤ H.length; omega))
            (fun c hc v hv => hpres2' c v hv (Or.inr (by omega))), hrok, hrall⟩
      · exact hall2 j (by omega) hjn

end ConPanqueque.Front
