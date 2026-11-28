import ConPanqueque.Front.IndLineE
import ConPanqueque.Front.IndGTwin

/-! # The inductive line, general: one constructor at a running offset

`ctorBodyG`: as `ctorBody`, but constructor record `G` of the block (`fIndCtorsAt`) is the type's `J`-th
(its name against slot `J` of the type's name block, its `cidx` against `J`), and its pointer goes to slot
`G + 2` of the pointer block at `ilOB`.  `indCtorLoopG` repeats it for the type's constructors. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan
open ConLeche.Frontend (IdTable CVRec scanNatList IndTypeRec IndCtorRec IndRecRec RuleRec scanIndCtors scanIndCtor)

set_option autoImplicit false

variable {σ : Type}

def ilG := ofString "il_g"

def ctorTailG (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo ilA (fIcF 4) [vv kBA, vv kBN, vv ilQ])
  (.ite (.cmp .lower (vv ilA) (.const b55W))
    (.seq (callTo ilB (fIcF 3) [vv kBA, vv kBN, vv ilQ])
    (.ite (.cmp .lower (vv ilB) (.const b55W))
      (.seq (.assign .local ilY (.op .add [vv ilP, vv ilB]))
      (.ite (.cmp .notEqual (vv ilT) (vv ilY)) hang
      (allocWr C ilR [.const 4, vv fy, vv kKA0, vv fz, vv ilA, vv ilB, vv ilTh]
        (.seq (.store (slotE ilOB ilG 2) (vv ilR)) rest)))) hang)) hang)

def ctorBodyG (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo ilQ fIndCtorsAt [vv kBA, vv kBN, vv ilCp, vv ilG])
  (.seq (callTo fU (fIcF 2) [vv kBA, vv kBN, vv ilQ])
  (.seq (callTo fW3 (fIcF 5) [vv kBA, vv kBN, vv ilQ])
  (.seq (callTo fV2 (fIcF 1) [vv kBA, vv kBN, vv ilQ])
  (cvP C
   (.seq (.assign .local ilA (.load .one (slotE ilCB ilJ 1)))
   (.ite (.cmp .notEqual (vv fy) (vv ilA)) hang
   (.seq (callTo ilX (fIcF 6) [vv kBA, vv kBN, vv ilQ])
   (.ite (.op .and [.cmp .notEqual (vv ilX) (.const sentW), .cmp .notEqual (vv ilX) (vv ilJ)]) hang
   (.seq (callTo ilX (fIcF 7) [vv kBA, vv kBN, vv ilQ])
   (.seq inductChk (ctorTailG C rest)))))))))))

theorem ctorBodyG_spec {α : Type} (C : Ctx) (hok : CtxOK C) (cc : ILCodes σ C)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ ctorMods, x ∈ D)
    (st : StateD) (jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C.H jN cap st.names) (hrele : TblRel C.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C bufJ b)
    (t : IndTypeRec) (cts : List IndCtorRec) (T : NIdx) (pC eC : USize) (hpC : scanIndCtors b pC = .ok cts eC)
    (J G : Nat) (hJ : J < t.ctors.length) (hG : G < cts.length) (hJG : J ≤ G) (hnC : cts.length < B55) (hnP : t.numParams < B55)
    (cb ob : Nat) (hcb : BlkAt C.H cb (tWords st.names t.ctors))
    (hslot : ob + 2 + G < C.H.length)
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hTN : Γ.get fTN = some (cellA C jN)) (hTE : Γ.get fTE = some (cellA C jE))
    (hC : Γ.get fCap = some (BitVec.ofNat 64 cap)) (hCp : Γ.get ilCp = some (BitVec.ofNat 64 pC.toNat))
    (hJw : Γ.get ilJ = some (BitVec.ofNat 64 J)) (hGw : Γ.get ilG = some (BitVec.ofNat 64 G)) (hCB : Γ.get ilCB = some (cellA C cb))
    (hOB : Γ.get ilOB = some (cellA C ob)) (hTh : Γ.get ilTh = some (Enc.idxW T))
    (hP : Γ.get ilP = some (BitVec.ofNat 64 t.numParams))
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (rest : ProgHOL 64)
    (hk : ∀ (H' : List (BitVec 64)) (Γ' : Env) (o : Nat),
      (∀ c v, C.H[c]? = some v → c ≠ ob + 2 + G → H'[c]? = some v) → C.H.length ≤ H'.length →
      C.H.length ≤ o → H'[ob + 2 + G]? = some (cellA C o) →
      RCIE C.H.length C H' o (.ctorInfo (cvOfD st cts[G].cv) cts[G].numParams cts[G].numFields T) →
      CtorOK st s t T cts[G] J ((st.names.get? (t.ctors[J]'(by omega))).getD default) →
      (∀ y, y ∉ ctorMods → Γ'.get y = Γ.get y) →
      SpecR (Inv (ctxH C H') s Γ' [] D) rest s m R) :
    SpecR (Inv (σ := σ) C s Γ M D) (ctorBodyG C rest) s m R := by
  have hplat := hbuf.plat
  have hsmall := hbuf.small
  have hpCb : pC.toNat ≤ b.size := Nat.le_of_lt (objListOpen_pos hplat (by rw [← scanIndCtors_objList]; exact hpC))
  unfold ctorBodyG
  refine specR_scan4 hok bufJ b hbuf ilQ fIndCtorsAt ilCp (vv ilG) _ pC.toNat G _ (hD ilQ (by simp [ctorMods]))
    cc.ctorsAt hBA hBN hCp (by simpa [sev, vv] using hGw)
    (fun u hb hu l1 l2 l3 l4 => indCtorAt_sound u _ b hplat hb (cc.sc u hu) (cc.ic u hu) pC eC cts hpC G
      (by unfold B55 at hnC; omega) l1 l2 l3 l4) (fun wq hq => ?_)
  obtain ⟨q, e', rfl, hqb, hsq⟩ := hq hG
  refine specR_scan3 hok bufJ b hbuf fU (fIcF 2) ilQ _ q.toNat _ (hD fU (by simp [ctorMods]))
    (cc.ctorF 2 (by decide)) (by envg; exact hBA) (by envg; exact hBN) (by envg)
    (fun u hb hu l1 l2 l3 => indCtorField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 2 (by decide) _ e' hsq)
    (fun w2 hw2 => ?_)
  simp only [IndCtorField] at hw2; subst hw2
  refine specR_scan3 hok bufJ b hbuf fW3 (fIcF 5) ilQ _ q.toNat _ (hD fW3 (by simp [ctorMods]))
    (cc.ctorF 5 (by decide)) (by envg; exact hBA) (by envg; exact hBN) (by envg)
    (fun u hb hu l1 l2 l3 => indCtorField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 5 (by decide) _ e' hsq)
    (fun w5 hw5 => ?_)
  simp only [IndCtorField] at hw5; subst hw5
  refine specR_scan3 hok bufJ b hbuf fV2 (fIcF 1) ilQ _ q.toNat _ (hD fV2 (by simp [ctorMods]))
    (cc.ctorF 1 (by decide)) (by envg; exact hBA) (by envg; exact hBN) (by envg)
    (fun u hb hu l1 l2 l3 => indCtorField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 1 (by decide) _ e' hsq)
    (fun w1 hw1 => ?_)
  simp only [IndCtorField] at hw1
  refine cvP_spec C hok cc.nc cc.cN cc.cI s _ M D (fun x hx => hD x (by simp [ctorMods, hx])) st jN jE cap bufJ b
    hreln hrele hcap hcapN hbuf cts[G].cv w1 hw1 (by envg; exact hTN) (by envg; exact hTE) (by envg; exact hC)
    (by envg) (by envg) (by envg) (by envg; exact hBA) (by envg; exact hBN) _
    (fun H1 ol Γ1 nmh tyh n hp1 hol hblk hnm hty hlps hlpl hn hrun hden h1y h1z h1T h1K h1k => ?_)
  -- the ctors[J] handle
  have g1 : ∀ y, y ∉ cvMods → y ∉ [fV2, fW3, fU, ilQ] → Γ1.get y = Γ.get y := fun y hy hy' => by
    rw [h1k y hy]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
    simp only [ConPanqueque.T.Env.get_cons, ite_eq_right hy'.1, ite_eq_right hy'.2.1, ite_eq_right hy'.2.2.1,
      ite_eq_right hy'.2.2.2]
  have hJc : J < t.ctors.length := hJ
  have hcbJ : (ctxH C H1).H[cb + 1 + J]? = some (Enc.idxW ((st.names.get? t.ctors[J]).getD default)) := by
    have := hcb.2 J (by simpa [tWords] using hJc)
    rw [tWords_get _ _ J hJc] at this
    exact getElem?_prefix hp1 this
  refine specR_heapLoadV ilA (slotE ilCB ilJ 1) (cb + 1 + J) _ hcbJ (hD ilA (by simp [ctorMods]))
    (by rw [show cb + 1 + J = cb + 1 + J from rfl]
        exact sev_slot Γ1 (ctxH C H1) ilCB ilJ cb J 1 (by rw [g1 _ (by decide) (by decide)]; exact hCB)
          (by rw [g1 _ (by decide) (by decide)]; exact hJw) (by unfold B55 at hnC; omega)) ?_
  refine specR_eqGuardI fy ilA (Enc.idxW nmh) (Enc.idxW ((st.names.get? t.ctors[J]).getD default))
    (by envg; exact h1y) (by envg) (fun heq => ?_)
  have hnmJ : nmh = (st.names.get? t.ctors[J]).getD default := Enc.idxW_inj heq
  -- cidx
  refine specR_scan3 (ctxOK_H hok H1) bufJ b (bufOK_prefix hbuf hp1) ilX (fIcF 6) ilQ _ q.toNat _
    (hD ilX (by simp [ctorMods])) (cc.ctorF 6 (by decide)) (by envg; rw [g1 _ (by decide) (by decide)]; exact hBA)
    (by envg; rw [g1 _ (by decide) (by decide)]; exact hBN) (by envg; rw [h1k ilQ (by decide)]; envg)
    (fun u hb hu l1 l2 l3 => indCtorField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 6 (by decide) _ e' hsq)
    (fun w6 hw6 => ?_)
  simp only [IndCtorField] at hw6
  have hX6 : Env.get ((ilX, w6) :: (ilA, Enc.idxW ((st.names.get? t.ctors[J]).getD default)) :: Γ1) ilX = some w6 := by
    envg
  have hJ6 : Env.get ((ilX, w6) :: (ilA, Enc.idxW ((st.names.get? t.ctors[J]).getD default)) :: Γ1) ilJ =
      some (BitVec.ofNat 64 J) := by envg; rw [g1 _ (by decide) (by decide)]; exact hJw
  refine specR_ifI _ (bw (w6 ≠ sentW ∧ w6 ≠ BitVec.ofNat 64 J)) (by
      show (do let x ← sev _ (.cmp .notEqual (vv ilX) (.const sentW))
               let y ← sev _ (.cmp .notEqual (vv ilX) (vv ilJ)); pure (x &&& y)) = _
      rw [sev_ne_c _ ilX w6 sentW hX6, sev_ne_v _ ilX ilJ w6 _ hX6 hJ6]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, bw_and]) (fun _ => specR_hangI) (fun hw => ?_)
  have hcidx : cts[G].cidx = none ∨ cts[G].cidx = some J := by
    have hn := bw_eq0 hw
    cases hc : cts[G].cidx with
    | none => exact Or.inl rfl
    | some ci =>
      rw [hc] at hw6; subst hw6
      have : optWord (some ci) = BitVec.ofNat 64 J :=
        Classical.byContradiction fun hne => hn ⟨optWord_ne ci, hne⟩
      simp only [optWord] at this
      exact Or.inr (by rw [natW_eq_small (by unfold B55 at hnC ⊢; omega) this])
  -- induct
  refine specR_scan3 (ctxOK_H hok H1) bufJ b (bufOK_prefix hbuf hp1) ilX (fIcF 7) ilQ _ q.toNat _
    (hD ilX (by simp [ctorMods])) (cc.ctorF 7 (by decide)) (by envg; rw [g1 _ (by decide) (by decide)]; exact hBA)
    (by envg; rw [g1 _ (by decide) (by decide)]; exact hBN) (by envg; rw [h1k ilQ (by decide)]; envg)
    (fun u hb hu l1 l2 l3 => indCtorField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 7 (by decide) _ e' hsq)
    (fun w7 hw7 => ?_)
  simp only [IndCtorField] at hw7
  let Γ6 : Env := (ilX, w7) :: (ilX, w6) :: (ilA, Enc.idxW ((st.names.get? t.ctors[J]).getD default)) :: Γ1
  let Γ7 : Env := (ilY, Enc.idxW T) :: Γ6
  have g6 : ∀ y, y ∉ ctorMods → Γ6.get y = Γ.get y := fun y hy => by
    simp only [ctorMods, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ6, ConPanqueque.T.Env.get_cons, ite_eq_right hy.1.2.2.2.2.2.1, ite_eq_right hy.1.2.2.2.2.1]
    exact g1 y hy.2
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hy.1.2.2.2.1, hy.1.2.2.1, hy.1.2.1, hy.1.1⟩)
  have g7 : ∀ y, y ∉ ctorMods → Γ7.get y = Γ.get y := fun y hy => by
    have : y ≠ ilY := fun e => hy (by rw [e]; simp [ctorMods])
    simp only [Γ7, ConPanqueque.T.Env.get_cons, ite_eq_right this]; exact g6 y hy
  have hTh6 : Γ6.get ilTh = some (Enc.idxW T) := by rw [g6 _ (by decide)]; exact hTh
  refine specR_step (Q := fun u => (∀ iw, cts[G].induct = some iw → st.names.get? iw = some T) ∧
    Inv (ctxH C H1) s Γ7 [] D u) ?_ (specR_factI fun hind => ?_)
  · unfold inductChk
    refine step_ifI _ _ (sev_eq_c' Γ6 ilX w7 sentW (by simp only [Γ6]; envg)) (fun hw => ?_) (fun hw => ?_)
    · have he : w7 = sentW := Classical.byContradiction fun hne => by simp [bw, hne] at hw
      refine step_mono (step_assignI ilY (vv ilTh) (Enc.idxW T) (hD ilY (by simp [ctorMods]))
        (by simp only [sev, vv]; exact hTh6)) (fun u hu => hu) (fun u hu => ⟨fun iw hiw => ?_, hu⟩)
      rw [hiw] at hw7; exact absurd (hw7.symm.trans he) (optWord_ne iw)
    · have hne : w7 ≠ sentW := fun he => by simp [bw, he] at hw
      cases hi : cts[G].induct with
      | none => rw [hi] at hw7; exact absurd hw7 hne
      | some iw =>
        rw [hi] at hw7
        refine step_tblGetI ilY (hD ilY (by simp [ctorMods])) jN cap st.names (tblRel_prefix hreln hp1) hcap
          (vv fTN) (vv fCap) (vv ilX) (by simp only [sev, vv]; rw [g6 _ (by decide)]; exact hTN)
          (by simp only [sev, vv]; rw [g6 _ (by decide)]; exact hC) _ (natW_lt64 iw)
          (by simp only [sev, vv, Γ6]; envg; rw [hw7]; rfl) (fun h hh => ?_)
        refine step_ifI _ _ (sev_ne_v _ ilY ilTh (Enc.idxW h) (Enc.idxW T) (by envg)
          (by envg; exact hTh6)) (fun _ => step_hangI) (fun hw' => ?_)
        have hhT : h = T := Enc.idxW_inj (Classical.byContradiction fun hne => by simp [bw, hne] at hw')
        subst hhT
        refine step_mono step_skipI (fun u hu => hu) (fun u hu => ⟨fun iw' hiw' => ?_, inv_env_mono hu
          (fun x v hx => by
            simp only [Γ7, ConPanqueque.T.Env.get_cons] at hx ⊢
            by_cases e : x = ilY
            · simp only [e, ite_true] at hx ⊢; exact hx
            · simp only [e, ite_false] at hx ⊢; exact hx)⟩)
        simp only [Option.some.injEq] at hiw'; rw [← hiw']
        exact get_capped (tblRel_prefix hreln hp1) hcapN iw h hh
  -- counts and the record
  unfold ctorTailG
  refine specR_scan3 (ctxOK_H hok H1) bufJ b (bufOK_prefix hbuf hp1) ilA (fIcF 4) ilQ _ q.toNat _
    (hD ilA (by simp [ctorMods])) (cc.ctorF 4 (by decide)) (by rw [g7 _ (by decide)]; exact hBA)
    (by rw [g7 _ (by decide)]; exact hBN) (by simp only [Γ7, Γ6]; envg; rw [h1k ilQ (by decide)]; envg)
    (fun u hb hu l1 l2 l3 => indCtorField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 4 (by decide) _ e' hsq)
    (fun w4 hw4 => ?_)
  simp only [IndCtorField] at hw4; subst hw4
  refine specR_ltGuardI ilA (Scan.natW cts[G].numParams) b55W (by envg) (fun hl4 => ?_)
  obtain ⟨hnp, hnpw⟩ := natW_small (by rw [b55W_toNat] at hl4; exact hl4)
  refine specR_scan3 (ctxOK_H hok H1) bufJ b (bufOK_prefix hbuf hp1) ilB (fIcF 3) ilQ _ q.toNat _
    (hD ilB (by simp [ctorMods])) (cc.ctorF 3 (by decide)) (by envg; rw [g7 _ (by decide)]; exact hBA)
    (by envg; rw [g7 _ (by decide)]; exact hBN) (by simp only [Γ7, Γ6]; envg; rw [h1k ilQ (by decide)]; envg)
    (fun u hb hu l1 l2 l3 => indCtorField_sound u _ b hplat hb (cc.sc u hu) q hqb l1 l2 l3 3 (by decide) _ e' hsq)
    (fun w3 hw3 => ?_)
  simp only [IndCtorField] at hw3; subst hw3
  refine specR_ltGuardI ilB (Scan.natW cts[G].numFields) b55W (by envg) (fun hl3 => ?_)
  obtain ⟨hnf, hnfw⟩ := natW_small (by rw [b55W_toNat] at hl3; exact hl3)
  rw [hnpw, hnfw]
  unfold B55 at hnP hnp hnf hn
  refine specR_assignI ilY (.op .add [vv ilP, vv ilB]) (BitVec.ofNat 64 (t.numParams + cts[G].numFields))
    (hD ilY (by simp [ctorMods])) (by
      simp only [sev, vv]
      rw [show Env.get ((ilB, BitVec.ofNat 64 cts[G].numFields) :: (ilA, BitVec.ofNat 64 cts[G].numParams) :: Γ7) ilP =
        some (BitVec.ofNat 64 t.numParams) by envg; rw [g7 _ (by decide)]; exact hP]
      simp only [ConPanqueque.T.Env.get_cons, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) ?_
  refine specR_eqGuardI ilT ilY (BitVec.ofNat 64 n) (BitVec.ofNat 64 (t.numParams + cts[G].numFields))
    (by simp only [Γ7, Γ6]; envg; exact h1T) (by envg) (fun hnn => ?_)
  have hnn' : n = t.numParams + cts[G].numFields := ofNat_inj64 (by omega) (by omega) hnn
  subst hnn'
  -- the record
  have hcv := cvOfD_eq st cts[G].cv nmh tyh hnm hty
  let E : Env := (ilY, BitVec.ofNat 64 (t.numParams + cts[G].numFields)) ::
    (ilB, BitVec.ofNat 64 cts[G].numFields) :: (ilA, BitVec.ofNat 64 cts[G].numParams) :: Γ7
  have gE : ∀ y, y ∉ ctorMods → E.get y = Γ.get y := fun y hy => by
    simp only [ctorMods, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [E, ConPanqueque.T.Env.get_cons, ite_eq_right hy.1.2.2.2.2.2.2.1, ite_eq_right hy.1.2.2.2.2.2.2.2.1,
      ite_eq_right hy.1.2.2.2.2.1]
    have := g7 y (by simp only [ctorMods, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hy)
    exact this
  have hEth : E.get ilTh = some (Enc.idxW T) := by rw [gE _ (by decide)]; exact hTh
  have hEy : E.get fy = some (Enc.idxW nmh) := by simp only [E, Γ7, Γ6]; envg; exact h1y
  have hEz : E.get fz = some (Enc.idxW tyh) := by simp only [E, Γ7, Γ6]; envg; exact h1z
  have hEk : E.get kKA0 = some (cellA C ol) := by simp only [E, Γ7, Γ6]; envg; exact h1K
  refine specR_allocWrI (ctxH C H1) (ctxOK_H hok H1) ilR (hD ilR (by simp [ctorMods]))
    [.const 4, vv fy, vv kKA0, vv fz, vv ilA, vv ilB, vv ilTh]
    [BitVec.ofNat 64 4, Enc.idxW nmh, cellA C ol, Enc.idxW tyh, BitVec.ofNat 64 cts[G].numParams,
      BitVec.ofNat 64 cts[G].numFields, Enc.idxW T] rfl (by simp) (fun v i hi => ?_) (fun H2 r hp2 hr1 hr2 hrw => ?_)
  · have gv : ∀ y, y ≠ ilR → Env.get ((ilR, v) :: E) y = E.get y := fun y h => by
      simp only [ConPanqueque.T.Env.get_cons, ite_eq_right h]
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getD_cons_succ, List.getD_cons_zero, sev, vv]
    · rfl
    · rw [gv _ (by decide)]; exact hEy
    · rw [gv _ (by decide)]; exact hEk
    · rw [gv _ (by decide)]; exact hEz
    · rw [gv _ (by decide)]; simp only [E]; envg
    · rw [gv _ (by decide)]; simp only [E]; envg
    · rw [gv _ (by decide)]; exact hEth
  have hH12 : H1.length ≤ H2.length := hp2.length_le
  have hCH1 : C.H.length ≤ H1.length := hp1.length_le
  have hr1' : H1.length ≤ r := hr1
  refine specR_heapStoreI (C := ctxH (ctxH C H1) H2) (ctxOK_H hok H2) (slotE ilOB ilG 2) (vv ilR) (ob + 2 + G)
    (by show ob + 2 + G < H2.length; omega) (cellA C r)
    (sev_slot _ (ctxH (ctxH C H1) H2) ilOB ilG ob G 2
      (by rw [ConPanqueque.T.Env.get_cons, ite_eq_right (by decide), gE _ (by decide)]; exact hOB)
      (by rw [ConPanqueque.T.Env.get_cons, ite_eq_right (by decide), gE _ (by decide)]; exact hGw)
      (by unfold B55 at hnC; omega))
    (by simp only [sev, vv, ConPanqueque.T.Env.get_cons, ite_true]; rfl) ?_
  have hnmJ' : st.names.get? cts[G].cv.name = some ((st.names.get? t.ctors[J]).getD default) := by
    rw [hnm, hnmJ]
  refine hk (H2.set (ob + 2 + G) (cellA C r)) _ r (fun c v hc hne => ?_) (by simp; omega) (by omega)
    (by simp [List.getElem?_set]; omega) ?_ ⟨hnmJ', hcidx, hind, ⟨tyh, hty, hrun, hden⟩, ?_, hlpl, hnp, hnf, hn⟩
    (fun y hy => by
      rw [ConPanqueque.T.Env.get_cons, ite_eq_right (fun e => hy (by rw [e]; simp [ctorMods]))]; exact gE y hy)
  · rw [List.getElem?_set, ite_eq_right (by omega)]; exact getElem?_prefix (hp1.trans hp2) hc
  · refine rcie_keep (rcie_ctor C.H.length C H2 r ol (cvOfD st cts[G].cv) _ _ T (by omega) hol
      (by omega) (by omega) (fun i hi => ?_) ?_) (keepsAbove_set_lt (by omega) _)
    · rw [hcv]; have := hrw i (by simpa using hi); simpa using this
    · rw [tWords_cvOfD]; exact blkAt_mono hblk hp2
  · intro x hx
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hx
    rw [← e]; exact hlps j hj


def fCtorLoopG := ofString "indCtorLoopG"

def ctorPsG : List MlS := [kBA, kBN, fTN, fTE, fCap, ilCp, ilJ, ilG, ilNc, ilCB, ilOB, ilTh, ilP]
def ctorLG : List MlS := ilZ :: ctorMods

def ctorArgsG (eJ eG eN : ExpHOL 64) : List (ExpHOL 64) :=
  [vv kBA, vv kBN, vv fTN, vv fTE, vv fCap, vv ilCp, eJ, eG, eN, vv ilCB, vv ilOB, vv ilTh, vv ilP]

def ctorCoreG (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .lower (vv ilJ) (vv ilNc))
    (ctorBodyG C (.seq (.call (some (some (.local, ilZ), none)) fCtorLoopG
      (ctorArgsG (.op .add [vv ilJ, .const 1]) (.op .add [vv ilG, .const 1]) (vv ilNc)))
      (.return (vv ilZ))))
    (.return (.const 0))

def ctorValsG (C : Ctx) (bufJ bsz jN jE cap pC J G nL cb ob : Nat) (T : NIdx) (nP : Nat) : List (BitVec 64) :=
  [cellA C bufJ, BitVec.ofNat 64 bsz, cellA C jN, cellA C jE, BitVec.ofNat 64 cap, BitVec.ofNat 64 pC,
    BitVec.ofNat 64 J, BitVec.ofNat 64 G, BitVec.ofNat 64 nL, cellA C cb, cellA C ob, Enc.idxW T, BitVec.ofNat 64 nP]

section
variable (C : Ctx) (bufJ bsz jN jE cap pC J G nL cb ob : Nat) (T : NIdx) (nP : Nat)

abbrev ctorEnvG : Env := ctxEnv C ++ ctorPsG.zip (ctorValsG C bufJ bsz jN jE cap pC J G nL cb ob T nP)

theorem ctorEnvG_get :
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get kBA = some (cellA C bufJ) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get kBN = some (BitVec.ofNat 64 bsz) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get fTN = some (cellA C jN) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get fTE = some (cellA C jE) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get fCap = some (BitVec.ofNat 64 cap) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get ilCp = some (BitVec.ofNat 64 pC) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get ilJ = some (BitVec.ofNat 64 J) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get ilG = some (BitVec.ofNat 64 G) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get ilNc = some (BitVec.ofNat 64 nL) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get ilCB = some (cellA C cb) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get ilOB = some (cellA C ob) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get ilTh = some (Enc.idxW T) ∧
    (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get ilP = some (BitVec.ofNat 64 nP) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp +decide [ctorEnvG, ctxEnv, ctorPsG, ctorValsG, Env.get]

theorem ctorLG_none : ∀ y, y ∈ ctorLG → (ctorEnvG C bufJ bsz jN jE cap pC J G nL cb ob T nP).get y = none :=
  Knot.params_none C ctorLG ctorPsG _ (by decide) (by decide)

end

/-- After the loop from `J` (type `t`'s constructors at offset `O`, `nC` constructors in all): the twin
unchanged, an image keeping every cell outside the constructor slots `O + J …` of the pointer block, and the
type's constructors `J …` stored with their twin facts. -/
def CtorFactsG (C : Ctx) (s : AState) (st : StateD) (t : IndTypeRec) (cts : List IndCtorRec) (T : NIdx)
    (ob X O J : Nat) (H' : List (BitVec 64)) : Prop :=
  C.H.length ≤ H'.length ∧
    (∀ c v, C.H[c]? = some v → (c < ob + 2 + O + J ∨ ob + 2 + cts.length ≤ c) → H'[c]? = some v) ∧
    ∀ j (hj : J ≤ j) (hjn : j < t.ctors.length) (hg : O + j < cts.length), ∃ o, X ≤ o ∧
      H'[ob + 2 + (O + j)]? = some (cellA C o) ∧
      RCIE X C H' o (.ctorInfo (cvOfD st cts[O + j].cv) cts[O + j].numParams cts[O + j].numFields T) ∧
      CtorOK st s t T cts[O + j] j ((st.names.get? t.ctors[j]).getD default)

def CtorPostG (C : Ctx) (s : AState) (st : StateD) (t : IndTypeRec) (cts : List IndCtorRec) (T : NIdx)
    (ob X O J : Nat) : Unit → BitVec 64 → AState → PState σ → Prop :=
  fun _ _ s' u => s' = s ∧ ∃ H', SR (ctxH C H') s u ∧ CtorFactsG C s st t cts T ob X O J H'

theorem ctorCoreG_spec (C0 : Ctx) (hok : CtxOK C0) (cc : ILCodes σ C0)
    (hcL : C0.code.lookup fCtorLoopG = some (ctorPsG.map (fun p => (p, ShapeHOL.one)), prologue ctorLG (ctorCoreG C0), .one))
    (s : AState) (st : StateD) (jN jE cap bufJ : Nat) (b : ByteArray)
    (hreln : TblRel C0.H jN cap st.names) (hrele : TblRel C0.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (hcapN : cap ≤ natCap) (hbuf : BufOK C0 bufJ b)
    (t : IndTypeRec) (cts : List IndCtorRec) (T : NIdx) (pC eC : USize) (hpC : scanIndCtors b pC = .ok cts eC)
    (hnC : cts.length < B55) (hnP : t.numParams < B55) (O : Nat) (hOL : O + t.ctors.length ≤ cts.length)
    (cb ob X : Nat) (hob : C0.H.length ≤ ob) (hXH : ob + 2 + cts.length ≤ X) (hcbX : X ≤ cb) :
    ∀ n J (H : List (BitVec 64)), t.ctors.length - J = n → J ≤ t.ctors.length → C0.H <+: H →
      BlkAt H cb (tWords st.names t.ctors) → X ≤ H.length →
      SpecR (Inv (σ := σ) (ctxH C0 H) s (ctorEnvG (ctxH C0 H) bufJ b.size jN jE cap pC.toNat J (O + J) t.ctors.length
          cb ob T t.numParams) [] (ctxLocals ++ ctorLG)) (ctorCoreG C0) s (pure ())
        (CtorPostG (ctxH C0 H) s st t cts T ob X O J) := by
  intro n
  induction n with
  | zero =>
    intro J H hn hJ hp hcb hX
    have hJ' : J = t.ctors.length := by omega
    subst hJ'
    obtain ⟨-, -, -, -, -, -, gJ, -, gN, -⟩ := ctorEnvG_get (ctxH C0 H) bufJ b.size jN jE cap pC.toNat t.ctors.length
      (O + t.ctors.length) t.ctors.length cb ob T t.numParams
    unfold ctorCoreG
    refine specR_ifI _ _ (sev_lower_nat _ ilJ ilNc _ _ gJ gN (by unfold B55 at hnC; omega) (by unfold B55 at hnC; omega))
      (fun hw => absurd (bw_ne0 hw) (Nat.lt_irrefl _)) (fun _ => ?_)
    exact specR_returnI (.const 0) 0 rfl (fun u hu => ⟨rfl, H, sr_of_eq hu.sr rfl rfl rfl rfl, Nat.le_refl _,
      fun c v hc _ => hc, fun j hj hjn => absurd hjn (by omega)⟩)
  | succ n ih =>
    intro J H hn hJ hp hcb hX
    have hJn : J < t.ctors.length := by omega
    obtain ⟨gBA, gBN, gTN, gTE, gC, gCp, gJ, gG, gN, gCB, gOB, gTh, gP⟩ := ctorEnvG_get (ctxH C0 H) bufJ b.size jN jE
      cap pC.toNat J (O + J) t.ctors.length cb ob T t.numParams
    unfold ctorCoreG
    refine specR_ifI _ _ (sev_lower_nat _ ilJ ilNc _ _ gJ gN (by unfold B55 at hnC; omega) (by unfold B55 at hnC; omega))
      (fun _ => ?_) (fun hw => absurd hJn (bw_eq0 hw))
    have hD : ∀ x ∈ ctorMods, x ∈ ctxLocals ++ ctorLG := fun x hx => by simp [ctorLG, hx]
    refine ctorBodyG_spec (ctxH C0 H) (ctxOK_H hok H) (cc.toH H) s _ [] _ hD st jN jE cap bufJ b (tblRel_prefix hreln hp)
      (tblRel_prefix hrele hp) hcap hcapN (bufOK_prefix hbuf hp) t cts T pC eC hpC J (O + J) hJn (by omega) (by omega)
      hnC hnP cb ob hcb (by show ob + 2 + (O + J) < H.length; omega) gBA gBN gTN gTE gC gCp gJ gG gCB gOB gTh gP _
      (fun H1 Γ' o hpres hlen1 ho hslot hrc hcok hΓ => ?_)
    have hpres1 : ∀ c v, H[c]? = some v → c ≠ ob + 2 + (O + J) → H1[c]? = some v := hpres
    have hp1 : C0.H <+: H1 := prefix_of_agree (by have := hp.length_le; simp only [ctxH] at hlen1; omega)
      (fun c hc => by
        have hv : H[c]? = C0.H[c]? := by obtain ⟨r, hr⟩ := hp; rw [← hr, List.getElem?_append_left hc]
        obtain ⟨v, hv'⟩ : ∃ v, C0.H[c]? = some v := ⟨C0.H[c], List.getElem?_eq_getElem hc⟩
        rw [hv', hpres1 c v (by rw [hv, hv']) (by omega)])
    have hk1 : KeepsAbove X H H1 := fun c hc v hv => hpres1 c v hv (by omega)
    have look : ∀ y, y ∉ ctorMods → Γ'.get y =
        (ctorEnvG (ctxH C0 H) bufJ b.size jN jE cap pC.toNat J (O + J) t.ctors.length cb ob T t.numParams).get y := hΓ
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) rfl ?_
    refine specR_protoCall (C := ctxH (ctxH C0 H) H1) ilZ fCtorLoopG ctorPsG (by decide) ctorLG (ctorCoreG C0)
      (ctorArgsG (.op .add [vv ilJ, .const 1]) (.op .add [vv ilG, .const 1]) (vv ilNc))
      (ctorValsG (ctxH C0 H1) bufJ b.size jN jE cap pC.toNat (J + 1) (O + (J + 1)) t.ctors.length cb ob T t.numParams) rfl
      (by simp [ctorLG]) hcL ?_
      (ctorLG_none (ctxH C0 H1) bufJ b.size jN jE cap pC.toNat (J + 1) (O + (J + 1)) t.ctors.length cb ob T t.numParams)
      (CtorPostG (ctxH C0 H1) s st t cts T ob X O (J + 1))
      (fun _ _ _ _ _ ⟨h0, H'', h1, h2⟩ => ⟨h0, H'', sr_of_eq h1 rfl rfl rfl rfl, h2⟩)
      (ih (J + 1) H1 (by omega) (by omega) hp1 (blkAt_keep hk1 hcb hcbX) (by simp only [ctxH] at hlen1; omega))
      (fun _ _ s'' H'' => s'' = s ∧ CtorFactsG (ctxH C0 H1) s st t cts T ob X O (J + 1) H'')
      (fun a w s'' u ⟨h0, H'', h1, h2⟩ => ⟨H'', ⟨h0, h2⟩, by rw [h0]; exact h1⟩) ?_
    · simp only [EvAll, ctorArgsG, ctorValsG, sev, vv]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · rw [look _ (by decide)]; exact gBA
      · rw [look _ (by decide)]; exact gBN
      · rw [look _ (by decide)]; exact gTN
      · rw [look _ (by decide)]; exact gTE
      · rw [look _ (by decide)]; exact gC
      · rw [look _ (by decide)]; exact gCp
      · rw [look _ (by decide), gJ]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      · rw [look _ (by decide), gG]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      · rw [look _ (by decide)]; exact gN
      · rw [look _ (by decide)]; exact gCB
      · rw [look _ (by decide)]; exact gOB
      · rw [look _ (by decide)]; exact gTh
      · rw [look _ (by decide)]; exact gP
    · intro a w s'' H'' ⟨h0, hl2, hpres2, hall2⟩
      subst h0
      refine specR_returnI (vv ilZ) w (by simp [sev, vv, ConPanqueque.T.Env.get_cons]) (fun u hu => ?_)
      have hl1 : H.length ≤ H1.length := hlen1
      have hl2' : H1.length ≤ H''.length := hl2
      have hpres2' : ∀ c v, H1[c]? = some v → (c < ob + 2 + O + (J + 1) ∨ ob + 2 + cts.length ≤ c) →
          H''[c]? = some v := hpres2
      refine ⟨rfl, H'', sr_of_eq hu.sr rfl rfl rfl rfl, by show H.length ≤ H''.length; omega,
        fun c v hc hcr => hpres2' c v (hpres1 c v hc (by omega)) (by omega), fun j hj hjn hg => ?_⟩
      by_cases e : j = J
      · subst e
        refine ⟨o, by have : H.length ≤ o := ho; omega,
          hpres2' _ _ hslot (by omega), rcie_keep (rcie_mono hrc (by show X ≤ H.length; omega))
            (fun c hc v hv => hpres2' c v hv (Or.inr (by omega))), hcok⟩
      · exact hall2 j (by omega) hjn hg

end ConPanqueque.Front
