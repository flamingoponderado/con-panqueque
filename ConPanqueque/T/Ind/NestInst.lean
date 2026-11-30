import ConPanqueque.T.Ind.NestPos
import ConPanqueque.T.Ind.PiTele
import ConPanqueque.T.Ind.FamilyKey
import ConPanqueque.T.Ind.IotaRecOf
import ConPanqueque.T.LvlEqQ
import ConPanqueque.T.Ind.BlockTele
import ConRon.Bridge.Specs

/-!
# Nested positivity: a container instantiation's former (GENERAL.md §17 step 5)

`prepend(y, x)`: `prependP` as a procedure (a fresh block `x :: xs`).
`piBindersBlk(k, h)`: the twin's `piBinders k h` with the binders as a block: a fresh `[domains block, body]`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExG ConPanqueque.T.ExPre
open ConPanqueque.T.ExA ConPanqueque.T.ExSP

def ppY := ofString "pp_y"
def ppX := ofString "pp_x"
def fPrependP := ofString "prependBlk"

def ppParams : List MlS := [ppY, ppX]

def ppBody (C : Ctx) : ProgHOL 64 := prologue gaaLocals
  (.seq (.assign .local lY (vv ppY)) (prependP C ppX))

def fPbb := ofString "piBindersBlk"

def pbbBody (C : Ctx) : ProgHOL 64 :=
  prologue gaaLocals
  (.ite (.cmp .equal (vv pFu) (.const 0)) hang
    (.ite (tagIsE pH 6)
      (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq eViewP
      (.seq (.assign .local lA1 (.load .one (vv lRp)))
      (.seq (.assign .local lA2 (.load .one (.op .add [vv lRp, .const 8])))
      (.seq (.call (some (some (.local, lY), none)) fPbb [.op .sub [vv pFu, .const 1], vv lA2])
      (.seq (.assign .local lA2 (.load .one (.op .add [vv lY, .const 8])))
      (.seq (.assign .local lY (.load .one (vv lY)))
      (.seq (.call (some (some (.local, lW), none)) fPrependP [vv lY, vv lA1])
        (alloc2 C lZ (vv lW) (vv lA2) (.return (vv lZ))))))))))))
      (alloc1 C lA1 (.const 0) (alloc2 C lW (vv lA1) (vv pH) (.return (vv lW))))))

section
variable {σ : Type}

theorem pp_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ gaaLocals → (ctxEnv C ++ ppParams.zip vals).get x = none :=
  Knot.params_none C gaaLocals ppParams vals (by decide) (by decide)

/-- A fresh block `x :: xs`. -/
def PostPP (C : Ctx) (xv : BitVec 64) (xs : List (BitVec 64)) (_ : Unit) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ BlkAt H' o (xv :: xs) ∧ SR (ctxH C H') s' st

theorem postPP_locals (C : Ctx) (xv : BitVec 64) (xs : List (BitVec 64)) : ∀ a w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostPP C xv xs a w s' st → PostPP C xv xs a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, hb, hs⟩ => ⟨H', o, hp, hw, hb, sr_of_eq hs rfl rfl rfl rfl⟩

/-- **`prependBlk`**. -/
theorem pp_spec (C : Ctx) (hok : CtxOK C) (xv : BitVec 64) (xs : List (BitVec 64)) (oy : Nat) (H : List (BitVec 64))
    (hb : BlkAt H oy xs) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (ppParams.zip [cellA C oy, xv])) (ppBody C) s (pure ())
      (PostPP (ctxH C H) xv xs) := by
  refine specR_prologue (postPP_locals _ _ _) (pp_none _ _) ?_
  refine specR_assignI lY (vv ppY) (cellA C oy) (by decide) (by simp +decide [sev, Env.get, ppParams, ctxEnv]) ?_
  exact prepend_spec (ctxH C H) (ctxOK_H hok H) (H := H) ppX xv oy xs (by decide) (by simp +decide [Env.get_cons] <;> rfl)
    (by simp +decide [Env.get_cons, Env.get, ppParams, ctxEnv]) hb (by decide)
    (by simp +decide [Env.get_cons]; exact pp_none _ _ lCz (by decide)) (by decide)
    (fun H' o t hp hb' hs => ⟨H', o, hp, rfl, hb', hs⟩)

/-- The binders as a block `[domains, body]`, fewer binders than the fuel. -/
def PostPBB (C : Ctx) (k : Nat) (a : List EIdx × EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ SR (ctxH C H') s' st ∧ a.1.length < k ∧
    ∃ ob od, w = cellA C ob ∧ H'[ob]? = some (cellA C od) ∧ BlkAt H' od (a.1.map Enc.idxW) ∧
      H'[ob + 1]? = some (Enc.idxW a.2)

theorem postPBB_locals (C : Ctx) (k : Nat) : ∀ (a : List EIdx × EIdx) w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostPBB C k a w s' st → PostPBB C k a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hs, h1, h2⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, h1, h2⟩

set_option maxHeartbeats 8000000 in
/-- **`piBindersBlk`**. -/
theorem pbb_spec (C : Ctx) (hok : CtxOK C)
    (hcode : C.code.lookup fPbb = some ([(pFu, .one), (pH, .one)], pbbBody C, .one))
    (hpp : C.code.lookup fPrependP = some (ppParams.map (fun p => (p, ShapeHOL.one)), ppBody C, .one)) :
    ∀ k, k < 2 ^ 63 → ∀ (H : List (BitVec 64)) (s : AState) (h : EIdx),
      SpecR (Pre (σ := σ) (ctxH C H) s [(pFu, BitVec.ofNat 64 k), (pH, Enc.idxW h)]) (pbbBody C) s
        (piBinders k h) (PostPBB (ctxH C H) k) := by
  intro k
  induction k with
  | zero =>
    intro _ H s h
    refine specR_prologue (postPBB_locals _ _) (params_noneSP _ _ _) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun hw => absurd hw (by decide))
    exact specR_hangI
  | succ k ih =>
    intro hk H s h
    have ih' := ih (by omega)
    refine specR_prologue (postPBB_locals _ _) (params_noneSP _ _ _) ?_
    rw [piBinders]
    refine specR_ifI _ _ rfl (fun hw => ?_) (fun _ => ?_)
    · have := ofNat_ne_zero (k + 1) (by omega) (by omega)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ctxEnv] at hw; exact absurd hw this
    obtain ⟨w, hw, hiff⟩ := sev_tagIs (ctxEnv (ctxH C H) ++ [(pFu, BitVec.ofNat 64 (k + 1)), (pH, Enc.idxW h)])
      pH h (by simp +decide [ctxEnv]) 6 (by omega) (by omega)
    by_cases ht : h.tag = UInt32.ofNat 6
    case neg =>
      have hb : (h.tag == ETag.forallE) = false := by simp; intro e; exact ht e
      rw [hb]; simp only [Bool.false_eq_true, ite_false]
      refine specR_ifI _ w hw (fun e => absurd (hiff.mp e) ht) (fun _ => ?_)
      refine specR_alloc1I (ctxOK_H hok H) lA1 (.const 0) 0 (by decide) (fun _ => rfl) (fun H1 ws1 hp1 hws1 => ?_)
      have g1 := img1_get H1 ws1 (0 : BitVec 64) hws1
      have hp1' := img1_prefix H1 ws1 (0 : BitVec 64) hws1
      refine specR_alloc2I (ctxOK_H hok _) lW (vv lA1) (vv pH) (cellA C H1.length) (Enc.idxW h) (by decide)
        (fun _ => by simp +decide [sev, Env.get_cons]; rfl)
        (fun _ => by simp +decide [sev, Env.get_cons, ctxEnv]) (fun H2 ws hp2 hws => ?_)
      obtain ⟨g0, g1'⟩ := img2_get H2 ws (cellA C H1.length) (Enc.idxW h) hws
      have hp12 := (hp2 : _ <+: H2).trans (img2_prefix H2 ws (cellA C H1.length) (Enc.idxW h) hws)
      exact specR_returnI _ _ (by simp +decide [sev] <;> rfl) (fun t ht' => ⟨_, (hp1.trans hp1').trans hp12,
        sr_of_eq ht'.sr rfl rfl rfl rfl, by simp, H2.length, H1.length, rfl, g0,
        ⟨by simpa using ConPanqueque.T.Decl.get_prefix g1 hp12, fun i hi => absurd hi (by simp)⟩, g1'⟩)
    have hb : (h.tag == ETag.forallE) = true := by simp [ht]; rfl
    rw [hb]; simp only [ite_true]
    refine specR_ifI _ w hw (fun _ => ?_) (fun e => absurd (hiff.mpr ht) (by simp [e]))
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) (by simp +decide [ctxEnv]) ?_
    refine specR_viewXI ConRon.Arena.viewBind projBind h (fun vw hvw => viewBind_run h (Or.inr ht) s vw hvw)
      (by simp) (by simp +decide <;> rfl) (by simp +decide [ctxEnv] <;> rfl) (by decide) (fun vw P htg hsh => ?_)
    obtain ⟨ty, b, hpb, hwv⟩ : ∃ ty b, projBind vw = some (ty, b) ∧ encEView vw = [Enc.idxW ty, Enc.idxW b] := by
      have htT : h.tag.toNat = 6 := by rw [ht]; simp
      rw [htT] at htg
      cases vw with
      | lam ty b => exact ⟨ty, b, rfl, rfl⟩
      | forallE ty b => exact ⟨ty, b, rfl, rfl⟩
      | _ => simp [ENodeView.tagN] at htg <;> omega
    rw [hpb]; simp only
    refine specR_loadI' lA1 _ (P + 0) (P + BitVec.ofNat 64 0) (Enc.idxW ty) (by decide) (by simp +decide [sev]) rfl
      (by rw [hwv]; exact wordsAt_mem0 _ _ _ _) ?_
    refine specR_loadI' lA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev, Env.get_cons]) rfl
      (by rw [hwv]; exact wordsAt_mem1 _ _ _ _ _) ?_
    refine specR_callNIH lY fPbb [pFu, pH] [.op .sub [vv pFu, .const 1], vv lA2] (pbbBody C)
      [BitVec.ofNat 64 k, Enc.idxW b] (by decide) rfl (by decide) hcode
      ⟨by simp +decide [sev, Env.get_cons, ctxEnv]; exact ofNat_succ_sub_one k, by simp +decide [Env.get_cons], trivial⟩
      (PostPBB (ctxH C H) k) (fun r w _ H' => r.1.length < k ∧
        ∃ ob od, w = cellA C ob ∧ H'[ob]? = some (cellA C od) ∧ BlkAt H' od (r.1.map Enc.idxW) ∧
          H'[ob + 1]? = some (Enc.idxW r.2))
      (fun r w s' st ⟨H', hp, hs, h1, h2⟩ => ⟨H', hp, ⟨h1, h2⟩, hs⟩)
      (fun u hu _ hlk => fun w hw => by subst hw; exact ih' H s b _ (pre_of_lookups hu [pFu, pH] _ rfl hlk))
      (fun r wy s1 H1 hp1 ⟨hrk, ob, od, hwy, hc0, hbd, hc1⟩ => ?_)
    subst hwy
    refine UD.specR_heapLoadI' (C := ctxH C H1) lA2 _ (ob + 1) _ hc1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ob) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H1) lY (vv lY) ob _ hc0 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure (ty :: r.1, r.2)) (by obtain ⟨bs, e⟩ := r; rfl) ?_
    refine specR_callNIH (C := ctxH C H1) lW fPrependP ppParams [vv lY, vv lA1] (ppBody C)
      [cellA C od, Enc.idxW ty] (by decide) rfl (by decide) hpp
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostPP (ctxH C H1) (Enc.idxW ty) (r.1.map Enc.idxW)) (fun _ w _ H' => ∃ o, w = cellA C o ∧
        BlkAt H' o (Enc.idxW ty :: r.1.map Enc.idxW))
      (fun (a : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨H', o, hp, hw, hb', hs⟩ => ⟨H', hp, ⟨o, hw, hb'⟩, hs⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ppParams _ rfl hlk)
        (pp_spec C hok (Enc.idxW ty) (r.1.map Enc.idxW) od H1 hbd s1))
      (fun _ w s2 H2 hp2 ⟨o2, hw2, hb2⟩ => ?_)
    subst hw2
    have hp2' : H1 <+: H2 := hp2
    refine specR_alloc2I (ctxOK_H hok H2) lZ (vv lW) (vv lA2) (cellA C o2) (Enc.idxW r.2) (by decide)
      (fun _ => by simp +decide [sev, Env.get_cons])
      (fun _ => by simp +decide [sev, Env.get_cons]) (fun H3 ws hp3 hws => ?_)
    obtain ⟨g0, g1⟩ := img2_get H3 ws (cellA C o2) (Enc.idxW r.2) hws
    have hp3' := (hp3 : H2 <+: H3).trans (img2_prefix H3 ws (cellA C o2) (Enc.idxW r.2) hws)
    exact specR_returnI _ _ (by simp +decide [sev] <;> rfl) (fun t ht' => ⟨_, (hp1.trans hp2').trans hp3',
      sr_of_eq ht'.sr rfl rfl rfl rfl, by simp; omega, H3.length, o2, rfl, g0,
      by simpa using blkAt_mono hb2 hp3', g1⟩)

end


/-! ## `nestOcc` leaves the state alone -/

/-- A twin computation that leaves the state alone when it succeeds. -/
def Pres {α : Type} (m : AM α) : Prop := ∀ s r s', m s = .ok (r, s') → s' = s

theorem pres_pure {α : Type} (a : α) : Pres (pure a : AM α) := by
  intro s r s' h; simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm

theorem pres_bind {α β : Type} {m : AM α} {k : α → AM β} (hm : Pres m) (hk : ∀ a, Pres (k a)) : Pres (m >>= k) := by
  intro s r s' h
  obtain ⟨b, s1, h1, h2⟩ := ConPanqueque.T.WC.bind_ok_inv h
  rw [hk b s1 r s' h2, hm s b s1 h1]

theorem pres_fail {α : Type} (e : CheckError) : Pres (fail e : AM α) := by
  intro s r s' h; exact (ConPanqueque.T.WC.fail_ok_inv h).elim

theorem pres_view (h : EIdx) : Pres (view h) := fun s r s' hr => (ConRon.Bridge.view_run hr).1

theorem nestOccGo_pres (names : List NIdx) (lo hi : Nat) :
    ∀ fuel memo h, Pres (nestOccGo names lo hi memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; rw [nestOccGo]; exact pres_fail _
  | succ fuel ih =>
    intro memo h
    rw [nestOccGo]
    refine pres_bind (pres_view h) (fun v => ?_)
    dsimp only
    repeat (first
      | exact pres_pure _
      | exact pres_fail _
      | exact ih _ _
      | (refine pres_bind ?_ (fun _ => ?_))
      | split)

theorem nestOcc_pres (names : List NIdx) (lo hi : Nat) (e : EIdx) : Pres (nestOcc names lo hi e) := by
  unfold nestOcc; exact pres_bind (nestOccGo_pres names lo hi _ _ _) (fun _ => pres_pure _)

theorem anyM_pres {f : EIdx → AM Bool} (hf : ∀ x, Pres (f x)) : ∀ xs : List EIdx, Pres (xs.anyM f) := by
  intro xs
  induction xs with
  | nil => simp only [List.anyM]; exact pres_pure _
  | cons x xs ih =>
    simp only [List.anyM]
    refine pres_bind (hf x) (fun b => ?_)
    split <;> first | exact pres_pure _ | exact ih


/-! ## `nestInstType` -/

section NIT
open ConPanqueque.T.Knot ConPanqueque.T.Decl ConPanqueque.T.WC

def nitC := ofString "nit_c"
def nitUs := ofString "nit_us"
def nitDs := ofString "nit_ds"
def nitDn := ofString "nit_dn"
def nitMs := ofString "nit_ms"
def nitNp := ofString "nit_np"
def nitHi := ofString "nit_hi"
def nitSrt := ofString "nit_srt"
def nitNl := ofString "nit_nl"
def nitW := ofString "nit_w"
def nitQ := ofString "nit_q"
def nitT := ofString "nit_t"
def nitTy := ofString "nit_ty"
def nitR := ofString "nit_r"
def nitLw := ofString "nit_lw"
def nitLb := ofString "nit_lb"
def nitSp := ofString "nit_sp"
def nitTl := ofString "nit_tl"
def nitX := ofString "nit_x"
def nitPb := ofString "nit_pb"
def nitBb := ofString "nit_bb"
def nitE := ofString "nit_e"
def nitLv := ofString "nit_lv"
def nitOc := ofString "nit_oc"
def nitEq := ofString "nit_eq"
def nitNn := ofString "nit_nn"
def nitZ := ofString "nit_z"
def fNestInstType := ofString "nestInstType"

def nitParams : List MlS := [nitC, nitUs, nitDs, nitDn, nitMs, nitNp, nitHi, nitSrt]
def nitLocals : List MlS := [nitNl, nitW, nitQ, nitT, nitTy, nitR, nitLw, nitLb, nitSp, nitTl, nitX, nitPb, nitBb, nitE,
  nitLv, nitOc, nitEq, nitNn, nitZ, lCn, lSrc, lDst, lCi, lCz, lFl, lDh, lDt, lDg, lDi, lRp, lRn]

def nitBack (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, nitPb), none)) fPbb [.const (BitVec.ofNat 64 coreWalkFuel), vv nitX])
  (.seq (.assign .local nitBb (.load .one (vv nitPb)))
  (.seq (.assign .local nitE (.load .one (.op .add [vv nitPb, .const 8])))
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv nitE)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 2))
    (.seq (.assign .local nitLv (.load .one (vv lRp)))
    (.seq (.call (some (some (.local, nitOc), none)) fAnyNoc [vv nitBb, .const 0, vv nitMs, vv nitNp, vv nitHi])
    (.ite (.cmp .notEqual (vv nitOc) (.const 0)) hang
    (.seq (.call (some (some (.local, nitEq), none)) LLeq.fEqv [vv nitLv, vv nitSrt])
    (.ite (.cmp .notEqual (vv nitEq) (.const 2)) hang
    (.seq (.assign .local nitNn (.load .one (vv nitBb)))
      (alloc2 C nitZ (vv nitNn) (vv nitX) (.return (vv nitZ)))))))))
    hang))))))

def nitTail (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nitTy (.load .one (.op .add [vv nitQ, .const 24])))
  (.seq (.call (some (some (.local, nitR), none)) WC.fFs [vv nitTy])
  (.ite (.cmp .equal (vv nitR) (.const 0)) hang
  (.seq (.call (some (some (.local, nitSp), none)) ExSP.fStripPis [vv nitDn, vv nitTy])
  (.ite (.cmp .equal (vv nitSp) (.const 0)) hang
  (.seq (.call (some (some (.local, nitTl), none)) ILP.fInstLPF
      [.const (BitVec.ofNat 64 coreWalkFuel), vv nitTy, vv nitLb, vv nitUs])
  (.seq (.call (some (some (.local, nitX), none)) fInstPis [vv nitDs, .const 0, vv nitDn, vv nitTl])
    (nitBack C)))))))

def nitInd (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nitLw (.load .one (.op .add [vv nitQ, .const 16])))
  (envBlkCopyP C nitLb nitLw
    (.ite (.cmp .notEqual (vv lCn) (vv nitNl)) hang (nitTail C)))

def nitBody (C : Ctx) : ProgHOL 64 := prologue nitLocals
  (.seq (.assign .local lDh (vv nitUs)) (.seq (.assign .local lFl (vv lFls)) (.seq lsViewP
  (.seq (.assign .local nitNl (vv lRn))
  (envFindP C nitW (vv nitC)
    (.ite (.cmp .equal (vv nitW) (.const 0)) hang
    (.seq (.assign .local nitQ (.op .sub [vv nitW, .const 1]))
    (.seq (.assign .local nitT (.load .one (vv nitQ)))
    (.ite (.cmp .equal (vv nitT) (.const 3)) (nitInd C) hang)))))))))

/-- `specR_viewI`, the continuation told the store's view. -/
theorem specR_viewIs {σ β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : ENodeView → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (h : EIdx)
    (hdh : Γ.get lDh = some (Enc.idxW h)) (hfl : Γ.get lFl = some C.FLe) (hdir : Γ.get lDir = some C.L.DIR)
    (hD : lDt ∈ D ∧ lDg ∈ D ∧ lDi ∈ D ∧ lRp ∈ D ∧ lRn ∈ D)
    (hk : ∀ v P, s.store.view h = some v → v.tagN = h.tag.toNat → (encEView v).length < 2 ^ 61 → SpecR (Inv C s ((lRp, P) ::
      (lRn, BitVec.ofNat 64 (encEView v).length) :: (lDt, BitVec.ofNat 64 h.tier.toNat) ::
      (lDg, BitVec.ofNat 64 v.tagN) :: (lDi, BitVec.ofNat 64 h.idxNat) :: Γ)
      (wordsAt P (encEView v) ++ M) D) rest s (k v) R) :
    SpecR (Inv C s Γ M D) (.seq eViewP rest) s (ConRon.Arena.view h >>= k) R := by
  intro t ht
  rcases eView_spec t C.L C.FLe s.store ht.sr.rep.e h (ht.env _ _ hdh) (ht.env _ _ hdir) (ht.env _ _ hfl)
      (ht.decl _ hD.1) (ht.decl _ hD.2.1) (ht.decl _ hD.2.2.1) (ht.decl _ hD.2.2.2.1) (ht.decl _ hD.2.2.2.2) with
    hs | ⟨v, hv, htg, hr⟩
  · exact Or.inl (seq_stop t _ _ hs)
  obtain ⟨hn, hm, hd, hc, hg, _, ⟨P, hrp, hW⟩, hrn, hsh, hdt, hdg, hdi, hfr⟩ := hr
  have e : evaluateHOLFiniteState t eViewP = (none, (evaluateHOLFiniteState t eViewP).2) := by rw [← hn]
  rw [seq_normal rest e]
  have hInv : Inv C s ((lRp, P) :: (lRn, BitVec.ofNat 64 (encEView v).length) ::
      (lDt, BitVec.ofNat 64 h.tier.toNat) :: (lDg, BitVec.ofNat 64 v.tagN) :: (lDi, BitVec.ofNat 64 h.idxNat) :: Γ)
      (wordsAt P (encEView v) ++ M) D (evaluateHOLFiniteState t eViewP).2 := by
    refine ⟨sr_of_eq ht.sr hm hd hg hc, fun y w hy => ?_, fun b w hb => ?_, fun y hy => ?_⟩
    · simp only [Env.get] at hy
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact hrp
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact hrn
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact hdt
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; rw [htg]; exact hdg
      split at hy
      · rename_i e; subst e; simp at hy; subst hy; exact hdi
      rename_i e1 e2 e3 e4 e5
      rw [hfr y e1 e2 e3 e4 e5]; exact ht.env y w hy
    · simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · rw [hm, hd]; exact wordsAt_mem hW b w hb
      · rw [hm, hd]; exact ht.mem b w hb
    · by_cases e1 : y = lRp
      · subst e1; exact ⟨P, hrp⟩
      by_cases e2 : y = lRn
      · subst e2; exact ⟨_, hrn⟩
      by_cases e3 : y = lDt
      · subst e3; exact ⟨_, hdt⟩
      by_cases e4 : y = lDg
      · subst e4; exact ⟨_, hdg⟩
      by_cases e5 : y = lDi
      · subst e5; exact ⟨_, hdi⟩
      obtain ⟨w, hw⟩ := ht.decl y hy; exact ⟨w, by rw [hfr y e1 e2 e3 e4 e5]; exact hw⟩
  rcases hk v P hv htg hsh _ hInv with hs | ⟨w, hr', a, s', hk', hR⟩
  · exact Or.inl hs
  refine Or.inr ⟨w, hr', a, s', ?_, hR⟩
  show (do let r ← ConRon.Arena.view h s; match r with | (a, s) => k a s) = _
  rw [view_run, hv]; exact hk'


/-- The code `nestInstType` runs. -/
structure NITCodes (C : Ctx) : Prop where
  self : C.code.lookup fNestInstType = some (nitParams.map (fun p => (p, ShapeHOL.one)), nitBody C, .one)
  mg : C.code.lookup fMemoGet = some ([(pG, .one), (pLen, .one)], memoGetBody, .one)
  mp : C.code.lookup fMemoProbe = some ([(pG, .one), (pLen, .one)], memoProbeBody, .one)
  fs : C.code.lookup WC.fFs = some ([(WC.fsT, ShapeHOL.one)], WC.fsBody, .one)
  pir : C.code.lookup ExM.fPir = some ([(pFu, .one), (pH, .one)], ExM.pirBody, .one)
  sp : C.code.lookup ExSP.fStripPis = some ([(pFu, .one), (pH, .one)], ExSP.stripBody C ExSP.fStripPis 6, .one)
  ilpf : C.code.lookup ILP.fInstLPF = some (ILP.ilpParams.map (fun p => (p, ShapeHOL.one)), ILP.ilpfBody C, .one)
  ilp : ILP.CodesILP C (ILP.ilpBody C)
  ipw : C.code.lookup fInstPis = some (ipwParams.map (fun p => (p, ShapeHOL.one)), ipwBody, .one)
  i1f : C.code.lookup fInst1F = some ([(pFu, .one), (pH, .one), (pV, .one), (pD, .one)], fastBody C, .one)
  ci : Codes C (ExI.body C)
  pbb : C.code.lookup fPbb = some ([(pFu, .one), (pH, .one)], pbbBody C, .one)
  pp : C.code.lookup fPrependP = some (ppParams.map (fun p => (p, ShapeHOL.one)), ppBody C, .one)
  nt : NTCodes C
  eqv : C.code.lookup LLeq.fEqv = some ([LEq.pLa, LEq.pLb].map (fun p => (p, ShapeHOL.one)), LLeq.eqvBody, .one)

variable {σ : Type}

theorem nit_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nitLocals → (ctxEnv C ++ nitParams.zip vals).get x = none :=
  Knot.params_none C nitLocals nitParams vals (by decide) (by decide)

/-- An instantiation's former: a fresh `[nI, ty]`. -/
def PostNIT (C : Ctx) (a : Nat × EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (BitVec.ofNat 64 a.1) ∧ H'[o + 1]? = some (Enc.idxW a.2) ∧
    a.1 < 2 ^ 62 ∧ SR (ctxH C H') s' st

theorem postNIT_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostNIT C a w s' st → PostNIT C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, h2, h3, hs⟩ => ⟨H', o, hp, hw, h1, h2, h3, sr_of_eq hs rfl rfl rfl rfl⟩

set_option maxHeartbeats 16000000 in
/-- **`nestInstType`** (a former stored at a definition halts: the twin reduces it). -/
theorem nit_spec (mode : ConLeche.CheckMode) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hc : NITCodes C)
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostOB (ctxH C H) o w s' st))
    (ctx : NestCtx) (ms : List MemberShape) (om : Nat) (hM : PtrsRep C C.H om (MemberRep C C.H) ms)
    (hml : ms.length < 2 ^ 59) (hnames : ctx.names = ms.map (·.cvT.name)) (hnp : ctx.nP < 2 ^ 63) (hi : Nat)
    (hhi : hi < 2 ^ 63) (lsrt : ConLeche.Level) (hSd : denoteL C.St.ls ctx.sort = some lsrt)
    (key : NestKey) (od : Nat) (H : List (BitVec 64)) (hp : C.H <+: H) (hds : BlkAt H od (key.ds.map Enc.idxW))
    (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (nitParams.zip [Enc.idxW key.cname, Enc.idxW key.lvls, cellA C od,
      BitVec.ofNat 64 key.ds.length, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 hi, Enc.idxW ctx.sort]))
      (nitBody C) s (nestInstType mode C.fe ctx hi key) (PostNIT (ctxH C H)) := by
  refine specR_prologue (postNIT_locals _) (nit_none _ _) ?_
  have hokH := ctxOK_H hok H
  refine specR_assignI lDh (vv nitUs) (Enc.idxW key.lvls) (by decide) (by simp +decide [Env.get, nitParams, ctxEnv]) ?_
  refine specR_assignI lFl (vv lFls) C.FLs (by decide) (by simp +decide [Env.get, nitParams, ctxEnv] <;> rfl) ?_
  refine specR_lsviewPI key.lvls (by simp +decide) (by simp +decide <;> rfl)
    (by simp +decide [Env.get, nitParams, ctxEnv] <;> rfl) ⟨by decide, by decide, by decide, by decide, by decide⟩
    (fun v0 P0 hv0 _ hlen0 => ?_)
  refine specR_assignI nitNl (vv lRn) (BitVec.ofNat 64 (v0.map Enc.idxW).length) (by decide)
    (by simp +decide [sev, Env.get_cons]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  obtain ⟨vsL, hus⟩ := Option.isSome_iff_exists.mp (denoteLs_total' (sr_lswf ht0.sr) (by rw [hv0]; rfl))
  have hst := sr_stateOK ht0.sr
  have hcn := ht0.sr.cok.rn
  have hcl := ht0.sr.cok.rl
  have hcls := ht0.sr.cok.rls
  refine specR_dropMem ?_
  refine specR_envFindI hokH hc.mg hc.mp nitW (vv nitC) key.cname (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, nitParams, ctxEnv]) (by simp +decide [Env.get_cons, Env.get, ctxEnv]) ?_
  have hrel := find_rel hokH key.cname
  revert hrel
  show (match C.fe.find? key.cname with
    | none => C.envM[key.cname]? = none
    | some ci => ∃ o, C.envM[key.cname]? = some (ecell C o) ∧ CIE C.EB C.EH o ci) → _
  unfold nestInstType
  rcases hfind : C.fe.find? key.cname with _ | ci
  · intro hrel; simp only at hrel
    rw [show (ctxH C H).envM = C.envM from rfl, hrel]
    exact specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  intro ⟨o, hm, hci⟩
  rw [show (ctxH C H).envM = C.envM from rfl, hm]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < C.EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI nitQ _ (ecell C o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub C o) ?_
  refine specR_envLoadI (C := ctxH C H) nitT (vv nitQ) o _ (by decide) (by simp; rfl) (UD.cie_tag hci) ?_
  cases ci
  case indInfo cvI capsI =>
    obtain ⟨hcv, -⟩ := id hci
    obtain ⟨-, ⟨wl, hwl, olp, rfl, hlpb⟩, hty⟩ := hcv
    obtain ⟨ks, hks⟩ := sr_lpDen ht.sr key.cname _ hfind
    have hden := sr_tyDen ht.sr key.cname _ hfind
    simp only [IConstantInfo.toConstantVal] at hks hden
    dsimp only
    refine specR_ifI _ 1 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [unwrapOr, pure_bind]
    refine specR_runBind (WC.viewLsLen_run key.lvls s v0 hv0) ?_
    unfold nitInd
    refine specR_envLoadI (C := ctxH C H) nitLw _ (o + 2) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 2) (by show C.EH[o + 2]? = _; simpa [Nat.add_assoc] using hwl) ?_
    refine specR_envBlkCopyI hokH nitLb nitLw olp (cvI.levelParams.map Enc.idxW)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by simp +decide [Env.get_cons]; rfl) hlpb
      (by simp +decide [Env.get_cons]; exact nit_none _ _ lCz (by decide)) (by decide) (by decide)
      (fun H4 o4 hp4 _ hb4 => ?_)
    have hp4' : H <+: H4 := hp4
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H4.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hbl := blkAt_len_le hb4
    simp only [List.length_map] at hbl hlen0
    have hlp : cvI.levelParams.length < 2 ^ 64 := by omega
    have hv0l : v0.length < 2 ^ 64 := by omega
    have hiff := word_eq_iff cvI.levelParams.length v0.length hlp hv0l
    by_cases hl : v0.length = cvI.levelParams.length
    case neg =>
      have hne : (v0.length != cvI.levelParams.length) = true := by simp [hl]
      simp only [hne, ite_true]
      refine specR_ifI _ 1 (by
          simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
          intro e; exact hl (hiff.mp e).symm)
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    have hne : (v0.length != cvI.levelParams.length) = false := by simp [hl]
    simp only [hne, Bool.false_eq_true, ite_false]
    refine specR_ifI _ 0 (by
        simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hl])
      (fun h => absurd rfl h) (fun _ => ?_)
    unfold nitTail
    refine specR_envLoadI (C := ctxH C H4) nitTy _ (o + 3) _ (by decide)
      (by simp +decide [sev, Env.get_cons]; exact ecell_addk C o 3) (by show C.EH[o + 3]? = _; simpa [Nat.add_assoc] using hty) ?_
    unfold familyTelescope formerDefHeaded
    simp only [bind_assoc]
    refine specR_callNIH (C := ctxH C H4) nitR WC.fFs [WC.fsT] [vv nitTy] WC.fsBody [Enc.idxW cvI.type] (by decide) rfl
      (by decide) hc.fs ⟨by simp +decide [sev, Env.get_cons]; rfl, trivial⟩
      (fun a w s' st => formerResSort cvI.type s = .ok (a, s') ∧ PostOL (ctxH C H4) s a w s' st)
      (fun a w s' _ => formerResSort cvI.type s = .ok (a, s') ∧ s' = s ∧ w = optWG Enc.idxW a)
      (fun a w s' st ⟨hrun, h1, h2, H', hp, h3⟩ => ⟨H', hp, ⟨hrun, h1, h2⟩, by subst h1; exact h3⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu [WC.fsT] _ rfl hlk)
        (WC.fs_spec (ctxH C H4) hc.pir s cvI.type)))
      (fun r w s1 H1 hp1 ⟨_, hs1, hw⟩ => ?_)
    subst s1 hw
    have hp1' : H4 <+: H1 := hp1
    rcases r with _ | u
    · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    have hne2 : ¬ Enc.idxW u + 1 = 0 := lidxW_add_one_ne u
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne2)
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [pure_bind, Bool.false_eq_true, ite_false]
    have hdl := blkAt_len_le (blkAt_mono hds hp4')
    simp only [List.length_map] at hdl
    refine ro_strip C hok hc.sp key.ds.length (by omega) cvI.type H1 s nitSp (vv nitDn) (vv nitTy) (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, nitParams, ctxEnv]) (by simp +decide [sev, Env.get_cons]; rfl)
      (fun so w s2 H2 hp2 hr2 hn2 hs2 => ?_)
    have hs2e : s2 = s := stripPis_state _ _ _ _ _ hr2
    subst s2
    have hp2' : H1 <+: H2 := hp2
    rcases so with _ | ⟨tys, b⟩
    · rw [hn2 rfl]
      exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => specR_hangI) (fun h => absurd h (by decide))
    obtain ⟨ob, rfl, hba⟩ := hs2 tys b rfl
    refine specR_fact (fun t ht' => inv_heapLen ht') (fun hHN2 => ?_)
    have hol := blkAt_lt hba
    have hHN2' : H2.length ≤ C.HN := hHN2
    have hne3 : cellA C ob ≠ 0 := cellA_ne0 C hok ob (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne3)
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only
    refine specR_callNIH (C := ctxH C H2) nitTl ILP.fInstLPF ILP.ilpParams
      [.const (BitVec.ofNat 64 coreWalkFuel), vv nitTy, vv nitLb, vv nitUs] (ILP.ilpfBody C)
      [BitVec.ofNat 64 coreWalkFuel, Enc.idxW cvI.type, cellA C o4, Enc.idxW key.lvls] (by decide) rfl (by decide) hc.ilpf
      ⟨rfl, by simp +decide [sev, Env.get_cons]; rfl, by simp +decide [sev, Env.get_cons]; rfl,
        by simp +decide [sev, Env.get_cons, Env.get, nitParams, ctxEnv], trivial⟩
      (fun a w s' st => instLPFast coreWalkFuel cvI.levelParams key.lvls cvI.type s = .ok (a, s') ∧
        ILP.PostILP (ctxH C H2) a w s' st)
      (fun a w s' _ => instLPFast coreWalkFuel cvI.levelParams key.lvls cvI.type s = .ok (a, s') ∧ w = Enc.idxW a)
      (fun a w s' st ⟨hrun, H'', hp, hw, hsr⟩ => ⟨H'', hp, ⟨hrun, hw⟩, hsr⟩)
      (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ILP.ilpParams _ rfl hlk)
        (ILP.ilpf_spec ra C hok hc.ilp coreWalkFuel CV.coreWalkFuel_lt o4 cvI.levelParams ks key.lvls vsL H2 s cvI.type
          hks hus hst hcn hcl hcls hden (blkAt_mono hb4 (hp1'.trans hp2')))))
      (fun tl w s3 H3 hp3 ⟨_, hw⟩ => ?_)
    subst hw
    have hp3' : H2 <+: H3 := hp3
    have hp03 : H <+: H3 := hp4'.trans (hp1'.trans (hp2'.trans hp3'))
    refine specR_callNIH (C := ctxH C H3) nitX fInstPis ipwParams [vv nitDs, .const 0, vv nitDn, vv nitTl] ipwBody
      [cellA C od, BitVec.ofNat 64 0, BitVec.ofNat 64 key.ds.length, Enc.idxW tl] (by decide) rfl (by decide) hc.ipw
      ⟨by simp +decide [sev, Env.get_cons, Env.get, nitParams, ctxEnv], rfl,
        by simp +decide [sev, Env.get_cons, Env.get, nitParams, ctxEnv], by simp +decide [sev, Env.get_cons], trivial⟩
      (PostSome (ctxH C H3)) (fun o w _ H' => H' = H3 ∧ ∃ t, o = some t ∧ w = Enc.idxW t)
      (fun o w s' st ⟨t, h1, h2, h3⟩ => ⟨H3, List.prefix_refl _, ⟨rfl, t, h1, h2⟩, h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ipwParams _ rfl hlk)
        (by
          have h := ipw_spec (σ := σ) ra C hok hc.ipw hc.i1f hc.ci key.ds od H3 (blkAt_mono hds hp03) _ 0 s3 tl rfl (by omega)
          simp only [List.drop_zero] at h; exact h))
      (fun ox w s4 H4b hp4b ⟨e4, x, hox, hw⟩ => ?_)
    subst H4b hox hw
    simp only
    unfold nitBack
    refine specR_callNIH (C := ctxH C H3) nitPb fPbb [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv nitX]
      (pbbBody C) [BitVec.ofNat 64 coreWalkFuel, Enc.idxW x] (by decide) rfl (by decide) hc.pbb
      ⟨rfl, by simp +decide [sev, Env.get_cons], trivial⟩
      (PostPBB (ctxH C H3) coreWalkFuel) (fun r w _ H' => r.1.length < coreWalkFuel ∧
        ∃ ob od, w = cellA C ob ∧ H'[ob]? = some (cellA C od) ∧ BlkAt H' od (r.1.map Enc.idxW) ∧
          H'[ob + 1]? = some (Enc.idxW r.2))
      (fun r w s' st ⟨H', hp, hs, h1, h2⟩ => ⟨H', hp, ⟨h1, h2⟩, hs⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
        (pbb_spec C hok hc.pbb hc.pp coreWalkFuel coreWalkFuel_lt63 H3 s4 x))
      (fun r w s5 H5 hp5 ⟨hrl, ob5, odb, hw, hb0, hbb, hb1⟩ => ?_)
    subst hw
    have hp5' : H3 <+: H5 := hp5
    obtain ⟨bs, e⟩ := r
    simp only at hrl hbb hb1 ⊢
    refine UD.specR_heapLoadI' (C := ctxH C H5) nitBb (vv nitPb) ob5 _ hb0 (by decide) (by simp [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H5) nitE _ (ob5 + 1) _ hb1 (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C ob5) ?_
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, nitParams, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv nitE) (Enc.idxW e) (by decide) (by simp +decide [sev, Env.get_cons]) ?_
    refine specR_viewIs e (by simp) (by simp +decide [Env.get_cons, Env.get, nitParams, ctxEnv] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, nitParams, ctxEnv] <;> rfl) (by decide) (fun vw P hv htg hsh => ?_)
    have htl : vw.tagN < 2 ^ 64 := by cases vw <;> simp [ENodeView.tagN]
    refine specR_ifI _ (if vw.tagN = 2 then 1 else 0)
      (by simp only [sev, sev_vv, Env.get_cons]; simp +decide [Flapjack.Compiler.Encoders.Asm.wordCmpHOL,
        ofNat_eq_c_iff _ 2 htl (by decide)]) (fun hw2 => ?_) (fun hw2 => ?_)
    · have h2 : vw.tagN = 2 := by split at hw2 <;> simp_all
      cases vw with
      | sort l =>
        simp only
        refine specR_loadI' nitLv (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW l) (by decide)
          (by simp [sev, Env.get_cons]) (by simp)
          (by simpa [encEView, Enc.encSort] using wordsAt_mem0 P (Enc.idxW l) [] []) ?_
        refine specR_dropMem ?_
        refine specR_atEntry fun t5 ht5 => ?_
        obtain ⟨lsI, hlsI⟩ := sr_sortDen ht5.sr e l hv
        have hrsD : denoteL s5.store.ls ctx.sort = some lsrt := ConRon.Bridge.denoteL_ext hSd ht5.sr.floor
        have hM5 : PtrsRep C H5 om (MemberRep C H5) ms :=
          ptrsRep_mono (hp.trans (hp03.trans hp5')) (fun _ _ h => memberRep_mono (hp.trans (hp03.trans hp5')) h) hM
        rw [hnames]
        refine specR_callNIH (C := ctxH C H5) nitOc fAnyNoc ayParams [vv nitBb, .const 0, vv nitMs, vv nitNp, vv nitHi] ayBody
          [cellA C odb, BitVec.ofNat 64 0, cellA C om, BitVec.ofNat 64 ctx.nP, BitVec.ofNat 64 hi] (by decide) rfl (by decide)
          hc.nt.any
          ⟨by simp +decide [sev, Env.get_cons], rfl, by simp +decide [sev, Env.get_cons, Env.get, nitParams, ctxEnv],
            by simp +decide [sev, Env.get_cons, Env.get, nitParams, ctxEnv],
            by simp +decide [sev, Env.get_cons, Env.get, nitParams, ctxEnv], trivial⟩
          (fun b w s' st => (bs.anyM (fun x => nestOcc (ms.map (·.cvT.name)) ctx.nP hi x)) s5 = .ok (b, s') ∧
            PostB (ctxH C H5) b w s' st)
          (fun b w s' _ => (bs.anyM (fun x => nestOcc (ms.map (·.cvT.name)) ctx.nP hi x)) s5 = .ok (b, s') ∧ w = boolW b)
          (fun (b : Bool) (w : BitVec 64) (s' : AState) (st : PState σ) ⟨hrun, H', hp', hw, hsr⟩ => ⟨H', hp', ⟨hrun, hw⟩, hsr⟩)
          (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ayParams _ rfl hlk)
            (by
              have h := ay_spec (σ := σ) (ctxH C H5) (ctxOK_H hok H5) (by ctx_tr hc.nt) ms om hM5 hml ctx.nP hi
                (by omega) (by omega) bs odb (by have h58 : coreWalkFuel < 2 ^ 58 := (by unfold coreWalkFuel; decide); omega) _ 0 H5 s5 rfl (by omega)
                (List.prefix_refl _) hbb
              simp only [List.drop_zero] at h; exact h)))
          (fun bo w s6 H6 hp6 ⟨hrun6, hw⟩ => ?_)
        subst hw
        have hs6 : s6 = s5 := anyM_pres (fun x => nestOcc_pres _ _ _ x) bs s5 bo s6 hrun6
        subst s6
        have hp6' : H5 <+: H6 := hp6
        cases bo
        swap
        · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun _ => specR_hangI) (fun h => absurd h (by decide))
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        simp only [Bool.false_eq_true, ite_false]
        refine specR_atEntry fun t6 ht6 => ?_
        refine specR_callNIH (C := ctxH C H6) nitEq LLeq.fEqv [LEq.pLa, LEq.pLb] [vv nitLv, vv nitSrt] LLeq.eqvBody
          [Enc.idxW l, Enc.idxW ctx.sort] (by decide) rfl (by decide) hc.eqv
          ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, nitParams, ctxEnv], trivial⟩
          (LLeq.PostOB (ctxH C H6)) (fun o w s' H' => H' = H6 ∧ w = LLeq.obW o)
          (fun o w s' st ⟨hw, hsr⟩ => ⟨H6, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [LEq.pLa, LEq.pLb] _ rfl hlk)
            (heqS H6 l ctx.sort s5 lsI lsrt hlsI hrsD ht6.sr.cok))
          (fun o w s7 H7 hp7 ⟨eH7, hw⟩ => ?_)
        subst hw; subst H7
        rcases o with _ | ⟨_ | _⟩
        · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, LLeq.obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun _ => specR_hangI) (fun h => absurd h (by decide))
        · exact specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, LLeq.obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun _ => specR_hangI) (fun h => absurd h (by decide))
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, LLeq.obW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        simp only [liftFueled, pure_bind, ite_true]
        have hbb6 := blkAt_mono hbb hp6'
        refine UD.specR_heapLoadI' (C := ctxH C H6) nitNn (vv nitBb) odb _ hbb6.1 (by decide)
          (by simp [sev, Env.get_cons]; rfl) ?_
        refine specR_alloc2I (ctxOK_H hok H6) nitZ (vv nitNn) (vv nitX)
          (BitVec.ofNat 64 (bs.map Enc.idxW).length) (Enc.idxW x) (by decide)
          (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
          (fun H8 ws8 hp8 hws8 => ?_)
        obtain ⟨g0, g1⟩ := img2_get H8 ws8 (BitVec.ofNat 64 (bs.map Enc.idxW).length) (Enc.idxW x) hws8
        have hp8' := (hp8 : H6 <+: H8).trans (img2_prefix H8 ws8 (BitVec.ofNat 64 (bs.map Enc.idxW).length) (Enc.idxW x) hws8)
        refine specR_returnI _ (cellA C H8.length) (by simp [sev, Env.get_cons]; rfl) (fun tt htt => ?_)
        exact ⟨_, H8.length, hp03.trans (hp5'.trans (hp6'.trans hp8')), rfl, by simpa using g0, g1,
          by have h4 : coreWalkFuel = 4000000000 := rfl; omega, sr_of_eq htt.sr rfl rfl rfl rfl⟩
      | _ => revert h2; simp [ENodeView.tagN]
    · have h2 : vw.tagN ≠ 2 := by intro c; simp [c] at hw2
      cases vw with
      | sort _ => revert h2; simp [ENodeView.tagN]
      | _ => exact specR_hangI
  all_goals
    dsimp only
    refine specR_ifI _ 0 (by simp +decide [sev, UD.ciTag, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_hangI

end NIT

end ConPanqueque.T.Ind
