import ConPanqueque.T.Ind.NestPos
import ConPanqueque.T.Ind.PiTele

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

end ConPanqueque.T.Ind
