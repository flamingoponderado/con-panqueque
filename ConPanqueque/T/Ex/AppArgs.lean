import ConPanqueque.T.Copy
import ConPanqueque.T.Ex.Small
import ConPanqueque.T.Ex.CapBlk
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `getAppArgs`

The arguments of an application spine, as a block. `gaa(fu, h)`: on an `app f a`, `a` is pushed onto the block
of `f`'s arguments with the capacity push (`ExPre.pushCP`, inlined: in place while there is room, else into a
fresh block twice as large); otherwise a fresh empty block. The block returned is a capacity block owned past the
caller's image (`PostAC`), so the `n` pushes of an `n`-argument spine cost `O(n)` heap words; `gaa_spec` keeps the
plain-block statement for callers.
-/

namespace ConPanqueque.T.ExG
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExM

def fGaa := ofString "getAppArgs"

def gaaLocals : List MlS := inst1Locals ++ [lSrc, lDst, lCi, lCz, lCn]

def leafG (C : Ctx) : ProgHOL 64 :=
  allocP C lW (.const 8) (.seq (.store (vv lW) (.const 0)) (.return (vv lW)))

def appG (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq eViewP
    (.seq (.assign .local lA1 (.load .one (.op .add [vv lRp, .const 0])))
    (.seq (.assign .local lA2 (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.call (some (some (.local, lY), none)) fGaa [.op .sub [vv pFu, .const 1], vv lA1])
    (ExPre.pushCPx C lA2))))))

def gaaCore (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .equal (vv pFu) (.const 0)) hang (.ite (isAppE (vv pH)) (appG C) (leafG C))

def gaaBody (C : Ctx) : ProgHOL 64 := prologue gaaLocals (gaaCore C)

abbrev DG : List MlS := ctxLocals ++ gaaLocals

section
variable {σ : Type}

/-- `PostA` with a capacity block owned past the entry image. -/
def PostAC (C : Ctx) (xs : List EIdx) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o c, C.H <+: H' ∧ w = cellA C o ∧ ExPre.CapAt H' C.H.length o (xs.map Enc.idxW) c ∧ SR (ctxH C H') s' st

theorem postAC_locals (C : Ctx) : ∀ (a : List EIdx) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostAC C a w s' st → PostAC C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, c, h1, h2, h3, h4⟩ => ⟨H', o, c, h1, h2, h3, sr_of_eq h4 rfl rfl rfl rfl⟩

theorem postAC_postA (C : Ctx) : ∀ (a : List EIdx) w s' (st : PState σ), PostAC C a w s' st → PostA C a w s' st :=
  fun _ _ _ _ ⟨H', o, _, h1, h2, h3, h4⟩ => ⟨H', o, h1, h2, h3.1, h4⟩

theorem leafG_spec {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {M : Mem} :
    SpecR (Inv (σ := σ) C s Γ M DG) (leafG C) s (pure []) (PostAC C) := by
  unfold leafG
  refine specR_allocI lW (.const 8) 1 (by decide) (by decide) (fun _ => rfl) (fun H2 ws hp hws hroom => ?_)
  have hj : H2.length < (ctxH C (H2 ++ ws)).H.length := by show H2.length < (H2 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv lW) (.const 0) H2.length hj 0 (by simp [cellA, ctxH]) rfl ?_
  refine specR_returnI (vv lW) (cellA C H2.length) (by simp) (fun t ht => ?_)
  refine ⟨(H2 ++ ws).set H2.length 0, H2.length, 0, ?_, rfl, ?_, sr_of_eq ht.sr rfl rfl rfl rfl⟩
  · refine hp.trans (prefix_of_get? (by simp) (fun k hk => ?_))
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left hk]
  · refine ExPre.capAt_of_blk (xs := ([] : List EIdx).map Enc.idxW) ⟨?_, fun i hi => absurd hi (by simp)⟩ (by simp) _
    rw [List.getElem?_set_self (by simp; omega)]; rfl

end

section
variable {σ : Type}

def RecG (C : Ctx) (n : Nat) : Prop :=
  ∀ (H : List (BitVec 64)) (h : EIdx) (s : AState),
    SpecR (Pre (σ := σ) (ctxH C H) s [(pFu, BitVec.ofNat 64 n), (pH, Enc.idxW h)]) (gaaBody C) s
      (getAppArgs n h) (PostAC (ctxH C H))

theorem appG_spec (C : Ctx) (hok : CtxOK C)
    (hcode : C.code.lookup fGaa = some ([(pFu, .one), (pH, .one)], gaaBody C, .one))
    (n : Nat) (ih : RecG (σ := σ) C n) {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    (h : EIdx) (h4 : h.tag = 4) (hfu : Γ.get pFu = some (BitVec.ofNat 64 (n + 1)))
    (hh : Γ.get pH = some (Enc.idxW h)) (hfle : Γ.get lFle = some C.FLe) (hdir : Γ.get lDir = some C.L.DIR)
    (hz : Γ.get lCz = none) :
    SpecR (Inv (σ := σ) (ctxH C H) s Γ M DG) (appG C) s
      (do match ← viewApp h with
        | none => failDanglingE
        | some (f, a) => do let as ← getAppArgs n f; pure (as ++ [a])) (PostAC (ctxH C H)) := by
  unfold appG
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [hfle]) ?_
  refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) (by simp +decide [hh]) ?_
  refine specR_viewAppI h h4 (by simp) (by simp +decide <;> rfl) (by simp +decide [hdir] <;> rfl) (by decide)
    (fun f a P => ?_)
  refine specR_loadI' lA1 _ (P + 0) P (Enc.idxW f) (by decide) (by simp [sev]) (by simp) (List.mem_cons_self ..) ?_
  refine specR_loadI' lA2 _ (P + 8) (P + 8) (Enc.idxW a) (by decide) (by simp +decide [sev]) rfl
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
  refine specR_call2IH lY fGaa pFu pH (by decide) _ _ (gaaBody C) (BitVec.ofNat 64 (n + 1) - 1) (Enc.idxW f)
    (by decide) hcode (by simp +decide [sev, hfu]) (by simp +decide) (PostAC (ctxH C H))
    (fun as w _ H' => ∃ o c, w = cellA C o ∧ ExPre.CapAt H' H.length o (as.map Enc.idxW) c)
    (fun _ _ _ _ ⟨H', o, c, hp, hw, hb, hs⟩ => ⟨H', hp, ⟨o, c, hw, hb⟩, hs⟩)
    (fun u hu _ h1 h2 w hw => by
      subst hw; rw [ofNat_succ_sub_one] at h1; exact ih H f s _ (pre2 hu _ _ _ _ h1 h2))
    (fun as w s1 H1 hp1 ⟨oy, c, hw, hcap⟩ => ?_)
  subst hw
  have hp1' : H <+: H1 := hp1
  refine ExPre.pushCx_spec (C := C) hok (H := H1) lA2 H.length oy c (as.map Enc.idxW) (Enc.idxW a)
    (by decide) (by decide) (by simp +decide) (by simp +decide) hcap hp1'.length_le (by simp +decide [hz]) ?_
  intro H' o' c' t hl hf _ hc hsr
  exact ⟨H', o', c', ExPre.prefix_frame hp1' (Nat.le_refl _) hl
    (fun j hj hne => Nat.le_trans (hf j hj hne).1 (hf j hj hne).2.1), rfl,
    show ExPre.CapAt H' H.length _ _ _ by simpa using hc, hsr⟩

theorem params_noneG (va vb : BitVec 64) (C : Ctx) :
    ∀ x, x ∈ gaaLocals → (ctxEnv C ++ [(pFu, va), (pH, vb)]).get x = none := by
  intro x hx
  simp only [gaaLocals, inst1Locals, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem gaaC_spec (C : Ctx) (hok : CtxOK C)
    (hcode : C.code.lookup fGaa = some ([(pFu, .one), (pH, .one)], gaaBody C, .one)) :
    ∀ n, n < 2 ^ 64 → RecG (σ := σ) C n := by
  intro n
  induction n with
  | zero =>
    intro _ H h s
    refine specR_prologue (postAC_locals _) (params_noneG _ _ _) ?_
    refine specR_ifI _ _ rfl (fun _ => specR_hangI) (fun hw => ?_)
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw
  | succ n ih =>
    intro hf H h s
    have ih' := ih (by omega)
    refine specR_prologue (postAC_locals _) (params_noneG _ _ _) ?_
    refine specR_ifI _ _ rfl (fun hw => ?_) (fun _ => ?_)
    · have := ofNat_ne_zero (n + 1) (by omega) hf
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] at hw; exact absurd hw this
    simp only [getAppArgs]
    refine specR_iteI (isAppE (vv pH)) (isAppW (Enc.idxW h)) ?_
      (by rw [isApp_iff]; simp [ETag.app]) (fun hb => ?_) (fun _ => ?_)
    · exact Ex2.sev_isApp _ pH _ (by simp +decide [ctxEnv])
    · have h4 : h.tag = 4 := by simpa [ETag.app] using hb
      exact appG_spec C hok hcode n ih' h h4 (by simp +decide [ctxEnv]) (by simp +decide [ctxEnv])
        (by simp +decide [ctxEnv] <;> rfl) (by simp +decide [ctxEnv] <;> rfl) (by simp +decide [ctxEnv])
    · exact leafG_spec (ctxOK_H hok H)

/-- The plain-block statement. -/
theorem gaa_spec (C : Ctx) (hok : CtxOK C)
    (hcode : C.code.lookup fGaa = some ([(pFu, .one), (pH, .one)], gaaBody C, .one)) :
    ∀ n, n < 2 ^ 64 → ∀ (H : List (BitVec 64)) (h : EIdx) (s : AState),
      SpecR (Pre (σ := σ) (ctxH C H) s [(pFu, BitVec.ofNat 64 n), (pH, Enc.idxW h)]) (gaaBody C) s
        (getAppArgs n h) (PostA (ctxH C H)) :=
  fun n hn H h s => specR_mono (gaaC_spec C hok hcode n hn H h s) (fun _ h => h) (postAC_postA _)

end

end ConPanqueque.T.ExG
