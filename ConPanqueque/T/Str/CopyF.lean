import ConPanqueque.T.Str.LitBytes
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# The literal copy's block is new

`litg_spec` (`T/Big/LitCopyG.lean`) with one more fact: the copied block lies above the caller's heap image.  So
the caller may write into it (`internLitBytes` turns it into a key).
-/

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big

section
variable {σ : Type}

/-- A fresh block holding `ws`, above the entry image; the state unchanged. -/
def PostGF (C : Ctx) (s : AState) (ws : List (BitVec 64)) (_ : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ C.H.length ≤ o ∧ w = cellA C o ∧ BlkAt H' o ws ∧ s' = s ∧ SR (ctxH C H') s st

theorem postGF_locals (C : Ctx) (s : AState) (ws : List (BitVec 64)) : ∀ (a : Unit) w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostGF C s ws a w s' st → PostGF C s ws a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, ho, hw, hb, hs, hsr⟩ => ⟨H', o, hp, ho, hw, hb, hs, sr_of_eq hsr rfl rfl rfl rfl⟩

theorem litgF_spec (C : Ctx) (hok : CtxOK C) (s : AState) (h : EIdx) (v : ENodeView) (w0 : BitVec 64) (ws : List (BitVec 64))
    (hv : s.store.view h = some v) (hev : encEView v = w0 :: ws) :
    SpecR (σ := σ) (Pre C s ([cH].zip [Enc.idxW h])) (litBody C) s (pure () : AM Unit) (PostGF C s ws) := by
  refine specR_prologue (postGF_locals C s ws) (lit_none C _) ?_
  unfold litCore
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_assignI lDh (vv cH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine specR_congr (m' := ConRon.Arena.view h >>= fun _ => (pure () : AM Unit))
    (by simp only [bind, StateT.bind]; rw [view_run, hv]; rfl) ?_
  refine ILP.specR_viewIv h (by simp) (by simp +decide [Env.get]) (by simp +decide [Env.get, ctxEnv]) (by decide)
    (fun v' P hv' _ hl => ?_)
  rw [hv] at hv'; cases hv'
  rw [hev] at hl ⊢
  simp only [List.length_cons] at hl
  unfold litBelow
  refine specR_ifI _ _ (by simp [sev, Env.get]; rfl) (fun hw1 => ?_) (fun _ => specR_hangI)
  refine specR_ifI _ _ (by simp [sev, Env.get]; rfl) (fun _ => specR_hangI) (fun hw2 => ?_)
  have hreg : P.toNat + 8 * (w0 :: ws).length ≤ C.HB.toNat :=
    below_of_checks hl (by simpa [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] using hw1)
      (by simpa [Flapjack.Compiler.Encoders.Asm.wordCmpHOL] using hw2)
  refine specR_assignI cLn _ (BitVec.ofNat 64 ws.length) (by decide)
    (by simp +decide [sev, Env.get]; exact Ex.ofNat_succ_sub_one _) ?_
  refine specR_allocI cO (.panop .mul [.op .add [vv cLn, .const 1], .const 8]) (ws.length + 1) (by omega)
    (by decide) (fun v => by simp [sev, Env.get]; rw [word_add1_eq]; exact CV.mul8_eq _) (fun H' wsN hpre hwl hcap => ?_)
  have hj : H'.length < (ctxH C (H' ++ wsN)).H.length := by show H'.length < (H' ++ wsN).length; simp; omega
  refine specR_step (step_heapStoreKI (C := ctxH C (H' ++ wsN)) (ctxOK_H hok _) (vv cO) (vv cLn) H'.length hj
    (BitVec.ofNat 64 ws.length) (by simp; rfl) (by simp) (wordsAt_below hreg)) ?_
  refine specR_assignI cQ _ (cellA C (H'.length + 1)) (by decide) (by simp [sev]; exact cellA_add8 C _) ?_
  refine specR_assignI cK (.const 8) (BitVec.ofNat 64 (8 * (0 + 1))) (by decide) rfl ?_
  refine specR_assignI cI (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
  let B0 := (H' ++ wsN).set H'.length (BitVec.ofNat 64 ws.length)
  have hB0 : B0.length = H'.length + (ws.length + 1) := by simp [B0, hwl]
  refine specR_envWeak (Γb := litG ([(cLn, BitVec.ofNat 64 ws.length), (cO, cellA C H'.length),
    (lFl, C.FLe), (lDh, Enc.idxW h), (lDir, C.L.DIR), (lRp, P)]) C H'.length 0) (fun x v hx => ?_) ?_
  · simp only [litG, Env.get_cons] at hx ⊢
    by_cases e1 : x = cI
    · subst e1; simpa using hx
    by_cases e2 : x = cK
    · subst e2; simpa using hx
    by_cases e3 : x = cQ
    · subst e3; simpa using hx
    by_cases e4 : x = cLn
    · subst e4; simpa using hx
    by_cases e5 : x = cO
    · subst e5; simpa using hx
    by_cases e6 : x = lFl
    · subst e6; simpa using hx
    by_cases e7 : x = lDh
    · subst e7; simp at hx; subst hx; simp
    by_cases e8 : x = lDir
    · subst e8; simp at hx; subst hx; simp [Env.get, ctxEnv]
    by_cases e9 : x = lRp
    · subst e9; simp at hx; subst hx; simp
    simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, Env.get] at hx
  refine lit_loop (C := C) hok w0 ws P B0 H'.length (by rw [hB0]; omega) (by omega) hreg
    (by decide) (by simp) (by simp) (by simp +decide [Env.get]) ?_
  refine specR_returnI _ (cellA C H'.length) (by simp [litG]) (fun t ht => ?_)
  refine ⟨fillI B0 ws (H'.length + 1) ws.length, H'.length, ?_, hpre.length_le, rfl, ?_, rfl,
    sr_of_eq ht.sr rfl rfl rfl rfl⟩
  · exact CV.prefix_fillI _ _ _ C.H (by have := hpre.length_le; omega)
      (prefix_set_ge (hpre.trans (List.prefix_append _ _)) _ (hpre.length_le) _) _
  · have hl0 := fillI_length B0 ws (H'.length + 1)
    constructor
    · rw [fillI_get?, ite_eq_right (by omega)]
      show ((H' ++ wsN).set H'.length _)[H'.length]? = _
      rw [List.getElem?_set_self (show H'.length < (H' ++ wsN).length by simp; omega)]
    · intro i hi
      rw [fillI_get?, ite_eq_left ⟨by omega, by omega, by rw [hB0]; omega⟩]
      simp [show H'.length + 1 + i - (H'.length + 1) = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]

/-- `x := litBytes(e); rest`: the bytes of the literal `e`, copied. -/
theorem specR_litCopyI {β : Type} {C : Ctx} (hok : CtxOK C)
    (hC : C.code.lookup fLitH = some ([cH].map (fun p => (p, ShapeHOL.one)), litBody C, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (e : ExpHOL 64) (h : EIdx) (v : ENodeView) (w0 : BitVec 64) (ws : List (BitVec 64)) (hx : x ∈ D)
    (he : sev Γ e = some (Enc.idxW h)) (hv : s.store.view h = some v) (hev : encEView v = w0 :: ws)
    (hk : ∀ H' o, C.H <+: H' → C.H.length ≤ o → BlkAt H' o ws →
      SpecR (Inv (ctxH C H') s ((x, cellA C o) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) fLitH [e]) rest) s m R := by
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => m) rfl ?_
  refine specR_callNIH x fLitH [cH] [e] (litBody C) [Enc.idxW h] (by decide) rfl hx hC ⟨he, trivial⟩ (PostGF C s ws)
    (fun _ w s' H2 => s' = s ∧ ∃ o2, C.H.length ≤ o2 ∧ w = cellA C o2 ∧ BlkAt H2 o2 ws)
    (fun _ w s' st ⟨H2, o2, hp, ho, hw, hb, hs, hsr⟩ => ⟨H2, hp, ⟨hs, o2, ho, hw, hb⟩, hs ▸ hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [cH] _ rfl hlk) (litgF_spec C hok s h v w0 ws hv hev))
    (fun _ w s' H2 hp2 ⟨hs, o2, ho, hw, hb2⟩ => ?_)
  subst hs hw
  exact hk H2 o2 hp2 ho hb2

end

end ConPanqueque.T.Str
