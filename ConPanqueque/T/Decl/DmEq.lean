import ConPanqueque.T.Decl.DmCert4
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The certificate statements' `Eq.{1} τ a b` former (`eqAt1`)
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

def e1T := ofString "e1_t"
def e1A := ofString "e1_a"
def e1B := ofString "e1_b"
def e1Z := ofString "e1_z"
def e1K := ofString "e1_k"
def e1N := ofString "e1_n"
def e1E := ofString "e1_e"
def fEq1 := ofString "eqAt1"
def eq1Params : List MlS := [e1T, e1A, e1B]
def eq1Locals : List MlS := [e1Z, e1K, e1N, e1E]

/-- `Eq.{1} e1T e1A e1B`; the level list `[succ zero]` is interned through a one-word key. -/
def eq1Body (C : Ctx) : ProgHOL 64 := prologue eq1Locals
  (.seq (.assign .local e1Z (.load .one (.const (ecell C (C.PO + pinCount + 1)))))
  (callX e1Z fInternLSucc [vv e1Z]
  (allocP C e1K (.const 8)
  (.seq (.store (vv e1K) (vv e1Z))
  (callX e1Z fInternLs [vv e1K, .const 1]
  (ldPin C e1N PIN_EQ
  (callX e1E fInternConst [vv e1N, vv e1Z]
  (callX e1E fInternApp [vv e1E, vv e1T]
  (callX e1E fInternApp [vv e1E, vv e1A]
  (callX e1E fInternApp [vv e1E, vv e1B] (.return (vv e1E))))))))))))

structure Eq1Codes (C : Ctx) : Prop where
  lsu : C.code.lookup fInternLSucc = some ([(lEu, .one)], internLSuccBody, .one)
  ls : C.code.lookup fInternLs = some ([(pKey, .one), (lEc, .one)], internLsBody, .one)
  ic : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)
  app : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)

section
variable {σ : Type}

theorem eq1_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ eq1Locals → (ctxEnv C ++ eq1Params.zip vals).get x = none :=
  Knot.params_none C eq1Locals eq1Params vals (by decide) (by decide)

/-- `x := internLSucc(e)`. -/
theorem specR_lsuccI {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C)
    (hcode : C.code.lookup fInternLSucc = some ([(lEu, .one)], internLSuccBody, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : LIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (e : ExpHOL 64) (u : LIdx) (hx : x ∈ D)
    (he : sev Γ e = some (Enc.idxW u))
    (hk : ∀ h s', SpecR (Inv C s' ((x, Enc.idxW h) :: Γ) [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (callX x fInternLSucc [e] rest) s (internLNode (.succ u) >>= k) R :=
  specR_callNIH x fInternLSucc [lEu] [e] internLSuccBody [Enc.idxW u] (by decide) rfl hx hcode ⟨he, trivial⟩
    (PostL C) (fun a w _ H' => H' = C.H ∧ w = Enc.idxW a) (fun a w s' st ⟨hw, hsr⟩ => ⟨C.H, List.prefix_refl _, ⟨rfl, hw⟩, hsr⟩)
    (fun v hv _ hlk => Knot.specR_of_pre v (pre_of_lookups hv [lEu] _ rfl hlk) (internLSucc_body_spec ra C hok _ u))
    (fun a w s' H' _ ⟨eH, hw⟩ => by subst eH; subst hw; exact hk a s')

/-- **`eqAt1`**. -/
theorem eq1_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : Eq1Codes C)
    (s : AState) (ty a b : EIdx) :
    SpecR (σ := σ) (Pre C s (eq1Params.zip [Enc.idxW ty, Enc.idxW a, Enc.idxW b])) (eq1Body C) s (eqAt1 ty a b)
      (PostK C) := by
  refine specR_prologue (postK_locals C) (eq1_none C _) ?_
  unfold eqAt1
  simp only [zeroLevel, pinEq, bind_assoc]
  refine specR_pinXI hok pinZeroLevel 1 C.pins.zeroLevel _ (fun s hp => pinZeroLevel_run hok hp)
    (pin_zeroLevel_cell hok) e1Z (by decide) ?_
  refine specR_lsuccI ra hok hc.lsu e1Z (vv e1Z) _ (by decide) (by simp +decide [sev, Env.get]) (fun one s1 => ?_)
  refine specR_allocI (C := C) e1K (.const 8) 1 (by decide) (by decide) (fun _ => by simp [sev])
    (fun H3 ws3 hpre hwl hcap => ?_)
  have hpl := hpre.length_le
  have hj : H3.length < (ctxH (ctxH C C.H) (H3 ++ ws3)).H.length := by show _ < (H3 ++ ws3).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok _) (vv e1K) (vv e1Z) _ hj (Enc.idxW one)
    (by simp +decide [Env.get] <;> rfl) (by simp +decide [Env.get] <;> rfl) ?_
  let H4 := (H3 ++ ws3).set H3.length (Enc.idxW one)
  have hp34 : H3 <+: H4 := prefix_set_ge (List.prefix_append _ _) _ (le_refl _) _
  have hp13 : C.H <+: H3 := hpre
  refine specR_callNIA (C := ctxH C H4) e1Z fInternLs [pKey, lEc] [vv e1K, .const 1] internLsBody
    [cellA C H3.length, BitVec.ofNat 64 1] (by decide) rfl (by decide) hc.ls
    ⟨by simp +decide [Env.get] <;> rfl, rfl, trivial⟩
    (fun a w s' st => internLsNode [one] s1 = .ok (a, s') ∧ PostLs (ctxH (ctxH C H4) H3) a w s' st)
    (fun a w s' H' => H' = H3 ∧ internLsNode [one] s1 = .ok (a, s') ∧ w = Enc.idxW a)
    (fun a w s' st ⟨hr, hw, hsr⟩ => ⟨H3, ⟨rfl, hr, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (fun w' hw' => by
      subst hw'
      exact internLs_body_spec ra (ctxH C H4) (ctxOK_H hok H4) s1 [one] H3.length H3 hp34
        (le_refl _) (by show H3.length + 1 ≤ H4.length; simp [H4]; omega) (by simp)
        (fun j hj => by
          have : j = 0 := by simpa using hj
          subst this
          show ((H3 ++ ws3).set H3.length _)[H3.length + 0]? = _
          rw [Nat.add_zero, List.getElem?_set_self (by simp; omega)]; rfl)
        _ (pre_of_lookups hu [pKey, lEc] _ rfl hlk)))
    (fun us w s2 H' ⟨e, hr2, hw⟩ => ?_)
  subst H'; subst hw
  have hok3 := ctxOK_H hok H3
  unfold ldPin
  refine specR_pinAtI (C := ctxH C H3) hok3 PIN_EQ (by decide) e1N (by decide) ?_
  refine ILP.callE_spec (C := ctxH C H3) e1E fInternConst [lEn, lEus] [vv e1N, vv e1Z] constBody
    [_, Enc.idxW us] (by decide) rfl (by decide) hc.ic
    ⟨by first | (simp <;> rfl) | rfl, by first | (simp <;> rfl) | rfl, trivial⟩
    (by exact const_body_spec ra (ctxH C H3) hok3 s2 _ _) (fun e s3 => ?_)
  refine specR_internAppI (C := ctxH C H3) ra hok3 hc.app e1E (vv e1E) (vv e1T) e ty
    (by decide) (by simp +decide [Env.get]) (by simp +decide [sev, Env.get, eq1Params, ctxEnv]) (fun e1 s4 => ?_)
  refine specR_internAppI (C := ctxH C H3) ra hok3 hc.app e1E (vv e1E) (vv e1A) e1 a
    (by decide) (by simp +decide [Env.get]) (by simp +decide [sev, Env.get, eq1Params, ctxEnv]) (fun e2 s5 => ?_)
  refine specR_congr (m' := internAppE e2 b >>= fun z => pure z) (by simp only [bind_pure]; rfl) ?_
  refine specR_internAppI (C := ctxH C H3) ra hok3 hc.app e1E (vv e1E) (vv e1B) e2 b
    (by decide) (by simp +decide [Env.get]) (by simp +decide [sev, Env.get, eq1Params, ctxEnv]) (fun r s6 => ?_)
  exact specR_returnI _ _ (by simp +decide [sev, Env.get]) (fun t' ht => ⟨H3, hp13, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- `x := eqAt1(e1, e2, e3); rest`. -/
theorem specR_eq1I {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : Eq1Codes C)
    (hf : C.code.lookup fEq1 = some (eq1Params.map (fun p => (p, ShapeHOL.one)), eq1Body C, .one))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64} {k : EIdx → AM β}
    {R : β → BitVec 64 → AState → PState σ → Prop} (x : MlS) (e1 e2 e3 : ExpHOL 64) (ty a b : EIdx) (hx : x ∈ D)
    (he1 : sev Γ e1 = some (Enc.idxW ty)) (he2 : sev Γ e2 = some (Enc.idxW a)) (he3 : sev Γ e3 = some (Enc.idxW b))
    (hk : ∀ h s' H', C.H <+: H' → SpecR (Inv (ctxH C H') s' ((x, Enc.idxW h) :: Γ) [] D) rest s' (k h) R) :
    SpecR (Inv C s Γ M D) (callX x fEq1 [e1, e2, e3] rest) s (eqAt1 ty a b >>= k) R :=
  specR_callNIH x fEq1 eq1Params [e1, e2, e3] (eq1Body C) [Enc.idxW ty, Enc.idxW a, Enc.idxW b] (by decide) rfl hx hf
    ⟨he1, he2, he3, trivial⟩ (PostK C) (fun a w _ _ => w = Enc.idxW a)
    (fun a w s' st ⟨H', hp, hw, hsr⟩ => ⟨H', hp, hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu eq1Params _ rfl hlk) (eq1_spec ra C hok hc s ty a b))
    (fun h w s' H' hp hw => by subst hw; exact hk h s' H' hp)

end

end ConPanqueque.T.Decl
