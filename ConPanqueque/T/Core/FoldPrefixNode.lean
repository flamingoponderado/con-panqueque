import ConPanqueque.T.Ex.Lift
import ConPanqueque.T.Knot
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `prefixNodeB`: is a node the prefix node `r.{us} #(k + m - 1) … #k`

A walk down the spine that answers at the first argument that is not the expected variable. The recursion is on `m`;
no fuel.
-/

namespace ConPanqueque.T
namespace FP
open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.ExI ConPanqueque.T.ExS

def pR := ofString "fp_r"
def pU := ofString "fp_us"
def pM := ofString "fp_m"
def pK := ofString "fp_k"
def fPn := ofString "prefixNode"
def pnParams : List MlS := [pR, pU, pM, pK, pH]
def pnLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, lA1, lA2, lB]

/-- The expected variable was found: the rest of the spine. -/
def pnRec : ProgHOL 64 :=
  .seq (.call (some (some (.local, lB), none)) fPn
    [vv pR, vv pU, .op .sub [vv pM, .const 1], .op .add [vv pK, .const 1], vv lA1]) (.return (vv lB))

def pnBody : ProgHOL 64 := prologue pnLocals
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq eViewP
  (.ite (ExL.tagEq 4)
    (.ite (.cmp .equal (vv pM) (.const 0)) (.return (.const 0))
    (.seq (.assign .local lA1 (.load .one (vv lRp)))
    (.seq (.assign .local lA2 (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.assign .local lDh (vv lA2)) (.seq eViewP
    (.ite (ExL.tagEq 0)
      (.ite (.cmp .equal (vv lRn) (.const 0))
        (.ite (.cmp .equal (vv pK) (.const 0)) pnRec (.return (.const 0)))
      (.ite (.cmp .equal (vv lRn) (.const 1))
        (.seq (.assign .local lA2 (.load .one (vv lRp)))
          (.ite (.cmp .equal (vv lA2) (vv pK)) pnRec (.return (.const 0))))
        (.return (.const 0))))
      (.return (.const 0))))))))
  (.ite (ExL.tagEq 3)
    (.ite (.cmp .equal (vv pM) (.const 0))
      (.seq (.assign .local lA1 (.load .one (vv lRp)))
      (.seq (.assign .local lA2 (.load .one (.op .add [vv lRp, .const 8])))
      (.ite (.cmp .equal (vv lA1) (vv pR)) (.return (.cmp .equal (vv lA2) (vv pU))) (.return (.const 0)))))
      (.return (.const 0)))
    (.return (.const 0)))))))

section
variable {σ : Type}

/-- A Boolean answer, no heap growth. -/
def PostB0 (C : Ctx) (a : Bool) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop := w = boolW a ∧ SR C s' st

theorem postB0_locals (C : Ctx) : ∀ (a : Bool) w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostB0 C a w s' st → PostB0 C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl⟩

theorem specR_ret0 {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} :
    SpecR (σ := σ) (Inv C s Γ M D) (.return (.const 0)) s (pure false) (PostB0 C) :=
  specR_returnI _ 0 rfl (fun _ ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e; apply h
  have := congrArg BitVec.toNat e
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem idxW_eqL {a b : LsIdx} (h : a ≠ b) : Enc.idxW a ≠ Enc.idxW b := fun e => h (Enc.idxW_inj e)

theorem pn_spec (C : Ctx) (hc : C.code.lookup fPn = some (pnParams.map (fun p => (p, ShapeHOL.one)), pnBody, .one))
    (r : NIdx) (us : LsIdx) :
    ∀ (m k : Nat) (h : EIdx) (s : AState), k + m < 2 ^ 64 →
      SpecR (σ := σ) (Pre C s (pnParams.zip [Enc.idxW r, Enc.idxW us, BitVec.ofNat 64 m, BitVec.ofNat 64 k, Enc.idxW h]))
        pnBody s (prefixNodeB r us m k h) (PostB0 C) := by
  intro m
  induction m with
  | zero =>
    intro k h s hk
    refine specR_prologue (postB0_locals C) (Knot.params_none C pnLocals pnParams _ (by decide) (by decide)) ?_
    rw [prefixNodeB]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) rfl ?_
    refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) rfl ?_
    refine specR_viewI h rfl rfl rfl (by decide) (fun v P htg _ => ?_)
    have hm0 : ∀ Γ : Env, Γ.get pM = some (BitVec.ofNat 64 0) → sev Γ (.cmp .equal (vv pM) (.const 0)) = some 1 := by
      intro Γ hg; simp [sev, hg, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    cases v with
    | app a b =>
      refine specR_ifI _ 1 rfl (fun _ => ?_) (fun hw => absurd hw (by decide))
      exact specR_ifI _ 1 (hm0 _ rfl) (fun _ => specR_ret0) (fun hw => absurd hw (by decide))
    | const n vs =>
      refine specR_ifI _ 0 rfl (fun hw => absurd rfl hw) (fun _ => ?_)
      refine specR_ifI _ 1 rfl (fun _ => ?_) (fun hw => absurd hw (by decide))
      refine specR_ifI _ 1 (hm0 _ rfl) (fun _ => ?_) (fun hw => absurd hw (by decide))
      refine specR_loadI' lA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW n) (by decide) (by simp) (by simp)
        (wordsAt_mem0 _ _ _ _) ?_
      refine specR_loadI' lA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW vs) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem1 _ _ _ _ _) ?_
      dsimp only
      by_cases hn : n = r
      · subst hn
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get, pnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun hw => absurd hw (by decide))
        simp only [beq_self_eq_true, ↓reduceIte]
        refine specR_returnI _ (boolW (vs == us)) ?_ (fun _ ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
        by_cases hu : vs = us
        · subst hu; simp +decide [sev, Env.get, pnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW]
        · simp +decide [sev, Env.get, pnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, boolW, hu, idxW_eqL hu]
      · have hne : Enc.idxW n ≠ Enc.idxW r := fun e => hn (Enc.idxW_inj e)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, pnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hne])
          (fun hw => absurd rfl hw) (fun _ => ?_)
        simp only [show (n == r) = false by simpa using hn, Bool.false_eq_true, ↓reduceIte]
        exact specR_ret0
    | _ =>
      refine specR_ifI _ 0 rfl (fun hw => absurd rfl hw) (fun _ => ?_)
      exact specR_ifI _ 0 rfl (fun hw => absurd rfl hw) (fun _ => specR_ret0)
  | succ m ih =>
    intro k h s hk
    refine specR_prologue (postB0_locals C) (Knot.params_none C pnLocals pnParams _ (by decide) (by decide)) ?_
    rw [prefixNodeB]
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) rfl ?_
    refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) rfl ?_
    refine specR_viewI h rfl rfl rfl (by decide) (fun v P htg _ => ?_)
    have hne := ofNat_ne_zero (m + 1) (by omega) (by omega)
    have hm1 : ∀ Γ : Env, Γ.get pM = some (BitVec.ofNat 64 (m + 1)) → sev Γ (.cmp .equal (vv pM) (.const 0)) = some 0 := by
      intro Γ hg; simp [sev, hg, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne
    cases v with
    | app a b =>
      refine specR_ifI _ 1 rfl (fun _ => ?_) (fun hw => absurd hw (by decide))
      refine specR_ifI _ 0 (hm1 _ rfl) (fun hw => absurd rfl hw) (fun _ => ?_)
      refine specR_loadI' lA1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp) (by simp)
        (wordsAt_mem0 _ _ _ _) ?_
      refine specR_loadI' lA2 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
        (wordsAt_mem1 _ _ _ _ _) ?_
      refine specR_assignI lDh (vv lA2) (Enc.idxW b) (by decide) (by simp) ?_
      dsimp only
      refine specR_viewI b (by simp) (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide)
        (fun v2 P2 _ hsh2 => ?_)
      have hrec : ∀ {Γ : Env} {M : Mem}, Γ.get pR = some (Enc.idxW r) → Γ.get pU = some (Enc.idxW us) →
          Γ.get pM = some (BitVec.ofNat 64 (m + 1)) → Γ.get pK = some (BitVec.ofNat 64 k) →
          Γ.get lA1 = some (Enc.idxW a) →
          SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ pnLocals)) pnRec s (prefixNodeB r us m (k + 1) a) (PostB0 C) := by
        intro Γ M h1 h2 h3 h4 h5
        unfold pnRec
        refine specR_congr (m' := prefixNodeB r us m (k + 1) a >>= fun x => pure x) (by simp) ?_
        refine specR_callNIM lB fPn pnParams _ pnBody [Enc.idxW r, Enc.idxW us, BitVec.ofNat 64 m,
            BitVec.ofNat 64 (k + 1), Enc.idxW a] (by decide) rfl (by decide) hc
          ⟨by simp [h1], by simp [h2], by simp [sev, h3]; exact ofNat_succ_sub_one m,
            by simp [sev, h4]; exact word_add1_eq k, by simp [h5], trivial⟩
          (PostB0 C) (fun _ _ _ _ hp => hp.2)
          (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu pnParams _ rfl hlk) (ih (k + 1) a s (by omega)))
          (fun x w s' st hp => ?_)
        obtain ⟨rfl, _⟩ := hp
        exact specR_returnI _ (boolW x) (by simp) (fun _ ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      cases v2 with
      | bvar i =>
        refine specR_ifI _ 1 rfl (fun _ => ?_) (fun hw => absurd hw (by decide))
        dsimp only
        by_cases i0 : i = 0
        · subst i0
          refine specR_ifI _ 1 (by simp +decide [sev, encEView, Enc.encBVar, Enc.limbs, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun _ => ?_) (fun hw => absurd hw (by decide))
          by_cases hk0 : 0 = k
          · subst hk0
            refine specR_ifI _ 1 (by simp +decide [sev, Env.get, pnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
              (fun _ => ?_) (fun hw => absurd hw (by decide))
            simp only [↓reduceIte]
            exact hrec (by simp +decide [Env.get, pnParams, ctxEnv]) (by simp +decide [Env.get, pnParams, ctxEnv])
              (by simp +decide [Env.get, pnParams, ctxEnv]) (by simp +decide [Env.get, pnParams, ctxEnv]) (by simp +decide)
          · have hkn := ofNat_ne_zero k (by omega) (by omega)
            refine specR_ifI _ 0 (by simp +decide [sev, Env.get, pnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hkn)
              (fun hw => absurd rfl hw) (fun _ => ?_)
            rw [ite_eq_right hk0]; exact specR_ret0
        by_cases ib : i < 2 ^ 64
        · have hl : Enc.limbs i = [BitVec.ofNat 64 i] := by rw [limbs_small i ib]; simp [i0]
          refine specR_ifI _ 0 (by simp +decide [sev, encEView, Enc.encBVar, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun hw => absurd rfl hw) (fun _ => ?_)
          refine specR_ifI _ 1 (by simp +decide [sev, encEView, Enc.encBVar, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun _ => ?_) (fun hw => absurd hw (by decide))
          refine specR_loadI' lA2 (vv lRp) P2 (P2 + BitVec.ofNat 64 0) (BitVec.ofNat 64 i) (by decide) (by simp) (by simp)
            (List.mem_append_left _ (by have := wordsAt_mem0 P2 (BitVec.ofNat 64 i) [] (M := []); simpa [encEView, Enc.encBVar, hl] using this)) ?_
          by_cases hik : i = k
          · subst hik
            refine specR_ifI _ 1 (by simp +decide [sev, Env.get, pnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
              (fun _ => ?_) (fun hw => absurd hw (by decide))
            simp only [↓reduceIte]
            exact hrec (by simp +decide [Env.get, pnParams, ctxEnv]) (by simp +decide [Env.get, pnParams, ctxEnv])
              (by simp +decide [Env.get, pnParams, ctxEnv]) (by simp +decide [Env.get, pnParams, ctxEnv]) (by simp +decide)
          · have hne2 := ofNat_ne ib (by omega) hik
            refine specR_ifI _ 0 (by simp +decide [sev, Env.get, pnParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne2)
              (fun hw => absurd rfl hw) (fun _ => ?_)
            rw [ite_eq_right hik]; exact specR_ret0
        · have hl := limbs_len_ge2 i (by omega)
          have hlt : (Enc.limbs i).length < 2 ^ 61 := hsh2
          have hn0 : BitVec.ofNat 64 (Enc.limbs i).length ≠ 0#64 := ofNat_ne (by omega) (by decide) (by omega)
          have hn1 : BitVec.ofNat 64 (Enc.limbs i).length ≠ 1#64 := ofNat_ne (by omega) (by decide) (by omega)
          refine specR_ifI _ 0 (by simp +decide [sev, encEView, Enc.encBVar, hn0, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun hw => absurd rfl hw) (fun _ => ?_)
          refine specR_ifI _ 0 (by simp +decide [sev, encEView, Enc.encBVar, hn1, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
            (fun hw => absurd rfl hw) (fun _ => ?_)
          rw [ite_eq_right (show ¬ i = k by omega)]; exact specR_ret0
      | _ => exact specR_ifI _ 0 rfl (fun hw => absurd rfl hw) (fun _ => specR_ret0)
    | const n vs =>
      refine specR_ifI _ 0 rfl (fun hw => absurd rfl hw) (fun _ => ?_)
      refine specR_ifI _ 1 rfl (fun _ => ?_) (fun hw => absurd hw (by decide))
      exact specR_ifI _ 0 (hm1 _ rfl) (fun hw => absurd rfl hw) (fun _ => specR_ret0)
    | _ =>
      refine specR_ifI _ 0 rfl (fun hw => absurd rfl hw) (fun _ => ?_)
      exact specR_ifI _ 0 rfl (fun hw => absurd rfl hw) (fun _ => specR_ret0)

end

end FP
end ConPanqueque.T
