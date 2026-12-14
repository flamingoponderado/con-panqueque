import ConPanqueque.T.Decl.DmGuards
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The division family's substitutions and certificate guards

con-ron's `substConstAll` (the operation replaced by its value everywhere, under binders), `substConst0List`,
`constsResolveAll`, `divModCertGuard` and `divModCertsGuardGo`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-! ## `substConstAll` -/

def sbC := ofString "sb_c"
def sbW := ofString "sb_w"
def sbI := ofString "sb_i"
def saT := ofString "sa_t"
def saK := ofString "sa_k"
def fSa := ofString "substConstAll"
def fSaGo := ofString "substConstAllGo"
def saLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, sbA, sbB, sbC, sbX, sbY, sbZ, sbW, sbI, saT, saK]
def saWLocals : List MlS := [sbX, lJ0]

def saRec (x a : MlS) (k : ProgHOL 64) : ProgHOL 64 :=
  callX x fSaGo [.op .sub [vv pFu, .const 1], vv a, vv npN, vv npR] k

/-- Record `(h, 0) ↦ z` in the cache, then return `z`. -/
def saSetRet (C : Ctx) : ProgHOL 64 := icSetP (C.mg (.e .instL)) saT (vv pH) (vv saK) (vv sbZ) (.return (vv sbZ))

def saBin (C : Ctx) (f : MlS) : ProgHOL 64 :=
  .seq (.assign .local sbA (.load .one (vv lRp)))
  (.seq (.assign .local sbB (.load .one (.op .add [vv lRp, .const 8])))
  (saRec sbX sbA (saRec sbY sbB (callX sbZ f [vv sbX, vv sbY] (saSetRet C)))))

def saProj (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .notLower (vv sbI) (.const (BitVec.ofNat 64 (2 ^ 63)))) hang
  (saRec sbX sbB (callX sbZ fInternProj [vv sbA, vv sbX, vv sbI] (saSetRet C)))

/-- The walk: the cache (the `instantiateList` memo at cursor 0) first, then the node. -/
def saGoBody (C : Ctx) : ProgHOL 64 := prologue saLocals
  (.ite (.cmp .equal (vv pFu) (.const 0)) hang
  (.seq (.assign .local saK (.const 0))
  (icGetP (C.mg (.e .instL)) saT (vv pH) (vv saK) (.ite (vv saT) (.return (.op .sub [vv saT, .const 1]))
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv pH)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 3))
    (.seq (.assign .local sbA (.load .one (vv lRp)))
    (.seq (.assign .local sbB (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.assign .local sbX (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
    (.ite (.op .and [.cmp .equal (vv sbA) (vv npN), .cmp .equal (vv sbB) (vv sbX)]) (.return (vv npR))
      (.return (vv pH))))))
  (.ite (.cmp .equal (vv lDg) (.const 4)) (saBin C fInternApp)
  (.ite (.cmp .equal (vv lDg) (.const 5)) (saBin C fInternLam)
  (.ite (.cmp .equal (vv lDg) (.const 6)) (saBin C fInternForallE)
  (.ite (.cmp .equal (vv lDg) (.const 7))
    (.seq (.assign .local sbA (.load .one (vv lRp)))
    (.seq (.assign .local sbB (.load .one (.op .add [vv lRp, .const 8])))
    (.seq (.assign .local sbC (.load .one (.op .add [vv lRp, .const 16])))
    (saRec sbX sbA (saRec sbY sbB (saRec sbW sbC
      (callX sbZ fInternLet [vv sbX, vv sbY, vv sbW] (saSetRet C))))))))
  (.ite (.cmp .equal (vv lDg) (.const 9))
    (.seq (.assign .local sbA (.load .one (vv lRp)))
    (.seq (.assign .local sbB (.load .one (.op .add [vv lRp, .const 8])))
    (.ite (.cmp .equal (vv lRn) (.const 2)) (.seq (.assign .local sbI (.const 0)) (saProj C))
    (.ite (.cmp .equal (vv lRn) (.const 3))
      (.seq (.assign .local sbI (.load .one (.op .add [vv lRp, .const 16]))) (saProj C)) hang))))
    (.return (vv pH)))))))))))))))

/-- `substConstAll`: the cache fresh before the walk and dropped after. -/
def saBody (C : Ctx) : ProgHOL 64 := prologue saWLocals
  (.seq (icClearC (C.mg (.e .instL)))
  (callX sbX fSaGo [vv pFu, vv pH, vv npN, vv npR]
  (.seq (icClearC (C.mg (.e .instL))) (.return (vv sbX)))))

structure SaCodes (C : Ctx) : Prop where
  self : C.code.lookup fSa = some (sbParams.map (fun p => (p, ShapeHOL.one)), saBody C, .one)
  go : C.code.lookup fSaGo = some (sbParams.map (fun p => (p, ShapeHOL.one)), saGoBody C, .one)
  app : C.code.lookup fInternApp = some ([(lEf, .one), (lEa, .one)], internAppBody, .one)
  lam : C.code.lookup fInternLam = some ([(lEf, .one), (lEa, .one)], bin2Body lamDataE 14, .one)
  fa : C.code.lookup fInternForallE = some ([(lEf, .one), (lEa, .one)], bin2Body forDataE 15, .one)
  lt : C.code.lookup fInternLet = some ([(lEty, .one), (lEvl, .one), (lEbd, .one)], letBody, .one)
  pj : C.code.lookup fInternProj = some ([(lEp, .one), (lEe, .one), (lIw, .one)], projBody, .one)

section
variable {σ : Type}

theorem sa_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ saLocals → (ctxEnv C ++ sbParams.zip vals).get x = none :=
  Knot.params_none C saLocals sbParams vals (by decide) (by decide)

theorem saW_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ saWLocals → (ctxEnv C ++ sbParams.zip vals).get x = none :=
  Knot.params_none C saWLocals sbParams vals (by decide) (by decide)

set_option maxHeartbeats 4000000 in
/-- **`substConstAllGo`** at fuel `fu`. -/
theorem saGo_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SaCodes C) (n : NIdx)
    (r : EIdx) : ∀ fu, fu < 2 ^ 64 → ∀ (s : AState) (h : EIdx),
      SpecR (σ := σ) (Pre C s (sbParams.zip [BitVec.ofNat 64 fu, Enc.idxW h, Enc.idxW n, Enc.idxW r])) (saGoBody C) s
        (substConstAllGo n r fu h) (PostE C) := by
  intro fu
  induction fu with
  | zero =>
    intro _ s h
    refine specR_prologue (postE_locals C) (sa_none C _) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, sbParams, ctxEnv]) (fun _ => specR_hangI)
      (fun h => absurd h (by decide))
  | succ k ih =>
    intro hk s h
    refine specR_prologue (postE_locals C) (sa_none C _) ?_
    have hk0 : BitVec.ofNat 64 (k + 1) ≠ 0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, sbParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hk0)
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [substConstAllGo]
    refine specR_assignI saK (.const 0) 0 (by decide) rfl ?_
    refine specR_icGetI saT pH saK (by decide) (by decide) h 0 (by decide) (by decide)
      (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get]) (fun o => ?_)
    cases o with
    | some w =>
      refine specR_ifI (vv saT) (Enc.idxW w + 1) (by simp [optW, optWG]) (fun _ => ?_)
        (fun hw => absurd hw (idxW_add_one_ne w))
      exact specR_returnI (.op .sub [vv saT, .const 1]) (Enc.idxW w)
        (by simp [sev, optW, optWG, BitVec.add_sub_cancel]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | none =>
    refine specR_ifI (vv saT) 0 (by simp [optW, optWG]) (fun hw => absurd rfl hw) (fun _ => ?_)
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
    refine specR_assignI lDh (vv pH) (Enc.idxW h) (by decide) (by simp +decide [Env.get, sbParams, ctxEnv]) ?_
    refine specR_viewP (C := C) h (by simp) (by simp +decide [Env.get] <;> rfl)
      (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun vw P hv htn hlen => ?_)
    refine specR_congr (view_bind_eq h vw _ s hv) ?_
    have hret : ∀ (Γ : Env) (M : Mem), Γ.get pH = some (Enc.idxW h) →
        SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ saLocals)) (.return (vv pH)) s (pure h) (PostE C) :=
      fun Γ M g => specR_returnI _ _ (by simp [sev, g]) (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    -- the record and the answer
    have hset : ∀ (Γ : Env) (M : Mem) (s3 : AState) (z : EIdx), Γ.get pH = some (Enc.idxW h) →
        Γ.get saK = some (BitVec.ofNat 64 0) → Γ.get sbZ = some (Enc.idxW z) →
        SpecR (σ := σ) (Inv C s3 Γ M (ctxLocals ++ saLocals)) (saSetRet C) s3
          (instLSet (h, 0) z >>= fun _ => pure z) (PostE C) := by
      intro Γ M s3 z gh gk gz
      unfold saSetRet
      refine specR_icSetI hok saT pH saK sbZ (by decide) (by decide) (by decide) h 0 z (by decide) (by decide)
        gh gk gz ?_
      exact specR_returnI (vv sbZ) (Enc.idxW z) (by simp +decide [gz])
        (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    -- one recursive call
    have hrec : ∀ (Γ : Env) (M : Mem) (x a : MlS) (e : EIdx) (s1 : AState) (rest : ProgHOL 64) (K : EIdx → AM EIdx),
        x ∈ ctxLocals ++ saLocals → Γ.get pFu = some (BitVec.ofNat 64 (k + 1)) → Γ.get a = some (Enc.idxW e) →
        Γ.get npN = some (Enc.idxW n) → Γ.get npR = some (Enc.idxW r) →
        (∀ e' s2, SpecR (σ := σ) (Inv C s2 ((x, Enc.idxW e') :: Γ) [] (ctxLocals ++ saLocals)) rest s2 (K e') (PostE C)) →
        SpecR (σ := σ) (Inv C s1 Γ M (ctxLocals ++ saLocals)) (saRec x a rest) s1 (substConstAllGo n r k e >>= K)
          (PostE C) := by
      intro Γ M x a e s1 rest K hx gF ga gN gR hK
      exact ILP.callE_spec x fSaGo sbParams [.op .sub [vv pFu, .const 1], vv a, vv npN, vv npR] (saGoBody C)
        [BitVec.ofNat 64 k, Enc.idxW e, Enc.idxW n, Enc.idxW r] (by decide) rfl hx hc.go
        ⟨by simp only [sev, sev_vv]; rw [gF]; simp; exact Ex.ofNat_succ_sub_one k, by simp [sev, ga], by simp [sev, gN],
          by simp [sev, gR], trivial⟩
        (ih (by omega) s1 e) hK
    cases vw with
    | const c us =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_loadI' sbA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW c) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encConst] using wordsAt_mem0 P (Enc.idxW c) [Enc.idxW us] []) ?_
      refine specR_loadI' sbB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW us) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encConst] using wordsAt_mem1 P (Enc.idxW c) (Enc.idxW us) [] []) ?_
      simp only [emptyLevels]
      refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
        (pin_emptyLevels_cell hok) sbX (by decide) ?_
      refine specR_ifI _ (boolW (c == n && us == C.pins.emptyLevels))
        (by simp +decide [sev, Env.get, sbParams, ctxEnv]; rw [eqIdx_w', eqIdx_w']; exact and_w _ _) (fun hw => ?_) (fun hw => ?_)
      · have e : (c == n && us == C.pins.emptyLevels) = true := by
          cases e : (c == n && us == C.pins.emptyLevels) <;> simp_all [boolW]
        rw [ite_eq_left e]
        exact specR_returnI _ _ (by simp +decide [sev, Env.get, sbParams, ctxEnv])
          (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
      · have e : (c == n && us == C.pins.emptyLevels) = false := by
          cases e : (c == n && us == C.pins.emptyLevels) <;> simp_all [boolW]
        rw [ite_eq_right (by simp [e])]
        exact hret _ _ (by simp +decide [Env.get, sbParams, ctxEnv])
    | app a b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      unfold saBin
      refine specR_loadI' sbA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encApp] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
      refine specR_loadI' sbB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encApp] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
      refine specR_dropM ?_
      simp only [bind_assoc]
      refine hrec _ _ sbX sbA a s _ _ (by decide) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get, sbParams, ctxEnv]) (fun a' s1 => ?_)
      refine hrec _ _ sbY sbB b s1 _ _ (by decide) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get, sbParams, ctxEnv]) (fun b' s2 => ?_)
      refine specR_congr (m' := internAppE a' b' >>= fun z => (instLSet (h, 0) z >>= fun _ => pure z)) (by first | rfl | (simp only [bind_assoc]; rfl)) ?_
      refine specR_internAppI ra hok hc.app sbZ (vv sbX) (vv sbY) a' b' (by decide) (by simp +decide [sev, Env.get])
        (by simp +decide [sev, Env.get]) (fun z s3 => ?_)
      exact hset _ _ _ z (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get]) (by simp +decide [Env.get])
    | lam a b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      unfold saBin
      refine specR_loadI' sbA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
      refine specR_loadI' sbB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
      refine specR_dropM ?_
      simp only [bind_assoc]
      refine hrec _ _ sbX sbA a s _ _ (by decide) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get, sbParams, ctxEnv]) (fun a' s1 => ?_)
      refine hrec _ _ sbY sbB b s1 _ _ (by decide) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get, sbParams, ctxEnv]) (fun b' s2 => ?_)
      refine specR_congr (m' := internLamE a' b' >>= fun z => (instLSet (h, 0) z >>= fun _ => pure z)) (by first | rfl | (simp only [bind_assoc]; rfl)) ?_
      refine specR_internLamI ra hok hc.lam sbZ (vv sbX) (vv sbY) a' b' (by decide) (by simp +decide [sev, Env.get])
        (by simp +decide [sev, Env.get]) (fun z s3 => ?_)
      exact hset _ _ _ z (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get]) (by simp +decide [Env.get])
    | forallE a b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      unfold saBin
      refine specR_loadI' sbA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW a) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P (Enc.idxW a) [Enc.idxW b] []) ?_
      refine specR_loadI' sbB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P (Enc.idxW a) (Enc.idxW b) [] []) ?_
      refine specR_dropM ?_
      simp only [bind_assoc]
      refine hrec _ _ sbX sbA a s _ _ (by decide) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get, sbParams, ctxEnv]) (fun a' s1 => ?_)
      refine hrec _ _ sbY sbB b s1 _ _ (by decide) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get, sbParams, ctxEnv]) (fun b' s2 => ?_)
      refine specR_congr (m' := internForallEE a' b' >>= fun z => (instLSet (h, 0) z >>= fun _ => pure z)) (by first | rfl | (simp only [bind_assoc]; rfl)) ?_
      refine specR_internForallEI ra hok hc.fa sbZ (vv sbX) (vv sbY) a' b' (by decide) (by simp +decide [sev, Env.get])
        (by simp +decide [sev, Env.get]) (fun z s3 => ?_)
      exact hset _ _ _ z (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get]) (by simp +decide [Env.get])
    | letE ty v b =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_loadI' sbA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW ty) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encLet] using wordsAt_mem0 P (Enc.idxW ty) [Enc.idxW v, Enc.idxW b] []) ?_
      refine specR_loadI' sbB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW v) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encLet] using wordsAt_mem1 P (Enc.idxW ty) (Enc.idxW v) [Enc.idxW b] []) ?_
      refine specR_loadI' sbC _ (P + 16) (P + BitVec.ofNat 64 16) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encLet] using wordsAt_mem2 P (Enc.idxW ty) (Enc.idxW v) (Enc.idxW b) [] []) ?_
      refine specR_dropM ?_
      simp only [bind_assoc]
      refine hrec _ _ sbX sbA ty s _ _ (by decide) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get, sbParams, ctxEnv]) (fun t' s1 => ?_)
      refine hrec _ _ sbY sbB v s1 _ _ (by decide) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get, sbParams, ctxEnv]) (fun v' s2 => ?_)
      refine hrec _ _ sbW sbC b s2 _ _ (by decide) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, sbParams, ctxEnv])
        (by simp +decide [Env.get, sbParams, ctxEnv]) (fun b' s3 => ?_)
      refine specR_congr (m' := internLetEE t' v' b' >>= fun z => (instLSet (h, 0) z >>= fun _ => pure z)) (by first | rfl | (simp only [bind_assoc]; rfl)) ?_
      refine specR_internLetI ra hok hc.lt sbZ (vv sbX) (vv sbY) (vv sbW) t' v' b' (by decide)
        (by simp +decide [sev, Env.get]) (by simp +decide [sev, Env.get]) (by simp +decide [sev, Env.get]) (fun z s4 => ?_)
      exact hset _ _ _ z (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get]) (by simp +decide [Env.get])
    | proj nm i e =>
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      have hlenp : (encEView (.proj nm i e)).length = 2 + (Enc.limbs i).length := by simp [encEView, Enc.encProj]; omega
      refine specR_loadI' sbA (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW nm) (by decide) (by simp) (by simp)
        (by simpa [encEView, Enc.encProj] using wordsAt_mem0 P (Enc.idxW nm) (Enc.idxW e :: Enc.limbs i) []) ?_
      refine specR_loadI' sbB _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW e) (by decide) (by simp +decide [sev]) rfl
        (by simpa [encEView, Enc.encProj] using wordsAt_mem1 P (Enc.idxW nm) (Enc.idxW e) (Enc.limbs i) []) ?_
      have hproj : ∀ (Γ : Env) (M : Mem), i < 2 ^ 64 → Γ.get sbI = some (BitVec.ofNat 64 i) →
          Γ.get sbA = some (Enc.idxW nm) → Γ.get sbB = some (Enc.idxW e) → Γ.get pFu = some (BitVec.ofNat 64 (k + 1)) →
          Γ.get npN = some (Enc.idxW n) → Γ.get npR = some (Enc.idxW r) →
          Γ.get pH = some (Enc.idxW h) → Γ.get saK = some (BitVec.ofNat 64 0) →
          SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ saLocals)) (saProj C) s
            (substConstAllGo n r k e >>= fun e' => (internE (.proj nm i e') >>= fun x =>
              (instLSet (h, 0) x >>= fun _ => pure x))) (PostE C) := by
        intro Γ M hi gI gA gB gF gN gR gH gK
        unfold saProj
        by_cases h63 : i < 2 ^ 63
        swap
        · exact specR_ifI _ 1 (by simp only [sev, sev_vv]; simp +decide [gI, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
            (fun _ => specR_hangI) (fun h => absurd h (by decide))
        refine specR_ifI _ 0 (by simp only [sev, sev_vv]; simp +decide [gI, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
          (fun h => absurd rfl h) (fun _ => ?_)
        refine hrec _ _ sbX sbB e s _ _ (by decide) gF gB gN gR (fun e' s1 => ?_)
        refine specR_congr (m' := internProjE nm i e' >>= fun z => (instLSet (h, 0) z >>= fun _ => pure z)) (by first | rfl | (simp only [bind_assoc]; rfl)) ?_
        refine specR_internProjI ra hok hc.pj sbZ (vv sbA) (vv sbX) (vv sbI) nm i e' h63 (by decide)
          (by simp +decide [sev, Env.get_cons, gA]) (by simp [sev, Env.get_cons]) (by simp +decide [sev, Env.get_cons, gI])
          (fun z s2 => ?_)
        exact hset _ _ _ z (by simp +decide [Env.get_cons, gH]) (by simp +decide [Env.get_cons, gK]) (by simp +decide [Env.get])
      by_cases i0 : i = 0
      · subst i0
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hlenp, Enc.limbs, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_assignI sbI (.const 0) 0 (by decide) rfl ?_
        exact hproj _ _ (by decide) (by simp) (by simp +decide [Env.get]) (by simp +decide [Env.get])
          (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get, sbParams, ctxEnv])
          (by simp +decide [Env.get, sbParams, ctxEnv])
          (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get])
      by_cases ib : i < 2 ^ 64
      · have hl : Enc.limbs i = [BitVec.ofNat 64 i] := by rw [limbs_small i ib]; simp [i0]
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlenp, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hlenp, hl, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        refine specR_loadI' sbI _ (P + 16) (P + BitVec.ofNat 64 16) (BitVec.ofNat 64 i) (by decide)
          (by simp +decide [sev, Env.get_cons]) rfl
          (by simpa [encEView, Enc.encProj, hl] using wordsAt_mem2 P (Enc.idxW nm) (Enc.idxW e) (BitVec.ofNat 64 i) [] []) ?_
        exact hproj _ _ ib (by simp) (by simp +decide [Env.get]) (by simp +decide [Env.get])
          (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get, sbParams, ctxEnv])
          (by simp +decide [Env.get, sbParams, ctxEnv])
          (by simp +decide [Env.get, sbParams, ctxEnv]) (by simp +decide [Env.get])
      have hge : 2 ≤ (Enc.limbs i).length := by
        have := (Big.limbs_length_lt_iff i 1).not.mpr (by simp [Big.B]; omega); omega
      have hsh' : 2 + (Enc.limbs i).length < 2 ^ 61 := by rw [← hlenp]; exact hlen
      have hn2 : BitVec.ofNat 64 (2 + (Enc.limbs i).length) ≠ 2#64 := by
        intro e'; have := congrArg BitVec.toNat e'; simp at this; omega
      have hn3 : BitVec.ofNat 64 (2 + (Enc.limbs i).length) ≠ 3#64 := by
        intro e'; have := congrArg BitVec.toNat e'; simp at this; omega
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlenp, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn2)
        (fun h => absurd rfl h) (fun _ => ?_)
      exact specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, hlenp, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn3)
        (fun h => absurd rfl h) (fun _ => specR_hangI)
    | _ =>
      all_goals
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun h => absurd rfl h) (fun _ => ?_)
        exact hret _ _ (by simp +decide [Env.get, sbParams, ctxEnv])


/-- **`substConstAll`** at fuel `fu`: the cache cleared, the walk, the cache cleared. -/
theorem sa_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : SaCodes C) (n : NIdx)
    (r : EIdx) : ∀ fu, fu < 2 ^ 64 → ∀ (s : AState) (h : EIdx),
      SpecR (σ := σ) (Pre C s (sbParams.zip [BitVec.ofNat 64 fu, Enc.idxW h, Enc.idxW n, Enc.idxW r])) (saBody C) s
        (substConstAll n r fu h) (PostE C) := by
  intro fu hf s h
  refine specR_prologue (postE_locals C) (saW_none C _) ?_
  unfold substConstAll
  refine specR_icClearI hok (by decide) ?_
  refine ILP.callE_spec sbX fSaGo sbParams [vv pFu, vv pH, vv npN, vv npR] (saGoBody C)
    [BitVec.ofNat 64 fu, Enc.idxW h, Enc.idxW n, Enc.idxW r] (by decide) rfl (by decide) hc.go
    ⟨by simp +decide [sev, ExP.Env.get_kill_of_not_mem, Env.get, sbParams, ctxEnv],
      by simp +decide [sev, ExP.Env.get_kill_of_not_mem, Env.get, sbParams, ctxEnv],
      by simp +decide [sev, ExP.Env.get_kill_of_not_mem, Env.get, sbParams, ctxEnv],
      by simp +decide [sev, ExP.Env.get_kill_of_not_mem, Env.get, sbParams, ctxEnv], trivial⟩
    (saGo_spec ra C hok hc n r fu hf _ h) (fun x s1 => ?_)
  refine specR_icClearI hok (by decide) ?_
  exact specR_returnI (vv sbX) (Enc.idxW x) (by simp +decide [ExP.Env.get_kill_of_not_mem])
    (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
