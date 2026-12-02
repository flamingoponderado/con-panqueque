import ConPanqueque.T.Decl.NatPin
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The division family's environment guard (`checkDivModPinAtFe2`)

At a definition of `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft` or
`Nat.shiftRight`, con-ron's `checkDivModPin` first reads the environment with the definition pushed:
`divModEnvGuard` (the structural guard `natOpGuard`, the operation's pinned type `natOpStoredOk`, the pinned
`Eq` stored, the `Bool` constructors stored at the type `Bool`), then the stored value.  The port reads the
environment without the definition, as the structural gate's `ngBody` does; any `false` stops (the twin then
fails too).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

def fDmg := ofString "divModEnvAt"
def dmgLocals : List MlS := [npN, npP, npL, npT, npR, npA, npW, npQ, npD, npE]

/-- `boolCtorTyped` at the constructor pin `i` (the definition's own name stops): stored, its type the
interned `Bool`; anything else stops. -/
def btStep (C : Ctx) (i : Nat) (k : ProgHOL 64) : ProgHOL 64 :=
  ldPin C npA i
  (.ite (.cmp .equal (vv npA) (vv npN)) hang
  (envFindP C npW (vv npA)
  (.ite (.cmp .equal (vv npW) (.const 0)) hang
  (.seq (.assign .local npQ (.op .sub [vv npW, .const 1]))
  (.seq (.assign .local npT (.load .one (.op .add [vv npQ, .const 24])))
  (ldPin C npD PIN_BOOL
  (.seq (.assign .local npE (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
  (.seq (.call (some (some (.local, npR), none)) fInternConst [vv npD, vv npE])
  (.ite (.cmp .notEqual (vv npT) (vv npR)) hang k)))))))))

/-- The guard's reads, the definition's constant value at `npC`. -/
def dmgBody (C : Ctx) : ProgHOL 64 := prologue dmgLocals
  (.seq (.assign .local npN (.load .one (vv npC)))
  (.seq (.assign .local npP (.load .one (.op .add [vv npC, .const 8])))
  (.seq (.assign .local npL (.load .one (vv npP)))
  (.seq (.assign .local npT (.load .one (.op .add [vv npC, .const 16])))
  (.seq (.call (some (some (.local, npR), none)) fNl [vv npN])
  (.ite (.cmp .equal (vv npR) (.const 0)) hang
  (.seq (.call (some (some (.local, npR), none)) fNd [vv npN])
  (.ite (.cmp .equal (vv npR) (.const 0)) hang
  (.seq (.call (some (some (.local, npR), none)) fNb [vv npN])
  (.ite (.cmp .equal (vv npR) (.const 0)) hang
  (.ite (.cmp .notEqual (vv npL) (.const 0)) hang
  (.seq (.call (some (some (.local, npR), none)) fNty [vv npN, vv npT])
  (.ite (.cmp .equal (vv npR) (.const 0)) hang
  (ldPin C npA PIN_EQ
  (.ite (.cmp .equal (vv npA) (vv npN)) hang
  (envFindP C npW (vv npA)
  (.ite (.cmp .equal (vv npW) (.const 0)) hang
  (btStep C PIN_BOOL_TRUE (btStep C PIN_BOOL_FALSE (.return (.const 0)))))))))))))))))))))

section
variable {σ : Type}

theorem dmg_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ dmgLocals → (ctxEnv C ++ [npC].zip vals).get x = none :=
  Knot.params_none C dmgLocals [npC] vals (by decide) (by decide)

/-- One `Bool` constructor (`btStep`). -/
theorem bt_step {β : Type} (ra : ConPanqueque.Hash.RuntimeAssumptions) (C0 : Ctx) (hok0 : CtxOK C0)
    (hc : NlCodes C0) (i : Nat) (hi : i < pinCount) (ci0 : IConstantInfo)
    (H : List (BitVec 64)) (hH : C0.H <+: H) (s : AState) (Γ0 : Env) (R : β → BitVec 64 → AState → PState σ → Prop)
    (gN : Γ0.get npN = some (Enc.idxW ci0.name)) (gKb : Γ0.get lKb = some C0.KB)
    (k : ProgHOL 64) (G : Bool → AM β)
    (hk : ∀ H' s' Γ', H <+: H' → Γ'.get npN = some (Enc.idxW ci0.name) → Γ'.get lKb = some C0.KB →
      SpecR (σ := σ) (Inv (ctxH C0 H') s' Γ' [] (ctxLocals ++ dmgLocals)) k s' (G true) R) :
    SpecR (σ := σ) (Inv (ctxH C0 H) s Γ0 [] (ctxLocals ++ dmgLocals)) (btStep C0 i k) s
      (pinAt i >>= fun a => (match (C0.fe.push ci0).find? a with
          | some ci => (do
            let bn ← boolName
            let boolTy ← constE bn
            pure (ci.toConstantVal.type == boolTy))
          | none => pure false) >>= G) R := by
  have hok := ctxOK_H hok0 H
  unfold btStep ldPin
  refine specR_pinAtI hok i hi npA (by decide) ?_
  generalize (ctxH C0 H).pins.names[i]'(by rw [hok.pinsRel.1]; exact hi) = a
  refine specR_ifI _ (boolW (a == ci0.name)) (by simp +decide [sev, Env.get, gN]; exact eqIdx_w' _ _)
    (fun h => specR_hangI) (fun h => ?_)
  have e : (ci0.name == a) = false := by
    cases e : (a == ci0.name) <;> simp_all [boolW]
    intro h'; exact e h'.symm
  rw [IFEnv.find?_push, ite_eq_right (by simp [e])]
  refine specR_envFindI hok hc.mg hc.mp npW (vv npA) a (by decide) (by simp) (by simp +decide [Env.get, gKb]; rfl) ?_
  have hrel := find_rel hok a
  revert hrel
  rcases hfind : (ctxH C0 H).fe.find? a with _ | ci
  · intro hrel; simp only at hrel
    rw [hrel]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => specR_hangI)
      (fun h => absurd h (by decide))
  intro ⟨o, hm, hci⟩
  rw [hm]
  have hf0 : C0.fe.find? a = some ci := hfind
  rw [hf0]
  refine specR_atEntry fun t ht => ?_
  have hoE : o < (ctxH C0 H).EN := Nat.lt_of_lt_of_le (cie_lt hci) ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI npQ _ (ecell (ctxH C0 H) o) (by decide) (by simp [sev, optWG]; exact ecell_succ_sub _ o) ?_
  obtain ⟨-, -, hty⟩ := hci.1
  refine specR_envLoadI npT (.op .add [vv npQ, .const 24]) (o + 3) _ (by decide)
    (by simp +decide [sev, vv]; exact ecell_add24 _ o) (by simpa using hty) ?_
  simp only [boolName, pinBool, constE, emptyLevels, bind_assoc]
  refine specR_pinAtI hok PIN_BOOL (by decide) npD (by decide) ?_
  refine specR_pinXI hok pinEmptyLevels 0 (ctxH C0 H).pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) npE (by decide) ?_
  refine ILP.callE_spec npR fInternConst [lEn, lEus] [vv npD, vv npE] constBody
    [_, Enc.idxW (ctxH C0 H).pins.emptyLevels] (by decide) rfl (by decide) hc.ic
    ⟨by first | (simp <;> rfl) | rfl, by first | (simp <;> rfl) | rfl, trivial⟩
    (by exact const_body_spec ra (ctxH C0 H) hok s _ _) (fun bc s1 => ?_)
  refine specR_ifI _ (boolW (!(ci.toConstantVal.type == bc)))
    (by simp +decide [sev, Env.get]; exact neIdx_w _ _) (fun h => specR_hangI) (fun h => ?_)
  have he : (ci.toConstantVal.type == bc) = true := by
    cases e : (ci.toConstantVal.type == bc) <;> simp_all [boolW]
  simp only [he, pure_bind]
  exact hk H s1 _ (List.prefix_refl _) (by simp +decide [Env.get, gN]) (by simp +decide [Env.get, gKb])

/-- **The division family's environment guard and stored value** at the environment with the definition
pushed. -/
theorem dmg_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : NgCodes C) (s : AState)
    (cv : IConstantVal) (v : EIdx) (hint : ConLeche.ReducibilityHint) (q o : Nat)
    (hn : C.H[q]? = some (Enc.idxW cv.name)) (hl : C.H[q + 1]? = some (cellA C o))
    (ht : C.H[q + 2]? = some (Enc.idxW cv.type)) (hb : BlkAt C.H o (cv.levelParams.map Enc.idxW))
    (hlen : cv.levelParams.length < 2 ^ 62) :
    SpecR (σ := σ) (Pre C s [(npC, cellA C q)]) (dmgBody C) s
      (checkDivModPinAtFe2 (C.fe.push (.defnInfo cv v hint)) cv.name) (PostNG C v) := by
  refine specR_prologue (postNG_locals C v) (dmg_none C [cellA C q]) ?_
  set ci : IConstantInfo := .defnInfo cv v hint with hci
  have hcn : ci.name = cv.name := rfl
  unfold checkDivModPinAtFe2 divModEnvGuard
  rw [natOpGuard_eq]
  simp only [bind_assoc]
  refine UD.specR_heapLoadI' (C := C) npN _ q _ hn (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
  refine UD.specR_heapLoadI' (C := C) npP _ (q + 1) _ hl (by decide)
    (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add8 C q) ?_
  refine UD.specR_heapLoadI' (C := C) npL _ o _ (by simpa using hb.1) (by decide) (by simp +decide [Env.get]) ?_
  refine UD.specR_heapLoadI' (C := C) npT _ (q + 2) _ ht (by decide)
    (by simp +decide [sev, Env.get, ctxEnv]; exact cellA_add_ofNat C q 2) ?_
  rw [← hcn]
  refine specR_boolCall npR fNl [npN] [vv npN] (nlBody C) [Enc.idxW ci.name] (by decide) rfl (by decide) hc.fnl
    ⟨by simp +decide [Env.get], trivial⟩ (nl_spec ra C hok hc.nl s ci rfl) (fun b1 s1 H1 hp1 => ?_)
  refine specR_ifI _ (boolW (!b1)) (by simp +decide [sev, Env.get]; exact eqz_w _) (fun _ => specR_hangI) (fun h1 => ?_)
  have e1 : b1 = true := by cases b1 <;> simp_all [boolW]
  subst e1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok1 := ctxOK_H hok H1
  simp only [bind_assoc]
  rw [← bind_assoc]
  refine specR_boolCall npR fNd [npN] [vv npN] (ndBody (ctxH C H1)) [Enc.idxW ci.name] (by decide) rfl (by decide)
    hc.fnd ⟨by simp +decide [Env.get], trivial⟩ (nd_spec (ctxH C H1) hok1 (by ctx_tr hc.nl) s1 ci)
    (fun b2 s2 H2 hp2 => ?_)
  refine specR_ifI _ (boolW (!b2)) (by simp +decide [sev, Env.get]; exact eqz_w _) (fun _ => specR_hangI) (fun h2 => ?_)
  have e2 : b2 = true := by cases b2 <;> simp_all [boolW]
  subst e2
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hok2 := ctxOK_H hok H2
  refine specR_boolCall npR fNb [npN] [vv npN] (nbBody (ctxH C H2)) [Enc.idxW ci.name] (by decide) rfl (by decide)
    hc.fnb ⟨by simp +decide [Env.get], trivial⟩ (nb_spec ra (ctxH C H2) hok2 (by ctx_tr hc.nl) s2 ci)
    (fun g s3 H3 hp3 => ?_)
  refine specR_ifI _ (boolW (!g)) (by simp +decide [sev, Env.get]; exact eqz_w _) (fun _ => specR_hangI) (fun h3 => ?_)
  have e3 : g = true := by cases g <;> simp_all [boolW]
  subst e3
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hf : (C.fe.push (.defnInfo cv v hint)).find? (IConstantInfo.defnInfo cv v hint).name =
      some (.defnInfo cv v hint) := by rw [IFEnv.find?_push]; simp
  simp only [natOpStoredOk, hci, hf]
  refine specR_ifI _ (boolW (!cv.levelParams.isEmpty)) (by simp +decide [sev, Env.get]; exact notEmpty_w _ (by omega))
    (fun _ => specR_hangI) (fun h4 => ?_)
  have e4 : cv.levelParams.isEmpty = true := by cases e : cv.levelParams.isEmpty <;> simp_all [boolW]
  rw [ite_eq_left e4]
  have hok3 := ctxOK_H hok H3
  simp only [bind_assoc]
  refine specR_boolCall npR fNty [npN, npX] [vv npN, vv npT] (ntyBody (ctxH C H3)) [Enc.idxW ci.name, Enc.idxW cv.type]
    (by decide) rfl (by decide) hc.fnty ⟨by simp +decide [Env.get]; rfl, by simp +decide [Env.get], trivial⟩
    (nty_spec ra (ctxH C H3) hok3 (by ctx_tr hc.nl) s3 ci cv.type) (fun d s4 H4 hp4 => ?_)
  refine specR_ifI _ (boolW (!d)) (by simp +decide [sev, Env.get]; exact eqz_w _) (fun _ => specR_hangI) (fun h5 => ?_)
  have e5 : d = true := by cases d <;> simp_all [boolW]
  subst e5
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  -- the pinned `Eq`
  have hok4 := ctxOK_H hok H4
  simp only [eqStored, pinEq, bind_assoc]
  unfold ldPin
  refine specR_pinAtI hok4 PIN_EQ (by decide) npA (by decide) ?_
  generalize (ctxH C H4).pins.names[PIN_EQ]'(by rw [hok4.pinsRel.1]; decide) = a
  refine specR_ifI _ (boolW (a == ci.name)) (by simp +decide [sev, Env.get]; exact eqIdx_w' _ _)
    (fun h => specR_hangI) (fun h => ?_)
  have e : (ci.name == a) = false := by
    rcases Bool.eq_false_or_eq_true (a == ci.name) with e' | e'
    · simp [e', boolW] at h
    · simp only [beq_eq_false_iff_ne, ne_eq] at e' ⊢; exact fun h' => e' h'.symm
  rw [IFEnv.find?_push, ite_eq_right (by rw [← hci]; simpa using e)]
  refine specR_envFindI hok4 hc.nl.mg hc.nl.mp npW (vv npA) a (by decide) (by simp)
    (by simp +decide [Env.get, ctxEnv]; rfl) ?_
  have hrel := find_rel hok4 a
  revert hrel
  rcases hfind : (ctxH C H4).fe.find? a with _ | ci'
  · intro hrel; simp only at hrel
    rw [hrel]
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => specR_hangI)
      (fun h => absurd h (by decide))
  intro ⟨o', hm, hci'⟩
  rw [hm]
  have hf0 : C.fe.find? a = some ci' := hfind
  rw [hf0]
  refine specR_atEntry fun t ht => ?_
  have hoE : o' < (ctxH C H4).EN := Nat.lt_of_lt_of_le (cie_lt hci') ht.sr.env.1.len
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact ecell_succ_ne hok4 hoE)
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [Option.isSome_some, pure_bind, Bool.not_true, Bool.false_eq_true, ite_false, boolTrueName, pinBoolTrue,
    boolFalseName, pinBoolFalse, bind_assoc]
  -- the `Bool` constructors
  refine bt_step ra C hok hc.nl PIN_BOOL_TRUE (by decide) ci H4 (hp1.trans (hp2.trans (hp3.trans hp4))) s4 _ _
    (by simp +decide [Env.get]; try rfl) (by simp +decide [Env.get, ctxEnv]) _ _ (fun H5 s5 Γ5 hp5 g1 g2 => ?_)
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc]
  refine bt_step ra C hok hc.nl PIN_BOOL_FALSE (by decide) ci H5 (hp1.trans (hp2.trans (hp3.trans (hp4.trans hp5))))
    s5 _ _ g1 g2 _ _ (fun H6 s6 Γ6 hp6 _ _ => ?_)
  simp only [ite_true, hci, hf]
  exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, H6, hp1.trans (hp2.trans (hp3.trans (hp4.trans (hp5.trans hp6)))),
    sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Decl
