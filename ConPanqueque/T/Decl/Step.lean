import ConPanqueque.T.Decl.StepRuns
import ConPanqueque.T.Decl.StepKd
import ConPanqueque.T.Decl.StepKo
import ConPanqueque.T.Ind.IndArm2
import ConPanqueque.T.Decl.Axiom
import ConPanqueque.T.Quot.KqSpec
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# One record of the fold: `checkDeclStep`

The record's declaration is encoded in the value heap at `o`: its kind word, then its constant value (name,
level-parameter block, type), then the kind's fields (value, hint). A one-constant record goes through
`stepKind` (`StepRuns`), an inductive block through `Ind.kiBody`; any other kind word stops.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- A record's constant value in the value heap at `q`, with what the front door and the install need. -/
def RecCV (C : Ctx) (q : Nat) (cv : IConstantVal) : Prop :=
  ∃ (ol : Nat) (ks : List ConLeche.Name), C.H[q]? = some (Enc.idxW cv.name) ∧ C.H[q + 1]? = some (cellA C ol) ∧
    C.H[q + 2]? = some (Enc.idxW cv.type) ∧ BlkAt C.H ol (cv.levelParams.map Enc.idxW) ∧
    cv.levelParams.length < 2 ^ 59 ∧ ∃ hkl : ks.length = cv.levelParams.length,
    (∀ j (hj : j < cv.levelParams.length), denoteN C.St.ns cv.levelParams[j] = some (ks[j]'(by omega))) ∧
    (denoteE C.St cv.type).isSome = true

/-- The inductive step's facts about the twin and the store floor (not code), at the record's block. -/
structure IndSem (C : Ctx) (block : List IConstantInfo) (nP : Nat) : Prop where
  fr : ConPanqueque.Front.FrontOK C
  an : denoteN C.St.ns Ind.anonH = some .anonymous
  bi : BasisInv C
  run : Ind.IndRun C block nP

/-- A record's declaration in the value heap at `o`. -/
def RecOK (C : Ctx) (o : Nat) : IDeclaration → Prop
  | .defnDecl cv v hint => C.H[o]? = some 1 ∧ RecCV C (o + 1) cv ∧ C.H[o + 4]? = some (Enc.idxW v) ∧
      C.H[o + 5]? = some (BitVec.ofNat 64 (hintN hint)) ∧ hintN hint < 2 ^ 63 ∧ (denoteE C.St v).isSome = true
  | .thmDecl cv v => C.H[o]? = some 2 ∧ RecCV C (o + 1) cv ∧ C.H[o + 4]? = some (Enc.idxW v)
  | .opaqueDecl cv v => C.H[o]? = some 3 ∧ RecCV C (o + 1) cv ∧ C.H[o + 4]? = some (Enc.idxW v)
  | .indDecl block nP => C.H[o]? = some 4 ∧ IndSem C block nP ∧ ∃ ob, C.H[o + 1]? = some (BitVec.ofNat 64 nP) ∧
      C.H[o + 2]? = some (cellA C ob) ∧ Ind.IndBlk C C.H ob block ∧ block.length < 2 ^ 59 ∧ nP < 2 ^ 59 ∧
      ∀ i (hi : i < block.length), block[i].toConstantVal.levelParams.length < 2 ^ 59
  | .axiomDecl cv => C.H[o]? = some 5 ∧ RecCV C (o + 1) cv ∧ ∃ w, C.H[o + 4]? = some w
  | .quotDecl k cv => C.H[o]? = some 6 ∧ RecCV C (o + 1) cv ∧ C.H[o + 4]? = some (BitVec.ofNat 64 (Quot.qkN k))

def fKd := ofString "checkDefn"
def fKt := ofString "checkThm"
def fKo := ofString "checkOpaque"
def fStep := ofString "checkDeclStep"
def stepBody (C : Ctx) : ProgHOL 64 := prologue stLocals
  (.seq (.assign .local stT (.load .one (vv stQ)))
  (.ite (.cmp .equal (vv stT) (.const 1)) (stepKind C fKd true [vv stS])
  (.ite (.cmp .equal (vv stT) (.const 2)) (stepKind C fKt false)
  (.ite (.cmp .equal (vv stT) (.const 3)) (stepKind C fKo false)
  (.ite (.cmp .equal (vv stT) (.const 4))
    (.seq (.call (some (some (.local, stR), none)) Ind.fKi [vv stQ, vv stS]) (.return (vv stR)))
  (.ite (.cmp .equal (vv stT) (.const 5)) (stepKind C fKa false)
  (.ite (.cmp .equal (vv stT) (.const 6)) (stepKind C Quot.fKq false)
    rejectP)))))))



section
variable {σ : Type}

/-- The inductive record's code. With `IndSem`, what its step needs beyond the fold's own invariants; both read
only the code, the layout, the store floor and the pins, which the fold keeps. -/
structure IndCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  ki : C.code.lookup Ind.fKi = some (Ind.kiParams.map (fun p => (p, ShapeHOL.one)), Ind.kiBody C, .one)
  kc : Ind.KICodes mode C

set_option maxRecDepth 8000 in
/-- **One record** of the fold. -/
theorem step_spec (mode : ConLeche.CheckMode) (pins : List INatOpPinSet) (C : Ctx) (hok : CtxOK C)
    (hc : DeclCodes mode C) (hdk : DmKdCodes mode C) (ra : ConPanqueque.Hash.RuntimeAssumptions) (hs : C.side = false)
    (hpl : C.saved = none) (hg : TblGate C.fe) (hF : FlagsOK C.fe) (hL : LitsPinned C.fe C.pins)
    (hkd : C.code.lookup fKd = some (kddParams.map (fun p => (p, ShapeHOL.one)), kdBody C, .one))
    (hkt : C.code.lookup fKt = some (kdParams.map (fun p => (p, ShapeHOL.one)), ktBody C, .one))
    (hko : C.code.lookup fKo = some (kdParams.map (fun p => (p, ShapeHOL.one)), koBody C, .one))
    (hka : C.code.lookup fKa = some (kdParams.map (fun p => (p, ShapeHOL.one)), kaBody C, .one))
    (heqS : ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState) (lu lv : ConLeche.Level),
      denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostLB (ctxH C H) o w s' st))
    (hic : IndCodes mode C)
    (hkq : C.code.lookup Quot.fKq = some (kdParams.map (fun p => (p, ShapeHOL.one)), Quot.kqBody C, .one))
    (hqc : Quot.QCodes mode C) (hfr : ConPanqueque.Front.FrontOK C) (hrp : RpCodes mode C)
    (hA : denoteN C.St.ns default = some .anonymous)
    (heqA : ∀ (C' : Ctx), SameLay C C' → CtxOK C' → ∀ (H : List (BitVec 64)) (u v : LIdx) (s : AState)
      (lu lv : ConLeche.Level), denoteL s.store.ls u = some lu → denoteL s.store.ls v = some lv → CachesOK s →
      SpecR (σ := σ) (Pre (ctxH C' H) s [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s (lvlEq? u v)
        (fun o w s' st => LLeq.PostLB (ctxH C' H) o w s' st))
    (hLE : ∀ (H : List (BitVec 64)) s1 (u v : LIdx), C.H <+: H → (denoteL s1.store.ls u).isSome = true →
      (denoteL s1.store.ls v).isSome = true →
      SpecR (σ := σ) (Pre (ctxH C H) s1 [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s1 (lvlEq? u v)
        (LLeq.PostLB (ctxH C H)))
    (o : Nat) (d : IDeclaration) (hrec : RecOK C o d) (s : AState) (hmode : mode = .verified) (env : ConLeche.Env)
    (hseq : ConPanqueque.Bridge.SeqOK env C.fe s) (hden : ∃ d', Frontend.denoteDecl s.store d = some d')
    (wS : BitVec 64) (hS : wS = 0 ∨ SetsRep C.HB C.H wS pins)
    (pinsP : List ConLeche.NatOpPinSet) (hpins : PinsDenote s.store pins pinsP) :
    SpecR (σ := σ) (Pre C s ([stQ, stS].zip [cellA C o, wS])) (stepBody C) s (checkDeclStep mode pins C.fe d)
      (PostStep C) := by
  refine specR_prologue (postStep_locals C) (st_none C [cellA C o, wS]) ?_
  cases d
  case defnDecl cv v hint =>
    obtain ⟨h1, ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩, hv, hh, hhint, hvD⟩ := hrec
    refine UD.specR_heapLoadI' (C := C) stT _ o _ h1 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact stepKind_spec mode pins C hok hpl o wS 1 _ cv.name (Enc.idxW v) (BitVec.ofNat 64 (hintN hint)) fKd true [vv stS] [wS]
      kddParams (kdBody C) hn hv hh (.inr ⟨rfl, rfl⟩) (by decide) rfl hkd s (fun hstr s' =>
        kd_spec mode pins C hok hc hdk ra hs hpl hg hF hL cv hstr v hint (o + 1) ol hn hl ht hb hlen ks hkl hks htyD hvD
          hhint s' wS hS)
  case thmDecl cv v =>
    obtain ⟨h1, ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩, hv⟩ := hrec
    refine UD.specR_heapLoadI' (C := C) stT _ o _ h1 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact stepKind_spec mode pins C hok hpl o wS 2 _ cv.name (Enc.idxW v) 0 fKt false [] []
      kdParams (ktBody C) hn hv rfl (.inl ⟨rfl, rfl⟩) (by decide) rfl hkt s (fun hstr s' =>
        kt_spec mode pins C hok hc ra hs hpl hg hF hL heqS cv hstr v (o + 1) ol hn hl ht hb hlen ks hkl hks htyD s')
  case opaqueDecl cv v =>
    obtain ⟨h1, ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩, hv⟩ := hrec
    refine UD.specR_heapLoadI' (C := C) stT _ o _ h1 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact stepKind_spec mode pins C hok hpl o wS 3 _ cv.name (Enc.idxW v) 0 fKo false [] []
      kdParams (koBody C) hn hv rfl (.inl ⟨rfl, rfl⟩) (by decide) rfl hko s (fun hstr s' =>
        ko_spec mode pins C hok hc ra hs hpl hg hF hL cv v (o + 1) ol hn hl ht hb hlen ks hkl hks htyD hrp hfr hA hstr s')
  case axiomDecl cv =>
    obtain ⟨h1, ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩, wv, hv⟩ := hrec
    refine UD.specR_heapLoadI' (C := C) stT _ o _ h1 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact stepKind_spec mode pins C hok hpl o wS 5 _ cv.name wv 0 fKa false [] []
      kdParams (kaBody C) hn hv rfl (.inl ⟨rfl, rfl⟩) (by decide) rfl hka s (fun hstr s' =>
        ka_spec mode pins C hok hc ra hs hpl hg hF hL cv wv (o + 1) ol hn hl ht hb hlen ks hkl hks htyD hkq hqc hfr hA hstr s')
  case indDecl block nP =>
    obtain ⟨h1, hie, ob, hq1, hq2, hblk, hlen, hnP, hlp⟩ := hrec
    obtain ⟨d', hd'⟩ := hden
    have hbP : ∃ bP, Frontend.denoteCIList s.store block = some bP := by
      simp only [Frontend.denoteDecl] at hd'
      cases hb : Frontend.denoteCIList s.store block with
      | none => rw [hb] at hd'; simp at hd'
      | some bl => exact ⟨bl, rfl⟩
    obtain ⟨bP, hbP⟩ := hbP
    refine UD.specR_heapLoadI' (C := C) stT _ o _ h1 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_congr (m' := checkDeclStep mode pins C.fe (.indDecl block nP) >>= fun fe => pure fe) (by simp) ?_
    refine specR_callNC (C := C) (D := ctxLocals ++ stLocals) stR Ind.fKi Ind.kiParams [vv stQ, vv stS] (Ind.kiBody C)
      [cellA C o, wS] (by decide) rfl (by decide) hic.ki ?_ (Ind.PostBlk C)
      (fun a w s' C' => ∃ EH envM tblM H, C' = ctxNewT C a EH envM tblM H ∧ C.EH <+: EH ∧ C.H <+: H ∧ CtxOK C' ∧
        TblGate a ∧ FlagsOK a ∧ LitsPinned a C.pins)
      (fun a w s' st ⟨EH, envM, tblM, H, hpE, hpH, hokN, hsr, hgt, hfl, hlp⟩ =>
        ⟨ctxNewT C a EH envM tblM H, ⟨EH, envM, tblM, H, rfl, hpE, hpH, hokN, hgt, hfl, hlp⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu Ind.kiParams _ rfl hlk)
        (Ind.ki_spec mode pins ra C hok hs hpl hic.kc hie.fr hg hF hL heqA hLE hie.an hA hie.bi block nP o ob hq1 hq2
          hblk hlen hnP hlp hie.run s hmode env hseq bP hbP pinsP hpins wS hS))
      (fun a w s5 C5 ⟨EH, envM, tblM, H, eC, hpE, hpH, hokN, hgt, hfl, hlp⟩ => ?_)
    · exact ⟨by simp +decide [sev, Env.get, ctxEnv], by simp +decide [sev, Env.get, ctxEnv], trivial⟩
    subst eC
    exact specR_returnI _ w (by simp +decide [Env.get])
      (fun t ht => ⟨EH, envM, tblM, H, hpE, hpH, hokN, sr_of_eq ht.sr rfl rfl rfl rfl, hgt, hfl, hlp⟩)
  case quotDecl k cv =>
    obtain ⟨h1, ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩, hv⟩ := hrec
    refine UD.specR_heapLoadI' (C := C) stT _ o _ h1 (by decide) (by simp +decide [Env.get, ctxEnv]) ?_
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
      (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact stepKind_spec mode pins C hok hpl o wS 6 _ cv.name (BitVec.ofNat 64 (Quot.qkN k)) 0 Quot.fKq false [] []
      kdParams (Quot.kqBody C) hn hv rfl (.inl ⟨rfl, rfl⟩) (by decide) rfl hkq s (fun _ s' =>
        Quot.kq_spec ra mode pins C hok hqc hs hpl hg hF hL hfr hA k cv (o + 1)
          ⟨ol, ks, hn, hl, ht, hb, hlen, hkl, hks, htyD⟩ s')

end

end ConPanqueque.T.Decl
