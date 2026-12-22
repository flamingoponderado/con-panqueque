import ConPanqueque.T.Comp.DefeqBodyC
import ConPanqueque.T.Comp.InferBodyIOC
import ConPanqueque.T.Str.LitProjAt
import ConPanqueque.T.Str.RawByte
import ConPanqueque.T.Str.ByteFound
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The knot, closed

The five concrete bodies, the code table they need (`AllCodes`), and the knot theorem applied: at every fuel up
to `2^62`, every entry point refines the twin's knot, given only the context's well-formedness and its code table.
-/

namespace ConPanqueque.T.Comp

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC

/-- The five bodies. -/
def kBodies : KBodies where
  wc := fun _ => wcbBody
  w := fun _ => WB.wbBody
  i := fun _ => ibBody
  d := bqBody
  io := fun _ => ibioBody
  inv_saved := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  inv_H := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The code table the bodies run on, besides the entries and bodies themselves. -/
structure AllCodes (mode : ConLeche.CheckMode) (C : Ctx) : Prop where
  wcE : C.code.lookup fWC = some (pmap wcParams, wcE, .one)
  wb : WbCodes C
  wc : WcAll mode C
  ib : IbAll C
  ibio : IbioAll C
  bq : BqAll mode C
  raw : Str.RawByteCodes C
  bs : C.code.lookup fBSz = some (bsParams.map (fun p => (p, ShapeHOL.one)), Str.bsBody, .one)
  bg : C.code.lookup fBGt = some (bgParams.map (fun p => (p, ShapeHOL.one)), Str.bgBody, .one)
  prc : Str.ProjCodes C
  ljc : C.code.lookup Str.fLitProj = some (Str.pjParams.map (fun p => (p, ShapeHOL.one)), Str.pjBody C, .one)
  lbf : C.code.lookup Str.fLitByte = some ([], Str.bfBody C, .one)
  lits : ∃ r : List NIdx, C.fe.base.lits = Str.bytePins.map (fun i => C.pins.names[i]!) ++ r

section
variable {σ : Type}

/-- The entries at fuel `n`, at every derived context, from the knot's entry specs. -/
theorem ents_of {mode : ConLeche.CheckMode} {n : Nat} {C : Ctx}
    (hent : EntrySpecs (σ := σ) mode (fun C _ => AllCodes mode C) kBodies n) (hok : CtxOK C)
    (hc : KCodes C kBodies) (hac : AllCodes mode C) : Ents (σ := σ) mode n C := by
  have hE : ∀ (H : List (BitVec 64)) (St : EStore) s, _ := fun H St s =>
    hent (ctxSt (ctxH C H) St) (ctxOK_St (ctxOK_H hok H) St) (by ctx_tr hc) s (by ctx_tr hac)
  exact ⟨fun H St s c d e hd => (hE H St s).1 c d e hd, fun H St s d e hd => (hE H St s).2.1 d e hd,
    fun H St s d e hd => (hE H St s).2.2.1 d e hd, fun H St s d a b hd => (hE H St s).2.2.2.1 d a b hd,
    fun H St s d a b hd => (hE H St s).2.2.2.2.1 d a b hd, fun H St s d e hd => (hE H St s).2.2.2.2.2 d e hd⟩

/-- `litByteFound` at the context. -/
theorem lb_at {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C) (hac : AllCodes mode C) :
    Str.LitByteAt σ C (Str.bfBody C) := by
  obtain ⟨r, hr⟩ := hac.lits
  exact Str.litByteAt_of C hok hac.lbf hac.prc.b.p.mg hac.prc.b.p.mp hr

theorem litPj_at (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {C : Ctx} (hok : CtxOK C)
    (hac : AllCodes mode C) : LitPjAt σ C :=
  Str.litPjAt ra C hok hac.prc (Str.bfBody C)
    (fun H => ⟨hac.lbf, fun H' _ s => by
      obtain ⟨r, hr⟩ := hac.lits
      exact Str.bf_spec (ctxH C H') (ctxOK_H hok H') hac.prc.b.p.mg hac.prc.b.p.mp hr s⟩) hac.ljc

theorem bytes_at (ra : ConPanqueque.Hash.RuntimeAssumptions) {mode : ConLeche.CheckMode} {n : Nat} {C : Ctx}
    (hok : CtxOK C) (hac : AllCodes mode C) (hE : Ents (σ := σ) mode n C) : BytesAt (σ := σ) mode n C := fun H =>
  ⟨_, _, Str.rdBytes_of ra mode n (ctxH C H) (ctxOK_H hok H) (by ctx_tr hac.raw) (Str.bfBody C)
    (lb_at (mode := mode) (ctxOK_H hok H) (by ctx_tr hac)) hac.bs hac.bg (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (fun H2 s2 _ _ d e hd => hE.w H2 C.St s2 d e hd)⟩

/-- **Every body refines its twin, from the entries one level down.** -/
theorem kbody (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) :
    ∀ n, n < 2 ^ 62 → EntrySpecs (σ := σ) mode (fun C _ => AllCodes mode C) kBodies n →
      BodySpecs (σ := σ) mode (fun C _ => AllCodes mode C) kBodies n := by
  intro n hn hent C hok hc s hac
  have hE := ents_of hent hok hc hac
  have hn64 : n < 2 ^ 64 := by omega
  have hLJ := litPj_at (σ := σ) ra hok hac
  have hB := bytes_at ra hok hac hE
  have hLB := lb_at (σ := σ) hok hac
  refine ⟨fun c d e hd => ?_, fun d e hd => ?_, fun d e hd => ?_, fun d a b hd => ?_, fun d e hd => ?_⟩
  · exact callee_of_pre rfl (wcb_body ra mode n hok hac.wc hn64 hE hLJ s c d hd e)
  · exact callee_of_pre rfl (wb_body ra mode n hok hac.wcE hac.wb (fun H s1 d' e' hd' => hE.wc H C.St s1 false d' e' hd')
      (fun H s1 d' e' hd' => hE.w H C.St s1 d' e' hd') hB s d hd e)
  · exact callee_of_pre rfl (ib_body ra mode n hok hac.ib hn64 hE _ hLB s d e (by omega))
  · exact callee_of_pre rfl (bq_body ra mode n hok hac.bq hE hB hLJ (wai_at ra mode n hok hac.wc hn64 hE) s d hd a b)
  · exact callee_of_pre rfl (ibio_body ra mode n hok hac.ibio hn64 hE _ hLB s d e (by omega))

/-- **The knot, closed.** -/
theorem knot_closed (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) :
    ∀ n, n ≤ 2 ^ 62 → EntrySpecs (σ := σ) mode (fun C _ => AllCodes mode C) kBodies n :=
  knot_all mode (fun C _ => AllCodes mode C) kBodies (fun C s _ hac => by ctx_tr hac)
    (fun C _ H hac => by ctx_tr hac) (kbody ra mode)

end

end ConPanqueque.T.Comp
