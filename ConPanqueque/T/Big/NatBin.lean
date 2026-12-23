import ConPanqueque.T.Big.NatBinBase
import ConPanqueque.T.Big.Bit
import ConPanqueque.T.Big.CmpH
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `natBinOpResult`, one Pancake function per operation

Each takes the two operands as heap blocks (`nbx`, `nby`; `reduceNat` copies the literals, or builds `0` for
`Nat.zero`), runs the verified block operation, and finishes with `nbTail` (the `maxNatSize` test and the intern).
-/

namespace ConPanqueque.T.Big

open ConPanqueque.T ConPanqueque.T.Ex
open ConPanqueque.V.Enc

def fLitH := ofString "bigLit"
def fAdd := ofString "bigAdd"
def fSub := ofString "bigSub"
def fCmp := ofString "bigCmp"
def fShr := ofString "bigShr"
def fShl := ofString "bigShl"
def fBit : BitOp → MlS
  | .and => ofString "bigAnd" | .or => ofString "bigOr" | .xor => ofString "bigXor"

/-- The code the literal operations call. -/
structure BigCodes (C : Ctx) : Prop where
  lit : C.code.lookup fLitH = some ([cH].map (fun p => (p, ShapeHOL.one)), litBody C, .one)
  add : C.code.lookup fAdd = some (addParams.map (fun p => (p, ShapeHOL.one)), addBody C, .one)
  sub : C.code.lookup fSub = some (subParams.map (fun p => (p, ShapeHOL.one)), subBody C, .one)
  mul : C.code.lookup fMul = some (mulParams.map (fun p => (p, ShapeHOL.one)), mulBody C, .one)
  cmp : C.code.lookup fCmp = some (bhParams.map (fun p => (p, ShapeHOL.one)), bhBody, .one)
  litb : LitHash.LitBCode C
  bit : ∀ o, C.code.lookup (fBit o) = some (bitParams.map (fun p => (p, ShapeHOL.one)), bitBody o C, .one)
  shr : C.code.lookup fShr = some (shrParams.map (fun p => (p, ShapeHOL.one)), shrBody C, .one)
  dm : ∀ isMod, C.code.lookup (fDm isMod) = some (dmParams.map (fun p => (p, ShapeHOL.one)), dmBody C isMod, .one)
  iconst : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one)
  shl : C.code.lookup fShl = some (shlParams.map (fun p => (p, ShapeHOL.one)), shlBody C, .one)
  pow : C.code.lookup fPow = some (powParams.map (fun p => (p, ShapeHOL.one)), powBody C, .one)
  gcd : C.code.lookup fGcd = some (dmParams.map (fun p => (p, ShapeHOL.one)), gcdBody C, .one)

def nbLocals : List MlS := [nR, nL, nM, nH, nC, nE, nS, nT]
def nbParams : List MlS := [nX, nY]

def nbLits (mid : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, nX), none)) fLitH [vv nA])
  (.seq (.call (some (some (.local, nY), none)) fLitH [vv nB]) mid)

section
variable {σ : Type}

theorem nb_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ nbLocals → (ctxEnv C ++ nbParams.zip vals).get x = none :=
  Knot.params_none C nbLocals nbParams vals (by decide) (by decide)

/-- The two operand blocks, at the caller's heap (`hk` at any extension, as the helpers grow it). -/
theorem nb_blocks {α : Type} {C : Ctx} {s : AState} {Γ : Env} {D : List MlS}
    {mid : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (ox oy a b : Nat)
    (hbx : BlkAt C.H ox (limbs a)) (hby : BlkAt C.H oy (limbs b))
    (hX : Γ.get nX = some (cellA C ox)) (hY : Γ.get nY = some (cellA C oy))
    (hk : ∀ H ox oy, C.H <+: H → BlkAt H ox (limbs a) → BlkAt H oy (limbs b) →
      SpecR (Inv (ctxH C H) s ((nY, cellA C oy) :: (nX, cellA C ox) :: Γ) [] D) mid s m R) :
    SpecR (Inv C s Γ [] D) mid s m R := by
  refine specR_envWeak (Γb := (nY, cellA C oy) :: (nX, cellA C ox) :: Γ) (fun z v hz => ?_)
    (hk C.H ox oy (List.prefix_refl _) hbx hby)
  simp only [Env.get_cons] at hz
  by_cases e1 : z = nY
  · subst e1; simp at hz; rw [← hz]; exact hY
  by_cases e2 : z = nX
  · subst e2; simp at hz; rw [← hz]; exact hX
  simpa [e1, e2] using hz

/-! ## `add` -/

def nbAddMid (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nS (.load .one (vv nX)))
  (.seq (.assign .local nT (.load .one (vv nY)))
  (.ite (.cmp .lower (vv nS) (vv nT))
    (.seq (.call (some (some (.local, nR), none)) fAdd [vv nY, vv nX]) (nbTail C))
    (.seq (.call (some (some (.local, nR), none)) fAdd [vv nX, vv nY]) (nbTail C))))

def nbAddBody (C : Ctx) : ProgHOL 64 := prologue nbLocals (nbAddMid C)

theorem nbAdd_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BigCodes C)
    (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbAddBody C) s (natBinOpResult .add a b)
      (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (nb_none C _) ?_
  refine nb_blocks px py a b hbx0 hby0 (by simp +decide [Env.get, nbParams, ctxEnv])
    (by simp +decide [Env.get, nbParams, ctxEnv]) (fun H ox oy hp hbx hby => ?_)
  unfold nbAddMid
  have hl0 : (ctxH C H).H[ox]? = some (BitVec.ofNat 64 (limbs a).length) := hbx.1
  have hl1 : (ctxH C H).H[oy]? = some (BitVec.ofNat 64 (limbs b).length) := hby.1
  refine UD.specR_heapLoadI' (C := ctxH C H) nS (vv nX) ox _ hl0 (by decide) (by simp; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) nT (vv nY) oy _ hl1 (by decide) (by simp; rfl) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hsa := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hbx
  have hsb := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hby
  have hlt := word_lt_iff (limbs a).length (limbs b).length (by unfold B; omega) (by unfold B; omega)
  show SpecR _ _ s (litNatSized (a + b)) _
  by_cases hab : (limbs a).length < (limbs b).length
  · refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlt.mpr hab])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [Nat.add_comm]
    refine specR_callPH (C := ctxH C H) (k := fun r => litNatSized r) nR fAdd addParams _ (addBody C)
      [cellA C oy, cellA C ox] (b + a) (by decide) rfl (by decide) hc.add ⟨by simp, by simp, trivial⟩
      (add_spec (ctxH C H) (ctxOK_H hok _) s b a oy ox hby hbx (by omega) (by omega)) (fun H' o hp' hbr => ?_)
    exact tail_sized ra hok (b + a) o (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)
  · refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, (not_congr hlt).mpr hab])
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_callPH (C := ctxH C H) (k := fun r => litNatSized r) nR fAdd addParams _ (addBody C)
      [cellA C ox, cellA C oy] (a + b) (by decide) rfl (by decide) hc.add ⟨by simp, by simp, trivial⟩
      (add_spec (ctxH C H) (ctxOK_H hok _) s a b ox oy hbx hby (by omega) (by omega)) (fun H' o hp' hbr => ?_)
    exact tail_sized ra hok (a + b) o (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)

/-! ## `mul` -/

def nbMulBody (C : Ctx) : ProgHOL 64 :=
  prologue nbLocals (.seq (.call (some (some (.local, nR), none)) fMul [vv nX, vv nY]) (nbTail C))

theorem nbMul_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BigCodes C)
    (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbMulBody C) s (natBinOpResult .mul a b)
      (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (nb_none C _) ?_
  refine nb_blocks px py a b hbx0 hby0 (by simp +decide [Env.get, nbParams, ctxEnv])
    (by simp +decide [Env.get, nbParams, ctxEnv]) (fun H ox oy hp hbx hby => ?_)
  refine specR_atEntry fun t0 ht0 => ?_
  have hsa := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hbx
  have hsb := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hby
  show SpecR _ _ s (litNatSized (a * b)) _
  refine specR_callPH (C := ctxH C H) (k := fun r => litNatSized r) nR fMul mulParams _ (mulBody C)
    [cellA C ox, cellA C oy] (a * b) (by decide) rfl (by decide) hc.mul ⟨by simp, by simp, trivial⟩
    (mul_spec (ctxH C H) (ctxOK_H hok _) s a b ox oy hbx hby (by omega)) (fun H' o hp' hbr => ?_)
  exact tail_sized ra hok (a * b) o (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)

/-! ## `land`, `lor`, `xor` -/

def BitOp.nb : BitOp → NatBinOp
  | .and => .land | .or => .lor | .xor => .xor

theorem BitOp.f_comm (o : BitOp) (a b : Nat) : o.f a b = o.f b a := by
  cases o
  · exact Nat.and_comm a b
  · exact Nat.or_comm a b
  · exact Nat.xor_comm a b

theorem natBinOpResult_bit (o : BitOp) (a b : Nat) :
    natBinOpResult o.nb a b = (internE (.lit (.natVal (o.f a b))) >>= fun x => pure (some x)) := by
  cases o <;> rfl

def nbBitMid (o : BitOp) (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nS (.load .one (vv nX)))
  (.seq (.assign .local nT (.load .one (vv nY)))
  (.ite (.cmp .lower (vv nS) (vv nT))
    (.seq (.call (some (some (.local, nR), none)) (fBit o) [vv nY, vv nX]) (nbTail C))
    (.seq (.call (some (some (.local, nR), none)) (fBit o) [vv nX, vv nY]) (nbTail C))))

def nbBitBody (o : BitOp) (C : Ctx) : ProgHOL 64 := prologue nbLocals (nbBitMid o C)

theorem nbBit_spec (o : BitOp) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hc : BigCodes C) (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbBitBody o C) s (natBinOpResult o.nb a b)
      (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (nb_none C _) ?_
  rw [natBinOpResult_bit]
  refine nb_blocks px py a b hbx0 hby0 (by simp +decide [Env.get, nbParams, ctxEnv])
    (by simp +decide [Env.get, nbParams, ctxEnv]) (fun H ox oy hp hbx hby => ?_)
  unfold nbBitMid
  have hl0 : (ctxH C H).H[ox]? = some (BitVec.ofNat 64 (limbs a).length) := hbx.1
  have hl1 : (ctxH C H).H[oy]? = some (BitVec.ofNat 64 (limbs b).length) := hby.1
  refine UD.specR_heapLoadI' (C := ctxH C H) nS (vv nX) ox _ hl0 (by decide) (by simp; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) nT (vv nY) oy _ hl1 (by decide) (by simp; rfl) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hsa := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hbx
  have hsb := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hby
  have hlt := word_lt_iff (limbs a).length (limbs b).length (by unfold B; omega) (by unfold B; omega)
  by_cases hab : (limbs a).length < (limbs b).length
  · refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlt.mpr hab])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [BitOp.f_comm]
    refine specR_callPH (C := ctxH C H) (k := fun r => internE (.lit (.natVal r)) >>= fun x => pure (some x))
      nR (fBit o) bitParams _ (bitBody o C) [cellA C oy, cellA C ox] (o.f b a) (by decide) rfl (by decide) (hc.bit o)
      ⟨by simp, by simp, trivial⟩
      (bit_spec o (ctxH C H) (ctxOK_H hok _) s b a oy ox hby hbx (by omega) (by omega)) (fun H' r hp' hbr => ?_)
    exact tail_plain ra hok (o.f b a) r (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)
  · refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, (not_congr hlt).mpr hab])
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_callPH (C := ctxH C H) (k := fun r => internE (.lit (.natVal r)) >>= fun x => pure (some x))
      nR (fBit o) bitParams _ (bitBody o C) [cellA C ox, cellA C oy] (o.f a b) (by decide) rfl (by decide) (hc.bit o)
      ⟨by simp, by simp, trivial⟩
      (bit_spec o (ctxH C H) (ctxOK_H hok _) s a b ox oy hbx hby (by omega) (by omega)) (fun H' r hp' hbr => ?_)
    exact tail_plain ra hok (o.f a b) r (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)

/-! ## `shiftRight`, `div`, `mod`, `gcd`: one call, any operands -/

/-- A literal operation that is one call of a block function answering `f a b`, then the plain tail. -/
theorem nb_one (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : BigCodes C)
    {s : AState} (fn : MlS) (ps : List MlS) (Bd : ProgHOL 64) (f : Nat → Nat → Nat) (a b px py : Nat)
    (hnd : ps.Nodup) (hl2 : ps.length = 2)
    (hcode : ∀ H : List (BitVec 64), (ctxH C H).code.lookup fn = some (ps.map (fun p => (p, ShapeHOL.one)), Bd, .one))
    (hspec : ∀ H ox oy, C.H <+: H → BlkAt H ox (limbs a) → BlkAt H oy (limbs b) →
      SpecR (σ := σ) (Pre (ctxH C H) s (ps.zip [cellA C ox, cellA C oy])) Bd s (pure (f a b) : AM Nat)
        (PostH (ctxH C H) s))
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py]))
      (prologue nbLocals (.seq (.call (some (some (.local, nR), none)) fn [vv nX, vv nY]) (nbTail C))) s
      (internE (.lit (.natVal (f a b))) >>= fun x => pure (some x)) (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (nb_none C _) ?_
  refine nb_blocks px py a b hbx0 hby0 (by simp +decide [Env.get, nbParams, ctxEnv])
    (by simp +decide [Env.get, nbParams, ctxEnv]) (fun H ox oy hp hbx hby => ?_)
  refine specR_callPH (C := ctxH C H) (k := fun r => internE (.lit (.natVal r)) >>= fun x => pure (some x))
    nR fn ps _ Bd [cellA C ox, cellA C oy] (f a b) hnd (by simp [hl2]) (by decide) (hcode H)
    ⟨by simp, by simp, trivial⟩ (hspec H ox oy hp hbx hby) (fun H' r hp' hbr => ?_)
  exact tail_plain ra hok (f a b) r (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)

def nbShrBody (C : Ctx) : ProgHOL 64 :=
  prologue nbLocals (.seq (.call (some (some (.local, nR), none)) fShr [vv nX, vv nY]) (nbTail C))

theorem nbShr_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BigCodes C)
    (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbShrBody C) s
      (natBinOpResult .shiftRight a b) (UD.PostO C) :=
  nb_one ra hok hc fShr shrParams (shrBody C) (fun a b => a >>> b) a b px py (by decide) rfl (fun _ => hc.shr)
    (fun H ox oy _ hbx hby => shr_spec (ctxH C H) (ctxOK_H hok _) s a b ox oy hbx hby) hbx0 hby0

def nbDmBody (C : Ctx) (isMod : Bool) : ProgHOL 64 :=
  prologue nbLocals (.seq (.call (some (some (.local, nR), none)) (fDm isMod) [vv nX, vv nY]) (nbTail C))

theorem nbDm_spec (isMod : Bool) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hc : BigCodes C) (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbDmBody C isMod) s
      (natBinOpResult (if isMod then .mod else .div) a b) (UD.PostO C) := by
  have e : natBinOpResult (if isMod then .mod else .div) a b =
      (internE (.lit (.natVal (dmRes isMod a b))) >>= fun x => pure (some x)) := by
    cases isMod <;> rfl
  rw [e]
  exact nb_one ra hok hc (fDm isMod) dmParams (dmBody C isMod) (dmRes isMod) a b px py (by decide) rfl
    (fun _ => hc.dm isMod) (fun H ox oy _ hbx hby => dm_spec (ctxH C H) (ctxOK_H hok _) s isMod a b ox oy hbx hby)
    hbx0 hby0

def nbGcdBody (C : Ctx) : ProgHOL 64 :=
  prologue nbLocals (.seq (.call (some (some (.local, nR), none)) fGcd [vv nX, vv nY]) (nbTail C))

theorem nbGcd_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BigCodes C)
    (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbGcdBody C) s
      (natBinOpResult .gcd a b) (UD.PostO C) :=
  nb_one ra hok hc fGcd dmParams (gcdBody C) Nat.gcd a b px py (by decide) rfl (fun _ => hc.gcd)
    (fun H ox oy _ hbx hby => gcd_spec (ctxH C H) (ctxOK_H hok _) (by rw [dmBody_H]; exact hc.dm true) hc.gcd s a b
      ox oy hbx hby) hbx0 hby0

/-! ## `sub` -/

/-- Calling a function whose spec is `PostW` (a word, nothing else changed). -/
theorem specR_callWH {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Nat → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (Bd : ProgHOL 64) (vs : List (BitVec 64)) (r : Nat)
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), Bd, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hspec : SpecR (Pre (σ := σ) C s (ps.zip vs)) Bd s (pure r : AM Nat) (PostW C s))
    (hk : SpecR (Inv C s ((x, BitVec.ofNat 64 r) :: Γ) [] D) rest s (k r) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s (k r) R := by
  refine specR_congr (m' := (pure r : AM Nat) >>= k) rfl ?_
  refine specR_callNIH x f ps es Bd vs hnd hl hx hC hes
    (fun tt w s' st => (pure r : AM Nat) s = .ok (tt, s') ∧ PostW C s tt w s' st)
    (fun tt w s' H2 => tt = r ∧ s' = s ∧ w = BitVec.ofNat 64 r ∧ H2 = C.H)
    (fun tt w s' st ⟨hrun, hw, hs, hsr⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨C.H, List.prefix_refl _, ⟨rfl, hs, hw, rfl⟩, hs ▸ hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ps vs hl hlk) hspec))
    (fun tt w s' H2 _ ⟨htt, hs, hw, hH⟩ => ?_)
  subst htt hs hw hH
  exact hk

def nbSubMid (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .equal (vv nC) (.const 0))
    (.seq (.call (some (some (.local, nR), none)) fSub [vv nX, vv nX]) (nbTail C))
    (.seq (.call (some (some (.local, nR), none)) fSub [vv nX, vv nY]) (nbTail C))

def nbSubBody (C : Ctx) : ProgHOL 64 :=
  prologue nbLocals (.seq (.call (some (some (.local, nC), none)) fCmp [vv nX, vv nY]) (nbSubMid C))

theorem limbs_len_mono {a b : Nat} (h : b ≤ a) : (limbs b).length ≤ (limbs a).length := by
  by_contra hc
  have := lt_of_length_lt (Nat.lt_of_not_le hc)
  omega

theorem nbSub_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BigCodes C)
    (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbSubBody C) s (natBinOpResult .sub a b)
      (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (nb_none C _) ?_
  show SpecR _ _ s (litNatSized (a - b)) _
  refine specR_callWH (k := fun _ => litNatSized (a - b)) nC fCmp bhParams _ bhBody
    [cellA C px, cellA C py] (cmpN a b) (by decide) rfl (by decide) hc.cmp
    ⟨by simp +decide [sev, vv, Env.get, nbParams, ctxEnv], by simp +decide [sev, vv, Env.get, nbParams, ctxEnv], trivial⟩ (bh_spec C hok s a b px py hbx0 hby0) ?_
  refine nb_blocks px py a b hbx0 hby0 (by simp +decide [Env.get, nbParams, ctxEnv])
    (by simp +decide [Env.get, nbParams, ctxEnv]) (fun H ox oy hp hbx hby => ?_)
  unfold nbSubMid
  refine specR_atEntry fun t0 ht0 => ?_
  have hsa := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hbx
  by_cases hab : a < b
  · have hc0 : cmpN a b = 0 := by simp [cmpN, hab]
    refine specR_ifI _ 1 (by simp [sev, hc0, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    rw [show a - b = a - a by omega]
    refine specR_callPH (C := ctxH C H) (k := fun r => litNatSized r) nR fSub subParams _ (subBody C)
      [cellA C ox, cellA C ox] (a - a) (by decide) rfl (by decide) hc.sub ⟨by simp, by simp, trivial⟩
      (sub_spec (ctxH C H) (ctxOK_H hok _) s a a ox ox hbx hbx (Nat.le_refl _) (Nat.le_refl _) (by omega))
      (fun H' o hp' hbr => ?_)
    exact tail_sized ra hok (a - a) o (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)
  · have hc0 : cmpN a b ≠ 0 := by unfold cmpN; split <;> [omega; (split <;> omega)]
    have hw : BitVec.ofNat 64 (cmpN a b) ≠ 0#64 := by
      have : cmpN a b < 3 := by unfold cmpN; split <;> [omega; (split <;> omega)]
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hw])
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_callPH (C := ctxH C H) (k := fun r => litNatSized r) nR fSub subParams _ (subBody C)
      [cellA C ox, cellA C oy] (a - b) (by decide) rfl (by decide) hc.sub ⟨by simp, by simp, trivial⟩
      (sub_spec (ctxH C H) (ctxOK_H hok _) s a b ox oy hbx hby (by omega) (limbs_len_mono (by omega)) (by omega))
      (fun H' o hp' hbr => ?_)
    exact tail_sized ra hok (a - b) o (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)

/-! ## `beq`, `ble`: a comparison, then the constant `Bool.true` or `Bool.false` -/

def nbConstTail (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nT (.load .one (.const (ecell C (C.PO + pinCount + 0)))))
  (.seq (.call (some (some (.local, nH), none)) fInternConst [vv nS, vv nT]) (.return (.op .add [vv nH, .const 1])))

theorem nb_constTail (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : BigCodes C)
    {s : AState} {Γ : Env} {D : List MlS} (n : NIdx) (hS : Γ.get nS = some (Enc.idxW n)) (hD : nT ∈ D ∧ nH ∈ D) :
    SpecR (σ := σ) (Inv C s Γ [] D) (nbConstTail C) s (constE n >>= fun x => pure (some x)) (UD.PostO C) := by
  refine specR_congr (m' := emptyLevels >>= fun us => internConstE n us >>= fun x => pure (some x))
    (by simp only [constE, bind_assoc]; rfl) ?_
  refine specR_pinXI hok pinEmptyLevels 0 C.pins.emptyLevels _ (fun s hp => pinEmptyLevels_run hok hp)
    (pin_emptyLevels_cell hok) nT hD.1 ?_
  refine ILP.callE_spec nH fInternConst [lEn, lEus] [vv nS, vv nT] constBody
    [Enc.idxW n, Enc.idxW C.pins.emptyLevels] (by decide) rfl hD.2 hc.iconst
    ⟨by simp [hS], by simp, trivial⟩ (const_body_spec ra C hok s n C.pins.emptyLevels) (fun h s' => ?_)
  refine specR_returnI _ (Enc.idxW h + 1) (by simp [sev]) (fun t ht => ?_)
  exact ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩

def nbCmpE (isLe : Bool) : ExpHOL 64 :=
  if isLe then .cmp .lower (vv nC) (.const 2) else .cmp .equal (vv nC) (.const 1)

def nbCmpBody (C : Ctx) (isLe : Bool) : ProgHOL 64 :=
  prologue nbLocals (.seq (.call (some (some (.local, nC), none)) fCmp [vv nX, vv nY])
    (.ite (nbCmpE isLe)
      (.seq (.assign .local nS (.load .one (.const (ecell C (C.PO + PIN_BOOL_TRUE))))) (nbConstTail C))
      (.seq (.assign .local nS (.load .one (.const (ecell C (C.PO + PIN_BOOL_FALSE))))) (nbConstTail C))))

theorem cmpN_eq1 (a b : Nat) : BitVec.ofNat 64 (cmpN a b) = 1#64 ↔ a = b := by
  have hc3 : cmpN a b < 3 := by unfold cmpN; split <;> [omega; (split <;> omega)]
  constructor
  · intro e; have := congrArg BitVec.toNat e
    simp [Nat.mod_eq_of_lt (show cmpN a b < 2 ^ 64 by omega)] at this
    unfold cmpN at this; split at this <;> [omega; (split at this <;> omega)]
  · intro e; subst e; simp [cmpN]

theorem cmpN_lt2 (a b : Nat) : BitVec.ofNat 64 (cmpN a b) < 2#64 ↔ a ≤ b := by
  have hc3 : cmpN a b < 3 := by unfold cmpN; split <;> [omega; (split <;> omega)]
  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, word_lt_iff _ _ (by unfold B; omega) (by decide)]
  unfold cmpN; split <;> [omega; (split <;> omega)]

theorem nb_cmpGen (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : BigCodes C)
    {s : AState} {Γ : Env} {D : List MlS} (P : Prop) [Decidable P] (E : ExpHOL 64)
    (hE : sev Γ E = some (if P then 1 else 0)) (hD : nS ∈ D ∧ nT ∈ D ∧ nH ∈ D) :
    SpecR (σ := σ) (Inv C s Γ [] D)
      (.ite E (.seq (.assign .local nS (.load .one (.const (ecell C (C.PO + PIN_BOOL_TRUE))))) (nbConstTail C))
        (.seq (.assign .local nS (.load .one (.const (ecell C (C.PO + PIN_BOOL_FALSE))))) (nbConstTail C))) s
      (if P then (boolTrueName >>= fun n => constE n >>= fun x => pure (some x))
        else (boolFalseName >>= fun n => constE n >>= fun x => pure (some x))) (UD.PostO C) := by
  by_cases hP : P
  · refine specR_ifI _ 1 (by rw [hE, ite_eq_left hP]) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [ite_eq_left hP]
    exact specR_pinAtI hok PIN_BOOL_TRUE (by decide) nS hD.1
      (nb_constTail ra hok hc _ (by simp) hD.2)
  · refine specR_ifI _ 0 (by rw [hE, ite_eq_right hP]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [ite_eq_right hP]
    exact specR_pinAtI hok PIN_BOOL_FALSE (by decide) nS hD.1
      (nb_constTail ra hok hc _ (by simp) hD.2)

theorem nbCmp_spec (isLe : Bool) (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hc : BigCodes C) (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbCmpBody C isLe) s
      (natBinOpResult (if isLe then .ble else .beq) a b) (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (nb_none C _) ?_
  cases isLe
  · simp only [Bool.false_eq_true, ite_false]
    show SpecR _ _ s (if a = b then (boolTrueName >>= fun n => constE n >>= fun x => pure (some x))
      else (boolFalseName >>= fun n => constE n >>= fun x => pure (some x))) _
    refine specR_callWH (k := fun _ => if a = b then (boolTrueName >>= fun n => constE n >>= fun x => pure (some x))
        else (boolFalseName >>= fun n => constE n >>= fun x => pure (some x))) nC fCmp bhParams _ bhBody
      [cellA C px, cellA C py] (cmpN a b) (by decide) rfl (by decide) hc.cmp
      ⟨by simp +decide [sev, vv, Env.get, nbParams, ctxEnv], by simp +decide [sev, vv, Env.get, nbParams, ctxEnv],
        trivial⟩ (bh_spec C hok s a b px py hbx0 hby0) ?_
    refine nb_cmpGen ra hok hc (a = b) _ ?_ (by decide)
    simp only [nbCmpE, sev, vv, Env.get_cons, ite_true, Bool.false_eq_true, ite_false]
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, cmpN_eq1]
  · simp only [ite_true]
    show SpecR _ _ s (if a ≤ b then (boolTrueName >>= fun n => constE n >>= fun x => pure (some x))
      else (boolFalseName >>= fun n => constE n >>= fun x => pure (some x))) _
    refine specR_callWH (k := fun _ => if a ≤ b then (boolTrueName >>= fun n => constE n >>= fun x => pure (some x))
        else (boolFalseName >>= fun n => constE n >>= fun x => pure (some x))) nC fCmp bhParams _ bhBody
      [cellA C px, cellA C py] (cmpN a b) (by decide) rfl (by decide) hc.cmp
      ⟨by simp +decide [sev, vv, Env.get, nbParams, ctxEnv], by simp +decide [sev, vv, Env.get, nbParams, ctxEnv],
        trivial⟩ (bh_spec C hok s a b px py hbx0 hby0) ?_
    refine nb_cmpGen ra hok hc (a ≤ b) _ ?_ (by decide)
    simp only [nbCmpE, sev, vv, Env.get_cons, ite_true]
    have hc3 : cmpN a b < 3 := by unfold cmpN; split <;> [omega; (split <;> omega)]
    have e : cmpN a b % 18446744073709551616 < 2 ↔ a ≤ b := by
      rw [Nat.mod_eq_of_lt (by omega)]; unfold cmpN; split <;> [omega; (split <;> omega)]
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e]

/-! ## `shiftLeft` and `pow`: the twin's refusals become halts -/

theorem shiftLeftGuard_run' (a b : Nat) (s : AState)
    (h : a = 0 ∨ (b ≤ 4294967295 ∧ natSizeBytes a + Nat.shiftRight b 3 + 1 ≤ s.pins.maxNatSize)) :
    shiftLeftGuard a b s = .ok ((), s) := by
  unfold shiftLeftGuard
  by_cases ha : a = 0
  · simp [ha]; rfl
  · have hb : ¬ b > 4294967295 := by omega
    rw [ite_eq_right ha, ite_eq_right hb]
    have hn : ¬ s.pins.maxNatSize < natSizeBytes a + b >>> 3 + 1 := by
      rw [show b >>> 3 = Nat.shiftRight b 3 from rfl]; omega
    simp [shiftLeftRefused, maxNatSizeM, hn, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
      StateT.pure, Except.bind, Except.pure]

theorem powGuard_run' (a b : Nat) (s : AState) (hb : b ≤ 4294967295)
    (hm : natSizeBytes a * b ≤ s.pins.maxNatSize) : powGuard a b s = .ok ((), s) := by
  unfold powGuard
  rw [ite_eq_right (by omega)]
  have hr : powRefused a b s = .ok (false, s) := by
    unfold powRefused
    by_cases h1 : a ≤ 1
    · simp [h1]; rfl
    by_cases h0 : b = 0
    · simp [h1, h0]; rfl
    have hle : natSizeBytes a ≤ s.pins.maxNatSize / b := (Nat.le_div_iff_mul_le (by omega)).mpr hm
    have : ¬ natSizeBytes a > s.pins.maxNatSize / b := by omega
    simp [h1, h0, maxNatSizeM, this, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
      StateT.pure, Except.bind, Except.pure]
  simp only [bind, StateT.bind, hr]
  rfl


def nbShlMid (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nS (.load .one (vv nX)))
  (.seq (.assign .local nT (.load .one (vv nY)))
  (.ite (.cmp .equal (vv nS) (.const 0))
    (.seq (.assign .local nR (vv nX)) (nbTail C))
  (.ite (.cmp .lower (.const 1) (vv nT)) hang
  (.seq (.assign .local nE (.load .one (.op .add [vv nY, .panop .mul [vv nT, .const 8]])))
  (.ite (.cmp .lower (.const 4294967295) (vv nE)) hang
  (.seq (.assign .local nM (.load .one (.const (ecell C (C.PO + pinCount + 3)))))
  (.ite (.cmp .lower (vv nM)
      (.op .add [.op .add [.panop .mul [vv nS, .const 8], .shift .lsr (vv nE) (.const 3)], .const 1])) hang
  (.seq (.call (some (some (.local, nR), none)) fShl [vv nX, vv nY]) (nbTail C)))))))))

def nbShlBody (C : Ctx) : ProgHOL 64 := prologue nbLocals (nbShlMid C)

theorem cellA_mul8 (C : Ctx) (o l : Nat) : cellA C o + BitVec.ofNat 64 l * 8#64 = cellA C (o + l) := by
  have m8 : BitVec.ofNat 64 l * 8#64 = BitVec.ofNat 64 (8 * l) := CV.mul8_eq _
  rw [m8]; unfold cellA; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

theorem nbShl_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BigCodes C)
    (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbShlBody C) s
      (natBinOpResult .shiftLeft a b) (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (nb_none C _) ?_
  show SpecR _ _ s (shiftLeftGuard a b >>= fun _ => internE (.lit (.natVal (Nat.shiftLeft a b))) >>= fun x =>
    pure (some x)) _
  refine nb_blocks px py a b hbx0 hby0 (by simp +decide [Env.get, nbParams, ctxEnv])
    (by simp +decide [Env.get, nbParams, ctxEnv]) (fun H ox oy hp hbx hby => ?_)
  unfold nbShlMid
  have hl0 : (ctxH C H).H[ox]? = some (BitVec.ofNat 64 (limbs a).length) := hbx.1
  have hl1 : (ctxH C H).H[oy]? = some (BitVec.ofNat 64 (limbs b).length) := hby.1
  refine UD.specR_heapLoadI' (C := ctxH C H) nS (vv nX) ox _ hl0 (by decide) (by simp; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) nT (vv nY) oy _ hl1 (by decide) (by simp; rfl) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hpins : s.pins = C.pins := ht0.sr.pins
  have hsa := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hbx
  have hsb := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hby
  by_cases ha0 : (limbs a).length = 0
  · have haz : a = 0 := by have := (limbs_length_lt_iff a 0).mp (by omega); simpa using this
    refine specR_ifI _ 1 (by simp [sev, ha0, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    refine specR_runBind (shiftLeftGuard_run' a b s (Or.inl haz)) ?_
    refine specR_assignI nR (vv nX) (cellA C ox) (by decide) (by simp) ?_
    have e0 : Nat.shiftLeft a b = a := by rw [haz]; exact Nat.zero_shiftLeft b
    rw [e0]
    exact tail_plain ra hok a ox hp hbx hc.litb (by simp) (by decide)
  have hw0 : BitVec.ofNat 64 (limbs a).length ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hw0])
    (fun h => absurd rfl h) (fun _ => ?_)
  have hwb := word_lt_iff 1 (limbs b).length (by decide) (by unfold B; omega)
  by_cases hb1 : 1 < (limbs b).length
  · exact specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hwb.mpr hb1])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, (not_congr hwb).mpr hb1])
    (fun h => absurd rfl h) (fun _ => ?_)
  obtain ⟨hbB, hbw⟩ := blk_word hby (by omega)
  refine UD.specR_heapLoadI' (C := ctxH C H) nE _ (oy + (limbs b).length) _ hbw (by decide)
    (by simp [sev]; exact cellA_mul8 C oy _) ?_
  have hw32 := word_lt_iff 4294967295 b (by decide) hbB
  by_cases hb32 : 4294967295 < b
  · exact specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw32.mpr hb32)
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by
      simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; have : b < 18446744073709551616 := hbB; omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  have hpm := hok.pinsRel.2.2.2.2.2.1
  refine specR_envLoadI (C := ctxH C H) nM _ (C.PO + pinCount + 3) _ (by decide) rfl hpm.1 ?_
  have hm63 := hpm.2
  have hXw : BitVec.ofNat 64 (limbs a).length * 8#64 + BitVec.ofNat 64 b >>> (3 : Nat) + 1#64 =
      BitVec.ofNat 64 (8 * (limbs a).length + b / 8 + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hbB]
    have h1 : (limbs a).length < 2 ^ 64 := by omega
    first | (rw [Nat.mod_eq_of_lt h1]; congr 1; omega) | (congr 1; omega)
  have hcmp := word_lt_iff C.pins.maxNatSize (8 * (limbs a).length + b / 8 + 1) (by unfold B; omega)
    (by unfold B; omega)
  by_cases hm : C.pins.maxNatSize < 8 * (limbs a).length + b / 8 + 1
  · exact specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [hXw]; exact hcmp.mpr hm)
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [hXw]; exact BitVec.not_lt.mp ((not_congr hcmp).mpr hm))
    (fun h => absurd rfl h) (fun _ => ?_)
  have hnsb : natSizeBytes a = 8 * (limbs a).length := by rw [natSizeBytes_limbs]; omega
  refine specR_runBind (shiftLeftGuard_run' a b s (Or.inr ⟨by omega, by
    have hsr : Nat.shiftRight b 3 = b / 8 := by have := Nat.shiftRight_eq_div_pow b 3; simpa using this
    rw [hpins, hnsb, hsr]; omega⟩)) ?_
  refine specR_callPH (C := ctxH C H) (k := fun r => internE (.lit (.natVal r)) >>= fun x => pure (some x))
    nR fShl shlParams _ (shlBody C) [cellA C ox, cellA C oy] (a <<< b) (by decide) rfl (by decide) hc.shl
    ⟨by simp, by simp, trivial⟩ (shl_spec (ctxH C H) (ctxOK_H hok _) s a b ox oy hc.mul hbx hby (by omega))
    (fun H' r hp' hbr => ?_)
  exact tail_plain ra hok (a <<< b) r (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)

theorem powGuard_run1 (a b : Nat) (s : AState) (hb : b ≤ 4294967295) (ha : a ≤ 1) :
    powGuard a b s = .ok ((), s) := by
  unfold powGuard
  rw [ite_eq_right (by omega)]
  have hr : powRefused a b s = .ok (false, s) := by
    unfold powRefused
    simp [ha]; rfl
  simp only [bind, StateT.bind, hr]
  rfl

def nbPowCall (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, nR), none)) fPow [vv nX, vv nE]) (nbTail C)

def nbPowChecked (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nM (.load .one (.const (ecell C (C.PO + pinCount + 3)))))
  (.ite (.cmp .lower (vv nM) (.panop .mul [nbSizeE, vv nE])) hang (nbPowCall C))

/-- The size estimate `8 * limbs * exponent` is skipped for the bases 0 and 1 (con-leche's `natOpRefusal`:
a base `≤ 1` gives 0 or 1): the base is 0 when it has no limb, and at most 1 when its one limb is. -/
def nbPowMid (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local nL (.load .one (vv nX)))
  (.seq (.assign .local nT (.load .one (vv nY)))
  (.ite (.cmp .lower (.const 1) (vv nT)) hang
  (.seq (.assign .local nE (.load .one (.op .add [vv nY, .panop .mul [vv nT, .const 8]])))
  (.ite (.cmp .lower (.const 4294967295) (vv nE)) hang
  (.ite (.cmp .lower (.const 268435455) (vv nL)) hang
  (.ite (.cmp .equal (vv nL) (.const 0)) (nbPowCall C)
  (.ite (.cmp .lower (.const 1) (vv nL)) (nbPowChecked C)
  (.seq (.assign .local nS (.load .one (.op .add [vv nX, .const 8])))
  (.ite (.cmp .lower (.const 1) (vv nS)) (nbPowChecked C) (nbPowCall C))))))))))

def nbPowBody (C : Ctx) : ProgHOL 64 := prologue nbLocals (nbPowMid C)

set_option hygiene false in
local macro "pow_call_small" : tactic => `(tactic| (
  unfold nbPowCall
  refine specR_runBind (powGuard_run1 a b s (by omega) (by omega)) ?_
  refine specR_callPH (C := ctxH C H) (k := fun r => internE (.lit (.natVal r)) >>= fun x => pure (some x))
    nR fPow powParams _ (powBody C) [cellA C ox, BitVec.ofNat 64 b] (a ^ b) (by decide) rfl (by decide) hc.pow
    ⟨by simp, by simp, trivial⟩ (pow_spec b (ctxH C H) (ctxOK_H hok _) s a ox hc.mul hc.pow hbx hbB)
    (fun H' r hp' hbr => ?_)
  exact tail_plain ra hok (a ^ b) r (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)))

set_option hygiene false in
local macro "pow_checked" : tactic => `(tactic| (
  have hsz := sev_size Γ5 (limbs a).length hsa (by simp [Γ5])
  have hmax : 8 * max (limbs a).length 1 ≤ 2 ^ 31 := by omega
  have hprod : 8 * max (limbs a).length 1 * b < 2 ^ 63 := by
    calc 8 * max (limbs a).length 1 * b ≤ 2 ^ 31 * b := Nat.mul_le_mul_right _ hmax
      _ < 2 ^ 63 := by omega
  have hmulw : BitVec.ofNat 64 (8 * max (limbs a).length 1) * BitVec.ofNat 64 b =
      BitVec.ofNat 64 (8 * max (limbs a).length 1 * b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * max (limbs a).length 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 64 from hbB)]
  have hP : sev Γ5 (.panop .mul [nbSizeE, vv nE]) = some (BitVec.ofNat 64 (8 * max (limbs a).length 1 * b)) := by
    have hE : sev Γ5 (vv nE) = some (BitVec.ofNat 64 b) := by simp [Γ5, vv, sev]
    simp only [sev]; rw [hsz, hE]; simp [hmulw]
  have hcmp := word_lt_iff C.pins.maxNatSize (8 * max (limbs a).length 1 * b) (by unfold B; omega)
    (by unfold B; omega)
  by_cases hm : C.pins.maxNatSize < 8 * max (limbs a).length 1 * b
  · exact specR_ifI _ 1 (by simp only [sev] at hP ⊢; simp [Γ5] at hP; simp [hP, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hcmp.mpr hm])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp only [sev] at hP ⊢; simp [Γ5] at hP; simp [hP, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  unfold nbPowCall
  refine specR_runBind (powGuard_run' a b s (by omega) (by rw [hpins, natSizeBytes_limbs]; omega)) ?_
  refine specR_callPH (C := ctxH C H) (k := fun r => internE (.lit (.natVal r)) >>= fun x => pure (some x))
    nR fPow powParams _ (powBody C) [cellA C ox, BitVec.ofNat 64 b] (a ^ b) (by decide) rfl (by decide) hc.pow
    ⟨by simp, by simp, trivial⟩ (pow_spec b (ctxH C H) (ctxOK_H hok _) s a ox hc.mul hc.pow hbx hbB)
    (fun H' r hp' hbr => ?_)
  exact tail_plain ra hok (a ^ b) r (hp.trans hp') hbr hc.litb (by simp; rfl) (by decide)))

theorem nbPow_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : BigCodes C)
    (s : AState) (a b px py : Nat)
    (hbx0 : BlkAt C.H px (limbs a)) (hby0 : BlkAt C.H py (limbs b)) :
    SpecR (σ := σ) (Pre C s (nbParams.zip [cellA C px, cellA C py])) (nbPowBody C) s
      (natBinOpResult .pow a b) (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (nb_none C _) ?_
  show SpecR _ _ s (powGuard a b >>= fun _ => internE (.lit (.natVal (a ^ b))) >>= fun x => pure (some x)) _
  refine nb_blocks px py a b hbx0 hby0 (by simp +decide [Env.get, nbParams, ctxEnv])
    (by simp +decide [Env.get, nbParams, ctxEnv]) (fun H ox oy hp hbx hby => ?_)
  unfold nbPowMid
  have hl0 : (ctxH C H).H[ox]? = some (BitVec.ofNat 64 (limbs a).length) := hbx.1
  have hl1 : (ctxH C H).H[oy]? = some (BitVec.ofNat 64 (limbs b).length) := hby.1
  refine UD.specR_heapLoadI' (C := ctxH C H) nL (vv nX) ox _ hl0 (by decide) (by simp; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) nT (vv nY) oy _ hl1 (by decide) (by simp; rfl) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  have hpins : s.pins = C.pins := ht0.sr.pins
  have hsa := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hbx
  have hsb := blk_small (C := ctxH C H) (ctxOK_H hok _) ht0.sr hby
  have hwb := word_lt_iff 1 (limbs b).length (by decide) (by unfold B; omega)
  by_cases hb1 : 1 < (limbs b).length
  · exact specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hwb.mpr hb1])
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, (not_congr hwb).mpr hb1])
    (fun h => absurd rfl h) (fun _ => ?_)
  obtain ⟨hbB, hbw⟩ := blk_word hby (by omega)
  refine UD.specR_heapLoadI' (C := ctxH C H) nE _ (oy + (limbs b).length) _ hbw (by decide)
    (by simp [sev]; exact cellA_mul8 C oy _) ?_
  have hw32 := word_lt_iff 4294967295 b (by decide) hbB
  by_cases hb32 : 4294967295 < b
  · exact specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw32.mpr hb32)
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by
      simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; have : b < 18446744073709551616 := hbB; omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  have hw28 := word_lt_iff 268435455 (limbs a).length (by decide) (by unfold B; omega)
  by_cases ha28 : 268435455 < (limbs a).length
  · exact specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw28.mpr ha28)
      (fun _ => specR_hangI) (fun h => absurd h (by decide))
  refine specR_ifI _ 0 (by
      simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; have : (limbs a).length < 18446744073709551616 := by omega
      omega)
    (fun h => absurd rfl h) (fun _ => ?_)
  have hpm := hok.pinsRel.2.2.2.2.2.1
  have hm63 := hpm.2
  -- base 0: no limb
  by_cases ha0 : (limbs a).length = 0
  · have haz : a = 0 := by have := (limbs_length_lt_iff a 0).mp (by omega); simpa using this
    refine specR_ifI _ 1 (by simp [sev, ha0, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    pow_call_small
  have hw0 : BitVec.ofNat 64 (limbs a).length ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hw0])
    (fun h => absurd rfl h) (fun _ => ?_)
  have hwa := word_lt_iff 1 (limbs a).length (by decide) (by unfold B; omega)
  by_cases ha1 : 1 < (limbs a).length
  · -- two limbs or more: the size estimate
    refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hwa.mpr ha1])
      (fun _ => ?_) (fun h => absurd h (by decide))
    unfold nbPowChecked
    refine specR_envLoadI (C := ctxH C H) nM _ (C.PO + pinCount + 3) _ (by decide) rfl hpm.1 ?_
    let Γ5 : Env := (nM, BitVec.ofNat 64 C.pins.maxNatSize) :: (nE, BitVec.ofNat 64 b) ::
        (nT, BitVec.ofNat 64 (limbs b).length) :: (nL, BitVec.ofNat 64 (limbs a).length) ::
        (nY, cellA C oy) :: (nX, cellA C ox) :: (ctxEnv C ++ nbParams.zip [cellA C px, cellA C py])
    pow_checked
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, (not_congr hwa).mpr ha1])
    (fun h => absurd rfl h) (fun _ => ?_)
  -- one limb: the base itself
  have hlen1 : (limbs a).length = 1 := by omega
  obtain ⟨haB, haw⟩ := blk_word hbx (by omega)
  rw [hlen1] at haw
  refine UD.specR_heapLoadI' (C := ctxH C H) nS _ (ox + 1) _ haw (by decide)
    (by simp [sev]; exact (by simpa using cellA_mul8 C ox 1 : cellA C ox + 8#64 = cellA C (ox + 1))) ?_
  have hwa1 := word_lt_iff 1 a (by decide) haB
  by_cases hagt : 1 < a
  · refine specR_ifI _ 1 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hwa1.mpr hagt])
      (fun _ => ?_) (fun h => absurd h (by decide))
    unfold nbPowChecked
    refine specR_envLoadI (C := ctxH C H) nM _ (C.PO + pinCount + 3) _ (by decide) rfl hpm.1 ?_
    let Γ5 : Env := (nM, BitVec.ofNat 64 C.pins.maxNatSize) :: (nS, BitVec.ofNat 64 a) ::
        (nE, BitVec.ofNat 64 b) ::
        (nT, BitVec.ofNat 64 (limbs b).length) :: (nL, BitVec.ofNat 64 (limbs a).length) ::
        (nY, cellA C oy) :: (nX, cellA C ox) :: (ctxEnv C ++ nbParams.zip [cellA C px, cellA C py])
    pow_checked
  refine specR_ifI _ 0 (by simp [sev, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, (not_congr hwa1).mpr hagt])
    (fun h => absurd rfl h) (fun _ => ?_)
  pow_call_small

end

end ConPanqueque.T.Big
