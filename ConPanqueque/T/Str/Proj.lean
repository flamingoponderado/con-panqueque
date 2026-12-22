import ConPanqueque.T.Str.Bytes
import ConPanqueque.T.Str.CopyF
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `litProj?`: the projection of a literal

`litProj(sn, i, c)`: `0` for `none`, else the handle plus one.  Field 0 of `String` at a string literal is the byte
array literal of its bytes (the copied block becomes the key, `internLitBytes`); field 0 of `ByteArray` at a byte
array literal is `byteLitData`.

The flag `strLit` is bit 1 of `gLit`.  The flag `byteLitStoredBy` is the parameterless function `litByteFound`,
taken here by its code and what it refines (`LitByteAt`); `T/Str/ByteFound.lean` has a body for it.
-/

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big

def fLitByte := ofString "litByteFound"

/-- `litByteFound()` answers `fe.byteLitStoredBy`. -/
def LitByteAt (σ : Type) (C : Ctx) (B : ProgHOL 64) : Prop :=
  C.code.lookup fLitByte = some ([], B, .one) ∧
  ∀ H : List (BitVec 64), C.H <+: H → ∀ s : AState,
    SpecR (σ := σ) (Pre (ctxH C H) s []) B s (pure C.fe.byteLitStoredBy) (PostB (ctxH C H))

theorem litByteAt_H {σ : Type} {C : Ctx} {B : ProgHOL 64} (h : LitByteAt σ C B) {H : List (BitVec 64)} (hp : C.H <+: H) :
    LitByteAt σ (ctxH C H) B := ⟨h.1, fun H' hp' s => h.2 H' (hp.trans hp') s⟩

def pjN := ofString "wpn"
def pjI := ofString "wpi"
def pjP := ofString "wpp"
def pjW := ofString "pjw"
def pjA := ofString "pja"
def pjG := ofString "pjg"
def pjB := ofString "pjb"
def pjR := ofString "pjr"
def fLitProj := ofString "litProj"
def pjParams : List MlS := [pjN, pjI, pjP]
def pjLocals : List MlS := vwLocals ++ [pjW, pjA, pjG, pjB, pjR]

/-- `sn == pjA && i == 0`. -/
def pjHere : ExpHOL 64 := .op .and [.cmp .equal (vv pjN) (vv pjA), .cmp .equal (vv pjI) (.const 0)]

def pjStr (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local pjA (.load .one (.const (ecell C (C.PO + PIN_STRING)))))
  (.seq (.assign .local pjG (.var .global gLit))
  (.ite (.op .and [pjHere, .cmp .equal (.op .and [vv pjG, .const 2]) (.const 2)])
    (.seq (.call (some (some (.local, pjG), none)) fStrTbl [])
    (.ite (vv pjG)
      (.seq (.call (some (some (.local, pjB), none)) fLitH [vv pjP])
      (.seq (.call (some (some (.local, pjR), none)) fLitBytes [vv pjB])
      (.return (.op .add [vv pjR, .const 1]))))
      (.return (.const 0))))
    (.return (.const 0))))

def pjByte (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local pjA (.load .one (.const (ecell C (C.PO + PIN_BYTE_ARRAY)))))
  (.ite pjHere
    (.seq (.call (some (some (.local, pjG), none)) fLitByte [])
    (.ite (vv pjG)
      (.seq (.call (some (some (.local, pjG), none)) fByteTbl [])
      (.ite (vv pjG)
        (.seq (.call (some (some (.local, pjR), none)) fByteData [vv pjP])
        (.return (.op .add [vv pjR, .const 1])))
        (.return (.const 0))))
      (.return (.const 0))))
    (.return (.const 0)))

/-- `litProj(sn, i, c)`. -/
def pjBody (C : Ctx) : ProgHOL 64 := prologue pjLocals
  (.ite (tagIsE pjP 8)
    (nodeP pjP
    (.seq (.assign .local pjW (.load .one (vv lRp)))
    (.ite (.cmp .equal (vv pjW) (.const 0)) (.return (.const 0))
    (.ite (.cmp .equal (vv pjW) (.const 1)) (pjStr C) (pjByte C)))))
    (.return (.const 0)))

/-- The code `litProj` calls (`litByteFound` apart). -/
structure ProjCodes (C : Ctx) : Prop where
  b : ByteCodes C
  ib : C.code.lookup fLitBytes = some ([(lbP, .one)], lbBody, .one)
  bd : C.code.lookup fByteData = some ([(bdH, .one)], bdBody C, .one)

theorem projCodes_H {C : Ctx} (hc : ProjCodes C) (H : List (BitVec 64)) : ProjCodes (ctxH C H) :=
  ⟨byteCodes_H hc.b H, hc.ib, hc.bd⟩

section
variable {σ : Type}

theorem postO_none {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} :
    SpecR (Inv (σ := σ) C s Γ M D) (.return (.const 0)) s (pure none) (UD.PostO C) :=
  specR_returnI _ 0 rfl (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem postO_some {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} (x : MlS) (h : EIdx)
    (hx : Γ.get x = some (Enc.idxW h)) :
    SpecR (Inv (σ := σ) C s Γ M D) (.return (.op .add [vv x, .const 1])) s (pure (some h)) (UD.PostO C) :=
  specR_returnI _ (optWG Enc.idxW (some h)) (by simp [sev, hx, optWG])
    (fun t ht => ⟨C.H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- A Boolean held in a variable. -/
theorem specR_boolI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (e : ExpHOL 64) (b : Bool) (he : sev Γ e = some (boolW b))
    (h1 : b = true → SpecR (Inv C s Γ M D) c1 s m R) (h2 : b = false → SpecR (Inv C s Γ M D) c2 s m R) :
    SpecR (Inv C s Γ M D) (.ite e c1 c2) s m R :=
  specR_ifI _ _ he (fun h => h1 (by cases b <;> simp_all [boolW])) (fun h => h2 (by cases b <;> simp_all [boolW]))

theorem litW_strLit (fe : IFEnv) : (litW fe &&& 2 = (2 : BitVec 64)) ↔ fe.strLit = true := by
  unfold litW boolW; cases fe.natLit <;> cases fe.strLit <;> decide

theorem pinAt_ro {i : Nat} {s s' : AState} {a : NIdx} (h : pinAt i s = .ok (a, s')) : s' = s := by
  by_cases hi : i < s.pins.names.size
  · have e : pinAt i s = .ok (s.pins.names[i], s) := by
      simp [pinAt, hi, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure, StateT.pure, Except.bind,
        Except.pure]
    rw [e] at h; cases h; rfl
  · simp [pinAt, hi, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure, StateT.pure, Except.bind,
      Except.pure, ConRon.Arena.fail, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h

/-- A step that only reads. -/
def ROk {α : Type} (m : AM α) : Prop := ∀ s a s', m s = .ok (a, s') → s' = s

theorem ROk.pure {α : Type} (a : α) : ROk (pure a : AM α) := fun s b s' h => by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm

theorem ROk.bind {α β : Type} {m : AM α} {k : α → AM β} (h1 : ROk m) (h2 : ∀ a, ROk (k a)) : ROk (m >>= k) := by
  intro s b s' h
  simp only [Bind.bind, StateT.bind, Except.bind] at h
  split at h
  · exact absurd h (by simp)
  · rename_i r hr
    have e := h1 s r.1 r.2 hr
    rw [h2 r.1 r.2 b s' h, e]

theorem ROk.pinAt (i : Nat) : ROk (pinAt i) := fun _ _ _ h => pinAt_ro h
theorem ROk.strTable (fe : IFEnv) : ROk (strTableOk fe) := (ROk.pinAt _).bind fun _ => (ROk.pinAt _).bind fun _ => .pure _
theorem ROk.byteTable (fe : IFEnv) : ROk (byteTableOk fe) := (ROk.pinAt _).bind fun _ => (ROk.pinAt _).bind fun _ => .pure _

/-- A Boolean call of a step that only reads: the state stays. -/
theorem callBR_spec {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {m : AM Bool} (hm : ROk m) {k : Bool → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (x f : MlS) (ps : List MlS) (es : List (ExpHOL 64)) (B : ProgHOL 64) (vs : List (BitVec 64))
    (hnd : ps.Nodup) (hl : vs.length = ps.length)
    (hx : x ∈ D) (hC : C.code.lookup f = some (ps.map (fun p => (p, ShapeHOL.one)), B, .one))
    (hes : EvAll (fun e v => sev Γ e = some v) es vs)
    (hspec : SpecR (Pre (σ := σ) C s (ps.zip vs)) B s m (PostB C))
    (hk : ∀ b, SpecR (Inv C s ((x, boolW b) :: Γ) [] D) rest s (k b) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, x), none)) f es) rest) s (m >>= k) R :=
  specR_callNIM x f ps es B vs hnd hl hx hC hes (fun b w s' st => m s = .ok (b, s') ∧ PostB C b w s' st)
    (fun _ _ _ _ ⟨_, _, hp, _, h⟩ => sr_weakenH h hp)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu ps vs hl hlk) hspec))
    (fun b w s' st ⟨hr, _, _, hw, _⟩ => by subst hw; have := hm _ _ _ hr; subst this; exact hk b)

/-- **`litProj`**: the twin's `litProj?`. -/
theorem pj_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ProjCodes C)
    (B : ProgHOL 64) (hLB : LitByteAt σ C B) (s : AState) (sn : NIdx) (i : Nat) (c : EIdx) (hi : i < 2 ^ 64) :
    SpecR (σ := σ) (Pre C s (pjParams.zip [Enc.idxW sn, BitVec.ofNat 64 i, Enc.idxW c])) (pjBody C) s
      (litProj? C.fe sn i c) (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (Knot.params_none C _ pjParams _ (by decide) (by decide)) ?_
  unfold litProj?
  refine specR_tagIteV pjP c 8 (by decide) (by decide) (by simp +decide [Env.get, pjParams, ctxEnv]) (fun ht => ?_)
    (fun ht => ?_)
  swap
  · rw [show (c.tag == ETag.lit) = false from beq_false_of_ne ht]
    exact postO_none
  rw [show (c.tag == ETag.lit) = true by rw [ht]; rfl]
  simp only [ite_true]
  refine specR_litNodeI pjP c ht (by simp +decide [Env.get, pjParams, ctxEnv]) (by decide)
    (by simp +decide [Env.get, pjParams, ctxEnv]) (by simp +decide [Env.get, pjParams, ctxEnv]) (by decide) (fun l P hv _ => ?_)
  have hN : ∀ v, (vwΓ C c v P (ctxEnv C ++ pjParams.zip [Enc.idxW sn, BitVec.ofNat 64 i, Enc.idxW c])).get pjN
      = some (Enc.idxW sn) := fun v => by rw [vwΓ_get _ (by decide)]; simp +decide [Env.get, pjParams, ctxEnv]
  have hI : ∀ v, (vwΓ C c v P (ctxEnv C ++ pjParams.zip [Enc.idxW sn, BitVec.ofNat 64 i, Enc.idxW c])).get pjI
      = some (BitVec.ofNat 64 i) := fun v => by rw [vwΓ_get _ (by decide)]; simp +decide [Env.get, pjParams, ctxEnv]
  have hP : ∀ v, (vwΓ C c v P (ctxEnv C ++ pjParams.zip [Enc.idxW sn, BitVec.ofNat 64 i, Enc.idxW c])).get pjP
      = some (Enc.idxW c) := fun v => by rw [vwΓ_get _ (by decide)]; simp +decide [Env.get, pjParams, ctxEnv]
  have hR : ∀ v, (vwΓ C c v P (ctxEnv C ++ pjParams.zip [Enc.idxW sn, BitVec.ofNat 64 i, Enc.idxW c])).get lRp
      = some P := fun v => by simp [vwΓ]
  revert hN hI hP hR
  generalize hv0 : vwΓ C c (.lit l) P (ctxEnv C ++ pjParams.zip [Enc.idxW sn, BitVec.ofNat 64 i, Enc.idxW c]) = Γ1
  intro hN hI hP hR
  replace hN := hv0 ▸ hN (.lit l)
  replace hI := hv0 ▸ hI (.lit l)
  replace hP := hv0 ▸ hP (.lit l)
  replace hR := hv0 ▸ hR (.lit l)
  have here : ∀ (Γ : Env) (a : NIdx), Γ.get pjN = some (Enc.idxW sn) → Γ.get pjI = some (BitVec.ofNat 64 i) →
      Γ.get pjA = some (Enc.idxW a) → sev Γ pjHere = some (boolW (sn == a && i == 0)) := fun Γ a h1 h2 h3 =>
    sev_andB (sev_eqB (v1 := Enc.idxW sn) (v2 := Enc.idxW a) (by simpa using h1) (by simpa using h3) (idx_eqB _ _))
      (sev_eqB (v1 := BitVec.ofNat 64 i) (v2 := BitVec.ofNat 64 0) (by simpa using h2) rfl
        (by rw [ofNat_inj hi (by decide)]; simp))
  cases l with
  | natVal n =>
    refine specR_loadI' pjW (vv lRp) P (P + BitVec.ofNat 64 0) 0 (by decide) (by simpa using hR) (by simp)
      (wordsAt_mem0 P 0 _ _) ?_
    refine specR_boolI _ true (sev_eqB (v1 := 0) (v2 := 0) (by simp) rfl (by simp)) (fun _ => ?_) (fun h => absurd h (by decide))
    exact postO_none
  | strVal str =>
    refine specR_loadI' pjW (vv lRp) P (P + BitVec.ofNat 64 0) 1 (by decide) (by simpa using hR) (by simp)
      (wordsAt_mem0 P 1 _ _) ?_
    refine specR_boolI _ false (sev_eqB (v1 := 1) (v2 := 0) (by simp) rfl (by decide)) (fun h => absurd h (by decide)) (fun _ => ?_)
    refine specR_boolI _ true (sev_eqB (v1 := 1) (v2 := 1) (by simp) rfl (by simp)) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_dropM ?_
    simp only [pinString]
    refine specR_pinAtI hok PIN_STRING (by decide) pjA (by decide) ?_
    refine specR_gLitI pjG (by decide) ?_
    let a0 : NIdx := C.pins.names[PIN_STRING]'(by rw [hok.pinsRel.1]; decide)
    refine specR_boolI _ (sn == a0 && i == 0 && C.fe.strLit) (sev_andB (here _ a0 (by simp +decide [Env.get, hN])
      (by simp +decide [Env.get, hI]) (by simp +decide [Env.get, a0]))
      (sev_eqB (v1 := litW C.fe &&& 2) (v2 := 2) (by simp [sev]) rfl (litW_strLit C.fe).symm)) (fun hb => ?_) (fun hb => ?_)
    swap
    · rw [show (sn == C.pins.names[PIN_STRING]'(by rw [hok.pinsRel.1]; decide) && i == 0 && C.fe.strLit) = false from hb]
      exact postO_none
    rw [show (sn == C.pins.names[PIN_STRING]'(by rw [hok.pinsRel.1]; decide) && i == 0 && C.fe.strLit) = true from hb]
    simp only [ite_true]
    refine callBR_spec (ROk.strTable _) pjG fStrTbl [] [] (strTblBody C) [] (by decide) rfl (by decide) hc.b.p.st trivial
      (st_spec C hok hc.b.p s) (fun b => ?_)
    refine specR_boolI _ b (by simp) (fun hb => ?_) (fun hb => ?_)
    swap
    · rw [hb]; exact postO_none
    rw [hb]
    simp only [ite_true]
    refine specR_litCopyI hok hc.b.lit pjB (vv pjP) c _ 1 (Enc.strW str) (by decide) (by simp +decide [Env.get, hP]) hv rfl
      (fun H1 o hp1 ho hbk => ?_)
    refine specR_congr (m' := internE (.lit (.byteArrayVal str.toUTF8)) >>= fun x => pure (some x)) rfl ?_
    refine specR_callNIA (C := ctxH C H1) pjR fLitBytes [lbP] [vv pjB] lbBody [cellA C o] (by decide) rfl (by decide) hc.ib
      ⟨by simp, trivial⟩ (PostE (ctxH (ctxH C H1) C.H)) (fun a w _ H' => H' = C.H ∧ w = Enc.idxW a)
      (fun a w s' st ⟨hw, hsr⟩ => ⟨C.H, ⟨rfl, hw⟩, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [lbP] _ rfl hlk)
        (lb_spec ra (ctxH C H1) (ctxOK_H hok H1) s str.toUTF8 o C.H hp1 ho hbk))
      (fun r w s2 H' ⟨e, hw⟩ => ?_)
    subst e; subst hw
    exact postO_some (C := C) pjR r (by simp)
  | byteArrayVal b =>
    refine specR_loadI' pjW (vv lRp) P (P + BitVec.ofNat 64 0) 2 (by decide) (by simpa using hR) (by simp)
      (wordsAt_mem0 P 2 _ _) ?_
    refine specR_boolI _ false (sev_eqB (v1 := 2) (v2 := 0) (by simp) rfl (by decide)) (fun h => absurd h (by decide)) (fun _ => ?_)
    refine specR_boolI _ false (sev_eqB (v1 := 2) (v2 := 1) (by simp) rfl (by decide)) (fun h => absurd h (by decide)) (fun _ => ?_)
    refine specR_dropM ?_
    simp only [pinByteArray]
    refine specR_pinAtI hok PIN_BYTE_ARRAY (by decide) pjA (by decide) ?_
    let a0 : NIdx := C.pins.names[PIN_BYTE_ARRAY]'(by rw [hok.pinsRel.1]; decide)
    refine specR_boolI _ (sn == a0 && i == 0) (here _ a0 (by simp +decide [Env.get, hN])
      (by simp +decide [Env.get, hI]) (by simp +decide [Env.get, a0])) (fun hb => ?_) (fun hb => ?_)
    swap
    · rw [show (sn == C.pins.names[PIN_BYTE_ARRAY]'(by rw [hok.pinsRel.1]; decide) && i == 0) = false from hb]
      exact postO_none
    rw [show (sn == C.pins.names[PIN_BYTE_ARRAY]'(by rw [hok.pinsRel.1]; decide) && i == 0) = true from hb]
    simp only [Bool.true_and]
    generalize hfl : C.fe.byteLitStoredBy = fl
    refine specR_congr (m' := (pure fl : AM Bool) >>= fun g => if g = true then (byteTableOk C.fe >>= fun t =>
      if t = true then byteLitData b >>= fun x => pure (some x) else pure none) else pure none) (by rfl) ?_
    refine callBR_spec (ROk.pure _) pjG fLitByte [] [] B [] (by decide) rfl (by decide) hLB.1 trivial
      (hfl ▸ hLB.2 C.H (List.prefix_refl _) s) (fun g => ?_)
    refine specR_boolI _ g (by simp) (fun hb => ?_) (fun hb => ?_)
    swap
    · rw [hb]; exact postO_none
    rw [hb]
    simp only [ite_true]
    refine callBR_spec (ROk.byteTable _) pjG fByteTbl [] [] (byteTblBody C) [] (by decide) rfl (by decide) hc.b.p.bt trivial
      (bt_spec C hok hc.b.p s) (fun g => ?_)
    refine specR_boolI _ g (by simp) (fun hb => ?_) (fun hb => ?_)
    swap
    · rw [hb]; exact postO_none
    rw [hb]
    simp only [ite_true]
    refine ILP.callE_spec pjR fByteData [bdH] [vv pjP] (bdBody C) [Enc.idxW c] (by decide) rfl (by decide) hc.bd
      ⟨by simp +decide [Env.get, hP], trivial⟩ (bd_spec ra C hok hc.b s c b hv) (fun x s1 => ?_)
    exact postO_some pjR x (by simp)

end

end ConPanqueque.T.Str
