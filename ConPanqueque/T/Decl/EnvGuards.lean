import ConPanqueque.T.Decl.EnvItems
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# The certificates' environment guards

`natLitOk()`, `byteArrOk()`, `byteLitOk()`, `strCertEnvOk()` and `charOfNatEnvOk()`: con-leche's guards on the
stored constants that the byte array and string certificates read, as chains of the items of `EnvItems.lean`.
The first three are proved for every environment that agrees with the program's at the pins they read
(`AgreeOn`), because a gate reads them with its own definition pushed.  The shape tests' specs are hypotheses
(`NatShapes`, `ByteShapes`).
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.Decl.Gen
open ConPanqueque.V.Enc

set_option autoImplicit false

def shSort := ofString "litShapeSort"
def shZero := ofString "natZeroTyIs"
def shSucc := ofString "litShapeSucc"
def shList := ofString "litShapeList"
def shNil := ofString "litShapeListNil"
def shCons := ofString "litShapeListCons"
def shBam := ofString "byteArrMkTyIs"
def shAm := ofString "arrMkTyIs"
def shArrow := ofString "arrowTyIs"
def shUtf8 := ofString "utf8TyIs"

structure NatShapes (σ : Type) (C : Ctx) : Prop where
  ind : Sh0 σ C shSort [] natIndOk 3
  zero : Sh0 σ C shZero [] natZeroOk 4
  succ : Sh0 σ C shSucc [] natSuccOk 4

structure ByteShapes (σ : Type) (C : Ctx) : Prop where
  sort : Sh0 σ C shSort [] stringTyOk 6
  bam : Sh0 σ C shBam [] byteArrayMkTyOk 6
  am : Sh1 σ C shAm arrayMkTyOk
  li : Sh1 σ C shList listTyOk
  nil : Sh1 σ C shNil listNilTyOk
  cons : Sh1 σ C shCons listConsTyOk
  ofNat : Sh0 σ C shArrow [Enc.idxW C.pins.names[PIN_NAT]!, Enc.idxW C.pins.names[PIN_UINT8]!] uint8OfNatTyOk 6
  utf8 : Sh0 σ C shUtf8 [] isValidUTF8TyOk 6

/-- The two environments answer alike at the pins `l`. -/
def AgreeOn (C : Ctx) (fe' : IFEnv) (l : List Nat) : Prop :=
  ∀ i, i ∈ l → fe'.find? C.pins.names[i]! = C.fe.find? C.pins.names[i]!

theorem AgreeOn.refl (C : Ctx) (l : List Nat) : AgreeOn C C.fe l := fun _ _ => rfl
theorem AgreeOn.sub {C : Ctx} {fe' : IFEnv} {l l' : List Nat} (h : AgreeOn C fe' l) (hs : ∀ x, x ∈ l' → x ∈ l) :
    AgreeOn C fe' l' := fun i hi => h i (hs i hi)

def natPinL : List Nat := [PIN_NAT, PIN_NAT_ZERO, PIN_NAT_SUCC]
def bytePinL : List Nat := natPinL ++ [PIN_BYTE_ARRAY, PIN_BYTE_ARRAY_MK, PIN_ARRAY, PIN_ARRAY_MK, PIN_UINT8, PIN_LIST,
  PIN_LIST_NIL, PIN_LIST_CONS]

/-! ## The functions -/

def ret1 : ProgHOL 64 := .return (.const 1)
def fNlo := ofString "natLitOk"
def fBao := ofString "byteArrOk"
def fBlo := ofString "byteLitOk"
def fSce := ofString "strCertEnvOk"
def fCne := ofString "charOfNatEnvOk"

/-- Leave with false unless the guard function answers true. -/
def callG (f : MlS) (rest : ProgHOL 64) : ProgHOL 64 := callX egR f [] <| orF egR rest

/-- All the pins' constants are stored. -/
def itSsP (C : Ctx) (l : List Nat) (rest : ProgHOL 64) : ProgHOL 64 := l.foldr (itSP C) rest

def nloBody (C : Ctx) : ProgHOL 64 := prologue egL <|
  it0P C PIN_NAT 3 shSort <| it0P C PIN_NAT_ZERO 4 shZero <| it0P C PIN_NAT_SUCC 4 shSucc ret1
def baoBody (C : Ctx) : ProgHOL 64 := prologue egL <|
  callG fNlo <| it0P C PIN_BYTE_ARRAY 6 shSort <| it0P C PIN_BYTE_ARRAY_MK 6 shBam <| it1P C PIN_ARRAY shList <|
  it1P C PIN_ARRAY_MK shAm <| it0P C PIN_UINT8 6 shSort <| it1P C PIN_LIST shList <| it1P C PIN_LIST_NIL shNil <|
  it1P C PIN_LIST_CONS shCons ret1
def bloBody (C : Ctx) : ProgHOL 64 := prologue egL <|
  callG fBao <| itAP C PIN_UINT8_OF_NAT 6 shArrow PIN_NAT PIN_UINT8 ret1

def charL : List Nat := [PIN_NAT_BLE, PIN_EQ, PIN_BOOL, PIN_BOOL_TRUE]
def strL : List Nat := [PIN_NAT_ADD, PIN_NAT_DIV, PIN_NAT_MOD] ++ charL

def sceBody (C : Ctx) : ProgHOL 64 := prologue egL <|
  callG fBlo <| itSsP C strL <| cwP C PIN_LIST_UTF8_ENCODE 1 <|
  .ite (.cmp .equal (vv egN) (.const 0)) (it0P C PIN_BYTE_ARRAY_IS_VALID_UTF8 6 shUtf8 ret1) (.return (.const 0))
def cneBody (C : Ctx) : ProgHOL 64 := prologue egL <| callG fNlo <| itSsP C charL ret1

structure EgCodes (C : Ctx) : Prop where
  it : ItCodes C
  nlo : C.code.lookup fNlo = some ([], nloBody C, .one)
  bao : C.code.lookup fBao = some ([], baoBody C, .one)
  blo : C.code.lookup fBlo = some ([], bloBody C, .one)
  sce : C.code.lookup fSce = some ([], sceBody C, .one)
  cne : C.code.lookup fCne = some ([], cneBody C, .one)

section
variable {σ : Type}

theorem run_bind {α β : Type} {m : AM α} {k : α → AM β} {s s1 : AState} {a : α} {r : Except CheckError (β × AState)}
    (h : m s = .ok (a, s1)) (hk : k a s1 = r) : (m >>= k) s = r := by
  simp only [bind, StateT.bind, h, Except.bind]; exact hk

theorem and_true_m (m : AM Bool) : (m >>= fun b => if (!b) = true then pure false else pure true) = m := by
  have : (fun b : Bool => if (!b) = true then (pure false : AM Bool) else pure true) = pure := by
    funext b; cases b <;> rfl
  rw [this, bind_pure]

theorem egD (l : List MlS) : ∀ x, x ∈ egL → x ∈ l ++ egL := fun _ h => List.mem_append_right _ h

/-- A guard function without parameters, from its chain. -/
theorem fn_chain {C : Ctx} {H : List (BitVec 64)} {f : MlS} {body : ProgHOL 64} {m : AM Bool}
    (hc : C.code.lookup f = some ([], prologue egL body, .one))
    (h : ∀ s Γ M, Γ.get lKb = some C.KB →
      SpecR (σ := σ) (Inv (ctxH C H) s Γ M (ctxLocals ++ egL)) body s m (PostB (ctxH C H))) :
    Fn (σ := σ) (ctxH C H) f [] m (PostB (ctxH C H)) := by
  refine fn_of [] _ hc (by decide) rfl (fun s => ?_)
  refine specR_prologue (postB_locals _) (Knot.params_none _ _ [] _ (by decide) (by decide)) ?_
  exact h s _ _ (by simp +decide [Env.get, ctxEnv]; rfl)

theorem itK_ret {C : Ctx} {H Hr : List (BitVec 64)} (hr : Hr <+: H) {Γ : Env} {D : List MlS} :
    ItK (σ := σ) C H Hr Γ D ret1 (pure true) := fun H' _ _ hp _ =>
  specR_retT (C := ctxH C Hr) H' (hr.trans hp)

theorem specR_callGI {C : Ctx} {Hr H : List (BitVec 64)} (hr : Hr <+: H) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (hD : ∀ x, x ∈ egL → x ∈ D) {rest : ProgHOL 64} {f : MlS} {m k : AM Bool}
    (hf : Fn (σ := σ) (ctxH C H) f [] m (PostB (ctxH C H))) (hk : ItK (σ := σ) C H Hr Γ D rest k) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (callG f rest) s (m >>= fun b => if (!b) = true then pure false else k)
      (PostB (ctxH C Hr)) := by
  refine specR_fnB (C := ctxH C H) hf egR _ (hD _ (by decide)) trivial (fun b s2 H2 hp2 => ?_)
  refine specR_guardNI (C := C) (hr.trans hp2) egR get_cons_eq (fun _ => ?_)
  exact hk H2 _ s2 hp2 ((KeepE.refl Γ).cons _ _ (by decide))

theorem itK_of {C : Ctx} {H Hr : List (BitVec 64)} (h0 : C.H <+: H) (hr : Hr <+: H) {Γ : Env} {D : List MlS} {rest : ProgHOL 64} {k : AM Bool}
    (hkb : Γ.get lKb = some C.KB)
    (h : ∀ H' s' Γ' M', C.H <+: H' → Hr <+: H' → Γ'.get lKb = some C.KB →
      SpecR (σ := σ) (Inv (ctxH C H') s' Γ' M' D) rest s' k (PostB (ctxH C Hr))) :
    ItK (σ := σ) C H Hr Γ D rest k := fun H' Γ' s' hp hG =>
  h H' s' Γ' [] (h0.trans hp) (hr.trans hp) (by rw [hG lKb (by decide)]; exact hkb)

theorem nlo_fn {C : Ctx} (hok : CtxOK C) (hc : EgCodes C) (hs : NatShapes σ C) {H : List (BitVec 64)} (h0 : C.H <+: H)
    {fe' : IFEnv} (he : AgreeOn C fe' natPinL) :
    Fn (σ := σ) (ctxH C H) fNlo [] (natLitSupported fe') (PostB (ctxH C H)) := by
  refine fn_chain hc.nlo (fun s Γ M hkb => ?_)
  simp only [natLitSupported, pinNat, pinNatZero, pinNatSucc]
  refine specR_it0I hok hc.it h0 (List.prefix_refl _) (egD _) PIN_NAT 3 (by decide) (by decide) hs.ind (he _ (by decide))
    (itK_of h0 (List.prefix_refl _) hkb fun H1 s1 Γ1 M1 h1 r1 k1 => ?_)
  refine specR_it0I hok hc.it h1 r1 (egD _) PIN_NAT_ZERO 4 (by decide) (by decide) hs.zero (he _ (by decide))
    (itK_of h1 r1 k1 fun H2 s2 Γ2 M2 h2 r2 k2 => ?_)
  refine specR_congr (congrFun (bind_congr fun n => (and_true_m _).symm) _) ?_
  exact specR_it0I hok hc.it h2 r2 (egD _) PIN_NAT_SUCC 4 (by decide) (by decide) hs.succ (he _ (by decide)) (itK_ret r2)

theorem bao_fn {C : Ctx} (hok : CtxOK C) (hc : EgCodes C) (hs : NatShapes σ C) (hb : ByteShapes σ C) {H : List (BitVec 64)}
    (h0 : C.H <+: H) {fe' : IFEnv} (he : AgreeOn C fe' bytePinL) :
    Fn (σ := σ) (ctxH C H) fBao [] (byteArraySupported fe') (PostB (ctxH C H)) := by
  refine fn_chain hc.bao (fun s Γ M hkb => ?_)
  simp only [byteArraySupported, byteArrayTyOk, arrayTyOk, uint8TyOk, pinByteArray, pinByteArrayMk, pinArray, pinArrayMk,
    pinUInt8, pinList, pinListNil, pinListCons]
  refine specR_callGI (List.prefix_refl _) (egD _) (nlo_fn hok hc hs h0 (he.sub (by decide)))
    (itK_of h0 (List.prefix_refl _) hkb fun H1 s1 Γ1 M1 h1 r1 k1 => ?_)
  refine specR_it0I hok hc.it h1 r1 (egD _) PIN_BYTE_ARRAY 6 (by decide) (by decide) hb.sort (he _ (by decide))
    (itK_of h1 r1 k1 fun H2 s2 Γ2 M2 h2 r2 k2 => ?_)
  refine specR_it0I hok hc.it h2 r2 (egD _) PIN_BYTE_ARRAY_MK 6 (by decide) (by decide) hb.bam (he _ (by decide))
    (itK_of h2 r2 k2 fun H3 s3 Γ3 M3 h3 r3 k3 => ?_)
  refine specR_it1I hok hc.it h3 r3 (egD _) PIN_ARRAY (by decide) hb.li (he _ (by decide))
    (itK_of h3 r3 k3 fun H4 s4 Γ4 M4 h4 r4 k4 => ?_)
  refine specR_it1I hok hc.it h4 r4 (egD _) PIN_ARRAY_MK (by decide) hb.am (he _ (by decide))
    (itK_of h4 r4 k4 fun H5 s5 Γ5 M5 h5 r5 k5 => ?_)
  refine specR_it0I hok hc.it h5 r5 (egD _) PIN_UINT8 6 (by decide) (by decide) hb.sort (he _ (by decide))
    (itK_of h5 r5 k5 fun H6 s6 Γ6 M6 h6 r6 k6 => ?_)
  refine specR_it1I hok hc.it h6 r6 (egD _) PIN_LIST (by decide) hb.li (he _ (by decide))
    (itK_of h6 r6 k6 fun H7 s7 Γ7 M7 h7 r7 k7 => ?_)
  refine specR_it1I hok hc.it h7 r7 (egD _) PIN_LIST_NIL (by decide) hb.nil (he _ (by decide))
    (itK_of h7 r7 k7 fun H8 s8 Γ8 M8 h8 r8 k8 => ?_)
  refine specR_congr (congrFun (bind_congr fun n => (and_true_m _).symm) _) ?_
  exact specR_it1I hok hc.it h8 r8 (egD _) PIN_LIST_CONS (by decide) hb.cons (he _ (by decide)) (itK_ret r8)

theorem blo_fn {C : Ctx} (hok : CtxOK C) (hc : EgCodes C) (hs : NatShapes σ C) (hb : ByteShapes σ C) {H : List (BitVec 64)}
    (h0 : C.H <+: H) {fe' : IFEnv} (he : AgreeOn C fe' (bytePinL ++ [PIN_UINT8_OF_NAT])) :
    Fn (σ := σ) (ctxH C H) fBlo [] (byteLitSupported fe') (PostB (ctxH C H)) := by
  refine fn_chain hc.blo (fun s Γ M hkb => ?_)
  simp only [byteLitSupported, pinUInt8OfNat]
  refine specR_callGI (List.prefix_refl _) (egD _) (bao_fn hok hc hs hb h0 (he.sub (by decide)))
    (itK_of h0 (List.prefix_refl _) hkb fun H1 s1 Γ1 M1 h1 r1 k1 => ?_)
  refine specR_congr (congrFun (bind_congr fun n => (and_true_m _).symm) _) ?_
  exact specR_itAI hok hc.it h1 r1 (egD _) PIN_UINT8_OF_NAT 6 PIN_NAT PIN_UINT8 (by decide) (by decide) (by decide) (by decide)
    hb.ofNat (he _ (by decide)) (itK_ret r1)

theorem specR_itSsI {C : Ctx} (hok : CtxOK C) (hc : ItCodes C) {Hr : List (BitVec 64)} {D : List MlS}
    (hD : ∀ x, x ∈ egL → x ∈ D) {rest : ProgHOL 64} {k : AM Bool}
    (hk : ∀ H' s' Γ' M', C.H <+: H' → Hr <+: H' → Γ'.get lKb = some C.KB →
      SpecR (σ := σ) (Inv (ctxH C H') s' Γ' M' D) rest s' k (PostB (ctxH C Hr))) :
    ∀ (l : List Nat), (∀ i, i ∈ l → i < pinCount) → ∀ H s Γ M, C.H <+: H → Hr <+: H → Γ.get lKb = some C.KB →
      SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (itSsP C l rest) s
        (if (!namesStored C.fe (l.map fun i => C.pins.names[i]!)) = true then pure false else k) (PostB (ctxH C Hr))
  | [], _, H, s, Γ, M, h0, hr, hkb => hk H s Γ M h0 hr hkb
  | i :: l, hl, H, s, Γ, M, h0, hr, hkb => by
    have ih := specR_itSsI hok hc hD hk l (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have e : (if (!namesStored C.fe ((i :: l).map fun i => C.pins.names[i]!)) = true then (pure false : AM Bool) else k) =
        (fun b : Bool => if (!(if (!b) = true then false else namesStored C.fe (l.map fun i => C.pins.names[i]!))) = true
          then pure false else k) (C.fe.find? C.pins.names[i]!).isSome := by
      simp only [List.map_cons, namesStored]
      cases C.fe.find? C.pins.names[i]! <;> rfl
    rw [e]
    refine specR_itSI hok hc hr hD i (hl i List.mem_cons_self) hkb (k := fun b : Bool => if (!(if (!b) = true then false
      else namesStored C.fe (l.map fun i => C.pins.names[i]!))) = true then pure false else k) rfl ?_
    exact itK_of h0 hr hkb fun H' s' Γ' M' h0' hr' hkb' => ih H' s' Γ' M' h0' hr' hkb'

theorem cne_fn {C : Ctx} (hok : CtxOK C) (hc : EgCodes C) (hs : NatShapes σ C) {H : List (BitVec 64)} (h0 : C.H <+: H) :
    Fn (σ := σ) (ctxH C H) fCne [] (charOfNatEnvGuard C.fe) (PostB (ctxH C H)) := by
  refine fn_chain hc.cne (fun s Γ M hkb => ?_)
  simp only [charOfNatEnvGuard]
  refine specR_callGI (List.prefix_refl _) (egD _) (nlo_fn hok hc hs h0 (AgreeOn.refl _ _))
    (itK_of h0 (List.prefix_refl _) hkb fun H1 s1 Γ1 M1 h1 r1 k1 => ?_)
  refine specR_atEntry fun t ht0 => ?_
  have hP : PinsFull C.pins := hok.pinsRel.1
  have hp : s1.pins = C.pins := ht0.sr.pins
  refine specR_runBind (a := charL.map fun i => C.pins.names[i]!) (s1 := s1) ?_ ?_
  · simp only [charOfNatEnvNames, natBleName, pinEq, boolName, boolTrueName, pinNatBle, pinBool, pinBoolTrue]
    rw [run_bind (pinAt_ok hP PIN_NAT_BLE (by decide) s1 hp) rfl]
    rw [run_bind (pinAt_ok hP PIN_EQ (by decide) s1 hp) rfl]
    rw [run_bind (pinAt_ok hP PIN_BOOL (by decide) s1 hp) rfl]
    rw [run_bind (pinAt_ok hP PIN_BOOL_TRUE (by decide) s1 hp) rfl]
    rfl
  refine specR_congr (m' := if (!namesStored C.fe (charL.map fun i => C.pins.names[i]!)) = true then pure false else pure true)
    (by cases namesStored C.fe (charL.map fun i => C.pins.names[i]!) <;> rfl) ?_
  exact specR_itSsI hok hc.it (egD _) (fun H' _ _ _ _ hr _ => specR_retT (C := ctxH C H) H' hr) charL (by decide) H1 s1 Γ1 _ h1 r1 k1

theorem lpFree_w {ci : Option IConstantInfo} {n ty : BitVec 64} (h : W0 (onTag 1 ci) n ty) : (n = 0) ↔ defnLpFree ci = true := by
  rcases ci with _ | c
  · simp only [onTag, W0] at h; subst h; simp [defnLpFree]; decide
  · cases c <;> simp only [onTag, UD.ciTag, W0] at h <;> simp +decide at h <;>
      first
        | (subst h; simp [defnLpFree]; decide)
        | (obtain ⟨h1, h2, -⟩ := h; subst h1
           simp only [defnLpFree, List.isEmpty_iff_length_eq_zero, IConstantInfo.toConstantVal] at h2 ⊢
           constructor
           · intro e; have := congrArg BitVec.toNat e; simp at this; omega
           · intro e; rw [e]; rfl)

theorem sce_fn {C : Ctx} (hok : CtxOK C) (hc : EgCodes C) (hs : NatShapes σ C) (hb : ByteShapes σ C) {H : List (BitVec 64)}
    (h0 : C.H <+: H) : Fn (σ := σ) (ctxH C H) fSce [] (strCertEnvGuard C.fe) (PostB (ctxH C H)) := by
  refine fn_chain hc.sce (fun s Γ M hkb => ?_)
  simp only [strCertEnvGuard]
  refine specR_callGI (List.prefix_refl _) (egD _) (blo_fn hok hc hs hb h0 (AgreeOn.refl _ _))
    (itK_of h0 (List.prefix_refl _) hkb fun H1 s1 Γ1 M1 h1 r1 k1 => ?_)
  refine specR_atEntry fun t ht0 => ?_
  have hP : PinsFull C.pins := hok.pinsRel.1
  have hp : s1.pins = C.pins := ht0.sr.pins
  refine specR_runBind (a := strL.map fun i => C.pins.names[i]!) (s1 := s1) ?_ ?_
  · simp only [strCertEnvNames, charOfNatEnvNames, natAddName, natDivName, natModName, natBleName, pinEq, boolName,
      boolTrueName, pinNatAdd, pinNatDiv, pinNatMod, pinNatBle, pinBool, pinBoolTrue, bind_assoc]
    rw [run_bind (pinAt_ok hP PIN_NAT_ADD (by decide) s1 hp) rfl]
    rw [run_bind (pinAt_ok hP PIN_NAT_DIV (by decide) s1 hp) rfl]
    rw [run_bind (pinAt_ok hP PIN_NAT_MOD (by decide) s1 hp) rfl]
    rw [run_bind (pinAt_ok hP PIN_NAT_BLE (by decide) s1 hp) rfl]
    rw [run_bind (pinAt_ok hP PIN_EQ (by decide) s1 hp) rfl]
    rw [run_bind (pinAt_ok hP PIN_BOOL (by decide) s1 hp) rfl]
    rw [run_bind (pinAt_ok hP PIN_BOOL_TRUE (by decide) s1 hp) rfl]
    rfl
  refine specR_itSsI hok hc.it (egD _) (fun H2 s2 Γ2 M2 h2 r2 k2 => ?_) strL (by decide) H1 s1 Γ1 _ h1 r1 k1
  simp only [pinListUtf8Encode]
  refine specR_cwI hok hc.it (egD _) PIN_LIST_UTF8_ENCODE 1 (by decide) (by decide)
    (fun H3 Γ3 o n p ty s3 hp3 hG gC gN gT _ _ _ hw _ => ?_)
  have hn := lpFree_w hw
  refine specR_ifI _ (boolW (defnLpFree (C.fe.find? C.pins.names[PIN_LIST_UTF8_ENCODE]!))) (by
      simp only [sev, sev_vv, gN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
      cases hd : defnLpFree (C.fe.find? C.pins.names[PIN_LIST_UTF8_ENCODE]!) <;> simp [boolW]
      · intro e; rw [hn.mp e] at hd; cases hd
      · exact hn.mpr hd) (fun h => ?_) (fun h => ?_)
  · have hd : defnLpFree (C.fe.find? C.pins.names[PIN_LIST_UTF8_ENCODE]!) = true := by
      revert h; cases defnLpFree (C.fe.find? C.pins.names[PIN_LIST_UTF8_ENCODE]!) <;> simp [boolW]
    simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false, pinByteArrayIsValidUtf8]
    refine specR_congr (congrFun (bind_congr fun n => (and_true_m _).symm) _) ?_
    exact specR_it0I hok hc.it (h2.trans hp3) (r2.trans hp3) (egD _) PIN_BYTE_ARRAY_IS_VALID_UTF8 6 (by decide) (by decide)
      hb.utf8 rfl (itK_ret (r2.trans hp3))
  · have hd : defnLpFree (C.fe.find? C.pins.names[PIN_LIST_UTF8_ENCODE]!) = false := by
      revert h; cases defnLpFree (C.fe.find? C.pins.names[PIN_LIST_UTF8_ENCODE]!) <;> simp [boolW]
    simp only [hd, Bool.not_false, ite_true]
    exact specR_retF (C := ctxH C H) H3 (r2.trans hp3)

end

end ConPanqueque.T.Decl
