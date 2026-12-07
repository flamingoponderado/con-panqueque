import ConPanqueque.Prelude.Cap
import ConPanqueque.Prelude.OverPass
import ConPanqueque.Prelude.HoistPass
import ConPanqueque.Prelude.Final
import ConPanqueque.Prelude.PinsI
import ConPanqueque.Prelude.PinSlots

/-! # The program after the stream's parse: the prelude, the passes, the fold

`preludeP capM`: save the stream's record count in `kNQ`; store the built-in prelude's bytes over
the input buffer; size the tables for them; parse them into the same registry (`parseP2`); parse
the pin file's bytes (read at the top of the input buffer) into the same registry and reset its
count, so the fold never sees them (`pinsParseP`); the override pass (`overP`); the hoist check
(`hoistP`: con-leche's ground hoist, `hoistI`); the fold (`foldCallP`) over the rewritten registry.
`mainP3 Cp capM := parseP (preludeP Cp capM)` (`Cp` gives the heap bounds the hoist pass allocates against).
The pin file's bytes survive the two parses before theirs as a block every frontend line keeps
(`PinX`, `FrontSt.pin`).

`main_spec3`: `mainP3` refines the twin's stream parse, prelude parse and fold, with the passes'
facts.  `front_verdict3`: when it returns, con-leche parses the input, its built-in prelude parses,
and its pure fold accepts the input prepared with it. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend ConRon.Bridge

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T ConPanqueque.T.Decl ConPanqueque.Start

variable {σ : Type}

/-- The pin file's buffer (address, size), its length bound, and the registry count before its parse. -/
def kRP := ofString "krp"
def kRPM := ofString "krpm"
def kPA := ofString "kpa"
def kPN := ofString "kpn"
def kNP := ofString "knp"
/-- The pin records' slot base and count, and the decoded pin sets. -/
def kSB := ofString "ksb"
def kPM := ofString "kpm"
def kPS := ofString "kps"

/-- The pin file's parse: the registry count saved in `kNP`, the pin bytes as the buffer, their
tables, `parseP2` into the same registry, then the count reset to `kNP`. -/
def pinsParseP (capM : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local kNP (.load .one (vv kRB)))
  (.seq (.assign .local kBA (vv kPA))
  (.seq (.assign .local kBN (vv kPN))
  (capP capM (parseP2
    (.seq (.assign .local kPM (.load .one (vv kRB)))
    (.seq (.assign .local kPM (.op .sub [vv kPM, vv kNP]))
    (.seq (.assign .local kSB (.op .add [vv kRB, .panop .mul [vv kNP, .const 8]]))
    (.seq (.store (vv kRB) (vv kNP)) rest))))))))

/-- The pin sets decoded into the value heap, their word in `kPS`. -/
def decodeP (rest : ProgHOL 64) : ProgHOL 64 :=
  callX kPS fSets [vv kSB, vv kPM, .const 0] rest

/-- The program after the stream's parse, ending in `fcP` (the fold's call, or the pool's). -/
def preludePG (fcP : ProgHOL 64) (Cp : Ctx) (capM : Nat) : ProgHOL 64 :=
  .seq (.assign .local kNQ (.load .one (vv kRB)))
  (preStoreP (capP capM (parseP2 (pinsParseP capM (overP (hoistP Cp (decodeP fcP)))))))

def preludeP (Cp : Ctx) (capM : Nat) : ProgHOL 64 := preludePG (foldCallP (vv kPS)) Cp capM

def mainP3G (fcP : ProgHOL 64) (Cp : Ctx) (capM : Nat) : ProgHOL 64 := parseP (preludePG fcP Cp capM)

def mainP3 (Cp : Ctx) (capM : Nat) : ProgHOL 64 := mainP3G (foldCallP (vv kPS)) Cp capM

/-- The folded records: con-leche's front of the prelude (`decls` from `nq`) over the stream (`decls`
below `nq`) — each prelude slot the stream's own copy where it has one — then the rest of the stream. -/
def joinedI (nq : Nat) (decls : Array IDeclaration) : Array IDeclaration :=
  ((frontW (decls.toList.drop nq) (decls.toList.take nq)).1 ++
    (frontW (decls.toList.drop nq) (decls.toList.take nq)).2).toArray

theorem stPre_pins {s s' : AState} (h : s'.pins = s.pins) (P : Array IDeclaration) : stPre s' P = stPre s P := by
  simp [stPre, h]

theorem kcH_agree (H : List (BitVec 64)) (r : Nat) (ws : List (BitVec 64)) (n : Nat) :
    Agree r (r + n) H (kcH H r ws n) :=
  ⟨kcH_length _ _ _ _, fun c hc => by rw [kcH_get]; rw [if_neg (by omega)]⟩

/-- The pin sets the twin folds at: the pin file's records decoded (`decodePinsI`), none if they
do not decode. -/
def pinsOf (st : EStore) (st2 st3 : StateD) : List INatOpPinSet :=
  (decodePinsI st (st3.decls.toList.drop st2.decls.size)).getD []

/-- The twin's run of the program after the reads: the stream, the prelude, the pin file, then `T` (the fold,
or the pool's walk) on the folded records at the pin file's pin sets. -/
noncomputable def twin3G {α : Type} (Tw : List INatOpPinSet → List IDeclaration → AM α) (s0 : AState)
    (b bP : ByteArray) : AM α :=
  feedAll (stInit s0) b 0 0 >>= fun stQ => feedAll (stPre s0 stQ.decls) preBytes 0 0 >>= fun st2 =>
    feedAll (stPre s0 st2.decls) bP 0 0 >>= fun st3 => get >>= fun s =>
      Tw (pinsOf s.store st2 st3) (hoistI s.store s.pins.names (joinedI stQ.decls.size st2.decls))

noncomputable def twin3 (s0 : AState) (b bP : ByteArray) : AM IFEnv :=
  twin3G (ConPanqueque.Bridge.checkDeclsPureB .verified) s0 b bP

/-- What the program's return says about the twin, ending in `T` with the answer relation `Q`. -/
def Post3G {α : Type} (Tw : List INatOpPinSet → List IDeclaration → AM α)
    (Q : List INatOpPinSet → List IDeclaration → AState → α → BitVec 64 → AState → PState σ → Prop)
    (s0 : AState) (b bP : ByteArray) : α → BitVec 64 → AState → PState σ → Prop :=
  fun a w s4 st => ∃ stQ s1 st2 s2 st3 s3, feedAll (stInit s0) b 0 0 s0 = .ok (stQ, s1) ∧
    feedAll (stPre s0 stQ.decls) preBytes 0 0 s1 = .ok (st2, s2) ∧
    feedAll (stPre s0 st2.decls) bP 0 0 s2 = .ok (st3, s3) ∧
    KeyW (st2.decls.toList.drop stQ.decls.size) ∧
    (∀ d ∈ hoistI s3.store s3.pins.names (joinedI stQ.decls.size st2.decls), ConPanqueque.Bridge.IsFrontDecl s3.pins d) ∧
    (∃ ips, decodePinsI s3.store (st3.decls.toList.drop st2.decls.size) = some ips) ∧
    Tw (pinsOf s3.store st2 st3) (hoistI s3.store s3.pins.names (joinedI stQ.decls.size st2.decls)) s3 = .ok (a, s4) ∧
    Q (pinsOf s3.store st2 st3) (hoistI s3.store s3.pins.names (joinedI stQ.decls.size st2.decls)) s3 a w s4 st

/-- What the program's return says about the twin. -/
def Post3 (s0 : AState) (b bP : ByteArray) : IFEnv → BitVec 64 → AState → PState σ → Prop :=
  Post3G (ConPanqueque.Bridge.checkDeclsPureB .verified) (fun _ _ _ _ _ _ _ => True) s0 b bP

theorem specR_get {α : Type} {P : PState σ → Prop} {c : ProgHOL 64} {s : AState} {f : AState → AM α}
    {R : α → BitVec 64 → AState → PState σ → Prop} (h : SpecR P c s (f s) R) : SpecR P c s (get >>= f) R := by
  intro t ht
  rcases h t ht with hs | ⟨w, hn, a, s', hm, hr⟩
  · exact Or.inl hs
  · refine Or.inr ⟨w, hn, a, s', ?_, hr⟩
    have e : (get >>= f) s = f s s := by
      simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure]
    rw [e]; exact hm

/-- The registry cut back to its first records. -/
theorem declsRel_prefix {C : Ctx} {F rb capD : Nat} {H : List (BitVec 64)} {A B : Array IDeclaration}
    (h : DeclsRel C F rb capD H (A ++ B)) : DeclsRel C F rb capD (H.set rb (BitVec.ofNat 64 A.size)) A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hrb : rb < H.length := by omega
  have hsz : (A ++ B).size = A.size + B.size := Array.size_append ..
  refine ⟨by simp [hrb], by omega, h3, by rw [List.length_set]; exact h4, fun k hk => ?_⟩
  obtain ⟨o, ho, hr⟩ := h5 k (by omega)
  refine ⟨o, by rw [List.getElem?_set, ite_eq_right (by omega)]; exact ho, ?_⟩
  have e : (A ++ B)[k]'(by omega) = A[k] := Array.getElem_append_left hk
  rw [e] at hr
  exact recEnc_keeps hr (fun c hc v hv => by rw [List.getElem?_set, ite_eq_right (by omega)]; exact hv)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T ConPanqueque.T.Decl ConPanqueque.Start

variable {σ : Type}

/-- The locals the program after the read needs. -/
def rest3Vars : List MlS := [kZ, kR0, kN0, kR1, fCap, kZn, fTL, fTE, kBN, kNQ, kRB, kNP, kBA, kPN, kPA, kSB, kPM, kPS] ++
  ovVars ++ hzVars

/-- **What the program's last piece must do** (the fold's call, or the pool's): after the parse, the passes and
the pin sets, from any image extending the context's, with the registry and the pin-set pointer in place, refine
`T` on the registry's records with answer `Q`. -/
def FCSpec (C : Ctx) (D : List MlS) (fcP : ProgHOL 64) {α : Type}
    (Tw : List INatOpPinSet → List IDeclaration → AM α)
    (Q : List INatOpPinSet → List IDeclaration → AState → α → BitVec 64 → AState → PState σ → Prop) : Prop :=
  ∀ (pins : List INatOpPinSet) (H : List (BitVec 64)) (s3 : AState) (Γ7 : Env) (st : StateD)
    (F rb capD jN jL jE cap bufJ : Nat) (b : ByteArray) (pX : PinX) (wPS : BitVec 64)
    (pinsP : List ConLeche.NatOpPinSet),
    FrontSt (ctxH C H) F rb capD jN jL jE cap bufJ b pX (ctxH C H).H st →
    (∀ k (hk : k < st.decls.size), (denoteDecl s3.store st.decls[k]).isSome) → st.decls.size < 2 ^ 62 →
    Γ7.get kRB = some (cellA (ctxH C H) rb) → Γ7.get kPS = some wPS →
    denoteN s3.store.ns default = some .anonymous → PinsOK s3 → PersPins s3 →
    PinsDenote s3.store pins pinsP → (wPS = 0 ∨ SetsRep (ctxH C H).HB (ctxH C H).H wPS pins) →
    SpecR (Inv (σ := σ) (ctxH C H) s3 Γ7 [] D) fcP s3 (Tw pins st.decls.toList) (Q pins st.decls.toList s3)

/-- The fold's call meets `FCSpec` (`foldCall_spec`). -/
theorem foldFC (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hsl : ScrLay C) (hc : FoldCodes .verified C) (hs : C.side = false) (hpl : C.saved = none)
    (hfe : C.fe = feStart C.pins) (D : List MlS) (hD : ∀ x ∈ rest3Vars, x ∈ D)
    (hbi : ConPanqueque.T.Decl.BasisInv C) :
    FCSpec (σ := σ) C D (foldCallP (vv kPS)) (ConPanqueque.Bridge.checkDeclsPureB .verified)
      (fun _ _ _ _ _ _ _ => True) :=
  fun pins H s3 Γ7 st F rb capD jN jL jE cap bufJ b pX wPS pinsP hfs hd hlen hRB7 hPS hA3 hpo3 hpp3 hpinsD hrep =>
    foldCall_spec (σ := σ) pins ra (ctxH C H) (ctxOK_ctxH hok) (foldCodes_ctxH hc H)
      (frontOK_ctxH hf) ⟨hsl.sep, hsl.fld, hsl.flm⟩ hs hpl hfe s3 hA3 Γ7 D
      (fun x hx => hD x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl <;> simp [rest3Vars]))
      st hfs hd hlen hRB7 hpo3 hpp3 pinsP hpinsD hbi (vv kPS) wPS
      (fun v => by simp only [sev, vv, T.Env.get_cons]; simp +decide; exact hPS) hrep

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem main_spec3G (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx)
    (hok : CtxOK C) (hf : FrontOK C) (hsl : ScrLay C) (fc : FrontCodes σ C) (hc : FoldCodes .verified C)
    (hs : C.side = false) (hpl : C.saved = none) (hfe : C.fe = feStart C.pins)
    (hcF : C.code.lookup fFeed = some (feedPs.map (fun p => (p, ShapeHOL.one)), prologue feedL feedCore, .one))
    (hEB : ∀ j, ecell C j = ecb j) {Cp : Ctx} (hHB : Cp.HB = C.HB) (hHN : Cp.HN = C.HN)
    (s : AState) (hst : StateOK s) (hoff : s.store.scratchOn = false) (hpo : PinsOK s)
    (hpp : PersPins s) (hpins : PinsDenote s.store [] []) (hA : denoteN s.store.ns default = some .anonymous)
    (hb : PinBlock C.EH s.pins)
    (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ rest3Vars, x ∈ D)
    {F rb capD jN cap j0 capM : Nat} {b : ByteArray}
    (hfl : FrontLay F rb capD jN (jN + cap) (jN + 2 * cap) cap (j0 + 1) b) (hcap1 : 1 ≤ cap)
    (hcapN : cap ≤ ConPanqueque.Scan.natCap) (hcap8 : 8 * cap < 2 ^ 64)
    (hcapM1 : 1 ≤ capM) (hcapMr : jN + 3 * capM ≤ rb) (hcapMN : capM ≤ ConPanqueque.Scan.natCap)
    (hlayP : j0 + 4096 + 2 + capD ≤ F) (hcapD8 : 8 * (j0 + 4096 + 1 + capD) < 2 ^ 64) (hFH : F ≤ C.H.length)
    (hbuf : BufOK C (j0 + 1) b)
    (pJ : Nat) (bP : ByteArray) (hbufPin : BufOK C pJ bP) (hpJ : j0 + 1 + 1963 ≤ pJ)
    (hpF : pJ + bP.size / 8 + 1 ≤ F)
    (hZb : Γ.get kZb = some (cellA C jN)) (hZn : Γ.get kZn = some (BitVec.ofNat 64 (3 * cap)))
    (hTN : Γ.get fTN = some (cellA C jN)) (hTL : Γ.get fTL = some (cellA C (jN + cap)))
    (hTE : Γ.get fTE = some (cellA C (jN + 2 * cap))) (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hBA : Γ.get kBA = some (cellA C (j0 + 1))) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hRB : Γ.get kRB = some (cellA C rb)) (hCD : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hZL : Γ.get kZL = some (Enc.idxW s.pins.zeroLevel)) (hRA : Γ.get kRA = some (cellA C j0))
    (hPA : Γ.get kPA = some (cellA C pJ)) (hPN : Γ.get kPN = some (BitVec.ofNat 64 bP.size))
    (hal2 : (cellA C (j0 + 4096 + 1 + capD)).toNat % 8 = 0) (hbi : ConPanqueque.T.Decl.BasisInv C)
    {α : Type} (fcP : ProgHOL 64) (Tw : List INatOpPinSet → List IDeclaration → AM α)
    (Q : List INatOpPinSet → List IDeclaration → AState → α → BitVec 64 → AState → PState σ → Prop)
    (hFC : FCSpec (σ := σ) C D fcP Tw Q) :
    SpecR (Inv (σ := σ) C s Γ M D) (mainP3G fcP Cp capM) s (twin3G Tw s b bP) (Post3G Tw Q s b bP) := by
  have hsz : b.size < USize.size := by
    have := hbuf.small
    simp only [USize.size_eq_two_pow, hbuf.plat.bits]; omega
  have hD' : ∀ x, x ∈ rest3Vars → x ∈ D := hD
  have hb1 := hfl.buf
  unfold mainP3G twin3G
  refine specR_atEntry fun t0 ht0 => ?_
  have hp0 : s.pins = C.pins := ht0.sr.pins
  have hPkt : bP.data.toList.length = bP.size := by rw [Array.length_toList]; rfl
  have hpin1 : PinX.OK ⟨pJ, bP.data.toList⟩ rb capD F C.H :=
    ⟨hbufPin.pk, Or.inr ⟨by show rb + 1 + capD ≤ pJ; have := hfl.buf; omega, by show pJ + bP.data.toList.length / 8 < F; rw [hPkt]; omega⟩⟩
  refine parseP_spec ra C hok hf fc hcF s Γ M D (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp [rest3Vars]))
    F rb capD jN cap (j0 + 1) b hfl hcap1 hcapN hcap8 (by omega) hFH hbuf ⟨pJ, bP.data.toList⟩ hpin1 hZb hZn hTN hTL hTE hC hBA hBN hRB hCD hZL
    (fun stQ s1 H1 Γ1 hrun1 hag1 hfs1 => ?_)
  obtain ⟨hstep1, -, rc, -, hden1⟩ := parse_twin hst hoff hpo hsz hrun1
  have hp1 : s1.pins = s.pins := hstep1.pins
  have g1 : ∀ y, y ≠ kZ → y ≠ kR0 → Γ1.get y = Γ.get y := hag1
  -- the stream's record count
  have hdr1 := hfs1.dr
  unfold preludePG
  refine specR_loadW kNQ (vv kRB) rb _ (hdr1.1 : (ctxH C H1).H[rb]? = _) (hD' _ (by simp [rest3Vars]))
    (by simp only [sev, vv]; rw [g1 _ (by decide) (by decide)]; exact hRB) ?_
  let nq := stQ.decls.size
  -- the prelude's bytes
  let Γ2 : Env := (kNQ, BitVec.ofNat 64 nq) :: Γ1
  have g2 : ∀ y, y ≠ kZ → y ≠ kR0 → y ≠ kNQ → Γ2.get y = Γ.get y := by
    intro y h1 h2 h3; simp only [Γ2, T.Env.get_cons, h3, ite_false]; exact g1 y h1 h2
  have hBA2 : Γ2.get kBA = some (cellA (ctxH C H1) (j0 + 1)) := by
    rw [g2 _ (by decide) (by decide) (by decide)]; exact hBA
  have hFH1 : F ≤ H1.length := hdr1.2.2.2.1
  have hrb1 : rb + 1 + capD ≤ j0 + 1 := hfl.buf
  refine preStore_spec (C := ctxH C H1) (ctxOK_ctxH hok) (hD' _ (by simp [rest3Vars])) (j0 + 1) hBA2 hbuf.al
    (by show j0 + 1 + 1963 < H1.length; omega) (by omega) hbuf.plat.bits (fun H2 hl2 ha2 hbufP => ?_)
  have hA2 : Agree (j0 + 1) (j0 + 1 + 1963) H1 H2 := ⟨hl2, ha2⟩
  have hpin2 : PinX.OK ⟨pJ, bP.data.toList⟩ rb capD F H2 := by
    refine ⟨fun i hi => ?_, hfs1.pin.2⟩
    obtain ⟨w, hw, hbw⟩ := hfs1.pin.1 i hi
    have hw' : H1[pJ + i / 8]? = some w := hw
    exact ⟨w, show H2[pJ + i / 8]? = some w by rw [ha2 _ (Or.inr (by omega))]; exact hw', hbw⟩
  have hH2 : H2.length = H1.length := hA2.1
  let Γ3 : Env := (kBN, BitVec.ofNat 64 preSize) :: Γ2
  have g3 : ∀ y, y ≠ kZ → y ≠ kR0 → y ≠ kNQ → y ≠ kBN → Γ3.get y = Γ.get y := by
    intro y h1 h2 h3 h4; simp only [Γ3, T.Env.get_cons, h4, ite_false]; exact g2 y h1 h2 h3
  -- the tables for the prelude
  refine capP_spec (C := ctxH (ctxH C H1) H2) (fun x hx => hD' x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [rest3Vars])) capM preSize jN (by decide) hcapM1
    (by have := hcapD8; omega) (by simp (config := {decide := true}) [Γ3, T.Env.get_cons])
    (by rw [g3 _ (by decide) (by decide) (by decide) (by decide)]; exact hTN) (fun Γ4 hag4 hC4 hZn4 hTL4 hTE4 => ?_)
  let cap' := capOf capM preSize
  have hcap'1 : 1 ≤ cap' := by simp only [cap', capOf]; split <;> omega
  have hcap'M : cap' ≤ capM := by simp only [cap', capOf]; split <;> omega
  have g4 : ∀ y, y ≠ kZ → y ≠ kR0 → y ≠ kNQ → y ≠ kBN → y ∉ [fCap, kZn, fTL, fTE] → Γ4.get y = Γ.get y :=
    fun y h1 h2 h3 h4 h5 => (hag4 y h5).trans (g3 y h1 h2 h3 h4)
  have hbs := preBytes_size
  have hflP : FrontLay F rb capD jN (jN + cap') (jN + 2 * cap') cap' (j0 + 1) preBytes :=
    ⟨by omega, by omega, by omega, hrb1, by rw [hbs]; simp [preSize]; omega⟩
  have hdrP : DeclsRel (ctxH (ctxH C H1) H2) F rb capD (ctxH (ctxH C H1) H2).H stQ.decls :=
    declsRel_agree hdr1 hA2 hrb1 (by omega)
  have ePre : stPre s1 stQ.decls = stPre s stQ.decls := stPre_pins hp1 _
  rw [← ePre]
  refine parseP2_spec ra (ctxH (ctxH C H1) H2) (ctxOK_ctxH (ctxOK_ctxH hok)) (frontOK_ctxH (frontOK_ctxH hf))
    (frontCodes_ctxH (frontCodes_ctxH fc)) hcF s1 Γ4 [] D (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp [rest3Vars]))
    F rb capD jN cap' (j0 + 1) preBytes hflP hcap'1 (by omega) (by omega) (by omega) (by show F ≤ H2.length; omega)
    hbufP ⟨pJ, bP.data.toList⟩ hpin2 stQ.decls hdrP
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hZb) hZn4
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hTN) hTL4 hTE4 hC4
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBA)
    (by rw [hag4 _ (by decide), hbs]; simp (config := {decide := true}) [Γ3, T.Env.get_cons])
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hRB)
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hCD)
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide), hp1]; exact hZL)
    (fun st2 s2 H3 Γ5 hrun2 hag5 hfs2 => ?_)
  -- the prelude's parse, on the twin
  rw [ePre] at hrun2
  obtain ⟨stP, hrunP, est2⟩ := feedAll_withPre stQ.decls preBytes _ 0 (stInit s1) 0 s1 s2 st2 rfl
    (by rw [← stPre_eq, stPre_pins hp1]; exact hrun2)
  have hsz2 : st2.decls.size = nq + stP.decls.size := by rw [est2]; simp [withPre, stInit, nq]
  have g5 : ∀ y, y ≠ kZ → y ≠ kR0 → y ≠ kNQ → y ≠ kBN → y ∉ [fCap, kZn, fTL, fTE] → Γ5.get y = Γ.get y :=
    fun y h1 h2 h3 h4 h5 => (hag5 y h1 h2).trans (g4 y h1 h2 h3 h4 h5)
  have hNQ5 : Γ5.get kNQ = some (BitVec.ofNat 64 nq) := by
    rw [hag5 _ (by decide) (by decide), hag4 _ (by decide)]; simp (config := {decide := true}) [Γ3, Γ2, T.Env.get_cons]
  obtain ⟨hstep2, -, rP, -, hdenP⟩ := parse_twin hstep1.ok (by rw [hstep1.scratch]; exact hoff)
    (hpo.mono hstep1.ext hstep1.pins) (by rw [hbs]; exact Nat.lt_of_lt_of_le (by decide) USize.le_size) hrunP
  have hp2 : s2.pins = s.pins := hstep2.pins.trans hp1
  have hst12 := hstep1.trans hstep2
  have hpo2 : PinsOK s2 := hpo.mono hst12.ext hp2
  let C3 := ctxH (ctxH (ctxH C H1) H2) H3
  let n2 := st2.decls.size
  -- the pin file: the registry count, its buffer, its tables
  have hFH3 : F ≤ H3.length := hfs2.dr.2.2.2.1
  refine specR_loadW kNP (vv kRB) rb _ (hfs2.dr.1 : C3.H[rb]? = _) (hD' _ (by simp [rest3Vars]))
    (by simp only [sev, vv]; rw [g5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hRB) ?_
  refine specR_assignI kBA (vv kPA) (cellA C pJ) (hD' _ (by simp [rest3Vars])) (by
      simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide),
        g5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hPA) ?_
  refine specR_assignI kBN (vv kPN) (BitVec.ofNat 64 bP.size) (hD' _ (by simp [rest3Vars])) (by
      simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide),
        g5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hPN) ?_
  refine capP_spec (C := C3) (fun x hx => hD' x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [rest3Vars])) capM bP.size jN hbufPin.small hcapM1
    (by have := hcapD8; omega) (by simp (config := {decide := true}) [T.Env.get_cons])
    (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide),
      g5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hTN)
    (fun Γ8 hag8 hC8 hZn8 hTL8 hTE8 => ?_)
  let capQ := capOf capM bP.size
  have hcQ1 : 1 ≤ capQ := by simp only [capQ, capOf]; split <;> omega
  have hcQM : capQ ≤ capM := by simp only [capQ, capOf]; split <;> omega
  have g8 : ∀ y, y ≠ kZ → y ≠ kR0 → y ≠ kNQ → y ≠ kBN → y ∉ [fCap, kZn, fTL, fTE] → y ≠ kNP → y ≠ kBA →
      Γ8.get y = Γ.get y := by
    intro y h1 h2 h3 h4 h5 h6 h7
    rw [hag8 y h5, get_cons_ne _ _ _ _ h4, get_cons_ne _ _ _ _ h7, get_cons_ne _ _ _ _ h6]; exact g5 y h1 h2 h3 h4 h5
  have hbufP3 : BufOK C3 pJ bP := by
    refine ⟨hfs2.pin.1, hbufPin.al, ?_, hbufPin.plat, hbufPin.small⟩
    show pJ + bP.size / 8 < H3.length; omega
  have ePre2 : stPre s2 st2.decls = stPre s st2.decls := stPre_pins hp2 _
  show SpecR _ _ s2 (feedAll (stPre s st2.decls) bP 0 0 >>= _) _
  rw [← ePre2]
  refine parseP2_spec ra C3 (ctxOK_ctxH (ctxOK_ctxH (ctxOK_ctxH hok))) (frontOK_ctxH (frontOK_ctxH (frontOK_ctxH hf)))
    (frontCodes_ctxH (frontCodes_ctxH (frontCodes_ctxH fc))) hcF s2 Γ8 [] D (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp [rest3Vars]))
    F rb capD jN capQ pJ bP ⟨by omega, by omega, by omega, by omega, hpF⟩ hcQ1 (by omega) (by omega) (by omega)
    hFH3 hbufP3 PinX.none (pinX_none_OK _ _ _ _) st2.decls hfs2.dr
    (by rw [g8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hZb) hZn8
    (by rw [g8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hTN)
    hTL8 hTE8 hC8
    (by rw [hag8 _ (by decide)]; simp (config := {decide := true}) [T.Env.get_cons]; try rfl)
    (by rw [hag8 _ (by decide)]; simp (config := {decide := true}) [T.Env.get_cons])
    (by rw [g8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hRB)
    (by rw [g8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hCD)
    (by rw [g8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp2]; exact hZL)
    (fun st3 s3 H5 Γ9 hrun3 hag9 hfs3 => ?_)
  -- the pin file's parse, on the twin
  rw [ePre2] at hrun3
  obtain ⟨stP3, hrunP3, est3⟩ := feedAll_withPre st2.decls bP _ 0 (stInit s2) 0 s2 s3 st3 rfl
    (by rw [← stPre_eq, stPre_pins hp2]; exact hrun3)
  have hdecls3 : st3.decls = st2.decls ++ stP3.decls := by rw [est3]; try simp [withPre, stInit]
  have hbszP : bP.size < USize.size := by
    have := hbufPin.small; simp only [USize.size_eq_two_pow, hbufPin.plat.bits]; omega
  obtain ⟨hstep3, -, rP3, -, hden3⟩ := parse_twin hstep2.ok (by rw [hstep2.scratch, hstep1.scratch]; exact hoff)
    hpo2 hbszP hrunP3
  have hp3 : s3.pins = s.pins := hstep3.pins.trans hp2
  have hst13 := hst12.trans hstep3
  -- the registry back to the stream's and the prelude's records
  have hrbH5 : rb < H5.length := by have := hfs3.dr.2.2.2.1; omega
  have g9 : ∀ y, y ≠ kZ → y ≠ kR0 → y ≠ kNQ → y ≠ kBN → y ∉ [fCap, kZn, fTL, fTE] → y ≠ kNP → y ≠ kBA →
      Γ9.get y = Γ.get y := fun y h1 h2 h3 h4 h5 h6 h7 => (hag9 y h1 h2).trans (g8 y h1 h2 h3 h4 h5 h6 h7)
  have hNP9 : Γ9.get kNP = some (BitVec.ofNat 64 n2) := by
    rw [hag9 _ (by decide) (by decide), hag8 _ (by decide)]; simp (config := {decide := true}) [T.Env.get_cons]; rfl
  have hNQ9 : Γ9.get kNQ = some (BitVec.ofNat 64 nq) := by
    rw [hag9 _ (by decide) (by decide), hag8 _ (by decide), get_cons_ne _ _ _ _ (by decide),
      get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact hNQ5
  have hRB9 : Γ9.get kRB = some (cellA C rb) := by
    rw [g9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hRB
  have hRA9 : Γ9.get kRA = some (cellA C j0) := by
    rw [g9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hRA
  have hsz3 : st3.decls.size = n2 + stP3.decls.size := by rw [hdecls3]; simp [n2]
  have hps5 : PinSlots (ctxH C3 H5) F H5 (rb + n2) stP3.decls.toList := by
    have h := hfs3.dr; rw [hdecls3] at h; exact pinSlots_of_declsRel h
  show SpecR _ _ s3 (get >>= _) _
  refine specR_get ?_
  -- the pin records' count and slot base
  refine specR_loadW kPM (vv kRB) rb _ (hfs3.dr.1 : (ctxH C3 H5).H[rb]? = _) (hD' _ (by simp [rest3Vars]))
    (by simp only [sev, vv]; rw [hRB9]; rfl) ?_
  refine specR_assignI kPM (.op .sub [vv kPM, vv kNP]) (BitVec.ofNat 64 stP3.decls.size) (hD' _ (by simp [rest3Vars]))
    (by simp +decide [sev, vv, T.Env.get_cons, hNP9, hsz3, ofNat_add_sub]) ?_
  refine specR_assignI kSB (.op .add [vv kRB, .panop .mul [vv kNP, .const 8]]) (cellA C (rb + n2))
    (hD' _ (by simp [rest3Vars]))
    (by simp +decide [sev, vv, T.Env.get_cons, hNP9, hRB9]; first | exact cellA_mul8 C rb n2 | rfl) ?_
  have hRB10 : ∀ a b c, T.Env.get ((kSB, a) :: (kPM, b) :: (kPM, c) :: Γ9) kRB = some (cellA C rb) := fun a b c => by
    simp +decide [T.Env.get_cons, hRB9]
  have hNP10 : ∀ a b c, T.Env.get ((kSB, a) :: (kPM, b) :: (kPM, c) :: Γ9) kNP = some (BitVec.ofNat 64 n2) := fun a b c => by
    simp +decide [T.Env.get_cons, hNP9]
  have hNQ10 : ∀ a b c, T.Env.get ((kSB, a) :: (kPM, b) :: (kPM, c) :: Γ9) kNQ = some (BitVec.ofNat 64 nq) := fun a b c => by
    simp +decide [T.Env.get_cons, hNQ9]
  have hRA10 : ∀ a b c, T.Env.get ((kSB, a) :: (kPM, b) :: (kPM, c) :: Γ9) kRA = some (cellA C j0) := fun a b c => by
    simp +decide [T.Env.get_cons, hRA9]
  refine specR_heapStoreI (C := ctxH C3 H5) (ctxOK_ctxH (ctxOK_ctxH (ctxOK_ctxH (ctxOK_ctxH hok)))) (vv kRB) (vv kNP)
    rb hrbH5 (BitVec.ofNat 64 n2) (by simp only [sev, vv]; rw [hRB10 _ _ _]; rfl) (by simp only [sev, vv]; rw [hNP10 _ _ _]) ?_
  let H6 := H5.set rb (BitVec.ofNat 64 n2)
  have hdr6 : DeclsRel (ctxH C H6) F rb capD H6 st2.decls := by
    have h := hfs3.dr; rw [hdecls3] at h; exact declsRel_prefix h
  have hH6 : H6.length = H5.length := List.length_set ..
  -- the override pass
  refine overP_spec (C := ctxH C H6) (ctxOK_ctxH hok)
    (fun x hx => hD' x (by simp [rest3Vars, hx])) (hD' _ (by simp [rest3Vars])) (j0 := j0) (nq := nq)
    hdr6 (by omega) (by omega) (by omega) hcapD8 (hRB10 _ _ _) (hNQ10 _ _ _) (hRA10 _ _ _)
    (fun H4 Γ6 hA4 hag6 hRB6 hOW hdr4 => ?_)
  -- the records the override pass built, at con-leche's records
  let L := joinedI nq st2.decls
  have hpo3 : PinsOK s3 := hpo.mono hst13.ext hp3
  have hpp3 : PersPins s3 := hpp.mono hp3
  have hwf3 : StoreWF s3.store := hstep3.ok.wf
  have hdecls2 : st2.decls = stQ.decls ++ stP.decls := by rw [est2]; try simp [withPre, stInit]
  have htake : st2.decls.toList.take nq = stQ.decls.toList := by rw [hdecls2]; simp [nq]
  have hdrop : st2.decls.toList.drop nq = stP.decls.toList := by rw [hdecls2]; simp [nq]
  have hOW' : KeyW stP.decls.toList := by rw [← hdrop]; exact hOW
  have hQ3 : denoteDecls s3.store stQ.decls.toList = some rc.decls.toList :=
    ConRon.Bridge.Frontend.denoteDecls_ext (hstep2.trans hstep3).ext _ _ hden1
  have hP3 : denoteDecls s3.store stP.decls.toList = some rP.decls.toList :=
    ConRon.Bridge.Frontend.denoteDecls_ext hstep3.ext _ _ hdenP
  have hLd : denoteDecls s3.store L.toList =
      some ((ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).1 ++ (ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).2) := by
    show denoteDecls s3.store ((frontW (st2.decls.toList.drop nq) (st2.decls.toList.take nq)).1 ++
      (frontW (st2.decls.toList.drop nq) (st2.decls.toList.take nq)).2) = _
    rw [htake, hdrop]
    obtain ⟨f1, f2⟩ := frontW_denote hwf3 _ _ _ _ hOW' hP3 hQ3
    exact ConRon.Bridge.Frontend.denoteDecls_append f1 f2
  -- the hoist pass
  have hEB4 : ∀ j, ecell (ctxH C H4) j = ecb j := fun j => hEB j
  have hb4 : PinBlock (ctxH C H4).EH s.pins := hb
  have hpd : denoteNL s3.store s.pins.names.toList pinNames := by rw [← hp3]; exact hpo3.names
  have hzs : HzSt (ctxH C H4) s3 F (j0 + 4096) capD L.size L s.pins :=
    ⟨ctxOK_ctxH hok, (foldCodes_ctxH hc H4).ic.kc.cbk.bi.pz.mx, hstep3.ok, hdr4, rfl, hcapD8,
      fun k hk x hx => (exprsOf_denote (decl_getD hLd hk)).1 x hx |>.elim fun e ⟨_, he⟩ => ⟨e, he⟩,
      fun k hk h hh => by
        obtain ⟨nm, -, hn⟩ := (denoteNList_mem (ConRon.Bridge.Frontend.declNames_denote (decl_getD hLd hk))).1 h hh
        exact ⟨nm, hn⟩, hEB4, hb4, hpo.ready⟩
  refine hoistP_spec (C0 := ctxH C H4) (fun x hx => hD' x (by simp [rest3Vars, hx])) hzs hRB6 hHB hHN
    (fun H8 Γ7 hlen8 hkept8 hag7 hdr8 => ?_)
  -- the fold, over the hoisted registry, at the pin file's pin sets
  let L' := (hoistI s3.store s.pins.names L).toArray
  have hLd' : denoteDecls s3.store L'.toList = some (ConLeche.Frontend.hoistNatOpGround ConLeche.Declaration.usedConsts
      ((ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).1 ++
        (ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).2).toArray).1.toList := by
    simp only [L', List.toList_toArray]; exact hoistI_denote hwf3 hpd (by simpa using hLd)
  have hd : ∀ k (hk : k < L'.size), (denoteDecl s3.store L'[k]).isSome :=
    fun k hk => denoteDecls_isSome hLd' _ (by simp)
  have hlen : L'.size < 2 ^ 62 := by
    have h1 : L'.size ≤ capD := hdr8.2.1
    have := hcapD8; omega
  let stF : StateD := { st3 with decls := L' }
  have hH4l : H4.length = H6.length := hA4.1
  have hA8 : ∀ c, c < j0 + 4096 → H8[c]? = H6[c]? := fun c hc => by
    rw [hkept8 c (by show c < H4.length; rw [hH4l, hH6]; have := hfs3.dr.2.2.2.1; omega) (Or.inl (by omega))]
    exact hA4.2 c (Or.inl hc)
  have hK8 : KeepsAbove F H6 H8 := fun c hc v hv => by
    have hc6 : c < H6.length := lt_of_get hv
    rw [hkept8 c (by show c < H4.length; rw [hH4l]; exact hc6) (Or.inr (by omega))]
    show H4[c]? = some v
    rw [hA4.2 c (Or.inr (by omega))]; exact hv
  have htbl : ∀ {k : IdxKind} {j : Nat} {tbl : ConLeche.Frontend.IdTable (Idx k)}, TblRel H5 j capQ tbl →
      j + capQ ≤ rb → TblRel H8 j capQ tbl :=
    fun {_} {j} {_} h hj => ⟨fun i hi => by
      rw [hA8 _ (by omega)]; show (H5.set rb _)[j + i]? = _
      rw [List.getElem?_set, ite_eq_right (by omega)]; exact h.1 i hi, h.2⟩
  have hfsF : FrontSt (ctxH C H8) F (j0 + 4096) capD jN (jN + capQ) (jN + 2 * capQ) capQ (j0 + 4096 + 1 + capD)
      ByteArray.empty PinX.none (ctxH C H8).H stF := by
    refine ⟨⟨⟨by omega, by omega, by omega, Nat.le_refl _, by simp; omega⟩, by omega, by omega, by omega, by omega,
      by omega⟩, htbl hfs3.tN (by omega), htbl hfs3.tL (by omega), htbl hfs3.tE (by omega), hdr8, ?_,
      pinX_none_OK _ _ _ _⟩
    refine ⟨fun i hi => absurd hi (by simp), hal2, ?_, ⟨hbuf.plat.bits, by simp, by simp⟩, by simp⟩
    show j0 + 4096 + 1 + capD + 0 / 8 < H8.length
    have hF8 : F ≤ H8.length := by
      have := hfs3.dr.2.2.2.1; have : H4.length ≤ H8.length := hlen8; rw [hH4l, hH6] at this; omega
    exact Nat.lt_of_lt_of_le (by omega) hF8
  have hval : ∀ d ∈ L'.toList, ConPanqueque.Bridge.IsFrontDecl s3.pins d := by
    rw [hp3, hp0]; exact declsRel_value hdr8
  have hokC : CtxOK (ctxH C H8) := ctxOK_ctxH hok
  have hcC : FoldCodes .verified (ctxH C H8) := foldCodes_ctxH hc H8
  have hfC : FrontOK (ctxH C H8) := frontOK_ctxH hf
  have hsC : (ctxH C H8).side = false := hs
  have hplC : (ctxH C H8).saved = none := hpl
  have hfeC : (ctxH C H8).fe = feStart (ctxH C H8).pins := hfe
  have hA3 : denoteN s3.store.ns default = some .anonymous := ConRon.Bridge.denoteN_ext hA hst13.ext
  have hDC : ∀ x ∈ [kN0, kR1], x ∈ D := fun x hx => hD' x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp [rest3Vars])
  have hRB7 : Γ7.get kRB = some (cellA (ctxH C H8) (j0 + 4096)) := by rw [hag7 _ (by decide)]; exact hRB6
  have hdrop3 : st3.decls.toList.drop st2.decls.size = stP3.decls.toList := by rw [hdecls3]; simp
  obtain ⟨pinsP, hpinsD⟩ : ∃ pinsP, PinsDenote s3.store (pinsOf s3.store st2 st3) pinsP := by
    unfold pinsOf; rw [hdrop3]
    cases hdec : decodePinsI s3.store stP3.decls.toList with
    | none => exact ⟨[], trivial⟩
    | some ips =>
      obtain ⟨ps, -, hps⟩ := decodePinsI_denote s3.store _ _ hden3 ips hdec
      exact ⟨ps, hps⟩
  -- the pin sets, decoded into the value heap
  have hcapS : n2 + stP3.decls.size ≤ capD := by rw [← hsz3]; exact hfs3.dr.2.1
  have hFr : rb + 1 + capD ≤ F := hfs3.dr.2.2.1
  have hps6 : PinSlots (ctxH C H6) F H6 (rb + n2) stP3.decls.toList :=
    pinSlots_keep hps5 (fun k hk => by
        show (H5.set rb _)[_]? = _; rw [List.getElem?_set_ne (by omega)])
      (fun c hc v hv => by show (H5.set rb _)[c]? = _; rw [List.getElem?_set_ne (by omega)]; exact hv)
  have hps8 : PinSlots (ctxH C H8) F H8 (rb + n2) stP3.decls.toList :=
    pinSlots_keep hps6 (fun k hk => by simp at hk; rw [hA8 _ (by omega)]) hK8
  have hRR := regRd_of_pinSlots hps8
  have hm : stP3.decls.toList.length < 2 ^ 61 := by simp; omega
  have hSB7 : Γ7.get kSB = some (cellA C (rb + n2)) := by
    rw [hag7 _ (by decide), hag6 _ (by decide)]; simp +decide [T.Env.get_cons]
  have hPM7 : Γ7.get kPM = some (BitVec.ofNat 64 stP3.decls.size) := by
    rw [hag7 _ (by decide), hag6 _ (by decide)]; simp +decide [T.Env.get_cons]
  refine ConPanqueque.T.WC.specR_callPure (C := ctxH C H8) kPS fSets setParams [vv kSB, vv kPM, .const 0] (setsBody (ctxH C H8))
    [cellA C (rb + n2), BitVec.ofNat 64 stP3.decls.toList.length, BitVec.ofNat 64 0]
    (decSetsI s3.store stP3.decls.toList 0) (by decide) rfl (hD' _ (by simp [rest3Vars])) hcC.dec.sets
    ⟨by simp only [sev, vv]; rw [hSB7], by simp only [sev, vv]; rw [hPM7]; simp, rfl, trivial⟩
    (PostSets (ctxH C H8)) (fun r w _ H' => ∃ ps, r = some ps ∧ SetsRep C.HB H' w ps)
    (fun r w s' st ⟨ps, hr', H', hp', hl', hsr⟩ => ⟨H', hp', ⟨ps, hr', hl'⟩, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu setParams _ rfl hlk)
      (sets_spec (ctxH C H8) hokC hcC.dec (rb + n2) stP3.decls.toList hm 0 H8 s3 (List.prefix_refl _) hRR
        (by omega)))
    (fun wPS H7 hp7 ⟨ps, hps, hrep⟩ => ?_)
  have hpinsEq : pinsOf s3.store st2 st3 = ps := by
    unfold pinsOf; rw [hdrop3, decSetsI_decode s3.store _ hA3 (denoteDecls_isSome hden3) ps hps]; rfl
  have hfsF7 := frontSt_prefix (C := C) H8 hfsF hp7
  have hFC' := hFC (pinsOf s3.store st2 st3) H7 s3 ((kPS, wPS) :: Γ7) stF _ _ _ _ _ _ _ _ _ _ wPS pinsP hfsF7 hd hlen
    (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hRB7) (by simp [T.Env.get_cons]) hA3 hpo3 hpp3
    hpinsD (Or.inr (by rw [hpinsEq]; exact hrep))
  have hdecI : ∃ ips, decodePinsI s3.store (st3.decls.toList.drop st2.decls.size) = some ips :=
    ⟨ps, by rw [hdrop3]; exact decSetsI_decode s3.store _ hA3 (denoteDecls_isSome hden3) ps hps⟩
  rw [hp3]
  have e : hoistI s3.store s3.pins.names (joinedI stQ.decls.size st2.decls) = L'.toList := by
    simp only [L', List.toList_toArray, hp3]; rfl
  refine specR_mono (specR_run hFC') (fun t ht => ht)
    (fun a w s4 t ⟨hm, hq⟩ => ⟨stQ, s1, st2, s2, st3, s3, hrun1, hrun2, hrun3, hOW,
      fun d hd => hval d (by simp only [L', List.toList_toArray]; rw [← hp3]; exact hd), hdecI,
      by rw [e]; exact hm, by rw [e]; exact hq⟩)

/-- **`main_spec3`**: the program with the fold's call, against the bracketed fold's twin. -/
theorem main_spec3 (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx)
    (hok : CtxOK C) (hf : FrontOK C) (hsl : ScrLay C) (fc : FrontCodes σ C) (hc : FoldCodes .verified C)
    (hs : C.side = false) (hpl : C.saved = none) (hfe : C.fe = feStart C.pins)
    (hcF : C.code.lookup fFeed = some (feedPs.map (fun p => (p, ShapeHOL.one)), prologue feedL feedCore, .one))
    (hEB : ∀ j, ecell C j = ecb j) {Cp : Ctx} (hHB : Cp.HB = C.HB) (hHN : Cp.HN = C.HN)
    (s : AState) (hst : StateOK s) (hoff : s.store.scratchOn = false) (hpo : PinsOK s)
    (hpp : PersPins s) (hpins : PinsDenote s.store [] []) (hA : denoteN s.store.ns default = some .anonymous)
    (hb : PinBlock C.EH s.pins)
    (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ rest3Vars, x ∈ D)
    {F rb capD jN cap j0 capM : Nat} {b : ByteArray}
    (hfl : FrontLay F rb capD jN (jN + cap) (jN + 2 * cap) cap (j0 + 1) b) (hcap1 : 1 ≤ cap)
    (hcapN : cap ≤ ConPanqueque.Scan.natCap) (hcap8 : 8 * cap < 2 ^ 64)
    (hcapM1 : 1 ≤ capM) (hcapMr : jN + 3 * capM ≤ rb) (hcapMN : capM ≤ ConPanqueque.Scan.natCap)
    (hlayP : j0 + 4096 + 2 + capD ≤ F) (hcapD8 : 8 * (j0 + 4096 + 1 + capD) < 2 ^ 64) (hFH : F ≤ C.H.length)
    (hbuf : BufOK C (j0 + 1) b)
    (pJ : Nat) (bP : ByteArray) (hbufPin : BufOK C pJ bP) (hpJ : j0 + 1 + 1963 ≤ pJ)
    (hpF : pJ + bP.size / 8 + 1 ≤ F)
    (hZb : Γ.get kZb = some (cellA C jN)) (hZn : Γ.get kZn = some (BitVec.ofNat 64 (3 * cap)))
    (hTN : Γ.get fTN = some (cellA C jN)) (hTL : Γ.get fTL = some (cellA C (jN + cap)))
    (hTE : Γ.get fTE = some (cellA C (jN + 2 * cap))) (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hBA : Γ.get kBA = some (cellA C (j0 + 1))) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hRB : Γ.get kRB = some (cellA C rb)) (hCD : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hZL : Γ.get kZL = some (Enc.idxW s.pins.zeroLevel)) (hRA : Γ.get kRA = some (cellA C j0))
    (hPA : Γ.get kPA = some (cellA C pJ)) (hPN : Γ.get kPN = some (BitVec.ofNat 64 bP.size))
    (hal2 : (cellA C (j0 + 4096 + 1 + capD)).toNat % 8 = 0) (hbi : ConPanqueque.T.Decl.BasisInv C) :
    SpecR (Inv (σ := σ) C s Γ M D) (mainP3 Cp capM) s (twin3 s b bP) (Post3 s b bP) :=
  main_spec3G ra C hok hf hsl fc hc hs hpl hfe hcF hEB hHB hHN s hst hoff hpo hpp hpins hA hb Γ M D hD hfl hcap1 hcapN
    hcap8 hcapM1 hcapMr hcapMN hlayP hcapD8 hFH hbuf pJ bP hbufPin hpJ hpF hZb hZn hTN hTL hTE hC hBA hBN hRB hCD hZL
    hRA hPA hPN hal2 hbi (foldCallP (vv kPS)) (ConPanqueque.Bridge.checkDeclsPureB .verified)
    (fun _ _ _ _ _ _ _ => True) (foldFC ra C hok hf hsl hc hs hpl hfe D hD hbi)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T ConPanqueque.T.Decl ConPanqueque.Start

variable {σ : Type}

/-- The verdict the program's return carries: con-leche parses the input, its built-in prelude
parses, and its pure fold accepts the input prepared with that prelude, at a pin list that is empty
or decoded from the pin file's parse (con-leche's theorems hold at every pin list). -/
def Verdict3 (b bP : ByteArray) : Prop :=
  ∃ rc, ConLeche.Frontend.parseBytes b = .ok rc ∧ ∃ pre, ConLeche.Frontend.builtinPreludeE = .ok pre ∧
    ∃ pins, (pins = [] ∨ ∃ rP, ConLeche.Frontend.parseBytes bP = .ok rP ∧ decodePins rP.decls.toList = some pins) ∧
    ∃ E, ConLeche.PureRun pins (ConLeche.Frontend.preparePrelude pre rc.decls).toList ConLeche.Env.empty E

/-- **From the twin's run to con-leche's verdict.** -/
theorem post3_verdict {s : AState} (hst : StateOK s) (hoff : s.store.scratchOn = false) (hpo : PinsOK s)
    (hpp : PersPins s) (hpins : PinsDenote s.store [] []) {b bP : ByteArray} (hsz : b.size < USize.size)
    (hszP : bP.size < USize.size)
    {a : IFEnv} {w : BitVec 64} {s4 : AState} {t : PState σ} (h : Post3 s b bP a w s4 t) : Verdict3 b bP := by
  obtain ⟨stQ, s1, st2, s2, st3, s3, hrun1, hrun2, hrun3, hOW, hval, -, hm, -⟩ := h
  obtain ⟨hstep1, -, rc, hrc, hden1⟩ := parse_twin hst hoff hpo hsz hrun1
  have hp1 : s1.pins = s.pins := hstep1.pins
  obtain ⟨stP, hrunP, est2⟩ := feedAll_withPre stQ.decls preBytes _ 0 (stInit s1) 0 s1 s2 st2 rfl
    (by rw [← stPre_eq, stPre_pins hp1]; exact hrun2)
  have hbs := preBytes_size
  obtain ⟨hstep2, -, rP, hrP, hdenP⟩ := parse_twin hstep1.ok (by rw [hstep1.scratch]; exact hoff)
    (hpo.mono hstep1.ext hstep1.pins) (by rw [hbs]; exact Nat.lt_of_lt_of_le (by decide) USize.le_size) hrunP
  have hp2 : s2.pins = s.pins := hstep2.pins.trans hp1
  have hst12 := hstep1.trans hstep2
  have hpo2 : PinsOK s2 := hpo.mono hst12.ext hp2
  -- the pin file's parse
  obtain ⟨stP3, hrunP3, est3⟩ := feedAll_withPre st2.decls bP _ 0 (stInit s2) 0 s2 s3 st3 rfl
    (by rw [← stPre_eq, stPre_pins hp2]; exact hrun3)
  obtain ⟨hstep3, -, rP3, hrP3, hden3⟩ := parse_twin hstep2.ok (by rw [hstep2.scratch, hstep1.scratch]; exact hoff)
    hpo2 hszP hrunP3
  have hp3 : s3.pins = s.pins := hstep3.pins.trans hp2
  have hst13 := hst12.trans hstep3
  have hpo3 : PinsOK s3 := hpo.mono hst13.ext hp3
  have hwf3 : StoreWF s3.store := hstep3.ok.wf
  let nq := stQ.decls.size
  have hdecls2 : st2.decls = stQ.decls ++ stP.decls := by rw [est2]; try simp [withPre, stInit]
  have hdecls3 : st3.decls = st2.decls ++ stP3.decls := by rw [est3]; try simp [withPre, stInit]
  have hdrop3 : st3.decls.toList.drop st2.decls.size = stP3.decls.toList := by rw [hdecls3]; simp
  have htake : st2.decls.toList.take nq = stQ.decls.toList := by rw [hdecls2]; simp [nq]
  have hdrop : st2.decls.toList.drop nq = stP.decls.toList := by rw [hdecls2]; simp [nq]
  have hOW' : KeyW stP.decls.toList := by rw [← hdrop]; exact hOW
  have hQ3 : denoteDecls s3.store stQ.decls.toList = some rc.decls.toList :=
    ConRon.Bridge.Frontend.denoteDecls_ext (hstep2.trans hstep3).ext _ _ hden1
  have hP3 : denoteDecls s3.store stP.decls.toList = some rP.decls.toList :=
    ConRon.Bridge.Frontend.denoteDecls_ext hstep3.ext _ _ hdenP
  have eJ : joinedI nq st2.decls =
      ((frontW stP.decls.toList stQ.decls.toList).1 ++ (frontW stP.decls.toList stQ.decls.toList).2).toArray := by
    simp only [joinedI]; rw [htake, hdrop]
  have hLd0 : denoteDecls s3.store ((frontW stP.decls.toList stQ.decls.toList).1 ++
      (frontW stP.decls.toList stQ.decls.toList).2).toArray.toList =
      some ((ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).1 ++ (ConLeche.Frontend.frontSpec rP.decls.toList rc.decls.toList).2) := by
    obtain ⟨f1, f2⟩ := frontW_denote hwf3 _ _ _ _ hOW' hP3 hQ3
    simpa using ConRon.Bridge.Frontend.denoteDecls_append f1 f2
  have hLd := hoistI_denote hwf3 hpo3.names hLd0
  rw [eJ] at hval hm
  -- the pin sets the fold ran at
  obtain ⟨pinsP, hpd, hdisj⟩ : ∃ pinsP, PinsDenote s3.store (pinsOf s3.store st2 st3) pinsP ∧
      (pinsP = [] ∨ ∃ rP', ConLeche.Frontend.parseBytes bP = .ok rP' ∧ decodePins rP'.decls.toList = some pinsP) := by
    unfold pinsOf; rw [hdrop3]
    cases hdec : decodePinsI s3.store stP3.decls.toList with
    | none => exact ⟨[], trivial, Or.inl rfl⟩
    | some ips =>
      obtain ⟨ps, hps, hpsd⟩ := decodePinsI_denote s3.store _ _ hden3 ips hdec
      exact ⟨ps, hpsd, Or.inr ⟨rP3, hrP3, hps⟩⟩
  have hacc := ConPanqueque.Bridge.seq_bridgeB' hstep3.ok hpo3 (hpp.mono hp3) hpd hLd
    (fun pd h => ConPanqueque.Bridge.isChecked_of_front hpo3 (hval pd h)) hm
  obtain ⟨pre, hpre, E, hE⟩ := final_verdict hwf3 hpo3.names hrP hQ3 hP3 hOW' hLd hacc
  exact ⟨rc, hrc, pre, hpre, pinsP, hdisj, E, hE⟩

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T ConPanqueque.T.Decl ConPanqueque.Start

variable {σ : Type}

/-- The program after the reads: the two length guards, the stream's tables, then `mainP3`. -/
def restP3G (fcP : ProgHOL 64) (Cp : Ctx) (capM : Nat) : ProgHOL 64 :=
  .seq (.assign .local kBN (.load .one (vv kRA)))
    (.ite (.cmp .lower (vv kBN) (vv kRM))
      (.seq (.assign .local kPN (.load .one (vv kRP)))
        (.ite (.cmp .lower (vv kPN) (vv kRPM))
          (.seq (.assign .local kBA (.op .add [vv kRA, .const 8]))
            (.seq (.assign .local kPA (.op .add [vv kRP, .const 8])) (capP capM (mainP3G fcP Cp capM)))) hang)) hang)

def restP3 (Cp : Ctx) (capM : Nat) : ProgHOL 64 := restP3G (foldCallP (vv kPS)) Cp capM

theorem cellA_toNat_add (C : Ctx) (j k : Nat) (hov : (cellA C j).toNat + 8 * k < 2 ^ 64) :
    (cellA C (j + k)).toNat = (cellA C j).toNat + 8 * k := by
  rw [cellA_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 8 * k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hov]

/-- A byte write leaves the cells past its last one. -/
theorem writeH_out (H : List (BitVec 64)) (A0 : BitVec 64) (j0 : Nat) :
    ∀ (a : Nat) (xs : List (BitVec 8)) (c : Nat), j0 + (a + xs.length + 7) / 8 ≤ c →
      (writeH H A0 j0 a xs)[c]? = H[c]?
  | _, [], _, _ => rfl
  | a, x :: xs, c, hc => by
    simp only [List.length_cons] at hc
    simp only [writeH]
    rw [List.getElem?_set, ite_eq_right (by omega)]
    exact writeH_out H A0 j0 (a + 1) xs c (by omega)

theorem bufOK_above {C : Ctx} {H H' : List (BitVec 64)} {j : Nat} {b : ByteArray} (h : BufOK (ctxH C H) j b)
    (hl : H'.length = H.length) (hc : ∀ c, j ≤ c → H'[c]? = H[c]?) : BufOK (ctxH C H') j b := by
  refine ⟨fun i hi => ?_, h.al, ?_, h.plat, h.small⟩
  · obtain ⟨w, hw, hb⟩ := h.pk i hi
    have hw' : H[j + i / 8]? = some w := hw
    exact ⟨w, show H'[j + i / 8]? = some w by rw [hc _ (by omega)]; exact hw', hb⟩
  · have := h.len; simp only [ctxH] at this ⊢; omega

/-- **The program after the reads**, against the twin's run on the inputs the reads' bytes carry:
the stream's `Ls` words from cell `j0`, the pin file's `LwP` words from cell `j0 + Ls`. -/
theorem rest_spec3G (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx)
    (hok : CtxOK C) (hf : FrontOK C) (hsl : ScrLay C) (fc : FrontCodes σ C) (hc : FoldCodes .verified C)
    (hs : C.side = false) (hpl : C.saved = none) (hfe : C.fe = feStart C.pins)
    (hcF : C.code.lookup fFeed = some (feedPs.map (fun p => (p, ShapeHOL.one)), prologue feedL feedCore, .one))
    (hEB : ∀ j, ecell C j = ecb j) {Cp : Ctx} (hHB : Cp.HB = C.HB) (hHN : Cp.HN = C.HN)
    (s : AState) (hst : StateOK s) (hoff : s.store.scratchOn = false) (hpo : PinsOK s)
    (hpp : PersPins s) (hpins : PinsDenote s.store [] []) (hA : denoteN s.store.ns default = some .anonymous)
    (hb : PinBlock C.EH s.pins)
    (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ rest3Vars ++ [kBA], x ∈ D)
    (rb capD jN capM j0 Ls LwP : Nat)
    (hcapM1 : 1 ≤ capM) (hcapMr : jN + 3 * capM ≤ rb) (hcapMN : capM ≤ ConPanqueque.Scan.natCap)
    (hbuf0 : rb + 1 + capD ≤ j0 + 1) (hLs : 4096 + 2 + capD ≤ Ls) (hcells : j0 + Ls + LwP ≤ C.H.length)
    (hL16 : 16 ≤ 8 * LwP) (h59 : 8 * (Ls + LwP) < 2 ^ 59)
    (hal : (cellA C j0).toNat % 8 = 0) (hov : (cellA C j0).toNat + 8 * (Ls + LwP) + 8 < 2 ^ 64)
    (hbits : System.Platform.numBits = 64) (hcapD8 : 8 * (j0 + 4096 + 1 + capD) < 2 ^ 64)
    (hal2 : (cellA C (j0 + 4096 + 1 + capD)).toNat % 8 = 0)
    (hZb : Γ.get kZb = some (cellA C jN)) (hTN : Γ.get fTN = some (cellA C jN))
    (hRB : Γ.get kRB = some (cellA C rb)) (hCD : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hZL : Γ.get kZL = some (Enc.idxW s.pins.zeroLevel))
    (hRA : Γ.get kRA = some (cellA C j0)) (hRM : Γ.get kRM = some (BitVec.ofNat 64 (8 * Ls - 16)))
    (hRP : Γ.get kRP = some (cellA C (j0 + Ls))) (hRPM : Γ.get kRPM = some (BitVec.ofNat 64 (8 * LwP - 16)))
    (nb : List (BitVec 8)) (hl : nb.length = 8 * Ls) (nbP : List (BitVec 8)) (hlP : nbP.length = 8 * LwP)
    (Hb : List (BitVec 64)) (hHb : Hb.length = C.H.length)
    (hH : C.H = writeH (writeH Hb (cellA C (j0 + Ls)) (j0 + Ls) 0 nbP) (cellA C j0) j0 0 nb)
    (hbi : ConPanqueque.T.Decl.BasisInv C)
    {α : Type} (fcP : ProgHOL 64) (Tw : List INatOpPinSet → List IDeclaration → AM α)
    (Q : List INatOpPinSet → List IDeclaration → AState → α → BitVec 64 → AState → PState σ → Prop)
    (hFC : FCSpec (σ := σ) C D fcP Tw Q) :
    SpecR (Inv (σ := σ) C s Γ M D) (restP3G fcP Cp capM) s
      (twin3G Tw s (inputOf nb (leNat (nb.take 8))) (inputOf nbP (leNat (nbP.take 8))))
      (Post3G Tw Q s (inputOf nb (leNat (nb.take 8))) (inputOf nbP (leNat (nbP.take 8)))) := by
  have hD' : ∀ x, x ∈ rest3Vars ++ [kBA] → x ∈ D := hD
  have hj0 : j0 < C.H.length := by omega
  have hjP : j0 + Ls < C.H.length := by omega
  have hoP : (cellA C (j0 + Ls)).toNat = (cellA C j0).toNat + 8 * Ls := cellA_toNat_add C j0 Ls (by omega)
  have halP : (cellA C (j0 + Ls)).toNat % 8 = 0 := by rw [hoP]; omega
  -- the pin file's bytes, at the image the pin read wrote
  have hP1 := header_value Hb (cellA C (j0 + Ls)) (j0 + Ls) halP nbP (by omega) (by rw [hHb]; omega) (by omega)
  have hbufP0 : ∀ n, n + 16 ≤ 8 * LwP →
      BufOK (ctxH C (writeH Hb (cellA C (j0 + Ls)) (j0 + Ls) 0 nbP)) (j0 + Ls + 1) (inputOf nbP n) := by
    intro n hn
    exact bufOK_of_read (ctxH C Hb) (j0 + Ls) LwP halP (by show j0 + Ls + LwP ≤ Hb.length; omega)
      (by show (cellA C (j0 + Ls)).toNat + 8 * LwP < 2 ^ 64; omega) (by omega) hbits nbP hlP n hn
  have hHpl : (writeH Hb (cellA C (j0 + Ls)) (j0 + Ls) 0 nbP).length = C.H.length := by
    rw [writeH_length]; exact hHb
  generalize writeH Hb (cellA C (j0 + Ls)) (j0 + Ls) 0 nbP = Hp at hH hP1 hbufP0 hHpl
  have hout : ∀ c, j0 + Ls ≤ c → C.H[c]? = Hp[c]? := fun c hc => by
    rw [hH]; exact writeH_out Hp (cellA C j0) j0 0 nb c (by rw [hl]; omega)
  unfold restP3G
  refine specR_heapLoadI kBN (vv kRA) j0 hj0 (hD' _ (by simp [rest3Vars])) (by simpa [sev, vv] using hRA) ?_
  let w := C.H[j0]
  have hwv : w.toNat = leNat (nb.take 8) := by
    have := header_value Hp (cellA C j0) j0 hal nb (by omega) (by rw [hHpl]; omega) (by omega)
    rw [← hH, List.getElem?_eq_getElem hj0, Option.getD_some] at this; exact this
  have hw : w = BitVec.ofNat 64 w.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine specR_ifI _ _ (sev_lower _ (vv kBN) (vv kRM) w.toNat (8 * Ls - 16)
    (by simp (config := {decide := true}) only [sev, vv, T.Env.get_cons, ite_true]; exact congrArg some hw)
    (by simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide)]; exact hRM) w.isLt (by omega))
    (fun h1 => ?_) (fun _ => specR_hangI)
  have hgd : w.toNat < 8 * Ls - 16 := bw_ne0' h1
  refine specR_heapLoadI kPN (vv kRP) (j0 + Ls) hjP (hD' _ (by simp [rest3Vars]))
    (by simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide)]; exact hRP) ?_
  let wP := C.H[j0 + Ls]
  have hwPv : wP.toNat = leNat (nbP.take 8) := by
    rw [← hout _ (Nat.le_refl _), List.getElem?_eq_getElem hjP, Option.getD_some] at hP1; exact hP1
  have hwP : wP = BitVec.ofNat 64 wP.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine specR_ifI _ _ (sev_lower _ (vv kPN) (vv kRPM) wP.toNat (8 * LwP - 16)
    (by simp (config := {decide := true}) only [sev, vv, T.Env.get_cons, ite_true]; exact congrArg some hwP)
    (by simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact hRPM)
    wP.isLt (by omega))
    (fun h2 => ?_) (fun _ => specR_hangI)
  have hgP : wP.toNat < 8 * LwP - 16 := bw_ne0' h2
  refine specR_assignI kBA (.op .add [vv kRA, .const 8]) (cellA C (j0 + 1)) (hD' _ (by simp)) (by
      simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), hRA]
      rw [show cellA C (j0 + 1) = cellA C j0 + BitVec.ofNat 64 (8 * 1) from cellA_add C j0 1]; rfl) ?_
  refine specR_assignI kPA (.op .add [vv kRP, .const 8]) (cellA C (j0 + Ls + 1)) (hD' _ (by simp [rest3Vars])) (by
      simp only [sev, vv]; rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide),
        get_cons_ne _ _ _ _ (by decide), hRP]
      rw [show cellA C (j0 + Ls + 1) = cellA C (j0 + Ls) + BitVec.ofNat 64 (8 * 1) from cellA_add C (j0 + Ls) 1]
      rfl) ?_
  let n := w.toNat
  let b := inputOf nb n
  let nP := wP.toNat
  let bP := inputOf nbP nP
  have hbsz : b.size = n := inputOf_size nb _ (by omega)
  have hbPsz : bP.size = nP := inputOf_size nbP _ (by omega)
  have hbuf : BufOK C (j0 + 1) b := by
    have := bufOK_of_read (ctxH C Hp) j0 Ls hal (by show j0 + Ls ≤ Hp.length; omega)
      (by simp only [cellA_ctxH]; omega) (by omega) hbits nb hl n (by omega)
    rw [show ctxH (ctxH C Hp) (writeH (ctxH C Hp).H (cellA (ctxH C Hp) j0) j0 0 nb) = C from by
      rw [ctxH_ctxH]; show ctxH C (writeH Hp (cellA C j0) j0 0 nb) = C; rw [← hH, ctxH_self]] at this
    exact this
  have hbufPin : BufOK C (j0 + Ls + 1) bP := by
    have := bufOK_above (hbufP0 nP (by omega)) (H' := C.H) hHpl.symm (fun c hc => hout c (by omega))
    rwa [ctxH_self] at this
  refine capP_spec (C := C) (fun x hx => hD' x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [rest3Vars]))
    capM n jN (by omega) hcapM1 (by have := hcapD8; omega)
    (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]
        simp (config := {decide := true}) [T.Env.get_cons]; exact hw)
    (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide),
        get_cons_ne _ _ _ _ (by decide)]; exact hTN)
    (fun Γ4 hag4 hC4 hZn4 hTL4 hTE4 => ?_)
  let cap := capOf capM n
  have hcap1 : 1 ≤ cap := by simp only [cap, capOf]; split <;> omega
  have hcapM : cap ≤ capM := by simp only [cap, capOf]; split <;> omega
  have g4 : ∀ y, y ∉ [fCap, kZn, fTL, fTE] → y ≠ kPA → y ≠ kBA → y ≠ kPN → y ≠ kBN → Γ4.get y = Γ.get y := by
    intro y h1 h2 h3 h4 h5
    rw [hag4 y h1, get_cons_ne _ _ _ _ h2, get_cons_ne _ _ _ _ h3, get_cons_ne _ _ _ _ h4, get_cons_ne _ _ _ _ h5]
  rw [show leNat (nb.take 8) = n from hwv.symm, show leNat (nbP.take 8) = nP from hwPv.symm]
  exact main_spec3G ra C hok hf hsl fc hc hs hpl hfe hcF hEB hHB hHN s hst hoff hpo hpp hpins hA hb Γ4 M D
    (fun x hx => hD' x (List.mem_append_left _ hx))
    (F := j0 + Ls + LwP) (cap := cap) (j0 := j0) (capM := capM) ⟨by omega, by omega, by omega, hbuf0, by rw [hbsz]; omega⟩
    hcap1 (by omega) (by omega) hcapM1 hcapMr hcapMN (by omega) hcapD8 (by omega) hbuf
    (j0 + Ls + 1) bP hbufPin (by omega) (by rw [hbPsz]; omega)
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hZb) hZn4
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hTN) hTL4 hTE4 hC4
    (by rw [hag4 _ (by decide), get_cons_ne _ _ _ _ (by decide)]; simp (config := {decide := true}) [T.Env.get_cons])
    (by rw [hag4 _ (by decide), hbsz, get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide),
          get_cons_ne _ _ _ _ (by decide)]; simp (config := {decide := true}) [T.Env.get_cons]; exact hw)
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hRB)
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hCD)
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hZL)
    (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hRA)
    (by rw [hag4 _ (by decide)]; simp (config := {decide := true}) [T.Env.get_cons])
    (by rw [hag4 _ (by decide), hbPsz, get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]
        simp (config := {decide := true}) [T.Env.get_cons]; exact hwP)
    hal2 hbi fcP Tw Q hFC

end ConPanqueque.Prelude
