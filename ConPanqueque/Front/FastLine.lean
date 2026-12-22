import ConPanqueque.Front.Apply
import ConPanqueque.Front.FastApp

/-! # The fast paths for app, forallE and lam lines

`applyLineF` tries `fastApp`, `fastAll`, `fastLam` (`fastTryP`) and the let pair (`fastLetTryP`) in turn; on a match, a line function
(`line7f`, `line9f`, `line8f`) interns the expression from the matched numbers with no rescan; otherwise the
general `applyLineP`.  `specR_fastTry` is one try's refinement; `applyLineF_spec` refines `applyLine` as
`applyLine_spec` does. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan ConPanqueque.Scan.FA

variable {σ : Type}

def lineVsF (C : Ctx) (jN jL jE cap : Nat) (wi wf wa : BitVec 64) (bufJ bsz rb capD : Nat) : List (BitVec 64) :=
  [cellA C jN, cellA C jL, cellA C jE, BitVec.ofNat 64 cap, wi, wf, wa, cellA C bufJ, BitVec.ofNat 64 bsz,
    cellA C rb, BitVec.ofNat 64 capD]

abbrev lineEnvF (C : Ctx) (jN jL jE cap : Nat) (wi wf wa : BitVec 64) (bufJ bsz rb capD : Nat) : Env :=
  ctxEnv C ++ linePs.zip (lineVsF C jN jL jE cap wi wf wa bufJ bsz rb capD)

theorem fastCoreG_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (fn : MlS) (rmk : Nat → Nat → ConLeche.Frontend.ExprRec → Prop)
    (s : AState) (st : StateD) (jN jL jE cap rb capD : Nat) (hrel : TblRel C.H jE cap st.exprs)
    (hcap : 8 * cap < 2 ^ 64) (bufJ bsz : Nat) (e f a : Nat) (he : e < natCap) (hf : f < natCap) (ha : a < natCap)
    (hex : ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat), i < 2 ^ 64 → a < 2 ^ 64 →
      b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) → ∀ r, rmk a b r →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fn) s (parseExprEntryD st i r) (ExPost C jE cap st i))
    (r : ConLeche.Frontend.ExprRec) (hr : rmk f a r) :
    SpecR (Inv (σ := σ) C s (lineEnvF C jN jL jE cap (BitVec.ofNat 64 e) (BitVec.ofNat 64 f) (BitVec.ofNat 64 a)
      bufJ bsz rb capD) [] (ctxLocals ++ binL)) (fastCoreG fn) s (parseExprEntryD st e r) (ExPost C jE cap st e) := by
  have hN := natCap_lt
  let Γ := lineEnvF C jN jL jE cap (BitVec.ofNat 64 e) (BitVec.ofNat 64 f) (BitVec.ofNat 64 a) bufJ bsz rb capD
  have gU : Γ.get fU = some (BitVec.ofNat 64 f) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gP : Γ.get kPos = some (BitVec.ofNat 64 a) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gI : Γ.get fI = some (BitVec.ofNat 64 e) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gTE : Γ.get fTE = some (cellA C jE) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gC : Γ.get fCap = some (BitVec.ofNat 64 cap) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  refine specR_declAdd fU _ gU ?_
  unfold fastCoreG
  refine specR_assignI fV2 (vv kPos) (BitVec.ofNat 64 a) (by simp +decide [binL, ctxLocals]) (by simpa [sev, vv] using gP) ?_
  have L : ∀ y, y ≠ fV2 → Env.get ((fV2, BitVec.ofNat 64 a) :: Γ) y = Γ.get y := fun y h => by
    simp only [Env.get_cons, ite_eq_right h]
  refine specR_capG fI e (by rw [L _ (by decide), Nat.min_eq_left (Nat.le_of_lt he)]; exact gI) (fun _ hI => ?_)
  refine specR_capG fU f (by rw [L _ (by decide), Nat.min_eq_left (Nat.le_of_lt hf)]; exact gU) (fun _ hU => ?_)
  refine specR_capG fV2 a (by rw [Nat.min_eq_left (Nat.le_of_lt ha)]; simp [Env.get_cons]) (fun _ hV => ?_)
  exact hex _ _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp +decide [binL, ctxLocals])
    e f a (by omega) (by omega) (by omega)
    (by rw [L _ (by decide)]; exact gTE) (by rw [L _ (by decide)]; exact gC) hI hU hV r hr

theorem binL_noneF (C : Ctx) (jN jL jE cap : Nat) (wi wf wa : BitVec 64) (bufJ bsz rb capD : Nat) :
    ∀ y, y ∈ binL → (lineEnvF C jN jL jE cap wi wf wa bufJ bsz rb capD).get y = none := by
  intro y hy; simp only [binL, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp +decide [lineEnvF, ctxEnv, linePs, lineVsF, Env.get]

/-- The fast line functions' arguments: the index in `kIx`, the function in `kS0`, the argument in `kTg`. -/
def lineArgsF : List (ExpHOL 64) :=
  [vv fTN, vv fTL, vv fTE, vv fCap, vv kIx, vv kS0, vv kTg, vv kBA, vv kBN, vv kRB, vv kCapD]

/-- A fast scanner's contract, as `fastFun_spec`. -/
def FastFunSpec (body : ProgHOL 64) (model : List UInt8 → Nat → Option (Nat × Nat × Nat × Nat)) : Prop :=
  ∀ (t : PanSemStateFiniteExact 64 σ) (A KB : BitVec 64) (bs : List UInt8) (i : Nat),
    BytesAt t A bs → i ≤ bs.length → bs.length + 64 < 2 ^ 64 → SkipDigitsCode t →
    t.code.lookup fReadNat = some ([(sB, .one), (sI, .one), (sE, .one)], rnFun, .one) →
    t.globals.lookup gKb = some (.val (.word KB)) → (∀ j, j < 3 → t.memaddrs (KB + BitVec.ofNat 64 (8 * j))) →
    t.locals.lookup sB = some (.val (.word A)) →
    t.locals.lookup sN = some (.val (.word (BitVec.ofNat 64 bs.length))) →
    t.locals.lookup sI = some (.val (.word (BitVec.ofNat 64 i))) →
    RetK KB t body (FastPM model bs i)

theorem fastApp_ok : FastFunSpec (σ := σ) fastFun fastAppL := fun t A KB bs i hb hi hr hs hn hk hd lb ln li =>
  fastFun_spec t A KB bs i hb hi hr hs hn hk hd lb ln li
theorem fastAll_ok : FastFunSpec (σ := σ) fastAllFun fastAllL := fastAllFun_spec
theorem fastLam_ok : FastFunSpec (σ := σ) fastLamFun fastLamL := fastLamFun_spec

section
variable {F rb capD jN jL jE cap bufJ : Nat} {b : ByteArray}

/-- A fast scanner's call: the continuation sees the result in `kNx` and the key buffer in `kTg kS0 kIx`. -/
theorem specR_fastCallG {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b)
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (fF : MlS) (body : ProgHOL 64) (model : List UInt8 → Nat → Option (Nat × Nat × Nat × Nat))
    (hfs : FastFunSpec (σ := σ) body model)
    (hcF : C.code.lookup fF = some ([(sB, .one), (sN, .one), (sI, .one)], body, .one))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ [kTg, kS0, kIx, kNx], x ∈ D)
    (i : USize) (hi : i.toNat ≤ b.size)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hk : ∀ w w0 w1 w2, FastPM model b.data.toList i.toNat w w0 w1 w2 →
      SpecR (Inv C s ((kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D)
      (.seq (callTo kNx fF [vv kBA, vv kBN, vv kLI]) (.seq (.assign .local kTg (kbLoad 0))
        (.seq (.assign .local kS0 (kbLoad 1)) (.seq (.assign .local kIx (kbLoad 2)) rest)))) s m R := by
  have hL : b.data.toList.length = b.size := by simp
  refine specR_callK3 hok kNx kTg kS0 kIx fF sB sN sI body (vv kBA) (vv kBN) (vv kLI) (cellA C bufJ)
    (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 i.toNat) _ (by decide) (by decide) (by decide)
    (hD _ (by simp)) (hD _ (by simp)) (hD _ (by simp)) (hD _ (by simp)) hcF
    (by simpa [sev, vv] using hBA) (by simpa [sev, vv] using hBN) (by simpa [sev, vv] using hLI)
    (fun t callee ht c1 c2 c3 => ?_) hk
  have hcs := hsc t ht.sr.code
  exact hfs (callEntryStateHOLFinite t callee) (cellA C bufJ) C.KB b.data.toList i.toNat
    (bytesAt_congr (t := t) (bufOK_bytes (H := C.H) hok hbuf (by rw [ctxH_self]; exact ht) hbuf.pk
      (Nat.le_refl _)) rfl rfl rfl) (by omega) (by have := hbuf.small; omega) hcs.2.1 hcs.2.2.2.2.2.1
    (by show t.globals.lookup gKb = _; exact ht.sr.gkb) (fun j hj => ht.sr.kbuf j hj) c1 (by rw [hL]; exact c2) c3


/-- One fast try: `fF` matches (its line function `fL` interns the expression) or `next` runs. -/
def fastTryP (fF fL : MlS) (rest next : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo kNx fF [vv kBA, vv kBN, vv kLI]) (.seq (.assign .local kTg (kbLoad 0))
    (.seq (.assign .local kS0 (kbLoad 1)) (.seq (.assign .local kIx (kbLoad 2))
      (.ite (.cmp .equal (vv kNx) (.const 0)) next
        (.ite (.cmp .equal (vv kLn) (.const 0)) hang
          (guardIx (.seq (.call (some (some (.local, kR0), none)) fL lineArgsF) rest)))))))

/-- **One fast try refines `applyLine`**: a match takes the line function, otherwise `next`. -/
theorem specR_fastTry {β : Type} {k : StateD ⊕ RecordVerdict → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    {rest : ProgHOL 64} (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (fc : FrontCodes σ C)
    (fF fL fn : MlS) (body : ProgHOL 64) (model : List UInt8 → Nat → Option (Nat × Nat × Nat × Nat))
    (rmk : Nat → Nat → ConLeche.Frontend.ExprRec → Prop) (hfsp : FastFunSpec (σ := σ) body model)
    (hcF : C.code.lookup fF = some ([(sB, .one), (sN, .one), (sI, .one)], body, .one))
    (hl7 : C.code.lookup fL = some (linePs.map (fun p => (p, ShapeHOL.one)), prologue binL (fastCoreG fn), .one))
    (hex : ∀ (s : AState) (st : StateD) (jE cap : Nat), TblRel C.H jE cap st.exprs →
      8 * cap < 2 ^ 64 → ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat),
      i < 2 ^ 64 → a < 2 ^ 64 → b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) → ∀ r, rmk a b r →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fn) s (parseExprEntryD st i r) (ExPost C jE cap st i))
    (hsound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → model b.data.toList i.toNat = some (x, y, e, q) →
      ∃ r, rmk y x r ∧ ConLeche.Frontend.scanLineFwd b i = .ok (.expr e r) (USize.ofNat q))
    (nxt : ProgHOL 64)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [kTg, kS0, kIx, kNx, kR0], x ∈ D) (st : StateD)
    (hfs : FrontSt C F rb capD jN jL jE cap bufJ b pX C.H st)
    (i : USize) (hi : i.toNat ≤ b.size) (rec : ConLeche.Frontend.LineRec) (next : USize)
    (hs : ConLeche.Frontend.scanLineFwd b i = .ok rec next) (n : Nat) (hn64 : n < 2 ^ 64)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat)) (hLn : Γ.get kLn = some (BitVec.ofNat 64 n))
    (h1 : Γ.get fTN = some (cellA C jN)) (h2 : Γ.get fTL = some (cellA C jL)) (h3 : Γ.get fTE = some (cellA C jE))
    (h4 : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (h7 : Γ.get kBA = some (cellA C bufJ)) (h8 : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (h9 : Γ.get kRB = some (cellA C rb)) (h10 : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hk : ∀ st' s' H' (Γ' : Env), FrontSt C F rb capD jN jL jE cap bufJ b pX H' st' →
      (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      Γ'.get kNx = some (BitVec.ofNat 64 next.toNat) →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (k (.inl st')) R)
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      SpecR (Inv C s Γ' [] D) nxt s (applyLine st rec n >>= k) R) :
    SpecR (Inv C s Γ M D) (fastTryP fF fL rest nxt) s (applyLine st rec n >>= k) R := by
  have hbuf : BufOK C bufJ b := by have := hfs.buf; rwa [ctxH_self] at this
  unfold fastTryP
  refine specR_fastCallG C hok bufJ b hbuf fc.hsc fF body model hfsp hcF s Γ M D
    (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp))
    i hi hLI h7 h8 (fun w w0 w1 w2 hP => ?_)
  let Γ4 : Env := (kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ
  have g4 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2.1]
  have L : ∀ y, y ≠ kTg → y ≠ kS0 → y ≠ kIx → y ≠ kNx → y ≠ kR0 → Γ4.get y = Γ.get y :=
    fun y a1 a2 a3 a4 a5 => g4 y (by simp [a1, a2, a3, a4, a5])
  have gNx : Γ4.get kNx = some w := by simp (config := {decide := true}) [Γ4, Env.get_cons]
  refine specR_ifI _ _ (sev_eq_c' Γ4 kNx w 0 gNx) (fun h0 => ?_) (fun h0 => ?_)
  · -- no fast match: the next try
    exact hnext Γ4 g4
  · -- the fast match
    have hw0 : w ≠ 0 := by intro e; subst e; simp [bw] at h0
    rcases hP with e | ⟨a, f, e, q, hfa, ha, hf', he, hq, rfl, rfl, rfl, rfl⟩
    · exact absurd e hw0
    obtain ⟨r, hr, hs'⟩ := hsound b i a f e q hbuf.plat hfa
    rw [hs] at hs'
    simp only [ConLeche.Frontend.ScanRes.ok.injEq] at hs'
    obtain ⟨rfl, rfl⟩ := hs'
    have hqL : q ≤ b.size := by simpa using hq
    have hq64 : (USize.ofNat q).toNat = q := by
      have := hbuf.small
      rw [USize.toNat_ofNat']; simp only [USize.size_eq_two_pow, hbuf.plat.bits]; exact Nat.mod_eq_of_lt (by omega)
    refine specR_ifI _ _ (sev_eq_c' Γ4 kLn (BitVec.ofNat 64 n) 0
      (by rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hLn))
      (fun _ => specR_hangI) (fun hn0 => ?_)
    have hn : n ≠ 0 := by intro e; subst e; simp [bw] at hn0
    refine specR_guardIx e cap hfs.lay.capN (by have := hfs.lay.cap8; omega)
      (by rw [Nat.min_eq_left (Nat.le_of_lt he)]; simp (config := {decide := true}) [Γ4, Env.get_cons])
      (by rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4) (fun hic => ?_)
    rw [applyLine_expr _ _ _ _ hn]
    simp only [bind_assoc, pure_bind]
    refine specR_exLineCall kR0 fL binL (fastCoreG fn) lineArgsF
      (lineVsF C jN jL jE cap (BitVec.ofNat 64 e) (BitVec.ofNat 64 f) (BitVec.ofNat 64 a) bufJ b.size rb capD)
      rfl (hD _ (by simp)) hl7 ?_ (binL_noneF C jN jL jE cap _ _ _ bufJ b.size rb capD) st e r hic hfs
      (fastCoreG_spec ra C hok fn rmk s st jN jL jE cap rb capD hfs.tE hfs.lay.cap8 bufJ b.size e f a he hf' ha
        (hex s st jE cap hfs.tE hfs.lay.cap8) r hr)
      (fun st' w' s' H' hf'' => hk st' s' H' _ hf''
        (fun y hy => by
          have hy' : y ≠ kR0 := fun e => hy (by simp [e])
          simp only [Env.get_cons, ite_eq_right hy']; exact g4 y hy)
        (by simp (config := {decide := true}) only [Env.get_cons, ite_eq_left, ite_eq_right, Γ4]; rw [hq64]))
    simp only [lineArgsF, lineVsF, EvAll, sev, vv]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4
    · simp (config := {decide := true}) [Γ4, Env.get_cons]
    · simp (config := {decide := true}) [Γ4, Env.get_cons]
    · simp (config := {decide := true}) [Γ4, Env.get_cons]
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10


/-- A fast try at a line the scanner rejects: only `nxt` runs. -/
theorem specR_fastTryErr {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest nxt : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b)
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (fF fL : MlS) (body : ProgHOL 64) (model : List UInt8 → Nat → Option (Nat × Nat × Nat × Nat))
    (rmk : Nat → Nat → ConLeche.Frontend.ExprRec → Prop) (hfsp : FastFunSpec (σ := σ) body model)
    (hcF : C.code.lookup fF = some ([(sB, .one), (sN, .one), (sI, .one)], body, .one))
    (hsound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → model b.data.toList i.toNat = some (x, y, e, q) →
      ∃ r, rmk y x r ∧ ConLeche.Frontend.scanLineFwd b i = .ok (.expr e r) (USize.ofNat q))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ [kTg, kS0, kIx, kNx], x ∈ D)
    (i : USize) (hi : i.toNat ≤ b.size) (er : ConLeche.Frontend.ScanErr)
    (hs : ConLeche.Frontend.scanLineFwd b i = .err er)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) → SpecR (Inv C s Γ' [] D) nxt s m R) :
    SpecR (Inv C s Γ M D) (fastTryP fF fL rest nxt) s m R := by
  unfold fastTryP
  refine specR_fastCallG C hok bufJ b hbuf hsc fF body model hfsp hcF s Γ M D hD i hi hLI hBA hBN
    (fun w w0 w1 w2 hP => ?_)
  let Γ4 : Env := (kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ
  have g4 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2.1]
  refine specR_ifI _ _ (sev_eq_c' Γ4 kNx w 0 (by simp (config := {decide := true}) [Γ4, Env.get_cons]))
    (fun _ => hnext Γ4 g4) (fun h0 => ?_)
  rcases hP with e | ⟨x, y, e, q, hm, -⟩
  · subst e; simp [bw] at h0
  · obtain ⟨r, -, hr⟩ := hsound b i x y e q hbuf.plat hm
    rw [hr] at hs; cases hs

/-! ## The let line: two scanners, four numbers -/

/-- `line10f`'s arguments: the body (the prefix scanner's word, less one) in `fTN`, then as `lineArgsF`. -/
def lineArgsL : List (ExpHOL 64) :=
  [.op .sub [vv kR0, .const 1], vv fTL, vv fTE, vv fCap, vv kIx, vv kS0, vv kTg, vv kBA, vv kBN, vv kRB, vv kCapD]

def lineVsL (C : Ctx) (bd jL jE cap e ty vl bufJ bsz rb capD : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 bd, cellA C jL, cellA C jE, BitVec.ofNat 64 cap, BitVec.ofNat 64 e, BitVec.ofNat 64 ty,
    BitVec.ofNat 64 vl, cellA C bufJ, BitVec.ofNat 64 bsz, cellA C rb, BitVec.ofNat 64 capD]

abbrev lineEnvL (C : Ctx) (bd jL jE cap e ty vl bufJ bsz rb capD : Nat) : Env :=
  ctxEnv C ++ linePs.zip (lineVsL C bd jL jE cap e ty vl bufJ bsz rb capD)

theorem letL_noneF (C : Ctx) (bd jL jE cap e ty vl bufJ bsz rb capD : Nat) :
    ∀ y, y ∈ letL → (lineEnvL C bd jL jE cap e ty vl bufJ bsz rb capD).get y = none := by
  intro y hy; simp only [letL, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide [lineEnvL, ctxEnv, linePs, lineVsL, Env.get]

theorem fastCoreLet_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hcL : C.code.lookup fInternLet = some ([(lEty, .one), (lEvl, .one), (lEbd, .one)], letBody, .one))
    (s : AState) (st : StateD) (jL jE cap rb capD : Nat) (hrel : TblRel C.H jE cap st.exprs)
    (hcap : 8 * cap < 2 ^ 64) (bufJ bsz : Nat) (bd e ty vl : Nat) (hbd : bd < natCap) (he : e < natCap)
    (hty : ty < natCap) (hvl : vl < natCap) (nm : Nat) (nd : Bool) :
    SpecR (Inv (σ := σ) C s (lineEnvL C bd jL jE cap e ty vl bufJ bsz rb capD) [] (ctxLocals ++ letL)) fastCoreLet s
      (parseExprEntryD st e (.letE nm ty vl bd nd)) (ExPost C jE cap st e) := by
  have hN := natCap_lt
  let Γ := lineEnvL C bd jL jE cap e ty vl bufJ bsz rb capD
  have gU : Γ.get fU = some (BitVec.ofNat 64 ty) := by simp +decide [Γ, lineEnvL, ctxEnv, linePs, lineVsL, Env.get]
  have gN : Γ.get fTN = some (BitVec.ofNat 64 bd) := by simp +decide [Γ, lineEnvL, ctxEnv, linePs, lineVsL, Env.get]
  have gP : Γ.get kPos = some (BitVec.ofNat 64 vl) := by simp +decide [Γ, lineEnvL, ctxEnv, linePs, lineVsL, Env.get]
  have gI : Γ.get fI = some (BitVec.ofNat 64 e) := by simp +decide [Γ, lineEnvL, ctxEnv, linePs, lineVsL, Env.get]
  have gTE : Γ.get fTE = some (cellA C jE) := by simp +decide [Γ, lineEnvL, ctxEnv, linePs, lineVsL, Env.get]
  have gC : Γ.get fCap = some (BitVec.ofNat 64 cap) := by simp +decide [Γ, lineEnvL, ctxEnv, linePs, lineVsL, Env.get]
  refine specR_declAdd fU _ gU ?_
  refine specR_declAdd fTN _ gN ?_
  unfold fastCoreLet
  refine specR_assignI fV2 (vv kPos) (BitVec.ofNat 64 vl) (by simp +decide [letL, ctxLocals]) (by simpa [sev, vv] using gP) ?_
  have L : ∀ y, y ≠ fV2 → Env.get ((fV2, BitVec.ofNat 64 vl) :: Γ) y = Γ.get y := fun y h => by
    simp only [Env.get_cons, ite_eq_right h]
  refine specR_capG fI e (by rw [L _ (by decide), Nat.min_eq_left (Nat.le_of_lt he)]; exact gI) (fun _ hI => ?_)
  refine specR_capG fU ty (by rw [L _ (by decide), Nat.min_eq_left (Nat.le_of_lt hty)]; exact gU) (fun _ hU => ?_)
  refine specR_capG fV2 vl (by rw [Nat.min_eq_left (Nat.le_of_lt hvl)]; simp [Env.get_cons]) (fun _ hV => ?_)
  refine specR_capG fTN bd (by rw [L _ (by decide), Nat.min_eq_left (Nat.le_of_lt hbd)]; exact gN) (fun _ hW => ?_)
  exact exLet_spec ra C hok hcL s _ [] _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp +decide [letL, ctxLocals])
    st jE cap hrel hcap nm nd e ty vl bd (by omega) (by omega) (by omega) (by omega)
    (by rw [L _ (by decide)]; exact gTE) (by rw [L _ (by decide)]; exact gC) hI hU hV hW

theorem fastLet_ok : FastFunSpec (σ := σ) fastLetFun fastLetAL := fastLetFun_spec

theorem sev_subW (Γ : Env) (e1 e2 : ExpHOL 64) (a b : BitVec 64)
    (h1 : sev Γ e1 = some a) (h2 : sev Γ e2 = some b) : sev Γ (.op .sub [e1, e2]) = some (a - b) := by
  simp [sev, h1, h2]

theorem ofNat_succ_sub1 (n : Nat) (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

/-- The let try: `fastLet` (value, type, index), then `fastLetB` (the body, plus one); `line10f` interns. -/
def fastLetTryP (rest next : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo kNx fFastLet [vv kBA, vv kBN, vv kLI]) (.seq (.assign .local kTg (kbLoad 0))
    (.seq (.assign .local kS0 (kbLoad 1)) (.seq (.assign .local kIx (kbLoad 2))
      (.ite (.cmp .equal (vv kNx) (.const 0)) next
        (.ite (.cmp .equal (vv kLn) (.const 0)) hang
          (.seq (callTo kR0 fFastLetB [vv kBA, vv kBN, vv kLI]) (.seq (.assign .local kR0 (kbLoad 0))
            (.seq (.assign .local kR0 (kbLoad 1)) (.seq (.assign .local kR0 (kbLoad 2))
              (.ite (.cmp .equal (vv kR0) (.const 0)) hang
                (guardIx (.seq (.call (some (some (.local, kR0), none)) fLine10F lineArgsL) rest))))))))))))

section
variable {F rb capD jN jL jE cap bufJ : Nat} {b : ByteArray}

/-- **The let try refines `applyLine`**, as `specR_fastTry`. -/
theorem specR_fastLetTry {β : Type} {k : StateD ⊕ RecordVerdict → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    {rest : ProgHOL 64} (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (fc : FrontCodes σ C) (nxt : ProgHOL 64)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [kTg, kS0, kIx, kNx, kR0], x ∈ D) (st : StateD)
    (hfs : FrontSt C F rb capD jN jL jE cap bufJ b pX C.H st)
    (i : USize) (hi : i.toNat ≤ b.size) (rec : ConLeche.Frontend.LineRec) (next : USize)
    (hs : ConLeche.Frontend.scanLineFwd b i = .ok rec next) (n : Nat)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat)) (hLn : Γ.get kLn = some (BitVec.ofNat 64 n))
    (h2 : Γ.get fTL = some (cellA C jL)) (h3 : Γ.get fTE = some (cellA C jE))
    (h4 : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (h7 : Γ.get kBA = some (cellA C bufJ)) (h8 : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (h9 : Γ.get kRB = some (cellA C rb)) (h10 : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hk : ∀ st' s' H' (Γ' : Env), FrontSt C F rb capD jN jL jE cap bufJ b pX H' st' →
      (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      Γ'.get kNx = some (BitVec.ofNat 64 next.toNat) →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (k (.inl st')) R)
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      SpecR (Inv C s Γ' [] D) nxt s (applyLine st rec n >>= k) R) :
    SpecR (Inv C s Γ M D) (fastLetTryP rest nxt) s (applyLine st rec n >>= k) R := by
  have hbuf : BufOK C bufJ b := by have := hfs.buf; rwa [ctxH_self] at this
  have hL : b.data.toList.length = b.size := by simp
  have hN := natCap_lt
  unfold fastLetTryP
  refine specR_fastCallG C hok bufJ b hbuf fc.hsc fFastLet fastLetFun fastLetAL fastLet_ok fc.cFastLet s Γ M D
    (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp))
    i hi hLI h7 h8 (fun w w0 w1 w2 hP => ?_)
  let Γ4 : Env := (kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ
  have g4 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2.1]
  have L : ∀ y, y ≠ kTg → y ≠ kS0 → y ≠ kIx → y ≠ kNx → y ≠ kR0 → Γ4.get y = Γ.get y :=
    fun y a1 a2 a3 a4 a5 => g4 y (by simp [a1, a2, a3, a4, a5])
  have gNx : Γ4.get kNx = some w := by simp (config := {decide := true}) [Γ4, Env.get_cons]
  refine specR_ifI _ _ (sev_eq_c' Γ4 kNx w 0 gNx) (fun _ => hnext Γ4 g4) (fun h0 => ?_)
  have hw0 : w ≠ 0 := by intro e; subst e; simp [bw] at h0
  rcases hP with e | ⟨vl, ty, e, q, hfa, hvl, hty, he, hq, rfl, rfl, rfl, rfl⟩
  · exact absurd e hw0
  obtain ⟨bd0, hLet⟩ := fastLetL_of_A hfa
  obtain ⟨nm, nd, hs'⟩ := fastLetL_sound hbuf.plat i ty vl bd0 e q hLet
  rw [hs] at hs'
  simp only [ConLeche.Frontend.ScanRes.ok.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  have hqL : q ≤ b.size := by simpa using hq
  have hq64 : (USize.ofNat q).toNat = q := by
    have := hbuf.small
    rw [USize.toNat_ofNat']; simp only [USize.size_eq_two_pow, hbuf.plat.bits]; exact Nat.mod_eq_of_lt (by omega)
  refine specR_ifI _ _ (sev_eq_c' Γ4 kLn (BitVec.ofNat 64 n) 0
    (by rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hLn))
    (fun _ => specR_hangI) (fun hn0 => ?_)
  have hn : n ≠ 0 := by intro e; subst e; simp [bw] at hn0
  -- the prefix scanner: the body
  refine specR_callK3 hok kR0 kR0 kR0 kR0 fFastLetB sB sN sI fastLetBFun (vv kBA) (vv kBN) (vv kLI) (cellA C bufJ)
    (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 i.toNat) (FastPB b.data.toList i.toNat) (by decide) (by decide)
    (by decide) (hD _ (by simp)) (hD _ (by simp)) (hD _ (by simp)) (hD _ (by simp)) fc.cFastLetB
    (by simp only [sev, vv]; rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7)
    (by simp only [sev, vv]; rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8)
    (by simp only [sev, vv]; rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hLI)
    (fun t callee ht c1 c2 c3 => ?_) (fun w' w0' w1' w2' hB => ?_)
  · have hcs := fc.hsc t ht.sr.code
    exact fastLetBFun_spec (callEntryStateHOLFinite t callee) (cellA C bufJ) C.KB b.data.toList i.toNat
      (bytesAt_congr (t := t) (bufOK_bytes (H := C.H) hok hbuf (by rw [ctxH_self]; exact ht) hbuf.pk
        (Nat.le_refl _)) rfl rfl rfl) (by omega) (by have := hbuf.small; omega) hcs.2.1 hcs.2.2.2.2.2.1
      (by show t.globals.lookup gKb = _; exact ht.sr.gkb) (fun j hj => ht.sr.kbuf j hj) c1 (by rw [hL]; exact c2) c3
  let Γ5 : Env := (kR0, w2') :: (kR0, w1') :: (kR0, w0') :: (kR0, w') :: Γ4
  have g5 : ∀ y, y ≠ kR0 → Γ5.get y = Γ4.get y := fun y h => by
    simp only [Γ5, Env.get_cons, ite_eq_right h]
  have gR : Γ5.get kR0 = some w2' := by simp [Γ5, Env.get_cons]
  refine specR_ifI _ _ (sev_eq_c' Γ5 kR0 w2' 0 gR) (fun _ => specR_hangI) (fun hr0 => ?_)
  rcases hB with e0 | ⟨bd, x', e', q', hbl, hbd, rfl⟩
  · subst e0; simp [bw] at hr0
  obtain ⟨q1, hbl'⟩ := fastLetBL_of hLet
  rw [hbl'] at hbl
  simp only [Option.some.injEq, Prod.mk.injEq] at hbl
  obtain ⟨rfl, -, -, -⟩ := hbl
  have L5 : ∀ y, y ≠ kTg → y ≠ kS0 → y ≠ kIx → y ≠ kNx → y ≠ kR0 → Γ5.get y = Γ.get y :=
    fun y a1 a2 a3 a4 a5 => by rw [g5 y a5]; exact L y a1 a2 a3 a4 a5
  refine specR_guardIx e cap hfs.lay.capN (by have := hfs.lay.cap8; omega)
    (by rw [g5 _ (by decide), Nat.min_eq_left (Nat.le_of_lt he)]; simp (config := {decide := true}) [Γ4, Env.get_cons])
    (by rw [L5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4) (fun hic => ?_)
  rw [applyLine_expr _ _ _ _ hn]
  simp only [bind_assoc, pure_bind]
  refine specR_exLineCall kR0 fLine10F letL fastCoreLet lineArgsL
    (lineVsL C bd0 jL jE cap e ty vl bufJ b.size rb capD)
    rfl (hD _ (by simp)) fc.l10f ?_ (letL_noneF C bd0 jL jE cap e ty vl bufJ b.size rb capD) st e (.letE nm ty vl bd0 nd) hic hfs
    (fastCoreLet_spec ra C hok fc.cLet s st jL jE cap rb capD hfs.tE hfs.lay.cap8 bufJ b.size bd0 e ty vl hbd he hty hvl nm nd)
    (fun st' w'' s' H' hf'' => hk st' s' H' _ hf''
      (fun y hy => by
        have hy' : y ≠ kR0 := fun e => hy (by simp [e])
        rw [Env.get_cons, if_neg hy', g5 y hy']; exact g4 y hy)
      (by rw [Env.get_cons, if_neg (show kNx ≠ kR0 by decide), g5 _ (by decide), gNx, hq64]))
  simp only [lineArgsL, lineVsL, EvAll]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rw [sev_subW Γ5 (vv kR0) (.const 1) _ 1 (by simpa [sev, vv] using gR) (by simp [sev]),
      ofNat_succ_sub1 bd0 (by omega)]
  · simp only [sev, vv]; rw [L5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2
  · simp only [sev, vv]; rw [L5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3
  · simp only [sev, vv]; rw [L5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4
  · simp only [sev, vv]; rw [g5 _ (by decide)]; simp (config := {decide := true}) [Γ4, Env.get_cons]
  · simp only [sev, vv]; rw [g5 _ (by decide)]; simp (config := {decide := true}) [Γ4, Env.get_cons]
  · simp only [sev, vv]; rw [g5 _ (by decide)]; simp (config := {decide := true}) [Γ4, Env.get_cons]
  · simp only [sev, vv]; rw [L5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7
  · simp only [sev, vv]; rw [L5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8
  · simp only [sev, vv]; rw [L5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9
  · simp only [sev, vv]; rw [L5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10

/-- The let try at a line the scanner rejects: only `nxt` runs. -/
theorem specR_fastLetTryErr {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest nxt : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ [kTg, kS0, kIx, kNx], x ∈ D)
    (i : USize) (hi : i.toNat ≤ b.size) (er : ConLeche.Frontend.ScanErr)
    (hs : ConLeche.Frontend.scanLineFwd b i = .err er)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) → SpecR (Inv C s Γ' [] D) nxt s m R) :
    SpecR (Inv C s Γ M D) (fastLetTryP rest nxt) s m R := by
  unfold fastLetTryP
  refine specR_fastCallG C hok bufJ b hbuf fc.hsc fFastLet fastLetFun fastLetAL fastLet_ok fc.cFastLet s Γ M D hD
    i hi hLI hBA hBN (fun w w0 w1 w2 hP => ?_)
  let Γ4 : Env := (kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ
  have g4 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2.1]
  refine specR_ifI _ _ (sev_eq_c' Γ4 kNx w 0 (by simp (config := {decide := true}) [Γ4, Env.get_cons]))
    (fun _ => hnext Γ4 g4) (fun h0 => ?_)
  rcases hP with e | ⟨x, y, e, q, hm, -⟩
  · subst e; simp [bw] at h0
  · obtain ⟨bd, hLet⟩ := fastLetL_of_A hm
    obtain ⟨nm, nd, hs'⟩ := fastLetL_sound hbuf.plat i _ _ _ _ _ hLet
    rw [hs'] at hs; cases hs

end

/-! ## The str name line: a prefix scanner, con-leche's string scanner, a tail check -/

/-- `line5f`'s arguments: the index in `kIx`, the prefix in `kS0`, the string's opening quote in `kNx`. -/
def lineArgsS : List (ExpHOL 64) :=
  [vv fTN, vv fTL, vv fTE, vv fCap, vv kIx, vv kS0, vv kNx, vv kBA, vv kBN, vv kRB, vv kCapD]

theorem strL_noneF (C : Ctx) (jN jL jE cap : Nat) (wi wf wa : BitVec 64) (bufJ bsz rb capD : Nat) :
    ∀ y, y ∈ strL → (lineEnvF C jN jL jE cap wi wf wa bufJ bsz rb capD).get y = none := by
  intro y hy; simp only [strL, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [lineEnvF, ctxEnv, linePs, lineVsF, Env.get]

theorem usize_ofNat_toNat_of_small {b : ByteArray} (hp : Plat b) (hs : b.size < 2 ^ 59) (q : Nat) (hq : q ≤ b.size + 8) :
    (USize.ofNat q).toNat = q := by
  rw [USize.toNat_ofNat']; simp only [USize.size_eq_two_pow, hp.bits]; exact Nat.mod_eq_of_lt (by omega)

theorem fastCoreStr_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hcN : C.code.lookup fInternNStr = some ([(pKeyN, .one), (lEn, .one), (lEp, .one), (lHn, .one)], nameStrBody, .one))
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (hcS : C.code.lookup fStr = some ([(sB, .one), (sN, .one), (sI, .one)], ssFun, .one))
    (s : AState) (st : StateD) (jN jL jE cap rb capD : Nat) (hrel : TblRel C.H jN cap st.names) (hcap : 8 * cap < 2 ^ 64)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b) (n pr q : Nat) (hn : n < natCap) (hpr : pr < natCap)
    (hq : q ≤ b.size) (str0 : String) (e0 : USize)
    (hsc0 : ConLeche.Frontend.scanString b (USize.ofNat q) = .ok str0 e0) :
    SpecR (Inv (σ := σ) C s (lineEnvF C jN jL jE cap (BitVec.ofNat 64 n) (BitVec.ofNat 64 pr) (BitVec.ofNat 64 q)
      bufJ b.size rb capD) [] (ctxLocals ++ strL)) (strLineFP C) s (parseNameEntryD st n (.str pr str0))
      (NmPost C jN cap st n) := by
  let Γ := lineEnvF C jN jL jE cap (BitVec.ofNat 64 n) (BitVec.ofNat 64 pr) (BitVec.ofNat 64 q) bufJ b.size rb capD
  have gU : Γ.get fU = some (BitVec.ofNat 64 pr) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gP : Γ.get kPos = some (BitVec.ofNat 64 q) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gI : Γ.get fI = some (BitVec.ofNat 64 n) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gTN : Γ.get fTN = some (cellA C jN) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gC : Γ.get fCap = some (BitVec.ofNat 64 cap) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gBA : Γ.get kBA = some (cellA C bufJ) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gBN : Γ.get kBN = some (BitVec.ofNat 64 b.size) := by
    simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have hq64 := usize_ofNat_toNat_of_small hbuf.plat hbuf.small q (by omega)
  refine specR_declAdd fU _ gU ?_
  unfold strLineFP
  refine specR_assignI kQ (vv kPos) (BitVec.ofNat 64 q) (by simp +decide [strL, ctxLocals]) (by simpa [sev, vv] using gP) ?_
  have L : ∀ y, y ≠ kQ → Env.get ((kQ, BitVec.ofNat 64 q) :: Γ) y = Γ.get y := fun y h => by
    simp only [Env.get_cons, ite_eq_right h]
  exact strTail_spec ra C hok hf hcN hsc hcS s _ [] _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [strL, ctxLocals])
    st jN cap hrel hcap bufJ b hbuf n pr str0 (USize.ofNat q) e0 hsc0 _ (by rw [Nat.min_eq_left (Nat.le_of_lt hpr)])
    (by rw [L _ (by decide)]; exact gU) (by rw [hq64]; simp [Env.get_cons])
    (by rw [L _ (by decide)]; exact gTN) (by rw [L _ (by decide)]; exact gC)
    (by rw [L _ (by decide), Nat.min_eq_left (Nat.le_of_lt hn)]; exact gI)
    (by rw [L _ (by decide)]; exact gBA) (by rw [L _ (by decide)]; exact gBN)

theorem fastStr_ok : FastFunSpec (σ := σ) fastStrFun fastStrAL := fastStrFun_spec

/-- After the prefix scanner: on a match, the string scanner and the tail check; `kTg` is `0` unless both
matched, and then the position after the line. -/
def fastStrHead : ProgHOL 64 :=
  .ite (.cmp .equal (vv kNx) (.const 0)) (.assign .local kTg (.const 0))
    (.seq (callTo kR0 fStr [vv kBA, vv kBN, vv kNx])
      (.seq (callTo kTg fFastStrT [vv kBA, vv kBN, vv kR0]) (.seq (.assign .local kTg (kbLoad 0))
        (.seq (.assign .local kTg (kbLoad 1)) (.assign .local kTg (kbLoad 2))))))

/-- The str try: `fastStr` (prefix, index, the string's quote), the head; `line5f` interns. -/
def fastStrTryP (rest next : ProgHOL 64) : ProgHOL 64 :=
  .seq (callTo kNx fFastStr [vv kBA, vv kBN, vv kLI]) (.seq (.assign .local kTg (kbLoad 0))
    (.seq (.assign .local kS0 (kbLoad 1)) (.seq (.assign .local kIx (kbLoad 2))
      (.seq fastStrHead
        (.ite (.cmp .equal (vv kTg) (.const 0)) next
          (.ite (.cmp .equal (vv kLn) (.const 0)) hang
            (guardIx (.seq (.call (some (some (.local, kR0), none)) fLine5F lineArgsS)
              (.seq (.assign .local kNx (vv kTg)) rest)))))))))

theorem specR_seqIteI {α : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {c1 c2 k : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} (e : ExpHOL 64) (w : BitVec 64) (he : sev Γ e = some w)
    (h1 : w ≠ 0 → SpecR (Inv C s Γ M D) (.seq c1 k) s m R) (h2 : w = 0 → SpecR (Inv C s Γ M D) (.seq c2 k) s m R) :
    SpecR (Inv C s Γ M D) (.seq (.ite e c1 c2) k) s m R := fun t ht => by
  rw [seq_ite_distrib t _ _ _ _ _ (inv_ev ht he)]; exact specR_ifI e w he h1 h2 t ht

theorem seq_assoc5 (a b c d e k : ProgHOL 64) (t : PState σ) :
    evaluateHOLFiniteState t (.seq (.seq a (.seq b (.seq c (.seq d e)))) k) =
      evaluateHOLFiniteState t (.seq a (.seq b (.seq c (.seq d (.seq e k))))) := by
  rw [seq_assoc]; apply seq_congr_right; intro t1
  rw [seq_assoc]; apply seq_congr_right; intro t2
  rw [seq_assoc]; apply seq_congr_right; intro t3
  rw [seq_assoc]

/-- The str try's first half: the scanners' answers, for any continuation. -/
theorem specR_fastStrHead {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {K : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ [kTg, kS0, kIx, kNx, kR0], x ∈ D)
    (i : USize) (hi : i.toNat ≤ b.size)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hno : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) → Γ'.get kTg = some 0 →
      SpecR (Inv C s Γ' [] D) K s m R)
    (hyes : ∀ (Γ' : Env) (pr nn q : Nat) (ee : USize) (str : String),
      (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      fastStrAL b.data.toList i.toNat = some (pr, pr, nn, q) → pr < natCap → nn < natCap → q ≤ b.size →
      ConLeche.Frontend.scanString b (USize.ofNat q) = .ok str (ee + 1) → q + 1 ≤ ee.toNat → ee.toNat < b.size →
      litsL b.data.toList ee.toNat gTl 0 = true →
      Γ'.get kTg = some (BitVec.ofNat 64 (ee.toNat + 4)) → Γ'.get kIx = some (BitVec.ofNat 64 nn) →
      Γ'.get kS0 = some (BitVec.ofNat 64 pr) → Γ'.get kNx = some (BitVec.ofNat 64 q) →
      SpecR (Inv C s Γ' [] D) K s m R) :
    SpecR (Inv C s Γ M D)
      (.seq (callTo kNx fFastStr [vv kBA, vv kBN, vv kLI]) (.seq (.assign .local kTg (kbLoad 0))
        (.seq (.assign .local kS0 (kbLoad 1)) (.seq (.assign .local kIx (kbLoad 2)) (.seq fastStrHead K))))) s m R := by
  have hL : b.data.toList.length = b.size := by simp
  have hsz := hbuf.small
  refine specR_fastCallG C hok bufJ b hbuf fc.hsc fFastStr fastStrFun fastStrAL fastStr_ok fc.cFastStr s Γ M D
    (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp))
    i hi hLI hBA hBN (fun w w0 w1 w2 hP => ?_)
  let Γ4 : Env := (kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ
  have g4 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2.1]
  have L : ∀ y, y ≠ kTg → y ≠ kS0 → y ≠ kIx → y ≠ kNx → y ≠ kR0 → Γ4.get y = Γ.get y :=
    fun y a1 a2 a3 a4 a5 => g4 y (by simp [a1, a2, a3, a4, a5])
  have gNx : Γ4.get kNx = some w := by simp (config := {decide := true}) [Γ4, Env.get_cons]
  unfold fastStrHead
  refine specR_seqIteI _ _ (sev_eq_c' Γ4 kNx w 0 gNx) (fun _ => ?_) (fun h0 => ?_)
  · -- no prefix match
    refine specR_assignI kTg (.const 0) 0 (hD _ (by simp)) (by simp [sev]) ?_
    refine hno _ (fun y hy => ?_) (by simp [Env.get_cons])
    have hy' : y ≠ kTg := fun e => hy (by simp [e])
    rw [Env.get_cons, if_neg hy']; exact g4 y hy
  -- the prefix matched
  have hw0 : w ≠ 0 := by intro e; subst e; simp [bw] at h0
  rcases hP with e | ⟨pr, pr', nn, q, hfa, hpr, -, hnn, hq, rfl, rfl, rfl, rfl⟩
  · exact absurd e hw0
  obtain rfl := fastStrAL_eq hfa
  have hqL : q ≤ b.size := by simpa using hq
  have hq64 := usize_ofNat_toNat_of_small hbuf.plat hbuf.small q (by omega)
  intro t ht
  rw [seq_assoc5]
  revert t ht
  refine specR_retP3 kR0 fStr sB sN sI ssFun (vv kBA) (vv kBN) (vv kNx) (cellA C bufJ) (BitVec.ofNat 64 b.size)
    (BitVec.ofNat 64 (USize.ofNat q).toNat) _ (by decide) (by decide) (by decide) (hD _ (by simp)) fc.cStr
    (by simp only [sev, vv]; rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBA)
    (by simp only [sev, vv]; rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hBN)
    (by simp only [sev, vv, hq64]; exact gNx)
    (fun t callee ht c1 c2 c3 => slotCall (s := s) (D := D) hok hbuf fc.hsc (USize.ofNat q) ssFun _
      (fun u hb hc l1 l2 l3 => ssFun_sound2 u (cellA C bufJ) b hbuf.plat hb (USize.ofNat q) (by rw [hq64]; exact hqL)
        hc.2.2.2.1 l1 l2 l3) t callee _ _ ht c1 c2 c3)
    (fun w3 ⟨ee, hw3, hee, hpe, str, hss⟩ => ?_)
  subst hw3
  rw [hq64] at hpe
  let Γ5 : Env := (kR0, BitVec.ofNat 64 ee.toNat) :: Γ4
  refine specR_callK3 hok kTg kTg kTg kTg fFastStrT sB sN sI fastStrTFun (vv kBA) (vv kBN) (vv kR0) (cellA C bufJ)
    (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 ee.toNat) (FastPT b.data.toList ee.toNat) (by decide) (by decide)
    (by decide) (hD _ (by simp)) (hD _ (by simp)) (hD _ (by simp)) (hD _ (by simp)) fc.cFastStrT
    (by simp (config := {decide := true}) only [sev, vv, Γ5, Γ4, Env.get_cons, ite_false, hBA])
    (by simp (config := {decide := true}) only [sev, vv, Γ5, Γ4, Env.get_cons, ite_false, hBN])
    (by simp [sev, vv, Γ5, Env.get_cons])
    (fun t callee ht c1 c2 c3 => fastStrTFun_spec (callEntryStateHOLFinite t callee) (cellA C bufJ) C.KB
      b.data.toList ee.toNat
      (bytesAt_congr (t := t) (bufOK_bytes (H := C.H) hok hbuf (by rw [ctxH_self]; exact ht) hbuf.pk
        (Nat.le_refl _)) rfl rfl rfl) (by omega)
      (by show t.globals.lookup gKb = _; exact ht.sr.gkb) (fun j hj => ht.sr.kbuf j hj) c1 (by rw [hL]; exact c2) c3)
    (fun w' w0' w1' w2' hT => ?_)
  let Γ6 : Env := (kTg, w2') :: (kTg, w1') :: (kTg, w0') :: (kTg, w') :: Γ5
  have g6 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ6.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ6, Γ5, Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1,
      ite_eq_right hy.2.2.2.1, ite_eq_right hy.2.2.2.2]
  have gT : Γ6.get kTg = some w2' := by simp [Γ6, Env.get_cons]
  rcases hT with rfl | ⟨htl, rfl⟩
  · exact hno Γ6 g6 gT
  · exact hyes Γ6 pr nn q ee str g6 hfa hpr hnn hqL hss hpe hee htl gT
      (by simp (config := {decide := true}) [Γ6, Γ5, Γ4, Env.get_cons])
      (by simp (config := {decide := true}) [Γ6, Γ5, Γ4, Env.get_cons])
      (by simp (config := {decide := true}) [Γ6, Γ5, Γ4, Env.get_cons])

section
variable {F rb capD jN jL jE cap bufJ : Nat} {b : ByteArray}

/-- **The str try refines `applyLine`**, as `specR_fastTry`. -/
theorem specR_fastStrTry {β : Type} {k : StateD ⊕ RecordVerdict → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    {rest : ProgHOL 64} (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (fc : FrontCodes σ C) (nxt : ProgHOL 64)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [kTg, kS0, kIx, kNx, kR0], x ∈ D) (st : StateD)
    (hfs : FrontSt C F rb capD jN jL jE cap bufJ b pX C.H st)
    (i : USize) (hi : i.toNat ≤ b.size) (rec : ConLeche.Frontend.LineRec) (next : USize)
    (hs : ConLeche.Frontend.scanLineFwd b i = .ok rec next) (n : Nat)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat)) (hLn : Γ.get kLn = some (BitVec.ofNat 64 n))
    (h1 : Γ.get fTN = some (cellA C jN)) (h2 : Γ.get fTL = some (cellA C jL)) (h3 : Γ.get fTE = some (cellA C jE))
    (h4 : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (h7 : Γ.get kBA = some (cellA C bufJ)) (h8 : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (h9 : Γ.get kRB = some (cellA C rb)) (h10 : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hk : ∀ st' s' H' (Γ' : Env), FrontSt C F rb capD jN jL jE cap bufJ b pX H' st' →
      (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      Γ'.get kNx = some (BitVec.ofNat 64 next.toNat) →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (k (.inl st')) R)
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      SpecR (Inv C s Γ' [] D) nxt s (applyLine st rec n >>= k) R) :
    SpecR (Inv C s Γ M D) (fastStrTryP rest nxt) s (applyLine st rec n >>= k) R := by
  have hbuf : BufOK C bufJ b := by have := hfs.buf; rwa [ctxH_self] at this
  have hN := natCap_lt
  have hsz := hbuf.small
  unfold fastStrTryP
  refine specR_fastStrHead C hok fc bufJ b hbuf s Γ M D hD i hi hLI h7 h8
    (fun Γ' g' gT => specR_ifI _ _ (sev_eq_c' Γ' kTg 0 0 gT) (fun _ => hnext Γ' g') (fun h => by simp [bw] at h))
    (fun Γ' pr nn q ee str g' hfa hpr hnn hqL hss hpe hee htl gT gI gS gN => ?_)
  have L : ∀ y, y ≠ kTg → y ≠ kS0 → y ≠ kIx → y ≠ kNx → y ≠ kR0 → Γ'.get y = Γ.get y :=
    fun y a1 a2 a3 a4 a5 => g' y (by simp [a1, a2, a3, a4, a5])
  refine specR_ifI _ _ (sev_eq_c' Γ' kTg _ 0 gT) (fun h0 => ?_) (fun _ => ?_)
  · exfalso
    have : BitVec.ofNat 64 (ee.toNat + 4) ≠ 0 := by
      intro e
      have h' := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
      simp at h'
    simp [bw] at h0; exact this h0
  have hs' := fastStrL_sound hbuf.plat i pr nn q ee str hfa hss hpe hee htl
  rw [hs] at hs'
  simp only [ConLeche.Frontend.ScanRes.ok.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  have hnx64 := usize_ofNat_toNat_of_small hbuf.plat hbuf.small (ee.toNat + 4) (by omega)
  refine specR_ifI _ _ (sev_eq_c' Γ' kLn (BitVec.ofNat 64 n) 0
    (by rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hLn))
    (fun _ => specR_hangI) (fun hn0 => ?_)
  have hn : n ≠ 0 := by intro e; subst e; simp [bw] at hn0
  refine specR_guardIx nn cap hfs.lay.capN (by have := hfs.lay.cap8; omega)
    (by rw [Nat.min_eq_left (Nat.le_of_lt hnn)]; exact gI)
    (by rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4) (fun hic => ?_)
  rw [applyLine_name _ _ _ _ hn]
  simp only [bind_assoc, pure_bind]
  have hq64 := usize_ofNat_toNat_of_small hbuf.plat hbuf.small q (by omega)
  refine specR_nmLineCall kR0 fLine5F strL (strLineFP C) lineArgsS
    (lineVsF C jN jL jE cap (BitVec.ofNat 64 nn) (BitVec.ofNat 64 pr) (BitVec.ofNat 64 q) bufJ b.size rb capD)
    rfl (hD _ (by simp)) fc.l5f ?_ (strL_noneF C jN jL jE cap _ _ _ bufJ b.size rb capD) st nn (.str pr str) hic hfs
    (fastCoreStr_spec ra C hok hf fc.cNStr fc.hsc fc.cStr s st jN jL jE cap rb capD hfs.tN hfs.lay.cap8 bufJ b hbuf
      nn pr q hnn hpr hqL str (ee + 1) hss)
    (fun st' w'' s' H' hf'' => ?_)
  · simp only [lineArgsS, lineVsF, EvAll, sev, vv]
    refine ⟨?_, ?_, ?_, ?_, gI, gS, gN, ?_, ?_, ?_, ?_, trivial⟩
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10
  refine specR_assignI kNx (vv kTg) (BitVec.ofNat 64 (ee.toNat + 4)) (hD _ (by simp))
    (by simp only [sev, vv, Env.get_cons, ite_eq_right (show kTg ≠ kR0 by decide)]; exact gT) ?_
  refine hk st' s' H' _ hf'' (fun y hy => ?_) (by rw [hnx64]; simp [Env.get_cons])
  have a4 : y ≠ kNx := fun e => hy (by simp [e])
  have a5 : y ≠ kR0 := fun e => hy (by simp [e])
  simp only [Env.get_cons, ite_eq_right a4, ite_eq_right a5]; exact g' y hy

/-- The str try at a line the scanner rejects: only `nxt` runs. -/
theorem specR_fastStrTryErr {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest nxt : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ [kTg, kS0, kIx, kNx, kR0], x ∈ D)
    (i : USize) (hi : i.toNat ≤ b.size) (er : ConLeche.Frontend.ScanErr)
    (hs : ConLeche.Frontend.scanLineFwd b i = .err er)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) → SpecR (Inv C s Γ' [] D) nxt s m R) :
    SpecR (Inv C s Γ M D) (fastStrTryP rest nxt) s m R := by
  unfold fastStrTryP
  refine specR_fastStrHead C hok fc bufJ b hbuf s Γ M D hD i hi hLI hBA hBN
    (fun Γ' g' gT => specR_ifI _ _ (sev_eq_c' Γ' kTg 0 0 gT) (fun _ => hnext Γ' g') (fun h => by simp [bw] at h))
    (fun Γ' pr nn q ee str g' hfa hpr hnn hqL hss hpe hee htl gT gI gS gN => ?_)
  rw [fastStrL_sound hbuf.plat i pr nn q ee str hfa hss hpe hee htl] at hs; cases hs

end

/-! ## The num name line: one scanner, three numbers -/

theorem numL_noneF (C : Ctx) (jN jL jE cap : Nat) (wi wf wa : BitVec 64) (bufJ bsz rb capD : Nat) :
    ∀ y, y ∈ numL → (lineEnvF C jN jL jE cap wi wf wa bufJ bsz rb capD).get y = none := by
  intro y hy; simp only [numL, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide [lineEnvF, ctxEnv, linePs, lineVsF, Env.get]

theorem fastNum_ok : FastFunSpec (σ := σ) fastNumFun fastNumL := fastNumFun_spec

theorem fastCoreNum_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (hcN : C.code.lookup fInternNNum = some ([(pKeyN, .one), (lEn, .one), (lEp, .one), (lNw, .one)], nameNumBody, .one))
    (s : AState) (st : StateD) (jN jL jE cap rb capD : Nat) (hrel : TblRel C.H jN cap st.names) (hcap : 8 * cap < 2 ^ 64)
    (bufJ bsz : Nat) (n pr x : Nat) (hn : n < natCap) (hpr : pr < natCap) (hx : x < natCap) :
    SpecR (Inv (σ := σ) C s (lineEnvF C jN jL jE cap (BitVec.ofNat 64 n) (BitVec.ofNat 64 pr) (BitVec.ofNat 64 x)
      bufJ bsz rb capD) [] (ctxLocals ++ numL)) (numLineFP C) s (parseNameEntryD st n (.num pr x))
      (NmPost C jN cap st n) := by
  have hN := natCap_lt
  let Γ := lineEnvF C jN jL jE cap (BitVec.ofNat 64 n) (BitVec.ofNat 64 pr) (BitVec.ofNat 64 x) bufJ bsz rb capD
  have gU : Γ.get fU = some (BitVec.ofNat 64 pr) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gP : Γ.get kPos = some (BitVec.ofNat 64 x) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gI : Γ.get fI = some (BitVec.ofNat 64 n) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gTN : Γ.get fTN = some (cellA C jN) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gC : Γ.get fCap = some (BitVec.ofNat 64 cap) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  refine specR_declAdd fU _ gU ?_
  unfold numLineFP
  refine specR_assignI fV2 (vv kPos) (BitVec.ofNat 64 x) (by simp +decide [numL, ctxLocals]) (by simpa [sev, vv] using gP) ?_
  have L : ∀ y, y ≠ fV2 → Env.get ((fV2, BitVec.ofNat 64 x) :: Γ) y = Γ.get y := fun y h => by
    simp only [Env.get_cons, ite_eq_right h]
  exact nmNum_spec ra C hok hf hcN s _ [] _ (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp +decide [numL, ctxLocals])
    st jN cap hrel hcap n pr x (by omega) (by omega)
    (by rw [L _ (by decide)]; exact gTN) (by rw [L _ (by decide)]; exact gC)
    (by rw [L _ (by decide)]; exact gI) (by rw [L _ (by decide)]; exact gU)
    (by rw [Nat.min_eq_left (Nat.le_of_lt hx)]; simp [Env.get_cons])

section
variable {F rb capD jN jL jE cap bufJ : Nat} {b : ByteArray}

/-- **The num try refines `applyLine`**, as `specR_fastTry`. -/
theorem specR_fastNumTry {β : Type} {k : StateD ⊕ RecordVerdict → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    {rest : ProgHOL 64} (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (fc : FrontCodes σ C)
    (nxt : ProgHOL 64)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [kTg, kS0, kIx, kNx, kR0], x ∈ D) (st : StateD)
    (hfs : FrontSt C F rb capD jN jL jE cap bufJ b pX C.H st)
    (i : USize) (hi : i.toNat ≤ b.size) (rec : ConLeche.Frontend.LineRec) (next : USize)
    (hs : ConLeche.Frontend.scanLineFwd b i = .ok rec next) (n : Nat) (hn64 : n < 2 ^ 64)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat)) (hLn : Γ.get kLn = some (BitVec.ofNat 64 n))
    (h1 : Γ.get fTN = some (cellA C jN)) (h2 : Γ.get fTL = some (cellA C jL)) (h3 : Γ.get fTE = some (cellA C jE))
    (h4 : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (h7 : Γ.get kBA = some (cellA C bufJ)) (h8 : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (h9 : Γ.get kRB = some (cellA C rb)) (h10 : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hk : ∀ st' s' H' (Γ' : Env), FrontSt C F rb capD jN jL jE cap bufJ b pX H' st' →
      (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      Γ'.get kNx = some (BitVec.ofNat 64 next.toNat) →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (k (.inl st')) R)
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      SpecR (Inv C s Γ' [] D) nxt s (applyLine st rec n >>= k) R) :
    SpecR (Inv C s Γ M D) (fastTryP fFastNum fLine6F rest nxt) s (applyLine st rec n >>= k) R := by
  have hbuf : BufOK C bufJ b := by have := hfs.buf; rwa [ctxH_self] at this
  unfold fastTryP
  refine specR_fastCallG C hok bufJ b hbuf fc.hsc fFastNum fastNumFun fastNumL fastNum_ok fc.cFastNum s Γ M D
    (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp))
    i hi hLI h7 h8 (fun w w0 w1 w2 hP => ?_)
  let Γ4 : Env := (kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ
  have g4 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2.1]
  have L : ∀ y, y ≠ kTg → y ≠ kS0 → y ≠ kIx → y ≠ kNx → y ≠ kR0 → Γ4.get y = Γ.get y :=
    fun y a1 a2 a3 a4 a5 => g4 y (by simp [a1, a2, a3, a4, a5])
  have gNx : Γ4.get kNx = some w := by simp (config := {decide := true}) [Γ4, Env.get_cons]
  refine specR_ifI _ _ (sev_eq_c' Γ4 kNx w 0 gNx) (fun h0 => ?_) (fun h0 => ?_)
  · -- no fast match: the next try
    exact hnext Γ4 g4
  · -- the fast match
    have hw0 : w ≠ 0 := by intro e; subst e; simp [bw] at h0
    rcases hP with e | ⟨a, f, e, q, hfa, ha, hf', he, hq, rfl, rfl, rfl, rfl⟩
    · exact absurd e hw0
    have hs' := fastNumL_sound hbuf.plat i a f e q hfa
    rw [hs] at hs'
    simp only [ConLeche.Frontend.ScanRes.ok.injEq] at hs'
    obtain ⟨rfl, rfl⟩ := hs'
    have hqL : q ≤ b.size := by simpa using hq
    have hq64 : (USize.ofNat q).toNat = q := by
      have := hbuf.small
      rw [USize.toNat_ofNat']; simp only [USize.size_eq_two_pow, hbuf.plat.bits]; exact Nat.mod_eq_of_lt (by omega)
    refine specR_ifI _ _ (sev_eq_c' Γ4 kLn (BitVec.ofNat 64 n) 0
      (by rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hLn))
      (fun _ => specR_hangI) (fun hn0 => ?_)
    have hn : n ≠ 0 := by intro e; subst e; simp [bw] at hn0
    refine specR_guardIx e cap hfs.lay.capN (by have := hfs.lay.cap8; omega)
      (by rw [Nat.min_eq_left (Nat.le_of_lt he)]; simp (config := {decide := true}) [Γ4, Env.get_cons])
      (by rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4) (fun hic => ?_)
    rw [applyLine_name _ _ _ _ hn]
    simp only [bind_assoc, pure_bind]
    refine specR_nmLineCall kR0 fLine6F numL (numLineFP C) lineArgsF
      (lineVsF C jN jL jE cap (BitVec.ofNat 64 e) (BitVec.ofNat 64 f) (BitVec.ofNat 64 a) bufJ b.size rb capD)
      rfl (hD _ (by simp)) fc.l6f ?_ (numL_noneF C jN jL jE cap _ _ _ bufJ b.size rb capD) st e (.num f a) hic hfs
      (fastCoreNum_spec ra C hok hf fc.cNNum s st jN jL jE cap rb capD hfs.tN hfs.lay.cap8 bufJ b.size e f a he hf' ha)
      (fun st' w' s' H' hf'' => hk st' s' H' _ hf''
        (fun y hy => by
          have hy' : y ≠ kR0 := fun e => hy (by simp [e])
          simp only [Env.get_cons, ite_eq_right hy']; exact g4 y hy)
        (by simp (config := {decide := true}) only [Env.get_cons, ite_eq_left, ite_eq_right, Γ4]; rw [hq64]))
    simp only [lineArgsF, lineVsF, EvAll, sev, vv]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4
    · simp (config := {decide := true}) [Γ4, Env.get_cons]
    · simp (config := {decide := true}) [Γ4, Env.get_cons]
    · simp (config := {decide := true}) [Γ4, Env.get_cons]
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10

/-- A fast try at a line the scanner rejects: only `nxt` runs; `hsound` for any record. -/
theorem specR_fastTryErrG {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest nxt : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b)
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (fF fL : MlS) (body : ProgHOL 64) (model : List UInt8 → Nat → Option (Nat × Nat × Nat × Nat))
    (hfsp : FastFunSpec (σ := σ) body model)
    (hcF : C.code.lookup fF = some ([(sB, .one), (sN, .one), (sI, .one)], body, .one))
    (hsound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → model b.data.toList i.toNat = some (x, y, e, q) →
      ∃ r, ConLeche.Frontend.scanLineFwd b i = .ok r (USize.ofNat q))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ [kTg, kS0, kIx, kNx], x ∈ D)
    (i : USize) (hi : i.toNat ≤ b.size) (er : ConLeche.Frontend.ScanErr)
    (hs : ConLeche.Frontend.scanLineFwd b i = .err er)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) → SpecR (Inv C s Γ' [] D) nxt s m R) :
    SpecR (Inv C s Γ M D) (fastTryP fF fL rest nxt) s m R := by
  unfold fastTryP
  refine specR_fastCallG C hok bufJ b hbuf hsc fF body model hfsp hcF s Γ M D hD i hi hLI hBA hBN
    (fun w w0 w1 w2 hP => ?_)
  let Γ4 : Env := (kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ
  have g4 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2.1]
  refine specR_ifI _ _ (sev_eq_c' Γ4 kNx w 0 (by simp (config := {decide := true}) [Γ4, Env.get_cons]))
    (fun _ => hnext Γ4 g4) (fun h0 => ?_)
  rcases hP with e | ⟨x, y, e, q, hm, -⟩
  · subst e; simp [bw] at h0
  · obtain ⟨r, hr⟩ := hsound b i x y e q hbuf.plat hm
    rw [hr] at hs; cases hs

end

/-! ## The const line: one scanner, the level list read again by position -/

theorem constL_noneF (C : Ctx) (jN jL jE cap : Nat) (wi wf wa : BitVec 64) (bufJ bsz rb capD : Nat) :
    ∀ y, y ∈ constL → (lineEnvF C jN jL jE cap wi wf wa bufJ bsz rb capD).get y = none := by
  intro y hy; simp only [constL, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [lineEnvF, ctxEnv, linePs, lineVsF, Env.get]

theorem fastCoreConst_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hnc : ∀ t : PState σ, t.code = C.code → NnCodes t)
    (hcN : C.code.lookup fNth = some ([(sB, .one), (sN, .one), (sI, .one), (sL, .one)], nnFun, .one))
    (hcLs : C.code.lookup fInternLs = some ([(pKey, .one), (lEc, .one)], internLsBody, .one))
    (hcC : C.code.lookup fInternConst = some ([(lEn, .one), (lEus, .one)], constBody, .one))
    (s : AState) (st : StateD) (jN jL jE cap rb capD : Nat) (hrel : TblRel C.H jE cap st.exprs)
    (hrell : TblRel C.H jL cap st.levels) (hreln : TblRel C.H jN cap st.names) (hcap : 8 * cap < 2 ^ 64) (hcapN : cap ≤ natCap)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b) (e n pu : Nat) (us : List Nat) (eu : USize)
    (he : e < natCap) (hn : n < natCap) (hpu : pu ≤ b.size)
    (hnl : ConLeche.Frontend.scanNatList b (USize.ofNat pu) = .ok us eu) :
    SpecR (Inv (σ := σ) C s (lineEnvF C jN jL jE cap (BitVec.ofNat 64 e) (BitVec.ofNat 64 n) (BitVec.ofNat 64 pu)
      bufJ b.size rb capD) [] (ctxLocals ++ constL)) (constLineFP C) s (parseExprEntryD st e (.const n us))
      (ExPost C jE cap st e) := by
  have hN := natCap_lt
  let Γ := lineEnvF C jN jL jE cap (BitVec.ofNat 64 e) (BitVec.ofNat 64 n) (BitVec.ofNat 64 pu) bufJ b.size rb capD
  have gU : Γ.get fU = some (BitVec.ofNat 64 n) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gP : Γ.get kPos = some (BitVec.ofNat 64 pu) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gI : Γ.get fI = some (BitVec.ofNat 64 e) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gTN : Γ.get fTN = some (cellA C jN) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gTL : Γ.get fTL = some (cellA C jL) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gTE : Γ.get fTE = some (cellA C jE) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gC : Γ.get fCap = some (BitVec.ofNat 64 cap) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gBA : Γ.get kBA = some (cellA C bufJ) := by simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have gBN : Γ.get kBN = some (BitVec.ofNat 64 b.size) := by
    simp +decide [Γ, lineEnvF, ctxEnv, linePs, lineVsF, Env.get]
  have hpu64 := usize_ofNat_toNat_of_small hbuf.plat hbuf.small pu (by omega)
  have hus : us.length < 2 ^ 60 := by have := hbuf.small; have := scanNatList_len hnl; omega
  refine specR_declAdd fU _ gU ?_
  unfold constLineFP
  refine specR_assignI fV2 (vv kPos) (BitVec.ofNat 64 pu) (by simp +decide [constL, ctxLocals])
    (by simpa [sev, vv] using gP) ?_
  have L : ∀ y, y ≠ fV2 → Env.get ((fV2, BitVec.ofNat 64 pu) :: Γ) y = Γ.get y := fun y h => by
    simp only [Env.get_cons, ite_eq_right h]
  exact exConst_spec ra C hok hnc hcN hcLs hcC s _ [] _ (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide [constL, ctxLocals])
    st jE jL jN cap hrel hrell hreln hcap hcapN bufJ b hbuf us hus _
    (Or.inl ⟨USize.ofNat pu, eu, by rw [hpu64], hnl⟩) e n (by omega) (by omega)
    (by rw [L _ (by decide)]; exact gTE) (by rw [L _ (by decide)]; exact gTL) (by rw [L _ (by decide)]; exact gTN)
    (by rw [L _ (by decide)]; exact gC) (by rw [L _ (by decide)]; exact gI) (by rw [L _ (by decide)]; exact gU)
    (by rw [L _ (by decide)]; exact gBA) (by rw [L _ (by decide)]; exact gBN) (by simp [Env.get_cons])

/-- `fastConst`'s call, as `specR_fastCallG`. -/
theorem specR_fastConstCall {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ [kTg, kS0, kIx, kNx], x ∈ D)
    (i : USize) (hi : i.toNat ≤ b.size)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hk : ∀ w w0 w1 w2, FastPC b i w w0 w1 w2 →
      SpecR (Inv C s ((kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ) [] D) rest s m R) :
    SpecR (Inv C s Γ M D)
      (.seq (callTo kNx fFastConst [vv kBA, vv kBN, vv kLI]) (.seq (.assign .local kTg (kbLoad 0))
        (.seq (.assign .local kS0 (kbLoad 1)) (.seq (.assign .local kIx (kbLoad 2)) rest)))) s m R :=
  specR_callK3 hok kNx kTg kS0 kIx fFastConst sB sN sI fastConstFun (vv kBA) (vv kBN) (vv kLI) (cellA C bufJ)
    (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 i.toNat) _ (by decide) (by decide) (by decide)
    (hD _ (by simp)) (hD _ (by simp)) (hD _ (by simp)) (hD _ (by simp)) fc.cFastConst
    (by simpa [sev, vv] using hBA) (by simpa [sev, vv] using hBN) (by simpa [sev, vv] using hLI)
    (fun t callee ht c1 c2 c3 => fastConstFun_spec (callEntryStateHOLFinite t callee) (cellA C bufJ) C.KB b hbuf.plat i
      (bytesAt_congr (t := t) (bufOK_bytes (H := C.H) hok hbuf (by rw [ctxH_self]; exact ht) hbuf.pk
        (Nat.le_refl _)) rfl rfl rfl) hi ((fc.hsc t ht.sr.code).entry rfl callee)
      (by show t.globals.lookup gKb = _; exact ht.sr.gkb) (fun j hj => ht.sr.kbuf j hj) c1 c2 c3) hk

section
variable {F rb capD jN jL jE cap bufJ : Nat} {b : ByteArray}

/-- **The const try refines `applyLine`**, as `specR_fastTry`. -/
theorem specR_fastConstTry {β : Type} {k : StateD ⊕ RecordVerdict → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    {rest : ProgHOL 64} (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (fc : FrontCodes σ C)
    (nxt : ProgHOL 64)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [kTg, kS0, kIx, kNx, kR0], x ∈ D) (st : StateD)
    (hfs : FrontSt C F rb capD jN jL jE cap bufJ b pX C.H st)
    (i : USize) (hi : i.toNat ≤ b.size) (rec : ConLeche.Frontend.LineRec) (next : USize)
    (hs : ConLeche.Frontend.scanLineFwd b i = .ok rec next) (n : Nat) (hn64 : n < 2 ^ 64)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat)) (hLn : Γ.get kLn = some (BitVec.ofNat 64 n))
    (h1 : Γ.get fTN = some (cellA C jN)) (h2 : Γ.get fTL = some (cellA C jL)) (h3 : Γ.get fTE = some (cellA C jE))
    (h4 : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (h7 : Γ.get kBA = some (cellA C bufJ)) (h8 : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (h9 : Γ.get kRB = some (cellA C rb)) (h10 : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hk : ∀ st' s' H' (Γ' : Env), FrontSt C F rb capD jN jL jE cap bufJ b pX H' st' →
      (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      Γ'.get kNx = some (BitVec.ofNat 64 next.toNat) →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (k (.inl st')) R)
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      SpecR (Inv C s Γ' [] D) nxt s (applyLine st rec n >>= k) R) :
    SpecR (Inv C s Γ M D) (fastTryP fFastConst fLine11F rest nxt) s (applyLine st rec n >>= k) R := by
  have hbuf : BufOK C bufJ b := by have := hfs.buf; rwa [ctxH_self] at this
  unfold fastTryP
  refine specR_fastConstCall C hok fc bufJ b hbuf s Γ M D
    (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp))
    i hi hLI h7 h8 (fun w w0 w1 w2 hP => ?_)
  let Γ4 : Env := (kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ
  have g4 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2.1]
  have L : ∀ y, y ≠ kTg → y ≠ kS0 → y ≠ kIx → y ≠ kNx → y ≠ kR0 → Γ4.get y = Γ.get y :=
    fun y a1 a2 a3 a4 a5 => g4 y (by simp [a1, a2, a3, a4, a5])
  have gNx : Γ4.get kNx = some w := by simp (config := {decide := true}) [Γ4, Env.get_cons]
  refine specR_ifI _ _ (sev_eq_c' Γ4 kNx w 0 gNx) (fun h0 => ?_) (fun h0 => ?_)
  · -- no fast match: the next try
    exact hnext Γ4 g4
  · -- the fast match
    have hw0 : w ≠ 0 := by intro e; subst e; simp [bw] at h0
    rcases hP with e | ⟨a, f, e, q, us, eu, hnl, hs', ha, hf', he, hqL, rfl, rfl, rfl, rfl⟩
    · exact absurd e hw0
    rw [hs] at hs'
    simp only [ConLeche.Frontend.ScanRes.ok.injEq] at hs'
    obtain ⟨rfl, rfl⟩ := hs'
    have hq64 : (USize.ofNat q).toNat = q := by
      have := hbuf.small
      rw [USize.toNat_ofNat']; simp only [USize.size_eq_two_pow, hbuf.plat.bits]; exact Nat.mod_eq_of_lt (by omega)
    refine specR_ifI _ _ (sev_eq_c' Γ4 kLn (BitVec.ofNat 64 n) 0
      (by rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hLn))
      (fun _ => specR_hangI) (fun hn0 => ?_)
    have hn : n ≠ 0 := by intro e; subst e; simp [bw] at hn0
    refine specR_guardIx e cap hfs.lay.capN (by have := hfs.lay.cap8; omega)
      (by rw [Nat.min_eq_left (Nat.le_of_lt he)]; simp (config := {decide := true}) [Γ4, Env.get_cons])
      (by rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4) (fun hic => ?_)
    rw [applyLine_expr _ _ _ _ hn]
    simp only [bind_assoc, pure_bind]
    refine specR_exLineCall kR0 fLine11F constL (constLineFP C) lineArgsF
      (lineVsF C jN jL jE cap (BitVec.ofNat 64 e) (BitVec.ofNat 64 f) (BitVec.ofNat 64 a) bufJ b.size rb capD)
      rfl (hD _ (by simp)) fc.l11f ?_ (constL_noneF C jN jL jE cap _ _ _ bufJ b.size rb capD) st e (.const f us) hic hfs
      (fastCoreConst_spec ra C hok fc.hnc fc.cNth fc.cLs fc.cConst s st jN jL jE cap rb capD hfs.tE hfs.tL hfs.tN hfs.lay.cap8
        hfs.lay.capN bufJ b hbuf e f a us eu he hf' ha hnl)
      (fun st' w' s' H' hf'' => hk st' s' H' _ hf''
        (fun y hy => by
          have hy' : y ≠ kR0 := fun e => hy (by simp [e])
          simp only [Env.get_cons, ite_eq_right hy']; exact g4 y hy)
        (by simp (config := {decide := true}) only [Env.get_cons, ite_eq_left, ite_eq_right, Γ4]; rw [hq64]))
    simp only [lineArgsF, lineVsF, EvAll, sev, vv]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4
    · simp (config := {decide := true}) [Γ4, Env.get_cons]
    · simp (config := {decide := true}) [Γ4, Env.get_cons]
    · simp (config := {decide := true}) [Γ4, Env.get_cons]
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9
    · rw [L _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10

/-- The const try at a line the scanner rejects: only `nxt` runs. -/
theorem specR_fastConstTryErr {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest nxt : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ [kTg, kS0, kIx, kNx], x ∈ D)
    (i : USize) (hi : i.toNat ≤ b.size) (er : ConLeche.Frontend.ScanErr)
    (hs : ConLeche.Frontend.scanLineFwd b i = .err er)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (hnext : ∀ Γ' : Env, (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) → SpecR (Inv C s Γ' [] D) nxt s m R) :
    SpecR (Inv C s Γ M D) (fastTryP fFastConst fLine11F rest nxt) s m R := by
  unfold fastTryP
  refine specR_fastConstCall C hok fc bufJ b hbuf s Γ M D hD i hi hLI hBA hBN (fun w w0 w1 w2 hP => ?_)
  let Γ4 : Env := (kIx, w2) :: (kS0, w1) :: (kTg, w0) :: (kNx, w) :: Γ
  have g4 : ∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ4.get y = Γ.get y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ4, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2.1]
  refine specR_ifI _ _ (sev_eq_c' Γ4 kNx w 0 (by simp (config := {decide := true}) [Γ4, Env.get_cons]))
    (fun _ => hnext Γ4 g4) (fun h0 => ?_)
  rcases hP with e | ⟨pu, n, e, q, us, eu, -, hl, -⟩
  · subst e; simp [bw] at h0
  · rw [hl] at hs; cases hs

end

/-- One line: the app, forallE, lam, let, str, num and const fast tries, then the general path. -/
def applyLineF (rest : ProgHOL 64) : ProgHOL 64 :=
  fastTryP fFastApp fLine7F rest (fastTryP fFastAll fLine9F rest (fastTryP fFastLam fLine8F rest
    (fastLetTryP rest (fastStrTryP rest (fastTryP fFastNum fLine6F rest
      (fastTryP fFastConst fLine11F rest (applyLineP rest)))))))

/-- The records the fast lines of two sub-expressions stand for (the interner drops the binder's name and
info). -/
def AppR (f a : Nat) (r : ConLeche.Frontend.ExprRec) : Prop := r = .app f a
def AllR (ty bd : Nat) (r : ConLeche.Frontend.ExprRec) : Prop := ∃ nm bi, r = .forallE nm bi ty bd
def LamR (ty bd : Nat) (r : ConLeche.Frontend.ExprRec) : Prop := ∃ nm bi, r = .lam nm bi ty bd

theorem exApp_hex (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) :
    ∀ (s : AState) (st : StateD) (jE cap : Nat), TblRel C.H jE cap st.exprs →
      8 * cap < 2 ^ 64 → ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat),
      i < 2 ^ 64 → a < 2 ^ 64 → b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) → ∀ r, AppR a b r →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fInternApp) s (parseExprEntryD st i r) (ExPost C jE cap st i) :=
  fun s st jE cap hrel hcap Γ D hD i a b hi ha hb hTE hC hI hU hV r hr => by
    obtain rfl := hr; exact exApp_spec ra C hok fc.cApp s Γ [] D hD st jE cap hrel hcap i a b hi ha hb hTE hC hI hU hV

theorem exAll_hex (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) :
    ∀ (s : AState) (st : StateD) (jE cap : Nat), TblRel C.H jE cap st.exprs →
      8 * cap < 2 ^ 64 → ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat),
      i < 2 ^ 64 → a < 2 ^ 64 → b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) → ∀ r, AllR a b r →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fInternForallE) s (parseExprEntryD st i r) (ExPost C jE cap st i) :=
  fun s st jE cap hrel hcap Γ D hD i a b hi ha hb hTE hC hI hU hV r hr => by
    obtain ⟨nm, bi, rfl⟩ := hr; exact exForall_spec ra C hok fc.cAll s Γ [] D hD st jE cap hrel hcap nm bi i a b hi ha hb hTE hC hI hU hV

theorem exLam_hex (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) :
    ∀ (s : AState) (st : StateD) (jE cap : Nat), TblRel C.H jE cap st.exprs →
      8 * cap < 2 ^ 64 → ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat),
      i < 2 ^ 64 → a < 2 ^ 64 → b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) → ∀ r, LamR a b r →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fInternLam) s (parseExprEntryD st i r) (ExPost C jE cap st i) :=
  fun s st jE cap hrel hcap Γ D hD i a b hi ha hb hTE hC hI hU hV r hr => by
    obtain ⟨nm, bi, rfl⟩ := hr; exact exLam_spec ra C hok fc.cLam s Γ [] D hD st jE cap hrel hcap nm bi i a b hi ha hb hTE hC hI hU hV

theorem appSound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → fastAppL b.data.toList i.toNat = some (x, y, e, q) →
    ∃ r, AppR y x r ∧ ConLeche.Frontend.scanLineFwd b i = .ok (.expr e r) (USize.ofNat q) :=
  fun _ i x y e q hp h => ⟨_, rfl, fastAppL_sound hp i x y e q h⟩
theorem allSound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → fastAllL b.data.toList i.toNat = some (x, y, e, q) →
    ∃ r, AllR y x r ∧ ConLeche.Frontend.scanLineFwd b i = .ok (.expr e r) (USize.ofNat q) :=
  fun _ i x y e q hp h => let ⟨nm, bi, h'⟩ := fastAllL_sound hp i y x e q h; ⟨_, ⟨nm, bi, rfl⟩, h'⟩
theorem lamSound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → fastLamL b.data.toList i.toNat = some (x, y, e, q) →
    ∃ r, LamR y x r ∧ ConLeche.Frontend.scanLineFwd b i = .ok (.expr e r) (USize.ofNat q) :=
  fun _ i x y e q hp h => let ⟨nm, bi, h'⟩ := fastLamL_sound hp i y x e q h; ⟨_, ⟨nm, bi, rfl⟩, h'⟩

/-- **One line with the fast paths refines `applyLine`**, as `applyLine_spec`. -/
theorem applyLineF_spec {β : Type} {k : StateD ⊕ RecordVerdict → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    {rest : ProgHOL 64} (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hf : FrontOK C)
    (fc : FrontCodes σ C)
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [kTg, kS0, kIx, kNx, kR0], x ∈ D) (st : StateD)
    (hfs : FrontSt C F rb capD jN jL jE cap bufJ b pX C.H st)
    (i : USize) (hi : i.toNat ≤ b.size) (rec : ConLeche.Frontend.LineRec) (next : USize)
    (hs : ConLeche.Frontend.scanLineFwd b i = .ok rec next) (n : Nat) (hn64 : n < 2 ^ 64)
    (hLI : Γ.get kLI = some (BitVec.ofNat 64 i.toNat)) (hLn : Γ.get kLn = some (BitVec.ofNat 64 n))
    (h1 : Γ.get fTN = some (cellA C jN)) (h2 : Γ.get fTL = some (cellA C jL)) (h3 : Γ.get fTE = some (cellA C jE))
    (h4 : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (h7 : Γ.get kBA = some (cellA C bufJ)) (h8 : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (h9 : Γ.get kRB = some (cellA C rb)) (h10 : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hk : ∀ st' s' H' (Γ' : Env), FrontSt C F rb capD jN jL jE cap bufJ b pX H' st' →
      (∀ y, y ∉ [kTg, kS0, kIx, kNx, kR0] → Γ'.get y = Γ.get y) →
      Γ'.get kNx = some (BitVec.ofNat 64 next.toNat) →
      SpecR (Inv (ctxH C H') s' Γ' [] D) rest s' (k (.inl st')) R) :
    SpecR (Inv C s Γ M D) (applyLineF rest) s (applyLine st rec n >>= k) R := by
  have NI : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → y ∉ [kTg, kS0, kIx, kNx, kR0] := by decide
  unfold applyLineF
  refine specR_fastTry ra C hok hf fc fFastApp fLine7F fInternApp fastFun fastAppL AppR fastApp_ok fc.cFast fc.l7f
    (exApp_hex ra C hok fc) appSound _ s Γ M D hD st hfs i hi rec next hs n hn64 hLI hLn h1 h2 h3 h4 h7 h8 h9 h10 hk
    (fun Γ1 g1 => ?_)
  have e1 : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → Γ1.get y = Γ.get y :=
    fun y hy => g1 y (NI y hy)
  refine specR_fastTry ra C hok hf fc fFastAll fLine9F fInternForallE fastAllFun fastAllL AllR fastAll_ok
    fc.cFastAll fc.l9f (exAll_hex ra C hok fc) allSound _ s Γ1 [] D hD st hfs i hi rec next hs n hn64
    (by rw [e1 _ (by simp)]; exact hLI) (by rw [e1 _ (by simp)]; exact hLn) (by rw [e1 _ (by simp)]; exact h1)
    (by rw [e1 _ (by simp)]; exact h2) (by rw [e1 _ (by simp)]; exact h3) (by rw [e1 _ (by simp)]; exact h4)
    (by rw [e1 _ (by simp)]; exact h7) (by rw [e1 _ (by simp)]; exact h8) (by rw [e1 _ (by simp)]; exact h9)
    (by rw [e1 _ (by simp)]; exact h10)
    (fun st' s' H' Γ' hf' hag hnx => hk st' s' H' Γ' hf' (fun y hy => by rw [hag y hy, g1 y hy]) hnx)
    (fun Γ2 g2 => ?_)
  have e2 : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → Γ2.get y = Γ.get y :=
    fun y hy => by rw [g2 y (NI y hy), g1 y (NI y hy)]
  refine specR_fastTry ra C hok hf fc fFastLam fLine8F fInternLam fastLamFun fastLamL LamR fastLam_ok
    fc.cFastLam fc.l8f (exLam_hex ra C hok fc) lamSound _ s Γ2 [] D hD st hfs i hi rec next hs n hn64
    (by rw [e2 _ (by simp)]; exact hLI) (by rw [e2 _ (by simp)]; exact hLn) (by rw [e2 _ (by simp)]; exact h1)
    (by rw [e2 _ (by simp)]; exact h2) (by rw [e2 _ (by simp)]; exact h3) (by rw [e2 _ (by simp)]; exact h4)
    (by rw [e2 _ (by simp)]; exact h7) (by rw [e2 _ (by simp)]; exact h8) (by rw [e2 _ (by simp)]; exact h9)
    (by rw [e2 _ (by simp)]; exact h10)
    (fun st' s' H' Γ' hf' hag hnx => hk st' s' H' Γ' hf' (fun y hy => by rw [hag y hy, g2 y hy, g1 y hy]) hnx)
    (fun Γ3 g3 => ?_)
  have e3 : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → Γ3.get y = Γ.get y :=
    fun y hy => by rw [g3 y (NI y hy), g2 y (NI y hy), g1 y (NI y hy)]
  refine specR_fastLetTry ra C hok fc _ s Γ3 [] D hD st hfs i hi rec next hs n
    (by rw [e3 _ (by simp)]; exact hLI) (by rw [e3 _ (by simp)]; exact hLn)
    (by rw [e3 _ (by simp)]; exact h2) (by rw [e3 _ (by simp)]; exact h3) (by rw [e3 _ (by simp)]; exact h4)
    (by rw [e3 _ (by simp)]; exact h7) (by rw [e3 _ (by simp)]; exact h8) (by rw [e3 _ (by simp)]; exact h9)
    (by rw [e3 _ (by simp)]; exact h10)
    (fun st' s' H' Γ' hf' hag hnx => hk st' s' H' Γ' hf' (fun y hy => by rw [hag y hy, g3 y hy, g2 y hy, g1 y hy]) hnx)
    (fun Γ4 g4 => ?_)
  have e4 : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → Γ4.get y = Γ.get y :=
    fun y hy => by rw [g4 y (NI y hy), g3 y (NI y hy), g2 y (NI y hy), g1 y (NI y hy)]
  refine specR_fastStrTry ra C hok hf fc _ s Γ4 [] D hD st hfs i hi rec next hs n
    (by rw [e4 _ (by simp)]; exact hLI) (by rw [e4 _ (by simp)]; exact hLn) (by rw [e4 _ (by simp)]; exact h1)
    (by rw [e4 _ (by simp)]; exact h2) (by rw [e4 _ (by simp)]; exact h3) (by rw [e4 _ (by simp)]; exact h4)
    (by rw [e4 _ (by simp)]; exact h7) (by rw [e4 _ (by simp)]; exact h8) (by rw [e4 _ (by simp)]; exact h9)
    (by rw [e4 _ (by simp)]; exact h10)
    (fun st' s' H' Γ' hf' hag hnx => hk st' s' H' Γ' hf' (fun y hy => by rw [hag y hy, g4 y hy, g3 y hy, g2 y hy, g1 y hy]) hnx)
    (fun Γ5 g5 => ?_)
  have e5 : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → Γ5.get y = Γ.get y :=
    fun y hy => by rw [g5 y (NI y hy), e4 y hy]
  refine specR_fastNumTry ra C hok hf fc _ s Γ5 [] D hD st hfs i hi rec next hs n hn64
    (by rw [e5 _ (by simp)]; exact hLI) (by rw [e5 _ (by simp)]; exact hLn) (by rw [e5 _ (by simp)]; exact h1)
    (by rw [e5 _ (by simp)]; exact h2) (by rw [e5 _ (by simp)]; exact h3) (by rw [e5 _ (by simp)]; exact h4)
    (by rw [e5 _ (by simp)]; exact h7) (by rw [e5 _ (by simp)]; exact h8) (by rw [e5 _ (by simp)]; exact h9)
    (by rw [e5 _ (by simp)]; exact h10)
    (fun st' s' H' Γ' hf' hag hnx => hk st' s' H' Γ' hf'
      (fun y hy => by rw [hag y hy, g5 y hy, g4 y hy, g3 y hy, g2 y hy, g1 y hy]) hnx)
    (fun Γ6 g6 => ?_)
  have e6 : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → Γ6.get y = Γ.get y :=
    fun y hy => by rw [g6 y (NI y hy), e5 y hy]
  refine specR_fastConstTry ra C hok hf fc _ s Γ6 [] D hD st hfs i hi rec next hs n hn64
    (by rw [e6 _ (by simp)]; exact hLI) (by rw [e6 _ (by simp)]; exact hLn) (by rw [e6 _ (by simp)]; exact h1)
    (by rw [e6 _ (by simp)]; exact h2) (by rw [e6 _ (by simp)]; exact h3) (by rw [e6 _ (by simp)]; exact h4)
    (by rw [e6 _ (by simp)]; exact h7) (by rw [e6 _ (by simp)]; exact h8) (by rw [e6 _ (by simp)]; exact h9)
    (by rw [e6 _ (by simp)]; exact h10)
    (fun st' s' H' Γ' hf' hag hnx => hk st' s' H' Γ' hf'
      (fun y hy => by rw [hag y hy, g6 y hy, g5 y hy, g4 y hy, g3 y hy, g2 y hy, g1 y hy]) hnx)
    (fun Γ7 g7 => ?_)
  have e7 : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → Γ7.get y = Γ.get y :=
    fun y hy => by rw [g7 y (NI y hy), e6 y hy]
  exact applyLine_spec ra C hok hf fc s Γ7 [] D hD st hfs i hi rec next hs n hn64
    (by rw [e7 _ (by simp)]; exact hLI) (by rw [e7 _ (by simp)]; exact hLn) (by rw [e7 _ (by simp)]; exact h1)
    (by rw [e7 _ (by simp)]; exact h2) (by rw [e7 _ (by simp)]; exact h3) (by rw [e7 _ (by simp)]; exact h4)
    (by rw [e7 _ (by simp)]; exact h7) (by rw [e7 _ (by simp)]; exact h8) (by rw [e7 _ (by simp)]; exact h9)
    (by rw [e7 _ (by simp)]; exact h10)
    (fun st' s' H' Γ' hf' hag hnx => hk st' s' H' Γ' hf'
      (fun y hy => by rw [hag y hy, g7 y hy, g6 y hy, g5 y hy, g4 y hy, g3 y hy, g2 y hy, g1 y hy]) hnx)

end

end ConPanqueque.Front
