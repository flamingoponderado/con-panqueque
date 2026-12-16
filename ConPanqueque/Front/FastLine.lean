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
    (fn : MlS) (mk : Nat → Nat → ConLeche.Frontend.ExprRec)
    (s : AState) (st : StateD) (jN jL jE cap rb capD : Nat) (hrel : TblRel C.H jE cap st.exprs)
    (hcap : 8 * cap < 2 ^ 64) (bufJ bsz : Nat) (e f a : Nat) (he : e < natCap) (hf : f < natCap) (ha : a < natCap)
    (hex : ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat), i < 2 ^ 64 → a < 2 ^ 64 →
      b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fn) s (parseExprEntryD st i (mk a b)) (ExPost C jE cap st i)) :
    SpecR (Inv (σ := σ) C s (lineEnvF C jN jL jE cap (BitVec.ofNat 64 e) (BitVec.ofNat 64 f) (BitVec.ofNat 64 a)
      bufJ bsz rb capD) [] (ctxLocals ++ binL)) (fastCoreG fn) s (parseExprEntryD st e (mk f a)) (ExPost C jE cap st e) := by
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
    (by rw [L _ (by decide)]; exact gTE) (by rw [L _ (by decide)]; exact gC) hI hU hV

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
    (mk : Nat → Nat → ConLeche.Frontend.ExprRec) (hfsp : FastFunSpec (σ := σ) body model)
    (hcF : C.code.lookup fF = some ([(sB, .one), (sN, .one), (sI, .one)], body, .one))
    (hl7 : C.code.lookup fL = some (linePs.map (fun p => (p, ShapeHOL.one)), prologue binL (fastCoreG fn), .one))
    (hex : ∀ (s : AState) (st : StateD) (jE cap : Nat), TblRel C.H jE cap st.exprs →
      8 * cap < 2 ^ 64 → ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat),
      i < 2 ^ 64 → a < 2 ^ 64 → b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fn) s (parseExprEntryD st i (mk a b)) (ExPost C jE cap st i))
    (hsound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → model b.data.toList i.toNat = some (x, y, e, q) →
      ConLeche.Frontend.scanLineFwd b i = .ok (.expr e (mk y x)) (USize.ofNat q))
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
    have hs' := hsound b i a f e q hbuf.plat hfa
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
      rfl (hD _ (by simp)) hl7 ?_ (binL_noneF C jN jL jE cap _ _ _ bufJ b.size rb capD) st e (mk f a) hic hfs
      (fastCoreG_spec ra C hok fn mk s st jN jL jE cap rb capD hfs.tE hfs.lay.cap8 bufJ b.size e f a he hf' ha
        (hex s st jE cap hfs.tE hfs.lay.cap8))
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
    (mk : Nat → Nat → ConLeche.Frontend.ExprRec) (hfsp : FastFunSpec (σ := σ) body model)
    (hcF : C.code.lookup fF = some ([(sB, .one), (sN, .one), (sI, .one)], body, .one))
    (hsound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → model b.data.toList i.toNat = some (x, y, e, q) →
      ConLeche.Frontend.scanLineFwd b i = .ok (.expr e (mk y x)) (USize.ofNat q))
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
  · rw [hsound b i x y e q hbuf.plat hm] at hs; cases hs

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
    (hty : ty < natCap) (hvl : vl < natCap) :
    SpecR (Inv (σ := σ) C s (lineEnvL C bd jL jE cap e ty vl bufJ bsz rb capD) [] (ctxLocals ++ letL)) fastCoreLet s
      (parseExprEntryD st e (.letE ty vl bd)) (ExPost C jE cap st e) := by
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
    st jE cap hrel hcap e ty vl bd (by omega) (by omega) (by omega) (by omega)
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
  have hs' := fastLetL_sound hbuf.plat i ty vl bd0 e q hLet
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
    rfl (hD _ (by simp)) fc.l10f ?_ (letL_noneF C bd0 jL jE cap e ty vl bufJ b.size rb capD) st e (.letE ty vl bd0) hic hfs
    (fastCoreLet_spec ra C hok fc.cLet s st jL jE cap rb capD hfs.tE hfs.lay.cap8 bufJ b.size bd0 e ty vl hbd he hty hvl)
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
    rw [fastLetL_sound hbuf.plat i _ _ _ _ _ hLet] at hs; cases hs

end

/-- One line: the app, forallE and lam fast tries, then the general path. -/
def applyLineF (rest : ProgHOL 64) : ProgHOL 64 :=
  fastTryP fFastApp fLine7F rest (fastTryP fFastAll fLine9F rest (fastTryP fFastLam fLine8F rest
    (fastLetTryP rest (applyLineP rest))))

theorem exApp_hex (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) :
    ∀ (s : AState) (st : StateD) (jE cap : Nat), TblRel C.H jE cap st.exprs →
      8 * cap < 2 ^ 64 → ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat),
      i < 2 ^ 64 → a < 2 ^ 64 → b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fInternApp) s (parseExprEntryD st i (.app a b)) (ExPost C jE cap st i) :=
  fun s st jE cap hrel hcap Γ D hD i a b hi ha hb hTE hC hI hU hV =>
    exApp_spec ra C hok fc.cApp s Γ [] D hD st jE cap hrel hcap i a b hi ha hb hTE hC hI hU hV

theorem exAll_hex (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) :
    ∀ (s : AState) (st : StateD) (jE cap : Nat), TblRel C.H jE cap st.exprs →
      8 * cap < 2 ^ 64 → ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat),
      i < 2 ^ 64 → a < 2 ^ 64 → b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fInternForallE) s (parseExprEntryD st i (.forallE a b)) (ExPost C jE cap st i) :=
  fun s st jE cap hrel hcap Γ D hD i a b hi ha hb hTE hC hI hU hV =>
    exForall_spec ra C hok fc.cAll s Γ [] D hD st jE cap hrel hcap i a b hi ha hb hTE hC hI hU hV

theorem exLam_hex (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (fc : FrontCodes σ C) :
    ∀ (s : AState) (st : StateD) (jE cap : Nat), TblRel C.H jE cap st.exprs →
      8 * cap < 2 ^ 64 → ∀ (Γ : Env) (D : List MlS), (∀ x ∈ [fx, fy, fz, fh], x ∈ D) → ∀ (i a b : Nat),
      i < 2 ^ 64 → a < 2 ^ 64 → b < 2 ^ 64 → Γ.get fTE = some (cellA C jE) → Γ.get fCap = some (BitVec.ofNat 64 cap) →
      Γ.get fI = some (BitVec.ofNat 64 i) → Γ.get fU = some (BitVec.ofNat 64 a) → Γ.get fV2 = some (BitVec.ofNat 64 b) →
      SpecR (Inv (σ := σ) C s Γ [] D) (exBinP fInternLam) s (parseExprEntryD st i (.lam a b)) (ExPost C jE cap st i) :=
  fun s st jE cap hrel hcap Γ D hD i a b hi ha hb hTE hC hI hU hV =>
    exLam_spec ra C hok fc.cLam s Γ [] D hD st jE cap hrel hcap i a b hi ha hb hTE hC hI hU hV

theorem appSound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → fastAppL b.data.toList i.toNat = some (x, y, e, q) →
    ConLeche.Frontend.scanLineFwd b i = .ok (.expr e (ConLeche.Frontend.ExprRec.app y x)) (USize.ofNat q) :=
  fun _ i x y e q hp h => fastAppL_sound hp i x y e q h
theorem allSound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → fastAllL b.data.toList i.toNat = some (x, y, e, q) →
    ConLeche.Frontend.scanLineFwd b i = .ok (.expr e (ConLeche.Frontend.ExprRec.forallE y x)) (USize.ofNat q) :=
  fun _ i x y e q hp h => fastAllL_sound hp i y x e q h
theorem lamSound : ∀ (b : ByteArray) (i : USize) (x y e q : Nat), Plat b → fastLamL b.data.toList i.toNat = some (x, y, e, q) →
    ConLeche.Frontend.scanLineFwd b i = .ok (.expr e (ConLeche.Frontend.ExprRec.lam y x)) (USize.ofNat q) :=
  fun _ i x y e q hp h => fastLamL_sound hp i y x e q h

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
  refine specR_fastTry ra C hok hf fc fFastApp fLine7F fInternApp fastFun fastAppL ConLeche.Frontend.ExprRec.app fastApp_ok fc.cFast fc.l7f
    (exApp_hex ra C hok fc) appSound _ s Γ M D hD st hfs i hi rec next hs n hn64 hLI hLn h1 h2 h3 h4 h7 h8 h9 h10 hk
    (fun Γ1 g1 => ?_)
  have e1 : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → Γ1.get y = Γ.get y :=
    fun y hy => g1 y (NI y hy)
  refine specR_fastTry ra C hok hf fc fFastAll fLine9F fInternForallE fastAllFun fastAllL ConLeche.Frontend.ExprRec.forallE fastAll_ok
    fc.cFastAll fc.l9f (exAll_hex ra C hok fc) allSound _ s Γ1 [] D hD st hfs i hi rec next hs n hn64
    (by rw [e1 _ (by simp)]; exact hLI) (by rw [e1 _ (by simp)]; exact hLn) (by rw [e1 _ (by simp)]; exact h1)
    (by rw [e1 _ (by simp)]; exact h2) (by rw [e1 _ (by simp)]; exact h3) (by rw [e1 _ (by simp)]; exact h4)
    (by rw [e1 _ (by simp)]; exact h7) (by rw [e1 _ (by simp)]; exact h8) (by rw [e1 _ (by simp)]; exact h9)
    (by rw [e1 _ (by simp)]; exact h10)
    (fun st' s' H' Γ' hf' hag hnx => hk st' s' H' Γ' hf' (fun y hy => by rw [hag y hy, g1 y hy]) hnx)
    (fun Γ2 g2 => ?_)
  have e2 : ∀ y, y ∈ [kLI, kLn, fTN, fTL, fTE, fCap, kBA, kBN, kRB, kCapD] → Γ2.get y = Γ.get y :=
    fun y hy => by rw [g2 y (NI y hy), g1 y (NI y hy)]
  refine specR_fastTry ra C hok hf fc fFastLam fLine8F fInternLam fastLamFun fastLamL ConLeche.Frontend.ExprRec.lam fastLam_ok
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
  exact applyLine_spec ra C hok hf fc s Γ4 [] D hD st hfs i hi rec next hs n hn64
    (by rw [e4 _ (by simp)]; exact hLI) (by rw [e4 _ (by simp)]; exact hLn) (by rw [e4 _ (by simp)]; exact h1)
    (by rw [e4 _ (by simp)]; exact h2) (by rw [e4 _ (by simp)]; exact h3) (by rw [e4 _ (by simp)]; exact h4)
    (by rw [e4 _ (by simp)]; exact h7) (by rw [e4 _ (by simp)]; exact h8) (by rw [e4 _ (by simp)]; exact h9)
    (by rw [e4 _ (by simp)]; exact h10)
    (fun st' s' H' Γ' hf' hag hnx => hk st' s' H' Γ' hf' (fun y hy => by rw [hag y hy, g4 y hy, g3 y hy, g2 y hy, g1 y hy]) hnx)

end

end ConPanqueque.Front
