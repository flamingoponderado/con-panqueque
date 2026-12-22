import ConPanqueque.Front.LitDisp
import ConPanqueque.T.Str.LitBytes
import ConPanqueque.Scan.HexFun

/-! # The byte array literal line (`byteArrayVal`, export format 3.2.0)

The string scanner gives the closing quote, the decoder the number `kN` of hex digits; the block
`[n, b₁, …, bₙ]` of the literal's `n = kN / 2` bytes is filled by `hexByte` and interned by
`internLitBytes` (which makes it the key `2 :: bytes`).  When the literal has no escape, `hexByte` reads the
digits from the buffer directly (its second argument `kQ` is `0`), else through the decoder (`kQ` the
buffer's length).  The twin is `parseExprEntryD` at `.byteArrayVal`. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Arena.Frontend

namespace ConPanqueque.Front

open ConPanqueque.T ConPanqueque.Scan
open ConLeche.Frontend (ExprRec LineRec LinePayload ScanRes byteAt IdTable scanString scanQuotedHex hexValue?)

variable {σ : Type}

/-- The literal's bytes, from its digits. -/
def hxLoop : ProgHOL 64 :=
  .while (.cmp .lower (vv kK) (vv kL1))
    (.seq (callTo kC fHexByte [vv kBA, vv kQ, vv kPos, vv kK])
    (.seq (.store (.op .add [vv kKA, .shift .lsl (vv kK) (.const 3)]) (vv kC))
      (.assign .local kK (.op .add [vv kK, .const 1]))))

/-- `byteArrayVal b` at index `fI`: `kL1` the number of bytes. -/
def exBytesP (C : Ctx) : ProgHOL 64 :=
  tblFreshP fx (vv fTE) (vv fCap) (vv fI)
    (allocP C kKA0 (.shift .lsl (.op .add [vv kL1, .const 1]) (.const 3))
      (.seq (.assign .local kKA (.op .add [vv kKA0, .const 8]))
      (.seq (.assign .local kK (.const 0))
      (.seq (.store (vv kKA0) (vv kL1))
      (.seq hxLoop
      (.seq (.call (some (some (.local, fh), none)) Str.fLitBytes [vv kKA0])
        (tblSetP (vv fTE) (vv fI) (vv fh) (.return (.const 0)))))))))

/-- A `byteArrayVal` line. -/
def bytVLineP (C : Ctx) : ProgHOL 64 :=
  .seq (callTo kSE fStr [vv kBA, vv kBN, vv kPos])
  (.seq (callTo kN fDec [vv kBA, vv kBN, vv kPos, .const (BitVec.ofNat 64 (2 ^ 63))])
  (.seq (.assign .local kL1 (.shift .lsr (vv kN) (.const 1)))
  (.seq (.assign .local kSE (.op .sub [.op .sub [vv kSE, vv kPos], .const 1]))
    (.ite (.cmp .equal (vv kSE) (vv kN))
      (.seq (.assign .local kQ (.const 0)) (capG fI (exBytesP C)))
      (.seq (.assign .local kQ (vv kBN)) (capG fI (exBytesP C)))))))

/-- The environment after `i` bytes. -/
def hxG (ws : List (BitVec 64)) (Γ0 : Env) : Nat → Env
  | 0 => Γ0
  | i + 1 => (kK, BitVec.ofNat 64 (i + 1)) :: (kC, ws.getD i 0) :: hxG ws Γ0 i

theorem hxG_get (ws : List (BitVec 64)) (Γ0 : Env) (x : MlS) (hx : x ∉ [kK, kC]) :
    ∀ i, Env.get (hxG ws Γ0 i) x = Env.get Γ0 x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  intro i
  induction i with
  | zero => rfl
  | succ i ih => simp only [hxG, Env.get_cons, ite_eq_right hx.1, ite_eq_right hx.2, ih]

theorem hxG_k (ws : List (BitVec 64)) (Γ0 : Env) (h0 : Env.get Γ0 kK = some 0) :
    ∀ i, Env.get (hxG ws Γ0 i) kK = some (BitVec.ofNat 64 i)
  | 0 => h0
  | i + 1 => by simp only [hxG, Env.get_cons, ite_true]

/-- **The digit walk fills the block** with the literal's bytes. -/
theorem hxFill {C0 : Ctx} (hok : CtxOK C0) {H2 : List (BitVec 64)} (hp2 : C0.H <+: H2) {s : AState} {Γ0 : Env}
    {D : List MlS} (hD : ∀ x ∈ [kK, kC], x ∈ D)
    (hsc : ∀ t : PState σ, t.code = C0.code → ScanCodes t)
    (hcH : C0.code.lookup fHexByte = some ([(sB, .one), (sN, .one), (sI, .one), (sKk, .one)], hbFun, .one))
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C0 bufJ b) (p e : USize) (N : Nat) (str : String)
    (hN : HexStr b p N str e) (v : ByteArray) (hv : hexL str.toUTF8.data.toList = some v.data.toList) (o : Nat)
    (hko : o + v.data.toList.length ≤ H2.length)
    (hon : 8 * (o + v.data.toList.length) < 2 ^ 64) (hoC : C0.H.length ≤ o)
    (hBA : Γ0.get kBA = some (cellA C0 bufJ)) (hQ : Γ0.get kQ = some (BitVec.ofNat 64 N))
    (hP : Γ0.get kPos = some (BitVec.ofNat 64 p.toNat)) (hKA : Γ0.get kKA = some (cellA C0 o))
    (hK0 : Γ0.get kK = some 0) (hL : Γ0.get kL1 = some (BitVec.ofNat 64 v.data.toList.length))
    {α : Type} {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (hr : ∀ Γ' : Env, (∀ y, y ∉ [kK, kC] → Γ'.get y = Γ0.get y) →
      SpecR (Inv (ctxH C0 (kcH H2 o (Enc.bytesW v) v.data.toList.length)) s Γ' [] D) rest s m R) :
    SpecR (Inv (ctxH C0 H2) s Γ0 [] D) (.seq hxLoop rest) s m R := by
  let n := v.data.toList.length
  let ws := Enc.bytesW v
  have hplat := hbuf.plat
  obtain ⟨hlen, hget⟩ := hexL_get _ _ hv
  have hdis : bufJ + b.data.toList.length / 8 < o := by have := hbuf.len; simp; omega
  have hwi : ∀ i (hi : i < n), ws.getD i 0 = BitVec.ofNat 64 (v.data.toList[i]'hi).toNat := by
    intro i hi
    simp only [ws, Enc.bytesW, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem hi]; rfl
  unfold hxLoop
  refine specR_forI (K := fun i => ctxH C0 (kcH H2 o ws i)) (G := hxG ws Γ0) _ _ rest n
    (fun i hi => ⟨_, sev_lower _ (vv kK) (vv kL1) i n
      (by simp only [sev, vv]; exact hxG_k ws Γ0 hK0 i)
      (by simp only [sev, vv]; rw [hxG_get ws Γ0 kL1 (by decide) i]; exact hL)
      (by omega) (by omega), by simp [bw]⟩) (fun i hi => ?_)
    (hr _ (fun y hy => hxG_get ws Γ0 y hy n))
  have Gi := fun x (hx : x ∉ [kK, kC]) => hxG_get ws Γ0 x hx i
  have gK := hxG_k ws Γ0 hK0 i
  have hHl : (kcH H2 o ws i).length = H2.length := kcH_length _ _ _ _
  refine step_seq (step_retP4 (C := ctxH C0 (kcH H2 o ws i)) kC fHexByte sB sN sI sKk hbFun (vv kBA) (vv kQ) (vv kPos)
    (vv kK) (cellA C0 bufJ) (BitVec.ofNat 64 N) (BitVec.ofNat 64 p.toNat) (BitVec.ofNat 64 i) (ws.getD i 0)
    (by decide) (hD kC (by simp)) (fun t ht => by rw [ht.sr.code]; exact hcH)
    (by simp only [sev, vv]; rw [Gi kBA (by decide)]; exact hBA)
    (by simp only [sev, vv]; rw [Gi kQ (by decide)]; exact hQ)
    (by simp only [sev, vv]; rw [Gi kPos (by decide)]; exact hP)
    (by simp only [sev, vv]; exact gK)
    (fun t callee ht c1 c2 c3 c4 => retP_mono (hbFun_sound (callEntryStateHOLFinite t callee) _ b hplat
      (bytesAt_congr (bufOK_bytes hok hbuf ht (packed_kcH' (packed_prefix hbuf.pk hp2) o ws hdis i)
        (by rw [kcH_length]; exact hp2.length_le)) rfl rfl rfl)
      (hsc _ (by show t.code = C0.code; exact ht.sr.code)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p e N i str hN
      (by rw [hlen]; omega) c1 c2 c3 c4) (fun w ⟨x, hw, _, hx⟩ => by
        rw [hw, hwi i hi, hget i hi x hx]))) ?_
  refine step_seq (step_heapStoreI (C := ctxH C0 (kcH H2 o ws i)) (ctxOK_H hok _) _ _ (o + i)
    (by simp only [ctxH]; rw [hHl]; omega) (ws.getD i 0)
    (by
      simp only [sev, vv, Env.get_cons, show (kKA = kC) = False from by decide, ite_false,
        show (kK = kC) = False from by decide, Gi kKA (by decide), hKA, gK, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.map_some, show (3 : BitVec 64).toNat = 3 from rfl, show (3 : Nat) < 64 by decide,
        ite_true]
      rw [shl3 i (by omega), ← cellA_add]; rfl)
    (by simp only [sev, vv, Env.get_cons, ite_true])) ?_
  intro t ht
  rcases step_assignI (C := ctxH C0 (kcH H2 o ws (i + 1))) kK (.op .add [vv kK, .const 1])
    (BitVec.ofNat 64 (i + 1)) (hD kK (by simp))
    (by
      simp only [sev, vv, Env.get_cons, show (kK = kC) = False from by decide, ite_false,
        gK, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) t ht with hs | ⟨hn, hq⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hn, hq⟩

theorem exBytes_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hcB : C.code.lookup Str.fLitBytes = some ([(Str.lbP, .one)], Str.lbBody, .one))
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (hcH : C.code.lookup fHexByte = some ([(sB, .one), (sN, .one), (sI, .one), (sKk, .one)], hbFun, .one))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS)
    (hD : ∀ x ∈ [fx, fh, kKA0, kKA, kK, kC], x ∈ D)
    (st : StateD) (jE cap : Nat) (hrel : TblRel C.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b) (p e : USize) (N : Nat) (str : String)
    (hN : HexStr b p N str e) (v : ByteArray) (hv : hexL str.toUTF8.data.toList = some v.data.toList)
    (hlen : v.data.toList.length < 2 ^ 59) (i : Nat) (hi : i < 2 ^ 64)
    (hTE : Γ.get fTE = some (cellA C jE)) (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hI : Γ.get fI = some (BitVec.ofNat 64 i)) (hBA : Γ.get kBA = some (cellA C bufJ))
    (hQ : Γ.get kQ = some (BitVec.ofNat 64 N)) (hP : Γ.get kPos = some (BitVec.ofNat 64 p.toNat))
    (hL : Γ.get kL1 = some (BitVec.ofNat 64 v.data.toList.length)) :
    SpecR (Inv (σ := σ) C s Γ M D) (exBytesP C) s (parseExprEntryD st i (.byteArrayVal v)) (ExPost C jE cap st i) := by
  have hlay := hok.heapLay
  let len := v.data.toList.length
  unfold exBytesP
  refine specR_tblFreshI fx (hD fx (by simp)) jE cap st.exprs hrel hcap (vv fTE) (vv fCap) (vv fI)
    (by simpa [sev, vv] using hTE) (by simpa [sev, vv] using hC) i hi (by simpa [sev, vv] using hI)
    (fun hic hg => ?_)
  have hm : parseExprEntryD st i (.byteArrayVal v) =
      (internE (.lit (.byteArrayVal v)) >>= fun h => (pure { st with exprs := st.exprs.insert i h } : AM StateD)) := by
    simp [parseExprEntryD, StateD.freshExpr, IdTable.bound_eq, hg]
  rw [hm]
  -- the block
  refine specR_allocI kKA0 (.shift .lsl (.op .add [vv kL1, .const 1]) (.const 3)) (len + 1) (by omega)
    (hD kKA0 (by simp)) (fun v => by
      simp only [sev, vv, Env.get_cons, show (kL1 = kKA0) = False from by decide, show (kL1 = fx) = False from by decide,
        ite_false, hL, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.map_some, show (3 : BitVec 64).toNat = 3 from rfl, show (3 : Nat) < 64 by decide, ite_true]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, len]; omega)
    (fun H' ws hpre' hwl hcapH => ?_)
  have hCH : C.H.length ≤ H'.length := hpre'.length_le
  let o := H'.length
  let C1 := ctxH C (H' ++ ws)
  have hl1 : (H' ++ ws).length = H'.length + (len + 1) := by simp [hwl]
  refine specR_assignI kKA _ (cellA C (o + 1)) (hD kKA (by simp))
    (by simp [sev, vv, Env.get_cons]; exact cellA_add8 C o) ?_
  refine specR_assignI kK (.const 0) 0 (hD kK (by simp)) rfl ?_
  let Γ0 : Env := (kK, 0) :: (kKA, cellA C (o + 1)) :: (kKA0, cellA C o) :: (fx, 0) :: Γ
  have g5 : ∀ y, y ∉ [kK, kKA, kKA0, fx] → Env.get Γ0 y = Env.get Γ y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp only [Γ0, Env.get_cons, ite_eq_right hy.1, ite_eq_right hy.2.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2]
  refine specR_heapStoreI (C := C1) (ctxOK_H hok _) (vv kKA0) (vv kL1) o (by simp only [C1, ctxH]; omega)
    (BitVec.ofNat 64 len) (by simp [sev, vv, Env.get_cons]; rfl)
    (by simp only [sev, vv]; exact (g5 _ (by decide)).trans hL) ?_
  let H2 := (H' ++ ws).set o (BitVec.ofNat 64 len)
  have hl2 : H2.length = H'.length + (len + 1) := by simp [H2, hl1]
  have hp2 : C.H <+: H2 := prefix_set_ge (hpre'.trans (List.prefix_append _ _)) o hCH _
  change SpecR (Inv (ctxH C H2) s Γ0 [] D) _ s _ _
  have hCHo : C.H.length < o + 1 := by omega
  refine hxFill hok hp2 (fun x hx => hD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp))
    hsc hcH bufJ b hbuf p e N str hN v hv (o + 1) (by show o + 1 + len ≤ H2.length; omega)
    (by show 8 * (o + 1 + len) < 2 ^ 64; omega) (by omega)
    ((g5 _ (by decide)).trans hBA) ((g5 _ (by decide)).trans hQ) ((g5 _ (by decide)).trans hP)
    (by simp only [Γ0, Env.get_cons, show (kKA = kK) = False from by decide, ite_false, ite_true])
    (by simp only [Γ0, Env.get_cons, ite_true]) ((g5 _ (by decide)).trans hL) (fun Γ' hΓ' => ?_)
  let H3 := kcH H2 (o + 1) (Enc.bytesW v) len
  change SpecR (Inv (ctxH C H3) s Γ' [] D) _ s _ _
  have hbl : (Enc.bytesW v).length = len := by simp [Enc.bytesW, len]
  have hp3 : C.H <+: H3 := prefix_kcH hp2 (o + 1) (by omega) _ len
  have hblk : BlkAt H3 o (Enc.bytesW v) := by
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [H3]; rw [kcH_get, ite_eq_right (by omega), hbl]
      simp only [H2]; rw [List.getElem?_set_self (by rw [hl1]; omega)]
    · rw [hbl] at hj
      simp only [H3]; rw [kcH_get, ite_eq_left ⟨by omega, by omega, by omega⟩, show o + 1 + j - (o + 1) = j by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
  have gG : ∀ y, y ∉ [kK, kC] → y ∉ [kK, kKA, kKA0, fx] → Env.get Γ' y = Env.get Γ y :=
    fun y h1 h2 => by rw [hΓ' y h1]; exact g5 y h2
  have hka0 : Env.get Γ' kKA0 = some (cellA C o) := by
    rw [hΓ' kKA0 (by decide)]
    simp only [Γ0, Env.get_cons, show (kKA0 = kK) = False from by decide, show (kKA0 = kKA) = False from by decide,
      ite_false, ite_true]
  refine specR_callNIA fh Str.fLitBytes [Str.lbP] [vv kKA0] Str.lbBody
    [cellA C o] (by decide) rfl (hD fh (by simp)) hcB
    ⟨by simp only [sev, vv]; exact hka0, trivial⟩
    (fun a w s' st => internE (.lit (.byteArrayVal v)) s = .ok (a, s') ∧ PostE (ctxH (ctxH C H3) C.H) a w s' st)
    (fun a w s' H' => H' = C.H ∧ internE (.lit (.byteArrayVal v)) s = .ok (a, s') ∧ w = Enc.idxW a)
    (fun a w s' st ⟨hr, hw, hsr⟩ => ⟨C.H, ⟨rfl, hr, hw⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (fun w' hw' => by
      subst hw'
      exact Str.lb_spec (σ := σ) ra (ctxH C H3) (ctxOK_H hok _) s v o C.H hp3 (by omega) hblk _
        (pre_of_lookups hu [Str.lbP] _ rfl hlk)))
    (fun h w s2 H' ⟨e, hr2, hw⟩ => ?_)
  subst e; subst hw
  have eC : ctxH (ctxH C H3) C.H = C := ctxH_self C
  rw [eC]
  have gF : ∀ y, y ≠ fh → y ∉ [kK, kC] → y ∉ [kK, kKA, kKA0, fx] →
      Env.get ((fh, Enc.idxW h) :: Γ') y = Env.get Γ y := by
    intro y h0 h1 h2
    simp only [Env.get_cons, ite_eq_right h0]; exact gG y h1 h2
  refine specR_tblSetI hok jE cap st.exprs hrel hcap (vv fTE) (vv fI) (vv fh)
    (by simp only [sev, vv]; rw [gF _ (by decide) (by decide) (by decide)]; exact hTE) i hic h
    (by simp only [sev, vv]; rw [gF _ (by decide) (by decide) (by decide)]; exact hI)
    (by simp [sev, vv, Env.get_cons]) (fun hrel' => ?_)
  exact specR_returnI (.const 0) 0 rfl (fun t ht => ⟨_, sr_of_eq ht.sr rfl rfl rfl rfl, hrel', rfl, rfl, rfl⟩)

def bytVL : List MlS := [kQ, kSE, kN, fx, fh, kKA0, kKA, kK, kC, kL1]

theorem bytVLine_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hcB : C.code.lookup Str.fLitBytes = some ([(Str.lbP, .one)], Str.lbBody, .one))
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (hcH : C.code.lookup fHexByte = some ([(sB, .one), (sN, .one), (sI, .one), (sKk, .one)], hbFun, .one))
    (hcS : C.code.lookup fStr = some ([(sB, .one), (sN, .one), (sI, .one)], ssFun, .one))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : ∀ x ∈ bytVL, x ∈ D)
    (st : StateD) (jE cap : Nat) (hrel : TblRel C.H jE cap st.exprs) (hcap : 8 * cap < 2 ^ 64)
    (bufJ : Nat) (b : ByteArray) (hbuf : BufOK C bufJ b) (pos e0 : USize)
    (v : ByteArray) (hr : scanQuotedHex b pos = .ok v e0) (i : Nat)
    (hTE : Γ.get fTE = some (cellA C jE)) (hC : Γ.get fCap = some (BitVec.ofNat 64 cap))
    (hI : Γ.get fI = some (BitVec.ofNat 64 (min i natCap)))
    (hP : Γ.get kPos = some (BitVec.ofNat 64 pos.toNat))
    (hBA : Γ.get kBA = some (cellA C bufJ)) (hBN : Γ.get kBN = some (BitVec.ofNat 64 b.size)) :
    SpecR (Inv (σ := σ) C s Γ M D) (bytVLineP C) s (parseExprEntryD st i (.byteArrayVal v)) (ExPost C jE cap st i) := by
  have hplat := hbuf.plat
  have hsmall := hbuf.small
  obtain ⟨str, hstr, hv⟩ : ∃ str, scanString b pos = .ok str e0 ∧ hexL str.toUTF8.data.toList = some v.data.toList := by
    unfold scanQuotedHex at hr
    cases h : scanString b pos with
    | err x => rw [h] at hr; cases hr
    | ok str e =>
      rw [h] at hr; simp only at hr
      cases h2 : hexValue? str with
      | none => rw [h2] at hr; cases hr
      | some v' =>
        rw [h2] at hr; simp only [ScanRes.ok.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨str, rfl, by rw [← hexValue_eq, h2]; rfl⟩
  have hpb : pos.toNat < b.size := scanString_lt hplat hstr
  obtain ⟨hlen2, -⟩ := hexL_get _ _ hv
  let len := v.data.toList.length
  unfold bytVLineP
  refine specR_retP3 kSE fStr sB sN sI ssFun (vv kBA) (vv kBN) (vv kPos) (cellA C bufJ) (BitVec.ofNat 64 b.size)
    (BitVec.ofNat 64 pos.toNat) _ (by decide) (by decide) (by decide) (hD _ (by simp [bytVL])) hcS
    (by simpa [sev, vv] using hBA) (by simpa [sev, vv] using hBN) (by simpa [sev, vv] using hP)
    (fun t callee ht c1 c2 c3 => slotCall (s := s) (D := D) hok hbuf hsc pos ssFun _ (fun u hb hc l1 l2 l3 =>
      ssFun_sound2 u (cellA C bufJ) b hplat hb pos (Nat.le_of_lt hpb) hc.2.2.2.1 l1 l2 l3) t callee _ _ ht c1 c2 c3)
    (fun w3 ⟨ee, hw3, hee, hpe, s', hs'⟩ => ?_)
  obtain rfl : str = s' := scanString_det hstr hs'
  let Γ3 : Env := (kSE, w3) :: Γ
  have g3 : ∀ y, y ≠ kSE → Γ3.get y = Γ.get y := fun y h0 => by simp only [Γ3, Env.get_cons, ite_eq_right h0]
  -- the number of digits
  refine specR_retP4' kN fDec sB sN sI sKk decFun (vv kBA) (vv kBN) (vv kPos) (.const (BitVec.ofNat 64 (2 ^ 63)))
    (cellA C bufJ) (BitVec.ofNat 64 b.size) (BitVec.ofNat 64 pos.toNat) (BitVec.ofNat 64 (2 ^ 63)) _ (by decide)
    (hD _ (by simp [bytVL])) (fun t ht => (hsc t ht.sr.code).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by simp only [sev, vv]; rw [g3 _ (by decide)]; exact hBA)
    (by simp only [sev, vv]; rw [g3 _ (by decide)]; exact hBN)
    (by simp only [sev, vv]; rw [g3 _ (by decide)]; exact hP) rfl
    (fun t callee ht c1 c2 c3 c4 => decFun_sound (callEntryStateHOLFinite t callee) _ b hplat
      (bytesAt_congr (bufOK_bytes (H := C.H) (t := t) hok hbuf (by rw [ctxH_self]; exact ht) hbuf.pk (Nat.le_refl _)) rfl rfl rfl)
      pos (Nat.le_of_lt hpb) (2 ^ 63) (by decide) c1 c2 c3 c4)
    (fun w4 ⟨e4, s4, hs4, he4, hpe4, hw4, hpl4, hle4⟩ => ?_)
  have hss : str = s4 ∧ ee + 1 = e4 + 1 := by
    have := hs'.symm.trans hs4; simp only [ConLeche.Frontend.ScanRes.ok.injEq] at this; exact this
  obtain ⟨rfl, he⟩ := hss
  have hee4 : ee = e4 := by
    apply USize.toNat_inj.mp
    have h1 := ConLeche.Frontend.usizeStep b ee ((hplat.lt_iff ee).mpr hee)
    have h2 := ConLeche.Frontend.usizeStep b e4 ((hplat.lt_iff e4).mpr he4)
    have := congrArg USize.toNat he; omega
  subst hee4
  have hsz : b.size < 2 ^ 59 := hsmall
  have hlen : 2 * len ≤ ee.toNat - (pos.toNat + 1) := by rw [← hlen2]; exact hle4
  have hw4' : w4 = BitVec.ofNat 64 (2 * len) := by
    rw [hw4, ← hlen2]; congr 1; exact dif_neg (by omega)
  subst hw4'
  let Γ4 : Env := (kN, BitVec.ofNat 64 (2 * len)) :: Γ3
  have g4 : ∀ y, y ≠ kN → y ≠ kSE → Γ4.get y = Γ.get y := fun y hn h0 => by
    simp only [Γ4, Env.get_cons, ite_eq_right hn]; exact g3 y h0
  refine specR_assignI kL1 _ (BitVec.ofNat 64 len) (hD _ (by simp [bytVL]))
    (by simp only [sev, vv, Env.get_cons, ite_true, show (1 : BitVec 64).toNat = 1 from rfl, show (1 : Nat) < 64 by decide,
          Option.map_some]
        rw [shr_ofNat _ _ (by omega)]; congr 2; omega) ?_
  let Γ5 : Env := (kL1, BitVec.ofNat 64 len) :: Γ4
  have g5 : ∀ y, y ≠ kL1 → y ≠ kN → y ≠ kSE → Γ5.get y = Γ.get y := fun y hl hn h0 => by
    simp only [Γ5, Env.get_cons, ite_eq_right hl]; exact g4 y hn h0
  refine specR_assignI kSE _ (BitVec.ofNat 64 (ee.toNat - (pos.toNat + 1))) (hD _ (by simp [bytVL]))
    (by simp only [sev, vv]
        rw [show Env.get ((kL1, BitVec.ofNat 64 len) :: Γ4) kSE = some w3 by
          simp only [Γ4, Γ3, Env.get_cons, ite_eq_right (show kSE ≠ kL1 by decide), ite_eq_right (show kSE ≠ kN by decide),
            ite_true], (g5 kPos (by decide) (by decide) (by decide)).trans hP, hw3]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
          BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
        rw [Nat.sub_sub]) ?_
  let Γ6 : Env := (kSE, BitVec.ofNat 64 (ee.toNat - (pos.toNat + 1))) :: Γ5
  have g6 : ∀ y, y ≠ kL1 → y ≠ kN → y ≠ kSE → Γ6.get y = Γ.get y := fun y hl hn h0 => by
    simp only [Γ6, Env.get_cons, ite_eq_right h0]; exact g5 y hl hn h0
  have hN6 : Γ6.get kN = some (BitVec.ofNat 64 (2 * len)) := by
    simp only [Γ6, Γ5, Γ4, Env.get_cons, ite_eq_right (show kN ≠ kSE by decide), ite_eq_right (show kN ≠ kL1 by decide),
      ite_true]
  have hL6 : Γ6.get kL1 = some (BitVec.ofNat 64 len) := by
    simp only [Γ6, Γ5, Env.get_cons, ite_eq_right (show kL1 ≠ kSE by decide), ite_true]
  have := natCap_lt
  -- both branches: the bytes at the digit reader's second argument `N`
  have fin : ∀ (N : Nat), HexStr b pos N str ee → SpecR (Inv (σ := σ) C s ((kQ, BitVec.ofNat 64 N) :: Γ6) M D)
      (capG fI (exBytesP C)) s (parseExprEntryD st i (.byteArrayVal v)) (ExPost C jE cap st i) := by
    intro N hN
    have g7 : ∀ y, y ≠ kQ → y ≠ kL1 → y ≠ kN → y ≠ kSE → Env.get ((kQ, BitVec.ofNat 64 N) :: Γ6) y = Γ.get y :=
      fun y hq hl hn h0 => by simp only [Env.get_cons, ite_eq_right hq]; exact g6 y hl hn h0
    refine specR_capG fI i (by rw [g7 _ (by decide) (by decide) (by decide) (by decide)]; exact hI) (fun hiN hI' => ?_)
    exact exBytes_spec ra C hok hcB hsc hcH s _ M D (fun x hx => hD x (by
        simp only [bytVL, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      st jE cap hrel hcap bufJ b hbuf pos ee N str hN v hv (by omega) i (by omega)
      (by rw [g7 _ (by decide) (by decide) (by decide) (by decide)]; exact hTE)
      (by rw [g7 _ (by decide) (by decide) (by decide) (by decide)]; exact hC) hI'
      (by rw [g7 _ (by decide) (by decide) (by decide) (by decide)]; exact hBA)
      (by simp only [Env.get_cons, ite_true])
      (by rw [g7 _ (by decide) (by decide) (by decide) (by decide)]; exact hP)
      (by simp only [Env.get_cons, ite_eq_right (show kL1 ≠ kQ by decide)]; exact hL6)
  refine specR_ifI _ _ (sev_eq2 Γ6 kSE kN (BitVec.ofNat 64 (ee.toNat - (pos.toNat + 1))) (BitVec.ofNat 64 (2 * len)) (by simp only [Γ6, Env.get_cons, ite_true]) hN6)
    (fun heq => ?_) (fun _ => ?_)
  · have heq' : BitVec.ofNat 64 (ee.toNat - (pos.toNat + 1)) = BitVec.ofNat 64 (2 * len) :=
      Decidable.byContradiction (fun h => heq (by simp only [bw, if_neg h]))
    have hl : ee.toNat - (pos.toNat + 1) = 2 * len :=
      (Scan.ofNat_inj _ _ (by omega) (by omega)).mp heq'
    exact specR_assignI kQ _ (BitVec.ofNat 64 0) (hD _ (by simp [bytVL])) rfl
      (fin 0 ⟨hs', hee, hpe, hle4, Or.inr ⟨rfl, hpl4 (by rw [hlen2]; exact hl.symm)⟩⟩)
  · exact specR_assignI kQ _ (BitVec.ofNat 64 b.size) (hD _ (by simp [bytVL]))
      (by simp only [sev, vv]; exact (g6 _ (by decide) (by decide) (by decide)).trans hBN)
      (fin b.size ⟨hs', hee, hpe, hle4, Or.inl rfl⟩)

theorem bytVL_none (C : Ctx) (jN jL jE cap : Nat) (wi ws0 : BitVec 64) (bufJ bsz rb capD : Nat) :
    ∀ y, y ∈ bytVL → (lineEnv C jN jL jE cap wi ws0 bufJ bsz rb capD).get y = none := by
  intro y hy; simp only [bytVL, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [lineEnv, ctxEnv, linePs, lineVs, Env.get]

section
variable {F rb capD jN jL jE cap bufJ : Nat} {b : ByteArray}

/-- The `byteArrayVal` branch. -/
theorem brBytV {β : Type} {k : StateD ⊕ RecordVerdict → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    {rest : ProgHOL 64} (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hcB : C.code.lookup Str.fLitBytes = some ([(Str.lbP, .one)], Str.lbBody, .one))
    (hsc : ∀ t : PState σ, t.code = C.code → ScanCodes t)
    (hcH : C.code.lookup fHexByte = some ([(sB, .one), (sN, .one), (sI, .one), (sKk, .one)], hbFun, .one))
    (hcS : C.code.lookup fStr = some ([(sB, .one), (sN, .one), (sI, .one)], ssFun, .one))
    (fL : MlS) (hcL : C.code.lookup fL =
      some (linePs.map (fun p => (p, ShapeHOL.one)), prologue bytVL (bytVLineP C), .one))
    (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hx : kR0 ∈ D) (st : StateD)
    (hfs : FrontSt C F rb capD jN jL jE cap bufJ b pX C.H st)
    (ws0 : BitVec 64) (pl : LinePayload) (hpl : PlOK b (BitVec.ofNat 64 24) ws0 pl) (j0 j' : USize) (ik : UInt8)
    (idx : Nat) (rec : LineRec) (hle : lineEnd j0 ik idx pl = .ok rec j') (n : Nat) (hn : n ≠ 0) (hi : idx < cap)
    (h1 : Γ.get fTN = some (cellA C jN)) (h2 : Γ.get fTL = some (cellA C jL)) (h3 : Γ.get fTE = some (cellA C jE))
    (h4 : Γ.get fCap = some (BitVec.ofNat 64 cap)) (h5 : Γ.get kIx = some (BitVec.ofNat 64 (min idx natCap)))
    (h6 : Γ.get kS0 = some ws0)
    (h7 : Γ.get kBA = some (cellA C bufJ)) (h8 : Γ.get kBN = some (BitVec.ofNat 64 b.size))
    (h9 : Γ.get kRB = some (cellA C rb)) (h10 : Γ.get kCapD = some (BitVec.ofNat 64 capD))
    (hk : ∀ st' w s' H', FrontSt C F rb capD jN jL jE cap bufJ b pX H' st' →
      SpecR (Inv (ctxH C H') s' ((kR0, w) :: Γ) [] D) rest s' (k (.inl st')) R) :
    SpecR (Inv C s Γ M D) (.seq (.call (some (some (.local, kR0), none)) fL lineArgs) rest) s
      (applyLine st rec n >>= k) R := by
  obtain ⟨kk, a, hm, hta, he⟩ := plOK_tag (by decide) (by decide) hpl
  obtain rfl := tag_24 hm hta
  obtain ⟨v, e, r', hws, hsc', rfl⟩ := objPl (sc := scanQuotedHex)
    (wrap := fun n => LinePayload.expr (.byteArrayVal n)) he
  subst hws
  rw [lineEnd_expr hle, applyLine_expr _ _ _ _ hn]
  simp only [bind_assoc, pure_bind]
  have hbuf : BufOK C bufJ b := by have := hfs.buf; rwa [ctxH_self] at this
  exact specR_exLineCall kR0 fL bytVL _ lineArgs _ rfl hx hcL
    (evAll_lineArgs Γ C jN jL jE cap _ _ bufJ b.size rb capD h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    (bytVL_none C jN jL jE cap _ _ bufJ b.size rb capD) st idx _ hi hfs
    (bytVLine_spec ra C hok hcB hsc hcH hcS s _ [] _ (fun x hx => List.mem_append_right _ hx)
      st jE cap hfs.tE hfs.lay.cap8 bufJ b hbuf v e r' hsc' idx (lineEnv_TE ..) (lineEnv_Cap ..) (lineEnv_I ..)
      (lineEnv_Pos ..) (lineEnv_BA ..) (lineEnv_BN ..))
    hk

end

end ConPanqueque.Front
