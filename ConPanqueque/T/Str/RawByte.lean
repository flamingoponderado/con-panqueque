import ConPanqueque.T.Str.Proj
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena

/-!
# `ByteArray.size` and `ByteArray.getAsNat!` on literals

* `rawByteSize(h)`: `rawByteLit? h`, answering only the size: `0` for `none`, else the size plus one (nothing is
  copied);
* `rawByte(h)`: `rawByteLit? h`, a fresh block of the bytes, `0` for `none`;
* `byteAt(b, i)`: `byteGetAsNat` at a block of bytes and a block of limbs;
* `natByteSize(fu, d, b)`, `natByteGet(fu, d, a, b)`: the twin's `reduceNatByteSize` and `reduceNatByteGet`, as
  `T/Big/ReduceNat.lean` calls them (`RdBytes`).  Both put the heap back on success, as `rdSucc` does.
-/

namespace ConPanqueque.T.Str

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc (limbs)

def rbH := ofString "rbh"
def rbW := ofString "rbw"
def rbX := ofString "rbx"
def fRawBS := ofString "rawByteSize"
def fRawB := ofString "rawByte"
def rbLocals : List MlS := vwLocals ++ [rbW, rbX]

def rbsBody : ProgHOL 64 := prologue rbLocals
  (.ite (tagIsE rbH 8)
    (nodeP rbH (.seq (.assign .local rbW (.load .one (vv lRp)))
      (.ite (.cmp .equal (vv rbW) (.const 2)) (.return (vv lRn)) (.return (.const 0)))))
    (.return (.const 0)))

def rbBody (C : Ctx) : ProgHOL 64 := prologue rbLocals
  (.ite (tagIsE rbH 8)
    (nodeP rbH (.seq (.assign .local rbW (.load .one (vv lRp)))
      (.ite (.cmp .equal (vv rbW) (.const 2))
        (.seq (.call (some (some (.local, rbX), none)) fLitH [vv rbH]) (.return (vv rbX)))
        (.return (.const 0)))))
    (.return (.const 0)))

section
variable {σ : Type}

/-- `rawByteSize`'s answer. -/
def PostRS (C : Ctx) (s : AState) (o : Option ByteArray) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ SR C s st ∧ match o with
    | none => w = 0
    | some b => w = BitVec.ofNat 64 (b.size + 1) ∧ b.size + 1 < 2 ^ 61

/-- `rawByte`'s answer. -/
def PostRB (C : Ctx) (s : AState) (o : Option ByteArray) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ ∃ H', C.H <+: H' ∧ SR (ctxH C H') s st ∧ match o with
    | none => w = 0
    | some b => ∃ ob, w = cellA C ob ∧ BlkAt H' ob (Enc.bytesW b)

theorem postRS_locals (C : Ctx) (s : AState) : ∀ (a : Option ByteArray) w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostRS C s a w s' st → PostRS C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, sr_of_eq h2 rfl rfl rfl rfl, h3⟩

theorem postRB_locals (C : Ctx) (s : AState) : ∀ (a : Option ByteArray) w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostRB C s a w s' st → PostRB C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, H', h2, h3, h4⟩ => ⟨h1, H', h2, sr_of_eq h3 rfl rfl rfl rfl, h4⟩

theorem bytesW_len (b : ByteArray) : (Enc.bytesW b).length = b.size := by
  rw [Enc.bytesW, List.length_map]; rfl

/-- **`rawByteSize`**. -/
theorem rbs_spec (C : Ctx) (s : AState) (h : EIdx) :
    SpecR (σ := σ) (Pre C s ([rbH].zip [Enc.idxW h])) rbsBody s (rawByteLit? h) (PostRS C s) := by
  refine specR_prologue (postRS_locals C s) (Knot.params_none C _ [rbH] _ (by decide) (by decide)) ?_
  have hret0 : ∀ {Γ : Env} {M : Mem}, SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ rbLocals)) (.return (.const 0)) s
      (pure none) (PostRS C s) := fun {Γ M} =>
    specR_returnI _ 0 rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, rfl⟩)
  unfold rawByteLit?
  refine specR_tagIteV rbH h 8 (by decide) (by decide) (by simp +decide [Env.get, ctxEnv]) (fun ha => ?_) (fun ha => ?_)
  swap
  · rw [show (h.tag == ETag.lit) = false from beq_false_of_ne ha]; exact hret0
  rw [show (h.tag == ETag.lit) = true by rw [ha]; rfl]
  simp only [ite_true]
  refine specR_litNodeI rbH h ha (by simp +decide [Env.get, ctxEnv]) (by decide)
    (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (fun l P hv hln => ?_)
  cases l with
  | natVal n =>
    refine specR_loadI' rbW (vv lRp) P (P + BitVec.ofNat 64 0) 0 (by decide) (by simp [vwΓ]) (by simp) (wordsAt_mem0 P 0 _ _) ?_
    exact specR_boolI _ false (sev_eqB (v1 := 0) (v2 := 2) (by simp) rfl (by decide)) (fun h => absurd h (by decide)) (fun _ => hret0)
  | strVal n =>
    refine specR_loadI' rbW (vv lRp) P (P + BitVec.ofNat 64 0) 1 (by decide) (by simp [vwΓ]) (by simp) (wordsAt_mem0 P 1 _ _) ?_
    exact specR_boolI _ false (sev_eqB (v1 := 1) (v2 := 2) (by simp) rfl (by decide)) (fun h => absurd h (by decide)) (fun _ => hret0)
  | byteArrayVal b =>
    have hl : (encEView (.lit (.byteArrayVal b))).length = b.size + 1 := by
      show (2 :: Enc.bytesW b).length = _; rw [List.length_cons, bytesW_len]
    refine specR_loadI' rbW (vv lRp) P (P + BitVec.ofNat 64 0) 2 (by decide) (by simp [vwΓ]) (by simp) (wordsAt_mem0 P 2 _ _) ?_
    refine specR_boolI _ true (sev_eqB (v1 := 2) (v2 := 2) (by simp) rfl (by simp)) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_returnI _ (BitVec.ofNat 64 (b.size + 1)) (by rw [← hl]; simp +decide [vwΓ, Env.get])
      (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, rfl, by rw [← hl]; exact hln⟩)

/-- **`rawByte`**. -/
theorem rb_spec (C : Ctx) (hok : CtxOK C)
    (hlit : C.code.lookup fLitH = some ([cH].map (fun p => (p, ShapeHOL.one)), litBody C, .one)) (s : AState) (h : EIdx) :
    SpecR (σ := σ) (Pre C s ([rbH].zip [Enc.idxW h])) (rbBody C) s (rawByteLit? h) (PostRB C s) := by
  refine specR_prologue (postRB_locals C s) (Knot.params_none C _ [rbH] _ (by decide) (by decide)) ?_
  have hret0 : ∀ {Γ : Env} {M : Mem}, SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ rbLocals)) (.return (.const 0)) s
      (pure none) (PostRB C s) := fun {Γ M} =>
    specR_returnI _ 0 rfl (fun t ht => ⟨rfl, C.H, List.prefix_refl _, sr_of_eq ht.sr rfl rfl rfl rfl, rfl⟩)
  unfold rawByteLit?
  refine specR_tagIteV rbH h 8 (by decide) (by decide) (by simp +decide [Env.get, ctxEnv]) (fun ha => ?_) (fun ha => ?_)
  swap
  · rw [show (h.tag == ETag.lit) = false from beq_false_of_ne ha]; exact hret0
  rw [show (h.tag == ETag.lit) = true by rw [ha]; rfl]
  simp only [ite_true]
  refine specR_litNodeI rbH h ha (by simp +decide [Env.get, ctxEnv]) (by decide)
    (by simp +decide [Env.get, ctxEnv]) (by simp +decide [Env.get, ctxEnv]) (by decide) (fun l P hv _ => ?_)
  cases l with
  | natVal n =>
    refine specR_loadI' rbW (vv lRp) P (P + BitVec.ofNat 64 0) 0 (by decide) (by simp [vwΓ]) (by simp) (wordsAt_mem0 P 0 _ _) ?_
    exact specR_boolI _ false (sev_eqB (v1 := 0) (v2 := 2) (by simp) rfl (by decide)) (fun h => absurd h (by decide)) (fun _ => hret0)
  | strVal n =>
    refine specR_loadI' rbW (vv lRp) P (P + BitVec.ofNat 64 0) 1 (by decide) (by simp [vwΓ]) (by simp) (wordsAt_mem0 P 1 _ _) ?_
    exact specR_boolI _ false (sev_eqB (v1 := 1) (v2 := 2) (by simp) rfl (by decide)) (fun h => absurd h (by decide)) (fun _ => hret0)
  | byteArrayVal b =>
    refine specR_loadI' rbW (vv lRp) P (P + BitVec.ofNat 64 0) 2 (by decide) (by simp [vwΓ]) (by simp) (wordsAt_mem0 P 2 _ _) ?_
    refine specR_boolI _ true (sev_eqB (v1 := 2) (v2 := 2) (by simp) rfl (by simp)) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_litCopyI hok hlit rbX (vv rbH) h _ 2 (Enc.bytesW b) (by decide)
      (by simp only [sev_vv, Env.get, show ¬ rbH = rbW by decide, ite_false]; rw [vwΓ_get _ (by decide)]; simp +decide [Env.get, ctxEnv])
      hv rfl (fun H1 o hp1 _ hbk => ?_)
    exact specR_returnI _ (cellA C o) (by simp)
      (fun t ht => ⟨rfl, H1, hp1, sr_of_eq ht.sr rfl rfl rfl rfl, o, rfl, hbk⟩)

end

/-! ## The byte at an index -/

def baB := ofString "bab"
def baI := ofString "bai"
def baL := ofString "bal"
def baK := ofString "bak"
def baV := ofString "bav"
def fByteAt := ofString "byteAt"
def baParams : List MlS := [baB, baI]

/-- `byteAt(b, i)`: `b` a block of bytes, `i` a block of limbs; `0` out of bounds. -/
def baBody : ProgHOL 64 := prologue [baL, baK, baV]
  (.seq (.assign .local baL (.load .one (vv baB)))
  (.seq (.assign .local baK (.load .one (vv baI)))
  (.ite (.cmp .equal (vv baK) (.const 0))
    (.ite (.cmp .equal (vv baL) (.const 0)) (.return (.const 0))
      (.seq (.assign .local baV (.load .one (.op .add [vv baB, .const 8]))) (.return (vv baV))))
  (.ite (.cmp .equal (vv baK) (.const 1))
    (.seq (.assign .local baV (.load .one (.op .add [vv baI, .const 8])))
    (.ite (.cmp .lower (vv baV) (vv baL))
      (.seq (.assign .local baV (.op .add [vv baB, .shift .lsl (.op .add [vv baV, .const 1]) (.const 3)]))
      (.seq (.assign .local baV (.load .one (vv baV))) (.return (vv baV))))
      (.return (.const 0))))
    (.return (.const 0))))))

section
variable {σ : Type}

def PostW (C : Ctx) (a : Nat) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop := w = BitVec.ofNat 64 a ∧ SR C s' st

theorem bytesW_get {H : List (BitVec 64)} {o : Nat} {b : ByteArray} (hb : BlkAt H o (Enc.bytesW b)) (i : Nat) (hi : i < b.size) :
    H[o + 1 + i]? = some (BitVec.ofNat 64 (byteGetAsNat b i)) := by
  have h := hb.2 i (by rw [bytesW_len]; exact hi)
  rw [h]; simp only [Enc.bytesW, List.getElem_map, byteGetAsNat, hi, dite_true]; rfl

/-- **`byteAt`**. -/
theorem ba_spec (C : Ctx) (hok : CtxOK C) (s : AState) (b : ByteArray) (i ob oi : Nat) (hb : BlkAt C.H ob (Enc.bytesW b))
    (hi : BlkAt C.H oi (limbs i)) :
    SpecR (σ := σ) (Pre C s (baParams.zip [cellA C ob, cellA C oi])) baBody s (pure (byteGetAsNat b i)) (PostW C) := by
  refine specR_prologue (fun _ _ _ _ _ h => ⟨h.1, sr_of_eq h.2 rfl rfl rfl rfl⟩)
    (Knot.params_none C _ baParams _ (by decide) (by decide)) ?_
  have hret : ∀ {Γ : Env} {M : Mem} (e : ExpHOL 64), sev Γ e = some (BitVec.ofNat 64 (byteGetAsNat b i)) →
      SpecR (σ := σ) (Inv C s Γ M (ctxLocals ++ [baL, baK, baV])) (.return e) s
      (pure (byteGetAsNat b i)) (PostW C) := fun {Γ M} e he =>
    specR_returnI _ _ he (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_atEntry fun t0 ht0 => ?_
  have hsb := blk_small0 hok ht0.sr hb
  have hsi := blk_small0 hok ht0.sr hi
  have hb1 := hb.1
  rw [bytesW_len] at hsb hb1
  refine UD.specR_heapLoadI' baL (vv baB) ob _ hb1 (by decide) (by simp +decide [Env.get, baParams, ctxEnv]) ?_
  refine UD.specR_heapLoadI' baK (vv baI) oi _ hi.1 (by decide) (by simp +decide [Env.get, baParams, ctxEnv]) ?_
  refine specR_boolI _ (decide ((limbs i).length = 0)) (sev_eqB (v1 := BitVec.ofNat 64 (limbs i).length)
    (v2 := BitVec.ofNat 64 0) (by simp) rfl (by rw [ofNat_inj (by omega) (by omega)]; simp)) (fun h => ?_) (fun h => ?_)
  · have h0 : i = 0 := by
      have := (limbs_length_lt_iff i 0).mp (by have := of_decide_eq_true h; omega)
      simpa using this
    subst h0
    refine specR_boolI _ (decide (b.size = 0)) (sev_eqB (v1 := BitVec.ofNat 64 b.size)
      (v2 := BitVec.ofNat 64 0) (by simp +decide [Env.get]) rfl (by rw [ofNat_inj (by omega) (by omega)]; simp)) (fun h => ?_) (fun h => ?_)
    · have h := of_decide_eq_true h
      exact hret _ (by simp [byteGetAsNat, h, sev])
    · have h := of_decide_eq_false h
      refine UD.specR_heapLoadI' baV _ (ob + 1 + 0) _ (bytesW_get hb 0 (by omega)) (by decide)
        (by simp +decide [sev, Env.get, baParams, ctxEnv]; exact cellA_add8 C _) ?_
      exact hret _ (by simp)
  · have h := of_decide_eq_false h
    have h0 : i ≠ 0 := by rintro rfl; exact h (by rw [limbs_zero]; rfl)
    refine specR_boolI _ (decide ((limbs i).length = 1)) (sev_eqB (v1 := BitVec.ofNat 64 (limbs i).length)
      (v2 := BitVec.ofNat 64 1) (by simp) rfl (by rw [ofNat_inj (by omega) (by omega)]; simp)) (fun h1 => ?_) (fun h1 => ?_)
    · have h1 := of_decide_eq_true h1
      have hw : i < 2 ^ 64 := by
        have := (limbs_length_lt_iff i 1).mp (by omega); simpa [B] using this
      have hc : C.H[oi + 1 + 0]? = some (BitVec.ofNat 64 i) := by
        have h2 := hi.2 0 (by omega)
        have h3 : limbs i = [BitVec.ofNat 64 i] := by rw [limbs_word i hw]; simp [h0]
        rw [h2]; simp only [h3, List.getElem_cons_zero]
      refine UD.specR_heapLoadI' baV _ (oi + 1 + 0) _ hc (by decide)
        (by simp +decide [sev, Env.get, baParams, ctxEnv]; exact cellA_add8 C _) ?_
      refine specR_boolI _ (decide (i < b.size)) ?_ (fun h => ?_) (fun h => ?_)
      · exact sev_ltW (x := i) (y := b.size) _ (by simp) (by simp +decide [Env.get]) hw (by omega) (by simp)
      · have h := of_decide_eq_true h
        refine specR_assignI baV _ (cellA C (ob + 1 + i)) (by decide)
          (by simp +decide [sev, Env.get, baParams, ctxEnv]; exact slP_eq' C ob i (by omega)) ?_
        refine UD.specR_heapLoadI' baV (vv baV) _ _ (bytesW_get hb i h) (by decide) (by simp) ?_
        exact hret _ (by simp)
      · have h := of_decide_eq_false h
        exact hret _ (by simp only [byteGetAsNat, h, dite_false]; rfl)
    · have h1 := of_decide_eq_false h1
      have hw : ¬ i < b.size := by
        intro hlt
        have h2 := (limbs_length_lt_iff i 1).mpr (by simp [B]; omega)
        omega
      exact hret _ (by simp only [byteGetAsNat, hw, dite_false]; rfl)

end

/-! ## The two reductions -/

def bzM := ofString "bzm"
def bzW := ofString "bzw"
def bzX := ofString "bzx"
def bzV := ofString "bzv"
def bzI := ofString "bzi"
def bzG := ofString "bzg"
def bzR := ofString "bzr"

/-- `bzR := the literal of the word e`; the heap back; `return bzR + 1`. -/
def bzDone (e : ExpHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, bzR), none)) fLitW [e])
  (.seq (.assign .global gHt (.var .local bzM)) (.return (.op .add [vv bzR, .const 1])))

def bsBody : ProgHOL 64 := prologue [bzM, bzW, bzX, bzG, bzR]
  (.seq (.assign .local bzM (.var .global gHt))
  (.seq (.call (some (some (.local, bzW), none)) fW [vv kFu, vv kD, vv zB])
  (.seq (.call (some (some (.local, bzX), none)) fRawBS [vv bzW])
  (.ite (.cmp .equal (vv bzX) (.const 0)) (.return (.const 0))
  (.seq (.call (some (some (.local, bzG), none)) fLitByte [])
  (.ite (vv bzG) (bzDone (.op .sub [vv bzX, .const 1])) (.return (.const 0))))))))

def bgBody : ProgHOL 64 := prologue [bzM, bzW, bzX, bzV, bzI, bzG, bzR]
  (.seq (.assign .local bzM (.var .global gHt))
  (.seq (.call (some (some (.local, bzW), none)) fW [vv kFu, vv kD, vv zA])
  (.seq (.call (some (some (.local, bzX), none)) fRawB [vv bzW])
  (.ite (.cmp .equal (vv bzX) (.const 0)) (.return (.const 0))
  (.seq (.call (some (some (.local, bzV), none)) fW [vv kFu, vv kD, vv zB])
  (.seq (.call (some (some (.local, bzI), none)) fRaw [vv bzV])
  (.ite (.cmp .equal (vv bzI) (.const 0)) (.return (.const 0))
  (.seq (.call (some (some (.local, bzG), none)) fLitByte [])
  (.ite (vv bzG)
    (.seq (.call (some (some (.local, bzV), none)) fByteAt [vv bzX, vv bzI]) (bzDone (vv bzV)))
    (.return (.const 0)))))))))))

/-- The code the two reductions call (`litByteFound` apart). -/
structure RawByteCodes (C : Ctx) : Prop where
  big : BigCodes C
  raw : C.code.lookup fRaw = some ([(qH, ShapeHOL.one)], rnBody C, .one)
  w : C.code.lookup fW = some (kParams.map (fun p => (p, ShapeHOL.one)), whnfE C fWB, .one)
  rbs : C.code.lookup fRawBS = some ([(rbH, .one)], rbsBody, .one)
  rb : C.code.lookup fRawB = some ([(rbH, .one)], rbBody C, .one)
  ba : C.code.lookup fByteAt = some (baParams.map (fun p => (p, ShapeHOL.one)), baBody, .one)
  lw : C.code.lookup fLitW = some ([(wV, .one)], lwBody C, .one)

section
variable {σ : Type}

theorem cellA_ne0' {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {t : PState σ} (hsr : SR (ctxH C H) s t)
    {o : Nat} {xs : List (BitVec 64)} (hb : BlkAt H o xs) : cellA C o ≠ 0 := by
  refine ExSP.cellA_ne0 C hok o ?_
  obtain ⟨H', hp', ha'⟩ := hsr.heap
  have := blkAt_len hb; have := hp'.length_le; have := ha'.len; simp only [ctxH] at *; omega

/-- The common tail: a small number's literal, at image `H1` above the mark `Hm`. -/
theorem bzDone_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) {C : Ctx} (hok : CtxOK C) (hc : RawByteCodes C)
    {Hm H1 : List (BitVec 64)} (hp0 : C.H <+: Hm) (hp1 : Hm <+: H1) {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    (e : ExpHOL 64) (v : Nat) (hv : v < 2 ^ 64) (he : sev Γ e = some (BitVec.ofNat 64 v)) (hD : bzR ∈ D)
    (hM : Γ.get bzM = some (cellA C Hm.length)) :
    SpecR (σ := σ) (Inv (ctxH C H1) s Γ M D) (bzDone e) s (internE (.lit (.natVal v)) >>= fun x => pure (some x)) (UD.PostO C) := by
  refine specR_callKH (C := ctxH C H1) bzR fLitW [wV] [e] (lwBody C) [BitVec.ofNat 64 v] (by decide) rfl hD hc.lw
    ⟨he, trivial⟩ (lw_spec ra (ctxH C H1) (ctxOK_H hok _) (bigCodes_H hc.big H1).litb s v hv) (fun r s1 H2 hp2 => ?_)
  refine specR_resetI (C := ctxH (ctxH C H1) H2) bzM Hm (hp1.trans hp2) (by simp +decide [Env.get]; exact hM) ?_
  exact specR_returnI _ (optWG Enc.idxW (some r)) (by simp [sev, optWG])
    (fun t ht => ⟨Hm, hp0, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

theorem ret0_at {C : Ctx} {H1 : List (BitVec 64)} (hp : C.H <+: H1) {s : AState} {Γ : Env} {M : Mem} {D : List MlS} :
    SpecR (σ := σ) (Inv (ctxH C H1) s Γ M D) (.return (.const 0)) s (pure none) (UD.PostO C) :=
  specR_returnI _ 0 rfl (fun t ht => ⟨H1, hp, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`natByteSize`**: `RdBytes.bsS`. -/
theorem bs_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx)
    (hok : CtxOK C) (hc : RawByteCodes C) (B : ProgHOL 64) (hLB : LitByteAt σ C B) (Q : AState → Prop)
    (hW : ∀ (H : List (BitVec 64)) s1, C.H <+: H → Q s1 → ∀ d e, d < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW e] (whnfE C fWB) s1 ((knot mode C n).whnf d e) (PostK (ctxH C H)))
    (s : AState) (d : Nat) (b : EIdx) (hs : Q s) (hd : d < 2 ^ 63) :
    SpecR (σ := σ) (Pre C s (bsParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW b])) bsBody s
      (reduceNatByteSize (knot mode C n) C.fe d b) (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (Knot.params_none C _ bsParams _ (by decide) (by decide)) ?_
  unfold reduceNatByteSize
  refine specR_markI bzM (by decide) (fun Hm hpm => ?_)
  refine specR_callKC (C := ctxH C Hm) bzW fW kParams _ (whnfE C fWB) [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW b]
    (by decide) rfl (by decide) hc.w ⟨by simp +decide [Env.get, bsParams, ctxEnv], by simp +decide [Env.get, bsParams, ctxEnv],
      by simp +decide [Env.get, bsParams, ctxEnv], trivial⟩ (hW Hm s hpm hs d b hd) (fun w1 s1 H1 hp1 _ => ?_)
  have hp01 := hpm.trans hp1
  change SpecR (Inv (ctxH C H1) _ _ _ _) _ _ _ _
  refine specR_callNIM (C := ctxH C H1) bzX fRawBS [rbH] [vv bzW] rbsBody [Enc.idxW w1] (by decide) rfl (by decide) hc.rbs
    ⟨by simp, trivial⟩ (PostRS (ctxH C H1) s1) (fun _ _ _ _ h => h.1 ▸ h.2.1)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [rbH] _ rfl hlk) (rbs_spec (ctxH C H1) s1 w1))
    (fun o w s2 st ⟨hs2, _, ho⟩ => ?_)
  subst hs2
  rcases o with _ | ba
  · simp only at ho; subst ho
    exact specR_boolI _ true (sev_eqB (v1 := 0) (v2 := 0) (by simp) rfl (by simp)) (fun _ => ret0_at hp01) (fun h => absurd h (by decide))
  obtain ⟨rfl, hsz⟩ := ho
  refine specR_boolI _ false (sev_eqB (v1 := BitVec.ofNat 64 (ba.size + 1)) (v2 := BitVec.ofNat 64 0) (by simp) rfl
    (by rw [ofNat_inj (by omega) (by omega)]; simp)) (fun h => absurd h (by decide)) (fun _ => ?_)
  dsimp only
  generalize hfl : C.fe.byteLitStoredBy = fl
  refine specR_congr (m' := (pure fl : AM Bool) >>= fun g => if g = true then
    (internE (.lit (.natVal ba.size)) >>= fun x => pure (some x)) else pure none) (by rfl) ?_
  refine callBR_spec (C := ctxH C H1) (ROk.pure _) bzG fLitByte [] [] B [] (by decide) rfl (by decide) hLB.1 trivial
    (hfl ▸ hLB.2 H1 hp01 s2) (fun g => ?_)
  refine specR_boolI _ g (by simp) (fun hb => ?_) (fun hb => ?_)
  swap
  · rw [hb]; exact ret0_at hp01
  rw [hb]
  simp only [ite_true]
  exact bzDone_spec ra hok hc hpm hp1 _ ba.size (by omega) (by simp +decide [sev, Env.get]; exact Ex.ofNat_succ_sub_one _)
    (by decide) (by simp +decide [Env.get])

/-- **`natByteGet`**: `RdBytes.bgS`. -/
theorem bg_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx)
    (hok : CtxOK C) (hc : RawByteCodes C) (B : ProgHOL 64) (hLB : LitByteAt σ C B)
    (Q : AState → Prop) (hQ : ∀ s1 d e a s2, Q s1 → (knot mode C n).whnf d e s1 = .ok (a, s2) → Q s2)
    (hW : ∀ (H : List (BitVec 64)) s1, C.H <+: H → Q s1 → ∀ d e, d < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW e] (whnfE C fWB) s1 ((knot mode C n).whnf d e) (PostK (ctxH C H)))
    (s : AState) (d : Nat) (a b : EIdx) (hs : Q s) (hd : d < 2 ^ 63) :
    SpecR (σ := σ) (Pre C s (bgParams.zip [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW a, Enc.idxW b])) bgBody s
      (reduceNatByteGet (knot mode C n) C.fe d a b) (UD.PostO C) := by
  refine specR_prologue (UD.postO_locals C) (Knot.params_none C _ bgParams _ (by decide) (by decide)) ?_
  unfold reduceNatByteGet
  refine specR_markI bzM (by decide) (fun Hm hpm => ?_)
  refine specR_callKC (C := ctxH C Hm) bzW fW kParams _ (whnfE C fWB) [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW a]
    (by decide) rfl (by decide) hc.w ⟨by simp +decide [Env.get, bgParams, ctxEnv], by simp +decide [Env.get, bgParams, ctxEnv],
      by simp +decide [Env.get, bgParams, ctxEnv], trivial⟩ (hW Hm s hpm hs d a hd) (fun w1 s1 H1 hp1 hr1 => ?_)
  have hs1 := hQ _ _ _ _ _ hs hr1
  change SpecR (Inv (ctxH C H1) _ _ _ _) _ _ _ _
  refine specR_callNIH (C := ctxH C H1) bzX fRawB [rbH] [vv bzW] (rbBody C) [Enc.idxW w1] (by decide) rfl (by decide) hc.rb
    ⟨by simp, trivial⟩ (PostRB (ctxH C H1) s1) (fun o w s' H' => s' = s1 ∧ match o with
      | none => w = 0
      | some b => ∃ ob, w = cellA C ob ∧ BlkAt H' ob (Enc.bytesW b))
    (fun o w s' st ⟨h1, H', hp, hsr, ho⟩ => ⟨H', hp, ⟨h1, ho⟩, h1 ▸ hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [rbH] _ rfl hlk)
      (rb_spec (ctxH C H1) (ctxOK_H hok H1) hc.big.lit s1 w1))
    (fun o w s2 H2 hp2 ⟨hs2, ho⟩ => ?_)
  subst hs2
  change SpecR (Inv (ctxH C H2) _ _ _ _) _ _ _ _
  have hp12 := hp1.trans hp2
  rcases o with _ | ba
  · simp only at ho; subst ho
    exact specR_boolI _ true (sev_eqB (v1 := 0) (v2 := 0) (by simp) rfl (by simp)) (fun _ => ret0_at (hpm.trans hp12))
      (fun h => absurd h (by decide))
  obtain ⟨ob, rfl, hbb⟩ := ho
  refine specR_atEntry fun t0 ht0 => ?_
  refine specR_boolI _ false (sev_eqB (v1 := cellA C ob) (v2 := 0) (by simp) rfl
    (by simpa using cellA_ne0' hok ht0.sr hbb)) (fun h => absurd h (by decide)) (fun _ => ?_)
  dsimp only
  refine specR_callKC (C := ctxH C H2) bzV fW kParams _ (whnfE C fWB) [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW b]
    (by decide) rfl (by decide) hc.w ⟨by simp +decide [Env.get, bgParams, ctxEnv], by simp +decide [Env.get, bgParams, ctxEnv],
      by simp +decide [Env.get, bgParams, ctxEnv], trivial⟩ (hW H2 s2 (hpm.trans hp12) hs1 d b hd) (fun w2 s3 H3 hp3 _ => ?_)
  change SpecR (Inv (ctxH C H3) _ _ _ _) _ _ _ _
  refine specR_callRN (C := ctxH C H3) (ctxOK_H hok _) (bigCodes_H hc.big _) hc.raw bzI (vv bzV) w2 (by decide)
    (by simp) (fun oi H4 x hp4 hx => ?_)
  change SpecR (Inv (ctxH C H4) _ _ _ _) _ _ _ _
  have hp14 := hp12.trans (hp3.trans hp4)
  rcases oi with _ | i
  · simp only at hx; subst hx
    exact specR_boolI _ true (sev_eqB (v1 := 0) (v2 := 0) (by simp) rfl (by simp)) (fun _ => ret0_at (hpm.trans hp14))
      (fun h => absurd h (by decide))
  obtain ⟨ox, rfl, hbx⟩ := hx
  change SpecR (Inv (ctxH C H4) s3 ((bzI, cellA C ox) :: _) _ _) _ _ _ _
  refine specR_atEntry fun t1 ht1 => ?_
  refine specR_boolI _ false (sev_eqB (v1 := cellA C ox) (v2 := 0) (by simp) rfl
    (by simpa using cellA_ne0' hok ht1.sr hbx)) (fun h => absurd h (by decide)) (fun _ => ?_)
  dsimp only
  generalize hfl : C.fe.byteLitStoredBy = fl
  refine specR_congr (m' := (pure fl : AM Bool) >>= fun g => if g = true then ((pure (byteGetAsNat ba i) : AM Nat) >>= fun v =>
    internE (.lit (.natVal v)) >>= fun x => pure (some x)) else pure none) (by rfl) ?_
  refine callBR_spec (C := ctxH C H4) (ROk.pure _) bzG fLitByte [] [] B [] (by decide) rfl (by decide) hLB.1 trivial
    (hfl ▸ hLB.2 H4 (hpm.trans hp14) s3) (fun g => ?_)
  refine specR_boolI _ g (by simp) (fun hb => ?_) (fun hb => ?_)
  swap
  · rw [hb]; exact ret0_at (hpm.trans hp14)
  rw [hb]
  simp only [ite_true]
  refine specR_callNIM (C := ctxH C H4) bzV fByteAt baParams [vv bzX, vv bzI] baBody [cellA C ob, cellA C ox] (by decide) rfl
    (by decide) hc.ba ⟨by simp +decide [Env.get], by simp +decide [Env.get], trivial⟩
    (fun v w s' st => (v < 2 ^ 64) ∧ PostW (ctxH C H4) v w s' st) (fun _ _ _ _ h => h.2.2)
    (fun u hu _ hlk => ?_) (fun v w s4 st ⟨hv, hw, _⟩ => ?_)
  · have hlt : byteGetAsNat ba i < 2 ^ 64 := by
      unfold byteGetAsNat; split
      · exact Nat.lt_trans (UInt8.toNat_lt _) (by decide)
      · decide
    refine specR_mono (specR_run (Knot.specR_of_pre u (pre_of_lookups hu baParams _ rfl hlk)
      (ba_spec (ctxH C H4) (ctxOK_H hok H4) s3 ba i ob ox (blkAt_mono hbb (hp3.trans hp4)) hbx))) (fun _ h => h)
      (fun v w s' st ⟨hr, h⟩ => ⟨?_, h⟩)
    simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    rw [← hr.1]; exact hlt
  subst hw
  exact bzDone_spec ra hok hc hpm hp14 _ v hv (by simp) (by decide) (by simp +decide [Env.get])

/-- **`RdBytes`**: the two reductions as `reduceNat` takes them. -/
theorem rdBytes_of (ra : ConPanqueque.Hash.RuntimeAssumptions) (mode : ConLeche.CheckMode) (n : Nat) (C : Ctx)
    (hok : CtxOK C) (hc : RawByteCodes C) (B : ProgHOL 64) (hLB : LitByteAt σ C B)
    (hbs : C.code.lookup fBSz = some (bsParams.map (fun p => (p, ShapeHOL.one)), bsBody, .one))
    (hbg : C.code.lookup fBGt = some (bgParams.map (fun p => (p, ShapeHOL.one)), bgBody, .one))
    (Q : AState → Prop) (hQ : ∀ s1 d e a s2, Q s1 → (knot mode C n).whnf d e s1 = .ok (a, s2) → Q s2)
    (hW : ∀ (H : List (BitVec 64)) s1, C.H <+: H → Q s1 → ∀ d e, d < 2 ^ 63 → Callee (σ := σ) (ctxH C H) kParams
      [BitVec.ofNat 64 n, BitVec.ofNat 64 d, Enc.idxW e] (whnfE C fWB) s1 ((knot mode C n).whnf d e) (PostK (ctxH C H))) :
    RdBytes (σ := σ) mode n C Q bsBody bgBody :=
  ⟨hbs, hbg, bs_spec ra mode n C hok hc B hLB Q hW, bg_spec ra mode n C hok hc B hLB Q hQ hW⟩

end

end ConPanqueque.T.Str
