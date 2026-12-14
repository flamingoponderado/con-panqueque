import ConPanqueque.T.Core.Wscoped
import ConPanqueque.T.Core.PTrie
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# `ienvOdGo`: the open part's depth, memoized on the handle

The env walk's steering function (`Arena/Core.lean`): `0` for a closed term, else one more than the deepest
child, capped at `ienvDepthMax + 1 = 129`. The port follows `wscopedBGo`'s (`Wscoped.lean`, same locals): the
memo is a persistent trie (`PTrie.lean`) keyed `(handle, 0)`, and the answer comes back as a fresh block
`[k, memo]`.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def fOd := ofString "ienvOdGo"
def odParams : List MlS := [wsF, wsH, wsM]

/-- The memo trie's levels. -/
def ptDepth : Nat := 10

def odPut (C : Ctx) : ProgHOL 64 :=
  .seq (.call (some (some (.local, wsN), none)) fPti
    [vv wsM2, vv wsH, .const 0, vv wsR, hashE (vv wsH) (.const 0), .const (BitVec.ofNat 64 ptDepth)])
  (wsRet C (vv wsR) (vv wsN))

/-- `min (k + 1) 129` into the memo and the answer block. -/
def odIns (C : Ctx) : ProgHOL 64 :=
  .seq (.assign .local wsR (.op .add [vv wsR, .const 1]))
  (.ite (.cmp .lower (.const 129) (vv wsR)) (.seq (.assign .local wsR (.const 129)) (odPut C)) (odPut C))

def odCall (k : MlS) (eH eM : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.call (some (some (.local, k), none)) fOd [.op .sub [vv wsF, .const 1], eH, eM])
  (.seq (.assign .local wsR (.load .one (vv k))) (.seq (.assign .local wsM2 (.load .one (.op .add [vv k, .const 8])))
    rest))

/-- `wsR := max wsI wsR`, then `rest`. -/
def odMaxK (rest : ProgHOL 64) : ProgHOL 64 :=
  .ite (.cmp .lower (vv wsR) (vv wsI)) (.seq (.assign .local wsR (vv wsI)) rest) rest

def odArm2 (C : Ctx) : ProgHOL 64 :=
  odCall wsK1 (vv wsC1) (vv wsM)
    (.ite (.cmp .lower (.const 128) (vv wsR)) (odIns C)
      (.seq (.assign .local wsI (vv wsR)) (odCall wsK2 (vv wsC2) (vv wsM2) (odMaxK (odIns C)))))

def odArm3 (C : Ctx) : ProgHOL 64 :=
  odCall wsK1 (vv wsC1) (vv wsM)
    (.ite (.cmp .lower (.const 128) (vv wsR)) (odIns C)
      (.seq (.assign .local wsI (vv wsR)) (odCall wsK2 (vv wsC2) (vv wsM2) (odMaxK
        (.ite (.cmp .lower (.const 128) (vv wsR)) (odIns C)
          (.seq (.assign .local wsI (vv wsR)) (odCall wsK3 (vv wsC3) (vv wsM2) (odMaxK (odIns C)))))))))

def odCore (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .equal (vv wsF) (.const 0)) (wsRet C (.const 129) (vv wsM))
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv wsH)) (.seq (storeDerived 9 10)
  (.seq (.assign .local wsB (ExI.bvarFieldE (vv lDo1)))
  (.ite (.op .and [.cmp .lower (vv wsB) (.const 32767), .cmp .notLower (.const 0) (vv wsB)])
    (wsRet C (.const 0) (vv wsM))
  (.seq (.call (some (some (.local, wsL), none)) fPtl
      [vv wsM, vv wsH, .const 0, hashE (vv wsH) (.const 0), .const (BitVec.ofNat 64 ptDepth)])
  (.ite (.cmp .notEqual (vv wsL) (.const 0)) (wsRet C (.op .sub [vv wsL, .const 1]) (vv wsM))
  (.seq (.assign .local lFl (vv lFle)) (.seq (.assign .local lDh (vv wsH)) (.seq eViewP
  (.ite (.cmp .equal (vv lDg) (.const 4))
    (.seq (.assign .local wsC1 (.load .one (vv lRp)))
      (.seq (.assign .local wsC2 (.load .one (.op .add [vv lRp, .const 8]))) (odArm2 C)))
  (.ite (.cmp .equal (vv lDg) (.const 5))
    (.seq (.assign .local wsC1 (.load .one (vv lRp)))
      (.seq (.assign .local wsC2 (.load .one (.op .add [vv lRp, .const 8]))) (odArm2 C)))
  (.ite (.cmp .equal (vv lDg) (.const 6))
    (.seq (.assign .local wsC1 (.load .one (vv lRp)))
      (.seq (.assign .local wsC2 (.load .one (.op .add [vv lRp, .const 8]))) (odArm2 C)))
  (.ite (.cmp .equal (vv lDg) (.const 7))
    (.seq (.assign .local wsC1 (.load .one (vv lRp)))
      (.seq (.assign .local wsC2 (.load .one (.op .add [vv lRp, .const 8])))
        (.seq (.assign .local wsC3 (.load .one (.op .add [vv lRp, .const 16]))) (odArm3 C))))
  (.ite (.cmp .equal (vv lDg) (.const 9))
    (.seq (.assign .local wsC1 (.load .one (.op .add [vv lRp, .const 8]))) (odCall wsK1 (vv wsC1) (vv wsM) (odIns C)))
    (.seq (.assign .local wsR (.const 0)) (.seq (.assign .local wsM2 (vv wsM)) (odIns C))))))))))))))))))

def odBody (C : Ctx) : ProgHOL 64 := prologue wsLocals (odCore C)

structure OdCodes (C : Ctx) : Prop where
  ml : C.code.lookup fMl = some (mlParams.map (fun p => (p, ShapeHOL.one)), mlBody, .one)
  ptl : C.code.lookup fPtl = some (ptlParams.map (fun p => (p, ShapeHOL.one)), ptlBody, .one)
  pti : C.code.lookup fPti = some (ptiParams.map (fun p => (p, ShapeHOL.one)), ptiBody C, .one)
  self : C.code.lookup fOd = some (odParams.map (fun p => (p, ShapeHOL.one)), odBody C, .one)

/-- The depth memo as a trie keyed `(handle, 0)`; its values are at most `129`. -/
def OdRep (C : Ctx) (H : List (BitVec 64)) (p : BitVec 64) (m : Std.HashMap EIdx Nat) : Prop :=
  ∃ f, PTW C H 0 ptDepth p f ∧ (∀ t : EIdx, f (Enc.idxW t, 0) = (m[t]?).map (BitVec.ofNat 64)) ∧
    ∀ (t : EIdx) v, m[t]? = some v → v ≤ 129

theorem odRep_empty (C : Ctx) (H : List (BitVec 64)) : OdRep C H 0 ∅ :=
  ⟨fun _ => none, ptw_zero C H 0 ptDepth, fun _ => by simp, fun _ _ h => by simp at h⟩

theorem odRep_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {p : BitVec 64}
    {m : Std.HashMap EIdx Nat} (h : OdRep C H p m) : OdRep C H' p m :=
  let ⟨f, h1, h2, h3⟩ := h; ⟨f, ptw_mono hp h1, h2, h3⟩

theorem odRep_insert {C : Ctx} {H : List (BitVec 64)} {p' : BitVec 64} {m : Std.HashMap EIdx Nat}
    {f : BitVec 64 × BitVec 64 → Option (BitVec 64)}
    (he : ∀ t : EIdx, f (Enc.idxW t, 0) = (m[t]?).map (BitVec.ofNat 64)) (hb : ∀ (t : EIdx) v, m[t]? = some v → v ≤ 129)
    (t : EIdx) (r : Nat) (hr : r ≤ 129)
    (hm : PTW C H 0 ptDepth p' (hmUpdW f (Enc.idxW t, 0) (BitVec.ofNat 64 r))) :
    OdRep C H p' (m.insert t r) := by
  refine ⟨_, hm, fun t' => ?_, fun t' v hv => ?_⟩
  · rw [Std.HashMap.getElem?_insert]
    unfold hmUpdW
    by_cases e : t = t'
    · subst e; simp
    · have : ¬ ((Enc.idxW t', (0 : BitVec 64)) = (Enc.idxW t, 0)) := by
        simp only [Prod.mk.injEq, and_true]
        intro e1; exact e (idxW_inj e1).symm
      rw [ite_eq_right this]
      have h1 : (t == t') = false := by simpa using e
      rw [h1]
      exact he t'
  · rw [Std.HashMap.getElem?_insert] at hv
    split at hv
    · cases hv; exact hr
    · exact hb t' v hv

section
variable {σ : Type}

/-- The answer and memo as a fresh pair block, nothing else changes. -/
def PostOd (C : Ctx) (s : AState) (km : Nat × Std.HashMap EIdx Nat) (w : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  s' = s ∧ ∃ H' o pm, C.H <+: H' ∧ w = cellA C o ∧ H'[o]? = some (BitVec.ofNat 64 km.1) ∧ H'[o + 1]? = some pm ∧
    OdRep C H' pm km.2 ∧ km.1 ≤ 129 ∧ SR (ctxH C H') s st

theorem postOd_locals (C : Ctx) (s : AState) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostOd C s a w s' st → PostOd C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, H', o, pm, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨h1, H', o, pm, h2, h3, h4, h5, h6, h7, sr_of_eq h8 rfl rfl rfl rfl⟩

theorem specR_odRetI {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} (er em : ExpHOL 64) (k : Nat) (hk : k ≤ 129) (pm : BitVec 64) (m : Std.HashMap EIdx Nat)
    (hD : wsO ∈ D) (her : ∀ w, sev ((wsO, w) :: Γ) er = some (BitVec.ofNat 64 k)) (hem : ∀ w, sev ((wsO, w) :: Γ) em = some pm)
    (hrep : OdRep C H pm m) (h0 : C.H <+: H) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (wsRet C er em) s (pure (k, m)) (PostOd C s) := by
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  refine specR_allocI (C := ctxH C H) wsO (.const 16) 2 (by omega) hD (fun _ => rfl) (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : H <+: H1 := hp1
  have hL := hp1'.length_le
  change SpecR (Inv (ctxH C (H1 ++ ws)) s ((wsO, cellA C H1.length) :: Γ) _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (vv wsO) er H1.length (by show _ < (H1 ++ ws).length; simp; omega)
    (BitVec.ofNat 64 k) (by simp <;> rfl) (her _) ?_
  change SpecR (Inv (ctxH C ((H1 ++ ws).set H1.length (BitVec.ofNat 64 k))) _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv wsO, .const 8]) em (H1.length + 1)
    (by show _ < ((H1 ++ ws).set _ _).length; simp; omega) pm (by simp +decide [sev]; exact cellA_add8 C _) (hem _) ?_
  have g0 : (((H1 ++ ws).set H1.length (BitVec.ofNat 64 k)).set (H1.length + 1) pm)[H1.length]? =
      some (BitVec.ofNat 64 k) := by
    simp [List.getElem?_set, hws]
  have g1 : (((H1 ++ ws).set H1.length (BitVec.ofNat 64 k)).set (H1.length + 1) pm)[H1.length + 1]? = some pm := by
    simp [List.getElem?_set, hws]
  have hpre : H <+: ((H1 ++ ws).set H1.length (BitVec.ofNat 64 k)).set (H1.length + 1) pm :=
    prefix_set_ge (prefix_set_ge (hp1'.trans (List.prefix_append _ _)) _ (by omega) _) _ (by omega) _
  exact specR_returnI _ (cellA C H1.length) (by simp +decide [Env.get] <;> rfl)
    (fun t ht => ⟨rfl, _, H1.length, pm, h0.trans hpre, rfl, g0, g1, odRep_mono hpre hrep, hk,
      sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end


section
variable {σ : Type}

theorem specR_odPutI {C : Ctx} (hok : CtxOK C) (hc : OdCodes C) {H : List (BitVec 64)} {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} (t : EIdx) (r : Nat) (hr : r ≤ 129) (pm : BitVec 64) (m : Std.HashMap EIdx Nat)
    (hD : wsN ∈ D ∧ wsO ∈ D) (hH : Γ.get wsH = some (Enc.idxW t)) (hR : Γ.get wsR = some (BitVec.ofNat 64 r))
    (hM : Γ.get wsM2 = some pm) (hrep : OdRep C H pm m) (h0 : C.H <+: H) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (odPut C) s (pure (r, m.insert t r)) (PostOd C s) := by
  obtain ⟨f, hpt, he, hb⟩ := hrep
  unfold odPut
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure (r, m.insert t r)) (by simp) ?_
  refine specR_callNIH (C := ctxH C H) wsN fPti ptiParams
    [vv wsM2, vv wsH, .const 0, vv wsR, hashE (vv wsH) (.const 0), .const (BitVec.ofNat 64 ptDepth)] (ptiBody C)
    [pm, Enc.idxW t, 0, BitVec.ofNat 64 r, hmHash (Enc.idxW t) 0 >>> (2 * 0), BitVec.ofNat 64 ptDepth]
    (by decide) rfl hD.1 hc.pti
    ⟨by simp [sev, hM], by simp [sev, hH], rfl, by simp [sev, hR],
      by show sev Γ _ = _; rw [sev_hashE (a := Enc.idxW t) (b := 0) (by simp [sev, hH]) (by simp [sev])]; simp, rfl, trivial⟩
    (PostPI C H s 0 ptDepth f (Enc.idxW t, 0) (BitVec.ofNat 64 r))
    (fun _ w s' H' => s' = s ∧ PTW C H' 0 ptDepth w (hmUpdW f (Enc.idxW t, 0) (BitVec.ofNat 64 r)))
    (fun _ w s' st ⟨h1, H', h2, h3, h4⟩ => ⟨H', h2, ⟨h1, h3⟩, by subst h1; exact h4⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ptiParams _ rfl hlk)
      (pti_spec C hok hc.pti (Enc.idxW t) 0 (BitVec.ofNat 64 r) ptDepth (by decide) 0 H pm f s hpt))
    (fun _ w s' H' hp ⟨hs', hpt'⟩ => ?_)
  subst s'
  exact specR_odRetI hok (vv wsR) (vv wsN) r hr w (m.insert t r) hD.2
    (fun w => by simp [Env.get, hR]) (fun w => by simp [Env.get])
    (odRep_insert he hb t r hr hpt') (h0.trans hp)

theorem specR_odInsI {C : Ctx} (hok : CtxOK C) (hc : OdCodes C) {H : List (BitVec 64)} {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} (t : EIdx) (k : Nat) (hk : k ≤ 129) (pm : BitVec 64) (m : Std.HashMap EIdx Nat)
    (hD : wsR ∈ D ∧ wsN ∈ D ∧ wsO ∈ D) (hH : Γ.get wsH = some (Enc.idxW t)) (hR : Γ.get wsR = some (BitVec.ofNat 64 k))
    (hM : Γ.get wsM2 = some pm) (hrep : OdRep C H pm m) (h0 : C.H <+: H) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (odIns C) s
      (pure (min (k + 1) (ienvDepthMax + 1), m.insert t (min (k + 1) (ienvDepthMax + 1)))) (PostOd C s) := by
  unfold odIns
  refine specR_assignI wsR _ (BitVec.ofNat 64 (k + 1)) hD.1 (by simp [sev, hR]; rw [← hm_ofNat_add]) ?_
  have e129 : ienvDepthMax + 1 = 129 := rfl
  rw [e129]
  have hlt := Big.word_lt_iff 129 (k + 1) (by unfold B; omega) (by unfold B; omega)
  by_cases g : 129 < k + 1
  · rw [Nat.min_eq_right (by omega)]
    refine specR_ifI _ 1 (by simp [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hlt.mpr g)
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_assignI wsR (.const 129) (BitVec.ofNat 64 129) hD.1 rfl ?_
    exact specR_odPutI hok hc t 129 (Nat.le_refl _) pm m hD.2 (by simp [Env.get, hH]) (by simp [Env.get])
      (by simp [Env.get, hM]) hrep h0
  · rw [Nat.min_eq_left (by omega)]
    refine specR_ifI _ 0 (by simp [sev, Env.get, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_odPutI hok hc t (k + 1) (by omega) pm m hD.2 (by simp [Env.get, hH]) (by simp [Env.get])
      (by simp [Env.get, hM]) hrep h0

end


section
variable {σ : Type}

theorem od_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ wsLocals → (ctxEnv C ++ odParams.zip vals).get x = none :=
  Knot.params_none C wsLocals odParams vals (by decide) (by decide)

/-- The walk's spec at fuel `n`, for every argument. -/
def OdRec (C : Ctx) (n : Nat) : Prop :=
  ∀ (t : EIdx) (m : Std.HashMap EIdx Nat) (H : List (BitVec 64)) (s : AState) (pm : BitVec 64),
    C.H <+: H → OdRep C H pm m →
    SpecR (σ := σ) (Pre (ctxH C H) s (odParams.zip [BitVec.ofNat 64 n, Enc.idxW t, pm]))
      (odBody C) s (ienvOdGo m n t) (PostOd C s)

/-- One recursive call, then the pair block read back. -/
theorem specR_odCallI {α : Type} {C : Ctx} (hok : CtxOK C) (hc : OdCodes C) {n : Nat} (ih : OdRec (σ := σ) C n)
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Nat × Std.HashMap EIdx Nat → AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (eH eM : ExpHOL 64) (t : EIdx) (pm : BitVec 64) (m : Std.HashMap EIdx Nat)
    (hx : x ∈ D ∧ wsR ∈ D ∧ wsM2 ∈ D) (hxn : x ≠ wsR ∧ wsM2 ≠ x) (hp : C.H <+: H) (hrep : OdRep C H pm m)
    (hF : Γ.get wsF = some (BitVec.ofNat 64 (n + 1))) (heH : sev Γ eH = some (Enc.idxW t)) (heM : sev Γ eM = some pm)
    (hk : ∀ (km : Nat × Std.HashMap EIdx Nat) H' pm' w, C.H <+: H' → OdRep C H' pm' km.2 → km.1 ≤ 129 →
      SpecR (Inv (ctxH C H') s ((wsM2, pm') :: (wsR, BitVec.ofNat 64 km.1) :: (x, w) :: Γ) [] D) rest s (k km) R) :
    SpecR (Inv (ctxH C H) s Γ M D) (odCall x eH eM rest) s (ienvOdGo m n t >>= k) R := by
  unfold odCall
  refine specR_callNIA (C := ctxH C H) x fOd odParams [.op .sub [vv wsF, .const 1], eH, eM] (odBody C)
    [BitVec.ofNat 64 n, Enc.idxW t, pm] (by decide) rfl hx.1 hc.self
    ⟨by simp [sev, hF]; exact Ex.ofNat_succ_sub_one _, heH, heM, trivial⟩
    (PostOd C s)
    (fun km w s' H' => s' = s ∧ C.H <+: H' ∧ ∃ o pm', w = cellA C o ∧ H'[o]? = some (BitVec.ofNat 64 km.1) ∧
      H'[o + 1]? = some pm' ∧ OdRep C H' pm' km.2 ∧ km.1 ≤ 129)
    (fun km w s' st ⟨h1, H', o, pm', hp', hw, h0, h1', hrep', hle, hsr⟩ =>
      ⟨H', ⟨h1, hp', o, pm', hw, h0, h1', hrep', hle⟩, by subst h1; exact hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu odParams _ rfl hlk) (ih t m H s pm hp hrep))
    (fun km w s' H' ⟨hs', hp', o, pm', hw, h0, h1', hrep', hle⟩ => ?_)
  subst hs' hw
  refine UD.specR_heapLoadI' (C := ctxH C H') wsR (vv x) o (BitVec.ofNat 64 km.1) h0 hx.2.1 (by simp [Env.get]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H') wsM2 (.op .add [vv x, .const 8]) (o + 1) pm' h1' hx.2.2
    (by simp [sev, Env.get, hxn.1]; exact (cellA_add8 C o : _)) ?_
  exact hk km H' pm' (cellA C o) hp' hrep' hle

theorem od_lt128 (k : Nat) (hk : k ≤ 129) :
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (128#64) (BitVec.ofNat 64 k) = decide (128 < k) := by
  have := Big.word_lt_iff 128 k (by unfold B; omega) (by unfold B; omega)
  simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  by_cases g : 128 < k
  · simp only [g, decide_true]; exact decide_eq_true (this.mpr g)
  · simp only [g, decide_false]; exact decide_eq_false (fun x => g (this.mp x))

theorem od_ltw (a b : Nat) (ha : a ≤ 129) (hb : b ≤ 129) :
    Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  have := Big.word_lt_iff a b (by unfold B; omega) (by unfold B; omega)
  simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  by_cases g : a < b
  · simp only [g, decide_true]; exact decide_eq_true (this.mpr g)
  · simp only [g, decide_false]; exact decide_eq_false (fun x => g (this.mp x))

/-- What the arms hand the insert. -/
def OdIns (C : Ctx) (s : AState) (D : List MlS) (t : EIdx) {β : Type} (K : Nat × Std.HashMap EIdx Nat → AM β)
    (R : β → BitVec 64 → AState → PState σ → Prop) : Prop :=
  ∀ (km : Nat × Std.HashMap EIdx Nat) H' pm' (Γ' : Env), C.H <+: H' → OdRep C H' pm' km.2 → km.1 ≤ 129 →
    Γ'.get wsR = some (BitVec.ofNat 64 km.1) → Γ'.get wsM2 = some pm' → Γ'.get wsH = some (Enc.idxW t) →
    SpecR (Inv (ctxH C H') s Γ' [] D) (odIns C) s (K km) R

/-- `odMaxK` then the insert. -/
theorem specR_odMaxKI {C : Ctx} {s : AState} {Γ : Env} {D : List MlS} {t : EIdx} {β : Type}
    {K : Nat × Std.HashMap EIdx Nat → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hins : OdIns (σ := σ) C s D t K R) (hD : wsR ∈ D) (k1 k2 : Nat) (h1 : k1 ≤ 129) (h2 : k2 ≤ 129)
    (H' : List (BitVec 64)) (pm' : BitVec 64) (m' : Std.HashMap EIdx Nat) (hp : C.H <+: H') (hrep : OdRep C H' pm' m')
    (hI : Γ.get wsI = some (BitVec.ofNat 64 k1)) (hR : Γ.get wsR = some (BitVec.ofNat 64 k2))
    (hM : Γ.get wsM2 = some pm') (hH : Γ.get wsH = some (Enc.idxW t)) :
    SpecR (Inv (ctxH C H') s Γ [] D) (odMaxK (odIns C)) s (K (max k1 k2, m')) R := by
  unfold odMaxK
  by_cases g : k2 < k1
  · refine specR_ifI _ 1 (by simp [sev, hI, hR, od_ltw k2 k1 h2 h1, g]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_assignI wsR (vv wsI) (BitVec.ofNat 64 k1) hD (by simp [sev, hI]) ?_
    rw [Nat.max_eq_left (by omega)]
    exact hins (k1, m') H' pm' _ hp hrep h1 (by simp [Env.get]) (by simp +decide [Env.get, hM])
      (by simp +decide [Env.get, hH])
  · refine specR_ifI _ 0 (by simp [sev, hI, hR, od_ltw k2 k1 h2 h1, g]) (fun h => absurd rfl h) (fun _ => ?_)
    rw [Nat.max_eq_right (by omega)]
    exact hins (k2, m') H' pm' _ hp hrep h2 hR hM hH

end


section
variable {σ : Type}

theorem specR_odArm2I {C : Ctx} (hok : CtxOK C) (hc : OdCodes C) {n : Nat} (ih : OdRec (σ := σ) C n)
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {β : Type}
    {K : Nat × Std.HashMap EIdx Nat → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (t c1 c2 : EIdx) (pm : BitVec 64) (m : Std.HashMap EIdx Nat)
    (hD : wsK1 ∈ D ∧ wsK2 ∈ D ∧ wsR ∈ D ∧ wsM2 ∈ D ∧ wsI ∈ D) (hp : C.H <+: H) (hrep : OdRep C H pm m)
    (hF : Γ.get wsF = some (BitVec.ofNat 64 (n + 1))) (hH : Γ.get wsH = some (Enc.idxW t))
    (hM : Γ.get wsM = some pm) (hC1 : Γ.get wsC1 = some (Enc.idxW c1)) (hC2 : Γ.get wsC2 = some (Enc.idxW c2))
    (hins : OdIns (σ := σ) C s D t K R) :
    SpecR (Inv (ctxH C H) s Γ M D) (odArm2 C) s (ienvOdArm2 m n c1 c2 >>= K) R := by
  obtain ⟨dK1, dK2, dR, dM2, dI⟩ := hD
  unfold odArm2
  rw [ienvOdArm2]
  simp only [bind_assoc]
  refine specR_odCallI hok hc ih wsK1 (vv wsC1) (vv wsM) c1 pm m ⟨dK1, dR, dM2⟩ ⟨by decide, by decide⟩ hp hrep hF
    (by simp [hC1]) (by simp [hM]) (fun km1 H1 pm1 w1 hp1 hrep1 hk1 => ?_)
  obtain ⟨k1, m1⟩ := km1
  dsimp only at hk1 ⊢
  by_cases g : k1 > ienvDepthMax
  · rw [if_pos g, pure_bind]
    have g' : 128 < k1 := g
    refine specR_ifI _ 1 (by simp [sev, Env.get, od_lt128 k1 hk1, g']) (fun _ => ?_) (fun h => absurd h (by decide))
    exact hins (k1, m1) H1 pm1 _ hp1 hrep1 hk1 (by simp [Env.get]) (by simp [Env.get])
      (by simp +decide [Env.get, hH])
  · rw [if_neg g]
    have g' : ¬ 128 < k1 := g
    refine specR_ifI _ 0 (by simp [sev, Env.get, od_lt128 k1 hk1, g']) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI wsI (vv wsR) (BitVec.ofNat 64 k1) dI (by simp [sev, Env.get]) ?_
    simp only [bind_assoc]
    refine specR_odCallI hok hc ih wsK2 (vv wsC2) (vv wsM2) c2 pm1 m1 ⟨dK2, dR, dM2⟩ ⟨by decide, by decide⟩ hp1 hrep1
      (by simp +decide [Env.get, hF]) (by simp +decide [Env.get, hC2]) (by simp +decide [Env.get])
      (fun km2 H2 pm2 w2 hp2 hrep2 hk2 => ?_)
    obtain ⟨k2, m2⟩ := km2
    dsimp only at hk2 ⊢
    rw [pure_bind]
    exact specR_odMaxKI hins dR k1 k2 hk1 hk2 H2 pm2 m2 hp2 hrep2 (by simp +decide [Env.get])
      (by simp +decide [Env.get]) (by simp +decide [Env.get]) (by simp +decide [Env.get, hH])

theorem specR_odArm3I {C : Ctx} (hok : CtxOK C) (hc : OdCodes C) {n : Nat} (ih : OdRec (σ := σ) C n)
    {H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {β : Type}
    {K : Nat × Std.HashMap EIdx Nat → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (t c1 c2 c3 : EIdx) (pm : BitVec 64) (m : Std.HashMap EIdx Nat)
    (hD : wsK1 ∈ D ∧ wsK2 ∈ D ∧ wsK3 ∈ D ∧ wsR ∈ D ∧ wsM2 ∈ D ∧ wsI ∈ D) (hp : C.H <+: H) (hrep : OdRep C H pm m)
    (hF : Γ.get wsF = some (BitVec.ofNat 64 (n + 1))) (hH : Γ.get wsH = some (Enc.idxW t))
    (hM : Γ.get wsM = some pm) (hC1 : Γ.get wsC1 = some (Enc.idxW c1)) (hC2 : Γ.get wsC2 = some (Enc.idxW c2))
    (hC3 : Γ.get wsC3 = some (Enc.idxW c3)) (hins : OdIns (σ := σ) C s D t K R) :
    SpecR (Inv (ctxH C H) s Γ M D) (odArm3 C) s (ienvOdArm3 m n c1 c2 c3 >>= K) R := by
  obtain ⟨dK1, dK2, dK3, dR, dM2, dI⟩ := hD
  unfold odArm3
  rw [ienvOdArm3]
  simp only [bind_assoc]
  refine specR_odCallI hok hc ih wsK1 (vv wsC1) (vv wsM) c1 pm m ⟨dK1, dR, dM2⟩ ⟨by decide, by decide⟩ hp hrep hF
    (by simp [hC1]) (by simp [hM]) (fun km1 H1 pm1 w1 hp1 hrep1 hk1 => ?_)
  obtain ⟨k1, m1⟩ := km1
  dsimp only at hk1 ⊢
  by_cases g : k1 > ienvDepthMax
  · rw [if_pos g, pure_bind]
    have g' : 128 < k1 := g
    refine specR_ifI _ 1 (by simp [sev, Env.get, od_lt128 k1 hk1, g']) (fun _ => ?_) (fun h => absurd h (by decide))
    exact hins (k1, m1) H1 pm1 _ hp1 hrep1 hk1 (by simp [Env.get]) (by simp [Env.get])
      (by simp +decide [Env.get, hH])
  rw [if_neg g]
  have g' : ¬ 128 < k1 := g
  refine specR_ifI _ 0 (by simp [sev, Env.get, od_lt128 k1 hk1, g']) (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI wsI (vv wsR) (BitVec.ofNat 64 k1) dI (by simp [sev, Env.get]) ?_
  simp only [bind_assoc]
  refine specR_odCallI hok hc ih wsK2 (vv wsC2) (vv wsM2) c2 pm1 m1 ⟨dK2, dR, dM2⟩ ⟨by decide, by decide⟩ hp1 hrep1
    (by simp +decide [Env.get, hF]) (by simp +decide [Env.get, hC2]) (by simp +decide [Env.get])
    (fun km2 H2 pm2 w2 hp2 hrep2 hk2 => ?_)
  obtain ⟨k2, m2⟩ := km2
  dsimp only at hk2 ⊢
  -- `odMaxK` with the rest of the arm as its continuation
  have hk12 : max k1 k2 ≤ 129 := by omega
  have hrest : ∀ (Γ' : Env), Γ'.get wsR = some (BitVec.ofNat 64 (max k1 k2)) → Γ'.get wsM2 = some pm2 →
      (∀ y, y ≠ wsR → Γ'.get y = Env.get ((wsM2, pm2) :: (wsR, BitVec.ofNat 64 k2) :: (wsK2, w2) ::
        (wsI, BitVec.ofNat 64 k1) :: (wsM2, pm1) :: (wsR, BitVec.ofNat 64 k1) :: (wsK1, w1) :: Γ) y) →
      SpecR (Inv (ctxH C H2) s Γ' [] D)
        (.ite (.cmp .lower (.const 128) (vv wsR)) (odIns C)
          (.seq (.assign .local wsI (vv wsR)) (odCall wsK3 (vv wsC3) (vv wsM2) (odMaxK (odIns C))))) s
        ((if max k1 k2 > ienvDepthMax then pure (max k1 k2, m2) else do
            let (k3, m) ← ienvOdGo m2 n c3
            pure (max (max k1 k2) k3, m)) >>= K) R := by
    intro Γ' gR gM gA
    by_cases g2 : max k1 k2 > ienvDepthMax
    · rw [if_pos g2, pure_bind]
      have g2' : 128 < max k1 k2 := g2
      refine specR_ifI _ 1 (by simp [sev, gR, od_lt128 _ hk12, g2']) (fun _ => ?_) (fun h => absurd h (by decide))
      exact hins (max k1 k2, m2) H2 pm2 _ hp2 hrep2 hk12 gR gM
        (by rw [gA _ (by decide)]; simp +decide [Env.get, hH])
    rw [if_neg g2]
    have g2' : ¬ 128 < max k1 k2 := g2
    refine specR_ifI _ 0 (by simp [sev, gR, od_lt128 _ hk12, g2']) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI wsI (vv wsR) (BitVec.ofNat 64 (max k1 k2)) dI (by simp [sev, gR]) ?_
    simp only [bind_assoc]
    refine specR_odCallI hok hc ih wsK3 (vv wsC3) (vv wsM2) c3 pm2 m2 ⟨dK3, dR, dM2⟩ ⟨by decide, by decide⟩ hp2 hrep2
      (by simp +decide [Env.get]; rw [gA _ (by decide)]; simp +decide [Env.get, hF])
      (by simp +decide [Env.get]; rw [gA _ (by decide)]; simp +decide [Env.get, hC3])
      (by simp +decide [Env.get, gM])
      (fun km3 H3 pm3 w3 hp3 hrep3 hk3 => ?_)
    obtain ⟨k3, m3⟩ := km3
    dsimp only at hk3 ⊢
    rw [pure_bind]
    exact specR_odMaxKI hins dR (max k1 k2) k3 hk12 hk3 H3 pm3 m3 hp3 hrep3 (by simp +decide [Env.get])
      (by simp +decide [Env.get]) (by simp +decide [Env.get])
      (by simp +decide [Env.get]; rw [gA _ (by decide)]; simp +decide [Env.get, hH])
  unfold odMaxK
  by_cases g3 : k2 < k1
  · refine specR_ifI _ 1 (by simp +decide [sev, Env.get, od_ltw k2 k1 hk2 hk1, g3]) (fun _ => ?_)
      (fun h => absurd h (by decide))
    refine specR_assignI wsR (vv wsI) (BitVec.ofNat 64 k1) dR (by simp +decide [sev, Env.get]) ?_
    exact hrest _ (by simp [Env.get, Nat.max_eq_left (show k2 ≤ k1 by omega)]) (by simp +decide [Env.get])
      (fun y hy => by simp [Env.get, hy])
  · refine specR_ifI _ 0 (by simp +decide [sev, Env.get, od_ltw k2 k1 hk2 hk1, g3]) (fun h => absurd rfl h)
      (fun _ => ?_)
    exact hrest _ (by simp [Env.get, Nat.max_eq_right (show k1 ≤ k2 by omega)]) (by simp +decide [Env.get])
      (fun y hy => rfl)

end


section
variable {σ : Type}

theorem od_spec (C : Ctx) (hok : CtxOK C) (hc : OdCodes C) : ∀ n, n < 2 ^ 64 → OdRec (σ := σ) C n := by
  intro n
  induction n with
  | zero =>
    intro _ t m H s pm hp hrep
    refine specR_prologue (postOd_locals _ _) (od_none _ _) ?_
    unfold odCore
    rw [ienvOdGo_zero]
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, odParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_odRetI hok (.const 129) (vv wsM) (ienvDepthMax + 1) (by decide) pm m (by decide) (fun _ => rfl)
      (fun _ => by simp +decide [Env.get, odParams, ctxEnv]) hrep hp
  | succ n ih =>
  intro hn t m H s pm hp hrep
  have ih' := ih (by omega)
  obtain ⟨f, hpt, he, hb⟩ := id hrep
  refine specR_prologue (postOd_locals _ _) (od_none _ _) ?_
  unfold odCore
  rw [ienvOdGo_succ]
  unfold instListCutoff
  simp only [bind_assoc, pure_bind]
  have hne := ofNat_succ_ne n (by omega)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get, odParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
  refine specR_assignI lDh (vv wsH) (Enc.idxW t) (by decide) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) ?_
  refine specR_derivedEI (C := ctxH C H) t (by simp) (by simp <;> rfl) (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) ?_
  have hb15 : (ConLeche.bvarOfData (s.store.derived t)).toNat < 2 ^ 15 := by
    simp only [ConLeche.bvarOfData, UInt64.toNat_mod]; simp; omega
  have hbt : (ConLeche.bvarOfData (s.store.derived t)).toBitVec =
      BitVec.ofNat 64 (ConLeche.bvarOfData (s.store.derived t)).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  refine specR_assignI wsB (ExI.bvarFieldE (vv lDo1)) (ConLeche.bvarOfData (s.store.derived t)).toBitVec (by decide)
    (by simp [sev, ExI.bvarFieldE]; exact ExI.bvarOfData_word _) ?_
  generalize hbdef : (ConLeche.bvarOfData (s.store.derived t)).toNat = bb at hb15 hbt
  refine specR_iteI (.op .and [.cmp .lower (vv wsB) (.const 32767), .cmp .notLower (.const 0) (vv wsB)])
    ((if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 bb) 32767 then (1 : BitVec 64) else 0) &&&
      (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notLower (BitVec.ofNat 64 0) (BitVec.ofNat 64 bb) then 1 else 0))
    ?_ (ExI.cutoff_iff bb 0 hb15 (by decide)) (fun _ => ?_) (fun _ => ?_)
  · simp +decide [sev, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, hbt]
  · exact specR_odRetI hok (.const 0) (vv wsM) 0 (by decide) pm m (by decide) (fun _ => rfl)
      (fun _ => by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) hrep hp
  refine specR_callPure (C := ctxH C H) wsL fPtl ptlParams
    [vv wsM, vv wsH, .const 0, hashE (vv wsH) (.const 0), .const (BitVec.ofNat 64 ptDepth)] ptlBody
    [pm, Enc.idxW t, 0, hmHash (Enc.idxW t) 0 >>> (2 * 0), BitVec.ofNat 64 ptDepth] (f (Enc.idxW t, 0))
    (by decide) rfl (by decide) hc.ptl
    ⟨by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv], by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv], rfl,
      by show sev _ _ = _; rw [sev_hashE (a := Enc.idxW t) (b := 0) (by simp [sev]; simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp [sev])]; simp,
      rfl, trivial⟩
    (PostWVW (ctxH C H) s) (fun o w s' H' => w = optWG id o ∧ H' = H)
    (fun o w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, rfl⟩, by subst h1; exact h3⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ptlParams _ rfl hlk)
      (ptl_spec C hok hc.ml hc.ptl (Enc.idxW t) 0 ptDepth 0 H pm f s (by decide) hpt))
    (fun w H' _ ⟨hw, hH'⟩ => ?_)
  subst hw; subst H'
  rw [he t]
  cases hlk : m[t]? with
  | some v =>
    have hv := hb t v hlk
    have hne1 : BitVec.ofNat 64 v + 1 ≠ 0 := by
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hm_ofNat_add]; exact ofNat_succ_ne v (by omega)
    refine specR_ifI _ 1 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne1) (fun _ => ?_)
      (fun h => absurd h (by decide))
    exact specR_odRetI hok _ (vv wsM) v hv pm m (by decide)
      (fun w => by simp [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, optWG]; exact BitVec.add_sub_cancel _ _)
      (fun w => by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) hrep hp
  | none =>
  refine specR_ifI _ 0 (by simp [sev, optWG, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h)
    (fun _ => ?_)
  dsimp only
  refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get, ctxEnv] <;> rfl) ?_
  refine specR_assignI lDh (vv wsH) (Enc.idxW t) (by decide) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) ?_
  refine specR_viewP (C := ctxH C H) t (by simp) (by simp +decide [Env.get] <;> rfl)
    (by simp +decide [Env.get, ctxEnv] <;> rfl) (by decide) (fun v P hv htn hsh => ?_)
  refine specR_congr (view_bind_eq t v _ s hv) ?_
  -- the insert, for every arm
  have hins : OdIns (σ := σ) C s (ctxLocals ++ wsLocals) t
      (fun km => (pure (min (km.1 + 1) (ienvDepthMax + 1), km.2.insert t (min (km.1 + 1) (ienvDepthMax + 1))) :
        AM (Nat × Std.HashMap EIdx Nat))) (PostOd C s) := by
    intro km H' pm' Γ' hp' hrep' hk' hR hM hH
    exact specR_odInsI hok hc t km.1 hk' pm' km.2 ⟨by decide, by decide, by decide⟩ hH hR hM hrep' hp'
  have hleaf : ∀ (Γ' : Env) (M' : Mem), Γ'.get wsM = some pm → Γ'.get wsH = some (Enc.idxW t) →
      Γ'.get wsF = some (BitVec.ofNat 64 (n + 1)) →
      SpecR (σ := σ) (Inv (ctxH C H) s Γ' M' (ctxLocals ++ wsLocals))
        (.seq (.assign .local wsR (.const 0)) (.seq (.assign .local wsM2 (vv wsM)) (odIns C))) s
        (pure (min (0 + 1) (ienvDepthMax + 1), m.insert t (min (0 + 1) (ienvDepthMax + 1)))) (PostOd C s) := by
    intro Γ' M' gM gH _
    refine specR_assignI wsR (.const 0) (BitVec.ofNat 64 0) (by decide) rfl ?_
    refine specR_assignI wsM2 (vv wsM) pm (by decide) (by simp +decide [sev, Env.get, gM]) ?_
    exact specR_odInsI hok hc t 0 (by decide) pm m ⟨by decide, by decide, by decide⟩ (by simp +decide [Env.get, gH])
      (by simp +decide [Env.get]) (by simp +decide [Env.get]) hrep hp
  rcases v with i | ⟨idx, ty⟩ | u | ⟨cn, cus⟩ | ⟨fx, ax⟩ | ⟨ty, b⟩ | ⟨ty, b⟩ | ⟨ty, vl, b⟩ | l | ⟨pn, pi, sub⟩
  · -- bvar
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    exact hleaf _ _ (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv])
  · -- fvar
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    exact hleaf _ _ (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv])
  · -- sort
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    exact hleaf _ _ (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv])
  · -- const
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    exact hleaf _ _ (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv])
  · -- app
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_loadI' wsC1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW fx) (by decide) (by simp) (by simp)
      (by simpa [encEView, Enc.encApp] using wordsAt_mem0 P _ _ []) ?_
    refine specR_loadI' wsC2 _ (P + 8) (P + BitVec.ofNat 64 (8 * 1)) (Enc.idxW ax) (by decide) (by simp +decide [sev]) rfl
      (by simpa [encEView, Enc.encApp] using wordsAt_mem1 P _ _ [] []) ?_
    exact specR_odArm2I hok hc ih' t fx ax pm m ⟨by decide, by decide, by decide, by decide, by decide⟩ hp hrep
      (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) hins
  · -- lam
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_loadI' wsC1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW ty) (by decide) (by simp) (by simp)
      (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P _ _ []) ?_
    refine specR_loadI' wsC2 _ (P + 8) (P + BitVec.ofNat 64 (8 * 1)) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
      (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P _ _ [] []) ?_
    exact specR_odArm2I hok hc ih' t ty b pm m ⟨by decide, by decide, by decide, by decide, by decide⟩ hp hrep
      (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) hins
  · -- forallE
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_loadI' wsC1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW ty) (by decide) (by simp) (by simp)
      (by simpa [encEView, Enc.encBind] using wordsAt_mem0 P _ _ []) ?_
    refine specR_loadI' wsC2 _ (P + 8) (P + BitVec.ofNat 64 (8 * 1)) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
      (by simpa [encEView, Enc.encBind] using wordsAt_mem1 P _ _ [] []) ?_
    exact specR_odArm2I hok hc ih' t ty b pm m ⟨by decide, by decide, by decide, by decide, by decide⟩ hp hrep
      (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) hins
  · -- letE
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_loadI' wsC1 (vv lRp) P (P + BitVec.ofNat 64 0) (Enc.idxW ty) (by decide) (by simp) (by simp)
      (by simpa [encEView, Enc.encLet] using wordsAt_mem0 P _ _ []) ?_
    refine specR_loadI' wsC2 _ (P + 8) (P + BitVec.ofNat 64 (8 * 1)) (Enc.idxW vl) (by decide) (by simp +decide [sev]) rfl
      (by simpa [encEView, Enc.encLet] using wordsAt_mem1 P _ _ [Enc.idxW b] []) ?_
    refine specR_loadI' wsC3 _ (P + 16) (P + BitVec.ofNat 64 (8 * 2)) (Enc.idxW b) (by decide) (by simp +decide [sev]) rfl
      (by simpa [encEView, Enc.encLet] using (wordsAt_get P [Enc.idxW ty, Enc.idxW vl, Enc.idxW b] 2 (by simp) [] : (P + BitVec.ofNat 64 (8 * 2), Enc.idxW b) ∈ _)) ?_
    exact specR_odArm3I hok hc ih' t ty vl b pm m ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      hp hrep (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) hins
  · -- lit
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    exact hleaf _ _ (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv])
  · -- proj
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, ENodeView.tagN, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]) (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_loadI' wsC1 _ (P + 8) (P + BitVec.ofNat 64 8) (Enc.idxW sub) (by decide) (by simp +decide [sev]) rfl
      (by simpa [encEView, Enc.encProj] using wordsAt_mem1 P (Enc.idxW pn) (Enc.idxW sub) (Enc.limbs pi) []) ?_
    refine specR_odCallI hok hc ih' wsK1 (vv wsC1) (vv wsM) sub pm m ⟨by decide, by decide, by decide⟩
      ⟨by decide, by decide⟩ hp hrep (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv]) (by simp +decide [Env.get]) (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv])
      (fun km H1 pm1 w1 hp1 hrep1 hk1 => ?_)
    exact specR_odInsI hok hc t km.1 hk1 pm1 km.2 ⟨by decide, by decide, by decide⟩ (by simp +decide [Env.get, ConPanqueque.T.ExP.Env.get_kill_of_not_mem, odParams, ctxEnv])
      (by simp +decide [Env.get]) (by simp +decide [Env.get]) hrep1 hp1

end

end ConPanqueque.T.WC
