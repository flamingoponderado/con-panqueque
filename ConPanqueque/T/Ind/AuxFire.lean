import ConPanqueque.T.Ind.RecFire
import ConPanqueque.T.Ind.CloseLams

/-!
# A rule's firing data at an outside major (`auxRuleFire`, GENERAL.md §17 steps 8–10)

`apFill`: `abstractPrefix rP 0` over a parameter block into a fresh block.  `arf` (params `[us, ds, dn, rP]`): the
fire record `[1, levels, pins]` of `auxRuleFire M rP` at the class's levels `us` and parameters `ds`.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

def apfA := ofString "apf_a"
def apfD := ofString "apf_d"
def apfK := ofString "apf_k"
def apfI := ofString "apf_i"
def apfM := ofString "apf_m"
def apfX := ofString "apf_x"
def apfY := ofString "apf_y"
def apfR := ofString "apf_r"
def fApFill := ofString "apFill"

def apfParams : List MlS := [apfA, apfD, apfK, apfI, apfM]
def apfLocals : List MlS := [apfX, apfY, apfR]

def apfBody : ProgHOL 64 := prologue apfLocals
  (.ite (.cmp .lower (vv apfI) (vv apfM))
    (.seq (.assign .local apfX (.load .one (.op .add [vv apfA, .shift .lsl (.op .add [vv apfI, .const 1]) (.const 3)])))
    (.seq (.call (some (some (.local, apfY), none)) fAbsRF
        [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv apfK, .const 0, vv apfX])
    (.seq (.store (.op .add [vv apfD, .shift .lsl (.op .add [vv apfI, .const 1]) (.const 3)]) (vv apfY))
    (.seq (.call (some (some (.local, apfR), none)) fApFill [vv apfA, vv apfD, vv apfK, .op .add [vv apfI, .const 1], vv apfM])
      (.return (.const 0))))))
    (.return (.const 0)))

section
variable {σ : Type}

def PostAPF (C : Ctx) (Hc : List (BitVec 64)) (d i : Nat) (ps : List EIdx) (_ : BitVec 64) (s' : AState)
    (st : PState σ) : Prop :=
  ∃ H', Hc <+: H' ∧ SR (ctxH C H') s' st ∧ ∀ j (hj : j < ps.length), H'[d + 1 + i + j]? = some (Enc.idxW ps[j])

theorem postAPF_locals (C : Ctx) (Hc : List (BitVec 64)) (d i : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostAPF C Hc d i a w s' st → PostAPF C Hc d i a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hs, h⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, h⟩

theorem apf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ apfLocals → (ctxEnv C ++ apfParams.zip vals).get x = none :=
  Knot.params_none C apfLocals apfParams vals (by decide) (by decide)

/-- **`apFill`**: the parameters closed over the rule prefix (`abstractPrefix rP 0`) from position `i`. -/
theorem apf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C)
    (hcR : ExR.CodesR C (ExR.bodyR C))
    (hcA : C.code.lookup fAbsRF = some (absRFParams.map (fun p => (p, ShapeHOL.one)), ExR.fastBodyR C, .one))
    (hcode : C.code.lookup fApFill = some (apfParams.map (fun p => (p, ShapeHOL.one)), apfBody, .one))
    (args : List EIdx) (oa d n m : Nat) (hn : n < 2 ^ 63) (hm : m ≤ args.length) (hdis : oa + 1 + args.length ≤ d) :
    ∀ k i (H Hc : List (BitVec 64)) (s : AState), m - i = k → i ≤ m → BlkAt H oa (args.map Enc.idxW) →
      Hc.length ≤ d + 1 + i → Hc <+: H → d + 1 + m ≤ H.length →
      SpecR (Pre (σ := σ) (ctxH C H) s (apfParams.zip [cellA C oa, cellA C d, BitVec.ofNat 64 n, BitVec.ofNat 64 i,
        BitVec.ofNat 64 m])) apfBody s (((args.take m).drop i).mapM (abstractPrefix n 0)) (PostAPF C Hc d i) := by
  intro k
  induction k with
  | zero =>
    intro i H Hc s hk hi hA hHc hp hl
    refine specR_prologue (postAPF_locals _ _ _ _) (apf_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    refine specR_ifI _ 0 (by
        rw [sev_cmp2 _ _ _ _ (BitVec.ofNat 64 i) (BitVec.ofNat 64 m)
          (by simp +decide [sev, Env.get, apfParams, ctxEnv]) (by simp +decide [sev, Env.get, apfParams, ctxEnv]),
          wcL _ _ (by omega) (by omega)]; simp; omega) (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_of_length_le (by simp; omega)]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, hp, sr_of_eq ht.sr rfl rfl rfl rfl, fun j hj => by simp at hj⟩)
  | succ k ih =>
    intro i H Hc s hk hi hA hHc hp hl
    refine specR_prologue (postAPF_locals _ _ _ _) (apf_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have him : i < m := by omega
    refine specR_ifI _ 1 (by
        rw [sev_cmp2 _ _ _ _ (BitVec.ofNat 64 i) (BitVec.ofNat 64 m)
          (by simp +decide [sev, Env.get, apfParams, ctxEnv]) (by simp +decide [sev, Env.get, apfParams, ctxEnv]),
          wcL _ _ (by omega) (by omega)]; simp; omega) (fun _ => ?_) (fun h => absurd h (by decide))
    rw [take_drop_cons2 args m i him hm]
    have hxa : (ctxH C H).H[oa + 1 + i]? = some (Enc.idxW args[i]) := by
      have := hA.2 i (by simp; omega); show H[oa + 1 + i]? = _; simpa using this
    refine UD.specR_heapLoadI' (C := ctxH C H) apfX _ (oa + 1 + i) _ hxa (by decide)
      (by
        simp +decide [sev, Env.get, apfParams, ctxEnv]
        show _ = cellA C (oa + 1 + i)
        apply BitVec.eq_of_toNat_eq; simp [cellA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) ?_
    simp only [List.mapM_cons]
    unfold abstractPrefix
    refine ILP.callE_spec (C := ctxH C H) apfY fAbsRF absRFParams
      [.const (BitVec.ofNat 64 coreWalkFuel), .const 0, vv apfK, .const 0, vv apfX] (ExR.fastBodyR C)
      [BitVec.ofNat 64 coreWalkFuel, BitVec.ofNat 64 0, BitVec.ofNat 64 n, BitVec.ofNat 64 0, Enc.idxW args[i]]
      (by decide) rfl (by decide) hcA
      ⟨rfl, rfl, by simp +decide [sev, Env.get_cons, Env.get, apfParams, ctxEnv], rfl, by simp [sev, Env.get_cons], trivial⟩
      (ExR.fastR_spec ra (ctxH C H) (ctxOK_H hok H) (codesR_H hcR H) s coreWalkFuel 0 n 0 args[i]
        CV.coreWalkFuel_lt (by decide) hn (by decide)) (fun y s1 => ?_)
    have hj : d + 1 + i < (ctxH C H).H.length := by show d + 1 + i < H.length; omega
    refine specR_heapStoreI (ctxOK_H hok H) _ (vv apfY) (d + 1 + i) hj (Enc.idxW y)
      (by
        simp +decide [sev, Env.get_cons, Env.get, apfParams, ctxEnv]
        show _ = cellA C (d + 1 + i)
        apply BitVec.eq_of_toNat_eq; simp [cellA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
      (by simp [sev, Env.get_cons]) ?_
    change SpecR (Inv (ctxH C (H.set (d + 1 + i) (Enc.idxW y))) _ _ _ _) _ _ _ _
    generalize hB : H.set (d + 1 + i) (Enc.idxW y) = B
    have hBl : B.length = H.length := by rw [← hB]; simp
    have hBi : B[d + 1 + i]? = some (Enc.idxW y) := by rw [← hB, List.getElem?_set_self (by omega)]
    have hpB : Hc <+: B := by
      refine prefix_of_get? (by have := hp.length_le; omega) (fun j hj => ?_)
      rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_eq_getElem hj]
      exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hp
    have hAB : BlkAt B oa (args.map Enc.idxW) := by
      refine ⟨by rw [← hB, List.getElem?_set_ne (by omega)]; exact hA.1, fun j hj => ?_⟩
      simp only [List.length_map] at hj
      rw [← hB, List.getElem?_set_ne (by omega)]; exact hA.2 j (by simp; omega)
    let Hc' := B.take (d + 2 + i)
    have hpc' : Hc' <+: B := List.take_prefix _ _
    have hHcc : Hc <+: Hc' := by
      refine prefix_of_get? (by simp [Hc']; have := hp.length_le; omega) (fun j hj => ?_)
      simp only [Hc']; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
      exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hpB
    refine specR_callNIG (C := ctxH C B) apfR fApFill apfParams
      [vv apfA, vv apfD, vv apfK, .op .add [vv apfI, .const 1], vv apfM] apfBody
      [cellA C oa, cellA C d, BitVec.ofNat 64 n, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 m] (by decide) rfl
      (by decide) hcode
      ⟨by simp +decide [sev, Env.get_cons, Env.get, apfParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, apfParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, apfParams, ctxEnv],
        by
          show sev _ _ = _
          rw [sev_add2 _ _ _ (BitVec.ofNat 64 i) _ (by simp +decide [sev, Env.get_cons, Env.get, apfParams, ctxEnv]) rfl]
          exact congrArg some (word_add1_eq i),
        by simp +decide [sev, Env.get_cons, Env.get, apfParams, ctxEnv], trivial⟩
      (PostAPF C Hc' d (i + 1))
      (fun ys w s' H' => Hc' <+: H' ∧ ∀ j (hj : j < ys.length), H'[d + 1 + (i + 1) + j]? = some (Enc.idxW ys[j]))
      (fun ys w s' st ⟨H', hp', hs', hc'⟩ => ⟨H', ⟨hp', hc'⟩, hs'⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu apfParams _ rfl hlk)
        (ih (i + 1) B Hc' s1 (by omega) (by omega) hAB (by simp [Hc']; omega) hpc' (by omega)))
      (fun ys w s2 H' ⟨hp', hc'⟩ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H', hHcc.trans hp', sr_of_eq ht.sr rfl rfl rfl rfl, fun j hj => by
      rcases j with _ | j
      · have := ConPanqueque.T.Decl.get_prefix (show Hc'[d + 1 + i]? = some (Enc.idxW y) by
          simp only [Hc']; rw [List.getElem?_take_of_lt (by omega)]; exact hBi) hp'
        simpa using this
      · have := hc' j (by simp at hj; omega)
        rw [show d + 1 + (i + 1) + j = d + 1 + i + (j + 1) by omega] at this
        simpa using this⟩)



/-! ## Every handle of a block viewed (its denotation at the current store) -/

def vaeB := ofString "vae_b"
def vaeI := ofString "vae_i"
def vaeN := ofString "vae_n"
def vaeR := ofString "vae_r"
def fVae := ofString "viewAllE"

def vaeParams : List MlS := [vaeB, vaeI, vaeN]
def vaeLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, vaeR]

def vaeBody : ProgHOL 64 := prologue vaeLocals
  (.ite (.cmp .lower (vv vaeI) (vv vaeN))
    (.seq (.assign .local lDh (.load .one (.op .add [vv vaeB, .shift .lsl (.op .add [vv vaeI, .const 1]) (.const 3)])))
    (.seq (.assign .local lFl (vv lFle)) (.seq eViewP
    (.seq (.call (some (some (.local, vaeR), none)) fVae [vv vaeB, .op .add [vv vaeI, .const 1], vv vaeN])
      (.return (.const 0))))))
    (.return (.const 0)))

/-- The block's handles from `i` on denote at the (unchanged) store. -/
def PostVA (C : Ctx) (s : AState) (xs : List EIdx) (i : Nat) (_ : Unit) (_ : BitVec 64) (s' : AState) (st : PState σ) :
    Prop :=
  s' = s ∧ SR C s' st ∧ ∀ j (hj : j < xs.length), i ≤ j → (denoteE s.store xs[j]).isSome = true

theorem postVA_locals (C : Ctx) (s : AState) (xs : List EIdx) (i : Nat) :
    ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostVA C s xs i a w s' st → PostVA C s xs i a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h0, h1, h2⟩ => ⟨h0, sr_of_eq h1 rfl rfl rfl rfl, h2⟩

theorem vae_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ vaeLocals → (ctxEnv C ++ vaeParams.zip vals).get x = none :=
  Knot.params_none C vaeLocals vaeParams vals (by decide) (by decide)

set_option maxHeartbeats 8000000 in
/-- **`viewAllE`** from position `i`. -/
theorem vae_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fVae = some (vaeParams.map (fun p => (p, ShapeHOL.one)), vaeBody, .one))
    (xs : List EIdx) (ob : Nat) (H : List (BitVec 64)) (hb : BlkAt H ob (xs.map Enc.idxW)) :
    ∀ f i (s : AState), xs.length - i = f → i ≤ xs.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (vaeParams.zip [cellA C ob, BitVec.ofNat 64 i, BitVec.ofNat 64 xs.length]))
        vaeBody s (pure ()) (PostVA (ctxH C H) s xs i) := by
  intro f
  induction f with
  | zero =>
    intro i s hf hi
    have hin : i = xs.length := by omega
    subst hin
    refine specR_prologue (postVA_locals _ _ _ _) (vae_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hbl := blkAt_len_le hb
    simp only [List.length_map] at hbl
    have hlw := nd_lt_iff xs.length xs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, vaeParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, fun j hj hij => by omega⟩)
  | succ f ih =>
    intro i s hf hi
    have hil : i < xs.length := by omega
    refine specR_prologue (postVA_locals _ _ _ _) (vae_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hbl := blkAt_len_le hb
    simp only [List.length_map] at hbl
    have hlw := nd_lt_iff i xs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, vaeParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hil])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hxa : (ctxH C H).H[ob + 1 + i]? = some (Enc.idxW xs[i]) := by
      have := hb.2 i (by simp; omega); show H[ob + 1 + i]? = _; simpa using this
    refine UD.specR_heapLoadI' (C := ctxH C H) lDh _ (ob + 1 + i) _ hxa (by decide)
      (by
        simp +decide [sev, Env.get, vaeParams, ctxEnv]
        show _ = cellA C (ob + 1 + i)
        apply BitVec.eq_of_toNat_eq; simp [cellA, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) ?_
    refine specR_assignI lFl (vv lFle) C.FLe (by decide) (by simp +decide [Env.get_cons, Env.get, ctxEnv] <;> rfl) ?_
    refine Big.specR_viewP (C := ctxH C H) xs[i] (by simp) (by simp +decide [Env.get] <;> rfl)
      (by simp +decide [Env.get_cons, Env.get, ctxEnv] <;> rfl) (by decide) (fun v P hv _ _ => ?_)
    refine Big.specR_dropM ?_
    refine specR_atEntry fun tv htv => ?_
    have hdi : (denoteE s.store xs[i]).isSome = true := denoteE_total' htv.sr.twf (by rw [hv]; rfl)
    refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by rw [pure_bind]) ?_
    refine specR_callNIH (C := ctxH C H) vaeR fVae vaeParams [vv vaeB, .op .add [vv vaeI, .const 1], vv vaeN]
      vaeBody [cellA C ob, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 xs.length] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, vaeParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, vaeParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, vaeParams, ctxEnv], trivial⟩
      (PostVA (ctxH C H) s xs (i + 1))
      (fun _ _ s' H' => H' = H ∧ s' = s ∧ ∀ j (hj : j < xs.length), i + 1 ≤ j → (denoteE s.store xs[j]).isSome = true)
      (fun _ _ s' st ⟨h0, h1, h2⟩ => ⟨H, List.prefix_refl _, ⟨rfl, h0, h2⟩, h1⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu vaeParams _ rfl hlk) (ih (i + 1) s (by omega) (by omega)))
      (fun _ w s2 H2 _ ⟨eH, es, hr⟩ => ?_)
    subst eH es
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, sr_of_eq ht.sr rfl rfl rfl rfl, fun j hj hij => by
      rcases Nat.lt_or_ge i j with h | h
      · exact hr j hj (by omega)
      · have e : j = i := by omega
        subst e; exact hdi⟩)

/-- What `RecDen` asks of a rule's firing mode. -/
def FireDenL (f : IRecRuleFire) (st : EStore) : Prop :=
  (∀ lv, ((∃ pins, f = .nested lv pins) ∨ f = .levels lv) → (∀ u ∈ lv, (denoteL st.ls u).isSome = true) ∧
    lv.length < 2 ^ 61) ∧
  (∀ lv pins, f = .nested lv pins → ∀ p ∈ pins, (denoteE st p).isSome = true)

theorem fireDenL_plain (st : EStore) : FireDenL .plain st := by
  refine ⟨fun lv h => ?_, fun _ _ h => ?_⟩
  · rcases h with ⟨_, h⟩ | h <;> cases h
  · cases h

theorem denoteLList_mem : ∀ {st : LStore} {us : List LIdx} {vs : List ConLeche.Level}, denoteLList st us = some vs →
    ∀ u ∈ us, (denoteL st u).isSome = true
  | _, [], _, _, u, hu => by cases hu
  | st, a :: us, vs, h, u, hu => by
    simp only [denoteLList] at h
    cases ha : denoteL st a with
    | none => rw [ha] at h; simp [opt2] at h
    | some x =>
      cases hb : denoteLList st us with
      | none => rw [ha, hb] at h; simp [opt2] at h
      | some ys =>
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [ha]; rfl
        · exact denoteLList_mem hb u hu

/-- A fire record at the value-heap base, its levels and pins denoting. -/
def PostFXD (C : Ctx) (f : IRecRuleFire) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  PostFX C f w s' st ∧ FireDenL f s'.store

theorem postFXD_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostFXD C a w s' st → PostFXD C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨postFX_locals _ _ _ _ _ _ h1, h2⟩

theorem postFXD_lower {C : Ctx} {St : EStore} (hx : Ext C.St St) :
    ∀ a w s' (st : PState σ), PostFXD (ctxSt C St) a w s' st → PostFXD C a w s' st :=
  fun _ _ _ _ ⟨⟨H', hp, hs, h⟩, hd⟩ => ⟨⟨H', hp, sr_lower (C := ctxH C H') hs hx, h⟩, hd⟩

theorem abstractPrefixList_eq (rP : Nat) : ∀ ds : List EIdx, abstractPrefixList rP ds = ds.mapM (abstractPrefix rP 0)
  | [] => rfl
  | d :: ds => by simp only [abstractPrefixList, List.mapM_cons, abstractPrefixList_eq rP ds]

def arfUs := ofString "arf_us"
def arfDs := ofString "arf_ds"
def arfDn := ofString "arf_dn"
def arfRp := ofString "arf_rp"
def arfN := ofString "arf_n"
def arfLv := ofString "arf_lv"
def arfPs := ofString "arf_ps"
def arfX := ofString "arf_x"
def arfO := ofString "arf_o"
def fArf := ofString "auxRuleFire"

def arfParams : List MlS := [arfUs, arfDs, arfDn, arfRp]
def arfLocals : List MlS := [lFl, lDh, lDt, lDg, lDi, lRp, lRn, arfN, arfLv, arfPs, arfX, arfO]

def arfBody (C : Ctx) : ProgHOL 64 := prologue arfLocals
  (.seq (.assign .local lDh (vv arfUs)) (.seq (.assign .local lFl (vv lFls)) (.seq lsViewP
  (.seq (.assign .local arfN (vv lRn))
  (guardP arfN 58
  (allocP C arfLv (.shift .lsl (.op .add [vv arfN, .const 1]) (.const 3))
  (.seq (.store (vv arfLv) (vv arfN))
  (.seq (.call (some (some (.local, arfX), none)) fVlFill [vv arfUs, vv arfLv, .const 0])
  (guardP arfDn 58
  (allocP C arfPs (.shift .lsl (.op .add [vv arfDn, .const 1]) (.const 3))
  (.seq (.store (vv arfPs) (vv arfDn))
  (.seq (.call (some (some (.local, arfX), none)) fApFill [vv arfDs, vv arfPs, vv arfRp, .const 0, vv arfDn])
  (.seq (.call (some (some (.local, arfX), none)) fVae [vv arfPs, .const 0, vv arfDn])
  (alloc6 C arfO (.const 1) (vv arfLv) (vv arfPs) (.const 0) (.const 0) (.const 0) (.return (vv arfO))))))))))))))))

structure ARFCodes (C : Ctx) : Prop where
  vl : C.code.lookup fVlFill = some (vlParams.map (fun p => (p, ShapeHOL.one)), vlBody, .one)
  apf : C.code.lookup fApFill = some (apfParams.map (fun p => (p, ShapeHOL.one)), apfBody, .one)
  cR : ExR.CodesR C (ExR.bodyR C)
  absf : C.code.lookup fAbsRF = some (absRFParams.map (fun p => (p, ShapeHOL.one)), ExR.fastBodyR C, .one)
  vae : C.code.lookup fVae = some (vaeParams.map (fun p => (p, ShapeHOL.one)), vaeBody, .one)
  self : C.code.lookup fArf = some (arfParams.map (fun p => (p, ShapeHOL.one)), arfBody C, .one)

theorem arf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ arfLocals → (ctxEnv C ++ arfParams.zip vals).get x = none :=
  Knot.params_none C arfLocals arfParams vals (by decide) (by decide)

set_option maxHeartbeats 16000000 in
/-- **`auxRuleFire`** at the class's levels `us` and parameters `ds` (rule prefix `rP`). -/
theorem arf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : ARFCodes C)
    (us : LsIdx) (ds : List EIdx) (od rP : Nat) (hrP : rP < 2 ^ 63) (H : List (BitVec 64))
    (hds : BlkAt H od (ds.map Enc.idxW)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (arfParams.zip [Enc.idxW us, cellA C od, BitVec.ofNat 64 ds.length,
      BitVec.ofNat 64 rP])) (arfBody C) s
      (do let lvls ← viewLs us; let pins ← abstractPrefixList rP ds; pure (IRecRuleFire.nested lvls pins))
      (PostFXD (ctxH C H)) := by
  refine specR_prologue (postFXD_locals _) (arf_none _ _) ?_
  refine specR_assignI lDh (vv arfUs) (Enc.idxW us) (by decide) (by simp +decide [sev, Env.get, arfParams, ctxEnv]) ?_
  refine specR_assignI lFl (vv lFls) C.FLs (by decide) (by simp +decide [Env.get_cons, Env.get, arfParams, ctxEnv] <;> rfl) ?_
  refine specR_lsviewPI (C := ctxH C H) us (by simp) (by simp +decide [Env.get_cons] <;> rfl)
    (by simp +decide [Env.get_cons, Env.get, arfParams, ctxEnv] <;> rfl) (by decide) (fun vl Pl hvl htl hlenl => ?_)
  simp only [List.length_map] at hlenl
  refine specR_runBind (show viewLs us s = .ok (vl, s) by
    simp [viewLs, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure, StateT.pure, Except.bind,
      Except.pure, hvl]) ?_
  refine specR_atEntry fun t0 ht0 => ?_
  obtain ⟨vsL, hvs⟩ := Option.isSome_iff_exists.mp (denoteLs_total' (sr_lswf ht0.sr) (by rw [hvl]; rfl))
  have hlvd : ∀ u ∈ vl, (denoteL s.store.ls u).isSome = true := by
    have h := hvs; unfold denoteLs at h; rw [hvl] at h; exact denoteLList_mem h
  refine specR_invRaise (R' := PostFXD (ctxSt (ctxH C H) s.store)) ?_
    (fun a w s' t hx h => postFXD_lower (C := ctxH C H) hx a w s' t h)
  set C1 := ctxSt C s.store with hC1
  have hok1 : CtxOK C1 := ctxOK_St hok _
  refine specR_assignI arfN (vv lRn) (BitVec.ofNat 64 vl.length) (by decide) (by simp [sev, Env.get_cons]) ?_
  refine specR_guardI arfN vl.length 58 (by decide) (by simp [Env.get_cons]) (by omega) (fun hvl58 => ?_)
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN1 => ?_)
  have hHN1' : H.length ≤ C.HN := hHN1
  have hlay := hok.heapLay
  have hdl := blkAt_len_le hds
  simp only [List.length_map] at hdl
  refine specR_allocI (C := ctxH C1 H) arfLv _ (vl.length + 1) (by omega) (by decide) (fun v => ?_)
    (fun H2 ws hp2 hws hroom => ?_)
  · simp +decide [sev, Env.get_cons]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hp2' : H <+: H2 := hp2
  have hq0 : H2.length < (ctxH (ctxH C1 H) (H2 ++ ws)).H.length := by show H2.length < (H2 ++ ws).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok1 _) (vv arfLv) (vv arfN) H2.length hq0 (BitVec.ofNat 64 vl.length)
    (by simp +decide [sev, Env.get_cons] <;> rfl) (by simp +decide [sev, Env.get_cons]) ?_
  change SpecR (Inv (ctxH C1 ((H2 ++ ws).set H2.length (BitVec.ofNat 64 vl.length))) _ _ _ _) _ _ _ _
  generalize hB : (H2 ++ ws).set H2.length (BitVec.ofNat 64 vl.length) = B
  have hBlen : B.length = H2.length + (vl.length + 1) := by rw [← hB]; simp [hws]
  have hB0 : B[H2.length]? = some (BitVec.ofNat 64 vl.length) := by rw [← hB, List.getElem?_set_self (by simp; omega)]
  have hpB : H2 <+: B := by
    refine prefix_of_get? (by omega) (fun j hj => ?_)
    rw [← hB, List.getElem?_set_ne (by omega), List.getElem?_append_left hj]
  let Hc := B.take (H2.length + 1)
  refine specR_pureBind () ?_
  refine specR_callNIG (C := ctxH C1 B) arfX fVlFill vlParams [vv arfUs, vv arfLv, .const 0] vlBody
    [Enc.idxW us, cellA C H2.length, BitVec.ofNat 64 0] (by decide) rfl (by decide) hc.vl
    ⟨by simp +decide [sev, Env.get_cons, Env.get, arfParams, ctxEnv], by simp +decide [sev, Env.get_cons]; rfl, rfl, trivial⟩
    (fun a w s' st => (pure () : AM Unit) s = .ok (a, s') ∧ PostVL C1 Hc H2.length vl 0 a w s' st)
    (fun a w s' H' => s' = s ∧ Hc <+: H' ∧ ∀ j (hj : j < vl.length), 0 ≤ j → H'[H2.length + 1 + j]? = some (Enc.idxW vl[j]))
    (fun a w s' st ⟨hr, H', hp', hs', hc'⟩ => by
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact ⟨H', ⟨rfl, hp', hc'⟩, hs'⟩)
    (fun u hu _ hlk => specR_run (fun w hw => by
      subst hw
      exact vl_spec C1 hok1 hc.vl us vl H2.length _ 0 B Hc s rfl (Nat.zero_le _) hvl (by simp [Hc])
        (List.take_prefix _ _) (by omega) _ (pre_of_lookups hu vlParams _ rfl hlk)))
    (fun a w s' H3 ⟨hs', hp3, hc3⟩ => ?_)
  subst s'
  have hpc : H2 <+: Hc := by
    refine prefix_of_get? (by simp [Hc]; omega) (fun j hj => ?_)
    simp only [Hc]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
    exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hpB
  have hlvB : BlkAt H3 H2.length (vl.map Enc.idxW) := by
    refine ⟨?_, fun j hj => ?_⟩
    · have := ConPanqueque.T.Decl.get_prefix (show Hc[H2.length]? = some (BitVec.ofNat 64 vl.length) by
        simp only [Hc]; rw [List.getElem?_take_of_lt (by omega)]; exact hB0) hp3
      simpa using this
    · simp only [List.length_map] at hj
      simpa using hc3 j hj (Nat.zero_le _)
  have hp13 : H <+: H3 := (hp2'.trans hpc).trans hp3
  refine specR_guardI arfDn ds.length 58 (by decide) (by simp +decide [Env.get_cons, Env.get, arfParams, ctxEnv])
    (by omega) (fun hdl58 => ?_)
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN4 => ?_)
  have hHN4' : H3.length ≤ C.HN := hHN4
  refine specR_allocI (C := ctxH C1 H3) arfPs _ (ds.length + 1) (by omega) (by decide) (fun v => ?_)
    (fun H5 ws2 hp5 hws2 hroom2 => ?_)
  · simp +decide [sev, Env.get_cons, Env.get, arfParams, ctxEnv]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hp5' : H3 <+: H5 := hp5
  have hq5 : H5.length < (ctxH (ctxH C1 H3) (H5 ++ ws2)).H.length := by show H5.length < (H5 ++ ws2).length; simp; omega
  refine specR_heapStoreI (ctxOK_H hok1 _) (vv arfPs) (vv arfDn) H5.length hq5 (BitVec.ofNat 64 ds.length)
    (by simp +decide [sev, Env.get_cons] <;> rfl) (by simp +decide [sev, Env.get_cons, Env.get, arfParams, ctxEnv]) ?_
  change SpecR (Inv (ctxH C1 ((H5 ++ ws2).set H5.length (BitVec.ofNat 64 ds.length))) _ _ _ _) _ _ _ _
  generalize hB2 : (H5 ++ ws2).set H5.length (BitVec.ofNat 64 ds.length) = B2
  have hB2len : B2.length = H5.length + (ds.length + 1) := by rw [← hB2]; simp [hws2]
  have hB20 : B2[H5.length]? = some (BitVec.ofNat 64 ds.length) := by rw [← hB2, List.getElem?_set_self (by simp; omega)]
  have hpB2 : H5 <+: B2 := by
    refine prefix_of_get? (by omega) (fun j hj => ?_)
    rw [← hB2, List.getElem?_set_ne (by omega), List.getElem?_append_left hj]
  have hdsB2 : BlkAt B2 od (ds.map Enc.idxW) := blkAt_mono hds ((hp13.trans hp5').trans hpB2)
  let Hc2 := B2.take (H5.length + 1)
  rw [abstractPrefixList_eq]
  refine specR_callNIG (C := ctxH C1 B2) arfX fApFill apfParams [vv arfDs, vv arfPs, vv arfRp, .const 0, vv arfDn] apfBody
    [cellA C od, cellA C H5.length, BitVec.ofNat 64 rP, BitVec.ofNat 64 0, BitVec.ofNat 64 ds.length]
    (by decide) rfl (by decide) hc.apf
    ⟨by simp +decide [sev, Env.get_cons, Env.get, arfParams, ctxEnv], by simp +decide [sev, Env.get_cons]; rfl,
      by simp +decide [sev, Env.get_cons, Env.get, arfParams, ctxEnv], rfl,
      by simp +decide [sev, Env.get_cons, Env.get, arfParams, ctxEnv], trivial⟩
    (fun ps w s' st => ds.mapM (abstractPrefix rP 0) s = .ok (ps, s') ∧ PostAPF C1 Hc2 H5.length 0 ps w s' st)
    (fun ps w s' H' => ps.length = ds.length ∧ Hc2 <+: H' ∧
      ∀ j (hj : j < ps.length), H'[H5.length + 1 + 0 + j]? = some (Enc.idxW ps[j]))
    (fun ps w s' st ⟨hrun, H', hp', hs', hc'⟩ => ⟨H', ⟨mapM_len _ _ _ _ _ hrun, hp', hc'⟩, hs'⟩)
    (fun u hu _ hlk => specR_run (fun w' hw' => by
      subst hw'
      have := apf_spec (σ := σ) ra C1 hok1 (by ctx_tr hc.cR) hc.absf hc.apf ds od H5.length rP ds.length hrP
        (le_refl _) (by have := ConPanqueque.T.blkAt_len hds; simp at this; have := (hp13.trans hp5').length_le; omega)
        ds.length 0 B2 Hc2 s (by omega) (Nat.zero_le _) hdsB2 (by simp [Hc2]) (List.take_prefix _ _) (by omega)
      simp only [List.drop_zero, List.take_length] at this
      exact this _ (pre_of_lookups hu apfParams _ rfl hlk)))
    (fun ps w s3 H6 ⟨hpl, hp6, hc6⟩ => ?_)
  have hpc2 : H5 <+: Hc2 := by
    refine prefix_of_get? (by simp [Hc2]; omega) (fun j hj => ?_)
    simp only [Hc2]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
    exact ConPanqueque.T.Decl.get_prefix (List.getElem?_eq_getElem hj) hpB2
  have hpsB : BlkAt H6 H5.length (ps.map Enc.idxW) := by
    refine ⟨?_, fun j hj => ?_⟩
    · have := ConPanqueque.T.Decl.get_prefix (show Hc2[H5.length]? = some (BitVec.ofNat 64 ds.length) by
        simp only [Hc2]; rw [List.getElem?_take_of_lt (by omega)]; exact hB20) hp6
      simpa [hpl] using this
    · simp only [List.length_map] at hj
      have := hc6 j hj
      simpa using this
  have hp56 : H5 <+: H6 := hpc2.trans hp6
  have hp36 : H3 <+: H6 := hp5'.trans hp56
  have hlv6 : BlkAt H6 H2.length (vl.map Enc.idxW) := blkAt_mono hlvB hp36
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure (IRecRuleFire.nested vl ps)) (by rw [pure_bind]) ?_
  refine specR_callNIH (C := ctxH C1 H6) arfX fVae vaeParams [vv arfPs, .const 0, vv arfDn] vaeBody
    [cellA C H5.length, BitVec.ofNat 64 0, BitVec.ofNat 64 ps.length] (by decide) rfl (by decide) hc.vae
    ⟨by simp +decide [sev, Env.get_cons] <;> rfl, rfl,
      by simp +decide [sev, Env.get_cons, Env.get, arfParams, ctxEnv, hpl], trivial⟩
    (PostVA (ctxH C1 H6) s3 ps 0)
    (fun _ _ s' H' => H6 = H' ∧ s3 = s' ∧ ∀ j (hj : j < ps.length), 0 ≤ j → (denoteE s3.store ps[j]).isSome = true)
    (fun _ _ s' st ⟨h0, h1, h2⟩ => ⟨H6, List.prefix_refl _, ⟨rfl, h0.symm, h2⟩, h1⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu vaeParams _ rfl hlk)
      (vae_spec C1 hok1 hc.vae ps H5.length H6 hpsB ps.length 0 s3 (by omega) (Nat.zero_le _)))
    (fun _ w s4 H6' _ ⟨eH, es4, hpd⟩ => ?_)
  subst eH es4
  refine specR_atEntry fun t6 ht6 => ?_
  have hx6 : Ext s.store s3.store := ht6.sr.floor
  have hfd : FireDenL (IRecRuleFire.nested vl ps) s3.store := by
    refine ⟨fun lv h => ?_, fun lv pins h p hp => ?_⟩
    · rcases h with ⟨pins, h⟩ | h <;> cases h
      refine ⟨fun u hu => ?_, by omega⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hlvd u hu)
      rw [denoteL_ext hx hx6]; rfl
    · cases h
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      exact hpd j hj (Nat.zero_le _)
  refine specR_alloc6I (ctxOK_H hok1 H6) arfO (.const 1) (vv arfLv) (vv arfPs) (.const 0) (.const 0) (.const 0)
    1 (cellA C H2.length) (cellA C H5.length) 0 0 0 (by decide) (fun _ => rfl)
    (fun _ => by simp +decide [sev, Env.get_cons]; rfl) (fun _ => by simp +decide [sev, Env.get_cons]; rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun H7 ws7 hp7 hws7 hroom7 => ?_)
  obtain ⟨g0, g1, g2, -, -, -⟩ := img6_get H7 ws7 1 (cellA C H2.length) (cellA C H5.length) 0 0 0 hws7
  have hpi := img6_prefix H7 ws7 1 (cellA C H2.length) (cellA C H5.length) 0 0 0 hws7
  have hp67 : H6 <+: H7 := hp7
  exact specR_returnI _ (cellA C H7.length) (by simp [sev, Env.get_cons]; rfl) (fun t ht =>
    ⟨⟨_, hp13.trans (hp36.trans (hp67.trans hpi)), sr_of_eq ht.sr rfl rfl rfl rfl, H7.length, rfl,
      ⟨g0, ⟨cellA C H2.length, g1, H2.length, rfl, blkAt_mono hlv6 (hp67.trans hpi)⟩,
        ⟨cellA C H5.length, g2, H5.length, rfl, blkAt_mono hpsB (hp67.trans hpi)⟩⟩⟩, hfd⟩)

end

end ConPanqueque.T.Ind
