import ConPanqueque.T.Ind.ClassKeys

/-!
# A class as a major premise (`targetMajorOf`, the member branch) and `classMajors`

An outside inductive (a nested block's container) halts: the subset the port checks is the unnested blocks.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

/-! ## The member index of a name -/

def mfiM := ofString "mfi_m"
def mfiX := ofString "mfi_x"
def mfiI := ofString "mfi_i"
def mfiN := ofString "mfi_n"
def mfiP := ofString "mfi_p"
def mfiC := ofString "mfi_c"
def mfiY := ofString "mfi_y"
def mfiR := ofString "mfi_r"
def fMemFindIdx := ofString "memberFindIdx"

def mfiParams : List MlS := [mfiM, mfiX, mfiI, mfiN]
def mfiLocals : List MlS := [mfiP, mfiC, mfiY, mfiR]

def mfiBody : ProgHOL 64 := prologue mfiLocals
  (.ite (.cmp .lower (vv mfiI) (vv mfiN))
    (.seq (.assign .local mfiP (.load .one (.op .add [vv mfiM, .op .add [.panop .mul [vv mfiI, .const 8], .const 8]])))
    (.seq (.assign .local mfiC (.load .one (vv mfiP)))
    (.seq (.assign .local mfiY (.load .one (vv mfiC)))
    (.ite (.cmp .equal (vv mfiY) (vv mfiX)) (.return (.op .add [vv mfiI, .const 1]))
      (.seq (.call (some (some (.local, mfiR), none)) fMemFindIdx [vv mfiM, vv mfiX, .op .add [vv mfiI, .const 1], vv mfiN])
        (.return (vv mfiR)))))))
    (.return (.const 0)))

section
variable {σ : Type}

theorem mfi_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ mfiLocals → (ctxEnv C ++ mfiParams.zip vals).get x = none :=
  Knot.params_none C mfiLocals mfiParams vals (by decide) (by decide)

theorem findIdx_drop_name (xs : List NIdx) (q : NIdx) (i : Nat) (hi : i < xs.length) :
    ((xs.drop i).findIdx? (· == q)).map (· + i) =
      if xs[i] = q then some i else ((xs.drop (i + 1)).findIdx? (· == q)).map (· + (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, List.findIdx?_cons]
  by_cases h : xs[i] = q
  · simp [h]
  · simp [h, Option.map_map, Function.comp_def]; congr 1; funext x; omega

/-- An entry at `o` whose first word points to a record named `n` (a member's view through its constant). -/
def NameRep (C : Ctx) (H : List (BitVec 64)) (o : Nat) (n : NIdx) : Prop :=
  ∃ oc, H[o]? = some (cellA C oc) ∧ H[oc]? = some (Enc.idxW n)

theorem nameRep_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {n : NIdx}
    (h : NameRep C H o n) : NameRep C H' o n :=
  let ⟨oc, h1, h2⟩ := h; ⟨oc, get_prefix h1 hp, get_prefix h2 hp⟩

/-- A members block names its members. -/
theorem ptrsRep_names {C : Ctx} {H : List (BitVec 64)} {om : Nat} {ms : List MemberShape}
    (hM : PtrsRep C H om (MemberRep C H) ms) : PtrsRep C H om (NameRep C H) (ms.map (·.cvT.name)) :=
  ⟨by simpa using hM.1, fun i hi => by
    obtain ⟨oi, h1, ⟨oc, hoc, hcv⟩, -⟩ := hM.2 i (by simpa using hi)
    exact ⟨oi, h1, oc, hoc, by simpa using hcv.1⟩⟩

/-- **`memberFindIdx`** from entry `i` over a block of named entries: the first named `x`, as `optNatW`. -/
theorem mfi_specN (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fMemFindIdx = some (mfiParams.map (fun p => (p, ShapeHOL.one)), mfiBody, .one))
    (names : List NIdx) (x : NIdx) (om : Nat) (H : List (BitVec 64)) (hM : PtrsRep C H om (NameRep C H) names)
    (hml : names.length < 2 ^ 59) :
    ∀ f i (s : AState), names.length - i = f → i ≤ names.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (mfiParams.zip [cellA C om, Enc.idxW x, BitVec.ofNat 64 i, BitVec.ofNat 64 names.length]))
        mfiBody s (pure (((names.drop i).findIdx? (· == x)).map (· + i))) (PostON (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i s hf hi
    have hin : i = names.length := by omega
    subst hin
    refine specR_prologue (postON_locals _) (mfi_none _ _) ?_
    have hlw := nd_lt_iff names.length names.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, mfiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [show names.drop names.length = [] by simp]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, (fun _ h => by simp at h), sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i s hf hi
    have hin : i < names.length := by omega
    refine specR_prologue (postON_locals _) (mfi_none _ _) ?_
    have hlw := nd_lt_iff i names.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, mfiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [findIdx_drop_name names x i (by simpa using hin)]
    obtain ⟨omi, hmi, oc, hoc, hnm⟩ := hM.2 i hin
    refine UD.specR_heapLoadI' (C := ctxH C H) mfiP _ (om + 1 + i) _ hmi (by decide)
      (by simp +decide [sev, Env.get, mfiParams, ctxEnv]; exact cellA_mulIdx C om i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) mfiC (vv mfiP) omi _ hoc (by decide) (by simp +decide [sev, Env.get_cons]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) mfiY (vv mfiC) oc _ hnm (by decide) (by simp +decide [sev, Env.get_cons]; rfl) ?_
    by_cases he : names[i] = x
    · rw [if_pos he]
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, mfiParams, ctxEnv,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL, he]) (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ (BitVec.ofNat 64 (i + 1))
        (by simp +decide [sev, Env.get_cons, Env.get, mfiParams, ctxEnv]; exact word_add1_eq i)
        (fun t ht => ⟨rfl, (fun p hp => by cases hp; omega), sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    rw [if_neg he]
    have hw : Enc.idxW names[i] ≠ Enc.idxW x := fun e => he (Enc.idxW_inj e)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, mfiParams, ctxEnv,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hw]) (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_congr (m' := (pure (((names.drop (i + 1)).findIdx? (· == x)).map (· + (i + 1))) :
      AM (Option Nat)) >>= fun r => pure r) (by simp) ?_
    refine specR_callNIM mfiR fMemFindIdx mfiParams [vv mfiM, vv mfiX, .op .add [vv mfiI, .const 1], vv mfiN] mfiBody
      [cellA C om, Enc.idxW x, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 names.length] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, mfiParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, mfiParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, mfiParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, mfiParams, ctxEnv], trivial⟩
      (PostON (ctxH C H)) (fun _ _ _ _ h => h.2.2)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu mfiParams _ rfl hlk) (ih (i + 1) s (by omega) (by omega)))
      (fun r w s1 st ⟨hw', hb, _⟩ => ?_)
    subst hw'
    exact specR_returnI _ _ (by simp [Env.get]) (fun t ht => ⟨rfl, hb, sr_of_eq ht.sr rfl rfl rfl rfl⟩)


/-- **`memberFindIdx`** from member `i`: the first member named `x`, as `optNatW`. -/
theorem mfi_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fMemFindIdx = some (mfiParams.map (fun p => (p, ShapeHOL.one)), mfiBody, .one))
    (ms : List MemberShape) (x : NIdx) (om : Nat) (H : List (BitVec 64)) (hM : PtrsRep C H om (MemberRep C H) ms)
    (hml : ms.length < 2 ^ 59) :
    ∀ f i (s : AState), ms.length - i = f → i ≤ ms.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (mfiParams.zip [cellA C om, Enc.idxW x, BitVec.ofNat 64 i, BitVec.ofNat 64 ms.length]))
        mfiBody s (pure ((((ms.map (·.cvT.name)).drop i).findIdx? (· == x)).map (· + i))) (PostON (ctxH C H)) := by
  intro f i s hf hi
  have h := mfi_specN (σ := σ) C hok hc (ms.map (·.cvT.name)) x om H (ptrsRep_names hM) (by simpa using hml) f i s
    (by simpa using hf) (by simpa using hi)
  simpa only [List.length_map] using h

end

/-! ## `targetMajorOf` (the member branch) -/

/-- A target major at `o`: `[nIdx, ctors, member + 1, ptr]`, `ptr ↦ [ind, lvls, ds block, nPc]`. -/
def TMRep (C : Ctx) (H : List (BitVec 64)) (o : Nat) (m : TargetMajor) : Prop :=
  ∃ oa, H[o + 3]? = some (cellA C oa) ∧ H[oa]? = some (Enc.idxW m.ind) ∧ H[oa + 1]? = some (Enc.idxW m.lvls) ∧
    (∃ od, H[oa + 2]? = some (cellA C od) ∧ BlkAt H od (m.ds.map Enc.idxW)) ∧ NatE H (oa + 3) m.nPc ∧
    NatE H o m.nIdx ∧ (∃ oc, H[o + 1]? = some (cellA C oc) ∧ CtorsRep C H oc m.ctors) ∧
    H[o + 2]? = some (optNatW m.member) ∧ ∀ t, m.member = some t → t < 2 ^ 62

theorem tmRep_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {m : TargetMajor}
    (h : TMRep C H o m) : TMRep C H' o m := by
  obtain ⟨oa, a, b, c, ⟨od, d, e⟩, f, g, ⟨oc, i, j⟩, k, l⟩ := h
  exact ⟨oa, get_prefix a hp, get_prefix b hp, get_prefix c hp, ⟨od, get_prefix d hp, blkAt_mono e hp⟩, natE_mono hp f,
    natE_mono hp g, ⟨oc, get_prefix i hp, ctorsRep_mono hp j⟩, get_prefix k hp, l⟩

/-- A target major as a fresh record, at the openers `pfvs` with no normal forms. -/
def PostTM (C : Ctx) (pfvs : List EIdx) (m : TargetMajor) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ TMRep C H' o m ∧ m.pfvs = pfvs ∧ m.nfs = [] ∧ SR (ctxH C H') s' st

theorem postTM_locals (C : Ctx) (pfvs : List EIdx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTM (σ := σ) C pfvs a w s' st → PostTM C pfvs a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, h2, h3, hs⟩ => ⟨H', o, hp, hw, h1, h2, h3, sr_of_eq hs rfl rfl rfl rfl⟩


/-! ## `classMajors` -/

/-- A block of key records. -/
def KeyBlk (C : Ctx) (H : List (BitVec 64)) (o : Nat) (ks : List ClassKey) : Prop :=
  ∃ ps : List Nat, ps.length = ks.length ∧ BlkAt H o (ps.map (cellA C)) ∧
    ∀ k (hk : k < ks.length), ∃ op, ps[k]? = some op ∧ KeyRep C H op ks[k]

theorem keyBlk_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {ks : List ClassKey}
    (h : KeyBlk C H o ks) : KeyBlk C H' o ks :=
  let ⟨ps, hl, hb, hr⟩ := h
  ⟨ps, hl, blkAt_mono hb hp, fun k hk => let ⟨op, h1, h2⟩ := hr k hk; ⟨op, h1, keyRep_mono hp h2⟩⟩

/-- A block of target-major records at the openers `pfvs`. -/
def TMBlk (C : Ctx) (H : List (BitVec 64)) (o : Nat) (pfvs : List EIdx) (ms : List TargetMajor) : Prop :=
  ∃ ps : List Nat, ps.length = ms.length ∧ BlkAt H o (ps.map (cellA C)) ∧
    ∀ k (hk : k < ms.length), ∃ op, ps[k]? = some op ∧ TMRep C H op ms[k] ∧ ms[k].pfvs = pfvs ∧ ms[k].nfs = []

theorem tmBlk_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {pfvs : List EIdx}
    {ms : List TargetMajor} (h : TMBlk C H o pfvs ms) : TMBlk C H' o pfvs ms :=
  let ⟨ps, hl, hb, hr⟩ := h
  ⟨ps, hl, blkAt_mono hb hp, fun k hk => let ⟨op, h1, h2, h3, h4⟩ := hr k hk; ⟨op, h1, tmRep_mono hp h2, h3, h4⟩⟩

/-- The majors' answer: a fresh block. -/
def PostTMs (C : Ctx) (pfvs : List EIdx) (ms : List TargetMajor) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H' o, C.H <+: H' ∧ w = cellA C o ∧ TMBlk C H' o pfvs ms ∧ SR (ctxH C H') s' st

theorem postTMs_locals (C : Ctx) (pfvs : List EIdx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostTMs (σ := σ) C pfvs a w s' st → PostTMs C pfvs a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', o, hp, hw, h1, hs⟩ => ⟨H', o, hp, hw, h1, sr_of_eq hs rfl rfl rfl rfl⟩


end ConPanqueque.T.Ind
