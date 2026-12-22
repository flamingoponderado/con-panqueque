import ConPanqueque.T.Core.NzWalk
import ConPanqueque.T.Ind.ReadBlockSplit

/-!
# `readBlock`: the shape and its declared feature flags

`bfkBody(b, i, k)`: whether the type records `i … k-1` of the block all declare flags (their flags words nonzero).
`rbfBody(b, nP)`: `readBlockShape`'s record, copied with the two flag words: whether every type record declares
flags, and the block itself, whose first records are the types.
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Decl ConPanqueque.T.WC

/-! ## The twin's flags -/

/-- A record's declared flags. -/
def ciFlags : IConstantInfo → Option ConLeche.IndFlags
  | .indInfo _ caps => caps.flags
  | _ => none

theorem blockFlagRecs_split : ∀ (xs : List IConstantInfo) (cvTs : List IConstantVal) (cs : List (IConstantVal × Nat × Nat))
    (rs : List (IConstantVal × Nat × Nat × Bool × List IRecRule)), blockSplit xs = some (cvTs, cs, rs) →
    blockFlagRecs xs = (xs.take cvTs.length).map ciFlags ∧
      ∀ i (hi : i < xs.length), i < cvTs.length → ∃ cv caps, xs[i] = .indInfo cv caps
  | [], cvTs, cs, rs, h => by
    simp [blockSplit, blockSplitCtors, blockSplitRecs] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp [blockFlagRecs]
  | x :: rest, cvTs, cs, rs, h => by
    cases x
    case indInfo cvT caps =>
      simp only [blockSplit] at h
      cases h2 : blockSplit rest with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨cv', cs', rs'⟩ := q
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨a, b⟩ := blockFlagRecs_split rest cv' _ _ h2
        refine ⟨by simp [blockFlagRecs, a, ciFlags], fun i hi hk => ?_⟩
        rcases i with _ | i
        · exact ⟨cvT, caps, rfl⟩
        · simpa using b i (by simpa using hi) (by simpa using hk)
    all_goals
      simp only [blockSplit] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp [blockFlagRecs], fun i _ hk => absurd hk (by simp)⟩
      · simp at h

theorem mapM_id_all : ∀ (l : List (Option ConLeche.IndFlags)), (∀ x ∈ l, x.isSome = true) →
    ∃ r, l.mapM id = some r ∧ l = r.map some
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨r, h1, h2⟩ := mapM_id_all l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (h a (List.mem_cons_self))
    exact ⟨f :: r, by rw [List.mapM_cons]; simp [hf, h1], by simp [hf, h2]⟩

theorem mapM_id_none : ∀ (l : List (Option ConLeche.IndFlags)), (∃ x ∈ l, x = none) → l.mapM id = none
  | [], h => by obtain ⟨x, hx, -⟩ := h; simp at hx
  | a :: l, h => by
    rw [List.mapM_cons]
    cases a with
    | none => rfl
    | some f =>
      have : ∃ x ∈ l, x = none := by
        obtain ⟨x, hx, rfl⟩ := h
        rcases List.mem_cons.mp hx with h | h
        · cases h
        · exact ⟨none, h, rfl⟩
      simp [mapM_id_none l this]

theorem flagW_ne (f : ConLeche.IndFlags) : flagW f ≠ 0 := by
  obtain ⟨a, b, c, d, e⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem flagOW_eq0 (o : Option ConLeche.IndFlags) : flagOW o = 0 ↔ o = none := by
  cases o with
  | none => simp [flagOW]
  | some f => simp only [flagOW, reduceCtorEq, iff_false]; exact flagW_ne f

/-! ## The scan -/

def bfkB := ofString "bfk_b"
def bfkI := ofString "bfk_i"
def bfkK := ofString "bfk_k"
def bfkQ := ofString "bfk_q"
def bfkW := ofString "bfk_w"
def bfkR := ofString "bfk_r"
def fBfk := ofString "blockFlagsAll"

def bfkParams : List MlS := [bfkB, bfkI, bfkK]
def bfkLocals : List MlS := [bfkQ, bfkW, bfkR]

def bfkBody : ProgHOL 64 := prologue bfkLocals
  (.ite (.cmp .lower (vv bfkI) (vv bfkK))
    (.seq (.assign .local bfkQ (.load .one (.op .add [vv bfkB, .op .add [.panop .mul [vv bfkI, .const 8], .const 8]])))
    (.seq (.assign .local bfkW (.load .one (.op .add [vv bfkQ, .const 80])))
    (.ite (.cmp .equal (vv bfkW) (.const 0)) (.return (.const 0))
      (.seq (.call (some (some (.local, bfkR), none)) fBfk [vv bfkB, .op .add [vv bfkI, .const 1], vv bfkK])
        (.return (vv bfkR))))))
    (.return (.const 1)))

section
variable {σ : Type}

theorem bfk_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ bfkLocals → (ctxEnv C ++ bfkParams.zip vals).get x = none :=
  Knot.params_none C bfkLocals bfkParams vals (by decide) (by decide)

/-- **Do the type records from `i` on all declare flags?** -/
theorem bfk_spec (C : Ctx)
    (hc : C.code.lookup fBfk = some (bfkParams.map (fun p => (p, ShapeHOL.one)), bfkBody, .one))
    (blk : List IConstantInfo) (ob k : Nat) (hlen : blk.length < 2 ^ 59) (hk : k ≤ blk.length)
    (hind : ∀ i (hi : i < blk.length), i < k → ∃ cv caps, blk[i] = .indInfo cv caps)
    (hblk : IndBlk C C.H ob blk) (s : AState) :
    ∀ f i, k - i = f → i ≤ k →
      SpecR (σ := σ) (Pre C s (bfkParams.zip [cellA C ob, BitVec.ofNat 64 i, BitVec.ofNat 64 k])) bfkBody s
        (pure (((blk.take k).drop i).all fun ci => (ciFlags ci).isSome)) (PostBS C s) := by
  obtain ⟨os, hosl, hosb, -, hfc⟩ := hblk
  intro f
  induction f with
  | zero =>
    intro i hf hi
    have hin : i = k := by omega
    subst hin
    refine specR_prologue (postBS_locals C s) (bfk_none C _) ?_
    have hlw := nd_lt_iff i i (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, bfkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_eq_nil_of_le (by simp)]
    exact specR_returnI _ 1 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i hf hi
    have hin : i < k := by omega
    have hib : i < blk.length := by omega
    refine specR_prologue (postBS_locals C s) (bfk_none C _) ?_
    have hlw := nd_lt_iff i k (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, bfkParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := hosb.2 i (by simp [hosl]; omega)
    simp only [List.getElem_map] at hx
    obtain ⟨cv, caps, hci⟩ := hind i hib hin
    have hfw := hfc i hib (by omega) cv caps hci
    have hcf : ciFlags blk[i] = caps.flags := by rw [hci]; rfl
    refine UD.specR_heapLoadI' (C := C) bfkQ _ (ob + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, bfkParams, ctxEnv]; exact cellA_mulIdx C ob i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := C) bfkW _ (os[i]'(by omega) + 10) _ hfw (by decide)
      (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C _ 10) ?_
    have hdrop : (blk.take k).drop i = blk[i] :: (blk.take k).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [hdrop, List.all_cons, hcf]
    cases hfl : caps.flags with
    | none =>
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, hfl, flagOW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | some fl =>
      have hne := flagW_ne fl
      refine specR_ifI _ 0 (by
          simp +decide [sev, Env.get_cons, hfl, flagOW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only [Option.isSome_some, Bool.true_and]
      refine specR_congr (m' := pure (((blk.take k).drop (i + 1)).all fun ci => (ciFlags ci).isSome) >>= fun b => pure b)
        (by rw [bind_pure]) ?_
      refine specR_callNIH (C := C) bfkR fBfk bfkParams [vv bfkB, .op .add [vv bfkI, .const 1], vv bfkK] bfkBody
        [cellA C ob, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 k] (by decide) rfl (by decide) hc
        ⟨by simp +decide [sev, Env.get_cons, Env.get, bfkParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, bfkParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, bfkParams, ctxEnv], trivial⟩
        (PostBS C s) (fun b w s' H' => s' = s ∧ H' = C.H ∧ w = boolW b)
        (fun b w s' st ⟨h1, h2, h3⟩ => ⟨C.H, List.prefix_refl _, ⟨h1, rfl, h2⟩, by subst h1; exact h3⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu bfkParams _ rfl hlk) (ih (i + 1) (by omega) (by omega)))
        (fun b w s1 H1 _ ⟨e1, e2, e3⟩ => ?_)
      subst e1 e2 e3
      exact specR_returnI _ (boolW b) (by simp [Env.get_cons]) (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

/-! ## The shape with its flags -/

def rbfB := ofString "rbf_b"
def rbfNP := ofString "rbf_np"
def rbfS := ofString "rbf_s"
def rbfM := ofString "rbf_m"
def rbfK := ofString "rbf_k"
def rbfF := ofString "rbf_f"
def rbfW := ofString "rbf_w"
def rbfW1 := ofString "rbf_w1"
def rbfW2 := ofString "rbf_w2"
def rbfW3 := ofString "rbf_w3"
def rbfW4 := ofString "rbf_w4"
def rbfW5 := ofString "rbf_w5"
def rbfW6 := ofString "rbf_w6"
def rbfO := ofString "rbf_o"
def fRbf := ofString "readBlockFlagged"

def rbfParams : List MlS := [rbfB, rbfNP]
def rbfLocals : List MlS := [rbfS, rbfM, rbfK, rbfF, rbfW1, rbfW2, rbfW3, rbfW4, rbfW5, rbfW6, rbfO]

def rbfBody (C : Ctx) : ProgHOL 64 := prologue rbfLocals
  (.seq (.call (some (some (.local, rbfS), none)) fReadBlock [vv rbfB, vv rbfNP])
  (.seq (.assign .local rbfM (.load .one (vv rbfS)))
  (.seq (.assign .local rbfK (.load .one (vv rbfM)))
  (.seq (.call (some (some (.local, rbfF), none)) fBfk [vv rbfB, .const 0, vv rbfK])
  (.seq (.assign .local rbfW1 (.load .one (.op .add [vv rbfS, .const 8])))
  (.seq (.assign .local rbfW2 (.load .one (.op .add [vv rbfS, .const 16])))
  (.seq (.assign .local rbfW3 (.load .one (.op .add [vv rbfS, .const 24])))
  (.seq (.assign .local rbfW4 (.load .one (.op .add [vv rbfS, .const 32])))
  (.seq (.assign .local rbfW5 (.load .one (.op .add [vv rbfS, .const 40])))
  (.seq (.assign .local rbfW6 (.load .one (.op .add [vv rbfS, .const 48])))
  (alloc9 C rbfO (vv rbfM) (vv rbfW1) (vv rbfW2) (vv rbfW3) (vv rbfW4) (vv rbfW5) (vv rbfW6) (vv rbfF) (vv rbfB)
    (.return (vv rbfO)))))))))))))

structure RBFCodes (C : Ctx) : Prop where
  rb : RBCodes C
  bfk : C.code.lookup fBfk = some (bfkParams.map (fun p => (p, ShapeHOL.one)), bfkBody, .one)
  self : C.code.lookup fRbf = some (rbfParams.map (fun p => (p, ShapeHOL.one)), rbfBody C, .one)

section
variable {σ : Type}

theorem rbf_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ rbfLocals → (ctxEnv C ++ rbfParams.zip vals).get x = none :=
  Knot.params_none C rbfLocals rbfParams vals (by decide) (by decide)

/-- The block's shape, a record in a bigger heap. -/
def PostRBF (C : Ctx) (p : BlockShape) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  ∃ H', C.H <+: H' ∧ SR (ctxH C H') s' st ∧ ∃ o, w = cellA C o ∧ ShapeRep C H' o p

theorem postRBF_locals (C : Ctx) : ∀ a w s' (st : PState σ) (L : HolFiniteMapExact MlS (ValueHOL 64)),
    PostRBF C a w s' st → PostRBF C a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨H', hp, hs, h⟩ => ⟨H', hp, sr_of_eq hs rfl rfl rfl rfl, h⟩

theorem unwrap_readBlock (nPd : Nat) (blk : List IConstantInfo) :
    unwrapE (readBlock nPd blk) = unwrapE (readBlockShape nPd blk) >>= fun p =>
      pure { p with flags := blockFlagsOf blk } := by
  unfold readBlock unwrapE
  simp only [bind_assoc]
  congr 1; funext r
  cases r with
  | error e => rfl
  | ok p => simp

set_option maxHeartbeats 8000000 in
/-- **`readBlock`**. -/
theorem rbf_spec (ra : ConPanqueque.Hash.RuntimeAssumptions) (C : Ctx) (hok : CtxOK C) (hc : RBFCodes C)
    (blk : List IConstantInfo) (ob nPd : Nat) (hlen : blk.length < 2 ^ 59) (hnP : nPd < 2 ^ 59)
    (hlp : ∀ i (hi : i < blk.length), blk[i].toConstantVal.levelParams.length < 2 ^ 59)
    (hA : denoteN C.St.ns anonH = some .anonymous)
    (hLE : ∀ (H : List (BitVec 64)) s1 (u v : LIdx), C.H <+: H → (denoteL s1.store.ls u).isSome = true →
      (denoteL s1.store.ls v).isSome = true →
      SpecR (σ := σ) (Pre (ctxH C H) s1 [(LEq.pLa, Enc.idxW u), (LEq.pLb, Enc.idxW v)]) LLeq.eqvBody s1 (lvlEq? u v)
        (LLeq.PostLB (ctxH C H)))
    (H : List (BitVec 64)) (s : AState) (hp : C.H <+: H) (hblk : IndBlk C H ob blk) :
    SpecR (σ := σ) (Pre (ctxH C H) s (rbfParams.zip [cellA C ob, BitVec.ofNat 64 nPd])) (rbfBody C) s
      (unwrapE (readBlock nPd blk)) (PostRBF (ctxH C H)) := by
  refine specR_prologue (postRBF_locals _) (rbf_none _ _) ?_
  rw [unwrap_readBlock]
  refine specR_callNIH (C := ctxH C H) rbfS fReadBlock rbParams [vv rbfB, vv rbfNP] (rbBody C)
    [cellA C ob, BitVec.ofNat 64 nPd] (by decide) rfl (by decide) hc.rb.rb
    ⟨by simp +decide [sev, Env.get, rbfParams, ctxEnv], by simp +decide [sev, Env.get, rbfParams, ctxEnv], trivial⟩
    (fun a w s' st => unwrapE (readBlockShape nPd blk) s = .ok (a, s') ∧ PostRB (ctxH C H) a w s' st)
    (fun a w s' H' => unwrapE (readBlockShape nPd blk) s = .ok (a, s') ∧ ∃ o, w = cellA C o ∧ a.flags = none ∧
      ShapeRep0 C H' o a)
    (fun a w s' st ⟨hr, H', hp', hsr, o, hw, hf, h⟩ => ⟨H', hp', ⟨hr, o, hw, hf, h⟩, hsr⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu rbParams _ rfl hlk)
      (rb_spec ra C hok hc.rb blk ob nPd hlen hnP hlp hA hLE H s hp hblk)))
    (fun p w s1 H1 hp1 ⟨hrun, o, hw, hf0, hsh⟩ => ?_)
  subst hw
  have hp1' : H <+: H1 := hp1
  have hblk1 : IndBlk C H1 ob blk := indBlk_mono hblk hp1'
  obtain ⟨⟨cvTs, cs, rs, hbs, hkl, -⟩, -⟩ := readBlockShape_facts (unwrapE_ok hrun)
  obtain ⟨hfr, hind⟩ := blockFlagRecs_split _ _ _ _ hbs
  have hbl := (blockSplit_layout _ _ _ _ hbs).2
  have hkl' : cvTs.length = p.members.length := hkl
  obtain ⟨⟨om, hom, hM⟩, ⟨or_, hor, hR⟩, hnPe, hel, hrs, hlg, hip⟩ := hsh
  refine UD.specR_heapLoadI' (C := ctxH C H1) rbfM (vv rbfS) o _ hom (by decide) (by simp [sev, Env.get_cons] <;> rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H1) rbfK (vv rbfM) om _ hM.1 (by decide) (by simp [sev, Env.get_cons] <;> rfl) ?_
  let fb : Bool := ((blk.take p.members.length).drop 0).all fun ci => (ciFlags ci).isSome
  refine specR_congr (m' := (pure fb : AM Bool) >>= fun _ => pure { p with flags := blockFlagsOf blk }) (by simp) ?_
  refine specR_callNIH (C := ctxH C H1) rbfF fBfk bfkParams [vv rbfB, .const 0, vv rbfK] bfkBody
    [cellA C ob, BitVec.ofNat 64 0, BitVec.ofNat 64 p.members.length] (by decide) rfl (by decide) hc.bfk
    ⟨by simp +decide [sev, Env.get_cons, Env.get, rbfParams, ctxEnv], rfl, by simp +decide [sev, Env.get_cons], trivial⟩
    (fun b w s' st => (pure fb : AM Bool) s1 = .ok (b, s') ∧ PostBS (ctxH C H1) s1 b w s' st)
    (fun b w s' H' => b = fb ∧ s' = s1 ∧ H' = H1 ∧ w = boolW b)
    (fun b w s' st ⟨hr, h1, h2, h3⟩ => ⟨H1, List.prefix_refl _, ⟨(AM.pure_ok hr).1, h1, rfl, h2⟩, by subst h1; exact h3⟩)
    (fun u hu _ hlk => specR_run (Knot.specR_of_pre u (pre_of_lookups hu bfkParams _ rfl hlk)
      (bfk_spec (ctxH C H1) hc.bfk blk ob p.members.length hlen (by omega)
        (fun i hi hk => hind i hi (by omega)) hblk1 s1 _ 0 rfl (Nat.zero_le _))))
    (fun b w s2 H2 _ ⟨e0, e1, e2, e3⟩ => ?_)
  subst e0 e1 e2 e3
  refine UD.specR_heapLoadI' (C := ctxH C H2) rbfW1 _ (o + 1) _ hor (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add8 C o) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H2) rbfW2 _ (o + 2) _ hnPe.1 (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C o 2) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H2) rbfW3 _ (o + 3) _ hel (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C o 3) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H2) rbfW4 _ (o + 4) _ hrs (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C o 4) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H2) rbfW5 _ (o + 5) _ hlg (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C o 5) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H2) rbfW6 _ (o + 6) _ hip (by decide)
    (by simp +decide [sev, Env.get_cons]; exact cellA_add_ofNat C o 6) ?_
  refine specR_alloc9I (ctxOK_H hok H2) rbfO _ _ _ _ _ _ _ _ _ (cellA C om) (cellA C or_) (BitVec.ofNat 64 p.nP)
    (Enc.idxW p.elim) (Enc.idxW p.resSort) (boolW p.large) (boolW p.isProp) (boolW fb) (cellA C ob) (by decide)
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun _ => by simp +decide [sev, Env.get_cons]) (fun _ => by simp +decide [sev, Env.get_cons])
    (fun _ => by simp +decide [sev, Env.get_cons, Env.get, rbfParams, ctxEnv]) (fun H3 r hp3 g => ?_)
  have hp3' : H2 <+: H3 := hp3
  have hflw : FlagsW C H3 p.members.length (boolW fb) (cellA C ob) (blockFlagsOf blk) := by
    unfold blockFlagsOf
    rw [hfr, hkl']
    cases hfb : fb with
    | false =>
      have : ∃ x ∈ (blk.take p.members.length).map ciFlags, x = none := by
        have h0 : ¬ (∀ ci ∈ blk.take p.members.length, (ciFlags ci).isSome = true) := by
          intro h
          have : fb = true := by simp only [fb, List.drop_zero, List.all_eq_true]; exact h
          rw [hfb] at this; cases this
        simp only [Classical.not_forall] at h0
        obtain ⟨ci, hci, hn⟩ := h0
        exact ⟨ciFlags ci, List.mem_map_of_mem hci, by simpa using hn⟩
      rw [mapM_id_none _ this]; rfl
    | true =>
      have hall : ∀ ci ∈ blk.take p.members.length, (ciFlags ci).isSome = true := by
        have h := hfb; simp only [fb, List.drop_zero, List.all_eq_true] at h; exact h
      obtain ⟨l, hl1, hl2⟩ := mapM_id_all ((blk.take p.members.length).map ciFlags) (fun x hx => by
        obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hx; exact hall ci hci)
      rw [hl1]
      have hll : l.length = p.members.length := by
        have := congrArg List.length hl2; simp at this; omega
      obtain ⟨os, hosl, hosb, -, hfc⟩ := hblk1
      refine ⟨rfl, hll, ob, rfl, fun i hi => ⟨os[i]'(by omega), ?_, ?_⟩⟩
      · have hx := hosb.2 i (by simp [hosl]; omega)
        simp only [List.getElem_map] at hx
        exact get_prefix hx hp3'
      · obtain ⟨cv, caps, hci⟩ := hind i (by omega) (by omega)
        have h1 := hfc i (by omega) (by omega) cv caps hci
        have h2 : caps.flags = some l[i] := by
          have h3 : ((blk.take p.members.length).map ciFlags)[i]'(by simp; omega) = (l.map some)[i]'(by simpa using hi) := by
            simp only [hl2]
          simp only [List.getElem_map, List.getElem_take, hci] at h3
          exact h3
        rw [h2] at h1
        exact get_prefix h1 hp3'
  exact specR_returnI _ (cellA C r) (by simp +decide [sev, Env.get_cons] <;> rfl) (fun t ht => ⟨H3, hp1'.trans hp3',
    sr_of_eq ht.sr rfl rfl rfl rfl, r, rfl,
    ⟨om, g 0 (by decide), ptrsRep_mono hp3' (fun _ _ h => memberRep_mono hp3' h) hM⟩,
    ⟨or_, g 1 (by decide), ptrsRep_mono hp3' (fun _ _ h => recRep_mono hp3' h) hR⟩,
    ⟨by simpa using g 2 (by decide), hnPe.2⟩, by simpa using g 3 (by decide), by simpa using g 4 (by decide),
    by simpa using g 5 (by decide), by simpa using g 6 (by decide),
    ⟨boolW fb, cellA C ob, by simpa using g 7 (by decide), by simpa using g 8 (by decide), hflw⟩⟩)

end

end ConPanqueque.T.Ind
