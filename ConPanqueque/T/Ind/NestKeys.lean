import ConPanqueque.T.Ind.ClassKeys

/-!
# Nested positivity's instantiation keys (GENERAL.md §17 step 5)

`fvClosedAll(a, i, n, b)`: the twin's `ds.allM fun x => do let fb ← fvarB coreWalkFuel x; pure (decide (fb ≤ b))`
(`nestWalkStack`, `nestContKey`, `nestContNew`), answering `1`/`0` (no halt on an open parameter).
-/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

namespace ConPanqueque.T.Ind

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.ExS ConPanqueque.T.ExI ConPanqueque.T.ExSP
open ConPanqueque.T.ExG ConPanqueque.T.ExPre ConPanqueque.T.ExA ConPanqueque.T.Decl ConPanqueque.T.WC

/-- A list as a block of pointers to its elements' records. -/
def PRep {α : Type} (C : Ctx) (H : List (BitVec 64)) (o : Nat) (Rep : List (BitVec 64) → Nat → α → Prop)
    (xs : List α) : Prop :=
  ∃ os : List Nat, os.length = xs.length ∧ BlkAt H o (os.map (cellA C)) ∧
    ∀ i (hi : i < xs.length) (ho : i < os.length), Rep H os[i] xs[i]

theorem pRep_mono {α : Type} {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat}
    {Rep : List (BitVec 64) → Nat → α → Prop} (hR : ∀ oi a, Rep H oi a → Rep H' oi a) {xs : List α}
    (h : PRep C H o Rep xs) : PRep C H' o Rep xs :=
  let ⟨os, h1, h2, h3⟩ := h; ⟨os, h1, blkAt_mono h2 hp, fun i hi ho => hR _ _ (h3 i hi ho)⟩

theorem pRep_snoc {α : Type} {C : Ctx} {H : List (BitVec 64)} {o' onew : Nat}
    {Rep : List (BitVec 64) → Nat → α → Prop} {xs : List α} {x : α} (os : List Nat) (h1 : os.length = xs.length)
    (h3 : ∀ i (hi : i < xs.length) (ho : i < os.length), Rep H os[i] xs[i]) (hx : Rep H onew x)
    (hb : BlkAt H o' (os.map (cellA C) ++ [cellA C onew])) : PRep C H o' Rep (xs ++ [x]) := by
  refine ⟨os ++ [onew], by simp [h1], by simpa using hb, fun i hi ho => ?_⟩
  by_cases hil : i < xs.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]; exact h3 i hil (by omega)
  · have hi' : i = xs.length := by simp at hi; omega
    subst hi'
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp [h1]; exact hx

/-- The twin's free-variable closedness test, named. -/
def fvClosedAt (b : Nat) (x : EIdx) : AM Bool := do
  let fb ← fvarB coreWalkFuel x
  pure (decide (fb ≤ b))

def fclA := ofString "fcl_a"
def fclI := ofString "fcl_i"
def fclN := ofString "fcl_n"
def fclP := ofString "fcl_p"
def fclX := ofString "fcl_x"
def fclB := ofString "fcl_b"
def fclR := ofString "fcl_r"
def fFvClosedAll := ofString "fvClosedAll"

def fclParams : List MlS := [fclA, fclI, fclN, fclP]
def fclLocals : List MlS := [fclX, fclB, fclR]

def fclBody : ProgHOL 64 := prologue fclLocals
  (.ite (.cmp .lower (vv fclI) (vv fclN))
    (.seq (.assign .local fclX (.load .one (.op .add [vv fclA, .op .add [.panop .mul [vv fclI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, fclB), none)) ExF.fFvarB [.const (BitVec.ofNat 64 coreWalkFuel), vv fclX])
    (.ite (.cmp .lower (vv fclP) (vv fclB)) (.return (.const 0))
      (.seq (.call (some (some (.local, fclR), none)) fFvClosedAll [vv fclA, .op .add [vv fclI, .const 1], vv fclN, vv fclP])
        (.return (vv fclR))))))
    (.return (.const 1)))

section
variable {σ : Type}

theorem fcl_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ fclLocals → (ctxEnv C ++ fclParams.zip vals).get x = none :=
  Knot.params_none C fclLocals fclParams vals (by decide) (by decide)

/-- **`fvClosedAll`** from position `i`. -/
theorem fcl_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fFvClosedAll = some (fclParams.map (fun p => (p, ShapeHOL.one)), fclBody, .one))
    (hcF : ExF.CodesF C (ExF.bodyF C))
    (hfvb : C.code.lookup ExF.fFvarB = some ([(pFu, .one), (pH, .one)], ExF.fvbBody C, .one))
    (ds : List EIdx) (pa b : Nat) (hb : b < 2 ^ 63) (H : List (BitVec 64)) (hA : BlkAt H pa (ds.map Enc.idxW)) :
    ∀ f i (s : AState), ds.length - i = f → i ≤ ds.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (fclParams.zip [cellA C pa, BitVec.ofNat 64 i, BitVec.ofNat 64 ds.length,
        BitVec.ofNat 64 b])) fclBody s ((ds.drop i).allM (fvClosedAt b)) (PostB (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i s hf hi
    have hin : i = ds.length := by omega
    subst hin
    refine specR_prologue (postB_locals _) (fcl_none _ _) ?_
    have hal := blkAt_len_le hA
    simp only [List.length_map] at hal
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff ds.length ds.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, fclParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length, List.allM_nil]
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i s hf hi
    have hin : i < ds.length := by omega
    refine specR_prologue (postB_locals _) (fcl_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hal := blkAt_len_le hA
    simp only [List.length_map] at hal
    have hlw := nd_lt_iff i ds.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, fclParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    rw [List.drop_eq_getElem_cons hin, List.allM_cons]
    have hx := hA.2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) fclX _ (pa + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, fclParams, ctxEnv]; exact cellA_mulIdx C pa i (by omega)) ?_
    unfold fvClosedAt
    simp only [bind_assoc]
    refine specR_callNIM fclB ExF.fFvarB [pFu, pH] [.const (BitVec.ofNat 64 coreWalkFuel), vv fclX] (ExF.fvbBody C)
      [BitVec.ofNat 64 coreWalkFuel, Enc.idxW ds[i]] (by decide) rfl (by decide) hfvb
      ⟨rfl, by simp +decide [sev, Env.get_cons], trivial⟩ (ExF.PostN (ctxH C H)) (fun _ _ _ _ h => h.2.2)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu [pFu, pH] _ rfl hlk)
        (ExF.fvarB_spec (ctxH C H) (ctxOK_H hok H) (by ctx_tr hcF) s coreWalkFuel ds[i] CV.coreWalkFuel_lt))
      (fun fb w s2 st ⟨hw, hfb, _⟩ => ?_)
    subst hw
    have hlw2 := ConPanqueque.T.Decl.nd_lt_iff b fb (by omega) (by omega)
    by_cases hle : fb ≤ b
    swap
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Env.get, fclParams, ctxEnv, natW,
          Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw2.mpr (by omega)]) (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [pure_bind, hle, decide_false, Bool.false_eq_true, ite_false]
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, fclParams, ctxEnv, natW,
        Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega) (fun h => absurd rfl h) (fun _ => ?_)
    simp only [pure_bind, decide_eq_true_eq, hle, if_true]
    refine specR_congr (m' := (ds.drop (i + 1)).allM (fvClosedAt b) >>= fun r => pure r) (by rw [bind_pure]; rfl) ?_
    refine specR_callNIH (C := ctxH C H) fclR fFvClosedAll fclParams [vv fclA, .op .add [vv fclI, .const 1], vv fclN, vv fclP]
      fclBody [cellA C pa, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 ds.length, BitVec.ofNat 64 b] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, fclParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, fclParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, fclParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, fclParams, ctxEnv],
        trivial⟩
      (PostB (ctxH C H)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu fclParams _ rfl hlk) (ih (i + 1) s2 (by omega) (by omega)))
      (fun r w s3 H3 hp3 hw => ?_)
    subst hw
    exact specR_returnI _ _ (by simp [Env.get]) (fun t ht => ⟨H3, hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end


/-! ## Handle blocks and keys compared -/

theorem idxW_eq_iff {k : ConRon.Arena.IdxKind} (a b : ConRon.Arena.Idx k) : Enc.idxW a = Enc.idxW b ↔ a = b :=
  ⟨Enc.idxW_inj, fun h => h ▸ rfl⟩

def beqA := ofString "beq_a"
def beqB := ofString "beq_b"
def beqI := ofString "beq_i"
def beqN := ofString "beq_n"
def beqX := ofString "beq_x"
def beqY := ofString "beq_y"
def beqR := ofString "beq_r"
def fBlkEqFrom := ofString "blkEqFrom"

def beqParams : List MlS := [beqA, beqB, beqI, beqN]
def beqLocals : List MlS := [beqX, beqY, beqR]

def beqBody : ProgHOL 64 := prologue beqLocals
  (.ite (.cmp .lower (vv beqI) (vv beqN))
    (.seq (.assign .local beqX (.load .one (.op .add [vv beqA, .op .add [.panop .mul [vv beqI, .const 8], .const 8]])))
    (.seq (.assign .local beqY (.load .one (.op .add [vv beqB, .op .add [.panop .mul [vv beqI, .const 8], .const 8]])))
    (.ite (.cmp .notEqual (vv beqX) (vv beqY)) (.return (.const 0))
      (.seq (.call (some (some (.local, beqR), none)) fBlkEqFrom [vv beqA, vv beqB, .op .add [vv beqI, .const 1], vv beqN])
        (.return (vv beqR))))))
    (.return (.const 1)))

section
variable {σ : Type}

theorem beq_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ beqLocals → (ctxEnv C ++ beqParams.zip vals).get x = none :=
  Knot.params_none C beqLocals beqParams vals (by decide) (by decide)

/-- **`blkEqFrom`**: two handle blocks of one length equal from position `i`. -/
theorem beq_spec {k : ConRon.Arena.IdxKind} (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fBlkEqFrom = some (beqParams.map (fun p => (p, ShapeHOL.one)), beqBody, .one))
    (xs ys : List (ConRon.Arena.Idx k)) (hl : xs.length = ys.length) (pa pb : Nat) (H : List (BitVec 64))
    (hA : BlkAt H pa (xs.map Enc.idxW)) (hB : BlkAt H pb (ys.map Enc.idxW)) :
    ∀ f i (s : AState), xs.length - i = f → i ≤ xs.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (beqParams.zip [cellA C pa, cellA C pb, BitVec.ofNat 64 i,
        BitVec.ofNat 64 xs.length])) beqBody s (pure (decide (xs.drop i = ys.drop i))) (PostB (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i s hf hi
    have hin : i = xs.length := by omega
    subst hin
    refine specR_prologue (postB_locals _) (beq_none _ _) ?_
    have hal := blkAt_len_le hA
    simp only [List.length_map] at hal
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff xs.length xs.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, beqParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    have hd : decide (xs.drop xs.length = ys.drop xs.length) = true := by
      rw [List.drop_length, hl, List.drop_length]; rfl
    rw [hd]
    exact specR_returnI _ 1 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i s hf hi
    have hin : i < xs.length := by omega
    have hin' : i < ys.length := by omega
    refine specR_prologue (postB_locals _) (beq_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hal := blkAt_len_le hA
    have hbl := blkAt_len_le hB
    simp only [List.length_map] at hal hbl
    have hlw := nd_lt_iff i xs.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, beqParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := hA.2 i (by simp; omega)
    have hy := hB.2 i (by simp; omega)
    simp only [List.getElem_map] at hx hy
    refine UD.specR_heapLoadI' (C := ctxH C H) beqX _ (pa + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, beqParams, ctxEnv]; exact cellA_mulIdx C pa i (by omega)) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) beqY _ (pb + 1 + i) _ hy (by decide)
      (by simp +decide [sev, Env.get_cons, Env.get, beqParams, ctxEnv]; exact cellA_mulIdx C pb i (by omega)) ?_
    have hdrop : decide (xs.drop i = ys.drop i) = (decide (xs[i] = ys[i]) && decide (xs.drop (i + 1) = ys.drop (i + 1))) := by
      conv_lhs => rw [List.drop_eq_getElem_cons hin, List.drop_eq_getElem_cons hin']
      simp only [List.cons.injEq, Bool.decide_and]
    rw [hdrop]
    by_cases he : xs[i] = ys[i]
    swap
    · have hw : Enc.idxW xs[i] ≠ Enc.idxW ys[i] := fun e => he (Enc.idxW_inj e)
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hw)
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [he, decide_false, Bool.false_and]
      exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, he])
      (fun h => absurd rfl h) (fun _ => ?_)
    simp only [he, decide_true, Bool.true_and]
    refine specR_congr (m' := pure (decide (xs.drop (i + 1) = ys.drop (i + 1))) >>= fun r => pure r) (by rw [bind_pure]) ?_
    refine specR_callNIH (C := ctxH C H) beqR fBlkEqFrom beqParams [vv beqA, vv beqB, .op .add [vv beqI, .const 1], vv beqN]
      beqBody [cellA C pa, cellA C pb, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 xs.length] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get_cons, Env.get, beqParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, beqParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, beqParams, ctxEnv]; exact word_add1_eq i,
        by simp +decide [sev, Env.get_cons, Env.get, beqParams, ctxEnv], trivial⟩
      (PostB (ctxH C H)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu beqParams _ rfl hlk) (ih (i + 1) s (by omega) (by omega)))
      (fun r w s3 H3 hp3 hw => ?_)
    subst hw
    exact specR_returnI _ _ (by simp [Env.get]) (fun t ht => ⟨H3, hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end


theorem nestKey_beq_iff (a b : NestKey) : (a == b) = true ↔ a = b := by
  cases a; cases b
  show instBEqNestKey.beq _ _ = true ↔ _
  unfold instBEqNestKey.beq
  simp only [Bool.and_eq_true, beq_iff_eq, NestKey.mk.injEq]

/-- A nested positivity key at `o`: `[cname, lvls, ds block]`. -/
def NKRep (C : Ctx) (H : List (BitVec 64)) (o : Nat) (k : NestKey) : Prop :=
  H[o]? = some (Enc.idxW k.cname) ∧ H[o + 1]? = some (Enc.idxW k.lvls) ∧
    ∃ od, H[o + 2]? = some (cellA C od) ∧ BlkAt H od (k.ds.map Enc.idxW)

theorem nkRep_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {o : Nat} {k : NestKey}
    (h : NKRep C H o k) : NKRep C H' o k :=
  let ⟨a, b, od, c, d⟩ := h; ⟨get_prefix a hp, get_prefix b hp, od, get_prefix c hp, blkAt_mono d hp⟩

def bqA := ofString "bq_a"
def bqB := ofString "bq_b"
def bqNa := ofString "bq_na"
def bqNb := ofString "bq_nb"
def bqR := ofString "bq_r"
def fHBlkEq := ofString "hBlkEq"

def bqParams : List MlS := [bqA, bqB]
def bqLocals : List MlS := [bqNa, bqNb, bqR]

def bqBody : ProgHOL 64 := prologue bqLocals
  (.seq (.assign .local bqNa (.load .one (vv bqA)))
  (.seq (.assign .local bqNb (.load .one (vv bqB)))
  (.ite (.cmp .notEqual (vv bqNa) (vv bqNb)) (.return (.const 0))
    (.seq (.call (some (some (.local, bqR), none)) fBlkEqFrom [vv bqA, vv bqB, .const 0, vv bqNa])
      (.return (vv bqR))))))

def keA := ofString "ke_q"
def keC := ofString "ke_c"
def keU := ofString "ke_us"
def keD := ofString "ke_d"
def keX := ofString "ke_x"
def keQd := ofString "ke_qd"
def keR := ofString "ke_r"
def fKeyEq := ofString "keyEq"

def keParams : List MlS := [keA, keC, keU, keD]
def keLocals : List MlS := [keX, keQd, keR]

def keBody : ProgHOL 64 := prologue keLocals
  (.seq (.assign .local keX (.load .one (vv keA)))
  (.ite (.cmp .notEqual (vv keX) (vv keC)) (.return (.const 0))
  (.seq (.assign .local keX (.load .one (.op .add [vv keA, .const 8])))
  (.ite (.cmp .notEqual (vv keX) (vv keU)) (.return (.const 0))
  (.seq (.assign .local keQd (.load .one (.op .add [vv keA, .const 16])))
  (.seq (.call (some (some (.local, keR), none)) fHBlkEq [vv keQd, vv keD])
    (.return (vv keR))))))))

def kmK := ofString "km_k"
def kmI := ofString "km_i"
def kmN := ofString "km_n"
def kmC := ofString "km_c"
def kmU := ofString "km_us"
def kmD := ofString "km_d"
def kmQ := ofString "km_q"
def kmE := ofString "km_e"
def kmR := ofString "km_r"
def fKeyMem := ofString "keyMem"

def kmParams : List MlS := [kmK, kmI, kmN, kmC, kmU, kmD]
def kmLocals : List MlS := [kmQ, kmE, kmR]

def kmBody : ProgHOL 64 := prologue kmLocals
  (.ite (.cmp .lower (vv kmI) (vv kmN))
    (.seq (.assign .local kmQ (.load .one (.op .add [vv kmK, .op .add [.panop .mul [vv kmI, .const 8], .const 8]])))
    (.seq (.call (some (some (.local, kmE), none)) fKeyEq [vv kmQ, vv kmC, vv kmU, vv kmD])
    (.ite (.cmp .notEqual (vv kmE) (.const 0)) (.return (.const 1))
      (.seq (.call (some (some (.local, kmR), none)) fKeyMem
          [vv kmK, .op .add [vv kmI, .const 1], vv kmN, vv kmC, vv kmU, vv kmD])
        (.return (vv kmR))))))
    (.return (.const 0)))

/-- The code the key comparisons run. -/
structure KMCodes (C : Ctx) : Prop where
  beq : C.code.lookup fBlkEqFrom = some (beqParams.map (fun p => (p, ShapeHOL.one)), beqBody, .one)
  bq : C.code.lookup fHBlkEq = some (bqParams.map (fun p => (p, ShapeHOL.one)), bqBody, .one)
  ke : C.code.lookup fKeyEq = some (keParams.map (fun p => (p, ShapeHOL.one)), keBody, .one)
  km : C.code.lookup fKeyMem = some (kmParams.map (fun p => (p, ShapeHOL.one)), kmBody, .one)

section
variable {σ : Type}

theorem bq_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ bqLocals → (ctxEnv C ++ bqParams.zip vals).get x = none :=
  Knot.params_none C bqLocals bqParams vals (by decide) (by decide)

theorem ke_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ keLocals → (ctxEnv C ++ keParams.zip vals).get x = none :=
  Knot.params_none C keLocals keParams vals (by decide) (by decide)

theorem km_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ kmLocals → (ctxEnv C ++ kmParams.zip vals).get x = none :=
  Knot.params_none C kmLocals kmParams vals (by decide) (by decide)

/-- **`blkEq`**: two handle blocks equal. -/
theorem bq_spec {k : ConRon.Arena.IdxKind} (C : Ctx) (hok : CtxOK C) (hc : KMCodes C)
    (xs ys : List (ConRon.Arena.Idx k)) (pa pb : Nat) (H : List (BitVec 64))
    (hA : BlkAt H pa (xs.map Enc.idxW)) (hB : BlkAt H pb (ys.map Enc.idxW)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (bqParams.zip [cellA C pa, cellA C pb])) bqBody s (pure (decide (xs = ys)))
      (PostB (ctxH C H)) := by
  refine specR_prologue (postB_locals _) (bq_none _ _) ?_
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : H.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  have hal := blkAt_len_le hA
  have hbl := blkAt_len_le hB
  simp only [List.length_map] at hal hbl
  refine UD.specR_heapLoadI' (C := ctxH C H) bqNa (vv bqA) pa _ hA.1 (by decide)
    (by simp +decide [sev, Env.get, bqParams, ctxEnv]; rfl) ?_
  refine UD.specR_heapLoadI' (C := ctxH C H) bqNb (vv bqB) pb _ hB.1 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, bqParams, ctxEnv]; rfl) ?_
  have hiff := word_eq_iff xs.length ys.length (by omega) (by omega)
  by_cases hl : xs.length = ys.length
  swap
  · have hne : xs ≠ ys := fun e => hl (by rw [e])
    refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        exact fun e => hl (hiff.mp e)) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [hne, decide_false]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, List.length_map, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hl])
    (fun h => absurd rfl h) (fun _ => ?_)
  refine specR_congr (m' := pure (decide (xs.drop 0 = ys.drop 0)) >>= fun r => pure r) (by simp) ?_
  refine specR_callNIH (C := ctxH C H) bqR fBlkEqFrom beqParams [vv bqA, vv bqB, .const 0, vv bqNa]
    beqBody [cellA C pa, cellA C pb, BitVec.ofNat 64 0, BitVec.ofNat 64 xs.length] (by decide) rfl (by decide) hc.beq
    ⟨by simp +decide [sev, Env.get_cons, Env.get, bqParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, bqParams, ctxEnv],
      rfl, by simp +decide [sev, Env.get_cons, List.length_map], trivial⟩
    (PostB (ctxH C H)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu beqParams _ rfl hlk)
      (beq_spec C hok hc.beq xs ys hl pa pb H hA hB xs.length 0 s (by omega) (by omega)))
    (fun r w s3 H3 hp3 hw => ?_)
  subst hw
  exact specR_returnI _ _ (by simp [Env.get]) (fun t ht => ⟨H3, hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`keyEq`**: the probe key `(c, us, ds)` equal to the key at `q`. -/
theorem ke_spec (C : Ctx) (hok : CtxOK C) (hc : KMCodes C) (k : NestKey) (c : NIdx) (us : LsIdx) (ds : List EIdx)
    (q pd : Nat) (H : List (BitVec 64)) (hk : NKRep C H q k) (hD : BlkAt H pd (ds.map Enc.idxW)) (s : AState) :
    SpecR (σ := σ) (Pre (ctxH C H) s (keParams.zip [cellA C q, Enc.idxW c, Enc.idxW us, cellA C pd])) keBody s
      (pure ((⟨c, us, ds⟩ : NestKey) == k)) (PostB (ctxH C H)) := by
  refine specR_prologue (postB_locals _) (ke_none _ _) ?_
  obtain ⟨h0, h1, od, h2, hb⟩ := hk
  refine UD.specR_heapLoadI' (C := ctxH C H) keX (vv keA) q _ h0 (by decide)
    (by simp +decide [sev, Env.get, keParams, ctxEnv]; rfl) ?_
  have hbeq : ((⟨c, us, ds⟩ : NestKey) == k) = (decide (c = k.cname) && decide (us = k.lvls) && decide (ds = k.ds)) := by
    cases k
    show instBEqNestKey.beq _ _ = _
    unfold instBEqNestKey.beq
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  rw [hbeq]
  by_cases e1 : c = k.cname
  swap
  · have hw : Enc.idxW k.cname ≠ Enc.idxW c := fun e => e1 (Enc.idxW_inj e).symm
    refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get_cons, Env.get, keParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        exact hw) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [e1, decide_false, Bool.false_and]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, keParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e1])
    (fun h => absurd rfl h) (fun _ => ?_)
  refine UD.specR_heapLoadI' (C := ctxH C H) keX _ (q + 1) _ h1 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, keParams, ctxEnv]; exact cellA_add8 C q) ?_
  by_cases e2 : us = k.lvls
  swap
  · have hw : Enc.idxW k.lvls ≠ Enc.idxW us := fun e => e2 (Enc.idxW_inj e).symm
    refine specR_ifI _ 1 (by
        simp +decide [sev, Env.get_cons, Env.get, keParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
        exact hw) (fun _ => ?_) (fun h => absurd h (by decide))
    simp only [e1, e2, decide_true, decide_false, Bool.true_and, Bool.false_and]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, Env.get, keParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e2])
    (fun h => absurd rfl h) (fun _ => ?_)
  simp only [e1, e2, decide_true, Bool.true_and]
  refine UD.specR_heapLoadI' (C := ctxH C H) keQd _ (q + 2) _ h2 (by decide)
    (by simp +decide [sev, Env.get_cons, Env.get, keParams, ctxEnv]; exact cellA_add_ofNat C q 2) ?_
  have hsym : decide (ds = k.ds) = decide (k.ds = ds) := by
    by_cases h : ds = k.ds <;> simp [h, eq_comm]
  rw [hsym]
  refine specR_congr (m' := pure (decide (k.ds = ds)) >>= fun r => pure r) (by simp) ?_
  refine specR_callNIH (C := ctxH C H) keR fHBlkEq bqParams [vv keQd, vv keD] bqBody [cellA C od, cellA C pd]
    (by decide) rfl (by decide) hc.bq
    ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, keParams, ctxEnv], trivial⟩
    (PostB (ctxH C H)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu bqParams _ rfl hlk)
      (bq_spec C hok hc k.ds ds od pd H hb hD s))
    (fun r w s3 H3 hp3 hw => ?_)
  subst hw
  exact specR_returnI _ _ (by simp [Env.get]) (fun t ht => ⟨H3, hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`keyMem`** from position `i`: the probe key among the keys. -/
theorem km_spec (C : Ctx) (hok : CtxOK C) (hc : KMCodes C) (keys : List NestKey) (c : NIdx) (us : LsIdx)
    (ds : List EIdx) (pk pd : Nat) (H0 : List (BitVec 64)) (hK : PRep C H0 pk (NKRep C) keys)
    (hD : BlkAt H0 pd (ds.map Enc.idxW)) :
    ∀ f i (H : List (BitVec 64)) (s : AState), keys.length - i = f → i ≤ keys.length → H0 <+: H →
      SpecR (σ := σ) (Pre (ctxH C H) s (kmParams.zip [cellA C pk, BitVec.ofNat 64 i, BitVec.ofNat 64 keys.length,
        Enc.idxW c, Enc.idxW us, cellA C pd])) kmBody s (pure ((keys.drop i).contains ⟨c, us, ds⟩))
        (PostB (ctxH C H)) := by
  intro f
  induction f with
  | zero =>
    intro i H s hf hi h0
    have hin : i = keys.length := by omega
    subst hin
    refine specR_prologue (postB_locals _) (km_none _ _) ?_
    obtain ⟨os, hol, hob, -⟩ := pRep_mono h0 (fun _ _ h => nkRep_mono h0 h) hK
    have hal := blkAt_len_le hob
    simp only [List.length_map] at hal
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hlw := nd_lt_iff keys.length keys.length (by omega) (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, kmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw])
      (fun h => absurd rfl h) (fun _ => ?_)
    rw [List.drop_length]
    exact specR_returnI _ 0 rfl (fun t ht => ⟨H, List.prefix_refl _, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ f ih =>
    intro i H s hf hi h0
    have hin : i < keys.length := by omega
    refine specR_prologue (postB_locals _) (km_none _ _) ?_
    obtain ⟨os, hol, hob, hor⟩ := pRep_mono h0 (fun _ _ h => nkRep_mono h0 h) hK
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hal := blkAt_len_le hob
    simp only [List.length_map] at hal
    have hlw := nd_lt_iff i keys.length (by omega) (by omega)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, kmParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hlw.mpr hin])
      (fun _ => ?_) (fun h => absurd h (by decide))
    have hx := hob.2 i (by simp; omega)
    simp only [List.getElem_map] at hx
    refine UD.specR_heapLoadI' (C := ctxH C H) kmQ _ (pk + 1 + i) _ hx (by decide)
      (by simp +decide [sev, Env.get, kmParams, ctxEnv]; exact cellA_mulIdx C pk i (by omega)) ?_
    rw [List.drop_eq_getElem_cons hin, List.contains_cons]
    refine specR_congr (m' := pure ((⟨c, us, ds⟩ : NestKey) == keys[i]) >>= fun e =>
      pure (e || (keys.drop (i + 1)).contains ⟨c, us, ds⟩)) (by simp) ?_
    refine specR_callNIH (C := ctxH C H) kmE fKeyEq keParams [vv kmQ, vv kmC, vv kmU, vv kmD] keBody
      [cellA C os[i], Enc.idxW c, Enc.idxW us, cellA C pd] (by decide) rfl (by decide) hc.ke
      ⟨by simp +decide [sev, Env.get_cons], by simp +decide [sev, Env.get_cons, Env.get, kmParams, ctxEnv],
        by simp +decide [sev, Env.get_cons, Env.get, kmParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, kmParams, ctxEnv],
        trivial⟩
      (PostB (ctxH C H)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu keParams _ rfl hlk)
        (ke_spec C hok hc keys[i] c us ds os[i] pd H (hor i hin (by omega)) (blkAt_mono hD h0) s))
      (fun e w s1 H1 hp1 hw => ?_)
    subst hw
    have hp1' : H <+: H1 := hp1
    cases e
    · refine specR_ifI _ 0 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun h => absurd rfl h) (fun _ => ?_)
      simp only [Bool.false_or]
      refine specR_congr (m' := pure ((keys.drop (i + 1)).contains ⟨c, us, ds⟩) >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H1) kmR fKeyMem kmParams
        [vv kmK, .op .add [vv kmI, .const 1], vv kmN, vv kmC, vv kmU, vv kmD] kmBody
        [cellA C pk, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 keys.length, Enc.idxW c, Enc.idxW us, cellA C pd]
        (by decide) rfl (by decide) hc.km
        ⟨by simp +decide [sev, Env.get_cons, Env.get, kmParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, kmParams, ctxEnv]; exact word_add1_eq i,
          by simp +decide [sev, Env.get_cons, Env.get, kmParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, kmParams, ctxEnv],
          by simp +decide [sev, Env.get_cons, Env.get, kmParams, ctxEnv], by simp +decide [sev, Env.get_cons, Env.get, kmParams, ctxEnv],
          trivial⟩
        (PostB (ctxH C H1)) (fun r w _ _ => w = boolW r) (fun r w s' st ⟨H', hp', hw, hsr⟩ => ⟨H', hp', hw, hsr⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu kmParams _ rfl hlk)
          (ih (i + 1) H1 s1 (by omega) (by omega) (h0.trans hp1')))
        (fun r w s3 H3 hp3 hw => ?_)
      subst hw
      exact specR_returnI _ _ (by simp [Env.get]) (fun t ht => ⟨H3, hp1'.trans hp3, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · refine specR_ifI _ 1 (by simp +decide [sev, Env.get_cons, boolW, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      simp only [Bool.true_or]
      exact specR_returnI _ 1 rfl (fun t ht => ⟨H1, hp1', rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

end ConPanqueque.T.Ind
