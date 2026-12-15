import ConPanqueque.T.Core.HMemo
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Word-valued memo lists and hashed memos

`memoLookup`, `hmemoLookup` and `hmemoInsert` never read the stored value: they return it plus one (`0` is
absent).  The specs of `MemoList.lean`/`HMemo.lean` fix the value to `boolW v`; these restate them for a word
value `v` with `v + 1 ≠ 0`, over the same code.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

/-- A heap list of memo nodes, newest first. -/
def MNodesW (C : Ctx) (H : List (BitVec 64)) : BitVec 64 → List ((BitVec 64 × BitVec 64) × BitVec 64) → Prop
  | p, [] => p = 0
  | p, ((a, b), v) :: xs => ∃ o nx, p = cellA C o ∧ o < C.HN ∧ H[o]? = some a ∧ H[o + 1]? = some b ∧
      H[o + 2]? = some (v) ∧ H[o + 3]? = some nx ∧ MNodesW C H nx xs

theorem mnodes_monoW {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ (p : BitVec 64) (xs : List ((BitVec 64 × BitVec 64) × BitVec 64)), MNodesW C H p xs → MNodesW C H' p xs
  | _, [], h => h
  | p, ((a, b), v) :: xs, ⟨o, nx, h1, h0, h2, h3, h4, h5, h6⟩ =>
    ⟨o, nx, h1, h0, pfx_get hp h2, pfx_get hp h3, pfx_get hp h4, pfx_get hp h5, mnodes_monoW hp nx xs h6⟩

theorem mnodes_HW {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × BitVec 64)}, MNodesW (ctxH C H') H p xs → MNodesW C H p xs
  | _, [], h => h
  | _, ((_, _), _) :: xs, ⟨o, nx, h1, h0, h2, h3, h4, h5, h6⟩ => ⟨o, nx, h1, h0, h2, h3, h4, h5, mnodes_HW h6⟩


theorem mnodes_toHW {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × BitVec 64)}, MNodesW C H p xs → MNodesW (ctxH C H') H p xs
  | _, [], h => h
  | _, ((_, _), _) :: _, ⟨o, nx, h1, h0, h2, h3, h4, h5, h6⟩ => ⟨o, nx, h1, h0, h2, h3, h4, h5, mnodes_toHW h6⟩

section
variable {σ : Type}

/-- A word answer, nothing else changes. -/
def PostWVW (C : Ctx) (s : AState) (o : Option (BitVec 64)) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ w = optWG id o ∧ SR C s st

theorem postWV_localsW (C : Ctx) (s : AState) : ∀ (a : Option (BitVec 64)) w s' (st : PState σ)
    (L : HolFiniteMapExact MlS (ValueHOL 64)), PostWVW C s a w s' st → PostWVW C s a w s' { st with locals := L } :=
  fun _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, sr_of_eq h3 rfl rfl rfl rfl⟩

theorem ml_specW (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fMl = some (mlParams.map (fun p => (p, ShapeHOL.one)), mlBody, .one)) (a b : BitVec 64) :
    ∀ (xs : List ((BitVec 64 × BitVec 64) × BitVec 64)) (p : BitVec 64) (H : List (BitVec 64)) (s : AState),
      MNodesW C H p xs →
      SpecR (σ := σ) (Pre (ctxH C H) s (mlParams.zip [p, a, b])) mlBody s (pure (xs.lookup (a, b)))
        (PostWVW (ctxH C H) s) := by
  intro xs
  induction xs with
  | nil =>
    intro p H s hm
    have hp0 : p = 0 := hm
    subst hp0
    refine specR_prologue (postWV_localsW _ _) (ml_none _ _) ?_
    unfold mlCore
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, mlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | cons x xs ih =>
    obtain ⟨⟨a', b'⟩, v⟩ := x
    intro p H s hm
    obtain ⟨o, nx, hpo, hoN, h0, h1, h2, h3, hrest⟩ := hm
    subst hpo
    have hne := ExSP.cellA_ne0 C hok o hoN
    refine specR_prologue (postWV_localsW _ _) (ml_none _ _) ?_
    unfold mlCore
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, mlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) mlX (vv mlP) o a' h0 (by decide)
      (by simp +decide [Env.get, mlParams, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) mlY (.op .add [vv mlP, .const 8]) (o + 1) b' h1 (by decide)
      (by simp +decide [sev, Env.get, mlParams, ctxEnv]; exact cellA_add8 C o) ?_
    have hmiss : SpecR (σ := σ) (Inv (ctxH C H) s ((mlY, b') :: (mlX, a') :: (ctxEnv (ctxH C H) ++
        mlParams.zip [cellA C o, a, b])) [] (ctxLocals ++ mlLocals)) mlMiss s (pure (xs.lookup (a, b)))
        (PostWVW (ctxH C H) s) := by
      unfold mlMiss
      refine UD.specR_heapLoadI' (C := ctxH C H) mlX (.op .add [vv mlP, .const 24]) (o + 3) nx h3 (by decide)
        (by simp +decide [sev, Env.get, mlParams, ctxEnv]; exact (show _ = cellA C (o + 3) by simpa using ExPre.cellA_off C o 3)) ?_
      refine specR_congr (m' := (pure (xs.lookup (a, b)) : AM (Option (BitVec 64))) >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H) mlR fMl mlParams [vv mlX, vv mlA, vv mlB] mlBody [nx, a, b]
        (by decide) rfl (by decide) hc
        ⟨by simp +decide [Env.get], by simp +decide [Env.get, mlParams, ctxEnv], by simp +decide [Env.get, mlParams, ctxEnv],
          trivial⟩
        (PostWVW (ctxH C H) s) (fun r w s' H' => w = optWG id r ∧ s' = s ∧ H' = H)
        (fun r w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, h1, rfl⟩, by subst h1; exact h3⟩)
        (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu mlParams _ rfl hlk) (ih nx H s hrest))
        (fun r w s' H' _ ⟨hw, hs', hH'⟩ => ?_)
      subst hw hs' hH'
      exact specR_returnI _ (optWG id r) (by simp) (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    by_cases hab : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := hab
      have hl : (((a', b'), v) :: xs).lookup (a', b') = some v := by simp [List.lookup]
      rw [hl]
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, mlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, mlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine UD.specR_heapLoadI' (C := ctxH C H) mlR (.op .add [vv mlP, .const 16]) (o + 2) (v) h2 (by decide)
        (by simp +decide [sev, Env.get, mlParams, ctxEnv]; exact (show _ = cellA C (o + 2) by simpa using ExPre.cellA_off C o 2)) ?_
      exact specR_returnI _ (v + 1) (by simp +decide [sev, Env.get])
        (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · have hl : (((a', b'), v) :: xs).lookup (a, b) = xs.lookup (a, b) := by
        simp only [List.lookup]
        split
        · rename_i e; simp only [Prod.mk.injEq, beq_iff_eq] at e
          exact absurd ⟨e.1.symm, e.2.symm⟩ hab
        · rfl
      rw [hl]
      by_cases ha : a' = a
      · subst ha
        have hb : b' ≠ b := fun e => hab ⟨rfl, e⟩
        refine specR_ifI _ 1 (by simp +decide [sev, Env.get, mlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
          (fun _ => ?_) (fun h => absurd h (by decide))
        exact specR_ifI _ 0 (by simp +decide [sev, Env.get, mlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hb])
          (fun h => absurd rfl h) (fun _ => hmiss)
      · exact specR_ifI _ 0 (by simp +decide [sev, Env.get, mlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, ha])
          (fun h => absurd rfl h) (fun _ => hmiss)

end

/-- The memo after an insert. -/
def hmUpdW (f : BitVec 64 × BitVec 64 → Option (BitVec 64)) (k : BitVec 64 × BitVec 64) (v : BitVec 64) :
    BitVec 64 × BitVec 64 → Option (BitVec 64) :=
  fun k' => if k' = k then some v else f k'

/-! ## Chains with a footprint -/

/-- A memo list whose nodes all lie in `[lo, hi)`. -/
def MNodesRW (lo hi : Nat) (C : Ctx) (H : List (BitVec 64)) :
    BitVec 64 → List ((BitVec 64 × BitVec 64) × BitVec 64) → Prop
  | p, [] => p = 0
  | p, ((a, b), v) :: xs => ∃ o nx, p = cellA C o ∧ lo ≤ o ∧ o + 4 ≤ hi ∧ o < C.HN ∧ H[o]? = some a ∧
      H[o + 1]? = some b ∧ H[o + 2]? = some (v) ∧ H[o + 3]? = some nx ∧ MNodesRW lo hi C H nx xs

theorem mnodesR_mnodesW {lo hi : Nat} {C : Ctx} {H : List (BitVec 64)} :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × BitVec 64)}, MNodesRW lo hi C H p xs → MNodesW C H p xs
  | _, [], h => h
  | _, ((_, _), _) :: _, ⟨o, nx, h1, _, _, h0, h2, h3, h4, h5, h6⟩ => ⟨o, nx, h1, h0, h2, h3, h4, h5, mnodesR_mnodesW h6⟩

theorem mnodesR_agreeW {lo hi : Nat} {C : Ctx} {H H' : List (BitVec 64)}
    (ha : ∀ j, lo ≤ j → j < hi → H'[j]? = H[j]?) :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × BitVec 64)}, MNodesRW lo hi C H p xs → MNodesRW lo hi C H' p xs
  | _, [], h => h
  | _, ((_, _), _) :: _, ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, h6⟩ =>
    ⟨o, nx, h1, hl, hh, h0, by rw [ha o hl (by omega)]; exact h2, by rw [ha (o + 1) (by omega) (by omega)]; exact h3,
      by rw [ha (o + 2) (by omega) (by omega)]; exact h4, by rw [ha (o + 3) (by omega) (by omega)]; exact h5,
      mnodesR_agreeW ha h6⟩

theorem mnodesR_hiW {lo hi hi' : Nat} {C : Ctx} {H : List (BitVec 64)} (hh : hi ≤ hi') :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × BitVec 64)}, MNodesRW lo hi C H p xs → MNodesRW lo hi' C H p xs
  | _, [], h => h
  | _, ((_, _), _) :: _, ⟨o, nx, h1, hl, hh', h0, h2, h3, h4, h5, h6⟩ =>
    ⟨o, nx, h1, hl, by omega, h0, h2, h3, h4, h5, mnodesR_hiW hh h6⟩

theorem mnodesR_HW {lo hi : Nat} {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × BitVec 64)}, MNodesRW lo hi (ctxH C H') H p xs →
      MNodesRW lo hi C H p xs
  | _, [], h => h
  | _, ((_, _), _) :: _, ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, h6⟩ => ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, mnodesR_HW h6⟩

/-! ## Layers -/

/-- `n` layers at `p`, every cell in `[L, U)`, representing the lookup function `f`. -/
def HLayW (L : Nat) (C : Ctx) (H : List (BitVec 64)) :
    Nat → Nat → BitVec 64 → (BitVec 64 × BitVec 64 → Option (BitVec 64)) → Prop
  | 0, _, p, f => p = 0 ∧ ∀ k, f k = none
  | n + 1, U, p, f => ∃ o m q g, p = cellA C o ∧ L ≤ o ∧ o + 4 + m.toNat ≤ U ∧ m.toNat < 2 ^ 40 ∧
      (∃ c, H[o]? = some c) ∧ H[o + 1]? = some m ∧ H[o + 2]? = some q ∧ HLayW L C H n o q g ∧
      ∀ i, i ≤ m.toNat → ∃ hd xs, H[o + 3 + i]? = some hd ∧ MNodesRW (o + 4 + m.toNat) U C H hd xs ∧
        ∀ a b, hmBkt m a b = i → f (a, b) = (xs.lookup (a, b)).or (g (a, b))

theorem hlay_UW {L : Nat} {C : Ctx} {H : List (BitVec 64)} :
    ∀ {n U U' : Nat} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option (BitVec 64)}, U ≤ U' →
      HLayW L C H n U p f → HLayW L C H n U' p f
  | 0, _, _, _, _, _, h => h
  | _ + 1, _, _, _, _, hU, ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨o, m, q, g, h1, h2, by omega, h4, h5, h6, h7, h8, fun i hi =>
      let ⟨hd, xs, e1, e2, e3⟩ := h9 i hi; ⟨hd, xs, e1, mnodesR_hiW hU e2, e3⟩⟩

theorem hlay_agreeW {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {n U : Nat} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option (BitVec 64)},
      (∀ j, L ≤ j → j < U → H'[j]? = H[j]?) → HLayW L C H n U p f → HLayW L C H' n U p f
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, ha, ⟨o, m, q, g, h1, h2, h3, h4, ⟨c, hc⟩, h6, h7, h8, h9⟩ =>
    ⟨o, m, q, g, h1, h2, h3, h4, ⟨c, by rw [ha o h2 (by omega)]; exact hc⟩,
      by rw [ha (o + 1) (by omega) (by omega)]; exact h6, by rw [ha (o + 2) (by omega) (by omega)]; exact h7,
      hlay_agreeW (fun j hj1 hj2 => ha j hj1 (by omega)) h8, fun i hi =>
      let ⟨hd, xs, e1, e2, e3⟩ := h9 i hi
      ⟨hd, xs, by rw [ha (o + 3 + i) (by omega) (by omega)]; exact e1,
        mnodesR_agreeW (fun j hj1 hj2 => ha j (by omega) hj2) e2, e3⟩⟩

theorem hlay_HW {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {n U : Nat} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option (BitVec 64)}, HLayW L (ctxH C H') H n U p f →
      HLayW L C H n U p f
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, hlay_HW h8, fun i hi =>
      let ⟨hd, xs, e1, e2, e3⟩ := h9 i hi; ⟨hd, xs, e1, mnodesR_HW e2, e3⟩⟩

theorem hlay_toHW {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {n U : Nat} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option (BitVec 64)}, HLayW L C H n U p f →
      HLayW L (ctxH C H') H n U p f
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, hlay_toHW h8, fun i hi =>
      let ⟨hd, xs, e1, e2, e3⟩ := h9 i hi
      ⟨hd, xs, e1, mnodesR_toHW' e2, e3⟩⟩
where
  mnodesR_toHW' {lo hi : Nat} : ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × BitVec 64)},
      MNodesRW lo hi C H p xs → MNodesRW lo hi (ctxH C H') H p xs
    | _, [], h => h
    | _, ((_, _), _) :: _, ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, h6⟩ =>
      ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, mnodesR_toHW' h6⟩

/-- A hashed memo at `p` above `L`, representing `f`, in the image `H`. -/
def HMW (L : Nat) (C : Ctx) (H : List (BitVec 64)) (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option (BitVec 64)) : Prop :=
  ∃ n, HLayW L C H n H.length p f

theorem hm_emptyW (L : Nat) (C : Ctx) (H : List (BitVec 64)) : HMW L C H 0 (fun _ => none) :=
  ⟨0, rfl, fun _ => rfl⟩

theorem hm_monoW {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {p : BitVec 64}
    {f : BitVec 64 × BitVec 64 → Option (BitVec 64)} (h : HMW L C H p f) : HMW L C H' p f := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, hlay_UW hp.length_le (hlay_agreeW (fun j _ hj => ?_) h)⟩
  obtain ⟨r, rfl⟩ := hp
  exact List.getElem?_append_left hj

theorem hm_HW {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option (BitVec 64)}
    (h : HMW L (ctxH C H') H p f) : HMW L C H p f :=
  let ⟨n, h⟩ := h; ⟨n, hlay_HW h⟩

theorem hm_toHW {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option (BitVec 64)}
    (h : HMW L C H p f) : HMW L (ctxH C H') H p f :=
  let ⟨n, h⟩ := h; ⟨n, hlay_toHW h⟩


section
variable {σ : Type}

theorem lookup_or_someW {xs : List ((BitVec 64 × BitVec 64) × BitVec 64)} {k : BitVec 64 × BitVec 64} {v : BitVec 64}
    (h : xs.lookup k = some v) (g : Option (BitVec 64)) : (xs.lookup k).or g = some v := by rw [h]; rfl

/-- **`hmemoLookup`**: the memo's lookup as `optWG id`, nothing else changes. -/
theorem hml_specW (C : Ctx) (hok : CtxOK C)
    (hcl : C.code.lookup fMl = some (mlParams.map (fun p => (p, ShapeHOL.one)), mlBody, .one))
    (hc : C.code.lookup fHml = some (hmlParams.map (fun p => (p, ShapeHOL.one)), hmlBody, .one)) (L : Nat)
    (a b : BitVec 64) :
    ∀ (n U : Nat) (H : List (BitVec 64)) (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option (BitVec 64)) (s : AState),
      (∀ v, f (a, b) = some v → v + 1 ≠ 0) → HLayW L C H n U p f → U ≤ H.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (hmlParams.zip [p, a, b])) hmlBody s (pure (f (a, b)))
        (PostWVW (ctxH C H) s) := by
  intro n
  induction n with
  | zero =>
    intro U H p f s _ hl _
    obtain ⟨hp0, hf⟩ := hl
    subst hp0
    rw [hf]
    refine specR_prologue (postWV_localsW _ _) (hml_none _ _) ?_
    unfold hmlCore
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, hmlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro U H p f s hv hl hU
    obtain ⟨o, m, q, g, hpo, hLo, hoU, hm40, _, hm, hq, hold, hbk⟩ := hl
    subst hpo
    refine specR_prologue (postWV_localsW _ _) (hml_none _ _) ?_
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlay := hok.heapLay
    have hne := ExSP.cellA_ne0 C hok o (by omega)
    unfold hmlCore
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, hmlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) hmM (.op .add [vv hmP, .const 8]) (o + 1) m hm (by decide)
      (by simp +decide [sev, Env.get, hmlParams, ctxEnv]; exact cellA_add8 C o) ?_
    refine specR_assignI hmI (.op .and [hashE (vv hmA) (vv hmB), vv hmM]) (hmHash a b &&& m) (by decide)
      (by
        have e := sev_hashE (Γ := (hmM, m) :: (ctxEnv (ctxH C H) ++ hmlParams.zip [cellA C o, a, b]))
          (ea := vv hmA) (eb := vv hmB) (a := a) (b := b) (by simp +decide [sev, Env.get, hmlParams, ctxEnv])
          (by simp +decide [sev, Env.get, hmlParams, ctxEnv])
        simp only [sev, e]; simp +decide [Env.get]) ?_
    obtain ⟨hd, xs, hhd, hxs, hfx⟩ := hbk (hmBkt m a b) (hmBkt_le m a b)
    have hbl := hmBkt_le m a b
    refine UD.specR_heapLoadI' (C := ctxH C H) hmD (bktE (vv hmP)) (o + 3 + hmBkt m a b) hd hhd (by decide)
      (by
        simp +decide [bktE, sev, Env.get, hmlParams, ctxEnv]
        exact bkt_addr' C o (hmHash a b &&& m) (by unfold hmBkt at hbl; omega)) ?_
    have hfab := hfx a b rfl
    refine specR_callPure (C := ctxH C H) hmR fMl mlParams [vv hmD, vv hmA, vv hmB] mlBody
      [hd, a, b] (xs.lookup (a, b)) (by decide) rfl (by decide) hcl
      ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, hmlParams, ctxEnv],
        by simp +decide [sev, Env.get, hmlParams, ctxEnv], trivial⟩
      (PostWVW (ctxH C H) s) (fun r w s' H' => w = optWG id r ∧ H' = H)
      (fun r w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, rfl⟩, by subst h1; exact h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu mlParams _ rfl hlk)
        (ml_specW C hok hcl a b xs hd H s (mnodes_toHW (mnodesR_mnodesW hxs))))
      (fun w H' _ ⟨hw, hH'⟩ => ?_)
    subst hw; rw [hH']
    cases hlk : xs.lookup (a, b) with
    | some v =>
      rw [hfab, lookup_or_someW hlk]
      refine specR_ifI (vv hmR) (v + 1) (by simp [sev, Env.get, optWG, hlk]) (fun _ => ?_)
        (fun e => absurd e (hv v (by rw [hfab, lookup_or_someW hlk])))
      exact specR_returnI _ (v + 1) (by simp [sev, Env.get, optWG, hlk])
        (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | none =>
      have hfg : f (a, b) = g (a, b) := by rw [hfab, hlk]; rfl
      rw [hfg]
      refine specR_ifI (vv hmR) 0 (by simp [sev, Env.get, optWG, hlk]) (fun h => absurd rfl h) (fun _ => ?_)
      refine UD.specR_heapLoadI' (C := ctxH C H) hmQ (.op .add [vv hmP, .const 16]) (o + 2) q hq (by decide)
        (by simp +decide [sev, Env.get, hmlParams, ctxEnv]
            exact (show _ = cellA C (o + 2) by simpa using ExPre.cellA_off C o 2)) ?_
      refine specR_congr (m' := (pure (g (a, b)) : AM (Option (BitVec 64))) >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H) hmR fHml hmlParams [vv hmQ, vv hmA, vv hmB] hmlBody [q, a, b]
        (by decide) rfl (by decide) hc
        ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, hmlParams, ctxEnv],
          by simp +decide [sev, Env.get, hmlParams, ctxEnv], trivial⟩
        (PostWVW (ctxH C H) s) (fun r w s' H' => w = optWG id r ∧ s' = s ∧ H' = H)
        (fun r w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, h1, rfl⟩, by subst h1; exact h3⟩)
        (fun u hu _ hlk' => Knot.specR_of_pre u (pre_of_lookups hu hmlParams _ rfl hlk')
          (ih o H q g s (fun v e => hv v (by rw [hfg]; exact e)) hold (by omega)))
        (fun r w s' H' _ ⟨hw, hs', hH'⟩ => ?_)
      subst hw hs' hH'
      exact specR_returnI _ (optWG id r) (by simp [sev, Env.get]) (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`hmemoLookup`** at a hashed memo. -/
theorem hml_specMW (C : Ctx) (hok : CtxOK C)
    (hcl : C.code.lookup fMl = some (mlParams.map (fun p => (p, ShapeHOL.one)), mlBody, .one))
    (hc : C.code.lookup fHml = some (hmlParams.map (fun p => (p, ShapeHOL.one)), hmlBody, .one)) (L : Nat)
    (a b : BitVec 64) (H : List (BitVec 64)) (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option (BitVec 64)) (s : AState)
    (hm : HMW L C H p f) (hv : ∀ v, f (a, b) = some v → v + 1 ≠ 0) :
    SpecR (σ := σ) (Pre (ctxH C H) s (hmlParams.zip [p, a, b])) hmlBody s (pure (f (a, b))) (PostWVW (ctxH C H) s) :=
  let ⟨n, h⟩ := hm; hml_specW C hok hcl hc L a b n H.length H p f s hv h (Nat.le_refl _)

end


section
variable {σ : Type}

/-- The insert's answer: the new memo pointer; the image only grew, and changed no cell below `L`. -/
def PostHIW (C : Ctx) (L : Nat) (H0 : List (BitVec 64)) (s : AState) (f : BitVec 64 × BitVec 64 → Option (BitVec 64))
    (k : BitVec 64 × BitVec 64) (v : BitVec 64) (_ : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ ∃ H', H0.length ≤ H'.length ∧ (∀ j, j < L → H'[j]? = H0[j]?) ∧ HMW L C H' w (hmUpdW f k v) ∧
    SR (ctxH C H') s st

theorem postHI_localsW (C : Ctx) (L : Nat) (H0 : List (BitVec 64)) (s : AState) (f : BitVec 64 × BitVec 64 → Option (BitVec 64))
    (k : BitVec 64 × BitVec 64) (v : BitVec 64) : ∀ a w s' (st : PState σ) (Lc : HolFiniteMapExact MlS (ValueHOL 64)),
    PostHIW C L H0 s f k v a w s' st → PostHIW C L H0 s f k v a w s' { st with locals := Lc } :=
  fun _ _ _ _ _ ⟨h1, H', h2, h3, h4, h5⟩ => ⟨h1, H', h2, h3, h4, sr_of_eq h5 rfl rfl rfl rfl⟩

theorem hmUpd_bucketW {f g : BitVec 64 × BitVec 64 → Option (BitVec 64)} {xs : List ((BitVec 64 × BitVec 64) × BitVec 64)}
    (a b a' b' : BitVec 64) (v : BitVec 64) (hf : f (a', b') = (xs.lookup (a', b')).or (g (a', b'))) :
    hmUpdW f (a, b) v (a', b') = ((((a, b), v) :: xs).lookup (a', b')).or (g (a', b')) := by
  unfold hmUpdW
  by_cases e : (a', b') = (a, b)
  · rw [ite_eq_left e]; simp [List.lookup, e]
  · rw [ite_eq_right e, hf]
    have : ((a', b') == (a, b)) = false := by simpa using e
    simp only [List.lookup, this]

/-- Insert into the newest layer: one node, the bucket head and the count written in place. -/
theorem specR_putIW {C : Ctx} (hok : CtxOK C) {H0 H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} (L n : Nat) (p a b : BitVec 64) (v : BitVec 64) (f : BitVec 64 × BitVec 64 → Option (BitVec 64))
    (hD : hmM ∈ D ∧ hmI ∈ D ∧ hmD ∈ D ∧ hmN ∈ D ∧ hmC ∈ D)
    (hO : Γ.get hmO = some p) (hA : Γ.get hmA = some a) (hB : Γ.get hmB = some b) (hV : Γ.get hmV = some (v))
    (hl : HLayW L C H (n + 1) H.length p f) (h0len : H0.length ≤ H.length) (h0a : ∀ j, j < L → H[j]? = H0[j]?) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (putP C (.return (vv hmO))) s (pure ()) (PostHIW C L H0 s f (a, b) v) := by
  obtain ⟨o, m, q, g, hpo, hLo, hoU, hm40, ⟨c, hc⟩, hm, hq, hold, hbk⟩ := hl
  subst hpo
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : H.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  unfold putP
  refine UD.specR_heapLoadI' (C := ctxH C H) hmM (.op .add [vv hmO, .const 8]) (o + 1) m hm hD.1
    (by simp +decide [sev, Env.get, hO]; exact cellA_add8 C o) ?_
  refine specR_assignI hmI (.op .and [hashE (vv hmA) (vv hmB), vv hmM]) (hmHash a b &&& m) hD.2.1
    (by
      have e := sev_hashE (Γ := (hmM, m) :: Γ) (ea := vv hmA) (eb := vv hmB) (a := a) (b := b)
        (by simp +decide [sev, Env.get, hA]) (by simp +decide [sev, Env.get, hB])
      simp only [sev, e]; simp +decide [Env.get]) ?_
  obtain ⟨hd, xs, hhd, hxs, hfx⟩ := hbk (hmBkt m a b) (hmBkt_le m a b)
  have hbl := hmBkt_le m a b
  have hbkt : hmBkt m a b = (hmHash a b &&& m).toNat := rfl
  refine UD.specR_heapLoadI' (C := ctxH C H) hmD (bktE (vv hmO)) (o + 3 + hmBkt m a b) hd hhd hD.2.2.1
    (by
      simp +decide [bktE, sev, Env.get, hO]
      exact bkt_addr' C o (hmHash a b &&& m) (by rw [← hbkt]; omega)) ?_
  refine specR_allocI (C := ctxH C H) hmN (.const 32) 4 (by omega) hD.2.2.2.1 (fun _ => rfl)
    (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : H <+: H1 := hp1
  have hroom' : H1.length + 4 ≤ C.HN := hroom
  have hL1 := hp1'.length_le
  change SpecR (Inv (ctxH C (H1 ++ ws)) s ((hmN, cellA C H1.length) :: _) _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (vv hmN) (vv hmA) H1.length (by show _ < (H1 ++ ws).length; simp; omega) a
    (by simp <;> rfl) (by simp +decide [sev, Env.get, hA]) ?_
  change SpecR (Inv (ctxH C ((H1 ++ ws).set H1.length a)) _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv hmN, .const 8]) (vv hmB) (H1.length + 1)
    (by show _ < ((H1 ++ ws).set _ _).length; simp; omega) b (by simp +decide [sev, Env.get]; exact cellA_add8 C _)
    (by simp +decide [sev, Env.get, hB]) ?_
  change SpecR (Inv (ctxH C (((H1 ++ ws).set H1.length a).set (H1.length + 1) b)) _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv hmN, .const 16]) (vv hmV) (H1.length + 2)
    (by show _ < (((H1 ++ ws).set _ _).set _ _).length; simp; omega) (v)
    (by simp +decide [sev, Env.get]; show cellA C H1.length + _ = cellA C (H1.length + 2); simpa using ExPre.cellA_off C H1.length 2)
    (by simp +decide [sev, Env.get, hV]) ?_
  change SpecR (Inv (ctxH C ((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)))
    _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv hmN, .const 24]) (vv hmD) (H1.length + 3)
    (by show _ < ((((H1 ++ ws).set _ _).set _ _).set _ _).length; simp; omega) hd
    (by simp +decide [sev, Env.get]; show cellA C H1.length + _ = cellA C (H1.length + 3); simpa using ExPre.cellA_off C H1.length 3)
    (by simp +decide [sev, Env.get]) ?_
  change SpecR (Inv (ctxH C (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
    (H1.length + 3) hd)) s ((hmN, cellA C H1.length) :: _) _ _) _ _ _ _
  have g0 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) hd)[H1.length]? = some a := by simp [List.getElem?_set, hws]
  have g1 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) hd)[H1.length + 1]? = some b := by simp [List.getElem?_set, hws]
  have g2 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) hd)[H1.length + 2]? = some (v) := by simp [List.getElem?_set, hws]
  have g3 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) hd)[H1.length + 3]? = some hd := by simp [List.getElem?_set, hws]
  have hlen4 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) hd).length = H1.length + 4 := by simp [hws]
  have hpre : H <+: ((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) hd :=
    prefix_set_ge (prefix_set_ge (prefix_set_ge (prefix_set_ge (hp1'.trans (List.prefix_append _ _)) _
      (by omega) _) _ (by omega) _) _ (by omega) _) _ (by omega) _
  generalize ((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
    (H1.length + 3) hd = B4 at g0 g1 g2 g3 hlen4 hpre
  change SpecR (Inv (ctxH C B4) s ((hmN, cellA C H1.length) :: _) _ _) _ _ _ _
  have hj : o + 3 + hmBkt m a b < H.length := by omega
  refine specR_heapStoreI (ctxOK_H hok _) (bktE (vv hmO)) (vv hmN) (o + 3 + hmBkt m a b)
    (by show _ < B4.length; omega) (cellA C H1.length)
    (by
      simp +decide [bktE, sev, Env.get, hO]
      exact bkt_addr' C o (hmHash a b &&& m) (by rw [← hbkt]; omega))
    (by simp +decide [sev, Env.get]) ?_
  have gc : (B4.set (o + 3 + hmBkt m a b) (cellA C H1.length))[o]? = some c := by
    rw [List.getElem?_set_ne (by omega), pfx_getE hpre (by omega)]; exact hc
  refine UD.specR_heapLoadI' (C := ctxH C (B4.set (o + 3 + hmBkt m a b) (cellA C H1.length))) hmC (vv hmO) o c gc
    hD.2.2.2.2 (by simp +decide [sev, Env.get, hO]; rfl) ?_
  refine specR_heapStoreI (ctxOK_H hok _) (vv hmO) (.op .add [vv hmC, .const 1]) o
    (by show _ < (B4.set _ _).length; simp; omega) (c + 1) (by simp +decide [sev, Env.get, hO]; rfl)
    (by simp +decide [sev, Env.get]) ?_
  generalize hB6 : (B4.set (o + 3 + hmBkt m a b) (cellA C H1.length)).set o (c + 1) = B6
  have hl6 : B6.length = H1.length + 4 := by rw [← hB6]; simp [hlen4]
  have hagr : ∀ j, j < H.length → j ≠ o → j ≠ o + 3 + hmBkt m a b → B6[j]? = H[j]? := by
    intro j hj1 hj2 hj3
    rw [← hB6, List.getElem?_set_ne (Ne.symm hj2), List.getElem?_set_ne (Ne.symm hj3), pfx_getE hpre hj1]
  have hnode : ∀ k, k < 4 → B6[H1.length + k]? = B4[H1.length + k]? := by
    intro k hk
    rw [← hB6, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hlay6 : HLayW L C B6 (n + 1) B6.length (cellA C o) (hmUpdW f (a, b) v) := by
    refine ⟨o, m, q, g, rfl, hLo, by omega, hm40, ⟨c + 1, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [← hB6, List.getElem?_set_self (by simp; omega)]
    · rw [hagr (o + 1) (by omega) (by omega) (by omega)]; exact hm
    · rw [hagr (o + 2) (by omega) (by omega) (by omega)]; exact hq
    · exact hlay_agreeW (fun j hj1 hj2 => hagr j (by omega) (by omega) (by omega)) hold
    · intro i' hi'
      by_cases e : i' = hmBkt m a b
      · subst e
        refine ⟨cellA C H1.length, ((a, b), v) :: xs, ?_, ?_, fun a' b' hab => ?_⟩
        · rw [← hB6, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
        · refine ⟨H1.length, hd, rfl, by omega, by omega, by omega, ?_, ?_, ?_, ?_,
            mnodesR_hiW (by omega) (mnodesR_agreeW (fun j hj1 hj2 => hagr j hj2 (by omega) (by omega)) hxs)⟩
          · have := hnode 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; exact g0
          · rw [hnode 1 (by omega)]; exact g1
          · rw [hnode 2 (by omega)]; exact g2
          · rw [hnode 3 (by omega)]; exact g3
        · exact hmUpd_bucketW a b a' b' v (hfx a' b' hab)
      · obtain ⟨hd', xs', e1, e2, e3⟩ := hbk i' hi'
        refine ⟨hd', xs', ?_, mnodesR_hiW (by omega) (mnodesR_agreeW (fun j hj1 hj2 => hagr j hj2 (by omega) (by omega)) e2),
          fun a' b' hab => ?_⟩
        · rw [hagr (o + 3 + i') (by omega) (by omega) (by omega)]; exact e1
        · have hne : (a', b') ≠ (a, b) := by
            intro x; obtain ⟨rfl, rfl⟩ := Prod.mk.inj x; exact e hab.symm
          unfold hmUpdW; rw [ite_eq_right hne]; exact e3 a' b' hab
  exact specR_returnI _ (cellA C o) (by simp +decide [sev, Env.get, hO])
    (fun t ht => ⟨rfl, B6, by omega, fun j hj => by rw [hagr j (by omega) (by omega) (by omega)]; exact h0a j hj,
      ⟨n + 1, hlay6⟩, by rw [← hB6]; exact sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

section
variable {σ : Type}

/-- Push a fresh empty layer of mask `nm` over the stack at `q` (which represents `f`), then insert. -/
theorem specR_freshPutIW {C : Ctx} (hok : CtxOK C) {H0 H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} (L n0 : Nat) (q nm a b : BitVec 64) (v : BitVec 64) (f : BitVec 64 × BitVec 64 → Option (BitVec 64))
    (hD : hmM ∈ D ∧ hmI ∈ D ∧ hmD ∈ D ∧ hmN ∈ D ∧ hmC ∈ D ∧ hmO ∈ D ∧ hmT ∈ D ∧ hmZ ∈ D)
    (hN : Γ.get hmN = some nm) (hQ : Γ.get hmQ = some q) (hA : Γ.get hmA = some a) (hB : Γ.get hmB = some b)
    (hV : Γ.get hmV = some (v)) (hnm : nm.toNat < 2 ^ 40) (hold : HLayW L C H n0 H.length q f)
    (hLH : L ≤ H.length) (h0len : H0.length ≤ H.length) (h0a : ∀ j, j < L → H[j]? = H0[j]?) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (freshP C (putP C (.return (vv hmO)))) s (pure ())
      (PostHIW C L H0 s f (a, b) v) := by
  obtain ⟨dM, dI, dD, dN, dC, dO, dT, dZ⟩ := hD
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hHN' : H.length ≤ C.HN := hHN
  have hlay := hok.heapLay
  unfold freshP
  refine specR_fact (F := 8 * (nm.toNat + 4) < 2 ^ 64) (fun _ _ => by omega) (fun h8 => ?_)
  refine specR_allocI (C := ctxH C H) hmO (.shift .lsl (.op .add [vv hmN, .const 4]) (.const 3)) (nm.toNat + 4) h8 dO
    (fun w => by
      simp +decide only [sev, Env.get_cons, hN, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
      simp +decide [Env.get, hN]
      rw [← shl3_add4 nm hnm]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have e3 : (3 : BitVec 64).toNat = 3 := rfl
      have e4 : (4 : BitVec 64).toNat = 4 := rfl
      rw [e3, e4, Nat.mod_eq_of_lt (show nm.toNat + 4 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (show nm.toNat * 2 ^ 3 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : H <+: H1 := hp1
  have hroom' : H1.length + (nm.toNat + 4) ≤ C.HN := hroom
  have hL1 := hp1'.length_le
  change SpecR (Inv (ctxH C (H1 ++ ws)) s ((hmO, cellA C H1.length) :: _) _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (vv hmO) (.const 0) H1.length (by show _ < (H1 ++ ws).length; simp; omega) 0
    (by simp <;> rfl) rfl ?_
  change SpecR (Inv (ctxH C ((H1 ++ ws).set H1.length 0)) _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv hmO, .const 8]) (vv hmN) (H1.length + 1)
    (by show _ < ((H1 ++ ws).set _ _).length; simp; omega) nm (by simp +decide [sev, Env.get]; exact cellA_add8 C _)
    (by simp +decide [sev, Env.get, hN]) ?_
  change SpecR (Inv (ctxH C (((H1 ++ ws).set H1.length 0).set (H1.length + 1) nm)) _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv hmO, .const 16]) (vv hmQ) (H1.length + 2)
    (by show _ < (((H1 ++ ws).set _ _).set _ _).length; simp; omega) q
    (by simp +decide [sev, Env.get]; show cellA C H1.length + _ = cellA C (H1.length + 2); simpa using ExPre.cellA_off C H1.length 2)
    (by simp +decide [sev, Env.get, hQ]) ?_
  change SpecR (Inv (ctxH C ((((H1 ++ ws).set H1.length 0).set (H1.length + 1) nm).set (H1.length + 2) q)) _ _ _ _)
    _ _ _ _
  have g0 : ((((H1 ++ ws).set H1.length 0).set (H1.length + 1) nm).set (H1.length + 2) q)[H1.length]? = some 0 := by
    simp [List.getElem?_set, hws]
  have g1 : ((((H1 ++ ws).set H1.length 0).set (H1.length + 1) nm).set (H1.length + 2) q)[H1.length + 1]? = some nm := by
    simp [List.getElem?_set, hws]
  have g2 : ((((H1 ++ ws).set H1.length 0).set (H1.length + 1) nm).set (H1.length + 2) q)[H1.length + 2]? = some q := by
    simp [List.getElem?_set, hws]
  have hlen3 : ((((H1 ++ ws).set H1.length 0).set (H1.length + 1) nm).set (H1.length + 2) q).length =
      H1.length + (nm.toNat + 4) := by simp [hws]
  have hpre : H <+: (((H1 ++ ws).set H1.length 0).set (H1.length + 1) nm).set (H1.length + 2) q :=
    prefix_set_ge (prefix_set_ge (prefix_set_ge (hp1'.trans (List.prefix_append _ _)) _
      (by omega) _) _ (by omega) _) _ (by omega) _
  generalize (((H1 ++ ws).set H1.length 0).set (H1.length + 1) nm).set (H1.length + 2) q = B3 at g0 g1 g2 hlen3 hpre
  refine specR_assignI hmT (.op .add [vv hmO, .const 24]) (cellA C (H1.length + 3)) dT
    (by simp +decide [sev, Env.get]; show cellA C H1.length + _ = cellA C (H1.length + 3); simpa using ExPre.cellA_off C H1.length 3) ?_
  refine specR_assignI hmD (.op .add [vv hmN, .const 1]) (BitVec.ofNat 64 (nm.toNat + 1)) dD
    (by simp +decide [sev, Env.get, hN]; rw [← hm_ofNat_add]; simp) ?_
  refine zero_spec (ctxH C B3) (ctxOK_H hok _) s _ [] D dZ (H1.length + 3) (nm.toNat + 1)
    (by show _ ≤ B3.length; omega) (by omega) (by simp +decide [Env.get]; rfl) (by simp +decide [Env.get]) (fun Γ' hΓ' => ?_)
  change SpecR (Inv (ctxH C (zH B3 (H1.length + 3) (nm.toNat + 1))) s Γ' [] D) _ _ _ _
  have hzl := zH_length B3 (H1.length + 3) (nm.toNat + 1)
  have hzg := zH_get B3 (H1.length + 3) (nm.toNat + 1)
  have hagr : ∀ j, j < H.length → (zH B3 (H1.length + 3) (nm.toNat + 1))[j]? = H[j]? := by
    intro j hj; rw [hzg, ite_eq_right (by omega), pfx_getE hpre hj]
  refine specR_putIW hok L n0 (cellA C H1.length) a b v f ⟨dM, dI, dD, dN, dC⟩
    (by rw [hΓ' _ (by decide)]; simp +decide [Env.get]) (by rw [hΓ' _ (by decide)]; simp +decide [Env.get, hA])
    (by rw [hΓ' _ (by decide)]; simp +decide [Env.get, hB]) (by rw [hΓ' _ (by decide)]; simp +decide [Env.get, hV])
    ?_ (by omega) (fun j hj => by rw [hagr j (by omega)]; exact h0a j hj)
  refine ⟨H1.length, nm, q, f, rfl, by omega, by omega, hnm, ⟨0, ?_⟩, ?_, ?_, ?_, fun i hi => ⟨0, [], ?_, rfl, fun _ _ _ => rfl⟩⟩
  · rw [hzg, ite_eq_right (by omega)]; exact g0
  · rw [hzg, ite_eq_right (by omega)]; exact g1
  · rw [hzg, ite_eq_right (by omega)]; exact g2
  · exact hlay_UW (by omega) (hlay_agreeW (fun j _ hj => hagr j hj) hold)
  · rw [hzg, ite_eq_left (by omega)]

/-- **`hmemoInsert`**: the memo with `(a, b) ↦ v`, at the returned pointer. -/
theorem hmi_specW (C : Ctx) (hok : CtxOK C) (L : Nat) (a b : BitVec 64) (v : BitVec 64) (H : List (BitVec 64))
    (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option (BitVec 64)) (s : AState) (hm : HMW L C H p f) (hLH : L ≤ H.length) :
    SpecR (σ := σ) (Pre (ctxH C H) s (hmiParams.zip [p, a, b, v])) (hmiBody C) s (pure ())
      (PostHIW C L H s f (a, b) v) := by
  have hnone : ∀ x, x ∈ hmiLocals → (ctxEnv (ctxH C H) ++ hmiParams.zip [p, a, b, v]).get x = none :=
    Knot.params_none (ctxH C H) hmiLocals hmiParams _ (by decide) (by decide)
  refine specR_prologue (postHI_localsW _ _ _ _ _ _ _) hnone ?_
  obtain ⟨n, hl⟩ := hm
  have hD : hmM ∈ ctxLocals ++ hmiLocals ∧ hmI ∈ ctxLocals ++ hmiLocals ∧ hmD ∈ ctxLocals ++ hmiLocals ∧
      hmN ∈ ctxLocals ++ hmiLocals ∧ hmC ∈ ctxLocals ++ hmiLocals ∧ hmO ∈ ctxLocals ++ hmiLocals ∧
      hmT ∈ ctxLocals ++ hmiLocals ∧ hmZ ∈ ctxLocals ++ hmiLocals := by decide
  unfold hmiCore
  cases n with
  | zero =>
    obtain ⟨hp0, _⟩ := hl
    subst hp0
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, hmiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_assignI hmN (.const 3) 3 hD.2.2.2.1 rfl ?_
    refine specR_assignI hmQ (.const 0) 0 (by decide) rfl ?_
    exact specR_freshPutIW hok L 0 0 3 a b v f hD (by simp +decide [Env.get]) (by simp +decide [Env.get])
      (by simp +decide [Env.get, hmiParams, ctxEnv]) (by simp +decide [Env.get, hmiParams, ctxEnv])
      (by simp +decide [Env.get, hmiParams, ctxEnv]) (by decide) ⟨rfl, by assumption⟩ hLH (Nat.le_refl _) (fun _ _ => rfl)
  | succ k =>
    have hl' := hl
    obtain ⟨o, m, q, g, hpo, hLo, hoU, hm40, ⟨c, hc⟩, hm, _, _, _⟩ := hl
    subst hpo
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hne := ExSP.cellA_ne0 C hok o (by omega)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, hmiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine UD.specR_heapLoadI' (C := ctxH C H) hmC (vv hmP) o c hc hD.2.2.2.2.1
      (by simp +decide [sev, Env.get, hmiParams, ctxEnv]; rfl) ?_
    refine UD.specR_heapLoadI' (C := ctxH C H) hmM (.op .add [vv hmP, .const 8]) (o + 1) m hm hD.1
      (by simp +decide [sev, Env.get, hmiParams, ctxEnv]; exact cellA_add8 C o) ?_
    refine specR_ifI _ (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower c (m <<< (1 : Nat) + 2) then 1 else 0)
      (by simp +decide [sev, Env.get]) (fun _ => ?_) (fun _ => ?_)
    · refine specR_assignI hmO (vv hmP) (cellA C o) hD.2.2.2.2.2.1 (by simp +decide [sev, Env.get, hmiParams, ctxEnv]) ?_
      exact specR_putIW hok L k (cellA C o) a b v f ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1⟩
        (by simp +decide [Env.get]) (by simp +decide [Env.get, hmiParams, ctxEnv]) (by simp +decide [Env.get, hmiParams, ctxEnv])
        (by simp +decide [Env.get, hmiParams, ctxEnv]) hl' (Nat.le_refl _) (fun _ _ => rfl)
    · refine specR_ifI _ (m >>> (37 : Nat)) (by simp +decide [sev, Env.get]) (fun _ => specR_hangI) (fun h39 => ?_)
      have hm39 : m.toNat < 2 ^ 37 := by
        have := congrArg BitVec.toNat h39
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        rw [h0] at this
        exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 37)).mp this
      have hnm : (m <<< (3 : Nat) + 7).toNat = 8 * m.toNat + 7 := by
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have e1 : (7 : BitVec 64).toNat = 7 := rfl
        rw [e1, Nat.mod_eq_of_lt (show m.toNat * 2 ^ 3 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; omega
      refine specR_assignI hmN (.op .add [.shift .lsl (vv hmM) (.const 3), .const 7]) (m <<< (3 : Nat) + 7)
        hD.2.2.2.1 (by simp +decide [sev, Env.get]) ?_
      refine specR_assignI hmQ (vv hmP) (cellA C o) (by decide) (by simp +decide [sev, Env.get, hmiParams, ctxEnv]) ?_
      exact specR_freshPutIW hok L (k + 1) (cellA C o) (m <<< (3 : Nat) + 7) a b v f hD (by simp +decide [Env.get])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, hmiParams, ctxEnv]) (by simp +decide [Env.get, hmiParams, ctxEnv])
        (by simp +decide [Env.get, hmiParams, ctxEnv]) (by rw [hnm]; omega) hl' hLH (Nat.le_refl _) (fun _ _ => rfl)

end


section
variable {σ : Type}

theorem specR_mlInsIW {α : Type} {C : Ctx} (hok : CtxOK C) {H : List (BitVec 64)} {s : AState} {Γ : Env}
    {M : Mem} {D : List MlS} {rest : ProgHOL 64} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop}
    (x : MlS) (ea eb ev ep : ExpHOL 64) (a b pw : BitVec 64) (v : BitVec 64) (xs : List ((BitVec 64 × BitVec 64) × BitVec 64))
    (hx : x ∈ D) (hea : ∀ w, sev ((x, w) :: Γ) ea = some a) (heb : ∀ w, sev ((x, w) :: Γ) eb = some b)
    (hev : ∀ w, sev ((x, w) :: Γ) ev = some (v)) (hep : ∀ w, sev ((x, w) :: Γ) ep = some pw)
    (hm : MNodesW C H pw xs)
    (hk : ∀ (H' : List (BitVec 64)) o, H <+: H' → MNodesW C H' (cellA C o) (((a, b), v) :: xs) →
      SpecR (Inv (ctxH C H') s ((x, cellA C o) :: Γ) [] D) rest s m R) :
    SpecR (Inv (ctxH C H) s Γ M D) (mlInsP C x ea eb ev ep rest) s m R := by
  refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
  have hlay := hok.heapLay
  refine specR_allocI (C := ctxH C H) x (.const 32) 4 (by omega) hx (fun _ => rfl) (fun H1 ws hp1 hws hroom => ?_)
  have hp1' : H <+: H1 := hp1
  have hroom' : H1.length + 4 ≤ C.HN := hroom
  have hL := hp1'.length_le
  change SpecR (Inv (ctxH C (H1 ++ ws)) s ((x, cellA C H1.length) :: Γ) _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (vv x) ea H1.length (by show _ < (H1 ++ ws).length; simp; omega) a
    (by simp <;> rfl) (hea _) ?_
  change SpecR (Inv (ctxH C ((H1 ++ ws).set H1.length a)) _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv x, .const 8]) eb (H1.length + 1)
    (by show _ < ((H1 ++ ws).set _ _).length; simp; omega) b (by simp +decide [sev]; exact cellA_add8 C _) (heb _) ?_
  change SpecR (Inv (ctxH C (((H1 ++ ws).set H1.length a).set (H1.length + 1) b)) _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv x, .const 16]) ev (H1.length + 2)
    (by show _ < (((H1 ++ ws).set _ _).set _ _).length; simp; omega) (v)
    (by simp +decide [sev]; show cellA C H1.length + _ = cellA C (H1.length + 2); simpa using ExPre.cellA_off C H1.length 2)
    (hev _) ?_
  change SpecR (Inv (ctxH C ((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)))
    _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv x, .const 24]) ep (H1.length + 3)
    (by show _ < ((((H1 ++ ws).set _ _).set _ _).set _ _).length; simp; omega) pw
    (by simp +decide [sev]; show cellA C H1.length + _ = cellA C (H1.length + 3); simpa using ExPre.cellA_off C H1.length 3)
    (hep _) ?_
  change SpecR (Inv (ctxH C (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
    (H1.length + 3) pw)) s ((x, cellA C H1.length) :: Γ) _ _) _ _ _ _
  have g0 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) pw)[H1.length]? = some a := by simp [List.getElem?_set, hws]
  have g1 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) pw)[H1.length + 1]? = some b := by simp [List.getElem?_set, hws]
  have g2 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) pw)[H1.length + 2]? = some (v) := by simp [List.getElem?_set, hws]
  have g3 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
      (H1.length + 3) pw)[H1.length + 3]? = some pw := by simp [List.getElem?_set, hws]
  generalize hB4 : ((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (v)).set
    (H1.length + 3) pw = B4 at g0 g1 g2 g3
  have hlen4 : B4.length = H1.length + 4 := by rw [← hB4]; simp [hws]
  have hpre : H <+: B4 := by
    rw [← hB4]
    exact prefix_set_ge (prefix_set_ge (prefix_set_ge (prefix_set_ge (hp1'.trans (List.prefix_append _ _)) _
      (by omega) _) _ (by omega) _) _ (by omega) _) _ (by omega) _
  exact hk B4 H1.length hpre ⟨H1.length, pw, rfl, by omega, g0, g1, g2, g3, mnodes_monoW hpre pw xs hm⟩

end

end ConPanqueque.T.WC
