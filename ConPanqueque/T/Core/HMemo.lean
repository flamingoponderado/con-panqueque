import ConPanqueque.T.Core.MemoList
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Hashed memos in the value heap

The memo lists of `MemoList.lean` take a linear walk per lookup, so a walk over an `n`-node term costs `O(n²)`.
A *hashed memo* is a stack of layers, newest first. A layer at cell `o` is the block

  `[cnt, m, older, b₀, …, b_m]`

(`m + 1` buckets, `m` a word); bucket `i` heads a memo list (`MNodes`) of the keys whose hash, masked by `m`,
is `i`. A lookup probes the bucket of each layer from the newest; an insert prepends a node to its bucket of
the newest layer and writes the bucket head and the count *in place*. When the newest layer holds `2(m + 1)`
keys a fresh layer of `8(m + 1)` buckets is pushed (the old ones stay, so memory is linear: `4` words per key plus
the bucket arrays, at most `5` words per key). A lookup that misses probes every layer, so the layers grow by 8,
not 2: a memo of `n` keys has about `log₈ n` of them (`perf/prop-struct-projections` 50 → 45 ms).

In-place writes break the image-prefix discipline, so the representation is relative to a boundary `L`: every
layer lies at or above `L`, an insert changes no cell below `L`, and a caller whose own image ends at `L` sees a
prefix extension. Each layer's older layers lie below it and its chains' nodes above its block, so the writes
into the newest layer keep every other part of the structure.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def hmP := ofString "hmp"
def hmA := ofString "hma"
def hmB := ofString "hmb"
def hmV := ofString "hmv"
def hmM := ofString "hmm"
def hmI := ofString "hmi"
def hmD := ofString "hmd"
def hmR := ofString "hmr"
def hmQ := ofString "hmq"
def hmO := ofString "hmo"
def hmN := ofString "hmn"
def hmC := ofString "hmc"
def hmZ := ofString "hmz"
def hmT := ofString "hmt"
def fHml := ofString "hmemoLookup"
def fHmi := ofString "hmemoInsert"

/-! ## The hash -/

def hmK1 : BitVec 64 := 0x9E3779B97F4A7C15#64
def hmK2 : BitVec 64 := 0xBF58476D1CE4E5B9#64

def hmHash (a b : BitVec 64) : BitVec 64 := ((a * hmK1 + b) * hmK2) ^^^ (((a * hmK1 + b) * hmK2) >>> 32)

def hashE (ea eb : ExpHOL 64) : ExpHOL 64 :=
  .op .xor [.panop .mul [.op .add [.panop .mul [ea, .const hmK1], eb], .const hmK2],
    .shift .lsr (.panop .mul [.op .add [.panop .mul [ea, .const hmK1], eb], .const hmK2]) (.const 32)]

theorem sev_hashE {Γ : Env} {ea eb : ExpHOL 64} {a b : BitVec 64} (ha : sev Γ ea = some a) (hb : sev Γ eb = some b) :
    sev Γ (hashE ea eb) = some (hmHash a b) := by
  simp [hashE, sev, ha, hb, hmHash]

/-- The bucket index of a key in a layer of mask `m`. -/
def hmBkt (m a b : BitVec 64) : Nat := (hmHash a b &&& m).toNat

theorem hmBkt_le (m a b : BitVec 64) : hmBkt m a b ≤ m.toNat := by
  unfold hmBkt; rw [BitVec.toNat_and]; exact Nat.and_le_right

/-- The memo after an insert. -/
def hmUpd (f : BitVec 64 × BitVec 64 → Option Bool) (k : BitVec 64 × BitVec 64) (v : Bool) :
    BitVec 64 × BitVec 64 → Option Bool :=
  fun k' => if k' = k then some v else f k'

/-! ## Chains with a footprint -/

/-- A memo list whose nodes all lie in `[lo, hi)`. -/
def MNodesR (lo hi : Nat) (C : Ctx) (H : List (BitVec 64)) :
    BitVec 64 → List ((BitVec 64 × BitVec 64) × Bool) → Prop
  | p, [] => p = 0
  | p, ((a, b), v) :: xs => ∃ o nx, p = cellA C o ∧ lo ≤ o ∧ o + 4 ≤ hi ∧ o < C.HN ∧ H[o]? = some a ∧
      H[o + 1]? = some b ∧ H[o + 2]? = some (boolW v) ∧ H[o + 3]? = some nx ∧ MNodesR lo hi C H nx xs

theorem mnodesR_mnodes {lo hi : Nat} {C : Ctx} {H : List (BitVec 64)} :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × Bool)}, MNodesR lo hi C H p xs → MNodes C H p xs
  | _, [], h => h
  | _, ((_, _), _) :: _, ⟨o, nx, h1, _, _, h0, h2, h3, h4, h5, h6⟩ => ⟨o, nx, h1, h0, h2, h3, h4, h5, mnodesR_mnodes h6⟩

theorem mnodesR_agree {lo hi : Nat} {C : Ctx} {H H' : List (BitVec 64)}
    (ha : ∀ j, lo ≤ j → j < hi → H'[j]? = H[j]?) :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × Bool)}, MNodesR lo hi C H p xs → MNodesR lo hi C H' p xs
  | _, [], h => h
  | _, ((_, _), _) :: _, ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, h6⟩ =>
    ⟨o, nx, h1, hl, hh, h0, by rw [ha o hl (by omega)]; exact h2, by rw [ha (o + 1) (by omega) (by omega)]; exact h3,
      by rw [ha (o + 2) (by omega) (by omega)]; exact h4, by rw [ha (o + 3) (by omega) (by omega)]; exact h5,
      mnodesR_agree ha h6⟩

theorem mnodesR_hi {lo hi hi' : Nat} {C : Ctx} {H : List (BitVec 64)} (hh : hi ≤ hi') :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × Bool)}, MNodesR lo hi C H p xs → MNodesR lo hi' C H p xs
  | _, [], h => h
  | _, ((_, _), _) :: _, ⟨o, nx, h1, hl, hh', h0, h2, h3, h4, h5, h6⟩ =>
    ⟨o, nx, h1, hl, by omega, h0, h2, h3, h4, h5, mnodesR_hi hh h6⟩

theorem mnodesR_H {lo hi : Nat} {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × Bool)}, MNodesR lo hi (ctxH C H') H p xs →
      MNodesR lo hi C H p xs
  | _, [], h => h
  | _, ((_, _), _) :: _, ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, h6⟩ => ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, mnodesR_H h6⟩

/-! ## Layers -/

/-- `n` layers at `p`, every cell in `[L, U)`, representing the lookup function `f`. -/
def HLay (L : Nat) (C : Ctx) (H : List (BitVec 64)) :
    Nat → Nat → BitVec 64 → (BitVec 64 × BitVec 64 → Option Bool) → Prop
  | 0, _, p, f => p = 0 ∧ ∀ k, f k = none
  | n + 1, U, p, f => ∃ o m q g, p = cellA C o ∧ L ≤ o ∧ o + 4 + m.toNat ≤ U ∧ m.toNat < 2 ^ 40 ∧
      (∃ c, H[o]? = some c) ∧ H[o + 1]? = some m ∧ H[o + 2]? = some q ∧ HLay L C H n o q g ∧
      ∀ i, i ≤ m.toNat → ∃ hd xs, H[o + 3 + i]? = some hd ∧ MNodesR (o + 4 + m.toNat) U C H hd xs ∧
        ∀ a b, hmBkt m a b = i → f (a, b) = (xs.lookup (a, b)).or (g (a, b))

theorem hlay_U {L : Nat} {C : Ctx} {H : List (BitVec 64)} :
    ∀ {n U U' : Nat} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option Bool}, U ≤ U' →
      HLay L C H n U p f → HLay L C H n U' p f
  | 0, _, _, _, _, _, h => h
  | _ + 1, _, _, _, _, hU, ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨o, m, q, g, h1, h2, by omega, h4, h5, h6, h7, h8, fun i hi =>
      let ⟨hd, xs, e1, e2, e3⟩ := h9 i hi; ⟨hd, xs, e1, mnodesR_hi hU e2, e3⟩⟩

theorem hlay_agree {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {n U : Nat} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option Bool},
      (∀ j, L ≤ j → j < U → H'[j]? = H[j]?) → HLay L C H n U p f → HLay L C H' n U p f
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, ha, ⟨o, m, q, g, h1, h2, h3, h4, ⟨c, hc⟩, h6, h7, h8, h9⟩ =>
    ⟨o, m, q, g, h1, h2, h3, h4, ⟨c, by rw [ha o h2 (by omega)]; exact hc⟩,
      by rw [ha (o + 1) (by omega) (by omega)]; exact h6, by rw [ha (o + 2) (by omega) (by omega)]; exact h7,
      hlay_agree (fun j hj1 hj2 => ha j hj1 (by omega)) h8, fun i hi =>
      let ⟨hd, xs, e1, e2, e3⟩ := h9 i hi
      ⟨hd, xs, by rw [ha (o + 3 + i) (by omega) (by omega)]; exact e1,
        mnodesR_agree (fun j hj1 hj2 => ha j (by omega) hj2) e2, e3⟩⟩

theorem hlay_H {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {n U : Nat} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option Bool}, HLay L (ctxH C H') H n U p f →
      HLay L C H n U p f
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, hlay_H h8, fun i hi =>
      let ⟨hd, xs, e1, e2, e3⟩ := h9 i hi; ⟨hd, xs, e1, mnodesR_H e2, e3⟩⟩

theorem hlay_toH {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {n U : Nat} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option Bool}, HLay L C H n U p f →
      HLay L (ctxH C H') H n U p f
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨o, m, q, g, h1, h2, h3, h4, h5, h6, h7, hlay_toH h8, fun i hi =>
      let ⟨hd, xs, e1, e2, e3⟩ := h9 i hi
      ⟨hd, xs, e1, mnodesR_toH' e2, e3⟩⟩
where
  mnodesR_toH' {lo hi : Nat} : ∀ {p : BitVec 64} {xs : List ((BitVec 64 × BitVec 64) × Bool)},
      MNodesR lo hi C H p xs → MNodesR lo hi (ctxH C H') H p xs
    | _, [], h => h
    | _, ((_, _), _) :: _, ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, h6⟩ =>
      ⟨o, nx, h1, hl, hh, h0, h2, h3, h4, h5, mnodesR_toH' h6⟩

/-- A hashed memo at `p` above `L`, representing `f`, in the image `H`. -/
def HM (L : Nat) (C : Ctx) (H : List (BitVec 64)) (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option Bool) : Prop :=
  ∃ n, HLay L C H n H.length p f

theorem hm_empty (L : Nat) (C : Ctx) (H : List (BitVec 64)) : HM L C H 0 (fun _ => none) :=
  ⟨0, rfl, fun _ => rfl⟩

theorem hm_mono {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') {p : BitVec 64}
    {f : BitVec 64 × BitVec 64 → Option Bool} (h : HM L C H p f) : HM L C H' p f := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, hlay_U hp.length_le (hlay_agree (fun j _ hj => ?_) h)⟩
  obtain ⟨r, rfl⟩ := hp
  exact List.getElem?_append_left hj

theorem hm_H {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option Bool}
    (h : HM L (ctxH C H') H p f) : HM L C H p f :=
  let ⟨n, h⟩ := h; ⟨n, hlay_H h⟩

theorem hm_toH {L : Nat} {C : Ctx} {H H' : List (BitVec 64)} {p : BitVec 64} {f : BitVec 64 × BitVec 64 → Option Bool}
    (h : HM L C H p f) : HM L (ctxH C H') H p f :=
  let ⟨n, h⟩ := h; ⟨n, hlay_toH h⟩

/-- An image that agrees with `H` below `L` extends every prefix of `H` of length `≤ L`. -/
theorem prefix_of_agree {Hc H H' : List (BitVec 64)} {L : Nat} (hp : Hc <+: H) (hL : Hc.length ≤ L)
    (ha : ∀ j, j < L → H'[j]? = H[j]?) : Hc <+: H' := by
  rw [List.prefix_iff_eq_take] at hp ⊢
  have hl := hp ▸ (List.length_take_le Hc.length H)
  apply List.ext_getElem?
  intro j
  by_cases hj : j < Hc.length
  · rw [List.getElem?_take_of_lt hj, ha j (by omega), hp, List.getElem?_take_of_lt hj]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-! ## Lookup -/

def hmlParams : List MlS := [hmP, hmA, hmB]
def hmlLocals : List MlS := [hmM, hmI, hmD, hmR, hmQ]

/-- The address of bucket `hmI` of the layer at `e`. -/
def bktE (e : ExpHOL 64) : ExpHOL 64 := .op .add [e, .shift .lsl (.op .add [vv hmI, .const 3]) (.const 3)]

def hmlCore : ProgHOL 64 :=
  .ite (.cmp .equal (vv hmP) (.const 0)) (.return (.const 0))
  (.seq (.assign .local hmM (.load .one (.op .add [vv hmP, .const 8])))
  (.seq (.assign .local hmI (.op .and [hashE (vv hmA) (vv hmB), vv hmM]))
  (.seq (.assign .local hmD (.load .one (bktE (vv hmP))))
  (.seq (.call (some (some (.local, hmR), none)) fMl [vv hmD, vv hmA, vv hmB])
  (.ite (vv hmR) (.return (vv hmR))
  (.seq (.assign .local hmQ (.load .one (.op .add [vv hmP, .const 16])))
  (.seq (.call (some (some (.local, hmR), none)) fHml [vv hmQ, vv hmA, vv hmB]) (.return (vv hmR)))))))))

def hmlBody : ProgHOL 64 := prologue hmlLocals hmlCore

theorem bkt_addr (C : Ctx) (o : Nat) (i : BitVec 64) (h : C.HB.toNat + 8 * (o + 3 + i.toNat) < 2 ^ 64) :
    cellA C o + ((i + 3) <<< (3 : Nat)) = cellA C (o + 3 + i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hi := i.isLt
  simp only [cellA, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have e3 : (3 : BitVec 64).toNat = 3 := rfl
  rw [e3]
  have h1 : (i.toNat + 3) % 2 ^ 64 = i.toNat + 3 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have h2 : (i.toNat + 3) * 2 ^ 3 % 2 ^ 64 = 8 * (i.toNat + 3) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [h2, Nat.mod_eq_of_lt (show 8 * o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * (o + 3 + i.toNat) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show C.HB.toNat + 8 * o < 2 ^ 64 by omega)]
  congr 1; omega

theorem bkt_addr' (C : Ctx) (o : Nat) (i : BitVec 64) (h : C.HB.toNat + 8 * (o + 3 + i.toNat) < 2 ^ 64) :
    cellA C o + (i <<< (3 : Nat) + 24#64) = cellA C (o + 3 + i.toNat) := by
  rw [← bkt_addr C o i h]; congr 1
  apply BitVec.eq_of_toNat_eq
  have hi := i.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have e3 : (3 : BitVec 64).toNat = 3 := rfl
  rw [e3]
  have h1 : (i.toNat + 3) % 2 ^ 64 = i.toNat + 3 := Nat.mod_eq_of_lt (by omega)
  rw [h1]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show (i.toNat + 3) * 2 ^ 3 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i.toNat * 2 ^ 3 < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

section
variable {σ : Type}

theorem hml_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ hmlLocals → (ctxEnv C ++ hmlParams.zip vals).get x = none :=
  Knot.params_none C hmlLocals hmlParams vals (by decide) (by decide)

theorem lookup_or_some {xs : List ((BitVec 64 × BitVec 64) × Bool)} {k : BitVec 64 × BitVec 64} {v : Bool}
    (h : xs.lookup k = some v) (g : Option Bool) : (xs.lookup k).or g = some v := by rw [h]; rfl

/-- **`hmemoLookup`**: the memo's lookup as `optWG boolW`, nothing else changes. -/
theorem hml_spec (C : Ctx) (hok : CtxOK C)
    (hcl : C.code.lookup fMl = some (mlParams.map (fun p => (p, ShapeHOL.one)), mlBody, .one))
    (hc : C.code.lookup fHml = some (hmlParams.map (fun p => (p, ShapeHOL.one)), hmlBody, .one)) (L : Nat)
    (a b : BitVec 64) :
    ∀ (n U : Nat) (H : List (BitVec 64)) (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option Bool) (s : AState),
      HLay L C H n U p f → U ≤ H.length →
      SpecR (σ := σ) (Pre (ctxH C H) s (hmlParams.zip [p, a, b])) hmlBody s (pure (f (a, b)))
        (PostWV (ctxH C H) s) := by
  intro n
  induction n with
  | zero =>
    intro U H p f s hl _
    obtain ⟨hp0, hf⟩ := hl
    subst hp0
    rw [hf]
    refine specR_prologue (postWV_locals _ _) (hml_none _ _) ?_
    unfold hmlCore
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, hmlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro U H p f s hl hU
    obtain ⟨o, m, q, g, hpo, hLo, hoU, hm40, _, hm, hq, hold, hbk⟩ := hl
    subst hpo
    refine specR_prologue (postWV_locals _ _) (hml_none _ _) ?_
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
      (PostWV (ctxH C H) s) (fun r w s' H' => w = optWG boolW r ∧ H' = H)
      (fun r w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, rfl⟩, by subst h1; exact h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu mlParams _ rfl hlk)
        (ml_spec C hok hcl a b xs hd H s (mnodes_toH (mnodesR_mnodes hxs))))
      (fun w H' _ ⟨hw, hH'⟩ => ?_)
    subst hw; rw [hH']
    cases hlk : xs.lookup (a, b) with
    | some v =>
      rw [hfab, lookup_or_some hlk]
      refine specR_ifI (vv hmR) (boolW v + 1) (by simp [sev, Env.get, optWG, hlk]) (fun _ => ?_)
        (fun e => absurd e (by cases v <;> decide))
      exact specR_returnI _ (boolW v + 1) (by simp [sev, Env.get, optWG, hlk])
        (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    | none =>
      have hfg : f (a, b) = g (a, b) := by rw [hfab, hlk]; rfl
      rw [hfg]
      refine specR_ifI (vv hmR) 0 (by simp [sev, Env.get, optWG, hlk]) (fun h => absurd rfl h) (fun _ => ?_)
      refine UD.specR_heapLoadI' (C := ctxH C H) hmQ (.op .add [vv hmP, .const 16]) (o + 2) q hq (by decide)
        (by simp +decide [sev, Env.get, hmlParams, ctxEnv]
            exact (show _ = cellA C (o + 2) by simpa using ExPre.cellA_off C o 2)) ?_
      refine specR_congr (m' := (pure (g (a, b)) : AM (Option Bool)) >>= fun r => pure r) (by simp) ?_
      refine specR_callNIH (C := ctxH C H) hmR fHml hmlParams [vv hmQ, vv hmA, vv hmB] hmlBody [q, a, b]
        (by decide) rfl (by decide) hc
        ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, hmlParams, ctxEnv],
          by simp +decide [sev, Env.get, hmlParams, ctxEnv], trivial⟩
        (PostWV (ctxH C H) s) (fun r w s' H' => w = optWG boolW r ∧ s' = s ∧ H' = H)
        (fun r w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, h1, rfl⟩, by subst h1; exact h3⟩)
        (fun u hu _ hlk' => Knot.specR_of_pre u (pre_of_lookups hu hmlParams _ rfl hlk')
          (ih o H q g s hold (by omega)))
        (fun r w s' H' _ ⟨hw, hs', hH'⟩ => ?_)
      subst hw hs' hH'
      exact specR_returnI _ (optWG boolW r) (by simp [sev, Env.get]) (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

/-- **`hmemoLookup`** at a hashed memo. -/
theorem hml_specM (C : Ctx) (hok : CtxOK C)
    (hcl : C.code.lookup fMl = some (mlParams.map (fun p => (p, ShapeHOL.one)), mlBody, .one))
    (hc : C.code.lookup fHml = some (hmlParams.map (fun p => (p, ShapeHOL.one)), hmlBody, .one)) (L : Nat)
    (a b : BitVec 64) (H : List (BitVec 64)) (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option Bool) (s : AState)
    (hm : HM L C H p f) :
    SpecR (σ := σ) (Pre (ctxH C H) s (hmlParams.zip [p, a, b])) hmlBody s (pure (f (a, b))) (PostWV (ctxH C H) s) :=
  let ⟨n, h⟩ := hm; hml_spec C hok hcl hc L a b n H.length H p f s h (Nat.le_refl _)

end

/-! ## Zeroing a bucket array -/

/-- The image with cells `o, …, o + i - 1` zeroed. -/
def zH (H : List (BitVec 64)) (o : Nat) : Nat → List (BitVec 64)
  | 0 => H
  | i + 1 => (zH H o i).set (o + i) 0

theorem zH_length (H : List (BitVec 64)) (o : Nat) : ∀ i, (zH H o i).length = H.length
  | 0 => rfl
  | i + 1 => by simp [zH, zH_length H o i]

theorem zH_get (H : List (BitVec 64)) (o : Nat) :
    ∀ i c, (zH H o i)[c]? = if o ≤ c ∧ c < o + i ∧ c < H.length then some 0 else H[c]?
  | 0, c => by simp [zH]; omega
  | i + 1, c => by
    simp only [zH, List.getElem?_set, zH_length]
    rw [zH_get H o i c]
    by_cases e : o + i = c
    · subst e; by_cases hl : o + i < H.length <;> simp [hl]
    · simp only [e, ite_false]
      by_cases h1 : o ≤ c ∧ c < o + i ∧ c < H.length
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem hm_shl3 (i : Nat) (hi : 8 * i < 2 ^ 64) : BitVec.ofNat 64 i <<< (3 : Nat) = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq]
  have : i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

theorem hm_cellA_add (C : Ctx) (j k : Nat) : cellA C (j + k) = cellA C j + BitVec.ofNat 64 (8 * k) := by
  simp only [cellA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

theorem hm_ofNat_add (a k : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 k = BitVec.ofNat 64 (a + k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem hm_sev_lower (Γ : Env) (ei ec : ExpHOL 64) (i cap : Nat) (hei : sev Γ ei = some (BitVec.ofNat 64 i))
    (hec : sev Γ ec = some (BitVec.ofNat 64 cap)) (hi : i < 2 ^ 64) (hc : cap < 2 ^ 64) :
    sev Γ (.cmp .lower ei ec) = some (bw (i < cap)) := by
  simp only [sev, hei, hec, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1
  simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, bw, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hc]
  by_cases h : i < cap <;> simp [h] <;> omega

theorem hm_ctxH_self (C : Ctx) : ctxH C C.H = C := by cases C; rfl

def zeroP (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local hmZ (.const 0))
    (.seq (.while (.cmp .lower (vv hmZ) (vv hmD))
      (.seq (.store (.op .add [vv hmT, .shift .lsl (vv hmZ) (.const 3)]) (.const 0))
        (.assign .local hmZ (.op .add [vv hmZ, .const 1])))) rest)

section
variable {σ : Type}

theorem zero_spec {α : Type} {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {rest : ProgHOL 64}
    (C : Ctx) (hok : CtxOK C) (s : AState) (Γ : Env) (M : Mem) (D : List MlS) (hD : hmZ ∈ D)
    (j0 N : Nat) (hN : j0 + N ≤ C.H.length) (h8 : 8 * (j0 + N) < 2 ^ 64)
    (hZb : Γ.get hmT = some (cellA C j0)) (hZn : Γ.get hmD = some (BitVec.ofNat 64 N))
    (hk : ∀ Γ' : Env, (∀ y, y ≠ hmZ → Γ'.get y = Γ.get y) →
      SpecR (Inv (ctxH C (zH C.H j0 N)) s Γ' [] D) rest s m R) :
    SpecR (Inv C s Γ M D) (zeroP rest) s m R := by
  unfold zeroP
  refine specR_assignI hmZ (.const 0) 0 hD rfl ?_
  refine specR_dropMem ?_
  let P : LoopPt α → Prop := fun p => p.s = s ∧ p.m = m ∧ ∃ z, z ≤ N ∧
    p.C = ctxH C (zH C.H j0 z) ∧ p.Γ.get hmZ = some (BitVec.ofNat 64 z) ∧
    ∀ y, y ≠ hmZ → p.Γ.get y = Γ.get y
  have hp0 : P ⟨ctxH C (zH C.H j0 0), s, (hmZ, 0) :: Γ, m⟩ :=
    ⟨rfl, rfl, 0, by omega, rfl, by simp [Env.get_cons], fun y h => by simp only [Env.get_cons, ite_eq_right h]⟩
  have e0 : ctxH C (zH C.H j0 0) = C := hm_ctxH_self C
  rw [← e0]
  refine (specR_whileT (σ := σ) (D := D) P ⟨ctxH C (zH C.H j0 0), s, (hmZ, 0) :: Γ, m⟩ hp0 ?_ : _)
  intro p ⟨hps, hpm, z, hz, hpC, hpz, hpo⟩ _
  refine ⟨_, hm_sev_lower _ (vv hmZ) (vv hmD) z N (by simpa [sev, vv] using hpz)
    (by simp only [sev, vv]; rw [hpo _ (by decide)]; exact hZn) (by omega) (by omega), fun hw => ?_, fun hw => ?_⟩
  · have hzN : z = N := by
      by_cases h : z < N
      · simp [bw, h] at hw
      · omega
    subst hzN
    rw [hpC, hps, hpm]
    exact hk p.Γ hpo
  · have hzN : z < N := by
      by_cases h : z < N
      · exact h
      · simp [bw, h] at hw
    have hl : (zH C.H j0 z).length = C.H.length := zH_length _ _ _
    have hcell : j0 + z < (ctxH C (zH C.H j0 z)).H.length := by
      show j0 + z < (zH C.H j0 z).length; omega
    rw [hpC, hps]
    refine step_mono (step_seq (step_heapStoreI (C := ctxH C (zH C.H j0 z)) (ctxOK_H hok _)
      (.op .add [vv hmT, .shift .lsl (vv hmZ) (.const 3)]) (.const 0) (j0 + z) hcell 0 ?_ rfl)
      (step_assignI hmZ (.op .add [vv hmZ, .const 1]) (BitVec.ofNat 64 (z + 1)) hD ?_)) (fun t ht => ht) ?_
    · simp only [sev, vv, hpz, Option.map_some, show (3 : BitVec 64).toNat = 3 from rfl,
        show (3 : Nat) < 64 by decide, ite_true]
      rw [hpo _ (by decide), hZb, hm_shl3 z (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rw [show cellA (ctxH C (zH C.H j0 z)) (j0 + z) = cellA C (j0 + z) from rfl, hm_cellA_add]
    · simp only [sev, vv, hpz, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hm_ofNat_add]
    · intro t' ht'
      refine ⟨⟨ctxH C (zH C.H j0 (z + 1)), s, (hmZ, BitVec.ofNat 64 (z + 1)) :: p.Γ, m⟩,
        ⟨rfl, rfl, z + 1, by omega, rfl, by simp [Env.get_cons], fun y h => by
          simp only [Env.get_cons, ite_eq_right h]; exact hpo y h⟩, by rw [hpm], ?_⟩
      exact ht'

end

/-! ## Insert -/

def hmiParams : List MlS := [hmP, hmA, hmB, hmV]
def hmiLocals : List MlS := [hmM, hmI, hmD, hmN, hmC, hmQ, hmO, hmZ, hmT]

/-- Prepend the key to its bucket of the layer at `hmO`, bump the count, then `rest`. -/
def putP (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local hmM (.load .one (.op .add [vv hmO, .const 8])))
  (.seq (.assign .local hmI (.op .and [hashE (vv hmA) (vv hmB), vv hmM]))
  (.seq (.assign .local hmD (.load .one (bktE (vv hmO))))
  (allocP C hmN (.const 32)
  (.seq (.store (vv hmN) (vv hmA)) (.seq (.store (.op .add [vv hmN, .const 8]) (vv hmB))
  (.seq (.store (.op .add [vv hmN, .const 16]) (vv hmV)) (.seq (.store (.op .add [vv hmN, .const 24]) (vv hmD))
  (.seq (.store (bktE (vv hmO)) (vv hmN))
  (.seq (.assign .local hmC (.load .one (vv hmO)))
  (.seq (.store (vv hmO) (.op .add [vv hmC, .const 1])) rest))))))))))

/-- A fresh empty layer of mask `hmN` over `hmQ` at `hmO`, then `rest`. -/
def freshP (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  allocP C hmO (.shift .lsl (.op .add [vv hmN, .const 4]) (.const 3))
  (.seq (.store (vv hmO) (.const 0)) (.seq (.store (.op .add [vv hmO, .const 8]) (vv hmN))
  (.seq (.store (.op .add [vv hmO, .const 16]) (vv hmQ))
  (.seq (.assign .local hmT (.op .add [vv hmO, .const 24]))
  (.seq (.assign .local hmD (.op .add [vv hmN, .const 1])) (zeroP rest))))))

def hmiCore (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .equal (vv hmP) (.const 0))
    (.seq (.assign .local hmN (.const 3)) (.seq (.assign .local hmQ (.const 0)) (freshP C (putP C (.return (vv hmO))))))
  (.seq (.assign .local hmC (.load .one (vv hmP)))
  (.seq (.assign .local hmM (.load .one (.op .add [vv hmP, .const 8])))
  (.ite (.cmp .lower (vv hmC) (.op .add [.shift .lsl (vv hmM) (.const 1), .const 2]))
    (.seq (.assign .local hmO (vv hmP)) (putP C (.return (vv hmO))))
    (.ite (.shift .lsr (vv hmM) (.const 37)) hang
      (.seq (.assign .local hmN (.op .add [.shift .lsl (vv hmM) (.const 3), .const 7]))
      (.seq (.assign .local hmQ (vv hmP)) (freshP C (putP C (.return (vv hmO))))))))))

def hmiBody (C : Ctx) : ProgHOL 64 := prologue hmiLocals (hmiCore C)

theorem pfx_getE {H B : List (BitVec 64)} (hp : H <+: B) {j : Nat} (hj : j < H.length) : B[j]? = H[j]? := by
  obtain ⟨r, rfl⟩ := hp; exact List.getElem?_append_left hj

section
variable {σ : Type}

/-- The insert's answer: the new memo pointer; the image only grew, and changed no cell below `L`. -/
def PostHI (C : Ctx) (L : Nat) (H0 : List (BitVec 64)) (s : AState) (f : BitVec 64 × BitVec 64 → Option Bool)
    (k : BitVec 64 × BitVec 64) (v : Bool) (_ : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ ∃ H', H0.length ≤ H'.length ∧ (∀ j, j < L → H'[j]? = H0[j]?) ∧ HM L C H' w (hmUpd f k v) ∧
    SR (ctxH C H') s st

theorem postHI_locals (C : Ctx) (L : Nat) (H0 : List (BitVec 64)) (s : AState) (f : BitVec 64 × BitVec 64 → Option Bool)
    (k : BitVec 64 × BitVec 64) (v : Bool) : ∀ a w s' (st : PState σ) (Lc : HolFiniteMapExact MlS (ValueHOL 64)),
    PostHI C L H0 s f k v a w s' st → PostHI C L H0 s f k v a w s' { st with locals := Lc } :=
  fun _ _ _ _ _ ⟨h1, H', h2, h3, h4, h5⟩ => ⟨h1, H', h2, h3, h4, sr_of_eq h5 rfl rfl rfl rfl⟩

theorem hmUpd_bucket {f g : BitVec 64 × BitVec 64 → Option Bool} {xs : List ((BitVec 64 × BitVec 64) × Bool)}
    (a b a' b' : BitVec 64) (v : Bool) (hf : f (a', b') = (xs.lookup (a', b')).or (g (a', b'))) :
    hmUpd f (a, b) v (a', b') = ((((a, b), v) :: xs).lookup (a', b')).or (g (a', b')) := by
  unfold hmUpd
  by_cases e : (a', b') = (a, b)
  · rw [ite_eq_left e]; simp [List.lookup, e]
  · rw [ite_eq_right e, hf]
    have : ((a', b') == (a, b)) = false := by simpa using e
    simp only [List.lookup, this]

/-- Insert into the newest layer: one node, the bucket head and the count written in place. -/
theorem specR_putI {C : Ctx} (hok : CtxOK C) {H0 H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} (L n : Nat) (p a b : BitVec 64) (v : Bool) (f : BitVec 64 × BitVec 64 → Option Bool)
    (hD : hmM ∈ D ∧ hmI ∈ D ∧ hmD ∈ D ∧ hmN ∈ D ∧ hmC ∈ D)
    (hO : Γ.get hmO = some p) (hA : Γ.get hmA = some a) (hB : Γ.get hmB = some b) (hV : Γ.get hmV = some (boolW v))
    (hl : HLay L C H (n + 1) H.length p f) (h0len : H0.length ≤ H.length) (h0a : ∀ j, j < L → H[j]? = H0[j]?) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (putP C (.return (vv hmO))) s (pure ()) (PostHI C L H0 s f (a, b) v) := by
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
    (by show _ < (((H1 ++ ws).set _ _).set _ _).length; simp; omega) (boolW v)
    (by simp +decide [sev, Env.get]; show cellA C H1.length + _ = cellA C (H1.length + 2); simpa using ExPre.cellA_off C H1.length 2)
    (by simp +decide [sev, Env.get, hV]) ?_
  change SpecR (Inv (ctxH C ((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (boolW v)))
    _ _ _ _) _ _ _ _
  refine specR_heapStoreI (ctxOK_H hok _) (.op .add [vv hmN, .const 24]) (vv hmD) (H1.length + 3)
    (by show _ < ((((H1 ++ ws).set _ _).set _ _).set _ _).length; simp; omega) hd
    (by simp +decide [sev, Env.get]; show cellA C H1.length + _ = cellA C (H1.length + 3); simpa using ExPre.cellA_off C H1.length 3)
    (by simp +decide [sev, Env.get]) ?_
  change SpecR (Inv (ctxH C (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (boolW v)).set
    (H1.length + 3) hd)) s ((hmN, cellA C H1.length) :: _) _ _) _ _ _ _
  have g0 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (boolW v)).set
      (H1.length + 3) hd)[H1.length]? = some a := by simp [List.getElem?_set, hws]
  have g1 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (boolW v)).set
      (H1.length + 3) hd)[H1.length + 1]? = some b := by simp [List.getElem?_set, hws]
  have g2 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (boolW v)).set
      (H1.length + 3) hd)[H1.length + 2]? = some (boolW v) := by simp [List.getElem?_set, hws]
  have g3 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (boolW v)).set
      (H1.length + 3) hd)[H1.length + 3]? = some hd := by simp [List.getElem?_set, hws]
  have hlen4 : (((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (boolW v)).set
      (H1.length + 3) hd).length = H1.length + 4 := by simp [hws]
  have hpre : H <+: ((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (boolW v)).set
      (H1.length + 3) hd :=
    prefix_set_ge (prefix_set_ge (prefix_set_ge (prefix_set_ge (hp1'.trans (List.prefix_append _ _)) _
      (by omega) _) _ (by omega) _) _ (by omega) _) _ (by omega) _
  generalize ((((H1 ++ ws).set H1.length a).set (H1.length + 1) b).set (H1.length + 2) (boolW v)).set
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
  have hlay6 : HLay L C B6 (n + 1) B6.length (cellA C o) (hmUpd f (a, b) v) := by
    refine ⟨o, m, q, g, rfl, hLo, by omega, hm40, ⟨c + 1, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [← hB6, List.getElem?_set_self (by simp; omega)]
    · rw [hagr (o + 1) (by omega) (by omega) (by omega)]; exact hm
    · rw [hagr (o + 2) (by omega) (by omega) (by omega)]; exact hq
    · exact hlay_agree (fun j hj1 hj2 => hagr j (by omega) (by omega) (by omega)) hold
    · intro i' hi'
      by_cases e : i' = hmBkt m a b
      · subst e
        refine ⟨cellA C H1.length, ((a, b), v) :: xs, ?_, ?_, fun a' b' hab => ?_⟩
        · rw [← hB6, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
        · refine ⟨H1.length, hd, rfl, by omega, by omega, by omega, ?_, ?_, ?_, ?_,
            mnodesR_hi (by omega) (mnodesR_agree (fun j hj1 hj2 => hagr j hj2 (by omega) (by omega)) hxs)⟩
          · have := hnode 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; exact g0
          · rw [hnode 1 (by omega)]; exact g1
          · rw [hnode 2 (by omega)]; exact g2
          · rw [hnode 3 (by omega)]; exact g3
        · exact hmUpd_bucket a b a' b' v (hfx a' b' hab)
      · obtain ⟨hd', xs', e1, e2, e3⟩ := hbk i' hi'
        refine ⟨hd', xs', ?_, mnodesR_hi (by omega) (mnodesR_agree (fun j hj1 hj2 => hagr j hj2 (by omega) (by omega)) e2),
          fun a' b' hab => ?_⟩
        · rw [hagr (o + 3 + i') (by omega) (by omega) (by omega)]; exact e1
        · have hne : (a', b') ≠ (a, b) := by
            intro x; obtain ⟨rfl, rfl⟩ := Prod.mk.inj x; exact e hab.symm
          unfold hmUpd; rw [ite_eq_right hne]; exact e3 a' b' hab
  exact specR_returnI _ (cellA C o) (by simp +decide [sev, Env.get, hO])
    (fun t ht => ⟨rfl, B6, by omega, fun j hj => by rw [hagr j (by omega) (by omega) (by omega)]; exact h0a j hj,
      ⟨n + 1, hlay6⟩, by rw [← hB6]; exact sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end

section
variable {σ : Type}

theorem shl3_add4 (nm : BitVec 64) (h : nm.toNat < 2 ^ 40) :
    (nm + 4) <<< (3 : BitVec 64).toNat = BitVec.ofNat 64 (8 * (nm.toNat + 4)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have e3 : (3 : BitVec 64).toNat = 3 := rfl
  have e4 : (4 : BitVec 64).toNat = 4 := rfl
  rw [e3, e4, Nat.mod_eq_of_lt (show nm.toNat + 4 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

/-- Push a fresh empty layer of mask `nm` over the stack at `q` (which represents `f`), then insert. -/
theorem specR_freshPutI {C : Ctx} (hok : CtxOK C) {H0 H : List (BitVec 64)} {s : AState} {Γ : Env} {M : Mem}
    {D : List MlS} (L n0 : Nat) (q nm a b : BitVec 64) (v : Bool) (f : BitVec 64 × BitVec 64 → Option Bool)
    (hD : hmM ∈ D ∧ hmI ∈ D ∧ hmD ∈ D ∧ hmN ∈ D ∧ hmC ∈ D ∧ hmO ∈ D ∧ hmT ∈ D ∧ hmZ ∈ D)
    (hN : Γ.get hmN = some nm) (hQ : Γ.get hmQ = some q) (hA : Γ.get hmA = some a) (hB : Γ.get hmB = some b)
    (hV : Γ.get hmV = some (boolW v)) (hnm : nm.toNat < 2 ^ 40) (hold : HLay L C H n0 H.length q f)
    (hLH : L ≤ H.length) (h0len : H0.length ≤ H.length) (h0a : ∀ j, j < L → H[j]? = H0[j]?) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ M D) (freshP C (putP C (.return (vv hmO)))) s (pure ())
      (PostHI C L H0 s f (a, b) v) := by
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
  refine specR_putI hok L n0 (cellA C H1.length) a b v f ⟨dM, dI, dD, dN, dC⟩
    (by rw [hΓ' _ (by decide)]; simp +decide [Env.get]) (by rw [hΓ' _ (by decide)]; simp +decide [Env.get, hA])
    (by rw [hΓ' _ (by decide)]; simp +decide [Env.get, hB]) (by rw [hΓ' _ (by decide)]; simp +decide [Env.get, hV])
    ?_ (by omega) (fun j hj => by rw [hagr j (by omega)]; exact h0a j hj)
  refine ⟨H1.length, nm, q, f, rfl, by omega, by omega, hnm, ⟨0, ?_⟩, ?_, ?_, ?_, fun i hi => ⟨0, [], ?_, rfl, fun _ _ _ => rfl⟩⟩
  · rw [hzg, ite_eq_right (by omega)]; exact g0
  · rw [hzg, ite_eq_right (by omega)]; exact g1
  · rw [hzg, ite_eq_right (by omega)]; exact g2
  · exact hlay_U (by omega) (hlay_agree (fun j _ hj => hagr j hj) hold)
  · rw [hzg, ite_eq_left (by omega)]

/-- **`hmemoInsert`**: the memo with `(a, b) ↦ v`, at the returned pointer. -/
theorem hmi_spec (C : Ctx) (hok : CtxOK C) (L : Nat) (a b : BitVec 64) (v : Bool) (H : List (BitVec 64))
    (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option Bool) (s : AState) (hm : HM L C H p f) (hLH : L ≤ H.length) :
    SpecR (σ := σ) (Pre (ctxH C H) s (hmiParams.zip [p, a, b, boolW v])) (hmiBody C) s (pure ())
      (PostHI C L H s f (a, b) v) := by
  have hnone : ∀ x, x ∈ hmiLocals → (ctxEnv (ctxH C H) ++ hmiParams.zip [p, a, b, boolW v]).get x = none :=
    Knot.params_none (ctxH C H) hmiLocals hmiParams _ (by decide) (by decide)
  refine specR_prologue (postHI_locals _ _ _ _ _ _ _) hnone ?_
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
    exact specR_freshPutI hok L 0 0 3 a b v f hD (by simp +decide [Env.get]) (by simp +decide [Env.get])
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
      exact specR_putI hok L k (cellA C o) a b v f ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1⟩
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
      exact specR_freshPutI hok L (k + 1) (cellA C o) (m <<< (3 : Nat) + 7) a b v f hD (by simp +decide [Env.get])
        (by simp +decide [Env.get]) (by simp +decide [Env.get, hmiParams, ctxEnv]) (by simp +decide [Env.get, hmiParams, ctxEnv])
        (by simp +decide [Env.get, hmiParams, ctxEnv]) (by rw [hnm]; omega) hl' hLH (Nat.le_refl _) (fun _ _ => rfl)

end

end ConPanqueque.T.WC
