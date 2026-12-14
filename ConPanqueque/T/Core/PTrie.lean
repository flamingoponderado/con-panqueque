import ConPanqueque.T.Core.HMemoW
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConRon.Bridge

/-!
# Persistent hash tries in the value heap

The hashed memos of `HMemo.lean` write their newest layer in place, so they keep only facts below a boundary
fixed before the memo's first insert: a walk that also holds its own blocks above that boundary (the env walk's
substitution arrays) would lose them at every insert. A *persistent trie* never writes an old cell: an insert
copies the path from the root (four words per level), so every fact about the image survives a prefix
extension, as with `MNodes` lists.

A trie of `n` levels at `p` is `0` (empty) or a block of four children; the child of a key at depth `j` is
digit `j` of its hash (`(hmHash a b >>> 2j) &&& 3`). Level `0` is a memo list (`MNodesW`), newest first.
-/

namespace ConPanqueque.T.WC

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big
open ConPanqueque.V.Enc

def ptP := ofString "ptp"
def ptA := ofString "pta"
def ptB := ofString "ptb"
def ptV := ofString "ptv"
def ptH := ofString "pth"
def ptN := ofString "ptn"
def ptC := ofString "ptc"
def ptR := ofString "ptr"
def ptQ := ofString "ptq"
def ptX := ofString "ptx"
def ptI := ofString "pti"
def fPtl := ofString "ptrieLookup"
def fPti := ofString "ptrieInsert"

/-- The child index of key `k` at depth `j`. -/
def ptDig (j : Nat) (k : BitVec 64 × BitVec 64) : Nat := ((hmHash k.1 k.2 >>> (2 * j)) &&& 3).toNat

theorem ptDig_lt (j : Nat) (k : BitVec 64 × BitVec 64) : ptDig j k < 4 := by
  unfold ptDig; rw [BitVec.toNat_and]
  have : (3 : BitVec 64).toNat = 3 := rfl
  rw [this]; have := Nat.and_le_right (n := (hmHash k.1 k.2 >>> (2 * j)).toNat) (m := 3); omega

/-- A trie of `n` levels at `p`, at depth `j`, representing `f`. -/
def PTW (C : Ctx) (H : List (BitVec 64)) : Nat → Nat → BitVec 64 →
    (BitVec 64 × BitVec 64 → Option (BitVec 64)) → Prop
  | _, 0, p, f => ∃ xs, MNodesW C H p xs ∧ ∀ k, f k = xs.lookup k
  | j, n + 1, p, f => (p = 0 ∧ ∀ k, f k = none) ∨ ∃ o, p = cellA C o ∧ o < C.HN ∧
      ∀ i, i < 4 → ∃ c g, H[o + i]? = some c ∧ PTW C H (j + 1) n c g ∧ ∀ k, ptDig j k = i → f k = g k

theorem ptw_zero (C : Ctx) (H : List (BitVec 64)) : ∀ j n, PTW C H j n 0 (fun _ => none)
  | _, 0 => ⟨[], rfl, fun _ => rfl⟩
  | _, _ + 1 => Or.inl ⟨rfl, fun _ => rfl⟩

theorem ptw_mono {C : Ctx} {H H' : List (BitVec 64)} (hp : H <+: H') :
    ∀ {j n p f}, PTW C H j n p f → PTW C H' j n p f
  | _, 0, p, _, ⟨xs, h1, h2⟩ => ⟨xs, mnodes_monoW hp p xs h1, h2⟩
  | _, _ + 1, _, _, Or.inl h => Or.inl h
  | _, _ + 1, _, _, Or.inr ⟨o, h1, h2, h3⟩ => Or.inr ⟨o, h1, h2, fun i hi =>
      let ⟨c, g, e1, e2, e3⟩ := h3 i hi; ⟨c, g, pfx_get hp e1, ptw_mono hp e2, e3⟩⟩

theorem ptw_H {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {j n p f}, PTW (ctxH C H') H j n p f → PTW C H j n p f
  | _, 0, _, _, ⟨xs, h1, h2⟩ => ⟨xs, mnodes_HW h1, h2⟩
  | _, _ + 1, _, _, Or.inl h => Or.inl h
  | _, _ + 1, _, _, Or.inr ⟨o, h1, h2, h3⟩ => Or.inr ⟨o, h1, h2, fun i hi =>
      let ⟨c, g, e1, e2, e3⟩ := h3 i hi; ⟨c, g, e1, ptw_H e2, e3⟩⟩

theorem ptw_toH {C : Ctx} {H H' : List (BitVec 64)} :
    ∀ {j n p f}, PTW C H j n p f → PTW (ctxH C H') H j n p f
  | _, 0, _, _, ⟨xs, h1, h2⟩ => ⟨xs, mnodes_toHW h1, h2⟩
  | _, _ + 1, _, _, Or.inl h => Or.inl h
  | _, _ + 1, _, _, Or.inr ⟨o, h1, h2, h3⟩ => Or.inr ⟨o, h1, h2, fun i hi =>
      let ⟨c, g, e1, e2, e3⟩ := h3 i hi; ⟨c, g, e1, ptw_toH e2, e3⟩⟩

/-- The child's address. -/
theorem pt_child_addr (C : Ctx) (o : Nat) (x : BitVec 64) (hx : x.toNat < 4) :
    cellA C o + x <<< (3 : Nat) = cellA C (o + x.toNat) := by
  rw [hm_cellA_add, ← hm_shl3 x.toNat (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem pt_hash_shr (a b : BitVec 64) (j : Nat) :
    hmHash a b >>> (2 * j) >>> (2 : Nat) = hmHash a b >>> (2 * (j + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2


/-! ## Lookup -/

def ptlParams : List MlS := [ptP, ptA, ptB, ptH, ptN]
def ptlLocals : List MlS := [ptC, ptR]

def ptlCore : ProgHOL 64 :=
  .ite (.cmp .equal (vv ptP) (.const 0)) (.return (.const 0))
  (.ite (.cmp .equal (vv ptN) (.const 0))
    (.seq (.call (some (some (.local, ptR), none)) fMl [vv ptP, vv ptA, vv ptB]) (.return (vv ptR)))
  (.seq (.assign .local ptC (.load .one (.op .add [vv ptP, .shift .lsl (.op .and [vv ptH, .const 3]) (.const 3)])))
  (.seq (.call (some (some (.local, ptR), none)) fPtl
      [vv ptC, vv ptA, vv ptB, .shift .lsr (vv ptH) (.const 2), .op .sub [vv ptN, .const 1]])
    (.return (vv ptR)))))

def ptlBody : ProgHOL 64 := prologue ptlLocals ptlCore

section
variable {σ : Type}

theorem ptl_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ptlLocals → (ctxEnv C ++ ptlParams.zip vals).get x = none :=
  Knot.params_none C ptlLocals ptlParams vals (by decide) (by decide)

/-- **`ptrieLookup`**: the trie's lookup as `optWG id`, nothing else changes. -/
theorem ptl_spec (C : Ctx) (hok : CtxOK C)
    (hcl : C.code.lookup fMl = some (mlParams.map (fun p => (p, ShapeHOL.one)), mlBody, .one))
    (hc : C.code.lookup fPtl = some (ptlParams.map (fun p => (p, ShapeHOL.one)), ptlBody, .one))
    (a b : BitVec 64) :
    ∀ (n j : Nat) (H : List (BitVec 64)) (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option (BitVec 64)) (s : AState),
      n < 2 ^ 64 → PTW C H j n p f →
      SpecR (σ := σ) (Pre (ctxH C H) s (ptlParams.zip [p, a, b, hmHash a b >>> (2 * j), BitVec.ofNat 64 n])) ptlBody s
        (pure (f (a, b))) (PostWVW (ctxH C H) s) := by
  intro n
  induction n with
  | zero =>
    intro j H p f s _ hp
    obtain ⟨xs, hxs, hf⟩ := hp
    rw [hf]
    refine specR_prologue (postWV_localsW _ _) (ptl_none _ _) ?_
    unfold ptlCore
    by_cases hp0 : p = 0
    · subst hp0
      have hxs0 : xs = [] := by
        cases xs with
        | nil => rfl
        | cons x _ =>
          obtain ⟨⟨_, _⟩, _⟩ := x
          obtain ⟨o, _, hpo, hoN, _⟩ := hxs
          exact absurd hpo.symm (ExSP.cellA_ne0 C hok o hoN)
      subst hxs0
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ptlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ptlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hp0)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ptlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_congr (m' := (pure (xs.lookup (a, b)) : AM (Option (BitVec 64))) >>= fun r => pure r) (by simp) ?_
    refine specR_callNIH (C := ctxH C H) ptR fMl mlParams [vv ptP, vv ptA, vv ptB] mlBody [p, a, b]
      (by decide) rfl (by decide) hcl
      ⟨by simp +decide [sev, Env.get, ptlParams, ctxEnv], by simp +decide [sev, Env.get, ptlParams, ctxEnv],
        by simp +decide [sev, Env.get, ptlParams, ctxEnv], trivial⟩
      (PostWVW (ctxH C H) s) (fun r w s' H' => w = optWG id r ∧ s' = s ∧ H' = H)
      (fun r w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, h1, rfl⟩, by subst h1; exact h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu mlParams _ rfl hlk)
        (ml_specW C hok hcl a b xs p H s (mnodes_toHW hxs)))
      (fun r w s' H' _ ⟨hw, hs', hH'⟩ => ?_)
    subst hw hs' hH'
    exact specR_returnI _ (optWG id r) (by simp [sev, Env.get]) (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro j H p f s hn hp
    refine specR_prologue (postWV_localsW _ _) (ptl_none _ _) ?_
    unfold ptlCore
    rcases hp with ⟨hp0, hf⟩ | ⟨o, hpo, hoN, hch⟩
    · subst hp0
      rw [hf]
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ptlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      exact specR_returnI _ 0 rfl (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    subst hpo
    have hne := ExSP.cellA_ne0 C hok o hoN
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ptlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
      (fun h => absurd rfl h) (fun _ => ?_)
    have hn0 : BitVec.ofNat 64 (n + 1) ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ptlParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn0)
      (fun h => absurd rfl h) (fun _ => ?_)
    have hdl := ptDig_lt j (a, b)
    obtain ⟨c, g, hc0, hpc, hfg⟩ := hch (ptDig j (a, b)) hdl
    have hlay := hok.heapLay
    refine specR_fact (fun t ht => inv_heapLen ht) (fun hHN => ?_)
    have hHN' : H.length ≤ C.HN := hHN
    have hlt : o + ptDig j (a, b) < H.length := (List.getElem?_eq_some_iff.mp hc0).1
    refine UD.specR_heapLoadI' (C := ctxH C H) ptC
      (.op .add [vv ptP, .shift .lsl (.op .and [vv ptH, .const 3]) (.const 3)]) (o + ptDig j (a, b)) c hc0 (by decide)
      (by
        simp +decide [sev, Env.get, ptlParams, ctxEnv]
        exact pt_child_addr C o _ hdl) ?_
    rw [hfg (a, b) rfl]
    refine specR_congr (m' := (pure (g (a, b)) : AM (Option (BitVec 64))) >>= fun r => pure r) (by simp) ?_
    refine specR_callNIH (C := ctxH C H) ptR fPtl ptlParams
      [vv ptC, vv ptA, vv ptB, .shift .lsr (vv ptH) (.const 2), .op .sub [vv ptN, .const 1]] ptlBody
      [c, a, b, hmHash a b >>> (2 * (j + 1)), BitVec.ofNat 64 n] (by decide) rfl (by decide) hc
      ⟨by simp +decide [sev, Env.get], by simp +decide [sev, Env.get, ptlParams, ctxEnv],
        by simp +decide [sev, Env.get, ptlParams, ctxEnv],
        by simp +decide [sev, Env.get, ptlParams, ctxEnv]; exact pt_hash_shr a b j,
        by simp +decide [sev, Env.get, ptlParams, ctxEnv]; exact Ex.ofNat_succ_sub_one _, trivial⟩
      (PostWVW (ctxH C H) s) (fun r w s' H' => w = optWG id r ∧ s' = s ∧ H' = H)
      (fun r w s' st ⟨h1, h2, h3⟩ => ⟨H, List.prefix_refl _, ⟨h2, h1, rfl⟩, by subst h1; exact h3⟩)
      (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ptlParams _ rfl hlk)
        (ih (j + 1) H c g s (by omega) hpc))
      (fun r w s' H' _ ⟨hw, hs', hH'⟩ => ?_)
    subst hw hs' hH'
    exact specR_returnI _ (optWG id r) (by simp [sev, Env.get]) (fun t ht => ⟨rfl, rfl, sr_of_eq ht.sr rfl rfl rfl rfl⟩)

end


/-! ## Insert: copy the path -/

def ptiParams : List MlS := [ptP, ptA, ptB, ptV, ptH, ptN]
def ptiLocals : List MlS := [ptC, ptR, ptQ, ptX, ptI]

/-- Cell `k` of the fresh node `ptQ` gets cell `k` of `ptP`. -/
def ptCp (k : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.assign .local ptX (.load .one (.op .add [vv ptP, .const (BitVec.ofNat 64 (8 * k))])))
    (.seq (.store (.op .add [vv ptQ, .const (BitVec.ofNat 64 (8 * k))]) (vv ptX)) rest)

def ptZ (k : Nat) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.store (.op .add [vv ptQ, .const (BitVec.ofNat 64 (8 * k))]) (.const 0)) rest

def ptTail : ProgHOL 64 :=
  .seq (.store (.op .add [vv ptQ, .shift .lsl (vv ptI) (.const 3)]) (vv ptR)) (.return (vv ptQ))

/-- Recurse into the child `ptC`, then a fresh node: the old one's cells (or zeros), the new child. -/
def ptiK (C : Ctx) (z : Bool) : ProgHOL 64 :=
  .seq (.call (some (some (.local, ptR), none)) fPti
      [vv ptC, vv ptA, vv ptB, vv ptV, .shift .lsr (vv ptH) (.const 2), .op .sub [vv ptN, .const 1]])
  (allocP C ptQ (.const 32)
    (if z then ptZ 0 (ptZ 1 (ptZ 2 (ptZ 3 ptTail))) else ptCp 0 (ptCp 1 (ptCp 2 (ptCp 3 ptTail)))))

def ptiCore (C : Ctx) : ProgHOL 64 :=
  .ite (.cmp .equal (vv ptN) (.const 0)) (mlInsP C ptQ (vv ptA) (vv ptB) (vv ptV) (vv ptP) (.return (vv ptQ)))
  (.seq (.assign .local ptI (.op .and [vv ptH, .const 3]))
  (.ite (.cmp .equal (vv ptP) (.const 0)) (.seq (.assign .local ptC (.const 0)) (ptiK C true))
    (.seq (.assign .local ptC (.load .one (.op .add [vv ptP, .shift .lsl (vv ptI) (.const 3)]))) (ptiK C false))))

def ptiBody (C : Ctx) : ProgHOL 64 := prologue ptiLocals (ptiCore C)

section
variable {σ : Type}

/-- The insert's answer: the new trie, past a prefix extension. -/
def PostPI (C : Ctx) (H : List (BitVec 64)) (s : AState) (j n : Nat) (f : BitVec 64 × BitVec 64 → Option (BitVec 64))
    (k : BitVec 64 × BitVec 64) (v : BitVec 64) (_ : Unit) (w : BitVec 64) (s' : AState) (st : PState σ) : Prop :=
  s' = s ∧ ∃ H', H <+: H' ∧ PTW C H' j n w (hmUpdW f k v) ∧ SR (ctxH C H') s st

theorem postPI_locals (C : Ctx) (H : List (BitVec 64)) (s : AState) (j n : Nat)
    (f : BitVec 64 × BitVec 64 → Option (BitVec 64)) (k : BitVec 64 × BitVec 64) (v : BitVec 64) :
    ∀ a w s' (st : PState σ) (Lc : HolFiniteMapExact MlS (ValueHOL 64)),
    PostPI C H s j n f k v a w s' st → PostPI C H s j n f k v a w s' { st with locals := Lc } :=
  fun _ _ _ _ _ ⟨h1, H', h2, h3, h4⟩ => ⟨h1, H', h2, h3, sr_of_eq h4 rfl rfl rfl rfl⟩

theorem pti_none (C : Ctx) (vals : List (BitVec 64)) :
    ∀ x, x ∈ ptiLocals → (ctxEnv C ++ ptiParams.zip vals).get x = none :=
  Knot.params_none C ptiLocals ptiParams vals (by decide) (by decide)

/-- The fresh node's cells below `k` are written. -/
def NodeK (H1 B : List (BitVec 64)) (wv : Nat → BitVec 64) (k : Nat) : Prop :=
  H1 <+: B ∧ B.length = H1.length + 4 ∧ ∀ i, i < k → B[H1.length + i]? = some (wv i)

theorem nodeK_set {H1 B : List (BitVec 64)} {wv : Nat → BitVec 64} {k : Nat} (h : NodeK H1 B wv k) (hk : k < 4) :
    NodeK H1 (B.set (H1.length + k) (wv k)) wv (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨prefix_set_ge h1 _ (by omega) _, by simp [h2], fun i hi => ?_⟩
  by_cases e : i = k
  · subst e; rw [List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_ne (by omega)]; exact h3 i (by omega)

theorem pt_off (C : Ctx) (o k : Nat) : cellA C o + BitVec.ofNat 64 (8 * k) = cellA C (o + k) :=
  (hm_cellA_add C o k).symm

/-- One zero store. -/
theorem specR_ptZI {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {H1 B : List (BitVec 64)} {wv : Nat → BitVec 64}
    (k : Nat) (hk : k < 4) (hz : wv k = 0) (hq : Γ.get ptQ = some (cellA C H1.length)) (hn : NodeK H1 B wv k)
    (hc : ∀ B', NodeK H1 B' wv (k + 1) → SpecR (Inv (ctxH C B') s Γ [] D) rest s m R) :
    SpecR (Inv (ctxH C B) s Γ [] D) (ptZ k rest) s m R := by
  unfold ptZ
  refine specR_heapStoreI (ctxOK_H hok _) _ _ (H1.length + k) (by show _ < B.length; rw [hn.2.1]; omega) (wv k)
    (by simp [sev, hq]; exact pt_off C _ k) (by simp [sev, hz]) ?_
  exact hc _ (nodeK_set hn hk)

/-- One copied cell. -/
theorem specR_ptCpI {α : Type} {C : Ctx} (hok : CtxOK C) {s : AState} {Γ : Env} {D : List MlS} {rest : ProgHOL 64}
    {m : AM α} {R : α → BitVec 64 → AState → PState σ → Prop} {H1 B : List (BitVec 64)} {wv : Nat → BitVec 64}
    (o k : Nat) (hk : k < 4) (hD : ptX ∈ D) (hp : Γ.get ptP = some (cellA C o)) (ho : o + 4 ≤ H1.length)
    (hw : H1[o + k]? = some (wv k)) (hq : Γ.get ptQ = some (cellA C H1.length)) (hn : NodeK H1 B wv k)
    (hc : ∀ B' Γ', NodeK H1 B' wv (k + 1) → (∀ y, y ≠ ptX → Γ'.get y = Γ.get y) →
      SpecR (Inv (ctxH C B') s Γ' [] D) rest s m R) :
    SpecR (Inv (ctxH C B) s Γ [] D) (ptCp k rest) s m R := by
  unfold ptCp
  refine UD.specR_heapLoadI' (C := ctxH C B) ptX _ (o + k) (wv k) (by show B[o + k]? = _; exact pfx_get hn.1 hw) hD
    (by simp [sev, hp]; exact pt_off C o k) ?_
  refine specR_heapStoreI (ctxOK_H hok _) _ _ (H1.length + k) (by show _ < B.length; rw [hn.2.1]; omega) (wv k)
    (by simp [sev, Env.get, hq, show ptQ ≠ ptX by decide]; exact pt_off C _ k) (by simp [sev, Env.get]) ?_
  exact hc _ _ (nodeK_set hn hk) (fun y hy => by simp [Env.get, hy])

end


section
variable {σ : Type}

theorem hmUpdW_cons (f : BitVec 64 × BitVec 64 → Option (BitVec 64)) (xs : List ((BitVec 64 × BitVec 64) × BitVec 64))
    (hf : ∀ k, f k = xs.lookup k) (kk : BitVec 64 × BitVec 64) (v : BitVec 64) :
    ∀ k, hmUpdW f kk v k = ((kk, v) :: xs).lookup k := by
  intro k
  unfold hmUpdW
  by_cases e : k = kk
  · subst e; simp [List.lookup]
  · rw [ite_eq_right e, hf]
    have : (k == kk) = false := by simpa using e
    simp only [List.lookup, this]

/-- The spec of the recursive call, at `n` levels. -/
def PtiRec (C : Ctx) (a b v : BitVec 64) (n : Nat) : Prop :=
  ∀ (j : Nat) (H : List (BitVec 64)) (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option (BitVec 64)) (s : AState),
    PTW C H j n p f →
    SpecR (σ := σ) (Pre (ctxH C H) s (ptiParams.zip [p, a, b, v, hmHash a b >>> (2 * j), BitVec.ofNat 64 n]))
      (ptiBody C) s (pure ()) (PostPI C H s j n f (a, b) v)

theorem specR_ptiKI (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fPti = some (ptiParams.map (fun p => (p, ShapeHOL.one)), ptiBody C, .one))
    (a b v : BitVec 64) (n : Nat) (ih : PtiRec (σ := σ) C a b v n) (z : Bool) (o j : Nat) (H : List (BitVec 64))
    (s : AState) (Γ : Env) (p : BitVec 64) (f : BitVec 64 × BitVec 64 → Option (BitVec 64))
    (gs : Nat → BitVec 64 × BitVec 64 → Option (BitVec 64))
    (hold : ∀ i, i < 4 → PTW C H (j + 1) n (if z then 0 else (H[o + i]?).getD 0) (gs i) ∧
      (z = false → (H[o + i]?).isSome) ∧ ∀ k, ptDig j k = i → f k = gs i k)
    (hP : Γ.get ptP = some p) (hPo : z = false → p = cellA C o) (hA : Γ.get ptA = some a) (hB : Γ.get ptB = some b)
    (hV : Γ.get ptV = some v) (hH : Γ.get ptH = some (hmHash a b >>> (2 * j)))
    (hN : Γ.get ptN = some (BitVec.ofNat 64 (n + 1)))
    (hI : Γ.get ptI = some ((hmHash a b >>> (2 * j)) &&& 3))
    (hC : Γ.get ptC = some (if z then 0 else (H[o + ptDig j (a, b)]?).getD 0)) :
    SpecR (σ := σ) (Inv (ctxH C H) s Γ [] (ctxLocals ++ ptiLocals)) (ptiK C z) s (pure ())
      (PostPI C H s j (n + 1) f (a, b) v) := by
  have hdl := ptDig_lt j (a, b)
  generalize hdg : ptDig j (a, b) = dg at hdl hC
  obtain ⟨hpc, _, hfg⟩ := hold dg hdl
  unfold ptiK
  refine specR_congr (m' := (pure () : AM Unit) >>= fun _ => pure ()) (by simp) ?_
  refine specR_callNIH (C := ctxH C H) ptR fPti ptiParams
    [vv ptC, vv ptA, vv ptB, vv ptV, .shift .lsr (vv ptH) (.const 2), .op .sub [vv ptN, .const 1]] (ptiBody C)
    [if z then 0 else (H[o + dg]?).getD 0, a, b, v, hmHash a b >>> (2 * (j + 1)), BitVec.ofNat 64 n]
    (by decide) rfl (by decide) hc
    ⟨by simp [sev, hC], by simp [sev, hA], by simp [sev, hB], by simp [sev, hV],
      by simp [sev, hH]; exact pt_hash_shr a b j, by simp [sev, hN]; exact Ex.ofNat_succ_sub_one _, trivial⟩
    (PostPI C H s (j + 1) n (gs dg) (a, b) v)
    (fun _ w s' H' => s' = s ∧ PTW C H' (j + 1) n w (hmUpdW (gs dg) (a, b) v))
    (fun _ w s' st ⟨h1, H', h2, h3, h4⟩ => ⟨H', h2, ⟨h1, h3⟩, by subst h1; exact h4⟩)
    (fun u hu _ hlk => Knot.specR_of_pre u (pre_of_lookups hu ptiParams _ rfl hlk) (ih (j + 1) H _ (gs dg) s hpc))
    (fun _ w' s' H2 hp2 ⟨hs', hw'⟩ => ?_)
  subst s'
  have hp2' : H <+: H2 := hp2
  have hlay := hok.heapLay
  refine specR_allocI (C := ctxH C H2) ptQ (.const 32) 4 (by omega) (by decide) (fun _ => rfl)
    (fun H3 ws hp3 hws hroom => ?_)
  have hp3' : H2 <+: H3 := hp3
  have hroom' : H3.length + 4 ≤ C.HN := hroom
  have hpH3 : H <+: H3 := hp2'.trans hp3'
  change SpecR (Inv (ctxH C (H3 ++ ws)) s ((ptQ, cellA C H3.length) :: (ptR, w') :: Γ) [] _) _ _ _ _
  let wv : Nat → BitVec 64 := fun i => if z then 0 else (H[o + i]?).getD 0
  have hn0 : NodeK H3 (H3 ++ ws) wv 0 := ⟨List.prefix_append _ _, by simp [hws], fun _ h => absurd h (by omega)⟩
  -- the tail, once the four cells are written
  have htail : ∀ B4 Γ', NodeK H3 B4 wv 4 → (∀ y, y ≠ ptX → Γ'.get y = Env.get ((ptQ, cellA C H3.length) :: (ptR, w') :: Γ) y) →
      SpecR (σ := σ) (Inv (ctxH C B4) s Γ' [] (ctxLocals ++ ptiLocals)) ptTail s (pure ())
        (PostPI C H s j (n + 1) f (a, b) v) := by
    intro B4 Γ' hn4 hΓ'
    have gQ : Γ'.get ptQ = some (cellA C H3.length) := by rw [hΓ' ptQ (by decide)]; simp +decide [Env.get]
    have gR : Γ'.get ptR = some w' := by rw [hΓ' ptR (by decide)]; simp +decide [Env.get]
    have gI : Γ'.get ptI = some ((hmHash a b >>> (2 * j)) &&& 3) := by rw [hΓ' ptI (by decide)]; simp +decide [Env.get, hI]
    unfold ptTail
    refine specR_heapStoreI (ctxOK_H hok _) _ _ (H3.length + dg) (by show _ < B4.length; rw [hn4.2.1]; omega) w'
      (by
        simp [sev, gQ, gI]
        exact (pt_child_addr C H3.length _ (by rw [← hdg] at hdl; exact hdl)).trans (by rw [← hdg]; rfl))
      (by simp [sev, gR]) ?_
    refine specR_returnI _ (cellA C H3.length) (by simp [sev, gQ]) (fun t ht => ⟨rfl, _, ?_, ?_, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
    · exact hpH3.trans (prefix_set_ge hn4.1 _ (by omega) _)
    · have hpB : H3 <+: B4.set (H3.length + dg) w' := prefix_set_ge hn4.1 _ (by omega) _
      refine Or.inr ⟨H3.length, rfl, by omega, fun i hi => ?_⟩
      by_cases e : i = dg
      · subst e
        refine ⟨w', hmUpdW (gs i) (a, b) v, by rw [List.getElem?_set_self (by show _ < B4.length; rw [hn4.2.1]; omega)],
          ptw_mono (hp3'.trans hpB) hw', fun k hk => ?_⟩
        unfold hmUpdW
        by_cases ek : k = (a, b)
        · rw [ite_eq_left ek, ite_eq_left ek]
        · rw [ite_eq_right ek, ite_eq_right ek]; exact hfg k hk
      · obtain ⟨hpi, _, hfi⟩ := hold i hi
        refine ⟨wv i, gs i, ?_, ptw_mono (hpH3.trans hpB) hpi, fun k hk => ?_⟩
        · rw [List.getElem?_set_ne (by omega)]; exact hn4.2.2 i hi
        · have ek : k ≠ (a, b) := by intro x; subst x; exact e (hk.symm.trans hdg)
          unfold hmUpdW; rw [ite_eq_right ek]; exact hfi k hk
  cases z with
  | true =>
    simp only [ite_true]
    refine specR_ptZI hok 0 (by decide) rfl (by simp +decide [Env.get]) hn0 (fun B1 h1 => ?_)
    refine specR_ptZI hok 1 (by decide) rfl (by simp +decide [Env.get]) h1 (fun B2 h2 => ?_)
    refine specR_ptZI hok 2 (by decide) rfl (by simp +decide [Env.get]) h2 (fun B3 h3 => ?_)
    refine specR_ptZI hok 3 (by decide) rfl (by simp +decide [Env.get]) h3 (fun B4 h4 => ?_)
    exact htail B4 _ h4 (fun _ _ => rfl)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hP' : p = cellA C o := hPo rfl
    have hgP : ∀ Γ' : Env, (∀ y, y ≠ ptX → Γ'.get y = Env.get ((ptQ, cellA C H3.length) :: (ptR, w') :: Γ) y) →
        Γ'.get ptP = some (cellA C o) := fun Γ' h => by rw [h ptP (by decide)]; simp +decide [Env.get, hP, hP']
    have hgQ : ∀ Γ' : Env, (∀ y, y ≠ ptX → Γ'.get y = Env.get ((ptQ, cellA C H3.length) :: (ptR, w') :: Γ) y) →
        Γ'.get ptQ = some (cellA C H3.length) := fun Γ' h => by rw [h ptQ (by decide)]; simp +decide [Env.get]
    have hcell : ∀ i, i < 4 → H3[o + i]? = some (wv i) := by
      intro i hi
      obtain ⟨_, hs, _⟩ := hold i hi
      have hs' := hs rfl
      obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hs'
      rw [pfx_get hpH3 hc']; simp [wv, hc']
    have ho4 : o + 4 ≤ H3.length := by
      have := hcell 3 (by decide); have := (List.getElem?_eq_some_iff.mp this).1; omega
    have e0 : ∀ y, y ≠ ptX → Env.get ((ptQ, cellA C H3.length) :: (ptR, w') :: Γ) y =
        Env.get ((ptQ, cellA C H3.length) :: (ptR, w') :: Γ) y := fun _ _ => rfl
    refine specR_ptCpI hok o 0 (by decide) (by decide) (hgP _ e0) ho4 (hcell 0 (by decide)) (hgQ _ e0) hn0
      (fun B1 Γ1 h1 g1 => ?_)
    refine specR_ptCpI hok o 1 (by decide) (by decide) (hgP _ g1) ho4 (hcell 1 (by decide)) (hgQ _ g1) h1
      (fun B2 Γ2 h2 g2 => ?_)
    have g2' : ∀ y, y ≠ ptX → Γ2.get y = Env.get ((ptQ, cellA C H3.length) :: (ptR, w') :: Γ) y :=
      fun y hy => (g2 y hy).trans (g1 y hy)
    refine specR_ptCpI hok o 2 (by decide) (by decide) (hgP _ g2') ho4 (hcell 2 (by decide)) (hgQ _ g2') h2
      (fun B3 Γ3 h3 g3 => ?_)
    have g3' : ∀ y, y ≠ ptX → Γ3.get y = Env.get ((ptQ, cellA C H3.length) :: (ptR, w') :: Γ) y :=
      fun y hy => (g3 y hy).trans (g2' y hy)
    refine specR_ptCpI hok o 3 (by decide) (by decide) (hgP _ g3') ho4 (hcell 3 (by decide)) (hgQ _ g3') h3
      (fun B4 Γ4 h4 g4 => ?_)
    exact htail B4 Γ4 h4 (fun y hy => (g4 y hy).trans (g3' y hy))

end


section
variable {σ : Type}

/-- **`ptrieInsert`**: the trie with `(a, b) ↦ v`, at the returned pointer, past a prefix extension. -/
theorem pti_spec (C : Ctx) (hok : CtxOK C)
    (hc : C.code.lookup fPti = some (ptiParams.map (fun p => (p, ShapeHOL.one)), ptiBody C, .one))
    (a b v : BitVec 64) : ∀ n, n < 2 ^ 64 → PtiRec (σ := σ) C a b v n := by
  intro n
  induction n with
  | zero =>
    intro _ j H p f s hp
    obtain ⟨xs, hxs, hf⟩ := hp
    refine specR_prologue (postPI_locals _ _ _ _ _ _ _ _) (pti_none _ _) ?_
    unfold ptiCore
    refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ptiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
      (fun _ => ?_) (fun h => absurd h (by decide))
    refine specR_mlInsIW hok ptQ (vv ptA) (vv ptB) (vv ptV) (vv ptP) a b p v xs (by decide)
      (fun _ => by simp +decide [sev, Env.get, ptiParams, ctxEnv]) (fun _ => by simp +decide [sev, Env.get, ptiParams, ctxEnv])
      (fun _ => by simp +decide [sev, Env.get, ptiParams, ctxEnv]) (fun _ => by simp +decide [sev, Env.get, ptiParams, ctxEnv])
      hxs (fun H' o hp' hm' => ?_)
    exact specR_returnI _ (cellA C o) (by simp +decide [sev, Env.get])
      (fun t ht => ⟨rfl, H', hp', ⟨_, hm', hmUpdW_cons f xs hf (a, b) v⟩, sr_of_eq ht.sr rfl rfl rfl rfl⟩)
  | succ n ih =>
    intro hn j H p f s hp
    have ih' := ih (by omega)
    refine specR_prologue (postPI_locals _ _ _ _ _ _ _ _) (pti_none _ _) ?_
    unfold ptiCore
    have hn0 : BitVec.ofNat 64 (n + 1) ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ptiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hn0)
      (fun h => absurd rfl h) (fun _ => ?_)
    refine specR_assignI ptI _ ((hmHash a b >>> (2 * j)) &&& 3) (by decide)
      (by simp +decide [sev, Env.get, ptiParams, ctxEnv]) ?_
    rcases hp with ⟨hp0, hf⟩ | ⟨o, hpo, hoN, hch⟩
    · subst hp0
      refine specR_ifI _ 1 (by simp +decide [sev, Env.get, ptiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL])
        (fun _ => ?_) (fun h => absurd h (by decide))
      refine specR_assignI ptC (.const 0) 0 (by decide) rfl ?_
      exact specR_ptiKI C hok hc a b v n ih' true 0 j H s _ 0 f (fun _ _ => none)
        (fun i _ => ⟨ptw_zero C H (j + 1) n, fun h => absurd h (by decide), fun k _ => hf k⟩)
        (by simp +decide [Env.get, ptiParams, ctxEnv]) (fun h => absurd h (by decide))
        (by simp +decide [Env.get, ptiParams, ctxEnv]) (by simp +decide [Env.get, ptiParams, ctxEnv])
        (by simp +decide [Env.get, ptiParams, ctxEnv]) (by simp +decide [Env.get, ptiParams, ctxEnv])
        (by simp +decide [Env.get, ptiParams, ctxEnv]) (by simp +decide [Env.get, ptiParams, ctxEnv])
        (by simp +decide [Env.get, ptiParams, ctxEnv])
    · subst hpo
      have hne := ExSP.cellA_ne0 C hok o hoN
      refine specR_ifI _ 0 (by simp +decide [sev, Env.get, ptiParams, ctxEnv, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne)
        (fun h => absurd rfl h) (fun _ => ?_)
      -- the children as functions
      have hch' : ∀ i, i < 4 → ∃ g, PTW C H (j + 1) n ((H[o + i]?).getD 0) g ∧ (H[o + i]?).isSome ∧
          ∀ k, ptDig j k = i → f k = g k := by
        intro i hi
        obtain ⟨c, g, e1, e2, e3⟩ := hch i hi
        exact ⟨g, by rw [e1]; exact e2, by rw [e1]; rfl, e3⟩
      let gs : Nat → BitVec 64 × BitVec 64 → Option (BitVec 64) := fun i =>
        if h : i < 4 then Classical.choose (hch' i h) else fun _ => none
      have hgs : ∀ i (hi : i < 4), PTW C H (j + 1) n ((H[o + i]?).getD 0) (gs i) ∧ (H[o + i]?).isSome ∧
          ∀ k, ptDig j k = i → f k = gs i k := by
        intro i hi
        have := Classical.choose_spec (hch' i hi)
        simp only [gs, dif_pos hi]; exact this
      have hdl := ptDig_lt j (a, b)
      obtain ⟨_, hsome, _⟩ := hgs _ hdl
      obtain ⟨c, hc0⟩ := Option.isSome_iff_exists.mp hsome
      refine UD.specR_heapLoadI' (C := ctxH C H) ptC (.op .add [vv ptP, .shift .lsl (vv ptI) (.const 3)])
        (o + ptDig j (a, b)) c hc0 (by decide)
        (by simp +decide [sev, Env.get, ptiParams, ctxEnv]; exact pt_child_addr C o _ hdl) ?_
      exact specR_ptiKI C hok hc a b v n ih' false o j H s _ (cellA C o) f gs
        (fun i hi => let h := hgs i hi; ⟨h.1, fun _ => h.2.1, h.2.2⟩)
        (by simp +decide [Env.get, ptiParams, ctxEnv]) (fun _ => rfl)
        (by simp +decide [Env.get, ptiParams, ctxEnv]) (by simp +decide [Env.get, ptiParams, ctxEnv])
        (by simp +decide [Env.get, ptiParams, ctxEnv]) (by simp +decide [Env.get, ptiParams, ctxEnv])
        (by simp +decide [Env.get, ptiParams, ctxEnv]) (by simp +decide [Env.get, ptiParams, ctxEnv])
        (by simp +decide [Env.get, ptiParams, ctxEnv, hc0])

end

end ConPanqueque.T.WC
