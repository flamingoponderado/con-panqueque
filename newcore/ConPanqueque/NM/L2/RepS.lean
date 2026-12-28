import ConPanqueque.NM.L2.RepN

/-!
# NM/L2/RepS: the packed state and the global relation `Rep` (U8, L2b)

* `TabMap`: a table of `L2/PTab` as a map (`TabMap.get`, `TabMap.put`, `TabMap.empty`).
* `PC`: **the packed caches**; `RepCa`: they hold the caches of L2a (`Caches`, `Tabs`), each
  through its own relation: `RepM` (the frames' memo cells with `T_EV`, `T_TYT`), `TabMap`
  (`T_TYI`, `T_CHKM`, `T_GUARD`), `ColRep` (the columns of the value rows and the direct-mapped
  arrays).  The pair caches are held as their hit functions (see the note at `PC`).
* `RepCa.put*`, `RepCa.evPut`, `RepCa.tytPut`: **every cache write re-establishes `RepCa`**
  (the frame rule inside the caches: a write to one cache keeps every other one).
* `PS`, `Rep`: **the packed state and the global relation**, the conjunction of `RepV`, `RepF`,
  `RepN`, `RepCt` and `RepCa`.
* `Rep.cache`: **the frame rule for a cache write**; `Rep.liftV`, `Rep.liftF`: **the frame rule
  for the two stores**: a primitive of the value store (of the frame store) that refines its
  L2a counterpart, run on the packed state, re-establishes `Rep` (the columns and the memo
  cells of new rows are written as zero: `PC.fit`).
* `internS`, `mkAppS`, `frCommitS`, `frForS` with `internS_ok`, `mkAppS_ok`, `frCommitS_ok`,
  `frForS_ok`: the four store primitives on the packed state.
* `RepCa.empty`, `Rep.reset`: the caches after `region_reset` (`10_store.pk:482-509` at
  nm-pancake 552abcc).
-/

namespace NM.L2
open ConLeche

/-! ## A table as a map -/

section TabMap
variable {κ ν : Type} [DecidableEq κ]

/-- **The table holds the map `g`.** -/
def TabMap (home : Nat → κ → Nat) (slots : List (Option (κ × ν))) (g : κ → Option ν) : Prop :=
  ∃ L, TabOK home slots L ∧ ∀ k, assoc k L = g k

theorem TabMap.get {home : Nat → κ → Nat} {slots : List (Option (κ × ν))} {g : κ → Option ν}
    (h : TabMap home slots g) (k : κ) : tabGetP home slots k = g k := by
  obtain ⟨L, hL, hg⟩ := h
  rw [tabGetP_eq hL, hg]

theorem TabMap.put {home : Nat → κ → Nat} (hh : ∀ n k, 0 < n → home n k < n) {maxn : Nat}
    {slots slots' : List (Option (κ × ν))} {g g' : κ → Option ν} (h : TabMap home slots g)
    {k : κ} {v : ν} (hp : tabPutP home maxn slots k v = .ok slots')
    (hg' : ∀ k', g' k' = if k = k' then some v else g k') : TabMap home slots' g' := by
  obtain ⟨L, hL, hg⟩ := h
  refine ⟨_, tabPutP_ok hh hL hp, fun k' => ?_⟩
  rw [assoc, hg']
  split
  · rfl
  · exact hg k'

theorem TabMap.congr {home : Nat → κ → Nat} {slots : List (Option (κ × ν))} {g g' : κ → Option ν}
    (h : TabMap home slots g) (hg : ∀ k, g k = g' k) : TabMap home slots g' := by
  obtain rfl : g = g' := funext hg
  exact h

theorem TabMap.empty {home : Nat → κ → Nat} (hh : ∀ n k, 0 < n → home n k < n) {n : Nat}
    (hn : 2 ≤ n) : TabMap home (List.replicate n (none : Option (κ × ν))) (fun _ => none) :=
  ⟨[], TabOK.empty hh hn, fun _ => rfl⟩

end TabMap

/-! ## Rows written as zero -/

/-- A column extended to `n` rows by zero fields. -/
def colPad {ν : Type} (n : Nat) (col : Array (Option ν)) : Array (Option ν) :=
  col ++ Array.replicate (n - col.size) none

theorem colGet_pad {ν : Type} (n : Nat) (col : Array (Option ν)) (v : Nat) :
    colGet (colPad n col) v = colGet col v := by
  unfold colGet colPad
  rw [Array.getElem?_append]
  split
  · rfl
  · rename_i h
    rw [Array.getElem?_replicate, Array.getElem?_eq_none (by omega)]
    split <;> rfl

theorem colPad_size {ν : Type} {n : Nat} {col : Array (Option ν)} (h : col.size ≤ n) :
    (colPad n col).size = n := by
  unfold colPad
  rw [Array.size_append, Array.size_replicate]
  omega

theorem ColRep.pad {ν : Type} {col : Array (Option ν)} {l : List (Nat × ν)} (h : ColRep col l)
    (n : Nat) : ColRep (colPad n col) l := fun v => by rw [colGet_pad]; exact h v

theorem cellOf_pad {τ : Type} (memo : Array (FMemo τ)) (k f : Nat) :
    cellOf (memo ++ Array.replicate k ({} : FMemo τ)) f = cellOf memo f := by
  unfold cellOf
  rw [Array.getElem?_append]
  split
  · rfl
  · rename_i h
    rw [Array.getElem?_replicate, Array.getElem?_eq_none (by omega)]
    split <;> rfl

theorem cellOf_replicate {τ : Type} (k f : Nat) :
    cellOf (Array.replicate k ({} : FMemo τ)) f = {} := by
  unfold cellOf
  rw [Array.getElem?_replicate]
  split <;> rfl

/-- The relation reads the cells only. -/
theorem RepM.of_cellOf {τ : Type} {homeE homeT : Nat → Nat × Nat → Nat}
    {memo memo' : Array (FMemo τ)} {ev : List (Option ((Nat × Nat) × Nat))}
    {tyt : List (Option ((Nat × Nat) × τ))} {ge : Nat → Nat → Option Nat}
    {gt : Nat → Nat → Option τ} (h : RepM homeE homeT memo ev tyt ge gt)
    (hc : ∀ f, cellOf memo' f = cellOf memo f) : RepM homeE homeT memo' ev tyt ge gt := by
  obtain ⟨Le, hLe, hce⟩ := h.ev
  obtain ⟨Lt, hLt, hct⟩ := h.ty
  refine ⟨fun f hm => ?_, ⟨Le, hLe, fun f n hm => ?_, fun f n => ?_⟩,
    ⟨Lt, hLt, fun f n hm => ?_, fun f n => ?_⟩⟩
  · rw [hc] at hm ⊢; exact h.clean f hm
  · rw [hc] at hm; exact hce.empty f n hm
  · rw [hc]; exact hce.map f n
  · rw [hc] at hm; exact hct.empty f n hm
  · rw [hc]; exact hct.map f n

theorem RepM.congr {τ : Type} {homeE homeT : Nat → Nat × Nat → Nat} {memo : Array (FMemo τ)}
    {ev : List (Option ((Nat × Nat) × Nat))} {tyt : List (Option ((Nat × Nat) × τ))}
    {ge ge' : Nat → Nat → Option Nat} {gt gt' : Nat → Nat → Option τ}
    (h : RepM homeE homeT memo ev tyt ge gt) (he : ∀ f n, ge f n = ge' f n)
    (ht : ∀ f n, gt f n = gt' f n) : RepM homeE homeT memo ev tyt ge' gt' := by
  obtain rfl : ge = ge' := funext fun f => funext (he f)
  obtain rfl : gt = gt' := funext fun f => funext (ht f)
  exact h

/-! ## The keys of the type memos -/

theorem assoc_val_node {ν : Type} (v n f : Nat) (r : ν) (l : List (TKey × ν)) :
    assoc (TKey.node n f) ((TKey.val v, r) :: l) = assoc (TKey.node n f) l := by
  rw [assoc, if_neg (fun h => nomatch h)]

theorem assoc_node_val {ν : Type} (v n f : Nat) (r : ν) (l : List (TKey × ν)) :
    assoc (TKey.val v) ((TKey.node n f, r) :: l) = assoc (TKey.val v) l := by
  rw [assoc, if_neg (fun h => nomatch h)]

theorem assoc_val_val {ν : Type} (v v' : Nat) (r : ν) (l : List (TKey × ν)) :
    assoc (TKey.val v') ((TKey.val v, r) :: l) = if v = v' then some r else assoc (TKey.val v') l := by
  rw [assoc]
  by_cases h : v = v'
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg (fun e => h (TKey.val.inj e))]

theorem assoc_node_node {ν : Type} (n f n' f' : Nat) (r : ν) (l : List (TKey × ν)) :
    assoc (TKey.node n' f') ((TKey.node n f, r) :: l) =
      if (f, n) = (f', n') then some r else assoc (TKey.node n' f') l := by
  rw [assoc]
  by_cases h : (f, n) = (f', n')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg (fun e => h (by cases e; rfl))]

/-! ## The packed caches -/

/-- **A key of `T_TYO`** (`13_tc.pk:191-194`): the key (frame, node) of the type memo, or a
value (`(v << 32) | NONE32`). -/
abbrev OKey := (Nat × Nat) ⊕ Nat

/-- The home slots of the tables. -/
structure Homes where
  v : Nat → VK → Nat
  f : Nat → FW → Nat
  far : Nat → Nat × Nat → Nat
  ev : Nat → Nat × Nat → Nat
  tyt : Nat → Nat × Nat → Nat
  tyi : Nat → Nat × Nat → Nat
  tyo : Nat → OKey → Nat
  chk : Nat → (Nat × Nat) × Nat → Nat
  guard : Nat → Nat × Nat → Nat

/-- A home slot is a slot. -/
structure Homes.OK (H : Homes) : Prop where
  v : ∀ n k, 0 < n → H.v n k < n
  f : ∀ n k, 0 < n → H.f n k < n
  ev : ∀ n k, 0 < n → H.ev n k < n
  tyt : ∀ n k, 0 < n → H.tyt n k < n
  tyi : ∀ n k, 0 < n → H.tyi n k < n
  tyo : ∀ n k, 0 < n → H.tyo n k < n
  chk : ∀ n k, 0 < n → H.chk n k < n
  guard : ∀ n k, 0 < n → H.guard n k < n

/-! ### The full type memo: type words and origin records -/

/-- **The origin an entry of `T_TYO` denotes** (`13_tc.pk:195-211`): no entry is no origin; an
entry is the index of a record of `LSRB` (the root λ-type as its `V_LAMTY` id, an offset and a
length in `LSQB`), which denotes the root's node and frame with the pairs of the window. -/
def OgOK (lts : Array (Nat × Nat)) (lsr : Array (Nat × Nat × Nat)) (lsq : List (Nat × Nat)) :
    Option Nat → Pend2 → Prop
  | none, pd => pd = none
  | some ri, pd => ∃ w0 off len n f, lsr[ri]? = some (w0, off, len) ∧ lts[w0]? = some (n, f) ∧
      pd = some (n, f, (lsq.drop off).take len) ∧ off + len ≤ lsq.length

/-- **What `og_of_subject` copies out** (`13_tc.pk:233-244`): the record's root and window. -/
def decO (lts : Array (Nat × Nat)) (lsr : Array (Nat × Nat × Nat)) (lsq : List (Nat × Nat)) :
    Option Nat → Pend2
  | none => none
  | some ri =>
    match lsr[ri]? with
    | none => none
    | some (w0, off, len) =>
      match lts[w0]? with
      | none => none
      | some (n, f) => some (n, f, (lsq.drop off).take len)

/-- **The origin read is the `Pend2` of the entry.** -/
theorem OgOK.dec {lts : Array (Nat × Nat)} {lsr : Array (Nat × Nat × Nat)}
    {lsq : List (Nat × Nat)} {o : Option Nat} {pd : Pend2} (h : OgOK lts lsr lsq o pd) :
    decO lts lsr lsq o = pd := by
  cases o with
  | none => exact h.symm
  | some ri =>
    obtain ⟨w0, off, len, n, f, h1, h2, rfl, -⟩ := h
    simp only [decO, h1, h2]

theorem OgOK.isNone {lts : Array (Nat × Nat)} {lsr : Array (Nat × Nat × Nat)}
    {lsq : List (Nat × Nat)} {o : Option Nat} {pd : Pend2} (h : OgOK lts lsr lsq o pd) :
    o = none ↔ pd = none := by
  cases o with
  | none => exact ⟨fun _ => h, fun _ => rfl⟩
  | some ri =>
    obtain ⟨w0, off, len, n, f, -, -, rfl, -⟩ := h
    exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩

theorem OgOK.mono {lts lts' : Array (Nat × Nat)} {lsr lsr' : Array (Nat × Nat × Nat)}
    {lsq : List (Nat × Nat)} (ext : List (Nat × Nat))
    (hl : ∀ (i : Nat) x, lts[i]? = some x → lts'[i]? = some x)
    (hr : ∀ (i : Nat) x, lsr[i]? = some x → lsr'[i]? = some x) {o : Option Nat} {pd : Pend2}
    (h : OgOK lts lsr lsq o pd) : OgOK lts' lsr' (lsq ++ ext) o pd := by
  cases o with
  | none => exact h
  | some ri =>
    obtain ⟨w0, off, len, n, f, h1, h2, rfl, h4⟩ := h
    refine ⟨w0, off, len, n, f, hr _ _ h1, hl _ _ h2, ?_, by rw [List.length_append]; omega⟩
    have hw : ((lsq.drop off).take len).length = len := by
      rw [List.length_take, List.length_drop]; omega
    rw [show ((lsq ++ ext).drop off).take len = (lsq.drop off).take len from by
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]]

/-- **What the type word and the origin entry of a key denote**: no word is no entry (and then
no origin entry exists); a word is an entry whose type the word denotes (`decT`) and whose
origin the `T_TYO` entry denotes. -/
def TyD (lts : Array (Nat × Nat)) (lsr : Array (Nat × Nat × Nat)) (lsq : List (Nat × Nat)) :
    Option TW → Option Nat → Option (T2 × Pend2) → Prop
  | none, o, r => o = none ∧ r = none
  | some w, o, r => ∃ T pd, decT lts w = some T ∧ OgOK lts lsr lsq o pd ∧ r = some (T, pd)

theorem TyD.mono {lts lts' : Array (Nat × Nat)} {lsr lsr' : Array (Nat × Nat × Nat)}
    {lsq : List (Nat × Nat)} (ext : List (Nat × Nat))
    (hl : ∀ (i : Nat) x, lts[i]? = some x → lts'[i]? = some x)
    (hr : ∀ (i : Nat) x, lsr[i]? = some x → lsr'[i]? = some x) {w : Option TW} {o : Option Nat}
    {r : Option (T2 × Pend2)} (h : TyD lts lsr lsq w o r) : TyD lts' lsr' (lsq ++ ext) w o r := by
  cases w with
  | none => exact h
  | some w =>
    obtain ⟨T, pd, h1, h2, h3⟩ := h
    exact ⟨T, pd, decT_mono hl h1, h2.mono ext hl hr, h3⟩

/-- **A miss of the type memo is a miss of the word** (the program's test `== 0`), and then no
origin entry exists. -/
theorem TyD.none_iff {lts : Array (Nat × Nat)} {lsr : Array (Nat × Nat × Nat)}
    {lsq : List (Nat × Nat)} {w : Option TW} {o : Option Nat} {r : Option (T2 × Pend2)}
    (h : TyD lts lsr lsq w o r) : r = none ↔ w = none := by
  cases w with
  | none => exact ⟨fun _ => rfl, fun _ => h.2⟩
  | some w =>
    obtain ⟨T, pd, -, -, rfl⟩ := h
    exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩

theorem TyD.miss {lts : Array (Nat × Nat)} {lsr : Array (Nat × Nat × Nat)}
    {lsq : List (Nat × Nat)} {w : Option TW} {o : Option Nat}
    (h : TyD lts lsr lsq w o none) : w = none ∧ o = none := by
  cases w with
  | none => exact ⟨rfl, h.1⟩
  | some w =>
    obtain ⟨T, pd, -, -, e⟩ := h
    exact nomatch e

/-- **A hit of the type memo**: the entry's type is what the word denotes, and its origin is
what `og_of_subject` reads from `T_TYO`. -/
theorem TyD.hit {lts : Array (Nat × Nat)} {lsr : Array (Nat × Nat × Nat)}
    {lsq : List (Nat × Nat)} {w : TW} {o : Option Nat} {r : Option (T2 × Pend2)}
    (h : TyD lts lsr lsq (some w) o r) :
    ∃ T, decT lts w = some T ∧ r = some (T, decO lts lsr lsq o) := by
  obtain ⟨T, pd, h1, h2, h3⟩ := h
  exact ⟨T, h1, by rw [h2.dec]; exact h3⟩

/-- The capacities of the origin store: the slots of `T_TYO`, the records of `LSRB`, the pairs
of `LSQB` (`13_tc.pk:199-200`). -/
structure OCaps where
  slots : Nat
  recs : Nat
  pairs : Nat

/-- **`og_store(key, og, lsp0)`** (`13_tc.pk:195-211`), without the release of the scratch: an
entry that exists is kept; else the pairs `sig` are copied to the end of `LSQB`, a record (root
`w0`, offset, length) is made and entered under the key. -/
def ogStoreP (home : Nat → OKey → Nat) (K : OCaps) (key : OKey) (w0 : Nat) (sig : List (Nat × Nat))
    (tyo : List (Option (OKey × Nat))) (lsr : Array (Nat × Nat × Nat)) (lsq : List (Nat × Nat)) :
    Except Err (List (Option (OKey × Nat)) × Array (Nat × Nat × Nat) × List (Nat × Nat)) :=
  match tabGetP home tyo key with
  | some _ => .ok (tyo, lsr, lsq)
  | none =>
    if lsq.length + sig.length < K.pairs ∧ lsr.size < K.recs then
      match tabPutP home K.slots tyo key lsr.size with
      | .ok tyo' => .ok (tyo', lsr.push (w0, lsq.length, sig.length), lsq ++ sig)
      | .error e => .error e
    else .error .cap

theorem ogStoreP_err {home : Nat → OKey → Nat} {K : OCaps} {key : OKey} {w0 : Nat}
    {sig : List (Nat × Nat)} {tyo : List (Option (OKey × Nat))} {lsr : Array (Nat × Nat × Nat)}
    {lsq : List (Nat × Nat)} {e : Err} (h : ogStoreP home K key w0 sig tyo lsr lsq = .error e) :
    e = .cap := by
  unfold ogStoreP at h
  split at h
  · exact nomatch h
  · split at h
    · split at h
      · exact nomatch h
      · rename_i e' hp
        obtain rfl := Except.error.inj h
        exact tabPutP_err hp
    · exact (Except.error.inj h).symm

/-- The origin a caller hands to the store: none, or the root's `V_LAMTY` id with the pairs. -/
def OgArg (lts : Array (Nat × Nat)) : Option (Nat × List (Nat × Nat)) → Pend2 → Prop
  | none, pd => pd = none
  | some (w0, sig), pd => ∃ n f, lts[w0]? = some (n, f) ∧ pd = some (n, f, sig)

/-- The origin part of a store of the type memo: nothing, or `og_store`. -/
def ogPutP (home : Nat → OKey → Nat) (K : OCaps) (key : OKey)
    (og : Option (Nat × List (Nat × Nat))) (tyo : List (Option (OKey × Nat)))
    (lsr : Array (Nat × Nat × Nat)) (lsq : List (Nat × Nat)) :
    Except Err (List (Option (OKey × Nat)) × Array (Nat × Nat × Nat) × List (Nat × Nat)) :=
  match og with
  | none => .ok (tyo, lsr, lsq)
  | some (w0, sig) => ogStoreP home K key w0 sig tyo lsr lsq

theorem ogPutP_err {home : Nat → OKey → Nat} {K : OCaps} {key : OKey}
    {og : Option (Nat × List (Nat × Nat))} {tyo : List (Option (OKey × Nat))}
    {lsr : Array (Nat × Nat × Nat)} {lsq : List (Nat × Nat)} {e : Err}
    (h : ogPutP home K key og tyo lsr lsq = .error e) : e = .cap := by
  unfold ogPutP at h
  split at h
  · exact nomatch h
  · exact ogStoreP_err h

/-- **The origin part of a store, at a key without an entry**: the table gets at most the key;
the records and the pairs only grow; the key's entry denotes the origin handed over, and every
entry that existed denotes what it denoted. -/
theorem ogPutP_ok {home : Nat → OKey → Nat} (hh : ∀ n k, 0 < n → home n k < n) {K : OCaps}
    {key : OKey} {og : Option (Nat × List (Nat × Nat))} {tyo tyo' : List (Option (OKey × Nat))}
    {lsr lsr' : Array (Nat × Nat × Nat)} {lsq lsq' : List (Nat × Nat)}
    {lts : Array (Nat × Nat)} {pd : Pend2}
    (hT : TabMap home tyo (tabGetP home tyo)) (hmiss : tabGetP home tyo key = none)
    (hog : OgArg lts og pd)
    (h : ogPutP home K key og tyo lsr lsq = .ok (tyo', lsr', lsq')) :
    TabMap home tyo' (tabGetP home tyo') ∧
      (∀ k', k' ≠ key → tabGetP home tyo' k' = tabGetP home tyo k') ∧
      OgOK lts lsr' lsq' (tabGetP home tyo' key) pd ∧
      (∀ (i : Nat) x, lsr[i]? = some x → lsr'[i]? = some x) ∧ ∃ ext, lsq' = lsq ++ ext := by
  unfold ogPutP at h
  cases og with
  | none =>
    obtain ⟨rfl, rfl, rfl⟩ : tyo = tyo' ∧ lsr = lsr' ∧ lsq = lsq' := by
      have := Except.ok.inj h
      exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj (Prod.mk.inj this).2).1,
        (Prod.mk.inj (Prod.mk.inj this).2).2⟩
    refine ⟨hT, fun _ _ => rfl, ?_, fun _ _ h' => h', [], (List.append_nil _).symm⟩
    rw [hmiss]; exact hog
  | some a =>
    obtain ⟨w0, sig⟩ := a
    obtain ⟨n, f, hw0, rfl⟩ := hog
    dsimp only at h
    unfold ogStoreP at h
    rw [hmiss] at h
    dsimp only at h
    split at h
    case isFalse => exact nomatch h
    split at h
    case h_2 => exact nomatch h
    rename_i t' hput
    obtain ⟨rfl, rfl, rfl⟩ : t' = tyo' ∧ lsr.push (w0, lsq.length, sig.length) = lsr' ∧
        lsq ++ sig = lsq' := by
      have := Except.ok.inj h
      exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj (Prod.mk.inj this).2).1,
        (Prod.mk.inj (Prod.mk.inj this).2).2⟩
    have hT' := hT.put hh hput
      (g' := fun k' => if key = k' then some lsr.size else tabGetP home tyo k') (fun _ => rfl)
    have hget : ∀ k', tabGetP home t' k' = if key = k' then some lsr.size else tabGetP home tyo k' :=
      fun k' => hT'.get k'
    refine ⟨hT'.congr fun k' => (hget k').symm, fun k' hk => ?_, ?_,
      fun _ _ h' => get_push_old h', sig, rfl⟩
    · rw [hget, if_neg (fun e => hk e.symm)]
    · rw [hget, if_pos rfl]
      refine ⟨w0, lsq.length, sig.length, n, f, by simp, hw0, ?_, by simp⟩
      rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append,
        List.take_length]

/-- **The packed caches.**

* `memo`, `ev`, `tyt`: the memo cells of the frame rows with `T_EV` and `T_TYT` (`RepM`); a type
  is a type word (`TW`: a value id or a `V_LAMTY` row).
* `tyo`, `lsr`, `lsq`: `T_TYO` with the origin records `LSRB` and their pairs `LSQB`.
* `tyi` (`T_TYI`), `chk` (`T_CHKM`), `guard` (`T_GUARD`): tables.
* `wcc`, `w`, `red`, `unf` (`VWCC`, `VW`, `VRED`, `VUNF`), `vty` (`VTY`: the cheap type of a
  value), `vtyf` (`VTYF`: its full type, a type word), `org` (`VORG`), `prf` (`VF_PRF` with the
  verdict): columns of the value rows.
* `lc` (`LCB`), `cval` (`CVB`): direct-mapped arrays.
* `posHit`, `negHit`: the pair caches, as what `pair_hit` answers (`14_cv.pk:3-18`).
* `sip` (`SIPB[0 .. G_SIPN)`), `burn` (`G_FUEL`): the in-progress stack and the probe budget. -/
structure PC where
  memo : Array (FMemo TW) := #[]
  ev : List (Option ((Nat × Nat) × Nat)) := []
  tyt : List (Option ((Nat × Nat) × TW)) := []
  tyo : List (Option (OKey × Nat)) := []
  lsr : Array (Nat × Nat × Nat) := #[]
  lsq : List (Nat × Nat) := []
  tyi : List (Option ((Nat × Nat) × Nat)) := []
  chk : List (Option (((Nat × Nat) × Nat) × Bool)) := []
  guard : List (Option ((Nat × Nat) × Unit)) := []
  wcc : Array (Option Nat) := #[]
  w : Array (Option Nat) := #[]
  red : Array (Option Nat) := #[]
  unf : Array (Option Nat) := #[]
  vty : Array (Option Nat) := #[]
  vtyf : Array (Option TW) := #[]
  org : Array (Option (Nat × Nat)) := #[]
  prf : Array (Option Bool) := #[]
  lc : Array (Option ((Nat × Nat) × Nat)) := #[]
  cval : Array (Option Nat) := #[]
  posHit : Nat → Nat → Option Nat → Bool := fun _ _ _ => false
  negHit : Nat → Nat → Option Nat → Bool := fun _ _ _ => false
  sip : List (Nat × Nat) := []
  burn : Option Nat := none

/-- **The packed caches hold the caches `k` of L2a**, over the λ-types `lts` of the value
store, for a value store of `nv` rows and a frame store of `nf` rows.  The full type memo
(`tyfN`, `tyfV`): the word of a key (the frame's cell or `T_TYT`; the column `VTYF`) and the
key's entry of `T_TYO` denote the entry of `Tabs.tyf` (`TyD`). -/
structure RepCa (H : Homes) (c : PC) (lts : Array (Nat × Nat)) (nv nf : Nat) (k : Caches) :
    Prop where
  msz : c.memo.size = nf
  m : RepM H.ev H.tyt c.memo c.ev c.tyt (fun f n => assoc (f, n) k.ev)
    (tytGetP H.tyt c.memo c.tyt)
  tyo : TabMap H.tyo c.tyo (tabGetP H.tyo c.tyo)
  tyfN : ∀ f n, TyD lts c.lsr c.lsq (tytGetP H.tyt c.memo c.tyt f n)
    (tabGetP H.tyo c.tyo (.inl (f, n))) (assoc (TKey.node n f) k.t.tyf)
  tyfV : ∀ v, TyD lts c.lsr c.lsq (colGet c.vtyf v) (tabGetP H.tyo c.tyo (.inr v))
    (assoc (TKey.val v) k.t.tyf)
  tyi : TabMap H.tyi c.tyi (fun x : Nat × Nat => assoc (TKey.node x.1 x.2) k.t.tyio)
  chk : TabMap H.chk c.chk (fun x => assoc x k.t.chk)
  guard : TabMap H.guard c.guard (fun x => if x ∈ k.t.guard then some () else none)
  szWcc : c.wcc.size = nv
  szW : c.w.size = nv
  szRed : c.red.size = nv
  szUnf : c.unf.size = nv
  szVty : c.vty.size = nv
  szVtyf : c.vtyf.size = nv
  szOrg : c.org.size = nv
  szPrf : c.prf.size = nv
  wcc : ColRep c.wcc k.t.wcc
  w : ColRep c.w k.t.w
  red : ColRep c.red k.t.red
  unf : ColRep c.unf k.t.unf
  vty : ∀ v, colGet c.vty v = assoc (TKey.val v) k.t.tyio
  org : ColRep c.org k.org
  prf : ColRep c.prf k.t.prf
  lc : ColRep c.lc k.lc
  cval : ColRep c.cval k.cval
  pos : ∀ a b A, c.posHit a b A = posHit2 (assoc2All a b k.t.pos) A
  neg : ∀ a b A, c.negHit a b A = negHit2 (assoc2All a b k.t.neg) A
  sip : c.sip = k.t.sip
  burn : c.burn = k.t.burn

/-- The type map of the cells and `T_TYT` is their read. -/
theorem RepM.self {τ : Type} {homeE homeT : Nat → Nat × Nat → Nat} {memo : Array (FMemo τ)}
    {ev : List (Option ((Nat × Nat) × Nat))} {tyt : List (Option ((Nat × Nat) × τ))}
    {ge : Nat → Nat → Option Nat} {gt : Nat → Nat → Option τ}
    (h : RepM homeE homeT memo ev tyt ge gt) :
    RepM homeE homeT memo ev tyt ge (tytGetP homeT memo tyt) :=
  h.congr (fun _ _ => rfl) fun f n => (tytGetP_eq h f n).symm

/-! ### The reads of the full type memo -/

section Reads
variable {H : Homes} {c : PC} {lts : Array (Nat × Nat)} {nv nf : Nat} {k : Caches}

/-- **A miss of the full type memo at a node key is a zero word** (`tyt_get`), and then
`T_TYO` has no entry of the key. -/
theorem RepCa.tyfN_miss (h : RepCa H c lts nv nf k) (f n : Nat) :
    assoc (TKey.node n f) k.t.tyf = none ↔ tytGetP H.tyt c.memo c.tyt f n = none :=
  (h.tyfN f n).none_iff

/-- **A hit of the full type memo at a node key**: the type is what the word denotes and the
origin is what `og_of_subject` reads (`13_tc.pk:233-244`). -/
theorem RepCa.tyfN_hit (h : RepCa H c lts nv nf k) {f n : Nat} {w : TW}
    (hw : tytGetP H.tyt c.memo c.tyt f n = some w) :
    ∃ T, decT lts w = some T ∧ assoc (TKey.node n f) k.t.tyf =
      some (T, decO lts c.lsr c.lsq (tabGetP H.tyo c.tyo (.inl (f, n)))) := by
  have := h.tyfN f n
  rw [hw] at this
  exact this.hit

/-- The same at a value key: the column `VTYF` and the key `(v << 32) | NONE32` of `T_TYO`. -/
theorem RepCa.tyfV_miss (h : RepCa H c lts nv nf k) (v : Nat) :
    assoc (TKey.val v) k.t.tyf = none ↔ colGet c.vtyf v = none :=
  (h.tyfV v).none_iff

theorem RepCa.tyfV_hit (h : RepCa H c lts nv nf k) {v : Nat} {w : TW}
    (hw : colGet c.vtyf v = some w) :
    ∃ T, decT lts w = some T ∧ assoc (TKey.val v) k.t.tyf =
      some (T, decO lts c.lsr c.lsq (tabGetP H.tyo c.tyo (.inr v))) := by
  have := h.tyfV v
  rw [hw] at this
  exact this.hit

end Reads

/-! ### The cache writes -/

section Puts
variable {H : Homes} {c : PC} {lts : Array (Nat × Nat)} {nv nf : Nat} {k : Caches}

/-- `putWcc2`. -/
theorem RepCa.putWcc (h : RepCa H c lts nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with wcc := c.wcc.setIfInBounds v (some r) } lts nv nf
      { k with t := { k.t with wcc := (v, r) :: k.t.wcc } } :=
  { h with
    szWcc := by rw [Array.size_setIfInBounds]; exact h.szWcc
    wcc := h.wcc.set (by rw [h.szWcc]; exact hv) r }

/-- `putW2`. -/
theorem RepCa.putW (h : RepCa H c lts nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with w := c.w.setIfInBounds v (some r) } lts nv nf
      { k with t := { k.t with w := (v, r) :: k.t.w } } :=
  { h with
    szW := by rw [Array.size_setIfInBounds]; exact h.szW
    w := h.w.set (by rw [h.szW]; exact hv) r }

/-- `putRed2`. -/
theorem RepCa.putRed (h : RepCa H c lts nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with red := c.red.setIfInBounds v (some r) } lts nv nf
      { k with t := { k.t with red := (v, r) :: k.t.red } } :=
  { h with
    szRed := by rw [Array.size_setIfInBounds]; exact h.szRed
    red := h.red.set (by rw [h.szRed]; exact hv) r }

/-- `putUnf2`. -/
theorem RepCa.putUnf (h : RepCa H c lts nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with unf := c.unf.setIfInBounds v (some r) } lts nv nf
      { k with t := { k.t with unf := (v, r) :: k.t.unf } } :=
  { h with
    szUnf := by rw [Array.size_setIfInBounds]; exact h.szUnf
    unf := h.unf.set (by rw [h.szUnf]; exact hv) r }

/-- `putPrf2`. -/
theorem RepCa.putPrf (h : RepCa H c lts nv nf k) {v : Nat} (hv : v < nv) (r : Bool) :
    RepCa H { c with prf := c.prf.setIfInBounds v (some r) } lts nv nf
      { k with t := { k.t with prf := (v, r) :: k.t.prf } } :=
  { h with
    szPrf := by rw [Array.size_setIfInBounds]; exact h.szPrf
    prf := h.prf.set (by rw [h.szPrf]; exact hv) r }

/-- The origin write of `evalw_c`. -/
theorem RepCa.putOrg (h : RepCa H c lts nv nf k) {v : Nat} (hv : v < nv) (o : Nat × Nat) :
    RepCa H { c with org := c.org.setIfInBounds v (some o) } lts nv nf
      { k with org := (v, o) :: k.org } :=
  { h with
    szOrg := by rw [Array.size_setIfInBounds]; exact h.szOrg
    org := h.org.set (by rw [h.szOrg]; exact hv) o }

/-- `lcPut` (the slot is below the size of the array). -/
theorem RepCa.putLc (h : RepCa H c lts nv nf k) {i : Nat} (hi : i < c.lc.size)
    (e : (Nat × Nat) × Nat) :
    RepCa H { c with lc := c.lc.setIfInBounds i (some e) } lts nv nf
      { k with lc := (i, e) :: k.lc } :=
  { h with lc := h.lc.set hi e }

/-- `cvPut`. -/
theorem RepCa.putCval (h : RepCa H c lts nv nf k) {i : Nat} (hi : i < c.cval.size) (v : Nat) :
    RepCa H { c with cval := c.cval.setIfInBounds i (some v) } lts nv nf
      { k with cval := (i, v) :: k.cval } :=
  { h with cval := h.cval.set hi v }

/-- `putTyio2` at a value: the column `VTY`. -/
theorem RepCa.putTyioV (h : RepCa H c lts nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with vty := c.vty.setIfInBounds v (some r) } lts nv nf
      { k with t := { k.t with tyio := (TKey.val v, r) :: k.t.tyio } } :=
  { h with
    szVty := by rw [Array.size_setIfInBounds]; exact h.szVty
    vty := fun v' => by
      show colGet (c.vty.setIfInBounds v (some r)) v' = assoc (TKey.val v') (_ :: k.t.tyio)
      rw [colGet_set c.vty (by rw [h.szVty]; exact hv), assoc_val_val, h.vty v']
    tyi := h.tyi.congr fun x => (assoc_val_node v x.1 x.2 r k.t.tyio).symm }

/-- `putTyio2` at a node under a frame: `T_TYI`. -/
theorem RepCa.putTyioN (hH : H.OK) (h : RepCa H c lts nv nf k) {maxn n f r : Nat}
    {tyi' : List (Option ((Nat × Nat) × Nat))}
    (hp : tabPutP H.tyi maxn c.tyi (n, f) r = .ok tyi') :
    RepCa H { c with tyi := tyi' } lts nv nf
      { k with t := { k.t with tyio := (TKey.node n f, r) :: k.t.tyio } } :=
  { h with
    vty := fun v' => by
      show colGet c.vty v' = assoc (TKey.val v') (_ :: k.t.tyio)
      rw [assoc_node_val, h.vty v']
    tyi := h.tyi.put hH.tyi hp fun x => by
      show assoc (TKey.node x.1 x.2) (_ :: k.t.tyio) = _
      rw [assoc_node_node]
      by_cases hx : (n, f) = x
      · subst hx; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hx, if_neg (fun e => hx (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl))] }

/-- **The store of a full type at a node key** (`infer`, `13_tc.pk:653-660`, after
`infer_app`'s `og_store`, `:459`): the origin, if one is kept, into `T_TYO`, then the type word
into the frame's cell or `T_TYT`. -/
def tyfPutNP (H : Homes) (maxn : Nat) (K : OCaps) (f n : Nat) (tw : TW)
    (og : Option (Nat × List (Nat × Nat))) (c : PC) : Except Err PC :=
  match ogPutP H.tyo K (.inl (f, n)) og c.tyo c.lsr c.lsq with
  | .error e => .error e
  | .ok (tyo', lsr', lsq') =>
    match tytPutP H.tyt maxn f n tw c.memo c.tyt with
    | .error e => .error e
    | .ok (memo', tyt') =>
      .ok { c with memo := memo', tyt := tyt', tyo := tyo', lsr := lsr', lsq := lsq' }

/-- **The store at a node key is `putTyf2`**: after a miss (the program stores only then), for
a type word that denotes `T` and an origin that denotes `pd`, the caches hold the entry
`(T, pd)` consed. -/
theorem RepCa.tyfPutN (hH : H.OK) (h : RepCa H c lts nv nf k) {maxn : Nat} {K : OCaps}
    {f n : Nat} {tw : TW} {og : Option (Nat × List (Nat × Nat))} {T : T2} {pd : Pend2}
    (hmiss : assoc (TKey.node n f) k.t.tyf = none) (hT : decT lts tw = some T)
    (hog : OgArg lts og pd) {c' : PC} (hp : tyfPutNP H maxn K f n tw og c = .ok c') :
    RepCa H c' lts nv nf
      { k with t := { k.t with tyf := (TKey.node n f, (T, pd)) :: k.t.tyf } } := by
  unfold tyfPutNP at hp
  split at hp
  · exact nomatch hp
  rename_i tyo' lsr' lsq' ho
  split at hp
  · exact nomatch hp
  rename_i memo' tyt' ht
  obtain rfl := Except.ok.inj hp
  have hm0 := h.tyfN f n
  rw [hmiss] at hm0
  obtain ⟨-, hom⟩ := hm0.miss
  obtain ⟨hT', hoth, hnew, hrec, ext, rfl⟩ := ogPutP_ok hH.tyo h.tyo hom hog ho
  have hm := tytPutP_ok hH.tyt h.m ht
  have hget : ∀ f' n', tytGetP H.tyt memo' tyt' f' n' =
      updG (tytGetP H.tyt c.memo c.tyt) f n tw f' n' := fun f' n' => tytGetP_eq hm.1 f' n'
  exact
    { h with
      msz := by rw [← h.msz]; exact hm.2
      m := hm.1.self
      tyo := hT'
      tyfN := fun f' n' => by
        show TyD lts lsr' (c.lsq ++ ext) (tytGetP H.tyt memo' tyt' f' n')
          (tabGetP H.tyo tyo' (.inl (f', n'))) (assoc (TKey.node n' f') (_ :: k.t.tyf))
        rw [hget, assoc_node_node]
        unfold updG
        by_cases hk : (f, n) = (f', n')
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
          rw [if_pos rfl, if_pos rfl]
          exact ⟨T, pd, hT, hnew, rfl⟩
        · rw [if_neg hk, if_neg hk, hoth _ (fun e => hk (Sum.inl.inj e).symm)]
          exact (h.tyfN f' n').mono ext (fun _ _ h' => h') hrec
      tyfV := fun v => by
        show TyD lts lsr' (c.lsq ++ ext) (colGet c.vtyf v) (tabGetP H.tyo tyo' (.inr v))
          (assoc (TKey.val v) (_ :: k.t.tyf))
        rw [assoc_node_val, hoth (.inr v) (fun e => nomatch e)]
        exact (h.tyfV v).mono ext (fun _ _ h' => h') hrec }

theorem tyfPutNP_err {H : Homes} {maxn : Nat} {K : OCaps} {f n : Nat} {tw : TW}
    {og : Option (Nat × List (Nat × Nat))} {c : PC} {e : Err} (hf : f < c.memo.size)
    (hp : tyfPutNP H maxn K f n tw og c = .error e) : e = .cap := by
  unfold tyfPutNP at hp
  split at hp
  · rename_i e' ho
    obtain rfl := Except.error.inj hp
    exact ogPutP_err ho
  · split at hp
    · rename_i e' ht
      obtain rfl := Except.error.inj hp
      unfold tytPutP at ht
      rw [if_pos hf] at ht
      split at ht
      · exact nomatch ht
      · split at ht
        · exact nomatch ht
        · split at ht
          · exact nomatch ht
          · rename_i e'' hput
            obtain rfl := Except.error.inj ht
            exact tabPutP_err hput
    · exact nomatch hp

/-- **The store of a full type at a value key** (`infer_val_full_x`, `13_tc.pk:790`: the
origin under the key `(v << 32) | NONE32`, then the column `VTYF`). -/
def tyfPutVP (H : Homes) (K : OCaps) (v : Nat) (tw : TW) (og : Option (Nat × List (Nat × Nat)))
    (c : PC) : Except Err PC :=
  match ogPutP H.tyo K (.inr v) og c.tyo c.lsr c.lsq with
  | .error e => .error e
  | .ok (tyo', lsr', lsq') =>
    .ok { c with vtyf := c.vtyf.setIfInBounds v (some tw), tyo := tyo', lsr := lsr', lsq := lsq' }

/-- **The store at a value key is `putTyf2`.** -/
theorem RepCa.tyfPutV (hH : H.OK) (h : RepCa H c lts nv nf k) {K : OCaps} {v : Nat} (hv : v < nv)
    {tw : TW} {og : Option (Nat × List (Nat × Nat))} {T : T2} {pd : Pend2}
    (hmiss : assoc (TKey.val v) k.t.tyf = none) (hT : decT lts tw = some T)
    (hog : OgArg lts og pd) {c' : PC} (hp : tyfPutVP H K v tw og c = .ok c') :
    RepCa H c' lts nv nf
      { k with t := { k.t with tyf := (TKey.val v, (T, pd)) :: k.t.tyf } } := by
  unfold tyfPutVP at hp
  split at hp
  · exact nomatch hp
  rename_i tyo' lsr' lsq' ho
  obtain rfl := Except.ok.inj hp
  have hm0 := h.tyfV v
  rw [hmiss] at hm0
  obtain ⟨-, hom⟩ := hm0.miss
  obtain ⟨hT', hoth, hnew, hrec, ext, rfl⟩ := ogPutP_ok hH.tyo h.tyo hom hog ho
  exact
    { h with
      tyo := hT'
      szVtyf := by
        show (c.vtyf.setIfInBounds v (some tw)).size = nv
        rw [Array.size_setIfInBounds]; exact h.szVtyf
      tyfN := fun f' n' => by
        show TyD lts lsr' (c.lsq ++ ext) (tytGetP H.tyt c.memo c.tyt f' n')
          (tabGetP H.tyo tyo' (.inl (f', n'))) (assoc (TKey.node n' f') (_ :: k.t.tyf))
        rw [assoc_val_node, hoth (.inl (f', n')) (fun e => nomatch e)]
        exact (h.tyfN f' n').mono ext (fun _ _ h' => h') hrec
      tyfV := fun v' => by
        show TyD lts lsr' (c.lsq ++ ext) (colGet (c.vtyf.setIfInBounds v (some tw)) v')
          (tabGetP H.tyo tyo' (.inr v')) (assoc (TKey.val v') (_ :: k.t.tyf))
        rw [colGet_set c.vtyf (by rw [h.szVtyf]; exact hv), assoc_val_val]
        by_cases hk : v = v'
        · subst hk
          rw [if_pos rfl, if_pos rfl]
          exact ⟨T, pd, hT, hnew, rfl⟩
        · rw [if_neg hk, if_neg hk, hoth _ (fun e => hk (Sum.inr.inj e).symm)]
          exact (h.tyfV v').mono ext (fun _ _ h' => h') hrec }

theorem tyfPutVP_err {H : Homes} {K : OCaps} {v : Nat} {tw : TW}
    {og : Option (Nat × List (Nat × Nat))} {c : PC} {e : Err}
    (hp : tyfPutVP H K v tw og c = .error e) : e = .cap := by
  unfold tyfPutVP at hp
  split at hp
  · rename_i e' ho
    obtain rfl := Except.error.inj hp
    exact ogPutP_err ho
  · exact nomatch hp

/-- `evPut`: the frame's cell or `T_EV`. -/
theorem RepCa.evPut (hH : H.OK) (h : RepCa H c lts nv nf k) {maxn f n v : Nat}
    {memo' : Array (FMemo TW)} {ev' : List (Option ((Nat × Nat) × Nat))}
    (hp : evPutP H.ev maxn f n v c.memo c.ev = .ok (memo', ev')) :
    RepCa H { c with memo := memo', ev := ev' } lts nv nf { k with ev := ((f, n), v) :: k.ev } :=
  have hm := evPutP_ok hH.ev h.m hp
  have hget : ∀ f' n', tytGetP H.tyt memo' c.tyt f' n' = tytGetP H.tyt c.memo c.tyt f' n' :=
    fun f' n' => tytGetP_eq hm.1 f' n'
  { h with
    msz := by rw [← h.msz]; exact hm.2
    m := hm.1.self.congr (fun f' n' => by
      show updG _ f n v f' n' = assoc (f', n') (_ :: k.ev)
      rw [assoc]; rfl) fun _ _ => rfl
    tyfN := fun f' n' => by
      show TyD lts c.lsr c.lsq (tytGetP H.tyt memo' c.tyt f' n') _ _
      rw [hget]; exact h.tyfN f' n' }

/-- `putChk2`. -/
theorem RepCa.putChk (hH : H.OK) (h : RepCa H c lts nv nf k) {maxn : Nat} {x : (Nat × Nat) × Nat}
    {r : Bool} {chk' : List (Option (((Nat × Nat) × Nat) × Bool))}
    (hp : tabPutP H.chk maxn c.chk x r = .ok chk') :
    RepCa H { c with chk := chk' } lts nv nf
      { k with t := { k.t with chk := (x, r) :: k.t.chk } } :=
  { h with
    chk := h.chk.put hH.chk hp fun x' => by
      show assoc x' (_ :: k.t.chk) = _
      rw [assoc] }

/-- `putGuard2`. -/
theorem RepCa.putGuard (hH : H.OK) (h : RepCa H c lts nv nf k) {maxn : Nat} {x : Nat × Nat}
    {guard' : List (Option ((Nat × Nat) × Unit))}
    (hp : tabPutP H.guard maxn c.guard x () = .ok guard') :
    RepCa H { c with guard := guard' } lts nv nf
      { k with t := { k.t with guard := x :: k.t.guard } } :=
  { h with
    guard := h.guard.put hH.guard hp fun x' => by
      show (if x' ∈ x :: k.t.guard then some () else none) = _
      by_cases hx : x = x'
      · subst hx; rw [if_pos rfl, if_pos List.mem_cons_self]
      · rw [if_neg hx]
        by_cases hm : x' ∈ k.t.guard
        · rw [if_pos hm, if_pos (List.mem_cons_of_mem _ hm)]
        · rw [if_neg hm, if_neg]
          intro hc
          cases List.mem_cons.mp hc with
          | inl e => exact hx e.symm
          | inr e => exact hm e }

/-- The in-progress stack and the probe budget. -/
theorem RepCa.setSip (h : RepCa H c lts nv nf k) (l : List (Nat × Nat)) :
    RepCa H { c with sip := l } lts nv nf { k with t := { k.t with sip := l } } :=
  { h with sip := rfl }

theorem RepCa.setBurn (h : RepCa H c lts nv nf k) (b : Option Nat) :
    RepCa H { c with burn := b } lts nv nf { k with t := { k.t with burn := b } } :=
  { h with burn := rfl }

/-- **A new λ-type keeps the caches**: every type word denotes what it denoted. -/
theorem RepCa.liftT (h : RepCa H c lts nv nf k) {lts' : Array (Nat × Nat)}
    (hl : ∀ (i : Nat) x, lts[i]? = some x → lts'[i]? = some x) : RepCa H c lts' nv nf k :=
  { h with
    tyfN := fun f n => by
      have := (h.tyfN f n).mono [] hl (fun _ _ h' => h')
      rwa [List.append_nil] at this
    tyfV := fun v => by
      have := (h.tyfV v).mono [] hl (fun _ _ h' => h')
      rwa [List.append_nil] at this }

end Puts

/-! ### New rows -/

/-- **The columns and the memo cells of new rows written as zero** (`intern_new`,
`10_store.pk:343-359`, and `fr_commit`, `:128`), for stores of `nv` and `nf` rows. -/
def PC.fit (nv nf : Nat) (c : PC) : PC :=
  { c with
    memo := c.memo ++ Array.replicate (nf - c.memo.size) ({} : FMemo TW)
    wcc := colPad nv c.wcc
    w := colPad nv c.w
    red := colPad nv c.red
    unf := colPad nv c.unf
    vty := colPad nv c.vty
    vtyf := colPad nv c.vtyf
    org := colPad nv c.org
    prf := colPad nv c.prf }

theorem RepCa.fit {H : Homes} {c : PC} {lts : Array (Nat × Nat)} {nv nf : Nat} {k : Caches}
    (h : RepCa H c lts nv nf k) {nv' nf' : Nat} (hv : nv ≤ nv') (hf : nf ≤ nf') :
    RepCa H (c.fit nv' nf') lts nv' nf' k :=
  have hm : RepM H.ev H.tyt (c.memo ++ Array.replicate (nf' - c.memo.size) ({} : FMemo TW))
      c.ev c.tyt (fun f n => assoc (f, n) k.ev) (tytGetP H.tyt c.memo c.tyt) :=
    h.m.of_cellOf fun f => cellOf_pad _ _ f
  { h with
    msz := by
      show (c.memo ++ Array.replicate (nf' - c.memo.size) ({} : FMemo TW)).size = nf'
      rw [Array.size_append, Array.size_replicate, h.msz]; omega
    m := hm.self
    tyfN := fun f n => by
      show TyD lts c.lsr c.lsq (tytGetP H.tyt (c.memo ++ _) c.tyt f n) _ _
      rw [tytGetP_eq hm]; exact h.tyfN f n
    tyfV := fun v => by
      show TyD lts c.lsr c.lsq (colGet (colPad nv' c.vtyf) v) _ _
      rw [colGet_pad]; exact h.tyfV v
    szWcc := colPad_size (by rw [h.szWcc]; exact hv)
    szW := colPad_size (by rw [h.szW]; exact hv)
    szRed := colPad_size (by rw [h.szRed]; exact hv)
    szUnf := colPad_size (by rw [h.szUnf]; exact hv)
    szVty := colPad_size (by rw [h.szVty]; exact hv)
    szVtyf := colPad_size (by rw [h.szVtyf]; exact hv)
    szOrg := colPad_size (by rw [h.szOrg]; exact hv)
    szPrf := colPad_size (by rw [h.szPrf]; exact hv)
    wcc := h.wcc.pad _
    w := h.w.pad _
    red := h.red.pad _
    unf := h.unf.pad _
    vty := fun v => by
      show colGet (colPad nv' c.vty) v = _
      rw [colGet_pad]; exact h.vty v
    org := h.org.pad _
    prf := h.prf.pad _ }

/-- **The caches after `region_reset`** (`10_store.pk:482-509`): every table emptied
(`tab_reset`), the columns and cells of the rows that stay zero, the direct-mapped arrays
cleared, the origin records dropped; the pair caches answer no hit. -/
def PC.empty (nv nf nl ncv : Nat) (te tt ti tc tg to : Nat) : PC :=
  { memo := Array.replicate nf ({} : FMemo TW)
    ev := List.replicate te none
    tyt := List.replicate tt none
    tyo := List.replicate to none
    tyi := List.replicate ti none
    chk := List.replicate tc none
    guard := List.replicate tg none
    wcc := Array.replicate nv none
    w := Array.replicate nv none
    red := Array.replicate nv none
    unf := Array.replicate nv none
    vty := Array.replicate nv none
    vtyf := Array.replicate nv none
    org := Array.replicate nv none
    prf := Array.replicate nv none
    lc := Array.replicate nl none
    cval := Array.replicate ncv none }

theorem RepCa.empty {H : Homes} (hH : H.OK) (lts : Array (Nat × Nat)) (nv nf nl ncv : Nat)
    {te tt ti tc tg to : Nat} (he : 2 ≤ te) (ht : 2 ≤ tt) (hi : 2 ≤ ti) (hc : 2 ≤ tc)
    (hg : 2 ≤ tg) (ho : 2 ≤ to) :
    RepCa H (PC.empty nv nf nl ncv te tt ti tc tg to) lts nv nf {} :=
  have hm : RepM H.ev H.tyt (Array.replicate nf ({} : FMemo TW)) (List.replicate te none)
      (List.replicate tt none) (fun _ _ => none) (fun _ _ => none) :=
    (RepM.empty hH.ev hH.tyt he ht).of_cellOf fun f => by
      show cellOf (Array.replicate nf ({} : FMemo TW)) f = cellOf #[] f
      rw [cellOf_replicate]; rfl
  have hto : TabMap H.tyo (List.replicate to (none : Option (OKey × Nat))) (fun _ => none) :=
    TabMap.empty hH.tyo ho
  { msz := Array.size_replicate
    m := hm.self
    tyo := hto.congr fun k => (hto.get k).symm
    tyfN := fun f n => by
      show TyD lts #[] [] (tytGetP H.tyt (Array.replicate nf ({} : FMemo TW))
        (List.replicate tt none) f n) (tabGetP H.tyo (List.replicate to none) (.inl (f, n))) none
      rw [tytGetP_eq hm, hto.get]
      exact ⟨rfl, rfl⟩
    tyfV := fun v => by
      show TyD lts #[] [] (colGet (Array.replicate nv none) v)
        (tabGetP H.tyo (List.replicate to none) (.inr v)) none
      rw [hto.get, ColRep.empty (ν := TW) nv v]
      exact ⟨rfl, rfl⟩
    tyi := TabMap.empty hH.tyi hi
    chk := TabMap.empty hH.chk hc
    guard := TabMap.empty hH.guard hg
    szWcc := Array.size_replicate
    szW := Array.size_replicate
    szRed := Array.size_replicate
    szUnf := Array.size_replicate
    szVty := Array.size_replicate
    szVtyf := Array.size_replicate
    szOrg := Array.size_replicate
    szPrf := Array.size_replicate
    wcc := ColRep.empty nv
    w := ColRep.empty nv
    red := ColRep.empty nv
    unf := ColRep.empty nv
    vty := ColRep.empty (ν := Nat) nv
    org := ColRep.empty nv
    prf := ColRep.empty nv
    lc := ColRep.empty nl
    cval := ColRep.empty ncv
    pos := fun _ _ _ => rfl
    neg := fun _ _ A => by cases A <;> rfl
    sip := rfl
    burn := rfl }

/-! ## The packed state and `Rep` -/

/-- The decodings of the level-list store and of the rank word (`L2/RepN`). -/
structure Dec where
  names : Nat → List Name
  llen : Nat → Nat
  rankOf : Nat → Option Nat

/-- **The packed state**: the value store, the frame store, the node rows, the constant table,
the caches. -/
structure PS where
  v : PV
  f : PF
  ns : Array NW
  ct : PCt
  c : PC

/-- **The packed state represents the flat state.** -/
structure Rep (H : Homes) (D : Dec) (p : PS) (s : State) : Prop where
  v : RepV H.v p.v s
  f : RepF H.f H.far p.f s
  n : RepN p.ns s
  ct : RepCt D.names D.llen D.rankOf p.ct s
  ca : RepCa H p.c p.v.lts s.vals.size s.frames.size s.c

/-- The relation of the value store reads the value rows only. -/
theorem RepV.congr {home : Nat → VK → Nat} {p : PV} {s s' : State} (h : RepV home p s)
    (hv : s'.vals = s.vals) : RepV home p s' :=
  ⟨by rw [hv]; exact h.size, by rw [hv]; exact h.row, by rw [hv]; exact h.v0,
    by rw [hv]; exact h.nodup, h.tab, by rw [hv]; exact h.ids, h.lids, h.room⟩

/-- **The frame rule for a cache write**: a step that changes the caches only, on both sides,
keeps `Rep` where the new caches are related. -/
theorem Rep.cache {H : Homes} {D : Dec} {p : PS} {s : State} (hR : Rep H D p s) {c' : PC}
    {s' : State} (hv : s'.vals = s.vals) (hf : s'.frames = s.frames) (hn : s'.nodes = s.nodes)
    (hct : s'.ct = s.ct) (hC : RepCa H c' p.v.lts s.vals.size s.frames.size s'.c) :
    Rep H D { p with c := c' } s' :=
  ⟨hR.v.congr hv, hR.f.congr hf, hR.n.congr hn, hR.ct.congr hct, by rw [hv, hf]; exact hC⟩

/-- The frame rule at a table write of `Tabs` (`setT`), for example. -/
theorem Rep.putRed {H : Homes} {D : Dec} {p : PS} {s : State} (hR : Rep H D p s) {v : Nat}
    (hv : v < s.vals.size) (r : Nat) :
    Rep H D { p with c := { p.c with red := p.c.red.setIfInBounds v (some r) } }
      (setT (fun t => { t with red := (v, r) :: t.red }) s) :=
  hR.cache rfl rfl rfl rfl (hR.ca.putRed hv r)

/-- The frame rule at `evPut`. -/
theorem Rep.evPut {H : Homes} {D : Dec} (hH : H.OK) {p : PS} {s : State} (hR : Rep H D p s)
    {maxn f n v : Nat} {memo' : Array (FMemo TW)} {ev' : List (Option ((Nat × Nat) × Nat))}
    (hp : evPutP H.ev maxn f n v p.c.memo p.c.ev = .ok (memo', ev')) :
    Rep H D { p with c := { p.c with memo := memo', ev := ev' } } (NM.L2.evPut f n v s) :=
  hR.cache rfl rfl rfl rfl (hR.ca.evPut hH hp)

/-- **The reads of `T_EV` and of the full type memo on the packed state.** -/
theorem Rep.evGet {H : Homes} {D : Dec} {p : PS} {s : State} (hR : Rep H D p s) (f n : Nat) :
    evGetP H.ev p.c.memo p.c.ev f n = assoc (f, n) s.c.ev := evGetP_eq hR.ca.m f n

/-- **The read of the full type memo at a node key** (`tyt_get`, then `og_of_subject`): a zero
word is a miss; a word is a hit with the type it denotes and the origin of `T_TYO`. -/
theorem Rep.tyfGet {H : Homes} {D : Dec} {p : PS} {s : State} (hR : Rep H D p s) (n f : Nat) :
    match tytGetP H.tyt p.c.memo p.c.tyt f n with
    | none => assoc (TKey.node n f) s.c.t.tyf = none
    | some w => ∃ T, decT p.v.lts w = some T ∧ assoc (TKey.node n f) s.c.t.tyf =
        some (T, decO p.v.lts p.c.lsr p.c.lsq (tabGetP H.tyo p.c.tyo (.inl (f, n)))) := by
  cases hw : tytGetP H.tyt p.c.memo p.c.tyt f n with
  | none => exact (hR.ca.tyfN_miss f n).mpr hw
  | some w => exact hR.ca.tyfN_hit hw

/-- The same at a value key (`VTYF`). -/
theorem Rep.tyfGetV {H : Homes} {D : Dec} {p : PS} {s : State} (hR : Rep H D p s) (v : Nat) :
    match colGet p.c.vtyf v with
    | none => assoc (TKey.val v) s.c.t.tyf = none
    | some w => ∃ T, decT p.v.lts w = some T ∧ assoc (TKey.val v) s.c.t.tyf =
        some (T, decO p.v.lts p.c.lsr p.c.lsq (tabGetP H.tyo p.c.tyo (.inr v))) := by
  cases hw : colGet p.c.vtyf v with
  | none => exact (hR.ca.tyfV_miss v).mpr hw
  | some w => exact hR.ca.tyfV_hit hw

/-- **The stores of the full type memo on the packed state** are `putTyf2`. -/
theorem Rep.tyfPutN {H : Homes} {D : Dec} (hH : H.OK) {p : PS} {s : State} (hR : Rep H D p s)
    {maxn : Nat} {K : OCaps} {f n : Nat} {tw : TW} {og : Option (Nat × List (Nat × Nat))}
    {T : T2} {pd : Pend2} (hmiss : assoc (TKey.node n f) s.c.t.tyf = none)
    (hT : decT p.v.lts tw = some T) (hog : OgArg p.v.lts og pd) {c' : PC}
    (hp : tyfPutNP H maxn K f n tw og p.c = .ok c') :
    Rep H D { p with c := c' }
      (setT (fun t => { t with tyf := (TKey.node n f, (T, pd)) :: t.tyf }) s) :=
  hR.cache rfl rfl rfl rfl (hR.ca.tyfPutN hH hmiss hT hog hp)

theorem Rep.tyfPutV {H : Homes} {D : Dec} (hH : H.OK) {p : PS} {s : State} (hR : Rep H D p s)
    {K : OCaps} {v : Nat} (hv : v < s.vals.size) {tw : TW}
    {og : Option (Nat × List (Nat × Nat))} {T : T2} {pd : Pend2}
    (hmiss : assoc (TKey.val v) s.c.t.tyf = none) (hT : decT p.v.lts tw = some T)
    (hog : OgArg p.v.lts og pd) {c' : PC} (hp : tyfPutVP H K v tw og p.c = .ok c') :
    Rep H D { p with c := c' }
      (setT (fun t => { t with tyf := (TKey.val v, (T, pd)) :: t.tyf }) s) :=
  hR.cache rfl rfl rfl rfl (hR.ca.tyfPutV hH hv hmiss hT hog hp)

/-- **The comparison of two type ids is the comparison of the types** (`T2`). -/
theorem Rep.tyEq {H : Homes} {D : Dec} {p : PS} {s : State} (hR : Rep H D p s) {a b : TW}
    {A B : T2} (ha : decT p.v.lts a = some A) (hb : decT p.v.lts b = some B) :
    a = b ↔ A = B :=
  ⟨fun e => by subst e; exact Option.some.inj (ha.symm.trans hb),
    fun e => by subst e; exact hR.v.decT_inj ha hb⟩

/-- A primitive of the value store on the packed state. -/
def liftV {α : Type} (op : MP PV α) : MP PS α := fun p =>
  match op p.v with
  | .ok (a, v') => .ok (a, { p with v := v', c := p.c.fit v'.rows.size p.f.rows.size })
  | .error e => .error e

/-- A primitive of the frame store on the packed state. -/
def liftF {α : Type} (op : MP PF α) : MP PS α := fun p =>
  match op p.f with
  | .ok (a, f') => .ok (a, { p with f := f', c := p.c.fit p.v.rows.size f'.rows.size })
  | .error e => .error e

/-- **The frame rule for the value store**: a primitive that is its L2a counterpart on the
value store, where that counterpart changes the value rows only and drops none, keeps `Rep`. -/
theorem Rep.liftV {H : Homes} {D : Dec} {α : Type} {p : PS} {s : State} (hR : Rep H D p s)
    {op : MP PV α} {g : M α}
    (href : ∀ a v', op p.v = .ok (a, v') → ∃ s', g s = .ok (a, s') ∧ RepV H.v v' s')
    (hfr : ∀ a s', g s = .ok (a, s') → s'.frames = s.frames ∧ s'.nodes = s.nodes ∧
      s'.ct = s.ct ∧ s'.c = s.c ∧ s.vals.size ≤ s'.vals.size)
    (hlts : ∀ a v', op p.v = .ok (a, v') → v'.lts = p.v.lts)
    {a : α} {p' : PS} (h : NM.L2.liftV op p = .ok (a, p')) :
    ∃ s', g s = .ok (a, s') ∧ Rep H D p' s' := by
  unfold NM.L2.liftV at h
  split at h
  · rename_i a' v' hop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨s', hg, hV⟩ := href _ _ hop
    obtain ⟨hf, hn, hct, hc, hle⟩ := hfr _ _ hg
    refine ⟨s', hg, ⟨hV, hR.f.congr hf, hR.n.congr hn, hR.ct.congr hct, ?_⟩⟩
    have hC := hR.ca.fit (nv' := v'.rows.size) (nf' := p.f.rows.size)
      (by rw [hV.size]; exact hle) (by rw [hR.f.size]; exact Nat.le_refl _)
    show RepCa H (p.c.fit v'.rows.size p.f.rows.size) v'.lts s'.vals.size s'.frames.size s'.c
    rw [hc, ← hV.size, hf, ← hR.f.size, hlts _ _ hop]
    exact hC
  · exact nomatch h

/-- **The frame rule for the frame store.** -/
theorem Rep.liftF {H : Homes} {D : Dec} {α : Type} {p : PS} {s : State} (hR : Rep H D p s)
    {op : MP PF α} {g : M α}
    (href : ∀ a f', op p.f = .ok (a, f') → ∃ s', g s = .ok (a, s') ∧ RepF H.f H.far f' s')
    (hfr : ∀ a s', g s = .ok (a, s') → s'.vals = s.vals ∧ s'.nodes = s.nodes ∧
      s'.ct = s.ct ∧ s'.c = s.c ∧ s.frames.size ≤ s'.frames.size)
    {a : α} {p' : PS} (h : NM.L2.liftF op p = .ok (a, p')) :
    ∃ s', g s = .ok (a, s') ∧ Rep H D p' s' := by
  unfold NM.L2.liftF at h
  split at h
  · rename_i a' f' hop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨s', hg, hF⟩ := href _ _ hop
    obtain ⟨hv, hn, hct, hc, hle⟩ := hfr _ _ hg
    refine ⟨s', hg, ⟨hR.v.congr hv, hF, hR.n.congr hn, hR.ct.congr hct, ?_⟩⟩
    have hC := hR.ca.fit (nv' := p.v.rows.size) (nf' := f'.rows.size)
      (by rw [hR.v.size]; exact Nat.le_refl _) (by rw [hF.size]; exact hle)
    show RepCa H (p.c.fit p.v.rows.size f'.rows.size) p.v.lts s'.vals.size s'.frames.size s'.c
    rw [hc, ← hF.size, hv, ← hR.v.size]
    exact hC
  · exact nomatch h

theorem liftV_err {α : Type} {op : MP PV α} {p : PS} {e : Err}
    (h : liftV op p = .error e) : op p.v = .error e := by
  unfold liftV at h
  split at h
  · exact nomatch h
  · rename_i e' he; rw [he, Except.error.inj h]

theorem liftF_err {α : Type} {op : MP PF α} {p : PS} {e : Err}
    (h : liftF op p = .error e) : op p.f = .error e := by
  unfold liftF at h
  split at h
  · exact nomatch h
  · rename_i e' he; rw [he, Except.error.inj h]

/-! ### What the L2a store operations leave -/

theorem internV_frame {r : VRec} {v : Nat} {s s' : State} (h : internV r s = .ok (v, s')) :
    s'.frames = s.frames ∧ s'.nodes = s.nodes ∧ s'.ct = s.ct ∧ s'.c = s.c ∧
      s.vals.size ≤ s'.vals.size := by
  unfold internV at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨rfl, rfl, rfl, rfl, by rw [Array.size_push]; omega⟩
    · exact nomatch h

theorem mkApp2_frame {f : Nat} {more : List Nat} {v : Nat} {s s' : State}
    (h : mkApp2 f more s = .ok (v, s')) :
    s'.frames = s.frames ∧ s'.nodes = s.nodes ∧ s'.ct = s.ct ∧ s'.c = s.c ∧
      s.vals.size ≤ s'.vals.size := by
  unfold mkApp2 at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · split at h
    · split at h
      · exact internV_frame h
      · exact nomatch h
    · split at h
      · exact internV_frame h
      · exact nomatch h
    · exact nomatch h

theorem internF_frame {fr : FRec} {f : Nat} {s s' : State} (h : internF fr s = .ok (f, s')) :
    s'.vals = s.vals ∧ s'.nodes = s.nodes ∧ s'.ct = s.ct ∧ s'.c = s.c ∧
      s.frames.size ≤ s'.frames.size := by
  unfold internF at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨rfl, rfl, rfl, rfl, by rw [Array.size_push]; omega⟩
    · exact nomatch h

theorem frFor_frame {env n f : Nat} {s s' : State} (h : frFor env n s = .ok (f, s')) :
    s'.vals = s.vals ∧ s'.nodes = s.nodes ∧ s'.ct = s.ct ∧ s'.c = s.c ∧
      s.frames.size ≤ s'.frames.size := by
  unfold frFor at h
  split at h
  · exact internF_frame h
  · exact nomatch h

/-! ### The store primitives on the packed state -/

/-- **`intern`** on the packed state. -/
def internS (H : Homes) (K : VCaps) (w : VW) : MP PS Nat := liftV (internP H.v K w)

theorem internS_ok {H : Homes} {D : Dec} (hH : H.OK) {K : VCaps} (hK : K.rows ≤ vCap) {w : VW}
    {r : VRec} (hr : r ≠ .none) (hw : ∀ sp, VRep sp w r) {p p' : PS} {s : State}
    (hR : Rep H D p s) {v : Nat} (h : internS H K w p = .ok (v, p')) :
    ∃ s', internV r s = .ok (v, s') ∧ Rep H D p' s' :=
  hR.liftV (fun a v' ha => internP_ref hH.v hK hr hw p.v s hR.v a v' ha)
    (fun _ _ hg => internV_frame hg) (fun _ _ ha => internP_lts ha) h

theorem internS_err {H : Homes} {D : Dec} {K : VCaps} {w : VW} {p : PS} {s : State}
    (hR : Rep H D p s) {e : Err} (h : internS H K w p = .error e) : e = .cap :=
  internG_err hR.v (liftV_err h)

/-- **`mk_app`** on the packed state. -/
def mkAppS (H : Homes) (K : VCaps) (f : Nat) (more : List Nat) : MP PS Nat :=
  liftV (mkAppP H.v K f more)

theorem mkAppS_ok {H : Homes} {D : Dec} (hH : H.OK) {K : VCaps} (hK : K.rows ≤ vCap) {f : Nat}
    {more : List Nat} {p p' : PS} {s : State} (hR : Rep H D p s) {v : Nat}
    (h : mkAppS H K f more p = .ok (v, p')) :
    ∃ s', mkApp2 f more s = .ok (v, s') ∧ Rep H D p' s' :=
  hR.liftV (fun a v' ha => mkAppP_ref hH.v hK f more p.v s hR.v a v' ha)
    (fun _ _ hg => mkApp2_frame hg) (fun _ _ ha => mkAppP_lts ha) h

theorem mkAppS_err {H : Homes} {D : Dec} (hH : H.OK) {K : VCaps} (hK : K.rows ≤ vCap) {f : Nat}
    {more : List Nat} {p : PS} {s : State} (hR : Rep H D p s) {e : Err}
    (h : mkAppS H K f more p = .error e) : e = .cap ∨ ∃ e', mkApp2 f more s = .error e' :=
  (mkAppP_refT hH.v hK f more p.v s hR.v).2 e (liftV_err h)

/-- **`intern(V_LAMTY, n, f, 0)`** on the packed state. -/
def internLTS (H : Homes) (K : VCaps) (n f : Nat) : MP PS Nat := fun p =>
  match internLT H.v K n f p.v with
  | .ok (j, v') => .ok (j, { p with v := v' })
  | .error e => .error e

/-- **The interning of a λ-type on the packed state**: the flat state is the same and is still
represented; the word returned denotes `T2.lamTy n f`; every type word keeps its type. -/
theorem internLTS_ok {H : Homes} {D : Dec} (hH : H.OK) {K : VCaps} {n f : Nat} {p p' : PS}
    {s : State} (hR : Rep H D p s) {j : Nat} (h : internLTS H K n f p = .ok (j, p')) :
    Rep H D p' s ∧ decT p'.v.lts (.inr j) = some (.lamTy n f) ∧
      ∀ w T, decT p.v.lts w = some T → decT p'.v.lts w = some T := by
  unfold internLTS at h
  split at h
  · rename_i j' v' hop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hV, hd, hrows, -, hl⟩ := internLT_ok hH.v hR.v hop
    exact ⟨⟨hV, hR.f, hR.n, hR.ct, hR.ca.liftT hl⟩, hd, fun _ _ hw => decT_mono hl hw⟩
  · exact nomatch h

theorem internLTS_err {H : Homes} {D : Dec} {K : VCaps} {n f : Nat} {p : PS} {s : State}
    (hR : Rep H D p s) {e : Err} (h : internLTS H K n f p = .error e) : e = .cap := by
  unfold internLTS at h
  split at h
  · exact nomatch h
  · rename_i e' he
    obtain rfl := Except.error.inj h
    exact internLT_err hR.v he

/-- **`fr_commit`** on the packed state. -/
def frCommitS (H : Homes) (maxn cap : Nat) (w : FW) : MP PS Nat :=
  liftF (frCommitP H.f maxn cap w)

theorem frCommitS_ok {H : Homes} {D : Dec} (hH : H.OK) {maxn cap : Nat} (hcap : cap ≤ fCap)
    {w : FW} {fr : FRec} {p p' : PS} {s : State} (hR : Rep H D p s)
    (hw : FRep p.f.far.cells w fr) (hnt : NoTrail fr.slots) {f : Nat}
    (h : frCommitS H maxn cap w p = .ok (f, p')) :
    ∃ s', internF fr s = .ok (f, s') ∧ Rep H D p' s' :=
  hR.liftF (fun _ _ ha =>
      (frCommitP_ok hH.f hcap hR.f hw hnt ha).elim fun s' hs => ⟨s', hs.1, hs.2.1⟩)
    (fun _ _ hg => internF_frame hg) h

theorem frCommitS_err {H : Homes} {maxn cap : Nat} {w : FW} {p : PS} {e : Err}
    (h : frCommitS H maxn cap w p = .error e) : e = .cap := frCommitP_err (liftF_err h)

/-- **`fr_for`** on the packed state. -/
def frForS (H : Homes) (maxn cap : Nat) (nm : Nat) (lp : Bool) (env : Nat) : MP PS Nat :=
  liftF (frForP H.f maxn cap nm lp env)

theorem frForS_ok {H : Homes} {D : Dec} (hH : H.OK) {maxn cap : Nat} (hcap : cap ≤ fCap)
    {p p' : PS} {s : State} (hR : Rep H D p s) {n env nm f : Nat} {e : NEnt}
    (he : s.nodes[n]? = some e) (hm : ∀ i, e.mask.keep i = (Mask.ofWord nm).keep i)
    (h : frForS H maxn cap nm e.lp env p = .ok (f, p')) :
    ∃ s', frFor env n s = .ok (f, s') ∧ Rep H D p' s' :=
  hR.liftF (fun _ _ ha =>
      (frForP_ok hH.f hcap hR.f he hm ha).elim fun s' hs => ⟨s', hs.1, hs.2.1⟩)
    (fun _ _ hg => frFor_frame hg) h

/-- **`fr_for` with the node's words read from the packed node store** (`NMW`, `NLP`). -/
theorem frForS_node {H : Homes} {D : Dec} (hH : H.OK) {maxn cap : Nat} (hcap : cap ≤ fCap)
    {p p' : PS} {s : State} (hR : Rep H D p s) {n env f : Nat} {w : NW}
    (hw : p.ns[n]? = some w)
    (h : frForS H maxn cap w.nm (decide (w.flags % 2 = 1)) env p = .ok (f, p')) :
    ∃ s', frFor env n s = .ok (f, s') ∧ Rep H D p' s' := by
  have hlt : n < s.nodes.size := by
    rw [← hR.n.size]
    exact (Array.getElem?_eq_some_iff.mp hw).1
  have he : s.nodes[n]? = some s.nodes[n] := Array.getElem?_eq_getElem hlt
  obtain ⟨w', hw', hr⟩ := hR.n.row n _ he
  obtain rfl : w = w' := Option.some.inj (hw.symm.trans hw')
  rw [hR.n.lp he hw] at h
  exact frForS_ok hH hcap hR he hr.keep h

/-- **After `region_reset`**: a packed state whose stores represent those of a flat state with
no cache, and whose caches are the emptied ones, represents it. -/
theorem Rep.reset {H : Homes} {D : Dec} (hH : H.OK) {p : PS} {s : State}
    (hv : RepV H.v p.v s) (hf : RepF H.f H.far p.f s) (hn : RepN p.ns s)
    (hct : RepCt D.names D.llen D.rankOf p.ct s) (hc : s.c = {})
    {nl ncv te tt ti tc tg to : Nat}
    (he : 2 ≤ te) (ht : 2 ≤ tt) (hi : 2 ≤ ti) (hk : 2 ≤ tc) (hg : 2 ≤ tg) (ho : 2 ≤ to)
    (hp : p.c = PC.empty s.vals.size s.frames.size nl ncv te tt ti tc tg to) : Rep H D p s :=
  ⟨hv, hf, hn, hct, by rw [hp, hc]; exact RepCa.empty hH _ _ _ nl ncv he ht hi hk hg ho⟩

/-! ### The order of the probe of `T_EV` -/

/-- **A hit of `T_EV` is at a strict head** (`State.COK.evS`). -/
theorem ev_hit_strict {s : State} (hc : s.COK) {f n v : Nat} {e : NEnt} {a x hd : Nat}
    (hn : s.nodes[n]? = some e) (hr : e.row = .app a x hd) (h : assoc (f, n) s.c.ev = some v) :
    strictHead2 s hd f = true := by
  obtain ⟨e', a', x', hd', hn', hr', hs⟩ := hc.evS _ (assoc_mem h)
  obtain rfl : e = e' := Option.some.inj (hn.symm.trans hn')
  rw [hr] at hr'
  obtain ⟨-, -, rfl⟩ := NRec.app.inj hr'
  exact hs

/-- **The program's order is L2a's**: the probe before the strictness test (`eval_app2`,
`11_eval.pk:57-81`) answers what the test before the probe does (`eval`, `L2/Eval`). -/
theorem ev_probe_first {α : Type} {s : State} (hc : s.COK) {f n : Nat} {e : NEnt}
    {a x hd : Nat} (hn : s.nodes[n]? = some e) (hr : e.row = .app a x hd) (A : Nat → α)
    (B C : α) :
    (match assoc (f, n) s.c.ev with
      | some v => A v
      | none => if strictHead2 s hd f then B else C) =
    (if strictHead2 s hd f then
      (match assoc (f, n) s.c.ev with
        | some v => A v
        | none => B)
      else C) := by
  cases h : assoc (f, n) s.c.ev with
  | some v => rw [ev_hit_strict hc hn hr h]; rfl
  | none => rfl

end NM.L2

#print axioms NM.L2.ev_probe_first

#print axioms NM.L2.RepCa.evPut
#print axioms NM.L2.RepCa.tyfPutN
#print axioms NM.L2.RepCa.tyfPutV
#print axioms NM.L2.internLTS_ok
#print axioms NM.L2.Rep.tyEq
#print axioms NM.L2.RepCa.putTyioN
#print axioms NM.L2.RepCa.fit
#print axioms NM.L2.internS_ok
#print axioms NM.L2.mkAppS_ok
#print axioms NM.L2.frCommitS_ok
#print axioms NM.L2.frForS_node
#print axioms NM.L2.Rep.reset
