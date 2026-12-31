import ConPanqueque.NM.L2.PTab
import ConPanqueque.NM.L2.Refine

/-!
# NM/L2/RepV: the packed value store (U8, L2b): rows as words, the spine pool, `T_VT`

The first store of the packed state (`L2-ARCH.md` 2.3): a value row is its word fields `VW`
over the spine pool, and the hash-consing table `T_VT` is an open-addressing array of value
ids whose key is the row the id names (`L2/PTab`: `OA`).

* `decV`, `decV_of`: the row a word record decodes to; `VRep.append`: a row keeps its
  decoding when the pool grows at its end (so `mk_app` may extend a spine in place).
* `PV`, `RepV`: the packed value store and what it represents: the same number of rows, row
  for row the decoding, and the table holds exactly the ids `1 .. n - 1` and the λ-types (the
  `V_LAMTY` rows, which L2a does not have: `TW`, `VK`, `keyT`) under the invariant of `OA`, at
  a load below one half.
* `decT`, **`RepV.decT_inj`**: a type word of the program denotes a `T2`, and equal types are
  equal words; `internLT`, **`internLT_ok`**, `internLT_err`: `intern(V_LAMTY, n, f, 0)`.  The two facts of `State.WF` the proofs use (`v0`, `vnodup`)
  are part of the relation.
* `RepV.key`: **the row read**: the decoding of the words at an id is the row L2a holds.
* `internG`, **`internG_ok`**: the common body of `intern` and `mk_app`: the probe of `T_VT`
  for a row, else a new row (its words and the pool words it adds), the table write, the
  growth by rehash at load one half: it is `internV` of the row.
* **`internP_ref`**: `intern(tag, a, b, k)` of a row that is no spine refines `internV`.
* **`mkAppP_ref`**: `mk_app(f, more, n)` (`10_store.pk:369-446` at nm-pancake 2e2d75e: a spine
  extended, in place where the old spine ends the pool, copied otherwise; the two width tests)
  refines `mkApp2`.

What the model does not say: the program compares WORDS in its probe (`intern`: `a`, `b`, the
tag, for a projection the index; `mk_app`: the tag-and-count word, the head and the two
windows), the model compares decoded rows; the two agree where the fields a row does not use
are zero (`intern_new` writes them so).  The hash is a parameter.
-/

namespace NM.L2

/-! ## Decoding -/

/-- The row the word fields `w` decode to, over the pool `sp`. -/
def decV (sp : List Nat) (w : VW) : VRec :=
  if w.tag = 1 then .sort w.a
  else if w.tag = 6 then .const w.a w.b
  else if w.tag = 7 then .var w.a w.b
  else if w.tag = 8 then .lam w.a w.b
  else if w.tag = 9 then .pi w.a w.b
  else if w.tag = 11 then .app w.head ((sp.drop w.a).take w.nargs)
  else if w.tag = 12 then .proj w.a w.head w.b
  else if w.tag = 13 then .thunk w.a w.b
  else if 2 ≤ w.tag ∧ w.tag ≤ 5 then .lit w.tag w.a
  else .none

theorem decV_of {sp : List Nat} {w : VW} {r : VRec} (h : VRep sp w r) : decV sp w = r := by
  cases r with
  | none => simp only [VRep] at h; simp [decV, h]
  | sort l => obtain ⟨h1, h2⟩ := h; simp [decV, h1, h2]
  | lit k x =>
    obtain ⟨rfl, h2, h3, rfl⟩ := h
    have a1 : w.tag ≠ 1 := by omega
    have a2 : w.tag ≠ 6 := by omega
    have a3 : w.tag ≠ 7 := by omega
    have a4 : w.tag ≠ 8 := by omega
    have a5 : w.tag ≠ 9 := by omega
    have a6 : w.tag ≠ 11 := by omega
    have a7 : w.tag ≠ 12 := by omega
    have a8 : w.tag ≠ 13 := by omega
    have a9 : 2 ≤ w.tag ∧ w.tag ≤ 5 := by omega
    simp only [decV, a1, a2, a3, a4, a5, a6, a7, a8, a9, ↓reduceIte, and_self]
  | const c ls => obtain ⟨h1, h2, h3⟩ := h; simp [decV, h1, h2, h3]
  | var l ty => obtain ⟨h1, h2, h3⟩ := h; simp [decV, h1, h2, h3]
  | lam n f => obtain ⟨h1, h2, h3⟩ := h; simp [decV, h1, h2, h3]
  | pi n f => obtain ⟨h1, h2, h3⟩ := h; simp [decV, h1, h2, h3]
  | app hd args => obtain ⟨h1, h2, h3, h4⟩ := h; simp [decV, h1, h2, h4]
  | proj sn i v => obtain ⟨h1, h2, h3, h4⟩ := h; simp [decV, h1, h2, h3, h4]
  | thunk n f => obtain ⟨h1, h2, h3⟩ := h; simp [decV, h1, h2, h3]

/-- A window of the pool that is full keeps its content when the pool grows at its end. -/
theorem window_append {sp ext : List Nat} {a n : Nat} (h : ((sp.drop a).take n).length = n) :
    ((sp ++ ext).drop a).take n = (sp.drop a).take n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlen : n ≤ sp.length - a := by
      rw [List.length_take, List.length_drop] at h; omega
    have ha : a ≤ sp.length := by omega
    rw [List.drop_append_of_le_length ha, List.take_append_of_le_length (by simpa using hlen)]

/-- **A row keeps its decoding when the pool grows at its end.** -/
theorem VRep.append {sp : List Nat} {w : VW} {r : VRec} (ext : List Nat) (h : VRep sp w r) :
    VRep (sp ++ ext) w r := by
  cases r with
  | app hd args =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, h3, ?_⟩
    rw [window_append (by rw [h4, h3]), h4]
  | _ => exact h

/-! ## The packed value store -/

/-- **A key of `T_VT`**: a row of L2a, or a λ-type (the node and the frame of a `V_LAMTY` row,
`13_tc.pk:608`, `:758`). -/
abbrev VK := VRec ⊕ (Nat × Nat)

/-- **A value id of the program**: an id of L2a, or the index of a λ-type.  The program has one
id space (`G_VN`); which of its rows are `V_LAMTY` rows is what this sum records, and the
increasing map from the two index spaces to the program's ids belongs to the memory relation
(L2-ARCH 2.3, "Ids, not addresses"). -/
abbrev TW := Nat ⊕ Nat

/-- The capacities of the value store, in the program's units: the slots of `T_VT`, the ids
(`VEND - 1 - V0`: rows of both kinds), the words of the spine pool. -/
structure VCaps where
  slots : Nat
  rows : Nat
  pool : Nat

/-- **The packed value store**: the word fields of every value id of L2a, the spine pool, the
λ-types (the `V_LAMTY` rows: node and frame), and the slots of `T_VT` (`none` = an empty
slot). -/
structure PV where
  rows : Array VW
  sp : List Nat
  lts : Array (Nat × Nat) := #[]
  vt : List (Option TW)

/-- The row at an id, decoded (`none` outside the store). -/
def keyV (rows : Array VW) (sp : List Nat) (id : Nat) : VRec :=
  match rows[id]? with
  | some w => decV sp w
  | none => .none

/-- The key of a payload of `T_VT`. -/
def keyT (rows : Array VW) (sp : List Nat) (lts : Array (Nat × Nat)) : TW → VK
  | .inl id => .inl (keyV rows sp id)
  | .inr j => .inr ((lts[j]?).getD (0, 0))

theorem keyT_inr_ne (rows : Array VW) (sp : List Nat) (lts : Array (Nat × Nat)) (i : Nat)
    (x : VRec) : keyT rows sp lts (.inr i) ≠ .inl x :=
  fun h => nomatch (show (Sum.inr _ : VK) = Sum.inl x from h)

theorem keyT_inl_ne (rows : Array VW) (sp : List Nat) (lts : Array (Nat × Nat)) (i : Nat)
    (x : Nat × Nat) : keyT rows sp lts (.inl i) ≠ .inr x :=
  fun h => nomatch (show (Sum.inl _ : VK) = Sum.inr x from h)

/-- **The packed value store represents the value rows of `s`.**  `home n` is the home slot of
a key in a table of `n` slots.  The λ-types have no counterpart in `s` (decisions 14, 15): they
are hash-consed in the same table and are otherwise free. -/
structure RepV (home : Nat → VK → Nat) (p : PV) (s : State) : Prop where
  size : p.rows.size = s.vals.size
  row : ∀ (v : Nat) (r : VRec), s.vals[v]? = some r → ∃ w, p.rows[v]? = some w ∧ VRep p.sp w r
  v0 : s.vals[0]? = some .none
  nodup : ∀ (i j : Nat) (r : VRec), s.vals[i]? = some r → s.vals[j]? = some r → i = j
  tab : OA.Inv (keyT p.rows p.sp p.lts) (home p.vt.length) p.vt
  ids : ∀ id : Nat, (∃ j : Nat, p.vt[j]? = some (some (.inl id))) ↔ 0 < id ∧ id < s.vals.size
  lids : ∀ i : Nat, (∃ j : Nat, p.vt[j]? = some (some (.inr i))) ↔ i < p.lts.size
  room : 2 * OA.load p.vt < p.vt.length ∧ 2 ≤ p.vt.length

/-- **The row read**: the words at an id decode to the row L2a holds (`rowD`). -/
theorem RepV.key {home : Nat → VK → Nat} {p : PV} {s : State} (h : RepV home p s) (v : Nat) :
    keyV p.rows p.sp v = rowD s v := by
  unfold keyV rowD
  cases hv : s.vals[v]? with
  | some r =>
    obtain ⟨w, hw, hr⟩ := h.row v r hv
    rw [hw]
    exact decV_of hr
  | none =>
    have : p.rows[v]? = none := by
      rw [Array.getElem?_eq_none_iff] at hv ⊢
      rw [h.size]; exact hv
    rw [this]; rfl

/-- **The λ-types are hash-consed**: two indices with the same node and frame are one. -/
theorem RepV.lt_inj {home : Nat → VK → Nat} {p : PV} {s : State} (h : RepV home p s)
    {i j : Nat} {x : Nat × Nat} (hi : p.lts[i]? = some x) (hj : p.lts[j]? = some x) : i = j := by
  obtain ⟨a, ha⟩ := (h.lids i).mpr (lt_of_get hi)
  obtain ⟨b, hb⟩ := (h.lids j).mpr (lt_of_get hj)
  have hab := h.tab.uniq a b (.inr i) (.inr j) ha hb (by
    show (Sum.inr ((p.lts[i]?).getD (0, 0)) : VK) = Sum.inr ((p.lts[j]?).getD (0, 0))
    rw [hi, hj])
  rw [hab] at ha
  exact Sum.inr.inj (Option.some.inj (Option.some.inj (ha.symm.trans hb)))

/-! ## Type words -/

/-- **The type a type word of the program denotes** (`NM.L2.T2`): a value id of L2a, or the
λ-type of a `V_LAMTY` row. -/
def decT (lts : Array (Nat × Nat)) : TW → Option T2
  | .inl v => some (.val v)
  | .inr j => (lts[j]?).map fun x => .lamTy x.1 x.2

theorem decT_r (lts : Array (Nat × Nat)) (j : Nat) :
    decT lts (.inr j) = (lts[j]?).map fun x => .lamTy x.1 x.2 := rfl

theorem decT_inr {lts : Array (Nat × Nat)} {j n f : Nat} (h : lts[j]? = some (n, f)) :
    decT lts (.inr j) = some (.lamTy n f) := by
  rw [decT_r, h]; rfl

/-- **Equal types are equal words**: the program's comparison of two type ids is the comparison
of the `T2` they denote (the other direction is congruence). -/
theorem RepV.decT_inj {home : Nat → VK → Nat} {p : PV} {s : State} (h : RepV home p s)
    {a b : TW} {T : T2} (ha : decT p.lts a = some T) (hb : decT p.lts b = some T) : a = b := by
  cases a with
  | inl v =>
    cases b with
    | inl v' =>
      obtain rfl := Option.some.inj ha
      rw [T2.val.inj (Option.some.inj hb)]
    | inr j =>
      obtain rfl := Option.some.inj ha
      rw [decT_r] at hb
      cases hj : p.lts[j]? with
      | none => rw [hj] at hb; exact nomatch hb
      | some x => rw [hj] at hb; exact nomatch hb
  | inr i =>
    rw [decT_r] at ha
    cases hi : p.lts[i]? with
    | none => rw [hi] at ha; exact nomatch ha
    | some x =>
      rw [hi] at ha
      obtain rfl := Option.some.inj ha
      cases b with
      | inl v' => exact nomatch hb
      | inr j =>
        rw [decT_r] at hb
        cases hj : p.lts[j]? with
        | none => rw [hj] at hb; exact nomatch hb
        | some y =>
          rw [hj] at hb
          obtain ⟨e1, e2⟩ := T2.lamTy.inj (Option.some.inj hb)
          have hxy : y = x := Prod.ext e1 e2
          rw [hxy] at hj
          rw [h.lt_inj hi hj]

/-- A type word keeps its type when λ-types are added. -/
theorem decT_mono {lts lts' : Array (Nat × Nat)}
    (hl : ∀ (i : Nat) x, lts[i]? = some x → lts'[i]? = some x) {a : TW} {T : T2}
    (h : decT lts a = some T) : decT lts' a = some T := by
  cases a with
  | inl v => exact h
  | inr i =>
    rw [decT_r] at h ⊢
    cases hi : lts[i]? with
    | none => rw [hi] at h; exact nomatch h
    | some x => rw [hl i x hi]; rw [hi] at h; exact h

theorem findIx_unique {α : Type} [DecidableEq α] {xs : Array α} {a : α} {i : Nat}
    (h : xs[i]? = some a) (hn : ∀ i j : Nat, xs[i]? = some a → xs[j]? = some a → i = j) :
    findIx a xs.toList 0 = some i := by
  cases hf : findIx a xs.toList 0 with
  | none =>
    exact absurd (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact h)) (findIx_none hf)
  | some j =>
    obtain ⟨j', hj, hg⟩ := findIx_some hf
    rw [Array.getElem?_toList] at hg
    rw [hn i j' h hg]
    congr 1; omega

/-- The growth of `T_VT` after an insertion (`itab_grow`, `01_tab.pk:157-178`): at load one
half the ids are rehashed into an area of twice the size (a capacity failure beyond `maxn`
slots). -/
def growV (home : Nat → VK → Nat) (maxn : Nat) (rows : Array VW) (sp : List Nat)
    (lts : Array (Nat × Nat)) (vt : List (Option TW)) : Except Err (List (Option TW)) :=
  if 2 * OA.load vt < vt.length then .ok vt
  else if 2 * vt.length ≤ maxn then
    .ok (OA.rehash (keyT rows sp lts) (home (2 * vt.length)) (2 * vt.length) vt)
  else .error .cap

theorem growV_err {home : Nat → VK → Nat} {maxn : Nat} {rows : Array VW} {sp : List Nat}
    {lts : Array (Nat × Nat)} {vt : List (Option TW)} {e : Err}
    (h : growV home maxn rows sp lts vt = .error e) : e = .cap := by
  unfold growV at h
  split at h
  · exact nomatch h
  · split at h
    · exact nomatch h
    · exact (Except.error.inj h).symm

/-- **The table after a write and the growth**: the invariant, the payloads (those before and
the one written, whose key was absent), the load. -/
theorem growV_inv {home : Nat → VK → Nat} (hh : ∀ n k, 0 < n → home n k < n) {maxn : Nat}
    {rows : Array VW} {sp : List Nat} {lts : Array (Nat × Nat)} {vt vt' : List (Option TW)}
    (hI : OA.Inv (keyT rows sp lts) (home vt.length) vt)
    (hroom : 2 * OA.load vt < vt.length ∧ 2 ≤ vt.length) (x : TW)
    (hg : growV home maxn rows sp lts (OA.put (keyT rows sp lts) (home vt.length) vt x) =
      .ok vt') :
    OA.Inv (keyT rows sp lts) (home vt'.length) vt' ∧
      (2 * OA.load vt' < vt'.length ∧ 2 ≤ vt'.length) ∧
      ∀ y, (∃ j : Nat, vt'[j]? = some (some y)) ↔
        (y = x ∨ (keyT rows sp lts y ≠ keyT rows sp lts x ∧ ∃ j : Nat, vt[j]? = some (some y))) := by
  obtain ⟨hI1, hl1, hm1⟩ := OA.put_inv hI x (by omega)
  have hlen1 := OA.put_length (key := keyT rows sp lts) (home := home vt.length) (slots := vt)
    (x := x)
  unfold growV at hg
  split at hg
  · rename_i hno
    obtain rfl := Except.ok.inj hg
    exact ⟨by rw [hlen1]; exact hI1, ⟨hno, by rw [hlen1]; exact hroom.2⟩, hm1⟩
  · split at hg
    case isFalse => exact nomatch hg
    obtain rfl := Except.ok.inj hg
    obtain ⟨hI2, hlen2, hl2, hm2⟩ := OA.rehash_inv hI1
      (home' := home (2 * (OA.put (keyT rows sp lts) (home vt.length) vt x).length))
      (n' := 2 * (OA.put (keyT rows sp lts) (home vt.length) vt x).length)
      (fun k => hh _ k (by rw [hlen1]; omega))
      (by have := OA.load_le (OA.put (keyT rows sp lts) (home vt.length) vt x)
          rw [hlen1] at this ⊢; omega)
    refine ⟨by rw [hlen2]; exact hI2, ?_, fun y => by rw [hm2 y]; exact hm1 y⟩
    rw [hlen2]
    omega

/-- **The common body of `intern` and `mk_app`**: probe `T_VT` for the row `r`; a hit returns
the id; a miss writes the new row (`mk p`: its words and the words it adds to the pool) at the
next id, enters the id at the slot where the probe stopped, and grows the table.  The two
capacity tests are the program's: the ids of both kinds of rows (`VEND`), the pool. -/
def internG (home : Nat → VK → Nat) (K : VCaps) (r : VRec) (mk : PV → VW × List Nat) :
    MP PV Nat := fun p =>
  match OA.get (keyT p.rows p.sp p.lts) (home p.vt.length) p.vt (.inl r) with
  | some (.inl id) => .ok (id, p)
  | some (.inr _) => .error .internal
  | none =>
    if p.rows.size + p.lts.size < K.rows ∧ (p.sp ++ (mk p).2).length ≤ K.pool then
      match growV home K.slots (p.rows.push (mk p).1) (p.sp ++ (mk p).2) p.lts
          (OA.put (keyT (p.rows.push (mk p).1) (p.sp ++ (mk p).2) p.lts) (home p.vt.length) p.vt
            (.inl p.rows.size)) with
      | .ok vt' => .ok (p.rows.size, ⟨p.rows.push (mk p).1, p.sp ++ (mk p).2, p.lts, vt'⟩)
      | .error e => .error e
    else .error .cap

/-- **`internG` is `internV`**, from a packed store that represents the flat one, where the new
row's words decode to the row over the grown pool. -/
theorem internG_ok {home : Nat → VK → Nat} (hh : ∀ n k, 0 < n → home n k < n) {K : VCaps}
    (hK : K.rows ≤ vCap) {r : VRec} {mk : PV → VW × List Nat} {p : PV} {s : State}
    (hR : RepV home p s) (hr : r ≠ .none) (hmk : VRep (p.sp ++ (mk p).2) (mk p).1 r) {v : Nat}
    {p' : PV} (h : internG home K r mk p = .ok (v, p')) :
    ∃ s', internV r s = .ok (v, s') ∧ RepV home p' s' ∧ p'.lts = p.lts := by
  have hkey : ∀ id r', s.vals[id]? = some r' → keyV p.rows p.sp id = r' := fun id r' h' => by
    rw [hR.key, rowD_of h']
  unfold internG at h
  cases hg : OA.get (keyT p.rows p.sp p.lts) (home p.vt.length) p.vt (.inl r) with
  | some x =>
    rw [hg] at h
    cases x with
    | inr j => exact nomatch h
    | inl id =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨⟨j, hj⟩, hk⟩ := (OA.get_some_iff hR.tab).mp hg
      have hk : keyV p.rows p.sp id = r := Sum.inl.inj hk
      obtain ⟨-, hlt⟩ := (hR.ids id).mp ⟨j, hj⟩
      obtain ⟨r', hr'⟩ := get_of_lt hlt
      obtain rfl : r' = r := by rw [← hkey id r' hr', hk]
      refine ⟨s, ?_, hR, rfl⟩
      unfold internV
      rw [findIx_unique hr' (fun i j => hR.nodup i j r')]
  | none =>
    rw [hg] at h
    have habs : ∀ i : Nat, s.vals[i]? ≠ some r := by
      intro i hi
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [hR.v0] at hi; exact absurd (Option.some.inj hi).symm hr
        · exact h0
      obtain ⟨j, hj⟩ := (hR.ids i).mpr ⟨hi0, lt_of_get hi⟩
      exact (OA.get_none_iff hR.tab).mp hg j (.inl i) hj (by
        show (Sum.inl (keyV p.rows p.sp i) : VK) = Sum.inl r
        rw [hkey i r hi])
    have hfi : findIx r s.vals.toList 0 = none := by
      cases hf : findIx r s.vals.toList 0 with
      | none => rfl
      | some i =>
        obtain ⟨j, -, hj⟩ := findIx_some hf
        rw [Array.getElem?_toList] at hj
        exact absurd hj (habs j)
    dsimp only at h
    split at h
    case isFalse => exact nomatch h
    rename_i hcap
    split at h
    case h_2 => exact nomatch h
    rename_i vt' hgrow
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    have h0 : 0 < s.vals.size := lt_of_get hR.v0
    refine ⟨{ s with vals := s.vals.push r }, ?_, ?_, rfl⟩
    · unfold internV
      rw [hfi]
      have : s.vals.size < vCap := by have := hR.size; omega
      rw [ite_eq_left this, hR.size]
    -- the new store
    have hkey' : ∀ id r', (s.vals.push r)[id]? = some r' →
        keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2) id = r' := by
      intro id r' h'
      unfold keyV
      rcases get_push_cases h' with h' | ⟨rfl, rfl⟩
      · obtain ⟨w, hw, hv⟩ := hR.row id r' h'
        rw [get_push_old hw]
        exact decV_of (hv.append _)
      · have : (p.rows.push (mk p).1)[s.vals.size]? = some (mk p).1 := by
          rw [← hR.size]; simp
        rw [this]
        exact decV_of hmk
    have hrow' : ∀ (v : Nat) (r' : VRec), (s.vals.push r)[v]? = some r' →
        ∃ w, (p.rows.push (mk p).1)[v]? = some w ∧ VRep (p.sp ++ (mk p).2) w r' := by
      intro v r' h'
      rcases get_push_cases h' with h' | ⟨rfl, rfl⟩
      · obtain ⟨w, hw, hv⟩ := hR.row v r' h'
        exact ⟨w, get_push_old hw, hv.append _⟩
      · exact ⟨(mk p).1, by rw [← hR.size]; simp, hmk⟩
    have hI0 : OA.Inv (keyT (p.rows.push (mk p).1) (p.sp ++ (mk p).2) p.lts) (home p.vt.length)
        p.vt :=
      hR.tab.congr fun j x hx => by
        cases x with
        | inr i => rfl
        | inl x =>
          obtain ⟨-, hlt⟩ := (hR.ids x).mp ⟨j, hx⟩
          obtain ⟨r', hr'⟩ := get_of_lt hlt
          show (Sum.inl (keyV _ _ x) : VK) = Sum.inl (keyV _ _ x)
          rw [hkey x r' hr', hkey' x r' (get_push_old hr')]
    obtain ⟨hI2, hroom2, hm2⟩ := growV_inv hh hI0 hR.room _ hgrow
    have hv0 : (s.vals.push r)[0]? = some .none := get_push_old hR.v0
    have hnd : ∀ (i j : Nat) (r' : VRec), (s.vals.push r)[i]? = some r' →
        (s.vals.push r)[j]? = some r' → i = j := by
      intro i j r' h1 h2
      rcases get_push_cases h1 with g1 | ⟨rfl, rfl⟩
      · rcases get_push_cases h2 with g2 | ⟨rfl, rfl⟩
        · exact hR.nodup i j r' g1 g2
        · exact absurd g1 (habs i)
      · rcases get_push_cases h2 with g2 | ⟨rfl, -⟩
        · exact absurd g2 (habs j)
        · rfl
    have hsz : (p.rows.push (mk p).1).size = (s.vals.push r).size := by
      rw [Array.size_push, Array.size_push, hR.size]
    refine ⟨hsz, hrow', hv0, hnd, hI2, fun id => ?_, fun i => ?_, hroom2⟩
    · rw [hm2 (.inl id), Array.size_push]
      constructor
      · rintro (he | ⟨-, hj⟩)
        · have := Sum.inl.inj he; have := hR.size; omega
        · have := (hR.ids id).mp hj; omega
      · rintro ⟨hid0, hid⟩
        by_cases he : id = p.rows.size
        · exact Or.inl (by rw [he])
        · have hlt : id < s.vals.size := by have := hR.size; omega
          obtain ⟨r', hr'⟩ := get_of_lt hlt
          refine Or.inr ⟨fun hk => ?_, (hR.ids id).mpr ⟨hid0, hlt⟩⟩
          have hk : keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2) id =
              keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2) p.rows.size := Sum.inl.inj hk
          rw [hkey' id r' (get_push_old hr'), hkey' p.rows.size r (by rw [hR.size]; simp)] at hk
          subst hk
          exact habs id hr'
    · rw [hm2 (.inr i)]
      constructor
      · rintro (he | ⟨-, hj⟩)
        · exact nomatch he
        · exact (hR.lids i).mp hj
      · intro hi
        exact Or.inr ⟨keyT_inr_ne _ _ _ _ _, (hR.lids i).mpr hi⟩

/-- **`internG` fails at a capacity only** (the ids, the pool or the table). -/
theorem internG_err {home : Nat → VK → Nat} {K : VCaps} {r : VRec} {mk : PV → VW × List Nat}
    {p : PV} {s : State} (hR : RepV home p s) {e : Err} (h : internG home K r mk p = .error e) :
    e = .cap := by
  unfold internG at h
  cases hg : OA.get (keyT p.rows p.sp p.lts) (home p.vt.length) p.vt (.inl r) with
  | some x =>
    rw [hg] at h
    cases x with
    | inl id => exact nomatch h
    | inr j => exact absurd ((OA.get_some_iff hR.tab).mp hg).2 (keyT_inr_ne _ _ _ _ _)
  | none =>
    rw [hg] at h
    dsimp only at h
    split at h
    · split at h
      · exact nomatch h
      · rename_i e' hg'
        obtain rfl := Except.error.inj h
        exact growV_err hg'
    · exact (Except.error.inj h).symm

/-- `internG` adds no λ-type. -/
theorem internG_lts {home : Nat → VK → Nat} {K : VCaps} {r : VRec} {mk : PV → VW × List Nat}
    {p p' : PV} {v : Nat} (h : internG home K r mk p = .ok (v, p')) : p'.lts = p.lts := by
  unfold internG at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · exact nomatch h
  · split at h
    · split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
      · exact nomatch h
    · exact nomatch h

/-! ## λ-types -/

/-- **`intern(V_LAMTY, n, f, 0)`** (`13_tc.pk:608`, `:758`): the probe of `T_VT` for the
λ-type; a miss makes its row at the next id of the program and enters it. -/
def internLT (home : Nat → VK → Nat) (K : VCaps) (n f : Nat) : MP PV Nat := fun p =>
  match OA.get (keyT p.rows p.sp p.lts) (home p.vt.length) p.vt (.inr (n, f)) with
  | some (.inr j) => .ok (j, p)
  | some (.inl _) => .error .internal
  | none =>
    if p.rows.size + p.lts.size < K.rows then
      match growV home K.slots p.rows p.sp (p.lts.push (n, f))
          (OA.put (keyT p.rows p.sp (p.lts.push (n, f))) (home p.vt.length) p.vt
            (.inr p.lts.size)) with
      | .ok vt' => .ok (p.lts.size, { p with lts := p.lts.push (n, f), vt := vt' })
      | .error e => .error e
    else .error .cap

theorem keyT_push_lt (rows : Array VW) (sp : List Nat) (lts : Array (Nat × Nat)) (x : Nat × Nat)
    {y : TW} (hy : ∀ i, y = .inr i → i < lts.size) :
    keyT rows sp (lts.push x) y = keyT rows sp lts y := by
  cases y with
  | inl id => rfl
  | inr i =>
    obtain ⟨z, hz⟩ := get_of_lt (hy i rfl)
    show (Sum.inr (((lts.push x)[i]?).getD (0, 0)) : VK) = Sum.inr ((lts[i]?).getD (0, 0))
    rw [get_push_old hz, hz]

/-- **The interning of a λ-type**: the word returned denotes `T2.lamTy n f`; the flat state is
the same and is still represented; the rows and the pool are untouched and every earlier
λ-type keeps its index. -/
theorem internLT_ok {home : Nat → VK → Nat} (hh : ∀ n k, 0 < n → home n k < n) {K : VCaps}
    {n f : Nat} {p p' : PV} {s : State} (hR : RepV home p s) {j : Nat}
    (h : internLT home K n f p = .ok (j, p')) :
    RepV home p' s ∧ decT p'.lts (.inr j) = some (.lamTy n f) ∧ p'.rows = p.rows ∧
      p'.sp = p.sp ∧ ∀ (i : Nat) x, p.lts[i]? = some x → p'.lts[i]? = some x := by
  unfold internLT at h
  cases hg : OA.get (keyT p.rows p.sp p.lts) (home p.vt.length) p.vt (.inr (n, f)) with
  | some x =>
    rw [hg] at h
    cases x with
    | inl id => exact nomatch h
    | inr i =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨⟨a, ha⟩, hk⟩ := (OA.get_some_iff hR.tab).mp hg
      have hk : (p.lts[i]?).getD (0, 0) = (n, f) := Sum.inr.inj hk
      obtain ⟨x, hx⟩ := get_of_lt ((hR.lids i).mp ⟨a, ha⟩)
      rw [hx] at hk
      obtain rfl : x = (n, f) := hk
      exact ⟨hR, decT_inr hx, rfl, rfl, fun _ _ h' => h'⟩
  | none =>
    rw [hg] at h
    dsimp only at h
    split at h
    case isFalse => exact nomatch h
    split at h
    case h_2 => exact nomatch h
    rename_i vt' hgrow
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    have habs : ∀ i : Nat, p.lts[i]? ≠ some (n, f) := by
      intro i hi
      obtain ⟨a, ha⟩ := (hR.lids i).mpr (lt_of_get hi)
      exact (OA.get_none_iff hR.tab).mp hg a (.inr i) ha (by
        show (Sum.inr ((p.lts[i]?).getD (0, 0)) : VK) = Sum.inr (n, f)
        rw [hi]; rfl)
    have hI0 : OA.Inv (keyT p.rows p.sp (p.lts.push (n, f))) (home p.vt.length) p.vt :=
      hR.tab.congr fun a y hy =>
        keyT_push_lt p.rows p.sp p.lts (n, f) fun i hi => (hR.lids i).mp ⟨a, hi ▸ hy⟩
    obtain ⟨hI2, hroom2, hm2⟩ := growV_inv hh hI0 hR.room _ hgrow
    have hnew : (p.lts.push (n, f))[p.lts.size]? = some (n, f) := by simp
    refine ⟨⟨hR.size, hR.row, hR.v0, hR.nodup, hI2, fun id => ?_, fun i => ?_, hroom2⟩,
      decT_inr hnew, rfl, rfl, fun _ _ h' => get_push_old h'⟩
    · rw [hm2 (.inl id), ← hR.ids id]
      constructor
      · rintro (he | ⟨-, hj⟩)
        · exact nomatch he
        · exact hj
      · intro hj
        exact Or.inr ⟨keyT_inl_ne _ _ _ _ _, hj⟩
    · rw [hm2 (.inr i), Array.size_push]
      constructor
      · rintro (he | ⟨-, hj⟩)
        · have := Sum.inr.inj he; omega
        · have := (hR.lids i).mp hj; omega
      · intro hi
        by_cases he : i = p.lts.size
        · exact Or.inl (by rw [he])
        · have hlt : i < p.lts.size := by omega
          obtain ⟨x, hx⟩ := get_of_lt hlt
          refine Or.inr ⟨fun hk => ?_, (hR.lids i).mpr hlt⟩
          have hk : ((p.lts.push (n, f))[i]?).getD (0, 0) =
              ((p.lts.push (n, f))[p.lts.size]?).getD (0, 0) := Sum.inr.inj hk
          rw [get_push_old hx, hnew] at hk
          exact habs i (by rw [hx]; exact congrArg some hk)

/-- **The interning of a λ-type fails at a capacity only.** -/
theorem internLT_err {home : Nat → VK → Nat} {K : VCaps} {n f : Nat} {p : PV} {s : State}
    (hR : RepV home p s) {e : Err} (h : internLT home K n f p = .error e) : e = .cap := by
  unfold internLT at h
  cases hg : OA.get (keyT p.rows p.sp p.lts) (home p.vt.length) p.vt (.inr (n, f)) with
  | some x =>
    rw [hg] at h
    cases x with
    | inr j => exact nomatch h
    | inl id => exact absurd ((OA.get_some_iff hR.tab).mp hg).2 (keyT_inl_ne _ _ _ _ _)
  | none =>
    rw [hg] at h
    dsimp only at h
    split at h
    · split at h
      · exact nomatch h
      · rename_i e' hg'
        obtain rfl := Except.error.inj h
        exact growV_err hg'
    · exact (Except.error.inj h).symm

/-! ## `intern` and `mk_app` -/

/-- `internG_ok` in the form of a refinement. -/
theorem internG_ref {home : Nat → VK → Nat} (hh : ∀ n k, 0 < n → home n k < n) {K : VCaps}
    (hK : K.rows ≤ vCap) {r : VRec} {mk : PV → VW × List Nat} {p : PV} {s : State}
    (hR : RepV home p s) (hr : r ≠ .none) (hmk : VRep (p.sp ++ (mk p).2) (mk p).1 r) {v : Nat}
    {p' : PV} (h : internG home K r mk p = .ok (v, p')) :
    ∃ s', internV r s = .ok (v, s') ∧ RepV home p' s' :=
  (internG_ok hh hK hR hr hmk h).imp fun _ h' => ⟨h'.1, h'.2.1⟩

/-- **`intern(tag, a, b, k)`** for a row that is no spine: the word fields are the arguments
(`10_store.pk:324-367`); nothing is added to the pool. -/
def internP (home : Nat → VK → Nat) (K : VCaps) (w : VW) : MP PV Nat := fun p =>
  internG home K (decV p.sp w) (fun _ => (w, [])) p

/-- **`intern` refines `internV`**, for word fields that hold the row over any pool. -/
theorem internP_ref {home : Nat → VK → Nat} (hh : ∀ n k, 0 < n → home n k < n) {K : VCaps} (hK : K.rows ≤ vCap)
    {w : VW} {r : VRec} (hr : r ≠ .none) (hw : ∀ sp, VRep sp w r) :
    Ref (RepV home) (internP home K w) (internV r) := by
  intro p s hR v p' h
  unfold internP at h
  rw [decV_of (hw p.sp)] at h
  exact internG_ref hh hK hR hr (by simpa using hw p.sp) h

/-- **`mk_app(f, more, n)`** (`10_store.pk:369-446`): nothing for no argument; the spine of `f`
extended if `f` is a spine, else a new spine with head `f`; at most `65535` arguments.  A new
row shares the old window where it ends the pool (`share`), else the old arguments are copied
to the end of the pool; the word `b` holds the last argument. -/
def mkAppP (home : Nat → VK → Nat) (K : VCaps) (f : Nat) (more : List Nat) : MP PV Nat :=
  fun p =>
  match more with
  | [] => .ok (f, p)
  | _ :: _ =>
    match p.rows[f]? with
    | none => .error .internal
    | some wf =>
      if wf.tag = 11 then
        (if wf.nargs + more.length ≤ 65535 then
          internG home K (.app wf.head ((p.sp.drop wf.a).take wf.nargs ++ more))
            (fun q =>
              if wf.a + wf.nargs = q.sp.length then
                (⟨wf.a, more.getLastD 0, wf.head, 11, wf.nargs + more.length⟩, more)
              else
                (⟨q.sp.length, more.getLastD 0, wf.head, 11, wf.nargs + more.length⟩,
                  (q.sp.drop wf.a).take wf.nargs ++ more)) p
        else .error .cap)
      else
        (if more.length ≤ 65535 then
          internG home K (.app f more)
            (fun q => (⟨q.sp.length, more.getLastD 0, f, 11, more.length⟩, more)) p
        else .error .cap)

/-- **`mk_app` refines `mkApp2`.** -/
theorem mkAppP_ref {home : Nat → VK → Nat} (hh : ∀ n k, 0 < n → home n k < n) {K : VCaps} (hK : K.rows ≤ vCap)
    (f : Nat) (more : List Nat) : Ref (RepV home) (mkAppP home K f more) (mkApp2 f more) := by
  intro p s hR v p' h
  unfold mkAppP at h
  unfold mkApp2
  cases more with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨s, rfl, hR⟩
  | cons m ms =>
    dsimp only at h ⊢
    cases hf : p.rows[f]? with
    | none => rw [hf] at h; exact nomatch h
    | some wf =>
      rw [hf] at h
      dsimp only at h
      have hfl : f < s.vals.size := by rw [← hR.size]; exact lt_of_get hf
      obtain ⟨rf, hrf⟩ := get_of_lt hfl
      obtain ⟨w', hw', hv⟩ := hR.row f rf hrf
      obtain rfl : wf = w' := Option.some.inj (hf.symm.trans hw')
      rw [hrf]
      have hnew : ∀ (off : Nat) (hd : Nat) (xs : List Nat),
          ((p.sp ++ xs).drop off).take xs.length = xs → off = p.sp.length →
          VRep (p.sp ++ xs) ⟨off, (m :: ms).getLastD 0, hd, 11, xs.length⟩ (.app hd xs) :=
        fun off hd xs hx _ => ⟨rfl, rfl, rfl, hx⟩
      by_cases ht : wf.tag = 11
      · rw [ite_eq_left ht] at h
        cases rf with
        | app hd args =>
          obtain ⟨-, h2, h3, h4⟩ := hv
          dsimp only
          have h4' : (p.sp.drop wf.a).take args.length = args := h3 ▸ h4
          rw [h2, h4] at h
          rw [h3] at h
          split at h
          case isFalse => exact nomatch h
          rename_i hle
          rw [ite_eq_left hle]
          refine internG_ref hh hK hR (by simp) ?_ h
          by_cases hsh : wf.a + args.length = p.sp.length
          · rw [ite_eq_left hsh]
            refine ⟨rfl, rfl, by simp, ?_⟩
            dsimp only
            have hd' : p.sp.drop wf.a = args := by
              have hl : (p.sp.drop wf.a).length = args.length := by
                rw [List.length_drop]; omega
              have := h4'
              rw [← hl, List.take_length] at this
              exact this
            rw [List.drop_append_of_le_length (by omega), hd', ← List.length_append,
              List.take_length]
          · rw [ite_eq_right hsh, h4']
            refine ⟨rfl, rfl, by simp, ?_⟩
            dsimp only
            rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length,
              List.nil_append, ← List.length_append, List.take_length]
        | _ => simp only [VRep] at hv; omega
      · rw [ite_eq_right ht] at h
        split at h
        case isFalse => exact nomatch h
        rename_i hle
        have hres : ∃ s', internV (.app f (m :: ms)) s = .ok (v, s') ∧ RepV home p' s' := by
          refine internG_ref hh hK hR (by simp) ?_ h
          refine ⟨rfl, rfl, rfl, ?_⟩
          dsimp only
          rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append,
            List.take_length]
        cases rf with
        | app hd args => exact absurd hv.1 ht
        | _ => (dsimp only; rw [ite_eq_left hle]; exact hres)

/-- **`intern`, with fault-freedom.** -/
theorem internP_refT {home : Nat → VK → Nat} (hh : ∀ n k, 0 < n → home n k < n) {K : VCaps} (hK : K.rows ≤ vCap)
    {w : VW} {r : VRec} (hr : r ≠ .none) (hw : ∀ sp, VRep sp w r) :
    RefT (RepV home) (internP home K w) (internV r) :=
  fun p s hR => ⟨internP_ref hh hK hr hw p s hR, fun _ h => .inl (internG_err hR h)⟩

/-- **`mk_app`, with fault-freedom**: it fails at a capacity (the value store, the table, the
argument count) or where `mkApp2` fails (no row at `f`). -/
theorem mkAppP_refT {home : Nat → VK → Nat} (hh : ∀ n k, 0 < n → home n k < n) {K : VCaps} (hK : K.rows ≤ vCap)
    (f : Nat) (more : List Nat) : RefT (RepV home) (mkAppP home K f more) (mkApp2 f more) := by
  intro p s hR
  refine ⟨mkAppP_ref hh hK f more p s hR, fun e h => ?_⟩
  unfold mkAppP at h
  cases more with
  | nil => exact nomatch h
  | cons m ms =>
    dsimp only at h
    cases hf : p.rows[f]? with
    | none =>
      refine .inr ⟨.internal, ?_⟩
      have hn : s.vals[f]? = none := by
        rw [Array.getElem?_eq_none_iff] at hf ⊢
        rw [← hR.size]; exact hf
      unfold mkApp2
      simp only [hn]
    | some wf =>
      rw [hf] at h
      dsimp only at h
      split at h
      · split at h
        · exact .inl (internG_err hR h)
        · exact .inl (Except.error.inj h).symm
      · split at h
        · exact .inl (internG_err hR h)
        · exact .inl (Except.error.inj h).symm

theorem internP_lts {home : Nat → VK → Nat} {K : VCaps} {w : VW} {p p' : PV} {v : Nat}
    (h : internP home K w p = .ok (v, p')) : p'.lts = p.lts := internG_lts h

theorem mkAppP_lts {home : Nat → VK → Nat} {K : VCaps} {f : Nat} {more : List Nat} {p p' : PV}
    {v : Nat} (h : mkAppP home K f more p = .ok (v, p')) : p'.lts = p.lts := by
  unfold mkAppP at h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h); rfl
  · split at h
    · exact nomatch h
    · split at h
      · split at h
        · exact internG_lts h
        · exact nomatch h
      · split at h
        · exact internG_lts h
        · exact nomatch h

end NM.L2

#print axioms NM.L2.internG_ok
#print axioms NM.L2.internLT_ok
#print axioms NM.L2.RepV.decT_inj
#print axioms NM.L2.internP_ref
#print axioms NM.L2.mkAppP_ref
#print axioms NM.L2.mkAppP_refT
