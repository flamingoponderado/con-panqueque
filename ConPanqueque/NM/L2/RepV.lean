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
  for row the decoding, and the table holds exactly the ids `1 .. n - 1` under the invariant of
  `OA`, at a load below one half.  The two facts of `State.WF` the proofs use (`v0`, `vnodup`)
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

/-- **The packed value store**: the word fields of every value id, the spine pool, and the
slots of `T_VT` (value ids; `none` = an empty slot). -/
structure PV where
  rows : Array VW
  sp : List Nat
  vt : List (Option Nat)

/-- The row at an id, decoded (`none` outside the store): the key of the id in `T_VT`. -/
def keyV (rows : Array VW) (sp : List Nat) (id : Nat) : VRec :=
  match rows[id]? with
  | some w => decV sp w
  | none => .none

/-- **The packed value store represents the value rows of `s`.**  `home n` is the home slot of
a row in a table of `n` slots. -/
structure RepV (home : Nat → VRec → Nat) (p : PV) (s : State) : Prop where
  size : p.rows.size = s.vals.size
  row : ∀ (v : Nat) (r : VRec), s.vals[v]? = some r → ∃ w, p.rows[v]? = some w ∧ VRep p.sp w r
  v0 : s.vals[0]? = some .none
  nodup : ∀ (i j : Nat) (r : VRec), s.vals[i]? = some r → s.vals[j]? = some r → i = j
  tab : OA.Inv (keyV p.rows p.sp) (home p.vt.length) p.vt
  ids : ∀ id : Nat, (∃ j : Nat, p.vt[j]? = some (some id)) ↔ 0 < id ∧ id < s.vals.size
  room : 2 * OA.load p.vt < p.vt.length ∧ 2 ≤ p.vt.length

/-- **The row read**: the words at an id decode to the row L2a holds (`rowD`). -/
theorem RepV.key {home : Nat → VRec → Nat} {p : PV} {s : State} (h : RepV home p s) (v : Nat) :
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
def growV (home : Nat → VRec → Nat) (maxn : Nat) (rows : Array VW) (sp : List Nat)
    (vt : List (Option Nat)) : Except Err (List (Option Nat)) :=
  if 2 * OA.load vt < vt.length then .ok vt
  else if 2 * vt.length ≤ maxn then
    .ok (OA.rehash (keyV rows sp) (home (2 * vt.length)) (2 * vt.length) vt)
  else .error .cap

/-- **The common body of `intern` and `mk_app`**: probe `T_VT` for the row `r`; a hit returns
the id; a miss writes the new row (`mk p`: its words and the words it adds to the pool) at the
next id, enters the id at the slot where the probe stopped, and grows the table. -/
def internG (home : Nat → VRec → Nat) (maxn : Nat) (r : VRec) (mk : PV → VW × List Nat) :
    MP PV Nat := fun p =>
  match OA.get (keyV p.rows p.sp) (home p.vt.length) p.vt r with
  | some id => .ok (id, p)
  | none =>
    if p.rows.size < vCap then
      match growV home maxn (p.rows.push (mk p).1) (p.sp ++ (mk p).2)
          (OA.put (keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2)) (home p.vt.length) p.vt
            p.rows.size) with
      | .ok vt' => .ok (p.rows.size, ⟨p.rows.push (mk p).1, p.sp ++ (mk p).2, vt'⟩)
      | .error e => .error e
    else .error .cap

/-- **`internG` is `internV`**, from a packed store that represents the flat one, where the new
row's words decode to the row over the grown pool. -/
theorem internG_ok {home : Nat → VRec → Nat} (hh : ∀ n k, 0 < n → home n k < n) {maxn : Nat}
    {r : VRec} {mk : PV → VW × List Nat} {p : PV} {s : State} (hR : RepV home p s)
    (hr : r ≠ .none) (hmk : VRep (p.sp ++ (mk p).2) (mk p).1 r) {v : Nat} {p' : PV}
    (h : internG home maxn r mk p = .ok (v, p')) :
    ∃ s', internV r s = .ok (v, s') ∧ RepV home p' s' := by
  have hkey : ∀ id r', s.vals[id]? = some r' → keyV p.rows p.sp id = r' := fun id r' h' => by
    rw [hR.key, rowD_of h']
  unfold internG at h
  cases hg : OA.get (keyV p.rows p.sp) (home p.vt.length) p.vt r with
  | some id =>
    rw [hg] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨⟨j, hj⟩, hk⟩ := (OA.get_some_iff hR.tab).mp hg
    obtain ⟨-, hlt⟩ := (hR.ids id).mp ⟨j, hj⟩
    obtain ⟨r', hr'⟩ := get_of_lt hlt
    obtain rfl : r' = r := by rw [← hkey id r' hr', hk]
    refine ⟨s, ?_, hR⟩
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
      exact (OA.get_none_iff hR.tab).mp hg j i hj (hkey i r hi)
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
    refine ⟨{ s with vals := s.vals.push r }, ?_, ?_⟩
    · unfold internV
      rw [hfi]
      simp only [← hR.size, hcap, ↓reduceIte]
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
    have hI0 : OA.Inv (keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2)) (home p.vt.length) p.vt :=
      hR.tab.congr fun j x hx => by
        obtain ⟨-, hlt⟩ := (hR.ids x).mp ⟨j, hx⟩
        obtain ⟨r', hr'⟩ := get_of_lt hlt
        rw [hkey x r' hr', hkey' x r' (get_push_old hr')]
    obtain ⟨hI1, hl1, hm1⟩ := OA.put_inv hI0 p.rows.size (by have := hR.room; omega)
    have hids1 : ∀ id : Nat,
        (∃ j : Nat, (OA.put (keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2)) (home p.vt.length)
          p.vt p.rows.size)[j]? = some (some id)) ↔ 0 < id ∧ id < (s.vals.push r).size := by
      intro id
      rw [hm1 id, Array.size_push]
      constructor
      · rintro (rfl | ⟨-, hj⟩)
        · rw [hR.size]; omega
        · have := (hR.ids id).mp hj; omega
      · rintro ⟨hid0, hid⟩
        by_cases he : id = p.rows.size
        · exact Or.inl he
        · have hlt : id < s.vals.size := by have := hR.size; omega
          obtain ⟨r', hr'⟩ := get_of_lt hlt
          refine Or.inr ⟨?_, (hR.ids id).mpr ⟨hid0, hlt⟩⟩
          rw [hkey' id r' (get_push_old hr'), hkey' p.rows.size r (by rw [hR.size]; simp)]
          rintro rfl
          exact habs id hr'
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
    have hlen1 := OA.put_length (key := keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2))
      (home := home p.vt.length) (slots := p.vt) (x := p.rows.size)
    unfold growV at hgrow
    split at hgrow
    · rename_i hno
      obtain rfl := Except.ok.inj hgrow
      exact ⟨hsz, hrow', hv0, hnd, by rw [hlen1]; exact hI1, hids1,
        ⟨hno, by rw [hlen1]; exact hR.room.2⟩⟩
    · split at hgrow
      case isFalse => exact nomatch hgrow
      obtain rfl := Except.ok.inj hgrow
      have hroom := hR.room
      obtain ⟨hI2, hlen2, hl2, hm2⟩ := OA.rehash_inv hI1
        (home' := home (2 * (OA.put (keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2))
          (home p.vt.length) p.vt p.rows.size).length))
        (n' := 2 * (OA.put (keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2))
          (home p.vt.length) p.vt p.rows.size).length)
        (fun k => hh _ k (by rw [hlen1]; omega))
        (by have := OA.load_le (OA.put (keyV (p.rows.push (mk p).1) (p.sp ++ (mk p).2))
              (home p.vt.length) p.vt p.rows.size); rw [hlen1] at this ⊢; omega)
      refine ⟨hsz, hrow', hv0, hnd, by rw [hlen2]; exact hI2,
        fun id => by rw [hm2 id]; exact hids1 id, ?_⟩
      dsimp only
      rw [hlen2]
      omega

/-- **`internG` fails at a capacity only** (the value store or the table). -/
theorem internG_err {home : Nat → VRec → Nat} {maxn : Nat} {r : VRec} {mk : PV → VW × List Nat}
    {p : PV} {e : Err} (h : internG home maxn r mk p = .error e) : e = .cap := by
  unfold internG at h
  split at h
  · exact nomatch h
  · split at h
    · split at h
      · exact nomatch h
      · rename_i e' hg
        obtain rfl := Except.error.inj h
        unfold growV at hg
        split at hg
        · exact nomatch hg
        · split at hg
          · exact nomatch hg
          · exact (Except.error.inj hg).symm
    · exact (Except.error.inj h).symm

/-! ## `intern` and `mk_app` -/

/-- **`intern(tag, a, b, k)`** for a row that is no spine: the word fields are the arguments
(`10_store.pk:324-367`); nothing is added to the pool. -/
def internP (home : Nat → VRec → Nat) (maxn : Nat) (w : VW) : MP PV Nat := fun p =>
  internG home maxn (decV p.sp w) (fun _ => (w, [])) p

/-- **`intern` refines `internV`**, for word fields that hold the row over any pool. -/
theorem internP_ref {home : Nat → VRec → Nat} (hh : ∀ n k, 0 < n → home n k < n) {maxn : Nat}
    {w : VW} {r : VRec} (hr : r ≠ .none) (hw : ∀ sp, VRep sp w r) :
    Ref (RepV home) (internP home maxn w) (internV r) := by
  intro p s hR v p' h
  unfold internP at h
  rw [decV_of (hw p.sp)] at h
  exact internG_ok hh hR hr (by simpa using hw p.sp) h

/-- **`mk_app(f, more, n)`** (`10_store.pk:369-446`): nothing for no argument; the spine of `f`
extended if `f` is a spine, else a new spine with head `f`; at most `65535` arguments.  A new
row shares the old window where it ends the pool (`share`), else the old arguments are copied
to the end of the pool; the word `b` holds the last argument. -/
def mkAppP (home : Nat → VRec → Nat) (maxn : Nat) (f : Nat) (more : List Nat) : MP PV Nat :=
  fun p =>
  match more with
  | [] => .ok (f, p)
  | _ :: _ =>
    match p.rows[f]? with
    | none => .error .internal
    | some wf =>
      if wf.tag = 11 then
        (if wf.nargs + more.length ≤ 65535 then
          internG home maxn (.app wf.head ((p.sp.drop wf.a).take wf.nargs ++ more))
            (fun q =>
              if wf.a + wf.nargs = q.sp.length then
                (⟨wf.a, more.getLastD 0, wf.head, 11, wf.nargs + more.length⟩, more)
              else
                (⟨q.sp.length, more.getLastD 0, wf.head, 11, wf.nargs + more.length⟩,
                  (q.sp.drop wf.a).take wf.nargs ++ more)) p
        else .error .cap)
      else
        (if more.length ≤ 65535 then
          internG home maxn (.app f more)
            (fun q => (⟨q.sp.length, more.getLastD 0, f, 11, more.length⟩, more)) p
        else .error .cap)

/-- **`mk_app` refines `mkApp2`.** -/
theorem mkAppP_ref {home : Nat → VRec → Nat} (hh : ∀ n k, 0 < n → home n k < n) {maxn : Nat}
    (f : Nat) (more : List Nat) : Ref (RepV home) (mkAppP home maxn f more) (mkApp2 f more) := by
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
      · rw [if_pos ht] at h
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
          rw [if_pos hle]
          refine internG_ok hh hR (by simp) ?_ h
          by_cases hsh : wf.a + args.length = p.sp.length
          · rw [if_pos hsh]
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
          · rw [if_neg hsh, h4']
            refine ⟨rfl, rfl, by simp, ?_⟩
            dsimp only
            rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length,
              List.nil_append, ← List.length_append, List.take_length]
        | _ => simp only [VRep] at hv; omega
      · rw [if_neg ht] at h
        split at h
        case isFalse => exact nomatch h
        rename_i hle
        have hres : ∃ s', internV (.app f (m :: ms)) s = .ok (v, s') ∧ RepV home p' s' := by
          refine internG_ok hh hR (by simp) ?_ h
          refine ⟨rfl, rfl, rfl, ?_⟩
          dsimp only
          rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append,
            List.take_length]
        cases rf with
        | app hd args => exact absurd hv.1 ht
        | _ => (dsimp only; rw [if_pos hle]; exact hres)

/-- **`intern`, with fault-freedom.** -/
theorem internP_refT {home : Nat → VRec → Nat} (hh : ∀ n k, 0 < n → home n k < n) {maxn : Nat}
    {w : VW} {r : VRec} (hr : r ≠ .none) (hw : ∀ sp, VRep sp w r) :
    RefT (RepV home) (internP home maxn w) (internV r) :=
  fun p s hR => ⟨internP_ref hh hr hw p s hR, fun _ h => .inl (internG_err h)⟩

/-- **`mk_app`, with fault-freedom**: it fails at a capacity (the value store, the table, the
argument count) or where `mkApp2` fails (no row at `f`). -/
theorem mkAppP_refT {home : Nat → VRec → Nat} (hh : ∀ n k, 0 < n → home n k < n) {maxn : Nat}
    (f : Nat) (more : List Nat) : RefT (RepV home) (mkAppP home maxn f more) (mkApp2 f more) := by
  intro p s hR
  refine ⟨mkAppP_ref hh f more p s hR, fun e h => ?_⟩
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
        · exact .inl (internG_err h)
        · exact .inl (Except.error.inj h).symm
      · split at h
        · exact .inl (internG_err h)
        · exact .inl (Except.error.inj h).symm

end NM.L2

#print axioms NM.L2.internG_ok
#print axioms NM.L2.internP_ref
#print axioms NM.L2.mkAppP_ref
#print axioms NM.L2.mkAppP_refT
