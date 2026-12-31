import ConPanqueque.NM.L2.RepV

/-!
# NM/L2/RepF: the packed frame store (U8, L2b): far cells, frame rows, `T_FAR`, `T_FT`

The second store of the packed state (`L2-ARCH.md` 2.3).  A frame row is its instance, its mask
word, the id of its far list and its entries (`00_defs.pk:104-118` at nm-pancake 552abcc; the
memo cell `mn`, `mev`, `mty` of the row is a cache and is in `L2/RepC`); the far list is a chain
of hash-consed cells (`10_store.pk:21-26`), each with its length and a skip pointer.

* `FCell`, `farL`: the list a far id denotes; `FarOK`: the chain invariant (`next` below the
  cell, `len` the length of the list, `jump` a proper suffix of the chain, or none);
  `farL_inj`: hash-consed cells denote different lists.
* `farLookupP`, **`farLookupP_eq`**: `far_lookup`'s walk over the skip pointers
  (`10_store.pk:64-77`) reads the list.
* `farConsP`, **`farConsP_ok`**, `farConsP_err`: `far_cons` (`:41-63`: the probe of `T_FAR`,
  else a new cell with its skip pointer) is the cons of the list, keeps every earlier id's list,
  and fails at a capacity only.
* `FW`, `FRep`, `RepF`: a frame row against `FRec` (`fPack` of the slot list; the far id
  denotes the far list), and the frame store against `State.frames`, with `T_FT` holding the
  frame ids keyed by their row words.  `FRep.inj`, `FRep.det`: the words determine a canonical
  slot list and are determined by it.
* `frCommitP`, **`frCommitP_ok`**, `frCommitP_err`: `fr_commit` (`:96-138`) is `internF`.
* `frLookupP`, **`frLookupP_eq`**: `fr_lookup` (`:79-91`) is `frLookup`.

The hash functions are parameters.  Not here: the columns `vd` of a frame and of a far cell
(`L2-ARCH.md` 2.4).
-/

namespace NM.L2

/-! ## Far cells -/

/-- A far cell (32 B at `FCB + (c << 5)`): the value (0 = an empty slot), the next cell
(0 = the end), the skip pointer and the length of the chain from this cell. -/
structure FCell where
  v : Nat
  next : Nat
  jump : Nat
  len : Nat

def farGo (cells : Array FCell) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, c =>
    if c = 0 then []
    else
      match cells[c]? with
      | none => []
      | some x => x.v :: farGo cells fuel x.next

/-- **The list a far id denotes** (`0` = the empty list). -/
def farL (cells : Array FCell) (c : Nat) : List Nat := farGo cells c c

/-- Every cell's next cell is below it (a cell is made after the cell it points to). -/
def FarDec (cells : Array FCell) : Prop :=
  ∀ (c : Nat) (x : FCell), cells[c]? = some x → 0 < c → x.next < c

theorem farGo_eq {cells : Array FCell} (hd : FarDec cells) :
    ∀ (fuel c : Nat), c ≤ fuel → farGo cells fuel c = farL cells c := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    intro c hc
    cases fuel with
    | zero =>
      obtain rfl : c = 0 := by omega
      rfl
    | succ fuel =>
      cases c with
      | zero => rfl
      | succ c =>
        unfold farL
        rw [farGo, farGo]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        cases hx : cells[c + 1]? with
        | none => rfl
        | some x =>
          have hn := hd (c + 1) x hx (by omega)
          dsimp only
          rw [ih fuel (by omega) x.next (by omega), ih c (by omega) x.next (by omega)]

theorem farL_zero (cells : Array FCell) : farL cells 0 = [] := rfl

theorem farL_cell {cells : Array FCell} (hd : FarDec cells) {c : Nat} {x : FCell}
    (hx : cells[c]? = some x) (hc : 0 < c) : farL cells c = x.v :: farL cells x.next := by
  cases c with
  | zero => omega
  | succ c =>
    unfold farL
    rw [farGo]
    simp only [Nat.succ_ne_zero, ↓reduceIte, hx]
    rw [farGo_eq hd c x.next (by have := hd (c + 1) x hx (by omega); omega)]
    rfl

theorem FarDec.push {cells : Array FCell} (hd : FarDec cells) {y : FCell}
    (hy : y.next < cells.size) : FarDec (cells.push y) := by
  intro c x hx hc
  rcases get_push_cases hx with hx | ⟨rfl, rfl⟩
  · exact hd c x hx hc
  · exact hy

/-- An earlier id denotes the same list after a cell is added. -/
theorem farL_push {cells : Array FCell} (hd : FarDec cells) {y : FCell}
    (hy : y.next < cells.size) : ∀ c, c < cells.size → farL (cells.push y) c = farL cells c := by
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
    intro hc
    rcases Nat.eq_zero_or_pos c with rfl | h0
    · rfl
    · obtain ⟨x, hx⟩ := get_of_lt hc
      have hn := hd c x hx h0
      rw [farL_cell (hd.push hy) (get_push_old hx) h0, farL_cell hd hx h0, ih x.next hn (by omega)]

/-- **The invariant of the far cells**: cell 0 is no cell; `next` is below the cell; `len` is
the length of the list; `jump` is no cell or a cell below whose list is the list without its
first `d` elements, `d` positive; two cells with the same value and next cell are the same cell
(hash-consing through `T_FAR`). -/
structure FarOK (cells : Array FCell) : Prop where
  pos : 0 < cells.size
  dec : FarDec cells
  len : ∀ (c : Nat) (x : FCell), cells[c]? = some x → 0 < c → x.len = (farL cells c).length
  jump : ∀ (c : Nat) (x : FCell), cells[c]? = some x → 0 < c →
    x.jump = 0 ∨ (x.jump < c ∧ ∃ d, 0 < d ∧ farL cells x.jump = (farL cells c).drop d)
  uniq : ∀ (a b : Nat) (x y : FCell), cells[a]? = some x → cells[b]? = some y → 0 < a → 0 < b →
    x.v = y.v → x.next = y.next → a = b

theorem FarOK.ne_nil {cells : Array FCell} (h : FarOK cells) {c : Nat} (hc : c < cells.size)
    (h0 : 0 < c) : farL cells c ≠ [] := by
  obtain ⟨x, hx⟩ := get_of_lt hc
  rw [farL_cell h.dec hx h0]
  exact List.cons_ne_nil _ _

/-- **Hash-consed far cells denote different lists.** -/
theorem farL_inj {cells : Array FCell} (h : FarOK cells) :
    ∀ (a b : Nat), a < cells.size → b < cells.size → farL cells a = farL cells b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b ha hb e
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rcases Nat.eq_zero_or_pos b with rfl | hb0
      · rfl
      · exact absurd e.symm (h.ne_nil hb hb0)
    · rcases Nat.eq_zero_or_pos b with rfl | hb0
      · exact absurd e (h.ne_nil ha ha0)
      · obtain ⟨x, hx⟩ := get_of_lt ha
        obtain ⟨y, hy⟩ := get_of_lt hb
        rw [farL_cell h.dec hx ha0, farL_cell h.dec hy hb0] at e
        obtain ⟨e1, e2⟩ := List.cons.inj e
        have hxn := h.dec a x hx ha0
        have hyn := h.dec b y hy hb0
        exact h.uniq a b x y hx hy ha0 hb0 e1 (ih x.next hxn y.next (by omega) (by omega) e2)

/-! ## `far_lookup` -/

/-- The loop of `far_lookup` (`10_store.pk:69-75`): at the cell whose chain has length `t` the
value is returned; otherwise the walk goes to the skip pointer if its chain is long enough,
else to the next cell. -/
def farLoop (cells : Array FCell) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, c, t =>
    match cells[c]? with
    | none => 0
    | some x =>
      if x.len = t then x.v
      else
        match (if x.jump = 0 then none else cells[x.jump]?) with
        | some j => if t ≤ j.len then farLoop cells fuel x.jump t else farLoop cells fuel x.next t
        | none => farLoop cells fuel x.next t

/-- **`far_lookup(c, k)`** (`10_store.pk:64-77`). -/
def farLookupP (cells : Array FCell) (c k : Nat) : Nat :=
  if c = 0 then 0
  else
    match cells[c]? with
    | none => 0
    | some x => if x.len ≤ k then 0 else farLoop cells x.len c (x.len - k)

theorem farLoop_eq {cells : Array FCell} (h : FarOK cells) :
    ∀ (fuel c t : Nat), 0 < c → c < cells.size → 1 ≤ t → t ≤ (farL cells c).length →
      (farL cells c).length - t < fuel →
      farLoop cells fuel c t = (farL cells c).getD ((farL cells c).length - t) 0
  | 0, _, _, _, _, _, _, hf => by omega
  | fuel + 1, c, t, hc0, hc, ht1, ht, hf => by
    obtain ⟨x, hx⟩ := get_of_lt hc
    have hlen := h.len c x hx hc0
    have hL := farL_cell h.dec hx hc0
    rw [farLoop]
    simp only [hx]
    by_cases het : x.len = t
    · rw [ite_eq_left het, ← hlen, het, Nat.sub_self, hL]
      rfl
    · rw [ite_eq_right het]
      have hgt : t < (farL cells c).length := by omega
      -- the step to the next cell
      have hnext : farLoop cells fuel x.next t =
          (farL cells c).getD ((farL cells c).length - t) 0 := by
        have hnl : (farL cells x.next).length = (farL cells c).length - 1 := by
          rw [hL]; simp
        have hn0 : 0 < x.next := by
          refine Nat.pos_of_ne_zero fun h0 => ?_
          rw [h0, farL_zero] at hnl
          simp at hnl
          omega
        have hnlt : x.next < cells.size := by have := h.dec c x hx hc0; omega
        rw [farLoop_eq h fuel x.next t hn0 hnlt ht1 (by omega) (by omega), hnl]
        have e : (farL cells c).length - t = ((farL cells c).length - 1 - t) + 1 := by omega
        rw [e, hL]
        simp
      by_cases hj0 : x.jump = 0
      · simp only [hj0, ↓reduceIte]
        exact hnext
      · simp only [hj0, ↓reduceIte]
        rcases h.jump c x hx hc0 with hj | ⟨hjc, d, hd, hjl⟩
        · exact absurd hj hj0
        · have hjs : x.jump < cells.size := by omega
          obtain ⟨j, hj⟩ := get_of_lt hjs
          simp only [hj]
          by_cases htj : t ≤ j.len
          · rw [ite_eq_left htj]
            have hjlen := h.len x.jump j hj (Nat.pos_of_ne_zero hj0)
            have hdl : (farL cells x.jump).length = (farL cells c).length - d := by
              rw [hjl]; simp
            rw [farLoop_eq h fuel x.jump t (Nat.pos_of_ne_zero hj0) hjs ht1 (by omega) (by omega),
              hjl]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.length_drop]
            congr 2
            omega
          · rw [ite_eq_right htj]
            exact hnext

/-- **`far_lookup` reads the list.** -/
theorem farLookupP_eq {cells : Array FCell} (h : FarOK cells) {c : Nat} (hc : c < cells.size)
    (k : Nat) : farLookupP cells c k = (farL cells c).getD k 0 := by
  unfold farLookupP
  by_cases h0 : c = 0
  · subst h0; simp [farL_zero]
  · rw [ite_eq_right h0]
    obtain ⟨x, hx⟩ := get_of_lt hc
    have hlen := h.len c x hx (Nat.pos_of_ne_zero h0)
    simp only [hx]
    by_cases hk : x.len ≤ k
    · rw [ite_eq_left hk]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]
      rfl
    · rw [ite_eq_right hk, farLoop_eq h x.len c (x.len - k) (Nat.pos_of_ne_zero h0) hc (by omega)
        (by omega) (by omega)]
      congr 1
      omega

/-! ## `far_cons` -/

/-- The far cells with their table `T_FAR`: (value, next) ↦ the cell. -/
structure PFar where
  cells : Array FCell
  tab : List (Option ((Nat × Nat) × Nat))

/-- **The far store is well formed**: the cells have their invariant and `T_FAR` holds exactly
the cells, each under its value and next cell. -/
structure PFar.OK (home : Nat → Nat × Nat → Nat) (p : PFar) : Prop where
  cells : FarOK p.cells
  tab : ∃ L, TabOK home p.tab L ∧ ∀ (k : Nat × Nat) (id : Nat), assoc k L = some id ↔
    (0 < id ∧ ∃ x, p.cells[id]? = some x ∧ (x.v, x.next) = k)

/-- The far cells hold at most `2^25` cells (`10_store.pk:46`). -/
def fcCap : Nat := 2 ^ 25

/-- The test of `far_cons` (`10_store.pk:52-54`): the skip of the next cell `n` and the skip of
its skip pointer `j` have the same length. -/
def farSame (cells : Array FCell) (n j : FCell) : Bool :=
  n.len - j.len == j.len - (if j.jump = 0 then 0 else ((cells[j.jump]?).map (·.len)).getD 0)

/-- The skip pointer of a new cell over `next` (`10_store.pk:47-56`): the next cell, or the
skip pointer of the next cell's skip pointer where the two skips have the same length. -/
def farJump (cells : Array FCell) (next : Nat) : Nat :=
  match cells[next]? with
  | none => next
  | some n =>
    if n.jump = 0 then next
    else
      match cells[n.jump]? with
      | none => next
      | some j =>
        if farSame cells n j then j.jump else next

/-- **`far_cons(v, next)`** (`10_store.pk:41-63`). -/
def farConsP (home : Nat → Nat × Nat → Nat) (maxn : Nat) (v next : Nat) : MP PFar Nat := fun p =>
  match tabGetP home p.tab (v, next) with
  | some id => .ok (id, p)
  | none =>
    if p.cells.size < fcCap then
      match tabPutP home maxn p.tab (v, next) p.cells.size with
      | .ok t' =>
        .ok (p.cells.size,
          ⟨p.cells.push ⟨v, next, if next = 0 then 0 else farJump p.cells next,
            (if next = 0 then 0 else ((p.cells[next]?).map (·.len)).getD 0) + 1⟩, t'⟩)
      | .error e => .error e
    else .error .cap

theorem farConsP_err {home : Nat → Nat × Nat → Nat} {maxn v next : Nat} {p : PFar} {e : Err}
    (h : farConsP home maxn v next p = .error e) : e = .cap := by
  unfold farConsP at h
  split at h
  · exact nomatch h
  · split at h
    · split at h
      · exact nomatch h
      · rename_i e' hp
        obtain rfl := Except.error.inj h
        exact tabPutP_err hp
    · exact (Except.error.inj h).symm

/-- The cell `far_cons` makes for `v` over `next`. -/
def newCell (cells : Array FCell) (v next : Nat) : FCell :=
  ⟨v, next, if next = 0 then 0 else farJump cells next, (if next = 0 then 0 else ((cells[next]?).map (·.len)).getD 0) + 1⟩

/-- **A new cell keeps the invariant**; its list is the cons, and the earlier lists stay. -/
theorem FarOK.cons {cells : Array FCell} (hc : FarOK cells) {v next : Nat} (hn : next < cells.size)
    (hnone : ∀ (c : Nat) (x : FCell), cells[c]? = some x → 0 < c → ¬ (x.v = v ∧ x.next = next)) :
    FarOK (cells.push (newCell cells v next)) ∧ farL (cells.push (newCell cells v next)) cells.size = v :: farL cells next ∧
      ∀ c, c < cells.size → farL (cells.push (newCell cells v next)) c = farL cells c := by
  unfold newCell
  generalize hy : (⟨v, next, if next = 0 then 0 else farJump cells next,
    (if next = 0 then 0 else ((cells[next]?).map (·.len)).getD 0) + 1⟩ : FCell) = y
  have hyv : y.v = v := by rw [← hy]
  have hyn : y.next = next := by rw [← hy]
  have hynlt : y.next < cells.size := by rw [hyn]; exact hn
  have hdec' : FarDec (cells.push y) := hc.dec.push hynlt
  have hold : ∀ c, c < cells.size → farL (cells.push y) c = farL cells c :=
    farL_push hc.dec hynlt
  have hnew : (cells.push y)[cells.size]? = some y := by simp
  have hLnew : farL (cells.push y) cells.size = v :: farL cells next := by
    rw [farL_cell hdec' hnew hc.pos, hyv, hyn, hold next hn]
  refine ⟨⟨?_, hdec', ?_, ?_, ?_⟩, hLnew, hold⟩
  · simp only [Array.size_push]; omega
  · -- len
    intro c x hx hc0
    rcases get_push_cases hx with hx | ⟨rfl, rfl⟩
    · rw [hold c (lt_of_get hx)]; exact hc.len c x hx hc0
    · rw [hLnew, ← hy]
      dsimp only
      by_cases hn0 : next = 0
      · simp [hn0, farL_zero]
      · obtain ⟨nx, hnx⟩ := get_of_lt hn
        simp only [hn0, ↓reduceIte, hnx, Option.map_some, Option.getD_some, List.length_cons]
        rw [hc.len next nx hnx (Nat.pos_of_ne_zero hn0)]
  · -- jump
    intro c x hx hc0
    rcases get_push_cases hx with hx | ⟨rfl, rfl⟩
    · rcases hc.jump c x hx hc0 with hj | ⟨hjc, d, hd, hjl⟩
      · exact .inl hj
      · exact .inr ⟨hjc, d, hd, by
          rw [hold c (lt_of_get hx), hold x.jump (by have := lt_of_get hx; omega)]; exact hjl⟩
    · rw [hLnew]
      have hyj : x.jump = if next = 0 then 0 else farJump cells next := by rw [← hy]
      rw [hyj]
      by_cases hn0 : next = 0
      · exact .inl (by simp [hn0])
      · rw [ite_eq_right hn0]
        have hdflt : next < cells.size ∧ ∃ d, 0 < d ∧
            farL (cells.push x) next = (v :: farL cells next).drop d :=
          ⟨hn, 1, by omega, by rw [hold next hn]; rfl⟩
        obtain ⟨nx, hnx⟩ := get_of_lt hn
        unfold farJump
        simp only [hnx]
        by_cases hnj : nx.jump = 0
        · rw [ite_eq_left hnj]; exact .inr hdflt
        · rw [ite_eq_right hnj]
          rcases hc.jump next nx hnx (Nat.pos_of_ne_zero hn0) with hj | ⟨hjc, d1, hd1, hjl1⟩
          · exact absurd hj hnj
          · obtain ⟨j, hj⟩ := get_of_lt (show nx.jump < cells.size by omega)
            simp only [hj]
            cases hs : farSame cells nx j with
            | false => exact .inr hdflt
            | true =>
              simp only [↓reduceIte]
              rcases hc.jump nx.jump j hj (Nat.pos_of_ne_zero hnj) with hjj |
                ⟨hjjc, d2, hd2, hjl2⟩
              · exact .inl hjj
              · refine .inr ⟨by omega, d1 + d2 + 1, by omega, ?_⟩
                rw [hold j.jump (by omega), hjl2, hjl1, List.drop_drop, List.drop_succ_cons]
  · -- uniq
    intro a b x x' gx gx' ha0 hb0 e1 e2
    have hx := get_push_cases gx
    have hx' := get_push_cases gx'
    clear gx gx'
    rcases hx with hx | ⟨rfl, hxy⟩
    · rcases hx' with hx' | ⟨rfl, hxy'⟩
      · exact hc.uniq a b x x' hx hx' ha0 hb0 e1 e2
      · exact absurd ⟨by rw [e1, hxy', hyv], by rw [e2, hxy', hyn]⟩ (hnone a x hx ha0)
    · rcases hx' with hx' | ⟨rfl, -⟩
      · exact absurd ⟨by rw [← e1, hxy, hyv], by rw [← e2, hxy, hyn]⟩ (hnone b x' hx' hb0)
      · rfl

/-- **`far_cons` is the cons**: the id returned denotes `v :: ` the list of `next`; the store
stays well formed and only grows; every earlier id denotes the list it denoted. -/
theorem farConsP_ok {home : Nat → Nat × Nat → Nat} (hh : ∀ n k, 0 < n → home n k < n)
    {maxn v next id : Nat} {p p' : PFar} (hp : p.OK home) (hn : next < p.cells.size)
    (h : farConsP home maxn v next p = .ok (id, p')) :
    p'.OK home ∧ 0 < id ∧ id < p'.cells.size ∧ p.cells.size ≤ p'.cells.size ∧
      farL p'.cells id = v :: farL p.cells next ∧
      ∀ c, c < p.cells.size → farL p'.cells c = farL p.cells c := by
  obtain ⟨L, hL, hLk⟩ := hp.tab
  have hc := hp.cells
  unfold farConsP at h
  rw [tabGetP_eq hL] at h
  cases hg : assoc (v, next) L with
  | some i =>
    rw [hg] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hi0, x, hx, hk⟩ := (hLk _ _).mp hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    exact ⟨hp, hi0, lt_of_get hx, Nat.le_refl _, farL_cell hc.dec hx hi0, fun _ _ => rfl⟩
  | none =>
    rw [hg] at h
    dsimp only at h
    split at h
    case isFalse => exact nomatch h
    split at h
    case h_2 => exact nomatch h
    rename_i t' hput
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    dsimp only
    show (PFar.OK home ⟨p.cells.push (newCell p.cells v next), t'⟩) ∧ _
    have hyv : (newCell p.cells v next).v = v := rfl
    have hyn : (newCell p.cells v next).next = next := rfl
    have hnew : (p.cells.push (newCell p.cells v next))[p.cells.size]? = some (newCell p.cells v next) := by simp
    have hnone : ∀ (c : Nat) (x : FCell), p.cells[c]? = some x → 0 < c →
        ¬ (x.v = v ∧ x.next = next) := by
      intro c x hx hc0 ⟨e1, e2⟩
      have := (hLk (v, next) c).mpr ⟨hc0, x, hx, by rw [e1, e2]⟩
      rw [hg] at this
      exact nomatch this
    obtain ⟨k1, k2, k3⟩ := hc.cons hn hnone
    refine ⟨⟨k1, ⟨_, tabPutP_ok hh hL hput, ?_⟩⟩, hc.pos, by simp, by simp, k2, k3⟩
    · -- the table
      intro k i
      rw [assoc]
      by_cases hk : (v, next) = k
      · subst hk
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨hc.pos, _, hnew, by rw [hyv, hyn]⟩
        · rintro ⟨hi0, x, hx, hxk⟩
          obtain ⟨e1, e2⟩ := Prod.mk.inj hxk
          rcases get_push_cases hx with hx | ⟨rfl, -⟩
          · exact absurd ⟨e1, e2⟩ (hnone i x hx hi0)
          · rfl
      · rw [ite_eq_right hk, hLk k i]
        constructor
        · rintro ⟨hi0, x, hx, hxk⟩
          exact ⟨hi0, x, get_push_old hx, hxk⟩
        · rintro ⟨hi0, x, hx, hxk⟩
          rcases get_push_cases hx with hx | ⟨rfl, rfl⟩
          · exact ⟨hi0, x, hx, hxk⟩
          · exact absurd (by rw [← hxk, hyv, hyn]) hk

/-! ## Frame rows -/

/-- **The words of a frame row** (`00_defs.pk:104-118`): `FINST`, `FMASK`, `FFAR` and the
`FN` entries from offset `FH`.  (The key `fr_commit` compares.) -/
structure FW where
  inst : Nat
  mask : Nat
  far : Nat
  ents : List Nat
  deriving DecidableEq

/-- **The words `w` hold the frame `fr`**, over the far cells. -/
def FRep (cells : Array FCell) (w : FW) (fr : FRec) : Prop :=
  w.inst = fr.inst ∧ w.mask = (fPack fr.slots).word ∧ w.ents = (fPack fr.slots).entries ∧
    w.far < cells.size ∧ farL cells w.far = (fPack fr.slots).far

theorem fPack_low_lt (slots : List Nat) : (fPack slots).low < 2 ^ 63 := by
  have h := maskLow_lt (slots.take 63)
  have hl : (slots.take 63).length ≤ 63 := by simp; omega
  have := Nat.pow_le_pow_right (show 0 < 2 by omega) hl
  unfold fPack
  dsimp only
  omega

/-- The mask word determines the low mask and the overflow bit. -/
theorem word_inj {p q : FPk} (hp : p.low < 2 ^ 63) (hq : q.low < 2 ^ 63) (h : p.word = q.word) :
    p.low = q.low ∧ p.ovf = q.ovf := by
  unfold FPk.word at h
  cases hpo : p.ovf <;> cases hqo : q.ovf <;> simp only [hpo, hqo] at h <;>
    first
      | exact ⟨by simpa using h, rfl⟩
      | (exfalso; simp at h; omega)

/-- **The words determine a canonical slot list.** -/
theorem FRep.inj {cells : Array FCell} {w : FW} {fr fr' : FRec} (h : FRep cells w fr)
    (h' : FRep cells w fr') (hn : NoTrail fr.slots) (hn' : NoTrail fr'.slots) : fr = fr' := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  obtain ⟨h1', h2', h3', -, h5'⟩ := h'
  obtain ⟨e1, e2⟩ := word_inj (fPack_low_lt _) (fPack_low_lt _) (h2.symm.trans h2')
  have hpk : fPack fr.slots = fPack fr'.slots := by
    have : ∀ a b : FPk, a.low = b.low → a.ovf = b.ovf → a.entries = b.entries → a.far = b.far →
        a = b := by
      rintro ⟨⟩ ⟨⟩ rfl rfl rfl rfl; rfl
    exact this _ _ e1 e2 (h3.symm.trans h3') (h5.symm.trans h5')
  have hs := fPack_inj hn hn' hpk
  cases fr; cases fr'
  simp only at hs h1 h1'
  subst hs
  rw [← h1, ← h1']

/-- **A frame has one row of words** (far lists are hash-consed). -/
theorem FRep.det {cells : Array FCell} (hc : FarOK cells) {w w' : FW} {fr : FRec}
    (h : FRep cells w fr) (h' : FRep cells w' fr) : w = w' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  have hf := farL_inj hc w.far w'.far h4 h4' (h5.trans h5'.symm)
  cases w; cases w'
  simp only at h1 h2 h3 hf h1' h2' h3'
  subst hf
  rw [h1, h2, h3, h1', h2', h3']

/-- A row keeps its frame when far cells are added. -/
theorem FRep.mono {cells cells' : Array FCell} {w : FW} {fr : FRec} (h : FRep cells w fr)
    (hs : cells.size ≤ cells'.size) (hl : ∀ c, c < cells.size → farL cells' c = farL cells c) :
    FRep cells' w fr :=
  ⟨h.1, h.2.1, h.2.2.1, Nat.lt_of_lt_of_le h.2.2.2.1 hs, by rw [hl _ h.2.2.2.1]; exact h.2.2.2.2⟩

/-! ## The packed frame store -/

/-- **The packed frame store**: the row words of every frame id, the slots of `T_FT` (frame
ids), and the far store. -/
structure PF where
  rows : Array FW
  ft : List (Option Nat)
  far : PFar

/-- The row words at an id: the key of the id in `T_FT`. -/
def keyF (rows : Array FW) (id : Nat) : FW := (rows[id]?).getD ⟨0, 0, 0, []⟩

/-- **The packed frame store represents the frames of `s`.**  `home n` is the home slot of a
row in a table of `n` slots, `homeF` that of `T_FAR`. -/
structure RepF (home : Nat → FW → Nat) (homeF : Nat → Nat × Nat → Nat) (p : PF) (s : State) :
    Prop where
  size : p.rows.size = s.frames.size
  row : ∀ (f : Nat) (fr : FRec), s.frames[f]? = some fr →
    ∃ w, p.rows[f]? = some w ∧ FRep p.far.cells w fr
  nodup : ∀ (i j : Nat) (r : FRec), s.frames[i]? = some r → s.frames[j]? = some r → i = j
  canon : ∀ (f : Nat) (fr : FRec), s.frames[f]? = some fr → NoTrail fr.slots
  tab : OA.Inv (keyF p.rows) (home p.ft.length) p.ft
  ids : ∀ id : Nat, (∃ j : Nat, p.ft[j]? = some (some id)) ↔ id < s.frames.size
  room : 2 * OA.load p.ft < p.ft.length ∧ 2 ≤ p.ft.length
  far : p.far.OK homeF

/-- The relation reads the frames of the flat state only. -/
theorem RepF.congr {home : Nat → FW → Nat} {homeF : Nat → Nat × Nat → Nat} {p : PF}
    {s s' : State} (h : RepF home homeF p s) (hf : s'.frames = s.frames) : RepF home homeF p s' :=
  ⟨by rw [hf]; exact h.size, by rw [hf]; exact h.row, by rw [hf]; exact h.nodup,
    by rw [hf]; exact h.canon, h.tab, by rw [hf]; exact h.ids, h.room, h.far⟩

/-- The growth of `T_FT` after an insertion (`itab_grow`, `01_tab.pk:157-178`). -/
def growF (home : Nat → FW → Nat) (maxn : Nat) (rows : Array FW) (ft : List (Option Nat)) :
    Except Err (List (Option Nat)) :=
  if 2 * OA.load ft < ft.length then .ok ft
  else if 2 * ft.length ≤ maxn then
    .ok (OA.rehash (keyF rows) (home (2 * ft.length)) (2 * ft.length) ft)
  else .error .cap

/-- **`fr_commit`** (`10_store.pk:96-138`) on the candidate row `w`: the probe of `T_FT`; a hit
returns the id; a miss makes the row at the next id, enters the id where the probe stopped and
grows the table.  `cap`: the capacity of the frame store in frames. -/
def frCommitP (home : Nat → FW → Nat) (maxn cap : Nat) (w : FW) : MP PF Nat := fun p =>
  match OA.get (keyF p.rows) (home p.ft.length) p.ft w with
  | some id => .ok (id, p)
  | none =>
    if p.rows.size < cap then
      match growF home maxn (p.rows.push w)
          (OA.put (keyF (p.rows.push w)) (home p.ft.length) p.ft p.rows.size) with
      | .ok ft' => .ok (p.rows.size, { p with rows := p.rows.push w, ft := ft' })
      | .error e => .error e
    else .error .cap

theorem frCommitP_err {home : Nat → FW → Nat} {maxn cap : Nat} {w : FW} {p : PF} {e : Err}
    (h : frCommitP home maxn cap w p = .error e) : e = .cap := by
  unfold frCommitP at h
  split at h
  · exact nomatch h
  · split at h
    · split at h
      · exact nomatch h
      · rename_i e' hg
        obtain rfl := Except.error.inj h
        unfold growF at hg
        split at hg
        · exact nomatch hg
        · split at hg
          · exact nomatch hg
          · exact (Except.error.inj hg).symm
    · exact (Except.error.inj h).symm

theorem keyF_of {rows : Array FW} {id : Nat} {w : FW} (h : rows[id]? = some w) :
    keyF rows id = w := by
  unfold keyF; rw [h]; rfl

/-- **`fr_commit` is `internF`**, for a candidate row that holds a canonical frame. -/
theorem frCommitP_ok {home : Nat → FW → Nat} {homeF : Nat → Nat × Nat → Nat}
    (hh : ∀ n k, 0 < n → home n k < n) {maxn cap : Nat} (hcap : cap ≤ fCap) {w : FW} {fr : FRec}
    {p p' : PF} {s : State} (hR : RepF home homeF p s) (hw : FRep p.far.cells w fr)
    (hnt : NoTrail fr.slots) {f : Nat} (h : frCommitP home maxn cap w p = .ok (f, p')) :
    ∃ s', internF fr s = .ok (f, s') ∧ RepF home homeF p' s' ∧ p'.far = p.far := by
  have hkey : ∀ id r, s.frames[id]? = some r → FRep p.far.cells (keyF p.rows id) r :=
    fun id r h' => by
      obtain ⟨w', hw', hr'⟩ := hR.row id r h'
      rw [keyF_of hw']; exact hr'
  unfold frCommitP at h
  cases hg : OA.get (keyF p.rows) (home p.ft.length) p.ft w with
  | some id =>
    rw [hg] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨⟨j, hj⟩, hk⟩ := (OA.get_some_iff hR.tab).mp hg
    have hlt := (hR.ids id).mp ⟨j, hj⟩
    obtain ⟨r', hr'⟩ := get_of_lt hlt
    have hk' := hkey id r' hr'
    rw [hk] at hk'
    obtain rfl : r' = fr := hk'.inj hw (hR.canon id r' hr') hnt
    refine ⟨s, ?_, hR, rfl⟩
    unfold internF
    rw [findIx_unique hr' (fun i j => hR.nodup i j r')]
  | none =>
    rw [hg] at h
    have habs : ∀ i : Nat, s.frames[i]? ≠ some fr := by
      intro i hi
      obtain ⟨j, hj⟩ := (hR.ids i).mpr (lt_of_get hi)
      exact (OA.get_none_iff hR.tab).mp hg j i hj ((hkey i fr hi).det hR.far.cells hw)
    have hfi : findIx fr s.frames.toList 0 = none := by
      cases hf : findIx fr s.frames.toList 0 with
      | none => rfl
      | some i =>
        obtain ⟨j, -, hj⟩ := findIx_some hf
        rw [Array.getElem?_toList] at hj
        exact absurd hj (habs j)
    dsimp only at h
    split at h
    case isFalse => exact nomatch h
    rename_i hlt
    split at h
    case h_2 => exact nomatch h
    rename_i ft' hgrow
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨{ s with frames := s.frames.push fr }, ?_, ?_, rfl⟩
    · unfold internF
      rw [hfi]
      have : s.frames.size < fCap := by rw [← hR.size]; omega
      rw [ite_eq_left this, hR.size]
    have hkold : ∀ id, id < p.rows.size → keyF (p.rows.push w) id = keyF p.rows id := by
      intro id hid
      obtain ⟨w', hw'⟩ := get_of_lt hid
      rw [keyF_of hw', keyF_of (get_push_old hw')]
    have hknew : keyF (p.rows.push w) p.rows.size = w := keyF_of (by simp)
    have hI0 : OA.Inv (keyF (p.rows.push w)) (home p.ft.length) p.ft :=
      hR.tab.congr fun j x hx => hkold x (by rw [hR.size]; exact (hR.ids x).mp ⟨j, hx⟩)
    obtain ⟨hI1, hl1, hm1⟩ := OA.put_inv hI0 p.rows.size (by have := hR.room; omega)
    have hlen1 := OA.put_length (key := keyF (p.rows.push w)) (home := home p.ft.length)
      (slots := p.ft) (x := p.rows.size)
    have hids1 : ∀ id : Nat,
        (∃ j : Nat, (OA.put (keyF (p.rows.push w)) (home p.ft.length) p.ft p.rows.size)[j]? =
          some (some id)) ↔ id < (s.frames.push fr).size := by
      intro id
      rw [hm1 id, Array.size_push]
      constructor
      · rintro (rfl | ⟨-, hj⟩)
        · rw [hR.size]; omega
        · have := (hR.ids id).mp hj; omega
      · intro hid
        by_cases he : id = p.rows.size
        · exact Or.inl he
        · have hlt' : id < s.frames.size := by have := hR.size; omega
          obtain ⟨r', hr'⟩ := get_of_lt hlt'
          refine Or.inr ⟨?_, (hR.ids id).mpr hlt'⟩
          rw [hkold id (by rw [hR.size]; exact hlt'), hknew]
          intro hk
          have := hkey id r' hr'
          rw [hk] at this
          exact habs id (by rw [hr', this.inj hw (hR.canon id r' hr') hnt])
    have hrow' : ∀ (f : Nat) (fr' : FRec), (s.frames.push fr)[f]? = some fr' →
        ∃ w', (p.rows.push w)[f]? = some w' ∧ FRep p.far.cells w' fr' := by
      intro f fr' h'
      rcases get_push_cases h' with h' | ⟨rfl, rfl⟩
      · obtain ⟨w', hw', hv⟩ := hR.row f fr' h'
        exact ⟨w', get_push_old hw', hv⟩
      · exact ⟨w, by rw [← hR.size]; simp, hw⟩
    have hnd : ∀ (i j : Nat) (r' : FRec), (s.frames.push fr)[i]? = some r' →
        (s.frames.push fr)[j]? = some r' → i = j := by
      intro i j r' h1 h2
      rcases get_push_cases h1 with g1 | ⟨rfl, rfl⟩
      · rcases get_push_cases h2 with g2 | ⟨rfl, rfl⟩
        · exact hR.nodup i j r' g1 g2
        · exact absurd g1 (habs i)
      · rcases get_push_cases h2 with g2 | ⟨rfl, -⟩
        · exact absurd g2 (habs j)
        · rfl
    have hcan : ∀ (f : Nat) (fr' : FRec), (s.frames.push fr)[f]? = some fr' →
        NoTrail fr'.slots := by
      intro f fr' h'
      rcases get_push_cases h' with h' | ⟨rfl, rfl⟩
      · exact hR.canon f fr' h'
      · exact hnt
    have hsz : (p.rows.push w).size = (s.frames.push fr).size := by
      rw [Array.size_push, Array.size_push, hR.size]
    unfold growF at hgrow
    split at hgrow
    · rename_i hno
      obtain rfl := Except.ok.inj hgrow
      exact ⟨hsz, hrow', hnd, hcan, by rw [hlen1]; exact hI1, hids1,
        ⟨hno, by rw [hlen1]; exact hR.room.2⟩, hR.far⟩
    · split at hgrow
      case isFalse => exact nomatch hgrow
      obtain rfl := Except.ok.inj hgrow
      have hroom := hR.room
      obtain ⟨hI2, hlen2, hl2, hm2⟩ := OA.rehash_inv hI1
        (home' := home (2 * (OA.put (keyF (p.rows.push w)) (home p.ft.length) p.ft
          p.rows.size).length))
        (n' := 2 * (OA.put (keyF (p.rows.push w)) (home p.ft.length) p.ft p.rows.size).length)
        (fun k => hh _ k (by rw [hlen1]; omega))
        (by have := OA.load_le (OA.put (keyF (p.rows.push w)) (home p.ft.length) p.ft
              p.rows.size); rw [hlen1] at this ⊢; omega)
      refine ⟨hsz, hrow', hnd, hcan, by rw [hlen2]; exact hI2,
        fun id => by rw [hm2 id]; exact hids1 id, ?_, hR.far⟩
      dsimp only
      rw [hlen2]
      omega

/-! ## `fr_lookup` -/

/-- **`fr_lookup(f, i)`** (`10_store.pk:79-91`): below 63 the mask bit and the entry at the count
of the loop (`fLookupW`), from 63 on `far_lookup` in the far list. -/
def frLookupP (p : PF) (f i : Nat) : Nat :=
  match p.rows[f]? with
  | none => 0
  | some w =>
    if i < 63 then fLookupW w.mask w.ents [] i else farLookupP p.far.cells w.far (i - 63)

/-- **`fr_lookup` is `frLookup`.** -/
theorem frLookupP_eq {home : Nat → FW → Nat} {homeF : Nat → Nat × Nat → Nat} {p : PF} {s : State}
    (hR : RepF home homeF p s) (f i : Nat) : frLookupP p f i = frLookup s f i := by
  unfold frLookupP frLookup kidsF
  cases hf : s.frames[f]? with
  | none =>
    have : p.rows[f]? = none := by
      rw [Array.getElem?_eq_none_iff] at hf ⊢
      rw [hR.size]; exact hf
    rw [this]; rfl
  | some fr =>
    obtain ⟨w, hw, h1, h2, h3, h4, h5⟩ := hR.row f fr hf
    rw [hw]
    dsimp only
    rw [← List.getD_eq_getElem?_getD, ← fLookupW_pack fr.slots i]
    by_cases hi : i < 63
    · rw [ite_eq_left hi, h2, h3]
      unfold fLookupW
      simp only [hi, ↓reduceIte]
    · rw [ite_eq_right hi, farLookupP_eq hR.far.cells h4, h5]
      unfold fLookupW
      simp only [hi, ↓reduceIte]

end NM.L2

#print axioms NM.L2.farLookupP_eq
#print axioms NM.L2.farConsP_ok
#print axioms NM.L2.frCommitP_ok
#print axioms NM.L2.frLookupP_eq
