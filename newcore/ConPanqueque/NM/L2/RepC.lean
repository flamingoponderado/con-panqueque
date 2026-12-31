import ConPanqueque.NM.L2.FTrim

/-!
# NM/L2/RepC: the packed caches (U8, L2b): columns, the frame's memo cell, the frame cache

L2a holds every cache as an association list (`Caches`, `Tabs`, `L2/Store`); the program holds
them as columns of the value rows, as open-addressing tables (`L2/PTab`), as direct-mapped
arrays, and, for `T_EV` and `T_TYT`, partly in the frame rows (`00_defs.pk:104-118` at
nm-pancake 552abcc: the memo cell `mn`, `mev`, `mty`).

* `colGet`, `ColRep`, `ColRep.push`, **`ColRep.set`**: a column of the value rows (`VWCC`,
  `VW`, `VRED`, `VUNF`, `VORG`, `VTY`, `VTYF`, the `is_proof` bits) and a direct-mapped array
  (`LCB`) against the list: a zero field is no entry, a write is the cons.
* `FunRep`, `FunRep.set`: a map read through a function of the packed state (`CVB`).
* `FMemo`, `cellOf`, `CellTab`, `RepM`: **the memo cell of a frame with the two tables**: the
  pair (cell, table) of a frame denotes the frame's slice of the map; a frame whose cell has no
  node has no entry in either table.
* `evGetP`, **`evGetP_eq`**: `ev_get` (`10_store.pk:140-146`; `eval_app2`'s lookup,
  `11_eval.pk:57-81`) is `assoc` on `Caches.ev`; `tytGetP`, **`tytGetP_eq`**: `tyt_get`
  (`10_store.pk:148-155`).
* `evPutP`, **`evPutP_ok`**: the insertion of `eval_app2` (`11_eval.pk:96-104`: into the cell
  if it is free or the node's, else into the table) is the cons, and keeps the other map;
  `tytPutP`, **`tytPutP_ok`**: the same for the type.
* `RepM.push`: a new frame row (its cell written as zero by `fr_commit`) keeps both maps.
* `Frc`, `FrcOK`, **`frc_hit`**: an entry of the frame cache of `fr_make_c`
  (`10_store.pk:212-225`) is the frame `internF` returns, so a hit is the call.
-/

namespace NM.L2

/-! ## Columns and direct-mapped arrays -/

/-- The field of a column at an index (`none`: the zero the program reads as "no entry"). -/
def colGet {ν : Type} (col : Array (Option ν)) (v : Nat) : Option ν := (col[v]?).join

/-- **The column holds the list**: the field at an index is the newest entry of the index. -/
def ColRep {ν : Type} (col : Array (Option ν)) (l : List (Nat × ν)) : Prop :=
  ∀ v, colGet col v = assoc v l

theorem colGet_push {ν : Type} (col : Array (Option ν)) (v : Nat) :
    colGet (col.push none) v = colGet col v := by
  unfold colGet
  rw [Array.getElem?_push]
  split
  · rename_i h; subst h; simp
  · rfl

/-- A new row (its fields written as zero: `intern_new`, `10_store.pk:352-353`) adds no entry. -/
theorem ColRep.push {ν : Type} {col : Array (Option ν)} {l : List (Nat × ν)} (h : ColRep col l) :
    ColRep (col.push none) l := fun v => by rw [colGet_push]; exact h v

theorem colGet_set {ν : Type} (col : Array (Option ν)) {v : Nat} (hv : v < col.size) (r : ν)
    (v' : Nat) : colGet (col.setIfInBounds v (some r)) v' = if v = v' then some r else colGet col v' := by
  unfold colGet
  rw [Array.getElem?_setIfInBounds]
  split
  · rename_i h; subst h; simp
  · rfl

/-- **A write to a field is the cons.** -/
theorem ColRep.set {ν : Type} {col : Array (Option ν)} {l : List (Nat × ν)} (h : ColRep col l)
    {v : Nat} (hv : v < col.size) (r : ν) : ColRep (col.setIfInBounds v (some r)) ((v, r) :: l) :=
  fun v' => by
    rw [colGet_set col hv, assoc]
    split
    · rfl
    · exact h v'

theorem ColRep.empty {ν : Type} (n : Nat) : ColRep (Array.replicate n (none : Option ν)) [] :=
  fun v => by
    unfold colGet
    rw [Array.getElem?_replicate]
    split <;> rfl

/-- A map read through a function of the packed state. -/
def FunRep {κ ν : Type} [DecidableEq κ] (g : κ → Option ν) (l : List (κ × ν)) : Prop :=
  ∀ k, g k = assoc k l

theorem FunRep.set {κ ν : Type} [DecidableEq κ] {g : κ → Option ν} {l : List (κ × ν)}
    (h : FunRep g l) (k : κ) (v : ν) :
    FunRep (fun k' => if k = k' then some v else g k') ((k, v) :: l) := fun k' => by
  show (if k = k' then some v else g k') = _
  rw [assoc]
  split
  · rfl
  · exact h k'

/-! ## The memo cell of a frame -/

/-- **The memo cell of a frame row** (`mn`, `mev`, `mty` at offsets 24, 28, 32): the node of the
cell, and the `T_EV` value and the `T_TYT` type of the key (frame, node); `none` is the zero
word.  `τ`: what a type id decodes to. -/
structure FMemo (τ : Type) where
  mn : Option Nat := none
  mev : Option Nat := none
  mty : Option τ := none

/-- The cell of a frame id (the empty cell where there is no row). -/
def cellOf {τ : Type} (memo : Array (FMemo τ)) (f : Nat) : FMemo τ := (memo[f]?).getD {}

theorem cellOf_push {τ : Type} (memo : Array (FMemo τ)) (f : Nat) :
    cellOf (memo.push {}) f = cellOf memo f := by
  unfold cellOf
  rw [Array.getElem?_push]
  split
  · rename_i h; subst h; simp
  · rfl

theorem cellOf_set {τ : Type} (memo : Array (FMemo τ)) {f : Nat} (hf : f < memo.size)
    (c : FMemo τ) (f' : Nat) :
    cellOf (memo.setIfInBounds f c) f' = if f = f' then c else cellOf memo f' := by
  unfold cellOf
  rw [Array.getElem?_setIfInBounds]
  split
  · rename_i h; subst h; simp
  · rfl

/-- **The pair (cell, table) of every frame denotes the frame's slice of a map** `g` (frame,
node) ↦ value, where `pick` is the cell's word for this map and `L` the content of the table:
the entry of the cell's node is in the cell, the entries of the frame's other nodes are in the
table, and a frame whose cell has no node has no entry in the table. -/
structure CellTab {τ ν : Type} (memo : Array (FMemo τ)) (pick : FMemo τ → Option ν)
    (L : List ((Nat × Nat) × ν)) (g : Nat → Nat → Option ν) : Prop where
  empty : ∀ f n, (cellOf memo f).mn = none → assoc (f, n) L = none
  map : ∀ f n, g f n =
    if (cellOf memo f).mn = some n then pick (cellOf memo f) else assoc (f, n) L

/-- **The memo cells with `T_EV` and `T_TYT` hold the two maps** `ge` and `gt`. -/
structure RepM {τ : Type} (homeE : Nat → Nat × Nat → Nat) (homeT : Nat → Nat × Nat → Nat)
    (memo : Array (FMemo τ)) (ev : List (Option ((Nat × Nat) × Nat)))
    (tyt : List (Option ((Nat × Nat) × τ))) (ge : Nat → Nat → Option Nat)
    (gt : Nat → Nat → Option τ) : Prop where
  clean : ∀ f, (cellOf memo f).mn = none → (cellOf memo f).mev = none ∧ (cellOf memo f).mty = none
  ev : ∃ L, TabOK homeE ev L ∧ CellTab memo (·.mev) L ge
  ty : ∃ L, TabOK homeT tyt L ∧ CellTab memo (·.mty) L gt

/-- **`ev_get`** (`10_store.pk:140-146`): the cell where its node is the key's, nothing where
the cell has no node, else the table. -/
def evGetP {τ : Type} (homeE : Nat → Nat × Nat → Nat) (memo : Array (FMemo τ))
    (ev : List (Option ((Nat × Nat) × Nat))) (f n : Nat) : Option Nat :=
  if (cellOf memo f).mn = some n then (cellOf memo f).mev
  else if (cellOf memo f).mn = none then none
  else tabGetP homeE ev (f, n)

/-- **`tyt_get`** (`10_store.pk:148-155`). -/
def tytGetP {τ : Type} (homeT : Nat → Nat × Nat → Nat) (memo : Array (FMemo τ))
    (tyt : List (Option ((Nat × Nat) × τ))) (f n : Nat) : Option τ :=
  if (cellOf memo f).mn = some n then (cellOf memo f).mty
  else if (cellOf memo f).mn = none then none
  else tabGetP homeT tyt (f, n)

theorem CellTab.get {τ ν : Type} {memo : Array (FMemo τ)} {pick : FMemo τ → Option ν}
    {L : List ((Nat × Nat) × ν)} {g : Nat → Nat → Option ν} (h : CellTab memo pick L g)
    (f n : Nat) :
    (if (cellOf memo f).mn = some n then pick (cellOf memo f)
      else if (cellOf memo f).mn = none then none else assoc (f, n) L) = g f n := by
  rw [h.map f n]
  split
  · rfl
  · split
    · rename_i hn; exact (h.empty f n hn).symm
    · rfl

/-- **`ev_get` reads the map.** -/
theorem evGetP_eq {τ : Type} {homeE homeT : Nat → Nat × Nat → Nat} {memo : Array (FMemo τ)}
    {ev : List (Option ((Nat × Nat) × Nat))} {tyt : List (Option ((Nat × Nat) × τ))}
    {ge : Nat → Nat → Option Nat} {gt : Nat → Nat → Option τ}
    (h : RepM homeE homeT memo ev tyt ge gt) (f n : Nat) : evGetP homeE memo ev f n = ge f n := by
  obtain ⟨L, hL, hc⟩ := h.ev
  unfold evGetP
  rw [tabGetP_eq hL]
  exact hc.get f n

/-- **`tyt_get` reads the map.** -/
theorem tytGetP_eq {τ : Type} {homeE homeT : Nat → Nat × Nat → Nat} {memo : Array (FMemo τ)}
    {ev : List (Option ((Nat × Nat) × Nat))} {tyt : List (Option ((Nat × Nat) × τ))}
    {ge : Nat → Nat → Option Nat} {gt : Nat → Nat → Option τ}
    (h : RepM homeE homeT memo ev tyt ge gt) (f n : Nat) : tytGetP homeT memo tyt f n = gt f n := by
  obtain ⟨L, hL, hc⟩ := h.ty
  unfold tytGetP
  rw [tabGetP_eq hL]
  exact hc.get f n

/-- The map after a write at `(f, n)`. -/
def updG {ν : Type} (g : Nat → Nat → Option ν) (f n : Nat) (v : ν) : Nat → Nat → Option ν :=
  fun f' n' => if (f, n) = (f', n') then some v else g f' n'

/-- A cell taken for a node (it had none), with the word of this map written. -/
theorem CellTab.take {τ ν : Type} {memo : Array (FMemo τ)} {pick : FMemo τ → Option ν}
    {L : List ((Nat × Nat) × ν)} {g : Nat → Nat → Option ν} (h : CellTab memo pick L g)
    {f : Nat} (hf : f < memo.size) (hn : (cellOf memo f).mn = none) {c : FMemo τ} {n : Nat}
    (hc : c.mn = some n) (g' : Nat → Nat → Option ν)
    (hg : ∀ f' n', g' f' n' = if (f, n) = (f', n') then pick c else g f' n') :
    CellTab (memo.setIfInBounds f c) pick L g' := by
  refine ⟨fun f' n' hm => ?_, fun f' n' => ?_⟩
  · rw [cellOf_set memo hf] at hm
    by_cases hff : f = f'
    · subst hff; rw [ite_eq_left rfl, hc] at hm; exact nomatch hm
    · rw [ite_eq_right hff] at hm; exact h.empty f' n' hm
  · rw [hg, cellOf_set memo hf]
    by_cases hff : f = f'
    · subst hff
      simp only [↓reduceIte, hc, Option.some.injEq]
      by_cases hnn : n = n'
      · subst hnn; simp
      · have : ¬ (f, n) = (f, n') := fun e => hnn (Prod.mk.inj e).2
        rw [ite_eq_right this, ite_eq_right hnn, h.map f n', hn, h.empty f n' hn]
        simp
    · have : ¬ (f, n) = (f', n') := fun e => hff (Prod.mk.inj e).1
      rw [ite_eq_right this, ite_eq_right hff]
      exact h.map f' n'

/-- The word of this map written in a cell that keeps its node. -/
theorem CellTab.write {τ ν : Type} {memo : Array (FMemo τ)} {pick : FMemo τ → Option ν}
    {L : List ((Nat × Nat) × ν)} {g : Nat → Nat → Option ν} (h : CellTab memo pick L g)
    {f : Nat} (hf : f < memo.size) {c : FMemo τ} {n : Nat}
    (hn : (cellOf memo f).mn = some n) (hc : c.mn = some n) (g' : Nat → Nat → Option ν)
    (hg : ∀ f' n', g' f' n' = if (f, n) = (f', n') then pick c else g f' n') :
    CellTab (memo.setIfInBounds f c) pick L g' := by
  refine ⟨fun f' n' hm => ?_, fun f' n' => ?_⟩
  · rw [cellOf_set memo hf] at hm
    by_cases hff : f = f'
    · subst hff; rw [ite_eq_left rfl, hc] at hm; exact nomatch hm
    · rw [ite_eq_right hff] at hm; exact h.empty f' n' hm
  · rw [hg, cellOf_set memo hf]
    by_cases hff : f = f'
    · subst hff
      simp only [↓reduceIte, hc, Option.some.injEq]
      by_cases hnn : n = n'
      · subst hnn; simp
      · have : ¬ (f, n) = (f, n') := fun e => hnn (Prod.mk.inj e).2
        rw [ite_eq_right this, ite_eq_right hnn, h.map f n', hn]
        simp [hnn]
    · have : ¬ (f, n) = (f', n') := fun e => hff (Prod.mk.inj e).1
      rw [ite_eq_right this, ite_eq_right hff]
      exact h.map f' n'

/-- An entry put into the table, for a node that is not the cell's. -/
theorem CellTab.put {τ ν : Type} {memo : Array (FMemo τ)} {pick : FMemo τ → Option ν}
    {L : List ((Nat × Nat) × ν)} {g : Nat → Nat → Option ν} (h : CellTab memo pick L g)
    {f n m : Nat} (hm : (cellOf memo f).mn = some m) (hne : m ≠ n) (v : ν) :
    CellTab memo pick (((f, n), v) :: L) (updG g f n v) := by
  refine ⟨fun f' n' hn => ?_, fun f' n' => ?_⟩
  · rw [assoc]
    by_cases hk : (f, n) = (f', n')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      rw [hm] at hn; exact nomatch hn
    · rw [ite_eq_right hk]; exact h.empty f' n' hn
  · unfold updG
    rw [assoc]
    by_cases hk : (f, n) = (f', n')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      rw [ite_eq_left rfl, ite_eq_left rfl, hm]
      simp [hne]
    · rw [ite_eq_right hk, ite_eq_right hk]
      exact h.map f' n'

/-- **The insertion of `eval_app2`** (`11_eval.pk:96-104`): into the frame's cell if it is free
or the node's, else into the table. -/
def evPutP {τ : Type} (homeE : Nat → Nat × Nat → Nat) (maxn : Nat) (f n v : Nat)
    (memo : Array (FMemo τ)) (ev : List (Option ((Nat × Nat) × Nat))) :
    Except Err (Array (FMemo τ) × List (Option ((Nat × Nat) × Nat))) :=
  if f < memo.size then
    if (cellOf memo f).mn = none then
      .ok (memo.setIfInBounds f { cellOf memo f with mn := some n, mev := some v }, ev)
    else if (cellOf memo f).mn = some n then
      .ok (memo.setIfInBounds f { cellOf memo f with mev := some v }, ev)
    else
      match tabPutP homeE maxn ev (f, n) v with
      | .ok ev' => .ok (memo, ev')
      | .error e => .error e
  else .error .internal

/-- **The insertion is the cons on the map of `T_EV`, and keeps the map of `T_TYT`.** -/
theorem evPutP_ok {τ : Type} {homeE homeT : Nat → Nat × Nat → Nat}
    (hh : ∀ n k, 0 < n → homeE n k < n) {maxn : Nat} {memo memo' : Array (FMemo τ)}
    {ev ev' : List (Option ((Nat × Nat) × Nat))} {tyt : List (Option ((Nat × Nat) × τ))}
    {ge : Nat → Nat → Option Nat} {gt : Nat → Nat → Option τ}
    (h : RepM homeE homeT memo ev tyt ge gt) {f n v : Nat}
    (hp : evPutP homeE maxn f n v memo ev = .ok (memo', ev')) :
    RepM homeE homeT memo' ev' tyt (updG ge f n v) gt ∧ memo'.size = memo.size := by
  obtain ⟨Le, hLe, hce⟩ := h.ev
  obtain ⟨Lt, hLt, hct⟩ := h.ty
  unfold evPutP at hp
  split at hp
  case isFalse => exact nomatch hp
  rename_i hf
  split at hp
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
    obtain ⟨hmev, hmty⟩ := h.clean f hn
    refine ⟨⟨fun f' hm => ?_, ⟨Le, hLe, hce.take hf hn rfl _ fun _ _ => rfl⟩,
      ⟨Lt, hLt, hct.take hf hn (n := n) rfl gt fun f' n' => ?_⟩⟩, by simp⟩
    · rw [cellOf_set memo hf] at hm ⊢
      by_cases hff : f = f'
      · subst hff; rw [ite_eq_left rfl] at hm; exact nomatch hm
      · rw [ite_eq_right hff] at hm ⊢; exact h.clean f' hm
    · by_cases hk : (f, n) = (f', n')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        rw [ite_eq_left rfl, hct.map f n, hn]
        simp [hmty, hct.empty f n hn]
      · rw [ite_eq_right hk]
  · split at hp
    · rename_i hn0 hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
      refine ⟨⟨fun f' hm => ?_,
        ⟨Le, hLe, hce.write (c := { cellOf memo f with mev := some v }) hf hn hn _
          fun _ _ => rfl⟩,
        ⟨Lt, hLt, hct.write (c := { cellOf memo f with mev := some v }) hf hn (n := n) hn gt
          fun f' n' => ?_⟩⟩, by simp⟩
      · rw [cellOf_set memo hf] at hm ⊢
        by_cases hff : f = f'
        · subst hff; rw [ite_eq_left rfl] at hm; exact absurd hm hn0
        · rw [ite_eq_right hff] at hm ⊢; exact h.clean f' hm
      · by_cases hk : (f, n) = (f', n')
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
          rw [ite_eq_left rfl, hct.map f n, ite_eq_left hn]
        · rw [ite_eq_right hk]
    · rename_i hn0 hn
      split at hp
      case h_2 => exact nomatch hp
      rename_i t' hput
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
      cases hmn : (cellOf memo f).mn with
      | none => exact absurd hmn hn0
      | some m =>
        have hne : m ≠ n := fun e => hn (by rw [hmn, e])
        exact ⟨⟨h.clean, ⟨_, tabPutP_ok hh hLe hput, hce.put hmn hne v⟩, ⟨Lt, hLt, hct⟩⟩, rfl⟩

theorem evPutP_err {τ : Type} {homeE : Nat → Nat × Nat → Nat} {maxn f n v : Nat}
    {memo : Array (FMemo τ)} {ev : List (Option ((Nat × Nat) × Nat))} {e : Err}
    (hf : f < memo.size) (hp : evPutP homeE maxn f n v memo ev = .error e) : e = .cap := by
  unfold evPutP at hp
  rw [ite_eq_left hf] at hp
  split at hp
  · exact nomatch hp
  · split at hp
    · exact nomatch hp
    · split at hp
      · exact nomatch hp
      · rename_i e' hput
        obtain rfl := Except.error.inj hp
        exact tabPutP_err hput

/-- **The store of a type by `infer`** (`13_tc.pk`, the full grade: the frame's cell if it is
free or the node's, else `T_TYT`). -/
def tytPutP {τ : Type} (homeT : Nat → Nat × Nat → Nat) (maxn : Nat) (f n : Nat) (t : τ)
    (memo : Array (FMemo τ)) (tyt : List (Option ((Nat × Nat) × τ))) :
    Except Err (Array (FMemo τ) × List (Option ((Nat × Nat) × τ))) :=
  if f < memo.size then
    if (cellOf memo f).mn = none then
      .ok (memo.setIfInBounds f { cellOf memo f with mn := some n, mty := some t }, tyt)
    else if (cellOf memo f).mn = some n then
      .ok (memo.setIfInBounds f { cellOf memo f with mty := some t }, tyt)
    else
      match tabPutP homeT maxn tyt (f, n) t with
      | .ok tyt' => .ok (memo, tyt')
      | .error e => .error e
  else .error .internal

/-- **The store of a type is the cons on the map of `T_TYT`, and keeps the map of `T_EV`.** -/
theorem tytPutP_ok {τ : Type} {homeE homeT : Nat → Nat × Nat → Nat}
    (hh : ∀ n k, 0 < n → homeT n k < n) {maxn : Nat} {memo memo' : Array (FMemo τ)}
    {ev : List (Option ((Nat × Nat) × Nat))} {tyt tyt' : List (Option ((Nat × Nat) × τ))}
    {ge : Nat → Nat → Option Nat} {gt : Nat → Nat → Option τ}
    (h : RepM homeE homeT memo ev tyt ge gt) {f n : Nat} {t : τ}
    (hp : tytPutP homeT maxn f n t memo tyt = .ok (memo', tyt')) :
    RepM homeE homeT memo' ev tyt' ge (updG gt f n t) ∧ memo'.size = memo.size := by
  obtain ⟨Le, hLe, hce⟩ := h.ev
  obtain ⟨Lt, hLt, hct⟩ := h.ty
  unfold tytPutP at hp
  split at hp
  case isFalse => exact nomatch hp
  rename_i hf
  split at hp
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
    obtain ⟨hmev, hmty⟩ := h.clean f hn
    refine ⟨⟨fun f' hm => ?_, ⟨Le, hLe, hce.take hf hn (n := n) rfl ge fun f' n' => ?_⟩,
      ⟨Lt, hLt, hct.take hf hn rfl _ fun _ _ => rfl⟩⟩, by simp⟩
    · rw [cellOf_set memo hf] at hm ⊢
      by_cases hff : f = f'
      · subst hff; rw [ite_eq_left rfl] at hm; exact nomatch hm
      · rw [ite_eq_right hff] at hm ⊢; exact h.clean f' hm
    · by_cases hk : (f, n) = (f', n')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        rw [ite_eq_left rfl, hce.map f n, hn]
        simp [hmev, hce.empty f n hn]
      · rw [ite_eq_right hk]
  · split at hp
    · rename_i hn0 hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
      refine ⟨⟨fun f' hm => ?_,
        ⟨Le, hLe, hce.write (c := { cellOf memo f with mty := some t }) hf hn (n := n) hn ge
          fun f' n' => ?_⟩,
        ⟨Lt, hLt, hct.write (c := { cellOf memo f with mty := some t }) hf hn hn _
          fun _ _ => rfl⟩⟩, by simp⟩
      · rw [cellOf_set memo hf] at hm ⊢
        by_cases hff : f = f'
        · subst hff; rw [ite_eq_left rfl] at hm; exact absurd hm hn0
        · rw [ite_eq_right hff] at hm ⊢; exact h.clean f' hm
      · by_cases hk : (f, n) = (f', n')
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
          rw [ite_eq_left rfl, hce.map f n, ite_eq_left hn]
        · rw [ite_eq_right hk]
    · rename_i hn0 hn
      split at hp
      case h_2 => exact nomatch hp
      rename_i t' hput
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
      cases hmn : (cellOf memo f).mn with
      | none => exact absurd hmn hn0
      | some m =>
        have hne : m ≠ n := fun e => hn (by rw [hmn, e])
        exact ⟨⟨h.clean, ⟨Le, hLe, hce⟩, ⟨_, tabPutP_ok hh hLt hput, hct.put hmn hne t⟩⟩, rfl⟩

/-- **A new frame row** (`fr_commit` writes its cell as zero, `10_store.pk:128`) **keeps both
maps.** -/
theorem RepM.push {τ : Type} {homeE homeT : Nat → Nat × Nat → Nat} {memo : Array (FMemo τ)}
    {ev : List (Option ((Nat × Nat) × Nat))} {tyt : List (Option ((Nat × Nat) × τ))}
    {ge : Nat → Nat → Option Nat} {gt : Nat → Nat → Option τ}
    (h : RepM homeE homeT memo ev tyt ge gt) : RepM homeE homeT (memo.push {}) ev tyt ge gt := by
  obtain ⟨Le, hLe, hce⟩ := h.ev
  obtain ⟨Lt, hLt, hct⟩ := h.ty
  refine ⟨fun f hm => ?_, ⟨Le, hLe, fun f n hm => ?_, fun f n => ?_⟩,
    ⟨Lt, hLt, fun f n hm => ?_, fun f n => ?_⟩⟩
  · rw [cellOf_push] at hm ⊢; exact h.clean f hm
  · rw [cellOf_push] at hm; exact hce.empty f n hm
  · rw [cellOf_push]; exact hce.map f n
  · rw [cellOf_push] at hm; exact hct.empty f n hm
  · rw [cellOf_push]; exact hct.map f n

/-- The memo cells and the two tables after a region reset. -/
theorem RepM.empty {τ : Type} {homeE homeT : Nat → Nat × Nat → Nat}
    (hE : ∀ n k, 0 < n → homeE n k < n) (hT : ∀ n k, 0 < n → homeT n k < n) {a b : Nat}
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    RepM (τ := τ) homeE homeT #[] (List.replicate a none) (List.replicate b none)
      (fun _ _ => none) (fun _ _ => none) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩,
    ⟨[], TabOK.empty hE ha, fun _ _ _ => rfl, fun _ _ => by simp [cellOf, assoc]⟩,
    ⟨[], TabOK.empty hT hb, fun _ _ _ => rfl, fun _ _ => by simp [cellOf, assoc]⟩⟩

/-! ## The frame cache of `fr_make_c` -/

/-- An entry of the frame cache (`FRCB`, 32 B: `src`, `pv`, `m`, `tagw`, `r`): the source
frame, the mask word, the level-parameter flag, the slots pushed in front (none; the binding
`pv`; an unused binding), and the frame answered. -/
structure Frc where
  src : Nat
  nm : Nat
  lp : Bool
  pre : List Nat
  r : Nat

/-- **An entry of the frame cache is the frame `fr_make_slow` returns for its key**: the frame
`r` is the trimming, by the mask of the key's mask word, of the source frame's slots with the
key's slots in front. -/
def FrcOK (s : State) (c : Frc) : Prop :=
  ∃ fr, s.frames[c.src]? = some fr ∧
    s.frames[c.r]? = some
      ⟨if c.lp then fr.inst else 0, trimGoI (Mask.ofWord c.nm) 0 (c.pre ++ fr.slots)⟩

theorem FrcOK.mono {s s' : State} {c : Frc} (hle : s.Le s') (h : FrcOK s c) : FrcOK s' c := by
  obtain ⟨fr, h1, h2⟩ := h
  exact ⟨fr, hle.frames _ _ h1, hle.frames _ _ h2⟩

/-- **A hit of the frame cache is the call**: `internF` of the frame the key names returns the
entry's frame and changes nothing. -/
theorem frc_hit {s : State} {c : Frc} (h : FrcOK s c) {fr : FRec}
    (hfr : s.frames[c.src]? = some fr)
    (hnd : ∀ (i j : Nat) (r : FRec), s.frames[i]? = some r → s.frames[j]? = some r → i = j) :
    internF ⟨if c.lp then fr.inst else 0, trimGoI (Mask.ofWord c.nm) 0 (c.pre ++ fr.slots)⟩ s =
      .ok (c.r, s) := by
  obtain ⟨fr', h1, h2⟩ := h
  obtain rfl : fr = fr' := Option.some.inj (hfr.symm.trans h1)
  exact internF_stored h2 (fun i j => hnd i j _)

end NM.L2

#print axioms NM.L2.evGetP_eq
#print axioms NM.L2.evPutP_ok
#print axioms NM.L2.tytPutP_ok
#print axioms NM.L2.frc_hit
