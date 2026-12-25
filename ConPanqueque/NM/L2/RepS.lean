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

/-- The home slots of the tables. -/
structure Homes where
  v : Nat → VRec → Nat
  f : Nat → FW → Nat
  far : Nat → Nat × Nat → Nat
  ev : Nat → Nat × Nat → Nat
  tyt : Nat → Nat × Nat → Nat
  tyi : Nat → Nat × Nat → Nat
  chk : Nat → (Nat × Nat) × Nat → Nat
  guard : Nat → Nat × Nat → Nat

/-- A home slot is a slot. -/
structure Homes.OK (H : Homes) : Prop where
  v : ∀ n k, 0 < n → H.v n k < n
  f : ∀ n k, 0 < n → H.f n k < n
  ev : ∀ n k, 0 < n → H.ev n k < n
  tyt : ∀ n k, 0 < n → H.tyt n k < n
  tyi : ∀ n k, 0 < n → H.tyi n k < n
  chk : ∀ n k, 0 < n → H.chk n k < n
  guard : ∀ n k, 0 < n → H.guard n k < n

/-- What an entry of the full type memo decodes to.  (In the program: one u32, a value id or a
`V_LAMTY` row, with the origin record of `T_TYO`; the decoding is not modelled here, see
L2-ARCH 2.3.) -/
abbrev TyW := T2 × Pend2

/-- **The packed caches.**

* `memo`, `ev`, `tyt`: the memo cells of the frame rows with `T_EV` and `T_TYT` (`RepM`).
* `tyi` (`T_TYI`), `chk` (`T_CHKM`), `guard` (`T_GUARD`): tables.
* `wcc`, `w`, `red`, `unf` (`VWCC`, `VW`, `VRED`, `VUNF`), `vty` (`VTY`: the cheap type of a
  value), `vtyf` (`VTYF`: its full type), `org` (`VORG`), `prf` (`VF_PRF` with the verdict):
  columns of the value rows.
* `lc` (`LCB`), `cval` (`CVB`): direct-mapped arrays.
* `posHit`, `negHit`: the pair caches, as what `pair_hit` answers (`14_cv.pk:3-18`).  Their
  representation (`T_POS`/`T_NEG`, the cells `PDB`, `T_PX`) is not modelled: `pair_store`
  (`:19-47`) is to be proved to cons on these functions.
* `sip` (`SIPB[0 .. G_SIPN)`), `burn` (`G_FUEL`): the in-progress stack and the probe budget. -/
structure PC where
  memo : Array (FMemo TyW) := #[]
  ev : List (Option ((Nat × Nat) × Nat)) := []
  tyt : List (Option ((Nat × Nat) × TyW)) := []
  tyi : List (Option ((Nat × Nat) × Nat)) := []
  chk : List (Option (((Nat × Nat) × Nat) × Bool)) := []
  guard : List (Option ((Nat × Nat) × Unit)) := []
  wcc : Array (Option Nat) := #[]
  w : Array (Option Nat) := #[]
  red : Array (Option Nat) := #[]
  unf : Array (Option Nat) := #[]
  vty : Array (Option Nat) := #[]
  vtyf : Array (Option TyW) := #[]
  org : Array (Option (Nat × Nat)) := #[]
  prf : Array (Option Bool) := #[]
  lc : Array (Option ((Nat × Nat) × Nat)) := #[]
  cval : Array (Option Nat) := #[]
  posHit : Nat → Nat → Option Nat → Bool := fun _ _ _ => false
  negHit : Nat → Nat → Option Nat → Bool := fun _ _ _ => false
  sip : List (Nat × Nat) := []
  burn : Option Nat := none

/-- **The packed caches hold the caches `k` of L2a**, for a value store of `nv` rows and a
frame store of `nf` rows. -/
structure RepCa (H : Homes) (c : PC) (nv nf : Nat) (k : Caches) : Prop where
  msz : c.memo.size = nf
  m : RepM H.ev H.tyt c.memo c.ev c.tyt (fun f n => assoc (f, n) k.ev)
    (fun f n => assoc (TKey.node n f) k.t.tyf)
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
  vtyf : ∀ v, colGet c.vtyf v = assoc (TKey.val v) k.t.tyf
  org : ColRep c.org k.org
  prf : ColRep c.prf k.t.prf
  lc : ColRep c.lc k.lc
  cval : ColRep c.cval k.cval
  pos : ∀ a b A, c.posHit a b A = posHit2 (assoc2All a b k.t.pos) A
  neg : ∀ a b A, c.negHit a b A = negHit2 (assoc2All a b k.t.neg) A
  sip : c.sip = k.t.sip
  burn : c.burn = k.t.burn

/-! ### The cache writes -/

section Puts
variable {H : Homes} {c : PC} {nv nf : Nat} {k : Caches}

/-- `putWcc2`. -/
theorem RepCa.putWcc (h : RepCa H c nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with wcc := c.wcc.setIfInBounds v (some r) } nv nf
      { k with t := { k.t with wcc := (v, r) :: k.t.wcc } } :=
  { h with
    szWcc := by rw [Array.size_setIfInBounds]; exact h.szWcc
    wcc := h.wcc.set (by rw [h.szWcc]; exact hv) r }

/-- `putW2`. -/
theorem RepCa.putW (h : RepCa H c nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with w := c.w.setIfInBounds v (some r) } nv nf
      { k with t := { k.t with w := (v, r) :: k.t.w } } :=
  { h with
    szW := by rw [Array.size_setIfInBounds]; exact h.szW
    w := h.w.set (by rw [h.szW]; exact hv) r }

/-- `putRed2`. -/
theorem RepCa.putRed (h : RepCa H c nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with red := c.red.setIfInBounds v (some r) } nv nf
      { k with t := { k.t with red := (v, r) :: k.t.red } } :=
  { h with
    szRed := by rw [Array.size_setIfInBounds]; exact h.szRed
    red := h.red.set (by rw [h.szRed]; exact hv) r }

/-- `putUnf2`. -/
theorem RepCa.putUnf (h : RepCa H c nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with unf := c.unf.setIfInBounds v (some r) } nv nf
      { k with t := { k.t with unf := (v, r) :: k.t.unf } } :=
  { h with
    szUnf := by rw [Array.size_setIfInBounds]; exact h.szUnf
    unf := h.unf.set (by rw [h.szUnf]; exact hv) r }

/-- `putPrf2`. -/
theorem RepCa.putPrf (h : RepCa H c nv nf k) {v : Nat} (hv : v < nv) (r : Bool) :
    RepCa H { c with prf := c.prf.setIfInBounds v (some r) } nv nf
      { k with t := { k.t with prf := (v, r) :: k.t.prf } } :=
  { h with
    szPrf := by rw [Array.size_setIfInBounds]; exact h.szPrf
    prf := h.prf.set (by rw [h.szPrf]; exact hv) r }

/-- The origin write of `evalw_c`. -/
theorem RepCa.putOrg (h : RepCa H c nv nf k) {v : Nat} (hv : v < nv) (o : Nat × Nat) :
    RepCa H { c with org := c.org.setIfInBounds v (some o) } nv nf
      { k with org := (v, o) :: k.org } :=
  { h with
    szOrg := by rw [Array.size_setIfInBounds]; exact h.szOrg
    org := h.org.set (by rw [h.szOrg]; exact hv) o }

/-- `lcPut` (the slot is below the size of the array). -/
theorem RepCa.putLc (h : RepCa H c nv nf k) {i : Nat} (hi : i < c.lc.size)
    (e : (Nat × Nat) × Nat) :
    RepCa H { c with lc := c.lc.setIfInBounds i (some e) } nv nf { k with lc := (i, e) :: k.lc } :=
  { h with lc := h.lc.set hi e }

/-- `cvPut`. -/
theorem RepCa.putCval (h : RepCa H c nv nf k) {i : Nat} (hi : i < c.cval.size) (v : Nat) :
    RepCa H { c with cval := c.cval.setIfInBounds i (some v) } nv nf
      { k with cval := (i, v) :: k.cval } :=
  { h with cval := h.cval.set hi v }

/-- `putTyio2` at a value: the column `VTY`. -/
theorem RepCa.putTyioV (h : RepCa H c nv nf k) {v : Nat} (hv : v < nv) (r : Nat) :
    RepCa H { c with vty := c.vty.setIfInBounds v (some r) } nv nf
      { k with t := { k.t with tyio := (TKey.val v, r) :: k.t.tyio } } :=
  { h with
    szVty := by rw [Array.size_setIfInBounds]; exact h.szVty
    vty := fun v' => by
      show colGet (c.vty.setIfInBounds v (some r)) v' = assoc (TKey.val v') (_ :: k.t.tyio)
      rw [colGet_set c.vty (by rw [h.szVty]; exact hv), assoc_val_val, h.vty v']
    tyi := h.tyi.congr fun x => (assoc_val_node v x.1 x.2 r k.t.tyio).symm }

/-- `putTyio2` at a node under a frame: `T_TYI`. -/
theorem RepCa.putTyioN (hH : H.OK) (h : RepCa H c nv nf k) {maxn n f r : Nat}
    {tyi' : List (Option ((Nat × Nat) × Nat))}
    (hp : tabPutP H.tyi maxn c.tyi (n, f) r = .ok tyi') :
    RepCa H { c with tyi := tyi' } nv nf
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

/-- `putTyf2` at a value: the column `VTYF`. -/
theorem RepCa.putTyfV (h : RepCa H c nv nf k) {v : Nat} (hv : v < nv) (T : TyW) :
    RepCa H { c with vtyf := c.vtyf.setIfInBounds v (some T) } nv nf
      { k with t := { k.t with tyf := (TKey.val v, T) :: k.t.tyf } } :=
  { h with
    szVtyf := by rw [Array.size_setIfInBounds]; exact h.szVtyf
    vtyf := fun v' => by
      show colGet (c.vtyf.setIfInBounds v (some T)) v' = assoc (TKey.val v') (_ :: k.t.tyf)
      rw [colGet_set c.vtyf (by rw [h.szVtyf]; exact hv), assoc_val_val, h.vtyf v']
    m := h.m.congr (fun _ _ => rfl) fun f n => (assoc_val_node v n f T k.t.tyf).symm }

/-- `putTyf2` at a node under a frame: the frame's cell or `T_TYT`. -/
theorem RepCa.tytPut (hH : H.OK) (h : RepCa H c nv nf k) {maxn f n : Nat} {T : TyW}
    {memo' : Array (FMemo TyW)} {tyt' : List (Option ((Nat × Nat) × TyW))}
    (hp : tytPutP H.tyt maxn f n T c.memo c.tyt = .ok (memo', tyt')) :
    RepCa H { c with memo := memo', tyt := tyt' } nv nf
      { k with t := { k.t with tyf := (TKey.node n f, T) :: k.t.tyf } } :=
  have hm := tytPutP_ok hH.tyt h.m hp
  { h with
    msz := by rw [← h.msz]; exact hm.2
    m := hm.1.congr (fun _ _ => rfl) fun f' n' => by
      show updG _ f n T f' n' = assoc (TKey.node n' f') (_ :: k.t.tyf)
      rw [assoc_node_node]; rfl
    vtyf := fun v' => by
      show colGet c.vtyf v' = assoc (TKey.val v') (_ :: k.t.tyf)
      rw [assoc_node_val, h.vtyf v'] }

/-- `evPut`: the frame's cell or `T_EV`. -/
theorem RepCa.evPut (hH : H.OK) (h : RepCa H c nv nf k) {maxn f n v : Nat}
    {memo' : Array (FMemo TyW)} {ev' : List (Option ((Nat × Nat) × Nat))}
    (hp : evPutP H.ev maxn f n v c.memo c.ev = .ok (memo', ev')) :
    RepCa H { c with memo := memo', ev := ev' } nv nf { k with ev := ((f, n), v) :: k.ev } :=
  have hm := evPutP_ok hH.ev h.m hp
  { h with
    msz := by rw [← h.msz]; exact hm.2
    m := hm.1.congr (fun f' n' => by
      show updG _ f n v f' n' = assoc (f', n') (_ :: k.ev)
      rw [assoc]; rfl) fun _ _ => rfl }

/-- `putChk2`. -/
theorem RepCa.putChk (hH : H.OK) (h : RepCa H c nv nf k) {maxn : Nat} {x : (Nat × Nat) × Nat}
    {r : Bool} {chk' : List (Option (((Nat × Nat) × Nat) × Bool))}
    (hp : tabPutP H.chk maxn c.chk x r = .ok chk') :
    RepCa H { c with chk := chk' } nv nf { k with t := { k.t with chk := (x, r) :: k.t.chk } } :=
  { h with
    chk := h.chk.put hH.chk hp fun x' => by
      show assoc x' (_ :: k.t.chk) = _
      rw [assoc] }

/-- `putGuard2`. -/
theorem RepCa.putGuard (hH : H.OK) (h : RepCa H c nv nf k) {maxn : Nat} {x : Nat × Nat}
    {guard' : List (Option ((Nat × Nat) × Unit))}
    (hp : tabPutP H.guard maxn c.guard x () = .ok guard') :
    RepCa H { c with guard := guard' } nv nf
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
theorem RepCa.setSip (h : RepCa H c nv nf k) (l : List (Nat × Nat)) :
    RepCa H { c with sip := l } nv nf { k with t := { k.t with sip := l } } :=
  { h with sip := rfl }

theorem RepCa.setBurn (h : RepCa H c nv nf k) (b : Option Nat) :
    RepCa H { c with burn := b } nv nf { k with t := { k.t with burn := b } } :=
  { h with burn := rfl }

end Puts

/-! ### New rows -/

/-- **The columns and the memo cells of new rows written as zero** (`intern_new`,
`10_store.pk:343-359`, and `fr_commit`, `:128`), for stores of `nv` and `nf` rows. -/
def PC.fit (nv nf : Nat) (c : PC) : PC :=
  { c with
    memo := c.memo ++ Array.replicate (nf - c.memo.size) ({} : FMemo TyW)
    wcc := colPad nv c.wcc
    w := colPad nv c.w
    red := colPad nv c.red
    unf := colPad nv c.unf
    vty := colPad nv c.vty
    vtyf := colPad nv c.vtyf
    org := colPad nv c.org
    prf := colPad nv c.prf }

theorem RepCa.fit {H : Homes} {c : PC} {nv nf : Nat} {k : Caches} (h : RepCa H c nv nf k)
    {nv' nf' : Nat} (hv : nv ≤ nv') (hf : nf ≤ nf') : RepCa H (c.fit nv' nf') nv' nf' k :=
  { h with
    msz := by
      show (c.memo ++ Array.replicate (nf' - c.memo.size) ({} : FMemo TyW)).size = nf'
      rw [Array.size_append, Array.size_replicate, h.msz]; omega
    m := h.m.of_cellOf fun f => cellOf_pad _ _ f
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
    vtyf := fun v => by
      show colGet (colPad nv' c.vtyf) v = _
      rw [colGet_pad]; exact h.vtyf v
    org := h.org.pad _
    prf := h.prf.pad _ }

/-- **The caches after `region_reset`** (`10_store.pk:482-509`): every table emptied
(`tab_reset`), the columns and cells of the rows that stay zero, the direct-mapped arrays
cleared; the pair caches answer no hit. -/
def PC.empty (nv nf nl ncv : Nat) (te tt ti tc tg : Nat) : PC :=
  { memo := Array.replicate nf ({} : FMemo TyW)
    ev := List.replicate te none
    tyt := List.replicate tt none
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

theorem RepCa.empty {H : Homes} (hH : H.OK) (nv nf nl ncv : Nat) {te tt ti tc tg : Nat}
    (he : 2 ≤ te) (ht : 2 ≤ tt) (hi : 2 ≤ ti) (hc : 2 ≤ tc) (hg : 2 ≤ tg) :
    RepCa H (PC.empty nv nf nl ncv te tt ti tc tg) nv nf {} where
  msz := Array.size_replicate
  m := (RepM.empty hH.ev hH.tyt he ht).of_cellOf fun f => by
    show cellOf (Array.replicate nf ({} : FMemo TyW)) f = cellOf #[] f
    rw [cellOf_replicate]; rfl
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
  vtyf := ColRep.empty (ν := TyW) nv
  org := ColRep.empty nv
  prf := ColRep.empty nv
  lc := ColRep.empty nl
  cval := ColRep.empty ncv
  pos := fun _ _ _ => rfl
  neg := fun _ _ A => by cases A <;> rfl
  sip := rfl
  burn := rfl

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
  ca : RepCa H p.c s.vals.size s.frames.size s.c

/-- The relation of the value store reads the value rows only. -/
theorem RepV.congr {home : Nat → VRec → Nat} {p : PV} {s s' : State} (h : RepV home p s)
    (hv : s'.vals = s.vals) : RepV home p s' :=
  ⟨by rw [hv]; exact h.size, by rw [hv]; exact h.row, by rw [hv]; exact h.v0,
    by rw [hv]; exact h.nodup, h.tab, by rw [hv]; exact h.ids, h.room⟩

/-- **The frame rule for a cache write**: a step that changes the caches only, on both sides,
keeps `Rep` where the new caches are related. -/
theorem Rep.cache {H : Homes} {D : Dec} {p : PS} {s : State} (hR : Rep H D p s) {c' : PC}
    {s' : State} (hv : s'.vals = s.vals) (hf : s'.frames = s.frames) (hn : s'.nodes = s.nodes)
    (hct : s'.ct = s.ct) (hC : RepCa H c' s.vals.size s.frames.size s'.c) :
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
    {maxn f n v : Nat} {memo' : Array (FMemo TyW)} {ev' : List (Option ((Nat × Nat) × Nat))}
    (hp : evPutP H.ev maxn f n v p.c.memo p.c.ev = .ok (memo', ev')) :
    Rep H D { p with c := { p.c with memo := memo', ev := ev' } } (NM.L2.evPut f n v s) :=
  hR.cache rfl rfl rfl rfl (hR.ca.evPut hH hp)

/-- **The reads of `T_EV` and of the full type memo on the packed state.** -/
theorem Rep.evGet {H : Homes} {D : Dec} {p : PS} {s : State} (hR : Rep H D p s) (f n : Nat) :
    evGetP H.ev p.c.memo p.c.ev f n = assoc (f, n) s.c.ev := evGetP_eq hR.ca.m f n

theorem Rep.tyfGet {H : Homes} {D : Dec} {p : PS} {s : State} (hR : Rep H D p s) (n f : Nat) :
    tytGetP H.tyt p.c.memo p.c.tyt f n = assoc (TKey.node n f) s.c.t.tyf := tytGetP_eq hR.ca.m f n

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
    show RepCa H (p.c.fit v'.rows.size p.f.rows.size) s'.vals.size s'.frames.size s'.c
    rw [hc, ← hV.size, hf, ← hR.f.size]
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
    show RepCa H (p.c.fit p.v.rows.size f'.rows.size) s'.vals.size s'.frames.size s'.c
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
def internS (H : Homes) (maxn : Nat) (w : VW) : MP PS Nat := liftV (internP H.v maxn w)

theorem internS_ok {H : Homes} {D : Dec} (hH : H.OK) {maxn : Nat} {w : VW} {r : VRec}
    (hr : r ≠ .none) (hw : ∀ sp, VRep sp w r) {p p' : PS} {s : State} (hR : Rep H D p s)
    {v : Nat} (h : internS H maxn w p = .ok (v, p')) :
    ∃ s', internV r s = .ok (v, s') ∧ Rep H D p' s' :=
  hR.liftV (fun a v' ha => internP_ref hH.v hr hw p.v s hR.v a v' ha)
    (fun _ _ hg => internV_frame hg) h

theorem internS_err {H : Homes} {maxn : Nat} {w : VW} {p : PS} {e : Err}
    (h : internS H maxn w p = .error e) : e = .cap := internG_err (liftV_err h)

/-- **`mk_app`** on the packed state. -/
def mkAppS (H : Homes) (maxn : Nat) (f : Nat) (more : List Nat) : MP PS Nat :=
  liftV (mkAppP H.v maxn f more)

theorem mkAppS_ok {H : Homes} {D : Dec} (hH : H.OK) {maxn : Nat} {f : Nat} {more : List Nat}
    {p p' : PS} {s : State} (hR : Rep H D p s) {v : Nat}
    (h : mkAppS H maxn f more p = .ok (v, p')) :
    ∃ s', mkApp2 f more s = .ok (v, s') ∧ Rep H D p' s' :=
  hR.liftV (fun a v' ha => mkAppP_ref hH.v f more p.v s hR.v a v' ha)
    (fun _ _ hg => mkApp2_frame hg) h

theorem mkAppS_err {H : Homes} {D : Dec} (hH : H.OK) {maxn : Nat} {f : Nat} {more : List Nat}
    {p : PS} {s : State} (hR : Rep H D p s) {e : Err} (h : mkAppS H maxn f more p = .error e) :
    e = .cap ∨ ∃ e', mkApp2 f more s = .error e' :=
  (mkAppP_refT hH.v f more p.v s hR.v).2 e (liftV_err h)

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
    (hct : RepCt D.names D.llen D.rankOf p.ct s) (hc : s.c = {}) {nl ncv te tt ti tc tg : Nat}
    (he : 2 ≤ te) (ht : 2 ≤ tt) (hi : 2 ≤ ti) (hk : 2 ≤ tc) (hg : 2 ≤ tg)
    (hp : p.c = PC.empty s.vals.size s.frames.size nl ncv te tt ti tc tg) : Rep H D p s :=
  ⟨hv, hf, hn, hct, by rw [hp, hc]; exact RepCa.empty hH _ _ nl ncv he ht hi hk hg⟩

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
#print axioms NM.L2.RepCa.tytPut
#print axioms NM.L2.RepCa.putTyioN
#print axioms NM.L2.RepCa.fit
#print axioms NM.L2.internS_ok
#print axioms NM.L2.mkAppS_ok
#print axioms NM.L2.frCommitS_ok
#print axioms NM.L2.frForS_node
#print axioms NM.L2.Rep.reset
