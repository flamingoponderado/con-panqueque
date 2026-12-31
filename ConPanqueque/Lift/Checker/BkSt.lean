import ConPanqueque.Lift.Checker.BkSea
import ConPanqueque.Lift.Checker.NfMk
import ConPanqueque.Lift.Checker.GtSt

/-!
# the state of the block checker

**`Kx V G g0 s`**: the invariant at `s` while a block is checked: the building state `Bst`, the statement `P`
that the queries since `g0` have established, the memo tables of the rewriters, and the top of the arena.

**`Kx.Le k Z x y`**: `y` comes later: every node, level and list of `x` is still there, `y.P` gives `x.P`, the
arena below `k` is untouched, and of the block's own cells (`Pst`) only those of `Z` have changed.
Facts about `x` move along (`.den`, `.ar`, …).  **`Kx.call`**: a call, by its specification `Kx.Ret`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The words of the gate for `String`: its tables and cells. -/
def StX (q : W) : Prop := q.toNat = 68719483168 ∨ q.toNat = 68719478872 ∨ q.toNat = 68719478880 ∨ q.toNat = 68719478896 ∨ (300647972864 ≤ q.toNat ∧ q.toNat < 300648014336)

/-- The words that the rewriters, the queries and the block checker may change. -/
def VolA (q : W) : Prop := BvW q ∨ GcW q ∨ BuW q ∨ StX q

/-- **The words of the block checker that hold something from one step to the next**, besides the arena: the
block as read and its cells, the node `Sort 0`, the block's small map, and the block in packed rows; not the
closed forms of `Sea`, which `Kx.sea` speaks of. -/
def Pst (q : W) : Prop := (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ q.toNat ≠ 292057776696 ∧ ¬ (292058300416 ≤ q.toNat ∧ q.toNat < 292058824704)) ∨ (68719478608 ≤ q.toNat ∧ q.toNat < 68719478656) ∨ (68719482560 ≤ q.toNat ∧ q.toNat < 68719482624) ∨
  (68719482688 ≤ q.toNat ∧ q.toNat < 68719482752) ∨ (227098492928 ≤ q.toNat ∧ q.toNat < 227232710656) ∨ (227769581568 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ (302795194368 ≤ q.toNat ∧ q.toNat < 303063629824)

theorem Pst.bk {q : W} (h : Pst q) : BvW q := by unfold Pst at h; unfold BvW; omega

/-- The words that a plain store may change: not the context's length nor the four tables of a judgement. -/
def Cel (q : W) : Prop := BvW q ∧ q.toNat ≠ 68719478280 ∧ ¬ (68719482240 ≤ q.toNat ∧ q.toNat < 68719482496) ∧ ¬ (224682573824 ≤ q.toNat ∧ q.toNat < 226427404288)

section
variable {G : Gx σ C X} {g : State} {s s' : St σ}

/-- **A step in plain words.** -/
theorem Bst.cel {Z : W → Prop} (Q : Bst G g s) (hφ : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ Z q → s'.mem q = s.mem q) (hZ : ∀ q, Z q → Cel q) : ∃ Q' : Bst G g s', Q.Le Z Q' ∧ Q'.fs = Q.fs ∧ Q'.B = Q.B :=
  Q.blk hφ hs (fun q hq => (hZ q hq).1) ⟨by rw [hs _ fun x => (hZ _ x).2.1 rfl]; exact Q.inv.xo.xd, fun t ht => (Q.inv.xo.tab t ht).imp fun _ q => q.frame (xLay G.hA t ht) fun a ha =>
    hs a fun x => by have := xOwnR ht ha; have := (hZ _ x).2.2; omega⟩
end

/-- The three memo tables of the rewriters: `T_XO`, `T_IX`, `T_IX2`. -/
def mTabs : List T64.Tb := [⟨68719482176, 224145702912, 24⟩, ⟨68719482496, 226561622016, 24⟩, ⟨68719482624, 227232710656, 24⟩]

theorem mLay {C : Ctx} (hD : DomAll C) : ∀ t ∈ mTabs, T64.Lay C t.d t.p t.cap := by
  intro t ht
  have hb : ∀ t ∈ mTabs, t.cap = 24 ∧ t.p.toNat % 8 = 0 ∧ 224145702912 ≤ t.p.toNat ∧ t.p.toNat + 32 * 2 ^ 24 ≤ 335007449088 ∧ t.d.toNat % 8 = 0 ∧ 68719476736 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719484928 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb t ht
  rw [h1]
  exact ⟨by decide, h2, by omega, fun a a1 a2 a3 => hD a a1 (by omega) (by omega), h5, by omega, fun a a1 a2 a3 => hD a a1 (by omega) (by omega), by unfold Memo.Apart; omega⟩

theorem mOwn {t : T64.Tb} (ht : t ∈ mTabs) {q : W} (h : T64.Own t.d t.p t.cap q) : (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (68719482496 ≤ q.toNat ∧ q.toNat < 68719482560) ∨ (68719482624 ≤ q.toNat ∧ q.toNat < 68719482688) ∨
    (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) ∨ (226561622016 ≤ q.toNat ∧ q.toNat < 227098492928) ∨ (227232710656 ≤ q.toNat ∧ q.toNat < 227769581568) := by
  unfold T64.Own at h
  rcases List.mem_cons.1 ht with rfl | ht
  · have a1 : (68719482176 : W).toNat = 68719482176 := rfl
    have a2 : (224145702912 : W).toNat = 224145702912 := rfl
    dsimp only at h; omega
  rcases List.mem_cons.1 ht with rfl | ht
  · have a1 : (68719482496 : W).toNat = 68719482496 := rfl
    have a2 : (226561622016 : W).toNat = 226561622016 := rfl
    dsimp only at h; omega
  · obtain rfl := List.mem_singleton.1 ht
    have a1 : (68719482624 : W).toNat = 68719482624 := rfl
    have a2 : (227232710656 : W).toNat = 227232710656 := rfl
    dsimp only at h; omega

universe w
/-- **The state while a block is checked.** -/
structure Kx (V : Type w) [ConLeche.SetTheory V] (G : Gx σ C X) (g0 : State) (s : St σ) where
  g : State
  sg : List (List NM.L2.Snap)
  P : ConLeche.Model.EnvModel V G.env → Prop
  Q : Bst G g s
  top : Nat
  qp : QP2 V G.env g0 g sg P
  tab : ∀ t ∈ mTabs, ∃ f, T64.Map64 C s.mem t.d t.p t.cap f
  topE : s.mem 68719478272 = nw top
  t8 : top % 8 = 0
  tl : 283467841536 ≤ top
  th : top ≤ 287762808832
  /-- the context of the queries, and the types of its variables -/
  gh : NM.Blk.QCtx × (Nat → Expr)
  sea : Sea gh.1 gh.2 g s Q

variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s'' : St σ}

/-- The node `w` is the term `t`. -/
def Kx.D (x : Kx V G g0 s) (w : W) (t : Expr) : Prop := x.Q.D w t

/-- **Later.** -/
structure Kx.Le (k : Nat) (Z : W → Prop) (x : Kx V G g0 s) (y : Kx V G g0 s') : Prop where
  q : x.Q.Le VolA y.Q
  p : ∀ m, y.P m → x.P m
  top : x.top ≤ y.top
  ar : ∀ q, Arn q → q.toNat < k → s'.mem q = s.mem q
  ps : ∀ q, Pst q → ¬ Z q → s'.mem q = s.mem q
  se : ¬ Z 292057776656 → y.gh = x.gh

theorem Kx.Le.refl {k : Nat} {Z : W → Prop} (x : Kx V G g0 s) : x.Le k Z x := ⟨.refl _, fun _ h => h, Nat.le_refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

theorem Kx.Le.trans {k k' : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} {z : Kx V G g0 s''} (h : x.Le k Z y) (h' : y.Le k' Z z) (hk : k ≤ k') : x.Le k Z z :=
  ⟨h.q.trans h'.q, fun m p => h.p m (h'.p m p), Nat.le_trans h.top h'.top, fun q q1 q2 => (h'.ar q q1 (Nat.lt_of_lt_of_le q2 hk)).trans (h.ar q q1 q2), fun q q1 q2 => (h'.ps q q1 q2).trans (h.ps q q1 q2), fun q => (h'.se q).trans (h.se q)⟩

theorem Kx.Le.mono {k k' : Nat} {Z Z' : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) (hk : k' ≤ k) (hz : ∀ q, Z q → Z' q) : x.Le k' Z' y :=
  { h with ar := fun q q1 q2 => h.ar q q1 (Nat.lt_of_lt_of_le q2 hk), ps := fun q q1 q2 => h.ps q q1 fun x => q2 (hz q x), se := fun q => h.se fun x => q (hz _ x) }

/-- One call after another. -/
theorem Kx.Le.then {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} {z : Kx V G g0 s''} (h : x.Le x.top Z y) (h' : y.Le y.top Z z) : x.Le x.top Z z := h.trans h' h.top

theorem Kx.Le.no {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k NoW y) : x.Le k Z y := h.mono (Nat.le_refl _) fun _ x => x.elim

theorem Kx.Le.den {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {w : W} {t : Expr} (hd : x.D w t) : y.D w t := h.q.den _ _ hd

/-- The word `w` is the level `u`. -/
def Kx.Lv (x : Kx V G g0 s) (w : W) (u : Level) : Prop := ∃ j, w = nw j ∧ j < x.Q.fs.atoms.nl ∧ x.Q.fs.atoms.lvl j = u

theorem Kx.Le.lv {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {w : W} {u : Level} (hd : x.Lv w u) : y.Lv w u := by
  obtain ⟨j, h1, h2, h3⟩ := hd
  exact ⟨j, h1, (h.q.lv j h2).1, (h.q.lv j h2).2.trans h3⟩

/-- The word `w` is the list of levels `us`. -/
def Kx.Ls (x : Kx V G g0 s) (w : W) (us : List Level) : Prop := ∃ j, w = nw j ∧ j < x.Q.fs.atoms.nls ∧ x.Q.fs.atoms.lvls j = us ∧ LvL x.Q.fs.atoms j

theorem Kx.Le.lvs {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {w : W} {us : List Level} (hd : x.Ls w us) : y.Ls w us := by
  obtain ⟨j, h1, h2, h3, xs, h4, h5⟩ := hd
  have e := h.q.ls j h2
  exact ⟨j, h1, e.1, e.2.trans h3, xs, fun a ha => (h.q.lv a (h4 a ha)).1, e.2.trans (h5.trans (List.map_congr_left fun a ha => ((h.q.lv a (h4 a ha)).2).symm))⟩

/-- The word `w` is the name `n`. -/
def Kx.Nm (x : Kx V G g0 s) (w : W) (n : Name) : Prop := ∃ j, w = nw j ∧ j < 2 ^ 27 ∧ x.Q.fs.atoms.name j = n

theorem Kx.Le.nm {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {w : W} {n : Name} (hd : x.Nm w n) : y.Nm w n := by
  obtain ⟨j, h1, h2, h3⟩ := hd
  exact ⟨j, h1, h2, by rw [h.q.name]; exact h3⟩

/-! ### Arrays in the arena -/

/-- **The `u32` words `ws` lie at `p`**, below the top of the arena. -/
def Kx.Ar (x : Kx V G g0 s) (p : W) (ws : List W) : Prop :=
  ∀ j (h : j < ws.length), (p.toNat % 4 = 0 ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 4 * ws.length ≤ x.top) ∧ ld32 C s.mem (ad4 p j) = some ws[j]

theorem Kx.Ar.nil {x : Kx V G g0 s} {p : W} : x.Ar p [] := fun _ h => absurd h (Nat.not_lt_zero _)

/-- Where a cell of an array is. -/
theorem ar_at {p : W} {n k : Nat} (h1 : p.toNat % 4 = 0) (h2 : 283467841536 ≤ p.toNat) (h3 : p.toNat + 4 * n ≤ k) (h4 : k ≤ 287762808832) (h8 : k % 8 = 0) {j : Nat} (hj : j < n) :
    (ad4 p j).toNat = p.toNat + 4 * j ∧ (ad4 p j).toNat % 4 = 0 ∧ Arn (align8 (ad4 p j)) ∧ (align8 (ad4 p j)).toNat < k ∧ (align8 (ad4 p j)).toNat % 8 = 0 := by
  have e := ad4_toNat (p := p) (i := j) (by omega)
  have := align8_toNat (ad4 p j)
  unfold Arn; omega

theorem Kx.Le.arr {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {ws : List W} (ha : x.Ar p ws) (hk : x.top ≤ k) : y.Ar p ws := fun j hj => by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ha j hj
  obtain ⟨-, a2, a3, a4, -⟩ := ar_at h1 h2 h3 x.th x.t8 hj
  exact ⟨⟨h1, h2, Nat.le_trans h3 h.top⟩, (ld32_congr a2 (h.ar _ a3 (Nat.lt_of_lt_of_le a4 hk))).trans h4⟩

theorem Kx.Ar.ld {x : Kx V G g0 s} {p : W} {ws : List W} (h : x.Ar p ws) {j : Nat} (hj : j < ws.length) : ld32 C s.mem (p + nw j <<< (2 : Nat)) = some ws[j] := (h j hj).2

/-- The nodes `ws` are the terms `ts`. -/
def Kx.Ds (x : Kx V G g0 s) (ws : List W) (ts : List Expr) : Prop := ws.length = ts.length ∧ ∀ j (h : j < ws.length) (h' : j < ts.length), x.D ws[j] ts[j]

theorem Kx.Le.dens {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {ws : List W} {ts : List Expr} (hd : x.Ds ws ts) : y.Ds ws ts := ⟨hd.1, fun j a b => h.den (hd.2 j a b)⟩

/-- **The nodes of the terms `ts` lie at `p`.** -/
def Kx.Ts (x : Kx V G g0 s) (p : W) (ts : List Expr) : Prop := ∃ ws, x.Ar p ws ∧ x.Ds ws ts

theorem Kx.Le.ts {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {p : W} {ts : List Expr} (hd : x.Ts p ts) (hk : x.top ≤ k) : y.Ts p ts :=
  hd.imp fun _ a => ⟨h.arr a.1 hk, h.dens a.2⟩

theorem Kx.Ts.nil {x : Kx V G g0 s} {p : W} : x.Ts p [] := ⟨[], .nil, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Kx.Ts.ld {x : Kx V G g0 s} {p : W} {ts : List Expr} (h : x.Ts p ts) {j : Nat} (hj : j < ts.length) : ∃ w, ld32 C s.mem (p + nw j <<< (2 : Nat)) = some w ∧ x.D w ts[j] := by
  obtain ⟨ws, h1, h2, h3⟩ := h
  exact ⟨ws[j]'(by omega), h1.ld (by omega), h3 j (by omega) hj⟩

/-! ### Calls -/

/-- The clock goes down. -/
def Kx.still (x : Kx V G g0 s) (e1 : s'.mem = s.mem) (e2 : s'.ffi = s.ffi) : Kx V G g0 s' :=
  { x with Q := x.Q.still e1 e2, tab := by rw [e1]; exact x.tab, topE := by rw [e1]; exact x.topE, sea := x.sea.move (x.Q.le_still e1 e2 (Z := NoW)).den fun _ _ => by rw [e1] }

theorem Kx.le_still {k : Nat} {Z : W → Prop} (x : Kx V G g0 s) (e1 : s'.mem = s.mem) (e2 : s'.ffi = s.ffi) : x.Le k Z (x.still e1 e2) :=
  ⟨x.Q.le_still e1 e2, fun _ h => h, Nat.le_refl _, fun _ _ _ => by rw [e1], fun _ _ _ => by rw [e1], fun _ => rfl⟩

/-- The state when a callee starts. -/
def Kx.dec (x : Kx V G g0 s) : Kx V G g0 s.dec := x.still rfl rfl

theorem Kx.le_dec {k : Nat} {Z : W → Prop} (x : Kx V G g0 s) : x.Le k Z x.dec := Kx.le_still x (s' := s.dec) rfl rfl

/-- **What a function leaves**: a later state with `Φ` of the answer; the arena below the old top is as it was. -/
def Kx.Ret (x : Kx V G g0 s) (Z : W → Prop) (Φ : W → ∀ {s' : St σ}, Kx V G g0 s' → Prop) (w : W) (s' : St σ) : Prop := ∃ y : Kx V G g0 s', x.Le x.top Z y ∧ Φ w y

theorem Kx.call (x : Kx V G g0 s) {Z : W → Prop} {Φ : W → ∀ {s' : St σ}, Kx V G g0 s' → Prop} {α : Type} {f : PM σ W} {κ : W → PM σ α} {Q : α → St σ → Prop} (h : wp f (x.dec.Ret Z Φ) X s.dec)
    (hk : ∀ w s' (y : Kx V G g0 s'), x.Le x.top Z y → Φ w y → wp (κ w) Q X s') : wp (PM.call f κ PM.throw) Q X s :=
  wp_call (h.imp (fun w s' ⟨y, h1, h2⟩ => hk w s' y (x.le_dec.trans h1 (Nat.le_refl _)) h2) fun _ _ _ q => wp_throw q)

/-! ### Stores -/

/-- The words that a step in the block checker's words may change without a word about tables and the top. -/
def Pln (q : W) : Prop := Cel q ∧ q.toNat ≠ 68719478272 ∧ ¬ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∧ ¬ (68719482496 ≤ q.toNat ∧ q.toNat < 68719482560) ∧ ¬ (68719482624 ≤ q.toNat ∧ q.toNat < 68719482688) ∧
  ¬ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) ∧ ¬ (226561622016 ≤ q.toNat ∧ q.toNat < 227098492928) ∧ ¬ (227232710656 ≤ q.toNat ∧ q.toNat < 227769581568) ∧ q.toNat ≠ 292057776696 ∧ ¬ (292058300416 ≤ q.toNat ∧ q.toNat < 292058824704)

/-- **A step in plain words.** -/
theorem Kx.pln (x : Kx V G g0 s) {Z : W → Prop} {k : Nat} (hφ : SameF s.ffi s'.ffi) (hs : ∀ q, ¬ Z q → s'.mem q = s.mem q) (hZ : ∀ q, Z q → Pln q) (hk : ∀ q, Z q → Arn q → k ≤ q.toNat) :
    ∃ y : Kx V G g0 s', x.Le k Z y ∧ y.top = x.top ∧ y.P = x.P := by
  obtain ⟨Q', q1, -, -⟩ := x.Q.cel hφ hs fun q hq => (hZ q hq).1
  exact ⟨⟨x.g, x.sg, x.P, Q', x.top, x.qp, fun t ht => (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) fun a ha => hs a fun z => by have := mOwn ht ha; have := (hZ _ z).2; omega,
    (hs _ fun z => (hZ _ z).2.1 rfl).trans x.topE, x.t8, x.tl, x.th, x.gh, x.sea.move q1.den fun a ha => hs a fun z => by have := (hZ _ z).2; unfold SeA at ha; omega⟩, ⟨q1.mono fun q hq => .inl (hZ q hq).1.1, fun _ h => h, Nat.le_refl _, fun q q1 q2 => hs q fun z => by have := hk q z q1; omega, fun q _ q2 => hs q q2, fun _ => rfl⟩, rfl, rfl⟩

/-- **A store to a cell.** -/
theorem Kx.st64 (x : Kx V G g0 s) {Z : W → Prop} {k : Nat} {a v : W} (h8 : a.toNat % 8 = 0) (ha : Pln a) (hn : ¬ Arn a) (hz : Pst a → Z a) : st64 C s.mem a v = some (upd1 s.mem a v) ∧
    ∃ y : Kx V G g0 (⟨upd1 s.mem a v, s.clock, s.ffi⟩ : St σ), x.Le k Z y ∧ y.top = x.top ∧ y.P = x.P := by
  have hb := ha.1.1
  refine ⟨st64_dom (G.hA a h8 (by unfold BvW at hb; omega) (by unfold BvW at hb; omega)), ?_⟩
  obtain ⟨y, h1, h2⟩ := x.pln (s' := ⟨upd1 s.mem a v, s.clock, s.ffi⟩) (Z := fun q => q = a) (k := k) (.refl _) (fun q hq => upd1_ne _ _ hq) (fun q hq => hq ▸ ha) fun q hq h => absurd (hq ▸ h) hn
  exact ⟨y, { h1 with ps := fun q q1 q2 => h1.ps q q1 fun e => q2 (e ▸ hz (e ▸ q1)), se := fun q2 => h1.se fun e => q2 (by subst e; exact hz (by unfold Pst; decide)) }, h2⟩

/-- The context of the queries is another one. -/
def Kx.wg (x : Kx V G g0 s) {q : NM.Blk.QCtx} {T : Nat → Expr} (h : Sea q T x.g s x.Q) : Kx V G g0 s := { x with gh := (q, T), sea := h }

theorem Kx.le_wg (x : Kx V G g0 s) {q : NM.Blk.QCtx} {T : Nat → Expr} (h : Sea q T x.g s x.Q) {k : Nat} {Z : W → Prop} (hz : Z 292057776656) : x.Le k Z (x.wg h) :=
  ⟨.refl _, fun _ h => h, Nat.le_refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun n => absurd hz n⟩

/-- **The counter of the closed forms is set to 0.** -/
theorem Kx.seal0 (x : Kx V G g0 s) (q : NM.Blk.QCtx) (T : Nat → Expr) : ConPanqueque.Lift.st64 C s.mem 292057776696 0 = some (upd1 s.mem 292057776696 0) ∧
    ∃ y : Kx V G g0 (⟨upd1 s.mem 292057776696 0, s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k (fun q => q = 292057776656) y) ∧ y.top = x.top ∧ y.gh = (q, T) := by
  refine ⟨st64_dom (G.hA _ (by decide) (by decide) (by decide)), ?_⟩
  have hs : ∀ q, q ≠ 292057776696 → upd1 s.mem 292057776696 0 q = s.mem q := fun q hq => upd1_ne _ _ hq
  obtain ⟨Q', q1, -, -⟩ := x.Q.cel (s' := ⟨upd1 s.mem 292057776696 0, s.clock, s.ffi⟩) (Z := fun q => q = 292057776696) (.refl _) hs fun q hq => by subst hq; unfold Cel BvW; decide
  refine ⟨⟨x.g, x.sg, x.P, Q', x.top, x.qp, fun t ht => (x.tab t ht).imp fun _ q => q.frame (mLay G.hA t ht) fun a ha => hs a fun e => ?_, (hs _ (by decide)).trans x.topE, x.t8, x.tl, x.th, (q, T), .zero (upd1_self s.mem 292057776696 0)⟩,
    fun k => ⟨q1.mono fun q hq => .inl (by subst hq; unfold BvW; decide), fun _ h => h, Nat.le_refl _, fun q q1 _ => hs q fun e => ?_, fun q q1 _ => hs q fun e => ?_, fun n => absurd rfl n⟩, rfl, rfl⟩
  · subst e; revert q1; unfold Arn; decide
  · subst e; revert q1; unfold Pst; decide
  · subst e; have := mOwn ht ha; revert this; decide

/-- **A store to the arena.** -/
theorem Kx.st32 (x : Kx V G g0 s) {Z : W → Prop} {k : Nat} {a : W} (v : W) (h4 : a.toNat % 4 = 0) (h1 : 283467841536 ≤ a.toNat) (h2 : a.toNat < 287762808832) (hk : k ≤ a.toNat / 8 * 8) : ∃ m', st32 C s.mem a v = some m' ∧
    ld32 C m' a = some (lo32 v) ∧ (∀ b : W, b.toNat % 4 = 0 → b ≠ a → ld32 C m' b = ld32 C s.mem b) ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), x.Le k Z y ∧ y.top = x.top ∧ y.P = x.P := by
  have e := align8_toNat a
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s.mem) (a := a) v h4 (G.hA _ (by omega) (by omega) (by omega))
  obtain ⟨y, h3, h5⟩ := x.pln (s' := ⟨m', s.clock, s.ffi⟩) (Z := fun q => q = align8 a) (k := k) (.refl _) (fun q hq => e4 q hq) (fun q hq => by subst hq; unfold Pln Cel BvW; omega) fun q hq _ => by subst hq; omega
  exact ⟨m', e1, e2, e3, y, { h3 with ps := (fun q q1 _ => h3.ps q q1 fun e => by subst e; unfold Pst at q1; omega), se := (fun _ => h3.se fun c => by have := congrArg BitVec.toNat c; rw [show (292057776656 : W).toNat = 292057776656 from rfl] at this; omega) }, h5⟩

/-! ### The arena -/

/-- **The top of the arena moves.** -/
theorem Kx.setTop (x : Kx V G g0 s) {t : Nat} (h8 : t % 8 = 0) (hl : 283467841536 ≤ t) (hh : t ≤ 287762808832) : ∃ y : Kx V G g0 (⟨upd1 s.mem 68719478272 (nw t), s.clock, s.ffi⟩ : St σ), y.top = t ∧ y.P = x.P ∧ (x.top ≤ t → ∀ k Z, x.Le k Z y) := by
  obtain ⟨Q', q1, -, -⟩ := x.Q.cel (s' := ⟨upd1 s.mem 68719478272 (nw t), s.clock, s.ffi⟩) (Z := fun q => q = 68719478272) (.refl _) (fun q hq => upd1_ne _ _ hq) fun q hq => by subst hq; unfold Cel BvW; decide
  refine ⟨⟨x.g, x.sg, x.P, Q', t, x.qp, fun u hu => (x.tab u hu).imp fun _ q => q.frame (mLay G.hA u hu) fun a ha => upd1_ne _ _ fun e => ?_, upd1_self s.mem 68719478272 (nw t), h8, hl, hh, x.gh, x.sea.move q1.den fun a ha => upd1_ne _ _ fun e => by subst e; revert ha; unfold SeA; decide⟩, rfl, rfl, fun ht k Z =>
    ⟨q1.mono fun q hq => .inl (by subst hq; unfold BvW; decide), fun _ h => h, ht, fun q q1 _ => upd1_ne _ _ fun e => ?_, fun q q1 _ => upd1_ne _ _ fun e => ?_, fun _ => rfl⟩⟩
  · subst e; revert q1; unfold Arn; decide
  · subst e; revert q1; unfold Pst; decide
  · subst e; have := mOwn hu ha; have a1 : (68719478272 : W).toNat = 68719478272 := rfl; omega

theorem Fd_xalloc (hctx : CtxOK C Nm.prog Nm.exns) (n : W) : Fd (σ := σ) C Nm.prog (nm [120, 97, 108, 108, 111, 99]) [n] = Nm.l_xalloc C n := by unfold Fd; rw [Nm.F_xalloc hctx]; rfl

/-- **`xalloc`**: `n` bytes at the old top. -/
theorem xalloc_wp (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 40) :
    wp (Nm.l_xalloc C (nw n)) (x.Ret NoW fun w _ y => w.toNat = x.top ∧ x.top + n ≤ y.top ∧ y.P = x.P) X s := by
  have hl := x.tl; have hh := x.th; have h8 := x.t8
  have n64 : ∀ {m : Nat}, m < 2 ^ 64 → (nw m).toNat = m := fun h => by unfold nw; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have e1 : ((nw x.top + nw n + 7 : W) &&& 0xFFFFFFFFFFFFFFF8).toNat = (x.top + n + 7) / 8 * 8 := by
    rw [show ((nw x.top + nw n + 7 : W) &&& 0xFFFFFFFFFFFFFFF8) = align8 (nw x.top + nw n + 7) from Nf.mask8 _, align8_toNat, BitVec.toNat_add, BitVec.toNat_add, n64 (by omega), n64 (by omega), show (7 : W).toNat = 7 from rfl]; omega
  dsimp only [Nm.l_xalloc, Nm.s_xalloc]
  refine wp_ev (ld64_dom (G.hA _ (by decide) (by decide) (by decide))) ?_
  rw [x.topE]
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun hc => ?_
  have hc : (x.top + n + 7) / 8 * 8 ≤ 287762808832 := by
    refine Nat.le_of_not_lt fun q => hc (BitVec.lt_def.2 ?_)
    rw [e1]; exact q
  refine wp_upd (st64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_pure ?_)
  obtain ⟨y, y1, y2, y3⟩ := x.setTop (t := (x.top + n + 7) / 8 * 8) (by omega) (by omega) hc
  have e2 : ((nw x.top + nw n + 7 : W) &&& 0xFFFFFFFFFFFFFFF8) = nw ((x.top + n + 7) / 8 * 8) := BitVec.eq_of_toNat_eq (by rw [e1, n64 (by omega)])
  rw [e2]
  exact ⟨y, y3 (by omega) _ _, n64 (by omega), by omega, y2⟩

/-! ### The constructors -/

theorem Kx.via (x : Kx V G g0 s) {Z : W → Prop} {L : List (W × Expr)} (hL : ∀ p ∈ L, x.D p.1 p.2) : Blt V Z (And2 NoR XoT) x.Q (fun _ => True) L s :=
  ⟨x.g, [], x.Q, .nil fun _ => trivial, .refl _, ⟨trivial, x.tab _ (.head _)⟩, hL⟩

/-- **Back from a step of the gates**, with what is kept. -/
theorem Kx.backQ (x : Kx V G g0 s) {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)} (h : Blt V Z R x.Q P L s') (hZ : ∀ q, Z q → XaW q) (hR : ∀ g s Q, R g s Q → XoT g s Q) :
    ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ (∀ p ∈ L, y.D p.1 p.2) ∧ (∀ m, y.P m → P m) ∧ y.top = x.top ∧ R y.g s' y.Q := by
  obtain ⟨g', sg, Q', hq, h1, h2, h3⟩ := h
  have hx : ∀ q, Z q → q.toNat = 68719478288 ∨ q.toNat = 68719478296 ∨ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) := fun q hq => by
    rcases hZ q hq with rfl | rfl | x
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (ownXO x))
  have hm : ∀ q, BvW q → ¬ (q.toNat = 68719478288 ∨ q.toNat = 68719478296 ∨ (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824)) → s'.mem q = s.mem q :=
    fun q q1 q2 => h1.mem q q1.nqu (fun x => q2 (hx q x)) q1.g
  refine ⟨⟨g', _, _, Q', x.top, x.qp.seq hq, fun t ht => ?_, (hm _ (by unfold BvW; decide) (by decide)).trans x.topE, x.t8, x.tl, x.th, x.gh, x.sea.move h1.den fun a ha => hm a ha.bv (by unfold SeA at ha; omega)⟩,
    fun k => ⟨h1.mono fun q hq => .inl (by have := hx q hq; unfold BvW; omega), fun _ p => p.1, Nat.le_refl _, fun q q1 _ => hm q (.arn q1) (by unfold Arn at q1; omega), fun q q1 _ => hm q q1.bk (by unfold Pst at q1; omega), fun _ => rfl⟩, h3, fun _ p => p.2, rfl, h2⟩
  rcases List.mem_cons.1 ht with rfl | ht
  · exact hR _ _ _ h2
  · refine (x.tab t (.tail _ ht)).imp fun _ q => q.frame (mLay G.hA t (.tail _ ht)) fun a ha => ?_
    have : (68719482496 ≤ a.toNat ∧ a.toNat < 68719482560) ∨ (68719482624 ≤ a.toNat ∧ a.toNat < 68719482688) ∨ (226561622016 ≤ a.toNat ∧ a.toNat < 227098492928) ∨ (227232710656 ≤ a.toNat ∧ a.toNat < 227769581568) := by
      have := mOwn (.tail _ ht) ha
      unfold T64.Own at ha
      rcases List.mem_cons.1 ht with rfl | ht
      · have a1 : (68719482496 : W).toNat = 68719482496 := rfl
        have a2 : (226561622016 : W).toNat = 226561622016 := rfl
        dsimp only at ha; omega
      · obtain rfl := List.mem_singleton.1 ht
        have a1 : (68719482624 : W).toNat = 68719482624 := rfl
        have a2 : (227232710656 : W).toNat = 227232710656 := rfl
        dsimp only at ha; omega
    exact hm a (by unfold BvW; omega) (by omega)

/-- **Back from a step of the gates.** -/
theorem Kx.back (x : Kx V G g0 s) {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {P : ConLeche.Model.EnvModel V G.env → Prop} {L : List (W × Expr)} (h : Blt V Z R x.Q P L s') (hZ : ∀ q, Z q → XaW q) (hR : ∀ g s Q, R g s Q → XoT g s Q) :
    ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ (∀ p ∈ L, y.D p.1 p.2) ∧ (∀ m, y.P m → P m) ∧ y.top = x.top := by
  obtain ⟨y, h1, h2, h3, h4, -⟩ := x.backQ h hZ hR
  exact ⟨y, h1, h2, h3, h4⟩

/-- The answer is the node of `t`. -/
def IsN (t : Expr) (w : W) {s' : St σ} (y : Kx V G g0 s') : Prop := y.D w t

theorem Kx.mk1 (x : Kx V G g0 s) {L : List (W × Expr)} {t : Expr} {f : PM σ W} (hL : ∀ p ∈ L, x.D p.1 p.2)
    (h : Blt V NoW (And2 NoR XoT) x.Q (fun _ => True) L s → wp f (fun w s2 => Blt V NoW (And2 NoR XoT) x.Q (fun _ => True) ((w, t) :: L) s2) X s) : wp f (x.Ret NoW (IsN t)) X s :=
  (h (x.via hL)).imp (fun w s2 q => by
    obtain ⟨y, h1, h2, -, -⟩ := x.back q (fun _ h => h.elim) fun _ _ _ h => h.2
    exact ⟨y, h1 _, h2 _ (.head _)⟩) fun _ _ _ h => h

section
variable {a b c : W} {F E Y T : Expr}
theorem two_mem {x : Kx V G g0 s} (h1 : x.D a F) (h2 : x.D b E) : ∀ p ∈ [(a, F), (b, E)], x.D p.1 p.2 := fun p hp => by
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h1
  · obtain rfl := List.mem_singleton.1 hp; exact h2
theorem one_mem {x : Kx V G g0 s} (h1 : x.D a F) : ∀ p ∈ [(a, F)], x.D p.1 p.2 := fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact h1

theorem Kx.app (x : Kx V G g0 s) (h1 : x.D a F) (h2 : x.D b E) : wp (Nm.l_nd_mk C 4 a b 0) (x.Ret NoW (IsN (.app F E))) X s := x.mk1 (two_mem h1 h2) fun h => h.app (.head _) (.tail _ (.head _))
theorem Kx.lam (x : Kx V G g0 s) (h1 : x.D a F) (h2 : x.D b E) : wp (Nm.l_nd_mk C 5 a b 0) (x.Ret NoW (IsN (.lam F E))) X s := x.mk1 (two_mem h1 h2) fun h => h.lam (.head _) (.tail _ (.head _))
theorem Kx.pi (x : Kx V G g0 s) (h1 : x.D a F) (h2 : x.D b E) : wp (Nm.l_nd_mk C 6 a b 0) (x.Ret NoW (IsN (.forallE F E))) X s := x.mk1 (two_mem h1 h2) fun h => h.pi (.head _) (.tail _ (.head _))
theorem Kx.letE (x : Kx V G g0 s) (h1 : x.D a F) (h2 : x.D b E) (h3 : x.D c Y) : wp (Nm.l_nd_mk C 7 a b c) (x.Ret NoW (IsN (.letE F E Y))) X s :=
  x.mk1 (L := [(a, F), (b, E), (c, Y)]) (mem1 (P := fun p : W × Expr => x.D p.1 p.2) h1 (two_mem h2 h3)) fun h => h.letE (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
theorem Kx.bvar (x : Kx V G g0 s) {i : Nat} (hi : i < 2 ^ 32) : wp (Nm.l_nd_mk C 1 (nw i) 0 0) (x.Ret NoW (IsN (.bvar i))) X s := x.mk1 (L := []) (fun _ h => nomatch h) fun h => h.bvar hi
theorem Kx.fvar (x : Kx V G g0 s) {i : Nat} (hi : i < 2 ^ 32) (h1 : x.D b T) : wp (Nm.l_nd_mk C 13 (nw i) b 0) (x.Ret NoW (IsN (.fvar i T))) X s := x.mk1 (one_mem h1) fun h => h.fvar hi (.head _)
theorem Kx.proj (x : Kx V G g0 s) {i : Nat} {n : Name} (hn : x.Nm a n) (hi : i < 2 ^ 32) (h1 : x.D b E) : wp (Nm.l_nd_mk C 12 a b (nw i)) (x.Ret NoW (IsN (.proj n i E))) X s := by
  obtain ⟨k, rfl, hk, rfl⟩ := hn
  exact x.mk1 (one_mem h1) fun h => h.proj hk hi (.head _)

/-- A constructor, from its view. -/
theorem Kx.node (x : Kx V G g0 s) {k : Nat} {t : Expr} (hv : View x.Q.fs.atoms x.Q.D (nw x.Q.B) a b c k t) (hk : k ≤ 13) (hcn : Canon k b c)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) (hc : c.toNat < 2 ^ 32) (hls : k = 3 → ∀ j, j < 2 ^ 32 → b = nw j → LvL x.Q.fs.atoms j) : wp (Nm.l_nd_mk C (nw k) a b c) (x.Ret NoW (IsN t)) X s :=
  (x.Q.node hv hk hcn ha hb hc hls).imp (fun w s2 ⟨Q', q1, q2⟩ => by
    obtain ⟨y, h1, h2, -, -⟩ := x.back (Z := NoW) (R := And2 NoR XoT) (P := fun _ => True) (L := [(w, t)]) ⟨x.g, [], Q', .nil fun _ => trivial, q1, Kept.keep _ _ q1 ⟨trivial, x.tab _ (.head _)⟩, fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact q2⟩ (fun _ h => h.elim) fun _ _ _ h => h.2
    exact ⟨y, h1 _, h2 _ (.head _)⟩) fun _ _ _ h => h

theorem Kx.const (x : Kx V G g0 s) {n : Name} {us : List Level} (hn : x.Nm a n) (hu : x.Ls b us) : wp (Nm.l_nd_mk C 3 a b 0) (x.Ret NoW (IsN (.const n us))) X s := by
  obtain ⟨k, rfl, hk, rfl⟩ := hn
  obtain ⟨j, rfl, hj, rfl, h3⟩ := hu
  obtain ⟨cells, hp, -⟩ := x.Q.inv.pre.far
  have hj26 : j < 2 ^ 26 := Nat.lt_of_lt_of_le hj (Reps_ls0 hp.evm.lvl.1).1
  exact x.node (k := 3) (.const rfl rfl hk (by omega) hj) (by decide) (by unfold Canon; simp) (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat (by omega)]; omega) (by decide) fun _ i hi e => by
    obtain rfl : j = i := nw_inj (by omega) hi e
    exact h3

theorem Kx.sort (x : Kx V G g0 s) {u : Level} (hu : x.Lv a u) : wp (Nm.l_nd_mk C 2 a 0 0) (x.Ret NoW (IsN (.sort u))) X s := by
  obtain ⟨j, rfl, hj, rfl⟩ := hu
  obtain ⟨cells, hp, -⟩ := x.Q.inv.pre.far
  have hj26 : j < 2 ^ 32 := by have := hp.evm.lvl.1.lv.cap; omega
  exact x.node (k := 2) (.sort rfl hj26 hj) (by decide) (by unfold Canon; simp) (by rw [nw_toNat hj26]; exact hj26) (by decide) (by decide) fun h => absurd h (by decide)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.sort
#print axioms ConPanqueque.Lift.Front.Kx.const
#print axioms ConPanqueque.Lift.Front.xalloc_wp
