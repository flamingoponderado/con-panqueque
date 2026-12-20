import ConPanqueque.Code.Table

/-! # The concrete memory layout

Pancake's memory starts at `base = 2^32` (`pancake/ffi_checker.c` maps it there). Every
region has its own band:
- below `2^24`: the store descriptors (`DIR`), the free lists, the key buffer, the memo
  descriptors;
- from `T0`: one `TW` band per store table `(k, tier)`, 38 in all (band 26, the persistent `app` table's,
  is left unused: that table has its own band at `A0`);
- from `M0`: one `TW` band per memo region, 38 in all;
- from `E0`: the environment heap; from `A0`: the persistent `app` table; from `H0`: the value heap.

So each disjointness clause of the layout facts is linear arithmetic over band indices.

**Band offsets.**  Band `j` (store table `(k, tier)` is `j = 2k + tier`, memo region `i` is `j = 38 + i`) starts `64·(j+1)` bytes
past its `TW` boundary (`bandO`); the environment heap, the persistent `app` table and the value heap keep
offset 0, a set no band uses.  Without that offset every table's header, and every table's rows, derived words
and slots at a given index, sit at the same address modulo 4 KiB and so in the same L1/L2 set: the 57 headers
alone all fell in L1 set 0, and the conflict misses cost 10–15% of the cycles on the arena tests.  The offset
is far below each band's slack (a table spans 19 GiB of its 32 GiB band).  Within a table the derived array
starts 2048 bytes past `R + 16·cap` (and the key heap 4096 past `D`'s old end), so `rows[i]` and `ders[i]`,
read together, fall in different L1/L2 sets instead of the same one (L1 misses -15% to -26%). -/

open Flapjack Flapjack.Pancake.PanLang ConPanqueque.T ConPanqueque.V ConRon.Arena

namespace ConPanqueque.Code



def base : Nat := 2 ^ 32

/-! ## Capacities, in one place

Every store table but the persistent `app` table, and every memo region, has the same geometry:
`gN = 2^gB` hash slots, `gCap` rows and a `gKcap`-word key heap.  The rows stay below `gN / 2` (linear
probing at load ≤ 1/2), and `gCap ≤ 2^26` (a narrow handle's index field, `V/ESort.lean`'s `SepK.cap`).
A table spans `24 + 8·gN + 32·gCap + 8·gKcap` bytes (19 GiB), inside its 32 GiB `TW` band.  The key heap
(16 GiB) is that large for the literal table: one record of big-`Nat` arithmetic keeps every intermediate
literal (`perf/gf3-matrix-product`: ~3.5 GiB of 609 961-bit literals in one declaration).

The persistent `app` table (kind 13, tier 0: Init's 5.3 M rows, ~425 M at Mathlib scale) has its own
geometry `geoA` in a `TWA` band at `A0`: `gNA = 2^30` slots, `gCapA = 2^29` rows (an `app` handle is wide,
30 index bits; `capW 13 = 2^29`), a `gKcapA`-word key heap (a four-word record a row, `V/KA.lean`): 48 GiB
of the band's 64 GiB.

The program's whole extent, `H0 + 8·HNw` bytes past `base` (2.66 TiB), is mapped by `pancake/ffi_checker.c`
(`PNK_MEM_SIZE`) without reserving it: only touched pages cost memory, and fresh pages read zero.  Every
table's slot array grows from a small live range (`V/Grow.lean`), so a large band costs address space
only. -/
def gB : Nat := 27
def gN : Nat := 2 ^ gB
def gCap : Nat := 2 ^ 26
def gKcap : Nat := 2 ^ 31
def TW : Nat := 2 ^ 35
def T0 : Nat := 2 ^ 24
def M0 : Nat := T0 + 38 * TW
def E0 : Nat := M0 + 38 * TW
def ENw : Nat := 2 ^ 30
def gBA : Nat := 30
def gNA : Nat := 2 ^ gBA
def gCapA : Nat := 2 ^ 29
def gKcapA : Nat := 2 ^ 31
def TWA : Nat := 2 ^ 36
def A0 : Nat := E0 + 8 * ENw
def H0 : Nat := A0 + TWA
def HNw : Nat := 2 ^ 35

/-- The initial live size of a persistent store table: `2^gB0` slots (it doubles as rows arrive,
`V/Grow.lean`, up to `gN`). -/
def gB0 : Nat := 10

/-- Band `j`'s start offset: the `TW` boundary plus `64·(j+1)` bytes (a distinct cache set per band). -/
def bandO (j : Nat) : Nat := T0 + j * TW + 64 * (j + 1)

/-- A table's geometry in the band starting at offset `o`: header (count, key-heap top, live mask),
`gN` slots of which the first `2^b0` are live at the start, `gCap` rows, the derived words, a
`gKcap`-word key heap. -/
def geoAt (o b0 : Nat) : VGeo where
  n := gN
  b := gB
  b0 := b0
  cap := gCap
  kcap := gKcap
  C := BitVec.ofNat 64 (base + o)
  S := BitVec.ofNat 64 (base + o + 24)
  R := BitVec.ofNat 64 (base + o + 24 + 8 * gN)
  D := BitVec.ofNat 64 (base + o + 24 + 8 * gN + 16 * gCap + 2048)
  KH := BitVec.ofNat 64 (base + o + 24 + 8 * gN + 32 * gCap + 4096)

/-- The persistent `app` table's geometry, in its own band at `A0`. -/
def geoA (b0 : Nat) : VGeo where
  n := gNA
  b := gBA
  b0 := b0
  cap := gCapA
  kcap := gKcapA
  C := BitVec.ofNat 64 (base + A0)
  S := BitVec.ofNat 64 (base + A0 + 24)
  R := BitVec.ofNat 64 (base + A0 + 24 + 8 * gNA)
  D := BitVec.ofNat 64 (base + A0 + 24 + 8 * gNA + 16 * gCapA)
  KH := BitVec.ofNat 64 (base + A0 + 24 + 8 * gNA + 32 * gCapA)

/-- The scratch tier's smallest live size: `2^gB1` slots.  A scratch table goes back to it at every
per-record clear (`T/Decl/Scratch.lean`, `clearCodeS`), so it is small: the clear zeroes the live slots. -/
def gB1 : Nat := 6

/-- A store tier's initial (and, for the scratch tier, per-record) live size: the persistent tier grows from
`2^gB0` slots, the scratch tier from `2^gB1`. -/
def bOf : Nat → Nat
  | 0 => gB0
  | _ => gB1

/-- A memo region's smallest live size: every memo region (the per-record memos, caches and mode memos, the
constant table and the projection-table map) grows from `2^gB1` slots; the per-record ones go back to it at
every clear (`T/MemoClear.lean`). -/
def mbOf (_ : Nat) : Nat := gB1

def mIdx : MemoK → Nat
  | .inst1 => 0 | .instL => 1 | .lift => 2 | .abs1 => 3 | .inst1L => 4 | .instLP => 5
def cIdx : CacheK → Nat
  | .whnfCore => 0 | .whnfCoreCheap => 1 | .whnf => 2 | .infer => 3 | .inferIO => 4 | .defeq => 5
  | .constTy => 6 | .constVal => 7 | .ruleBody => 8

/-- A memo region's index, `< 38`; the eager mode memos sit 9 above the plain ones; the open-depth memo
is last (`37`). -/
def rIdx : Region → Nat
  | .e k => mIdx k
  | .n .bvarB => 6
  | .n .fvarB => 7
  | .n .od => 37
  | .c k => 8 + cIdx k
  | .m false k => 17 + cIdx k
  | .m true k => 26 + cIdx k
  | .env => 35
  | .tbl => 36

theorem rIdx_lt : ∀ r : Region, rIdx r < 38
  | .e k => by cases k <;> decide
  | .n k => by cases k <;> decide
  | .c k => by cases k <;> decide
  | .m b k => by cases b <;> cases k <;> decide
  | .env => by decide
  | .tbl => by decide

def cOf : Nat → CacheK
  | 0 => .whnfCore | 1 => .whnfCoreCheap | 2 => .whnf | 3 => .infer | 4 => .inferIO | 5 => .defeq
  | 6 => .constTy | 7 => .constVal | _ => .ruleBody

def rOf (i : Nat) : Region :=
  if i < 6 then .e (match i with | 0 => .inst1 | 1 => .instL | 2 => .lift | 3 => .abs1 | 4 => .inst1L | _ => .instLP)
  else if i < 8 then .n (if i = 6 then .bvarB else .fvarB)
  else if i < 17 then .c (cOf (i - 8))
  else if i < 26 then .m false (cOf (i - 17))
  else if i < 35 then .m true (cOf (i - 26))
  else if i = 35 then .env else if i = 36 then .tbl else .n .od

theorem rOf_rIdx : ∀ r : Region, rOf (rIdx r) = r
  | .e k => by cases k <;> rfl
  | .n k => by cases k <;> rfl
  | .c k => by cases k <;> rfl
  | .m b k => by cases b <;> cases k <;> rfl
  | .env => rfl
  | .tbl => rfl

theorem rIdx_inj {r r' : Region} (h : rIdx r = rIdx r') : r = r' := by
  rw [← rOf_rIdx r, ← rOf_rIdx r', h]

/-- Each kind's tag part of its handle words. -/
def tagW : Nat → BitVec 64
  | 1 => NTag.str.toUInt64.toBitVec * 67108864
  | 2 => NTag.num.toUInt64.toBitVec * 67108864
  | 3 => LTag.zero.toUInt64.toBitVec * 67108864
  | 4 => LTag.succ.toUInt64.toBitVec * 67108864
  | 5 => LTag.max.toUInt64.toBitVec * 67108864
  | 6 => LTag.imax.toUInt64.toBitVec * 67108864
  | 7 => LTag.param.toUInt64.toBitVec * 67108864
  | 8 => LsTag.list.toUInt64.toBitVec * 67108864
  | 9 => ETag.bvar.toUInt64.toBitVec * 67108864
  | 10 => ETag.fvar.toUInt64.toBitVec * 67108864
  | 11 => ETag.sort.toUInt64.toBitVec * 67108864
  | 12 => ETag.const.toUInt64.toBitVec * 67108864
  | 13 => 1073741824
  | 14 => ETag.lam.toUInt64.toBitVec * 67108864
  | 15 => ETag.forallE.toUInt64.toBitVec * 67108864
  | 16 => ETag.letE.toUInt64.toBitVec * 67108864
  | 17 => ETag.lit.toUInt64.toBitVec * 67108864
  | 18 => ETag.proj.toUInt64.toBitVec * 67108864
  | _ => 0

def layout : Layout where
  DIR := BitVec.ofNat 64 base
  geo k tier := if k = 13 ∧ tier = 0 then geoA (bOf tier) else geoAt (bandO (2 * k + tier)) (bOf tier)
  base k tier := (UInt32.ofNat tier).toUInt64.toBitVec * 2147483648 + tagW k

theorem geo_app {k tier : Nat} (h : k = 13 ∧ tier = 0) : layout.geo k tier = geoA (bOf tier) := if_pos h

theorem geo_nar {k tier : Nat} (h : ¬ (k = 13 ∧ tier = 0)) :
    layout.geo k tier = geoAt (bandO (2 * k + tier)) (bOf tier) := if_neg h

theorem layout_DIR : layout.DIR = BitVec.ofNat 64 base := rfl

/-- Membership in a store table's region, by cases on the `app` band. -/
theorem inR_layout (k tier : Nat) (a : BitVec 64) :
    inR (layout.geo k tier) a ↔ (k = 13 ∧ tier = 0 ∧ inR (geoA 0) a) ∨
      (¬ (k = 13 ∧ tier = 0) ∧ inR (geoAt (bandO (2 * k + tier)) 0) a) := by
  by_cases h : k = 13 ∧ tier = 0
  · rw [geo_app h]
    exact ⟨fun x => Or.inl ⟨h.1, h.2, x⟩, fun x => x.elim (fun y => y.2.2) (fun y => absurd h y.1)⟩
  · rw [geo_nar h]
    exact ⟨fun x => Or.inr ⟨h, x⟩, fun x => x.elim (fun y => absurd ⟨y.1, y.2.1⟩ h) (fun y => y.2)⟩

/-- The concrete context: the layout above, the rest as given. -/
def ctxOf (code : HolFiniteMapExact MlS (List (MlS × ShapeHOL) × ProgHOL 64 × ShapeHOL)) (H : List (BitVec 64))
    (saved : Option ConRon.Arena.ModeMemos) (St : ConRon.Arena.EStore) (fe : ConRon.Arena.IFEnv) (EH : List (BitVec 64))
    (envM tblM : Std.HashMap ConRon.Arena.NIdx (BitVec 64)) (pins : ConRon.Arena.Pins) (PO : Nat) : Ctx where
  L := layout
  FLn := BitVec.ofNat 64 (base + 4096)
  FLl := BitVec.ofNat 64 (base + 4104)
  FLs := BitVec.ofNat 64 (base + 4112)
  FLe := BitVec.ofNat 64 (base + 4120)
  KB := BitVec.ofNat 64 (base + 8192)
  code := code
  mG r := BitVec.ofNat 64 (base + 65536 + 64 * (rIdx r % 38))
  mg r := geoAt (bandO (38 + rIdx r % 38)) (mbOf (rIdx r % 38))
  HB := BitVec.ofNat 64 (base + H0)
  HN := HNw
  H := H
  EO := BitVec.ofNat 64 576
  saved := saved
  St := St
  fe := fe
  EB := BitVec.ofNat 64 (base + E0)
  EN := ENw
  EH := EH
  envM := envM
  tblM := tblM
  pins := pins
  PO := PO
  dirK := by decide
  flnK := by decide
  fllK := by decide
  flsK := by decide
  fleK := by decide
  kbK := by decide

theorem toNat_addr (x : Nat) (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem addr_add (x y : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) :=
  ConPanqueque.Scan.ofNat_add64 x y

/-- Membership in a band's table, as arithmetic on offsets. -/
theorem inR_geoAt (o b0 a : Nat) (ho : o + TW ≤ 2 ^ 44) (ha : a < 2 ^ 64) :
    ConPanqueque.V.inR (geoAt o b0) (BitVec.ofNat 64 a) ↔ base + o ≤ a ∧ a < base + o + 24 + 8 * gN + 32 * gCap + 4096 + 8 * gKcap := by
  unfold ConPanqueque.V.inR geoAt
  simp only
  rw [toNat_addr _ (by simp only [base, TW, gN, gB, gCap] at *; omega), toNat_addr _ ha,
    toNat_addr _ (by simp only [base, TW, gN, gB, gCap] at *; omega)]

set_option hygiene false in
/-- A layout clause: unfold the concrete addresses, then linear arithmetic. -/
macro "lay_tac" : tactic => `(tactic| (
    intros
    try simp only [ctxOf, inAny, inR_layout, layout_DIR, descAddr] at *
    simp only [ctxOf, inR, inAny, geoAt, geoA, gN, gB, gCap, gKcap, gNA, gBA, gCapA, gKcapA, descAddr, ecell, base,
      bandO, M0, T0, TW, E0, A0, H0, TWA, ENw, HNw, addr_add, not_exists, not_and, not_or, ne_eq, ← BitVec.toNat_inj] at *
    intros
    try simp (disch := omega) only [toNat_addr] at *
    omega))

/-- Every store table's geometry is a growable one (`V/Grow.lean`'s `GeoOK`). -/
theorem geoOK_layout (k tier : Nat) (hk : k < 19) (ht : tier < 2) : ConPanqueque.V.GeoOK (layout.geo k tier) := by
  by_cases h : k = 13 ∧ tier = 0
  · rw [geo_app h]
    refine ⟨rfl, (by show gBA ≤ 56; decide), (by show 2 * gCapA ≤ gNA; decide), ?_, ?_⟩ <;>
    · simp only [geoA, gNA, gBA, gCapA, base, A0, E0, M0, ENw, T0, TW]
      simp (disch := omega) only [toNat_addr]; omega
  · rw [geo_nar h]
    refine ⟨rfl, (by show gB ≤ 56; decide), (by show 2 * gCap ≤ gN; decide), ?_, ?_⟩ <;>
    · simp only [geoAt, bandO, gN, gB, gCap, base, T0, TW]
      simp (disch := omega) only [toNat_addr]; omega

/-- Every memo region's geometry is a growable one. -/
theorem geoOK_memo (i b0 : Nat) (hi : i < 38) : ConPanqueque.V.GeoOK (geoAt (bandO (38 + i)) b0) := by
  refine ⟨rfl, (by show gB ≤ 56; decide), (by show 2 * gCap ≤ gN; decide), ?_, ?_⟩ <;>
  · simp only [geoAt, bandO, gN, gB, gCap, base, M0, T0, TW]
    simp (disch := omega) only [toNat_addr]; omega

theorem mbOf_le (i : Nat) : mbOf i ≤ gB := by
  simp [mbOf, gB1, gB]

theorem bOf_le (k tier : Nat) : (layout.geo k tier).b0 ≤ (layout.geo k tier).b := by
  by_cases h : k = 13 ∧ tier = 0
  · rw [geo_app h]; simp only [geoA]; cases tier <;> simp [bOf, gB0, gB1, gBA]
  · rw [geo_nar h]; simp only [geoAt]; cases tier <;> simp [bOf, gB0, gB1, gB]

theorem sepK_layout (w k : Nat) (hw : w ≤ 4) (hk : k < 19) :
    SepK layout (BitVec.ofNat 64 (base + 4096)) (BitVec.ofNat 64 (base + 4104)) (BitVec.ofNat 64 (base + 4112))
      (BitVec.ofNat 64 (base + 4120)) (BitVec.ofNat 64 (base + 8192)) w k where
  pow := fun tier _ => by
    by_cases h : k = 13 ∧ tier = 0
    · rw [geo_app h]; simp [geoA, gNA, gBA]
    · rw [geo_nar h]; simp [geoAt, gN, gB]
  cap := fun tier _ => by
    by_cases h : k = 13 ∧ tier = 0
    · rw [geo_app h, h.1]; show gCapA ≤ capW 13; decide
    · rw [geo_nar h]; show gCap ≤ capW k; unfold capW gCap; split <;> decide
  dis := by lay_tac
  kbo := by lay_tac
  oth := by lay_tac
  dsc := by
    intro k' tier m hk' ht hm
    refine ⟨by lay_tac, by lay_tac, by lay_tac⟩
  fls := by
    intro F hF
    rcases hF with rfl | rfl | rfl | rfl <;> refine ⟨by lay_tac, by lay_tac, by lay_tac⟩

/-- **The layout facts hold for the concrete layout**, given the environment's and pins' relations. -/
theorem ctxOK_ctxOf (code H saved St fe EH envM tblM pins PO)
    (henv : EnvRel (ctxOf code H saved St fe EH envM tblM pins PO))
    (hpins : PinsE (ctxOf code H saved St fe EH envM tblM pins PO)) :
    CtxOK (ctxOf code H saved St fe EH envM tblM pins PO) where
  sepApp := sepK_layout _ _ (by decide) (by decide)
  b0App := rfl
  b1App := rfl
  kbMemo := by lay_tac
  kbMdesc := by lay_tac
  memoOut := by lay_tac
  mdescOut := by lay_tac
  flMemo := by
    intro r F hF
    rcases hF with rfl | rfl | rfl | rfl <;> lay_tac
  dirMemo := by lay_tac
  mdescMemo := by lay_tac
  memoDis := by
    intro r r' c hne h1 h2
    have hne' : rIdx r % 38 ≠ rIdx r' % 38 := by
      rw [Nat.mod_eq_of_lt (rIdx_lt r), Nat.mod_eq_of_lt (rIdx_lt r')]; exact fun h => hne (rIdx_inj h)
    simp only [ctxOf, inR, geoAt, bandO, gN, gB, gCap, gKcap, base, M0, T0, TW] at h1 h2
    have := rIdx_lt r; have := rIdx_lt r'
    simp (disch := omega) only [toNat_addr] at h1 h2
    omega
  heapOut := by lay_tac
  kbHeap := by lay_tac
  heapMemo := by lay_tac
  flHeap := by
    intro i F hi hF
    rcases hF with rfl | rfl | rfl | rfl <;> lay_tac
  dirHeap := by lay_tac
  mdescHeap := by lay_tac
  heapLay := by lay_tac
  heapHigh := by lay_tac
  sepLam := sepK_layout _ _ (by decide) (by decide)
  b0Lam := rfl
  b1Lam := rfl
  sepFor := sepK_layout _ _ (by decide) (by decide)
  b0For := rfl
  b1For := rfl
  sepLet := sepK_layout _ _ (by decide) (by decide)
  b0Let := rfl
  b1Let := rfl
  sepBVar := sepK_layout _ _ (by decide) (by decide)
  b0BVar := rfl
  b1BVar := rfl
  sepProj := sepK_layout _ _ (by decide) (by decide)
  b0Proj := rfl
  b1Proj := rfl
  sepLZ := sepK_layout _ _ (by decide) (by decide)
  b0LZ := rfl
  b1LZ := rfl
  sepLS := sepK_layout _ _ (by decide) (by decide)
  b0LS := rfl
  b1LS := rfl
  sepLM := sepK_layout _ _ (by decide) (by decide)
  b0LM := rfl
  b1LM := rfl
  sepLI := sepK_layout _ _ (by decide) (by decide)
  b0LI := rfl
  b1LI := rfl
  sepLP := sepK_layout _ _ (by decide) (by decide)
  b0LP := rfl
  b1LP := rfl
  sepLs := sepK_layout _ _ (by decide) (by decide)
  b0Ls := rfl
  b1Ls := rfl
  sepSort := sepK_layout _ _ (by decide) (by decide)
  b0Sort := rfl
  b1Sort := rfl
  sepConst := sepK_layout _ _ (by decide) (by decide)
  b0Const := rfl
  b1Const := rfl
  sepFVar := sepK_layout _ _ (by decide) (by decide)
  b0FVar := rfl
  b1FVar := rfl
  sepLit := sepK_layout _ _ (by decide) (by decide)
  b0Lit := rfl
  b1Lit := rfl
  eoSide := by intro k; cases k <;> (simp only [ctxOf, rIdx, cIdx]; bv_omega)
  eoNe := by simp only [ctxOf]; decide
  envOut := by lay_tac
  kbEnv := by lay_tac
  envMemo := by lay_tac
  flEnv := by
    intro i F hi hF
    rcases hF with rfl | rfl | rfl | rfl <;> lay_tac
  dirEnv := by lay_tac
  mdescEnv := by lay_tac
  heapEnv := by lay_tac
  envRel := henv
  pinsRel := hpins
  heapCap := by lay_tac
  envLay := by lay_tac

/-- **The frontend's layout facts hold for the concrete layout.** -/
theorem frontOK_ctxOf (code H saved St fe EH envM tblM pins PO) :
    ConPanqueque.Front.FrontOK (ctxOf code H saved St fe EH envM tblM pins PO) where
  sepNS := sepK_layout _ _ (by decide) (by decide)
  b0NS := rfl
  b1NS := rfl
  sepNN := sepK_layout _ _ (by decide) (by decide)
  b0NN := rfl
  b1NN := rfl

/-- **The scratch tier's layout facts hold for the concrete layout.** -/
theorem scrLay_ctxOf (code H saved St fe EH envM tblM pins PO) :
    ConPanqueque.T.Decl.ScrLay (ctxOf code H saved St fe EH envM tblM pins PO) where
  sep := fun k hk => sepK_layout 0 k (by omega) hk
  fld := by
    intro F k tier m hF hk ht hm
    rcases hF with rfl | rfl | rfl | rfl <;> lay_tac
  flm := by
    intro F r m hF hm
    have hr := Nat.mod_lt (rIdx r) (show 38 > 0 by decide)
    rcases hF with rfl | rfl | rfl | rfl <;> lay_tac

end ConPanqueque.Code
