import ConPanqueque.Lift.Checker.Mach
import ConPanqueque.Lift.Checker.RegionTabs
import ConPanqueque.Lift.Checker.StoreInit

/-!
# `region_reset`

Between two records of the input the values, the frames and every memo about them are dropped.
`region_reset_wp`: afterwards all their tables are empty, the counters are at their first values,
the keys of the direct-mapped caches are zero, and nothing else has changed.
`bg_trim` is a parameter (`BgSpec`).
-/

namespace ConPanqueque.Lift.Region
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Checker ConPanqueque.Lift.Memo ConPanqueque.Lift.T64

variable {σ : Type}

/-! ### Where things lie (the order of the `tab_new` calls of the start) -/

def tLINST : Tb := ⟨68719481024, 167503724544, 26⟩
def tLSINST : Tb := ⟨68719481088, 169651208192, 26⟩
def tTYI : Tb := ⟨68719483904, 196765286400, 28⟩
def tPOS : Tb := ⟨68719481472, 205355220992, 27⟩
def tNEG : Tb := ⟨68719481536, 209650188288, 27⟩
def tGUARD : Tb := ⟨68719481600, 213945155584, 24⟩
def tCHKM : Tb := ⟨68719481664, 214482026496, 26⟩
def tPX : Tb := ⟨68719481728, 216629510144, 26⟩
def tTYO : Tb := ⟨68719481792, 218776993792, 26⟩
def tFAR : Tb := ⟨68719481856, 220924477440, 25⟩
def tSUB : Tb := ⟨68719481920, 221998219264, 26⟩

/-- The tables that are emptied for every region. -/
def regTabs : List Tb := [tSUB, tFAR, tTYO, tPX, tCHKM, tGUARD, tNEG, tPOS, tTYI]
/-- With the two level memos, which outlive a region while they are small. -/
def allTabs : List Tb := tLINST :: tLSINST :: regTabs

def aVT : W := 68719481216
def aFT : W := 68719481280
def aEV : W := 68719481344
def pVT : W := 181732900864
def pFT : W := 183880384512
def pEV : W := 186027868160

def LCB : W := 148176371712
def FRCB : W := 148178468864

/-- The mapped memory that `region_reset` uses. -/
structure Dom (C : Ctx) : Prop where
  glob : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68720002048 → C.dom a = true
  rows : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 31 ≤ a.toNat → a.toNat < 2 ^ 33 → C.dom a = true
  tyf : ∀ a : W, a.toNat % 8 = 0 → 312995741696 + 2 ^ 29 ≤ a.toNat → a.toNat < 312995741696 + 2 ^ 30 →
    C.dom a = true
  misc : ∀ a : W, a.toNat % 8 = 0 → 148176371712 ≤ a.toNat → a.toNat < 273804165120 → C.dom a = true

theorem allTabs_group {C : Ctx} (hC : Dom C) : Group C allTabs := by
  have hb : ∀ t ∈ allTabs, t.cap ≤ 28 ∧ t.p.toNat % 8 = 0 ∧ 148176371712 ≤ t.p.toNat ∧
      t.p.toNat + 32 * 2 ^ t.cap ≤ 273804165120 ∧ t.d.toNat % 8 = 0 ∧ 68719476736 ≤ t.d.toNat ∧
      t.d.toNat + 64 ≤ 68719484928 := by decide
  have hs : ∀ t ∈ allTabs, ∀ u ∈ allTabs, t = u ∨
      ((t.d.toNat + 64 ≤ u.d.toNat ∨ u.d.toNat + 64 ≤ t.d.toNat) ∧
        (t.p.toNat + 32 * 2 ^ t.cap ≤ u.p.toNat ∨ u.p.toNat + 32 * 2 ^ u.cap ≤ t.p.toNat)) := by decide
  refine ⟨fun t ht => ?_, fun t ht u hu => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb t ht
    exact ⟨h1, h2, by omega, fun a a1 a2 a3 => hC.misc a a1 (by omega) (by omega), h5, by omega,
      fun a a1 a2 a3 => hC.glob a a1 (by omega) (by omega), by unfold Apart; omega⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb t ht
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hb u hu
    rcases hs t ht u hu with h | ⟨h, h'⟩
    · exact .inl h
    · refine .inr fun a ha hc => ?_
      simp only [Tb.own, T64.Own] at ha hc
      omega

/-- The words of the tables, as ranges. -/
theorem allTabs_own {a : W} (h : OwnL allTabs a) :
    (68719481024 ≤ a.toNat ∧ a.toNat < 68719481152) ∨ (68719481472 ≤ a.toNat ∧ a.toNat < 68719481984) ∨
    (68719483904 ≤ a.toNat ∧ a.toNat < 68719483968) ∨ (167503724544 ≤ a.toNat ∧ a.toNat < 171798691840) ∨
    (196765286400 ≤ a.toNat ∧ a.toNat < 224145702912) := by
  obtain ⟨t, ht, h⟩ := h
  have hb : ∀ t ∈ allTabs, ((68719481024 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719481152) ∨
      (68719481472 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719481984) ∨
      (68719483904 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719483968)) ∧
      ((167503724544 ≤ t.p.toNat ∧ t.p.toNat + 32 * 2 ^ t.cap ≤ 171798691840) ∨
      (196765286400 ≤ t.p.toNat ∧ t.p.toNat + 32 * 2 ^ t.cap ≤ 224145702912)) := by decide
  have := hb t ht
  simp only [Tb.own, T64.Own] at h
  omega

/-! ### The second cache: every second slot -/

/-- The clearing loop of a cache with rows of 32 bytes, 128 bytes a round. -/
theorem wp_clear32 {C : Ctx} {s : St σ} {b : W} {N : Nat} {cond : List W → St σ → Option W}
    {body : List W → PM σ SR} (loc : W → List W) {X : MlS → W → St σ → Prop} {Q : SR → St σ → Prop}
    (hcond : ∀ p s, cond (loc p) s = some (if p < s16 b (8 * N) then 1 else 0))
    (hbody : ∀ p, body (loc p) = PM.upd (fun m => st64 C m p 0) (PM.upd (fun m => st64 C m (p + 32) 0)
      (PM.upd (fun m => st64 C m (p + 64) 0) (PM.upd (fun m => st64 C m (p + 96) 0)
        (PM.pure (SR.norm (loc (p + 128))))))))
    (hfit : b.toNat + 16 * (8 * N) < 2 ^ 64)
    (hdom : ∀ j, j < 8 * N → C.dom (s16 b j) = true)
    (hQ : ∀ (m : W → W) c, (∀ j, j < 4 * N → m (s16 b (2 * j)) = 0) →
      (∀ a : W, (∀ j, j < 4 * N → a ≠ s16 b (2 * j)) → m a = s.mem a) →
      Q (SR.norm (loc (s16 b (8 * N)))) ⟨m, c, s.ffi⟩) :
    wp (PM.while cond body (loc b)) Q X s := by
  refine wp_while (fun vs s' => ∃ i, i ≤ N ∧ vs = loc (s16 b (8 * i)) ∧ s'.ffi = s.ffi ∧
    (∀ j, j < 4 * i → s'.mem (s16 b (2 * j)) = 0) ∧
    ∀ a : W, (∀ j, j < 4 * N → a ≠ s16 b (2 * j)) → s'.mem a = s.mem a) ?_
    ⟨0, Nat.zero_le _, by rw [Nat.mul_zero, s16_zero], rfl, fun j hj => by omega, fun _ _ => rfl⟩
  rintro vs ⟨m, c, f⟩ ⟨i, hi, rfl, hfi, hz, ho⟩
  obtain rfl : f = s.ffi := hfi
  have si := s16_toNat (b := b) (j := 8 * i) hfit (by omega)
  have sN := s16_toNat (b := b) (j := 8 * N) hfit (Nat.le_refl _)
  refine ⟨_, hcond _ _, fun h0 => ?_, fun h1 => ?_⟩
  · have : ¬ s16 b (8 * i) < s16 b (8 * N) := b2w.mp h0
    rw [BitVec.lt_def, si, sN] at this
    obtain rfl : i = N := by omega
    exact hQ m c hz ho
  · have : s16 b (8 * i) < s16 b (8 * N) := Decidable.byContradiction fun hn => h1 (b2w.mpr hn)
    rw [BitVec.lt_def, si, sN] at this
    have nx : ∀ j k : Nat, s16 b j + BitVec.ofNat 64 (16 * k) = s16 b (j + k) := fun j k => by
      apply BitVec.eq_of_toNat_eq
      simp only [s16, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have a1 : s16 b (8 * i) + 32 = s16 b (2 * (4 * i + 1)) := (nx _ 2).trans (by congr 1; omega)
    have a2 : s16 b (8 * i) + 64 = s16 b (2 * (4 * i + 2)) := (nx _ 4).trans (by congr 1; omega)
    have a3 : s16 b (8 * i) + 96 = s16 b (2 * (4 * i + 3)) := (nx _ 6).trans (by congr 1; omega)
    have a4 : s16 b (8 * i) + 128 = s16 b (8 * (i + 1)) := (nx _ 8).trans (by congr 1)
    have a0 : s16 b (8 * i) = s16 b (2 * (4 * i)) := by congr 1; omega
    rw [hbody, a1, a2, a3, a4, a0]
    refine wp_st64 (hdom _ (by omega)) (wp_st64 (hdom _ (by omega)) (wp_st64 (hdom _ (by omega))
      (wp_st64 (hdom _ (by omega)) (wp_pure ⟨i + 1, by omega, rfl, rfl, fun j hj => ?_, fun a ha => ?_⟩))))
    · show upd1 (upd1 (upd1 (upd1 m _ 0) _ 0) _ 0) _ 0 (s16 b (2 * j)) = 0
      simp only [upd1]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · rfl
      rename_i e1 e2 e3 e4
      refine hz j (Decidable.byContradiction fun hc => ?_)
      rcases (by omega : j = 4 * i ∨ j = 4 * i + 1 ∨ j = 4 * i + 2 ∨ j = 4 * i + 3) with r | r | r | r <;>
        subst r <;> contradiction
    · show upd1 (upd1 (upd1 (upd1 m _ 0) _ 0) _ 0) _ 0 a = s.mem a
      rw [upd1_ne _ _ (ha _ (by omega)), upd1_ne _ _ (ha _ (by omega)), upd1_ne _ _ (ha _ (by omega)),
        upd1_ne _ _ (ha _ (by omega))]
      exact ho a ha

/-! ### The specification -/

def isCtr (a : W) : Prop :=
  a.toNat = 68719477768 ∨ a.toNat = 68719477776 ∨ a.toNat = 68719477784 ∨ a.toNat = 68719477792 ∨
  a.toNat = 68719477832 ∨ a.toNat = 68719477840 ∨ a.toNat = 68719477848 ∨ a.toNat = 68719477880 ∨
  a.toNat = 68719477888 ∨ a.toNat = 68719477920 ∨ a.toNat = 68719477928 ∨ a.toNat = 68719477896

/-- The region generation. -/
def EP : W := 68719477936

def isRow (a : W) : Prop :=
  (2 ^ 31 ≤ a.toNat ∧ a.toNat < 2 ^ 33) ∨
    (312995741696 + 2 ^ 29 ≤ a.toNat ∧ a.toNat < 312995741696 + 2 ^ 30)

def isCache (a : W) : Prop :=
  (148176371712 ≤ a.toNat ∧ a.toNat < 148176371712 + 2 ^ 17) ∨
    (148178468864 ≤ a.toNat ∧ a.toNat < 148178468864 + 2 ^ 17)

/-- The words of the region's stores and tables. -/
def RegOwn0 (a : W) : Prop :=
  isCtr a ∨ a = EP ∨ isRow a ∨ isCache a ∨ Own4 aVT pVT 28 a ∨ Own4 aFT pFT 28 a ∨ Own4 aEV pEV 28 a ∨ OwnL allTabs a

/-- The next free index of the head machine's objects. -/
def MP : W := 68719479296

/-- The words `region_reset` itself may write. -/
def RegOwn (a : W) : Prop := RegOwn0 a ∨ a = MP

/-- What is used of `bg_trim`: it keeps an invariant `BI` of the words `BO`, which are its own. -/
structure BgSpec (σ : Type) (C : Ctx) (BI : (W → W) → Prop) (BO : W → Prop) : Prop where
  apart : ∀ a, BO a → ¬ RegOwn a
  frame : ∀ m m' : W → W, (∀ a, BO a → m' a = m a) → BI m → BI m'
  run : ∀ (X : MlS → W → St σ → Prop) (s : St σ), (∀ s', X (nm [69, 114, 114]) 11 s') →
    DropOk s.ffi relName → BI s.mem →
    wp (Nm.l_bg_trim C) (fun _ s' => SameF s.ffi s'.ffi ∧ BI s'.mem ∧ ∀ a, ¬ BO a → s'.mem a = s.mem a) X s

/-- The caches of a new region. -/
structure Cach (m : W → W) : Prop where
  lc : ∀ j, j < 2 ^ 13 → m (s16 LCB j) = 0
  frc : ∀ j, j < 2 ^ 12 → m (s16 FRCB (2 * j)) = 0

/-- Before: the tables hold anything. -/
structure Pre (C : Ctx) (m : W → W) (nv nf ne : Nat) : Prop where
  vt : Tab4 C m aVT pVT 28 nv
  ft : Tab4 C m aFT pFT 28 nf
  ev : Tab4 C m aEV pEV 28 ne
  tabs : Held C m allTabs []
  vn0 : 2 ^ 27 ≤ (m 68719477768).toNat
  vn1 : (m 68719477768).toNat ≤ 2 ^ 28
  /-- before the first region the caches are clear -/
  first : m EP = 0 → Cach m

/-- The counters of a new region. -/
structure Ctr (m0 m : W → W) : Prop where
  vn : m 68719477768 = 134217729
  spp : m 68719477776 = 268435457
  fwp : m 68719477784 = 2147483649
  fcn : m 68719477792 = 1
  pdn : m 68719477832 = 1
  lsrn : m 68719477840 = 1
  lspn : m 68719477848 = 0
  lsqn : m 68719477920 = 0
  sipn : m 68719477928 = 0
  subg : m 68719477896 = 0
  epoch : m EP = m0 EP + 4294967296
  epoch_lt : m0 EP + 4294967296 < 9223372032559808512

theorem Ctr.frame {m0 m m' : W → W} (h : Ctr m0 m) (e : ∀ a, isCtr a ∨ a = EP → m' a = m a) : Ctr m0 m' := by
  have q : ∀ a, isCtr a → m' a = m a := fun a ha => e a (.inl ha)
  constructor
  case epoch => exact (e _ (.inr rfl)).trans h.epoch
  case epoch_lt => exact h.epoch_lt
  · exact (q _ (by unfold isCtr; decide)).trans h.vn
  · exact (q _ (by unfold isCtr; decide)).trans h.spp
  · exact (q _ (by unfold isCtr; decide)).trans h.fwp
  · exact (q _ (by unfold isCtr; decide)).trans h.fcn
  · exact (q _ (by unfold isCtr; decide)).trans h.pdn
  · exact (q _ (by unfold isCtr; decide)).trans h.lsrn
  · exact (q _ (by unfold isCtr; decide)).trans h.lspn
  · exact (q _ (by unfold isCtr; decide)).trans h.lsqn
  · exact (q _ (by unfold isCtr; decide)).trans h.sipn
  · exact (q _ (by unfold isCtr; decide)).trans h.subg

theorem lcb_toNat {j : Nat} (hj : j ≤ 2 ^ 13) : (s16 LCB j).toNat = 148176371712 + 16 * j :=
  s16_toNat (n := 2 ^ 13) (by decide) hj
theorem frcb_toNat {j : Nat} (hj : j ≤ 2 ^ 13) : (s16 FRCB j).toNat = 148178468864 + 16 * j :=
  s16_toNat (n := 2 ^ 13) (by decide) hj

theorem Cach.frame {m m' : W → W} (h : Cach m) (e : ∀ a, isCache a → m' a = m a) : Cach m' :=
  ⟨fun j hj => (e _ (by have := lcb_toNat (j := j) (by omega); unfold isCache; omega)).trans (h.lc j hj),
   fun j hj => (e _ (by have := frcb_toNat (j := 2 * j) (by omega); unfold isCache; omega)).trans (h.frc j hj)⟩

/-- The ten writes to the counters, and the new generation. -/
def ctrMem (m : W → W) : W → W :=
  upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 m 68719477768 (134217728 + 1)) 68719477776 (268435456 + 1))
    68719477784 (2147483648 + 1)) 68719477792 1) 68719477832 1) 68719477840 1) 68719477848 0) 68719477920 0)
    68719477928 0) 68719477896 0

theorem ctrMem_eq (m : W → W) : ctrMem m =
    upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 (upd1 m 68719477768 (134217728 + 1)) 68719477776 (268435456 + 1))
    68719477784 (2147483648 + 1)) 68719477792 1) 68719477832 1) 68719477840 1) 68719477848 0) 68719477920 0)
    68719477928 0) 68719477896 0 := rfl

theorem ctrMem_out {m : W → W} {a : W} (ha : ¬ isCtr a) : ctrMem m a = m a := by
  unfold ctrMem
  iterate 10 rw [upd1_ne _ _ (fun e => ha (by subst e; unfold isCtr; decide))]

theorem ctrMem_ctr {m0 m : W → W} (h1 : m0 EP + 4294967296 < 9223372032559808512) :
    Ctr m0 (upd1 (ctrMem m) EP (m0 EP + 4294967296)) := by
  constructor
  case epoch => exact upd1_self _ _ _
  case epoch_lt => exact h1
  all_goals
    refine (upd1_ne _ _ (by decide)).trans ?_
    unfold ctrMem
    repeat first | exact upd1_self _ _ _ | refine (upd1_ne _ _ (by decide)).trans ?_

/-- After: a new region. -/
structure Post0 (C : Ctx) (m0 m : W → W) : Prop where
  vt : Tab4 C m aVT pVT 28 0
  ft : Tab4 C m aFT pFT 28 0
  ev : Tab4 C m aEV pEV 28 0
  tabs : Held C m allTabs regTabs
  ctr : Ctr m0 m
  cach : Cach m
  /-- the memos of the levels are as they were, or empty -/
  old : Kept0 C [tLINST, tLSINST] m0 m

/-- After: a new region, and no object of the head machine. -/
structure Post (C : Ctx) (m0 m : W → W) : Prop extends Post0 C m0 m where
  mp : m MP = 1073741824

def statName : MlS := nm [115, 116, 97, 116]

theorem own4_lt {a : W} : (Own4 aVT pVT 28 a → (68719481216 ≤ a.toNat ∧ a.toNat < 68719481280) ∨
      (181732900864 ≤ a.toNat ∧ a.toNat < 183880384512)) ∧
    (Own4 aFT pFT 28 a → (68719481280 ≤ a.toNat ∧ a.toNat < 68719481344) ∨
      (183880384512 ≤ a.toNat ∧ a.toNat < 186027868160)) ∧
    (Own4 aEV pEV 28 a → (68719481344 ≤ a.toNat ∧ a.toNat < 68719481408) ∨
      (186027868160 ≤ a.toNat ∧ a.toNat < 188175351808)) := by
  have e1 : aVT.toNat = 68719481216 := rfl
  have e2 : aFT.toNat = 68719481280 := rfl
  have e3 : aEV.toNat = 68719481344 := rfl
  have e4 : pVT.toNat = 181732900864 := rfl
  have e5 : pFT.toNat = 183880384512 := rfl
  have e6 : pEV.toNat = 186027868160 := rfl
  unfold Own4
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Giving back rows of the value store. -/
theorem wp_rows {C : Ctx} {k : PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ}
    (hC : Dom C) (hf : RetOk s.ffi relName) {a l : W}
    (h1 : (2 ^ 31 ≤ a.toNat ∧ a.toNat + l.toNat ≤ 2 ^ 33) ∨
      (312995741696 + 2 ^ 29 ≤ a.toNat ∧ a.toNat + l.toNat ≤ 312995741696 + 2 ^ 30))
    (h : ∀ m' f', SameF s.ffi f' → (∀ c, ¬ isRow c → m' c = s.mem c) →
      wp k Q X { s with mem := m', ffi := f' }) : wp (PM.ffi C relName 0 0 a l k) Q X s := by
  refine wp_call_any hf (MapB.zero C 0) ⟨by omega, fun x x1 x2 => ?_⟩ fun m' f' hs ho =>
    h m' f' hs fun c hc => ho c fun x x1 x2 e => hc ?_
  · have := align8_toNat x
    rcases h1 with h1 | h1
    · exact hC.rows _ (by omega) (by omega) (by omega)
    · exact hC.tyf _ (by omega) (by omega) (by omega)
  · have := align8_toNat x
    rw [e] at this; unfold isRow; omega

attribute [irreducible] ctrMem

set_option maxHeartbeats 1000000 in
/-- **`region_reset`: every store and memo of the region is empty; nothing else changes.** -/
theorem region_reset_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {nv nf ne : Nat}
    {BI : (W → W) → Prop} {BO : W → Prop} (hC : Dom C) (hB : BgSpec σ C BI BO) (h : Pre C s.mem nv nf ne)
    (hb : BI s.mem) (hf : DropOk s.ffi relName) (hst : KeepOk s.ffi statName)
    (hX : ∀ s', X (nm [69, 114, 114]) 11 s') :
    wp (Nm.l_region_reset C) (fun _ s' => SameF s.ffi s'.ffi ∧ Post C s.mem s'.mem ∧ BI s'.mem ∧
      ∀ a, ¬ RegOwn a → ¬ BO a → s'.mem a = s.mem a) X s := by
  have hG := allTabs_group hC
  have rd : ∀ (m : W → W) (a : W), a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 →
      ld64 C m a = some (m a) := fun m a h1 h2 h3 => by rw [ld64, ite_eq_left (hC.glob a h1 h2 (by omega))]
  have D : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → C.dom a = true := fun a a1 a2 a3 => hC.glob a a1 a2 (by omega)
  have v0 := h.vn0; have v1 := h.vn1
  show wp (Nm.s_region_reset C).1 _ _ _
  dsimp only [Nm.s_region_reset]
  refine wp_st64 (D _ (by decide) (by decide) (by decide)) ?_
  have hBa : ∀ a, BO a → ¬ RegOwn0 a := fun a q q' => hB.apart a q (.inl q')
  have hMP : ∀ a : W, RegOwn0 a → a ≠ MP := fun a ha e => by
    subst e
    obtain ⟨q1, q2, q3⟩ := own4_lt (a := MP)
    have q4 := allTabs_own (a := MP)
    have e : MP.toNat = 68719479296 := rfl
    rcases ha with h | h | h | h | h | h | h | h
    · unfold isCtr at h; omega
    · exact absurd h (by decide)
    · unfold isRow at h; omega
    · unfold isCache at h; omega
    · have := q1 h; omega
    · have := q2 h; omega
    · have := q3 h; omega
    · have := q4 h; omega
  generalize hs1 : (⟨upd1 s.mem 68719479296 1073741824, s.clock, s.ffi⟩ : St σ) = s1
  have e1 : s1.mem MP = 1073741824 := by subst hs1; exact upd1_self s.mem MP _
  have e2 : ∀ a, a ≠ MP → s1.mem a = s.mem a := fun a ha => by subst hs1; exact upd1_ne _ _ ha
  have e3 : s1.ffi = s.ffi := by subst hs1; rfl
  have e4 : ∀ a, RegOwn0 a → s1.mem a = s.mem a := fun a ha => e2 a (hMP a ha)
  have tE : ∀ a, OwnL allTabs a → s1.mem a = s.mem a := fun a ha => e4 a (.inr (.inr (.inr (.inr (.inr (.inr (.inr ha)))))))
  have h1 : Pre C s1.mem nv nf ne := {
    vt := h.vt.frame fun a ha => e4 a (.inr (.inr (.inr (.inr (.inl ha)))))
    ft := h.ft.frame fun a ha => e4 a (.inr (.inr (.inr (.inr (.inr (.inl ha))))))
    ev := h.ev.frame fun a ha => e4 a (.inr (.inr (.inr (.inr (.inr (.inr (.inl ha)))))))
    tabs := h.tabs.frame hG tE
    vn0 := by rw [e2 _ (by decide)]; exact h.vn0
    vn1 := by rw [e2 _ (by decide)]; exact h.vn1
    first := fun q => (h.first (by rw [← e2 EP (by decide)]; exact q)).frame fun a ha => e4 a (.inr (.inr (.inr (.inl ha)))) }
  have hb1 : BI s1.mem := hB.frame _ _ (fun a ha => e2 a fun e => hB.apart a ha (.inr e)) hb
  have hEP : s1.mem EP = s.mem EP := e2 _ (by decide)
  have hold : Kept0 C [tLINST, tLSINST] s.mem s1.mem := (Kept0.of_eq hG tE).sub (by decide)
  clear hs1
  suffices H : wp _ (fun _ s' => SameF s1.ffi s'.ffi ∧ Post0 C s1.mem s'.mem ∧ BI s'.mem ∧ ∀ a, ¬ RegOwn0 a → ¬ BO a → s'.mem a = s1.mem a) X s1 by
    refine H.imp ?_ fun _ _ _ q => q
    rintro _ s' ⟨r1, r2, r3, r4⟩
    refine ⟨e3 ▸ r1, ⟨⟨r2.vt, r2.ft, r2.ev, r2.tabs, ?_, r2.cach, hold.trans r2.old⟩, ?_⟩, r3, fun a a1 a2 => ?_⟩
    · exact { r2.ctr with epoch := by rw [← hEP]; exact r2.ctr.epoch, epoch_lt := by rw [← hEP]; exact r2.ctr.epoch_lt }
    · exact (r4 MP (fun q => hMP _ q rfl) fun q => hB.apart _ q (.inr rfl)).trans e1
    · exact (r4 a (fun q => a1 (.inl q)) a2).trans (e2 a fun q => a1 (.inr q))
  have hf : DropOk s1.ffi relName := by rw [e3]; exact hf
  have hst : KeepOk s1.ffi statName := by rw [e3]; exact hst
  clear hold hEP tE e4 e3 e2 e1 hMP h hb
  have h := h1
  have hb := hb1
  clear h1 hb1
  clear v0 v1
  generalize s1 = s at *
  have v0 := h.vn0; have v1 := h.vn1
  refine wp_ev (rd _ _ (by decide) (by decide) (by decide)) ?_
  generalize hvn : s.mem 68719477768 = vn at v0 v1 ⊢
  refine wp_retS (wp_seqM (fun vs s' => vs = [vn] ∧ SameF s.ffi s'.ffi ∧ s'.mem = s.mem) ?_ ?_)
  · refine wp_call_keep hst ⟨by decide, fun x x1 x2 => ?_⟩ ⟨by decide, fun x x1 x2 => ?_⟩ fun f' hf' =>
      wp_pure ⟨rfl, hf', rfl⟩
    · have := align8_toNat x
      have e : (68719476736 : W).toNat = 68719476736 := rfl
      have e2 : (200 : W).toNat = 200 := rfl
      exact D _ (by omega) (by omega) (by omega)
    · have := align8_toNat x
      have e : (68719476736 : W).toNat = 68719476736 := rfl
      have e2 : (8 : W).toNat = 8 := rfl
      exact D _ (by omega) (by omega) (by omega)
  rintro _ ⟨m1, c1, f1⟩ ⟨rfl, hf1, rfl⟩
  -- the two maxima
  refine wp_ev (rd _ _ (by decide) (by decide) (by decide)) ?_
  refine wp_seqM (fun vs s' => vs = [vn] ∧ SameF s.ffi s'.ffi ∧ ∀ a, ¬ isCtr a → s'.mem a = s.mem a) ?_ ?_
  · refine wp_ite (fun _ => wp_st64 (D _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, hf1, fun a ha => ?_⟩))
      fun _ => wp_pure ⟨rfl, hf1, fun _ _ => rfl⟩
    exact upd1_ne _ _ fun e => ha (by subst e; unfold isCtr; decide)
  rintro _ ⟨m2, c2, f2⟩ ⟨rfl, hf2, o2⟩
  refine wp_ev (rd _ _ (by decide) (by decide) (by decide)) (wp_ev (rd _ _ (by decide) (by decide) (by decide)) ?_)
  refine wp_seqM (fun vs s' => vs = [vn] ∧ SameF s.ffi s'.ffi ∧ ∀ a, ¬ isCtr a → s'.mem a = s.mem a) ?_ ?_
  · refine wp_ite (fun _ => wp_ev (rd _ _ (by decide) (by decide) (by decide))
      (wp_st64 (D _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, hf2, fun a ha => ?_⟩)))
      fun _ => wp_pure ⟨rfl, hf2, o2⟩
    exact (upd1_ne _ _ fun e => ha (by subst e; unfold isCtr; decide)).trans (o2 a ha)
  rintro _ ⟨m3, c3, f3⟩ ⟨rfl, hf3, o3⟩
  -- the rows given back
  refine wp_seqM (fun vs s' => vs = [vn] ∧ SameF s.ffi s'.ffi ∧
    ∀ a, ¬ isCtr a → ¬ isRow a → s'.mem a = s.mem a) ?_ ?_
  · refine wp_ite (fun hn => ?_) fun _ => wp_pure ⟨rfl, hf3, fun a ha _ => o3 a ha⟩
    have hn : (2129920 : W) ≤ vn - 134217728 := hn
    have k0 : (134217728 : W).toNat = 134217728 := rfl
    have k1 : ((134217728 : W) + 2097152).toNat = 136314880 := rfl
    have hn' : 134217728 + 2129920 ≤ vn.toNat := by
      rw [BitVec.le_def, BitVec.toNat_sub, k0, show (2129920 : W).toNat = 2129920 from rfl] at hn; omega
    have hl : (vn - (134217728 + 2097152)).toNat = vn.toNat - 136314880 := by
      rw [BitVec.toNat_sub, k1]; omega
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have sh : ∀ (x : W) (k : Nat), x.toNat * 2 ^ k < 2 ^ 64 → (x <<< k).toNat = x.toNat * 2 ^ k := fun x k hx => by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx]
    have s5 := sh _ 5 (by rw [hl]; omega)
    have s4 := sh _ 4 (by rw [hl]; omega)
    have s2 := sh _ 2 (by rw [hl]; omega)
    have t5 : (((134217728 : W) + 2097152) <<< (5 : Nat)).toNat = 4362076160 := rfl
    have t4 : (((134217728 : W) + 2097152) <<< (4 : Nat)).toNat = 2181038080 := rfl
    have hr : ∀ {f'}, SameF s.ffi f' → RetOk f' relName := fun hs => (hf.hint.ret).same hs
    refine wp_popS (wp_seqS ?_)
    refine wp_rows (s := ⟨m3, c3, f3⟩) hC (hr hf3) (.inl (by omega)) fun m4 f4 g4 q4 => wp_pure (wp_seqS ?_)
    have g4 := hf3.trans g4
    refine wp_rows (s := ⟨m4, c3, f4⟩) hC (hr g4) (.inl (by
      simp only [List.getD_cons_zero, List.getD_cons_succ]; omega)) fun m5 f5 g5 q5 => wp_pure ?_
    have g5 := g4.trans g5
    refine wp_rows (s := ⟨m5, c3, f5⟩) hC (hr g5) (.inr ⟨(by decide : 312995741696 + 2 ^ 29 ≤ (313541001216 : Nat)), by
      show (313541001216 : Nat) + _ ≤ _
      simp only [List.getD_cons_zero, List.getD_cons_succ]; omega⟩) fun m6 f6 g6 q6 => wp_pure ⟨rfl, g5.trans g6,
        fun a a1 a2 => (q6 a a2).trans ((q5 a a2).trans ((q4 a a2).trans (o3 a a1)))⟩
  rintro _ ⟨m4, c4, f4⟩ ⟨rfl, hf4, o4⟩
  -- the counters
  iterate 10 refine wp_st64 (D _ (by decide) (by decide) (by decide)) ?_
  generalize hM : upd1 (upd1 _ _ _) _ _ = M
  have hM : ctrMem m4 = M := (ctrMem_eq m4).trans hM
  subst hM
  have eE : ctrMem m4 68719477936 = s.mem EP :=
    (ctrMem_out (by unfold isCtr; decide)).trans (o4 _ (by unfold isCtr; decide) (by unfold isRow; decide))
  have hro : ld64 C (ctrMem m4) 68719477936 = some (s.mem EP) :=
    (rd _ _ (by decide) (by decide) (by decide)).trans (congrArg some eE)
  refine wp_ev (a := s.mem EP) hro ?_
  -- the sum gets a name: otherwise Lean evaluates the comparison, successor by successor
  generalize hz : s.mem EP + 4294967296 = z
  refine wp_ite (fun _ => wp_throw (hX _)) fun hlt => ?_
  subst hz
  refine wp_st64 (D _ (by decide) (by decide) (by decide)) ?_
  have hct := ctrMem_ctr (m0 := s.mem) (m := m4) (BitVec.not_le.mp hlt)
  have o5 : ∀ a, ¬ isCtr a → a ≠ EP → ¬ isRow a →
      upd1 (ctrMem m4) EP (s.mem EP + 4294967296) a = s.mem a := fun a a1 a2 a3 =>
    (upd1_ne _ _ a2).trans ((ctrMem_out a1).trans (o4 a a1 a3))
  change wp _ _ _ (⟨upd1 (ctrMem m4) EP (s.mem EP + 4294967296), c4, f4⟩ : St σ)
  generalize upd1 (ctrMem m4) EP (s.mem EP + 4294967296) = m5 at hct o5 ⊢
  -- the first cache
  have e1 : (148176371712 : W) + (16 : W) <<< (13 : Nat) = s16 LCB (4 * 2 ^ 11) := by decide
  have e2 : (148178468864 : W) + (32 : W) <<< (12 : Nat) = s16 FRCB (8 * 2 ^ 10) := by decide
  have hz0 : m5 EP = 4294967296 → s.mem EP = 0 := fun e => by
    have h1 : s.mem EP + 4294967296 - 4294967296 = 4294967296 - 4294967296 := congrArg (· - (4294967296 : W)) (hct.epoch.symm.trans e)
    rw [BitVec.add_sub_cancel, BitVec.sub_self] at h1; exact h1
  have hro5 : ld64 C m5 68719477936 = some (m5 EP) := rd _ _ (by decide) (by decide) (by decide)
  generalize m5 EP = z at hz0 hro5
  refine wp_ev (a := z) hro5 ?_
  refine wp_seqM (fun vs s' => vs = [vn] ∧ s'.ffi = f4 ∧ Cach s'.mem ∧
    ∀ a, ¬ isCache a → s'.mem a = m5 a) (wp_ite (fun _ => ?_) fun hc => wp_pure ⟨rfl, rfl, ?_, fun _ _ => rfl⟩) ?_
  · refine wp_seqM (fun vs s' => vs = [vn] ∧ s'.ffi = f4 ∧ (∀ j, j < 2 ^ 13 → s'.mem (s16 LCB j) = 0) ∧
      ∀ a, ¬ (148176371712 ≤ a.toNat ∧ a.toNat < 148176371712 + 2 ^ 17) → s'.mem a = m5 a) ?_ ?_
    · rw [e1]
      refine wp_popS (wp_clear4 (b := LCB) (N := 2 ^ 11) (fun q => [s16 LCB (4 * 2 ^ 11), q, vn]) (fun _ _ => rfl)
        (fun _ => rfl) (by decide) (fun j hj => ?_) fun m c hz ho => ⟨rfl, rfl, hz, fun a ha => ho a fun j hj e => ha ?_⟩)
      · have := lcb_toNat (j := j) (by omega)
        exact hC.misc _ (by omega) (by omega) (by omega)
      · have := lcb_toNat (j := j) (by omega)
        rw [e]; omega
    rintro _ ⟨m6, c6, f6⟩ ⟨rfl, hf6, z6, o6⟩
    obtain rfl : f6 = f4 := hf6
    -- the second cache
    rw [e2]
    refine wp_popS (wp_clear32 (b := FRCB) (N := 2 ^ 10) (fun q => [s16 FRCB (8 * 2 ^ 10), q, vn]) (fun _ _ => rfl)
      (fun _ => rfl) (by decide) (fun j hj => ?_) fun m c hz ho => ⟨rfl, rfl, ⟨fun j hj => ?_, hz⟩, fun a ha => ?_⟩)
    · have := frcb_toNat (j := j) (by omega)
      exact hC.misc _ (by omega) (by omega) (by omega)
    · have k1 := lcb_toNat (j := j) (by omega)
      refine (ho _ fun i hi e => ?_).trans (z6 j hj)
      have k2 := frcb_toNat (j := 2 * i) (by omega)
      rw [e] at k1; omega
    · refine (ho a fun i hi e => ha ?_).trans (o6 a fun hc => ha (.inl hc))
      have k2 := frcb_toNat (j := 2 * i) (by omega)
      unfold isCache; rw [e]; omega
  · refine (h.first ?_).frame fun a ha => o5 a (by unfold isCtr; unfold isCache at ha; omega) (fun e => by rw [e] at ha; exact absurd ha (by unfold isCache; decide)) (by unfold isRow; unfold isCache at ha; omega)
    exact hz0 (Classical.not_not.mp hc)
  rintro _ ⟨m7, c7, f7⟩ ⟨rfl, hf7, hca, o7⟩
  obtain rfl : f7 = f4 := hf7
  -- the numbers
  have notB : ∀ a, BO a → ¬ isCtr a ∧ a ≠ EP ∧ ¬ isRow a ∧ ¬ isCache a := fun a ha => by
    have := hBa a ha
    simp only [RegOwn0, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  have hb7 : BI m7 := hB.frame _ _ (fun a ha => by
    obtain ⟨n1, n2, n3, n4⟩ := notB a ha
    exact (o7 a n4).trans (o5 a n1 n2 n3)) hb
  refine seq_call ((hB.run X (St.dec ⟨m7, c7, f7⟩) hX (hf.same hf4) hb7).imp ?_ fun _ _ _ x => x)
  rintro _ ⟨m8, c8, f8⟩ ⟨hf8, hb8, o8⟩
  have hf8 : SameF s.ffi f8 := hf4.trans hf8
  have o8 : ∀ a, ¬ BO a → m8 a = m7 a := o8
  have hct8 : Ctr s.mem m8 := hct.frame fun a ha => by
    have hr : RegOwn0 a := ha.elim .inl fun h => .inr (.inl h)
    refine (o8 a fun hb => hBa a hb hr).trans (o7 a fun hc => ?_)
    rcases ha with ha | rfl
    · unfold isCtr at ha; unfold isCache at hc; omega
    · unfold isCache at hc; revert hc; decide
  have hca8 : Cach m8 := hca.frame fun a ha => o8 a fun hb => (notB a hb).2.2.2 ha
  -- the tables are as they were
  have old : ∀ a, (Own4 aVT pVT 28 a ∨ Own4 aFT pFT 28 a ∨ Own4 aEV pEV 28 a ∨ OwnL allTabs a) →
      m8 a = s.mem a ∧ ¬ isCtr a ∧ a ≠ EP ∧ ¬ isCache a ∧ ¬ BO a := fun a ha => by
    have hnb : ¬ BO a := fun hb => hBa a hb (.inr (.inr (.inr (.inr ha))))
    have hr : (68719481024 ≤ a.toNat ∧ a.toNat < 68719483968) ∨ (167503724544 ≤ a.toNat ∧ a.toNat < 224145702912) := by
      obtain ⟨q1, q2, q3⟩ := own4_lt (a := a)
      rcases ha with h | h | h | h
      · have := q1 h; omega
      · have := q2 h; omega
      · have := q3 h; omega
      · have := allTabs_own h; omega
    have n1 : ¬ isCtr a := by unfold isCtr; omega
    have n2 : a ≠ EP := ne_of_toNat (by show a.toNat ≠ 68719477936; omega)
    have n3 : ¬ isRow a := by unfold isRow; omega
    have n4 : ¬ isCache a := by unfold isCache; omega
    exact ⟨(o8 a hnb).trans ((o7 a n4).trans (o5 a n1 n2 n3)), n1, n2, n4, hnb⟩
  have sepT : ∀ a, (Own4 aVT pVT 28 a → ¬ Own4 aFT pFT 28 a ∧ ¬ Own4 aEV pEV 28 a ∧ ¬ OwnL allTabs a) ∧
      (Own4 aFT pFT 28 a → ¬ Own4 aEV pEV 28 a ∧ ¬ OwnL allTabs a) ∧
      (Own4 aEV pEV 28 a → ¬ OwnL allTabs a) := fun a => by
    obtain ⟨q1, q2, q3⟩ := own4_lt (a := a)
    have q4 := allTabs_own (a := a)
    refine ⟨fun h => ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩, fun h => ⟨fun h' => ?_, fun h' => ?_⟩, fun h h' => ?_⟩
    · have := q1 h; have := q2 h'; omega
    · have := q1 h; have := q3 h'; omega
    · have := q1 h; have := q4 h'; omega
    · have := q2 h; have := q3 h'; omega
    · have := q2 h; have := q4 h'; omega
    · have := q3 h; have := q4 h'; omega
  have hh := hf.hint
  have t1 := h.vt.frame (m' := m8) fun a ha => (old a (.inl ha)).1
  refine Tab4.seq (s := ⟨m8, c8, f8⟩) (d := aVT) t1 (hh.same hf8) ?_
  rintro ⟨m9, c9, f9⟩ hf9 r1 (o9 : ∀ a, _ → m9 a = m8 a)
  have hf9 : SameF s.ffi f9 := hf8.trans hf9
  have t2 := h.ft.frame (m' := m9) fun a ha =>
    (o9 a fun hc => ((sepT a).1 hc).1 ha).trans (old a (.inr (.inl ha))).1
  refine Tab4.seq (s := ⟨m9, c9, f9⟩) (d := aFT) t2 (hh.same hf9) ?_
  rintro ⟨m10, c10, f10⟩ hf10 r2 (o10 : ∀ a, _ → m10 a = m9 a)
  have hf10 : SameF s.ffi f10 := hf9.trans hf10
  have t3 := h.ev.frame (m' := m10) fun a ha =>
    (o10 a fun hc => ((sepT a).2.1 hc).1 ha).trans ((o9 a fun hc => ((sepT a).1 hc).2.1 ha).trans
      (old a (.inr (.inr (.inl ha)))).1)
  refine Tab4.seq (s := ⟨m10, c10, f10⟩) (d := aEV) t3 (hh.same hf10) ?_
  rintro ⟨m11, c11, f11⟩ hf11 r3 (o11 : ∀ a, _ → m11 a = m10 a)
  have hf11 : SameF s.ffi f11 := hf10.trans hf11
  have eT : ∀ a, OwnL allTabs a → m11 a = s.mem a := fun a ha =>
    (o11 a fun hc => (sepT a).2.2 hc ha).trans ((o10 a fun hc => ((sepT a).2.1 hc).2 ha).trans
      ((o9 a fun hc => ((sepT a).1 hc).2.2 ha).trans (old a (.inr (.inr (.inr ha)))).1))
  have E : Emp C allTabs [] m11 s.ffi (⟨m11, c11, f11⟩ : St σ) :=
    ⟨h.tabs.frame hG eT, hf11, fun _ _ => rfl, .of_eq hG fun _ _ => rfl⟩
  have o11' : ∀ a, ¬ Own4 aVT pVT 28 a → ¬ Own4 aFT pFT 28 a → ¬ Own4 aEV pEV 28 a → m11 a = m8 a :=
    fun a a1 a2 a3 => (o11 a a3).trans ((o10 a a2).trans (o9 a a1))
  refine E.reset hG hf tTYI (by decide) fun _ E => ?_
  refine E.reset hG hf tPOS (by decide) fun _ E => ?_
  refine E.reset hG hf tNEG (by decide) fun _ E => ?_
  refine E.reset hG hf tGUARD (by decide) fun _ E => ?_
  refine E.reset hG hf tCHKM (by decide) fun _ E => ?_
  refine E.reset hG hf tPX (by decide) fun _ E => ?_
  refine E.reset hG hf tTYO (by decide) fun _ E => ?_
  refine E.reset hG hf tFAR (by decide) fun _ E => ?_
  refine E.reset hG hf tSUB (by decide) fun _ E => ?_
  refine E.trim hG hf tLINST (by decide) fun _ E => ?_
  refine E.trim hG hf tLSINST (by decide) fun s' E => ?_
  have notT : ∀ a, (isCtr a ∨ a = EP ∨ isCache a ∨ BO a) →
      ¬ Own4 aVT pVT 28 a ∧ ¬ Own4 aFT pFT 28 a ∧ ¬ Own4 aEV pEV 28 a ∧ ¬ OwnL allTabs a := fun a ha => by
    have : ¬ (Own4 aVT pVT 28 a ∨ Own4 aFT pFT 28 a ∨ Own4 aEV pEV 28 a ∨ OwnL allTabs a) := fun hc => by
      obtain ⟨-, n1, n2, n3, n4⟩ := old a hc
      rcases ha with h | h | h | h
      · exact n1 h
      · exact n2 h
      · exact n3 h
      · exact n4 h
    simpa only [not_or] using this
  have keep : ∀ a, (isCtr a ∨ a = EP ∨ isCache a ∨ BO a) → s'.mem a = m8 a := fun a ha => by
    obtain ⟨n1, n2, n3, n4⟩ := notT a ha
    exact (E.out a n4).trans (o11' a n1 n2 n3)
  refine wp_pure ⟨E.same, ⟨r1.frame fun a ha => ?_, r2.frame fun a ha => ?_, r3.frame fun a ha => ?_, E.held,
    hct8.frame fun a ha => keep a (ha.elim .inl fun h => .inr (.inl h)),
    hca8.frame fun a ha => keep a (.inr (.inr (.inl ha))), ((Kept0.of_eq hG eT).trans E.old).sub (by decide)⟩,
    hB.frame _ _ (fun a ha => keep a (.inr (.inr (.inr ha)))) hb8, fun a a1 a2 => ?_⟩
  · obtain ⟨n1, n2, n3⟩ := (sepT a).1 ha
    exact (E.out a n3).trans ((o11 a n2).trans (o10 a n1))
  · obtain ⟨n1, n2⟩ := (sepT a).2.1 ha
    exact (E.out a n2).trans (o11 a n1)
  · exact E.out a ((sepT a).2.2 ha)
  · simp only [RegOwn0, not_or] at a1
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := a1
    exact (E.out a n8).trans ((o11' a n5 n6 n7).trans ((o8 a a2).trans ((o7 a n4).trans (o5 a n1 n2 n3))))

/-! ### The stores of a new region -/

open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores in
/-- **After `region_reset` the value store and the frame store are the empty ones** of the flat machine. -/
theorem Post.stores {C : Ctx} {m0 m : W → W} (h : Post C m0 m) (dv : DomV C) (df : DomF C) (I : IdMap)
    (fs : NM.L2.State) (hvals : fs.vals = #[.none]) (hframes : fs.frames = #[]) {nn : Nat}
    (hN : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32) (hNi : ∀ n n', n < nn → n' < nn → I.N n = I.N n' → n = n') (hT0 : ∀ n f, I.T n f = 0) :
    ∃ bv nv x bf nf y, Stores C m I (valSt0 bv nv x) (frSt0 bf nf y) noCells nn fs ∧
      (∀ a, AreaV (valSt0 bv nv x) a → WV a) ∧ ∀ a, AreaF (frSt0 bf nf y) a → WF a := by
  obtain ⟨bv, nv, x, h1, h2, -, h3, h4⟩ := h.vt
  obtain ⟨bf, nf, y, k1, k2, -, k3, k4⟩ := h.ft
  have e1 : pVT.toNat = 181732900864 := rfl
  have e2 : pFT.toNat = 183880384512 := rfl
  rw [e1] at h4; rw [e2] at k4
  refine ⟨bv, nv, x, bf, nf, y, Stores.init dv df h1 k1 (h3 rfl) (k3 rfl) ?_ ?_ ?_ ?_ h2 k2 h.ctr.vn h.ctr.spp h.ctr.fwp
    ?_ hN hNi hT0 hvals hframes, ?_⟩
  · exact ⟨by omega, by unfold Apart; omega, by unfold Apart; omega, ⟨rfl, by omega, by omega⟩⟩
  · exact ⟨by omega, by unfold Apart; omega, by unfold Apart; omega, ⟨rfl, by omega, by omega⟩⟩
  · exact ⟨by omega, by unfold Apart; omega, ⟨rfl, by omega, by omega⟩⟩
  · exact ⟨by omega, by unfold Apart; omega, ⟨rfl, by omega, by omega⟩⟩
  · intro a ha hb
    have eV : VT.toNat = 68719481216 := rfl
    have eN : VN.toNat = 68719477768 := rfl
    have eS : SPP.toNat = 68719477776 := rfl
    have eW : FWP.toNat = 68719477784 := rfl
    have eFn : FTn = 68719481280 := rfl
    simp only [AreaV, AreaF, IxOwn, IxOwnF, valSt0, frSt0] at ha hb
    have ha' : a.toNat < 2 ^ 33 ∨ a.toNat = 68719477768 ∨ a.toNat = 68719477776 ∨
        312995741696 ≤ a.toNat ∨ (68719481216 ≤ a.toNat ∧ a.toNat < 68719481280) ∨
        (181732900864 ≤ a.toNat ∧ a.toNat < 183880384512) := by
      rcases ha with h | rfl | rfl | h | h <;> omega
    have hb' : (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) ∨ a.toNat = 68719477784 ∨
        (68719481280 ≤ a.toNat ∧ a.toNat < 68719481344) ∨
        (183880384512 ≤ a.toNat ∧ a.toNat < 186027868160) := by
      rcases hb with h | rfl | h <;> omega
    clear ha hb; omega
  · refine ⟨fun a hb => ?_, fun a hb => ?_⟩
    · have eV : VT.toNat = 68719481216 := rfl
      simp only [AreaV, IxOwn, valSt0] at hb
      unfold WV
      rcases hb with h | rfl | rfl | h | h
      · exact .inl h
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl (by omega))))
      · refine .inr (.inr (.inr (.inr ?_))); omega
    · have eFn : FTn = 68719481280 := rfl
      simp only [AreaF, IxOwnF, frSt0] at hb
      unfold WF
      rcases hb with h | rfl | h
      · exact .inl h
      · exact .inr (.inl rfl)
      · refine .inr (.inr ?_); omega

end ConPanqueque.Lift.Region

#print axioms ConPanqueque.Lift.Region.region_reset_wp
#print axioms ConPanqueque.Lift.Region.Post.stores
