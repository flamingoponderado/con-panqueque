import ConPanqueque.V.ProbeOnly
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Saving the slot words before a grow

A grow re-inserts every row into the larger live range in row order, so it needs each row's key hash.
The slot naming row `i` already holds it: its word is `tagW (hashW key) (i + 1)` (`V/Tag.lean`). So
before the live range is zeroed, `scatLoop` walks the old live slots and copies each nonzero word to
row `i`'s scratch word `R + 16·count + 8·i`, which lies in the unused tail of the row array
(`3·count ≤ 2·cap` gives room). The re-insert then reads a row's word there, takes its home from the
tag (`tag_home`), and stores the word back unchanged; the keys are never read.

`scatLoop_spec`: the scratch word of every row holds its slot word, and nothing else changed.
-/

namespace ConPanqueque.V

/-- The geometry with live size `2^b` (the band, rows and heap as in `g`). -/
abbrev VGeo.live (g : VGeo) (b : Nat) : VGeo := { g with n := 2 ^ b, b := b }

def lGn := ofString "ggn"
def lGj := ofString "ggj"
def lGs := ofString "ggs"
def lGv := ofString "ggv"

/-- Row `e`'s scratch word: `R + 16·count + 8·e`. -/
def scatA (e : ExpHOL 64) : ExpHOL 64 :=
  .op .add [vv lR, .shift .lsl (vv lGn) (.const 4), .shift .lsl e (.const 3)]

/-- Copy live slot `ggj`'s word, if nonzero, to its row's scratch word. -/
def scatBody : ProgHOL 64 :=
  .seq (.assign .local lWh (.load .one (.op .add [vv lS, .shift .lsl (vv lGj) (.const 3)])))
  (.seq (.ite (vv lWh) (.store (scatA (.op .sub [VTag.lowE lWh, .const 1])) (vv lWh)) .skip)
    (.assign .local lGj (.op .add [vv lGj, .const 1])))

def scatLoop : ProgHOL 64 := .while (.cmp .lower (vv lGj) (.op .add [vv lM, .const 1])) scatBody

end ConPanqueque.V

namespace ConPanqueque.VGrowTag

open ConPanqueque.V

/-- Row `i`'s scratch address for a table of `n` rows. -/
def xa (g : VGeo) (n i : Nat) : BitVec 64 := g.R + BitVec.ofNat 64 (16 * n + 8 * i)

/-- The tag of slot word `tagW h v` masked to `b` bits is `h`'s home at `b` bits. -/
theorem tag_home (h : BitVec 64) (v b : Nat) (hv : v < 2 ^ 32) (hb : b ≤ 32) :
    (VTag.tagW h v >>> (32 : Nat)) &&& BitVec.ofNat 64 (2 ^ b - 1) = BitVec.ofNat 64 (h.toNat % 2 ^ b) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hb' : (2 : Nat) ^ b - 1 < 2 ^ 64 := by
    have : 2 ^ b ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hb
    omega
  simp only [VTag.tagW, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  have hv32 : v.testBit (32 + k) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hv32]
  by_cases hkb : k < b
  · have h1 : 32 + k < 64 := by omega
    simp [hkb, h1, hk, BitVec.testBit_toNat]
  · simp [hkb]

section
variable {σ : Type}

local notation "EV" s ", " e => @evalHOLExact 64 _ _ (PanSemStateFiniteExact.toExact s)
  (fun a => Classical.propDecidable (PanSemStateFiniteExact.memaddrs s a)) e

theorem ofNat_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem eval_scatA (s : PanSemStateFiniteExact 64 σ) (g : VGeo) (n i : Nat) (e : ExpHOL 64)
    (hn : n < 2 ^ 40) (hi : i < 2 ^ 40)
    (lR' : s.locals.lookup lR = some (.val (.word g.R)))
    (lN' : s.locals.lookup lGn = some (.val (.word (BitVec.ofNat 64 n))))
    (he : (EV s, e) = some (.val (.word (BitVec.ofNat 64 i)))) :
    (EV s, scatA e) = some (.val (.word (xa g n i))) := by
  unfold scatA
  rw [eval_add3 s _ _ _ _ _ _ (eval_vv s lR _ lR') (eval_shl s _ _ _ (eval_vv s lGn _ lN') (by decide))
    (eval_shl s _ _ _ he (by decide)), show (4 : BitVec 64).toNat = 4 from rfl, show (3 : BitVec 64).toNat = 3 from rfl,
    shl_ofNat _ _ (by omega), shl_ofNat _ _ (by omega), BitVec.add_assoc, ofNat_add]
  rfl

/-- The row array's words past `R`, two per row, are addressable. -/
theorem room8 {α : Type} {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat}
    (hT : VT t enc rows ders slots g hu kh) (m : Nat) (hm : m < 2 * g.cap) :
    t.memaddrs (g.R + BitVec.ofNat 64 (8 * m)) := by
  have lR_ := hT.layR; have lD_ := hT.layD; have lK_ := hT.layK
  rcases Nat.mod_two_eq_zero_or_one m with hk | hk
  · have hk : m = 2 * (m / 2) := by omega
    generalize m / 2 = k at hk
    have := (hT.room k (by omega)).1
    rw [show 8 * m = 16 * k by omega]; exact this
  · have hk : m = 2 * (m / 2) + 1 := by omega
    generalize m / 2 = k at hk
    have := (hT.room k (by omega)).2.1
    have e : g.R + BitVec.ofNat 64 (16 * k) + 8 = g.R + BitVec.ofNat 64 (8 * m) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [← e]; exact this

theorem xa_toNat {α : Type} {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat}
    (hT : VT t enc rows ders slots g hu kh) (n i : Nat) (h : 16 * n + 8 * i < 16 * g.cap) :
    (xa g n i).toNat = g.R.toNat + 16 * n + 8 * i := by
  have lR_ := hT.layR; have lD_ := hT.layD; have lK_ := hT.layK
  unfold xa; rw [tn _ _ (by omega)]; omega

theorem xa_dom {α : Type} {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat}
    (hT : VT t enc rows ders slots g hu kh) (n i : Nat) (h : 2 * n + i < 2 * g.cap) :
    t.memaddrs (xa g n i) := by
  have := room8 hT (2 * n + i) h
  unfold xa; rw [show 16 * n + 8 * i = 8 * (2 * n + i) by omega]; exact this

theorem xa_inj {α : Type} {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat}
    (hT : VT t enc rows ders slots g hu kh) (n i i' : Nat) (h : 2 * n + i < 2 * g.cap) (h' : 2 * n + i' < 2 * g.cap)
    (e : xa g n i = xa g n i') : i = i' := by
  have := congrArg BitVec.toNat e
  rw [xa_toNat hT n i (by omega), xa_toNat hT n i' (by omega)] at this; omega

/-- What the scatter leaves, relative to the state `b` at its start: the row count `n`, scratch word of each
row whose slot is among the first `j` set. -/
def SI {α : Type} (b : PanSemStateFiniteExact 64 σ) (g : VGeo) (_enc : α → List (BitVec 64)) (kh : α → BitVec 64) (rows : List α)
    (slots : List Nat) (N : Nat) (s : PanSemStateFiniteExact 64 σ) : Prop :=
  s.memaddrs = b.memaddrs ∧ s.code = b.code ∧ s.globals = b.globals ∧ s.topAddr = b.topAddr ∧
  (∀ y, y ≠ lGj → y ≠ lWh → s.locals.lookup y = b.locals.lookup y) ∧
  (∃ w, s.locals.lookup lWh = some (.val (.word w))) ∧
  ∃ j, j ≤ N ∧ s.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 j))) ∧
    (∀ i, i < rows.length → (∃ j', j' < j ∧ slots[j']? = some (i + 1)) →
      s.memory (xa g rows.length i) = .word (VTag.slotW kh rows (i + 1))) ∧
    (∀ c, (∀ i, i < rows.length → c ≠ xa g rows.length i) → s.memory c = b.memory c)

/-- The scatter's result: every row's scratch word holds its slot word; the rest of memory as in `b`. -/
def SQ {α : Type} (b : PanSemStateFiniteExact 64 σ) (g : VGeo) (_enc : α → List (BitVec 64)) (kh : α → BitVec 64) (rows : List α)
    (s : PanSemStateFiniteExact 64 σ) : Prop :=
  s.memaddrs = b.memaddrs ∧ s.code = b.code ∧ s.globals = b.globals ∧ s.topAddr = b.topAddr ∧
  (∀ y, y ≠ lGj → y ≠ lWh → s.locals.lookup y = b.locals.lookup y) ∧
  (∃ w, s.locals.lookup lWh = some (.val (.word w))) ∧
  (∃ w, s.locals.lookup lGj = some (.val (.word w))) ∧
  (∀ i, i < rows.length → s.memory (xa g rows.length i) = .word (VTag.slotW kh rows (i + 1))) ∧
  (∀ c, (∀ i, i < rows.length → c ≠ xa g rows.length i) → s.memory c = b.memory c)

theorem scatLoop_spec {α : Type} [DecidableEq α] (b : PanSemStateFiniteExact 64 σ) (g : VGeo)
    (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat)
    (hu b' : Nat) (hT : VT b enc rows ders slots (g.live b') hu kh) (hinv : Inv (homeV kh b') rows slots (2 ^ b'))
    (hb' : b' ≤ 56) (h3 : 3 * rows.length ≤ 2 * g.cap) (hcap : g.cap < 2 ^ 30)
    (lS' : b.locals.lookup lS = some (.val (.word g.S))) (lR' : b.locals.lookup lR = some (.val (.word g.R)))
    (lM' : b.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))))
    (lN' : b.locals.lookup lGn = some (.val (.word (BitVec.ofNat 64 rows.length))))
    (lJ' : b.locals.lookup lGj = some (.val (.word 0)))
    (lW' : ∃ w, b.locals.lookup lWh = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState b scatLoop).1 ∨ ((evaluateHOLFiniteState b scatLoop).1 = none ∧
      SQ b g enc kh rows (evaluateHOLFiniteState b scatLoop).2) := by
  have hle := hT.le
  have lC_ := hT.layC; have lS_ := hT.layS; have lR_ := hT.layR; have lD_ := hT.layD; have lK_ := hT.layK
  have hN : (g.live b').n = 2 ^ b' := rfl
  have hpos : 0 < 2 ^ b' := Nat.two_pow_pos _
  have hp56 : 2 ^ b' ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hb'
  have hSn : g.S.toNat + 8 * 2 ^ b' ≤ g.R.toNat := lS_
  -- slot addresses are below the scratch words
  have xT : ∀ i, 16 * rows.length + 8 * i < 16 * g.cap → (xa g rows.length i).toNat = g.R.toNat + 16 * rows.length + 8 * i :=
    fun i h => xa_toNat hT rows.length i h
  have xD : ∀ i, 2 * rows.length + i < 2 * g.cap → b.memaddrs (xa g rows.length i) :=
    fun i h => xa_dom hT rows.length i h
  have xI : ∀ i i', 2 * rows.length + i < 2 * g.cap → 2 * rows.length + i' < 2 * g.cap →
      xa g rows.length i = xa g rows.length i' → i = i' :=
    fun i i' h h' e => xa_inj hT rows.length i i' h h' e
  have nsx : ∀ j, j < 2 ^ b' → ∀ i, i < rows.length → g.S + BitVec.ofNat 64 (8 * j) ≠ xa g rows.length i := by
    intro j hj i hi e
    have := congrArg BitVec.toNat e
    rw [tn _ _ (by omega), xT i (by omega)] at this; omega
  unfold scatLoop
  have hloop := while_stop (.cmp .lower (vv lGj) (.op .add [vv lM, .const 1])) scatBody
    (SI b g enc kh rows slots (2 ^ b'))
    (fun s => SI b g enc kh rows slots (2 ^ b') s ∧ s.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 (2 ^ b')))))
    (fun s hs => by
      obtain ⟨had, hcd, hgl, hta, hfr, ⟨w0, hw0⟩, j, hjN, hJ, hX, hout⟩ := hs
      have hM : s.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))) := by
        rw [hfr lM (by decide) (by decide)]; exact lM'
      have hcmp : @evalHOLFinite 64 σ _ s (fun a => Classical.propDecidable (s.memaddrs a))
          (.cmp .lower (vv lGj) (.op .add [vv lM, .const 1])) = some (.val (.word (bw (j < 2 ^ b')))) := by
        simp only [evalHOLFinite]
        have hn1 : BitVec.ofNat 64 (2 ^ b' - 1) + 1 = BitVec.ofNat 64 (2 ^ b') := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [ConsLoop.eval_cmp_of s .lower _ _ _ _ (eval_vv s lGj _ hJ)
          (by rw [eval_add2 s _ _ _ _ (eval_vv s lM _ hM) (eval_const s 1), hn1])]
        have e : (BitVec.ofNat 64 j < BitVec.ofNat 64 (2 ^ b')) ↔ j < 2 ^ b' := by
          rw [BitVec.lt_def]; simp; omega
        by_cases h : j < 2 ^ b'
        · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
        · have : ¬ BitVec.ofNat 64 j < BitVec.ofNat 64 (2 ^ b') := fun x => h (e.mp x)
          simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
      by_cases h : j < 2 ^ b'
      · refine ⟨1, by rw [hcmp]; simp [bw, h], fun e => absurd e (by decide), fun _ _ => ?_⟩
        unfold scatBody
        let s1 := decClockHOLFinite s
        -- 1. load slot `j`
        obtain ⟨v, hv, ⟨hv32, hvle⟩, hdomS, hmemS⟩ := hT.slot j (by rw [hN]; exact h)
        have hS1 : s1.locals.lookup lS = some (.val (.word g.S)) := by
          show s.locals.lookup lS = _; rw [hfr lS (by decide) (by decide)]; exact lS'
        have hadr : g.S + BitVec.ofNat 64 j <<< (3 : BitVec 64).toNat = g.S + BitVec.ofNat 64 (8 * j) := by
          rw [show (3 : BitVec 64).toNat = 3 from rfl, shl_ofNat _ _ (by omega)]
        have hA : (EV s1, (.op .add [vv lS, .shift .lsl (vv lGj) (.const 3)])) =
            some (.val (.word (g.S + BitVec.ofNat 64 (8 * j)))) := by
          rw [← hadr]; exact eval_add2 s1 _ _ _ _ (eval_vv s1 lS _ hS1) (eval_shl s1 _ _ _ (eval_vv s1 lGj _ hJ) (by decide))
        have hld := eval_load_word s1 _ _ hA (by show s.memaddrs _; rw [had]; exact hdomS)
        have hm1 : s1.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word (VTag.slotW kh rows v) := by
          show s.memory _ = _; rw [hout _ (fun i hi => nsx j h i hi)]; exact hmemS
        rw [hm1] at hld
        rw [seq_normal _ (ConsLoop.assign_local s1 lWh _ _ _ hld hw0)]
        let s2 := setVarHOLFinite lWh (.val (.word (VTag.slotW kh rows v))) s1
        have hW2 : s2.locals.lookup lWh = some (.val (.word (VTag.slotW kh rows v))) := lookup_setVar_same _ _ _
        have hJ2 : s2.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 j))) := by lk [s2]; exact hJ
        -- the step's effect on `j`
        have hinc : ∀ s3 : PanSemStateFiniteExact 64 σ, s3.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 j))) →
            evaluateHOLFiniteState s3 (.assign .local lGj (.op .add [vv lGj, .const 1])) =
              (none, setVarHOLFinite lGj (.val (.word (BitVec.ofNat 64 (j + 1)))) s3) := by
          intro s3 h3
          exact ConsLoop.assign_local s3 lGj _ _ _ (by
            rw [show BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 j + 1 by apply BitVec.eq_of_toNat_eq; simp]
            exact eval_add2 s3 _ _ _ _ (eval_vv s3 lGj _ h3) (eval_const s3 1)) h3
        have eI := ite_word s2 (vv lWh) (.store (scatA (.op .sub [VTag.lowE lWh, .const 1])) (vv lWh)) .skip _
          (eval_vv s2 lWh _ hW2)
        by_cases hv0 : v = 0
        · -- an empty slot: nothing to copy
          subst hv0
          simp only [VTag.slotW_zero, ne_eq, not_true_eq_false, ↓reduceIte, skip_evalV] at eI
          rw [seq_normal _ eI, hinc s2 hJ2]
          refine Or.inr ⟨rfl, had, hcd, hgl, hta, fun y h1 h2 => ?_, ⟨_, by lk; exact hW2⟩, j + 1, by omega,
            lookup_setVar_same _ _ _, fun i hi ⟨j', hj', hs'⟩ => ?_, fun c hc => hout c hc⟩
          · rw [lookup_setVar_other _ _ h1, lookup_setVar_other _ _ h2]; exact hfr y h1 h2
          · show s.memory _ = _
            refine hX i hi ⟨j', ?_, hs'⟩
            rcases Nat.lt_or_ge j' j with c | c
            · exact c
            · have : j' = j := by omega
              subst this; rw [hv] at hs'; simp at hs'
        · obtain ⟨i0, hi0⟩ : ∃ i0, v = i0 + 1 := ⟨v - 1, by omega⟩
          subst hi0
          have hi0l : i0 < rows.length := by omega
          have hne : VTag.slotW kh rows (i0 + 1) ≠ 0 := by
            intro e; have := (VTag.slotW_eq_zero kh rows (i0 + 1) hv32).mp e; omega
          simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte] at eI
          -- 2. store it at row `i0`'s scratch word
          have hlow : (EV s2, (.op .sub [VTag.lowE lWh, .const 1])) = some (.val (.word (BitVec.ofNat 64 i0))) := by
            rw [eval_sub2 s2 _ _ _ _ (VTag.eval_lowE s2 lWh _ hW2) (eval_const s2 1), VTag.slotW_and kh rows _ hv32]
            congr 3; apply BitVec.eq_of_toNat_eq; simp; omega
          have hN2 : s2.locals.lookup lGn = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
            lk [s2]; show s.locals.lookup lGn = _; rw [hfr lGn (by decide) (by decide)]; exact lN'
          have hR2 : s2.locals.lookup lR = some (.val (.word g.R)) := by
            lk [s2]; show s.locals.lookup lR = _; rw [hfr lR (by decide) (by decide)]; exact lR'
          have hXA := eval_scatA s2 g rows.length i0 _ (by omega) (by omega) hR2 hN2 hlow
          have hdx : s2.memaddrs (xa g rows.length i0) := by
            show s.memaddrs _; rw [had]; exact xD _ (by omega)
          rw [store_word s2 _ _ _ _ hXA (eval_vv s2 lWh _ hW2) hdx] at eI
          rw [seq_normal _ eI]
          let s3 : PanSemStateFiniteExact 64 σ :=
            { s2 with memory := fun c => if c = xa g rows.length i0 then .word (VTag.slotW kh rows (i0 + 1)) else s2.memory c }
          rw [hinc s3 hJ2]
          refine Or.inr ⟨rfl, had, hcd, hgl, hta, fun y h1 h2 => ?_, ⟨_, by lk [s3]; exact hW2⟩, j + 1, by omega,
            lookup_setVar_same _ _ _, fun i hi ⟨j', hj', hs'⟩ => ?_, fun c hc => ?_⟩
          · rw [lookup_setVar_other _ _ h1]; show s2.locals.lookup y = _
            rw [lookup_setVar_other _ _ h2]; exact hfr y h1 h2
          · show (if _ = _ then _ else _) = _
            by_cases ei : i = i0
            · subst ei; simp
            · rw [ite_eq_right (fun e => ei (xI _ _ (by omega) (by omega) e))]
              show s.memory _ = _
              refine hX i hi ⟨j', ?_, hs'⟩
              rcases Nat.lt_or_ge j' j with c | c
              · exact c
              · have : j' = j := by omega
                subst this; rw [hv] at hs'; simp at hs'; omega
          · show (if _ = _ then _ else _) = _
            rw [ite_eq_right (hc i0 hi0l)]; exact hout c hc
      · have hjn : j = 2 ^ b' := by omega
        exact ⟨0, by rw [hcmp]; simp [bw, h],
          fun _ => ⟨⟨had, hcd, hgl, hta, hfr, ⟨w0, hw0⟩, j, hjN, hJ, hX, hout⟩, by rw [← hjn]; exact hJ⟩,
          fun e => absurd rfl e⟩)
    b ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, lW', 0, Nat.zero_le _, lJ', fun i _ ⟨j', hj', _⟩ => absurd hj' (by omega),
      fun _ _ => rfl⟩
  rcases hloop with hs | ⟨hn', ⟨had, hcd, hgl, hta, hfr, hw, j, hjN, hJ, hX, hout⟩, hJ'⟩
  · exact Or.inl hs
  refine Or.inr ⟨hn', had, hcd, hgl, hta, hfr, hw, ⟨_, hJ'⟩, fun i hi => ?_, hout⟩
  have hje : j = 2 ^ b' := by
    rw [hJ] at hJ'; simp only [Option.some.injEq, ValueHOL.val.injEq, HolWordLab.word.injEq] at hJ'
    have := congrArg BitVec.toNat hJ'; simp at this; omega
  subst hje
  obtain ⟨d, hd, hsd, -⟩ := hinv.reach i hi
  exact hX i hi ⟨_, Nat.mod_lt _ hpos, hsd⟩

end

end ConPanqueque.VGrowTag
