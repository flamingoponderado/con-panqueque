import ConPanqueque.V.GrowTag
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Growing a table's live slot range

A table's slot band holds `g.n` slots, but only the first `2^b'` of them are in use (the *live* size,
`g.live b'`); the mask `2^b' − 1` sits in the word at `C + 16`. `growV` quadruples the live size while
`2^(b'+1)` is below the row capacity (`maskStep`), else doubles it. First every live slot word is saved in its
row's scratch word (`scatLoop`, `V/GrowTag.lean`); then the mask becomes `2^b2 − 1` (in the local `cm` and at
`C + 16`), slots `[0, 2^b2)` are zeroed, and every row `0 … count − 1` is re-inserted at the first empty slot of
its new probe path (read its saved slot word, take the home slot from the word's hash tag, walk to a zero slot,
store the word). No key is read or hashed. `growChk` runs it before an intern when the table is at least half
full, has room for more rows, and has room for the scratch words (`3·count ≤ 2·cap`): so a table's slot array
costs a constant per row instead of a page per row, and a row is re-inserted about a third of a time on
average (each re-insertion is a random slot access; growing 4× at load 1/2 re-inserts fewer rows into a
smaller table than growing 2× at load 1/4 did).

`growV_spec`: a stop, or the same rows, derived words and key heap at a larger live size `2^b2`, with a slot
list satisfying the cons table's invariant (`ConsModel.Inv`) at the new home function. Only the row array's
unused tail (past `count`) is written besides the slots and the mask word.
-/

namespace ConPanqueque.V


/-! ## The cons model: an empty table, and the first empty offset -/

theorem inv_zero {α : Type} [DecidableEq α] (home : α → Nat) (n : Nat) (hpos : 0 < n) (hh : ∀ a, home a < n) :
    Inv home ([] : List α) (List.replicate n 0) n where
  len := by simp
  pos := hpos
  home_lt := hh
  named j i hj := by
    rw [List.getElem?_replicate] at hj; split at hj <;> simp at hj
  reach i hi := absurd hi (by simp)
  rows_nodup := List.nodup_nil
  uniq j _ i hj _ := by
    rw [List.getElem?_replicate] at hj; split at hj <;> simp at hj
  ord i hi := absurd hi (by simp)

theorem firstEmpty_of (slots : List Nat) (n h d : Nat) :
    ∀ fuel k, k ≤ d → d < k + fuel → slots[at_ n h d]? = some 0 →
      (∀ d', k ≤ d' → d' < d → slots[at_ n h d']? ≠ some 0) → firstEmpty slots n h fuel k = some d
  | 0, k, h1, h2, _, _ => by omega
  | fuel + 1, k, h1, h2, h3, h4 => by
    simp only [firstEmpty]
    by_cases e : k = d
    · subst e; simp [h3]
    · rw [ite_eq_right (h4 k (Nat.le_refl _) (by omega))]
      exact firstEmpty_of slots n h d fuel (k + 1) (by omega) (by omega) h3
        (fun d' a b => h4 d' (by omega) b)

theorem at_mod (n h d : Nat) (_hpos : 0 < n) : at_ n h (d % n) = at_ n h d := by
  simp only [at_]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem at_succ (n h d : Nat) : (at_ n h d + 1) % n = at_ n h (d + 1) := by
  simp only [at_]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem take_succ_eq {α : Type} (rows : List α) (i : Nat) (hi : i < rows.length) :
    rows.take (i + 1) = rows.take i ++ [rows[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

theorem not_mem_take {α : Type} (rows : List α) (i : Nat) (hi : i < rows.length) (hnd : rows.Nodup) :
    rows[i] ∉ rows.take i := by
  have h := (List.take_sublist (i + 1) rows).nodup hnd
  rw [take_succ_eq rows i hi] at h
  intro hm
  exact (List.nodup_append.mp h).2.2 _ hm _ (List.mem_singleton_self _) rfl

/-! ## The code -/

def slotG : ExpHOL 64 := .op .add [vv lS, .shift .lsl (vv lGs) (.const 3)]
def rowG : ExpHOL 64 := .op .add [vv lR, .shift .lsl (vv lGj) (.const 4)]

/-- Walk from `ggs` to the first slot holding zero. -/
def walkLoop : ProgHOL 64 :=
  .while (.cmp .notEqual (vv lGv) (.const 0))
    (.seq (.assign .local lGs (.op .and [.op .add [vv lGs, .const 1], vv lM]))
      (.assign .local lGv (.load .one slotG)))

/-- Re-insert row `ggj`: its slot word from its scratch word (`scatLoop`), its home from the word's tag,
walk to the first empty slot, store the word there. -/
def reinsBody : ProgHOL 64 :=
  .seq (.assign .local lWh (.load .one (scatA (vv lGj))))
  (.seq (.assign .local lGs (.op .and [.shift .lsr (vv lWh) (.const 32), vv lM]))
  (.seq (.assign .local lGv (.load .one slotG))
  (.seq walkLoop
  (.seq (.store slotG (vv lWh))
    (.assign .local lGj (.op .add [vv lGj, .const 1]))))))

def reinsLoop : ProgHOL 64 := .while (.cmp .lower (vv lGj) (vv lGn)) reinsBody

def zeroLoop : ProgHOL 64 :=
  .while (.cmp .lower (vv lGj) (.op .add [vv lM, .const 1]))
    (.seq (.store (.op .add [vv lS, .shift .lsl (vv lGj) (.const 3)]) (.const 0))
      (.assign .local lGj (.op .add [vv lGj, .const 1])))

/-- The new mask: `4·2^b' − 1` when `2^(b'+1) ≤ cap` (the band, `2·cap` slots or more, has room for it),
else `2·2^b' − 1`. -/
def maskStep : ProgHOL 64 :=
  .ite (.cmp .lower (.op .add [.shift .lsl (vv lM) (.const 1), .const 1]) (vv lCap))
    (.assign .local lM (.op .add [.shift .lsl (vv lM) (.const 2), .const 3]))
    (.assign .local lM (.op .add [.shift .lsl (vv lM) (.const 1), .const 1]))

/-- Grow the live size (`maskStep`): save the slot words (`scatLoop`), new mask in `cm` and at `C + 16`, zero
the live slots, re-insert every row. -/
def growV : ProgHOL 64 :=
  .dec lWh .one (.const 0) (.dec lGj .one (.const 0) (.dec lGs .one (.const 0) (.dec lGv .one (.const 0)
   (.seq scatLoop
   (.seq (.assign .local lGj (.const 0))
   (.seq maskStep
   (.seq (.store (.op .add [vv lC0, .const 16]) (vv lM))
   (.seq zeroLoop
   (.seq (.assign .local lGj (.const 0))
     reinsLoop)))))))))

/-- Grow before an intern when the table is at least half full (`count ≥ n/2`, i.e. `n − 1 < 2·count + 1`),
below its row capacity, and the row array's unused tail holds a scratch word per row (`3·count ≤ 2·cap`; past
that the table keeps its live size, which still has room for every row). -/
def growChk : ProgHOL 64 :=
  .dec lGn .one (.load .one (vv lC0))
    (.ite (.cmp .lower (vv lGn) (vv lCap))
      (.ite (.cmp .lower (vv lM) (.op .add [.shift .lsl (vv lGn) (.const 1), .const 1]))
        (.ite (.cmp .lower (.shift .lsl (vv lCap) (.const 1)) (.op .add [.shift .lsl (vv lGn) (.const 1), vv lGn]))
          .skip growV)
        .skip)
      .skip)

/-! ## The walk -/

section
variable {σ : Type}

local notation "EV" s ", " e => @evalHOLExact 64 _ _ (PanSemStateFiniteExact.toExact s)
  (fun a => Classical.propDecidable (PanSemStateFiniteExact.memaddrs s a)) e

theorem eval_andV (s : PanSemStateFiniteExact 64 σ) (e1 e2 : ExpHOL 64) (v1 v2 : BitVec 64)
    (h1 : (EV s, e1) = some (.val (.word v1))) (h2 : (EV s, e2) = some (.val (.word v2))) :
    (EV s, (.op .and [e1, e2])) = some (.val (.word (v1 &&& v2))) := by
  rw [evalHOLExact]; simp [evalListHOLExact, h1, h2, wordOpHOL, wordOp, valueIsWord, valueWord]
  show v1 &&& (v2 &&& 18446744073709551615#64) = _
  rw [show (18446744073709551615#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]

theorem eval_slotG (s : PanSemStateFiniteExact 64 σ) (S : BitVec 64) (j : Nat) (hj : j < 2 ^ 60)
    (hS : s.locals.lookup lS = some (.val (.word S)))
    (hJ : s.locals.lookup lGs = some (.val (.word (BitVec.ofNat 64 j)))) :
    (EV s, slotG) = some (.val (.word (S + BitVec.ofNat 64 (8 * j)))) := by
  have e := eval_add2 s (vv lS) (.shift .lsl (vv lGs) (.const 3)) S _ (eval_vv s lS _ hS)
    (eval_shl s (vv lGs) 3 _ (eval_vv s lGs _ hJ) (by decide))
  rw [show (3 : BitVec 64).toNat = 3 from rfl, shl_ofNat _ _ (by omega)] at e
  exact e

theorem eval_rowG (s : PanSemStateFiniteExact 64 σ) (R : BitVec 64) (i : Nat) (hi : i < 2 ^ 58)
    (hR : s.locals.lookup lR = some (.val (.word R)))
    (hI : s.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 i)))) :
    (EV s, rowG) = some (.val (.word (R + BitVec.ofNat 64 (16 * i)))) := by
  have e := eval_add2 s (vv lR) (.shift .lsl (vv lGj) (.const 4)) R _ (eval_vv s lR _ hR)
    (eval_shl s (vv lGj) 4 _ (eval_vv s lGj _ hI) (by decide))
  rw [show (4 : BitVec 64).toNat = 4 from rfl, shl_ofNat _ _ (by omega)] at e
  exact e

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · intro e; rw [e]

/-- The slots at `S`, `n` of them, read as the list `sl`. -/
def SlotsAt (s : PanSemStateFiniteExact 64 σ) (S : BitVec 64) (n : Nat) (sl : List Nat) (W : Nat → BitVec 64) : Prop :=
  sl.length = n ∧ ∀ j, j < n → s.memaddrs (S + BitVec.ofNat 64 (8 * j)) ∧
    s.memory (S + BitVec.ofNat 64 (8 * j)) = .word (W (sl.getD j 0)) ∧ sl.getD j 0 < 2 ^ 32

/-- The walk's invariant over the state `u` at its start, home `h`. -/
def WI (u : PanSemStateFiniteExact 64 σ) (n h : Nat) (sl : List Nat) (W : Nat → BitVec 64)
    (s : PanSemStateFiniteExact 64 σ) : Prop :=
  s.memory = u.memory ∧ s.memaddrs = u.memaddrs ∧ s.code = u.code ∧ s.globals = u.globals ∧
  s.topAddr = u.topAddr ∧ (∀ y, y ≠ lGs → y ≠ lGv → s.locals.lookup y = u.locals.lookup y) ∧
  ∃ d', s.locals.lookup lGs = some (.val (.word (BitVec.ofNat 64 (at_ n h d')))) ∧
    s.locals.lookup lGv = some (.val (.word (W (sl.getD (at_ n h d') 0)))) ∧
    ∀ d'', d'' < d' → sl[at_ n h d'']? ≠ some 0

def WQ (u : PanSemStateFiniteExact 64 σ) (n h : Nat) (sl : List Nat) (s : PanSemStateFiniteExact 64 σ) : Prop :=
  s.memory = u.memory ∧ s.memaddrs = u.memaddrs ∧ s.code = u.code ∧ s.globals = u.globals ∧
  s.topAddr = u.topAddr ∧ (∀ y, y ≠ lGs → y ≠ lGv → s.locals.lookup y = u.locals.lookup y) ∧
  ∃ d, d < n ∧ s.locals.lookup lGs = some (.val (.word (BitVec.ofNat 64 (at_ n h d)))) ∧
    sl[at_ n h d]? = some 0 ∧ (∀ d'', d'' < d → sl[at_ n h d'']? ≠ some 0) ∧
    ∃ w, s.locals.lookup lGv = some (.val (.word w))

theorem walkLoop_spec (u : PanSemStateFiniteExact 64 σ) (S : BitVec 64) (n b h : Nat) (sl : List Nat)
    (W : Nat → BitVec 64) (hW0 : ∀ v, v < 2 ^ 32 → (W v = 0 ↔ v = 0))
    (hn : n = 2 ^ b) (hb : b ≤ 56) (hsl : SlotsAt u S n sl W) (_hS : S.toNat + 8 * n < 2 ^ 64)
    (lS' : u.locals.lookup lS = some (.val (.word S)))
    (lM' : u.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (n - 1)))))
    (lGs' : u.locals.lookup lGs = some (.val (.word (BitVec.ofNat 64 (at_ n h 0)))))
    (lGv' : u.locals.lookup lGv = some (.val (.word (W (sl.getD (at_ n h 0) 0))))) :
    Stop (evaluateHOLFiniteState u walkLoop).1 ∨ ((evaluateHOLFiniteState u walkLoop).1 = none ∧
      WQ u n h sl (evaluateHOLFiniteState u walkLoop).2) := by
  have hpos : 0 < n := by rw [hn]; exact Nat.two_pow_pos _
  have hn56 : n ≤ 2 ^ 56 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  have hat : ∀ e, at_ n h e < n := fun e => Nat.mod_lt _ hpos
  obtain ⟨hlen, hmem⟩ := hsl
  have hget : ∀ j, j < n → sl[j]? = some (sl.getD j 0) := by
    intro j hj; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hloop := while_stop (.cmp .notEqual (vv lGv) (.const 0))
    (.seq (.assign .local lGs (.op .and [.op .add [vv lGs, .const 1], vv lM]))
      (.assign .local lGv (.load .one slotG)))
    (WI u n h sl W) (WQ u n h sl)
    (fun s hs => by
      obtain ⟨hm, had, hc, hg, hta, hfr, d', hj, hv, hprev⟩ := hs
      have hlt := (hmem _ (hat d')).2.2
      have hgd := hget _ (hat d')
      generalize hvv : sl.getD (at_ n h d') 0 = v at hlt hv hgd
      have hcmp : @evalHOLFinite 64 σ _ s (fun a => Classical.propDecidable (s.memaddrs a))
          (.cmp .notEqual (vv lGv) (.const 0)) = some (.val (.word (bw (v ≠ 0)))) := by
        simp only [evalHOLFinite]
        rw [ConsLoop.eval_cmp_of s .notEqual _ _ _ _ (eval_vv s lGv _ hv) (eval_const s 0)]
        have e : (W v = 0) ↔ v = 0 := hW0 v hlt
        by_cases hc' : v = 0
        · subst hc'; simp [bw, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr rfl]
        · have : ¬ W v = 0 := fun x => hc' (e.mp x)
          simp [bw, hc', Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact this
      by_cases hc' : v = 0
      · -- an empty slot: the first one is at `d' % n`
        subst hc'
        refine ⟨0, by rw [hcmp]; simp [bw], fun _ => ?_, fun e => absurd rfl e⟩
        refine ⟨hm, had, hc, hg, hta, hfr, d' % n, Nat.mod_lt _ hpos, by rw [at_mod n h d' hpos]; exact hj,
          by rw [at_mod n h d' hpos]; exact hgd, fun d'' h'' => hprev d'' ?_, _, hv⟩
        exact Nat.lt_of_lt_of_le h'' (Nat.mod_le _ _)
      · refine ⟨1, by rw [hcmp]; simp [bw, hc'], fun e => absurd e (by decide), fun _ _ => ?_⟩
        let s1 := decClockHOLFinite s
        have hj1 : s1.locals.lookup lGs = some (.val (.word (BitVec.ofNat 64 (at_ n h d')))) := hj
        have hm1 : s1.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (n - 1)))) := by
          show s.locals.lookup lM = _; rw [hfr lM (by decide) (by decide)]; exact lM'
        have hmask : (EV s1, (.op .and [.op .add [vv lGs, .const 1], vv lM])) =
            some (.val (.word (BitVec.ofNat 64 (at_ n h (d' + 1))))) := by
          rw [eval_andV s1 _ _ _ _ (eval_add2 s1 _ _ _ _ (eval_vv s1 lGs _ hj1) (eval_const s1 1)) (eval_vv s1 lM _ hm1)]
          congr 3
          rw [show BitVec.ofNat 64 (at_ n h d') + 1 = BitVec.ofNat 64 (at_ n h d' + 1) by
            apply BitVec.eq_of_toNat_eq; simp <;> (have := hat d'; omega), hn,
            ConsLoop.and_mask _ _ (by omega) (by rw [← hn]; exact hat d'), ← hn, at_succ]
        rw [seq_normal _ (ConsLoop.assign_local s1 lGs _ _ _ hmask hj1)]
        let s2 := setVarHOLFinite lGs (.val (.word (BitVec.ofNat 64 (at_ n h (d' + 1))))) s1
        have hj2 : s2.locals.lookup lGs = some (.val (.word (BitVec.ofNat 64 (at_ n h (d' + 1))))) :=
          lookup_setVar_same _ _ _
        have hS2 : s2.locals.lookup lS = some (.val (.word S)) := by
          show s.locals.lookup lS = _; rw [hfr lS (by decide) (by decide)]; exact lS'
        have hA := eval_slotG s2 S _ (by have := hat (d' + 1); omega) hS2 hj2
        obtain ⟨hdom, hval, -⟩ := hmem _ (hat (d' + 1))
        have hdom2 : s2.memaddrs (S + BitVec.ofNat 64 (8 * at_ n h (d' + 1))) := by
          show s.memaddrs _; rw [had]; exact hdom
        have hld := eval_load_word s2 _ _ hA hdom2
        have hval2 : s2.memory (S + BitVec.ofNat 64 (8 * at_ n h (d' + 1))) =
            .word (W (sl.getD (at_ n h (d' + 1)) 0)) := by
          show s.memory _ = _; rw [hm]; exact hval
        rw [hval2] at hld
        have hv2 : s2.locals.lookup lGv = some (.val (.word (W v))) := by
          rw [lookup_setVar_other _ _ (by decide)]; exact hv
        rw [ConsLoop.assign_local s2 lGv _ _ _ hld hv2]
        refine Or.inr ⟨rfl, hm, had, hc, hg, hta, fun y h1 h2 => ?_, d' + 1, ?_, lookup_setVar_same _ _ _,
          fun d'' h'' => ?_⟩
        · rw [lookup_setVar_other _ _ h2, lookup_setVar_other _ _ h1]; exact hfr y h1 h2
        · rw [lookup_setVar_other _ _ (by decide)]; exact hj2
        · rcases Nat.lt_or_ge d'' d' with c | c
          · exact hprev d'' c
          · have : d'' = d' := by omega
            subst this
            rw [hgd]; intro e; exact hc' (Option.some.inj e))
    u ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, 0, lGs', lGv', fun d'' h'' => absurd h'' (by omega)⟩
  rcases hloop with hs | ⟨hn', hq⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hn', hq⟩

/-! ## Zeroing the live slots -/

def ZI (u : PanSemStateFiniteExact 64 σ) (S : BitVec 64) (n : Nat) (s : PanSemStateFiniteExact 64 σ) : Prop :=
  ∃ j, j ≤ n ∧ s.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 j))) ∧
    (∀ j', j' < j → s.memory (S + BitVec.ofNat 64 (8 * j')) = .word 0) ∧
    (∀ c, (∀ j', j' < j → c ≠ S + BitVec.ofNat 64 (8 * j')) → s.memory c = u.memory c) ∧
    s.memaddrs = u.memaddrs ∧ s.code = u.code ∧ s.globals = u.globals ∧ s.topAddr = u.topAddr ∧
    (∀ y, y ≠ lGj → s.locals.lookup y = u.locals.lookup y)

theorem zeroLoop_spec (u : PanSemStateFiniteExact 64 σ) (S : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 57)
    (hpos : 0 < n) (hS : S.toNat + 8 * n < 2 ^ 64)
    (hdom : ∀ j, j < n → u.memaddrs (S + BitVec.ofNat 64 (8 * j)))
    (lS' : u.locals.lookup lS = some (.val (.word S)))
    (lM' : u.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (n - 1)))))
    (hj0 : u.locals.lookup lGj = some (.val (.word 0))) :
    Stop (evaluateHOLFiniteState u zeroLoop).1 ∨ ((evaluateHOLFiniteState u zeroLoop).1 = none ∧
      ZI u S n (evaluateHOLFiniteState u zeroLoop).2 ∧
        (evaluateHOLFiniteState u zeroLoop).2.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 n)))) := by
  have hloop := while_stop _ _ (ZI u S n)
    (fun s => ZI u S n s ∧ s.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 n))))
    (fun s hs => by
      obtain ⟨j, hjn, hj, hz, hfr, hd, hc, hg, hta, hl⟩ := hs
      have hm : s.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (n - 1)))) := by
        rw [hl lM (by decide)]; exact lM'
      have hcmp : @evalHOLFinite 64 σ _ s (fun a => Classical.propDecidable (s.memaddrs a))
          (.cmp .lower (vv lGj) (.op .add [vv lM, .const 1])) = some (.val (.word (bw (j < n)))) := by
        simp only [evalHOLFinite]
        have hn1 : BitVec.ofNat 64 (n - 1) + 1 = BitVec.ofNat 64 n := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [ConsLoop.eval_cmp_of s .lower _ _ _ _ (eval_vv s lGj _ hj)
          (by rw [eval_add2 s _ _ _ _ (eval_vv s lM _ hm) (eval_const s 1), hn1])]
        have e : (BitVec.ofNat 64 j < BitVec.ofNat 64 n) ↔ j < n := by
          rw [BitVec.lt_def]; simp; omega
        by_cases h : j < n
        · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
        · have : ¬ BitVec.ofNat 64 j < BitVec.ofNat 64 n := fun x => h (e.mp x)
          simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
      by_cases h : j < n
      · refine ⟨1, by rw [hcmp]; simp [bw, h], fun e => absurd e (by decide), fun _ _ => ?_⟩
        let s1 := decClockHOLFinite s
        have hj1 : s1.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 j))) := hj
        have hS1 : s1.locals.lookup lS = some (.val (.word S)) := by
          show s.locals.lookup lS = _; rw [hl lS (by decide)]; exact lS'
        have hadr : S + BitVec.ofNat 64 j <<< (3 : BitVec 64).toNat = S + BitVec.ofNat 64 (8 * j) := by
          rw [show (3 : BitVec 64).toNat = 3 from rfl, shl_ofNat _ _ (by omega)]
        have hA : (EV s1, (.op .add [vv lS, .shift .lsl (vv lGj) (.const 3)])) =
            some (.val (.word (S + BitVec.ofNat 64 (8 * j)))) := by
          rw [← hadr]; exact eval_add2 s1 _ _ _ _ (eval_vv s1 lS _ hS1) (eval_shl s1 _ _ _ (eval_vv s1 lGj _ hj1) (by decide))
        rw [seq_normal _ (store_word s1 _ _ _ 0 hA (eval_const s1 0) (by show s.memaddrs _; rw [hd]; exact hdom j h))]
        let s2 : PanSemStateFiniteExact 64 σ :=
          { s1 with memory := fun c => (if c = S + BitVec.ofNat 64 (8 * j) then HolWordLab.word 0 else s1.memory c) }
        have hj2 : s2.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 j))) := hj
        rw [ConsLoop.assign_local s2 lGj _ (BitVec.ofNat 64 (j + 1)) _
          (by rw [show BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 j + 1 by
                apply BitVec.eq_of_toNat_eq; simp]
              exact eval_add2 s2 _ _ _ _ (eval_vv s2 lGj _ hj2) (eval_const s2 1)) hj2]
        refine Or.inr ⟨rfl, j + 1, by omega, lookup_setVar_same _ _ _, fun j' hj' => ?_, fun c hc' => ?_, hd, hc, hg,
          hta, fun y hy => by rw [lookup_setVar_other _ _ hy]; exact hl y hy⟩
        · show (if S + BitVec.ofNat 64 (8 * j') = S + BitVec.ofNat 64 (8 * j) then _ else s.memory _) = _
          by_cases e : j' = j
          · subst e; simp
          · have hne : S + BitVec.ofNat 64 (8 * j') ≠ S + BitVec.ofNat 64 (8 * j) := by
              intro x; have := congrArg BitVec.toNat x
              rw [tn _ _ (by omega), tn _ _ (by omega)] at this; omega
            rw [ite_eq_right hne]; exact hz j' (by omega)
        · show (if c = S + BitVec.ofNat 64 (8 * j) then _ else s.memory c) = _
          rw [ite_eq_right (hc' j (by omega))]; exact hfr c (fun j' hj' => hc' j' (by omega))
      · have hjn' : j = n := by omega
        subst hjn'
        exact ⟨0, by rw [hcmp]; simp [bw, h], fun _ => ⟨⟨j, hjn, hj, hz, hfr, hd, hc, hg, hta, hl⟩, hj⟩,
          fun e => absurd rfl e⟩)
    u ⟨0, by omega, hj0, fun j' hj' => absurd hj' (by omega), fun c _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  rcases hloop with hs | ⟨hn', hq, hj⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hn', hq, hj⟩

/-! ## Re-inserting one row -/

def tmpG : List MlS := [lWh, lGs, lGv]

/-- The re-insert loop's invariant over the state `b` at its start: rows below `i` re-inserted into the
slots `sl` (live size `n`, home function at `b2` bits), memory outside the live slots as in `b`. -/
def GI {α : Type} [DecidableEq α] (b : PanSemStateFiniteExact 64 σ) (S : BitVec 64) (n b2 : Nat)
    (_enc : α → List (BitVec 64)) (kh : α → BitVec 64) (rows : List α) (s : PanSemStateFiniteExact 64 σ) : Prop :=
  s.memaddrs = b.memaddrs ∧ s.code = b.code ∧ s.globals = b.globals ∧ s.topAddr = b.topAddr ∧
  (∀ y, y ≠ lGj → y ∉ tmpG → s.locals.lookup y = b.locals.lookup y) ∧
  (∀ y, y ∈ tmpG → ∃ w, s.locals.lookup y = some (.val (.word w))) ∧
  ∃ i sl, i ≤ rows.length ∧ s.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 i))) ∧
    SlotsAt s S n sl (VTag.slotW kh rows) ∧ Inv (homeV kh b2) (rows.take i) sl n ∧
    (∀ c, (∀ j, j < n → c ≠ S + BitVec.ofNat 64 (8 * j)) → s.memory c = b.memory c)

theorem not_slotG (S R : BitVec 64) (n : Nat) (hSR : S.toNat + 8 * n ≤ R.toNat) (c : BitVec 64)
    (hc : R.toNat ≤ c.toNat) (j : Nat) (hj : j < n) : c ≠ S + BitVec.ofNat 64 (8 * j) := by
  intro e; have := congrArg BitVec.toNat e
  rw [tn _ _ (by have := c.isLt; omega)] at this; omega

theorem reinsBody_spec {α : Type} [DecidableEq α] (b : PanSemStateFiniteExact 64 σ) (g : VGeo)
    (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat)
    (hT : VT b enc rows ders slots g hu kh) (hnd : rows.Nodup) (n b2 : Nat) (hn : n = 2 ^ b2) (hb : b2 ≤ 32)
    (hSR : g.S.toNat + 8 * n ≤ g.R.toNat) (hcap : g.cap < 2 ^ 30) (h3 : 3 * rows.length ≤ 2 * g.cap)
    (lS' : b.locals.lookup lS = some (.val (.word g.S))) (lR' : b.locals.lookup lR = some (.val (.word g.R)))
    (lM' : b.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (n - 1)))))
    (lN' : b.locals.lookup lGn = some (.val (.word (BitVec.ofNat 64 rows.length))))
    (hX : ∀ i, i < rows.length → b.memory (VGrowTag.xa g rows.length i) = .word (VTag.slotW kh rows (i + 1)))
    (s : PanSemStateFiniteExact 64 σ) (hs : GI b g.S n b2 enc kh rows s) (i : Nat) (hi : i < rows.length)
    (hI : s.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 i)))) :
    Stop (evaluateHOLFiniteState s reinsBody).1 ∨ ((evaluateHOLFiniteState s reinsBody).1 = none ∧
      GI b g.S n b2 enc kh rows (evaluateHOLFiniteState s reinsBody).2 ∧
      (evaluateHOLFiniteState s reinsBody).2.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 (i + 1))))) := by
  obtain ⟨had, hcd, hgl, hta, hfr, htw, i0, sl, _, hI0, ⟨hlen, hsl⟩, hinv, hout⟩ := hs
  have hle := hT.le
  have hii : i = i0 := by
    rw [hI0] at hI; simp only [Option.some.injEq, ValueHOL.val.injEq, HolWordLab.word.injEq] at hI
    have := congrArg BitVec.toNat hI; simp at this; omega
  subst hii
  have lC_ := hT.layC; have lR_ := hT.layR; have lD_ := hT.layD; have lK_ := hT.layK
  have hpos : 0 < n := by rw [hn]; exact Nat.two_pow_pos _
  have hn32 : n ≤ 2 ^ 32 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  have hS : g.S.toNat + 8 * n < 2 ^ 64 := by omega
  obtain ⟨wh, hwh⟩ := htw lWh (by decide)
  obtain ⟨wj, hwj⟩ := htw lGs (by decide); obtain ⟨wv, hwv⟩ := htw lGv (by decide)
  have sR : s.locals.lookup lR = some (.val (.word g.R)) := by rw [hfr lR (by decide) (by decide)]; exact lR'
  have sN : s.locals.lookup lGn = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
    rw [hfr lGn (by decide) (by decide)]; exact lN'
  have hxt : (VGrowTag.xa g rows.length i).toNat = g.R.toNat + 16 * rows.length + 8 * i :=
    VGrowTag.xa_toNat hT rows.length i (by omega)
  have nsX : ∀ j, j < n → VGrowTag.xa g rows.length i ≠ g.S + BitVec.ofNat 64 (8 * j) := fun j hj =>
    not_slotG g.S g.R n hSR _ (by omega) j hj
  unfold reinsBody
  -- 1. the row's slot word, from its scratch word
  have e1 : (EV s, (.load .one (scatA (vv lGj)))) = some (.val (.word (VTag.slotW kh rows (i + 1)))) := by
    have := eval_load_word s _ _ (VGrowTag.eval_scatA s g rows.length i _ (by omega) (by omega) sR sN
      (eval_vv s lGj _ hI0)) (by rw [had]; exact VGrowTag.xa_dom hT _ _ (by omega))
    rw [hout _ (fun j hj => nsX j hj), hX i hi] at this; exact this
  rw [seq_normal _ (ConsLoop.assign_local s lWh _ _ _ e1 hwh)]
  let s5 := setVarHOLFinite lWh (.val (.word (VTag.slotW kh rows (i + 1)))) s
  have hh5 : s5.locals.lookup lWh = some (.val (.word (VTag.slotW kh rows (i + 1)))) := lookup_setVar_same _ _ _
  have lk5 : ∀ y, y ≠ lWh → s5.locals.lookup y = s.locals.lookup y := fun y h => lookup_setVar_other _ _ h
  -- 2. the home slot, from the tag
  let h := homeV kh b2 rows[i]
  have hh : h < n := by rw [hn]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hat0 : at_ n h 0 = h := by simp [at_, Nat.mod_eq_of_lt hh]
  have sM : s5.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (n - 1)))) := by
    rw [lk5 lM (by decide), hfr lM (by decide) (by decide)]; exact lM'
  have e6 : (EV s5, (.op .and [.shift .lsr (vv lWh) (.const 32), vv lM])) =
      some (.val (.word (BitVec.ofNat 64 (at_ n h 0)))) := by
    rw [eval_andV s5 _ _ _ _ (eval_shr s5 _ _ _ (eval_vv s5 lWh _ hh5) (by decide)) (eval_vv s5 lM _ sM), hat0, hn,
      show (32 : BitVec 64).toNat = 32 from rfl, VTag.slotW_some kh rows i hi,
      VGrowTag.tag_home _ _ _ (by omega) hb]; rfl
  rw [seq_normal _ (ConsLoop.assign_local s5 lGs _ _ wj e6 (by rw [lk5 lGs (by decide)]; exact hwj))]
  let s6 := setVarHOLFinite lGs (.val (.word (BitVec.ofNat 64 (at_ n h 0)))) s5
  have hsl6 : SlotsAt s6 g.S n sl (VTag.slotW kh rows) := ⟨hlen, hsl⟩
  have hat0n : at_ n h 0 < n := Nat.mod_lt _ hpos
  have sS6 : s6.locals.lookup lS = some (.val (.word g.S)) := by
    lk [s6]; rw [lk5 lS (by decide), hfr lS (by decide) (by decide)]; exact lS'
  have e7 : (EV s6, (.load .one slotG)) = some (.val (.word (VTag.slotW kh rows (sl.getD (at_ n h 0) 0)))) := by
    have := eval_load_word s6 _ _ (eval_slotG s6 g.S _ (by omega) sS6 (lookup_setVar_same _ _ _)) (hsl6.2 _ hat0n).1
    rw [(hsl6.2 _ hat0n).2.1] at this; exact this
  rw [seq_normal _ (ConsLoop.assign_local s6 lGv _ _ wv e7
    (by lk [s6]; rw [lk5 lGv (by decide)]; exact hwv))]
  let s7 := setVarHOLFinite lGv (.val (.word (VTag.slotW kh rows (sl.getD (at_ n h 0) 0)))) s6
  -- 3. walk to the first empty slot
  have hsl7 : SlotsAt s7 g.S n sl (VTag.slotW kh rows) := hsl6
  rcases walkLoop_spec s7 g.S n b2 h sl _ (fun v hv => VTag.slotW_eq_zero kh rows v hv) hn (by omega) hsl7 hS
      (by lk [s7]; exact sS6) (by lk [s7, s6]; exact sM)
      (by lk [s7, s6]) (lookup_setVar_same _ _ _) with hst | ⟨hn8, hWQ⟩
  · exact Or.inl (seq_stop _ _ _ hst)
  have e8 : evaluateHOLFiniteState s7 walkLoop = (none, (evaluateHOLFiniteState s7 walkLoop).2) := by rw [← hn8]
  rw [seq_normal _ e8]
  generalize (evaluateHOLFiniteState s7 walkLoop).2 = s8 at hWQ
  obtain ⟨hm8, hd8, hc8, hg8, ht8, hfr8, d, hdn, hj8, hd0, hprev, hgv8⟩ := hWQ
  -- 4. store the word there
  let jd := at_ n h d
  have hjd : jd < n := Nat.mod_lt _ hpos
  have sS8 : s8.locals.lookup lS = some (.val (.word g.S)) := by
    rw [hfr8 lS (by decide) (by decide)]; lk [s7]; exact sS6
  have hI8 : s8.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 i))) := by
    rw [hfr8 lGj (by decide) (by decide)]; lk [s7, s6]
    rw [lk5 lGj (by decide)]; exact hI0
  have hA8 := eval_slotG s8 g.S jd (by omega) sS8 hj8
  have hdom8 : s8.memaddrs (g.S + BitVec.ofNat 64 (8 * jd)) := by rw [hd8]; exact (hsl7.2 jd hjd).1
  have hWh8 : s8.locals.lookup lWh = some (.val (.word (VTag.slotW kh rows (i + 1)))) := by
    rw [hfr8 lWh (by decide) (by decide)]; lk [s7, s6]; exact hh5
  rw [seq_normal _ (store_word s8 _ _ _ _ hA8 (eval_vv s8 lWh _ hWh8) hdom8)]
  let s9 : PanSemStateFiniteExact 64 σ :=
    { s8 with memory := fun c => if c = g.S + BitVec.ofNat 64 (8 * jd) then .word (VTag.slotW kh rows (i + 1)) else s8.memory c }
  have hI9 : s9.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 i))) := hI8
  have e10 : (EV s9, (.op .add [vv lGj, .const 1])) = some (.val (.word (BitVec.ofNat 64 (i + 1)))) := by
    rw [eval_add2 s9 _ _ _ _ (eval_vv s9 lGj _ hI9) (eval_const s9 1)]
    congr 3; apply BitVec.eq_of_toNat_eq; simp
  rw [ConsLoop.assign_local s9 lGj _ _ _ e10 hI9]
  -- the new slots satisfy the invariant at `i + 1` rows
  have htl : (rows.take i).length = i := by simp; omega
  have hfe : firstEmpty sl n (homeV kh b2 rows[i]) n 0 = some d :=
    firstEmpty_of sl n h d n 0 (Nat.zero_le _) (by omega) hd0 (fun d' _ h2 => hprev d' h2)
  have hinv' := insert_inv (homeV kh b2) (rows.take i) sl n hinv rows[i] (not_mem_take rows i hi hnd) d hfe
  rw [htl, ← take_succ_eq rows i hi] at hinv'
  have hmem8 : ∀ c, s8.memory c = s.memory c := by
    intro c; rw [hm8]; rfl
  have hgetD : ∀ j, (sl.set jd (i + 1)).getD j 0 = if j = jd then i + 1 else sl.getD j 0 := by
    intro j
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases e : jd = j
    · subst e; simp [show jd < sl.length by omega]
    · simp [e, Ne.symm e]
  refine Or.inr ⟨rfl, ⟨?_, ?_, ?_, ?_, fun y h0 hy => ?_, fun y hy => ?_, i + 1, sl.set jd (i + 1), by omega,
    lookup_setVar_same _ _ _, ⟨by simp [hlen], fun j hj => ?_⟩, hinv', fun c hc => ?_⟩, lookup_setVar_same _ _ _⟩
  · show s8.memaddrs = _; rw [hd8]; exact had
  · show s8.code = _; rw [hc8]; exact hcd
  · show s8.globals = _; rw [hg8]; exact hgl
  · show s8.topAddr = _; rw [ht8]; exact hta
  · simp only [tmpG, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨y1, y5, y6⟩ := hy
    rw [lookup_setVar_other _ _ h0]; show s8.locals.lookup y = _
    rw [hfr8 y y5 y6]; lk [s7, s6]; rw [lk5 y y1]
    exact hfr y h0 (by simp only [tmpG, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨y1, y5, y6⟩)
  · rw [lookup_setVar_other _ _ (fun e => by subst e; revert hy; decide)]
    show ∃ w, s8.locals.lookup y = _
    by_cases ej : y = lGs
    · subst ej; exact ⟨_, hj8⟩
    by_cases ev : y = lGv
    · subst ev; exact hgv8
    simp only [tmpG, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨_, hWh8⟩
    · exact absurd rfl ej
    · exact absurd rfl ev
  · refine ⟨by show s8.memaddrs _; rw [hd8]; exact (hsl7.2 j hj).1, ?_, ?_⟩
    · show (if _ then _ else _) = _
      rw [hgetD j]
      split
      · rename_i e
        have := congrArg BitVec.toNat e
        rw [tn _ _ (by omega), tn _ _ (by omega)] at this
        rw [ite_eq_left (by omega)]
      · rename_i e
        rw [ite_eq_right (fun x => e (by rw [x])), hmem8]
        exact (hsl j hj).2.1
    · rw [hgetD j]; split
      · omega
      · exact (hsl j hj).2.2
  · show (if _ then _ else _) = _
    rw [ite_eq_right (hc jd hjd), hmem8]; exact hout c hc

theorem reinsLoop_spec {α : Type} [DecidableEq α] (b : PanSemStateFiniteExact 64 σ) (g : VGeo)
    (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat)
    (hT : VT b enc rows ders slots g hu kh) (hnd : rows.Nodup) (n b2 : Nat) (hn : n = 2 ^ b2) (hb : b2 ≤ 32)
    (hSR : g.S.toNat + 8 * n ≤ g.R.toNat) (hcap : g.cap < 2 ^ 30) (h3 : 3 * rows.length ≤ 2 * g.cap)
    (lS' : b.locals.lookup lS = some (.val (.word g.S))) (lR' : b.locals.lookup lR = some (.val (.word g.R)))
    (lM' : b.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (n - 1)))))
    (lN' : b.locals.lookup lGn = some (.val (.word (BitVec.ofNat 64 rows.length))))
    (hX : ∀ i, i < rows.length → b.memory (VGrowTag.xa g rows.length i) = .word (VTag.slotW kh rows (i + 1)))
    (s0 : PanSemStateFiniteExact 64 σ) (h0 : GI b g.S n b2 enc kh rows s0) :
    Stop (evaluateHOLFiniteState s0 reinsLoop).1 ∨ ((evaluateHOLFiniteState s0 reinsLoop).1 = none ∧
      GI b g.S n b2 enc kh rows (evaluateHOLFiniteState s0 reinsLoop).2 ∧
      (evaluateHOLFiniteState s0 reinsLoop).2.locals.lookup lGj =
        some (.val (.word (BitVec.ofNat 64 rows.length)))) := by
  have hle := hT.le
  unfold reinsLoop
  have hloop := while_stop (.cmp .lower (vv lGj) (vv lGn)) reinsBody
    (GI b g.S n b2 enc kh rows)
    (fun s => GI b g.S n b2 enc kh rows s ∧ s.locals.lookup lGj = some (.val (.word (BitVec.ofNat 64 rows.length))))
    (fun s hs => by
      obtain ⟨_, _, _, _, hfr, _, i, _, hi, hI, _⟩ := id hs
      have hN : s.locals.lookup lGn = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
        rw [hfr lGn (by decide) (by decide)]; exact lN'
      have hcmp : @evalHOLFinite 64 σ _ s (fun a => Classical.propDecidable (s.memaddrs a))
          (.cmp .lower (vv lGj) (vv lGn)) = some (.val (.word (bw (i < rows.length)))) := by
        simp only [evalHOLFinite]
        rw [ConsLoop.eval_cmp_of s .lower _ _ _ _ (eval_vv s lGj _ hI) (eval_vv s lGn _ hN)]
        have e : (BitVec.ofNat 64 i < BitVec.ofNat 64 rows.length) ↔ i < rows.length := by
          rw [BitVec.lt_def]; simp; omega
        by_cases h : i < rows.length
        · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
        · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 rows.length := fun x => h (e.mp x)
          simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
      by_cases h : i < rows.length
      · refine ⟨1, by rw [hcmp]; simp [bw, h], fun e => absurd e (by decide), fun _ _ => ?_⟩
        rcases reinsBody_spec b g enc rows ders slots hu hT hnd n b2 hn hb hSR hcap h3 lS' lR' lM' lN' hX
            (decClockHOLFinite s) hs i h hI with hst | ⟨hn', hri, -⟩
        · exact Or.inl hst
        · exact Or.inr ⟨hn', hri⟩
      · have hie : i = rows.length := by omega
        subst hie
        exact ⟨0, by rw [hcmp]; simp [bw], fun _ => ⟨hs, hI⟩, fun e => absurd rfl e⟩)
    s0 h0
  rcases hloop with hst | ⟨hn', hq, hj⟩
  · exact Or.inl hst
  · exact Or.inr ⟨hn', hq, hj⟩

/-- A table read at another live size: same rows, derived words, key heap, count and top; new slots. -/
theorem vt_relive {α : Type} {t u : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat} (b1 b2 : Nat)
    (hT : VT t enc rows ders slots (g.live b1) hu kh) (sl : List Nat)
    (hlay : g.S.toNat + 8 * 2 ^ b2 ≤ g.R.toNat) (hd : u.memaddrs = t.memaddrs)
    (hm : ∀ c, c = g.C ∨ c = g.C + 8 ∨ (g.R.toNat ≤ c.toNat ∧ c.toNat < g.R.toNat + 16 * rows.length) ∨
      g.D.toNat ≤ c.toNat → u.memory c = t.memory c)
    (hsl : ∀ j, j < 2 ^ b2 → ∃ v, sl[j]? = some v ∧ (v < 2 ^ 32 ∧ v ≤ rows.length) ∧
      u.memaddrs (g.S + BitVec.ofNat 64 (8 * j)) ∧ u.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word (VTag.slotW kh rows v)) :
    VT u enc rows ders sl (g.live b2) hu kh := by
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lC : g.C.toNat + 16 ≤ g.S.toNat := hT.layC
  have hule : hu ≤ g.kcap := hT.hu_le
  have hle : rows.length ≤ g.cap := hT.le
  refine ⟨hsl, fun i hi => ?_, hT.short, ⟨by rw [hd]; exact hT.cnt.1, by rw [hm _ (Or.inl rfl)]; exact hT.cnt.2⟩,
    ⟨by rw [hd]; exact hT.top.1, by rw [hm _ (Or.inr (Or.inl rfl))]; exact hT.top.2⟩, hT.hu_le, hT.dlen,
    fun i hi => ?_, hT.le, fun i hi => by rw [hd]; exact hT.room i hi, fun k hk => by rw [hd]; exact hT.hroom k hk,
    lC, hlay, lR, lD, lK⟩
  · obtain ⟨P, a1, a2, a3, a4, a5, a6, a7⟩ := hT.row i hi
    have a6' : g.KH.toNat ≤ P.toNat := a6
    have a7' : P.toNat + 8 * (enc rows[i]).length ≤ g.KH.toNat + 8 * hu := a7
    have e := tn g.R (16 * i) (by omega)
    have e8 : (g.R + BitVec.ofNat 64 (16 * i) + 8).toNat = g.R.toNat + 16 * i + 8 := by
      rw [tn8 _ (by omega), e]
    refine ⟨P, by rw [hd]; exact a1, by rw [hd]; exact a2, ?_, ?_, fun k hk => ⟨by rw [hd]; exact (a5 k hk).1, ?_⟩, a6, a7⟩
    · show u.memory (g.R + _) = _; rw [hm _ (Or.inr (Or.inr (Or.inl (by omega))))]; exact a3
    · show u.memory (g.R + _ + 8) = _; rw [hm _ (Or.inr (Or.inr (Or.inl (by omega))))]; exact a4
    · have ek := tn P (8 * k) (by omega)
      rw [hm _ (Or.inr (Or.inr (Or.inr (by omega))))]; exact (a5 k hk).2
  · obtain ⟨a1, a2, a3, a4⟩ := hT.der i hi
    have e := tn g.D (16 * i) (by omega)
    have e8 : (g.D + BitVec.ofNat 64 (16 * i) + 8).toNat = g.D.toNat + 16 * i + 8 := by rw [tn8 _ (by omega), e]
    refine ⟨by rw [hd]; exact a1, by rw [hd]; exact a2, ?_, ?_⟩
    · show u.memory (g.D + _) = _; rw [hm _ (Or.inr (Or.inr (Or.inr (by omega))))]; exact a3
    · show u.memory (g.D + _ + 8) = _; rw [hm _ (Or.inr (Or.inr (Or.inr (by omega))))]; exact a4

theorem tn16 (X : BitVec 64) (h : X.toNat + 16 < 2 ^ 64) : (X + 16).toNat = X.toNat + 16 := by
  rw [BitVec.toNat_add]; simp; omega

/-! ## The whole grow -/

/-- What `growV` leaves, relative to the state `t` at its start (locals outside `A` and `cm` as in `t`), at the
new live size `2^b2`. -/
def GPost {α : Type} [DecidableEq α] (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (enc : α → List (BitVec 64)) (kh : α → BitVec 64)
    (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (hu b2 : Nat) (A : List MlS)
    (s : PanSemStateFiniteExact 64 σ) : Prop :=
  (∃ sl, VT s enc rows ders sl (g.live b2) hu kh ∧ Inv (homeV kh b2) rows sl (2 ^ b2)) ∧
  s.memory (g.C + 16) = .word (BitVec.ofNat 64 (2 ^ b2 - 1)) ∧
  s.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b2 - 1)))) ∧
  (∀ y, y ≠ lM → y ∉ A → s.locals.lookup y = t.locals.lookup y) ∧
  s.memaddrs = t.memaddrs ∧ s.code = t.code ∧ s.globals = t.globals ∧ s.topAddr = t.topAddr ∧
  (∀ c, ¬ inR g c → s.memory c = t.memory c) ∧
  (∀ c, c = g.C ∨ c = g.C + 8 ∨ (g.R.toNat ≤ c.toNat ∧ c.toNat < g.R.toNat + 16 * rows.length) ∨
    g.D.toNat ≤ c.toNat → s.memory c = t.memory c)

theorem gpost_dec {α : Type} [DecidableEq α] (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (enc : α → List (BitVec 64)) {kh : α → BitVec 64}
    (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (hu b' : Nat) (A : List MlS) (x : MlS) (hx : x ≠ lM)
    (body : ProgHOL 64)
    (h : Stop (evaluateHOLFiniteState (setVarHOLFinite x (.val (.word 0)) t) body).1 ∨
      ((evaluateHOLFiniteState (setVarHOLFinite x (.val (.word 0)) t) body).1 = none ∧
        GPost (setVarHOLFinite x (.val (.word 0)) t) g enc kh rows ders hu b' (x :: A)
          (evaluateHOLFiniteState (setVarHOLFinite x (.val (.word 0)) t) body).2)) :
    Stop (evaluateHOLFiniteState t (.dec x .one (.const 0) body)).1 ∨
      ((evaluateHOLFiniteState t (.dec x .one (.const 0) body)).1 = none ∧
        GPost t g enc kh rows ders hu b' A (evaluateHOLFiniteState t (.dec x .one (.const 0) body)).2) := by
  rw [dec_word_eq t x (.const 0) 0 body (eval_const t 0)]
  rcases h with h | ⟨hn, ⟨sl, hT, hi⟩, hm, hM, hl, ha, hc, hg, ht, hfr, hfr2⟩
  · exact Or.inl h
  refine Or.inr ⟨hn, ⟨sl, vt_of_eq hT rfl rfl, hi⟩, hm, ?_, fun y hy hA => ?_, ha, hc, hg, ht, hfr, hfr2⟩
  · show (HolFiniteMapExact.resVarEq _ _).lookup lM = _
    rw [lookup_resVar_other _ _ _ _ (Ne.symm hx)]; exact hM
  · show (HolFiniteMapExact.resVarEq _ _).lookup y = _
    by_cases e : y = x
    · subst e; exact lookup_resVar_same _ _ _
    · rw [lookup_resVar_other _ _ _ _ e, hl y hy (by simp [e, hA])]; exact lookup_setVar_other _ _ e

/-- The new live exponent `maskStep` picks. -/
def gb (b' cap : Nat) : Nat := if 2 ^ (b' + 1) ≤ cap then b' + 2 else b' + 1

theorem maskStep_eval (u : PanSemStateFiniteExact 64 σ) (b' cap : Nat) (hb : b' + 1 ≤ 56) (hcap : cap < 2 ^ 30)
    (uM : u.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))))
    (uC : u.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 cap)))) :
    evaluateHOLFiniteState u maskStep = (none, setVarHOLFinite lM (.val (.word (BitVec.ofNat 64 (2 ^ gb b' cap - 1)))) u) := by
  have hp : 2 ^ (b' + 1) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hb
  have hp1 : 2 ^ (b' + 1) = 2 * 2 ^ b' := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (b' + 2) = 4 * 2 ^ b' := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ b' := Nat.two_pow_pos _
  have e1 : (EV u, (.op .add [.shift .lsl (vv lM) (.const 1), .const 1])) =
      some (.val (.word (BitVec.ofNat 64 (2 ^ (b' + 1) - 1)))) := by
    rw [eval_add2 u _ _ _ _ (eval_shl u _ _ _ (eval_vv u lM _ uM) (by decide)) (eval_const u 1),
      show (1 : BitVec 64).toNat = 1 from rfl, shl_ofNat _ _ (by omega)]
    congr 3; apply BitVec.eq_of_toNat_eq; simp; omega
  unfold maskStep
  rw [ite_word u _ _ _ _ (ConsLoop.eval_cmp_of u .lower _ _ _ _ e1 (eval_vv u lCap _ uC))]
  have e : (BitVec.ofNat 64 (2 ^ (b' + 1) - 1) < BitVec.ofNat 64 cap) ↔ 2 ^ (b' + 1) ≤ cap := by
    rw [BitVec.lt_def]; simp; omega
  by_cases h : 2 ^ (b' + 1) ≤ cap
  · have hs : 2 ^ (b' + 1) < 2 ^ 30 := by omega
    have hb30 : b' + 1 < 30 := by
      rcases Nat.lt_or_ge (b' + 1) 30 with h' | h'
      · exact h'
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h'; omega
    have hq : 2 ^ (b' + 2) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have e2 : (EV u, (.op .add [.shift .lsl (vv lM) (.const 2), .const 3])) =
        some (.val (.word (BitVec.ofNat 64 (2 ^ (b' + 2) - 1)))) := by
      rw [eval_add2 u _ _ _ _ (eval_shl u _ _ _ (eval_vv u lM _ uM) (by decide)) (eval_const u 3),
        show (2 : BitVec 64).toNat = 2 from rfl, shl_ofNat _ _ (by omega)]
      congr 3; apply BitVec.eq_of_toNat_eq; simp; omega
    have hw : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 (2 ^ (b' + 1) - 1))
        (BitVec.ofNat 64 cap) = true := by simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    simp only [hw, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    rw [ConsLoop.assign_local u lM _ _ _ e2 uM, gb, ite_eq_left h]
  · have hw : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .lower (BitVec.ofNat 64 (2 ^ (b' + 1) - 1))
        (BitVec.ofNat 64 cap) = false := by
      have : ¬ BitVec.ofNat 64 (2 ^ (b' + 1) - 1) < BitVec.ofNat 64 cap := fun x => h (e.mp x)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
    simp only [hw, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    rw [ConsLoop.assign_local u lM _ _ _ e1 uM, gb, ite_eq_right h]

theorem growV_spec {α : Type} [DecidableEq α] (t : PanSemStateFiniteExact 64 σ) (g : VGeo)
    (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu b' : Nat)
    (hT : VT t enc rows ders slots (g.live b') hu kh) (hinv : Inv (homeV kh b') rows slots (2 ^ b'))
    (hgn : g.n = 2 ^ g.b) (_hgb : g.b ≤ 56) (h2cap : 2 * g.cap ≤ g.n) (hbg : b' + 1 ≤ g.b)
    (hlive : 2 ^ b' ≤ 2 * g.cap) (h3 : 3 * rows.length ≤ 2 * g.cap)
    (hroomN : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)))
    (hlaySN : g.S.toNat + 8 * g.n ≤ g.R.toNat) (hlayC : g.C.toNat + 24 ≤ g.S.toNat)
    (hcap : g.cap < 2 ^ 30) (hC16 : t.memaddrs (g.C + 16))
    (lM' : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))))
    (lS' : t.locals.lookup lS = some (.val (.word g.S))) (lR' : t.locals.lookup lR = some (.val (.word g.R)))
    (lC' : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lN' : t.locals.lookup lGn = some (.val (.word (BitVec.ofNat 64 rows.length))))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap)))) :
    Stop (evaluateHOLFiniteState t growV).1 ∨ ((evaluateHOLFiniteState t growV).1 = none ∧
      ∃ b2, b' < b2 ∧ b2 ≤ g.b ∧ GPost t g enc kh rows ders hu b2 [] (evaluateHOLFiniteState t growV).2) := by
  have hnd := hinv.rows_nodup
  have hb31 : b' < 31 := by
    rcases Nat.lt_or_ge b' 31 with h | h
    · exact h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; omega
  have hbg2 : gb b' g.cap ≤ g.b ∧ b' < gb b' g.cap ∧ gb b' g.cap ≤ 32 := by
    unfold gb
    by_cases h : 2 ^ (b' + 1) ≤ g.cap
    · rw [ite_eq_left h]
      refine ⟨?_, by omega, ?_⟩
      · have hp2 : 2 ^ (b' + 2) = 2 * 2 ^ (b' + 1) := by rw [Nat.pow_succ]; omega
        rcases Nat.lt_or_ge (b' + 1) g.b with h' | h'
        · omega
        · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h'
          have := Nat.two_pow_pos (b' + 1)
          omega
      · rcases Nat.lt_or_ge (b' + 1) 30 with h' | h'
        · omega
        · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h'; omega
    · rw [ite_eq_right h]; exact ⟨hbg, by omega, by omega⟩
  suffices H : Stop (evaluateHOLFiniteState t growV).1 ∨ ((evaluateHOLFiniteState t growV).1 = none ∧
      GPost t g enc kh rows ders hu (gb b' g.cap) [] (evaluateHOLFiniteState t growV).2) by
    rcases H with H | ⟨h1, h2⟩
    · exact Or.inl H
    · exact Or.inr ⟨h1, _, hbg2.2.1, hbg2.1, h2⟩
  generalize hb2e : gb b' g.cap = b2 at hbg2
  obtain ⟨hb2g, hb2lt, hb32⟩ := hbg2
  have hb : b2 ≤ 56 := by omega
  have hpb : 2 ^ b2 ≤ g.n := by rw [hgn]; exact Nat.pow_le_pow_right (by decide) hb2g
  have hroom : ∀ j, j < 2 ^ b2 → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)) := fun j hj => hroomN j (by omega)
  have hlayS : g.S.toNat + 8 * 2 ^ b2 ≤ g.R.toNat := by omega
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lR_ : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have hle : rows.length ≤ g.cap := hT.le
  have hp1 : 0 < 2 ^ b' := Nat.two_pow_pos _
  have hn56 : 2 ^ b2 ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hb
  have hS : g.S.toNat + 8 * 2 ^ b2 < 2 ^ 64 := by omega
  have hpbb : 2 ^ b' ≤ 2 ^ b2 := Nat.pow_le_pow_right (by decide) (by omega)
  have hxt : ∀ i, i < rows.length → (VGrowTag.xa g rows.length i).toNat = g.R.toNat + 16 * rows.length + 8 * i :=
    fun i hi => VGrowTag.xa_toNat hT rows.length i (by show 16 * rows.length + 8 * i < 16 * g.cap; omega)
  unfold growV
  apply gpost_dec _ _ _ _ _ _ _ _ _ (by decide)
  apply gpost_dec _ _ _ _ _ _ _ _ _ (by decide)
  apply gpost_dec _ _ _ _ _ _ _ _ _ (by decide)
  apply gpost_dec _ _ _ _ _ _ _ _ _ (by decide)
  generalize hb0 : setVarHOLFinite lGv (.val (.word 0)) (setVarHOLFinite lGs (.val (.word 0))
    (setVarHOLFinite lGj (.val (.word 0)) (setVarHOLFinite lWh (.val (.word 0)) t))) = u0
  have hm0 : u0.memory = t.memory := by rw [← hb0]; rfl
  have hd0 : u0.memaddrs = t.memaddrs := by rw [← hb0]; rfl
  have hc0 : u0.code = t.code := by rw [← hb0]; rfl
  have hg0 : u0.globals = t.globals := by rw [← hb0]; rfl
  have ht0 : u0.topAddr = t.topAddr := by rw [← hb0]; rfl
  have hl0 : ∀ y, y ∉ lGj :: tmpG → u0.locals.lookup y = t.locals.lookup y := by
    intro y hy
    simp only [tmpG, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨y0, y1, y2, y3⟩ := hy
    rw [← hb0]; lk
  have hw0 : ∀ y, y ∈ lGj :: tmpG → u0.locals.lookup y = some (.val (.word 0)) := by
    intro y hy; rw [← hb0]
    simp only [tmpG, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> lk
  -- 0. save the slot words
  rcases VGrowTag.scatLoop_spec u0 g enc rows ders slots hu b' (vt_of_eq hT hm0 hd0) hinv (by omega) h3 hcap
      (by rw [hl0 _ (by decide)]; exact lS') (by rw [hl0 _ (by decide)]; exact lR')
      (by rw [hl0 _ (by decide)]; exact lM') (by rw [hl0 _ (by decide)]; exact lN')
      (hw0 lGj (by decide)) ⟨0, hw0 lWh (by decide)⟩ with hst | ⟨hnS, hSQ⟩
  · exact Or.inl (seq_stop _ _ _ hst)
  have eS : evaluateHOLFiniteState u0 scatLoop = (none, (evaluateHOLFiniteState u0 scatLoop).2) := by rw [← hnS]
  rw [seq_normal _ eS]
  generalize (evaluateHOLFiniteState u0 scatLoop).2 = ua at hSQ
  obtain ⟨hda, hca, hga, hta, hla, ⟨wa, hwa⟩, ⟨ja, hja⟩, hXa, hfra⟩ := hSQ
  rw [seq_normal _ (ConsLoop.assign_local ua lGj (.const 0) 0 _ (eval_const ua 0) hja)]
  let ub := setVarHOLFinite lGj (.val (.word 0)) ua
  have hlb : ∀ y, y ∉ lGj :: tmpG → ub.locals.lookup y = t.locals.lookup y := by
    intro y hy
    have h1 : y ≠ lGj := fun e => hy (by rw [e]; exact List.mem_cons_self)
    have h2 : y ≠ lWh := fun e => hy (by rw [e]; simp [tmpG])
    rw [lookup_setVar_other _ _ h1, hla y h1 h2, hl0 y hy]
  -- 1. the new mask
  have uM : ub.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))) := by
    rw [hlb _ (by decide)]; exact lM'
  have uC : ub.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))) := by
    rw [hlb _ (by decide)]; exact lcap
  have eMs : evaluateHOLFiniteState ub maskStep = (none, setVarHOLFinite lM (.val (.word (BitVec.ofNat 64 (2 ^ b2 - 1)))) ub) := by
    rw [maskStep_eval ub b' g.cap (by omega) hcap uM uC, hb2e]
  rw [seq_normal _ eMs]
  let u1 := setVarHOLFinite lM (.val (.word (BitVec.ofNat 64 (2 ^ b2 - 1)))) ub
  -- 2. the mask word
  have u1C : u1.locals.lookup lC0 = some (.val (.word g.C)) := by lk [u1]; rw [hlb _ (by decide)]; exact lC'
  rw [seq_normal _ (store_word u1 _ _ (g.C + 16) _ (eval_add2 u1 _ _ _ _ (eval_vv u1 lC0 _ u1C) (eval_const u1 16))
    (eval_vv u1 lM _ (lookup_setVar_same _ _ _)) (by show ua.memaddrs _; rw [hda, hd0]; exact hC16))]
  let u2 : PanSemStateFiniteExact 64 σ :=
    { u1 with memory := fun c => if c = g.C + 16 then .word (BitVec.ofNat 64 (2 ^ b2 - 1)) else u1.memory c }
  -- 3. zero the new live range
  have hC16t : (g.C + 16).toNat = g.C.toNat + 16 := tn16 _ (by omega)
  have hC16S : ∀ j, j < 2 ^ b2 → g.C + 16 ≠ g.S + BitVec.ofNat 64 (8 * j) := by
    intro j hj e; have := congrArg BitVec.toNat e
    rw [hC16t, tn _ _ (by omega)] at this; omega
  have u2S : u2.locals.lookup lS = some (.val (.word g.S)) := by
    show u1.locals.lookup lS = _; lk [u1]; rw [hlb _ (by decide)]; exact lS'
  rcases zeroLoop_spec u2 g.S (2 ^ b2) (by omega) (Nat.two_pow_pos _) hS
      (fun j hj => by show ua.memaddrs _; rw [hda, hd0]; exact hroom j hj) u2S
      (by show u1.locals.lookup lM = _; exact lookup_setVar_same _ _ _)
      (by show u1.locals.lookup lGj = _; lk [u1, ub]) with hst | ⟨hn3, hZ, hj3⟩
  · exact Or.inl (seq_stop _ _ _ hst)
  have e3 : evaluateHOLFiniteState u2 zeroLoop = (none, (evaluateHOLFiniteState u2 zeroLoop).2) := by rw [← hn3]
  rw [seq_normal _ e3]
  generalize (evaluateHOLFiniteState u2 zeroLoop).2 = u3 at hZ hj3
  obtain ⟨jz, hjz, hjz', hz3, hfr3, hd3, hc3, hg3, ht3, hl3⟩ := hZ
  have hjzn : jz = 2 ^ b2 := by
    rw [hjz'] at hj3; simp only [Option.some.injEq, ValueHOL.val.injEq, HolWordLab.word.injEq] at hj3
    have := congrArg BitVec.toNat hj3; simp at this; omega
  subst hjzn
  -- 4. re-insert the rows
  rw [seq_normal _ (ConsLoop.assign_local u3 lGj (.const 0) 0 _ (eval_const u3 0) hj3)]
  let u4 := setVarHOLFinite lGj (.val (.word 0)) u3
  have hd4 : u4.memaddrs = t.memaddrs := by show u3.memaddrs = _; rw [hd3]; show ua.memaddrs = _; rw [hda, hd0]
  -- memory of `u4`: the new slots, the mask word, the scratch words, the rest as in `t`
  have hm4a : ∀ c, c ≠ g.C + 16 → (∀ j, j < 2 ^ b2 → c ≠ g.S + BitVec.ofNat 64 (8 * j)) →
      u4.memory c = ua.memory c := by
    intro c h1 h2
    show u3.memory c = _; rw [hfr3 c h2]; show (if c = g.C + 16 then _ else _) = _; rw [ite_eq_right h1]; rfl
  have hm4 : ∀ c, c ≠ g.C + 16 → (∀ j, j < 2 ^ b2 → c ≠ g.S + BitVec.ofNat 64 (8 * j)) →
      (∀ i, i < rows.length → c ≠ VGrowTag.xa g rows.length i) → u4.memory c = t.memory c := by
    intro c h1 h2 h3'
    rw [hm4a c h1 h2, hfra c h3', hm0]
  have hX4 : ∀ i, i < rows.length → u4.memory (VGrowTag.xa g rows.length i) = .word (VTag.slotW kh rows (i + 1)) := by
    intro i hi
    rw [hm4a _ (fun e => by have := congrArg BitVec.toNat e; rw [hC16t, hxt i hi] at this; omega)
      (fun j hj => not_slotG g.S g.R (2 ^ b2) hlayS _ (by rw [hxt i hi]; omega) j hj), hXa i hi]
  have hz4 : ∀ j, j < 2 ^ b2 → u4.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word 0 := hz3
  have hl4 : ∀ y, y ≠ lGj → y ≠ lM → y ∉ tmpG → u4.locals.lookup y = t.locals.lookup y := by
    intro y h1 h2 h3'
    rw [lookup_setVar_other _ _ h1, hl3 y h1]; show u1.locals.lookup y = _
    rw [lookup_setVar_other _ _ h2, hlb y (by simp only [List.mem_cons, not_or]; exact ⟨h1, h3'⟩)]
  -- facts about `t`'s table addresses
  have hnotS : ∀ c, c = g.C ∨ c = g.C + 8 ∨ (g.R.toNat ≤ c.toNat ∧ c.toNat < g.R.toNat + 16 * rows.length) ∨
      g.D.toNat ≤ c.toNat →
      c ≠ g.C + 16 ∧ (∀ j, j < 2 ^ b2 → c ≠ g.S + BitVec.ofNat 64 (8 * j)) ∧
        ∀ i, i < rows.length → c ≠ VGrowTag.xa g rows.length i := by
    intro c hc
    have hct : c.toNat < 2 ^ 64 := c.isLt
    refine ⟨?_, fun j hj e => ?_, fun i hi e => ?_⟩
    · rcases hc with rfl | rfl | hc | hc
      · intro e; have := congrArg BitVec.toNat e; rw [hC16t] at this; omega
      · intro e; have := congrArg BitVec.toNat e; rw [tn8 _ (by omega), hC16t] at this; omega
      · intro e; have := congrArg BitVec.toNat e; rw [hC16t] at this; omega
      · intro e; have := congrArg BitVec.toNat e; rw [hC16t] at this; omega
    · have := congrArg BitVec.toNat e; rw [tn _ _ (by omega)] at this
      rcases hc with rfl | rfl | hc | hc
      · omega
      · rw [tn8 _ (by omega)] at this; omega
      · omega
      · omega
    · have := congrArg BitVec.toNat e; rw [hxt i hi] at this
      rcases hc with rfl | rfl | hc | hc
      · omega
      · rw [tn8 _ (by omega)] at this; omega
      · omega
      · omega
  have hT4 : VT u4 enc rows ders (List.replicate (2 ^ b') 0) (g.live b') hu kh := by
    refine vt_relive b' b' hT _ (by omega) hd4 (fun c hc => hm4 c (hnotS c hc).1 (hnotS c hc).2.1 (hnotS c hc).2.2) ?_
    intro j hj
    refine ⟨0, by simp [hj], by omega, by rw [hd4]; exact hroom j (by omega), ?_⟩
    rw [hz4 j (by omega)]; rfl
  have u4S : u4.locals.lookup lS = some (.val (.word g.S)) := by
    rw [hl4 lS (by decide) (by decide) (by decide)]; exact lS'
  have u4R : u4.locals.lookup lR = some (.val (.word g.R)) := by
    rw [hl4 lR (by decide) (by decide) (by decide)]; exact lR'
  have u4M : u4.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b2 - 1)))) := by
    lk [u4]; rw [hl3 lM (by decide)]; exact lookup_setVar_same _ _ _
  have u4N : u4.locals.lookup lGn = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
    rw [hl4 lGn (by decide) (by decide) (by decide)]; exact lN'
  have hGI0 : GI u4 g.S (2 ^ b2) b2 enc kh rows u4 := by
    refine ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun y hy => ?_, 0, List.replicate (2 ^ b2) 0,
      Nat.zero_le _, lookup_setVar_same _ _ _, ⟨by simp, fun j hj => ⟨by rw [hd4]; exact hroom j hj, ?_, ?_⟩⟩, ?_,
      fun _ _ => rfl⟩
    · have hne : y ≠ lGj := fun e => by subst e; revert hy; decide
      rw [lookup_setVar_other _ _ hne, hl3 y hne]; show ∃ w, u1.locals.lookup y = _
      rw [lookup_setVar_other _ _ (fun e => by subst e; revert hy; decide)]
      show ∃ w, ub.locals.lookup y = _
      rw [lookup_setVar_other _ _ hne]
      simp only [tmpG, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨_, hwa⟩
      · rw [hla _ (by decide) (by decide)]; exact ⟨_, hw0 lGs (by decide)⟩
      · rw [hla _ (by decide) (by decide)]; exact ⟨_, hw0 lGv (by decide)⟩
    · rw [hz4 j hj]; simp [hj]
    · simp [hj]
    · rw [List.take_zero]
      exact inv_zero _ _ (Nat.two_pow_pos _) (fun a => Nat.mod_lt _ (Nat.two_pow_pos _))
  rcases reinsLoop_spec u4 (g.live b') enc rows ders _ hu hT4 hnd (2 ^ b2) b2 rfl hb32 hlayS hcap h3
      u4S u4R u4M u4N hX4 u4 hGI0 with hst | ⟨hn5, hG, hj5⟩
  · exact Or.inl hst
  generalize (evaluateHOLFiniteState u4 reinsLoop).2 = u5 at hG hj5
  obtain ⟨hd5, hc5, hg5, ht5, hfr5, -, i5, sl, hi5le, hi5, ⟨hlen, hsl⟩, hinv5, hout5⟩ := hG
  have hie : i5 = rows.length := by
    rw [hi5] at hj5; simp only [Option.some.injEq, ValueHOL.val.injEq, HolWordLab.word.injEq] at hj5
    have := congrArg BitVec.toNat hj5; simp at this; omega
  subst hie
  rw [List.take_length] at hinv5
  have hm5 : ∀ c, c ≠ g.C + 16 → (∀ j, j < 2 ^ b2 → c ≠ g.S + BitVec.ofNat 64 (8 * j)) →
      (∀ i, i < rows.length → c ≠ VGrowTag.xa g rows.length i) → u5.memory c = t.memory c :=
    fun c h1 h2 h3' => by rw [hout5 c h2]; exact hm4 c h1 h2 h3'
  refine Or.inr ⟨hn5, ⟨sl, ?_, hinv5⟩, ?_, ?_, fun y hy hA => ?_, by rw [hd5, hd4, hd0],
    by rw [hc5]; show u3.code = _; rw [hc3]; show ua.code = _; rw [hca, hc0],
    by rw [hg5]; show u3.globals = _; rw [hg3]; show ua.globals = _; rw [hga, hg0],
    by rw [ht5]; show u3.topAddr = _; rw [ht3]; show ua.topAddr = _; rw [hta, ht0],
    fun c hc => ?_, fun c hc => by rw [hm5 c (hnotS c hc).1 (hnotS c hc).2.1 (hnotS c hc).2.2, hm0]⟩
  · refine vt_relive b' b2 hT sl hlayS (by rw [hd5, hd4])
      (fun c hc => hm5 c (hnotS c hc).1 (hnotS c hc).2.1 (hnotS c hc).2.2) ?_
    intro j hj
    obtain ⟨a1, a2, a3⟩ := hsl j hj
    have hg : sl[j]? = some (sl.getD j 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    refine ⟨sl.getD j 0, hg, ⟨a3, ?_⟩, a1, a2⟩
    rcases Nat.eq_zero_or_pos (sl.getD j 0) with h0 | h0
    · omega
    · obtain ⟨k, hk⟩ : ∃ k, sl.getD j 0 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
      have := hinv5.named j k (by rw [hg, hk]); omega
  · rw [hout5 _ hC16S]; show u3.memory _ = _; rw [hfr3 _ hC16S]; show (if _ = _ then _ else _) = _; simp
  · rw [hfr5 lM (by decide) (by decide)]; exact u4M
  · -- `A = [lGv, lGs, lGj, lWh]`
    have hy' : y ∉ lGj :: tmpG := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hA
      obtain ⟨a1, a2, a3, a4⟩ := hA
      simp only [tmpG, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨a3, a4, a2, a1⟩
    have h1 : y ≠ lGj := fun e => hy' (by rw [e]; exact List.mem_cons_self)
    have h3' : y ∉ tmpG := fun e => hy' (List.mem_cons_of_mem _ e)
    rw [hfr5 y h1 h3', hl4 y h1 hy h3', ← hl0 y hy']
  · have hc1 : c ≠ g.C + 16 := fun e => hc (by rw [e, inR, hC16t]; constructor <;> omega)
    have hc2 : ∀ j, j < 2 ^ b2 → c ≠ g.S + BitVec.ofNat 64 (8 * j) := fun j hj e => hc (by
      rw [e, inR, tn _ _ (by omega)]; constructor <;> omega)
    have hc3 : ∀ i, i < rows.length → c ≠ VGrowTag.xa g rows.length i := fun i hi e => hc (by
      rw [e, inR, hxt i hi]; constructor <;> omega)
    rw [hm5 c hc1 hc2 hc3, hm0]

theorem gpost_restore {α : Type} [DecidableEq α] (t : PanSemStateFiniteExact 64 σ) (g : VGeo)
    (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (hu b' : Nat) (x : MlS)
    (hx : x ≠ lM) (v : BitVec 64) (s : PanSemStateFiniteExact 64 σ)
    (h : GPost (setVarHOLFinite x (.val (.word v)) t) g enc kh rows ders hu b' [] s) :
    GPost t g enc kh rows ders hu b' [] { s with locals := HolFiniteMapExact.resVarEq s.locals (x, t.locals.lookup x) } := by
  obtain ⟨⟨sl, hT, hi⟩, hm, hM, hl, ha, hc, hg, ht, hfr, hfr2⟩ := h
  refine ⟨⟨sl, vt_of_eq hT rfl rfl, hi⟩, hm, ?_, fun y hy _ => ?_, ha, hc, hg, ht, hfr, hfr2⟩
  · show (HolFiniteMapExact.resVarEq _ _).lookup lM = _
    rw [lookup_resVar_other _ _ _ _ (Ne.symm hx)]; exact hM
  · show (HolFiniteMapExact.resVarEq _ _).lookup y = _
    by_cases e : y = x
    · subst e; exact lookup_resVar_same _ _ _
    · rw [lookup_resVar_other _ _ _ _ e, hl y hy (List.not_mem_nil)]; exact lookup_setVar_other _ _ e

/-- The live part of one tier's table representation, at live size `2^b'`. -/
def LiveT {α : Type} [DecidableEq α] (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (g : VGeo)
    (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu b' : Nat)
    (kh : α → BitVec 64 := khD enc) : Prop :=
  g.b0 ≤ b' ∧ b' ≤ g.b ∧ VT t enc rows ders slots (g.live b') hu kh ∧ Inv (homeV kh b') rows slots (2 ^ b') ∧
  t.memaddrs (g.C + 16) ∧ t.memory (g.C + 16) = .word (BitVec.ofNat 64 (2 ^ b' - 1))

/-- A growable table's static geometry: the band of `2^b` slots, room for twice the rows, the mask word. -/
def GeoOK (g : VGeo) : Prop :=
  g.n = 2 ^ g.b ∧ g.b ≤ 56 ∧ 2 * g.cap ≤ g.n ∧ g.C.toNat + 24 ≤ g.S.toNat ∧ g.S.toNat + 8 * g.n ≤ g.R.toNat

/-- The state unchanged (locals included). -/
def Same (t s : PanSemStateFiniteExact 64 σ) : Prop :=
  s.memory = t.memory ∧ s.memaddrs = t.memaddrs ∧ s.code = t.code ∧ s.globals = t.globals ∧
  s.topAddr = t.topAddr ∧ ∀ y, s.locals.lookup y = t.locals.lookup y

/-- What `growChk` leaves: the state as it was, or the table at a larger live size `2^b2`, `b2 ≤ b`. -/
theorem growChk_spec {α : Type} [DecidableEq α] (t : PanSemStateFiniteExact 64 σ) (g : VGeo)
    (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu b' : Nat)
    (hgeo : GeoOK g) (hcap : g.cap < 2 ^ 30) (hL : LiveT t enc g rows ders slots hu b' kh)
    (hroom : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)))
    (lM' : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))))
    (lS' : t.locals.lookup lS = some (.val (.word g.S))) (lR' : t.locals.lookup lR = some (.val (.word g.R)))
    (lC' : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap)))) :
    Stop (evaluateHOLFiniteState t growChk).1 ∨ ((evaluateHOLFiniteState t growChk).1 = none ∧
      (Same t (evaluateHOLFiniteState t growChk).2 ∨
       (∃ b2, b' < b2 ∧ b2 ≤ g.b ∧ GPost t g enc kh rows ders hu b2 [] (evaluateHOLFiniteState t growChk).2))) := by
  obtain ⟨hn, hb, h2cap, hlayC, hlayS⟩ := hgeo
  obtain ⟨hb0, hbb, hT, hinv, hC16d, hC16⟩ := hL
  have hle : rows.length ≤ g.cap := hT.le
  have hcnt : t.memaddrs g.C ∧ t.memory g.C = .word (BitVec.ofNat 64 rows.length) := hT.cnt
  have hld : (EV t, (.load .one (vv lC0))) = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
    rw [eval_load_word t _ _ (eval_vv t lC0 _ lC') hcnt.1, hcnt.2]
  unfold growChk
  rw [dec_word_eq t lGn _ _ _ hld]
  let t1 := setVarHOLFinite lGn (.val (.word (BitVec.ofNat 64 rows.length))) t
  have same : Same t { t1 with locals := HolFiniteMapExact.resVarEq t1.locals (lGn, t.locals.lookup lGn) } := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun y => ?_⟩
    show (HolFiniteMapExact.resVarEq _ _).lookup y = _
    by_cases e : y = lGn
    · subst e; exact lookup_resVar_same _ _ _
    · rw [lookup_resVar_other _ _ _ _ e]; exact lookup_setVar_other _ _ e
  have c1 : (EV t1, (.cmp .lower (vv lGn) (vv lCap))) = some (.val (.word (bw (rows.length < g.cap)))) := by
    rw [ConsLoop.eval_cmp_of t1 .lower _ _ _ _ (eval_vv t1 lGn _ (lookup_setVar_same _ _ _))
      (eval_vv t1 lCap _ (by lk [t1]; exact lcap))]
    have e : (BitVec.ofNat 64 rows.length < BitVec.ofNat 64 g.cap) ↔ rows.length < g.cap := by
      rw [BitVec.lt_def]; simp; omega
    by_cases h : rows.length < g.cap
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    · have : ¬ BitVec.ofNat 64 rows.length < BitVec.ofNat 64 g.cap := fun x => h (e.mp x)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  rw [ite_word t1 _ _ _ _ c1]
  by_cases hc1' : ¬ rows.length < g.cap
  · simp only [bw, hc1', ↓reduceIte, ne_eq, not_true_eq_false, skip_evalV]
    exact Or.inr ⟨by first | rfl | trivial, Or.inl same⟩
  have hc1 : rows.length < g.cap := by omega
  simp only [bw, hc1, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
  have hp : 2 ^ b' ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp1 : 0 < 2 ^ b' := Nat.two_pow_pos _
  have c2 : (EV t1, (.cmp .lower (vv lM) (.op .add [.shift .lsl (vv lGn) (.const 1), .const 1]))) =
      some (.val (.word (bw (2 ^ b' - 1 < 2 * rows.length + 1)))) := by
    have e2 : (EV t1, (.op .add [.shift .lsl (vv lGn) (.const 1), .const 1])) =
        some (.val (.word (BitVec.ofNat 64 (2 * rows.length + 1)))) := by
      rw [eval_add2 t1 _ _ _ _ (eval_shl t1 _ _ _ (eval_vv t1 lGn _ (lookup_setVar_same _ _ _)) (by decide))
        (eval_const t1 1), show (1 : BitVec 64).toNat = 1 from rfl, shl_ofNat _ _ (by omega)]
      congr 3; apply BitVec.eq_of_toNat_eq; simp <;> omega
    rw [ConsLoop.eval_cmp_of t1 .lower _ _ _ _ (eval_vv t1 lM _ (by lk [t1]; exact lM')) e2]
    have e : (BitVec.ofNat 64 (2 ^ b' - 1) < BitVec.ofNat 64 (2 * rows.length + 1)) ↔
        2 ^ b' - 1 < 2 * rows.length + 1 := by
      rw [BitVec.lt_def]; simp; omega
    by_cases h : 2 ^ b' - 1 < 2 * rows.length + 1
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    · have : ¬ BitVec.ofNat 64 (2 ^ b' - 1) < BitVec.ofNat 64 (2 * rows.length + 1) := fun x => h (e.mp x)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  rw [ite_word t1 _ _ _ _ c2]
  by_cases hc2' : ¬ 2 ^ b' - 1 < 2 * rows.length + 1
  · simp only [bw, hc2', ↓reduceIte, ne_eq, not_true_eq_false, skip_evalV]
    exact Or.inr ⟨by first | rfl | trivial, Or.inl same⟩
  have hc2 : 2 ^ b' - 1 < 2 * rows.length + 1 := by omega
  simp only [bw, hc2, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
  have c3 : (EV t1, (.cmp .lower (.shift .lsl (vv lCap) (.const 1)) (.op .add [.shift .lsl (vv lGn) (.const 1), vv lGn]))) =
      some (.val (.word (bw (2 * g.cap < 3 * rows.length)))) := by
    have e1 : (EV t1, (.shift .lsl (vv lCap) (.const 1))) = some (.val (.word (BitVec.ofNat 64 (2 * g.cap)))) := by
      rw [eval_shl t1 _ _ _ (eval_vv t1 lCap _ (by lk [t1]; exact lcap)) (by decide),
        show (1 : BitVec 64).toNat = 1 from rfl, shl_ofNat _ _ (by omega)]
    have e2 : (EV t1, (.op .add [.shift .lsl (vv lGn) (.const 1), vv lGn])) =
        some (.val (.word (BitVec.ofNat 64 (3 * rows.length)))) := by
      rw [eval_add2 t1 _ _ _ _ (eval_shl t1 _ _ _ (eval_vv t1 lGn _ (lookup_setVar_same _ _ _)) (by decide))
        (eval_vv t1 lGn _ (lookup_setVar_same _ _ _)), show (1 : BitVec 64).toNat = 1 from rfl, shl_ofNat _ _ (by omega)]
      have : rows.length < 2 ^ 30 := by omega
      congr 3; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ConsLoop.eval_cmp_of t1 .lower _ _ _ _ e1 e2]
    have e : (BitVec.ofNat 64 (2 * g.cap) < BitVec.ofNat 64 (3 * rows.length)) ↔ 2 * g.cap < 3 * rows.length := by
      have : rows.length < 2 ^ 30 := by omega
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    by_cases h : 2 * g.cap < 3 * rows.length
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    · have : ¬ BitVec.ofNat 64 (2 * g.cap) < BitVec.ofNat 64 (3 * rows.length) := fun x => h (e.mp x)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  rw [ite_word t1 _ _ _ _ c3]
  by_cases hc3' : 2 * g.cap < 3 * rows.length
  · simp only [bw, hc3', ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true, skip_evalV]
    exact Or.inr ⟨by first | rfl | trivial, Or.inl same⟩
  simp only [bw, hc3', ↓reduceIte, ne_eq, not_true_eq_false]
  have hbg : b' + 1 ≤ g.b := by
    rcases Nat.lt_or_ge b' g.b with h | h
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; omega
  have hpb : 2 ^ (b' + 1) ≤ 2 ^ g.b := Nat.pow_le_pow_right (by decide) hbg
  rcases growV_spec t1 g enc rows ders slots hu b' (vt_of_eq hT rfl rfl) hinv hn hb h2cap hbg (by omega) (by omega)
      hroom hlayS hlayC hcap hC16d (by lk [t1]; exact lM') (by lk [t1]; exact lS')
      (by lk [t1]; exact lR') (by lk [t1]; exact lC') (lookup_setVar_same _ _ _) (by lk [t1]; exact lcap) with
    hs | ⟨hn', b2, hlt, hb2, hG⟩
  · exact Or.inl hs
  exact Or.inr ⟨hn', Or.inr ⟨b2, hlt, hb2, gpost_restore t g enc rows ders hu b2 lGn (by decide) _ _ hG⟩⟩

def internVGEH (hm : Bool) (E1 : Option (ExpHOL 64)) : ProgHOL 64 := .seq growChk (internVEH hm E1)

def internVGE (E1 : Option (ExpHOL 64)) : ProgHOL 64 := internVGEH false E1

def internVG : ProgHOL 64 := internVGE none

/-- What `internVG` guarantees: `internV`'s result at some live size. -/
def VResG {α ι δ : Type} [BEq α] [Hashable α] [DecidableEq α] (t : PanSemStateFiniteExact 64 σ)
    (enc : α → List (BitVec 64)) (kh : α → BitVec 64) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (tb : Tbl α ι δ) (g : VGeo) (x : α) (d : δ)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  Stop r.1 ∨
    (r.1 = some (.returned (.val (.word (hwd (tierInt tb x d mkI).2)))) ∧
      ∃ rows' ders' slots' hu' b'', LiveT r.2 enc g rows' ders' slots' hu' b'' kh ∧
        TblRel (tierInt tb x d mkI).1 rows' mkI ∧ (tierInt tb x d mkI).1.der.toList.map dW = ders' ∧
        r.2.code = t.code ∧ r.2.globals = t.globals ∧ r.2.memaddrs = t.memaddrs ∧ r.2.topAddr = t.topAddr ∧
        ∀ c, ¬ inR g c → r.2.memory c = t.memory c)

theorem vresG_locals {α ι δ : Type} [BEq α] [Hashable α] [DecidableEq α] {t : PanSemStateFiniteExact 64 σ}
    {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {dW : δ → BitVec 64 × BitVec 64}
    {hwd : ι → BitVec 64} {mkI : Nat → ι} {tb : Tbl α ι δ} {g : VGeo} {x : α} {d : δ}
    {r1 : Option (PanSemResultExact 64)} {st : PanSemStateFiniteExact 64 σ} (L : HolFiniteMapExact MlS (ValueHOL 64))
    (h : VResG t enc kh dW hwd mkI tb g x d (r1, st)) : VResG t enc kh dW hwd mkI tb g x d (r1, { st with locals := L }) := by
  rcases h with h | ⟨hr, rows', ders', slots', hu', b'', ⟨a1, a2, hT, hi, a5, a6⟩, hrel, hd, c1, c2, c3, c4, c5⟩
  · exact Or.inl h
  · exact Or.inr ⟨hr, rows', ders', slots', hu', b'', ⟨a1, a2, vt_of_eq hT rfl rfl, hi, a5, a6⟩, hrel, hd,
      c1, c2, c3, c4, c5⟩

theorem internVGEH_spec {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (b' : Nat) (x : α) (d : δ) (K : BitVec 64)
    (hgeo : GeoOK g) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hL : LiveT t enc g rows ders slots hu b' kh) (hroom : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)))
    (hrel : TblRel tb rows mkI) (hder : tb.der.toList.map dW = ders)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : KOut g hu K (enc x).length)
    (lK' : t.locals.lookup lK = some (.val (.word K)))
    (ll : t.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc x).length))))
    (lm : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))))
    (ls : t.locals.lookup lS = some (.val (.word g.S))) (lr : t.locals.lookup lR = some (.val (.word g.R)))
    (lc : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))))
    (ld : t.locals.lookup lD = some (.val (.word g.D)))
    (E1 : Option (ExpHOL 64)) (ldv : PreOK E1 t (dW d).1)
    (ldv2 : t.locals.lookup lDv2 = some (.val (.word (dW d).2)))
    (lke : t.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lhb : t.locals.lookup lHb = some (.val (.word base))) (hm : Bool) (lhx : HxOK hm t (enc x) (kh x)) :
    VResG t enc kh dW hwd mkI tb g x d (evaluateHOLFiniteState t (internVGEH hm E1)) := by
  have hgeo' := hgeo
  obtain ⟨hn, hb, h2cap, hlayC, hlayS⟩ := hgeo'
  have hL' := hL
  obtain ⟨hb0, hbb, hT, hinv, hC16d, hC16⟩ := hL'
  unfold internVGEH
  rcases growChk_spec t g enc rows ders slots hu b' hgeo hcap hL hroom lm ls lr lc lcap with hs | ⟨hn1, hsame | ⟨b2, hlt2, hbg, hG⟩⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  · -- no grow
    generalize hq : evaluateHOLFiniteState t growChk = q at hn1 hsame
    obtain ⟨q1, s1⟩ := q
    simp only at hn1 hsame; subst hn1
    rw [seq_normal _ hq]
    obtain ⟨m1, d1, c1, g1, ta1, l1⟩ := hsame
    rcases internVEH_spec s1 enc dW hwd mkI base icap hmk hinj tb rows ders slots hu (g.live b') x d K rfl (show b' ≤ 56 by omega)
        hcap hci (vt_of_eq hT m1 d1) hinv hrel hder (fun k hk => by rw [m1, d1]; exact hK k hk) hKl hKout
        (by rw [l1]; exact lK') (by rw [l1]; exact ll) (by rw [l1]; exact lm) (by rw [l1]; exact ls)
        (by rw [l1]; exact lr) (by rw [l1]; exact lc) (by rw [l1]; exact lcap) (by rw [l1]; exact ld)
        E1 (preOK_congr ldv (fun y _ => by rw [l1])) (by rw [l1]; exact ldv2) (by rw [l1]; exact lke) (by rw [l1]; exact lhb) hm (hxOK_congr lhx (l1 _)) with
      h | ⟨hr, rows', ders', slots', hu', hT', hi', hrel', hd', e1, e2, e3, e4, e5, e6⟩
    · exact Or.inl h
    · exact Or.inr ⟨hr, rows', ders', slots', hu', b', ⟨hb0, hbb, hT', hi', by rw [e3, d1]; exact hC16d,
        by rw [e6 hlayC, m1]; exact hC16⟩, hrel', hd', e1.trans c1, e2.trans g1, e3.trans d1, e4.trans ta1,
        fun c hc => by rw [e5 c hc, m1]⟩
  · -- grown to `b2`
    generalize hq : evaluateHOLFiniteState t growChk = q at hn1 hG
    obtain ⟨q1, s1⟩ := q
    simp only at hn1 hG; subst hn1
    rw [seq_normal _ hq]
    obtain ⟨⟨sl, hT1, hi1⟩, hm1, hM1, hl1, d1, c1, g1, ta1, hfr1, hfr2⟩ := hG
    have l1 : ∀ y, y ≠ lM → s1.locals.lookup y = t.locals.lookup y := fun y hy => hl1 y hy List.not_mem_nil
    have hK1 : Words s1 K (enc x) := fun k hk => by
      obtain ⟨a1, a2⟩ := hK k hk
      refine ⟨by rw [d1]; exact a1, ?_⟩
      rcases hKout with ho | ⟨hKe, hfit⟩
      · rw [hfr1 _ (ho k hk)]; exact a2
      · have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
        have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
        rw [hfr2 _ (Or.inr (Or.inr (Or.inr (by rw [hKe, ofNat_add8, tn _ _ (by omega)]; omega))))]; exact a2
    rcases internVEH_spec s1 enc dW hwd mkI base icap hmk hinj tb rows ders sl hu (g.live b2) x d K rfl
        (show b2 ≤ 56 by omega) hcap hci hT1 hi1 hrel hder hK1 hKl hKout
        (by rw [l1 _ (by decide)]; exact lK') (by rw [l1 _ (by decide)]; exact ll) hM1
        (by rw [l1 _ (by decide)]; exact ls) (by rw [l1 _ (by decide)]; exact lr) (by rw [l1 _ (by decide)]; exact lc)
        (by rw [l1 _ (by decide)]; exact lcap) (by rw [l1 _ (by decide)]; exact ld)
        E1 (preOK_congr ldv (fun y hy => by rcases hy with rfl | rfl | rfl <;> exact l1 _ (by decide)))
        (by rw [l1 _ (by decide)]; exact ldv2)
        (by rw [l1 _ (by decide)]; exact lke) (by rw [l1 _ (by decide)]; exact lhb) hm
        (hxOK_congr lhx (l1 _ (by decide))) with
      h | ⟨hr, rows', ders', slots', hu', hT', hi', hrel', hd', e1, e2, e3, e4, e5, e6⟩
    · exact Or.inl h
    · exact Or.inr ⟨hr, rows', ders', slots', hu', b2, ⟨by omega, hbg, hT', hi', by rw [e3, d1]; exact hC16d,
        by rw [e6 hlayC]; exact hm1⟩, hrel', hd', e1.trans c1, e2.trans g1, e3.trans d1, e4.trans ta1,
        fun c hc => by rw [e5 c hc, hfr1 c hc]⟩


theorem internVGE_spec {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (b' : Nat) (x : α) (d : δ) (K : BitVec 64)
    (hgeo : GeoOK g) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hL : LiveT t enc g rows ders slots hu b' (khD enc)) (hroom : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)))
    (hrel : TblRel tb rows mkI) (hder : tb.der.toList.map dW = ders)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (lK' : t.locals.lookup lK = some (.val (.word K)))
    (ll : t.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc x).length))))
    (lm : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))))
    (ls : t.locals.lookup lS = some (.val (.word g.S))) (lr : t.locals.lookup lR = some (.val (.word g.R)))
    (lc : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))))
    (ld : t.locals.lookup lD = some (.val (.word g.D)))
    (E1 : Option (ExpHOL 64)) (ldv : PreOK E1 t (dW d).1)
    (ldv2 : t.locals.lookup lDv2 = some (.val (.word (dW d).2)))
    (lke : t.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lhb : t.locals.lookup lHb = some (.val (.word base))) :
    VResG t enc (khD enc) dW hwd mkI tb g x d (evaluateHOLFiniteState t (internVGE E1)) :=
  internVGEH_spec t enc dW hwd mkI base icap hmk hinj tb rows ders slots hu g b' x d K hgeo hcap hci hL hroom hrel hder hK hKl (Or.inl hKout) lK' ll lm ls lr lc lcap ld E1 ldv ldv2 lke lhb false (hxOK_none t _)

theorem internVG_spec {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (b' : Nat) (x : α) (d : δ) (K : BitVec 64)
    (hgeo : GeoOK g) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hL : LiveT t enc g rows ders slots hu b' (khD enc)) (hroom : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)))
    (hrel : TblRel tb rows mkI) (hder : tb.der.toList.map dW = ders)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (lK' : t.locals.lookup lK = some (.val (.word K)))
    (ll : t.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc x).length))))
    (lm : t.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))))
    (ls : t.locals.lookup lS = some (.val (.word g.S))) (lr : t.locals.lookup lR = some (.val (.word g.R)))
    (lc : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))))
    (ld : t.locals.lookup lD = some (.val (.word g.D)))
    (ldv : t.locals.lookup lDv = some (.val (.word (dW d).1)))
    (ldv2 : t.locals.lookup lDv2 = some (.val (.word (dW d).2)))
    (lke : t.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lhb : t.locals.lookup lHb = some (.val (.word base))) :
    VResG t enc (khD enc) dW hwd mkI tb g x d (evaluateHOLFiniteState t internVG) :=
  internVGE_spec t enc dW hwd mkI base icap hmk hinj tb rows ders slots hu g b' x d K hgeo hcap hci hL hroom hrel hder
    hK hKl hKout lK' ll lm ls lr lc lcap ld none ldv ldv2 lke lhb

end

end ConPanqueque.V
