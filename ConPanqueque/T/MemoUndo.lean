import ConPanqueque.T.MemoPop
import ConPanqueque.T.MemoClear
import ConPanqueque.T.RowUndo
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Undoing a memo's newest insert

`undoCode g ek rest`, inline at the table's static geometry `g`: the newest row (count `c`, row `c - 1`) must
hold the one-word key `ek` (else hang); the row clear's probe (`rowUndo`: hash the row's key, walk from its home
to the slot naming it, `T/RowUndo.lean`) zeroes that slot; the count becomes `c - 1`.  (Until round 8 a sweep
of the whole slot array from slot 0 found the slot; its cost was the slot's position, which the round-8 hash
finish moved from the key's index to an offset per handle class: a full-table walk per undo.)  The table then holds `m.erase k` (`memoAtG_pop`).
The temporary pushes of an inductive block's recursors (`classFeR`, `consBlockRecsTemp`) are undone this way,
newest first.
-/

namespace ConPanqueque.T

def slotJE (g : VGeo) : ExpHOL 64 := .op .add [.const g.S, .shift .lsl (vv lJ0) (.const 3)]

/-- Sweep the slots for the one holding the count; zero it and leave with `cj0 = n + 1`. -/
def scanLoop (g : VGeo) : ProgHOL 64 :=
  .while (.cmp .lower (vv lJ0) (.const (BitVec.ofNat 64 g.n)))
    (.ite (.cmp .equal (.load .one (slotJE g)) (.load .one (.const g.C)))
      (.seq (.store (slotJE g) (.const 0)) (.assign .local lJ0 (.const (BitVec.ofNat 64 (g.n + 1)))))
      (.assign .local lJ0 (.op .add [vv lJ0, .const 1])))

variable {σ : Type}

def ScanC (u s : PState σ) : Prop :=
  s.memaddrs = u.memaddrs ∧ s.code = u.code ∧ s.globals = u.globals ∧ s.topAddr = u.topAddr ∧
    (∀ y, y ≠ lJ0 → s.locals.lookup y = u.locals.lookup y)

/-- Found at `jf`: that slot held `wc` and is zeroed, all else as in `u`. -/
def ScanF (u : PState σ) (g : VGeo) (wc : BitVec 64) (s : PState σ) : Prop :=
  ∃ jf, jf < g.n ∧ u.memory (g.S + BitVec.ofNat 64 (8 * jf)) = .word wc ∧
    ∀ c, s.memory c = if c = g.S + BitVec.ofNat 64 (8 * jf) then .word 0 else u.memory c

def ScanI (u : PState σ) (g : VGeo) (wc : BitVec 64) (s : PState σ) : Prop :=
  ScanC u s ∧
  ((∃ j, j ≤ g.n ∧ s.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 j))) ∧ s.memory = u.memory) ∨
   (s.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 (g.n + 1)))) ∧ ScanF u g wc s))

def ScanQ (u : PState σ) (g : VGeo) (wc : BitVec 64) (s : PState σ) : Prop :=
  ScanC u s ∧ (∃ w, s.locals.lookup lJ0 = some (.val (.word w))) ∧
    (s.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 (g.n + 1)))) → ScanF u g wc s)

theorem scanLoop_spec (u : PState σ) (g : VGeo) (wc : BitVec 64) (hn : g.n ≤ 2 ^ 56)
    (hS : g.S.toNat + 8 * g.n < 2 ^ 64)
    (hdom : ∀ j, j < g.n → u.memaddrs (g.S + BitVec.ofNat 64 (8 * j)) ∧
      ∃ v, u.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word v)
    (hCd : u.memaddrs g.C) (hCm : u.memory g.C = .word wc)
    (hj0 : u.locals.lookup lJ0 = some (.val (.word 0))) :
    Stop (evaluateHOLFiniteState u (scanLoop g)).1 ∨ ((evaluateHOLFiniteState u (scanLoop g)).1 = none ∧
      ScanQ u g wc (evaluateHOLFiniteState u (scanLoop g)).2) := by
  have hloop := while_stop _ _ (ScanI u g wc) (ScanQ u g wc)
    (fun s hs => by
      obtain ⟨hc, hcase⟩ := hs
      obtain ⟨hd, hcd, hg, hta, hl⟩ := hc
      rcases hcase with ⟨j, hjn, hj, hm⟩ | ⟨hj, hF⟩
      · have hcmp : @evalHOLFinite 64 σ _ s (fun a => Classical.propDecidable (s.memaddrs a))
            (.cmp .lower (vv lJ0) (.const (BitVec.ofNat 64 g.n))) = some (.val (.word (bw (j < g.n)))) := by
          simp only [evalHOLFinite]
          rw [ConsLoop.eval_cmp_of s .lower _ _ _ _ (eval_vv s lJ0 _ hj) (eval_const s _)]
          have e : (BitVec.ofNat 64 j < BitVec.ofNat 64 g.n) ↔ j < g.n := by
            rw [BitVec.lt_def]; simp; omega
          by_cases h : j < g.n
          · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
          · have : ¬ BitVec.ofNat 64 j < BitVec.ofNat 64 g.n := fun x => h (e.mp x)
            simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
        by_cases h : j < g.n
        · refine ⟨1, by rw [hcmp]; simp [bw, h], fun e => absurd e (by decide), fun _ _ => ?_⟩
          let s1 := decClockHOLFinite s
          have hj1 : s1.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 j))) := hj
          have hadr : g.S + BitVec.ofNat 64 j <<< (3 : BitVec 64).toNat = g.S + BitVec.ofNat 64 (8 * j) := by
            rw [show (3 : BitVec 64).toNat = 3 from rfl, shl_ofNat _ _ (by omega)]
          have hA : T.EV s1 (slotJE g) = some (.val (.word (g.S + BitVec.ofNat 64 (8 * j)))) := by
            rw [← hadr]; exact eval_add2 s1 _ _ _ _ (eval_const s1 _) (eval_shl s1 _ _ _ (eval_vv s1 lJ0 _ hj1) (by decide))
          obtain ⟨hdj, v, hv⟩ := hdom j h
          have hLs : T.EV s1 (.load .one (slotJE g)) = some (.val (.word v)) := by
            refine (eval_load_word s1 _ _ hA (by show s.memaddrs _; rw [hd]; exact hdj)).trans ?_
            show some (ValueHOL.val (s.memory _)) = _; rw [hm, hv]
          have hLc : T.EV s1 (.load .one (.const g.C)) = some (.val (.word wc)) := by
            refine (eval_load_word s1 _ _ (eval_const s1 _) (by show s.memaddrs _; rw [hd]; exact hCd)).trans ?_
            show some (ValueHOL.val (s.memory _)) = _; rw [hm, hCm]
          rw [ite_word s1 _ _ _ _ (ConsLoop.eval_cmp_of s1 .equal _ _ _ _ hLs hLc)]
          by_cases hvw : v = wc
          · have hc : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal v wc = true := by
              simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hvw]
            simp only [hc, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
            rw [seq_normal _ (store_word s1 _ _ _ 0 hA (eval_const s1 0) (by show s.memaddrs _; rw [hd]; exact hdj))]
            let s2 : PState σ :=
              { s1 with memory := fun c => (if c = g.S + BitVec.ofNat 64 (8 * j) then HolWordLab.word 0 else s1.memory c) }
            have hj2 : s2.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 j))) := hj
            rw [ConsLoop.assign_local s2 lJ0 _ (BitVec.ofNat 64 (g.n + 1)) _ (eval_const s2 _) hj2]
            refine Or.inr ⟨rfl, ⟨hd, hcd, hg, hta, fun y hy => by rw [lookup_setVar_other _ _ hy]; exact hl y hy⟩,
              Or.inr ⟨lookup_setVar_same _ _ _, j, h, by rw [hv, hvw], fun c => ?_⟩⟩
            show (if c = g.S + BitVec.ofNat 64 (8 * j) then _ else s.memory c) = _
            rw [hm]
          · have hc : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal v wc = false := by
              simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hvw]
            simp only [hc, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
            rw [ConsLoop.assign_local s1 lJ0 _ (BitVec.ofNat 64 (j + 1)) _
              (by rw [← word_add1_eq]; exact eval_add2 s1 _ _ _ _ (eval_vv s1 lJ0 _ hj1) (eval_const s1 1)) hj1]
            exact Or.inr ⟨rfl, ⟨hd, hcd, hg, hta, fun y hy => by rw [lookup_setVar_other _ _ hy]; exact hl y hy⟩,
              Or.inl ⟨j + 1, by omega, lookup_setVar_same _ _ _, hm⟩⟩
        · refine ⟨0, by rw [hcmp]; simp [bw, h], fun _ => ⟨⟨hd, hcd, hg, hta, hl⟩, ⟨_, hj⟩, fun hj' => ?_⟩,
            fun e => absurd rfl e⟩
          rw [hj] at hj'
          have e := congrArg BitVec.toNat (HolWordLab.word.inj (ValueHOL.val.inj (Option.some.inj hj')))
          simp at e; omega
      · have hcmp : @evalHOLFinite 64 σ _ s (fun a => Classical.propDecidable (s.memaddrs a))
            (.cmp .lower (vv lJ0) (.const (BitVec.ofNat 64 g.n))) = some (.val (.word 0)) := by
          simp only [evalHOLFinite]
          rw [ConsLoop.eval_cmp_of s .lower _ _ _ _ (eval_vv s lJ0 _ hj) (eval_const s _)]
          have : ¬ BitVec.ofNat 64 (g.n + 1) < BitVec.ofNat 64 g.n := by
            rw [BitVec.lt_def]; simp; omega
          simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
        exact ⟨0, hcmp, fun _ => ⟨⟨hd, hcd, hg, hta, hl⟩, ⟨_, hj⟩, fun _ => hF⟩, fun e => absurd rfl e⟩)
    u ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, Or.inl ⟨0, Nat.zero_le _, hj0, rfl⟩⟩
  exact hloop

def cntE (g : VGeo) : ExpHOL 64 := .load .one (.const g.C)
def lastRowE (g : VGeo) : ExpHOL 64 :=
  .op .add [.const g.R, .shift .lsl (.op .sub [cntE g, .const 1]) (.const 4)]

/-- The row clear from the newest row on (`cj0 := count - 1`, then `rowLoop`): zeroes the newest row's slot,
found by probing from its key's home. -/
def rowUndo (g : VGeo) : ProgHOL 64 :=
  .dec lWa .one (.const 0) (.dec lWn .one (.const 0) (.dec lWh .one (.const 0) (.dec lWg .one (.const 0)
  (.dec rJ .one (.const 0) (.dec rV .one (.const 0)
    (.seq (.assign .local lJ0 (.op .sub [cntE g, .const 1])) (rowLoop g)))))))

/-- Undo the newest insert of the table at `g`, whose key must be the one word `ek`; then `rest`. -/
def undoCode (g : VGeo) (ek : ExpHOL 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .ite (.cmp .equal (cntE g) (.const 0)) hang
  (.ite (.cmp .notEqual (.load .one (.op .add [lastRowE g, .const 8])) (.const 1)) hang
  (.ite (.cmp .notEqual (.load .one (.load .one (lastRowE g))) ek) hang
  (.seq (rowUndo g)
  (.ite (.cmp .notEqual (vv lJ0) (cntE g)) hang
  (.seq (.store (.const g.C) (.op .sub [cntE g, .const 1])) rest)))))

/-- What `rowUndo` leaves: slot `j` holds `sv j`, memory outside the slots as in `u`, locals outside `A` and
`cj0` as in `u`, `cj0 = wj`. -/
def UPost (u : PState σ) (g : VGeo) (A : List MlS) (sv : Nat → BitVec 64) (wj : BitVec 64) (s : PState σ) : Prop :=
  (∀ j, j < g.n → s.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word (sv j)) ∧
  (∀ c, (∀ j, j < g.n → c ≠ g.S + BitVec.ofNat 64 (8 * j)) → s.memory c = u.memory c) ∧
  s.memaddrs = u.memaddrs ∧ s.code = u.code ∧ s.globals = u.globals ∧ s.topAddr = u.topAddr ∧
  (∀ y, y ≠ lJ0 → y ∉ A → s.locals.lookup y = u.locals.lookup y) ∧
  s.locals.lookup lJ0 = some (.val (.word wj))

theorem upost_dec (u : PState σ) (g : VGeo) (A : List MlS) (sv : Nat → BitVec 64) (wj : BitVec 64) (x : MlS)
    (hx : x ≠ lJ0) (body : ProgHOL 64)
    (h : Stop (evaluateHOLFiniteState (setVarHOLFinite x (.val (.word 0)) u) body).1 ∨
      ((evaluateHOLFiniteState (setVarHOLFinite x (.val (.word 0)) u) body).1 = none ∧
        UPost (setVarHOLFinite x (.val (.word 0)) u) g (x :: A) sv wj
          (evaluateHOLFiniteState (setVarHOLFinite x (.val (.word 0)) u) body).2)) :
    Stop (evaluateHOLFiniteState u (.dec x .one (.const 0) body)).1 ∨
      ((evaluateHOLFiniteState u (.dec x .one (.const 0) body)).1 = none ∧
        UPost u g A sv wj (evaluateHOLFiniteState u (.dec x .one (.const 0) body)).2) := by
  rw [dec_word_eq u x (.const 0) 0 body (eval_const u 0)]
  rcases h with h | ⟨hn, z, fr, ha, hc, hg, ht, hl, hw⟩
  · exact Or.inl h
  refine Or.inr ⟨hn, z, fr, ha, hc, hg, ht, fun y h1 h2 => ?_, ?_⟩
  · show (HolFiniteMapExact.resVarEq _ _).lookup y = _
    by_cases e : y = x
    · subst e; exact lookup_resVar_same _ _ _
    · rw [lookup_resVar_other _ _ _ _ e, hl y h1 (by simp [e, h2])]; exact lookup_setVar_other _ _ e
  · show (HolFiniteMapExact.resVarEq _ _).lookup lJ0 = _
    rw [lookup_resVar_other _ _ _ _ (Ne.symm hx)]; exact hw

/-- **The undo's row clear**: stop, or the slot naming the newest row zeroed (every other slot as before),
memory outside the slots untouched, `cj0` = the row count, no other local changed. -/
theorem rowUndo_spec {α : Type} (u : PState σ) (g : VGeo) (enc : α → List (BitVec 64)) (rows : List α)
    (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat)
    (hT : VT u enc rows ders slots g hu) (hinv : ConsModel.Inv (homeV (khD enc) g.b) rows slots g.n)
    (hn : g.n = 2 ^ g.b) (hb : g.b ≤ 56) (hcap : g.cap < 2 ^ 30)
    (hM : u.memaddrs (g.C + 16) ∧ u.memory (g.C + 16) = .word (BitVec.ofNat 64 (g.n - 1)))
    (h24 : g.C.toNat + 24 ≤ g.S.toNat) (hr : 0 < rows.length) (w0 : BitVec 64)
    (hw0 : u.locals.lookup lJ0 = some (.val (.word w0))) :
    Stop (evaluateHOLFiniteState u (rowUndo g)).1 ∨ ((evaluateHOLFiniteState u (rowUndo g)).1 = none ∧
      UPost u g [] (fun j => VTag.slotW (khD enc) rows (curL slots (rows.length - 1) rows.length j)) (BitVec.ofNat 64 rows.length)
        (evaluateHOLFiniteState u (rowUndo g)).2) := by
  unfold rowUndo
  apply upost_dec _ _ _ _ _ _ (by decide)
  apply upost_dec _ _ _ _ _ _ (by decide)
  apply upost_dec _ _ _ _ _ _ (by decide)
  apply upost_dec _ _ _ _ _ _ (by decide)
  apply upost_dec _ _ _ _ _ _ (by decide)
  apply upost_dec _ _ _ _ _ _ (by decide)
  generalize hb' : setVarHOLFinite rV (.val (.word 0)) (setVarHOLFinite rJ (.val (.word 0))
    (setVarHOLFinite lWg (.val (.word 0)) (setVarHOLFinite lWh (.val (.word 0))
    (setVarHOLFinite lWn (.val (.word 0)) (setVarHOLFinite lWa (.val (.word 0)) u))))) = b
  have hbm : b.memory = u.memory := by rw [← hb']; rfl
  have hbd : b.memaddrs = u.memaddrs := by rw [← hb']; rfl
  have hbJ : b.locals.lookup lJ0 = some (.val (.word w0)) := by
    rw [← hb']; simp only [lookup_setVar_other _ _ (show lJ0 ≠ rV by decide), lookup_setVar_other _ _ (show lJ0 ≠ rJ by decide),
      lookup_setVar_other _ _ (show lJ0 ≠ lWg by decide), lookup_setVar_other _ _ (show lJ0 ≠ lWh by decide),
      lookup_setVar_other _ _ (show lJ0 ≠ lWn by decide), lookup_setVar_other _ _ (show lJ0 ≠ lWa by decide)]; exact hw0
  have hbt : ∀ y, y ∈ tmpR → ∃ w, b.locals.lookup y = some (.val (.word w)) := by
    intro y hy; rw [← hb']
    simp only [tmpR, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨0, by lk⟩
  have hTb : VT b enc rows ders slots g hu := vt_of_eq hT hbm hbd
  have hle := hTb.le
  have hC : T.EV b (cntE g) = some (.val (.word (BitVec.ofNat 64 rows.length))) :=
    (eval_load_word b _ _ (eval_const b _) hTb.cnt.1).trans (by rw [hTb.cnt.2])
  have hsub : BitVec.ofNat 64 rows.length - 1 = BitVec.ofNat 64 (rows.length - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hlo : T.EV b (.op .sub [cntE g, .const 1]) = some (.val (.word (BitVec.ofNat 64 (rows.length - 1)))) := by
    rw [← hsub]; exact eval_sub2 b _ _ _ _ hC (eval_const b 1)
  rw [seq_normal _ (ConsLoop.assign_local b lJ0 _ _ w0 hlo hbJ)]
  let s0 := setVarHOLFinite lJ0 (.val (.word (BitVec.ofNat 64 (rows.length - 1)))) b
  have h0 : RIL b g slots (VTag.slotW (khD enc) rows) (rows.length - 1) rows.length s0 := by
    refine ⟨rfl, rfl, rfl, rfl, fun y hy _ => lookup_setVar_other _ _ hy, fun y hy => ?_, rows.length - 1,
      Nat.le_refl _, by omega, lookup_setVar_same _ _ _, fun j hj => ?_, fun c _ => rfl⟩
    · rw [lookup_setVar_other _ _ (fun e => by subst e; exact absurd hy (by decide))]; exact hbt y hy
    · obtain ⟨v, hv, _, _, hm⟩ := hTb.slot j hj
      show b.memory _ = _; rw [hm]
      have hg : slots.getD j 0 = v := by simp [List.getD_eq_getElem?_getD, hv]
      have : curL slots (rows.length - 1) (rows.length - 1) j = v := by
        unfold curL; rw [hg]; split <;> omega
      rw [this]
  rcases rowLoop_specL b g enc rows ders slots hu hTb hinv hn hb hcap
      ⟨by rw [hbd]; exact hM.1, by rw [hbm]; exact hM.2⟩ h24 (rows.length - 1) s0 h0 with
    hst | ⟨hn', hri, hJ⟩
  · exact Or.inl hst
  obtain ⟨had, hcd, hgl, hta, hfr, -, i, -, hi, hI, hsl, hout⟩ := hri
  have hie : i = rows.length := by
    rw [hI] at hJ; simp only [Option.some.injEq, ValueHOL.val.injEq, HolWordLab.word.injEq] at hJ
    have := congrArg BitVec.toNat hJ; simp at this; have := hTb.layR; omega
  subst hie
  exact Or.inr ⟨hn', hsl, hout, had, hcd, hgl, hta,
    fun y h1 h2 => hfr y h1 (by simpa [tmpR, or_comm, or_assoc, or_left_comm] using h2), hI⟩

/-- The undo on any one-tier table whose newest key is `k` (one word `w`): afterwards it holds `m.erase k`,
memory outside its region is untouched, and only `cj0` among the locals changed. -/
theorem undoCode_core {K V : Type} [BEq K] [LawfulBEq K] [Hashable K] [DecidableEq K] [Inhabited V]
    {enc : K → List (BitVec 64)} {valW : V → BitVec 64} (hinj : ∀ x y, enc x = enc y → x = y)
    (t : PState σ) (G : BitVec 64) (g : VGeo) (m : Std.HashMap K V) (hm : MemoAtG enc valW t G g m)
    (k : K) (w : BitVec 64) (hk1 : enc k = [w]) (ek : ExpHOL 64) (hek : T.EV t ek = some (.val (.word w)))
    (rest : ProgHOL 64) (w0 : BitVec 64) (hw0 : t.locals.lookup lJ0 = some (.val (.word w0)))
    (hGout : ∀ j, j < 8 → ¬ inR g (G + BitVec.ofNat 64 (8 * j))) :
    Stop (evaluateHOLFiniteState t (undoCode g ek rest)).1 ∨
    ∃ t4 : PState σ, evaluateHOLFiniteState t (undoCode g ek rest) = evaluateHOLFiniteState t4 rest ∧
      MemoAtG enc valW t4 G g (m.erase k) ∧ (∀ c, ¬ inR g c → t4.memory c = t.memory c) ∧
      t4.memaddrs = t.memaddrs ∧ t4.globals = t.globals ∧ t4.code = t.code ∧
      (∀ y, y ≠ lJ0 → t4.locals.lookup y = t.locals.lookup y) ∧ ∃ w, t4.locals.lookup lJ0 = some (.val (.word w)) := by
  have hm0 := hm
  obtain ⟨hdesc, hng, hbg, hcap, tb, rows, ders, slots, hu, b', ⟨hb0, hbb, hT, hinv, hC1, hC2⟩, hgeo, -, hr, hder,
    hrel⟩ := hm0
  -- the code reads the live mask, so it runs as the code of the live geometry `g.live b'`
  let gl : VGeo := g.live b'
  have hn : gl.n = 2 ^ gl.b := rfl
  have hb : gl.b ≤ 56 := by show b' ≤ 56; omega
  have hT : VT t enc rows ders slots gl hu := hT
  have hinv : ConsModel.Inv (homeV (khD enc) gl.b) rows slots gl.n := hinv
  have h24 : gl.C.toNat + 24 ≤ gl.S.toNat := hgeo.2.2.2.1
  rw [show undoCode g ek rest = undoCode gl ek rest from rfl]
  have lC := hT.layC; have lS := hT.layS; have lR := hT.layR; have lD := hT.layD; have lK := hT.layK
  have hle := hT.le
  have hn56 : gl.n ≤ 2 ^ 56 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  have hpos : 0 < gl.n := hinv.pos
  have hC : T.EV t (cntE gl) = some (.val (.word (BitVec.ofNat 64 rows.length))) :=
    (eval_load_word t _ _ (eval_const t _) hT.cnt.1).trans (by rw [hT.cnt.2])
  unfold undoCode
  rw [ite_word t _ _ _ _ (ConsLoop.eval_cmp_of t .equal _ _ _ _ hC (eval_const t 0))]
  by_cases hc0 : rows.length = 0
  · have hc : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal (BitVec.ofNat 64 rows.length) 0 = true := by
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hc0]
    simp only [hc, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    exact Or.inl (hang_stop _)
  have hne0 : BitVec.ofNat 64 rows.length ≠ 0 := fun e => by
    have := congrArg BitVec.toNat e; simp at this; omega
  have hc : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .equal (BitVec.ofNat 64 rows.length) 0 = false := by
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne0
  simp only [hc, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  -- the newest row
  have hi : rows.length - 1 < rows.length := by omega
  obtain ⟨P, hdR, hdR8, hmR, hmR8, hW, hP1, hP2⟩ := hT.row (rows.length - 1) hi
  have hsh := hT.short (rows.length - 1) hi
  have hsub : BitVec.ofNat 64 rows.length - 1 = BitVec.ofNat 64 (rows.length - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hRow : T.EV t (lastRowE gl) = some (.val (.word (gl.R + BitVec.ofNat 64 (16 * (rows.length - 1))))) := by
    have e := eval_add2 t (.const gl.R) (.shift .lsl (.op .sub [cntE gl, .const 1]) (.const 4)) gl.R _ (eval_const t gl.R)
      (eval_shl t _ 4 _ (eval_sub2 t _ _ _ _ hC (eval_const t 1)) (by decide))
    rw [hsub, show (4 : BitVec 64).toNat = 4 from rfl, shl_ofNat _ _ (by omega)] at e
    exact e
  have hRow8 := eval_add2 t _ (.const 8) _ 8 hRow (eval_const t 8)
  have hL : T.EV t (.load .one (.op .add [lastRowE gl, .const 8])) =
      some (.val (.word (BitVec.ofNat 64 (enc rows[rows.length - 1]).length))) :=
    (eval_load_word t _ _ hRow8 hdR8).trans (by rw [hmR8])
  rw [ite_word t _ _ _ _ (ConsLoop.eval_cmp_of t .notEqual _ _ _ _ hL (eval_const t 1))]
  rcases (Classical.em ((enc rows[rows.length - 1]).length = 1)).symm with hl1 | hl1
  · have hne : BitVec.ofNat 64 (enc rows[rows.length - 1]).length ≠ 1 := fun e => by
      have := congrArg BitVec.toNat e; simp at this; omega
    have hc : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual
        (BitVec.ofNat 64 (enc rows[rows.length - 1]).length) 1 = true := by
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne
    simp only [hc, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    exact Or.inl (hang_stop _)
  have hc1 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual
      (BitVec.ofNat 64 (enc rows[rows.length - 1]).length) 1 = false := by
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hl1]
  simp only [hc1, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  have hW0 := hW 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at hW0
  have hK : T.EV t (.load .one (.load .one (lastRowE gl))) =
      some (.val (.word (enc rows[rows.length - 1])[0])) :=
    (eval_load_word t _ _ ((eval_load_word t _ _ hRow hdR).trans (by rw [hmR])) hW0.1).trans (by rw [hW0.2])
  rw [ite_word t _ _ _ _ (ConsLoop.eval_cmp_of t .notEqual _ _ _ _ hK hek)]
  rcases (Classical.em ((enc rows[rows.length - 1])[0] = w)).symm with hx | hx
  · have hc : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual (enc rows[rows.length - 1])[0] w = true := by
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hx]
    simp only [hc, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    exact Or.inl (hang_stop _)
  have hc2 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual (enc rows[rows.length - 1])[0] w = false := by
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, hx]
  simp only [hc2, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  have hencx : enc rows[rows.length - 1] = [w] := by
    apply List.ext_getElem (by simp [hl1])
    intro i h1 h2
    have : i = 0 := by simp at h2; omega
    subst this; simpa using hx
  have hxk : rows[rows.length - 1] = k := hinj _ _ (hencx.trans hk1.symm)
  -- the row clear from the newest row
  rcases rowUndo_spec t gl enc rows ders slots hu hT hinv hn hb hcap ⟨hC1, hC2⟩ h24 (by omega) w0 hw0 with hs | ⟨hn6, hP⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  have e6 : evaluateHOLFiniteState t (rowUndo gl) = (none, (evaluateHOLFiniteState t (rowUndo gl)).2) := by
    rw [← hn6]
  rw [seq_normal _ e6]
  generalize (evaluateHOLFiniteState t (rowUndo gl)).2 = s6 at hP
  obtain ⟨hsl6, hout6, hd6, hc6, hg6, hta6, hl6, hwl⟩ := hP
  -- the newest row's slot
  obtain ⟨d, -, hsd, -⟩ := hinv.reach (rows.length - 1) hi
  rw [show rows.length - 1 + 1 = rows.length by omega] at hsd
  generalize hjfd : at_ gl.n (homeV (khD enc) gl.b rows[rows.length - 1]) d = jf at hsd
  have hjf : jf < gl.n := by rw [← hjfd]; unfold at_; exact Nat.mod_lt _ hpos
  have hS64 : gl.S.toNat + 8 * gl.n < 2 ^ 64 := by omega
  have hSj : ∃ w, t.memory (gl.S + BitVec.ofNat 64 (8 * jf)) = .word w ∧
      w &&& VTag.lowM = BitVec.ofNat 64 rows.length := by
    obtain ⟨v, hv, hvl, _, hm⟩ := hT.slot jf hjf
    rw [hsd] at hv; cases hv
    exact ⟨_, hm, VTag.slotW_and _ _ _ hvl.1⟩
  have hmem6 : ∀ c, s6.memory c = if c = gl.S + BitVec.ofNat 64 (8 * jf) then .word 0 else t.memory c := by
    intro c
    by_cases hcs : ∃ j, j < gl.n ∧ c = gl.S + BitVec.ofNat 64 (8 * j)
    · obtain ⟨j, hj, rfl⟩ := hcs
      rw [hsl6 j hj]
      by_cases e : j = jf
      · subst e
        rw [ite_eq_left rfl]
        have hg : slots.getD j 0 = rows.length := by simp [List.getD_eq_getElem?_getD, hsd]
        unfold curL; dsimp only; rw [hg, ite_eq_left ⟨by omega, Nat.le_refl _⟩]; rfl
      · have hne : gl.S + BitVec.ofNat 64 (8 * j) ≠ gl.S + BitVec.ofNat 64 (8 * jf) := by
          intro x; have := congrArg BitVec.toNat x
          rw [slot_toNat gl hS64 j hj, slot_toNat gl hS64 jf hjf] at this; omega
        obtain ⟨v, hv, _, _, hm⟩ := hT.slot j hj
        rw [ite_eq_right hne, hm]
        have hvne : v ≠ rows.length := fun ev => e (hinv.uniq j jf (rows.length - 1)
          (by rw [hv, ev]; congr 1; omega) (by rw [hsd]; congr 1; omega))
        have hvle : v ≤ rows.length := by
          cases v with
          | zero => omega
          | succ k => have := hinv.named j k hv; omega
        have hg : slots.getD j 0 = v := by simp [List.getD_eq_getElem?_getD, hv]
        unfold curL; dsimp only; rw [hg, ite_eq_right (by omega)]
    · have hc' : ∀ j, j < gl.n → c ≠ gl.S + BitVec.ofNat 64 (8 * j) := fun j hj e => hcs ⟨j, hj, e⟩
      rw [hout6 c hc', ite_eq_right (hc' jf hjf)]
  have hSjN : (gl.S + BitVec.ofNat 64 (8 * jf)).toNat = gl.S.toNat + 8 * jf := toNat_add_of_lt _ _ (by omega)
  have hCne : gl.C ≠ gl.S + BitVec.ofNat 64 (8 * jf) := fun e => by
    have := congrArg BitVec.toNat e; rw [hSjN] at this; omega
  have hC6 : T.EV s6 (cntE gl) = some (.val (.word (BitVec.ofNat 64 rows.length))) :=
    (eval_load_word s6 _ _ (eval_const s6 _) (by rw [hd6]; exact hT.cnt.1)).trans (by
      show some (ValueHOL.val (s6.memory gl.C)) = _
      rw [hmem6]; simp only [hCne, ↓reduceIte]; rw [hT.cnt.2])
  rw [ite_word s6 _ _ _ _ (ConsLoop.eval_cmp_of s6 .notEqual _ _ _ _ (eval_vv s6 lJ0 _ hwl) hC6)]
  have hc3 : Flapjack.Compiler.Encoders.Asm.wordCmpHOL .notEqual (BitVec.ofNat 64 rows.length)
      (BitVec.ofNat 64 rows.length) = false := by
    simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  simp only [hc3, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  rw [seq_normal _ (store_word s6 (.const gl.C) _ gl.C (BitVec.ofNat 64 rows.length - 1) (eval_const s6 _)
    (eval_sub2 s6 _ _ _ _ hC6 (eval_const s6 1)) (by rw [hd6]; exact hT.cnt.1))]
  let t7 : PState σ :=
    { s6 with memory := fun x => if x = gl.C then .word (BitVec.ofNat 64 rows.length - 1) else s6.memory x }
  have hrest : ∀ x, x ≠ gl.C → x ≠ gl.S + BitVec.ofNat 64 (8 * jf) → t7.memory x = t.memory x := by
    intro x h1 h2
    show (if x = gl.C then _ else s6.memory x) = _
    simp only [h1, ↓reduceIte]; rw [hmem6]; simp only [h2, ↓reduceIte]
  have hinC : inR gl gl.C := ⟨Nat.le_refl _, by omega⟩
  have hinS : inR gl (gl.S + BitVec.ofNat 64 (8 * jf)) := ⟨by rw [hSjN]; omega, by rw [hSjN]; omega⟩
  have hd7 : t7.memaddrs = t.memaddrs := by show s6.memaddrs = _; rw [hd6]
  refine Or.inr ⟨t7, rfl, ?_, fun c hc => hrest c (fun e => hc (e ▸ hinC)) (fun e => hc (e ▸ hinS)), hd7,
    by show s6.globals = _; rw [hg6], by show s6.code = _; rw [hc6],
    fun y hy => by show s6.locals.lookup y = _; exact hl6 y hy (by simp), ⟨_, hwl⟩⟩
  refine memoAtG_pop hinj hm b' (by omega) hC2 k rows.length jf P (by omega) (by omega) hT.cnt.2 hmR
    (by rw [← hxk]; exact hmR8) (by rw [hk1]; simp) (by rw [← hxk]; exact hW) hjf hSj hd7 ?_ ?_ hrest
    (fun i hi => ⟨fun e => hGout i hi (e ▸ hinC), fun e => hGout i hi (e ▸ hinS)⟩)
  · show (if gl.C = gl.C then _ else _) = _; simp only [↓reduceIte, hsub]
  · show (if gl.S + BitVec.ofNat 64 (8 * jf) = gl.C then _ else s6.memory _) = _
    rw [ite_eq_right (Ne.symm hCne), hmem6, ite_eq_left rfl]

end ConPanqueque.T
