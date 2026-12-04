import ConPanqueque.T.Decl.Flush
import ConPanqueque.Bridge.ScratchFold
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena ConRon.Bridge

/-!
# The scratch tier's two ends, in Pancake

The bracketed fold (`Bridge/ScratchFold.lean`) opens the arena's scratch tier before a value record
(`openScratch`: the store's `enableScratch`) and drops it after (con-ron's `dropScratch`: the caches flushed,
then the store's `dropScratch`).  Both ends replace every scratch table of the four stores by the empty table
and set the four stores' scratch flags; the port does exactly that:

* `clearAll`: the scratch tier's table of each of the 19 kinds cleared in turn (`clearCode`: the slots in
  use zeroed row by row, the row count and the key-heap top reset);
* `flagStores b`: the four flag words set to `b`;
* `closeK` flushes the caches first (`flushCode`, as the step's own flush).

`sr_scrSet`: after the clears and the flag stores the memory represents the twin state whose store has the
same persistent tier, an empty scratch tier and flag `b` (`ScrSet`); every other region (memos, caches,
environment, value heap) is untouched, being apart from the store tables and the flag words.  The layout facts
this needs beyond `CtxOK` (each kind's separation, the flag words apart from the descriptors) are `ScrLay`.
-/

namespace ConPanqueque.T.Decl

open ConPanqueque.T ConPanqueque.T.Ex ConPanqueque.T.Knot ConPanqueque.T.Big ConPanqueque.T.WC
open ConPanqueque.V.Enc

/-- What the scratch tier's two ends need of the layout beyond `CtxOK`: every kind's separation facts, and the
flag words apart from the store descriptors and the memo descriptors. -/
structure ScrLay (C : Ctx) : Prop where
  sep : ∀ k, k < 19 → SepK C.L C.FLn C.FLl C.FLs C.FLe C.KB 0 k
  fld : ∀ F k tier m, (F = C.FLn ∨ F = C.FLl ∨ F = C.FLs ∨ F = C.FLe) → k < 19 → tier < 2 → m < 8 →
    F ≠ descAddr C.L k tier + BitVec.ofNat 64 (8 * m)
  flm : ∀ F r m, (F = C.FLn ∨ F = C.FLl ∨ F = C.FLs ∨ F = C.FLe) → m < 8 → F ≠ C.mG r + BitVec.ofNat 64 (8 * m)
  /-- The scratch tables are not growable: their live size is the band (they are cleared with the static mask). -/
  full : ∀ k, k < 19 → (C.L.geo k 1).b0 = (C.L.geo k 1).b

/-! ## The code -/

/-- Clear the scratch table of each kind in `ks`. -/
def clearAll (L : Layout) : List Nat → ProgHOL 64 → ProgHOL 64
  | [], rest => rest
  | k :: ks, rest => clearCode (L.geo k 1) (clearAll L ks rest)

/-- The four scratch flags set to `b`. -/
def flagStores (b : BitVec 64) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (.store (.var .global gFln) (.const b)) (.seq (.store (.var .global gFll) (.const b))
  (.seq (.store (.var .global gFls) (.const b)) (.seq (.store (.var .global gFle) (.const b)) rest)))

/-- The 19 kinds. -/
def kinds : List Nat := List.range 19

/-- Open the scratch tier: every scratch table emptied, the flags set. -/
def openK (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 := clearAll C.L kinds (flagStores 1 rest)

/-- Drop the scratch tier: the caches flushed, every scratch table emptied, the flags cleared. -/
def closeK (C : Ctx) (rest : ProgHOL 64) : ProgHOL 64 :=
  flushCode C (flushRegions false) (clearAll C.L kinds (flagStores 0 rest))

section
variable {σ : Type}

/-! ## One table cleared -/

/-- The table's mask word at `C + 16` holds the full mask `n − 1`. -/
def MaskFull (t : PState σ) (g : VGeo) : Prop :=
  g.C.toNat + 24 ≤ g.S.toNat ∧ t.memaddrs (g.C + 16) ∧ t.memory (g.C + 16) = .word (BitVec.ofNat 64 (g.n - 1))

theorem maskFull_frame {α : Type} {enc : α → List (BitVec 64)} {rows : List α} {ders : List (BitVec 64 × BitVec 64)}
    {slots : List Nat} {hu : Nat} {t u : PState σ} {g : VGeo} (h : MaskFull t g) (hT : VT t enc rows ders slots g hu)
    (hm : ∀ c, inR g c → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs) : MaskFull u g := by
  obtain ⟨h1, h2, h3⟩ := h
  have lK := hT.layK; have lD := hT.layD; have lR := hT.layR; have lS := hT.layS
  have e16 : (g.C + 16).toNat = g.C.toNat + 16 := tn16 _ (by omega)
  exact ⟨h1, by rw [hd]; exact h2, by rw [hm _ ⟨by rw [e16]; omega, by rw [e16]; omega⟩]; exact h3⟩

/-- A table region holding no row (the key type is irrelevant to an empty table), its mask word full. -/
def EmptyVT (t : PState σ) (g : VGeo) : Prop :=
  VT t (fun (_ : Unit) => ([] : List (BitVec 64))) [] [] (List.replicate g.n 0) g 0 ∧ MaskFull t g

theorem vt_empty_enc {α : Type} {t : PState σ} {g : VGeo} (h : EmptyVT t g) (enc : α → List (BitVec 64)) :
    VT t enc [] [] (List.replicate g.n 0) g 0 :=
  ⟨h.1.slot, fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp), h.1.cnt, h.1.top, h.1.hu_le, h.1.dlen,
    fun i hi => absurd hi (by simp), h.1.le, h.1.room, h.1.hroom, h.1.layC, h.1.layS, h.1.layR, h.1.layD, h.1.layK⟩

theorem emptyVT_frame {t u : PState σ} {g : VGeo} (h : EmptyVT t g) (hm : ∀ c, inR g c → u.memory c = t.memory c)
    (hd : u.memaddrs = t.memaddrs) : EmptyVT u g :=
  ⟨vt_frame h.1 hm hd, maskFull_frame h.2 h.1 hm hd⟩

/-- A table that some key type's table occupies (what `clearCode` needs). -/
def ClearIn (t : PState σ) (g : VGeo) : Prop :=
  ∃ (α : Type) (enc : α → List (BitVec 64)) (rows : List α) (ders : List (BitVec 64 × BitVec 64))
    (slots : List Nat) (hu : Nat), VT t enc rows ders slots g hu ∧ ConsModel.Inv (homeV enc g.b) rows slots g.n ∧
      MaskFull t g

theorem clearIn_frame {t u : PState σ} {g : VGeo} (h : ClearIn t g) (hm : ∀ c, inR g c → u.memory c = t.memory c)
    (hd : u.memaddrs = t.memaddrs) : ClearIn u g := by
  obtain ⟨α, enc, rows, ders, slots, hu, hT, hinv, hM⟩ := h
  exact ⟨α, enc, rows, ders, slots, hu, vt_frame hT hm hd, hinv, maskFull_frame hM hT hm hd⟩

/-- `clearCode g rest` on a table: afterwards it holds no row, memory outside its region is untouched, and
only `cj0` among the locals changed. -/
theorem clearCode_gen (t : PState σ) (g : VGeo) (hin : ClearIn t g) (hn : g.n = 2 ^ g.b) (hb : g.b ≤ 56)
    (hcap : g.cap < 2 ^ 30) (rest : ProgHOL 64) (w0 : BitVec 64)
    (hw0 : t.locals.lookup lJ0 = some (.val (.word w0))) :
    Stop (evaluateHOLFiniteState t (clearCode g rest)).1 ∨
    ∃ t4 : PState σ, evaluateHOLFiniteState t (clearCode g rest) = evaluateHOLFiniteState t4 rest ∧
      EmptyVT t4 g ∧ (∀ c, ¬ inR g c → t4.memory c = t.memory c) ∧
      t4.memaddrs = t.memaddrs ∧ t4.globals = t.globals ∧ t4.code = t.code ∧
      (∀ y, y ≠ lJ0 → t4.locals.lookup y = t.locals.lookup y) ∧ ∃ w, t4.locals.lookup lJ0 = some (.val (.word w)) := by
  obtain ⟨α, enc, rows, ders, slots, hu, hT, hinv, hM⟩ := hin
  have lC := hT.layC; have lS := hT.layS; have lR := hT.layR; have lD := hT.layD; have lK := hT.layK
  have hn56 : g.n ≤ 2 ^ 56 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  unfold clearCode
  rcases rowClear_spec t g enc rows ders slots hu hT hinv hn hb hcap w0 hw0 with hs | ⟨hn1, hz, hfr, hd2, hc2, hg2, hta2, hl2, hjw⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  have e1 : evaluateHOLFiniteState t (rowClear g) = (none, (evaluateHOLFiniteState t (rowClear g)).2) := by
    rw [← hn1]
  rw [seq_normal _ e1]
  generalize (evaluateHOLFiniteState t (rowClear g)).2 = t2 at hz hfr hd2 hc2 hg2 hta2 hl2 hjw
  have hdom : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)) := fun j hj' => by
    obtain ⟨_, _, _, a, _⟩ := hT.slot j hj'; exact a
  have hCd : t2.memaddrs g.C := by rw [hd2]; exact hT.cnt.1
  rw [seq_normal _ (store_word t2 (.const g.C) (.const 0) g.C 0 (eval_const t2 _) (eval_const t2 0) hCd)]
  let t3 : PState σ := { t2 with memory := fun c => (if c = g.C then HolWordLab.word 0 else t2.memory c) }
  have hC8 : t3.memaddrs (g.C + 8) := by show t2.memaddrs _; rw [hd2]; exact hT.top.1
  rw [seq_normal _ (store_word t3 (.const (g.C + 8)) (.const g.KH) (g.C + 8) g.KH (eval_const t3 _)
    (eval_const t3 _) hC8)]
  let t4 : PState σ := { t3 with memory := fun c => (if c = g.C + 8 then HolWordLab.word g.KH else t3.memory c) }
  have hCne : g.C ≠ g.C + 8 := kb_ne_kb8 _
  have hCval : (g.C).toNat + 8 < 2 ^ 64 := by omega
  have hSne : ∀ j, j < g.n → g.S + BitVec.ofNat 64 (8 * j) ≠ g.C ∧ g.S + BitVec.ofNat 64 (8 * j) ≠ g.C + 8 := by
    intro j hj'
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> have := congrArg BitVec.toNat x
    · rw [toNat_add_of_lt _ _ (by omega)] at this; omega
    · rw [toNat_add_of_lt _ _ (by omega), toNat_add8 _ hCval] at this; omega
  have m4 : ∀ c, t4.memory c = if c = g.C + 8 then .word g.KH else if c = g.C then .word 0 else t2.memory c :=
    fun c => rfl
  have hout : ∀ c, ¬ inR g c → t4.memory c = t.memory c := by
    intro c hc
    have hc1 : c ≠ g.C + 8 := fun e => hc (by rw [e]; refine ⟨?_, ?_⟩ <;> rw [toNat_add8 _ hCval] <;> omega)
    have hc2 : c ≠ g.C := fun e => hc (by rw [e]; exact ⟨Nat.le_refl _, by omega⟩)
    rw [m4, ite_eq_right hc1, ite_eq_right hc2, hfr c (fun j hj' e => hc (by
      rw [e]; refine ⟨?_, ?_⟩ <;> rw [toNat_add_of_lt _ _ (by omega)] <;> omega))]
  have hVT0 : VT t4 (fun (_ : Unit) => ([] : List (BitVec 64))) [] [] (List.replicate g.n 0) g 0 := by
    refine ⟨fun j hj' => ⟨0, by simp [hj'], by decide, ?_, ?_⟩, fun i hi => absurd hi (by simp),
      fun i hi => absurd hi (by simp), ⟨by show t2.memaddrs _; exact hCd, ?_⟩, ⟨hC8, ?_⟩, Nat.zero_le _, rfl,
      fun i hi => absurd hi (by simp), Nat.zero_le _, fun i hi => ?_, fun i hi => ?_, lC, lS, lR, lD, lK⟩
    · show t2.memaddrs _; rw [hd2]; exact hdom j hj'
    · rw [m4, ite_eq_right (hSne j hj').2, ite_eq_right (hSne j hj').1, hz j hj']; rfl
    · rw [m4, ite_eq_right hCne]; simp
    · rw [m4]; simp
    · have := hT.room i hi; show t2.memaddrs _ ∧ _; rw [hd2]; exact this
    · have := hT.hroom i hi; show t2.memaddrs _; rw [hd2]; exact this
  have hVT : EmptyVT t4 g := by
    obtain ⟨m1, m2, m3⟩ := hM
    have e16 : (g.C + 16).toNat = g.C.toNat + 16 := tn16 _ (by omega)
    refine ⟨hVT0, m1, by show t2.memaddrs _; rw [hd2]; exact m2, ?_⟩
    have h1 : g.C + 16 ≠ g.C + 8 := fun e => by
      have := congrArg BitVec.toNat e; rw [e16, toNat_add8 _ hCval] at this; omega
    have h2 : g.C + 16 ≠ g.C := fun e => by have := congrArg BitVec.toNat e; rw [e16] at this; omega
    rw [m4, ite_eq_right h1, ite_eq_right h2, hfr _ (fun j hj' e => by
      have := congrArg BitVec.toNat e; rw [e16, toNat_add_of_lt _ _ (by omega)] at this; omega)]
    exact m3
  have hd4 : t4.memaddrs = t.memaddrs := by show t2.memaddrs = _; rw [hd2]
  refine Or.inr ⟨t4, rfl, hVT, hout, hd4, by show t2.globals = _; rw [hg2], by show t2.code = _; rw [hc2],
    fun y hy => ?_, hjw⟩
  show t2.locals.lookup y = _
  exact hl2 y hy (by simp)

/-! ## Every kind's scratch table cleared -/

/-- What `clearAll` over `ks` leaves: every listed table empty, memory outside them as it was. -/
def ClearPost (L : Layout) (ks : List Nat) (t u : PState σ) : Prop :=
  (∀ k ∈ ks, EmptyVT u (L.geo k 1)) ∧ (∀ c, (∀ k ∈ ks, ¬ inR (L.geo k 1) c) → u.memory c = t.memory c) ∧
    u.memaddrs = t.memaddrs ∧ u.globals = t.globals ∧ u.code = t.code ∧
    (∀ y, y ≠ lJ0 → u.locals.lookup y = t.locals.lookup y) ∧ ∃ w, u.locals.lookup lJ0 = some (.val (.word w))

theorem clearAll_spec (L : Layout) (rest : ProgHOL 64) :
    ∀ (ks : List Nat) (t : PState σ), ks.Nodup →
      (∀ k ∈ ks, ClearIn t (L.geo k 1) ∧ (L.geo k 1).n = 2 ^ (L.geo k 1).b ∧ (L.geo k 1).b ≤ 56 ∧
        (L.geo k 1).cap < 2 ^ 30) →
      (∀ k ∈ ks, ∀ k' ∈ ks, k ≠ k' → ∀ c, inR (L.geo k 1) c → ¬ inR (L.geo k' 1) c) →
      (∃ w, t.locals.lookup lJ0 = some (.val (.word w))) →
      Stop (evaluateHOLFiniteState t (clearAll L ks rest)).1 ∨
      ∃ u : PState σ, evaluateHOLFiniteState t (clearAll L ks rest) = evaluateHOLFiniteState u rest ∧
        ClearPost L ks t u
  | [], t, _, _, _, hw => Or.inr ⟨t, rfl, fun k hk => absurd hk (by simp), fun _ _ => rfl, rfl, rfl, rfl,
      fun _ _ => rfl, hw⟩
  | k :: ks, t, hnd, hin, hdis, ⟨w0, hw0⟩ => by
    rw [show clearAll L (k :: ks) rest = clearCode (L.geo k 1) (clearAll L ks rest) from rfl]
    obtain ⟨hk0, hpow, hb, hcap⟩ := hin k (by simp)
    have hnk : k ∉ ks := (List.nodup_cons.mp hnd).1
    have hnd' : ks.Nodup := (List.nodup_cons.mp hnd).2
    rcases clearCode_gen t (L.geo k 1) hk0 hpow hb hcap (clearAll L ks rest) w0 hw0 with
      hs | ⟨t4, he, hE, hout, hd4, hg4, hc4, hl4, hj4⟩
    · exact Or.inl hs
    have hin' : ∀ k' ∈ ks, ClearIn t4 (L.geo k' 1) ∧ (L.geo k' 1).n = 2 ^ (L.geo k' 1).b ∧
        (L.geo k' 1).b ≤ 56 ∧ (L.geo k' 1).cap < 2 ^ 30 := by
      intro k' hk'
      obtain ⟨h1, h2⟩ := hin k' (by simp [hk'])
      have hne : k ≠ k' := fun e => hnk (e ▸ hk')
      exact ⟨clearIn_frame h1 (fun c hc => hout c (fun hc' => hdis k (by simp) k' (by simp [hk']) hne c hc' hc)) hd4, h2⟩
    have hdis' : ∀ a ∈ ks, ∀ b ∈ ks, a ≠ b → ∀ c, inR (L.geo a 1) c → ¬ inR (L.geo b 1) c :=
      fun a ha b hb' hab c hc => hdis a (by simp [ha]) b (by simp [hb']) hab c hc
    rcases clearAll_spec L rest ks t4 hnd' hin' hdis' hj4 with hs | ⟨u, he', hE', hout', hdu, hgu, hcu, hlu, hju⟩
    · rw [he]; exact Or.inl hs
    refine Or.inr ⟨u, he.trans he', fun k' hk' => ?_, fun c hc => ?_, hdu.trans hd4, hgu.trans hg4, hcu.trans hc4,
      fun y hy => (hlu y hy).trans (hl4 y hy), hju⟩
    · rcases List.mem_cons.mp hk' with rfl | hk''
      · refine emptyVT_frame hE (fun c hc => hout' c (fun a ha hca => ?_)) hdu
        have hne : k' ≠ a := fun e => hnk (e ▸ ha)
        exact hdis k' (by simp) a (by simp [ha]) hne c hc hca
      · exact hE' k' hk''
    · rw [hout' c (fun a ha => hc a (by simp [ha]))]
      exact hout c (hc k (by simp))

/-! ## The flags -/

theorem flagStores_run (u : PState σ) (b : BitVec 64) (rest : ProgHOL 64) (F1 F2 F3 F4 : BitVec 64)
    (g1 : u.globals.lookup gFln = some (.val (.word F1))) (g2 : u.globals.lookup gFll = some (.val (.word F2)))
    (g3 : u.globals.lookup gFls = some (.val (.word F3))) (g4 : u.globals.lookup gFle = some (.val (.word F4)))
    (d1 : u.memaddrs F1) (d2 : u.memaddrs F2) (d3 : u.memaddrs F3) (d4 : u.memaddrs F4) :
    ∃ u' : PState σ, evaluateHOLFiniteState u (flagStores b rest) = evaluateHOLFiniteState u' rest ∧
      (∀ F, (F = F1 ∨ F = F2 ∨ F = F3 ∨ F = F4) → u'.memory F = .word b) ∧
      (∀ c, c ≠ F1 → c ≠ F2 → c ≠ F3 → c ≠ F4 → u'.memory c = u.memory c) ∧
      u'.memaddrs = u.memaddrs ∧ u'.globals = u.globals ∧ u'.code = u.code ∧ u'.locals = u.locals := by
  unfold flagStores
  rw [seq_normal _ (store_word u _ (.const b) F1 b (eval_gv u gFln F1 g1) (eval_const u b) d1)]
  let u1 : PState σ := { u with memory := fun c => if c = F1 then .word b else u.memory c }
  rw [seq_normal _ (store_word u1 _ (.const b) F2 b (eval_gv u1 gFll F2 g2) (eval_const u1 b) d2)]
  let u2 : PState σ := { u1 with memory := fun c => if c = F2 then .word b else u1.memory c }
  rw [seq_normal _ (store_word u2 _ (.const b) F3 b (eval_gv u2 gFls F3 g3) (eval_const u2 b) d3)]
  let u3 : PState σ := { u2 with memory := fun c => if c = F3 then .word b else u2.memory c }
  rw [seq_normal _ (store_word u3 _ (.const b) F4 b (eval_gv u3 gFle F4 g4) (eval_const u3 b) d4)]
  refine ⟨_, rfl, fun F hF => ?_, fun c h1 h2 h3 h4 => ?_, rfl, rfl, rfl, rfl⟩
  · show (if F = F4 then _ else if F = F3 then _ else if F = F2 then _ else if F = F1 then _ else _) = _
    by_cases e4 : F = F4
    · simp [e4]
    by_cases e3 : F = F3
    · simp [e4, e3]
    by_cases e2 : F = F2
    · simp [e4, e3, e2]
    have e1 : F = F1 := by rcases hF with h | h | h | h <;> first | exact h | exact absurd h ‹_›
    simp [e4, e3, e2, e1]
  · show (if c = F4 then _ else if c = F3 then _ else if c = F2 then _ else if c = F1 then _ else _) = _
    simp [h1, h2, h3, h4]

/-! ## The store with its scratch tier emptied -/

/-- The twin store with the same persistent tier, an empty scratch tier and flag `b` in all four stores:
`enableScratch` (`b = true`) and `dropScratch` (`b = false`). -/
def scrStore (st : EStore) (b : Bool) : EStore :=
  ⟨⟨⟨⟨st.lss.ls.ns.pers, NTables.empty, b⟩, st.lss.ls.pers, LTables.empty, b⟩, st.lss.pers, LsTables.empty, b⟩,
    st.pers, ETables.empty, b⟩

theorem scrStore_enable (st : EStore) : st.enableScratch = scrStore st true := rfl
theorem scrStore_drop (st : EStore) : st.dropScratch = scrStore st false := rfl

theorem live_self (g : VGeo) (hn : g.n = 2 ^ g.b) : g.live g.b = g := by
  cases g; simp only [VGeo.live] at hn ⊢; rw [hn]

/-- An emptied table region represents the empty table of any key type the old one had (a table whose live
size is its band). -/
theorem tabAt_empty {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    {t u : PState σ} {L : Layout} {k tier : Nat} {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64}
    {tb : Tbl α ι δ} {mkI : Nat → ι} (h : TabAt t L k tier enc dW tb mkI) (hE : EmptyVT u (L.geo k tier))
    (hfull : (L.geo k tier).b0 = (L.geo k tier).b)
    (hdesc : ∀ m, m < 8 → u.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) =
      t.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)))
    (hd : u.memaddrs = t.memaddrs) : TabAt u L k tier enc dW Tbl.empty mkI := by
  obtain ⟨hD, hc, rows, ders, slots, hu, hR⟩ := h
  have hgeo := hR.geo
  have hn : (L.geo k tier).n = 2 ^ (L.geo k tier).b := hgeo.1
  have hls := live_self (L.geo k tier) hn
  obtain ⟨-, -, hM⟩ := hE.2
  refine ⟨fun m hm => by rw [hd, hdesc m hm]; exact hD m hm, hc, [], [], List.replicate (L.geo k tier).n 0, 0,
    ⟨⟨(L.geo k tier).b, Nat.le_of_eq hfull, Nat.le_refl _, ?_, ?_, ?_, ?_⟩, hgeo,
      fun j hj => by rw [hd]; exact hR.sroom j hj, ⟨rfl, fun a => by simp [Tbl.empty]⟩, rfl⟩⟩
  · rw [hls]; exact vt_empty_enc hE enc
  · rw [hn]; exact inv_zero _ _ (Nat.two_pow_pos _) (fun a => Nat.mod_lt _ (Nat.two_pow_pos _))
  · exact hE.2.2.1
  · rw [hM, hn]

/-- **The store representation after the scratch tier's tables are emptied and the flags set to `b`.** -/
theorem srep_scr {t u : PState σ} {L : Layout} {FLn FLl FLs FLe KB : BitVec 64} {st : EStore}
    (h : SRep t L FLn FLl FLs FLe st) (hsep : ∀ k, k < 19 → SepK L FLn FLl FLs FLe KB 0 k)
    (hfd : ∀ F k tier m, (F = FLn ∨ F = FLl ∨ F = FLs ∨ F = FLe) → k < 19 → tier < 2 → m < 8 →
      F ≠ descAddr L k tier + BitVec.ofNat 64 (8 * m))
    (hfull : ∀ k, k < 19 → (L.geo k 1).b0 = (L.geo k 1).b)
    (b : Bool) (hE : ∀ k, k < 19 → EmptyVT u (L.geo k 1))
    (hfr : ∀ c, (∀ k, k < 19 → ¬ inR (L.geo k 1) c) → c ≠ FLn → c ≠ FLl → c ≠ FLs → c ≠ FLe →
      u.memory c = t.memory c)
    (hfl : ∀ F, (F = FLn ∨ F = FLl ∨ F = FLs ∨ F = FLe) → u.memory F = .word (if b then 1 else 0))
    (hd : u.memaddrs = t.memaddrs) : SRep u L FLn FLl FLs FLe (scrStore st b) := by
  have hdesc : ∀ k tier m, k < 19 → tier < 2 → m < 8 → u.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) =
      t.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) := fun k tier m hk ht hm =>
    hfr _ (fun k' hk' => ((hsep k' hk').dsc k tier m hk ht hm).2.1)
      (hfd _ k tier m (Or.inl rfl) hk ht hm).symm (hfd _ k tier m (Or.inr (Or.inl rfl)) hk ht hm).symm
      (hfd _ k tier m (Or.inr (Or.inr (Or.inl rfl))) hk ht hm).symm
      (hfd _ k tier m (Or.inr (Or.inr (Or.inr rfl))) hk ht hm).symm
  have hreg : ∀ k c, k < 19 → inR (L.geo k 0) c → u.memory c = t.memory c := fun k c hk hc => by
    have hn : ∀ F, (F = FLn ∨ F = FLl ∨ F = FLs ∨ F = FLe) → c ≠ F := fun F hF e =>
      ((hsep k hk).fls F hF).1 (e ▸ hc)
    refine hfr c (fun k' hk' hc' => ?_) (hn _ (Or.inl rfl)) (hn _ (Or.inr (Or.inl rfl)))
      (hn _ (Or.inr (Or.inr (Or.inl rfl)))) (hn _ (Or.inr (Or.inr (Or.inr rfl))))
    by_cases e : k' = k
    · subst e; exact (hsep k' hk').dis c hc hc'
    · exact ((hsep k' hk').oth k 0 c hk (by decide) (Ne.symm e) hc).2 hc'
  have P : ∀ k, k < 19 → ∀ {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
      {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι},
      TabAt t L k 0 enc dW tb mkI → TabAt u L k 0 enc dW tb mkI :=
    fun k hk _ _ _ _ _ _ _ _ _ _ _ hT =>
      tabAt_frame hT (fun m hm => hdesc k 0 m hk (by decide) hm) (fun c hc => hreg k c hk hc) hd
  have S : ∀ k, k < 19 → ∀ {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
      {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι},
      TabAt t L k 1 enc dW tb mkI → TabAt u L k 1 enc dW Tbl.empty mkI :=
    fun k hk _ _ _ _ _ _ _ _ _ _ _ hT => tabAt_empty hT (hE k hk) (hfull k hk) (fun m hm => hdesc k 1 m hk (by decide) hm) hd
  have F : ∀ F, (F = FLn ∨ F = FLl ∨ F = FLs ∨ F = FLe) → t.memaddrs F →
      u.memaddrs F ∧ u.memory F = .word (if b then 1 else 0) := fun F hF ha => ⟨by rw [hd]; exact ha, hfl F hF⟩
  refine ⟨⟨F _ (Or.inr (Or.inr (Or.inr rfl))) h.e.fl.1,
    P 9 (by decide) h.e.p0, P 10 (by decide) h.e.p1, P 11 (by decide) h.e.p2, P 12 (by decide) h.e.p3,
    P 13 (by decide) h.e.p4, P 14 (by decide) h.e.p5, P 15 (by decide) h.e.p6, P 16 (by decide) h.e.p7,
    P 17 (by decide) h.e.p8, P 18 (by decide) h.e.p9,
    S 9 (by decide) h.e.s0, S 10 (by decide) h.e.s1, S 11 (by decide) h.e.s2, S 12 (by decide) h.e.s3,
    S 13 (by decide) h.e.s4, S 14 (by decide) h.e.s5, S 15 (by decide) h.e.s6, S 16 (by decide) h.e.s7,
    S 17 (by decide) h.e.s8, S 18 (by decide) h.e.s9⟩,
    ⟨F _ (Or.inr (Or.inr (Or.inl rfl))) h.ls.fl.1, P 8 (by decide) h.ls.pl, S 8 (by decide) h.ls.sl⟩,
    ⟨F _ (Or.inr (Or.inl rfl)) h.l.fl.1, P 3 (by decide) h.l.pz, P 4 (by decide) h.l.ps, P 5 (by decide) h.l.pm,
      P 6 (by decide) h.l.pi, P 7 (by decide) h.l.pp, S 3 (by decide) h.l.sz, S 4 (by decide) h.l.ss,
      S 5 (by decide) h.l.sm, S 6 (by decide) h.l.si, S 7 (by decide) h.l.sp⟩,
    ⟨F _ (Or.inl rfl) h.n.fl.1, P 0 (by decide) h.n.pa, P 1 (by decide) h.n.ps, P 2 (by decide) h.n.pn,
      S 0 (by decide) h.n.sa, S 1 (by decide) h.n.ss, S 2 (by decide) h.n.sn⟩⟩

/-! ## The whole invariant across the scratch tier's two ends -/

/-- **`SR` after the clears and the flag stores**: the twin store is `scrStore s.store b`; the caller supplies
the twin facts at it. -/
theorem sr_scrSet {C : Ctx} {s : AState} {t u : PState σ} (hok : CtxOK C) (hsl : ScrLay C) (hsr : SR C s t)
    (b : Bool) (hE : ∀ k, k < 19 → EmptyVT u (C.L.geo k 1))
    (hfr : ∀ c, (∀ k, k < 19 → ¬ inR (C.L.geo k 1) c) → c ≠ C.FLn → c ≠ C.FLl → c ≠ C.FLs → c ≠ C.FLe →
      u.memory c = t.memory c)
    (hfl : ∀ F, (F = C.FLn ∨ F = C.FLl ∨ F = C.FLs ∨ F = C.FLe) → u.memory F = .word (if b then 1 else 0))
    (hd : u.memaddrs = t.memaddrs) (hg : u.globals = t.globals) (hc : u.code = t.code)
    (hwf : StoreWF (scrStore s.store b)) (hen : EnvDen C.fe C.pins (scrStore s.store b))
    (hfloor : Ext C.St (scrStore s.store b)) (hco : CachesOK { s with store := scrStore s.store b }) :
    SR C { s with store := scrStore s.store b } u := by
  have U : ∀ c, ¬ inAny C.L c → (∀ F, (F = C.FLn ∨ F = C.FLl ∨ F = C.FLs ∨ F = C.FLe) → c ≠ F) →
      u.memory c = t.memory c := fun c hc hF =>
    hfr c (fun k hk hin => hc ⟨k, 1, hk, by decide, hin⟩) (hF _ (Or.inl rfl)) (hF _ (Or.inr (Or.inl rfl)))
      (hF _ (Or.inr (Or.inr (Or.inl rfl)))) (hF _ (Or.inr (Or.inr (Or.inr rfl))))
  have UM : ∀ r c, inR (C.mg r) c → u.memory c = t.memory c := fun r c hc =>
    U c (hok.memoOut r c hc) (fun F hF e => hok.flMemo r F hF (e ▸ hc))
  have UD : ∀ r j, j < 8 → u.memory (C.mG r + BitVec.ofNat 64 (8 * j)) = t.memory (C.mG r + BitVec.ofNat 64 (8 * j)) :=
    fun r j hj => U _ (hok.mdescOut r j hj) (fun F hF e => hsl.flm F r j hF hj e.symm)
  refine ⟨srep_scr hsr.rep hsl.sep hsl.fld hsl.full b hE hfr hfl hd,
    by rw [hg]; exact hsr.gdir, by rw [hg]; exact hsr.gfln, by rw [hg]; exact hsr.gfll, by rw [hg]; exact hsr.gfls,
    by rw [hg]; exact hsr.gfle, by rw [hg]; exact hsr.gkb, by rw [hc]; exact hsr.code,
    fun j hj => by rw [hd]; exact hsr.kbuf j hj,
    fun k => memoAt_frame (hsr.memo k) (UM _) (UD _) hd,
    fun k => memoAtN_frame (hsr.memoN k) (UM _) (UD _) hd,
    fun k => cacheAt_frame (hsr.cache k) (UM _) (UD _) hd,
    modeAt_frame hsr.mode (fun b k => UM _) (fun b k => UD _) hd (by rw [hg]),
    envAt_frame hsr.env (fun b => UM _) (fun b => UD _)
      (fun i hi => U _ (hok.envOut i hi) (fun F hF => hok.flEnv i F hi hF)) hd ⟨by rw [hg], by rw [hg]⟩,
    hsr.pins,
    heapEx_frame hsr.heap (fun i hi => U _ (hok.heapOut i hi) (fun F hF => hok.flHeap i F hi hF)) hd (by rw [hg]),
    hwf, hen, hfloor, hco⟩

theorem persCV_of_persCI {ci : IConstantInfo} (h : PersCI ci) : PersCV ci.toConstantVal := by
  cases ci with
  | axiomInfo v => exact h
  | defnInfo v e hint => exact h.1
  | thmInfo v => exact h
  | indInfo v c => exact h.1
  | ctorInfo v a b T => exact h.1
  | recInfo v a b c rs => exact h.1

theorem isSomeN_pext {st st' : EStore} (hx : PExt st st') {n : NIdx} (hp : PersN n)
    (h : (denoteN st.ns n).isSome = true) : (denoteN st'.ns n).isSome = true := by
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp h
  rw [denoteN_pext hx hp hx']; rfl

theorem isSomeE_pext {st st' : EStore} (hx : PExt st st') {e : EIdx} (hp : PersE e)
    (h : (denoteE st e).isSome = true) : (denoteE st' e).isSome = true := by
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp h
  rw [denoteE_pext hx hp hx']; rfl

theorem isSomeL_pext {st st' : EStore} (hx : PExt st st') {l : LIdx} (hp : PersL l)
    (h : (denoteL st.ls l).isSome = true) : (denoteL st'.ls l).isSome = true := by
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp h
  rw [denoteL_pext hx hp hx']; rfl

/-- The environment's denotation facts across a persistent extension, at a persistent index. -/
theorem envDen_pmono {fe : IFEnv} {p : Pins} {st st' : EStore} (h : EnvDen fe p st)
    (hpf : ConPanqueque.Bridge.PersFE fe) (hz : PersL p.zeroLevel) (hx : PExt st st') : EnvDen fe p st' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun c ci hc => ?_, fun T tbl hT => ?_, denoteL_pext hx hz h3, fun c cv mI rP isK rules hc rl hrl => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h1 c ci hc
    have hpc := (hpf.find c ci hc).2
    have hcv := persCV_of_persCI hpc
    refine ⟨fun n hn => isSomeN_pext hx (hcv.levelParams n hn) (a1 n hn), isSomeE_pext hx hcv.type a2, a3,
      fun cv v hint e => ?_, a5⟩
    subst e
    exact isSomeE_pext hx hpc.2 (a4 cv v hint rfl)
  · obtain ⟨a1, a2, a3, a4⟩ := h2 T tbl hT
    have hpt := (hpf.tbl T tbl hT).2
    exact ⟨fun n hn => isSomeN_pext hx (hpt.levelParams n hn) (a1 n hn),
      fun b hb => isSomeE_pext hx (hpt.bodies b hb) (a2 b hb), a3, a4⟩
  · obtain ⟨a1, a2⟩ := h4 c cv mI rP isK rules hc rl hrl
    have hpr : PersRule rl := (hpf.find c _ hc).2.2 rl hrl
    have hfire := hpr.fire
    refine ⟨fun lv hlv => ?_, fun lv pins e q hq => ?_⟩
    · obtain ⟨b1, b2⟩ := a1 lv hlv
      have hpl : PersLList lv := by
        rcases hlv with ⟨pins, e⟩ | e <;> rw [e] at hfire
        · exact hfire.1
        · exact hfire
      exact ⟨fun u hu => isSomeL_pext hx (hpl u hu) (b1 u hu), b2⟩
    · have hpe : PersEList pins := by rw [e] at hfire; exact hfire.2
      exact isSomeE_pext hx (hpe q hq) (a2 lv pins e q hq)

/-- The twin's half of the scratch tier's ends past the flush: the store becomes `scrStore s.store b`. -/
def scrOp (b : Bool) : AM Unit := fun s => .ok ((), { s with store := scrStore s.store b })

theorem clearIn_of_tab {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    {t : PState σ} {L : Layout} {k tier : Nat} {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64}
    {tb : Tbl α ι δ} {mkI : Nat → ι} (h : TabAt t L k tier enc dW tb mkI)
    (hfull : (L.geo k tier).b0 = (L.geo k tier).b) : ClearIn t (L.geo k tier) := by
  obtain ⟨-, -, rows, ders, slots, hu, hR⟩ := h
  obtain ⟨b', hb0, hbb, hT, hinv, hC1, hC2⟩ := hR.live
  have hgeo := hR.geo
  have hn : (L.geo k tier).n = 2 ^ (L.geo k tier).b := hgeo.1
  have hbe : b' = (L.geo k tier).b := by omega
  subst hbe
  rw [live_self _ hn] at hT
  refine ⟨α, enc, rows, ders, slots, hu, hT, by rw [hn]; exact hinv, hgeo.2.2.2.1, hC1, by rw [hC2, hn]⟩

theorem clearIn_of_srep {t : PState σ} {L : Layout} {FLn FLl FLs FLe : BitVec 64} {st : EStore}
    (h : SRep t L FLn FLl FLs FLe st) (hf : ∀ k, k < 19 → (L.geo k 1).b0 = (L.geo k 1).b) :
    ∀ k, k < 19 → ClearIn t (L.geo k 1)
  | 0, hk => clearIn_of_tab h.n.sa (hf 0 hk) | 1, hk => clearIn_of_tab h.n.ss (hf 1 hk)
  | 2, hk => clearIn_of_tab h.n.sn (hf 2 hk)
  | 3, hk => clearIn_of_tab h.l.sz (hf 3 hk) | 4, hk => clearIn_of_tab h.l.ss (hf 4 hk)
  | 5, hk => clearIn_of_tab h.l.sm (hf 5 hk)
  | 6, hk => clearIn_of_tab h.l.si (hf 6 hk) | 7, hk => clearIn_of_tab h.l.sp (hf 7 hk)
  | 8, hk => clearIn_of_tab h.ls.sl (hf 8 hk)
  | 9, hk => clearIn_of_tab h.e.s0 (hf 9 hk) | 10, hk => clearIn_of_tab h.e.s1 (hf 10 hk)
  | 11, hk => clearIn_of_tab h.e.s2 (hf 11 hk)
  | 12, hk => clearIn_of_tab h.e.s3 (hf 12 hk) | 13, hk => clearIn_of_tab h.e.s4 (hf 13 hk)
  | 14, hk => clearIn_of_tab h.e.s5 (hf 14 hk)
  | 15, hk => clearIn_of_tab h.e.s6 (hf 15 hk) | 16, hk => clearIn_of_tab h.e.s7 (hf 16 hk)
  | 17, hk => clearIn_of_tab h.e.s8 (hf 17 hk)
  | 18, hk => clearIn_of_tab h.e.s9 (hf 18 hk)
  | k + 19, hk => absurd hk (by omega)

theorem am_bind_ok {α β : Type} {m : AM α} {k : α → AM β} {s s1 : AState} {a : α} (h : m s = .ok (a, s1)) :
    (m >>= k) s = k a s1 := by
  rw [AM.bind_apply, h]; rfl

/-- **The clears and the flag stores** against `scrOp b`: the continuation runs from the invariant at the
twin state whose store is `scrStore s.store b`, given the twin facts there. -/
theorem specR_scrI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (hok : CtxOK C) (hsl : ScrLay C)
    (hj : lJ0 ∈ D) (b : Bool)
    (hwf : StoreWF (scrStore s.store b)) (hen : EnvDen C.fe C.pins (scrStore s.store b))
    (hfloor : Ext C.St (scrStore s.store b)) (hco : CachesOK { s with store := scrStore s.store b })
    (hk : SpecR (Inv C { s with store := scrStore s.store b } (Γ.kill [lJ0]) [] D) rest
      { s with store := scrStore s.store b } (k ()) R) :
    SpecR (Inv C s Γ M D) (clearAll C.L kinds (flagStores (if b then 1 else 0) rest)) s (scrOp b >>= k) R := by
  intro t ht
  have hsr := ht.sr
  have hsep := hsl.sep
  rcases clearAll_spec C.L (flagStores (if b then 1 else 0) rest) kinds t (List.nodup_range)
      (fun k hk => by
        have hk' : k < 19 := List.mem_range.mp hk
        exact ⟨clearIn_of_srep hsr.rep hsl.full k hk', ((hsep k hk').pow 1 (by decide)).1,
          ((hsep k hk').pow 1 (by decide)).2, by have := (hsep k hk').cap 1 (by decide); omega⟩)
      (fun k hk k' hk' hne c hc => ((hsep k' (List.mem_range.mp hk')).oth k 1 c (List.mem_range.mp hk) (by decide)
        hne hc).2)
      (ht.decl lJ0 hj) with hs | ⟨u, he, hE, hout, hdu, hgu, hcu, hlu, hju⟩
  · exact Or.inl hs
  rw [he]
  obtain ⟨u', he', hfl', hfr', hdu', hgu', hcu', hlu'⟩ := flagStores_run u (if b then 1 else 0) rest C.FLn C.FLl C.FLs
    C.FLe (by rw [hgu]; exact hsr.gfln) (by rw [hgu]; exact hsr.gfll) (by rw [hgu]; exact hsr.gfls)
    (by rw [hgu]; exact hsr.gfle) (by rw [hdu]; exact hsr.rep.n.fl.1) (by rw [hdu]; exact hsr.rep.l.fl.1)
    (by rw [hdu]; exact hsr.rep.ls.fl.1) (by rw [hdu]; exact hsr.rep.e.fl.1)
  rw [he']
  have hflN : ∀ k, k < 19 → ∀ c, inR (C.L.geo k 1) c → c ≠ C.FLn ∧ c ≠ C.FLl ∧ c ≠ C.FLs ∧ c ≠ C.FLe :=
    fun k hk c hc => ⟨fun e => ((hsep k hk).fls _ (Or.inl rfl)).2.1 (e ▸ hc),
      fun e => ((hsep k hk).fls _ (Or.inr (Or.inl rfl))).2.1 (e ▸ hc),
      fun e => ((hsep k hk).fls _ (Or.inr (Or.inr (Or.inl rfl)))).2.1 (e ▸ hc),
      fun e => ((hsep k hk).fls _ (Or.inr (Or.inr (Or.inr rfl)))).2.1 (e ▸ hc)⟩
  have hsr' : SR C { s with store := scrStore s.store b } u' := by
    refine sr_scrSet hok hsl hsr b (fun k hk => emptyVT_frame (hE k (List.mem_range.mpr hk))
        (fun c hc => by obtain ⟨a1, a2, a3, a4⟩ := hflN k hk c hc; exact hfr' c a1 a2 a3 a4) hdu')
      (fun c hc h1 h2 h3 h4 => by
        rw [hfr' c h1 h2 h3 h4]; exact hout c (fun k hk => hc k (List.mem_range.mp hk)))
      (fun F hF => by rw [hfl' F hF]) (hdu'.trans hdu) (hgu'.trans hgu) (hcu'.trans hcu)
      hwf hen hfloor hco
  have hinv := inv_after_clear ht hsr' (fun y hy => by rw [hlu']; exact hlu y hy) (by rw [hlu']; exact hju)
  rcases hk u' hinv with hs | ⟨w, hw, a, s', hm, hR⟩
  · exact Or.inl hs
  exact Or.inr ⟨w, hw, a, s', by rw [am_bind_ok (rfl : scrOp b s = _)]; exact hm, hR⟩

/-- **Opening the scratch tier** (`openScratch`) at a boundary, where the tier is closed. -/
theorem specR_openI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (hok : CtxOK C) (hsl : ScrLay C)
    (hj : lJ0 ∈ D) (hoff : s.store.scratchOn = false)
    (hk : SpecR (Inv C { s with store := s.store.enableScratch } (Γ.kill [lJ0]) [] D) rest
      { s with store := s.store.enableScratch } (k ()) R) :
    SpecR (Inv C s Γ M D) (openK C rest) s (ConPanqueque.Bridge.openScratch >>= k) R := by
  intro t ht
  have hsr := ht.sr
  have hx : Ext s.store (scrStore s.store true) :=
    ConPanqueque.Bridge.ext_of_off hsr.twf hoff (PExt.enterScratch hsr.twf)
  exact specR_scrI hok hsl hj true (EStore.enableScratch_wf hsr.twf) (envDen_ext hsr.envd hx) (hsr.floor.trans hx)
    (cachesOK_ext hsr.cok hx rfl) hk t ht

/-- **Dropping the scratch tier** (con-ron's `dropScratch`: the caches flushed, the tier dropped): the index
and the store floor survive because they are persistent. -/
theorem specR_closeI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (hok : CtxOK C) (hsl : ScrLay C)
    (hpl : C.saved = none) (hj : lJ0 ∈ D) (hpf : ConPanqueque.Bridge.PersFE C.fe) (hpp : PersPins s)
    (hStw : StoreWF C.St) (hSto : C.St.scratchOn = false)
    (hk : SpecR (Inv C { flushedS false s with store := scrStore s.store false } ((Γ.kill [lJ0]).kill [lJ0]) [] D)
      rest { flushedS false s with store := scrStore s.store false } (k ()) R) :
    SpecR (Inv C s Γ M D) (closeK C rest) s (ConRon.Arena.dropScratch >>= k) R := by
  have e : (ConRon.Arena.dropScratch >>= k) s = (flushCaches >>= fun _ => scrOp false >>= k) s := by
    rw [am_bind_ok (rfl : ConRon.Arena.dropScratch s =
        .ok ((), AState.mk s.store.dropScratch s.memos Caches.empty s.pins)),
      am_bind_ok (rfl : flushCaches s = .ok ((), { s with caches := Caches.empty })),
      am_bind_ok (rfl : scrOp false { s with caches := Caches.empty } = _)]
    rfl
  refine specR_congr e ?_
  unfold closeK
  refine specR_flushTopI hok hpl false flushCaches rfl hj ?_
  intro t ht
  have hsr := ht.sr
  have hx : PExt (flushedS false s).store (scrStore (flushedS false s).store false) := PExt.dropScratch hsr.twf
  have hz : PersL C.pins.zeroLevel := by rw [← hsr.pins]; exact hpp.zeroLevel
  exact specR_scrI hok hsl (Γ := Γ.kill [lJ0]) hj false (EStore.dropScratch_wf hsr.twf)
    (envDen_pmono hsr.envd hpf hz hx)
    (ConPanqueque.Bridge.ext_of_off hStw hSto ((PExt.of_ext hsr.floor).trans hx)) (cachesOK_empty _ rfl) hk t ht

/-- The boundary test: the expression store's scratch flag word is nonzero. -/
def scrOnE : ExpHOL 64 := .cmp .notEqual (.load .one (.var .global gFle)) (.const 0)

/-- **The boundary check** (`requireOff`): a flag that is set stops the run; otherwise the continuation runs
knowing the scratch tier is closed. -/
theorem specR_requireOffI {β : Type} {C : Ctx} {s : AState} {Γ : Env} {M : Mem} {D : List MlS} {rest : ProgHOL 64}
    {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop}
    (hk : s.store.scratchOn = false → SpecR (Inv C s Γ M D) rest s (k ()) R) :
    SpecR (Inv C s Γ M D) (.seq (.ite scrOnE hang .skip) rest) s (ConPanqueque.Bridge.requireOff >>= k) R := by
  intro t ht
  have hfl := ht.sr.rep.e.fl
  have hl : EV t (.load .one (.var .global gFle)) =
      some (.val (.word (if s.store.scratchOn then 1 else 0))) := by
    rw [EV, eval_load_word t _ _ (eval_gv t gFle C.FLe ht.sr.gfle) hfl.1, hfl.2]
  have hc := ConsLoop.eval_cmp_of t .notEqual _ _ _ _ hl (eval_const t 0)
  unfold scrOnE
  rw [seq_ite_distrib t _ _ _ _ _ hc]
  cases hs : s.store.scratchOn with
  | true =>
    rw [ite_word t _ _ _ _ hc]
    simp only [hs, ↓reduceIte, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    exact Or.inl (seq_stop _ _ _ (hang_stop t))
  | false =>
    rw [ite_word t _ _ _ _ hc]
    simp only [hs, Bool.false_eq_true, ↓reduceIte, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rw [seq_normal _ (ConPanqueque.V.skip_evalV t)]
    rcases hk hs t ht with h | ⟨w, hw, a, s', hm, hR⟩
    · exact Or.inl h
    refine Or.inr ⟨w, hw, a, s', ?_, hR⟩
    have e : ConPanqueque.Bridge.requireOff s = .ok ((), s) := by
      simp [ConPanqueque.Bridge.requireOff, hs]
    rw [am_bind_ok e]; exact hm

end

end ConPanqueque.T.Decl
