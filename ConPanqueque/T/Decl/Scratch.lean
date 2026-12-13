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

* `clearAll`: the scratch tier's table of each of the 19 kinds cleared in turn (`clearCode`: the live slots
  zeroed, the row count and the key-heap top reset, the live size back to `2^b0`, so a scratch table costs
  what the record put in it);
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

/-! ## Every kind's scratch table cleared -/

/-- What `clearAll` over `ks` leaves: every listed table empty, memory outside them as it was. -/
def ClearPost (L : Layout) (ks : List Nat) (t u : PState σ) : Prop :=
  (∀ k ∈ ks, EmptyVT u (L.geo k 1)) ∧ (∀ c, (∀ k ∈ ks, ¬ inR (L.geo k 1) c) → u.memory c = t.memory c) ∧
    u.memaddrs = t.memaddrs ∧ u.globals = t.globals ∧ u.code = t.code ∧
    (∀ y, u.locals.lookup y = t.locals.lookup y)

theorem clearAll_spec (L : Layout) (rest : ProgHOL 64) :
    ∀ (ks : List Nat) (t : PState σ), ks.Nodup →
      (∀ k ∈ ks, ClearIn t (L.geo k 1) ∧ (L.geo k 1).cap < 2 ^ 30) →
      (∀ k ∈ ks, ∀ k' ∈ ks, k ≠ k' → ∀ c, inR (L.geo k 1) c → ¬ inR (L.geo k' 1) c) →
      Stop (evaluateHOLFiniteState t (clearAll L ks rest)).1 ∨
      ∃ u : PState σ, evaluateHOLFiniteState t (clearAll L ks rest) = evaluateHOLFiniteState u rest ∧
        ClearPost L ks t u
  | [], t, _, _, _ => Or.inr ⟨t, rfl, fun k hk => absurd hk (by simp), fun _ _ => rfl, rfl, rfl, rfl,
      fun _ => rfl⟩
  | k :: ks, t, hnd, hin, hdis => by
    rw [show clearAll L (k :: ks) rest = clearCode (L.geo k 1) (clearAll L ks rest) from rfl]
    obtain ⟨hk0, hcap⟩ := hin k (by simp)
    have hnk : k ∉ ks := (List.nodup_cons.mp hnd).1
    have hnd' : ks.Nodup := (List.nodup_cons.mp hnd).2
    rcases clearCode_gen t (L.geo k 1) hk0 hcap (clearAll L ks rest) with
      hs | ⟨t4, he, hE, hout, hd4, hg4, hc4, hl4⟩
    · exact Or.inl hs
    have hin' : ∀ k' ∈ ks, ClearIn t4 (L.geo k' 1) ∧ (L.geo k' 1).cap < 2 ^ 30 := by
      intro k' hk'
      obtain ⟨h1, h2⟩ := hin k' (by simp [hk'])
      have hne : k ≠ k' := fun e => hnk (e ▸ hk')
      exact ⟨clearIn_frame h1 (fun c hc => hout c (fun hc' => hdis k (by simp) k' (by simp [hk']) hne c hc' hc)) hd4, h2⟩
    have hdis' : ∀ a ∈ ks, ∀ b ∈ ks, a ≠ b → ∀ c, inR (L.geo a 1) c → ¬ inR (L.geo b 1) c :=
      fun a ha b hb' hab c hc => hdis a (by simp [ha]) b (by simp [hb']) hab c hc
    rcases clearAll_spec L rest ks t4 hnd' hin' hdis' with hs | ⟨u, he', hE', hout', hdu, hgu, hcu, hlu⟩
    · rw [he]; exact Or.inl hs
    refine Or.inr ⟨u, he.trans he', fun k' hk' => ?_, fun c hc => ?_, hdu.trans hd4, hgu.trans hg4, hcu.trans hc4,
      fun y => (hlu y).trans (hl4 y)⟩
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

/-- An emptied table region represents the empty table of any key type the old one had, at the table's
smallest live size. -/
theorem tabAt_empty {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    {t u : PState σ} {L : Layout} {k tier : Nat} {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64}
    {tb : Tbl α ι δ} {mkI : Nat → ι} (h : TabAt t L k tier enc dW tb mkI) (hE : EmptyVT u (L.geo k tier))
    (hdesc : ∀ m, m < 8 → u.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) =
      t.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)))
    (hd : u.memaddrs = t.memaddrs) : TabAt u L k tier enc dW Tbl.empty mkI := by
  obtain ⟨hD, hc, rows, ders, slots, hu, hR⟩ := h
  obtain ⟨hb0, -, hVT, hM1, hM2⟩ := hE
  refine ⟨fun m hm => by rw [hd, hdesc m hm]; exact hD m hm, hc, [], [], List.replicate (2 ^ (L.geo k tier).b0) 0, 0,
    ⟨⟨(L.geo k tier).b0, Nat.le_refl _, hb0, vt_empty_enc (g := (L.geo k tier).live (L.geo k tier).b0) hVT enc,
      inv_zero _ _ (Nat.two_pow_pos _) (fun a => Nat.mod_lt _ (Nat.two_pow_pos _)), hM1, hM2⟩, hR.geo,
      fun j hj => by rw [hd]; exact hR.sroom j hj, ⟨rfl, fun a => by simp [Tbl.empty]⟩, rfl⟩⟩

/-- An emptied app tier keeps its side keys: every live slot is zero. The room bounds come from the side keys
before (the old live size is at least the smallest). -/
theorem kw_of_emptyVT {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    {t u : PState σ} {g : VGeo} {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ}
    {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat} {mkI : Nat → ι}
    (hE : EmptyVT u g) (hK : KW t g) (hR : TierRepV t enc dW g tb rows ders slots hu mkI) : KW u g := by
  obtain ⟨b', hb0, hbb, hT, _, _, hC2⟩ := hR.live
  obtain ⟨m, hmw, hmn, hroomD, ⟨T, hTw, hTle⟩, _⟩ := hK
  have hm := kw_mask hR.geo hbb hmw hmn hC2
  subst hm
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have hule : hu ≤ g.kcap := hT.hu_le
  have hWn := kwBase_toNat g (2 ^ b' - 1) (by omega) lK
  have hTn : T.toNat = g.KH.toNat + 8 * hu := by
    have e := hT.top.2; rw [hTw] at e; injection e with e; rw [e]
    show (g.KH + BitVec.ofNat 64 (8 * hu)).toNat = _; exact tn _ _ (by omega)
  have hp0 : 2 ^ g.b0 ≤ 2 ^ b' := Nat.pow_le_pow_right (by decide) hb0
  have hp : 0 < 2 ^ g.b0 := Nat.two_pow_pos _
  obtain ⟨hb0b, _, hVT, hM1, hM2⟩ := hE
  have hWn0 := kwBase_toNat g (2 ^ g.b0 - 1) (by omega) lK
  have hbn : 2 ^ g.b0 ≤ g.n := by rw [hR.geo.1]; exact Nat.pow_le_pow_right (by decide) hb0b
  refine kw_of_zero (2 ^ g.b0 - 1) hM2 (by omega) (by omega) ⟨g.KH, ?_, ?_⟩ (fun j hj => ?_) (fun j hj => ?_)
  · have e := hVT.top.2
    rw [show g.KH + BitVec.ofNat 64 (8 * 0) = g.KH by simp] at e; exact e
  · rw [hWn0]; rw [hTn, hWn] at hTle; omega
  · have hW16 : ∀ q, q < 2 * 2 ^ g.b0 → kwBase g (2 ^ g.b0 - 1) + BitVec.ofNat 64 (8 * q) =
        g.KH + BitVec.ofNat 64 (8 * (g.kcap - 2 * 2 ^ g.b0 + q)) := fun q hq => by
      apply BitVec.eq_of_toNat_eq
      rw [tn _ _ (by rw [hWn0]; omega), tn _ _ (by omega), hWn0]; rw [hTn, hWn] at hTle; omega
    have hroomK : ∀ i, i < g.kcap → u.memaddrs (g.KH + BitVec.ofNat 64 (8 * i)) := hVT.hroom
    have hk : 2 * 2 ^ g.b0 ≤ g.kcap := by rw [hTn, hWn] at hTle; omega
    constructor
    · rw [show 16 * j = 8 * (2 * j) by omega, hW16 _ (by omega)]; exact hroomK _ (by omega)
    · have e : kwBase g (2 ^ g.b0 - 1) + BitVec.ofNat 64 (16 * j) + 8 =
          kwBase g (2 ^ g.b0 - 1) + BitVec.ofNat 64 (8 * (2 * j + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [tn8 _ (by rw [tn _ _ (by rw [hWn0]; omega), hWn0]; omega), tn _ _ (by rw [hWn0]; omega),
          tn _ _ (by rw [hWn0]; omega)]; omega
      rw [e, hW16 _ (by omega)]; exact hroomK _ (by omega)
  · obtain ⟨v, hv, _, _, hsm⟩ := hVT.slot j (show j < 2 ^ g.b0 by omega)
    have : v = 0 := by
      rw [List.getElem?_replicate] at hv
      split at hv
      · injection hv with e; exact e.symm
      · cases hv
    subst this; exact hsm

/-- **The store representation after the scratch tier's tables are emptied and the flags set to `b`.** -/
theorem srep_scr {t u : PState σ} {L : Layout} {FLn FLl FLs FLe KB : BitVec 64} {st : EStore}
    (h : SRep t L FLn FLl FLs FLe st) (hsep : ∀ k, k < 19 → SepK L FLn FLl FLs FLe KB 0 k)
    (hfd : ∀ F k tier m, (F = FLn ∨ F = FLl ∨ F = FLs ∨ F = FLe) → k < 19 → tier < 2 → m < 8 →
      F ≠ descAddr L k tier + BitVec.ofNat 64 (8 * m))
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
    fun k hk _ _ _ _ _ _ _ _ _ _ _ hT => tabAt_empty hT (hE k hk) (fun m hm => hdesc k 1 m hk (by decide) hm) hd
  have F : ∀ F, (F = FLn ∨ F = FLl ∨ F = FLs ∨ F = FLe) → t.memaddrs F →
      u.memaddrs F ∧ u.memory F = .word (if b then 1 else 0) := fun F hF ha => ⟨by rw [hd]; exact ha, hfl F hF⟩
  refine ⟨⟨F _ (Or.inr (Or.inr (Or.inr rfl))) h.e.fl.1,
    P 9 (by decide) h.e.p0, P 10 (by decide) h.e.p1, P 11 (by decide) h.e.p2, P 12 (by decide) h.e.p3,
    tabAtW_of h.e.p4 (P 13 (by decide) h.e.p4.1) (fun c hc => hreg 13 c (by decide) hc) hd, P 14 (by decide) h.e.p5, P 15 (by decide) h.e.p6, P 16 (by decide) h.e.p7,
    P 17 (by decide) h.e.p8, P 18 (by decide) h.e.p9,
    S 9 (by decide) h.e.s0, S 10 (by decide) h.e.s1, S 11 (by decide) h.e.s2, S 12 (by decide) h.e.s3,
    ⟨S 13 (by decide) h.e.s4.1, by
      obtain ⟨_, _, rows, ders, slots, hu, hR⟩ := h.e.s4.1
      exact kw_of_emptyVT (hE 13 (by decide)) h.e.s4.2 hR⟩, S 14 (by decide) h.e.s5, S 15 (by decide) h.e.s6, S 16 (by decide) h.e.s7,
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
  refine ⟨srep_scr hsr.rep hsl.sep hsl.fld b hE hfr hfl hd,
    by rw [hg]; exact hsr.gdir, by rw [hg]; exact hsr.gfln, by rw [hg]; exact hsr.gfll, by rw [hg]; exact hsr.gfls,
    by rw [hg]; exact hsr.gfle, by rw [hg]; exact hsr.gkb, by rw [hc]; exact hsr.code,
    fun j hj => by rw [hd]; exact hsr.kbuf j hj,
    fun k => memoAtE_frame (hsr.memo k) (UM _) (UD _) hd,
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
    {tb : Tbl α ι δ} {mkI : Nat → ι} (h : TabAt t L k tier enc dW tb mkI) : ClearIn t (L.geo k tier) := by
  obtain ⟨-, -, rows, ders, slots, hu, hR⟩ := h
  obtain ⟨b', hb0, hbb, hT, hinv, hC1, hC2⟩ := hR.live
  exact ⟨hR.geo, hR.sroom, α, enc, rows, ders, slots, hu, b', hb0, hbb, hT, hinv, hC1, hC2⟩

theorem clearIn_of_srep {t : PState σ} {L : Layout} {FLn FLl FLs FLe : BitVec 64} {st : EStore}
    (h : SRep t L FLn FLl FLs FLe st) : ∀ k, k < 19 → ClearIn t (L.geo k 1)
  | 0, _ => clearIn_of_tab h.n.sa | 1, _ => clearIn_of_tab h.n.ss
  | 2, _ => clearIn_of_tab h.n.sn
  | 3, _ => clearIn_of_tab h.l.sz | 4, _ => clearIn_of_tab h.l.ss
  | 5, _ => clearIn_of_tab h.l.sm
  | 6, _ => clearIn_of_tab h.l.si | 7, _ => clearIn_of_tab h.l.sp
  | 8, _ => clearIn_of_tab h.ls.sl
  | 9, _ => clearIn_of_tab h.e.s0 | 10, _ => clearIn_of_tab h.e.s1
  | 11, _ => clearIn_of_tab h.e.s2
  | 12, _ => clearIn_of_tab h.e.s3 | 13, _ => clearIn_of_tab h.e.s4.1
  | 14, _ => clearIn_of_tab h.e.s5
  | 15, _ => clearIn_of_tab h.e.s6 | 16, _ => clearIn_of_tab h.e.s7
  | 17, _ => clearIn_of_tab h.e.s8
  | 18, _ => clearIn_of_tab h.e.s9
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
        exact ⟨clearIn_of_srep hsr.rep k hk', by have := (hsep k hk').cap 1 (by decide); have := capW_le k; omega⟩)
      (fun k hk k' hk' hne c hc => ((hsep k' (List.mem_range.mp hk')).oth k 1 c (List.mem_range.mp hk) (by decide)
        hne hc).2)
      with hs | ⟨u, he, hE, hout, hdu, hgu, hcu, hlu⟩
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
  have hinv := inv_after_clear ht hsr' (fun y _ => by rw [hlu']; exact hlu y)
    (by rw [hlu', hlu]; exact ht.decl lJ0 hj)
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
