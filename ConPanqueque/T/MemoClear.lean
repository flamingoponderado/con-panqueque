import ConPanqueque.T.RowClear
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Clearing a memo

The twin drops a memo (`inst1Clear`: the map becomes `∅`); Pancake zeroes the live slots (the first
`mask + 1`, the mask read from `C + 16`; skipped when the table is empty), the row count, resets the key-heap
top and sets the live size back to the smallest one, `2^b0` (`clearCode`, `clearCode_gen`).
-/

namespace ConPanqueque.T

def clearLoop (g : VGeo) : ProgHOL 64 :=
  .while (.cmp .lower (vv lJ0) (.const (BitVec.ofNat 64 g.n)))
    (.seq (.store (.op .add [.const g.S, .shift .lsl (vv lJ0) (.const 3)]) (.const 0))
      (.assign .local lJ0 (.op .add [vv lJ0, .const 1])))

variable {σ : Type}

/-- The loop's invariant from `u`: slots below `j` zeroed, everything else as in `u`. -/
def ClearI (u : PState σ) (g : VGeo) (s : PState σ) : Prop :=
  ∃ j, j ≤ g.n ∧ s.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 j))) ∧
    (∀ j', j' < j → s.memory (g.S + BitVec.ofNat 64 (8 * j')) = .word 0) ∧
    (∀ c, (∀ j', j' < j → c ≠ g.S + BitVec.ofNat 64 (8 * j')) → s.memory c = u.memory c) ∧
    s.memaddrs = u.memaddrs ∧ s.code = u.code ∧ s.globals = u.globals ∧ s.topAddr = u.topAddr ∧
    (∀ y, y ≠ lJ0 → s.locals.lookup y = u.locals.lookup y)

theorem clearLoop_spec (u : PState σ) (g : VGeo) (hn : g.n ≤ 2 ^ 56) (hS : g.S.toNat + 8 * g.n < 2 ^ 64)
    (hdom : ∀ j, j < g.n → u.memaddrs (g.S + BitVec.ofNat 64 (8 * j)))
    (hj0 : u.locals.lookup lJ0 = some (.val (.word 0))) :
    Stop (evaluateHOLFiniteState u (clearLoop g)).1 ∨ ((evaluateHOLFiniteState u (clearLoop g)).1 = none ∧
      ClearI u g (evaluateHOLFiniteState u (clearLoop g)).2 ∧
        (evaluateHOLFiniteState u (clearLoop g)).2.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 g.n)))) := by
  have hloop := while_stop _ _ (ClearI u g)
    (fun s => ClearI u g s ∧ s.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 g.n))))
    (fun s hs => by
      obtain ⟨j, hjn, hj, hz, hfr, hd, hc, hg, hta, hl⟩ := hs
      have hcmp : @evalHOLFinite 64 σ _ s (fun a => Classical.propDecidable (s.memaddrs a))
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
        have hA : T.EV s1 (.op .add [.const g.S, .shift .lsl (vv lJ0) (.const 3)]) =
            some (.val (.word (g.S + BitVec.ofNat 64 (8 * j)))) := by
          rw [← hadr]; exact eval_add2 s1 _ _ _ _ (eval_const s1 _) (eval_shl s1 _ _ _ (eval_vv s1 lJ0 _ hj1) (by decide))
        rw [seq_normal _ (store_word s1 _ _ _ 0 hA (eval_const s1 0) (by show s.memaddrs _; rw [hd]; exact hdom j h))]
        let s2 : PState σ :=
          { s1 with memory := fun c => (if c = g.S + BitVec.ofNat 64 (8 * j) then HolWordLab.word 0 else s1.memory c) }
        have hj2 : s2.locals.lookup lJ0 = some (.val (.word (BitVec.ofNat 64 j))) := hj
        rw [ConsLoop.assign_local s2 lJ0 _ (BitVec.ofNat 64 (j + 1)) _
          (by rw [← word_add1_eq]; exact eval_add2 s2 _ _ _ _ (eval_vv s2 lJ0 _ hj2) (eval_const s2 1)) hj2]
        refine Or.inr ⟨rfl, j + 1, by omega, lookup_setVar_same _ _ _, fun j' hj' => ?_, fun c hc' => ?_, hd, hc, hg,
          hta, fun y hy => by rw [lookup_setVar_other _ _ hy]; exact hl y hy⟩
        · show (if g.S + BitVec.ofNat 64 (8 * j') = g.S + BitVec.ofNat 64 (8 * j) then _ else s.memory _) = _
          by_cases e : j' = j
          · subst e; simp
          · have hne : g.S + BitVec.ofNat 64 (8 * j') ≠ g.S + BitVec.ofNat 64 (8 * j) := by
              intro x; have := congrArg BitVec.toNat x
              rw [toNat_add_of_lt _ _ (by omega), toNat_add_of_lt _ _ (by omega)] at this; omega
            rw [ite_eq_right hne]; exact hz j' (by omega)
        · show (if c = g.S + BitVec.ofNat 64 (8 * j) then _ else s.memory c) = _
          rw [ite_eq_right (hc' j (by omega))]; exact hfr c (fun j' hj' => hc' j' (by omega))
      · have hjn' : j = g.n := by omega
        subst hjn'
        exact ⟨0, by rw [hcmp]; simp [bw, h], fun _ => ⟨⟨g.n, hjn, hj, hz, hfr, hd, hc, hg, hta, hl⟩, hj⟩,
          fun e => absurd rfl e⟩)
    u ⟨0, by omega, hj0, fun j' hj' => absurd hj' (by omega), fun c _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  rcases hloop with hs | ⟨hn', hq, hj⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hn', hq, hj⟩

/-- Zero the live slots `[0, mask + 1)`, the mask read from the table's word at `C + 16`. -/
def zeroLive (g : VGeo) : ProgHOL 64 :=
  .dec lS .one (.const g.S) (.dec lM .one (.load .one (.const (g.C + 16))) (.dec lGj .one (.const 0) zeroLoop))

/-- Zero the live slots of a table holding at least one row (an empty table's slots are zero already). -/
def zeroIf (g : VGeo) : ProgHOL 64 :=
  .ite (.cmp .notEqual (.load .one (.const g.C)) (.const 0)) (zeroLive g) .skip

/-- Empty a growable table (a memo, a cache, a scratch store table): its live slots zeroed, the row count and
key-heap top reset, the live size back to the smallest `2^b0`.  The cost is the live size, i.e. proportional
to the rows the table held (the full sweep `clearLoop` of the static band is kept for reference). -/
def clearCode (g : VGeo) (rest : ProgHOL 64) : ProgHOL 64 :=
  .seq (zeroIf g) (.seq (.store (.const g.C) (.const 0)) (.seq (.store (.const (g.C + 8)) (.const g.KH))
    (.seq (.store (.const (g.C + 16)) (.const (BitVec.ofNat 64 (2 ^ g.b0 - 1)))) rest)))

theorem inst1Clear_run (s : AState) :
    inst1Clear s = .ok ((), { s with memos := memoUpd .inst1 s.memos ∅ }) := rfl

/-- Rebuilding `SR` after a write confined to region `r`'s table (and the scratch locals): every other
memo is framed; the caller supplies region `r`'s new table. -/
theorem sr_upd_region {C : Ctx} (hok : CtxOK C) (r : Region) {s s' : AState} {t u : PState σ} (hsr : SR C s t)
    (hfr : ∀ c, ¬ inR (C.mg r) c → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs)
    (hg : u.globals = t.globals) (hc : u.code = t.code) (hst : s'.store = s.store) (hpn : s'.pins = s.pins)
    (hoE : ∀ k, Region.e k ≠ r → memoSel k s'.memos = memoSel k s.memos)
    (hoN : ∀ k, Region.n k ≠ r → memoSelN k s'.memos = memoSelN k s.memos)
    (hsE : ∀ k, Region.e k = r → MemoAtE k u (C.mG (.e k)) (C.mg (.e k)) (memoSel k s'.memos))
    (hsN : ∀ k, Region.n k = r → MemoAtNE k u (C.mG (.n k)) (C.mg (.n k)) (memoSelN k s'.memos))
    (hoC : ∀ k, Region.c k ≠ r → MirrorEq s'.caches s.caches)
    (hsC : ∀ k, Region.c k = r → CacheAt u C s'.caches k)
    (hrM : ∀ b k, Region.m b k ≠ r) (hrE : ∀ b, envR b ≠ r) (hoM : MirrorEq s'.caches s.caches) (hco : CachesOK s') :
    SR C s' u := by
  refine ⟨hst ▸ srep_frame hsr.rep ⟨hfr _ (hok.flMemo r _ (Or.inl rfl)), hfr _ (hok.flMemo r _ (Or.inr (Or.inl rfl))),
      hfr _ (hok.flMemo r _ (Or.inr (Or.inr (Or.inl rfl)))), hfr _ (hok.flMemo r _ (Or.inr (Or.inr (Or.inr rfl))))⟩ hd
      (fun kk tier hk1 hk2 => ⟨fun mm hm => hfr _ (hok.dirMemo r kk tier mm hk1 hk2 hm),
        fun c hc => hfr c (fun hin => hok.memoOut r c hin ⟨kk, tier, hk1, hk2, hc⟩)⟩),
    by rw [hg]; exact hsr.gdir, by rw [hg]; exact hsr.gfln, by rw [hg]; exact hsr.gfll, by rw [hg]; exact hsr.gfls,
    by rw [hg]; exact hsr.gfle, by rw [hg]; exact hsr.gkb, by rw [hc]; exact hsr.code,
    fun j hj => by rw [hd]; exact hsr.kbuf j hj, fun k => ?_, fun k => ?_, fun k => ?_,
    modeAt_frame (modeAt_mirror hsr.mode hoM) (fun b k c hc => hfr c (hok.memoDis (.m b k) r c (hrM b k) hc))
      (fun b k kk hkk => hfr _ (hok.mdescMemo r (.m b k) kk hkk)) hd (by rw [hg]),
    envAt_frame hsr.env (fun b c hc => hfr c (hok.memoDis (envR b) r c (hrE b) hc))
      (fun b kk hkk => hfr _ (hok.mdescMemo r (envR b) kk hkk)) (fun i hi => hfr _ (hok.envMemo r i hi)) hd
      ⟨by rw [hg], by rw [hg]⟩, (hpn.trans hsr.pins),
    heapEx_frame hsr.heap (fun i hi => hfr _ (hok.heapMemo r i hi)) hd (by rw [hg]), by rw [hst]; exact hsr.twf, by rw [hst]; exact hsr.envd, by rw [hst]; exact hsr.floor, hco⟩
  · by_cases e : Region.e k = r
    · exact hsE k e
    · rw [hoE k e]
      exact memoAtE_frame (hsr.memo k) (fun c hc => hfr c (hok.memoDis (.e k) r c e hc))
        (fun kk hkk => hfr _ (hok.mdescMemo r (.e k) kk hkk)) hd
  · by_cases e : Region.n k = r
    · exact hsN k e
    · rw [hoN k e]
      exact memoAtNE_frame (hsr.memoN k) (fun c hc => hfr c (hok.memoDis (.n k) r c e hc))
        (fun kk hkk => hfr _ (hok.mdescMemo r (.n k) kk hkk)) hd
  · by_cases e : Region.c k = r
    · exact hsC k e
    · have h0 : CacheAt t C s'.caches k := cacheAt_mirror (hsr.cache k) (hoC k e)
      exact cacheAt_frame h0 (fun c hc => hfr c (hok.memoDis (.c k) r c e hc))
        (fun kk hkk => hfr _ (hok.mdescMemo r (.c k) kk hkk)) hd

/-! ## A growable table cleared: its live slots zeroed, back to the smallest live size -/

/-- The table's mask word at `C + 16` holds `2^b' − 1` (live size `2^b'`). -/
def MaskAt (t : PState σ) (g : VGeo) (b' : Nat) : Prop :=
  t.memaddrs (g.C + 16) ∧ t.memory (g.C + 16) = .word (BitVec.ofNat 64 (2 ^ b' - 1))

theorem maskAt_frame {α : Type} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {rows : List α} {ders : List (BitVec 64 × BitVec 64)}
    {slots : List Nat} {hu b1 b' : Nat} {t u : PState σ} {g : VGeo} (h : MaskAt t g b')
    (hT : VT t enc rows ders slots (g.live b1) hu kh) (h24 : g.C.toNat + 24 ≤ g.S.toNat)
    (hm : ∀ c, inR g c → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs) : MaskAt u g b' := by
  obtain ⟨h2, h3⟩ := h
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lS : g.S.toNat + 8 * 2 ^ b1 ≤ g.R.toNat := hT.layS
  have e16 : (g.C + 16).toNat = g.C.toNat + 16 := tn16 _ (by omega)
  exact ⟨by rw [hd]; exact h2, by rw [hm _ ⟨by rw [e16]; omega, by rw [e16]; omega⟩]; exact h3⟩

/-- A table region holding no row (the key type is irrelevant to an empty table), at its smallest live
size `2^b0`, its mask word saying so. -/
def EmptyVT (t : PState σ) (g : VGeo) : Prop :=
  g.b0 ≤ g.b ∧ g.C.toNat + 24 ≤ g.S.toNat ∧
  VT t (fun (_ : Unit) => ([] : List (BitVec 64))) [] [] (List.replicate (2 ^ g.b0) 0) (g.live g.b0) 0 ∧
    MaskAt t g g.b0

theorem vt_empty_enc {α : Type} {t : PState σ} {g : VGeo}
    (h : VT t (fun (_ : Unit) => ([] : List (BitVec 64))) [] [] (List.replicate g.n 0) g 0)
    (enc : α → List (BitVec 64)) {kh : α → BitVec 64} : VT t enc [] [] (List.replicate g.n 0) g 0 kh :=
  ⟨fun j hj => by
    obtain ⟨v, a1, a2, a3, a4⟩ := h.slot j hj
    exact ⟨v, a1, a2, a3, by rw [a4]; cases v <;> rfl⟩,
    fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp), h.cnt, h.top, h.hu_le, h.dlen,
    fun i hi => absurd hi (by simp), h.le, h.room, h.hroom, h.layC, h.layS, h.layR, h.layD, h.layK⟩

theorem emptyVT_frame {t u : PState σ} {g : VGeo} (h : EmptyVT t g) (hm : ∀ c, inR g c → u.memory c = t.memory c)
    (hd : u.memaddrs = t.memaddrs) : EmptyVT u g :=
  ⟨h.1, h.2.1, vt_frame h.2.2.1 (fun c hc => hm c hc) hd, maskAt_frame h.2.2.2 h.2.2.1 h.2.1 hm hd⟩

/-- A table that some key type's table occupies, at some live size (what `clearCode` needs). -/
def ClearIn (t : PState σ) (g : VGeo) : Prop :=
  GeoOK g ∧ (∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j))) ∧
  ∃ (α : Type) (enc : α → List (BitVec 64)) (kh : α → BitVec 64) (rows : List α) (ders : List (BitVec 64 × BitVec 64))
    (slots : List Nat) (hu b' : Nat), g.b0 ≤ b' ∧ b' ≤ g.b ∧ VT t enc rows ders slots (g.live b') hu kh ∧
      ConsModel.Inv (homeV kh b') rows slots (2 ^ b') ∧ MaskAt t g b'

theorem clearIn_frame {t u : PState σ} {g : VGeo} (h : ClearIn t g) (hm : ∀ c, inR g c → u.memory c = t.memory c)
    (hd : u.memaddrs = t.memaddrs) : ClearIn u g := by
  obtain ⟨hg, hs, α, enc, kh, rows, ders, slots, hu, b', h1, h2, hT, hinv, hM⟩ := h
  exact ⟨hg, fun j hj => by rw [hd]; exact hs j hj, α, enc, kh, rows, ders, slots, hu, b', h1, h2,
    vt_frame hT (fun c hc => hm c hc) hd, hinv, maskAt_frame hM hT hg.2.2.2.1 hm hd⟩

/-- What zeroing the slots `[0, n)` leaves: those slots zero, every other word as in `t`, locals outside `A`
as in `t`. -/
def ZPost (t : PState σ) (g : VGeo) (n : Nat) (A : List MlS) (s : PState σ) : Prop :=
  (∀ j, j < n → s.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word 0) ∧
  (∀ c, (∀ j, j < n → c ≠ g.S + BitVec.ofNat 64 (8 * j)) → s.memory c = t.memory c) ∧
  s.memaddrs = t.memaddrs ∧ s.code = t.code ∧ s.globals = t.globals ∧
  (∀ y, y ∉ A → s.locals.lookup y = t.locals.lookup y)

theorem zpost_dec (t : PState σ) (g : VGeo) (n : Nat) (A : List MlS) (x : MlS) (e : ExpHOL 64) (v : BitVec 64)
    (body : ProgHOL 64)
    (he : @evalHOLExact 64 σ _ t.toExact (fun a => Classical.propDecidable (t.memaddrs a)) e = some (.val (.word v)))
    (h : Stop (evaluateHOLFiniteState (setVarHOLFinite x (.val (.word v)) t) body).1 ∨
      ((evaluateHOLFiniteState (setVarHOLFinite x (.val (.word v)) t) body).1 = none ∧
        ZPost (setVarHOLFinite x (.val (.word v)) t) g n (x :: A)
          (evaluateHOLFiniteState (setVarHOLFinite x (.val (.word v)) t) body).2)) :
    Stop (evaluateHOLFiniteState t (.dec x .one e body)).1 ∨
      ((evaluateHOLFiniteState t (.dec x .one e body)).1 = none ∧
        ZPost t g n A (evaluateHOLFiniteState t (.dec x .one e body)).2) := by
  rw [dec_word_eq t x e v body he]
  rcases h with h | ⟨hn, z, fr, ha, hc, hg, hl⟩
  · exact Or.inl h
  refine Or.inr ⟨hn, z, fr, ha, hc, hg, fun y hy => ?_⟩
  show (HolFiniteMapExact.resVarEq _ _).lookup y = _
  by_cases e : y = x
  · subst e; exact lookup_resVar_same _ _ _
  · rw [lookup_resVar_other _ _ _ _ e, hl y (by simp [e, hy])]; exact lookup_setVar_other _ _ e

/-- **Zeroing the live slots**: with the mask word `2^b' − 1`, slots `[0, 2^b')` become zero. -/
theorem zeroLive_spec (t : PState σ) (g : VGeo) (b' : Nat) (hb : b' ≤ 56) (hS : g.S.toNat + 8 * 2 ^ b' < 2 ^ 64)
    (hdom : ∀ j, j < 2 ^ b' → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j))) (hM : MaskAt t g b') :
    Stop (evaluateHOLFiniteState t (zeroLive g)).1 ∨ ((evaluateHOLFiniteState t (zeroLive g)).1 = none ∧
      ZPost t g (2 ^ b') [] (evaluateHOLFiniteState t (zeroLive g)).2) := by
  unfold zeroLive
  apply zpost_dec t g _ [] lS _ g.S _ (eval_const t _)
  apply zpost_dec _ g _ [lS] lM _ (BitVec.ofNat 64 (2 ^ b' - 1)) _ (by
    rw [eval_load_word (setVarHOLFinite lS (.val (.word g.S)) t) _ _ (eval_const _ _) hM.1]; show some (ValueHOL.val (t.memory _)) = _; rw [hM.2])
  apply zpost_dec _ g _ [lM, lS] lGj _ 0 _ (eval_const _ 0)
  generalize ht3 : setVarHOLFinite lGj (.val (.word 0)) (setVarHOLFinite lM (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1))))
    (setVarHOLFinite lS (.val (.word g.S)) t)) = t3
  have hm3 : t3.memory = t.memory := by rw [← ht3]; rfl
  have hd3 : t3.memaddrs = t.memaddrs := by rw [← ht3]; rfl
  have hc3 : t3.code = t.code := by rw [← ht3]; rfl
  have hg3 : t3.globals = t.globals := by rw [← ht3]; rfl
  have hpos : 0 < 2 ^ b' := Nat.two_pow_pos _
  have hp57 : 2 ^ b' ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
  rcases zeroLoop_spec t3 g.S (2 ^ b') hp57 hpos hS (fun j hj => by rw [hd3]; exact hdom j hj)
      (by rw [← ht3]; lk) (by rw [← ht3]; lk) (by rw [← ht3]; lk) with
    hs | ⟨hn, ⟨j, hjn, hj, hz, hfr, hd, hc, hg, -, hl⟩, hJ⟩
  · exact Or.inl hs
  have hje : j = 2 ^ b' := by
    rw [hj] at hJ
    simp only [Option.some.injEq, ValueHOL.val.injEq, HolWordLab.word.injEq] at hJ
    have := congrArg BitVec.toNat hJ
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  subst hje
  refine Or.inr ⟨hn, hz, fun c hc' => by rw [hfr c hc', hm3], by rw [hd, hd3], by rw [hc, hc3], by rw [hg, hg3],
    fun y hy => hl y (fun e => hy (by simp [e]))⟩

theorem ofNat_len_ne {n : Nat} (h0 : n ≠ 0) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0 := by
  intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt hn] at this; exact h0 this

/-- The zeroing step of `clearCode`: skipped on an empty table (whose slots are zero already). -/
theorem zeroIf_spec {α : Type} (t : PState σ) (g : VGeo) (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (rows : List α)
    (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu b' : Nat)
    (hT : VT t enc rows ders slots (g.live b') hu kh) (hinv : ConsModel.Inv (homeV kh b') rows slots (2 ^ b'))
    (hb : b' ≤ 56) (hS : g.S.toNat + 8 * 2 ^ b' < 2 ^ 64) (hcap : g.cap < 2 ^ 30)
    (hdom : ∀ j, j < 2 ^ b' → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j))) (hM : MaskAt t g b') :
    Stop (evaluateHOLFiniteState t (zeroIf g)).1 ∨ ((evaluateHOLFiniteState t (zeroIf g)).1 = none ∧
      ZPost t g (2 ^ b') [] (evaluateHOLFiniteState t (zeroIf g)).2) := by
  unfold zeroIf
  have hl : EV t (.load .one (.const g.C)) = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
    rw [EV, eval_load_word t _ _ (eval_const t _) hT.cnt.1, hT.cnt.2]
  have hc := ConsLoop.eval_cmp_of t .notEqual _ _ _ _ hl (eval_const t 0)
  rw [ite_word t _ _ _ _ hc]
  have hle : rows.length ≤ g.cap := hT.le
  by_cases h0 : rows.length = 0
  · have hw : (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL Cmp.notEqual (BitVec.ofNat 64 rows.length) (0 : BitVec 64)
        then (1 : BitVec 64) else 0) = 0 := by
      rw [h0]; simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    rw [hw, ite_eq_right (by simp), ConPanqueque.V.skip_evalV]
    refine Or.inr ⟨rfl, fun j hj => ?_, fun c _ => rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    obtain ⟨v, hv, _, _, hm⟩ := hT.slot j hj
    rw [hm]
    rcases v with _ | i
    · rfl
    · exact absurd (hinv.named j i hv) (by omega)
  · have hw : (if Flapjack.Compiler.Encoders.Asm.wordCmpHOL Cmp.notEqual (BitVec.ofNat 64 rows.length) (0 : BitVec 64)
        then (1 : BitVec 64) else 0) = 1 := by
      have := ofNat_len_ne h0 (by omega)
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact this
    rw [hw, ite_eq_left (by decide)]
    exact zeroLive_spec t g b' hb hS hdom hM

/-- `clearCode g rest` on a table at any live size: afterwards it holds no row at its smallest live size,
memory outside its region is untouched, and no local changed. -/
theorem clearCode_gen (t : PState σ) (g : VGeo) (hin : ClearIn t g) (hcap : g.cap < 2 ^ 30) (rest : ProgHOL 64) :
    Stop (evaluateHOLFiniteState t (clearCode g rest)).1 ∨
    ∃ t4 : PState σ, evaluateHOLFiniteState t (clearCode g rest) = evaluateHOLFiniteState t4 rest ∧
      EmptyVT t4 g ∧ (∀ c, ¬ inR g c → t4.memory c = t.memory c) ∧
      t4.memaddrs = t.memaddrs ∧ t4.globals = t.globals ∧ t4.code = t.code ∧
      (∀ y, t4.locals.lookup y = t.locals.lookup y) ∧ (∀ c, g.R.toNat ≤ c.toNat → t4.memory c = t.memory c) := by
  obtain ⟨⟨hn, hb, h2c, h24, hSR⟩, hsroom, α, enc, kh, rows, ders, slots, hu, b', hb0, hbb, hT, hinv, hM⟩ := hin
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have hpb : 2 ^ b' ≤ g.n := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hbb
  have hp0 : 2 ^ g.b0 ≤ 2 ^ b' := Nat.pow_le_pow_right (by decide) hb0
  have hS : g.S.toNat + 8 * 2 ^ b' < 2 ^ 64 := by omega
  unfold clearCode
  rcases zeroIf_spec t g enc rows ders slots hu b' hT hinv (by omega) hS hcap (fun j hj => hsroom j (by omega)) hM with
    hs | ⟨hn1, hz, hfr, hd2, hc2, hg2, hl2⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  have e1 : evaluateHOLFiniteState t (zeroIf g) = (none, (evaluateHOLFiniteState t (zeroIf g)).2) := by
    rw [← hn1]
  rw [seq_normal _ e1]
  generalize (evaluateHOLFiniteState t (zeroIf g)).2 = t2 at hz hfr hd2 hc2 hg2 hl2
  have hCd : t2.memaddrs g.C := by rw [hd2]; exact hT.cnt.1
  rw [seq_normal _ (store_word t2 (.const g.C) (.const 0) g.C 0 (eval_const t2 _) (eval_const t2 0) hCd)]
  let t3 : PState σ := { t2 with memory := fun c => (if c = g.C then HolWordLab.word 0 else t2.memory c) }
  have hC8 : t3.memaddrs (g.C + 8) := by show t2.memaddrs _; rw [hd2]; exact hT.top.1
  rw [seq_normal _ (store_word t3 (.const (g.C + 8)) (.const g.KH) (g.C + 8) g.KH (eval_const t3 _)
    (eval_const t3 _) hC8)]
  let t4 : PState σ := { t3 with memory := fun c => (if c = g.C + 8 then HolWordLab.word g.KH else t3.memory c) }
  have hC16 : t4.memaddrs (g.C + 16) := by show t2.memaddrs _; rw [hd2]; exact hM.1
  rw [seq_normal _ (store_word t4 (.const (g.C + 16)) (.const (BitVec.ofNat 64 (2 ^ g.b0 - 1))) (g.C + 16) _
    (eval_const t4 _) (eval_const t4 _) hC16)]
  let t5 : PState σ := { t4 with memory := fun c =>
    (if c = g.C + 16 then HolWordLab.word (BitVec.ofNat 64 (2 ^ g.b0 - 1)) else t4.memory c) }
  have hCval : (g.C).toNat + 16 < 2 ^ 64 := by omega
  have e8 : (g.C + 8).toNat = g.C.toNat + 8 := toNat_add8 _ (by omega)
  have e16 : (g.C + 16).toNat = g.C.toNat + 16 := tn16 _ hCval
  have hCne : g.C ≠ g.C + 8 := kb_ne_kb8 _
  have h16a : g.C + 16 ≠ g.C + 8 := fun e => by have := congrArg BitVec.toNat e; rw [e16, e8] at this; omega
  have h16b : g.C + 16 ≠ g.C := fun e => by have := congrArg BitVec.toNat e; rw [e16] at this; omega
  have hsT : ∀ j, j < g.n → (g.S + BitVec.ofNat 64 (8 * j)).toNat = g.S.toNat + 8 * j := fun j hj =>
    toNat_add_of_lt _ _ (by omega)
  have hSne : ∀ j, j < g.n → g.S + BitVec.ofNat 64 (8 * j) ≠ g.C ∧ g.S + BitVec.ofNat 64 (8 * j) ≠ g.C + 8 ∧
      g.S + BitVec.ofNat 64 (8 * j) ≠ g.C + 16 := by
    intro j hj'
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> have := congrArg BitVec.toNat x <;> rw [hsT j hj'] at this
    · omega
    · rw [e8] at this; omega
    · rw [e16] at this; omega
  have m5 : ∀ c, t5.memory c = if c = g.C + 16 then .word (BitVec.ofNat 64 (2 ^ g.b0 - 1)) else
      if c = g.C + 8 then .word g.KH else if c = g.C then .word 0 else t2.memory c := fun c => rfl
  have hout : ∀ c, ¬ inR g c → t5.memory c = t.memory c := by
    intro c hc
    have hc0 : c ≠ g.C + 16 := fun e => hc (by rw [e]; refine ⟨?_, ?_⟩ <;> rw [e16] <;> omega)
    have hc1 : c ≠ g.C + 8 := fun e => hc (by rw [e]; refine ⟨?_, ?_⟩ <;> rw [e8] <;> omega)
    have hc2 : c ≠ g.C := fun e => hc (by rw [e]; exact ⟨Nat.le_refl _, by omega⟩)
    rw [m5, ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, hfr c (fun j hj' e => hc (by
      rw [e]; show g.C.toNat ≤ _ ∧ _ < _; rw [hsT j (by omega)]; exact ⟨by omega, by omega⟩))]
  have hd5 : t5.memaddrs = t.memaddrs := by show t2.memaddrs = _; rw [hd2]
  have hVT0 : VT t5 (fun (_ : Unit) => ([] : List (BitVec 64))) [] [] (List.replicate (2 ^ g.b0) 0) (g.live g.b0) 0 := by
    refine ⟨fun j hj' => ⟨0, by simp [hj'], by decide, ?_, ?_⟩, fun i hi => absurd hi (by simp),
      fun i hi => absurd hi (by simp), ⟨by show t2.memaddrs _; exact hCd, ?_⟩, ⟨hC8, ?_⟩, Nat.zero_le _, rfl,
      fun i hi => absurd hi (by simp), Nat.zero_le _, fun i hi => ?_, fun i hi => ?_, ?_, ?_, lR, lD, lK⟩
    · show t2.memaddrs _; rw [hd2]; exact hsroom j (by simp only at hj'; omega)
    · have hj2 : j < g.n := by simp only at hj'; omega
      rw [m5, ite_eq_right (hSne j hj2).2.2, ite_eq_right (hSne j hj2).2.1, ite_eq_right (hSne j hj2).1,
        hz j (by simp only at hj'; omega)]; rfl
    · rw [m5, ite_eq_right h16b.symm, ite_eq_right hCne]; simp
    · rw [m5, ite_eq_right h16a.symm]; simp
    · have := hT.room i hi; show t2.memaddrs _ ∧ _; rw [hd2]; exact this
    · have := hT.hroom i hi; show t2.memaddrs _; rw [hd2]; exact this
    · show g.C.toNat + 16 ≤ g.S.toNat; omega
    · show g.S.toNat + 8 * 2 ^ g.b0 ≤ g.R.toNat; omega
  have hE : EmptyVT t5 g := ⟨Nat.le_trans hb0 hbb, h24, hVT0, by rw [hd5]; exact hM.1, by rw [m5]; simp⟩
  refine Or.inr ⟨t5, rfl, hE, hout, hd5, by show t2.globals = _; rw [hg2], by show t2.code = _; rw [hc2],
    fun y => ?_, fun c hc => ?_⟩
  · show t2.locals.lookup y = _
    exact hl2 y (by simp)
  · have hc0 : c ≠ g.C + 16 := fun e => by rw [e, e16] at hc; omega
    have hc1 : c ≠ g.C + 8 := fun e => by rw [e, e8] at hc; omega
    have hc2 : c ≠ g.C := fun e => by rw [e] at hc; omega
    rw [m5, ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, hfr c (fun j hj' e => by
      rw [e, hsT j (by omega)] at hc; omega)]

/-- The clearing code on any memo: afterwards it holds `∅`, memory outside its region and its descriptor is
untouched, and no local changed (`cj0` included; the statement keeps the row clear's shape). -/
theorem clearCode_core {K V : Type} [BEq K] [LawfulBEq K] [Hashable K] [DecidableEq K] [Inhabited V]
    {enc : K → List (BitVec 64)} {valW : V → BitVec 64} (t : PState σ) (G : BitVec 64) (g : VGeo)
    (m : Std.HashMap K V) (hm : MemoAtG enc valW t G g m) (rest : ProgHOL 64) (w0 : BitVec 64)
    (hw0 : t.locals.lookup lJ0 = some (.val (.word w0)))
    (hGout : ∀ j, j < 8 → ¬ inR g (G + BitVec.ofNat 64 (8 * j))) :
    Stop (evaluateHOLFiniteState t (clearCode g rest)).1 ∨
    ∃ t4 : PState σ, evaluateHOLFiniteState t (clearCode g rest) = evaluateHOLFiniteState t4 rest ∧
      MemoAtG enc valW t4 G g (∅ : Std.HashMap K V) ∧ (∀ c, ¬ inR g c → t4.memory c = t.memory c) ∧
      t4.memaddrs = t.memaddrs ∧ t4.globals = t.globals ∧ t4.code = t.code ∧
      (∀ y, y ≠ lJ0 → t4.locals.lookup y = t.locals.lookup y) ∧ ∃ w, t4.locals.lookup lJ0 = some (.val (.word w)) := by
  obtain ⟨hdesc, hn, hb, hcap, tb, rows, ders, slots, hu, b', ⟨hb0, hbb, hT, hinv, hC1, hC2⟩, hgeo, hroom, hr, hder,
    hrel⟩ := hm
  rcases clearCode_gen t g ⟨hgeo, hroom, K, enc, _, rows, ders, slots, hu, b', hb0, hbb, hT, hinv, hC1, hC2⟩ hcap rest with
    hs | ⟨t4, he, ⟨hb0b, -, hVT, hM1, hM2⟩, hout, hd4, hg4, hc4, hl4, -⟩
  · exact Or.inl hs
  have hds : DescV t4 G g 1 := fun j hj' =>
    ⟨by rw [hd4]; exact (hdesc j hj').1, by rw [hout _ (hGout j hj')]; exact (hdesc j hj').2⟩
  refine Or.inr ⟨t4, he, ⟨hds, hn, hb, hcap, ⟨#[], #[], ∅⟩, [], [], List.replicate (2 ^ g.b0) 0, 0, g.b0,
    ⟨Nat.le_refl _, hb0b, vt_empty_enc (g := g.live g.b0) hVT enc,
      inv_zero _ _ (Nat.two_pow_pos _) (fun a => Nat.mod_lt _ (Nat.two_pow_pos _)), hM1, hM2⟩,
    hgeo, fun j hj => by rw [hd4]; exact hroom j hj, ⟨rfl, fun a => by simp⟩, rfl, memoRel_empty⟩,
    hout, hd4, hg4, hc4, fun y _ => hl4 y, ⟨w0, by rw [hl4]; exact hw0⟩⟩

/-- The continuation after a clear: `cj0` dropped from the environment. -/
theorem inv_after_clear {C : Ctx} {s s' : AState} {Γ : Env} {M : Mem} {D : List MlS} {t u : PState σ}
    (ht : Inv C s Γ M D t) (hsr : SR C s' u) (hl : ∀ y, y ≠ lJ0 → u.locals.lookup y = t.locals.lookup y)
    (hj : ∃ w, u.locals.lookup lJ0 = some (.val (.word w))) : Inv C s' (Γ.kill [lJ0]) [] D u := by
  refine ⟨hsr, fun y w hy => ?_, fun _ _ h => absurd h (by simp), fun y hy => ?_⟩
  · obtain ⟨hk1, hy'⟩ := Env.get_kill Γ _ y w hy
    have hne : y ≠ lJ0 := by simpa using hk1
    rw [hl y hne]; exact ht.env y w hy'
  · by_cases e : y = lJ0
    · subst e; exact hj
    · rw [hl y e]; exact ht.decl y hy

theorem specR_memoClearI {β : Type} {C : Ctx} (hok : CtxOK C) (mk : MemoK) (hne : mk ≠ .instL) (clearOp : AM Unit)
    (hclear : ∀ s, clearOp s = .ok ((), { s with memos := memoUpd mk s.memos ∅ }))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (hj : lJ0 ∈ D)
    (hk : SpecR (Inv C { s with memos := memoUpd mk s.memos ∅ } (Γ.kill [lJ0]) [] D) rest
      { s with memos := memoUpd mk s.memos ∅ } (k ()) R)
    (hne' : mk ≠ .instLP := by decide) :
    SpecR (Inv C s Γ M D) (clearCode (C.mg (.e mk)) rest) s (clearOp >>= k) R := by
  intro t ht
  obtain ⟨w0, hw0⟩ := ht.decl lJ0 hj
  rcases clearCode_core t _ _ _ (by have hx := ht.sr.memo mk; rw [memoAtE_ne hne hne'] at hx; exact hx) rest w0 hw0 (fun j hj' => hok.mdescMemo (.e mk) (.e mk) j hj') with
    hs | ⟨t4, he, hmem, hout, hd4, hg4, hc4, hl4, hj4⟩
  · exact Or.inl hs
  have hsr' : SR C { s with memos := memoUpd mk s.memos ∅ } t4 :=
    sr_upd_region hok (.e mk) ht.sr hout hd4 hg4 hc4 rfl rfl
      (fun k' e => memoSel_upd_ne mk k' (fun x => e (by rw [x])) _ _)
      (fun k' _ => memoSelN_upd k' mk _ _)
      (fun k' e => by injection e with e; subst e; show MemoAtE k' _ _ _ (memoSel k' (memoUpd k' s.memos ∅)); rw [memoSel_upd_same, memoAtE_ne hne hne']; exact hmem)
      (fun k' e => by simp at e)
      (fun _ _ => mirrorEq_refl _) (fun _ e => by simp at e)
      (fun _ _ => by simp) (fun _ => by simp) (mirrorEq_refl _) (cachesOK_congr ht.sr.cok rfl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  rw [he]
  rcases hk t4 (inv_after_clear ht hsr' hl4 hj4) with hs | ⟨w, hr', a, s', hk', hR⟩
  · exact Or.inl hs
  refine Or.inr ⟨w, hr', a, s', ?_, hR⟩
  show (do let r ← clearOp s; match r with | (a, s) => k a s) = _
  rw [hclear]; exact hk'

theorem specR_memoClearNI {β : Type} {C : Ctx} (hok : CtxOK C) (mk : MemoNK) (clearOp : AM Unit)
    (hclear : ∀ s, clearOp s = .ok ((), { s with memos := memoUpdN mk s.memos ∅ }))
    {s : AState} {Γ : Env} {M : Mem} {D : List MlS}
    {rest : ProgHOL 64} {k : Unit → AM β} {R : β → BitVec 64 → AState → PState σ → Prop} (hj : lJ0 ∈ D)
    (hk : SpecR (Inv C { s with memos := memoUpdN mk s.memos ∅ } (Γ.kill [lJ0]) [] D) rest
      { s with memos := memoUpdN mk s.memos ∅ } (k ()) R)
    (hne : mk ≠ .od := by decide) :
    SpecR (Inv C s Γ M D) (clearCode (C.mg (.n mk)) rest) s (clearOp >>= k) R := by
  intro t ht
  obtain ⟨w0, hw0⟩ := ht.decl lJ0 hj
  rcases clearCode_core t _ _ _ ((memoAtNE_ne hne).mp (ht.sr.memoN mk)).1 rest w0 hw0 (fun j hj' => hok.mdescMemo (.n mk) (.n mk) j hj') with
    hs | ⟨t4, he, hmem, hout, hd4, hg4, hc4, hl4, hj4⟩
  · exact Or.inl hs
  have hsr' : SR C { s with memos := memoUpdN mk s.memos ∅ } t4 :=
    sr_upd_region hok (.n mk) ht.sr hout hd4 hg4 hc4 rfl rfl
      (fun k' _ => memoSel_updN k' mk _ _)
      (fun k' e => memoSelN_upd_ne mk k' (fun x => e (by rw [x])) _ _)
      (fun k' e => by simp at e)
      (fun k' e => by
        injection e with e; subst e; show MemoAtNE k' _ _ _ (memoSelN k' (memoUpdN k' s.memos ∅)); rw [memoSelN_upd_same, memoAtNE_ne hne]
        exact ⟨hmem, fun _ _ h => by simp at h⟩)
      (fun _ _ => mirrorEq_refl _) (fun _ e => by simp at e)
      (fun _ _ => by simp) (fun _ => by simp) (mirrorEq_refl _) (cachesOK_congr ht.sr.cok rfl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  rw [he]
  rcases hk t4 (inv_after_clear ht hsr' hl4 hj4) with hs | ⟨w, hr', a, s', hk', hR⟩
  · exact Or.inl hs
  refine Or.inr ⟨w, hr', a, s', ?_, hR⟩
  show (do let r ← clearOp s; match r with | (a, s) => k a s) = _
  rw [hclear]; exact hk'

end ConPanqueque.T
