import ConPanqueque.V.Layout
import ConPanqueque.V.Der
import ConPanqueque.ConsApp2
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Interning an expression node into the whole store

The layout's well-formedness (`LayoutOK`): every table's geometry within
bounds, its handle base the one `Idx.mk`/`Idx.mkWide` gives, table regions
pairwise disjoint, and the directory, the flag words and the key buffer
outside every table. Then a change confined to one table's region keeps
every other table represented (`erep_frame`).
-/

namespace ConPanqueque.V

/-- All table regions of the layout (19 kinds × 2 tiers). -/
def inAny (L : Layout) (a : BitVec 64) : Prop := ∃ k tier, k < 19 ∧ tier < 2 ∧ inR (L.geo k tier) a

structure LayoutOK (L : Layout) (FLs KB : BitVec 64) (kbW : Nat) : Prop where
  pow : ∀ k tier, k < 19 → tier < 2 → (L.geo k tier).n = 2 ^ (L.geo k tier).b
  b56 : ∀ k tier, k < 19 → tier < 2 → (L.geo k tier).b ≤ 56
  cap : ∀ k tier, k < 19 → tier < 2 → (L.geo k tier).cap < 2 ^ 26
  disj : ∀ k1 t1 k2 t2 a, k1 < 19 → t1 < 2 → k2 < 19 → t2 < 2 → (k1 ≠ k2 ∨ t1 ≠ t2) →
    inR (L.geo k1 t1) a → ¬ inR (L.geo k2 t2) a
  dirOut : ∀ m, m < 8 * 38 → ¬ inAny L (L.DIR + BitVec.ofNat 64 (8 * m))
  flOut : ∀ m, m < 4 → ¬ inAny L (FLs + BitVec.ofNat 64 (8 * m))
  kbOut : ∀ m, m < kbW → ¬ inAny L (KB + BitVec.ofNat 64 (8 * m))

section
variable {σ : Type}

/-- A change outside every table region keeps a table represented at its own place. -/
theorem tabAt_frame {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    {t u : PanSemStateFiniteExact 64 σ} {L : Layout} {k tier : Nat} {enc : α → List (BitVec 64)} {kh : α → BitVec 64}
    {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι} (h : TabAt t L k tier enc dW tb mkI kh)
    (hdesc : ∀ m, m < 8 → u.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) =
      t.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)))
    (hm : ∀ c, inR (L.geo k tier) c → u.memory c = t.memory c) (hd : u.memaddrs = t.memaddrs) :
    TabAt u L k tier enc dW tb mkI kh := by
  obtain ⟨hD, hc, rows, ders, slots, hu, hR⟩ := h
  exact ⟨fun m hm' => by rw [hd, hdesc m hm']; exact hD m hm', hc, rows, ders, slots, hu, tierRepV_frame hR hm hd⟩

end

def lEf := ofString "ef"
def lEa := ofString "ea"
def lKb := ofString "ekb"
def lDfv := ofString "df"
def lDav := ofString "da"

/-- The descriptor pointer for kind `k` at a tier, from the directory local. -/
def descK (k tier : Nat) : ExpHOL 64 := .op .add [vv lDir, .const (BitVec.ofNat 64 (64 * (19 * tier + k)))]

/-- `app f a` into the expression store: key words to the buffer, the children's derived words,
the node's, the scratch-child bit, the two tiers' descriptors and the flag, then `internTwo`. -/
def eInternApp : ProgHOL 64 :=
  .seq (.store (vv lKb) (vv lEf))
  (.seq (.store (.op .add [vv lKb, .const 8]) (vv lEa))
  (.seq (.assign .local lDh (vv lEf))
  (.seq (storeDerived 9 10)
  (.seq (.assign .local lDfv (vv lDo1))
  (.seq (.assign .local lDh (vv lEa))
  (.seq (storeDerived 9 10)
  (.seq (.assign .local lDav (vv lDo1))
  (.seq (.assign .local lDv Der.appDataE)
  (.seq (.assign .local lDv2 (.const 0))
  (.seq (.assign .local lSk (.cmp .notEqual
      (.op .or [.shift .lsr (vv lEf) (.const 31), .shift .lsr (vv lEa) (.const 31)]) (.const 0)))
  (.seq (.assign .local lOn (.load .one (vv lFl)))
  (.seq (.assign .local lPg (descK 13 0))
  (.seq (.assign .local lSg (descK 13 1))
  (.seq (.assign .local lK (vv lKb))
  (.seq (.assign .local lL (.const 2))
    internTwo)))))))))))))))

section
variable {σ : Type}

/-- Memory agrees on everything the store representation reads. -/
def Agree (L : Layout) (_FL : BitVec 64) (t u : PanSemStateFiniteExact 64 σ) (k tier : Nat) : Prop :=
  (∀ m, m < 8 → u.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) =
    t.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m))) ∧
  (∀ c, inR (L.geo k tier) c → u.memory c = t.memory c)

theorem erep_frame {t u : PanSemStateFiniteExact 64 σ} {L : Layout} {FL : BitVec 64} {st : EStore}
    (h : ERep t L FL st) (hfl : u.memory FL = t.memory FL) (hd : u.memaddrs = t.memaddrs)
    (hag : ∀ k tier, 9 ≤ k → k < 19 → tier < 2 → Agree L FL t u k tier) : ERep u L FL st := by
  have A : ∀ k tier, 9 ≤ k → k < 19 → tier < 2 → ∀ {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α]
      [DecidableEq α] {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ}
      {mkI : Nat → ι} {kh : α → BitVec 64}, TabAt t L k tier enc dW tb mkI kh → TabAt u L k tier enc dW tb mkI kh :=
    fun k tier h1 h2 h3 _ _ _ _ _ _ _ _ _ _ _ _ hT => tabAt_frame hT (hag k tier h1 h2 h3).1 (hag k tier h1 h2 h3).2 hd
  exact ⟨⟨by rw [hd]; exact h.fl.1, by rw [hfl]; exact h.fl.2⟩,
    A 9 0 (by decide) (by decide) (by decide) h.p0, A 10 0 (by decide) (by decide) (by decide) h.p1,
    A 11 0 (by decide) (by decide) (by decide) h.p2, A 12 0 (by decide) (by decide) (by decide) h.p3,
    tabAtW_of h.p4 (A 13 0 (by decide) (by decide) (by decide) h.p4.1) (hag 13 0 (by decide) (by decide) (by decide)).2 hd, A 14 0 (by decide) (by decide) (by decide) h.p5,
    A 15 0 (by decide) (by decide) (by decide) h.p6, A 16 0 (by decide) (by decide) (by decide) h.p7,
    A 17 0 (by decide) (by decide) (by decide) h.p8, A 18 0 (by decide) (by decide) (by decide) h.p9,
    A 9 1 (by decide) (by decide) (by decide) h.s0, A 10 1 (by decide) (by decide) (by decide) h.s1,
    A 11 1 (by decide) (by decide) (by decide) h.s2, A 12 1 (by decide) (by decide) (by decide) h.s3,
    tabAtW_of h.s4 (A 13 1 (by decide) (by decide) (by decide) h.s4.1) (hag 13 1 (by decide) (by decide) (by decide)).2 hd, A 14 1 (by decide) (by decide) (by decide) h.s5,
    A 15 1 (by decide) (by decide) (by decide) h.s6, A 16 1 (by decide) (by decide) (by decide) h.s7,
    A 17 1 (by decide) (by decide) (by decide) h.s8, A 18 1 (by decide) (by decide) (by decide) h.s9⟩

end

section
variable {σ : Type}

theorem erep_apps {t u : PanSemStateFiniteExact 64 σ} {L : Layout} {FL : BitVec 64} {st : EStore}
    (h : ERep t L FL st) (P' Sc' : Tbl AppNode EIdx UInt64)
    (hP : TabAtW u L 13 0 Enc.encApp dWN P' (mkW 0)) (hS : TabAtW u L 13 1 Enc.encApp dWN Sc' (mkW 1))
    (hfl : u.memory FL = t.memory FL) (hd : u.memaddrs = t.memaddrs)
    (hag : ∀ k tier, 9 ≤ k → k < 19 → tier < 2 → k ≠ 13 → Agree L FL t u k tier) :
    ERep u L FL { st with pers := { st.pers with apps := P' }, scr := { st.scr with apps := Sc' } } := by
  have A : ∀ k tier, 9 ≤ k → k < 19 → tier < 2 → k ≠ 13 → ∀ {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α]
      [DecidableEq α] {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ}
      {mkI : Nat → ι} {kh : α → BitVec 64}, TabAt t L k tier enc dW tb mkI kh → TabAt u L k tier enc dW tb mkI kh :=
    fun k tier h1 h2 h3 h4 _ _ _ _ _ _ _ _ _ _ _ _ hT =>
      tabAt_frame hT (hag k tier h1 h2 h3 h4).1 (hag k tier h1 h2 h3 h4).2 hd
  exact ⟨⟨by rw [hd]; exact h.fl.1, by rw [hfl]; exact h.fl.2⟩,
    A 9 0 (by decide) (by decide) (by decide) (by decide) h.p0, A 10 0 (by decide) (by decide) (by decide) (by decide) h.p1,
    A 11 0 (by decide) (by decide) (by decide) (by decide) h.p2, A 12 0 (by decide) (by decide) (by decide) (by decide) h.p3,
    hP, A 14 0 (by decide) (by decide) (by decide) (by decide) h.p5,
    A 15 0 (by decide) (by decide) (by decide) (by decide) h.p6, A 16 0 (by decide) (by decide) (by decide) (by decide) h.p7,
    A 17 0 (by decide) (by decide) (by decide) (by decide) h.p8, A 18 0 (by decide) (by decide) (by decide) (by decide) h.p9,
    A 9 1 (by decide) (by decide) (by decide) (by decide) h.s0, A 10 1 (by decide) (by decide) (by decide) (by decide) h.s1,
    A 11 1 (by decide) (by decide) (by decide) (by decide) h.s2, A 12 1 (by decide) (by decide) (by decide) (by decide) h.s3,
    hS, A 14 1 (by decide) (by decide) (by decide) (by decide) h.s5,
    A 15 1 (by decide) (by decide) (by decide) (by decide) h.s6, A 16 1 (by decide) (by decide) (by decide) (by decide) h.s7,
    A 17 1 (by decide) (by decide) (by decide) (by decide) h.s8, A 18 1 (by decide) (by decide) (by decide) (by decide) h.s9⟩

theorem idxW_mkN (tag r : UInt32) (htag : tag.toNat < 16) (hr : r ≤ 1) (i : Nat) (hi : i < 2 ^ 26) :
    Enc.idxW (mkN (k := .expr) tag r i) =
      r.toUInt64.toBitVec * 2147483648 + tag.toUInt64.toBitVec * 67108864 + BitVec.ofNat 64 i := by
  have hr' : r.toNat ≤ 1 := by simpa [UInt32.le_iff_toNat_le] using hr
  apply BitVec.eq_of_toNat_eq
  have hw : (mkN (k := .expr) tag r i).word.toNat = r.toNat * 2147483648 + tag.toNat * 67108864 + i := by
    show (r * 2147483648 + tag * 67108864 + UInt32.ofNat i).toNat = _
    simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat', UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rcases (by omega : r.toNat = 0 ∨ r.toNat = 1) with h | h <;> rw [h] <;> omega
  have e1 : (Enc.idxW (mkN (k := .expr) tag r i)).toNat = (mkN (k := .expr) tag r i).word.toNat := by simp [Enc.idxW]
  have l1 : (2147483648 : BitVec 64).toNat = 2147483648 := rfl
  have l2 : (67108864 : BitVec 64).toNat = 67108864 := rfl
  have l3 : (BitVec.ofNat 64 i).toNat = i := by simp; omega
  rw [e1, hw, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, l1, l2, l3]
  simp only [UInt32.toBitVec_toUInt64, BitVec.toNat_setWidth, UInt32.toNat_toBitVec]
  rw [Nat.mod_eq_of_lt (a := r.toNat) (by omega), Nat.mod_eq_of_lt (a := tag.toNat) (by omega)]
  rcases (by omega : r.toNat = 0 ∨ r.toNat = 1) with h | h <;> rw [h] <;> omega

theorem idxW_mkW (r : UInt32) (hr : r ≤ 1) (i : Nat) (hi : i < 2 ^ 30) :
    Enc.idxW (mkW (k := .expr) r i) = r.toUInt64.toBitVec * 2147483648 + 1073741824 + BitVec.ofNat 64 i :=
  ConsIntern.mkWide_word r i hr hi

/-- Everything `eInternApp` writes to or needs as words. -/
def scratchW : List MlS := [lDh, lDt, lDg, lDi, lDo1, lDo2, lDfv, lDav, lDv, lDv2, lSk, lOn, lPg, lSg, lK, lL]

/-- What `eInternApp` guarantees. -/
def EIRes (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL KB : BitVec 64) (st : EStore) (f a : EIdx)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  Stop r.1 ∨ (r.1 = some (.returned (.val (.word (Enc.idxW (st.intern (.app f a)).2)))) ∧
    ERep r.2 L FL (st.intern (.app f a)).1 ∧ r.2.code = t.code ∧ r.2.globals = t.globals ∧
    r.2.memaddrs = t.memaddrs ∧ r.2.topAddr = t.topAddr ∧
    ∀ c, ¬ inAny L c → c ≠ KB → c ≠ KB + 8 → r.2.memory c = t.memory c)


end

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

/-- The constructor-independent tail of an intern at kind `k`: with the key words at `KB` and the
inputs in place, `internTwo` gives `twoTier`'s handle and both tiers' tables re-represented. -/
theorem tailEH_spec (u : PanSemStateFiniteExact 64 σ) (L : Layout) (k : Nat) (enc : α → List (BitVec 64)) {kh : α → BitVec 64}
    (dW : δ → BitVec 64 × BitVec 64) (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = L.base k 0 + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = L.base k 1 + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (hicap : ∀ tier, tier < 2 → (L.geo k tier).cap ≤ icap)
    (P Sc : Tbl α ι δ) (on sk : Bool) (x : α) (d : δ) (KB : BitVec 64)
    (hP : TabAt u L k 0 enc dW P mkP kh) (hS : TabAt u L k 1 enc dW Sc mkS kh)
    (hpow : ∀ tier, tier < 2 → (L.geo k tier).n = 2 ^ (L.geo k tier).b ∧ (L.geo k tier).b ≤ 56)
    (hdis : ∀ c, inR (L.geo k 0) c → ¬ inR (L.geo k 1) c)
    (hdsc : ∀ tier m, tier < 2 → m < 8 → ¬ inR (L.geo k 0) (descAddr L k tier + BitVec.ofNat 64 (8 * m)) ∧
      ¬ inR (L.geo k 1) (descAddr L k tier + BitVec.ofNat 64 (8 * m)))
    (hK : Words u KB (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : (∀ i, i < (enc x).length → ¬ inR (L.geo k 0) (KB + BitVec.ofNat 64 (8 * i)) ∧
      ¬ inR (L.geo k 1) (KB + BitVec.ofNat 64 (8 * i))) ∨
      (u.memory ((L.geo k (if on then 1 else 0)).C + 8) = .word KB ∧
        KB.toNat + 8 * (enc x).length ≤ (L.geo k (if on then 1 else 0)).KH.toNat + 8 * (L.geo k (if on then 1 else 0)).kcap))
    (E1 : Option (ExpHOL 64)) (hin : InputsE E1 u KB (enc x).length (dW d))
    (hpg : u.locals.lookup lPg = some (.val (.word (descAddr L k 0))))
    (hsg : u.locals.lookup lSg = some (.val (.word (descAddr L k 1))))
    (hon : u.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : u.locals.lookup lSk = some (.val (.word (if sk then 1 else 0)))) (hm : Bool) (lhx : HxOK hm u (enc x) (kh x)) :
    Stop (evaluateHOLFiniteState u (internTwoEH hm E1)).1 ∨
      ((evaluateHOLFiniteState u (internTwoEH hm E1)).1 =
          some (.returned (.val (.word (hwd (twoTier P Sc on sk x d mkP mkS).2.2)))) ∧
        TabAt (evaluateHOLFiniteState u (internTwoEH hm E1)).2 L k 0 enc dW (twoTier P Sc on sk x d mkP mkS).1 mkP kh ∧
        TabAt (evaluateHOLFiniteState u (internTwoEH hm E1)).2 L k 1 enc dW (twoTier P Sc on sk x d mkP mkS).2.1 mkS kh ∧
        (evaluateHOLFiniteState u (internTwoEH hm E1)).2.code = u.code ∧
        (evaluateHOLFiniteState u (internTwoEH hm E1)).2.globals = u.globals ∧
        (evaluateHOLFiniteState u (internTwoEH hm E1)).2.memaddrs = u.memaddrs ∧
        (evaluateHOLFiniteState u (internTwoEH hm E1)).2.topAddr = u.topAddr ∧
        ∀ c, ¬ inR (L.geo k 0) c → ¬ inR (L.geo k 1) c → (evaluateHOLFiniteState u (internTwoEH hm E1)).2.memory c = u.memory c) := by
  obtain ⟨hD0, hc0, rp, dp, sp, hup, hP'⟩ := hP
  obtain ⟨hD1, hc1, rs, ds, ss, hus, hS'⟩ := hS
  have hKo2 : (∀ i, i < (enc x).length → ¬ inR (L.geo k 0) (KB + BitVec.ofNat 64 (8 * i)) ∧
      ¬ inR (L.geo k 1) (KB + BitVec.ofNat 64 (8 * i))) ∨
      (on = false ∧ KB = (L.geo k 0).KH + BitVec.ofNat 64 (8 * hup) ∧ hup + (enc x).length ≤ (L.geo k 0).kcap) ∨
      (on = true ∧ KB = (L.geo k 1).KH + BitVec.ofNat 64 (8 * hus) ∧ hus + (enc x).length ≤ (L.geo k 1).kcap) := by
    rcases hKout with h | ⟨hm0, hf⟩
    · exact Or.inl h
    · cases on
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm0 hf
        exact Or.inr (Or.inl ⟨rfl, VKeyIn.top_of_rep hP' hm0 hf⟩)
      · simp only [↓reduceIte] at hm0 hf
        exact Or.inr (Or.inr ⟨rfl, VKeyIn.top_of_rep hS' hm0 hf⟩)
  rcases internTwoEH_spec u enc dW hwd mkP mkS (L.base k 0) (L.base k 1) icap hmkP hmkS hinj P Sc (L.geo k 0) (L.geo k 1)
      rp dp sp hup rs ds ss hus on sk x d KB (descAddr L k 0) (descAddr L k 1)
      (hpow 0 (by decide)).1 (hpow 0 (by decide)).2 hc0 (hicap 0 (by decide))
      (hpow 1 (by decide)).1 (hpow 1 (by decide)).2 hc1 (hicap 1 (by decide)) hP' hS' hD0 hD1 hdis hK hKl hKo2 E1 hin
      hpg hsg hon hsk hm lhx with hs | ⟨hr, ⟨rp', dp', sp', hup', hP2⟩, ⟨rs', ds', ss', hus', hS2⟩, c3, g3, d3, ta3, fr3⟩
  · exact Or.inl hs
  have dsc : ∀ tier, tier < 2 → ∀ m, m < 8 →
      (evaluateHOLFiniteState u (internTwoEH hm E1)).2.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) =
        u.memory (descAddr L k tier + BitVec.ofNat 64 (8 * m)) := fun tier ht m hm =>
    fr3 _ (hdsc tier m ht hm).1 (hdsc tier m ht hm).2
  exact Or.inr ⟨hr, ⟨fun m hm => by rw [d3, dsc 0 (by decide) m hm]; exact hD0 m hm, hc0, rp', dp', sp', hup', hP2⟩,
    ⟨fun m hm => by rw [d3, dsc 1 (by decide) m hm]; exact hD1 m hm, hc1, rs', ds', ss', hus', hS2⟩,
    c3, g3, d3, ta3, fr3⟩


theorem tailE_spec (u : PanSemStateFiniteExact 64 σ) (L : Layout) (k : Nat) (enc : α → List (BitVec 64))
    (dW : δ → BitVec 64 × BitVec 64) (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = L.base k 0 + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = L.base k 1 + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (hicap : ∀ tier, tier < 2 → (L.geo k tier).cap ≤ icap)
    (P Sc : Tbl α ι δ) (on sk : Bool) (x : α) (d : δ) (KB : BitVec 64)
    (hP : TabAt u L k 0 enc dW P mkP (khD enc)) (hS : TabAt u L k 1 enc dW Sc mkS (khD enc))
    (hpow : ∀ tier, tier < 2 → (L.geo k tier).n = 2 ^ (L.geo k tier).b ∧ (L.geo k tier).b ≤ 56)
    (hdis : ∀ c, inR (L.geo k 0) c → ¬ inR (L.geo k 1) c)
    (hdsc : ∀ tier m, tier < 2 → m < 8 → ¬ inR (L.geo k 0) (descAddr L k tier + BitVec.ofNat 64 (8 * m)) ∧
      ¬ inR (L.geo k 1) (descAddr L k tier + BitVec.ofNat 64 (8 * m)))
    (hK : Words u KB (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR (L.geo k 0) (KB + BitVec.ofNat 64 (8 * i)) ∧
      ¬ inR (L.geo k 1) (KB + BitVec.ofNat 64 (8 * i)))
    (E1 : Option (ExpHOL 64)) (hin : InputsE E1 u KB (enc x).length (dW d))
    (hpg : u.locals.lookup lPg = some (.val (.word (descAddr L k 0))))
    (hsg : u.locals.lookup lSg = some (.val (.word (descAddr L k 1))))
    (hon : u.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : u.locals.lookup lSk = some (.val (.word (if sk then 1 else 0)))) :
    Stop (evaluateHOLFiniteState u (internTwoE E1)).1 ∨
      ((evaluateHOLFiniteState u (internTwoE E1)).1 =
          some (.returned (.val (.word (hwd (twoTier P Sc on sk x d mkP mkS).2.2)))) ∧
        TabAt (evaluateHOLFiniteState u (internTwoE E1)).2 L k 0 enc dW (twoTier P Sc on sk x d mkP mkS).1 mkP (khD enc) ∧
        TabAt (evaluateHOLFiniteState u (internTwoE E1)).2 L k 1 enc dW (twoTier P Sc on sk x d mkP mkS).2.1 mkS (khD enc) ∧
        (evaluateHOLFiniteState u (internTwoE E1)).2.code = u.code ∧
        (evaluateHOLFiniteState u (internTwoE E1)).2.globals = u.globals ∧
        (evaluateHOLFiniteState u (internTwoE E1)).2.memaddrs = u.memaddrs ∧
        (evaluateHOLFiniteState u (internTwoE E1)).2.topAddr = u.topAddr ∧
        ∀ c, ¬ inR (L.geo k 0) c → ¬ inR (L.geo k 1) c → (evaluateHOLFiniteState u (internTwoE E1)).2.memory c = u.memory c) :=
  tailEH_spec u L k enc dW hwd mkP mkS icap hmkP hmkS hinj hicap P Sc on sk x d KB hP hS hpow hdis hdsc hK hKl (Or.inl hKout) E1 hin hpg hsg hon hsk false (hxOK_none u _)

theorem tail_spec (u : PanSemStateFiniteExact 64 σ) (L : Layout) (k : Nat) (enc : α → List (BitVec 64))
    (dW : δ → BitVec 64 × BitVec 64) (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = L.base k 0 + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = L.base k 1 + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (hicap : ∀ tier, tier < 2 → (L.geo k tier).cap ≤ icap)
    (P Sc : Tbl α ι δ) (on sk : Bool) (x : α) (d : δ) (KB : BitVec 64)
    (hP : TabAt u L k 0 enc dW P mkP (khD enc)) (hS : TabAt u L k 1 enc dW Sc mkS (khD enc))
    (hpow : ∀ tier, tier < 2 → (L.geo k tier).n = 2 ^ (L.geo k tier).b ∧ (L.geo k tier).b ≤ 56)
    (hdis : ∀ c, inR (L.geo k 0) c → ¬ inR (L.geo k 1) c)
    (hdsc : ∀ tier m, tier < 2 → m < 8 → ¬ inR (L.geo k 0) (descAddr L k tier + BitVec.ofNat 64 (8 * m)) ∧
      ¬ inR (L.geo k 1) (descAddr L k tier + BitVec.ofNat 64 (8 * m)))
    (hK : Words u KB (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR (L.geo k 0) (KB + BitVec.ofNat 64 (8 * i)) ∧
      ¬ inR (L.geo k 1) (KB + BitVec.ofNat 64 (8 * i)))
    (hin : Inputs u KB (enc x).length (dW d))
    (hpg : u.locals.lookup lPg = some (.val (.word (descAddr L k 0))))
    (hsg : u.locals.lookup lSg = some (.val (.word (descAddr L k 1))))
    (hon : u.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : u.locals.lookup lSk = some (.val (.word (if sk then 1 else 0)))) :
    Stop (evaluateHOLFiniteState u internTwo).1 ∨
      ((evaluateHOLFiniteState u internTwo).1 =
          some (.returned (.val (.word (hwd (twoTier P Sc on sk x d mkP mkS).2.2)))) ∧
        TabAt (evaluateHOLFiniteState u internTwo).2 L k 0 enc dW (twoTier P Sc on sk x d mkP mkS).1 mkP (khD enc) ∧
        TabAt (evaluateHOLFiniteState u internTwo).2 L k 1 enc dW (twoTier P Sc on sk x d mkP mkS).2.1 mkS (khD enc) ∧
        (evaluateHOLFiniteState u internTwo).2.code = u.code ∧
        (evaluateHOLFiniteState u internTwo).2.globals = u.globals ∧
        (evaluateHOLFiniteState u internTwo).2.memaddrs = u.memaddrs ∧
        (evaluateHOLFiniteState u internTwo).2.topAddr = u.topAddr ∧
        ∀ c, ¬ inR (L.geo k 0) c → ¬ inR (L.geo k 1) c → (evaluateHOLFiniteState u internTwo).2.memory c = u.memory c) :=
  tailE_spec u L k enc dW hwd mkP mkS icap hmkP hmkS hinj hicap P Sc on sk x d KB hP hS hpow hdis hdsc hK hKl hKout
    none ⟨hin.k, hin.l, hin.dv, hin.dv2⟩ hpg hsg hon hsk
end

end ConPanqueque.V
