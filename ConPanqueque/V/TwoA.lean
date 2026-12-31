import ConPanqueque.V.ProbeOnlyA
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# The two-tier intern at an app table, with packed keys

`internTwoA` is `internTwo` with the app tiers' probe (`probeVAK`: `KH` into `cka`, then `probeVA`) and
grow-then-intern (`internVGA`). `internTwoA_spec`: `TRes` for zero `VT` derived pairs (`dW`), and both tiers' `KA` and
`KD` (of the real derived map `dR`) after.
-/

namespace ConPanqueque.V

def probeVAK : ProgHOL 64 := .dec lKa .one kaE probeVA

def internTwoA (E1 : ExpHOL 64) : ProgHOL 64 :=
  .ite (vv lOn)
    (.seq (.ite (vv lSk) .skip (withGeoS lPg probeVAK)) (withGeoS lSg (internVGA E1)))
    (withGeoS lPg (internVGA E1))

/-- The inputs of an app-tier run: key, length, the second derived word, and the derived-word
expression's inputs `df`/`da` (the first derived word is computed from them on insertion). -/
structure InputsA {σ : Type} (u : PanSemStateFiniteExact 64 σ) (K : BitVec 64) (L : Nat) (d2 dfv dav : BitVec 64) : Prop where
  k : u.locals.lookup lK = some (.val (.word K))
  l : u.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 L)))
  dv : ∃ v, u.locals.lookup lDv = some (.val (.word v))
  dv2 : u.locals.lookup lDv2 = some (.val (.word d2))
  df : u.locals.lookup (ofString "df") = some (.val (.word dfv))
  da : u.locals.lookup (ofString "da") = some (.val (.word dav))

/-- `E1` computes the first derived word from `df`/`da`. -/
def EOK {σ : Type} (E1 : ExpHOL 64) (dfv dav v : BitVec 64) : Prop :=
  ∀ s : PanSemStateFiniteExact 64 σ, s.locals.lookup (ofString "df") = some (.val (.word dfv)) →
    s.locals.lookup (ofString "da") = some (.val (.word dav)) →
    @evalHOLExact 64 σ _ s.toExact (fun c => Classical.propDecidable (s.memaddrs c)) E1 = some (.val (.word v))

section
variable {σ : Type}

theorem ka_congr {t u : PanSemStateFiniteExact 64 σ} {g : VGeo} (h : KA t g)
    (hm : ∀ c, u.memory c = t.memory c) (_hd : u.memaddrs = t.memaddrs) : KA u g := by
  obtain ⟨n, hn, h1, h2, h3⟩ := h
  exact ⟨n, hn, by rw [hm]; exact h1, by rw [hm]; exact h2, fun i hi => by rw [hm]; exact h3 i hi⟩

variable {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

omit [LawfulBEq α] in
/-- A represented table's `KA` reads only the table's region. -/
theorem ka_frameT {t t' : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64}
    {g : VGeo} {tb : Tbl α ι δ} {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat}
    {mkI : Nat → ι} (hKA : KA t g) (hR : TierRepV t enc dW g tb rows ders slots hu mkI)
    (hm : ∀ c, inR g c → t'.memory c = t.memory c) (_hd : t'.memaddrs = t.memaddrs) : KA t' g := by
  obtain ⟨b', -, -, hT, -, -, -⟩ := hR.live
  have lC : g.C.toNat + 16 ≤ g.S.toNat := hT.layC
  have lS : g.S.toNat + 8 * 2 ^ b' ≤ g.R.toNat := hT.layS
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  exact ka_frame hKA (by omega) (by omega) lK (fun c hc => hm c hc)

omit [LawfulBEq α] in
/-- A represented table's `KD` reads only the table's region. -/
theorem kd_frameT {t t' : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {dW dR : δ → BitVec 64 × BitVec 64}
    {g : VGeo} {tb : Tbl α ι δ} {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat}
    {mkI : Nat → ι} (hKD : KD t g (tb.der.toList.map dR)) (hR : TierRepV t enc dW g tb rows ders slots hu mkI)
    (hm : ∀ c, inR g c → t'.memory c = t.memory c) : KD t' g (tb.der.toList.map dR) := by
  obtain ⟨b', -, -, hT, -, -, -⟩ := hR.live
  have lC : g.C.toNat + 16 ≤ g.S.toNat := hT.layC
  have lS : g.S.toNat + 8 * 2 ^ b' ≤ g.R.toNat := hT.layS
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have hl : (tb.der.toList.map dR).length ≤ g.cap := by
    have e1 := hR.der; have e2 := hT.dlen; have e3 := hT.le
    have : (tb.der.toList.map dR).length = (tb.der.toList.map dW).length := by simp
    rw [this, e1, e2]; exact e3
  exact kd_frame hKD (by omega) lD lK hl hm

/-- `TRes`, and both tiers' packed keys after. -/
def TResA (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW dR : δ → BitVec 64 × BitVec 64) (hwd : ι → BitVec 64)
    (mkP mkS : Nat → ι) (P Sc : Tbl α ι δ) (gp gs : VGeo) (on sk : Bool) (x : α) (d : δ)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  Stop r.1 ∨
    (r.1 = some (.returned (.val (.word (hwd (twoTier P Sc on sk x d mkP mkS).2.2)))) ∧
      (∃ rows ders slots hu, TierRepV r.2 enc dW gp (twoTier P Sc on sk x d mkP mkS).1 rows ders slots hu mkP) ∧
      (∃ rows ders slots hu, TierRepV r.2 enc dW gs (twoTier P Sc on sk x d mkP mkS).2.1 rows ders slots hu mkS) ∧
      r.2.code = t.code ∧ r.2.globals = t.globals ∧ r.2.memaddrs = t.memaddrs ∧ r.2.topAddr = t.topAddr ∧
      (∀ c, ¬ inR gp c → ¬ inR gs c → r.2.memory c = t.memory c) ∧ KA r.2 gp ∧ KA r.2 gs ∧
      KD r.2 gp ((twoTier P Sc on sk x d mkP mkS).1.der.toList.map dR) ∧
      KD r.2 gs ((twoTier P Sc on sk x d mkP mkS).2.1.der.toList.map dR))

theorem tierVA_run (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW dR : δ → BitVec 64 × BitVec 64)
    (hz : ∀ d, dW d = (0, 0)) (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (d : δ) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (E1 : ExpHOL 64) (dfv dav : BitVec 64)
    (hin : InputsA u K (enc x).length (dR d).2 dfv dav) (hE1 : EOK (σ := σ) E1 dfv dav (dR d).1)
    (h2 : ∀ y, (enc y).length = 2) (hKW : KA u g) (hKD : KD u g (tb.der.toList.map dR)) :
    VResGA u enc dW dR hwd mkI tb g x d (evaluateHOLFiniteState u (withGeoS gn (internVGA E1))) := by
  obtain ⟨v0, hv0⟩ := hin.dv
  obtain ⟨b', hL⟩ := hR.live
  have hL' := hL
  obtain ⟨-, -, -, -, hC1, hC2⟩ := hL'
  exact withGeoS_lift (fun s r => VResGA s enc dW dR hwd mkI tb g x d r) (fun _ _ _ _ h => vresGA_locals _ h) u gn G g
    (BitVec.ofNat 64 (2 ^ b' - 1)) base (internVGA E1) hg hgn hdesc ⟨hC1, hC2⟩
    (internVGA_spec (geoStateS u g (BitVec.ofNat 64 (2 ^ b' - 1)) base) enc dW dR hz hwd mkI base icap hmk hinj tb rows ders slots hu g b' x d K hR.geo hcap hci
      (liveT_of_eq hL rfl rfl) hR.sroom hR.rel hR.der hK hKl hKout
      (by lk [geoStateS]; exact hin.k) (by lk [geoStateS]; exact hin.l) (by lk [geoStateS]) (by lk [geoStateS])
      (by lk [geoStateS]) (by lk [geoStateS]) (by lk [geoStateS]) (by lk [geoStateS])
      E1 v0 dfv dav (by lk [geoStateS]; exact hv0) (by lk [geoStateS]; exact hin.df) (by lk [geoStateS]; exact hin.da) hE1
      (by lk [geoStateS]; exact hin.dv2) (by lk [geoStateS]) (by lk [geoStateS])
      h2 (ka_congr hKW (fun _ => rfl) rfl) (kd_mem hKD (fun _ _ _ => rfl) hL.2.2.1.layD hL.2.2.1.layK
        (by have e1 := hR.der; have e2 := hL.2.2.1.dlen; have e3 := hL.2.2.1.le
            have : (tb.der.toList.map dR).length = (tb.der.toList.map dW).length := by simp
            rw [this, e1, e2]; exact e3)))

theorem probeVA_run (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (hKl : (enc x).length < 2 ^ 61) (hin : InputsA u K (enc x).length d2 dfv dav)
    (h2 : ∀ y, (enc y).length = 2) (hKA : KA u g) :
    PResV [] u hwd tb x (evaluateHOLFiniteState u (withGeoS gn probeVAK)) := by
  obtain ⟨b', hb0, hbb, hT, hinv, hC1, hC2⟩ := hR.live
  have hb : g.b ≤ 56 := hR.geo.2.1
  exact withGeoS_lift (fun s r => PResV [] s hwd tb x r)
    (fun _ y _ _ h => presV_dec (presV_mono (B := [y]) (fun _ h => absurd h (List.not_mem_nil)) h)) u gn G g
    (BitVec.ofNat 64 (2 ^ b' - 1)) base probeVAK hg hgn hdesc ⟨hC1, hC2⟩ (by
      unfold probeVAK
      rw [dec_word_eq _ lKa _ _ _ (eval_kaE (geoStateS u g (BitVec.ofNat 64 (2 ^ b' - 1)) base) g hKA (by omega)
        hT.cnt.1 hT.top.1 (by lk [geoStateS]))]
      apply presV_dec
      exact presV_mono (A := []) (fun _ h => absurd h List.not_mem_nil)
        (probeVA_spec _ enc hwd mkI base icap hmk hinj tb rows ders slots hu (g.live b') x K rfl
          (show b' ≤ 56 by omega) hcap hci (vt_of_eq hT rfl rfl) hinv hR.rel hK hKl
          (by lk [geoStateS]; exact hin.k) (by lk [geoStateS]; exact hin.l) (by lk [geoStateS]) (by lk [geoStateS])
          (by lk [geoStateS]) (by lk [geoStateS]) h2 hKA (lookup_setVar_same _ _ _)))

theorem internTwoA_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW dR : δ → BitVec 64 × BitVec 64)
    (hz : ∀ d, dW d = (0, 0)) (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (bp bs : BitVec 64) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = bp + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = bs + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (P Sc : Tbl α ι δ) (gp gs : VGeo)
    (rp : List α) (dp : List (BitVec 64 × BitVec 64)) (sp : List Nat) (hup : Nat)
    (rs : List α) (ds : List (BitVec 64 × BitVec 64)) (ss : List Nat) (hus : Nat)
    (on sk : Bool) (x : α) (d : δ) (K Gp Gs : BitVec 64)
    (_hnp : gp.n = 2 ^ gp.b) (_hbp : gp.b ≤ 56) (hcp : gp.cap < 2 ^ 30) (hcip : gp.cap ≤ icap)
    (_hns : gs.n = 2 ^ gs.b) (_hbs : gs.b ≤ 56) (hcs : gs.cap < 2 ^ 30) (hcis : gs.cap ≤ icap)
    (hP : TierRepV t enc dW gp P rp dp sp hup mkP) (hS : TierRepV t enc dW gs Sc rs ds ss hus mkS)
    (hdp : DescV t Gp gp bp) (hds : DescV t Gs gs bs) (hdis : ∀ c, inR gp c → ¬ inR gs c)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR gp (K + BitVec.ofNat 64 (8 * i)) ∧ ¬ inR gs (K + BitVec.ofNat 64 (8 * i)))
    (E1 : ExpHOL 64) (dfv dav : BitVec 64)
    (hin : InputsA t K (enc x).length (dR d).2 dfv dav) (hE1 : EOK (σ := σ) E1 dfv dav (dR d).1)
    (hpg : t.locals.lookup lPg = some (.val (.word Gp))) (hsg : t.locals.lookup lSg = some (.val (.word Gs)))
    (hon : t.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : t.locals.lookup lSk = some (.val (.word (if sk then 1 else 0))))
    (h2 : ∀ y, (enc y).length = 2) (hKWp : KA t gp) (hKWs : KA t gs)
    (hKDp : KD t gp (P.der.toList.map dR)) (hKDs : KD t gs (Sc.der.toList.map dR)) :
    TResA t enc dW dR hwd mkP mkS P Sc gp gs on sk x d (evaluateHOLFiniteState t (internTwoA E1)) := by
  have hpgn : lPg ∉ [lS, lR, lM, lC0, lCap, lD, lKe] := by decide
  have hsgn : lSg ∉ [lS, lR, lM, lC0, lCap, lD, lKe] := by decide
  unfold internTwoA; rw [ite_word t _ _ _ _ (eval_vv t lOn _ hon)]
  cases on
  · -- scratch tier off
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    unfold TResA; rw [twoTier_off]
    rcases tierVA_run t enc dW dR hz hwd mkP bp icap hmkP hinj P rp dp sp hup gp x d K Gp lPg hcp hcip hP hdp hpg hpgn
        hK hKl (fun i hi => (hKout i hi).1) E1 dfv dav hin hE1 h2 hKWp hKDp with
      ⟨h | ⟨hr, ⟨rows', ders', slots', hu', b'', hL', hrel', hd', c1, c2, c3, c4, c5⟩⟩, hkw0⟩
    · exact Or.inl h
    · have hk := hkw0.resolve_left (fun hs => stop_ne_returned hs _ hr)
      exact Or.inr ⟨hr, ⟨rows', ders', slots', hu', tierRepV_of_vresG hP hL' hrel' hd' c3⟩,
        ⟨rs, ds, ss, hus, tierRepV_frame hS (fun c hc => c5 c (fun hp => hdis c hp hc)) c3⟩, c1, c2, c3, c4,
        fun c hc _ => c5 c hc, hk.1, ka_frameT hKWs hS (fun c hc => c5 c (fun hp => hdis c hp hc)) c3, hk.2,
        kd_frameT hKDs hS (fun c hc => c5 c (fun hp => hdis c hp hc))⟩
  · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    -- the scratch tier's intern from a state that agrees with `t`
    have scr : ∀ (sk' : Bool) (u : PanSemStateFiniteExact 64 σ), u.memory = t.memory → u.memaddrs = t.memaddrs →
        u.code = t.code → u.globals = t.globals → u.topAddr = t.topAddr →
        (∀ y, u.locals.lookup y = t.locals.lookup y) →
        twoTier P Sc true sk' x d mkP mkS = (P, (tierInt Sc x d mkS).1, (tierInt Sc x d mkS).2) →
        TResA t enc dW dR hwd mkP mkS P Sc gp gs true sk' x d
          (evaluateHOLFiniteState u (withGeoS lSg (internVGA E1))) := by
      intro sk' u m dd c g ta hl hA
      have hSu : TierRepV u enc dW gs Sc rs ds ss hus mkS := tierRepV_frame hS (fun b _ => by rw [m]) dd
      have hPu : TierRepV u enc dW gp P rp dp sp hup mkP := tierRepV_frame hP (fun b _ => by rw [m]) dd
      rcases tierVA_run u enc dW dR hz hwd mkS bs icap hmkS hinj Sc rs ds ss hus gs x d K Gs lSg hcs hcis hSu
          (fun k hk => by rw [m, dd]; exact hds k hk) (by rw [hl]; exact hsg) hsgn
          (fun k hk => by rw [m, dd]; exact hK k hk) hKl (fun i hi => (hKout i hi).2)
          E1 dfv dav ⟨by rw [hl]; exact hin.k, by rw [hl]; exact hin.l, by rw [hl]; exact hin.dv, by rw [hl]; exact hin.dv2,
            by rw [hl]; exact hin.df, by rw [hl]; exact hin.da⟩ hE1
          h2 (ka_congr hKWs (fun c => by rw [m]) dd) (kd_frameT hKDs hS (fun c _ => by rw [m])) with
        ⟨h | ⟨hr, ⟨rows', ders', slots', hu', b'', hL', hrel', hd', c1, c2, c3, c4, c5⟩⟩, hkw0⟩
      · exact Or.inl h
      · unfold TResA; rw [hA]
        have hk := hkw0.resolve_left (fun hs => stop_ne_returned hs _ hr)
        exact Or.inr ⟨hr, ⟨rp, dp, sp, hup, tierRepV_frame hPu (fun b hb => c5 b (hdis b hb)) c3⟩,
          ⟨rows', ders', slots', hu', tierRepV_of_vresG hSu hL' hrel' hd' c3⟩, by rw [c1, c], by rw [c2, g], by rw [c3, dd],
          by rw [c4, ta], fun b _ hb => by rw [c5 b hb, m],
          ka_frameT (ka_congr hKWp (fun c => by rw [m]) dd) hPu (fun b hb => c5 b (hdis b hb)) c3, hk.1,
          kd_frameT (kd_frameT hKDp hP (fun c _ => by rw [m])) hPu (fun b hb => c5 b (hdis b hb)), hk.2⟩
    have eite := ite_word t (vv lSk) .skip (withGeoS lPg probeVAK) _ (eval_vv t lSk _ hsk)
    cases sk
    · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at eite
      rcases probeVA_run t enc dW hwd mkP bp icap hmkP hinj P rp dp sp hup gp x K Gp lPg hcp hcip hP hdp hpg hpgn
          hK hKl hin h2 hKWp with hs | ⟨m1, d1, c1, g1, ta1, hit | ⟨hf, hr, hfr⟩⟩
      · exact Or.inl (seq_stop _ _ _ (by rw [eite]; exact hs))
      · obtain ⟨h, hf, hr⟩ := hit
        rw [seq_abort _ _ _ _ (by rw [eite]; exact hr), eite]
        unfold TResA; rw [twoTier_hit P Sc x d mkP mkS h hf]
        exact Or.inr ⟨hr, ⟨rp, dp, sp, hup, tierRepV_frame hP (fun b _ => by rw [m1]) d1⟩,
          ⟨rs, ds, ss, hus, tierRepV_frame hS (fun b _ => by rw [m1]) d1⟩, c1, g1, d1, ta1, fun b _ _ => by rw [m1],
          ka_congr hKWp (fun c => by rw [m1]) d1, ka_congr hKWs (fun c => by rw [m1]) d1,
          kd_frameT hKDp hP (fun c _ => by rw [m1]), kd_frameT hKDs hS (fun c _ => by rw [m1])⟩
      · generalize hq : evaluateHOLFiniteState t (withGeoS lPg probeVAK) = q at hr hfr m1 d1 c1 g1 ta1 eite
        obtain ⟨q1, u⟩ := q
        simp only at hr; subst hr
        rw [seq_normal _ eite]
        exact scr false u m1 d1 c1 g1 ta1 (fun y => hfr y (by simp)) (twoTier_miss P Sc x d mkP mkS hf)
    · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true] at eite
      rw [seq_normal _ (eite.trans (skip_evalV t))]
      exact scr true t rfl rfl rfl rfl rfl (fun _ => rfl) (twoTier_sk P Sc x d mkP mkS)


end

end ConPanqueque.V
