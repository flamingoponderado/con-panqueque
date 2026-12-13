import ConPanqueque.V.GrowW
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# The two-tier intern at an app table, with side keys

`internTwoW` is `internTwo` with the app tiers' side-key probe (`probeVWK`: the side array's base, then
`probeVW`) and grow-then-intern (`internVGW`). `internTwoW_spec`: `TRes`, and both tiers' `KW` after.
`kw_frame`: a represented table's `KW` reads only its region.
-/

namespace ConPanqueque.V

def probeVWK : ProgHOL 64 := .dec lKw .one kwBaseE probeVW

def internTwoW : ProgHOL 64 :=
  .ite (vv lOn)
    (.seq (.ite (vv lSk) .skip (withGeoS lPg probeVWK)) (withGeoS lSg internVGW))
    (withGeoS lPg internVGW)

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

/-- The mask word is the live size's. -/
theorem kw_mask {t : PanSemStateFiniteExact 64 σ} {g : VGeo} {m b' : Nat} (hgeo : GeoOK g) (hbb : b' ≤ g.b)
    (h1 : t.memory (g.C + 16) = .word (BitVec.ofNat 64 m)) (hmn : m < g.n)
    (h2 : t.memory (g.C + 16) = .word (BitVec.ofNat 64 (2 ^ b' - 1))) : m = 2 ^ b' - 1 := by
  have hgn : g.n ≤ 2 ^ 56 := by rw [hgeo.1]; exact Nat.pow_le_pow_right (by decide) hgeo.2.1
  have hb' : 2 ^ b' ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (Nat.le_trans hbb hgeo.2.1)
  rw [h2] at h1; injection h1 with e
  have := congrArg BitVec.toNat e; simp at this
  rw [Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt (a := 2 ^ b' - 1) (by omega)] at this; omega

/-- A represented table's `KW` reads only the table's region. -/
theorem kw_frame {t t' : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64}
    {g : VGeo} {tb : Tbl α ι δ} {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat}
    {mkI : Nat → ι} (hKW : KW t g) (hR : TierRepV t enc dW g tb rows ders slots hu mkI)
    (hm : ∀ c, inR g c → t'.memory c = t.memory c) (hd : t'.memaddrs = t.memaddrs) : KW t' g := by
  obtain ⟨b', hb0, hbb, hT, hinv, hC1, hC2⟩ := hR.live
  have lC : g.C.toNat + 16 ≤ g.S.toNat := hT.layC
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have lS : g.S.toNat + 8 * 2 ^ b' ≤ g.R.toNat := hT.layS
  have hle : rows.length ≤ g.cap := hT.le
  have hule : hu ≤ g.kcap := hT.hu_le
  have hp : 0 < 2 ^ b' := Nat.two_pow_pos _
  obtain ⟨m, hmw, hmn, hroomD, ⟨T, hTw, hTle⟩, hadd, hk⟩ := hKW
  have hm' := kw_mask hR.geo hbb hmw hmn hC2
  subst hm'
  have hWn := kwBase_toNat g (2 ^ b' - 1) (by omega) lK
  have e16 : (g.C + 16).toNat = g.C.toNat + 16 := tn16 _ (by omega)
  have e8 : (g.C + 8).toNat = g.C.toNat + 8 := tn8 _ (by omega)
  have sjN : ∀ j, j ≤ 2 ^ b' - 1 → (kwBase g (2 ^ b' - 1) + BitVec.ofNat 64 (16 * j)).toNat =
      (kwBase g (2 ^ b' - 1)).toNat + 16 * j := fun j hj => tn _ _ (by rw [hWn]; omega)
  have inS : ∀ j, j ≤ 2 ^ b' - 1 → inR g (kwBase g (2 ^ b' - 1) + BitVec.ofNat 64 (16 * j)) ∧
      inR g (kwBase g (2 ^ b' - 1) + BitVec.ofNat 64 (16 * j) + 8) := fun j hj =>
    ⟨⟨by rw [sjN j hj, hWn]; omega, by rw [sjN j hj, hWn]; omega⟩,
     ⟨by rw [tn8 _ (by rw [sjN j hj, hWn]; omega), sjN j hj, hWn]; omega,
      by rw [tn8 _ (by rw [sjN j hj, hWn]; omega), sjN j hj, hWn]; omega⟩⟩
  refine ⟨2 ^ b' - 1, by rw [hm _ ⟨by omega, by omega⟩]; exact hmw, hmn, hroomD,
    ⟨T, by rw [hm _ ⟨by omega, by omega⟩]; exact hTw, hTle⟩, fun j hj => by rw [hd]; exact hadd j hj,
    fun j w hj hs hw => ?_⟩
  obtain ⟨v, hv, hv60, _, hsm⟩ := hT.slot j (show j < 2 ^ b' by omega)
  have es : (g.S + BitVec.ofNat 64 (8 * j)).toNat = g.S.toNat + 8 * j := tn _ _ (by omega)
  have hs' : t.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word w := by
    rw [← hm _ ⟨by omega, by omega⟩]; exact hs
  obtain ⟨k0, k1, ⟨P, a1, a2, a3, a4⟩, b1, b2⟩ := hk j w hj hs' hw
  rw [hs'] at hsm; injection hsm with e; subst e
  obtain ⟨i, rfl⟩ : ∃ i, v = i + 1 := ⟨v - 1, by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; exact absurd rfl hw
    · omega⟩
  have hil := hinv.named j i hv
  have hi1 : (BitVec.ofNat 64 (i + 1)).toNat - 1 = i := by simp; omega
  rw [hi1] at a1 a2 ⊢
  obtain ⟨P', _, _, c3, c4, _, c6, c7⟩ := hT.row i hil
  rw [a1] at c3; injection c3 with e; subst e
  have hsh := hT.short i hil
  have hl2 : (enc rows[i]).length = 2 := by
    rw [a2] at c4; injection c4 with e
    have := congrArg BitVec.toNat e; simp at this; omega
  rw [hl2] at c7
  have c7' : P.toNat + 16 ≤ g.KH.toNat + 8 * hu := c7
  have c6' : g.KH.toNat ≤ P.toNat := c6
  have er : (g.R + BitVec.ofNat 64 (16 * i)).toNat = g.R.toNat + 16 * i := tn _ _ (by omega)
  have er8 : (g.R + BitVec.ofNat 64 (16 * i) + 8).toNat = g.R.toNat + 16 * i + 8 := by rw [tn8 _ (by omega), er]
  have ep8 : (P + 8).toNat = P.toNat + 8 := tn8 _ (by omega)
  exact ⟨k0, k1, ⟨P, by rw [hm _ ⟨by omega, by omega⟩]; exact a1, by rw [hm _ ⟨by omega, by omega⟩]; exact a2,
    by rw [hm _ ⟨by omega, by omega⟩]; exact a3, by rw [hm _ ⟨by omega, by omega⟩]; exact a4⟩,
    by rw [hm _ (inS j hj).1]; exact b1, by rw [hm _ (inS j hj).2]; exact b2⟩

/-- `TRes`, and both tiers' side keys after. -/
def TResW (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64) (hwd : ι → BitVec 64)
    (mkP mkS : Nat → ι) (P Sc : Tbl α ι δ) (gp gs : VGeo) (on sk : Bool) (x : α) (d : δ)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  Stop r.1 ∨
    (r.1 = some (.returned (.val (.word (hwd (twoTier P Sc on sk x d mkP mkS).2.2)))) ∧
      (∃ rows ders slots hu, TierRepV r.2 enc dW gp (twoTier P Sc on sk x d mkP mkS).1 rows ders slots hu mkP) ∧
      (∃ rows ders slots hu, TierRepV r.2 enc dW gs (twoTier P Sc on sk x d mkP mkS).2.1 rows ders slots hu mkS) ∧
      r.2.code = t.code ∧ r.2.globals = t.globals ∧ r.2.memaddrs = t.memaddrs ∧ r.2.topAddr = t.topAddr ∧
      (∀ c, ¬ inR gp c → ¬ inR gs c → r.2.memory c = t.memory c) ∧ KW r.2 gp ∧ KW r.2 gs)

theorem tierVW_run (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (d : δ) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (hin : Inputs u K (enc x).length (dW d)) (h2 : ∀ y, (enc y).length = 2) (hKW : KW u g) :
    VResGW u enc dW hwd mkI tb g x d (evaluateHOLFiniteState u (withGeoS gn internVGW)) := by
  obtain ⟨b', hL⟩ := hR.live
  have hL' := hL
  obtain ⟨-, -, -, -, hC1, hC2⟩ := hL'
  exact withGeoS_lift (fun s r => VResGW s enc dW hwd mkI tb g x d r) (fun _ _ _ _ h => vresGW_locals _ h) u gn G g
    (BitVec.ofNat 64 (2 ^ b' - 1)) base internVGW hg hgn hdesc ⟨hC1, hC2⟩
    (internVGW_spec _ enc dW hwd mkI base icap hmk hinj tb rows ders slots hu g b' x d K hR.geo hcap hci
      (liveT_of_eq hL rfl rfl) hR.sroom hR.rel hR.der hK hKl hKout
      (by lk [geoStateS]; exact hin.k) (by lk [geoStateS]; exact hin.l) (by lk [geoStateS]) (by lk [geoStateS])
      (by lk [geoStateS]) (by lk [geoStateS]) (by lk [geoStateS]) (by lk [geoStateS])
      (by lk [geoStateS]; exact hin.dv) (by lk [geoStateS]; exact hin.dv2) (by lk [geoStateS]) (by lk [geoStateS])
      h2 (kw_congr hKW (fun _ => rfl) rfl))

theorem probeVW_run (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (hKl : (enc x).length < 2 ^ 61) (hin : Inputs u K (enc x).length dv)
    (h2 : ∀ y, (enc y).length = 2) (hKW : KW u g) :
    PResV [] u hwd tb x (evaluateHOLFiniteState u (withGeoS gn probeVWK)) := by
  obtain ⟨b', hb0, hbb, hT, hinv, hC1, hC2⟩ := hR.live
  have hb : g.b ≤ 56 := hR.geo.2.1
  have hb' : 2 ^ b' ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (Nat.le_trans hbb hb)
  obtain ⟨m, hmw, hmn, _, _, hkwa⟩ := hKW
  have hm' := kw_mask hR.geo hbb hmw hmn hC2
  subst hm'
  exact withGeoS_lift (fun s r => PResV [] s hwd tb x r)
    (fun _ y _ _ h => presV_dec (presV_mono (B := [y]) (fun _ h => absurd h (List.not_mem_nil)) h)) u gn G g
    (BitVec.ofNat 64 (2 ^ b' - 1)) base probeVWK hg hgn hdesc ⟨hC1, hC2⟩ (by
      unfold probeVWK
      rw [dec_word_eq _ lKw _ _ _ (eval_kwBaseE (geoStateS u g (BitVec.ofNat 64 (2 ^ b' - 1)) base) g (2 ^ b' - 1)
        (by omega) (by lk [geoStateS]) (by lk [geoStateS]))]
      apply presV_dec
      exact presV_mono (A := []) (fun _ h => absurd h List.not_mem_nil)
        (probeVW_spec _ enc hwd mkI base icap hmk hinj tb rows ders slots hu (g.live b') x K rfl
          (show b' ≤ 56 by omega) hcap hci (vt_of_eq hT rfl rfl) hinv hR.rel hK hKl
          (by lk [geoStateS]; exact hin.k) (by lk [geoStateS]; exact hin.l) (by lk [geoStateS]) (by lk [geoStateS])
          (by lk [geoStateS]) (by lk [geoStateS]) h2 _ (lookup_setVar_same _ _ _)
          (kwat_congr hkwa (fun _ => rfl) rfl)))

theorem internTwoW_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (bp bs : BitVec 64) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = bp + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = bs + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (P Sc : Tbl α ι δ) (gp gs : VGeo)
    (rp : List α) (dp : List (BitVec 64 × BitVec 64)) (sp : List Nat) (hup : Nat)
    (rs : List α) (ds : List (BitVec 64 × BitVec 64)) (ss : List Nat) (hus : Nat)
    (on sk : Bool) (x : α) (d : δ) (K Gp Gs : BitVec 64)
    (hnp : gp.n = 2 ^ gp.b) (hbp : gp.b ≤ 56) (hcp : gp.cap < 2 ^ 30) (hcip : gp.cap ≤ icap)
    (hns : gs.n = 2 ^ gs.b) (hbs : gs.b ≤ 56) (hcs : gs.cap < 2 ^ 30) (hcis : gs.cap ≤ icap)
    (hP : TierRepV t enc dW gp P rp dp sp hup mkP) (hS : TierRepV t enc dW gs Sc rs ds ss hus mkS)
    (hdp : DescV t Gp gp bp) (hds : DescV t Gs gs bs) (hdis : ∀ c, inR gp c → ¬ inR gs c)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR gp (K + BitVec.ofNat 64 (8 * i)) ∧ ¬ inR gs (K + BitVec.ofNat 64 (8 * i)))
    (hin : Inputs t K (enc x).length (dW d))
    (hpg : t.locals.lookup lPg = some (.val (.word Gp))) (hsg : t.locals.lookup lSg = some (.val (.word Gs)))
    (hon : t.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : t.locals.lookup lSk = some (.val (.word (if sk then 1 else 0))))
    (h2 : ∀ y, (enc y).length = 2) (hKWp : KW t gp) (hKWs : KW t gs) :
    TResW t enc dW hwd mkP mkS P Sc gp gs on sk x d (evaluateHOLFiniteState t internTwoW) := by
  have hpgn : lPg ∉ [lS, lR, lM, lC0, lCap, lD, lKe] := by decide
  have hsgn : lSg ∉ [lS, lR, lM, lC0, lCap, lD, lKe] := by decide
  unfold internTwoW; rw [ite_word t _ _ _ _ (eval_vv t lOn _ hon)]
  cases on
  · -- scratch tier off
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    unfold TResW; rw [twoTier_off]
    rcases tierVW_run t enc dW hwd mkP bp icap hmkP hinj P rp dp sp hup gp x d K Gp lPg hcp hcip hP hdp hpg hpgn
        hK hKl (fun i hi => (hKout i hi).1) hin h2 hKWp with
      h | ⟨hr, ⟨rows', ders', slots', hu', b'', hL', hrel', hd', c1, c2, c3, c4, c5⟩, hkw'⟩
    · exact Or.inl h
    · exact Or.inr ⟨hr, ⟨rows', ders', slots', hu', tierRepV_of_vresG hP hL' hrel' hd' c3⟩,
        ⟨rs, ds, ss, hus, tierRepV_frame hS (fun c hc => c5 c (fun hp => hdis c hp hc)) c3⟩, c1, c2, c3, c4,
        fun c hc _ => c5 c hc, hkw', kw_frame hKWs hS (fun c hc => c5 c (fun hp => hdis c hp hc)) c3⟩
  · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    -- the scratch tier's intern from a state that agrees with `t`
    have scr : ∀ (sk' : Bool) (u : PanSemStateFiniteExact 64 σ), u.memory = t.memory → u.memaddrs = t.memaddrs →
        u.code = t.code → u.globals = t.globals → u.topAddr = t.topAddr →
        (∀ y, u.locals.lookup y = t.locals.lookup y) →
        twoTier P Sc true sk' x d mkP mkS = (P, (tierInt Sc x d mkS).1, (tierInt Sc x d mkS).2) →
        TResW t enc dW hwd mkP mkS P Sc gp gs true sk' x d
          (evaluateHOLFiniteState u (withGeoS lSg internVGW)) := by
      intro sk' u m dd c g ta hl hA
      have hSu : TierRepV u enc dW gs Sc rs ds ss hus mkS := tierRepV_frame hS (fun b _ => by rw [m]) dd
      have hPu : TierRepV u enc dW gp P rp dp sp hup mkP := tierRepV_frame hP (fun b _ => by rw [m]) dd
      rcases tierVW_run u enc dW hwd mkS bs icap hmkS hinj Sc rs ds ss hus gs x d K Gs lSg hcs hcis hSu
          (fun k hk => by rw [m, dd]; exact hds k hk) (by rw [hl]; exact hsg) hsgn
          (fun k hk => by rw [m, dd]; exact hK k hk) hKl (fun i hi => (hKout i hi).2)
          ⟨by rw [hl]; exact hin.k, by rw [hl]; exact hin.l, by rw [hl]; exact hin.dv, by rw [hl]; exact hin.dv2⟩
          h2 (kw_congr hKWs (fun c => by rw [m]) dd) with
        h | ⟨hr, ⟨rows', ders', slots', hu', b'', hL', hrel', hd', c1, c2, c3, c4, c5⟩, hkw'⟩
      · exact Or.inl h
      · unfold TResW; rw [hA]
        exact Or.inr ⟨hr, ⟨rp, dp, sp, hup, tierRepV_frame hPu (fun b hb => c5 b (hdis b hb)) c3⟩,
          ⟨rows', ders', slots', hu', tierRepV_of_vresG hSu hL' hrel' hd' c3⟩, by rw [c1, c], by rw [c2, g], by rw [c3, dd],
          by rw [c4, ta], fun b _ hb => by rw [c5 b hb, m],
          kw_frame (kw_congr hKWp (fun c => by rw [m]) dd) hPu (fun b hb => c5 b (hdis b hb)) c3, hkw'⟩
    have eite := ite_word t (vv lSk) .skip (withGeoS lPg probeVWK) _ (eval_vv t lSk _ hsk)
    cases sk
    · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at eite
      rcases probeVW_run t enc dW hwd mkP bp icap hmkP hinj P rp dp sp hup gp x K Gp lPg hcp hcip hP hdp hpg hpgn
          hK hKl hin h2 hKWp with hs | ⟨m1, d1, c1, g1, ta1, hit | ⟨hf, hr, hfr⟩⟩
      · exact Or.inl (seq_stop _ _ _ (by rw [eite]; exact hs))
      · obtain ⟨h, hf, hr⟩ := hit
        rw [seq_abort _ _ _ _ (by rw [eite]; exact hr), eite]
        unfold TResW; rw [twoTier_hit P Sc x d mkP mkS h hf]
        exact Or.inr ⟨hr, ⟨rp, dp, sp, hup, tierRepV_frame hP (fun b _ => by rw [m1]) d1⟩,
          ⟨rs, ds, ss, hus, tierRepV_frame hS (fun b _ => by rw [m1]) d1⟩, c1, g1, d1, ta1, fun b _ _ => by rw [m1],
          kw_congr hKWp (fun c => by rw [m1]) d1, kw_congr hKWs (fun c => by rw [m1]) d1⟩
      · generalize hq : evaluateHOLFiniteState t (withGeoS lPg probeVWK) = q at hr hfr m1 d1 c1 g1 ta1 eite
        obtain ⟨q1, u⟩ := q
        simp only at hr; subst hr
        rw [seq_normal _ eite]
        exact scr false u m1 d1 c1 g1 ta1 (fun y => hfr y (by simp)) (twoTier_miss P Sc x d mkP mkS hf)
    · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true] at eite
      rw [seq_normal _ (eite.trans (skip_evalV t))]
      exact scr true t rfl rfl rfl rfl rfl (fun _ => rfl) (twoTier_sk P Sc x d mkP mkS)


end

end ConPanqueque.V
