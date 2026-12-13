import ConPanqueque.V.ProbeOnlyW
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# An app tier's grow-then-intern, keeping the side keys

`internVGW`: the generic `growChk`; the side array's base `W = Ke − 16·(m + 1)` for the (possibly new) mask;
if the table grew, a room check (`(Ke − top)/16 ≥ m + 1`, else hang) and the rebuild `kwFill`; then
`internVW` with the key heap's end at `W`. `internVGW_spec`: `internVG`'s result, and `KW` after.
-/

namespace ConPanqueque.V

def lM0 := ofString "cm0"

/-- `Ke − 16·(m + 1)`. -/
def kwBaseE : ExpHOL 64 := .op .sub [vv lKe, .shift .lsl (.op .add [vv lM, .const 1]) (.const 4)]

/-- Nonzero when the key heap's free words are fewer than the side array needs. -/
def kwRoomE : ExpHOL 64 :=
  .cmp .lower (.shift .lsr (.op .sub [vv lKe, .load .one (.op .add [vv lC0, .const 8])]) (.const 4))
    (.op .add [vv lM, .const 1])

def internVGW : ProgHOL 64 :=
  .dec lKw .one (.const 0) (.dec lFj .one (.const 0) (.dec lFv .one (.const 0) (.dec lFp .one (.const 0)
  (.dec lM0 .one (vv lM)
  (.seq growChk
  (.seq (.assign .local lKw kwBaseE)
  (.seq (.ite (.cmp .notEqual (vv lM) (vv lM0)) (.ite kwRoomE hang kwFill) .skip)
  (.seq (.assign .local lKe (vv lKw)) internVW))))))))

/-- The geometry `internVW` sees at live size `2^b`: the key heap ends at the side array. -/
abbrev VGeo.side (g : VGeo) (b : Nat) : VGeo := { g.live b with kcap := g.kcap - 2 * 2 ^ b }

section
variable {σ : Type} {α : Type}

theorem vt_kdown {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat}
    (h : VT t enc rows ders slots g hu) (k : Nat) (hk : hu ≤ k) (hk' : k ≤ g.kcap) :
    VT t enc rows ders slots { g with kcap := k } hu :=
  ⟨h.slot, h.row, h.short, h.cnt, h.top, hk, h.dlen, h.der, h.le, h.room,
    fun i hi => h.hroom i (by simp at hi; omega), h.layC, h.layS, h.layR, h.layD, by have := h.layK; simp; omega⟩

theorem vt_kup {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu k : Nat}
    (h : VT t enc rows ders slots { g with kcap := k } hu) (hk : k ≤ g.kcap)
    (hroom : ∀ i, i < g.kcap → t.memaddrs (g.KH + BitVec.ofNat 64 (8 * i))) (hlay : g.KH.toNat + 8 * g.kcap < 2 ^ 64) :
    VT t enc rows ders slots g hu :=
  ⟨h.slot, h.row, h.short, h.cnt, h.top, by have := h.hu_le; simp at this; omega, h.dlen, h.der, h.le, h.room,
    hroom, h.layC, h.layS, h.layR, h.layD, hlay⟩

theorem kwBase_toNat (g : VGeo) (m : Nat) (h1 : 16 * (m + 1) ≤ g.KH.toNat + 8 * g.kcap)
    (h2 : g.KH.toNat + 8 * g.kcap < 2 ^ 64) :
    (kwBase g m).toNat = g.KH.toNat + 8 * g.kcap - 16 * (m + 1) := by
  unfold kwBase
  have e : (g.KH + BitVec.ofNat 64 (8 * g.kcap)).toNat = g.KH.toNat + 8 * g.kcap := tn _ _ h2
  rw [BitVec.toNat_sub, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16 * (m + 1)) (by omega)]
  omega

/-- The side geometry's key-heap end is the side array's base. -/
theorem side_end (g : VGeo) (b : Nat) (h1 : 16 * 2 ^ b ≤ 8 * g.kcap) (h2 : g.KH.toNat + 8 * g.kcap < 2 ^ 64) :
    (g.side b).KH + BitVec.ofNat 64 (8 * (g.side b).kcap) = kwBase g (2 ^ b - 1) := by
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  apply BitVec.eq_of_toNat_eq
  rw [kwBase_toNat g _ (by omega) h2]
  show (g.KH + BitVec.ofNat 64 (8 * (g.kcap - 2 * 2 ^ b))).toNat = _
  rw [tn _ _ (by omega)]
  omega

theorem eval_kwBaseE (s : PanSemStateFiniteExact 64 σ) (g : VGeo) (m : Nat) (hm : m < 2 ^ 60)
    (hke : s.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (hM : s.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 m)))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) kwBaseE =
      some (.val (.word (kwBase g m))) := by
  simp [kwBaseE, vv, evalHOLExact, evalListHOLExact, hke, hM, wordOpHOL, wordOp, valueIsWord, valueWord,
    wordShiftHOL]
  unfold kwBase
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
  omega

end

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

/-- `VResG`, and the side keys after. -/
def VResGW (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (tb : Tbl α ι δ) (g : VGeo) (x : α) (d : δ)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  Stop r.1 ∨
    (r.1 = some (.returned (.val (.word (hwd (tierInt tb x d mkI).2)))) ∧
      (∃ rows' ders' slots' hu' b'', LiveT r.2 enc g rows' ders' slots' hu' b'' ∧
        TblRel (tierInt tb x d mkI).1 rows' mkI ∧ (tierInt tb x d mkI).1.der.toList.map dW = ders' ∧
        r.2.code = t.code ∧ r.2.globals = t.globals ∧ r.2.memaddrs = t.memaddrs ∧ r.2.topAddr = t.topAddr ∧
        ∀ c, ¬ inR g c → r.2.memory c = t.memory c) ∧ KW r.2 g)

theorem vresGW_locals {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64}
    {hwd : ι → BitVec 64} {mkI : Nat → ι} {tb : Tbl α ι δ} {g : VGeo} {x : α} {d : δ}
    {r1 : Option (PanSemResultExact 64)} {st : PanSemStateFiniteExact 64 σ} (L : HolFiniteMapExact MlS (ValueHOL 64))
    (h : VResGW t enc dW hwd mkI tb g x d (r1, st)) : VResGW t enc dW hwd mkI tb g x d (r1, { st with locals := L }) := by
  rcases h with h | ⟨hr, ⟨rows', ders', slots', hu', b'', hL, rest⟩, hkw⟩
  · exact Or.inl h
  · exact Or.inr ⟨hr, ⟨rows', ders', slots', hu', b'', liveT_of_eq hL rfl rfl, rest⟩, kw_congr hkw (fun _ => rfl) rfl⟩

theorem vresGW_trans {s t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {dW : δ → BitVec 64 × BitVec 64}
    {hwd : ι → BitVec 64} {mkI : Nat → ι} {tb : Tbl α ι δ} {g : VGeo} {x : α} {d : δ}
    {r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ}
    (h : VResGW s enc dW hwd mkI tb g x d r) (hm : ∀ c, ¬ inR g c → s.memory c = t.memory c)
    (hc : s.code = t.code) (hg : s.globals = t.globals) (hd : s.memaddrs = t.memaddrs) (ht : s.topAddr = t.topAddr) :
    VResGW t enc dW hwd mkI tb g x d r := by
  rcases h with h | ⟨hr, ⟨rows', ders', slots', hu', b'', hL, hrel, hder, c1, c2, c3, c4, c5⟩, hkw⟩
  · exact Or.inl h
  · exact Or.inr ⟨hr, ⟨rows', ders', slots', hu', b'', hL, hrel, hder, c1.trans hc, c2.trans hg, c3.trans hd,
      c4.trans ht, fun c h' => (c5 c h').trans (hm c h')⟩, hkw⟩

/-- After the side array is right for the live mask: point the key heap's end at it and intern. -/
theorem tailW (s : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (sl : List Nat) (hu : Nat) (g : VGeo)
    (b'' : Nat) (x : α) (d : δ) (K : BitVec 64)
    (hgeo : GeoOK g) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap) (hb0 : g.b0 ≤ b'') (hbb : b'' ≤ g.b)
    (hT : VT s enc rows ders sl (g.side b'') hu) (hinv : Inv (α := α) (homeV enc b'') rows sl (2 ^ b''))
    (hC16 : s.memaddrs (g.C + 16) ∧ s.memory (g.C + 16) = .word (BitVec.ofNat 64 (2 ^ b'' - 1)))
    (hroomK : ∀ i, i < g.kcap → s.memaddrs (g.KH + BitVec.ofNat 64 (8 * i)))
    (hlayK : g.KH.toNat + 8 * g.kcap < 2 ^ 64) (hk2 : 16 * 2 ^ b'' ≤ 8 * g.kcap)
    (hkw : KWat s g (kwBase g (2 ^ b'' - 1)) (2 ^ b'' - 1))
    (hrel : TblRel tb rows mkI) (hder : tb.der.toList.map dW = ders)
    (hK : Words s K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i))) (h2 : ∀ y, (enc y).length = 2)
    (lK' : s.locals.lookup lK = some (.val (.word K)))
    (ll : s.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc x).length))))
    (lm : s.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b'' - 1)))))
    (ls : s.locals.lookup lS = some (.val (.word g.S))) (lr : s.locals.lookup lR = some (.val (.word g.R)))
    (lc : s.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : s.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))))
    (ld : s.locals.lookup lD = some (.val (.word g.D)))
    (ldv : s.locals.lookup lDv = some (.val (.word (dW d).1)))
    (ldv2 : s.locals.lookup lDv2 = some (.val (.word (dW d).2)))
    (lke : s.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lhb : s.locals.lookup lHb = some (.val (.word base)))
    (lkw : s.locals.lookup lKw = some (.val (.word (kwBase g (2 ^ b'' - 1))))) :
    VResGW s enc dW hwd mkI tb g x d (evaluateHOLFiniteState s (.seq (.assign .local lKe (vv lKw)) internVW)) := by
  have hb56 : b'' ≤ 56 := Nat.le_trans hbb hgeo.2.1
  have hp : 0 < 2 ^ b'' := Nat.two_pow_pos _
  have hbn : 2 ^ b'' ≤ g.n := by rw [hgeo.1]; exact Nat.pow_le_pow_right (by decide) hbb
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lS : g.S.toNat + 8 * 2 ^ b'' ≤ g.R.toNat := hT.layS
  have lC : g.C.toNat + 16 ≤ g.S.toNat := hT.layC
  have hWe := (side_end g b'' hk2 hlayK).symm
  have hWn : (kwBase g (2 ^ b'' - 1)).toNat = g.KH.toNat + 8 * g.kcap - 16 * 2 ^ b'' := by
    rw [kwBase_toNat g (2 ^ b'' - 1) (by omega) hlayK]; omega
  rw [seq_normal _ (ConsLoop.assign_local s lKe (vv lKw) _ _ (eval_vv s lKw _ lkw) lke)]
  have hl1 : ∀ y, y ≠ lKe → (setVarHOLFinite lKe (.val (.word (kwBase g (2 ^ b'' - 1)))) s).locals.lookup y =
      s.locals.lookup y := fun y hy => lookup_setVar_other _ _ hy
  have inRside : ∀ c, inR (g.side b'') c → inR g c := fun c hc =>
    ⟨hc.1, by have h' : c.toNat < g.KH.toNat + 8 * (g.kcap - 2 * 2 ^ b'') := hc.2; omega⟩
  have inWR : ∀ c, inW (kwBase g (2 ^ b'' - 1)) (2 ^ b'') c → inR g c := fun c hc =>
    ⟨by have := hc.1; rw [hWn] at this; omega, by have := hc.2; rw [hWn] at this; omega⟩
  rcases internVW_spec (setVarHOLFinite lKe (.val (.word (kwBase g (2 ^ b'' - 1)))) s) enc dW hwd mkI base icap hmk hinj tb rows ders sl hu (g.side b'') x d K rfl hb56 hcap hci
      (vt_of_eq hT rfl rfl) hinv hrel hder hK hKl (fun i hi hc => hKout i hi (inRside _ hc))
      (by rw [hl1 _ (by decide)]; exact lK') (by rw [hl1 _ (by decide)]; exact ll)
      (by rw [hl1 _ (by decide)]; exact lm) (by rw [hl1 _ (by decide)]; exact ls)
      (by rw [hl1 _ (by decide)]; exact lr) (by rw [hl1 _ (by decide)]; exact lc)
      (by rw [hl1 _ (by decide)]; exact lcap) (by rw [hl1 _ (by decide)]; exact ld)
      (by rw [hl1 _ (by decide)]; exact ldv) (by rw [hl1 _ (by decide)]; exact ldv2)
      (by rw [← hWe]; exact lookup_setVar_same _ _ _) (by rw [hl1 _ (by decide)]; exact lhb)
      h2 _ hWe (by rw [hl1 _ (by decide)]; exact lkw) (kwat_congr hkw (fun _ => rfl) rfl)
      (by show _ + 16 * 2 ^ b'' ≤ _; rw [hWn]; omega)
      (fun i hi hc => hKout i (by rw [h2]; exact hi) (inWR _ hc)) with
    h | ⟨hr, rows', ders', slots', hu', hT', hi', hrel', hd', e1, e2, e3, e4, e5, e6, e7⟩
  · exact Or.inl h
  · have hule : hu' ≤ g.kcap - 2 * 2 ^ b'' := hT'.hu_le
    refine Or.inr ⟨hr, ⟨rows', ders', slots', hu', b'',
      ⟨hb0, hbb, vt_kup hT' (Nat.sub_le _ _) (fun i hi => by rw [e3]; exact hroomK i hi) hlayK, hi',
        by rw [e3]; exact hC16.1, by rw [e6 hgeo.2.2.2.1]; exact hC16.2⟩,
      hrel', hd', e1, e2, e3, e4, fun c hc => e5 c (fun h' => hc (inRside _ h')) (fun h' => hc (inWR _ h'))⟩, ?_⟩
    refine ⟨2 ^ b'' - 1, by rw [e6 hgeo.2.2.2.1]; exact hC16.2, by omega, by omega,
      ⟨g.KH + BitVec.ofNat 64 (8 * hu'), hT'.top.2, ?_⟩, e7⟩
    rw [hWn, tn _ _ (by omega)]; omega

end

section
variable {σ : Type} {α : Type} [DecidableEq α]

/-- The rebuild's precondition, from the table at the side geometry. -/
theorem fillPre_of (s : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (rows : List α)
    (ders : List (BitVec 64 × BitVec 64)) (sl : List Nat) (hu : Nat) (g : VGeo) (b : Nat)
    (hT : VT s enc rows ders sl (g.side b) hu) (hnamed : ∀ (j i : Nat), sl[j]? = some (i + 1) → i < rows.length)
    (h2 : ∀ y, (enc y).length = 2) (hb : b ≤ 56) (hk : 16 * 2 ^ b ≤ 8 * g.kcap)
    (hroomK : ∀ i, i < g.kcap → s.memaddrs (g.KH + BitVec.ofNat 64 (8 * i))) (hlayK : g.KH.toNat + 8 * g.kcap < 2 ^ 64)
    (ls : s.locals.lookup lS = some (.val (.word g.S))) (lr : s.locals.lookup lR = some (.val (.word g.R)))
    (lkw : s.locals.lookup lKw = some (.val (.word (kwBase g (2 ^ b - 1)))))
    (lm : s.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b - 1)))))
    (fj : ∃ w, s.locals.lookup lFj = some (.val (.word w))) (fv : ∃ w, s.locals.lookup lFv = some (.val (.word w)))
    (fp : ∃ w, s.locals.lookup lFp = some (.val (.word w))) :
    FillPre s g.S g.R (kwBase g (2 ^ b - 1)) (2 ^ b - 1) := by
  have hp : 0 < 2 ^ b := Nat.two_pow_pos _
  have hb60 : 2 ^ b ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hb
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lS : g.S.toNat + 8 * 2 ^ b ≤ g.R.toNat := hT.layS
  have hule : hu ≤ g.kcap - 2 * 2 ^ b := hT.hu_le
  have hle : rows.length ≤ g.cap := hT.le
  have hWn : (kwBase g (2 ^ b - 1)).toNat = g.KH.toNat + 8 * g.kcap - 16 * 2 ^ b := by
    rw [kwBase_toNat g (2 ^ b - 1) (by omega) hlayK]; omega
  refine ⟨ls, lr, lkw, lm, fj, fv, fp, by omega, by rw [hWn]; omega, fun j hj => ?_, fun j w hj hsm hw => ?_,
    fun j hj => ?_⟩
  · obtain ⟨v, _, hv60, hd, hm⟩ := hT.slot j (show j < 2 ^ b by omega)
    refine ⟨by rw [tn _ _ (by omega), hWn]; omega, hd, BitVec.ofNat 64 v, hm, by simp; omega⟩
  · obtain ⟨v, hv, hv60, _, hm⟩ := hT.slot j (show j < 2 ^ b by omega)
    rw [hsm] at hm; injection hm with e; subst e
    obtain ⟨i, rfl⟩ : ∃ i, v = i + 1 := ⟨v - 1, by
      rcases Nat.eq_zero_or_pos v with h | h
      · subst h; exact absurd rfl hw
      · omega⟩
    have hil := hnamed j i hv
    have hi1 : (BitVec.ofNat 64 (i + 1)).toNat - 1 = i := by simp; omega
    rw [hi1]
    obtain ⟨P, a1, _, a3, _, a5, a6, a7⟩ := hT.row i hil
    have hl2 := h2 rows[i]
    rw [hl2] at a7
    obtain ⟨k0, k1, hkk⟩ : ∃ k0 k1 : BitVec 64, enc rows[i] = [k0, k1] := by
      match enc rows[i], hl2 with
      | [k0, k1], _ => exact ⟨k0, k1, rfl⟩
    rw [hkk] at a5
    obtain ⟨m0, m1⟩ := words2_mem a5
    have d0 : s.memaddrs P := by have := (a5 0 (by simp)).1; simpa using this
    have d1 : s.memaddrs (P + 8) := (a5 1 (by simp)).1
    have a7' : P.toNat + 16 ≤ g.KH.toNat + 8 * hu := a7
    refine ⟨P, k0, k1, by rw [tn _ _ (by omega), hWn]; omega, a1, a3, by rw [hWn]; omega,
      by rw [tn8 _ (by omega), hWn]; omega, d0, d1, m0, m1⟩
  · have hW16 : ∀ q, q < 2 * 2 ^ b → kwBase g (2 ^ b - 1) + BitVec.ofNat 64 (8 * q) =
        g.KH + BitVec.ofNat 64 (8 * (g.kcap - 2 * 2 ^ b + q)) := fun q hq => by
      apply BitVec.eq_of_toNat_eq
      rw [tn _ _ (by rw [hWn]; omega), tn _ _ (by omega), hWn]; omega
    have hj' : j < 2 ^ b := by omega
    constructor
    · rw [show 16 * j = 8 * (2 * j) by omega, hW16 _ (by omega)]; exact hroomK _ (by omega)
    · have e : kwBase g (2 ^ b - 1) + BitVec.ofNat 64 (16 * j) + 8 = kwBase g (2 ^ b - 1) + BitVec.ofNat 64 (8 * (2 * j + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [tn8 _ (by rw [tn _ _ (by rw [hWn]; omega), hWn]; omega), tn _ _ (by rw [hWn]; omega),
          tn _ _ (by rw [hWn]; omega)]; omega
      rw [e, hW16 _ (by omega)]; exact hroomK _ (by omega)

/-- After the rebuild, the side keys hold for the mask. -/
theorem kwat_of_fill (s u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (rows : List α)
    (ders : List (BitVec 64 × BitVec 64)) (sl : List Nat) (hu : Nat) (g : VGeo) (b : Nat)
    (hT : VT s enc rows ders sl (g.side b) hu) (hnamed : ∀ (j i : Nat), sl[j]? = some (i + 1) → i < rows.length)
    (h2 : ∀ y, (enc y).length = 2) (hb : b ≤ 56) (hk : 16 * 2 ^ b ≤ 8 * g.kcap) (hlayK : g.KH.toNat + 8 * g.kcap < 2 ^ 64)
    (hP : FillPre s g.S g.R (kwBase g (2 ^ b - 1)) (2 ^ b - 1))
    (hI : FillInv s g.S g.R (kwBase g (2 ^ b - 1)) (2 ^ b - 1) u)
    (hfin : u.locals.lookup lFj = some (.val (.word (BitVec.ofNat 64 (2 ^ b - 1 + 1))))) :
    KWat u g (kwBase g (2 ^ b - 1)) (2 ^ b - 1) := by
  have hp : 0 < 2 ^ b := Nat.two_pow_pos _
  have hb60 : 2 ^ b ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hb
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have hle : rows.length ≤ g.cap := hT.le
  have hWn : (kwBase g (2 ^ b - 1)).toNat = g.KH.toNat + 8 * g.kcap - 16 * 2 ^ b := by
    rw [kwBase_toNat g (2 ^ b - 1) (by omega) hlayK]; omega
  obtain ⟨hd, _, _, _, _, _, _, hmem, j0, hj0, hJ, hdone⟩ := hI
  have ej : j0 = 2 ^ b - 1 + 1 := by
    rw [hJ] at hfin; injection hfin with e; injection e with e; injection e with e
    have := congrArg BitVec.toNat e; simp at this; omega
  subst ej
  refine ⟨fun j hj => by rw [hd]; exact hP.wd j hj, fun j w hj hsm hw => ?_⟩
  obtain ⟨sb, _, _⟩ := hP.slot j hj
  have hsm' : s.memory (g.S + BitVec.ofNat 64 (8 * j)) = .word w := by rw [← hmem _ (Or.inl sb)]; exact hsm
  obtain ⟨P, k0, k1, rb, _, rm, pb, p8b, _, _, pm, p8m⟩ := hP.row j w hj hsm' hw
  obtain ⟨s0, s1⟩ := hdone j k0 k1 (by omega) ⟨w, P, hsm', hw, rm, pm, p8m⟩
  -- the row's count word
  obtain ⟨v, hv, hv60, _, hm⟩ := hT.slot j (show j < 2 ^ b by omega)
  rw [hsm'] at hm; injection hm with e; subst e
  obtain ⟨i, rfl⟩ : ∃ i, v = i + 1 := ⟨v - 1, by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; exact absurd rfl hw
    · omega⟩
  have hil := hnamed j i hv
  have hi1 : (BitVec.ofNat 64 (i + 1)).toNat - 1 = i := by simp; omega
  rw [hi1] at rb rm ⊢
  obtain ⟨P', _, _, _, a4, _, _, _⟩ := hT.row i hil
  rw [h2] at a4
  have r8 : (g.R + BitVec.ofNat 64 (16 * i) + 8).toNat < (kwBase g (2 ^ b - 1)).toNat := by
    rw [tn8 _ (by omega), tn _ _ (by omega), hWn]; omega
  exact ⟨k0, k1, ⟨P, by rw [hmem _ (Or.inl rb)]; exact rm, by rw [hmem _ (Or.inl r8)]; exact a4,
    by rw [hmem _ (Or.inl pb)]; exact pm, by rw [hmem _ (Or.inl p8b)]; exact p8m⟩, s0, s1⟩

end

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

/-- **`internVGW`**: `internVG`'s result, and the side keys after, given them before. -/
theorem internVGW_spec
    (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (b' : Nat) (x : α) (d : δ) (K : BitVec 64)
    (hgeo : GeoOK g) (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hL : LiveT t enc g rows ders slots hu b') (hroom : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j)))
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
    (lhb : t.locals.lookup lHb = some (.val (.word base)))
    (h2 : ∀ y, (enc y).length = 2) (hKW : KW t g) :
    VResGW t enc dW hwd mkI tb g x d (evaluateHOLFiniteState t internVGW) := by
  have hgeo' := hgeo
  obtain ⟨hn, hb, h2cap, hlayC, hlayS⟩ := hgeo'
  have hL' := hL
  obtain ⟨hb0, hbb, hT, hinv, hC16d, hC16⟩ := hL'
  have hlayK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have hroomK : ∀ i, i < g.kcap → t.memaddrs (g.KH + BitVec.ofNat 64 (8 * i)) := hT.hroom
  have hp : 0 < 2 ^ b' := Nat.two_pow_pos _
  have hb56 : b' ≤ 56 := Nat.le_trans hbb hb
  have hb60 : 2 ^ b' ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hb56
  have hgn : g.n ≤ 2 ^ 56 := by rw [hn]; exact Nat.pow_le_pow_right (by decide) hb
  have hule0 : hu ≤ g.kcap := hT.hu_le
  obtain ⟨m, hmw, hmn, hroomD, ⟨T, hTw, hTle⟩, hkwa⟩ := hKW
  have hm : m = 2 ^ b' - 1 := by
    rw [hC16] at hmw; injection hmw with e
    have := congrArg BitVec.toNat e; simp at this
    rw [Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt (a := 2 ^ b' - 1) (by omega)] at this; omega
  subst hm
  have hWn := kwBase_toNat g (2 ^ b' - 1) (by omega) hlayK
  have hTn : T.toNat = g.KH.toNat + 8 * hu := by
    have e := hT.top.2; rw [hTw] at e; injection e with e; rw [e]
    show (g.KH + BitVec.ofNat 64 (8 * hu)).toNat = _; exact tn _ _ (by omega)
  have hk2 : 16 * 2 ^ b' ≤ 8 * g.kcap ∧ hu ≤ g.kcap - 2 * 2 ^ b' := by
    rw [hTn, hWn] at hTle; omega
  unfold internVGW
  rw [dec_word_eq t lKw _ 0 _ (eval_const t 0)]; apply vresGW_locals
  let t1 := setVarHOLFinite lKw (.val (.word 0)) t
  rw [dec_word_eq t1 lFj _ 0 _ (eval_const t1 0)]; apply vresGW_locals
  let t2 := setVarHOLFinite lFj (.val (.word 0)) t1
  rw [dec_word_eq t2 lFv _ 0 _ (eval_const t2 0)]; apply vresGW_locals
  let t3 := setVarHOLFinite lFv (.val (.word 0)) t2
  rw [dec_word_eq t3 lFp _ 0 _ (eval_const t3 0)]; apply vresGW_locals
  let t4 := setVarHOLFinite lFp (.val (.word 0)) t3
  rw [dec_word_eq t4 lM0 (vv lM) _ _ (eval_vv t4 lM _ (by lk [t4, t3, t2, t1]; exact lm))]; apply vresGW_locals
  let t5 := setVarHOLFinite lM0 (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))) t4
  have l5 : ∀ y, y ≠ lM0 → y ≠ lFp → y ≠ lFv → y ≠ lFj → y ≠ lKw → t5.locals.lookup y = t.locals.lookup y := by
    intro y a1 a2 a3 a4 a5; lk [t5, t4, t3, t2, t1]
  rcases growChk_spec t5 g enc rows ders slots hu b' hgeo hcap (liveT_of_eq hL rfl rfl) hroom
      (by rw [l5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lm)
      (by rw [l5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ls)
      (by rw [l5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lr)
      (by rw [l5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lc)
      (by rw [l5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lcap) with
    hs | ⟨hn1, hsame | ⟨hbg, hG⟩⟩
  · exact Or.inl (seq_stop _ _ _ hs)
  · -- no grow: the side keys are right for the mask
    generalize hq : evaluateHOLFiniteState t5 growChk = q at hn1 hsame
    obtain ⟨q1, s1⟩ := q
    simp only at hn1 hsame; subst hn1
    rw [seq_normal _ hq]
    obtain ⟨m1, d1, c1, g1, ta1, l1⟩ := hsame
    have lk1 : ∀ y, y ≠ lM0 → y ≠ lFp → y ≠ lFv → y ≠ lFj → y ≠ lKw → s1.locals.lookup y = t.locals.lookup y :=
      fun y a1 a2 a3 a4 a5 => by rw [l1]; exact l5 y a1 a2 a3 a4 a5
    have eW := eval_kwBaseE s1 g (2 ^ b' - 1) (by omega)
      (by rw [lk1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lke)
      (by rw [lk1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lm)
    rw [seq_normal _ (ConsLoop.assign_local s1 lKw kwBaseE _ 0 eW (by rw [l1]; lk [t5, t4, t3, t2, t1]))]
    let s2 := setVarHOLFinite lKw (.val (.word (kwBase g (2 ^ b' - 1)))) s1
    have lk2 : ∀ y, y ≠ lKw → y ≠ lM0 → y ≠ lFp → y ≠ lFv → y ≠ lFj → s2.locals.lookup y = t.locals.lookup y :=
      fun y a0 a1 a2 a3 a4 => by lk [s2]; exact lk1 y a1 a2 a3 a4 a0
    have hM2 : s2.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))) := by
      rw [lk2 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lm
    have hM02 : s2.locals.lookup lM0 = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))) := by
      lk [s2]; rw [l1]; lk [t5]
    have hc0 : @evalHOLExact 64 σ _ s2.toExact (fun a => Classical.propDecidable (s2.memaddrs a))
        (.cmp .notEqual (vv lM) (vv lM0)) = some (.val (.word 0)) := by
      rw [ConsLoop.eval_cmp_of s2 .notEqual _ _ _ _ (eval_vv s2 lM _ hM2) (eval_vv s2 lM0 _ hM02)]
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    rw [seq_normal _ (show evaluateHOLFiniteState s2 (.ite (.cmp .notEqual (vv lM) (vv lM0))
        (.ite kwRoomE hang kwFill) .skip) = (none, s2) from by rw [ite_word s2 _ _ _ _ hc0]; simp [skip_evalV])]
    have hms2 : s2.memory = t.memory := m1
    have hds2 : s2.memaddrs = t.memaddrs := d1
    have L2 : ∀ y, y ≠ lKw → y ≠ lM0 → y ≠ lFp → y ≠ lFv → y ≠ lFj → ∀ v, t.locals.lookup y = v →
        s2.locals.lookup y = v := fun y a0 a1 a2 a3 a4 v hv => by rw [lk2 y a0 a1 a2 a3 a4]; exact hv
    exact vresGW_trans (tailW s2 enc dW hwd mkI base icap hmk hinj tb rows ders slots hu g b' x d K hgeo hcap hci
        hb0 hbb (vt_kdown (vt_of_eq hT hms2 hds2) _ hk2.2 (Nat.sub_le _ _)) hinv
        ⟨by rw [hds2]; exact hC16d, by rw [hms2]; exact hC16⟩
        (fun i hi => by rw [hds2]; exact hroomK i hi) hlayK hk2.1
        (kwat_congr hkwa (fun c => by rw [hms2]) hds2)
        hrel hder (fun k hk => by rw [hms2, hds2]; exact hK k hk) hKl hKout h2
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ lK')
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ ll) hM2
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ ls)
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ lr)
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ lc)
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ lcap)
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ ld)
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ ldv)
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ ldv2)
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ lke)
        (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) _ lhb)
        (lookup_setVar_same _ _ _))
      (fun c _ => by rw [hms2]) c1 g1 d1 ta1
  · -- grown: check room, rebuild the side array
    generalize hq : evaluateHOLFiniteState t5 growChk = q at hn1 hG
    obtain ⟨q1, s1⟩ := q
    simp only at hn1 hG; subst hn1
    rw [seq_normal _ hq]
    obtain ⟨⟨sl, hT1, hi1⟩, hm1, hM1, hl1, d1, c1, g1, ta1, hfr1⟩ := hG
    have hp1 : 2 ^ (b' + 1) = 2 * 2 ^ b' := by rw [Nat.pow_succ]; omega
    have hb156 : b' + 1 ≤ 56 := by omega
    have lk1 : ∀ y, y ≠ lM → y ≠ lM0 → y ≠ lFp → y ≠ lFv → y ≠ lFj → y ≠ lKw →
        s1.locals.lookup y = t.locals.lookup y :=
      fun y h0 a1 a2 a3 a4 a5 => by rw [hl1 y h0 List.not_mem_nil]; exact l5 y a1 a2 a3 a4 a5
    have eW := eval_kwBaseE s1 g (2 ^ (b' + 1) - 1) (by omega)
      (by rw [lk1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact lke) hM1
    rw [seq_normal _ (ConsLoop.assign_local s1 lKw kwBaseE _ 0 eW
      (by rw [hl1 _ (by decide) List.not_mem_nil]; lk [t5, t4, t3, t2, t1]))]
    let s2 := setVarHOLFinite lKw (.val (.word (kwBase g (2 ^ (b' + 1) - 1)))) s1
    have lk2 : ∀ y, y ≠ lKw → y ≠ lM → y ≠ lM0 → y ≠ lFp → y ≠ lFv → y ≠ lFj →
        s2.locals.lookup y = t.locals.lookup y :=
      fun y a0 h0 a1 a2 a3 a4 => by lk [s2]; exact lk1 y h0 a1 a2 a3 a4 a0
    have L2 : ∀ y, y ≠ lKw → y ≠ lM → y ≠ lM0 → y ≠ lFp → y ≠ lFv → y ≠ lFj → ∀ v, t.locals.lookup y = v →
        s2.locals.lookup y = v := fun y a0 h0 a1 a2 a3 a4 v hv => by rw [lk2 y a0 h0 a1 a2 a3 a4]; exact hv
    have hM2 : s2.locals.lookup lM = some (.val (.word (BitVec.ofNat 64 (2 ^ (b' + 1) - 1)))) := by
      lk [s2]; exact hM1
    have hM02 : s2.locals.lookup lM0 = some (.val (.word (BitVec.ofNat 64 (2 ^ b' - 1)))) := by
      lk [s2]; rw [hl1 _ (by decide) List.not_mem_nil]; lk [t5]
    have hne : BitVec.ofNat 64 (2 ^ (b' + 1) - 1) ≠ BitVec.ofNat 64 (2 ^ b' - 1) := fun e => by
      have := congrArg BitVec.toNat e; simp at this
      rw [Nat.mod_eq_of_lt (a := 2 ^ (b' + 1) - 1) (by omega), Nat.mod_eq_of_lt (a := 2 ^ b' - 1) (by omega)] at this
      omega
    have hc1 : @evalHOLExact 64 σ _ s2.toExact (fun a => Classical.propDecidable (s2.memaddrs a))
        (.cmp .notEqual (vv lM) (vv lM0)) = some (.val (.word 1)) := by
      rw [ConsLoop.eval_cmp_of s2 .notEqual _ _ _ _ (eval_vv s2 lM _ hM2) (eval_vv s2 lM0 _ hM02)]
      simp [Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; exact hne
    -- the room check
    have hule1 : hu ≤ g.kcap := hT1.hu_le
    have hld : @evalHOLExact 64 σ _ s2.toExact (fun a => Classical.propDecidable (s2.memaddrs a))
        (.load .one (.op .add [vv lC0, .const 8])) = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * hu)))) := by
      rw [eval_load_word s2 _ _ (eval_add2 s2 _ _ _ _ (eval_vv s2 lC0 _
          (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ lc)) (eval_const s2 8))
        hT1.top.1]
      show some (ValueHOL.val (s1.memory (g.C + 8))) = _; rw [hT1.top.2]
    have hroomv : (g.KH + BitVec.ofNat 64 (8 * g.kcap) - (g.KH + BitVec.ofNat 64 (8 * hu))) >>> (4 : BitVec 64).toNat =
        BitVec.ofNat 64 ((g.kcap - hu) / 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ushiftRight, BitVec.toNat_sub, tn _ _ hlayK,
        tn _ _ (by omega), toNat_ofNat_lt _ (by omega), Nat.shiftRight_eq_div_pow]
      omega
    have hcr : @evalHOLExact 64 σ _ s2.toExact (fun a => Classical.propDecidable (s2.memaddrs a)) kwRoomE =
        some (.val (.word (bw ((g.kcap - hu) / 2 < 2 ^ (b' + 1))))) := by
      unfold kwRoomE
      rw [ConsLoop.eval_cmp_of s2 .lower _ _ _ (BitVec.ofNat 64 (2 ^ (b' + 1) - 1 + 1))
        (by rw [eval_shr s2 _ _ _ (eval_sub2 s2 _ _ _ _ (eval_vv s2 lKe _
            (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ lke)) hld) (by decide),
            hroomv])
        (eval_inc s2 lM _ (by omega) hM2)]
      have e1 : 2 ^ (b' + 1) - 1 + 1 = 2 ^ (b' + 1) := by omega
      rw [e1]
      by_cases h : (g.kcap - hu) / 2 < 2 ^ (b' + 1)
      · have : BitVec.ofNat 64 ((g.kcap - hu) / 2) < BitVec.ofNat 64 (2 ^ (b' + 1)) := by
          rw [BitVec.lt_def, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]; exact h
        simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
      · have : ¬ BitVec.ofNat 64 ((g.kcap - hu) / 2) < BitVec.ofNat 64 (2 ^ (b' + 1)) := by
          rw [BitVec.lt_def, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]; exact h
        simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
    have eO := ite_word s2 _ (.ite kwRoomE hang kwFill) .skip _ hc1
    simp only [ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true, ↓reduceIte] at eO
    have eI := ite_word s2 _ hang kwFill _ hcr
    by_cases hro : (g.kcap - hu) / 2 < 2 ^ (b' + 1)
    · simp only [bw, hro, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true] at eI
      exact Or.inl (seq_stop _ _ _ (by rw [eO, eI]; exact hang_stop s2))
    simp only [bw, hro, ↓reduceIte, ne_eq, not_true_eq_false] at eI
    have hk2' : 16 * 2 ^ (b' + 1) ≤ 8 * g.kcap ∧ hu ≤ g.kcap - 2 * 2 ^ (b' + 1) := by omega
    have hT2 : VT s2 enc rows ders sl (g.side (b' + 1)) hu := vt_kdown (vt_of_eq (t' := s2) hT1 rfl rfl) _ hk2'.2 (Nat.sub_le _ _)
    have hroomK2 : ∀ i, i < g.kcap → s2.memaddrs (g.KH + BitVec.ofNat 64 (8 * i)) := fun i hi => by
      show s1.memaddrs _; rw [d1]; exact hroomK i hi
    have hP := fillPre_of s2 enc rows ders sl hu g (b' + 1) hT2 hi1.named h2 hb156 hk2'.1 hroomK2 hlayK
      (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ ls)
      (L2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ lr)
      (lookup_setVar_same _ _ _) hM2 ⟨0, by lk [s2]; rw [hl1 _ (by decide) List.not_mem_nil]; lk [t5, t4, t3, t2]⟩
      ⟨0, by lk [s2]; rw [hl1 _ (by decide) List.not_mem_nil]; lk [t5, t4, t3]⟩
      ⟨0, by lk [s2]; rw [hl1 _ (by decide) List.not_mem_nil]; lk [t5, t4]⟩
    rcases kwFill_spec s2 g.S g.R _ _ hP with hs | ⟨hn3, hI3, hJ3⟩
    · exact Or.inl (seq_stop _ _ _ (by rw [eO, eI]; exact hs))
    generalize hq3 : evaluateHOLFiniteState s2 kwFill = q3 at hn3 hI3 hJ3
    obtain ⟨q3, u⟩ := q3
    simp only at hn3 hI3 hJ3; subst hn3
    rw [seq_normal _ (eO.trans (eI.trans hq3))]
    have hkwu := kwat_of_fill s2 u enc rows ders sl hu g (b' + 1) hT2 hi1.named h2 hb156 hk2'.1 hlayK hP hI3 hJ3
    obtain ⟨du, cu, gu, tu, fru, _, _, memu, _⟩ := hI3
    have hWn' := kwBase_toNat g (2 ^ (b' + 1) - 1) (by omega) hlayK
    have memR : ∀ c, inR (g.side (b' + 1)) c → u.memory c = s2.memory c := fun c hc => memu c (Or.inl (by
      have h' : c.toNat < g.KH.toNat + 8 * (g.kcap - 2 * 2 ^ (b' + 1)) := hc.2
      rw [hWn']; omega))
    have memO : ∀ c, ¬ inR g c → u.memory c = t.memory c := fun c hc => by
      rw [memu c (by
        by_cases h' : c.toNat < (kwBase g (2 ^ (b' + 1) - 1)).toNat
        · exact Or.inl h'
        · refine Or.inr ?_
          rw [hWn'] at h' ⊢
          have hC : g.C.toNat ≤ c.toNat := by
            have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
            have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
            have lS : g.S.toNat + 8 * 2 ^ b' ≤ g.R.toNat := hT.layS
            omega
          rcases Nat.lt_or_ge c.toNat (g.KH.toNat + 8 * g.kcap) with hlt | hge
          · exact absurd ⟨hC, hlt⟩ hc
          · omega)]
      exact hfr1 c hc
    have Lu : ∀ y, y ∉ kfScr → y ≠ lKw → y ≠ lM → y ≠ lM0 → y ≠ lFp → y ≠ lFv → y ≠ lFj → ∀ v,
        t.locals.lookup y = v → u.locals.lookup y = v := fun y hy a0 h0 a1 a2 a3 a4 v hv => by
      rw [fru y hy]; exact L2 y a0 h0 a1 a2 a3 a4 v hv
    exact vresGW_trans (tailW u enc dW hwd mkI base icap hmk hinj tb rows ders sl hu g (b' + 1) x d K hgeo hcap hci
        (by omega) hbg (vt_frame hT2 memR du) hi1
        ⟨by rw [du]; show s1.memaddrs _; rw [d1]; exact hC16d,
         by rw [memu _ (Or.inl (by
              have lS : g.S.toNat + 8 * 2 ^ b' ≤ g.R.toNat := hT.layS
              have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
              have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
              rw [hWn', BitVec.toNat_add]; simp; omega))]; exact hm1⟩
        (fun i hi => by rw [du]; exact hroomK2 i hi) hlayK hk2'.1 hkwu hrel hder
        (fun k hk => ⟨by rw [du]; show s1.memaddrs _; rw [d1]; exact (hK k hk).1,
          by rw [memO _ (hKout k hk)]; exact (hK k hk).2⟩) hKl hKout h2
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ lK')
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ ll)
        (by rw [fru _ (by decide)]; exact hM2)
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ ls)
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ lr)
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ lc)
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ lcap)
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ ld)
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ ldv)
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ ldv2)
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ lke)
        (Lu _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ lhb)
        (by rw [fru _ (by decide)]; exact lookup_setVar_same _ _ _))
      memO (cu.trans c1) (gu.trans g1) (du.trans d1) (tu.trans ta1)

end

end ConPanqueque.V
