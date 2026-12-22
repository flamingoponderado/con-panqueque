import ConPanqueque.V.InternA
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Growing then interning into an app tier, with packed keys

`internVGA`: `growChk`, then `cka := top − (count << 5)` (`KH`, by `KA`), then `internVA`. Growth
keeps the count, top, rows, derived array and key heap (`GPost`), so `KA` and `KD` survive it.
-/

namespace ConPanqueque.V

def internVGA (E1 : ExpHOL 64) : ProgHOL 64 := .seq growChk (.dec lKa .one kaE (internVA E1))

section
variable {σ : Type}

theorem eval_kaE (s : PanSemStateFiniteExact 64 σ) (g : VGeo) (h : KA s g) (hcap : g.cap < 2 ^ 58) (hc : s.memaddrs g.C)
    (hc8 : s.memaddrs (g.C + 8)) (lc : s.locals.lookup lC0 = some (.val (.word g.C))) :
    @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) kaE =
      some (.val (.word g.KH)) := by
  obtain ⟨n, hn, h1, h2, _⟩ := h
  have l1 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a))
      (.load .one (.op .add [vv lC0, .const 8])) = some (.val (.word (g.KH + BitVec.ofNat 64 (32 * n)))) := by
    rw [eval_load_word s _ _ (eval_add2 s _ _ _ _ (eval_vv s lC0 _ lc) (eval_const s 8)) hc8, h2]
  have l2 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a))
      (.load .one (vv lC0)) = some (.val (.word (BitVec.ofNat 64 n))) := by
    rw [eval_load_word s _ _ (eval_vv s lC0 _ lc) hc, h1]
  unfold kaE
  rw [eval_sub2 s _ _ _ _ l1 (eval_shl s _ _ _ l2 (by decide))]
  congr 3
  rw [show (5 : BitVec 64).toNat = 5 from rfl, shl_ofNat _ _ (by omega),
    show 2 ^ 5 * n = 32 * n by omega, BitVec.add_sub_cancel]

variable {α ι δ : Type} [BEq α] [Hashable α] [DecidableEq α]

/-- `internVG`'s result, and the packed keys kept. -/
def VResGA (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW dR : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (tb : Tbl α ι δ) (g : VGeo) (x : α) (d : δ)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  VResG t enc (khD enc) dW hwd mkI tb g x d r ∧ (Stop r.1 ∨ (KA r.2 g ∧ KD r.2 g ((tierInt tb x d mkI).1.der.toList.map dR)))

theorem vresGA_locals {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {dW dR : δ → BitVec 64 × BitVec 64}
    {hwd : ι → BitVec 64} {mkI : Nat → ι} {tb : Tbl α ι δ} {g : VGeo} {x : α} {d : δ}
    {r1 : Option (PanSemResultExact 64)} {st : PanSemStateFiniteExact 64 σ} (L : HolFiniteMapExact MlS (ValueHOL 64))
    (h : VResGA t enc dW dR hwd mkI tb g x d (r1, st)) : VResGA t enc dW dR hwd mkI tb g x d (r1, { st with locals := L }) :=
  ⟨vresG_locals L h.1, h.2.imp id id⟩

theorem vresGA_stop {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {dW dR : δ → BitVec 64 × BitVec 64}
    {hwd : ι → BitVec 64} {mkI : Nat → ι} {tb : Tbl α ι δ} {g : VGeo} {x : α} {d : δ}
    {r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ} (h : Stop r.1) :
    VResGA t enc dW dR hwd mkI tb g x d r := ⟨Or.inl h, Or.inl h⟩

end

section
variable {σ : Type}

theorem internVGA_spec {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW dR : δ → BitVec 64 × BitVec 64)
    (hz : ∀ d, dW d = (0, 0)) (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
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
    (E1 : ExpHOL 64) (v0 dfv dav : BitVec 64) (ldv : t.locals.lookup lDv = some (.val (.word v0)))
    (ldf : t.locals.lookup (ofString "df") = some (.val (.word dfv)))
    (lda : t.locals.lookup (ofString "da") = some (.val (.word dav)))
    (hE1 : ∀ s : PanSemStateFiniteExact 64 σ, s.locals.lookup (ofString "df") = some (.val (.word dfv)) →
      s.locals.lookup (ofString "da") = some (.val (.word dav)) →
      @evalHOLExact 64 σ _ s.toExact (fun c => Classical.propDecidable (s.memaddrs c)) E1 = some (.val (.word (dR d).1)))
    (ldv2 : t.locals.lookup lDv2 = some (.val (.word (dR d).2)))
    (lke : t.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lhb : t.locals.lookup lHb = some (.val (.word base)))
    (h2 : ∀ y, (enc y).length = 2) (hKA : KA t g) (hKD : KD t g (tb.der.toList.map dR)) :
    VResGA t enc dW dR hwd mkI tb g x d (evaluateHOLFiniteState t (internVGA E1)) := by
  have hdl : (tb.der.toList.map dR).length ≤ g.cap := by
    have := hL.2.2.1.le; have := hL.2.2.1.dlen; rw [← hder] at *; simp at *; omega
  have hgeo' := hgeo
  obtain ⟨hn, hb, h2cap, hlayC, hlayS⟩ := hgeo'
  have hL' := hL
  obtain ⟨hb0, hbb, hT, hinv, hC16d, hC16⟩ := hL'
  unfold internVGA
  have lay : g.R.toNat + 16 * g.cap < 2 ^ 64 := by
    have a1 : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
    have a2 : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
    have a3 : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
    omega
  rcases growChk_spec t g enc rows ders slots hu b' hgeo hcap hL hroom lm ls lr lc lcap with hs | ⟨hn1, hsame | ⟨b2, hlt2, hbg, hG⟩⟩
  · exact vresGA_stop (seq_stop _ _ _ hs)
  · -- no grow
    generalize hq : evaluateHOLFiniteState t growChk = q at hn1 hsame
    obtain ⟨q1, s1⟩ := q
    simp only at hn1 hsame; subst hn1
    rw [seq_normal _ hq]
    obtain ⟨m1, d1, c1, g1, ta1, l1⟩ := hsame
    have hKA1 : KA s1 g := ka_mem hKA lay (fun c _ => by rw [m1])
    have hKD1 : KD s1 g (tb.der.toList.map dR) := kd_mem hKD (fun c _ _ => by rw [m1]) hT.layD hT.layK hdl
    have hT1 : VT s1 enc rows ders slots (g.live b') hu := vt_of_eq hT m1 d1
    obtain ⟨L, eL⟩ := dec_word' s1 lKa kaE g.KH _ (eval_kaE s1 g hKA1 (by omega) hT1.cnt.1 hT1.top.1 (by rw [l1]; exact lc))
    rw [eL]; apply vresGA_locals
    let s2 := setVarHOLFinite lKa (.val (.word g.KH)) s1
    rcases internVA_spec s2 enc dW dR hz hwd mkI base icap hmk hinj tb rows ders slots hu (g.live b') x d K rfl (show b' ≤ 56 by omega)
        hcap hci (vt_of_eq hT m1 d1) hinv hrel hder (fun k hk => by show s1.memaddrs _ ∧ s1.memory _ = _; rw [m1, d1]; exact hK k hk) hKl hKout
        (by lk [s2]; rw [l1]; exact lK') (by lk [s2]; rw [l1]; exact ll) (by lk [s2]; rw [l1]; exact lm) (by lk [s2]; rw [l1]; exact ls)
        (by lk [s2]; rw [l1]; exact lr) (by lk [s2]; rw [l1]; exact lc) (by lk [s2]; rw [l1]; exact lcap) (by lk [s2]; rw [l1]; exact ld)
        E1 v0 dfv dav (by lk [s2]; rw [l1]; exact ldv) (by lk [s2]; rw [l1]; exact ldf) (by lk [s2]; rw [l1]; exact lda) hE1
        (by lk [s2]; rw [l1]; exact ldv2) (by lk [s2]; rw [l1]; exact lke) (by lk [s2]; rw [l1]; exact lhb)
        h2 hKA1 hKD1 (lookup_setVar_same _ _ _) with
      ⟨h | ⟨hr, rows', ders', slots', hu', hT', hi', hrel', hd', e1, e2, e3, e4, e5, e6⟩, hKA'⟩
    · exact vresGA_stop h
    · refine ⟨?_, hKA'⟩
      exact Or.inr ⟨hr, rows', ders', slots', hu', b', ⟨hb0, hbb, hT', hi', by rw [e3]; show s1.memaddrs _; rw [d1]; exact hC16d,
        by rw [e6 hlayC]; show s1.memory _ = _; rw [m1]; exact hC16⟩, hrel', hd', e1.trans c1, e2.trans g1, e3.trans d1,
        e4.trans ta1, fun c hc => by rw [e5 c hc]; show s1.memory _ = _; rw [m1]⟩
  · -- grown to `b2`
    generalize hq : evaluateHOLFiniteState t growChk = q at hn1 hG
    obtain ⟨q1, s1⟩ := q
    simp only at hn1 hG; subst hn1
    rw [seq_normal _ hq]
    obtain ⟨⟨sl, hT1, hi1⟩, hm1, hM1, hl1, d1, c1, g1, ta1, hfr1, hfr2⟩ := hG
    have l1 : ∀ y, y ≠ lM → s1.locals.lookup y = t.locals.lookup y := fun y hy => hl1 y hy List.not_mem_nil
    have hK1 : Words s1 K (enc x) := fun k hk => by
      obtain ⟨a1, a2⟩ := hK k hk
      exact ⟨by rw [d1]; exact a1, by rw [hfr1 _ (hKout k hk)]; exact a2⟩
    have hKA1 : KA s1 g := by
      obtain ⟨n, hn, h1, h2, h3⟩ := hKA
      have hle : rows.length ≤ g.cap := hT.le
      have hnr : n = rows.length := by
        have := hT.cnt.2; rw [h1] at this
        simp only [HolWordLab.word.injEq] at this
        have := congrArg BitVec.toNat this; simp at this; omega
      refine ⟨n, hn, by rw [hfr2 _ (Or.inl rfl)]; exact h1, by rw [hfr2 _ (Or.inr (Or.inl rfl))]; exact h2,
        fun i hi => ?_⟩
      rw [hfr2 _ (Or.inr (Or.inr (Or.inl (by rw [tn _ _ (by omega)]; omega))))]; exact h3 i hi
    have hKD1 : KD s1 g (tb.der.toList.map dR) :=
      kd_mem hKD (fun c h1 _ => hfr2 c (Or.inr (Or.inr (Or.inr h1)))) hT.layD hT.layK hdl
    obtain ⟨L, eL⟩ := dec_word' s1 lKa kaE g.KH _ (eval_kaE s1 g hKA1 (by omega) hT1.cnt.1 hT1.top.1 (by rw [l1 _ (by decide)]; exact lc))
    rw [eL]; apply vresGA_locals
    let s2 := setVarHOLFinite lKa (.val (.word g.KH)) s1
    rcases internVA_spec s2 enc dW dR hz hwd mkI base icap hmk hinj tb rows ders sl hu (g.live b2) x d K rfl
        (show b2 ≤ 56 by omega) hcap hci (vt_of_eq hT1 rfl rfl) hi1 hrel hder hK1 hKl hKout
        (by lk [s2]; rw [l1 _ (by decide)]; exact lK') (by lk [s2]; rw [l1 _ (by decide)]; exact ll) (by lk [s2]; exact hM1)
        (by lk [s2]; rw [l1 _ (by decide)]; exact ls) (by lk [s2]; rw [l1 _ (by decide)]; exact lr)
        (by lk [s2]; rw [l1 _ (by decide)]; exact lc)
        (by lk [s2]; rw [l1 _ (by decide)]; exact lcap) (by lk [s2]; rw [l1 _ (by decide)]; exact ld)
        E1 v0 dfv dav (by lk [s2]; rw [l1 _ (by decide)]; exact ldv) (by lk [s2]; rw [l1 _ (by decide)]; exact ldf)
        (by lk [s2]; rw [l1 _ (by decide)]; exact lda) hE1 (by lk [s2]; rw [l1 _ (by decide)]; exact ldv2)
        (by lk [s2]; rw [l1 _ (by decide)]; exact lke) (by lk [s2]; rw [l1 _ (by decide)]; exact lhb)
        h2 hKA1 hKD1 (lookup_setVar_same _ _ _) with
      ⟨h | ⟨hr, rows', ders', slots', hu', hT', hi', hrel', hd', e1, e2, e3, e4, e5, e6⟩, hKA'⟩
    · exact vresGA_stop h
    · refine ⟨?_, hKA'⟩
      exact Or.inr ⟨hr, rows', ders', slots', hu', b2, ⟨by omega, hbg, hT', hi', by rw [e3]; show s1.memaddrs _; rw [d1]; exact hC16d,
        by rw [e6 hlayC]; exact hm1⟩, hrel', hd', e1.trans c1, e2.trans g1, e3.trans d1, e4.trans ta1,
        fun c hc => by rw [e5 c hc]; exact hfr1 c hc⟩


end

end ConPanqueque.V
