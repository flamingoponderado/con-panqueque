import ConPanqueque.V.Grow
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Two tiers of a generic table

A tier's descriptor holds eight words: `S, R, n-1, C, cap, D, KH + 8·kcap,
base`. `withGeoV g body` loads the one the local `g` points at into the
table locals and runs `body`. `internTwo` is every store's `intern` arm:
with the scratch tier on, the persistent probe (skipped when `csk` is
nonzero: a scratch child), then the scratch tier's intern; with it off, the
persistent tier's intern. `twoTier` is the twin's side.
-/

namespace ConPanqueque.V

def ldwV (g : MlS) (k : Nat) : ExpHOL 64 := .load .one (.op .add [vv g, .const (BitVec.ofNat 64 (8 * k))])

def withGeoV (g : MlS) (body : ProgHOL 64) : ProgHOL 64 :=
  .dec lS .one (ldwV g 0) (.dec lR .one (ldwV g 1) (.dec lM .one (ldwV g 2) (.dec lC0 .one (ldwV g 3)
   (.dec lCap .one (ldwV g 4) (.dec lD .one (ldwV g 5) (.dec lKe .one (ldwV g 6) (.dec lHb .one (ldwV g 7) body)))))))

def descV (g : VGeo) (base : BitVec 64) : List (BitVec 64) :=
  [g.S, g.R, BitVec.ofNat 64 (g.n - 1), g.C, BitVec.ofNat 64 g.cap, g.D, g.KH + BitVec.ofNat 64 (8 * g.kcap), base]

def DescV {σ : Type} (t : PanSemStateFiniteExact 64 σ) (G : BitVec 64) (g : VGeo) (base : BitVec 64) : Prop :=
  ∀ k (hk : k < 8), t.memaddrs (G + BitVec.ofNat 64 (8 * k)) ∧
    t.memory (G + BitVec.ofNat 64 (8 * k)) = .word ((descV g base)[k]'(by simp [descV]; omega))

def geoStateV {σ : Type} (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (base : BitVec 64) : PanSemStateFiniteExact 64 σ :=
  setVarHOLFinite lHb (.val (.word base)) (setVarHOLFinite lKe (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap))))
  (setVarHOLFinite lD (.val (.word g.D)) (setVarHOLFinite lCap (.val (.word (BitVec.ofNat 64 g.cap)))
  (setVarHOLFinite lC0 (.val (.word g.C)) (setVarHOLFinite lM (.val (.word (BitVec.ofNat 64 (g.n - 1))))
  (setVarHOLFinite lR (.val (.word g.R)) (setVarHOLFinite lS (.val (.word g.S)) t)))))))

theorem withGeoV_lift {σ : Type}
    (Q : PanSemStateFiniteExact 64 σ → Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ → Prop)
    (hQ : ∀ s x (v : BitVec 64) r, Q (setVarHOLFinite x (.val (.word v)) s) r →
      Q s (r.1, { r.2 with locals := HolFiniteMapExact.resVarEq r.2.locals (x, s.locals.lookup x) }))
    (t : PanSemStateFiniteExact 64 σ) (gn : MlS) (G : BitVec 64) (g : VGeo) (base : BitVec 64) (body : ProgHOL 64)
    (hg : t.locals.lookup gn = some (.val (.word G)))
    (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe]) (hdesc : DescV t G g base)
    (hb : Q (geoStateV t g base) (evaluateHOLFiniteState (geoStateV t g base) body)) :
    Q t (evaluateHOLFiniteState t (withGeoV gn body)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hgn
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hgn
  have ev : ∀ (s : PanSemStateFiniteExact 64 σ) (k : Nat) (hk : k < 8), s.locals.lookup gn = some (.val (.word G)) →
      s.memory = t.memory → s.memaddrs = t.memaddrs →
      @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (ldwV gn k) =
        some (.val (.word ((descV g base)[k]'(by simp [descV]; omega)))) := by
    intro s k hk h1 h2 h3
    rw [ldwV, eval_load_word s _ _ (eval_add2 s _ _ _ _ (eval_vv s gn _ h1) (eval_const s _))
      (by rw [h3]; exact (hdesc k hk).1), h2, (hdesc k hk).2]
  unfold withGeoV
  rw [dec_word_eq t lS _ g.S _ (by rw [ev t 0 (by decide) hg rfl rfl]; rfl)]; apply hQ
  let t1 := setVarHOLFinite lS (.val (.word g.S)) t
  rw [dec_word_eq t1 lR _ g.R _ (by rw [ev t1 1 (by decide) (by lk [t1]; exact hg) rfl rfl]; rfl)]; apply hQ
  let t2 := setVarHOLFinite lR (.val (.word g.R)) t1
  rw [dec_word_eq t2 lM _ (BitVec.ofNat 64 (g.n - 1)) _ (by rw [ev t2 2 (by decide) (by lk [t2, t1]; exact hg) rfl rfl]; rfl)]
  apply hQ
  let t3 := setVarHOLFinite lM (.val (.word (BitVec.ofNat 64 (g.n - 1)))) t2
  rw [dec_word_eq t3 lC0 _ g.C _ (by rw [ev t3 3 (by decide) (by lk [t3, t2, t1]; exact hg) rfl rfl]; rfl)]; apply hQ
  let t4 := setVarHOLFinite lC0 (.val (.word g.C)) t3
  rw [dec_word_eq t4 lCap _ (BitVec.ofNat 64 g.cap) _
    (by rw [ev t4 4 (by decide) (by lk [t4, t3, t2, t1]; exact hg) rfl rfl]; rfl)]; apply hQ
  let t5 := setVarHOLFinite lCap (.val (.word (BitVec.ofNat 64 g.cap))) t4
  rw [dec_word_eq t5 lD _ g.D _ (by rw [ev t5 5 (by decide) (by lk [t5, t4, t3, t2, t1]; exact hg) rfl rfl]; rfl)]
  apply hQ
  let t6 := setVarHOLFinite lD (.val (.word g.D)) t5
  rw [dec_word_eq t6 lKe _ (g.KH + BitVec.ofNat 64 (8 * g.kcap)) _
    (by rw [ev t6 6 (by decide) (by lk [t6, t5, t4, t3, t2, t1]; exact hg) rfl rfl]; rfl)]; apply hQ
  let t7 := setVarHOLFinite lKe (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))) t6
  rw [dec_word_eq t7 lHb _ base _ (by rw [ev t7 7 (by decide) (by lk [t7, t6, t5, t4, t3, t2, t1]; exact hg) rfl rfl]; rfl)]
  apply hQ
  exact hb

/-- A store tier's loader: as `withGeoV`, but the mask is the live one, read from the table's word at
`C + 16` (the descriptor's word 3 is `C`). -/
def withGeoS (g : MlS) (body : ProgHOL 64) : ProgHOL 64 :=
  .dec lS .one (ldwV g 0) (.dec lR .one (ldwV g 1)
   (.dec lM .one (.load .one (.op .add [ldwV g 3, .const 16])) (.dec lC0 .one (ldwV g 3)
   (.dec lCap .one (ldwV g 4) (.dec lD .one (ldwV g 5) (.dec lKe .one (ldwV g 6) (.dec lHb .one (ldwV g 7) body)))))))

def geoStateS {σ : Type} (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (M base : BitVec 64) :
    PanSemStateFiniteExact 64 σ :=
  setVarHOLFinite lHb (.val (.word base)) (setVarHOLFinite lKe (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap))))
  (setVarHOLFinite lD (.val (.word g.D)) (setVarHOLFinite lCap (.val (.word (BitVec.ofNat 64 g.cap)))
  (setVarHOLFinite lC0 (.val (.word g.C)) (setVarHOLFinite lM (.val (.word M))
  (setVarHOLFinite lR (.val (.word g.R)) (setVarHOLFinite lS (.val (.word g.S)) t)))))))

theorem withGeoS_lift {σ : Type}
    (Q : PanSemStateFiniteExact 64 σ → Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ → Prop)
    (hQ : ∀ s x (v : BitVec 64) r, Q (setVarHOLFinite x (.val (.word v)) s) r →
      Q s (r.1, { r.2 with locals := HolFiniteMapExact.resVarEq r.2.locals (x, s.locals.lookup x) }))
    (t : PanSemStateFiniteExact 64 σ) (gn : MlS) (G : BitVec 64) (g : VGeo) (M base : BitVec 64) (body : ProgHOL 64)
    (hg : t.locals.lookup gn = some (.val (.word G)))
    (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe]) (hdesc : DescV t G g base)
    (hM : t.memaddrs (g.C + 16) ∧ t.memory (g.C + 16) = .word M)
    (hb : Q (geoStateS t g M base) (evaluateHOLFiniteState (geoStateS t g M base) body)) :
    Q t (evaluateHOLFiniteState t (withGeoS gn body)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hgn
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hgn
  have ev : ∀ (s : PanSemStateFiniteExact 64 σ) (k : Nat) (hk : k < 8), s.locals.lookup gn = some (.val (.word G)) →
      s.memory = t.memory → s.memaddrs = t.memaddrs →
      @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (ldwV gn k) =
        some (.val (.word ((descV g base)[k]'(by simp [descV]; omega)))) := by
    intro s k hk h1 h2 h3
    rw [ldwV, eval_load_word s _ _ (eval_add2 s _ _ _ _ (eval_vv s gn _ h1) (eval_const s _))
      (by rw [h3]; exact (hdesc k hk).1), h2, (hdesc k hk).2]
  unfold withGeoS
  rw [dec_word_eq t lS _ g.S _ (by rw [ev t 0 (by decide) hg rfl rfl]; rfl)]; apply hQ
  let t1 := setVarHOLFinite lS (.val (.word g.S)) t
  rw [dec_word_eq t1 lR _ g.R _ (by rw [ev t1 1 (by decide) (by lk [t1]; exact hg) rfl rfl]; rfl)]; apply hQ
  let t2 := setVarHOLFinite lR (.val (.word g.R)) t1
  have eC : @evalHOLExact 64 σ _ t2.toExact (fun a => Classical.propDecidable (t2.memaddrs a)) (ldwV gn 3) =
      some (.val (.word g.C)) := by rw [ev t2 3 (by decide) (by lk [t2, t1]; exact hg) rfl rfl]; rfl
  rw [dec_word_eq t2 lM _ M _ (by
    rw [eval_load_word t2 _ _ (eval_add2 t2 _ _ _ _ eC (eval_const t2 16)) hM.1]
    show some (ValueHOL.val (t.memory _)) = _; rw [hM.2])]
  apply hQ
  let t3 := setVarHOLFinite lM (.val (.word M)) t2
  rw [dec_word_eq t3 lC0 _ g.C _ (by rw [ev t3 3 (by decide) (by lk [t3, t2, t1]; exact hg) rfl rfl]; rfl)]; apply hQ
  let t4 := setVarHOLFinite lC0 (.val (.word g.C)) t3
  rw [dec_word_eq t4 lCap _ (BitVec.ofNat 64 g.cap) _
    (by rw [ev t4 4 (by decide) (by lk [t4, t3, t2, t1]; exact hg) rfl rfl]; rfl)]; apply hQ
  let t5 := setVarHOLFinite lCap (.val (.word (BitVec.ofNat 64 g.cap))) t4
  rw [dec_word_eq t5 lD _ g.D _ (by rw [ev t5 5 (by decide) (by lk [t5, t4, t3, t2, t1]; exact hg) rfl rfl]; rfl)]
  apply hQ
  let t6 := setVarHOLFinite lD (.val (.word g.D)) t5
  rw [dec_word_eq t6 lKe _ (g.KH + BitVec.ofNat 64 (8 * g.kcap)) _
    (by rw [ev t6 6 (by decide) (by lk [t6, t5, t4, t3, t2, t1]; exact hg) rfl rfl]; rfl)]; apply hQ
  let t7 := setVarHOLFinite lKe (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))) t6
  rw [dec_word_eq t7 lHb _ base _ (by rw [ev t7 7 (by decide) (by lk [t7, t6, t5, t4, t3, t2, t1]; exact hg) rfl rfl]; rfl)]
  apply hQ
  exact hb

def lPg := ofString "pgeo"
def lSg := ofString "sgeo"
def lOn := ofString "son"
def lSk := ofString "csk"

def internTwoEH (hm : Bool) (E1 : Option (ExpHOL 64)) : ProgHOL 64 :=
  .ite (vv lOn)
    (.seq (.ite (vv lSk) .skip (withGeoS lPg (probeVH hm))) (withGeoS lSg (internVGEH hm E1)))
    (withGeoS lPg (internVGEH hm E1))

def internTwoE (E1 : Option (ExpHOL 64)) : ProgHOL 64 := internTwoEH false E1

def internTwo : ProgHOL 64 := internTwoE none

/-- The twin's two-tier intern at one constructor's tables. -/
def twoTier {α ι δ : Type} [BEq α] [Hashable α] (P Sc : Tbl α ι δ) (on sk : Bool) (x : α) (d : δ)
    (mkP mkS : Nat → ι) : Tbl α ι δ × Tbl α ι δ × ι :=
  match (if on && sk then none else P.find? x) with
  | some h => (P, Sc, h)
  | none =>
    if on then (P, (tierInt Sc x d mkS).1, (tierInt Sc x d mkS).2)
    else ((tierInt P x d mkP).1, Sc, (tierInt P x d mkP).2)

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

/-- One tier's table represented, with the twin's table and handles `mkI`: at some live size `2^b'`
(`g.b0 ≤ b' ≤ g.b`, the mask word at `C + 16`), inside a band of `g.n` slots. -/
structure TierRepV (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64) (g : VGeo)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (mkI : Nat → ι)
    (kh : α → BitVec 64 := khD enc) : Prop where
  live : ∃ b', LiveT t enc g rows ders slots hu b' kh
  geo : GeoOK g
  sroom : ∀ j, j < g.n → t.memaddrs (g.S + BitVec.ofNat 64 (8 * j))
  rel : TblRel tb rows mkI
  der : tb.der.toList.map dW = ders

omit [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] in
theorem vt_frame {t t' : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat} (h : VT t enc rows ders slots g hu kh)
    (hm : ∀ c, inR g c → t'.memory c = t.memory c) (hd : t'.memaddrs = t.memaddrs) :
    VT t' enc rows ders slots g hu kh := by
  have lK := h.layK; have lD := h.layD; have lR := h.layR; have lS := h.layS; have lC := h.layC; have hule := h.hu_le
  have hle := h.le
  refine ⟨fun j hj => ?_, fun i hi => ?_, h.short, ⟨by rw [hd]; exact h.cnt.1, by rw [hm _ ⟨Nat.le_refl _, by omega⟩]; exact h.cnt.2⟩,
    ⟨by rw [hd]; exact h.top.1, by rw [hm _ ⟨by rw [tn8 _ (by omega)]; omega, by rw [tn8 _ (by omega)]; omega⟩]; exact h.top.2⟩,
    h.hu_le, h.dlen, fun i hi => ?_, h.le, fun i hi => by rw [hd]; exact h.room i hi,
    fun k hk => by rw [hd]; exact h.hroom k hk, lC, lS, lR, lD, lK⟩
  · obtain ⟨v, a1, a2, a3, a4⟩ := h.slot j hj
    have e := tn g.S (8 * j) (by omega)
    exact ⟨v, a1, a2, by rw [hd]; exact a3, by rw [hm _ ⟨by omega, by omega⟩]; exact a4⟩
  · obtain ⟨P, a1, a2, a3, a4, a5, a6, a7⟩ := h.row i hi
    have e := tn g.R (16 * i) (by omega)
    have e8 : (g.R + BitVec.ofNat 64 (16 * i) + 8).toNat = g.R.toNat + 16 * i + 8 := by rw [tn8 _ (by omega), e]
    refine ⟨P, by rw [hd]; exact a1, by rw [hd]; exact a2, by rw [hm _ ⟨by omega, by omega⟩]; exact a3,
      by rw [hm _ ⟨by omega, by omega⟩]; exact a4, fun k hk => ⟨by rw [hd]; exact (a5 k hk).1, ?_⟩, a6, a7⟩
    have ek := tn P (8 * k) (by omega)
    rw [hm _ ⟨by omega, by omega⟩]; exact (a5 k hk).2
  · obtain ⟨a1, a2, a3, a4⟩ := h.der i hi
    have e := tn g.D (16 * i) (by omega)
    have e8 : (g.D + BitVec.ofNat 64 (16 * i) + 8).toNat = g.D.toNat + 16 * i + 8 := by rw [tn8 _ (by omega), e]
    exact ⟨by rw [hd]; exact a1, by rw [hd]; exact a2, by rw [hm _ ⟨by omega, by omega⟩]; exact a3,
      by rw [hm _ ⟨by omega, by omega⟩]; exact a4⟩

/-- What `internTwo` guarantees: a stop, or `twoTier`'s handle with both tiers' new tables represented and
memory outside the two regions unchanged. -/
def TRes (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (kh : α → BitVec 64) (dW : δ → BitVec 64 × BitVec 64) (hwd : ι → BitVec 64)
    (mkP mkS : Nat → ι) (P Sc : Tbl α ι δ) (gp gs : VGeo) (on sk : Bool) (x : α) (d : δ)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  Stop r.1 ∨
    (r.1 = some (.returned (.val (.word (hwd (twoTier P Sc on sk x d mkP mkS).2.2)))) ∧
      (∃ rows ders slots hu, TierRepV r.2 enc dW gp (twoTier P Sc on sk x d mkP mkS).1 rows ders slots hu mkP kh) ∧
      (∃ rows ders slots hu, TierRepV r.2 enc dW gs (twoTier P Sc on sk x d mkP mkS).2.1 rows ders slots hu mkS kh) ∧
      r.2.code = t.code ∧ r.2.globals = t.globals ∧ r.2.memaddrs = t.memaddrs ∧ r.2.topAddr = t.topAddr ∧
      ∀ c, ¬ inR gp c → ¬ inR gs c → r.2.memory c = t.memory c)

end

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

/-- The inputs every run needs, in a state `u`. -/
structure Inputs (u : PanSemStateFiniteExact 64 σ) (K : BitVec 64) (L : Nat) (dd : BitVec 64 × BitVec 64) : Prop where
  k : u.locals.lookup lK = some (.val (.word K))
  l : u.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 L)))
  dv : u.locals.lookup lDv = some (.val (.word dd.1))
  dv2 : u.locals.lookup lDv2 = some (.val (.word dd.2))

/-- `Inputs` with the first derived word given by `PreOK E1` (a lazily derived node). -/
structure InputsE (E1 : Option (ExpHOL 64)) (u : PanSemStateFiniteExact 64 σ) (K : BitVec 64) (L : Nat)
    (dd : BitVec 64 × BitVec 64) : Prop where
  k : u.locals.lookup lK = some (.val (.word K))
  l : u.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 L)))
  pre : PreOK E1 u dd.1
  dv2 : u.locals.lookup lDv2 = some (.val (.word dd.2))

omit [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] in
theorem InputsE.inputs {E1 : Option (ExpHOL 64)} {u : PanSemStateFiniteExact 64 σ} {K : BitVec 64} {L : Nat}
    {dd : BitVec 64 × BitVec 64} (h : InputsE E1 u K L dd) : ∃ v0, Inputs u K L (v0, dd.2) := by
  cases E1 with
  | none => exact ⟨dd.1, h.k, h.l, h.pre, h.dv2⟩
  | some _ => obtain ⟨⟨v0, h0⟩, -⟩ := h.pre; exact ⟨v0, h.k, h.l, h0, h.dv2⟩

omit [BEq α] [LawfulBEq α] [Hashable α] in
theorem liveT_of_eq {t t' : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {g : VGeo} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu b' : Nat} (h : LiveT t enc g rows ders slots hu b' kh)
    (hm : t'.memory = t.memory) (hd : t'.memaddrs = t.memaddrs) : LiveT t' enc g rows ders slots hu b' kh := by
  obtain ⟨a1, a2, hT, hi, a5, a6⟩ := h
  exact ⟨a1, a2, vt_of_eq hT hm hd, hi, by rw [hd]; exact a5, by rw [hm]; exact a6⟩

omit [LawfulBEq α] in
/-- A key at a tier's heap top (the word at `C + 8`), with room for its words: the in-place case of `KOut`. -/
theorem VKeyIn.top_of_rep {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {dW : δ → BitVec 64 × BitVec 64}
    {g : VGeo} {tb : Tbl α ι δ} {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat}
    {mkI : Nat → ι} (h : TierRepV t enc dW g tb rows ders slots hu mkI kh) {K : BitVec 64} {L : Nat}
    (hm : t.memory (g.C + 8) = .word K) (hfit : K.toNat + 8 * L ≤ g.KH.toNat + 8 * g.kcap) :
    K = g.KH + BitVec.ofNat 64 (8 * hu) ∧ hu + L ≤ g.kcap := by
  obtain ⟨b', hL⟩ := h.live
  have hT := hL.2.2.1
  have e := hT.top.2
  rw [hm] at e
  have hK : K = g.KH + BitVec.ofNat 64 (8 * hu) := by injection e
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have hule : hu ≤ g.kcap := hT.hu_le
  refine ⟨hK, ?_⟩
  rw [hK, tn _ _ (by omega)] at hfit; omega

theorem tierVE_runH (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (d : δ) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI kh) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : KOut g hu K (enc x).length)
    (E1 : Option (ExpHOL 64)) (hin : InputsE E1 u K (enc x).length (dW d)) (hm : Bool) (lhx : HxOK hm u (enc x) (kh x)) :
    VResG u enc kh dW hwd mkI tb g x d (evaluateHOLFiniteState u (withGeoS gn (internVGEH hm E1))) := by
  obtain ⟨b', hL⟩ := hR.live
  have hL' := hL
  obtain ⟨-, -, -, -, hC1, hC2⟩ := hL'
  exact withGeoS_lift (fun s r => VResG s enc kh dW hwd mkI tb g x d r) (fun _ _ _ _ h => vresG_locals _ h) u gn G g
    (BitVec.ofNat 64 (2 ^ b' - 1)) base (internVGEH hm E1) hg hgn hdesc ⟨hC1, hC2⟩
    (internVGEH_spec (geoStateS u g (BitVec.ofNat 64 (2 ^ b' - 1)) base) enc dW hwd mkI base icap hmk hinj tb rows ders slots hu g b' x d K hR.geo hcap hci
      (liveT_of_eq hL rfl rfl) hR.sroom hR.rel hR.der hK hKl hKout
      (by lk [geoStateS]; exact hin.k) (by lk [geoStateS]; exact hin.l) (by lk [geoStateS]) (by lk [geoStateS])
      (by lk [geoStateS]) (by lk [geoStateS]) (by lk [geoStateS]) (by lk [geoStateS])
      E1 (preOK_congr hin.pre (fun y hy => by rcases hy with rfl | rfl | rfl <;> lk [geoStateS])) (by lk [geoStateS]; exact hin.dv2) (by lk [geoStateS]) (by lk [geoStateS])
      hm (hxOK_congr lhx (by lk [geoStateS])))

theorem tierVE_run (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (d : δ) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI (khD enc)) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (E1 : Option (ExpHOL 64)) (hin : InputsE E1 u K (enc x).length (dW d)) :
    VResG u enc (khD enc) dW hwd mkI tb g x d (evaluateHOLFiniteState u (withGeoS gn (internVGE E1))) :=
  tierVE_runH u enc dW hwd mkI base icap hmk hinj tb rows ders slots hu g x d K G gn hcap hci hR hdesc hg hgn hK hKl (Or.inl hKout) E1 hin false (hxOK_none u _)

theorem tierV_run (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (d : δ) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI (khD enc)) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (hin : Inputs u K (enc x).length (dW d)) :
    VResG u enc (khD enc) dW hwd mkI tb g x d (evaluateHOLFiniteState u (withGeoS gn internVG)) :=
  tierVE_run u enc dW hwd mkI base icap hmk hinj tb rows ders slots hu g x d K G gn hcap hci hR hdesc hg hgn hK hKl hKout
    none ⟨hin.k, hin.l, hin.dv, hin.dv2⟩

theorem probeV_runH (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI kh) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (hKl : (enc x).length < 2 ^ 61) (hin : Inputs u K (enc x).length dv) (hm : Bool) (lhx : HxOK hm u (enc x) (kh x)) :
    PResV [] u hwd tb x (evaluateHOLFiniteState u (withGeoS gn (probeVH hm))) := by
  obtain ⟨b', hb0, hbb, hT, hinv, hC1, hC2⟩ := hR.live
  have hb : g.b ≤ 56 := hR.geo.2.1
  exact withGeoS_lift (fun s r => PResV [] s hwd tb x r)
    (fun _ y _ _ h => presV_dec (presV_mono (B := [y]) (fun _ h => absurd h (List.not_mem_nil)) h)) u gn G g
    (BitVec.ofNat 64 (2 ^ b' - 1)) base (probeVH hm) hg hgn hdesc ⟨hC1, hC2⟩
    (probeVH_spec (geoStateS u g (BitVec.ofNat 64 (2 ^ b' - 1)) base) enc hwd mkI base icap hmk hinj tb rows ders slots hu (g.live b') x K rfl (show b' ≤ 56 by omega)
      hcap hci (vt_of_eq hT rfl rfl) hinv hR.rel hK hKl
      (by lk [geoStateS]; exact hin.k) (by lk [geoStateS]; exact hin.l) (by lk [geoStateS]) (by lk [geoStateS])
      (by lk [geoStateS]) (by lk [geoStateS]) hm (hxOK_congr lhx (by lk [geoStateS])))

theorem probeV_run (u : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkI : Nat → ι) (base : BitVec 64) (icap : Nat)
    (hmk : ∀ i, i < icap → hwd (mkI i) = base + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (g : VGeo)
    (x : α) (K G : BitVec 64) (gn : MlS)
    (hcap : g.cap < 2 ^ 30) (hci : g.cap ≤ icap)
    (hR : TierRepV u enc dW g tb rows ders slots hu mkI (khD enc)) (hdesc : DescV u G g base)
    (hg : u.locals.lookup gn = some (.val (.word G))) (hgn : gn ∉ [lS, lR, lM, lC0, lCap, lD, lKe])
    (hK : Words u K (enc x)) (hKl : (enc x).length < 2 ^ 61) (hin : Inputs u K (enc x).length dv) :
    PResV [] u hwd tb x (evaluateHOLFiniteState u (withGeoS gn probeV)) :=
  probeV_runH u enc dW hwd mkI base icap hmk hinj tb rows ders slots hu g x K G gn hcap hci hR hdesc hg hgn hK hKl hin false (hxOK_none u _)

omit [LawfulBEq α] in
/-- A table after `internVG`: the representation at the new live size. -/
theorem tierRepV_of_vresG {t u : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64}
    {dW : δ → BitVec 64 × BitVec 64} {g : VGeo} {tb tb' : Tbl α ι δ} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat} {mkI : Nat → ι}
    (hR : TierRepV t enc dW g tb rows ders slots hu mkI kh) {rows' : List α} {ders' : List (BitVec 64 × BitVec 64)}
    {slots' : List Nat} {hu' b'' : Nat} (hL : LiveT u enc g rows' ders' slots' hu' b'' kh) (hrel : TblRel tb' rows' mkI)
    (hder : tb'.der.toList.map dW = ders') (hd : u.memaddrs = t.memaddrs) :
    TierRepV u enc dW g tb' rows' ders' slots' hu' mkI kh :=
  ⟨⟨b'', hL⟩, hR.geo, fun j hj => by rw [hd]; exact hR.sroom j hj, hrel, hder⟩

omit [LawfulBEq α] in
theorem tierRepV_frame {t t' : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {dW : δ → BitVec 64 × BitVec 64}
    {g : VGeo} {tb : Tbl α ι δ} {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat}
    {mkI : Nat → ι} (h : TierRepV t enc dW g tb rows ders slots hu mkI kh)
    (hm : ∀ c, inR g c → t'.memory c = t.memory c) (hd : t'.memaddrs = t.memaddrs) :
    TierRepV t' enc dW g tb rows ders slots hu mkI kh := by
  obtain ⟨b', hb0, hbb, hT, hi, hC1, hC2⟩ := h.live
  have lC : g.C.toNat + 16 ≤ g.S.toNat := hT.layC
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have lS : g.S.toNat + 8 * g.n ≤ g.R.toNat := h.geo.2.2.2.2
  have hnp : 0 < g.n := by rw [h.geo.1]; exact Nat.two_pow_pos _
  have e16 : (g.C + 16).toNat = g.C.toNat + 16 := tn16 _ (by omega)
  exact ⟨⟨b', hb0, hbb, vt_frame hT hm hd, hi, by rw [hd]; exact hC1,
    by rw [hm _ ⟨by rw [e16]; omega, by rw [e16]; omega⟩]; exact hC2⟩, h.geo,
    fun j hj => by rw [hd]; exact h.sroom j hj, h.rel, h.der⟩

omit [LawfulBEq α] in
theorem TierRepV.le {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {dW : δ → BitVec 64 × BitVec 64}
    {g : VGeo} {tb : Tbl α ι δ} {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat}
    {mkI : Nat → ι} (h : TierRepV t enc dW g tb rows ders slots hu mkI kh) : rows.length ≤ g.cap := by
  obtain ⟨b', -, -, hT, -⟩ := h.live; exact hT.le

omit [LawfulBEq α] in
/-- The live table's memory at some live size (what a reader of rows and derived words needs). -/
theorem TierRepV.vtL {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {dW : δ → BitVec 64 × BitVec 64}
    {g : VGeo} {tb : Tbl α ι δ} {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat}
    {mkI : Nat → ι} (h : TierRepV t enc dW g tb rows ders slots hu mkI kh) :
    ∃ b', VT t enc rows ders slots (g.live b') hu kh := by
  obtain ⟨b', -, -, hT, -⟩ := h.live; exact ⟨b', hT⟩

omit [LawfulBEq α] [DecidableEq α] in
theorem twoTier_off (P Sc : Tbl α ι δ) (sk : Bool) (x : α) (d : δ) (mkP mkS : Nat → ι) :
    twoTier P Sc false sk x d mkP mkS = ((tierInt P x d mkP).1, Sc, (tierInt P x d mkP).2) := by
  simp only [twoTier, Bool.false_and, Bool.false_eq_true, ite_false, tierInt]
  cases P.find? x <;> rfl

omit [LawfulBEq α] [DecidableEq α] in
theorem twoTier_sk (P Sc : Tbl α ι δ) (x : α) (d : δ) (mkP mkS : Nat → ι) :
    twoTier P Sc true true x d mkP mkS = (P, (tierInt Sc x d mkS).1, (tierInt Sc x d mkS).2) := by
  simp [twoTier]

omit [LawfulBEq α] [DecidableEq α] in
theorem twoTier_hit (P Sc : Tbl α ι δ) (x : α) (d : δ) (mkP mkS : Nat → ι) (h : ι) (hf : P.find? x = some h) :
    twoTier P Sc true false x d mkP mkS = (P, Sc, h) := by
  simp [twoTier, hf]

omit [LawfulBEq α] [DecidableEq α] in
theorem twoTier_miss (P Sc : Tbl α ι δ) (x : α) (d : δ) (mkP mkS : Nat → ι) (hf : P.find? x = none) :
    twoTier P Sc true false x d mkP mkS = (P, (tierInt Sc x d mkS).1, (tierInt Sc x d mkS).2) := by
  simp [twoTier, hf]

theorem internTwoEH_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (bp bs : BitVec 64) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = bp + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = bs + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (P Sc : Tbl α ι δ) (gp gs : VGeo)
    (rp : List α) (dp : List (BitVec 64 × BitVec 64)) (sp : List Nat) (hup : Nat)
    (rs : List α) (ds : List (BitVec 64 × BitVec 64)) (ss : List Nat) (hus : Nat)
    (on sk : Bool) (x : α) (d : δ) (K Gp Gs : BitVec 64)
    (_hnp : gp.n = 2 ^ gp.b) (_hbp : gp.b ≤ 56) (hcp : gp.cap < 2 ^ 30) (hcip : gp.cap ≤ icap)
    (_hns : gs.n = 2 ^ gs.b) (_hbs : gs.b ≤ 56) (hcs : gs.cap < 2 ^ 30) (hcis : gs.cap ≤ icap)
    (hP : TierRepV t enc dW gp P rp dp sp hup mkP kh) (hS : TierRepV t enc dW gs Sc rs ds ss hus mkS kh)
    (hdp : DescV t Gp gp bp) (hds : DescV t Gs gs bs) (hdis : ∀ c, inR gp c → ¬ inR gs c)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : (∀ i, i < (enc x).length → ¬ inR gp (K + BitVec.ofNat 64 (8 * i)) ∧ ¬ inR gs (K + BitVec.ofNat 64 (8 * i))) ∨
      (on = false ∧ K = gp.KH + BitVec.ofNat 64 (8 * hup) ∧ hup + (enc x).length ≤ gp.kcap) ∨
      (on = true ∧ K = gs.KH + BitVec.ofNat 64 (8 * hus) ∧ hus + (enc x).length ≤ gs.kcap))
    (E1 : Option (ExpHOL 64)) (hin : InputsE E1 t K (enc x).length (dW d))
    (hpg : t.locals.lookup lPg = some (.val (.word Gp))) (hsg : t.locals.lookup lSg = some (.val (.word Gs)))
    (hon : t.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : t.locals.lookup lSk = some (.val (.word (if sk then 1 else 0)))) (hm : Bool) (lhx : HxOK hm t (enc x) (kh x)) :
    TRes t enc kh dW hwd mkP mkS P Sc gp gs on sk x d (evaluateHOLFiniteState t (internTwoEH hm E1)) := by
  have hpgn : lPg ∉ [lS, lR, lM, lC0, lCap, lD, lKe] := by decide
  have hsgn : lSg ∉ [lS, lR, lM, lC0, lCap, lD, lKe] := by decide
  unfold internTwoEH; rw [ite_word t _ _ _ _ (eval_vv t lOn _ hon)]
  cases on
  · -- scratch tier off
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    unfold TRes; rw [twoTier_off]
    rcases tierVE_runH t enc dW hwd mkP bp icap hmkP hinj P rp dp sp hup gp x d K Gp lPg hcp hcip hP hdp hpg hpgn
        hK hKl (hKout.elim (fun h => Or.inl fun i hi => (h i hi).1)
          (fun h => h.elim (fun h => Or.inr h.2) (fun h => absurd h.1 (by decide)))) E1 hin hm lhx with
      h | ⟨hr, rows', ders', slots', hu', b'', hL', hrel', hd', c1, c2, c3, c4, c5⟩
    · exact Or.inl h
    · exact Or.inr ⟨hr, ⟨rows', ders', slots', hu', tierRepV_of_vresG hP hL' hrel' hd' c3⟩,
        ⟨rs, ds, ss, hus, tierRepV_frame hS (fun c hc => c5 c (fun hp => hdis c hp hc)) c3⟩, c1, c2, c3, c4,
        fun c hc _ => c5 c hc⟩
  · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    -- the scratch tier's intern from a state that agrees with `t`
    have scr : ∀ (sk' : Bool) (u : PanSemStateFiniteExact 64 σ), u.memory = t.memory → u.memaddrs = t.memaddrs →
        u.code = t.code → u.globals = t.globals → u.topAddr = t.topAddr →
        (∀ y, u.locals.lookup y = t.locals.lookup y) →
        twoTier P Sc true sk' x d mkP mkS = (P, (tierInt Sc x d mkS).1, (tierInt Sc x d mkS).2) →
        TRes t enc kh dW hwd mkP mkS P Sc gp gs true sk' x d
          (evaluateHOLFiniteState u (withGeoS lSg (internVGEH hm E1))) := by
      intro sk' u m dd c g ta hl hA
      have hSu : TierRepV u enc dW gs Sc rs ds ss hus mkS kh := tierRepV_frame hS (fun b _ => by rw [m]) dd
      have hPu : TierRepV u enc dW gp P rp dp sp hup mkP kh := tierRepV_frame hP (fun b _ => by rw [m]) dd
      rcases tierVE_runH u enc dW hwd mkS bs icap hmkS hinj Sc rs ds ss hus gs x d K Gs lSg hcs hcis hSu
          (fun k hk => by rw [m, dd]; exact hds k hk) (by rw [hl]; exact hsg) hsgn
          (fun k hk => by rw [m, dd]; exact hK k hk) hKl (hKout.elim (fun h => Or.inl fun i hi => (h i hi).2)
            (fun h => h.elim (fun h => absurd h.1 (by decide)) (fun h => Or.inr h.2)))
          E1 ⟨by rw [hl]; exact hin.k, by rw [hl]; exact hin.l, preOK_congr hin.pre (fun y _ => hl y), by rw [hl]; exact hin.dv2⟩
          hm (hxOK_congr lhx (hl lHx)) with
        h | ⟨hr, rows', ders', slots', hu', b'', hL', hrel', hd', c1, c2, c3, c4, c5⟩
      · exact Or.inl h
      · unfold TRes; rw [hA]
        exact Or.inr ⟨hr, ⟨rp, dp, sp, hup, tierRepV_frame hPu (fun b hb => c5 b (hdis b hb)) c3⟩,
          ⟨rows', ders', slots', hu', tierRepV_of_vresG hSu hL' hrel' hd' c3⟩, by rw [c1, c], by rw [c2, g], by rw [c3, dd],
          by rw [c4, ta], fun b _ hb => by rw [c5 b hb, m]⟩
    have eite := ite_word t (vv lSk) .skip (withGeoS lPg (probeVH hm)) _ (eval_vv t lSk _ hsk)
    cases sk
    · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at eite
      rcases probeV_runH t enc dW hwd mkP bp icap hmkP hinj P rp dp sp hup gp x K Gp lPg hcp hcip hP hdp hpg hpgn
          hK hKl hin.inputs.choose_spec hm lhx with hs | ⟨m1, d1, c1, g1, ta1, hit | ⟨hf, hr, hfr⟩⟩
      · exact Or.inl (seq_stop _ _ _ (by rw [eite]; exact hs))
      · obtain ⟨h, hf, hr⟩ := hit
        rw [seq_abort _ _ _ _ (by rw [eite]; exact hr), eite]
        unfold TRes; rw [twoTier_hit P Sc x d mkP mkS h hf]
        exact Or.inr ⟨hr, ⟨rp, dp, sp, hup, tierRepV_frame hP (fun b _ => by rw [m1]) d1⟩,
          ⟨rs, ds, ss, hus, tierRepV_frame hS (fun b _ => by rw [m1]) d1⟩, c1, g1, d1, ta1, fun b _ _ => by rw [m1]⟩
      · generalize hq : evaluateHOLFiniteState t (withGeoS lPg (probeVH hm)) = q at hr hfr m1 d1 c1 g1 ta1 eite
        obtain ⟨q1, u⟩ := q
        simp only at hr; subst hr
        rw [seq_normal _ eite]
        exact scr false u m1 d1 c1 g1 ta1 (fun y => hfr y (by simp)) (twoTier_miss P Sc x d mkP mkS hf)
    · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true] at eite
      rw [seq_normal _ (eite.trans (skip_evalV t))]
      exact scr true t rfl rfl rfl rfl rfl (fun _ => rfl) (twoTier_sk P Sc x d mkP mkS)


theorem internTwoE_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (bp bs : BitVec 64) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = bp + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = bs + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (P Sc : Tbl α ι δ) (gp gs : VGeo)
    (rp : List α) (dp : List (BitVec 64 × BitVec 64)) (sp : List Nat) (hup : Nat)
    (rs : List α) (ds : List (BitVec 64 × BitVec 64)) (ss : List Nat) (hus : Nat)
    (on sk : Bool) (x : α) (d : δ) (K Gp Gs : BitVec 64)
    (hnp : gp.n = 2 ^ gp.b) (hbp : gp.b ≤ 56) (hcp : gp.cap < 2 ^ 30) (hcip : gp.cap ≤ icap)
    (hns : gs.n = 2 ^ gs.b) (hbs : gs.b ≤ 56) (hcs : gs.cap < 2 ^ 30) (hcis : gs.cap ≤ icap)
    (hP : TierRepV t enc dW gp P rp dp sp hup mkP (khD enc)) (hS : TierRepV t enc dW gs Sc rs ds ss hus mkS (khD enc))
    (hdp : DescV t Gp gp bp) (hds : DescV t Gs gs bs) (hdis : ∀ c, inR gp c → ¬ inR gs c)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR gp (K + BitVec.ofNat 64 (8 * i)) ∧ ¬ inR gs (K + BitVec.ofNat 64 (8 * i)))
    (E1 : Option (ExpHOL 64)) (hin : InputsE E1 t K (enc x).length (dW d))
    (hpg : t.locals.lookup lPg = some (.val (.word Gp))) (hsg : t.locals.lookup lSg = some (.val (.word Gs)))
    (hon : t.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : t.locals.lookup lSk = some (.val (.word (if sk then 1 else 0)))) :
    TRes t enc (khD enc) dW hwd mkP mkS P Sc gp gs on sk x d (evaluateHOLFiniteState t (internTwoE E1)) :=
  internTwoEH_spec t enc dW hwd mkP mkS bp bs icap hmkP hmkS hinj P Sc gp gs rp dp sp hup rs ds ss hus on sk x d K Gp Gs hnp hbp hcp hcip hns hbs hcs hcis hP hS hdp hds hdis hK hKl (Or.inl hKout) E1 hin hpg hsg hon hsk false (hxOK_none t _)

theorem internTwo_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (dW : δ → BitVec 64 × BitVec 64)
    (hwd : ι → BitVec 64) (mkP mkS : Nat → ι) (bp bs : BitVec 64) (icap : Nat)
    (hmkP : ∀ i, i < icap → hwd (mkP i) = bp + BitVec.ofNat 64 i)
    (hmkS : ∀ i, i < icap → hwd (mkS i) = bs + BitVec.ofNat 64 i) (hinj : ∀ x y, enc x = enc y → x = y)
    (P Sc : Tbl α ι δ) (gp gs : VGeo)
    (rp : List α) (dp : List (BitVec 64 × BitVec 64)) (sp : List Nat) (hup : Nat)
    (rs : List α) (ds : List (BitVec 64 × BitVec 64)) (ss : List Nat) (hus : Nat)
    (on sk : Bool) (x : α) (d : δ) (K Gp Gs : BitVec 64)
    (hnp : gp.n = 2 ^ gp.b) (hbp : gp.b ≤ 56) (hcp : gp.cap < 2 ^ 30) (hcip : gp.cap ≤ icap)
    (hns : gs.n = 2 ^ gs.b) (hbs : gs.b ≤ 56) (hcs : gs.cap < 2 ^ 30) (hcis : gs.cap ≤ icap)
    (hP : TierRepV t enc dW gp P rp dp sp hup mkP (khD enc)) (hS : TierRepV t enc dW gs Sc rs ds ss hus mkS (khD enc))
    (hdp : DescV t Gp gp bp) (hds : DescV t Gs gs bs) (hdis : ∀ c, inR gp c → ¬ inR gs c)
    (hK : Words t K (enc x)) (hKl : (enc x).length < 2 ^ 61)
    (hKout : ∀ i, i < (enc x).length → ¬ inR gp (K + BitVec.ofNat 64 (8 * i)) ∧ ¬ inR gs (K + BitVec.ofNat 64 (8 * i)))
    (hin : Inputs t K (enc x).length (dW d))
    (hpg : t.locals.lookup lPg = some (.val (.word Gp))) (hsg : t.locals.lookup lSg = some (.val (.word Gs)))
    (hon : t.locals.lookup lOn = some (.val (.word (if on then 1 else 0))))
    (hsk : t.locals.lookup lSk = some (.val (.word (if sk then 1 else 0)))) :
    TRes t enc (khD enc) dW hwd mkP mkS P Sc gp gs on sk x d (evaluateHOLFiniteState t internTwo) :=
  internTwoE_spec t enc dW hwd mkP mkS bp bs icap hmkP hmkS hinj P Sc gp gs rp dp sp hup rs ds ss hus on sk x d K Gp Gs
    hnp hbp hcp hcip hns hbs hcs hcis hP hS hdp hds hdis hK hKl hKout none ⟨hin.k, hin.l, hin.dv, hin.dv2⟩ hpg hsg hon hsk
end

end ConPanqueque.V
