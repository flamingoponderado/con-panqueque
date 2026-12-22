import ConPanqueque.V.Decode
import ConPanqueque.V.StrHash
import ConPanqueque.V.StoreEq
import ConPanqueque.V.TwoA
import ConPanqueque.V.DerReadA
import ConPanqueque.V.NatHash
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# The stores' fixed layout

Every table keeps its geometry for the whole run (a full table hangs, and
dropping the scratch tier empties tables in place). A directory at `DIR`
holds one eight-word descriptor per (kind, tier) at `DIR + 64·(19·tier + kind)`;
the kinds are names 0–2, levels 3–7, level lists 8, expressions 9–18, each a
store's base kind plus the handle's tag. `TabAt` says a twin table is
represented at its kind and tier.
-/

namespace ConPanqueque.V

structure Layout where
  DIR : BitVec 64
  geo : Nat → Nat → VGeo
  base : Nat → Nat → BitVec 64

def descAddr (L : Layout) (k tier : Nat) : BitVec 64 := L.DIR + BitVec.ofNat 64 (64 * (19 * tier + k))

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

/-- The twin's table `tb` is represented at kind `k`, tier `tier`. -/
def TabAt (t : PanSemStateFiniteExact 64 σ) (L : Layout) (k tier : Nat) (enc : α → List (BitVec 64))
    (dW : δ → BitVec 64 × BitVec 64) (tb : Tbl α ι δ) (mkI : Nat → ι) (kh : α → BitVec 64 := khD enc) : Prop :=
  DescV t (descAddr L k tier) (L.geo k tier) (L.base k tier) ∧ (L.geo k tier).cap < 2 ^ 30 ∧
    ∃ rows ders slots hu, TierRepV t enc dW (L.geo k tier) tb rows ders slots hu mkI kh

/-- The derived map of a table whose derived array is not written: zeros. -/
def dZ (_ : δ) : BitVec 64 × BitVec 64 := (0, 0)

/-- An app tier: represented with its derived array zero (an app row's derived pair is in its record), its
records packed (`KA`), and the records' derived pairs `dW` (`KD`, `V/KA.lean`). -/
def TabAtW (t : PanSemStateFiniteExact 64 σ) (L : Layout) (k tier : Nat) (enc : α → List (BitVec 64))
    (dW : δ → BitVec 64 × BitVec 64) (tb : Tbl α ι δ) (mkI : Nat → ι) : Prop :=
  TabAt t L k tier enc dZ tb mkI ∧ KA t (L.geo k tier) ∧ KD t (L.geo k tier) (tb.der.toList.map dW)

/-- The side facts carry over to a state representing the table and agreeing on its region. -/
theorem tabAtW_of {t u : PanSemStateFiniteExact 64 σ} {L : Layout} {k tier : Nat} {enc : α → List (BitVec 64)}
    {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι} (h : TabAtW t L k tier enc dW tb mkI)
    (hT : TabAt u L k tier enc dZ tb mkI) (hm : ∀ c, inR (L.geo k tier) c → u.memory c = t.memory c)
    (hd : u.memaddrs = t.memaddrs) : TabAtW u L k tier enc dW tb mkI := by
  obtain ⟨_, _, rows, ders, slots, hu, hR⟩ := h.1
  exact ⟨hT, ka_frameT h.2.1 hR hm hd, kd_frameT h.2.2 hR hm⟩

theorem tabAt_eq {t u : PanSemStateFiniteExact 64 σ} {L : Layout} {k tier : Nat} {enc : α → List (BitVec 64)} {kh : α → BitVec 64}
    {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι} (h : TabAt t L k tier enc dW tb mkI kh)
    (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) : TabAt u L k tier enc dW tb mkI kh := by
  obtain ⟨hdesc, hcap, rows, ders, slots, hu, hR⟩ := h
  exact ⟨fun k hk => by rw [hm, hd]; exact hdesc k hk, hcap, rows, ders, slots, hu,
    tierRepV_frame hR (fun c _ => by rw [hm]) hd⟩


theorem tabAtW_eq {t u : PanSemStateFiniteExact 64 σ} {L : Layout} {k tier : Nat} {enc : α → List (BitVec 64)}
    {dW : δ → BitVec 64 × BitVec 64} {tb : Tbl α ι δ} {mkI : Nat → ι} (h : TabAtW t L k tier enc dW tb mkI)
    (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) : TabAtW u L k tier enc dW tb mkI :=
  tabAtW_of h (tabAt_eq h.1 hm hd) (fun c _ => by rw [hm]) hd
end

/-- A name table's derived word as a pair. -/
def dWN (d : UInt64) : BitVec 64 × BitVec 64 := (d.toBitVec, 0)

/-- The descriptor pointer for the handle's tier `dt` and tag `dg`, at base kind `kb`. -/
def descE (dir : MlS) (kb : Nat) : ExpHOL 64 :=
  .op .add [vv dir, .shift .lsl (.op .add [.panop .mul [vv lDt, .const 19], vv lDg, .const (BitVec.ofNat 64 kb)])
    (.const 6)]

def lDir := ofString "sdir"
def lFl := ofString "sfl"
def lDG := ofString "dgp"

def zeros : ProgHOL 64 := .seq (.assign .local lDo1 (.const 0)) (.assign .local lDo2 (.const 0))

/-- A store's derived read: decode the handle, then for a valid tag in a live tier read the row's
derived pair through its descriptor, else zeros. `nt` tags from base kind `kb`; `sfl` points at the
store's scratch flag word. -/
def storeDerived (kb nt : Nat) : ProgHOL 64 :=
  .seq decodeH
   (.ite (.cmp .lower (vv lDg) (.const (BitVec.ofNat 64 nt)))
     (.ite (vv lDt)
       (.ite (.load .one (vv lFl)) (.dec lDG .one (descE lDir kb) (derReadK kb lDG)) zeros)
       (.dec lDG .one (descE lDir kb) (derReadK kb lDG)))
     zeros)

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] [Inhabited δ]

/-- Post of a derived read: memory and fixed parts as before, only `do1`, `do2` (and decode scratch)
written, with the given pair. -/
def DRes (t : PanSemStateFiniteExact 64 σ) (p : BitVec 64 × BitVec 64)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  r.1 = none ∧ r.2.memory = t.memory ∧ r.2.memaddrs = t.memaddrs ∧ r.2.code = t.code ∧ r.2.globals = t.globals ∧
    r.2.topAddr = t.topAddr ∧ r.2.clock = t.clock ∧
    r.2.locals.lookup lDo1 = some (.val (.word p.1)) ∧ r.2.locals.lookup lDo2 = some (.val (.word p.2)) ∧
    (∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → r.2.locals.lookup y = t.locals.lookup y) ∧
    (∀ y, y = lDt ∨ y = lDg ∨ y = lDi → ∃ w, r.2.locals.lookup y = some (.val (.word w)))

theorem readAt (t u : PanSemStateFiniteExact 64 σ) (L : Layout) (kb tag tier idx : Nat) (enc : α → List (BitVec 64)) {kh : α → BitVec 64}
    (dW : δ → BitVec 64 × BitVec 64) (hdef : dW default = (0, 0)) (tb : Tbl α ι δ) (mkI : Nat → ι)
    (hT : TabAt u L (kb + tag) tier enc dW tb mkI kh) (htier : tier < 2) (htag : kb + tag < 19) (hidx : idx < 2 ^ 30)
    (hdir : u.locals.lookup lDir = some (.val (.word L.DIR)))
    (hdt : u.locals.lookup lDt = some (.val (.word (BitVec.ofNat 64 tier))))
    (hdg : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 tag))))
    (hdi : u.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 idx))))
    (h1 : ∃ w, u.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, u.locals.lookup lDo2 = some (.val (.word w)))
    (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) (hc : u.code = t.code) (hg : u.globals = t.globals)
    (hta : u.topAddr = t.topAddr) (hck : u.clock = t.clock)
    (hfr : ∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y)
    (hk : kb = 9 → tag ≠ 4) :
    DRes t (dW (tb.derAt idx)) (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (derReadK kb lDG))) := by
  obtain ⟨hdesc, hcap, rows, ders, slots, hu, hR⟩ := hT
  have he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) (descE lDir kb) =
      some (.val (.word (descAddr L (kb + tag) tier))) := by
    unfold descE
    rw [eval_add2 u _ _ _ _ (eval_vv u lDir _ hdir) (eval_shl u _ _ _ (eval_add3 u _ _ _ _ _ _
      (eval_mul2 u _ _ _ _ (eval_vv u lDt _ hdt) (eval_const u 19)) (eval_vv u lDg _ hdg) (eval_const u _)) (by decide))]
    congr 3; unfold descAddr; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, Nat.shiftLeft_eq]
    omega
  rw [dec_word_eq u lDG _ _ _ he]
  let u1 := setVarHOLFinite lDG (.val (.word (descAddr L (kb + tag) tier))) u
  have hK : evaluateHOLFiniteState u1 (derReadK kb lDG) = evaluateHOLFiniteState u1 (derRead lDG) := by
    by_cases h9 : kb = 9
    · subst h9
      rw [show derReadK 9 lDG = derReadE lDG from rfl, derReadE_tag u1 lDG tag (by omega) (by lk [u1]; exact hdg),
        if_neg (hk rfl)]
    · rw [derReadK_ne h9]
  rw [hK]
  obtain ⟨Lc, e, l1, l2, lfr⟩ := derRead_spec u1 enc dW hdef (L.geo (kb + tag) tier) tb rows ders slots hu mkI
    (descAddr L (kb + tag) tier) (L.base (kb + tag) tier) lDG idx (tierRepV_frame hR (fun _ _ => rfl) rfl) (fun k hk => hdesc k hk) hcap (lookup_setVar_same _ _ _)
    ⟨by decide, by decide⟩ (by lk [u1]; exact hdi) (by omega)
    (by obtain ⟨w, hw⟩ := h1; exact ⟨w, by lk [u1]; exact hw⟩) (by obtain ⟨w, hw⟩ := h2; exact ⟨w, by lk [u1]; exact hw⟩)
  rw [e]
  refine ⟨rfl, hm, hd, hc, hg, hta, hck, ?_, ?_, fun y y1 y2 y3 y4 y5 => ?_, fun y hy => ?_⟩
  · rw [lookup_resVar_other _ _ _ _ (by decide)]; exact l1
  · rw [lookup_resVar_other _ _ _ _ (by decide)]; exact l2
  · by_cases eg : y = lDG
    · subst eg; rw [lookup_resVar_same]; exact hfr _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [lookup_resVar_other _ _ _ _ eg, lfr y y1 y2]; lk [u1]; exact hfr y y1 y2 y3 y4 y5
  · rcases hy with rfl | rfl | rfl
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdt⟩
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdg⟩
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdi⟩


theorem readAtC (t u : PanSemStateFiniteExact 64 σ) (L : Layout) (kb tag tier idx : Nat) (enc : α → List (BitVec 64)) {kh : α → BitVec 64}
    (dW : δ → BitVec 64 × BitVec 64) (hdef : dW default = (0, 0)) (tb : Tbl α ι δ) (mkI : Nat → ι)
    (hT : TabAt u L (kb + tag) tier enc dW tb mkI kh) (htier : tier < 2) (htag : kb + tag < 19) (hidx : idx < 2 ^ 30)
    (hdir : u.locals.lookup lDir = some (.val (.word L.DIR)))
    (hdt : u.locals.lookup lDt = some (.val (.word (BitVec.ofNat 64 tier))))
    (hdg : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 tag))))
    (hdi : u.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 idx))))
    (h1 : ∃ w, u.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, u.locals.lookup lDo2 = some (.val (.word w)))
    (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) (hc : u.code = t.code) (hg : u.globals = t.globals)
    (hta : u.topAddr = t.topAddr) (hck : u.clock = t.clock)
    (hfr : ∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y)
    (hk : kb = 9 → tag ≠ 4) :
    Stop (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (derReadCK kb lDG))).1 ∨
      (idx < tb.nodes.size ∧ DRes t (dW (tb.derAt idx)) (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (derReadCK kb lDG)))) := by
  obtain ⟨hdesc, hcap, rows, ders, slots, hu, hR⟩ := hT
  have he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) (descE lDir kb) =
      some (.val (.word (descAddr L (kb + tag) tier))) := by
    unfold descE
    rw [eval_add2 u _ _ _ _ (eval_vv u lDir _ hdir) (eval_shl u _ _ _ (eval_add3 u _ _ _ _ _ _
      (eval_mul2 u _ _ _ _ (eval_vv u lDt _ hdt) (eval_const u 19)) (eval_vv u lDg _ hdg) (eval_const u _)) (by decide))]
    congr 3; unfold descAddr; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, Nat.shiftLeft_eq]
    omega
  rw [dec_word_eq u lDG _ _ _ he]
  let u1 := setVarHOLFinite lDG (.val (.word (descAddr L (kb + tag) tier))) u
  have hK : evaluateHOLFiniteState u1 (derReadCK kb lDG) = evaluateHOLFiniteState u1 (derReadC lDG) := by
    by_cases h9 : kb = 9
    · subst h9
      rw [show derReadCK 9 lDG = derReadCE lDG from rfl, derReadCE_tag u1 lDG tag (by omega) (by lk [u1]; exact hdg),
        if_neg (hk rfl)]
    · rw [derReadCK_ne h9]
  rw [hK]
  rcases derReadC_spec u1 enc dW hdef (L.geo (kb + tag) tier) tb rows ders slots hu mkI
    (descAddr L (kb + tag) tier) (L.base (kb + tag) tier) lDG idx (tierRepV_frame hR (fun _ _ => rfl) rfl) (fun k hk => hdesc k hk) hcap (lookup_setVar_same _ _ _)
    ⟨by decide, by decide⟩ (by lk [u1]; exact hdi) (by omega)
    (by obtain ⟨w, hw⟩ := h1; exact ⟨w, by lk [u1]; exact hw⟩) (by obtain ⟨w, hw⟩ := h2; exact ⟨w, by lk [u1]; exact hw⟩)
    with hs | ⟨hlt, Lc, e, l1, l2, lfr⟩
  · left; exact hs
  right
  refine ⟨by rw [← Array.length_toList, hR.rel.nodes]; exact hlt, ?_⟩
  rw [e]
  refine ⟨rfl, hm, hd, hc, hg, hta, hck, ?_, ?_, fun y y1 y2 y3 y4 y5 => ?_, fun y hy => ?_⟩
  · rw [lookup_resVar_other _ _ _ _ (by decide)]; exact l1
  · rw [lookup_resVar_other _ _ _ _ (by decide)]; exact l2
  · by_cases eg : y = lDG
    · subst eg; rw [lookup_resVar_same]; exact hfr _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [lookup_resVar_other _ _ _ _ eg, lfr y y1 y2]; lk [u1]; exact hfr y y1 y2 y3 y4 y5
  · rcases hy with rfl | rfl | rfl
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdt⟩
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdg⟩
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdi⟩


theorem readAtA (t u : PanSemStateFiniteExact 64 σ) (L : Layout) (kb tag tier idx : Nat) (h9 : kb = 9) (h4 : tag = 4) (enc : α → List (BitVec 64))
    (dW : δ → BitVec 64 × BitVec 64) (hdef : dW default = (0, 0)) (tb : Tbl α ι δ) (mkI : Nat → ι)
    (hT : TabAtW u L (kb + tag) tier enc dW tb mkI) (htier : tier < 2) (hidx : idx < 2 ^ 30)
    (hdir : u.locals.lookup lDir = some (.val (.word L.DIR)))
    (hdt : u.locals.lookup lDt = some (.val (.word (BitVec.ofNat 64 tier))))
    (hdg : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 tag))))
    (hdi : u.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 idx))))
    (h1 : ∃ w, u.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, u.locals.lookup lDo2 = some (.val (.word w)))
    (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) (hc : u.code = t.code) (hg : u.globals = t.globals)
    (hta : u.topAddr = t.topAddr) (hck : u.clock = t.clock)
    (hfr : ∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y) :
    DRes t (dW (tb.derAt idx)) (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (derReadK 9 lDG))) := by
  obtain ⟨⟨hdesc, hcap, rows, ders, slots, hu, hR⟩, hKA, hKD⟩ := hT
  have he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) (descE lDir kb) =
      some (.val (.word (descAddr L (kb + tag) tier))) := by
    unfold descE
    rw [eval_add2 u _ _ _ _ (eval_vv u lDir _ hdir) (eval_shl u _ _ _ (eval_add3 u _ _ _ _ _ _
      (eval_mul2 u _ _ _ _ (eval_vv u lDt _ hdt) (eval_const u 19)) (eval_vv u lDg _ hdg) (eval_const u _)) (by decide))]
    congr 3; unfold descAddr; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, Nat.shiftLeft_eq]
    omega
  rw [dec_word_eq u lDG _ _ _ he]
  subst h9 h4
  obtain ⟨b', hT'⟩ := hR.vtL
  have hl : (tb.der.toList.map dW).length ≤ (L.geo 13 tier).cap := by
    have e1 := congrArg List.length hR.der; simp at e1; simp; rw [e1, hT'.dlen]; exact hT'.le
  let u1 := setVarHOLFinite lDG (.val (.word (descAddr L 13 tier))) u
  have hK : evaluateHOLFiniteState u1 (derReadK 9 lDG) = evaluateHOLFiniteState u1 (derReadA lDG) := by
    rw [show derReadK 9 lDG = derReadE lDG from rfl, derReadE_tag u1 lDG 4 (by omega) (by lk [u1]; exact hdg),
      if_pos rfl]
  rw [hK]
  obtain ⟨Lc, e, l1, l2, lfr⟩ := derReadA_spec u1 enc dZ dW hdef (L.geo 13 tier) tb rows ders slots hu mkI
    (descAddr L 13 tier) (L.base 13 tier) lDG idx (tierRepV_frame hR (fun _ _ => rfl) rfl) (ka_congr hKA (fun _ => rfl) rfl)
    (kd_mem hKD (fun _ _ _ => rfl) hT'.layD hT'.layK hl)
    (fun k hk => hdesc k hk) hcap (lookup_setVar_same _ _ _)
    (by decide) (by lk [u1]; exact hdi) (by omega)
    (by obtain ⟨w, hw⟩ := h1; exact ⟨w, by lk [u1]; exact hw⟩) (by obtain ⟨w, hw⟩ := h2; exact ⟨w, by lk [u1]; exact hw⟩)
  rw [e]
  refine ⟨rfl, hm, hd, hc, hg, hta, hck, ?_, ?_, fun y y1 y2 y3 y4 y5 => ?_, fun y hy => ?_⟩
  · rw [lookup_resVar_other _ _ _ _ (by decide)]; exact l1
  · rw [lookup_resVar_other _ _ _ _ (by decide)]; exact l2
  · by_cases eg : y = lDG
    · subst eg; rw [lookup_resVar_same]; exact hfr _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [lookup_resVar_other _ _ _ _ eg, lfr y y1 y2]; lk [u1]; exact hfr y y1 y2 y3 y4 y5
  · rcases hy with rfl | rfl | rfl
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdt⟩
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdg⟩
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdi⟩


theorem readAtCA (t u : PanSemStateFiniteExact 64 σ) (L : Layout) (kb tag tier idx : Nat) (h9 : kb = 9) (h4 : tag = 4) (enc : α → List (BitVec 64))
    (dW : δ → BitVec 64 × BitVec 64) (hdef : dW default = (0, 0)) (tb : Tbl α ι δ) (mkI : Nat → ι)
    (hT : TabAtW u L (kb + tag) tier enc dW tb mkI) (htier : tier < 2) (hidx : idx < 2 ^ 30)
    (hdir : u.locals.lookup lDir = some (.val (.word L.DIR)))
    (hdt : u.locals.lookup lDt = some (.val (.word (BitVec.ofNat 64 tier))))
    (hdg : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 tag))))
    (hdi : u.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 idx))))
    (h1 : ∃ w, u.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, u.locals.lookup lDo2 = some (.val (.word w)))
    (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) (hc : u.code = t.code) (hg : u.globals = t.globals)
    (hta : u.topAddr = t.topAddr) (hck : u.clock = t.clock)
    (hfr : ∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y) :
    Stop (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (derReadCK 9 lDG))).1 ∨
      (idx < tb.nodes.size ∧ DRes t (dW (tb.derAt idx)) (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (derReadCK 9 lDG)))) := by
  obtain ⟨⟨hdesc, hcap, rows, ders, slots, hu, hR⟩, hKA, hKD⟩ := hT
  have he : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) (descE lDir kb) =
      some (.val (.word (descAddr L (kb + tag) tier))) := by
    unfold descE
    rw [eval_add2 u _ _ _ _ (eval_vv u lDir _ hdir) (eval_shl u _ _ _ (eval_add3 u _ _ _ _ _ _
      (eval_mul2 u _ _ _ _ (eval_vv u lDt _ hdt) (eval_const u 19)) (eval_vv u lDg _ hdg) (eval_const u _)) (by decide))]
    congr 3; unfold descAddr; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, Nat.shiftLeft_eq]
    omega
  rw [dec_word_eq u lDG _ _ _ he]
  subst h9 h4
  obtain ⟨b', hT'⟩ := hR.vtL
  have hl : (tb.der.toList.map dW).length ≤ (L.geo 13 tier).cap := by
    have e1 := congrArg List.length hR.der; simp at e1; simp; rw [e1, hT'.dlen]; exact hT'.le
  let u1 := setVarHOLFinite lDG (.val (.word (descAddr L 13 tier))) u
  have hK : evaluateHOLFiniteState u1 (derReadCK 9 lDG) = evaluateHOLFiniteState u1 (derReadCA lDG) := by
    rw [show derReadCK 9 lDG = derReadCE lDG from rfl, derReadCE_tag u1 lDG 4 (by omega) (by lk [u1]; exact hdg),
      if_pos rfl]
  rw [hK]
  rcases derReadCA_spec u1 enc dZ dW (L.geo 13 tier) tb rows ders slots hu mkI
    (descAddr L 13 tier) (L.base 13 tier) lDG idx (tierRepV_frame hR (fun _ _ => rfl) rfl) (ka_congr hKA (fun _ => rfl) rfl)
    (kd_mem hKD (fun _ _ _ => rfl) hT'.layD hT'.layK hl)
    (fun k hk => hdesc k hk) hcap (lookup_setVar_same _ _ _)
    (by decide) (by lk [u1]; exact hdi) (by omega)
    (by obtain ⟨w, hw⟩ := h1; exact ⟨w, by lk [u1]; exact hw⟩) (by obtain ⟨w, hw⟩ := h2; exact ⟨w, by lk [u1]; exact hw⟩)
    with hs | ⟨hlt, Lc, e, l1, l2, lfr⟩
  · left; exact hs
  right
  refine ⟨by rw [← Array.length_toList, hR.rel.nodes]; exact hlt, ?_⟩
  rw [e]
  refine ⟨rfl, hm, hd, hc, hg, hta, hck, ?_, ?_, fun y y1 y2 y3 y4 y5 => ?_, fun y hy => ?_⟩
  · rw [lookup_resVar_other _ _ _ _ (by decide)]; exact l1
  · rw [lookup_resVar_other _ _ _ _ (by decide)]; exact l2
  · by_cases eg : y = lDG
    · subst eg; rw [lookup_resVar_same]; exact hfr _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [lookup_resVar_other _ _ _ _ eg, lfr y y1 y2]; lk [u1]; exact hfr y y1 y2 y3 y4 y5
  · rcases hy with rfl | rfl | rfl
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdt⟩
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdg⟩
    · exact ⟨_, by rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdi⟩

end

open Enc in
/-- The name store in memory: its scratch flag word, and its six tables. -/
structure NRep {σ : Type} (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : NStore) : Prop where
  fl : t.memaddrs FL ∧ t.memory FL = .word (if st.scratchOn then 1 else 0)
  pa : TabAt t L 0 0 encAnon dWN st.pers.anons (mkN NTag.anonymous 0)
  ps : TabAt t L 1 0 encStr dWN st.pers.strs (mkN NTag.str 0)
  pn : TabAt t L 2 0 encNum dWN st.pers.nums (mkN NTag.num 0)
  sa : TabAt t L 0 1 encAnon dWN st.scr.anons (mkN NTag.anonymous 1)
  ss : TabAt t L 1 1 encStr dWN st.scr.strs (mkN NTag.str 1)
  sn : TabAt t L 2 1 encNum dWN st.scr.nums (mkN NTag.num 1)

section
variable {σ : Type}

theorem zeros_spec (t u : PanSemStateFiniteExact 64 σ)
    (h1 : ∃ w, u.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, u.locals.lookup lDo2 = some (.val (.word w)))
    (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) (hc : u.code = t.code) (hg : u.globals = t.globals)
    (hta : u.topAddr = t.topAddr) (hck : u.clock = t.clock)
    (hfr : ∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y)
    (hw3 : ∀ y, y = lDt ∨ y = lDg ∨ y = lDi → ∃ w, u.locals.lookup y = some (.val (.word w))) :
    DRes t (0, 0) (evaluateHOLFiniteState u zeros) := by
  obtain ⟨w1, hw1⟩ := h1; obtain ⟨w2, hw2⟩ := h2
  unfold zeros
  rw [seq_normal _ (ConsLoop.assign_local u lDo1 (.const 0) 0 w1 (eval_const u 0) hw1)]
  let u1 := setVarHOLFinite lDo1 (.val (.word 0)) u
  rw [ConsLoop.assign_local u1 lDo2 (.const 0) 0 w2 (eval_const u1 0) (by lk [u1]; exact hw2)]
  refine ⟨rfl, hm, hd, hc, hg, hta, hck, by lk [u1], by lk, fun y y1 y2 y3 y4 y5 => by lk [u1]; exact hfr y y1 y2 y3 y4 y5,
    fun y hy => ?_⟩
  obtain ⟨w, hw⟩ := hw3 y hy
  rcases hy with rfl | rfl | rfl <;> exact ⟨w, by lk [u1]; exact hw⟩

theorem tag_cases {k : IdxKind} (i : Idx k) (n : Nat) (h : i.tag.toNat < n) : ∃ m, m < n ∧ i.tag = UInt32.ofNat m :=
  ⟨i.tag.toNat, h, by simp⟩

theorem nDerived_spec (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : NStore)
    (hR : NRep t L FL st) (i : NIdx)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    DRes t (dWN (st.derived i)) (evaluateHOLFiniteState t (storeDerived 0 3)) := by
  obtain ⟨L1, e1, lt, lg, li, lfr⟩ := decodeH_spec t i hh ht hg hi
  unfold storeDerived
  rw [seq_normal _ e1]
  let u : PanSemStateFiniteExact 64 σ := { t with locals := L1 }
  have uo1 : ∃ w, u.locals.lookup lDo1 = some (.val (.word w)) := by
    obtain ⟨w, hw⟩ := h1; exact ⟨w, by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hw⟩
  have uo2 : ∃ w, u.locals.lookup lDo2 = some (.val (.word w)) := by
    obtain ⟨w, hw⟩ := h2; exact ⟨w, by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hw⟩
  have ufr : ∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y :=
    fun y _ _ a b c => lfr y a b c
  have udir : u.locals.lookup lDir = some (.val (.word L.DIR)) := by
    show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hdir
  have tagw : i.tag.toNat < 2 ^ 32 := i.tag.toNat_lt
  have hcmp : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
      (.cmp .lower (vv lDg) (.const (BitVec.ofNat 64 3))) = some (.val (.word (bw (i.tag.toNat < 3)))) := by
    rw [ConsLoop.eval_cmp_of u .lower _ _ _ _ (eval_vv u lDg _ lg) (eval_const u _)]
    have e : (BitVec.ofNat 64 i.tag.toNat < BitVec.ofNat 64 3) ↔ i.tag.toNat < 3 := by
      rw [BitVec.lt_def, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    by_cases h : i.tag.toNat < 3
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    · have : ¬ BitVec.ofNat 64 i.tag.toNat < BitVec.ofNat 64 3 := fun x => h (e.mp x)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  rw [ite_word u _ _ _ _ hcmp]
  have hidx : i.idxNat < 2 ^ 30 := by
    simp only [Idx.idxNat, Idx.index]; split <;> simp [UInt32.toNat_mod] <;> omega
  -- a twin table's derAt at the decoded index, for a valid tag
  have hz : ∀ (nt : NTables), (i.tag.toNat < 3 → False) → nt.derAt i = 0 := by
    intro nt hn; simp only [NTables.derAt]
    have : ¬ (i.tag = NTag.anonymous ∨ i.tag = NTag.str ∨ i.tag = NTag.num) := by
      rintro (h | h | h) <;> (rw [h] at hn; exact hn (by decide))
    simp only [beq_iff_eq]
    rw [ite_eq_right (fun h => this (Or.inl h)), ite_eq_right (fun h => this (Or.inr (Or.inl h))),
      ite_eq_right (fun h => this (Or.inr (Or.inr h)))]
  have huo : u.memory = t.memory ∧ u.memaddrs = t.memaddrs := ⟨rfl, rfl⟩
  -- one tier's tables, read at the decoded tag
  have arm : ∀ (tier : Nat) (tr : UInt32) (nt : NTables), tier < 2 → i.tag.toNat < 3 →
      TabAt t L 0 tier Enc.encAnon dWN nt.anons (mkN NTag.anonymous tr) →
      TabAt t L 1 tier Enc.encStr dWN nt.strs (mkN NTag.str tr) →
      TabAt t L 2 tier Enc.encNum dWN nt.nums (mkN NTag.num tr) →
      u.locals.lookup lDt = some (.val (.word (BitVec.ofNat 64 tier))) →
      DRes t (dWN (nt.derAt i)) (evaluateHOLFiniteState u (.dec lDG .one (descE lDir 0) (derReadK 0 lDG))) := by
    intro tier tr nt htr htg hA hS hN hdt
    obtain ⟨m, hm, hmt⟩ := tag_cases i 3 htg
    have hgm : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 m))) := by
      rw [show (BitVec.ofNat 64 m) = BitVec.ofNat 64 i.tag.toNat by rw [hmt]; simp; rw [Nat.mod_eq_of_lt (by omega)]]
      exact lg
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · have e : nt.derAt i = nt.anons.derAt i.idxNat := by simp [NTables.derAt, hmt, NTag.anonymous]
      rw [e]
      exact readAt t u L 0 0 tier i.idxNat Enc.encAnon dWN rfl nt.anons _ (tabAt_eq hA rfl rfl) htr (by decide) hidx udir hdt hgm li
        uo1 uo2 rfl rfl rfl rfl rfl rfl ufr (by decide)
    · have e : nt.derAt i = nt.strs.derAt i.idxNat := by simp [NTables.derAt, hmt, NTag.anonymous, NTag.str]
      rw [e]
      exact readAt t u L 0 1 tier i.idxNat Enc.encStr dWN rfl nt.strs _ (tabAt_eq hS rfl rfl) htr (by decide) hidx udir hdt hgm li
        uo1 uo2 rfl rfl rfl rfl rfl rfl ufr (by decide)
    · have e : nt.derAt i = nt.nums.derAt i.idxNat := by
        simp [NTables.derAt, hmt, NTag.anonymous, NTag.str, NTag.num]
      rw [e]
      exact readAt t u L 0 2 tier i.idxNat Enc.encNum dWN rfl nt.nums _ (tabAt_eq hN rfl rfl) htr (by decide) hidx udir hdt hgm li
        uo1 uo2 rfl rfl rfl rfl rfl rfl ufr (by decide)
  by_cases htag : i.tag.toNat < 3
  · simp only [bw, htag, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    have htl := Idx.tier_lt i
    rw [ite_word u _ _ _ _ (eval_vv u lDt _ lt)]
    rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
    · simp only [h0, show BitVec.ofNat 64 0 = 0 from rfl, ne_eq, not_true_eq_false, ↓reduceIte]
      have hp : st.derived i = st.pers.derAt i := by
        simp only [NStore.derived, Idx.isPersistent, beq_iff_eq]
        have e0 : i.tier = 0 := UInt32.toNat_inj.mp (by rw [h0]; rfl)
        rw [ite_eq_left e0]
      rw [hp]
      exact arm 0 0 st.pers (by decide) htag hR.pa hR.ps hR.pn (by rw [← h0]; exact lt)
    · simp only [h0, show ¬ BitVec.ofNat 64 1 = 0 from by decide, ne_eq, not_false_eq_true, ↓reduceIte]
      have hnp : ¬ i.isPersistent = true := by
        simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
      have hld : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
          (.load .one (vv lFl)) = some (.val (.word (if st.scratchOn then 1 else 0))) := by
        rw [eval_load_word u _ _ (eval_vv u lFl _ (by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hfl))
          hR.fl.1]
        show some (ValueHOL.val (t.memory FL)) = _; rw [hR.fl.2]
      rw [ite_word u _ _ _ _ hld]
      cases hon : st.scratchOn
      · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        have hz0 : st.derived i = 0 := by simp only [NStore.derived]; rw [ite_eq_right hnp, hon]; rfl
        rw [hz0]
        exact zeros_spec t u uo1 uo2 rfl rfl rfl rfl rfl rfl ufr (fun y hy => by rcases hy with rfl | rfl | rfl <;> first | exact ⟨_, lt⟩ | exact ⟨_, lg⟩ | exact ⟨_, li⟩)
      · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
        have hs : st.derived i = st.scr.derAt i := by simp only [NStore.derived]; rw [ite_eq_right hnp, hon]; rfl
        rw [hs]
        exact arm 1 1 st.scr (by decide) htag hR.sa hR.ss hR.sn (by rw [← h0]; exact lt)
  · simp only [bw, htag, ↓reduceIte, ne_eq, not_true_eq_false]
    have hz0 : st.derived i = 0 := by
      simp only [NStore.derived]
      split
      · exact hz _ htag
      · split
        · exact hz _ htag
        · rfl
    rw [hz0]
    exact zeros_spec t u uo1 uo2 rfl rfl rfl rfl rfl rfl ufr (fun y hy => by rcases hy with rfl | rfl | rfl <;> first | exact ⟨_, lt⟩ | exact ⟨_, lg⟩ | exact ⟨_, li⟩)

end

section
variable {σ : Type} {k : IdxKind}

/-- The store-independent part of a derived read: given what the per-tier arm yields for a live,
valid handle and that dead or invalid handles read zeros, `storeDerived` yields `res`. -/
theorem storeDerived_gen (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (on : Bool) (kb nt : Nat)
    (hnt : nt < 16) (i : Idx k) (res : BitVec 64 × BitVec 64)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (hflm : t.memaddrs FL ∧ t.memory FL = .word (if on then 1 else 0))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w)))
    (hdead : (nt ≤ i.tag.toNat ∨ (i.tier.toNat = 1 ∧ on = false)) → res = (0, 0))
    (harm : i.tag.toNat < nt → (i.tier.toNat = 0 ∨ on = true) → ∀ u : PanSemStateFiniteExact 64 σ,
      u.memory = t.memory → u.memaddrs = t.memaddrs → u.code = t.code → u.globals = t.globals →
      u.topAddr = t.topAddr → u.clock = t.clock →
      u.locals.lookup lDir = some (.val (.word L.DIR)) →
      u.locals.lookup lDt = some (.val (.word (BitVec.ofNat 64 i.tier.toNat))) →
      u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 i.tag.toNat))) →
      u.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 i.idxNat))) →
      (∃ w, u.locals.lookup lDo1 = some (.val (.word w))) → (∃ w, u.locals.lookup lDo2 = some (.val (.word w))) →
      (∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y) →
      DRes t res (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (derReadK kb lDG)))) :
    DRes t res (evaluateHOLFiniteState t (storeDerived kb nt)) := by
  obtain ⟨L1, e1, lt, lg, li, lfr⟩ := decodeH_spec t i hh ht hg hi
  unfold storeDerived
  rw [seq_normal _ e1]
  let u : PanSemStateFiniteExact 64 σ := { t with locals := L1 }
  have uo1 : ∃ w, u.locals.lookup lDo1 = some (.val (.word w)) := by
    obtain ⟨w, hw⟩ := h1; exact ⟨w, by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hw⟩
  have uo2 : ∃ w, u.locals.lookup lDo2 = some (.val (.word w)) := by
    obtain ⟨w, hw⟩ := h2; exact ⟨w, by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hw⟩
  have ufr : ∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y :=
    fun y _ _ a b c => lfr y a b c
  have udir : u.locals.lookup lDir = some (.val (.word L.DIR)) := by
    show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hdir
  have tagw : i.tag.toNat < 2 ^ 32 := i.tag.toNat_lt
  have hcmp : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
      (.cmp .lower (vv lDg) (.const (BitVec.ofNat 64 nt))) = some (.val (.word (bw (i.tag.toNat < nt)))) := by
    rw [ConsLoop.eval_cmp_of u .lower _ _ _ _ (eval_vv u lDg _ lg) (eval_const u _)]
    have e : (BitVec.ofNat 64 i.tag.toNat < BitVec.ofNat 64 nt) ↔ i.tag.toNat < nt := by
      rw [BitVec.lt_def, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    by_cases h : i.tag.toNat < nt
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    · have : ¬ BitVec.ofNat 64 i.tag.toNat < BitVec.ofNat 64 nt := fun x => h (e.mp x)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  rw [ite_word u _ _ _ _ hcmp]
  by_cases htag : i.tag.toNat < nt
  · simp only [bw, htag, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    have htl := Idx.tier_lt i
    rw [ite_word u _ _ _ _ (eval_vv u lDt _ lt)]
    rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
    · simp only [h0, show BitVec.ofNat 64 0 = 0 from rfl, ne_eq, not_true_eq_false, ↓reduceIte]
      exact harm htag (Or.inl h0) u rfl rfl rfl rfl rfl rfl udir lt lg li uo1 uo2 ufr
    · simp only [h0, show ¬ BitVec.ofNat 64 1 = 0 from by decide, ne_eq, not_false_eq_true, ↓reduceIte]
      have hld : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
          (.load .one (vv lFl)) = some (.val (.word (if on then 1 else 0))) := by
        rw [eval_load_word u _ _ (eval_vv u lFl _ (by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hfl))
          hflm.1]
        show some (ValueHOL.val (t.memory FL)) = _; rw [hflm.2]
      rw [ite_word u _ _ _ _ hld]
      cases hon : on
      · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        rw [hdead (Or.inr ⟨h0, hon⟩)]
        exact zeros_spec t u uo1 uo2 rfl rfl rfl rfl rfl rfl ufr (fun y hy => by rcases hy with rfl | rfl | rfl <;> first | exact ⟨_, lt⟩ | exact ⟨_, lg⟩ | exact ⟨_, li⟩)
      · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
        exact harm htag (Or.inr hon) u rfl rfl rfl rfl rfl rfl udir (by rw [h0] at lt; rw [h0]; exact lt) lg li uo1 uo2 ufr
  · simp only [bw, htag, ↓reduceIte, ne_eq, not_true_eq_false]
    rw [hdead (Or.inl (by omega))]
    exact zeros_spec t u uo1 uo2 rfl rfl rfl rfl rfl rfl ufr (fun y hy => by rcases hy with rfl | rfl | rfl <;> first | exact ⟨_, lt⟩ | exact ⟨_, lg⟩ | exact ⟨_, li⟩)

end

/-- The interns' checked derived read: as `storeDerived`, but a handle that does not decode halts — a tag past the
store's `nt`, a dead scratch tier, an index past the table, or the store's own shape test `bad` (an expression word
with tag 4 that is not wide; any wide level word). -/
def storeDerivedC (kb nt : Nat) (bad : ExpHOL 64) : ProgHOL 64 :=
  .seq decodeH
   (.ite bad hang
   (.ite (.cmp .lower (vv lDg) (.const (BitVec.ofNat 64 nt)))
     (.ite (vv lDt)
       (.ite (.load .one (vv lFl)) (.dec lDG .one (descE lDir kb) (derReadCK kb lDG)) hang)
       (.dec lDG .one (descE lDir kb) (derReadCK kb lDG)))
     hang))

def badE : ExpHOL 64 :=
  .op .and [.cmp .equal (vv lDg) (.const 4),
    .cmp .equal (.op .and [.shift .lsr (vv lDh) (.const 30), .const 1]) (.const 0)]
def badL : ExpHOL 64 := .op .and [.shift .lsr (vv lDh) (.const 30), .const 1]
def badN : ExpHOL 64 := .const 0

section
variable {σ : Type} {k : IdxKind}

theorem storeDerivedC_gen (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (on : Bool) (kb nt : Nat)
    (hnt : nt < 16) (i : Idx k) (res : BitVec 64 × BitVec 64) (V W : Prop) (bad : ExpHOL 64) (wc : BitVec 64)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (hflm : t.memaddrs FL ∧ t.memory FL = .word (if on then 1 else 0))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w)))
    (hbad : ∀ u : PanSemStateFiniteExact 64 σ, u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 i.tag.toNat))) →
      u.locals.lookup lDh = some (.val (.word (Enc.idxW i))) →
      @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a)) bad = some (.val (.word wc)))
    (hW : wc = 0 → W)
    (harm : i.tag.toNat < nt → (i.tier.toNat = 0 ∨ on = true) → W → ∀ u : PanSemStateFiniteExact 64 σ,
      u.memory = t.memory → u.memaddrs = t.memaddrs → u.code = t.code → u.globals = t.globals →
      u.topAddr = t.topAddr → u.clock = t.clock →
      u.locals.lookup lDir = some (.val (.word L.DIR)) →
      u.locals.lookup lDt = some (.val (.word (BitVec.ofNat 64 i.tier.toNat))) →
      u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 i.tag.toNat))) →
      u.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 i.idxNat))) →
      (∃ w, u.locals.lookup lDo1 = some (.val (.word w))) → (∃ w, u.locals.lookup lDo2 = some (.val (.word w))) →
      (∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y) →
      Stop (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (derReadCK kb lDG))).1 ∨
        (V ∧ DRes t res (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (derReadCK kb lDG))))) :
    Stop (evaluateHOLFiniteState t (storeDerivedC kb nt bad)).1 ∨
      (V ∧ DRes t res (evaluateHOLFiniteState t (storeDerivedC kb nt bad))) := by
  obtain ⟨L1, e1, lt, lg, li, lfr⟩ := decodeH_spec t i hh ht hg hi
  unfold storeDerivedC
  rw [seq_normal _ e1]
  let u : PanSemStateFiniteExact 64 σ := { t with locals := L1 }
  have uo1 : ∃ w, u.locals.lookup lDo1 = some (.val (.word w)) := by
    obtain ⟨w, hw⟩ := h1; exact ⟨w, by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hw⟩
  have uo2 : ∃ w, u.locals.lookup lDo2 = some (.val (.word w)) := by
    obtain ⟨w, hw⟩ := h2; exact ⟨w, by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hw⟩
  have ufr : ∀ y, y ≠ lDo1 → y ≠ lDo2 → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y :=
    fun y _ _ a b c => lfr y a b c
  have udir : u.locals.lookup lDir = some (.val (.word L.DIR)) := by
    show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hdir
  have tagw : i.tag.toNat < 2 ^ 32 := i.tag.toNat_lt
  have uh : u.locals.lookup lDh = some (.val (.word (Enc.idxW i))) := by
    show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hh
  rw [ite_word u _ _ _ _ (hbad u lg uh)]
  by_cases hwc : wc ≠ 0
  · simp only [hwc, ↓reduceIte, ne_eq, not_false_eq_true]
    left; exact hang_stop _
  simp only [hwc, ↓reduceIte, ne_eq, not_true_eq_false]
  replace hwc : wc = 0 := Classical.not_not.mp hwc
  have hw := hW hwc
  have hcmp : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
      (.cmp .lower (vv lDg) (.const (BitVec.ofNat 64 nt))) = some (.val (.word (bw (i.tag.toNat < nt)))) := by
    rw [ConsLoop.eval_cmp_of u .lower _ _ _ _ (eval_vv u lDg _ lg) (eval_const u _)]
    have e : (BitVec.ofNat 64 i.tag.toNat < BitVec.ofNat 64 nt) ↔ i.tag.toNat < nt := by
      rw [BitVec.lt_def, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    by_cases h : i.tag.toNat < nt
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    · have : ¬ BitVec.ofNat 64 i.tag.toNat < BitVec.ofNat 64 nt := fun x => h (e.mp x)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  rw [ite_word u _ _ _ _ hcmp]
  by_cases htag : i.tag.toNat < nt
  · simp only [bw, htag, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    have htl := Idx.tier_lt i
    rw [ite_word u _ _ _ _ (eval_vv u lDt _ lt)]
    rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
    · simp only [h0, show BitVec.ofNat 64 0 = 0 from rfl, ne_eq, not_true_eq_false, ↓reduceIte]
      exact harm htag (Or.inl h0) hw u rfl rfl rfl rfl rfl rfl udir lt lg li uo1 uo2 ufr
    · simp only [h0, show ¬ BitVec.ofNat 64 1 = 0 from by decide, ne_eq, not_false_eq_true, ↓reduceIte]
      have hld : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
          (.load .one (vv lFl)) = some (.val (.word (if on then 1 else 0))) := by
        rw [eval_load_word u _ _ (eval_vv u lFl _ (by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hfl))
          hflm.1]
        show some (ValueHOL.val (t.memory FL)) = _; rw [hflm.2]
      rw [ite_word u _ _ _ _ hld]
      cases hon : on
      · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        left; exact hang_stop _
      · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
        exact harm htag (Or.inr hon) hw u rfl rfl rfl rfl rfl rfl udir (by rw [h0] at lt; rw [h0]; exact lt) lg li uo1 uo2 ufr
  · simp only [bw, htag, ↓reduceIte, ne_eq, not_true_eq_false]
    left; exact hang_stop _

end

/-- A level table's derived record as a pair: hash, and the parameter bit. -/
def dWL (d : LDer) : BitVec 64 × BitVec 64 := (d.hash.toBitVec, if d.hasParam then 1 else 0)

theorem dWL_default : dWL default = (0, 0) := rfl

open Enc in
/-- The level store in memory: its scratch flag word, and its ten tables (kinds 3–7). -/
structure LRep {σ : Type} (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : LStore) : Prop where
  fl : t.memaddrs FL ∧ t.memory FL = .word (if st.scratchOn then 1 else 0)
  pz : TabAt t L 3 0 encZero dWL st.pers.zeros (mkN LTag.zero 0)
  ps : TabAt t L 4 0 encSucc dWL st.pers.succs (mkN LTag.succ 0)
  pm : TabAt t L 5 0 encBinL dWL st.pers.maxs (mkN LTag.max 0)
  pi : TabAt t L 6 0 encBinL dWL st.pers.imaxs (mkN LTag.imax 0)
  pp : TabAt t L 7 0 encParam dWL st.pers.params (mkN LTag.param 0)
  sz : TabAt t L 3 1 encZero dWL st.scr.zeros (mkN LTag.zero 1)
  ss : TabAt t L 4 1 encSucc dWL st.scr.succs (mkN LTag.succ 1)
  sm : TabAt t L 5 1 encBinL dWL st.scr.maxs (mkN LTag.max 1)
  si : TabAt t L 6 1 encBinL dWL st.scr.imaxs (mkN LTag.imax 1)
  sp : TabAt t L 7 1 encParam dWL st.scr.params (mkN LTag.param 1)

section
variable {σ : Type}

theorem lDerived_spec (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : LStore)
    (hR : LRep t L FL st) (i : LIdx)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    DRes t (dWL (st.derived i)) (evaluateHOLFiniteState t (storeDerived 3 5)) := by
  have hidx : i.idxNat < 2 ^ 30 := by
    simp only [Idx.idxNat, Idx.index]; split <;> simp [UInt32.toNat_mod] <;> omega
  have hz : ∀ (lt : LTables), (i.tag.toNat < 5 → False) → lt.derAt i = default := by
    intro lt hn; simp only [LTables.derAt, beq_iff_eq]
    have : ∀ m : Nat, m < 5 → i.tag ≠ UInt32.ofNat m := fun m hm h => hn (by rw [h]; simp; omega)
    have n0 : i.tag ≠ LTag.zero := this 0 (by decide)
    have n1 : i.tag ≠ LTag.succ := this 1 (by decide)
    have n2 : i.tag ≠ LTag.max := this 2 (by decide)
    have n3 : i.tag ≠ LTag.imax := this 3 (by decide)
    have n4 : i.tag ≠ LTag.param := this 4 (by decide)
    rw [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4]
  apply storeDerived_gen t L FL st.scratchOn 3 5 (by decide) i _ hh hdir hfl hR.fl ht hg hi h1 h2
  · intro hd
    rcases hd with hd | ⟨h0, hon⟩
    · have : st.derived i = default := by
        simp only [LStore.derived]; split
        · exact hz _ (by omega)
        · split
          · exact hz _ (by omega)
          · rfl
      rw [this]; rfl
    · have hnp : ¬ i.isPersistent = true := by
        simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
      have : st.derived i = default := by simp only [LStore.derived]; rw [ite_eq_right hnp, hon]; rfl
      rw [this]; rfl
  · intro htag hlive u um ud uc ug uta uck udir udt udg udi uo1 uo2 ufr
    -- the tier's tables
    have pick : ∃ (tr : UInt32) (lt : LTables), st.derived i = lt.derAt i ∧
        TabAt t L 3 i.tier.toNat Enc.encZero dWL lt.zeros (mkN LTag.zero tr) ∧
        TabAt t L 4 i.tier.toNat Enc.encSucc dWL lt.succs (mkN LTag.succ tr) ∧
        TabAt t L 5 i.tier.toNat Enc.encBinL dWL lt.maxs (mkN LTag.max tr) ∧
        TabAt t L 6 i.tier.toNat Enc.encBinL dWL lt.imaxs (mkN LTag.imax tr) ∧
        TabAt t L 7 i.tier.toNat Enc.encParam dWL lt.params (mkN LTag.param tr) := by
      have htl := Idx.tier_lt i
      rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
      · have e0 : i.tier = 0 := UInt32.toNat_inj.mp (by rw [h0]; rfl)
        refine ⟨0, st.pers, ?_, ?_⟩
        · simp only [LStore.derived, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · rw [h0]; exact ⟨hR.pz, hR.ps, hR.pm, hR.pi, hR.pp⟩
      · have hnp : ¬ i.isPersistent = true := by
          simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
        have hon : st.scratchOn = true := by rcases hlive with h | h; omega; exact h
        refine ⟨1, st.scr, ?_, ?_⟩
        · simp only [LStore.derived]; rw [ite_eq_right hnp, hon]; rfl
        · rw [h0]; exact ⟨hR.sz, hR.ss, hR.sm, hR.si, hR.sp⟩
    obtain ⟨tr, lt, hdl, hZ, hS, hM, hI, hP⟩ := pick
    rw [hdl]
    have htl := Idx.tier_lt i
    obtain ⟨m, hm, hmt⟩ := tag_cases i 5 htag
    have hgm : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 m))) := by
      rw [show (BitVec.ofNat 64 m) = BitVec.ofNat 64 i.tag.toNat by rw [hmt]; simp; rw [Nat.mod_eq_of_lt (by omega)]]
      exact udg
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
    · have e : lt.derAt i = lt.zeros.derAt i.idxNat := by simp [LTables.derAt, hmt, LTag.zero]
      rw [e]; exact readAt t u L 3 0 _ _ Enc.encZero dWL rfl _ _ (tabAt_eq hZ um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : lt.derAt i = lt.succs.derAt i.idxNat := by simp [LTables.derAt, hmt, LTag.zero, LTag.succ]
      rw [e]; exact readAt t u L 3 1 _ _ Enc.encSucc dWL rfl _ _ (tabAt_eq hS um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : lt.derAt i = lt.maxs.derAt i.idxNat := by simp [LTables.derAt, hmt, LTag.zero, LTag.succ, LTag.max]
      rw [e]; exact readAt t u L 3 2 _ _ Enc.encBinL dWL rfl _ _ (tabAt_eq hM um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : lt.derAt i = lt.imaxs.derAt i.idxNat := by
        simp [LTables.derAt, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax]
      rw [e]; exact readAt t u L 3 3 _ _ Enc.encBinL dWL rfl _ _ (tabAt_eq hI um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : lt.derAt i = lt.params.derAt i.idxNat := by
        simp [LTables.derAt, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param]
      rw [e]; exact readAt t u L 3 4 _ _ Enc.encParam dWL rfl _ _ (tabAt_eq hP um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)

end

open Enc in
/-- The level-list store in memory (kind 8). -/
structure LsRep {σ : Type} (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : LsStore) : Prop where
  fl : t.memaddrs FL ∧ t.memory FL = .word (if st.scratchOn then 1 else 0)
  pl : TabAt t L 8 0 encList dWL st.pers.lists (mkN LsTag.list 0)
  sl : TabAt t L 8 1 encList dWL st.scr.lists (mkN LsTag.list 1)

/-- The literal table's probe hash: a `Nat` literal's is `finW` of its Lean hash (`litHash` computes it while
copying the limbs), a string or byte array literal's the default `hashW` of its key. -/
def khLit (x : ConRon.Arena.LitNode) : BitVec 64 :=
  match x.l with
  | .natVal n => finW (foldW (ConPanqueque.Hash.natWords n)).toBitVec
  | .strVal s => hashW (Enc.encLit ⟨.strVal s⟩)
  | .byteArrayVal b => hashW (Enc.encLit ⟨.byteArrayVal b⟩)

open Enc in
/-- The expression store in memory (kinds 9–18). -/
structure ERep {σ : Type} (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : EStore) : Prop where
  fl : t.memaddrs FL ∧ t.memory FL = .word (if st.scratchOn then 1 else 0)
  p0 : TabAt t L 9 0 encBVar dWN st.pers.bvars (mkN ETag.bvar 0)
  p1 : TabAt t L 10 0 encFVar dWN st.pers.fvars (mkN ETag.fvar 0)
  p2 : TabAt t L 11 0 encSort dWN st.pers.sorts (mkN ETag.sort 0)
  p3 : TabAt t L 12 0 encConst dWN st.pers.consts (mkN ETag.const 0)
  p4 : TabAtW t L 13 0 encApp dWN st.pers.apps (mkW 0)
  p5 : TabAt t L 14 0 encBind dWN st.pers.lams (mkN ETag.lam 0)
  p6 : TabAt t L 15 0 encBind dWN st.pers.foralls (mkN ETag.forallE 0)
  p7 : TabAt t L 16 0 encLet dWN st.pers.lets (mkN ETag.letE 0)
  p8 : TabAt t L 17 0 encLit dWN st.pers.lits (mkN ETag.lit 0) khLit
  p9 : TabAt t L 18 0 encProj dWN st.pers.projs (mkN ETag.proj 0)
  s0 : TabAt t L 9 1 encBVar dWN st.scr.bvars (mkN ETag.bvar 1)
  s1 : TabAt t L 10 1 encFVar dWN st.scr.fvars (mkN ETag.fvar 1)
  s2 : TabAt t L 11 1 encSort dWN st.scr.sorts (mkN ETag.sort 1)
  s3 : TabAt t L 12 1 encConst dWN st.scr.consts (mkN ETag.const 1)
  s4 : TabAtW t L 13 1 encApp dWN st.scr.apps (mkW 1)
  s5 : TabAt t L 14 1 encBind dWN st.scr.lams (mkN ETag.lam 1)
  s6 : TabAt t L 15 1 encBind dWN st.scr.foralls (mkN ETag.forallE 1)
  s7 : TabAt t L 16 1 encLet dWN st.scr.lets (mkN ETag.letE 1)
  s8 : TabAt t L 17 1 encLit dWN st.scr.lits (mkN ETag.lit 1) khLit
  s9 : TabAt t L 18 1 encProj dWN st.scr.projs (mkN ETag.proj 1)

section
variable {σ : Type}

theorem lsDerived_spec (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : LsStore)
    (hR : LsRep t L FL st) (i : LsIdx)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    DRes t (dWL (st.derived i)) (evaluateHOLFiniteState t (storeDerived 8 1)) := by
  have hidx : i.idxNat < 2 ^ 30 := by
    simp only [Idx.idxNat, Idx.index]; split <;> simp [UInt32.toNat_mod] <;> omega
  have hz : ∀ (lt : LsTables), (i.tag.toNat < 1 → False) → lt.derAt i = default := by
    intro lt hn; simp only [LsTables.derAt, beq_iff_eq]
    have n0 : i.tag ≠ LsTag.list := fun h => hn (by rw [h]; decide)
    rw [ite_eq_right n0]
  apply storeDerived_gen t L FL st.scratchOn 8 1 (by decide) i _ hh hdir hfl hR.fl ht hg hi h1 h2
  · intro hd
    rcases hd with hd | ⟨h0, hon⟩
    · have : st.derived i = default := by
        simp only [LsStore.derived]; split
        · exact hz _ (by omega)
        · split
          · exact hz _ (by omega)
          · rfl
      rw [this]; rfl
    · have hnp : ¬ i.isPersistent = true := by
        simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
      have : st.derived i = default := by simp only [LsStore.derived]; rw [ite_eq_right hnp, hon]; rfl
      rw [this]; rfl
  · intro htag hlive u um ud uc ug uta uck udir udt udg udi uo1 uo2 ufr
    have pick : ∃ (tr : UInt32) (lt : LsTables), st.derived i = lt.derAt i ∧
        TabAt t L 8 i.tier.toNat Enc.encList dWL lt.lists (mkN LsTag.list tr) := by
      have htl := Idx.tier_lt i
      rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
      · have e0 : i.tier = 0 := UInt32.toNat_inj.mp (by rw [h0]; rfl)
        refine ⟨0, st.pers, ?_, by rw [h0]; exact hR.pl⟩
        simp only [LsStore.derived, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
      · have hnp : ¬ i.isPersistent = true := by
          simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
        have hon : st.scratchOn = true := by rcases hlive with h | h; omega; exact h
        refine ⟨1, st.scr, ?_, by rw [h0]; exact hR.sl⟩
        simp only [LsStore.derived]; rw [ite_eq_right hnp, hon]; rfl
    obtain ⟨tr, lt, hdl, hL⟩ := pick
    rw [hdl]
    have htl := Idx.tier_lt i
    have hm0 : i.tag = LsTag.list := UInt32.toNat_inj.mp (by simp [LsTag.list]; omega)
    have hgm : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 0))) := by
      rw [show (BitVec.ofNat 64 0) = BitVec.ofNat 64 i.tag.toNat by rw [hm0]; rfl]; exact udg
    have e : lt.derAt i = lt.lists.derAt i.idxNat := by simp [LsTables.derAt, hm0]
    rw [e]; exact readAt t u L 8 0 _ _ Enc.encList dWL rfl _ _ (tabAt_eq hL um ud) htl (by decide) hidx udir udt
      hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)

end

section
variable {σ : Type}

theorem eDerived_spec (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : EStore)
    (hR : ERep t L FL st) (i : EIdx)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    DRes t (dWN (st.derived i)) (evaluateHOLFiniteState t (storeDerived 9 10)) := by
  have hidx : i.idxNat < 2 ^ 30 := by
    simp only [Idx.idxNat, Idx.index]; split <;> simp [UInt32.toNat_mod] <;> omega
  have hz : ∀ (et : ETables), (i.tag.toNat < 10 → False) → et.derAt i = 0 := by
    intro et hn; simp only [ETables.derAt, beq_iff_eq]
    have : ∀ m : Nat, m < 10 → i.tag ≠ UInt32.ofNat m := fun m hm h => hn (by rw [h]; simp; omega)
    have n0 : i.tag ≠ ETag.bvar := this 0 (by decide)
    have n1 : i.tag ≠ ETag.fvar := this 1 (by decide)
    have n2 : i.tag ≠ ETag.sort := this 2 (by decide)
    have n3 : i.tag ≠ ETag.const := this 3 (by decide)
    have n4 : i.tag ≠ ETag.app := this 4 (by decide)
    have n5 : i.tag ≠ ETag.lam := this 5 (by decide)
    have n6 : i.tag ≠ ETag.forallE := this 6 (by decide)
    have n7 : i.tag ≠ ETag.letE := this 7 (by decide)
    have n8 : i.tag ≠ ETag.lit := this 8 (by decide)
    have n9 : i.tag ≠ ETag.proj := this 9 (by decide)
    rw [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6, ite_eq_right n7, ite_eq_right n8, ite_eq_right n9]
  apply storeDerived_gen t L FL st.scratchOn 9 10 (by decide) i _ hh hdir hfl hR.fl ht hg hi h1 h2
  · intro hd
    rcases hd with hd | ⟨h0, hon⟩
    · have : st.derived i = 0 := by
        simp only [EStore.derived]; split
        · exact hz _ (by omega)
        · split
          · exact hz _ (by omega)
          · rfl
      rw [this]; rfl
    · have hnp : ¬ i.isPersistent = true := by
        simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
      have : st.derived i = 0 := by simp only [EStore.derived]; rw [ite_eq_right hnp, hon]; rfl
      rw [this]; rfl
  · intro htag hlive u um ud uc ug uta uck udir udt udg udi uo1 uo2 ufr
    have pick : ∃ (tr : UInt32) (et : ETables), st.derived i = et.derAt i ∧
        TabAt t L 9 i.tier.toNat Enc.encBVar dWN et.bvars (mkN ETag.bvar tr) ∧
        TabAt t L 10 i.tier.toNat Enc.encFVar dWN et.fvars (mkN ETag.fvar tr) ∧
        TabAt t L 11 i.tier.toNat Enc.encSort dWN et.sorts (mkN ETag.sort tr) ∧
        TabAt t L 12 i.tier.toNat Enc.encConst dWN et.consts (mkN ETag.const tr) ∧
        TabAtW t L 13 i.tier.toNat Enc.encApp dWN et.apps (mkW tr) ∧
        TabAt t L 14 i.tier.toNat Enc.encBind dWN et.lams (mkN ETag.lam tr) ∧
        TabAt t L 15 i.tier.toNat Enc.encBind dWN et.foralls (mkN ETag.forallE tr) ∧
        TabAt t L 16 i.tier.toNat Enc.encLet dWN et.lets (mkN ETag.letE tr) ∧
        TabAt t L 17 i.tier.toNat Enc.encLit dWN et.lits (mkN ETag.lit tr) khLit ∧
        TabAt t L 18 i.tier.toNat Enc.encProj dWN et.projs (mkN ETag.proj tr) := by
      have htl := Idx.tier_lt i
      rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
      · have e0 : i.tier = 0 := UInt32.toNat_inj.mp (by rw [h0]; rfl)
        refine ⟨0, st.pers, ?_, ?_⟩
        · simp only [EStore.derived, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · rw [h0]; exact ⟨hR.p0, hR.p1, hR.p2, hR.p3, hR.p4, hR.p5, hR.p6, hR.p7, hR.p8, hR.p9⟩
      · have hnp : ¬ i.isPersistent = true := by
          simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
        have hon : st.scratchOn = true := by rcases hlive with h | h; omega; exact h
        refine ⟨1, st.scr, ?_, ?_⟩
        · simp only [EStore.derived]; rw [ite_eq_right hnp, hon]; rfl
        · rw [h0]; exact ⟨hR.s0, hR.s1, hR.s2, hR.s3, hR.s4, hR.s5, hR.s6, hR.s7, hR.s8, hR.s9⟩
    obtain ⟨tr, et, hdl, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9⟩ := pick
    rw [hdl]
    have htl := Idx.tier_lt i
    obtain ⟨m, hm, hmt⟩ := tag_cases i 10 htag
    have hgm : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 m))) := by
      rw [show (BitVec.ofNat 64 m) = BitVec.ofNat 64 i.tag.toNat by rw [hmt]; simp; rw [Nat.mod_eq_of_lt (by omega)]]
      exact udg
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e : et.derAt i = et.bvars.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAt t u L 9 0 _ _ Enc.encBVar dWN rfl _ _ (tabAt_eq hT0 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : et.derAt i = et.fvars.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAt t u L 9 1 _ _ Enc.encFVar dWN rfl _ _ (tabAt_eq hT1 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : et.derAt i = et.sorts.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAt t u L 9 2 _ _ Enc.encSort dWN rfl _ _ (tabAt_eq hT2 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : et.derAt i = et.consts.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAt t u L 9 3 _ _ Enc.encConst dWN rfl _ _ (tabAt_eq hT3 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : et.derAt i = et.apps.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAtA t u L 9 4 _ _ rfl rfl Enc.encApp dWN rfl _ _ (tabAtW_eq hT4 um ud) htl hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr
    · have e : et.derAt i = et.lams.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAt t u L 9 5 _ _ Enc.encBind dWN rfl _ _ (tabAt_eq hT5 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : et.derAt i = et.foralls.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAt t u L 9 6 _ _ Enc.encBind dWN rfl _ _ (tabAt_eq hT6 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : et.derAt i = et.lets.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAt t u L 9 7 _ _ Enc.encLet dWN rfl _ _ (tabAt_eq hT7 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : et.derAt i = et.lits.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAt t u L 9 8 _ _ Enc.encLit dWN rfl _ _ (tabAt_eq hT8 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)
    · have e : et.derAt i = et.projs.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]; exact readAt t u L 9 9 _ _ Enc.encProj dWN rfl _ _ (tabAt_eq hT9 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide)

end




theorem wideBit_iff {k : IdxKind} (i : Idx k) : (Enc.idxW i >>> (30 : Nat)) &&& 1 ≠ 0 ↔ i.isWide = true := by
  have hw : (Enc.idxW i).toNat = i.word.toNat := by simp [Enc.idxW]
  have hlt : i.word.toNat < 2 ^ 32 := i.word.toNat_lt
  have e1 : ((Enc.idxW i >>> (30 : Nat)) &&& 1 ≠ 0) ↔ i.word.toNat / 1073741824 % 2 = 1 := by
    rw [Ne, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, hw, Nat.shiftRight_eq_div_pow]
    have e : (1 : BitVec 64).toNat = 2 ^ 1 - 1 := rfl
    rw [e, Nat.and_two_pow_sub_one_eq_mod]; simp
  rw [e1]
  simp only [Idx.isWide, beq_iff_eq]
  constructor
  · intro h; apply UInt32.toNat_inj.mp; simp [UInt32.toNat_div, UInt32.toNat_mod]; omega
  · intro h; have := congrArg UInt32.toNat h; simp [UInt32.toNat_div, UInt32.toNat_mod] at this; omega

section
variable {σ : Type}

theorem eDerivedC_spec (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : EStore)
    (hR : ERep t L FL st) (i : EIdx)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState t (storeDerivedC 9 10 badE)).1 ∨
      ((st.view i).isSome = true ∧ DRes t (dWN (st.derived i)) (evaluateHOLFiniteState t (storeDerivedC 9 10 badE))) := by
  have hidx : i.idxNat < 2 ^ 30 := by
    simp only [Idx.idxNat, Idx.index]; split <;> simp [UInt32.toNat_mod] <;> omega
  refine storeDerivedC_gen t L FL st.scratchOn 9 10 (by decide) i _ _ (i.tag.toNat = 4 → i.isWide = true) badE (bw (i.tag.toNat = 4) &&& bw (i.isWide = false)) hh hdir hfl hR.fl ht hg hi h1 h2
    ?_ ?_ ?_
  · -- the shape test's value
    intro u hg' hh'
    unfold badE
    rw [eval_and2' u _ _ _ _ (ConsLoop.eval_cmp_of u .equal _ _ _ _ (eval_vv u lDg _ hg') (eval_const u _))
      (ConsLoop.eval_cmp_of u .equal _ _ _ _ (eval_and2' u _ _ _ _ (eval_shr u _ _ _ (eval_vv u lDh _ hh') (by decide))
        (eval_const u 1)) (eval_const u _))]
    have tw : i.tag.toNat < 2 ^ 32 := i.tag.toNat_lt
    have e4 : (BitVec.ofNat 64 i.tag.toNat = 4) ↔ i.tag.toNat = 4 := ⟨fun e => by
      have := congrArg BitVec.toNat e; simp at this; omega, fun e => by rw [e]; rfl⟩
    have ew := wideBit_iff i
    by_cases h4 : i.tag.toNat = 4 <;> by_cases hw : i.isWide = true <;>
      simp_all [bw, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
  · intro h h4; cases hw : i.isWide
    · simp [bw, h4, hw] at h
    · rfl
  · intro htag hlive hw u um ud uc ug uta uck udir udt udg udi uo1 uo2 ufr
    have pick : ∃ (tr : UInt32) (et : ETables), st.derived i = et.derAt i ∧ st.view i = et.get i ∧
        TabAt t L 9 i.tier.toNat Enc.encBVar dWN et.bvars (mkN ETag.bvar tr) ∧
        TabAt t L 10 i.tier.toNat Enc.encFVar dWN et.fvars (mkN ETag.fvar tr) ∧
        TabAt t L 11 i.tier.toNat Enc.encSort dWN et.sorts (mkN ETag.sort tr) ∧
        TabAt t L 12 i.tier.toNat Enc.encConst dWN et.consts (mkN ETag.const tr) ∧
        TabAtW t L 13 i.tier.toNat Enc.encApp dWN et.apps (mkW tr) ∧
        TabAt t L 14 i.tier.toNat Enc.encBind dWN et.lams (mkN ETag.lam tr) ∧
        TabAt t L 15 i.tier.toNat Enc.encBind dWN et.foralls (mkN ETag.forallE tr) ∧
        TabAt t L 16 i.tier.toNat Enc.encLet dWN et.lets (mkN ETag.letE tr) ∧
        TabAt t L 17 i.tier.toNat Enc.encLit dWN et.lits (mkN ETag.lit tr) khLit ∧
        TabAt t L 18 i.tier.toNat Enc.encProj dWN et.projs (mkN ETag.proj tr) := by
      have htl := Idx.tier_lt i
      rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
      · have e0 : i.tier = 0 := UInt32.toNat_inj.mp (by rw [h0]; rfl)
        refine ⟨0, st.pers, ?_, ?_, ?_⟩
        · simp only [EStore.derived, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · simp only [EStore.view, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · rw [h0]; exact ⟨hR.p0, hR.p1, hR.p2, hR.p3, hR.p4, hR.p5, hR.p6, hR.p7, hR.p8, hR.p9⟩
      · have hnp : ¬ i.isPersistent = true := by
          simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
        have hon : st.scratchOn = true := by rcases hlive with h | h; omega; exact h
        refine ⟨1, st.scr, ?_, ?_, ?_⟩
        · simp only [EStore.derived]; rw [ite_eq_right hnp, hon]; rfl
        · simp only [EStore.view]; rw [ite_eq_right hnp, hon]; rfl
        · rw [h0]; exact ⟨hR.s0, hR.s1, hR.s2, hR.s3, hR.s4, hR.s5, hR.s6, hR.s7, hR.s8, hR.s9⟩
    obtain ⟨tr, et, hdl, hvw, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9⟩ := pick
    rw [hdl]
    have htl := Idx.tier_lt i
    obtain ⟨m, hm, hmt⟩ := tag_cases i 10 htag
    have hgm : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 m))) := by
      rw [show (BitVec.ofNat 64 m) = BitVec.ofNat 64 i.tag.toNat by rw [hmt]; simp; rw [Nat.mod_eq_of_lt (by omega)]]
      exact udg
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e : et.derAt i = et.bvars.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtC t u L 9 0 _ _ Enc.encBVar dWN rfl _ _ (tabAt_eq hT0 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.fvars.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtC t u L 9 1 _ _ Enc.encFVar dWN rfl _ _ (tabAt_eq hT1 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.sorts.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtC t u L 9 2 _ _ Enc.encSort dWN rfl _ _ (tabAt_eq hT2 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.consts.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtC t u L 9 3 _ _ Enc.encConst dWN rfl _ _ (tabAt_eq hT3 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.apps.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtCA t u L 9 4 _ _ rfl rfl Enc.encApp dWN rfl _ _ (tabAtW_eq hT4 um ud) htl hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt, hw (by rw [hmt]; rfl)]
    · have e : et.derAt i = et.lams.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtC t u L 9 5 _ _ Enc.encBind dWN rfl _ _ (tabAt_eq hT5 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.foralls.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtC t u L 9 6 _ _ Enc.encBind dWN rfl _ _ (tabAt_eq hT6 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.lets.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtC t u L 9 7 _ _ Enc.encLet dWN rfl _ _ (tabAt_eq hT7 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.lits.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtC t u L 9 8 _ _ Enc.encLit dWN rfl _ _ (tabAt_eq hT8 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.projs.derAt i.idxNat := by simp [ETables.derAt, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      rw [e]
      rcases readAtC t u L 9 9 _ _ Enc.encProj dWN rfl _ _ (tabAt_eq hT9 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [ETables.get, hmt, ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj, Tbl.node?, Array.getElem?_eq_getElem hlt]

theorem lDerivedC_spec (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : LStore)
    (hR : LRep t L FL st) (i : LIdx)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState t (storeDerivedC 3 5 badL)).1 ∨
      ((st.view i).isSome = true ∧ DRes t (dWL (st.derived i)) (evaluateHOLFiniteState t (storeDerivedC 3 5 badL))) := by
  have hidx : i.idxNat < 2 ^ 30 := by
    simp only [Idx.idxNat, Idx.index]; split <;> simp [UInt32.toNat_mod] <;> omega
  refine storeDerivedC_gen t L FL st.scratchOn 3 5 (by decide) i _ _ (i.isWide = false) badL ((Enc.idxW i >>> (30 : Nat)) &&& 1) hh hdir hfl hR.fl ht hg hi h1 h2
    ?_ ?_ ?_
  · -- the shape test's value
    intro u hg' hh'
    unfold badL
    exact eval_and2' u _ _ _ _ (eval_shr u _ _ _ (eval_vv u lDh _ hh') (by decide)) (eval_const u 1)
  · intro h; cases e : i.isWide
    · rfl
    · exact absurd h ((wideBit_iff i).mpr e)
  · intro htag hlive hw u um ud uc ug uta uck udir udt udg udi uo1 uo2 ufr
    have pick : ∃ (tr : UInt32) (et : LTables), st.derived i = et.derAt i ∧ st.view i = et.get i ∧
        TabAt t L 3 i.tier.toNat Enc.encZero dWL et.zeros (mkN LTag.zero tr) ∧
        TabAt t L 4 i.tier.toNat Enc.encSucc dWL et.succs (mkN LTag.succ tr) ∧
        TabAt t L 5 i.tier.toNat Enc.encBinL dWL et.maxs (mkN LTag.max tr) ∧
        TabAt t L 6 i.tier.toNat Enc.encBinL dWL et.imaxs (mkN LTag.imax tr) ∧
        TabAt t L 7 i.tier.toNat Enc.encParam dWL et.params (mkN LTag.param tr) := by
      have htl := Idx.tier_lt i
      rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
      · have e0 : i.tier = 0 := UInt32.toNat_inj.mp (by rw [h0]; rfl)
        refine ⟨0, st.pers, ?_, ?_, ?_⟩
        · simp only [LStore.derived, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · simp only [LStore.view, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · rw [h0]; exact ⟨hR.pz, hR.ps, hR.pm, hR.pi, hR.pp⟩
      · have hnp : ¬ i.isPersistent = true := by
          simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
        have hon : st.scratchOn = true := by rcases hlive with h | h; omega; exact h
        refine ⟨1, st.scr, ?_, ?_, ?_⟩
        · simp only [LStore.derived]; rw [ite_eq_right hnp, hon]; rfl
        · simp only [LStore.view]; rw [ite_eq_right hnp, hon]; rfl
        · rw [h0]; exact ⟨hR.sz, hR.ss, hR.sm, hR.si, hR.sp⟩
    obtain ⟨tr, et, hdl, hvw, hT0, hT1, hT2, hT3, hT4⟩ := pick
    rw [hdl]
    have htl := Idx.tier_lt i
    obtain ⟨m, hm, hmt⟩ := tag_cases i 5 htag
    have hgm : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 m))) := by
      rw [show (BitVec.ofNat 64 m) = BitVec.ofNat 64 i.tag.toNat by rw [hmt]; simp; rw [Nat.mod_eq_of_lt (by omega)]]
      exact udg
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
    · have e : et.derAt i = et.zeros.derAt i.idxNat := by simp [LTables.derAt, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param]
      rw [e]
      rcases readAtC t u L 3 0 _ _ Enc.encZero dWL rfl _ _ (tabAt_eq hT0 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [LTables.get, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.succs.derAt i.idxNat := by simp [LTables.derAt, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param]
      rw [e]
      rcases readAtC t u L 3 1 _ _ Enc.encSucc dWL rfl _ _ (tabAt_eq hT1 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [LTables.get, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.maxs.derAt i.idxNat := by simp [LTables.derAt, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param]
      rw [e]
      rcases readAtC t u L 3 2 _ _ Enc.encBinL dWL rfl _ _ (tabAt_eq hT2 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [LTables.get, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.imaxs.derAt i.idxNat := by simp [LTables.derAt, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param]
      rw [e]
      rcases readAtC t u L 3 3 _ _ Enc.encBinL dWL rfl _ _ (tabAt_eq hT3 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [LTables.get, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.params.derAt i.idxNat := by simp [LTables.derAt, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param]
      rw [e]
      rcases readAtC t u L 3 4 _ _ Enc.encParam dWL rfl _ _ (tabAt_eq hT4 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [LTables.get, hmt, LTag.zero, LTag.succ, LTag.max, LTag.imax, LTag.param, Tbl.node?, Array.getElem?_eq_getElem hlt, hw]

theorem nDerivedC_spec (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : NStore)
    (hR : NRep t L FL st) (i : NIdx)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState t (storeDerivedC 0 3 badN)).1 ∨
      ((st.view i).isSome = true ∧ DRes t (dWN (st.derived i)) (evaluateHOLFiniteState t (storeDerivedC 0 3 badN))) := by
  have hidx : i.idxNat < 2 ^ 30 := by
    simp only [Idx.idxNat, Idx.index]; split <;> simp [UInt32.toNat_mod] <;> omega
  refine storeDerivedC_gen t L FL st.scratchOn 0 3 (by decide) i _ _ True badN 0 hh hdir hfl hR.fl ht hg hi h1 h2
    ?_ ?_ ?_
  · -- the shape test's value
    intro u _ _; rfl
  · intro _; trivial
  · intro htag hlive hw u um ud uc ug uta uck udir udt udg udi uo1 uo2 ufr
    have pick : ∃ (tr : UInt32) (et : NTables), st.derived i = et.derAt i ∧ st.view i = et.get i ∧
        TabAt t L 0 i.tier.toNat Enc.encAnon dWN et.anons (mkN NTag.anonymous tr) ∧
        TabAt t L 1 i.tier.toNat Enc.encStr dWN et.strs (mkN NTag.str tr) ∧
        TabAt t L 2 i.tier.toNat Enc.encNum dWN et.nums (mkN NTag.num tr) := by
      have htl := Idx.tier_lt i
      rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
      · have e0 : i.tier = 0 := UInt32.toNat_inj.mp (by rw [h0]; rfl)
        refine ⟨0, st.pers, ?_, ?_, ?_⟩
        · simp only [NStore.derived, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · simp only [NStore.view, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · rw [h0]; exact ⟨hR.pa, hR.ps, hR.pn⟩
      · have hnp : ¬ i.isPersistent = true := by
          simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
        have hon : st.scratchOn = true := by rcases hlive with h | h; omega; exact h
        refine ⟨1, st.scr, ?_, ?_, ?_⟩
        · simp only [NStore.derived]; rw [ite_eq_right hnp, hon]; rfl
        · simp only [NStore.view]; rw [ite_eq_right hnp, hon]; rfl
        · rw [h0]; exact ⟨hR.sa, hR.ss, hR.sn⟩
    obtain ⟨tr, et, hdl, hvw, hT0, hT1, hT2⟩ := pick
    rw [hdl]
    have htl := Idx.tier_lt i
    obtain ⟨m, hm, hmt⟩ := tag_cases i 3 htag
    have hgm : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 m))) := by
      rw [show (BitVec.ofNat 64 m) = BitVec.ofNat 64 i.tag.toNat by rw [hmt]; simp; rw [Nat.mod_eq_of_lt (by omega)]]
      exact udg
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · have e : et.derAt i = et.anons.derAt i.idxNat := by simp [NTables.derAt, hmt, NTag.anonymous, NTag.str, NTag.num]
      rw [e]
      rcases readAtC t u L 0 0 _ _ Enc.encAnon dWN rfl _ _ (tabAt_eq hT0 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [NTables.get, hmt, NTag.anonymous, NTag.str, NTag.num, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.strs.derAt i.idxNat := by simp [NTables.derAt, hmt, NTag.anonymous, NTag.str, NTag.num]
      rw [e]
      rcases readAtC t u L 0 1 _ _ Enc.encStr dWN rfl _ _ (tabAt_eq hT1 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [NTables.get, hmt, NTag.anonymous, NTag.str, NTag.num, Tbl.node?, Array.getElem?_eq_getElem hlt]
    · have e : et.derAt i = et.nums.derAt i.idxNat := by simp [NTables.derAt, hmt, NTag.anonymous, NTag.str, NTag.num]
      rw [e]
      rcases readAtC t u L 0 2 _ _ Enc.encNum dWN rfl _ _ (tabAt_eq hT2 um ud) htl (by decide) hidx udir udt
        hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
      · exact Or.inl hs
      refine Or.inr ⟨?_, hr⟩
      rw [hvw]; simp [NTables.get, hmt, NTag.anonymous, NTag.str, NTag.num, Tbl.node?, Array.getElem?_eq_getElem hlt]

theorem lsDerivedC_spec (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (st : LsStore)
    (hR : LsRep t L FL st) (i : LsIdx)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lDo1 = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lDo2 = some (.val (.word w))) :
    Stop (evaluateHOLFiniteState t (storeDerivedC 8 1 badN)).1 ∨
      ((st.view i).isSome = true ∧ DRes t (dWL (st.derived i)) (evaluateHOLFiniteState t (storeDerivedC 8 1 badN))) := by
  have hidx : i.idxNat < 2 ^ 30 := by
    simp only [Idx.idxNat, Idx.index]; split <;> simp [UInt32.toNat_mod] <;> omega
  refine storeDerivedC_gen t L FL st.scratchOn 8 1 (by decide) i _ _ True badN 0 hh hdir hfl hR.fl ht hg hi h1 h2
    ?_ ?_ ?_
  · -- the shape test's value
    intro u _ _; rfl
  · intro _; trivial
  · intro htag hlive hw u um ud uc ug uta uck udir udt udg udi uo1 uo2 ufr
    have pick : ∃ (tr : UInt32) (et : LsTables), st.derived i = et.derAt i ∧ st.view i = et.get i ∧
        TabAt t L 8 i.tier.toNat Enc.encList dWL et.lists (mkN LsTag.list tr) := by
      have htl := Idx.tier_lt i
      rcases (by omega : i.tier.toNat = 0 ∨ i.tier.toNat = 1) with h0 | h0
      · have e0 : i.tier = 0 := UInt32.toNat_inj.mp (by rw [h0]; rfl)
        refine ⟨0, st.pers, ?_, ?_, ?_⟩
        · simp only [LsStore.derived, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · simp only [LsStore.view, Idx.isPersistent, beq_iff_eq]; rw [ite_eq_left e0]
        · rw [h0]; exact hR.pl
      · have hnp : ¬ i.isPersistent = true := by
          simp only [Idx.isPersistent, beq_iff_eq]; intro e; rw [e] at h0; simp at h0
        have hon : st.scratchOn = true := by rcases hlive with h | h; omega; exact h
        refine ⟨1, st.scr, ?_, ?_, ?_⟩
        · simp only [LsStore.derived]; rw [ite_eq_right hnp, hon]; rfl
        · simp only [LsStore.view]; rw [ite_eq_right hnp, hon]; rfl
        · rw [h0]; exact hR.sl
    obtain ⟨tr, et, hdl, hvw, hT0⟩ := pick
    rw [hdl]
    have htl := Idx.tier_lt i
    have hm0 : i.tag = LsTag.list := UInt32.toNat_inj.mp (by simp [LsTag.list]; omega)
    have hgm : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 0))) := by
      rw [show (BitVec.ofNat 64 0) = BitVec.ofNat 64 i.tag.toNat by rw [hm0]; rfl]; exact udg
    have e : et.derAt i = et.lists.derAt i.idxNat := by simp [LsTables.derAt, hm0]
    rw [e]
    rcases readAtC t u L 8 0 _ _ Enc.encList dWL rfl _ _ (tabAt_eq hT0 um ud) htl (by decide) hidx udir udt
      hgm udi uo1 uo2 um ud uc ug uta uck ufr (by decide) with hs | ⟨hlt, hr⟩
    · exact Or.inl hs
    refine Or.inr ⟨?_, hr⟩
    rw [hvw]; simp [LsTables.get, hm0, Tbl.node?, Array.getElem?_eq_getElem hlt]

end

end ConPanqueque.V
