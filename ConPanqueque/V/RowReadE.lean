import ConPanqueque.V.RowRead
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.ConsTbl
open ConRon.Arena

/-!
# Reading an expression row, with packed app keys

`rowReadG g rpSet` is `rowRead g` with the key-pointer assignment `rpSet` as a parameter; `RpOK` is what
it must do (set `rp` to the row's key pointer). `rpSetE`: for an app row (`dg = 4`) the pointer is computed
from the packed keys, `top − ((cnt − di) << 5) = KH + 32·di` (`KA`), saving a dependent load; other rows
load it. `storeRowG` is `storeRow` with the row reader as a parameter, `rowAtE_spec` the expression
store's `rowAt_spec`.
-/

namespace ConPanqueque.V

/-- What a key-pointer assignment must do inside `rowReadG`: at a valid index, set `rp` to the row's
key pointer. -/
def RpOK {σ : Type} (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (n i : Nat) (rpSet : ProgHOL 64) : Prop :=
  ∀ (s : PanSemStateFiniteExact 64 σ) (P w : BitVec 64), s.memory = t.memory → s.memaddrs = t.memaddrs →
    s.locals.lookup lDr = some (.val (.word g.R)) → s.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 i))) →
    s.locals.lookup lDc = some (.val (.word g.C)) → s.locals.lookup lDn = some (.val (.word (BitVec.ofNat 64 n))) →
    s.locals.lookup lRp = some (.val (.word w)) →
    (∀ y, y ≠ lDc → y ≠ lDr → y ≠ lDn → s.locals.lookup y = t.locals.lookup y) →
    i < n → t.memaddrs (g.R + BitVec.ofNat 64 (16 * i)) → t.memory (g.R + BitVec.ofNat 64 (16 * i)) = .word P →
    evaluateHOLFiniteState s rpSet = (none, setVarHOLFinite lRp (.val (.word P)) s)

def rowReadG (g : MlS) (rpSet : ProgHOL 64) : ProgHOL 64 :=
  .dec lDc .one (ldwV g 3) (.dec lDr .one (ldwV g 1) (.dec lDn .one (.load .one (vv lDc))
   (.ite (.cmp .lower (vv lDi) (vv lDn))
     (.seq rpSet
       (.assign .local lRn (.load .one (.op .add [vv lDr, .shift .lsl (vv lDi) (.const 4), .const 8]))))
     hang)))

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

theorem rowReadG_spec (t : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (dW : δ → BitVec 64 × BitVec 64)
    (g : VGeo) (tb : Tbl α ι δ) (rows : List α) (ders : List (BitVec 64 × BitVec 64))
    (slots : List Nat) (hu : Nat) (mkI : Nat → ι) (G base : BitVec 64) (gn : MlS) (i : Nat)
    (hR : TierRepV t enc dW g tb rows ders slots hu mkI kh) (hd : DescV t G g base) (hcap : g.cap < 2 ^ 30)
    (hg : t.locals.lookup gn = some (.val (.word G))) (hgn : gn ≠ lDc ∧ gn ≠ lDr)
    (hi : t.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 i)))) (hil : i < 2 ^ 60)
    (h1 : ∃ w, t.locals.lookup lRp = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lRn = some (.val (.word w)))
    (rpSet : ProgHOL 64) (hrp : RpOK t g rows.length i rpSet) :
    Stop (evaluateHOLFiniteState t (rowReadG gn rpSet)).1 ∨ ∃ (hil : i < rows.length) (L : HolFiniteMapExact MlS (ValueHOL 64)) (P : BitVec 64),
      evaluateHOLFiniteState t (rowReadG gn rpSet) = (none, { t with locals := L }) ∧
      L.lookup lRp = some (.val (.word P)) ∧
      L.lookup lRn = some (.val (.word (BitVec.ofNat 64 (enc rows[i]).length))) ∧
      Words t P (enc rows[i]) ∧ (enc rows[i]).length < 2 ^ 61 ∧
      ∀ y, y ≠ lRp → y ≠ lRn → L.lookup y = t.locals.lookup y := by
  obtain ⟨n1, n2⟩ := hgn
  obtain ⟨w1, hw1⟩ := h1
  obtain ⟨w2, hw2⟩ := h2
  obtain ⟨b', hT⟩ := hR.vtL
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have lC : g.C.toNat + 16 ≤ g.S.toNat := hT.layC
  have hle : rows.length ≤ g.cap := hT.le
  have evd : ∀ (s : PanSemStateFiniteExact 64 σ) (k : Nat) (hk : k < 8), s.locals.lookup gn = some (.val (.word G)) →
      s.memory = t.memory → s.memaddrs = t.memaddrs →
      @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a)) (ldwV gn k) =
        some (.val (.word ((descV g base)[k]'(by simp [descV]; omega)))) := by
    intro s k hk e1 e2 e3
    rw [ldwV, eval_load_word s _ _ (eval_add2 s _ _ _ _ (eval_vv s gn _ e1) (eval_const s _))
      (by rw [e3]; exact (hd k hk).1), e2, (hd k hk).2]
  unfold rowReadG
  have D1 : @evalHOLExact 64 σ _ t.toExact (fun a => Classical.propDecidable (t.memaddrs a)) (ldwV gn 3) =
      some (.val (.word g.C)) := by rw [evd t 3 (by decide) hg rfl rfl]; rfl
  let t1 := setVarHOLFinite lDc (.val (.word g.C)) t
  have D2 : @evalHOLExact 64 σ _ t1.toExact (fun a => Classical.propDecidable (t1.memaddrs a)) (ldwV gn 1) =
      some (.val (.word g.R)) := by rw [evd t1 1 (by decide) (by lk [t1]; exact hg) rfl rfl]; rfl
  let t2 := setVarHOLFinite lDr (.val (.word g.R)) t1
  have hcn : @evalHOLExact 64 σ _ t2.toExact (fun a => Classical.propDecidable (t2.memaddrs a))
      (.load .one (vv lDc)) = some (.val (.word (BitVec.ofNat 64 rows.length))) := by
    rw [eval_load_word t2 _ _ (eval_vv t2 lDc _ (by lk [t2, t1])) hT.cnt.1]
    show some (ValueHOL.val (t.memory _)) = _; rw [hT.cnt.2]
  let t3 := setVarHOLFinite lDn (.val (.word (BitVec.ofNat 64 rows.length))) t2
  have hcmp : @evalHOLExact 64 σ _ t3.toExact (fun a => Classical.propDecidable (t3.memaddrs a))
      (.cmp .lower (vv lDi) (vv lDn)) = some (.val (.word (bw (i < rows.length)))) := by
    rw [ConsLoop.eval_cmp_of t3 .lower _ _ _ _ (eval_vv t3 lDi _ (by lk [t3, t2, t1]; exact hi))
      (eval_vv t3 lDn _ (lookup_setVar_same _ _ _))]
    have e : (BitVec.ofNat 64 i < BitVec.ofNat 64 rows.length) ↔ i < rows.length := by
      rw [BitVec.lt_def, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    by_cases h : i < rows.length
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, e.mpr h]
    · have : ¬ BitVec.ofNat 64 i < BitVec.ofNat 64 rows.length := fun x => h (e.mp x)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  by_cases h : i < rows.length
  · right
    refine ⟨h, ?_⟩
    rw [dec_word_eq t lDc _ g.C _ D1, dec_word_eq t1 lDr _ g.R _ D2, dec_word_eq t2 lDn _ _ _ hcn, ite_word t3 _ _ _ _ hcmp]
    simp only [bw, h, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    obtain ⟨P, a1, a2, a3, a4, a5, _, _⟩ := hT.row i h
    have s4 : BitVec.ofNat 64 i <<< (4 : BitVec 64).toNat = BitVec.ofNat 64 (16 * i) := by
      rw [show (4 : BitVec 64).toNat = 4 from rfl, shl_ofNat _ _ (by omega)]
    rw [seq_normal _ (hrp t3 P w1 rfl rfl (by lk [t3, t2]) (by lk [t3, t2, t1]; exact hi) (by lk [t3, t2, t1])
      (lookup_setVar_same _ _ _) (by lk [t3, t2, t1]; exact hw1)
      (fun y y1 y2 y3 => by lk [t3, t2, t1]) h a1 a3)]
    let t4 := setVarHOLFinite lRp (.val (.word P)) t3
    rw [ConsLoop.assign_local t4 lRn _ (BitVec.ofNat 64 (enc rows[i]).length) w2
      (by rw [eval_load_word t4 _ _ (eval_add3 t4 _ _ _ _ _ _ (eval_vv t4 lDr (.val (.word g.R)) (by lk [t4, t3, t2]))
            (eval_shl t4 _ _ _ (eval_vv t4 lDi _ (by lk [t4, t3, t2, t1]; exact hi)) (by decide)) (eval_const t4 8))
            (by rw [s4]; exact a2)]
          rw [s4]; show some (ValueHOL.val (t.memory _)) = _; rw [a4]) (by lk [t4, t3, t2, t1]; exact hw2)]
    refine ⟨_, P, rfl, ?_, ?_, a5, hT.short i h, ?_⟩
    · rw [lookup_resVar_other _ _ _ _ (by decide), lookup_resVar_other _ _ _ _ (by decide),
        lookup_resVar_other _ _ _ _ (by decide)]; lk [t4]
    · rw [lookup_resVar_other _ _ _ _ (by decide), lookup_resVar_other _ _ _ _ (by decide),
        lookup_resVar_other _ _ _ _ (by decide)]; lk
    · intro y y1 y2
      by_cases ec : y = lDc
      · subst ec; exact lookup_resVar_same _ _ _
      rw [lookup_resVar_other _ _ _ _ ec]
      by_cases ed : y = lDr
      · subst ed; rw [lookup_resVar_same]; lk [t1]
      rw [lookup_resVar_other _ _ _ _ ed]
      by_cases en : y = lDn
      · subst en; rw [lookup_resVar_same]; lk [t2, t1]
      rw [lookup_resVar_other _ _ _ _ en]; lk [t4, t3, t2, t1]
  · left
    have hs3 : Stop (evaluateHOLFiniteState t3 (.ite (.cmp .lower (vv lDi) (vv lDn))
        (.seq rpSet
          (.assign .local lRn (.load .one (.op .add [vv lDr, .shift .lsl (vv lDi) (.const 4), .const 8])))) hang)).1 := by
      rw [ite_word t3 _ _ _ _ hcmp]
      simp only [bw, h, ↓reduceIte, ne_eq, not_true_eq_false]
      exact hang_stop t3
    exact dec_stop t lDc _ g.C _ D1 (dec_stop t1 lDr _ g.R _ D2 (dec_stop t2 lDn _ _ _ hcn hs3))


end


def rpLoadE : ExpHOL 64 := .load .one (.op .add [vv lDr, .shift .lsl (vv lDi) (.const 4)])
def rpPackE : ExpHOL 64 :=
  .op .sub [.load .one (.op .add [vv lDc, .const 8]), .shift .lsl (.op .sub [vv lDn, vv lDi]) (.const 5)]
def rpSetE : ProgHOL 64 :=
  .ite (.cmp .equal (vv lDg) (.const 4)) (.assign .local lRp rpPackE) (.assign .local lRp rpLoadE)

section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

theorem rpSetE_ok {t : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {dW : δ → BitVec 64 × BitVec 64}
    {g : VGeo} {tb : Tbl α ι δ} {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {hu : Nat}
    {mkI : Nat → ι} {i tag : Nat} (hR : TierRepV t enc dW g tb rows ders slots hu mkI kh) (htg : tag < 16)
    (hdg : t.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 tag)))) (hka : tag = 4 → KA t g) :
    RpOK t g rows.length i rpSetE := by
  intro s P w hm hd lr li lc ln lw hfr hi hadd hmem
  obtain ⟨b', hT⟩ := hR.vtL
  have lK : g.KH.toNat + 8 * g.kcap < 2 ^ 64 := hT.layK
  have lD : g.D.toNat + 16 * g.cap ≤ g.KH.toNat := hT.layD
  have lR : g.R.toNat + 16 * g.cap ≤ g.D.toNat := hT.layR
  have hle : rows.length ≤ g.cap := hT.le
  have lg : s.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 tag))) := by
    rw [hfr lDg (by decide) (by decide) (by decide)]; exact hdg
  unfold rpSetE
  rw [ite_word s _ _ _ _ (ConsLoop.eval_cmp_of s .equal _ _ _ 4 (eval_vv s lDg _ lg) (eval_const s 4))]
  by_cases h4 : tag = 4
  · subst h4
    simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, show BitVec.ofNat 64 4 = (4 : BitVec 64) from rfl,
      ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    obtain ⟨n', hn', k1, k2, k3⟩ := hka rfl
    have hcnt : t.memory g.C = .word (BitVec.ofNat 64 rows.length) := hT.cnt.2
    have en : n' = rows.length := by
      rw [k1] at hcnt; injection hcnt with e
      have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)] at this; exact this
    subst en
    have eP : P = g.KH + BitVec.ofNat 64 (32 * i) := by
      rw [k3 i hi] at hmem; injection hmem with e; exact e.symm
    apply ConsLoop.assign_local s lRp _ P w _ lw
    have l1 : @evalHOLExact 64 σ _ s.toExact (fun a => Classical.propDecidable (s.memaddrs a))
        (.load .one (.op .add [vv lDc, .const 8])) =
          some (.val (.word (g.KH + BitVec.ofNat 64 (32 * rows.length)))) := by
      have m8 : s.memory (g.C + 8) = .word (g.KH + BitVec.ofNat 64 (32 * rows.length)) := by rw [hm]; exact k2
      rw [eval_load_word s _ _ (eval_add2 s _ _ _ _ (eval_vv s lDc _ lc) (eval_const s 8)) (by rw [hd]; exact hT.top.1), m8]
    unfold rpPackE
    rw [eval_sub2 s _ _ _ _ l1
      (eval_shl s _ 5 _ (eval_sub2 s _ _ _ _ (eval_vv s lDn _ ln) (eval_vv s lDi _ li)) (by decide))]
    congr 3
    have es : BitVec.ofNat 64 rows.length - BitVec.ofNat 64 i = BitVec.ofNat 64 (rows.length - i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
      omega
    rw [es, show (5 : BitVec 64).toNat = 5 from rfl, shl_ofNat _ _ (by omega), eP,
      show 2 ^ 5 * (rows.length - i) = 32 * (rows.length - i) by omega,
      show BitVec.ofNat 64 (32 * rows.length) = BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (32 * (rows.length - i)) by
        rw [← BitVec.ofNat_add]; congr 1; omega,
      ← BitVec.add_assoc, BitVec.add_sub_cancel]
  · have hne : ¬ BitVec.ofNat 64 tag = (4 : BitVec 64) := by
      intro e; have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt _ (by omega)] at this; exact h4 this
    simp only [Flapjack.Compiler.Encoders.Asm.wordCmpHOL, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, ne_eq,
      not_true_eq_false]
    have s4 : BitVec.ofNat 64 i <<< (4 : BitVec 64).toNat = BitVec.ofNat 64 (16 * i) := by
      rw [show (4 : BitVec 64).toNat = 4 from rfl, shl_ofNat _ _ (by omega)]
    apply ConsLoop.assign_local s lRp _ P w _ lw
    unfold rpLoadE
    rw [eval_load_word s _ _ (eval_add2 s _ _ _ _ (eval_vv s lDr _ lr) (eval_shl s _ _ _ (eval_vv s lDi _ li) (by decide)))
      (by rw [s4, hd]; exact hadd), s4, hm, hmem]

end

def storeRowG (kb nt : Nat) (rr : ProgHOL 64) : ProgHOL 64 :=
  .seq decodeH
   (.ite (.cmp .lower (vv lDg) (.const (BitVec.ofNat 64 nt)))
     (.ite (vv lDt)
       (.ite (.load .one (vv lFl)) (.dec lDG .one (descE lDir kb) rr) hang)
       (.dec lDG .one (descE lDir kb) rr))
     hang)

section
variable {σ : Type}

theorem storeRowG_gen (t : PanSemStateFiniteExact 64 σ) (L : Layout) (FL : BitVec 64) (on : Bool) (kb nt : Nat)
    (hnt : nt < 16) (rr : ProgHOL 64) (i : Idx k) (Q : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ → Prop)
    (hh : t.locals.lookup lDh = some (.val (.word (Enc.idxW i))))
    (hdir : t.locals.lookup lDir = some (.val (.word L.DIR))) (hfl : t.locals.lookup lFl = some (.val (.word FL)))
    (hflm : t.memaddrs FL ∧ t.memory FL = .word (if on then 1 else 0))
    (ht : ∃ w, t.locals.lookup lDt = some (.val (.word w))) (hg : ∃ w, t.locals.lookup lDg = some (.val (.word w)))
    (hi : ∃ w, t.locals.lookup lDi = some (.val (.word w)))
    (h1 : ∃ w, t.locals.lookup lRp = some (.val (.word w))) (h2 : ∃ w, t.locals.lookup lRn = some (.val (.word w)))
    (harm : i.tag.toNat < nt → (i.tier.toNat = 0 ∨ on = true) → ∀ u : PanSemStateFiniteExact 64 σ,
      u.memory = t.memory → u.memaddrs = t.memaddrs → u.code = t.code → u.globals = t.globals →
      u.topAddr = t.topAddr →
      u.locals.lookup lDir = some (.val (.word L.DIR)) →
      u.locals.lookup lDt = some (.val (.word (BitVec.ofNat 64 i.tier.toNat))) →
      u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 i.tag.toNat))) →
      u.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 i.idxNat))) →
      (∃ w, u.locals.lookup lRp = some (.val (.word w))) → (∃ w, u.locals.lookup lRn = some (.val (.word w))) →
      (∀ y, y ≠ lRp → y ≠ lRn → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y) →
      Stop (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) rr)).1 ∨
        Q (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) rr))) :
    Stop (evaluateHOLFiniteState t (storeRowG kb nt rr)).1 ∨ Q (evaluateHOLFiniteState t (storeRowG kb nt rr)) := by
  obtain ⟨L1, e1, lt, lg, li, lfr⟩ := decodeH_spec t i hh ht hg hi
  unfold storeRowG
  rw [seq_normal _ e1]
  let u : PanSemStateFiniteExact 64 σ := { t with locals := L1 }
  have uo1 : ∃ w, u.locals.lookup lRp = some (.val (.word w)) := by
    obtain ⟨w, hw⟩ := h1; exact ⟨w, by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hw⟩
  have uo2 : ∃ w, u.locals.lookup lRn = some (.val (.word w)) := by
    obtain ⟨w, hw⟩ := h2; exact ⟨w, by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hw⟩
  have ufr : ∀ y, y ≠ lRp → y ≠ lRn → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y :=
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
      exact harm htag (Or.inl h0) u rfl rfl rfl rfl rfl udir (by rw [h0] at lt; rw [h0]; exact lt) lg li uo1 uo2 ufr
    · simp only [h0, show ¬ BitVec.ofNat 64 1 = 0 from by decide, ne_eq, not_false_eq_true, ↓reduceIte]
      have hld : @evalHOLExact 64 σ _ u.toExact (fun a => Classical.propDecidable (u.memaddrs a))
          (.load .one (vv lFl)) = some (.val (.word (if on then 1 else 0))) := by
        rw [eval_load_word u _ _ (eval_vv u lFl _ (by show L1.lookup _ = _; rw [lfr _ (by decide) (by decide) (by decide)]; exact hfl))
          hflm.1]
        show some (ValueHOL.val (t.memory FL)) = _; rw [hflm.2]
      rw [ite_word u _ _ _ _ hld]
      cases hon : on
      · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        exact Or.inl (hang_stop u)
      · simp only [↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
        exact harm htag (Or.inr hon) u rfl rfl rfl rfl rfl udir (by rw [h0] at lt; rw [h0]; exact lt) lg li uo1 uo2 ufr
  · simp only [bw, htag, ↓reduceIte, ne_eq, not_true_eq_false]
    exact Or.inl (hang_stop u)


end


section
variable {σ : Type} {α ι δ : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]

theorem rowAtE_spec (t u : PanSemStateFiniteExact 64 σ) (L : Layout) (kb tag tier idx : Nat) (enc : α → List (BitVec 64)) {kh : α → BitVec 64}
    (dW : δ → BitVec 64 × BitVec 64) (tb : Tbl α ι δ) (mkI : Nat → ι)
    (hT : TabAt u L (kb + tag) tier enc dW tb mkI kh) (htier : tier < 2) (htag : kb + tag < 19) (hidx : idx < 2 ^ 30)
    (hdir : u.locals.lookup lDir = some (.val (.word L.DIR)))
    (hdt : u.locals.lookup lDt = some (.val (.word (BitVec.ofNat 64 tier))))
    (hdg : u.locals.lookup lDg = some (.val (.word (BitVec.ofNat 64 tag))))
    (hdi : u.locals.lookup lDi = some (.val (.word (BitVec.ofNat 64 idx))))
    (h1 : ∃ w, u.locals.lookup lRp = some (.val (.word w))) (h2 : ∃ w, u.locals.lookup lRn = some (.val (.word w)))
    (hm : u.memory = t.memory) (hd : u.memaddrs = t.memaddrs) (hc : u.code = t.code) (hg : u.globals = t.globals)
    (hta : u.topAddr = t.topAddr)
    (hfr : ∀ y, y ≠ lRp → y ≠ lRn → y ≠ lDt → y ≠ lDg → y ≠ lDi → u.locals.lookup y = t.locals.lookup y)
    (htg : tag < 16) (hka : tag = 4 → KA u (L.geo (kb + tag) tier)) :
    Stop (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (rowReadG lDG rpSetE))).1 ∨
      ∃ (hlt : idx < tb.nodes.size),
        RowRes t tier tag idx (enc tb.nodes[idx]) (evaluateHOLFiniteState u (.dec lDG .one (descE lDir kb) (rowReadG lDG rpSetE))) := by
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
  let u1 := setVarHOLFinite lDG (.val (.word (descAddr L (kb + tag) tier))) u
  have RR := rowReadG_spec u1 enc dW (L.geo (kb + tag) tier) tb rows ders slots hu mkI
    (descAddr L (kb + tag) tier) (L.base (kb + tag) tier) lDG idx (tierRepV_frame hR (fun _ _ => rfl) rfl)
    (fun k hk => hdesc k hk) hcap (lookup_setVar_same _ _ _) ⟨by decide, by decide⟩ (by lk [u1]; exact hdi) (by omega)
    (by obtain ⟨w, hw⟩ := h1; exact ⟨w, by lk [u1]; exact hw⟩) (by obtain ⟨w, hw⟩ := h2; exact ⟨w, by lk [u1]; exact hw⟩)
    rpSetE (rpSetE_ok (t := u1) (tierRepV_frame hR (fun _ _ => rfl) rfl) htg (by lk [u1]; exact hdg)
      (fun h => ka_congr (hka h) (fun _ => rfl) rfl))
  rcases RR with hs | ⟨hil, Lc, P, e, l1, l2, hW, hsh, lfr⟩
  · exact Or.inl (dec_stop u lDG _ _ _ he hs)
  right
  have hrows : rows = tb.nodes.toList := hR.rel.nodes.symm
  have hsz : idx < tb.nodes.size := by rw [hrows] at hil; simpa using hil
  have hix : rows[idx] = tb.nodes[idx] := by subst hrows; simp
  refine ⟨hsz, ?_⟩
  rw [dec_word_eq u lDG _ _ _ he, e]
  refine ⟨rfl, hm, hd, hc, hg, hta, ⟨P, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun y y1 y2 y3 y4 y5 => ?_⟩
  · rw [lookup_resVar_other _ _ _ _ (by decide)]; exact l1
  · rw [← hix]; intro j hj; rw [← hm, ← hd]; exact hW j hj
  · rw [lookup_resVar_other _ _ _ _ (by decide), ← hix]; exact l2
  · rw [← hix]; exact hsh
  · rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdt
  · rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdg
  · rw [lookup_resVar_other _ _ _ _ (by decide), lfr _ (by decide) (by decide)]; lk [u1]; exact hdi
  · by_cases eg : y = lDG
    · subst eg; rw [lookup_resVar_same]; exact hfr _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [lookup_resVar_other _ _ _ _ eg, lfr y y1 y2]; lk [u1]; exact hfr y y1 y2 y3 y4 y5


end


end ConPanqueque.V
