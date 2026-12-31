import ConPanqueque.V.Ins
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.ConsModel ConPanqueque.VTag

/-!
# Appending an app row as a 32-byte record

An app table keeps each row's two key words and its derived pair together, at `KH + 32·i`:
`[f, a, d1, d2]` (`V/KA.lean`). `insBodyA` is `insBody` for such a table: after the key copy it stores the
derived pair at `H + 16`, `H + 24` (the record's tail) instead of in the derived array, and moves the heap
top by four words. The derived array is not written: `VT` sees the row's derived pair as the zeros
already there (`hD0`), the record's pair is stated separately (`IPA`).
-/

namespace ConPanqueque.V

def insStoresA : ProgHOL 64 :=
  .seq (.store (.op .add [vv lR, .shift .lsl (vv lN) (.const 4)]) (vv lH))
  (.seq (.store (.op .add [vv lR, .shift .lsl (vv lN) (.const 4), .const 8]) (vv lL))
  (.seq (.store (.op .add [vv lH, .const 16]) (vv lDv))
  (.seq (.store (.op .add [vv lH, .const 24]) (vv lDv2))
  (.seq (.store (.op .add [vv lS, .shift .lsl (vv lJ) (.const 3)]) (tagE lWh (.op .add [vv lN, .const 1])))
  (.seq (.store (vv lC0) (.op .add [vv lN, .const 1]))
    (.store (.op .add [vv lC0, .const 8]) (.op .add [vv lH, .const 32])))))))

def insBodyA : ProgHOL 64 :=
  .dec lN .one (.load .one (vv lC0))
   (.ite (.cmp .equal (vv lN) (vv lCap)) hang
    (.dec lH .one (.load .one (.op .add [vv lC0, .const 8]))
     (.ite (.cmp .lower (.shift .lsr (.op .sub [vv lKe, vv lH]) (.const 3)) (.const 4)) hang
      (.seq insCopy insStoresA))))

/-- The memory after `insStoresA`'s seven stores. -/
def insMA (m : BitVec 64 → HolWordLab 64) (C R S B dv dv2 hk : BitVec 64) (cnt j L : Nat) : BitVec 64 → HolWordLab 64 :=
  upd (upd (upd (upd (upd (upd (upd m (R + BitVec.ofNat 64 (16 * cnt)) B) (R + BitVec.ofNat 64 (16 * cnt) + 8)
    (BitVec.ofNat 64 L)) (B + 16) dv) (B + 24) dv2)
    (S + BitVec.ofNat 64 (8 * j))
    (tagW hk (cnt + 1))) C (BitVec.ofNat 64 (cnt + 1))) (C + 8) (B + 32)

theorem insMA_other (m : BitVec 64 → HolWordLab 64) (C R S B dv dv2 hk : BitVec 64) (cnt j L : Nat) (c : BitVec 64)
    (h1 : c ≠ R + BitVec.ofNat 64 (16 * cnt)) (h2 : c ≠ R + BitVec.ofNat 64 (16 * cnt) + 8)
    (h3 : c ≠ B + 16) (h3' : c ≠ B + 24)
    (h4 : c ≠ S + BitVec.ofNat 64 (8 * j)) (h5 : c ≠ C) (h6 : c ≠ C + 8) :
    insMA m C R S B dv dv2 hk cnt j L c = m c := by
  simp only [insMA, upd]; rw [ite_eq_right h6, ite_eq_right h5, ite_eq_right h4, ite_eq_right h3', ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]

section
variable {σ : Type}

theorem insStoresA_eval (x : PanSemStateFiniteExact 64 σ) (C R S B dv dv2 hk : BitVec 64) (cnt j L : Nat)
    (hcnt : cnt < 2 ^ 30) (hj : j < 2 ^ 56) (_hL : L < 2 ^ 61)
    (lR' : x.locals.lookup lR = some (.val (.word R))) (lN' : x.locals.lookup lN = some (.val (.word (BitVec.ofNat 64 cnt))))
    (lH' : x.locals.lookup lH = some (.val (.word B))) (lL' : x.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 L))))
    (lDv' : x.locals.lookup lDv = some (.val (.word dv)))
    (lDv2' : x.locals.lookup lDv2 = some (.val (.word dv2)))
    (lS' : x.locals.lookup lS = some (.val (.word S))) (lJ' : x.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))))
    (lC' : x.locals.lookup lC0 = some (.val (.word C))) (lWh' : x.locals.lookup lWh = some (.val (.word hk)))
    (d1 : x.memaddrs (R + BitVec.ofNat 64 (16 * cnt))) (d2 : x.memaddrs (R + BitVec.ofNat 64 (16 * cnt) + 8))
    (d3 : x.memaddrs (B + 16)) (d3' : x.memaddrs (B + 24)) (d4 : x.memaddrs (S + BitVec.ofNat 64 (8 * j)))
    (d5 : x.memaddrs C) (d6 : x.memaddrs (C + 8)) :
    evaluateHOLFiniteState x insStoresA = (none, { x with memory := insMA x.memory C R S B dv dv2 hk cnt j L }) := by
  have s4 : BitVec.ofNat 64 cnt <<< (4 : BitVec 64).toNat = BitVec.ofNat 64 (16 * cnt) := by
    rw [show (4 : BitVec 64).toNat = 4 from rfl, shl_ofNat _ _ (by omega)]
  have sj : BitVec.ofNat 64 j <<< (3 : BitVec 64).toNat = BitVec.ofNat 64 (8 * j) := by
    rw [show (3 : BitVec 64).toNat = 3 from rfl, shl_ofNat _ _ (by omega)]
  have add1 : BitVec.ofNat 64 cnt + 1 = BitVec.ofNat 64 (cnt + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have c4 : (4 : BitVec 64).toNat < 64 := by decide
  have c3 : (3 : BitVec 64).toNat < 64 := by decide
  unfold insStoresA
  rw [seq_normal _ (store_word x _ _ _ B (by rw [eval_add2 x _ _ _ _ (eval_vv x lR _ lR') (eval_shl x _ _ _
    (eval_vv x lN _ lN') c4), s4]) (eval_vv x lH _ lH') d1)]
  let x1 : PanSemStateFiniteExact 64 σ := { x with memory := fun c => if c = R + BitVec.ofNat 64 (16 * cnt) then .word B else x.memory c }
  rw [seq_normal _ (store_word x1 _ _ (R + BitVec.ofNat 64 (16 * cnt) + 8) (BitVec.ofNat 64 L)
    (by rw [eval_add3 x1 _ _ _ _ _ _ (eval_vv x1 lR _ lR') (eval_shl x1 _ _ _ (eval_vv x1 lN _ lN') c4)
      (eval_const x1 8), s4]) (eval_vv x1 lL _ lL') d2)]
  let x2 : PanSemStateFiniteExact 64 σ := { x1 with memory := fun c => if c = R + BitVec.ofNat 64 (16 * cnt) + 8 then .word (BitVec.ofNat 64 L) else x1.memory c }
  rw [seq_normal _ (store_word x2 _ _ (B + 16) dv
    (eval_add2 x2 _ _ _ _ (eval_vv x2 lH _ lH') (eval_const x2 16))
    (eval_vv x2 lDv _ lDv') d3)]
  let x2' : PanSemStateFiniteExact 64 σ := { x2 with memory := fun c => if c = B + 16 then .word dv else x2.memory c }
  rw [seq_normal _ (store_word x2' _ _ (B + 24) dv2
    (eval_add2 x2' _ _ _ _ (eval_vv x2' lH _ lH') (eval_const x2' 24))
    (eval_vv x2' lDv2 _ lDv2') d3')]
  let x3 : PanSemStateFiniteExact 64 σ := { x2' with memory := fun c => if c = B + 24 then .word dv2 else x2'.memory c }
  rw [seq_normal _ (store_word x3 _ _ (S + BitVec.ofNat 64 (8 * j)) (tagW hk (cnt + 1))
    (by rw [eval_add2 x3 _ _ _ _ (eval_vv x3 lS _ lS') (eval_shl x3 _ _ _ (eval_vv x3 lJ _ lJ') c3), sj])
    (by rw [eval_tagE x3 lWh _ hk _ lWh' (by rw [eval_add2 x3 _ _ _ _ (eval_vv x3 lN _ lN') (eval_const x3 1), add1])]; rfl)
    d4)]
  let x4 : PanSemStateFiniteExact 64 σ := { x3 with memory := fun c => if c = S + BitVec.ofNat 64 (8 * j) then .word (tagW hk (cnt + 1)) else x3.memory c }
  rw [seq_normal _ (store_word x4 _ _ C (BitVec.ofNat 64 (cnt + 1)) (eval_vv x4 lC0 _ lC')
    (by rw [eval_add2 x4 _ _ _ _ (eval_vv x4 lN _ lN') (eval_const x4 1), add1]) d5)]
  let x5 : PanSemStateFiniteExact 64 σ := { x4 with memory := fun c => if c = C then .word (BitVec.ofNat 64 (cnt + 1)) else x4.memory c }
  rw [store_word x5 _ _ (C + 8) (B + 32)
    (eval_add2 x5 _ _ _ _ (eval_vv x5 lC0 _ lC') (eval_const x5 8))
    (eval_add2 x5 _ _ _ _ (eval_vv x5 lH _ lH') (eval_const x5 32)) d6]
  rfl

end

theorem tnK (X : BitVec 64) (k : Nat) (_hk : k < 2 ^ 64) (h : X.toNat + k < 2 ^ 64) :
    (X + (BitVec.ofNat 64 k)).toNat = X.toNat + k := tn X k h

section
variable {σ : Type} {α : Type}

theorem vt_insA {t t' : PanSemStateFiniteExact 64 σ} {enc : α → List (BitVec 64)} {kh : α → BitVec 64} {rows : List α}
    {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat} (hT : VT t enc rows ders slots g hu kh)
    (a : α) (dv dv2 : BitVec 64) (j : Nat) (hj : j < g.n) (hcnt : rows.length < g.cap) (hcap : g.cap < 2 ^ 30)
    (hL2 : (enc a).length = 2) (hroom : hu + 4 ≤ g.kcap)
    (hD0 : t.memory (g.D + BitVec.ofNat 64 (16 * rows.length)) = .word 0 ∧
      t.memory (g.D + BitVec.ofNat 64 (16 * rows.length) + 8) = .word 0)
    (hm : t'.memory = insMA (wr t.memory (g.KH + BitVec.ofNat 64 (8 * hu)) (enc a)) g.C g.R g.S
      (g.KH + BitVec.ofNat 64 (8 * hu)) dv dv2 (kh a) rows.length j (enc a).length)
    (hd : t'.memaddrs = t.memaddrs) :
    VT t' enc (rows ++ [a]) (ders ++ [(0, 0)]) (slots.set j (rows.length + 1)) g (hu + 4) kh := by
  have lK := hT.layK; have lD := hT.layD; have lR := hT.layR; have lS := hT.layS; have lC := hT.layC
  have hule := hT.hu_le
  generalize hB : g.KH + BitVec.ofNat 64 (8 * hu) = B at hm
  generalize hL : (enc a).length = L at hm hL2
  subst hL2
  generalize hc : rows.length = cnt at hm hcnt hD0
  have tS : ∀ j', j' < g.n → (g.S + BitVec.ofNat 64 (8 * j')).toNat = g.S.toNat + 8 * j' :=
    fun j' h => tn _ _ (by omega)
  have tR : ∀ i, i < g.cap → (g.R + BitVec.ofNat 64 (16 * i)).toNat = g.R.toNat + 16 * i :=
    fun i h => tn _ _ (by omega)
  have tR8 : ∀ i, i < g.cap → (g.R + BitVec.ofNat 64 (16 * i) + 8).toNat = g.R.toNat + 16 * i + 8 :=
    fun i h => by rw [tn8 _ (by rw [tR i h]; omega), tR i h]
  have tD : ∀ i, i < g.cap → (g.D + BitVec.ofNat 64 (16 * i)).toNat = g.D.toNat + 16 * i :=
    fun i h => tn _ _ (by omega)
  have tD8 : ∀ i, i < g.cap → (g.D + BitVec.ofNat 64 (16 * i) + 8).toNat = g.D.toNat + 16 * i + 8 :=
    fun i h => by rw [tn8 _ (by rw [tD i h]; omega), tD i h]
  have tC8 : (g.C + 8).toNat = g.C.toNat + 8 := tn8 _ (by omega)
  have tK : ∀ k, k ≤ g.kcap → (g.KH + BitVec.ofNat 64 (8 * k)).toNat = g.KH.toNat + 8 * k :=
    fun k h => tn _ _ (by omega)
  have tB : B.toNat = g.KH.toNat + 8 * hu := by rw [← hB]; exact tK hu hule
  have tB16 : (B + 16).toNat = g.KH.toNat + 8 * hu + 16 := by
    rw [BitVec.toNat_add, tB]; simp; omega
  have tB24 : (B + 24).toNat = g.KH.toNat + 8 * hu + 24 := by
    rw [BitVec.toNat_add, tB]; simp; omega
  have hBk : ∀ k, B + BitVec.ofNat 64 (8 * k) = g.KH + BitVec.ofNat 64 (8 * (hu + k)) := by
    intro k; rw [← hB, ofNat_add8]
  have hB32 : B + 32 = g.KH + BitVec.ofNat 64 (8 * (hu + 4)) := by
    rw [← hBk 4]; rfl
  -- reading below the heap's free part, away from the stores
  have rd : ∀ c, c.toNat < g.KH.toNat + 8 * hu → c ≠ g.R + BitVec.ofNat 64 (16 * cnt) →
      c ≠ g.R + BitVec.ofNat 64 (16 * cnt) + 8 →
      c ≠ g.S + BitVec.ofNat 64 (8 * j) → c ≠ g.C → c ≠ g.C + 8 → t'.memory c = t.memory c := by
    intro c hlt h1 h2 h4 h5 h6
    rw [hm, insMA_other _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 (ne_of_toNat (by rw [tB16]; omega))
      (ne_of_toNat (by rw [tB24]; omega)) h4 h5 h6]
    exact wr_out _ _ _ _ (fun k hk => ne_of_toNat (by rw [hBk, tK _ (by omega)]; omega))
  have low : ∀ c : BitVec 64, c.toNat < g.KH.toNat → c.toNat < g.KH.toNat + 8 * hu := fun c h => by omega
  refine ⟨fun j' hj' => ?_, fun i hi => ?_, fun i hi => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by omega, by simp [hT.dlen, hc],
    fun i hi => ?_, by simp; omega, fun i hi => by rw [hd]; exact hT.room i hi,
    fun k hk => by rw [hd]; exact hT.hroom k hk, lC, lS, lR, lD, lK⟩
  · -- slots
    obtain ⟨v, hv, hv60, hsd, hsm⟩ := hT.slot j' hj'
    by_cases e : j' = j
    · subst e
      refine ⟨cnt + 1, ?_, by simp; omega, by rw [hd]; exact hsd, ?_⟩
      · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hv).1]
      · rw [hm]; simp only [insMA, upd]
        rw [ite_eq_right (ne_of_toNat (by rw [tS _ hj', tC8]; omega)), ite_eq_right (ne_of_toNat (by rw [tS _ hj']; omega)),
          ← hc, slotW_last]; simp
    · refine ⟨v, by rw [List.getElem?_set_ne (Ne.symm e)]; exact hv, by simp; omega, by rw [hd]; exact hsd, ?_⟩
      rw [slotW_append kh rows a v hv60.2]
      rw [rd (g.S + BitVec.ofNat 64 (8 * j')) (low _ (by rw [tS _ hj']; omega)) (ne_of_toNat (by rw [tS _ hj', tR _ (by omega)]; omega))
        (ne_of_toNat (by rw [tS _ hj', tR8 _ (by omega)]; omega))
        (ne_of_toNat (by rw [tS _ hj', tS _ hj]; omega)) (ne_of_toNat (by rw [tS _ hj']; omega))
        (ne_of_toNat (by rw [tS _ hj', tC8]; omega)), hsm]
  · -- rows
    simp only [List.length_append, List.length_singleton] at hi
    by_cases e : i < cnt
    · have hi' : i < rows.length := by omega
      obtain ⟨P, a1, a2, a3, a4, a5, a6, a7⟩ := hT.row i hi'
      rw [List.getElem_append_left hi']
      have hPk : ∀ k, k < (enc rows[i]).length → (P + BitVec.ofNat 64 (8 * k)).toNat = P.toNat + 8 * k :=
        fun k hk => tn _ _ (by omega)
      have far : ∀ c, g.KH.toNat ≤ c.toNat → c.toNat < g.KH.toNat + 8 * hu → t'.memory c = t.memory c := by
        intro c h1 h2
        exact rd c h2 (ne_of_toNat (by rw [tR _ hcnt]; omega)) (ne_of_toNat (by rw [tR8 _ hcnt]; omega))
          (ne_of_toNat (by rw [tS _ hj]; omega)) (ne_of_toNat (by omega))
          (ne_of_toNat (by rw [tC8]; omega))
      refine ⟨P, by rw [hd]; exact a1, by rw [hd]; exact a2, ?_, ?_, fun k hk => ⟨by rw [hd]; exact (a5 k hk).1, ?_⟩,
        a6, by omega⟩
      · rw [rd (g.R + BitVec.ofNat 64 (16 * i)) (low _ (by rw [tR _ (by omega)]; omega)) (ne_of_toNat (by rw [tR _ (by omega), tR _ hcnt]; omega))
          (ne_of_toNat (by rw [tR _ (by omega), tR8 _ hcnt]; omega))
          (ne_of_toNat (by rw [tR _ (by omega), tS _ hj]; omega)) (ne_of_toNat (by rw [tR _ (by omega)]; omega))
          (ne_of_toNat (by rw [tR _ (by omega), tC8]; omega)), a3]
      · rw [rd (g.R + BitVec.ofNat 64 (16 * i) + 8) (low _ (by rw [tR8 _ (by omega)]; omega)) (ne_of_toNat (by rw [tR8 _ (by omega), tR _ hcnt]; omega))
          (ne_of_toNat (by rw [tR8 _ (by omega), tR8 _ hcnt]; omega))
          (ne_of_toNat (by rw [tR8 _ (by omega), tS _ hj]; omega)) (ne_of_toNat (by rw [tR8 _ (by omega)]; omega))
          (ne_of_toNat (by rw [tR8 _ (by omega), tC8]; omega)), a4]
      · rw [far (P + BitVec.ofNat 64 (8 * k)) (by rw [hPk k hk]; omega) (by rw [hPk k hk]; omega)]; exact (a5 k hk).2
    · have ei : i = cnt := by omega
      subst ei
      have hel : (rows ++ [a])[i]'(by simp; omega) = a := by
        rw [List.getElem_append_right (by omega)]; simp [hc]
      rw [hel, hL]
      obtain ⟨d1, d2, _, _⟩ := hT.room i hcnt
      refine ⟨B, by rw [hd]; exact d1, by rw [hd]; exact d2, ?_, ?_, fun k hk => ⟨?_, ?_⟩, by omega, by omega⟩
      · rw [hm]; simp only [insMA, upd]
        rw [ite_eq_right (ne_of_toNat (by rw [tR _ hcnt, tC8]; omega)), ite_eq_right (ne_of_toNat (by rw [tR _ hcnt]; omega)),
          ite_eq_right (ne_of_toNat (by rw [tR _ hcnt, tS _ hj]; omega)), ite_eq_right (ne_of_toNat (by rw [tR _ hcnt, tB24]; omega)),
          ite_eq_right (ne_of_toNat (by rw [tR _ hcnt, tB16]; omega)),
          ite_eq_right (ne_of_toNat (by rw [tR _ hcnt, tR8 _ hcnt]; omega)), ]; simp
      · rw [hm]; simp only [insMA, upd]
        rw [ite_eq_right (ne_of_toNat (by rw [tR8 _ hcnt, tC8]; omega)), ite_eq_right (ne_of_toNat (by rw [tR8 _ hcnt]; omega)),
          ite_eq_right (ne_of_toNat (by rw [tR8 _ hcnt, tS _ hj]; omega)), ite_eq_right (ne_of_toNat (by rw [tR8 _ hcnt, tB24]; omega)),
          ite_eq_right (ne_of_toNat (by rw [tR8 _ hcnt, tB16]; omega)),
          ]; simp
      · rw [hd, hBk]; exact hT.hroom _ (by omega)
      · have tk : (B + BitVec.ofNat 64 (8 * k)).toNat = g.KH.toNat + 8 * (hu + k) := by
          rw [hBk, tK _ (by omega)]
        rw [hm, insMA_other _ _ _ _ _ _ _ _ _ _ _ _ (ne_of_toNat (by rw [tk, tR _ hcnt]; omega))
          (ne_of_toNat (by rw [tk, tR8 _ hcnt]; omega)) (ne_of_toNat (by rw [tk, tB16]; omega))
          (ne_of_toNat (by rw [tk, tB24]; omega))
          (ne_of_toNat (by rw [tk, tS _ hj]; omega)) (ne_of_toNat (by rw [tk]; omega)) (ne_of_toNat (by rw [tk, tC8]; omega))]
        exact wr_at _ _ _ (by omega) k hk
  · -- short
    simp only [List.length_append, List.length_singleton] at hi
    by_cases e : i < cnt
    · rw [List.getElem_append_left (by omega)]; exact hT.short i (by omega)
    · rw [List.getElem_append_right (by omega)]; simp [show i - rows.length = 0 by omega, hL]
  · rw [hd]; exact hT.cnt.1
  · rw [hm]; simp only [insMA, upd]
    rw [ite_eq_right (ne_of_toNat (by rw [tC8]; omega)), ]; simp [hc]
  · rw [hd]; exact hT.top.1
  · rw [hm]; simp only [insMA, upd]; rw [ite_eq_left trivial, hB32]
  · -- ders: the derived array is not written
    simp only [List.length_append, List.length_singleton] at hi
    have dD : ∀ i', i' < g.cap → t'.memory (g.D + BitVec.ofNat 64 (16 * i')) = t.memory (g.D + BitVec.ofNat 64 (16 * i')) ∧
        t'.memory (g.D + BitVec.ofNat 64 (16 * i') + 8) = t.memory (g.D + BitVec.ofNat 64 (16 * i') + 8) := by
      intro i' hi'
      exact ⟨rd _ (low _ (by rw [tD _ hi']; omega)) (ne_of_toNat (by rw [tD _ hi', tR _ hcnt]; omega))
          (ne_of_toNat (by rw [tD _ hi', tR8 _ hcnt]; omega))
          (ne_of_toNat (by rw [tD _ hi', tS _ hj]; omega)) (ne_of_toNat (by rw [tD _ hi']; omega))
          (ne_of_toNat (by rw [tD _ hi', tC8]; omega)),
        rd _ (low _ (by rw [tD8 _ hi']; omega)) (ne_of_toNat (by rw [tD8 _ hi', tR _ hcnt]; omega))
          (ne_of_toNat (by rw [tD8 _ hi', tR8 _ hcnt]; omega))
          (ne_of_toNat (by rw [tD8 _ hi', tS _ hj]; omega)) (ne_of_toNat (by rw [tD8 _ hi']; omega))
          (ne_of_toNat (by rw [tD8 _ hi', tC8]; omega))⟩
    by_cases e : i < cnt
    · have hi' : i < rows.length := by omega
      obtain ⟨a1, a2, a3, a4⟩ := hT.der i hi'
      have hi2 : i < ders.length := by rw [hT.dlen]; exact hi'
      obtain ⟨e1, e2⟩ := dD i (by omega)
      refine ⟨by rw [hd]; exact a1, by rw [hd]; exact a2, ?_, ?_⟩
      · rw [List.getElem_append_left hi2, e1, a3]
      · rw [List.getElem_append_left hi2, e2, a4]
    · have ei : i = cnt := by omega
      subst ei
      obtain ⟨_, _, r3, r4⟩ := hT.room i hcnt
      obtain ⟨e1, e2⟩ := dD i hcnt
      refine ⟨by rw [hd]; exact r3, by rw [hd]; exact r4, ?_, ?_⟩
      · rw [List.getElem_append_right (by rw [hT.dlen]; omega)]
        simp only [show i - ders.length = 0 by rw [hT.dlen]; omega, List.getElem_singleton]
        rw [e1, hD0.1]
      · rw [List.getElem_append_right (by rw [hT.dlen]; omega)]
        simp only [show i - ders.length = 0 by rw [hT.dlen]; omega, List.getElem_singleton]
        rw [e2, hD0.2]

end

section
variable {σ : Type} {α : Type}

/-- What `insBodyA` guarantees relative to `base`: `IP`'s facts with the zero pair appended to `VT`'s derived
list and four heap words used, the record's pair at `B + 16`, `B + 24`, and the derived array and the
used heap kept. -/
def IPA (base : PanSemStateFiniteExact 64 σ) (enc : α → List (BitVec 64)) (kh : α → BitVec 64) (rows : List α) (ders : List (BitVec 64 × BitVec 64))
    (slots : List Nat) (g : VGeo) (hu : Nat) (a : α) (dv dv2 : BitVec 64) (j : Nat) (A : List MlS)
    (r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ) : Prop :=
  Stop r.1 ∨ (r.1 = none ∧ rows.length < g.cap ∧
    VT r.2 enc (rows ++ [a]) (ders ++ [(0, 0)]) (slots.set j (rows.length + 1)) g (hu + 4) kh ∧
    r.2.memaddrs = base.memaddrs ∧ r.2.code = base.code ∧ r.2.globals = base.globals ∧ r.2.topAddr = base.topAddr ∧
    (∀ c, ¬ inR g c → r.2.memory c = base.memory c) ∧
    (∀ y, y ∉ A → y ∉ cscr → r.2.locals.lookup y = base.locals.lookup y) ∧
    (g.C.toNat + 24 ≤ g.S.toNat → r.2.memory (g.C + 16) = base.memory (g.C + 16)) ∧
    (∀ i, i < rows.length → r.2.memory (g.R + BitVec.ofNat 64 (16 * i)) = base.memory (g.R + BitVec.ofNat 64 (16 * i))) ∧
    r.2.memory (g.R + BitVec.ofNat 64 (16 * rows.length)) = .word (g.KH + BitVec.ofNat 64 (8 * hu)) ∧
    r.2.memory (g.KH + BitVec.ofNat 64 (8 * hu) + 16) = .word dv ∧
    r.2.memory (g.KH + BitVec.ofNat 64 (8 * hu) + 24) = .word dv2 ∧
    (∀ c, g.D.toNat ≤ c.toNat → c.toNat < g.KH.toNat + 8 * hu → r.2.memory c = base.memory c))

theorem ipa_dec {s : PanSemStateFiniteExact 64 σ} {x : MlS} {v : BitVec 64} {enc : α → List (BitVec 64)} {kh : α → BitVec 64}
    {rows : List α} {ders : List (BitVec 64 × BitVec 64)} {slots : List Nat} {g : VGeo} {hu : Nat} {a : α} {dv dv2 : BitVec 64}
    {j : Nat} {A : List MlS} {r : Option (PanSemResultExact 64) × PanSemStateFiniteExact 64 σ}
    (h : IPA (setVarHOLFinite x (.val (.word v)) s) enc kh rows ders slots g hu a dv dv2 j (x :: A) r) :
    IPA s enc kh rows ders slots g hu a dv dv2 j A
      (r.1, { r.2 with locals := HolFiniteMapExact.resVarEq r.2.locals (x, s.locals.lookup x) }) := by
  rcases h with h | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2, ⟨h3.slot, h3.row, h3.short, h3.cnt, h3.top, h3.hu_le, h3.dlen, h3.der, h3.le, h3.room,
      h3.hroom, h3.layC, h3.layS, h3.layR, h3.layD, h3.layK⟩, h4, h5, h6, h7, h8, fun y hy hc => ?_, h10, h11, h12, h13,
      h14, h15⟩
    by_cases e : y = x
    · subst e; exact lookup_resVar_same _ _ _
    · rw [lookup_resVar_other _ _ _ _ e, h9 y (by simp [e, hy]) hc]; exact lookup_setVar_other _ _ e

theorem ins_specA (t : PanSemStateFiniteExact 64 σ) (g : VGeo) (enc : α → List (BitVec 64)) {kh : α → BitVec 64} (rows : List α)
    (ders : List (BitVec 64 × BitVec 64)) (slots : List Nat) (hu : Nat) (a : α) (dv dv2 K : BitVec 64) (j : Nat)
    (hT : VT t enc rows ders slots g hu kh) (hj : j < g.n) (hcap : g.cap < 2 ^ 30) (hn : g.n ≤ 2 ^ 56)
    (hK : Words t K (enc a)) (hL2 : (enc a).length = 2)
    (hKout : ∀ i, i < (enc a).length → ¬ inR g (K + BitVec.ofNat 64 (8 * i)))
    (hD0 : rows.length < g.cap → t.memory (g.D + BitVec.ofNat 64 (16 * rows.length)) = .word 0 ∧
      t.memory (g.D + BitVec.ofNat 64 (16 * rows.length) + 8) = .word 0)
    (lc : t.locals.lookup lC0 = some (.val (.word g.C)))
    (lcap : t.locals.lookup lCap = some (.val (.word (BitVec.ofNat 64 g.cap))))
    (lr : t.locals.lookup lR = some (.val (.word g.R)))
    (ls : t.locals.lookup lS = some (.val (.word g.S)))
    (lj : t.locals.lookup lJ = some (.val (.word (BitVec.ofNat 64 j))))
    (lK' : t.locals.lookup lK = some (.val (.word K)))
    (ll : t.locals.lookup lL = some (.val (.word (BitVec.ofNat 64 (enc a).length))))
    (ldv : t.locals.lookup lDv = some (.val (.word dv)))
    (ldv2 : t.locals.lookup lDv2 = some (.val (.word dv2)))
    (lke : t.locals.lookup lKe = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * g.kcap)))))
    (lwh : t.locals.lookup lWh = some (.val (.word (kh a))))
    (hcw : ∀ y, y ∈ cscr → ∃ w, t.locals.lookup y = some (.val (.word w))) :
    IPA t enc kh rows ders slots g hu a dv dv2 j [] (evaluateHOLFiniteState t insBodyA) := by
  have lKy := hT.layK; have lD' := hT.layD; have lR' := hT.layR; have lS' := hT.layS; have lC' := hT.layC
  have hule := hT.hu_le; have hle := hT.le
  have hKl : (enc a).length < 2 ^ 61 := by omega
  generalize hL : (enc a).length = L at hKl hKout ll hL2
  generalize hc : rows.length = cnt at hle hD0
  have hld : @evalHOLExact 64 σ _ t.toExact (fun a => Classical.propDecidable (t.memaddrs a)) (.load .one (vv lC0)) =
      some (.val (.word (BitVec.ofNat 64 cnt))) := by
    rw [eval_load_word t _ _ (eval_vv t lC0 _ lc) hT.cnt.1, hT.cnt.2, hc]
  unfold insBodyA; rw [dec_word_eq t lN _ _ _ hld]; apply ipa_dec (v := BitVec.ofNat 64 cnt)
  let t1 := setVarHOLFinite lN (.val (.word (BitVec.ofNat 64 cnt))) t
  have hcmp : @evalHOLExact 64 σ _ t1.toExact (fun a => Classical.propDecidable (t1.memaddrs a))
      (.cmp .equal (vv lN) (vv lCap)) = some (.val (.word (bw (cnt = g.cap)))) := by
    rw [ConsLoop.eval_cmp_of t1 .equal _ _ _ _ (eval_vv t1 lN _ (lookup_setVar_same _ _ _))
      (eval_vv t1 lCap _ (by lk [t1]; exact lcap))]
    by_cases h : cnt = g.cap
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]
    · have : ¬ BitVec.ofNat 64 cnt = BitVec.ofNat 64 g.cap := fun e => h (by
        have := congrArg BitVec.toNat e; simp at this; omega)
      simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL, this]
  rw [ite_word t1 _ _ _ _ hcmp]
  by_cases hfull : cnt = g.cap
  · simp only [bw, hfull, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    exact Or.inl (hang_stop t1)
  simp only [bw, hfull, ↓reduceIte, ne_eq, not_true_eq_false]
  have hlt : cnt < g.cap := by omega
  have tC8 : (g.C + 8).toNat = g.C.toNat + 8 := tn8 _ (by omega)
  have hld2 : @evalHOLExact 64 σ _ t1.toExact (fun a => Classical.propDecidable (t1.memaddrs a))
      (.load .one (.op .add [vv lC0, .const 8])) = some (.val (.word (g.KH + BitVec.ofNat 64 (8 * hu)))) := by
    rw [eval_load_word t1 _ _ (eval_add2 t1 _ _ _ _ (eval_vv t1 lC0 _ (by lk [t1]; exact lc)) (eval_const t1 8))
      hT.top.1]
    show some (ValueHOL.val (t.memory (g.C + 8))) = _; rw [hT.top.2]
  rw [dec_word_eq t1 lH _ _ _ hld2]; apply ipa_dec (v := g.KH + BitVec.ofNat 64 (8 * hu))
  generalize hB : g.KH + BitVec.ofNat 64 (8 * hu) = B
  let t2 := setVarHOLFinite lH (.val (.word B)) t1
  have tK : ∀ k, k ≤ g.kcap → (g.KH + BitVec.ofNat 64 (8 * k)).toNat = g.KH.toNat + 8 * k :=
    fun k h => tn _ _ (by omega)
  have hroomv : (g.KH + BitVec.ofNat 64 (8 * g.kcap) - B) >>> (3 : BitVec 64).toNat =
      BitVec.ofNat 64 (g.kcap - hu) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (3 : BitVec 64).toNat = 3 from rfl, BitVec.toNat_ushiftRight, BitVec.toNat_sub, tK _ (Nat.le_refl _),
      ← hB, tK _ hule, toNat_ofNat_lt _ (by omega), Nat.shiftRight_eq_div_pow]
    omega
  have hcr : @evalHOLExact 64 σ _ t2.toExact (fun a => Classical.propDecidable (t2.memaddrs a))
      (.cmp .lower (.shift .lsr (.op .sub [vv lKe, vv lH]) (.const 3)) (.const 4)) =
      some (.val (.word (bw (g.kcap - hu < 4)))) := by
    rw [ConsLoop.eval_cmp_of t2 .lower (.shift .lsr (.op .sub [vv lKe, vv lH]) (.const 3)) _
      (BitVec.ofNat 64 (g.kcap - hu)) (4 : BitVec 64)
      (by rw [eval_shr t2 _ _ _ (eval_sub2 t2 _ _ _ _ (eval_vv t2 lKe _ (by lk [t2, t1]; exact lke))
        (eval_vv t2 lH _ (lookup_setVar_same _ _ _))) (by decide), hroomv])
      (eval_const t2 _)]
    by_cases h : g.kcap - hu < 4
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega
    · simp [bw, h, Flapjack.Compiler.Encoders.Asm.wordCmpHOL]; omega
  rw [ite_word t2 _ _ _ _ hcr]
  by_cases hro : g.kcap - hu < 4
  · simp only [bw, hro, ↓reduceIte, ne_eq, show ¬ (1 : BitVec 64) = 0 from by decide, not_false_eq_true]
    exact Or.inl (hang_stop t2)
  simp only [bw, hro, ↓reduceIte, ne_eq, not_true_eq_false]
  have hroom : hu + 4 ≤ g.kcap := by omega
  -- the copy
  have cw2 : ∀ y, y ∈ cscr → ∃ w, t2.locals.lookup y = some (.val (.word w)) := by
    intro y hy
    have h1 : y ≠ lH := fun e => by subst e; simp [cscr] at hy; revert hy; decide
    have h2 : y ≠ lN := fun e => by subst e; simp [cscr] at hy; revert hy; decide
    obtain ⟨w, hw⟩ := hcw y hy; exact ⟨w, by lk [t2, t1]; exact hw⟩
  obtain ⟨wa0, ha0⟩ := cw2 lWa (by decide)
  obtain ⟨wb0, hb0⟩ := cw2 lWb (by decide)
  obtain ⟨wn0, hn0⟩ := cw2 lWn (by decide)
  obtain ⟨wg0, hg0⟩ := cw2 lWg (by decide)
  let t3 := setVarHOLFinite lWa (.val (.word K)) t2
  let t4 := setVarHOLFinite lWb (.val (.word B)) t3
  let t5 := setVarHOLFinite lWn (.val (.word (BitVec.ofNat 64 L))) t4
  let t6 := setVarHOLFinite lWg (.val (.word 1)) t5
  have hcopy : evaluateHOLFiniteState t2 insCopy = evaluateHOLFiniteState t6 copyLoop := by
    unfold insCopy
    rw [seq_normal _ (ConsLoop.assign_local t2 lWa _ K wa0 (eval_vv t2 lK _ (by lk [t2, t1]; exact lK')) ha0),
      seq_normal _ (ConsLoop.assign_local t3 lWb _ B wb0 (eval_vv t3 lH _ (by lk [t3, t2])) (by lk [t3]; exact hb0)),
      seq_normal _ (ConsLoop.assign_local t4 lWn _ _ wn0 (eval_vv t4 lL _ (by lk [t4, t3, t2, t1]; exact ll))
        (by lk [t4, t3]; exact hn0)),
      seq_normal _ (ConsLoop.assign_local t5 lWg (.const 1) 1 wg0 (eval_const t5 1) (by lk [t5, t4, t3]; exact hg0))]
  have hBk : ∀ k, B + BitVec.ofNat 64 (8 * k) = g.KH + BitVec.ofNat 64 (8 * (hu + k)) := by
    intro k; rw [← hB, ofNat_add8]
  have hW : Words t6 K (enc a) := hK
  rcases copyLoop_spec t6 K B (enc a) (by omega) hW
      (fun k hk => by rw [hBk]; exact hT.hroom _ (by omega))
      (fun i k hi hk => fun e => hKout i (by omega) (by
        rw [e, hBk, inR, tK _ (by omega)]; constructor <;> omega))
      (by lk [t6, t5, t4, t3]) (by lk [t6, t5, t4]) (by lk [t6, t5]; rw [hL]) (by lk [t6]) with hs | ⟨hn6, hCp, hmem⟩
  · exact Or.inl (seq_stop t2 insCopy insStoresA (by rw [hcopy]; exact hs))
  generalize hw : evaluateHOLFiniteState t6 copyLoop = wst at hn6 hCp hmem
  obtain ⟨w1, w⟩ := wst
  simp only at hn6 hCp hmem; subst hn6
  rw [seq_normal _ (hcopy.trans hw)]
  obtain ⟨cd, cc, cg, ct, cfr, _⟩ := hCp
  have keep : ∀ y, y ∉ cscr → w.locals.lookup y = t6.locals.lookup y := by
    intro y hy; simp only [cscr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    exact cfr y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.2
  have tR : ∀ i, i < g.cap → (g.R + BitVec.ofNat 64 (16 * i)).toNat = g.R.toNat + 16 * i :=
    fun i h => tn _ _ (by omega)
  obtain ⟨r1, r2, _, _⟩ := hT.room cnt hlt
  obtain ⟨_, _, _, hsd, _⟩ := hT.slot j hj
  have tB : B.toNat = g.KH.toNat + 8 * hu := by rw [← hB]; exact tK hu hule
  have e16 : B + 16 = g.KH + BitVec.ofNat 64 (8 * (hu + 2)) := by rw [← hBk 2]; rfl
  have e24 : B + 24 = g.KH + BitVec.ofNat 64 (8 * (hu + 3)) := by rw [← hBk 3]; rfl
  rw [insStoresA_eval w g.C g.R g.S B dv dv2 (kh a) cnt j L (by omega) (by omega) (by omega)
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2, t1]; exact lr)
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2, t1])
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2])
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2, t1]; exact ll)
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2, t1]; exact ldv)
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2, t1]; exact ldv2)
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2, t1]; exact ls)
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2, t1]; exact lj)
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2, t1]; exact lc)
    (by rw [keep _ (by decide)]; lk [t6, t5, t4, t3, t2, t1]; exact lwh)
    (by rw [cd]; exact r1) (by rw [cd]; exact r2) (by rw [cd, e16]; exact hT.hroom _ (by omega))
    (by rw [cd, e24]; exact hT.hroom _ (by omega)) (by rw [cd]; exact hsd)
    (by rw [cd]; exact hT.cnt.1) (by rw [cd]; exact hT.top.1)]
  have hmem' : w.memory = wr t.memory B (enc a) := hmem
  have tS : (g.S + BitVec.ofNat 64 (8 * j)).toNat = g.S.toNat + 8 * j := tn _ _ (by omega)
  have tR8 : (g.R + BitVec.ofNat 64 (16 * cnt) + 8).toNat = g.R.toNat + 16 * cnt + 8 := by
    rw [tn8 _ (by rw [tR _ hlt]; omega), tR _ hlt]
  have tB16 : (B + 16).toNat = g.KH.toNat + 8 * hu + 16 := by rw [BitVec.toNat_add, tB]; simp; omega
  have tB24 : (B + 24).toNat = g.KH.toNat + 8 * hu + 24 := by rw [BitVec.toNat_add, tB]; simp; omega
  have tC16 : (g.C + 16).toNat = g.C.toNat + 16 := by rw [BitVec.toNat_add]; simp; omega
  -- a word below the new key's: not written
  have below : ∀ c, c.toNat < g.KH.toNat + 8 * hu → c ≠ g.R + BitVec.ofNat 64 (16 * cnt) →
      c ≠ g.R + BitVec.ofNat 64 (16 * cnt) + 8 → c ≠ g.S + BitVec.ofNat 64 (8 * j) → c ≠ g.C → c ≠ g.C + 8 →
      insMA w.memory g.C g.R g.S B dv dv2 (kh a) cnt j L c = t.memory c := by
    intro c hc h1 h2 h4 h5 h6
    rw [insMA_other _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 (ne_of_toNat (by rw [tB16]; omega))
      (ne_of_toNat (by rw [tB24]; omega)) h4 h5 h6, hmem']
    exact wr_out _ _ _ _ (fun k hk => ne_of_toNat (by rw [hBk, tK _ (by omega)]; omega))
  refine Or.inr ⟨rfl, by omega, vt_insA hT a dv dv2 j hj (by omega) hcap (by rw [hL, hL2]) hroom (by rw [hc]; exact hD0 (by omega))
    (by show insMA w.memory _ _ _ _ _ _ _ _ _ _ = _; rw [hmem', ← hB, hc, hL]) cd, cd, cc, cg, ct, fun c hcr => ?_,
    fun y hy hc' => by
      rw [keep y hc']
      simp only [cscr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc'
      obtain ⟨n1, n2, n3, n4, n5⟩ := hc'
      lk [t6, t5, t4, t3]; rfl, fun hC24 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- memory outside the region
    simp only [inR] at hcr
    show insMA w.memory _ _ _ _ _ _ _ _ _ _ c = _
    rw [insMA_other _ _ _ _ _ _ _ _ _ _ _ _ (ne_of_toNat (by rw [tR _ hlt]; omega)) (ne_of_toNat (by rw [tR8]; omega))
      (ne_of_toNat (by rw [tB16]; omega)) (ne_of_toNat (by rw [tB24]; omega)) (ne_of_toNat (by rw [tS]; omega)) (ne_of_toNat (by omega))
      (ne_of_toNat (by rw [tC8]; omega)), hmem']
    exact wr_out _ _ _ _ (fun k hk => ne_of_toNat (by rw [hBk, tK _ (by omega)]; omega))
  · -- the word at `C + 16` (below the slots)
    exact below _ (by rw [tC16]; omega) (ne_of_toNat (by rw [tR _ hlt, tC16]; omega))
      (ne_of_toNat (by rw [tR8, tC16]; omega)) (ne_of_toNat (by rw [tS, tC16]; omega))
      (ne_of_toNat (by rw [tC16]; omega)) (ne_of_toNat (by rw [tC8, tC16]; omega))
  · -- older rows kept
    rw [hc]
    intro i hi
    have tRi := tR i (by omega)
    exact below _ (by rw [tRi]; omega) (ne_of_toNat (by rw [tRi, tR _ hlt]; omega))
      (ne_of_toNat (by rw [tRi, tR8]; omega)) (ne_of_toNat (by rw [tRi, tS]; omega))
      (ne_of_toNat (by rw [tRi]; omega)) (ne_of_toNat (by rw [tRi, tC8]; omega))
  · -- the new row's key pointer
    rw [hc]
    have tRn := tR _ hlt
    show insMA w.memory _ _ _ _ _ _ _ _ _ _ _ = _
    simp only [insMA, upd]
    rw [ite_eq_right (ne_of_toNat (by rw [tRn, tC8]; omega)), ite_eq_right (ne_of_toNat (by rw [tRn]; omega)),
      ite_eq_right (ne_of_toNat (by rw [tRn, tS]; omega)), ite_eq_right (ne_of_toNat (by rw [tRn, tB24]; omega)),
      ite_eq_right (ne_of_toNat (by rw [tRn, tB16]; omega)), ite_eq_right (ne_of_toNat (by rw [tRn, tR8]; omega)),
      ite_eq_left trivial, hB]
  · -- the record's first derived word
    rw [hB]
    show insMA w.memory _ _ _ _ _ _ _ _ _ _ _ = _
    simp only [insMA, upd]
    rw [ite_eq_right (ne_of_toNat (by rw [tB16, tC8]; omega)), ite_eq_right (ne_of_toNat (by rw [tB16]; omega)),
      ite_eq_right (ne_of_toNat (by rw [tB16, tS]; omega)), ite_eq_right (ne_of_toNat (by rw [tB16, tB24]; omega)),
      ite_eq_left trivial]
  · -- the second
    rw [hB]
    show insMA w.memory _ _ _ _ _ _ _ _ _ _ _ = _
    simp only [insMA, upd]
    rw [ite_eq_right (ne_of_toNat (by rw [tB24, tC8]; omega)), ite_eq_right (ne_of_toNat (by rw [tB24]; omega)),
      ite_eq_right (ne_of_toNat (by rw [tB24, tS]; omega)), ite_eq_left trivial]
  · -- the derived array and the used heap kept
    intro c h1 h2
    exact below _ h2 (ne_of_toNat (by rw [tR _ hlt]; omega)) (ne_of_toNat (by rw [tR8]; omega))
      (ne_of_toNat (by rw [tS]; omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by rw [tC8]; omega))

end

end ConPanqueque.V
