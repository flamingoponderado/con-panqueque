import ConPanqueque.Prelude.HoistOuter

/-! # Setting up the codes and writing the hoisted order back

* `initP_step`: every code `0`, the registry's slots copied;
* `opTestP_step`: `hz_op` says whether the record named `hz_nm` is a pinned operation's;
* `outP_step`: the registry's slots rewritten in `hoistOrder` from the copy. -/

open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact Flapjack.Basis.Pure.MlString
open ConPanqueque.Logic ConPanqueque.V
open ConRon.Arena ConPanqueque.V

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

def initMods : List MlS := [hzK, hzV]

/-- **The set-up loop.** -/
theorem initP_step {C0 : Ctx} (hok : CtxOK C0) {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration}
    (hdr : DeclsRel C0 F r2 capD C0.H L) (hℓ : L.size = ℓ) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64)
    {Γ : Env} {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {a : Nat} {H : List (BitVec 64)}
    (hkept : ∀ c, c < C0.H.length → H[c]? = C0.H[c]?) (hbase : C0.H.length ≤ a) (hlen : a + 2 * ℓ ≤ H.length)
    (hfix : HzFix C0 r2 ℓ a Γ) (hK : Γ.get hzK = some 0) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (.while (.cmp .lower (vv hzK) (vv hzN)) initBody)
      (fun t => ∃ H' Γ', HzHeap C0.H r2 ℓ a (fun _ => 0) H' ∧ (∀ z, z ∉ initMods → Γ'.get z = Γ.get z) ∧
        Inv (ctxH C0 H') s Γ' [] D t) := by
  have hle : ℓ ≤ capD := by rw [← hℓ]; exact hdr.2.1
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => ∃ H' k, C' = ctxH C0 H' ∧ (∀ c, c < C0.H.length → H'[c]? = C0.H[c]?) ∧ a + 2 * ℓ ≤ H'.length ∧
      k ≤ ℓ ∧ (∀ j, j < k → H'[a + j]? = some 0 ∧ H'[a + ℓ + j]? = C0.H[r2 + 1 + j]?) ∧
      Γ'.get hzK = some (BitVec.ofNat 64 k) ∧ (∀ z, z ∉ initMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => ∃ H', C' = ctxH C0 H' ∧ HzHeap C0.H r2 ℓ a (fun _ => 0) H' ∧ (∀ z, z ∉ initMods → Γ'.get z = Γ.get z))
    (ctxH C0 H) Γ ⟨H, 0, rfl, hkept, hlen, Nat.zero_le _, fun j h => absurd h (by omega), by rw [hK]; rfl,
      fun _ _ => rfl⟩ ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨H', hC, hh', hag⟩, hq⟩ => by subst hC; exact ⟨hn, H', Γ', hh', hag, hq⟩)
  intro C' Γ' ⟨H', k, hC, hk', hl', hk, hdone, gK, hag⟩
  subst hC
  have hfx := hzFix_frame hfix (mods := initMods) hag (by decide)
  refine ⟨bw (k < ℓ), sev_lowerV _ _ _ _ _ gK hfx.n (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : k = ℓ := by have := bw_eq0' h0; omega
    subst this
    exact ⟨H', rfl, ⟨hk', hbase, hl', fun j hj => (hdone j hj).1, fun j hj => (hdone j hj).2⟩, hag⟩
  · have hlt := bw_ne0' h1
    refine step_seq (T.step_heapStoreI (ctxOK_ctxH hok) (slotE hzA hzK 0) (.const 0) (a + k)
      (by show a + k < H'.length; omega) 0 (by rw [sev_slot _ _ hzA hzK a k 0 hfx.ta gK (by omega)]; rfl) rfl) ?_
    obtain ⟨o, ho, -⟩ := regAt hdr k (by omega)
    have hoL : r2 + 1 + k < C0.H.length := lt_of_get ho
    have ho' : (H'.set (a + k) 0)[r2 + 1 + k]? = some (cellA C0 o) := by
      rw [List.getElem?_set_ne (by omega), hk' _ hoL]; exact ho
    refine step_seq (step_loadW (C := ctxH C0 (H'.set (a + k) 0)) hzV (slotE kRB hzK 1) _ _ ho' (hD _ (by simp [hzVars]))
      (by rw [sev_slot _ _ kRB hzK r2 k 1 hfx.rb gK (by omega)]; rfl)) ?_
    refine step_seq (T.step_heapStoreI (ctxOK_ctxH hok) (slotE hzCb hzK 0) (vv hzV) (a + ℓ + k)
      (by show a + ℓ + k < (H'.set (a + k) 0).length; simp; omega) (cellA C0 o)
      (by rw [sev_slot _ _ hzCb hzK (a + ℓ) k 0 (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hfx.cb)
            (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gK) (by omega)]; rfl)
      (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons])) ?_
    refine fun t ht => (step_assignI hzK (.op .add [vv hzK, .const 1]) _ (hD _ (by simp [hzVars]))
      (sev_succV _ hzK k (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gK)) t ht).imp id
      (fun ⟨hn, hq⟩ => ⟨hn, _, _, ⟨(H'.set (a + k) 0).set (a + ℓ + k) (cellA C0 o), k + 1, rfl, fun c hc => ?_,
        by simp; omega, by omega, fun j hj => ?_,
        by simp (config := {decide := true}) [T.Env.get_cons], fun z hz' => ?_⟩, hq⟩)
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hk' c hc
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
        exact hdone j hj
      · refine ⟨?_, ?_⟩
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
        · rw [List.getElem?_set_self (by simp; omega), ho]
    · rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, initMods])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, initMods]))]
      exact hag z hz'

def opTestMods : List MlS := [hzX, hzOp]

/-- **The operation test.** -/
theorem opTestP_step {C : Ctx} {s : AState} {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {P : Pins}
    (hEB : ∀ j, ecell C j = ConPanqueque.Start.ecb j) (hb : ConPanqueque.Start.PinBlock C.EH P) (h63 : P.names.size = 63)
    (nm : NIdx) :
    ∀ (tbl : List (Nat × List Nat)), (∀ og ∈ tbl, og ∈ opTable) → ∀ (Γ : Env) (m0 : Bool),
      Γ.get hzNm = some (Enc.idxW nm) → Γ.get hzOp = some (boolW m0) →
      Step (Inv (σ := σ) C s Γ [] D) (opTestP tbl)
        (fun t => ∃ Γ', Γ'.get hzOp = some (boolW (m0 || tbl.any (fun og => nm == P.names[og.1]!))) ∧
          (∀ z, z ∉ opTestMods → Γ'.get z = Γ.get z) ∧ Inv C s Γ' [] D t)
  | [], _, Γ, m0, _, hOp => fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ =>
      ⟨hn, Γ, by simpa using hOp, fun _ _ => rfl, hq⟩)
  | (o, gs) :: tbl, hsub, Γ, m0, hNm, hOp => by
    have hog := hsub _ (List.mem_cons_self ..)
    have ho63 := (opTable_lt _ hog).1
    unfold opTestP
    refine step_seq (ConPanqueque.Start.step_envLoadI hzX _ (80 + o) _ (hD _ (by simp [hzVars]))
      (by simp [sev]; exact (hEB (80 + o)).symm) (pinWord hb h63 o ho63)) ?_
    refine step_seq (Q := fun t => ∃ Γ2, Γ2.get hzOp = some (boolW (m0 || (nm == P.names[o]!))) ∧
        (∀ z, z ∉ opTestMods → Γ2.get z = Γ.get z) ∧ Inv C s Γ2 [] D t)
      (step_ifI _ _ (sev_eqv _ hzNm hzX (Enc.idxW nm) (Enc.idxW P.names[o]!)
        (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hNm) (by simp (config := {decide := true}) [T.Env.get_cons]))
        (fun he => ?_) (fun he => ?_)) ?_
    · have hne : nm = P.names[o]! := Enc.idxW_inj (ite10_ne he)
      refine fun t ht => (step_assignI hzOp (.const 1) (boolW true) (hD _ (by simp [hzVars])) rfl t ht).imp id
        (fun ⟨hn, hq⟩ => ⟨hn, _, by simp (config := {decide := true}) [T.Env.get_cons, hne], fun z hz' => ?_, hq⟩)
      rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, opTestMods])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, opTestMods]))]
    · have hne : nm ≠ P.names[o]! := fun e => ite10_eq he (by rw [e])
      refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, _, ?_,
        fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, opTestMods]))], hq⟩)
      rw [get_cons_ne _ _ _ _ (by decide), hOp, beq_eq_false_iff_ne.mpr hne, Bool.or_false]
    · intro t ⟨Γ2, gOp2, hag2, ht2⟩
      refine (opTestP_step hD hEB hb h63 nm tbl (fun og h => hsub og (List.mem_cons_of_mem _ h)) Γ2 _
        (by rw [hag2 _ (by decide)]; exact hNm) gOp2 t ht2).imp id
        (fun ⟨hn, Γ3, gOp3, hag3, hq⟩ => ⟨hn, Γ3, by rw [gOp3]; simp only [List.any_cons, Bool.or_assoc],
          fun z hz' => by rw [hag3 z hz']; exact hag2 z hz', hq⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

theorem range_prefix {k n : Nat} (h : k ≤ n) : List.range k <+: List.range n := by
  rw [show n = k + (n - k) by omega, List.range_add]
  exact List.prefix_append _ _

theorem hoistOrder_split (tgt : Nat → Option Nat) {n p : Nat} (hp : p < n) :
    ∃ B, hoistOrder tgt n = (List.range p).flatMap (segOf tgt n) ++ segOf tgt n p ++ B := by
  obtain ⟨B, hB⟩ := range_prefix (show p + 1 ≤ n by omega)
  refine ⟨B.flatMap (segOf tgt n), ?_⟩
  unfold hoistOrder
  rw [← hB, List.range_succ]
  simp [List.flatMap_append]

theorem hoistOrder_prefix (tgt : Nat → Option Nat) {n p : Nat} (hp : p < n) {X : List Nat} (hX : X <+: segOf tgt n p) :
    (List.range p).flatMap (segOf tgt n) ++ X <+: hoistOrder tgt n := by
  obtain ⟨B, hB⟩ := hoistOrder_split tgt hp
  rw [hB, List.append_assoc]
  exact (List.prefix_append_right_inj _).mpr (hX.trans (List.prefix_append _ _))

theorem hoistOrder_length {tgt : Nat → Option Nat} {n : Nat} (ht : ∀ k t, k < n → tgt k = some t → t < n) :
    (hoistOrder tgt n).length = n := by
  have hp := hoistOrder_pairwise tgt n
  have hnd : (hoistOrder tgt n).Nodup := hp.imp (fun {a b} h e => by subst e; exact keyLt_irrefl _ h)
  have hperm : (hoistOrder tgt n).Perm (List.range n) := by
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro x; rw [mem_hoistOrder ht, List.mem_range]
  rw [hperm.length_eq, List.length_range]

theorem filter_range_succ (f : Nat → Bool) (k : Nat) :
    (List.range (k + 1)).filter f = (List.range k).filter f ++ (if f k then [k] else []) := by
  rw [List.range_succ, List.filter_append]; simp [List.filter_cons]

theorem flatMap_range_succ (g : Nat → List Nat) (p : Nat) :
    (List.range (p + 1)).flatMap g = (List.range p).flatMap g ++ g p := by
  rw [List.range_succ, List.flatMap_append]; simp

theorem codeOf_eq_dbl {o : Option Nat} {p : Nat} : codeOf o = 2 * p + 2 ↔ o = some p := by
  cases o <;> simp [codeOf]

theorem codeOf_eq_zero {o : Option Nat} : codeOf o = 0 ↔ o = none := by
  cases o <;> simp [codeOf]

theorem codeOf_le {o : Option Nat} {ℓ : Nat} (h : ∀ t, o = some t → t < ℓ) : codeOf o ≤ 2 * ℓ := by
  cases o with
  | none => simp [codeOf]
  | some t => have := h t rfl; simp [codeOf]; omega

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- The heap while the registry is rewritten: the slots below `w`'s length hold the copies of `w`'s records. -/
structure OutSt (H0 : List (BitVec 64)) (r2 capD ℓ a : Nat) (tgt : Nat → Option Nat) (H : List (BitVec 64))
    (w : List Nat) : Prop where
  kept : ∀ c, c < H0.length → (c < r2 + 1 ∨ r2 + 1 + capD ≤ c) → H[c]? = H0[c]?
  base : H0.length ≤ a
  len : a + 2 * ℓ ≤ H.length
  t : ∀ k, k < ℓ → H[a + k]? = some (BitVec.ofNat 64 (codeOf (tgt k)))
  cp : ∀ k, k < ℓ → H[a + ℓ + k]? = H0[r2 + 1 + k]?
  out : ∀ j (hj : j < w.length), H[r2 + 1 + j]? = H0[r2 + 1 + w[j]]?

/-- Writing record `x`'s copy at slot `|w|`. -/
theorem outSt_write {H0 : List (BitVec 64)} {r2 capD ℓ a : Nat} {tgt : Nat → Option Nat} {H : List (BitVec 64)}
    {w : List Nat} (h : OutSt H0 r2 capD ℓ a tgt H w) (hw : w.length < capD) {x : Nat} {v : BitVec 64}
    (hv : H0[r2 + 1 + x]? = some v) (hH0 : r2 + 1 + capD ≤ H0.length) :
    OutSt H0 r2 capD ℓ a tgt (H.set (r2 + 1 + w.length) v) (w ++ [x]) := by
  have hl := h.len
  have hb := h.base
  refine ⟨fun c hc hc' => ?_, hb, by simp; omega, fun k hk => ?_, fun k hk => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact h.kept c hc hc'
  · rw [List.getElem?_set_ne (by omega)]; exact h.t k hk
  · rw [List.getElem?_set_ne (by omega)]; exact h.cp k hk
  · simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [List.getElem?_set_ne (by omega), List.getElem_append_left hj]; exact h.out j hj
    · rw [List.getElem?_set_self (by omega), List.getElem_append_right (by omega)]; simp [hv]

def moveMods : List MlS := [hzV, hzW, hzK]

theorem hz_outKeeps {H0 : List (BitVec 64)} {r2 capD ℓ a : Nat} {tgt : Nat → Option Nat} {H : List (BitVec 64)}
    {w : List Nat} (h : OutSt H0 r2 capD ℓ a tgt H w) {F : Nat} (hF : r2 + 1 + capD ≤ F) : KeepsAbove F H0 H :=
  fun c hc v hv => by rw [h.kept c (lt_of_get hv) (Or.inr (by omega))]; exact hv

/-- **The records moving to `p`**, written in index order. -/
theorem moveP_step {C0 : Ctx} (hok : CtxOK C0) {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration}
    (hdr : DeclsRel C0 F r2 capD C0.H L) (hℓ : L.size = ℓ) (hcap : 8 * (r2 + 1 + capD) < 2 ^ 64)
    {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {a : Nat} {tgt : Nat → Option Nat}
    (htl : ∀ k t, k < ℓ → tgt k = some t → t < ℓ) {p : Nat} (hp : p < ℓ) (A : List Nat)
    (hA : ∀ X, X <+: segOf tgt ℓ p → A ++ X <+: hoistOrder tgt ℓ) (hlen : (hoistOrder tgt ℓ).length = ℓ) :
    ∀ (Γ : Env) (H : List (BitVec 64)), OutSt C0.H r2 capD ℓ a tgt H A → HzFix C0 r2 ℓ a Γ →
      Γ.get hzK = some 0 → Γ.get hzW = some (BitVec.ofNat 64 A.length) →
      Γ.get hzP2 = some (BitVec.ofNat 64 (2 * p + 2)) →
      Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (.while (.cmp .lower (vv hzK) (vv hzN)) moveBody)
        (fun t => ∃ H' Γ', OutSt C0.H r2 capD ℓ a tgt H' (A ++ (List.range ℓ).filter (fun k => tgt k == some p)) ∧
          Γ'.get hzW = some (BitVec.ofNat 64 (A ++ (List.range ℓ).filter (fun k => tgt k == some p)).length) ∧
          (∀ z, z ∉ moveMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t) := by
  intro Γ H ho hfix hK hW hP2
  have hle : ℓ ≤ capD := by rw [← hℓ]; exact hdr.2.1
  have hH0 : r2 + 1 + capD ≤ C0.H.length := by have := hdr.2.2.1; have := hdr.2.2.2.1; omega
  let fp : Nat → Bool := fun k => tgt k == some p
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => ∃ H' k, C' = ctxH C0 H' ∧ k ≤ ℓ ∧ OutSt C0.H r2 capD ℓ a tgt H' (A ++ (List.range k).filter fp) ∧
      Γ'.get hzK = some (BitVec.ofNat 64 k) ∧ Γ'.get hzW = some (BitVec.ofNat 64 (A ++ (List.range k).filter fp).length) ∧
      (∀ z, z ∉ moveMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => ∃ H', C' = ctxH C0 H' ∧ OutSt C0.H r2 capD ℓ a tgt H' (A ++ (List.range ℓ).filter fp) ∧
      Γ'.get hzW = some (BitVec.ofNat 64 (A ++ (List.range ℓ).filter fp).length) ∧
      (∀ z, z ∉ moveMods → Γ'.get z = Γ.get z))
    (ctxH C0 H) Γ ⟨H, 0, rfl, Nat.zero_le _, by simpa using ho, by rw [hK]; rfl, by simpa using hW, fun _ _ => rfl⟩
    ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨H', hC, ho', gW, hag⟩, hq⟩ => by subst hC; exact ⟨hn, H', Γ', ho', gW, hag, hq⟩)
  intro C' Γ' ⟨H', k, hC, hk, ho', gK, gW, hag⟩
  subst hC
  have hfx := hzFix_frame hfix (mods := moveMods) hag (by decide)
  refine ⟨bw (k < ℓ), sev_lowerV _ _ _ _ _ gK hfx.n (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : k = ℓ := by have := bw_eq0' h0; omega
    subst this; exact ⟨H', rfl, ho', gW, hag⟩
  · have hlt := bw_ne0' h1
    have hcl := codeOf_le (fun t' h => htl k t' hlt h)
    refine step_seq (step_loadW (C := ctxH C0 H') hzV (slotE hzA hzK 0) (a + k) _ (ho'.t k hlt) (hD _ (by simp [hzVars]))
      (by rw [sev_slot _ _ hzA hzK a k 0 hfx.ta gK (by omega)]; rfl)) ?_
    have gP2 : Γ'.get hzP2 = some (BitVec.ofNat 64 (2 * p + 2)) := by rw [hag _ (by decide)]; exact hP2
    have hpre : ∀ k', k' ≤ ℓ → (List.range k').filter fp <+: segOf tgt ℓ p := fun k' hk' =>
      ((range_prefix hk').filter fp).trans (List.prefix_append _ _)
    refine step_seq (Q := fun t => ∃ H2 Γ2, OutSt C0.H r2 capD ℓ a tgt H2 (A ++ (List.range (k + 1)).filter fp) ∧
        Γ2.get hzK = some (BitVec.ofNat 64 k) ∧
        Γ2.get hzW = some (BitVec.ofNat 64 (A ++ (List.range (k + 1)).filter fp).length) ∧
        (∀ z, z ∉ moveMods → Γ2.get z = Γ.get z) ∧ Inv (ctxH C0 H2) s Γ2 [] D t)
      (step_ifI _ _ (sev_eqv _ hzV hzP2 (BitVec.ofNat 64 (codeOf (tgt k))) _ (by simp (config := {decide := true}) [T.Env.get_cons])
        (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gP2)) (fun he => ?_) (fun he => ?_)) ?_
    · -- moves to `p`: written
      have hcode : codeOf (tgt k) = 2 * p + 2 := (bv_eq_iff (by omega) (by omega)).mp (ite10_ne he)
      have htk : tgt k = some p := codeOf_eq_dbl.mp hcode
      have hfk : fp k = true := by simp [fp, htk]
      have hrw : (List.range (k + 1)).filter fp = (List.range k).filter fp ++ [k] := by
        rw [filter_range_succ, ite_eq_left hfk]
      obtain ⟨o, hoo, -⟩ := regAt hdr k (by omega)
      have hcp : H'[a + ℓ + k]? = some (cellA C0 o) := by rw [ho'.cp k hlt]; exact hoo
      refine step_seq (step_loadW (C := ctxH C0 H') hzV (slotE hzCb hzK 0) (a + ℓ + k) _ hcp (hD _ (by simp [hzVars]))
        (by rw [sev_slot _ _ hzCb hzK (a + ℓ) k 0 (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hfx.cb)
          (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gK) (by omega)]; rfl)) ?_
      -- the slot is in the registry: the written list stays a prefix of the order
      have hwl : (A ++ (List.range k).filter fp).length < ℓ := by
        have := (hA _ (hpre (k + 1) (by omega))).length_le
        rw [hlen, hrw] at this; simp at this ⊢; omega
      have hw := (A ++ (List.range k).filter fp).length
      refine step_seq (T.step_heapStoreI (ctxOK_ctxH hok) (slotE kRB hzW 1) (vv hzV)
        (r2 + 1 + (A ++ (List.range k).filter fp).length) (by show _ < H'.length; have := ho'.len; have := ho'.base; omega)
        (cellA C0 o)
        (by rw [sev_slot _ _ kRB hzW r2 _ 1 (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact hfx.rb)
          (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gW) (by omega)]
            ; rfl)
        (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons])) ?_
      refine fun t ht => (step_assignI hzW (.op .add [vv hzW, .const 1])
        (BitVec.ofNat 64 ((A ++ (List.range k).filter fp).length + 1)) (hD _ (by simp [hzVars]))
        (sev_succV _ hzW _ (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gW)) t ht).imp id
        (fun ⟨hn, hq⟩ => ⟨hn, H'.set (r2 + 1 + (A ++ (List.range k).filter fp).length) (cellA C0 o), _,
          by rw [hrw, ← List.append_assoc]; exact outSt_write ho' (by omega) hoo hH0,
          by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gK,
          by rw [hrw]; simp (config := {decide := true}) [T.Env.get_cons]; first | rfl | (congr 1; simp; omega),
          fun z hz' => by
            rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, moveMods])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, moveMods])),
              get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, moveMods]))]; exact hag z hz', hq⟩)
    · have hfk : fp k = false := by
        cases e : fp k
        · rfl
        · simp only [fp, beq_iff_eq] at e
          exact absurd (codeOf_eq_dbl.mpr e) (fun h => ite10_eq he (by rw [h]))
      have hrw : (List.range (k + 1)).filter fp = (List.range k).filter fp := by
        rw [filter_range_succ, ite_eq_right (by simp [hfk])]; simp
      refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H', _, by rw [hrw]; exact ho',
        by rw [get_cons_ne _ _ _ _ (by decide)]; exact gK, by rw [hrw, get_cons_ne _ _ _ _ (by decide)]; exact gW,
        fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, moveMods]))]; exact hag z hz', hq⟩)
    · intro t ⟨H2, Γ2, ho2, gK2, gW2, hag2, ht2⟩
      refine (step_assignI hzK (.op .add [vv hzK, .const 1]) _ (hD _ (by simp [hzVars])) (sev_succV _ hzK k gK2) t ht2).imp id
        (fun ⟨hn, hq⟩ => ⟨hn, _, _, ⟨H2, k + 1, rfl, by omega, ho2, by simp (config := {decide := true}) [T.Env.get_cons],
          by rw [get_cons_ne _ _ _ _ (by decide)]; exact gW2,
          fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, moveMods]))]; exact hag2 z hz'⟩, hq⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

theorem sub_not_mem {l1 l2 : List MlS} (h : ∀ x ∈ l1, x ∈ l2) {z : MlS} (hz : z ∉ l2) : z ∉ l1 :=
  fun e => hz (h z e)

def outMods : List MlS := [hzD, hzTg, hzOp, hzNm, hzX, hzP2, hzK, hzV, hzW, hzP]

theorem outMods_fix : ∀ z ∈ hzFixed, z ∉ outMods := by decide

/-- A target is an operation's record. -/
theorem tgtW_op {st : EStore} {P : Pins} {L : Array IDeclaration} {k p : Nat} (h : tgtW st P.names L k = some p) :
    ∃ o gs, (o, gs) ∈ opTable ∧ OpAt P L p o := by
  obtain ⟨j, o, gs, hog, hop, -⟩ := reach_seed_of (tgtOf_some h).2.1
  exact ⟨o, gs, hog, hop⟩

/-- **One position of the write-back.** -/
theorem outBody_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {Γ : Env} {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {a : Nat}
    {H : List (BitVec 64)} {p : Nat} (hp : p < ℓ)
    (ho : OutSt C0.H r2 capD ℓ a (tgtW s.store P.names L) H ((List.range p).flatMap (segOf (tgtW s.store P.names L) ℓ)))
    (hfix : HzFix C0 r2 ℓ a Γ) (hP : Γ.get hzP = some (BitVec.ofNat 64 p))
    (hW : Γ.get hzW = some (BitVec.ofNat 64 ((List.range p).flatMap (segOf (tgtW s.store P.names L) ℓ)).length)) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) outBody
      (fun t => ∃ H' Γ', OutSt C0.H r2 capD ℓ a (tgtW s.store P.names L) H'
          ((List.range (p + 1)).flatMap (segOf (tgtW s.store P.names L) ℓ)) ∧
        Γ'.get hzP = some (BitVec.ofNat 64 (p + 1)) ∧
        Γ'.get hzW = some (BitVec.ofNat 64 ((List.range (p + 1)).flatMap (segOf (tgtW s.store P.names L) ℓ)).length) ∧
        (∀ z, z ∉ outMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t) := by
  let tgt := tgtW s.store P.names L
  let A := (List.range p).flatMap (segOf tgt ℓ)
  have hℓ8 := hz.hℓ61
  have hle := hz.hℓcap
  have hcap := hz.hcap
  have hH0 : r2 + 1 + capD ≤ C0.H.length := by have := hz.hdr.2.2.1; have := hz.hdr.2.2.2.1; omega
  have htl : ∀ k t, k < ℓ → tgt k = some t → t < ℓ := fun k t _ h => by
    have := (tgtW_lt h).1; rw [hz.hℓ] at this; exact this
  have hlen : (hoistOrder tgt ℓ).length = ℓ := hoistOrder_length htl
  have hpref : ∀ X, X <+: segOf tgt ℓ p → A ++ X <+: hoistOrder tgt ℓ := fun X hX => hoistOrder_prefix tgt hp hX
  unfold outBody
  obtain ⟨op, hop0, hrp⟩ := regAt hz.hdr p (by rw [hz.hℓ]; exact hp)
  rw [← getElem!_pos L p (by rw [hz.hℓ]; exact hp)] at hrp
  have hrpH := recEnc_keeps hrp (hz_outKeeps ho (by have := hz.hdr.2.2.1; omega))
  have hcp : H[a + ℓ + p]? = some (cellA C0 op) := by rw [ho.cp p hp]; exact hop0
  refine step_seq (step_loadW (C := ctxH C0 H) hzD (slotE hzCb hzP 0) _ _ hcp (hD _ (by simp [hzVars]))
    (by rw [sev_slot _ _ hzCb hzP (a + ℓ) p 0 hfix.cb hP (by omega)]; rfl)) ?_
  refine step_seq (step_loadW (C := ctxH C0 H) hzTg (vv hzD) op _ (recEnc_tag hrpH) (hD _ (by simp [hzVars]))
    (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons]; rfl)) ?_
  refine step_seq (step_assignI hzOp (.const 0) (boolW false) (hD _ (by simp [hzVars])) rfl) ?_
  let Γ1 : Env := (hzOp, boolW false) :: (hzTg, BitVec.ofNat 64 (tagOf L[p]!)) :: (hzD, cellA C0 op) :: Γ
  let m1 : List MlS := [hzD, hzTg, hzOp, hzNm, hzX]
  have g1 : ∀ z, z ∉ m1 → Γ1.get z = Γ.get z := fun z hz' => by
    rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [m1, e])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [m1, e])),
      get_cons_ne _ _ _ _ (fun e => hz' (by simp [m1, e]))]
  -- is `p` an operation's record?
  refine step_cont (Q := fun t => ∃ Γ2 b, Γ2.get hzOp = some (boolW b) ∧ (b = false → ∀ k, tgt k ≠ some p) ∧
      (∀ z, z ∉ m1 → Γ2.get z = Γ.get z) ∧ Inv (ctxH C0 H) s Γ2 [] D t)
    (step_ifI _ _ (sev_eqC Γ1 hzTg 1 (BitVec.ofNat 64 (tagOf L[p]!)) (by simp (config := {decide := true}) [Γ1, T.Env.get_cons]))
      (fun h1 => ?_) (fun h1 => ?_)) (fun t ⟨Γ2, b, gOp2, hb, hag2, ht2⟩ => ?_)
  · have ht1 : tagOf L[p]! = 1 := tagOf_inj (tagOf_lt _) (by omega) (ite10_ne h1)
    have hex : ∃ cv v hh', L[p]! = IDeclaration.defnDecl cv v hh' := by
      cases e : L[p]! with
      | defnDecl cv v hh' => exact ⟨cv, v, hh', rfl⟩
      | _ => rw [e] at ht1; simp [tagOf] at ht1
    obtain ⟨cv, v, hh', hdp⟩ := hex
    have hname := name_of_val hrpH (by rw [hdp]; rfl)
    rw [show valName L[p]! = cv.name by rw [hdp]; rfl] at hname
    refine step_seq (step_loadW (C := ctxH C0 H) hzNm (offE hzD 1) (op + 1) _ hname (hD _ (by simp [hzVars]))
      (sev_off _ _ hzD op 1 (by simp (config := {decide := true}) [T.Env.get_cons]; rfl))) ?_
    refine fun t ht => (opTestP_step (C := ctxH C0 H) hD (fun j => hz.hEB j) hz.hb hz.h63 cv.name opTable (fun og h => h)
      ((hzNm, Enc.idxW cv.name) :: Γ1) false
      (by simp (config := {decide := true}) [T.Env.get_cons]) (by simp (config := {decide := true}) [Γ1, T.Env.get_cons]) t ht).imp id
      (fun ⟨hn, Γ2, gOp2, hag2, hq⟩ => ⟨hn, Γ2, _, gOp2, fun hb k hk => ?_, fun z hz' => ?_, hq⟩)
    · obtain ⟨o, gs, hog, ⟨cv', v', hh2, hd2, hn2⟩⟩ := tgtW_op hk
      rw [hdp] at hd2; cases hd2
      simp only [Bool.false_or] at hb
      have : opTable.any (fun og => cv.name == P.names[og.1]!) = true :=
        List.any_eq_true.mpr ⟨(o, gs), hog, by simp [hn2]⟩
      rw [hb] at this; cases this
    · have hzm : z ∉ opTestMods := fun e => hz' (by
        simp only [opTestMods, List.mem_cons, List.not_mem_nil, or_false] at e; rcases e with rfl | rfl <;> simp [m1])
      rw [hag2 z hzm,
        get_cons_ne _ _ _ _ (fun e => hz' (by simp [m1, e]))]; exact g1 z hz'
  · have hn1 : tagOf L[p]! ≠ 1 := fun e => ite10_eq h1 (by rw [e])
    refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, Γ1, false,
      by simp (config := {decide := true}) [Γ1, T.Env.get_cons], fun _ k hk => ?_, g1, hq⟩)
    obtain ⟨o, gs, hog, ⟨cv', v', hh2, hd2, hn2⟩⟩ := tgtW_op hk
    rw [hd2] at hn1; exact hn1 rfl
  refine step_here ?_ ht2
  have hfx2 := hzFix_frame hfix (mods := m1) hag2 (by decide)
  have gP2 : Γ2.get hzP = some (BitVec.ofNat 64 p) := by rw [hag2 _ (by decide)]; exact hP
  have gW2 : Γ2.get hzW = some (BitVec.ofNat 64 A.length) := by rw [hag2 _ (by decide)]; exact hW
  let fp : Nat → Bool := fun k => tgt k == some p
  let m2 : List MlS := [hzD, hzTg, hzOp, hzNm, hzX, hzP2, hzK, hzV, hzW]
  -- the records moving to `p`
  refine step_cont (Q := fun t => ∃ H3 Γ3, OutSt C0.H r2 capD ℓ a tgt H3 (A ++ (List.range ℓ).filter fp) ∧
      Γ3.get hzW = some (BitVec.ofNat 64 (A ++ (List.range ℓ).filter fp).length) ∧
      (∀ z, z ∉ m2 → Γ3.get z = Γ.get z) ∧ Inv (ctxH C0 H3) s Γ3 [] D t)
    (step_ifI _ _ (sev_eqC _ hzOp 0 _ gOp2) (fun h0 => ?_) (fun h0 => ?_)) (fun t ⟨H3, Γ3, ho3, gW3, hag3, ht3⟩ => ?_)
  · -- not an operation: none moves to `p`
    have hbf : b = false := by
      cases b
      · rfl
      · exact absurd (ite10_ne h0) (by decide)
    have hnil : (List.range ℓ).filter fp = [] := List.filter_eq_nil_iff.mpr (fun k _ => by
      simp only [fp, beq_iff_eq]; exact hb hbf k)
    refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H, Γ2, by rw [hnil]; simpa using ho,
      by rw [hnil]; simpa using gW2, fun z hz' => hag2 z (sub_not_mem (by decide) hz'), hq⟩)
  · refine step_seq (step_assignI hzP2 _ (BitVec.ofNat 64 (2 * p + 2)) (hD _ (by simp [hzVars])) (sev_dbl _ hzP p 2 gP2 (by omega))) ?_
    refine step_seq (step_assignI hzK (.const 0) 0 (hD _ (by simp [hzVars])) rfl) ?_
    have gag : ∀ z, z ∉ m2 → T.Env.get ((hzK, 0) :: (hzP2, BitVec.ofNat 64 (2 * p + 2)) :: Γ2) z = Γ.get z := fun z hz' => by
      rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, m2])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, m2]))]
      exact hag2 z (sub_not_mem (by decide) hz')
    refine fun t ht => (moveP_step hz.hok hz.hdr hz.hℓ hz.hcap hD htl hp A hpref hlen _ H ho
      (hzFix_frame hfix gag (by decide)) (by simp (config := {decide := true}) [T.Env.get_cons])
      (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gW2)
      (by simp (config := {decide := true}) [T.Env.get_cons]) t ht).imp id
      (fun ⟨hn, H3, Γ3, ho3, gW3, hag3, hq⟩ => ⟨hn, H3, Γ3, ho3, gW3,
        fun z hz' => by rw [hag3 z (sub_not_mem (by decide) hz')]; exact gag z hz', hq⟩)
  · -- `p` itself, unless it moved
    refine step_here ?_ ht3
    have hfx3 := hzFix_frame hfix (mods := m2) hag3 (by decide)
    have gP3 : Γ3.get hzP = some (BitVec.ofNat 64 p) := by rw [hag3 _ (by decide)]; exact hP
    have hcl := codeOf_le (fun t' h => htl p t' hp h)
    refine step_seq (step_loadW (C := ctxH C0 H3) hzV (slotE hzA hzP 0) (a + p) _ (ho3.t p hp) (hD _ (by simp [hzVars]))
      (by rw [sev_slot _ _ hzA hzP a p 0 hfx3.ta gP3 (by omega)]; rfl)) ?_
    have hseg : (List.range (p + 1)).flatMap (segOf tgt ℓ) = (A ++ (List.range ℓ).filter fp) ++
        (if tgt p = none then [p] else []) := by
      rw [flatMap_range_succ]; simp only [segOf, A, List.append_assoc]; rfl
    refine step_seq (Q := fun t => ∃ H4 Γ4, OutSt C0.H r2 capD ℓ a tgt H4 ((List.range (p + 1)).flatMap (segOf tgt ℓ)) ∧
        Γ4.get hzW = some (BitVec.ofNat 64 ((List.range (p + 1)).flatMap (segOf tgt ℓ)).length) ∧
        (∀ z, z ∉ m2 → Γ4.get z = Γ.get z) ∧ Inv (ctxH C0 H4) s Γ4 [] D t)
      (step_ifI _ _ (sev_eqC _ hzV 0 (BitVec.ofNat 64 (codeOf (tgt p))) (by simp (config := {decide := true}) [T.Env.get_cons]))
        (fun h0 => ?_) (fun h0 => ?_)) ?_
    · have hc0 : codeOf (tgt p) = 0 := (bv_eq_iff (by omega) (by omega)).mp (ite10_ne h0)
      have htp : tgt p = none := codeOf_eq_zero.mp hc0
      rw [hseg, ite_eq_left htp]
      have hcpp : H3[a + ℓ + p]? = some (cellA C0 op) := by rw [ho3.cp p hp]; exact hop0
      refine step_seq (step_loadW (C := ctxH C0 H3) hzV (slotE hzCb hzP 0) (a + ℓ + p) _ hcpp (hD _ (by simp [hzVars]))
        (by rw [sev_slot _ _ hzCb hzP (a + ℓ) p 0 (by rw [get_cons_ne _ _ _ _ (by decide)]; exact hfx3.cb)
          (by rw [get_cons_ne _ _ _ _ (by decide)]; exact gP3) (by omega)]; rfl)) ?_
      have hwl : (A ++ (List.range ℓ).filter fp).length < ℓ := by
        have := (hpref _ (show (List.range ℓ).filter fp ++ [p] <+: segOf tgt ℓ p by
          simp only [segOf, ite_eq_left htp]; exact List.prefix_refl _)).length_le
        rw [hlen] at this; simp at this ⊢; omega
      refine step_seq (T.step_heapStoreI (ctxOK_ctxH hz.hok) (slotE kRB hzW 1) (vv hzV) (r2 + 1 + (A ++ (List.range ℓ).filter fp).length)
        (by show _ < H3.length; have := ho3.len; have := ho3.base; omega) (cellA C0 op)
        (by rw [sev_slot _ _ kRB hzW r2 _ 1 (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact hfx3.rb)
          (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gW3) (by omega)]; rfl)
        (by simp (config := {decide := true}) [sev, vv, T.Env.get_cons])) ?_
      refine fun t ht => (step_assignI hzW (.op .add [vv hzW, .const 1]) (BitVec.ofNat 64 ((A ++ (List.range ℓ).filter fp).length + 1)) (hD _ (by simp [hzVars]))
        (sev_succV _ hzW _ (by rw [get_cons_ne _ _ _ _ (by decide), get_cons_ne _ _ _ _ (by decide)]; exact gW3)) t ht).imp id
        (fun ⟨hn, hq⟩ => ⟨hn, H3.set (r2 + 1 + (A ++ (List.range ℓ).filter fp).length) (cellA C0 op), _, outSt_write ho3 (by omega) hop0 hH0,
          by simp (config := {decide := true}) [T.Env.get_cons, Nat.add_assoc],
          fun z hz' => by
            rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, m2])), get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, m2])),
              get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, m2]))]; exact hag3 z hz', hq⟩)
    · have hc0 : codeOf (tgt p) ≠ 0 := fun e => ite10_eq h0 (by rw [e])
      have htp : tgt p ≠ none := fun e => hc0 (codeOf_eq_zero.mpr e)
      rw [hseg, ite_eq_right htp, List.append_nil]
      refine fun t ht => (step_skipI t ht).imp id (fun ⟨hn, hq⟩ => ⟨hn, H3, _, ho3,
        by rw [get_cons_ne _ _ _ _ (by decide)]; exact gW3,
        fun z hz' => by rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, m2]))]; exact hag3 z hz', hq⟩)
    · intro t ⟨H4, Γ4, ho4, gW4, hag4, ht4⟩
      have gP4 : Γ4.get hzP = some (BitVec.ofNat 64 p) := by rw [hag4 _ (by decide)]; exact hP
      refine (step_assignI hzP (.op .add [vv hzP, .const 1]) _ (hD _ (by simp [hzVars])) (sev_succV _ hzP p gP4) t ht4).imp id
        (fun ⟨hn, hq⟩ => ⟨hn, H4, _, ho4, by simp (config := {decide := true}) [T.Env.get_cons],
          by rw [get_cons_ne _ _ _ _ (by decide)]; exact gW4,
          fun z hz' => by
            rw [get_cons_ne _ _ _ _ (fun e => hz' (by simp [e, outMods])), hag4 z (sub_not_mem (by decide) hz')], hq⟩)

end ConPanqueque.Prelude

namespace ConPanqueque.Prelude

open ConPanqueque.Front ConPanqueque.T

variable {σ : Type}

/-- **The write-back loop.** -/
theorem outP_step {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {Γ : Env} {D : List MlS} (hD : ∀ x ∈ hzVars, x ∈ D) {a : Nat}
    {H : List (BitVec 64)} (ho : OutSt C0.H r2 capD ℓ a (tgtW s.store P.names L) H [])
    (hfix : HzFix C0 r2 ℓ a Γ) (hP : Γ.get hzP = some 0) (hW : Γ.get hzW = some 0) :
    Step (Inv (σ := σ) (ctxH C0 H) s Γ [] D) (.while (.cmp .lower (vv hzP) (vv hzN)) outBody)
      (fun t => ∃ H' Γ', OutSt C0.H r2 capD ℓ a (tgtW s.store P.names L) H' (hoistOrder (tgtW s.store P.names L) ℓ) ∧
        (∀ z, z ∉ outMods → Γ'.get z = Γ.get z) ∧ Inv (ctxH C0 H') s Γ' [] D t) := by
  have hℓ8 := hz.hℓ61
  refine fun t ht => (step_whileCE (s := s) (D := D) _ _
    (fun C' Γ' => ∃ H' p, C' = ctxH C0 H' ∧ p ≤ ℓ ∧
      OutSt C0.H r2 capD ℓ a (tgtW s.store P.names L) H' ((List.range p).flatMap (segOf (tgtW s.store P.names L) ℓ)) ∧
      Γ'.get hzP = some (BitVec.ofNat 64 p) ∧
      Γ'.get hzW = some (BitVec.ofNat 64 ((List.range p).flatMap (segOf (tgtW s.store P.names L) ℓ)).length) ∧
      (∀ z, z ∉ outMods → Γ'.get z = Γ.get z))
    (fun C' Γ' => ∃ H', C' = ctxH C0 H' ∧
      OutSt C0.H r2 capD ℓ a (tgtW s.store P.names L) H' (hoistOrder (tgtW s.store P.names L) ℓ) ∧
      (∀ z, z ∉ outMods → Γ'.get z = Γ.get z))
    (ctxH C0 H) Γ ⟨H, 0, rfl, Nat.zero_le _, by simpa using ho, by rw [hP]; rfl, by rw [hW]; rfl, fun _ _ => rfl⟩
    ?_ t ht).imp id
    (fun ⟨hn, C', Γ', ⟨H', hC, ho', hag⟩, hq⟩ => by subst hC; exact ⟨hn, H', Γ', ho', hag, hq⟩)
  intro C' Γ' ⟨H', p, hC, hp, ho', gP, gW, hag⟩
  subst hC
  have hfx := hzFix_frame hfix hag outMods_fix
  refine ⟨bw (p < ℓ), sev_lowerV _ _ _ _ _ gP hfx.n (by omega) (by omega), fun h0 => ?_, fun h1 => ?_⟩
  · have : p = ℓ := by have := bw_eq0' h0; omega
    subst this; exact ⟨H', rfl, ho', hag⟩
  · have hlt := bw_ne0' h1
    refine fun t ht => (outBody_step hz hD hlt ho' hfx gP gW t ht).imp id
      (fun ⟨hn, H2, Γ2, ho2, gP2, gW2, hag2, hq⟩ => ⟨hn, _, _, ⟨H2, p + 1, rfl, by omega, ho2, gP2, gW2,
        fun z hz' => by rw [hag2 z hz']; exact hag z hz'⟩, hq⟩)

/-- **The rewritten registry holds the hoisted records.** -/
theorem declsRel_out {C0 : Ctx} {s : AState} {F r2 capD ℓ : Nat} {L : Array IDeclaration} {P : Pins}
    (hz : HzSt C0 s F r2 capD ℓ L P) {a : Nat} {H : List (BitVec 64)}
    (ho : OutSt C0.H r2 capD ℓ a (tgtW s.store P.names L) H (hoistOrder (tgtW s.store P.names L) ℓ)) :
    DeclsRel (ctxH C0 H) F r2 capD H (hoistI s.store P.names L).toArray := by
  have hℓ := hz.hℓ
  have hcapl := hz.hℓcap
  subst hℓ
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz.hdr
  have htl : ∀ k t, k < L.size → tgtW s.store P.names L k = some t → t < L.size := fun k t _ h => (tgtW_lt h).1
  have hlen := hoistOrder_length htl
  have hsz : (hoistI s.store P.names L).toArray.size = L.size := by
    simp only [hoistI, List.size_toArray, List.length_map]; exact hlen
  have hH0 := ho.base
  have hHl := ho.len
  refine ⟨?_, by rw [hsz]; exact hcapl, h3, by omega, fun k hk => ?_⟩
  · rw [ho.kept r2 (lt_of_get h1) (Or.inl (by omega)), h1, hsz]
  · rw [hsz] at hk
    have hk' : k < (hoistOrder (tgtW s.store P.names L) L.size).length := by rw [hlen]; exact hk
    have hx : (hoistOrder (tgtW s.store P.names L) L.size)[k] < L.size :=
      (mem_hoistOrder htl _).mp (List.getElem_mem hk')
    obtain ⟨o, ho0, hr⟩ := h5 _ hx
    refine ⟨o, by rw [ho.out k hk']; exact ho0, ?_⟩
    have e : (hoistI s.store P.names L).toArray[k] = L[(hoistOrder (tgtW s.store P.names L) L.size)[k]] := by
      simp only [hoistI, List.getElem_toArray, List.getElem_map]
      rw [getElem!_pos L _ hx]
    rw [e]
    exact recEnc_keeps hr (hz_outKeeps ho (by omega))

end ConPanqueque.Prelude
