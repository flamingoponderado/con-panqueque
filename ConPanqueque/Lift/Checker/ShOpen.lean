import ConPanqueque.Lift.Checker.ShAbs

/-!
# `sc_open`, `sc_close`

**`sc_open_wp`**: a variable that is not open, with a given type; it is open now.  **`sc_close_wp`**: the last `n` open variables are open no more.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

theorem w32_mod (m : W → W) (k : Nat) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a % 2 ^ 32 = b % 2 ^ 32) : w32 m k (nw a) = w32 m k (nw b) := by
  unfold w32 setLo setHi
  rw [nw64 ha, nw64 hb, show a % 4294967296 = b % 4294967296 from h]

/-- Stores to different words. -/
theorem upd1_comm (m : W → W) {a b : W} (v w : W) (h : a ≠ b) : upd1 (upd1 m a v) b w = upd1 (upd1 m b w) a v := by
  funext c; unfold upd1
  by_cases h1 : c = a
  · subst h1; simp [h]
  · by_cases h2 : c = b
    · subst h2; simp [h1]
    · simp [h1, h2]

section
variable {p : Pm} {m : W → W} {g : Gs}

/-- The list of the open variables may be written anew. -/
theorem Inv.reop (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {op : List Nat} {m' : W → W} (o : ∀ k, k < 2 ^ 64 → k ≠ 68720001120 → ¬ (245886877696 ≤ k ∧ k < 245953986560) → m' (nw k) = m (nw k))
    (hl : m' (nw 68720001120) = nw op.length ∧ op.length ≤ 2 ^ 24) (ha : ∀ i n, op[i]? = some n → rd m' (245886877696 + 4 * i) = n ∧ ∃ T, g.D n = some (.fvar n T))
    (hs : ∀ n T, g.D n = some (.fvar n T) → rd m (col n + 4) ≠ 0 → op[rd m (col n + 4) - 1]? = some n) : Inv p m' { g with op := op } ∧ Sto m m' g { g with op := op } := by
  have cn : ∀ j, col j = 214748366848 + 16 * j := fun _ => rfl
  have hc : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j) := fun j h1 h2 => by rw [cn] at h1 h2; exact o j (by omega) (by omega) (by omega)
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => o j (by omega) (by omega) (by omega)
  exact ⟨⟨hP _ _ _ h.old fun k hk hn' => o k hk (fun c => hn' (by unfold OwnK; omega)) fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => o k (by omega) (by omega) (by omega),
      by rw [o _ (by decide) (by decide) (by omega)]; exact h.nk, by rw [o _ (by decide) (by decide) (by omega)]; exact h.nn, h.cells.congr h.rows h.log hL hc,
      h.hk.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by decide) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.hn.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by decide) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.walks.congr (o _ (by decide) (by decide) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.facts.congr hC fun k hk => by unfold TbW at hk; exact o k (by omega) (by omega) (by omega),
      ⟨hl, ha, fun n T hn => by rw [rd_col hc (h.rows.Rng hn) (.inr (.inl rfl))]; exact hs n T hn⟩,
      h.log.congr hL, h.gch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega), h.lch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega)⟩,
    ⟨Le.refl _, Atoms.Ext.refl _, o _ (by decide) (by decide) (by omega), fun k hk => by unfold Par at hk; exact o k (by omega) (by omega) (by omega), fun k h1 h2 => o k (by omega) (by omega) (by omega), rfl, rfl⟩⟩

/-- **A variable is opened.** -/
theorem Inv.opened (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {v : Nat} {A : Expr} (hv : g.D v = some (.fvar v A)) (h0 : rd m (col v + 4) = 0) (hl : g.op.length < 2 ^ 24) :
    let m' := upd1 (w32 (w32 m (245886877696 + 4 * g.op.length) (nw v)) (col v + 4) (nw (g.op.length + 1))) (nw 68720001120) (nw (g.op.length + 1))
    Inv p m' { g with op := g.op ++ [v] } ∧ Sto m m' g { g with op := g.op ++ [v] } ∧ (OpnS m g.op → OpnS m' (g.op ++ [v]) ∧ v ∉ g.op) := by
  have cn : ∀ j, col j = 214748366848 + 16 * j := fun _ => rfl
  have hr := h.rows.Rng hv; have v32 := hr.ad.1; unfold Rng at hr
  have e1 : upd1 (w32 (w32 m (245886877696 + 4 * g.op.length) (nw v)) (col v + 4) (nw (g.op.length + 1))) (nw 68720001120) (nw (g.op.length + 1)) =
      w32 (upd1 (w32 m (245886877696 + 4 * g.op.length) (nw v)) (nw 68720001120) (nw (g.op.length + 1))) (col v + 4) (nw (g.op.length + 1)) := by
    have hne : nw (col v + 4 - (col v + 4) % 8) ≠ nw 68720001120 := nw_ne (by rw [cn]; omega) (by omega) (by rw [cn]; omega)
    conv => lhs; rw [w32]
    conv => rhs; rw [w32]
    rw [upd1_comm _ _ _ hne, upd_nw _ _ (by omega) (by rw [cn]; omega), upd_nw _ _ (by omega) (by rw [cn]; omega), ite_eq_right (by rw [cn]; omega), ite_eq_right (by rw [cn]; omega), ite_eq_right (by rw [cn]; omega)]
  intro m'
  show Inv p m' _ ∧ _
  rw [show m' = _ from e1]
  generalize hm1 : upd1 (w32 m (245886877696 + 4 * g.op.length) (nw v)) (nw 68720001120) (nw (g.op.length + 1)) = m1
  have ev : ∀ k, k < 2 ^ 64 → k ≠ 68720001120 → m1 (nw k) = w32 m (245886877696 + 4 * g.op.length) (nw v) (nw k) := fun k h1 h2 => by rw [← hm1, upd_nw _ _ (by omega) h1, ite_eq_right h2]
  have hat : ∀ i n, (g.op ++ [v])[i]? = some n → rd m1 (245886877696 + 4 * i) = n ∧ ∃ T, g.D n = some (.fvar n T) := fun i n hi => by
    by_cases c : i < g.op.length
    · rw [List.getElem?_append_left c] at hi
      rw [rd_congr (m' := m1) (m := w32 m (245886877696 + 4 * g.op.length) (nw v)) (by omega) (ev _ (by omega) (by omega)), rd_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact h.opn.at_ i n hi
    · have hi' := (List.getElem?_eq_some_iff.mp hi).1
      rw [List.length_append, List.length_singleton] at hi'
      obtain rfl : i = g.op.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi; cases hi
      rw [rd_congr (m' := m1) (m := w32 m (245886877696 + 4 * g.op.length) (nw v)) (by omega) (ev _ (by omega) (by omega)), rd_w32_self (by omega) v32]
      exact ⟨rfl, A, hv⟩
  have hsay : ∀ n T, g.D n = some (.fvar n T) → rd m (col n + 4) ≠ 0 → (g.op ++ [v])[rd m (col n + 4) - 1]? = some n := fun n T hn h1 => by
    have := h.opn.say n T hn h1
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this
  obtain ⟨i1, s1⟩ := h.reop (op := g.op ++ [v]) (m' := m1) hP hC (fun k h1 h2 h3 => by rw [ev k h1 h2]; exact w32_ne _ (by omega) h1 (by omega))
    ⟨by rw [← hm1, upd1_self, List.length_append]; rfl, by rw [List.length_append]; exact hl⟩ hat hsay
  have hr1 : rd m1 (col v + 4) = 0 := by rw [rd_congr (m' := m1) (m := m) (by rw [cn]; omega) ((ev _ (by rw [cn]; omega) (by rw [cn]; omega)).trans (w32_ne _ (by omega) (by rw [cn]; omega) (by rw [cn]; omega)))]; exact h0
  obtain ⟨i2, s2⟩ := i1.putG hP hC (o := 4) (w := g.op.length + 1) (e := .fvar v A) hv ⟨by omega, by omega, fun c => absurd c (by decide), fun c => absurd c (by decide), fun _ c => (nomatch c), fun c => by omega⟩
    (fun _ c => by unfold Big at c; omega) fun _ T _ _ => by show (g.op ++ [v])[g.op.length + 1 - 1]? = _; rw [Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  refine ⟨i2, s1.trans s2, fun q => ?_⟩
  have hni : v ∉ g.op := fun c => by
    have := q _ _ (show g.op[g.op.idxOf v]? = some v by rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem c), List.getElem_idxOf]); omega
  refine ⟨fun i n hi => ?_, hni⟩
  by_cases c : i < g.op.length
  · rw [List.getElem?_append_left c] at hi
    obtain ⟨-, T, hT⟩ := h.opn.at_ i n hi
    have hrn := h.rows.Rng hT; unfold Rng at hrn
    have hne : n ≠ v := fun c => hni (by rw [← c]; exact List.mem_of_getElem? hi)
    rw [rd_ne _ (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn, cn]; omega),
      rd_congr (m' := m1) (m := m) (by rw [cn]; omega) ((ev _ (by rw [cn]; omega) (by rw [cn]; omega)).trans (w32_ne _ (by omega) (by rw [cn]; omega) (by rw [cn]; omega)))]
    exact q i n hi
  · have hi' := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.length_append, List.length_singleton] at hi'
    obtain rfl : i = g.op.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi; cases hi
    exact rd_w32_self (by rw [cn]; omega) (by omega)
end

section
variable {σ : Type} {p : Pm} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-- **`sc_open`.** -/
theorem sc_open_wp (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p (fun m g' => Stq s.mem m g g') φ N s g) {d : Nat} {A : Expr} (hd : g.D d = some A) :
    wp (Nm.l_sc_open p.C (nw d)) (fun w s' => ∃ g' v, w = nw v ∧ g'.D v = some (.fvar v A) ∧ At p (fun m g' => Sto s.mem m g g') φ N s' g' ∧ g'.op = g.op ++ [v] ∧ (OpnS s.mem g.op → OpnS s'.mem g'.op ∧ v ∉ g.op)) X s := by
  have hC := hY.dm
  have cn : ∀ j, col j = 214748366848 + 16 * j := fun _ => rfl
  have hR : Clo fun m g' => Stq s.mem m g g' := fun _ _ _ _ h1 h2 => h1.trans h2
  have ok : ∀ {s1 : St σ} {g1 : Gs}, At p (fun m g' => Stq s.mem m g g') φ N s1 g1 → DropOk s1.ffi relName := fun h => hφ.same h.ffi
  have mk : ∀ {s1 : St σ} {g1 : Gs} {k : Nat} {K : W → PM σ SR} {Q : SR → St σ → Prop}, At p (fun m g' => Stq s.mem m g g') φ N s1 g1 → g1.D d = some A → k < 2 ^ 32 →
      (∀ v s2 g2, g2.D v = some (.fvar v A) → At p (fun m g' => Stq s.mem m g g') φ N s2 g2 → Up g1 g2 → wp (K (nw v)) Q X s2) → wp ((Nm.l_sc_mk p.C 14 (nw k) (nw d) 0).call K PM.throw) Q X s1 := fun {s1 g1 k K Q} h1 h2 h3 h4 => by
    refine wp_callN (Q' := MkN p s1.dec g1 fun n => .fvar n A) h1.clk (fun _ => mkFv_wp hY hS h1.dec.inv (ok h1.dec) h3 h2) ?_
    rintro _ s2 c2 ⟨g2, v, rfl, v1, v2, v3, v4⟩
    exact h4 v s2 g2 v1 ⟨v2, hR _ _ _ _ h1.r v3, by rw [v4]; exact h1.ffi, c2⟩ v3.toStp.up
  refine wp_retS (mk hA hd (by decide) fun v1 s1 g1 d1 h1 u1 => ?_)
  have hr := h1.inv.rows.Rng d1; have hr' := hr.ad.1; unfold Rng at hr
  rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (12 : W) = nw 12 from rfl, nw_add, nw_add]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) ?_)
  have ec : 214748366848 + 2 ^ 4 * v1 + 12 = col v1 + 12 := by rw [cn]
  rw [ec]
  have hlt := rd_lt s1.mem (col v1 + 12)
  generalize hc : rd s1.mem (col v1 + 12) = c at *
  have h2 : At p (fun m g' => Stq s.mem m g g') φ N { s1 with mem := w32 s1.mem (col v1 + 12) (nw c + 1) } g1 := by
    have e : w32 s1.mem (col v1 + 12) (nw c + 1) = w32 s1.mem (col v1 + 12) (nw ((c + 1) % 2 ^ 32)) := by
      rw [show (1 : W) = nw 1 from rfl, nw_add]; exact w32_mod _ _ (by omega) (by omega) (by omega)
    have := h1.inv.put hY.fr hC (o := 12) (w := (c + 1) % 2 ^ 32) d1 ⟨by omega, by omega, fun c => absurd c (by decide), fun c => absurd c (by decide), fun c => absurd c (by decide), fun _ c => nomatch c⟩ (fun c => absurd c (by decide))
      fun h3 => by have := (h1.inv.rows.fv _ _ d1).2 rfl; omega
    exact ⟨by show Inv p (w32 _ _ _) _; rw [e]; exact this.1, by show Stq _ (w32 _ _ _) _ _; rw [e]; exact hR _ _ _ _ h1.r this.2, h1.ffi, h1.clk⟩
  refine wp_popS (wp_seqS ?_)
  have go : ∀ (v : Nat) (s2 : St σ) (g2 : Gs) (a b : W), g2.D v = some (.fvar v A) → At p (fun m g' => Stq s.mem m g g') φ N s2 g2 → wp (PM.ev (fun s => ld32 p.C s.mem (214748366848 + [a, b, nw v, nw d].getD 2 0 <<< (4 : Nat) + 4)) fun v_1 => if v_1 ≠ 0 then PM.throw (nm [69, 114, 114]) 22 else
      PM.ev (fun x => ld64 p.C x.mem 68720001120) fun v_2 => if 16777216 ≤ v_2 then PM.throw (nm [69, 114, 114]) 22 else
        PM.upd (fun m => st32 p.C m (245886877696 + v_2 <<< (2 : Nat)) ([a, b, nw v, nw d].getD 2 0)) (PM.upd (fun m => st32 p.C m (214748366848 + [a, b, nw v, nw d].getD 2 0 <<< (4 : Nat) + 4) (v_2 + 1)) (PM.upd (fun m => st64 p.C m 68720001120 (v_2 + 1)) (PM.pure (SR.retv ([a, b, nw v, nw d].getD 2 0))))))
      (popQ (fun vs => vs.tail.tail.tail) (retQ fun w s' => ∃ g' v, w = nw v ∧ g'.D v = some (.fvar v A) ∧ At p (fun m g' => Sto s.mem m g g') φ N s' g' ∧ g'.op = g.op ++ [v] ∧ (OpnS s.mem g.op → OpnS s'.mem g'.op ∧ v ∉ g.op))) X s2 := fun v s2 g2 a b d2 h2 => by
    have hr := h2.inv.rows.Rng d2; have hr' := hr.ad.1; unfold Rng at hr
    have hl := h2.inv.opn.len
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add]
    refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_ite (fun _ => wp_throw (hY.ex _ _ g2 h2.inv (ok h2))) fun c1 => wp_ev (ld64_nw hC (k := 68720001120) (by decide) (by decide) (by decide)) ?_)
    have c1 := (nw_iff (b := 0) (by have := rd_lt s2.mem (214748366848 + 2 ^ 4 * v + 4); omega) (by omega)).1 (Classical.not_not.1 c1)
    rw [hl.1]
    refine wp_ite (fun _ => wp_throw (hY.ex _ _ g2 h2.inv (ok h2))) fun c2 => ?_
    have c2 := mt (nw_le (a := 16777216) (b := g2.op.length) (by omega) (by omega)).2 c2
    have ec : 214748366848 + 2 ^ 4 * v + 4 = col v + 4 := by rw [cn]
    rw [ec] at c1 ⊢
    rw [nw_shl (by omega), show (245886877696 : W) = nw 245886877696 from rfl, show (1 : W) = nw 1 from rfl, nw_add, nw_add, show 245886877696 + 2 ^ 2 * g2.op.length = 245886877696 + 4 * g2.op.length by omega]
    obtain ⟨i3, s3, o3⟩ := h2.inv.opened hY.fr hC d2 c1 (by omega)
    refine wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (wp_upd (st32_w hC _ (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega)) (wp_upd (st64_nw hC (k := 68720001120) _ (by decide) (by decide) (by decide)) (wp_pure ?_)))
    refine ⟨{ g2 with op := g2.op ++ [v] }, v, rfl, d2, ⟨i3, h2.r.sto.trans s3, h2.ffi, h2.clk⟩, by show g2.op ++ [v] = _; rw [h2.r.op], fun q => ?_⟩
    have := o3 (by rw [h2.r.op]; exact h2.r.ops hA.inv.opn q)
    exact ⟨this.1, by rw [← h2.r.op]; exact this.2⟩
  refine wp_ite (fun _ => wp_pure (go v1 _ g1 _ _ d1 h2)) fun _ => mk h2 (u1.D _ _ hd) hlt fun v2 s3 g3 d3 h3 _ => wp_pure (go v2 s3 g3 _ _ d3 h3)

/-! ## Closing -/

theorem nw_pred {c : Nat} (h : c < 2 ^ 32) (m : W → W) (k : Nat) : w32 m k (nw c - 1) = w32 m k (nw ((c + 4294967295) % 2 ^ 32)) := by
  have e : nw c - 1 = nw (if c = 0 then 2 ^ 64 - 1 else c - 1) := by
    apply nw_eq; rw [BitVec.toNat_sub, nw64 (by omega), show (1 : W).toNat = 1 from rfl]; split <;> omega
  rw [e]; exact w32_mod _ _ (by split <;> omega) (by omega) (by split <;> omega)

/-- **`sc_close`**: the last `n` open variables are open no more; every other variable is where it was. -/
theorem sc_close_wp (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hi : Inv p s.mem g) (hf : SameF φ s.ffi) (hk : s.clock ≤ N) {n : Nat} (hn : n ≤ g.op.length) :
    wp (Nm.l_sc_close p.C (nw n)) (fun _ s' => ∃ g', At p (fun m g' => Sto s.mem m g g') φ N s' g' ∧ g'.op = g.op.take (g.op.length - n) ∧
      ∀ v T, g.D v = some (.fvar v T) → rd s'.mem (col v + 4) = if v ∈ g.op.drop (g.op.length - n) then 0 else rd s.mem (col v + 4)) X s := by
  have hC := hY.dm
  have cn : ∀ j, col j = 214748366848 + 16 * j := fun _ => rfl
  have hl := hi.opn.len
  show wp (PM.ev (fun x => ld64 p.C x.mem 68720001120) _) _ _ _
  refine wp_ev (ld64_nw hC (k := 68720001120) (by decide) (by decide) (by decide)) ?_
  rw [hl.1]
  refine wp_retS (wp_seqS (wp_while (fun vs s1 => ∃ d i g1, vs = [nw d, nw i] ∧ d = g.op.length - n + i ∧ d ≤ g.op.length ∧ At p (fun m g' => Sto s.mem m g g') φ N s1 g1 ∧ g1.op = g.op ∧
      ∀ v T, g.D v = some (.fvar v T) → rd s1.mem (col v + 4) = if v ∈ g.op.drop d then 0 else rd s.mem (col v + 4)) ?_
    ⟨g.op.length, n, g, rfl, by omega, Nat.le_refl _, ⟨hi, (Stq.refl _ _).sto, hf, hk⟩, rfl, fun v T _ => by rw [List.drop_length]; exact (ite_eq_right (by simp)).symm⟩))
  rintro _ s1 ⟨d, i, g1, rfl, hd, hd', hA, ho, hp⟩
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · -- the list is cut
    have hi0 : i = 0 := (nw_iff (b := 0) (by omega) (by omega)).1 c
    subst hi0
    refine wp_upd (st64_nw hC (k := 68720001120) _ (by decide) (by decide) (by decide)) (wp_pure ?_)
    have ev : ∀ k, k < 2 ^ 64 → k ≠ 68720001120 → upd1 s1.mem (nw 68720001120) (nw d) (nw k) = s1.mem (nw k) := fun k h1 h2 => by rw [upd_nw _ _ (by omega) h1, ite_eq_right h2]
    have tk : ∀ j v, (g.op.take d)[j]? = some v → g1.op[j]? = some v := fun j v h => by
      rw [List.getElem?_take] at h; rw [ho]
      by_cases c : j < d
      · rw [ite_eq_left c] at h; exact h
      · rw [ite_eq_right c] at h; exact nomatch h
    obtain ⟨i2, s2⟩ := hA.inv.reop (op := g.op.take d) (m' := upd1 s1.mem (nw 68720001120) (nw d)) hY.fr hC (fun k h1 h2 _ => ev k h1 h2)
      ⟨by rw [upd1_self, List.length_take, Nat.min_eq_left hd'], by rw [List.length_take]; omega⟩
      (fun j v h => by
        have hj : j < 2 ^ 24 := by have := (List.getElem?_eq_some_iff.mp (tk j v h)).1; have := hA.inv.opn.len.2; omega
        rw [rd_congr (m' := upd1 s1.mem (nw 68720001120) (nw d)) (m := s1.mem) (by omega) (ev _ (by omega) (by omega))]; exact hA.inv.opn.at_ j v (tk j v h))
      fun v T hv h1 => by
        have h2 := hA.inv.opn.say v T hv h1
        rw [List.getElem?_take, ← ho]
        by_cases c : rd s1.mem (col v + 4) - 1 < d
        · rw [ite_eq_left c]; exact h2
        · rw [ho] at h2
          obtain ⟨-, T', h3⟩ := hi.opn.at_ _ _ h2
          refine absurd ((hp v T' h3).trans (ite_eq_left ?_)) h1
          exact List.mem_of_getElem? (i := rd s1.mem (col v + 4) - 1 - d) (by rw [List.getElem?_drop, show d + (rd s1.mem (col v + 4) - 1 - d) = rd s1.mem (col v + 4) - 1 by omega]; exact h2)
    refine ⟨_, ⟨i2, hA.r.trans s2, hA.ffi, hA.clk⟩, by show g.op.take d = _; rw [hd]; rfl, fun v T hv => ?_⟩
    have hr := hi.rows.Rng hv; unfold Rng at hr
    show rd (upd1 s1.mem (nw 68720001120) (nw d)) _ = _
    rw [rd_congr (m' := upd1 s1.mem (nw 68720001120) (nw d)) (m := s1.mem) (by rw [cn]; omega) (ev _ (by rw [cn]; omega) (by rw [cn]; omega)), hp v T hv, hd]; rfl
  · -- one variable
    have hi0 : i ≠ 0 := fun h => c (by rw [h]; rfl)
    have hdl : d - 1 < g.op.length := by omega
    have e1 : nw d - 1 = nw (d - 1) := by rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega)]
    have e2 : nw i - 1 = nw (i - 1) := by rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega)]
    have hop : g.op[d - 1]? = some g.op[d - 1] := List.getElem?_eq_getElem hdl
    obtain ⟨o1, T, o2⟩ := hA.inv.opn.at_ (d - 1) _ (by rw [ho]; exact hop)
    obtain ⟨-, T0, o0⟩ := hi.opn.at_ (d - 1) _ hop
    generalize hv : g.op[d - 1] = v at *
    have hr := hA.inv.rows.Rng o2; have v32 := hr.ad.1; unfold Rng at hr
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    rw [e1, e2, nw_shl (by omega), show (245886877696 : W) = nw 245886877696 from rfl, nw_add, show 245886877696 + 2 ^ 2 * (d - 1) = 245886877696 + 4 * (d - 1) by omega]
    refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) ?_
    rw [show s1.dec.mem = s1.mem from rfl, o1, nw_shl (n := v) (k := 4) (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add, show 214748366848 + 2 ^ 4 * v + 4 = col v + 4 by rw [cn]]
    obtain ⟨i2, s2⟩ := hA.inv.putG hY.fr hC (o := 4) (w := 0) o2 ⟨by omega, by omega, fun c => absurd c (by decide), fun c => absurd c (by decide), fun _ c => (nomatch c), fun c => by omega⟩
      (fun _ c => by unfold Big at c; omega) fun _ T _ h => absurd rfl h
    refine wp_upd (st32_w hC _ (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega)) ?_
    have p2 : ∀ u T, g.D u = some (.fvar u T) → rd (w32 s1.mem (col v + 4) (nw 0)) (col u + 4) = if u ∈ g.op.drop (d - 1) then 0 else rd s.mem (col u + 4) := fun u T hu => by
      have hru := hi.rows.Rng hu; unfold Rng at hru
      rw [List.drop_eq_getElem_cons hdl, hv, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      by_cases c : u = v
      · subst c; rw [rd_w32_self (by rw [cn]; omega) (by omega)]; exact (ite_eq_left (List.mem_cons_self ..)).symm
      · rw [rd_ne _ (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn, cn]; omega), hp u T hu]
        simp only [List.mem_cons, c, false_or]
    have h2 : At p (fun m g' => Sto s.mem m g g') φ N { s1.dec with mem := w32 s1.mem (col v + 4) (nw 0) } g1 := ⟨i2, hA.r.trans s2, hA.ffi, hA.dec.clk⟩
    obtain ⟨-, -, k, dd, r1, r2, k32, r3, -⟩ := i2.rdFvar hC o2
    rw [show nw (2 ^ 4 * v) = nw v <<< (4 : Nat) from (nw_shl (by omega)).symm]
    refine wp_ev r1 (wp_popS (wp_seqS ?_))
    -- the use count
    have go : ∀ (u : Nat) (s3 : St σ) (g3 : Gs), g3.D u = some (.fvar u T) → At p (fun m g' => Sto s.mem m g g') φ N s3 g3 → g3.op = g.op → (∀ u T, g.D u = some (.fvar u T) → rd s3.mem (col u + 4) = if u ∈ g.op.drop (d - 1) then 0 else rd s.mem (col u + 4)) →
        ∃ v0, ld32 p.C s3.mem (214748366848 + nw u <<< (4 : Nat) + 12) = some v0 ∧ ∃ m4, st32 p.C s3.mem (214748366848 + nw u <<< (4 : Nat) + 12) (v0 - 1) = some m4 ∧
          ∃ g1, At p (fun m g' => Sto s.mem m g g') φ N { s3 with mem := m4 } g1 ∧ g1.op = g.op ∧ ∀ u T, g.D u = some (.fvar u T) → rd m4 (col u + 4) = if u ∈ g.op.drop (d - 1) then 0 else rd s.mem (col u + 4) := fun u s3 g3 d3 h3 o3 p3 => by
      have hr := h3.inv.rows.Rng d3; have hr' := hr.ad.1; unfold Rng at hr
      rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (12 : W) = nw 12 from rfl, nw_add, nw_add, show 214748366848 + 2 ^ 4 * u + 12 = col u + 12 by rw [cn]]
      refine ⟨_, ld32_rd hC (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega), _, st32_w hC _ (by rw [cn]; omega) (by rw [cn]; omega) (by rw [cn]; omega), g3, ?_⟩
      have hlt := rd_lt s3.mem (col u + 12)
      rw [nw_pred hlt]
      have := h3.inv.put hY.fr hC (o := 12) (w := (rd s3.mem (col u + 12) + 4294967295) % 2 ^ 32) d3 ⟨by omega, by omega, fun c => absurd c (by decide), fun c => absurd c (by decide), fun c => absurd c (by decide), fun _ c => (nomatch c)⟩ (fun c => absurd c (by decide))
        fun h4 => by have := (h3.inv.rows.fv _ _ d3).2 rfl; omega
      exact ⟨⟨this.1, h3.r.trans this.2.sto, h3.ffi, h3.clk⟩, o3, fun x T hx => (this.2.pl x T (h3.r.D _ _ hx)).trans (p3 x T hx)⟩
    refine wp_ite (fun _ => wp_pure ?_) fun _ => wp_ev r2 ?_
    · obtain ⟨v0, l1, m4, l2, g4, h4, o4, p4⟩ := go v _ g1 o2 h2 ho p2
      exact wp_ev l1 (wp_upd l2 (wp_pure ⟨d - 1, i - 1, g4, rfl, by omega, by omega, h4, o4, p4⟩))
    · refine wp_callN (Q' := MkN p _ g1 fun n => .fvar n T) h2.clk (fun _ => mkFv_wp hY hS h2.dec.inv (hφ.same h2.dec.ffi) (k := 0) (by decide) r3) ?_
      rintro _ s3 c3 ⟨g3, u, rfl, v1, v2, v3, v4⟩
      obtain ⟨v0, l1, m4, l2, g4, h4, o4, p4⟩ := go u s3 g3 v1 ⟨v2, h2.r.trans v3.sto, by rw [v4]; exact h2.ffi, c3⟩ (v3.op.trans ho) fun x T hx => (v3.pl x T (h2.r.D _ _ hx)).trans (p2 x T hx)
      exact wp_pure (wp_ev l1 (wp_upd l2 (wp_pure ⟨d - 1, i - 1, g4, rfl, by omega, by omega, h4, o4, p4⟩)))
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_open_wp
#print axioms ConPanqueque.Lift.Sh.sc_close_wp
