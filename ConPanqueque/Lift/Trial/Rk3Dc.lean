import ConPanqueque.Lift.Trial.RcDc1

/-!
# Trial: the second reading of a declaration

A saved record is read again when its turn comes.  Its names are looked up as before; its expressions come from the pairs kept at the first reading (**`XpB`**).  **`fe_decl3_wp`**: a
theorem's, definition's or opaque constant's record then goes to `pk_value`.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {Q : W → St σ → Prop} {s s' s2 : St σ} {b e : Nat}

/-- One of the record's pairs says that the expression `i` is the node `w`. -/
def XpB (m : W → W) (b e i : Nat) (w : W) : Prop := ∃ k, b ≤ k ∧ k < e ∧ m (pxA k) >>> (32 : Nat) = nw i ∧ w = m (pxA k) &&& 4294967295

/-- The words that the lookups of the second reading write. -/
def D3 (q : W) : Prop := q.toNat = 68719479192 ∨ q.toNat = 68719483168 ∨ (133143986176 ≤ q.toNat ∧ q.toNat < 133211095040)

/-- What the second reading of a record needs: its pairs are `b` … `e`. -/
structure P3 (m : W → W) (b e : Nat) : Prop where
  nn : (m 68719483144).toNat ≤ 268435456
  mode : m 68719479168 = 3
  xb : m 68719479200 = nw b
  xe : m 68719479208 = nw e
  xp : ∃ x, b ≤ x ∧ x ≤ e ∧ m 68719479192 = nw x
  cap : e ≤ 33554432
  ph : m 68719478344 = 3

/-- The invariant of the lookups. -/
structure P3S (m0 m : W → W) (b e : Nat) : Prop where
  p : P3 m b e
  out : ∀ q, ¬ D3 q → m q = m0 q

theorem P3S.mk0 {m : W → W} (h : P3 m b e) : P3S m m b e := ⟨h, fun _ _ => rfl⟩

theorem P3.keep {m m' : W → W} (h : P3 m b e) (o : ∀ q, ¬ D3 q → m' q = m q) (hx : ∃ x, b ≤ x ∧ x ≤ e ∧ m' 68719479192 = nw x) : P3 m' b e := by
  have g : ∀ q : W, q.toNat ≠ 68719479192 → q.toNat ≠ 68719483168 → q.toNat < 133143986176 → m' q = m q := fun q a b c => o q (by unfold D3; omega)
  exact ⟨by rw [g _ (by decide) (by decide) (by decide)]; exact h.nn, (g _ (by decide) (by decide) (by decide)).trans h.mode, (g _ (by decide) (by decide) (by decide)).trans h.xb, (g _ (by decide) (by decide) (by decide)).trans h.xe,
    hx, h.cap, (g _ (by decide) (by decide) (by decide)).trans h.ph⟩

theorem XpB.of {m0 m : W → W} {i : Nat} {w : W} (h : XpB m b e i w) (he : e ≤ 33554432) (o : ∀ q, ¬ D3 q → m q = m0 q) : XpB m0 b e i w := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h
  have e1 : m (pxA k) = m0 (pxA k) := o _ (by have := pxA_nat (k := k) (by omega); unfold D3; omega)
  rw [e1] at h3 h4
  exact ⟨k, h1, h2, h3, h4⟩

/-- An expression of the record. -/
theorem P3S.exp {m0 : W → W} (h : P3S m0 s.mem b e) (hA : DomAll C) (hI : ∀ s, X (nm [69, 114, 114]) 1 s) {i : Nat}
    (hK : ∀ w (s' : St σ), XpB m0 b e i w → P3S m0 s'.mem b e → s'.ffi = s.ffi → (∀ q : W, q.toNat ≠ 68719479192 → s'.mem q = s.mem q) → Q w s') : wp (Nm.l_fe_expr_of C (nw i)) Q X s := by
  obtain ⟨x, x1, x2, x3⟩ := h.p.xp
  refine exBack_wp hA hI h.p.mode h.p.xb x3 h.p.xe x1 x2 h.p.cap fun k x' s' k1 k2 k3 y1 y2 f m => ?_
  have g : ∀ q : W, q.toNat ≠ 68719479192 → s'.mem q = s.mem q := fun q hq => by rw [m]; exact upd1_ne _ _ fun c => hq (by rw [c]; rfl)
  refine hK _ s' (XpB.of ⟨k, k1, k2, k3, rfl⟩ h.p.cap h.out) ⟨h.p.keep (fun q hq => g q fun c => hq (.inl c)) ⟨x', y1, y2, by rw [m]; exact upd1_self _ _ _⟩, fun q hq => (g q fun c => hq (.inl c)).trans (h.out q hq)⟩ f g

set_option maxRecDepth 8000 in
/-- **A declaration with a value, second reading.** -/
theorem fe_decl3_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (h0 : P3 s.mem b e) {kd uns rk fl : W} {cv : ConLeche.Frontend.CVRec} {v : Nat}
    (ha : ArgsAt C s.mem 133143986176 (cv.levelParams.map nw)) (hlt : ∀ u ∈ cv.levelParams, u < 1073741824) (hlen : cv.levelParams.length < 16777216) (hn : cv.name < 100000000000000)
    (hK : ∀ (s' : St σ) c ws ty vl, uns = 0 → DcN C s cv c ws → XpB s.mem b e cv.type ty → XpB s.mem b e v vl → ArgsAt C s'.mem 133143986176 ws → s'.ffi = s.ffi → (∀ q, ¬ D3 q → s'.mem q = s.mem q) →
      wp (Nm.l_pk_value C c ty vl kd 133143986176 (nw cv.levelParams.length) rk fl) (fun _ => Q 0) X s') : wp (Nm.l_fe_decl C kd uns (nw cv.name) (nw cv.type) (nw v) (nw cv.levelParams.length) rk fl) Q X s := by
  dsimp only [Nm.l_fe_decl, Nm.s_fe_decl]
  opn
  refine wp_call ((nmOf_wp (s := s.dec) hA (hE 15) (hE 17) hn h0.nn fun c c1 c2 c3 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  opn
  refine wp_call (((P3S.mk0 (m := s.dec.dec.mem) h0).exp (s := s.dec.dec) hA (hE 1) fun ty s2 t1 t2 f2 o2 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  opn
  have a2 : ArgsAt C s2.mem 133143986176 (cv.levelParams.map nw) := argsAt_congr ha fun a a4 b1 b2 => by
    have a8 := align8_toNat a
    rw [show (133143986176 : W).toNat = 133143986176 from rfl] at b1 b2
    exact ConPanqueque.Lift.Memo.ld32_congr a4 (o2 _ (by omega))
  have e2 : s2.mem 68719483144 = s.mem 68719483144 := o2 _ (by decide)
  refine wp_call ((nmMap_wp (s := s2.dec) hA (hE 15) hlen hlt a2 t2.p.nn fun s3 ws w1 w2 w3 w4 w5 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  rw [show s2.dec.mem 68719483144 = _ from e2] at w2
  have t3 : P3S s.mem s3.mem b e := ⟨t2.p.keep (fun q hq => w5 q fun c => hq (.inr (.inr c))) (by rw [w5 _ (by decide)]; exact t2.p.xp), fun q hq => (w5 q fun c => hq (.inr (.inr c))).trans (t2.out q hq)⟩
  have w1' : TabL C s.mem 114890375168 cv.levelParams ws := w1.of (fun u hu => by
    have lu := w2 u hu
    have nn := h0.nn
    have an : (114890375168 + nw u <<< (2 : Nat) : W).toNat = 114890375168 + 4 * u := by
      rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (114890375168 : W).toNat = 114890375168 from rfl]; omega
    have a8 := align8_toNat (114890375168 + nw u <<< (2 : Nat))
    exact (ConPanqueque.Lift.Memo.ld32_congr (by omega) (o2 _ (by omega))).symm)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  refine wp_ite (fun hu => ?_) fun _ => wp_throw (hE _ _)
  refine wp_call ((P3S.exp (s := s3.dec) t3 hA (hE 1) fun vl s4 v1 v2 f4 o4 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  refine wp_ev (glb hA _ 68719478344 (by decide) (by decide) (by decide)) ?_
  rw [v2.p.ph]
  opn
  refine wp_ite (fun c => absurd c (by decide)) fun _ => ?_
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  refine wp_ev (glb hA _ 68719483168 (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  unfold Fd
  rw [Nm.F_pk_value hctx]
  refine wp_seqS (wp_call ((hK _ c ws ty vl hu ⟨c1, c2, c3, w2, w1'⟩ t1 v1 ?_ ?_ fun q hq => ?_).imp (fun _ _ h => ?_) fun _ _ _ x => wp_throw x))
  · refine argsAt_congr w3 fun a a4 b1 b2 => ?_
    have a8 := align8_toNat a
    rw [show (133143986176 : W).toNat = 133143986176 from rfl] at b1 b2
    refine ConPanqueque.Lift.Memo.ld32_congr a4 ((upd1_ne _ _ fun c => ?_).trans (o4 _ (by omega)))
    rw [c] at a8; have : (68719483168 : W).toNat = 68719483168 := rfl; omega
  · exact f4.trans (w4.trans f2)
  · exact (upd1_ne _ _ fun c => hq (.inr (.inl (by rw [c]; rfl)))).trans (v2.out q hq)
  · exact wp_pure (wp_pure h)

/-! ### After the reads of the text -/

theorem P3.ff (h : P3 s.mem b e) (hs : FF RcS s s') : P3 s'.mem b e := by
  have g : ∀ q : W, q.toNat ≠ 68719483392 → q.toNat < 132070244352 → s'.mem q = s.mem q := fun q a b => hs.same q fun c => by have := c.num; omega
  obtain ⟨x, x1, x2, x3⟩ := h.xp
  exact ⟨by rw [g _ (by decide) (by decide)]; exact h.nn, (g _ (by decide) (by decide)).trans h.mode, (g _ (by decide) (by decide)).trans h.xb, (g _ (by decide) (by decide)).trans h.xe,
    ⟨x, x1, x2, (g _ (by decide) (by decide)).trans x3⟩, h.cap, (g _ (by decide) (by decide)).trans h.ph⟩

theorem XpB.ff {i : Nat} {w : W} (h : XpB s'.mem b e i w) (he : e ≤ 33554432) (hs : FF RcS s s') : XpB s.mem b e i w := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h
  have e1 : s'.mem (pxA k) = s.mem (pxA k) := hs.same _ fun c => by have := c.num; have := pxA_nat (k := k) (by omega); omega
  rw [e1] at h3 h4
  exact ⟨k, h1, h2, h3, h4⟩

theorem DcN.ff3 (nn : (s.mem 68719483144).toNat ≤ 268435456) (hs : FF RcS s s') {cv : ConLeche.Frontend.CVRec} {c : W} {ws : List W} (h : DcN C s' cv c ws) : DcN C s cv c ws := by
  have o1 : s'.mem 68719483144 = s.mem 68719483144 := hs.same _ fun c => absurd c.num (by decide)
  have k0 : (114890375168 : W).toNat = 114890375168 := rfl
  have e1 := h.hn; have e2 := h.hps
  rw [o1] at e1 e2
  have t : ∀ u, u < (s.mem 68719483144).toNat → ld32 C s'.mem (114890375168 + nw u <<< (2 : Nat)) = ld32 C s.mem (114890375168 + nw u <<< (2 : Nat)) := fun u hu => tab_ff hs (by omega) (by omega) (by omega)
  exact ⟨e1, (t _ e1).symm.trans h.nm, h.ne, e2, h.ps.of fun u hu => (t u (e2 u hu)).symm⟩

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.fe_decl3_wp
