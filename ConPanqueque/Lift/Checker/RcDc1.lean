import ConPanqueque.Lift.Checker.RcLook

/-!
# the first reading of a declaration

**`Nt C k es s s'`**: the expressions `es` have been looked up and noted, from the pair `k` on.  **`fe_decl1_wp`**: a theorem's, definition's or opaque constant's record in the first phase.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {Q : W → St σ → Prop} {s s' s2 : St σ} {k : Nat} {es : List Nat}

/-- The words that the readers of the declarations write. -/
def RcS (q : W) : Prop := q = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000)

/-- The words of the pairs. -/
def RcP (q : W) : Prop := q = 68719479184 ∨ (312995741696 ≤ q.toNat ∧ q.toNat < 313264177152)

/-- The words of the block arrays (inductive blocks as read); the pool of the recorded blocks lies between them. -/
def IdW (q : W) : Prop := 292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ ¬ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)

/-- The words that a record's first reading writes. -/
def Rc1 (q : W) : Prop := RcS q ∨ RcN q ∨ RcP q ∨ IdW q

theorem Rc1.num {q : W} (h : Rc1 q) : q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ q.toNat = 68719478392 ∨ q.toNat = 68719478400 ∨ (310311387136 ≤ q.toNat ∧ q.toNat < 311385128960) ∨ q.toNat = 68719479184 ∨ (312995741696 ≤ q.toNat ∧ q.toNat < 313264177152) ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ ¬ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)) := by
  rcases h with (h | h) | (h | h | h) | (h | h) | h
  · exact .inl (congrArg BitVec.toNat h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (congrArg BitVec.toNat h)))
  · exact .inr (.inr (.inr (.inl (congrArg BitVec.toNat h))))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (congrArg BitVec.toNat h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

/-- **Expressions noted**: `es` at the pairs from `k` on, with the nodes that the tables of `s` give them. -/
structure Nt (C : Ctx) (k : Nat) (es : List Nat) (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  xnt : s'.mem 68719479184 = nw (k + es.length)
  cap : k + es.length ≤ 33554416
  prs : ∀ j (h : j < es.length), es[j] < (s.mem 68719483136).toNat ∧ ∃ w, (ld32 C s.mem (108447924224 + nw es[j] <<< (2 : Nat)) = some w ∧ w ≠ 0) ∧ s'.mem (pxA (k + j)) = pairW es[j] w
  low : ∀ j, j < k → s'.mem (pxA j) = s.mem (pxA j)
  out : ∀ q, ¬ Rc1 q → s'.mem q = s.mem q
  nb : (s'.mem 68719478392).toNat ≤ 134217728

/-- What the first reading of a record needs. -/
structure P1 (s : St σ) (k : Nat) : Prop where
  nn : (s.mem 68719483144).toNat ≤ 268435456
  ne : (s.mem 68719483136).toNat ≤ 1000000000
  mode : s.mem 68719479168 = 1
  xnt : s.mem 68719479184 = nw k
  cap : k ≤ 33554416
  ph : s.mem 68719478344 = 1
  nb : (s.mem 68719478392).toNat ≤ 134217728

theorem P1.nil (h : P1 s k) (hf : s'.ffi = s.ffi) (o : ∀ q, ¬ (RcS q ∨ RcN q ∨ IdW q) → s'.mem q = s.mem q) (hb : s'.mem 68719478392 = s.mem 68719478392) : Nt C k [] s s' :=
  ⟨hf, (o _ (by unfold RcS RcN IdW; decide)).trans h.xnt, h.cap, fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => o _ fun c => by
    have := h.cap; have p := pxA_nat (k := j) (by omega)
    have c' : Rc1 (pxA j) := c.elim .inl fun c => .inr (c.elim .inl fun c => .inr (.inr c))
    rcases c with c | c
    · rcases c with c | c
      · rw [c] at p; have : (68719483392 : W).toNat = 68719483392 := rfl; omega
      · omega
    · rcases c with (c | c | c) | c
      · rw [c] at p; have : (68719478392 : W).toNat = 68719478392 := rfl; omega
      · rw [c] at p; have : (68719478400 : W).toNat = 68719478400 := rfl; omega
      · omega
      · unfold IdW at c; omega, fun q hq => o q fun c => hq (c.elim .inl fun c => .inr (c.elim .inl fun c => .inr (.inr c))), by rw [hb]; exact h.nb⟩

theorem Nt.move (h : Nt C k es s s') (hf : s2.ffi = s'.ffi) (o : ∀ q, ¬ (RcS q ∨ RcN q ∨ IdW q) → s2.mem q = s'.mem q) (hb : (s2.mem 68719478392).toNat ≤ 134217728) : Nt C k es s s2 := by
  have p : ∀ j, j < 33554416 → s2.mem (pxA j) = s'.mem (pxA j) := fun j hj => o _ fun c => by
    have p := pxA_nat (k := j) (by omega)
    have : (68719483392 : W).toNat = 68719483392 := rfl
    have : (68719478392 : W).toNat = 68719478392 := rfl
    have : (68719478400 : W).toNat = 68719478400 := rfl
    rcases c with (c | c) | (c | c | c) | c
    · rw [c] at p; omega
    · omega
    · rw [c] at p; omega
    · rw [c] at p; omega
    · omega
    · unfold IdW at c; omega
  have hc := h.cap
  refine ⟨hf.trans h.ffi, (o _ (by unfold RcS RcN IdW; decide)).trans h.xnt, hc, fun j hj => ?_, fun j hj => (p j (by omega)).trans (h.low j hj), fun q hq => (o q fun c => hq (c.elim .inl fun c => .inr (c.elim .inl fun c => .inr (.inr c)))).trans (h.out q hq), hb⟩
  obtain ⟨a, w, b, c⟩ := h.prs j hj
  exact ⟨a, w, b, (p _ (by omega)).trans c⟩

/-- **One more expression.** -/
theorem Nt.exp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (h0 : P1 s k) (h : Nt C k es s s') {a : Nat} (ha : a < 100000000000000)
    (hK : ∀ w (s2 : St σ), a < (s.mem 68719483136).toNat → ld32 C s.mem (108447924224 + nw a <<< (2 : Nat)) = some w → w ≠ 0 → Nt C k (es ++ [a]) s s2 → (∀ q, ¬ RcP q → s2.mem q = s'.mem q) → Q w s2) : wp (Nm.l_fe_expr_of C (nw a)) Q X s' := by
  have hc := h.cap
  have ne := h0.ne
  have e1 : s'.mem 68719483136 = s.mem 68719483136 := h.out _ fun c => absurd c.num (by decide)
  refine exNote_wp hA hP hX ha (by rw [e1]; exact ne) ((h.out _ fun c => absurd c.num (by decide)).trans h0.mode) h.xnt (by omega) fun w s2 l1 l2 l0 l3 l4 l5 => ?_
  rw [e1] at l1
  have an : (108447924224 + nw a <<< (2 : Nat) : W).toNat = 108447924224 + 4 * a := by
    rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (108447924224 : W).toNat = 108447924224 from rfl]; omega
  have a8 := align8_toNat (108447924224 + nw a <<< (2 : Nat))
  have l2' : ld32 C s.mem (108447924224 + nw a <<< (2 : Nat)) = some w := by
    rw [← l2]; exact (ConPanqueque.Lift.Memo.ld32_congr (by omega) (h.out _ fun c => by have := c.num; omega)).symm
  have ln : (es ++ [a]).length = es.length + 1 := by rw [List.length_append]; rfl
  have pn : ∀ j, j < 33554432 → (pxA j).toNat = 312995741696 + 8 * j := fun j hj => pxA_nat hj
  have xn : (68719479184 : W).toNat = 68719479184 := rfl
  have pne : ∀ j, j < 33554432 → pxA j ≠ 68719479184 := fun j hj c => by have := pn j hj; rw [c] at this; omega
  refine hK w s2 l1 l2' l0 ⟨l4.trans h.ffi, by rw [l5, upd1_self, ln, Nat.add_assoc], by omega, fun j hj => ?_, fun j hj => ?_, fun q hq => ?_, ?_⟩ fun q hq => ?_
  · rw [l5, upd1_ne _ _ (pne _ (by omega))]
    by_cases c : j < es.length
    · have pj := pn (k + j) (by omega); have pk := pn (k + es.length) (by omega)
      rw [upd1_ne _ _ fun c => by rw [c] at pj; omega]
      simp only [List.getElem_append_left c]
      exact h.prs j c
    · obtain rfl : j = es.length := by omega
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      exact ⟨l1, w, ⟨l2', l0⟩, upd1_self _ _ _⟩
  · have pj := pn j (by omega); have pk := pn (k + es.length) (by omega)
    rw [l5, upd1_ne _ _ (pne _ (by omega)), upd1_ne _ _ fun c => by rw [c] at pj; omega]
    exact h.low j hj
  · have pk := pn (k + es.length) (by omega)
    rw [l5, upd1_ne _ _ fun c => hq (.inr (.inr (.inl (.inl c)))), upd1_ne _ _ fun c => hq (.inr (.inr (.inl (.inr (by rw [c]; omega)))))]
    exact h.out q hq
  · have pk := pn (k + es.length) (by omega)
    rw [l5, upd1_ne _ _ (by decide), upd1_ne _ _ fun c => by rw [← c] at pk; revert pk; rw [show (68719478392 : W).toNat = 68719478392 from rfl]; omega]
    exact h.nb
  · have pk := pn (k + es.length) (by omega)
    rw [l5, upd1_ne _ _ fun c => hq (.inl c), upd1_ne _ _ fun c => hq (.inr (by rw [c]; omega))]

/-- **What a declaration's names are**: the index is known, and is not the anonymous name's. -/
structure DcN (C : Ctx) (s : St σ) (cv : ConLeche.Frontend.CVRec) (c : W) (ws : List W) : Prop where
  hn : cv.name < (s.mem 68719483144).toNat
  nm : ld32 C s.mem (114890375168 + nw cv.name <<< (2 : Nat)) = some c
  ne : c ≠ 0
  hps : ∀ u ∈ cv.levelParams, u < (s.mem 68719483144).toNat
  ps : TabL C s.mem 114890375168 cv.levelParams ws

/-- **A declaration with a value, first reading.** -/
theorem fe_decl1_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hD : ∀ s, X (nm [69, 114, 114]) 17 s) (h0 : P1 s k) {kd uns rk fl : W} {cv : ConLeche.Frontend.CVRec} {v : Nat}
    (ha : ArgsAt C s.mem 133143986176 (cv.levelParams.map nw)) (hlt : ∀ u ∈ cv.levelParams, u < 1073741824) (hlen : cv.levelParams.length < 16777216) (hn : cv.name < 100000000000000) (ht : cv.type < 100000000000000) (hv : v < 100000000000000)
    (hK : ∀ (s' : St σ) c ws, uns = 0 → DcN C s cv c ws → Nt C k [cv.type, v] s s' → Q 0 s') : wp (Nm.l_fe_decl C kd uns (nw cv.name) (nw cv.type) (nw v) (nw cv.levelParams.length) rk fl) Q X s := by
  dsimp only [Nm.l_fe_decl, Nm.s_fe_decl]
  opn
  refine wp_call ((nmOf_wp (s := s.dec) hA hP hn h0.nn fun c c1 c2 c3 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  opn
  refine wp_call ((Nt.exp (Q := _) hA hP hX h0 (h0.nil (s' := s.dec.dec) rfl (fun _ _ => rfl) rfl) ht fun ty s2 t1 t2 _ N2 o2 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  opn
  have a2 : ArgsAt C s2.mem 133143986176 (cv.levelParams.map nw) := argsAt_congr ha fun a a4 b1 b2 => by
    have a8 := align8_toNat a
    rw [List.length_map] at b2
    rw [show (133143986176 : W).toNat = 133143986176 from rfl] at b1 b2
    exact ConPanqueque.Lift.Memo.ld32_congr a4 (o2 _ fun c => by
      have : (68719479184 : W).toNat = 68719479184 := rfl
      rcases c with c | c
      · rw [c] at a8; omega
      · omega)
  have e2 : s2.mem 68719483144 = s.mem 68719483144 := N2.out _ fun c => absurd c.num (by decide)
  refine wp_call ((nmMap_wp (s := s2.dec) hA hP hlen hlt a2 (by rw [show s2.dec.mem 68719483144 = _ from e2]; exact h0.nn) fun s3 ws w1 w2 w3 w4 w5 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  rw [show s2.dec.mem 68719483144 = _ from e2] at w2
  have N3 := N2.move (s2 := s3) w4 (fun q hq => w5 q fun c => hq (.inl (.inr ⟨by omega, by omega⟩))) (by rw [w5 _ (by decide)]; exact N2.nb)
  have w1' : TabL C s.mem 114890375168 cv.levelParams ws := w1.of (fun u hu => by
    have lu := w2 u hu
    have nn := h0.nn
    have an : (114890375168 + nw u <<< (2 : Nat) : W).toNat = 114890375168 + 4 * u := by
      rw [BitVec.toNat_add, shl_nat, nw64 (by omega), show (114890375168 : W).toNat = 114890375168 from rfl]; omega
    have a8 := align8_toNat (114890375168 + nw u <<< (2 : Nat))
    exact (ConPanqueque.Lift.Memo.ld32_congr (by omega) (N2.out _ fun c => by have := c.num; omega)).symm)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  refine wp_ite (fun hu => ?_) fun _ => wp_throw (hD _)
  refine wp_call ((Nt.exp hA hP hX h0 (N3.move (s2 := s3.dec) rfl (fun _ _ => rfl) N3.nb) hv fun vl s4 _ _ _ N4 _ => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  refine wp_ev (glb hA _ 68719478344 (by decide) (by decide) (by decide)) ?_
  rw [(N4.out 68719478344 fun c => absurd c.num (by decide)).trans h0.ph]
  opn
  refine wp_call ((noteName_wp (s := s4.dec) hA hX fun s5 f5 o5 b5 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  have N5 := N4.move (s2 := s5) f5 (fun q hq => o5 q fun c => hq (.inr (.inl c))) b5
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  opn
  refine wp_call ((noteExpr_wp (s := s5.dec) hA hX fun s6 f6 o6 b6 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  have N6 := N5.move (s2 := s6) f6 (fun q hq => o6 q fun c => hq (.inr (.inl c))) (by rw [b6]; exact N5.nb)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  opn
  refine wp_call ((noteExpr_wp (s := s6.dec) hA hX fun s7 f7 o7 b7 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
  have N7 := N6.move (s2 := s7) f7 (fun q hq => o7 q fun c => hq (.inr (.inl c))) (by rw [b7]; exact N6.nb)
  refine wp_pure ?_
  exact wp_pure (hK s7 c ws hu ⟨c1, c2, c3, w2, w1'⟩ N7)

/-! ### After the reads of the text -/

theorem RcS.num {q : W} (h : RcS q) : q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) := h.elim (fun h => .inl (congrArg BitVec.toNat h)) .inr

theorem P1.ff (h : P1 s k) (hs : FF RcS s s') : P1 s' k := by
  have o : ∀ q : W, ¬ RcS q → s'.mem q = s.mem q := hs.same
  have o1 := o 68719483144 fun c => absurd c.num (by decide)
  have o2 := o 68719483136 fun c => absurd c.num (by decide)
  exact ⟨by rw [o1]; exact h.nn, by rw [o2]; exact h.ne, (o _ fun c => absurd c.num (by decide)).trans h.mode, (o _ fun c => absurd c.num (by decide)).trans h.xnt, h.cap, (o _ fun c => absurd c.num (by decide)).trans h.ph, by rw [o _ fun c => absurd c.num (by decide)]; exact h.nb⟩

theorem tab_ff (hs : FF RcS s s') {T : W} {u : Nat} (h1 : T.toNat % 4 = 0) (h2 : T.toNat + 4 * u + 4 ≤ 132070244352) (h3 : 68719483400 ≤ T.toNat) : ld32 C s'.mem (T + nw u <<< (2 : Nat)) = ld32 C s.mem (T + nw u <<< (2 : Nat)) := by
  have an : (T + nw u <<< (2 : Nat) : W).toNat = T.toNat + 4 * u := by rw [BitVec.toNat_add, shl_nat, nw64 (by omega)]; omega
  have a8 := align8_toNat (T + nw u <<< (2 : Nat))
  exact ConPanqueque.Lift.Memo.ld32_congr (by omega) (hs.same _ fun c => by have := c.num; omega)

theorem DcN.ff (h0 : P1 s k) (hs : FF RcS s s') {cv : ConLeche.Frontend.CVRec} {c : W} {ws : List W} (h : DcN C s' cv c ws) : DcN C s cv c ws := by
  have o1 : s'.mem 68719483144 = s.mem 68719483144 := hs.same _ fun c => absurd c.num (by decide)
  have nn := h0.nn
  have k0 : (114890375168 : W).toNat = 114890375168 := rfl
  have e1 := h.hn; have e2 := h.hps
  rw [o1] at e1 e2
  have t : ∀ u, u < (s.mem 68719483144).toNat → ld32 C s'.mem (114890375168 + nw u <<< (2 : Nat)) = ld32 C s.mem (114890375168 + nw u <<< (2 : Nat)) := fun u hu => tab_ff hs (by omega) (by omega) (by omega)
  exact ⟨e1, (t _ e1).symm.trans h.nm, h.ne, e2, h.ps.of fun u hu => (t u (e2 u hu)).symm⟩

theorem Nt.ff (h0 : P1 s k) (hs : FF RcS s s') (h : Nt C k es s' s2) : Nt C k es s s2 := by
  have o1 : s'.mem 68719483136 = s.mem 68719483136 := hs.same _ fun c => absurd c.num (by decide)
  have ne := h0.ne; have hc := h.cap
  have k0 : (108447924224 : W).toNat = 108447924224 := rfl
  refine ⟨h.ffi.trans hs.ffi, h.xnt, hc, fun j hj => ?_, fun j hj => (h.low j hj).trans (hs.same _ fun c => ?_), fun q hq => (h.out q hq).trans (hs.same q fun c => hq (.inl c)), h.nb⟩
  · obtain ⟨a, w, b, c⟩ := h.prs j hj
    rw [o1] at a
    exact ⟨a, w, ⟨(tab_ff hs (by omega) (by omega) (by omega)).symm.trans b.1, b.2⟩, c⟩
  · have p := pxA_nat (k := j) (by omega); have := c.num; omega

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.Nt.exp
#print axioms ConPanqueque.Lift.Txt.fe_decl1_wp
