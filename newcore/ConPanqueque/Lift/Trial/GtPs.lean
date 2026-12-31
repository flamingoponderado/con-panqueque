import ConPanqueque.Lift.Trial.GtPl

/-!
# Trial: the pin sets

**`set_wp`** (`pg_set`), **`loop_wp`** (`pg_loop`): if a pin set passes, every statement of the array holds in the model.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State ClB CtOK')

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}
universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d : W} {F T E Y : Expr} {l : List (List W × W)} {sts : List (List Expr × Expr)} {prs : List W}

/-! ### What is read -/

/-- **The table of the pins.** -/
def PaR (g : State) (s : St σ) (Q : Bst G g s) : Prop := PaI C s.mem Q.D

/-- **The row of a constant**: the type and the value can be read. -/
theorem Blt.trow (h : Blt V Z R Q0 P L s') {c : Nat} (hc : c < 2 ^ 27) : ∃ w, ld32 C s'.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ (∃ k, ld8 C s'.mem (94489280512 + w <<< (7 : Nat)) = some k) ∧
    (∃ t, ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 4) = some t) ∧ ∃ v, ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + 8) = some v := by
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := Q.inv.pre.tab
  obtain ⟨w, w1, q⟩ := hct c hc
  have lt := q.lt
  have e : ∀ k : Nat, k < 128 → (94489280512 + w <<< (7 : Nat) + nw k : W).toNat = 94489280512 + 128 * w.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat (by omega), show (94489280512 : W).toNat = 94489280512 from rfl]; omega
  have rd : ∀ k : Nat, k < 128 → k % 4 = 0 → ∃ v, ld32 C s'.mem (94489280512 + w <<< (7 : Nat) + nw k) = some v := fun k hk k4 => by
    have e := e k hk
    have a8 := align8_toNat (94489280512 + w <<< (7 : Nat) + nw k)
    exact ⟨_, by rw [ld32_eq C s'.mem (by omega), ite_eq_left (G.hA _ (by omega) (by omega) (by omega))]⟩
  exact ⟨w, w1, ⟨_, q.kind.1⟩, rd 4 (by decide) rfl, rd 8 (by decide) rfl⟩

theorem nw_shlG {j : Nat} (k : Nat) (hk : k < 32) (hj : j < 2 ^ 32) : nw j <<< k = nw (2 ^ k * j) := by
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ k * j < 2 ^ 31 * 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right j this) (Nat.mul_lt_mul_of_pos_left hj (by decide))
  rw [BitVec.toNat_shiftLeft, nw_toNat hj, Nat.shiftLeft_eq, Nat.mul_comm]
  unfold nw; rw [BitVec.toNat_ofNat]
/-- The addresses of the words of a pin set. -/
theorem pt16 {b j : Nat} (hj : j < 2 ^ 32) : (nw b + 16 + nw j <<< (2 : Nat) : W) = nw (b + (16 + 4 * j)) := by
  rw [nw_shlG 2 (by decide) hj, show (16 : W) = nw 16 from rfl]; unfold nw; rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
theorem pt512 {b j : Nat} (hj : j < 2 ^ 32) : (nw b + 512 + nw j <<< (3 : Nat) : W) = nw (b + (512 + 8 * j)) := by
  rw [nw_shlG 3 (by decide) hj, show (512 : W) = nw 512 from rfl]; unfold nw; rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
theorem pt516 {b j : Nat} (hj : j < 2 ^ 32) : (nw b + 512 + nw j <<< (3 : Nat) + 4 : W) = nw (b + (516 + 8 * j)) := by
  rw [pt512 hj, show (4 : W) = nw 4 from rfl]; unfold nw; rw [← BitVec.ofNat_add]; congr 1; omega
theorem pt4 {b : Nat} : (nw b + 4 : W) = nw (b + 4) := by rw [show (4 : W) = nw 4 from rfl]; unfold nw; rw [← BitVec.ofNat_add]
theorem pt8 {b : Nat} : (nw b + 8 : W) = nw (b + 8) := by rw [show (8 : W) = nw 8 from rfl]; unfold nw; rw [← BitVec.ofNat_add]

/-- The table of the pins has not changed. -/
def FixR (m0 : W → W) (g : State) (s : St σ) (_ : Bst G g s) : Prop := ∀ q, PaW q → s.mem q = m0 q

theorem PaW.out {q : W} (hq : PaW q) : ¬ QuW q ∧ AreaG q := by
  unfold PaW at hq
  rcases hq with hq | hq | hq
  · exact ⟨fun x => by unfold QuW at x; rcases x with x | x | x | x | x <;> first | omega | (have x := x.1; unfold NW at x; omega) | (have := x.num'; omega), by unfold AreaG; omega⟩
  · exact ⟨fun x => by unfold QuW at x; rcases x with x | x | x | x | x <;> first | omega | (have x := x.1; unfold NW at x; omega) | (have := x.num'; omega), by unfold AreaG; omega⟩
  · have := pin_out (q := q) (by omega) (by omega); exact ⟨this.1, this.2.2⟩

theorem FixR.kept {Z : W → Prop} {m0 : W → W} (hz : ∀ q, Z q → ¬ PaW q) : Kept Z (FixR (G := G) m0) := ⟨fun _ _ h r q hq =>
  (h.mem q hq.out.1 (fun x => hz q x hq) hq.out.2).trans (r q hq)⟩

variable {m0 : W → W}

theorem Blt.fix [hF : Has R (FixR m0)] (h : Blt V Z R Q0 P L s') {i k j : Nat} (hi : i < 64) (hk : k < 11) (hj : j < 4096) (h4 : j % 4 = 0) : ld32 C s'.mem (nw (ptB i k + j)) = ld32 C m0 (nw (ptB i k + j)) := by
  obtain ⟨_, _, Q, -, -, hr, -⟩ := h
  have e : (nw (ptB i k + j)).toNat = ptB i k + j := by unfold nw ptB; rw [BitVec.toNat_ofNat]; omega
  have a8 := align8_toNat (nw (ptB i k + j))
  refine ld32_congr (by unfold ptB at e ⊢; omega) (hF.has Q hr _ (.inr (.inr ?_)))
  unfold ptB at e a8 ⊢; omega

theorem PaR.kept {Z : W → Prop} (hz : ∀ q, Z q → ¬ PaW q) : Kept Z (PaR (G := G)) := ⟨fun _Q _Q' h r => PaI.keep r (fun w e => h.den w e) fun q hq => h.mem q hq.out.1 (fun x => hz q x hq) hq.out.2⟩

/-- **The proofs of a pin set.** -/
theorem Blt.ptP [hF : Has R (FixR m0)] [hP : Has R PaR] (h : Blt V Z R Q0 P L s') {i k n j : Nat} (hi : i < 64) (hk : k < 11) (hn : n ≤ 120) (h0 : ld32 C m0 (nw (ptB i k + 4)) = some (nw n)) (hj : j < n) :
    ∃ w e, ld32 C s'.mem (nw (ptB i k + (16 + 4 * j))) = some w ∧ Blt V Z R Q0 P ((w, e) :: L) s' := by
  have f := h.fix (m0 := m0) hi hk (j := 4) (by decide) rfl
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨n', a1, a2, a3⟩ := ((hP.has Q hr).tab i k hi hk).prf
  rw [f, h0] at a2
  obtain rfl : n = n' := nw_inj (by omega) (by omega) (Option.some.inj a2)
  obtain ⟨w, e, b1, b2⟩ := a3 j hj
  exact ⟨w, e, b1, g1, sg, Q, hq, h1, hr, mem1 (P := fun p : W × Expr => Q.D p.1 p.2) b2 h2⟩

/-- **The types of a pin set.** -/
theorem Blt.ptT [hF : Has R (FixR m0)] [hP : Has R PaR] (h : Blt V Z R Q0 P L s') {i k n j : Nat} (hi : i < 64) (hk : k < 11) (hn : n ≤ 440) (h0 : ld32 C m0 (nw (ptB i k + 8)) = some (nw n)) (hj : j < n) :
    ∃ c w, c < 2 ^ 27 ∧ ld32 C s'.mem (nw (ptB i k + (512 + 8 * j))) = some (nw c) ∧ ld32 C s'.mem (nw (ptB i k + (516 + 8 * j))) = some w := by
  have f := h.fix (m0 := m0) hi hk (j := 8) (by decide) rfl
  obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
  obtain ⟨n', a1, a2, a3⟩ := ((hP.has Q hr).tab i k hi hk).tys
  rw [f, h0] at a2
  obtain rfl : n = n' := nw_inj (by omega) (by omega) (Option.some.inj a2)
  obtain ⟨c, w, e, b0, b1, b2, -⟩ := a3 j hj
  exact ⟨c, w, b0, b1, b2⟩

/-! ### The array of the proofs -/

/-- **One more proof.** -/
theorem Blt.pushP {R1 : ∀ (g : State) (s : St σ), Bst G g s → Prop} [hK : Kept GtPW R1] (hz : ∀ q, GtPW q → Z q) (h : Blt V Z (And2 R1 (RAr 300648005632 prs)) Q0 P L s') (hx : prs.length < 120) (hw : (a, T) ∈ L) :
    ∃ m', st32 C s'.mem (300648005632 + nw prs.length <<< (2 : Nat)) a = some m' ∧ Blt V Z (And2 R1 (RAr 300648005632 (prs ++ [a]))) Q0 P L { s' with mem := m' } := by
  have pe : (300648005632 : W).toNat = 300648005632 := rfl
  have se : ∀ j, j ≤ 128 → (slot4 300648005632 j).toNat = 300648005632 + 4 * j := fun j hj => by rw [slot4_toNat (n := 128) (by decide) hj, pe]
  have e0 := se prs.length (by omega)
  have a8 := align8_toNat (slot4 300648005632 prs.length)
  rw [slot4_shl]
  obtain ⟨m', m1, m2, m3, m4⟩ := st32_frame (C := C) (m := s'.mem) (a := slot4 300648005632 prs.length) a (by omega) (G.hA _ (by omega) (by omega) (by omega))
  refine ⟨m', m1, ?_⟩
  have lt := h.lt hw
  obtain ⟨g1, sg, Q, hq, h1, ⟨r1, r2⟩, h2⟩ := h
  obtain ⟨Q', q1, -, -⟩ := Q.scr (Z := GtPW) (s' := { s' with mem := m' }) (.refl _) (fun q hq => m4 q fun x => hq (by subst x; unfold GtPW; omega)) fun q hq => .inl (by unfold GtPW at hq; unfold RkW; omega)
  refine ⟨g1, sg, Q', hq, h1.trans (q1.mono hz), ⟨hK.keep _ _ q1 r1, fun j x hj => ?_⟩, fun p hp => q1.den _ _ (h2 p hp)⟩
  show ld32 C m' _ = _
  have hl := (List.getElem?_eq_some_iff.mp hj).1
  rw [List.length_append, List.length_singleton] at hl
  have := se j (by omega)
  by_cases c : j < prs.length
  · rw [List.getElem?_append_left c] at hj
    rw [m3 _ (by omega) (fun x => by rw [x] at this; omega)]
    exact r2 j x hj
  · obtain rfl : j = prs.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    obtain rfl : a = x := Option.some.inj hj
    rw [m2, lo32_small lt]

/-! ### A pin set -/

theorem PnW.eq {q : W} (h : PnW q) : EqW q := .inl h.gc
theorem PlW.pa {q : W} (h : PlW q) : ¬ PaW q := fun x => by
  unfold PaW at x
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · have h1 := h.num.2
      have : q.toNat ≠ 68719478848 ∧ q.toNat ≠ 68719478864 := by
        rcases h with (h | h | h) | h
        · have := h.num; omega
        · have := h.num; omega
        · omega
        · subst h; decide
      omega
    · rcases h with h | h | h
      · subst h; revert x; decide
      · subst h; revert x; decide
      · have := ownXO h; omega
    · unfold DmW at h; omega
  · unfold StaW at h; omega
  · unfold GtPW at h; omega
  · unfold BuW at h; omega

theorem StD.mono {L' : List (W × Expr)} (h : StD L l sts) (hL : ∀ p ∈ L, p ∈ L') : StD L' l sts := ⟨h.1, fun p hp => ⟨⟨(h.2 p hp).1.1, fun q hq => hL _ ((h.2 p hp).1.2 q hq)⟩, hL _ (h.2 p hp).2⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`pg_set`.** -/
theorem set_wp (Y : Gy G) {md v : W} {i k : Nat} (hi : i < 64) (hk : k < 11) [hK : Kept PlW R] [hP : Has R PaR] [hC : Has R CelR] (hU : md ≠ 1 → ∃ n e, Has R (CurR n e)) (hz : ∀ q, PlW q → Z q)
    (h : Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L s') (hD : StD L l sts) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 115, 101, 116]) [nw (ptB i k), md, v]) (fun r s2 => Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 (fun m => P m ∧ (r ≠ 0 → ∀ q ∈ sts, Crt G.env m.M q.1 q.2)) L s2) X s' := by
  have zE : ∀ q, EqW q → Z q := fun q x => hz q (.inl x)
  have zN : ∀ q, PnW q → Z q := fun q x => zE q x.eq
  have zP : ∀ q, GtPW q → Z q := fun q x => hz q (.inr (.inr (.inl x)))
  have k1 : Kept EqW R := hK.sub fun _ x => .inl x
  have k0 : Kept NoW R := hK.no
  have f0 : ∀ m0, Kept NoW (FixR (G := G) m0) := fun _ => FixR.kept fun _ x => x.elim
  have k2 : Kept GtPW R := hK.sub fun _ x => .inr (.inr (.inl x))
  have k3 : Kept PnW R := k1.sub fun _ x => x.eq
  have f1 : ∀ m0, Kept EqW (FixR (G := G) m0) := fun _ => FixR.kept fun q x => PlW.pa (.inl x)
  have f2 : ∀ m0, Kept GtPW (FixR (G := G) m0) := fun _ => FixR.kept fun q x => PlW.pa (.inr (.inr (.inl x)))
  have f3 : ∀ m0, Kept PnW (FixR (G := G) m0) := fun m0 => (f1 m0).sub fun _ x => x.eq
  have a1 : Kept EqW (StaA (G := G) l) := StaA.keptE
  have a2 : Kept GtPW (StaA (G := G) l) := StaA.keptP
  have a3 : Kept PnW (StaA (G := G) l) := a1.sub fun _ x => x.eq
  have x2 : Kept GtPW (XoT (G := G)) := XoT.keptP
  have x3 : Kept PnW (XoT (G := G)) := XoT.keptG.sub fun _ x => x.gc
  have v2 : Kept GtPW (PnV (G := G)) := PnV.kept fun q x y => by have := y.num; unfold GtPW at x; omega
  have r3 : ∀ prs : List W, prs.length ≤ 120 → Kept PnW (RAr (G := G) 300648005632 prs) := fun prs hp => (prs_keptE hp).sub fun _ x => x.eq
  unfold Fd; rw [Nm.F_pg_set G.hctx]
  show wp (Nm.l_pg_set C _ _ _) _ _ _
  dsimp only [Nm.l_pg_set, Nm.s_pg_set]
  refine wp_retS (wp_seqS (callT (pn_clr zN h.dec) fun _ s1 h => wp_pure ?_))
  show wp _ _ _ _
  nrm
  -- the numbers of the set
  obtain ⟨m0, em⟩ : ∃ m0, m0 = s1.mem := ⟨_, rfl⟩
  have h : Blt V Z (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) XoT) PnV) Q0 P L s1 := h.re fun _ _ q => ⟨⟨⟨⟨q.1.1.1, fun a _ => by rw [em]⟩, q.1.1.2⟩, q.1.2⟩, q.2⟩
  obtain ⟨n, nt, pin, n1, n2, t1, t2, p0⟩ : ∃ n nt pin, n ≤ 120 ∧ ld32 C m0 (nw (ptB i k + 4)) = some (nw n) ∧ nt ≤ 440 ∧ ld32 C m0 (nw (ptB i k + 8)) = some (nw nt) ∧ ld32 C m0 (nw (ptB i k)) = some pin := by
    obtain ⟨_, _, Q, -, -, hr, -⟩ := h
    obtain ⟨⟨w, b1, -⟩, ⟨n, c1, c2, -⟩, ⟨nt, d1, d2, -⟩⟩ := (hP.has Q hr.1.1.1.1).tab i k hi hk
    subst em
    exact ⟨n, nt, w, c1, c2, d1, d2, b1⟩
  rw [pt4, pt8]
  refine wp_ev (by rw [← em]; exact n2) (wp_ev (by rw [← em]; exact t2) (wp_ev (by rw [← em]; exact p0) (wp_popS ?_)))
  clear em
  -- the proofs, with the value in the place of the operation
  refine wp_seqI (fun vs s2 => ∃ (prs : List W) (L1 : List (W × Expr)), prs.length = n ∧ vs = [pin, nw nt, nw n, nw (ptB i k), md, v] ∧ (∀ p ∈ L, p ∈ L1) ∧ (∀ x ∈ prs, ∃ t, (x, t) ∈ L1) ∧ Blt V Z (And2 (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) XoT) PnV) (RAr 300648005632 prs)) Q0 P L1 s2)
    (wp_popS (Txt.wp_for (fun j vs s2 => ∃ (prs : List W) (L1 : List (W × Expr)), prs.length = j ∧ j ≤ n ∧ vs = [nw j, pin, nw nt, nw n, nw (ptB i k), md, v] ∧ (∀ p ∈ L, p ∈ L1) ∧ (∀ x ∈ prs, ∃ t, (x, t) ∈ L1) ∧ Blt V Z (And2 (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) XoT) PnV) (RAr 300648005632 prs)) Q0 P L1 s2) n (by omega) ?_ ?_ ?_
      ⟨[], L, rfl, Nat.zero_le _, rfl, fun _ x => x, fun _ x => (nomatch x), h.re fun _ _ q => ⟨q, fun j x e => by simp at e⟩⟩)) ?_
  · rintro j _ s2 ⟨prs, L1, -, -, rfl, -⟩; rfl
  · rintro j _ s2 hj ⟨prs, L1, rfl, -, rfl, hL, hp, h⟩
    have := r3 prs (by omega)
    have : Kept NoW (RAr (G := G) 300648005632 prs) := (r3 prs (by omega)).no
    nrm
    rw [pt16 (by omega)]
    obtain ⟨w, e, w1, h⟩ := h.dec.ptP (m0 := m0) hi hk n1 n2 hj
    refine wp_ev w1 (wp_popS (wp_seqI (fun vs s3 => ∃ x T, vs = [x, nw prs.length, pin, nw nt, nw n, nw (ptB i k), md, v] ∧ Blt V Z (And2 (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) XoT) PnV) (RAr 300648005632 prs)) Q0 P ((x, T) :: L1) s3)
      (wp_ite (fun q => ?_) fun _ => wp_pure ⟨w, e, rfl, h⟩) ?_))
    · obtain ⟨cn, ce, hu⟩ := hU q
      have h' : Blt V Z (And2 (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) XoT) (RAr 300648005632 prs)) PnV) Q0 P ((w, e) :: L1) s2.dec := h.re fun _ _ q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩
      exact callT (subst_go_wp (n := cn) (v := ce) zN _ rfl h'.dec (.head _)) fun x s3 ⟨T, h⟩ => wp_pure ⟨x, T, rfl, (h.sub fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ .head _) fun x => .tail _ (.tail _ x)).re fun _ _ q => ⟨⟨q.1.1, q.2⟩, q.1.2⟩⟩
    rintro _ s3 ⟨x, T, rfl, h⟩
    nrm
    obtain ⟨m', m1, h⟩ := h.pushP zP (by omega) (.head _)
    refine wp_upd m1 (wp_pure ⟨prs ++ [x], (x, T) :: L1, by simp, by omega, ?_, fun p hp => .tail _ (hL p hp), fun y hy => ?_, h⟩)
    · show [nw prs.length + 1, _, _, _, _, _, _] = _
      rw [show nw prs.length + 1 = nw (prs.length + 1) from nw_add _ 1]
    · rcases List.mem_append.1 hy with hy | hy
      · exact (hp y hy).imp fun _ q => .tail _ q
      · obtain rfl := List.mem_singleton.1 hy; exact ⟨T, .head _⟩
  · rintro _ s2 ⟨prs, L1, h1, -, rfl, h2⟩; exact ⟨prs, L1, h1, rfl, h2⟩
  rintro _ s2 ⟨prs, L1, hn, rfl, hL, hp, h⟩
  subst hn
  have h : Blt V Z (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) (RAr 300648005632 prs)) XoT) Q0 P L1 s2 := h.re fun _ _ q => ⟨⟨q.1.1.1, q.2⟩, q.1.1.2⟩
  have r1 : Kept EqW (RAr (G := G) 300648005632 prs) := prs_keptE n1
  have r0 : Kept NoW (RAr (G := G) 300648005632 prs) := r1.no
  have weak : ∀ {s3 : St σ}, Blt V Z (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) (RAr 300648005632 prs)) XoT) Q0 P L1 s3 → Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 (fun m => P m ∧ ((0 : W) ≠ 0 → ∀ q ∈ sts, Crt G.env m.M q.1 q.2)) L s3 := fun h =>
    ((h.sub hL).re fun _ _ q => ⟨⟨q.1.1.1.1, q.1.1.2⟩, q.2⟩).monoP fun _ x => ⟨x, fun y => absurd rfl y⟩
  -- do the types fit?
  refine wp_seqS (wp_popS (Txt.wp_for (fun j vs s2 => j ≤ nt ∧ vs = [nw j, pin, nw nt, nw prs.length, nw (ptB i k), md, v] ∧ Blt V Z (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) (RAr 300648005632 prs)) XoT) Q0 P L1 s2) nt (by omega) ?_ ?_ ?_
    ⟨Nat.zero_le _, rfl, h⟩))
  · rintro j _ s2 ⟨-, rfl, -⟩; rfl
  · rintro j _ s2 hj ⟨-, rfl, h⟩
    nrm
    rw [pt516 (by omega), pt512 (by omega)]
    obtain ⟨c, w, c1, c2, c3⟩ := h.dec.ptT (m0 := m0) hi hk t1 t2 hj
    obtain ⟨x, x1, ⟨kd, x2⟩, ⟨t, x3⟩, -⟩ := h.dec.trow c1
    refine wp_ev c2 (wp_ev c3 (wp_ev x1 (wp_ev x2 (wp_ite (fun _ => wp_pure (weak h.dec)) fun _ => wp_ev x1 (wp_ev x3 (wp_ite (fun _ => wp_pure (weak h.dec)) fun _ => wp_pure ⟨hj, ?_, h.dec⟩))))))
    show [nw j + 1, _, _, _, _, _, _] = _
    rw [show nw j + 1 = nw (j + 1) from nw_add _ 1]
  rintro _ s2 ⟨-, rfl, h⟩
  show wp _ _ _ _
  refine wp_seqI (fun vs s3 => vs = [pin, nw nt, nw prs.length, nw (ptB i k), md, v] ∧ Blt V Z (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) (RAr 300648005632 prs)) XoT) Q0 P L1 s3) (wp_ite (fun _ => wp_pure ⟨rfl, h⟩) fun _ => ?_) ?_
  · obtain ⟨c, c1, c2, -⟩ := h.cell (a := 300647710776) (n := listUtf8EncodeName) (by decide)
    obtain ⟨x, x1, -, -, ⟨t, x3⟩⟩ := h.trow c1
    exact wp_ev c2 (wp_ev x1 (wp_ev x3 (wp_ite (fun _ => wp_pure (weak h)) fun _ => wp_pure ⟨rfl, h⟩)))
  rintro _ s3 ⟨rfl, h⟩
  nrm
  -- the note that a set without proofs would have fit
  have en : (300648006136 : W).toNat = 300648006136 := rfl
  have w1 : ∀ q : W, q = 300648006136 → GtPW q := fun q x => by subst x; unfold GtPW; decide
  have : Kept (fun q : W => q = 300648006136) R := k2.sub w1
  have : Kept (fun q : W => q = 300648006136) (FixR (G := G) m0) := (f2 m0).sub w1
  have : Kept (fun q : W => q = 300648006136) (StaA (G := G) l) := a2.sub w1
  have : Kept (fun q : W => q = 300648006136) (XoT (G := G)) := x2.sub w1
  have : Kept (fun q : W => q = 300648006136) (RAr (G := G) 300648005632 prs) :=
    RAr.keptZ (by decide) (by rw [prA_nat]; omega) (by decide) fun q h1 h2 x => by rw [prA_nat] at h1 h2; rw [x, en] at h2; omega
  refine wp_seqI (fun vs s4 => vs = [pin, nw nt, nw prs.length, nw (ptB i k), md, v] ∧ Blt V Z (And2 (And2 (And2 (And2 R (FixR m0)) (StaA l)) (RAr 300648005632 prs)) XoT) Q0 P L1 s4)
    (wp_ite (fun _ => wp_upd (st64_dom (G.hA _ (by decide) (by decide) (by decide))) (wp_pure ⟨rfl, ?_⟩)) fun _ => wp_pure ⟨rfl, h⟩) ?_
  · exact h.scr (Z' := fun q => q = 300648006136) (fun q x => zP q (w1 q x)) (.refl _) (fun q hq => upd1_ne _ _ hq) fun q x => by subst x; exact .inl (by unfold RkW; decide)
  rintro _ s3 ⟨rfl, h⟩
  nrm
  exact callT (certs_wp Y zE h.dec (hD.mono hL) hp n1) fun r s4 h => wp_pure ((h.sub hL).re fun _ _ q => ⟨⟨q.1.1.1.1, q.1.1.2⟩, q.2⟩)

theorem ptW {i k : Nat} (hi : i < 64) (hk : k < 11) : (300648759296 + nw i <<< (16 : Nat) + nw k <<< (12 : Nat) : W) = nw (ptB i k) := by
  rw [nw_shlG 16 (by decide) (by omega), nw_shlG 12 (by decide) (by omega), show (300648759296 : W) = nw 300648759296 from rfl]
  unfold nw ptB; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pg_loop`.** -/
theorem loop_wp (Y : Gy G) {md v : W} {k : Nat} (hk : k < 11) [hK : Kept PlW R] [hP : Has R PaR] [hC : Has R CelR] (hU : md ≠ 1 → ∃ n e, Has R (CurR n e)) (hz : ∀ q, PlW q → Z q)
    (h : Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L s') (hD : StD L l sts) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 108, 111, 111, 112]) [nw k, md, v]) (fun r s2 => Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 (fun m => P m ∧ (r ≠ 0 → ∀ q ∈ sts, Crt G.env m.M q.1 q.2)) L s2) X s' := by
  have k0 : Kept NoW R := hK.no
  unfold Fd; rw [Nm.F_pg_loop G.hctx]
  show wp (Nm.l_pg_loop C _ _ _) _ _ _
  dsimp only [Nm.l_pg_loop, Nm.s_pg_loop]
  obtain ⟨n, n1, n2⟩ : ∃ n, n ≤ 64 ∧ s'.mem 68719478848 = nw n := by
    obtain ⟨_, _, Q, -, -, hr, -⟩ := h
    exact (hP.has Q hr.1.1).ns
  refine wp_ev (by rw [ld64_dom (G.hA _ (by decide) (by decide) (by decide)), n2]) (wp_retS (wp_seqS (Txt.wp_for (fun j vs s2 => j ≤ n ∧ vs = [nw n, nw j, nw k, md, v] ∧ Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L s2) n (by omega) ?_ ?_ ?_ ⟨Nat.zero_le _, rfl, h⟩)))
  · rintro j _ s2 ⟨-, rfl, -⟩; rfl
  · rintro j _ s2 hj ⟨-, rfl, h⟩
    nrm
    rw [ptW (by omega) hk]
    refine callT (set_wp Y (by omega) hk hU hz h.dec.dec hD) fun r s3 h => wp_ite (fun _ => wp_pure ⟨hj, ?_, h.monoP fun _ x => x.1⟩) fun r0 => wp_pure (h.monoP fun _ x => ⟨x.1, fun _ => x.2 r0⟩)
    show [_, nw j + 1, _, _, _] = _
    rw [show nw j + 1 = nw (j + 1) from nw_add _ 1]
  rintro _ s2 ⟨-, rfl, h⟩
  show wp _ _ _ _
  exact wp_pure (h.monoP fun _ x => ⟨x, fun y => absurd rfl y⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pg_divmod`.** -/
theorem divmod_wp (Y : Gy G) {i n : Nat} (h6 : 6 ≤ i) (h13 : i ≤ 13) {v : Expr} [hK : Kept PlW R] [hP : Has R PaR] [Has R CelR] [hU : Has R (CurR (opN i) v)] (hz : ∀ q, PlW q → Z q) (hn : n < 2 ^ 32) (h : Blt V Z (And2 R XoT) Q0 P L s') (hT : (d, T) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 100, 105, 118, 109, 111, 100]) [nw i, b, nw n, d]) (fun _ s2 => (NoG G.env i n T ∧ (G.env.find? eqName).isSome = true) ∧ Blt V Z (And2 R XoT) Q0 (fun m => P m ∧ ∀ q ∈ dmR v i, Crt G.env m.M q.1 q.2) L s2) X s' := by
  have hB : Kept BuW R := hK.sub fun _ x => .inr (.inr (.inr x))
  have hS : Kept StaW R := hK.sub fun _ x => .inr (.inl x)
  have zB : ∀ q, BuW q → Z q := fun q x => hz q (.inr (.inr (.inr x)))
  have zS : ∀ q, StaW q → Z q := fun q x => hz q (.inr (.inl x))
  have kN : Kept NoW R := hK.no
  unfold Fd; rw [Nm.F_pg_divmod G.hctx]
  show wp (Nm.l_pg_divmod C _ _ _ _) _ _ _
  dsimp only [Nm.l_pg_divmod, Nm.s_pg_divmod]
  refine wp_retS (callT (natop_guard_wp zB h.dec (by omega)) fun r s1 ⟨a0, h⟩ => wp_popS ?_)
  refine wp_seqI (fun vs s2 => ∃ r, vs = [r, nw i, b, nw n, d] ∧ (r ≠ 0 → NoG G.env i n T) ∧ Blt V Z (And2 R XoT) Q0 P L s2) (wp_ite (fun e => wp_pure ⟨_, rfl, fun x => absurd e x, h⟩) fun r0 => ?_) ?_
  · exact callT (natop_stored_wp zB h.dec (by omega) hn hT) fun r2 s2 ⟨a1, h⟩ => wp_pure ⟨_, rfl, fun x => ⟨a0 r0, (a1 x).1, (a1 x).2.1, (a1 x).2.2⟩, h⟩
  rintro _ s2 ⟨r, rfl, a1, h⟩
  nrm
  refine wp_seqS (has_step h (n := eqName) (by decide) a1 (f := fun w => [w, nw i, b, nw n, d]) rfl fun r s1 a2 h => ?_)
  show wp _ _ _ _
  nrm
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun r0 => ?_
  refine wp_seqS (callT (dm_stmts_wp (v := v) h6 h13 zS zB h.dec) fun _ s3 ⟨l, L', hL, hD, h⟩ => wp_pure ?_)
  show wp _ _ _ _
  nrm
  have e : (nw i - 6 : W) = nw (i - 6) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nw_toNat (by omega), nw_toNat (by omega), show (6 : W).toNat = 6 from rfl]; omega
  rw [e]
  refine callT (loop_wp Y (k := i - 6) (by omega) (fun _ => ⟨_, _, hU⟩) hz h.dec hD) fun r s4 h => wp_ite (fun _ => wp_throw (G.hE _ _)) fun r1 => wp_pure ⟨a2 r0, ?_⟩
  exact ((h.sub hL).re fun _ _ q => ⟨q.1.1, q.2⟩).monoP fun _ x => ⟨x.1, x.2 r1⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.divmod_wp
