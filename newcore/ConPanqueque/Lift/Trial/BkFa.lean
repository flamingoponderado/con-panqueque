import ConPanqueque.Lift.Trial.BkOs

/-!
# Trial: the hole records of a frame

**`Kx.frPut`**: one more hole record.  **`Kx.Lz.toLs`**: a list of levels that is not marked as a list of names.  **`Kx.Dsc.app`**: rows of
constructors, joined.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Verify (StoredFacts)
open NM.L2 (State Atoms)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s0 : St σ}

/-- **A list that is not marked as a list of names is a list of levels.** -/
theorem Kx.Lz.toLs {x : Kx V G g0 s} {w : W} {us : List Level} (h : x.Lz w us) : ∃ v, ld8 C s.mem (91268055040 + w <<< (4 : Nat) + 9) = some v ∧ (v = 0 → x.Ls w us) := by
  obtain ⟨j, rfl, hj, rfl⟩ := h
  have h26 := (Reps_ls0 x.Q.inv.pre.rep.1).1
  obtain ⟨cells, hp0, -⟩ := x.Q.inv.pre.far
  obtain ⟨hR, -⟩ : RepsN C x.Q.S s.mem x.Q.fs.atoms := hp0.evm.lvl
  obtain ⟨r, P, -, -, hl, -⟩ := hR.ls
  have hb := (hl.rows j hj).bytes (by omega)
  refine ⟨_, hb.2, fun q => ⟨j, rfl, hj, rfl, ?_⟩⟩
  rcases hl.den j hj with ⟨-, d1, d2⟩ | ⟨c, -⟩
  · exact ⟨_, d1, d2⟩
  · rw [c] at q; exact absurd q (by decide)

/-- The address of a row further on. -/
theorem row_add (p : W) {a b : Nat} : p + nw a <<< (4 : Nat) + nw b <<< (4 : Nat) = p + nw (a + b) <<< (4 : Nat) := by
  rw [BitVec.add_assoc]
  congr 1
  refine BitVec.eq_of_toNat_eq ?_
  unfold nw
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem Kx.Dsc.app {x : Kx V G g0 s} {p : W} {l l' : List (ConstantVal × Nat)} (h : x.Dsc p l) (h' : x.Dsc (p + nw l.length <<< (4 : Nat)) l') : x.Dsc p (l ++ l') := fun k c hc => by
  by_cases q : k < l.length
  · exact h k c (by rwa [List.getElem?_append_left q] at hc)
  · rw [List.getElem?_append_right (by omega)] at hc
    have := h' _ c hc
    rw [row_add, show l.length + (k - l.length) = k by omega] at this
    exact this

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **One more hole record.** -/
theorem Kx.frPut (x : Kx V G g0 s) {ctx : NestCtx} {pp : W} {pr : List NestHole} {t : Nat} (h : x.Frm ctx pp pr t) (ht : t + 32 < 293332844544) {h0 : NestHole} (hni : h0.nIdx < 2 ^ 32) {im : W} {T : Expr} (h5 : x.D im T)
    (himg : nestHoleImg ctx (h0 :: pr) (ctx.hiAt pr.length) = some T) (h32 : ctx.nP + ctx.names.length + pr.length + 1 < 2 ^ 32) (c u da dn : W) {e : W} (he : e = pp + nw pr.length <<< (5 : Nat)) :
    ∃ m1, ConPanqueque.Lift.st32 C s.mem e c = some m1 ∧ ∃ m2, ConPanqueque.Lift.st32 C m1 (e + 4) u = some m2 ∧ ∃ m3, ConPanqueque.Lift.st64 C m2 (e + 8) da = some m3 ∧ ∃ m4, ConPanqueque.Lift.st32 C m3 (e + 16) dn = some m4 ∧
      ∃ m5, ConPanqueque.Lift.st32 C m4 (e + 20) (nw h0.nIdx) = some m5 ∧ ∃ m6, ConPanqueque.Lift.st32 C m5 (e + 24) im = some m6 ∧ ∃ m7, ConPanqueque.Lift.st32 C m6 (e + 28) 0 = some m7 ∧
      ∃ y : Kx V G g0 (⟨m7, s.clock, s.ffi⟩ : St σ), x.Le x.top (fun q => t ≤ q.toNat ∧ q.toNat < t + 32) y ∧ y.top = x.top ∧ y.Frm ctx pp (h0 :: pr) (t + 32) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h
  have hpl : pr.length < 2 ^ 21 := by omega
  have ee : e.toNat = t := by
    have := recA_nat (pp := pp) (o := 0) (i := pr.length) (by omega) (by omega) (by decide)
    rw [show ∀ a : W, a + 0 = a from fun a => BitVec.add_zero a, show (0 : W).toNat = 0 from rfl] at this
    rw [he]; omega
  have eo : ∀ o : W, o.toNat < 32 → (e + o).toNat = t + o.toNat := fun o ho => by rw [BitVec.toNat_add, ee]; omega
  have o4 := eo 4 (by decide); have o8 := eo 8 (by decide); have o16 := eo 16 (by decide); have o20 := eo 20 (by decide); have o24 := eo 24 (by decide); have o28 := eo 28 (by decide)
  rw [show (4 : W).toNat = 4 from rfl] at o4; rw [show (8 : W).toNat = 8 from rfl] at o8; rw [show (16 : W).toNat = 16 from rfl] at o16; rw [show (20 : W).toNat = 20 from rfl] at o20
  rw [show (24 : W).toNat = 24 from rfl] at o24; rw [show (28 : W).toNat = 28 from rfl] at o28
  have ne : ∀ {a b : W}, a.toNat ≠ b.toNat → a ≠ b := fun h q => h (congrArg _ q)
  obtain ⟨m1, p1, -, -, x1, l1, t1⟩ := x.stp32 (a := e) c (by omega) (by omega) (by omega)
  obtain ⟨m2, p2, -, -, x2, l2, t2⟩ := x1.stp32 (a := e + 4) u (by omega) (by omega) (by omega)
  obtain ⟨p3, x3, l3, t3, -⟩ := x2.st64 (Z := fun q => q = e + 8) (k := x.top) (a := e + 8) (v := da) (by omega) (by unfold Pln Cel BvW; omega) (by unfold Arn; omega) fun _ => rfl
  obtain ⟨m4, p4, -, -, x4, l4, t4⟩ := x3.stp32 (a := e + 16) dn (by omega) (by omega) (by omega)
  obtain ⟨m5, p5, r5, -, x5, l5, t5⟩ := x4.stp32 (a := e + 20) (nw h0.nIdx) (by omega) (by omega) (by omega)
  obtain ⟨m6, p6, r6, g6, x6, l6, t6⟩ := x5.stp32 (a := e + 24) im (by omega) (by omega) (by omega)
  obtain ⟨m7, p7, -, g7, x7, l7, t7⟩ := x6.stp32 (a := e + 28) 0 (by omega) (by omega) (by omega)
  refine ⟨m1, p1, m2, p2, _, p3, m4, p4, m5, p5, m6, p6, m7, p7, x7, ?_⟩
  have inR : ∀ {a : W}, t ≤ a.toNat → a.toNat < t + 32 → ∀ q, q = align8 a → t ≤ q.toNat ∧ q.toNat < t + 32 := fun {a} a1 a2 q hq => by subst hq; have := align8_toNat a; omega
  have L : x.Le x.top (fun q => t ≤ q.toNat ∧ q.toNat < t + 32) x7 := by
    have a1 := (l1 x.top).mono (Nat.le_refl _) (inR (a := e) (by omega) (by omega))
    have a2 := (l2 x.top).mono (Nat.le_refl _) (inR (a := e + 4) (by omega) (by omega))
    have a3 := l3.mono (Nat.le_refl _) (Z' := fun q => t ≤ q.toNat ∧ q.toNat < t + 32) fun q hq => by subst hq; omega
    have a4 := (l4 x.top).mono (Nat.le_refl _) (inR (a := e + 16) (by omega) (by omega))
    have a5 := (l5 x.top).mono (Nat.le_refl _) (inR (a := e + 20) (by omega) (by omega))
    have a6 := (l6 x.top).mono (Nat.le_refl _) (inR (a := e + 24) (by omega) (by omega))
    have a7 := (l7 x.top).mono (Nat.le_refl _) (inR (a := e + 28) (by omega) (by omega))
    have r := Nat.le_refl x.top
    exact (((((a1.trans a2 r).trans a3 r).trans a4 r).trans a5 r).trans a6 r).trans a7 r
  have hw20 : ld32 C m7 (e + 20) = some (nw h0.nIdx) := by rw [g7 _ (by omega) (ne (by omega)), g6 _ (by omega) (ne (by omega)), r5, lo32_small (by rw [nw_toNat hni]; exact hni)]
  have hw24 : ld32 C m7 (e + 24) = some im := by rw [g7 _ (by omega) (ne (by omega)), r6, lo32_small h5.lt32]
  have lowI : ∀ i, i < ctx.hiAt pr.length → nestHoleImg ctx (h0 :: pr) i = nestHoleImg ctx pr i := fun i hi => holeImg_low (l := [h0]) hi
  have hhi : ctx.hiAt pr.length = ctx.nP + ctx.names.length + pr.length := rfl
  refine ⟨L, by omega, f1, by rw [List.length_cons]; omega, by omega, ht, fun i hi => ?_, ?_⟩
  · have hi' : i < pr.reverse.length + 1 := by rw [List.reverse_cons, List.length_append] at hi; exact hi
    by_cases q : i < pr.reverse.length
    · have g : (h0 :: pr).reverse[i] = pr.reverse[i] := by simp only [List.reverse_cons]; exact List.getElem_append_left q
      rw [g]
      obtain ⟨b1, b2⟩ := f5 i q
      rw [List.length_reverse] at q
      have en := recA_nat (pp := pp) (o := 20) (i := i) (by omega) (by omega) (by decide)
      rw [show (20 : W).toNat = 20 from rfl] at en
      exact ⟨(L.half (by omega) (by omega) fun q hq => by omega).trans b1, b2⟩
    · obtain rfl : i = pr.length := by rw [List.length_reverse] at q hi'; omega
      have g : (h0 :: pr).reverse[pr.length] = h0 := by
        simp only [List.reverse_cons]
        rw [List.getElem_append_right (by rw [List.length_reverse]; exact Nat.le_refl _)]
        simp
      rw [g, ← he]
      exact ⟨hw20, hni⟩
  · obtain ⟨c1, c2, lt, ⟨root, c3, c4, c5⟩, ⟨q1, q2, q3⟩, c6, c7⟩ := f6
    have cel : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776304 → m7 q = s.mem q := fun q a b => L.ps q (by unfold Pst; omega) fun z => by omega
    refine ⟨(cel _ (by decide) (by decide)).trans c1, (cel _ (by decide) (by decide)).trans c2, by rw [List.length_cons]; omega, ⟨root, (cel _ (by decide) (by decide)).trans c3, ⟨c4.1, c4.2.1, Nat.le_trans c4.2.2 L.top⟩, fun j hj => ?_⟩, ⟨q1, q2, by rw [List.length_cons]; omega⟩, fun j hj => ?_, fun i hi => ?_⟩
    · obtain ⟨w, t', w1, w2, w3⟩ := c5 j hj
      have hx := x.th
      have ea := ad4_toNat (p := root) (i := j) (by have := c4.2.2; omega)
      have := align8_toNat (ad4 root j)
      have a4 := c4.1; have a5 := c4.2.1; have a6 := c4.2.2; have a8 := x.t8
      exact ⟨w, t', (ld32_congr (by omega) (L.ar _ (by unfold Arn; omega) (by omega))).trans w1, (lowI _ (by omega)).trans w2, L.den w3⟩
    · by_cases q : j < pr.length
      · obtain ⟨w, t', w1, w2, w3⟩ := c6 j q
        have en := imA_nat (p := pp) (j := j) (by omega)
        exact ⟨w, t', (L.half (by omega) (by omega) fun q hq => by omega).trans w1, (lowI _ (by omega)).trans w2, L.den w3⟩
      · obtain rfl : j = pr.length := by rw [List.length_cons] at hj; omega
        exact ⟨im, T, by show ld32 C m7 (pp + nw pr.length <<< (5 : Nat) + 24) = _; rw [← he]; exact hw24, himg, L.den h5⟩
    · rcases hi with hi | hi
      · rw [lowI i (by omega)]; exact c7 i (.inl hi)
      · rw [List.length_cons] at hi
        rw [nestHoleImg, ite_eq_right (by omega)]
        exact c7 i (.inr (by omega))
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Lz.toLs
#print axioms ConPanqueque.Lift.Front.Kx.Dsc.app
#print axioms ConPanqueque.Lift.Front.Kx.frPut
