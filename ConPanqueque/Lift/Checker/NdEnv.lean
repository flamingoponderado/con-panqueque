import ConPanqueque.Lift.Checker.NdInf

/-!
# the state of the nodes

**`NdE`**: everything `nd_new` reads, for the nodes below the counter `B`.  **`NdE.ph1`**: it survives the first half of `nd_new`, which
works on the parameter sets, the literal flags and the mark of the bignums only.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche NM.L2

variable {σ : Type}

theorem seqS_assoc (m : PM σ SR) (f k : List W → PM σ SR) : PM.seqS m (fun x => PM.seqS (f x) k) = PM.seqS (PM.seqS m f) k := by
  funext s
  simp only [PM.seqS]
  rcases m s with ⟨(vs | vs | vs | r), s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rfl

/-- A test that fails. -/
theorem wp_skip {c : Prop} [Decidable c] {m : PM σ SR} {x : List W} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} {s : St σ} (hc : ¬ c) (h : Q (.norm x) s) :
    wp (if c then m else PM.pure (SR.norm x)) Q X s := by rw [ite_eq_right hc]; exact wp_pure h

/-- The table of the largest free variable. -/
def xfD : W := 68719482112
def xfP : W := 181196029952

theorem layXF {C : Ctx} (hA : DomAll C) : T64.Lay C xfD xfP 24 := by
  have h1 : xfD.toNat = 68719482112 := rfl
  have h2 : xfP.toNat = 181196029952 := rfl
  exact ⟨by decide, by decide, by omega, fun a a1 a2 a3 => hA a a1 (by omega) (by omega), by decide, by omega, fun a a1 a2 a3 => hA a a1 (by omega) (by omega), by unfold Apart; omega⟩

theorem ownXF {q : W} (h : T64.Own xfD xfP 24 q) : (68719482112 ≤ q.toNat ∧ q.toNat < 68719482176) ∨ (181196029952 ≤ q.toNat ∧ q.toNat < 181732900864) := by
  have h1 : xfD.toNat = 68719482112 := rfl
  have h2 : xfP.toNat = 181196029952 := rfl
  unfold T64.Own at h; omega

/-- What the first half may write. -/
def Ph1 (q : W) : Prop := PvOwn q ∨ LitC q ∨ q = 68719478152

theorem Ph1.num {q : W} (h : Ph1 q) : q.toNat = 68719476792 ∨ q.toNat = 68719476800 ∨ q.toNat = 68719476808 ∨ q.toNat = 68719478152 ∨ (68719482944 ≤ q.toNat ∧ q.toNat < 68719483456) ∨
    (123480309760 ≤ q.toNat ∧ q.toNat < 125896228864) ∨ (136365211648 ≤ q.toNat ∧ q.toNat < 137438953472) ∨ (176898965504 ≤ q.toNat ∧ q.toNat < 176901062656) := by
  rcases h with ((h | h | h | h) | h) | h | h
  · rcases h with rfl | rfl | h | h
    · decide
    · decide
    · omega
    · have := ownPS h; omega
  · unfold InArg at h; omega
  · omega
  · subst h; decide
  · omega
  · rcases h with rfl | rfl | rfl <;> decide
  · subst h; decide

theorem Reps_keep {C : Ctx} (hD : DomL C) {m m' : W → W} {a : Atoms} (h : Reps C m a) (e : ∀ q, LvA q → m' q = m q) : Reps C m' a :=
  ⟨h.lv.frame hD fun q hq => e q (.inl (.inl hq)), h.ls.frame hD (.refl _) fun q hq => e q (.inr (.inl hq)), h.ml.frame hD (.refl _) fun q hq => e q (.inl (.inr hq)),
    h.mls.frame hD (.refl _) fun q hq => e q (.inr (.inr (.inl hq))), h.mi.frame hD h.ls.nin rfl (Nat.le_refl _) fun q hq => e q hq.lv⟩

theorem LitI_keep {m m' : W → W} {A : Atoms} {env : Env} (h : LitI m A env) (e : ∀ q : W, 68719476792 ≤ q.toNat → q.toNat < 68719476816 ∨ 68719477248 ≤ q.toNat → q.toNat < 68719477496 → m' q = m q) : LitI m' A env :=
  ⟨by rw [e _ (by decide) (.inl (by decide)) (by decide)]; exact h.fN, by rw [e _ (by decide) (.inl (by decide)) (by decide)]; exact h.fB, by rw [e _ (by decide) (.inl (by decide)) (by decide)]; exact h.fS,
    fun p N hp => by have := litCells_num hp; rw [e p (by omega) (.inr (by omega)) (by omega)]; exact h.cell p N hp⟩

/-- **The state of the nodes below `B`.** -/
structure NdE (C : Ctx) (m : W → W) (A : Atoms) (env : Env) (B : Nat) (ps : Nat → List W) (n P : Nat) : Prop where
  all : NdAll C m A B env ps n
  pv : PvSt C m A m ps n P
  rp : Reps C m A
  kd : Kinds C m A env
  li : LitI m A env
  wm : WmN m
  cnt : m 68719476744 = nw B
  lo : 2 ^ 31 ≤ B
  xf : ∃ f, T64.Map64 C m xfD xfP 24 f

/-- The word of the set id. -/
def psA (N : W) : W := 118648471552 + N >>> (2 : Nat)

theorem psA_nat {N : W} (h : N.toNat < 2 ^ 32) : (psA N).toNat = 118648471552 + N.toNat / 4 := by
  unfold psA; rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (118648471552 : W).toNat = 118648471552 from rfl]; omega

theorem MW.keep {C : Ctx} {m m' : W → W} {N M F : W} (hN : N.toNat < 2 ^ 32) (h16 : N.toNat % 16 = 0) (h : MW C m N M F) (hw : WmN m) (e1 : m' (align8 (N >>> (2 : Nat) + 536870912)) = m (align8 (N >>> (2 : Nat) + 536870912)))
    (e2 : (m 68719476840).toNat ≤ (m' 68719476840).toNat) (e3 : ∀ k, k < (m 68719476840).toNat → m' (wA k) = m (wA k) ∧ m' (align8 (fA k)) = m (align8 (fA k))) : MW C m' N M F := by
  obtain ⟨g1, g2, w, h1, h2⟩ := h
  unfold WmN at hw
  have : (N >>> (2 : Nat) + 536870912).toNat = N.toNat / 4 + 536870912 := by rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (536870912 : W).toNat = 536870912 from rfl]; omega
  exact ⟨g1, g2, w, (ld32_congr (by omega) e1).trans h1, h2.imp id fun ⟨a, k, k1, k2, k3, k4⟩ => ⟨a, k, Nat.lt_of_lt_of_le k1 e2, k2, (e3 k k1).1.trans k3,
    (ld32_congr (by have := fA_nat (k := k) (by omega); omega) (e3 k k1).2).trans k4⟩⟩

/-- **The record of a node stays.** -/
theorem NInf.keep {C : Ctx} {m m' : W → W} {A : Atoms} {env : Env} {ps ps' : Nat → List W} {n n' : Nat} {N : W} {t : Expr} (hN : N.toNat < 2 ^ 32) (h16 : N.toNat % 16 = 0) (h : NInf C m A env ps n N t) (hn : n ≤ n') (hx : ∀ j, j < n → ps' j = ps j)
    (e1 : m' (w1A N) = m (w1A N)) (e2 : ∀ M F, MW C m N M F → MW C m' N M F) (e3 : ld32 C m' (psA N) = ld32 C m (psA N)) : NInf C m' A env ps' n' N t := by
  obtain ⟨⟨w, f1, f2⟩, ⟨r, r1, r2⟩, ⟨M, F, m1, m2⟩, ⟨i, i1, i2, i3⟩⟩ := h
  have a12 := (node_ad hN) 12 (by decide); rw [show (12 : W).toNat = 12 from rfl] at a12
  refine ⟨⟨w, (ld8_congr (by rw [al_w1 hN h16 (by decide) (by decide)]; exact e1)).trans f1, f2⟩, ⟨r, (ld32_congr (by omega) (by rw [al_w1 hN h16 (by decide) (by decide)]; exact e1)).trans r1, r2⟩, ⟨M, F, e2 M F m1, m2⟩,
    ⟨i, Nat.lt_of_lt_of_le i1 hn, e3.trans i2, by rw [hx i i1]; exact i3⟩⟩

theorem NdE.ph1 {C : Ctx} (hA : DomAll C) {m m' : W → W} {A : Atoms} {env : Env} {B : Nat} {ps ps' : Nat → List W} {n n' P P' : Nat} (h : NdE C m A env B ps n P) (hB : B ≤ 4026531840)
    (e : ∀ q, ¬ Ph1 q → m' q = m q) (hpv : PvSt C m A m' ps' n' P') (hn : n ≤ n') (hx : ∀ j, j < n → ps' j = ps j) (hl : LitI m' A env) : NdE C m' A env B ps' n' P' := by
  have low : ∀ q : W, q.toNat < 2 ^ 36 → m' q = m q := fun q hq => e q fun c => by have := c.num; omega
  have hw := h.wm; unfold WmN at hw
  have ew : m' 68719476840 = m 68719476840 := e _ fun c => by have := c.num; revert this; decide
  refine ⟨fun N t hd => ?_, ⟨hpv.sets, hpv.pun, hpv.lv, hpv.ls, fun _ _ _ => rfl⟩, ?_, ?_, hl, ?_, ?_, h.lo, ?_⟩
  · obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have r1 := r.lo; have r2 := r.hi; have r3 := r.bd
    have r4 := r.al; have a1 := psA_nat r2; have a2 := align8_toNat (psA N); have a3 := w1A_toNat r2; have a4 := align8_toNat (N >>> (2 : Nat) + 536870912)
    have a5 : (N >>> (2 : Nat) + 536870912).toNat = N.toNat / 4 + 536870912 := by rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (536870912 : W).toNat = 536870912 from rfl]; omega
    refine (h.all N t (hd.low fun q hq => (low q hq).symm)).keep r2 r.al hn hx (low _ (by omega)) (fun M F hM => hM.keep r2 r.al h.wm (low _ (by omega)) (by rw [ew]; exact Nat.le_refl _) fun k hk => ?_) ?_
    · have := wA_nat (k := k) (by omega); have := fA_nat (k := k) (by omega); have := align8_toNat (fA k)
      exact ⟨e _ fun c => by have := c.num; omega, e _ fun c => by have := c.num; omega⟩
    · exact ld32_congr (by omega) (e _ fun c => by have := c.num; omega)
  · exact Reps_keep hA.domL h.rp fun q hq => e q fun c => by have := c.num; have := hq.num; omega
  · exact h.kd.congr fun q q1 q2 => e q fun c => by have := c.num; omega
  · unfold WmN; rw [ew]; exact hw
  · rw [e _ fun c => by have := c.num; revert this; decide]; exact h.cnt
  · obtain ⟨f, hf⟩ := h.xf
    exact ⟨f, hf.frame (layXF hA) fun q hq => e q fun c => by have := c.num; have := ownXF hq; omega⟩
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.NdE.ph1
#print axioms ConPanqueque.Lift.Nd.seqS_assoc
