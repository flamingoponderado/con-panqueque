import ConPanqueque.Lift.Trial.PairRep

/-!
# Trial: a verdict is stored

**`PrRep.upd`**: the word of one pair changes so that it answers as before and as the new type says; the words of the other pairs keep their answers.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM (assoc2All)
open NM.L2 (FCell State VOK VRec Tabs setT posHit2 negHit2)

variable {σ : Type}

/-- The model's list of a verdict is `l`. -/
def setPr (neg : Bool) (l : List PEnt) (t : Tabs) : Tabs := if neg then { t with neg := l } else { t with pos := l }

theorem prL_set {neg neg' : Bool} {l : List PEnt} {t : Tabs} : prL neg' (setPr neg l t) = if neg' = neg then l else prL neg' t := by
  cases neg <;> cases neg' <;> rfl

theorem assoc2All_comm {κ ν : Type} [DecidableEq κ] {a b : κ} : ∀ {l : List ((κ × κ) × ν)}, assoc2All a b l = assoc2All b a l
  | [] => rfl
  | ((x, y), v) :: l => by
    rw [assoc2All, assoc2All, assoc2All_comm (l := l)]
    by_cases h : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun q => h q.symm]

/-- A word of a single type needs neither a cell nor `T_PX`. -/
theorem hitW_congr {neg : Bool} {hx hx' : W → W} {p c c' t : W} {n : Bool} (h : p >>> (31 : Nat) ≠ 0 → c' = c ∧ hx' (pair (p &&& 2147483647) t) = hx (pair (p &&& 2147483647) t)) :
    hitW neg hx' p c' t n = hitW neg hx p c t n := by
  unfold hitW
  by_cases a : p = 0
  · rw [ite_eq_left a, ite_eq_left a]
  · rw [ite_eq_right a, ite_eq_right a]
    by_cases b : p >>> (31 : Nat) = 0
    · rw [ite_eq_left b, ite_eq_left b]
    · obtain ⟨e1, e2⟩ := h b
      rw [ite_eq_right b, ite_eq_right b, e1, e2]

theorem setPr_le {fs : State} (hwf : fs.WF) (hc : fs.COK) {neg : Bool} {l : List PEnt} : fs.Le (setT (setPr neg l) fs) := by
  cases neg
  · exact (NM.L2.setT_spec hwf hc fun t => { t with pos := l }).1
  · exact (NM.L2.setT_spec hwf hc fun t => { t with neg := l }).1

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **One pair changes.** -/
theorem PrRep.upd (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {m m' : W → W} {neg : Bool} {x y : Nat} {A : Option Nat} (hx : VOK fs x) (hy : VOK fs y) (hA : ∀ t, A = some t → VOK fs t)
    (hok : ∀ neg, ∀ p ∈ prL neg fs.c.t, VOK fs p.1.1 ∧ VOK fs p.1.2 ∧ ∀ t, p.2 = some t → VOK fs t) {H H' : Bool → W → W} {hx1 hx1' : W → W} {d d' : Nat}
    (c1 : ∀ neg k (u : W), u ≠ 0 → u.toNat < 2 ^ 31 → hitW neg hx1 (H neg k) (pdW C m (H neg k)) u (decide (u = 1)) = hitWL neg (wordsOf I (prL neg fs.c.t) k) u)
    (c3 : ∀ neg k, H neg k >>> (31 : Nat) ≠ 0 → 1 ≤ (H neg k &&& 2147483647).toNat ∧ (H neg k &&& 2147483647).toNat < d)
    (c4 : ∀ neg k neg' k', H neg k >>> (31 : Nat) ≠ 0 → H neg' k' >>> (31 : Nat) ≠ 0 → H neg k &&& 2147483647 = H neg' k' &&& 2147483647 → neg = neg' ∧ k = k')
    (m1 : ∀ neg, T64.Map64 C m' (prT neg).d (prT neg).p 27 (H' neg)) (m2 : T64.Map64 C m' nPX.d nPX.p 26 hx1') (m3 : ld64 C m' PDN = some (nw d')) (d1 : 1 ≤ d') (d2 : d' ≤ 268435456) (hd : d ≤ d')
    (e1 : ∀ neg' k, ¬ (neg' = neg ∧ k = pkW I x y) → H' neg' k = H neg' k)
    (e2 : ∀ neg' k, ¬ (neg' = neg ∧ k = pkW I x y) → H neg' k >>> (31 : Nat) ≠ 0 → pdW C m' (H neg' k) = pdW C m (H neg' k) ∧ ∀ t : W, t.toNat < 2 ^ 31 → hx1' (pair (H neg' k &&& 2147483647) t) = hx1 (pair (H neg' k &&& 2147483647) t))
    (e3 : ∀ u : W, u ≠ 0 → u.toNat < 2 ^ 31 → hitW neg hx1' (H' neg (pkW I x y)) (pdW C m' (H' neg (pkW I x y))) u (decide (u = 1)) =
      ((if neg then decide (u = 1) || decide (tyP I A = u) else decide (tyP I A = 1) || decide (tyP I A = u)) || hitW neg hx1 (H neg (pkW I x y)) (pdW C m (H neg (pkW I x y))) u (decide (u = 1))))
    (e4 : H' neg (pkW I x y) >>> (31 : Nat) ≠ 0 → 1 ≤ (H' neg (pkW I x y) &&& 2147483647).toNat ∧ (H' neg (pkW I x y) &&& 2147483647).toNat < d' ∧
      ∀ neg' k, ¬ (neg' = neg ∧ k = pkW I x y) → H neg' k >>> (31 : Nat) ≠ 0 → H neg' k &&& 2147483647 ≠ H' neg (pkW I x y) &&& 2147483647)
    (e5 : ∀ q t : W, q.toNat < 2 ^ 32 → t.toNat < 2 ^ 32 → hx1' (pair q t) ≠ 0 → q.toNat < d') :
    PrRep C m' I (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs) := by
  have hle : fs.Le (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs) := setPr_le h.wf h.cok
  have eL : ∀ neg', prL neg' (setT (setPr neg (((x, y), A) :: prL neg fs.c.t)) fs).c.t = if neg' = neg then ((x, y), A) :: prL neg fs.c.t else prL neg' fs.c.t := fun neg' => prL_set
  refine ⟨fun neg' p hp => ?_, H', hx1', d', m1, m2, m3, d1, d2, fun neg' k u u0 u31 => ?_, fun neg' k hk => ?_, fun n1 k1 n2 k2 q1 q2 q3 => ?_, e5⟩
  · rw [eL] at hp
    have : p = ((x, y), A) ∨ p ∈ prL neg' fs.c.t := by
      by_cases q : neg' = neg
      · rw [ite_eq_left q] at hp; subst q; exact List.mem_cons.mp hp
      · rw [ite_eq_right q] at hp; exact .inr hp
    rcases this with rfl | hp
    · exact ⟨vokUp hle hx, vokUp hle hy, fun t e => vokUp hle (hA t e)⟩
    · obtain ⟨g1, g2, g3⟩ := hok neg' p hp; exact ⟨vokUp hle g1, vokUp hle g2, fun t e => vokUp hle (g3 t e)⟩
  · rw [eL]
    by_cases q : neg' = neg ∧ k = pkW I x y
    · obtain ⟨rfl, rfl⟩ := q
      rw [ite_eq_left rfl, e3 u u0 u31, c1 _ _ u u0 u31, wordsOf, ite_eq_left rfl, hitWL_cons]
    · have ea : wordsOf I (if neg' = neg then ((x, y), A) :: prL neg fs.c.t else prL neg' fs.c.t) k = wordsOf I (prL neg' fs.c.t) k := by
        by_cases q' : neg' = neg
        · rw [ite_eq_left q', wordsOf, ite_eq_right fun e => q ⟨q', e.symm⟩, q']
        · rw [ite_eq_right q']
      rw [ea, e1 _ _ q, ← c1 _ _ u u0 u31]
      exact hitW_congr fun g => ⟨(e2 _ _ q g).1, (e2 _ _ q g).2 _ u31⟩
  · by_cases q : neg' = neg ∧ k = pkW I x y
    · obtain ⟨rfl, rfl⟩ := q; exact ⟨(e4 hk).1, (e4 hk).2.1⟩
    · rw [e1 _ _ q] at hk ⊢; have := c3 _ _ hk; exact ⟨this.1, by omega⟩
  · by_cases a1 : n1 = neg ∧ k1 = pkW I x y <;> by_cases a2 : n2 = neg ∧ k2 = pkW I x y
    · exact ⟨a1.1.trans a2.1.symm, a1.2.trans a2.2.symm⟩
    · obtain ⟨rfl, rfl⟩ := a1; rw [e1 _ _ a2] at q2 q3; exact absurd q3.symm ((e4 q1).2.2 _ _ a2 q2)
    · obtain ⟨rfl, rfl⟩ := a2; rw [e1 _ _ a1] at q1 q3; exact absurd q3 ((e4 q2).2.2 _ _ a1 q1)
    · rw [e1 _ _ a1] at q1 q3; rw [e1 _ _ a2] at q2 q3; exact c4 _ _ _ _ q1 q2 q3
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.PrRep.upd
