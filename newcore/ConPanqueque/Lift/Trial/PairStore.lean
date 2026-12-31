import ConPanqueque.Lift.Trial.PairPut

/-!
# Trial: `pair_store`

**`pair_store_wp`**: `pair_store` adds a type to the model's list.  **`pair_skip_wp`**: `different` at no type is not stored twice.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM (assoc2All)
open NM.L2 (FCell State VOK VRec Tabs setT posHit2 negHit2)

variable {σ : Type}

/-- One entry of one of the two tables. -/
def putH (neg : Bool) (k w : W) (H : Bool → W → W) : Bool → W → W := fun n q => if n = neg ∧ q = k then w else H n q

theorem putH_self {neg : Bool} {k w : W} {H : Bool → W → W} : putH neg k w H neg k = w := ite_eq_left ⟨rfl, rfl⟩
theorem putH_ne {neg n : Bool} {k w q : W} {H : Bool → W → W} (h : ¬ (n = neg ∧ q = k)) : putH neg k w H n q = H n q := ite_eq_right h

/-- The areas are apart. -/
theorem prSep {n n' : Bool} {q : W} (h : T64.Own (prT n).d (prT n).p 27 q) : (n ≠ n' → ¬ T64.Own (prT n').d (prT n').p 27 q) ∧ ¬ T64.Own nPX.d nPX.p 26 q ∧ ¬ (150323855360 ≤ q.toNat ∧ q.toNat < 151397597184) ∧ q ≠ PDN := by
  have e1 : nPOS.d.toNat = 68719481472 := rfl
  have e2 : nPOS.p.toNat = 205355220992 := rfl
  have e3 : nNEG.d.toNat = 68719481536 := rfl
  have e4 : nNEG.p.toNat = 209650188288 := rfl
  have e5 : nPX.d.toNat = 68719481728 := rfl
  have e6 : nPX.p.toNat = 216629510144 := rfl
  have e7 : PDN.toNat = 68719477832 := rfl
  unfold T64.Own at *
  cases n <;> cases n' <;> simp only [prT, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;>
    exact ⟨fun c => by first | exact absurd rfl c | omega, by omega, by omega, fun c => by subst c; omega⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **Nothing is stored** for `different` at no type where the pair has an entry. -/
theorem pair_skip_wp (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hR : PrRep C s.mem I fs) {x y : Nat} (hx : VOK fs x) (hy : VOK fs y) (hne : assoc2All x y fs.c.t.neg ≠ []) :
    wp (Nm.l_pair_store C nNEG.d 1 (pkW I x y) 0) (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  obtain ⟨H, hx1, d, m1, m2, m3, d1, d2, c1, c3, c4, c5⟩ := hR.map
  have hc := (c1 true (pkW I x y) 1 (by decide) (by decide)).trans (h.wordsOf_hit (neg := true) (A := none) hx hy (fun _ e => nomatch e) (hR.ok true))
  have hp : H true (pkW I x y) ≠ 0 := fun e => by
    rw [e] at hc
    have hc : hitW true hx1 0 _ _ _ = !(assoc2All x y fs.c.t.neg).isEmpty := hc
    unfold hitW at hc; rw [ite_eq_left rfl] at hc
    cases q : assoc2All x y fs.c.t.neg with
    | nil => exact hne q
    | cons _ _ => rw [q] at hc; cases hc
  have hkn := h.pk_ne hx hy
  have hr := c3 true (pkW I x y)
  show wp (Nm.s_pair_store C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pair_store]
  refine wp_retS (wp_call ((T64.tab_get_wp (X := X) (s := s.dec) (d := (prT true).d) (layPr hD true) (m1 true) hkn).imp ?_ fun _ _ _ x => wp_throw x))
  rintro p s1 ⟨rfl, e1, e2⟩
  have e1 : s1.mem = s.mem := e1
  have e2 : s1.ffi = s.ffi := e2
  generalize H true (pkW I x y) = p at hp hr ⊢
  refine wp_popS (wp_seqS (wp_ite (fun q => absurd q hp) fun _ => wp_pure (wp_popS (wp_seqS ?_))))
  refine wp_ite (fun _ => wp_pure ?_) fun q1 => ?_
  · refine wp_ite (fun _ => wp_pure ⟨e1, e2⟩) fun _ => wp_seqS (wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => wp_ite (fun _ => wp_pure ⟨e1, e2⟩) fun e => absurd rfl e)
  · obtain ⟨r1, r2⟩ := hr q1
    have hn := pdA_nat (q := p &&& 2147483647) (by omega)
    have a8 := align8_toNat (pdA (p &&& 2147483647))
    have hd := hD.reg.misc (align8 (pdA (p &&& 2147483647))) (by omega) (by omega) (by omega)
    refine wp_ev (by show ld32 C s1.mem (pdA (p &&& 2147483647)) = _; rw [ld32_eq C s1.mem (show (pdA (p &&& 2147483647)).toNat % 4 = 0 by omega), ite_eq_left hd]) (wp_pure ?_)
    exact wp_ite (fun _ => wp_pure ⟨e1, e2⟩) fun _ => wp_seqS (wp_ite (fun e => absurd (show (1 : W) = 0 from e) (by decide)) fun _ => wp_ite (fun _ => wp_pure ⟨e1, e2⟩) fun e => absurd rfl e)

/-! ### The memory writes -/

/-- The word of a new cell. -/
theorem listW {d : Nat} (hd : d < 268435456) : (nw d ||| 2147483648) >>> (31 : Nat) ≠ 0 ∧ (nw d ||| 2147483648) &&& 2147483647 = nw d ∧ lo32 (nw d ||| 2147483648) = nw d ||| 2147483648 ∧ (nw d).toNat = d := by
  have e0 : (nw d).toNat = d := by unfold nw; rw [BitVec.toNat_ofNat]; omega
  have e1 : (nw d ||| 2147483648).toNat = 2147483648 + d := by
    rw [BitVec.toNat_or, e0, show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  refine ⟨fun q => ?_, BitVec.eq_of_toNat_eq ?_, lo32_small (by omega), e0⟩
  · have q := congrArg BitVec.toNat q
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e1, show (0 : W).toNat = 0 from rfl] at q; omega
  · rw [BitVec.toNat_and, e1, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e0]; omega

/-- A single word is small. -/
theorem single_lt {p : W} (h : p >>> (31 : Nat) = 0) : p.toNat < 2 ^ 31 := by
  have q := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0 : W).toNat = 0 from rfl] at q; omega

/-- The tables after a write to one of them. -/
theorem prMaps (hD : DomL C) {m m' : W → W} {H : Bool → W → W} {hx1 : W → W} {d : Nat} {neg : Bool} {k w : W} (m1 : ∀ n, T64.Map64 C m (prT n).d (prT n).p 27 (H n)) (m2 : T64.Map64 C m nPX.d nPX.p 26 hx1)
    (m3 : ld64 C m PDN = some (nw d)) (p2 : T64.Map64 C m' (prT neg).d (prT neg).p 27 (T64.fset (H neg) k w)) (p3 : ∀ a, ¬ T64.Own (prT neg).d (prT neg).p 27 a → m' a = m a) :
    (∀ n, T64.Map64 C m' (prT n).d (prT n).p 27 (putH neg k w H n)) ∧ T64.Map64 C m' nPX.d nPX.p 26 hx1 ∧ ld64 C m' PDN = some (nw d) ∧ (∀ a : W, 150323855360 ≤ a.toNat → a.toNat < 151397597184 → m' a = m a) := by
  refine ⟨fun n => ?_, m2.frame (layPX hD) fun a ha => p3 a fun c => (prSep (n' := neg) c).2.1 ha, ?_, fun a a1 a2 => p3 a fun c => (prSep (n' := neg) c).2.2.1 ⟨a1, a2⟩⟩
  · by_cases e : n = neg
    · subst e
      have : putH n k w H n = T64.fset (H n) k w := funext fun q => by unfold putH T64.fset; simp
      rw [this]; exact p2
    · have : putH neg k w H n = H n := funext fun q => putH_ne fun c => e c.1
      rw [this]; exact (m1 n).frame (layPr hD n) fun a ha => p3 a ((prSep ha).1 e)
  · unfold ld64 at m3 ⊢; rw [p3 PDN fun c => (prSep (n' := neg) c).2.2.2 rfl]; exact m3

/-- A cell is read from the words of its area. -/
theorem pdW_congr {m m' : W → W} (hm : ∀ a : W, 150323855360 ≤ a.toNat → a.toNat < 151397597184 → m' a = m a) {p : W} (hp : (p &&& 2147483647).toNat < 268435456) : pdW C m' p = pdW C m p := by
  have hn := pdA_nat hp
  have a8 := align8_toNat (pdA (p &&& 2147483647))
  unfold pdW; rw [ld32_congr (by omega) (hm _ (by omega) (by omega))]
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.pair_skip_wp
#print axioms ConPanqueque.Lift.Stores.prMaps
#print axioms ConPanqueque.Lift.Stores.listW
