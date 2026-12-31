import ConPanqueque.Lift.Trial.NodeRng

/-!
# Trial: level parameters

**`within_wp`**: if `fe_within` answers a nonzero word, the level parameters of the term are among the names at `lpp`.  **`nodup_wp`**: if `pn_nodup` does, the names
at `p` are distinct.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-- The address of the `i`-th `u32` from `p` on. -/
def ad4 (p : W) (i : Nat) : W := p + nw i <<< (2 : Nat)

/-- **The `u32` words `L` lie at `p`.** -/
def IdA (C : Ctx) (m : W → W) (p : W) (L : List W) : Prop :=
  p.toNat + 4 * L.length < 2 ^ 64 ∧ ∀ i (h : i < L.length), ld32 C m (ad4 p i) = some L[i]

theorem ad4_toNat {p : W} {i : Nat} (h : p.toNat + 4 * i < 2 ^ 64) : (ad4 p i).toNat = p.toNat + 4 * i := by
  unfold ad4 nw
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem ad4_zero (p : W) : ad4 p 0 = p := by unfold ad4 nw; bv_omega

theorem ad4_succ (p : W) (i : Nat) : ad4 p i + 4 = ad4 p (i + 1) := by
  unfold ad4 nw
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show (4 : W).toNat = 4 from rfl]
  omega

theorem ad4_end {p : W} {n : W} {L : List W} (hn : n.toNat = L.length) : p + n <<< (2 : Nat) = ad4 p L.length := by
  unfold ad4 nw; rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ad4_lt {p : W} {i n : Nat} (h : p.toNat + 4 * n < 2 ^ 64) (hi : i ≤ n) : ad4 p i < ad4 p n ↔ i < n := by
  rw [BitVec.lt_def, ad4_toNat (by omega), ad4_toNat h]; omega

/-- The names of a list of ids. -/
def nms (A : Atoms) (L : List W) : List Name := L.map fun w => A.name w.toNat

/-- **The parameter sets of the nodes.** -/
def ParC (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) : Prop := ∀ N t, Den C m A B N t → ∃ v, ld32 C m (110595407872 + N <<< (2 : Nat)) = some v ∧ v.toNat < 2 ^ 16 ∧
  (v = 0 → t.allLevelParamsDefined [] = true) ∧
  (v ≠ 0 → ∃ o n L, ld32 C m (123480309760 + v <<< (3 : Nat)) = some o ∧ ld32 C m (123480309760 + v <<< (3 : Nat) + 4) = some n ∧ n.toNat = L.length ∧ o.toNat + n.toNat ≤ 268173312 ∧
    IdA C m (123481358336 + o <<< (2 : Nat)) L ∧ t.allLevelParamsDefined (nms A L) = true)

theorem lvl_mono {p q : List Name} (h : ∀ x ∈ p, x ∈ q) : ∀ l : Level, l.allParamsDefined p = true → l.allParamsDefined q = true := by
  intro l
  induction l with
  | zero => exact id
  | succ l ih => exact ih
  | max a b iha ihb => simp only [Level.allParamsDefined, Bool.and_eq_true]; exact fun ⟨x, y⟩ => ⟨iha x, ihb y⟩
  | imax a b iha ihb => simp only [Level.allParamsDefined, Bool.and_eq_true]; exact fun ⟨x, y⟩ => ⟨iha x, ihb y⟩
  | param n => simp only [Level.allParamsDefined, List.contains_iff_mem]; exact h n

theorem expr_mono {p q : List Name} (h : ∀ x ∈ p, x ∈ q) : ∀ t : Expr, t.allLevelParamsDefined p = true → t.allLevelParamsDefined q = true := by
  intro t
  induction t with
  | sort u => simp only [Expr.allLevelParamsDefined]; exact lvl_mono h u
  | const n us => simp only [Expr.allLevelParamsDefined, List.all_eq_true]; exact fun g u hu => lvl_mono h u (g u hu)
  | _ => simp_all [Expr.allLevelParamsDefined]

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {B : Nat}

/-- **`fe_within`.** -/
theorem within_wp {N : W} {t : Expr} {s : St σ} {lpp nlp : W} {Lp : List W} (hP : ParC C s.mem A B) (hd : Den C s.mem A B N t) (hL : IdA C s.mem lpp Lp)
    (hn : nlp.toNat = Lp.length) :
    wp (Nm.l_fe_within C N lpp nlp) (fun r s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (r ≠ 0 → t.allLevelParamsDefined (nms A Lp) = true)) X s := by
  obtain ⟨v, h1, -, h2, h3⟩ := hP N t hd
  dsimp only [Nm.l_fe_within, Nm.s_fe_within]
  refine wp_ev h1 (wp_ite (fun q => wp_pure ⟨rfl, rfl, fun _ => expr_mono (fun x hx => absurd hx (by simp)) t (h2 q)⟩) fun q => ?_)
  obtain ⟨o, n, L, g1, g2, g3, -, g4, g5⟩ := h3 q
  refine wp_ev g1 (wp_ev g2 (wp_retS ?_))
  rw [ad4_end g3, ad4_end hn]
  generalize 123481358336 + o <<< (2 : Nat) = a0 at g4 ⊢
  refine wp_seqS (wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ i, i ≤ L.length ∧ vs = [ad4 lpp Lp.length, ad4 a0 L.length, ad4 a0 i, v, N, lpp, nlp] ∧
    ∀ j (h : j < L.length), j < i → L[j] ∈ Lp) ?_ ⟨rfl, rfl, 0, Nat.zero_le _, by rw [ad4_zero], fun _ _ h => absurd h (Nat.not_lt_zero _)⟩)
  rintro vs s1 ⟨m1, f1, i, hi, rfl, hin⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · nrm at z
    have hlt : ¬ i < L.length := fun h => by rw [ite_eq_left ((ad4_lt g4.1 hi).2 h)] at z; exact absurd z (by decide)
    refine wp_pure ⟨m1, f1, fun _ => expr_mono (fun x hx => ?_) t g5⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact List.mem_map.2 ⟨_, hin j hj (by omega), rfl⟩
  nrm at z
  have hlt : i < L.length := Classical.byContradiction fun h => z (ite_eq_right fun h' => h ((ad4_lt g4.1 hi).1 h'))
  nrm
  refine wp_ev (a := L[i]) (by show ld32 C s1.mem _ = _; rw [m1]; exact g4.2 i hlt) (wp_popS ?_)
  refine wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ fd p, vs = [fd, p, L[i], ad4 lpp Lp.length, ad4 a0 L.length, ad4 a0 i, v, N, lpp, nlp] ∧
    (fd ≠ 0 → L[i] ∈ Lp)) ?_ ?_
  · refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ k, k ≤ Lp.length ∧ vs = [0, ad4 lpp k, L[i], ad4 lpp Lp.length, ad4 a0 L.length, ad4 a0 i, v, N, lpp, nlp])
      ?_ ⟨m1, f1, 0, Nat.zero_le _, by rw [ad4_zero]⟩
    rintro vs s2 ⟨m2, f2, k, hk, rfl⟩
    refine ⟨_, rfl, fun _ => ⟨m2, f2, 0, _, rfl, fun h => absurd rfl h⟩, fun z => ?_⟩
    nrm at z
    have hkl : k < Lp.length := Classical.byContradiction fun h => z (ite_eq_right fun h' => h ((ad4_lt hL.1 hk).1 h'))
    nrm
    refine wp_ev (a := Lp[k]) (by show ld32 C s2.mem _ = _; rw [m2]; exact hL.2 k hkl) (wp_seqS (wp_ite (fun e => wp_pure ?_) fun e => wp_pure (wp_pure ?_)))
    · exact ⟨m2, f2, 1, _, rfl, fun _ => e ▸ List.getElem_mem hkl⟩
    · exact ⟨m2, f2, k + 1, hkl, by rw [← ad4_succ]; rfl⟩
  · rintro vs s2 ⟨m2, f2, fd, p, rfl, hfd⟩
    nrm
    refine wp_ite (fun e => wp_pure ⟨m2, f2, fun h => absurd rfl h⟩) fun e => wp_pure ⟨m2, f2, i + 1, hlt, by rw [← ad4_succ]; rfl, fun j hj hji => ?_⟩
    by_cases e' : j = i
    · subst e'; exact hfd e
    · exact hin j hj (by omega)

/-- **`pn_nodup`.** -/
theorem nodup_wp {s : St σ} {p n : W} {L : List W} (hL : IdA C s.mem p L) (hn : n.toNat = L.length) :
    wp (Nm.l_pn_nodup C p n) (fun r s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ (r ≠ 0 → L.Nodup)) X s := by
  have hl : L.length < 2 ^ 64 := by have := hL.1; omega
  have ad : ∀ i, p + nw i <<< (2 : Nat) = ad4 p i := fun _ => rfl
  have lt : ∀ i, i ≤ L.length → (nw i < n ↔ i < L.length) := fun i hi => by rw [BitVec.lt_def, hn, nw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sc : ∀ i, nw i + 1 = nw (i + 1) := fun i => by unfold nw; bv_omega
  dsimp only [Nm.l_pn_nodup, Nm.s_pn_nodup]
  refine wp_retS (wp_seqS (wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ i, i ≤ L.length ∧ vs = [nw i, p, n] ∧
    ∀ j k (h : j < k) (hk : k < L.length), j < i → L[j] ≠ L[k]) ?_ ⟨rfl, rfl, 0, Nat.zero_le _, rfl, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩))
  rintro vs s1 ⟨m1, f1, i, hi, rfl, hin⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · nrm at z
    have hlt : ¬ i < L.length := fun h => by rw [ite_eq_left ((lt i hi).2 h)] at z; exact absurd z (by decide)
    refine wp_pure ⟨m1, f1, fun _ => List.pairwise_iff_getElem.2 fun j k hj hk h => hin j k h hk (by omega)⟩
  nrm at z
  have hlt : i < L.length := Classical.byContradiction fun h => z (ite_eq_right fun h' => h ((lt i hi).1 h'))
  nrm
  refine wp_ev (a := L[i]) (by show ld32 C s1.mem _ = _; rw [m1]; exact hL.2 i hlt) (wp_popS (wp_seqS ?_))
  refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ k, i < k ∧ k ≤ L.length ∧ vs = [nw k, L[i], nw i, p, n] ∧ ∀ j (h : j < L.length), i < j → j < k → L[i] ≠ L[j])
    ?_ ⟨m1, f1, i + 1, by omega, hlt, by rw [← sc], fun j _ h1 h2 => by omega⟩
  rintro vs s2 ⟨m2, f2, k, hik, hk, rfl, hkn⟩
  refine ⟨_, rfl, fun z' => ?_, fun z' => ?_⟩
  · nrm at z'
    have hkl : ¬ k < L.length := fun h => by rw [ite_eq_left ((lt k hk).2 h)] at z'; exact absurd z' (by decide)
    refine wp_pure ⟨m2, f2, i + 1, hlt, by rw [← sc]; rfl, fun j k' h hk' hj => ?_⟩
    by_cases e : j = i
    · subst e; exact hkn k' hk' h (by omega)
    · exact hin j k' h hk' (by omega)
  nrm at z'
  have hkl : k < L.length := Classical.byContradiction fun h => z' (ite_eq_right fun h' => h ((lt k hk).1 h'))
  nrm
  refine wp_ev (a := L[k]) (by show ld32 C s2.mem _ = _; rw [m2]; exact hL.2 k hkl) (wp_ite (fun e => wp_pure ⟨m2, f2, fun h => absurd rfl h⟩) fun e => wp_pure ?_)
  refine ⟨m2, f2, k + 1, by omega, hkl, by rw [← sc], fun j hj h1 h2 => ?_⟩
  by_cases e' : j = k
  · subst e'; exact fun h => e h.symm
  · exact hkn j hj h1 (by omega)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.within_wp
#print axioms ConPanqueque.Lift.Front.nodup_wp
