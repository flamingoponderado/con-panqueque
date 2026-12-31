import ConPanqueque.Lift.Trial.BkKo
import ConPanqueque.Lift.Trial.Case3

/-!
# Trial: the elimination guard, the recursor of a class

**`Kx.elimGuard`**: `ind_elim_guard` is `blockLargeElimAllowed`.  **`Kx.recOf`**: `ind_rec_of` is `classRecOf`: the first recursor of every class.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **What the guard has seen**: the sort is never `Prop`, or the block is one family without containers and with at most one constructor. -/
def ElG (so : Level) (k nC : Nat) (nest : Bool) (Ms : List TargetMajor) : Prop := so.isNeverZero = true ∨ k = 1 ∧ nest = false ∧ nC ≤ 1 ∧ ∀ M ∈ Ms, M.member.isSome = true

set_option maxHeartbeats 2000000 in
/-- **`ind_elim_guard`.** -/
theorem Kx.elimGuard (x : Kx V G g0 s) {large nest : Bool} (h1 : s.mem 292057776216 = 0 ↔ large = false) {so : Level} (h2 : x.Lv (s.mem 292057776224) so) {k nC : Nat} (hk : k < 2 ^ 32) (h3 : s.mem 292057776128 = nw k) (h4 : s.mem 292057776352 = 0 ↔ nest = false)
    (hnC : nC < 2 ^ 32) (h5 : s.mem 292057776264 = nw nC) {Ms : List TargetMajor} {js : List Nat} {hi n : Nat} (hM : x.MsT (s.mem 292057776472) hi n Ms js) (hl : Ms.length < 2 ^ 32) (h6 : s.mem 292057776464 = nw Ms.length) :
    wp (Nm.l_ind_elim_guard C) (fun _ s' => ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ (large = true → ElG so k nC nest Ms)) X s := by
  dsimp only [Nm.l_ind_elim_guard, Nm.s_ind_elim_guard]
  refine wp_ev (x.dm _ _ (by decide)) (wp_ite (fun e => wp_pure ⟨x, fun _ => .refl _, rfl, fun q => absurd (h1.1 e) (by rw [q]; decide)⟩) fun _ => wp_ev (x.dm _ _ (by decide)) (wp_retS ?_))
  obtain ⟨l, l1, l2, l3⟩ := h2
  rw [l1]
  refine wp_call ((lv_never_zero_wp G.hctx _ s.dec _ l x.Q.inv.pre.rep.1.lv l2 (Nat.lt_succ_self _)).imp (fun w s1 ⟨m1, m2, m3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have y1 : ∀ k, x.Le k NoW (x.still (s' := s1) m1 m2) := fun k => x.le_still m1 m2
  refine wp_ite (fun hw => ?_) fun hw => wp_pure ⟨x.still m1 m2, y1, rfl, fun _ => .inl ?_⟩
  rotate_left
  · rw [l3] at m3
    cases e : so.isNeverZero with
    | true => rfl
    | false => exact absurd (m3.2 e) hw
  have rd : ∀ (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C s1.mem a = some (s.mem a) := fun a h => ((x.still (s' := s1) m1 m2).dm _ _ h).trans (congrArg some (congrFun m1 a))
  refine wp_ev (rd _ (by decide)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q1 => wp_ev (rd _ (by decide)) (wp_ite (fun q2 => ?_) fun _ => wp_throw (G.hE _ _)))
  refine wp_ev (rd _ (by decide)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q3 => wp_ev (rd _ (by decide)) (wp_popS (wp_seqS ?_)))
  have hk1 : k = 1 := nwInj (by omega) (by decide) (h3.symm.trans (Classical.not_not.1 q1))
  have hn1 : nC ≤ 1 := Nat.le_of_not_lt fun c => q3 (by rw [h5]; show nw 1 < _; exact (nw_ltI (by decide) hnC).2 c)
  rw [h6]
  refine wp_while (fun vs s2 => s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ ∃ i, vs = [nw i, nw Ms.length, w] ∧ i ≤ Ms.length ∧ ∀ j (h : j < Ms.length), j < i → Ms[j].member.isSome = true) ?_ ⟨m1, m2, 0, rfl, Nat.zero_le _, fun _ _ q => absurd q (Nat.not_lt_zero _)⟩
  rintro vs s2 ⟨n1, n2, i, rfl, hi', hR⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < Ms.length := fun h => if1.1 z ((nw_ltI (by omega) hl).2 h)
    refine wp_pure (show ∃ y : Kx V G g0 s2, (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧ (large = true → ElG so k nC nest Ms) from ⟨x.still n1 n2, fun _ => x.le_still n1 n2, rfl, fun _ => .inr ⟨hk1, h4.1 q2, hn1, fun M hM' => ?_⟩⟩)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hM'
    exact hR j hj (by omega)
  have hlt : i < Ms.length := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) hl).1 h'))
  have r := hM.2.2.2.2.2 i hlt
  have n1 : s2.dec.mem = s.mem := n1
  refine wp_ev (a := s.mem 292057776472) (by rw [n1]; exact x.dm _ _ (by decide)) ?_
  refine wp_ev (a := posW Ms[i].member) (by rw [n1]; exact r.mb) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨n1, n2, i + 1, ?_, hlt, fun j hj hji => ?_⟩)
  · show [nw i + 1, _, _] = _
    rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl]
  · by_cases c : j = i
    · subst c
      cases e : Ms[j].member with
      | none => rw [e] at q; exact absurd rfl q
      | some t => rfl
    · exact hR j hj (by omega)

/-! ### The recursor of a class -/

/-- The first recursor of the class `t` among those from `r` on. -/
def rfA (cls : List Nat) (n r t : Nat) : Option Nat := ((List.range n).drop r).find? fun i => cls.getD i 0 == t

theorem rfA_end {cls : List Nat} {n t : Nat} : rfA cls n n t = none := by
  unfold rfA; rw [List.drop_eq_nil_of_le (by rw [List.length_range]; exact Nat.le_refl _)]; rfl

theorem rfA_step {cls : List Nat} {n r t : Nat} (h : r < n) : rfA cls n r t = if cls.getD r 0 = t then some r else rfA cls n (r + 1) t := by
  unfold rfA
  rw [List.drop_eq_getElem_cons (by rw [List.length_range]; exact h), List.getElem_range, List.find?_cons]
  by_cases c : cls.getD r 0 = t
  · rw [ite_eq_left c, show (cls.getD r 0 == t) = true from beq_iff_eq.2 c]
  · rw [ite_eq_right c, show (cls.getD r 0 == t) = false from beq_eq_false_iff_ne.2 c]

/-- A recursor's name, one more; 0 for none. -/
def rfW (N : Nat → W) : Option Nat → W
  | none => 0
  | some r => N r + 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_rec_of`.** -/
theorem Kx.recOf (x : Kx V G g0 s) {cls : List Nat} (h1 : x.Wa (s.mem 292057776480) cls.length fun i => nw (cls.getD i 0)) {ncls : Nat} (hn : ncls < 2 ^ 31) (h2 : s.mem 292057776464 = nw ncls) (h3 : s.mem 292057776144 = nw cls.length) (hcl : cls.length ≤ 16384)
    (hlt : ∀ i, i < cls.length → cls.getD i 0 < ncls) {N : Nat → W} (hN : ∀ r, r < cls.length → ld32 C s.mem (rwR r + 0) = some (N r) ∧ (N r).toNat < 2 ^ 31) :
    wp (Nm.l_ind_rec_of C) (fun w s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ w.toNat = x.top ∧ y.Wa w ncls fun t => rfW N (rfA cls cls.length 0 t)) X s := by
  have own : ∀ a : W, 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C s.mem a = some (s.mem a) := fun a h => x.dm _ _ h
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have x8 := x.t8
  have hh := h1.bf.2.2
  dsimp only [Nm.l_ind_rec_of, Nm.s_ind_rec_of]
  refine wp_ev (a := nw ncls) ((own _ (by decide)).trans (congrArg some h2)) (wp_ev (own _ (by decide)) (wp_retS ?_))
  refine wp_call ((x.dec.room1 (n := ncls) (by omega)).imp (fun w s1 ⟨y, y1', a1, a2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1' (Nat.le_refl _)
  have a1 : w.toNat = x.top := a1
  clear y1'
  refine wp_ev (a := nw cls.length) ((y.dm _ _ (by decide)).trans (congrArg some ((xy.ps _ (by unfold Pst; decide) id).trans h3))) (wp_popS (wp_seqS ?_))
  obtain ⟨f0, hf0⟩ := Kx.Wa.none (x := y) (p := w) (n := ncls) ⟨a2.1, a2.2.1, by have := a2.2.2; omega⟩
  -- a step into the new array
  have put : ∀ {s2 : St σ} (z : Kx V G g0 s2) {f g : Nat → W} {j : Nat} {v : W}, x.Le x.top NoW z → z.Wa w ncls f → j < ncls → v.toNat < 2 ^ 32 → (∀ t, t < ncls → (if t = j then v else f t) = g t) →
      ∃ m', ConPanqueque.Lift.st32 C s2.dec.mem (ad4 w j) v = some m' ∧ ∃ u : Kx V G g0 (⟨m', s2.dec.clock, s2.dec.ffi⟩ : St σ), x.Le x.top NoW u ∧ u.Wa w ncls g := fun {s2} z {f g j v} z1 z2 hj hv hg => by
    obtain ⟨m', u1, -, u, u2, u3, u4⟩ := Kx.Wa.put (x := z.dec) ((z.le_dec (k := z.top) (Z := NoW)).wa z2 (Nat.le_refl _)) hj hv
    exact ⟨m', u1, u, z1.trans ((z.le_dec (k := x.top)).trans ((u2 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _)) (Nat.le_refl _), u4.bf, fun t ht => (u4.2 t ht).trans (congrArg some (hg t ht))⟩
  refine wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (i : Nat), vs = [nw cls.length, nw i, w, s.mem 292057776480, nw ncls] ∧ i ≤ ncls ∧ x.Le x.top NoW z ∧ z.Wa w ncls fun t => if t < i then 0 else f0 t) ?_
    ⟨y, 0, rfl, Nat.zero_le _, xy, hf0.bf, fun t ht => (hf0.2 t ht).trans (by rw [ite_eq_right (Nat.not_lt_zero _)])⟩
  rintro vs s2 ⟨z, i, rfl, hi, z1, z2⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  rotate_left
  · have hlt : i < ncls := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    obtain ⟨m', u1, u, u2, u3⟩ := put z (g := fun t => if t < i + 1 then 0 else f0 t) (v := 0) z1 z2 hlt (by decide) fun t _ => by
      by_cases c : t = i
      · rw [ite_eq_left c, ite_eq_left (by omega)]
      · by_cases d : t < i
        · rw [ite_eq_right c, ite_eq_left d, ite_eq_left (by omega)]
        · rw [ite_eq_right c, ite_eq_right d, ite_eq_right (by omega)]
    exact wp_upd (by exact u1) (wp_pure ⟨u, i + 1, by show [_, nw i + 1, _, _, _] = _; rw [e1], hlt, u2, u3⟩)
  have hge : ¬ i < ncls := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
  refine wp_seqS (wp_while (fun vs s2 => ∃ (z : Kx V G g0 s2) (r : Nat), vs = [nw r, nw i, w, s.mem 292057776480, nw ncls] ∧ r ≤ cls.length ∧ x.Le x.top NoW z ∧ z.Wa w ncls fun t => rfW N (rfA cls cls.length r t)) ?_
    ⟨z, cls.length, rfl, Nat.le_refl _, z1, z2.bf, fun t ht => (z2.2 t ht).trans (by rw [ite_eq_left (by omega), rfA_end]; rfl)⟩)
  rintro vs s2 ⟨z, r, rfl, hr, z1, z2⟩
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have q : nw r = 0 := q
    obtain rfl := (nwZ (by omega)).1 q
    exact wp_pure ⟨z, z1, a1, z2⟩
  have hr0 : r ≠ 0 := fun h => q (by rw [h]; rfl)
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have er : nw (r + 1) - 1 = nw r := nw_subI (i := r + 1) (j := 1) (by omega) (by omega)
  have zd := z1.trans (z.le_dec (k := z.top)) z1.top
  have hrl : r < cls.length := by omega
  obtain ⟨n1, n2⟩ := hN r hrl
  have en : ld32 C s2.dec.mem (rwR r + 0) = some (N r) := by
    have e : (rwR r + 0).toNat = 292059873280 + 64 * r + 0 := rw_at (T := 292059873280) (i := r) (o := 0) (by decide) (by omega) (by decide)
    exact (zd.half (by omega) (by omega) fun _ q => q.elim).trans n1
  have ec := (zd.wa h1 (Nat.le_refl _)).2 r hrl
  show wp (PM.ev (fun s3 => ld32 C s3.mem (s.mem 292057776480 + (nw (r + 1) - 1) <<< (2 : Nat))) _) _ _ _
  rw [er]
  refine wp_ev (a := nw (cls.getD r 0)) (by exact ec) ?_
  show wp (PM.ev (fun s3 => ld32 C s3.mem (292059873280 + (nw (r + 1) - 1) <<< (6 : Nat) + 0)) _) _ _ _
  rw [er]
  refine wp_ev (a := N r) (by exact en) ?_
  obtain ⟨m', u1, u, u2, u3⟩ := put z (g := fun t => rfW N (rfA cls cls.length r t)) (v := N r + 1) z1 z2 (hlt r hrl) (by rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega) fun t _ => by
    show _ = rfW N (rfA cls cls.length r t)
    rw [rfA_step hrl]
    by_cases c : cls.getD r 0 = t
    · rw [ite_eq_left c.symm, ite_eq_left c]; rfl
    · rw [ite_eq_right fun q => c q.symm, ite_eq_right c]
  exact wp_upd (by exact u1) (wp_pure ⟨u, r, by show [nw (r + 1) - 1, _, _, _, _] = _; rw [er], by omega, u2, u3⟩)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.elimGuard
#print axioms ConPanqueque.Lift.Front.Kx.recOf
