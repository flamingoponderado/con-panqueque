import ConPanqueque.Lift.Trial.BkKb

/-!
# Trial: the names of the recursors of a block

**`Kx.pinsOwn`** (`ind_pins_own`), **`Kx.pinsAux`** (`ind_pins_aux`), **`Kx.pinsDup`** (`ind_pins_dup`): what these three loops establish for `pins_of`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- How many of the first `i` recursors are not a member's own. -/
def cntA (T : Nat → Nat) (nt i : Nat) : Nat := ((List.range i).filter fun r => ! decide (T r < nt)).length

theorem cntA_succ (T : Nat → Nat) (nt i : Nat) : cntA T nt (i + 1) = cntA T nt i + if T i < nt then 0 else 1 := by
  unfold cntA
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : T i < nt
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]; simp [h]

theorem cntA_le (T : Nat → Nat) (nt i : Nat) : cntA T nt i ≤ i := by
  have := List.length_filter_le (fun r => ! decide (T r < nt)) (List.range i)
  rwa [List.length_range] at this

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- A place of a buffer has some value. -/
theorem Kx.Buf.val {x : Kx V G g0 s} {p : W} {n : Nat} (h : x.Buf p n) {j : Nat} (hj : j < n) : ∃ v, ld32 C s.mem (ad4 p j) = some v := by
  obtain ⟨-, a2, a3, a4, a5⟩ := ar_at h.1 h.2.1 h.2.2 x.th x.t8 hj
  have := x.th
  unfold Arn at a3
  exact ⟨_, by rw [ld32_eq C s.mem a2, ite_eq_left (G.hA _ a5 (by omega) (by omega))]⟩

/-- **The names and the targets of the recursors.** -/
def Kx.RcN (_ : Kx V G g0 s) (N : Nat → W) (T : Nat → Nat) (n : Nat) : Prop := ∀ r, r < n → ld32 C s.mem (rwR r + 0) = some (N r) ∧ ld32 C s.mem (rwR r + 52) = some (nw (T r))

theorem Kx.RcN.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {N : Nat → W} {T : Nat → Nat} {n : Nat} (h : x.RcN N T n) (hn : n ≤ 16384) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hZ : ∀ q, Z q → ¬ (292059873280 ≤ q.toNat ∧ q.toNat < 292060921856)) : y.RcN N T n := fun r hr => by
  obtain ⟨h1, h2⟩ := h r hr
  have a : ∀ o : W, o.toNat < 64 → o.toNat % 4 = 0 → ld32 C s'.mem (rwR r + o) = ld32 C s.mem (rwR r + o) := fun o o1 o2 => by
    have e : (rwR r + o).toNat = 292059873280 + 64 * r + o.toNat := rw_at (T := 292059873280) (i := r) (by decide) (by omega) o1
    have a8 := align8_toNat (rwR r + o)
    exact ld32_congr (by omega) (hl.ps _ (by unfold Pst; omega) fun z => hZ _ z (by omega))
  exact ⟨(a 0 (by decide) (by decide)).trans h1, (a 52 (by decide) (by decide)).trans h2⟩

theorem ImW.nrc {q : W} (h : ImW q) : ¬ (292059873280 ≤ q.toNat ∧ q.toNat < 292060921856) := fun z => by have := ownIm h; omega

set_option maxHeartbeats 2000000 in
/-- **`ind_zeros`**: a new array. -/
theorem Kx.zeros (x : Kx V G g0 s) {n : Nat} (hn : n < 2 ^ 31) : wp (Nm.l_ind_zeros C (nw n)) (fun p s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ y.Buf p (n + 1) ∧ p.toNat = x.top) X s := by
  dsimp only [Nm.l_ind_zeros, Nm.s_ind_zeros]
  refine wp_retS (wp_call ((x.dec.room1 (n := n) (by omega)).imp (fun p s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q))
  have y2 : p.toNat = x.top := y2
  have x8 := x.t8
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  refine wp_popS (wp_seqS (wp_while (fun vs s2 => ∃ i, i ≤ n + 1 ∧ vs = [nw i, p, nw n] ∧ ∃ z : Kx V G g0 s2, x.Le x.top NoW z ∧ z.Buf p (n + 1)) ?_ ⟨0, Nat.zero_le _, rfl, y, xy, y3⟩))
  rintro _ s2 ⟨i, hi, rfl, z, z1, z2⟩
  refine ⟨if i ≤ n then 1 else 0, by
    show some (if nw i ≤ nw n then (1 : W) else 0) = _
    have : (nw i ≤ nw n) = (i ≤ n) := by rw [BitVec.le_def, nw_toNat (by omega), nw_toNat (by omega)]
    simp only [this], fun _ => wp_pure ⟨z, z1, z2, y2⟩, fun q => ?_⟩
  have hin : i ≤ n := Decidable.byContradiction fun c => q (ite_eq_right c)
  obtain ⟨m', e1, -, -, u, u1, u2⟩ := z.dec.wst (p := p) (n := n + 1) z2 (j := i) (by omega) (v := 0) (by decide)
  refine wp_upd (by exact e1) (wp_pure ⟨i + 1, by omega, ?_, u, (z1.trans (z.le_dec (k := x.top)) (Nat.le_refl _)).trans ((u1 NoW).mono (k' := x.top) (by omega) fun _ q => q) ?_, z2.1, z2.2.1, by rw [u2]; exact z2.2.2⟩)
  · show [nw i + 1, _, _] = _
    rw [show nw i + 1 = nw (i + 1) by rw [← nwA]; rfl]
  · exact Nat.le_refl _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_pins_own`.** -/
theorem Kx.pinsOwn (x : Kx V G g0 s) (hN : x.Nt) {names : List Name} (hM : x.Mem names) {nr nt : Nat} (hr : nr ≤ 16384) (hnt : nt ≤ 16384) (hnl : names.length = nt) (c1 : s.mem 292057776128 = nw nt) (c2 : s.mem 292057776144 = nw nr)
    {N : Nat → W} {T : Nat → Nat} (hR : x.RcN N T nr) (hT : ∀ r, r < nr → T r < 2 ^ 32) {nms : Nat → Name} (hX : ∀ r, r < nr → x.NmX (N r) (nms r)) :
    wp (Nm.l_ind_pins_own C) (fun w s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ w = nw (cntA T nt nr) ∧ nr = nt + cntA T nt nr ∧ ∀ r, r < nr → T r < nt → ∃ m ∈ names, nms r = .str m "rec") X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_pins_own, Nm.s_ind_pins_own]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some c1)) (wp_ev ((x.dm _ _ (by decide)).trans (congrArg some c2)) (wp_retS ?_))
  refine wp_call ((x.dec.zeros (n := nt) (by omega)).imp (fun p s1 ⟨y, y1, y2, pt⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  clear y1
  have pt : p.toNat = x.top := pt
  have x8 := x.t8
  refine wp_count (a := 0) (b := 3) (n := nr) (by omega) (fun i vs s5 => i ≤ nr ∧ vs = [nw i, nw (cntA T nt i), p, nw nr, nw nt] ∧ ∃ z : Kx V G g0 s5, x.Le x.top NoW z ∧ z.Buf p (nt + 1) ∧ ∀ r, r < i → T r < nt → ∃ m ∈ names, nms r = .str m "rec")
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, y, xy, y2, fun r h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, z, z1, -, z3⟩
    have hc := cntA_le T nt nr
    show wp (ite (nw nr - nw (cntA T nt nr) ≠ nw nt) _ _) _ _ _
    rw [nwS hc]
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨z, z1, rfl, ?_, z3⟩
    have := nw_inj (by omega) (by omega) (Classical.not_not.1 q)
    omega
  rintro i vs s5 hi ⟨-, rfl, z, z1, z2, z3⟩
  have zd := z1.trans (z.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  obtain ⟨n0, n52⟩ := (hR.keep hr zd fun _ q => q.elim) i hi
  refine wp_ev (by exact n52) (wp_seqS ?_)
  show wp (ite (nw (T i) < nw nt) _ _) _ _ _
  refine wp_ite (fun c => ?_) fun c => ?_
  rotate_left
  · have hc : ¬ T i < nt := fun h => c ((nw_ltI (by have := hT i hi; omega) (by omega)).2 h)
    refine wp_pure (wp_pure ⟨hi, ?_, z.dec, zd, z2, fun r h ht => ?_⟩)
    · show [nw i + 1, nw (cntA T nt i) + 1, _, _, _] = _
      rw [e1, e1, cntA_succ, ite_eq_right hc]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact z3 r h ht
      · exact absurd ht hc
  have hc : T i < nt := (nw_ltI (by have := hT i hi; omega) (by omega)).1 c
  have cx := hX i hi
  refine wp_ev (by exact n0) (wp_popS ?_)
  refine z.dec.callR (z.dec.dec.nameIs ((zd.trans (z.dec.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)).nt hN) ((zd.trans (z.dec.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)).nmX cx)) fun w1 s6 u u1 u2 _ hw1 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun w10 => wp_popS ?_
  obtain ⟨m, hm⟩ := hw1 w10
  have xu := zd.trans (u1 x.top NoW) (Nat.le_refl _)
  have xud := xu.trans (u.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine u.callR (u.dec.namePre (xud.nt hN) (xud.nmX cx)) fun w2 s7 v v1 v2 _ hw2 => wp_popS (wp_seqS ?_)
  have hw2 := hw2 m _ hm
  have xv := xu.trans (v1 x.top NoW) (Nat.le_refl _)
  have xvd := xv.trans (v.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine v.callR (v.dec.mem (xvd.mem hM noImW) ((v.le_dec (k := 0) (Z := NoW)).nm ((v1 0 NoW).nm ((u.le_dec (k := 0) (Z := NoW)).nm hw2)))) fun w3 s8 o o1 o2 _ hw3 => wp_pure ?_
  have xo := xv.trans (o1 x.top NoW) (Nat.le_refl _)
  show wp (ite (w3 = 0) _ _) _ _ _
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w30 => ?_
  subst hw3
  obtain ⟨k, k1, k2⟩ := posW_some w30
  obtain ⟨k3, k4, -⟩ := List.findIdx?_eq_some_iff_getElem.1 k1
  have oB : o.Buf p (nt + 1) := ⟨z2.1, z2.2.1, by have := z2.2.2; have := (u1 0 NoW).top; have := (v1 0 NoW).top; have := (o1 0 NoW).top; have h : z.dec.top = z.top := rfl; omega⟩
  obtain ⟨val, hv⟩ := oB.val (j := k) (by omega)
  have ea : p + (posW (names.findIdx? (· == m)) - 1) <<< (2 : Nat) = ad4 p k := by rw [k2, show nw (k + 1) - 1 = nw k from nwS (a := k + 1) (b := 1) (by omega)]; rfl
  refine wp_ev (a := val) (by show ld32 C s8.mem (p + (posW (names.findIdx? (· == m)) - 1) <<< (2 : Nat)) = _; rw [ea]; exact hv) (wp_ite (fun _ => ?_) fun _ => wp_throw (G.hE _ _))
  obtain ⟨m', g1, -, -, r, r1, r2⟩ := o.wst oB (j := k) (by omega) (v := 1) (by decide)
  refine wp_upd (by show ConPanqueque.Lift.st32 C s8.mem (p + (posW (names.findIdx? (· == m)) - 1) <<< (2 : Nat)) 1 = _; rw [ea]; exact g1) (wp_pure ?_)
  dsimp only [popQ, seqQ, List.tail]
  refine wp_pure ⟨hi, ?_, r, xo.trans ((r1 NoW).mono (k' := x.top) (by omega) fun _ q => q) (Nat.le_refl _), ⟨oB.1, oB.2.1, by rw [r2]; exact oB.2.2⟩, fun r' h ht => ?_⟩
  · show [nw i + 1, _, _, _, _] = _
    rw [e1, cntA_succ, ite_eq_left hc]; rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact z3 r' h ht
    · refine ⟨m, ?_, hm⟩
      have := beq_iff_eq.1 k4
      exact this ▸ List.getElem_mem k3

set_option maxHeartbeats 4000000 in
/-- **`ind_aux_no`**: the number of an auxiliary recursor. -/
theorem Kx.auxNo (x : Kx V G g0 s) (hN : x.Nt) {c t0 : W} {n N0 : Name} (hc : x.NmX c n) (h0 : ld32 C s.mem (rwT 0 + 0) = some t0) (h1 : x.Nm t0 N0) {na : Nat} (ha : na < 2 ^ 31) :
    wp (Nm.l_ind_aux_no C c (nw na)) (x.Rd fun w => w ≠ 0 → ∃ j, j < na ∧ w = nw (j + 1) ∧ n = .str N0 s!"rec_{j + 1}") X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_aux_no, Nm.s_ind_aux_no]
  have l0 := fun k => x.le_dec (k := k) (Z := NoW)
  refine wp_retS (wp_call ((x.dec.namePre ((l0 0).nt hN) ((l0 0).nmX hc)).imp (fun w s1 ⟨hw, ym, yf⟩ => ?_) fun _ _ _ q => wp_throw q))
  have ym : s1.mem = s.mem := ym
  have yf : s1.ffi = s.ffi := yf
  refine wp_ev (a := t0) (by show ld32 C s1.mem (rwT 0 + 0) = _; rw [ym]; exact h0) (wp_ite (fun _ => wp_pure ⟨fun q => absurd rfl q, ym, yf⟩) fun q => ?_)
  have hw' : w = t0 := Classical.not_not.1 q
  subst hw'
  refine wp_popS (wp_seqS (wp_while (fun vs s2 => ∃ j, j ≤ na ∧ vs = [nw (j + 1), w, c, nw na] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) ?_ ⟨0, Nat.zero_le _, rfl, ym, yf⟩))
  rintro _ s2 ⟨j, hj, rfl, m1, m2⟩
  refine ⟨if j + 1 ≤ na then 1 else 0, by
    show some (if nw (j + 1) ≤ nw na then (1 : W) else 0) = _
    have : (nw (j + 1) ≤ nw na) = (j + 1 ≤ na) := by rw [BitVec.le_def, nw_toNat (by omega), nw_toNat (by omega)]
    simp only [this], fun _ => wp_pure ⟨fun q => absurd rfl q, m1, m2⟩, fun q => ?_⟩
  have hjn : j + 1 ≤ na := Decidable.byContradiction fun c => q (ite_eq_right c)
  obtain ⟨z, lz⟩ : ∃ z : Kx V G g0 s2.dec, x.Le 0 NoW z := ⟨x.still (s' := s2.dec) m1 m2, x.le_still (s' := s2.dec) m1 m2⟩
  have lzd := lz.trans (z.le_dec (k := 0) (Z := NoW)) (Nat.le_refl _)
  refine wp_call ((z.dec.nameRec (lzd.nt hN) (lzd.nmX hc) (k := j + 1) (by omega)).imp (fun r s3 ⟨r1, r2, r3⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_ite (fun _ => wp_pure ⟨j + 1, hjn, ?_, r2.trans m1, r3.trans m2⟩) fun r0 => wp_pure ⟨fun _ => ⟨j, hjn, rfl, ?_⟩, r2.trans m1, r3.trans m2⟩
  · show [nw (j + 1) + 1, _, _, _] = _
    rw [e1]
  · obtain ⟨T, rfl⟩ := r1 r0
    rw [((l0 0).nm h1).uniq (hw T _ rfl)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_pins_aux`.** -/
theorem Kx.pinsAux (x : Kx V G g0 s) (hN : x.Nt) {nr nt na : Nat} (hr : nr ≤ 16384) (hnt : nt ≤ 16384) (hna : na ≤ nr) (c1 : s.mem 292057776128 = nw nt) (c2 : s.mem 292057776144 = nw nr) {t0 : W} {N0 : Name} (h0 : ld32 C s.mem (rwT 0 + 0) = some t0) (h1 : x.Nm t0 N0)
    {N : Nat → W} {T : Nat → Nat} (hR : x.RcN N T nr) (hT : ∀ r, r < nr → T r < 2 ^ 32) {nms : Nat → Name} (hX : ∀ r, r < nr → x.NmX (N r) (nms r)) :
    wp (Nm.l_ind_pins_aux C (nw na)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ ∀ r, r < nr → ¬ T r < nt → ∃ j, j < na ∧ nms r = .str N0 s!"rec_{j + 1}") X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_pins_aux, Nm.s_ind_pins_aux]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some c1)) (wp_ev ((x.dm _ _ (by decide)).trans (congrArg some c2)) (wp_retS ?_))
  refine wp_call ((x.dec.zeros (n := na) (by omega)).imp (fun p s1 ⟨y, y1, y2, pt⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  clear y1
  have pt : p.toNat = x.top := pt
  have x8 := x.t8
  refine wp_count (a := 0) (b := 2) (n := nr) (by omega) (fun i vs s5 => i ≤ nr ∧ vs = [nw i, p, nw nr, nw nt, nw na] ∧ ∃ z : Kx V G g0 s5, x.Le x.top NoW z ∧ z.Buf p (na + 1) ∧ ∀ r, r < i → ¬ T r < nt → ∃ j, j < na ∧ nms r = .str N0 s!"rec_{j + 1}")
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, y, xy, y2, fun r h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, z, z1, -, z3⟩
    exact wp_pure ⟨z, z1, z3⟩
  rintro i vs s5 hi ⟨-, rfl, z, z1, z2, z3⟩
  have zd := z1.trans (z.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  obtain ⟨n0, n52⟩ := (hR.keep hr zd fun _ q => q.elim) i hi
  refine wp_ev (by exact n52) (wp_seqS ?_)
  show wp (ite (nw nt ≤ nw (T i)) _ _) _ _ _
  refine wp_ite (fun c => ?_) fun c => ?_
  rotate_left
  · have hc : T i < nt := Classical.byContradiction fun h => c ((nw_leI (by omega) (by have := hT i hi; omega)).2 (by omega))
    refine wp_pure (wp_pure ⟨hi, ?_, z.dec, zd, z2, fun r h ht => ?_⟩)
    · show [nw i + 1, _, _, _, _] = _
      rw [e1]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact z3 r h ht
      · exact absurd hc ht
  have cx := hX i hi
  have zdd := zd.trans (z.dec.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine wp_ev (by exact n0) ?_
  refine z.dec.callR (z.dec.dec.auxNo (zdd.nt hN) (zdd.nmX cx) (t0 := t0) (N0 := N0) ((zdd.half (by decide) (by decide) fun _ q => q.elim).trans h0) (zdd.nm h1) (na := na) (by omega)) fun w1 s6 o o1 o2 _ hw1 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun w10 => ?_
  obtain ⟨j, hj, rfl, hm⟩ := hw1 w10
  have xo := zd.trans (o1 x.top NoW) (Nat.le_refl _)
  have oB : o.Buf p (na + 1) := ⟨z2.1, z2.2.1, by have := z2.2.2; have := (o1 0 NoW).top; have h : z.dec.top = z.top := rfl; omega⟩
  obtain ⟨val, hv⟩ := oB.val (j := j + 1) (by omega)
  refine wp_ev (a := val) (by exact hv) (wp_ite (fun _ => ?_) fun _ => wp_throw (G.hE _ _))
  obtain ⟨m', g1, -, -, r, r1, r2⟩ := o.wst oB (j := j + 1) (by omega) (v := 1) (by decide)
  refine wp_upd (by exact g1) (wp_pure ?_)
  refine wp_pure ⟨hi, ?_, r, xo.trans ((r1 NoW).mono (k' := x.top) (by omega) fun _ q => q) (Nat.le_refl _), ⟨oB.1, oB.2.1, by rw [r2]; exact oB.2.2⟩, fun r' h ht => ?_⟩
  · show [nw i + 1, _, _, _, _] = _
    rw [e1]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact z3 r' h ht
    · exact ⟨j, hj, hm⟩

theorem findIdx_snoc (q : Nat → Bool) (i : Nat) : (List.range (i + 1)).findIdx? q = ((List.range i).findIdx? q).or (if q i then some i else none) := by
  rw [List.range_succ, List.findIdx?_append, List.length_range]
  congr 1
  rw [List.findIdx?_cons]
  by_cases h : q i = true
  · rw [ite_eq_left h, ite_eq_left h]; simp
  · rw [ite_eq_right h, ite_eq_right h]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_pins_dup`**: the names are distinct; the tag 7 has their places. -/
theorem Kx.pinsDup (x : Kx V G g0 s) {F : Name → Nat → W} (him : x.Im F) (h0 : ∀ n, F n 7 = 0) {nr : Nat} (hr : nr ≤ 16384) (c2 : s.mem 292057776144 = nw nr) {N : Nat → W} {T : Nat → Nat} (hR : x.RcN N T nr) {nms : Nat → Name} (hX : ∀ r, r < nr → x.Nm (N r) (nms r)) :
    wp (Nm.l_ind_pins_dup C) (fun _ s' => ∃ (y : Kx V G g0 s') (F' : Name → Nat → W), x.Le x.top ImW y ∧ y.Im F' ∧ (∀ n t, t ≠ 7 → F' n t = F n t) ∧ (∀ n, F' n 7 = posW ((List.range nr).findIdx? fun r => nms r == n)) ∧ ((List.range nr).map nms).Nodup) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_pins_dup, Nm.s_ind_pins_dup]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some c2)) (wp_retS (wp_seqS ?_))
  refine wp_count (a := 0) (b := 1) (n := nr) (by omega) (fun i vs s5 => i ≤ nr ∧ vs = [nw i, nw nr] ∧ ∃ (z : Kx V G g0 s5) (F' : Name → Nat → W), x.Le x.top ImW z ∧ z.Im F' ∧ (∀ n t, t ≠ 7 → F' n t = F n t) ∧ (∀ n, F' n 7 = posW ((List.range i).findIdx? fun r => nms r == n)) ∧ ((List.range i).map nms).Nodup)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, F, .refl _, him, fun _ _ _ => rfl, h0, List.nodup_nil⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, z, F', z1, z2⟩
    exact wp_pure ⟨z, F', z1, z2⟩
  rintro i vs s5 hi ⟨-, rfl, z, F', z1, z2, z3, z4, z5⟩
  have zd := z1.trans (z.le_dec (k := x.top) (Z := ImW)) (Nat.le_refl _)
  obtain ⟨n0, -⟩ := (hR.keep hr zd fun _ q => q.nrc) i hi
  have l0 := z.le_dec (k := 0) (Z := NoW)
  refine wp_ev (by exact n0) (wp_popS ?_)
  refine z.dec.callR (z.dec.dec.tget ((z.dec.le_dec (k := 0) (Z := NoW)).im (l0.im z2 noImW) noImW) ((z.dec.le_dec (k := 0) (Z := NoW)).nm (zd.nm (hX i hi))) (t := 7) (by decide) (by decide)) fun w s6 u u1 u2 _ hw => wp_ite (fun w0 => ?_) fun _ => wp_throw (G.hE _ _)
  subst w0
  have none' : (List.range i).findIdx? (fun r => nms r == nms i) = none := posW_none (fun j hj => by
    have := (List.findIdx?_eq_some_iff_getElem.1 hj).1; rw [List.length_range] at this; omega) ((z4 _).symm.trans hw.symm)
  have xu := zd.trans (u1 x.top ImW) (Nat.le_refl _)
  have lu := u.le_dec (k := 0) (Z := NoW)
  refine wp_popS (wp_seqS (wp_call ?_))
  show wp (Nm.l_ind_tput C (N i) (nw 7) (nw i + 1)) _ _ _
  rw [e1]
  refine ((u.dec.tput (F := F') (lu.im ((u1 0 NoW).im (l0.im z2 noImW) noImW) noImW) (lu.nm (xu.nm (hX i hi))) (t := 7) (by decide) (by decide) (v := nw (i + 1)) (by rw [nw_toNat (by omega)]; omega)).imp (fun _ s7 ⟨o, o1, o2, o3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
  have xo := (xu.trans (u.le_dec (k := x.top) (Z := ImW)) (Nat.le_refl _)).trans (o1 x.top) (Nat.le_refl _)
  refine ⟨hi, ?_, o, _, xo, o3, fun n t ht => ?_, fun n => ?_, ?_⟩
  · show [nw i + 1, _] = _
    rw [e1]
  · unfold imSet; rw [ite_eq_right fun q => ht q.2]; exact z3 n t ht
  · rw [findIdx_snoc]
    unfold imSet
    by_cases c : n = nms i
    · subst c; rw [ite_eq_left ⟨rfl, rfl⟩, none', ite_eq_left (beq_self_eq_true _)]; rfl
    · rw [ite_eq_right fun q => c q.1, z4, ite_eq_right fun q => c (beq_iff_eq.1 q).symm, Option.or_none]
  · rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨z5, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨r, r1, rfl⟩ := List.mem_map.1 ha
    rw [List.map_singleton, List.mem_singleton] at hb
    exact absurd (beq_iff_eq.2 (e.trans hb)) (by simpa using List.findIdx?_eq_none_iff.1 none' r r1)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.pinsOwn
#print axioms ConPanqueque.Lift.Front.Kx.pinsAux
#print axioms ConPanqueque.Lift.Front.Kx.pinsDup
