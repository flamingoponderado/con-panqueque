import ConPanqueque.Lift.Trial.BkMt
import ConPanqueque.Lift.Trial.IbP1

/-!
# Trial: a block in the last phase, up to its check

**`ind_decl3_wp`**: `ind_decl` in the last phase checks the record's counts, empties the arena, lists the names of the block's constants, and calls `ind_init` and `ind_check`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms absN QP2)
open ConPanqueque.Lift.Txt (wp_for VdOk VdK IbK IbI RdB IdW)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The words of the names' array. -/
def NaZ (q : W) : Prop := 294071042048 ≤ q.toNat ∧ q.toNat < 294075236352

set_option maxHeartbeats 1000000 in
/-- **One table's names are appended.** -/
theorem fillN (hA : DomAll C) {s : St σ} {T : W} {n j0 k : Nat} {r : List W} {g : Nat → W} (hr : r.getD k 0 = nw n) (hn : j0 + n ≤ 2 ^ 20) (hT : T.toNat % 4 = 0 ∧ T.toNat + 64 * n < 294071042048)
    (hg : ∀ i, i < n → ld32 C s.mem (T + nw i <<< (6 : Nat) + 0) = some (g (j0 + i)) ∧ (g (j0 + i)).toNat < 2 ^ 32) (h0 : ∀ j, j < j0 → ld32 C s.mem (ad4 nmsP j) = some (g j)) :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD (k + 3) 0 then 1 else 0))
      (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (T + x.getD 1 0 <<< (6 : Nat) + 0)) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 0 0 <<< (2 : Nat)) v) (PM.pure (SR.norm ((x.set 0 (x.getD 0 0 + 1)).set 1 (x.getD 1 0 + 1)))))
      (nw j0 :: 0 :: nmsP :: r)) (fun q s' => q = .norm (nw (j0 + n) :: nw n :: nmsP :: r) ∧ s'.ffi = s.ffi ∧ (∀ q, ¬ NaZ q → s'.mem q = s.mem q) ∧ ∀ j, j < j0 + n → ld32 C s'.mem (ad4 nmsP j) = some (g j)) X s := by
  refine wp_for (fun i vs s1 => vs = nw (j0 + i) :: nw i :: nmsP :: r ∧ s1.ffi = s.ffi ∧ (∀ q, ¬ NaZ q → s1.mem q = s.mem q) ∧ ∀ j, j < j0 + i → ld32 C s1.mem (ad4 nmsP j) = some (g j)) n (by omega) ?_ ?_ ?_ ⟨rfl, rfl, fun _ _ => rfl, h0⟩
  · rintro i vs s1 ⟨rfl, -⟩
    show some (if nw i < r.getD k 0 then 1 else 0) = _
    rw [hr]
  · rintro i vs s1 hi ⟨rfl, f1, o1, h1⟩
    have eT : (T + nw i <<< (6 : Nat) + 0).toNat = T.toNat + 64 * i := by
      rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x, nw_shl, BitVec.toNat_add, nw64' (by omega)]; omega
    have a8 := align8_toNat (T + nw i <<< (6 : Nat) + 0)
    obtain ⟨g1, g2⟩ := hg i hi
    have en := nmsP_nat (j := j0 + i) (by omega)
    have b8 := align8_toNat (ad4 nmsP (j0 + i))
    have hv : ld32 C s1.mem (T + nw i <<< (6 : Nat) + 0) = some (g (j0 + i)) := (Memo.ld32_congr (by omega) (o1 _ (by unfold NaZ; omega))).trans g1
    refine wp_ev (a := g (j0 + i)) hv ?_
    obtain ⟨m', v1, v2, v3, v4⟩ := st32_frame (C := C) (m := s1.mem) (a := ad4 nmsP (j0 + i)) (g (j0 + i)) (by omega) (hA _ (by omega) (by omega) (by omega))
    refine wp_upd (m := m') v1 (wp_pure ⟨?_, f1, fun q hq => (v4 q fun c => hq (by rw [c]; unfold NaZ; omega)).trans (o1 q hq), fun j hj => ?_⟩)
    · show (nw (j0 + i) + 1) :: (nw i + 1) :: nmsP :: r = _
      rw [nwPl1, nwPl1]; rfl
    · by_cases c : j = j0 + i
      · subst c; exact v2.trans (congrArg some (lo32_of g2))
      · have ej := nmsP_nat (j := j) (by omega)
        exact (v3 _ (by omega) (ne_of_toNat (by omega))).trans (h1 j (by omega))
  · rintro vs s1 ⟨rfl, f1, o1, h1⟩
    exact ⟨rfl, f1, o1, h1⟩

theorem Fd_ind_init (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 105, 110, 105, 116]) [] = Nm.l_ind_init C := by unfold Fd; rw [Nm.F_ind_init hctx]; rfl

theorem Fd_ind_check (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 104, 101, 99, 107]) [a, b] = Nm.l_ind_check C a b := by unfold Fd; rw [Nm.F_ind_check hctx]; rfl

/-- **`xreset`.** -/
theorem xresetW {s : St σ} {m' : W → W} {Q : W → St σ → Prop} (h : ConPanqueque.Lift.st64 C s.mem 68719478272 283467841536 = some m') (hQ : Q 0 ⟨m', s.clock, s.ffi⟩) : wp (Nm.l_xreset C) Q X s := by
  dsimp only [Nm.l_xreset, Nm.s_xreset]
  exact wp_upd h (wp_pure hQ)

/-- `j` is the place of a constant's name in the array: the name word of its row in memory `m`. -/
noncomputable def nmO (C : Ctx) (m : W → W) (nt nc j : Nat) : W := (ld32 C m (if j < nt then rwT j + 0 else if j < nt + nc then rwC (j - nt) + 0 else rwR (j - nt - nc) + 0)).getD 0

/-- **`ind_decl`'s state when `ind_init` is called.** -/
structure NaS (C : Ctx) (x t : St σ) (nt nc nr : Nat) : Prop where
  ffi : t.ffi = x.ffi
  out : ∀ q, ¬ NaZ q → q ≠ 68719478272 → t.mem q = x.mem q
  top : t.mem 68719478272 = 283467841536
  nms : ∀ j, j < nt + nc + nr → ld32 C t.mem (ad4 nmsP j) = some (nmO C x.mem nt nc j)

variable {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop} {D : RdB} {s0 : St σ}
  {pi : Nat → Nat} {so : Nat → Option Nat} {rn : Nat → Option W}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_decl` in the last phase.** -/
theorem ind_decl3_wp (hctx : CtxOK C Nm.prog Nm.exns) (K : IbK C X F p n z s Ex J Pw) (V : VdK C X F s Ex pi so rn) (h : IbI C F s Ex J D s0) (_hr : D.rc = D.nrl) (ph : s0.mem 68719478344 = 3) {Q : W → St σ → Prop}
    (hQ : ∀ npd s1 kss x t, VdOk C s Ex D pi so rn npd s0.dec s1 kss x → NaS C x t D.tys.length D.cts.length D.rcs.length →
      wp (Nm.l_ind_init C) (fun _ t1 => ∀ v m', ld64 C t1.mem 68719483168 = some v → ConPanqueque.Lift.st64 C t1.mem 68719483168 (v + 1) = some m' →
        wp (Nm.l_ind_check C nmsP (nw (D.tys.length + D.cts.length + D.rcs.length))) (fun _ t2 => ∀ m2 c, ConPanqueque.Lift.st64 C t2.mem 68719478272 283467841536 = some m2 → Q 0 ⟨m2, c, t2.ffi⟩) X (⟨m', t1.clock, t1.ffi⟩ : St σ).dec) X t.dec) :
    wp (Nm.l_ind_decl C) Q X s0 := by
  have hA := K.rc.A
  have l1 := h.ntl; have l2 := h.ncl; have l3 := h.nrl
  dsimp only [Nm.l_ind_decl, Nm.s_ind_decl]
  refine wp_retS (wp_seqS (wp_call ((Txt.ind_validate_wp K V (h.same K (s2 := s0.dec) rfl rfl) fun npd s1 kss x hv => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)))
  have vs := hv.vi.vs
  have ox : ∀ q : W, ¬ IdW q → x.mem q = s0.mem q := fun q hq => vs.out q fun c => hq c.id
  have ce : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776168 → x.mem q = s0.mem q := fun q q1 q2 => vs.out q fun c => by
    rcases c with c | c | c | c
    · rw [c] at q2; exact absurd q2 (by decide)
    · rw [c] at q2; exact absurd q2 (by decide)
    · omega
    · omega
  refine wp_pure ?_
  show wp _ _ _ _
  refine wp_ev (glb hA x.mem 292057776128 (by decide) (by decide) (by decide)) (wp_ev (glb hA x.mem 292057776136 (by decide) (by decide) (by decide)) (wp_ev (glb hA x.mem 292057776144 (by decide) (by decide) (by decide)) (wp_ev (glb hA x.mem 68719478344 (by decide) (by decide) (by decide)) ?_)))
  rw [ce 292057776128 (by decide) (by decide), ce 292057776136 (by decide) (by decide), ce 292057776144 (by decide) (by decide), h.nt, h.nc, h.nr, ox 68719478344 (by unfold IdW; decide), ph]
  refine wp_popS (wp_seqS (wp_ite (fun c => absurd c (by decide)) fun _ => wp_pure ?_))
  have u1 : ConPanqueque.Lift.st64 C x.dec.mem 68719478272 283467841536 = some (upd1 x.mem 68719478272 283467841536) := st64_dom (hA _ (by decide) (by decide) (by decide))
  refine wp_seqS (wp_call (xresetW u1 ?_))
  refine wp_pure (wp_popS ?_)
  have e1 : ∀ q, q ≠ 68719478272 → upd1 x.mem 68719478272 283467841536 q = x.mem q := fun q hq => upd1_ne _ _ hq
  generalize hm1 : upd1 x.mem 68719478272 283467841536 = m1 at *
  have top1 : m1 68719478272 = 283467841536 := by rw [← hm1]; exact upd1_self ..
  -- the name words of the rows
  have rd : ∀ a : W, a.toNat % 4 = 0 → 292057776128 ≤ a.toNat → a.toNat < 294071042048 → ∀ m : W → W, (∀ q, ¬ NaZ q → m q = m1 q) → ld32 C m a = some ((ld32 C x.mem a).getD 0) ∧ ((ld32 C x.mem a).getD 0).toNat < 2 ^ 32 := fun a a4 a1 a2 m hm => by
    obtain ⟨v, hv⟩ := ld32_ex hA x.mem a4 (by omega) (by omega)
    have a8 := align8_toNat a
    have e : ld32 C m a = ld32 C x.mem a := Memo.ld32_congr a4 ((hm _ (by unfold NaZ; omega)).trans (e1 _ fun c => by have := congrArg BitVec.toNat c; have k : (68719478272 : W).toNat = 68719478272 := rfl; omega))
    rw [e, hv]; exact ⟨rfl, Nd.ld32_lt a4 hv⟩
  have aT : ∀ i, i < 16384 → (rwT i + 0).toNat = 292058824704 + 64 * i := fun i hi => rw_at (T := 292058824704) (i := i) (o := 0) (by decide) (by omega) (by decide)
  have aC : ∀ i, i < 65536 → (rwC i + 0).toNat = 292066164736 + 64 * i := fun i hi => rw_at (T := 292066164736) (i := i) (o := 0) (by decide) (by omega) (by decide)
  have aR : ∀ i, i < 16384 → (rwR i + 0).toNat = 292059873280 + 64 * i := fun i hi => rw_at (T := 292059873280) (i := i) (o := 0) (by decide) (by omega) (by decide)
  refine wp_seqI (fun vs t => vs = [nmsP, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ NaS C x t D.tys.length D.cts.length D.rcs.length) (wp_popS ?_) ?_
  · refine wp_seqI (fun vs t => vs = [nw (0 + D.tys.length), nw D.tys.length, nmsP, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ t.ffi = x.ffi ∧ (∀ q, ¬ NaZ q → t.mem q = m1 q) ∧ ∀ j, j < 0 + D.tys.length → ld32 C t.mem (ad4 nmsP j) = some (nmO C x.mem D.tys.length D.cts.length j))
      ((fillN hA (k := 2) (j0 := 0) (T := 292058824704) (r := [nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (g := nmO C x.mem D.tys.length D.cts.length) rfl (by omega) ⟨by decide, by rw [show (292058824704 : W).toNat = 292058824704 from rfl]; omega⟩ (fun i hi => ?_) fun j hj => absurd hj (Nat.not_lt_zero _)).imp (fun _ t ⟨a, b, c, d⟩ => by subst a; exact ⟨rfl, b, c, d⟩) fun _ _ _ q => q) ?_
    · have := aT i (by omega)
      have e : nmO C x.mem D.tys.length D.cts.length (0 + i) = (ld32 C x.mem (rwT i + 0)).getD 0 := by unfold nmO; rw [Nat.zero_add, ite_eq_left hi]
      rw [e]; exact rd (rwT i + 0) (by omega) (by omega) (by omega) m1 fun _ _ => rfl
    rintro _ t ⟨rfl, f1, o1, h1⟩
    refine wp_seqI (fun vs t => vs = [nw (0 + D.tys.length + D.cts.length), nw D.cts.length, nmsP, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ t.ffi = x.ffi ∧ (∀ q, ¬ NaZ q → t.mem q = m1 q) ∧ ∀ j, j < 0 + D.tys.length + D.cts.length → ld32 C t.mem (ad4 nmsP j) = some (nmO C x.mem D.tys.length D.cts.length j))
      ((fillN hA (k := 1) (j0 := 0 + D.tys.length) (T := 292066164736) (r := [nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (g := nmO C x.mem D.tys.length D.cts.length) rfl (by omega) ⟨by decide, by rw [show (292066164736 : W).toNat = 292066164736 from rfl]; omega⟩ (fun i hi => ?_) h1).imp (fun _ t ⟨a, b, c, d⟩ => by subst a; exact ⟨rfl, b.trans f1, fun q hq => (c q hq).trans (o1 q hq), d⟩) fun _ _ _ q => q) ?_
    · have := aC i (by omega)
      have e : nmO C x.mem D.tys.length D.cts.length (0 + D.tys.length + i) = (ld32 C x.mem (rwC i + 0)).getD 0 := by unfold nmO; rw [ite_eq_right (by omega), ite_eq_left (by omega), show 0 + D.tys.length + i - D.tys.length = i by omega]
      rw [e]; exact rd (rwC i + 0) (by omega) (by omega) (by omega) _ o1
    rintro _ t ⟨rfl, f2, o2, h2⟩
    refine (fillN hA (k := 0) (j0 := 0 + D.tys.length + D.cts.length) (T := 292059873280) (n := D.rcs.length) (r := [nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (g := nmO C x.mem D.tys.length D.cts.length) rfl (by omega) ⟨by decide, by rw [show (292059873280 : W).toNat = 292059873280 from rfl]; omega⟩ (fun i hi => ?_) h2).imp (fun _ t ⟨a, b, c, d⟩ => ?_) fun _ _ _ q => q
    · have := aR i (by omega)
      have e : nmO C x.mem D.tys.length D.cts.length (0 + D.tys.length + D.cts.length + i) = (ld32 C x.mem (rwR i + 0)).getD 0 := by unfold nmO; rw [ite_eq_right (by omega), ite_eq_right (by omega), show 0 + D.tys.length + D.cts.length + i - D.tys.length - D.cts.length = i by omega]
      rw [e]; exact rd (rwR i + 0) (by omega) (by omega) (by omega) _ o2
    · subst a
      have c' := fun q hq => (c q hq).trans (o2 q hq)
      exact ⟨rfl, b.trans f2, fun q q1 q2 => (c' q q1).trans (e1 q q2), (c' _ (by unfold NaZ; decide)).trans top1, fun j hj => d j (by omega)⟩
  rintro _ t ⟨rfl, hN⟩
  have key := hQ npd s1 kss x t hv hN
  rw [Fd_ind_init hctx]
  refine wp_seqS (wp_call (key.imp (fun _ t1 k1 => ?_) fun _ _ _ q => wp_throw q))
  obtain ⟨v, hv1⟩ : ∃ v, ld64 C t1.mem 68719483168 = some v := ⟨_, glb hA t1.mem 68719483168 (by decide) (by decide) (by decide)⟩
  have hs1 : ConPanqueque.Lift.st64 C t1.mem 68719483168 (v + 1) = some (upd1 t1.mem 68719483168 (v + 1)) := st64_dom (hA _ (by decide) (by decide) (by decide))
  have k2 := k1 v _ hv1 hs1
  refine wp_pure (wp_ev hv1 (wp_upd hs1 (wp_seqS ?_)))
  have ea : [nmsP, nw D.rcs.length, nw D.cts.length, nw D.tys.length].getD 3 0 + [nmsP, nw D.rcs.length, nw D.cts.length, nw D.tys.length].getD 2 0 + [nmsP, nw D.rcs.length, nw D.cts.length, nw D.tys.length].getD 1 0 = nw (D.tys.length + D.cts.length + D.rcs.length) := by
    show nw D.tys.length + nw D.cts.length + nw D.rcs.length = _
    rw [Stores.nw_add, Stores.nw_add]
  rw [ea]
  show wp (PM.call (Fd C Nm.prog (nm [105, 110, 100, 95, 99, 104, 101, 99, 107]) [nmsP, _]) _ _) _ _ _
  rw [Fd_ind_check hctx]
  refine wp_call (k2.imp (fun _ t2 k3 => ?_) fun _ _ _ q => wp_throw q)
  have hs2 : ConPanqueque.Lift.st64 C t2.dec.mem 68719478272 283467841536 = some (upd1 t2.mem 68719478272 283467841536) := st64_dom (hA _ (by decide) (by decide) (by decide))
  refine wp_pure (wp_seqS (wp_call (xresetW hs2 ?_)))
  exact wp_pure (wp_pure (X := X) (k3 _ _ hs2))
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.fillN
#print axioms ConPanqueque.Lift.Front.ind_decl3_wp
