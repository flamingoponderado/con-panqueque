import ConPanqueque.Lift.Trial.BkGf
import ConPanqueque.Lift.Trial.BkNc
import ConPanqueque.Lift.Trial.BkHd

/-!
# Trial: the block's own constructors, written out for the walk

**`Kx.Phs.ownDescs`**: `ind_own_descs` writes the constructors of the block, member by member (`BlE.dsF`).
**`BlE.dsF_eq`**: they are the constructors of `BlockShape.memberCtors`, in one list.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The constructors of the block**, member by member. -/
def BlE.dsF (B : BlE) : List (ConstantVal × Nat) := (allcN B.gm B.cts.length B.tys.length).map B.ctv

theorem BlE.dsF_len (B : BlE) : B.dsF.length = gpo B.gm B.cts.length B.tys.length := by unfold BlE.dsF; rw [List.length_map, allcN_len]

theorem BlE.dsF_eq (B : BlE) (ns : List Nat) (cv : List Expr) (s0 : Level) : ((B.shc ns cv).withSort s0).memberCtors.flatten = B.dsF := by
  unfold BlockShape.memberCtors BlE.dsF allcN
  show (List.map _ (List.map _ _)).flatten = _
  rw [List.map_map, List.flatMap_def, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  show (B.grp i).map B.ctv = _
  rw [BlE.grp_eq (List.mem_range.1 hi)]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_own_descs`.** -/
theorem Kx.Phs.ownDescs {x : Kx V G g0 s} (h : x.Phs pl B ns F cv p cap es) :
    wp (Nm.l_ind_own_descs C) (fun w s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ w.toNat = x.top ∧ w.toNat + 16 * B.dsF.length ≤ y.top ∧ y.Dsc w B.dsF) X s := by
  have hnc := h.tab.ncl
  have hbd := h.bd
  have hln := B.dsF_len
  have hgn : B.dsF.length ≤ B.cts.length := by rw [hln]; exact gpo_le
  have x8 := x.t8; have xl := x.tl
  obtain ⟨n, hn⟩ : ∃ n, n = B.dsF.length := ⟨_, rfl⟩
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_own_descs, Nm.s_ind_own_descs]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some (h.na.trans (by rw [← hln, ← hn])))) (wp_ev ((dm _ _ (by decide)).trans (congrArg some h.al)) (wp_retS ?_))
  refine wp_call ((x.dec.room16 (n := n) (by omega)).imp (fun ou s1 ⟨a, a1, a2, a3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have a2 : ou.toNat = x.top := a2
  have xa : x.Le x.top NoW a := x.le_dec.trans a1 (Nat.le_refl _)
  have a32 := a3.2.2
  have hah := a.th
  refine wp_count (a := 0) (b := 3) (n := n) (by omega) (fun k vs s2 => k ≤ n ∧ vs = [nw k, ou, plP pl, nw n] ∧ ∃ z : Kx V G g0 s2, x.Le x.top NoW z ∧ z.top = a.top ∧ z.Dsc ou (B.dsF.take k))
    (fun i vs s2 ⟨h1, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, a, xa, rfl, fun k c h => nomatch h⟩
  · rintro k vs s2 hk ⟨-, rfl, z', z1', z2', z3'⟩
    obtain ⟨z, z1, z2, z3⟩ : ∃ z : Kx V G g0 s2.dec, x.Le x.top NoW z ∧ z.top = a.top ∧ z.Dsc ou (B.dsF.take k) := ⟨z'.dec, z1'.trans z'.le_dec (Nat.le_refl _), z2', z3'⟩
    clear z1' z2' z3' z'
    have hz := h.no z1
    obtain ⟨i, hi, b, hb, ea⟩ := gpo_split (f := B.gm) (n := B.cts.length) (m := B.tys.length) (a := k) (by omega)
    have hj : (gpu B.gm B.cts.length i)[b] < B.cts.length := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hb)).1
    have hr := hz.pg i hi b hb
    have hat : B.dsF[k]? = some (B.ctv (gpu B.gm B.cts.length i)[b]) := by
      unfold BlE.dsF; rw [List.getElem?_map, ea, allcN_at hb hi]; rfl
    generalize (gpu B.gm B.cts.length i)[b] = j at hr hj hat
    have ect : B.ctv j = (⟨B.cts[j].nm, B.lps, B.cts[j].ty⟩, B.cts[j].nf) := by
      rw [← h.eC _ (List.getElem_mem hj)]
      show ((⟨(B.cts.getD j default).nm, (B.cts.getD j default).lps, (B.cts.getD j default).ty⟩ : ConstantVal), (B.cts.getD j default).nf) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    show wp (PM.ev (fun s => ld32 C s.mem (plP pl + nw k <<< (2 : Nat))) _) _ _ _
    rw [pl_add (by omega), ea, ← Nat.add_assoc]
    refine wp_ev hr ?_
    rw [← ea]
    clear hr
    -- the four words
    have a0 : (ou + nw k <<< (4 : Nat) : W).toNat = ou.toNat + 16 * k := kyA_nat (b := ou) (i := k) (by omega) (by omega)
    have ao : ∀ o : W, o.toNat < 16 → (ou + nw k <<< (4 : Nat) + o).toNat = ou.toNat + 16 * k + o.toNat := fun o o1 => by rw [BitVec.toNat_add, a0]; omega
    have a4 := ao 4 (by decide); have a8 := ao 8 (by decide); have a12 := ao 12 (by decide)
    rw [show (4 : W).toNat = 4 from rfl] at a4; rw [show (8 : W).toNat = 8 from rfl] at a8; rw [show (12 : W).toNat = 12 from rfl] at a12
    have hzh := z.th
    obtain ⟨w0, r1, r2, -⟩ := (hz.tab.ct j hj).nm
    have w0l : w0.toNat < 2 ^ 32 := by obtain ⟨j0, rfl, j1, -⟩ := r2; rw [nw_toNat (by omega)]; omega
    refine wp_ev r1 ?_
    obtain ⟨m1, k1, l1, f1, y1, u1, g1, -⟩ := z.st32 (Z := NoW) (k := x.top) (a := ou + nw k <<< (4 : Nat)) w0 (by omega) (by omega) (by omega) (by omega)
    refine wp_upd k1 ?_
    have x1 := z1.trans u1 (Nat.le_refl _)
    obtain ⟨tn, t1, t2⟩ := ((h.no x1).tab.ct j hj).ty
    refine wp_ev t1 ?_
    obtain ⟨m2, k2, l2, f2, y2, u2, g2, -⟩ := y1.st32 (Z := NoW) (k := x.top) (a := ou + nw k <<< (4 : Nat) + 4) tn (by omega) (by omega) (by omega) (by omega)
    refine wp_upd k2 ?_
    have x2 := x1.trans u2 (Nat.le_refl _)
    obtain ⟨n1, n2⟩ := ((h.no x2).tab.ct j hj).nf
    refine wp_ev n1 ?_
    obtain ⟨m3, k3, l3, f3, y3, u3, g3, -⟩ := y2.st32 (Z := NoW) (k := x.top) (a := ou + nw k <<< (4 : Nat) + 8) (nw B.cts[j].nf) (by omega) (by omega) (by omega) (by omega)
    refine wp_upd k3 ?_
    have x3 := x2.trans u3 (Nat.le_refl _)
    have q1 := (h.no x3).lps.nms
    refine wp_ev (dm _ _ (by decide)) ?_
    have q2 : (m3 292057776176).toNat < 2 ^ 32 := by
      obtain ⟨j0, e, j1⟩ := q1
      have j2 := (y3.Q.view.2 _ _ j1).1
      have j3 := nls_lt y3.Q
      show (m3 292057776176).toNat < _; rw [show m3 292057776176 = nw j0 from e, nw_toNat (by omega)]; omega
    obtain ⟨m4, k4, l4, f4, y4, u4, g4, -⟩ := y3.st32 (Z := NoW) (k := x.top) (a := ou + nw k <<< (4 : Nat) + 12) (m3 292057776176) (by omega) (by omega) (by omega) (by omega)
    refine wp_upd k4 (wp_pure ⟨hk, by show [nw k + 1, _, _, _] = _; rw [e1], y4, x3.trans u4 (Nat.le_refl _), by omega, ?_⟩)
    have u14 := (u1.trans u2 (Nat.le_refl _)).trans (u3.trans u4 (Nat.le_refl _)) (Nat.le_refl _)
    have tl : (B.dsF.take k).length = k := by rw [List.length_take]; omega
    have old : y4.Dsc ou (B.dsF.take k) := Kx.Dsc.keep u14 z3 (by omega) (by omega) (by omega) fun a h4 ha1 ha2 => by
      rw [tl] at ha2
      have ne : ∀ b : W, ou.toNat + 16 * k ≤ b.toNat → a ≠ b := fun b hb e => by subst e; omega
      exact (f4 a h4 (ne _ (by omega))).trans ((f3 a h4 (ne _ (by omega))).trans ((f2 a h4 (ne _ (by omega))).trans (f1 a h4 (ne _ (by omega)))))
    have ne : ∀ {a b : W} {m : Nat}, a.toNat = m → b.toNat ≠ m → a ≠ b := fun h h' e => h' (e ▸ h)
    rw [List.take_add_one, hat]
    intro i' c hc
    by_cases hi' : i' < k
    · exact old i' c (by rwa [List.getElem?_append_left (by omega)] at hc)
    rw [List.getElem?_append_right (by omega), tl] at hc
    have hi2 : i' = k := by
      have := (List.getElem?_eq_some_iff.1 hc).1
      simp only [Option.toList_some, List.length_singleton] at this; omega
    subst hi2
    rw [Nat.sub_self] at hc
    obtain rfl := Option.some.inj hc
    rw [ect]
    refine ⟨w0, tn, m3 292057776176, ?_, u14.nm r2, ?_, (u2.trans (u3.trans u4 (Nat.le_refl _)) (Nat.le_refl _)).den t2, ?_, by show B.cts[j].nf < _; omega, ?_, u4.nms q1⟩
    · rw [f4 _ (by omega) (ne a0 (by omega)), f3 _ (by omega) (ne a0 (by omega)), f2 _ (by omega) (ne a0 (by omega)), l1, lo32_of w0l]
    · rw [f4 _ (by omega) (ne a4 (by omega)), f3 _ (by omega) (ne a4 (by omega)), l2, lo32_of (y1.args_lt _ t2).2]
    · rw [f4 _ (by omega) (ne a8 (by omega)), l3, lo32_of (by rw [nw_toNat (by omega)]; omega)]
    · rw [l4, lo32_of q2]
  rintro vs s2 ⟨-, rfl, z, z1, z2, z3⟩
  show wp _ _ _ _
  rw [List.take_of_length_le (by omega)] at z3
  exact wp_pure ⟨z, z1, a2, by show ou.toNat + _ ≤ _; omega, z3⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.BlE.dsF_eq
#print axioms ConPanqueque.Lift.Front.Kx.Phs.ownDescs
