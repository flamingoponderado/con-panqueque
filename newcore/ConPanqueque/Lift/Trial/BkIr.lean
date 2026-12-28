import ConPanqueque.Lift.Trial.BkOc
import ConPanqueque.Lift.Trial.BkInds
import ConPanqueque.Lift.Trial.BkPb

/-!
# Trial: is the block recursive

**`Kx.Phb.isRec`**: `ind_block_is_rec` is `blockIsRec`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- A place in the groups, one after the other. -/
theorem gpo_split {f : Nat → Option Nat} {n : Nat} : ∀ {m a : Nat}, a < gpo f n m → ∃ i, i < m ∧ ∃ k, k < (gpu f n i).length ∧ a = gpo f n i + k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, a, h => by
    by_cases c : a < gpo f n m
    · obtain ⟨i, h1, h2⟩ := gpo_split c
      exact ⟨i, by omega, h2⟩
    · rw [gpo] at h
      exact ⟨m, by omega, a - gpo f n m, by omega, by omega⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

theorem Kx.D.tag6 {x : Kx V G g0 s} {N : W} {t : Expr} (h : x.D N t) : ∃ tg : Nat, ld8 C s.mem (N <<< (4 : Nat) + 12) = some (nw tg) ∧ (nw tg = 6 ↔ ∃ f a, t = .forallE f a) := by
  obtain ⟨tg, a, b, c, r, hk, v⟩ := Den.view h
  refine ⟨tg, r.tg, ?_⟩
  have e : nw tg = 6 ↔ tg = 6 := ⟨fun q => nw_inj (a := tg) (b := 6) (by omega) (by decide) q, fun q => by rw [q]; rfl⟩
  rw [e]
  cases v <;> first | exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => rfl⟩ | (refine ⟨fun q => ?_, fun ⟨_, _, q⟩ => nomatch q⟩; first | exact absurd q (by decide) | omega)

theorem BlE.shc_names {B : BlE} (ns : List Nat) (cv : List Expr) : (B.shc ns cv).memberNames = B.names := by
  unfold BlockShape.memberNames BlE.shc BlE.names
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < B.tys.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range]
  show (B.tys.getD i default).nm = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem BlE.isRec_true {B : BlE} {i j : Nat} (hi : i < B.tys.length) (hj : j ∈ B.grp i) (h : (B.ctv j).1.type.piDomsMentionAny B.names = true) : blockIsRec (B.shc ns cv) = true := by
  unfold blockIsRec
  rw [BlE.shc_names]
  exact List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨j, hj, rfl⟩, h⟩⟩

theorem BlE.isRec_false {B : BlE} (h : ∀ i, i < B.tys.length → ∀ j ∈ B.grp i, (B.ctv j).1.type.piDomsMentionAny B.names = false) : blockIsRec (B.shc ns cv) = false := by
  unfold blockIsRec
  rw [BlE.shc_names, ← Bool.not_eq_true]
  intro q
  obtain ⟨ms, m1, m2⟩ := List.any_eq_true.1 q
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m1
  obtain ⟨c, c1, c2⟩ := List.any_eq_true.1 m2
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 c1
  rw [h i (List.mem_range.1 hi) j hj] at c2
  exact nomatch c2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_block_is_rec`** is `blockIsRec`. -/
theorem Kx.Phb.isRec {x : Kx V G g0 s} (h : x.Phb pl B ns) (hmn : x.Nma (s.mem 292057776272) B.names) :
    wp (Nm.l_ind_block_is_rec C) (fun w s' => w = obw (blockIsRec (B.shc ns cv)) ∧ ∃ y : Kx V G g0 s', (∀ k, x.Le k NoW y) ∧ y.top = x.top) X s := by
  have hnt := h.tab.ntl
  have hnc := h.tab.ncl
  have hbd := h.bd
  have hnl : B.names.length = B.tys.length := List.length_map _
  have hgn : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨mn, mn1, mn2⟩ : ∃ mn, s.mem 292057776272 = mn ∧ x.Nma mn B.names := ⟨_, rfl, hmn⟩
  dsimp only [Nm.l_ind_block_is_rec, Nm.s_ind_block_is_rec]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.na)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some h.al)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some mn1)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some h.tab.nt)) (wp_retS (wp_seqS ?_)))))
  refine wp_count (a := 2) (b := 4) (n := gpo B.gm B.cts.length B.tys.length) (by omega) (fun a vs s2 => a ≤ gpo B.gm B.cts.length B.tys.length ∧ ∃ y : Kx V G g0 s2, vs = [nw B.tys.length, mn, nw a, plP pl, nw (gpo B.gm B.cts.length B.tys.length)] ∧ (∀ k, x.Le k NoW y) ∧ y.top = x.top ∧
      ∀ i, i < B.tys.length → ∀ k (hk : k < (gpu B.gm B.cts.length i).length), gpo B.gm B.cts.length i + k < a → (B.ctv (gpu B.gm B.cts.length i)[k]).1.type.piDomsMentionAny B.names = false)
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0)
    ⟨Nat.zero_le _, x, rfl, fun _ => .refl _, rfl, fun _ _ _ _ q => absurd q (Nat.not_lt_zero _)⟩
  · rintro a vs s2 ha ⟨-, y, rfl, y1, y2, y3⟩
    have hy := h.no (y1 x.top)
    obtain ⟨i, hi, k, hk, rfl⟩ := gpo_split ha
    have hj : (gpu B.gm B.cts.length i)[k] < B.cts.length := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hk)).1
    have hjm : (gpu B.gm B.cts.length i)[k] ∈ B.grp i := by rw [BlE.grp_eq hi]; exact List.getElem_mem hk
    have hr := hy.pg i hi k hk
    obtain ⟨j, hjE⟩ : ∃ j, j = (gpu B.gm B.cts.length i)[k] := ⟨_, rfl⟩
    rw [← hjE] at hr hj hjm
    obtain ⟨w, w1, w2⟩ := (hy.tab.ct j hj).ty
    have ect : (B.ctv j).1.type = B.cts[j].ty := by
      show (B.cts.getD j default).ty = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    show wp (PM.ev (fun s => ld32 C s.mem (plP pl + nw (gpo B.gm B.cts.length i + k) <<< (2 : Nat))) _) _ _ _
    rw [pl_add (by omega), ← Nat.add_assoc]
    refine wp_ev hr (wp_ev w1 (wp_popS (wp_seqS ?_)))
    refine wp_while (fun vs s3 => ∃ (z : Kx V G g0 s3) (N : W) (t : Expr), vs = [N, nw B.tys.length, mn, nw (gpo B.gm B.cts.length i + k), plP pl, nw (gpo B.gm B.cts.length B.tys.length)] ∧ (∀ k, x.Le k NoW z) ∧ z.top = x.top ∧ z.D N t ∧
        t.piDomsMentionAny B.names = (B.ctv j).1.type.piDomsMentionAny B.names) ?_
      ⟨y.dec, w, _, rfl, fun k => (y1 k).trans y.le_dec (Nat.le_refl _), y2, (y.le_dec (k := 0) (Z := NoW)).den w2, by rw [ect]⟩
    rintro vs s3 ⟨z, N, t, rfl, z1, z2, z3, z4⟩
    obtain ⟨tg, t1, t2⟩ := z3.tag6
    refine ⟨_, by show (ld8 C s3.mem (N <<< (4 : Nat) + 12)).bind _ = _; rw [t1]; rfl, fun q => ?_, fun q => ?_⟩
    · have q : ¬ nw tg = 6 := if1.1 q
      show wp _ _ _ _
      have hf : (B.ctv j).1.type.piDomsMentionAny B.names = false := by
        rw [← z4]
        cases t with
        | forallE f a => exact absurd (t2.2 ⟨f, a, rfl⟩) q
        | _ => rfl
      refine wp_pure ⟨ha, z, ?_, z1, z2, fun i' hi' k' hk' hl => ?_⟩
      · show [_, _, nw (gpo B.gm B.cts.length i + k) + 1, _, _] = _; rw [e1]
      · by_cases ce : gpo B.gm B.cts.length i' + k' < gpo B.gm B.cts.length i + k
        · exact y3 i' hi' k' hk' ce
        · by_cases ci : i' = i
          · subst ci
            obtain rfl : k' = k := by omega
            rw [← hjE]; exact hf
          · exact absurd (show _ = _ by omega) (gpo_ne ci hk' hk)
    · obtain ⟨f, a, rfl⟩ := t2.1 (Classical.not_not.1 fun q' => q (if1.2 q'))
      obtain ⟨u, v, u1, u2, -, -, u3, u4⟩ := z3.two (.inr (.inr rfl))
      have zd : z.Le z.top NoW z.dec.dec := z.le_dec.trans z.dec.le_dec (Nat.le_refl _)
      have hm := z.dec.dec.mentions (names := B.names) (zd.den u3) (zd.nma ((z1 x.top).nma mn2 (Nat.le_refl _)) (Nat.le_refl _))
      rw [hnl] at hm
      refine wp_ev u1 (wp_call (hm.imp (fun w s4 ⟨hw, o, o1, o2⟩ => ?_) fun _ _ _ q => wp_throw q))
      subst hw
      have zo : ∀ k, z.Le k NoW o := fun k => (z.le_dec.trans z.dec.le_dec (Nat.le_refl _)).trans (o1 k) (Nat.le_refl _)
      refine wp_ite (fun q => ?_) fun q => wp_pure ?_
      · have q := obw0.1 q
        obtain ⟨u', v', -, u2', -, -, -, u4'⟩ := Kx.D.two ((zo 0).den z3) (.inr (.inr rfl))
        refine wp_ev u2' (wp_pure ⟨o, v', a, rfl, fun k => (z1 k).trans (zo k) (Nat.le_refl _), o2.trans z2, u4', ?_⟩)
        rw [← z4, Expr.piDomsMentionAny, q, Bool.false_or]
      · have q : f.mentionsAnyConst B.names = true := Bool.not_eq_false _ ▸ fun q' => q (obw0.2 q')
        have : blockIsRec (B.shc ns cv) = true := BlE.isRec_true hi hjm (by rw [← z4, Expr.piDomsMentionAny, q, Bool.true_or])
        exact ⟨by rw [this]; rfl, o, fun k => (z1 k).trans (zo k) (Nat.le_refl _), o2.trans z2⟩
  · rintro vs s2 ⟨-, y, rfl, y1, y2, y3⟩
    refine wp_pure ⟨?_, y, y1, y2⟩
    rw [BlE.isRec_false fun i hi j hj => ?_]; · rfl
    rw [BlE.grp_eq hi] at hj
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    exact y3 i hi k hk (gpo_lt hi hk)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phb.isRec
