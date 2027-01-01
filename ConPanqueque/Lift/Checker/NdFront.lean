import ConPanqueque.Lift.Checker.NdMk

/-!
# the nodes between two steps of the driver

**`NdF`**: what `nd_mk` needs beyond what the tests need.  **`NdF.move`**: a step that leaves its words alone, but for `NF_OK`, keeps it, with more atoms and a larger environment.
-/

namespace ConPanqueque.Lift.Nd
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Lvl
open ConLeche NM.L2

variable {σ : Type}

/-- The words, but for the nodes themselves. -/
def NdA (q : W) : Prop := q.toNat = 68719476744 ∨ q.toNat = 68719476840 ∨ q.toNat = 68719478024 ∨ q.toNat = 68719478144 ∨ (8589934592 ≤ q.toNat ∧ q.toNat < 17179869184) ∨ PsOwn q ∨
  (136365211648 ≤ q.toNat ∧ q.toNat < 136365244416) ∨ (124554051584 ≤ q.toNat ∧ q.toNat < 125896228864) ∨ (106300440576 ≤ q.toNat ∧ q.toNat < 108447924224) ∨ (119185342464 ≤ q.toNat ∧ q.toNat < 119722213376) ∨
  (140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528) ∨ T64.Own xfD xfP 24 q

theorem NdA.num {q : W} (h : NdA q) : q.toNat = 68719476744 ∨ q.toNat = 68719476840 ∨ q.toNat = 68719478024 ∨ q.toNat = 68719478144 ∨ (8589934592 ≤ q.toNat ∧ q.toNat < 17179869184) ∨
    q.toNat = 68719483208 ∨ q.toNat = 68719483400 ∨ (68719482944 ≤ q.toNat ∧ q.toNat < 68719483008) ∨ (123480309760 ≤ q.toNat ∧ q.toNat < 125896228864) ∨ (176898965504 ≤ q.toNat ∧ q.toNat < 176901062656) ∨
    (136365211648 ≤ q.toNat ∧ q.toNat < 136365244416) ∨ (106300440576 ≤ q.toNat ∧ q.toNat < 108447924224) ∨ (119185342464 ≤ q.toNat ∧ q.toNat < 119722213376) ∨
    (140660178944 ≤ q.toNat ∧ q.toNat < 142807662592) ∨ (264140488704 ≤ q.toNat ∧ q.toNat < 265214230528) ∨ (68719482112 ≤ q.toNat ∧ q.toNat < 68719482176) ∨ (181196029952 ≤ q.toNat ∧ q.toNat < 181732900864) := by
  have e1 : (68719483208 : W).toNat = 68719483208 := rfl
  have e2 : (68719483400 : W).toNat = 68719483400 := rfl
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases h with rfl | rfl | h | h
    · omega
    · omega
    · omega
    · have := ownPS h; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := ownXF h; omega

/-- The engine leaves them alone. -/
theorem NdA.g {q : W} (h : NdA q) : Lit.AreaG q := by have := h.num; unfold Lit.AreaG; omega

/-- **The nodes, between two steps.** -/
structure NdF (C : Ctx) (m : W → W) (A : Atoms) (env : Env) (B cnt : Nat) (ps : Nat → List W) (n P : Nat) (sl : Nat → W) (hn : Nat) : Prop where
  b : B = 2 ^ 31 + cnt
  all : NdAll C m A B env ps n
  pv : PvSt C m A m ps n P
  wm : WmN m
  xf : ∃ f, T64.Map64 C m xfD xfP 24 f
  t : NdS C m sl cnt hn

/-- A word of a node with `NF_OK`. -/
theorem okW {x : W} {p o v : Bool} (h : BitVec.ofNat 64 (x.toNat / 2 ^ 40 % 256) = flw p o v) : BitVec.ofNat 64 ((x ||| okB).toNat / 2 ^ 40 % 256) = flw p true v := by
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat] at h
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ofNat, or_okB]
  have key : ∀ p o v : Bool, (flw p o v).toNat = (if p then 1 else 0) + (if o then 2 else 0) + (if v then 4 else 0) := by decide
  rw [key] at h ⊢
  have hx := x.isLt
  cases p <;> cases o <;> cases v <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> split <;> omega

theorem okR (x : W) : (x ||| okB).toNat / 2 ^ 48 = x.toNat / 2 ^ 48 ∧ (x ||| okB).toNat % 2 ^ 40 = x.toNat % 2 ^ 40 := by
  rw [or_okB]
  split <;> omega

theorem nrm1_ok (x : W) : nrm1 (x ||| okB) = nrm1 x := by
  have : (x ||| okB) &&& 1099511627775 = x &&& 1099511627775 := BitVec.eq_of_toNat_eq (by rw [and40, and40]; exact (okR x).2)
  unfold nrm1; rw [this]

/-- **A step that leaves the words alone.** -/
theorem NdF.move {C : Ctx} (hA : DomAll C) {m m' : W → W} {A A' : Atoms} {env env' : Env} {B cnt : Nat} {ps : Nat → List W} {n P : Nat} {sl : Nat → W} {hn : Nat} (h : NdF C m A env B cnt ps n P sl hn)
    (e : ∀ q, NdA q → m' q = m q) (ew : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 36507222016 → m' q = m q ∨ (q.toNat % 16 = 8 ∧ m' q = m q ||| okB))
    (hnm : A'.name = A.name) (hl : A.nl ≤ A'.nl ∧ ∀ i, i < A.nl → A'.lvl i = A.lvl i) (hls : A.nls ≤ A'.nls ∧ ∀ i, i < A.nls → A'.lvls i = A.lvls i)
    (hb : ∀ N t, Den C m' A' B N t → Den C m A B N t) (ho : ∀ N t, Den C m' A' B N t → m' (w1A N) &&& okB ≠ 0 → t.constsResolve env' = true)
    (hr : ∀ t : Expr, t.constsResolve env = true → t.constsResolve env' = true) : NdF C m' A' env' B cnt ps n P sl hn := by
  have hc27 := h.t.tab.cap
  have hB : B ≤ 2 ^ 31 + 2 ^ 27 := by have := h.b; omega
  have en : ∀ L, nms A' L = nms A L := fun L => by unfold nms; rw [hnm]
  have eL : ∀ {L l}, LvIn A L l → LvIn A' L l := fun q => by unfold LvIn at q ⊢; rw [en]; exact q
  have wm := e 68719476840 (.inr (.inl rfl))
  have w := h.wm; unfold WmN at w
  refine ⟨h.b, fun N t hd => ?_, ⟨?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩, ?_, ?_, ?_⟩
  · have hd0 := hb N t hd
    obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have r1 := r.lo; have r2 := r.hi; have r3 := r.bd
    obtain ⟨⟨f, f1, o, f2, f3⟩, ⟨g, g1, g2⟩, ⟨M, F, m1, m2⟩, ⟨i, i1, i2, i3⟩⟩ := h.all N t hd0
    have a1 := w1A_toNat (N := N) (by omega)
    have dw := (dom_w1 (C := C) hA r1 r2).1
    obtain ⟨-, u2, -, u4, -⟩ := row_rd (C := C) m r2 dw
    obtain ⟨-, v2, -, v4, -⟩ := row_rd (C := C) m' r2 dw
    obtain rfl := Option.some.inj (f1.symm.trans u2)
    obtain rfl := Option.some.inj (g1.symm.trans u4)
    refine ⟨⟨_, v2, ?_⟩, ⟨_, v4, ?_⟩, ⟨M, F, ?_, m2⟩, ⟨i, i1, ?_, by rw [en]; exact i3⟩⟩
    · rcases ew (w1A N) (by omega) (by omega) with q | ⟨-, q⟩
      · rw [q]; exact ⟨o, f2, fun x => hr _ (f3 x)⟩
      · refine ⟨true, by rw [q]; exact okW f2, fun _ => ho N t hd ?_⟩
        rw [q]; intro c
        rw [and_okB, or_okB] at c
        split at c <;> omega
    · rcases ew (w1A N) (by omega) (by omega) with q | ⟨-, q⟩
      · rw [q]; exact g2
      · rw [← g2, q]
        have := (okR (m (w1A N))).1
        have h1 := (m (w1A N)).isLt; have h2 := (m (w1A N) ||| okB).isLt
        refine BitVec.eq_of_toNat_eq ?_
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · have a5 := mk_ad r1 r2; have a6 := align8_toNat (N <<< (2 : Nat))
      refine m1.keep r2 h.wm (e _ (.inr (.inr (.inr (.inr (.inl (by omega))))))) (by rw [wm]; exact Nat.le_refl _) fun k' hk' => ?_
      have := wA_nat (k := k') (by omega); have := fA_nat (k := k') (by omega); have := align8_toNat (fA k')
      exact ⟨e _ (by unfold NdA; omega), e _ (by unfold NdA; omega)⟩
    · have aP := psA_nat (N := N) (by omega); have a6 := align8_toNat (psA N)
      exact (ld32_congr (a := psA N) (by omega) (e _ (by unfold NdA; omega))).trans i2
  · exact h.pv.sets.keep hA fun q hq => e q (by unfold NdA; exact .inr (.inr (.inr (.inr (.inr (.inl hq))))))
  · exact h.pv.pun.mono (Nat.le_refl _) (fun _ _ => rfl) fun k hk => e _ (by have := ceA_nat hk; unfold NdA; omega)
  · intro l q v hv
    have a := LVM_nat q; have a6 := align8_toNat (LVM l)
    rw [ld32_congr (by omega) (e _ (by unfold NdA; omega))] at hv
    refine (h.pv.lv l q v hv).imp id fun ⟨i, i1, i2, i3, i4⟩ => ⟨i, i1, Nat.lt_of_lt_of_le i2 hl.1, i3, by rw [hl.2 l i2]; exact eL i4⟩
  · intro l q v hv
    have a := LSM_nat q; have a6 := align8_toNat (LSM l)
    rw [ld32_congr (by omega) (e _ (by unfold NdA; omega))] at hv
    refine (h.pv.ls l q v hv).imp id fun ⟨i, i1, i2, i3, i4⟩ => ⟨i, i1, Nat.lt_of_lt_of_le i2 hls.1, i3, by rw [hls.2 l i2]; exact fun x hx => eL (i4 x hx)⟩
  · unfold WmN; rw [wm]; exact h.wm
  · obtain ⟨f, hf⟩ := h.xf
    exact ⟨f, hf.frame (layXF hA) fun q hq => e q (by unfold NdA; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))))))⟩
  · have key : ∀ i, i < cnt → keyOf m' i = keyOf m i := fun i hi => by
      have hid := nid_nat (n := i) (by omega)
      have a0 := (node_ad (N := nid i) (by omega)).1; have a1 := w1A_toNat (N := nid i) (by omega)
      have k0 := (ew (nid i <<< (4 : Nat)) (by omega) (by omega)).resolve_right fun q => by omega
      unfold keyOf; rw [k0]
      rcases ew (w1A (nid i)) (by omega) (by omega) with q | ⟨-, q⟩
      · rw [q]
      · rw [q, nrm1_ok]
    have T := h.t
    refine ⟨⟨T.tab.congr key, fun j hj => ?_, T.hn28, (e _ (.inr (.inr (.inl rfl)))).trans T.hnc⟩, fun i i0 i1 => by rw [key i i1]; exact T.ch i i0 i1, T.pos, T.h20, (e _ (.inr (.inr (.inr (.inl rfl))))).trans T.lim, T.le,
      (e _ (.inl rfl)).trans T.nd⟩
    obtain ⟨-, t'⟩ := dom_sl (C := C) hA hj
    exact (ld32_congr (sl_mod j hj) (e _ (by unfold InT at t'; unfold NdA; omega))).trans (T.rd j hj)

/-! ### The terms of the nodes, before and after -/

theorem cut_cut {a a' : Atoms} {K : Nat} (h : (cutN a K).Ext a') : (cutN a K).Ext (cutN a' K) :=
  ⟨h.nl, h.lvl, h.nls, h.lvls, h.nin, h.inst, h.name, fun k x q => ⟨⟨(h.lit k x q).1, q.2⟩, (h.lit k x q).2⟩⟩

theorem den_mem {C : Ctx} {m m' : W → W} {A : Atoms} {B : Nat} (e : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 2 ^ 36 → m' q = m q) {N : W} {t : Expr} (hd : Den C m A B N t) : Den C m' A B N t :=
  hd.keep (.refl _) (Nat.le_refl _) fun N n1 n2 _ => by
    have a0 := (node_ad (N := N) (by omega)).1; have a1 := w1A_toNat (N := N) (by omega)
    exact row_same n2 (e _ (by omega) (by omega)) (e _ (by omega) (by omega))

/-- … for the permanent rows alone. -/
theorem den_memB {C : Ctx} {m m' : W → W} {A : Atoms} {B : Nat} (hB : B ≤ 2281701376) (e : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 36507222016 → m' q = m q) {N : W} {t : Expr} (hd : Den C m A B N t) : Den C m' A B N t :=
  hd.keep (.refl _) (Nat.le_refl _) fun N n1 n2 n3 => by
    have a0 := (node_ad (N := N) (by omega)).1; have a1 := w1A_toNat (N := N) (by omega)
    exact row_same n2 (e _ (by omega) (by omega)) (e _ (by omega) (by omega))

theorem den_p {C : Ctx} (hD : DomAll C) {m m' : W → W} (h : PStep m m') {A : Atoms} {B : Nat} {N : W} {t : Expr} : Den C m' A B N t ↔ Den C m A B N t := by
  constructor
  · exact fun hd => hd.keep (.refl _) (Nat.le_refl _) fun N n1 n2 _ => by obtain ⟨a, b, c, d, -⟩ := h.node hD n1 n2; exact ⟨a.symm, b.symm, c.symm, d.symm⟩
  · exact fun hd => hd.keep (.refl _) (Nat.le_refl _) fun N n1 n2 _ => by obtain ⟨a, b, c, d, -⟩ := h.node hD n1 n2; exact ⟨a, b, c, d⟩

/-- **Every node has its term**, over the atoms that a new region keeps. -/
def DenC (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) : Prop := ∀ N : W, 2 ^ 31 < N.toNat → N.toNat < B → ∃ t, Den C m A B N t

/-- The fields that a tag does not use are 0. -/
def Canon (k : Nat) (b c : W) : Prop := (k = 1 ∨ k = 2 ∨ (8 ≤ k ∧ k ≤ 11) → b = 0) ∧ (k ≠ 4 → k ≠ 7 → k ≠ 12 → c = 0)

/-- **The rows of the nodes hold nothing that is not in the term**, so that equal terms have equal rows. -/
def RowC (C : Ctx) (m : W → W) (B : Nat) : Prop := ∀ (N : W) (k : Nat) (a b c : W), 2 ^ 31 < N.toNat → k ≤ 13 → Row C m B N k a b c → Canon k b c

theorem RowC.mem {C : Ctx} {m m' : W → W} {B : Nat} (h : RowC C m B) (e : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 2 ^ 36 → m' q = m q) : RowC C m' B := fun N k a b c h1 hk r => by
  have n2 := r.hi
  have a0 := (node_ad (N := N) (by omega)).1; have a1 := w1A_toNat (N := N) (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := row_same (C := C) n2 (e _ (by omega) (by omega)) (e _ (by omega) (by omega))
  exact h N k a b c h1 hk ⟨r.lo, r.hi, r.bd, e1.symm.trans r.tg, e3.symm.trans r.a, e4.symm.trans r.b, e2.symm.trans r.c⟩

theorem RowC.memB {C : Ctx} {m m' : W → W} {B : Nat} (hB : B ≤ 2281701376) (h : RowC C m B) (e : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 36507222016 → m' q = m q) : RowC C m' B := fun N k a b c h1 hk r => by
  have n2 := r.hi; have n3 := r.bd
  have a0 := (node_ad (N := N) (by omega)).1; have a1 := w1A_toNat (N := N) (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := row_same (C := C) n2 (e _ (by omega) (by omega)) (e _ (by omega) (by omega))
  exact h N k a b c h1 hk ⟨r.lo, r.hi, r.bd, e1.symm.trans r.tg, e3.symm.trans r.a, e4.symm.trans r.b, e2.symm.trans r.c⟩

theorem RowC.p {C : Ctx} (hD : DomAll C) {m m' : W → W} {B : Nat} (h : RowC C m B) (hs : PStep m m') : RowC C m' B := fun N k a b c h1 hk r => by
  obtain ⟨e1, e2, e3, e4, -⟩ := hs.node hD r.lo r.hi
  exact h N k a b c h1 hk ⟨r.lo, r.hi, r.bd, e1.symm.trans r.tg, e3.symm.trans r.a, e4.symm.trans r.b, e2.symm.trans r.c⟩

/-- **The terms are the same at other atoms.** -/
theorem den_back2 {C : Ctx} {m : W → W} {A₀ A A' : Atoms} {B : Nat} (hz : ld8 C m ((2147483648 : W) <<< (4 : Nat) + 12) = some 0) (hc : DenC C m A₀ B) (h1 : A₀.Ext A) (h2 : A₀.Ext A') {N : W} {t : Expr} (hd : Den C m A' B N t) :
    Den C m A B N t := by
  obtain ⟨k, _, _, _, r, k13, v⟩ := hd.view
  have hN : 2 ^ 31 < N.toNat := by
    refine Nat.lt_of_le_of_ne r.lo fun e => ?_
    obtain rfl : N = 2147483648 := BitVec.eq_of_toNat_eq e.symm
    have := nw_inj (a := k) (b := 0) (by omega) (by decide) (Option.some.inj (r.tg.symm.trans hz))
    subst this
    cases v; omega
  obtain ⟨t0, h0⟩ := hc N hN r.bd
  rw [hd.uniq (h0.keep h2 (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)]
  exact h0.keep h1 (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- A step of the tests. -/
theorem NdF.pstep {C : Ctx} (hA : DomAll C) {m m' : W → W} {A : Atoms} {env : Env} {B cnt : Nat} {ps : Nat → List W} {n P : Nat} {sl : Nat → W} {hn : Nat} (h : NdF C m A env B cnt ps n P sl hn) (hs : PStep m m')
    (ho : ∀ N t, Den C m' A B N t → m' (w1A N) &&& okB ≠ 0 → t.constsResolve env = true) : NdF C m' A env B cnt ps n P sl hn :=
  h.move hA (fun q hq => hs.same fun c => by have a := hq.num; have b := c.num; omega)
    (fun q h1 h2 => (hs q (fun c => by have := c.num; omega) (fun c => by have := c.num; omega) (fun c => by have := c.num; omega)).imp id fun ⟨_, _, c, d⟩ => ⟨c, d⟩)
    rfl ⟨Nat.le_refl _, fun _ _ => rfl⟩ ⟨Nat.le_refl _, fun _ _ => rfl⟩ (fun _ _ hd => (den_p hA hs).1 hd) ho fun _ x => x
end ConPanqueque.Lift.Nd
#print axioms ConPanqueque.Lift.Nd.NdF.move
