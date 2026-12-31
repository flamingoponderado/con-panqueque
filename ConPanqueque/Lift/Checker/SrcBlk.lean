import ConPanqueque.Lift.Checker.PbPack
import ConPanqueque.Lift.Checker.VdFn

/-!
# the block that `pb_pack` is given

**`blk_src`**: after a block's record has been read and checked, the arrays hold con-leche's constants of the block, as `pb_pack_wp` wants them.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Front
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {F : W → Prop} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {D : RdB} {s0 x s1 : St σ}
  {pi : Nat → Nat} {so : Nat → Option Nat} {rn : Nat → Option W} {nm : Nat → M Name} {ex : Nat → M Expr} {npd : Nat} {kss : List (List Nat)}
  {f : Nat → Name} {nnm B : Nat} {A : Atoms} {m : W → W}

/-- **What the numbers of the text stand for**, in memory `m`. -/
structure SrcN (C : Ctx) (m0 : W → W) (Ex : Nat → W → Prop) (nm : Nat → M Name) (ex : Nat → M Expr) (f : Nat → Name) (nnm : Nat) (m : W → W) (A : Atoms) (B : Nat) : Prop where
  nm : ∀ u w, NidR C m0 u w → ∃ c, c < nnm ∧ w = nw c ∧ nm u = .ok (f c)
  ex : ∀ i w, Ex i w → Den C m A B w (ge ex i)

/-- Word `i` of row `k`. -/
theorem rowK_at {T k : Nat} {g : Nat → W} (h : RowK C m (rwA (nw T) k) g) (i : Nat) (hi : i < 16) : ld32 C m (nw (T + 64 * k + 4 * i)) = some (g i) := by
  rw [← h i hi, ← adr6]; rfl

theorem SrcN.gn (N : SrcN C s.mem Ex nm ex f nnm m A B) {u : Nat} {w : W} (h : NidR C s.mem u w) : ∃ c, c < nnm ∧ w = nw c ∧ f c = Txt.gn nm u := by
  obtain ⟨c, c1, c2, c3⟩ := N.nm u w h
  exact ⟨c, c1, c2, by unfold Txt.gn; rw [c3]; rfl⟩

/-- A list of names. -/
theorem SrcN.ids (N : SrcN C s.mem Ex nm ex f nnm m A B) {ml : W → W} {pl o : Nat} {us : List Nat} (h : LsR C s.mem ml pl o us) : ∃ is : List Nat, ArgsAt C ml (Txt.plA o) (is.map nw) ∧ (∀ x ∈ is, x < nnm) ∧ is.map f = us.map (Txt.gn nm) := by
  obtain ⟨ws, t, a⟩ := h.ex
  obtain ⟨xs, rfl, x2, x3⟩ := Front.tabl_ids (nmf := nm) (f := f) (nnm := nnm) t fun u hu w hw w0 => N.nm u w ⟨h.lt u hu, hw, w0⟩
  refine ⟨xs, a, x2, ?_⟩
  have := mapM_ok (f := nm) (g := Txt.gn nm) (l := us) fun u hu => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨w, -, a⟩ := h.get hj
    obtain ⟨c, -, -, c3⟩ := N.nm _ _ a
    unfold Txt.gn; rw [c3]; rfl
  exact Except.ok.inj (x3.symm.trans this)

/-- The common part of a row. -/
theorem SrcN.cv (N : SrcN C s.mem Ex nm ex f nnm m A B) {T k lo o pl : Nat} {g : Nat → W} {c : CVRec} (h : RowK C m (rwA (nw T) k) g) (h0 : NidR C s.mem c.name (g 0)) (h1 : Ex c.type (g 1)) (h2 : g lo = nw o) (h3 : g (lo + 1) = nw c.levelParams.length) (hl : LsR C s.mem m pl o c.levelParams)
    (hp : pl ≤ 134217728) (l : lo < 15) : Front.SrcAt C f nnm m A B (T + 64 * k) (4 * lo) ⟨Txt.gn nm c.name, c.levelParams.map (Txt.gn nm), ge ex c.type⟩ := by
  obtain ⟨n, n1, n2, n3⟩ := N.gn h0
  have fit := hl.fit
  refine ⟨n, o, g 1, ⟨n1, n3, N.ids hl, by simp only [List.length_map]; omega, N.ex _ _ h1⟩, (rowK_at h 0 (by decide)).trans (congrArg some n2), (rowK_at h lo (by omega)).trans (congrArg some h2), (rowK_at h (lo + 1) (by omega)).trans ?_, rowK_at h 1 (by decide)⟩
  rw [h3, List.length_map]

/-- The place of a name. -/
theorem SrcN.id (N : SrcN C s.mem Ex nm ex f nnm m A B) {u a : Nat} {w : W} (h : NidR C s.mem u w) (e : ld32 C m (nw a) = some w) : IdAt C f nnm m a (Txt.gn nm u) := by
  obtain ⟨c, c1, rfl, c3⟩ := N.gn h
  exact ⟨c, c1, c3, e⟩

/-- **The arrays hold con-leche's constants.** -/
theorem blk_src (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) (h : IbI C F s Ex J D s0) (hr : D.rc = D.nrl) (o : ∀ q, SrcW q → m q = x.mem q) (N : SrcN C s.mem Ex nm ex f nnm m A B) :
    ∃ ts cs rs, ts ++ cs ++ rs = blkC nm ex D.tys (ordR nm D hv.bnd) D.rcs ∧ SrcBlk C f nnm m A B ts cs rs D.nrl := by
  have V := hv.vi
  have l1 := h.ntl; have l2 := h.ncl; have l3 := h.nrl; have l4 := h.rll; have l5 := h.pll; have l6 := h.pcl
  have ce : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776160 → m q = s0.mem q := fun q q1 q2 => (o q (by unfold SrcW; omega)).trans (V.vs.out q fun c => by
    rcases c with c | c | c | c
    · rw [c] at q2; exact absurd q2 (by decide)
    · rw [c] at q2; exact absurd q2 (by decide)
    · omega
    · omega)
  have hk : (ordK kss).length = D.cts.length := by
    rw [← hv.su, ← List.length_map (f := (·.1)), ordK_fst, List.length_flatten]
    congr 1
    refine List.ext_getElem (by simp [hv.len]) fun i i1 i2 => ?_
    rw [List.getElem_map, List.getElem_map]
    exact (V.dn i (by simpa using i1) (by simpa using i2)).1
  have oi : ∀ q, IbR D.tys.length 65536 D.rcs.length D.nrl D.pl q → m q = x.mem q := fun q hq => o q (by unfold IbR at hq; unfold SrcW; omega)
  refine ⟨_, _, _, rfl, ⟨(ce _ (by decide) (by decide)).trans (by rw [h.nt, List.length_map]), (ce _ (by decide) (by decide)).trans (by rw [h.nc, List.length_map]; unfold ordR; rw [List.length_pmap, hk]), (ce _ (by decide) (by decide)).trans (by rw [h.nr, List.length_map]),
    (ce _ (by decide) (by decide)).trans (by rw [h.rl, hr]), by rw [List.length_map]; exact l1, by rw [List.length_map]; unfold ordR; rw [List.length_pmap, hk]; exact l2, by rw [List.length_map]; exact l3, l4, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [List.length_map] at hi
    obtain ⟨g, a1, a2, a3, r, tf, l, -⟩ := (V.vs.ty h hi).keep hi l1 (Nat.le_refl _) (by omega) oi
    rw [List.getElem_map]
    exact ⟨_, _, rfl, N.cv (lo := 4) r tf.nm tf.ty tf.lo tf.ln l (by omega) (by decide)⟩
  · rw [List.length_map] at hi
    have hi' : i < (ordK kss).length := by unfold ordR at hi; rwa [List.length_pmap] at hi
    have oc := V.oc
    rw [show ordK kss ++ ([] : List Nat).map (·, kss.length) = ordK kss from List.append_nil _] at oc
    obtain ⟨k1, k2, g, a, tn, r, cf, l, tnR⟩ := oc i hi' _ _ rfl
    have r' : RowK C m (rwA (nw 292066164736) i) _ := r.congr (a := rwA (nw 292066164736) i) (by have := rwA_nat (T := nw 292066164736) (k := i) (by omega) (by decide); have k : (nw 292066164736).toNat = 292066164736 := rfl; omega)
      (by have := rwA_nat (T := nw 292066164736) (k := i) (by omega) (by decide); have k : (nw 292066164736).toNat = 292066164736 := rfl; omega) fun q q1 q2 => o q (by
        have := rwA_nat (T := nw 292066164736) (k := i) (by omega) (by decide); have k : (nw 292066164736).toNat = 292066164736 := rfl; unfold SrcW; omega)
    have l' : LsR C s.mem m D.pl a (D.cts[(ordK kss)[i].1]).cv.levelParams := l.keep (Nat.le_refl _) (by omega) fun q q1 q2 => (o q (by unfold SrcW; omega)).trans (V.vs.out q fun c => by
      rcases c with c | c | c | c
      · rw [c] at q1; exact absurd q1 (by decide)
      · rw [c] at q1; exact absurd q1 (by decide)
      · omega
      · omega)
    rw [List.getElem_map]
    simp only [ordR, List.getElem_pmap]
    refine ⟨_, _, _, _, rfl, N.cv (lo := 4) r' cf.nm cf.ty cf.lo cf.ln l' (by omega) (by decide), (rowK_at r' 3 (by decide)).trans (congrArg some cf.np), Nat.lt_trans cf.npl (by decide), (rowK_at r' 2 (by decide)).trans (congrArg some cf.nf), Nat.lt_trans cf.nfl (by decide), N.id tnR (rowK_at r' 8 (by decide))⟩
  · rw [List.length_map] at hi
    obtain ⟨g, a1, a2, r0, r, rf, l, -, fit, ru⟩ := (V.vs.rc h hi).keep hi l3 (Nat.le_refl _) l4 (Nat.le_refl _) (by omega) oi
    rw [List.getElem_map]
    refine ⟨_, D.rcs[i].numParams, D.rcs[i].numMotives, D.rcs[i].numMinors, D.rcs[i].numIndices, D.rcs[i].k, _, r0, rfl, N.cv (lo := 6) r rf.nm rf.ty rf.lo rf.ln l (by omega) (by decide), (rowK_at r 2 (by decide)).trans (congrArg some rf.np), (rowK_at r 3 (by decide)).trans (congrArg some rf.mo),
      (rowK_at r 4 (by decide)).trans (congrArg some rf.mi), (rowK_at r 5 (by decide)).trans (congrArg some rf.ix), rf.npl, rf.mol, rf.mil, rf.ixl, (rowK_at r 12 (by decide)).trans (congrArg some rf.k), (rowK_at r 9 (by decide)).trans (by rw [rf.rn, List.length_map]), (rowK_at r 8 (by decide)).trans (congrArg some rf.ru), by rw [List.length_map]; exact fit, fun y hy => ?_⟩
    rw [List.length_map] at hy
    have R := ru y hy
    rw [List.getElem_map]
    have ea : ∀ c : Nat, ruA (r0 + y) + nw c = nw (292074553344 + 16 * (r0 + y) + c) := adr4 292074553344 (r0 + y)
    obtain ⟨w, w1, w2, -⟩ := R.nm
    obtain ⟨e, e1, e2⟩ := R.rh
    have z : ld32 C m (nw (292074553344 + 16 * (r0 + y))) = some w := by rw [← w1, ← Nat.add_zero (292074553344 + 16 * (r0 + y)), ← ea 0]; exact congrArg _ (BitVec.add_zero _)
    exact ⟨N.id w2 z, by rw [← ea 4]; exact R.nf, Nat.lt_trans R.nfl (by decide), ⟨e, by rw [← ea 8]; exact e1, N.ex _ _ e2⟩, rfl⟩
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.blk_src
