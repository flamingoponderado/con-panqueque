import ConPanqueque.Lift.Trial.CkH
import ConPanqueque.Lift.Trial.SrcBlk

/-!
# Trial: the tables that the record's reader leaves, for the block checker

**`bleOf`**: the block of a record that has been read and checked.  **`tab_of`**: the reader's arrays are the block checker's tables of it (`Kx.Tab`).  **`nmB_of`**, **`nmRc_of`**: their names are names of the export.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open ConLeche.Frontend (IndTypeRec IndCtorRec IndRecRec RuleRec CVRec blockFlagsErr)
open NM.L2 (State Atoms kindOf)
open NM.Blk
open ConPanqueque.Lift.Txt (gn ge ordR ordK setF blkC VdOk IbI RdB RowK NidR LsR IbR flW bW)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

def tyEn (nm : Nat → Frontend.M Name) (ex : Nat → Frontend.M Expr) (t : IndTypeRec) : TyE := ⟨gn nm t.cv.name, t.cv.levelParams.map (gn nm), ge ex t.cv.type, t.flags⟩
def ctEn (nm : Nat → Frontend.M Name) (ex : Nat → Frontend.M Expr) (c : IndCtorRec × Name) : CtE := ⟨gn nm c.1.cv.name, c.1.cv.levelParams.map (gn nm), ge ex c.1.cv.type, c.1.numParams, c.1.numFields, c.2⟩
def rcEn (nm : Nat → Frontend.M Name) (ex : Nat → Frontend.M Expr) (r : IndRecRec) : RcE :=
  ⟨gn nm r.cv.name, r.cv.levelParams.map (gn nm), ge ex r.cv.type, r.numParams, r.numMotives, r.numMinors, r.numIndices, r.k, r.rules.map fun u => .mk (gn nm u.ctor) u.nfields .plain (ge ex u.rhs)⟩

/-- **The block of a record**, with its constructors in their order. -/
def bleOf (nm : Nat → Frontend.M Name) (ex : Nat → Frontend.M Expr) (tys : List IndTypeRec) (cs : List (IndCtorRec × Name)) (rcs : List IndRecRec) (np : Nat) : BlE where
  tys := tys.map (tyEn nm ex)
  cts := cs.map (ctEn nm ex)
  rcs := rcs.map (rcEn nm ex)
  np := np

theorem bleOf_ty {nm : Nat → Frontend.M Name} {ex : Nat → Frontend.M Expr} {tys : List IndTypeRec} {cs : List (IndCtorRec × Name)} {rcs : List IndRecRec} {np i : Nat} (h : i < (bleOf nm ex tys cs rcs np).tys.length) (h' : i < tys.length) : (bleOf nm ex tys cs rcs np).tys[i] = tyEn nm ex tys[i] := List.getElem_map ..
theorem bleOf_rc {nm : Nat → Frontend.M Name} {ex : Nat → Frontend.M Expr} {tys : List IndTypeRec} {cs : List (IndCtorRec × Name)} {rcs : List IndRecRec} {np i : Nat} (h : i < (bleOf nm ex tys cs rcs np).rcs.length) (h' : i < rcs.length) : (bleOf nm ex tys cs rcs np).rcs[i] = rcEn nm ex rcs[i] := List.getElem_map ..

theorem bleOf_block (nm : Nat → Frontend.M Name) (ex : Nat → Frontend.M Expr) (tys : List IndTypeRec) (cs : List (IndCtorRec × Name)) (rcs : List IndRecRec) (np : Nat) : (bleOf nm ex tys cs rcs np).block = blkC nm ex tys cs rcs := by
  unfold BlE.block bleOf blkC
  simp only [List.map_map]; rfl

theorem flS_bits : ∀ i k p e l : Bool, ((Txt.flS (Txt.flS (Txt.flS (Txt.flS (Txt.flS 0 3 (some e)) 4 (some l)) 2 (some p)) 0 (some i)) 1 (some k)).getLsbD 0 = i ∧ (Txt.flS (Txt.flS (Txt.flS (Txt.flS (Txt.flS 0 3 (some e)) 4 (some l)) 2 (some p)) 0 (some i)) 1 (some k)).getLsbD 1 = k) ∧
    ((Txt.flS (Txt.flS (Txt.flS (Txt.flS (Txt.flS 0 3 (some e)) 4 (some l)) 2 (some p)) 0 (some i)) 1 (some k)).getLsbD 2 = p ∧ (Txt.flS (Txt.flS (Txt.flS (Txt.flS (Txt.flS 0 3 (some e)) 4 (some l)) 2 (some p)) 0 (some i)) 1 (some k)).getLsbD 3 = e) ∧
    (Txt.flS (Txt.flS (Txt.flS (Txt.flS (Txt.flS 0 3 (some e)) 4 (some l)) 2 (some p)) 0 (some i)) 1 (some k)).getLsbD 4 = l := by decide

/-- The word of the flags says them. -/
theorem flW_bits {t : IndTypeRec} {f : IndFlags} (h : t.flags = some f) : ((flW t).getLsbD 0 = f.isImpredicative ∧ (flW t).getLsbD 1 = f.isK) ∧ ((flW t).getLsbD 2 = f.hasProjections ∧ (flW t).getLsbD 3 = f.hasEta) ∧ (flW t).getLsbD 4 = f.hasLargeElim := by
  obtain ⟨cv, ct, a1, a2, a3, a4, a5, a6, i, k, p, e, l⟩ := t
  unfold IndTypeRec.flags at h
  dsimp only at h
  split at h
  · rename_i i k p e l
    obtain rfl := Option.some.inj h
    exact flS_bits i k p e l
  · cases h

/-- The records agree on whether they carry flags. -/
theorem flags_all {tys : List IndTypeRec} (h : blockFlagsErr tys = none) : (∀ t ∈ tys, t.flags.isSome = true) ∨ ∀ t ∈ tys, t.flags = none := by
  unfold blockFlagsErr at h
  split at h
  · cases h
  · split at h
    · rename_i h1
      rcases (Bool.or_eq_true _ _).mp h1 with h1 | h1
      · exact .inl (List.all_eq_true.mp h1)
      · exact .inr fun t ht => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h1 t ht)
    · cases h

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s' : St σ}
variable {F : W → Prop} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {D : RdB} {s0 x s1 : St σ}
  {pi : Nat → Nat} {so : Nat → Option Nat} {rn : Nat → Option W} {nm : Nat → Frontend.M Name} {ex : Nat → Frontend.M Expr} {npd : Nat} {kss : List (List Nat)}

/-- **What the numbers of the text stand for**, in a state of the block checker. -/
structure SrcK (m0 : W → W) (Ex : Nat → W → Prop) (nm : Nat → Frontend.M Name) (ex : Nat → Frontend.M Expr) (z : Kx V G g0 s') : Prop where
  nm : ∀ u w, NidR C m0 u w → ∃ c, c < G.nnm ∧ w = nw c ∧ z.Q.fs.atoms.name c = gn nm u
  ex : ∀ i w, Ex i w → z.D w (ge ex i)
  n27 : G.nnm ≤ 2 ^ 27

/-- The words that the tables take. -/
def TblW (q : W) : Prop := (292057776128 ≤ q.toNat ∧ q.toNat < 292057776512) ∨ (292058824704 ≤ q.toNat ∧ q.toNat < 292061970432) ∨ (292066164736 ≤ q.toNat ∧ q.toNat < 292863082496)

/-- Word `i` of a row. -/
theorem rowO {m : W → W} {a : W} {g : Nat → W} (h : RowK C m a g) (i : Nat) (hi : i < 16) {o : W} (e : nw (4 * i) = o) : ld32 C m (a + o) = some (g i) := e ▸ h i hi

section
variable {z : Kx V G g0 s'} (N : SrcK s.mem Ex nm ex z)
include N

theorem SrcK.nmw {u : Nat} {w : W} (h : NidR C s.mem u w) : z.Nm w (gn nm u) := by
  obtain ⟨c, c1, c2, c3⟩ := N.nm u w h
  exact ⟨c, c2, Nat.lt_of_lt_of_le c1 N.n27, c3⟩

theorem SrcK.lt {u : Nat} {w : W} (h : NidR C s.mem u w) : w.toNat < G.nnm := by
  obtain ⟨c, c1, rfl, c3⟩ := N.nm u w h
  have := N.n27
  rw [nw_toNat (by omega)]; exact c1

/-- The names of a list, in the pool. -/
theorem SrcK.np {pl o : Nat} {us : List Nat} (h : LsR C s.mem s'.mem pl o us) (hp : pl ≤ 134217728) : z.Np pl (nw o) (nw us.length) (us.map (gn nm)) := by
  have fit := h.fit
  refine ⟨o, rfl, by rw [List.length_map], by rw [List.length_map]; exact fit, fun j hj => ?_⟩
  rw [List.length_map] at hj
  obtain ⟨w, w1, w2⟩ := h.get hj
  refine ⟨w, ?_, by rw [List.getElem_map]; exact N.nmw w2⟩
  rw [← pl_add (o := o) (j := j) (by omega)]; exact w1

theorem SrcK.npl {pl o : Nat} {us : List Nat} (h : LsR C s.mem s'.mem pl o us) {j : Nat} (hj : j < us.length) {w : W} (e : ld32 C s'.mem (292326211584 + nw o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w) : w.toNat < G.nnm := by
  obtain ⟨w', w1, w2⟩ := h.get hj
  obtain rfl := Option.some.inj (e.symm.trans w1)
  exact N.lt w2
end

variable {z : Kx V G g0 s'}

/-- The constructors' number. -/
theorem ordK_len (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) : (ordK kss).length = D.cts.length := by
  rw [← hv.su, ← List.length_map (f := (·.1)), Txt.ordK_fst, List.length_flatten]
  congr 1
  refine List.ext_getElem (by simp [hv.len]) fun i i1 i2 => ?_
  rw [List.getElem_map, List.getElem_map]
  exact (hv.vi.dn i (by simpa using i1) (by simpa using i2)).1

/-- **The rows of the record**, in the memory of the block checker. -/
theorem rows_of (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) (h : IbI C F s Ex J D s0) (o : ∀ q, TblW q → s'.mem q = x.mem q) :
    (∀ i (h : i < D.tys.length), Txt.TyRow C s.mem Ex s'.mem D.pl i D.tys[i]) ∧ (∀ i (h : i < D.rcs.length), Txt.RcRow C s.mem Ex s'.mem D.nrl D.pl i D.rcs[i]) ∧
    ∀ i (hi : i < (ordK kss).length), ∃ (h1 : (ordK kss)[i].1 < D.cts.length) (h2 : (ordK kss)[i].2 < D.tys.length) (f : Nat → W) (l : Nat) (tn : W), RowK C s'.mem (rwC i) f ∧ Txt.CtF C s.mem Ex D.cts[(ordK kss)[i].1] l (setF (setF f 8 0) 9 0) ∧ LsR C s.mem s'.mem D.pl l D.cts[(ordK kss)[i].1].cv.levelParams ∧
      NidR C s.mem D.tys[(ordK kss)[i].2].cv.name tn := by
  have V := hv.vi
  have l1 := h.ntl; have l2 := h.ncl; have l3 := h.nrl; have l4 := h.rll; have l5 := h.pll; have l6 := h.pcl
  have oi : ∀ q, IbR D.tys.length 0 D.rcs.length D.nrl D.pl q → s'.mem q = x.mem q := fun q hq => o q (by unfold IbR at hq; unfold TblW; omega)
  refine ⟨fun i hi => (V.vs.ty h hi).keep hi l1 (Nat.le_refl _) (by omega) oi, fun i hi => (V.vs.rc h hi).keep hi l3 (Nat.le_refl _) l4 (Nat.le_refl _) (by omega) oi, fun i hi => ?_⟩
  have hk := ordK_len hv
  have oc := V.oc
  rw [show ordK kss ++ ([] : List Nat).map (·, kss.length) = ordK kss from List.append_nil _] at oc
  obtain ⟨k1, k2, g, a, tn, r, cf, l, tnR⟩ := oc i hi _ _ rfl
  have na := Txt.rwA_nat (T := 292066164736) (k := i) (by omega) (by decide)
  have k : (292066164736 : W).toNat = 292066164736 := rfl
  refine ⟨k1, k2, _, a, tn, r.congr (by omega) (by omega) fun q q1 q2 => o q (by unfold TblW; omega), ?_, l.keep (Nat.le_refl _) (by omega) fun q q1 q2 => (o q (by unfold TblW; omega)).trans (V.vs.out q fun c => by
      rcases c with c | c | c | c
      · rw [c] at q1; exact absurd q1 (by decide)
      · rw [c] at q1; exact absurd q1 (by decide)
      · omega
      · omega), tnR⟩
  have e : setF (setF (setF (setF g 8 tn) 9 (nw (ordK kss)[i].2)) 8 0) 9 0 = g := funext fun j => by
    unfold setF
    by_cases c9 : j = 9
    · subst c9; exact cf.z9.symm
    · by_cases c8 : j = 8
      · subst c8; exact cf.z8.symm
      · simp only [c8, c9, ite_false]
  exact (congrArg (Txt.CtF C s.mem Ex _ a) e).mpr cf

set_option maxHeartbeats 2000000 in
/-- **The reader's arrays are the tables.** -/
theorem tab_of (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) (h : IbI C F s Ex J D s0) (o : ∀ q, TblW q → s'.mem q = x.mem q) (N : SrcK s.mem Ex nm ex z) :
    z.Tab D.pl (bleOf nm ex D.tys (ordR nm D hv.bnd) D.rcs npd) := by
  have V := hv.vi
  have l1 := h.ntl; have l2 := h.ncl; have l3 := h.nrl; have l4 := h.rll; have l5 := h.pll; have l6 := h.pcl
  have hk := ordK_len hv
  have hpl : D.pl ≤ 134217728 := by omega
  obtain ⟨rT, rR, rC⟩ := rows_of hv h o
  have ce : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776160 → s'.mem q = s0.mem q := fun q q1 q2 => (o q (by unfold TblW; omega)).trans (V.vs.out q fun c => by
    rcases c with c | c | c | c
    · rw [c] at q2; exact absurd q2 (by decide)
    · rw [c] at q2; exact absurd q2 (by decide)
    · omega
    · omega)
  have nR : (ordR nm D hv.bnd).length = D.cts.length := by unfold ordR; rw [List.length_pmap, hk]
  have npl : npd < 1073741824 := by
    rw [hv.hd]
    by_cases c : 0 < D.tys.length
    · rw [Txt.hd_get c]
      obtain ⟨f, _, _, _, _, tf, -⟩ := rT 0 c
      exact tf.npl
    · rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos c)]; decide
  refine { nt := (ce _ (by decide) (by decide)).trans (by rw [h.nt]; unfold bleOf; rw [List.length_map]), nc := (ce _ (by decide) (by decide)).trans (by rw [h.nc]; unfold bleOf; rw [List.length_map, nR]), nr := (ce _ (by decide) (by decide)).trans (by rw [h.nr]; unfold bleOf; rw [List.length_map])
           np := (o _ (by unfold TblW; decide)).trans hv.nc, hf := ?_, ntl := by unfold bleOf; rw [List.length_map]; exact l1, ncl := by unfold bleOf; rw [List.length_map, nR]; exact l2, nrl := by unfold bleOf; rw [List.length_map]; exact l3
           npl := npl, pll := hpl, ty := fun i hi => ?_, ct := fun i hi => ?_, rc := fun i hi => ?_ }
  · obtain ⟨b, b1, b2⟩ := hv.hf
    refine ⟨b, (o _ (by unfold TblW; decide)).trans b1, fun e t ht => ?_, fun e t ht => ?_⟩
    · obtain ⟨t', t1, rfl⟩ := List.mem_map.mp ht
      exact (b2.mp e).2 t' t1
    · obtain ⟨t', t1, rfl⟩ := List.mem_map.mp ht
      rcases flags_all hv.fl with c | c
      · rw [b2.mpr ⟨List.ne_nil_of_mem t1, c⟩] at e; cases e
      · exact c t' t1
  · have hi : i < D.tys.length := by unfold bleOf at hi; rwa [List.length_map] at hi
    obtain ⟨f, a, _, _, r, tf, l, -⟩ := rT i hi
    rw [bleOf_ty _ hi]
    exact ⟨⟨_, rowO r 0 (by decide) rfl, N.nmw tf.nm, tf.n0⟩, ⟨_, rowO r 1 (by decide) rfl, N.ex _ _ tf.ty⟩, ⟨_, _, (rowO r 4 (by decide) rfl).trans (congrArg some tf.lo), (rowO r 5 (by decide) rfl).trans (congrArg some tf.ln), N.np l hpl⟩,
      ⟨_, (rowO r 10 (by decide) rfl).trans (congrArg some tf.fl), fun f hf => flW_bits hf⟩⟩
  · have hi : i < (ordK kss).length := by unfold bleOf at hi; rw [List.length_map, nR] at hi; omega
    obtain ⟨k1, k2, f, a, tn, r, cf, l, tnR⟩ := rC i hi
    have e : (bleOf nm ex D.tys (ordR nm D hv.bnd) D.rcs npd).cts[i] = ⟨gn nm D.cts[(ordK kss)[i].1].cv.name, D.cts[(ordK kss)[i].1].cv.levelParams.map (gn nm), ge ex D.cts[(ordK kss)[i].1].cv.type, D.cts[(ordK kss)[i].1].numParams, D.cts[(ordK kss)[i].1].numFields, gn nm D.tys[(ordK kss)[i].2].cv.name⟩ := by
      refine (List.getElem_map (f := ctEn nm ex) (l := ordR nm D hv.bnd) ..).trans ?_
      have e1 : (ordR nm D hv.bnd)[i]'(by rw [nR, ← hk]; exact hi) = (D.cts[(ordK kss)[i].1], gn nm D.tys[(ordK kss)[i].2].cv.name) := List.getElem_pmap ..
      rw [e1]; rfl
    rw [e]
    exact ⟨⟨_, rowO r 0 (by decide) rfl, N.nmw cf.nm, cf.n0⟩, ⟨_, rowO r 1 (by decide) rfl, N.ex _ _ cf.ty⟩, ⟨(rowO r 2 (by decide) rfl).trans (congrArg some cf.nf), cf.nfl⟩, ⟨(rowO r 3 (by decide) rfl).trans (congrArg some cf.np), cf.npl⟩,
      ⟨_, _, (rowO r 4 (by decide) rfl).trans (congrArg some cf.lo), (rowO r 5 (by decide) rfl).trans (congrArg some cf.ln), N.np l hpl⟩⟩
  · have hi : i < D.rcs.length := by unfold bleOf at hi; rwa [List.length_map] at hi
    obtain ⟨f, a, _, r0, r, rf, l, -, fit, ru⟩ := rR i hi
    rw [bleOf_rc _ hi]
    refine ⟨⟨_, rowO r 0 (by decide) rfl, N.nmw rf.nm, rf.n0⟩, ⟨_, rowO r 1 (by decide) rfl, N.ex _ _ rf.ty⟩, ⟨(rowO r 2 (by decide) rfl).trans (congrArg some rf.np), rf.npl⟩, ⟨(rowO r 3 (by decide) rfl).trans (congrArg some rf.mo), rf.mol⟩, ⟨(rowO r 4 (by decide) rfl).trans (congrArg some rf.mi), rf.mil⟩,
      ⟨(rowO r 5 (by decide) rfl).trans (congrArg some rf.ix), rf.ixl⟩, ⟨_, _, (rowO r 6 (by decide) rfl).trans (congrArg some rf.lo), (rowO r 7 (by decide) rfl).trans (congrArg some rf.ln), N.np l hpl⟩,
      ⟨r0, (rowO r 8 (by decide) rfl).trans (congrArg some rf.ru), (rowO r 9 (by decide) rfl).trans (congrArg some (rf.rn.trans (congrArg nw (List.length_map _).symm))), by show r0 + (D.rcs[i].rules.map _).length ≤ _; rw [List.length_map]; omega, fun k hk => ?_⟩, ⟨_, (rowO r 12 (by decide) rfl).trans (congrArg some rf.k), rfl⟩⟩
    have hk : k < (D.rcs[i].rules.map fun u : RuleRec => RecRule.mk (gn nm u.ctor) u.nfields .plain (ge ex u.rhs)).length := hk
    rw [List.length_map] at hk
    have R := ru k hk
    rw [show (rcEn nm ex D.rcs[i]).rules[k] = RecRule.mk (gn nm D.rcs[i].rules[k].ctor) D.rcs[i].rules[k].nfields .plain (ge ex D.rcs[i].rules[k].rhs) from List.getElem_map ..]
    obtain ⟨w, w1, w2, w3⟩ := R.nm
    obtain ⟨e, e1, e2⟩ := R.rh
    exact ⟨⟨w, (congrArg (ld32 C s'.mem) (BitVec.add_zero (rwU (r0 + k)))).trans w1, N.nmw w2, w3⟩, ⟨R.nf, R.nfl⟩, ⟨e, e1, N.ex _ _ e2⟩, rfl⟩

/-- **The names of the tables are names of the export.** -/
theorem nmB_of (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) (h : IbI C F s Ex J D s0) (h0 : 0 < D.tys.length) (o : ∀ q, TblW q → s'.mem q = x.mem q) (N : SrcK s.mem Ex nm ex z) :
    NmB C s'.mem G.nnm (bleOf nm ex D.tys (ordR nm D hv.bnd) D.rcs npd) := by
  obtain ⟨rT, rR, rC⟩ := rows_of hv h o
  have l5 := h.pll; have l6 := h.pcl
  refine ⟨fun i hi w hw => ?_, fun i hi w hw => ?_, fun a ha j hj w hw => ?_⟩
  · have hi : i < D.tys.length := by unfold bleOf at hi; rwa [List.length_map] at hi
    obtain ⟨f, _, _, _, r, tf, -⟩ := rT i hi
    obtain rfl := Option.some.inj (hw.symm.trans (rowO r 0 (by decide) rfl))
    exact N.lt tf.nm
  · have hi : i < (ordK kss).length := by unfold bleOf ordR at hi; rwa [List.length_map, List.length_pmap] at hi
    obtain ⟨k1, k2, f, a, tn, r, cf, -⟩ := rC i hi
    obtain rfl := Option.some.inj (hw.symm.trans (rowO r 0 (by decide) rfl))
    exact N.lt cf.nm
  · obtain ⟨f, b, _, _, r, tf, l, -⟩ := rT 0 h0
    obtain rfl := Option.some.inj (ha.symm.trans ((rowO r 4 (by decide) rfl).trans (congrArg some tf.lo)))
    have hb : 0 < (bleOf nm ex D.tys (ordR nm D hv.bnd) D.rcs npd).tys.length := by unfold bleOf; rw [List.length_map]; exact h0
    have e : (bleOf nm ex D.tys (ordR nm D hv.bnd) D.rcs npd).lps = D.tys[0].cv.levelParams.map (gn nm) := by unfold BlE.lps; rw [BlE.tv0 hb, bleOf_ty hb h0]; rfl
    rw [e, List.length_map] at hj
    exact N.npl l hj hw

theorem nmRc_of (hv : VdOk C s Ex D pi so rn npd s0 s1 kss x) (h : IbI C F s Ex J D s0) (o : ∀ q, TblW q → s'.mem q = x.mem q) (N : SrcK s.mem Ex nm ex z) :
    NmRc C s'.mem G.nnm (bleOf nm ex D.tys (ordR nm D hv.bnd) D.rcs npd) := by
  obtain ⟨rT, rR, rC⟩ := rows_of hv h o
  refine ⟨fun i hi w hw => ?_, fun i hi a ha j hj w hw => ?_⟩
  · have hi : i < D.rcs.length := by unfold bleOf at hi; rwa [List.length_map] at hi
    obtain ⟨f, _, _, _, r, tf, -⟩ := rR i hi
    obtain rfl := Option.some.inj (hw.symm.trans (rowO r 0 (by decide) rfl))
    exact N.lt tf.nm
  · have hi' : i < D.rcs.length := by unfold bleOf at hi; rwa [List.length_map] at hi
    obtain ⟨f, b, _, _, r, tf, l, -⟩ := rR i hi'
    obtain rfl := Option.some.inj (ha.symm.trans ((rowO r 6 (by decide) rfl).trans (congrArg some tf.lo)))
    rw [BlE.rcD_eq hi] at hj
    rw [bleOf_rc hi hi'] at hj
    have hj : j < (D.rcs[i].cv.levelParams.map (gn nm)).length := hj
    rw [List.length_map] at hj
    exact N.npl l hj hw
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.tab_of
#print axioms ConPanqueque.Lift.Front.nmB_of
#print axioms ConPanqueque.Lift.Front.nmRc_of
