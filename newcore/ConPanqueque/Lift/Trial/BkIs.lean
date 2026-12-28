import ConPanqueque.Lift.Trial.BkCr

/-!
# Trial: the sorts of the index binders

**`Kx.Phw.idxSorts`**: `ind_block_idx_sorts` = `checkBlockIdxSorts` over the true answers (**`IxOk`**, **`BlE.idxRun`**).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)
open NM.Blk (QCtx CvS CvQ Asked Stg QHasT semOps)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE} {b : Nat}

/-- **The index binders of the member `i` have sorts.** -/
def IxOk (env : Env) (M : Name → List Nat → V) (es : List QE) (B : BlE) (ns : List Nat) (cv : List Expr) (s0 : Level) (i : Nat) : Prop :=
  ∀ env' fvs r, QHasT (qC es) (qT es) env' → (cvZ cv i).constsResolve env' = true → (cvZ cv i).looseBVarsBounded 0 = true → openPisAtFvars (B.np + ns.getD i 0) (cvZ cv i) 0 = some (fvs, r) →
    checkStructFieldSortsI (semOps V env M s0) env' true false s0 B.np (fvs.drop B.np) [] (ns.getD i 0) = .ok ()

theorem idxSorts_ok {ops : CheckerOps CheckM} {env : Env} {q : BlockShape} : ∀ {l : List MemberShape}, (∀ ms ∈ l, ∃ fvs r, openPisAtFvars (q.nP + ms.nIdx) ms.cvT.type 0 = some (fvs, r) ∧
    checkStructFieldSortsI ops env true false q.resSort q.nP (fvs.drop q.nP) [] ms.nIdx = .ok ()) → checkBlockIdxSorts ops env q l = .ok ()
  | [], _ => rfl
  | ms :: l, h => by
    obtain ⟨fvs, r, h1, h2⟩ := h ms List.mem_cons_self
    have ih := idxSorts_ok (ops := ops) (env := env) (q := q) (l := l) fun ms' hm => h ms' (List.mem_cons_of_mem _ hm)
    unfold checkBlockIdxSorts
    simp only [h1, h2, ih, unwrapOr, bind, Except.bind, pure, Except.pure]

/-- **The stage, over the true answers.** -/
theorem BlE.idxRun {B : BlE} {env env' : Env} {M : Name → List Nat → V} {s0 : Level} (hE : QHasT (qC es) (qT es) env') (hr : ∀ i, i < B.tys.length → (cvZ cv i).constsResolve env' = true) (hc : ∀ i, i < B.tys.length → (cvZ cv i).looseBVarsBounded 0 = true)
    (ho : ∀ i, i < B.tys.length → (openPisAtFvars (B.np + ns.getD i 0) (cvZ cv i) 0).isSome = true) (h : ∀ i, i < B.tys.length → IxOk env M es B ns cv s0 i) :
    checkBlockIdxSorts (semOps V env M s0) env' ((B.shc ns cv).withSort s0) (B.shc ns cv).members = .ok () := by
  refine idxSorts_ok fun ms hm => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
  have hi := List.mem_range.1 hi
  obtain ⟨⟨fvs, r⟩, e⟩ := Option.isSome_iff_exists.1 (ho i hi)
  exact ⟨fvs, r, e, h i hi env' fvs r hE (hr i hi) (hc i hi) e⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ind_block_idx_sorts`.** -/
theorem Kx.Phw.idxSorts {x : Kx V G g0 s} (h : x.Phw pl B ns F cv p cap es b) (hq : QlK s.mem) (Y : Gy G) {s0 : Level} (hs : x.Lv (s.mem 292057776224) s0) :
    wp (Nm.l_ind_block_idx_sorts C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top QsW y ∧ y.Phw pl B ns F cv p cap es b ∧ QlK s'.mem ∧ ∀ m, y.P m → x.P m ∧ ∀ i, i < B.tys.length → IxOk G.env m.M es B ns cv s0 i) X s := by
  have hnt := h.ph.tab.ntl
  have hnp := h.ph.tab.npl
  have hcl := h.ph.cvl
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have cvE : ∀ {i} (hi : i < B.tys.length), cv[i]'(hcl ▸ hi) = cvZ cv i := fun {i} hi => getDE _
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have qlk : ∀ {s1 s2 : St σ} {y : Kx V G g0 s1} {z : Kx V G g0 s2} {k : Nat}, QlK s1.mem → y.Le k QsW z → QlK s2.mem := fun hy hl => hy.no hl fun q hq => ⟨fun e => by subst e; revert hq; unfold QsW; decide, fun e => by subst e; revert hq; unfold QsW; decide, fun e => hq.phw.1 (.inr (.inl e))⟩
  dsimp only [Nm.l_ind_block_idx_sorts, Nm.s_ind_block_idx_sorts]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.tab.nt)) (wp_ev ((dm _ _ (by decide)).trans (congrArg some h.ph.tab.np)) (wp_retS (wp_seqS ?_)))
  refine wp_count (a := 0) (b := 2) (n := B.tys.length) (by omega) (fun i vs s2 => i ≤ B.tys.length ∧ ∃ y : Kx V G g0 s2, vs = [nw i, nw B.np, nw B.tys.length] ∧ x.Le x.top QsW y ∧ QlK s2.mem ∧
      ∀ m, y.P m → x.P m ∧ ∀ i', i' < i → IxOk G.env m.M es B ns cv s0 i')
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0)
    ⟨Nat.zero_le _, x, rfl, .refl _, hq, fun m hm => ⟨hm, fun _ q => absurd q (Nat.not_lt_zero _)⟩⟩
  · rintro i vs s2 hi ⟨-, y, rfl, y1, y2, y3⟩
    have hy := h.le y1 fun q z => z.phw
    have hil := h.ph.il i hi
    refine wp_ev (hy.ph.ix i hi) (wp_popS (wp_seqS (wp_ite (fun e => ?_) fun e => ?_)))
    · -- no index
      have e : ns.getD i 0 = 0 := (nwZ (by omega)).1 e
      refine wp_pure ?_
      show wp _ _ _ _
      refine wp_pure ⟨hi, y.dec, by show [nw i + 1, _, _] = _; rw [e1], y1.trans (y.le_dec (k := y.top)) y1.top, y2, fun m hm => ⟨(y3 m hm).1, fun i' hi' => ?_⟩⟩
      by_cases c : i' = i
      · subst c
        intro env' fvs r _ _ _ _
        rw [e]; rfl
      · exact (y3 m hm).2 i' (by omega)
    · have hlt : B.np + ns.getD i 0 + 1 < 2 ^ 32 := by omega
      show wp (PM.call (Nm.l_xalloc C ((nw B.np + nw (ns.getD i 0) + 1) <<< (2 : Nat))) _ _) _ _ _
      rw [nwA, e1]
      have yd : y.Le y.top NoW y.dec.dec := y.le_dec.trans y.dec.le_dec (Nat.le_refl _)
      refine wp_call ((y.dec.dec.room hlt).imp (fun fv s3 ⟨z, z1, z2, z3⟩ => ?_) fun _ _ _ q => wp_throw q)
      have yz : y.Le y.top NoW z := yd.trans z1 (Nat.le_refl _)
      have hz := hy.no yz
      obtain ⟨t, t1, t2⟩ := hz.ph.cv i (hcl ▸ hi)
      rw [cvE hi] at t2
      refine wp_ev t1 (wp_popS ?_)
      show wp (PM.call (Fd C Nm.prog _ [nw B.np + nw (ns.getD i 0), t, 0, fv]) _ _) _ _ _
      rw [Fd_ix_open_pis G.hctx, nwA]
      obtain ⟨m1, m2, m3⟩ := z3
      have hb : y.top % 8 = 0 := y.t8
      have z2 : fv.toNat = y.top := z2
      refine wp_call ((z.dec.openPis (n := B.np + ns.getD i 0) (i := 0) (by omega) (by omega) ((z.le_dec (k := 0) (Z := NoW)).den t2) (out := fv) ⟨m1, m2, by show _ ≤ z.top; omega⟩ (k := y.top) (by omega)).imp (fun cur s4 ⟨l, l1, l2⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun cur0 => ?_) fun _ _ _ q => wp_throw q)
      obtain ⟨xv, xr, l3, l4, l5, l6⟩ := (l2.resolve_left fun q => cur0 q.1).2
      have yl : y.Le y.top NoW l := (yz.trans z.le_dec (Nat.le_refl _)).trans l1 (Nat.le_refl _)
      have hl := hy.no yl
      have hlq : QlK s4.mem := y2.no yl fun _ q => q.elim
      have hs0 : l.Lv (s4.mem 292057776224) s0 := by
        rw [yl.ps _ (by unfold Pst; decide) fun q => q.elim, y1.ps _ (by unfold Pst; decide) (by unfold QsW; decide)]
        exact yl.lv (y1.lv hs)
      refine wp_ev (dm _ _ (by decide)) (wp_popS ?_)
      obtain ⟨Lp, hB⟩ := (hl.no l.le_dec).ph.qb (hlq.no (l.le_dec (k := 0) (Z := NoW)) fun _ q => q.elim)
      have hxl : (xv.drop B.np).length = ns.getD i 0 := by rw [List.length_drop, l4]; omega
      have hxv : ∀ (k : Nat) (t : Expr), xv[k]? = some t → ∃ T, t = Expr.fvar (0 + k) T := (ConLeche.Model.openPisAtFvars_vars _ l3).2
      have ld : l.Le l.top NoW l.dec := l.le_dec
      show wp (PM.call (Fd C Nm.prog _ [1, 0, s4.mem 292057776224, fv + nw B.np <<< (2 : Nat), nw (ns.getD i 0), 0, nw (([] : List Expr).length)]) _ _) _ _ _
      rw [Fd_fieldSorts G.hctx, ← hxl]
      refine wp_call ((l.dec.fieldSorts Y hB (iw := 1) (lw := 0) (isp := true) (lg := false) (is := []) (idx := 0) (by decide) (by decide) (ld.lv hs0) (ld.ts (l6.drop (by omega)) (Nat.le_refl _)) (by omega) (fun t ht => ?_)
        ⟨[], fun j hj => absurd hj (Nat.not_lt_zero _), rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ (by decide)).imp (fun _ s5 ⟨f, f3, f4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem (List.mem_of_mem_drop ht)
        exact ⟨_, hxv k t hk⟩
      dsimp only [popQ, seqQ, List.tail]
      have lf : l.Le l.top QsW f := ld.no.trans f3 l.dec.top.le_refl
      have yf : y.Le y.top QsW f := yl.no.trans lf yl.top
      refine wp_pure ⟨hi, f, by show [nw i + 1, _, _] = _; rw [e1], y1.trans yf y1.top, qlk hlq lf, fun m hm => ?_⟩
      obtain ⟨b1, b2⟩ := f4 m hm
      obtain ⟨b3, b4⟩ := y3 m (yl.p m b1)
      refine ⟨b3, fun i' hi' => ?_⟩
      by_cases c : i' = i
      · subst c
        intro env' fvs r hE hT hc ho
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (l3.symm.trans ho))
        have t3 := (NM.Blk.openPis_res l3 hT).1
        have t5 := (ConLeche.Verify.openPisAtFvars_bounded _ l3 hc).2
        rw [← hxl]
        refine b2.run hE (fun j hj => ?_) (fun t ht => (t3 t (List.mem_of_mem_drop ht)).2) fun t ht => t5 t (List.mem_of_mem_drop ht)
        rw [List.length_drop] at hj
        obtain ⟨U, hU⟩ := hxv (B.np + j) _ (List.getElem?_eq_getElem (by omega))
        exact ⟨U, by rw [List.getElem_drop, hU, Nat.zero_add]⟩
      · exact b4 i' (by omega)
  · rintro vs s2 ⟨-, y, rfl, y1, y2, y3⟩
    exact wp_pure ⟨y, y1, h.le y1 fun q z => z.phw, y2, y3⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Phw.idxSorts
#print axioms ConPanqueque.Lift.Front.BlE.idxRun
