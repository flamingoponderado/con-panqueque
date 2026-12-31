import ConPanqueque.Lift.Trial.BkJk
import ConLeche.Verify.Inductives.GenK53Rename

/-!
# Trial: the fields at every node

**`Kx.ccField`** (`ind_cc_field`: one recursive field at one recorded node), **`Kx.ccAgree`** (`ind_cc_agree` accepts only if `classFieldsAgree` does).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_cc_field (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 99, 95, 102, 105, 101, 108, 100]) [a, b, c, d] = Nm.l_ind_cc_field C a b c d := by unfold Fd; rw [Nm.F_ind_cc_field hctx]; rfl

/-- `targetK53` accepts, whatever the operations are, at a class like `M` over `tv`. -/
def K5 (names : List Name) (tv : List Expr) (M : TargetMajor) (tele : List Expr) (maj f : Expr) : Prop :=
  ∀ (ops : CheckerOps CheckM) (env : Env) (p : BlockShape) (fts : List Expr) (Mc : TargetMajor), p.memberNames = names → Mc.pfvs = tv → Mc.nPc = M.nPc → Mc.lvls = M.lvls → Mc.ds = M.ds → targetK53 ops env p fts Mc tele maj f = .ok true

/-- The field with the type `T`, of the kind `k`, agrees with the node of the type `ty`. -/
def FdP (names : List Name) (tv : List Expr) (Ms : List TargetMajor) (fvs : List Expr) (T ty : Expr) (j : Nat) : ClassField → Prop
  | .ordinary => True
  | .recursive t tele => ∃ tb leaf, T.stripPis tele = some (tb, leaf) ∧ classLeafAt (Ms.getD t default) leaf = true ∧ ∃ f, ((targetPiDomsWith fvs ty).getD [])[j]? = some f ∧ K5 names tv (Ms.getD t default) tb leaf f

theorem FdP.ok {names : List Name} {tv : List Expr} {Ms Ns : List TargetMajor} {fvs : List Expr} {T : Expr} {j : Nat} {k : ClassField} {E : List NestCtorNf} (hE : E ≠ []) (h : ∀ e ∈ E, FdP names tv Ms fvs T e.ty j k)
    (hT : (fvs.getD j default).fvarTypeD = T) (hN : ∀ t, (Ns.getD t default).ind = (Ms.getD t default).ind ∧ (Ns.getD t default).nPc = (Ms.getD t default).nPc ∧ (Ns.getD t default).lvls = (Ms.getD t default).lvls ∧ (Ns.getD t default).ds = (Ms.getD t default).ds)
    (hv : ∀ t tele, k = .recursive t tele → (Ns.getD t default).pfvs = tv) (ops : CheckerOps CheckM) (env : Env) (p : BlockShape) (fts : List Expr) (hp : p.memberNames = names) : FldOk ops env p fts Ns fvs E j k := by
  cases k with
  | ordinary => trivial
  | recursive t tele =>
    obtain ⟨e0, es, rfl⟩ := List.exists_cons_of_ne_nil hE
    obtain ⟨tb, leaf, h1, h2, -⟩ := h e0 (.head _)
    obtain ⟨n1, n2, n3, n4⟩ := hN t
    refine ⟨tb, leaf, by rw [hT]; exact h1, ?_, fun e he => ?_⟩
    · unfold classLeafAt at h2 ⊢; rw [n1]; exact h2
    · obtain ⟨tb', leaf', h1', -, f, g1, g2⟩ := h e he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans h1'))
      exact ⟨f, g1, g2 ops env p fts _ hp (hv t tele rfl) n2 n3 n4⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **What the recursor stage reads of the block.** -/
structure Kx.RcS (x : Kx V G g0 s) (names : List Name) (tv : List Expr) (Ms : List TargetMajor) (js : List Nat) : Prop where
  s0 : x.S0
  im : x.Mem names
  nm : ∃ pn, s.mem 292057776272 = pn ∧ x.Nm0 pn names
  k : s.mem 292057776128 = nw names.length
  ms : ∃ hi n, x.MsT (s.mem 292057776472) hi n Ms js
  pr : x.Ts (s.mem 292057776280) tv
  pb : x.Buf (s.mem 292057776280) tv.length
  np : s.mem 292057776168 = nw tv.length
  nl : tv.length < 2 ^ 32

theorem Kx.RcS.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {names : List Name} {tv : List Expr} {Ms : List TargetMajor} {js : List Nat} (h : x.RcS names tv Ms js) {Z : W → Prop} (hl : x.Le x.top Z y) (h1 : ∀ q, Z q → ¬ ImW q) (h2 : ¬ Z 68719478616)
    (h3 : ∀ q : W, 292057776128 ≤ q.toNat → q.toNat < 292057776480 → ¬ Z q) : y.RcS names tv Ms js := by
  have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776480 → s'.mem q = s.mem q := fun q hq => hl.ps _ (by unfold Pst; omega) (h3 q hq.1 hq.2)
  obtain ⟨a1, a2, ⟨pn, a3, a4⟩, a5, ⟨hi, n, a6⟩, a7, a8, a9, a10⟩ := h
  exact ⟨hl.s0 h2 a1, hl.mem a2 h1, ⟨pn, (c _ (by decide)).trans a3, hl.nm0 a4 (Nat.le_refl _)⟩, (c _ (by decide)).trans a5, ⟨hi, n, by rw [c _ (by decide)]; exact hl.msT (Nat.le_refl _) a6⟩, by rw [c _ (by decide)]; exact hl.ts a7 (Nat.le_refl _),
    by rw [c _ (by decide)]; exact ⟨a8.1, a8.2.1, Nat.le_trans a8.2.2 hl.top⟩, (c _ (by decide)).trans a9, a10⟩

theorem Kx.RcS.no {x : Kx V G g0 s} {y : Kx V G g0 s'} {names : List Name} {tv : List Expr} {Ms : List TargetMajor} {js : List Nat} (h : x.RcS names tv Ms js) (hl : x.Le x.top NoW y) : y.RcS names tv Ms js := h.move hl noImW (fun q => q) fun _ _ _ q => q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_cc_field`.** -/
theorem Kx.ccField (x : Kx V G g0 s) {names : List Name} {tv : List Expr} {Ms : List TargetMajor} {js : List Nat} (hR : x.RcS names tv Ms js) {t : Nat} (ht : t < Ms.length) {n : Nat} (hn : n < 2 ^ 32) {ty f : W} {T Fe : Expr} (h1 : x.D ty T) (h2 : x.D f Fe) :
    wp (Nm.l_ind_cc_field C (nw t) (nw n) ty f) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ ∃ tb leaf, T.stripPis n = some (tb, leaf) ∧ classLeafAt Ms[t] leaf = true ∧ K5 names tv Ms[t] tb leaf Fe) X s := by
  have hx := x.th; have x8 := x.t8
  dsimp only [Nm.l_ind_cc_field, Nm.s_ind_cc_field]
  refine wp_retS (wp_call ((x.dec.room1 hn).imp (fun q s1 ⟨y1, a1, a2, a3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q))
  have l1 : x.Le x.top NoW y1 := x.le_dec.trans a1 (Nat.le_refl _)
  have a2 : q.toNat = x.top := a2
  refine wp_call ((y1.dec.strip bdrPi hn ((y1.le_dec (k := 0) (Z := NoW)).den (l1.den h1)) (.inr ⟨a3.1, a3.2.1, by have := a3.2.2; show _ ≤ y1.top; omega⟩) (k := x.top) (.inr (by omega))).imp (fun w s2 ⟨y2, b1, b2, b3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have l2 : x.Le x.top NoW y2 := (l1.trans ((y1.le_dec (k := x.top) (Z := NoW)).trans b1 (Nat.le_refl _)) (Nat.le_refl _))
  refine wp_ite (fun w0 => wp_throw (G.hE _ _)) fun w0 => wp_popS (wp_seqS ?_)
  obtain ⟨-, tb, leaf, r1, r2, r3, r4⟩ := b3.resolve_left fun h => w0 h.1
  have r4 := r4 fun h => by have := congrArg BitVec.toNat h; rw [a2] at this; have : (0 : W).toNat = 0 := rfl; have := a3.2.1; omega
  refine y2.callR (y2.dec.fn ((y2.le_dec (k := 0) (Z := NoW)).den r3)) fun f1 s4 y4 e1 e2 e3 d2 => ?_
  have d2 : y2.D f1 leaf.getAppFn := d2
  have l4 := l2.trans (e1 x.top NoW) (Nat.le_refl _)
  obtain ⟨tg, w0a, w0b, g1, g2, g3, g4⟩ := y4.vConst ((e1 0 NoW).den d2)
  refine wp_ev (by exact g1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun ht3 => wp_ev (by exact g2) ?_)
  obtain ⟨-, I, us', i1, i2, -⟩ := g4.resolve_right fun h => h.1 (Classical.not_not.1 ht3)
  obtain ⟨hi, nn, hM⟩ := hR.ms
  obtain ⟨t1, -⟩ := hM.wd l4 (Nat.le_refl _) ht
  obtain ⟨⟨nw1, u1, u2⟩, -⟩ := hM.2.2.2.2.2 t ht
  refine wp_ev ((Kx.dm y4 _ _ (by decide)).trans (congrArg some (l4.ps 292057776472 (by unfold Pst; decide) id))) (wp_ev ((t1 0 (by decide) (by decide)).trans u1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun hne => wp_pure ?_))
  obtain rfl : I = Ms[t].ind := (y4.nm_iff i2 (l4.nm u2)).1 (Classical.not_not.1 hne)
  show wp _ _ _ _
  have hR4 := hR.no (l4.trans (y4.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _))
  obtain ⟨p1, p2, ⟨pn, p3, p4⟩, p5, ⟨hi', nn', p6⟩, p7, p8, p9, p10⟩ := hR4
  show wp (PM.call (Fd C Nm.prog _ [nw t, q, nw n, w, f]) _ _) _ _ _
  rw [Fd_ind_k53 G.hctx, ← r2]
  have ts4 : y4.Ts q tb := (e1 y2.top NoW).ts r4 (Nat.le_refl _)
  have yd := y4.le_dec (k := y4.top) (Z := NoW)
  refine wp_call ((y4.dec.k53 p1 p2 p3 p4 p5 p6 ht p7 p8 p9 p10 (yd.ts ts4 (Nat.le_refl _)) (by omega) (yd.den ((e1 0 NoW).den r3)) (yd.den (l4.den h2))).imp (fun w5 s5 ⟨y5, c1, c2⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w5' => wp_pure ⟨y5, (l4.trans (y4.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)).trans (c1.mono l4.top fun _ h => h) (Nat.le_refl _), tb, leaf, r2 ▸ r1, ?_, c2 w5'⟩
  unfold classLeafAt; rw [i1]; exact beq_self_eq_true _

theorem fvL_dom {ds : List (Nat × Expr)} : (fvL ds).map Expr.fvarTypeD = ds.map (·.2) := by unfold fvL; rw [List.map_map]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- The domains of the node `i` of the class, at the first one's variables. -/
theorem Kx.ccDoms (x : Kx V G g0 s) {ds : List (Nat × Expr)} (hn : ds.length < 2 ^ 31) {fp : W} (hf : x.Ts fp (fvL ds)) {L : List Nat} {ep : W} (hE : x.Wa ep L.length fun j => nw (L.getD j 0)) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (hW : x.Wks H st l t)
    (hL : ∀ i ∈ L, i < st.ctorNfs.size) {d0 : Nat} {R : Expr} (hop : ∀ i0, L[0]? = some i0 → openPisAtFvars ds.length (st.ctorNfs.toList.getD i0 default).ty d0 = some (fvL ds, R)) {e : Nat} (he : e < L.length) {l0 : List W} {κ : List W → PM σ SR} {Q : SR → St σ → Prop} (hl0 : l0.getD 1 0 = ep)
    (hQ : ∀ s2 (y : Kx V G g0 s2) (w : W) (D : List Expr), x.Le x.top NoW y → D.length = ds.length → targetPiDomsWith (fvL ds) (st.ctorNfs.toList.getD L[e] default).ty = some D → y.Ts w D → wp (κ (w :: nw e :: fp :: nw ds.length :: l0)) Q X s2) :
    wp ((if (nw e :: fp :: nw ds.length :: l0).getD 0 0 = 0 then (Nm.l_ix_fv_types C ((nw e :: fp :: nw ds.length :: l0).getD 1 0) ((nw e :: fp :: nw ds.length :: l0).getD 2 0)).call (fun w => PM.pure (SR.norm (w :: (nw e :: fp :: nw ds.length :: l0)))) PM.throw
      else ((Nm.l_xalloc C (((nw e :: fp :: nw ds.length :: l0).getD 2 0 + 1) <<< (2 : Nat))).call (fun w => PM.pure (SR.norm (w :: (nw e :: fp :: nw ds.length :: l0)))) PM.throw).seqS fun x => PM.ev (fun s => ld32 C s.mem (x.getD 5 0 + x.getD 1 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (293198626816 + y <<< (5 : Nat) + 20)) fun y =>
        (Fd C Nm.prog (nm [105, 120, 95, 105, 110, 115, 116, 95, 112, 105, 115]) [x.getD 3 0, y, x.getD 2 0, x.getD 0 0]).call (fun w => if w = 0 then PM.throw (nm [69, 114, 114]) 18 else PM.pure (SR.norm x)) PM.throw).seqS κ) Q X s := by
  have hx := x.th; have x8 := x.t8
  have hLl : L.length < 2 ^ 32 := by have := hE.bf.2.1; have := hE.bf.2.2; omega
  have hi := hL L[e] (List.getElem_mem he)
  have hN := hW.nl
  refine wp_seqS (wp_ite (fun e0 => ?_) fun e0 => ?_)
  · have e0 : nw e = nw 0 := e0
    obtain rfl : e = 0 := nw_inj (a := e) (b := 0) (by omega) (by decide) e0
    refine x.call (x.dec.fvTypes (ds := ds) ((x.le_dec (k := x.top) (Z := NoW)).ts hf (Nat.le_refl _)) (by omega)) fun w s2 y y1 y2 => wp_pure ?_
    exact hQ _ y w _ y1 (List.length_map _) ((openPisAtFvars_targetPiDomsWith (hop _ (List.getElem?_eq_getElem he))).trans (congrArg some fvL_dom)) y2
  · refine wp_seqS (wp_call ((x.dec.room1 (n := ds.length) (by omega)).imp (fun q s1 ⟨y1, a1, a2, a3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q))
    have l1 : x.Le x.top NoW y1 := x.le_dec.trans a1 (Nat.le_refl _)
    have a2 : q.toNat = x.top := a2
    show wp _ _ _ _
    obtain ⟨-, -, -, tw, -, -, -, -, -, -, -, f7, f8, -⟩ := hW.nf L[e] hi
    have an := nfA_nat (i := L[e]) (by omega)
    have a20 : (nfA L[e] + 20).toNat = 293198626816 + 32 * L[e] + 20 := by rw [BitVec.toNat_add, an, show (20 : W).toNat = 20 from rfl]; omega
    have v1 := (l1.wa hE (Nat.le_refl _)).2 e he
    rw [show L.getD e 0 = L[e] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; rfl] at v1
    refine wp_ev (a := nw L[e]) (by show ld32 C s1.mem (l0.getD 1 0 + _) = _; rw [hl0]; exact v1) (wp_ev (a := tw) (by exact (l1.half (a := nfA L[e] + 20) (by omega) (by omega) fun _ q => q.elim).trans f7) ?_)
    show wp (PM.call (Fd C Nm.prog _ [nw ds.length, tw, fp, q]) _ _) _ _ _
    rw [Fd_ix_inst_pis G.hctx, show ds.length = (fvL ds).length from fvL_len.symm]
    have hfB := hf
    have hdj : ∀ i j, i < (fvL ds).length → j < (fvL ds).length → ad4 fp i ≠ ad4 q j := fun i j h1 h2 h => by
      obtain ⟨ws, w1, w2⟩ := hf
      have hw := w2.1
      obtain ⟨⟨b1, b2, b3⟩, -⟩ := w1 i (by omega)
      have := a3.2.2; have := y1.th
      have n1 := ad4_toNat (p := fp) (i := i) (by omega)
      have n2 := ad4_toNat (p := q) (i := j) (by rw [fvL_len] at h2; omega)
      have := congrArg BitVec.toNat h; omega
    refine wp_call ((y1.dec.instPis (as := fvL ds) (T := (st.ctorNfs.toList.getD L[e] default).ty) (by rw [fvL_len]; omega) (fun a ha => ?_) (N := tw) ?_ ((l1.trans (y1.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)).ts hf (Nat.le_refl _)) (.inr ⟨a3.1, a3.2.1, by have := a3.2.2; rw [fvL_len]; show _ ≤ y1.top; omega⟩) (fun _ => hdj) (k := x.top) (.inr (by omega)) l1.top).imp (fun w s3 ⟨z, z1, z2⟩ => ?_) fun _ _ _ q => wp_throw q)
    · obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha; rfl
    · rw [show st.ctorNfs.toList.getD L[e] default = st.ctorNfs[L[e]] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]; rfl]
      exact (l1.trans (y1.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)).den f8
    refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => wp_pure ?_
    obtain ⟨-, D, B, c1, c2, c3, c4⟩ := z2.resolve_left fun h => w0 h.1
    show wp _ _ _ _
    rw [fvL_len]
    exact hQ _ z q D ((l1.trans (y1.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)).trans z1 (Nat.le_refl _)) (c2.trans fvL_len) (by rw [instMax_doms, c1]; rfl) (c4 fun h => by have := congrArg BitVec.toNat h; rw [a2] at this; have : (0 : W).toNat = 0 := rfl; have := a3.2.1; omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_cc_agree`.** -/
theorem Kx.ccAgree (x : Kx V G g0 s) {names : List Name} {tv : List Expr} {Ms : List TargetMajor} {js : List Nat} (hR : x.RcS names tv Ms js) {ks : List ClassField} {kp : W} (hK : x.KdA kp ks) {ds : List (Nat × Expr)} (hl : ks.length = ds.length) (hn : ds.length < 2 ^ 31) {fp : W} (hf : x.Ts fp (fvL ds))
    {L : List Nat} {ep : W} (hE : x.Wa ep L.length fun j => nw (L.getD j 0)) {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (hW : x.Wks H st l t) (hL : ∀ i ∈ L, i < st.ctorNfs.size)
    {d0 : Nat} {R : Expr} (hop : ∀ i0, L[0]? = some i0 → openPisAtFvars ds.length (st.ctorNfs.toList.getD i0 default).ty d0 = some (fvL ds, R)) (hkt : ∀ j (h : j < ks.length), ∀ t n, ks[j] = .recursive t n → t < Ms.length) :
    wp (Nm.l_ind_cc_agree C fp (nw ds.length) kp ep (nw L.length)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ ∀ i ∈ L, ∀ j (h : j < ds.length) (h' : j < ks.length), FdP names tv Ms (fvL ds) ds[j].2 (st.ctorNfs.toList.getD i default).ty j ks[j]) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hx := x.th
  have hLl : L.length < 2 ^ 32 := by have := hE.bf.2.1; have := hE.bf.2.2; omega
  dsimp only [Nm.l_ind_cc_agree, Nm.s_ind_cc_agree]
  refine wp_retS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 5) (n := L.length) hLl (fun e vs s5 => e ≤ L.length ∧ vs = [nw e, fp, nw ds.length, kp, ep, nw L.length] ∧ (∃ y : Kx V G g0 s5, x.Le x.top NoW y) ∧ ∀ e' (h : e' < L.length), e' < e → ∀ j (h : j < ds.length) (h' : j < ks.length), FdP names tv Ms (fvL ds) ds[j].2 (st.ctorNfs.toList.getD L[e'] default).ty j ks[j])
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨x, .refl _⟩, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, ⟨y, y1⟩, y2⟩
    refine wp_pure ⟨y, y1, fun i hi => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.1 hi
    exact y2 e he he
  rintro e vs s5 he ⟨-, rfl, ⟨y, y1⟩, y2⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := NoW)) y1.top
  refine wp_popS (y.dec.ccDoms hn (xd.ts hf (Nat.le_refl _)) (xd.wa hE (Nat.le_refl _)) (hW.no xd (Nat.le_refl _)) hL hop he (l0 := [kp, ep, nw L.length]) rfl fun s6 z w D z1 z2 z3 z4 => ?_)
  show wp _ _ _ _
  have xz := xd.trans z1 xd.top
  refine wp_popS (wp_seqS ?_)
  refine wp_count (a := 0) (b := 4) (n := ds.length) (by omega) (fun j vs s7 => j ≤ ds.length ∧ vs = [nw j, w, nw e, fp, nw ds.length, kp, ep, nw L.length] ∧ (∃ y : Kx V G g0 s7, z.Le z.top NoW y) ∧ ∀ i (h : i < ds.length) (h' : i < ks.length), i < j → FdP names tv Ms (fvL ds) ds[i].2 (st.ctorNfs.toList.getD L[e] default).ty i ks[i])
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨z, .refl _⟩, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s7 ⟨-, rfl, ⟨u, u1⟩, u2⟩
    show wp _ _ _ _
    refine wp_pure ⟨he, by rw [← e1]; rfl, ⟨u, xz.trans u1 xz.top⟩, fun e' h' h'' j h3 h4 => ?_⟩
    by_cases hee : e' = e
    · subst hee; exact u2 j h3 h4 h3
    · exact y2 e' h' (by omega) j h3 h4
  rintro j vs s7 hj ⟨-, rfl, ⟨u, u1⟩, u2⟩
  have hjk : j < ks.length := hl ▸ hj
  have zu := u1.trans (u.le_dec (k := u.top) (Z := NoW)) u1.top
  have xu := xz.trans zu xz.top
  obtain ⟨f, f1, f2⟩ := hK
  obtain ⟨g1, g2, g3, g4⟩ := f2 j hjk
  have f1 := (xu.wa f1 (Nat.le_refl _)).2
  obtain ⟨a1, a2⟩ := ad8 (p := kp) (i := j) (by omega)
  have v1 := f1 (2 * j) (by omega)
  have v2 := f1 (2 * j + 1) (by omega)
  rw [← a1, g1] at v1
  rw [← a2, g2] at v2
  have next : FdP names tv Ms (fvL ds) ds[j].2 (st.ctorNfs.toList.getD L[e] default).ty j ks[j] → ∀ i (h : i < ds.length) (h' : i < ks.length), i < j + 1 → FdP names tv Ms (fvL ds) ds[i].2 (st.ctorNfs.toList.getD L[e] default).ty i ks[i] := fun h i h1 h2 h3 => by
    by_cases hij : i = j
    · subst hij; exact h
    · exact u2 i h1 h2 (by omega)
  refine wp_ev (by exact v1) (wp_popS (wp_seqS (wp_ite (fun k0 => wp_pure ?_) fun k0 => ?_)))
  · show wp _ _ _ _
    have k0 := nw_inj (a := kdC ks[j]) (b := 0) g3 (by decide) k0
    refine wp_pure ⟨hj, by rw [← e1]; rfl, ⟨u.dec, zu⟩, next ?_⟩
    generalize ks[j] = k at *
    cases k with
    | ordinary => trivial
    | recursive t n => exact absurd k0 (Nat.succ_ne_zero _)
  · obtain ⟨tc, n, hkj⟩ : ∃ tc n, ks[j] = .recursive tc n := by
      generalize ks[j] = k at *
      cases k with
      | ordinary => exact absurd rfl k0
      | recursive t n => exact ⟨t, n, rfl⟩
    have htc := hkt j hjk tc n hkj
    rw [hkj] at g3 g4 v2 next ⊢
    have hjf : j < (fvL ds).length := by rw [fvL_len]; exact hj
    obtain ⟨vf, w1, w2⟩ := (xu.ts hf (Nat.le_refl _)).ld hjf
    rw [fvL_get hj] at w2
    obtain ⟨tn, w3, w4⟩ := w2.fvT
    obtain ⟨dn, w5, w6⟩ := (zu.ts z4 (Nat.le_refl _)).ld (j := j) (z2 ▸ hj)
    refine wp_ev (by exact v2) (wp_ev (by exact w1) (wp_ev (by exact w3) (wp_ev (by exact w5) ?_)))
    show wp (PM.call (Fd C Nm.prog _ [nw (tc + 1) - 1, nw n, tn, dn]) _ _) _ _ _
    rw [Fd_ind_cc_field G.hctx, show nw (tc + 1) - 1 = nw tc by rw [← e1]; exact BitVec.add_sub_cancel ..]
    have ud := u.dec.le_dec (k := u.dec.top) (Z := NoW)
    have xud := xu.trans ud xu.top
    refine wp_call ((u.dec.dec.ccField (hR.no xud) htc g4 (ud.den w4) (ud.den w6)).imp (fun _ s8 ⟨o, o1, tb, leaf, o2, o3, o4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    show wp _ _ _ _
    have eM : Ms.getD tc default = Ms[tc] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htc]; rfl
    refine wp_pure ⟨hj, by rw [← e1]; rfl, ⟨o, (zu.trans ud zu.top).trans o1 (zu.trans ud zu.top).top⟩, next ⟨tb, leaf, o2, eM ▸ o3, D[j]'(z2 ▸ hj), ?_, eM ▸ o4⟩⟩
    rw [z3]; exact List.getElem?_eq_getElem _

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.ccField
#print axioms ConPanqueque.Lift.Front.Kx.ccAgree
