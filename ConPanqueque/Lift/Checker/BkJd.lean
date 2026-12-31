import ConPanqueque.Lift.Checker.BkJc

/-!
# the entries of the classes

**`Kx.clsMarks`** (`ind_class_marks`), **`Kx.clsNfs`** (`ind_class_nfs`: a class's entries are `targetMajorNfs`), **`Kx.clssNfs`** (`ind_classes_nfs` is `classesNfs`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_class_match (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e f : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 108, 97, 115, 115, 95, 109, 97, 116, 99, 104]) [a, b, c, d, e, f] = Nm.l_ind_class_match C a b c d e f := by unfold Fd; rw [Nm.F_ind_class_match hctx]; rfl
theorem Fd_ind_class_nfs (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 108, 97, 115, 115, 95, 110, 102, 115]) [a] = Nm.l_ind_class_nfs C a := by unfold Fd; rw [Nm.F_ind_class_nfs hctx]; rfl

/-- The names of `l` are marked with `c + 1`. -/
def mk6 (F : Name → Nat → W) (c : Nat) (l : List Name) : Name → Nat → W := fun n t => if t = 6 ∧ n ∈ l then nw (c + 1) else F n t

theorem mk6_nil (F : Name → Nat → W) (c : Nat) : mk6 F c [] = F := by
  funext n t; unfold mk6; rw [ite_eq_right]; rintro ⟨-, h⟩; exact nomatch h

theorem mk6_snoc (F : Name → Nat → W) (c : Nat) (l : List Name) (n : Name) : imSet (mk6 F c l) n 6 (nw (c + 1)) = mk6 F c (l ++ [n]) := by
  funext n' t; unfold imSet mk6
  by_cases h : t = 6
  · by_cases e : n' = n
    · rw [ite_eq_left ⟨e, h⟩, ite_eq_left ⟨h, List.mem_append_right _ (List.mem_singleton.2 e)⟩]
    · rw [ite_eq_right fun q => e q.1]
      by_cases m : n' ∈ l
      · rw [ite_eq_left ⟨h, m⟩, ite_eq_left ⟨h, List.mem_append_left _ m⟩]
      · rw [ite_eq_right fun q => m q.2, ite_eq_right fun q => (List.mem_append.1 q.2).elim m fun q => e (List.mem_singleton.1 q)]
  · rw [ite_eq_right fun q => h q.2, ite_eq_right fun q => h q.1, ite_eq_right fun q => h q.1]

/-- What `ind_class_nfs` writes, for the class `c`. -/
def CxQ (c : Nat) (q : W) : Prop := 293668388864 + 32 * c ≤ q.toNat ∧ q.toNat < 293668388864 + 32 * c + 16

def CxZ (c : Nat) (q : W) : Prop := ImW q ∨ CxQ c q

theorem CxZ.rs {c : Nat} (hc : c < 2 ^ 20) {q : W} (h : CxZ c q) : RsI q := h.elim .inr fun h => .inl (.inr (.inr (.inr (by unfold CxQ at h; omega))))

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem Kx.dm (_ : Kx V G g0 s) (m : W → W) (a : W) (h : 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0) : ld64 C m a = some (m a) := ld64_dom (G.hA _ h.2.2 (by omega) (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_class_marks`.** -/
theorem Kx.clsMarks (x : Kx V G g0 s) {F : Name → Nat → W} (him : x.Im F) {hi n : Nat} {Ms : List TargetMajor} {js : List Nat} (hM : x.MsT (s.mem 292057776472) hi n Ms js) {c : Nat} (hc : c < Ms.length) (hl : c < 2 ^ 20) :
    wp (Nm.l_ind_class_marks C (nw c)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top ImW y ∧ y.Im (mk6 F c (Ms[c].ctors.map (·.1.name)))) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have ht := x.th
  obtain ⟨r1, r2⟩ := hM.wd (.refl x : x.Le x.top NoW x) (Nat.le_refl _) hc
  have hs := hM.2.2.2.2.2 c hc
  obtain ⟨-, -, -, -, -, -, -, ⟨⟨-, d1, d2, d3⟩, d4⟩, ⟨n1, n2⟩, -⟩ := hs
  generalize hds : s.mem (msA (s.mem 292057776472) c + 32) = cd at *
  generalize Ms[c].ctors = l at *
  have ha := x.dm s.mem 292057776472 (by decide)
  dsimp only [Nm.l_ind_class_marks, Nm.s_ind_class_marks]
  refine wp_ev ha (wp_ev ((r2 32 (by decide) (by decide)).2.trans (congrArg some hds)) (wp_ev ha (wp_ev n1 (wp_retS (wp_seqS ?_)))))
  refine wp_count (a := 0) (b := 1) (n := l.length) (by omega) (fun i vs s5 => i ≤ l.length ∧ vs = [nw i, nw l.length, cd, nw c] ∧ ∃ y : Kx V G g0 s5, x.Le x.top ImW y ∧ y.Im (mk6 F c ((l.take i).map (·.1.name))))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, .refl _, by rw [List.take_zero, List.map_nil, mk6_nil]; exact him⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, y1, y2⟩
    rw [List.take_length] at y2
    exact wp_pure ⟨y, y1, y2⟩
  rintro i vs s5 hi' ⟨-, rfl, y, y1, y2⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := ImW)) y1.top
  have hd := (xd.dsc (Nat.le_refl _) d4 d1 d2 d3) i l[i] (List.getElem?_eq_getElem hi')
  obtain ⟨w, -, -, w1, w2, -⟩ := hd
  refine wp_ev (a := w) (by exact w1) (wp_seqS ?_)
  show wp (PM.call (Nm.l_ind_tput C w (nw 6) (nw c + 1)) _ _) _ _ _
  rw [e1]
  refine wp_call ((y.dec.dec.tput ((y.dec.le_dec (k := 0) (Z := NoW)).im ((y.le_dec (k := 0) (Z := NoW)).im y2 noImW) noImW) ((y.dec.le_dec (k := 0) (Z := NoW)).nm w2) (t := 6) (by decide) (by decide) (v := nw (c + 1)) (by rw [nw_toNat (by omega)]; omega)).imp (fun _ s6 ⟨z, z1, z2, z3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
  refine ⟨hi', by rw [← e1]; rfl, z, xd.trans (y.dec.le_dec.trans (z1 y.top) (Nat.le_refl _)) xd.top, ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append, List.map_singleton, ← mk6_snoc]
  exact z3

theorem nfE_mk {F : Name → Nat → W} {c : Nat} (hc : c < 2 ^ 20) (hF : ∀ n, (F n 6).toNat ≤ c) (M : TargetMajor) (n : Name) : mk6 F c (M.ctors.map (·.1.name)) n 6 = nw (c + 1) ↔ M.ctors.any (·.1.name == n) = true := by
  unfold mk6
  simp only [true_and, List.any_eq_true, beq_iff_eq, List.mem_map]
  constructor
  · intro h
    refine Classical.byContradiction fun q => ?_
    rw [ite_eq_right q] at h
    have := hF n; rw [h, nw_toNat (by omega)] at this; omega
  · intro h; exact ite_eq_left h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_class_nfs`.** -/
theorem Kx.clsNfs (x : Kx V G g0 s) {F : Name → Nat → W} (him : x.Im F) {hi n : Nat} {Ms : List TargetMajor} {js : List Nat} (hM : x.MsT (s.mem 292057776472) hi n Ms js) {c : Nat} (hc : c < Ms.length) (hl : c < 2 ^ 20) (hF : ∀ n, (F n 6).toNat ≤ c)
    {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (hK : x.Wks H st l t) {tv : List Expr} (hT : x.Ts (s.mem 292057776280) tv) (hB : x.Buf (s.mem 292057776280) tv.length) (hn : s.mem 292057776168 = nw tv.length) (hv : tv.length < 2 ^ 32) :
    wp (Nm.l_ind_class_nfs C (nw c)) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top (CxZ c) y ∧ y.Im (mk6 F c (Ms[c].ctors.map (·.1.name))) ∧ y.NfI c (nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size)) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_class_nfs, Nm.s_ind_class_nfs]
  refine wp_retS (wp_seqS (wp_call ((x.dec.clsMarks ((x.le_dec (k := 0) (Z := NoW)).im him noImW) ((x.le_dec (k := x.top) (Z := NoW)).msT (Nat.le_refl _) hM) hc hl).imp (fun _ s1 ⟨y, y1, y2⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have xy : x.Le x.top ImW y := x.le_dec.trans y1 (Nat.le_refl _)
  have hKy := hK.rs (xy.mono (Nat.le_refl _) fun _ => .inr)
  have hN := hKy.nl
  have nI : ∀ {q : W}, 292057776128 ≤ q.toNat ∧ q.toNat < 292058824704 → ¬ ImW q := fun h z => by have := ownIm z; omega
  have cy : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776696 → s1.mem q = s.mem q := fun q h => xy.ps _ (by unfold Pst; omega) (nI ⟨h.1, by omega⟩)
  have hMy : y.MsT (s1.mem 292057776472) hi n Ms js := by rw [cy _ (by decide)]; exact xy.msT (Nat.le_refl _) hM
  have hTy : y.Ts (s1.mem 292057776280) tv := by rw [cy _ (by decide)]; exact xy.ts hT (Nat.le_refl _)
  have hBy : y.Buf (s1.mem 292057776280) tv.length := by rw [cy _ (by decide)]; exact ⟨hB.1, hB.2.1, Nat.le_trans hB.2.2 xy.top⟩
  have hny := (cy 292057776168 (by decide)).trans hn
  clear hK hM hT hB hn
  generalize hNs : st.ctorNfs.size = N at *
  refine wp_ev ((y.dm s1.mem 292057776400 (by decide)).trans (congrArg some (hKy.nc.trans (congrArg nw hNs)))) (wp_popS ?_)
  refine wp_call ((y.dec.room1 (n := N) (by omega)).imp (fun w s2 ⟨z, z1, z2, z3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have z2 : w.toNat = y.top := z2
  have yz : y.Le y.top NoW z := y.le_dec.trans z1 (Nat.le_refl _)
  have w8 := y.t8
  have hw := z3
  have hzt := z.th
  have wk : w.toNat / 8 * 8 = y.top := by omega
  have M0 := hMy.2.2.2.2.2 c hc
  refine wp_popS (wp_seqS (wp_while (fun vs s5 => ∃ i, i ≤ N ∧ vs = [nw i, nw (nfIx tv st.ctorNfs.toList Ms[c] i).length, w, nw N, nw c] ∧ ∃ u : Kx V G g0 s5, y.Le y.top NoW u ∧ u.Buf w (N + 1) ∧
      ∀ j, j < (nfIx tv st.ctorNfs.toList Ms[c] i).length → ld32 C s5.mem (ad4 w j) = some (nw ((nfIx tv st.ctorNfs.toList Ms[c] i).getD j 0))) ?_ ⟨0, Nat.zero_le _, rfl, z, yz, z3, fun j hj => absurd hj (Nat.not_lt_zero _)⟩))
  rintro vs s5 ⟨i, i1, rfl, u, u1, u2, u3⟩
  have hlen := nfIx_len (tv := tv) (tbl := st.ctorNfs.toList) (M := Ms[c]) (n := i)
  have hxl := nfIx_lt (tv := tv) (tbl := st.ctorNfs.toList) (M := Ms[c]) (n := i)
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have hge : ¬ i < N := fun h => if1.1 q ((nw_ltI (by omega) (by omega)).2 h)
    obtain rfl : i = N := by omega
    show wp _ _ _ _
    generalize nfIx tv st.ctorNfs.toList Ms[c] i = ix at *
    have a0 := cxN_nat hl (o := 0) (by decide)
    have a8 := cxN_nat hl (o := 8) (by decide)
    rw [show cxN c + 0 = cxN c from BitVec.add_zero _] at a0
    have z0 : (0 : W).toNat = 0 := rfl
    have z8 : (8 : W).toNat = 8 := rfl
    have aa := align8_toNat (cxN c)
    obtain ⟨m1, m2, m3, m4, m5, v1, v2, v3⟩ := u.st32P (k := u.top) (a := cxN c) (nw ix.length) (by omega) (by omega) (by omega)
    refine wp_upd (by exact m2) ?_
    have h8 : (cxN c + 8).toNat % 8 = 0 := by omega
    have hnA : ¬ Arn (cxN c + 8) := by unfold Arn; omega
    obtain ⟨k1, t1, t2, t3, -⟩ := v1.st64 (Z := CxQ c) (k := v1.top) (v := w) h8 (by unfold Pln Cel BvW; omega) hnA (fun _ => by unfold CxQ; omega)
    refine wp_upd (by exact k1) (wp_pure ?_)
    have uv : u.Le u.top (CxQ c) v1 := v2.mono (Nat.le_refl _) fun q hq => by subst hq; unfold CxQ; omega
    have ut := uv.trans t2 uv.top
    have hne : align8 (cxN c) ≠ cxN c + 8 := fun e => by have := congrArg BitVec.toNat e; omega
    have yt : y.Le y.top (CxQ c) t1 := (u1.mono (Nat.le_refl _) fun _ q => q.elim).trans ut u1.top
    refine ⟨t1, (xy.mono (Nat.le_refl _) fun _ => .inl).trans (yt.mono (Nat.le_refl _) fun _ => .inr) xy.top, yt.im y2 fun q hq hi' => by have := ownIm hi'; unfold CxQ at hq; omega, ?_, by omega, ?_⟩
    · show ld32 C (upd1 m1 (cxN c + 8) w) (cxN c) = _
      rw [ld32_congr (by omega) (upd1_ne _ _ hne), m3, lo32_of (by rw [nw_toNat (by omega)]; omega)]
    · show t1.Wa (upd1 m1 (cxN c + 8) w (cxN c + 8)) _ _
      rw [show upd1 m1 (cxN c + 8) w (cxN c + 8) = w from upd1_self ..]
      exact ut.wa ⟨⟨u2.1, u2.2.1, by have := u2.2.2; omega⟩, u3⟩ (Nat.le_refl _)
  have hi' : i < N := Classical.byContradiction fun h => q (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
  have hN0 : i < st.ctorNfs.size := hNs ▸ hi'
  have eg : st.ctorNfs.toList.getD i default = st.ctorNfs[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hN0)]; rfl
  have xd := u1.trans (u.le_dec (k := u.top) (Z := NoW)) u1.top
  obtain ⟨cw, uw, nw', tw, dw, f1, f2, f3, f4, ⟨-, f5⟩, ⟨f6, rfl, f7⟩, -⟩ := (hKy.no xd (Nat.le_refl _)).nf i hN0
  have hsn := nfIx_succ tv st.ctorNfs.toList Ms[c] i
  rw [eg] at hsn
  have i5 : ∀ o : W, o.toNat < 32 → (nfA i + o).toNat = 293198626816 + 32 * i + o.toNat := fun o ho => by
    have : (nw i <<< (5 : Nat) : W).toNat = 32 * i := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
    have e : (293198626816 : W).toNat = 293198626816 := rfl
    unfold nfA; rw [BitVec.toNat_add, BitVec.toNat_add, this]; omega
  refine wp_ev (a := cw) (by exact f1) (wp_popS ?_)
  refine u.dec.callR (u.dec.dec.tget (F := mk6 F c (Ms[c].ctors.map (·.1.name))) (t := 6) ((u.dec.le_dec (k := 0) (Z := NoW)).im (xd.im y2 noImW) noImW) ((u.dec.le_dec (k := 0) (Z := NoW)).nm f2) (by decide) (by decide)) fun w6 s6 v v1 vt vm hw6 => wp_popS (wp_seqS ?_)
  have uv := fun k => (u.le_dec (k := k) (Z := NoW)).trans (v1 k NoW) (Nat.le_refl _)
  have yv := u1.trans (uv u.top) u1.top
  have cv : ∀ j, j < (nfIx tv st.ctorNfs.toList Ms[c] i).length → ld32 C s6.mem (ad4 w j) = some (nw ((nfIx tv st.ctorNfs.toList Ms[c] i).getD j 0)) := fun j hj => by rw [vm]; exact u3 j hj
  have bv : v.Buf w (N + 1) := ⟨u2.1, u2.2.1, Nat.le_trans u2.2.2 (uv 0).top⟩
  have hmk := nfE_mk hl hF Ms[c] st.ctorNfs[i].ctor
  rw [← hw6] at hmk
  show wp (if w6 = nw c + 1 then _ else _) _ _ _
  rw [e1]
  refine wp_ite (fun q6 => ?_) fun q6 => ?_
  rotate_left
  · have hno : nfE tv Ms[c] st.ctorNfs[i] = false := by
      unfold nfE; rw [show Ms[c].ctors.any _ = false from Bool.eq_false_iff.2 fun h => q6 (hmk.2 h)]; rfl
    rw [hno, ite_eq_right (by decide), List.append_nil] at hsn
    refine wp_pure ?_
    show wp _ _ _ _
    refine wp_pure ⟨i + 1, hi', by rw [hsn, ← e1]; rfl, v, yv, bv, by rw [hsn]; exact cv⟩
  have hany := hmk.1 q6
  obtain ⟨r1, r2⟩ := hMy.wd yv (Nat.le_refl _) hc
  obtain ⟨-, ⟨lw, g1, g2⟩, ⟨-, g3⟩, ⟨g4, g5⟩, -⟩ := M0
  have ha : ld64 C s6.mem 292057776472 = some (s1.mem 292057776472) := (v.dm _ _ (by decide)).trans (congrArg some (yv.ps _ (by unfold Pst; decide) id))
  have rn : ∀ o : W, o.toNat < 32 → o.toNat % 4 = 0 → ld32 C s6.mem (nfA i + o) = ld32 C s5.dec.mem (nfA i + o) := fun o _ _ => by rw [vm]
  refine wp_ev ha (wp_ev ((r1 4 (by decide) (by decide)).trans g1) (wp_ev ha (wp_ev (r2 8 (by decide) (by decide)).2 (wp_ev ha (wp_ev ((r1 16 (by decide) (by decide)).trans g4) ?_)))))
  refine wp_ev (a := uw) (by show ld32 C s6.mem (nfA i + 4) = _; rw [vm]; exact f3) ?_
  refine wp_ev (a := s5.mem (nfA i + 8)) (by show ld64 C s6.mem (nfA i + 8) = _; rw [vm]; exact ld64_dom (G.hA _ (by rw [i5 8 (by decide), show (8 : W).toNat = 8 from rfl]; omega) (by rw [i5 8 (by decide)]; omega) (by rw [i5 8 (by decide), show (8 : W).toNat = 8 from rfl]; omega))) ?_
  refine wp_ev (a := nw st.ctorNfs[i].ds.length) (by show ld32 C s6.mem (nfA i + 16) = _; rw [vm]; exact f6) ?_
  rw [Fd_ind_class_match G.hctx]
  have vd := v.le_dec (k := v.top) (Z := NoW)
  have yvd := yv.trans vd yv.top
  have dv : u.dec.Le u.dec.top NoW v.dec := (v1 u.dec.top NoW).trans (v.le_dec (k := u.dec.top)) (Nat.le_refl _)
  have m280 : s6.dec.mem 292057776280 = s1.mem 292057776280 := yvd.ps _ (by unfold Pst; decide) id
  refine wp_call ((v.dec.clsMatch (tv := tv) (yvd.lvs g2).lz (dv.lz f4) (yvd.ts g3 (Nat.le_refl _)) (dv.ts f5 (Nat.le_refl _)) (by omega) f7 (by rw [m280]; exact yvd.ts hTy (Nat.le_refl _)) (by rw [m280]; exact ⟨hBy.1, hBy.2.1, Nat.le_trans hBy.2.2 yvd.top⟩)
    ((yvd.ps _ (by unfold Pst; decide) id).trans hny) hv).imp (fun w1 s7 ⟨r, a1, a2⟩ => ?_) fun _ _ _ q => wp_throw q)
  have vr : v.Le v.top NoW r := vd.trans a1 (Nat.le_refl _)
  have yr := yv.trans vr yv.top
  have br : r.Buf w (N + 1) := ⟨bv.1, bv.2.1, Nat.le_trans bv.2.2 vr.top⟩
  have cr : ∀ j, j < (nfIx tv st.ctorNfs.toList Ms[c] i).length → ld32 C s7.mem (ad4 w j) = some (nw ((nfIx tv st.ctorNfs.toList Ms[c] i).getD j 0)) := fun j hj => by
    have := ad4_toNat (p := w) (i := j) (by have := v.th; have := bv.2.2; omega)
    exact ((vr.hw (Nat.le_refl _) (by have := bv.1; omega) (by have := bv.2.1; omega) (by have := bv.2.2; omega)).trans (cv j hj))
  have hE : nfE tv Ms[c] st.ctorNfs[i] = clB tv Ms[c].lvls Ms[c].ds st.ctorNfs[i].lvls st.ctorNfs[i].ds := by unfold nfE; rw [hany, Bool.true_and]
  refine wp_ite (fun q1 => ?_) fun q1 => ?_
  · rw [hE, a2.1 q1, ite_eq_right (by decide), List.append_nil] at hsn
    refine wp_pure ?_
    show wp _ _ _ _
    exact wp_pure ⟨i + 1, hi', by rw [hsn, ← e1]; rfl, r, yr, br, by rw [hsn]; exact cr⟩
  rw [hE, show clB tv Ms[c].lvls Ms[c].ds st.ctorNfs[i].lvls st.ctorNfs[i].ds = true from (Bool.not_eq_false _).mp fun h => q1 (a2.2 h), ite_eq_left rfl] at hsn
  generalize nfIx tv st.ctorNfs.toList Ms[c] i = ix at *
  obtain ⟨m', k1, k2, k3, z', k4, k5⟩ := r.wst br (j := ix.length) (by omega) (v := nw i) (by rw [nw_toNat (by omega)]; omega)
  refine wp_upd (by exact k1) (wp_pure ?_)
  show wp _ _ _ _
  refine wp_pure ⟨i + 1, hi', by rw [hsn, List.length_append, List.length_singleton, ← e1, ← e1]; rfl, z', ?_, ⟨br.1, br.2.1, by rw [k5]; exact br.2.2⟩, ?_⟩
  · have := k4 NoW
    rw [wk] at this
    exact yr.trans this (Nat.le_refl _)
  · rw [hsn]
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    have hbt := br.2.2; have hrt := r.th; have hb4 := br.1
    by_cases hje : j = ix.length
    · subst hje
      rw [show (ix ++ [i]).getD ix.length 0 = i by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl]
      exact k2
    · have hj' : j < ix.length := by omega
      have n1 := ad4_toNat (p := w) (i := j) (by omega)
      have n2 := ad4_toNat (p := w) (i := ix.length) (by omega)
      rw [show (ix ++ [i]).getD j 0 = ix.getD j 0 by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj']]
      exact (k3 _ (by omega) fun e => by have := congrArg BitVec.toNat e; omega).trans (cr j hj')

/-- The marks of the classes before `c`. -/
def mk6s (F : Name → Nat → W) (Ms : List TargetMajor) : Nat → Name → Nat → W
  | 0 => F
  | c + 1 => mk6 (mk6s F Ms c) c ((Ms.getD c default).ctors.map (·.1.name))

theorem mk6s_ne {F : Name → Nat → W} {Ms : List TargetMajor} {t : Nat} (ht : t ≠ 6) (n : Name) : ∀ c, mk6s F Ms c n t = F n t
  | 0 => rfl
  | c + 1 => by unfold mk6s mk6; rw [ite_eq_right fun q => ht q.1]; exact mk6s_ne ht n c

theorem mk6s_le {F : Name → Nat → W} {Ms : List TargetMajor} (h : ∀ n, F n 6 = 0) (n : Name) : ∀ c, c < 2 ^ 20 → (mk6s F Ms c n 6).toNat ≤ c
  | 0, _ => by show (F n 6).toNat ≤ 0; rw [h]; decide
  | c + 1, hc => by
    unfold mk6s mk6
    split
    · rw [nw_toNat (by omega)]; exact Nat.le_refl _
    · exact Nat.le_succ_of_le (mk6s_le h n c (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_classes_nfs`** is `classesNfs`. -/
theorem Kx.clssNfs (x : Kx V G g0 s) {F : Name → Nat → W} (him : x.Im F) {hi n : Nat} {Ms : List TargetMajor} {js : List Nat} (hM : x.MsT (s.mem 292057776472) hi n Ms js) (hnc : s.mem 292057776464 = nw Ms.length) (hF : ∀ n, F n 6 = 0)
    {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (hK : x.Wks H st l t) {tv : List Expr} (hT : x.Ts (s.mem 292057776280) tv) (hB : x.Buf (s.mem 292057776280) tv.length) (hn : s.mem 292057776168 = nw tv.length) (hv : tv.length < 2 ^ 32) :
    wp (Nm.l_ind_classes_nfs C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top RsI y ∧ y.Im (mk6s F Ms Ms.length) ∧ Ms.length < 2 ^ 20 ∧ ∀ c (h : c < Ms.length), y.NfI c (nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size)) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hMl : Ms.length < 2 ^ 32 := by have := hM.2.2.1; have := hM.2.2.2.1; have := x.th; omega
  dsimp only [Nm.l_ind_classes_nfs, Nm.s_ind_classes_nfs]
  refine wp_ev ((x.dm s.mem 292057776464 (by decide)).trans (congrArg some hnc)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun hc => wp_retS (wp_seqS ?_))
  have hl : Ms.length < 2 ^ 20 := by
    refine Classical.byContradiction fun h => hc ?_
    show nw (2 ^ 20) ≤ nw Ms.length
    exact (nw_leI (by omega) (by omega)).2 (by omega)
  refine wp_count (a := 0) (b := 1) (n := Ms.length) (by omega) (fun i vs s5 => i ≤ Ms.length ∧ vs = [nw i, nw Ms.length] ∧ ∃ y : Kx V G g0 s5, x.Le x.top RsI y ∧ y.Im (mk6s F Ms i) ∧ ∀ c (h : c < Ms.length), c < i → y.NfI c (nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, .refl _, him, fun c _ h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, y1, y2, y3⟩
    exact wp_pure ⟨y, y1, y2, hl, fun c h => y3 c h h⟩
  rintro i vs s5 hi' ⟨-, rfl, y, y1, y2, y3⟩
  have yd := y.le_dec (k := y.top) (Z := NoW)
  have ydd := yd.trans (y.dec.le_dec (k := y.dec.top) (Z := NoW)) yd.top
  have xd : x.Le x.top RsI y.dec.dec := y1.trans (ydd.mono (Nat.le_refl _) fun _ q => q.elim) y1.top
  have cy : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776496 → s5.dec.dec.mem q = s.mem q := fun q h => xd.ps _ (by unfold Pst; omega) fun z => by have := z.num; omega
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw i]) _ _) _ _ _
  rw [Fd_ind_class_nfs G.hctx]
  refine wp_call ((y.dec.dec.clsNfs (F := mk6s F Ms i) (tv := tv) (ydd.im y2 noImW) (hi := hi) (n := n) (js := js) (by rw [cy _ (by decide)]; exact xd.msT (Nat.le_refl _) hM) hi' (by omega) (fun n => mk6s_le hF n i (by omega)) (hK.rs xd) (by rw [cy _ (by decide)]; exact xd.ts hT (Nat.le_refl _))
    (by rw [cy _ (by decide)]; exact ⟨hB.1, hB.2.1, Nat.le_trans hB.2.2 xd.top⟩) ((cy _ (by decide)).trans hn) hv).imp (fun _ s6 ⟨z, z1, z2, z3⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
  refine ⟨hi', by rw [← e1]; rfl, z, xd.trans (z1.mono (Nat.le_refl _) fun _ q => q.rs (by omega)) xd.top, ?_, fun c h hc' => ?_⟩
  · unfold mk6s
    rw [show Ms.getD i default = Ms[i] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl]
    exact z2
  · by_cases hce : c = i
    · subst hce; exact z3
    · exact ((y3 c h (by omega)).keep (by omega) ydd (Nat.le_refl _) fun q _ _ q' => q'.elim).keep (by omega) z1 (Nat.le_refl _) fun q q1 q2 q' => q'.elim (fun q' => by have := ownIm q'; omega) fun q' => by unfold CxQ at q'; omega

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.clssNfs
