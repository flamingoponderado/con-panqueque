import ConPanqueque.Lift.Trial.BkKj

/-!
# Trial: the prefix of the generated recursors

**`Kx.genPrefix`** (`ind_gen_prefix`): the formers' types of the classes, then the binders of the parameters and of the slots, closed.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

/-- What `ind_gen_prefix` writes. -/
def PfZ (q : W) : Prop := CfsZ q ∨ q = 292057776496 ∨ q = 292057776504 ∨ q = 292057776512

theorem CfsZ.lo {q : W} (h : CfsZ q) : 293668388864 ≤ q.toNat ∧ q.toNat < 293735497728 ∧ q.toNat % 32 = 24 := by
  obtain ⟨c, c1, c2⟩ := h; unfold CfZ at c2; omega

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' s0 : St σ}
variable {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level}

theorem Kx.GnS.mv {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.GnS Ms js ty nP el) {Z : W → Prop} (hl : x.Le x.top Z y) (hZ : ∀ q, Z q → 292057776480 ≤ q.toNat ∧ q.toNat < 293668388800) : y.GnS Ms js ty nP el := by
  have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776480 → s'.mem q = s.mem q := fun q hq => hl.ps _ (by unfold Pst; omega) fun z => by have := hZ q z; omega
  obtain ⟨a1, a2, ⟨hi, n, a6⟩, a7, a8, a9, a10, a11⟩ := h
  refine ⟨hl.s0 (fun q => absurd (hZ _ q).1 (by decide)) a1, by rw [c _ (by decide)]; exact hl.lv a2, ⟨hi, n, by rw [c _ (by decide)]; exact hl.msT (Nat.le_refl _) a6⟩, (c _ (by decide)).trans a7, a8, a9, a10, fun c' hc => ?_⟩
  obtain ⟨w, w1, w2⟩ := a11 c' hc
  have e : (cxN c' + 24).toNat = 293668388864 + 32 * c' + 24 := cxN_nat (by omega) (by decide)
  exact ⟨w, (hl.half (by omega) (by omega) fun q z => by have := hZ q z; omega).trans w1, hl.den w2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- **`ind_gen_prefix`.** -/
theorem Kx.genPrefix (x : Kx V G g0 s) (hs0 : x.S0) (hel : x.Lv (s.mem 292057776344) el) {sl : List ClassSlot} (hM : ∃ hi n, x.MsT (s.mem 292057776472) hi n Ms (motPos sl)) (hnp : s.mem 292057776168 = nw nP) (hnP : nP < 65536) (hMl : Ms.length < 2 ^ 20) (hw : x.Wc)
    {k : Nat} (hk : k ≤ 16384) (hok : ∀ M ∈ Ms, MjOk G.env nP k M) {cvf : Nat → Expr} (hcv : ∀ t, t < k → ∃ w, ld32 C s.mem (rwT t + 8) = some w ∧ x.D w (cvf t))
    {lo : Nat} {p : W} (hq : s.mem 292057776448 = p) (hS : x.SlT lo p sl) (hns : s.mem 292057776456 = nw sl.length) (hnc : s.mem 292057776464 = nw Ms.length) (hml : (motPos sl).length = Ms.length) (hB : IhB Ms.length sl)
    {names : List Name} {tv : List Expr} {tbl : List NestCtorNf} {Y : Nat → ClassCtor} {N : Nat → Nat × List (Nat × Nat)} (hG : x.CtG names tv tbl Ms sl (cB Ms Ms.length) Y N) (hQ : cB Ms Ms.length < 2 ^ 20) (h16 : ∀ c, c < Ms.length → ld32 C s.mem (cxN c + 16) = some (nw (cB Ms c)))
    {tds : List (Nat × Expr)} (htd : tds.length = nP) (hP : x.Ts (s.mem 292057776280) (fvL tds)) :
    wp (Nm.l_ind_gen_prefix C) (fun _ s' => ∃ (y : Kx V G g0 s') (ty fts : Nat → Expr) (bs : List Expr), x.Le x.top PfZ y ∧ y.GnS Ms (motPos sl) ty nP el ∧ (∀ c (h : c < Ms.length), instPisWith Ms[c].ds (fts c) = some (ty c) ∧ FmR G.env cvf k Ms[c] (fts c)) ∧
      bs.length = sl.length ∧ (∀ i, i < sl.length → SlE Ms (motPos sl) ty nP el Y sl i (nP + i) (bs.getD i default)) ∧ s'.mem 292057776512 = nw (nP + sl.length) ∧
      y.Ts (s'.mem 292057776504) ((tds.map (·.2) ++ bs).mapIdx fun j d => d.abstractRange 0 j)) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hsl : sl.length ≤ 134217728 := by have h1 := hS.2.1; have h2 := hS.2.2.1; have h3 := hS.2.2.2.1; have h4 := x.th; omega
  dsimp only [Nm.l_ind_gen_prefix, Nm.s_ind_gen_prefix]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hnp)) (wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hns)) (wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hnc)) (wp_retS (wp_seqS (wp_popS ?_)))))
  have cz : ∀ {s2 : St σ} {y : Kx V G g0 s2}, x.Le x.top CfsZ y → ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292058824704 → s2.mem q = s.mem q := fun l q hq => l.ps _ (by unfold Pst; omega) fun z => by have := z.lo; omega
  -- the formers
  refine wp_count (a := 0) (b := 1) (n := Ms.length) (by omega) (fun i vs s5 => i ≤ Ms.length ∧ vs = [nw i, nw Ms.length, nw sl.length, nw nP] ∧ ∃ (z : Kx V G g0 s5) (ty fts : Nat → Expr), x.Le x.top CfsZ z ∧
      ∀ c (h : c < Ms.length), c < i → (∃ w, ld32 C s5.mem (cxN c + 24) = some w ∧ z.D w (ty c)) ∧ instPisWith Ms[c].ds (fts c) = some (ty c) ∧ FmR G.env cvf k Ms[c] (fts c))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, fun _ => default, fun _ => default, .refl _, fun c _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi ⟨-, rfl, z, ty, fts, z1, z2⟩
    have zd := z1.trans (z.le_dec (k := x.top) (Z := CfsZ)) (Nat.le_refl _)
    have zdd := zd.trans (z.dec.le_dec (k := x.top) (Z := CfsZ)) (Nat.le_refl _)
    rw [Fd_ind_class_former G.hctx]
    obtain ⟨hi', n, hM⟩ := hM
    refine wp_seqS ?_
    show wp (PM.call (Nm.l_ind_class_former C (nw i)) _ _) _ _ _
    refine wp_call ((z.dec.dec.classFormer (js := motPos sl) ⟨hi', n, by rw [cz zdd _ (by decide)]; exact zdd.msT (Nat.le_refl _) hM⟩ (zdd.wc hw) hk hi (by omega) (hok _ (List.getElem_mem hi)) (cvf := cvf) (fun t ht => ?_)).imp (fun _ s6 ⟨o, w, T, fty, o1, o2, o3, o4, o5⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
    · obtain ⟨w, w1, w2⟩ := hcv t ht
      have e : (rwT t + 8).toNat = 292058824704 + 64 * t + 8 := rw_at (T := 292058824704) (i := t) (by decide) (by omega) (by decide)
      exact ⟨w, (zdd.half (by omega) (by omega) fun q z => by have := z.lo; omega).trans w1, zdd.den w2⟩
    refine ⟨hi, ?_, o, fun c => if c = i then T else ty c, fun c => if c = i then fty else fts c, zdd.trans (o1.mono zdd.top fun q z => ⟨i, by omega, z⟩) (Nat.le_refl _), fun c hc h => ?_⟩
    · show [nw i + 1, _, _, _] = _
      rw [e1]
    · dsimp only
      by_cases e : c = i
      · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]; exact ⟨⟨w, o2, o3⟩, o4, o5⟩
      · rw [ite_eq_right e, ite_eq_right e]
        obtain ⟨⟨w', a1, a2⟩, a3⟩ := z2 c hc (by omega)
        have ec : (cxN c + 24).toNat = 293668388864 + 32 * c + 24 := cxN_nat (by omega) (by decide)
        exact ⟨⟨w', (o1.half (by omega) (by omega) fun q z => by unfold CfZ at z; omega).trans a1, o1.den a2⟩, a3⟩
  rintro vs s5 ⟨-, rfl, z, ty, fts, z1, z2⟩
  have hty : ∀ c (h : c < Ms.length), instPisWith Ms[c].ds (fts c) = some (ty c) ∧ FmR G.env cvf k Ms[c] (fts c) := fun c h => (z2 c h h).2
  have gz : z.GnS Ms (motPos sl) ty nP el := by
    obtain ⟨hi, n, hM⟩ := hM
    refine ⟨z1.s0 (fun q => absurd q.lo.1 (by decide)) hs0, by rw [cz z1 _ (by decide)]; exact z1.lv hel, ⟨hi, n, by rw [cz z1 _ (by decide)]; exact z1.msT (Nat.le_refl _) hM⟩, (cz z1 _ (by decide)).trans hnp, hnP, hMl, fun c => ?_, fun c h => (z2 c h h).1⟩
    rw [List.getD_eq_getElem?_getD]
    by_cases h : c < (motPos sl).length
    · rw [List.getElem?_eq_getElem h]; exact Nat.lt_of_lt_of_le (motPos_lt sl _ (List.getElem_mem h)) (by omega)
    · rw [List.getElem?_eq_none (by omega)]; decide
  have z16 : ∀ c, c < Ms.length → ld32 C s5.mem (cxN c + 16) = some (nw (cB Ms c)) := fun c h => by
    have ec : (cxN c + 16).toNat = 293668388864 + 32 * c + 16 := cxN_nat (by omega) (by decide)
    exact (z1.half (by omega) (by omega) fun q z => by have := z.lo; omega).trans (h16 c h)
  have zG : z.CtG names tv tbl Ms sl (cB Ms Ms.length) Y N := hG.keep (by omega) z1 (Nat.le_refl _) fun q q1 _ z => by have := z.lo; omega
  have zS : z.SlT lo p sl := z1.slT (Nat.le_refl _) hS
  have zP : z.Ts (s.mem 292057776280) (fvL tds) := z1.ts hP (Nat.le_refl _)
  have z8 := z.t8
  show wp (PM.popS List.tail (PM.call (Nm.l_xalloc C ((nw nP + nw sl.length + 1) <<< (2 : Nat))) _ _)) _ _ _
  rw [nwA]
  refine wp_popS (wp_call ((z.dec.room1 (n := nP + sl.length) (by omega)).imp (fun pre s6 ⟨b, b1', p1, p2⟩ => ?_) fun _ _ _ q => wp_throw q))
  have b1 : z.Le z.top NoW b := z.le_dec.trans b1' (Nat.le_refl _)
  have p1 : pre.toNat = z.top := p1
  clear b1'
  have hmd : (tds.map (·.2)).length = nP := by rw [List.length_map, htd]
  refine wp_ev ((b.dm _ _ (by decide)).trans (congrArg some ((b1.ps _ (by unfold Pst; decide) id).trans (cz z1 _ (by decide))))) (wp_popS (wp_seqS (wp_popS ?_)))
  show wp (PM.while _ _ [0, s.mem 292057776280, pre, nw nP + nw sl.length, nw Ms.length, nw sl.length, nw nP]) _ _ _
  rw [nwA]
  -- the parameters
  refine wp_count (a := 0) (b := 6) (n := nP) (by omega) (fun i vs s5 => i ≤ nP ∧ vs = [nw i, s.mem 292057776280, pre, nw (nP + sl.length), nw Ms.length, nw sl.length, nw nP] ∧ ∃ v : Kx V G g0 s5, z.Le z.top NoW v ∧ v.Buf pre (nP + sl.length + 1) ∧ v.Ts pre ((tds.map (·.2)).take i))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, b, b1, p2, .nil⟩
  · rintro i vs s5 hi ⟨-, rfl, v, v1, v2, v3⟩
    have vd := v1.trans (v.le_dec (k := z.top) (Z := NoW)) (Nat.le_refl _)
    obtain ⟨fw, fw1, fw2⟩ := (vd.ts zP (Nat.le_refl _)).ld (j := i) (by rw [fvL_len, htd]; exact hi)
    rw [fvL_get (by omega)] at fw2
    obtain ⟨b, b1, -, b2⟩ := fw2.fv
    have hti : ((tds.map (·.2)).take i).length = i := by rw [List.length_take, hmd]; omega
    obtain ⟨m', k1, w', w1, w2, w3⟩ := ((v.le_dec (k := v.top) (Z := NoW)).ts v3 (Nat.le_refl _)).push (n := nP + sl.length + 1) v2 (by omega) b2
    rw [hti] at k1
    refine wp_ev (a := fw) (by exact fw1) (wp_ev (a := b) (by exact b1) (wp_upd (m := m') (by exact k1) (wp_pure (X := X) ⟨hi, ?_, w', vd.trans ((w1 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _), ⟨v2.1, v2.2.1, by rw [w2]; exact v2.2.2⟩, ?_⟩)))
    · show [nw i + 1, _, _, _, _, _, _] = _
      rw [e1]
    · rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getElem_map]; exact w3
  rintro vs s6 ⟨-, rfl, v, v1, v2, v3⟩
  rw [List.take_of_length_le (by omega)] at v3
  refine show wp _ _ _ _ from wp_seqS (wp_popS ?_)
  -- the slots
  refine wp_count (a := 0) (b := 5) (n := sl.length) (by omega) (fun i vs s5 => i ≤ sl.length ∧ vs = [nw i, s.mem 292057776280, pre, nw (nP + sl.length), nw Ms.length, nw sl.length, nw nP] ∧ ∃ (v : Kx V G g0 s5) (bs : List Expr), z.Le z.top NoW v ∧ v.Buf pre (nP + sl.length + 1) ∧ v.Ts pre (tds.map (·.2) ++ bs) ∧
      bs.length = i ∧ ∀ j, j < i → SlE Ms (motPos sl) ty nP el Y sl j (nP + j) (bs.getD j default))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, v, [], v1, v2, by rw [List.append_nil]; exact v3, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s5 hi ⟨-, rfl, u, bs, u1, u2, u3, u4, u5⟩
    have ud := u1.trans (u.le_dec (k := z.top) (Z := NoW)) (Nat.le_refl _)
    have udd := ud.trans (u.dec.le_dec (k := z.top) (Z := NoW)) (Nat.le_refl _)
    show wp (PM.call (Fd C Nm.prog _ [nw i, nw nP + nw i]) _ _) _ _ _
    rw [Fd_ind_gen_slot G.hctx, nwA]
    refine u.dec.call (u.dec.dec.genSlot (gz.no udd) ((udd.ps _ (by unfold Pst; decide) id).trans ((cz z1 _ (by decide)).trans hq)) (udd.slT (Nat.le_refl _) zS) hml hB (zG.no (by omega) udd) hQ (fun c h => ?_) hi (d := nP + i) (by omega)) fun w s6 a a1 ⟨E, a2, a3⟩ => ?_
    · have ec : (cxN c + 16).toNat = 293668388864 + 32 * c + 16 := cxN_nat (by omega) (by decide)
      exact (udd.half (by omega) (by omega) fun _ q => q.elim).trans (z16 c h)
    have ua : u.Le u.top NoW a := u.le_dec.trans a1 (Nat.le_refl _)
    have hat := ua.top
    have hB2 : a.Buf pre (nP + sl.length + 1) := ⟨u2.1, u2.2.1, Nat.le_trans u2.2.2 hat⟩
    have hL : (tds.map (·.2) ++ bs).length = nP + i := by rw [List.length_append, hmd, u4]
    obtain ⟨m', k1, w', w1, w2, w3⟩ := (ua.ts u3 (Nat.le_refl _)).push hB2 (by omega) a2
    rw [hL] at k1
    refine wp_upd (m := m') (by show ConPanqueque.Lift.st32 C s6.mem (pre + (nw nP + nw i) <<< (2 : Nat)) w = _; rw [nwA]; exact k1) (wp_pure (X := X) ⟨hi, ?_, w', bs ++ [E], ((u1.trans ua u1.top)).trans ((w1 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _), ⟨u2.1, u2.2.1, by rw [w2]; exact hB2.2.2⟩, ?_, by rw [List.length_append, u4]; rfl, fun j hj => ?_⟩)
    · show [nw i + 1, _, _, _, _, _, _] = _
      rw [e1]
    · rw [← List.append_assoc]; exact w3
    · rw [List.getD_eq_getElem?_getD]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact u5 j h
      · rw [List.getElem?_append_right (by omega), u4, Nat.sub_self]; exact a3
  rintro vs s7 ⟨-, rfl, u, bs, u1, u2, u3, u4, u5⟩
  -- the closed binders
  have u8 := u.t8
  have hPL : (tds.map (·.2) ++ bs).length = nP + sl.length := by rw [List.length_append, hmd, u4]
  generalize hPB : tds.map (·.2) ++ bs = PB at *
  show wp (PM.call (Nm.l_xalloc C ((nw (nP + sl.length) + 1) <<< (2 : Nat))) _ _) _ _ _
  refine wp_call ((u.dec.room1 (n := nP + sl.length) (by omega)).imp (fun cp s8 ⟨c, c1', q1, q2⟩ => wp_popS (wp_seqS (wp_popS ?_))) fun _ _ _ q => wp_throw q)
  have c1 : u.Le u.top NoW c := u.le_dec.trans c1' (Nat.le_refl _)
  have q1 : cp.toNat = u.top := q1
  clear c1'
  refine wp_count (a := 0) (b := 4) (n := nP + sl.length) (by omega) (fun i vs s5 => i ≤ nP + sl.length ∧ vs = [nw i, cp, s.mem 292057776280, pre, nw (nP + sl.length), nw Ms.length, nw sl.length, nw nP] ∧ ∃ v : Kx V G g0 s5, u.Le u.top NoW v ∧ v.Buf cp (nP + sl.length + 1) ∧ v.Ts cp ((PB.take i).mapIdx fun j d => d.abstractRange 0 j))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, c, c1, q2, .nil⟩
  · rintro i vs s5 hi ⟨-, rfl, v, v1, v2, v3⟩
    have vd := v1.trans (v.le_dec (k := u.top) (Z := NoW)) (Nat.le_refl _)
    obtain ⟨fw, fw1, fw2⟩ := (vd.ts u3 (Nat.le_refl _)).ld (j := i) (by omega)
    refine wp_ev (a := fw) (by exact fw1) ?_
    show wp (PM.call (Fd C Nm.prog _ [fw, 0, nw i, 0]) _ _) _ _ _
    rw [Fd_xo_absr' G.hctx]
    refine v.dec.call (v.dec.dec.absr (d := 0) (k := i) (c := nw 0) (by omega) ((v.dec.le_dec (k := 0) (Z := NoW)).den fw2)) fun w s6 a a1 a2 => ?_
    have va : v.Le v.top NoW a := v.le_dec.trans a1 (Nat.le_refl _)
    have hat := va.top
    have hti : ((PB.take i).mapIdx fun j d => d.abstractRange 0 j).length = i := by rw [List.length_mapIdx, List.length_take]; omega
    obtain ⟨m', k1, w', w1, w2, w3⟩ := (va.ts v3 (Nat.le_refl _)).push (n := nP + sl.length + 1) ⟨v2.1, v2.2.1, Nat.le_trans v2.2.2 hat⟩ (by omega) a2
    rw [hti] at k1
    refine wp_upd (m := m') (by exact k1) (wp_pure (X := X) ⟨hi, ?_, w', (v1.trans va v1.top).trans ((w1 NoW).mono (by omega) fun _ q => q) (Nat.le_refl _), ⟨v2.1, v2.2.1, by rw [w2]; exact Nat.le_trans v2.2.2 hat⟩, ?_⟩)
    · show [nw i + 1, _, _, _, _, _, _, _] = _
      rw [e1]
    · rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
      show w'.Ts cp ((PB.take i ++ [PB[i]]).mapIdx _)
      rw [List.mapIdx_concat, show (PB.take i).length = i by rw [List.length_take]; omega]; exact w3
  rintro vs s9 ⟨-, rfl, v, v1, v2, v3⟩
  rw [List.take_of_length_le (by omega)] at v3
  obtain ⟨m1, a, a1, a2⟩ := v.wcel (a := 292057776496) pre (by decide) (by decide)
  obtain ⟨m2, b, b1, b2⟩ := a.wcel (a := 292057776504) cp (by decide) (by decide)
  obtain ⟨m3, d, d1, d2⟩ := b.wcel (a := 292057776512) (nw (nP + sl.length)) (by decide) (by decide)
  refine show wp _ _ _ _ from wp_upd (by exact m1) (wp_upd (by exact m2) (wp_upd (by exact m3) (wp_pure ?_)))
  have zv : z.Le z.top NoW v := u1.trans v1 u1.top
  have vd : ∀ k, v.Le k (fun q => q = 292057776496 ∨ q = 292057776504 ∨ q = 292057776512) d := fun k =>
    (((a1 k).mono (Nat.le_refl _) fun _ q => .inl q).trans ((b1 k).mono (Nat.le_refl _) fun _ q => .inr (.inl q)) (Nat.le_refl _)).trans ((d1 k).mono (Nat.le_refl _) fun _ q => .inr (.inr q)) (Nat.le_refl _)
  refine ⟨d, ty, fts, bs, (z1.mono (Nat.le_refl _) fun _ q => .inl q).trans (zv.no.trans ((vd z.top).mono (Nat.le_refl _) fun _ q => .inr q) (Nat.le_refl _)) z1.top, (gz.no zv).mv (vd v.top) (fun q z => by rcases z with rfl | rfl | rfl <;> decide), hty, u4, u5, ?_, ?_⟩
  · show upd1 (upd1 (upd1 s9.mem 292057776496 pre) 292057776504 cp) 292057776512 (nw (nP + sl.length)) 292057776512 = _
    exact upd1_self ..
  have ec : upd1 (upd1 (upd1 s9.mem 292057776496 pre) 292057776504 cp) 292057776512 (nw (nP + sl.length)) 292057776504 = cp := by simp [upd1]
  show d.Ts (upd1 (upd1 (upd1 s9.mem 292057776496 pre) 292057776504 cp) 292057776512 (nw (nP + sl.length)) 292057776504) _
  rw [ec, hPB]
  exact (vd v.top).ts v3 (Nat.le_refl _)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.genPrefix
