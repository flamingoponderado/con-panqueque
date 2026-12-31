import ConPanqueque.Lift.Trial.BkHk

/-!
# Trial: the hypotheses of a minor premise

**`Kx.ihRun`**: the binders of a minor premise that conclude at a motive.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- A binder of type `T`: the field and the class of the hypothesis it is. -/
def ihF (np : Nat) (mp : List Nat) (d : Nat) (T : Expr) : Option (Nat × Nat) :=
  match T.piResult.getAppFn with
  | .fvar p' _ =>
    match classOfMotiveVar np mp p' with
    | some t =>
      match T.piResult.getAppArgs.getLast? with
      | some a =>
        match a.getAppFn with
        | .fvar f _ => if d ≤ f then some (f - d, t) else none
        | _ => none
      | none => none
    | none => none
  | _ => none

/-- Those of the first `n` binders. -/
def ihsF (np : Nat) (mp : List Nat) (d : Nat) (fvs : List Expr) (n : Nat) : List (Nat × Nat) := (List.range n).filterMap fun q => ihF np mp d (fvs.getD q default).fvarTypeD

theorem ihsF_succ (np : Nat) (mp : List Nat) (d : Nat) (fvs : List Expr) (n : Nat) : ihsF np mp d fvs (n + 1) = ihsF np mp d fvs n ++ (ihF np mp d (fvs.getD n default).fvarTypeD).toList := by
  unfold ihsF
  rw [List.range_succ, List.filterMap_append]
  refine congrArg (List.filterMap _ _ ++ ·) ?_
  rw [List.filterMap_cons]
  generalize ihF np mp d (fvs.getD n default).fvarTypeD = o
  cases o <;> rfl

theorem ihsF_len (np : Nat) (mp : List Nat) (d : Nat) (fvs : List Expr) (n : Nat) : (ihsF np mp d fvs n).length ≤ n := Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq List.length_range)

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

set_option maxHeartbeats 2000000 in
/-- **One more hypothesis.** -/
theorem Kx.ihPut (x : Kx V G g0 s) {q : W} {ihs : List (Nat × Nat)} (h : x.IhR q ihs) (hb : q.toNat + 8 * (ihs.length + 1) ≤ x.top) {i a c : Nat} (hi : i = ihs.length) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    ∃ m1, ConPanqueque.Lift.st32 C s.mem (q + nw i <<< (3 : Nat)) (nw a) = some m1 ∧ ∃ m2, ConPanqueque.Lift.st32 C m1 (q + nw i <<< (3 : Nat) + 4) (nw c) = some m2 ∧
      ∃ y : Kx V G g0 (⟨m2, s.clock, s.ffi⟩ : St σ), x.Le q.toNat NoW y ∧ y.top = x.top ∧ y.IhR q (ihs ++ [(a, c)]) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ht := x.th
  have ne : ∀ {p q : W}, p.toNat ≠ q.toNat → p ≠ q := fun h q => h (congrArg _ q)
  have e : ∀ i, i ≤ ihs.length → (q + nw i <<< (3 : Nat)).toNat = q.toNat + 8 * i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have e4 : ∀ i, i ≤ ihs.length → (q + nw i <<< (3 : Nat) + 4).toNat = q.toNat + 8 * i + 4 := fun i hi => by rw [BitVec.toNat_add, e i hi, show (4 : W).toNat = 4 from rfl]; omega
  have ei := e i (by omega); have ei4 := e4 i (by omega)
  obtain ⟨m1, p1, r1, f1, x1, l1, t1, -⟩ := x.st32 (Z := NoW) (k := q.toNat) (a := q + nw i <<< (3 : Nat)) (nw a) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m2, p2, r2, f2, x2, l2, t2, -⟩ := x1.st32 (Z := NoW) (k := q.toNat) (a := q + nw i <<< (3 : Nat) + 4) (nw c) (by omega) (by omega) (by omega) (by omega)
  refine ⟨m1, p1, m2, p2, x2, l1.trans l2 (Nat.le_refl _), by omega, h1, h2, by rw [List.length_append, List.length_singleton]; omega, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  have ej := e j (by omega); have ej4 := e4 j (by omega)
  by_cases k : j < ihs.length
  · rw [List.getElem_append_left k, f2 _ (by omega) (ne (by omega)), f1 _ (by omega) (ne (by omega)), f2 _ (by omega) (ne (by omega)), f1 _ (by omega) (ne (by omega))]
    exact h4 j k
  · obtain rfl : j = ihs.length := by omega
    subst hi
    rw [List.getElem_concat_length rfl]
    exact ⟨by rw [f2 _ (by omega) (ne (by omega)), r1, lo32_small (by rw [nw_toNat ha]; exact ha)], by rw [r2, lo32_small (by rw [nw_toNat hc]; exact hc)], ha, hc⟩

/-- The tag of a variable. -/
theorem Kx.D.tagV {x : Kx V G g0 s} {N : W} {t : Expr} (h : x.D N t) : ∃ tg : Nat, ld8 C s.mem (N <<< (4 : Nat) + 12) = some (nw tg) ∧ (nw tg = 13 ↔ ∃ j U, t = .fvar j U) := by
  obtain ⟨tg, a, b, c, r, hk, v⟩ := Den.view h
  refine ⟨tg, r.tg, ?_⟩
  have e : nw tg = 13 ↔ tg = 13 := ⟨fun q => nw_inj (a := tg) (b := 13) (by omega) (by decide) q, fun q => by rw [q]; rfl⟩
  rw [e]
  cases v with
  | fvar e1 g1 o1 h1 => exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => rfl⟩
  | _ => exact ⟨fun q => by omega, fun ⟨_, _, q⟩ => nomatch q⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The loop over the binders.** -/
theorem Kx.ihRun {x : Kx V G g0 s} {np : Nat} (hnp : s.mem 292057776168 = nw np) (hn : np < 2 ^ 32) {p : W} (hp : s.mem 292057776448 = p) {lo : Nat} {sl : List ClassSlot} (hT : x.SlT lo p sl) {fvs : List Expr} {fv : W} (hfv : x.Ts fv fvs)
    (hvs : ∀ (i : Nat) (a : Expr), fvs[i]? = some a → ∃ j T, a = .fvar j T) (hl : fvs.length < 2 ^ 32) {d : Nat} (hd : d < 2 ^ 32) {z : Kx V G g0 s'} (xz : x.Le x.top NoW z) {ip : W} (h8 : ip.toNat % 8 = 0) (hi1 : x.top ≤ ip.toNat) (hi2 : ip.toNat + 8 * (fvs.length + 1) ≤ z.top)
    {a3 a4 a5 a6 a8 a10 a11 nmi ncl sv bd nsw rp nr npw : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s2 (y : Kx V G g0 s2), x.Le x.top NoW y → y.IhR ip (ihsF np (motPos sl) d fvs fvs.length) →
      Q (.norm [nw fvs.length, nw (ihsF np (motPos sl) d fvs fvs.length).length, ip, a3, a4, a5, a6, fv, a8, nw fvs.length, a10, a11, nw d, nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, npw]) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 9 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 7 0 + x.getD 0 0 <<< (2 : Nat))) fun y => PM.ev (fun s => ld32 C s.mem (y <<< (4 : Nat) + 4)) fun y => (Nm.l_ix_pi_result C y).call (fun w => PM.popS List.tail ((Nm.l_xo_fn C w).call (fun w_8 => PM.ev (fun s => ld8 C s.mem (w_8 <<< (4 : Nat) + 12)) fun v => PM.popS List.tail ((if v = 13 then PM.ev (fun s => ld32 C s.mem (w_8 <<< (4 : Nat))) fun y => (Nm.l_ind_class_of_var C y (x.getD 13 0)).call (fun w_9 => if w_9 = 0 then PM.pure (SR.norm (w_8 :: w :: x)) else PM.ev (fun s => ld8 C s.mem (w <<< (4 : Nat) + 12)) fun v => if v = 4 then PM.ev (fun s => ld32 C s.mem (w <<< (4 : Nat) + 4)) fun v => PM.popS List.tail ((Nm.l_xo_fn C v).call (fun w_10 => PM.ev (fun s => ld8 C s.mem (w_10 <<< (4 : Nat) + 12)) fun v => if v = 13 then PM.ev (fun s => ld32 C s.mem (w_10 <<< (4 : Nat))) fun v => if x.getD 12 0 ≤ v then PM.ev (fun s => ld32 C s.mem (w_10 <<< (4 : Nat))) fun v => PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 1 0 <<< (3 : Nat)) (v - x.getD 12 0)) (PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 2 0 + x.getD 1 0 <<< (3 : Nat) + 4) (w_9 - 1)) (PM.pure (SR.norm (w_9 :: w_8 :: w :: x.set 1 (x.getD 1 0 + 1))))) else PM.pure (SR.norm (w_9 :: w_8 :: w :: x)) else PM.pure (SR.norm (w_9 :: w_8 :: w :: x))) PM.throw) else PM.pure (SR.norm (w_8 :: w :: x))) PM.throw else PM.pure (SR.norm (w_8 :: w :: x))).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))) PM.throw)) PM.throw) [0, 0, ip, a3, a4, a5, a6, fv, a8, nw fvs.length, a10, a11, nw d, nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, npw]) Q X s' := by
  have hx1 := x.tl; have x8 := x.t8
  have hslt : sl.length < 2 ^ 28 := by have := hT.2.1; have := hT.2.2.1; have := hT.2.2.2.1; have := x.th; omega
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  refine wp_count (a := 0) (b := 9) (n := fvs.length) hl (fun i vs s5 => i ≤ fvs.length ∧ ∃ y : Kx V G g0 s5, vs = [nw i, nw (ihsF np (motPos sl) d fvs i).length, ip, a3, a4, a5, a6, fv, a8, nw fvs.length, a10, a11, nw d, nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, npw] ∧
      x.Le x.top NoW y ∧ z.top ≤ y.top ∧ y.IhR ip (ihsF np (motPos sl) d fvs i))
    (fun i vs s2 ⟨h1, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, rfl, xz, Nat.le_refl _, h8, by omega, by show ip.toNat + 8 * 0 ≤ _; omega, fun i h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, y, rfl, y1, -, y3⟩
    exact hQ _ y y1 y3
  rintro i vs s5 hi ⟨-, y0, rfl, y1, yt, y3⟩
  have y := y0.dec
  have yd := y1.trans (y0.le_dec (k := y0.top)) y1.top
  obtain ⟨v, v1, v2⟩ := (yd.ts hfv (Nat.le_refl _)).ld hi
  obtain ⟨j, T, hvT⟩ := hvs i fvs[i] (List.getElem?_eq_getElem hi)
  have hgT : (fvs.getD i default).fvarTypeD = T := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; show (fvs[i]).fvarTypeD = T; rw [hvT]; rfl
  rw [hvT] at v2
  obtain ⟨tb, b1, -, b2⟩ := v2.fv
  have hS := ihsF_succ np (motPos sl) d fvs i
  rw [hgT] at hS
  have hle := ihsF_len np (motPos sl) d fvs i
  obtain ⟨L, hL⟩ : ∃ L, L = ihsF np (motPos sl) d fvs i := ⟨_, rfl⟩
  rw [← hL] at hS hle y3 ⊢
  have pos : ∀ {s6 : St σ} (u : Kx V G g0 s6), x.Le x.top NoW u → s6.mem 292057776168 = nw np ∧ s6.mem 292057776448 = p := fun u h => ⟨(h.ps _ (by unfold Pst; decide) fun q => q).trans hnp, (h.ps _ (by unfold Pst; decide) fun q => q).trans hp⟩
  have fin0 : ihF np (motPos sl) d T = none → ∀ {s6 : St σ} (u : Kx V G g0 s6), y0.Le y0.top NoW u → loopQ (fun vs s5 => i + 1 ≤ fvs.length ∧ ∃ y : Kx V G g0 s5, vs = [nw (i + 1), nw (ihsF np (motPos sl) d fvs (i + 1)).length, ip, a3, a4, a5, a6, fv, a8, nw fvs.length, a10, a11, nw d, nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, npw] ∧
      x.Le x.top NoW y ∧ z.top ≤ y.top ∧ y.IhR ip (ihsF np (motPos sl) d fvs (i + 1))) Q (.norm [nw i + 1, nw L.length, ip, a3, a4, a5, a6, fv, a8, nw fvs.length, a10, a11, nw d, nw sl.length, nmi, ncl, p, sv, bd, nsw, rp, nr, npw]) s6 := fun h0 {s6} u hu => by
    rw [h0, Option.toList_none, List.append_nil] at hS
    refine ⟨hi, u, by rw [hS, e1], y1.trans hu y1.top, Nat.le_trans yt hu.top, ?_⟩
    rw [hS]
    exact Kx.Frd.ihR hu (H := fun _ => False) (hu.frd (Nat.le_refl _)) (fun _ _ q => q) y3
  refine wp_ev v1 (wp_ev b1 ?_)
  refine y0.dec.callR (y0.dec.dec.piResult ((y0.dec.le_dec (k := 0) (Z := NoW)).den b2)) fun t s6 u u1 u1t _ ht => wp_popS ?_
  have ht : u.D t T.piResult := (u1 0 NoW).den ht
  have yu : y0.Le y0.top NoW u := y0.le_dec.trans (u1 y0.top NoW) (Nat.le_refl _)
  refine u.callR (u.dec.fn ((u.le_dec (k := 0) (Z := NoW)).den ht)) fun th s7 e e1' e1t _ hth => ?_
  have hth : e.D th T.piResult.getAppFn := (e1' 0 NoW).den hth
  have ye : y0.Le y0.top NoW e := yu.trans (e1' u.top NoW) yu.top
  have hte := (e1' 0 NoW).den ht
  unfold ihF at hS fin0
  obtain ⟨tg, g1, g2⟩ := hth.tagV
  refine wp_ev g1 (wp_popS (wp_seqS (wp_ite (fun q13 => ?_) fun q13 => wp_pure (wp_pure (fin0 ?_ e ye)))))
  rotate_left
  · cases hh : T.piResult.getAppFn with
    | fvar j' U => exact absurd (g2.2 ⟨_, _, hh⟩) q13
    | _ => rfl
  obtain ⟨p', U, hh⟩ := g2.1 q13
  rw [hh] at hS fin0 hth
  obtain ⟨g3, hp32⟩ := hth.fvi
  dsimp only at hS fin0
  have xe := y1.trans ye y1.top
  have xed := xe.trans (e.le_dec (k := e.top) (Z := NoW)) xe.top
  obtain ⟨c1, c2⟩ := pos e.dec xed
  refine wp_ev g3 (e.callR (e.dec.classVar c1 hn c2 (xed.slT (Nat.le_refl _) hT) hp32) fun w9 s8 o o1 o1t _ hw => ?_)
  have yo : y0.Le y0.top NoW o := ye.trans (o1 e.top NoW) ye.top
  have hto := (o1 0 NoW).den hte
  cases hc : classOfMotiveVar np (motPos sl) p' with
  | none =>
    rw [hc] at hw fin0
    refine wp_ite (fun _ => wp_pure (wp_pure ((fin0 rfl o yo)))) fun q => absurd hw q
  | some tc =>
    rw [hc] at hw fin0 hS
    dsimp only at hS fin0
    have htc : tc < sl.length := by
      rw [classOf_eq] at hc
      split at hc
      · exact slCls_lt hc
      · exact nomatch hc
    refine wp_ite (fun q => absurd (hw.symm.trans q) (posW_ne0 (by omega))) fun _ => ?_
    obtain ⟨tg, _, ab, k1, -, k2, k3⟩ := o.vApp hto
    refine wp_ev k1 (wp_ite (fun q4 => ?_) fun q4 => wp_pure (wp_pure ((fin0 ?_ o yo))))
    rotate_left
    · rcases k3 with ⟨q, -⟩ | ⟨-, no⟩
      · exact absurd q q4
      · have : T.piResult.getAppArgs = [] := by
          cases hr : T.piResult with
          | app f a => exact absurd hr (no _ _)
          | _ => rfl
        rw [this]; rfl
    rcases k3 with ⟨-, f, a, hr, -, k4, -⟩ | ⟨q, -⟩
    rotate_left
    · exact absurd q4 q
    have hlast : T.piResult.getAppArgs.getLast? = some a := by rw [hr]; exact List.getLast?_concat
    rw [hlast] at hS fin0
    dsimp only at hS fin0
    refine wp_ev k2 (wp_popS (o.callR (o.dec.fn ((o.le_dec (k := 0) (Z := NoW)).den k4)) fun ah s9 u9 i1 i1t _ hah => ?_))
    have hah : u9.D ah a.getAppFn := (i1 0 NoW).den hah
    have y9 : y0.Le y0.top NoW u9 := yo.trans (i1 o.top NoW) yo.top
    obtain ⟨tg, g4, g5⟩ := hah.tagV
    refine wp_ev g4 (wp_ite (fun r13 => ?_) fun r13 => ?_)
    rotate_left
    · refine wp_pure (X := X) (wp_pure (X := X) (fin0 ?_ u9 y9))
      cases hh : a.getAppFn with
      | fvar j' U => exact absurd (g5.2 ⟨_, _, hh⟩) r13
      | _ => rfl
    obtain ⟨fi, U', hh'⟩ := g5.1 r13
    rw [hh'] at hS fin0 hah
    dsimp only at hS fin0
    obtain ⟨g6, hf32⟩ := hah.fvi
    refine wp_ev g6 (wp_ite (fun qd => ?_) fun qd => ?_)
    rotate_left
    · exact wp_pure (X := X) (wp_pure (X := X) (fin0 (ite_eq_right fun h => qd ((nw_leI (by omega) hf32).2 h)) u9 y9))
    have hdf := (nw_leI (by omega) hf32).1 qd
    rw [ite_eq_left hdf] at hS
    have hS : ihsF np (motPos sl) d fvs (i + 1) = L ++ [(fi - d, tc)] := hS
    have h9t := y9.top
    obtain ⟨m1, p1, m2, p2, w0, w1, w2, w3⟩ := u9.ihPut (Kx.Frd.ihR y9 (H := fun _ => False) (y9.frd (Nat.le_refl _)) (fun _ _ q => q) y3) (by omega) (i := L.length) rfl (a := fi - d) (c := tc) (by omega) (by omega)
    have ew : w9 - 1 = nw tc := by rw [hw]; exact nw_subI (i := tc + 1) (j := 1) (by omega) (by omega)
    refine wp_ev g6 (wp_upd (by show ConPanqueque.Lift.st32 C _ (ip + nw L.length <<< (3 : Nat)) (nw fi - nw d) = _; rw [nw_subI hdf hf32]; exact p1) (wp_upd (by show ConPanqueque.Lift.st32 C _ (ip + nw L.length <<< (3 : Nat) + 4) (w9 - 1) = _; rw [ew]; exact p2) (wp_pure (X := X) (wp_pure (X := X) ?_))))
    refine ⟨hi, w0, by rw [hS, List.length_append, List.length_singleton, ← e1 i, ← e1 L.length]; rfl, ((y1.trans y9 y1.top).mono (Nat.le_refl _) fun _ q => q).trans w1 (by omega), by omega, by rw [hS]; exact w3⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.ihPut
#print axioms ConPanqueque.Lift.Front.Kx.ihRun
