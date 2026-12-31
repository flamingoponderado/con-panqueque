import ConPanqueque.Lift.Trial.BkHn

/-!
# Trial: the class of every recursor

**`Kx.recRun`**: the second loop of `ind_class_read`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The cell of the recursors' classes. -/
def RcZ (q : W) : Prop := q = 292057776480

/-- The class a recursor concludes at. -/
def recCl (np : Nat) (mp : List Nat) (rc : RecShape) : Option Nat := do
  let (_, concl) ← openPisAtFvars (rc.mI + 1) rc.cvR.type 0
  let .fvar p _ := concl.getAppFn | none
  classOfMotiveVar np mp p

theorem recCl_of {np : Nat} {mp : List Nat} {rc : RecShape} {ds : List Expr} {b : Expr} {k c : Nat} (h1 : rc.cvR.type.stripPis (rc.mI + 1) = some (ds, b)) (h2 : b.getAppFn = .bvar k) (h3 : k ≤ rc.mI) (h4 : classOfMotiveVar np mp (rc.mI - k) = some c) : recCl np mp rc = some c := by
  obtain ⟨fvs, r, t, o1, o2⟩ := head_open _ 0 h1 h2 (by omega)
  unfold recCl
  simp only [bind, o1, Option.bind_some]
  rw [o2, show 0 + (rc.mI + 1 - 1 - k) = rc.mI - k by omega]
  exact h4

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- A bound variable. -/
theorem Kx.D.tagB {x : Kx V G g0 s} {N : W} {t : Expr} (h : x.D N t) : ∃ (tg : Nat) (a : W), ld8 C s.mem (N <<< (4 : Nat) + 12) = some (nw tg) ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ (nw tg = 1 → ∃ k, t = .bvar k ∧ a = nw k ∧ k < 2 ^ 32) := by
  obtain ⟨tg, a, b, c, r, hk, v⟩ := Den.view h
  refine ⟨tg, a, r.tg, r.a, fun q => ?_⟩
  have e : tg = 1 := nw_inj (a := tg) (b := 1) (by omega) (by decide) q
  cases v with
  | bvar e1 e2 => exact ⟨_, rfl, e1, e2⟩
  | _ => omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The classes of the recursors.** -/
theorem Kx.recRun {x : Kx V G g0 s} {pl : Nat} {B : BlE} (hB : x.Tab pl B) (ns : List Nat) {p : W} (hp : s.mem 292057776448 = p) {lo : Nat} {sl : List ClassSlot} (hT : x.SlT lo p sl) {z : Kx V G g0 s'} (xz : x.Le x.top RcZ z) {rc : W} (hrc : x.top ≤ rc.toNat) (hr8 : rc.toNat % 8 = 0) (hb : z.Buf rc (B.rcs.length + 1))
    {a2 a3 a4 a5 a6 a7 a9 : W} {Q : SR → St σ → Prop} (hQ0 : ∀ s2, Q (.retv 0) s2)
    (hQ : ∀ s2 (y : Kx V G g0 s2) (cls : List Nat), x.Le x.top RcZ y → z.Le rc.toNat NoW y → cls.length = B.rcs.length → (∀ i (h : i < B.rcs.length) (h' : i < cls.length), recCl B.np (motPos sl) ((B.shp ns).recs[i]'(by show i < (B.rcs.map _).length; rw [List.length_map]; exact h)) = some cls[i]) → (∀ c ∈ cls, c < sl.length) → 
      (∀ i, i < B.rcs.length → ld32 C s2.mem (ad4 rc i) = some (nw (cls.getD i 0))) → Q (.norm [nw B.rcs.length, rc, a2, a3, a4, a5, a6, a7, nw sl.length, a9, nw B.rcs.length, nw B.np]) s2) :
    wp (PM.while (fun x1 _x2 => some (if x1.getD 0 0 < x1.getD 10 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 8)) fun y => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 12)) fun y_2 => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 16)) fun y_3 => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 20)) fun y_4 => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 4)) fun v => PM.popS List.tail ((Nm.l_xo_strip C 6 (y + y_2 + y_3 + y_4 + 1) v 0).call (fun w => if w = 0 then PM.pure (SR.retv 0) else PM.popS List.tail ((Nm.l_xo_fn C w).call (fun w_1 => PM.ev (fun s => ld8 C s.mem (w_1 <<< (4 : Nat) + 12)) fun v => if v ≠ 1 then PM.pure (SR.retv 0) else PM.ev (fun s => ld32 C s.mem (w_1 <<< (4 : Nat))) fun v => if y + y_2 + y_3 + y_4 < v then PM.pure (SR.retv 0) else PM.ev (fun s => ld32 C s.mem (w_1 <<< (4 : Nat))) fun v => PM.popS List.tail ((Nm.l_ind_class_of_var C (y + y_2 + y_3 + y_4 - v) (x.getD 8 0)).call (fun w_2 => if w_2 = 0 then PM.pure (SR.retv 0) else PM.upd (fun x_1 => ConPanqueque.Lift.st32 C x_1 (x.getD 1 0 + x.getD 0 0 <<< (2 : Nat)) (w_2 - 1)) (PM.pure (SR.norm (w_1 :: w :: (y + y_2 + y_3 + y_4) :: x.set 0 (x.getD 0 0 + 1))))) PM.throw)) PM.throw)) PM.throw)) [0, rc, a2, a3, a4, a5, a6, a7, nw sl.length, a9, nw B.rcs.length, nw B.np]) Q X s' := by
  have x8 := x.t8; have hzt := z.th; have hx1 := x.tl
  have hnr := hB.nrl
  have hslt : sl.length < 2 ^ 28 := by have := hT.2.1; have := hT.2.2.1; have := hT.2.2.2.1; have := x.th; omega
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  obtain ⟨f0, hf0⟩ := Kx.Wa.none hb
  refine wp_count (a := 0) (b := 10) (n := B.rcs.length) (by omega) (fun i vs s5 => i ≤ B.rcs.length ∧ ∃ (y : Kx V G g0 s5) (cls : List Nat) (f : Nat → W), cls.length = i ∧ vs = [nw i, rc, a2, a3, a4, a5, a6, a7, nw sl.length, a9, nw B.rcs.length, nw B.np] ∧
      x.Le x.top RcZ y ∧ z.Le rc.toNat NoW y ∧ y.Wa rc (B.rcs.length + 1) f ∧ (∀ j, j < i → f j = nw (cls.getD j 0)) ∧ (∀ c ∈ cls, c < sl.length) ∧
      ∀ j (h : j < B.rcs.length) (h' : j < cls.length), recCl B.np (motPos sl) ((B.shp ns).recs[j]'(by show j < (B.rcs.map _).length; rw [List.length_map]; exact h)) = some cls[j])
    (fun i vs s2 ⟨h1, _, _, _, _, h2, _⟩ => by subst h2; exact ⟨h1, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, z, [], f0, rfl, rfl, xz, .refl _, hf0, fun j h => absurd h (Nat.not_lt_zero _), (fun _ h => nomatch h), fun j _ h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, y, cls, f, l1, rfl, y1, yt, y3, y4, y6, y5⟩
    exact hQ _ y cls y1 yt l1 y5 y6 fun i hi => by rw [← y4 i hi]; exact y3.rd i (by omega)
  rintro i vs s5 hi ⟨-, y0, cls, f, rfl, rfl, y1, yt, y3, y4, y6, y5⟩
  have yd := y1.trans (y0.le_dec (k := y0.top)) y1.top
  have hR := (yd.tab hB fun q hq => by obtain rfl := hq; exact ⟨by unfold TbA; decide, by unfold TbC; decide⟩).rc cls.length hi
  obtain ⟨r, hr⟩ : ∃ r, r = B.rcs[cls.length] := ⟨_, rfl⟩
  rw [← hr] at hR
  obtain ⟨-, ⟨w4, r4, d4⟩, ⟨r8, l8⟩, ⟨r12, l12⟩, ⟨r16, l16⟩, ⟨r20, l20⟩, -⟩ := hR
  have hmi : nw r.np + nw r.nmo + nw r.nmi + nw r.ni = nw r.mi := by rw [nwA, nwA, nwA]; rfl
  have hm32 : r.mi + 1 < 2 ^ 32 := by show r.np + r.nmo + r.nmi + r.ni + 1 < _; omega
  refine wp_ev r8 (wp_ev r12 (wp_ev r16 (wp_ev r20 (wp_ev r4 (wp_popS ?_)))))
  rw [hmi]
  show wp (PM.call (Nm.l_xo_strip C 6 (nw r.mi + 1) w4 0) _ _) _ _ _
  rw [e1]
  refine wp_call ((y0.dec.dec.strip (k := y0.top) bdrPi (n := r.mi + 1) hm32 ((y0.dec.le_dec (k := 0) (Z := NoW)).den d4) (.inl rfl) (.inl rfl)).imp (fun cn s7 ⟨e, e1', e2, e3⟩ => ?_) fun _ _ _ q => wp_throw q)
  refine wp_ite (fun _ => wp_pure (hQ0 _)) fun q0 => ?_
  rcases e3 with ⟨q, -⟩ | ⟨-, ds, b, hst, -, e4, -⟩
  · exact absurd q q0
  have ye : y0.Le y0.top NoW e := (y0.le_dec.trans y0.dec.le_dec (Nat.le_refl _)).trans e1' (Nat.le_refl _)
  refine wp_popS (e.callR (e.dec.fn ((e.le_dec (k := 0) (Z := NoW)).den e4)) fun hw s8 u u1 u1t _ hh => ?_)
  have hh : u.D hw b.getAppFn := (u1 0 NoW).den hh
  have yu := ye.trans (u1 e.top NoW) ye.top
  obtain ⟨tg, ka, g1, g2, g3⟩ := hh.tagB
  refine wp_ev g1 (wp_ite (fun _ => wp_pure (hQ0 _)) fun q1 => ?_)
  obtain ⟨k, hk, rfl, k32⟩ := g3 (Classical.not_not.1 q1)
  refine wp_ev g2 (wp_ite (fun _ => wp_pure (hQ0 _)) fun q2 => ?_)
  have hkm : k ≤ r.mi := Nat.le_of_not_lt fun q => q2 ((nw_ltI (by omega) k32).2 q)
  have xu := y1.trans yu.no y1.top
  have xud := xu.trans (u.le_dec (k := u.top) (Z := RcZ)) xu.top
  refine wp_ev g2 (wp_popS ?_)
  rw [nw_subI hkm (by omega)]
  refine u.callR (u.dec.classVar (np := B.np) ((xud.ps _ (by unfold Pst; decide) fun q => absurd (show (_ : W) = 292057776480 from q) (by decide)).trans hB.np) (by have := hB.npl; omega) ((xud.ps _ (by unfold Pst; decide) fun q => absurd (show (_ : W) = 292057776480 from q) (by decide)).trans hp) (xud.slT (Nat.le_refl _) hT) (v := r.mi - k) (by omega)) fun cw s9 o o1 o1t _ hw => ?_
  refine wp_ite (fun _ => wp_pure (hQ0 _)) fun qc => ?_
  obtain ⟨c, hcl⟩ : ∃ c, classOfMotiveVar B.np (motPos sl) (r.mi - k) = some c := by
    cases hcl : classOfMotiveVar B.np (motPos sl) (r.mi - k) with
    | none => rw [hcl] at hw; exact absurd hw qc
    | some c => exact ⟨c, rfl⟩
  rw [hcl] at hw
  have hcs : c < sl.length := by
    rw [classOf_eq] at hcl
    split at hcl
    · exact slCls_lt hcl
    · exact nomatch hcl
  have ecw : cw - 1 = nw c := by rw [hw]; exact nw_subI (i := c + 1) (j := 1) (by omega) (by omega)
  have yo := yu.trans (o1 u.top NoW) yu.top
  have hlen : (cls ++ [c]).length = cls.length + 1 := by rw [List.length_append]; rfl
  obtain ⟨m', p1, -, v, v1, v2, v3⟩ := Kx.Wa.put (yo.wa y3 (Nat.le_refl _)) (j := cls.length) (by omega) (v := nw c) (by rw [nw_toNat (by omega)]; omega)
  have hot := yo.top
  refine wp_upd (by show ConPanqueque.Lift.st32 C _ (ad4 rc cls.length) (cw - 1) = _; rw [ecw]; exact p1) (wp_pure ?_)
  refine ⟨hi, v, cls ++ [c], _, hlen, by rw [← e1]; rfl, (y1.trans yo.no y1.top).trans (v1 RcZ) (by omega), (yt.trans yo (by have := y3.bf.2.2; omega)).trans (v1 NoW) (by omega), v3, fun j hj => ?_, fun d hd => ?_, fun j hj hj' => ?_⟩
  · by_cases q : j = cls.length
    · subst q; simp only [ite_true]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · simp only [ite_eq_right q]
      rw [y4 j (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · rcases List.mem_append.1 hd with h | h
    · exact y6 d h
    · obtain rfl := List.mem_singleton.1 h; exact hcs
  · rw [hlen] at hj'
    by_cases q : j < cls.length
    · rw [List.getElem_append_left q]; exact y5 j hj q
    · obtain rfl : j = cls.length := by omega
      rw [List.getElem_concat_length rfl]
      have er : (B.shp ns).recs[cls.length]'(by show cls.length < (B.rcs.map _).length; rw [List.length_map]; exact hj) = ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩ := by
        rw [hr]; exact List.getElem_map ..
      rw [er]
      exact recCl_of (rc := ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩) hst hk hkm hcl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.recRun
