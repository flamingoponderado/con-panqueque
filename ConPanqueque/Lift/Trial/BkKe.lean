import ConPanqueque.Lift.Trial.BkKd

/-!
# Trial: `ind_rec_pins`

**`Kx.pinsLps`** (`ind_pins_lps`): the level parameters of the recursors; **`Kx.recPins`** (`ind_rec_pins`): `targetRecPins` accepts.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- A list by its places. -/
theorem filt_range {α : Type} (l : List α) (f : Nat → α) (hf : ∀ i (h : i < l.length), f i = l[i]) : l = (List.range l.length).map f :=
  List.ext_getElem (by rw [List.length_map, List.length_range]) fun i h1 h2 => by rw [List.getElem_map, List.getElem_range, hf i h1]

theorem filt_split {α : Type} (l : List α) (q : α → Bool) : l.length = (l.filter q).length + (l.filter fun a => ! q a).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    cases q a <;> simp <;> omega

/-- The recursor `r`. -/
abbrev BlE.rcD (B : BlE) (r : Nat) : RcE := B.rcs.getD r BlE.tgW.default

theorem BlE.rcD_eq {B : BlE} {r : Nat} (h : r < B.rcs.length) : B.rcD r = B.rcs[r] := by show B.rcs.getD r _ = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem BlE.tgt_le (B : BlE) (r : RcE) : B.tgt r ≤ B.tys.length := by
  have hl : B.names.length = B.tys.length := List.length_map _
  show recTargetOf B.names r.mi r.ty ≤ _
  unfold recTargetOf
  rw [← hl]
  split
  · split
    · rename_i n _ _
      cases hf : B.names.findIdx? (· == n) with
      | none => exact Nat.le_refl _
      | some j => exact Nat.le_of_lt (List.findIdx?_eq_some_iff_getElem.1 hf).1
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The auxiliary recursors are those that the loop counts. -/
theorem BlE.aux_len {B : BlE} (ns : List Nat) (cv : List Expr) (s0 : Level) : (recAuxGot ((B.shc ns cv).withSort s0)).length = cntA (fun r => B.tgt (B.rcD r)) B.tys.length B.rcs.length := by
  have hk : ((B.shc ns cv).withSort s0).k = B.tys.length := by show ((List.range B.tys.length).map _).length = _; rw [List.length_map, List.length_range]
  unfold recAuxGot cntA
  rw [List.length_map, hk]
  show ((B.rcs.map _).filter _).length = _
  conv => lhs; rw [filt_range B.rcs B.rcD fun i h => BlE.rcD_eq h]
  rw [List.map_map, List.filter_map, List.length_map]
  rfl

/-- The constructors by member are those of the record. -/
theorem BlE.cnm_id {B : BlE} (h : allcN B.gm B.cts.length B.tys.length = List.range B.cts.length) : B.cnm = B.cts.map (·.nm) := by
  unfold BlE.cnm
  rw [h]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_map]
  have hi : i < B.cts.length := by simpa using h2
  show (B.cts.getD i default).nm = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- **What the four parts establish, together.** -/
theorem BlE.pins_ok {B : BlE} {ns : List Nat} {cv : List Expr} {s0 : Level} (h0 : 0 < B.tys.length) (hnd : B.names.Nodup) (h1 : ∀ r, r < B.rcs.length → (B.rcD r).lps = if B.elim.isSome then B.elim.getD .anonymous :: B.lps else B.lps)
    (h2 : B.rcs.length = B.tys.length + cntA (fun r => B.tgt (B.rcD r)) B.tys.length B.rcs.length) (h3 : ∀ r, r < B.rcs.length → B.tgt (B.rcD r) < B.tys.length → ∃ m ∈ B.names, (B.rcD r).nm = .str m "rec")
    (h4 : ∀ r, r < B.rcs.length → ¬ B.tgt (B.rcD r) < B.tys.length → ∃ j, j < cntA (fun r => B.tgt (B.rcD r)) B.tys.length B.rcs.length ∧ (B.rcD r).nm = .str B.tys[0].nm s!"rec_{j + 1}")
    (h5 : ((List.range B.rcs.length).map fun r => (B.rcD r).nm).Nodup) (h6 : allcN B.gm B.cts.length B.tys.length = List.range B.cts.length) : targetRecPins (m := CheckM) ((B.shc ns cv).withSort s0) B.block = .ok () := by
  have hk : ((B.shc ns cv).withSort s0).k = B.tys.length := by show ((List.range B.tys.length).map _).length = _; rw [List.length_map, List.length_range]
  have hN : ((B.shc ns cv).withSort s0).memberNames = B.names := BlE.shc_names ns cv
  have hrs : ((B.shc ns cv).withSort s0).recs = B.rcs.map fun r => ⟨⟨r.nm, r.lps, r.ty⟩, r.rp, r.mi, B.tgt r, r.rules, r.k⟩ := rfl
  have mem : ∀ rc ∈ ((B.shc ns cv).withSort s0).recs, ∃ r, r < B.rcs.length ∧ rc = ⟨⟨(B.rcD r).nm, (B.rcD r).lps, (B.rcD r).ty⟩, (B.rcD r).rp, (B.rcD r).mi, B.tgt (B.rcD r), (B.rcD r).rules, (B.rcD r).k⟩ := fun rc h => by
    rw [hrs] at h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨i, hi, by rw [BlE.rcD_eq hi]⟩
  have hla := BlE.aux_len (B := B) ns cv s0
  refine pins_of ?_ (hN ▸ hnd) (fun rc h ht => ?_) ?_ (fun rc h ht => ?_) ?_ (BlE.split B) (by rw [hk, List.length_map]) (by rw [hrs, List.length_map, List.length_map]) ?_
  · unfold blockRecLpsOk
    refine List.all_eq_true.2 fun rc h => ?_
    obtain ⟨r, hr, rfl⟩ := mem rc h
    rw [BlE.lps0 h0 ns cv s0]
    show (if B.elim.isSome = true then (B.rcD r).lps == B.elim.getD .anonymous :: B.lps else (B.rcD r).lps == B.lps) = true
    rw [h1 r hr]
    by_cases c : B.elim.isSome = true
    · rw [ite_eq_left c, ite_eq_left c]; exact beq_self_eq_true _
    · rw [ite_eq_right c, ite_eq_right c]; exact beq_self_eq_true _
  · obtain ⟨r, hr, rfl⟩ := mem rc h
    rw [hN]; exact h3 r hr (hk ▸ ht)
  · rw [hN, show B.names.length = B.tys.length from List.length_map _]
    unfold recAuxGot at hla
    rw [List.length_map] at hla
    have e := filt_split ((B.shc ns cv).withSort s0).recs fun rc => decide (rc.tgt < ((B.shc ns cv).withSort s0).k)
    have hl : ((B.shc ns cv).withSort s0).recs.length = B.rcs.length := by rw [hrs, List.length_map]
    omega
  · obtain ⟨r, hr, rfl⟩ := mem rc h
    rw [hN, hla, show B.names.head?.getD .anonymous = B.tys[0].nm by
      unfold BlE.names
      rw [List.head?_eq_getElem?, List.getElem?_map, List.getElem?_eq_getElem h0]; rfl]
    exact h4 r hr (hk ▸ ht)
  · rw [hrs, List.map_map]
    rw [filt_range B.rcs B.rcD fun i h => BlE.rcD_eq h, List.map_map]; exact h5
  · have e : ((B.shc ns cv).withSort s0).allCtors = (B.shp ns).allCtors := by
      show ((List.range B.tys.length).map _).flatMap _ = ((List.range B.tys.length).map _).flatMap _
      rw [List.flatMap_map, List.flatMap_map]; rfl
    rw [e, BlE.allCtors, BlE.cnm_id h6, List.map_map]; rfl

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {ns : List Nat} {F : Name → Nat → W} {cv : List Expr} {p : W} {cap : Nat} {es : List QE}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_pins_lps`.** -/
theorem Kx.pinsLps (x : Kx V G g0 s) (hT : x.Tab pl B) (h0 : 0 < B.tys.length) (eT : B.tys[0].lps = B.lps) (hL : x.Lps B.lps) (hE : x.Elm B) {f : Nat → List Name} (hC : x.NmC 292059873280 60 B.rcs.length f) :
    wp (Nm.l_ind_pins_lps C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ ∀ r, r < B.rcs.length → f r = if B.elim.isSome then B.elim.getD .anonymous :: B.lps else B.lps) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hnr := hT.nrl; have hpl := hT.pll
  obtain ⟨o, -, o1, -, k, rfl, -, o4, o5⟩ := (hT.ty 0 h0).lp
  rw [eT] at o4 o5
  obtain ⟨o', o1', hptr⟩ := hL.ptr
  obtain rfl : nw k = o' := Option.some.inj (o1.symm.trans o1')
  have x8 := x.t8
  dsimp only [Nm.l_ind_pins_lps, Nm.s_ind_pins_lps]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hT.nr)) (wp_ev (x.dm _ _ (by decide)) (wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hE.lg)) (wp_retS (wp_seqS ?_))))
  have loop : ∀ {s1 : St σ} (y : Kx V G g0 s1), x.Le x.top NoW y → ∀ {v : W} {ls : List Name}, y.Nms v ls → ls = (if B.elim.isSome then B.elim.getD .anonymous :: B.lps else B.lps) →
      wp (PM.popS List.tail ((PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 2 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (292059873280 + x.getD 0 0 <<< (6 : Nat) + 60)) fun v => if v ≠ x.getD 1 0 then PM.throw (nm [69, 114, 114]) 18
        else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (0 :: [v, nw B.rcs.length])).seqS fun _ => PM.pure (SR.retv 0))) (retQ fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ ∀ r, r < B.rcs.length → f r = if B.elim.isSome then B.elim.getD .anonymous :: B.lps else B.lps) X s1 := by
    intro s1 y y1 v ls hv hls
    refine wp_popS (wp_seqS (wp_count (a := 0) (b := 2) (n := B.rcs.length) (by omega) (fun i vs s5 => i ≤ B.rcs.length ∧ vs = [nw i, v, nw B.rcs.length] ∧ ∃ z : Kx V G g0 s5, x.Le x.top NoW z ∧ z.Nms v ls ∧ ∀ r, r < i → f r = ls)
      (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, y, y1, hv, fun r h => absurd h (Nat.not_lt_zero _)⟩))
    rotate_left
    · rintro vs s5 ⟨-, rfl, z, z1, -, z3⟩
      exact wp_pure ⟨z, z1, fun r hr => (z3 r hr).trans hls⟩
    rintro i vs s5 hi ⟨-, rfl, z, z1, z2, z3⟩
    have zd := z1.trans (z.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
    obtain ⟨w, w1, w2⟩ := hC i hi
    have e : (rwR i + 60).toNat = 292059873280 + 64 * i + 60 := rw_at (T := 292059873280) (i := i) (o := 60) (by decide) (by omega) (by decide)
    refine wp_ev (a := w) ((zd.half (a := rwR i + 60) (by omega) (by omega) fun _ q => q.elim).trans w1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨hi, ?_, z.dec, zd, (z.le_dec (k := 0) (Z := NoW)).nms z2, fun r hr => ?_⟩)
    · show [nw i + 1, _, _] = _
      rw [e1]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
      · exact z3 r hr
      · exact (z.dec.nms_iff (zd.nms w2) ((z.le_dec (k := 0) (Z := NoW)).nms z2)).1 (Classical.not_not.1 q)
  cases he : B.elim with
  | none =>
    refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
    have := loop x (.refl _) hL.nms (by rw [he]; rfl)
    rw [he] at this; exact this
  | some e =>
    refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => ?_
    refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hL.nlp)) (wp_popS ?_)
    rw [show nw B.lps.length + 2 = nw (B.lps.length + 1) + 1 by rw [← nwA, BitVec.add_assoc]; rfl]
    refine wp_call ((x.dec.room1 (n := B.lps.length + 1) (by omega)).imp (fun a s1 ⟨y, y1', a1, a2⟩ => ?_) fun _ _ _ q => wp_throw q)
    have y1 : x.Le x.top NoW y := x.le_dec.trans y1' (Nat.le_refl _)
    have a1 : a.toNat = x.top := a1
    clear y1'
    obtain ⟨w0, hw0⟩ : ∃ w, w = s.mem 292057776208 := ⟨_, rfl⟩
    have n0 : x.Nm w0 e := hw0 ▸ (hE.el e he).1
    refine wp_ev (a := w0) ((y.dm _ _ (by decide)).trans (congrArg some ((y1.ps _ (by unfold Pst; decide) id).trans hw0.symm))) ?_
    obtain ⟨m', g1, g2, -, u, u1, u2⟩ := y.wst a2 (j := 0) (by omega) n0.lt
    rw [ad4_zero] at g1 g2
    have xu := y1.trans ((u1 NoW).mono (k' := x.top) (by omega) fun _ q => q) (Nat.le_refl _)
    refine wp_upd (by exact g1) (wp_popS (wp_seqS ?_))
    have ha := a2.2.2; have hyt := y.th
    refine wp_count (a := 0) (b := 2) (n := B.lps.length) (by omega) (fun i vs s5 => i ≤ B.lps.length ∧ vs = [nw i, a, nw B.lps.length, s.mem 292057776176, nw B.rcs.length] ∧ ∃ z : Kx V G g0 s5, x.Le x.top NoW z ∧ z.Buf a (B.lps.length + 1 + 1) ∧ ∀ j (h : j < (e :: B.lps).length), j < i + 1 → ∃ w, ld32 C s5.mem (ad4 a j) = some w ∧ z.Nm w (e :: B.lps)[j])
      (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, u, xu, ⟨a2.1, a2.2.1, by rw [u2]; exact a2.2.2⟩, fun j h hj => ?_⟩
    rotate_right
    · obtain rfl : j = 0 := by omega
      exact ⟨w0, by rw [ad4_zero]; exact g2, xu.nm n0⟩
    rotate_left
    · rintro vs s5 ⟨-, rfl, z, z1, z2, z3⟩
      show wp (PM.call (Nm.l_ll_mk C a (nw B.lps.length + 1) 1) _ _) _ _ _
      rw [e1]
      have zl := z.le_dec (k := 0) (Z := NoW)
      have ht := z.th; have hb := z2.2.2
      refine z.call (z.dec.lln (ns := e :: B.lps) (fun j hj => ?_) z2.1 (by rw [List.length_cons]; omega) (by have := z2.2.1; omega) (.inr ⟨by have := z2.2.1; omega, by rw [List.length_cons]; omega⟩)) fun v s6 r r1 r2 => ?_
      · obtain ⟨w, w1, w2⟩ := z3 j hj (by rw [List.length_cons] at hj; omega)
        exact ⟨w, w1, zl.nm w2⟩
      refine wp_pure ?_
      have := loop r (z1.trans (r1.mono (k' := x.top) z1.top fun _ q => q) (Nat.le_refl _)) r2 (by rw [he]; rfl)
      rw [he] at this; exact this
    rintro i vs s5 hi ⟨-, rfl, z, z1, z2, z3⟩
    have zd := z1.trans (z.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
    obtain ⟨w, w1, w2⟩ := o5 i hi
    have ep := pl_at (o := k + i) (by omega)
    have r1 : ld32 C s5.dec.mem (plP (k + i)) = some w := (zd.half (by omega) (by omega) fun _ q => q.elim).trans w1
    refine wp_ev (a := plP k) ((z.dec.dm _ _ (by decide)).trans (congrArg some ((zd.ps _ (by unfold Pst; decide) id).trans hptr))) ?_
    refine wp_ev (a := w) (by show ld32 C s5.dec.mem (plP k + nw i <<< (2 : Nat)) = _; rw [pl_add (by omega)]; exact r1) ?_
    obtain ⟨m2, k1, k2, k3, q, q1, q2⟩ := z.dec.wst (p := a) (n := B.lps.length + 1 + 1) z2 (j := i + 1) (by omega) w2.lt
    refine wp_upd (by show ConPanqueque.Lift.st32 C s5.dec.mem (a + (nw i + 1) <<< (2 : Nat)) w = _; rw [e1]; exact k1) (wp_pure ⟨hi, ?_, q, zd.trans ((q1 NoW).mono (k' := x.top) (by omega) fun _ q => q) (Nat.le_refl _), ⟨z2.1, z2.2.1, by rw [q2]; exact z2.2.2⟩, fun j h hj => ?_⟩)
    · show [nw i + 1, _, _, _, _] = _
      rw [e1]
    · by_cases c : j = i + 1
      · subst c
        exact ⟨w, k2, (zd.trans (q1 NoW) (by omega)).nm w2⟩
      · obtain ⟨w', w1', w2'⟩ := z3 j h (by omega)
        have b1 := z2.2.2; have b2 := z.th
        have e2 : (ad4 a j).toNat = a.toNat + 4 * j := ad4_toNat (by omega)
        have e3 : (ad4 a (i + 1)).toNat = a.toNat + 4 * (i + 1) := ad4_toNat (by omega)
        have b3 := z2.1
        exact ⟨w', (k3 _ (by omega) fun e => c (by have := congrArg BitVec.toNat e; omega)).trans w1', (q1 NoW).nm ((z.le_dec (k := 0) (Z := NoW)).nm w2')⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_rec_pins`** accepts only if `targetRecPins` does; the tag 7 has the places of the recursors. -/
theorem Kx.recPins (x : Kx V G g0 s) (h : x.Phs pl B ns F cv p cap es) (hN : x.Nt) (hrn : ∀ r, r < B.rcs.length → ∀ w, ld32 C s.mem (rwR r + 0) = some w → w.toNat < G.nnm) (hC : x.NmC 292059873280 60 B.rcs.length fun r => (B.rcD r).lps) (h7 : ∀ n, F n 7 = 0) (hnd : B.names.Nodup) :
    wp (Nm.l_ind_rec_pins C) (fun _ s' => ∃ (y : Kx V G g0 s') (F' : Name → Nat → W), x.Le x.top ImW y ∧ y.Im F' ∧ (∀ n t, t ≠ 7 → F' n t = F n t) ∧ (∀ n, F' n 7 = posW ((List.range B.rcs.length).findIdx? fun r => (B.rcD r).nm == n)) ∧ ((List.range B.rcs.length).map fun r => (B.rcD r).nm).Nodup ∧
      allcN B.gm B.cts.length B.tys.length = List.range B.cts.length ∧ ∀ s0, targetRecPins (m := CheckM) ((B.shc ns cv).withSort s0) B.block = .ok ()) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hT := h.tab
  have hnt := hT.ntl; have hnr := hT.nrl; have hnc := hT.ncl
  obtain ⟨t0, a1, a2, a3⟩ := (hT.ty 0 h.nt0).nm
  have hR : x.RcN (fun r => (ld32 C s.mem (rwR r + 0)).getD 0) (fun r => B.tgt (B.rcD r)) B.rcs.length := fun r hr => by
    obtain ⟨w, w1, -⟩ := (hT.rc r hr).nm
    exact ⟨by dsimp only; rw [w1]; rfl, h.tg r hr⟩
  have hX : ∀ r, r < B.rcs.length → x.NmX ((ld32 C s.mem (rwR r + 0)).getD 0) (B.rcD r).nm := fun r hr => by
    obtain ⟨w, w1, w2, w3⟩ := (hT.rc r hr).nm
    rw [w1, BlE.rcD_eq hr]
    exact w2.x w3 (hrn r hr w w1)
  have hTl : ∀ r, r < B.rcs.length → B.tgt (B.rcD r) < 2 ^ 32 := fun r _ => by have := B.tgt_le (B.rcD r); omega
  dsimp only [Nm.l_ind_rec_pins, Nm.s_ind_rec_pins]
  have l0 := x.le_dec (k := x.top) (Z := NoW)
  refine wp_retS (wp_seqS (wp_call ((x.dec.pinsLps (l0.ltN (Z := NoW) (S := fun _ => False) |>.tab hT (fun _ q => q.elim) fun _ q => q.elim) h.nt0 (h.eT _ (List.getElem_mem h.nt0)) ⟨h.lps.nms, h.lps.lsv, h.lps.ptr, h.lps.nlp⟩ ⟨h.elm.lg, h.elm.el, h.elm.no⟩ (f := fun r => (B.rcD r).lps) (fun i hi => hC i hi)).imp (fun _ s1 ⟨y1, u1, P1⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)))
  have x1 : x.Le x.top NoW y1 := l0.trans u1 (Nat.le_refl _)
  have x1d := x1.trans (y1.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  have cel : ∀ {s2 : St σ} {y : Kx V G g0 s2}, x.Le x.top NoW y → ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292058824704 → s2.mem q = s.mem q := fun l q hq => l.ps _ (by unfold Pst; omega) id
  show wp _ _ _ _
  refine wp_call ((y1.dec.pinsOwn (names := B.names) (x1d.nt hN) (x1d.mem (h.im.mem h.f1) noImW) hnr hnt (List.length_map _) ((cel x1d _ (by decide)).trans hT.nt) ((cel x1d _ (by decide)).trans hT.nr) (hR.keep hnr x1d fun _ q => q.elim) hTl (fun r hr => x1d.nmX (hX r hr))).imp (fun w s2 ⟨y2, u2, hw, P2, P3⟩ => wp_popS (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  subst hw
  have x2 : x.Le x.top NoW y2 := x1d.trans (u2.mono (k' := x.top) x1.top fun _ q => q) (Nat.le_refl _)
  have x2d := x2.trans (y2.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine wp_call ((y2.dec.pinsAux (x2d.nt hN) hnr hnt (cntA_le _ _ _) ((cel x2d _ (by decide)).trans hT.nt) ((cel x2d _ (by decide)).trans hT.nr) ((x2d.half (by decide) (by decide) fun _ q => q.elim).trans a1) (x2d.nm a2) (hR.keep hnr x2d fun _ q => q.elim) hTl (fun r hr => x2d.nmX (hX r hr))).imp (fun _ s3 ⟨y3, u3, P4⟩ => wp_pure (wp_seqS ?_)) fun _ _ _ q => wp_throw q)
  have x3 : x.Le x.top NoW y3 := x2d.trans (u3.mono (k' := x.top) x2.top fun _ q => q) (Nat.le_refl _)
  have x3d := x3.trans (y3.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine wp_call ((y3.dec.pinsDup (x3d.im h.im noImW) h7 hnr ((cel x3d _ (by decide)).trans hT.nr) (hR.keep hnr x3d fun _ q => q.elim) (nms := fun r => (B.rcD r).nm) (fun r hr => x3d.nm ((hX r hr).nm hN))).imp (fun _ s4 ⟨y4, F', u4, i1, i2, i3, i4⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have x4 : x.Le x.top ImW y4 := x3d.no.trans (u4.mono (k' := x.top) x3.top fun _ q => q) (Nat.le_refl _)
  have cel4 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292058824704 → s4.mem q = s.mem q := fun q hq => x4.ps _ (by unfold Pst; omega) fun z => by have := ownIm z; omega
  show wp _ _ _ _
  have hgn : gpo B.gm B.cts.length B.tys.length ≤ B.cts.length := gpo_le
  refine wp_ev ((y4.dm _ _ (by decide)).trans (congrArg some ((cel4 _ (by decide)).trans hT.nc))) (wp_ev ((y4.dm _ _ (by decide)).trans (congrArg some ((cel4 _ (by decide)).trans h.na))) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => ?_))
  have q := nw_inj (by omega) (by omega) (Classical.not_not.1 q)
  refine wp_ev ((y4.dm _ _ (by decide)).trans (congrArg some ((cel4 _ (by decide)).trans h.al))) (wp_popS (wp_seqS (wp_popS ?_)))
  have hbd := h.bd
  refine wp_count (a := 0) (b := 2) (n := B.cts.length) (by omega) (fun i vs s5 => i ≤ B.cts.length ∧ vs = [nw i, plP pl, nw B.cts.length, nw (cntA (fun r => B.tgt (B.rcD r)) B.tys.length B.rcs.length)] ∧ s5.mem = s4.mem ∧ s5.ffi = s4.ffi ∧ ∀ k, k < i → (allcN B.gm B.cts.length B.tys.length)[k]? = some k)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, rfl, rfl, fun r h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, m1, m2, P5⟩
    have ea : allcN B.gm B.cts.length B.tys.length = List.range B.cts.length := by
      refine List.ext_getElem? fun k => ?_
      by_cases c : k < B.cts.length
      · rw [P5 k c, List.getElem?_range c]
      · rw [List.getElem?_eq_none (by rw [allcN_len]; omega), List.getElem?_eq_none (by rw [List.length_range]; omega)]
    refine wp_pure (X := X) ⟨y4.still m1 m2, F', x4.trans (y4.le_still m1 m2) (Nat.le_refl _), (y4.le_still (k := 0) (Z := NoW) m1 m2).im i1 noImW, i2, i3, i4, ea, fun s0 => BlE.pins_ok h.nt0 hnd P1 P2 P3 (fun r hr ht => ?_) i4 ea⟩
    exact P4 r hr ht
  rintro i vs s5 hi ⟨-, rfl, m1, m2, P5⟩
  obtain ⟨m, hm, k, hk, ek⟩ := gpo_split (f := B.gm) (n := B.cts.length) (m := B.tys.length) (a := i) (by omega)
  have hr := h.pg m hm k hk
  have hat := allcN_at hk hm
  rw [← ek] at hat
  have hj : (gpu B.gm B.cts.length m)[k] < B.cts.length := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hk)).1
  generalize (gpu B.gm B.cts.length m)[k] = j at hr hj hat
  have hpn := pl_at (o := pl + i) (by omega)
  rw [show pl + gpo B.gm B.cts.length m + k = pl + i by omega] at hr
  refine wp_ev (a := nw j) (by show ld32 C s5.mem (plP pl + nw i <<< (2 : Nat)) = _; rw [pl_add (by omega), m1]; exact (x4.half (by omega) (by omega) fun q z => by have := ownIm z; omega).trans hr) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ⟨hi, ?_, m1, m2, fun k' hk' => ?_⟩)
  · show [nw i + 1, _, _, _] = _
    rw [e1]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with c | rfl
    · exact P5 k' c
    · rw [hat, nw_inj (a := j) (b := k') (by omega) (by omega) (Classical.not_not.1 q)]

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.pinsLps
#print axioms ConPanqueque.Lift.Front.Kx.recPins
