import ConPanqueque.Lift.Trial.VdInv
import ConPanqueque.Lift.Trial.LnLine

/-!
# Trial: the checks of a block

**`ind_validate_wp`**: when `ind_validate` returns, what con-leche's `validateIndF` asks holds of the records (`VdOk`), and the constructors stand in the block's order.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {F : W → Prop} {p : W} {n z : Nat} {s : St σ} {Ex : Nat → W → Prop} {J : List Nat → St σ → Prop} {Pw : W → Prop} {D : RdB} {s0 x y : St σ}
  {pi : Nat → Nat} {so : Nat → Option Nat} {rn : Nat → Option W}

/-- **What the checks have found**: `npd` is the number of parameters, `kss` the records of each type's constructors. -/
structure VdOk (C : Ctx) (s : St σ) (Ex : Nat → W → Prop) (D : RdB) (pi : Nat → Nat) (so : Nat → Option Nat) (rn : Nat → Option W) (npd : Nat) (s0 s1 : St σ) (kss : List (List Nat)) (x : St σ) : Prop where
  vi : VI C s Ex D pi npd s0 s1 kss [] x
  len : kss.length = D.tys.length
  un : ∀ k (h : k < D.tys.length), D.tys[k].isUnsafe = false
  fl : blockFlagsErr D.tys = none
  hf : ∃ b, x.mem 292057776240 = bW b ∧ (b = true ↔ D.tys ≠ [] ∧ ∀ t ∈ D.tys, t.flags.isSome = true)
  hd : npd = (D.tys.map (·.numParams)).head?.getD 0
  np : ∀ k (h : k < D.tys.length), D.tys[k].numParams = npd
  nc : x.mem 292057776168 = nw npd
  al : ∀ k (h : k < D.tys.length), AllOk C s.mem D.tys D.tys[k].all
  ar : ∀ k (h : k < D.rcs.length), AllOk C s.mem D.tys D.rcs[k].all
  su : (D.tys.map (·.ctors.length)).sum = D.cts.length
  rc : (∀ k (h : k < D.tys.length), D.tys[k].numNested = 0) → ∀ k (h : k < D.rcs.length), D.rcs[k].numParams = npd ∧ D.rcs[k].numMotives = D.tys.length ∧ D.rcs[k].numMinors = D.cts.length ∧
    ∀ v, rn D.rcs[k].cv.name = some v → ∀ i (hi : i < D.tys.length), NidR C s.mem D.tys[i].cv.name v → ∀ m, so D.tys[i].cv.type = some m → npd + D.rcs[k].numIndices = m

theorem Vs.dec (h : Vs s0 x) : Vs s0 x.dec := ⟨h.ffi, h.out⟩
theorem up_f (m : W → W) (a : W) : upd1 m a 0 a = bW false := by rw [upd1_self]; rfl
theorem up_t (m : W → W) (a : W) : upd1 m a 1 a = bW true := by rw [upd1_self]; rfl
theorem hd_get : ∀ {l : List IndTypeRec} (h : 0 < l.length), (l.map (·.numParams)).head?.getD 0 = l[0].numParams
  | _ :: _, _ => rfl
theorem nw_pred (k : Nat) : nw (k + 1) - 1 = nw k := by rw [← nw_succ]; exact BitVec.add_sub_cancel _ _
theorem setF_set (f : Nat → W) (i : Nat) (a b : W) : setF (setF f i a) i b = setF f i b := funext fun j => by
  unfold setF
  by_cases c : j = i
  · rw [ite_eq_left c, ite_eq_left c]
  · rw [ite_eq_right c, ite_eq_right c, ite_eq_right c]
theorem cg2 {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (h : a = a') (h' : b = b') : f a b = f a' b' := by rw [h, h']

theorem lt_snoc {P : Nat → Prop} {i : Nat} (h : ∀ k, k < i → P k) (h' : P i) : ∀ k, k < i + 1 → P k := fun k hk => by
  by_cases c : k = i
  · rw [c]; exact h'
  · exact h k (by omega)

/-- An `all` list is compared. -/
theorem all_step {tys : List IndTypeRec} {us : List Nat} {j : Nat} {w w' : W} (h1 : j < us.length) (h2 : j < tys.length) (a : NidR C s.mem us[j] w) (b : NidR C s.mem tys[j].cv.name w') (e : w = w') : SameN C s.mem us[j] tys[j].cv.name := ⟨w, a, by rw [e]; exact b⟩

theorem sum_take_succ {l : List Nat} {i : Nat} (h : i < l.length) : (l.take (i + 1)).sum = (l.take i).sum + l[i] := by rw [List.take_succ_eq_append_getElem h, List.sum_append]; simp

theorem sum_take_le {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x < b) : ∀ i, (l.take i).sum ≤ i * b := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases c : i < l.length
    · rw [sum_take_succ c, Nat.succ_mul]; have := h _ (List.getElem_mem c); omega
    · rw [List.take_of_length_le (by omega), ← List.take_of_length_le (i := i) (by omega : l.length ≤ i), Nat.succ_mul]; omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
/-- **The checks of a block.** -/
theorem ind_validate_wp (K : IbK C X F p n z s Ex J Pw) (V : VdK C X F s Ex pi so rn) (h : IbI C F s Ex J D s0) {Q : W → St σ → Prop} (hQ : ∀ npd s1 kss x, VdOk C s Ex D pi so rn npd s0 s1 kss x → Q 0 x) : wp (Nm.l_ind_validate C) Q X s0 := by
  have hA := K.rc.A
  have ntl := h.ntl; have ncl := h.ncl; have nrl := h.nrl
  have c24 : ∀ {us : List Nat} {m : W → W} {pl o : Nat}, LsR C s.mem m pl o us → us.length < 16777216 := fun h => h.len
  dsimp only [Nm.l_ind_validate, Nm.s_ind_validate]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.nt, h.nc, h.nr]
  refine wp_retS ?_
  -- unsafe
  refine wp_seqI (fun vs x => vs = [nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Vt s0 x ∧ ∀ k (h : k < D.tys.length), D.tys[k].isUnsafe = false)
    (wp_popS (wp_for (fun i vs x => vs = [nw i, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Vt s0 x ∧ ∀ k, k < i → ∀ (h : k < D.tys.length), D.tys[k].isUnsafe = false) D.tys.length (by omega)
      (by rintro i _ x ⟨rfl, _⟩; rfl) ?_ (by rintro _ x ⟨rfl, a, b⟩; exact ⟨rfl, a, fun k h => b k h h⟩) ⟨rfl, .rfl' _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩)) ?_
  · rintro i _ x hi ⟨rfl, v, u⟩
    obtain ⟨f, o, c, a, rw1, tf, -⟩ := v.ty h hi
    nrm
    refine wp_ev (rw1 11 (by decide)) ?_
    rw [tf.us]
    refine wp_ite (fun c => wp_pure ⟨congrArg (fun q => [q, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v.dec, lt_snoc u fun _ => bW_0 c⟩) fun _ => wp_throw (K.rc.dec _)
  rintro _ x ⟨rfl, v1, un⟩
  -- the flags
  refine wp_seqI (fun vs x => vs = [nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Vt s0 x ∧ blockFlagsErr D.tys = none ∧ ∃ b, x.mem 292057776240 = bW b ∧ (b = true ↔ D.tys ≠ [] ∧ ∀ t ∈ D.tys, t.flags.isSome = true)) (wp_popS ?_) ?_
  · refine wp_seqI (fun vs x => ∃ a b, a + b = D.tys.length ∧ vs = [nw b, nw a, nw D.tys.length, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Vt s0 x ∧ (b = 0 → ∀ k (h : k < D.tys.length), flW D.tys[k] >>> 8 &&& 31 = 31) ∧ (a = 0 → ∀ k (h : k < D.tys.length), flW D.tys[k] >>> 8 &&& 31 = 0) ∧
        (0 < b → ∃ k, ∃ (h : k < D.tys.length), flW D.tys[k] >>> 8 &&& 31 = 0))
      (wp_for (fun i vs x => ∃ a b, a + b = i ∧ vs = [nw b, nw a, nw i, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Vt s0 x ∧ (b = 0 → ∀ k, k < i → ∀ (h : k < D.tys.length), flW D.tys[k] >>> 8 &&& 31 = 31) ∧ (a = 0 → ∀ k, k < i → ∀ (h : k < D.tys.length), flW D.tys[k] >>> 8 &&& 31 = 0) ∧
        (0 < b → ∃ k, ∃ (h : k < D.tys.length), flW D.tys[k] >>> 8 &&& 31 = 0)) D.tys.length (by omega)
        (by rintro i _ x ⟨a, b, _, rfl, _⟩; rfl) ?_ (by rintro _ x ⟨a, b, e, rfl, v, h1, h2, h3⟩; exact ⟨a, b, e, rfl, v, fun e k h => h1 e k h h, fun e k h => h2 e k h h, h3⟩)
        ⟨0, 0, rfl, rfl, v1, fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ k hk => absurd hk (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩) ?_
    · rintro i _ x hi ⟨a, b, e, rfl, v, h1, h2, h3⟩
      obtain ⟨f, o, c, al, rw1, tf, -⟩ := v.ty h hi
      nrm
      refine wp_ev (rw1 10 (by decide)) ?_
      rw [tf.fl]
      refine wp_popS (wp_seqS (wp_ite (fun c => wp_pure ?_) fun c => wp_ite (fun c0 => wp_pure ?_) fun _ => wp_throw (V.bad _)))
      · show wp _ _ _ _
        nrm
        exact wp_pure ⟨a + 1, b, by omega, cg2 (fun q r => [nw b, q, r, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ a) (nw_succ i), v.dec, fun e => lt_snoc (h1 e) fun _ => c, fun e => absurd e (Nat.succ_ne_zero _), h3⟩
      · show wp _ _ _ _
        nrm
        exact wp_pure ⟨a, b + 1, by omega, cg2 (fun q r => [q, nw a, r, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ b) (nw_succ i), v.dec, fun e => absurd e (Nat.succ_ne_zero _), fun e => lt_snoc (h2 e) fun _ => c0, fun _ => ⟨i, hi, c0⟩⟩
    rintro _ x ⟨a, b, e, rfl, v, h1, h2, h3⟩
    nrm
    have z0 : ∀ {q : Nat}, q < 2 ^ 32 → nw q = 0 → q = 0 := fun hq e => nw_inj (by omega) (by decide) e
    have fin : (a = 0 ∨ b = 0) → wp (PM.upd (fun x => st64 C x 292057776240 0) (if nw D.tys.length = 0 then PM.pure (SR.norm [nw b, nw a, nw D.tys.length, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) else if nw a = nw D.tys.length then
        PM.upd (fun x => st64 C x 292057776240 1) (PM.pure (SR.norm [nw b, nw a, nw D.tys.length, nw D.rcs.length, nw D.cts.length, nw D.tys.length])) else PM.pure (SR.norm [nw b, nw a, nw D.tys.length, nw D.rcs.length, nw D.cts.length, nw D.tys.length])))
        (popQ (fun vs => vs.tail.tail.tail) (midQ (fun vs x => vs = [nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Vt s0 x ∧ blockFlagsErr D.tys = none ∧ ∃ b, x.mem 292057776240 = bW b ∧ (b = true ↔ D.tys ≠ [] ∧ ∀ t ∈ D.tys, t.flags.isSome = true)) (retQ Q))) X x := fun hab => by
      have hfl : blockFlagsErr D.tys = none := flags_ok (hab.elim (fun e => .inr fun t ht => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht; exact h2 e k hk) fun e => .inl fun t ht => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht; exact h1 e k hk)
      refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_ite (fun c => wp_pure ⟨rfl, ?_, hfl, false, up_f x.mem 292057776240, ?_⟩) fun c => wp_ite (fun c1 => wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, ?_, hfl, true, up_t (upd1 x.mem 292057776240 0) 292057776240, ?_⟩)) fun c1 => wp_pure ⟨rfl, ?_, hfl, false, up_f x.mem 292057776240, ?_⟩)
      · exact v.tr rfl fun q _ hq => upd1_ne _ _ hq
      · have := z0 (by omega) c
        exact ⟨fun h => absurd h (by decide), fun h => absurd (List.length_eq_zero_iff.mp this) h.1⟩
      · exact v.tr rfl fun q _ hq => (upd1_ne _ _ hq).trans (upd1_ne _ _ hq)
      · have e1 := nw_inj (by omega) (by omega) c1
        refine ⟨fun _ => ⟨fun e => c (by rw [e]; rfl), fun t ht => ?_⟩, fun _ => rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
        exact (flW_marks _).1.1 (h1 (by omega) k hk)
      · exact v.tr rfl fun q _ hq => upd1_ne _ _ hq
      · refine ⟨fun h => absurd h (by decide), fun hh => ?_⟩
        have hb : 0 < b := Nat.pos_of_ne_zero fun e0 => c1 (by rw [show a = D.tys.length by omega])
        obtain ⟨k, hk, e1⟩ := h3 hb
        have := (flW_marks _).1.2 (hh.2 _ (List.getElem_mem hk))
        rw [e1] at this; exact absurd this (by decide)
    refine wp_seqS (wp_ite (fun c => wp_pure ?_) fun c => wp_ite (fun c0 => wp_pure ?_) fun _ => wp_throw (V.bad _))
    · show wp _ _ _ _
      nrm
      exact fin (.inl (z0 (by omega) c))
    · show wp _ _ _ _
      nrm
      exact fin (.inr (z0 (by omega) c0))
  rintro _ x ⟨rfl, v2, hfl, hfb⟩
  -- the number of parameters
  obtain ⟨npd, hnpd⟩ : ∃ q, q = (D.tys.map (·.numParams)).head?.getD 0 := ⟨_, rfl⟩
  refine wp_popS (wp_seqI (fun vs x => vs = [nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Vt s0 x ∧ npd < 1073741824 ∧ ∃ b, x.mem 292057776240 = bW b ∧ (b = true ↔ D.tys ≠ [] ∧ ∀ t ∈ D.tys, t.flags.isSome = true)) ?_ ?_)
  · nrm
    refine wp_ite (fun c => ?_) fun c => ?_
    · have e0 : D.tys.length = 0 := nw_inj (by omega) (by decide) c
      have e0 := List.length_eq_zero_iff.mp e0
      have : npd = 0 := by rw [hnpd, e0]; rfl
      subst this
      exact wp_pure ⟨rfl, v2, by decide, hfb⟩
    · have h0 : 0 < D.tys.length := Nat.pos_of_ne_zero fun e => c (by rw [e]; rfl)
      obtain ⟨f, o, c, al, rw1, tf, -⟩ := v2.ty h h0
      have : npd = D.tys[0].numParams := by rw [hnpd]; exact hd_get h0
      refine wp_ev (rw1 12 (by decide)) (wp_pure ⟨by rw [tf.np, this], v2, by rw [this]; exact tf.npl, hfb⟩)
  rintro _ x ⟨rfl, v3, lnp, hfb⟩
  refine wp_seqI (fun vs x => vs = [nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Vt s0 x ∧ (∀ k (h : k < D.tys.length), D.tys[k].numParams = npd) ∧ ∃ b, x.mem 292057776240 = bW b ∧ (b = true ↔ D.tys ≠ [] ∧ ∀ t ∈ D.tys, t.flags.isSome = true))
    (wp_popS (wp_for (fun i vs x => vs = [nw i, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Vt s0 x ∧ (∀ k, k < i → ∀ (h : k < D.tys.length), D.tys[k].numParams = npd) ∧ ∃ b, x.mem 292057776240 = bW b ∧ (b = true ↔ D.tys ≠ [] ∧ ∀ t ∈ D.tys, t.flags.isSome = true)) D.tys.length (by omega)
      (by rintro i _ x ⟨rfl, _⟩; rfl) ?_ (by rintro _ x ⟨rfl, a, b, c⟩; exact ⟨rfl, a, fun k h => b k h h, c⟩) ⟨rfl, v3, fun k hk => absurd hk (Nat.not_lt_zero _), hfb⟩)) ?_
  · rintro i _ x hi ⟨rfl, v, u, hfb⟩
    obtain ⟨f, o, c, a, rw1, tf, -⟩ := v.ty h hi
    nrm
    refine wp_ev (rw1 12 (by decide)) ?_
    rw [tf.np]
    refine wp_ite (fun _ => wp_throw (K.rc.dec _)) fun c => wp_pure ⟨congrArg (fun q => [q, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v.dec, lt_snoc u fun _ => ?_, hfb⟩
    exact nw_inj (Nat.lt_trans tf.npl (by decide)) (by omega) (Decidable.not_not.mp c)
  rintro _ x ⟨rfl, v4, hnp, hfb⟩
  nrm
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  refine wp_gn (P := fun y => y.mem = upd1 x.mem 292057776168 (nw npd) ∧ y.ffi = x.ffi) ⟨rfl, rfl⟩ fun x5 h5 => ?_
  have v5 : Vt s0 x5 := v4.tr h5.2 fun q hq _ => by rw [h5.1]; exact upd1_ne _ _ hq
  obtain ⟨n5, b5⟩ : x5.mem 292057776168 = nw npd ∧ ∃ b, x5.mem 292057776240 = bW b ∧ (b = true ↔ D.tys ≠ [] ∧ ∀ t ∈ D.tys, t.flags.isSome = true) :=
    ⟨by rw [h5.1, upd1_self], by rw [h5.1, upd1_ne _ _ (by decide)]; exact hfb⟩
  clear h5 hfb v4 v3 v2 v1
  -- from here on the state's words stay, up to the marks
  have all : ∀ {us : List Nat} {o : Nat} {x : St σ} (Q : SR → St σ → Prop) (L : W → W → List W), LsR C s.mem x.mem D.pl o us → Vt s0 x → us.length = D.tys.length → (∀ a b, L a b = a :: b :: (L 0 0).drop 2) → (∀ a b, (L a b).getD 6 0 = nw D.tys.length) →
      (∀ y, Sme x y → AllOk C s.mem D.tys us → Q (.norm (L (nw D.tys.length) (292326211584 + nw o <<< (2 : Nat)))) y) →
      wp (PM.while (fun x1 x2 => some (if x1.getD 0 0 < x1.getD 6 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + x.getD 0 0 <<< 2)) fun v => PM.ev (fun s => ld32 C s.mem (292058824704 + x.getD 0 0 <<< 6 + 0)) fun v_3 =>
        if v ≠ v_3 then PM.throw (nm [69, 114, 114]) 14 else PM.pure (SR.norm (x.set 0 (x.getD 0 0 + 1)))) (L 0 (292326211584 + nw o <<< (2 : Nat)))) Q X x := by
    intro us o x Q L hl v e hL h6 hK
    refine wp_for (fun i vs y => vs = L (nw i) (292326211584 + nw o <<< (2 : Nat)) ∧ Sme x y ∧ ∀ j, j < i → ∀ (h : j < us.length) (h' : j < D.tys.length), SameN C s.mem us[j] D.tys[j].cv.name) D.tys.length (by omega)
      (by rintro i _ y ⟨rfl, _⟩; rw [h6, hL]; rfl) ?_ (by rintro _ y ⟨rfl, a, b⟩; exact hK y a ⟨e, fun j h h' => b j h' h h'⟩) ⟨rfl, .rfl' _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rintro i _ y hi ⟨rfl, hy, u⟩
    obtain ⟨w, g1, g2⟩ := hl.get (j := i) (by omega)
    obtain ⟨f, o', c, a, rw1, tf, -⟩ := (v.sm hy).ty h hi
    rw [hL]
    nrm
    refine wp_ev (by rw [show y.dec.mem = x.mem from hy.1]; exact g1) (wp_ev (rw1 0 (by decide)) (wp_ite (fun _ => wp_throw (V.bad _)) fun c => wp_pure ⟨?_, hy.dec, lt_snoc u fun h1 h2 => all_step h1 h2 g2 tf.nm (Decidable.not_not.mp c)⟩))
    rw [hL (nw (i + 1)), ← nw_succ]
  -- the `all` lists
  refine wp_seqI (fun vs x => vs = [nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme x5 x ∧ (∀ k (h : k < D.tys.length), AllOk C s.mem D.tys D.tys[k].all))
    (wp_popS (wp_for (fun i vs x => vs = [nw i, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme x5 x ∧ ∀ k, k < i → ∀ (h : k < D.tys.length), AllOk C s.mem D.tys D.tys[k].all) D.tys.length (by omega)
      (by rintro i _ x ⟨rfl, _⟩; rfl) ?_ (by rintro _ x ⟨rfl, a, b⟩; exact ⟨rfl, a, fun k h => b k h h⟩) ⟨rfl, .rfl' _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩)) ?_
  · rintro i _ x hi ⟨rfl, v, u⟩
    obtain ⟨f, o, c, a, rw1, tf, -, -, la⟩ := (v5.sm v).ty h hi
    nrm
    refine wp_ev (rw1 9 (by decide)) ?_
    rw [tf.an]
    refine wp_ite (fun _ => wp_throw (V.bad _)) fun c => wp_ev (rw1 8 (by decide)) ?_
    rw [tf.al]
    refine wp_popS (wp_seqS (all _ (fun a b => [a, b, nw i, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) la (v5.sm v).dec (nw_inj (Nat.lt_trans la.len (by decide)) (by omega) (Decidable.not_not.mp c)) (fun _ _ => rfl) (fun _ _ => rfl) fun y hy ha => ?_))
    show wp _ _ _ _
    nrm
    exact wp_pure ⟨congrArg (fun q => [q, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), ⟨hy.1.trans v.1, hy.2.trans v.2⟩, lt_snoc u fun _ => ha⟩
  rintro _ x6 ⟨rfl, v6, hal⟩
  refine wp_seqI (fun vs x => vs = [nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme x5 x ∧ (∀ k (h : k < D.rcs.length), AllOk C s.mem D.tys D.rcs[k].all))
    (wp_popS (wp_for (fun i vs x => vs = [nw i, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme x5 x ∧ ∀ k, k < i → ∀ (h : k < D.rcs.length), AllOk C s.mem D.tys D.rcs[k].all) D.rcs.length (by omega)
      (by rintro i _ x ⟨rfl, _⟩; rfl) ?_ (by rintro _ x ⟨rfl, a, b⟩; exact ⟨rfl, a, fun k h => b k h h⟩) ⟨rfl, v6, fun k hk => absurd hk (Nat.not_lt_zero _)⟩)) ?_
  · rintro i _ x hi ⟨rfl, v, u⟩
    obtain ⟨f, o, a, r0, rw1, tf, -, la, -⟩ := (v5.sm v).rc h hi
    nrm
    refine wp_ev (rw1 11 (by decide)) ?_
    rw [tf.an]
    refine wp_ite (fun _ => wp_throw (V.bad _)) fun c => wp_ev (rw1 10 (by decide)) ?_
    rw [tf.al]
    refine wp_popS (wp_seqS (all _ (fun a b => [a, b, nw i, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) la (v5.sm v).dec (nw_inj (Nat.lt_trans la.len (by decide)) (by omega) (Decidable.not_not.mp c)) (fun _ _ => rfl) (fun _ _ => rfl) fun y hy ha => ?_))
    show wp _ _ _ _
    nrm
    exact wp_pure ⟨congrArg (fun q => [q, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), ⟨hy.1.trans v.1, hy.2.trans v.2⟩, lt_snoc u fun _ => ha⟩
  rintro _ x7 ⟨rfl, v7, har⟩
  clear v6 x6 all
  -- the number of the listed constructors
  have sb : ∀ i, i ≤ D.tys.length → ((D.tys.map (·.ctors.length)).take i).sum ≤ 16384 * 16777216 := fun i hi => by
    refine Nat.le_trans (sum_take_le (b := 16777216) (fun q hq => ?_) i) (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨f, o, c, a, -, -, -, lc, -⟩ := h.ty k hk
    exact lc.len
  refine wp_seqI (fun vs x => vs = [nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme x5 x ∧ (D.tys.map (·.ctors.length)).sum = D.cts.length)
    (wp_popS (wp_seqI (fun vs x => vs = [nw (D.tys.map (·.ctors.length)).sum, nw D.tys.length, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme x5 x)
      (wp_for (fun i vs x => vs = [nw ((D.tys.map (·.ctors.length)).take i).sum, nw i, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme x5 x) D.tys.length (by omega)
      (by rintro i _ x ⟨rfl, _⟩; rfl) ?_ (by rintro _ x ⟨rfl, a⟩; exact ⟨by rw [List.take_of_length_le (by rw [List.length_map]; exact Nat.le_refl _)], a⟩) ⟨rfl, v7⟩) ?_)) ?_
  · rintro i _ x hi ⟨rfl, v⟩
    obtain ⟨f, o, c, a, rw1, tf, -⟩ := (v5.sm v).ty h hi
    nrm
    refine wp_ev (rw1 7 (by decide)) ?_
    rw [tf.cn]
    refine wp_pure ⟨cg2 (fun q r => [q, r, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) ?_ (nw_succ i), v.dec⟩
    rw [sum_take_succ (by rw [List.length_map]; exact hi), List.getElem_map]
    exact (BitVec.ofNat_add ..).symm
  · rintro _ x ⟨rfl, v⟩
    nrm
    refine wp_ite (fun _ => wp_throw (V.bad _)) fun c => wp_pure ⟨rfl, v, ?_⟩
    have := sb D.tys.length (Nat.le_refl _)
    rw [List.take_of_length_le (by rw [List.length_map]; exact Nat.le_refl _)] at this
    exact nw_inj (by omega) (by omega) (Decidable.not_not.mp c)
  rintro _ x8 ⟨rfl, v8, hsu⟩
  clear v7 x7
  have k1 : (292061970432 : W).toNat = 292061970432 := rfl
  have k2 : (292066164736 : W).toNat = 292066164736 := rfl
  -- the marks
  refine wp_seqI (fun vs x => vs = [nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ x.ffi = x8.ffi ∧ ∀ q : W, ¬ (294205259776 ≤ q.toNat ∧ q.toNat < 294742130688) → x.mem q = x8.mem q)
    (wp_popS (wp_for (fun i vs x => vs = [nw i, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ x.ffi = x8.ffi ∧ ∀ q : W, ¬ (294205259776 ≤ q.toNat ∧ q.toNat < 294742130688) → x.mem q = x8.mem q) D.cts.length (by omega)
      (by rintro i _ x ⟨rfl, _⟩; rfl) ?_ (by rintro _ x ⟨rfl, a, b⟩; exact ⟨rfl, a, b⟩) ⟨rfl, rfl, fun _ _ => rfl⟩)) ?_
  · rintro i _ x hi ⟨rfl, v, u⟩
    obtain ⟨f, o, rw1, tf, -⟩ := h.ct i hi
    have ea := rwA_nat (T := 292061970432) (k := i) (by omega) (by decide)
    have rw2 : RowK C x.mem (rwA 292061970432 i) f := rw1.congr (by omega) (by omega) fun q q1 q2 => by
      rw [u q (by omega), v8.1]
      refine v5.ic q (fun c => ?_) fun c => ?_ <;> (rw [c] at q1; rw [ea] at q1; exact absurd (Nat.le_trans (Nat.le_add_right _ _) q1) (by decide))
    nrm
    refine wp_ev rw2.r0 ?_
    have lf := K.nmb _ _ tf.nm
    have am := mkA_nat lf
    have a8 := align8_toNat (294205259776 + f 0 <<< (2 : Nat))
    obtain ⟨m', e1, -, -, e4⟩ := st32_frame (C := C) (m := x.mem) (a := 294205259776 + f 0 <<< (2 : Nat)) (nw i) (by omega) (hA _ (by omega) (by omega) (by omega))
    exact wp_upd e1 (wp_pure ⟨congrArg (fun q => [q, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v, fun q hq => (e4 q fun c => hq (by rw [c]; omega)).trans (u q hq)⟩)
  rintro _ x9 ⟨rfl, f9, o9⟩
  have v9 : Vs s0 x9 := (v5.sm v8).toVs.tr f9 fun q hq => o9 q fun c => hq (.inr (.inr (.inr c)))
  have c9 : ∀ q : W, q = 292057776168 ∨ q = 292057776240 → x9.mem q = x5.mem q := fun q hq => by
    rw [o9 q (by rcases hq with rfl | rfl <;> decide), v8.1]
  have V9 : VI C s Ex D pi npd s0 x9 [] [] x9 := VI.start h v9 fun q q1 q2 => by
    rw [o9 q (by omega), v8.1]
    refine v5.ic q (fun c => ?_) fun c => ?_ <;> (rw [c] at q1; exact absurd q1 (by decide))
  -- the records are taken
  refine wp_seqI (fun vs x => vs = [nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ ∃ kss, kss.length = D.tys.length ∧ VI C s Ex D pi npd s0 x9 kss [] x)
    (wp_popS (wp_for (fun i vs x => ∃ kss, kss.length = i ∧ vs = [nw (ordK kss ++ ([] : List Nat).map (·, kss.length)).length, nw i, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ VI C s Ex D pi npd s0 x9 kss [] x) D.tys.length (by omega)
      (by rintro i _ x ⟨kss, _, rfl, _⟩; rfl) ?_ (by rintro _ x ⟨kss, e, rfl, a⟩; exact ⟨rfl, kss, e, a⟩) ⟨[], rfl, rfl, V9⟩)) ?_
  · rintro _ _ x hi ⟨kss, rfl, rfl, VV⟩
    obtain ⟨ft, ot, ct, at', rwt, tft, -, lct, -⟩ := VV.vs.ty h hi
    have ltn := K.nmb _ _ tft.nm
    nrm
    refine wp_ev (rwt 6 (by decide)) (wp_ev (rwt 7 (by decide)) (wp_ev (rwt 0 (by decide)) ?_))
    rw [tft.co, tft.cn]
    refine wp_popS (wp_seqI (fun vs x => ∃ ks, ks.length = D.tys[kss.length].ctors.length ∧ vs = [ft 0, nw D.tys[kss.length].ctors.length, nw D.tys[kss.length].ctors.length, 292326211584 + nw ct <<< (2 : Nat), nw (ordK kss ++ ks.map (·, kss.length)).length, nw kss.length, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ VI C s Ex D pi npd s0 x9 kss ks x)
      (wp_for (fun j vs x => ∃ ks, ks.length = j ∧ vs = [ft 0, nw j, nw D.tys[kss.length].ctors.length, 292326211584 + nw ct <<< (2 : Nat), nw (ordK kss ++ ks.map (·, kss.length)).length, nw kss.length, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ VI C s Ex D pi npd s0 x9 kss ks x) D.tys[kss.length].ctors.length (by have := lct.len; omega)
        (by rintro i _ x ⟨kss, _, rfl, _⟩; rfl) ?_ (fun _ _ h => h) ⟨[], rfl, rfl, VV.sm (y := x.dec) ⟨rfl, rfl⟩⟩) ?_)
    · rintro _ _ y hj ⟨ks, rfl, rfl, VK⟩
      have lc' : LsR C s.mem y.mem D.pl ct D.tys[kss.length].ctors := by
        have := Nat.le_trans h.pll h.pcl
        refine lct.keep (Nat.le_refl _) this fun q q1 q2 => ?_
        have nq : ¬ VdW q := fun c => by
          rcases c with c | c | c | c
          · rw [c] at q1; exact absurd q1 (by decide)
          · rw [c] at q1; exact absurd q1 (by decide)
          · omega
          · omega
        exact (VK.vs.out q nq).trans (VV.vs.out q nq).symm
      obtain ⟨c, g1, g2⟩ := lc'.get hj
      have lc := K.nmb _ _ g2
      have am := mkA_nat lc
      obtain ⟨kv, g3⟩ := ld32_ex hA y.mem (a := 294205259776 + c <<< (2 : Nat)) (by omega) (by omega) (by omega)
      nrm
      refine wp_ev g1 (wp_ev g3 (wp_ite (fun _ => wp_throw (V.bad _)) fun c1 => ?_))
      have hk : kv.toNat < D.cts.length := by rw [BitVec.le_def, nw64 (by omega)] at c1; exact Nat.not_le.mp c1
      obtain ⟨k, ek⟩ : ∃ k, k = kv.toNat := ⟨_, rfl⟩
      obtain rfl : kv = nw k := by rw [ek]; unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [← ek] at hk; clear ek c1
      obtain ⟨f, l, ro1, cf, lsk⟩ := VK.ro k hk
      have ea := rwA_nat (T := 292061970432) (k := k) (by omega) (by decide)
      refine wp_ev ro1.r0 (wp_ite (fun _ => wp_throw (V.bad _)) fun c2 => wp_ev (ro1 9 (by decide)) (wp_ite (fun c3 => ?_) fun _ => wp_throw (V.bad _)))
      have n0 : f 0 = c := Decidable.not_not.mp c2
      have hn : k ∉ kss.flatten ++ ks := fun hm => by
        have c3 : (if k ∈ kss.flatten ++ ks then (1 : W) else 0) = 0 := c3
        rw [ite_eq_left hm] at c3; exact absurd c3 (by decide)
      have hlt := VK.lt hk hn
      obtain ⟨o, ho⟩ : ∃ o, o = (ordK kss ++ ks.map (·, kss.length)).length := ⟨_, rfl⟩
      have eb := rwA_nat (T := 292066164736) (k := o) (by omega) (by decide)
      rw [← ho] at hlt
      obtain ⟨m1, st1, r1, o1⟩ := ro1.st hA (by omega) (by omega) (by omega) (i := 9) (by decide) 1
      rw [setF_set, show lo32 1 = 1 from by decide] at r1
      refine wp_upd st1 ?_
      refine wp_gn (P := fun y1 => y1.mem = m1 ∧ y1.ffi = y.ffi) ⟨rfl, rfl⟩ fun y1 hy1 => ?_
      rw [← hy1.1] at r1 o1
      have VS1 : Vs s0 y1 := VK.vs.tr hy1.2 fun q hq => o1 q fun c => hq (.inr (.inr (.inl (by omega))))
      refine wp_ev (r1 6 (by decide)) ?_
      rw [← ho]
      refine wp_popS (wp_seqI (fun vs y2 => vs = [292061970432 + nw k <<< (6 : Nat), nw k, c, ft 0, nw ks.length, nw D.tys[kss.length].ctors.length, 292326211584 + nw ct <<< (2 : Nat), nw o, nw kss.length, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme y1 y2 ∧ ∀ ci, D.cts[k].cidx = some ci → ci = ks.length) ?_ ?_)
      · refine wp_ite (fun c4 => wp_pure ⟨rfl, .rfl' _, fun ci e => ?_⟩) fun c4 => wp_ite (fun _ => wp_throw (V.bad _)) fun c5 => wp_pure ⟨rfl, .rfl' _, fun ci e => ?_⟩
        · have q := cf.cx; rw [e] at q
          exact absurd (nw_inj (i := ci + 1) (n := 0) (by have := q.1; omega) (by decide) (q.2.symm.trans c4)) (Nat.succ_ne_zero _)
        · have q := cf.cx; rw [e] at q
          have c5 : f 6 - 1 = nw ks.length := Decidable.not_not.mp c5
          rw [q.2, nw_pred] at c5
          exact nw_inj (by have := q.1; omega) (by have := lct.len; omega) c5
      rintro _ y2 ⟨rfl, hy2, hcx⟩
      nrm
      refine wp_ev (by rw [hy2.1]; exact r1 7 (by decide)) ?_
      refine wp_seqI (fun vs y2 => vs = [292061970432 + nw k <<< (6 : Nat), nw k, c, ft 0, nw ks.length, nw D.tys[kss.length].ctors.length, 292326211584 + nw ct <<< (2 : Nat), nw o, nw kss.length, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme y1 y2 ∧ ∀ iw, D.cts[k].induct = some iw → SameN C s.mem iw D.tys[kss.length].cv.name) ?_ ?_
      · refine wp_ite (fun c4 => wp_pure ⟨rfl, hy2, fun iw e => ?_⟩) fun c4 => wp_ite (fun _ => wp_throw (V.bad _)) fun c5 => wp_pure ⟨rfl, hy2, fun iw e => ?_⟩
        · have q := cf.iu; rw [e] at q
          obtain ⟨u, q1, q2, q3, q4⟩ := q
          have c4 : f 7 = 0 := c4
          rw [q4] at c4
          have := congrArg BitVec.toNat c4
          rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl, show (0 : W).toNat = 0 from rfl] at this; omega
        · have q := cf.iu; rw [e] at q
          obtain ⟨u, q1, q2, q3, q4⟩ := q
          have c5 : f 7 - 1 = ft 0 := Decidable.not_not.mp c5
          rw [q4, show u + 1 - 1 = u from BitVec.add_sub_cancel _ _] at c5
          exact ⟨u, q1, by rw [c5]; exact tft.nm⟩
      rintro _ y3 ⟨rfl, hy3, hiu⟩
      nrm
      refine wp_ev (by rw [hy3.1]; exact r1 1 (by decide)) ?_
      opn
      have fy : FF F s y3.dec := (VS1.sm hy3).dec.ff K h
      have hpi := (V.pi _ _ y3.dec (fun _ _ => True) cf.ty fy).1
      refine wp_call (((V.pi _ _ y3.dec _ cf.ty fy).2 fun y4 hy4 => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      have hy4 : Sme y1 y4 := ⟨hy4.1.trans hy3.1, hy4.2.trans hy3.2⟩
      have R4 : RowK C y4.mem (rwA 292061970432 k) (setF f 9 1) := by rw [hy4.1]; exact r1
      refine wp_ev (R4 2 (by decide)) ?_
      rw [show setF f 9 1 2 = nw D.cts[k].numFields from cf.nf]
      refine wp_ite (fun _ => wp_throw (V.bad _)) fun c6 => wp_pure ?_
      have hnf : npd + D.cts[k].numFields = pi D.cts[k].cv.type := by
        have := cf.nfl; 
        refine nw_inj (by omega) (by omega) ?_
        rw [← Decidable.not_not.mp c6]; exact BitVec.ofNat_add ..
      show wp _ _ _ _
      nrm
      refine wp_cpy hA (a := rwA 292061970432 k) (d := rwA 292066164736 o) (by omega) (by omega) (by omega) (by omega) (by omega) fun y5 f5 h5 => ?_
      have R5 := R4.copy hA (b := rwA 292066164736 o) (by omega) (by omega) (by omega) (by omega) (by omega) h5.on
      obtain ⟨m6, st6, R6, o6⟩ := R5.st hA (by omega) (by omega) (by omega) (i := 8) (by decide) (ft 0)
      refine wp_upd st6 ?_
      obtain ⟨m7, st7, R7, o7⟩ := R6.st hA (by omega) (by omega) (by omega) (i := 9) (by decide) (nw kss.length)
      refine wp_upd st7 (wp_pure ?_)
      rw [Nd.lo32_of (w := ft 0) (by omega), lo_nw (v := kss.length) (by omega)] at R7
      have off : ∀ q : W, ¬ (292066164736 + 64 * o ≤ q.toNat ∧ q.toNat < 292066164736 + 64 * o + 64) → m7 q = y4.mem q := fun q hq => by
        rw [o7 q (by omega), o6 q (by omega)]
        exact h5.off q fun i hi c => hq (by rw [c, BitVec.toNat_add, nw64 (by omega)]; omega)
      have hp : PosOk C s.mem x9.mem pi npd D.cts D.tys[kss.length] ks.length k := ⟨hj, hk, ⟨c, g2, by rw [← n0]; exact cf.nm⟩, hcx, hiu, hnf, c, g2, by
        rw [← g3]; exact (ConPanqueque.Lift.Memo.ld32_congr (by omega) (VK.mks _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))).symm⟩
      refine ⟨ks ++ [k], by simp, ?_, VK.take h.ncl hi hk hn hp (by omega) (f5.trans (hy4.2.trans hy1.2)) (fun q q1 q2 => ?_) (f := f) (l := l) ?_ cf lsk tft.nm (by rw [← ho]; exact R7)⟩
      · rw [show (ordK kss ++ (ks ++ [k]).map (·, kss.length)).length = o + 1 by rw [ho]; simp [Nat.add_assoc], ← nw_succ, ← nw_succ]; rfl
      · show m7 q = _
        rw [off q (by rw [ho]; exact q2), hy4.1]; exact o1 q (by omega)
      · exact R4.congr (by omega) (by omega) fun q a1 a2 => off q (by omega)
    · rintro _ y ⟨ks, e1, rfl, VK⟩
      nrm
      have VN := VK.next hi e1
      have e2 : ordK (kss ++ [ks]) ++ ([] : List Nat).map (·, (kss ++ [ks]).length) = ordK kss ++ ks.map (·, kss.length) := by rw [ordK_snoc]; simp
      exact wp_pure ⟨kss ++ [ks], by simp, by rw [e2, ← nw_succ]; rfl, VN⟩
  rintro _ xa ⟨rfl, kss, lk, VV⟩
  -- nested occurrences
  refine wp_popS (wp_seqI (fun vs x => ∃ w : W, vs = [w, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme xa x ∧ ((∀ k (h : k < D.tys.length), D.tys[k].numNested = 0) → w = 0))
    (wp_popS (wp_for (fun i vs x => ∃ w : W, vs = [nw i, w, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme xa x ∧ ((∀ k (h : k < D.tys.length), D.tys[k].numNested = 0) → w = 0)) D.tys.length (by omega)
      (by rintro i _ x ⟨w, rfl, _⟩; rfl) ?_ (by rintro _ x ⟨w, rfl, a, b⟩; exact ⟨w, rfl, a, b⟩) ⟨0, rfl, .rfl' _, fun _ => rfl⟩)) ?_)
  · rintro i _ x hi ⟨w, rfl, v, u⟩
    obtain ⟨f, o, c, a, rw1, tf, -⟩ := (VV.vs.sm v).ty h hi
    nrm
    refine wp_ev (rw1 13 (by decide)) ?_
    rw [tf.nn]
    refine wp_seqS (wp_ite (fun c => wp_pure ?_) fun c => wp_pure ?_)
    · show wp _ _ _ _
      nrm
      exact wp_pure ⟨w, congrArg (fun q => [q, w, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v.dec, u⟩
    · show wp _ _ _ _
      nrm
      exact wp_pure ⟨1, congrArg (fun q => [q, 1, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v.dec, fun e => absurd (show nw D.tys[i].numNested = 0 by rw [e i hi]; rfl) c⟩
  rintro _ xb ⟨w, rfl, vb, hw⟩
  have fin : ∀ y, Sme xa y → ((∀ k (h : k < D.tys.length), D.tys[k].numNested = 0) → ∀ k (h : k < D.rcs.length), D.rcs[k].numParams = npd ∧ D.rcs[k].numMotives = D.tys.length ∧ D.rcs[k].numMinors = D.cts.length ∧
      ∀ v, rn D.rcs[k].cv.name = some v → ∀ i (hi : i < D.tys.length), NidR C s.mem D.tys[i].cv.name v → ∀ m, so D.tys[i].cv.type = some m → npd + D.rcs[k].numIndices = m) → Q 0 y := fun y hy hr =>
    have W := VV.sm hy
    hQ npd x9 kss y ⟨W, lk, un, hfl, by obtain ⟨b, e1, e2⟩ := b5; exact ⟨b, by rw [W.cl.2, c9 _ (.inr rfl)]; exact e1, e2⟩, hnpd, hnp, by rw [W.cl.1, c9 _ (.inl rfl)]; exact n5, hal, har, hsu, hr⟩
  nrm
  refine wp_seqI (fun _ y => Sme xa y ∧ ((∀ k (h : k < D.tys.length), D.tys[k].numNested = 0) → ∀ k (h : k < D.rcs.length), D.rcs[k].numParams = npd ∧ D.rcs[k].numMotives = D.tys.length ∧ D.rcs[k].numMinors = D.cts.length ∧
      ∀ v, rn D.rcs[k].cv.name = some v → ∀ i (hi : i < D.tys.length), NidR C s.mem D.tys[i].cv.name v → ∀ m, so D.tys[i].cv.type = some m → npd + D.rcs[k].numIndices = m)) ?_ fun _ y hy => wp_pure (fin y hy.1 hy.2)
  refine wp_ite (fun _ => ?_) fun c => wp_pure ⟨vb, fun e => absurd (hw e) c⟩
  refine wp_popS (wp_for (fun i vs x => vs = [nw i, w, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme xa x ∧ ∀ k, k < i → ∀ (h : k < D.rcs.length), D.rcs[k].numParams = npd ∧ D.rcs[k].numMotives = D.tys.length ∧ D.rcs[k].numMinors = D.cts.length ∧
      ∀ v, rn D.rcs[k].cv.name = some v → ∀ i (hi : i < D.tys.length), NidR C s.mem D.tys[i].cv.name v → ∀ m, so D.tys[i].cv.type = some m → npd + D.rcs[k].numIndices = m) D.rcs.length (by omega)
    (by rintro i _ x ⟨rfl, _⟩; rfl) ?_ (by rintro _ x ⟨rfl, a, b⟩; exact ⟨a, fun _ k h => b k h h⟩) ⟨rfl, vb, fun k hk => absurd hk (Nat.not_lt_zero _)⟩)
  rintro i _ x hi ⟨rfl, v, u⟩
  obtain ⟨f, o, a, r0, rw1, tf, -⟩ := (VV.vs.sm v).rc h hi
  have l1 := tf.npl; have l2 := tf.mol; have l3 := tf.mil; have l4 := tf.ixl
  nrm
  refine wp_ev (rw1 2 (by decide)) ?_
  rw [tf.np]
  refine wp_ite (fun _ => wp_throw (V.bad _)) fun c1 => wp_ev (rw1 3 (by decide)) ?_
  rw [tf.mo]
  refine wp_ite (fun _ => wp_throw (V.bad _)) fun c2 => wp_ev (rw1 4 (by decide)) ?_
  rw [tf.mi]
  refine wp_ite (fun _ => wp_throw (V.bad _)) fun c3 => wp_ev (rw1 0 (by decide)) ?_
  have c1 := nw_inj (by omega) (by omega) (Decidable.not_not.mp c1)
  have c2 := nw_inj (by omega) (by omega) (Decidable.not_not.mp c2)
  have c3 := nw_inj (by omega) (by omega) (Decidable.not_not.mp c3)
  have FX : ∀ {y : St σ}, Sme xa y → FF F s y := fun hy => (VV.vs.sm hy).ff K h
  refine wp_popS (wp_call ((V.isr _ _ _ _ tf.nm tf.n0 (FX v.dec.dec) fun y r hy hr => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x))
  have vy : Sme xa y := ⟨hy.1.trans v.1, hy.2.trans v.2⟩
  refine wp_popS (wp_seqI (fun vs y => vs = [r, f 0, nw i, w, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme xa y ∧ ∀ v, rn D.rcs[i].cv.name = some v → ∀ i' (hi : i' < D.tys.length), NidR C s.mem D.tys[i'].cv.name v → ∀ m, so D.tys[i'].cv.type = some m → npd + D.rcs[i].numIndices = m) ?_ ?_)
  · refine wp_ite (fun c => wp_pure ⟨rfl, vy, fun v e => by rw [hr c] at e; exact absurd e (by simp)⟩) fun c => ?_
    refine wp_call ((V.pre _ _ _ _ tf.nm (FX vy.dec) fun y2 t hy2 ht => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
    have vy2 : Sme xa y2 := ⟨hy2.1.trans vy.1, hy2.2.trans vy.2⟩
    refine wp_popS (wp_for (fun j vs x => vs = [nw j, t, r, f 0, nw i, w, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme xa x ∧ ∀ i', i' < j → ∀ (hi : i' < D.tys.length), NidR C s.mem D.tys[i'].cv.name t → ∀ m, so D.tys[i'].cv.type = some m → npd + D.rcs[i].numIndices = m) D.tys.length (by omega)
      (by rintro i _ x ⟨rfl, _⟩; rfl) ?_ (by rintro _ x ⟨rfl, a, b⟩; exact ⟨rfl, a, fun v e i' h hn => b i' h h (by rw [ht v e]; exact hn)⟩) ⟨rfl, vy2, fun k hk => absurd hk (Nat.not_lt_zero _)⟩)
    rintro j _ x3 hj ⟨rfl, v3, u3⟩
    obtain ⟨g, o', c', a', rw3, tg, -⟩ := (VV.vs.sm v3).ty h hj
    nrm
    refine wp_ev (rw3 0 (by decide)) ?_
    refine wp_seqI (fun vs y => vs = [nw j, t, r, f 0, nw i, w, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length] ∧ Sme xa y ∧ (NidR C s.mem D.tys[j].cv.name t → ∀ m, so D.tys[j].cv.type = some m → npd + D.rcs[i].numIndices = m)) ?_ ?_
    · refine wp_ite (fun c => wp_ev (rw3 1 (by decide)) ?_) fun c => wp_pure ⟨rfl, v3.dec, fun hn => absurd (tg.nm.eq hn) c⟩
      refine wp_call ((V.so _ _ _ _ tg.ty (FX v3.dec.dec) fun y4 q hy4 hq => ?_).imp (fun _ _ h => h) fun _ _ _ x => wp_throw x)
      have v4 : Sme xa y4 := ⟨hy4.1.trans v3.1, hy4.2.trans v3.2⟩
      refine wp_ite (fun c0 => wp_pure ⟨rfl, v4, fun _ m e => ?_⟩) fun _ => ?_
      · obtain ⟨q1, q2⟩ := hq m e
        exact absurd (nw_inj (i := m + 1) (n := 0) (by omega) (by decide) (q2.symm.trans c0)) (Nat.succ_ne_zero _)
      · refine wp_ev (by rw [v4.1, ← v.1]; exact rw1 5 (by decide)) ?_
        rw [tf.ix]
        refine wp_ite (fun _ => wp_throw (V.bad _)) fun c5 => wp_pure ⟨rfl, v4, fun _ m e => ?_⟩
        obtain ⟨q1, q2⟩ := hq m e
        have c5 : nw npd + nw D.rcs[i].numIndices = q - 1 := Decidable.not_not.mp c5
        rw [q2, nw_pred] at c5
        refine nw_inj (by omega) (by omega) ?_
        rw [← c5]; exact BitVec.ofNat_add ..
    rintro _ y5 ⟨rfl, v5', u5⟩
    nrm
    exact wp_pure ⟨congrArg (fun q => [q, t, r, f 0, nw i, w, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ j), v5', lt_snoc u3 fun _ => u5⟩
  rintro _ y6 ⟨rfl, v6, u6⟩
  nrm
  exact wp_pure ⟨congrArg (fun q => [q, w, nw npd, nw D.rcs.length, nw D.cts.length, nw D.tys.length]) (nw_succ i), v6, lt_snoc u fun _ => ⟨c1, c2, c3, u6⟩⟩
end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.ind_validate_wp
