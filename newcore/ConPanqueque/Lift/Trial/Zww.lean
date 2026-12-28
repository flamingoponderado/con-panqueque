import ConPanqueque.Lift.Trial.ZwzModel
import ConPanqueque.Lift.Trial.LitSmall
import ConPanqueque.Lift.Trial.NfEng

/-!
# Trial: `lv_zero_where_zero`

**`lv_zparams_wp`**: the parameters that decide where a level is zero, as a list of name ids in a working area.  **`zww_wp`**: `lv_zero_where_zero` is
`Level.zeroWhereZero`; `zww_eng`: it is a step of the engine that changes nothing in the model.
-/

namespace ConPanqueque.Lift.Lvl
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ne_of_toNat slot4 slot4_toNat addK ld32_congr lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (Atoms)

variable {σ : Type}

theorem Fd_zparams {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 : W) :
    Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 122, 112, 97, 114, 97, 109, 115]) [a0, a1, a2] = Nm.l_lv_zparams C a0 a1 a2 := by
  unfold Fd; rw [Nm.F_lv_zparams h]; rfl

/-- The working areas of the two lists. -/
def InZ (q : W) : Prop := 149250113536 ≤ q.toNat ∧ q.toNat < 149253259264

theorem InZ.nlv {q : W} (h : InZ q) : ¬ LvOwn q := fun c => by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  unfold InZ at h; unfold LvOwn T64.Own at c; omega

theorem LvRep.z {C : Ctx} (hD : DomL C) {m m' : W → W} {a : Atoms} (h : LvRep C m a) (e : ∀ q, ¬ InZ q → m' q = m q) : LvRep C m' a :=
  h.frame hD fun q c => e q fun d => d.nlv c

/-- The list of name ids `ids` is at `p` and ends at `w`; nothing else has changed. -/
structure ZL (C : Ctx) (a : Atoms) (m : W → W) (φ : HolFfiState σ) (p lim w : W) (ids : List Nat) (s' : St σ) : Prop where
  ffi : s'.ffi = φ
  end_ : w.toNat = p.toNat + 4 * ids.length
  le : w.toNat ≤ lim.toNat
  el : ∀ (i : Nat) v, ids[i]? = some v → v < 2 ^ 28 ∧ ld32 C s'.mem (slot4 p i) = some (nw v)
  out : ∀ q, ¬ InZ q → s'.mem q = m q
  frm : ∀ q : W, q.toNat % 4 = 0 → q.toNat < p.toNat ∨ w.toNat ≤ q.toNat → ld32 C s'.mem q = ld32 C m q

theorem ZL.nil {C : Ctx} {a : Atoms} {s : St σ} {p lim : W} (h : p.toNat ≤ lim.toNat) : ZL C a s.mem s.ffi p lim p [] s :=
  ⟨rfl, rfl, h, (fun _ _ q => nomatch q), fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem ZL.app {C : Ctx} {a : Atoms} {m : W → W} {φ : HolFfiState σ} {p lim w w' : W} {l l' : List Nat} {s1 s2 : St σ} (hp : p.toNat % 4 = 0) (hl : lim.toNat ≤ 149253259264) (h : ZL C a m φ p lim w l s1)
    (h' : ZL C a s1.mem s1.ffi w lim w' l' s2) : ZL C a m φ p lim w' (l ++ l') s2 := by
  have e1 := h.end_; have e2 := h'.end_; have e3 := h'.le; have e4 := h.le
  refine ⟨h'.ffi.trans h.ffi, by rw [List.length_append]; omega, h'.le, fun i v hv => ?_, fun q hq => (h'.out q hq).trans (h.out q hq),
    fun q q4 hq => (h'.frm q q4 (by omega)).trans (h.frm q q4 (by omega))⟩
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi] at hv
    obtain ⟨g1, g2⟩ := h.el i v hv
    have es : (slot4 p i).toNat = p.toNat + 4 * i := slot4_toNat (n := i) (by omega) (Nat.le_refl _)
    exact ⟨g1, by rw [h'.frm _ (by omega) (.inl (by omega))]; exact g2⟩
  · rw [List.getElem?_append_right (by omega)] at hv
    have hi' := (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨g1, g2⟩ := h'.el _ v hv
    refine ⟨g1, ?_⟩
    have : slot4 p i = slot4 w (i - l.length) := BitVec.eq_of_toNat_eq (by
      rw [slot4_toNat (n := i) (by omega) (Nat.le_refl _), slot4_toNat (n := i - l.length) (by omega) (Nat.le_refl _)]; omega)
    rw [this]; exact g2

theorem lv_zparams_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {lim : W} (hl4 : lim.toNat % 4 = 0)
    (hl : lim.toNat ≤ 149253259264) : ∀ (N : Nat) (s : St σ) (a : Atoms) (l : Nat) (p : W), LvRep C s.mem a → l < a.nl → 149250113536 ≤ p.toNat → p.toNat % 4 = 0 → p.toNat ≤ lim.toNat →
      s.clock < N → wp (Fd C Nm.prog (nm [108, 118, 95, 122, 112, 97, 114, 97, 109, 115]) [nw l, p, lim])
        (fun w s' => ∃ ids, ids.map a.name = zps (a.lvl l) ∧ ZL C a s.mem s.ffi p lim w ids s') X s
  | 0, _, _, _, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, s, a, l, p, h, hln, p0, p4, pl, hc => by
    have hc := Nat.le_of_lt_succ hc
    rw [Fd_zparams hctx]
    dsimp only [Nm.l_lv_zparams, Nm.s_lv_zparams]
    obtain ⟨t, x, y, t1, t2, t3, hd⟩ := lvTag h hln
    refine wp_ev (a := nw t) (by exact t1) ?_
    -- the levels without a parameter that counts
    have z : t = 0 ∨ t = 1 → zps (a.lvl l) = [] → wp (((if nw t = 2 then
        PM.ev (fun x => ld32 C x.mem (86973087744 + nw l <<< (4 : Nat))) fun v_1 =>
          ((Fd C Nm.prog (nm [108, 118, 95, 122, 112, 97, 114, 97, 109, 115]) [v_1, p, lim]).call (fun w => PM.pure (SR.norm [nw t, nw l, w, lim])) PM.throw).seqS
            fun x => PM.ev (fun s => ld32 C s.mem (86973087744 + x.getD 1 0 <<< (4 : Nat) + 4)) fun y =>
              (Fd C Nm.prog (nm [108, 118, 95, 122, 112, 97, 114, 97, 109, 115]) [y, x.getD 2 0, x.getD 3 0]).call (fun w => PM.pure (SR.retv w)) PM.throw
        else PM.pure (SR.norm [nw t, nw l, p, lim])).seqS fun x =>
          if x.getD 0 0 = 3 then
            PM.ev (fun s => ld32 C s.mem (86973087744 + x.getD 1 0 <<< (4 : Nat) + 4)) fun y =>
              (Fd C Nm.prog (nm [108, 118, 95, 122, 112, 97, 114, 97, 109, 115]) [y, x.getD 2 0, x.getD 3 0]).call (fun w => PM.pure (SR.retv w)) PM.throw
          else PM.pure (SR.retv (x.getD 2 0))).retS)
        (fun w s' => ∃ ids, ids.map a.name = zps (a.lvl l) ∧ ZL C a s.mem s.ffi p lim w ids s') X s := fun ht hz => by
      have n2 : nw t ≠ 2 := by rcases ht with rfl | rfl <;> decide
      have n3 : nw t ≠ 3 := by rcases ht with rfl | rfl <;> decide
      refine wp_retS (wp_seqI (fun vs s' => vs = [nw t, nw l, p, lim] ∧ s = s') (wp_ite (fun q => absurd q n2) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
      rintro _ _ ⟨rfl, rfl⟩
      exact wp_ite (fun q => absurd q n3) fun _ => wp_pure ⟨[], hz.symm, .nil pl⟩
    rcases hd with ⟨rfl, hd⟩ | ⟨rfl, -, -, hd⟩ | ⟨rfl, hx, hy, hd⟩ | ⟨rfl, hx, hy, hd⟩ | ⟨rfl, -, hx, hd⟩
    · exact wp_ite (fun q => absurd q (by decide)) fun _ => z (.inl rfl) (by rw [hd]; rfl)
    · exact wp_ite (fun q => absurd q (by decide)) fun _ => z (.inr rfl) (by rw [hd]; rfl)
    · clear z
      refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS (wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd rfl q) fun _ _ h => h.elim)
      refine wp_ev (a := nw x) (by exact t2) (wp_seqI (fun vs s' => s'.clock ≤ N ∧ ∃ w ids, vs = [2, nw l, w, lim] ∧ ids.map a.name = zps (a.lvl x) ∧ ZL C a s.mem s.ffi p lim w ids s')
        (wp_callC (N := N) hc (fun hlt => lv_zparams_wp hctx hD hX hl4 hl N _ a x p h (Nat.lt_trans hx hln) p0 p4 pl hlt) ?_) ?_)
      · rintro w s1 hc1 ⟨ids, g1, g2⟩
        exact wp_pure ⟨hc1, w, ids, rfl, g1, g2⟩
      rintro _ s1 ⟨hc1, w, ids, rfl, g1, g2⟩
      have h1 := h.z hD g2.out
      have e1 := g2.end_; have e2 := g2.le
      have cap := h.cap
      have la := LVA_toNat (j := l) (by omega)
      have la4 : (LVA l + 4).toNat = (LVA l).toNat + 4 := addK (LVA l) 4 (by omega)
      refine wp_ev (a := nw y) (by show ld32 C s1.mem (LVA l + 4) = _; rw [g2.frm _ (by omega) (.inl (by omega))]; exact t3) (wp_callC (N := N) hc1 (fun hlt =>
        lv_zparams_wp hctx hD hX hl4 hl N _ a y w h1 (Nat.lt_trans hy hln) (by omega) (by omega) e2 hlt) ?_)
      rintro w' s2 - ⟨ids', g3, g4⟩
      exact wp_pure ⟨ids ++ ids', by rw [List.map_append, g1, g3, hd]; rfl, g2.app p4 hl g4⟩
    · clear z
      refine wp_ite (fun q => absurd q (by decide)) fun _ => wp_retS (wp_seqI (fun vs s' => vs = [3, nw l, p, lim] ∧ s = s') (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      refine wp_ev (a := nw y) (by exact t3) (wp_callC (N := N) hc (fun hlt => lv_zparams_wp hctx hD hX hl4 hl N _ a y p h (Nat.lt_trans hy hln) p0 p4 pl hlt) ?_)
      rintro w s1 - ⟨ids, g1, g2⟩
      exact wp_pure ⟨ids, by rw [g1, hd]; rfl, g2⟩
    · clear z
      refine wp_ite (fun _ => wp_ite (fun _ => wp_throw (hX _)) fun q => ?_) fun q => absurd rfl q
      have hlt : p.toNat < lim.toNat := Nat.lt_of_not_le q
      have e4 : (p + 4).toNat = p.toNat + 4 := addK p 4 (by omega)
      have q8 := align8_toNat p
      obtain ⟨m1, r0, r1, r2, r3⟩ := st32_frame (C := C) (m := s.mem) (nw x) p4 (hD.reg.misc _ (by omega) (by omega) (by omega))
      refine wp_ev (a := nw x) (by exact t2) (wp_upd (m := m1) (by exact r0) (wp_pure ⟨[x], by rw [hd]; rfl, rfl, e4, by omega, fun i v hv => ?_, fun q hq => ?_, fun q q4 hq => ?_⟩))
      · match i, hv with
        | 0, hv =>
          obtain rfl := Option.some.inj hv
          exact ⟨hx, by rw [slot4_zero, r1, lo32_small (by rw [nw_toNat (by omega)]; omega)]⟩
        | i + 1, hv => exact nomatch hv
      · exact r3 q fun e => hq (by rw [e]; unfold InZ; omega)
      · exact r2 q q4 fun e => by rw [e] at hq; omega

set_option maxHeartbeats 1000000 in
/-- **`lv_zero_where_zero`**. -/
theorem zww_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {a : Atoms} {x u : Nat}
    (h : LvRep C s.mem a) (hx : x < a.nl) (hu : u < a.nl) :
    wp (Nm.l_lv_zero_where_zero C (nw x) (nw u)) (fun w s' => s'.ffi = s.ffi ∧ (∀ q, ¬ InZ q → s'.mem q = s.mem q) ∧
      (w = 0 ↔ (a.lvl x).zeroWhereZero (a.lvl u) = false)) X s := by
  have eq := zwz_eq (a.lvl x) (a.lvl u)
  dsimp only [Nm.l_lv_zero_where_zero, Nm.s_lv_zero_where_zero]
  refine wp_retS (wp_call ((lv_never_zero_wp hctx _ s.dec a x h hx (Nat.lt_succ_self _)).imp ?_ fun _ _ _ q => wp_throw q))
  rintro w1 s1 ⟨m1, f1, g1⟩
  have m1 : s1.mem = s.mem := m1
  have f1 : s1.ffi = s.ffi := f1
  refine wp_ite (fun q1 => ?_) fun q => wp_pure ⟨f1, fun _ _ => by rw [m1], ?_⟩
  rotate_left
  · have : (a.lvl x).isNeverZero = true := by
      cases z : (a.lvl x).isNeverZero with
      | true => rfl
      | false => exact absurd (g1.mpr z) q
    rw [eq, this]; exact ⟨fun q => absurd q (by decide), fun q => nomatch q⟩
  rw [g1.mp q1, Bool.false_or] at eq
  have h1 : LvRep C s1.mem a := by rw [m1]; exact h
  refine wp_popS (wp_call ((lv_never_zero_wp hctx _ s1.dec a u h1 hu (Nat.lt_succ_self _)).imp ?_ fun _ _ _ q => wp_throw q))
  rintro w2 s2 ⟨m2, f2, g2⟩
  have m2 : s2.mem = s.mem := Eq.trans m2 m1
  have f2 : s2.ffi = s.ffi := Eq.trans f2 f1
  refine wp_ite (fun q2 => ?_) fun q => wp_pure ⟨f2, fun _ _ => by rw [m2], ?_⟩
  rotate_left
  · have : (a.lvl u).isNeverZero = true := by
      cases z : (a.lvl u).isNeverZero with
      | true => rfl
      | false => exact absurd (g2.mpr z) q
    rw [eq, this]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  rw [g2.mp q2, Bool.not_false, Bool.true_and] at eq
  have h2 : LvRep C s2.mem a := by rw [m2]; exact h
  refine wp_popS (wp_call ((lv_zparams_wp hctx hD hX (lim := 149251162112) (by decide) (by decide) _ s2.dec a x 149250113536 h2 hx (by decide) (by decide) (by decide) (Nat.lt_succ_self _)).imp ?_
    fun _ _ _ q => wp_throw q))
  rintro es s3 ⟨A, a1, a2⟩
  have h3 : LvRep C s3.mem a := h2.z hD a2.out
  refine wp_popS (wp_call ((lv_zparams_wp hctx hD hX (lim := 149253259264) (by decide) (by decide) _ s3.dec a u 149251162112 h3 hu (by decide) (by decide) (by decide) (Nat.lt_succ_self _)).imp ?_
    fun _ _ _ q => wp_throw q))
  rintro eu s4 ⟨B, b1, b2⟩
  have n1 : (149250113536 : W).toNat = 149250113536 := rfl
  have n2 : (149251162112 : W).toNat = 149251162112 := rfl
  have n3 : (149253259264 : W).toNat = 149253259264 := rfl
  have a3 := a2.end_; have a4 := a2.le; have b3 := b2.end_; have b4 := b2.le
  rw [n1] at a3; rw [n2] at a4 b3; rw [n3] at b4
  have sA : ∀ {i}, i ≤ A.length → (slot4 149250113536 i).toNat = 149250113536 + 4 * i := fun {i} hi => slot4_toNat (n := i) (by rw [n1]; omega) (Nat.le_refl _)
  have sB : ∀ {i}, i ≤ B.length → (slot4 149251162112 i).toNat = 149251162112 + 4 * i := fun {i} hi => slot4_toNat (n := i) (by rw [n2]; omega) (Nat.le_refl _)
  have elA : ∀ (i : Nat) v, A[i]? = some v → v < 2 ^ 28 ∧ ld32 C s4.mem (slot4 149250113536 i) = some (nw v) := fun i v hv => by
    have hi := (List.getElem?_eq_some_iff.mp hv).1
    have := sA (Nat.le_of_lt hi)
    exact ⟨(a2.el i v hv).1, by rw [b2.frm _ (by omega) (.inl (by rw [n2]; omega))]; exact (a2.el i v hv).2⟩
  have fin : ∀ {s' : St σ}, s'.mem = s4.mem → s'.ffi = s4.ffi → s'.ffi = s.ffi ∧ ∀ q, ¬ InZ q → s'.mem q = s.mem q := fun e1 e2 =>
    ⟨(e2.trans b2.ffi).trans (a2.ffi.trans f2), fun q hq => by rw [e1, b2.out q hq]; exact (a2.out q hq).trans (congrFun m2 q)⟩
  have memA : ∀ {v}, a.name v ∈ zps (a.lvl x) → v ∈ A := fun {v} hv => by
    rw [← a1] at hv
    obtain ⟨w, w1, w2⟩ := List.mem_map.mp hv
    rw [← h.name _ _ w2]; exact w1
  have step4 : ∀ (b0 : W) (i : Nat), slot4 b0 i + 4 = slot4 b0 (i + 1) := fun b0 i => by
    unfold slot4; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (4 : W).toNat = 4 from rfl]; omega
  refine wp_popS (wp_seqI (fun _ s' => s'.mem = s4.mem ∧ s'.ffi = s4.ffi ∧ ∀ v ∈ B, a.name v ∈ zps (a.lvl x)) ?_ ?_)
  rotate_left
  · rintro _ s5 ⟨e1, e2, e3⟩
    obtain ⟨c1, c2⟩ := fin e1 e2
    refine wp_pure ⟨c1, c2, ?_⟩
    have : (zps (a.lvl u)).all (zps (a.lvl x)).contains = true := by
      rw [List.all_eq_true]; intro n hn
      rw [← b1] at hn
      obtain ⟨v, v1, rfl⟩ := List.mem_map.mp hn
      exact List.contains_iff_mem.mpr (e3 v v1)
    rw [eq, this]; exact ⟨fun q => absurd q (by decide), fun q => nomatch q⟩
  refine wp_while (fun vs s' => ∃ j, j ≤ B.length ∧ vs = [slot4 149251162112 j, eu, es, w2, w1, nw x, nw u] ∧ s'.mem = s4.mem ∧ s'.ffi = s4.ffi ∧
    ∀ i v, i < j → B[i]? = some v → a.name v ∈ zps (a.lvl x)) ?_ ⟨0, Nat.zero_le _, by rw [slot4_zero], rfl, rfl, fun i v hi => absurd hi (Nat.not_lt_zero _)⟩
  rintro _ s5 ⟨j, hj, rfl, e1, e2, e3⟩
  have ej := sB hj
  refine ⟨_, rfl, fun q => ⟨e1, e2, fun v hv => ?_⟩, fun q => ?_⟩
  · have hge : ¬ (slot4 149251162112 j).toNat < eu.toNat := fun c => by
      have q : (if slot4 149251162112 j < eu then (1 : W) else 0) = 0 := q
      rw [ite_eq_left (BitVec.lt_def.mpr c)] at q; exact absurd q (by decide)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact e3 i _ (by omega) (List.getElem?_eq_getElem hi)
  have hlt : (slot4 149251162112 j).toNat < eu.toNat := Decidable.byContradiction fun c => q (ite_eq_right fun d => c (BitVec.lt_def.mp d))
  have hj' : j < B.length := by omega
  obtain ⟨v, hv⟩ : ∃ v, B[j]? = some v := ⟨_, List.getElem?_eq_getElem hj'⟩
  obtain ⟨v1, v2⟩ := b2.el j v hv
  refine wp_ev (a := nw v) (by show ld32 C s5.mem _ = _; rw [e1]; exact v2) (wp_popS (wp_seqI (fun vs s' => s'.mem = s4.mem ∧ s'.ffi = s4.ffi ∧ ∃ fd pp, vs = [fd, pp, nw v, slot4 149251162112 j, eu, es, w2, w1, nw x, nw u] ∧
    (fd = 0 ↔ v ∉ A)) ?_ ?_))
  · refine wp_while (fun vs s' => ∃ i, i ≤ A.length ∧ vs = [0, slot4 149250113536 i, nw v, slot4 149251162112 j, eu, es, w2, w1, nw x, nw u] ∧ s'.mem = s4.mem ∧ s'.ffi = s4.ffi ∧
      ∀ k v', k < i → A[k]? = some v' → v' ≠ v) ?_ ⟨0, Nat.zero_le _, by rw [slot4_zero], e1, e2, fun i v hi => absurd hi (Nat.not_lt_zero _)⟩
    rintro _ s6 ⟨i, hi, rfl, k1, k2, k3⟩
    have ei := sA hi
    refine ⟨_, rfl, fun q => ⟨k1, k2, 0, _, rfl, fun _ hv => ?_, fun _ => rfl⟩, fun q => ?_⟩
    · have hge : ¬ (slot4 149250113536 i).toNat < es.toNat := fun c => by
        have q : (if slot4 149250113536 i < es then (1 : W) else 0) = 0 := q
        rw [ite_eq_left (BitVec.lt_def.mpr c)] at q; exact absurd q (by decide)
      obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv
      exact k3 k _ (by omega) (List.getElem?_eq_getElem hk) hkv
    have hlt : (slot4 149250113536 i).toNat < es.toNat := Decidable.byContradiction fun c => q (ite_eq_right fun d => c (BitVec.lt_def.mp d))
    have hi' : i < A.length := by omega
    obtain ⟨v', hv'⟩ : ∃ v', A[i]? = some v' := ⟨_, List.getElem?_eq_getElem hi'⟩
    obtain ⟨u1, u2⟩ := elA i v' hv'
    refine wp_ev (a := nw v') (by show ld32 C s6.mem _ = _; rw [k1]; exact u2) (wp_seqI (fun vs s' => v' ≠ v ∧ s'.mem = s4.mem ∧ s'.ffi = s4.ffi ∧
      vs = [0, slot4 149250113536 i, nw v, slot4 149251162112 j, eu, es, w2, w1, nw x, nw u]) (wp_ite (fun c => wp_pure ⟨k1, k2, 1, _, rfl, fun c => absurd c (by decide), fun d => ?_⟩) fun c =>
        wp_pure ⟨fun d => c (by rw [d]; rfl), k1, k2, rfl⟩) ?_)
    · obtain rfl : v' = v := nw_inj (by omega) (by omega) c
      exact absurd (List.mem_iff_getElem?.mpr ⟨i, hv'⟩) d
    · rintro _ s7 ⟨c, d1, d2, rfl⟩
      refine wp_pure ⟨i + 1, hi', by rw [← step4]; rfl, d1, d2, fun k v'' hk hv'' => ?_⟩
      by_cases hki : k = i
      · subst hki; rw [hv'] at hv''; rw [← Option.some.inj hv'']; exact c
      · exact k3 k v'' (by omega) hv''
  · rintro _ s6 ⟨k1, k2, fd, pp, rfl, k3⟩
    obtain ⟨c1, c2⟩ := fin k1 k2
    have nmA : v ∈ A ↔ a.name v ∈ zps (a.lvl x) := ⟨fun q => by rw [← a1]; exact List.mem_map_of_mem q, memA⟩
    refine wp_ite (fun q => wp_pure ⟨c1, c2, fun _ => ?_, fun _ => rfl⟩) fun q => wp_pure ⟨j + 1, hj', by rw [← step4]; rfl, k1, k2, fun i v' hi hv' => ?_⟩
    · rw [eq]
      cases z : (zps (a.lvl u)).all (zps (a.lvl x)).contains with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp z (a.name v) (by rw [← b1]; exact List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨j, hv⟩))
        exact absurd (nmA.mpr (List.contains_iff_mem.mp this)) (k3.mp q)
    · by_cases hij : i = j
      · subst hij; rw [hv] at hv'; rw [← Option.some.inj hv']
        exact nmA.mp (Decidable.byContradiction fun c => q (k3.mpr c))
      · exact e3 i v' (by omega) hv'
end ConPanqueque.Lift.Lvl

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The first working area belongs to the comparison of levels, whose store does not depend on it. -/
theorem LeqRep.lb0 (hD : DomL C) {m m' : W → W} {a : NM.L2.Atoms} (h : Nf.LeqRep C m a) (e : ∀ q : W, ¬ (149250113536 ≤ q.toNat ∧ q.toNat < 149251162112) → m' q = m q) : Nf.LeqRep C m' a := by
  have e3 : (68719477904 : W).toNat = 68719477904 := rfl
  refine ⟨?_, h.eq.frame hD fun q hq => e q (by have := Nf.EqT hq; omega)⟩
  have h := h.nf
  obtain ⟨f, h1, h2⟩ := h.ex
  have eg : m' 68719477904 = m 68719477904 := e _ (by omega)
  have hi := h.hi
  refine ⟨by rw [eg]; exact h.al, by rw [eg]; exact h.lo, by rw [eg]; exact h.hi, f, h1.frame (Nf.layNF hD) fun q hq => e q (by have := Nf.NfT hq; omega), fun k hk => ?_⟩
  obtain ⟨l, h3, h4, h5⟩ := h2 k hk
  exact ⟨l, h3, h4, by rw [eg]; exact h5.move (Nat.le_refl _) fun q q1 q2 => e q (by omega)⟩

/-- `lv_zero_where_zero` in the engine. The words are written in two steps, one for each owner of a working area. -/
theorem zww_eng {cmp : NM.L2.LvlCmp} (hcmp : cmp.OK) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hL : LeqIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {x u : Nat}
    (hx : x < fs.atoms.nl) (hu : u < fs.atoms.nl) :
    wp (Nm.l_lv_zero_where_zero C (nw x) (nw u)) (fun w s' => (w = 0 ↔ cmp.zww fs.atoms x u = false) ∧ ∃ ty', EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' s' I fs) X s := by
  refine (zww_wp hctx hD hX h.rep.1.lv hx hu).imp ?_ fun _ _ _ q => q
  rintro w s' ⟨h1, h2, h3⟩
  refine ⟨by rw [hcmp.zww _ _ _ hx hu]; exact h3, ?_⟩
  obtain ⟨m1, hm⟩ : ∃ m1 : W → W, m1 = fun q => if 149250113536 ≤ q.toNat ∧ q.toNat < 149251162112 then s.mem q else s'.mem q := ⟨_, rfl⟩
  have k1 : ∀ q : W, 149250113536 ≤ q.toNat ∧ q.toNat < 149251162112 → m1 q = s.mem q := fun q c => by rw [hm]; exact ite_eq_left c
  have k2 : ∀ q : W, ¬ (149250113536 ≤ q.toNat ∧ q.toNat < 149251162112) → m1 q = s'.mem q := fun q c => by rw [hm]; exact ite_eq_right c
  obtain ⟨ty1, st1⟩ := Lit.EPre.scratch hV h (s' := ⟨m1, s'.clock, s'.ffi⟩) (by show SameF _ s'.ffi; rw [h1]; exact .refl _) fun q hq => by
    by_cases c : 149250113536 ≤ q.toNat ∧ q.toNat < 149251162112
    · exact k1 q c
    · exact (k2 q c).trans (h2 q fun d => hq (.inr (.inl (by unfold InZ at d; omega))))
  refine ⟨ty1, st1.trans (st1.pre.leq hV hL ⟨.refl _, LeqRep.lb0 hD (hL.get st1.pre.tab) fun q c => (k2 q c).symm, fun q hq => (k2 q fun c => hq ?_).symm⟩)⟩
  exact .inl (.inr (.inr (.inl c)))
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Lvl.zww_wp
#print axioms ConPanqueque.Lift.Stores.zww_eng
