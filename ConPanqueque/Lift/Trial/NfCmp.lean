import ConPanqueque.Lift.Trial.NfAdd

/-!
# Trial: `nf_evalmin` and `nf_leq`

`NfAt.cur`: the words of the current term of a walk.  `wp_mem`: the search of a guard.  **`nf_evalmin_wp`**: `nf_evalmin` is `evm`.
**`nf_leq_wp`**: `nf_leq` is `leqN`.  Both leave the memory as it was.
-/

namespace ConPanqueque.Lift.Nf
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_succ slot4_toNat slot4_shift slot4_inj addK align8_toNat ne_of_toNat lo32_small ld32_congr)
open ConPanqueque.Lift.Stores (snoc_at wp_callC)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

theorem nw_succ (k : Nat) : nw k + 1 = nw (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; simp only [nw, BitVec.toNat_ofNat]; omega

theorem Ok.a32 {B : Nat} {t : Tm} (h : Ok B t) : t.a < 2 ^ 32 := by rcases h.a with e | e <;> omega
theorem Ok.g32 {B : Nat} {t : Tm} (h : Ok B t) : ∀ z ∈ t.g, z < 2 ^ 32 := fun z hz => by have := (h.g z hz).2; omega
theorem Ok.len {B : Nat} {t : Tm} (h : Ok B t) : t.g.length < 2 ^ 32 := by
  have := srt_len (b := 0) h.srt fun z hz => ⟨Nat.zero_le _, (h.g z hz).2⟩; omega
theorem Ok.aD {B : Nat} {t : Tm} (h : Ok B t) : nw t.a = 4294967295 ↔ t.a = D := nw_eq (b := D) h.a32 (by decide)
theorem nw0 {x : Nat} (hx : x < 2 ^ 32) : nw x = 0 ↔ x = 0 := nw_eq (b := 0) hx (by decide)

/-- The place behind the terms `l`. -/
def pt (nf : W) (l : List Tm) : W := slot4 (nf + 4) (enc l).length

theorem pt_nil (nf : W) : pt nf [] = nf + 4 := slot4_zero _

/-- **The current term of a walk.** -/
theorem NfAt.cur {C : Ctx} {m : W → W} {nf : W} {l1 l2 : List Tm} {t : Tm} (h : NfAt C m nf (l1 ++ t :: l2)) (hg : t.g.length < 2 ^ 32) :
    pt nf l1 < pt nf (l1 ++ t :: l2) ∧ ld32 C m (pt nf l1) = some (nw t.a) ∧ ld32 C m (pt nf l1 + 4) = some (nw t.k) ∧
    ld32 C m (pt nf l1 + 8) = some (nw t.g.length) ∧ ArgsAt C m (pt nf l1 + 12) (t.g.map nw) ∧
    pt nf l1 + 12 + nw t.g.length <<< (2 : Nat) = pt nf (l1 ++ [t]) := by
  obtain ⟨r1, r2, r3, r4⟩ := at_term h.at_
  have fit := h.fit
  have e4 := p4 (nf := nf) (by omega)
  have hl := glen (l1 := l1) (l2 := l2) (t := t)
  have a := slot4_toNat (b := nf + 4) (j := (enc l1).length) (n := (enc (l1 ++ t :: l2)).length) (by omega) (by omega)
  have b := slot4_toNat (b := nf + 4) (j := (enc (l1 ++ t :: l2)).length) (n := (enc (l1 ++ t :: l2)).length) (by omega) (Nat.le_refl _)
  exact ⟨by unfold pt; rw [BitVec.lt_def, a, b]; omega, r1, r2, r3, r4, next_at hg⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ}

/-- **The search of a guard** for `z`. -/
theorem wp_mem {p n : W} {z : Nat} {g : List Nat} (h : ArgsAt C s.mem p (g.map nw)) (hn : n = nw g.length) (hz : z < 2 ^ 32) (hg : ∀ x ∈ g, x < 2 ^ 32)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc fin : W → List W) {upd : List W → List W}
    (hcd : ∀ j s, cond (loc j) s = some (if j < n <<< (2 : Nat) then 1 else 0))
    (hb : ∀ j, body (loc j) = PM.ev (fun s => ld32 C s.mem (p + j)) fun v =>
      PM.seqS (if v = nw z then PM.pure (.brk (fin j)) else PM.pure (.norm (loc j))) fun x => PM.pure (.norm (upd x)))
    (hu : ∀ j, upd (loc j) = loc (j + 4)) {Q : SR → St σ → Prop}
    (hQ : ∀ j s', s'.mem = s.mem → s'.ffi = s.ffi → Q (.norm (if z ∈ g then fin j else loc j)) s') : wp (PM.while cond body (loc 0)) Q X s := by
  subst hn
  have f := h.fits; rw [List.length_map] at f
  have e2 : (nw g.length <<< (2 : Nat)).toNat = 4 * g.length := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp only [nw, BitVec.toNat_ofNat]; omega
  refine wp_while (fun vs s' => ∃ i, i ≤ g.length ∧ vs = loc (nw (4 * i)) ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ z ∉ g.take i) ?_
    ⟨0, Nat.zero_le _, rfl, rfl, rfl, by simp⟩
  rintro vs s1 ⟨i, hi, rfl, hm, hf, hno⟩
  have e1 : (nw (4 * i)).toNat = 4 * i := by simp only [nw, BitVec.toNat_ofNat]; omega
  have ci : nw (4 * i) < nw g.length <<< (2 : Nat) ↔ i < g.length := by rw [BitVec.lt_def, e1, e2]; omega
  refine ⟨_, hcd _ _, fun e => ?_, fun e => ?_⟩
  · have hi' : ¬ i < g.length := fun hi' => by rw [ite_eq_left (ci.mpr hi')] at e; exact absurd e (by decide)
    rw [List.take_of_length_le (by omega)] at hno
    have := hQ (nw (4 * i)) s1 hm hf
    rwa [ite_eq_right hno] at this
  · have hi' : i < g.length := Decidable.byContradiction fun hi' => e (ite_eq_right fun q => hi' (ci.mp q))
    have hx := hg _ (List.getElem_mem hi')
    rw [hb]
    refine wp_ev (a := nw g[i]) (by show ld32 C s1.mem _ = _; rw [hm]; exact h.rd i _ (map_getElem hi')) (wp_seqS (wp_ite (fun c => ?_) fun c => ?_))
    · have := hQ (nw (4 * i)) s1.dec hm hf
      rw [ite_eq_left (((nw_eq hx hz).mp c) ▸ List.getElem_mem hi')] at this
      exact wp_pure this
    · refine wp_pure (wp_pure ⟨i + 1, hi', ?_, hm, hf, ?_⟩)
      · rw [hu]; congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, e1, show (4 : W).toNat = 4 from rfl]; simp only [nw, BitVec.toNat_ofNat]; omega
      · rw [List.take_add_one, List.getElem?_eq_getElem hi']
        intro q
        rcases List.mem_append.mp q with q | q
        · exact hno q
        · exact c (by rw [show z = g[i] by simpa using q])

/-! ### `nf_evalmin` -/

set_option maxHeartbeats 1000000 in
/-- **`nf_evalmin`** is `evm`. -/
theorem nf_evalmin_wp {b q nn : W} {l : List Tm} {g : List Nat} {B : Nat} (h : NfAt C s.mem b l) (hl : ∀ t ∈ l, Ok B t) (hB : B < 2 ^ 31)
    (h' : ArgsAt C s.mem q (g.map nw)) (hn : nn = nw g.length) (hg : ∀ z ∈ g, z < 2 ^ 32) (hgl : g.length < 2 ^ 32) :
    wp (Nm.l_nf_evalmin C b q nn) (fun x s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ x = nw (evm g l 0) ∧ evm g l 0 ≤ B + 1) X s := by
  subst hn
  show wp (Nm.s_nf_evalmin C b q (nw g.length)).1 _ _ _
  dsimp only [Nm.s_nf_evalmin]
  refine wp_ev (a := nw (4 * (enc l).length)) h.len ?_
  refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ l1 l2 best, l = l1 ++ l2 ∧ best ≤ B + 1 ∧ evm g l2 best = evm g l 0 ∧
    vs = [pt b l, pt b l1, nw best, b, q, nw g.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_
    ⟨[], l, 0, rfl, Nat.zero_le _, rfl, by rw [pt_nil]; rfl, rfl, rfl⟩))
  rintro vs s1 ⟨l1, l2, best, rfl, hbe, he, rfl, hm, hf⟩
  cases l2 with
  | nil =>
    refine ⟨0, by rw [List.append_nil]; exact congrArg some (ite_eq_right (BitVec.lt_irrefl _)), fun _ => ?_, fun e => absurd rfl e⟩
    rw [evm] at he
    rw [← he]
    exact wp_pure ⟨hm, hf, rfl, hbe⟩
  | cons t l2 =>
    have ht := hl t (by simp)
    obtain ⟨c0, r1, r2, r3, r4, r5⟩ := h.cur ht.len
    refine ⟨1, congrArg some (ite_eq_left c0), fun e => absurd e (by decide), fun _ => ?_⟩
    rw [evm] at he
    refine wp_ev (a := nw t.g.length) (by show ld32 C s1.mem _ = _; rw [hm]; exact r3) (wp_ev (a := nw t.a) (by show ld32 C s1.mem _ = _; rw [hm]; exact r1) (wp_popS ?_))
    refine wp_seqI (fun vs s2 => ∃ best', best' ≤ B + 1 ∧ evm g l2 best' = evm g (l1 ++ t :: l2) 0 ∧
      vs = [nw t.a, nw t.g.length, pt b (l1 ++ t :: l2), pt b l1, nw best', b, q, nw g.length] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) ?_ ?_
    case refine_2 =>
      rintro vs s2 ⟨best', h1, h2, rfl, h3, h4⟩
      exact wp_pure ⟨l1 ++ [t], l2, best', by simp, h1, h2, congrArg (fun z => [pt b (l1 ++ t :: l2), z, nw best', b, q, nw g.length]) r5, h3, h4⟩
    refine wp_ite (fun cd => ?_) fun cd => ?_
    case refine_2 =>
      rw [ite_eq_left (ht.aD.mp (Decidable.not_not.mp cd))] at he
      exact wp_pure ⟨best, hbe, he, rfl, hm, hf⟩
    rw [ite_eq_right fun e => cd (ht.aD.mpr e)] at he
    refine wp_callC (N := s1.dec.clock) (Nat.le_refl _) (fun _ => nf_subset_wp (s := s1.dec.dec) (g := t.g) (g' := g)
      (by rw [show s1.dec.dec.mem = s.mem from hm]; exact r4) (by rw [show s1.dec.dec.mem = s.mem from hm]; exact h') rfl rfl ht.g32 hg ht.len hgl) ?_
    rintro w s3 - ⟨e1, e2, e3⟩
    have e1 : s3.mem = s.mem := e1.trans hm
    have e2 : s3.ffi = s.ffi := e2.trans hf
    refine wp_ite (fun cw => ?_) fun cw => ?_
    · rw [ite_eq_right (by rw [e3.mp cw]; decide)] at he
      exact wp_pure ⟨best, hbe, he, rfl, e1, e2⟩
    have hsub : sub t.g g = true := by cases hh : sub t.g g with | true => rfl | false => exact absurd (e3.mpr hh) cw
    rw [ite_eq_left hsub] at he
    have hk := ht.k
    refine wp_ev (a := nw t.k) (by rw [e1]; exact r2) (wp_popS ?_)
    refine wp_seqI (fun vs s2 => vs = [nw (t.k + if t.a ≠ 0 ∧ t.a ∈ g then 1 else 0), w, nw t.a, nw t.g.length, pt b (l1 ++ t :: l2), pt b l1, nw best, b, q, nw g.length] ∧
      s2.mem = s.mem ∧ s2.ffi = s.ffi) ?_ ?_
    · refine wp_ite (fun c => ?_) fun c => ?_
      · rw [ite_eq_right fun q => q.1 ((nw0 ht.a32).mp c)]
        exact wp_pure ⟨rfl, e1, e2⟩
      · refine wp_popS (wp_mem (z := t.a) (g := g) (by rw [e1]; exact h') rfl ht.a32 hg
          (fun j => [j, nw t.k, w, nw t.a, nw t.g.length, pt b (l1 ++ t :: l2), pt b l1, nw best, b, q, nw g.length])
          (fun j => [j, nw t.k + 1, w, nw t.a, nw t.g.length, pt b (l1 ++ t :: l2), pt b l1, nw best, b, q, nw g.length])
          (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun j s4 m4 f4 => ?_)
        have c := fun e => c ((nw0 ht.a32).mpr e)
        by_cases hh : t.a ∈ g
        · rw [ite_eq_left hh, ite_eq_left ⟨c, hh⟩, nw_succ]; exact ⟨rfl, m4.trans e1, f4.trans e2⟩
        · rw [ite_eq_right hh, ite_eq_right fun q => hh q.2]; exact ⟨rfl, m4.trans e1, f4.trans e2⟩
    · rintro vs s2 ⟨rfl, h3, h4⟩
      generalize hv : t.k + (if t.a ≠ 0 ∧ t.a ∈ g then 1 else 0) = v at he
      have hv1 : v ≤ B + 1 := by subst hv; split <;> omega
      refine wp_ite (fun c => wp_pure ?_) fun c => wp_pure ?_
      · have := (nw_lt (by omega) (by omega)).mp c
        exact ⟨v, hv1, by rw [← he, Nat.max_eq_right (by omega)], rfl, h3, h4⟩
      · have : ¬ best < v := fun q => c ((nw_lt (by omega) (by omega)).mpr q)
        exact ⟨best, hbe, by rw [← he, Nat.max_eq_left (by omega)], rfl, h3, h4⟩

/-! ### `nf_leq` -/

/-- The search of a term of the right side, and the test of its guard. -/
noncomputable def grdBody (C : Ctx) : List W → PM σ SR := fun x =>
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0)) fun v => PM.popS List.tail
    ((if v ≠ x.getD 9 0 then PM.popS (fun vs => vs.tail.tail)
        ((PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 13 0 <<< (2 : Nat) then 1 else 0))
          (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 15 0 + 12 + x.getD 1 0)) fun v =>
            (if v = x.getD 2 0 then PM.pure (SR.brk (x.set 0 1)) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 4))))
          (0 :: 0 :: v :: x)).seqS fun x => if x.getD 0 0 = 0 then PM.pure (SR.brk (x.set 3 0)) else PM.pure (SR.norm x))
      else PM.pure (SR.norm (v :: x))).seqS fun x => PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 4))))

noncomputable def fndBody (C : Ctx) : List W → PM σ SR := fun x =>
  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0 + 8)) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v_3 => PM.popS List.tail
    ((if v_3 = x.getD 5 0 then PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 4)) fun y =>
        if x.getD 4 0 ≤ y then PM.popS (fun vs => vs.tail.tail.tail)
          ((PM.while (fun x1 _ => some (if x1.getD 2 0 < x1.getD 1 0 then 1 else 0)) (grdBody C)
            (1 :: (x.getD 1 0 + 12 + v <<< (2 : Nat)) :: (x.getD 1 0 + 12) :: v :: x)).seqS
            fun x => if x.getD 0 0 = 0 then PM.pure (SR.norm x) else PM.pure (SR.brk (x.set 6 1)))
        else PM.pure (SR.norm (v :: x))
      else PM.pure (SR.norm (v :: x))).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 12 + x.getD 0 0 <<< (2 : Nat)))))

set_option maxHeartbeats 1000000 in
/-- The guard `ug` lies within the guard `tg` and the parameter `a`. -/
theorem grd_wp {pu T : W} {ug tg : List Nat} {a : Nat} (h : ArgsAt C s.mem pu (ug.map nw)) (h' : ArgsAt C s.mem (T + 12) (tg.map nw)) (ha : a < 2 ^ 32)
    (hu : ∀ z ∈ ug, z < 2 ^ 32) (ht : ∀ z ∈ tg, z < 2 ^ 32) {un eb u fo ing k E aa bb : W} {Q : SR → St σ → Prop}
    (hQ : ∀ p s', s'.mem = s.mem → s'.ffi = s.ffi →
      Q (.norm [if (∀ z ∈ ug, z = a ∨ z ∈ tg) then 1 else 0, slot4 pu ug.length, p, un, eb, u, fo, ing, k, nw a, nw tg.length, E, T, aa, bb]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 2 0 < x1.getD 1 0 then 1 else 0)) (grdBody C)
      [1, slot4 pu ug.length, pu, un, eb, u, fo, ing, k, nw a, nw tg.length, E, T, aa, bb]) Q X s := by
  have f := h.fits; rw [List.length_map] at f
  refine wp_while (fun vs s' => ∃ i, i ≤ ug.length ∧ vs = [1, slot4 pu ug.length, slot4 pu i, un, eb, u, fo, ing, k, nw a, nw tg.length, E, T, aa, bb] ∧
    s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∀ z ∈ ug.take i, z = a ∨ z ∈ tg) ?_ ⟨0, Nat.zero_le _, by rw [slot4_zero], rfl, rfl, by simp⟩
  rintro vs s1 ⟨i, hi, rfl, hm, hf, hall⟩
  have ei := slot4_toNat f hi; have ee := slot4_toNat f (Nat.le_refl _)
  have ci : slot4 pu i < slot4 pu ug.length ↔ i < ug.length := by rw [BitVec.lt_def, ei, ee]; omega
  refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
  · have hi' : ¬ i < ug.length := fun hi' => by
      have : (if slot4 pu i < slot4 pu ug.length then (1 : W) else 0) = 0 := e
      rw [ite_eq_left (ci.mpr hi')] at this; exact absurd this (by decide)
    rw [List.take_of_length_le (by omega)] at hall
    have := hQ (slot4 pu i) s1 hm hf
    rwa [ite_eq_left hall] at this
  · have hi' : i < ug.length := Decidable.byContradiction fun hi' => e (by
      show (if slot4 pu i < slot4 pu ug.length then (1 : W) else 0) = 0
      rw [ite_eq_right fun q => hi' (ci.mp q)])
    have hx := hu _ (List.getElem_mem hi')
    refine wp_ev (a := nw ug[i]) (by show ld32 C s1.mem _ = _; rw [hm]; exact h.rd i _ (map_getElem hi')) (wp_popS ?_)
    refine wp_seqI (fun vs s2 => (ug[i] = a ∨ ug[i] ∈ tg) ∧ vs = [nw ug[i], 1, slot4 pu ug.length, slot4 pu i, un, eb, u, fo, ing, k, nw a, nw tg.length, E, T, aa, bb] ∧
      s2.mem = s.mem ∧ s2.ffi = s.ffi) ?_ ?_
    case refine_2 =>
      rintro vs s2 ⟨h1, rfl, h2, h3⟩
      refine wp_pure ⟨i + 1, hi', by rw [← slot4_succ]; rfl, h2, h3, fun z hz => ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hi'] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hall z hz
      · obtain rfl : z = ug[i] := by simpa using hz
        exact h1
    refine wp_ite (fun c => ?_) fun c => wp_pure ⟨Or.inl ((nw_eq hx ha).mp (Decidable.not_not.mp c)), rfl, hm, hf⟩
    have c := fun e => c ((nw_eq hx ha).mpr e)
    refine wp_popS (wp_seqS (wp_mem (z := ug[i]) (g := tg) (by rw [show s1.dec.mem = s.mem from hm]; exact h') rfl hx ht
      (fun j => [0, j, nw ug[i], 1, slot4 pu ug.length, slot4 pu i, un, eb, u, fo, ing, k, nw a, nw tg.length, E, T, aa, bb])
      (fun j => [1, j, nw ug[i], 1, slot4 pu ug.length, slot4 pu i, un, eb, u, fo, ing, k, nw a, nw tg.length, E, T, aa, bb])
      (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun j s4 m4 f4 => ?_))
    by_cases hh : ug[i] ∈ tg
    · rw [ite_eq_left hh]
      exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨Or.inr hh, rfl, m4.trans hm, f4.trans hf⟩
    · rw [ite_eq_right hh]
      refine wp_ite (fun _ => wp_pure ?_) fun q => absurd rfl q
      have := hQ (slot4 pu i) s4 (m4.trans hm) (f4.trans hf)
      rwa [ite_eq_right fun q => (q _ (List.getElem_mem hi')).elim c hh] at this

/-- The search of a covering term. -/
theorem fnd_wp {b T : W} {l : List Tm} {t : Tm} {B : Nat} (h : NfAt C s.mem b l) (hl : ∀ u ∈ l, Ok B u) (hB : B < 2 ^ 31) (ht : Ok B t)
    (h' : ArgsAt C s.mem (T + 12) (t.g.map nw)) {ing E aa : W} {Q : SR → St σ → Prop}
    (hQ : ∀ p s', s'.mem = s.mem → s'.ffi = s.ffi →
      Q (.norm [pt b l, p, if fnd t l = true then 1 else 0, ing, nw t.k, nw t.a, nw t.g.length, E, T, aa, b]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0)) (fndBody C)
      [pt b l, b + 4, 0, ing, nw t.k, nw t.a, nw t.g.length, E, T, aa, b]) Q X s := by
  have tk : t.k < 2 ^ 32 := by have := ht.k; omega
  refine wp_while (fun vs s' => ∃ l1 l2, l = l1 ++ l2 ∧ fnd t l2 = fnd t l ∧
    vs = [pt b l, pt b l1, 0, ing, nw t.k, nw t.a, nw t.g.length, E, T, aa, b] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_
    ⟨[], l, rfl, rfl, by rw [pt_nil], rfl, rfl⟩
  rintro vs s1 ⟨l1, l2, rfl, he, rfl, hm, hf⟩
  cases l2 with
  | nil =>
    refine ⟨0, by rw [List.append_nil]; exact congrArg some (ite_eq_right (BitVec.lt_irrefl _)), fun _ => ?_, fun e => absurd rfl e⟩
    have := hQ (pt b l1) s1 hm hf
    rw [← he] at this
    exact this
  | cons u l2 =>
    have hu := hl u (by simp)
    have uk : u.k < 2 ^ 32 := by have := hu.k; omega
    obtain ⟨c0, r1, r2, r3, r4, r5⟩ := h.cur hu.len
    refine ⟨1, congrArg some (ite_eq_left c0), fun e => absurd e (by decide), fun _ => ?_⟩
    have hstep : fnd t (u :: l2) = (decide (u.a = t.a ∧ t.k ≤ u.k ∧ ∀ z ∈ u.g, z = t.a ∨ z ∈ t.g) || fnd t l2) := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, fnd_iff, fnd_iff]
      simp only [List.mem_cons, exists_eq_or_imp]
    refine wp_ev (a := nw u.g.length) (by show ld32 C s1.mem _ = _; rw [hm]; exact r3) (wp_ev (a := nw u.a) (by show ld32 C s1.mem _ = _; rw [hm]; exact r1) (wp_popS ?_))
    refine wp_seqI (fun vs s2 => ¬ (u.a = t.a ∧ t.k ≤ u.k ∧ ∀ z ∈ u.g, z = t.a ∨ z ∈ t.g) ∧
      vs = [nw u.g.length, pt b (l1 ++ u :: l2), pt b l1, 0, ing, nw t.k, nw t.a, nw t.g.length, E, T, aa, b] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) ?_ ?_
    case refine_2 =>
      rintro vs s2 ⟨h1, rfl, h2, h3⟩
      refine wp_pure ⟨l1 ++ [u], l2, by simp, ?_, congrArg (fun z => [pt b (l1 ++ u :: l2), z, 0, ing, nw t.k, nw t.a, nw t.g.length, E, T, aa, b]) r5, h2, h3⟩
      rw [← he, hstep, decide_eq_false h1, Bool.false_or]
    refine wp_ite (fun ca => ?_) fun ca => wp_pure ⟨fun q => ca ((nw_eq hu.a32 ht.a32).mpr q.1), rfl, hm, hf⟩
    refine wp_ev (a := nw u.k) (by show ld32 C s1.mem _ = _; rw [hm]; exact r2) ?_
    refine wp_ite (fun ck => ?_) fun ck => wp_pure ⟨fun q => ck ((nw_le tk uk).mpr q.2.1), rfl, hm, hf⟩
    have ea : pt b l1 + 12 + nw u.g.length <<< (2 : Nat) = slot4 (pt b l1 + 12) u.g.length := by rw [slot4_shift, nw_toNat hu.len]
    show wp (PM.popS _ (PM.seqS (PM.while _ _ (1 :: (pt b l1 + 12 + nw u.g.length <<< (2 : Nat)) :: (pt b l1 + 12) :: nw u.g.length :: _)) _)) _ _ _
    rw [ea]
    refine wp_popS (wp_seqS (grd_wp (s := s1.dec) (ug := u.g) (tg := t.g) (a := t.a) (by rw [show s1.dec.mem = s.mem from hm]; exact r4)
      (by rw [show s1.dec.mem = s.mem from hm]; exact h') ht.a32 hu.g32 ht.g32 fun p s4 m4 f4 => ?_))
    by_cases hh : ∀ z ∈ u.g, z = t.a ∨ z ∈ t.g
    · rw [ite_eq_left hh]
      refine wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ?_
      have := hQ (pt b l1) s4 (m4.trans hm) (f4.trans hf)
      rw [← he, hstep, decide_eq_true ⟨(nw_eq hu.a32 ht.a32).mp ca, (nw_le tk uk).mp ck, hh⟩] at this
      exact this
    · rw [ite_eq_right hh]
      exact wp_ite (fun _ => wp_pure ⟨fun q => hh q.2.2, rfl, m4.trans hm, f4.trans hf⟩) fun q => absurd rfl q

set_option maxHeartbeats 1000000 in
/-- **`nf_leq`** is `leqN`. -/
theorem nf_leq_wp {a b : W} {la lb : List Tm} {B : Nat} (ha : NfAt C s.mem a la) (hb : NfAt C s.mem b lb) (hla : ∀ t ∈ la, Ok B t) (hlb : ∀ t ∈ lb, Ok B t)
    (hB : B < 2 ^ 31) : wp (Nm.l_nf_leq C a b) (fun x s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ x = if leqN la lb = true then 1 else 0) X s := by
  show wp (Nm.s_nf_leq C a b).1 _ _ _
  dsimp only [Nm.s_nf_leq]
  refine wp_ev (a := nw (4 * (enc la).length)) ha.len ?_
  refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ l1 l2, la = l1 ++ l2 ∧ leqN l2 lb = leqN la lb ∧
    vs = [pt a la, pt a l1, a, b] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨[], la, rfl, rfl, by rw [pt_nil]; rfl, rfl, rfl⟩))
  rintro vs s1 ⟨l1, l2, rfl, he, rfl, hm, hf⟩
  cases l2 with
  | nil =>
    refine ⟨0, by rw [List.append_nil]; exact congrArg some (ite_eq_right (BitVec.lt_irrefl _)), fun _ => ?_, fun e => absurd rfl e⟩
    exact wp_pure ⟨hm, hf, by rw [← he]; rfl⟩
  | cons t l2 =>
    have ht := hla t (by simp)
    have tk : t.k < 2 ^ 32 := by have := ht.k; omega
    obtain ⟨c0, r1, r2, r3, r4, r5⟩ := ha.cur ht.len
    refine ⟨1, congrArg some (ite_eq_left c0), fun e => absurd e (by decide), fun _ => ?_⟩
    have hstep : leqN (t :: l2) lb = (leqT lb t && leqN l2 lb) := rfl
    have bad : leqT lb t = false → ∀ s2 : St σ, s2.mem = s.mem → s2.ffi = s.ffi →
        s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ (0 : W) = if leqN (l1 ++ t :: l2) lb = true then 1 else 0 := fun q s2 h1 h2 =>
      ⟨h1, h2, by rw [← he, hstep, q]; rfl⟩
    refine wp_ev (a := nw t.g.length) (by show ld32 C s1.mem _ = _; rw [hm]; exact r3) (wp_ev (a := nw t.a) (by show ld32 C s1.mem _ = _; rw [hm]; exact r1)
      (wp_ev (a := nw t.k) (by show ld32 C s1.mem _ = _; rw [hm]; exact r2) (wp_popS ?_)))
    refine wp_seqI (fun vs s2 => leqT lb t = true ∧ vs = [nw t.k, nw t.a, nw t.g.length, pt a (l1 ++ t :: l2), pt a l1, a, b] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi) ?_ ?_
    case refine_2 =>
      rintro vs s2 ⟨h1, rfl, h2, h3⟩
      exact wp_pure ⟨l1 ++ [t], l2, by simp, by rw [← he, hstep, h1, Bool.true_and], congrArg (fun z => [pt a (l1 ++ t :: l2), z, a, b]) r5, h2, h3⟩
    refine wp_ite (fun cd => ?_) fun cd => wp_pure ⟨by unfold leqT; rw [decide_eq_true (ht.aD.mp (Decidable.not_not.mp cd)), Bool.true_or], rfl, hm, hf⟩
    have hD : t.a ≠ D := fun e => cd (ht.aD.mpr e)
    have hT : leqT lb t = ((decide (t.a = 0) || fnd t lb) && (decide (t.a ≠ 0 ∧ t.a ∈ t.g) || decide (t.k = 0) || decide (t.k ≤ evm t.g lb 0))) := by
      unfold leqT; rw [decide_eq_false hD, Bool.false_or]
    refine wp_popS (wp_seqI (fun vs s2 => (decide (t.a = 0) || fnd t lb) = true ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi ∧
      vs = [if t.a ≠ 0 ∧ t.a ∈ t.g then 1 else 0, nw t.k, nw t.a, nw t.g.length, pt a (l1 ++ t :: l2), pt a l1, a, b]) ?_ ?_)
    · refine wp_ite (fun c => ?_) fun c => ?_
      · have c := (nw0 ht.a32).mp c
        exact wp_pure ⟨by rw [decide_eq_true c, Bool.true_or], hm, hf, by rw [ite_eq_right fun q => q.1 c]⟩
      have c : t.a ≠ 0 := fun e => c ((nw0 ht.a32).mpr e)
      refine wp_seqS (wp_popS (wp_mem (z := t.a) (g := t.g) (by rw [show s1.dec.mem = s.mem from hm]; exact r4) rfl ht.a32 ht.g32
        (fun j => [j, 0, nw t.k, nw t.a, nw t.g.length, pt a (l1 ++ t :: l2), pt a l1, a, b])
        (fun j => [j, 1, nw t.k, nw t.a, nw t.g.length, pt a (l1 ++ t :: l2), pt a l1, a, b])
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun j s4 m4 f4 => ?_))
      have m4 : s4.mem = s.mem := m4.trans hm
      have f4 : s4.ffi = s.ffi := f4.trans hf
      have e : (if t.a ∈ t.g then ([j, 1, nw t.k, nw t.a, nw t.g.length, pt a (l1 ++ t :: l2), pt a l1, a, b] : List W)
          else [j, 0, nw t.k, nw t.a, nw t.g.length, pt a (l1 ++ t :: l2), pt a l1, a, b]) =
          [j, if t.a ≠ 0 ∧ t.a ∈ t.g then 1 else 0, nw t.k, nw t.a, nw t.g.length, pt a (l1 ++ t :: l2), pt a l1, a, b] := by
        by_cases hh : t.a ∈ t.g
        · rw [ite_eq_left hh, ite_eq_left ⟨c, hh⟩]
        · rw [ite_eq_right hh, ite_eq_right fun q => hh q.2]
      rw [e]
      generalize (if t.a ≠ 0 ∧ t.a ∈ t.g then (1 : W) else 0) = ing
      refine wp_ev (a := nw (4 * (enc lb).length)) (by rw [m4]; exact hb.len) (wp_popS (wp_seqS ?_))
      refine fnd_wp (s := s4) (l := lb) (t := t) (by rw [m4]; exact hb) hlb hB ht (by rw [m4]; exact r4) fun p s5 m5 f5 => ?_
      have m5 := m5.trans m4; have f5 := f5.trans f4
      cases hh : fnd t lb with
      | true => exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨by rw [Bool.or_true], m5, f5, rfl⟩
      | false => exact wp_ite (fun _ => wp_pure (bad (by rw [hT, decide_eq_false c, hh]; rfl) s5 m5 f5)) fun q => absurd rfl q
    · rintro vs s2 ⟨h1, h2, h3, rfl⟩
      rw [h1, Bool.true_and] at hT
      by_cases hi : t.a ≠ 0 ∧ t.a ∈ t.g
      · rw [ite_eq_left hi]
        exact wp_ite (fun q => absurd (show (1 : W) = 0 from q) (by decide)) fun _ => wp_pure ⟨by rw [hT, decide_eq_true hi]; rfl, rfl, h2, h3⟩
      rw [ite_eq_right hi]
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      refine wp_ite (fun c => wp_pure ⟨by rw [hT, decide_eq_true ((nw0 tk).mp c), Bool.or_true]; rfl, rfl, h2, h3⟩) fun c => ?_
      refine wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ => nf_evalmin_wp (s := s2.dec) (l := lb) (g := t.g) (B := B)
        (by rw [show s2.dec.mem = s.mem from h2]; exact hb) hlb hB (by rw [show s2.dec.mem = s.mem from h2]; exact r4) rfl ht.g32 ht.len) ?_
      rintro w s3 - ⟨e1, e2, rfl, e4⟩
      have e1 : s3.mem = s.mem := e1.trans h2
      have e2 : s3.ffi = s.ffi := e2.trans h3
      have cc := nw_lt (a := evm t.g lb 0) (b := t.k) (by omega) tk
      refine wp_ite (fun cw => wp_pure (bad ?_ s3 e1 e2)) fun cw => wp_pure ⟨?_, rfl, e1, e2⟩
      · rw [hT, decide_eq_false hi, decide_eq_false fun q => c ((nw0 tk).mpr q), decide_eq_false (by have := cc.mp cw; omega)]; rfl
      · have : ¬ evm t.g lb 0 < t.k := fun q => cw (cc.mpr q)
        rw [hT, decide_eq_true (show t.k ≤ evm t.g lb 0 by omega), Bool.or_true]
end
end ConPanqueque.Lift.Nf
#print axioms ConPanqueque.Lift.Nf.nf_evalmin_wp
#print axioms ConPanqueque.Lift.Nf.nf_leq_wp
