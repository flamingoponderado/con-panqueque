import ConPanqueque.Lift.Trial.NfLoops

/-!
# Trial: `nf_copy`

**`nf_copy_wp`**: the live terms of one normal form are copied, as they are, into an empty one.
-/

namespace ConPanqueque.Lift.Nf
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_succ slot4_toNat slot4_shift slot4_inj addK align8_toNat ne_of_toNat lo32_small ld32_congr)
open ConPanqueque.Lift.Stores (snoc_at wp_callC)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type}

/-- The live terms. -/
def live (l : List Tm) : List Tm := l.filter fun t => decide (t.a ≠ D)

theorem live_append (l l' : List Tm) : live (l ++ l') = live l ++ live l' := List.filter_append ..

theorem live_ok {B : Nat} {l : List Tm} (h : ∀ t ∈ l, Ok B t) : ∀ t ∈ live l, Ok B t := fun t ht => h t (List.mem_filter.mp ht).1

theorem den_live_eq (ψ : Nat → Nat) (l : List Tm) : den ψ (live l) = den ψ l := by
  refine eq_of_le fun m => ?_
  rw [den_le, den_live]
  exact ⟨fun h t ht hD => h t (List.mem_filter.mpr ⟨ht, by simpa using hD⟩), fun h t ht => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
    exact h t h1 (by simpa using h2)⟩

theorem enc_live_le : ∀ l : List Tm, (enc (live l)).length ≤ (enc l).length
  | [] => Nat.le_refl _
  | t :: l => by
    have ih := enc_live_le l
    have e : live (t :: l) = if t.a ≠ D then t :: live l else live l := by simp [live, List.filter_cons]
    rw [e, enc_cons, List.length_append]
    split
    · rw [enc_cons, List.length_append]; omega
    · omega

/-- The words of a normal form are short. -/
theorem enc_lo {B : Nat} (hB : B < 2 ^ 32) {l : List Tm} (h : ∀ t ∈ l, Ok B t) : ∀ w ∈ enc l, lo32 w = w := by
  intro w hw
  obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp hw
  have o := h t ht
  have sm : ∀ {x : Nat}, x < 2 ^ 32 → lo32 (nw x) = nw x := fun hx => lo32_small (by rw [nw_toNat hx]; exact hx)
  simp only [tmW, List.mem_cons, List.mem_map] at hw
  rcases hw with rfl | rfl | rfl | ⟨z, hz, rfl⟩
  · exact sm o.a32
  · exact sm (by have := o.k; omega)
  · exact sm o.len
  · exact sm (o.g32 z hz)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ}

set_option maxHeartbeats 1000000 in
/-- **`nf_copy`** keeps the live terms. -/
theorem nf_copy_wp (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {nf b : W} {ts : List Tm} {B : Nat} (hP : Pl C nf) (h : NfAt C s.mem b ts) (hts : ∀ t ∈ ts, Ok B t)
    (hB : B < 2 ^ 32) (hal : b.toNat % 8 = 0) (hlo : POOL ≤ b.toNat) (hb : b.toNat + 4 + 4 * (enc ts).length ≤ nf.toNat) (hnf : nf.toNat + 64 < PEND) :
    wp (Nm.l_nf_copy C nf b) (fun _ s' => s'.ffi = s.ffi ∧ NfAt C s'.mem nf (live ts) ∧ Fr nf s.mem s'.mem) X s := by
  have al := hP.al; have lo := hP.lo; have fit := h.fit
  have e4 := p4 (nf := nf) (by omega)
  have b4 := p4 (nf := b) (by omega)
  have hw := enc_lo hB hts
  have hlen : (nw (4 * (enc ts).length)).toNat = 4 * (enc ts).length := by simp only [nw, BitVec.toNat_ofNat]; omega
  show wp (Nm.s_nf_copy C nf b).1 _ _ _
  dsimp only [Nm.s_nf_copy]
  refine wp_ev (a := nw (4 * (enc ts).length)) (by exact h.len) ?_
  refine wp_ite (fun _ => wp_throw (hX _)) fun c => ?_
  have c : ¬ (150322806784 : W) ≤ nf + 4 + (b + 4 + nw (4 * (enc ts).length) - (b + 4)) := c
  rw [show b + 4 + nw (4 * (enc ts).length) - (b + 4) = nw (4 * (enc ts).length) by rw [BitVec.add_comm, BitVec.add_sub_cancel],
    BitVec.le_def, BitVec.toNat_add, e4, hlen, show (150322806784 : W).toNat = PEND from rfl] at c
  have room : nf.toNat + 4 + 4 * (enc ts).length < PEND := by omega
  refine wp_retS ?_
  refine wp_seqI (fun vs s' => vs = [slot4 (nf + 4) (enc (live ts)).length, pt b ts, pt b ts, nf, b] ∧ s'.ffi = s.ffi ∧
    ArgsAt C s'.mem (nf + 4) (enc (live ts)) ∧ Fr nf s.mem s'.mem) ?_ ?_
  · refine wp_while (fun vs s' => ∃ l1 l2, ts = l1 ++ l2 ∧ vs = [slot4 (nf + 4) (enc (live l1)).length, pt b ts, pt b l1, nf, b] ∧ s'.ffi = s.ffi ∧
      ArgsAt C s'.mem (nf + 4) (enc (live l1)) ∧ Fr nf s.mem s'.mem) ?_
      ⟨[], ts, rfl, by rw [pt_nil]; show _ = [slot4 (nf + 4) 0, _, _, _, _]; rw [slot4_zero]; rfl, rfl,
        ⟨by omega, by show (nf + 4).toNat + 4 * 0 < 2 ^ 64; omega, fun j x hx => by simp [live, enc] at hx⟩, Fr.refl _ _⟩
    rintro vs s1 ⟨l1, l2, rfl, rfl, f1, g1, k1⟩
    cases l2 with
    | nil =>
      refine ⟨0, by rw [List.append_nil]; exact congrArg some (ite_eq_right (BitVec.lt_irrefl _)), fun _ => ?_, fun e => absurd rfl e⟩
      rw [List.append_nil]; exact ⟨rfl, f1, g1, k1⟩
    | cons t l2 =>
      have ht := hts t (by simp)
      have h1 := h.keep k1.two hP.al hal hlo hb
      obtain ⟨c0, r1, r2, r3, r4, r5⟩ := h1.cur ht.len
      refine ⟨1, congrArg some (ite_eq_left c0), fun e => absurd e (by decide), fun _ => ?_⟩
      have gl := glen (l1 := l1) (l2 := l2) (t := t)
      have le1 := enc_live_le l1
      refine wp_ev (a := nw t.g.length) (by exact r3) (wp_ev (a := nw t.a) (by exact r1) (wp_popS ?_))
      have r5' : (([slot4 (nf + 4) (enc (live l1)).length, pt b (l1 ++ t :: l2), pt b l1, nf, b] : List W).getD 2 0 + 12 + nw t.g.length <<< (2 : Nat)) = pt b (l1 ++ [t]) := r5
      rw [r5']
      refine wp_seqI (fun vs s2 => ∃ x, vs = [pt b (l1 ++ [t]), slot4 (nf + 4) (enc (live (l1 ++ [t]))).length, pt b (l1 ++ t :: l2), x, nf, b] ∧ s2.ffi = s.ffi ∧
        ArgsAt C s2.mem (nf + 4) (enc (live (l1 ++ [t]))) ∧ Fr nf s.mem s2.mem) ?_ ?_
      case refine_2 =>
        rintro vs s2 ⟨x, rfl, f2, g2, k2⟩
        exact wp_pure ⟨l1 ++ [t], l2, by simp, rfl, f2, g2, k2⟩
      refine wp_ite (fun cd => ?_) fun cd => ?_
      case refine_2 =>
        have e : live (l1 ++ [t]) = live l1 := by
          rw [live_append]; simp [live, ht.aD.mp (Decidable.not_not.mp cd)]
        exact wp_pure ⟨_, by rw [e], f1, by rw [e]; exact g1, k1⟩
      have hD : t.a ≠ D := fun e => cd (ht.aD.mpr e)
      have e : enc (live (l1 ++ [t])) = enc (live l1) ++ tmW t := by
        rw [live_append, enc_append]; simp [live, hD, enc]
      rw [e]
      have tl := tmW_len t
      have ef : ∀ j, j ≤ (tmW t).length → (slot4 (b + 4) ((enc l1).length + j)).toNat = b.toNat + 4 + 4 * ((enc l1).length + j) := fun j hj => by
        rw [slot4_toNat (n := (enc (l1 ++ t :: l2)).length) (by omega) (by omega)]; omega
      have ez : pt b (l1 ++ [t]) = slot4 (b + 4) ((enc l1).length + (tmW t).length) := by
        unfold pt; rw [enc_append, List.length_append, show enc [t] = tmW t from List.append_nil _]
      refine wp_while (fun vs s2 => ∃ j, j ≤ (tmW t).length ∧ vs = [pt b (l1 ++ [t]), slot4 (nf + 4) ((enc (live l1)).length + j), pt b (l1 ++ t :: l2),
          slot4 (b + 4) ((enc l1).length + j), nf, b] ∧ s2.ffi = s.ffi ∧
        ArgsAt C s2.mem (nf + 4) (enc (live l1) ++ (tmW t).take j) ∧ Fr nf s.mem s2.mem) ?_
        ⟨0, Nat.zero_le _, rfl, f1, by simpa using g1, k1⟩
      rintro vs s2 ⟨j, hj, rfl, f2, g2, k2⟩
      have cj : slot4 (b + 4) ((enc l1).length + j) < pt b (l1 ++ [t]) ↔ j < (tmW t).length := by
        rw [ez, BitVec.lt_def, ef j hj, ef _ (Nat.le_refl _)]; omega
      refine ⟨_, rfl, fun e0 => ?_, fun e1 => ?_⟩
      · have hj' : ¬ j < (tmW t).length := fun hj' => by
          have : (if slot4 (b + 4) ((enc l1).length + j) < pt b (l1 ++ [t]) then (1 : W) else 0) = 0 := e0
          rw [ite_eq_left (cj.mpr hj')] at this; exact absurd this (by decide)
        obtain rfl : j = (tmW t).length := by omega
        rw [List.take_length] at g2
        exact ⟨_, by rw [List.length_append], f2, g2, k2⟩
      · have hj' : j < (tmW t).length := Decidable.byContradiction fun hj' => by
          have : (if slot4 (b + 4) ((enc l1).length + j) < pt b (l1 ++ [t]) then (1 : W) else 0) ≠ 0 := e1
          exact this (ite_eq_right fun q => hj' (cj.mp q))
        have hget : (enc (l1 ++ t :: l2))[(enc l1).length + j]? = some (tmW t)[j] := by
          rw [enc_append, enc_cons, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hj', List.getElem?_eq_getElem hj']
        have h2 := (h.keep k2.two hP.al hal hlo hb).at_.rd _ _ hget
        have lk : (tmW t)[j] = lo32 (tmW t)[j] := (hw _ (List.mem_of_getElem? hget)).symm
        have ol : (enc (live l1) ++ (tmW t).take j).length = (enc (live l1)).length + j := by rw [List.length_append, List.length_take]; omega
        obtain ⟨m3, a1, a2, -, a4⟩ := snoc2 (v := (tmW t)[j]) hP g2 lk.symm (by rw [ol]; omega)
        rw [ol] at a1
        refine wp_ev (a := (tmW t)[j]) (by exact h2) (wp_upd (m := m3) (by exact a1) (wp_pure ⟨j + 1, hj', ?_, f2, ?_, k2.trans a4⟩))
        · show [_, slot4 (nf + 4) ((enc (live l1)).length + j) + 4, _, slot4 (b + 4) ((enc l1).length + j) + 4, _, _] = _
          rw [← Nat.add_assoc, ← Nat.add_assoc, slot4_succ, slot4_succ]
        · rw [List.take_succ_eq_append_getElem hj', ← List.append_assoc]; exact a2
  · rintro vs s2 ⟨rfl, f2, g2, k2⟩
    have le1 := enc_live_le ts
    have eo : slot4 (nf + 4) (enc (live ts)).length - (nf + 4) = nw (4 * (enc (live ts)).length) := by
      show nf + 4 + _ - (nf + 4) = _
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
    show wp (PM.upd (fun x_1 => st32 C x_1 nf (slot4 (nf + 4) (enc (live ts)).length - (nf + 4))) _) _ _ _
    rw [eo]
    have sl : lo32 (nw (4 * (enc (live ts)).length)) = nw (4 * (enc (live ts)).length) := lo32_small (by simp only [nw, BitVec.toNat_ofNat]; omega)
    obtain ⟨m2, q1, q2, q3, q4⟩ := st32_frame (C := C) (m := s2.mem) (nw (4 * (enc (live ts)).length)) (a := nf) (by omega)
      (hP.dom _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))
    refine wp_upd (m := m2) (by exact q1) (wp_pure ⟨f2, ⟨by rw [q2, sl], ?_, by omega⟩, k2.trans fun a ha => q4 a (ne_of_toNat (by rw [align8_toNat]; omega))⟩)
    exact ⟨g2.al, g2.fits, fun j x hx => by
      have hj : j < (enc (live ts)).length := (List.getElem?_eq_some_iff.mp hx).1
      have := g2.toNat (j := j) (by omega)
      rw [q3 _ (by omega) (ne_of_toNat (by omega))]; exact g2.rd j x hx⟩

theorem Bld.copy (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {nf b : W} {m0 : W → W} {φ0 : HolFfiState σ} {B : Nat} {ts : List Tm} (hP : Pl C nf) (hnf : nf.toNat + 64 < PEND)
    (h : Bld C nf m0 φ0 B s []) (hB : B < 2 ^ 32) (hq : NfAt C m0 b ts) (hts : ∀ t ∈ ts, Ok B t) (hal : b.toNat % 8 = 0) (hlo : POOL ≤ b.toNat)
    (hb : b.toNat + 4 + 4 * (enc ts).length ≤ nf.toNat) : wp (Nm.l_nf_copy C nf b) (fun _ s' => Bld C nf m0 φ0 B s' (live ts)) X s :=
  (nf_copy_wp hX hP (hq.keep h.fr hP.al hal hlo hb) hts hB hal hlo hb hnf).imp (fun _ _ q => ⟨q.2.1, live_ok hts, h.fr.trans q.2.2.two, q.1.trans h.ffi⟩) fun _ _ _ x => x
end
end ConPanqueque.Lift.Nf
#print axioms ConPanqueque.Lift.Nf.nf_copy_wp
