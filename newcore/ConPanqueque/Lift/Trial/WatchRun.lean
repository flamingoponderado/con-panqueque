import ConPanqueque.Lift.Trial.WatchTab

/-!
# Trial: the scan of the watched names

While the watched names are interned the table of their rows is full; **`fe_watch_row_wp`**: the scan finds the row `j` of the name, marks the name with it and puts its id into the cell.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The row `k` of the table. -/
def wtA (k : Nat) : W := 136367308800 + nw k <<< (5 : Nat) + nw k <<< (4 : Nat)

theorem wtA_nat {k : Nat} (h : k < 2 ^ 20) : (wtA k).toNat = 136367308800 + 48 * k := by
  unfold wtA
  rw [BitVec.toNat_add, BitVec.toNat_add, shl_nat, shl_nat, nw64 (by omega), show (136367308800 : W).toNat = 136367308800 from rfl]; omega

theorem wtA_off {k o : Nat} {c : W} (h : k < 2 ^ 20) (hc : c.toNat = o) (ho : o < 48) : (wtA k + c).toNat = 136367308800 + 48 * k + o := by
  rw [BitVec.toNat_add, wtA_nat h, hc]; omega

/-- **The rows are in the table.** -/
def WtT (m : W → W) : Prop := ∀ i r, WL[i]? = some r → m (wtA (i + 1)) = nw r.pw ∧ m (wtA (i + 1) + 8) = nw r.len ∧ m (wtA (i + 1) + 16) = r.w0 ∧ m (wtA (i + 1) + 24) = r.w1 ∧ m (wtA (i + 1) + 32) = r.cell

theorem WtT.frame {m m' : W → W} (h : WtT m) (o : ∀ q : W, 136367308800 ≤ q.toNat → q.toNat < 136367312640 → m' q = m q) : WtT m' := by
  intro i r hr
  have hi : i < 78 := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := h i r hr
  have b0 := wtA_nat (k := i + 1) (by omega)
  have b1 := wtA_off (k := i + 1) (c := 8) (o := 8) (by omega) rfl (by omega)
  have b2 := wtA_off (k := i + 1) (c := 16) (o := 16) (by omega) rfl (by omega)
  have b3 := wtA_off (k := i + 1) (c := 24) (o := 24) (by omega) rfl (by omega)
  have b4 := wtA_off (k := i + 1) (c := 32) (o := 32) (by omega) rfl (by omega)
  exact ⟨(o _ (by omega) (by omega)).trans a1, (o _ (by omega) (by omega)).trans a2, (o _ (by omega) (by omega)).trans a3, (o _ (by omega) (by omega)).trans a4, (o _ (by omega) (by omega)).trans a5⟩

/-- An aligned word is its eight bytes. -/
theorem win0 {m : W → W} {a d : Nat} (ha : a % 8 = 0) (hd : d % 8 = 0) (h : a + d + 8 < 2 ^ 64) : (m (nw (a + d))).toNat = W8 (Bt m (nw a)) d := by
  have e : ∀ k, k < 8 → Bt m (nw a) (d + k) = (m (nw (a + d))).toNat / 256 ^ k % 256 := fun k hk => by
    have e1 := off_nat (p := nw a) (k := d + k) (by rw [nw64 (by omega)]; omega)
    rw [nw64 (by omega)] at e1
    show byt _ _ = _
    unfold byt
    rw [show align8 (nw a + nw (d + k)) = nw (a + d) from BitVec.eq_of_toNat_eq (by rw [align8_toNat, e1, nw64 (by omega)]; omega), e1, show (a + (d + k)) % 8 = k by omega]
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  have e4 := e 4 (by decide); have e5 := e 5 (by decide); have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  have hx := (m (nw (a + d))).isLt
  rw [Nat.add_zero] at e0
  unfold W8
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  omega

/-- The two words of a component of up to 16 bytes. -/
def ww0 (l : List UInt8) : W := nw (W8 (lb l) 0)
def ww1 (l : List UInt8) : W := if 8 < l.length then nw (W8 (lb l) 8) else 0

theorem wl_win : WL.all (fun r => decide (r.w0 = ww0 r.by) && decide (r.w1 = ww1 r.by) && decide (r.by.length = r.len) && decide (r.cell ≠ 0)) = true := by decide +kernel

theorem full_win {m : W → W} {a : Nat} {l : List UInt8} (h : SrcB C m (nw a) l) (ha : a % 8 = 0) {d : Nat} (hd : d % 8 = 0) (hl : d + 8 ≤ l.length) : m (nw (a + d)) = nw (W8 (lb l) d) := by
  have q := h.rd.lt
  have b : a % 2 ^ 64 = (nw a).toNat := (BitVec.toNat_ofNat a 64).symm
  have ea : nw (a % 2 ^ 64) = nw a := BitVec.eq_of_toNat_eq (by rw [b, nw64 (nw a).isLt])
  have ed : nw (a + d) = nw (a % 2 ^ 64 + d) := by unfold nw; rw [BitVec.ofNat_add, BitVec.ofNat_add]; exact congrArg (· + _) ea.symm
  apply BitVec.eq_of_toNat_eq
  rw [ed, win0 (by omega) hd (by omega), ea, nw64 (W8_lt (lb_lt l) d)]
  exact W8_congr fun k hk => h.bt (by omega)

theorem part_win {m : W → W} {a : Nat} {l : List UInt8} (h : SrcB C m (nw a) l) (ha : a % 8 = 0) (ha2 : a + 64 < 2 ^ 64) {d r : Nat} (hd : d % 8 = 0) (hr : d + r = l.length) (h0 : 0 < r) (h8 : r < 8) (d16 : d ≤ 16) :
    m (nw (a + d)) &&& ((1 : W) <<< (8 * r) - 1) = nw (W8 (lb l) d) :=
  tail_win h (win0 ha hd (by omega)) hr h0 h8

set_option maxHeartbeats 1600000 in
/-- **The scan finds the row of the name.** -/
theorem fe_watch_row_wp (hA : DomAll C) {s : St σ} (hT : WtT s.mem) (h0 : s.mem 68719483488 = nw 78) {j : Nat} {r : WE} (hr : WL[j]? = some r) {id a : Nat} (hid : id ≤ 2 ^ 27) (ha : a % 8 = 0) (h1 : 2 ^ 31 ≤ a) (h2 : a + 64 ≤ 335007449088)
    (hs : SrcB C s.mem (nw a) r.by) {Q : W → St σ → Prop}
    (hK : ∀ w s', s'.ffi = s.ffi → s'.mem = upd1 (upd1 s.mem (nmr id + 8) (s.mem (nmr id + 8) ||| nw (j + 1) <<< (48 : Nat))) r.cell (nw id) → Q w s') :
    wp (Nm.l_fe_watch C (nw id) (nw r.pw) (nw a) (nw r.by.length)) Q X s := by
  have hj : j < 78 := (List.getElem?_eq_some_iff.mp hr).1
  have hrm := List.mem_of_getElem? hr
  have hw := List.all_eq_true.1 wl_win r hrm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨w0e, w1e⟩, hlen⟩, hc0⟩ := hw
  obtain ⟨r', r1, -, r3, r4, -⟩ := wl_at hj
  obtain rfl : r' = r := Option.some.inj (r1.symm.trans hr)
  obtain ⟨hcell, hc8⟩ := wl_cell r' hrm
  rw [← hlen] at r3 r4
  obtain ⟨l, hl⟩ : ∃ l, l = r'.by := ⟨_, rfl⟩
  rw [← hl] at hs r3 r4 w0e w1e hlen ⊢
  have ea := nw64 (k := a) (by omega)
  have en := nw64 (k := l.length) (by omega)
  have e8 : (nw a + 8 : W) = nw (a + 8) := (BitVec.ofNat_add a 8).symm
  have ea8 := nw64 (k := a + 8) (by omega)
  have k8 : (8 : W).toNat = 8 := rfl
  have k16 : (16 : W).toNat = 16 := rfl
  have k48 : (48 : W).toNat = 48 := rfl
  dsimp only [Nm.l_fe_watch, Nm.s_fe_watch]
  refine wp_ite (fun c => absurd c fun c => by have c : (16 : W).toNat < (nw l.length).toNat := c; omega) fun _ => ?_
  refine wp_ev (a := s.mem (nw a)) (by show ld64 C s.mem _ = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega))]) ?_
  refine wp_retS (wp_seqI (fun vs s' => vs = [ww1 l, ww0 l, nw id, nw r'.pw, nw a, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
  · refine wp_ite (fun g => ?_) fun g => ?_
    · have g : l.length < 8 := by have g : (nw l.length).toNat < (8 : W).toNat := g; omega
      have es : (nw l.length <<< (3 : Nat)).toNat = 8 * l.length := by rw [shl_nat, en]; omega
      refine wp_ite (fun _ => wp_pure ⟨?_, rfl, rfl⟩) fun z => absurd (by omega) z
      have := part_win hs ha (by omega) (d := 0) rfl (Nat.zero_add _) r4 g (by omega)
      rw [Nat.add_zero] at this
      rw [es, this, show ww1 l = 0 from ite_eq_right (by omega)]; rfl
    · have g : 8 ≤ l.length := by have g : ¬ (nw l.length).toNat < (8 : W).toNat := g; omega
      have f0 : s.mem (nw a) = ww0 l := full_win hs ha (d := 0) rfl (by omega)
      rw [f0]
      refine wp_ite (fun g => ?_) fun g1 => wp_pure ⟨?_, rfl, rfl⟩
      · have g : 8 < l.length := by have g : (8 : W).toNat < (nw l.length).toNat := g; omega
        have w1v : ww1 l = nw (W8 (lb l) 8) := ite_eq_left g
        refine wp_ev (a := s.mem (nw (a + 8))) (by show ld64 C s.mem _ = _; rw [e8, ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega))]) ?_
        refine wp_ite (fun g2 => ?_) fun g2 => wp_pure ⟨?_, rfl, rfl⟩
        · have g2 : l.length < 16 := by have g : (nw l.length).toNat < (16 : W).toNat := g2; omega
          have es : ((nw l.length - 8) <<< (3 : Nat)).toNat = 8 * (l.length - 8) := by
            rw [shl_nat, show (nw l.length - 8 : W).toNat = l.length - 8 by rw [BitVec.toNat_sub, en, k8]; omega]; omega
          refine wp_ite (fun _ => wp_pure ⟨?_, rfl, rfl⟩) fun z => absurd (by omega) z
          rw [es, part_win hs ha (by omega) (d := 8) rfl (by omega) (by omega) (by omega) (by omega), w1v]
        · have g2 : ¬ l.length < 16 := fun c => g2 (by show (nw l.length).toNat < (16 : W).toNat; omega)
          rw [full_win hs ha (d := 8) rfl (by omega), w1v]
      · have g1 : ¬ 8 < l.length := fun c => g1 (by show (8 : W).toNat < (nw l.length).toNat; omega)
        rw [show ww1 l = 0 from ite_eq_right g1]
  · rintro _ ⟨m1, c1, f1⟩ ⟨rfl, m2, f2⟩
    dsimp only at m2 f2
    subst m2 f2
    refine wp_ev (a := nw 78) (by show ld64 C s.mem 68719483488 = _; rw [ld64, ite_eq_left (hA _ (by decide) (by decide) (by decide)), h0]) (wp_popS (wp_seqS ?_))
    refine wp_while (fun vs s' => ∃ i, i ≤ j ∧ vs = [wtA (i + 1), nw 78, nw (i + 1), ww1 l, ww0 l, nw id, nw r'.pw, nw a, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨0, Nat.zero_le _, rfl, rfl, rfl⟩
    rintro _ ⟨m1, k1, f1⟩ ⟨i, hi, rfl, m2, f2⟩
    dsimp only at m2 f2
    subst m2 f2
    refine ⟨1, ?_, fun z => absurd z (by decide), fun _ => ?_⟩
    · show some (if nw (i + 1) ≤ nw 78 then (1 : W) else 0) = _
      rw [ite_eq_left ((Txt.nw_le (by omega) (by omega)).2 (by omega))]
    obtain ⟨q, q1⟩ : ∃ q, WL[i]? = some q := ⟨_, List.getElem?_eq_getElem (by rw [wl_len]; omega)⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hT i q q1
    have b0 := wtA_nat (k := i + 1) (by omega)
    have b1 := wtA_off (k := i + 1) (c := 8) (o := 8) (by omega) rfl (by omega)
    have b2 := wtA_off (k := i + 1) (c := 16) (o := 16) (by omega) rfl (by omega)
    have b3 := wtA_off (k := i + 1) (c := 24) (o := 24) (by omega) rfl (by omega)
    have b4 := wtA_off (k := i + 1) (c := 32) (o := 32) (by omega) rfl (by omega)
    have next : i ≠ j → wp ((PM.pure (SR.norm [wtA (i + 1), nw 78, nw (i + 1), ww1 l, ww0 l, nw id, nw r'.pw, nw a, nw l.length]) : PM σ SR)) (seqQ (fun x => PM.pure (SR.norm ((x.set 2 (x.getD 2 0 + 1)).set 0 (x.getD 0 0 + 48))))
        (loopQ (fun vs s' => ∃ i, i ≤ j ∧ vs = [wtA (i + 1), nw 78, nw (i + 1), ww1 l, ww0 l, nw id, nw r'.pw, nw a, nw l.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi)
          (seqQ (fun x => PM.pure (SR.retv 0)) (popQ (fun vs => vs.tail.tail.tail) (retQ Q)) X)) X) X (St.dec ⟨s.mem, k1, s.ffi⟩) := fun hne => by
      refine wp_pure (wp_pure ⟨i + 1, by omega, ?_, rfl, rfl⟩)
      show [wtA (i + 1) + 48, nw 78, nw (i + 1) + 1, _, _, _, _, _, _] = _
      rw [show nw (i + 1) + 1 = nw (i + 1 + 1) from (BitVec.ofNat_add (i + 1) 1).symm, show wtA (i + 1) + 48 = wtA (i + 1 + 1) from BitVec.eq_of_toNat_eq (by rw [wtA_nat (by omega), BitVec.toNat_add, b0, k48]; omega)]
    refine wp_ev (a := nw q.pw) (by show ld64 C s.mem (wtA (i + 1)) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega)), a1]) (wp_seqS ?_)
    have pwb : ∀ {k : Nat} {q : WE}, WL[k]? = some q → q.pw < 2 ^ 64 ∧ q.len < 2 ^ 64 := fun {k q} h => by
      have hk : k < 78 := (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨x, x1, x2, x3, -⟩ := wl_at hk
      obtain rfl : x = q := Option.some.inj (x1.symm.trans h)
      exact ⟨by omega, by omega⟩
    have same : i = j → q = r' := fun c => by subst c; exact Option.some.inj (q1.symm.trans hr)
    refine wp_ite (fun g1 => ?_) fun g1 => next fun c => g1 (congrArg (fun q => nw q.pw) (same c))
    refine wp_ev (a := nw q.len) (by show ld64 C s.mem (wtA (i + 1) + 8) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega)), a2]) ?_
    refine wp_ite (fun g2 => ?_) fun g2 => next fun c => g2 (by rw [same c, ← hlen]; rfl)
    refine wp_ev (a := q.w0) (by show ld64 C s.mem (wtA (i + 1) + 16) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega)), a3]) ?_
    refine wp_ite (fun g3 => ?_) fun g3 => next fun c => g3 (by rw [same c]; exact w0e)
    refine wp_ev (a := q.w1) (by show ld64 C s.mem (wtA (i + 1) + 24) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega)), a4]) ?_
    refine wp_ite (fun g4 => ?_) fun g4 => next fun c => g4 (by rw [same c]; exact w1e)
    have ij : i = j := Decidable.byContradiction fun hne => (wl_ne (by omega) hj hne q1 hr).2
      ⟨nw_inj' (pwb q1).1 (pwb hr).1 g1, nw_inj' (pwb q1).2 (pwb hr).2 (g2.trans (by rw [← hlen]; rfl)), Eq.trans g3 w0e.symm, Eq.trans g4 w1e.symm⟩
    obtain rfl := same ij
    subst ij
    obtain ⟨n0, n1⟩ := nmr_nat hid
    refine wp_ev (a := s.mem (nmr id + 8)) (by show ld64 C s.mem (nmr id + 8) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega))]) ?_
    refine wp_st64 (hA (nmr id + 8) (by omega) (by omega) (by omega)) ?_
    have o4 : upd1 s.mem (nmr id + 8) (s.mem (nmr id + 8) ||| nw (i + 1) <<< (48 : Nat)) (wtA (i + 1) + 32) = q.cell := (upd1_ne _ _ (ne_of_toNat (by omega))).trans a5
    refine wp_ev (a := q.cell) (by show ld64 C (upd1 s.mem (nmr id + 8) (s.mem (nmr id + 8) ||| nw (i + 1) <<< (48 : Nat))) (wtA (i + 1) + 32) = _; rw [ld64, ite_eq_left (hA _ (by omega) (by omega) (by omega)), o4]) ?_
    refine wp_popS (wp_seqS (wp_ite (fun z => absurd z hc0) fun _ => ?_))
    have cd : 2 ^ 31 ≤ q.cell.toNat ∧ q.cell.toNat < 335007449088 := by unfold CellW at hcell; omega
    exact wp_st64 (hA q.cell hc8 (by omega) (by omega)) (wp_pure (wp_pure (hK _ _ rfl rfl)))

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.fe_watch_row_wp
