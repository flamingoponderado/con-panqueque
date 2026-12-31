import ConPanqueque.Lift.Trial.BigDivmod

/-!
# Trial: quotient, remainder and greatest common divisor of numbers

`bg_divmod`, `bg_gcd`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {N keep : Nat} {off : Nat → Nat} {L : Nat → List Nat}

theorem NPost.old {s : St σ} (h : BigC C s.mem N off L keep) {n : Nat} {x : W} (hx : NRep N L x n) : NPost C N off L keep n s x s :=
  ⟨.refl _, fun _ _ _ => rfl, N, off, L, .inl ⟨rfl, rfl, rfl⟩, h, hx⟩

/-- An array in the scratch slots becomes a number. -/
theorem mk3 (hC : Region.Dom C) (hB : DomB C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s s2 : St σ} (h : BigC C s.mem N off L keep) (hf : DropOk s.ffi relName)
    (e : s2.ffi = s.ffi) (o : ∀ q, ¬ SOwn q → s2.mem q = s.mem q) {p : W} {l : List Nat} (hp : Src C s2.mem p l) (hp8 : p.toNat % 8 = 0) (hap : 138781130752 ≤ p.toNat ∧ p.toNat + 4 * l.length ≤ 139854905344) :
    wp (Nm.l_bg_mk C p (nw l.length)) (NPost C N off L keep (val l) s) X s2 := by
  have := bg_mk_wp (X := X) hC hB hX (h.frame hC fun q hq => o q fun c => c.out hq) (by rw [e]; exact hf) hp (Nat.le_refl _) (by omega) hp8 (.inl hap)
  rw [List.take_length] at this
  exact this.imp (fun w s' hw => hw.at (by rw [e]; exact .refl _) fun q _ q2 => o q q2) fun _ _ _ x => x

theorem Place.lo {p : W} {n : Nat} (h : Place p n) : p.toNat + 4 * n ≤ 68719478096 ∨ 68719478128 ≤ p.toNat := by unfold Place at h; omega

/-- **`bg_divmod`** -/
theorem bg_divmod_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) (rem : W) :
    wp (Nm.l_bg_divmod C x y rem) (NPost C N off L keep (if rem = 0 then a / b else a % b) s) X s := by
  show wp (Nm.s_bg_divmod C _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_divmod]
  refine wp_ite (fun q => ?_) fun q => ?_
  · obtain rfl := (hy.zero_iff h).mp q
    refine wp_ite (fun c => wp_pure ?_) fun c => wp_pure ?_
    · rw [ite_eq_left c]; exact .zero h (Nat.div_zero _)
    · rw [ite_eq_right c, Nat.mod_zero]; exact .old h hx
  have b0 : b ≠ 0 := fun e => q ((hy.zero_iff h).mpr e)
  refine wp_retS (wp_ld2 (f := fun x => x.getD 1 0) hC hB h hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  have lb0 : 0 < lb.length := List.length_pos_iff.mpr fun e => b0 (by rw [← t.vb, e]; rfl)
  refine wp_ev (by exact t.ra) (wp_ev (by exact t.na) (wp_ev (by exact t.rb) (wp_ev (by exact t.nb) ?_)))
  have H : DHyp C s1.mem pa pb 139049574400 139183796224 la lb 2 3 :=
    { ha := t.sa, hb := t.sb, ta := t.ta, tb := t.tb, b0 := lb0, la := by omega, lb := by omega, q1 := by decide, q2 := by decide, r1 := by decide, r2 := by decide, hqr := by decide, eq := rfl, er := rfl
      a8 := t.a8, hpa := t.pla.lo, aa := fun k hk => t.pla.ap k (by omega), ab := fun k hk => t.plb.ap k (by omega) }
  refine wp_call ((bg_divmod_raw_wp (s := s1.dec) hC hD H).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨e1, e2, ⟨Q, q1, q2, rfl, q4, q5⟩, R, r1, r2, r3, r4, r5⟩
  have o : ∀ q, ¬ SOwn q → s2.mem q = s.mem q := fun q hq => (e2 q (.of (by decide) (by decide) hq)).trans (t.out hq)
  have t2 : (139049574400 : W).toNat = 139049574400 := rfl
  have t3 : (139183796224 : W).toNat = 139183796224 := rfl
  refine wp_ite (fun c => wp_popS ?_) fun c => wp_ev (a := nw R.length) (by show ld64 C s2.mem _ = _; rw [ld64, ite_eq_left (glob_rn hC), r3]) (wp_popS ?_)
  · have c : rem = 0 := c
    rw [ite_eq_left c, ← t.va, ← t.vb, ← q5]
    exact wp_call ((mk3 (s2 := s2.dec) hC hB hX h hf (e1.trans t.ffi) o q1 (by decide) (by rw [t2]; omega)).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)
  · have c : ¬ rem = 0 := c
    rw [ite_eq_right c, ← t.va, ← t.vb, ← r5]
    exact wp_call ((mk3 (s2 := s2.dec) hC hB hX h hf (e1.trans t.ffi) o r1 (by decide) (by rw [t3]; omega)).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)

theorem Arr.sown {m0 m : W → W} {d : W} {k n : Nat} {l : List Nat} (h : Arr C m0 m d n l) (hk : k < 8) (hn : n ≤ 33555456) (e : d.toNat = SA k) {q : W} (hq : ¬ SOwn q) : m q = m0 q :=
  h.same q (by unfold SOwn at hq; unfold SA at e; omega)

/-- **`bg_gcd`** -/
theorem bg_gcd_wp (hC : Region.Dom C) (hB : DomB C) (hD : DomS C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (h : BigC C s.mem N off L keep)
    (hf : DropOk s.ffi relName) {x y : W} {a b : Nat} (hx : NRep N L x a) (hy : NRep N L y b) : wp (Nm.l_bg_gcd C x y) (NPost C N off L keep (Nat.gcd a b) s) X s := by
  show wp (Nm.s_bg_gcd C _ _).1 _ _ _
  dsimp only [Nm.s_bg_gcd]
  refine wp_ite (fun q => wp_pure ?_) fun q1 => wp_ite (fun q => wp_pure ?_) fun q2 => wp_ite (fun q => wp_pure ?_) fun q3 => ?_
  · rw [(hx.zero_iff h).mp q, Nat.gcd_zero_left]; exact .old h hy
  · rw [(hy.zero_iff h).mp q, Nat.gcd_zero_right]; exact .old h hx
  · rw [← (hx.eq h hy).mp q, Nat.gcd_self]; exact .old h hx
  refine wp_retS (wp_ld2 (f := fun x => x.getD 1 0) hC hB h hx hy rfl fun s1 pa pb la lb t hB1 => ?_)
  have ka := t.ka; have kb := t.kb
  have h4 : Slot C 139318018048 33555440 := slotK hD (k := 4) (by decide) rfl
  have h5 : Slot C 139452239872 33555440 := slotK hD (k := 5) (by decide) rfl
  refine wp_ev (by exact t.na) (wp_ev (by exact t.nb) (wp_ev (by exact t.ra) (wp_popS ?_)))
  let K0 : List W := [139586461696, nw lb.length, 139452239872, nw la.length, 139318018048, x, y]
  refine wp_seqI (fun vs s' => vs = K0 ∧ s'.ffi = s.ffi ∧ Arr C s1.mem s'.mem 139318018048 33555440 la) ?_ ?_
  · refine wp_call ((bg_copy_wp (s := s1.dec) h4 t.sa (by omega) (by omega) ((t.pla.ap 4 (by decide)).apt rfl)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s2 ⟨f1, f2⟩
    exact wp_pure ⟨rfl, f1.trans t.ffi, f2⟩
  rintro _ s2 ⟨rfl, f1, hA2⟩
  have rb2 : ld64 C s2.mem 68719478064 = some pb := by
    have := t.rb
    rw [ld64] at this ⊢
    rwa [hA2.same _ (.inl (by decide))]
  refine wp_ev (by exact rb2) (wp_seqI (fun vs s' => vs = K0 ∧ s'.ffi = s.ffi ∧ Arr C s2.mem s'.mem 139452239872 33555440 lb) ?_ ?_)
  · refine wp_call ((bg_copy_wp (s := s2.dec) h5 (hA2.out h4 t.sb ((t.plb.ap 4 (by decide)).apt rfl)) (by omega) (by omega) ((t.plb.ap 5 (by decide)).apt rfl)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s3 ⟨f2, f3⟩
    exact wp_pure ⟨rfl, f2.trans f1, f3⟩
  rintro _ s3 ⟨rfl, f2, hA3⟩
  have sl : ∀ {j k n : Nat} {d : W}, d.toNat = SA j → j ≠ k → n ≤ 33555440 → Ap k d n := fun e h1 h2 => Ap.slot e h1 h2
  refine wp_seqI (fun vs s' => ∃ la k, vs.getD 3 0 = nw la.length ∧ (vs.getD 4 0).toNat = SA k ∧ k < 8 ∧ la.length ≤ 33554500 ∧ Src C s'.mem (vs.getD 4 0) la ∧ val la = Nat.gcd a b ∧ s'.ffi = s.ffi ∧
    ∀ q, ¬ SOwn q → s'.mem q = s.mem q) ?_ ?_
  · refine wp_while (fun vs s' => ∃ pt lb pb la pa ka kb kt, vs = [pt, nw lb.length, pb, nw la.length, pa, x, y] ∧ pa.toNat = SA ka ∧ pb.toNat = SA kb ∧ pt.toNat = SA kt ∧ 4 ≤ ka ∧ ka < 8 ∧ 4 ≤ kb ∧ kb < 8 ∧ 4 ≤ kt ∧ kt < 8 ∧
      ka ≠ kb ∧ ka ≠ kt ∧ kb ≠ kt ∧ la.length ≤ 33554500 ∧ lb.length ≤ 33554500 ∧ Src C s'.mem pa la ∧ Src C s'.mem pb lb ∧ Top la ∧ Top lb ∧ Nat.gcd (val la) (val lb) = Nat.gcd a b ∧ s'.ffi = s.ffi ∧
      ∀ q, ¬ SOwn q → s'.mem q = s.mem q) ?_ ?_
    · rintro _ s4 ⟨pt, lb, pb, la, pa, ka, kb, kt, rfl, ea, eb, et, a1, a2, b1, b2, c1, c2, d1, d2, d3, l1, l2, sa, sb, ta, tb, hg, g1, g2⟩
      refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
      · have : lb.length = 0 := nw_inj (by omega) (by decide) z
        obtain rfl := List.length_eq_zero_iff.mp this
        exact ⟨la, ka, rfl, ea, a2, l1, sa, by rw [← hg]; exact (Nat.gcd_zero_right _).symm, g1, g2⟩
      have lb0 : 0 < lb.length := Nat.pos_of_ne_zero fun e => z (by show nw lb.length = 0; rw [e]; rfl)
      have H : DHyp C s4.mem pa pb 139049574400 pt la lb 2 kt :=
        { ha := sa, hb := sb, ta := ta, tb := tb, b0 := lb0, la := l1, lb := l2, q1 := by decide, q2 := by decide, r1 := by omega, r2 := c2, hqr := by omega, eq := rfl, er := et
          a8 := (by rw [ea]; unfold SA; omega), hpa := .inr (by rw [ea]; unfold SA; omega), aa := fun k hk => sl ea (by omega) (by omega), ab := fun k hk => sl eb (by omega) (by omega) }
      refine wp_seqI (fun vs s' => vs = [pt, nw lb.length, pb, nw la.length, pa, x, y] ∧ ∃ w, DPost C s4.dec.dec la lb 2 kt 139049574400 pt w s') ?_ ?_
      · exact wp_call ((bg_divmod_raw_wp (s := St.dec s4.dec) hC hD H).imp (fun w s5 h => wp_pure ⟨rfl, w, h⟩) fun _ _ _ x => wp_throw x)
      rintro _ s5 ⟨rfl, w, e1, e2, -, R, r1, r2, r3, r4, r5⟩
      refine wp_ev (a := nw R.length) (by show ld64 C s5.mem _ = _; rw [ld64, ite_eq_left (glob_rn hC), r3]) (wp_pure ?_)
      refine ⟨pa, R, pt, lb, pb, kb, kt, ka, rfl, eb, et, ea, b1, b2, c1, c2, a1, a2, d3, Ne.symm d1, Ne.symm d2, l2, by omega, ?_, r1, tb, r2, ?_, e1.trans g1, fun q hq => (e2 q (.of (by decide) c2 hq)).trans (g2 q hq)⟩
      · refine sb.congr fun q h1 h2 h3 => ld32_congr h1 (e2 _ ?_)
        have := align8_toNat q
        rw [eb] at h2 h3
        unfold SA at h2 h3; unfold DOut SA; omega
      · rw [r5, ← hg, Nat.gcd_comm (val la), Nat.gcd_rec (val lb) (val la), Nat.gcd_comm]
    · exact ⟨_, lb, _, la, _, 4, 5, 6, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by omega, by omega,
        hA3.out h5 hA2.src ((sl (j := 4) (k := 5) rfl (by decide) (by omega)).apt rfl), hA3.src, t.ta, t.tb, by rw [t.va, t.vb], f2, fun q hq =>
          (hA3.sown (k := 5) (by decide) (by decide) rfl hq).trans ((hA2.sown (k := 4) (by decide) (by decide) rfl hq).trans (t.out hq))⟩
  rintro vs s4 ⟨la, k, g1, g2, g3, g4, g5, g6, g7, g8⟩
  rw [g1, ← g6]
  exact wp_call ((mk3 (s2 := s4.dec) hC hB hX h hf g7 g8 g5 (by rw [g2]; unfold SA; omega) (by rw [g2]; unfold SA; omega)).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_divmod_wp
#print axioms ConPanqueque.Lift.Big.bg_gcd_wp
