import ConPanqueque.Lift.Checker.NmLine
import ConPanqueque.Lift.Checker.LnNm
import ConPanqueque.Lift.Checker.LnSlow

/-!
# the name lines
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat ld32_congr addK ne_of_toNat relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front ConPanqueque.Lift.Nd
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_name_slow (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101, 95, 115, 108, 111, 119]) [a0] = Nm.l_fe_name_slow C a0 := by
  unfold Fd; rw [Nm.F_fe_name_slow h]; rfl
theorem Fd_name_add (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101, 95, 97, 100, 100]) [a0, a1, a2, a3, a4] = Nm.l_fe_name_add C a0 a1 a2 a3 a4 := by
  unfold Fd; rw [Nm.F_fe_name_add h]; rfl

/-- The id and the component a name line asks for. -/
def NmR (N : Nat) (ix : Nat → Nat) (q : Nat) (c : Cmpt) : Frontend.NameRec → Prop
  | .num a v => a < N ∧ q = ix a ∧ c = .num v
  | .str a y => a < N ∧ q = ix a ∧ c = .str (sby y)

section
variable {m m' : W → W} {nn e N : Nat} {K : Nat → Nat × Cmpt} {A ix : Nat → Nat}

/-- Only the words of the names matter; the pool may have grown. -/
theorem NmS.move (hA : DomAll C) (h : NmS C m nn K A e N ix) {e' : Nat} (he : e ≤ e') (h8 : e' % 8 = 0) (h2 : e' ≤ 119185342464) (hp : m' 68719483416 = nw e')
    (o : ∀ q : W, q ≠ 68719483392 → q ≠ 68719483416 → (q.toNat < 132070244352 ∨ 133143986176 ≤ q.toNat) → (q.toNat < e ∨ 119185342464 ≤ q.toNat) → m' q = m q) : NmS C m' nn K A e' N ix := by
  have hT := h.tab
  have t1 := hT.n1; have t2 := hT.e0
  have k1 : (68719483392 : W).toNat = 68719483392 := rfl
  have k2 : (68719483416 : W).toNat = 68719483416 := rfl
  have k3 : (68719476784 : W).toNat = 68719476784 := rfl
  have k4 : (68719483144 : W).toNat = 68719483144 := rfl
  have oT : ∀ q : W, T8.Own aN pN 28 q → m' q = m q := fun q hq => by
    have := ownN hq; exact o q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega)
  refine ⟨⟨hT.n0, hT.n1, (o _ (by decide) (by decide) (by decide) (.inl (by omega))).trans hT.cn, hp, by omega, h8, h2, fun i i0 i1 => ?_, fun i i0 i1 => ?_, hT.pr, fun i i0 i1 => ?_, hT.dis, hT.tab.frame hA oT, hT.al⟩,
    h.n0, h.n1, (o _ (by decide) (by decide) (by decide) (.inl (by omega))).trans h.cnt, h.z, fun i hi => ?_, fun i i1 i2 w hw => ?_⟩
  · obtain ⟨u1, u2⟩ := nmr_nat (i := i) (by omega)
    rw [o _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega)]; exact hT.w0 i i0 i1
  · obtain ⟨u1, u2⟩ := nmr_nat (i := i) (by omega)
    rw [o _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega)]; exact hT.w1 i i0 i1
  · exact (hT.at_ i i0 i1).move he hT.e2 fun q q1 q2 => o q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by have := hT.e2; omega) (.inl q2)
  · have := h.n1
    have xi := nmxA_nat (i := i) (by omega)
    have a9 := align8_toNat (nmxA i)
    obtain ⟨u1, u2⟩ := h.rd i hi
    exact ⟨(ld32_congr (by omega) (o _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega))).trans u1, u2⟩
  · have xi := nmxA_nat (i := i) (by omega)
    have a9 := align8_toNat (nmxA i)
    exact h.up i i1 i2 w ((ld32_congr (by omega) (o _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega))).symm.trans hw)
end

theorem RdOk.ofA (hA : DomAll C) {a : W} {n : Nat} (h1 : 2 ^ 31 ≤ a.toNat) (h2 : a.toNat + n ≤ 335007449088) : RdOk C a n := by
  refine ⟨by omega, fun k hk => ?_⟩
  have e := off_nat (p := a) (k := k) (by omega)
  have a8 := align8_toNat (a + nw k)
  exact hA _ (by omega) (by omega) (by omega)

theorem Ats.off {m : W → W} {p : W} {d : Nat} {l : List UInt8} (h : Ats (Bt m p) d l) : Ats (Bt m (p + nw d)) 0 l := fun i hi => by
  have := h i hi
  rw [← this, Nat.zero_add]
  unfold Bt; rw [nw_add]

/-- The names of a table with a gap are names of the table before. -/
theorem NmR.base {N i q : Nat} {ix : Nat → Nat} {c : Cmpt} {r : Frontend.NameRec} (h : NmR (if i < N then N else i) (fun j => if N ≤ j ∧ j < i then 0 else ix j) q c r) (q0 : q ≠ 0) : NmR N ix q c r := by
  have k : ∀ a, a < (if i < N then N else i) → q = (if N ≤ a ∧ a < i then 0 else ix a) → a < N ∧ q = ix a := fun a h1 h2 => by
    by_cases x : N ≤ a ∧ a < i
    · rw [ite_eq_left x] at h2; exact absurd h2 q0
    · rw [ite_eq_right x] at h2; exact ⟨by split at h1 <;> omega, h2⟩
  cases r with
  | num a v => obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2⟩ := k a h1 h2; exact ⟨k1, k2, h3⟩
  | str a y => obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2⟩ := k a h1 h2; exact ⟨k1, k2, h3⟩

/-- A line lies before the end of the text. -/
theorem LnAt.congr {m m' : W → W} {p : W} {l : List UInt8} {r : Frontend.LineRec} {z : Nat} (h : LnAt m p l r) (hz : Bt m p z = 0) (e : ∀ k, k ≤ z → Bt m' p k = Bt m p k) : LnAt m' p l r := by
  have hl : (l ++ [10]).length ≤ z := Nat.not_lt.mp fun x => by
    have a := h.ats z x
    rw [Nat.zero_add, hz] at a
    have b : (l ++ [10])[z] = 0 := UInt8.toNat_inj.mp a.symm
    rcases List.mem_append.mp (List.getElem_mem x) with c | c
    · rw [b] at c; exact h.nz c
    · rw [b] at c; simp at c
  exact ⟨fun i hi => (e _ (by omega)).trans (h.ats i hi), h.rc, h.nl, h.nz⟩

set_option maxHeartbeats 3200000 in
/-- **A name line** is one more name of the stream. -/
theorem name_line_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z + 64 ≤ n) (hp0 : 69793218560 ≤ p.toNat) (hp : p.toNat + n ≤ 86973087744)
    {s : St σ} (hz : Bt s.mem p z = 0) (hc : ClsT C s.mem) (T0 : At (Bt s.mem p) [123, 34, 105, 110, 34, 58] 6) {nn e N : Nat} {K : Nat → Nat × Cmpt} {A ix : Nat → Nat} (hS : NmS C s.mem nn K A e N ix) (hf : DropOk s.ffi relName) (h0 : s.mem 68719483488 = 0) {Q : W → St σ → Prop}
    (hK : ∀ s' l i r q c nn' K' A' e' j, LnAt s.mem p l (.name i r) → NmR N ix q c r → NmNew C s nn K N ix i q c s' nn' K' A' e' j → wp (goLine C (p + nw (l.length + 1))) Q X s') : wp (Nm.l_fe_name C p) Q X s := by
  have N1 := hS.n1
  have hT := hS.tab
  have t0 := hT.e0; have t1 := hT.e1; have t2 := hT.e2; have n1 := hT.n1
  have hpr := hr.lt
  have rowx : ∀ i, i < nn → (nmr i + 8).toNat < 118111600640 ∧ 115964116992 ≤ (nmr i + 8).toNat := fun i hi => by
    obtain ⟨u1, u2⟩ := nmr_nat (i := i) (by omega); omega
  have k1 : (68719483392 : W).toNat = 68719483392 := rfl
  have k2 : (68719483416 : W).toNat = 68719483416 := rfl
  have k3 : (68719483184 : W).toNat = 68719483184 := rfl
  have k4 : (68719483144 : W).toNat = 68719483144 := rfl
  have k5 : (114890375168 : W).toNat = 114890375168 := rfl
  -- the state after the gap
  have gapS : ∀ (s1 : St σ) (i : Nat), s1.ffi = s.ffi → Gap C s.mem s1.mem 68719483144 114890375168 240000000 N i → NmG s s1 nn := fun s1 i f g =>
    ⟨by rw [f]; exact .refl _, fun q hq => g.same q (fun h => hq (.inl (.inr (.inr (.inl (by rw [h]; rfl)))))) (fun h => hq (.inr (by rw [h]; rfl))) (fun h => hq (.inl (.inr (.inr (.inr (.inl (by rw [h]; rfl)))))))
      fun h => hq (.inl (.inr (.inl ⟨by omega, by omega⟩))), fun j hj => by
        have := rowx j hj
        exact g.same _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega)⟩
  have gapB : ∀ {m1 : W → W} {i : Nat}, Gap C s.mem m1 68719483144 114890375168 240000000 N i → ∀ k, k < n → Bt m1 p k = Bt s.mem p k := fun g k hk =>
    Bt_same hp0 hp (fun q q1 q2 => g.txt (by decide) (by decide) q q1 q2) hk
  -- the call of `fe_name_add`
  have fin : ∀ (s1 s2 : St σ) (l : List UInt8) (r : Frontend.NameRec) (i a : Nat) (ya w len : W) (c : Cmpt) (e2 : Nat), s1.ffi = s.ffi → Gap C s.mem s1.mem 68719483144 114890375168 240000000 N i → NmG s1 s2 nn →
      (∀ q : W, 114890375168 ≤ q.toNat → q.toNat < 115964116992 → s2.mem q = s1.mem q) → (NmS C s1.mem nn K A e (if i < N then N else i) (fun j => if N ≤ j ∧ j < i then 0 else ix j) → NmS C s2.mem nn K A e2 (if i < N then N else i) (fun j => if N ≤ j ∧ j < i then 0 else ix j)) →
      LnAt s1.mem p l (.name i r) → a < (s1.mem 68719483144).toNat →
      ld32 C s1.mem (114890375168 + nw a <<< (2 : Nat)) = some ya → SrcC C s2.mem w c → SrcAt e2 w c → len = c.lenW → (∀ N' ix' q, a < N' → q = ix' a → NmR N' ix' q c r) →
      wp (Fd C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101, 95, 97, 100, 100]) [p + nw (l.length + 1), ya, w, len, nw i]) Q X s2 := by
    intro s1 s2 l r i a ya w len c e2 f1 gp hG hG' hS2 hl hai hya h1 h2 hlen hR
    obtain ⟨gS, gf, gl⟩ := hS.gap hA hT.n0 gp
    have hG0 := gapS s1 i f1 gp
    have aN : a < (if i < N then N else i) := by have := gS.n1; rw [gS.cnt, nw64 (by omega)] at hai; exact hai
    obtain ⟨u1, lt⟩ := gS.rd a aN
    obtain rfl := Option.some.inj (hya.symm.trans u1)
    subst hlen
    have hG1 := hG0.trans hG
    have hl' : LnAt s.mem p l (.name i r) := hl.congr (z := z) ((gapB gp z (by omega)).trans hz) fun k hk => (gapB gp k (by omega)).symm
    rw [Fd_name_add hctx]
    refine fe_name_add_wp hA hX (hS2 gS) (hf.same hG1.ffi) ((hG1.same _ ?_).trans h0) lt h1 h2 gl (fun x => ?_) hP fun s' nn' K' A' e' j h =>
      hK s' l i r _ c nn' K' A' e' j hl' ((hR _ _ _ aN rfl).base h.q0) ((h.from hG hG').ungap (by omega) hG0 gp gf)
    · rintro ((h | h | h | h | h) | h)
      · rcases h with h | h | h | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd (ownN h) (by decide)
        · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · have x : i < N := by split at x <;> omega
      show (if N ≤ i ∧ i < i then 0 else ix i) = 0
      rw [ite_eq_right (by omega)]; exact gf x
  have g0 : ∀ s1 s2 : St σ, s2.ffi = s1.ffi → (∀ q, ¬ NmWo q → s2.mem q = s1.mem q) → (∀ i, i < nn → s2.mem (nmr i + 8) = s1.mem (nmr i + 8)) → NmG s1 s2 nn := fun s1 s2 f o o' => ⟨by rw [f]; exact .refl _, fun q hq => o q fun h => hq (.inl h), o'⟩
  have utf : ∀ {B : Nat → Nat} {d k : Nat} {y : String}, Utf B d k y → Ats B d (sby y) ∧ (sby y).length = k := fun {B d k y} ⟨l, h1, h2, h3⟩ => by subst h1; exact ⟨h3, h2⟩
  refine fe_name_wp hctx hA hP hr hn hzn hX hz hc T0 hp0 hp hS.cnt (by omega) (fun s1 i0 f1 g1 hi0 => ?_) fun s1 l i a y ya d k f1 gp hl hi9 hai ha9 hya hu hk hdk => ?_
  · rw [Fd_name_slow hctx]
    obtain ⟨S1, F1, L1⟩ := hS.gap hA hT.n0 g1
    have b1 := gapB g1
    have T1 := T0.congr b1 (by omega)
    have pe : (s1.mem 68719483416).toNat = e := by rw [S1.tab.pf, nw64 (by omega)]
    -- two gaps are one
    have two : ∀ {s2 : St σ} {i : Nat}, Gap C s1.mem s2.mem 68719483144 114890375168 240000000 (if i0 < N then N else i0) i → (∃ Y t e, ConLeche.Json.IntText Y i ∧ At (Bt s2.mem p) (([123, 34, 105, 110, 34, 58] ++ Y) ++ 44 :: t) e) →
        Gap C s.mem s2.mem 68719483144 114890375168 240000000 N i := fun {s2 i} g2 ⟨Y', t, e', I2, H2⟩ => by
      refine g1.comp g2 (by decide) (hi0.imp id fun ⟨Y, d, I1, H1, hd⟩ => num_uniq H1 hd I1 (H2.congr (n := e') (fun k hk => ?_) (Nat.le_refl _)) I2)
      by_cases kn : k < n
      · exact (Bt_same hp0 hp (fun q q1 q2 => g2.txt (by decide) (by decide) q q1 q2) kn).symm
      · exact absurd (H2.le_z (z := z) ((Bt_same hp0 hp (fun q q1 q2 => g2.txt (by decide) (by decide) q q1 q2) (by omega)).trans ((b1 z (by omega)).trans hz))) (by omega)
    refine fe_name_slow_wp hctx hA hP hr hn hzn hp0 hp hX ((b1 z (by omega)).trans hz) T1 S1.cnt (by have := S1.n1; omega) (by rw [pe]; exact t0) (by rw [pe]; exact t2) (by rw [pe]; exact t1)
      (fun s2 s3 l i a v ya f2 g2 hcm hq hl hi9 hai hv hya => ?_) fun s2 s3 l i a y ya k f2 g2 hcm hq hl hi9 hai hya => ?_
    · have gp := two g2 hcm
      refine fin s2 s3 l _ i a ya (nw v) _ (.num v) e (f2.trans f1) gp (g0 s2 s3 hq.ffi (fun q hq' => hq.same q fun h => hq' (.inr (.inr (.inr (.inl (by rw [h]; rfl)))))) fun i hi => hq.same _ (ne_of_toNat (by have := rowx i hi; omega)))
        (fun q q1 q2 => hq.same q (ne_of_toNat (by omega)))
        (fun S2 => S2.move hA (Nat.le_refl _) t1 t2 ((hq.same _ (by decide)).trans S2.tab.pf) fun q q1 _ _ _ => hq.same q q1) hl hai hya ⟨rfl, by omega⟩ trivial rfl fun N' ix' q h h' => ⟨h, h', rfl⟩
    · have gp := two g2 hcm
      have pf2 : s2.mem 68719483416 = nw e := (hS.gap hA hT.n0 gp).1.tab.pf
      have pe2 : (s2.mem 68719483416).toNat = e := by rw [pf2, nw64 (by omega)]
      obtain ⟨u1, u2⟩ := utf hq.utf
      have hcap := hq.cap; have hle := hq.len; have hpf := hq.pf
      have o : ∀ q : W, q ≠ 68719483392 → q ≠ 68719483416 → (q.toNat < 132070244352 ∨ 133143986176 ≤ q.toNat) → (q.toNat < e ∨ 119185342464 ≤ q.toNat) → s3.mem q = s2.mem q := fun q q1 q2 q3 q4 =>
        hq.same q q1 q2 q3 (by rw [pe2]; exact q4)
      rw [pe2] at hcap
      rw [pf2] at u1 hpf ⊢
      have e2 : s3.mem 68719483416 = nw ((e + k + 15) / 8 * 8) := hpf.trans (by
        apply BitVec.eq_of_toNat_eq
        rw [nw64 (by omega)]
        have a := align8_toNat (nw e + nw k + 15)
        have b : (nw e + nw k + 15).toNat = e + k + 15 := by rw [BitVec.toNat_add, BitVec.toNat_add, nw64 (by omega), nw64 (by omega), show (15 : W).toNat = 15 from rfl]; omega
        rw [b] at a; rw [al_eq]; exact a)
      have ne := nw64 (k := e) (by omega)
      refine fin s2 s3 l _ i a ya (nw e) _ (.str (sby y)) ((e + k + 15) / 8 * 8) (f2.trans f1) gp (g0 s2 s3 hq.ffi (fun q hq' => o q ?_ ?_ ?_ ?_) fun i hi => o _ (ne_of_toNat (by have := rowx i hi; omega)) (ne_of_toNat (by have := rowx i hi; omega)) (by have := rowx i hi; omega) (by have := rowx i hi; omega))
        (fun q q1 q2 => o q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega))
        (fun S2 => S2.move hA (by omega) (by omega) (by omega) e2 o) hl hai hya ⟨⟨RdOk.ofA hA (by omega) (by omega), u1⟩, by omega⟩ ⟨by omega, .inl ⟨by omega, by omega, by omega⟩⟩ (by rw [← u2]; rfl) fun N' ix' q h h' => ⟨h, h', rfl⟩
      · exact fun h => hq' (.inr (.inr (.inr (.inl (by rw [h]; rfl)))))
      · exact fun h => hq' (.inl (.inr (.inl (by rw [h]; rfl))))
      · exact Nat.lt_or_ge _ _ |>.imp id fun h => Nat.not_lt.mp fun h' => hq' (.inr (.inr (.inr (.inr ⟨h, h'⟩))))
      · exact Nat.lt_or_ge _ _ |>.imp id fun h => Nat.not_lt.mp fun h' => hq' (.inl (.inr (.inr (.inr ⟨by omega, h'⟩))))
  · obtain ⟨u1, u2⟩ := utf hu
    have ed := off_nat (p := p) (k := d) (by omega)
    exact fin s1 s1 l _ i a ya (p + nw d) _ (.str (sby y)) e f1 gp (g0 s1 s1 rfl (fun q _ => rfl) fun i _ => rfl) (fun q _ _ => rfl) id hl hai hya ⟨⟨RdOk.ofA hA (by omega) (by omega), u1.off⟩, by omega⟩ ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩ (by rw [← u2]; rfl)
      fun N' ix' q h h' => ⟨h, h', rfl⟩

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.name_line_wp
