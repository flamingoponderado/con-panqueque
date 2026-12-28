import ConPanqueque.Lift.Trial.NmLine
import ConPanqueque.Lift.Trial.LnNm
import ConPanqueque.Lift.Trial.LnSlow

/-!
# Trial: the name lines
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

set_option maxHeartbeats 1600000 in
/-- **A name line** is one more name of the stream. -/
theorem name_line_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z + 64 ≤ n) (hp0 : 69793218560 ≤ p.toNat) (hp : p.toNat + n ≤ 86973087744)
    {s : St σ} (hz : Bt s.mem p z = 0) (hc : ClsT C s.mem) (T0 : At (Bt s.mem p) [123, 34, 105, 110, 34, 58] 6) {nn e N : Nat} {K : Nat → Nat × Cmpt} {A ix : Nat → Nat} (hS : NmS C s.mem nn K A e N ix) (hf : DropOk s.ffi relName) (h0 : s.mem 68719483488 = 0) {Q : W → St σ → Prop}
    (hK : ∀ s' l r q c nn' K' A' e' ix', LnAt s.mem p l (.name N r) → NmR N ix q c r → NmNew C s nn K N ix q c s' nn' K' A' e' ix' → wp (goLine C (p + nw (l.length + 1))) Q X s') : wp (Nm.l_fe_name C p) Q X s := by
  have N1 := hS.n1
  have hT := hS.tab
  have t0 := hT.e0; have t1 := hT.e1; have t2 := hT.e2
  have hpr := hr.lt
  have iN : ∀ {i a : Nat}, s.mem 68719483144 = nw i → i < 2 ^ 64 → i = N := fun h h' => nw_inj' h' (by omega) (h.symm.trans hS.cnt)
  have iN' : ∀ {i a : Nat}, s.mem 68719483144 = nw i → i < 2 ^ 64 → a < i → a < N := fun {i a} h h' h2 => by have := iN (a := 0) h h'; omega
  have rda : ∀ {a : Nat} {ya : W}, a < N → ld32 C s.mem (114890375168 + nw a <<< (2 : Nat)) = some ya → ya = nw (ix a) ∧ ix a < nn := fun ha h => by
    obtain ⟨u1, u2⟩ := hS.rd _ ha
    exact ⟨Option.some.inj (h.symm.trans u1), u2⟩
  have pe : (s.mem 68719483416).toNat = e := by rw [hT.pf, nw64 (by omega)]
  have g0 : ∀ s' : St σ, s'.ffi = s.ffi → (∀ q, ¬ NmW q → s'.mem q = s.mem q) → (∀ i, i < nn → s'.mem (nmr i + 8) = s.mem (nmr i + 8)) → NmG s s' nn := fun s' f o o' => ⟨by rw [f]; exact .refl _, o, o'⟩
  have rowx : ∀ i, i < nn → (nmr i + 8).toNat < 118111600640 ∧ 115964116992 ≤ (nmr i + 8).toNat := fun i hi => by
    have := hT.n1
    obtain ⟨u1, u2⟩ := nmr_nat (i := i) (by omega); omega
  -- the call of `fe_name_add`
  have fin : ∀ (s2 : St σ) (l : List UInt8) (r : Frontend.NameRec) (i a : Nat) (ya w len : W) (c : Cmpt) (e2 : Nat), NmG s s2 nn → (∀ q : W, 114890375168 ≤ q.toNat → q.toNat < 115964116992 → s2.mem q = s.mem q) → NmS C s2.mem nn K A e2 N ix → LnAt s.mem p l (.name i r) → s.mem 68719483144 = nw i → i < 2 ^ 64 → a < i →
      ld32 C s.mem (114890375168 + nw a <<< (2 : Nat)) = some ya → SrcC C s2.mem w c → SrcAt e2 w c → len = c.lenW → (NmR N ix (ix a) c r ↔ a < N) →
      wp (Fd C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101, 95, 97, 100, 100]) [p + nw (l.length + 1), ya, w, len, nw i]) Q X s2 := by
    intro s2 l r i a ya w len c e2 hG hG' hS2 hl hi hi' hai hya h1 h2 hlen hR
    have hiN : i = N := nw_inj' hi' (by omega) (hi.symm.trans hS.cnt)
    subst hiN
    obtain ⟨rfl, lt⟩ := rda hai hya
    subst hlen
    rw [Fd_name_add hctx]
    refine fe_name_add_wp hA hX hS2 (hf.same hG.ffi) ((hG.same _ ?_).trans h0) lt h1 h2 fun s' nn' K' A' e' ix' h => hK s' l r (ix a) c nn' K' A' e' ix' hl (hR.2 hai) (h.from hG hG')
    rintro (h | h | h | h | h)
    · rcases h with h | h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd (ownN h) (by decide)
      · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have k1 : (68719483392 : W).toNat = 68719483392 := rfl
  have k2 : (68719483416 : W).toNat = 68719483416 := rfl
  have utf : ∀ {B : Nat → Nat} {d k : Nat} {y : String}, Utf B d k y → Ats B d (sby y) ∧ (sby y).length = k := fun {B d k y} ⟨l, h1, h2, h3⟩ => by subst h1; exact ⟨h3, h2⟩
  refine fe_name_wp hctx hA hP hr hn hzn hX hz hc T0 (fun s1 m1 f1 => ?_) fun s1 l i a y ya d k m1 f1 hl hi hi9 hai hya hu hk hdk => ?_
  · rw [Fd_name_slow hctx]
    refine fe_name_slow_wp hctx hA hP hr hn hzn hp0 hp hX (by rw [m1]; exact hz) (by rw [m1]; exact T0) (by rw [m1, hS.cnt, nw64 (by omega)]; exact N1) (by rw [m1, pe]; exact t0) (by rw [m1, pe]; exact t2) (by rw [m1, pe]; exact t1)
      (fun s2 l i a v ya hq hl hi hi9 hai hv hya => ?_) fun s2 l i a y ya k hq hl hi hi9 hai hya => ?_
    · rw [m1] at hl hi hya
      have o : ∀ q, q ≠ 68719483392 → s2.mem q = s.mem q := fun q h => (hq.same q h).trans (by rw [m1])
      have hi' : i < 2 ^ 64 := by omega
      refine fin s2 l _ i a ya (nw v) _ (.num v) e (g0 s2 (hq.ffi.trans f1) (fun q hq' => o q fun h => hq' (.inr (.inr (.inr (.inl (by rw [h]; rfl)))))) fun i hi => o _ (ne_of_toNat (by have := rowx i hi; omega)))
        (fun q q1 q2 => o q (ne_of_toNat (by omega)))
        (hS.move hA (Nat.le_refl _) t1 t2 ((o _ (by decide)).trans hT.pf) fun q q1 _ _ _ => o q q1) hl hi hi' hai hya ⟨rfl, by omega⟩ trivial rfl ⟨fun h => h.1, fun h => ⟨h, rfl, rfl⟩⟩
    · rw [m1] at hl hi hya
      have hi' : i < 2 ^ 64 := by omega
      obtain ⟨u1, u2⟩ := utf hq.utf
      have hcap := hq.cap; have hle := hq.len; have hpf := hq.pf
      have o : ∀ q : W, q ≠ 68719483392 → q ≠ 68719483416 → (q.toNat < 132070244352 ∨ 133143986176 ≤ q.toNat) → (q.toNat < e ∨ 119185342464 ≤ q.toNat) → s2.mem q = s.mem q := fun q q1 q2 q3 q4 =>
        (hq.same q q1 q2 q3 (by rw [m1, pe]; exact q4)).trans (by rw [m1])
      rw [m1] at u1 hcap hpf ⊢
      rw [pe] at hcap
      rw [hT.pf] at u1 hpf ⊢
      have e2 : s2.mem 68719483416 = nw ((e + k + 15) / 8 * 8) := hpf.trans (by
        apply BitVec.eq_of_toNat_eq
        rw [nw64 (by omega)]
        have a := align8_toNat (nw e + nw k + 15)
        have b : (nw e + nw k + 15).toNat = e + k + 15 := by rw [BitVec.toNat_add, BitVec.toNat_add, nw64 (by omega), nw64 (by omega), show (15 : W).toNat = 15 from rfl]; omega
        rw [b] at a; rw [al_eq]; exact a)
      have ne := nw64 (k := e) (by omega)
      refine fin s2 l _ i a ya (nw e) _ (.str (sby y)) ((e + k + 15) / 8 * 8) (g0 s2 (hq.ffi.trans f1) (fun q hq' => o q ?_ ?_ ?_ ?_) fun i hi => o _ (ne_of_toNat (by have := rowx i hi; omega)) (ne_of_toNat (by have := rowx i hi; omega)) (by have := rowx i hi; omega) (by have := rowx i hi; omega))
        (fun q q1 q2 => o q (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega) (by omega))
        (hS.move hA (by omega) (by omega) (by omega) e2 o) hl hi hi' hai hya ⟨⟨RdOk.ofA hA (by omega) (by omega), u1⟩, by omega⟩ ⟨by omega, .inl ⟨by omega, by omega, by omega⟩⟩ (by rw [← u2]; rfl) ⟨fun h => h.1, fun h => ⟨h, rfl, rfl⟩⟩
      · exact fun h => hq' (.inr (.inr (.inr (.inl (by rw [h]; rfl)))))
      · exact fun h => hq' (.inl (.inr (.inl (by rw [h]; rfl))))
      · exact Nat.lt_or_ge _ _ |>.imp id fun h => Nat.not_lt.mp fun h' => hq' (.inr (.inr (.inr (.inr ⟨h, h'⟩))))
      · exact Nat.lt_or_ge _ _ |>.imp id fun h => Nat.not_lt.mp fun h' => hq' (.inl (.inr (.inr (.inr ⟨by omega, h'⟩))))
  · obtain ⟨u1, u2⟩ := utf hu
    have ed := off_nat (p := p) (k := d) (by omega)
    refine fin s1 l _ i a ya (p + nw d) _ (.str (sby y)) e (g0 s1 f1 (fun q _ => by rw [m1]) fun i _ => by rw [m1]) (fun q _ _ => by rw [m1]) (by rw [m1]; exact hS) hl hi (by omega) hai hya ⟨⟨RdOk.ofA hA (by omega) (by omega), ?_⟩, by omega⟩ ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩ (by rw [← u2]; rfl) ⟨fun h => h.1, fun h => ⟨h, rfl, rfl⟩⟩
    rw [m1]; exact u1.off

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.name_line_wp
