import ConPanqueque.Lift.Checker.LnBv
import ConPanqueque.Lift.Checker.LnCls
import ConPanqueque.Lift.Checker.LnGap

/-!
# the line readers of the names

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

theorem fe_name_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z + 64 ≤ n) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0) (hc : ClsT C s.mem) (T0 : At (Bt s.mem p) [123, 34, 105, 110, 34, 58] 6)
    (hp0 : 69793218560 ≤ p.toNat) (hp : p.toNat + n ≤ 86973087744) {N : Nat} (hN : s.mem 68719483144 = nw N) (N28 : N ≤ 268435456)
    (hslow : ∀ (s' : St σ) (i : Nat), s'.ffi = s.ffi → Gap C s.mem s'.mem 68719483144 114890375168 240000000 N i → (i = N ∨ ∃ Y d, IntText Y i ∧ At (Bt s'.mem p) ([123, 34, 105, 110, 34, 58] ++ Y) d ∧ 9 < dg (Bt s'.mem p) d) →
      wp (Fd C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101, 95, 115, 108, 111, 119]) [p]) Q X s')
    (hadd : ∀ (s' : St σ) (l : List UInt8) (i a : Nat) (y : String) (ya : W) (d k : Nat), s'.ffi = s.ffi → Gap C s.mem s'.mem 68719483144 114890375168 240000000 N i → LnAt s'.mem p l (.name i (.str a y)) → i < 1000000000 → a < (s'.mem 68719483144).toNat → a < 1000000000 →
      ld32 C s'.mem (114890375168 + nw a <<< (2 : Nat)) = some ya → Utf (Bt s'.mem p) d k y → k < 1073741824 → d + k ≤ z → wp (Fd C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101, 95, 97, 100, 100]) [p + nw (l.length + 1), ya, p + nw d, nw k, nw i]) Q X s') :
    wp (Nm.l_fe_name C p) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p + 6 = p + nw 6 := rfl
  dsimp only [Nm.l_fe_name, Nm.s_fe_name]
  lds hq0
  opn
  digs
  refine digT_end (d := 6) hq0 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := s.mem) (d := 6) hq0 0 8 rfl rfl (by omega))) (by opn; exact wp_call ((hslow s.dec N rfl (.refl hN) (.inl rfl)).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)) fun n1 i N1 e1 => ?_
  show wp _ _ _ _
  nrm
  have b1 := N1.n9; have vi := N1.lt
  obtain ⟨Yi, Ii, T1⟩ := T0.num N1 (by omega)
  obtain ⟨d1, hd1⟩ : ∃ x, x = 6 + n1 := ⟨_, rfl⟩
  rw [← hd1] at T1 e1 ⊢
  have hq1 : p + nw d1 = p + nw d1 := rfl
  refine wp_ev (glb hA s.mem 68719483144 (by decide) (by decide) (by decide)) ?_
  refine wp_seqI (fun vs s1 => vs = [nw i, p + nw d1, p] ∧ s1.ffi = s.ffi ∧ Gap C s.mem s1.mem 68719483144 114890375168 240000000 N i) ?_ ?_
  · refine wp_ite (fun _ => ?_) fun ce => ?_
    · refine wp_call ((fe_newix_wp hA hP hX p (.inl rfl) (T := 114890375168) (lim := 240000000) (by decide) (by decide) hN N28 (n := i) (by omega) (s := s.dec) (Q := fun _ s1 => s1.ffi = s.ffi ∧ Gap C s.mem s1.mem 68719483144 114890375168 240000000 N i) fun s1 e g => ⟨e, g⟩).imp (fun _ _ h => wp_pure ⟨rfl, h⟩) fun _ _ _ x => wp_throw x)
    · obtain rfl : i = N := by
        have := Decidable.not_not.mp ce
        rw [hN] at this; exact nw_inj' (by omega) (by omega) this
      exact wp_pure ⟨rfl, rfl, .refl hN⟩
  rintro _ s1 ⟨rfl, f1, gp⟩
  have eB : ∀ k, k < n → Bt s1.mem p k = Bt s.mem p k := fun k hk => Bt_same hp0 hp (fun q q1 q2 => gp.txt (by decide) (by decide) q q1 q2) hk
  have T1 := T1.congr eB (by omega)
  have hB := Bt_lt s1.mem p
  replace e1 : 9 < dg (Bt s1.mem p) d1 := by unfold dg at e1 ⊢; rw [eB d1 (by omega)]; exact e1
  replace hz : Bt s1.mem p z = 0 := (eB z (by omega)).trans hz
  replace hc : ClsT C s1.mem := clsT_congr hc fun q q1 q2 => gp.same q (ne_of_toNat (by rw [show (68719483144 : W).toNat = 68719483144 from rfl]; omega)) (ne_of_toNat (by rw [show (68719483184 : W).toNat = 68719483184 from rfl]; omega)) (ne_of_toNat (by rw [show (68719483392 : W).toNat = 68719483392 from rfl]; omega))
    (by rw [show (114890375168 : W).toNat = 114890375168 from rfl]; omega)
  have c28 : (s1.mem 68719483144).toNat < 2 ^ 32 := by
    have := gp.bd
    rw [gp.cnt, nw64 (by split <;> omega)]; split <;> omega
  replace hslow := fun (s' : St σ) (m : s'.mem = s1.mem) (f : s'.ffi = s1.ffi) => hslow s' i (f.trans f1) (by rw [m]; exact gp) (.inr ⟨Yi, d1, Ii, by rw [m]; exact T1, by rw [m]; exact e1⟩)
  replace hadd := fun (s' : St σ) l a y ya d k (m : s'.mem = s1.mem) (f : s'.ffi = s1.ffi) => hadd s' l i a y ya d k (f.trans f1) (by rw [m]; exact gp)
  clear gp f1 eB T0 hN
  rename St σ => s
  nrm
  lds hq1
  opn
  refine wp_ite (fun c1 => ?_) fun _ => ?_
  · have T1 : At (Bt s.mem p) _ (d1 + 8) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := d1) hq1 0 8 rfl rfl (by omega)) c1) [44, 34, 115, 116, 114, 34, 58, 123] (by decide) (by omega)
    have hq31 := adq hq1 8 8 rfl
    lds hq31
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c32 => ?_
    have T32 : At (Bt s.mem p) _ (d1 + 14) := T1.lit (litk hB (hr.win (m := s.mem) (d := d1 + 8) hq31 0 8 rfl rfl (by omega)) 6 (by decide) (by decide) (Decidable.not_not.mp c32)) [34, 112, 114, 101, 34, 58] (by decide) (by omega)
    lds hq31
    refine wp_pure ?_
    show wp _ _ _ _
    nrm
    have hq33 := adq hq31 6 6 rfl
    opn
    digs
    refine digT_wp (d := d1 + 14) hq33 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := d1 + 8) hq31 0 8 rfl rfl (by omega)) (hr.win (m := s.mem) (d := d1 + 8) hq31 8 16 rfl rfl (by omega)) (k := 6) (by decide) (i := 48) (j := 16) rfl rfl)) (by opn; exact bad_call hA hP _) fun n34 a N34 => ?_
    show wp _ _ _ _
    nrm
    have b34 := N34.n9; have va := N34.lt
    obtain ⟨Ya, Ia, T34⟩ := T32.num N34 (by omega)
    obtain ⟨d34, hd34⟩ : ∃ x, x = d1 + 14 + n34 := ⟨_, rfl⟩
    rw [← hd34] at T34 ⊢
    have hq34 : p + nw d34 = p + nw d34 := rfl
    lds hq34
    opn
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c35 => ?_
    have T35 : At (Bt s.mem p) _ (d34 + 8) := T34.lit (lit8 hB (hr.win (m := s.mem) (d := d34) hq34 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c35)) [44, 34, 115, 116, 114, 34, 58, 34] (by decide) (by omega)
    have hq36 := adq hq34 8 8 rfl
    refine wp_ev (glb hA s.mem 68719483144 (by decide) (by decide) (by decide)) ?_
    refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c37 => ?_
    have la : a < (s.mem 68719483144).toNat := by rw [BitVec.le_def, nw_toNat (n := a) (by omega)] at c37; omega
    opn
    have bz := T35.le_z hz
    refine cls_wp hr hc hz (by omega) (d := d34 + 8) (by omega) hq36 _ _ _ [p] fun s1 k m1 f1 hk bk => ?_
    obtain ⟨_, clk, _⟩ := s1
    dsimp only at m1 f1
    subst m1 f1
    show wp _ _ _ _
    nrm
    have hq0 : p + nw (d34 + 8 + k) = p + nw (d34 + 8 + k) := rfl
    lds hq0
    rw [hq36, nw_sub]
    refine wp_ite (fun _ => ?_) fun c50 => ?_
    · exact wp_call ((hslow (St.dec ⟨s.mem, clk, s.ffi⟩) rfl rfl).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
    obtain ⟨Y, y, a1, a2, a3, a4, a5⟩ := plain_txt hk
    have t50 := litk hB (hr.win (m := s.mem) (d := d34 + 8 + k) hq0 0 8 rfl rfl (by omega)) 4 (by decide) (by decide) (Decidable.not_not.mp c50)
    rw [Nat.add_zero, show bs 4 (175996194 : W).toNat = [34, 125, 125] ++ [10] by decide] at t50
    obtain ⟨t51, t52⟩ := t50.split
    have T51 := (T35.bytes a3 a4 rfl a2).bytes t51 (by decide) rfl rfl
    have rl := hr.lt
    refine wp_ite (fun _ => wp_throw (hX _)) fun c51 => ?_
    have k30 : k < 1073741824 := Nat.not_le.mp fun h => c51 (by rw [BitVec.le_def, nw64 (by omega)]; exact h)
    obtain ⟨ya, ha⟩ := tab_ex hA s.mem 114890375168 (by decide) va
    refine wp_ev ha ?_
    have ln : LnAt s.mem p _ _ := T51.line t52 rfl (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_nstr Ia a1 Ii)
    have h := hadd (St.dec ⟨s.mem, clk, s.ffi⟩) _ a y _ (d34 + 8) k rfl rfl ln vi la va ha a5 k30 bk
    rw [T51.len] at h
    rw [show p + nw (d34 + 8 + k) + 4 = p + nw (d34 + 8 + k + [34, 125, 125].length + 1) from nw_add p _ 4]
    exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  · refine wp_pure ?_
    show wp _ _ _ _
    nrm
    exact wp_call ((hslow s.dec rfl rfl).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_name_wp
