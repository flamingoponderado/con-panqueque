import ConPanqueque.Lift.Trial.LnForm

/-!
# Trial: the first of the line readers

**`fe_line_wp`**: `fe_line` reads an application line, or passes the line on.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

/-- The text of an application line. -/
abbrev appL (A F I : List UInt8) : List UInt8 := [123, 34, 97, 112, 112, 34, 58, 123, 34, 97, 114, 103, 34, 58] ++ A ++ [44, 34, 102, 110, 34, 58] ++ F ++ [125, 44, 34, 105, 101, 34, 58] ++ I ++ [125]

theorem no10 {A F I : List UInt8} {a f i : Nat} (hA : IntText A a) (hF : IntText F f) (hI : IntText I i) : (10 : UInt8) ∉ appL A F I := by
  intro h
  simp only [appL, List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact absurd h (by decide)
  · exact (int_ok hA _ h).2 rfl
  · exact absurd h (by decide)
  · exact (int_ok hF _ h).2 rfl
  · exact absurd h (by decide)
  · exact (int_ok hI _ h).2 rfl
  · exact absurd h (by decide)

theorem no0 {A F I : List UInt8} {a f i : Nat} (hA : IntText A a) (hF : IntText F f) (hI : IntText I i) : (0 : UInt8) ∉ appL A F I := by
  intro h
  simp only [appL, List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact absurd h (by decide)
  · exact (int_ok hA _ h).1 rfl
  · exact absurd h (by decide)
  · exact (int_ok hF _ h).1 rfl
  · exact absurd h (by decide)
  · exact (int_ok hI _ h).1 rfl
  · exact absurd h (by decide)

theorem ld32_ex {C : Ctx} (hA : DomAll C) (m : W → W) {a : W} (h4 : a.toNat % 4 = 0) (h1 : 2 ^ 30 ≤ a.toNat) (h2 : a.toNat < 335007449088) : ∃ v, ld32 C m a = some v := by
  rw [ld32_eq C m h4, ite_eq_left (hA _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))]
  exact ⟨_, rfl⟩

theorem xi_ad {f : Nat} (h : f < 1000000000) : (108447924224 + nw f <<< (2 : Nat)).toNat = 108447924224 + 4 * f := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (108447924224 : W).toNat = 108447924224 from rfl]; omega

theorem fe_line_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {Q : W → St σ → Prop} {s : St σ}
    (happ : ∀ A F I a f i, IntText A a → IntText F f → IntText I i → a < i → f < i → i < 1000000000 → LnAt s.mem p (appL A F I) (.expr i (.app f a)) → s.mem 68719483136 = nw i →
      ∀ y z, ld32 C s.mem (108447924224 + nw f <<< (2 : Nat)) = some y → ld32 C s.mem (108447924224 + nw a <<< (2 : Nat)) = some z → wp (Nm.l_fe_app C (p + nw (appL A F I ++ [10]).length) y z (nw i)) Q X s.dec)
    (hie : At (Bt s.mem p) [123, 34, 105, 101, 34, 58] 6 → wp (Fd C Nm.prog (nm [102, 101, 95, 105, 101]) [p]) Q X s.dec) (hpi : wp (Fd C Nm.prog (nm [102, 101, 95, 112, 105]) [p]) Q X s.dec)
    (hname : At (Bt s.mem p) [123, 34, 105, 110, 34, 58] 6 → wp (Fd C Nm.prog (nm [102, 101, 95, 110, 97, 109, 101]) [p]) Q X s.dec) (hother : wp (Fd C Nm.prog (nm [102, 101, 95, 111, 116, 104, 101, 114]) [p]) Q X s.dec) :
    wp (Nm.l_fe_line C p) Q X s := by
  have q0 : p = p + nw 0 := (BitVec.add_zero p).symm
  have hB := Bt_lt s.mem p
  dsimp only [Nm.l_fe_line, Nm.s_fe_line]
  refine wp_ev (hr.w q0 8 rfl rfl (by omega)) (wp_ev (hr.w0 q0 (by omega)) (wp_gg (wp_retS (wp_seqS ?_))))
  refine wp_ite (fun c0 => ?_) fun _ => ?_
  · have t0 := lit8 hB (hr.win q0 0 8 rfl rfl (by omega)) c0
    refine wp_ev (hr.w q0 16 rfl rfl (by omega)) (wp_gg (wp_ite (fun _ => wp_popS (bad_call hA hP _)) fun c1 => ?_))
    have e1 := hr.win (m := s.mem) q0 8 16 rfl rfl (by omega)
    have t1 := litk hB e1 6 (by decide) (by decide) (Decidable.not_not.mp c1)
    refine wp_ev (hr.w q0 24 rfl rfl (by omega)) (wp_gg (wp_popS (wp_seqS ?_)))
    have e2 := xor_win hB (join hB e1 (hr.win (m := s.mem) q0 16 24 rfl rfl (by omega)) (k := 6) (by decide) (i := 48) (j := 16) rfl rfl)
    refine digT_wp (d := 14) (bad := PM.popS List.tail ((Nm.l_fe_bad C p).call (fun w => PM.pure (SR.retv w)) PM.throw)) (L := fun v q' => [v, q', wd s.mem p 0 16, _, wd s.mem p 0 24, p &&& 18446744073709551608, 63 ^^^ (p &&& 7) <<< 3, (p &&& 7) <<< 3, p])
      rfl (fun k hk => hr.dom _ (by omega)) e2 (wp_popS (bad_call hA hP _)) fun n1 a N1 => ?_
    show wp _ _ _ _
    nrm
    obtain ⟨⟨A, la, IA, tA⟩, n1a, n1b, av⟩ := N1
    have q1 : p + nw (14 + n1) = p + nw (14 + n1) := rfl
    refine wp_ev (hr.w0 q1 (by omega)) (wp_ev (hr.w q1 8 rfl rfl (by omega)) (wp_gg (wp_popS (wp_seqS ?_))))
    have f1 := hr.win (m := s.mem) q1 0 8 rfl rfl (by omega)
    refine wp_ite (fun _ => wp_popS (bad_call hA hP _)) fun c2 => ?_
    have t2 := litk hB f1 6 (by decide) (by decide) (Decidable.not_not.mp c2)
    refine wp_ev (hr.w q1 16 rfl rfl (by omega)) (wp_gg (wp_pure ?_))
    show wp _ _ _ _
    nrm
    have f2 := xor_win hB (join hB f1 (hr.win (m := s.mem) q1 8 16 rfl rfl (by omega)) (k := 6) (by decide) (i := 48) (j := 16) rfl rfl)
    refine wp_seqS (digT_wp (d := 14 + n1 + 6) (bad := PM.popS List.tail ((Nm.l_fe_bad C p).call (fun w => PM.pure (SR.retv w)) PM.throw)) (L := fun v q' => [v, nw a, q', wd s.mem p 0 16, _, wd s.mem p 0 24, p &&& 18446744073709551608, 63 ^^^ (p &&& 7) <<< 3, (p &&& 7) <<< 3, p])
      (nw_add p _ 6) (fun k hk => hr.dom _ (by omega)) f2 (wp_popS (bad_call hA hP _)) fun n2 f N2 => ?_)
    show wp _ _ _ _
    nrm
    obtain ⟨⟨F, lf, IF, tF⟩, n2a, n2b, fv⟩ := N2
    have q2 : p + nw (14 + n1 + 6 + n2) = p + nw (14 + n1 + 6 + n2) := rfl
    refine wp_ev (hr.w0 q2 (by omega)) (wp_ev (hr.w q2 8 rfl rfl (by omega)) (wp_gg (wp_popS (wp_seqS ?_))))
    have g1 := hr.win (m := s.mem) q2 0 8 rfl rfl (by omega)
    refine wp_ite (fun _ => wp_popS (bad_call hA hP _)) fun c3 => ?_
    have t3 := litk hB g1 7 (by decide) (by decide) (Decidable.not_not.mp c3)
    refine wp_ev (hr.w q2 16 rfl rfl (by omega)) (wp_gg (wp_pure ?_))
    show wp _ _ _ _
    nrm
    have g2 := xor_win hB (join hB g1 (hr.win (m := s.mem) q2 8 16 rfl rfl (by omega)) (k := 7) (by decide) (i := 56) (j := 8) rfl rfl)
    refine wp_seqS (digT_wp (d := 14 + n1 + 6 + n2 + 7) (bad := PM.popS List.tail ((Nm.l_fe_bad C p).call (fun w => PM.pure (SR.retv w)) PM.throw)) (L := fun v q' => [v, nw f, nw a, q', wd s.mem p 0 16, _, wd s.mem p 0 24, p &&& 18446744073709551608, 63 ^^^ (p &&& 7) <<< 3, (p &&& 7) <<< 3, p])
      (nw_add p _ 7) (fun k hk => hr.dom _ (by omega)) g2 (wp_popS (bad_call hA hP _)) fun n3 i N3 => ?_)
    show wp _ _ _ _
    nrm
    obtain ⟨⟨I, li, II, tI⟩, n3a, n3b, iv⟩ := N3
    generalize hd3 : 14 + n1 + 6 + n2 + 7 + n3 = d3
    refine wp_ev (hr.b rfl (by omega)) (wp_ite (fun _ => bad_call hA hP _) fun c4 => ?_)
    have t4 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c4)
    refine wp_ev (hr.b (nw_add p d3 1) (by omega)) (wp_ite (fun _ => bad_call hA hP _) fun c5 => ?_)
    have t5 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c5)
    refine wp_ev (glb hA s.mem 68719483136 (by decide) (by decide) (by decide)) ?_
    refine wp_ite (fun _ => bad_call hA hP _) fun c6 => wp_ite (fun _ => bad_call hA hP _) fun c7 => wp_ite (fun _ => bad_call hA hP _) fun c8 => ?_
    have c6 := (Decidable.not_not.mp c6).symm
    have c7 : a < i := by rw [BitVec.le_def, nw_toNat (by omega), nw_toNat (by omega)] at c7; omega
    have c8 : f < i := by rw [BitVec.le_def, nw_toNat (by omega), nw_toNat (by omega)] at c8; omega
    have ef := xi_ad fv
    have ea := xi_ad av
    obtain ⟨y, hy⟩ := ld32_ex hA s.mem (a := 108447924224 + nw f <<< (2 : Nat)) (by omega) (by omega) (by omega)
    obtain ⟨z, hz⟩ := ld32_ex hA s.mem (a := 108447924224 + nw a <<< (2 : Nat)) (by omega) (by omega) (by omega)
    refine wp_ev hy (wp_ev hz ?_)
    rw [Nd.Fd_app hctx]
    have L1 : Ats (Bt s.mem p) 0 [123, 34, 97, 112, 112, 34, 58, 123, 34, 97, 114, 103, 34, 58] := t0.app' t1 rfl
    have T : Ats (Bt s.mem p) 0 (appL A F I ++ [10]) := by
      refine ((((((L1.app' tA rfl).app' t2 ?_).app' tF ?_).app' t3 ?_).app' tI ?_).app' t4 ?_).app' t5 ?_ <;> simp only [List.length_append, bs_len, List.length_cons, List.length_nil, la, lf, li] <;> omega
    have h := happ A F I a f i IA IF II c7 c8 iv ⟨T, rec_app IA IF II, no10 IA IF II, no0 IA IF II⟩ c6 y z hy hz
    have len : (appL A F I ++ [10]).length = d3 + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil, la, lf, li]; omega
    rw [len] at h
    rw [show p + nw d3 + 2 = p + nw (d3 + 2) from nw_add p d3 2]
    exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)
  · refine wp_pure ?_
    show wp _ _ _ _
    nrm
    refine wp_ite (fun c => wp_call ((hie ((At.nil _).lit (litk hB (hr.win q0 0 8 rfl rfl (by omega)) 6 (by decide) (by decide) c) [123, 34, 105, 101, 34, 58] (by decide) rfl)).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)) fun _ => ?_
    refine wp_ite (fun _ => wp_call (hpi.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)) fun _ => ?_
    refine wp_ite (fun c => wp_call ((hname ((At.nil _).lit (litk hB (hr.win q0 0 8 rfl rfl (by omega)) 6 (by decide) (by decide) c) [123, 34, 105, 110, 34, 58] (by decide) rfl)).imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)) fun _ => ?_
    exact wp_call (hother.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_line_wp
