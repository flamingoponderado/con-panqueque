import ConPanqueque.Lift.Trial.LnBv
import ConPanqueque.Lift.Trial.LnU64

/-!
# Trial: the line readers of the string literals

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

theorem fe_str_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (_hn : 512 ≤ n) {z : Nat} (hzn : z + 64 ≤ n) (hp0 : 69793218560 ≤ p.toNat) (hp : p.toNat + n ≤ 86973087744) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0) {d0 i : Nat} {Yi : List UInt8} (Ii : IntText Yi i) (_vi : i < 1000000000) (hd0 : d0 ≤ 20) (T0 : At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d0)
    (hK : ∀ (s' : St σ) (l : List UInt8) (y : String), LnAt s.mem p l (.expr i (.strVal y)) → StrS C s s' 132070244352 (y.toList.map Char.toNat) →
      wp (Nm.l_blob_mk C 0 132070244352 (nw y.toList.length)) (fun b s2 => wp (Nm.l_fe_misc C (p + nw (l.length + 1)) (nw i) 10 b 0 0) Q X s2.dec) X s') :
    wp (Nm.l_fe_str C p (p + nw d0) (nw i)) Q X s := by
  have hB := Bt_lt s.mem p
  have hq0 : p + nw d0 = p + nw d0 := rfl
  dsimp only [Nm.l_fe_str, Nm.s_fe_str]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (d0 + 8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := d0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [44, 34, 115, 116, 114, 86, 97, 108] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (d0 + 11) := T1.lit (litk hB (hr.win (m := s.mem) (d := d0) hq0 8 16 rfl rfl (by omega)) 3 (by decide) (by decide) (Decidable.not_not.mp c2)) [34, 58, 34] (by decide) (by omega)
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq3 := adq hq0 11 11 rfl
  opn
  have bz1 := T2.le_z hz
  rw [hq3]
  refine wp_call ((fe_jstr_wp (s := s.dec) hA hP hX hr hzn hp hz (d := d0 + 11) (by omega) (out := 132070244352) (by decide) (by decide) (by decide)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w1 ⟨m1, k1, f1⟩ hj
  replace hj : JsP C p (d0 + 11) 132070244352 s w1 ⟨m1, k1, f1⟩ := hj.dec
  obtain ⟨j1, Y1, y1, rfl, S1, a1, b1, o1, q1, eq1, J1⟩ := hj.out (by decide) (by decide)
  dsimp only at eq1
  have eB1 : ∀ k, k < n → Bt m1 p k = Bt s.mem p k := fun k hk => Bt_same hp0 hp (fun q h1 h2 => J1.same q (fun c => by rw [c] at h1; exact absurd h1 (by decide)) (.inl (Nat.lt_of_lt_of_le h2 (by decide)))) hk
  have U1 := T2.bytes b1 o1 rfl a1
  have V1 := U1.bytes (Ats.one (c := 34) q1) (by decide) rfl rfl
  have hB1 := Bt_lt m1 p
  have hz1 : Bt m1 p z = 0 := (eB1 z (by omega)).trans hz
  have bw1 := V1.le_z hz
  refine wp_ev (glb hA _ 68719483392 (by decide) (by decide) (by decide)) ?_
  rw [show (⟨m1, k1, f1⟩ : St σ).mem 68719483392 = _ from eq1]
  have hq0 : p + nw (d0 + 11 + j1 + 1) = p + nw (d0 + 11 + j1 + 1) := rfl
  refine wp_ev (hr.b (m := m1) hq0 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c40 => ?_)
  have t40 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c40)
  refine wp_ev (hr.b (m := m1) (adq hq0 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c41 => ?_)
  have t41 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c41)
  have V2 := V1.bytes (l' := [125]) (Ats.one ((eB1 _ (by omega)).symm.trans (t40 0 (by decide)))) (by decide) rfl rfl
  have ln : LnAt s.mem p _ _ := V2.line (.one ((eB1 _ (by omega)).symm.trans (t41 0 (by decide)))) rfl (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using rec_str S1 Ii)
  have h := hK (St.dec ⟨m1, k1, f1⟩) _ y1 ln ⟨J1.ffi, J1.same, J1.len, J1.args⟩
  rw [V2.len] at h
  opn
  refine wp_call (h.imp (fun b s2 h => ?_) fun _ _ _ x => wp_throw x)
  opn
  rw [Fd_misc hctx, show p + nw (d0 + 11 + j1 + 1) + 2 = p + nw (d0 + 11 + j1 + 1 + 1 + 1) from nw_add p _ 2]
  exact wp_call (h.imp (fun _ _ h => wp_pure h) fun _ _ _ x => wp_throw x)

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_str_wp
