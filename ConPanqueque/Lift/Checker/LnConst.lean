import ConPanqueque.Lift.Checker.LnBv
import ConPanqueque.Lift.Checker.NdPun

/-!
# the line readers of the constants

GENERATED steps (the forms of the templates).
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Front
open ConLeche.Json

variable {σ : Type}

/-! ### Memory outside the text -/

/-- The argument area. -/
def ArgR (q : W) : Prop := 136368357376 ≤ q.toNat ∧ q.toNat < 136372551680

theorem Bt_congr {m m' : W → W} {p : W} {n : Nat} (hp : p.toNat + n ≤ 86973087744) (h : ∀ q : W, q.toNat < 86973087744 → m' q = m q) {k : Nat} (hk : k < n) : Bt m' p k = Bt m p k := by
  have e := off_nat (p := p) (k := k) (by omega)
  have a := align8_toNat (p + nw k)
  unfold Bt byt; rw [h _ (by omega)]

theorem Ats.congr {B B' : Nat → Nat} {l : List UInt8} (h : Ats B 0 l) {n : Nat} (hB : ∀ k, k < n → B' k = B k) (hl : l.length ≤ n) : Ats B' 0 l := fun i hi => by rw [hB _ (by omega)]; exact h i hi

theorem At.congr {B B' : Nat → Nat} {l : List UInt8} {d : Nat} (h : At B l d) {n : Nat} (hB : ∀ k, k < n → B' k = B k) (hd : d ≤ n) : At B' l d := ⟨h.ats.congr hB (by rw [h.len]; exact hd), h.len, h.ok⟩

/-! ### The list of the levels -/

/-- The text before the next number. -/
def preU : List (List UInt8) → List UInt8
  | [] => []
  | A :: U => csv (A :: U) ++ [44]

theorem csv_snoc (A : List UInt8) : ∀ U, csv (U ++ [A]) = preU U ++ A
  | [] => rfl
  | [B] => by simp [csv, preU]
  | B :: D :: U => by
    have h := csv_snoc A (D :: U)
    show B ++ 44 :: csv (D :: U ++ [A]) = _
    rw [h]; simp [preU, csv]

theorem preU_snoc (A : List UInt8) (U : List (List UInt8)) : preU (U ++ [A]) = csv (U ++ [A]) ++ [44] := by cases U <;> rfl

theorem ints_snoc {A : List UInt8} {a : Nat} (hA : IntText A a) : ∀ {U : List (List UInt8)} {us : List Nat}, Ints U us → Ints (U ++ [A]) (us ++ [a])
  | _, _, .nil => .cons hA .nil
  | _, _, .cons h h' => .cons h (ints_snoc hA h')

/-- The ids of the levels `us`, as the table holds them. -/
inductive LvV (C : Ctx) (m : W → W) : List Nat → List W → Prop
  | nil : LvV C m [] []
  | cons {u : Nat} {v : W} {us : List Nat} {vs : List W} : ld32 C m (112742891520 + nw u <<< (2 : Nat)) = some v → (v = 0 → u = 0) → LvV C m us vs → LvV C m (u :: us) (v :: vs)

theorem LvV.len {C : Ctx} {m : W → W} : ∀ {us : List Nat} {vs : List W}, LvV C m us vs → vs.length = us.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ h => congrArg (· + 1) h.len

theorem LvV.snoc {C : Ctx} {m : W → W} {u : Nat} {v : W} (h : ld32 C m (112742891520 + nw u <<< (2 : Nat)) = some v) (h0 : v = 0 → u = 0) : ∀ {us : List Nat} {vs : List W}, LvV C m us vs → LvV C m (us ++ [u]) (vs ++ [v])
  | _, _, .nil => .cons h h0 .nil
  | _, _, .cons h1 h2 h3 => .cons h1 h2 (LvV.snoc h h0 h3)

theorem ld32_lt {C : Ctx} {m : W → W} {a v : W} (h4 : a.toNat % 4 = 0) (h : ld32 C m a = some v) : v.toNat < 2 ^ 32 := by
  have l : ∀ x : W, (lo32 x).toNat < 2 ^ 32 := fun x => by unfold lo32; rw [BitVec.toNat_ofNat]; omega
  have l' : ∀ x : W, (hi32 x).toNat < 2 ^ 32 := fun x => by unfold hi32; rw [BitVec.toNat_ofNat]; have := x.isLt; omega
  rw [ld32_eq C m h4] at h
  split at h
  · split at h <;> rw [← Option.some.inj h]
    · exact l _
    · exact l' _
  · cases h

/-- **What has been read of a constant's line**: `y` the id of its name, `us` its levels, `vs` their ids in the argument area. -/
structure CstL (C : Ctx) (p : W) (s s' : St σ) (l : List UInt8) (i m : Nat) (y : W) (us : List Nat) (vs : List W) : Prop where
  ffi : s'.ffi = s.ffi
  out : ∀ q, ¬ ArgR q → s'.mem q = s.mem q
  ln : LnAt s.mem p l (.expr i (.const m us))
  hie : Fre C s.mem i
  vi : i < 1000000000
  hm : m < (s.mem 68719483144).toNat
  hy : ld32 C s.mem (114890375168 + nw m <<< (2 : Nat)) = some y
  y0 : y ≠ 0
  vm : m < 1000000000
  hus : ∀ u ∈ us, u < (s.mem 68719483152).toNat ∧ u < 1000000000
  len : us.length < 1048576
  args : ArgsAt C s'.mem 136368357376 vs
  lv : LvV C s.mem us vs

/-- The state between two numbers of the list: the text `t`, up to `d`. -/
structure CstI (C : Ctx) (p : W) (s s' : St σ) (U : List (List UInt8)) (us : List Nat) (vs : List W) (u0 : W) (t : List UInt8) (d : Nat) : Prop where
  ffi : s'.ffi = s.ffi
  out : ∀ q, ¬ ArgR q → s'.mem q = s.mem q
  hus : ∀ u ∈ us, u < (s.mem 68719483152).toNat ∧ u < 1000000000
  len : us.length < 1048576
  args : ArgsAt C s'.mem 136368357376 vs
  lv : LvV C s.mem us vs
  ints : Ints U us
  one : ∀ u, us = [u] → u0 = nw u
  at_ : At (Bt s.mem p) t d

/-- The call that makes the node, `w` the list of its levels. -/
def CstF (C : Ctx) (Q : W → St σ → Prop) (X : MlS → W → St σ → Prop) (p : W) (l : List UInt8) (i : Nat) (y w : W) (s' : St σ) : Prop :=
  wp (Nm.l_fe_misc C (p + nw (l.length + 1)) (nw i) 3 y w 0) Q X s'.dec

theorem fe_const_wp {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {X : MlS → W → St σ → Prop} (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) (hn : 512 ≤ n) {z : Nat} (hzn : z + 64 ≤ n) (hp : p.toNat + n ≤ 86973087744) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {Q : W → St σ → Prop} {s : St σ} (hz : Bt s.mem p z = 0)
    (hK0 : ∀ s' l i m y, CstL C p s s' l i m y [] [] → CstF C Q X p l i y 0 s')
    (hK1 : ∀ s' l i m y u v x, CstL C p s s' l i m y [u] [v] → ld32 C s'.mem (113816633344 + nw u <<< (2 : Nat)) = some x → (x ≠ 0 → CstF C Q X p l i y (x - 1) s') ∧
      (x = 0 → wp (Nm.l_ll_mk C 136368357376 1 0) (fun w s2 => ∃ m', st32 C s2.mem (113816633344 + nw u <<< (2 : Nat)) (w + 1) = some m' ∧ CstF C Q X p l i y w { s2 with mem := m' }) X s'.dec))
    (hK2 : ∀ s' l i m y us vs, CstL C p s s' l i m y us vs → 2 ≤ us.length → wp (Nm.l_ll_mk C 136368357376 (nw us.length) 0) (fun w s2 => CstF C Q X p l i y w s2) X s'.dec) :
    wp (Nm.l_fe_const C p) Q X s := by
  have T0 := At.nil (Bt s.mem p)
  have hB := Bt_lt s.mem p
  have hq0 : p = p + nw 0 := (BitVec.add_zero p).symm
  dsimp only [Nm.l_fe_const, Nm.s_fe_const]
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c1 => ?_
  have T1 : At (Bt s.mem p) _ (8) := T0.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c1)) [123, 34, 99, 111, 110, 115, 116, 34] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c2 => ?_
  have T2 : At (Bt s.mem p) _ (16) := T1.lit (lit8 hB (hr.win (m := s.mem) (d := 0) hq0 8 16 rfl rfl (by omega)) (Decidable.not_not.mp c2)) [58, 123, 34, 110, 97, 109, 101, 34] (by decide) (by omega)
  lds hq0
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c3 => ?_
  have T3 : At (Bt s.mem p) _ (17) := T2.lit (litk hB (hr.win (m := s.mem) (d := 0) hq0 16 24 rfl rfl (by omega)) 1 (by decide) (by decide) (Decidable.not_not.mp c3)) [58] (by decide) (by omega)
  lds hq0
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq4 := adq hq0 17 17 rfl
  opn
  digs
  refine digT_wp (d := 17) hq4 (fun k hk => hr.dom _ (by omega)) (xor_win hB (join hB (hr.win (m := s.mem) (d := 0) hq0 16 24 rfl rfl (by omega)) (hr.win (m := s.mem) (d := 0) hq0 24 32 rfl rfl (by omega)) (k := 1) (by decide) (i := 8) (j := 56) rfl rfl)) (by opn; exact bad_call hA hP _) fun n5 m N5 => ?_
  show wp _ _ _ _
  nrm
  have b5 := N5.n9; have vm := N5.lt
  obtain ⟨Ym, Im, T5⟩ := T3.num N5 (by omega)
  obtain ⟨d5, hd5⟩ : ∃ x, x = 17 + n5 := ⟨_, rfl⟩
  rw [← hd5] at T5 ⊢
  have hq5 : p + nw d5 = p + nw d5 := rfl
  have bz5 := T5.le_z hz
  lds hq5
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c6 => ?_
  have T6 : At (Bt s.mem p) _ (d5 + 7) := T5.lit (litk hB (hr.win (m := s.mem) (d := d5) hq5 0 8 rfl rfl (by omega)) 7 (by decide) (by decide) (Decidable.not_not.mp c6)) [44, 34, 117, 115, 34, 58, 91] (by decide) (by omega)
  have hq7 := adq hq5 7 7 rfl
  refine wp_ev (glb hA s.mem 68719483144 (by decide) (by decide) (by decide)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c8 => ?_)
  have lm : m < (s.mem 68719483144).toNat := by rw [BitVec.le_def, nw_toNat (n := m) (by omega)] at c8; omega
  obtain ⟨ym, hym⟩ := tab_ex hA s.mem 114890375168 (by decide) vm
  refine wp_ev hym (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun cy => ?_)
  refine wp_ev (hr.b hq7 (by omega)) ?_
  opn
  have TT : At (Bt s.mem p) ([123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58] ++ Ym ++ [44, 34, 117, 115, 34, 58, 91]) (d5 + 7) := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using T6
  have bz := TT.le_z hz
  have I0 : CstI C p s s [] [] [] 0 ([123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58] ++ Ym ++ [44, 34, 117, 115, 34, 58, 91]) (d5 + 7) := ⟨rfl, fun _ _ => rfl, (fun _ h => nomatch h), by decide, ⟨by decide, by decide, (fun _ _ h => nomatch h)⟩, .nil, .nil, (fun _ h => nomatch h), TT⟩
  refine wp.imp (Q := fun r s' => ∃ U us vs u0 d, r = .norm [u0, nw us.length, ym, p + nw d, p] ∧ CstI C p s s' U us vs u0 (([123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58] ++ Ym ++ [44, 34, 117, 115, 34, 58, 91]) ++ csv U) d) ?_ ?_ fun _ _ _ x => x
  · refine wp_ite (fun _ => ?_) fun _ => ?_
    · refine wp_ev (glb hA s.mem 68719483152 (by decide) (by decide) (by decide)) (wp_popS ?_)
      refine wp_while (fun vs s' => ∃ U us vs' u0 d, vs = [s.mem 68719483152, u0, nw us.length, ym, p + nw d, p] ∧ CstI C p s s' U us vs' u0 (([123, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58] ++ Ym ++ [44, 34, 117, 115, 34, 58, 91]) ++ preU U) d) ?_ ⟨[], [], [], 0, _, by rw [hq7]; rfl, by simpa only [preU, List.append_nil] using I0⟩
      rintro _ s1 ⟨U, us, vs', u0, d, rfl, J⟩
      refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => ?_⟩
      obtain ⟨m1, k1, f1⟩ := s1
      have o1 := J.out; dsimp only at o1
      have eB : ∀ k, k < n → Bt m1 p k = Bt s.mem p k := fun k hk => Bt_congr hp (fun q hq => o1 q fun c => by have := c.1; omega) hk
      have dz := J.at_.le_z hz
      have T := J.at_.congr eB (by omega)
      have hB := Bt_lt m1 p
      have hz1 : Bt m1 p z = 0 := (eB z (by omega)).trans hz
      have hq0 : p + nw d = p + nw d := rfl
      show wp _ _ _ (⟨m1, k1 - 1, f1⟩ : St σ)
      nrm
      lds hq0
      opn
      digs
      refine digT_wp (d := d) hq0 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := m1) (d := d) hq0 0 8 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n109 u N109 => ?_
      show wp _ _ _ _
      nrm
      have b109 := N109.n9; have vu := N109.lt
      obtain ⟨Yu, Iu, T109⟩ := T.num N109 (by omega)
      obtain ⟨d109, hd109⟩ : ∃ x, x = d + n109 := ⟨_, rfl⟩
      rw [← hd109] at T109 ⊢
      have hq109 : p + nw d109 = p + nw d109 := rfl
      have bu := T109.le_z hz1
      refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun cu => ?_
      have lu : u < (s.mem 68719483152).toNat := by rw [BitVec.le_def, nw_toNat (n := u) (by omega)] at cu; omega
      obtain ⟨yu, hu⟩ := tab_ex hA m1 112742891520 (by decide) vu
      have au : (112742891520 + nw u <<< (2 : Nat) : W).toNat = 112742891520 + 4 * u := by
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (112742891520 : W).toNat = 112742891520 from rfl]; omega
      have hu' : ld32 C s.mem (112742891520 + nw u <<< (2 : Nat)) = some yu := by
        rw [← hu]; exact (ld32_congr (by omega) (o1 _ fun c => by have := c.1; have := align8_toNat (112742891520 + nw u <<< (2 : Nat)); omega)).symm
      have ll := J.lv.len
      have l20 := J.len
      obtain ⟨m', hst, hargs, hout⟩ := Nd.snoc_st hA J.args (ld32_lt (by omega) hu) (by decide) (by rw [show (136368357376 : W).toNat = 136368357376 from rfl]; omega)
      have as := J.args.toNat (Nat.le_refl _)
      rw [show (136368357376 : W).toNat = 136368357376 from rfl] at as
      have out' : ∀ q, ¬ ArgR q → m' q = s.mem q := fun q hq => (hout q fun c => hq (by have := align8_toNat (slot4 136368357376 vs'.length); unfold ArgR; rw [c]; omega)).trans (o1 q hq)
      refine wp_ev (a := yu) (by exact hu) ?_
      refine wp_seqI (fun vs s' => vs = [nw u, s.mem 68719483152, nw u, nw us.length, ym, p + nw d109, p] ∧ s' = ⟨m', k1 - 1, f1⟩ ∧ (yu = 0 → u = 0))
        (wp_popS (wp_seqI (fun vs s' => vs = [yu, nw u, s.mem 68719483152, nw u, nw us.length, ym, p + nw d109, p] ∧ s' = ⟨m1, k1 - 1, f1⟩ ∧ (yu = 0 → u = 0)) ?_ ?_)) ?_
      · refine wp_ite (fun h0 => wp_ite (fun _ => by opn; exact bad_call hA hP _) fun h1 => wp_pure ⟨rfl, rfl, fun _ => ?_⟩) fun h0 => wp_pure ⟨rfl, rfl, fun h => absurd h h0⟩
        have := Decidable.not_not.mp h1
        rw [← nw_toNat (n := u) (by omega), this]; rfl
      · rintro _ _ ⟨rfl, rfl, hu0⟩
        nrm
        exact wp_upd (m := m') (by rw [slot4_shl, ← ll]; exact hst) (wp_pure ⟨rfl, rfl, hu0⟩)
      rintro _ _ ⟨rfl, rfl, hu0⟩
      nrm
      rw [show nw us.length + 1 = nw (us.length + 1) from by unfold nw; rw [BitVec.ofNat_add]; rfl]
      refine wp_ite (fun _ => wp_throw (hX _)) fun ck => ?_
      have ck : us.length + 1 < 1048576 := by rw [BitVec.le_def, nw_toNat (n := us.length + 1) (by omega)] at ck; exact Nat.not_le.mp ck
      have eB' : ∀ k, k < n → Bt m' p k = Bt s.mem p k := fun k hk => Bt_congr hp (fun q hq => out' q fun c => by have := c.1; omega) hk
      have Tu := (T109.congr (fun k hk => (eB k hk).symm) (n := n) (by omega))
      rw [List.append_assoc, ← csv_snoc] at Tu
      have mk : ∀ t d, At (Bt s.mem p) t d → CstI C p s ⟨m', k1 - 1, f1⟩ (U ++ [Yu]) (us ++ [u]) (vs' ++ [yu]) (nw u) t d := fun t d h => ⟨J.ffi, out', fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact J.hus x hx
          · rw [List.mem_singleton.mp hx]; exact ⟨lu, vu⟩, by rw [List.length_append]; exact ck, hargs, J.lv.snoc hu' hu0, ints_snoc Iu J.ints, fun x hx => by
          cases us with
          | nil => rw [(List.cons.inj hx).1]
          | cons a l => exact absurd (congrArg List.length hx) (by simp), h⟩
      have ln : (us ++ [u]).length = us.length + 1 := by rw [List.length_append]; rfl
      refine wp_ev (hr.b hq109 (by omega)) (wp_ite (fun c44 => ?_) fun _ => ?_)
      · have t44 := lit1 (c := 44) 44 rfl c44
        rw [← ln, show p + nw d109 + 1 = p + nw (d109 + 1) from nw_add p _ 1]
        refine wp_pure ⟨U ++ [Yu], us ++ [u], vs' ++ [yu], nw u, d109 + 1, rfl, mk _ _ ?_⟩
        rw [preU_snoc, ← List.append_assoc]
        exact Tu.bytes (l' := [44]) (.one ((eB' _ (by omega)).symm.trans (t44 0 (by decide)))) (by decide) rfl rfl
      · rw [← ln]
        exact wp_pure ⟨U ++ [Yu], us ++ [u], vs' ++ [yu], nw u, d109, rfl, mk _ _ Tu⟩
    · refine wp_pure ⟨[], [], [], 0, _, by rw [hq7]; rfl, by simpa only [csv, List.append_nil] using I0⟩
  rintro _ s1 ⟨U, us, vs, u0, d, rfl, J⟩
  obtain ⟨m1, k1, f1⟩ := s1
  have o1 := J.out; dsimp only at o1
  have eB : ∀ k, k < n → Bt m1 p k = Bt s.mem p k := fun k hk => Bt_congr hp (fun q hq => o1 q fun c => by have := c.1; omega) hk
  have dz := J.at_.le_z hz
  have T := J.at_.congr eB (by omega)
  have hB := Bt_lt m1 p
  have hz1 : Bt m1 p z = 0 := (eB z (by omega)).trans hz
  have hq0 : p + nw d = p + nw d := rfl
  show wp _ _ _ _
  nrm
  lds hq0
  opn
  refine wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c201 => ?_
  have T201 : At (Bt m1 p) _ (d + 8) := T.lit (lit8 hB (hr.win (m := m1) (d := d) hq0 0 8 rfl rfl (by omega)) (Decidable.not_not.mp c201)) [93, 125, 44, 34, 105, 101, 34, 58] (by decide) (by omega)
  lds hq0
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  have hq202 := adq hq0 8 8 rfl
  opn
  digs
  refine digT_wp (d := d + 8) hq202 (fun k hk => hr.dom _ (by omega)) (xor_win hB (hr.win (m := m1) (d := d) hq0 8 16 rfl rfl (by omega))) (by opn; exact bad_call hA hP _) fun n203 i N203 => ?_
  show wp _ _ _ _
  nrm
  have b203 := N203.n9; have vi := N203.lt
  obtain ⟨Yi, Ii, T203⟩ := T201.num N203 (by omega)
  obtain ⟨d203, hd203⟩ : ∃ x, x = d + 8 + n203 := ⟨_, rfl⟩
  rw [← hd203] at T203 ⊢
  have hq203 : p + nw d203 = p + nw d203 := rfl
  have bi := T203.le_z hz1
  refine wp_ev (hr.b hq203 (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c204 => ?_)
  have t204 := lit1 (c := 125) 125 rfl (Decidable.not_not.mp c204)
  have T204 : At (Bt m1 p) _ (d203 + 1) := T203.bytes t204 (by decide) (by omega) rfl
  refine wp_ev (hr.b (adq hq203 1 1 rfl) (by omega)) (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c205 => ?_)
  have t205 := lit1 (c := 10) 10 rfl (Decidable.not_not.mp c205)
  have hq206 := adq hq203 2 2 rfl
  obtain ⟨u0', hu0⟩ := tab_ex hA m1 108447924224 (by decide) vi
  refine wp_ev hu0 (wp_ite (fun _ => by opn; exact bad_call hA hP _) fun c207 => ?_)
  opn
  have hie' : Fre C s.mem i := by
    have e := xi_ad vi
    have a := align8_toNat (108447924224 + nw i <<< (2 : Nat))
    exact (ld32_congr (by omega) (o1 _ fun c => by have := c.1; omega)).symm.trans (hu0.trans (congrArg some (Decidable.not_not.mp c207)))
  have TL := T204.congr (fun k hk => (eB k hk).symm) (n := n) (by omega)
  have l20 := J.len
  obtain ⟨L, eL, ln⟩ : ∃ L : List UInt8, L.length + 1 = d203 + 1 + 1 ∧ LnAt s.mem p L (.expr i (.const m us)) :=
    ⟨_, congrArg (· + 1) TL.len, TL.line (e := d203 + 1) (.one ((eB _ (by omega)).symm.trans (t205 0 (by decide)))) rfl (rec_const Im J.ints Ii)⟩
  have cl := CstL.mk (s' := ⟨m1, k1, f1⟩) J.ffi o1 ln hie' vi lm hym cy vm J.hus J.len J.args J.lv
  have FIN : ∀ (w : W) (s' : St σ) (Q' : SR → St σ → Prop), (∀ w s, Q w s → Q' (.retv w) s) → CstF C Q X p L i ym w s' →
      wp ((Fd C Nm.prog (nm [102, 101, 95, 109, 105, 115, 99]) [p + nw d203 + 2, nw i, 3, ym, w, 0]).call (fun w => PM.pure (SR.retv w)) PM.throw) Q' X s' := fun w s' Q' hQ h => by
    unfold CstF at h
    rw [Fd_misc hctx]
    rw [eL, ← show p + nw d203 + 2 = p + nw (d203 + 1 + 1) from nw_add p d203 2] at h
    exact wp_call (h.imp (fun _ _ h => wp_pure (hQ _ _ h)) fun _ _ _ x => wp_throw x)
  have l1 : nw us.length = 1 ↔ us.length = 1 := ⟨fun h => by rw [← nw_toNat (n := us.length) (by omega), h]; rfl, fun h => by rw [h]; rfl⟩
  have l0 : nw us.length = 0 ↔ us.length = 0 := ⟨fun h => by rw [← nw_toNat (n := us.length) (by omega), h]; rfl, fun h => by rw [h]; rfl⟩
  refine wp_ite (fun c1 => ?_) fun c1 => ?_
  · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp (l1.1 c1)
    obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := List.length_eq_one_iff.mp J.lv.len
    rw [J.one u rfl]
    have vu := (J.hus u (List.mem_singleton.mpr rfl)).2
    obtain ⟨x, hx⟩ := tab_ex hA m1 113816633344 (by decide) vu
    obtain ⟨k1', k2'⟩ := hK1 _ L i m ym u v x cl hx
    refine wp_ev hx (wp_ite (fun c2 => ?_) fun c2 => ?_)
    · refine wp_seqS (wp_call ((k2' c2).imp (fun w s2 ⟨m', h1, h2⟩ => ?_) fun _ _ _ x => wp_throw x))
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      refine wp_upd h1 (wp_pure ?_)
      show wp _ _ _ _
      nrm
      exact FIN _ _ _ (fun _ _ h => h) h2
    · refine wp_pure ?_
      show wp _ _ _ _
      nrm
      exact FIN _ _ _ (fun _ _ h => h) (k1' c2)
  · refine wp_ite (fun c2 => ?_) fun c2 => ?_
    · obtain rfl := List.length_eq_zero_iff.mp (l0.1 c2)
      obtain rfl := List.length_eq_zero_iff.mp J.lv.len
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      exact FIN _ _ _ (fun _ _ h => h) (hK0 _ L i m ym cl)
    · have a1 : us.length ≠ 1 := fun h => c1 (l1.2 h)
      have a2 : us.length ≠ 0 := fun h => c2 (l0.2 h)
      have g2 : 2 ≤ us.length := by omega
      refine wp_call ((hK2 _ L i m ym us vs cl g2).imp (fun w s2 h => ?_) fun _ _ _ x => wp_throw x)
      refine wp_pure ?_
      show wp _ _ _ _
      nrm
      exact FIN _ _ _ (fun _ _ h => h) h

end ConPanqueque.Lift.Txt
#print axioms ConPanqueque.Lift.Txt.fe_const_wp
