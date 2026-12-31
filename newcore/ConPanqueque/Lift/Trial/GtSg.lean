import ConPanqueque.Lift.Trial.GtSf

/-!
# Trial: the strings' statements

`pg_str_stmts` (**`str_stmts_wp`**), `pg_oflist_stmts` (**`of_stmts_wp`**), `pg_charofnat_stmts` (**`cn_stmts_wp`**): the statements that the program writes down are con-leche's.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}
universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d : W} {F T E Y : Expr} {l : List (List W × W)} {tw : List W} {sts : List (List Expr × Expr)}

set_option maxRecDepth 8000 in
theorem TyD.append {tw' : List W} {_ts ts' : List Expr} : ∀ {tw : List W} {ts : List Expr}, TyD L tw ts → TyD L tw' ts' → TyD L (tw ++ tw') (ts ++ ts')
  | [], [], _, h => h
  | [], _ :: _, h, _ => absurd h.1 (by simp)
  | _ :: _, [], h, _ => absurd h.1 (by simp)
  | x :: xs, t :: ts, h, h' => TyD.cons (h.2 (x, t) (by rw [List.zip_cons_cons]; exact .head _)) (TyD.append (tw := xs) (ts := ts) ⟨by have := h.1; simpa using this, fun p hp => h.2 p (by rw [List.zip_cons_cons]; exact .tail _ hp)⟩ h')

set_option maxRecDepth 100000 in
theorem StD.snoc {tys : List Expr} (h : StD L l sts) (h1 : TyD L tw tys) (h2 : (a, E) ∈ L) : StD L (l ++ [(tw, a)]) (sts ++ [(tys, E)]) := ⟨by rw [List.length_append, List.length_append, h.1]; rfl, fun p hp => by
  rw [List.zip_append h.1] at hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h.2 p hp
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
    subst hp; exact ⟨h1, h2⟩⟩

theorem utH_len (k : Nat) (E : Expr) : (utH k E).length ≤ 2 := by
  unfold utH; split <;> simp

set_option maxRecDepth 100000 in
/-- A constant at level 0. -/
theorem c10_wp [Kept BuW R] [Has R CelR] {n : Name} (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') {j : Nat} (hj : j < 2 ^ 27) (e : Q0.fs.atoms.name j = n) :
    wp (Fd C Nm.prog (nm [112, 110, 95, 99, 49]) [nw j, 0]) (fun w s2 => Blt V Z R Q0 P ((w, .const n [.zero]) :: L) s2) X s' :=
  (pn_c1_wp' (l := 0) (u := .zero) hz e hj h.lv0).imp (fun _ _ h => h.re fun _ _ q => q.1) fun _ _ _ h => h

set_option hygiene false in
macro "le " A:term:max B:term:max : tactic => `(tactic| (bd (pg_le_wp zB h.dec (E := $A) (F := $B) (by mm) (by mm)); cl2))
set_option hygiene false in
macro "va " E:term:max : tactic => `(tactic| (bd (pg_valid_wp zB h.dec (E := $E) (by mm)); cl2))
set_option hygiene false in
macro "nu " k:term:max : tactic => `(tactic| (bd (pn_nat_wp (i := $k) (by decide) h.dec); cl2))
set_option hygiene false in
macro "cc " n:term:max : tactic => `(tactic| (bd (pn_cc_wp (n := $n) (by decide) h.dec); cl2))
set_option hygiene false in
macro "fv " i:term:max T:term:max : tactic => `(tactic| (bd (xo_fvar_wp h.dec (i := $i) (by decide) (T := $T) (by mm)); cl2))
set_option hygiene false in
macro "ap " F:term:max E:term:max : tactic => `(tactic| (rw [Fd_ndmk G.hctx]; refine callT (h.dec.app (F := $F) (E := $E) (by mm) (by mm)) fun _ _ h => ?_; cl2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`pg_charofnat_stmts`.** -/
theorem cn_stmts_wp {v : Expr} [hS : Kept StaW R] [hB : Kept BuW R] [Has R CelR] [Has R NcR] (zS : ∀ q, StaW q → Z q) (zB : ∀ q, BuW q → Z q) (h : Blt V Z (And2 R XoT) Q0 P L s') (hb : (b, v) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 99, 104, 97, 114, 111, 102, 110, 97, 116, 95, 115, 116, 109, 116, 115]) [b]) (fun _ s2 => ∃ l L', (∀ p ∈ L, p ∈ L') ∧ StD L' l (cnR v) ∧ Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L' s2) X s' := by
  have kN : Kept NoW R := hB.no
  have h : Blt V Z (And2 R XoT) Q0 P ((b, v) :: L) s' := h.sub (mem1 hb fun _ hp => hp)
  unfold Fd; rw [Nm.F_pg_charofnat_stmts G.hctx]
  show wp (Nm.l_pg_charofnat_stmts C _) _ _ _
  dsimp only [Nm.l_pg_charofnat_stmts, Nm.s_pg_charofnat_stmts]
  cl2
  cc natName
  fv 0 nT
  ap v nx
  bd (pg_charcode_wp h.dec (E := .app v nx) (by mm)); cl2
  eN (charCode (.app v nx)) nx
  obtain ⟨m0, e0, h⟩ := h.sta0 zS
  refine wp_upd e0 ?_
  cl2
  sN; sT nT
  nu 55295
  le nx (nlit 55295)
  sT (leE nx (nlit 55295))
  sE (geqN (charCode (.app v nx)) nx)
  sN; sT nT
  nu 57344
  le (nlit 57344) nx
  sT (leE (nlit 57344) nx)
  nu 1114111
  le nx (nlit 1114111)
  sT (leE nx (nlit 1114111))
  sE (geqN (charCode (.app v nx)) nx)
  refine wp_pure ⟨_, _, ?_, ?_, h⟩
  · intro p hp; mm; exact hp
  · sR

theorem stR_take {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 5) : stR.take (k + 1) = stR.take k ++ [stRow k] := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
theorem ofR_take {k : Nat} (v : Expr) (h1 : 1 ≤ k) (h2 : k ≤ 5) : (ofR v).take (k + 1) = (ofR v).take k ++ [ofRow v k] := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`pg_str_stmts`.** -/
theorem str_stmts_wp [hS : Kept StaW R] [hB : Kept BuW R] [Has R CelR] [Has R NcR] (zS : ∀ q, StaW q → Z q) (zB : ∀ q, BuW q → Z q) (h : Blt V Z (And2 R XoT) Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 103, 95, 115, 116, 114, 95, 115, 116, 109, 116, 115]) []) (fun _ s2 => ∃ l L', (∀ p ∈ L, p ∈ L') ∧ StD L' l stR ∧ Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L' s2) X s' := by
  have kN : Kept NoW R := hB.no
  unfold Fd; rw [Nm.F_pg_str_stmts G.hctx]
  show wp (Nm.l_pg_str_stmts C) _ _ _
  dsimp only [Nm.l_pg_str_stmts, Nm.s_pg_str_stmts]
  cl2
  cc natName
  cc uint8Name
  bd (pg_list0_wp zB h.dec (E := u8) (by mm)); cl2
  fv 0 nT
  fv 1 l8
  obtain ⟨m0, e0, h⟩ := h.sta0 zS
  refine wp_upd e0 ?_
  cl2
  sN
  bd (pg_bnil_wp zB h.dec); cl2
  va byteListNil
  sE (vaE byteListNil)
  va bl
  rename_i n1 _ _ n2 _ _ n3 _ _ n4 _ _ n5 _ _ _ _ r0 _ _ _ n6 _ _ n7 _ _ _ _ n8 _
  refine wp_while (fun vs s2 => ∃ k y2 y4 l L', 1 ≤ k ∧ k ≤ 6 ∧ vs = [nw k, n8, y2, n6, y4, n5, n4, n3, n2, n1] ∧
    (∀ p ∈ (n8, vaE bl) :: (n7, vaE byteListNil) :: (n6, byteListNil) :: (n5, bl) :: (n4, nx) :: (n3, l8) :: (n2, u8) :: (n1, nT) :: L, p ∈ L') ∧
    StD L' l (stR.take k) ∧ Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L' s2) ?_
    ⟨1, n7, r0, [([], n7)], _, by decide, by decide, rfl, fun _ hp => hp, StD.cons .nil (by mm) .nil, h⟩
  rintro _ s1 ⟨k, y2, y4, l, L1, k1, k6, rfl, hL, hD, h⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have : ¬ k ≤ 5 := fun x => by
      nrm at z
      rw [ite_eq_left (show nw k ≤ 5 from (nwLe (b := 5) (by omega) (by decide)).2 x)] at z; exact absurd z (by decide)
    obtain rfl : k = 6 := by omega
    show wp (PM.pure (SR.retv 0)) _ _ _
    refine wp_pure ?_
    exact ⟨l, L1, fun p hp => hL _ (by mm; exact hp), hD, h⟩
  have k5 : k ≤ 5 := Classical.byContradiction fun x => z (ite_eq_right fun y => x ((nwLe (b := 5) (by omega) (by decide)).1 y))
  have h : Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P ((n8, vaE bl) :: (n5, bl) :: (n4, nx) :: (n3, l8) :: (n1, nT) :: L1) s1 :=
    h.sub (mem1 (hL _ (by mm)) (mem1 (hL _ (by mm)) (mem1 (hL _ (by mm)) (mem1 (hL _ (by mm)) (mem1 (hL _ (by mm)) fun _ hp => hp)))))
  have h := h.dec
  cl2
  sN; sT nT; sT l8
  refine callT (utH_wp zS zB k1 k5 h.dec ew (E := nx) (by mm)) fun _ _ ⟨hw, L2, hL2, hT, h⟩ => ?_; cl2
  have h := h.sub (L' := (n8, vaE bl) :: (n5, bl) :: (n4, nx) :: L2) (mem1 (hL2 _ (by mm)) (mem1 (hL2 _ (by mm)) (mem1 (hL2 _ (by mm)) fun _ hp => hp)))
  bd (utB_wp zB k1 k5 h.dec (E := nx) (F := bl) (by mm) (by mm)); cl2
  va (utB k nx bl)
  bd (pn_pi_wp h.dec (F := vaE bl) (E := vaE (utB k nx bl)) (by mm) (by mm)); cl2
  sE (.forallE (vaE bl) (vaE (utB k nx bl)))
  refine wp_pure ⟨k + 1, _, _, _, _, by omega, by omega, congrArg (· :: _) (show nw k + 1 = nw (k + 1) from nw_add k 1), ?_, ?_, h⟩
  · intro p hp; mm; exact hL2 p (by mm; exact hL p hp)
  · rw [stR_take k1 k5]
    refine StD.snoc (hD.mono fun p hp => ?_) ((TyD.append (tw := [n1, n3]) (ts := [nT, l8]) (ts' := utH k nx) (TyD.cons (T := nT) ?_ (TyD.cons (T := l8) ?_ .nil)) (hT.mono fun p hp => ?_))) (by mm)
    · mm; exact hL2 p (by mm; exact hp)
    · mm; exact hL2 _ (by mm)
    · mm; exact hL2 _ (by mm)
    · mm; exact hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`pg_oflist_stmts`.** -/
theorem of_stmts_wp {v : Expr} [hS : Kept StaW R] [hB : Kept BuW R] [Has R CelR] [Has R NcR] (zS : ∀ q, StaW q → Z q) (zB : ∀ q, BuW q → Z q) (h : Blt V Z (And2 R XoT) Q0 P L s') (hb : (b, v) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 111, 102, 108, 105, 115, 116, 95, 115, 116, 109, 116, 115]) [b]) (fun _ s2 => ∃ l L', (∀ p ∈ L, p ∈ L') ∧ StD L' l (ofR v) ∧ Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L' s2) X s' := by
  have kN : Kept NoW R := hB.no
  have h : Blt V Z (And2 R XoT) Q0 P ((b, v) :: L) s' := h.sub (mem1 hb fun _ hp => hp)
  unfold Fd; rw [Nm.F_pg_oflist_stmts G.hctx]
  show wp (Nm.l_pg_oflist_stmts C _) _ _ _
  dsimp only [Nm.l_pg_oflist_stmts, Nm.s_pg_oflist_stmts]
  cl2
  cc stringName
  cc charName
  cc uint8Name
  bd (pg_list0_wp zB h.dec (E := cT) (by mm)); cl2
  bd (pg_list0_wp zB h.dec (E := u8) (by mm)); cl2
  fv 0 cT
  bd (pg_charcode_wp h.dec (E := cx) (by mm)); cl2
  fv 1 lcT
  fv 2 l8
  cc stringOfByteArrayName
  obtain ⟨m0, e0, h⟩ := h.sta0 zS
  refine wp_upd e0 ?_
  cl2
  bd (pg_bnil_wp zB h.dec); cl2
  va byteListNil
  sN; sT (vaE byteListNil)
  fv 0 (vaE byteListNil)
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477480) (n := listNilName) (by decide)
  refine wp_ev i2 ?_
  cl2
  bd (c10_wp zB h.dec i1 e); cl2
  ap (.const listNilName [.zero]) cT
  ap v (.app (.const listNilName [.zero]) cT)
  bd (pg_ba_wp zB h.dec (E := byteListNil) (by mm)); cl2
  bd (pn_app2_wp h.dec (F := .const stringOfByteArrayName []) (E := byteArrayOfList byteListNil) (T := .fvar 0 (vaE byteListNil)) (by mm) (by mm) (by mm)); cl2
  bd (pg_eq_wp zB h.dec (T := sT) (E := .app v (.app (.const listNilName [.zero]) cT)) (F := ofE byteListNil (.fvar 0 (vaE byteListNil))) (by mm) (by mm) (by mm)); cl2
  sE (eqS (.app v (.app (.const listNilName [.zero]) cT)) (ofE byteListNil (.fvar 0 (vaE byteListNil))))
  va ct
  fv 3 (vaE ct)
  ap v cl
  bd (pg_ba_wp zB h.dec (E := ct) (by mm)); cl2
  bd (pn_app2_wp h.dec (F := .const stringOfByteArrayName []) (E := byteArrayOfList ct) (T := ch) (by mm) (by mm) (by mm)); cl2
  bd (pg_eq_wp zB h.dec (T := sT) (E := .app v cl) (F := ofE ct ch) (by mm) (by mm) (by mm)); cl2
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477488) (n := listConsName) (by decide)
  refine wp_ev i2 ?_
  cl2
  bd (c10_wp zB h.dec i1 e); cl2
  bd (pn_app3_wp h.dec (F := .const listConsName [.zero]) (E := cT) (T := cx) (Y := cl) (by mm) (by mm) (by mm) (by mm)); cl2
  ap v (.app (.app (.app (.const listConsName [.zero]) cT) cx) cl)
  rename_i m1 _ _ m2 _ _ m3 _ _ m4 _ _ m5 _ _ m6 _ _ m7 _ _ m8 _ _ m9 _ _ m10 _ _ _ _ m11 _ _ m12 _ _ r0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m13 _ _ _ _ m14 _ _ m15 _ _ _ _ _ _ _ _ _ _ _ m16 _ _ _ m17 _ _ m18 _ _ m19 _
  refine wp_while (fun vs s2 => ∃ k y l L', 1 ≤ k ∧ k ≤ 6 ∧ vs = [nw k, m19, m18, m17, m16, m15, m14, y, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, b] ∧
    (∀ p ∈ (m19, .app v (.app (.app (.app (.const listConsName [.zero]) cT) cx) cl)) :: (m16, eqS (.app v cl) (ofE ct ch)) :: (m14, vaE ct) :: (m10, .const stringOfByteArrayName []) :: (m9, ct) ::
      (m7, charCode cx) :: (m5, l8) :: (m4, lcT) :: (m2, cT) :: (m1, sT) :: L, p ∈ L') ∧
    StD L' l ((ofR v).take k) ∧ Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L' s2) ?_
    ⟨1, r0, _, _, by decide, by decide, rfl, ?_, ?_, h⟩
  rotate_left
  · refine mem1 (by mm) (mem1 (by mm) (mem1 (by mm) (mem1 (by mm) (mem1 (by mm) (mem1 (by mm) (mem1 (by mm) (mem1 (by mm) (mem1 (by mm) (mem1 (by mm) fun p hp => ?_)))))))))
    mm; exact hp
  · exact StD.cons (TyD.cons (T := vaE byteListNil) (by mm) .nil) (by mm) .nil
  rintro _ s1 ⟨k, y, l, L1, k1, k6, rfl, hL, hD, h⟩
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have : ¬ k ≤ 5 := fun x => by
      nrm at z
      rw [ite_eq_left (show nw k ≤ 5 from (nwLe (b := 5) (by omega) (by decide)).2 x)] at z; exact absurd z (by decide)
    obtain rfl : k = 6 := by omega
    show wp (PM.pure (SR.retv 0)) _ _ _
    refine wp_pure ?_
    exact ⟨l, L1, fun p hp => hL _ (by mm; exact hp), hD, h⟩
  have k5 : k ≤ 5 := Classical.byContradiction fun x => z (ite_eq_right fun y => x ((nwLe (b := 5) (by omega) (by decide)).1 y))
  have h : Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P ((m16, eqS (.app v cl) (ofE ct ch)) :: (m14, vaE ct) :: (m7, charCode cx) :: (m5, l8) :: (m4, lcT) :: (m2, cT) :: L1) s1 :=
    h.sub (mem1 (hL _ (by mm)) (mem1 (hL _ (by mm)) (mem1 (hL _ (by mm)) (mem1 (hL _ (by mm)) (mem1 (hL _ (by mm)) (mem1 (hL _ (by mm)) fun _ hp => hp))))))
  have h := h.dec
  cl2
  sN; sT cT; sT lcT; sT l8; sT (vaE ct); sT (eqS (.app v cl) (ofE ct ch))
  refine callT (utH_wp zS zB k1 k5 h.dec ew (E := charCode cx) (by mm)) fun _ _ ⟨hw, L2, hL2, hT, h⟩ => ?_; cl2
  have hL3 : ∀ p ∈ (m19, .app v (.app (.app (.app (.const listConsName [.zero]) cT) cx) cl)) :: (m16, eqS (.app v cl) (ofE ct ch)) :: (m14, vaE ct) :: (m10, .const stringOfByteArrayName []) :: (m9, ct) ::
      (m7, charCode cx) :: (m5, l8) :: (m4, lcT) :: (m2, cT) :: (m1, sT) :: L, p ∈ L2 := fun p hp => hL2 p (by mm; exact hL p hp)
  have h := h.sub (L' := (m19, .app v (.app (.app (.app (.const listConsName [.zero]) cT) cx) cl)) :: (m10, .const stringOfByteArrayName []) :: (m9, ct) :: (m7, charCode cx) :: (m1, sT) :: L2)
    (mem1 (hL3 _ (by mm)) (mem1 (hL3 _ (by mm)) (mem1 (hL3 _ (by mm)) (mem1 (hL3 _ (by mm)) (mem1 (hL3 _ (by mm)) fun _ hp => hp)))))
  bd (utB_wp zB k1 k5 h.dec (E := charCode cx) (F := ct) (by mm) (by mm)); cl2
  va (utB k (charCode cx) ct)
  have h : Blt V Z (And2 (And2 R (StaA (l ++ [([m2, m4, m5, m14, m16] ++ hw, 0)]))) XoT) Q0 P _ _ := h
  have r := (h.stm (l := l ++ [([m2, m4, m5, m14, m16] ++ hw, 0)])).row l.length ([m2, m4, m5, m14, m16] ++ hw, 0) List.getElem?_concat_length
  have rn : ([m2, m4, m5, m14, m16] ++ hw).length = 5 + (utH k (charCode cx)).length := by rw [List.length_append, hT.1]; rfl
  have r := r.n
  dsimp only at r
  rw [rn, ← ew] at r
  refine wp_ev r ?_
  cl2
  sT (vaE (utB k (charCode cx) ct))
  bd (xo_fvar_wp h.dec (i := 5 + (utH k (charCode cx)).length) (by have := utH_len k (charCode cx); omega) (T := vaE (utB k (charCode cx) ct)) (by mm)); cl2
  bd (pg_ba_wp zB h.dec (E := utB k (charCode cx) ct) (by mm)); cl2
  bd (pn_app2_wp h.dec (F := .const stringOfByteArrayName []) (E := byteArrayOfList (utB k (charCode cx) ct)) (T := .fvar (5 + (utH k (charCode cx)).length) (vaE (utB k (charCode cx) ct))) (by mm) (by mm) (by mm)); cl2
  bd (pg_eq_wp zB h.dec (T := sT) (E := .app v (.app (.app (.app (.const listConsName [.zero]) cT) cx) cl)) (F := ofE (utB k (charCode cx) ct) (.fvar (5 + (utH k (charCode cx)).length) (vaE (utB k (charCode cx) ct)))) (by mm) (by mm) (by mm)); cl2
  sE (ofRow v k).2
  refine wp_pure ⟨k + 1, _, _, _, by omega, by omega, congrArg (· :: _) (show nw k + 1 = nw (k + 1) from nw_add k 1), ?_, ?_, h⟩
  · intro p hp; mm; exact hL3 p hp
  · rw [ofR_take v k1 k5]
    refine StD.snoc (hD.mono fun p hp => ?_) (TyD.append (ts := [cT, lcT, l8, vaE ct, eqS (.app v cl) (ofE ct ch)] ++ utH k (charCode cx)) (ts' := [vaE (utB k (charCode cx) ct)]) (TyD.append (tw := [m2, m4, m5, m14, m16]) (ts := [cT, lcT, l8, vaE ct, eqS (.app v cl) (ofE ct ch)]) (ts' := utH k (charCode cx))
      (TyD.cons (T := cT) ?_ (TyD.cons (T := lcT) ?_ (TyD.cons (T := l8) ?_ (TyD.cons (T := vaE ct) ?_ (TyD.cons (T := eqS (.app v cl) (ofE ct ch)) ?_ .nil))))) (hT.mono fun p hp => ?_)) (TyD.cons (by mm) .nil)) (by mm)
    · mm; exact hL2 p (by mm; exact hp)
    · mm; exact hL3 _ (by mm)
    · mm; exact hL3 _ (by mm)
    · mm; exact hL3 _ (by mm)
    · mm; exact hL3 _ (by mm)
    · mm; exact hL3 _ (by mm)
    · mm; exact hp
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.cn_stmts_wp
#print axioms ConPanqueque.Lift.Front.str_stmts_wp
#print axioms ConPanqueque.Lift.Front.of_stmts_wp
