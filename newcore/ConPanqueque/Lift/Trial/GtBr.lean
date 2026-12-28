import ConPanqueque.Lift.Trial.GtBq

/-!
# Trial: `pg_byteop`

**`byteop_wp`**: a byte operation that the program accepts meets con-leche's conditions, and its recurrences hold.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem sco_p {d i : Nat} {n : Name} {e : Expr} (h : NM.Sco d e) : NM.Sco d (.proj n i e) := ⟨h.1, h.2⟩
theorem sco_l {d : Nat} {l : Literal} : NM.Sco d (.lit l) := ⟨trivial, rfl⟩
set_option hygiene false in
/-- `hv`: the value is closed. -/
macro "scb" : tactic => `(tactic| repeat (first | exact sco_c | exact hv _ | exact sco_l | exact sco_v (by decide) | exact sco_v (by simp) | refine sco_p ?_ | refine sco_a ?_ ?_))
macro "sct" : tactic => `(tactic| repeat (first | exact trivial | refine ⟨by scb, ?_⟩))

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d l r : W} {F T E Y : Expr} {u : Level}

set_option maxRecDepth 8000 in
/-- One more stored constant of a guard. -/
theorem sto_step [hB : Kept BuW R] [hC : Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') {A : Prop} {n : Name} {k : Nat} (hx : (a, n) ∈ pinCells) (h1 : 1 ≤ k) (h2 : k ≤ 18) (ha : r ≠ 0 → A) {f : W → List W} {vs : List W} (hv : vs = f r)
    {Q : SR → St σ → Prop} (hK : ∀ r' s2, (r' ≠ 0 → A ∧ StOk G.env k 0 n) → Blt V Z R Q0 P L s2 → Q (SR.norm (f r')) s2) :
    wp (if r = 0 then PM.pure (SR.norm vs) else PM.ev (fun s => ld64 C s.mem a) fun y => (Fd C Nm.prog (nm [112, 110, 95, 115, 116, 111, 114, 101, 100]) [nw k, y, 0]).call (fun w => PM.pure (SR.norm (f w))) PM.throw) Q X s' := by
  subst hv
  refine wp_ite (fun e => wp_pure (hK _ _ (fun x => absurd e x) h)) fun r0 => ?_
  obtain ⟨c, i1, i2, e⟩ := h.cell hx
  refine wp_ev i2 ?_
  have q := pn_stored_wp (X := X) (k := k) (kd := 0) hz h.dec h1 h2 i1 (by decide)
  rw [e] at q
  exact callT q fun r2 s2 ⟨a2, h⟩ => wp_pure (hK _ _ (fun x => ⟨ha r0, a2 x⟩) h)

set_option maxRecDepth 8000 in
/-- One more constant that a guard asks for. -/
theorem has_step [hB : Kept NoW R] [hC : Has R CelR] (h : Blt V Z R Q0 P L s') {A : Prop} {n : Name} (hx : (a, n) ∈ pinCells) (ha : r ≠ 0 → A) {f : W → List W} {vs : List W} (hv : vs = f r)
    {Q : SR → St σ → Prop} (hK : ∀ r' s2, (r' ≠ 0 → A ∧ (G.env.find? n).isSome = true) → Blt V Z R Q0 P L s2 → Q (SR.norm (f r')) s2) :
    wp (if r = 0 then PM.pure (SR.norm vs) else (Nm.l_pn_has C a).call (fun w => PM.pure (SR.norm (f w))) PM.throw) Q X s' := by
  subst hv
  refine wp_ite (fun e => wp_pure (hK _ _ (fun x => absurd e x) h)) fun r0 => ?_
  have q := pn_has_wp (X := X) hx h.dec
  unfold Fd at q; rw [Nm.F_pn_has G.hctx] at q
  exact callT q fun r2 s2 ⟨a2, h⟩ => wp_pure (hK _ _ (fun x => ⟨ha r0, a2 x⟩) h)

instance : Kept BuW (XoT (G := G)) := XoT.kept fun q x y => by have := ownXO y; unfold BuW at x; omega
theorem RAr.keptB {tw : List W} (hl : tw.length ≤ 64) : Kept BuW (RAr (G := G) 300648014080 tw) :=
  RAr.keptZ (by decide) (by rw [show (300648014080 : W).toNat = 300648014080 from rfl]; omega) (by decide) fun q h1 h2 x => by rw [show (300648014080 : W).toNat = 300648014080 from rfl] at h1; unfold BuW at x; omega

theorem vtyC {t0 t1 t2 : W} {T0 T1 T2 : Expr} (h0 : (t0, T0) ∈ L) (h1 : (t1, T1) ∈ L) (h2 : (t2, T2) ∈ L) :
    VtyL L [t0, t1, t2] 0 [T0, T1, T2] ∧ VtyL L [t0, t1, t2] 0 [T0, T1] ∧ VtyL L [t0, t1, t2] 2 [T2] := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
    rcases this with rfl | rfl | rfl
    · exact ⟨_, rfl, h0⟩
    · exact ⟨_, rfl, h1⟩
    · exact ⟨_, rfl, h2⟩
  · have : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases this with rfl | rfl
    · exact ⟨_, rfl, h0⟩
    · exact ⟨_, rfl, h1⟩
  · obtain rfl : k = 0 := by simp at hk; omega
    exact ⟨_, rfl, h2⟩

/-- What a byte operation writes. -/
def GbW (q : W) : Prop := GaW q ∨ BuW q

theorem wp_if0 {α : Type} {m m' : PM σ α} {Q : α → St σ → Prop} {s : St σ} (hr : r ≠ 0) (h : wp m Q X s) : wp (if r = 0 then m' else m) Q X s := by rw [ite_eq_right hr]; exact h

set_option hygiene false in
/-- A guard is passed or the check ends. -/
macro "ps " r0:ident : tactic => `(tactic| (rcases Classical.em (r = 0) with $r0 | $r0; (subst $r0; cl2; exact wp_throw (G.hE _ _)); refine wp_if0 $r0 ?_; cl2))

set_option hygiene false in
/-- The variables and their types. -/
macro "hdr" : tactic => `(tactic| (
  have h : Blt V Z (And2 R XoT) Q0 P ((b, v) :: L) _ := h.sub (mem1 hb fun _ hp => hp)
  refine callT (pn_cc_wp (n := natName) (by decide) h.dec) fun nt s1 h => wp_popS ?_
  refine callT (pn_cc_wp (n := uint8Name) (by decide) h.dec) fun ut s1 h => wp_popS ?_
  refine callT (pg_list0_wp zB h.dec (E := u8) (.head _)) fun lt s1 h => ?_
  have h : Blt V Z (And2 (And2 R (RAr 300648014080 [])) XoT) Q0 P ((lt, l8) :: (ut, u8) :: (nt, nT) :: (b, v) :: L) s1 := h.re fun _ _ q => ⟨⟨q.1, fun j x hj => by simp at hj⟩, q.2⟩
  obtain ⟨m1, e1, h⟩ := h.pushV zV (by decide) (T := u8) (.tail _ (.head _))
  refine wp_upd (by rw [show (300648014080 : W) = 300648014080 + nw ([] : List W).length <<< (2 : Nat) by decide]; exact e1) ?_
  obtain ⟨m2, e2, h⟩ := h.pushV zV (by simp) (T := l8) (.head _)
  refine wp_upd (by rw [show (300648014080 + 4 : W) = 300648014080 + nw ([] ++ [ut] : List W).length <<< (2 : Nat) by rfl]; exact e2) ?_
  obtain ⟨m3, e3, h⟩ := h.pushV zV (by simp) (T := nT) (.tail _ (.tail _ (.head _)))
  refine wp_upd (by rw [show (300648014080 + 8 : W) = 300648014080 + nw (([] ++ [ut]) ++ [lt] : List W).length <<< (2 : Nat) by rfl]; exact e3) (wp_popS ?_)
  have kA : Kept EqW (RAr (G := G) 300648014080 ((([] ++ [ut]) ++ [lt]) ++ [nt])) := RAr.keptE (by simp)
  have kC : Kept BuW (RAr (G := G) 300648014080 ((([] ++ [ut]) ++ [lt]) ++ [nt])) := RAr.keptB (by simp)
  have kB : Kept NoW (RAr (G := G) 300648014080 ((([] ++ [ut]) ++ [lt]) ++ [nt])) := kA.no
  have hR : ∀ g s Q, And2 R (RAr (G := G) 300648014080 ((([] ++ [ut]) ++ [lt]) ++ [nt])) g s Q → RAr 300648014080 [ut, lt, nt] g s Q := fun _ _ _ q => q.2
  bd (xo_fvar_wp h.dec (i := 0) (by decide) (T := u8) (by mm))
  bd (xo_fvar_wp h.dec (i := 1) (by decide) (T := l8) (by mm))
  bd (xo_fvar_wp h.dec (i := 2) (by decide) (T := nT) (by mm))
  bd (pn_cc_wp (n := natZeroName) (by decide) h.dec)
  cl2))

set_option hygiene false in
/-- One equation: the types of the variables, the type, the two sides. -/
macro "eqb " i:term:max y:term:max t:term:max A:term:max B:term:max : tactic => `(tactic| (refine callT (pg_eqv_wp Y zE hR (i := $i) (tys := $y) (tT := nT) (A := $A) (E := $B) h.dec $t (by simp) (by decide) (by mm) (by mm) (by mm) (by sct) sco_c (by scb) (by scb)) fun _ _ h => ?_))

set_option hygiene false in
macro "blds" : tactic => `(tactic| (
  bd (pg_bnil_wp zB h.dec)
  bd (pg_ba_wp zB h.dec (E := byteListNil) (by mm))
  bd (pg_bcons_wp zB h.dec (E := bx) (F := bl) (by mm) (by mm))
  bd (pg_ba_wp zB h.dec (E := byteListCons bx bl) (by mm))
  bd (pg_ba_wp zB h.dec (E := bl) (by mm))
  cl2))

theorem byC_of {i : Nat} {T : Expr} {n : Nat} {p : Name} {r : W} {k : Nat} (hk : byC i = k) (hs : shN k = 0) (h1 : 1 ≤ k) (h2 : k ≤ 18) (a1 : r ≠ 0 → n = shN k ∧ T = shE p k) (r0 : r ≠ 0) : n = 0 ∧ T = shE .anonymous (byC i) := by
  subst hk; exact ⟨(a1 r0).1.trans hs, (a1 r0).2.trans (shE_p hs h1 h2 _ _)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`pg_byteop`.** -/
theorem byteop_wp (Y : Gy G) {i n : Nat} (hi : i < 3) {v : Expr} [hK : Kept GaW R] [hB : Kept BuW R] [Has R CelR] [Has R (CurR (byN i) v)] (hz : ∀ q, GbW q → Z q) (hv : ∀ d, NM.Sco d v) (hn : n < 2 ^ 32) (h : Blt V Z (And2 R XoT) Q0 P L s') (hb : (b, v) ∈ L) (hT : (d, T) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 98, 121, 116, 101, 111, 112]) [nw i, b, nw n, d]) (fun _ s2 => ByG G.env i n T ∧ Blt V Z (And2 R XoT) Q0 (fun m => P m ∧ EqLs m.M (byR v i)) L s2) X s' := by
  have kE : Kept EqW R := hK.sub fun _ x => .inl x
  have kV : Kept VtW R := hK.sub fun _ x => .inr x
  have kN : Kept NoW R := kE.no
  have zE : ∀ q, EqW q → Z q := fun q x => hz q (.inl (.inl x))
  have zV : ∀ q, VtW q → Z q := fun q x => hz q (.inl (.inr x))
  have zB : ∀ q, BuW q → Z q := fun q x => hz q (.inr x)
  unfold Fd; rw [Nm.F_pg_byteop G.hctx]
  show wp (Nm.l_pg_byteop C _ _ _ _) _ _ _
  dsimp only [Nm.l_pg_byteop, Nm.s_pg_byteop]
  generalize hw : nw i = iw
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · obtain rfl : iw = 0 := hw.symm
    cl2
    refine callT (pn_ba_sup_wp zB h.dec) fun r s1 ⟨a0, h⟩ => ?_
    cl2; ps r0
    have a0 := a0 r0
    refine callT (pn_shape_wp zB h.dec (k := 17) (p := 0) (by decide) (by decide) (by decide) hn hT) fun r s1 ⟨a1, h⟩ => ?_
    cl2; ps r1
    refine wp_if0 r1 ?_
    cl2
    obtain ⟨g1, g2⟩ := byC_of (i := 0) rfl (by decide) (by decide) (by decide) a1 r1
    have bg : ByG G.env 0 n T := ⟨fun x => absurd x (by decide), fun _ => a0, fun x => absurd rfl x, g1, g2⟩
    hdr
    blds
    bd (pn_app_wp h.dec (F := v) (E := byteArrayOfList byteListNil) (by mm) (by mm)); cl2
    eqb 0 [] (vtyn (i := 0)) (.app v (byteArrayOfList byteListNil)) nz; cl2
    bd (pn_app_wp h.dec (F := v) (E := byteArrayOfList (byteListCons bx bl)) (by mm) (by mm)); cl2
    bd (pn_app_wp h.dec (F := v) (E := byteArrayOfList bl) (by mm) (by mm)); cl2
    bd (pg_succ_wp h.dec (E := .app v (byteArrayOfList bl)) (by mm)); cl2
    eqb 0 [u8, l8] (vtyC (by mm) (by mm) (T2 := nT) (by mm)).2.1 (.app v (byteArrayOfList (byteListCons bx bl))) (ns (.app v (byteArrayOfList bl))); cl2
    exact wp_pure ⟨bg, ((h.re fun _ _ q => ⟨q.1.1, q.2⟩).sub fun _ hp => by mm; exact hp).monoP fun _ x => ⟨x.1.1, EqLs.cons x.1.2 (EqLs.cons x.2 eqLs_nil)⟩⟩
  · obtain rfl : iw = 1 := hw.symm
    cl2
    refine callT (pn_ba_sup_wp zB h.dec) fun r s1 ⟨a0, h⟩ => ?_
    cl2
    refine has_step h (n := bitVecName) (by decide) a0 (f := fun w => [w, 1, b, nw n, d]) rfl fun r s1 a1 h => ?_
    show wp _ _ _ _; nrm
    refine has_step h (n := finName) (by decide) a1 (f := fun w => [w, 1, b, nw n, d]) rfl fun r s1 a2 h => ?_
    show wp _ _ _ _; nrm; cl2; ps r0
    obtain ⟨⟨a0, a1⟩, a2⟩ := a2 r0
    refine callT (pn_shape_wp zB h.dec (k := 18) (p := 0) (by decide) (by decide) (by decide) hn hT) fun r s1 ⟨a3, h⟩ => ?_
    cl2; ps r1
    obtain ⟨g1, g2⟩ := byC_of (i := 1) rfl (by decide) (by decide) (by decide) a3 r1
    refine callT (byte_tower_wp h.dec) fun r s1 ⟨a4, h⟩ => ?_
    cl2; ps r2
    have bg : ByG G.env 1 n T := ⟨fun x => absurd x (by decide), fun _ => a0, fun _ => ⟨a1, a2, a4 r2⟩, g1, g2⟩
    hdr
    blds
    bd (pn_app2_wp h.dec (F := v) (E := byteArrayOfList byteListNil) (T := bi) (by mm) (by mm) (by mm)); cl2
    eqb 2 [nT] (vtyC (T0 := u8) (T1 := l8) (by mm) (by mm) (by mm)).2.2 (ap2 v (byteArrayOfList byteListNil) bi) nz; cl2
    bd (pg_succ_wp h.dec (E := bi) (by mm)); cl2
    bd (pn_app2_wp h.dec (F := v) (E := byteArrayOfList (byteListCons bx bl)) (T := ns bi) (by mm) (by mm) (by mm)); cl2
    bd (pn_app2_wp h.dec (F := v) (E := byteArrayOfList bl) (T := bi) (by mm) (by mm) (by mm)); cl2
    eqb 0 [u8, l8, nT] (vtyC (by mm) (by mm) (by mm)).1 (ap2 v (byteArrayOfList (byteListCons bx bl)) (ns bi)) (ap2 v (byteArrayOfList bl) bi); cl2
    bd (pn_app2_wp h.dec (F := v) (E := byteArrayOfList (byteListCons bx bl)) (T := nz) (by mm) (by mm) (by mm)); cl2
    bd (pg_bytenat_wp h.dec (E := bx) (by mm)); cl2
    eqb 0 [u8, l8] (vtyC (by mm) (by mm) (T2 := nT) (by mm)).2.1 (ap2 v (byteArrayOfList (byteListCons bx bl)) nz) (byteNat bx); cl2
    exact wp_pure ⟨bg, ((h.re fun _ _ q => ⟨q.1.1, q.2⟩).sub fun _ hp => by mm; exact hp).monoP fun _ x => ⟨x.1.1.1, EqLs.cons x.1.1.2 (EqLs.cons x.1.2 (EqLs.cons x.2 eqLs_nil))⟩⟩
  · obtain rfl : iw = 2 := hw.symm
    cl2
    refine callT (pn_nat_sup_wp zB h.dec) fun r s1 ⟨a0, h⟩ => ?_
    cl2
    refine sto_step zB h (n := uint8Name) (k := 1) (by decide) (by decide) (by decide) a0 (f := fun w => [w, 2, b, nw n, d]) rfl fun r s1 a1 h => ?_
    show wp _ _ _ _; nrm; cl2
    refine has_step h (n := bitVecName) (by decide) a1 (f := fun w => [w, 2, b, nw n, d]) rfl fun r s1 a2 h => ?_
    show wp _ _ _ _; nrm; cl2
    refine has_step h (n := finName) (by decide) a2 (f := fun w => [w, 2, b, nw n, d]) rfl fun r s1 a3 h => ?_
    show wp _ _ _ _; nrm; cl2
    refine has_step h (n := natModName) (by decide) a3 (f := fun w => [w, 2, b, nw n, d]) rfl fun r s1 a4 h => ?_
    show wp _ _ _ _; nrm; cl2; ps r0
    obtain ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩ := a4 r0
    refine callT (pn_shape_wp zB h.dec (k := 10) (p := 0) (by decide) (by decide) (by decide) hn hT) fun r s1 ⟨a5, h⟩ => ?_
    cl2; ps r1
    obtain ⟨g1, g2⟩ := byC_of (i := 2) rfl (by decide) (by decide) (by decide) a5 r1
    refine callT (byte_tower_wp h.dec) fun r s1 ⟨a6, h⟩ => ?_
    cl2; ps r2
    have bg : ByG G.env 2 n T := ⟨fun _ => ⟨a0, a1, a4⟩, fun x => absurd rfl x, fun _ => ⟨a2, a3, a6 r2⟩, g1, g2⟩
    hdr
    bd (pn_app_wp h.dec (F := v) (E := bi) (by mm) (by mm)); cl2
    bd (pg_bytenat_wp h.dec (E := .app v bi) (by mm)); cl2
    bd (pn_nat_wp (i := 256) (by decide) h.dec); cl2
    obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477328) (n := natModName) (by decide)
    refine wp_ev i2 ?_
    cl2
    bd (pg_op2_wp' (byN 2) v (by decide +kernel) h.dec i1 e (E := bi) (F := .lit (.natVal 256)) (by mm) (by mm)); cl2
    eqb 2 [nT] (vtyC (T0 := u8) (T1 := l8) (by mm) (by mm) (by mm)).2.2 (byteNat (.app v bi)) (ap2 (.const natModName []) bi (.lit (.natVal 256))); cl2
    exact wp_pure ⟨bg, ((h.re fun _ _ q => ⟨q.1.1, q.2⟩).sub fun _ hp => by mm; exact hp).monoP fun _ x => ⟨x.1, EqLs.cons x.2 eqLs_nil⟩⟩
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.byteop_wp
