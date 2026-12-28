import ConPanqueque.Lift.Trial.GtSe

/-!
# Trial: the builders of the strings' statements

`pg_le`, `pg_u8`, `pg_utf8_bytes`, `pg_utf8_hyps`, `pg_valid`.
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
  {L : List (W × Expr)} {a b c d : W} {F T E Y : Expr} {l : List (List W × W)} {tw : List W}

/-! ### The operations that the statements name -/

/-- The operations of the statements. -/
def StrOp (n : Name) : Prop := n = natAddName ∨ n = natModName ∨ n = natDivName ∨ n = natBleName

/-- The gate at hand is not that of an operation of the statements. -/
def NcR (g : State) (s : St σ) (Q : Bst G g s) : Prop := ∃ c, ld64 C s.mem 68719478872 = some c ∧ ∀ j, j < 2 ^ 27 → StrOp (Q.fs.atoms.name j) → nw j ≠ c

theorem NcR.kept {Z : W → Prop} (h1 : ¬ Z 68719478872) : Kept Z (NcR (G := G)) := ⟨fun Q Q' h ⟨c, c1, c2⟩ => by
  have k : ¬ QuW (68719478872 : W) := fun q => by
    have : (68719478872 : W).toNat = 68719478872 := rfl
    unfold QuW at q
    rcases q with q | q | q | q | q
    · have q := q.1; unfold NW at q; omega
    · have := q.num'; omega
    · omega
    · omega
    · omega
  exact ⟨c, (ld64_congr' (h.mem _ k h1 (.inr (.inr (.inr (.inr (.inl (by decide)))))))).trans c1, fun j hj hn => c2 j hj (by rw [← h.name]; exact hn)⟩⟩

theorem CurR.nc {n : Name} {v : Expr} (hn : ¬ StrOp n) {g : State} {s : St σ} (Q : Bst G g s) (h : CurR n v g s Q) : NcR g s Q := by
  obtain ⟨c, x, c1, c2, c3, -⟩ := h
  refine ⟨_, c1, fun j hj hs e => hn ?_⟩
  rw [nw_inj (by omega) (by omega) e, c3] at hs; exact hs

set_option maxRecDepth 8000 in
/-- **An operation of the statements, applied.** -/
theorem pg_op2_wpN [Kept NoW R] [hU : Has R NcR] {m : Name} (hm : StrOp m) (h : Blt V Z R Q0 P L s') {j : Nat} (hj : j < 2 ^ 27) (e : Q0.fs.atoms.name j = m) (h1 : (b, E) ∈ L) (h2 : (c, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 111, 112, 50]) [nw j, b, c]) (fun w s2 => Blt V Z R Q0 P ((w, ap2 (.const m []) E F) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_op2 G.hctx]
  show wp (Nm.l_pg_op2 C _ _ _) _ _ _
  dsimp only [Nm.l_pg_op2, Nm.s_pg_op2]
  have k1 : ∀ {s1 : St σ}, Blt V Z R Q0 P L s1 → wp (Fd C Nm.prog (nm [112, 103, 95, 107]) [nw j]) (fun w s2 => Blt V Z R Q0 P ((w, .const m []) :: L) s2) X s1 := fun {s1} h => by
    unfold Fd; rw [Nm.F_pg_k G.hctx]
    show wp (Nm.l_pg_k C _) _ _ _
    dsimp only [Nm.l_pg_k, Nm.s_pg_k]
    obtain ⟨c, c1, c2⟩ : ∃ c, ld64 C s1.mem 68719478872 = some c ∧ nw j ≠ c := by
      obtain ⟨g1, sg, Q, hq, h1, hr, h2⟩ := h
      obtain ⟨c, c1, c2⟩ := hU.has Q hr
      exact ⟨c, c1, c2 j hj (by rw [h1.name, e]; exact hm)⟩
    refine wp_ev c1 (wp_ite (fun q => absurd q c2) fun _ => ?_)
    rw [Fd_ndmk G.hctx, ← e]
    exact retT (h.dec.const0 hj)
  refine wp_retS (callT (k1 h.dec) fun w s2 h => wp_popS ?_)
  exact callT (pn_app2_wp h.dec (.head _) (.tail _ h1) (.tail _ h2)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp)))

/-! ### The builders -/

set_option maxRecDepth 8000 in
/-- **`pg_le`** -/
theorem pg_le_wp [Kept BuW R] [Has R CelR] [Has R NcR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) (h2 : (b, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 108, 101]) [a, b]) (fun w s2 => Blt V Z R Q0 P ((w, leE E F) :: L) s2) X s' := by
  have ble : ∀ {s1 : St σ}, Blt V Z R Q0 P L s1 → wp (Fd C Nm.prog (nm [112, 103, 95, 98, 108, 101]) [a, b]) (fun w s2 => Blt V Z R Q0 P ((w, opE 5 E F) :: L) s2) X s1 := fun {s1} h => by
    unfold Fd; rw [Nm.F_pg_ble G.hctx]
    show wp (Nm.l_pg_ble C _ _) _ _ _
    dsimp only [Nm.l_pg_ble, Nm.s_pg_ble]
    obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477312) (n := natBleName) (by decide)
    exact wp_ev i2 (wp_retS (callT (pg_op2_wpN (.inr (.inr (.inr rfl))) h.dec i1 e h1 h2) fun w s2 h => wp_pure h))
  unfold Fd; rw [Nm.F_pg_le G.hctx]
  show wp (Nm.l_pg_le C _ _) _ _ _
  dsimp only [Nm.l_pg_le, Nm.s_pg_le]
  refine wp_retS (callT (ble h.dec) fun w s2 h => wp_popS ?_)
  refine callT (pn_cc_wp (n := boolTrueName) (by decide) h.dec) fun w s2 h => wp_popS ?_
  exact callT (pg_eqB_wp hz h.dec (E := opE 5 E F) (F := bTr) (.tail _ (.head _)) (.head _)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ (.tail _ hp))))

set_option maxRecDepth 8000 in
/-- **`pg_valid`** -/
theorem pg_valid_wp [Kept BuW R] [Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 118, 97, 108, 105, 100]) [a]) (fun w s2 => Blt V Z R Q0 P ((w, vaE E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_valid G.hctx]
  show wp (Nm.l_pg_valid C _) _ _ _
  dsimp only [Nm.l_pg_valid, Nm.s_pg_valid]
  refine wp_retS (callT (pn_cc_wp (n := byteArrayIsValidUTF8Name) (by decide) h.dec) fun w s2 h => wp_popS ?_)
  refine callT (pg_ba_wp hz h.dec (.tail _ h1)) fun w s2 h => wp_popS ?_
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.app (.tail _ (.head _)) (.head _)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ (.tail _ hp))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **`pg_u8`** -/
theorem pg_u8_wp [Kept BuW R] [Has R CelR] [Has R NcR] {k1 k2 k3 : Nat} (hd : k1 < 2 ^ 32) (hm : k2 < 2 ^ 32) (hk : k3 < 2 ^ 32) (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 117, 56]) [a, nw k1, nw k2, nw k3]) (fun w s2 => Blt V Z R Q0 P ((w, uE E k1 k2 k3) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_u8 G.hctx]
  show wp (Nm.l_pg_u8 C _ _ _ _) _ _ _
  dsimp only [Nm.l_pg_u8, Nm.s_pg_u8]
  refine wp_retS (wp_seqI (fun vs s2 => ∃ x, vs = [x, a, nw k1, nw k2, nw k3] ∧ Blt V Z R Q0 P ((x, if k1 = 1 then E else opE 6 E (nlit k1)) :: L) s2) (wp_ite (fun q => ?_) fun q => ?_) ?_)
  · have ne : k1 ≠ 1 := fun x => q (by rw [x]; rfl)
    refine callT (pn_nat_wp hd h.dec) fun w s2 h => ?_
    obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477320) (n := natDivName) (by decide)
    refine wp_ev i2 (wp_popS (callT (pg_op2_wpN (.inr (.inr (.inl rfl))) h.dec i1 e (E := E) (F := nlit k1) (.tail _ h1) (.head _)) fun w s2 h => wp_pure ⟨w, rfl, ?_⟩))
    rw [ite_eq_right ne]
    exact h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp))
  · have e : k1 = 1 := nw_inj hd (by decide) (Classical.byContradiction q)
    refine wp_pure ⟨a, rfl, ?_⟩
    rw [ite_eq_left e]
    exact h.sub (mem1 h1 fun _ hp => hp)
  rintro _ s2 ⟨x, rfl, h⟩
  nrm
  refine callT (pn_nat_wp hm h.dec) fun w s2 h => wp_popS ?_
  refine callT (pn_nat_wp hk h.dec) fun w s2 h => ?_
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477328) (n := natModName) (by decide)
  refine wp_ev i2 (wp_popS ?_)
  refine wp_seqS (callT (pg_op2_wpN (.inr (.inl rfl)) h.dec i1 e (E := if k1 = 1 then E else opE 6 E (nlit k1)) (F := nlit k2) (.tail _ (.tail _ (.head _))) (.tail _ (.head _))) fun w s2 h => wp_pure ?_)
  show wp _ _ _ _
  nrm
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477272) (n := natAddName) (by decide)
  refine wp_ev i2 ?_
  refine wp_seqS (callT (pg_op2_wpN (.inl rfl) h.dec i1 e (E := opE 7 (if k1 = 1 then E else opE 6 E (nlit k1)) (nlit k2)) (F := nlit k3) (.head _) (.tail _ (.head _))) fun w s2 h => wp_pure ?_)
  show wp _ _ _ _
  nrm
  refine callT (pn_cc_wp (n := uint8OfNatName) (by decide) h.dec) fun w s2 h => wp_popS ?_
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.app (.head _) (.tail _ (.head _))) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp))))))))

set_option hygiene false in
macro "u8 " d:term:max m:term:max k:term:max : tactic => `(tactic| (bd (pg_u8_wp (k1 := $d) (k2 := $m) (k3 := $k) (by decide) (by decide) (by decide) h.dec (E := E) (by mm)); cl2))
set_option hygiene false in
macro "bco " E:term:max F:term:max : tactic => `(tactic| (bd (pg_bcons_wp hz h.dec (E := $E) (F := $F) (by mm) (by mm)); cl2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`pg_utf8_bytes`** -/
theorem utB_wp [Kept BuW R] [Has R CelR] [Has R NcR] (hz : ∀ q, BuW q → Z q) {k : Nat} (k1 : 1 ≤ k) (k5 : k ≤ 5) (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) (h2 : (b, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 117, 116, 102, 56, 95, 98, 121, 116, 101, 115]) [nw k, a, b]) (fun w s2 => Blt V Z R Q0 P ((w, utB k E F) :: L) s2) X s' := by
  have kN : Kept NoW R := inferInstance
  unfold Fd; rw [Nm.F_pg_utf8_bytes G.hctx]
  show wp (Nm.l_pg_utf8_bytes C _ _ _) _ _ _
  dsimp only [Nm.l_pg_utf8_bytes, Nm.s_pg_utf8_bytes]
  have h : Blt V Z R Q0 P ((a, E) :: (b, F) :: L) s' := h.sub (mem1 h1 (mem1 h2 fun _ hp => hp))
  have out : ∀ {w : W} {T : Expr} {L' : List (W × Expr)} {s2 : St σ}, Blt V Z R Q0 P ((w, T) :: L') s2 → (∀ p ∈ L, p ∈ L') → Blt V Z R Q0 P ((w, T) :: L) s2 := fun h hL => h.sub (mem1 (.head _) fun p hp => .tail _ (hL p hp))
  generalize hw : nw k = kw
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · obtain rfl : kw = 1 := hw.symm
    cl2
    bd (pn_cc_wp (n := uint8OfNatName) (by decide) h.dec); cl2
    rw [Fd_ndmk G.hctx]
    refine callT (h.dec.app (E := E) (.head _) (by mm)) fun _ _ h => ?_
    cl2
    bco (.app (.const uint8OfNatName []) E) F
    exact wp_pure (out h fun p hp => by mm; exact hp)
  · obtain rfl : kw = 2 := hw.symm
    cl2
    u8 1 64 128
    bco (uE E 1 64 128) F
    u8 64 32 192
    bco (uE E 64 32 192) (byteListCons (uE E 1 64 128) F)
    exact wp_pure (out h fun p hp => by mm; exact hp)
  · obtain rfl : kw = 3 := hw.symm
    cl2
    u8 1 64 128
    bco (uE E 1 64 128) F
    u8 64 64 128
    bco (uE E 64 64 128) (byteListCons (uE E 1 64 128) F)
    u8 4096 16 224
    bco (uE E 4096 16 224) (byteListCons (uE E 64 64 128) (byteListCons (uE E 1 64 128) F))
    exact wp_pure (out h fun p hp => by mm; exact hp)
  · obtain rfl : kw = 4 := hw.symm
    cl2
    u8 1 64 128
    bco (uE E 1 64 128) F
    u8 64 64 128
    bco (uE E 64 64 128) (byteListCons (uE E 1 64 128) F)
    u8 4096 16 224
    bco (uE E 4096 16 224) (byteListCons (uE E 64 64 128) (byteListCons (uE E 1 64 128) F))
    exact wp_pure (out h fun p hp => by mm; exact hp)
  · obtain rfl : kw = 5 := hw.symm
    cl2
    u8 1 64 128
    bco (uE E 1 64 128) F
    u8 64 64 128
    bco (uE E 64 64 128) (byteListCons (uE E 1 64 128) F)
    u8 4096 64 128
    bco (uE E 4096 64 128) (byteListCons (uE E 64 64 128) (byteListCons (uE E 1 64 128) F))
    u8 262144 8 240
    bco (uE E 262144 8 240) (byteListCons (uE E 4096 64 128) (byteListCons (uE E 64 64 128) (byteListCons (uE E 1 64 128) F)))
    exact wp_pure (out h fun p hp => by mm; exact hp)

set_option hygiene false in
/-- One bound. -/
macro "bnd " k:term:max A:term:max B:term:max : tactic => `(tactic| (
  bd (pn_nat_wp (i := $k) (by decide) h.dec); cl2
  bd (pg_le_wp hz h.dec (E := $A) (F := $B) (by mm; try exact h1) (by mm; try exact h1)); cl2
  refine callT (st_ty_wp zS h.dec ha (E := leE $A $B) (by mm)) fun _ _ h => ?_; cl2))

theorem TyD.mono {L' : List (W × Expr)} {tys : List Expr} (h : TyD L tw tys) (hL : ∀ p ∈ L, p ∈ L') : TyD L' tw tys := ⟨h.1, fun q hq => hL _ (h.2 q hq)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`pg_utf8_hyps`** -/
theorem utH_wp [hS : Kept StaW R] [hB : Kept BuW R] [Has R CelR] [Has R NcR] (zS : ∀ q, StaW q → Z q) (hz : ∀ q, BuW q → Z q) {k : Nat} (k1 : 1 ≤ k) (k5 : k ≤ 5) {e : W} (h : Blt V Z (And2 (And2 R (StaA (l ++ [(tw, e)]))) XoT) Q0 P L s') (ha : a = staR l.length) (h1 : (b, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 117, 116, 102, 56, 95, 104, 121, 112, 115]) [a, nw k, b]) (fun _ s2 => ∃ hw L', (∀ p ∈ L, p ∈ L') ∧ TyD L' hw (utH k E) ∧ Blt V Z (And2 (And2 R (StaA (l ++ [(tw ++ hw, e)]))) XoT) Q0 P L' s2) X s' := by
  have kN : Kept NoW R := hB.no
  unfold Fd; rw [Nm.F_pg_utf8_hyps G.hctx]
  show wp (Nm.l_pg_utf8_hyps C _ _ _) _ _ _
  dsimp only [Nm.l_pg_utf8_hyps, Nm.s_pg_utf8_hyps]
  generalize hw : nw k = kw
  have two : ∀ {x y : W} {L' : List (W × Expr)} {s2 : St σ}, Blt V Z (And2 (And2 R (StaA (l ++ [((tw ++ [x]) ++ [y], e)]))) XoT) Q0 P L' s2 → Blt V Z (And2 (And2 R (StaA (l ++ [(tw ++ [x, y], e)]))) XoT) Q0 P L' s2 := fun {x y _ _} h => by
    rw [List.append_assoc] at h; exact h
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · obtain rfl : kw = 1 := hw.symm
    cl2
    bnd 127 E (nlit 127)
    exact pure_seqQ (wp_pure ⟨_, _, fun p hp => by mm; exact hp, TyD.cons (T := leE E (nlit 127)) (by mm) .nil, h⟩)
  · obtain rfl : kw = 2 := hw.symm
    cl2
    bnd 128 (nlit 128) E
    bnd 2047 E (nlit 2047)
    exact pure_seqQ (wp_pure ⟨_, _, fun p hp => by mm; exact hp, TyD.cons (T := leE (nlit 128) E) (by mm) (TyD.cons (T := leE E (nlit 2047)) (by mm) .nil), two h⟩)
  · obtain rfl : kw = 3 := hw.symm
    cl2
    bnd 2048 (nlit 2048) E
    bnd 55295 E (nlit 55295)
    exact pure_seqQ (wp_pure ⟨_, _, fun p hp => by mm; exact hp, TyD.cons (T := leE (nlit 2048) E) (by mm) (TyD.cons (T := leE E (nlit 55295)) (by mm) .nil), two h⟩)
  · obtain rfl : kw = 4 := hw.symm
    cl2
    bnd 57344 (nlit 57344) E
    bnd 65535 E (nlit 65535)
    exact pure_seqQ (wp_pure ⟨_, _, fun p hp => by mm; exact hp, TyD.cons (T := leE (nlit 57344) E) (by mm) (TyD.cons (T := leE E (nlit 65535)) (by mm) .nil), two h⟩)
  · obtain rfl : kw = 5 := hw.symm
    cl2
    bnd 65536 (nlit 65536) E
    bnd 1114111 E (nlit 1114111)
    exact pure_seqQ (wp_pure ⟨_, _, fun p hp => by mm; exact hp, TyD.cons (T := leE (nlit 65536) E) (by mm) (TyD.cons (T := leE E (nlit 1114111)) (by mm) .nil), two h⟩)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.utB_wp
#print axioms ConPanqueque.Lift.Front.utH_wp
