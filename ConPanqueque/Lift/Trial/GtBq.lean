import ConPanqueque.Lift.Trial.GtBy

/-!
# Trial: a byte operation

The guard, the type and the recurrences of `ByteArray.size`, `ByteArray.getAsNat!` and `UInt8.ofNat` (`which` = 0, 1, 2), in the model; the builders of the byte lists.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open ConLeche.Model (defnC EqsSem)
open NM.L2 (State Atoms CtOK' kindOf)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The operations -/

def byN : Nat → Name | 0 => byteArraySizeName | 1 => byteArrayGetAsNatName | _ => uint8OfNatName
/-- The code of the type. -/
def byC : Nat → Nat | 0 => 17 | 1 => 18 | _ => 10

abbrev u8 : Expr := .const uint8Name []
abbrev l8 : Expr := .app (.const listName [.zero]) u8
abbrev bx : Expr := .fvar 0 u8
abbrev bl : Expr := .fvar 1 l8
abbrev bi : Expr := .fvar 2 nT

/-- The equations. -/
def byR (v : Expr) : Nat → List (Nat × List Expr × Expr × Expr)
  | 0 => [(0, [], .app v (byteArrayOfList byteListNil), nz), (0, [u8, l8], .app v (byteArrayOfList (byteListCons bx bl)), ns (.app v (byteArrayOfList bl)))]
  | 1 => [(2, [nT], ap2 v (byteArrayOfList byteListNil) bi, nz), (0, [u8, l8, nT], ap2 v (byteArrayOfList (byteListCons bx bl)) (ns bi), ap2 v (byteArrayOfList bl) bi),
      (0, [u8, l8], ap2 v (byteArrayOfList (byteListCons bx bl)) nz, byteNat bx)]
  | _ => [(2, [nT], byteNat (.app v bi), ap2 (.const natModName []) bi (.lit (.natVal 256)))]

theorem byR_eq (v : Expr) : ∀ i, i < 3 → (byteOpEquations 0 (byN i)).map (fun eq => (Expr.substConst0 (byN i) v eq.1, Expr.substConst0 (byN i) v eq.2)) = (byR v i).map fun q => (q.2.2.1, q.2.2.2) := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

theorem byR_leaf (v : Expr) (i : Nat) (hi : i < 3) : ∀ q ∈ byR v i, ∀ k (hk : k < q.2.1.length), (q.1 + k, q.2.1[k]) ∈ q.2.2.1.fvarLeaves ∨ (q.1 + k, q.2.1[k]) ∈ q.2.2.2.fvarLeaves := by
  intro q hq k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp only [byR, List.mem_cons, List.not_mem_nil, or_false] at hq
  · rcases hq with rfl | rfl <;> simp only [List.length_cons, List.length_nil] at hk <;> rcases k with _ | _ | k <;>
      first | omega | simp [Expr.fvarLeaves, byteArrayOfList, byteListCons]
  · rcases hq with rfl | rfl | rfl <;> simp only [List.length_cons, List.length_nil] at hk <;> rcases k with _ | _ | _ | k <;>
      first | omega | simp [Expr.fvarLeaves, byteArrayOfList, byteListCons]
  · subst hq
    simp only [List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    simp [Expr.fvarLeaves, byteNat]

universe w
theorem byR_sem {V : Type w} [ConLeche.SetTheory V] {M : Name → List Nat → V} {v : Expr} {i : Nat} (hi : i < 3) (h : EqLs M (byR v i)) (φ : Name → Nat) :
    EqsSem M φ 3 ((byteOpEquations 0 (byN i)).map fun eq => (Expr.substConst0 (byN i) v eq.1, Expr.substConst0 (byN i) v eq.2)) := by
  rw [byR_eq v i hi]
  intro eq he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
  exact (h q hq).sem (byR_leaf v i hi q hq) φ

/-- What the guard finds before the operation is stored. -/
structure ByG (env : Env) (i n : Nat) (T : Expr) : Prop where
  sup2 : i = 2 → natLitSupported env = true ∧ StOk env 1 0 uint8Name ∧ (env.find? natModName).isSome = true
  sup : i ≠ 2 → byteArraySupported env = true
  has : i ≠ 0 → (env.find? bitVecName).isSome = true ∧ (env.find? finName).isSome = true ∧ byteTowerOk env = true
  nl : n = 0
  ty : T = shE .anonymous (byC i)

theorem byN_ne : ∀ i, i < 3 → byN i ≠ natName ∧ byN i ≠ natZeroName ∧ byN i ≠ natSuccName ∧ byN i ≠ byteArrayName ∧ byN i ≠ byteArrayMkName ∧ byN i ≠ arrayName ∧ byN i ≠ arrayMkName ∧ byN i ≠ uint8Name ∧ byN i ≠ listName ∧
    byN i ≠ listNilName ∧ byN i ≠ listConsName ∧ byN i ≠ bitVecName ∧ byN i ≠ finName ∧ byN i ≠ natModName := by
  have h : ∀ i : Fin 3, byN i.1 ≠ natName ∧ byN i.1 ≠ natZeroName ∧ byN i.1 ≠ natSuccName ∧ byN i.1 ≠ byteArrayName ∧ byN i.1 ≠ byteArrayMkName ∧ byN i.1 ≠ arrayName ∧ byN i.1 ≠ arrayMkName ∧ byN i.1 ≠ uint8Name ∧ byN i.1 ≠ listName ∧
    byN i.1 ≠ listNilName ∧ byN i.1 ≠ listConsName ∧ byN i.1 ≠ bitVecName ∧ byN i.1 ≠ finName ∧ byN i.1 ≠ natModName := by decide +kernel
  exact fun i hi => h ⟨i, hi⟩

/-- **con-leche's three conditions**, the first two read after the operation is stored. -/
theorem ByG.all {env : Env} {i n : Nat} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} (hi : i < 3) (h : ByG env i n cv.type) (hc : cv.name = byN i) (h0 : cv.levelParams.length = n) :
    byteOpGuard (env.consC (defnC cv value hint)) (byN i) = true ∧ byteOpStoredOk (env.consC (defnC cv value hint)) (byN i) = true ∧ byteOpTowerOk env (byN i) = true := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := byN_ne i hi
  have hn : (defnC cv value hint).name = byN i := hc
  rw [← hn] at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
  have hf : (env.consC (defnC cv value hint)).find? (byN i) = some (.defnInfo cv value hint) := by
    have := find_consC_self (env := env) (c := defnC cv value hint)
    rwa [hn] at this
  have hba : byteArraySupported (env.consC (defnC cv value hint)) = byteArraySupported env := by
    unfold byteArraySupported
    rw [natSup_cons n1 n2 n3, find_consC n4, find_consC n5, find_consC n6, find_consC n7, find_consC n8, find_consC n9, find_consC n10, find_consC n11]
  have h0 : cv.levelParams = [] := List.eq_nil_of_length_eq_zero (h0.trans h.nl)
  have hT := h.ty
  have c1 : byteArrayGetAsNatName ≠ byteArraySizeName := by decide
  have c2 : uint8OfNatName ≠ byteArraySizeName := by decide
  have c3 : uint8OfNatName ≠ byteArrayGetAsNatName := by decide
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · unfold byteOpGuard
    rcases this with rfl | rfl | rfl
    · show (if byteArraySizeName = byteArraySizeName then _ else _) = true
      rw [ite_eq_left rfl, hba]; exact h.sup (by decide)
    · show (if byteArrayGetAsNatName = byteArraySizeName then _ else if byteArrayGetAsNatName = byteArrayGetAsNatName then _ else _) = true
      rw [ite_eq_right c1, ite_eq_left rfl, hba, find_consC n12, find_consC n13, h.sup (by decide), (h.has (by decide)).1, (h.has (by decide)).2.1]; rfl
    · show (if uint8OfNatName = byteArraySizeName then _ else if uint8OfNatName = byteArrayGetAsNatName then _ else _) = true
      obtain ⟨s1, s2, s3⟩ := h.sup2 rfl
      rw [ite_eq_right c2, ite_eq_right c3, natSup_cons n1 n2 n3, find_consC n8, find_consC n12, find_consC n13, find_consC n14, s1, s2.uint8, s3, (h.has (by decide)).1, (h.has (by decide)).2.1]; rfl
  · unfold byteOpStoredOk
    rw [hf]
    simp only [h0, List.isEmpty_nil, Bool.true_and]
    unfold byteOpTyPinned byteOpTy
    rw [hT]
    rcases this with rfl | rfl | rfl
    · show (_ == (if byteArraySizeName = byteArraySizeName then _ else _)) = true
      rw [ite_eq_left rfl]; exact beq_self_eq_true _
    · show (_ == (if byteArrayGetAsNatName = byteArraySizeName then _ else if byteArrayGetAsNatName = byteArrayGetAsNatName then _ else _)) = true
      rw [ite_eq_right c1, ite_eq_left rfl]; exact beq_self_eq_true _
    · show (_ == (if uint8OfNatName = byteArraySizeName then _ else if uint8OfNatName = byteArrayGetAsNatName then _ else _)) = true
      rw [ite_eq_right c2, ite_eq_right c3]; exact beq_self_eq_true _
  · unfold byteOpTowerOk
    rcases this with rfl | rfl | rfl
    · show (byteArraySizeName == byteArraySizeName || _) = true
      rw [beq_self_eq_true]; rfl
    · rw [(h.has (by decide)).2.2, Bool.or_true]
    · rw [(h.has (by decide)).2.2, Bool.or_true]

section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d l r : W} {F T E Y : Expr} {u : Level}

/-! ### The builders -/

set_option maxRecDepth 8000 in
theorem pg_list0_wp [Kept BuW R] [Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 108, 105, 115, 116, 48]) [a]) (fun w s2 => Blt V Z R Q0 P ((w, .app (.const listName [.zero]) E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_list0 G.hctx]
  show wp (Nm.l_pg_list0 C _) _ _ _
  dsimp only [Nm.l_pg_list0, Nm.s_pg_list0]
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477472) (n := listName) (by decide)
  have h := h.lv0
  refine wp_ev i2 (wp_retS (callT (pn_c1_wp' (u := .zero) hz e i1 h.dec) fun w s2 h => wp_popS ?_))
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.app (.head _) (.tail _ h1)) fun w s2 h => wp_pure ((h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp))).re fun _ _ q => q.1)

set_option maxRecDepth 8000 in
theorem pg_bnil_wp [Kept BuW R] [Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') :
    wp (Fd C Nm.prog (nm [112, 103, 95, 98, 110, 105, 108]) []) (fun w s2 => Blt V Z R Q0 P ((w, byteListNil) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_bnil G.hctx]
  show wp (Nm.l_pg_bnil C) _ _ _
  dsimp only [Nm.l_pg_bnil, Nm.s_pg_bnil]
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477480) (n := listNilName) (by decide)
  have h := h.lv0
  refine wp_ev i2 (wp_retS (callT (pn_c1_wp' (u := .zero) hz e i1 h.dec) fun w s2 h => wp_popS ?_))
  bd (pn_cc_wp (n := uint8Name) (by decide) h.dec)
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.app (.tail _ (.head _)) (.head _)) fun w s2 h => wp_pure ((h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ (.tail _ hp)))).re fun _ _ q => q.1)

set_option maxRecDepth 8000 in
theorem pg_bcons_wp [Kept BuW R] [Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) (h2 : (b, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 98, 99, 111, 110, 115]) [a, b]) (fun w s2 => Blt V Z R Q0 P ((w, byteListCons E F) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_bcons G.hctx]
  show wp (Nm.l_pg_bcons C _ _) _ _ _
  dsimp only [Nm.l_pg_bcons, Nm.s_pg_bcons]
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477488) (n := listConsName) (by decide)
  have h := h.lv0
  refine wp_ev i2 (wp_retS (callT (pn_c1_wp' (u := .zero) hz e i1 h.dec) fun w s2 h => wp_popS ?_))
  bd (pn_cc_wp (n := uint8Name) (by decide) h.dec)
  exact callT (pn_app3_wp h.dec (.tail _ (.head _)) (.head _) (.tail _ (.tail _ h1)) (.tail _ (.tail _ h2))) fun w s2 h => wp_pure ((h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ (.tail _ hp)))).re fun _ _ q => q.1)

set_option maxRecDepth 8000 in
theorem pg_ba_wp [Kept BuW R] [Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 98, 97]) [a]) (fun w s2 => Blt V Z R Q0 P ((w, byteArrayOfList E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_ba G.hctx]
  show wp (Nm.l_pg_ba C _) _ _ _
  dsimp only [Nm.l_pg_ba, Nm.s_pg_ba]
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477448) (n := arrayMkName) (by decide)
  have h := h.lv0
  refine wp_ev i2 (wp_retS (callT (pn_c1_wp' (u := .zero) hz e i1 h.dec) fun w s2 h => wp_popS ?_))
  bd (pn_cc_wp (n := uint8Name) (by decide) h.dec)
  bd (pn_app2_wp h.dec (.tail _ (.head _)) (.head _) (.tail _ (.tail _ h1)))
  bd (pn_cc_wp (n := byteArrayMkName) (by decide) h.dec)
  rw [Fd_ndmk G.hctx]
  exact callT (h.dec.app (.head _) (.tail _ (.head _))) fun w s2 h => wp_pure ((h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp)))))).re fun _ _ q => q.1)

/-- A projection. -/
theorem pn_proj_wp [Kept NoW R] (h : Blt V Z R Q0 P L s') {k : Nat} {n : Name} (hk : k < 2 ^ 27) (e : Q0.fs.atoms.name k = n) (h1 : (b, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 110, 95, 112, 114, 111, 106]) [nw k, 0, b]) (fun w s2 => Blt V Z R Q0 P ((w, .proj n 0 E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pn_proj G.hctx]
  show wp (Nm.l_pn_proj C _ _ _) _ _ _
  dsimp only [Nm.l_pn_proj, Nm.s_pn_proj]
  rw [Fd_ndmk G.hctx, ← e]; exact retT (h.dec.proj (i := 0) hk (by decide) h1)

set_option maxRecDepth 8000 in
/-- `pg_bytenat`, `pg_charcode`. -/
theorem pg_bytenat_wp [Kept NoW R] [Has R CelR] (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 98, 121, 116, 101, 110, 97, 116]) [a]) (fun w s2 => Blt V Z R Q0 P ((w, byteNat E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_bytenat G.hctx]
  show wp (Nm.l_pg_bytenat C _) _ _ _
  dsimp only [Nm.l_pg_bytenat, Nm.s_pg_bytenat]
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477456) (n := uint8Name) (by decide)
  refine wp_ev i2 (wp_retS (callT (pn_proj_wp h.dec i1 e h1) fun w s2 h => ?_))
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 300647710792) (n := bitVecName) (by decide)
  refine wp_ev i2 (wp_popS (wp_seqS (callT (pn_proj_wp h.dec i1 e (.head _)) fun w s2 h => wp_pure ?_)))
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 300647710800) (n := finName) (by decide)
  refine wp_ev i2 ?_
  exact callT (pn_proj_wp h.dec i1 e (.head _)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ (.tail _ hp))))

set_option maxRecDepth 8000 in
theorem pg_charcode_wp [Kept NoW R] [Has R CelR] (h : Blt V Z R Q0 P L s') (h1 : (a, E) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 99, 104, 97, 114, 99, 111, 100, 101]) [a]) (fun w s2 => Blt V Z R Q0 P ((w, charCode E) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_charcode G.hctx]
  show wp (Nm.l_pg_charcode C _) _ _ _
  dsimp only [Nm.l_pg_charcode, Nm.s_pg_charcode]
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477496) (n := charName) (by decide)
  refine wp_ev i2 (wp_retS (callT (pn_proj_wp h.dec i1 e h1) fun w s2 h => ?_))
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 300647710808) (n := uint32Name) (by decide)
  refine wp_ev i2 (wp_popS (wp_seqS (callT (pn_proj_wp h.dec i1 e (.head _)) fun w s2 h => wp_pure ?_)))
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 300647710792) (n := bitVecName) (by decide)
  refine wp_ev i2 (wp_seqS (callT (pn_proj_wp h.dec i1 e (.head _)) fun w s2 h => wp_pure ?_))
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 300647710800) (n := finName) (by decide)
  refine wp_ev i2 ?_
  exact callT (pn_proj_wp h.dec i1 e (.head _)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ (.tail _ (.tail _ hp)))))
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.byR_sem
#print axioms ConPanqueque.Lift.Front.ByG.all
#print axioms ConPanqueque.Lift.Front.pg_charcode_wp
