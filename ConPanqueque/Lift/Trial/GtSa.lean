import ConPanqueque.Lift.Trial.GtBr
import ConPanqueque.Lift.Trial.GtCe

/-!
# Trial: the array of the certificates' statements

`StaA l`: the array holds the rows `l`, each the types of the variables and the equation.  `pg_st_new` adds a row (`st_new_wp`), `pg_st_ty` one type to the last row (`st_ty_wp`), and the store that follows it the equation (`st_eq_wp`).  `StD`: what the rows stand for.  Then the builders of equations.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem nwLe {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : nw a ≤ nw b ↔ a ≤ b := by rw [BitVec.le_def, nw_toNat ha, nw_toNat hb]
theorem nwLt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : nw a < nw b ↔ a < b := by rw [BitVec.lt_def, nw_toNat ha, nw_toNat hb]

/-! ### The words -/

/-- The array and its counter. -/
def StaW (q : W) : Prop := q.toNat = 68719478896 ∨ (300647972864 ≤ q.toNat ∧ q.toNat < 300647973888)

/-- Row `j`. -/
abbrev staR (j : Nat) : W := 300647972864 + nw j <<< (6 : Nat)

theorem staR_nat {j : Nat} (h : j ≤ 16) : (staR j).toNat = 300647972864 + 64 * j := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat (by omega), show (300647972864 : W).toNat = 300647972864 from rfl]; omega
theorem staR4 {j : Nat} (h : j ≤ 16) : (staR j + 4).toNat = 300647972864 + 64 * j + 4 := by
  rw [BitVec.toNat_add, staR_nat h, show (4 : W).toNat = 4 from rfl]; omega
theorem staR8 {j k : Nat} (h : j ≤ 16) (hk : k ≤ 14) : (slot4 (staR j + 8) k).toNat = 300647972864 + 64 * j + 8 + 4 * k := by
  have e : (staR j + 8).toNat = 300647972864 + 64 * j + 8 := by rw [BitVec.toNat_add, staR_nat h, show (8 : W).toNat = 8 from rfl]; omega
  rw [slot4_toNat (n := 14) (by omega) hk, e]

/-- What a row holds. -/
structure StaRow (C : Ctx) (m : W → W) (j : Nat) (q : List W × W) : Prop where
  le : q.1.length ≤ 14
  n : ld32 C m (staR j) = some (nw q.1.length)
  c : ld32 C m (staR j + 4) = some q.2
  t : ∀ k x, q.1[k]? = some x → ld32 C m (slot4 (staR j + 8) k) = some x

/-- The memory holds the rows. -/
structure StaM (C : Ctx) (m : W → W) (l : List (List W × W)) : Prop where
  le : l.length ≤ 16
  n : ld64 C m 68719478896 = some (nw l.length)
  row : ∀ j q, l[j]? = some q → StaRow C m j q

theorem StaRow.congr {m m' : W → W} {j : Nat} {q : List W × W} (h : StaRow C m j q) (hj : j < 16) (e : ∀ a : W, 300647972864 + 64 * j ≤ a.toNat → a.toNat < 300647972864 + 64 * j + 64 → m' a = m a) : StaRow C m' j q := by
  have a0 := staR_nat (j := j) (by omega)
  have a4 := staR4 (j := j) (by omega)
  refine ⟨h.le, (ld32_congr (by omega) (e _ ?_ ?_)).trans h.n, (ld32_congr (by omega) (e _ ?_ ?_)).trans h.c, fun k x hx => ?_⟩
  · rw [align8_toNat]; omega
  · rw [align8_toNat]; omega
  · rw [align8_toNat]; omega
  · rw [align8_toNat]; omega
  · have hk := (List.getElem?_eq_some_iff.mp hx).1
    have := h.le
    have a8 := staR8 (j := j) (k := k) (by omega) (by omega)
    exact (ld32_congr (by omega) (e _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))).trans (h.t k x hx)

theorem StaM.congr {m m' : W → W} {l : List (List W × W)} (h : StaM C m l) (e : ∀ a, StaW a → m' a = m a) : StaM C m' l :=
  ⟨h.le, (ld64_congr' (e _ (.inl rfl))).trans h.n, fun j q hq => by
    have hj := (List.getElem?_eq_some_iff.mp hq).1
    have := h.le
    exact (h.row j q hq).congr (by omega) fun a h1 h2 => e a (.inr (by omega))⟩

/-- **Another last row.** -/
theorem StaM.upd {m m' : W → W} {l : List (List W × W)} {q q' : List W × W} (h : StaM C m (l ++ [q])) (e : ∀ a : W, ¬ (300647972864 + 64 * l.length ≤ a.toNat ∧ a.toNat < 300647972864 + 64 * l.length + 64) → m' a = m a) (hr : StaRow C m' l.length q') : StaM C m' (l ++ [q']) := by
  have hl := h.le
  rw [List.length_append, List.length_singleton] at hl
  refine ⟨by simpa using hl, ?_, fun j r hj => ?_⟩
  · have := h.n
    rw [List.length_append, List.length_singleton] at this ⊢
    exact (ld64_congr' (e _ (by rw [show (68719478896 : W).toNat = 68719478896 from rfl]; omega))).trans this
  · by_cases c : j < l.length
    · rw [List.getElem?_append_left c] at hj
      exact (h.row j r (by rw [List.getElem?_append_left c]; exact hj)).congr (by omega) fun a h1 h2 => e a (by omega)
    · have h1 := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_append, List.length_singleton] at h1
      obtain rfl : j = l.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
      obtain rfl : q' = r := Option.some.inj hj
      exact hr

theorem StaM.last {m : W → W} {l : List (List W × W)} {q : List W × W} (h : StaM C m (l ++ [q])) : StaRow C m l.length q := h.row _ _ (by simp)

universe w
section
variable {G : Gx σ C X} {g : State} {s s' : St σ} {V : Type w} [ConLeche.SetTheory V] {Z : W → Prop} {R : ∀ (g : State) (s : St σ), Bst G g s → Prop} {Q0 : Bst G g s} {P : ConLeche.Model.EnvModel V G.env → Prop}
  {L : List (W × Expr)} {a b c d : W} {F T E Y : Expr} {u : Level} {l : List (List W × W)} {tw : List W}

theorem StaW.out {q : W} (h : StaW q) : ¬ QuW q ∧ ¬ XoO q ∧ AreaG q ∧ GtW q := by
  rcases h with h | h
  · refine ⟨fun x => ?_, fun x => by have := ownXO x; omega, by unfold AreaG; omega, .inl (by unfold RkW; omega)⟩
    unfold QuW at x
    rcases x with x | x | x | x | x
    · have x := x.1; unfold NW at x; omega
    · have := x.num'; omega
    · omega
    · omega
    · omega
  · have := pin_out (q := q) (by omega) (by omega)
    exact ⟨this.1, fun x => by have := ownXO x; omega, this.2.2, .inl (by unfold RkW; omega)⟩

/-- **The array.** -/
def StaA (l : List (List W × W)) (g : State) (s : St σ) (_ : Bst G g s) : Prop := StaM C s.mem l

theorem StaA.kept {Z : W → Prop} (hz : ∀ q, Z q → ¬ StaW q) : Kept Z (StaA (G := G) l) :=
  ⟨fun _ _ h hr => StaM.congr hr fun q hq => h.mem q hq.out.1 (fun x => hz q x hq) hq.out.2.2.1⟩

instance : Kept NoW (StaA (G := G) l) := StaA.kept fun _ x => x.elim
instance : Kept BuW (StaA (G := G) l) := StaA.kept fun q x y => by unfold BuW at x; unfold StaW at y; omega
instance : Kept StaW (XoT (G := G)) := XoT.kept fun _ x => x.out.2.1

theorem Blt.stm {R' : ∀ (g : State) (s : St σ), Bst G g s → Prop} [hH : Has R' (StaA l)] (h : Blt V Z R' Q0 P L s') : StaM C s'.mem l := by
  obtain ⟨_, _, Q, -, -, hr, -⟩ := h; exact hH.has Q hr

/-- A step in the array. -/
theorem Blt.sta [hK : Kept StaW R] {R1 : ∀ (g : State) (s : St σ), Bst G g s → Prop} (hz : ∀ q, StaW q → Z q) (h : Blt V Z (And2 (And2 R R1) XoT) Q0 P L s') {m' : W → W} (hs : ∀ q, ¬ StaW q → m' q = s'.mem q) {l' : List (List W × W)} (hn : StaM C m' l') :
    Blt V Z (And2 (And2 R (StaA l')) XoT) Q0 P L { s' with mem := m' } := by
  obtain ⟨g1, sg, Q, hq, h1, ⟨⟨r1, -⟩, r3⟩, h2⟩ := h
  obtain ⟨Q', q1, -, -⟩ := Q.scr (Z := StaW) (s' := { s' with mem := m' }) (.refl _) hs fun q hq => hq.out.2.2.2
  exact ⟨g1, sg, Q', hq, h1.trans (q1.mono hz), ⟨⟨hK.keep _ _ q1 r1, hn⟩, (inferInstance : Kept StaW (XoT (G := G))).keep _ _ q1 r3⟩, fun p hp => q1.den _ _ (h2 p hp)⟩

theorem sta_dom (G : Gx σ C X) {q : W} (h : StaW q) (h8 : q.toNat % 8 = 0) : C.dom q = true := G.hA q h8 (by unfold StaW at h; omega) (by unfold StaW at h; omega)

/-- **The empty array.** -/
theorem Blt.sta0 [hK : Kept StaW R] (hz : ∀ q, StaW q → Z q) (h : Blt V Z (And2 R XoT) Q0 P L s') : ∃ m', st64 C s'.mem 68719478896 0 = some m' ∧ Blt V Z (And2 (And2 R (StaA [])) XoT) Q0 P L { s' with mem := m' } := by
  have h : Blt V Z (And2 (And2 R NoR) XoT) Q0 P L s' := h.re fun _ _ q => ⟨⟨q.1, trivial⟩, q.2⟩
  have d := sta_dom G (q := 68719478896) (.inl rfl) (by decide)
  refine ⟨_, st64_dom d, h.sta hz (fun q hq => upd1_ne _ _ fun x => hq (by subst x; exact .inl rfl)) ⟨by decide, ?_, fun j q hj => by simp at hj⟩⟩
  rw [ld64_dom d, upd1_self]; rfl

set_option maxRecDepth 8000 in
/-- **`pg_st_new`**: one more row. -/
theorem st_new_wp [hK : Kept StaW R] (hz : ∀ q, StaW q → Z q) (h : Blt V Z (And2 (And2 R (StaA l)) XoT) Q0 P L s') :
    wp (Nm.l_pg_st_new C) (fun w s2 => w = staR l.length ∧ Blt V Z (And2 (And2 R (StaA (l ++ [([], 0)]))) XoT) Q0 P L s2) X s' := by
  dsimp only [Nm.l_pg_st_new, Nm.s_pg_st_new]
  have M := h.stm (l := l)
  have hl := M.le
  refine wp_ev M.n (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => ?_)
  have hl : l.length < 16 := by
    rw [show (16 : W) = nw 16 from rfl, nwLe (by decide) (by omega)] at q; omega
  have a0 := staR_nat (j := l.length) (by omega)
  have a4 := staR4 (j := l.length) (by omega)
  have b0 := align8_toNat (staR l.length)
  have b4 := align8_toNat (staR l.length + 4)
  have c0 : (68719478896 : W).toNat = 68719478896 := rfl
  have d := sta_dom G (q := 68719478896) (.inl rfl) (by decide)
  refine wp_upd (st64_dom d) ?_
  obtain ⟨m2, e2, f1, f2, f3⟩ := st32_frame (C := C) (m := upd1 s'.mem 68719478896 (nw l.length + 1)) (a := staR l.length) 0 (by omega) (sta_dom G (.inr (by omega)) (by omega))
  refine wp_upd e2 ?_
  obtain ⟨m3, e3, k1, k2, k3⟩ := st32_frame (C := C) (m := m2) (a := staR l.length + 4) 0 (by omega) (sta_dom G (.inr (by omega)) (by omega))
  refine wp_upd e3 (wp_pure ⟨rfl, ?_⟩)
  have out : ∀ q : W, q ≠ 68719478896 → ¬ (300647972864 + 64 * l.length ≤ q.toNat ∧ q.toNat < 300647972864 + 64 * l.length + 64) → m3 q = s'.mem q := fun q h1 h2 => by
    rw [k3 q (fun x => h2 (by subst x; omega)), f3 q (fun x => h2 (by subst x; omega)), upd1_ne _ _ h1]
  refine Blt.sta (s' := s') hz h (fun q hq => out q (fun x => hq (by subst x; exact .inl rfl)) fun x => hq (.inr (by omega))) ⟨by simp; omega, ?_, fun j r hj => ?_⟩
  · rw [ld64_dom d, k3 _ (fun x => by rw [x] at c0; omega), f3 _ (fun x => by rw [x] at c0; omega), upd1_self, List.length_append, List.length_singleton]
    exact congrArg some (nw_add l.length 1)
  · by_cases c : j < l.length
    · rw [List.getElem?_append_left c] at hj
      exact (M.row j r hj).congr (by omega) fun a h1 h2 => out a (fun x => by subst x; omega) (by omega)
    · have h1 := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_append, List.length_singleton] at h1
      obtain rfl : j = l.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
      obtain rfl : (([] : List W), (0 : W)) = r := Option.some.inj hj
      refine ⟨by decide, ?_, k1.trans (by rw [lo32_small (by decide)]), fun k x hx => by simp at hx⟩
      rw [k2 _ (by omega) (fun x => by rw [x] at a0; omega), f1, lo32_small (by decide)]; rfl

set_option maxRecDepth 8000 in
/-- **`pg_st_ty`**: one more type in the last row. -/
theorem st_ty_wp [hK : Kept StaW R] (hz : ∀ q, StaW q → Z q) {e : W} (h : Blt V Z (And2 (And2 R (StaA (l ++ [(tw, e)]))) XoT) Q0 P L s') (ha : a = staR l.length) (hb : (b, E) ∈ L) :
    wp (Nm.l_pg_st_ty C a b) (fun _ s2 => Blt V Z (And2 (And2 R (StaA (l ++ [(tw ++ [b], e)]))) XoT) Q0 P L s2) X s' := by
  subst ha
  dsimp only [Nm.l_pg_st_ty, Nm.s_pg_st_ty]
  have M := h.stm (l := l ++ [(tw, e)])
  have hl := M.le
  rw [List.length_append, List.length_singleton] at hl
  have r := M.last
  have rl : tw.length ≤ 14 := r.le
  have rn : ld32 C s'.mem (staR l.length) = some (nw tw.length) := r.n
  have rc : ld32 C s'.mem (staR l.length + 4) = some e := r.c
  have rt : ∀ k x, tw[k]? = some x → ld32 C s'.mem (slot4 (staR l.length + 8) k) = some x := r.t
  refine wp_ev rn (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => ?_)
  have ht : tw.length < 14 := by
    rw [show (14 : W) = nw 14 from rfl, nwLe (by decide) (by omega)] at q; omega
  have a0 := staR_nat (j := l.length) (by omega)
  have a4 := staR4 (j := l.length) (by omega)
  have a8 := fun k (hk : k ≤ 14) => staR8 (j := l.length) (k := k) (by omega) hk
  have a9 := a8 tw.length rl
  have b0 := align8_toNat (staR l.length)
  have b8 := align8_toNat (slot4 (staR l.length + 8) tw.length)
  obtain ⟨m2, e2, f1, f2, f3⟩ := st32_frame (C := C) (m := s'.mem) (a := slot4 (staR l.length + 8) tw.length) b (by omega) (sta_dom G (.inr (by omega)) (by omega))
  refine wp_upd (by rw [slot4_shl]; exact e2) ?_
  obtain ⟨m3, e3, k1, k2, k3⟩ := st32_frame (C := C) (m := m2) (a := staR l.length) (nw tw.length + 1) (by omega) (sta_dom G (.inr (by omega)) (by omega))
  refine wp_upd e3 (wp_pure ?_)
  have out : ∀ q : W, ¬ (300647972864 + 64 * l.length ≤ q.toNat ∧ q.toNat < 300647972864 + 64 * l.length + 64) → m3 q = s'.mem q := fun q h2 => by
    rw [k3 q (fun x => h2 (by subst x; omega)), f3 q (fun x => h2 (by subst x; omega))]
  refine Blt.sta (s' := s') hz h (fun q hq => out q fun x => hq (.inr (by omega))) (M.upd out ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, fun k x hx => ?_⟩)
  · rw [k1, show nw tw.length + 1 = nw (tw.length + 1) from nw_add tw.length 1, lo32_small (by rw [nw_toNat (by omega)]; omega)]
    simp only [List.length_append, List.length_singleton]
  · rw [k2 _ (by omega) (fun x => by rw [x] at a4; omega), f2 _ (by omega) (fun x => by rw [x] at a4; omega)]; exact rc
  · have hx : (tw ++ [b])[k]? = some x := hx
    have h1 := (List.getElem?_eq_some_iff.mp hx).1
    rw [List.length_append, List.length_singleton] at h1
    have ak := a8 k (by omega)
    rw [k2 _ (by omega) (fun x => by rw [x] at ak; omega)]
    by_cases c : k < tw.length
    · rw [List.getElem?_append_left c] at hx
      rw [f2 _ (by omega) (fun x => by rw [x] at ak; omega)]; exact rt k x hx
    · obtain rfl : k = tw.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hx
      obtain rfl : b = x := Option.some.inj hx
      rw [f1, lo32_small (h.lt hb)]

set_option maxRecDepth 8000 in
/-- **The equation of the last row.** -/
theorem Blt.staE [hK : Kept StaW R] (hz : ∀ q, StaW q → Z q) {e : W} (h : Blt V Z (And2 (And2 R (StaA (l ++ [(tw, e)]))) XoT) Q0 P L s') (ha : a = staR l.length) (hb : (b, E) ∈ L) :
    ∃ m', st32 C s'.mem (a + 4) b = some m' ∧ Blt V Z (And2 (And2 R (StaA (l ++ [(tw, b)]))) XoT) Q0 P L { s' with mem := m' } := by
  subst ha
  have M := h.stm (l := l ++ [(tw, e)])
  have hl := M.le
  rw [List.length_append, List.length_singleton] at hl
  have r := M.last
  have rl : tw.length ≤ 14 := r.le
  have a0 := staR_nat (j := l.length) (by omega)
  have a4 := staR4 (j := l.length) (by omega)
  have b4 := align8_toNat (staR l.length + 4)
  obtain ⟨m2, e2, f1, f2, f3⟩ := st32_frame (C := C) (m := s'.mem) (a := staR l.length + 4) b (by omega) (sta_dom G (.inr (by omega)) (by omega))
  have out : ∀ q : W, ¬ (300647972864 + 64 * l.length ≤ q.toNat ∧ q.toNat < 300647972864 + 64 * l.length + 64) → m2 q = s'.mem q := fun q h2 => f3 q (fun x => h2 (by subst x; omega))
  refine ⟨m2, e2, h.sta hz (fun q hq => out q fun x => hq (.inr (by omega))) (M.upd out ⟨rl, ?_, ?_, fun k x hx => ?_⟩)⟩
  · rw [f2 _ (by omega) (fun x => by rw [x] at a0; omega)]; exact r.n
  · rw [f1, lo32_small (h.lt hb)]
  · have hx : tw[k]? = some x := hx
    have hk := (List.getElem?_eq_some_iff.mp hx).1
    have ak := staR8 (j := l.length) (k := k) (by omega) (by omega)
    rw [f2 _ (by omega) (fun x => by rw [x] at ak; omega)]; exact r.t k x hx

/-! ### What the rows stand for -/

/-- The words `tw` are nodes of the types `tys`. -/
def TyD (L : List (W × Expr)) (tw : List W) (tys : List Expr) : Prop := tw.length = tys.length ∧ ∀ p ∈ tw.zip tys, p ∈ L
/-- The rows `l` are the statements `sts`. -/
def StD (L : List (W × Expr)) (l : List (List W × W)) (sts : List (List Expr × Expr)) : Prop := l.length = sts.length ∧ ∀ p ∈ l.zip sts, TyD L p.1.1 p.2.1 ∧ (p.1.2, p.2.2) ∈ L

theorem TyD.nil : TyD L [] [] := ⟨rfl, fun _ h => nomatch h⟩
theorem TyD.cons {tys : List Expr} (h : (a, T) ∈ L) (hr : TyD L tw tys) : TyD L (a :: tw) (T :: tys) := ⟨congrArg (· + 1) hr.1, fun p hp => by
  rw [List.zip_cons_cons] at hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hr.2 p hp⟩
theorem StD.nil : StD L [] [] := ⟨rfl, fun _ h => nomatch h⟩
theorem StD.cons {tys : List Expr} {sts : List (List Expr × Expr)} (h : TyD L tw tys) (h' : (a, E) ∈ L) (hr : StD L l sts) : StD L ((tw, a) :: l) ((tys, E) :: sts) := ⟨congrArg (· + 1) hr.1, fun p hp => by
  rw [List.zip_cons_cons] at hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨h, h'⟩
  · exact hr.2 p hp⟩

/-! ### The equations -/

set_option maxRecDepth 8000 in
/-- **`pg_eq`** -/
theorem pg_eq_wp [Kept BuW R] [Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') (h1 : (a, T) ∈ L) (h2 : (b, E) ∈ L) (h3 : (c, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 101, 113]) [a, b, c]) (fun w s2 => Blt V Z R Q0 P ((w, .app (.app (.app (.const eqName [.succ .zero]) T) E) F) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_eq G.hctx]
  show wp (Nm.l_pg_eq C _ _ _) _ _ _
  dsimp only [Nm.l_pg_eq, Nm.s_pg_eq]
  refine wp_retS (callT (h.dec.lv0.lvsucc (u := .zero)) fun w s2 h => ?_)
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477992) (n := eqName) (by decide)
  refine wp_ev i2 (wp_popS ?_)
  refine callT (pn_c1_wp' (u := .succ .zero) hz e i1 h.dec) fun w s2 h => wp_popS ?_
  exact callT (pn_app3_wp h.dec (.head _) (.tail _ h1) (.tail _ h2) (.tail _ h3)) fun w s2 h => wp_pure ((h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp))).re fun _ _ q => q.1.1)

set_option maxRecDepth 8000 in
theorem pg_eqB_wp [Kept BuW R] [Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') (h2 : (b, E) ∈ L) (h3 : (c, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 101, 113, 66]) [b, c]) (fun w s2 => Blt V Z R Q0 P ((w, eqB E F) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_eqB G.hctx]
  show wp (Nm.l_pg_eqB C _ _) _ _ _
  dsimp only [Nm.l_pg_eqB, Nm.s_pg_eqB]
  refine wp_retS (callT (pn_cc_wp (n := boolName) (by decide) h.dec) fun w s2 h => wp_popS ?_)
  exact callT (pg_eq_wp hz h.dec (.head _) (.tail _ h2) (.tail _ h3)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp)))

set_option maxRecDepth 8000 in
theorem pg_eqN_wp [Kept BuW R] [Has R CelR] (hz : ∀ q, BuW q → Z q) (h : Blt V Z R Q0 P L s') (h2 : (b, E) ∈ L) (h3 : (c, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 101, 113, 78]) [b, c]) (fun w s2 => Blt V Z R Q0 P ((w, geqN E F) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_eqN G.hctx]
  show wp (Nm.l_pg_eqN C _ _) _ _ _
  dsimp only [Nm.l_pg_eqN, Nm.s_pg_eqN]
  refine wp_retS (callT (pn_cc_wp (n := natName) (by decide) h.dec) fun w s2 h => wp_popS ?_)
  exact callT (pg_eq_wp hz h.dec (.head _) (.tail _ h2) (.tail _ h3)) fun w s2 h => wp_pure (h.sub (mem1 (.head _) fun _ hp => .tail _ (.tail _ hp)))

set_option maxRecDepth 8000 in
theorem pg_ble_wp [Kept NoW R] [Has R CelR] (n : Name) (v : Expr) [Has R (CurR n v)] (hn : natBleName ≠ n) (h : Blt V Z R Q0 P L s') (h1 : (b, E) ∈ L) (h2 : (c, F) ∈ L) :
    wp (Fd C Nm.prog (nm [112, 103, 95, 98, 108, 101]) [b, c]) (fun w s2 => Blt V Z R Q0 P ((w, opE 5 E F) :: L) s2) X s' := by
  unfold Fd; rw [Nm.F_pg_ble G.hctx]
  show wp (Nm.l_pg_ble C _ _) _ _ _
  dsimp only [Nm.l_pg_ble, Nm.s_pg_ble]
  obtain ⟨_, i1, i2, e⟩ := h.cell (a := 68719477312) (n := natBleName) (by decide)
  refine wp_ev i2 (wp_retS (callT (pg_op2_wp' n v hn h.dec i1 e h1 h2) fun w s2 h => wp_pure h))
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.st_ty_wp
#print axioms ConPanqueque.Lift.Front.pg_ble_wp
