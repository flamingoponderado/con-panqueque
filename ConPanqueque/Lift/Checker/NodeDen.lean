import ConPanqueque.Lift.Checker.NodeWord
import ConPanqueque.Lift.Checker.LitStore
import ConPanqueque.Lift.Checker.EngTop

/-!
# the term of a node, read from the memory

`Den C m A B N t`: the rows of the node store say that the node `N` is the term `t`; every node of it is below `B`, a child below its parent.  Unlike `NodeRep` this needs no map of ids and
has the free variables of the record checkers (tag 13).  **`NodeRep.den`**: the nodes of the engine denote their terms.
`OkCol`: a node with `NF_OK` set resolves.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms NEnt NRec absN absNRow NodesOK)

variable {σ : Type}

/-- The fields of a node's row. -/
structure Row (C : Ctx) (m : W → W) (B : Nat) (N : W) (tag : Nat) (a b c : W) : Prop where
  lo : 2 ^ 31 ≤ N.toNat
  hi : N.toNat < 2 ^ 32
  al : N.toNat % 16 = 0
  bd : N.toNat < B
  tg : ld8 C m (N + 12) = some (nw tag)
  a : ld32 C m N = some a
  b : ld32 C m (N + 4) = some b
  c : ld32 C m (N + 8) = some c

/-- **The node `N` is the term `t`.** -/
inductive Den (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) : W → Expr → Prop
  | bvar {N b c : W} {i : Nat} : Row C m B N 1 (nw i) b c → i < 2 ^ 32 → Den C m A B N (.bvar i)
  | sort {N b c : W} {l : Nat} : Row C m B N 2 (nw l) b c → l < 2 ^ 32 → l < A.nl → Den C m A B N (.sort (A.lvl l))
  | const {N x : W} {c ls : Nat} : Row C m B N 3 (nw c) (nw ls) x → c < 2 ^ 27 → ls < 2 ^ 32 → ls < A.nls → Den C m A B N (.const (A.name c) (A.lvls ls))
  | app {N f x h : W} {F X : Expr} : Row C m B N 4 f x h → f.toNat < N.toNat → x.toNat < N.toNat → Den C m A B f F → Den C m A B x X → Den C m A B N (.app F X)
  | lam {N ty b c : W} {T E : Expr} : Row C m B N 5 ty b c → ty.toNat < N.toNat → b.toNat < N.toNat → Den C m A B ty T → Den C m A B b E → Den C m A B N (.lam T E)
  | pi {N ty b c : W} {T E : Expr} : Row C m B N 6 ty b c → ty.toNat < N.toNat → b.toNat < N.toNat → Den C m A B ty T → Den C m A B b E → Den C m A B N (.forallE T E)
  | letE {N ty v b : W} {T V E : Expr} : Row C m B N 7 ty v b → ty.toNat < N.toNat → v.toNat < N.toNat → b.toNat < N.toNat → Den C m A B ty T → Den C m A B v V → Den C m A B b E → Den C m A B N (.letE T V E)
  | lit {N b c : W} {k x : Nat} : Row C m B N (k + 6) (nw x) b c → 2 ≤ k → k ≤ 5 → x < 2 ^ 32 → A.litR k x → Den C m A B N (.lit (A.lit k x))
  | proj {N e : W} {s i : Nat} {E : Expr} : Row C m B N 12 (nw s) e (nw i) → s < 2 ^ 27 → i < 2 ^ 32 → e.toNat < N.toNat → Den C m A B e E → Den C m A B N (.proj (A.name s) i E)
  | fvar {N t c : W} {i : Nat} {T : Expr} : Row C m B N 13 (nw i) t c → i < 2 ^ 32 → t.toNat < N.toNat → Den C m A B t T → Den C m A B N (.fvar i T)

section
variable {C : Ctx} {m m' : W → W} {A A' : Atoms} {B B' : Nat}

theorem Den.row {N : W} {t : Expr} (h : Den C m A B N t) : ∃ tag a b c, Row C m B N tag a b c := by
  cases h <;> exact ⟨_, _, _, _, by assumption⟩

/-- **The term stays** when the rows below `B` stay and the atoms grow. -/
theorem Den.keepA (hA : A.Ext A') (hB : B ≤ B')
    (hr : ∀ N : W, 2 ^ 31 ≤ N.toNat → N.toNat < 2 ^ 32 → N.toNat % 16 = 0 → N.toNat < B → ld8 C m' (N + 12) = ld8 C m (N + 12) ∧
      ld32 C m' (N + 8) = ld32 C m (N + 8) ∧ ld32 C m' N = ld32 C m N ∧
      ld32 C m' (N + 4) = ld32 C m (N + 4)) {N : W} {t : Expr} (h : Den C m A B N t) : Den C m' A' B' N t := by
  have row : ∀ {N : W} {tag a b c}, Row C m B N tag a b c → Row C m' B' N tag a b c := fun r => by
    obtain ⟨e1, e2, e3, e4⟩ := hr _ r.lo r.hi r.al r.bd
    exact ⟨r.lo, r.hi, r.al, Nat.lt_of_lt_of_le r.bd hB, e1.trans r.tg, e3.trans r.a, e4.trans r.b, e2.trans r.c⟩
  induction h with
  | bvar r h => exact .bvar (row r) h
  | sort r h h1 => rw [← hA.lvl _ h1]; exact .sort (row r) h (Nat.lt_of_lt_of_le h1 hA.nl)
  | const r h h1 h2 => rw [← hA.lvls _ h2, ← hA.name]; exact .const (row r) h h1 (Nat.lt_of_lt_of_le h2 hA.nls)
  | app r o1 o2 _ _ i1 i2 => exact .app (row r) o1 o2 i1 i2
  | lam r o1 o2 _ _ i1 i2 => exact .lam (row r) o1 o2 i1 i2
  | pi r o1 o2 _ _ i1 i2 => exact .pi (row r) o1 o2 i1 i2
  | letE r o1 o2 o3 _ _ _ i1 i2 i3 => exact .letE (row r) o1 o2 o3 i1 i2 i3
  | lit r h1 h2 h3 h4 => rw [← (hA.lit _ _ h4).2]; exact .lit (row r) h1 h2 h3 (hA.lit _ _ h4).1
  | proj r h1 h2 o _ i => rw [← hA.name]; exact .proj (row r) h1 h2 o i
  | fvar r h o _ i => exact .fvar (row r) h o i

theorem Den.keep (hA : A.Ext A') (hB : B ≤ B')
    (hr : ∀ N : W, 2 ^ 31 ≤ N.toNat → N.toNat < 2 ^ 32 → N.toNat < B → ld8 C m' (N + 12) = ld8 C m (N + 12) ∧
      ld32 C m' (N + 8) = ld32 C m (N + 8) ∧ ld32 C m' N = ld32 C m N ∧
      ld32 C m' (N + 4) = ld32 C m (N + 4)) {N : W} {t : Expr} (h : Den C m A B N t) : Den C m' A' B' N t :=
  h.keepA hA hB fun N h1 h2 _ h3 => hr N h1 h2 h3

theorem dom_w1 (hD : DomAll C) {N : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2 ^ 32) (h3 : N.toNat % 16 = 0) : C.dom (w1A N) = true ∧ C.dom N = true := by
  have e := w1A_toNat h2
  exact ⟨hD _ (by omega) (by omega) (by omega), hD _ (by omega) (by omega) (by omega)⟩

theorem Den.step (hD : DomAll C) (h : OkStep m m') {N : W} {t : Expr} (hd : Den C m A B N t) : Den C m' A B N t :=
  hd.keepA (.refl _) (Nat.le_refl _) fun _ h1 h2 h3 _ => h.rd h2 h3 (dom_w1 hD h1 h2 h3).1

theorem Den.back (hD : DomAll C) (h : OkStep m m') {N : W} {t : Expr} (hd : Den C m' A B N t) : Den C m A B N t :=
  hd.keepA (.refl _) (Nat.le_refl _) fun _ h1 h2 h3 _ => by
    obtain ⟨e1, e2, e3, e4⟩ := h.rd (C := C) h2 h3 (dom_w1 hD h1 h2 h3).1
    exact ⟨e1.symm, e2.symm, e3.symm, e4.symm⟩

theorem nw_inj32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : nw a = nw b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [nw, BitVec.toNat_ofNat] at this; omega

theorem Row.agree {N : W} {k k' : Nat} {a b c a' b' c' : W} (r : Row C m B N k a b c) (r' : Row C m B N k' a' b' c') (h : k < 2 ^ 32) (h' : k' < 2 ^ 32) :
    k = k' ∧ a = a' ∧ b = b' ∧ c = c' :=
  ⟨nw_inj32 h h' (Option.some.inj (r.tg.symm.trans r'.tg)), Option.some.inj (r.a.symm.trans r'.a), Option.some.inj (r.b.symm.trans r'.b),
    Option.some.inj (r.c.symm.trans r'.c)⟩

/-- A row and its term, by tag. -/
inductive View (A : Atoms) (D : W → Expr → Prop) (N a b c : W) : Nat → Expr → Prop
  | bvar {i : Nat} : a = nw i → i < 2 ^ 32 → View A D N a b c 1 (.bvar i)
  | sort {l : Nat} : a = nw l → l < 2 ^ 32 → l < A.nl → View A D N a b c 2 (.sort (A.lvl l))
  | const {k ls : Nat} : a = nw k → b = nw ls → k < 2 ^ 27 → ls < 2 ^ 32 → ls < A.nls → View A D N a b c 3 (.const (A.name k) (A.lvls ls))
  | app {F X : Expr} : a.toNat < N.toNat → b.toNat < N.toNat → D a F → D b X → View A D N a b c 4 (.app F X)
  | lam {F X : Expr} : a.toNat < N.toNat → b.toNat < N.toNat → D a F → D b X → View A D N a b c 5 (.lam F X)
  | pi {F X : Expr} : a.toNat < N.toNat → b.toNat < N.toNat → D a F → D b X → View A D N a b c 6 (.forallE F X)
  | letE {F X Y : Expr} : a.toNat < N.toNat → b.toNat < N.toNat → c.toNat < N.toNat → D a F → D b X → D c Y → View A D N a b c 7 (.letE F X Y)
  | lit {k j x : Nat} : k = j + 6 → a = nw x → 2 ≤ j → j ≤ 5 → x < 2 ^ 32 → A.litR j x → View A D N a b c k (.lit (A.lit j x))
  | proj {s i : Nat} {E : Expr} : a = nw s → c = nw i → s < 2 ^ 27 → i < 2 ^ 32 → b.toNat < N.toNat → D b E → View A D N a b c 12 (.proj (A.name s) i E)
  | fvar {i : Nat} {T : Expr} : a = nw i → i < 2 ^ 32 → b.toNat < N.toNat → D b T → View A D N a b c 13 (.fvar i T)

theorem Den.view {N : W} {t : Expr} (h : Den C m A B N t) : ∃ k a b c, Row C m B N k a b c ∧ k ≤ 13 ∧ View A (Den C m A B) N a b c k t := by
  cases h with
  | bvar r h => exact ⟨_, _, _, _, r, by decide, .bvar rfl h⟩
  | sort r h h1 => exact ⟨_, _, _, _, r, by decide, .sort rfl h h1⟩
  | const r h h1 h2 => exact ⟨_, _, _, _, r, by decide, .const rfl rfl h h1 h2⟩
  | app r o1 o2 h1 h2 => exact ⟨_, _, _, _, r, by decide, .app o1 o2 h1 h2⟩
  | lam r o1 o2 h1 h2 => exact ⟨_, _, _, _, r, by decide, .lam o1 o2 h1 h2⟩
  | pi r o1 o2 h1 h2 => exact ⟨_, _, _, _, r, by decide, .pi o1 o2 h1 h2⟩
  | letE r o1 o2 o3 h1 h2 h3 => exact ⟨_, _, _, _, r, by decide, .letE o1 o2 o3 h1 h2 h3⟩
  | lit r h1 h2 h3 h4 => exact ⟨_, _, _, _, r, by omega, .lit rfl rfl h1 h2 h3 h4⟩
  | proj r h1 h2 o h => exact ⟨_, _, _, _, r, by decide, .proj rfl rfl h1 h2 o h⟩
  | fvar r h o h1 => exact ⟨_, _, _, _, r, by decide, .fvar rfl h o h1⟩

theorem Den.of_view {N a b c : W} {k : Nat} {t : Expr} (r : Row C m B N k a b c) (h : View A (Den C m A B) N a b c k t) : Den C m A B N t := by
  cases h with
  | bvar e h => subst e; exact .bvar r h
  | sort e h h1 => subst e; exact .sort r h h1
  | const e e' h h1 h2 => subst e e'; exact .const r h h1 h2
  | app o1 o2 h1 h2 => exact .app r o1 o2 h1 h2
  | lam o1 o2 h1 h2 => exact .lam r o1 o2 h1 h2
  | pi o1 o2 h1 h2 => exact .pi r o1 o2 h1 h2
  | letE o1 o2 o3 h1 h2 h3 => exact .letE r o1 o2 o3 h1 h2 h3
  | lit e e' h1 h2 h3 h4 => subst e e'; exact .lit r h1 h2 h3 h4
  | proj e e' h1 h2 o h => subst e e'; exact .proj r h1 h2 o h
  | fvar e h o h1 => subst e; exact .fvar r h o h1

/-- **A node is one term.** -/
theorem Den.uniq {t : Expr} : ∀ {N : W} {t' : Expr}, Den C m A B N t → Den C m A B N t' → t = t' := by
  have key : ∀ (n : Nat) {N : W} {t t' : Expr}, N.toNat = n → Den C m A B N t → Den C m A B N t' → t = t' := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro N t t' hn h h'
      obtain ⟨k, a, b, c, r, hk, v⟩ := h.view
      obtain ⟨k', a', b', c', r', hk', v'⟩ := h'.view
      obtain ⟨rfl, rfl, rfl, rfl⟩ := r.agree r' (by omega) (by omega)
      cases v <;> cases v' <;> first
        | omega
        | skip
      · rename_i e1 h1 _ e2 h2; rw [nw_inj32 h1 h2 (e1.symm.trans e2)]
      · rename_i e1 h1 _ _ e2 h2 _; rw [nw_inj32 h1 h2 (e1.symm.trans e2)]
      · rename_i e1 f1 h1 g1 _ _ _ e2 f2 h2 g2 _
        rw [nw_inj32 (by omega) (by omega) (e1.symm.trans e2), nw_inj32 g1 g2 (f1.symm.trans f2)]
      · rename_i o1 o2 d1 d2 _ _ _ _ e1 e2
        rw [ih _ (by omega) rfl d1 e1, ih _ (by omega) rfl d2 e2]
      · rename_i o1 o2 d1 d2 _ _ _ _ e1 e2
        rw [ih _ (by omega) rfl d1 e1, ih _ (by omega) rfl d2 e2]
      · rename_i o1 o2 d1 d2 _ _ _ _ e1 e2
        rw [ih _ (by omega) rfl d1 e1, ih _ (by omega) rfl d2 e2]
      · rename_i o1 o2 o3 d1 d2 d3 _ _ _ _ _ _ e1 e2 e3
        rw [ih _ (by omega) rfl d1 e1, ih _ (by omega) rfl d2 e2, ih _ (by omega) rfl d3 e3]
      · rename_i j1 x1 a1 _ _ h1 _ e1 j2 x2 a2 _ _ h2 _ e2
        obtain rfl : j1 = j2 := by omega
        rw [nw_inj32 h1 h2 (a1.symm.trans a2)]
      · rename_i e1 f1 h1 g1 o1 d1 _ _ _ e2 f2 h2 g2 o2 d2
        rw [nw_inj32 (by omega) (by omega) (e1.symm.trans e2), nw_inj32 g1 g2 (f1.symm.trans f2), ih _ (by omega) rfl d1 d2]
      · rename_i e1 h1 o1 d1 _ _ e2 h2 o2 d2
        rw [nw_inj32 h1 h2 (e1.symm.trans e2), ih _ (by omega) rfl d1 d2]
  exact fun {_ _} h' h'' => key _ rfl h' h''

/-- The nodes of the engine denote their terms. -/
theorem den_of_rep (hD : DomAll C) {I : IdMap} {nn : Nat} {nodes : Array NEnt} (h : NodeRep C m I nn nodes) (hA : NodesOK A nodes) (hhi : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32 ∧ (I.N n).toNat < B)
    (hmo : ∀ i j, i < j → j < nn → (I.N i).toNat < (I.N j).toNat) :
    ∀ n, n < nn → Den C m A B (I.N n) (absN A nodes n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    obtain ⟨e, he⟩ : ∃ e, nodes[n]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [h.sz]; exact hn)⟩
    have hr := (h.row n e he).row
    have hk := hA.kids n e he
    have ha := hA.atoms n e he
    rw [NM.L2.absN_eq hk he]
    have h1 := h.lo n hn; obtain ⟨h2, h3⟩ := hhi n hn
    have h16 := h.al n hn; obtain ⟨d1, d0⟩ := dom_w1 hD h1 h2 h16
    obtain ⟨-, -, r8, -⟩ := row_rd (C := C) m h2 (h.al n hn) d1
    have ea := node_ad h2
    have e4 := ea 4 (by decide)
    simp only [show (4 : W).toNat = 4 from rfl] at e4
    have b4 : ∃ b, ld32 C m (I.N n + 4) = some b := by
      rw [ld32_eq C _ (by omega), show align8 (I.N n + 4) = I.N n from
        BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega), ite_eq_left d0]; exact ⟨_, rfl⟩
    obtain ⟨b, b4⟩ := b4
    have hN : ∀ j, j < n → Den C m A B (I.N j) (absN A nodes j) := fun j hj => ih j hj (by omega)
    have hM : ∀ j, j < n → (I.N j).toNat < (I.N n).toNat := fun j hj => hmo j n hj hn
    revert hr hk ha
    cases e.row with
    | bvar i => exact fun ⟨t, a, hi⟩ _ _ => .bvar ⟨h1, h2, h.al n hn, h3, t, a, b4, r8⟩ hi
    | sort l => exact fun ⟨t, a, hi, _⟩ _ ha => .sort ⟨h1, h2, h.al n hn, h3, t, a, b4, r8⟩ hi ha
    | const c ls => exact fun ⟨t, a, b, hc, hi⟩ _ ha => .const ⟨h1, h2, h.al n hn, h3, t, a, b, r8⟩ hc hi ha
    | app f x hd => exact fun ⟨t, a, b, c, _⟩ hk _ => .app ⟨h1, h2, h.al n hn, h3, t, a, b, c⟩ (hM f (hk f (by simp [NRec.kids]))) (hM x (hk x (by simp [NRec.kids]))) (hN f (hk f (by simp [NRec.kids]))) (hN x (hk x (by simp [NRec.kids])))
    | lam ty b => exact fun ⟨t, a, b', _⟩ hk _ => .lam ⟨h1, h2, h.al n hn, h3, t, a, b', r8⟩ (hM ty (hk _ (by simp [NRec.kids]))) (hM b (hk _ (by simp [NRec.kids]))) (hN _ (hk _ (by simp [NRec.kids]))) (hN _ (hk _ (by simp [NRec.kids])))
    | pi ty b => exact fun ⟨t, a, b', _⟩ hk _ => .pi ⟨h1, h2, h.al n hn, h3, t, a, b', r8⟩ (hM ty (hk _ (by simp [NRec.kids]))) (hM b (hk _ (by simp [NRec.kids]))) (hN _ (hk _ (by simp [NRec.kids]))) (hN _ (hk _ (by simp [NRec.kids])))
    | letE ty v b =>
      exact fun ⟨t, a, b', c, _⟩ hk _ => .letE (E := absN A nodes b) ⟨h1, h2, h.al n hn, h3, t, a, b', c⟩ (hM ty (hk _ (by simp [NRec.kids]))) (hM v (hk _ (by simp [NRec.kids]))) (hM b (hk _ (by simp [NRec.kids]))) (hN _ (hk _ (by simp [NRec.kids]))) (hN _ (hk _ (by simp [NRec.kids]))) (hN _ (hk _ (by simp [NRec.kids])))
    | lit k x => exact fun ⟨t, k1, k2, a, hx⟩ _ ha => .lit ⟨h1, h2, h.al n hn, h3, t, a, b4, r8⟩ k1 k2 hx ha
    | proj s i e => exact fun ⟨t, a, b, c, hs, hi, _⟩ hk _ => .proj ⟨h1, h2, h.al n hn, h3, t, a, b, c⟩ hs hi (hM e (hk _ (by simp [NRec.kids]))) (hN _ (hk _ (by simp [NRec.kids])))

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.den_of_rep
