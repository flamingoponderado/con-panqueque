import ConPanqueque.Lift.Checker.ShKeep
import ConPanqueque.Lift.Checker.NdFront
import ConPanqueque.Lift.Checker.NodeOk

/-!
# the permanent terms, as the core sees them

**`permD`**: the terms of the nodes without free variables.  **`perm_of`**: the rows of the nodes say of them what the core needs.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Front ConPanqueque.Lift.Nd
open ConLeche
open ConPanqueque.Lift.Lit (CoreW)
open NM.L2 (Atoms NEnt NodesOK absN absNRow absN_eq)

/-- **What the core keeps**, beside the terms of the nodes. -/
def CoreI (C : Ctx) (env : Env) (m : W → W) (A : Atoms) (B : Nat) : Prop := Core C env m A B fun n e => Den C m A B (nw n) e

theorem CoreI.step {C : Ctx} {env env' : Env} {m m' : W → W} {A A' : Atoms} {B B' : Nat} (h : CoreI C env m A B) (e : ∀ q : W, CoreW q.toNat → m' q = m q) (hE : NM.EnvLeT env env') (hA : LvE A A') (hB : B ≤ B')
    (hd : ∀ N t, Den C m A B N t → Den C m' A' B' N t) : CoreI C env' m' A' B' := Core.step h e hE hA hB fun _ _ _ q => hd _ _ q

/-- **The permanent terms without free variables.** -/
noncomputable def permD (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) (k : Nat) : Option Expr :=
  open Classical in if h : (N0 < k ∧ k < B) ∧ ∃ e, Den C m A B (nw k) e ∧ e.hasFvar = false then some h.2.choose else none

section
variable {C : Ctx} {m : W → W} {A : Atoms} {B : Nat}

theorem permD_iff {k : Nat} {e : Expr} : permD C m A B k = some e ↔ (N0 < k ∧ k < B) ∧ Den C m A B (nw k) e ∧ e.hasFvar = false := by
  unfold permD
  constructor
  · intro h
    split at h
    · rename_i q
      obtain rfl := Option.some.inj h
      exact ⟨q.1, q.2.choose_spec⟩
    · exact nomatch h
  · rintro ⟨h1, h2, h3⟩
    have q : (N0 < k ∧ k < B) ∧ ∃ e, Den C m A B (nw k) e ∧ e.hasFvar = false := ⟨h1, e, h2, h3⟩
    rw [dif_pos q]
    exact congrArg some (q.2.choose_spec.1.uniq h2)

theorem permD_none {k : Nat} {e : Expr} (h1 : N0 < k ∧ k < B) (h2 : Den C m A B (nw k) e) (h : permD C m A B k = none) : e.hasFvar = true := by
  cases c : e.hasFvar with
  | true => rfl
  | false => rw [permD_iff.2 ⟨h1, h2, c⟩] at h; exact nomatch h

/-- Every word pair is a row of numbers. -/
theorem Rw.all (m : W → W) (n : Nat) : ∃ a b c t fl rg, Rw m n a b c t fl rg := by
  have h1 := (m (nw n)).isLt; have h2 := (m (nw (n + 8))).isLt
  generalize (m (nw n)).toNat = x at h1
  refine ⟨(m (nw n)).toNat % 2 ^ 32, (m (nw n)).toNat / 2 ^ 32, (m (nw (n + 8))).toNat % 2 ^ 32, (m (nw (n + 8))).toNat / 2 ^ 32 % 2 ^ 8, (m (nw (n + 8))).toNat / 2 ^ 40 % 2 ^ 8,
    (m (nw (n + 8))).toNat / 2 ^ 48, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> have := (m (nw n)).isLt <;> omega

theorem fn_closed : ∀ {e : Expr}, e.hasFvar = false → e.getAppFn.hasFvar = false := by
  intro e
  induction e with
  | app f a ih _ => intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h; exact ih h.1
  | _ => exact fun h => h

/-- No term has the number of the empty node. -/
theorem den_lo (hz : ld8 C m ((2147483648 : W) + 12) = some 0) {N : W} {t : Expr} (h : Den C m A B N t) : N0 < N.toNat ∧ N.toNat < B := by
  obtain ⟨k, _, _, _, r, k13, v⟩ := h.view
  refine ⟨Nat.lt_of_le_of_ne r.lo fun e => ?_, r.bd⟩
  obtain rfl : N = 2147483648 := BitVec.eq_of_toNat_eq e.symm
  have := (nw_iff (a := k) (b := 0) (by omega) (by decide)).1 (Option.some.inj (r.tg.symm.trans hz))
  subst this
  cases v; omega

theorem dm_of (hA : DomAll C) : Dm C := fun k h1 h2 h3 => hA _ (by rw [nw64 (by omega)]; exact h1) (by rw [nw64 (by omega)]; exact h2) (by rw [nw64 (by omega)]; exact h3)

/-- **The rows of the permanent terms.** -/
theorem perm_of (hA : DomAll C) {I : IdMap} {nn : Nat} {nodes : Array NEnt} {env : Env} {ps : Nat → List W} {np : Nat} (hN : NodeRep C m I nn nodes) (hO : NodesOK A nodes) (hhi : ∀ n, n < nn → (I.N n).toNat < B)
    (hmo : ∀ i j, i < j → j < nn → (I.N i).toNat < (I.N j).toNat) (hB : N0 < B ∧ B ≤ N1) (hB16 : B % 16 = 0) (hall : NdAll C m A B env ps np) (hden : DenC C m A B)
    (hsur : ∀ N t, Den C m A B N t → t.hasFvar = false → ∃ n, n < nn ∧ I.N n = N) (hz : ld8 C m ((2147483648 : W) + 12) = some 0)
    (hL : LitK A) (hnat : ∀ x, A.litR 2 x → A.lit 2 x = .natVal x) : Perm m (permD C m A B) A B := by
  have hC := dm_of hA
  have toD : ∀ {w : W} {E : Expr}, Den C m A B w E → E.hasFvar = false → permD C m A B w.toNat = some E := fun h1 h2 => permD_iff.2 ⟨den_lo hz h1, by rw [nw_self]; exact h1, h2⟩
  have al1 : ∀ n e, permD C m A B n = some e → n % 16 = 0 := fun n e h => by
    obtain ⟨h1, h2, -⟩ := permD_iff.1 h
    obtain ⟨k, _, _, _, r, -, -⟩ := h2.view
    have := r.al; rwa [nw64 (by omega)] at this
  refine ⟨fun n e h => (permD_iff.1 h).1, hB, ⟨al1, hB16⟩, fun n h1 h2 h16 => ?_, fun n e h => ?_, fun n e h => (permD_iff.1 h).2.2⟩
  · by_cases c : permD C m A B n = none
    · right
      obtain ⟨t, ht⟩ := hden (nw n) (by rw [nw64 (by omega)]; exact h1) (by rw [nw64 (by omega)]; exact h2) (by rw [nw64 (by omega)]; exact h16)
      have hf := permD_none ⟨h1, h2⟩ ht c
      have hr : Rng n := by unfold Rng; omega
      obtain ⟨a, b, c', tg, fl, rg, w⟩ := Rw.all m n
      refine ⟨a, b, c', tg, fl, rg, w, ?_⟩
      obtain ⟨k, a1, b1, c1, r, k13, v⟩ := ht.view
      have ea := Option.some.inj ((w.rdA hC hr).symm.trans r.a)
      have eb := Option.some.inj ((w.rdB hC hr).symm.trans r.b)
      have ec := Option.some.inj ((w.rdC hC hr).symm.trans r.c)
      have et := (nw_iff (by have := w.t; omega) (by omega)).1 (Option.some.inj ((w.rdT hC hr).symm.trans r.tg))
      subst et ea eb ec
      have wa := w.a; have wb := w.b; have wc := w.c
      have un : ∀ {x : Nat} {E : Expr}, x < 2 ^ 32 → Den C m A B (nw x) E → E.hasFvar = true → x < N1 ∧ permD C m A B x = none := fun {x E} hx q1 q2 => by
        have := den_lo hz q1; rw [nw64 (by omega)] at this
        refine ⟨by omega, ?_⟩
        cases z : permD C m A B x with
        | none => rfl
        | some E' =>
          obtain ⟨-, z1, z2⟩ := permD_iff.1 z
          rw [q1.uniq z1, z2] at q2; exact nomatch q2
      unfold Nrd
      cases v with
      | app o1 o2 d1 d2 | lam o1 o2 d1 d2 | pi o1 o2 d1 d2 =>
        simp only [Expr.hasFvar, Bool.or_eq_true] at hf
        exact .inr (.inl ⟨by decide, by decide, hf.imp (un wa d1) (un wb d2)⟩)
      | letE o1 o2 o3 d1 d2 d3 =>
        simp only [Expr.hasFvar, Bool.or_eq_true] at hf
        rcases hf with (hf | hf) | hf
        · exact .inr (.inl ⟨by decide, by decide, .inl (un wa d1 hf)⟩)
        · exact .inr (.inl ⟨by decide, by decide, .inr (un wb d2 hf)⟩)
        · exact .inr (.inr (.inl ⟨rfl, un wc d3 hf⟩))
      | proj e1 e2 h1 h2 o1 d1 =>
        simp only [Expr.hasFvar] at hf
        exact .inr (.inr (.inr ⟨rfl, un wb d1 hf⟩))
      | fvar => exact .inl rfl
      | _ => simp [Expr.hasFvar] at hf
    · exact .inl c
  · have h16 := al1 n e h
    obtain ⟨⟨h1, h2⟩, ht, hf⟩ := permD_iff.1 h
    have hr : Rng n := by unfold Rng; omega
    obtain ⟨a, b, c', tg, fl, rg, w⟩ := Rw.all m n
    have hi := hall _ _ ht
    refine ⟨a, b, c', tg, fl, rg, w, ?_, ?_, ?_⟩
    · obtain ⟨k, a1, b1, c1, r, k13, v⟩ := ht.view
      have ea := Option.some.inj ((w.rdA hC hr).symm.trans r.a)
      have eb := Option.some.inj ((w.rdB hC hr).symm.trans r.b)
      have ec := Option.some.inj ((w.rdC hC hr).symm.trans r.c)
      have et := (nw_iff (by have := w.t; omega) (by omega)).1 (Option.some.inj ((w.rdT hC hr).symm.trans r.tg))
      subst et ea eb ec
      have wa := w.a; have wb := w.b; have wc := w.c
      have en : (nw n).toNat = n := nw64 (by omega)
      have ch : ∀ {x : Nat} {E : Expr}, x < 2 ^ 32 → Den C m A B (nw x) E → (nw x).toNat < (nw n).toNat → E.hasFvar = false → permD C m A B x = some E ∧ x < n := fun {x E} hx q1 q2 q3 => by
        have ex : (nw x).toNat = x := nw64 (by omega)
        rw [en, ex] at q2
        have := toD q1 q3; rw [ex] at this
        exact ⟨this, q2⟩
      have nw32 : ∀ {x y : Nat}, x < 2 ^ 32 → y < 2 ^ 32 → nw x = nw y → x = y := fun h1 h2 e => (nw_iff (by omega) (by omega)).1 e
      cases v with
      | bvar e1 i1 => obtain rfl := nw32 wa i1 e1; exact .bvar
      | sort e1 i1 i2 => obtain rfl := nw32 wa i1 e1; exact .sort i2
      | const e1 e2 i1 i2 i3 => obtain rfl := nw32 wa (by omega) e1; obtain rfl := nw32 wb i2 e2; exact .const i1 i3
      | app o1 o2 d1 d2 =>
        simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
        obtain ⟨x1, x2⟩ := ch wa d1 o1 hf.1; obtain ⟨y1, y2⟩ := ch wb d2 o2 hf.2
        -- the head is the model's
        obtain ⟨i, hi1, hi2⟩ := hsur _ _ ht (by simp only [Expr.hasFvar, hf.1, hf.2, Bool.or_false])
        have hh : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32 ∧ (I.N n).toNat < B := fun n q => ⟨by have := hhi n q; omega, hhi n q⟩
        have dr := den_of_rep hA hN hO hh hmo
        obtain ⟨ent, he⟩ : ∃ e, nodes[i]? = some e := ⟨_, Array.getElem?_eq_getElem (by rw [hN.sz]; exact hi1)⟩
        have ab := absN_eq (a := A) (hO.kids i ent he) he
        have ae : absN A nodes i = _ := (dr i hi1).uniq (by rw [hi2]; exact ht)
        obtain ⟨r1, -, -⟩ := hN.row i ent he
        rw [hi2] at r1
        cases er : ent.row with
        | app f x hd =>
          rw [er] at r1 ab
          obtain ⟨-, e1, e2, e3, l1, l2, l3⟩ := r1
          rw [ae] at ab
          simp only [absNRow, Expr.app.injEq] at ab
          obtain ⟨z1, z2⟩ := hO.head i ent f x hd he er
          have ehd : nw c' = I.N hd := Option.some.inj (r.c.symm.trans e3)
          have dh := dr hd l3
          rw [z2, ← ab.1, ← ehd] at dh
          have lt := hmo hd i z1 hi1
          rw [hi2, ← ehd] at lt
          obtain ⟨u1, u2⟩ := ch wc dh lt (fn_closed hf.1)
          exact .app x1 y1 u1 x2 y2 u2
        | lit k x =>
          rw [er] at r1
          have := (nw_iff (a := 4) (b := k + 6) (by decide) (by have := r1.2.2.1; omega)).1 (Option.some.inj (r.tg.symm.trans r1.1))
          omega
        | _ => rw [er] at r1; exact absurd (Option.some.inj (r.tg.symm.trans r1.1)) (by decide)
      | lam o1 o2 d1 d2 =>
        simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
        obtain ⟨x1, x2⟩ := ch wa d1 o1 hf.1; obtain ⟨y1, y2⟩ := ch wb d2 o2 hf.2
        exact .lam x1 y1 x2 y2
      | pi o1 o2 d1 d2 =>
        simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
        obtain ⟨x1, x2⟩ := ch wa d1 o1 hf.1; obtain ⟨y1, y2⟩ := ch wb d2 o2 hf.2
        exact .pi x1 y1 x2 y2
      | letE o1 o2 o3 d1 d2 d3 =>
        simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
        obtain ⟨x1, x2⟩ := ch wa d1 o1 hf.1.1; obtain ⟨y1, y2⟩ := ch wb d2 o2 hf.1.2; obtain ⟨u1, u2⟩ := ch wc d3 o3 hf.2
        exact .letE x1 y1 u1 x2 y2 u2
      | @lit k j x ek e1 j2 j5 hx hl =>
        obtain rfl := nw32 wa hx e1
        subst ek
        obtain ⟨l1, l2, l3⟩ := hL j _ hl
        rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl
        · rw [hnat _ hl]; exact .nat
        · obtain ⟨z, q⟩ := l1 (.inr rfl); rw [q]; exact .big
        · obtain ⟨z, q⟩ := l2 rfl; rw [q]; exact .str
        · obtain ⟨z, q⟩ := l3 rfl; rw [q]; exact .bytes
      | proj e1 e2 i1 i2 o1 d1 =>
        simp only [Expr.hasFvar] at hf
        obtain rfl := nw32 wa (by omega) e1; obtain rfl := nw32 wc i2 e2
        obtain ⟨x1, x2⟩ := ch wb d1 o1 hf
        exact .proj i1 x1 x2
      | fvar => simp [Expr.hasFvar] at hf
    · obtain ⟨v, v1, v2⟩ := w.rdG hC hr
      obtain ⟨v', v3, v4⟩ := hi.rng
      obtain rfl := Option.some.inj (v1.symm.trans v3)
      have := NM.rng_le e
      exact (nw_iff (by have := w.rg; omega) (by omega)).1 (v2.symm.trans v4)
    · obtain ⟨v, v1, o, v2, -⟩ := hi.fl
      have e1 : nw fl = flw e.hasLevelParam o e.hasFvar := (Option.some.inj ((w.rdF hC hr).symm.trans v1)).trans v2
      have e2 := flw_lp e.hasLevelParam o e.hasFvar
      rw [← e1] at e2
      have e3 : (nw fl &&& 1 : W) = nw (fl % 2) := by
        have := nw_and (n := fl) (k := 1) (by have := w.fl; omega)
        exact this
      rw [e3] at e2
      cases q : e.hasLevelParam with
      | true => rw [q] at e2; have := (nw_iff (a := fl % 2) (b := 1) (by omega) (by decide)).1 e2; simp; omega
      | false => rw [q] at e2; have := (nw_iff (a := fl % 2) (b := 0) (by omega) (by decide)).1 e2; simpa using this
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.perm_of
