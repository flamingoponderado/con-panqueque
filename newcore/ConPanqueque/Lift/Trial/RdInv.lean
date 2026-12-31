import ConPanqueque.Lift.Trial.RcSv

/-!
# Trial: the invariant of the line loop

**`TxtA C m p l`**: the rest of the input, at `p`.  **`RdI`**: the driver's invariant, the reader's tables and the text.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The input from `p` on is `l`, and then a zero byte. -/
structure TxtA (m : W → W) (p : W) (l : List UInt8) : Prop where
  lo : 69793218560 ≤ p.toNat
  hi : p.toNat + l.length + 1024 ≤ 86973087744
  txt : Ats (Bt m p) 0 l
  z : Bt m p l.length = 0
  e : m 68719483480 = p + nw l.length
  rel : 69793218560 ≤ (m 68719483616).toNat ∧ (m 68719483616).toNat ≤ p.toNat

theorem TxtA.rd {C : Ctx} (hA : DomAll C) {m : W → W} {p : W} {l : List UInt8} (h : TxtA m p l) : RdOk C p (l.length + 1024) ∧ 512 ≤ l.length + 1024 ∧ l.length + 64 ≤ l.length + 1024 ∧ p.toNat + (l.length + 1024) ≤ 86973087744 := by
  have h1 := h.lo; have h2 := h.hi
  have h3 : p.toNat + (l.length + 1024) ≤ 86973087744 := by rw [← Nat.add_assoc]; exact h2
  exact ⟨RdOk.ofA hA (Nat.le_trans (by decide) h1) (Nat.le_trans h3 (by decide)), Nat.le_trans (show 512 ≤ 1024 by decide) (Nat.le_add_left _ _), Nat.add_le_add_left (show 64 ≤ 1024 by decide) _, h3⟩

theorem TxtA.congr {m m' : W → W} {p : W} {l : List UInt8} (h : TxtA m p l) (o : ∀ q : W, (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) ∨ q = 68719483480 ∨ q = 68719483616 → m' q = m q) : TxtA m' p l := by
  have h1 := h.lo; have h2 := h.hi
  have b : ∀ k, k ≤ l.length → Bt m' p k = Bt m p k := fun k hk => by
    have e := off_nat (p := p) (k := k) (by omega)
    have a := align8_toNat (p + nw k)
    unfold Bt byt; rw [o _ (.inl (by omega))]
  exact ⟨h1, h2, fun i hi => by rw [b _ (by omega)]; exact h.txt i hi, (b _ (Nat.le_refl _)).trans h.z, (o _ (.inr (.inl rfl))).trans h.e, by rw [o _ (.inr (.inr rfl))]; exact h.rel⟩

/-- **After a line.** -/
theorem TxtA.line {m : W → W} {p : W} {l ln : List UInt8} {r : LineRec} (h : TxtA m p l) (hl : LnAt m p ln r) : ∃ l', l = ln ++ 10 :: l' ∧ TxtA m (p + nw (ln.length + 1)) l' := by
  have h1 := h.lo; have h2 := h.hi
  have hlen : ln.length + 1 ≤ l.length := Nat.not_lt.mp fun c => by
    have q := hl.ats l.length (by rw [List.length_append]; simpa using c)
    rw [Nat.zero_add, h.z] at q
    have hm : (ln ++ [10])[l.length]'(by rw [List.length_append]; simpa using c) ∈ ln ++ [10] := List.getElem_mem _
    rcases List.mem_append.1 hm with x | x
    · exact hl.nz (by rw [show (0 : UInt8) = _ from UInt8.toNat_inj.1 q]; exact x)
    · rw [List.mem_singleton] at x; rw [x] at q; exact absurd q (by decide)
  have he : l = ln ++ 10 :: l.drop (ln.length + 1) := by
    refine List.ext_getElem (by simp only [List.length_append, List.length_cons, List.length_drop]; omega) fun i i1 i2 => ?_
    by_cases c : i < ln.length + 1
    · have a := h.txt i i1
      have b := hl.ats i (by rw [List.length_append]; exact c)
      refine (UInt8.toNat_inj.1 (a.symm.trans b)).trans ?_
      by_cases c' : i < ln.length
      · rw [List.getElem_append_left c', List.getElem_append_left c']
      · obtain rfl : i = ln.length := by omega
        rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
    · rw [List.getElem_append_right (by omega)]
      have : i - ln.length = (i - (ln.length + 1)) + 1 := by omega
      simp only [this, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
  refine ⟨_, he, ?_⟩
  have e := off_nat (p := p) (k := ln.length + 1) (by omega)
  have ld : (l.drop (ln.length + 1)).length = l.length - (ln.length + 1) := List.length_drop
  have bt : ∀ k, Bt m (p + nw (ln.length + 1)) k = Bt m p (ln.length + 1 + k) := fun k => by unfold Bt; rw [Txt.nw_add]
  refine ⟨by omega, by omega, fun i hi => ?_, ?_, ?_, by have := h.rel; omega⟩
  · rw [Nat.zero_add, bt, List.getElem_drop]
    have := h.txt (ln.length + 1 + i) (by omega)
    rwa [Nat.zero_add] at this
  · rw [bt, ld, show ln.length + 1 + (l.length - (ln.length + 1)) = l.length by omega]; exact h.z
  · rw [h.e, ld, Txt.nw_add, show ln.length + 1 + (l.length - (ln.length + 1)) = l.length by omega]

/-- The words that the loop reads and an expression line leaves. -/
def RdW (q : W) : Prop := (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) ∨ q.toNat = 68719476784 ∨ q.toNat = 68719483416 ∨ T8.Own aN pN 28 q ∨ (115964116992 ≤ q.toNat ∧ q.toNat < 119185342464) ∨ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480)

theorem LnF.rd {B : Nat} {m m' : W → W} (h : LnF B m m') (h1 : 2 ^ 31 ≤ B) (h2 : B ≤ 2 ^ 31 + 2 ^ 27) {q : W} (hq : RdW q) : m' q = m q := by
  have e1 : (68719478024 : W).toNat = 68719478024 := rfl
  have e2 : (68719478144 : W).toNat = 68719478144 := rfl
  have hq' : (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) ∨ q.toNat = 68719476784 ∨ q.toNat = 68719483416 ∨ (68719482880 ≤ q.toNat ∧ q.toNat < 68719482944) ∨ (172603998208 ≤ q.toNat ∧ q.toNat < 176898965504) ∨
      (115964116992 ≤ q.toNat ∧ q.toNat < 119185342464) ∨ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) := by
    rcases hq with x | x | x | x | x | x
    · omega
    · omega
    · omega
    · have := ownN x; omega
    · omega
    · omega
  refine h q (fun c => by unfold Prs at c; omega) (fun c => ?_) (fun c => by unfold Ph2 at c; omega) (fun c => by unfold InT at c; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (by omega)
  have cn := c.num
  rcases c with ((c | c | c | c) | c) | c | c
  · rcases c with rfl | rfl | c | c
    · revert hq'; decide
    · revert hq'; decide
    · omega
    · have := ownPS c; omega
  · unfold InArg at c; omega
  · omega
  · subst c; revert hq'; decide
  · omega
  · rcases c with rfl | rfl | rfl <;> revert hq' <;> decide
  · subst c; revert hq'; decide

/-- **The words that the first reading leaves alone and the last phase needs**: the pins, the memo of the ordering and the number of built-in records. -/
def KpW (q : W) : Prop := q.toNat = 68719476736 ∨ q.toNat = 68719477960 ∨ (68719477248 ≤ q.toNat ∧ q.toNat < 68719477544) ∨ (68719477992 ≤ q.toNat ∧ q.toNat < 68719478024) ∨ (68719483624 ≤ q.toNat ∧ q.toNat < 68719483656) ∨ q.toNat = 68719478864 ∨ (300647710720 ≤ q.toNat ∧ q.toNat < 300647711232) ∨ (300647841792 ≤ q.toNat ∧ q.toNat < 302795194368) ∨
  (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) ∨ q.toNat = 68719478448 ∨ q.toNat = 68719478848 ∨ q.toNat = 68719478856 ∨ (68719482496 ≤ q.toNat ∧ q.toNat < 68719482752) ∨ (226561622016 ≤ q.toNat ∧ q.toNat < 227903799296) ∨ q.toNat = 68719478624

/-- What does not change in the loop. -/
structure RdC (σ : Type) (C : Ctx) (X : MlS → W → St σ → Prop) where
  hctx : CtxOK C Nm.prog Nm.exns
  hA : DomAll C
  hX : ∀ s, X (nm [69, 114, 114]) 11 s
  hP : ∀ s, X (nm [69, 114, 114]) 15 s
  hD : ∀ s, X (nm [69, 114, 114]) 17 s
  hI : ∀ s, X (nm [69, 114, 114]) 1 s
  cmp : LvlCmp
  env : Env
  Lp : Nat → Nat
  Rl : Nat → W
  b : W
  g : State
  lz : List (Nat × Nat)
  c : Lsp
  f : Nat → Name
  /-- what is known of the lines that are saved -/
  Ok : List UInt8 → Prop
  /-- the built-in records: how many, their pairs, and the end of their texts -/
  nb : Nat
  x0 : Nat
  y0 : Nat
  /-- what is known of the built-in records, and that their words are all it needs -/
  Pv : (W → W) → Atoms → Nat → Prop
  hPv : ∀ m m' A A' B B', A.Ext A' → (∀ w e, Den C m A B w e → Den C m' A' B' w e) → PvW C nb x0 y0 m m' → Pv m A B → Pv m' A' B'
  /-- the memory at the start (for `KpW`), the lists of names, and how many names there were -/
  m0 : W → W
  /-- where this input's text begins; below it lies another input, which is not touched -/
  tlo : Nat
  tl0 : 69793218560 ≤ tlo ∧ tlo % 8 = 0
  nl : Nat → List Name → Prop
  n0 : Nat
  /-- how the names' table and the rest of the text belong together (for what follows this input) -/
  Gd : Sm → List UInt8 → Prop
  hGd : ∀ (S : Sm) (ln l : List UInt8) (r : LineRec), Gd S (ln ++ 10 :: l) → lineRecord ln = some r → (10 : UInt8) ∉ ln → Gd (S.step r) l
  hOk : ∀ (S : Sm) (ln l : List UInt8), Gd S (ln ++ 10 :: l) → (10 : UInt8) ∉ ln → Ok ln

/-- What else the loop keeps: the saved records. -/
def RdC.Z {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) (m : W → W) (A : Atoms) (B : Nat) (st : StateD) : Prop := SvZ C R.Ok R.nb R.x0 R.y0 R.Pv m A B st

theorem RdC.hZ {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) {m m' : W → W} {A A' : Atoms} {B B' : Nat} {st st' : StateD} (ha : A.Ext A') (hs : StLe st st') (hd : ∀ w e, Den C m A B w e → Den C m' A' B' w e) (hD : st'.decls = st.decls)
    (o : ∀ q, ZW q → m' q = m q) (h : R.Z m A B st) : R.Z m' A' B' st' := SvZ.keep R.hPv h ha hs hD hd o

/-- A longer table has the old entries. -/
theorem tab_le {α : Type} {t t' : IdTable α} {N N' : Nat} {g g' : Nat → α} (h : Txt.IdR t N g) (h' : Txt.IdR t' N' g') (hN : N ≤ N') (hg : ∀ i, i < N → g' i = g i) : ∀ i x, t.get? i = some x → t'.get? i = some x := fun i x hx => by
  by_cases c : i < N
  · rw [h'.get? (Nat.lt_of_lt_of_le c hN), hg i c, ← h.get? c]; exact hx
  · exfalso
    have hs := h.size
    unfold IdTable.get? at hx
    rw [dite_eq_right (by omega), Std.HashMap.getElem?_of_isEmpty h.sp] at hx; cases hx

/-- A new level. -/
theorem StLe.level {st : StateD} {N : Nat} {g : Nat → Level} (h : IdR st.levels N g) (e : Level) : StLe st { st with levels := st.levels.insert N e } :=
  ⟨fun _ _ h => h, tab_le h (h.ins (g' := fun i => if i = N then e else g i) e (fun i hi => ite_eq_right (by omega)) (ite_eq_left rfl)) (Nat.le_succ _) fun i hi => ite_eq_right (by omega), fun _ _ h => h⟩

/-- A new expression, on con-leche's side. -/
theorem StLe.expr {st : StateD} {N : Nat} {g : Nat → Expr} (h : IdR st.exprs N g) (e : Expr) : StLe st { st with exprs := st.exprs.insert N e } :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun i x hx => by
    show (st.exprs.insert N e).get? i = some x
    rw [IdTable.get?_insert, ite_eq_right fun c => ?_]; · exact hx
    subst c
    have := h.fresh; rw [IdTable.bound_eq, hx] at this; cases this⟩

/-- **The invariant of the line loop**, with the rest `l` of the input at `p`. -/
structure RdI {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) (S : Sm) (l : List UInt8) (st : StateD) (p : W) (s : St σ)
    (slot : Nat → Nat → Nat) (B : Nat) (P : SPar) (nn : Nat) (ty : Gh) (I : IdMap) (fs : State) (NE NL : Nat) : Prop where
  inv : FInv R.hctx R.hA R.hX slot R.cmp B S.nn R.env P R.Lp R.Rl nn ty R.b s I fs R.g R.lz R.c
  name : fs.atoms.name = R.f
  nms : NmRd C s.mem S R.f l st
  ex : ExRd C s.mem fs.atoms B NE st.exprs
  lv : LvRd C s.mem fs.atoms NL st.levels
  cls : ClsT C s.mem
  txt : TxtA s.mem p l
  z : R.Z s.mem fs.atoms B st
  kw : ∀ q, KpW q → s.mem q = R.m0 q
  nl : P.nm = R.nl
  hi : ∀ i, S.N ≤ i → i < 268435456 → ld32 C s.mem (nmxA i) = ld32 C R.m0 (nmxA i)
  le : R.n0 ≤ S.nn
  rl : R.tlo ≤ (s.mem 68719483616).toNat
  kt : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < R.tlo → s.mem q = R.m0 q
  gd : R.Gd S l

/-- The end of the names' table is about its words. -/
theorem hi_congr {C : Ctx} {m m' m0 : W → W} {N : Nat} (h : ∀ i, N ≤ i → i < 268435456 → ld32 C m (nmxA i) = ld32 C m0 (nmxA i)) (o : ∀ q : W, 114890375168 ≤ q.toNat → q.toNat < 115964116992 → m' q = m q) :
    ∀ i, N ≤ i → i < 268435456 → ld32 C m' (nmxA i) = ld32 C m0 (nmxA i) := fun i i1 i2 => by
  have xi := nmxA_nat (i := i) (by omega)
  have a9 := align8_toNat (nmxA i)
  exact (ld32_congr (by omega) (o _ (by omega) (by omega))).trans (h i i1 i2)

/-- The invariant, whatever its parts. -/
def RdE {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) (S : Sm) (l : List UInt8) (st : StateD) (p : W) (s : St σ) : Prop :=
  ∃ slot B P nn ty I fs NE NL, RdI R S l st p s slot B P nn ty I fs NE NL

theorem clsT_congr {C : Ctx} {m m' : W → W} (h : ClsT C m) (o : ∀ q : W, 136366260224 ≤ q.toNat → q.toNat < 136366260480 → m' q = m q) : ClsT C m' := fun b hb => by
  have e : (136366260224 + nw b : W).toNat = 136366260224 + b := by rw [BitVec.toNat_add, nw64 (by omega), show (136366260224 : W).toNat = 136366260224 from rfl]; omega
  have a := align8_toNat (136366260224 + nw b)
  exact (ld8_congr (o _ (by omega) (by omega))).trans (h b hb)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s' : St σ}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL : Nat}

set_option maxHeartbeats 1600000 in
/-- **After an expression line.** -/
theorem RdI.expr (h : RdI R S l st p s slot B P nn ty I fs NE NL) {ln : List UInt8} {r : ExprRec} {i : Nat} (hl : LnAt s.mem p ln (.expr i r)) (hi : s.mem 68719483136 = nw i) (i9 : i < 1000000000) {t : Expr}
    (he : exprOf st.lk r = .ok t) (hv : t.hasFvar = false) (hn : LnNew R.hctx R.hA R.hX R.cmp B S.nn R.env P R.Lp R.Rl nn R.b s I fs R.g R.lz R.c t i s') {lineNo : Nat} (h0 : lineNo ≠ 0) :
    ∃ st' l', l = ln ++ 10 :: l' ∧ applyOk st (.expr i r) lineNo = some st' ∧ RdE R S l' st' (p + nw (ln.length + 1)) s' := by
  have lim := h.ex.lim
  obtain rfl : i = NE := nw_inj' (by omega) (by omega) (hi.symm.trans h.ex.cnt)
  obtain ⟨l', rfl, hT⟩ := h.txt.line hl
  obtain ⟨g, hg, -⟩ := h.ex.ex
  obtain ⟨w, slot', B', K, nn', ty', N', ns', r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hn
  obtain ⟨B0, B27⟩ := h.inv.bnd
  have o : ∀ q, RdW q → s'.mem q = s.mem q := fun q hq => r8.rd B0 B27 hq
  have k1 : (68719483136 : W).toNat = 68719483136 := rfl
  have k2 : (68719483192 : W).toNat = 68719483192 := rfl
  have k3 : (68719483496 : W).toNat = 68719483496 := rfl
  have o' : ∀ q, Prs q → ¬ (108447924224 ≤ q.toNat ∧ q.toNat < 112742891520) → q.toNat ≠ 68719483136 → q.toNat ≠ 68719483192 → q.toNat ≠ 68719483496 → s'.mem q = s.mem q := fun q h1 h2 h3 h4 h5 => r9.rest q h1 h2 (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  have k4 : (68719483480 : W).toNat = 68719483480 := rfl
  have k5 : (68719483152 : W).toNat = 68719483152 := rfl
  have k6 : (68719483488 : W).toNat = 68719483488 := rfl
  have oz : ∀ q : W, ZW q ∨ q.toNat = 68719483616 → s'.mem q = s.mem q := fun q hq => by
    unfold ZW SvW at hq
    exact r8 q (fun c => by unfold Prs at c; omega) (fun c => by have := c.num; omega) (fun c => by unfold Ph2 at c; omega) (fun c => by unfold InT at c; omega)     (ne_of_toNat (by rw [show (68719478024 : W).toNat = 68719478024 from rfl]; omega)) (ne_of_toNat (by rw [show (68719478144 : W).toNat = 68719478144 from rfl]; omega)) (by omega)
  have okl : R.Z s.mem fs.atoms B st → R.Z s'.mem fs.atoms B' { st with exprs := st.exprs.insert i t } := R.hZ (.refl _) (.expr hg t) r6 rfl fun q hq => oz q (.inl hq)
  have kw : ∀ q : W, KpW q → s'.mem q = R.m0 q := fun q hq => (by
    unfold KpW at hq
    exact r8 q (fun c => by unfold Prs at c; omega) (fun c => by have := c.num; omega) (fun c => by unfold Ph2 at c; omega) (fun c => by unfold InT at c; omega) (ne_of_toNat (by rw [show (68719478024 : W).toNat = 68719478024 from rfl]; omega)) (ne_of_toNat (by rw [show (68719478144 : W).toNat = 68719478144 from rfl]; omega)) (by omega) : s'.mem q = s.mem q).trans (h.kw q hq)
  have tb : ∀ q : W, q.toNat < R.tlo → q.toNat < 86973087744 := fun q hq => by have := h.rl; have := h.txt.rel.2; have := h.txt.hi; omega
  have hi' := hi_congr h.hi fun q q1 q2 => o' q (by unfold Prs; omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_, l', rfl, expr_apply hg he h0, slot', B', _, nn', ty', _, _, i + 1, NL, r1, h.name, ?_, h.ex.ins i9 r6 r9 r7 hv, h.lv.congr (.refl _) fun q hq => ?_, clsT_congr h.cls fun q q1 q2 => o q (.inr (.inr (.inr (.inr (.inr ⟨q1, q2⟩))))), hT.congr fun q hq => ?_, okl h.z, kw, h.nl, hi', h.le, by rw [oz _ (.inr rfl)]; exact h.rl, fun q q1 q2 => have _tb := tb q q2; (r8 q (fun c => by unfold Prs at c; omega) (fun c => by have := c.num; omega) (fun c => by unfold Ph2 at c; omega) (fun c => by unfold InT at c; omega) (ne_of_toNat (by rw [show (68719478024 : W).toNat = 68719478024 from rfl]; omega)) (ne_of_toNat (by rw [show (68719478144 : W).toNat = 68719478144 from rfl]; omega)) (by omega)).trans (h.kt q q1 q2), R.hGd _ _ _ _ h.gd hl.rc hl.nl⟩
  · have hN : NmRd C s'.mem S R.f (ln ++ 10 :: l') { st with exprs := st.exprs.insert i t } := h.nms.congr R.hA rfl fun q hq => by
      rcases hq with ⟨x, x1, x2⟩ | x
      · rcases x with x | x | x | x | x
        · rcases x with x | x | x | x
          · exact o q (.inr (.inl x))
          · exact o q (.inr (.inr (.inl x)))
          · exact o q (.inr (.inr (.inr (.inl x))))
          · exact o q (.inr (.inr (.inr (.inr (.inl x)))))
        · exact o' q (by unfold Prs; omega) (by omega) (by omega) (by omega) (by omega)
        · exact o' q (by unfold Prs; omega) (by omega) (by omega) (by omega) (by omega)
        · exact absurd (BitVec.eq_of_toNat_eq x) x1
        · exact absurd x x2
      · subst x; exact o' _ (by unfold Prs; omega) (by omega) (by omega) (by omega) (by omega)
    exact { hN with good := by have := hN.good.step hl.rc hl.nl; exact this }
  · rcases hq with hq | rfl
    · exact o' q (by unfold Prs; omega) (by omega) (by omega) (by omega) (by omega)
    · exact o' _ (by unfold Prs; omega) (by omega) (by omega) (by omega) (by omega)
  · rcases hq with hq | rfl | rfl
    · exact o q (.inl hq)
    · exact o' _ (by unfold Prs; omega) (by omega) (by omega) (by omega) (by omega)
    · exact oz _ (.inr rfl)
end

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.TxtA.rd
#print axioms ConPanqueque.Lift.Front.TxtA.line
#print axioms ConPanqueque.Lift.Front.LnF.rd
#print axioms ConPanqueque.Lift.Front.RdI.expr
