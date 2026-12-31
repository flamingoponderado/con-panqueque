import ConPanqueque.Lift.Trial.Rk3Main

/-!
# Trial: from one input to the next

The program reads several texts, one after the other: its own (the pins and the built-in records), then the input.  Each is read by the same loop.  **`Bs`** is what is known between two of them, **`RdI.bs`** the end of a text, **`Bs.start`** the beginning of the next: the names keep their ids, the numbers of the names, levels and expressions begin again.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The table for the next text: `N` of its names are taken. -/
def Smre (S : Sm) (N : Nat) : Sm := { S with N := N }

/-- The constants of the loop for the next text. -/
def RdC.next {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) (Ok : List UInt8 → Prop) (nb x0 y0 : Nat) (Pv : (W → W) → Atoms → Nat → Prop)
    (hPv : ∀ m m' A A' B B', A.Ext A' → (∀ w e, Den C m A B w e → Den C m' A' B' w e) → PvW C nb x0 y0 m m' → Pv m A B → Pv m' A' B')
    (m0 : W → W) (tlo : Nat) (tl0 : 69793218560 ≤ tlo ∧ tlo % 8 = 0) (n0 : Nat) (Gd : Sm → List UInt8 → Prop)
    (hGd : ∀ (S : Sm) (ln l : List UInt8) (r : LineRec), Gd S (ln ++ 10 :: l) → lineRecord ln = some r → (10 : UInt8) ∉ ln → Gd (S.step r) l)
    (hOk : ∀ (S : Sm) (ln l : List UInt8), Gd S (ln ++ 10 :: l) → (10 : UInt8) ∉ ln → Ok ln) : RdC σ C X :=
  { R with Ok := Ok, hOk := hOk, nb := nb, x0 := x0, y0 := y0, Pv := Pv, hPv := hPv, m0 := m0, tlo := tlo, tl0 := tl0, n0 := n0, Gd := Gd, hGd := hGd }

/-- **Between two texts**: the engine, the table of the names with every number's id, the maps of the text just read. -/
structure Bs {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) (S : Sm) (s : St σ) (slot : Nat → Nat → Nat) (B : Nat) (P : SPar) (nn : Nat) (ty : Gh) (I : IdMap) (fs : State)
    (NE NL : Nat) (et : IdTable Expr) (lt : IdTable Level) : Prop where
  inv : FInv R.hctx R.hA R.hX slot R.cmp B S.nn R.env P R.Lp R.Rl nn ty R.b s I fs R.g R.lz R.c
  name : fs.atoms.name = R.f
  nl : P.nm = R.nl
  tab : ∃ A e, NmT C s.mem S.nn S.K A e
  ix : ∀ i, i < 268435456 → ld32 C s.mem (nmxA i) = some (nw (S.ix i)) ∧ S.ix i < S.nn
  z : S.ix 0 = 1
  nd : NmD S.K S.nn R.f
  inj : ∀ i j, R.f i = R.f j → i = j
  kn : Known S R.f
  w0 : s.mem 68719483488 = 0
  ex : ExRd C s.mem fs.atoms B NE et
  lv : LvRd C s.mem fs.atoms NL lt
  cls : ClsT C s.mem

/-- The words between two texts that nothing of `Bs` but the maps sees. -/
def StW (q : W) : Prop := RkW q ∨ (68719483136 ≤ q.toNat ∧ q.toNat < 68719483208) ∨ (68719483456 ≤ q.toNat ∧ q.toNat < 68719483512 ∧ q.toNat ≠ 68719483488) ∨ q.toNat = 68719483392 ∨
  (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l l' : List UInt8} {st st' : StateD} {p p' : W} {s s' : St σ}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL : Nat} {et : IdTable Expr} {lt : IdTable Level}

/-- **The end of a text.** -/
theorem RdI.bs (h : RdI R S l st p s slot B P nn ty I fs NE NL) (h0 : ∀ i, S.N ≤ i → i < 268435456 → ld32 C R.m0 (nmxA i) = some (nw (S.ix i)) ∧ S.ix i < S.nn) : Bs R S s slot B P nn ty I fs NE NL st.exprs st.levels := by
  obtain ⟨A, e, hM⟩ := h.nms.mem
  exact ⟨h.inv, h.name, h.nl, ⟨A, e, hM.tab⟩, fun i hi => by
    by_cases c : i < S.N
    · exact hM.rd i c
    · obtain ⟨a1, a2⟩ := h0 i (Nat.not_lt.mp c) hi
      exact ⟨(h.hi i (Nat.not_lt.mp c) hi).trans a1, a2⟩, hM.z, h.nms.good.now, h.nms.inj, h.nms.kn, h.nms.w0, h.ex, h.lv, h.cls⟩

open Classical in
/-- The engine does not see the words between two texts. -/
theorem FInv.between {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp} {nnm : Nat} {env : Env} {Lp : Nat → Nat} {Rl : Nat → W} {b : W} {g : State} {lz : List (Nat × Nat)} {c : Lsp}
    (h : FInv hctx hA hX slot cmp B nnm env P Lp Rl nn ty b s I fs g lz c) (hφ : SameF s.ffi s'.ffi) (o : ∀ q, ¬ StW q → s'.mem q = s.mem q) :
    FInv hctx hA hX slot cmp B nnm env { P with fe := s'.mem } Lp Rl nn ty b s' I fs g lz c := by
  have h1 : FInv hctx hA hX slot cmp B nnm env { P with fe := fun q => if Prs q then s.mem q else s'.mem q } Lp Rl nn ty b { s' with mem := fun q => if Prs q then s.mem q else s'.mem q } I fs g lz c := by
    refine h.namesU (s' := { s' with mem := fun q => if Prs q then s.mem q else s'.mem q }) hφ (fun q hq => ?_) ⟨h.nam.inj, h.nam.bd, fun i hi => ?_⟩
    · show (if Prs q then s.mem q else s'.mem q) = _
      split
      · rfl
      · next c => exact o q fun x => by unfold StW RkW at x; unfold NmU NmV RkW at hq; unfold Prs at c; omega
    · have w := watch_nat (c := i) (by have := h.nam.bd; omega)
      obtain ⟨w1, a1, a2⟩ := h.nam.watch i hi
      refine ⟨w1, ?_, a2⟩
      rw [← a1]
      refine ld64_congr' ?_
      have := h.nam.bd
      show (if Prs _ then s.mem _ else s'.mem _) = _
      split
      · rfl
      · exact o _ fun x => by unfold StW RkW at x; omega
  exact h1.prs (s' := s') (.refl _) fun q hq => (ite_eq_right hq).symm

/-- **The beginning of the next text.**  `N` of its names are taken, no expression, and the level zero. -/
theorem Bs.start (h : Bs R S s slot B P nn ty I fs NE NL et lt) (hφ : SameF s.ffi s'.ffi) (o : ∀ q, ¬ StW q → s'.mem q = s.mem q) {N : Nat} (hN0 : 1 ≤ N) (hN1 : N ≤ 268435456)
    (c1 : s'.mem 68719483136 = 0) (c2 : s'.mem 68719483144 = nw N) (c3 : s'.mem 68719483152 = 1) (l0 : ld32 C s'.mem (ll1A 0) = ld32 C s.mem (ll1A 0)) (l1 : ∀ i, 1 ≤ i → i < 134217728 → ld32 C s'.mem (ll1A i) = some 0)
    (hT : TxtA s'.mem p' l') (hnm : IdR st'.names N fun i => R.f (S.ix i)) (hex : st'.exprs = {}) (hlv : st'.levels = IdTable.singleton .zero)
    {Ok : List UInt8 → Prop} {nb x0 y0 : Nat} {Pv : (W → W) → Atoms → Nat → Prop} (hPv) {tlo : Nat} (tl0) {Gd : Sm → List UInt8 → Prop} (hGd) (hOk) (hZ : SvZ C Ok nb x0 y0 Pv s'.mem fs.atoms B st') (hrl : tlo ≤ (s'.mem 68719483616).toNat)
    (hg : Good R.f (Smre S N) l') (hg' : Gd (Smre S N) l') :
    RdI (R.next Ok nb x0 y0 Pv hPv s'.mem tlo tl0 S.nn Gd hGd hOk) (Smre S N) l' st' p' s' slot B { P with fe := s'.mem } nn ty I fs 0 1 := by
  have bd := h.inv.nam.bd
  have k1 : (68719483136 : W).toNat = 68719483136 := rfl
  have k3 : (68719483152 : W).toNat = 68719483152 := rfl
  have xi : ∀ i, i < 268435456 → ld32 C s'.mem (nmxA i) = ld32 C s.mem (nmxA i) := fun i hi => by
    have e := nmxA_nat (i := i) (by omega); have a := align8_toNat (nmxA i)
    exact ld32_congr (by omega) (o _ fun x => by unfold StW RkW at x; omega)
  obtain ⟨A, e, hM⟩ := h.tab
  have tab : NmT C s'.mem S.nn S.K A e := hM.frame R.hA fun q hq => o q fun x => by
    unfold StW RkW at x
    rcases hq with hq | hq | hq | hq
    · omega
    · omega
    · have := ownN hq; omega
    · omega
  refine ⟨h.inv.between hφ o, h.name, ⟨⟨A, e, tab, hN0, hN1, c2, h.z, fun i hi => ⟨(xi i (Nat.lt_of_lt_of_le hi hN1)).trans (h.ix i (Nat.lt_of_lt_of_le hi hN1)).1, (h.ix i (Nat.lt_of_lt_of_le hi hN1)).2⟩, fun i _ i2 w hw => ?_⟩, hg, h.inj, h.kn, hnm, (o _ (by unfold StW RkW; decide)).trans h.w0⟩, ?_, ?_,
    clsT_congr h.cls fun q q1 q2 => o q fun x => by unfold StW RkW at x; omega, hT, hZ, fun _ _ => rfl, h.nl, fun _ _ _ => rfl, Nat.le_refl _, hrl, fun _ _ _ => rfl, hg'⟩
  · obtain ⟨a1, a2⟩ := h.ix i i2
    obtain rfl := Option.some.inj (((xi i i2).trans a1).symm.trans hw)
    rw [nw64 (by omega)]; omega
  · rw [hex]
    exact ⟨c1, by decide, fun _ => .bvar 0, ⟨rfl, Std.HashMap.isEmpty_empty, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rw [hlv]
    obtain ⟨g, d, g1, g2, g3, -⟩ := h.lv.ex
    have g0 : g 0 = .zero := Option.some.inj ((g1.get? h.lv.pos).symm.trans h.lv.zero)
    refine ⟨c3, by decide, by decide, rfl, fun _ => .zero, fun _ => d 0, ⟨rfl, Std.HashMap.isEmpty_empty, fun i hi => ?_⟩, fun i hi => ?_, fun i hi => ?_, l1⟩
    · obtain rfl := Nat.lt_one_iff.mp hi; rfl
    · obtain rfl := Nat.lt_one_iff.mp hi
      obtain ⟨a1, a2, a3⟩ := g2 0 h.lv.pos
      have e := lvxA_nat (i := 0) (by omega); have a := align8_toNat (lvxA 0)
      exact ⟨(ld32_congr (by omega) (o _ fun x => by unfold StW RkW at x; omega)).trans a1, a2, a3.trans g0⟩
    · obtain rfl := Nat.lt_one_iff.mp hi
      obtain ⟨x, x0, x1, x2⟩ := g3 0 h.lv.pos
      exact ⟨x, x0, l0.trans x1, fun c => by have := x2 c; rwa [g0] at this⟩
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.bs
#print axioms ConPanqueque.Lift.Front.Bs.start
