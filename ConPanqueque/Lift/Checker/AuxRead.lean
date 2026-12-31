import ConPanqueque.Lift.Checker.AuxEnd
import ConPanqueque.Lift.Checker.NmF
import ConPanqueque.Lift.Checker.IbP1

/-!
# one of the program's own texts is read

**`aux_read_wp`**: the text of `len` bytes at `p` is read as an input, `N` of the names being taken; at the end the state is con-leche's for that text (`RdE` with nothing left).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The names with the numbers below `N` that have an id. -/
def tbN (ix : Nat → Nat) (f : Nat → Name) : Nat → IdTable Name
  | 0 => {}
  | N + 1 => if ix N = 0 then tbN ix f N else (tbN ix f N).insert N (f (ix N))

/-- con-leche's state when the numbers below `N` are taken that have an id. -/
def stN (ix : Nat → Nat) (f : Nat → Name) (N : Nat) : StateD := { StateD.init with names := tbN ix f N }

theorem tbN_names (ix : Nat → Nat) (f : Nat → Name) : ∀ N, IdN (tbN ix f N) N ix f
  | 0 => fun i => by rw [ite_eq_right fun c => Nat.not_lt_zero _ c.1]; simp [tbN, IdTable.get?]
  | N + 1 => fun i => by
    have h := tbN_names ix f N i
    unfold tbN
    split
    · next c =>
      rw [h]
      by_cases e : i = N
      · subst e; rw [ite_eq_right fun x => Nat.lt_irrefl _ x.1, ite_eq_right fun x => x.2 c]
      · have : i < N ↔ i < N + 1 := by omega
        simp only [this]
    · next c =>
      rw [IdTable.get?_insert]
      by_cases e : i = N
      · subst e; rw [ite_eq_left rfl, ite_eq_left ⟨Nat.lt_succ_self _, c⟩]
      · have : i < N ↔ i < N + 1 := by omega
        rw [ite_eq_right e, h]; simp only [this]

theorem stN_names (ix : Nat → Nat) (f : Nat → Name) (N : Nat) : IdN (stN ix f N).names N ix f := tbN_names ix f N

theorem stN_one {ix : Nat → Nat} {f : Nat → Name} (h0 : ix 0 ≠ 0) (h : f (ix 0) = .anonymous) : stN ix f 1 = StateD.init := by
  unfold stN tbN
  rw [ite_eq_right h0, h]; rfl

theorem Fd_fe_run {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : (Fd C Nm.prog (nm [102, 101, 95, 114, 117, 110]) [a] : PM σ W) = Nm.l_fe_run C a := by unfold Fd; rw [Nm.F_fe_run hctx]; rfl
theorem Fd_aux_read {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : (Fd C Nm.prog (nm [97, 117, 120, 95, 114, 101, 97, 100]) [a, b, c] : PM σ W) = Nm.l_aux_read C a b c := by unfold Fd; rw [Nm.F_aux_read hctx]; rfl

/-- The cells that `aux_read` writes, but for the one that is half a word. -/
def arL1 : List (W × W) := [(68719478816, 1), (68719478368, 0), (68719478376, 0), (68719478384, 0), (68719479176, 0), (68719478408, 314606354432)]
def arL2 (a b c : W) : List (W × W) := [(68719483480, a + b), (68719483616, a), (68719483568, 1), (68719478344, 1), (68719483136, 0), (68719483144, c), (68719483152, 1), (68719483184, 0)]

/-- The words of `aux_read` before the loop. -/
def ArW (q : W) : Prop := q.toNat = 68719478816 ∨ q.toNat = 68719478368 ∨ q.toNat = 68719478376 ∨ q.toNat = 68719478384 ∨ q.toNat = 68719479176 ∨ q.toNat = 68719478408 ∨ q.toNat = 313398394880 ∨
  q.toNat = 68719483480 ∨ q.toNat = 68719483616 ∨ q.toNat = 68719483568 ∨ q.toNat = 68719478344 ∨ q.toNat = 68719483136 ∨ q.toNat = 68719483144 ∨ q.toNat = 68719483152 ∨ q.toNat = 68719483184

theorem ArW.st {q : W} (h : ArW q) : StW q := by unfold ArW at h; unfold StW RkW; omega

theorem arL1_num : ∀ x ∈ arL1, ArW x.1 := by
  unfold arL1 ArW
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> decide
theorem arL2_num {a b c : W} : ∀ x ∈ arL2 a b c, ArW x.1 := by
  unfold arL2 ArW
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> decide

/-- What `aux_read` has written when the loop begins. -/
structure AxPr (C : Ctx) (a b c : W) (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  out : ∀ q, ¬ ArW q → s'.mem q = s.mem q
  n : s'.mem 68719478368 = 0
  nn : s'.mem 68719478376 = 0
  xn : s'.mem 68719479176 = 0
  lf : s'.mem 68719478408 = 314606354432
  xo : ld32 C s'.mem (rkxoA 0) = some 0
  fin : s'.mem 68719483480 = a + b
  rel : s'.mem 68719483616 = a
  nie : s'.mem 68719483136 = 0
  nnm : s'.mem 68719483144 = c
  nlv : s'.mem 68719483152 = 1

variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {Q : W → St σ → Prop}

/-- **`aux_read` up to its loop.** -/
theorem aux_read0 (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hI : ∀ s, X (nm [69, 114, 114]) 1 s) {a b c : W} (hK : ∀ s1, AxPr C a b c s s1 → wp (Nd.goLine C a) (fun _ s' => s'.mem 68719484776 = 0 → Q 0 s') X s1.dec.dec) : wp (Nm.l_aux_read C a b c) Q X s := by
  dsimp only [Nm.l_aux_read, Nm.s_aux_read]
  iterate 6 refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  refine wp_gen (P := fun s1 => s1.mem = mset s.mem arL1 ∧ s1.ffi = s.ffi) ⟨rfl, rfl⟩ fun s1 ⟨e1, f1⟩ => ?_
  have k0 : (rkxoA 0).toNat = 313398394880 := rkxoA_nat (r := 0) (by decide)
  have k1 := align8_toNat (rkxoA 0)
  obtain ⟨m2, a0, a1, a2, a3⟩ := st32_frame (C := C) (m := s1.mem) (a := rkxoA 0) 0 (by omega) (hA _ (by rw [k1]; omega) (by omega) (by omega))
  refine wp_upd (m := m2) a0 ?_
  iterate 8 refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  refine wp_gen (P := fun s2 => s2.mem = mset m2 (arL2 a b c) ∧ s2.ffi = s1.ffi) ⟨rfl, rfl⟩ fun s2 ⟨e2, f2⟩ => ?_
  have o1 : ∀ q, ¬ ArW q → s1.mem q = s.mem q := fun q hq => by rw [e1]; exact mset_out fun x hx c => hq (by rw [c]; exact arL1_num x hx)
  have o2 : ∀ q, ¬ ArW q → s2.mem q = s1.mem q := fun q hq => by
    rw [e2]; exact (mset_out fun x hx c => hq (by rw [c]; exact arL2_num x hx)).trans (a3 q (ne_of_toNat (by unfold ArW at hq; omega)))
  have g : ∀ q v : W, lastv (arL2 a b c) q = none → q ≠ align8 (rkxoA 0) → lastv arL1 q = some v → s2.mem q = v := fun q v h1 h2 h3 => by
    rw [e2, mset_val, h1]; show m2 q = v
    rw [a3 q h2, e1]; exact mset_get h3
  have hP : AxPr C a b c s s2 := ⟨f2.trans f1, fun q hq => (o2 q hq).trans (o1 q hq), g _ _ rfl (ne_of_toNat (by rw [k1, k0]; decide)) rfl, g _ _ rfl (ne_of_toNat (by rw [k1, k0]; decide)) rfl, g _ _ rfl (ne_of_toNat (by rw [k1, k0]; decide)) rfl,
    g _ _ rfl (ne_of_toNat (by rw [k1, k0]; decide)) rfl, by
      refine (ld32_congr (by omega) ?_).trans (a1.trans (by decide))
      rw [e2]; exact mset_out fun x hx c => by
        have : x.1.toNat < 68719483641 := by
          revert x; unfold arL2
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          intros; and_intros <;> decide
        rw [← c] at this; omega,
    by rw [e2]; exact mset_get rfl, by rw [e2]; exact mset_get rfl, by rw [e2]; exact mset_get rfl, by rw [e2]; exact mset_get rfl, by rw [e2]; exact mset_get rfl⟩
  refine wp_retS (wp_seqS ?_)
  rw [Fd_fe_run hctx]
  refine wp_call ?_
  dsimp only [Nm.l_fe_run, Nm.s_fe_run]
  exact wp_retS (wp_call ((hK s2 hP).imp (fun _ _ h => wp_pure (wp_pure (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hI _)) fun c => wp_pure (h (Decidable.not_not.mp c)))))) fun _ _ _ x => wp_throw (wp_throw x)))

/-- **A text of the program's own has been read**: con-leche reads it with the result `st'`; the table of the names is the text's; its records are saved. -/
structure AxE {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) (Pv : (W → W) → Atoms → Nat → Prop) (S : Sm) (N : Nat) (l : List UInt8) (p : W) (s s' : St σ) (S' : Sm) (st' : StateD) (slot : Nat → Nat → Nat) (B : Nat) (P : SPar) (nn : Nat) (ty : Gh) (I : IdMap) (fs : State)
    (NE NL : Nat) : Prop where
  bs : Bs R S' s' slot B P nn ty I fs NE NL st'.exprs st'.levels
  tab : S' = endS (Smre S N) l
  rd : parseLines (stN S.ix R.f N) l 1 = some st'
  nms : IdN st'.names S'.N S'.ix R.f
  lim : S'.N ≤ 268435456
  /-- nobody has stopped it -/
  stp : s'.mem 68719484776 = 0
  cnt : s'.mem 68719483144 = nw S'.N
  z : SvZ C (LineOf l) 0 0 0 Pv s'.mem fs.atoms B st'
  kw : ∀ q, KpW q → s'.mem q = s.mem q
  kt : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < p.toNat → s'.mem q = s.mem q

/-- **`aux_read`**: the text `l` at `p` is read, `N` of the names being taken. -/
theorem aux_read_wp {R : RdC σ C X} {Pv : (W → W) → Atoms → Nat → Prop} (hPv : ∀ m m' A A' B B', A.Ext A' → (∀ w e, Den C m A B w e → Den C m' A' B' w e) → Pv m A B → Pv m' A' B') {S : Sm} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL : Nat} {et : IdTable Expr} {lt : IdTable Level}
    (h : Bs R S s slot B P nn ty I fs NE NL et lt) (hF : ∀ s, X (nm [69, 114, 114]) 14 s) (hl1 : L1z C s.mem)
    {N : Nat} (hN0 : 1 ≤ N) (hN1 : N ≤ 268435456) {p : W} {l : List UInt8} (p1 : 69793218560 < p.toNat) (p8 : p.toNat % 8 = 0) (p2 : p.toNat + l.length + 1024 ≤ 86973087744) (ht : Ats (Bt s.mem p) 0 l) (hz : Bt s.mem p l.length = 0)
    (hg : Good R.f (Smre S N) l) (hv0 : Pv s.mem fs.atoms B) (hK : ∀ s' S' st' slot B P nn ty I fs NE NL, AxE R Pv S N l p s s' S' st' slot B P nn ty I fs NE NL → Q 0 s') : wp (Nm.l_aux_read C p (nw l.length) (nw N)) Q X s := by
  refine aux_read0 R.hctx R.hA R.hI fun s1 a => ?_
  have k3 : (68719483616 : W).toNat = 68719483616 := rfl
  have o : ∀ q, ¬ StW q → s1.mem q = s.mem q := fun q hq => a.out q fun c => hq c.st
  have ot : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86973087744 → s1.mem q = s.mem q := fun q q1 q2 => a.out q fun c => by unfold ArW at c; omega
  have ol : ∀ i, i < 134217728 → ld32 C s1.mem (ll1A i) = ld32 C s.mem (ll1A i) := fun i hi => by
    have := ll1A_nat (i := i) (by omega); have := align8_toNat (ll1A i)
    exact ld32_congr (by omega) (a.out _ fun c => by unfold ArW at c; omega)
  have ox : ∀ i, i < 2 ^ 30 → ld32 C s1.mem (xiA i) = ld32 C s.mem (xiA i) := fun i hi => by
    have := xiA_nat (i := i) (by omega); have := align8_toNat (xiA i)
    exact ld32_congr (by omega) (a.out _ fun c => by unfold ArW at c; omega)
  have b : ∀ k, k ≤ l.length → Bt s1.mem p k = Bt s.mem p k := fun k hk => by
    have e := off_nat (p := p) (k := k) (by omega)
    have a := align8_toNat (p + nw k)
    unfold Bt byt; rw [ot _ (by omega) (by omega)]
  have hT : TxtA s1.mem p l := ⟨by omega, p2, fun i hi => by rw [b _ (by omega)]; exact ht i hi, (b _ (Nat.le_refl _)).trans hz, a.fin, by rw [a.rel]; exact ⟨by omega, Nat.le_refl _⟩⟩
  have hZ : SvZ C (LineOf l) 0 0 0 Pv s1.mem fs.atoms B (stN S.ix R.f N) :=
    ⟨⟨a.n, by show 0 + 0 ≤ 33554431; decide, by rw [a.xn]; exact a.xo, 314606354432, 0, a.lf, by decide, by decide, by decide, a.xn, by decide, fun r hr => absurd hr (Nat.not_lt_zero _)⟩, Nat.zero_le _, Nat.zero_le _, hPv _ _ _ _ _ _ (.refl _) (fun _ _ hd => Nd.den_mem (fun q q1 q2 => a.out q fun c => by unfold ArW at c; omega) hd) hv0, by rw [a.nn]; decide⟩
  have h1 := h.start (s' := s1) (st' := stN S.ix R.f N) (by rw [a.ffi]; exact .refl _) o hN0 hN1 a.nie a.nnm a.nlv (ol 0 (by decide)) ⟨fun i hi => (ox i hi).trans (hl1.x i hi), fun i i1 i2 => (ol i i2).trans (hl1.l i i1 i2)⟩ hT (stN_names _ _ _) rfl rfl
    (fun m m' A A' B B' a1 a2 _ => hPv m m' A A' B B' a1 a2) (tlo := p.toNat) ⟨by omega, p8⟩ (Gd := Trc (Smre S N) l) Trc.step Trc.line hZ (by rw [a.rel]; exact Nat.le_refl _) hg ⟨[], .nil l, rfl⟩
  refine rd_all (out := parseLines (stN S.ix R.f N) l 1) (indOk hF) (fun S' l' st' q s' n' _ hr hl0 ⟨slot, B, P, nn, ty, I, fs, NE, NL, h2⟩ hs0 => ?_) (by decide) (fun c => by rw [c] at p1; exact absurd p1 (by decide)) rfl ⟨_, _, _, _, _, _, _, _, _, h1.at (s0 := s1.dec.dec) rfl rfl⟩
  obtain rfl := hl0 hs0
  have hr : parseLines (stN S.ix R.f N) l 1 = some st' := by rw [← hr]; unfold parseLines; rfl
  have hB := h2.bs fun i i1 i2 => by
    have e : S'.ix i = S.ix i := h2.gd.ix i1
    have n := h2.gd.nn
    obtain ⟨a1, a2⟩ := h.ix i i2
    refine ⟨?_, by rw [e]; exact Nat.lt_of_lt_of_le a2 n⟩
    have xi := nmxA_nat (i := i) (by omega); have ax := align8_toNat (nmxA i)
    rw [e, ← a1]
    exact ld32_congr (by omega) (o _ fun x => by unfold StW RkW at x; omega)
  exact hK s' S' st' slot B P nn ty I fs NE NL ⟨⟨hB.inv, hB.name, hB.nl, hB.tab, hB.ix, hB.z, hB.nd, hB.inj, hB.kn, hB.w0, hB.ex, hB.lv, hB.cls⟩, h2.gd.end, hr, h2.nms.st, h2.nms.mem.elim fun _ h => h.elim fun _ h => h.n1, hs0, h2.nms.mem.elim fun _ h => h.elim fun _ h => h.cnt, h2.z, fun q hq => (h2.kw q hq).trans (a.out q fun c => by unfold KpW at hq; unfold ArW at c; omega), fun q q1 q2 => (h2.kt q q1 q2).trans (ot q q1 (by omega))⟩
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.aux_read0
#print axioms ConPanqueque.Lift.Front.aux_read_wp
