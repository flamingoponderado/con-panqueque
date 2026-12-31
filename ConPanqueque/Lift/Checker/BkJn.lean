import ConPanqueque.Lift.Checker.BkJm

/-!
# one constructor of a class

**`Kx.CcR`**: a row of the constructors' table; **`Kx.classCtor`**: `ind_class_ctor` writes the row of the result of `classCtorOf`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_cc_entries (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 99, 95, 101, 110, 116, 114, 105, 101, 115]) [a, b, c] = Nm.l_ind_cc_entries C a b c := by unfold Fd; rw [Nm.F_ind_cc_entries hctx]; rfl
theorem Fd_ind_cc_kinds (hctx : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 99, 95, 107, 105, 110, 100, 115]) [a, b, c, d] = Nm.l_ind_cc_kinds C a b c d := by unfold Fd; rw [Nm.F_ind_cc_kinds hctx]; rfl
theorem Fd_ind_cc_agree (hctx : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 99, 95, 97, 103, 114, 101, 101]) [a, b, c, d, e] = Nm.l_ind_cc_agree C a b c d e := by unfold Fd; rw [Nm.F_ind_cc_agree hctx]; rfl

/-- The row `i` of the constructors. -/
def ccN (i : Nat) : W := 293735497728 + nw i <<< (5 : Nat)

theorem ccN_nat {i : Nat} (hi : i < 2 ^ 20) {o : W} (ho : o.toNat < 32) : (ccN i + o).toNat = 293735497728 + 32 * i + o.toNat := by
  have : (nw i <<< (5 : Nat) : W).toNat = 32 * i := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have e : (293735497728 : W).toNat = 293735497728 := rfl
  unfold ccN; rw [BitVec.toNat_add, BitVec.toNat_add, this]; omega

/-- An opening's variables are a list of variables. -/
theorem fvL_of {n d : Nat} {e R : Expr} {fvs : List Expr} (h : openPisAtFvars n e d = some (fvs, R)) : ∃ ds, fvs = fvL ds ∧ ds.length = n := by
  obtain ⟨h1, h2⟩ := ConLeche.Model.openPisAtFvars_vars _ h
  have : ∀ l : List Expr, (∀ x ∈ l, ∃ i T, x = .fvar i T) → ∃ ds, l = fvL ds := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons a l ih =>
      intro h
      obtain ⟨i, T, rfl⟩ := h a (.head _)
      obtain ⟨ds, rfl⟩ := ih fun x hx => h x (.tail _ hx)
      exact ⟨(i, T) :: ds, rfl⟩
  obtain ⟨ds, rfl⟩ := this fvs fun x hx => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    obtain ⟨T, q⟩ := h2 j x hj
    exact ⟨_, T, q⟩
  exact ⟨ds, rfl, by rw [← h1, fvL_len]⟩

/-- The class of a hypothesis exists. -/
theorem fkOf_lt {names : List Name} {ihs : List (Nat × Nat)} {i : Nat} {f : Expr} {t n N : Nat} (h : fkOf names ihs i f = some (.recursive t n)) (hB : ∀ p ∈ ihs, p.2 < N) : t < N := by
  unfold fkOf at h
  split at h
  · exact nomatch h
  · rename_i x t' _ e
    obtain ⟨rfl, -⟩ := ClassField.recursive.inj (Option.some.inj h)
    have : (x, t') ∈ ihs.filter (·.1 == i) := by rw [e]; exact .head _
    exact hB _ (List.mem_filter.1 this).1
  · exact nomatch h

theorem kdN_zero {ks : List ClassField} (h : kdN ks = 0) : ∀ j (hj : j < ks.length), ks[j] = .ordinary := fun j hj => by
  have h := List.filter_eq_nil_iff.1 (List.length_eq_zero_iff.1 h) ks[j] (List.getElem_mem hj)
  generalize ks[j] = k at *
  cases k with
  | ordinary => rfl
  | recursive t n => exact absurd h (by simp [kdC])

theorem kdN_le (ks : List ClassField) : kdN ks ≤ ks.length := List.length_filter_le ..

/-- The entries of one constructor of a class. -/
theorem enIx_eq (tv : List Expr) (tbl : List NestCtorNf) (M : TargetMajor) (n : Name) : (clN tv tbl M).nfs.filter (·.ctor == n) = (enIx tbl n (nfIx tv tbl M tbl.length)).map fun i => tbl.getD i default := by
  show (tbl.filter (nfE tv M)).filter _ = _
  rw [nfIx_eq]
  unfold enIx
  rw [List.filter_map]; rfl

theorem clN_getD (tv : List Expr) (tbl : List NestCtorNf) (Ms : List TargetMajor) (t : Nat) : ((Ms.map (clN tv tbl)).getD t default).ind = (Ms.getD t default).ind ∧ ((Ms.map (clN tv tbl)).getD t default).nPc = (Ms.getD t default).nPc ∧ ((Ms.map (clN tv tbl)).getD t default).lvls = (Ms.getD t default).lvls ∧ ((Ms.map (clN tv tbl)).getD t default).ds = (Ms.getD t default).ds := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Ms[t]? <;> exact ⟨rfl, rfl, rfl, rfl⟩

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The row at `a`** of the constructor `Y`, whose minor premise is the slot `n`. -/
structure Kx.CcR (x : Kx V G g0 s) (a : W) (Y : ClassCtor) (n : Nat) : Prop where
  kd : x.KdA (s.mem a) Y.kinds
  tD : ∃ w, ld32 C s.mem (a + 8) = some w ∧ x.D w Y.tyD
  tN : ∃ w, ld32 C s.mem (a + 12) = some w ∧ x.D w Y.tyN
  nF : ld32 C s.mem (a + 16) = some (nw Y.nF) ∧ Y.nF < 2 ^ 31
  nm : ∃ w, ld32 C s.mem (a + 20) = some w ∧ x.Nm w Y.cv.name
  sl : ld32 C s.mem (a + 24) = some (nw n)
  nr : ld32 C s.mem (a + 28) = some (nw (kdN Y.kinds))
  kl : Y.kinds.length = Y.nF
  op : ∃ d fvs R, openPisAtFvars Y.nF Y.tyN d = some (fvs, R)

/-- A row stays where its words do. -/
theorem Kx.CcR.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {i : Nat} (hi : i < 2 ^ 20) {Y : ClassCtor} {n : Nat} (h : x.CcR (ccN i) Y n) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q, 293735497728 + 32 * i ≤ q.toNat → q.toNat < 293735497728 + 32 * i + 32 → ¬ Z q) : y.CcR (ccN i) Y n := by
  have r : ∀ o : W, o.toNat < 32 → o.toNat % 4 = 0 → ld32 C s'.mem (ccN i + o) = ld32 C s.mem (ccN i + o) := fun o o1 o2 => by
    have e := ccN_nat hi o1
    have e8 := align8_toNat (ccN i + o)
    exact ld32_congr (by omega) (hl.ps _ (by unfold Pst; omega) (hZ _ (by omega) (by omega)))
  have r0 : s'.mem (ccN i) = s.mem (ccN i) := by
    have e := ccN_nat hi (o := 0) (by decide)
    rw [show ccN i + 0 = ccN i from BitVec.add_zero _, show (0 : W).toNat = 0 from rfl] at e
    exact hl.ps _ (by unfold Pst; omega) (hZ _ (by omega) (by omega))
  obtain ⟨⟨f, a1, a2⟩, ⟨w1, b1, b2⟩, ⟨w2, c1, c2⟩, ⟨d1, d2⟩, ⟨w3, e1, e2⟩, f1, g1, h1, h2⟩ := h
  exact ⟨⟨f, by rw [r0]; exact hl.wa a1 hk, a2⟩, ⟨w1, (r 8 (by decide) (by decide)).trans b1, hl.den b2⟩, ⟨w2, (r 12 (by decide) (by decide)).trans c1, hl.den c2⟩, ⟨(r 16 (by decide) (by decide)).trans d1, d2⟩, ⟨w3, (r 20 (by decide) (by decide)).trans e1, hl.nm e2⟩,
    (r 24 (by decide) (by decide)).trans f1, (r 28 (by decide) (by decide)).trans g1, h1, h2⟩

/-- The words of a row. -/
def CcZ (i : Nat) (q : W) : Prop := 293735497728 + 32 * i ≤ q.toNat ∧ q.toNat < 293735497728 + 32 * i + 32

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The seven stores of a row.** -/
theorem Kx.ccWr (x : Kx V G g0 s) {i : Nat} (hi : i < 2 ^ 20) {a : W} (ha : a = ccN i) {v0 v1 v2 v3 v4 v5 v6 : W} (h1 : v1.toNat < 2 ^ 32) (h2 : v2.toNat < 2 ^ 32) (h3 : v3.toNat < 2 ^ 32) (h4 : v4.toNat < 2 ^ 32) (h5 : v5.toNat < 2 ^ 32) (h6 : v6.toNat < 2 ^ 32) :
    ∃ m0 m1 m2 m3 m4 m5 m6, ConPanqueque.Lift.st64 C s.mem a v0 = some m0 ∧ ConPanqueque.Lift.st32 C m0 (a + 8) v1 = some m1 ∧ ConPanqueque.Lift.st32 C m1 (a + 12) v2 = some m2 ∧ ConPanqueque.Lift.st32 C m2 (a + 16) v3 = some m3 ∧ ConPanqueque.Lift.st32 C m3 (a + 20) v4 = some m4 ∧ ConPanqueque.Lift.st32 C m4 (a + 24) v5 = some m5 ∧ ConPanqueque.Lift.st32 C m5 (a + 28) v6 = some m6 ∧
      (∃ y : Kx V G g0 (⟨m6, s.clock, s.ffi⟩ : St σ), x.Le x.top (CcZ i) y) ∧ m6 (ccN i) = v0 ∧ ld32 C m6 (ccN i + 8) = some v1 ∧ ld32 C m6 (ccN i + 12) = some v2 ∧ ld32 C m6 (ccN i + 16) = some v3 ∧ ld32 C m6 (ccN i + 20) = some v4 ∧ ld32 C m6 (ccN i + 24) = some v5 ∧ ld32 C m6 (ccN i + 28) = some v6 := by
  subst ha
  have e : ∀ o : W, o.toNat < 32 → (ccN i + o).toNat = 293735497728 + 32 * i + o.toNat := fun o h => ccN_nat hi h
  have e0 := e 0 (by decide)
  rw [show ccN i + 0 = ccN i from BitVec.add_zero _, show (0 : W).toNat = 0 from rfl] at e0
  have e8 : (ccN i + 8).toNat = 293735497728 + 32 * i + 8 := e 8 (by decide)
  have e12 : (ccN i + 12).toNat = 293735497728 + 32 * i + 12 := e 12 (by decide)
  have e16 : (ccN i + 16).toNat = 293735497728 + 32 * i + 16 := e 16 (by decide)
  have e20 : (ccN i + 20).toNat = 293735497728 + 32 * i + 20 := e 20 (by decide)
  have e24 : (ccN i + 24).toNat = 293735497728 + 32 * i + 24 := e 24 (by decide)
  have e28 : (ccN i + 28).toNat = 293735497728 + 32 * i + 28 := e 28 (by decide)
  clear e
  generalize ccN i + 8 = a1 at *; generalize ccN i + 12 = a2 at *; generalize ccN i + 16 = a3 at *; generalize ccN i + 20 = a4 at *; generalize ccN i + 24 = a5 at *; generalize ccN i + 28 = a6 at *; generalize ccN i = a0 at *
  have al := fun a : W => align8_toNat a
  have ne : ∀ {a b : W}, a.toNat ≠ b.toNat → a ≠ b := fun h e => h (congrArg _ e)
  obtain ⟨p0, y0, l0, -, -⟩ := x.st64 (Z := CcZ i) (k := x.top) (a := a0) (v := v0) (by omega) (by unfold Pln Cel BvW; omega) (by unfold Arn; omega) fun _ => by unfold CcZ; omega
  obtain ⟨m1, p1, r1, f1, k1, y1, l1, -⟩ := y0.st32P (k := y0.top) (a := a1) v1 (by omega) (by omega) (by omega)
  obtain ⟨m2, p2, r2, f2, k2, y2, l2, -⟩ := y1.st32P (k := y1.top) (a := a2) v2 (by omega) (by omega) (by omega)
  obtain ⟨m3, p3, r3, f3, k3, y3, l3, -⟩ := y2.st32P (k := y2.top) (a := a3) v3 (by omega) (by omega) (by omega)
  obtain ⟨m4, p4, r4, f4, k4, y4, l4, -⟩ := y3.st32P (k := y3.top) (a := a4) v4 (by omega) (by omega) (by omega)
  obtain ⟨m5, p5, r5, f5, k5, y5, l5, -⟩ := y4.st32P (k := y4.top) (a := a5) v5 (by omega) (by omega) (by omega)
  obtain ⟨m6, p6, r6, f6, k6, y6, l6, -⟩ := y5.st32P (k := y5.top) (a := a6) v6 (by omega) (by omega) (by omega)
  have z : ∀ a : W, 293735497728 + 32 * i ≤ a.toNat → a.toNat < 293735497728 + 32 * i + 32 → ∀ q, q = align8 a → CcZ i q := fun a h1 h2 q hq => by subst hq; have := al a; unfold CcZ; omega
  refine ⟨_, m1, m2, m3, m4, m5, m6, p0, p1, p2, p3, p4, p5, p6, ⟨y6, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((((l0.trans (l1.mono (Nat.le_refl _) (z a1 (by omega) (by omega))) l0.top).trans (l2.mono (Nat.le_refl _) (z a2 (by omega) (by omega))) (Nat.le_trans l0.top l1.top)).trans (l3.mono (Nat.le_refl _) (z a3 (by omega) (by omega))) (Nat.le_trans (Nat.le_trans l0.top l1.top) l2.top)).trans (l4.mono (Nat.le_refl _) (z a4 (by omega) (by omega)))
      (Nat.le_trans (Nat.le_trans (Nat.le_trans l0.top l1.top) l2.top) l3.top)).trans (l5.mono (Nat.le_refl _) (z a5 (by omega) (by omega))) (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans l0.top l1.top) l2.top) l3.top) l4.top)).trans (l6.mono (Nat.le_refl _) (z a6 (by omega) (by omega))) (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans l0.top l1.top) l2.top) l3.top) l4.top) l5.top))
  · have n : ∀ a : W, 293735497728 + 32 * i + 8 ≤ a.toNat → a0 ≠ align8 a := fun a h => ne (by have := al a; omega)
    exact (k6 _ (n a6 (by omega))).trans ((k5 _ (n a5 (by omega))).trans ((k4 _ (n a4 (by omega))).trans ((k3 _ (n a3 (by omega))).trans ((k2 _ (n a2 (by omega))).trans ((k1 _ (n a1 (by omega))).trans (upd1_self ..))))))
  · rw [f6 _ (by omega) (ne (by omega)), f5 _ (by omega) (ne (by omega)), f4 _ (by omega) (ne (by omega)), f3 _ (by omega) (ne (by omega)), f2 _ (by omega) (ne (by omega)), r1, lo32_of h1]
  · rw [f6 _ (by omega) (ne (by omega)), f5 _ (by omega) (ne (by omega)), f4 _ (by omega) (ne (by omega)), f3 _ (by omega) (ne (by omega)), r2, lo32_of h2]
  · rw [f6 _ (by omega) (ne (by omega)), f5 _ (by omega) (ne (by omega)), f4 _ (by omega) (ne (by omega)), r3, lo32_of h3]
  · rw [f6 _ (by omega) (ne (by omega)), f5 _ (by omega) (ne (by omega)), r4, lo32_of h4]
  · rw [f6 _ (by omega) (ne (by omega)), r5, lo32_of h5]
  · rw [r6, lo32_of h6]

theorem Kx.D.w32 {x : Kx V G g0 s} {w : W} {t : Expr} (h : x.D w t) : w.toNat < 2 ^ 32 := (x.args_lt _ h).2

theorem Kx.Nm.w32 {x : Kx V G g0 s} {w : W} {n : Name} (h : x.Nm w n) : w.toNat < 2 ^ 32 := by obtain ⟨k, rfl, hk, -⟩ := h; rw [nw_toNat (by omega)]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- **`ind_class_ctor`.** -/
theorem Kx.classCtor (x : Kx V G g0 s) {names : List Name} {tv : List Expr} {Ms : List TargetMajor} {js : List Nat} (hR : x.RcS names tv Ms js) (hkl : names.length < 65536) (hnl : tv.length < 65536) {env : Env} (hok : ∀ M ∈ Ms, MjOk env tv.length names.length M)
    {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (hW : x.Wks H st l t) {F0 F : Name → Nat → W} (him : x.Im F) {lo : Nat} {p : W} {sl : List ClassSlot} (hq : s.mem 292057776448 = p) (hS : x.SlT lo p sl) (hF : MkM F0 F sl) (hB : IhB Ms.length sl)
    {c : Nat} (hc : c < Ms.length) (hc2 : c < 2 ^ 20) (hI : x.NfI c (nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size)) {q0 : Nat} (h16 : ld32 C s.mem (cxN c + 16) = some (nw q0)) {j : Nat} (hj : j < Ms[c].ctors.length) (hq0 : q0 + j < 2 ^ 20) :
    wp (Nm.l_ind_class_ctor C (nw c) (nw j)) (fun _ s' => ∃ (y : Kx V G g0 s') (Y : ClassCtor) (n : Nat) (ihs : List (Nat × Nat)), x.Le x.top (CcZ (q0 + j)) y ∧ y.CcR (ccN (q0 + j)) Y n ∧ n < sl.length ∧ (minHits sl c Ms[c].ctors[j].1.name = [(n, ihs)] ∧ Y.cv = Ms[c].ctors[j].1 ∧ Y.nF = Ms[c].ctors[j].2) ∧ (∀ i (h : i < Y.kinds.length) t n, Y.kinds[i] = .recursive t n → t < Ms.length) ∧
      ∀ (ops : CheckerOps CheckM) (env : Env) (p : BlockShape) (fts : List Expr) (rd : ClassRead) (g : Nat → Option Expr), p.memberNames = names → p.nP = tv.length → p.k = names.length → (∀ M ∈ Ms, M.pfvs = tv) → SlRs g rd.slots sl →
        classCtorOf ops env p fts rd (Ms.map (clN tv st.ctorNfs.toList)) c Ms[c].ctors[j] = .ok Y) X s := by
  have hx := x.th; have x8 := x.t8
  have own : ∀ {s2 : St σ} {y : Kx V G g0 s2}, x.Le x.top NoW y → ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776696 ∧ q.toNat % 8 = 0 → ld64 C s2.mem q = some (s.mem q) := fun l q h => (Kx.dm ‹_› _ _ ⟨h.1, by omega, h.2.2⟩).trans (congrArg some (l.ps _ (by unfold Pst; omega) id))
  obtain ⟨hi, nn, hM⟩ := id hR.ms
  obtain ⟨-, r32⟩ := hM.wd (.refl x : x.Le x.top NoW x) (Nat.le_refl _) hc
  obtain ⟨-, ⟨lw, lv1, lv2⟩, ⟨-, dsT⟩, ⟨nd1, nd2⟩, -, -, mb1, ⟨⟨-, d1, d2, d3⟩, d4⟩, ⟨-, nc2⟩, -⟩ := hM.2.2.2.2.2 c hc
  have r32 := (r32 32 (by decide) (by decide)).2
  have hMl : Ms.length < 2 ^ 31 := by have h0 := hM.2.1; have h1 := hM.2.2.1; have h2 := hM.2.2.2.1; omega
  have hget : Ms[c].ctors[j]? = some Ms[c].ctors[j] := List.getElem?_eq_getElem hj
  obtain ⟨okt, -, okc, okl⟩ := hok Ms[c] (List.getElem_mem hc)
  obtain ⟨nW, tyW, lpW, g1, g2, g3, g4, g5, g6, g7, g8⟩ := d4 j _ (List.getElem?_eq_getElem hj)
  have hctm := List.getElem_mem hj
  have hnm0 := g2
  have hixl := nfIx_len (tv := tv) (tbl := st.ctorNfs.toList) (M := Ms[c]) (n := st.ctorNfs.size)
  have hixm := nfIx_lt (tv := tv) (tbl := st.ctorNfs.toList) (M := Ms[c]) (n := st.ctorNfs.size)
  have hN := hW.nl
  generalize hix : nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size = ix at *
  generalize s.mem (msA (s.mem 292057776472) c + 32) = cd at *
  generalize hct : Ms[c].ctors[j] = ct at *
  have a16 := cxN_nat hc2 (o := 16) (by decide)
  dsimp only [Nm.l_ind_class_ctor, Nm.s_ind_class_ctor]
  refine wp_ev (own (.refl x) 292057776472 (by decide)) (wp_ev (by exact r32) (wp_ev (by exact g1) (wp_ev (by exact g5) (wp_ev ((congrArg (ld32 C s.mem) (BitVec.add_zero (cxN c))).trans hI.1) (wp_retS ?_)))))
  -- the entries
  refine wp_call ((x.dec.room1 (n := ix.length) (by omega)).imp (fun e s1 ⟨y1, a1, a2, a3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  have l1 : x.Le x.top NoW y1 := x.le_dec.trans a1 (Nat.le_refl _)
  have a2 : e.toNat = x.top := a2
  have l1d := l1.trans (y1.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  have hI1 : y1.dec.NfI c ix := hI.keep hc2 l1d (Nat.le_refl _) fun q _ _ q' => q'.elim
  have hnfB := hI.2.2.bf
  have e8 : s1.dec.mem (cxN c + 8) = s.mem (cxN c + 8) := by
    have a8 := cxN_nat hc2 (o := 8) (by decide)
    exact l1d.ps _ (by unfold Pst; rw [a8, show (8 : W).toNat = 8 from rfl]; omega) id
  refine wp_call ((y1.dec.ccEntries (hW.no l1d (Nat.le_refl _)) hc2 hI1 hixm (l1d.nm g2) a3 (by omega) (by rw [e8]; have := hnfB.2.2; omega)).imp (fun ne s2 ⟨y2, b1, b2, b3, b4⟩ => ?_) fun _ _ _ q => wp_throw q)
  subst b3
  have l2 : x.Le x.top NoW y2 := l1d.trans b1 (Nat.le_of_eq a2.symm)
  have hLl : (enIx st.ctorNfs.toList ct.1.name ix).length ≤ ix.length := (List.filter_sublist).length_le
  have hLm : ∀ i ∈ enIx st.ctorNfs.toList ct.1.name ix, i < st.ctorNfs.size := fun i h => hixm i (List.mem_filter.1 h).1
  have hE0 := enIx_eq tv st.ctorNfs.toList Ms[c] ct.1.name
  rw [show st.ctorNfs.toList.length = st.ctorNfs.size from Array.length_toList, hix] at hE0
  generalize enIx st.ctorNfs.toList ct.1.name ix = L at *
  refine wp_ite (fun _ => wp_throw (G.hE _ _)) fun n0 => ?_
  have hL0 : 0 < L.length := Nat.pos_of_ne_zero fun h => n0 (by rw [h]; rfl)
  have v0 := b4.2 0 hL0
  rw [ad4_zero, show L.getD 0 0 = L[0] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL0]; rfl] at v0
  have h0m := hLm L[0] (List.getElem_mem hL0)
  obtain ⟨-, -, -, tyN, -, -, -, -, -, -, -, f7, f8, -⟩ := hW.nf L[0] h0m
  have an := nfA_nat (i := L[0]) (by omega)
  have a20 : (nfA L[0] + 20).toNat = 293198626816 + 32 * L[0] + 20 := by rw [BitVec.toNat_add, an, show (20 : W).toNat = 20 from rfl]; omega
  refine wp_ev v0 (wp_ev (a := tyN) ((l2.half (a := nfA L[0] + 20) (by omega) (by omega) fun _ q => q.elim).trans f7) (wp_popS ?_))
  have etb : st.ctorNfs.toList.getD L[0] default = st.ctorNfs[L[0]] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h0m)]; rfl
  rw [← etb] at f8
  generalize hTy : (st.ctorNfs.toList.getD L[0] default).ty = TyN at *
  -- the minor premise
  show wp (PM.call (Nm.l_ind_tget C nW (nw 16 + nw c)) _ _) _ _ _
  rw [nwA]
  have l2d := l2.trans (y2.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine y2.callR (y2.dec.tget (l2d.im him noImW) (l2d.nm g2) (t := 16 + c) (by omega) (by omega)) fun w2 s3 y3 c1 c2 _ hw2 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun w20 => wp_ite (fun _ => wp_throw (G.hE _ _)) fun w21 => wp_popS ?_
  rw [hF.2] at hw2
  obtain ⟨n, ihs, m1, m2, m3, m4⟩ := mkW_one (hw2 ▸ w20) (hw2 ▸ w21)
  rw [m2] at hw2
  subst hw2
  have l3 := l2.trans (c1 x.top NoW) (Nat.le_refl _)
  have hihs := hB c _ ihs (List.mem_of_getElem? m4)
  -- the fields
  refine wp_call ((y3.dec.room1 (n := ct.2) g6).imp (fun fv s4 ⟨y4, h1, h2, h3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have h2 : fv.toNat = y3.top := h2
  have l34 : y3.Le y3.top NoW y4 := y3.le_dec.trans h1 (Nat.le_refl _)
  have l4 := l3.trans l34 l3.top
  have t3 := y3.t8; have t4 := y4.th; have t48 := y4.t8
  have hnF : ct.2 < 2 ^ 31 := by have := h3.2.1; have := h3.2.2; omega
  refine wp_ev ((own l4 292057776168 (by decide)).trans (congrArg some hR.np)) (wp_ev ((own l4 292057776128 (by decide)).trans (congrArg some hR.k)) (wp_popS (wp_seqS ?_)))
  show wp (PM.call (Fd C Nm.prog _ [nw ct.2, tyN, nw tv.length + nw names.length, fv]) _ _) _ _ _
  rw [Fd_ix_open_pis G.hctx, nwA]
  have l4d := l4.trans (y4.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine wp_call ((y4.dec.openPis g6 (i := tv.length + names.length) (by omega) (l4d.den f8) (out := fv) ⟨h3.1, h3.2.1, by have := h3.2.2; show _ ≤ y4.top; omega⟩ (k := y3.top) (by omega)).imp (fun w5 s5 ⟨y5, i1, i2⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun w50 => wp_pure ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨-, fvs, R, i3, -, -, i4⟩ := i2.resolve_left fun h => w50 h.1
  obtain ⟨ds, rfl, hds⟩ := fvL_of i3
  have l35 : y3.Le y3.top NoW y5 := (l34.trans (y4.le_dec (k := y3.top) (Z := NoW)) (Nat.le_refl _)).trans i1 (Nat.le_refl _)
  have l5 := l3.trans l35 l3.top
  have fvB : fv.toNat + 4 * ct.2 ≤ y5.top := by have := h3.2.2; have : y4.top ≤ y5.top := i1.top; omega
  clear h1 h3 i1 i2 a1 a3 b1
  show wp _ _ _ _
  -- the kinds
  show wp (PM.call (Nm.l_xalloc C ((nw ct.2 + 1) <<< (3 : Nat))) _ _) _ _ _
  refine wp_call ((y5.dec.room8 (n := ct.2) g6).imp (fun kp s6 ⟨y6, o1, o2, o3⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  have o2 : kp.toNat = y5.top := o2
  have l56 : y5.Le y5.top NoW y6 := y5.le_dec.trans o1 (Nat.le_refl _)
  have t5 := y5.t8
  have l6 := l5.trans l56 l5.top
  have l56d := l56.trans (y6.le_dec (k := y5.top) (Z := NoW)) (Nat.le_refl _)
  have l6d := l6.trans (y6.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  show wp (PM.call (Fd C Nm.prog _ [nw (n + 1) - 1, fv, nw ct.2, kp]) _ _) _ _ _
  rw [Fd_ind_cc_kinds G.hctx, show nw (n + 1) - 1 = nw n by rw [← nwA]; exact BitVec.add_sub_cancel .., ← hds]
  have hR6 := hR.no l6d
  obtain ⟨pn, pn1, pn2⟩ := id hR.nm
  obtain ⟨m5, m6⟩ := List.getElem?_eq_some_iff.1 m4
  have hSo := hS.2.2.2.2 n m5
  rw [m6] at hSo
  obtain ⟨-, -, -, ⟨iq, iq1, ⟨iq2, iq3, iq4, -⟩, -⟩, -⟩ := hSo
  have l65 := l6.top; have l55 := l5.top
  have eiq : s6.dec.mem (soA p n + 16) = iq := by
    obtain ⟨-, k1, -⟩ := hS.wd (l6d.mono (Nat.le_refl _) fun _ q => q.elim : x.Le x.top ClcZ y6.dec) m5
    exact k1.trans iq1
  refine wp_call ((y6.dec.ccKinds (names := names) (pn := pn) ((l6d.ps _ (by unfold Pst; decide) id).trans pn1) (l6d.nm0 pn2 (Nat.le_refl _)) hR6.k (p := p) (lo := lo) ((l6d.ps _ (by unfold Pst; decide) id).trans hq) (l6d.slT (Nat.le_refl _) hS) m5 m6 (fun q hq => Nat.lt_trans (hihs.2 q hq) hMl)
    (l56d.ts i4 (Nat.le_refl _)) (by omega) (d := kp) ⟨by omega, by have := y5.tl; omega, by have := o3.2.2; show _ ≤ y6.top; omega⟩ (by omega) (by omega) (by rw [eiq]; omega) (pn2.imp_right fun h => by have := h.1.2.2; omega)).imp (fun nr s7 ⟨y7, p1, p2, ks, p3, p4, p5, p6⟩ => wp_popS ?_) fun _ _ _ q => wp_throw q)
  subst p6
  have p2 : y7.top = y6.top := p2
  have l57 : y5.Le y5.top NoW y7 := l56d.trans p1 (Nat.le_of_eq o2.symm)
  have l7 := l5.trans l57 l5.top
  have hkN : kdN ks < 2 ^ 32 := by have := kdN_le ks; omega
  have hkt : ∀ i (h : i < ks.length), ∀ t n, ks[i] = .recursive t n → t < Ms.length := fun i h t n e => fkOf_lt ((p4 i (p3 ▸ h) h).trans (congrArg some e)) hihs.2
  have l27 : y2.Le y2.top NoW y7 := ((c1 y2.top NoW).trans l35 (Nat.le_of_eq c2.symm)).trans l57 (by have := l35.top; have := c2; omega)
  -- the nodes
  refine wp_seqS (wp.imp (Q := fun r s8 => ∃ y8 : Kx V G g0 s8, y7.Le y7.top NoW y8 ∧ r = SR.norm [nw (kdN ks), kp, fv, nw n, tyN, nw L.length, e, nw ct.2, nW, cd + nw j <<< (4 : Nat), nw c, nw j] ∧ ∀ i ∈ L, ∀ j (h : j < ds.length) (h' : j < ks.length), FdP names tv Ms (fvL ds) ds[j].2 (st.ctorNfs.toList.getD i default).ty j ks[j]) ?_ ?_ fun _ _ _ q => q)
  · refine wp_ite (fun k0 => wp_pure ⟨y7, .refl _, by rw [← hds], fun i _ j h h' => ?_⟩) fun _ => ?_
    · rw [kdN_zero (nw_inj (a := kdN ks) (b := 0) hkN (by decide) k0) j h']; trivial
    · show wp (PM.call (Fd C Nm.prog _ [fv, nw ds.length, kp, e, nw L.length]) _ _) _ _ _
      rw [Fd_ind_cc_agree G.hctx]
      have l7d := l7.trans (y7.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
      have yd := y7.le_dec (k := y7.top) (Z := NoW)
      obtain ⟨kf, kf1, kf2⟩ := p5
      refine wp_call ((y7.dec.ccAgree (hR.no l7d) (ks := ks) ⟨kf, yd.wa kf1 (Nat.le_refl _), kf2⟩ p3 (by omega) (yd.ts (l57.ts i4 (Nat.le_refl _)) (Nat.le_refl _)) (yd.wa (l27.wa b4 (Nat.le_refl _)) (Nat.le_refl _)) (hW.no l7d (Nat.le_refl _)) hLm (d0 := tv.length + names.length) (R := R) (fun i0 h => ?_) hkt).imp (fun _ s8 ⟨y8, q1, q2⟩ => wp_pure ⟨y8, yd.trans q1 (Nat.le_refl _), by rw [← hds], q2⟩) fun _ _ _ q => wp_throw q)
      rw [List.getElem?_eq_getElem hL0] at h
      obtain rfl := Option.some.inj h
      rw [hTy, hds]; exact i3
  rintro _ s8 ⟨y8, q1, rfl, q2⟩
  have l8 := l7.trans q1 l7.top
  clear g1 g2 g3 g4 g5 g7 g8 f7 v0 b2 c2 r32
  obtain ⟨nW', tyW', lpW', g1', g2', g3', g4', -, -, g7', g8'⟩ := (l8.dsc (Nat.le_refl _) d4 d1 d2 d3) j _ hget
  obtain ⟨t1, t2⟩ := hM.wd l8 (Nat.le_refl _) hc
  show wp _ _ _ _
  refine wp_ev (by exact g3') (wp_ev (own l8 292057776472 (by decide)) (wp_ev ((t1 28 (by decide) (by decide)).trans mb1) (wp_popS (wp_seqS (wp.imp (Q := fun r s9 => ∃ (y9 : Kx V G g0 s9) (T' : W), y8.Le y8.top NoW y9 ∧ r = SR.norm [T', nw (kdN ks), kp, fv, nw n, tyN, nw L.length, e, nw ct.2, nW, cd + nw j <<< (4 : Nat), nw c, nw j] ∧ y9.D T' (targetCtorAt Ms[c] ct.1)) ?_ ?_ fun _ _ _ q => q)))))
  · unfold targetCtorAt
    cases hmb : Ms[c].member with
    | some m =>
      have hm := okt m hmb
      exact wp_ite (fun h => absurd (nw_inj (a := m + 1) (b := 0) (by omega) (by decide) h) (Nat.succ_ne_zero _)) fun _ => wp_pure ⟨y8, _, .refl _, rfl, g4'⟩
    | none =>
      refine wp_ite (fun _ => ?_) fun h => absurd rfl h
      refine wp_ev (by exact g7') (wp_ev (own l8 292057776472 (by decide)) (wp_ev ((t1 4 (by decide) (by decide)).trans lv1) ?_))
      show wp (PM.call (Fd C Nm.prog _ [tyW', lpW', lw]) _ _) _ _ _
      rw [Fd_xo_instlv G.hctx]
      have yd := y8.le_dec (k := y8.top) (Z := NoW)
      exact y8.call (y8.dec.instlvZ (yd.den g4') (yd.nms g8') (yd.lz (l8.lvs lv2).lz) (okl _ hctm)) fun T' s9 y9 z1 z2 => wp_pure ⟨y9, T', z1, rfl, z2⟩
  rintro _ s9 ⟨y9, T', z1, rfl, z2⟩
  have l9 := l8.trans z1 l8.top
  obtain ⟨t1', t2'⟩ := hM.wd l9 (Nat.le_refl _) hc
  show wp _ _ _ _
  refine wp_ev (own l9 292057776472 (by decide)) (wp_ev ((t1' 16 (by decide) (by decide)).trans nd1) (wp_ev (own l9 292057776472 (by decide)) (wp_ev (t2' 8 (by decide) (by decide)).2 ?_)))
  generalize s.mem (msA (s.mem 292057776472) c + 8) = dp at *
  show wp (PM.call (Fd C Nm.prog _ [nw Ms[c].ds.length, T', dp, 0]) _ _) _ _ _
  rw [Fd_ix_inst_pis G.hctx]
  have l9d := l9.trans (y9.le_dec (k := x.top) (Z := NoW)) (Nat.le_refl _)
  refine wp_call ((y9.dec.instPis (as := Ms[c].ds) (T := targetCtorAt Ms[c] ct.1) (by omega) okc ((y9.le_dec (k := 0) (Z := NoW)).den z2) (l9d.ts dsT (Nat.le_refl _)) (.inl rfl) (fun h => absurd rfl h) (k := y9.top) (.inl rfl) (Nat.le_refl _)).imp (fun tD s10 ⟨u, u1, u2⟩ => wp_ite (fun _ => wp_throw (G.hE _ _)) fun w0 => ?_) fun _ _ _ q => wp_throw q)
  obtain ⟨-, D, TyD, k1, -, k2, -⟩ := u2.resolve_left fun h => w0 h.1
  have l9u : y9.Le y9.top NoW u := y9.le_dec.trans u1 (Nat.le_refl _)
  have l10 := l9.trans l9u l9.top
  have l5u : y5.Le y5.top NoW u := ((l57.trans q1 l57.top).trans z1 (Nat.le_trans l57.top q1.top)).trans l9u (Nat.le_trans (Nat.le_trans l57.top q1.top) z1.top)
  have l7u : y7.Le y7.top NoW u := (q1.trans z1 q1.top).trans l9u (Nat.le_trans q1.top z1.top)
  have uTy : u.D tyN TyN := l10.den f8
  refine wp_ev ((l10.half (a := cxN c + 16) (by rw [a16, show (16 : W).toNat = 16 from rfl]; omega) (by rw [a16, show (16 : W).toNat = 16 from rfl]; omega) fun _ q => q.elim).trans h16) ?_
  obtain ⟨kf, kf1, kf2⟩ := p5
  have ukf := l7u.wa kf1 (Nat.le_refl _)
  have hnm : u.Nm nW ct.1.name := l10.nm hnm0
  obtain ⟨m0, m1', m2', m3', m4', m5', m6', r0, r1, r2, r3, r4, r5, r6, ⟨o, o1'⟩, e0, e8', e12, e16, e20, e24, e28⟩ := u.ccWr hq0 (a := 293735497728 + (nw q0 + nw j) <<< (5 : Nat)) (by rw [nwA]; rfl) (v0 := kp) (v1 := tD) (v2 := tyN) (v3 := nw ct.2) (v4 := nW) (v5 := nw n) (v6 := nw (kdN ks)) k2.w32 uTy.w32 (by rw [nw_toNat (by omega)]; omega) hnm.w32 (by have := hS.2.1; have := hS.2.2.1; have := hS.2.2.2.1; rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat hkN]; exact hkN)
  refine wp_upd (by exact r0) (wp_upd (by exact r1) (wp_upd (by exact r2) (wp_upd (by exact r3) (wp_upd (by exact r4) (wp_upd (by exact r5) (wp_upd (by exact r6) (wp_pure ?_)))))))
  refine ⟨o, ⟨ct.1, ct.2, ks, TyD, TyN⟩, n, ihs, l10.no.trans o1' l10.top, ⟨⟨kf, ?_, kf2⟩, ⟨tD, e8', o1'.den k2⟩, ⟨tyN, e12, o1'.den uTy⟩, ⟨e16, hnF⟩, ⟨nW, e20, o1'.nm hnm⟩, e24, e28, p3.trans hds, ⟨_, _, R, i3⟩⟩, m5, ⟨m1, rfl, by first | exact hds.symm | exact hds | (show ct.2 = _; omega)⟩, hkt, fun ops env p fts rd g h1 h2 h3 h4 h5 => ?_⟩
  · show o.Wa (m6' (ccN (q0 + j))) _ _
    rw [e0]; exact o1'.wa ukf (Nat.le_refl _)
  -- the reference
  have hMc : (Ms.map (clN tv st.ctorNfs.toList)).getD c default = clN tv st.ctorNfs.toList Ms[c] := by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc]; rfl
  obtain ⟨i0, Lt, rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.1 hL0)
  refine ctorOf_of (e0 := st.ctorNfs.toList.getD i0 default) (es := Lt.map fun i => st.ctorNfs.toList.getD i default) (s := n) (ihs := ihs) (fvs := fvL ds) (R := R) (ks := ks) (tyD := TyD) (by rw [hMc]; exact hE0) (by rw [h5.hits]; exact m1) ?_ (p3.trans fvL_len.symm) (fun i hi hi' => ?_) (fun i hi => ?_) ?_ |>.trans (by rw [show (st.ctorNfs.toList.getD i0 default).ty = TyN from hTy])
  · rw [show (st.ctorNfs.toList.getD i0 default).ty = TyN from hTy, h2, h3]; exact i3
  · have hi2 : i < ds.length := by rwa [fvL_len] at hi
    rw [fvL_get hi2, h1]; exact p4 i hi2 hi'
  · have hi2 : i < ds.length := p3 ▸ hi
    refine FdP.ok (names := names) (tv := tv) (Ms := Ms) (T := ds[i].2) (List.cons_ne_nil _ _) (fun e he => ?_) ?_ (clN_getD tv _ Ms) (fun t tele hk => ?_) ops env p fts h1
    · have he : e ∈ (i0 :: Lt).map fun i => st.ctorNfs.toList.getD i default := he
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 he
      exact q2 i' hi' i hi2 hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [fvL_len]; exact hi2), Option.getD_some, fvL_get hi2]; rfl
    · have ht := hkt i hi t tele hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht]
      show (clN tv st.ctorNfs.toList Ms[t]).pfvs = tv
      exact h4 Ms[t] (List.getElem_mem ht)
  · rw [hMc]
    show instPisWith Ms[c].ds (targetCtorAt Ms[c] ct.1) = _
    rw [instMax_with, k1]; rfl

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.ccWr
#print axioms ConPanqueque.Lift.Front.Kx.classCtor
