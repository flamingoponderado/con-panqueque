import ConPanqueque.Lift.Checker.BkJn

/-!
# the constructors of all classes

**`Kx.clssCtors`** (`ind_classes_ctors`): the rows of all constructors, class after class; **`Kx.CtG.ref`**: they are the result of `classesCtors`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_ind_class_ctor (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [105, 110, 100, 95, 99, 108, 97, 115, 115, 95, 99, 116, 111, 114]) [a, b] = Nm.l_ind_class_ctor C a b := by unfold Fd; rw [Nm.F_ind_class_ctor hctx]; rfl

/-- The number of constructors before the class `c`. -/
def cB (Ms : List TargetMajor) (c : Nat) : Nat := ((Ms.take c).map fun M => M.ctors.length).sum

theorem cB_succ {Ms : List TargetMajor} {c : Nat} (h : c < Ms.length) : cB Ms (c + 1) = cB Ms c + Ms[c].ctors.length := by
  unfold cB
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append, List.sum_append]
  show _ + (Ms[c].ctors.length + 0) = _
  rw [Nat.add_zero]

theorem cB_le {Ms : List TargetMajor} {c : Nat} : ∀ {d : Nat}, c ≤ d → d ≤ Ms.length → cB Ms c ≤ cB Ms d
  | 0, h, _ => by obtain rfl := Nat.le_zero.1 h; exact Nat.le_refl _
  | d + 1, h, h' => by
    rcases Nat.lt_or_eq_of_le h with q | rfl
    · rw [cB_succ (by omega)]; exact Nat.le_trans (cB_le (Nat.le_of_lt_succ q) (by omega)) (Nat.le_add_right _ _)
    · exact Nat.le_refl _

/-- A place among all constructors is one class and one constructor. -/
theorem cB_inj {Ms : List TargetMajor} {c c' j j' : Nat} (h : c < Ms.length) (h' : c' < Ms.length) (hj : j < Ms[c].ctors.length) (hj' : j' < Ms[c'].ctors.length) (e : cB Ms c + j = cB Ms c' + j') : c = c' ∧ j = j' := by
  rcases Nat.lt_trichotomy c c' with q | rfl | q
  · have := cB_le (Ms := Ms) (c := c + 1) (d := c') q (by omega); rw [cB_succ h] at this; omega
  · exact ⟨rfl, by omega⟩
  · have := cB_le (Ms := Ms) (c := c' + 1) (d := c) q (by omega); rw [cB_succ h'] at this; omega

/-- What the reference says of the constructor `j` of the class `c`. -/
def CtRef (names : List Name) (tv : List Expr) (tbl : List NestCtorNf) (Ms : List TargetMajor) (sl : List ClassSlot) (c : Nat) (ct : ConstantVal × Nat) (Y : ClassCtor) : Prop :=
  ∀ (ops : CheckerOps CheckM) (env : Env) (p : BlockShape) (fts : List Expr) (rd : ClassRead) (g : Nat → Option Expr), p.memberNames = names → p.nP = tv.length → p.k = names.length → (∀ M ∈ Ms, M.pfvs = tv) → SlRs g rd.slots sl →
    classCtorOf ops env p fts rd (Ms.map (clN tv tbl)) c ct = .ok Y

/-- The cells of the constructors' rows. -/
def CtsZ (q : W) : Prop := (293668388864 ≤ q.toNat ∧ q.toNat < 293735497728 ∧ q.toNat % 32 = 16) ∨ (293735497728 ≤ q.toNat ∧ q.toNat < 293769052160)

theorem CtsZ.rs {q : W} (h : CtsZ q) : RsI q := .inl (by unfold CtsZ at h; unfold RsZ; omega)

theorem CtsZ.nim {q : W} (h : CtsZ q) : ¬ ImW q := fun z => by have := ownIm z; unfold CtsZ at h; omega

theorem CcZ.cts {i : Nat} (hi : i < 2 ^ 20) {q : W} (h : CcZ i q) : CtsZ q := by unfold CcZ at h; unfold CtsZ; omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The first `Q` rows** are the constructors `Y`, with their minor premises `N`. -/
def Kx.CtG (x : Kx V G g0 s) (names : List Name) (tv : List Expr) (tbl : List NestCtorNf) (Ms : List TargetMajor) (sl : List ClassSlot) (Q : Nat) (Y : Nat → ClassCtor) (N : Nat → Nat × List (Nat × Nat)) : Prop :=
  ∀ c (h : c < Ms.length) j (hj : j < Ms[c].ctors.length), cB Ms c + j < Q → x.CcR (ccN (cB Ms c + j)) (Y (cB Ms c + j)) (N (cB Ms c + j)).1 ∧ (N (cB Ms c + j)).1 < sl.length ∧
    (minHits sl c Ms[c].ctors[j].1.name = [N (cB Ms c + j)] ∧ (Y (cB Ms c + j)).cv = Ms[c].ctors[j].1 ∧ (Y (cB Ms c + j)).nF = Ms[c].ctors[j].2) ∧ (∀ i (h : i < (Y (cB Ms c + j)).kinds.length) t n, (Y (cB Ms c + j)).kinds[i] = .recursive t n → t < Ms.length) ∧ CtRef names tv tbl Ms sl c Ms[c].ctors[j] (Y (cB Ms c + j))

/-- The rows stay where their words do. -/
theorem Kx.CtG.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {names : List Name} {tv : List Expr} {tbl : List NestCtorNf} {Ms : List TargetMajor} {sl : List ClassSlot} {Q : Nat} {Y : Nat → ClassCtor} {N : Nat → Nat × List (Nat × Nat)} (h : x.CtG names tv tbl Ms sl Q Y N) (hQ : Q ≤ 2 ^ 20) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k)
    (hZ : ∀ q : W, 293735497728 ≤ q.toNat → q.toNat < 293735497728 + 32 * Q → ¬ Z q) : y.CtG names tv tbl Ms sl Q Y N := fun c hc j hj hq => by
  obtain ⟨h1, h2⟩ := h c hc j hj hq
  exact ⟨h1.keep (by omega) hl hk fun q q1 q2 => hZ q (by omega) (by omega), h2⟩

/-- One more row. -/
theorem Kx.CtG.snoc {x : Kx V G g0 s} {y : Kx V G g0 s'} {names : List Name} {tv : List Expr} {tbl : List NestCtorNf} {Ms : List TargetMajor} {sl : List ClassSlot} {c j : Nat} (hc : c < Ms.length) (hj : j < Ms[c].ctors.length) {Y : Nat → ClassCtor} {N : Nat → Nat × List (Nat × Nat)} (h : x.CtG names tv tbl Ms sl (cB Ms c + j) Y N) (hQ : cB Ms c + j < 2 ^ 20) {k : Nat} (hl : x.Le k (CcZ (cB Ms c + j)) y) (hk : x.top ≤ k)
    {Y0 : ClassCtor} {n : Nat} {ihs : List (Nat × Nat)} (h1 : y.CcR (ccN (cB Ms c + j)) Y0 n) (h2 : n < sl.length) (h3 : minHits sl c Ms[c].ctors[j].1.name = [(n, ihs)] ∧ Y0.cv = Ms[c].ctors[j].1 ∧ Y0.nF = Ms[c].ctors[j].2) (h5 : ∀ i (h : i < Y0.kinds.length) t n, Y0.kinds[i] = .recursive t n → t < Ms.length) (h4 : CtRef names tv tbl Ms sl c Ms[c].ctors[j] Y0) :
    y.CtG names tv tbl Ms sl (cB Ms c + (j + 1)) (fun i => if i = cB Ms c + j then Y0 else Y i) (fun i => if i = cB Ms c + j then (n, ihs) else N i) := fun c' hc' j' hj' hq => by
  dsimp only
  by_cases e : cB Ms c' + j' = cB Ms c + j
  · obtain ⟨rfl, rfl⟩ := cB_inj hc' hc hj' hj e
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact ⟨h1, h2, h3, h5, h4⟩
  · rw [ite_eq_right e, ite_eq_right e]
    exact (h.keep (Nat.le_of_lt hQ) hl hk fun q q1 q2 z => by unfold CcZ at z; omega) c' hc' j' hj' (by omega)

/-- The constructors, class by class. -/
def ctYs (Ms : List TargetMajor) (Y : Nat → ClassCtor) : List (List ClassCtor) := (List.range Ms.length).map fun c => (List.range (Ms.getD c default).ctors.length).map fun j => Y (cB Ms c + j)

/-- **The rows are the result of `classesCtors`.** -/
theorem Kx.CtG.ref {x : Kx V G g0 s} {names : List Name} {tv : List Expr} {tbl : List NestCtorNf} {Ms : List TargetMajor} {sl : List ClassSlot} {Y : Nat → ClassCtor} {N : Nat → Nat × List (Nat × Nat)} (h : x.CtG names tv tbl Ms sl (cB Ms Ms.length) Y N)
    {ops : CheckerOps CheckM} {env : Env} {p : BlockShape} {fts : List Expr} {rd : ClassRead} {g : Nat → Option Expr} (h1 : p.memberNames = names) (h2 : p.nP = tv.length) (h3 : p.k = names.length) (h4 : ∀ M ∈ Ms, M.pfvs = tv) (h5 : SlRs g rd.slots sl) :
    classesCtors ops env p fts rd (Ms.map (clN tv tbl)) 0 (Ms.map (clN tv tbl)) = .ok (ctYs Ms Y) := by
  refine classesOf_of (by unfold ctYs; rw [List.length_map, List.length_range, List.length_map]) fun c hc hc' => ?_
  have hc2 : c < Ms.length := by rwa [List.length_map] at hc
  have eg : Ms.getD c default = Ms[c] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2]; rfl
  have ey : (ctYs Ms Y)[c] = (List.range Ms[c].ctors.length).map fun j => Y (cB Ms c + j) := by refine (List.getElem_map ..).trans ?_; rw [List.getElem_range, eg]
  rw [ey, List.getElem_map, Nat.zero_add]
  show classCtorsOf ops env p fts rd _ c Ms[c].ctors = _
  refine ctorsOf_of (by rw [List.length_map, List.length_range]) fun j hj hj' => ?_
  rw [List.getElem_map, List.getElem_range]
  exact (h c hc2 j hj (by have := cB_le (Ms := Ms) (c := c + 1) (d := Ms.length) hc2 (Nat.le_refl _); rw [cB_succ hc2] at this; omega)).2.2.2.2 ops env p fts rd g h1 h2 h3 h4 h5

/-- What the stage reads stays while only its own tables and the small map change. -/
theorem Kx.RcS.rsI {x : Kx V G g0 s} {y : Kx V G g0 s'} {names : List Name} {tv : List Expr} {Ms : List TargetMajor} {js : List Nat} (h : x.RcS names tv Ms js) (hl : x.Le x.top RsI y) (hm : y.Mem names) : y.RcS names tv Ms js := by
  have c : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776480 → s'.mem q = s.mem q := fun q hq => hl.ps _ (by unfold Pst; omega) fun z => by have := z.num; omega
  obtain ⟨a1, a2, ⟨pn, a3, a4⟩, a5, ⟨hi, n, a6⟩, a7, a8, a9, a10⟩ := h
  exact ⟨hl.s0 (fun z => by have := z.num; revert this; decide) a1, hm, ⟨pn, (c _ (by decide)).trans a3, hl.nm0 a4 (Nat.le_refl _)⟩, (c _ (by decide)).trans a5, ⟨hi, n, by rw [c _ (by decide)]; exact hl.msT (Nat.le_refl _) a6⟩, by rw [c _ (by decide)]; exact hl.ts a7 (Nat.le_refl _),
    by rw [c _ (by decide)]; exact ⟨a8.1, a8.2.1, Nat.le_trans a8.2.2 hl.top⟩, (c _ (by decide)).trans a9, a10⟩

theorem Kx.Le.cx16 {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {c : Nat} (hc : c < 2 ^ 20) (hZ : ∀ q : W, q.toNat = 293668388864 + 32 * c + 16 → ¬ Z q) : ld32 C s'.mem (cxN c + 16) = ld32 C s.mem (cxN c + 16) := by
  have e : (cxN c + 16).toNat = 293668388864 + 32 * c + 16 := cxN_nat hc (o := 16) (by decide)
  have a := align8_toNat (cxN c + 16)
  exact ld32_congr (by omega) (hl.ps _ (by unfold Pst; omega) (hZ _ (by omega)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- **`ind_classes_ctors`.** -/
theorem Kx.clssCtors (x : Kx V G g0 s) {names : List Name} {tv : List Expr} {Ms : List TargetMajor} {js : List Nat} (hR : x.RcS names tv Ms js) (hkl : names.length < 65536) (hnl : tv.length < 65536) {env : Env} (hok : ∀ M ∈ Ms, MjOk env tv.length names.length M)
    {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (hW : x.Wks H st l t) {F : Name → Nat → W} (him : x.Im F) (hF1 : ∀ n, F n 1 = posW (names.findIdx? (· == n))) (h0 : ∀ n c, F n (16 + c) = 0) {lo : Nat} {p : W} {sl : List ClassSlot} (hq : s.mem 292057776448 = p) (hS : x.SlT lo p sl) (hsn : s.mem 292057776456 = nw sl.length) (hB : IhB Ms.length sl)
    (hnc : s.mem 292057776464 = nw Ms.length) (hc2 : Ms.length < 2 ^ 20) (hI : ∀ c (h : c < Ms.length), x.NfI c (nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size)) :
    wp (Nm.l_ind_classes_ctors C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top RsI y ∧ (∃ F', y.Im F' ∧ MkM F F' sl) ∧ cB Ms Ms.length < 2 ^ 20 ∧ s.mem 292057776536 = nw (cB Ms Ms.length) ∧ (∀ c (h : c < Ms.length), y.NfI c (nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size) ∧ ld32 C s'.mem (cxN c + 16) = some (nw (cB Ms c))) ∧
      ∃ Y N, y.CtG names tv st.ctorNfs.toList Ms sl (cB Ms Ms.length) Y N) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  dsimp only [Nm.l_ind_classes_ctors, Nm.s_ind_classes_ctors]
  refine wp_retS (wp_seqS ?_)
  refine wp_call (((x.dec.minMarks (F := F) ((x.le_dec (k := 0) (Z := NoW)).im him noImW) h0 hq ((x.le_dec (k := x.top) (Z := NoW)).slT (Nat.le_refl _) hS) hsn hB (Nat.le_of_lt hc2))).imp (fun _ s1 ⟨r, r1, F', r2, r3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have xr : x.Le x.top ImW r := x.le_dec.trans r1 (Nat.le_refl _)
  have nI : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292058824704 → ¬ ImW q := fun q h z => by have := ownIm z; omega
  have cr : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776696 → s1.mem q = s.mem q := fun q h => xr.ps _ (by unfold Pst; omega) (nI q ⟨h.1, by omega⟩)
  have rR : r.RcS names tv Ms js := hR.rsI (xr.mono (Nat.le_refl _) fun _ q => .inr q) (r2.mem fun n => by rw [r3.1 n 1 (by decide)]; exact hF1 n)
  have rW : r.Wks H st l t := hW.rs (xr.mono (Nat.le_refl _) fun _ q => .inr q)
  have rS : r.SlT lo p sl := xr.slT (Nat.le_refl _) hS
  have rI : ∀ c (h : c < Ms.length), r.NfI c (nfIx tv st.ctorNfs.toList Ms[c] st.ctorNfs.size) := fun c h => (hI c h).keep (by omega) xr (Nat.le_refl _) fun q q1 q2 z => by have := ownIm z; omega
  obtain ⟨hi, nn, hM⟩ := id rR.ms
  show wp _ _ _ _
  refine wp_ev ((r.dm s1.mem 292057776464 (by decide)).trans (congrArg some ((cr _ (by decide)).trans hnc))) (wp_popS (wp_seqS ?_))
  refine wp_count (a := 0) (b := 2) (n := Ms.length) (by omega) (fun i vs s5 => i ≤ Ms.length ∧ vs = [nw i, nw (cB Ms i), nw Ms.length] ∧ ∃ y : Kx V G g0 s5, r.Le r.top CtsZ y ∧ cB Ms i < 2 ^ 20 ∧ (∀ c, c < i → ld32 C s5.mem (cxN c + 16) = some (nw (cB Ms c))) ∧ ∃ Y N, y.CtG names tv st.ctorNfs.toList Ms sl (cB Ms i) Y N)
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, r, .refl _, by show 0 < 2 ^ 20; decide, fun c h => absurd h (Nat.not_lt_zero _), fun _ => default, fun _ => default, fun c _ j _ h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, y1, y2, y3, Y, N, y4⟩
    show wp _ _ _ _
    refine wp_ev (y.dm s5.mem 292057776536 (by decide)) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => wp_pure ?_)
    have e5 : s5.mem 292057776536 = s.mem 292057776536 := (y1.ps _ (by unfold Pst; decide) (by unfold CtsZ; decide)).trans (cr _ (by decide))
    refine ⟨y, (xr.mono (Nat.le_refl _) fun _ q => .inr q).trans (y1.mono (Nat.le_refl _) fun _ q => q.rs) xr.top, ⟨F', y1.im r2 fun _ q => q.nim, r3⟩, y2, e5.symm.trans (Classical.not_not.1 q), fun c h => ⟨(rI c h).keep (by omega) y1 (Nat.le_refl _) fun q q1 q2 z => by unfold CtsZ at z; omega, y3 c h⟩, Y, N, y4⟩
  rintro i vs s5 hi' ⟨-, rfl, y, y1, y2, y3, Y, N, y4⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := CtsZ)) y1.top
  have c5 : ∀ q : W, 292057776128 ≤ q.toNat ∧ q.toNat < 292057776696 ∧ q.toNat % 8 = 0 → ld64 C s5.dec.mem q = some (s1.mem q) := fun q h => (y.dec.dm _ _ ⟨h.1, by omega, h.2.2⟩).trans (congrArg some (xd.ps _ (by unfold Pst; omega) fun z => by unfold CtsZ at z; omega))
  obtain ⟨t1, -⟩ := hM.wd xd (Nat.le_refl _) hi'
  obtain ⟨-, -, -, -, -, -, -, -, ⟨nc1, nc2⟩, -⟩ := hM.2.2.2.2.2 i hi'
  have hct : Ms[i].ctors.length < 2 ^ 31 := by omega
  refine wp_ev (c5 292057776472 (by decide)) (wp_ev ((t1 40 (by decide) (by decide)).trans nc1) (wp_ite (fun _ => wp_throw (G.hE _ _)) fun q => ?_))
  have hlt : cB Ms i + Ms[i].ctors.length < 2 ^ 20 := by
    refine Classical.byContradiction fun h => q ?_
    show nw (2 ^ 20) ≤ nw (cB Ms i) + nw Ms[i].ctors.length
    rw [nwA]; exact (nw_leI (by omega) (by omega)).2 (by omega)
  have a16 : (cxN i + 16).toNat = 293668388864 + 32 * i + 16 := cxN_nat (by omega) (o := 16) (by decide)
  obtain ⟨m', u1, u2, -, -, u, u3, -⟩ := y.dec.st32P (k := y.dec.top) (a := cxN i + 16) (nw (cB Ms i)) (by omega) (by omega) (by omega)
  rw [lo32_of (by rw [nw_toNat (by omega)]; omega)] at u2
  have u3 := u3.mono (Z' := fun q => q.toNat = 293668388864 + 32 * i + 16) (Nat.le_refl _) fun q e => by subst e; have := align8_toNat (cxN i + 16); omega
  have yu := (y.le_dec (k := y.top) (Z := fun q : W => q.toNat = 293668388864 + 32 * i + 16)).trans u3 (Nat.le_refl _)
  have ru := y1.trans (yu.mono (Nat.le_refl _) (Z' := CtsZ) fun q e => by unfold CtsZ; omega) y1.top
  refine wp_upd (by exact u1) (wp_popS (wp_seqS ?_))
  refine wp_count (a := 0) (b := 1) (n := Ms[i].ctors.length) (by omega) (fun j vs s6 => j ≤ Ms[i].ctors.length ∧ vs = [nw j, nw Ms[i].ctors.length, nw i, nw (cB Ms i), nw Ms.length] ∧ ∃ z : Kx V G g0 s6, r.Le r.top CtsZ z ∧ (∀ c, c < i + 1 → ld32 C s6.mem (cxN c + 16) = some (nw (cB Ms c))) ∧ ∃ Y N, z.CtG names tv st.ctorNfs.toList Ms sl (cB Ms i + j) Y N)
    (fun j vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, u, ru, fun c h => ?_, Y, N, y4.keep (by omega) yu (Nat.le_refl _) fun q q1 _ e => by omega⟩
  rotate_right
  · by_cases e : c = i
    · subst e; exact u2
    · exact (yu.cx16 (by omega) fun q e e' => by omega).trans (y3 c (by omega))
  rotate_left
  · rintro vs s6 ⟨-, rfl, z, z1, z2, Y, N, z3⟩
    show wp _ _ _ _
    rw [← cB_succ hi'] at z3
    exact wp_pure ⟨hi', by rw [← e1, cB_succ hi', ← nwA]; rfl, z, z1, by rw [cB_succ hi']; exact hlt, z2, Y, N, z3⟩
  rintro j vs s6 hj ⟨-, rfl, z, z1, z2, Y, N, z3⟩
  have zd := (z.le_dec (k := z.top) (Z := NoW)).trans (z.dec.le_dec (k := z.top) (Z := NoW)) (Nat.le_refl _)
  have xz : r.Le r.top CtsZ z.dec.dec := z1.trans (zd.mono (Nat.le_refl _) fun _ q => q.elim) z1.top
  have xzR := xz.mono (Nat.le_refl _) (Z' := RsI) fun _ q => q.rs
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog _ [nw i, nw j]) _ _) _ _ _
  rw [Fd_ind_class_ctor G.hctx]
  have q0 : cB Ms i + j < 2 ^ 20 := by omega
  refine wp_call ((z.dec.dec.classCtor (F0 := F) (F := F') (rR.rsI xzR (xz.mem rR.im fun _ q => q.nim)) hkl hnl hok (rW.rs xzR) (xz.im r2 fun _ q => q.nim) (lo := lo) (p := p) (sl := sl) ((xz.ps _ (by unfold Pst; decide) (by unfold CtsZ; decide)).trans ((cr _ (by decide)).trans hq)) (xz.slT (Nat.le_refl _) rS) r3 hB hi' (by omega)
    ((rI i hi').keep (by omega) xz (Nat.le_refl _) fun q q1 q2 z => by unfold CtsZ at z; omega) (q0 := cB Ms i) (z2 i (Nat.lt_succ_self _)) hj q0).imp (fun _ s7 ⟨o, Y0, n, ihs, o1, o2, o3, o4, o6, o5⟩ => wp_pure (wp_pure ?_)) fun _ _ _ q => wp_throw q)
  have zo := (zd.mono (Nat.le_refl _) fun _ q => q.elim).trans o1 (Nat.le_refl _)
  exact ⟨hj, by rw [← e1]; rfl, o, z1.trans (zo.mono (Nat.le_refl _) fun _ q => q.cts q0) z1.top, fun c h => (zo.cx16 (by omega) fun q e e' => by unfold CcZ at e'; omega).trans (z2 c h), _, _, z3.snoc hi' hj q0 zo (Nat.le_refl _) o2 o3 o4 o6 o5⟩

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.CtG.ref
#print axioms ConPanqueque.Lift.Front.Kx.clssCtors
