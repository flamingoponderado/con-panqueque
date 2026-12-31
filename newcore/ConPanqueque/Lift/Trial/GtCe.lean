import ConPanqueque.Lift.Trial.GtNr
import ConPanqueque.Lift.Trial.GtBq
import ConLeche.Model.OfListCert
import ConLeche.Model.DivModCert

/-!
# Trial: certificates, in the model

A closed statement `∀ tys, E` that holds in the model gives con-leche's rows of a certificate (**`Crt.tele`**, **`Crt.cert`**).  `dmR`: the statements of `Nat.div`, `Nat.mod`, `Nat.gcd` and the bit operations.
-/

namespace ConPanqueque.Lift.Front
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model SetTheory
open NM.L2 (ClB)

/-! ### What the closed statement resolves -/

theorem res_of_abs {env : Env} {i : Nat} : ∀ {e : Expr} {k : Nat}, (e.abstract1 i k).constsResolve env = true → (∀ ty, (i, ty) ∈ e.fvarLeaves → ty.constsResolve env = true) → e.constsResolve env = true := by
  intro e
  induction e with
  | fvar j ty _ =>
    intro k h hl
    by_cases e : j = i
    · subst e; simp only [Expr.constsResolve]; exact hl ty (by simp [Expr.fvarLeaves])
    · simpa [Expr.abstract1, e] using h
  | app f a ih1 ih2 | lam f a ih1 ih2 | forallE f a ih1 ih2 =>
    intro k h hl
    simp only [Expr.abstract1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 h.1 fun ty x => hl ty (by simp only [Expr.fvarLeaves, List.mem_append]; exact .inl x), ih2 h.2 fun ty x => hl ty (by simp only [Expr.fvarLeaves, List.mem_append]; exact .inr x)⟩
  | letE t v b ih1 ih2 ih3 =>
    intro k h hl
    simp only [Expr.abstract1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 h.1.1 fun ty x => hl ty (by simp only [Expr.fvarLeaves, List.mem_append]; exact .inl (.inl x)), ih2 h.1.2 fun ty x => hl ty (by simp only [Expr.fvarLeaves, List.mem_append]; exact .inl (.inr x))⟩,
      ih3 h.2 fun ty x => hl ty (by simp only [Expr.fvarLeaves, List.mem_append]; exact .inr x)⟩
  | proj n j e ih =>
    intro k h hl
    simp only [Expr.abstract1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2 fun ty x => hl ty (by simpa only [Expr.fvarLeaves] using x)⟩
  | _ => intro k h _; simpa [Expr.abstract1] using h

theorem closeT_leaf {tys : List Expr} {E : Expr} (hE : LeavesIn tys E) : ∀ {rest : List Expr} {i : Nat}, (∀ T ∈ rest, LeavesIn tys T) → LeavesIn tys (closeTelescope rest i E)
  | [], _, _ => hE
  | b :: bs, i, h => fun l hl => by
    simp only [closeTelescope, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact h b (.head _) l hl
    · exact closeT_leaf hE (fun T hT => h T (.tail _ hT)) l (Expr.fvarLeaves_abstract1_sub _ _ hl)

theorem closeT_res {env : Env} {tys : List Expr} {E : Expr} (hE : LeavesIn tys E) : ∀ {rest : List Expr} {i : Nat}, (∀ T ∈ rest, LeavesIn tys T) → (∀ k (hk : k < rest.length), tys[i + k]? = some rest[k]) →
    (closeTelescope rest i E).constsResolve env = true → (∀ T ∈ rest, T.constsResolve env = true) ∧ E.constsResolve env = true
  | [], _, _, _, h => ⟨fun _ h => (nomatch h), h⟩
  | b :: bs, i, h, ht, hr => by
    simp only [closeTelescope, Expr.constsResolve, Bool.and_eq_true] at hr
    have h1 := res_of_abs hr.2 fun ty hy => by
      obtain ⟨x, hx⟩ := closeT_leaf hE (fun T hT => h T (.tail _ hT)) _ hy
      have h0 := ht 0 (Nat.succ_pos _)
      rw [show i + 0 = i from rfl, List.getElem?_eq_getElem x] at h0
      have h0 : tys[i] = b := Option.some.inj h0
      have : ty = b := hx.symm.trans h0
      rw [this]; exact hr.1
    obtain ⟨a1, a2⟩ := closeT_res hE (fun T hT => h T (.tail _ hT)) (fun k hk => by
      have := ht (k + 1) (Nat.succ_lt_succ hk)
      rw [show i + (k + 1) = i + 1 + k by omega] at this; exact this) h1
    exact ⟨fun T hT => by
      rcases List.mem_cons.1 hT with rfl | hT
      · exact hr.1
      · exact a1 T hT, a2⟩

/-! ### The rows -/

/-- The syntax of a statement: its variables are those of its telescope. -/
structure StS (tys : List Expr) (E : Expr) : Prop where
  st : NM.ScT 0 tys
  sc : NM.Sco tys.length E
  lt : ∀ T ∈ tys, LeavesIn tys T
  le : LeavesIn tys E

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {env : Env} {tys : List Expr} {E : Expr}

/-- **A closed statement that the checker accepted.** -/
structure Crt (env : Env) (M : Name → List Nat → V) (tys : List Expr) (E : Expr) : Prop where
  cl : ClB env (closeTelescope tys 0 E)
  th : NM.Thm M (closeTelescope tys 0 E)

/-- The proof that the rows name: con-leche's rows ask of it that it is closed, and nothing else. -/
abbrev pr0 : Expr := .const natName []

theorem applied_leaf : ∀ {rest : List Expr} {e : Expr} {i k : Nat} (hk : k < rest.length), (i + k, rest[k]) ∈ (teleApplied e i rest).fvarLeaves := by
  have keep : ∀ {rest : List Expr} {e : Expr} {i : Nat} {l}, l ∈ e.fvarLeaves → l ∈ (teleApplied e i rest).fvarLeaves := by
    intro rest
    induction rest with
    | nil => exact fun h => h
    | cons b bs ih => exact fun h => ih (by simp only [Expr.fvarLeaves, List.mem_append]; exact .inl h)
  intro rest
  induction rest with
  | nil => exact fun hk => absurd hk (Nat.not_lt_zero _)
  | cons b bs ih =>
    intro e i k hk
    cases k with
    | zero => exact keep (e := .app e (.fvar i b)) (by simp [Expr.fvarLeaves])
    | succ k =>
      have := ih (e := .app e (.fvar i b)) (i := i + 1) (k := k) (Nat.lt_of_succ_lt_succ hk)
      rw [show i + 1 + k = i + (k + 1) by omega] at this
      exact this

theorem Crt.mem (h : Crt env M tys E) (hs : StS tys E) {φ : Name → Nat} {σ : Nat → V} {p : Expr} (hA : FvarsOk M φ σ (teleApplied p 0 tys)) : ∃ w, w ∈ˢ eval M φ σ ρ₀ E := by
  have hsc : NM.Sco (0 + tys.length) E := by rw [Nat.zero_add]; exact hs.sc
  refine (NM.thm_at h.th (NM.close_sco hs.st hsc).1 hs.st hsc φ fun k hk => ?_).2
  exact (hA _ (applied_leaf hk)).1

theorem Crt.res (h : Crt env M tys E) (hs : StS tys E) : (∀ T ∈ tys, T.constsResolve env = true) ∧ E.constsResolve env = true :=
  closeT_res hs.le hs.lt (fun k hk => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem hk) h.cl.resolve

/-- **The rows of a telescope certificate.** -/
theorem Crt.tele (h : Crt env M tys E) (hs : StS tys E) (hN : (env.find? natName).isSome = true) (φ : Name → Nat) : TeleCertSem M φ env (tys, E) pr0 := by
  obtain ⟨r1, r2⟩ := h.res hs
  refine ⟨?_, fun σ _ hA _ _ _ => h.mem hs hA⟩
  unfold teleCertGuard
  rw [r2, List.all_eq_true.2 r1, Bool.and_true, Bool.and_true]
  show (true && !false && true && (env.find? natName).isSome) = true
  rw [hN]; rfl

/-- **The rows of a certificate of an operation** `c` of the value `v`. -/
theorem Crt.cert {c : Name} {v : Expr} {st : List Expr × Expr} (h : Crt env M ([nT, nT] ++ st.1.map (Expr.substConst0 c v)) (Expr.substConst0 c v st.2)) (hs : StS ([nT, nT] ++ st.1.map (Expr.substConst0 c v)) (Expr.substConst0 c v st.2))
    (hl : st.1.length = 1 ∨ st.1.length = 2) (hc : c ≠ natName) (hN : (env.find? natName).isSome = true) (φ : Name → Nat) : CertSem M φ env c v st pr0 := by
  obtain ⟨r1, r2⟩ := h.res hs
  have e0 : Expr.substConstAll c v pr0 = pr0 := by
    unfold pr0 Expr.substConstAll
    simp [Ne.symm hc]
  have ea : divModCertApplied pr0 (st.1.map (Expr.substConst0 c v)) = teleApplied pr0 0 ([nT, nT] ++ st.1.map (Expr.substConst0 c v)) := by
    generalize st.1 = l at hl
    match l, hl with
    | [_], _ => rfl
    | [_, _], _ => rfl
    | [], h => exact absurd h (by decide)
    | _ :: _ :: _ :: _, h => simp at h
  refine ⟨?_, fun σ _ hA _ _ _ => ?_⟩
  · unfold divModCertGuard
    rw [e0, r2, Bool.and_true, List.all_eq_true.2 fun T hT => r1 T (List.mem_append_right _ hT), Bool.and_true]
    show (true && !false && true && (env.find? natName).isSome) = true
    rw [hN]; rfl
  · rw [e0, ea] at hA; exact h.mem hs hA

theorem certRuns_of {P : (List Expr × Expr) → Expr → Prop} {p : Expr} : ∀ {sts : List (List Expr × Expr)}, (∀ st ∈ sts, P st p) → ∃ prs, CertRuns P sts prs
  | [], _ => ⟨_, .nil⟩
  | st :: _sts, h => let ⟨_, r⟩ := certRuns_of fun s hs => h s (.tail _ hs); ⟨_, .cons (h st (.head _)) r⟩
theorem teleRuns_of {P : (List Expr × Expr) → Expr → Prop} {p : Expr} : ∀ {sts : List (List Expr × Expr)}, (∀ st ∈ sts, P st p) → ∃ prs, TeleCertRuns P sts prs
  | [], _ => ⟨_, .nil⟩
  | st :: _sts, h => let ⟨_, r⟩ := teleRuns_of fun s hs => h s (.tail _ hs); ⟨_, .cons (h st (.head _)) r⟩

/-! ### Division and the bit operations -/

abbrev bTr : Expr := .const boolTrueName []
abbrev bFa : Expr := .const boolFalseName []
abbrev one : Expr := ns nz
abbrev two : Expr := ns one
abbrev eqB (a b : Expr) : Expr := .app (.app (.app (.const eqName [.succ .zero]) bT) a) b
abbrev geqN (a b : Expr) : Expr := .app (.app (.app (.const eqName [.succ .zero]) nT) a) b
abbrev opE (i : Nat) (a b : Expr) : Expr := ap2 (.const (opN i) []) a b

/-- The statements of the operation `i` (6 .. 13) with the value `v`: the types of the variables, the equation. -/
def dmR (v : Expr) : Nat → List (List Expr × Expr)
  | 6 => [([nT, nT, eqB (opE 5 ny nx) bTr, eqB (opE 5 one ny) bTr], geqN (ap2 v nx ny) (ns (ap2 v (opE 1 nx ny) ny))), ([nT, nT, eqB (opE 5 ny nx) bFa], geqN (ap2 v nx ny) nz), ([nT, nT, eqB (opE 5 one ny) bFa], geqN (ap2 v nx ny) nz)]
  | 7 => [([nT, nT, eqB (opE 5 ny nx) bTr, eqB (opE 5 one ny) bTr], geqN (ap2 v nx ny) (ap2 v (opE 1 nx ny) ny)), ([nT, nT, eqB (opE 5 ny nx) bFa], geqN (ap2 v nx ny) nx), ([nT, nT, eqB (opE 5 one ny) bFa], geqN (ap2 v nx ny) nx)]
  | 8 => [([nT, nT, eqB (opE 5 one nx) bTr], geqN (ap2 v nx ny) (ap2 v (opE 7 ny nx) nx)), ([nT, nT, eqB (opE 5 one nx) bFa], geqN (ap2 v nx ny) ny)]
  | 9 => [([nT, nT, eqB (opE 5 one nx) bTr], geqN (ap2 v nx ny) (opE 0 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 2 (opE 7 nx two) (opE 7 ny two)))), ([nT, nT, eqB (opE 5 one nx) bFa], geqN (ap2 v nx ny) nz)]
  | 10 => [([nT, nT, eqB (opE 5 one nx) bTr], geqN (ap2 v nx ny) (opE 0 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 1 (opE 0 (opE 7 nx two) (opE 7 ny two)) (opE 2 (opE 7 nx two) (opE 7 ny two))))), ([nT, nT, eqB (opE 5 one nx) bFa], geqN (ap2 v nx ny) ny)]
  | 11 => [([nT, nT, eqB (opE 5 one nx) bTr], geqN (ap2 v nx ny) (opE 0 (opE 2 two (ap2 v (opE 6 nx two) (opE 6 ny two))) (opE 7 (opE 0 (opE 7 nx two) (opE 7 ny two)) two))), ([nT, nT, eqB (opE 5 one nx) bFa], geqN (ap2 v nx ny) ny)]
  | 12 => [([nT, nT, eqB (opE 5 one ny) bTr], geqN (ap2 v nx ny) (ap2 v (opE 2 two nx) (opE 1 ny one))), ([nT, nT, eqB (opE 5 one ny) bFa], geqN (ap2 v nx ny) nx)]
  | 13 => [([nT, nT, eqB (opE 5 one ny) bTr], geqN (ap2 v nx ny) (opE 6 (ap2 v nx (opE 1 ny one)) two)), ([nT, nT, eqB (opE 5 one ny) bFa], geqN (ap2 v nx ny) nx)]
  | _ => []

/-- They are con-leche's. -/
theorem dmR_eq (v : Expr) : ∀ i, 6 ≤ i → i ≤ 13 → (divModCertStmts (opN i)).map (fun st => ([nT, nT] ++ st.1.map (Expr.substConst0 (opN i) v), Expr.substConst0 (opN i) v st.2)) = dmR v i := by
  intro i h1 h2
  have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem dm_len : ∀ i, 6 ≤ i → i ≤ 13 → ∀ st ∈ divModCertStmts (opN i), st.1.length = 1 ∨ st.1.length = 2 := by
  have h : ∀ i : Fin 14, 6 ≤ i.1 → ∀ st ∈ divModCertStmts (opN i.1), st.1.length = 1 ∨ st.1.length = 2 := by decide +kernel
  exact fun i h1 h2 => h ⟨i, by omega⟩ h1

theorem lv_x {tys : List Expr} (h : tys[0]? = some nT) : LeavesIn tys nx := by
  obtain ⟨a, b⟩ := List.getElem?_eq_some_iff.1 h; exact .fvar a b .const
theorem lv_y {tys : List Expr} (h : tys[1]? = some nT) : LeavesIn tys ny := by
  obtain ⟨a, b⟩ := List.getElem?_eq_some_iff.1 h; exact .fvar a b .const

set_option maxHeartbeats 2000000 in
/-- Their syntax, for a closed value. -/
theorem dmR_syn {v : Expr} (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false) (i : Nat) (h1 : 6 ≤ i) (h2 : i ≤ 13) : ∀ q ∈ dmR v i, StS q.1 q.2 := by
  have sc : ∀ {d a b f}, NM.Sco d f → NM.Sco d a → NM.Sco d b → NM.Sco d (ap2 f a b) := fun h h1 h2 => sco_a (sco_a h h1) h2
  have hV : ∀ {tys : List Expr}, LeavesIn tys v := .closed hf
  intro q hq
  have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  have fin : ∀ {hs : List Expr} {E : Expr}, (∀ T ∈ hs, NM.Sco 2 T ∧ LeavesIn ([nT, nT] ++ hs) T) → NM.Sco 2 E → LeavesIn ([nT, nT] ++ hs) E → StS ([nT, nT] ++ hs) E := fun {hs E} h1 h2 h3 => by
    refine ⟨⟨sco_c, sco_c, ?_⟩, h2.mono (by simp), fun T hT => ?_, h3⟩
    · have : ∀ {hs : List Expr} {i}, 2 ≤ i → (∀ T ∈ hs, NM.Sco 2 T) → NM.ScT i hs := by
        intro hs
        induction hs with
        | nil => exact fun _ _ => trivial
        | cons b bs ih => exact fun hi h => ⟨(h b (.head _)).mono hi, ih (by omega) fun T hT => h T (.tail _ hT)⟩
      exact this (Nat.le_refl _) fun T hT => (h1 T hT).1
    · rcases List.mem_append.1 hT with x | x
      · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at x; subst x; exact .const
      · exact (h1 T x).2
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dmR, List.mem_cons, List.not_mem_nil, or_false] at hq <;> rcases hq with rfl | rfl | rfl
  all_goals
    refine fin (fun T hT => ?_) ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      first
      | subst hT
      | rcases hT with rfl | rfl
      all_goals
        refine ⟨?_, ?_⟩
        · repeat (first | exact sco_c | exact hv _ | exact sco_v (by decide) | refine sco_a ?_ ?_)
        · repeat (first | exact .const | exact hV | exact lv_x rfl | exact lv_y rfl | refine .app ?_ ?_)
    · repeat (first | exact sco_c | exact hv _ | exact sco_v (by decide) | refine sco_a ?_ ?_)
    · repeat (first | exact .const | exact hV | exact lv_x rfl | exact lv_y rfl | refine .app ?_ ?_)

/-- **The certificates of division and of the bit operations**, from the accepted statements. -/
theorem dm_runs {v : Expr} (hv : ∀ d, NM.Sco d v) (hf : v.hasFvar = false) {i : Nat} (h1 : 6 ≤ i) (h2 : i ≤ 13) (hN : (env.find? natName).isSome = true) (h : ∀ q ∈ dmR v i, Crt env M q.1 q.2) (φ : Name → Nat) :
    ∃ prs, CertRuns (CertSem M φ env (opN i) v) (divModCertStmts (opN i)) prs := by
  refine certRuns_of (p := pr0) fun st hst => ?_
  have hm := List.mem_map_of_mem (f := fun st : List Expr × Expr => ([nT, nT] ++ st.1.map (Expr.substConst0 (opN i) v), Expr.substConst0 (opN i) v st.2)) hst
  rw [dmR_eq v i h1 h2] at hm
  exact (h _ hm).cert (dmR_syn hv hf i h1 h2 _ hm) (dm_len i h1 h2 st hst) (opN_ne i (by omega)).1 hN φ
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.dm_runs
#print axioms ConPanqueque.Lift.Front.Crt.tele
