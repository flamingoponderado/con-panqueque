import ConLeche.Frontend.NatOpGround
import ConLeche.Verify.Cached.Erase

/-! # The names a record uses, whatever the walk's dedup

`usedConstsGo` walks an expression DAG once per node (a `Std.HashSet Expr` of the nodes seen, by
structural equality).  `usedConstsGo_spec`: the names it collects are the accumulator's and those
the expression mentions (`Expr.mentionsAnyConst [n]`: its constants, its projections' structure
names, its `fvar` annotations), provided every node already seen has its names collected.
`usedConsts_iff`: a record uses `n` iff one of its expressions (`exprsP`: a value record's type and
value, a block member's type and a recursor's rule right-hand sides; nothing for a quotient) mentions
it — the order and the dedup of the walk do not matter. -/

namespace ConPanqueque.Prelude

open ConLeche ConLeche.Frontend

/-- `e` mentions `n`. -/
def Occ (n : Name) (e : Expr) : Prop := e.mentionsAnyConst [n] = true

/-- A block member's expressions: its type, a recursor's rule right-hand sides. -/
def ciExprs (ci : ConstantInfo) : List Expr :=
  ci.toConstantVal.type :: (match ci with
    | .recInfo _ _ _ _ rules => rules.map (·.rhs)
    | _ => [])

/-- The expressions `usedConsts` walks, in its order. -/
def exprsP : Declaration → List Expr
  | .axiomDecl cv => [cv.type]
  | .defnDecl cv v _ | .thmDecl cv v | .opaqueDecl cv v => [cv.type, v]
  | .indDecl block _ => block.flatMap ciExprs
  | .quotDecl .. => []

/-- Every node seen has its names in `acc`, or is a pending ancestor (larger than `e`). -/
def SeenOK (seen : Std.HashSet Expr) (acc : Array Name) (bound : Nat) : Prop :=
  ∀ e' ∈ seen, (∀ n, Occ n e' → n ∈ acc) ∨ bound < sizeOf e'

/-- What the walk of `e` from `seen` guarantees. -/
def GoPost (e : Expr) (seen : Std.HashSet Expr) (acc : Array Name) : Prop :=
  (∀ n, n ∈ (usedConstsGo seen acc e).2 ↔ n ∈ acc ∨ Occ n e) ∧
  (∀ e' ∈ (usedConstsGo seen acc e).1, e' ∈ seen ∨ ∀ n, Occ n e' → n ∈ (usedConstsGo seen acc e).2) ∧
  (∀ e' ∈ seen, e' ∈ (usedConstsGo seen acc e).1)

/-- The walk's state below node `e`: each node seen is complete, `e` itself, or an earlier pending one. -/
def BelowOK (e : Expr) (seen S : Std.HashSet Expr) (A : Array Name) : Prop :=
  ∀ e' ∈ S, (∀ n, Occ n e' → n ∈ A) ∨ e' = e ∨ (e' ∈ seen ∧ sizeOf e < sizeOf e')

theorem mem_insert_expr {S : Std.HashSet Expr} {k a : Expr} : a ∈ S.insert k ↔ a = k ∨ a ∈ S := by
  rw [Std.HashSet.mem_insert]; simp only [beq_iff_eq]; constructor <;> rintro (h | h) <;> simp_all

theorem belowOK_start {e : Expr} {seen : Std.HashSet Expr} {acc : Array Name} (h : SeenOK seen acc (sizeOf e)) :
    BelowOK e seen (seen.insert e) acc := by
  intro e' he'
  rcases mem_insert_expr.mp he' with rfl | he'
  · exact Or.inr (Or.inl rfl)
  · rcases h e' he' with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨he', h1⟩)

theorem belowOK_push {e : Expr} {seen S : Std.HashSet Expr} {A : Array Name} (h : BelowOK e seen S A) (n : Name) :
    BelowOK e seen S (A.push n) := by
  intro e' he'
  rcases h e' he' with h1 | h1
  · exact Or.inl (fun n' hn => by rw [Array.mem_push]; exact Or.inl (h1 n' hn))
  · exact Or.inr h1

theorem child_step {e c : Expr} {seen S : Std.HashSet Expr} {A : Array Name} (hc : sizeOf c < sizeOf e)
    (ih : ∀ seen acc, SeenOK seen acc (sizeOf c) → GoPost c seen acc) (hQ : BelowOK e seen S A) :
    BelowOK e seen (usedConstsGo S A c).1 (usedConstsGo S A c).2 ∧
      (∀ n, n ∈ (usedConstsGo S A c).2 ↔ n ∈ A ∨ Occ n c) ∧ (∀ e' ∈ S, e' ∈ (usedConstsGo S A c).1) := by
  have hpre : SeenOK S A (sizeOf c) := by
    intro e' he'
    rcases hQ e' he' with h1 | rfl | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr hc
    · exact Or.inr (by omega)
  obtain ⟨p1, p2, p3⟩ := ih S A hpre
  refine ⟨fun e' he' => ?_, p1, p3⟩
  rcases p2 e' he' with h1 | h1
  · rcases hQ e' h1 with h2 | h2
    · exact Or.inl (fun n hn => (p1 n).mpr (Or.inl (h2 n hn)))
    · exact Or.inr h2
  · exact Or.inl h1

/-- The end of a node's walk: its names are its children's, all collected. -/
theorem node_done {e : Expr} {seen S : Std.HashSet Expr} {A acc : Array Name} (hQ : BelowOK e seen S A)
    (hocc : ∀ n, Occ n e → n ∈ A) (hnames : ∀ n, n ∈ A ↔ n ∈ acc ∨ Occ n e) :
    (∀ n, n ∈ A ↔ n ∈ acc ∨ Occ n e) ∧ (∀ e' ∈ S, e' ∈ seen ∨ ∀ n, Occ n e' → n ∈ A) := by
  refine ⟨hnames, fun e' he' => ?_⟩
  rcases hQ e' he' with h1 | rfl | ⟨h1, -⟩
  · exact Or.inr h1
  · exact Or.inr hocc
  · exact Or.inl h1

theorem go_seen {e : Expr} {seen : Std.HashSet Expr} {acc : Array Name} (h : SeenOK seen acc (sizeOf e))
    (hc : seen.contains e = true) : GoPost e seen acc := by
  have he : usedConstsGo seen acc e = (seen, acc) := by
    rw [usedConstsGo.eq_def, ite_eq_left_of_eq_true _ _ (by simpa using hc)]
  have hcomp : ∀ n, Occ n e → n ∈ acc := by
    rcases h e (Std.HashSet.contains_iff_mem.mp hc) with h1 | h1
    · exact h1
    · omega
  rw [GoPost, he]
  exact ⟨fun n => ⟨Or.inl, fun h => h.elim id (hcomp n)⟩, fun e' he' => Or.inl he', fun e' he' => he'⟩

theorem occ_const (n n' : Name) (us : List Level) : Occ n (.const n' us) ↔ n' = n := by
  simp [Occ, Expr.mentionsAnyConst]

theorem occ_leaf {n : Name} {e : Expr} (h : e.mentionsAnyConst [n] = false) : ¬ Occ n e := by
  simp [Occ, h]

/-- A node with no children to walk. -/
theorem go_leaf {e : Expr} {seen : Std.HashSet Expr} {acc A : Array Name} (h : SeenOK seen acc (sizeOf e))
    (heq : usedConstsGo seen acc e = (seen.insert e, A)) (hA : ∀ n, n ∈ A ↔ n ∈ acc ∨ Occ n e) : GoPost e seen acc := by
  rw [GoPost, heq]
  refine ⟨hA, fun e' he' => ?_, fun e' he' => mem_insert_expr.mpr (Or.inr he')⟩
  rcases mem_insert_expr.mp he' with rfl | he'
  · exact Or.inr (fun n hn => (hA n).mpr (Or.inr hn))
  · exact Or.inl he'

/-- The walk of a node not seen yet. -/
theorem go_step {e : Expr} {seen : Std.HashSet Expr} {acc : Array Name} (hc : ¬ seen.contains e = true) :
    usedConstsGo seen acc e =
      match e with
      | .const n _ => (seen.insert e, acc.push n)
      | .app f a =>
        usedConstsGo (usedConstsGo (seen.insert e) acc f).1 (usedConstsGo (seen.insert e) acc f).2 a
      | .lam ty b | .forallE ty b =>
        usedConstsGo (usedConstsGo (seen.insert e) acc ty).1 (usedConstsGo (seen.insert e) acc ty).2 b
      | .letE ty v b =>
        usedConstsGo
          (usedConstsGo (usedConstsGo (seen.insert e) acc ty).1 (usedConstsGo (seen.insert e) acc ty).2 v).1
          (usedConstsGo (usedConstsGo (seen.insert e) acc ty).1 (usedConstsGo (seen.insert e) acc ty).2 v).2 b
      | .proj sn _ x => usedConstsGo (seen.insert e) (acc.push sn) x
      | .fvar _ ty => usedConstsGo (seen.insert e) acc ty
      | _ => (seen.insert e, acc) := by
  rw [usedConstsGo.eq_def, ite_eq_right hc]
  cases e <;> rfl

theorem usedConstsGo_spec : ∀ (e : Expr) (seen : Std.HashSet Expr) (acc : Array Name),
    SeenOK seen acc (sizeOf e) → GoPost e seen acc := by
  intro e
  induction e with
  | bvar i =>
    intro seen acc h
    by_cases hc : seen.contains (.bvar i) = true
    · exact go_seen h hc
    · exact go_leaf h (by rw [go_step hc]) (fun n => ⟨Or.inl, fun h' => h'.elim id
        (fun ho => absurd ho (occ_leaf rfl))⟩)
  | sort u =>
    intro seen acc h
    by_cases hc : seen.contains (.sort u) = true
    · exact go_seen h hc
    · exact go_leaf h (by rw [go_step hc]) (fun n => ⟨Or.inl, fun h' => h'.elim id
        (fun ho => absurd ho (occ_leaf rfl))⟩)
  | lit l =>
    intro seen acc h
    by_cases hc : seen.contains (.lit l) = true
    · exact go_seen h hc
    · exact go_leaf h (by rw [go_step hc]) (fun n => ⟨Or.inl, fun h' => h'.elim id
        (fun ho => absurd ho (occ_leaf rfl))⟩)
  | const n' us =>
    intro seen acc h
    by_cases hc : seen.contains (.const n' us) = true
    · exact go_seen h hc
    · refine go_leaf h (A := acc.push n') (by rw [go_step hc]) (fun n => ?_)
      rw [Array.mem_push, occ_const]; constructor <;> rintro (h | h) <;> first | exact Or.inl h | exact Or.inr h.symm
  | fvar i ty ih =>
    intro seen acc h
    by_cases hc : seen.contains (.fvar i ty) = true
    · exact go_seen h hc
    · have heq : usedConstsGo seen acc (.fvar i ty) = usedConstsGo (seen.insert (.fvar i ty)) acc ty := by
        rw [go_step hc]
      have hQ := belowOK_start h
      obtain ⟨q1, q2, q3⟩ := child_step (by simp; omega) ih hQ
      have hocc : ∀ n, Occ n (.fvar i ty) ↔ Occ n ty := fun n => by simp [Occ, Expr.mentionsAnyConst]
      rw [GoPost, heq]
      obtain ⟨d1, d2⟩ := node_done (acc := acc) q1 (fun n hn => (q2 n).mpr (Or.inr ((hocc n).mp hn)))
        (fun n => by rw [q2, hocc])
      exact ⟨d1, d2, fun e' he' => q3 e' (mem_insert_expr.mpr (Or.inr he'))⟩
  | app f a ihf iha =>
    intro seen acc h
    by_cases hc : seen.contains (.app f a) = true
    · exact go_seen h hc
    · have heq : usedConstsGo seen acc (.app f a) =
          usedConstsGo (usedConstsGo (seen.insert (.app f a)) acc f).1 (usedConstsGo (seen.insert (.app f a)) acc f).2 a := by
        rw [go_step hc]
      have hQ := belowOK_start h
      obtain ⟨q1, q2, q3⟩ := child_step (by simp; omega) ihf hQ
      obtain ⟨r1, r2, r3⟩ := child_step (by simp; omega) iha q1
      have hocc : ∀ n, Occ n (.app f a) ↔ Occ n f ∨ Occ n a := fun n => by simp [Occ, Expr.mentionsAnyConst]
      have hn : ∀ n, n ∈ (usedConstsGo (usedConstsGo (seen.insert (.app f a)) acc f).1
          (usedConstsGo (seen.insert (.app f a)) acc f).2 a).2 ↔ n ∈ acc ∨ Occ n (.app f a) := fun n => by
        rw [r2, q2, hocc]; simp only [or_assoc]
      rw [GoPost, heq]
      obtain ⟨d1, d2⟩ := node_done (acc := acc) r1 (fun n hn' => (hn n).mpr (Or.inr hn')) hn
      exact ⟨d1, d2, fun e' he' => r3 e' (q3 e' (mem_insert_expr.mpr (Or.inr he')))⟩
  | lam ty b ihf iha =>
    intro seen acc h
    by_cases hc : seen.contains (.lam ty b) = true
    · exact go_seen h hc
    · have heq : usedConstsGo seen acc (.lam ty b) =
          usedConstsGo (usedConstsGo (seen.insert (.lam ty b)) acc ty).1 (usedConstsGo (seen.insert (.lam ty b)) acc ty).2 b := by
        rw [go_step hc]
      have hQ := belowOK_start h
      obtain ⟨q1, q2, q3⟩ := child_step (by simp; omega) ihf hQ
      obtain ⟨r1, r2, r3⟩ := child_step (by simp; omega) iha q1
      have hocc : ∀ n, Occ n (.lam ty b) ↔ Occ n ty ∨ Occ n b := fun n => by simp [Occ, Expr.mentionsAnyConst]
      have hn : ∀ n, n ∈ (usedConstsGo (usedConstsGo (seen.insert (.lam ty b)) acc ty).1
          (usedConstsGo (seen.insert (.lam ty b)) acc ty).2 b).2 ↔ n ∈ acc ∨ Occ n (.lam ty b) := fun n => by
        rw [r2, q2, hocc]; simp only [or_assoc]
      rw [GoPost, heq]
      obtain ⟨d1, d2⟩ := node_done (acc := acc) r1 (fun n hn' => (hn n).mpr (Or.inr hn')) hn
      exact ⟨d1, d2, fun e' he' => r3 e' (q3 e' (mem_insert_expr.mpr (Or.inr he')))⟩
  | forallE ty b ihf iha =>
    intro seen acc h
    by_cases hc : seen.contains (.forallE ty b) = true
    · exact go_seen h hc
    · have heq : usedConstsGo seen acc (.forallE ty b) =
          usedConstsGo (usedConstsGo (seen.insert (.forallE ty b)) acc ty).1 (usedConstsGo (seen.insert (.forallE ty b)) acc ty).2 b := by
        rw [go_step hc]
      have hQ := belowOK_start h
      obtain ⟨q1, q2, q3⟩ := child_step (by simp; omega) ihf hQ
      obtain ⟨r1, r2, r3⟩ := child_step (by simp; omega) iha q1
      have hocc : ∀ n, Occ n (.forallE ty b) ↔ Occ n ty ∨ Occ n b := fun n => by simp [Occ, Expr.mentionsAnyConst]
      have hn : ∀ n, n ∈ (usedConstsGo (usedConstsGo (seen.insert (.forallE ty b)) acc ty).1
          (usedConstsGo (seen.insert (.forallE ty b)) acc ty).2 b).2 ↔ n ∈ acc ∨ Occ n (.forallE ty b) := fun n => by
        rw [r2, q2, hocc]; simp only [or_assoc]
      rw [GoPost, heq]
      obtain ⟨d1, d2⟩ := node_done (acc := acc) r1 (fun n hn' => (hn n).mpr (Or.inr hn')) hn
      exact ⟨d1, d2, fun e' he' => r3 e' (q3 e' (mem_insert_expr.mpr (Or.inr he')))⟩
  | letE ty v b iht ihv ihb =>
    intro seen acc h
    by_cases hc : seen.contains (.letE ty v b) = true
    · exact go_seen h hc
    · have heq : usedConstsGo seen acc (.letE ty v b) =
          usedConstsGo (usedConstsGo (usedConstsGo (seen.insert (.letE ty v b)) acc ty).1 (usedConstsGo (seen.insert (.letE ty v b)) acc ty).2 v).1
            (usedConstsGo (usedConstsGo (seen.insert (.letE ty v b)) acc ty).1 (usedConstsGo (seen.insert (.letE ty v b)) acc ty).2 v).2 b := by
        rw [go_step hc]
      have hQ := belowOK_start h
      obtain ⟨q1, q2, q3⟩ := child_step (by simp; omega) iht hQ
      obtain ⟨r1, r2, r3⟩ := child_step (by simp; omega) ihv q1
      obtain ⟨u1, u2, u3⟩ := child_step (by simp; omega) ihb r1
      have hocc : ∀ n, Occ n (.letE ty v b) ↔ Occ n ty ∨ Occ n v ∨ Occ n b := fun n => by
        simp only [Occ, Expr.mentionsAnyConst, Bool.or_eq_true, or_assoc]
      rw [GoPost, heq]
      have hn : ∀ n, n ∈ (usedConstsGo (usedConstsGo (usedConstsGo (seen.insert (.letE ty v b)) acc ty).1 (usedConstsGo (seen.insert (.letE ty v b)) acc ty).2 v).1
            (usedConstsGo (usedConstsGo (seen.insert (.letE ty v b)) acc ty).1 (usedConstsGo (seen.insert (.letE ty v b)) acc ty).2 v).2 b).2 ↔
          n ∈ acc ∨ Occ n (.letE ty v b) := fun n => by
        rw [u2, r2, q2, hocc]; simp only [or_assoc]
      obtain ⟨d1, d2⟩ := node_done (acc := acc) u1 (fun n hn' => (hn n).mpr (Or.inr hn')) hn
      exact ⟨d1, d2, fun e' he' => u3 e' (r3 e' (q3 e' (mem_insert_expr.mpr (Or.inr he'))))⟩
  | proj sn i x ih =>
    intro seen acc h
    by_cases hc : seen.contains (.proj sn i x) = true
    · exact go_seen h hc
    · have heq : usedConstsGo seen acc (.proj sn i x) = usedConstsGo (seen.insert (.proj sn i x)) (acc.push sn) x := by
        rw [go_step hc]
      have hQ := belowOK_push (belowOK_start h) sn
      obtain ⟨q1, q2, q3⟩ := child_step (by simp; omega) ih hQ
      have hocc : ∀ n, Occ n (.proj sn i x) ↔ sn = n ∨ Occ n x := fun n => by
        simp only [Occ, Expr.mentionsAnyConst, Bool.or_eq_true, List.contains_cons, List.contains_nil,
          Bool.or_false, beq_iff_eq]
      have hn : ∀ n, n ∈ (usedConstsGo (seen.insert (.proj sn i x)) (acc.push sn) x).2 ↔ n ∈ acc ∨ Occ n (.proj sn i x) :=
        fun n => by
          rw [q2, Array.mem_push, hocc]
          constructor
          · rintro ((h | h) | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr h)
          · rintro (h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h.symm)
            · exact Or.inr h
      rw [GoPost, heq]
      obtain ⟨d1, d2⟩ := node_done (acc := acc) q1 (fun n hn' => (hn n).mpr (Or.inr hn')) hn
      exact ⟨d1, d2, fun e' he' => q3 e' (mem_insert_expr.mpr (Or.inr he'))⟩

/-- Every node seen is complete. -/
def AllSeen (seen : Std.HashSet Expr) (acc : Array Name) : Prop := ∀ e' ∈ seen, ∀ n, Occ n e' → n ∈ acc

/-- A walk from a complete state: the names grow by the expression's, every node stays complete. -/
theorem go_all {seen : Std.HashSet Expr} {acc : Array Name} (h : AllSeen seen acc) (e : Expr) :
    AllSeen (usedConstsGo seen acc e).1 (usedConstsGo seen acc e).2 ∧
      ∀ n, n ∈ (usedConstsGo seen acc e).2 ↔ n ∈ acc ∨ Occ n e := by
  obtain ⟨p1, p2, -⟩ := usedConstsGo_spec e seen acc (fun e' he' => Or.inl (h e' he'))
  refine ⟨fun e' he' n hn => ?_, p1⟩
  rcases p2 e' he' with h1 | h1
  · exact (p1 n).mpr (Or.inl (h e' h1 n hn))
  · exact h1 n hn

/-- Walks over a list of expressions, threaded. -/
theorem go_list {seen : Std.HashSet Expr} {acc : Array Name} (h : AllSeen seen acc) : ∀ (es : List Expr),
    AllSeen (es.foldl (fun x e => usedConstsGo x.1 x.2 e) (seen, acc)).1 (es.foldl (fun x e => usedConstsGo x.1 x.2 e) (seen, acc)).2 ∧
    ∀ n, n ∈ (es.foldl (fun x e => usedConstsGo x.1 x.2 e) (seen, acc)).2 ↔ n ∈ acc ∨ ∃ e ∈ es, Occ n e
  | [] => ⟨h, fun n => by simp⟩
  | e :: es => by
    obtain ⟨a1, a2⟩ := go_all h e
    obtain ⟨b1, b2⟩ := go_list a1 es
    simp only [List.foldl_cons]
    refine ⟨b1, fun n => ?_⟩
    rw [show (usedConstsGo seen acc e) = ((usedConstsGo seen acc e).1, (usedConstsGo seen acc e).2) from rfl] at b1 ⊢
    rw [b2, a2]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem fold_block (F : Std.HashSet Expr × Array Name → ConstantInfo → Std.HashSet Expr × Array Name)
    (hF : ∀ x ci, AllSeen x.1 x.2 → AllSeen (F x ci).1 (F x ci).2 ∧ ∀ n, n ∈ (F x ci).2 ↔ n ∈ x.2 ∨ ∃ e ∈ ciExprs ci, Occ n e) :
    ∀ (bl : List ConstantInfo) (x : Std.HashSet Expr × Array Name), AllSeen x.1 x.2 →
      ∀ n, n ∈ (bl.foldl F x).2 ↔ n ∈ x.2 ∨ ∃ e ∈ bl.flatMap ciExprs, Occ n e
  | [], x, _, n => by simp
  | ci :: bl, x, hx, n => by
    obtain ⟨a1, a2⟩ := hF x ci hx
    simp only [List.foldl_cons]
    rw [fold_block F hF bl _ a1 n, a2]
    simp only [List.flatMap_cons, List.mem_append, or_assoc]
    constructor
    · rintro (h | ⟨e, he, ho⟩ | ⟨e, he, ho⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl he, ho⟩
      · exact Or.inr ⟨e, Or.inr he, ho⟩
    · rintro (h | ⟨e, he | he, ho⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨e, he, ho⟩)
      · exact Or.inr (Or.inr ⟨e, he, ho⟩)

theorem allSeen_empty : AllSeen ∅ #[] := fun e' he' => by simp at he'

/-- **The names a record uses**: those its expressions mention. -/
theorem usedConsts_iff (d : Declaration) (n : Name) : n ∈ d.usedConsts ↔ ∃ e ∈ exprsP d, Occ n e := by
  cases d with
  | axiomDecl cv =>
    simp only [Declaration.usedConsts, exprsP, List.mem_singleton, exists_eq_left]
    rw [(go_all allSeen_empty cv.type).2]; simp
  | defnDecl cv v h =>
    simp only [Declaration.usedConsts, exprsP]
    have := go_list allSeen_empty [cv.type, v]
    simp only [List.foldl_cons, List.foldl_nil] at this
    rw [this.2]; simp
  | thmDecl cv v =>
    simp only [Declaration.usedConsts, exprsP]
    have := go_list allSeen_empty [cv.type, v]
    simp only [List.foldl_cons, List.foldl_nil] at this
    rw [this.2]; simp
  | opaqueDecl cv v =>
    simp only [Declaration.usedConsts, exprsP]
    have := go_list allSeen_empty [cv.type, v]
    simp only [List.foldl_cons, List.foldl_nil] at this
    rw [this.2]; simp
  | quotDecl k cv => simp [Declaration.usedConsts, exprsP]
  | indDecl block nP =>
    simp only [Declaration.usedConsts, exprsP]
    rw [fold_block _ ?_ block _ allSeen_empty n]
    · simp
    · intro x ci hx
      cases ci with
      | recInfo v mi rp k rules =>
        dsimp only
        simp only [ConstantInfo.toConstantVal]
        obtain ⟨a1, a2⟩ := go_all hx v.type
        have := go_list a1 (rules.map (·.rhs))
        rw [List.foldl_map] at this
        refine ⟨this.1, fun n => ?_⟩
        rw [this.2, a2]
        simp only [ciExprs, ConstantInfo.toConstantVal, List.mem_cons, exists_eq_or_imp, or_assoc]
      | _ =>
        dsimp only
        obtain ⟨a1, a2⟩ := go_all hx _
        refine ⟨a1, fun n => ?_⟩
        rw [a2]; simp [ciExprs]

end ConPanqueque.Prelude
