import ConPanqueque.Lift.Checker.ShRow

/-!
# the invariant of the core on shared terms

**`Inv`** is made of parts that each speak of memory of their own, so that a store is a matter of one of them:

* `Rows` (`ShRow.lean`): the terms;
* `Cells`: the 16 bytes that the core keeps for every term: its type and its normal forms, which are facts (`Der`);
* `Hsh`: a hash table of terms.  All that is asked is that a slot names a term: what is found is compared with what is looked for, and a term that
  is not found is made again, so nothing is lost if it was there;
* `Walks`: the memo of the walks.  Every walk has a number, and the number has a meaning: what a result of that walk is;
* `Facts`: the tables of facts;
* `Opn`: the open variables;
* `Log`: where a term that stays remembers one that does not.

`P` stands for everything else, the old program's memory: the core changes only its own words (`OwnK`), and the proofs here do not look inside.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-! ## Halves of words -/

/-- The 32-bit number at the address `k`. -/
def rd (m : W → W) (k : Nat) : Nat := if k % 8 = 0 then (m (nw k)).toNat % 2 ^ 32 else (m (nw (k - 4))).toNat / 2 ^ 32

/-- The memory with a 32-bit number stored. -/
def w32 (m : W → W) (k : Nat) (w : W) : W → W := upd1 m (nw (k - k % 8)) (if k % 8 = 0 then setLo (m (nw k)) w else setHi (m (nw (k - 4))) w)

section
variable {C : Ctx} {m m' : W → W}

theorem rd_lt (m : W → W) (k : Nat) : rd m k < 2 ^ 32 := by
  unfold rd
  split
  · exact Nat.mod_lt _ (by decide)
  · have := (m (nw (k - 4))).isLt; omega

theorem ld32_rd (hD : Dm C) {k : Nat} (h4 : k % 4 = 0) (h1 : 2 ^ 30 ≤ k) (h2 : k < 335007449088) : ld32 C m (nw k) = some (nw (rd m k)) := by
  rw [ld32_nw hD h4 h1 h2]; unfold rd
  split
  · exact congrArg some (nw_eq (lo_nat _))
  · exact congrArg some (nw_eq (hi_nat _))

theorem st32_w (hD : Dm C) {k : Nat} (w : W) (h4 : k % 4 = 0) (h1 : 2 ^ 30 ≤ k) (h2 : k < 335007449088) : st32 C m (nw k) w = some (w32 m k w) := st32_nw hD w h4 h1 h2

theorem w32_ne (w : W) {k j : Nat} (hk : k < 2 ^ 64) (hj : j < 2 ^ 64) (h : j ≠ k - k % 8) : w32 m k w (nw j) = m (nw j) := upd1_ne _ _ (nw_ne hj (by omega) h)

theorem rd_self (w : W) {k : Nat} (h4 : k % 4 = 0) : rd (w32 m k w) k = w.toNat % 2 ^ 32 := by
  unfold rd w32
  by_cases h : k % 8 = 0
  · rw [ite_eq_left h, ite_eq_left h, h, Nat.sub_zero, upd1_self, setLo_nat]; omega
  · rw [ite_eq_right h, ite_eq_right h, show k % 8 = 4 by omega, upd1_self, setHi_nat]; omega

theorem rd_ne (w : W) {k j : Nat} (hk : k < 2 ^ 64) (hj : j < 2 ^ 64) (h4 : k % 4 = 0) (j4 : j % 4 = 0) (h : j ≠ k) : rd (w32 m k w) j = rd m j := by
  by_cases h8 : j % 8 = 0
  · by_cases e : j = k - k % 8
    · have hk8 : k % 8 = 4 := by omega
      unfold rd w32; rw [ite_eq_left h8, ite_eq_left h8, ← e, upd1_self, ite_eq_right (by omega), show k - 4 = j by omega, setHi_nat]; omega
    · unfold rd; rw [ite_eq_left h8, ite_eq_left h8, w32_ne w hk hj e]
  · by_cases e : j - 4 = k - k % 8
    · have hk8 : k % 8 = 0 := by omega
      unfold rd w32; rw [ite_eq_right h8, ite_eq_right h8, ← e, upd1_self, ite_eq_left hk8, show j - 4 = k by omega, setLo_nat]; omega
    · unfold rd; rw [ite_eq_right h8, ite_eq_right h8, w32_ne w hk (by omega) e]

theorem rd_congr {k : Nat} (h4 : k % 4 = 0) (e : m' (nw (k - k % 8)) = m (nw (k - k % 8))) : rd m' k = rd m k := by
  unfold rd
  by_cases h : k % 8 = 0
  · rw [h, Nat.sub_zero] at e; rw [ite_eq_left h, ite_eq_left h, e]
  · rw [show k % 8 = 4 by omega] at e; rw [ite_eq_right h, ite_eq_right h, e]
end

/-! ## Facts about terms -/

/-- **`r` is the number of a term with the fact `j`** about a term `e`: it has no variable that `e` has not, free or loose. -/
def Fct (env : Env) (D : Nat → Option Expr) (e : Expr) (j : Expr → J) (r : Nat) : Prop :=
  ∃ R, D r = some R ∧ Der env (j R) ∧ LeavesSub R e ∧ NM.rng R = 0

theorem Fct.mono {env : Env} {D D' : Nat → Option Expr} {e : Expr} {j : Expr → J} {r : Nat} (h : Fct env D e j r) (hD : Le D D') : Fct env D' e j r :=
  let ⟨R, h1, h2⟩ := h; ⟨R, hD _ _ h1, h2⟩

/-- Where the 16 bytes of the number `n` are. -/
def col (n : Nat) : Nat := 246960621568 + n

def isVar : Expr → Bool | .fvar .. => true | _ => false
def isApp : Expr → Bool | .app .. => true | _ => false

/-- The addresses in the log. -/
def Lg (m : W → W) (k : Nat) : Prop := ∃ i, i < (m (nw 68720001136)).toNat ∧ m (nw (246960619520 + 8 * i)) = nw k

/-- **What is kept at the term `e` with the number `n`.**  First word: its type, found with checks (from `N0` on) or without (less `N0`);
then, of an application, the head normal form after one unfolding.  Second word: the head normal form (of a constant: its value); that
with unfolding.  The cells of a variable hold its place among the open ones and a counter; those of a term with loose variables its size and the last result of a walk (`Rwm`). -/
structure Cell (env : Env) (m : W → W) (D : Nat → Option Expr) (n : Nat) (e : Expr) : Prop where
  ty1 : NM.rng e = 0 → N0 ≤ rd m (col n) → Fct env D e (.ty true e ·) (rd m (col n))
  ty0 : NM.rng e = 0 → rd m (col n) ≠ 0 → rd m (col n) < N0 → Fct env D e (.ty false e ·) (rd m (col n) + N0)
  un : isApp e = true → NM.rng e = 0 → rd m (col n + 4) ≠ 0 → Fct env D e (.rd e ·) (rd m (col n + 4))
  co : isVar e = false → NM.rng e = 0 → rd m (col n + 8) ≠ 0 → Fct env D e (.rd e ·) (rd m (col n + 8))
  wh : isVar e = false → NM.rng e = 0 → rd m (col n + 12) ≠ 0 → Fct env D e (.rd e ·) (rd m (col n + 12))
  lty : n < N1 → NM.rng e = 0 → N1 ≤ rd m (col n) ∨ N1 ≤ rd m (col n) + N0 ∧ rd m (col n) < N0 → Lg m (col n)
  lun : n < N1 → isApp e = true → N1 ≤ rd m (col n + 4) → Lg m (col n + 4)
  lco : n < N1 → NM.rng e = 0 → N1 ≤ rd m (col n + 8) → Lg m (col n + 8)
  lwh : n < N1 → NM.rng e = 0 → N1 ≤ rd m (col n + 12) → Lg m (col n + 12)

/-- The cells of all terms; those of the permanent numbers that are still to come are 0. -/
structure Cells (env : Env) (m : W → W) (D : Nat → Option Expr) (B : Nat) : Prop where
  at_ : ∀ n e, D n = some e → Cell env m D n e
  zero : ∀ n, N0 < n → n < N1 → n % 16 = 0 → D n = none → m (nw (col n)) = 0 ∧ m (nw (col n + 8)) = 0

/-- **A hash table of numbers** between `lo` and `nx`, at `T`; `sh` is the cell with its shift. -/
structure Hsh (m : W → W) (T lo nx sh : Nat) : Prop where
  ex : ∃ bits, 3 ≤ bits ∧ bits ≤ 27 ∧ m (nw sh) = nw (64 - bits) ∧
    ∀ j, j < 2 ^ bits → rd m (T + 4 * j) = 0 ∨ lo < rd m (T + 4 * j) ∧ rd m (T + 4 * j) < nx ∧ rd m (T + 4 * j) % 16 = 0

/-- What the results of a walk are: of the term `E` under `k` binders the term `R`. -/
abbrev Mng := Expr → Nat → Expr → Prop

/-- **The memo of the walks.**  `wk`: the meaning of a walk's number, `gn` the largest number given so far. -/
structure Walks (m : W → W) (D : Nat → Option Expr) (wk : Nat → Option Mng) (gn : Nat) : Prop where
  num : m (nw 68720001104) = nw gn ∧ gn < 4294967280
  new : ∀ x, gn < x → wk x = none
  slot : ∀ i, i < 8192 → (m (nw (242665652224 + 16 * i + 8))).toNat / 2 ^ 32 ≤ gn ∧
    ∀ φ, wk ((m (nw (242665652224 + 16 * i + 8))).toNat / 2 ^ 32) = some φ → ∀ e k, e < 2 ^ 32 → k < 2 ^ 32 → m (nw (242665652224 + 16 * i)) = nw (e + 2 ^ 32 * k) →
      ∃ E R, D e = some E ∧ D ((m (nw (242665652224 + 16 * i + 8))).toNat % 2 ^ 32) = some R ∧ φ E k R

/-- **What the walks keep at a term with loose variables**: the last result, the binders above it, the number of the walk. -/
structure Rwm (m : W → W) (D : Nat → Option Expr) (wk : Nat → Option Mng) (gn : Nat) : Prop where
  z : wk 0 = none
  at_ : ∀ n E, D n = some E → 0 < NM.rng E → rd m (col n + 12) ≤ gn ∧ ∀ φ, wk (rd m (col n + 12)) = some φ → ∃ R, D (rd m (col n)) = some R ∧ φ E (rd m (col n + 8)) R

/-- The level substitution with the number `i`. -/
def instE (A : Atoms) (i : Nat) (e : Expr) : Expr := e.instantiateLevelParams (A.inst i).ps (A.inst i).us

/-- Where a table is: its descriptor, its slots, the logarithm of its size. -/
structure Tb where
  d : W
  p : W
  cap : Nat

/-- The tables of facts: their descriptors, where they are, their size. -/
def tSCL : Tb := ⟨68720001280, 227903799296, 25⟩
def tSCP : Tb := ⟨68720001344, 228977541120, 26⟩
def tSCE : Tb := ⟨68720001408, 231125024768, 26⟩
def tSCF : Tb := ⟨68720001472, 233272508416, 26⟩
def tSCK : Tb := ⟨68720001536, 235419992064, 26⟩

/-- **The tables of facts.** -/
structure Facts (C : Ctx) (env : Env) (m : W → W) (D : Nat → Option Expr) (A : Atoms) : Prop where
  /-- a permanent term at other levels -/
  scl : ∃ f, T64.Map64 C m tSCL.d tSCL.p tSCL.cap f ∧ ∀ i e, i < 2 ^ 32 → e < 2 ^ 32 → f (nw (e + 2 ^ 32 * i)) ≠ 0 →
    i < A.nin ∧ ∃ E r, e < N1 ∧ D e = some E ∧ f (nw (e + 2 ^ 32 * i)) = nw r ∧ r < N3 ∧ D r = some (instE A i E)
  /-- equal terms (1: not found equal) -/
  scp : ∃ f, T64.Map64 C m tSCP.d tSCP.p tSCP.cap f ∧ ∀ a b, a < 2 ^ 32 → b < 2 ^ 32 → f (nw (b + 2 ^ 32 * a)) ≠ 0 → f (nw (b + 2 ^ 32 * a)) ≠ 1 → ∃ E F, D a = some E ∧ D b = some F ∧ Der env (.cv E F)
  /-- terms not found equal: no fact -/
  sce : ∃ f, T64.Map64 C m tSCE.d tSCE.p tSCE.cap f
  /-- the field `i` of the structure `u` of the type `s` -/
  scf : ∃ f, T64.Map64 C m tSCF.d tSCF.p tSCF.cap f ∧ ∀ i s u, i < 32 → s < 2 ^ 27 → u < 2 ^ 32 → f (nw (u + 2 ^ 32 * (s + 2 ^ 27 * i))) ≠ 0 →
    ∃ U r, D u = some U ∧ f (nw (u + 2 ^ 32 * (s + 2 ^ 27 * i))) = nw r ∧ r < 2 ^ 32 ∧ Fct env D U (.rd (.proj (A.name s) i U) ·) r
  /-- terms with a type that was given; fields that may be projected -/
  sck : ∃ f, T64.Map64 C m tSCK.d tSCK.p tSCK.cap f ∧
    (∀ e t, e < 2 ^ 32 → N0 ≤ t → t < 2 ^ 32 → f (nw (t + 2 ^ 32 * e)) ≠ 0 → ∃ E T, D e = some E ∧ D t = some T ∧ Der env (.chk E T)) ∧
    (∀ c i, c < 2 ^ 32 → i < N0 → f (nw (i + 2 ^ 32 * c)) ≠ 0 → ∃ s us entry, D c = some (.const s us) ∧ env.findProj? s i = some entry ∧ Der env (.guard entry us))

/-- **The open variables**, the oldest first.  A variable that says it is open is in the list at the place that it says.  (That those in the list say so
is `OpnS`: it does not hold where a check was given up.) -/
structure Opn (m : W → W) (D : Nat → Option Expr) (op : List Nat) : Prop where
  len : m (nw 68720001120) = nw op.length ∧ op.length ≤ 2 ^ 24
  at_ : ∀ i n, op[i]? = some n → rd m (245886877696 + 4 * i) = n ∧ ∃ T, D n = some (.fvar n T)
  say : ∀ n T, D n = some (.fvar n T) → rd m (col n + 4) ≠ 0 → op[rd m (col n + 4) - 1]? = some n

def OpnS (m : W → W) (op : List Nat) : Prop := ∀ i n, op[i]? = some n → rd m (col n + 4) = i + 1

/-- **The log**: every entry is a cell of a permanent number. -/
structure Log (m : W → W) : Prop where
  len : (m (nw 68720001136)).toNat ≤ 2 ^ 26
  at_ : ∀ i, i < (m (nw 68720001136)).toNat → ∃ k, m (nw (246960619520 + 8 * i)) = nw k ∧ k % 4 = 0 ∧ col N0 ≤ k ∧ k < col N1

/-- **The last closed terms made or found**: a slot names a term without a free variable. -/
structure Gch (m : W → W) (D : Nat → Option Expr) : Prop where
  at_ : ∀ i, i < 16384 → rd m (240518168576 + 4 * i) = 0 ∨ ∃ e, D (rd m (240518168576 + 4 * i)) = some e ∧ rd m (240518168576 + 4 * i) < N3

/-- **The last lists of levels that were instantiated.** -/
structure Lch (m : W → W) (A : Atoms) : Prop where
  at_ : ∀ i, i < 4096 → ∀ l j, l < 2 ^ 32 → j < 2 ^ 32 → l ≠ 0 → m (nw (240786604032 + 16 * i)) = nw (l + 2 ^ 32 * j) →
    l < A.nls ∧ j < A.nin ∧ ∃ r, m (nw (240786604032 + 16 * i + 8)) = nw r ∧ r < A.nls ∧ A.lvls r = (A.lvls l).map fun x => x.subst (A.inst j).ps (A.inst j).us

/-- **The last terms whose levels were instantiated.** -/
structure Sld (m : W → W) (D : Nat → Option Expr) (A : Atoms) : Prop where
  at_ : ∀ i, i < 1024 → ∀ e j, e < 2 ^ 32 → j < 2 ^ 32 → e ≠ 0 → m (nw (240803381248 + 16 * i)) = nw (e + 2 ^ 32 * j) →
    j < A.nin ∧ ∃ E r, e < N1 ∧ D e = some E ∧ m (nw (240803381248 + 16 * i + 8)) = nw r ∧ r < N3 ∧ D r = some (instE A j E)

/-! ## The whole -/

/-- What the proof keeps beside the memory. -/
structure Gs where
  D : Nat → Option Expr
  A : Atoms
  sk : Nat
  sn : Nat
  op : List Nat
  wk : Nat → Option Mng
  gn : Nat

/-- The words of the core: its cells; the top of the scratch stack; the scratch stack; the tables of facts; the last terms and lists; the memo, the hash tables, the open variables,
the log, the terms' cells; the rows of the terms made on the way. -/
def OwnK (k : Nat) : Prop := (68720001024 ≤ k ∧ k < 68720001600) ∨ k = 68719477760 ∨ (143881404416 ≤ k ∧ k < 148176371712) ∨ (227903799296 ≤ k ∧ k < 237567475712) ∨
  (240518168576 ≤ k ∧ k < 240786669568) ∨ (240803381248 ≤ k ∧ k < 240803397632) ∨ (242665652224 ≤ k ∧ k < 251524024320) ∨ (4026531840 ≤ k ∧ k < 4294967296)

/-- What is fixed while a declaration is checked: the old program's invariant, the environment, the permanent terms and their next number. -/
structure Pm where
  P : (W → W) → Atoms → Prop
  C : Ctx
  env : Env
  B : Nat
  D0 : Nat → Option Expr

/-- **The invariant.** -/
structure Inv (p : Pm) (m : W → W) (g : Gs) : Prop where
  old : p.P m g.A
  perm : Le p.D0 g.D
  rows : Rows m g.D g.A p.B g.sk g.sn
  nk : m (nw 68720001144) = nw g.sk
  nn : m (nw 68720001080) = nw g.sn
  cells : Cells p.env m g.D p.B
  hk : Hsh m 244813135872 N1 g.sk 68720001152
  hn : Hsh m 243739394048 N3 g.sn 68720001088
  walks : Walks m g.D g.wk g.gn
  facts : Facts p.C p.env m g.D g.A
  opn : Opn m g.D g.op
  log : Log m
  gch : Gch m g.D
  lch : Lch m g.A
  rwm : Rwm m g.D g.wk g.gn
  sld : Sld m g.D g.A

/-- Everything else may change in the core's own words. -/
def Fr (P : (W → W) → Atoms → Prop) : Prop := ∀ m m' A, P m A → (∀ k, k < 2 ^ 64 → ¬ OwnK k → m' (nw k) = m (nw k)) → P m' A

/-! ### Frames -/

section
variable {C : Ctx} {env : Env} {m m' : W → W} {D : Nat → Option Expr} {A : Atoms} {B : Nat}

theorem Lg.congr {k : Nat} (h : Lg m k) (hL : Log m) (e : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j)) : Lg m' k := by
  obtain ⟨i, h1, h2⟩ := h
  have := hL.len
  exact ⟨i, by rw [e _ (.inl rfl)]; exact h1, by rw [e _ (.inr (by omega))]; exact h2⟩

theorem Log.congr (hL : Log m) (e : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j)) : Log m' := by
  have h1 := hL.len
  refine ⟨by rw [e _ (.inl rfl)]; exact h1, fun i hi => ?_⟩
  rw [e _ (.inl rfl)] at hi
  rw [e _ (.inr (by omega))]; exact hL.at_ i hi

/-- The cells of one term, read elsewhere. -/
theorem Cell.congr {n : Nat} {e : Expr} (h : Cell env m D n e) (hg : ∀ k, Lg m k → Lg m' k) (e0 : rd m' (col n) = rd m (col n)) (e1 : rd m' (col n + 4) = rd m (col n + 4)) (e2 : rd m' (col n + 8) = rd m (col n + 8))
    (e3 : rd m' (col n + 12) = rd m (col n + 12)) : Cell env m' D n e := by
  constructor
  · rw [e0]; exact h.ty1
  · rw [e0]; exact h.ty0
  · rw [e1]; exact h.un
  · rw [e2]; exact h.co
  · rw [e3]; exact h.wh
  · rw [e0]; exact fun a b c => hg _ (h.lty a b c)
  · rw [e1]; exact fun a b c => hg _ (h.lun a b c)
  · rw [e2]; exact fun a b c => hg _ (h.lco a b c)
  · rw [e3]; exact fun a b c => hg _ (h.lwh a b c)

theorem Cell.mono {D' : Nat → Option Expr} {n : Nat} {e : Expr} (h : Cell env m D n e) (hD : Le D D') : Cell env m D' n e :=
  { h with
    ty1 := fun a b => (h.ty1 a b).mono hD
    ty0 := fun a b c => (h.ty0 a b c).mono hD
    un := fun a b c => (h.un a b c).mono hD
    co := fun a b c => (h.co a b c).mono hD
    wh := fun a b c => (h.wh a b c).mono hD }

theorem rd_col (e : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j)) {n : Nat} (hn : Rng n) {o : Nat} (ho : o = 0 ∨ o = 4 ∨ o = 8 ∨ o = 12) : rd m' (col n + o) = rd m (col n + o) := by
  unfold Rng at hn; unfold col at *
  exact rd_congr (by omega) (e _ (by omega) (by omega))

theorem Cells.congr {sk sn : Nat} (h : Cells env m D B) (hR : Rows m D A B sk sn) (hL : Log m) (e1 : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j))
    (e : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j)) : Cells env m' D B := by
  refine ⟨fun n x hn => ?_, fun n h1 h2 h3 h4 => ?_⟩
  · have hr := hR.Rng hn
    exact (h.at_ n x hn).congr (fun k hk => hk.congr hL e1) (rd_col e hr (o := 0) (.inl rfl)) (rd_col e hr (.inr (.inl rfl))) (rd_col e hr (.inr (.inr (.inl rfl)))) (rd_col e hr (.inr (.inr (.inr rfl))))
  · have hB := hR.hB
    rw [e _ (by unfold col; omega) (by unfold col; omega), e _ (by unfold col; omega) (by unfold col; omega)]; exact h.zero n h1 h2 h3 h4

theorem Hsh.congr {T lo nx nx' sh : Nat} (h : Hsh m T lo nx sh) (hx : nx ≤ nx') (hT : T % 8 = 0) (e1 : m' (nw sh) = m (nw sh)) (e : ∀ j, T ≤ j → j < T + 536870912 → m' (nw j) = m (nw j)) : Hsh m' T lo nx' sh := by
  obtain ⟨bits, b1, b2, b3, b4⟩ := h.ex
  refine ⟨bits, b1, b2, by rw [e1]; exact b3, fun j hj => ?_⟩
  have hp : 2 ^ bits ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) b2
  rw [rd_congr (m' := m') (m := m) (k := T + 4 * j) (by omega) (e _ (by omega) (by omega))]
  exact (b4 j hj).imp id fun ⟨c1, c2⟩ => ⟨c1, by omega, c2.2⟩

theorem Gch.congr (h : Gch m D) (e : ∀ j, 240518168576 ≤ j → j < 240518692864 → m' (nw j) = m (nw j)) : Gch m' D := ⟨fun i hi => by
  rw [rd_congr (m' := m') (m := m) (k := 240518168576 + 4 * i) (by omega) (e _ (by omega) (by omega))]; exact h.at_ i hi⟩

theorem Gch.mono {D' : Nat → Option Expr} (h : Gch m D) (hD : Le D D') : Gch m D' := ⟨fun i hi => (h.at_ i hi).imp id fun ⟨e, he, hl⟩ => ⟨e, hD _ _ he, hl⟩⟩

theorem Lch.congr (h : Lch m A) (e : ∀ j, 240786604032 ≤ j → j < 240786669568 → m' (nw j) = m (nw j)) : Lch m' A := ⟨fun i hi => by
  rw [e (240786604032 + 16 * i) (by omega) (by omega), e (240786604032 + 16 * i + 8) (by omega) (by omega)]; exact h.at_ i hi⟩

theorem Lch.mono {A' : Atoms} (h : Lch m A) (hA : A.Ext A') : Lch m A' := ⟨fun i hi l j h1 h2 h3 h4 => by
  obtain ⟨q1, q2, r, q3, q4, q5⟩ := h.at_ i hi l j h1 h2 h3 h4
  exact ⟨Nat.lt_of_lt_of_le q1 hA.nls, Nat.lt_of_lt_of_le q2 hA.nin, r, q3, Nat.lt_of_lt_of_le q4 hA.nls, by rw [hA.lvls r q4, hA.lvls l q1, hA.inst j q2]; exact q5⟩⟩

theorem Walks.congr {wk : Nat → Option Mng} {gn : Nat} (h : Walks m D wk gn) (e1 : m' (nw 68720001104) = m (nw 68720001104)) (e : ∀ j, 242665652224 ≤ j → j < 242665783296 → m' (nw j) = m (nw j)) :
    Walks m' D wk gn := by
  refine ⟨by rw [e1]; exact h.num, h.new, fun i hi => ?_⟩
  rw [e (242665652224 + 16 * i) (by omega) (by omega), e (242665652224 + 16 * i + 8) (by omega) (by omega)]; exact h.slot i hi

theorem Rwm.congr {wk : Nat → Option Mng} {gn sk sn : Nat} (h : Rwm m D wk gn) (hR : Rows m D A B sk sn) (e : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j)) : Rwm m' D wk gn := ⟨h.z, fun n E hn hr => by
  have r := hR.Rng hn
  have e0 := rd_col e r (o := 0) (.inl rfl)
  rw [Nat.add_zero] at e0
  rw [e0, rd_col e r (.inr (.inr (.inl rfl))), rd_col e r (.inr (.inr (.inr rfl)))]; exact h.at_ n E hn hr⟩

/-- More terms: those that are new have empty cells. -/
theorem Rwm.mono {D' : Nat → Option Expr} {wk : Nat → Option Mng} {gn : Nat} (h : Rwm m D wk gn) (hD : Le D D') (hz : ∀ n E, D' n = some E → D n = none → rd m (col n + 12) = 0) : Rwm m D' wk gn := ⟨h.z, fun n E hn hr => by
  cases c : D n with
  | none => rw [hz n E hn c, h.z]; exact ⟨Nat.zero_le _, fun _ q => nomatch q⟩
  | some E' =>
    obtain rfl : E' = E := Option.some.inj ((hD _ _ c).symm.trans hn)
    exact ⟨(h.at_ n E' c hr).1, fun φ q => let ⟨R, r1, r2⟩ := (h.at_ n E' c hr).2 φ q; ⟨R, hD _ _ r1, r2⟩⟩⟩

theorem Sld.congr (h : Sld m D A) (e : ∀ j, 240803381248 ≤ j → j < 240803397632 → m' (nw j) = m (nw j)) : Sld m' D A := ⟨fun i hi => by
  rw [e (240803381248 + 16 * i) (by omega) (by omega), e (240803381248 + 16 * i + 8) (by omega) (by omega)]; exact h.at_ i hi⟩

theorem Sld.mono {D' : Nat → Option Expr} {A' : Atoms} (h : Sld m D A) (hD : Le D D') (hA : A.Ext A') : Sld m D' A' := ⟨fun i hi e j h1 h2 h3 h4 => by
  obtain ⟨q1, E, r, q2, q3, q4, q5, q6⟩ := h.at_ i hi e j h1 h2 h3 h4
  refine ⟨Nat.lt_of_lt_of_le q1 hA.nin, E, r, q2, hD _ _ q3, q4, q5, ?_⟩
  unfold instE; rw [hA.inst j q1]; exact hD _ _ q6⟩

theorem Opn.congr {op : List Nat} {sk sn : Nat} (h : Opn m D op) (hR : Rows m D A B sk sn) (e1 : m' (nw 68720001120) = m (nw 68720001120)) (e2 : ∀ j, 245886877696 ≤ j → j < 245953986560 → m' (nw j) = m (nw j))
    (e : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j)) : Opn m' D op := by
  have hl := h.len.2
  refine ⟨by rw [e1]; exact h.len, fun i n hi => ?_, fun n T hn => ?_⟩
  · have := (List.getElem?_eq_some_iff.mp hi).1
    rw [rd_congr (m' := m') (m := m) (by omega) (e2 _ (by omega) (by omega))]; exact h.at_ i n hi
  · rw [rd_col e (hR.Rng hn) (.inr (.inl rfl))]; exact h.say n T hn

theorem OpnS.congr {op : List Nat} {sk sn : Nat} (h : OpnS m op) (ho : Opn m D op) (hR : Rows m D A B sk sn) (e : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j)) : OpnS m' op := fun i n hi => by
  obtain ⟨-, T, hT⟩ := ho.at_ i n hi
  rw [rd_col e (hR.Rng hT) (.inr (.inl rfl))]; exact h i n hi
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.Cells.congr
#print axioms ConPanqueque.Lift.Sh.Opn.congr
