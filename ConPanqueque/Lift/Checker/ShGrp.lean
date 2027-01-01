import ConPanqueque.Lift.Checker.ShCt

/-!
# the functions that call each other: what each of them does

**`Cg`**: the steps that they may make.  `Fc`, `FcO`, `Bo`, `An`, `Srt`: the forms of their answers.  **`Grp`**: what all of them do with less clock than `N`
is left; every one is then proved from the others with less.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- **The steps of the group**: `R` is closed under steps that keep what is below the top `t` of the scratch stack; the open variables are `op`. -/
structure Cg (R : (W → W) → Gs → Prop) (op : List Nat) (t : Nat) : Prop where
  cl : Clp R
  op : ∀ m g, R m g → g.op = op ∧ OpnS m op
  ss : ∀ m g, R m g → ssp m = t
  ok : t % 8 = 0 ∧ 143881404416 ≤ t ∧ t ≤ 148176367616

theorem Cg.tp {R : (W → W) → Gs → Prop} {op : List Nat} {t : Nat} (h : Cg R op t) : ∀ m g, R m g → Tp m := fun m g hr => by
  have := h.ok; unfold Tp; rw [h.ss _ _ hr]; omega
theorem Cg.clu {R : (W → W) → Gs → Prop} {op : List Nat} {t : Nat} (h : Cg R op t) : Clu R := h.cl.clu h.tp
theorem Cg.clt {S : Nat → Prop} {R : (W → W) → Gs → Prop} {op : List Nat} {t : Nat} (h : Cg R op t) : ClT S R := h.cl.clt h.tp

theorem Cg.ssOk {R : (W → W) → Gs → Prop} {op : List Nat} {t : Nat} (h : Cg R op t) {m : W → W} {g : Gs} (hr : R m g) : SsOk m := by
  have := h.ok; unfold SsOk; rw [h.ss _ _ hr]; omega

/-- **A term that the core works on**: no loose variable, and every free one is open, with a type without loose variables. -/
def Sb (op : List Nat) (e : Expr) : Prop := NM.rng e = 0 ∧ ∀ l ∈ e.fvarLeaves, l.1 ∈ op ∧ NM.rng l.2 = 0

theorem Sb.sub {op : List Nat} {e e' : Expr} (h : Sb op e) (h0 : NM.rng e' = 0) (hl : LeavesSub e' e) : Sb op e' := ⟨h0, fun l q => h.2 l (hl l q)⟩

theorem LeavesSub.rfl' {e : Expr} : LeavesSub e e := fun _ h => h
theorem LeavesSub.trans' {a b c : Expr} (h : LeavesSub a b) (h' : LeavesSub b c) : LeavesSub a c := fun l q => h' l (h l q)

/-- A proposition, by its type found without checks. -/
def Irr (env : Env) (T : Expr) : Prop := ∃ s w, Der env (.ty false T s) ∧ Der env (.rd s (.sort w)) ∧ LZero w

/-- **What lets a rule fire** (the premises of `iota` about the constructor application `Ms`, `As` the arguments before the major premise). -/
def CertP (env : Env) (isK : Bool) (T : Name) (cvj : ConstantVal) (cnP : Nat) (cv : ConstantVal) (us usj : List Level) (rl : RecRule) (rP mI : Nat) (As Ms : List Expr) : Prop :=
  ∃ c3 residual, CaseOk env isK T (recFireComparands rl cnP cv.levelParams us cvj.levelParams As rP).1 c3 ∧
    (c3 = true → Level.isEquivList usj (recFireComparands rl cnP cv.levelParams us cvj.levelParams As rP).1 = true) ∧
    (c3 = true → Der env (.cvl (Ms.take cnP) (recFireComparands rl cnP cv.levelParams us cvj.levelParams As rP).2)) ∧
    (c3 = true → Der env (.certs (cvj.type.instantiateLevelParams cvj.levelParams usj) Ms)) ∧
    (c3 = true → mI ≠ rP → piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) Ms = some residual) ∧
    (c3 = true → mI ≠ rP → Der env (.cvl (residual.getAppArgs.drop cnP) (As.drop rP)))

section
variable {σ : Type}

/-! ## Answers -/

/-- Any word, and a step. -/
def An (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (_ : W) (s' : St σ) : Prop := ∃ g', At p R φ N s' g' ∧ Up g g'
/-- Yes only if `P`. -/
def Bo (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (P : Prop) (w : W) (s' : St σ) : Prop := ∃ g', At p R φ N s' g' ∧ Up g g' ∧ (w ≠ 0 → P)
/-- A level of which `P`. -/
def Srt (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (P : Level → Prop) (w : W) (s' : St σ) : Prop := ∃ g' l, w = nw l ∧ l < g'.A.nl ∧ P (g'.A.lvl l) ∧ At p R φ N s' g' ∧ Up g g'
/-- A field of the structure `E`, where the word asks for one. -/
def FcW (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (E : Expr) (sn c : Nat) (w : W) (s' : St σ) : Prop :=
  ∃ g', At p R φ N s' g' ∧ Up g g' ∧ (w = 0 ∨ c ≠ 0 ∧ ∃ r, w = nw r ∧ Fct p.env g'.D E (.rd (.proj (g.A.name sn) (c - 1) E) ·) r)
/-- The term behind lets: its types are the types of `E`. -/
def Lts (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (E : Expr) (f : Bool) (w : W) (s' : St σ) : Prop :=
  ∃ g' r Y, w = nw r ∧ g'.D r = some Y ∧ NM.rng Y = 0 ∧ LeavesSub Y E ∧ (∀ T, Der p.env (.ty f Y T) → Der p.env (.ty f E T)) ∧ (f = true → ∀ T, Der p.env (.chk Y T) → Der p.env (.chk E T)) ∧ At p R φ N s' g' ∧ Up g g'
/-- The type of a projection, to be instantiated with the terms at the top `t` of the stack. -/
def Ptd (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (t : Nat) (E : Expr) (f : Bool) (w : W) (s' : St σ) : Prop :=
  ∃ g' n B as, w = nw n ∧ g'.D n = some B ∧ B.hasFvar = false ∧ NM.rng B ≤ as.length ∧ NM.rng B < 65535 ∧ Args s'.mem g'.D t as ∧ (∀ a ∈ as, NM.rng a = 0 ∧ LeavesSub a E) ∧ s'.mem (nw 68720001112) = nw as.length ∧
    as.length < 2 ^ 32 ∧ Der p.env (.ty f E (ins (argV as as.length) as.length B 0)) ∧ At p R φ N s' g' ∧ Up g g'

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N M : Nat} {X : MlS → W → St σ → Prop} {g g' : Gs} {w : W} {s s' : St σ}

theorem At.le (h : At p R φ M s g) (hM : M ≤ N) : At p R φ N s g := ⟨h.inv, h.r, h.ffi, Nat.le_trans h.clk hM⟩
/-- For a call with less clock. -/
theorem At.dc (h : At p R φ N s g) : At p R φ s.dec.clock s.dec g := ⟨h.inv, h.r, h.ffi, Nat.le_refl _⟩

theorem An.le (h : An p R φ M g w s') (hM : M ≤ N) : An p R φ N g w s' := let ⟨g', a, b⟩ := h; ⟨g', a.le hM, b⟩
theorem Bo.le {P : Prop} (h : Bo p R φ M g P w s') (hM : M ≤ N) : Bo p R φ N g P w s' := let ⟨g', a, b⟩ := h; ⟨g', a.le hM, b⟩
theorem Fc.le {e : Expr} {j : Expr → J} (h : Fc p R φ M g e j w s') (hM : M ≤ N) : Fc p R φ N g e j w s' := let ⟨g', r, a, b, c, d⟩ := h; ⟨g', r, a, b, c.le hM, d⟩
theorem FcO.le {e : Expr} {j : Expr → J} (h : FcO p R φ M g e j w s') (hM : M ≤ N) : FcO p R φ N g e j w s' := let ⟨g', a, b⟩ := h; ⟨g', a.le hM, b⟩
theorem FcW.le {e : Expr} {sn c : Nat} (h : FcW p R φ M g e sn c w s') (hM : M ≤ N) : FcW p R φ N g e sn c w s' := let ⟨g', a, b⟩ := h; ⟨g', a.le hM, b⟩
theorem Srt.le {P : Level → Prop} (h : Srt p R φ M g P w s') (hM : M ≤ N) : Srt p R φ N g P w s' := let ⟨g', l, a, b, c, d, e⟩ := h; ⟨g', l, a, b, c, d.le hM, e⟩
theorem Lts.le {e : Expr} {f : Bool} (h : Lts p R φ M g e f w s') (hM : M ≤ N) : Lts p R φ N g e f w s' := let ⟨g', r, Y, a, b, c, d, e, f, k, l⟩ := h; ⟨g', r, Y, a, b, c, d, e, f, k.le hM, l⟩
theorem Ptd.le {t : Nat} {e : Expr} {f : Bool} (h : Ptd p R φ M g t e f w s') (hM : M ≤ N) : Ptd p R φ N g t e f w s' :=
  let ⟨g', n, B, as, a, b, c, d, e, f, k, l, m, o, q, r⟩ := h; ⟨g', n, B, as, a, b, c, d, e, f, k, l, m, o, q.le hM, r⟩

theorem An.up (h : An p R φ N g' w s') (hu : Up g g') : An p R φ N g w s' := let ⟨g2, a, b⟩ := h; ⟨g2, a, hu.trans b⟩
theorem Bo.up {P Q : Prop} (h : Bo p R φ N g' P w s') (hu : Up g g') (hq : P → Q) : Bo p R φ N g Q w s' := let ⟨g2, a, b, c⟩ := h; ⟨g2, a, hu.trans b, fun q => hq (c q)⟩
theorem Bo.no {P : Prop} (h : At p R φ N s' g') (hu : Up g g') : Bo p R φ N g P 0 s' := ⟨g', h, hu, fun q => absurd rfl q⟩
/-- More is known. -/
theorem Fct.imp {env : Env} {D : Nat → Option Expr} {e e' : Expr} {j j' : Expr → J} {r : Nat} (h : Fct env D e j r) (hl : LeavesSub e e') (hj : ∀ E, NM.rng E = 0 → LeavesSub E e → Der env (j E) → Der env (j' E)) : Fct env D e' j' r :=
  let ⟨E, a, b, c, d⟩ := h; ⟨E, a, hj E d c b, LeavesSub.trans' c hl, d⟩
theorem Fc.up {e e' : Expr} {j j' : Expr → J} (h : Fc p R φ N g' e j w s') (hu : Up g g') (hl : LeavesSub e e') (hj : ∀ E, NM.rng E = 0 → LeavesSub E e → Der p.env (j E) → Der p.env (j' E)) : Fc p R φ N g e' j' w s' :=
  let ⟨g2, r, a, b, c, d⟩ := h; ⟨g2, r, a, b.imp hl hj, c, hu.trans d⟩
theorem FcO.up {e e' : Expr} {j j' : Expr → J} (h : FcO p R φ N g' e j w s') (hu : Up g g') (hl : LeavesSub e e') (hj : ∀ E, NM.rng E = 0 → LeavesSub E e → Der p.env (j E) → Der p.env (j' E)) : FcO p R φ N g e' j' w s' :=
  let ⟨g2, a, b, c⟩ := h; ⟨g2, a, hu.trans b, c.imp id fun ⟨r, c, d⟩ => ⟨r, c, d.imp hl hj⟩⟩
theorem Fc.o {e : Expr} {j : Expr → J} (h : Fc p R φ N g e j w s') : FcO p R φ N g e j w s' := let ⟨g2, r, a, b, c, d⟩ := h; ⟨g2, c, d, .inr ⟨r, a, b⟩⟩

/-- The word of a flag. -/
def fw (f : Bool) : W := if f then 1 else 0

/-! ## The group -/

/-- **What the functions do** with the clock `N`. -/
structure Grp (p : Pm) (φ : HolFfiState σ) (X : MlS → W → St σ → Prop) (N : Nat) : Prop where
  -- reduction
  core : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_core p.C (nw e)) (Fc p R φ N g E (.rd E ·)) X s
  core1 : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_core1 p.C (nw e)) (Fc p R φ N g E (.rd E ·)) X s
  whnf : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_whnf p.C (nw e)) (Fc p R φ N g E (.rd E ·)) X s
  run : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr) (dl : W), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_run p.C (nw e) dl 0) (Fc p R φ N g E (.rd E ·)) X s
  runF : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr) (dl : W) (sn c : Nat), At p R φ N s g → g.D e = some E → Sb op E → sn < 2 ^ 27 → c < 2 ^ 32 → c + 2 ^ 32 * sn ≠ 0 →
    (c ≠ 0 → ∃ tb, p.env.findTable? (g.A.name sn) = some tb) → wp (Nm.l_sc_run p.C (nw e) dl (nw (c + 2 ^ 32 * sn))) (FcW p R φ N g E sn c) X s
  fld : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr) (sn i : Nat), At p R φ N s g → g.D e = some E → Sb op E → sn < 2 ^ 27 → i < 2 ^ 32 → wp (Nm.l_sc_fld p.C (nw sn) (nw i) (nw e)) (FcO p R φ N g E (.rd (.proj (g.A.name sn) i E) ·)) X s
  nat : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_nat p.C (nw e)) (FcO p R φ N g E (.rd E ·)) X s
  big : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_big p.C (nw e)) (An p R φ N g) X s
  blk : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (a b : Nat) (A B : Expr), At p R φ N s g → g.D a = some A → g.D b = some B → Sb op A → Sb op B → wp (Nm.l_sc_blk p.C (nw a) (nw b)) (An p R φ N g) X s
  etaf : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (rec e : Nat) (E : Expr) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rl : RecRule), At p R φ N s g → g.D e = some E → Sb op E → rec < 2 ^ 27 → p.env.find? (g.A.name rec) = some (.recInfo cv mI rP isK [rl]) →
    wp (Nm.l_sc_etaf p.C (nw rec) (nw e)) (FcO p R φ N g E (.rds E ·)) X s
  major : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (rec e : Nat) (E : Expr) (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule), At p R φ N s g → g.D e = some E → Sb op E → rec < 2 ^ 27 → p.env.find? (g.A.name rec) = some (.recInfo cv mI rP isK rules) →
    wp (Nm.l_sc_major p.C (nw rec) (nw e)) (Fc p R φ N g E (.rds E ·)) X s
  certs : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (r i rec cj us mj b : Nat) (As Ms : List Expr) (cv cvj : ConstantVal) (mI rP cnP cnF : Nat) (isK : Bool) (T : Name) (rules : List RecRule) (rl : RecRule) (ur : List Level), At p R φ N s g →
    rec < 2 ^ 27 → p.env.find? (g.A.name rec) = some (.recInfo cv mI rP isK rules) → rl ∈ rules → (∀ m g', Inv p m g' → g'.A.name = g.A.name → RlR p m g' r rP rl) → cj < 2 ^ 27 → p.env.find? (g.A.name cj) = some (.ctorInfo cvj cnP cnF T) →
    us < g.A.nls → i < g.A.nin → g.A.inst i = NM.Inst.mk' cv.levelParams ur → ur.length = cv.levelParams.length → As.length = mI → Ms.length = cnP + rl.nfields → (∀ m g', R m g' → Args m g'.D b (As ++ Ms)) → (∀ a ∈ As ++ Ms, Sb op a) →
    wp (Nm.l_sc_certs p.C (nw r) (nw i) (nw rec) (nw cj) (nw us) (nw mj) (nw b) (nw (b + 4 * mI)) (nw cnP)) (Bo p R φ N g (CertP p.env isK T cvj cnP cv ur (g.A.lvls us) rl rP mI As Ms)) X s
  dstep : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → Sb op E → (∃ k us cv v h, E.getAppFn = .const k us ∧ p.env.find? k = some (.defnInfo cv v h) ∧ us.length = cv.levelParams.length) →
    wp (Nm.l_sc_dstep p.C (nw e)) (Fc p R φ N g E (.rd E ·)) X s
  uc : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → Sb op E →
    wp (Nm.l_sc_uc p.C (nw e)) (fun w s' => ∃ g', At p R φ N s' g' ∧ Up g g' ∧ (w = 0 ∨ ∃ c us cv v h, w = nw c ∧ c < 2 ^ 27 ∧ E.getAppFn = .const (g.A.name c) us ∧ p.env.find? (g.A.name c) = some (.defnInfo cv v h) ∧ us.length = cv.levelParams.length)) X s
  dproj : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_dproj p.C (nw e)) (FcO p R φ N g E (.rd E ·)) X s
  -- types
  inf : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr) (f : Bool), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_inf p.C (nw e) (fw f)) (Fc p R φ N g E (.ty f E ·)) X s
  inf1 : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr) (f : Bool), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_inf1 p.C (nw e) (fw f)) (Fc p R φ N g E (.ty f E ·)) X s
  sort : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr) (f : Bool), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_sort p.C (nw e) (fw f)) (Srt p R φ N g fun l => Der p.env (.ty f E (.sort l))) X s
  ca : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (a d b n i : Nat) (A B : Expr) (v : Nat → Expr) (I : NM.Inst), At p R φ N s g → g.D a = some A → Sb op A → g.D d = some B → (∀ m g', R m g' → Arb m g'.D b n v) → (∀ j, j < n → Sb op (v j)) →
    NM.rng B ≤ n → NM.rng B < 65535 → (∀ l ∈ B.fvarLeaves, l.1 ∈ op ∧ NM.rng l.2 = 0) → (i = 0 ∧ I = NM.Inst.id ∨ i ≠ 0 ∧ d < N1 ∧ i < g.A.nin ∧ I = g.A.inst i) → (i ≠ 0 → b + 4 * n ≤ t) → wp (Nm.l_sc_ca p.C (nw a) (nw d) (nw b) (nw n) (nw i)) (fun _ s' => ∃ g', At p R φ N s' g' ∧ Up g g' ∧ Der p.env (.chk A (inl I v n B 0))) X s
  guard : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (sn us i : Nat) (tb : ProjTable), At p R φ N s g → sn < 2 ^ 27 → p.env.findTable? (g.A.name sn) = some tb → us < g.A.nls → i < tb.numFields →
    wp (Nm.l_sc_guard p.C (nw sn) (nw us) (nw i)) (fun _ s' => ∃ g', At p R φ N s' g' ∧ Up g g' ∧ Der p.env (.guard (tb.entry i) (g.A.lvls us))) X s
  pty : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (S : Name) (i : Nat) (U : Expr) (f : Bool), At p R φ N s g → g.D e = some (.proj S i U) → Sb op U → wp (Nm.l_sc_pty p.C (nw e) (fw f)) (Ptd p R φ N g t (.proj S i U) f) X s
  lets : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr) (f : Bool), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_lets p.C (nw e) (fw f)) (Lts p R φ N g E f) X s
  chk : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e a : Nat) (E A : Expr), At p R φ N s g → g.D e = some E → g.D a = some A → Sb op E → Sb op A → wp (Nm.l_sc_chk p.C (nw e) (nw a)) (Bo p R φ N g (Der p.env (.chk E A))) X s
  isprop : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → Sb op E → wp (Nm.l_sc_isprop p.C (nw e)) (Bo p R φ N g (Irr p.env E)) X s
  -- conversion
  eq : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (a b : Nat) (A B : Expr), At p R φ N s g → g.D a = some A → g.D b = some B → Sb op A → Sb op B → wp (Nm.l_sc_eq p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv A B))) X s
  eq1 : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (a b : Nat) (A B : Expr), At p R φ N s g → g.D a = some A → g.D b = some B → Sb op A → Sb op B → wp (Nm.l_sc_eq1 p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv A B))) X s
  eqb : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (a b k : Nat) (A B : Expr), At p R φ N s g → g.D a = some A → g.D b = some B → Sb op A → Sb op B → k = 5 ∨ k = 6 → wp (Nm.l_sc_eqb p.C (nw a) (nw b) (nw k)) (Bo p R φ N g (Der p.env (.cv A B))) X s
  eqargs : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (a b : Nat) (A B : Expr), At p R φ N s g → g.D a = some A → g.D b = some B → Sb op A → Sb op B → A.getAppArgs.length = B.getAppArgs.length →
    wp (Nm.l_sc_eqargs p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv A.getAppFn B.getAppFn) → Der p.env (.cv A B))) X s
  eta : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (a b : Nat) (T A B : Expr), At p R φ N s g → g.D a = some (.lam T A) → g.D b = some B → Sb op (.lam T A) → Sb op B → wp (Nm.l_sc_eta p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv (.lam T A) B))) X s
  seta : ∀ R op t, Cg R op t → ∀ (s : St σ) (g : Gs) (a b : Nat) (A B : Expr), At p R φ N s g → g.D a = some A → g.D b = some B → Sb op A → Sb op B → wp (Nm.l_sc_seta p.C (nw a) (nw b)) (Bo p R φ N g (Der p.env (.cv B A))) X s

end

end ConPanqueque.Lift.Sh
