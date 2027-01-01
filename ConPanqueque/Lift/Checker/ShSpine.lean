import ConPanqueque.Lift.Checker.ShFo
import ConPanqueque.NM.Sh.Der

/-!
# spines

The arguments of an application are laid out on the scratch stack (`sc_args`); a term is applied to them, the first binders at once (`sc_app`, **`BetaR`**).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-! ## Many binders at once -/

/-- `F` is `j` functions around `B`. -/
inductive Lams : Nat → Expr → Expr → Prop
  | zero {F} : Lams 0 F F
  | succ {j F T B} : Lams j F (.lam T B) → Lams (j + 1) F B

/-- The first `j` arguments, the last one for the variable 0. -/
def argV (as : List Expr) (j i : Nat) : Expr := as.getD (j - 1 - i) (.bvar 0)

theorem argV_succ (as : List Expr) {j : Nat} {a : Expr} (h : as[j]? = some a) : argV as (j + 1) = cons a (argV as j) := by
  funext i
  cases i with
  | zero => simp [argV, cons, List.getD, h]
  | succ i => simp only [argV, cons]; rw [show j + 1 - 1 - (i + 1) = j - 1 - i by omega]

theorem argV_cl {as : List Expr} (h : ∀ a ∈ as, NM.rng a = 0) {j : Nat} (hj : j ≤ as.length) : ∀ i, i < j → NM.rng (argV as j i) = 0 := fun i hi => by
  unfold argV
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact h _ (List.getElem_mem _)

theorem Cl.argV {as : List Expr} (h : ∀ a ∈ as, NM.rng a = 0) {j : Nat} (hj : j ≤ as.length) : Cl (argV as j) j := fun i hi => bounded_of_rng (by decide) (Nat.le_of_eq (argV_cl h hj i hi))

theorem Lams.rng {j : Nat} {F B : Expr} (h : Lams j F B) (hF : NM.rng F = 0) : NM.rng B < 65535 ∧ NM.rng B ≤ j := by
  induction h with
  | zero => omega
  | succ _ ih => have := ih hF; simp only [NM.rng] at this; have := NM.rng_le (by assumption : Expr); omega

/-- **`F` applied to the arguments**, as many binders as there are at once (or fewer). -/
def BetaR (F : Expr) (as : List Expr) (E : Expr) : Prop := ∃ j B, j ≤ as.length ∧ Lams j F B ∧ (j < as.length → ∀ T C, B ≠ .lam T C) ∧ E = Expr.mkAppN (ins (argV as j) j B 0) (as.drop j)

theorem mkAppN_take_succ (F : Expr) (as : List Expr) {j : Nat} {a : Expr} (h : as[j]? = some a) : Expr.mkAppN F (as.take (j + 1)) = .app (Expr.mkAppN F (as.take j)) a := by
  rw [List.take_add_one, h, Option.toList_some, Expr.mkAppN_append_one']

theorem mkAppN_app (F : Expr) (as bs : List Expr) : Expr.mkAppN F (as ++ bs) = Expr.mkAppN (Expr.mkAppN F as) bs := by
  induction as generalizing F with
  | nil => rfl
  | cons a as ih => exact ih _

theorem rd_mkAppN {env : Env} {F G : Expr} (h : Der env (.rd F G)) (as : List Expr) : Der env (.rd (Expr.mkAppN F as) (Expr.mkAppN G as)) := by
  induction as generalizing F G with
  | nil => exact h
  | cons a as ih => exact ih (.rdFn h)

theorem Lams.rd {env : Env} {as : List Expr} (ha : ∀ a ∈ as, NM.rng a = 0) {j : Nat} {F B : Expr} (h : Lams j F B) : j ≤ as.length → Der env (.rd (Expr.mkAppN F (as.take j)) (ins (argV as j) j B 0)) := by
  induction h with
  | zero => intro _; rw [ins_zero]; exact .rdRefl
  | @succ j F T B _ ih =>
    intro hj
    have hg : as[j]? = some as[j] := List.getElem?_eq_getElem (by omega)
    rw [mkAppN_take_succ F as hg, argV_succ as hg, ← ins_cons (Cl.argV ha (by omega)) B 0]
    exact .rdTrans (.rdFn (ih (by omega))) .beta

/-- It is reached by reduction. -/
theorem BetaR.rd {env : Env} {F E : Expr} {as : List Expr} (ha : ∀ a ∈ as, NM.rng a = 0) (h : BetaR F as E) : Der env (.rd (Expr.mkAppN F as) E) := by
  obtain ⟨j, B, h1, h2, -, rfl⟩ := h
  have := rd_mkAppN (h2.rd (env := env) ha h1) (as.drop j)
  rwa [← mkAppN_app, List.take_append_drop] at this

theorem rng_mkAppN {F : Expr} {as : List Expr} (hF : NM.rng F = 0) (ha : ∀ a ∈ as, NM.rng a = 0) : NM.rng (Expr.mkAppN F as) = 0 := by
  induction as generalizing F with
  | nil => exact hF
  | cons a as ih =>
    refine ih ?_ fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have := ha a (List.mem_cons_self ..)
    simp only [NM.rng]; omega

theorem BetaR.rng {F E : Expr} {as : List Expr} (hF : NM.rng F = 0) (ha : ∀ a ∈ as, NM.rng a = 0) (h : BetaR F as E) : NM.rng E = 0 := by
  obtain ⟨j, B, h1, h2, -, rfl⟩ := h
  have := h2.rng hF
  exact rng_mkAppN (by have := (rng_ins (argV_cl ha h1) (e := B) (k := 0) this.1 (by omega)).2; omega) fun a h => ha a (List.mem_of_mem_drop h)

theorem rng_args : ∀ {e : Expr}, NM.rng e = 0 → NM.rng e.getAppFn = 0 ∧ ∀ a ∈ e.getAppArgs, NM.rng a = 0 := by
  intro e
  induction e with
  | app f a ih _ =>
    intro h
    simp only [NM.rng] at h
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h1, fun b hb => ?_⟩
    rw [Expr.getAppArgs] at hb
    rcases List.mem_append.1 hb with h | h
    · exact h2 b h
    · obtain rfl := List.mem_singleton.1 h; omega
  | _ => exact fun h => ⟨h, fun _ h => nomatch h⟩

section
variable {σ : Type}

/-! ## Arguments in memory -/

/-- **The numbers of `as` at `b`**, in order. -/
def Args (m : W → W) (D : Nat → Option Expr) (b : Nat) (as : List Expr) : Prop :=
  b % 8 = 0 ∧ 143881404416 ≤ b ∧ b + 4 * as.length ≤ 148176371712 ∧ ∀ j (h : j < as.length), D (rd m (b + 4 * j)) = some as[j]

theorem Args.mono {m m' : W → W} {D D' : Nat → Option Expr} {b : Nat} {as : List Expr} (h : Args m D b as) (hD : Le D D') (e : ∀ k, b ≤ k → k < b + 4 * as.length → m' (nw k) = m (nw k)) : Args m' D' b as := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, fun j hj => by rw [rd_congr (by omega) (e _ (by omega) (by omega))]; exact hD _ _ (h4 j hj)⟩

theorem Args.arb {m : W → W} {D : Nat → Option Expr} {b : Nat} {as : List Expr} (h : Args m D b as) {j : Nat} (hj : j ≤ as.length) : Arb m D b j (argV as j) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, h2, by omega, fun i hi => ?_⟩
  unfold argV
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact h4 _ _

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

section
variable {C : Ctx} (h : CtxOK C Nm.prog Nm.exns)
include h
theorem Fd_sc_app (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 97, 112, 112]) [a0, a1, a2] = Nm.l_sc_app C a0 a1 a2 := by unfold Fd; rw [Nm.F_sc_app h]; rfl
theorem Fd_sc_en (a0 a1 a2 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 101, 110]) [a0, a1, a2] = Nm.l_sc_en C a0 a1 a2 := by unfold Fd; rw [Nm.F_sc_en h]; rfl
end

/-- The kind, for a loop's condition. -/
theorem Inv.tag (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {n : Nat} {e : Expr} (hn : g.D n = some e) : ∃ t, t < 256 ∧ ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw t) ∧ (t = 4 ↔ ∃ F Y, e = .app F Y) ∧ (t = 5 ↔ ∃ T B, e = .lam T B) := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  refine ⟨t, w.t, w.rdT hC (h.rows.Rng hn), ?_, ?_⟩ <;> cases r <;> simp

theorem args_app (F Y : Expr) : (Expr.app F Y).getAppArgs.length = F.getAppArgs.length + 1 := by rw [Expr.getAppArgs]; simp

theorem args_none {e : Expr} (h : ¬ ∃ F Y, e = .app F Y) : e.getAppArgs = [] ∧ e.getAppFn = e := by
  cases e with
  | app F Y => exact absurd ⟨F, Y, rfl⟩ h
  | _ => exact ⟨rfl, rfl⟩

/-- **`sc_nargs`**: the number of arguments; nothing is changed. -/
theorem sc_nargs_wp (hY : Hyp p X) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) :
    wp (Nm.l_sc_nargs p.C (nw e)) (fun w s' => w = nw E.getAppArgs.length ∧ E.getAppArgs.length ≤ e ∧ s'.mem = s.mem ∧ At p R φ N s' g) X s := by
  have hC := hY.dm
  have e32 := hA.inv.rows.lt32 he
  refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ k e' E', vs = [nw k, nw e'] ∧ g.D e' = some E' ∧ k + E'.getAppArgs.length = E.getAppArgs.length ∧ k + e' ≤ e ∧ s'.mem = s.mem ∧ At p R φ N s' g) ?_ ⟨0, e, E, rfl, he, Nat.zero_add _, Nat.le_of_eq (Nat.zero_add _), rfl, hA⟩))
  rintro _ s1 ⟨k, e', E', rfl, h1, h2, h3, h4, h5⟩
  obtain ⟨t, t1, t2, t3, -⟩ := h5.inv.tag hC h1
  refine ⟨if nw t = 4 then 1 else 0, ?_, fun c => ?_, fun c => ?_⟩
  · show (ld8 p.C s1.mem (nw e' <<< (4 : Nat) + 12)).bind _ = _
    rw [t2]; rfl
  · have n4 : ¬ nw t = 4 := fun q => by rw [ite_eq_left q] at c; exact absurd c (by decide)
    have ha := (args_none fun q => n4 (by rw [t3.2 q]; rfl)).1
    rw [ha, List.length_nil, Nat.add_zero] at h2
    exact wp_pure ⟨congrArg nw h2, by omega, h4, h5⟩
  · have q : nw t = 4 := Classical.byContradiction fun q => c (ite_eq_right q)
    obtain ⟨F, Y, rfl⟩ := t3.1 ((nw_iff (b := 4) (by omega) (by decide)).1 q)
    obtain ⟨-, a, b, c, r1, -, -, d1, -, -, l1, -⟩ := h5.inv.rdApp hC h1
    rw [args_app] at h2
    refine wp_ev (s := s1.dec) r1 (wp_pure ⟨k + 1, a, F, ?_, d1, by omega, by omega, h4, h5.dec⟩)
    show [nw k + 1, nw a] = _
    rw [show (1 : W) = nw 1 from rfl, nw_add]

/-- **`sc_args`**: the arguments at `b`; only their places are written.  `b` may stand in the middle of a word: its first half stays. -/
theorem sc_args4_wp (hY : Hyp p X) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p (fun m' g' => g' = g ∧ m' = s.mem) φ N s g) {e b : Nat} {E : Expr} (he : g.D e = some E) (hb : b % 4 = 0) (hb1 : 143881404416 ≤ b) (hb2 : b ≤ 148176371712) :
    wp (Nm.l_sc_args p.C (nw e) (nw b)) (fun w s' => w = nw E.getAppArgs.length ∧ b + 4 * E.getAppArgs.length + 64 ≤ 148176367616 ∧ (∀ j a, E.getAppArgs[j]? = some a → g.D (rd s'.mem (b + 4 * j)) = some a) ∧ Inv p s'.mem g ∧ SameF φ s'.ffi ∧ s'.clock ≤ N ∧
      (∀ k, k < 2 ^ 64 → ¬ (b - b % 8 ≤ k ∧ k < b + 4 * E.getAppArgs.length) → s'.mem (nw k) = s.mem (nw k)) ∧ ∀ k, k % 4 = 0 → k < b → rd s'.mem k = rd s.mem k) X s := by
  have hC := hY.dm
  have e32 := hA.inv.rows.lt32 he
  refine wp_retS (wp_callN hA.clk (fun _ => sc_nargs_wp hY hA.dec he) ?_)
  rintro _ s1 _ ⟨rfl, n1, m1, hA1⟩
  generalize hn : E.getAppArgs.length = n at *
  have e1 : nw b + nw n <<< (2 : Nat) = nw (b + 4 * n) := by rw [nw_shl (by omega), nw_add]
  rw [e1, show (64 : W) = nw 64 from rfl, nw_add]
  refine wp_ite (fun _ => wp_throw (hY.ex _ _ g hA1.inv (hφ.same hA1.ffi))) fun c => wp_popS (wp_seqS ?_)
  have c : b + 4 * n + 64 ≤ 148176367616 := by have := mt (nw_lt (a := 148176367616) (b := b + 4 * n + 64) (by omega) (by omega)).2 c; omega
  refine wp_while (fun vs s' => ∃ i e' E' ds, vs = [nw (b + 4 * i), nw n, nw e', nw b] ∧ g.D e' = some E' ∧ E'.getAppArgs.length = i ∧ E.getAppArgs = E'.getAppArgs ++ ds ∧ Inv p s'.mem g ∧ SameF φ s'.ffi ∧ s'.clock ≤ N ∧
    ((∀ k, k < 2 ^ 64 → ¬ (b - b % 8 ≤ k ∧ k < b + 4 * n) → s'.mem (nw k) = s.mem (nw k)) ∧ ∀ k, k % 4 = 0 → k < b → rd s'.mem k = rd s.mem k) ∧ ∀ j (h : j < ds.length), g.D (rd s'.mem (b + 4 * (i + j))) = some ds[j]) ?_
    ⟨n, e, E, [], rfl, he, hn, (List.append_nil _).symm, hA1.inv, hA1.ffi, hA1.clk, ⟨fun k _ _ => by rw [m1]; rfl, fun k _ _ => by rw [m1]; rfl⟩, fun j h => absurd h (by simp)⟩
  rintro _ s2 ⟨i, e', E', ds, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hl : i + ds.length = n := by rw [← hn, h3, List.length_append, h2]
  refine ⟨if nw (b + 4 * i) ≠ nw b then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have q : i = 0 := Classical.byContradiction fun q' => by rw [ite_eq_left (nw_ne (by omega) (by omega) (by omega))] at q; exact absurd q (by decide)
    subst q
    have h0 : E'.getAppArgs = [] := List.length_eq_zero_iff.1 h2
    rw [h0, List.nil_append] at h3
    refine wp_pure ⟨rfl, c, fun j a hj => ?_, h4, h5, h6, h7⟩
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
    have := h8 j (by rw [← h3]; exact hj')
    rw [Nat.zero_add] at this
    rw [this]; exact congrArg some (by simp only [h3])
  · have i0 : i ≠ 0 := fun q' => q (by subst q'; exact ite_eq_right fun h => h rfl)
    have hap : ∃ F Y, E' = .app F Y := Classical.byContradiction fun q => i0 (by rw [← h2, (args_none q).1]; rfl)
    obtain ⟨F, Y, rfl⟩ := hap
    obtain ⟨-, a, y, _, r1, r2, -, d1, d2, -, l1, l2⟩ := h4.rdApp hC h1
    have e32' := h4.rows.lt32 h1
    rw [args_app] at h2
    have e2 : nw (b + 4 * i) - 4 = nw (b + 4 * (i - 1)) := by rw [show (4 : W) = nw 4 from rfl, nw_sub (by omega) (by omega)]; exact congrArg nw (by omega)
    have wn : ∀ k, k < 2 ^ 64 → ¬ (b - b % 8 ≤ k ∧ k < b + 4 * n) → w32 s2.mem (b + 4 * (i - 1)) (nw y) (nw k) = s2.mem (nw k) := fun k hk h => w32_ne _ (by omega) hk (by omega)
    have i4 : Inv p (w32 s2.mem (b + 4 * (i - 1)) (nw y)) g := h4.quiet hY.fr hC fun k hk h => wn k hk fun q => h (by unfold Qt; omega)
    obtain ⟨-, a', _, _, r1', -, -, d1', -⟩ := i4.rdApp hC h1
    refine wp_ev (s := s2.dec) r2 (wp_upd (m := w32 s2.mem (b + 4 * (i - 1)) (nw y)) (by show st32 p.C s2.mem (nw (b + 4 * i) - 4) (nw y) = _; rw [e2]; exact st32_w hC _ (by omega) (by omega) (by omega)) (wp_ev r1' (wp_pure
      ⟨i - 1, a', F, Y :: ds, by rw [← e2]; rfl, d1', by omega, by rw [h3, Expr.getAppArgs, List.append_assoc]; rfl, i4, h5, Nat.le_trans (Nat.sub_le _ _) h6, ⟨fun k hk h => (wn k hk h).trans (h7.1 k hk h), fun k k4 h => (rd_ne _ (by omega) (by omega) (by omega) k4 (by omega)).trans (h7.2 k k4 h)⟩, fun j hj => ?_⟩)))
    show g.D (rd (w32 s2.mem (b + 4 * (i - 1)) (nw y)) (b + 4 * (i - 1 + j))) = _
    cases j with
    | zero => rw [Nat.add_zero, rd_w32_self (by omega) (h4.rows.lt32 d2)]; exact d2
    | succ j =>
      have hj : j < ds.length := by simpa using hj
      rw [rd_ne _ (by omega) (by omega) (by omega) (by omega) (by omega), show i - 1 + (j + 1) = i + j by omega]
      exact h8 j hj

/-- The same at the start of a word. -/
theorem sc_args_wp (hY : Hyp p X) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p (fun m' g' => g' = g ∧ m' = s.mem) φ N s g) {e b : Nat} {E : Expr} (he : g.D e = some E) (hb : b % 8 = 0) (hb1 : 143881404416 ≤ b) (hb2 : b ≤ 148176371712) :
    wp (Nm.l_sc_args p.C (nw e) (nw b)) (fun w s' => w = nw E.getAppArgs.length ∧ b + 4 * E.getAppArgs.length + 64 ≤ 148176367616 ∧ Args s'.mem g.D b E.getAppArgs ∧ Inv p s'.mem g ∧ SameF φ s'.ffi ∧ s'.clock ≤ N ∧
      ∀ k, k < 2 ^ 64 → ¬ (b ≤ k ∧ k < b + 4 * E.getAppArgs.length) → s'.mem (nw k) = s.mem (nw k)) X s := by
  refine (sc_args4_wp hY hφ hA he (by omega) hb1 hb2).imp ?_ fun _ _ _ h => h
  rintro w s' ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
  exact ⟨h1, h2, ⟨hb, hb1, by omega, fun j hj => h3 j _ (List.getElem?_eq_getElem hj)⟩, h4, h5, h6, fun k hk h => h7 k hk fun q => h (by omega)⟩

/-- **`sc_app`**: `F` applied to the arguments at `b`. -/
theorem sc_app_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Cla R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {f b : Nat} {F : Expr} {as : List Expr} (hf : g.D f = some F) (hF : NM.rng F = 0)
    (hb : Args s.mem g.D b as) (ha : ∀ a ∈ as, NM.rng a = 0) : wp (Nm.l_sc_app p.C (nw f) (nw b) (nw as.length)) (fun w s' => ∃ E, BetaR F as E ∧ Ans p R φ N g E w s') X s := by
  have hC := hY.dm
  have hl := hb.2.2.1; have hb1 := hb.2.1; have hb8 := hb.1
  show wp (PM.retS _) _ _ _
  simp only [Fd_sc_inst hctx]
  refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ j e' B, vs = [nw e', nw j, nw f, nw b, nw as.length] ∧ g.D e' = some B ∧ j ≤ as.length ∧ Lams j F B ∧ s'.mem = s.mem ∧ At p R φ N s' g) ?_ ⟨0, f, F, rfl, hf, Nat.zero_le _, .zero, rfl, hA⟩))
  rintro _ s1 ⟨j, e', B, rfl, h1, h2, h3, h4, h5⟩
  have out : ∀ {s1 : St σ}, (j < as.length → ∀ T C, B ≠ .lam T C) → s1.mem = s.mem → At p R φ N s1 g → wp ((Nm.l_sc_inst p.C (nw e') (nw b) (nw j)).call (fun w => PM.popS List.tail ((PM.while (fun x1 _ => some (if x1.getD 2 0 < x1.getD 5 0 then 1 else 0)) (fun x =>
      PM.ev (fun s => ld32 p.C s.mem (x.getD 4 0 + x.getD 2 0 <<< (2 : Nat))) fun v => ((Nm.l_sc_mka p.C (x.getD 0 0) v).call (fun w => PM.pure (SR.norm (x.set 0 w))) PM.throw).seqS fun x => PM.pure (SR.norm (x.set 2 (x.getD 2 0 + 1))))
      (w :: [nw e', nw j, nw f, nw b, nw as.length])).seqS fun x => PM.pure (SR.retv (x.getD 0 0)))) PM.throw) (retQ fun w s' => ∃ E, BetaR F as E ∧ Ans p R φ N g E w s') X s1 := by
    intro s1 hn h4 h5
    have rB := h3.rng hF
    have hcl : Cla fun m' g' => R m' g' ∧ Sta s.mem m' g g' := fun m m' g1 g2 q1 q2 => ⟨hR _ _ _ _ q1.1 q2, q1.2.trans q2⟩
    have h5' : At p (fun m' g' => R m' g' ∧ Sta s.mem m' g g') φ N s1 g := ⟨h5.inv, ⟨h5.r, by rw [h4]; exact Sta.refl _ _⟩, h5.ffi, h5.clk⟩
    refine wp_callN h5'.clk (fun _ => sc_inst_wp hctx hY hS hcl hφ h5'.dec h1 (by show Arb s1.mem _ _ _ _; rw [h4]; exact hb.arb h2) rB.1 rB.2) ?_
    rintro _ s2 _ ⟨g2, r, rfl, r1, r2, r3⟩
    refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ i e2 g3, vs = [nw e2, nw e', nw i, nw f, nw b, nw as.length] ∧ j ≤ i ∧ i ≤ as.length ∧ g3.D e2 = some (Expr.mkAppN (ins (argV as j) j B 0) ((as.take i).drop j)) ∧ At p (fun m' g' => R m' g' ∧ Sta s.mem m' g g') φ N s' g3)
      ?_ ⟨j, r, g2, rfl, Nat.le_refl _, h2, ?_, r2⟩))
    · rintro _ s3 ⟨i, e2, g3, rfl, i1, i2, i3, i4⟩
      refine ⟨if nw i < nw as.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
      · have q : i = as.length := Classical.byContradiction fun q' => by rw [ite_eq_left ((nw_lt (by omega) (by omega)).2 (by omega))] at q; exact absurd q (by decide)
        subst q
        rw [List.take_length] at i3
        exact wp_pure ⟨_, ⟨j, B, h2, h3, hn, rfl⟩, g3, e2, rfl, i3, ⟨i4.inv, i4.r.1, i4.ffi, i4.clk⟩, i4.r.2.up⟩
      · have q : i < as.length := Classical.byContradiction fun q' => q (ite_eq_right (mt (nw_lt (by omega) (by omega)).1 q'))
        have hv := (hb.mono i4.r.2.D fun k k1 k2 => i4.r.2.all k (by omega) (by omega)).2.2.2 i q
        have ad : nw b + nw i <<< (2 : Nat) = nw (b + 4 * i) := by rw [nw_shl (by omega), nw_add]
        have i4 := i4.dec
        refine wp_ev (a := nw (rd s3.mem (b + 4 * i))) (by show ld32 p.C s3.mem (nw b + nw i <<< (2 : Nat)) = _; rw [ad]; exact ld32_rd hC (by omega) (by omega) (by omega)) (wp_seqS (wp_mk hcl.clo i4 (sc_mka_wp hY hS i4.dec.inv (hφ.same i4.dec.ffi) i3 hv) ?_))
        rintro _ s4 ⟨g4, r', rfl, q1, q2, q3⟩
        refine wp_pure (wp_pure ⟨i + 1, r', g4, ?_, by omega, q, ?_, q2⟩)
        · show [nw r', nw e', nw i + 1, nw f, nw b, nw as.length] = _
          rw [show (1 : W) = nw 1 from rfl, nw_add]
        · rw [List.take_add_one, List.getElem?_eq_getElem q, Option.toList_some, List.drop_append_of_le_length (by rw [List.length_take]; omega), Expr.mkAppN_append_one']; exact q1
    · rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; exact r1
  refine ⟨if nw j < nw as.length then 1 else 0, rfl, fun q => out (fun h => absurd q ?_) h4 h5, fun q => ?_⟩
  · rw [ite_eq_left ((nw_lt (by omega) (by omega)).2 h)]; decide
  · have q : j < as.length := Classical.byContradiction fun q' => q (ite_eq_right (mt (nw_lt (by omega) (by omega)).1 q'))
    obtain ⟨t, t1, t2, -, t3⟩ := h5.inv.tag hC h1
    refine wp_ev (s := s1.dec) t2 (wp_seqS (wp_ite (fun c => wp_pure (out (fun _ T C h => c (by rw [t3.2 ⟨T, C, h⟩]; rfl)) h4 h5.dec)) fun c => wp_pure ?_))
    obtain ⟨T, C, rfl⟩ := t3.1 ((nw_iff (b := 5) (by omega) (by decide)).1 (Classical.not_not.1 c))
    obtain ⟨-, a, c', -, r2, -, d2, -⟩ := h5.inv.rdLam hC h1
    refine wp_ev (s := s1.dec) r2 (wp_pure ⟨j + 1, c', C, ?_, d2, q, .succ h3, h4, h5.dec⟩)
    show [nw c', nw j + 1, nw f, nw b, nw as.length] = _
    rw [show (1 : W) = nw 1 from rfl, nw_add]


/-! ## The rest of the state -/

/-- `R` is closed under steps that keep what lies below the top of the scratch stack. -/
def Clp (R : (W → W) → Gs → Prop) : Prop := ∀ m m' g g', R m g → Stp m m' g g' → R m' g'
theorem Clp.cla (h : Clp R) : Cla R := fun m m' g g' h1 h2 => h m m' g g' h1 h2.toStp

/-- The top of the scratch stack. -/
def SsOk (m : W → W) : Prop := ssp m % 8 = 0 ∧ 143881404416 ≤ ssp m ∧ ssp m ≤ 148176371712

theorem ssp_ld (hC : Dm p.C) (m : W → W) : ld64 p.C m 68719477760 = some (nw (ssp m)) := by
  rw [show (68719477760 : W) = nw 68719477760 from rfl, ld64_nw hC (by decide) (by decide) (by decide)]; unfold ssp nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Only places above the top were written. -/
theorem stp_above {m m' : W → W} {g : Gs} {b n : Nat} (hb : ssp m ≤ b) (hb1 : 143881404416 ≤ b) (hbn : b + 4 * n ≤ 148176371712) (e : ∀ k, k < 2 ^ 64 → ¬ (b ≤ k ∧ k < b + 4 * n) → m' (nw k) = m (nw k))
    (hr : ∀ n T, g.D n = some (.fvar n T) → Rng n) : Stp m m' g g :=
  ⟨Le.refl _, Atoms.Ext.refl _, Nat.le_refl _, fun _ _ => rfl, rfl, fun n T h => by
      have := hr n T h; unfold Rng at this; exact rd_congr (by unfold col; omega) (e _ (by unfold col; omega) (by unfold col; omega)), e _ (by decide) (by omega), fun k _ h2 h3 => e k (by omega) (by omega)⟩

/-- **`sc_re`**: `F` in place of the head of `E`. -/
theorem sc_re_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clp R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) (hT : SsOk s.mem) {f e : Nat} {F E : Expr} (hf : g.D f = some F) (he : g.D e = some E)
    (hF : NM.rng F = 0) (hE : NM.rng E = 0) : wp (Nm.l_sc_re p.C (nw f) (nw e)) (fun w s' => ∃ E', BetaR F E.getAppArgs E' ∧ Ans p R φ N g E' w s') X s := by
  have hC := hY.dm
  obtain ⟨t1, t2, t3⟩ := hT
  show wp (PM.ev _ _) _ _ _
  simp only [Fd_sc_app hctx]
  obtain ⟨t, u1, u2, u3, -⟩ := hA.inv.tag hC he
  refine wp_ev u2 (wp_ite (fun c => wp_pure ?_) fun _ => wp_ev (ssp_ld hC s.mem) (wp_retS ?_))
  · have h0 := (args_none fun q => c (by rw [u3.2 q]; rfl)).1
    exact ⟨F, by rw [h0]; exact ⟨0, F, Nat.le_refl _, .zero, fun h => absurd h (Nat.lt_irrefl _), by rw [ins_zero]; rfl⟩, g, f, rfl, hf, hA, Up.refl _⟩
  have hA' : At p (fun m' g' => g' = g ∧ m' = s.mem) φ N s g := ⟨hA.inv, ⟨rfl, rfl⟩, hA.ffi, hA.clk⟩
  refine wp_callN hA.clk (fun _ => sc_args_wp hY hφ hA'.dec he t1 t2 t3) ?_
  rintro _ s1 _ ⟨rfl, q1, q2, q3, q4, q5, q6⟩
  have st : Stp s.mem s1.mem g g := stp_above (Nat.le_refl _) t2 (by omega) q6 fun n T h => hA.inv.rows.Rng h
  have hA1 : At p R φ N s1 g := ⟨q3, hR _ _ _ _ hA.r st, q4, q5⟩
  exact wp_popS (wp_callN hA1.clk (fun _ => sc_app_wp hctx hY hS hR.cla hφ hA1.dec hf hF q2 (rng_args hE).2) fun w s' _ h => wp_pure h)

/-- **`sc_rb`**: a closure, applied to the arguments in the cells from `q` on, built. -/
theorem sc_rb_wp {d : Den} (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) (hR : ClE d R) (hE : ∀ m g, R m g → CEnv m g.D g.A d) {s : St σ} {g : Gs} (hA : At p R φ N s g) {x t l n q : Nat} {v : Nat → Expr} {I : NM.Inst} {Y : Expr}
    (hx : g.D x = some Y) (hF : Frm d t n v) (hL : Lvc s.mem g.A d t x l I) (hr : NM.rng Y ≤ n) {lw : W} (hl : (l = 0 ∧ lw = 0) ∨ (l = 1 ∧ lw = s.mem (nw t))) {as : List Expr} (hq : q + 8 * as.length ≤ 148176371712) (has : ∀ j (h : j < as.length), d.c (q + 8 * j) = some as[j]) :
    wp (Nm.l_sc_rb p.C (nw x) (nw t) (nw q) (nw (q + 8 * as.length)) lw) (Ans p R φ N g (Expr.mkAppN (inl I v n Y 0) as)) X s := by
  have hC := hY.dm
  show wp (PM.retS _) _ _ _
  simp only [Fd_sc_en hctx, Fd_sc_fo hctx]
  refine wp_retS (wp_callN hA.clk (fun _ => sc_en_wp hctx hY hS hR.clw hφ hE hA.dec hx hF hL hr hl) ?_)
  rintro w0 s1 _ ⟨g1, a2, a3, a1⟩
  refine wp_popS (wp_callN a2.clk (fun _ => sc_fo_wp hctx hY hS hφ hR hE a2.dec a1) ?_)
  rintro _ s2 _ ⟨g2, r, rfl, b1, b2, b3⟩
  refine wp_popS (wp_seqS (wp_while (fun vs s' => ∃ i e g3, vs = [nw e, w0, nw x, nw t, nw (q + 8 * i), nw (q + 8 * as.length), lw] ∧ i ≤ as.length ∧ g3.D e = some (Expr.mkAppN (inl I v n Y 0) (as.take i)) ∧ At p R φ N s' g3 ∧ Up g g3) ?_
    ⟨0, r, g2, rfl, Nat.zero_le _, b1, b2, a3.trans b3⟩))
  rintro _ s3 ⟨i, e, g3, rfl, i1, i2, i3, i4⟩
  refine ⟨if nw (q + 8 * i) < nw (q + 8 * as.length) then 1 else 0, rfl, fun c => ?_, fun c => ?_⟩
  · have c : i = as.length := Classical.byContradiction fun c' => by rw [ite_eq_left ((nw_lt (by omega) (by omega)).2 (by omega))] at c; exact absurd c (by decide)
    subst c
    rw [List.take_length] at i2
    exact wp_pure ⟨g3, e, rfl, i2, i3, i4⟩
  · have c : i < as.length := Classical.byContradiction fun c' => c (ite_eq_right (mt (nw_lt (by omega) (by omega)).1 (by omega)))
    have i3 := i3.dec
    obtain ⟨c1, c2, c3, -, c5⟩ := hE _ _ i3.r _ _ (has i c)
    refine wp_ev (s := s3.dec) (ld64_nw hC c1 (by omega) (by omega)) (wp_callN i3.clk (fun _ => sc_fo_wp hctx hY hS hφ hR hE i3.dec c5) ?_)
    rintro _ s4 _ ⟨g4, y, rfl, d1, d2, d3⟩
    refine wp_popS (wp_seqS (wp_mk hR.clw.clo d2 (sc_mka_wp hY hS d2.dec.inv (hφ.same d2.dec.ffi) (d3.D _ _ i2) d1) ?_))
    rintro _ s5 ⟨g5, z, rfl, e1, e2, e3⟩
    refine wp_pure (wp_pure ⟨i + 1, z, g5, ?_, c, ?_, e2, (i4.trans d3).trans e3⟩)
    · show [nw z, w0, nw x, nw t, nw (q + 8 * i) + 8, nw (q + 8 * as.length), lw] = _
      rw [show (8 : W) = nw 8 from rfl, nw_add, show q + 8 * i + 8 = q + 8 * (i + 1) by omega]
    · rw [mkAppN_take_succ _ _ (List.getElem?_eq_getElem c)]; exact e1
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.BetaR.rd
#print axioms ConPanqueque.Lift.Sh.BetaR.rng
#print axioms ConPanqueque.Lift.Sh.sc_args_wp
#print axioms ConPanqueque.Lift.Sh.sc_app_wp
#print axioms ConPanqueque.Lift.Sh.sc_re_wp
#print axioms ConPanqueque.Lift.Sh.sc_rb_wp
