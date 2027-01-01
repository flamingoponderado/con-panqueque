import ConPanqueque.Lift.Checker.NodeLit

/-!
# every constant of a term is declared

`fe_deps_ok` walks the nodes that carry neither `NF_OK` nor a mark in the table `OkT`, and sets the mark where everything below resolves.  **`deps_ok_wp`**: if it answers a nonzero word, con-leche's
`constsResolve` holds of the node's term; the walk keeps the terms of all nodes.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms NEnt NRec absN absNRow NodesOK)

variable {σ : Type}

/-- The kind of a literal says which constructor it is. -/
def LitK (A : Atoms) : Prop := ∀ k x, A.litR k x → (k = 2 ∨ k = 3 → ∃ n, A.lit k x = .natVal n) ∧ (k = 4 → ∃ s, A.lit k x = .strVal s) ∧
  (k = 5 → ∃ b, A.lit k x = .byteArrayVal b)

/-- **The table of the nodes that resolve**: a byte is zero, or its node resolves. -/
def OkTab (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) (env : Env) : Prop := ∀ N : W, 2 ^ 31 ≤ N.toNat → N.toNat < 2281701376 →
  ld8 C m (okA N) = some 0 ∨ ∃ t, Den C m A B N t ∧ t.constsResolve env = true

theorem OkTab.keep {C : Ctx} {m m' : W → W} {A A' : Atoms} {B B' : Nat} {env env' : Env} (h : OkTab C m A B env) (hm : ∀ q, OkT q → m' q = m q)
    (hd : ∀ N t, Den C m A B N t → Den C m' A' B' N t) (hr : ∀ t : Expr, t.constsResolve env = true → t.constsResolve env' = true) : OkTab C m' A' B' env' := fun N h1 h2 =>
  (h N h1 h2).imp (fun q => (ld8_congr (hm _ (okA_nat h1 h2).2.2)).trans q) fun ⟨t, a, b⟩ => ⟨t, hd N t a, hr t b⟩

/-- **What the resolution walk needs and keeps.** -/
structure DepS (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) (env : Env) : Prop where
  kinds : Kinds C m A env
  lits : LitI m A env
  ok : ∀ N t, Den C m A B N t → m (w1A N) &&& okB ≠ 0 → t.constsResolve env = true
  cap : B ≤ 2281701376
  tbl : OkTab C m A B env

/-- What the walk of the term `t` gives. -/
def DepP (C : Ctx) (A : Atoms) (B : Nat) (env : Env) (s : St σ) (P : Prop) (w : W) (s' : St σ) : Prop :=
  s'.ffi = s.ffi ∧ OkStep s.mem s'.mem ∧ DepS C s'.mem A B env ∧ (w ≠ 0 → P)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {B : Nat} {env : Env}

theorem litC_dep {q : W} (h : LitC q) : DepC q := by
  rcases h with rfl | rfl | rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))

theorem Kinds.step {m m' : W → W} (h : Kinds C m A env) (hs : OkStep m m') : Kinds C m' A env :=
  h.congr fun q h1 _ => hs.out (fun hc => by have := hc.num; omega) (by omega)

/-- A write of the walk's cells other than the flags. -/
theorem DepS.cell (hD : DomAll C) {m m' : W → W} (h : DepS C m A B env) {c0 : W} (h0 : c0 = 68719483224 ∨ c0 = 68719478160) (hm : ∀ q, q ≠ c0 → m' q = m q) :
    OkStep m m' ∧ DepS C m' A B env := by
  have hs : OkStep m m' := .cell fun q hq => hm q fun e => hq (by subst e; rcases h0 with e | e; (exact .inl e); exact .inr (.inr (.inr (.inr (.inl e)))))
  have hc : 68719478160 ≤ c0.toNat := by rcases h0 with rfl | rfl <;> decide
  refine ⟨hs, h.kinds.step hs, ?_, fun N t hd => ?_, h.cap, h.tbl.keep (fun q hq => hm q fun e => ?_) (fun N t hd => hd.step hD hs) fun _ x => x⟩
  rotate_left 2
  · unfold OkT at hq; subst e; rcases h0 with rfl | rfl <;> revert hq <;> decide
  · have e : ∀ q : W, q.toNat < 68719478160 → m' q = m q := fun q hq => hm q fun e => by subst e; omega
    exact ⟨by rw [e _ (by decide)]; exact h.lits.fN, by rw [e _ (by decide)]; exact h.lits.fB, by rw [e _ (by decide)]; exact h.lits.fS,
      fun p N hp => by have := litCells_num hp; rw [e _ (by omega)]; exact h.lits.cell p N hp⟩
  · obtain ⟨k, a, b, c, r, -⟩ := hd.view
    rw [hm _ (fun e => by have := congrArg BitVec.toNat e; rw [w1A_toNat r.hi] at this; have := r.hi; omega)]
    exact h.ok N t (hd.back hD hs)

/-- `NF_OK` is set in a node that resolves. -/
theorem DepS.set (hD : DomAll C) {m : W → W} (h : DepS C m A B env) {N : W} {t : Expr} (hd : Den C m A B N t) (ht : t.constsResolve env = true) :
    OkStep m (upd1 m (w1A N) (m (w1A N) ||| okB)) ∧ DepS C (upd1 m (w1A N) (m (w1A N) ||| okB)) A B env := by
  obtain ⟨k, a, b, c, r, -⟩ := hd.view
  have hs := OkStep.set m r.lo (Nat.lt_of_lt_of_le r.bd h.cap)
  have e := w1A_toNat r.hi
  have hi := r.hi
  have hl : ∀ q : W, 68719476736 ≤ q.toNat → upd1 m (w1A N) (m (w1A N) ||| okB) q = m q := fun q hq => upd1_ne _ _ fun e' => by
    have := congrArg BitVec.toNat e'; omega
  refine ⟨hs, h.kinds.step hs, ?_, fun N' t' hd' hq => ?_, h.cap, h.tbl.keep (fun q hq => hl q (by unfold OkT at hq; omega)) (fun N t hd => hd.step hD hs) fun _ x => x⟩
  · exact ⟨by rw [hl _ (by decide)]; exact h.lits.fN, by rw [hl _ (by decide)]; exact h.lits.fB, by rw [hl _ (by decide)]; exact h.lits.fS,
      fun p N hp => by have := litCells_num hp; rw [hl _ (by omega)]; exact h.lits.cell p N hp⟩
  · have hd2 := hd'.back hD hs
    by_cases q : w1A N' = w1A N
    · obtain ⟨_, _, _, _, r', -⟩ := hd'.view
      have e' := w1A_toNat r'.hi
      have : N' = N := BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat q; omega)
      subst this
      rw [hd2.uniq hd]; exact ht
    · rw [upd1_ne _ _ q] at hq
      exact h.ok N' t' hd2 hq

/-- **A byte of the table is set.** -/
theorem okT_st {C : Ctx} (hD : DomAll C) (m : W → W) {N : W} (h1 : 2 ^ 31 ≤ N.toNat) (h2 : N.toNat < 2281701376) :
    ∃ m', st8 C m (okA N) 1 = some m' ∧ OkStep m m' ∧ (∀ q, ¬ OkT q → m' q = m q) ∧ ∀ N' : W, 2 ^ 31 ≤ N'.toNat → N'.toNat < 2281701376 → N' ≠ N → ld8 C m' (okA N') = ld8 C m (okA N') := by
  obtain ⟨e, -, a⟩ := okA_nat h1 h2
  have a' := a; unfold OkT at a'
  obtain ⟨m', g1, -, g2, g3, -⟩ := st8_frame (m := m) (a := okA N) 1 (hD _ (by rw [align8_toNat]; omega) (by omega) (by omega))
  have o : ∀ q, ¬ OkT q → m' q = m q := fun q hq => g2 q fun c => hq (by rw [c]; exact a)
  refine ⟨m', g1, .cell fun q hq => o q fun c => hq (.inr (.inr (.inr (.inr (.inr c))))), o, fun N' h1' h2' hne => g3 _ fun c => hne ?_⟩
  have := (okA_nat h1' h2').1
  exact BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat c; omega)

/-- The byte of a node. -/
theorem DepS.byte (hD : DomAll C) {m : W → W} (h : DepS C m A B env) {N : W} {t : Expr} (hd : Den C m A B N t) :
    ∃ v, ld8 C m (118111600640 + N) = some v ∧ (v ≠ 0 → t.constsResolve env = true) := by
  obtain ⟨k, a, b, c, r, -⟩ := hd.view
  have h1 := r.lo; have h2 := r.bd; have h3 := h.cap
  have e := okA_nat h1 (show N.toNat < 2281701376 by omega)
  have a8 := align8_toNat (okA N)
  refine ⟨_, by rw [show (118111600640 + N : W) = okA N from rfl, ld8_eq, ite_eq_left (hD _ (by omega) (by omega) (by omega))], fun hv => ?_⟩
  rcases h.tbl N h1 (by omega) with q | ⟨t', q1, q2⟩
  · rw [ld8_eq, ite_eq_left (hD _ (by omega) (by omega) (by omega))] at q
    exact absurd (Option.some.inj q) hv
  · rw [hd.uniq q1]; exact q2

/-- **The mark is set** at a node that resolves. -/
theorem DepS.mark (hD : DomAll C) {m : W → W} (h : DepS C m A B env) {N : W} {t : Expr} (hd : Den C m A B N t) (ht : t.constsResolve env = true) :
    ∃ m', st8 C m (118111600640 + N) 1 = some m' ∧ OkStep m m' ∧ DepS C m' A B env := by
  obtain ⟨k, a, b, c, r, -⟩ := hd.view
  have h1 := r.lo; have h2 := r.bd; have h3 := h.cap
  obtain ⟨m', g1, g2, g3, g4⟩ := okT_st hD m h1 (show N.toNat < 2281701376 by omega)
  have hl : ∀ q : W, q.toNat < 120259084288 → m' q = m q := fun q hq => g3 q fun c => by unfold OkT at c; omega
  refine ⟨m', g1, g2, h.kinds.step g2, ?_, fun N' t' hd' hq => ?_, h.cap, fun N' a1 a2 => ?_⟩
  · exact ⟨by rw [hl _ (by decide)]; exact h.lits.fN, by rw [hl _ (by decide)]; exact h.lits.fB, by rw [hl _ (by decide)]; exact h.lits.fS,
      fun p N hp => by have := litCells_num hp; rw [hl _ (by omega)]; exact h.lits.cell p N hp⟩
  · obtain ⟨_, _, _, _, r', -⟩ := hd'.view
    rw [hl _ (by have := w1A_toNat r'.hi; have := r'.hi; omega)] at hq
    exact h.ok N' t' (hd'.back hD g2) hq
  · by_cases e : N' = N
    · subst e; exact .inr ⟨t, hd.step hD g2, ht⟩
    · rw [g4 N' a1 a2 e]
      exact (h.tbl N' a1 a2).imp id fun ⟨t', q1, q2⟩ => ⟨t', q1.step hD g2, q2⟩

/-- The tag in the second word. -/
theorem Row.tagw (hD : DomAll C) {m : W → W} {N a b c : W} {k : Nat} (r : Row C m B N k a b c) : m (w1A N) >>> (32 : Nat) &&& 255 = nw k := by
  obtain ⟨h1, -⟩ := row_rd (C := C) m r.hi (dom_w1 hD r.lo r.hi).1
  rw [← Option.some.inj (h1.symm.trans r.tg)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (255 : W).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  omega

theorem seq_norm {k : List W → PM σ SR} {Q : SR → St σ → Prop} {vs : List W} {s : St σ} (h : wp (k vs) Q X s) : wp (PM.seqS (PM.pure (SR.norm vs)) k) Q X s :=
  wp_seqS (wp_pure h)

theorem Row.step (hD : DomAll C) {m m' : W → W} (h : OkStep m m') {N a b c : W} {k : Nat} (r : Row C m B N k a b c) : Row C m' B N k a b c := by
  obtain ⟨e1, e2, e3, e4⟩ := h.rd (C := C) r.hi (dom_w1 hD r.lo r.hi).1
  exact ⟨r.lo, r.hi, r.bd, e1.trans r.tg, e3.trans r.a, e4.trans r.b, e2.trans r.c⟩

/-- Evaluate the tests on a known tag. -/
syntax "nrm" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| nrm $[$l:location]?) => `(tactic| simp (config := {decide := true}) only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, List.tail_cons,
  ite_false, ite_true] $[$l]?)
macro "skp" : tactic => `(tactic| (refine seq_norm ?_; nrm))

/-- The recursive call. -/
noncomputable def goDeps (C : Ctx) (N : W) : PM σ W := Fd C Nm.prog (nm [102, 101, 95, 100, 101, 112, 115, 95, 111, 107]) [N]

theorem DepP.trans {s s1 s2 : St σ} {P P' : Prop} {w : W} (h1 : s1.ffi = s.ffi) (h2 : OkStep s.mem s1.mem) (h : DepP C A B env s1 P w s2) (hP : w ≠ 0 → P → P') :
    DepP C A B env s P' w s2 := ⟨h.1.trans h1, h2.trans h.2.1, h.2.2.1, fun hw => hP hw (h.2.2.2 hw)⟩

/-- The end of the walk: the flag is set if the node resolves. -/
theorem deps_fin (hD : DomAll C) {s s1 : St σ} {N r : W} {t : Expr} (f1 : s1.ffi = s.ffi) (st : OkStep s.mem s1.mem) (hS : DepS C s1.mem A B env)
    (hd : Den C s1.mem A B N t) (hr : r ≠ 0 → t.constsResolve env = true) {vs : List W} {g : List W → W} (hg : g vs = r) :
    wp (PM.seqS (if r = 0 then PM.pure (SR.norm vs) else
      PM.upd (fun x_1 => st8 C x_1 (118111600640 + N) 1) (PM.pure (SR.norm vs))) fun x => PM.pure (SR.retv (g x)))
      (retQ (DepP C A B env s (t.constsResolve env = true))) X s1 := by
  refine wp_seqS (wp_ite (fun q => wp_pure (wp_pure ?_)) fun q => ?_)
  · rw [hg]; exact ⟨f1, st, hS, hr⟩
  · obtain ⟨m', g, e1, e2⟩ := hS.mark hD hd (hr q)
    refine wp_upd g (wp_pure (wp_pure ?_))
    rw [hg]; exact ⟨f1, st.trans e1, e2, hr⟩

theorem okB_lit : (2 : W) <<< (40 : Nat) = okB := by decide

/-- **`fe_deps_ok`.** -/
theorem deps_ok_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hK : LitK A) : ∀ (n : Nat) {N : W} {t : Expr} {s : St σ}, N.toNat = n → DepS C s.mem A B env →
    Den C s.mem A B N t → wp (goDeps C N) (DepP C A B env s (t.constsResolve env = true)) X s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro N t s hn hS hd
  -- one child
  have go : ∀ {s1 : St σ} {x : W} {T : Expr} {P : Prop}, x.toNat < N.toNat → s1.ffi = s.ffi → OkStep s.mem s1.mem → DepS C s1.mem A B env → Den C s.mem A B x T →
      (T.constsResolve env = true → P) → wp (goDeps C x) (DepP C A B env s P) X s1 := fun hx f1 st hS1 hT hP =>
    (ih _ (by omega) rfl hS1 (hT.step hD st)).imp (fun _ _ h => h.trans f1 st fun _ => hP) fun _ _ _ x => x
  obtain ⟨k, a, b, c, r, hk, v⟩ := hd.view
  have dw := (dom_w1 hD r.lo r.hi).1
  unfold goDeps Fd
  rw [Nm.F_fe_deps_ok hctx]
  show wp (Nm.l_fe_deps_ok C N) _ _ _
  dsimp only [Nm.l_fe_deps_ok, Nm.s_fe_deps_ok]
  refine wp_ev (a := s.mem (w1A N)) (ld64_dom dw) (wp_ite (fun q => wp_pure ⟨rfl, .refl _, hS, fun _ => hS.ok N t hd (by rwa [okB_lit] at q)⟩) fun q0 => ?_)
  obtain ⟨v0, hv0, hv1⟩ := hS.byte hD hd
  refine wp_ev hv0 (wp_ite (fun _ => ?_) fun q => wp_pure ⟨rfl, .refl _, hS, fun _ => hv1 q⟩)
  have dc : C.dom 68719483224 = true := hD _ (by decide) (by decide) (by decide)
  refine wp_ev (a := s.mem 68719483224) (ld64_dom dc) (wp_upd (st64_dom dc) ?_)
  obtain ⟨st1, hS1⟩ := hS.cell hD (m' := upd1 s.mem 68719483224 (s.mem 68719483224 + 1)) (.inl rfl) fun q hq => upd1_ne _ _ hq
  generalize upd1 s.mem 68719483224 (s.mem 68719483224 + 1) = m1 at st1 hS1 ⊢
  rw [r.tagw hD]
  have r1 := r.step hD st1
  have hd1 := hd.step hD st1
  have fin : ∀ {s2 : St σ} {r : W} {v : W} {tg : W}, s2.ffi = s.ffi → OkStep s.mem s2.mem → DepS C s2.mem A B env → (r ≠ 0 → t.constsResolve env = true) →
      wp (PM.seqS (if r = 0 then PM.pure (SR.norm [r, tg, v, N]) else
        PM.upd (fun x_1 => st8 C x_1 (118111600640 + N) 1) (PM.pure (SR.norm [r, tg, v, N]))) fun x => PM.pure (SR.retv (x.getD 0 0)))
      (retQ (DepP C A B env s (t.constsResolve env = true))) X s2 := fun f2 st2 hS2 h =>
    deps_fin hD f2 st2 hS2 (hd.step hD st2) h rfl
  have fin1 : ∀ {s2 : St σ} {r : W} {v : W} {tg : W}, s2.ffi = s.ffi → OkStep s.mem s2.mem → DepS C s2.mem A B env → r ≠ 0 → t.constsResolve env = true →
      wp (PM.seqS (
        PM.upd (fun x_1 => st8 C x_1 (118111600640 + N) 1) (PM.pure (SR.norm [r, tg, v, N]))) fun x => PM.pure (SR.retv (x.getD 0 0)))
      (retQ (DepP C A B env s (t.constsResolve env = true))) X s2 := fun {_ r v tg} f2 st2 hS2 hr h => by
    have := fin (r := r) (v := v) (tg := tg) f2 st2 hS2 fun _ => h
    rwa [ite_eq_right hr] at this
  refine wp_retS ?_
  -- a child in its place
  have kid : ∀ {s2 : St σ} {x : W} {T : Expr} {k : W → PM σ SR} {Q : SR → St σ → Prop}, x.toNat < N.toNat → s2.ffi = s.ffi → OkStep s.mem s2.mem → DepS C s2.mem A B env →
      Den C s.mem A B x T → (∀ w s3, s3.ffi = s.ffi → OkStep s.mem s3.mem → DepS C s3.mem A B env → (w ≠ 0 → T.constsResolve env = true) → wp (k w) Q X s3) →
      wp (PM.call (Fd C Nm.prog (nm [102, 101, 95, 100, 101, 112, 115, 95, 111, 107]) [x]) k PM.throw) Q X s2 :=
    fun {s2 _ _ _ _} hx f2 st2 hS2 hT hQ => wp_call ((go (s1 := s2.dec) hx f2 st2 hS2 hT id).imp (fun w s3 ⟨a1, a2, a3, a4⟩ => hQ w s3 a1 a2 a3 a4)
      fun _ _ _ x => wp_throw x)
  cases v with
  | bvar e h => nrm; skp; skp; skp; skp; skp; refine seq_norm ?_; exact fin rfl st1 hS1 fun _ => rfl
  | sort e h h1 => nrm; skp; skp; skp; skp; skp; refine seq_norm ?_; exact fin rfl st1 hS1 fun _ => rfl
  | const e e' h h1 h2 =>
    subst e e'
    nrm; skp; skp
    obtain ⟨w, k, k1, k2, k3, -⟩ := hS1.kinds _ h
    refine wp_seqS (wp_ev r1.a (wp_ev k1 (wp_ev k2 (wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_)))) <;>
      refine (show wp _ _ _ _ from ?_) <;> nrm <;> skp <;> skp <;> skp
    · exact wp_pure ⟨rfl, st1, hS1, fun h => absurd rfl h⟩
    · exact fin1 rfl st1 hS1 (by decide) (k3.1 q)
  | @app F1 X1 o1 o2 h1 h2 =>
    nrm
    obtain ⟨u1, hu1, hu1'⟩ := hS1.byte hD (h1.step hD st1)
    refine wp_seqS (wp_ev r1.a (wp_ev hu1 (wp_popS (wp_seqI (fun vs s2 => ∃ w, vs = [a, w, nw 4, s.mem (w1A N), N] ∧ s2.ffi = s.ffi ∧ OkStep s.mem s2.mem ∧
      DepS C s2.mem A B env ∧ (w ≠ 0 → Expr.constsResolve env F1 = true)) ?_ ?_))))
    · refine wp_ite (fun _ => ?_) fun q => wp_pure ⟨1, rfl, rfl, st1, hS1, fun _ => hu1' q⟩
      exact wp_call ((go (s1 := (St.mk m1 s.clock s.ffi).dec) o1 rfl st1 hS1 h1 id).imp (fun w s3 ⟨a1, a2, a3, a4⟩ => wp_pure ⟨w, rfl, a1, a2, a3, a4⟩)
        fun _ _ _ x => wp_throw x)
    rintro vs s2 ⟨w, rfl, f2, st2, hS2, hw⟩
    nrm
    obtain ⟨u2, hu2, hu2'⟩ := hS2.byte hD (h2.step hD st2)
    refine wp_seqI (fun vs s3 => ∃ w' y, vs = [y, w', nw 4, s.mem (w1A N), N] ∧ s3.ffi = s.ffi ∧ OkStep s.mem s3.mem ∧
      DepS C s3.mem A B env ∧ (w' ≠ 0 → Expr.constsResolve env (Expr.app F1 X1) = true)) ?_ ?_
    · refine wp_ite (fun q => wp_pure ⟨w, a, rfl, f2, st2, hS2, fun h => absurd q h⟩) fun q => wp_ev (r.step hD st2).b (wp_ev hu2 ?_)
      refine wp_ite (fun _ => ?_) fun q' => wp_pure ⟨w, b, rfl, f2, st2, hS2, fun _ => ?_⟩
      · refine wp_call ((go (s1 := s2.dec) o2 f2 st2 hS2 h2 id).imp (fun w' s3 ⟨a1, a2, a3, a4⟩ => wp_pure ⟨w', b, rfl, a1, a2, a3, fun z => ?_⟩)
          fun _ _ _ x => wp_throw x)
        rw [Expr.constsResolve, hw q, a4 z]; rfl
      · rw [Expr.constsResolve, hw q, hu2' q']; rfl
    rintro vs s3 ⟨w', y, rfl, f3, st3, hS3, hw'⟩
    nrm
    exact (deps_fin hD f3 st3 hS3 (hd.step hD st3) hw' (vs := [y, w', nw 4, s.mem (w1A N), N]) (g := fun x => x.getD 1 0) rfl).imp
      (fun r s' h => by cases r <;> first | exact h | exact h.elim) fun _ _ _ x => x
  | @lam T1 B1 o1 o2 h1 h2 =>
    nrm; skp; skp; skp; skp
    refine wp_seqS (wp_ev r1.a (wp_seqS (kid (s2 := ⟨m1, s.clock, s.ffi⟩) o1 rfl st1 hS1 h1 ?_)))
    intro w s2 f2 st2 hS2 hw
    refine wp_pure (show wp _ _ _ _ from ?_)
    nrm
    refine wp_seqI (fun vs s3 => ∃ w', vs = [w', nw 5, s.mem (w1A N), N] ∧ s3.ffi = s.ffi ∧ OkStep s.mem s3.mem ∧
      DepS C s3.mem A B env ∧ (w' ≠ 0 → Expr.constsResolve env (Expr.lam T1 B1) = true)) ?_ ?_
    · refine wp_ite (fun q => wp_pure ⟨w, rfl, f2, st2, hS2, fun h => absurd q h⟩) fun q => wp_ev (r.step hD st2).b ?_
      refine kid o2 f2 st2 hS2 h2 fun w' s3 a1 a2 a3 a4 => wp_pure ⟨w', rfl, a1, a2, a3, fun z => ?_⟩
      rw [Expr.constsResolve, hw q, a4 z]; rfl
    rintro vs s3 ⟨w', rfl, f3, st3, hS3, hw'⟩
    nrm
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_ <;> refine (show wp _ _ _ _ from ?_) <;> nrm <;> skp
    · subst q; exact wp_pure ⟨f3, st3, hS3, fun h => absurd rfl h⟩
    · exact fin f3 st3 hS3 hw'
  | @pi T1 B1 o1 o2 h1 h2 =>
    nrm; skp; skp; skp; skp
    refine wp_seqS (wp_ev r1.a (wp_seqS (kid (s2 := ⟨m1, s.clock, s.ffi⟩) o1 rfl st1 hS1 h1 ?_)))
    intro w s2 f2 st2 hS2 hw
    refine wp_pure (show wp _ _ _ _ from ?_)
    nrm
    refine wp_seqI (fun vs s3 => ∃ w', vs = [w', nw 6, s.mem (w1A N), N] ∧ s3.ffi = s.ffi ∧ OkStep s.mem s3.mem ∧
      DepS C s3.mem A B env ∧ (w' ≠ 0 → Expr.constsResolve env (Expr.forallE T1 B1) = true)) ?_ ?_
    · refine wp_ite (fun q => wp_pure ⟨w, rfl, f2, st2, hS2, fun h => absurd q h⟩) fun q => wp_ev (r.step hD st2).b ?_
      refine kid o2 f2 st2 hS2 h2 fun w' s3 a1 a2 a3 a4 => wp_pure ⟨w', rfl, a1, a2, a3, fun z => ?_⟩
      rw [Expr.constsResolve, hw q, a4 z]; rfl
    rintro vs s3 ⟨w', rfl, f3, st3, hS3, hw'⟩
    nrm
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_pure ?_ <;> refine (show wp _ _ _ _ from ?_) <;> nrm <;> skp
    · subst q; exact wp_pure ⟨f3, st3, hS3, fun h => absurd rfl h⟩
    · exact fin f3 st3 hS3 hw'
  | @letE T1 V1 B1 o1 o2 o3 h1 h2 h3 =>
    nrm; skp; skp; skp; skp
    refine wp_seqS (wp_ev r1.a (wp_seqS (kid (s2 := ⟨m1, s.clock, s.ffi⟩) o1 rfl st1 hS1 h1 ?_)))
    intro w s2 f2 st2 hS2 hw
    refine wp_pure (show wp _ _ _ _ from ?_)
    nrm
    refine wp_seqI (fun vs s3 => ∃ w', vs = [w', nw 7, s.mem (w1A N), N] ∧ s3.ffi = s.ffi ∧ OkStep s.mem s3.mem ∧
      DepS C s3.mem A B env ∧ (w' ≠ 0 → (Expr.constsResolve env T1 && Expr.constsResolve env V1) = true)) ?_ ?_
    · refine wp_ite (fun q => wp_pure ⟨w, rfl, f2, st2, hS2, fun h => absurd q h⟩) fun q => wp_ev (r.step hD st2).b ?_
      refine kid o2 f2 st2 hS2 h2 fun w' s3 a1 a2 a3 a4 => wp_pure ⟨w', rfl, a1, a2, a3, fun z => ?_⟩
      rw [hw q, a4 z]; rfl
    rintro vs s3 ⟨w', rfl, f3, st3, hS3, hw'⟩
    nrm
    refine wp_ite (fun q => wp_pure ?_) fun q => wp_ev (r.step hD st3).c (kid o3 f3 st3 hS3 h3 fun w4 s4 a1 a2 a3 a4 => wp_pure ?_) <;> refine (show wp _ _ _ _ from ?_) <;> nrm <;> skp
    · subst q; exact wp_pure ⟨f3, st3, hS3, fun h => absurd rfl h⟩
    · exact fin a1 a2 a3 fun z => by rw [Expr.constsResolve, hw' q, a4 z]; rfl
  | @lit _ j x e e' h1 h2 h3 h4 =>
    subst e e'
    obtain ⟨l1, l2, l3⟩ := hK j x h4
    -- the literal's need
    have lt : ∀ {s2 : St σ} {q : W} {k : W → PM σ SR}, s2.ffi = s.ffi → OkStep s.mem s2.mem → DepS C s2.mem A B env →
        (litNeed env q = true → Expr.constsResolve env (.lit (A.lit j x)) = true) → ∀ {Q : SR → St σ → Prop},
        (∀ w s3, s3.ffi = s.ffi → OkStep s.mem s3.mem → DepS C s3.mem A B env → (w ≠ 0 → Expr.constsResolve env (.lit (A.lit j x)) = true) → wp (k w) Q X s3) →
        wp (PM.call (Nm.l_fe_lits C q) k PM.throw) Q X s2 := fun {s2 q k} f2 st2 hS2 hq Q hQ =>
      wp_call ((lits_wp hD (s := s2.dec) hS2.kinds hS2.lits q).imp (fun w s3 ⟨a1, a2, a3, a4⟩ => (by
        have hs : OkStep s2.mem s3.mem := .cell fun q hq => a2 q fun z => hq (litC_dep z)
        refine hQ w s3 (a1.trans f2) (st2.trans hs) ⟨hS2.kinds.step hs, a3, fun N' t' hd' hq' => ?_, hS2.cap, hS2.tbl.keep (fun q hq => a2 q fun z => by unfold OkT at hq; rcases z with rfl | rfl | rfl <;> revert hq <;> decide)
          (fun N t hd => hd.step hD hs) fun _ x => x⟩ fun z => hq (a4 z)
        obtain ⟨_, _, _, _, r', -⟩ := hd'.view
        rw [a2 _ (fun z => by have := (litC_dep z).num; have := w1A_toNat r'.hi; have := r'.hi; omega)] at hq'
        exact hS2.ok N' t' (hd'.back hD hs) hq')) fun _ _ _ x => wp_throw x)
    have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    all_goals nrm; skp; skp; skp; skp; skp; refine wp_seqS (wp_popS ?_); skp; skp
    · obtain ⟨n1, e1⟩ := l1 (by decide)
      refine lt (s2 := ⟨m1, s.clock, s.ffi⟩) rfl st1 hS1 (fun h => ?_) fun w s3 a1 a2 a3 a4 => wp_pure (show wp _ _ _ _ from ?_)
      · rw [e1]; exact h
      · nrm; exact fin a1 a2 a3 a4
    · obtain ⟨n1, e1⟩ := l1 (by decide)
      refine lt (s2 := ⟨m1, s.clock, s.ffi⟩) rfl st1 hS1 (fun h => ?_) fun w s3 a1 a2 a3 a4 => wp_pure (show wp _ _ _ _ from ?_)
      · rw [e1]; exact h
      · nrm; exact fin a1 a2 a3 a4
    · obtain ⟨n1, e1⟩ := l2 (by decide)
      refine lt (s2 := ⟨m1, s.clock, s.ffi⟩) rfl st1 hS1 (fun h => ?_) fun w s3 a1 a2 a3 a4 => wp_pure (show wp _ _ _ _ from ?_)
      · rw [e1]; exact h
      · nrm; exact fin a1 a2 a3 a4
    · obtain ⟨n1, e1⟩ := l3 (by decide)
      refine lt (s2 := ⟨m1, s.clock, s.ffi⟩) rfl st1 hS1 (fun h => ?_) fun w s3 a1 a2 a3 a4 => wp_pure (show wp _ _ _ _ from ?_)
      · rw [e1]; exact h
      · nrm; exact fin a1 a2 a3 a4
  | @proj i s0 E1 e e' h1 h2 o h =>
    subst e e'
    nrm; skp; skp; skp
    obtain ⟨w, k, k1, k2, k3, -⟩ := hS1.kinds _ h1
    refine wp_seqS (wp_ev r1.a (wp_ev k1 (wp_ev k2 (wp_ite (fun q => wp_pure ?_) fun q => wp_ev r1.b (kid (s2 := ⟨m1, s.clock, s.ffi⟩) o rfl st1 hS1 h
      fun w4 s4 a1 a2 a3 a4 => wp_pure ?_))))) <;> refine (show wp _ _ _ _ from ?_) <;> nrm <;> skp <;> skp
    · exact wp_pure ⟨rfl, st1, hS1, fun h => absurd rfl h⟩
    · exact fin a1 a2 a3 fun z => by rw [Expr.constsResolve, k3.1 q, a4 z]; rfl
  | fvar e h o h1 =>
    nrm; skp; skp; skp; skp; skp; skp
    exact wp_pure ⟨rfl, st1, hS1, fun h => absurd rfl h⟩

/-- The first word of a row. -/
theorem Row.word0 (hD : DomAll C) {m : W → W} {N a b c : W} {k : Nat} (r : Row C m B N k a b c) :
    ∃ w, ld64 C m (N <<< (4 : Nat)) = some w ∧ w &&& 4294967295 = a ∧ w >>> (32 : Nat) = b := by
  have e := (node_ad r.hi).1
  obtain ⟨w, h1, h2, h3⟩ := ld64_halves (by omega) r.a r.b
  refine ⟨w, h1, h2 ▸ ?_, h3 ▸ ?_⟩
  rotate_left
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hi32, BitVec.toNat_ofNat]; have := w.isLt; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, lo32, BitVec.toNat_ofNat]
  omega

/-- **`fe_ok_sweep`** only sets flags that are right. -/
theorem sweep_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hK : LitK A) {up : W} {s : St σ} (hu : up.toNat < 2 ^ 32) (hS : DepS C s.mem A B env)
    (hd : ∀ N : W, 2 ^ 31 < N.toNat → N.toNat ≤ up.toNat → ∃ t, Den C s.mem A B N t) :
    wp (Nm.l_fe_ok_sweep C up) (fun _ s' => DepP C A B env s True 0 s') X s := by
  have dc : C.dom 68719478160 = true := hD _ (by decide) (by decide) (by decide)
  dsimp only [Nm.l_fe_ok_sweep, Nm.s_fe_ok_sweep]
  refine wp_ev (a := s.mem 68719478160) (ld64_dom dc) (wp_retS (wp_seqI (fun vs s' => s' = s ∧ ∃ n : W, 2 ^ 31 < n.toNat ∧ vs = [n, up]) ?_ ?_))
  · refine wp_ite (fun q => wp_pure ⟨rfl, _, by decide, rfl⟩) fun q => wp_pure ⟨rfl, _, ?_, rfl⟩
    rw [BitVec.lt_def, show (2147483648 + 1 : W).toNat = 2 ^ 31 + 1 from rfl] at q; omega
  rintro vs s' ⟨rfl, n0, hn0, rfl⟩
  nrm
  refine wp_ite (fun _ => wp_pure ⟨rfl, .refl _, hS, fun h => absurd rfl h⟩) fun _ => wp_ite (fun _ => wp_pure ⟨rfl, .refl _, hS, fun h => absurd rfl h⟩) fun _ => ?_
  refine wp_upd (st64_dom dc) (wp_popS (wp_seqS ?_))
  obtain ⟨st1, hS1⟩ := hS.cell hD (m' := upd1 s'.mem 68719478160 (up + 1)) (.inr rfl) fun q hq => upd1_ne _ _ hq
  refine wp_while (fun vs s2 => s2.ffi = s'.ffi ∧ OkStep s'.mem s2.mem ∧ DepS C s2.mem A B env ∧ ∃ z n : W, 2 ^ 31 < n.toNat ∧ vs = [z, n, up]) ?_
    ⟨rfl, st1, hS1, 0, n0, hn0, rfl⟩
  rintro vs s2 ⟨f2, st2, hS2, zz, n, hn, rfl⟩
  refine ⟨_, rfl, fun _ => wp_pure ⟨f2, st2, hS2, fun h => absurd rfl h⟩, fun z => ?_⟩
  nrm at z
  have hle : n.toNat ≤ up.toNat := Classical.byContradiction fun h => z (ite_eq_right fun h' => h (BitVec.le_def.1 h'))
  have hn1 : 2 ^ 31 < (n + 1).toNat := by rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega
  nrm
  obtain ⟨t, hd0⟩ := hd n hn hle
  have hdn := hd0.step hD st2
  obtain ⟨k, a, b, c, r, hk, v⟩ := hdn.view
  obtain ⟨u0, hu0, -⟩ := hS2.byte hD hdn
  refine wp_ev hu0 ?_
  refine wp_seqI (fun vs s3 => s3.ffi = s'.ffi ∧ OkStep s'.mem s3.mem ∧ DepS C s3.mem A B env ∧ ∃ z : W, vs = [z, n, up]) ?_ ?_
  rotate_left
  · rintro vs s3 ⟨f3, st3, hS3, z, rfl⟩
    exact wp_pure ⟨f3, st3, hS3, z, n + 1, hn1, rfl⟩
  refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨f2, st2, hS2, _, rfl⟩
  obtain ⟨w0, g1, g2, g3⟩ := r.word0 hD
  refine wp_ev g1 (wp_ev r.tg ?_)
  rw [g2, g3]
  have walkC : ∀ {x c : W} {Q : SR → St σ → Prop} {s4 : St σ}, s4.mem = s2.mem → s4.ffi = s2.ffi → (c ≠ 0 → t.constsResolve env = true) →
      (∀ (vs : List W) (s3 : St σ), vs.tail.tail.tail = [zz, n, up] → s3.ffi = s'.ffi → OkStep s'.mem s3.mem → DepS C s3.mem A B env → Q (.norm vs) s3) →
      wp (PM.seqS (if c = 0 then PM.call (Fd C Nm.prog (nm [102, 101, 95, 100, 101, 112, 115, 95, 111, 107]) [n]) (fun w => PM.pure (SR.norm [w, x, w0, zz, n, up])) PM.throw
          else PM.pure (SR.norm [c, x, w0, zz, n, up]))
        fun x => if x.getD 0 0 = 0 then PM.pure (SR.norm x) else PM.upd (fun m => st8 C m (118111600640 + x.getD 4 0) 1) (PM.pure (SR.norm x))) Q X s4 :=
    fun {x c Q s4} e1 e2 hc hQ => by
      refine wp_seqI (fun vs s3 => ∃ c' : W, vs = [c', x, w0, zz, n, up] ∧ s3.ffi = s'.ffi ∧ OkStep s'.mem s3.mem ∧ DepS C s3.mem A B env ∧ (c' ≠ 0 → t.constsResolve env = true)) ?_ ?_
      · refine wp_ite (fun _ => ?_) fun _ => wp_pure ⟨c, rfl, e2.trans f2, by rw [e1]; exact st2, by rw [e1]; exact hS2, hc⟩
        exact wp_call ((deps_ok_wp (X := X) hctx hD hK _ rfl (s := s4.dec) (show DepS C s4.mem A B env by rw [e1]; exact hS2) (show Den C s4.mem A B n t by rw [e1]; exact hdn)).imp
          (fun w s3 ⟨a1, a2, a3, a4⟩ => wp_pure ⟨w, rfl, a1.trans (e2.trans f2), (show OkStep s'.mem s4.mem by rw [e1]; exact st2).trans a2, a3, a4⟩) fun _ _ _ x => wp_throw x)
      · rintro vs s3 ⟨c', rfl, a1, a2, a3, a4⟩
        nrm
        refine wp_ite (fun _ => wp_pure (hQ _ _ rfl a1 a2 a3)) fun q => ?_
        obtain ⟨m', m1, m2, m3⟩ := a3.mark hD (hd0.step hD a2) (a4 q)
        exact wp_upd m1 (wp_pure (hQ _ _ rfl a1 (a2.trans m2) m3))
  have walk : ∀ {x : W} {QW : SR → St σ → Prop}, wp (PM.popS (fun vs => vs.tail.tail.tail) (PM.seqS (PM.pure (SR.norm [0, x, w0, zz, n, up])) fun x =>
      PM.seqS (if x.getD 0 0 = 0 then PM.call (Fd C Nm.prog (nm [102, 101, 95, 100, 101, 112, 115, 95, 111, 107]) [x.getD 4 0]) (fun w => PM.pure (SR.norm (x.set 0 w))) PM.throw
          else PM.pure (SR.norm x))
        fun x => if x.getD 0 0 = 0 then PM.pure (SR.norm x) else PM.upd (fun m => st8 C m (118111600640 + x.getD 4 0) 1) (PM.pure (SR.norm x))))
      (midQ (fun vs s3 => s3.ffi = s'.ffi ∧ OkStep s'.mem s3.mem ∧ DepS C s3.mem A B env ∧ ∃ z, vs = [z, n, up]) QW) X s2.dec :=
    fun {x QW} => wp_popS (wp_seqS (wp_pure (walkC (c := 0) rfl rfl (fun h => absurd rfl h) fun vs s3 e a1 a2 a3 => ⟨a1, a2, a3, zz, e⟩)))
  have two : ∀ {T1 T2 : Expr}, Den C s2.mem A B a T1 → Den C s2.mem A B b T2 → (T1.constsResolve env = true → T2.constsResolve env = true → t.constsResolve env = true) →
      ∀ {z : W} {Q : SR → St σ → Prop}, (∀ s3 : St σ, s3.ffi = s'.ffi → OkStep s'.mem s3.mem → DepS C s3.mem A B env → Q (.norm [z, n, up]) s3) →
      wp (PM.ev (fun x => ld8 C x.mem (118111600640 + a)) fun v_2 => if v_2 = 0 then PM.pure (SR.norm [z, n, up]) else
        PM.ev (fun x => ld8 C x.mem (118111600640 + b)) fun v => if v = 0 then PM.pure (SR.norm [z, n, up]) else
          PM.upd (fun x_1 => st8 C x_1 (118111600640 + n) 1) (PM.pure (SR.norm [z, n, up]))) Q X s2.dec := fun {T1 T2} h1 h2 ht {z Q} hQ => by
    obtain ⟨u1, k1, k2⟩ := hS2.byte hD h1
    obtain ⟨u2, k3, k4⟩ := hS2.byte hD h2
    refine wp_ev k1 (wp_ite (fun _ => wp_pure (hQ _ f2 st2 hS2)) fun q1 => wp_ev k3 (wp_ite (fun _ => wp_pure (hQ _ f2 st2 hS2)) fun q2 => ?_))
    obtain ⟨m', m1, m2, m3⟩ := hS2.mark hD hdn (ht (k2 q1) (k4 q2))
    exact wp_upd m1 (wp_pure (hQ _ f2 (st2.trans m2) m3))
  have touch : ∀ {x : W} {T : Expr}, Den C s2.mem A B x T → ∃ w, ld64 C s2.mem (x <<< (4 : Nat)) = some w := fun h => by
    obtain ⟨_, _, _, _, r, -, -⟩ := h.view
    obtain ⟨w, q, -⟩ := r.word0 hD
    exact ⟨w, q⟩
  cases v with
  | app o1 o2 h1 h2 =>
    obtain ⟨x1, e1⟩ := touch h1; obtain ⟨x2, e2⟩ := touch h2
    nrm; refine wp_ev e1 (wp_ev e2 ?_); exact two h1 h2 (fun x y => by rw [Expr.constsResolve, x, y]; rfl) fun s3 a1 a2 a3 => ⟨a1, a2, a3, _, rfl⟩
  | lam o1 o2 h1 h2 =>
    obtain ⟨x1, e1⟩ := touch h1; obtain ⟨x2, e2⟩ := touch h2
    nrm; refine wp_ev e1 (wp_ev e2 ?_); exact two h1 h2 (fun x y => by rw [Expr.constsResolve, x, y]; rfl) fun s3 a1 a2 a3 => ⟨a1, a2, a3, _, rfl⟩
  | pi o1 o2 h1 h2 =>
    obtain ⟨x1, e1⟩ := touch h1; obtain ⟨x2, e2⟩ := touch h2
    nrm; refine wp_ev e1 (wp_ev e2 ?_); exact two h1 h2 (fun x y => by rw [Expr.constsResolve, x, y]; rfl) fun s3 a1 a2 a3 => ⟨a1, a2, a3, _, rfl⟩
  | @lit _ j x e e' h1 h2 h3 h4 =>
    subst e
    have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> nrm <;> exact walk
  | letE o1 o2 o3 h1 h2 h3 =>
    obtain ⟨u1, k1, q1⟩ := hS2.byte hD h1
    obtain ⟨u2, k2, q2⟩ := hS2.byte hD h2
    obtain ⟨u3, k3, q3⟩ := hS2.byte hD h3
    nrm
    refine wp_popS (wp_seqS (wp_ev k1 (wp_ite (fun _ => wp_pure ?_) fun z1 => wp_ev k2 (wp_ite (fun _ => wp_pure ?_) fun z2 => wp_ev r.c (wp_ev k3 (wp_pure ?_))))))
    · exact walkC (c := 0) rfl rfl (fun h => absurd rfl h) fun vs s3 e a1 a2 a3 => ⟨a1, a2, a3, zz, e⟩
    · exact walkC (c := 0) rfl rfl (fun h => absurd rfl h) fun vs s3 e a1 a2 a3 => ⟨a1, a2, a3, zz, e⟩
    · exact walkC (c := u3) rfl rfl (fun z3 => by rw [Expr.constsResolve, q1 z1, q2 z2, q3 z3]; rfl) fun vs s3 e a1 a2 a3 => ⟨a1, a2, a3, zz, e⟩
  | _ => nrm; exact walk

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.deps_ok_wp
#print axioms ConPanqueque.Lift.Front.sweep_wp
