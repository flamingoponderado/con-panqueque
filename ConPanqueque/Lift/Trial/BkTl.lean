import ConPanqueque.Lift.Trial.BkFv

/-!
# Trial: spines and telescopes

Reading a term down its spine or its telescope: **`Kx.fn`** (`xo_fn` = `getAppFn`), **`Kx.nargs`**, **`Kx.args`**
(`getAppArgs`), **`Kx.strip`** (`xo_strip` = `stripPis`/`stripLams`), **`Kx.piCount`**, **`Kx.piResult`**, **`Kx.arg`**.
**`Kx.Fil`**: an array that is being filled.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart QP2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem nwInj {a b : Nat} (h1 : a < 2 ^ 64) (h2 : b < 2 ^ 64) (h : nw a = nw b) : a = b := by
  have := congrArg BitVec.toNat h
  unfold nw at this
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this

/-! ### Node views by tag -/

/-- **An application node.** -/
theorem Kx.vApp (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : ∃ tg a b, ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧
    ((tg = 4 ∧ ∃ f y, t = .app f y ∧ x.D a f ∧ x.D b y ∧ a.toNat < N.toNat) ∨ (tg ≠ 4 ∧ (∀ f y, t ≠ .app f y))) := by
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
  refine ⟨_, a, b, r.tg, r.a, r.b, ?_⟩
  cases v with
  | app o1 o2 k1 k2 => exact .inl ⟨rfl, _, _, rfl, k1, k2, o1⟩
  | lit e1 e2 j1 j2 =>
    refine .inr ⟨fun e => ?_, fun _ _ e => nomatch e⟩
    have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (4 : W).toNat = 4 from rfl] at this; omega
  | bvar | sort | const | lam | pi | letE | proj | fvar => exact .inr ⟨by decide, fun _ _ e => nomatch e⟩

/-- **A product node.** -/
theorem Kx.vPi (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : ∃ tg a b, ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧
    ((tg = 6 ∧ ∃ d y, t = .forallE d y ∧ x.D a d ∧ x.D b y ∧ b.toNat < N.toNat) ∨ (tg ≠ 6 ∧ (∀ d y, t ≠ .forallE d y))) := by
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
  refine ⟨_, a, b, r.tg, r.a, r.b, ?_⟩
  cases v with
  | pi o1 o2 k1 k2 => exact .inl ⟨rfl, _, _, rfl, k1, k2, o2⟩
  | lit e1 e2 j1 j2 =>
    refine .inr ⟨fun e => ?_, fun _ _ e => nomatch e⟩
    have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at this; omega
  | bvar | sort | const | lam | app | letE | proj | fvar => exact .inr ⟨by decide, fun _ _ e => nomatch e⟩

/-- **An abstraction node.** -/
theorem Kx.vLam (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : ∃ tg a b, ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧
    ((tg = 5 ∧ ∃ d y, t = .lam d y ∧ x.D a d ∧ x.D b y ∧ b.toNat < N.toNat) ∨ (tg ≠ 5 ∧ (∀ d y, t ≠ .lam d y))) := by
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
  refine ⟨_, a, b, r.tg, r.a, r.b, ?_⟩
  cases v with
  | lam o1 o2 k1 k2 => exact .inl ⟨rfl, _, _, rfl, k1, k2, o2⟩
  | lit e1 e2 j1 j2 =>
    refine .inr ⟨fun e => ?_, fun _ _ e => nomatch e⟩
    have := congrArg BitVec.toNat e; rw [nw_toNat (by omega), show (5 : W).toNat = 5 from rfl] at this; omega
  | bvar | sort | const | pi | app | letE | proj | fvar => exact .inr ⟨by decide, fun _ _ e => nomatch e⟩

theorem fn_not {t : Expr} (h : ∀ f y, t ≠ .app f y) : t.getAppFn = t ∧ t.getAppArgs = [] := by
  cases t with
  | app f y => exact absurd rfl (h f y)
  | _ => exact ⟨rfl, rfl⟩

theorem pi_not {t : Expr} (h : ∀ d y, t ≠ .forallE d y) : t.piBinders = ([], t) ∧ t.piResult = t := by
  cases t with
  | forallE f y => exact absurd rfl (h f y)
  | _ => exact ⟨rfl, rfl⟩

theorem pi_snd : ∀ t : Expr, t.piBinders.2 = t.piResult
  | .forallE _ b => pi_snd b
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ | .fvar _ _ => rfl

/-- A spine is no longer than the number of its node. -/
theorem Kx.args_lt (x : Kx V G g0 s) : ∀ (t : Expr) {N : W}, x.D N t → t.getAppArgs.length < N.toNat + 1 ∧ N.toNat < 2 ^ 32
  | .app f y, N, h => by
    obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
    have hN := r.hi
    cases v with
    | app o1 o2 k1 k2 =>
      have := (Kx.args_lt x f k1).1
      rw [Expr.getAppArgs, List.length_append]
      exact ⟨by show _ + 1 < _; omega, hN⟩
  | .bvar _, N, h | .sort _, N, h | .const _ _, N, h | .lam _ _, N, h | .forallE _ _, N, h | .letE _ _ _, N, h | .lit _, N, h | .proj _ _ _, N, h | .fvar _ _, N, h => by
    obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
    exact ⟨Nat.succ_pos _, r.hi⟩

/-- A telescope is no longer than the number of its node. -/
theorem Kx.pis_lt (x : Kx V G g0 s) : ∀ (t : Expr) {N : W}, x.D N t → t.piBinders.1.length < N.toNat + 1 ∧ N.toNat < 2 ^ 32
  | .forallE f y, N, h => by
    obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
    have hN := r.hi
    cases v with
    | pi o1 o2 k1 k2 =>
      have := (Kx.pis_lt x y k2).1
      exact ⟨by show y.piBinders.1.length + 1 < _; omega, hN⟩
  | .bvar _, N, h | .sort _, N, h | .const _ _, N, h | .lam _ _, N, h | .app _ _, N, h | .letE _ _ _, N, h | .lit _, N, h | .proj _ _ _, N, h | .fvar _ _, N, h => by
    obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
    exact ⟨Nat.succ_pos _, r.hi⟩

/-! ### Reading -/

/-- What a function that only reads leaves. -/
def Kx.Rd (_ : Kx V G g0 s) (Φ : W → Prop) (w : W) (s' : St σ) : Prop := Φ w ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi

/-- The call of a function that only reads. -/
theorem Kx.callR (x : Kx V G g0 s) {Φ : W → Prop} {α : Type} {f : PM σ W} {κ : W → PM σ α} {Q : α → St σ → Prop} (h : wp f (x.dec.Rd Φ) X s.dec)
    (hk : ∀ w s' (y : Kx V G g0 s'), (∀ k Z, x.Le k Z y) → y.top = x.top → s'.mem = s.mem → Φ w → wp (κ w) Q X s') : wp (PM.call f κ PM.throw) Q X s :=
  wp_call (h.imp (fun w s' ⟨h1, h2, h3⟩ => hk w s' (x.still h2 h3) (fun _ _ => x.le_still h2 h3) rfl h2 h1) fun _ _ _ q => wp_throw q)

theorem if1 {p : Prop} [Decidable p] : ((if p then (1 : W) else 0) = 0 ↔ ¬ p) := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun e => absurd e (by decide), fun e => absurd h e⟩
  · rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩

/-- **`xo_fn`**: the head of a spine. -/
theorem Kx.fn (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : wp (Nm.l_xo_fn C N) (x.Rd fun w => x.D w t.getAppFn) X s := by
  dsimp only [Nm.l_xo_fn, Nm.s_xo_fn]
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ N' T, vs = [N'] ∧ x.D N' T ∧ t.getAppFn = T.getAppFn) ?_ ⟨⟨rfl, rfl⟩, N, t, rfl, h, rfl⟩
  rintro vs s1 ⟨h1, N', T, rfl, hT, e⟩
  obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := x.vApp hT
  refine ⟨if tg = 4 then 1 else 0, ?_, fun z => ?_, fun z => ?_⟩
  · show (ld8 C s1.mem (N' <<< (4 : Nat) + 12)).bind _ = _
    rw [h1.1, l1]; rfl
  · rcases hv with ⟨rfl, -⟩ | ⟨-, hv⟩
    · exact absurd z (by decide)
    · exact wp_pure ⟨by rw [e, (fn_not hv).1]; exact hT, h1⟩
  · rcases hv with ⟨rfl, f, y, rfl, d1, d2, -⟩ | ⟨hn, -⟩
    · refine wp_ev (a := a) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact l2) (wp_pure ⟨h1, a, f, rfl, d1, e⟩)
    · exact absurd (ite_eq_right hn) z

/-- **`xo_nargs`**: the number of arguments. -/
theorem Kx.nargs (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : wp (Nm.l_xo_nargs C N) (x.Rd fun w => w = nw t.getAppArgs.length) X s := by
  dsimp only [Nm.l_xo_nargs, Nm.s_xo_nargs]
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ n N' T, vs = [nw n, N'] ∧ x.D N' T ∧ t.getAppArgs.length = T.getAppArgs.length + n) ?_ ⟨⟨rfl, rfl⟩, 0, N, t, rfl, h, rfl⟩
  rintro vs s1 ⟨h1, n, N', T, rfl, hT, e⟩
  obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := x.vApp hT
  refine ⟨if tg = 4 then 1 else 0, ?_, fun z => ?_, fun z => ?_⟩
  · show (ld8 C s1.mem (N' <<< (4 : Nat) + 12)).bind _ = _
    rw [h1.1, l1]; rfl
  · rcases hv with ⟨rfl, -⟩ | ⟨-, hv⟩
    · exact absurd z (by decide)
    · exact wp_pure ⟨by rw [e, (fn_not hv).2]; show nw n = nw (0 + n); rw [Nat.zero_add], h1⟩
  · rcases hv with ⟨rfl, f, y, rfl, d1, d2, -⟩ | ⟨hn, -⟩
    · refine wp_ev (a := a) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact l2) (wp_pure ⟨h1, n + 1, a, f, ?_, d1, ?_⟩)
      · show [nw n + 1, a] = _
        rw [show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm]
      · rw [e, Expr.getAppArgs, List.length_append]; show _ + 1 + n = _; omega
    · exact absurd (ite_eq_right hn) z

/-- **`ix_pi_count`**: the length of a telescope. -/
theorem Kx.piCount (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : wp (Nm.l_ix_pi_count C N) (x.Rd fun w => w = nw t.piBinders.1.length) X s := by
  dsimp only [Nm.l_ix_pi_count, Nm.s_ix_pi_count]
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ n N' T, vs = [nw n, N'] ∧ x.D N' T ∧ t.piBinders.1.length = T.piBinders.1.length + n) ?_ ⟨⟨rfl, rfl⟩, 0, N, t, rfl, h, rfl⟩
  rintro vs s1 ⟨h1, n, N', T, rfl, hT, e⟩
  obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := x.vPi hT
  refine ⟨if tg = 6 then 1 else 0, ?_, fun z => ?_, fun z => ?_⟩
  · show (ld8 C s1.mem (N' <<< (4 : Nat) + 12)).bind _ = _
    rw [h1.1, l1]; rfl
  · rcases hv with ⟨rfl, -⟩ | ⟨-, hv⟩
    · exact absurd z (by decide)
    · exact wp_pure ⟨by rw [e, (pi_not hv).1]; show nw n = nw (0 + n); rw [Nat.zero_add], h1⟩
  · rcases hv with ⟨rfl, f, y, rfl, d1, d2, -⟩ | ⟨hn, -⟩
    · refine wp_ev (a := b) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact l3) (wp_pure ⟨h1, n + 1, b, y, ?_, d2, ?_⟩)
      · show [nw n + 1, b] = _
        rw [show nw n + 1 = nw (n + 1) from (BitVec.ofNat_add ..).symm]
      · rw [e]; show y.piBinders.1.length + 1 + n = _; omega
    · exact absurd (ite_eq_right hn) z

/-- **`ix_pi_result`**: what stands under a telescope. -/
theorem Kx.piResult (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : wp (Nm.l_ix_pi_result C N) (x.Rd fun w => x.D w t.piResult) X s := by
  dsimp only [Nm.l_ix_pi_result, Nm.s_ix_pi_result]
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ N' T, vs = [N'] ∧ x.D N' T ∧ t.piResult = T.piResult) ?_ ⟨⟨rfl, rfl⟩, N, t, rfl, h, rfl⟩
  rintro vs s1 ⟨h1, N', T, rfl, hT, e⟩
  obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := x.vPi hT
  refine ⟨if tg = 6 then 1 else 0, ?_, fun z => ?_, fun z => ?_⟩
  · show (ld8 C s1.mem (N' <<< (4 : Nat) + 12)).bind _ = _
    rw [h1.1, l1]; rfl
  · rcases hv with ⟨rfl, -⟩ | ⟨-, hv⟩
    · exact absurd z (by decide)
    · exact wp_pure ⟨by rw [e, (pi_not hv).2]; exact hT, h1⟩
  · rcases hv with ⟨rfl, f, y, rfl, d1, d2, -⟩ | ⟨hn, -⟩
    · refine wp_ev (a := b) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact l3) (wp_pure ⟨h1, b, y, rfl, d2, e⟩)
    · exact absurd (ite_eq_right hn) z

/-! ### An array that is being filled -/

/-- Room for `n` nodes at `p`. -/
def Kx.Buf (x : Kx V G g0 s) (p : W) (n : Nat) : Prop := p.toNat % 4 = 0 ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 4 * n ≤ x.top

/-- **The cells `j` with `S j` hold `ts j`.** -/
def Kx.Fil (x : Kx V G g0 s) (p : W) (n : Nat) (S : Nat → Prop) (ts : Nat → Expr) : Prop := x.Buf p n ∧ ∀ j, j < n → S j → ∃ w, ld32 C s.mem (ad4 p j) = some w ∧ w.toNat < 2 ^ 32 ∧ x.D w (ts j)

theorem Kx.Fil.start {x : Kx V G g0 s} {p : W} {n : Nat} {S : Nat → Prop} {ts : Nat → Expr} (h : x.Buf p n) (hS : ∀ j, j < n → ¬ S j) : x.Fil p n S ts := ⟨h, fun j hj q => absurd q (hS j hj)⟩

theorem Kx.Fil.move {x : Kx V G g0 s} {p : W} {n : Nat} {S : Nat → Prop} {ts : Nat → Expr} (h : x.Fil p n S ts) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hk : x.top ≤ k) : y.Fil p n S ts := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨h1, h2, Nat.le_trans h3 hl.top⟩, fun j hj q => ?_⟩
  obtain ⟨w, w1, w2, w3⟩ := h4 j hj q
  obtain ⟨-, a2, a3, a4, -⟩ := ar_at h1 h2 h3 x.th x.t8 hj
  exact ⟨w, (ld32_congr a2 (hl.ar _ a3 (Nat.lt_of_lt_of_le a4 hk))).trans w1, w2, hl.den w3⟩

/-- An array whose cells are the same later. -/
theorem Kx.Fil.keep {x : Kx V G g0 s} {p : W} {n : Nat} {S : Nat → Prop} {ts : Nat → Expr} (h : x.Fil p n S ts) {k : Nat} {Z : W → Prop} {y : Kx V G g0 s'} (hl : x.Le k Z y) (hc : ∀ j, j < n → ld32 C s'.mem (ad4 p j) = ld32 C s.mem (ad4 p j)) : y.Fil p n S ts :=
  ⟨⟨h.1.1, h.1.2.1, Nat.le_trans h.1.2.2 hl.top⟩, fun j hj q => by
    obtain ⟨w, w1, w2, w3⟩ := h.2 j hj q
    exact ⟨w, (hc j hj).trans w1, w2, hl.den w3⟩⟩

/-- **One more cell.** -/
theorem Kx.Fil.put {x : Kx V G g0 s} {p : W} {n : Nat} {S : Nat → Prop} {ts : Nat → Expr} (h : x.Fil p n S ts) {j : Nat} (hj : j < n) {w : W} (hw : x.D w (ts j)) {Z : W → Prop} :
    ∃ m', ConPanqueque.Lift.st32 C s.mem (ad4 p j) w = some m' ∧ (∀ b : W, b.toNat % 4 = 0 → b ≠ ad4 p j → ld32 C m' b = ld32 C s.mem b) ∧
      ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), x.Le (p.toNat / 8 * 8) Z y ∧ y.top = x.top ∧ y.Fil p n (fun i => S i ∨ i = j) ts := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have hx := x.th
  have at' : ∀ {i : Nat}, i < n → (ad4 p i).toNat = p.toNat + 4 * i := fun hi => ad4_toNat (by omega)
  have ej := at' hj
  have hw32 : w.toNat < 2 ^ 32 := (x.args_lt _ hw).2
  obtain ⟨m', e1, e2, e3, y, y1, y2, -⟩ := x.st32 (Z := Z) (k := p.toNat / 8 * 8) (a := ad4 p j) w (by omega) (by omega) (by omega) (by omega)
  refine ⟨m', e1, e3, y, y1, y2, ⟨h1, h2, by rw [y2]; exact h3⟩, fun i hi q => ?_⟩
  by_cases e : i = j
  · subst e
    exact ⟨w, by rw [lo32_small hw32] at e2; exact e2, hw32, y1.den hw⟩
  · obtain ⟨u, u1, u2, u3⟩ := h4 i hi (q.resolve_right e)
    have ei := at' hi
    exact ⟨u, (e3 _ (by omega) fun q => by have := congrArg BitVec.toNat q; omega).trans u1, u2, y1.den u3⟩

/-- **The array is full.** -/
theorem Kx.Fil.ts {x : Kx V G g0 s} {p : W} {n : Nat} {S : Nat → Prop} {f : Nat → Expr} (h : x.Fil p n S f) {l : List Expr} (hl : l.length ≤ n) (hS : ∀ j, j < l.length → S j) (hf : ∀ j (h : j < l.length), l[j] = f j) : x.Ts p l := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have hc : ∀ j : Fin l.length, ∃ w, ld32 C s.mem (ad4 p j) = some w ∧ x.D w (l[j.1]) := fun j => by
    obtain ⟨w, w1, -, w3⟩ := h4 j.1 (Nat.lt_of_lt_of_le j.2 hl) (hS _ j.2)
    exact ⟨w, w1, by rw [hf _ j.2]; exact w3⟩
  have e : (List.ofFn fun j => Classical.choose (hc j)).length = l.length := List.length_ofFn
  refine ⟨List.ofFn fun j => Classical.choose (hc j), fun j hj => ⟨?_, ?_⟩, e, fun j hj hj' => ?_⟩
  · rw [e]; exact ⟨h1, h2, by omega⟩
  · rw [List.getElem_ofFn]; exact (Classical.choose_spec (hc ⟨j, by omega⟩)).1
  · rw [List.getElem_ofFn]; exact (Classical.choose_spec (hc ⟨j, hj'⟩)).2

/-- Where an array lies, from the room for it. -/
theorem Kx.Le.buf {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (h : x.Le k Z y) {p : W} {n : Nat} (hb : x.Buf p n) : y.Buf p n := ⟨hb.1, hb.2.1, Nat.le_trans hb.2.2 h.top⟩

/-- **`xo_args`**: the arguments, in order. -/
theorem Kx.args (x : Kx V G g0 s) {N p : W} {t : Expr} (h : x.D N t) (hp : x.Buf p t.getAppArgs.length) {k : Nat} (hk : k ≤ p.toNat / 8 * 8) :
    wp (Nm.l_xo_args C N p) (fun w s' => w = nw t.getAppArgs.length ∧ ∃ y : Kx V G g0 s', x.Le k NoW y ∧ y.top = x.top ∧ y.Ts p t.getAppArgs) X s := by
  have hN := (x.args_lt _ h).1
  have hN' := (x.args_lt _ h).2
  dsimp only [Nm.l_xo_args, Nm.s_xo_args]
  refine wp_retS (x.callR (x.dec.nargs h) fun w s1 x1 h1 h1t _ hw => ?_)
  subst hw
  refine wp_popS (wp_seqS ?_)
  generalize hL : t.getAppArgs = L at *
  refine wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (i : Nat) (N' : W) (T : Expr), vs = [nw i, nw L.length, N', p] ∧ x.Le k NoW y ∧ y.top = x.top ∧ y.D N' T ∧ (∃ r, L = T.getAppArgs ++ r) ∧ i = T.getAppArgs.length ∧ y.Fil p L.length (fun j => i ≤ j) (fun j => L.getD j (.sort .zero))) ?_
    ⟨x1, L.length, N, t, rfl, h1 _ _, h1t, (h1 k NoW).den h, ⟨[], by rw [hL, List.append_nil]⟩, by rw [hL], .start ((h1 k NoW).buf hp) fun j hj => by omega⟩
  rintro vs s2 ⟨y, i, N', T, rfl, y1, y2, y3, ⟨r, hr⟩, rfl, y4⟩
  have hlen : L.length = T.getAppArgs.length + r.length := by rw [hr, List.length_append]
  obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := y.vApp y3
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have z : T.getAppArgs.length = 0 := nwInj (b := 0) (by omega) (by decide) z
    refine wp_pure ⟨rfl, y, y1, y2, y4.ts (Nat.le_refl _) (fun j _ => by omega) fun j hj => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  · have z : T.getAppArgs.length ≠ 0 := fun e => z (by show nw _ = 0; rw [e]; rfl)
    obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y : Kx V G g0 s2.dec, x.Le k NoW y ∧ y.top = x.top ∧ y.D N' T ∧ y.Fil p L.length (fun j => T.getAppArgs.length ≤ j) (fun j => L.getD j (.sort .zero)) :=
      ⟨y.dec, y1.trans y.le_dec (Nat.le_refl _), y2, (y.le_dec (k := 0) (Z := NoW)).den y3, y4.keep (y.le_dec (k := 0) (Z := NoW)) fun _ _ => rfl⟩
    obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := y.vApp y3
    rcases hv with ⟨-, f, u, rfl, d1, d2, -⟩ | ⟨-, hv⟩
    · have e1 : (Expr.app f u).getAppArgs.length = f.getAppArgs.length + 1 := by rw [Expr.getAppArgs, List.length_append]; rfl
      have e2 : nw (Expr.app f u).getAppArgs.length - 1 = nw f.getAppArgs.length := by
        rw [e1]; show nw (_ + 1) - nw 1 = _
        rw [show nw (f.getAppArgs.length + 1) = nw f.getAppArgs.length + nw 1 from BitVec.ofNat_add .., BitVec.add_sub_cancel]
      have hj : f.getAppArgs.length < L.length := by omega
      have hu : L.getD f.getAppArgs.length (.sort .zero) = u := by
        rw [hr, Expr.getAppArgs, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      obtain ⟨m', m1, -, y', z1, z2, z3⟩ := y4.put hj (w := b) (by rw [hu]; exact d2) (Z := NoW)
      have z1 := z1.mono hk fun _ h => h
      refine wp_ev (a := b) l3 (wp_upd (m := m') ?_ ?_)
      · show ConPanqueque.Lift.st32 C s2.mem (p + (nw (Expr.app f u).getAppArgs.length - 1) <<< (2 : Nat)) b = _
        rw [e2]; exact m1
      · obtain ⟨tg', a', b', -, k2, -, hv'⟩ := y'.vApp (z1.den y3)
        rcases hv' with ⟨-, f', u', e3, d1', -, -⟩ | ⟨-, hv'⟩
        · injection e3 with e3 e4; subst e3 e4
          refine wp_ev (a := a') k2 (wp_pure ⟨y', f.getAppArgs.length, a', f, ?_, y1.trans z1 (Nat.le_refl _), z2.trans y2, d1', ⟨[u] ++ r, by rw [hr, Expr.getAppArgs, List.append_assoc]⟩, rfl, z3.1, fun j hj q => z3.2 j hj ?_⟩)
          · show [nw (Expr.app f u).getAppArgs.length - 1, _, _, _] = _
            rw [e2] <;> rfl
          · show _ ≤ j ∨ j = _
            omega
        · exact absurd rfl (hv' _ _)
    · exact absurd (by rw [(fn_not hv).2]; rfl) z

/-! ### A given number of binders -/

/-- **How a node opens under a binder** of the kind `tag`. -/
structure Bdr (tag : W) (str : Nat → Expr → Option (List Expr × Expr)) : Prop where
  nil : ∀ e, str 0 e = some ([], e)
  node : ∀ {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s : St σ} (x : Kx V G g0 s) {N : W} {t : Expr}, x.D N t → ∃ tg a b, ld8 C s.mem (N <<< (4 : Nat) + 12) = some tg ∧ ld32 C s.mem (N <<< (4 : Nat)) = some a ∧ ld32 C s.mem (N <<< (4 : Nat) + 4) = some b ∧
    ((tg = tag ∧ ∃ d y, x.D a d ∧ x.D b y ∧ ∀ k, str (k + 1) t = (str k y).map fun (bs, e) => (d :: bs, e)) ∨ (tg ≠ tag ∧ ∀ k, str (k + 1) t = none))

theorem bdrPi : Bdr.{w} (σ := σ) (C := C) (X := X) 6 Expr.stripPis := by
  refine ⟨fun _ => by rw [Expr.stripPis], fun x N t h => ?_⟩
  obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := x.vPi h
  refine ⟨tg, a, b, l1, l2, l3, hv.imp (fun ⟨e, d, y, e1, d1, d2, _⟩ => ⟨e, d, y, d1, d2, fun k => by rw [e1, Expr.stripPis]⟩) fun ⟨e, hn⟩ => ⟨e, fun k => ?_⟩⟩
  cases t with
  | forallE d y => exact absurd rfl (hn _ _)
  | _ => rfl

theorem bdrLam : Bdr.{w} (σ := σ) (C := C) (X := X) 5 Expr.stripLams := by
  refine ⟨fun _ => by rw [Expr.stripLams], fun x N t h => ?_⟩
  obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := x.vLam h
  refine ⟨tg, a, b, l1, l2, l3, hv.imp (fun ⟨e, d, y, e1, d1, d2, _⟩ => ⟨e, d, y, d1, d2, fun k => by rw [e1, Expr.stripLams]⟩) fun ⟨e, hn⟩ => ⟨e, fun k => ?_⟩⟩
  cases t with
  | lam d y => exact absurd rfl (hn _ _)
  | _ => rfl

/-- Nodes are not zero. -/
theorem Kx.ne0 (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) : N ≠ 0 := by
  obtain ⟨tg, a, b, c0, r, htg, v⟩ := Den.view h
  intro e; have := r.lo; rw [e] at this; exact absurd this (by decide)

/-- **`xo_strip`**: `n` binders of one kind, their domains into the array `p` (none if `p` is 0). -/
theorem Kx.strip (x : Kx V G g0 s) {tag : W} {str : Nat → Expr → Option (List Expr × Expr)} (hs : Bdr.{w} (σ := σ) (C := C) (X := X) tag str) {n : Nat} (hn : n < 2 ^ 32) {N p : W} {t : Expr} (h : x.D N t) (hp : p = 0 ∨ x.Buf p n) {k : Nat} (hk : p = 0 ∨ k ≤ p.toNat / 8 * 8) :
    wp (Nm.l_xo_strip C tag (nw n) N p) (fun w s' => ∃ y : Kx V G g0 s', x.Le k NoW y ∧ y.top = x.top ∧ ((w = 0 ∧ str n t = none) ∨ (w ≠ 0 ∧ ∃ ds b, str n t = some (ds, b) ∧ ds.length = n ∧ y.D w b ∧ (p ≠ 0 → y.Ts p ds)))) X s := by
  dsimp only [Nm.l_xo_strip, Nm.s_xo_strip]
  refine wp_retS (wp_seqS ?_)
  refine wp_while (fun vs s2 => ∃ (y : Kx V G g0 s2) (j : Nat) (N' : W) (T : Expr) (ds : List Expr), vs = [nw j, tag, nw n, N', p] ∧ x.Le k NoW y ∧ y.top = x.top ∧ y.D N' T ∧ j ≤ n ∧ ds.length = j ∧ str n t = (str (n - j) T).map (fun r => (ds ++ r.1, r.2)) ∧
      (p ≠ 0 → y.Fil p n (fun i => i < j) (fun i => ds.getD i (.sort .zero)))) ?_
    ⟨x, 0, N, t, [], rfl, .refl _, rfl, h, Nat.zero_le _, rfl, by rw [Nat.sub_zero]; cases str n t <;> rfl, fun q => .start (hp.resolve_left q) fun j _ => Nat.not_lt_zero j⟩
  rintro vs s2 ⟨y, j, N', T, ds, rfl, y1, y2, y3, hj, hl, he, y4⟩
  obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := hs.node y y3
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ j < n := fun h => if1.1 z ((nw_ltI (by omega) (by omega)).2 h)
    obtain rfl : j = n := by omega
    refine wp_pure ⟨y, y1, y2, .inr ⟨y.ne0 y3, ds, T, by rw [he, Nat.sub_self, hs.nil]; show some (ds ++ [], T) = _; rw [List.append_nil], hl, y3, fun q => (y4 q).ts (Nat.le_of_eq hl) (fun i hi => by rwa [hl] at hi) fun i hi => ?_⟩⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · have hlt : j < n := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y : Kx V G g0 s2.dec, x.Le k NoW y ∧ y.top = x.top ∧ y.D N' T ∧ (p ≠ 0 → y.Fil p n (fun i => i < j) (fun i => ds.getD i (.sort .zero))) :=
      ⟨y.dec, y1.trans y.le_dec (Nat.le_refl _), y2, (y.le_dec (k := 0) (Z := NoW)).den y3, fun q => (y4 q).keep (y.le_dec (k := 0) (Z := NoW)) fun _ _ => rfl⟩
    obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := hs.node y y3
    refine wp_ev (a := tg) l1 (wp_ite (fun e => wp_pure ⟨y, y1, y2, .inl ⟨rfl, ?_⟩⟩) fun e => ?_)
    · rcases hv with ⟨q, -⟩ | ⟨-, hv⟩
      · exact absurd q e
      · rw [he, show n - j = (n - j - 1) + 1 by omega, hv]; rfl
    · rcases hv with ⟨-, d, T', d1, d2, hv⟩ | ⟨q, -⟩
      · have he' : str n t = (str (n - (j + 1)) T').map (fun r => ((ds ++ [d]) ++ r.1, r.2)) := by
          rw [he, show n - j = (n - (j + 1)) + 1 by omega, hv]
          cases str (n - (j + 1)) T' with
          | none => rfl
          | some r => show some (ds ++ (d :: r.1), r.2) = some ((ds ++ [d]) ++ r.1, r.2); rw [List.append_assoc]; rfl
        have hl' : (ds ++ [d]).length = j + 1 := by rw [List.length_append, hl]; rfl
        have gd : ∀ i, i < j → (ds ++ [d]).getD i (.sort .zero) = ds.getD i (.sort .zero) := fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        have gj : (ds ++ [d]).getD j (.sort .zero) = d := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl
        have ej : nw j + 1 = nw (j + 1) := (BitVec.ofNat_add ..).symm
        refine wp_seqS (wp_ite (fun q => wp_pure ?_) fun q => wp_ev (a := a) l2 ?_)
        · refine wp_ev (a := b) l3 (wp_pure ⟨y, j + 1, b, T', ds ++ [d], ?_, y1, y2, d2, hlt, hl', he', fun q' => absurd q q'⟩)
          show [nw j + 1, _, _, _, _] = _
          rw [ej] <;> rfl
        · have hf : y.Fil p n (fun i => i < j) (fun i => (ds ++ [d]).getD i (.sort .zero)) := ⟨(y4 q).1, fun i hi hij => by
            obtain ⟨w, w1, w2, w3⟩ := (y4 q).2 i hi hij
            exact ⟨w, w1, w2, by show y.D w ((ds ++ [d]).getD i _); rw [gd i hij]; exact w3⟩⟩
          obtain ⟨m', m1, -, y', z1, z2, z3⟩ := hf.put hlt (w := a) (by show y.D a ((ds ++ [d]).getD j _); rw [gj]; exact d1) (Z := NoW)
          have z1 := z1.mono (hk.resolve_left q) fun _ h => h
          refine wp_upd (m := m') m1 (wp_pure ?_)
          obtain ⟨tg', a', b', -, -, k3, hv'⟩ := hs.node y' (z1.den y3)
          rcases hv' with ⟨-, d', T'', -, d2', hv'⟩ | ⟨-, hv'⟩
          · have h1 := hv 0
            rw [hv' 0, hs.nil, hs.nil] at h1
            have h1 := Option.some.inj h1
            obtain rfl : T'' = T' := congrArg Prod.snd h1
            refine wp_ev (a := b') k3 (wp_pure ⟨y', j + 1, b', T'', ds ++ [d], ?_, y1.trans z1 (Nat.le_refl _), z2.trans y2, d2', hlt, hl', he', fun _ => ⟨z3.1, fun i hi q => z3.2 i hi ?_⟩⟩)
            · show [nw j + 1, _, _, _, _] = _
              rw [ej] <;> rfl
            · show i < j ∨ i = j; omega
          · have h1 := hv 0; have h2 := hv' 0
            rw [h1, hs.nil] at h2; exact nomatch h2
      · exact absurd q e

/-- **`ix_arg`**: one argument. -/
theorem Kx.arg (x : Kx V G g0 s) {N : W} {t : Expr} (h : x.D N t) {i : Nat} (hi : i < t.getAppArgs.length) : wp (Nm.l_ix_arg C N (nw t.getAppArgs.length) (nw i)) (x.Rd fun w => x.D w t.getAppArgs[i]) X s := by
  have hN := (x.args_lt _ h).1
  have hN' := (x.args_lt _ h).2
  dsimp only [Nm.l_ix_arg, Nm.s_ix_arg]
  refine wp_retS (wp_seqS ?_)
  generalize hL : t.getAppArgs = L at *
  have e0 : nw L.length - 1 = nw (L.length - 1) := nw_subI (i := L.length) (j := 1) (by omega) (by omega)
  rw [e0]
  refine wp_while (fun vs s1 => (s1.mem = s.mem ∧ s1.ffi = s.ffi) ∧ ∃ j N' T r, vs = [nw j, N', nw L.length, nw i] ∧ x.D N' T ∧ L = T.getAppArgs ++ r ∧ T.getAppArgs.length = j + 1 ∧ i ≤ j) ?_ ⟨⟨rfl, rfl⟩, L.length - 1, N, t, [], rfl, h, by rw [hL, List.append_nil], by rw [hL]; omega, by omega⟩
  rintro vs s1 ⟨h1, j, N', T, r, rfl, hT, hr, hj, hij⟩
  have hlen : L.length = T.getAppArgs.length + r.length := by rw [hr, List.length_append]
  obtain ⟨tg, a, b, l1, l2, l3, hv⟩ := x.vApp hT
  rcases hv with ⟨-, f, u, rfl, d1, d2, -⟩ | ⟨-, hv⟩
  rotate_left
  · rw [(fn_not hv).2] at hj; exact absurd hj (by simp)
  have hj' : f.getAppArgs.length = j := by rw [Expr.getAppArgs, List.length_append] at hj; exact Nat.succ.inj hj
  refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
  · have hge : ¬ i < j := fun h => if1.1 z ((nw_ltI (by omega) (by omega)).2 h)
    obtain rfl : i = j := by omega
    refine wp_ev (a := b) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact l3) (wp_pure ⟨?_, h1⟩)
    have : L[i] = u := by
      have q : L[i]? = some u := by rw [hr, Expr.getAppArgs, List.append_assoc, List.getElem?_append_right (by omega), hj', Nat.sub_self]; rfl
      rw [List.getElem?_eq_getElem hi] at q; exact Option.some.inj q
    rw [this]; exact d2
  · have hlt : i < j := Classical.byContradiction fun h => z (if1.2 fun h' => h ((nw_ltI (by omega) (by omega)).1 h'))
    refine wp_ev (a := a) (by show ld32 C s1.mem _ = _; rw [h1.1]; exact l2) (wp_pure ⟨h1, j - 1, a, f, [u] ++ r, ?_, d1, by rw [hr, Expr.getAppArgs, List.append_assoc], by omega, by omega⟩)
    show [nw j - 1, _, _, _] = _
    rw [show nw j - 1 = nw (j - 1) from nw_subI (i := j) (j := 1) (by omega) (by omega)] <;> rfl
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.fn
#print axioms ConPanqueque.Lift.Front.Kx.args
#print axioms ConPanqueque.Lift.Front.Kx.strip
#print axioms ConPanqueque.Lift.Front.Kx.arg
