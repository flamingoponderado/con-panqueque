import ConPanqueque.Lift.Trial.NodePar
import ConPanqueque.Lift.Trial.PinEq

/-!
# Trial: a term against a pinned term at other names of level parameters

**`pq_lv_wp`**, **`pq_tm_wp`**: a nonzero answer of `pq_lv` / `pq_tm` says that the level / the term is the pinned one with the record's level parameters for the pin's.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {B : Nat}

theorem Fd_pq_lv (h : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [112, 113, 95, 108, 118]) [a, b, c, d, e] = Nm.l_pq_lv C a b c d e := by unfold Fd; rw [Nm.F_pq_lv h]; rfl
theorem Fd_pq_tm (h : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [112, 113, 95, 116, 109]) [a, b, c, d, e] = Nm.l_pq_tm C a b c d e := by unfold Fd; rw [Nm.F_pq_tm h]; rfl

/-- The level `L` at the record's parameters `xs` for the pin's `ys`. -/
abbrev atL (A : Atoms) (ys xs : List Nat) (L : Level) : Level := L.subst (ys.map A.name) ((xs.map A.name).map Level.param)

theorem go_drop {ks : List Name} {us : List Level} {n : Name} {i : Nat} (h1 : i < ks.length) (h2 : i < us.length) :
    Level.subst.go (ks.drop i) (us.drop i) n = if ks[i] = n then us[i] else Level.subst.go (ks.drop (i + 1)) (us.drop (i + 1)) n := by
  rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2]; rfl

/-- The two lists of names, as `pq_lv` reads them. -/
structure PqL (C : Ctx) (m : W → W) (A : Atoms) (lpp q : W) (xs ys : List Nat) : Prop where
  rep : Reps C m A
  x : IdA C m lpp (xs.map nw)
  y : IdA C m q (ys.map nw)
  len : ys.length = xs.length
  xb : ∀ i ∈ xs, i < 2 ^ 28
  yb : ∀ i ∈ ys, i < 2 ^ 28

set_option maxRecDepth 8000 in
/-- **`pq_lv`.** -/
theorem pq_lv_wp (hctx : CtxOK C Nm.prog Nm.exns) {lpp q : W} {xs ys : List Nat} : ∀ (m l : Nat) (s : St σ), PqL C s.mem A lpp q xs ys → l < A.nl → m < A.nl →
    wp (Nm.l_pq_lv C (nw l) (nw m) lpp q (nw xs.length)) (PureP s fun r => r ≠ 0 → A.lvl l = atL A ys xs (A.lvl m)) X s := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro l s h hl hm
  have hc := h.rep.lv.cap
  have hok := h.rep.lv.ok
  have lx : 4 * xs.length < 2 ^ 64 := by have := h.x.1; rw [List.length_map] at this; omega
  have nz : ∀ j, j < A.nl → j ≠ 0 → A.lvl j ≠ .zero := fun j hj h0 e => h0 (hok.inj j 0 hj h.rep.lv.pos (e.trans h.rep.lv.zero.symm))
  have pz : wp (PM.pure (0 : W)) (PureP s fun r => r ≠ 0 → A.lvl l = atL A ys xs (A.lvl m)) X s := wp_pure ⟨rfl, rfl, fun c => absurd rfl c⟩
  dsimp only [Nm.l_pq_lv, Nm.s_pq_lv]
  refine wp_ite (fun e => wp_pure ⟨rfl, rfl, fun c => ?_⟩) fun m0 => wp_ite (fun _ => pz) fun l0 => ?_
  · obtain rfl : m = 0 := nw_inj (by omega) (by decide) e
    have l0 : nw l = 0 := Classical.byContradiction fun x => c (ite_eq_right x)
    obtain rfl : l = 0 := nw_inj (by omega) (by decide) l0
    rw [h.rep.lv.zero]; rfl
  have m0' : m ≠ 0 := fun e => m0 (by rw [e]; rfl)
  have l0' : l ≠ 0 := fun e => l0 (by rw [e]; rfl)
  obtain ⟨t, x, y, b1, b2, b3, hd⟩ := h.rep.lv.row hm (nz m hm m0')
  obtain ⟨t', x', y', c1, c2, c3, hd'⟩ := h.rep.lv.row hl (nz l hl l0')
  have t4 : t ≤ 4 := by rcases hd with c | c | c | c <;> omega
  have t4' : t' ≤ 4 := by rcases hd' with c | c | c | c <;> omega
  refine wp_ev (a := nw t) (by exact b1) (wp_ev (a := nw t') (by exact c1) (wp_ite (fun _ => pz) fun e => ?_))
  obtain rfl : t' = t := nw_inj (by omega) (by omega) (Classical.byContradiction e)
  clear e
  have x28 : x < 2 ^ 28 := by rcases hd with c | c | c | c <;> omega
  have x28' : x' < 2 ^ 28 := by rcases hd' with c | c | c | c <;> omega
  refine wp_retS (wp_seqI (fun vs s' => t' ≠ 4 ∧ s' = s ∧ vs = [nw t', nw l, nw m, lpp, q, nw xs.length]) (wp_ite (fun e => ?_) fun e => wp_pure ⟨fun c => e (by rw [c]; rfl), rfl, rfl⟩) ?_)
  · -- a parameter
    obtain rfl : t' = 4 := nw_inj (by omega) (by decide) e
    have p1 : A.lvl m = .param (A.name x) := by rcases hd with c | c | c | c; exact absurd c.1 (by decide); exact absurd c.1 (by decide); exact absurd c.1 (by decide); exact c.2.2.2
    have p2 : A.lvl l = .param (A.name x') := by rcases hd' with c | c | c | c; exact absurd c.1 (by decide); exact absurd c.1 (by decide); exact absurd c.1 (by decide); exact c.2.2.2
    refine wp_popS (wp_seqS (wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ i, i ≤ xs.length ∧ vs = [nw i, nw 4, nw l, nw m, lpp, q, nw xs.length] ∧
      atL A ys xs (A.lvl m) = Level.subst.go ((ys.map A.name).drop i) (((xs.map A.name).map Level.param).drop i) (A.name x)) ?_ ⟨rfl, rfl, 0, Nat.zero_le _, rfl, by rw [p1]; rfl⟩))
    rintro vs s1 ⟨m1, f1, i, hi, rfl, hg⟩
    have hlt : nw i < nw xs.length ↔ i < xs.length := by rw [BitVec.lt_def, nw64' (by omega), nw64' (by omega)]
    refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
    · have hi' : ¬ i < xs.length := fun c => by
        have z : (if nw i < nw xs.length then (1 : W) else 0) = 0 := z
        rw [ite_eq_left (hlt.2 c)] at z; exact absurd z (by decide)
      refine wp_ev (a := nw x') (by show ld32 C s1.mem _ = _; rw [m1]; exact c2) (wp_ev (a := nw x) (by show ld32 C s1.mem _ = _; rw [m1]; exact b2) (wp_pure ⟨m1, f1, fun c => ?_⟩))
      have e : nw x' = nw x := Classical.byContradiction fun e => c (ite_eq_right e)
      obtain rfl := nw_inj (by omega) (by omega) e
      have hy := h.len
      rw [hg, p2, List.drop_eq_nil_of_le (by rw [List.length_map]; omega), List.drop_eq_nil_of_le (by rw [List.length_map, List.length_map]; omega)]; rfl
    have hi' : i < xs.length := Classical.byContradiction fun c => z (by show (if nw i < nw xs.length then (1 : W) else 0) = 0; exact ite_eq_right fun d => c (hlt.1 d))
    have hy' : i < ys.length := by have := h.len; omega
    have r1 : ld32 C s1.mem (q + nw i <<< (2 : Nat)) = some (nw ys[i]) := by rw [m1]; have := h.y.2 i (by rw [List.length_map]; exact hy'); rw [List.getElem_map] at this; exact this
    have r2 : ld32 C s1.mem (lpp + nw i <<< (2 : Nat)) = some (nw xs[i]) := by rw [m1]; have := h.x.2 i (by rw [List.length_map]; exact hi'); rw [List.getElem_map] at this; exact this
    have b := h.yb _ (List.getElem_mem hy')
    have b' := h.xb _ (List.getElem_mem hi')
    have g := go_drop (ks := ys.map A.name) (us := (xs.map A.name).map Level.param) (n := A.name x) (i := i) (by rw [List.length_map]; exact hy') (by rw [List.length_map, List.length_map]; exact hi')
    rw [List.getElem_map, List.getElem_map, List.getElem_map] at g
    refine wp_ev (a := nw ys[i]) r1 (wp_ev (a := nw x) (by show ld32 C s1.mem _ = _; rw [m1]; exact b2) (wp_ite (fun e => ?_) fun e => wp_pure ⟨m1, f1, i + 1, hi', by show _ :: _ = _; rw [show nw (i + 1) = nw i + 1 by unfold nw; bv_omega]; rfl, ?_⟩))
    · refine wp_ev (a := nw x') (by show ld32 C s1.mem _ = _; rw [m1]; exact c2) (wp_ev (a := nw xs[i]) r2 (wp_pure ⟨m1, f1, fun c => ?_⟩))
      have e1 : nw x' = nw xs[i] := Classical.byContradiction fun e => c (ite_eq_right e)
      have e2 := nw_inj (by omega) (by omega) e
      rw [hg, g, ite_eq_left (by rw [e2]), p2, nw_inj (by omega) (by omega) e1]
    · rw [hg, g, ite_eq_right fun c => e (by rw [h.rep.lv.name _ _ c])]
  rintro vs s1 ⟨t0, rfl, rfl⟩
  have xm : x < m := by rcases hd with c | c | c | c <;> omega
  have xl : x' < l := by rcases hd' with c | c | c | c <;> omega
  refine wp_ev (a := nw x') (by exact c2) (wp_ev (a := nw x) (by exact b2) ?_)
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
  rw [Fd_pq_lv hctx]
  refine wp_call ((ih x xm x' s1.dec h (by omega) (by omega)).imp (fun w s2 ⟨m2, f2, hw⟩ => ?_) fun _ _ _ x => wp_throw x)
  refine wp_ite (fun _ => wp_pure ⟨m2, f2, fun c => absurd rfl c⟩) fun w0 => wp_ite (fun e => wp_pure ⟨m2, f2, fun _ => ?_⟩) fun e => ?_
  · obtain rfl : t' = 1 := nw_inj (by omega) (by decide) e
    have p1 : A.lvl m = .succ (A.lvl x) := by rcases hd with c | c | c | c; exact c.2.2.2; exact absurd c.1 (by decide); exact absurd c.1 (by decide); exact absurd c.1 (by decide)
    have p2 : A.lvl l = .succ (A.lvl x') := by rcases hd' with c | c | c | c; exact c.2.2.2; exact absurd c.1 (by decide); exact absurd c.1 (by decide); exact absurd c.1 (by decide)
    rw [p1, p2, hw w0]; rfl
  have t1 : t' ≠ 1 := fun c => e (by rw [c]; rfl)
  have ym : y < m := by rcases hd with c | c | c | c <;> omega
  have yl : y' < l := by rcases hd' with c | c | c | c <;> omega
  refine wp_ev (a := nw y') (by show ld32 C s2.mem _ = _; rw [m2]; exact c3) (wp_ev (a := nw y) (by show ld32 C s2.mem _ = _; rw [m2]; exact b3) (wp_popS ?_))
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
  rw [Fd_pq_lv hctx]
  refine wp_call ((ih y ym y' s2.dec (by show PqL C s2.mem A lpp q xs ys; rw [m2]; exact h) (by omega) (by omega)).imp (fun w' s3 ⟨m3, f3, hw'⟩ => wp_pure ⟨m3.trans m2, f3.trans f2, fun c => ?_⟩) fun _ _ _ x => wp_throw x)
  rcases hd with c1 | c1 | c1 | c1 <;> rcases hd' with d1 | d1 | d1 | d1 <;> first | omega | skip
  · rw [c1.2.2.2, d1.2.2.2, hw w0, hw' c]; rfl
  · rw [c1.2.2.2, d1.2.2.2, hw w0, hw' c]; rfl

/-- **The levels of a constant in a term** are a list of levels, not one of names. -/
theorem const_ls {m : W → W} {r : Nat → LsK} {P : Nat} (hP : ParC C m A B) (hl : Lists C m A r P) {N : W} {c : Name} {ls : Nat} (hd : Den C m A B N (.const c (A.lvls ls))) (h : ls < A.nls) :
    (∀ x ∈ (r ls).l, x < A.nl) ∧ A.lvls ls = (r ls).l.map A.lvl := by
  rcases hl.den ls h with c | ⟨-, p, hp, hne, hV⟩
  · exact c.2
  exfalso
  obtain ⟨v, -, -, h1, h2⟩ := hP N _ hd
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero fun q => hne (List.length_eq_zero_iff.mp q)
  have key : ∀ L : List Name, (Expr.const c (A.lvls ls)).allLevelParamsDefined L = true → p ∈ L := fun L q => by
    rw [hV, hn] at q
    simp only [Expr.allLevelParamsDefined, List.replicate_succ, List.all_cons, Level.allParamsDefined, Bool.and_eq_true, List.contains_iff_mem] at q
    exact q.1
  by_cases v0 : v = 0
  · exact absurd (key _ (h1 v0)) List.not_mem_nil
  · obtain ⟨o, n, L, -, -, -, -, -, q⟩ := h2 v0
    obtain ⟨w, -, e⟩ := List.mem_map.1 (key _ q)
    exact hp _ e

theorem lea_add {o k : Nat} (_hk : o + k < 2 ^ 28) : 92341796864 + (nw o + nw k) <<< (2 : Nat) = LEA (o + k) := by
  rw [show nw o + nw k = nw (o + k) by unfold nw; bv_omega]; rfl

/-- The term `t` at the record's parameters for the pin's. -/
abbrev atE (A : Atoms) (ys xs : List Nat) (t : Expr) : Expr := t.instantiateLevelParams (ys.map A.name) ((xs.map A.name).map Level.param)

/-- A node with two children: how it is built, and that another of the same tag is built so too. -/
theorem View.two {D : W → Expr → Prop} {N a b c : W} {k : Nat} {u : Expr} (h : View A D N a b c k u) (h4 : 4 ≤ k) (h6 : k ≤ 6) (ks : List Name) (us : List Level) :
    ∃ (mk : Expr → Expr → Expr) (F G : Expr), u = mk F G ∧ D a F ∧ D b G ∧ a.toNat < N.toNat ∧ b.toNat < N.toNat ∧
      (∀ p q, (mk p q).instantiateLevelParams ks us = mk (p.instantiateLevelParams ks us) (q.instantiateLevelParams ks us)) ∧
      ∀ {M a' b' c' : W} {t : Expr}, View A D M a' b' c' k t → ∃ F' G', t = mk F' G' ∧ D a' F' ∧ D b' G' := by
  cases h with
  | app a1 a2 a3 a4 => exact ⟨.app, _, _, rfl, a3, a4, a1, a2, fun _ _ => rfl, fun h => by cases h with | app b1 b2 b3 b4 => exact ⟨_, _, rfl, b3, b4⟩ | lit b1 b2 b3 b4 => omega⟩
  | lam a1 a2 a3 a4 => exact ⟨.lam, _, _, rfl, a3, a4, a1, a2, fun _ _ => rfl, fun h => by cases h with | lam b1 b2 b3 b4 => exact ⟨_, _, rfl, b3, b4⟩ | lit b1 b2 b3 b4 => omega⟩
  | pi a1 a2 a3 a4 => exact ⟨.forallE, _, _, rfl, a3, a4, a1, a2, fun _ _ => rfl, fun h => by cases h with | pi b1 b2 b3 b4 => exact ⟨_, _, rfl, b3, b4⟩ | lit b1 b2 b3 b4 => omega⟩
  | bvar => omega
  | sort => omega
  | const => omega
  | letE => omega
  | lit => omega
  | proj => omega
  | fvar => omega

set_option maxRecDepth 8000 in
/-- **`pq_tm`.** -/
theorem pq_tm_wp (hctx : CtxOK C Nm.prog Nm.exns) {lpp q : W} {xs ys : List Nat} {m0 : W → W} (h : PqL C m0 A lpp q xs ys) (hP : ParC C m0 A B) :
    ∀ (n : Nat) (N : W) (u : Expr), N.toNat ≤ n → Den C m0 A B N u → ∀ (M : W) (t : Expr) (s : St σ), s.mem = m0 → Den C m0 A B M t →
      wp (Nm.l_pq_tm C M N lpp q (nw xs.length)) (PureP s fun r => r ≠ 0 → t = atE A ys xs u) X s := by
  have lvw : ∀ (l k : Nat) (s : St σ), s.mem = m0 → l < A.nl → k < A.nl → wp (Nm.l_pq_lv C (nw l) (nw k) lpp q (nw xs.length)) (PureP s fun r => r ≠ 0 → A.lvl l = atL A ys xs (A.lvl k)) X s :=
    fun l k s e h1 h2 => pq_lv_wp hctx k l s (by rw [e]; exact h) h1 h2
  obtain ⟨rl, P, hP28, hls, L, -⟩ := h.rep.ls
  have hnl := h.rep.lv.cap
  intro n
  induction n with
  | zero => intro N u hn hu; exfalso; obtain ⟨_, _, _, _, r, -, -⟩ := hu.view; have := r.lo; omega
  | succ n ih =>
  intro N u hn hu M t s e hM
  have pz : ∀ s' : St σ, s'.mem = m0 → s'.ffi = s.ffi → wp (PM.pure (0 : W)) (PureP s fun r => r ≠ 0 → t = atE A ys xs u) X s' := fun s' e1 e2 => wp_pure ⟨by rw [e1, e], e2, fun c => absurd rfl c⟩
  obtain ⟨k, a, b, c, r, hk, V⟩ := hu.view
  obtain ⟨k', a', b', c', r', hk', V'⟩ := hM.view
  dsimp only [Nm.l_pq_tm, Nm.s_pq_tm]
  refine wp_ev (a := nw k) (by rw [e]; exact r.tg) (wp_ev (a := nw k') (by rw [e]; exact r'.tg) (wp_ite (fun _ => pz s e rfl) fun q0 => ?_))
  obtain rfl : k' = k := nw_inj (by omega) (by omega) (Classical.byContradiction q0)
  clear q0
  refine wp_ite (fun q1 => ?_) fun q1 => wp_ite (fun q2 => ?_) fun q2 => ?_
  · obtain rfl : k' = 1 := nw_inj (by omega) (by decide) q1
    refine wp_ev (a := a') (by rw [e]; exact r'.a) (wp_ev (a := a) (by rw [e]; exact r.a) (wp_pure ⟨rfl, rfl, fun c => ?_⟩))
    have e1 : a' = a := Classical.byContradiction fun x => c (ite_eq_right x)
    cases V with
    | lit => omega
    | bvar i1 i2 =>
    cases V' with
    | lit => omega
    | bvar j1 j2 =>
    rw [nw_inj j2 i2 (j1.symm.trans (e1.trans i1))]; rfl
  · obtain rfl : k' = 2 := nw_inj (by omega) (by decide) q2
    refine wp_ev (a := a') (by rw [e]; exact r'.a) (wp_ev (a := a) (by rw [e]; exact r.a) (wp_retS ?_))
    show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
    rw [Fd_pq_lv hctx]
    cases V with
    | lit => omega
    | sort i1 i2 i3 =>
    cases V' with
    | lit => omega
    | sort j1 j2 j3 =>
    rw [i1, j1]
    exact wp_call ((lvw _ _ s.dec e j3 i3).imp (fun w s1 ⟨x1, x2, x3⟩ => wp_pure ⟨x1, x2, fun c => by rw [x3 c]; rfl⟩) fun _ _ _ x => wp_throw x)
  refine wp_retS (wp_seqI (fun vs s' => k' ≠ 3 ∧ s' = s ∧ vs = [nw k', M, N, lpp, q, nw xs.length]) (wp_ite (fun q3 => ?_) fun q3 => wp_pure ⟨fun c => q3 (by rw [c]; rfl), rfl, rfl⟩) ?_)
  · obtain rfl : k' = 3 := nw_inj (by omega) (by decide) q3
    cases V with
    | lit => omega
    | @const kn ls i1 i2 i3 i4 i5 =>
    cases V' with
    | lit => omega
    | @const kn' ls' j1 j2 j3 j4 j5 =>
    subst i1 i2 j1 j2
    have R := L.rows ls i5
    have R' := L.rows ls' j5
    obtain ⟨d1, d2⟩ := const_ls hP L hu i5
    obtain ⟨d1', d2'⟩ := const_ls hP L hM j5
    have rm := L.room ls i5
    have rm' := L.room ls' j5
    refine wp_ev (a := nw kn') (by rw [e]; exact r'.a) (wp_ev (a := nw kn) (by rw [e]; exact r.a) (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun c => absurd rfl c⟩) fun g1 => ?_))
    obtain rfl : kn' = kn := nw_inj (by omega) (by omega) (Classical.byContradiction g1)
    refine wp_ev (a := nw ls') (by rw [e]; exact r'.b) (wp_ev (a := nw ls) (by rw [e]; exact r.b) (wp_ite (fun g2 => wp_pure ⟨rfl, rfl, fun c => ?_⟩) fun g2 => wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun c => absurd rfl c⟩) fun g3 => ?_))
    · have g3 : nw ls' = 0 := Classical.byContradiction fun x => c (ite_eq_right x)
      obtain rfl : ls = 0 := nw_inj (by omega) (by decide) g2
      obtain rfl : ls' = 0 := nw_inj (by omega) (by decide) g3
      rw [d2, L.r0.2]; rfl
    refine wp_ev (a := nw (rl ls).l.length) (by rw [e]; exact R.w4) (wp_ev (a := nw (rl ls').l.length) (by rw [e]; exact R'.w4) (wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun c => absurd rfl c⟩) fun g4 => wp_popS ?_))
    have hlen : (rl ls').l.length = (rl ls).l.length := nw_inj (by omega) (by omega) (Classical.byContradiction g4)
    refine wp_seqS (wp_while (fun vs s' => s'.mem = m0 ∧ s'.ffi = s.ffi ∧ ∃ i, i ≤ (rl ls).l.length ∧ vs = [nw i, nw (rl ls).l.length, nw ls, nw ls', nw 3, M, N, lpp, q, nw xs.length] ∧
      ∀ j (h1 : j < (rl ls').l.length) (h2 : j < (rl ls).l.length), j < i → A.lvl (rl ls').l[j] = atL A ys xs (A.lvl (rl ls).l[j])) ?_ ⟨e, rfl, 0, Nat.zero_le _, rfl, fun j _ _ h => absurd h (Nat.not_lt_zero j)⟩)
    rintro vs s1 ⟨m1, f1, i, hi, rfl, hg⟩
    have hlt : nw i < nw (rl ls).l.length ↔ i < (rl ls).l.length := by rw [BitVec.lt_def, nw64' (by omega), nw64' (by omega)]
    refine ⟨_, rfl, fun z => ?_, fun z => ?_⟩
    · have hi' : ¬ i < (rl ls).l.length := fun c => by
        have z : (if nw i < nw (rl ls).l.length then (1 : W) else 0) = 0 := z
        rw [ite_eq_left (hlt.2 c)] at z; exact absurd z (by decide)
      refine wp_pure ⟨m1.trans e.symm, f1, fun _ => ?_⟩
      have : A.lvls ls' = (A.lvls ls).map (atL A ys xs) := by
        rw [d2, d2', List.map_map]
        refine List.ext_getElem (by rw [List.length_map, List.length_map]; exact hlen) fun j h1 h2 => ?_
        rw [List.length_map] at h1 h2
        rw [List.getElem_map, List.getElem_map]; exact hg j h1 h2 (by omega)
      rw [this]; rfl
    have hi' : i < (rl ls).l.length := Classical.byContradiction fun c => z (by show (if nw i < nw (rl ls).l.length then (1 : W) else 0) = 0; exact ite_eq_right fun d => c (hlt.1 d))
    have hi2 : i < (rl ls').l.length := by omega
    obtain ⟨E, -⟩ := R.el i _ (List.getElem?_eq_getElem hi')
    obtain ⟨E', -⟩ := R'.el i _ (List.getElem?_eq_getElem hi2)
    refine wp_ev (a := nw (rl ls').off) (by show ld32 C s1.mem _ = _; rw [m1]; exact R'.w0) (wp_ev (a := nw (rl ls').l[i]) (by show ld32 C s1.mem (92341796864 + (nw _ + nw i) <<< (2 : Nat)) = _; rw [m1, lea_add (by omega)]; exact E')
      (wp_ev (a := nw (rl ls).off) (by show ld32 C s1.mem _ = _; rw [m1]; exact R.w0) (wp_ev (a := nw (rl ls).l[i]) (by show ld32 C s1.mem (92341796864 + (nw _ + nw i) <<< (2 : Nat)) = _; rw [m1, lea_add (by omega)]; exact E) ?_)))
    show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
    rw [Fd_pq_lv hctx]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine wp_call ((lvw _ _ s1.dec.dec m1 (d1' _ (List.getElem_mem hi2)) (d1 _ (List.getElem_mem hi'))).imp (fun w s2 ⟨x1, x2, x3⟩ => ?_) fun _ _ _ x => wp_throw x)
    have m2 : s2.mem = m0 := x1.trans m1
    have f2 : s2.ffi = s.ffi := x2.trans f1
    refine wp_ite (fun _ => wp_pure ⟨m2.trans e.symm, f2, fun c => absurd rfl c⟩) fun w0 => wp_pure ⟨m2, f2, i + 1, hi', by show _ :: _ = _; rw [show nw (i + 1) = nw i + 1 by unfold nw; bv_omega], fun j h1 h2 hj => ?_⟩
    by_cases ej : j = i
    · subst ej; exact x3 w0
    · exact hg j h1 h2 (by omega)
  rintro vs s1 ⟨k3, rfl, rfl⟩
  have k1 : k' ≠ 1 := fun c => q1 (by rw [c]; rfl)
  have k2 : k' ≠ 2 := fun c => q2 (by rw [c]; rfl)
  have k64 : (nw k').toNat = k' := nw64' (by omega)
  refine wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun c => absurd rfl c⟩) fun g1 => wp_ite (fun _ => wp_pure ⟨rfl, rfl, fun c => absurd rfl c⟩) fun g2 => ?_
  have h4 : 4 ≤ k' := by
    have g1 : ¬ nw k' < 4 := g1
    rw [BitVec.lt_def, k64] at g1; have : (4 : W).toNat = 4 := rfl; omega
  have h6 : k' ≤ 6 := by
    have g2 : ¬ 6 < nw k' := g2
    rw [BitVec.lt_def, k64] at g2; have : (6 : W).toNat = 6 := rfl; omega
  obtain ⟨mk, F, G, rfl, dF, dG, aN, bN, hmk, inv⟩ := V.two h4 h6 (ys.map A.name) ((xs.map A.name).map Level.param)
  obtain ⟨F', G', rfl, dF', dG'⟩ := inv V'
  refine wp_ev (a := a') (by rw [e]; exact r'.a) (wp_ev (a := a) (by rw [e]; exact r.a) ?_)
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
  rw [Fd_pq_tm hctx]
  refine wp_call ((ih a F (by omega) dF a' F' s1.dec e dF').imp (fun w s2 ⟨m2, f2, hw⟩ => ?_) fun _ _ _ x => wp_throw x)
  have m2' : s2.mem = m0 := m2.trans e
  refine wp_ite (fun _ => wp_pure ⟨m2, f2, fun c => absurd rfl c⟩) fun w0 => ?_
  refine wp_ev (a := b') (by rw [m2']; exact r'.b) (wp_ev (a := b) (by rw [m2']; exact r.b) (wp_popS ?_))
  show wp (PM.call (Fd C Nm.prog _ [_, _, _, _, _]) _ _) _ _ _
  rw [Fd_pq_tm hctx]
  refine wp_call ((ih b G (by omega) dG b' G' s2.dec m2' dG').imp (fun w' s3 ⟨m3, f3, hw'⟩ => wp_pure ⟨m3.trans m2, f3.trans f2, fun c => ?_⟩) fun _ _ _ x => wp_throw x)
  show mk F' G' = (mk F G).instantiateLevelParams _ _
  rw [hmk, hw w0, hw' c]
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pq_lv_wp
#print axioms ConPanqueque.Lift.Front.pq_tm_wp
