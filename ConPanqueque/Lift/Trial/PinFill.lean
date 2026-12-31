import ConPanqueque.Lift.Trial.PreIn

/-!
# Trial: the table of the Nat operations' pins

**`pa_value_wp`**: one record of the pin stream is entered.  Whatever the stream says, the table's entries are nodes that stand for terms (`PtE`); nothing else is needed of them, for they are checked where they are used.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {Q : W → St σ → Prop} {m m' : W → W} {A A' : Atoms} {B B' : Nat}

theorem nw_shl (a k : Nat) : nw a <<< k = nw (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [shl_nat]; unfold nw; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod]

/-- A half-word is stored in the table. -/
theorem st_tab (hA : DomAll C) (m : W → W) {a : Nat} (w : W) (a4 : a % 4 = 0) (h1 : 300648759296 ≤ a) (h2 : a < 300652953600) (hw : w.toNat < 2 ^ 32) :
    ∃ m', st32 C m (nw a) w = some m' ∧ ld32 C m' (nw a) = some w ∧ (∀ b, b % 4 = 0 → b < 2 ^ 63 → b ≠ a → ld32 C m' (nw b) = ld32 C m (nw b)) ∧ ∀ q : W, ¬ (300648759296 ≤ q.toNat ∧ q.toNat < 300652953600) → m' q = m q := by
  have e : (nw a).toNat = a := nw64 (by omega)
  have a8 := align8_toNat (nw a)
  obtain ⟨m', a0, a1, a2, a3⟩ := st32_frame (C := C) (m := m) (a := nw a) w (by omega) (hA _ (by omega) (by omega) (by omega))
  refine ⟨m', a0, a1.trans (congrArg some (lo32_of hw)), fun b b4 b1 hb => a2 _ (by rw [nw64 (by omega)]; exact b4) fun c => hb ?_, fun q hq => a3 q (ne_of_toNat (by omega))⟩
  have := congrArg BitVec.toNat c
  rwa [e, nw64 (by omega)] at this

theorem Den.paw (o : ∀ q, ¬ PaW q → m' q = m q) : ∀ w e, Den C m A B w e → Den C m' A B w e :=
  den_more (.refl _) fun q q1 q2 => o q fun c => by unfold PaW at c; omega

/-- Only slot `k` of set `s` has changed. -/
theorem PaI.put {D : W → Expr → Prop} (h : PaI C m D) {s k : Nat} (hn : ∃ n, n ≤ 64 ∧ m' 68719478848 = nw n) (hk : ∃ k, m' 68719478864 = nw k ∧ (k < 11 ∨ k = 4294967295))
    (o : ∀ b, b % 4 = 0 → 300648759296 ≤ b → b < 300652953600 → ¬ (ptB s k ≤ b ∧ b < ptB s k + 4096) → ld32 C m' (nw b) = ld32 C m (nw b)) (hE : PtE C m D (ptB s k) → PtE C m' D (ptB s k)) (hs : s < 64) (k11 : k < 11) : PaI C m' D := by
  refine ⟨fun s' k' hs' hk' => ?_, hn, hk⟩
  by_cases c : s' = s ∧ k' = k
  · obtain ⟨rfl, rfl⟩ := c; exact hE (h.tab _ _ hs hk')
  · refine (h.tab s' k' hs' hk').keep (fun _ _ x => x) fun i i4 hi => o _ ?_ ?_ ?_ ?_ <;> unfold ptB <;> omega

set_option maxRecDepth 8000 in
/-- **One record of the pin stream.** -/
theorem pa_value_wp (hA : DomAll C) (hI : ∀ s, X (nm [69, 114, 114]) 1 s) {D : W → Expr → Prop} (hD : ∀ w e, D w e → Den C s.mem A B w e) (h : PaI C s.mem D) {c ty vl : W} {e1 e2 : Expr} (d1 : D ty e1) (d2 : Den C s.mem A B vl e2)
    (hK : ∀ s' : St σ, s'.ffi = s.ffi → (∀ q, ¬ PaW q → s'.mem q = s.mem q) → PaI C s'.mem D → Q 0 s') : wp (Nm.l_pa_value C c ty vl) Q X s := by
  obtain ⟨n, n64, en⟩ := h.ns
  obtain ⟨k, ek, hk⟩ := h.sl
  have k0 : (68719478848 : W).toNat = 68719478848 := rfl
  have k1 : (68719478864 : W).toNat = 68719478864 := rfl
  have en' : (nw n).toNat = n := nw64 (by omega)
  have t32 : ty.toNat < 2 ^ 32 := by obtain ⟨_, _, _, _, r⟩ := (hD _ _ d1).row; exact r.hi
  dsimp only [Nm.l_pa_value, Nm.s_pa_value]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => ?_) fun _ => ?_)
  · -- a set begins
    refine wp_ev (a := nw n) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some en)) (wp_ite (fun _ => wp_throw (hI _)) fun c1 => ?_)
    have c1 : n < 64 := by rw [BitVec.le_def, en', show (64 : W).toNat = 64 from rfl] at c1; omega
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_))
    have o : ∀ q : W, q.toNat ≠ 68719478848 → q.toNat ≠ 68719478864 → upd1 (upd1 s.mem 68719478848 (nw n + 1)) 68719478864 4294967295 q = s.mem q := fun q q1 q2 => by
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
    have g1 : upd1 (upd1 s.mem 68719478848 (nw n + 1)) 68719478864 4294967295 68719478848 = nw (n + 1) := by rw [upd1_ne _ _ (by decide), upd1_self]; exact Stores.nw_add n 1
    have g2 : upd1 (upd1 s.mem 68719478848 (nw n + 1)) 68719478864 4294967295 68719478864 = nw 4294967295 := upd1_self _ _ _
    refine hK _ rfl (fun q hq => o q (fun c => hq (.inl c)) fun c => hq (.inr (.inl c))) ⟨fun s' k' hs' hk' => (h.tab s' k' hs' hk').keep (fun _ _ x => x) fun i i4 hi => ?_, ⟨n + 1, c1, g1⟩, ⟨4294967295, g2, .inr rfl⟩⟩
    have e : (nw (ptB s' k' + i)).toNat = ptB s' k' + i := nw64 (by unfold ptB; omega)
    have := align8_toNat (nw (ptB s' k' + i))
    unfold ptB at e this
    exact ld32_congr (by unfold ptB; omega) (o _ (by unfold ptB; omega) (by unfold ptB; omega))
  refine wp_ev (a := nw n) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some en)) ?_
  refine wp_ev (a := nw n) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some en)) (wp_ite (fun _ => wp_throw (hI _)) fun c1 => ?_)
  obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by have : n ≠ 0 := fun x => c1 (by rw [x]; rfl); omega⟩
  have eu : nw (u + 1) - 1 = nw u := by rw [← Stores.nw_add u 1]; exact BitVec.add_sub_cancel _ _
  rw [eu]
  have tb : ∀ k : Nat, (300648759296 : W) + nw u <<< (16 : Nat) + nw k <<< (12 : Nat) = nw (ptB u k) := fun k => by
    rw [nw_shl, nw_shl, show (300648759296 : W) = nw 300648759296 from rfl, Stores.nw_add, Stores.nw_add]; exact congrArg nw (by unfold ptB; omega)
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => ?_) fun _ => ?_)
  · -- the pin of the next slot
    refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_throw (hI _)) fun c2 => ?_)
    generalize hz : s.mem 68719478864 + 1 &&& 4294967295 = z at c2
    have z11 : z.toNat < 11 := by rw [BitVec.le_def, show (11 : W).toNat = 11 from rfl] at c2; omega
    obtain ⟨j, j11, rfl⟩ : ∃ j, j < 11 ∧ z = nw j := ⟨z.toNat, z11, by unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
    obtain ⟨m2, a0, a1, a2, a3⟩ := st_tab hA (upd1 s.mem 68719478864 (nw j)) (a := ptB u j) ty (by unfold ptB; omega) (by unfold ptB; omega) (by unfold ptB; omega) t32
    refine wp_upd (m := m2) (by rw [tb]; exact a0) (wp_pure ?_)
    have o : ∀ q, ¬ PaW q → m2 q = s.mem q := fun q hq => (a3 q fun c => hq (.inr (.inr c))).trans (upd1_ne _ _ fun c => hq (.inr (.inl (by rw [c]; rfl))))
    have hd : ∀ w e, D w e → D w e := fun _ _ x => x
    have old : ∀ b, b % 4 = 0 → 300648759296 ≤ b → b < 300652953600 → b ≠ ptB u j → ld32 C m2 (nw b) = ld32 C s.mem (nw b) := fun b b4 b1 b2 hb => by
      have e : (nw b).toNat = b := nw64 (by omega)
      have := align8_toNat (nw b)
      exact (a2 b b4 (by omega) hb).trans (ld32_congr (by omega) (upd1_ne _ _ (ne_of_toNat (by omega))))
    have g1 : m2 68719478848 = nw (u + 1) := by rw [a3 68719478848 (by decide), upd1_ne _ _ (by decide)]; exact en
    have g2 : m2 68719478864 = nw j := by rw [a3 68719478864 (by decide), upd1_self]
    refine hK ⟨m2, _, _⟩ rfl o (h.put (s := u) (k := j) ⟨u + 1, n64, g1⟩ ⟨j, g2, .inl j11⟩ (fun b b4 b1 b2 hb => old b b4 b1 b2 fun c => hb (by omega)) (fun x => ?_) (by omega) j11)
    · obtain ⟨-, ⟨n, b1, b2, b3⟩, ⟨k, c1, c2, c3⟩⟩ := x
      have ol : ∀ i, i % 4 = 0 → 0 < i → i < 4096 → ld32 C m2 (nw (ptB u j + i)) = ld32 C s.mem (nw (ptB u j + i)) := fun i i4 i0 i1 => old _ (by unfold ptB; omega) (by unfold ptB; omega) (by unfold ptB; omega) (by omega)
      refine ⟨⟨ty, a1, .inr ⟨_, hd _ _ d1⟩⟩, ⟨n, b1, (ol 4 rfl (by decide) (by decide)).trans b2, fun j hj => ?_⟩, ⟨k, c1, (ol 8 rfl (by decide) (by decide)).trans c2, fun j hj => ?_⟩⟩
      · obtain ⟨w, e, x1, x2⟩ := b3 j hj
        exact ⟨w, e, (ol _ (by omega) (by omega) (by omega)).trans x1, hd _ _ x2⟩
      · obtain ⟨c, w, e, x0, x1, x2, x3⟩ := c3 j hj
        exact ⟨c, w, e, x0, (ol _ (by omega) (by omega) (by omega)).trans x1, (ol _ (by omega) (by omega) (by omega)).trans x2, hd _ _ x3⟩
  refine wp_ev (a := nw k) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some ek)) (wp_ite (fun _ => wp_throw (hI _)) fun c2 => ?_)
  have k11 : k < 11 := by
    rcases hk with hk | rfl
    · exact hk
    · exact absurd (by decide) c2
  have hE := h.tab u k (by omega) k11
  rw [tb]
  have ad : ∀ (b : Nat) (x : Nat), nw b + nw x = nw (b + x) := Stores.nw_add
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => ?_) fun _ => ?_)
  · -- one more proof
    obtain ⟨p, ⟨n, b1, b2, b3⟩, ⟨n', b1', b2', b3'⟩⟩ := hE
    have hn64 : (nw n).toNat = n := nw64 (by omega)
    refine wp_ev (a := nw n) ((congrArg (ld32 C s.mem) (ad _ 4)).trans b2) (wp_ite (fun _ => wp_throw (hI _)) fun c3 => ?_)
    have n120 : n < 120 := by rw [BitVec.le_def, hn64, show (120 : W).toNat = 120 from rfl] at c3; omega
    have e1 : nw (ptB u k) + 16 + nw n <<< (2 : Nat) = nw (ptB u k + (16 + 4 * n)) := by rw [nw_shl, show (16 : W) = nw 16 from rfl, ad, ad]; exact congrArg nw (by omega)
    have bb : ptB u k + 4096 ≤ 300652953600 ∧ 300648759296 ≤ ptB u k ∧ ptB u k % 4 = 0 := by unfold ptB; omega
    obtain ⟨m1, a0, a1, a2, a3⟩ := st_tab hA s.mem (a := ptB u k + (16 + 4 * n)) ty (by omega) (by omega) (by omega) t32
    refine wp_upd (m := m1) (by rw [e1]; exact a0) ?_
    obtain ⟨m2, c0, c1, c2, c3⟩ := st_tab hA m1 (a := ptB u k + 4) (nw (n + 1)) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
    refine wp_upd (m := m2) (by rw [show nw (ptB u k) + 4 = nw (ptB u k + 4) from ad _ 4, show nw n + 1 = nw (n + 1) from ad n 1]; exact c0) (wp_pure ?_)
    have o1 : ∀ q : W, ¬ (300648759296 ≤ q.toNat ∧ q.toNat < 300652953600) → m2 q = s.mem q := fun q hq => (c3 q hq).trans (a3 q hq)
    have o : ∀ q, ¬ PaW q → m2 q = s.mem q := fun q hq => o1 q fun c => hq (.inr (.inr c))
    have hd : ∀ w e, D w e → D w e := fun _ _ x => x
    have old : ∀ b, b % 4 = 0 → b < 300652953600 → b ≠ ptB u k + (16 + 4 * n) → b ≠ ptB u k + 4 → ld32 C m2 (nw b) = ld32 C s.mem (nw b) := fun b b4 b2 hb hb' => (c2 b b4 (by omega) hb').trans (a2 b b4 (by omega) hb)
    refine hK ⟨m2, _, _⟩ rfl o (h.put (s := u) (k := k) ⟨u + 1, n64, (o1 68719478848 (by decide)).trans en⟩ ⟨k, (o1 68719478864 (by decide)).trans ek, .inl k11⟩ (fun b b4 b1 b2 hb => old b b4 b2 (fun c => hb (by omega)) fun c => hb (by omega)) (fun _ => ?_) (by omega) k11)
    obtain ⟨w, p1, p2⟩ := p
    refine ⟨⟨w, (old _ bb.2.2 (by omega) (by omega) (by omega)).trans p1, p2.imp id fun ⟨e, x⟩ => ⟨e, hd _ _ x⟩⟩, ⟨n + 1, n120, c1, fun j hj => ?_⟩, ⟨n', b1', (old _ (by omega) (by omega) (by omega) (by omega)).trans b2', fun j hj => ?_⟩⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · obtain ⟨w, e, x1, x2⟩ := b3 j hj
        exact ⟨w, e, (old _ (by omega) (by omega) (by omega) (by omega)).trans x1, hd _ _ x2⟩
      · exact ⟨ty, _, (c2 _ (by omega) (by omega) (by omega)).trans a1, hd _ _ d1⟩
    · obtain ⟨c, w, e, x0, x1, x2, x3⟩ := b3' j hj
      exact ⟨c, w, e, x0, (old _ (by omega) (by omega) (by omega) (by omega)).trans x1, (old _ (by omega) (by omega) (by omega) (by omega)).trans x2, hd _ _ x3⟩
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_retS (wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (wp_throw (hI _)))))
  -- one more constant
  obtain ⟨p, ⟨n', b1', b2', b3'⟩, ⟨n, b1, b2, b3⟩⟩ := hE
  have hn64 : (nw n).toNat = n := nw64 (by omega)
  refine wp_ev (a := nw n) ((congrArg (ld32 C s.mem) (ad _ 8)).trans b2) (wp_ite (fun _ => wp_throw (hI _)) fun c3 => ?_)
  have n440 : n < 440 := by rw [BitVec.le_def, hn64, show (440 : W).toNat = 440 from rfl] at c3; omega
  obtain ⟨c0, hr, hc⟩ : ∃ c0 : Nat, (∃ tag, ld8 C s.mem (vl <<< (4 : Nat) + 12) = some (nw tag) ∧ tag ≤ 13 ∧ (tag = 3 → c0 < 2 ^ 27 ∧ ld32 C s.mem (vl <<< (4 : Nat)) = some (nw c0))) ∧ True := by
    cases d2 with
    | const r h1 _ _ => exact ⟨_, ⟨3, r.tg, by decide, fun _ => ⟨h1, r.a⟩⟩, trivial⟩
    | bvar r => exact ⟨0, ⟨_, r.tg, by decide, fun x => absurd x (by decide)⟩, trivial⟩
    | sort r => exact ⟨0, ⟨_, r.tg, by decide, fun x => absurd x (by decide)⟩, trivial⟩
    | app r => exact ⟨0, ⟨_, r.tg, by decide, fun x => absurd x (by decide)⟩, trivial⟩
    | lam r => exact ⟨0, ⟨_, r.tg, by decide, fun x => absurd x (by decide)⟩, trivial⟩
    | pi r => exact ⟨0, ⟨_, r.tg, by decide, fun x => absurd x (by decide)⟩, trivial⟩
    | letE r => exact ⟨0, ⟨_, r.tg, by decide, fun x => absurd x (by decide)⟩, trivial⟩
    | lit r h1 h2 => exact ⟨0, ⟨_, r.tg, by omega, by omega⟩, trivial⟩
    | proj r => exact ⟨0, ⟨_, r.tg, by decide, fun x => absurd x (by decide)⟩, trivial⟩
    | fvar r => exact ⟨0, ⟨_, r.tg, by decide, fun x => absurd x (by decide)⟩, trivial⟩
  obtain ⟨tag, t1, t13, t2⟩ := hr
  refine wp_ev (a := nw tag) t1 (wp_ite (fun _ => wp_throw (hI _)) fun c4 => ?_)
  obtain ⟨c27, t3⟩ := t2 (by have := congrArg BitVec.toNat (Decidable.not_not.1 c4); rwa [nw64 (by omega)] at this)
  refine wp_ev (a := nw c0) t3 ?_
  have e1 : nw (ptB u k) + 512 + nw n <<< (3 : Nat) = nw (ptB u k + (512 + 8 * n)) := by rw [nw_shl, show (512 : W) = nw 512 from rfl, ad, ad]; exact congrArg nw (by omega)
  have e2 : nw (ptB u k + (512 + 8 * n)) + 4 = nw (ptB u k + (516 + 8 * n)) := by rw [show (4 : W) = nw 4 from rfl, ad]; exact congrArg nw (by omega)
  have bb : ptB u k + 4096 ≤ 300652953600 ∧ 300648759296 ≤ ptB u k ∧ ptB u k % 4 = 0 := by unfold ptB; omega
  rw [e1, e2]
  obtain ⟨m0, f0, f1, f2, f3⟩ := st_tab hA s.mem (a := ptB u k + (512 + 8 * n)) (nw c0) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
  refine wp_upd (m := m0) f0 ?_
  obtain ⟨m1, a0, a1, a2, a3⟩ := st_tab hA m0 (a := ptB u k + (516 + 8 * n)) ty (by omega) (by omega) (by omega) t32
  refine wp_upd (m := m1) a0 ?_
  obtain ⟨m2, c0', c1, c2, c3⟩ := st_tab hA m1 (a := ptB u k + 8) (nw (n + 1)) (by omega) (by omega) (by omega) (by rw [nw64 (by omega)]; omega)
  refine wp_upd (m := m2) (by rw [show nw (ptB u k) + 8 = nw (ptB u k + 8) from ad _ 8, show nw n + 1 = nw (n + 1) from ad n 1]; exact c0') (wp_pure ?_)
  have o1 : ∀ q : W, ¬ (300648759296 ≤ q.toNat ∧ q.toNat < 300652953600) → m2 q = s.mem q := fun q hq => (c3 q hq).trans ((a3 q hq).trans (f3 q hq))
  have o : ∀ q, ¬ PaW q → m2 q = s.mem q := fun q hq => o1 q fun c => hq (.inr (.inr c))
  have hd : ∀ w e, D w e → D w e := fun _ _ x => x
  have old : ∀ b, b % 4 = 0 → b < 300652953600 → b ≠ ptB u k + (512 + 8 * n) → b ≠ ptB u k + (516 + 8 * n) → b ≠ ptB u k + 8 → ld32 C m2 (nw b) = ld32 C s.mem (nw b) := fun b b4 b2 hb hb1 hb2 => (c2 b b4 (by omega) hb2).trans ((a2 b b4 (by omega) hb1).trans (f2 b b4 (by omega) hb))
  refine hK ⟨m2, _, _⟩ rfl o (h.put (s := u) (k := k) ⟨u + 1, n64, (o1 68719478848 (by decide)).trans en⟩ ⟨k, (o1 68719478864 (by decide)).trans ek, .inl k11⟩ (fun b b4 b1 b2 hb => old b b4 b2 (fun c => hb (by omega)) (fun c => hb (by omega)) fun c => hb (by omega)) (fun _ => ?_) (by omega) k11)
  obtain ⟨w, p1, p2⟩ := p
  refine ⟨⟨w, (old _ bb.2.2 (by omega) (by omega) (by omega) (by omega)).trans p1, p2.imp id fun ⟨e, x⟩ => ⟨e, hd _ _ x⟩⟩, ⟨n', b1', (old _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans b2', fun j hj => ?_⟩, ⟨n + 1, n440, c1, fun j hj => ?_⟩⟩
  · obtain ⟨w, e, x1, x2⟩ := b3' j hj
    exact ⟨w, e, (old _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans x1, hd _ _ x2⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · obtain ⟨c, w, e, x0, x1, x2, x3⟩ := b3 j hj
      exact ⟨c, w, e, x0, (old _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans x1, (old _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans x2, hd _ _ x3⟩
    · exact ⟨c0, ty, _, c27, (c2 _ (by omega) (by omega) (by omega)).trans ((a2 _ (by omega) (by omega) (by omega)).trans f1), (c2 _ (by omega) (by omega) (by omega)).trans a1, hd _ _ d1⟩

theorem ld64_at (hA : DomAll C) (m : W → W) {a : W} (a4 : a.toNat % 8 = 0) (h1 : 2 ^ 31 ≤ a.toNat) (h2 : a.toNat < 335007449088) : ld64 C m a = some (m a) := by
  unfold ld64; rw [ite_eq_left (hA _ a4 (by omega) h2)]

theorem ld32_ex (hA : DomAll C) (m : W → W) {a : W} (a4 : a.toNat % 4 = 0) (h1 : 2 ^ 31 ≤ a.toNat) (h2 : a.toNat < 335007449088) : ∃ w, ld32 C m a = some w := by
  have := align8_toNat a
  rw [ld32_eq C m a4, ite_eq_left (hA _ (by omega) (by omega) (by omega))]; exact ⟨_, rfl⟩

set_option maxRecDepth 8000 in
/-- **The table is filled**, whatever the stream is. -/
theorem pins_fill_wp (hA : DomAll C) (hI : ∀ s, X (nm [69, 114, 114]) 1 s) {Ok : List UInt8 → Prop} {st : StateD} {NE : Nat} (hs : Saved C Ok 0 s.mem A B st) (hx : ExRd C s.mem A B NE st.exprs) (h : PaI C s.mem (DenK C s.mem A B))
    (hK : ∀ s' : St σ, s'.ffi = s.ffi → (∀ q, ¬ PaW q → s'.mem q = s.mem q) → PaI C s'.mem (DenK C s'.mem A B) → Q 0 s') : wp (Nm.l_pins_fill C) Q X s := by
  have hn := hs.n
  have hc := hs.cap
  rw [Nat.zero_add] at hn hc
  obtain ⟨lf, x, -, -, -, l1, -, x1, rows⟩ := hs.ex
  obtain ⟨g, hg, hgx⟩ := hx.ex
  have lim := hx.lim
  dsimp only [Nm.l_pins_fill, Nm.s_pins_fill]
  refine wp_ev (a := nw st.decls.size) ((glb hA _ _ (by decide) (by decide) (by decide)).trans (congrArg some hn)) (wp_retS (wp_seqS ?_))
  refine wp_for (fun i vs s1 => vs = [nw i, nw st.decls.size] ∧ s1.ffi = s.ffi ∧ (∀ q, ¬ PaW q → s1.mem q = s.mem q) ∧ PaI C s1.mem (DenK C s.mem A B)) st.decls.size (by omega) ?_ ?_ ?_ ⟨rfl, rfl, fun _ _ => rfl, h⟩
  · rintro i _ s1 ⟨rfl, -⟩; rfl
  · rintro i _ s1 hi ⟨rfl, f1, o, h1⟩
    obtain ⟨a, k, l, d, st0, -, ⟨fl, r1, -⟩, -, -, -, -, -, -, le, -, r2, r3, r4, r5⟩ := rows i hi
    rw [Nat.zero_add] at r1 r2 r3
    have w32 : ∀ q : W, q.toNat % 4 = 0 → 309237645312 ≤ q.toNat → ld32 C s1.mem q = ld32 C s.mem q := fun q q4 q1 => by
      have := align8_toNat q
      exact ld32_congr q4 (o _ fun c => by unfold PaW at c; omega)
    have a1 := rkrA_nat (r := i) (by omega)
    have a2 := rkxoA_nat (r := i) (by omega)
    have a3 := rkxoA_nat (r := i + 1) (by omega)
    have a4 : (rkrA i + 28).toNat = 309237645312 + 32 * i + 28 := by rw [BitVec.toNat_add, a1, show (28 : W).toNat = 28 from rfl]; omega
    have a5 : (rkrA i + 8).toNat = 309237645312 + 32 * i + 8 := by rw [BitVec.toNat_add, a1, show (8 : W).toNat = 8 from rfl]; omega
    refine wp_ev (a := fl) ((w32 (rkrA i + 28) (by omega) (by omega)).trans r1) (wp_ite (fun _ => wp_throw (hI _)) fun _ => ?_)
    refine wp_ev (a := nw k) ((w32 (rkxoA i) (by omega) (by omega)).trans r2) ?_
    refine wp_ev (a := nw (k + (dcEs d).length)) ?_ (wp_ite (fun _ => wp_throw (hI _)) fun c => ?_)
    · show ld32 C s1.mem (313398394880 + (nw i + 1) <<< (2 : Nat)) = _
      rw [show nw i + 1 = nw (i + 1) from Stores.nw_add i 1]; exact (w32 (rkxoA (i + 1)) (by omega) (by omega)).trans r3
    have two : (dcEs d).length = 2 := by
      have := congrArg BitVec.toNat (Decidable.not_not.1 c)
      rw [show nw k + 2 = nw (k + 2) from Stores.nw_add k 2, nw64 (by omega), nw64 (by omega)] at this; omega
    obtain ⟨w0, e0, y1, y2, y3⟩ := r5 0 (by omega)
    obtain ⟨w1, e1, z1, z2, z3⟩ := r5 1 (by omega)
    obtain ⟨b0, b0'⟩ := idR_lt hg (le.exprs _ _ y2)
    have cl0 : e0.hasFvar = false := by obtain ⟨-, -, -, c3⟩ := hgx _ b0; exact b0' ▸ c3
    obtain ⟨b1, -⟩ := idR_lt hg (le.exprs _ _ z2)
    have t0 : w0.toNat < 2 ^ 32 := by obtain ⟨_, _, _, _, r⟩ := y3.row; exact r.hi
    have t1 : w1.toNat < 2 ^ 32 := by obtain ⟨_, _, _, _, r⟩ := z3.row; exact r.hi
    have p0 := pxA_nat (k := k) (by omega)
    have p1 := pxA_nat (k := k + 1) (by omega)
    obtain ⟨ni, g1⟩ := ld32_ex hA s1.mem (a := rkrA i + 8) (by omega) (by omega) (by omega)
    have gl := Txt.ld32_lt (by omega) g1
    have g3 : (310311387136 + ni <<< (2 : Nat) : W).toNat = 310311387136 + 4 * ni.toNat := by rw [BitVec.toNat_add, shl_nat, show (310311387136 : W).toNat = 310311387136 from rfl]; omega
    obtain ⟨c0, g2⟩ := ld32_ex hA s1.mem (a := 310311387136 + ni <<< (2 : Nat)) (by omega) (by omega) (by omega)
    refine wp_ev (a := ni) g1 (wp_ev (a := c0) g2 ?_)
    refine wp_ev (a := pairW (dcEs d)[0] w0) ?_ (wp_ev (a := pairW (dcEs d)[1] w1) ?_ ?_)
    · show ld64 C s1.mem (pxA k) = _
      rw [ld64_at hA _ (by omega) (by omega) (by omega), o _ fun c => by unfold PaW at c; omega]; exact congrArg some y1
    · show ld64 C s1.mem (pxA k + 8) = _
      rw [show pxA k + 8 = pxA (k + 1) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, p0, p1, show (8 : W).toNat = 8 from rfl]; omega), ld64_at hA _ (by omega) (by omega) (by omega), o _ fun c => by unfold PaW at c; omega]; exact congrArg some z1
    have hd : ∀ w e, Den C s.mem A B w e → Den C s1.mem A B w e := Den.paw o
    refine wp_popS (wp_seqS (wp_call ?_))
    rw [(pairW_out (i := (dcEs d)[0]) (w := w0) (by omega) t0).2, (pairW_out (i := (dcEs d)[1]) (w := w1) (by omega) t1).2]
    refine (pa_value_wp (s := s1.dec.dec) (Q := fun _ s' => s'.ffi = s.ffi ∧ (∀ q, ¬ PaW q → s'.mem q = s.mem q) ∧ PaI C s'.mem (DenK C s.mem A B)) hA hI (fun w e x => hd w e x.1) h1 ⟨y3, cl0⟩ (hd _ _ z3) fun s' f2 o2 h2 => ⟨f2.trans f1, fun q hq => (o2 q hq).trans (o q hq), h2⟩).imp ?_ fun _ _ _ x => wp_throw x
    rintro _ s' ⟨f2, o2, h2⟩
    refine wp_pure (wp_pure ⟨?_, f2, o2, h2⟩)
    show [nw i + 1, nw st.decls.size] = _
    rw [show nw i + 1 = nw (i + 1) from Stores.nw_add i 1]
  · rintro _ s1 ⟨rfl, f1, o, h1⟩
    exact wp_pure (hK s1 f1 o (h1.keep (fun w e x => ⟨Den.paw o w e x.1, x.2⟩) fun _ _ => rfl))
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.pa_value_wp
#print axioms ConPanqueque.Lift.Front.pins_fill_wp
