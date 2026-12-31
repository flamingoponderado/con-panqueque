import ConPanqueque.Lift.Trial.NfMk
import ConPanqueque.Lift.Trial.LvlList
import ConLeche.Verify.Level

/-!
# Trial: `lv_eq` and `lvs_eq`

`EqRep`: the memo table of the comparisons holds answers of `Level.isEquiv`.  **`lv_eq_wp`**: `lv_eq` is `Level.isEquiv`.
**`lvs_eq_wp`**: `lvs_eq` is `Level.isEquivList`.
-/

namespace ConPanqueque.Lift.Nf
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat addK align8_toNat ne_of_toNat lo32_small ld32_congr relName pair pair_toNat)
open ConPanqueque.Lift.Stores (wp_callC)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (Atoms)
open ConLeche (Level Name)

variable {σ : Type}

/-! ### The decision -/

/-- An assignment of the names for one of the ids. -/
theorem lift_asg {a : Atoms} (hn : ∀ i j, a.name i = a.name j → i = j) (ψ : Nat → Nat) : ∃ φ : Name → Nat, ∀ i, ψ (i + 1) = φ (a.name i) := by
  classical
  refine ⟨fun n => if h : ∃ i, a.name i = n then ψ (h.choose + 1) else 0, fun i => ?_⟩
  have h : ∃ j, a.name j = a.name i := ⟨i, rfl⟩
  show _ = dite _ _ _
  rw [dite_eq_left h, hn _ _ h.choose_spec]

theorem lower_asg {a : Atoms} (φ : Name → Nat) : ∃ ψ : Nat → Nat, ∀ i, ψ (i + 1) = φ (a.name i) := ⟨fun j => φ (a.name (j - 1)), fun _ => rfl⟩

/-- The two tests decide the equivalence. -/
theorem both_iff {a : Atoms} (hn : ∀ i j, a.name i = a.name j → i = j) {ts us : List Tm} {L L' : Level} (h1 : ∀ t ∈ ts, Srt t.g) (h2 : ∀ t ∈ us, Srt t.g)
    (r1 : Rd a ts L) (r2 : Rd a us L') : (leqN ts us = true ∧ leqN us ts = true) ↔ Level.isEquiv L L' = true := by
  rw [leqN_iff h1 h2, leqN_iff h2 h1, Level.isEquiv_iff]
  constructor
  · rintro ⟨h, h'⟩ φ
    obtain ⟨ψ, hs⟩ := lower_asg (a := a) φ
    rw [← r1 φ ψ hs, ← r2 φ ψ hs]
    exact Nat.le_antisymm (h ψ) (h' ψ)
  · intro h
    refine ⟨fun ψ => ?_, fun ψ => ?_⟩ <;> obtain ⟨φ, hs⟩ := lift_asg hn ψ <;> rw [r1 φ ψ hs, r2 φ ψ hs, h φ] <;> exact Nat.le_refl _

theorem isEquiv_symm (L L' : Level) : Level.isEquiv L L' = Level.isEquiv L' L := by
  rw [Bool.eq_iff_iff, Level.isEquiv_iff, Level.isEquiv_iff]
  exact ⟨fun h φ => (h φ).symm, fun h φ => (h φ).symm⟩

theorem isEquiv_refl (L : Level) : Level.isEquiv L L = true := Level.isEquiv_iff.mpr fun _ => rfl

/-! ### The memo table -/

structure EqRep (C : Ctx) (m : W → W) (a : Atoms) : Prop where
  ex : ∃ g, T64.Map64 C m nLVEQ.d nLVEQ.p 24 g ∧ ∀ k, g k ≠ 0 → ∃ x y, x < a.nl ∧ y < a.nl ∧ k = pair (nw x) (nw y) ∧
    g k = if Level.isEquiv (a.lvl x) (a.lvl y) = true then 2 else 1

/-- The stored normal forms and the answers. -/
structure LeqRep (C : Ctx) (m : W → W) (a : Atoms) : Prop where
  nf : NfRep C m a
  eq : EqRep C m a

def EqOwn (q : W) : Prop := T64.Own nLVEQ.d nLVEQ.p 24 q
def LeqOwn (q : W) : Prop := NfOwn q ∨ EqOwn q

theorem EqT {q : W} (h : EqOwn q) : (68719481152 ≤ q.toNat ∧ q.toNat < 68719481216) ∨ (171798691840 ≤ q.toNat ∧ q.toNat < 172335562752) := by
  have e1 : nLVEQ.d.toNat = 68719481152 := rfl
  have e2 : nLVEQ.p.toNat = 171798691840 := rfl
  unfold EqOwn T64.Own at h; rw [e1, e2] at h; omega

/-- Where the words of the comparison lie. -/
theorem LeqOwn.num {q : W} (h : LeqOwn q) : q.toNat = 68719477904 ∨ (68719481152 ≤ q.toNat ∧ q.toNat < 68719481216) ∨
    (68719481984 ≤ q.toNat ∧ q.toNat < 68719482048) ∨ (LB0 ≤ q.toNat ∧ q.toNat < LB1) ∨ (POOL ≤ q.toNat ∧ q.toNat < PEND) ∨
    (165356240896 ≤ q.toNat ∧ q.toNat < 167503724544) ∨ (171798691840 ≤ q.toNat ∧ q.toNat < 172335562752) := by
  rcases h with (rfl | h | h | h) | h
  · exact .inl rfl
  · omega
  · omega
  · have := NfT h; omega
  · have := EqT h; omega

theorem EqOwn.nf {q : W} (h : EqOwn q) : ¬ NfOwn q := by
  have := EqT h
  rintro (rfl | h' | h' | h')
  · have e3 : (GP : W).toNat = 68719477904 := rfl
    omega
  · omega
  · omega
  · have := NfT h'; omega

theorem lvOwn_leq {q : W} (h : LvOwn q) : ¬ LeqOwn q := by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  intro h'
  have := h'.num
  unfold LvOwn T64.Own at h; rw [e1, e2] at h
  omega

theorem lsOwn_leq {q : W} (h : LsOwn q) : ¬ LeqOwn q := by
  intro h'
  have := h'.num
  rcases h with h | h | h
  · omega
  · omega
  · have := LLt h; omega

theorem layEQ {C : Ctx} (hD : DomL C) : T64.Lay C nLVEQ.d nLVEQ.p 24 := lay16 hD.reg (by decide)

theorem EqRep.frame {C : Ctx} (hD : DomL C) {m m' : W → W} {a : Atoms} (h : EqRep C m a) (e : ∀ q, EqOwn q → m' q = m q) : EqRep C m' a := by
  obtain ⟨g, h1, h2⟩ := h.ex
  exact ⟨g, h1.frame (layEQ hD) e, h2⟩

theorem NfRep.frame {C : Ctx} (hD : DomL C) {m m' : W → W} {a : Atoms} (h : NfRep C m a) (e : ∀ q, NfOwn q → m' q = m q) : NfRep C m' a := by
  obtain ⟨f, h1, h2⟩ := h.ex
  have eg : m' GP = m GP := e _ (.inl rfl)
  have hi := h.hi
  refine ⟨by rw [eg]; exact h.al, by rw [eg]; exact h.lo, by rw [eg]; exact h.hi, f, h1.frame (layNF hD) fun q hq => e q (.inr (.inr (.inr hq))), fun k hk => ?_⟩
  obtain ⟨l, h3, h4, h5⟩ := h2 k hk
  exact ⟨l, h3, h4, by rw [eg]; exact h5.move (Nat.le_refl _) fun q q1 q2 => e q (.inr (.inl ⟨q1, by omega⟩))⟩

/-- More levels, the same names: the stored forms are as good. -/
theorem NfRep.ext {C : Ctx} {m : W → W} {a a' : Atoms} (h : NfRep C m a) (hx : a.Ext a') : NfRep C m a' := by
  obtain ⟨f, h1, h2⟩ := h.ex
  refine ⟨h.al, h.lo, h.hi, f, h1, fun k hk => ?_⟩
  obtain ⟨l, h3, h4, h5⟩ := h2 k hk
  obtain ⟨ts, e1, e2, e3, e4⟩ := h5.ex
  refine ⟨l, Nat.lt_of_lt_of_le h3 hx.nl, h4, h5.al, h5.lo, ts, e1, e2, e3, fun φ ψ hs => ?_⟩
  rw [hx.lvl l h3]; exact e4 φ ψ (by rw [← hx.name]; exact hs)

theorem EqRep.ext {C : Ctx} {m : W → W} {a a' : Atoms} (h : EqRep C m a) (hx : a.Ext a') : EqRep C m a' := by
  obtain ⟨g, h1, h2⟩ := h.ex
  refine ⟨g, h1, fun k hk => ?_⟩
  obtain ⟨x, y, h3, h4, h5, h6⟩ := h2 k hk
  exact ⟨x, y, Nat.lt_of_lt_of_le h3 hx.nl, Nat.lt_of_lt_of_le h4 hx.nl, h5, by rw [hx.lvl x h3, hx.lvl y h4]; exact h6⟩

theorem LeqRep.frame {C : Ctx} (hD : DomL C) {m m' : W → W} {a a' : Atoms} (h : LeqRep C m a) (hx : a.Ext a') (e : ∀ q, LeqOwn q → m' q = m q) : LeqRep C m' a' :=
  ⟨(h.nf.frame hD fun q hq => e q (.inl hq)).ext hx, (h.eq.frame hD fun q hq => e q (.inr hq)).ext hx⟩

/-- What a comparison leaves. -/
structure LeqSt (C : Ctx) (a : Atoms) (m : W → W) (φ : HolFfiState σ) (s' : St σ) : Prop where
  ffi : SameF φ s'.ffi
  rep : LeqRep C s'.mem a
  out : ∀ q, ¬ LeqOwn q → s'.mem q = m q

theorem LeqSt.trans {C : Ctx} {a : Atoms} {m : W → W} {φ : HolFfiState σ} {s1 s2 : St σ} (h : LeqSt C a m φ s1) (h' : LeqSt C a s1.mem s1.ffi s2) : LeqSt C a m φ s2 :=
  ⟨h.ffi.trans h'.ffi, h'.rep, fun q hq => (h'.out q hq).trans (h.out q hq)⟩

theorem pair_inj {x y x' y' : Nat} (h1 : x < 2 ^ 32) (h2 : y < 2 ^ 32) (h3 : x' < 2 ^ 32) (h4 : y' < 2 ^ 32) (h : pair (nw x) (nw y) = pair (nw x') (nw y')) :
    x = x' ∧ y = y' := by
  have e := congrArg BitVec.toNat h
  rw [pair_toNat (by rw [nw_toNat h1]; exact h1) (by rw [nw_toNat h2]; exact h2), pair_toNat (by rw [nw_toNat h3]; exact h3) (by rw [nw_toNat h4]; exact h4),
    nw_toNat h1, nw_toNat h2, nw_toNat h3, nw_toNat h4] at e
  omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_lv_eq (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 101, 113]) [a0, a1] = Nm.l_lv_eq C a0 a1 := by
  unfold Fd; rw [Nm.F_lv_eq h]; rfl
theorem Fd_lvs_eq (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [108, 118, 115, 95, 101, 113]) [a0, a1] = Nm.l_lvs_eq C a0 a1 := by
  unfold Fd; rw [Nm.F_lvs_eq h]; rfl

set_option maxHeartbeats 2000000 in
/-- **`lv_eq`** is `Level.isEquiv`. -/
theorem lv_eq_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {a : Atoms} {s : St σ} {x y : Nat}
    (hv : LvRep C s.mem a) (hR : LeqRep C s.mem a) (hx : x < a.nl) (hy : y < a.nl) (hd : DropOk s.ffi relName) :
    wp (Nm.l_lv_eq C (nw x) (nw y)) (fun r s' => LeqSt C a s.mem s.ffi s' ∧ r = if Level.isEquiv (a.lvl x) (a.lvl y) = true then 1 else 0) X s := by
  have hcap := hv.cap
  have st0 : LeqSt C a s.mem s.ffi s := ⟨SameF.refl _, hR, fun _ _ => rfl⟩
  show wp (Nm.s_lv_eq C (nw x) (nw y)).1 _ _ _
  dsimp only [Nm.s_lv_eq]
  refine wp_ite (fun c => wp_pure ⟨st0, ?_⟩) fun c => ?_
  · rw [(nw_eq (by omega) (by omega)).mp c, ite_eq_left (isEquiv_refl _)]
  have hne : x ≠ y := fun e => c (by rw [e])
  refine wp_retS (wp_seqI (fun vs s2 => s2 = s ∧ ∃ x' y', x' < a.nl ∧ y' < a.nl ∧ x' < y' ∧ Level.isEquiv (a.lvl x') (a.lvl y') = Level.isEquiv (a.lvl x) (a.lvl y) ∧
    vs = [pair (nw x') (nw y'), nw x, nw y]) ?_ ?_)
  · refine wp_ite (fun c => wp_pure ⟨rfl, y, x, hy, hx, (nw_lt (by omega) (by omega)).mp c, isEquiv_symm _ _, rfl⟩) fun c => wp_pure ⟨rfl, x, y, hx, hy, ?_, rfl, rfl⟩
    have : ¬ y < x := fun q => c ((nw_lt (by omega) (by omega)).mpr q)
    omega
  rintro vs s2 ⟨rfl, x', y', hx', hy', hlt, heq, rfl⟩
  have k0 : pair (nw x') (nw y') ≠ 0 := fun e => by
    have := congrArg BitVec.toNat e
    rw [pair_toNat (by rw [nw_toNat (by omega)]; omega) (by rw [nw_toNat (by omega)]; omega), nw_toNat (by omega), nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this
    omega
  obtain ⟨g, hg, hG⟩ := hR.eq.ex
  have hL := layEQ hD
  have hget := T64.tab_get_wp (X := X) (s := s2.dec) (d := nLVEQ.d) (p := nLVEQ.p) (cap := 24) hL hg k0
  refine wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ => hget) ?_
  rintro w s3 c3 ⟨rfl, m3, f3⟩
  replace m3 : s3.mem = s2.mem := m3
  replace f3 : s3.ffi = s2.ffi := f3
  refine wp_ite (fun hw => ?_) fun hw => ?_
  case refine_2 =>
    obtain ⟨x2, y2, h1, h2, h3, h4⟩ := hG _ hw
    obtain ⟨rfl, rfl⟩ := pair_inj (by omega) (by omega) (by omega) (by omega) h3
    refine wp_pure ⟨⟨f3 ▸ SameF.refl _, m3 ▸ hR, fun q _ => by rw [m3]⟩, ?_⟩
    rw [h4, heq]
    split <;> rfl
  generalize g (pair (nw x') (nw y')) = w0
  refine wp_popS ?_
  -- the two normal forms
  refine wp_callC (N := s3.clock) (Nat.le_refl _) (fun _ => by
    show wp (Fd C Nm.prog (nm [108, 118, 95, 110, 102]) [nw x]) _ _ _
    rw [Fd_lv_nf hctx]
    exact lv_nf_wp hctx hD hX (s3.dec.clock + 1) s3.dec x (by show LvRep C s3.mem a; rw [m3]; exact hv) (by show NfRep C s3.mem a; rw [m3]; exact hR.nf) hx
      (by show DropOk s3.ffi relName; rw [f3]; exact hd) (Nat.lt_succ_self _)) ?_
  rintro na s4 - ⟨h4, e4⟩
  have h4 : NfSt C a s2.mem s2.ffi s4 := by rw [← m3, ← f3]; exact h4
  refine wp_popS (wp_callC (N := s4.clock) (Nat.le_refl _) (fun _ => by
    show wp (Fd C Nm.prog (nm [108, 118, 95, 110, 102]) [nw y]) _ _ _
    rw [Fd_lv_nf hctx]
    exact lv_nf_wp hctx hD hX (s4.dec.clock + 1) s4.dec y (lvRep_st (s' := s4) hD hv h4) h4.rep hy (hd.same h4.ffi) (Nat.lt_succ_self _)) ?_)
  rintro nb s5 - ⟨h5, e5⟩
  have h45 : NfSt C a s2.mem s2.ffi s5 := h4.trans h5
  replace e4 := e4.grow h5.gr
  obtain ⟨ts, t1, -, t3, t4⟩ := e4.mono (B := 2 ^ 28) (by omega)
  obtain ⟨us, u1, -, u3, u4⟩ := e5.mono (B := 2 ^ 28) (by omega)
  have dec := both_iff hv.name (fun t ht => (t3 t ht).srt) (fun t ht => (u3 t ht).srt) t4 u4
  have hl1 := nf_leq_wp (X := X) (s := s5.dec) t1 u1 t3 u3 (by decide)
  refine wp_popS (wp_callC (N := s5.clock) (Nat.le_refl _) (fun _ => hl1) ?_)
  rintro r1 s6 - ⟨m6, f6, rfl⟩
  replace m6 : s6.mem = s5.mem := m6
  replace f6 : s6.ffi = s5.ffi := f6
  refine wp_popS (wp_seqI (fun vs s7 => s7.mem = s5.mem ∧ s7.ffi = s5.ffi ∧
    vs = [if Level.isEquiv (a.lvl x) (a.lvl y) = true then 1 else 0, nb, na, w0, pair (nw x') (nw y'), nw x, nw y]) ?_ ?_)
  · cases h1 : leqN ts us with
    | false =>
      have : Level.isEquiv (a.lvl x) (a.lvl y) = false := by
        cases h : Level.isEquiv (a.lvl x) (a.lvl y) with
        | false => rfl
        | true => have := (dec.mpr h).1; rw [h1] at this; exact nomatch this
      rw [this]
      exact wp_ite (fun _ => wp_pure ⟨m6, f6, rfl⟩) fun c => absurd rfl c
    | true =>
      refine wp_ite (fun c => absurd (show (1 : W) = 0 from c) (by decide)) fun _ => ?_
      have hl2 := nf_leq_wp (X := X) (s := s6.dec) (by rw [show s6.dec.mem = s5.mem from m6]; exact u1) (by rw [show s6.dec.mem = s5.mem from m6]; exact t1) u3 t3 (by decide)
      refine wp_callC (N := s6.clock) (Nat.le_refl _) (fun _ => hl2) ?_
      rintro r2 s7 - ⟨m7, f7, rfl⟩
      refine wp_pure ⟨m7.trans m6, f7.trans f6, ?_⟩
      have e : (leqN us ts = true) = (Level.isEquiv (a.lvl x) (a.lvl y) = true) := propext (by rw [← dec, h1]; simp)
      simp only [e]
  rintro vs s7 ⟨m7, f7, rfl⟩
  -- the answer is stored
  have hg7 : T64.Map64 C s7.dec.mem nLVEQ.d nLVEQ.p 24 g := hg.frame hL fun q hq => by
    show s7.mem q = s2.mem q
    rw [m7]; exact h45.out q (EqOwn.nf hq)
  have hput := T64.tab_put_wp (X := X) (s := s7.dec) (d := nLVEQ.d) (p := nLVEQ.p) (cap := 24) (v := (if Level.isEquiv (a.lvl x) (a.lvl y) = true then 1 else 0) + 1)
    hX hL hg7 k0 (by show DropOk s7.ffi relName; rw [f7]; exact hd.same h45.ffi)
  refine wp_seqS (wp_callC (N := s7.clock) (Nat.le_refl _) (fun _ => hput) ?_)
  rintro w8 s8 - ⟨g1, g2, g3⟩
  replace g1 : SameF s5.ffi s8.ffi := f7 ▸ g1
  replace g3 : ∀ q, ¬ EqOwn q → s8.mem q = s5.mem q := fun q hq => (g3 q hq).trans (congrFun m7 q)
  have hfin : LeqSt C a s2.mem s2.ffi s8 := by
    refine ⟨h45.ffi.trans g1, ⟨h45.rep.frame hD fun q hq => g3 q fun h => EqOwn.nf h hq, ⟨_, g2, fun k hk => ?_⟩⟩, fun q hq => ?_⟩
    · have hfs : ∀ k, T64.fset g (pair (nw x') (nw y')) (lo32 ((if Level.isEquiv (a.lvl x) (a.lvl y) = true then 1 else 0) + 1)) k =
        if k = pair (nw x') (nw y') then lo32 ((if Level.isEquiv (a.lvl x) (a.lvl y) = true then 1 else 0) + 1) else g k := fun _ => rfl
      rw [hfs] at hk ⊢
      by_cases e : k = pair (nw x') (nw y')
      · refine ⟨x', y', hx', hy', e, ?_⟩
        rw [ite_eq_left e, heq]
        split <;> decide
      · rw [ite_eq_right e] at hk ⊢
        exact hG k hk
    · exact (g3 q fun h => hq (.inr h)).trans (h45.out q fun h => hq (.inl h))
  exact wp_pure (wp_pure ⟨hfin, rfl⟩)

/-! ### Lists -/

theorem LsDen.len {a : Atoms} {V : List Level} {k : LsK} (h : LsDen a V k) : V.length = k.l.length := by
  rcases h with ⟨-, -, h⟩ | ⟨-, p, -, -, h⟩ <;> rw [h] <;> simp

theorem isEquivList_len : ∀ {us vs : List Level}, us.length ≠ vs.length → Level.isEquivList us vs = false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | u :: us, v :: vs, h => by
    rw [Level.isEquivList, isEquivList_len (us := us) (vs := vs) fun e => h (by simp [e]), Bool.and_false]

theorem isEquivList_refl : ∀ us : List Level, Level.isEquivList us us = true
  | [] => rfl
  | u :: us => by rw [Level.isEquivList, isEquiv_refl, isEquivList_refl us]; rfl

set_option maxHeartbeats 2000000 in
/-- **`lvs_eq`** is `Level.isEquivList`. -/
theorem lvs_eq_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s)
    {a : Atoms} {s : St σ} {x y : Nat} (hv : LvRep C s.mem a) (hl : LsRep C s.mem a) (hR : LeqRep C s.mem a) (hx : x < a.nls) (hy : y < a.nls)
    (hd : DropOk s.ffi relName) : wp (Nm.l_lvs_eq C (nw x) (nw y)) (fun r s' => LeqSt C a s.mem s.ffi s' ∧
      (r = 0 ↔ Level.isEquivList (a.lvls x) (a.lvls y) = false)) X s := by
  obtain ⟨r, P, hP, h26, hL, -⟩ := hl
  have hcap := hv.cap
  have st0 : LeqSt C a s.mem s.ffi s := ⟨SameF.refl _, hR, fun _ _ => rfl⟩
  show wp (Nm.s_lvs_eq C (nw x) (nw y)).1 _ _ _
  dsimp only [Nm.s_lvs_eq]
  refine wp_ite (fun c => wp_pure ⟨st0, ?_⟩) fun c => ?_
  · rw [(nw_eq (by omega) (by omega)).mp c, isEquivList_refl]
    exact ⟨fun e => absurd e (by decide), fun e => nomatch e⟩
  have rx := hL.rows x hx; have ry := hL.rows y hy
  have dx := hL.den x hx; have dy := hL.den y hy
  have ox := hL.room x hx; have oy := hL.room y hy
  generalize r x = kx at *
  generalize r y = ky at *
  have lx : kx.l.length < 2 ^ 32 := by omega
  have ly : ky.l.length < 2 ^ 32 := by omega
  refine wp_ev (a := nw kx.l.length) (by exact rx.w4) (wp_ev (a := nw ky.l.length) (by exact ry.w4) ?_)
  refine wp_ite (fun c => wp_pure ⟨st0, ?_⟩) fun c => ?_
  · rw [isEquivList_len (by rw [LsDen.len dx, LsDen.len dy]; exact fun e => c (by rw [e]))]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hlen : kx.l.length = ky.l.length := (nw_eq lx ly).mp (Decidable.not_not.mp c)
  refine wp_ev (a := bitN kx.nm) (by exact (rx.bytes (by omega)).2) (wp_ite (fun c1 => ?_) fun _ => wp_throw (hX1 _))
  refine wp_ev (a := bitN ky.nm) (by exact (ry.bytes (by omega)).2) (wp_ite (fun c2 => ?_) fun _ => wp_throw (hX1 _))
  have nx : kx.nm = false := by cases h : kx.nm with | false => rfl | true => rw [h] at c1; exact absurd c1 (by decide)
  have ny : ky.nm = false := by cases h : ky.nm with | false => rfl | true => rw [h] at c2; exact absurd c2 (by decide)
  obtain ⟨bx, vx⟩ : (∀ z ∈ kx.l, z < a.nl) ∧ a.lvls x = kx.l.map a.lvl := by
    rcases dx with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · rw [nx] at h1; exact nomatch h1
  obtain ⟨bY, vy⟩ : (∀ z ∈ ky.l, z < a.nl) ∧ a.lvls y = ky.l.map a.lvl := by
    rcases dy with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · rw [ny] at h1; exact nomatch h1
  have rowS : ∀ {s2 : St σ} {j : Nat} {k : LsK}, LsRow C s.mem a j k → j < 2 ^ 26 → k.off + k.l.length ≤ P → LeqSt C a s.mem s.ffi s2 → LsRow C s2.mem a j k :=
    fun {s2 j k} h h1 h2 h3 => h.frame h1 h2 (by omega) rfl fun b b1 b2 => ld32_congr b1 (h3.out _ (lsOwn_leq (.inr (.inl (by rw [align8_toNat]; omega)))))
  rw [vx, vy]
  refine wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ i, i ≤ kx.l.length ∧ vs = [nw i, nw kx.l.length, nw x, nw y] ∧ LeqSt C a s.mem s.ffi s2 ∧
    Level.isEquivList ((kx.l.drop i).map a.lvl) ((ky.l.drop i).map a.lvl) = Level.isEquivList (kx.l.map a.lvl) (ky.l.map a.lvl)) ?_ ⟨0, Nat.zero_le _, rfl, st0, rfl⟩))
  rintro vs s2 ⟨i, hi, rfl, st, he⟩
  have ci : nw i < nw kx.l.length ↔ i < kx.l.length := nw_lt (by omega) lx
  refine ⟨_, rfl, fun e => ?_, fun e => ?_⟩
  · have hi' : ¬ i < kx.l.length := fun hi' => by
      have : (if nw i < nw kx.l.length then (1 : W) else 0) = 0 := e
      rw [ite_eq_left (ci.mpr hi')] at this; exact absurd this (by decide)
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)] at he
    refine wp_pure ⟨st, ?_⟩
    rw [← he]
    exact ⟨fun e => absurd e (by decide), fun e => nomatch e⟩
  · have hi' : i < kx.l.length := Decidable.byContradiction fun hi' => e (by
      show (if nw i < nw kx.l.length then (1 : W) else 0) = 0
      rw [ite_eq_right fun q => hi' (ci.mp q)])
    have hi2 : i < ky.l.length := by omega
    have rx2 := rowS rx (by omega) ox st
    have ry2 := rowS ry (by omega) oy st
    rw [List.drop_eq_getElem_cons hi', List.drop_eq_getElem_cons hi2, List.map_cons, List.map_cons, Level.isEquivList] at he
    have adr : ∀ {o : Nat}, o + i < 2 ^ 32 → (92341796864 : W) + (nw o + nw i) <<< (2 : Nat) = LEA (o + i) := fun {o} h => by
      have : nw o + nw i = nw (o + i) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [nw, BitVec.toNat_ofNat]; omega
      rw [this]; rfl
    refine wp_ev (a := nw kx.off) (by exact rx2.w0) (wp_ev (a := nw kx.l[i]) ?_ (wp_ev (a := nw ky.off) (by exact ry2.w0) (wp_ev (a := nw ky.l[i]) ?_ ?_)))
    · show ld32 C s2.mem (92341796864 + (nw kx.off + nw i) <<< (2 : Nat)) = _
      rw [adr (by omega)]; exact (rx2.el i _ (List.getElem?_eq_getElem hi')).1
    · show ld32 C s2.mem (92341796864 + (nw ky.off + nw i) <<< (2 : Nat)) = _
      rw [adr (by omega)]; exact (ry2.el i _ (List.getElem?_eq_getElem hi2)).1
    refine wp_callC (N := s2.dec.clock) (Nat.le_refl _) (fun _ => by
      show wp (Fd C Nm.prog (nm [108, 118, 95, 101, 113]) [nw kx.l[i], nw ky.l[i]]) _ _ _
      rw [Fd_lv_eq hctx]
      exact lv_eq_wp (s := s2.dec.dec) hctx hD hX (hv.frame hD fun q hq => st.out q (lvOwn_leq hq)) st.rep (bx _ (List.getElem_mem hi')) (bY _ (List.getElem_mem hi2))
        (hd.same st.ffi)) ?_
    rintro w s3 - ⟨h3, rfl⟩
    have st3 : LeqSt C a s.mem s.ffi s3 := st.trans h3
    cases hq : Level.isEquiv (a.lvl kx.l[i]) (a.lvl ky.l[i]) with
    | false =>
      refine wp_ite (fun _ => wp_pure ⟨st3, fun _ => ?_, fun _ => rfl⟩) fun c => absurd rfl c
      rw [← he, hq]; rfl
    | true =>
      refine wp_ite (fun c => absurd (show (1 : W) = 0 from c) (by decide)) fun _ => wp_pure ⟨i + 1, hi', ?_, st3, ?_⟩
      · show [nw i + 1, _, _, _] = _
        rw [nw_succ]
      · rw [← he, hq, Bool.true_and]
end
end ConPanqueque.Lift.Nf
#print axioms ConPanqueque.Lift.Nf.lv_eq_wp
#print axioms ConPanqueque.Lift.Nf.lvs_eq_wp
