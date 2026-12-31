import ConPanqueque.Lift.Checker.BkFt

/-!
# the state of the positivity walk

`Kx.Wks`: the arrays of `NestState` (accepted keys, keys in progress, normal forms), the top of the hole records and the
placeholders.  `Kx.Frm`: the hole records of the frames `prog`.  `WkZ t`: what the walk writes, with the records from `t` on.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State Atoms)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **What the walk writes**: its cells, the three arrays, the hole records from `t` on. -/
def WkZ (t : Nat) (q : W) : Prop := q = 292057776688 ∨ (292057776384 ≤ q.toNat ∧ q.toNat < 292057776416) ∨ q = 292057776432 ∨ q = 292057776440 ∨ (293131517952 ≤ q.toNat ∧ q.toNat < 293232181248) ∨
  (293265735680 ≤ q.toNat ∧ t ≤ q.toNat ∧ q.toNat < 293332844544)

theorem WkZ.mono {t t' : Nat} (h : t' ≤ t) {q : W} (hq : WkZ t q) : WkZ t' q := by
  unfold WkZ at hq ⊢
  rcases hq with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨h.1, by omega, h.2.2⟩))))

theorem WkZ.num {t : Nat} {q : W} (h : WkZ t q) : q.toNat = 292057776688 ∨ (292057776384 ≤ q.toNat ∧ q.toNat < 292057776416) ∨ q.toNat = 292057776432 ∨ q.toNat = 292057776440 ∨ (293131517952 ≤ q.toNat ∧ q.toNat < 293232181248) ∨
    (293265735680 ≤ q.toNat ∧ t ≤ q.toNat ∧ q.toNat < 293332844544) := by
  unfold WkZ at h
  rcases h with rfl | h | rfl | rfl | h | h
  · exact .inl rfl
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

theorem WkZ.qs {t : Nat} {q : W} (h : QsW q) : WkZ t q := .inl h

/-- The rest of the block's state is not touched. -/
theorem WkZ.phw {t : Nat} {q : W} (h : WkZ t q) : ¬ PhC q ∧ ¬ ImW q ∧ ¬ TbA q ∧ ¬ MpC q := by
  have h := (h.mono (Nat.zero_le t)).num
  have e : ∀ {a b : W}, a = b → a.toNat = b.toNat := fun h => congrArg _ h
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · unfold PhC TbC LpZ ElZ TlC at a
    rcases a with (a | a | a | a | a) | (a | a | a | a) | (a | a | a) | (a | a) | a | a | a <;> (rw [a] at h; revert h; decide)
  · have := ownIm a; omega
  · unfold TbA at a; omega
  · unfold MpC MpA at a
    rcases a with (a | a) | a | a <;> (rw [a] at h; revert h; decide)

theorem WkZ.nc {t : Nat} {q : W} (h : WkZ t q) : ¬ NcZ q := by
  have h := (h.mono (Nat.zero_le t)).num
  intro a; unfold NcZ at a
  rcases a with a | a | a | a <;> (rw [a] at h; revert h; decide)

/-- The two cells of the placeholders. -/
def PhZ (q : W) : Prop := q = 292057776432 ∨ q = 292057776440

theorem PhZ.wk {t : Nat} {q : W} (h : PhZ q) : WkZ t q := h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h)))

/-- The address of a normal form. -/
def nfA (i : Nat) : W := 293198626816 + nw i <<< (5 : Nat)

theorem nfA_nat {i : Nat} (hi : i < 2 ^ 27) : (nfA i).toNat = 293198626816 + 32 * i := by
  unfold nfA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (293198626816 : W).toNat = 293198626816 from rfl]; omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

theorem nestPhs_len (n : Nat) : (nestPhs n).length = n := by simp [nestPhs]

/-- An array of `n` half words at `p` has no part in `H`: the arrays that a frame of the walk still writes. -/
def Avd (H : Nat → Prop) (p n : Nat) : Prop := ∀ a, p ≤ a → a < p + 4 * n → ¬ H a

theorem Avd.mono {H H' : Nat → Prop} {p n : Nat} (h : Avd H p n) (hh : ∀ a, H' a → H a) : Avd H' p n := fun a a1 a2 a3 => h a a1 a2 (hh a a3)

/-- **A recorded constructor**: the name, the levels, the parameters (an array and one node), the type. -/
def Kx.NfAt (x : Kx V G g0 s) (H : Nat → Prop) (p : W) (k : NestCtorNf) : Prop :=
  ∃ c u n t d : W, ld32 C s.mem p = some c ∧ x.Nm c k.ctor ∧ ld32 C s.mem (p + 4) = some u ∧ x.Lz u k.lvls ∧ (Avd H (s.mem (p + 8)).toNat k.ds.length ∧ x.Ts (s.mem (p + 8)) k.ds) ∧
    (ld32 C s.mem (p + 16) = some n ∧ n = nw k.ds.length ∧ k.ds.length < 2 ^ 32) ∧ ld32 C s.mem (p + 20) = some t ∧ x.D t k.ty ∧ ld32 C s.mem (p + 24) = some d

/-- **The placeholders made so far.** -/
def Kx.Phl (x : Kx V G g0 s) (H : Nat → Prop) : Prop := ∃ (a : W) (n : Nat), s.mem 292057776432 = a ∧ s.mem 292057776440 = nw n ∧ n < 2 ^ 31 ∧ x.Ts a (nestPhs n) ∧ Avd H a.toNat n

/-- **The state of the walk**: the keys in progress are those of the list `l`; the hole records end at `t`. -/
structure Kx.Wks (x : Kx V G g0 s) (H : Nat → Prop) (st : NestState) (l : List NestKey) (t : Nat) : Prop where
  kc : s.mem 292057776384 = nw st.keys.size
  kl : st.keys.size ≤ 2 ^ 20
  ky : x.Keys 293131517952 st.keys.toList
  ac : s.mem 292057776392 = nw l.length
  al : l.length ≤ 2 ^ 20
  ak : x.Keys 293165072384 l
  am : ∀ k, k ∈ st.active ↔ k ∈ l
  nc : s.mem 292057776400 = nw st.ctorNfs.size
  nl : st.ctorNfs.size ≤ 2 ^ 20
  nf : ∀ i (h : i < st.ctorNfs.size), x.NfAt H (nfA i) st.ctorNfs[i]
  tc : s.mem 292057776408 = nw t
  t8 : t % 32 = 0
  tr : 293265735680 ≤ t ∧ t < 293332844544
  ph : x.Phl H

/-- **The hole records of the frames** `prog`, the oldest first, at `pp`. -/
structure Kx.Frm (x : Kx V G g0 s) (ctx : NestCtx) (pp : W) (prog : List NestHole) (t : Nat) : Prop where
  lo : 293265735680 ≤ pp.toNat
  tp : pp.toNat + 32 * prog.length = t
  t8 : t % 32 = 0
  hi : t < 293332844544
  ni : ∀ i (h : i < prog.reverse.length), ld32 C s.mem (pp + nw i <<< (5 : Nat) + 20) = some (nw prog.reverse[i].nIdx) ∧ prog.reverse[i].nIdx < 2 ^ 32
  im : x.Him ctx.nP ctx.names.length pp prog.length (nestHoleImg ctx prog)

/-! ### Later -/

theorem Kx.Le.lz {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {w : W} {us : List Level} (hd : x.Lz w us) : y.Lz w us := by
  obtain ⟨j, h1, h2, h3⟩ := hd
  exact ⟨j, h1, (h.q.ls j h2).1, (h.q.ls j h2).2.trans h3⟩

/-- Words that stay. -/
theorem Kx.Le.half {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {a : W} (h4 : a.toNat % 4 = 0) (hp : 292058824704 ≤ a.toNat ∧ a.toNat < 295279001600 ∨ 292057776128 ≤ a.toNat ∧ a.toNat < 292057776696) (hZ : ∀ q, Z q → ¬ (q.toNat ≤ a.toNat ∧ a.toNat < q.toNat + 8)) : ld32 C s'.mem a = ld32 C s.mem a := by
  have := align8_toNat a
  exact ld32_congr h4 (h.ps _ (by unfold Pst; omega) fun q => hZ _ q (by omega))

theorem Kx.KeyAt.keep {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (hl : x.Le k Z y) {p : W} {ky : NestKey} (h : x.KeyAt p ky) (e : ∀ o : W, o = 0 ∨ o = 4 ∨ o = 8 → ld32 C s'.mem (p + o) = ld32 C s.mem (p + o)) : y.KeyAt p ky := by
  obtain ⟨c, u, d, a1, a2, a3, a4, a5, a6⟩ := h
  have e0 := e 0 (.inl rfl)
  rw [show p + 0 = p from BitVec.add_zero p] at e0
  exact ⟨c, u, d, e0.trans a1, hl.nm a2, (e 4 (.inr (.inl rfl))).trans a3, hl.lz a4, (e 8 (.inr (.inr rfl))).trans a5, hl.den a6⟩

/-- **What a frame may write in the arena**: its own arrays, in `H`. -/
def Kx.Frd (H : Nat → Prop) (x : Kx V G g0 s) (s' : St σ) : Prop := ∀ a : W, a.toNat % 4 = 0 → 283467841536 ≤ a.toNat → a.toNat < x.top → ¬ H a.toNat → ld32 C s'.mem a = ld32 C s.mem a

theorem Kx.Le.frd {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) : x.Frd H s' := fun a a4 a1 a2 _ => by
  have := align8_toNat a; have := x.th; have := x.t8
  exact ld32_congr a4 (hl.ar _ (by unfold Arn; omega) (by omega))

theorem Kx.Frd.ts {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} (h : x.Frd H s') {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {p : W} {ts : List Expr} (hd : x.Ts p ts) (ha : Avd H p.toNat ts.length) : y.Ts p ts := by
  obtain ⟨ws, h1, h2⟩ := hd
  refine ⟨ws, fun j hj => ?_, hl.dens h2⟩
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h1 j hj
  have hx := x.th
  have e := ad4_toNat (p := p) (i := j) (by omega)
  have l := h2.1
  exact ⟨⟨a1, a2, Nat.le_trans a3 hl.top⟩, (h _ (by omega) (by omega) (by omega) (ha _ (by omega) (by omega))).trans a4⟩

/-- A recorded constructor stays. -/
theorem Kx.NfAt.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) {H : Nat → Prop} (hF : x.Frd H s') {p : W} {c : NestCtorNf} (h : x.NfAt H p c)
    (e : ∀ o : W, o.toNat < 32 → o.toNat % 4 = 0 → ld32 C s'.mem (p + o) = ld32 C s.mem (p + o)) (m8 : s'.mem (p + 8) = s.mem (p + 8)) : y.NfAt H p c := by
  obtain ⟨c, u, n, t, d, a1, a2, a3, a4, ⟨a5, a6⟩, ⟨a7, a8⟩, a9, a10, a11⟩ := h
  have w0 := e 0 (by decide) (by decide)
  rw [show p + 0 = p from BitVec.add_zero _] at w0
  exact ⟨c, u, n, t, d, w0.trans a1, hl.nm a2, (e 4 (by decide) (by decide)).trans a3, hl.lz a4, by rw [m8]; exact ⟨a5, hF.ts hl a6 a5⟩, ⟨(e 16 (by decide) (by decide)).trans a7, a8⟩, (e 20 (by decide) (by decide)).trans a9, hl.den a10, (e 24 (by decide) (by decide)).trans a11⟩

/-- **The state of the walk stays** but for the recorded constructors. -/
theorem Kx.Wks.moveN {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y)
    (hZ : ∀ q, Z q → ¬ ((292057776384 ≤ q.toNat ∧ q.toNat < 292057776400) ∨ (292057776408 ≤ q.toNat ∧ q.toNat < 292057776416) ∨ (293131517952 ≤ q.toNat ∧ q.toNat < 293198626816))) {A : Array NestCtorNf} (nc : s'.mem 292057776400 = nw A.size) (nl : A.size ≤ 2 ^ 20)
    (nf : ∀ i (h : i < A.size), y.NfAt H (nfA i) A[i]) (hp : y.Phl H) : y.Wks H { st with ctorNfs := A } l t := by
  have cel : ∀ q : W, (292057776384 ≤ q.toNat ∧ q.toNat < 292057776400) ∨ (292057776408 ≤ q.toNat ∧ q.toNat < 292057776416) → s'.mem q = s.mem q := fun q hq => hl.ps q (by unfold Pst; omega) fun z => hZ q z (by omega)
  have arr : ∀ a : W, a.toNat % 4 = 0 → 293131517952 ≤ a.toNat → a.toNat < 293198626816 → ld32 C s'.mem a = ld32 C s.mem a := fun a a4 a1 a2 => by
    have := align8_toNat a
    exact ld32_congr a4 (hl.ps _ (by unfold Pst; omega) fun z => hZ _ z (by omega))
  have key : ∀ {B : W} {ks : List NestKey}, 293131517952 ≤ B.toNat → B.toNat % 16 = 0 → B.toNat + 16 * ks.length ≤ 293198626816 → x.Keys B ks → y.Keys B ks := fun {B ks} b1 b2 b3 hy i hi => by
    have e := kyA_nat (b := B) (i := i) (by omega) (by omega)
    refine (hy i hi).keep hl fun o ho => ?_
    have eo : (kyA B i + o).toNat = B.toNat + 16 * i + o.toNat ∧ o.toNat ≤ 8 ∧ o.toNat % 4 = 0 := by
      have : o.toNat ≤ 8 ∧ o.toNat % 4 = 0 := by rcases ho with rfl | rfl | rfl <;> decide
      rw [BitVec.toNat_add, e]; omega
    exact arr _ (by omega) (by omega) (by omega)
  exact ⟨(cel _ (by decide)).trans h.kc, h.kl, key (by decide) (by decide) (by have := h.kl; show _ + 16 * st.keys.toList.length ≤ _; rw [Array.length_toList, show (293131517952 : W).toNat = 293131517952 from rfl]; omega) h.ky, (cel _ (by decide)).trans h.ac, h.al,
    key (by decide) (by decide) (by have := h.al; rw [show (293165072384 : W).toNat = 293165072384 from rfl]; omega) h.ak, h.am, nc, nl, nf, (cel _ (by decide)).trans h.tc, h.t8, h.tr, hp⟩

/-- **The state of the walk stays** where its words do; the placeholders are given. -/
theorem Kx.Wks.moveF {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hF : x.Frd H s') (hZ : ∀ q, Z q → ¬ WkZ t q ∨ q = 292057776688 ∨ q = 292057776432 ∨ q = 292057776440 ∨ 293265735680 ≤ q.toNat)
    (hp : y.Phl H) : y.Wks H st l t := by
  have nz : ∀ q : W, Pst q → ((292057776384 ≤ q.toNat ∧ q.toNat < 292057776416) ∨ (293131517952 ≤ q.toNat ∧ q.toNat < 293232181248)) → s'.mem q = s.mem q := fun q hp hq => hl.ps q hp fun z => by
    rcases hZ q z with h | h | h | h | h
    · exact h (hq.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (.inr (.inl h)))))
    · subst h; revert hq; decide
    · subst h; revert hq; decide
    · subst h; revert hq; decide
    · omega
  have hn := h.nl
  refine h.moveN hl (fun q z hq => ?_) ((nz _ (by unfold Pst; decide) (.inl (by decide))).trans h.nc) h.nl (fun i hi => ?_) hp
  · rcases hZ q z with h | h | h | h | h
    · exact h (by unfold WkZ; omega)
    · subst h; revert hq; decide
    · subst h; revert hq; decide
    · subst h; revert hq; decide
    · omega
  have e := nfA_nat (i := i) (by omega)
  have e8 : (nfA i + 8).toNat = 293198626816 + 32 * i + 8 := by rw [BitVec.toNat_add, e, show (8 : W).toNat = 8 from rfl]; omega
  refine (h.nf i hi).keep hl hF (fun o o1 o2 => ?_) (nz _ (by unfold Pst; omega) (.inr (by omega)))
  have eo : (nfA i + o).toNat = 293198626816 + 32 * i + o.toNat := by rw [BitVec.toNat_add, e]; omega
  have := align8_toNat (nfA i + o)
  exact ld32_congr (by omega) (nz _ (by unfold Pst; omega) (.inr (by omega)))

theorem Kx.Wks.moveP {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → ¬ WkZ t q ∨ q = 292057776688 ∨ q = 292057776432 ∨ q = 292057776440 ∨ 293265735680 ≤ q.toNat)
    (hp : y.Phl H) : y.Wks H st l t := h.moveF hl (hl.frd hk) hZ hp

/-- **The state of the walk stays** when a frame writes its own arrays. -/
theorem Kx.Wks.moveA {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) {k : Nat} (hl : x.Le k NoW y) (hF : x.Frd H s') : y.Wks H st l t := by
  refine h.moveF hl hF (fun q z => z.elim) ?_
  obtain ⟨a, n, p1, p2, p3, p4, p5⟩ := h.ph
  exact ⟨a, n, (hl.ps _ (by unfold Pst; decide) id).trans p1, (hl.ps _ (by unfold Pst; decide) id).trans p2, p3, hF.ts hl p4 (by rw [nestPhs_len]; exact p5), p5⟩

/-- Fewer places to avoid. -/
theorem Kx.Wks.weak {x : Kx V G g0 s} {H H' : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) (hh : ∀ a, H' a → H a) : x.Wks H' st l t := by
  obtain ⟨a, n, p1, p2, p3, p4, p5⟩ := h.ph
  refine { h with nf := fun i hi => ?_, ph := ⟨a, n, p1, p2, p3, p4, p5.mono hh⟩ }
  obtain ⟨c, u, n, t, d, a1, a2, a3, a4, ⟨a5, a6⟩, r⟩ := h.nf i hi
  exact ⟨c, u, n, t, d, a1, a2, a3, a4, ⟨a5.mono hh, a6⟩, r⟩

/-- **More places to avoid**: at or above the top. -/
theorem Kx.Wks.more {x : Kx V G g0 s} {H H' : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) (hh : ∀ a, H' a → H a ∨ x.top ≤ a) : x.Wks H' st l t := by
  have up : ∀ {p : W} {ts : List Expr}, x.Ts p ts → Avd H p.toNat ts.length → Avd H' p.toNat ts.length := fun {p ts} ⟨ws, h1, h2⟩ ha a a1 a2 a3 => by
    have l := h2.1
    have := (h1 0 (by omega)).1.2.2
    exact (hh a a3).elim (ha a a1 a2) fun q => by omega
  obtain ⟨a, n, p1, p2, p3, p4, p5⟩ := h.ph
  refine { h with nf := fun i hi => ?_, ph := ⟨a, n, p1, p2, p3, p4, by have := up p4 (by rw [nestPhs_len]; exact p5); rwa [nestPhs_len] at this⟩ }
  obtain ⟨c, u, n, t, d, a1, a2, a3, a4, ⟨a5, a6⟩, r⟩ := h.nf i hi
  exact ⟨c, u, n, t, d, a1, a2, a3, a4, ⟨up a6 a5, a6⟩, r⟩

/-- **The state of the walk stays** where its words do. -/
theorem Kx.Wks.move {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → ¬ WkZ t q ∨ q = 292057776688 ∨ 293265735680 ≤ q.toNat) : y.Wks H st l t := by
  refine h.moveP hl hk (fun q z => (hZ q z).imp_right fun h => h.imp_right fun h => .inr (.inr h)) ?_
  obtain ⟨a, n, p1, p2, p3, p4, p5⟩ := h.ph
  have c : ∀ q : W, PhZ q → s'.mem q = s.mem q := fun q hq => hl.ps q (by rcases hq with rfl | rfl <;> (unfold Pst; decide)) fun z => by
    rcases hZ q z with h | h | h
    · exact h hq.wk
    · rcases hq with rfl | rfl <;> revert h <;> decide
    · rcases hq with rfl | rfl <;> revert h <;> decide
  exact ⟨a, n, (c _ (.inl rfl)).trans p1, (c _ (.inr rfl)).trans p2, p3, hl.ts p4 hk, p5⟩

theorem Kx.Wks.phl {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) (hZ : ∀ q, Z q → PhZ q) (hp : y.Phl H) : y.Wks H st l t :=
  h.moveP hl hk (fun q z => (hZ q z).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h)))) hp

theorem Kx.Wks.no {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) {k : Nat} (hl : x.Le k NoW y) (hk : x.top ≤ k) : y.Wks H st l t := h.move hl hk fun _ q => q.elim

theorem Kx.Wks.qs {x : Kx V G g0 s} {y : Kx V G g0 s'} {H : Nat → Prop} {st : NestState} {l : List NestKey} {t : Nat} (h : x.Wks H st l t) {k : Nat} (hl : x.Le k QsW y) (hk : x.top ≤ k) : y.Wks H st l t := h.move hl hk fun _ q => .inr (.inl q)

theorem recA_nat {pp o : W} {i : Nat} (hi : i < 2 ^ 27) (hp : pp.toNat < 2 ^ 39) (ho : o.toNat < 32) : (pp + nw i <<< (5 : Nat) + o).toNat = pp.toNat + 32 * i + o.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega

/-- **The hole records stay** below `t`. -/
theorem Kx.Frm.le {x : Kx V G g0 s} {y : Kx V G g0 s'} {ctx : NestCtx} {pp : W} {prog : List NestHole} {t : Nat} (h : x.Frm ctx pp prog t) {k : Nat} (hl : x.Le k (WkZ t) y) (hk : x.top ≤ k) : y.Frm ctx pp prog t := by
  have h1 := h.lo; have h2 := h.tp; have h3 := h.hi; have h4 := h.t8
  refine ⟨h.lo, h.tp, h.t8, h.hi, fun i hi => ?_, hl.him (fun q hq => ?_) h.im hk⟩
  · have hi' : i < prog.length := by rwa [List.length_reverse] at hi
    have e := recA_nat (pp := pp) (o := 20) (i := i) (by omega) (by omega) (by decide)
    rw [show (20 : W).toNat = 20 from rfl] at e
    refine ⟨(hl.half (by omega) (by omega) fun q hq => ?_).trans (h.ni i hi).1, (h.ni i hi).2⟩
    have := hq.num; omega
  · have := hq.num; omega

theorem Kx.Frm.no {x : Kx V G g0 s} {y : Kx V G g0 s'} {ctx : NestCtx} {pp : W} {prog : List NestHole} {t : Nat} (h : x.Frm ctx pp prog t) {k : Nat} (hl : x.Le k NoW y) (hk : x.top ≤ k) : y.Frm ctx pp prog t := h.le (hl.mono (Nat.le_refl _) fun _ q => q.elim) hk
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Wks.move
#print axioms ConPanqueque.Lift.Front.Kx.Frm.le
