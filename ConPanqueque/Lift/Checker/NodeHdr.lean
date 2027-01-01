import ConPanqueque.NM.L2.Install
import ConPanqueque.Lift.Checker.NodeScan
import ConPanqueque.NM.Core

/-!
# the syntactic tests on a record

`pk_const_syn` tests the type of a record, `pk_term_syn` its value.  **`term_syn_wp`**: the answer `0` gives `valueB`; **`const_syn_wp`**: if the call returns, `headerB`
holds, for a name that is none of the watched ones (the names con-leche treats specially).  Both leave the nodes alone but for `NF_OK`, and write only the cells of the
walks and two scratch tables (`ChkStep`).
-/

namespace ConPanqueque.Lift.T64
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift ConPanqueque.Lift.Memo ConPanqueque.Lift.Model

/-- A table is its own words. -/
theorem Map64.congr {C : Ctx} {m m' : W → W} {d p : W} {cap : Nat} {f : W → W} (hL : Lay C d p cap) (h : Map64 C m d p cap f)
    (e : ∀ a, Own d p cap a → m' a = m a) : Map64 C m' d p cap f := by
  obtain ⟨ib, b, nb, bits, slots, r, h1, h2⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := r.sides.facts hL
  have hp : 2 ^ bits ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) r.le
  have hfit := hL.fits; have hdf := hL.d_fits
  have dd : ∀ o : Nat, o < 64 → m' (d + BitVec.ofNat 64 o) = m (d + BitVec.ofNat 64 o) := fun o ho =>
    e _ (.inl (by rw [addK d o (by omega)]; omega))
  have sb : ∀ j, j < 2 ^ cap → m' (s16 b j) = m (s16 b j) := fun j hj => e _ (.inr (by rw [s16_toNat (n := 2 ^ cap) (by omega) (by omega)]; omega))
  have sn : ∀ j, j < 2 ^ cap → m' (s16 nb j) = m (s16 nb j) := fun j hj => e _ (.inr (by rw [s16_toNat (n := 2 ^ cap) (by omega) (by omega)]; omega))
  have sv : ∀ j, j < 2 ^ cap → m' (s16 b j + 8) = m (s16 b j + 8) := fun j hj => e _ (.inr (by
    have := s16_toNat (b := b) (j := j) (n := 2 ^ cap) (by omega) (by omega)
    have e8 : (s16 b j + 8).toNat = (s16 b j).toNat + 8 := addK (s16 b j) 8 (by omega)
    rw [e8]; omega))
  have lt : ∀ {j o}, slots[j]? = some o → j < 2 ^ cap := fun {j o} h => by have := (List.getElem?_eq_some_iff.1 h).1; rw [r.len] at this; omega
  refine ⟨ib, b, nb, bits, slots, { r with
    d0 := ?_, d1 := (dd 8 (by decide)).trans r.d1, d2 := (dd 16 (by decide)).trans r.d2, d3 := (dd 24 (by decide)).trans r.d3, d4 := (dd 32 (by decide)).trans r.d4,
    d5 := (dd 40 (by decide)).trans r.d5, d6 := (dd 48 (by decide)).trans r.d6, d7 := (dd 56 (by decide)).trans r.d7,
    key := fun j o h => (sb j (lt h)).trans (r.key j o h), val := fun j x h => by rw [sv j (lt h)]; exact r.val j x h,
    z1 := fun j h h' => (sb j h').trans (r.z1 j h h'), z2 := fun j h => (sn j h).trans (r.z2 j h) }, h1, h2⟩
  exact (e d (.inl (by omega))).trans r.d0

end ConPanqueque.Lift.T64

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-! ### What the tests write -/

/-- The words of the two scratch tables. -/
def TabZ (q : W) : Prop := T64.Own rwD rwP 26 q ∨ T64.Own pnD pnP 22 q

theorem TabZ.num {q : W} (h : TabZ q) : (68719483072 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (68719483712 ≤ q.toNat ∧ q.toNat < 68719483776) ∨ 179048546304 ≤ q.toNat := by
  rcases h with h | h
  · have := rwOwn_num h; omega
  · have := pnOwn_num h; omega

/-- **What the tests do to the memory.** -/
def ChkStep (m m' : W → W) : Prop := ∀ q, ¬ DepC q → ¬ TabZ q →
  m' q = m q ∨ (2 ^ 31 ≤ q.toNat ∧ q.toNat < 4026531840 ∧ q.toNat % 16 = 8 ∧ m' q = m q ||| okB)

theorem ChkStep.refl (m : W → W) : ChkStep m m := fun _ _ _ => .inl rfl

theorem OkStep.chk {m m' : W → W} (h : OkStep m m') : ChkStep m m' := fun q hq _ => h q hq

theorem ChkStep.tab {m m' : W → W} (h : ∀ q, ¬ TabZ q → m' q = m q) : ChkStep m m' := fun q _ hq => .inl (h q hq)

theorem ChkStep.trans {m m' m'' : W → W} (h : ChkStep m m') (k : ChkStep m' m'') : ChkStep m m'' := fun q hq hz => by
  rcases h q hq hz with h | ⟨a, b, c, h⟩ <;> rcases k q hq hz with k | ⟨a', b', c', k⟩
  · exact .inl (k.trans h)
  · exact .inr ⟨a', b', c', by rw [k, h]⟩
  · exact .inr ⟨a, b, c, by rw [k, h]⟩
  · exact .inr ⟨a, b, c, by rw [k, h, or_okB_idem]⟩

theorem ChkStep.out {m m' : W → W} (h : ChkStep m m') {q : W} (h1 : 68719483776 ≤ q.toNat) (h2 : q.toNat < 179048546304) (h3 : ¬ OkT q) : m' q = m q := by
  rcases h q (fun hc => by have := hc.num; unfold OkT at h3; omega) (fun hz => by have := hz.num; omega) with h | ⟨a, b, c, -⟩
  · exact h
  · omega

/-- The part of the step below `2^36`. -/
theorem ChkStep.mid {m m' : W → W} (h : ChkStep m m') : ∃ n : W → W, OkStep m n ∧ ∀ q : W, q.toNat < 2 ^ 36 → n q = m' q := by
  refine ⟨fun q => if q.toNat < 2 ^ 36 then m' q else m q, fun q hq => ?_, fun q hq => ite_eq_left hq⟩
  by_cases e : q.toNat < 2 ^ 36
  · simp only [ite_eq_left e]
    exact h q hq fun hz => by have := hz.num; omega
  · exact .inl (ite_eq_right e)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {B : Nat} {env : Env}

theorem Den.chk (hD : DomAll C) {m m' : W → W} (h : ChkStep m m') {N : W} {t : Expr} : Den C m' A B N t ↔ Den C m A B N t := by
  obtain ⟨n, h1, h2⟩ := h.mid
  exact ⟨fun hd => (hd.low h2).back hD h1, fun hd => (hd.step hD h1).low fun q hq => (h2 q hq).symm⟩

/-- `NF_FV` marks the nodes with a free variable below. -/
def FvC (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) : Prop := ∀ N t, Den C m A B N t → ∀ v, ld8 C m (N + 13) = some v → (v &&& 4 = 0 ↔ t.hasFvar = false)

/-- **The front end's memory, as the tests need it.** -/
structure FrS (C : Ctx) (m : W → W) (A : Atoms) (B : Nat) (env : Env) : Prop where
  dep : DepS C m A B env
  rng : RngC C m A B
  par : ParC C m A B
  fv : FvC C m A B
  memo : T64.Map64 C m rwD rwP 26 fun _ => 0
  pn : PnT C m

/-- Words of the front end's stores. -/
theorem IdA.chk {m m' : W → W} (h : ChkStep m m') {p : W} {L : List W} (hL : IdA C m p L) (h4 : p.toNat % 4 = 0) (h1 : 68719483776 ≤ p.toNat)
    (h2 : p.toNat + 4 * L.length ≤ 179048546304) (h3 : 120393302016 ≤ p.toNat) : IdA C m' p L := by
  refine ⟨hL.1, fun i hi => ?_⟩
  have := ad4_toNat (p := p) (i := i) (by omega)
  exact (ld32_congr (by omega) (h.out (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega) (by unfold OkT; rw [align8_toNat]; omega))).trans (hL.2 i hi)

theorem ParC.chk (hD : DomAll C) {m m' : W → W} (h : ChkStep m m') (hB : B ≤ 4026531840) (hP : ParC C m A B) : ParC C m' A B := by
  intro N t hd
  obtain ⟨_, _, _, _, r, -⟩ := hd.view
  have hN := r.hi; have hN' := r.bd; have h16 := r.al
  obtain ⟨v, h1, h0, h2, h3⟩ := hP N t ((Den.chk hD h).1 hd)
  have cg : ∀ {q w : W}, q.toNat % 4 = 0 → 68719483784 ≤ q.toNat → q.toNat < 179048546304 → (q.toNat < 120259084288 ∨ 120393302016 ≤ q.toNat) → ld32 C m q = some w → ld32 C m' q = some w := fun h4 a b c e =>
    (ld32_congr h4 (h.out (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega) (by unfold OkT; rw [align8_toNat]; omega))).trans e
  have e1 : (118648471552 + N >>> (2 : Nat) : W).toNat = 118648471552 + N.toNat / 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (118648471552 : W).toNat = 118648471552 from rfl]; omega
  have hv := ld32_lt (by omega) h1
  refine ⟨v, cg (by omega) (by omega) (by omega) (by omega) h1, h0, h2, fun q => ?_⟩
  obtain ⟨o, n, L, g1, g2, g3, g6, g4, g5⟩ := h3 q
  have e2 : (123480309760 + v <<< (3 : Nat) : W).toNat = 123480309760 + 8 * v.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (123480309760 : W).toNat = 123480309760 from rfl]; omega
  have e3 : (123480309760 + v <<< (3 : Nat) + 4 : W).toNat = 123480309760 + 8 * v.toNat + 4 := by
    rw [BitVec.toNat_add, e2, show (4 : W).toNat = 4 from rfl]; omega
  have ho := ld32_lt (by omega) g1; have hn := ld32_lt (by omega) g2
  have e4 : (123481358336 + o <<< (2 : Nat) : W).toNat = 123481358336 + 4 * o.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (123481358336 : W).toNat = 123481358336 from rfl]; omega
  exact ⟨o, n, L, cg (by omega) (by omega) (by omega) (by omega) g1, cg (by omega) (by omega) (by omega) (by omega) g2, g3, g6, g4.chk h (by omega) (by omega) (by omega) (by omega), g5⟩

/-- The second word of a row after the step. -/
theorem ChkStep.w1 {m m' : W → W} (h : ChkStep m m') {N : W} (h2 : N.toNat < 2 ^ 32) : m' (w1A N) = m (w1A N) ∨ m' (w1A N) = m (w1A N) ||| okB := by
  have e := w1A_toNat h2
  rcases h (w1A N) (fun hc => by have := hc.num; omega) (fun hz => by have := hz.num; omega) with h | ⟨-, -, -, h⟩
  · exact .inl h
  · exact .inr h

theorem RngC.chk (hD : DomAll C) {m m' : W → W} (h : ChkStep m m') (hR : RngC C m A B) : RngC C m' A B := by
  intro N t hd w hw
  obtain ⟨_, _, _, _, r, -⟩ := hd.view
  have dw := (dom_w1 hD r.lo r.hi r.al).1
  obtain ⟨-, -, -, a1, -⟩ := row_rd (C := C) m' r.hi r.al dw
  obtain ⟨-, -, -, a2, -⟩ := row_rd (C := C) m r.hi r.al dw
  have := hR N t ((Den.chk hD h).1 hd) _ a2
  have e : w >>> (16 : Nat) = BitVec.ofNat 64 ((m (w1A N)).toNat / 2 ^ 32) >>> (16 : Nat) := by
    rw [Option.some.inj (hw.symm.trans a1)]
    rcases h.w1 r.hi with e | e <;> rw [e]
    have := (okB_parts (m (w1A N))).2.1
    have b1 := (m (w1A N)).isLt; have b2 := (m (w1A N) ||| okB).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  rw [e]; exact this

theorem FvC.chk (hD : DomAll C) {m m' : W → W} (h : ChkStep m m') (hF : FvC C m A B) : FvC C m' A B := by
  intro N t hd v hv
  obtain ⟨_, _, _, _, r, -⟩ := hd.view
  have dw := (dom_w1 hD r.lo r.hi r.al).1
  obtain ⟨-, a1, -⟩ := row_rd (C := C) m' r.hi r.al dw
  obtain ⟨-, a2, -⟩ := row_rd (C := C) m r.hi r.al dw
  refine Iff.trans ?_ (hF N t ((Den.chk hD h).1 hd) _ a2)
  rw [Option.some.inj (hv.symm.trans a1)]
  have key : ∀ x : W, BitVec.ofNat 64 (x.toNat / 2 ^ 40 % 256) &&& 4 = 0 ↔ x.toNat / 2 ^ 42 % 2 = 0 := fun x => by
    have e : (4 : W) = BitVec.twoPow 64 2 := by decide
    rw [e, BitVec.and_twoPow]
    have : (BitVec.ofNat 64 (x.toNat / 2 ^ 40 % 256)).getLsbD 2 = decide (x.toNat / 2 ^ 42 % 2 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, BitVec.toNat_ofNat]
      congr 1; apply propext; omega
    rw [this]
    by_cases q : x.toNat / 2 ^ 42 % 2 = 1
    · rw [decide_eq_true q, ite_eq_left rfl]; exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · rw [decide_eq_false q, ite_eq_right (by decide)]; exact ⟨fun _ => by omega, fun _ => rfl⟩
  rw [key, key]
  rcases h.w1 r.hi with e | e <;> rw [e]
  have := (okB_parts (m (w1A N))).2.1; omega

/-- A step of the tables only. -/
theorem DepS.tab (hD : DomAll C) {m m' : W → W} (h : DepS C m A B env) (hm : ∀ q, ¬ TabZ q → m' q = m q) : DepS C m' A B env := by
  have low : ∀ q : W, q.toNat < 68719483072 → m' q = m q := fun q hq => hm q fun hz => by have := hz.num; omega
  refine ⟨h.kinds.congr fun q h1 h2 => hm q fun hz => by have := hz.num; omega, ?_, fun N t hd hq => ?_, h.cap, h.tbl.keep (fun q hq => hm q fun hz => by have := hz.num; unfold OkT at hq; omega) (fun N t hd => (Den.chk hD (.tab hm)).2 hd) fun _ x => x⟩
  · exact ⟨by rw [low _ (by decide)]; exact h.lits.fN, by rw [low _ (by decide)]; exact h.lits.fB, by rw [low _ (by decide)]; exact h.lits.fS,
      fun p N hp => by have := litCells_num hp; rw [low _ (by omega)]; exact h.lits.cell p N hp⟩
  · obtain ⟨_, _, _, _, r, -⟩ := hd.view
    have hi := r.hi
    rw [low _ (by rw [w1A_toNat hi]; omega)] at hq
    exact h.ok N t ((Den.chk hD (.tab hm)).1 hd) hq

theorem FrS.of (hD : DomAll C) {m m' : W → W} (h : ChkStep m m') (hF : FrS C m A B env) (h1 : DepS C m' A B env) (h2 : T64.Map64 C m' rwD rwP 26 fun _ => 0) (h3 : PnT C m') :
    FrS C m' A B env := ⟨h1, hF.rng.chk hD h, hF.par.chk hD h h1.cap, hF.fv.chk hD h, h2, h3⟩

theorem FrS.loose (hD : DomAll C) {s s' : St σ} (hF : FrS C s.mem A B env) (h : LoosePost C s s') : ChkStep s.mem s'.mem ∧ FrS C s'.mem A B env := by
  have e : ∀ q, ¬ TabZ q → s'.mem q = s.mem q := fun q hq => h.2.1 q fun ho => hq (.inl ho)
  obtain ⟨f, hf⟩ := hF.pn
  exact ⟨.tab e, hF.of hD (.tab e) (hF.dep.tab hD e) h.2.2 ⟨f, hf.congr (pnL hD) fun a ha => h.2.1 a fun ho => by have := rwOwn_num ho; have := pnOwn_num ha; omega⟩⟩

theorem FrS.okStep (hD : DomAll C) {m m' : W → W} (hF : FrS C m A B env) (h : OkStep m m') (hS : DepS C m' A B env) : FrS C m' A B env := by
  obtain ⟨f, hf⟩ := hF.pn
  refine hF.of hD h.chk hS (hF.memo.congr (rwL hD) fun a ha => ?_) ⟨f, hf.congr (pnL hD) fun a ha => ?_⟩
  · have := rwOwn_num ha; exact h.out (fun hc => by have := hc.num; omega) (by omega)
  · have := pnOwn_num ha; exact h.out (fun hc => by have := hc.num; omega) (by omega)

theorem FrS.scan (hD : DomAll C) {s s' : St σ} (hF : FrS C s.mem A B env) (h : PnPost C s s') : ChkStep s.mem s'.mem ∧ FrS C s'.mem A B env := by
  have e : ∀ q, ¬ TabZ q → s'.mem q = s.mem q := fun q hq => h.2.2 q fun ho => hq (.inr ho)
  exact ⟨.tab e, hF.of hD (.tab e) (hF.dep.tab hD e) (hF.memo.congr (rwL hD) fun a ha => h.2.2 a fun ho => by have := pnOwn_num ho; have := rwOwn_num ha; omega) h.2.1⟩

theorem FrS.lits (hD : DomAll C) {m m' : W → W} (hF : FrS C m A B env) (hm : ∀ q, ¬ LitC q → m' q = m q) (hL : LitI m' A env) :
    ChkStep m m' ∧ FrS C m' A B env := by
  have hs : OkStep m m' := .cell fun q hq => hm q fun z => hq (litC_dep z)
  refine ⟨hs.chk, hF.okStep hD hs ⟨hF.dep.kinds.step hs, hL, fun N t hd hq => ?_, hF.dep.cap, hF.dep.tbl.keep (fun q hq => hm q fun z => by unfold OkT at hq; rcases z with rfl | rfl | rfl <;> revert hq <;> decide)
    (fun N t hd => hd.step hD hs) fun _ x => x⟩⟩
  obtain ⟨_, _, _, _, r, -⟩ := hd.view
  rw [hm _ (fun z => by have := (litC_dep z).num; have := w1A_toNat r.hi; have := r.hi; omega)] at hq
  exact hF.dep.ok N t (hd.back hD hs) hq

/-- **What a test leaves**, with what it has found. -/
def TstP (C : Ctx) (A : Atoms) (B : Nat) (env : Env) (s : St σ) (P : Prop) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ ChkStep s.mem s'.mem ∧ FrS C s'.mem A B env ∧ P

theorem TstP.trans {s s1 s2 : St σ} {P P1 P' : Prop} (h : TstP C A B env s P1 s1) (k : TstP C A B env s1 P s2) (hP : P1 → P → P') : TstP C A B env s P' s2 :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, k.2.2.1, hP h.2.2.2 k.2.2.2⟩

set_option maxRecDepth 4000 in
/-- **`pn_unres_code`** is defined, and answers no `0`. -/
theorem unres_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {N : W} {t : Expr} {s : St σ}
    (hφ : DropOk s.ffi relName) (hF : FrS C s.mem A B env) (hd : Den C s.mem A B N t) :
    wp (Nm.l_pn_unres_code C N) (fun w s' => TstP C A B env s (w ≠ 0) s') X s := by
  have clr : ∀ {s1 : St σ} {k : W → PM σ SR} {Q}, TstP C A B env s True s1 → (∀ w s2, TstP C A B env s True s2 → wp (k w) Q X s2) →
      wp (PM.call (Nm.l_tab_clear C 68719483712 8 4) k PM.throw) Q X s1 := fun {s1 k Q} h1 hQ =>
    wp_call ((pnClear_wp hD (s := s1.dec) (hφ.same h1.1) h1.2.2.1.pn rfl rfl).imp (fun w s2 h2 => hQ w s2 (by
      obtain ⟨e1, e2⟩ := h1.2.2.1.scan hD h2; exact h1.trans ⟨h2.1, e1, e2, trivial⟩ fun _ _ => trivial)) fun _ _ _ x => wp_throw x)
  have scn : ∀ {s1 : St σ} {md : W} {k : W → PM σ SR} {Q}, TstP C A B env s True s1 → (∀ w s2, TstP C A B env s True s2 → wp (k w) Q X s2) →
      wp (PM.call (Fd C Nm.prog (nm [112, 110, 95, 115, 99, 97, 110, 95, 103, 111]) [N, md]) k PM.throw) Q X s1 := fun {s1 md k Q} h1 hQ =>
    wp_call ((scan_wp hctx hD hX (md := md) _ rfl (s := s1.dec) (hφ.same h1.1) h1.2.2.1.pn ((Den.chk hD h1.2.1).2 hd)).imp (fun w s2 h2 => hQ w s2 (by
      obtain ⟨e1, e2⟩ := h1.2.2.1.scan hD h2; exact h1.trans ⟨h2.1, e1, e2, trivial⟩ fun _ _ => trivial)) fun _ _ _ x => wp_throw x)
  dsimp only [Nm.l_pn_unres_code, Nm.s_pn_unres_code]
  refine wp_retS (wp_call ((lits_wp hD (s := s.dec) hF.dep.kinds hF.dep.lits 2).imp (fun w s1 ⟨a1, a2, a3, _⟩ => wp_popS ?_) fun _ _ _ x => wp_throw x))
  have h1 : TstP C A B env s True s1 := by
    obtain ⟨e1, e2⟩ := hF.lits hD a2 a3; exact ⟨by rw [a1]; exact .refl _, e1, e2, trivial⟩
  refine wp_seqI (fun vs s2 => TstP C A B env s True s2 ∧ vs = [w, N]) ?_ ?_
  · refine wp_ite (fun _ => wp_seqS (clr h1 fun _ s2 h2 => wp_pure ?_)) fun _ => wp_pure ⟨h1, rfl⟩
    show wp _ _ _ _
    nrm
    exact scn h2 fun _ s3 h3 => wp_ite (fun _ => wp_pure ⟨h3, rfl⟩) fun _ => wp_pure ⟨h3.1, h3.2.1, h3.2.2.1, by decide⟩
  rintro vs s2 ⟨h2, rfl⟩
  refine wp_seqS (clr h2 fun _ s3 h3 => wp_pure ?_)
  show wp _ _ _ _
  nrm
  exact scn h3 fun _ s4 h4 => wp_ite (fun _ => wp_pure ⟨h4.1, h4.2.1, h4.2.2.1, by decide⟩) fun _ => wp_pure ⟨h4.1, h4.2.1, h4.2.2.1, by decide⟩

/-- The tests on a term. -/
def TermOk (env : Env) (t : Expr) (ps : List Name) : Prop :=
  t.bvarBound = 0 ∧ t.hasFvar = false ∧ t.allLevelParamsDefined ps = true ∧ t.constsResolve env = true

/-- The list of the level parameters, in the front end's memory. -/
structure LpA (C : Ctx) (m : W → W) (p n : W) (L : List W) : Prop where
  ids : IdA C m p L
  len : n.toNat = L.length
  al : p.toNat % 4 = 0
  lo : 120393302016 ≤ p.toNat
  hi : p.toNat + 4 * L.length ≤ 179048546304

theorem LpA.chk {m m' : W → W} (h : ChkStep m m') {p n : W} {L : List W} (hL : LpA C m p n L) : LpA C m' p n L :=
  ⟨hL.ids.chk h hL.al (Nat.le_trans (by decide) hL.lo) hL.hi hL.lo, hL.len, hL.al, hL.lo, hL.hi⟩

/-- `fe_deps_ok` between the tests. -/
theorem deps_tst (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hK : LitK A) {N : W} {t : Expr} {s : St σ} (hF : FrS C s.mem A B env) (hd : Den C s.mem A B N t) :
    wp (goDeps C N) (fun w s' => TstP C A B env s (w ≠ 0 → t.constsResolve env = true) s') X s :=
  (deps_ok_wp hctx hD hK _ rfl hF.dep hd).imp (fun w s' ⟨a1, a2, a3, a4⟩ => ⟨by rw [a1]; exact .refl _, a2.chk, hF.okStep hD a2 a3, a4⟩) fun _ _ _ x => x

theorem loose_tst (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {N : W} {t : Expr} {s : St σ}
    (hφ : DropOk s.ffi relName) (hF : FrS C s.mem A B env) (hd : Den C s.mem A B N t) :
    wp (Fd C Nm.prog (nm [102, 101, 95, 108, 111, 111, 115, 101]) [N]) (fun r s' => TstP C A B env s (r = 0 → t.bvarBound = 0) s') X s := by
  unfold Fd
  rw [Nm.F_fe_loose hctx]
  exact (loose_wp hctx hD hX hφ hF.rng hF.memo hd).imp (fun r s' ⟨h1, h2⟩ => by obtain ⟨e1, e2⟩ := hF.loose hD h1; exact ⟨h1.1, e1, e2, h2⟩) fun _ _ _ x => x

theorem within_tst {N : W} {t : Expr} {s : St σ} {lpp nlp : W} {Lp : List W} (hF : FrS C s.mem A B env) (hd : Den C s.mem A B N t) (hL : IdA C s.mem lpp Lp) (hn : nlp.toNat = Lp.length) :
    wp (Nm.l_fe_within C N lpp nlp) (fun r s' => TstP C A B env s (r ≠ 0 → t.allLevelParamsDefined (nms A Lp) = true) s') X s :=
  (within_wp hF.par hd hL hn).imp (fun r s' ⟨h1, h2, h3⟩ => ⟨by rw [h2]; exact .refl _, by rw [h1]; exact .refl _, by rw [h1]; exact hF, h3⟩) fun _ _ _ x => x

/-- **`pk_term_syn`**: the answer `0` says that the value passes con-leche's tests. -/
theorem term_syn_core (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hK : LitK A) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {N : W} {t : Expr} {s : St σ}
    {lpp nlp : W} {Lp : List W} (hφ : DropOk s.ffi relName) (hF : FrS C s.mem A B env) (hd : Den C s.mem A B N t) (hL : ∀ m', ChkStep s.mem m' → IdA C m' lpp Lp) (hn : nlp.toNat = Lp.length) :
    wp (Nm.l_pk_term_syn C N lpp nlp) (fun r s' => TstP C A B env s (r = 0 → TermOk env t (nms A Lp)) s') X s := by
  dsimp only [Nm.l_pk_term_syn, Nm.s_pk_term_syn]
  refine wp_retS (wp_call ((loose_tst hctx hD hX (s := s.dec) hφ hF hd).imp (fun w s1 h1 => ?_) fun _ _ _ x => wp_throw x))
  have bad : ∀ {s' : St σ} {P : Prop} {c : W}, TstP C A B env s P s' → c ≠ 0 → TstP C A B env s (c = 0 → TermOk env t (nms A Lp)) s' := fun h hc =>
    ⟨h.1, h.2.1, h.2.2.1, fun e => absurd e hc⟩
  refine wp_ite (fun q1 => ?_) fun _ => wp_pure (bad h1 (by decide))
  have hd1 := (Den.chk hD h1.2.1).2 hd
  obtain ⟨_, _, _, _, r, -⟩ := hd1.view
  obtain ⟨-, r13, -⟩ := row_rd (C := C) s1.mem r.hi r.al (dom_w1 hD r.lo r.hi r.al).1
  refine wp_ev r13 (wp_ite (fun q2 => ?_) fun _ => wp_pure (bad h1 (by decide)))
  have g2 := (h1.2.2.1.fv N t hd1 _ r13).1 q2
  refine wp_popS (wp_seqS (wp_call ((within_tst (s := s1.dec) h1.2.2.1 hd1 (hL _ h1.2.1) hn).imp (fun w' s2 h2 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x)))
  have h2' : TstP C A B env s _ s2 := h1.trans h2 And.intro
  nrm
  refine wp_ite (fun _ => wp_pure (bad h2' (by decide))) fun q3 => ?_
  have hd2 := (Den.chk hD h2'.2.1).2 hd
  refine wp_seqS (wp_call ((deps_tst hctx hD hK (s := s2.dec) h2'.2.2.1 hd2).imp (fun w3 s3 h3 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))
  have h3' : TstP C A B env s _ s3 := h2'.trans h3 And.intro
  nrm
  refine wp_ite (fun _ => ?_) fun q4 => wp_pure ⟨h3'.1, h3'.2.1, h3'.2.2.1, fun _ => ⟨h3'.2.2.2.1.1 q1, g2, h3'.2.2.2.1.2 q3, h3'.2.2.2.2 q4⟩⟩
  unfold Fd
  rw [Nm.F_pn_unres_code hctx]
  refine wp_call ((unres_wp hctx hD hX (s := s3.dec) (hφ.same h3'.1) h3'.2.2.1 ((Den.chk hD h3'.2.1).2 hd)).imp (fun w4 s4 h4 => wp_pure ?_) fun _ _ _ x => wp_throw x)
  have h4' : TstP C A B env s _ s4 := h3'.trans h4 fun _ h => h
  exact bad h4' h4'.2.2.2

theorem term_syn_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hK : LitK A) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {N : W} {t : Expr} {s : St σ}
    {lpp nlp : W} {Lp : List W} (hφ : DropOk s.ffi relName) (hF : FrS C s.mem A B env) (hd : Den C s.mem A B N t) (hL : LpA C s.mem lpp nlp Lp) :
    wp (Nm.l_pk_term_syn C N lpp nlp) (fun r s' => TstP C A B env s (r = 0 → TermOk env t (nms A Lp)) s') X s :=
  term_syn_core hctx hD hK hX hφ hF hd (fun _ h => (hL.chk h).ids) hL.len

/-- `pk_term_syn` without level parameters. -/
theorem term_syn_nil (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hK : LitK A) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {N : W} {t : Expr} {s : St σ}
    (hφ : DropOk s.ffi relName) (hF : FrS C s.mem A B env) (hd : Den C s.mem A B N t) :
    wp (Nm.l_pk_term_syn C N 0 0) (fun r s' => TstP C A B env s (r = 0 → TermOk env t []) s') X s :=
  term_syn_core (Lp := []) hctx hD hK hX hφ hF hd (fun _ _ => ⟨by decide, fun i h => absurd h (Nat.not_lt_zero i)⟩) rfl

theorem nodup_name : ∀ {L : List Name}, L.Nodup → Name.nodup L = true
  | [], _ => rfl
  | n :: ns, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [Name.nodup, nodup_name h2, Bool.and_true, Bool.not_eq_true', List.contains_eq_mem]
    exact decide_eq_false h1

/-- The names whose records take the watched branches though an install does not treat them specially: the pinned axioms, the tolerated axiom and the reduce operations. -/
def watchedNames : List Name := [propextName, choiceName, trustCompilerName, ofReduceNatName, ofReduceBoolName, sorryAxName, reduceNatName, reduceBoolName]

/-- The names of the front end: ids are names, one id each; a special one is watched. -/
structure NamC (C : Ctx) (m : W → W) (A : Atoms) (nn : Nat) : Prop where
  inj : ∀ a b, a < nn → b < nn → A.name a = A.name b → a = b
  bd : nn ≤ 2 ^ 27
  watch : ∀ c, c < nn → ∃ w, ld64 C m (115964116992 + nw c <<< (4 : Nat) + 8) = some w ∧ (w >>> (48 : Nat) = 0 → NM.L2.special (A.name c) = false ∧ A.name c ∉ watchedNames)

theorem header_of {cv : ConstantVal} (h0 : env.find? cv.name = none) (h1 : NM.L2.special cv.name = false) (h2 : cv.levelParams.Nodup)
    (h3 : TermOk env cv.type cv.levelParams) : NM.headerB env cv = true := by
  obtain ⟨a1, a2, a3, a4⟩ := h3
  simp only [NM.L2.special, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := h1
  have hs : litShapeOk (.axiomInfo cv) = true := by
    have e : (ConstantInfo.axiomInfo cv).name = cv.name := rfl
    simp only [litShapeOk, e, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8,
      ite_eq_right c9, ite_eq_right d1, ite_eq_right d2, ite_eq_right d3, ite_eq_right d4, ite_eq_right d5]
  simp only [NM.headerB, NM.headerGB, h0, nodup_name h2, Expr.looseBVarsBounded_iff.2 (Nat.le_of_eq a1), a2, a3, a4, hs, b1, b2, Option.isNone_none, Bool.not_false, Bool.and_true]

theorem value_of {cv : ConstantVal} {v : Expr} (h : TermOk env v cv.levelParams) : NM.valueB env cv v = true := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  simp only [NM.valueB, Expr.looseBVarsBounded_iff.2 (Nat.le_of_eq a1), a2, a3, a4, Bool.not_false, Bool.and_true]

theorem nms_nodup {nn : Nat} (hi : ∀ a b, a < nn → b < nn → A.name a = A.name b → a = b) {L : List W} (hl : ∀ w ∈ L, w.toNat < nn) (h : L.Nodup) : (nms A L).Nodup := by
  unfold nms
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨fun hm => ?_, ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) h2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h1 (BitVec.eq_of_toNat_eq (hi _ _ (hl b (List.mem_cons_of_mem _ hb)) (hl a (List.mem_cons_self ..)) e) ▸ hb)

/-- What the tests after those of the name say. -/
def HdrOk (env : Env) (xs : List Name) (t : Expr) : Prop := xs.Nodup ∧ TermOk env t xs

set_option maxRecDepth 8000 in
/-- **`pk_hdr_syn`**: con-leche's tests on a header, after those of the name. -/
theorem hdr_syn_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hK : LitK A) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {N : W} {t : Expr} {s : St σ}
    {lpp nlp : W} {Lp : List W} {nn : Nat} (hφ : DropOk s.ffi relName) (hF : FrS C s.mem A B env) (hd : Den C s.mem A B N t) (hL : LpA C s.mem lpp nlp Lp)
    (hN : NamC C s.mem A nn) (hlp : ∀ w ∈ Lp, w.toNat < nn) :
    wp (Nm.l_pk_hdr_syn C N lpp nlp) (fun _ s' => TstP C A B env s (HdrOk env (nms A Lp) t) s') X s := by
  have hX : ∀ s, X (nm [69, 114, 114]) 11 s := fun s => hE _ s
  dsimp only [Nm.l_pk_hdr_syn, Nm.s_pk_hdr_syn]
  refine wp_retS ?_
  refine wp_call ((nodup_wp (s := s.dec) hL.ids hL.len).imp (fun w s1 ⟨a1, a2, a3⟩ => ?_) fun _ _ _ x => wp_throw x)
  refine wp_ite (fun _ => wp_throw (hE _ _)) fun q1 => wp_popS (wp_seqS ?_)
  have h1 : TstP C A B env s ((nms A Lp).Nodup) s1 := ⟨by rw [a2]; exact .refl _, by rw [a1]; exact .refl _, by rw [a1]; exact hF, nms_nodup hN.inj hlp (a3 q1)⟩
  refine wp_call ((loose_tst hctx hD hX (s := s1.dec) (hφ.same h1.1) h1.2.2.1 ((Den.chk hD h1.2.1).2 hd)).imp (fun w s2 h2 => wp_pure (show wp _ _ _ _ from ?_))
    fun _ _ _ x => wp_throw x)
  have h2' : TstP C A B env s _ s2 := h1.trans h2 And.intro
  have hd2 := (Den.chk hD h2'.2.1).2 hd
  nrm
  refine wp_ite (fun q2 => ?_) fun _ => wp_throw (hE _ _)
  obtain ⟨_, _, _, _, r, -⟩ := hd2.view
  obtain ⟨-, r13, -⟩ := row_rd (C := C) s2.mem r.hi r.al (dom_w1 hD r.lo r.hi r.al).1
  refine wp_ev r13 (wp_ite (fun q3 => ?_) fun _ => wp_throw (hE _ _))
  have g3 := (h2'.2.2.1.fv N t hd2 _ r13).1 q3
  refine wp_seqS (wp_call ((within_tst (s := s2.dec) h2'.2.2.1 hd2 (hL.chk h2'.2.1).ids hL.len).imp (fun w' s3 h3 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))
  have h3' : TstP C A B env s _ s3 := h2'.trans h3 And.intro
  nrm
  refine wp_ite (fun _ => wp_throw (hE _ _)) fun q4 => ?_
  refine wp_seqS (wp_call ((deps_tst hctx hD hK (s := s3.dec) h3'.2.2.1 ((Den.chk hD h3'.2.1).2 hd)).imp (fun w3 s4 h4 => wp_pure (show wp _ _ _ _ from ?_))
    fun _ _ _ x => wp_throw x))
  have h4' : TstP C A B env s _ s4 := h3'.trans h4 And.intro
  nrm
  refine wp_seqI (fun _ s5 => s5 = s4 ∧ w3 ≠ 0) (wp_ite (fun _ => ?_) fun q5 => wp_pure ⟨rfl, q5⟩) ?_
  · unfold Fd
    rw [Nm.F_rk_unresolved hctx]
    refine wp_call ?_
    show wp (Nm.l_rk_unresolved C N) _ _ _
    dsimp only [Nm.l_rk_unresolved, Nm.s_rk_unresolved]
    unfold Fd
    rw [Nm.F_pn_unres_code hctx]
    exact wp_retS (wp_call ((unres_wp hctx hD hX (s := s4.dec.dec) (hφ.same h4'.1) h4'.2.2.1 ((Den.chk hD h4'.2.1).2 hd)).imp (fun _ _ _ => wp_throw (wp_throw (hE _ _)))
      fun _ _ _ x => wp_throw (wp_throw x)))
  rintro vs s5 ⟨rfl, q5⟩
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := h4'.2.2.2
  exact wp_pure ⟨h4'.1, h4'.2.1, h4'.2.2.1, p1, p2 q2, g3, p3 q4, p4 q5⟩

set_option maxRecDepth 8000 in
/-- **`pk_const_syn`**: if it returns, the name is new and con-leche's tests on the header hold, but for those of the name. -/
theorem const_syn_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hK : LitK A) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {N : W} {t : Expr} {s : St σ}
    {c lpp nlp : W} {Lp : List W} {nn : Nat} (hφ : DropOk s.ffi relName) (hF : FrS C s.mem A B env) (hd : Den C s.mem A B N t) (hL : LpA C s.mem lpp nlp Lp)
    (hN : NamC C s.mem A nn) (hc : c.toNat < nn) (hlp : ∀ w ∈ Lp, w.toNat < nn) :
    wp (Nm.l_pk_const_syn C c N lpp nlp) (fun _ s' => TstP C A B env s (env.find? (A.name c.toNat) = none ∧ HdrOk env (nms A Lp) t) s') X s := by
  have ec : nw c.toNat = c := by unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨w0, k, k1, k2, k3, -⟩ := hF.dep.kinds c.toNat (Nat.lt_of_lt_of_le hc hN.bd)
  rw [ec] at k1
  dsimp only [Nm.l_pk_const_syn, Nm.s_pk_const_syn]
  refine wp_ev k1 (wp_ev k2 (wp_ite (fun q => ?_) fun _ => wp_throw (hE _ _)))
  have fresh : env.find? (A.name c.toNat) = none := by
    cases e : env.find? (A.name c.toNat) with
    | none => rfl
    | some ci => exact absurd q (k3.2 (by rw [e]; rfl))
  unfold Fd
  rw [Nm.F_pk_hdr_syn hctx]
  refine wp_retS (wp_seqS (wp_call ((hdr_syn_wp hctx hD hK hE (s := s.dec) hφ hF hd hL hN hlp).imp (fun _ s1 h1 => wp_pure (show wp _ _ _ _ from wp_pure ⟨h1.1, h1.2.1, h1.2.2.1, fresh, h1.2.2.2⟩))
    fun _ _ _ x => wp_throw x)))

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.const_syn_wp
#print axioms ConPanqueque.Lift.Front.term_syn_wp
#print axioms ConPanqueque.Lift.Front.header_of
