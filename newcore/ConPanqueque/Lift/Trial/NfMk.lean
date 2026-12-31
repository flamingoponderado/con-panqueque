import ConPanqueque.Lift.Trial.NfCopy
import ConPanqueque.Lift.Trial.LvlInst

/-!
# Trial: `lv_nf`

`Ent`: a stored normal form, whose value is the value of its level under every assignment.  `NfRep`: the pool and the table of the normal
forms.  **`lv_nf_wp`**: `lv_nf` finds or builds the normal form of a level.
-/

namespace ConPanqueque.Lift.Nf
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_succ slot4_toNat slot4_shift slot4_inj addK align8_toNat ne_of_toNat lo32_small ld32_congr relName)
open ConPanqueque.Lift.Stores (snoc_at wp_callC)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (Atoms)
open ConLeche (Level Name)

variable {σ : Type}

scoped notation "GP" => (68719477904 : W)

/-- The terms have the value of the level. -/
def Rd (a : Atoms) (ts : List Tm) (L : Level) : Prop :=
  ∀ (φ : Name → Nat) (ψ : Nat → Nat), (∀ i, ψ (i + 1) = φ (a.name i)) → den ψ ts = Level.eval φ L

/-- The normal form of the level `l`, at `w`, below `p`. -/
structure Ent (C : Ctx) (m : W → W) (a : Atoms) (p : W) (l : Nat) (w : W) : Prop where
  al : w.toNat % 8 = 0
  lo : POOL + 8 ≤ w.toNat
  ex : ∃ ts, NfAt C m w ts ∧ w.toNat + 4 + 4 * (enc ts).length ≤ p.toNat ∧ (∀ t ∈ ts, Ok l t) ∧ Rd a ts (a.lvl l)

structure NfRep (C : Ctx) (m : W → W) (a : Atoms) : Prop where
  al : (m GP).toNat % 8 = 0
  lo : POOL + 8 ≤ (m GP).toNat
  hi : (m GP).toNat ≤ PEND
  ex : ∃ f, T64.Map64 C m nLVNF.d nLVNF.p 26 f ∧ ∀ k, f k ≠ 0 → ∃ l, l < a.nl ∧ k = nw (l + 1) ∧ Ent C m a (m GP) l (149786984448 + f k <<< (2 : Nat))

def NfOwn (q : W) : Prop :=
  q = GP ∨ (POOL ≤ q.toNat ∧ q.toNat < PEND) ∨ (LB0 ≤ q.toNat ∧ q.toNat < LB1) ∨ T64.Own nLVNF.d nLVNF.p 26 q

theorem NfT {q : W} (h : T64.Own nLVNF.d nLVNF.p 26 q) : (68719481984 ≤ q.toNat ∧ q.toNat < 68719482048) ∨ (165356240896 ≤ q.toNat ∧ q.toNat < 167503724544) := by
  have e1 : nLVNF.d.toNat = 68719481984 := rfl
  have e2 : nLVNF.p.toNat = 165356240896 := rfl
  unfold T64.Own at h; rw [e1, e2] at h; omega

theorem lvOwn_nf {q : W} (h : LvOwn q) : ¬ NfOwn q := by
  have e1 : nLV.d.toNat = 68719480832 := rfl
  have e2 : nLV.p.toNat = 153545080832 := rfl
  have e3 : (GP : W).toNat = 68719477904 := rfl
  unfold LvOwn T64.Own at h; rw [e1, e2] at h
  rintro (rfl | h' | h' | h')
  · omega
  · omega
  · omega
  · have := NfT h'; omega

theorem layNF {C : Ctx} (hD : DomL C) : T64.Lay C nLVNF.d nLVNF.p 26 := lay16 hD.reg (by decide)

/-- The pool grows, what is in it stays. -/
def Gr (m m' : W → W) : Prop := (m GP).toNat ≤ (m' GP).toNat ∧ ∀ q : W, POOL ≤ q.toNat → q.toNat < (m GP).toNat → m' q = m q

theorem Gr.refl (m : W → W) : Gr m m := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
theorem Gr.trans {m m1 m2 : W → W} (h : Gr m m1) (h' : Gr m1 m2) : Gr m m2 :=
  ⟨Nat.le_trans h.1 h'.1, fun q h1 h2 => (h'.2 q h1 (Nat.lt_of_lt_of_le h2 h.1)).trans (h.2 q h1 h2)⟩

theorem Ent.move {C : Ctx} {m m' : W → W} {a : Atoms} {p p' : W} {l : Nat} {w : W} (h : Ent C m a p l w) (hp : p.toNat ≤ p'.toNat)
    (hm : ∀ q : W, POOL ≤ q.toNat → q.toNat < p.toNat → m' q = m q) : Ent C m' a p' l w := by
  obtain ⟨ts, h1, h2, h3, h4⟩ := h.ex
  have al := h.al; have lo := h.lo; have fit := h1.fit
  have e4 := p4 (nf := w) (by omega)
  refine ⟨al, lo, ts, ⟨(ld32_congr (by omega) (hm _ ?_ ?_)).trans h1.len, h1.at_.congr fun a a1 a2 a3 => ld32_congr a1 (hm _ ?_ ?_), fit⟩, by omega, h3, h4⟩ <;>
    first | (have := align8_toNat w; omega) | (have := align8_toNat a; omega)

theorem Ent.grow {C : Ctx} {m m' : W → W} {a : Atoms} {l : Nat} {w : W} (h : Ent C m a (m GP) l w) (hg : Gr m m') : Ent C m' a (m' GP) l w :=
  h.move hg.1 hg.2

theorem Ent.mono {C : Ctx} {m : W → W} {a : Atoms} {p : W} {l : Nat} {w : W} (h : Ent C m a p l w) {B : Nat} (hB : l ≤ B) :
    ∃ ts, NfAt C m w ts ∧ w.toNat + 4 + 4 * (enc ts).length ≤ p.toNat ∧ (∀ t ∈ ts, Ok B t) ∧ Rd a ts (a.lvl l) := by
  obtain ⟨ts, h1, h2, h3, h4⟩ := h.ex
  exact ⟨ts, h1, h2, fun t ht => (h3 t ht).mono hB, h4⟩

/-- What a call of `lv_nf` leaves. -/
structure NfSt (C : Ctx) (a : Atoms) (m : W → W) (φ : HolFfiState σ) (s' : St σ) : Prop where
  ffi : SameF φ s'.ffi
  rep : NfRep C s'.mem a
  gr : Gr m s'.mem
  out : ∀ q, ¬ NfOwn q → s'.mem q = m q

theorem NfSt.trans {C : Ctx} {a : Atoms} {m : W → W} {φ : HolFfiState σ} {s1 s2 : St σ} (h : NfSt C a m φ s1) (h' : NfSt C a s1.mem s1.ffi s2) : NfSt C a m φ s2 :=
  ⟨h.ffi.trans h'.ffi, h'.rep, h.gr.trans h'.gr, fun q hq => (h'.out q hq).trans (h.out q hq)⟩

theorem mask8 (y : W) : y &&& 18446744073709551608 = align8 y := by
  apply BitVec.eq_of_toNat_eq
  rw [align8_toNat, BitVec.toNat_and, show (18446744073709551608 : W).toNat = 2 ^ 64 - 8 from rfl]
  have := y.isLt
  have e : y.toNat &&& (2 ^ 64 - 8) = y.toNat / 8 * 8 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show y.toNat / 8 * 8 = (y.toNat >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      show 2 ^ 64 - 8 = (2 ^ 61 - 1) <<< 3 from rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h3 : 3 ≤ i
    · rw [show 3 + (i - 3) = i by omega]
      by_cases h4 : i < 64
      · simp [h3, show i - 3 < 61 by omega]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
    · simp [h3]
  exact e

/-! ### The values -/

theorem no {B : Nat} : ∀ t ∈ ([] : List Tm), Ok B t := fun _ h => absurd h List.not_mem_nil

theorem rd_zero (a : Atoms) : Rd a [] .zero := fun _ _ _ => rfl

theorem par_new {B i : Nat} (h : i < 2 ^ 28) : New B ⟨i + 1, 0, []⟩ :=
  ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, by show i + 1 < 2 ^ 29; omega, Nat.zero_le _⟩

theorem rd_param (a : Atoms) {i : Nat} (h : i < 2 ^ 28) : Rd a (add ⟨i + 1, 0, []⟩ []) (.param (a.name i)) := fun φ ψ hs => by
  rw [den_add (B := 0) ψ (par_new h) no]
  have : ¬ i + 1 = D := by omega
  simp only [den, val, Holds, atm, this, ↓reduceIte, Level.eval, ← hs i]
  simp

theorem rd_succ {a : Atoms} {B : Nat} {ts : List Tm} {L : Level} (h : ∀ t ∈ ts, Ok B t) (hr : Rd a ts L) :
    Rd a (shl ts (add ⟨0, 1, []⟩ [])) (.succ L) := fun φ ψ hs => by rw [(shl_spec ψ h).2, hr φ ψ hs]; rfl

theorem rd_max {a : Atoms} {B : Nat} {ts us : List Tm} {L L' : Level} (h : ∀ t ∈ ts, Ok B t) (h' : ∀ t ∈ us, Ok B t) (hr : Rd a ts L) (hr' : Rd a us L') :
    Rd a (joinL us (live ts)) (.max L L') := fun φ ψ hs => by
  rw [(joinL_spec ψ h' (live_ok h)).2, den_live_eq, hr φ ψ hs, hr' φ ψ hs]; rfl

theorem rd_max' {a : Atoms} {B : Nat} {ts us : List Tm} {L L' : Level} (h : ∀ t ∈ ts, Ok B t) (h' : ∀ t ∈ us, Ok B t) (hr : Rd a ts L) (hr' : Rd a us L') :
    Rd a (joinL ts (live us)) (.max L L') := fun φ ψ hs => by
  rw [(joinL_spec ψ h (live_ok h')).2, den_live_eq, hr φ ψ hs, hr' φ ψ hs]; exact Nat.max_comm _ _

theorem rd_imax {a : Atoms} {B : Nat} {ts us : List Tm} {L L' : Level} (h : ∀ t ∈ ts, Ok B t) (h' : ∀ t ∈ us, Ok B t) (hr : Rd a ts L) (hr' : Rd a us L') :
    Rd a (imL us ts (live us)) (.imax L L') := fun φ ψ hs => by
  rw [(imL_spec ψ h h' (live_ok h')).2, den_live_eq, hr φ ψ hs, hr' φ ψ hs]
  simp only [Level.eval]
  split <;> omega

/-! ### The end of `lv_nf` -/

noncomputable def endT (C : Ctx) : List W → PM σ SR := fun x =>
  PM.ev (fun s => ld32 C s.mem (x.getD 0 0)) fun v =>
    PM.upd (fun x_1 => st64 C x_1 68719477904 (x.getD 0 0 + 4 + v + 7 &&& 18446744073709551608))
      (((Nm.l_tab_put C 68719481984 (x.getD 5 0 + 1) ((x.getD 0 0 - 149786984448) >>> (2 : Nat))).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS
        fun x => PM.pure (SR.retv (x.getD 0 0)))

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

set_option maxHeartbeats 2000000 in
/-- **The new normal form is stored.** -/
theorem end_wp (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {a : Atoms} {m0 : W → W} {φ0 : HolFfiState σ} {l : Nat} {acc : List Tm}
    (hR : NfRep C m0 a) (_hP : Pl C (m0 GP)) (hB : Bld C (m0 GP) m0 φ0 l s acc) (hl : l < a.nl) (hn : a.nl ≤ 2 ^ 28) (hr : Rd a acc (a.lvl l))
    (hd : DropOk φ0 relName) {x1 x2 x3 x4 : W} {Q : SR → St σ → Prop}
    (hQ : ∀ s', NfSt C a m0 φ0 s' → Ent C s'.mem a (s'.mem GP) l (m0 GP) → Q (.retv (m0 GP)) s') :
    wp (endT C [m0 GP, x1, x2, x3, x4, nw l]) Q X s := by
  obtain ⟨f, hf, hE⟩ := hR.ex
  have lo := hR.lo; have al := hR.al; have fit := hB.at_.fit
  generalize hp : m0 GP = p at *
  have e3 : (GP : W).toNat = 68719477904 := rfl
  have ep : p + 4 + nw (4 * (enc acc).length) + 7 &&& 18446744073709551608 = align8 (p + 4 + nw (4 * (enc acc).length) + 7) := mask8 _
  have en : (align8 (p + 4 + nw (4 * (enc acc).length) + 7)).toNat = (p.toNat + 4 + 4 * (enc acc).length + 7) / 8 * 8 := by
    rw [align8_toNat, BitVec.toNat_add, BitVec.toNat_add, p4 (by omega), show (7 : W).toNat = 7 from rfl]
    simp only [nw, BitVec.toNat_ofNat]
    congr 2; omega
  generalize align8 (p + 4 + nw (4 * (enc acc).length) + 7) = p' at ep en
  have hL := layNF hD
  have key : nw l + 1 = nw (l + 1) := nw_succ l
  have kne : nw (l + 1) ≠ 0 := fun e => by have := (nw0 (by omega)).mp e; omega
  refine wp_ev (a := nw (4 * (enc acc).length)) hB.at_.len ?_
  show wp (PM.upd (fun x_1 => st64 C x_1 68719477904 (p + 4 + nw (4 * (enc acc).length) + 7 &&& 18446744073709551608)) _) _ _ _
  rw [ep]
  refine wp_st64 (hD.reg.glob _ (by decide) (by decide) (by decide)) (wp_seqS ?_)
  have hf2 : T64.Map64 C (upd1 s.mem GP p') nLVNF.d nLVNF.p 26 f := hf.frame hL fun q hq => by
    have := NfT hq
    rw [upd1_ne _ _ (ne_of_toNat (by omega))]
    exact hB.fr q (by omega) (by omega)
  have hput := T64.tab_put_wp (X := X) (s := St.dec { s with mem := upd1 s.mem GP p' }) (d := nLVNF.d) (p := nLVNF.p) (cap := 26) (k := nw l + 1)
    (v := (p - 149786984448) >>> (2 : Nat)) hX hL hf2 (by rw [key]; exact kne) (by show DropOk s.ffi relName; rw [hB.ffi]; exact hd)
  refine wp_callC (N := s.clock) (Nat.le_refl _) (fun _ => hput) ?_
  rintro w s2 - ⟨g1, g2, g3⟩
  have g1 : SameF φ0 s2.ffi := hB.ffi ▸ g1
  replace g3 : ∀ q, ¬ T64.Own nLVNF.d nLVNF.p 26 q → s2.mem q = upd1 s.mem GP p' q := g3
  have out : ∀ q, ¬ T64.Own nLVNF.d nLVNF.p 26 q → q ≠ GP → s2.mem q = s.mem q := fun q h1 h2 => (g3 q h1).trans (upd1_ne _ _ h2)
  have eGP : s2.mem GP = p' := (g3 _ fun q => by have := NfT q; omega).trans (upd1_self _ _ _)
  have poolS : ∀ q : W, POOL ≤ q.toNat → q.toNat < PEND → s2.mem q = s.mem q := fun q h1 h2 =>
    out q (fun h => by have := NfT h; omega) (ne_of_toNat (by omega))
  have low : ∀ q : W, POOL ≤ q.toNat → q.toNat < p.toNat → s2.mem q = m0 q := fun q h1 h2 =>
    (poolS q h1 (by omega)).trans (hB.fr q (by omega) (by omega))
  have ev : ((p - 149786984448) >>> (2 : Nat)).toNat = (p.toNat - POOL) / 4 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, show (149786984448 : W).toNat = POOL from rfl, Nat.shiftRight_eq_div_pow]; omega
  have ew : (149786984448 : W) + lo32 ((p - 149786984448) >>> (2 : Nat)) <<< (2 : Nat) = p := by
    rw [lo32_small (by rw [ev]; omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, ev, Nat.shiftLeft_eq, show (149786984448 : W).toNat = POOL from rfl]; omega
  have hEnt : Ent C s2.mem a (s2.mem GP) l p := by
    have : Ent C s.mem a p' l p := ⟨al, lo, acc, hB.at_, by omega, hB.ok, hr⟩
    rw [eGP]
    exact this.move (Nat.le_refl _) fun q h1 h2 => poolS q h1 (by omega)
  refine wp_pure (wp_pure (hQ s2 ⟨g1, ⟨by rw [eGP]; omega, by rw [eGP]; omega, by rw [eGP]; omega, _, g2, fun k hk => ?_⟩, ⟨by rw [hp, eGP]; omega, fun q h1 h2 => ?_⟩, fun q hq => ?_⟩ hEnt))
  · have hfs : ∀ k, T64.fset f (nw l + 1) (lo32 ((p - 149786984448) >>> (2 : Nat))) k = if k = nw l + 1 then lo32 ((p - 149786984448) >>> (2 : Nat)) else f k :=
      fun _ => rfl
    rw [hfs] at hk ⊢
    by_cases e : k = nw l + 1
    · refine ⟨l, hl, e.trans key, ?_⟩
      rw [ite_eq_left e, ew]; exact hEnt
    · rw [ite_eq_right e] at hk ⊢
      obtain ⟨l', h1, h2, h3⟩ := hE k hk
      refine ⟨l', h1, h2, ?_⟩
      rw [eGP]
      exact h3.move (by omega) low
  · exact low q h1 (by rw [hp] at h2; exact h2)
  · simp only [NfOwn, not_or] at hq
    obtain ⟨q1, q2, q3, q4⟩ := hq
    exact (out q q4 q1).trans (hB.fr q (by omega) q3)

/-! ### `lv_nf` -/

theorem Fd_lv_nf {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) :
    Fd (σ := σ) C Nm.prog (nm [108, 118, 95, 110, 102]) [a0] = Nm.l_lv_nf C a0 := by
  unfold Fd; rw [Nm.F_lv_nf h]; rfl

/-- What `lv_nf` of the level `l` leaves. -/
def NfPost (C : Ctx) (a : Atoms) (l : Nat) (s : St σ) (w : W) (s' : St σ) : Prop :=
  NfSt C a s.mem s.ffi s' ∧ Ent C s'.mem a (s'.mem GP) l w

theorem lvRep_st {C : Ctx} (hD : DomL C) {a : Atoms} {m : W → W} {φ : HolFfiState σ} {s' : St σ} (h : LvRep C m a) (hs : NfSt C a m φ s') : LvRep C s'.mem a :=
  h.frame hD fun q hq => hs.out q (lvOwn_nf hq)

set_option maxHeartbeats 4000000 in
theorem lv_nf_step (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {N : Nat} {a : Atoms}
    (ih : ∀ (s : St σ) l, LvRep C s.mem a → NfRep C s.mem a → l < a.nl → DropOk s.ffi relName → s.clock < N → wp (Nm.l_lv_nf C (nw l)) (NfPost C a l s) X s)
    {s : St σ} {l : Nat} (hv : LvRep C s.mem a) (hR : NfRep C s.mem a) (hl : l < a.nl) (hd : DropOk s.ffi relName) (hN : s.clock ≤ N) :
    wp (Nm.l_lv_nf C (nw l)) (NfPost C a l s) X s := by
  have hcap := hv.cap
  obtain ⟨f, hf, hE⟩ := hR.ex
  have hL := layNF hD
  have key : nw l + 1 = nw (l + 1) := nw_succ l
  have kne : nw (l + 1) ≠ 0 := fun e => by have := (nw0 (by omega)).mp e; omega
  show wp (Nm.s_lv_nf C (nw l)).1 _ _ _
  dsimp only [Nm.s_lv_nf]
  have hget := T64.tab_get_wp (X := X) (s := s.dec) (d := nLVNF.d) (p := nLVNF.p) (cap := 26) (k := nw l + 1) hL hf (by rw [key]; exact kne)
  refine wp_retS (wp_callC (N := N) hN (fun _ => hget) ?_)
  rintro w s1 c1 ⟨rfl, m1, f1⟩
  replace m1 : s1.mem = s.mem := m1
  replace f1 : s1.ffi = s.ffi := f1
  have st1 : NfSt C a s.mem s.ffi s1 := ⟨f1 ▸ SameF.refl _, m1 ▸ hR, m1 ▸ Gr.refl _, fun q _ => by rw [m1]⟩
  refine wp_ite (fun hw => ?_) fun hw => ?_
  case refine_2 =>
    obtain ⟨l', h1, h2, h3⟩ := hE _ hw
    rw [key] at h2
    have := (nw_eq (by omega) (by omega)).mp h2
    obtain rfl : l' = l := by omega
    exact wp_pure ⟨st1, by rw [m1]; exact h3⟩
  clear hget hf hE
  generalize f (nw l + 1) = w0
  obtain ⟨r, -, r0, hrow, hden, -⟩ := hv.ex
  have ht4 : (r l).t ≤ 4 := by
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · rw [r0]; decide
    · have := (hden l h0 hl).bd (by omega); omega
  have h28 : l < 2 ^ 28 := by omega
  have hrw := hrow l hl
  generalize hk : r l = k at *
  have b8 := (hrw.bytes h28 ht4).1
  -- the row, in any later state
  have row : ∀ s2 : St σ, NfSt C a s.mem s.ffi s2 → ld32 C s2.mem (LVA l) = some (nw k.x) ∧ ld32 C s2.mem (LVA l + 4) = some (nw k.y) := fun s2 h2 => by
    obtain ⟨e0, e4, -⟩ := LvRow.addr h28
    have g : ∀ b : W, b.toNat % 4 = 0 → 86973087744 ≤ b.toNat → b.toNat < 91268055040 → ld32 C s2.mem b = ld32 C s.mem b := fun b b1 b2 b3 =>
      ld32_congr b1 (h2.out _ (lvOwn_nf (.inr (.inl (by rw [align8_toNat]; omega)))))
    exact ⟨(g _ (by omega) (by omega) (by omega)).trans hrw.w0, (g _ (by omega) (by omega) (by omega)).trans hrw.w4⟩
  -- a child
  have kid : ∀ (s2 : St σ) x, s2.clock ≤ N → NfSt C a s.mem s.ffi s2 → x < l → s2.dec.clock < N →
      wp (Fd C Nm.prog (nm [108, 118, 95, 110, 102]) [nw x]) (NfPost C a x s2) X s2.dec := fun s2 x _ h2 hx c => by
    rw [Fd_lv_nf hctx]
    exact ih s2.dec x (lvRep_st (s' := s2) hD hv h2) h2.rep (by omega) (hd.same h2.ffi) c
  have lev : (k.t = 0 ∧ a.lvl l = .zero) ∨ LvDen a l k.t k.x k.y (a.lvl l) := by
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · exact .inl ⟨hk ▸ r0, hv.zero⟩
    · have := hden l h0 hl; rw [hk] at this; exact .inr this
  refine wp_ev (a := nw k.t) (by rw [m1]; exact b8) (wp_popS ?_)
  have tne : ∀ j, j ≤ 4 → (nw k.t = nw j ↔ k.t = j) := fun j hj => nw_eq (by omega) (by omega)
  -- the first child
  refine wp_seqI (fun vs s2 => ∃ na, vs = [0, na, nw k.t, w0, nw l] ∧ s2.clock ≤ N ∧ NfSt C a s.mem s.ffi s2 ∧
    (k.t = 1 ∨ k.t = 2 ∨ k.t = 3 → Ent C s2.mem a (s2.mem GP) k.x na)) ?_ ?_
  · refine wp_ite (fun c => wp_pure ⟨0, rfl, c1, st1, fun q => ?_⟩) fun c => ?_
    · exfalso
      have c : (((if nw k.t = nw 1 then (1 : W) else 0) ||| if nw k.t = nw 2 then 1 else 0) ||| if nw k.t = nw 3 then 1 else 0) = 0 := c
      rcases q with q | q | q <;> rw [q] at c <;> exact absurd c (by decide)
    · have hx : k.x < l := by
        rcases lev with ⟨q, -⟩ | q | q | q | q
        · exact absurd (show (((if nw k.t = nw 1 then (1 : W) else 0) ||| if nw k.t = nw 2 then 1 else 0) ||| if nw k.t = nw 3 then 1 else 0) = 0 by rw [q]; decide) c
        · exact q.2.2.1
        · exact q.2.1
        · exact q.2.1
        · exact absurd (show (((if nw k.t = nw 1 then (1 : W) else 0) ||| if nw k.t = nw 2 then 1 else 0) ||| if nw k.t = nw 3 then 1 else 0) = 0 by rw [q.1]; decide) c
      refine wp_ev (a := nw k.x) (by exact (row s1 st1).1) (wp_callC (N := N) c1 (fun c => kid s1 k.x c1 st1 hx c) ?_)
      rintro na s2 c2 ⟨h2, e2⟩
      exact wp_pure ⟨na, rfl, c2, st1.trans h2, fun _ => e2⟩
  clear c1 st1 f1 m1 b8 s1
  rintro vs s1 ⟨na, rfl, c1, st1, ena⟩
  -- the second child
  refine wp_seqI (fun vs s2 => ∃ nb, vs = [nb, na, nw k.t, w0, nw l] ∧ NfSt C a s.mem s.ffi s2 ∧
    (k.t = 1 ∨ k.t = 2 ∨ k.t = 3 → Ent C s2.mem a (s2.mem GP) k.x na) ∧ (k.t = 2 ∨ k.t = 3 → Ent C s2.mem a (s2.mem GP) k.y nb)) ?_ ?_
  · refine wp_ite (fun c => wp_pure ⟨0, rfl, st1, ena, fun q => ?_⟩) fun c => ?_
    · exfalso
      have c : ((if nw k.t = nw 2 then (1 : W) else 0) ||| if nw k.t = nw 3 then 1 else 0) = 0 := c
      rcases q with q | q <;> rw [q] at c <;> exact absurd c (by decide)
    · have hy : k.y < l := by
        rcases lev with ⟨q, -⟩ | q | q | q | q
        · exact absurd (show ((if nw k.t = nw 2 then (1 : W) else 0) ||| if nw k.t = nw 3 then 1 else 0) = 0 by rw [q]; decide) c
        · exact absurd (show ((if nw k.t = nw 2 then (1 : W) else 0) ||| if nw k.t = nw 3 then 1 else 0) = 0 by rw [q.1]; decide) c
        · exact q.2.2.1
        · exact q.2.2.1
        · exact absurd (show ((if nw k.t = nw 2 then (1 : W) else 0) ||| if nw k.t = nw 3 then 1 else 0) = 0 by rw [q.1]; decide) c
      refine wp_ev (a := nw k.y) (by exact (row s1 st1).2) (wp_callC (N := N) c1 (fun c => kid s1 k.y c1 st1 hy c) ?_)
      rintro nb s2 c2 ⟨h2, e2⟩
      exact wp_pure ⟨nb, rfl, st1.trans h2, fun q => (ena q).grow h2.gr, fun _ => e2⟩
  clear c1 st1 ena s1
  rintro vs s1 ⟨nb, rfl, st1, ena, enb⟩
  -- the place
  have hR1 := st1.rep
  have rx := row s1 st1
  have q3 : (GP : W).toNat = 68719477904 := rfl
  refine wp_ev (a := s1.mem GP) (by show ld64 C s1.mem GP = _; rw [ld64, ite_eq_left (hD.reg.glob _ (by decide) (by decide) (by decide))]) ?_
  refine wp_ite (fun _ => wp_throw (hX _)) fun cc => ?_
  have pal := hR1.al; have plo := hR1.lo; have phi := hR1.hi
  have cc : ¬ (150322806784 : W) ≤ s1.mem GP + 64 := cc
  rw [BitVec.le_def, BitVec.toNat_add, show (150322806784 : W).toNat = PEND from rfl, show (64 : W).toNat = 64 from rfl] at cc
  have hP : Pl C (s1.mem GP) := ⟨pal, by omega, fun q h1 h2 h3 => hD.reg.misc q h1 (by omega) (by omega)⟩
  have hdb : ∀ q : W, q.toNat % 8 = 0 → LB0 ≤ q.toNat → q.toNat < LB1 → C.dom q = true := fun q h1 h2 h3 => hD.reg.misc q h1 (by omega) (by omega)
  obtain ⟨m2, g1, g2, g3, g4⟩ := st32_frame (C := C) (m := s1.mem) 0 (a := s1.mem GP) (by omega) (hP.dom _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))
  refine wp_upd (m := m2) (by exact g1) (wp_popS ?_)
  have e4 := p4 (nf := s1.mem GP) (by omega)
  have hB0 : Bld C (s1.mem GP) s1.mem s1.ffi l { s1 with mem := m2 } [] :=
    ⟨⟨g2, ⟨by omega, by show (s1.mem GP + 4).toNat + 4 * 0 < 2 ^ 64; omega, fun j x hx => by simp [enc] at hx⟩, by show (s1.mem GP).toNat + 4 + 4 * 0 ≤ PEND; omega⟩, no,
      fun q h1 _ => g4 q (ne_of_toNat (by rw [align8_toNat]; omega)), rfl⟩
  -- the end
  have fin : ∀ (s3 : St σ) acc, Bld C (s1.mem GP) s1.mem s1.ffi l s3 acc → Rd a acc (a.lvl l) →
      wp (endT C [s1.mem GP, nb, na, nw k.t, w0, nw l]) (popQ List.tail (popQ (fun vs => vs.tail.tail.tail.tail) (retQ (NfPost C a l s)))) X s3 := fun s3 acc h1 h2 =>
    end_wp hD hX hR1 hP h1 hl (by omega) h2 (hd.same st1.ffi) fun s4 h3 h4 => ⟨st1.trans h3, h4⟩
  have row2 : ld32 C m2 (LVA l) = some (nw k.x) := by
    obtain ⟨e0, -, -⟩ := LvRow.addr h28
    rw [g3 _ (by omega) (ne_of_toNat (by omega))]; exact rx.1
  generalize hs2 : ({ s1 with mem := m2 } : St σ) = s2 at *
  have row2 : ld32 C s2.mem (LVA l) = some (nw k.x) := by rw [← hs2]; exact row2
  clear g1 g2 g3 g4 hs2
  generalize s1.mem GP = p at *
  have arg0 : ∀ m : W → W, ArgsAt C m 0 (([] : List Nat).map nw) := fun m => ⟨by decide, by decide, fun j x hx => by simp at hx⟩
  rcases lev with ⟨ht, hL0⟩ | ⟨ht, -, hx, hL0⟩ | ⟨ht, hx, hy, hL0⟩ | ⟨ht, hx, hy, hL0⟩ | ⟨ht, -, hx, hL0⟩ <;> rw [ht] at fin ⊢ <;> rw [hL0] at fin
  · -- zero
    refine wp_seqS (wp_ite (fun c => absurd (show nw 0 = 4 from c) (by decide)) fun _ => wp_pure ?_)
    refine wp_seqS (wp_ite (fun c => absurd (show nw 0 = 1 from c) (by decide)) fun _ => wp_pure ?_)
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun c => absurd (show ((if nw 0 = 2 then (1 : W) else 0) ||| if nw 0 = 3 then 1 else 0) = 0 by decide) c)
    refine wp_seqS (wp_ite (fun c => absurd (show nw 0 = 3 from c) (by decide)) fun _ => wp_pure ?_)
    exact fin s2 _ hB0 (rd_zero a)
  · -- a successor
    obtain ⟨ts, n1, n2, n3, n4⟩ := (ena (.inl ht)).mono (B := k.x) (Nat.le_refl _)
    have nal := (ena (.inl ht)).al; have nlo := (ena (.inl ht)).lo
    refine wp_seqS (wp_ite (fun c => absurd (show nw 1 = 4 from c) (by decide)) fun _ => wp_pure ?_)
    refine wp_seqS (wp_ite (fun _ => ?_) fun c => absurd (show nw 1 = 1 from rfl) c)
    have h1n : New l ⟨0, 1, []⟩ := ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, by decide, by show 1 ≤ l; omega⟩
    have hadd := Bld.add (X := X) (s := s2.dec) (g := 0) hX hP ⟨hB0.at_, hB0.ok, hB0.fr, hB0.ffi⟩ (by omega) h1n (arg0 _) (by show 0 + 4 * 0 ≤ _; omega)
    refine wp_seqS (wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ => hadd) fun _ s3 _ h3 => wp_pure ?_)
    refine wp_ev (a := nw (4 * (enc ts).length)) (by exact (n1.keep h3.fr hP.al nal (by omega) n2).len) (wp_popS ?_)
    refine cp_wp (kf := fun y => y + 1) (kk := fun k => k + 1) (i := 2) (B := k.x) hX hP (by omega) n1 nal (by omega) n2 n3 h3 (fun k _ => nw_succ k)
      (fun t h hD => ⟨h.srt, h.g, h.a.resolve_left hD, by have := h.k; show t.k + 1 ≤ l; omega⟩) (fun _ _ => rfl) fun T s4 h4 => ?_
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun c => absurd (show ((if nw 1 = 2 then (1 : W) else 0) ||| if nw 1 = 3 then 1 else 0) = 0 by decide) c)
    refine wp_seqS (wp_ite (fun c => absurd (show nw 1 = 3 from c) (by decide)) fun _ => wp_pure ?_)
    exact fin s4 _ h4 (rd_succ n3 n4)
  · -- a maximum
    obtain ⟨ts, n1, n2, n3, n4⟩ := (ena (.inr (.inl ht))).mono (B := l) (by omega)
    have nal := (ena (.inr (.inl ht))).al; have nlo := (ena (.inr (.inl ht))).lo
    obtain ⟨us, u1, u2, u3, u4⟩ := (enb (.inl ht)).mono (B := l) (by omega)
    have ual := (enb (.inl ht)).al; have ulo := (enb (.inl ht)).lo
    refine wp_seqS (wp_ite (fun c => absurd (show nw 2 = 4 from c) (by decide)) fun _ => wp_pure ?_)
    refine wp_seqS (wp_ite (fun c => absurd (show nw 2 = 1 from c) (by decide)) fun _ => wp_pure ?_)
    refine wp_seqS (wp_ite (fun c => absurd (show ((if nw 2 = 2 then (1 : W) else 0) ||| if nw 2 = 3 then 1 else 0) = 0 from c) (by decide)) fun _ => wp_popS ?_)
    have two := hB0.fr
    refine wp_seqI (fun vs s4 => ∃ o b to tb, vs = [o, b, p, nb, na, nw 2, w0, nw l] ∧ Bld C p s1.mem s1.ffi l s4 [] ∧
      (NfAt C s1.mem o to ∧ o.toNat % 8 = 0 ∧ POOL + 8 ≤ o.toNat ∧ o.toNat + 4 + 4 * (enc to).length ≤ p.toNat ∧ ∀ t ∈ to, Ok l t) ∧
      (NfAt C s1.mem b tb ∧ b.toNat % 8 = 0 ∧ POOL + 8 ≤ b.toNat ∧ b.toNat + 4 + 4 * (enc tb).length ≤ p.toNat ∧ ∀ t ∈ tb, Ok l t) ∧
      Rd a (joinL to (live tb)) (.max (a.lvl k.x) (a.lvl k.y))) ?_ ?_
    · refine wp_ite (fun _ => ?_) fun c => absurd (show nw 2 = 2 from rfl) c
      refine wp_ev (a := nw (4 * (enc us).length)) (by exact (u1.keep hB0.fr hP.al ual (by omega) u2).len) ?_
      refine wp_ev (a := nw (4 * (enc ts).length)) (by exact (n1.keep hB0.fr hP.al nal (by omega) n2).len) ?_
      exact wp_ite (fun _ => wp_pure ⟨nb, na, us, ts, rfl, hB0, ⟨u1, ual, ulo, u2, u3⟩, ⟨n1, nal, nlo, n2, n3⟩, rd_max n3 u3 n4 u4⟩)
        fun _ => wp_pure ⟨na, nb, ts, us, rfl, hB0, ⟨n1, nal, nlo, n2, n3⟩, ⟨u1, ual, ulo, u2, u3⟩, rd_max' n3 u3 n4 u4⟩
    rintro vs s3 ⟨o, b, to, tb, rfl, h3, ⟨o1, o2, o3, o4, o5⟩, ⟨b1, b2, b3, b4, b5⟩, hr⟩
    have hcp := Bld.copy (X := X) (nf := p) (b := b) (s := s3.dec) hX hP (by omega) ⟨h3.at_, h3.ok, h3.fr, h3.ffi⟩ (by omega) b1 b5 b2 (by omega) b4
    refine wp_seqS (wp_callC (N := s3.clock) (Nat.le_refl _) (fun _ => hcp)
      fun _ s4 _ h4 => wp_pure ?_)
    refine wp_ite (fun c => absurd (show o = 0 from c) (by rintro rfl; exact absurd o3 (by decide))) fun _ => ?_
    refine wp_ev (a := nw (4 * (enc to).length)) (by exact (o1.keep h4.fr hP.al o2 (by omega) o4).len) (wp_popS ?_)
    refine cp_wp (kf := fun y => y) (kk := fun k => k) (i := 4) (B := l) hX hP (by omega) o1 o2 (by omega) o4 o5 h4 (fun k _ => rfl)
      (fun t h hD => h.new hD) (fun _ _ => rfl) fun T s5 h5 => ?_
    refine wp_seqS (wp_ite (fun c => absurd (show nw 2 = 3 from c) (by decide)) fun _ => wp_pure ?_)
    exact fin s5 _ h5 hr
  · -- an imax
    obtain ⟨ts, n1, n2, n3, n4⟩ := (ena (.inr (.inr ht))).mono (B := l) (by omega)
    have nal := (ena (.inr (.inr ht))).al; have nlo := (ena (.inr (.inr ht))).lo
    obtain ⟨us, u1, u2, u3, u4⟩ := (enb (.inr ht)).mono (B := l) (by omega)
    have ual := (enb (.inr ht)).al; have ulo := (enb (.inr ht)).lo
    refine wp_seqS (wp_ite (fun c => absurd (show nw 3 = 4 from c) (by decide)) fun _ => wp_pure ?_)
    refine wp_seqS (wp_ite (fun c => absurd (show nw 3 = 1 from c) (by decide)) fun _ => wp_pure ?_)
    refine wp_seqS (wp_ite (fun c => absurd (show ((if nw 3 = 2 then (1 : W) else 0) ||| if nw 3 = 3 then 1 else 0) = 0 from c) (by decide)) fun _ => wp_popS ?_)
    refine wp_seqS (wp_ite (fun c => absurd (show nw 3 = 2 from c) (by decide)) fun _ => wp_pure ?_)
    have hcp := Bld.copy (X := X) (nf := p) (b := nb) (s := s2.dec) hX hP (by omega) ⟨hB0.at_, hB0.ok, hB0.fr, hB0.ffi⟩ (by omega) u1 u3 ual (by omega) u2
    refine wp_seqS (wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ => hcp)
      fun _ s4 _ h4 => wp_pure ?_)
    refine wp_ite (fun _ => wp_pure ?_) fun c => absurd (show (0 : W) = 0 from rfl) c
    refine wp_seqS (wp_ite (fun _ => ?_) fun c => absurd (show nw 3 = 3 from rfl) c)
    refine wp_ev (a := nw (4 * (enc us).length)) (by exact (u1.keep h4.fr hP.al ual (by omega) u2).len) (wp_popS ?_)
    refine imu_wp hX hdb hP (by omega) n1 nal (by omega) n2 n3 u1 ual (by omega) u2 u3 h4 fun U s5 h5 => ?_
    exact fin s5 _ h5 (rd_imax n3 u3 n4 u4)
  · -- a parameter
    refine wp_seqS (wp_ite (fun _ => ?_) fun c => absurd (show nw 4 = 4 from rfl) c)
    refine wp_ev (a := nw k.x) (by exact row2) ?_
    have hadd := Bld.add (X := X) (s := s2.dec) (g := 0) hX hP ⟨hB0.at_, hB0.ok, hB0.fr, hB0.ffi⟩ (by omega) (par_new (B := l) hx) (arg0 _) (by show 0 + 4 * 0 ≤ _; omega)
    rw [← nw_succ] at hadd
    refine wp_callC (N := s2.clock) (Nat.le_refl _) (fun _ => hadd) fun _ s3 _ h3 => wp_pure ?_
    refine wp_seqS (wp_ite (fun c => absurd (show nw 4 = 1 from c) (by decide)) fun _ => wp_pure ?_)
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun c => absurd (show ((if nw 4 = 2 then (1 : W) else 0) ||| if nw 4 = 3 then 1 else 0) = 0 by decide) c)
    refine wp_seqS (wp_ite (fun c => absurd (show nw 4 = 3 from c) (by decide)) fun _ => wp_pure ?_)
    exact fin s3 _ h3 (rd_param a hx)

/-- **`lv_nf`** finds or builds the normal form of a level. -/
theorem lv_nf_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {a : Atoms} : ∀ (N : Nat) (s : St σ) l,
    LvRep C s.mem a → NfRep C s.mem a → l < a.nl → DropOk s.ffi relName → s.clock < N → wp (Nm.l_lv_nf C (nw l)) (NfPost C a l s) X s
  | 0, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, _, _, hv, hR, hl, hf, hc => lv_nf_step hctx hD hX (lv_nf_wp hctx hD hX N) hv hR hl hf (Nat.le_of_lt_succ hc)
end
end ConPanqueque.Lift.Nf
#print axioms ConPanqueque.Lift.Nf.end_wp
#print axioms ConPanqueque.Lift.Nf.lv_nf_wp
