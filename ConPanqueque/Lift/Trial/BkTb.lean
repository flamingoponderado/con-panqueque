import ConPanqueque.Lift.Trial.BkTl
import ConPanqueque.Lift.Trial.BkFv
import ConPanqueque.Lift.Trial.BkOp

/-!
# Trial: the tables of a block, as the checker reads them

**`BlE`**: a block as three lists of records of names and terms; `BlE.block` is con-leche's block.  **`Kx.Tab`**: the arrays hold it.  Only the half words that the reader of the record has written are spoken of (`StA`): the program keeps results of its own in the same rows, and `Kx.st32P` says what such a store leaves alone.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche
open NM.L2 (State)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The block -/

structure TyE where
  nm : Name
  lps : List Name
  ty : Expr
  fl : Option IndFlags

structure CtE where
  nm : Name
  lps : List Name
  ty : Expr
  np : Nat
  nf : Nat
  ind : Name

structure RcE where
  nm : Name
  lps : List Name
  ty : Expr
  np : Nat
  nmo : Nat
  nmi : Nat
  ni : Nat
  k : Bool
  rules : List RecRule

/-- The rule prefix and the major premise's place. -/
def RcE.rp (r : RcE) : Nat := r.np + r.nmo + r.nmi
def RcE.mi (r : RcE) : Nat := r.np + r.nmo + r.nmi + r.ni

def TyE.ci (t : TyE) : ConstantInfo := .indInfo ⟨t.nm, t.lps, t.ty⟩ { flags := t.fl }
def CtE.ci (c : CtE) : ConstantInfo := .ctorInfo ⟨c.nm, c.lps, c.ty⟩ c.np c.nf c.ind
def RcE.ci (r : RcE) : ConstantInfo := .recInfo ⟨r.nm, r.lps, r.ty⟩ r.mi r.rp r.k r.rules

structure BlE where
  tys : List TyE
  cts : List CtE
  rcs : List RcE
  np : Nat

def BlE.block (B : BlE) : List ConstantInfo := B.tys.map (·.ci) ++ B.cts.map (·.ci) ++ B.rcs.map (·.ci)

/-! ### Places -/

abbrev rwT (i : Nat) : W := 292058824704 + nw i <<< (6 : Nat)
abbrev rwR (i : Nat) : W := 292059873280 + nw i <<< (6 : Nat)
abbrev rwC (i : Nat) : W := 292066164736 + nw i <<< (6 : Nat)
abbrev rwU (i : Nat) : W := 292074553344 + nw i <<< (4 : Nat)
abbrev plP (o : Nat) : W := 292326211584 + nw o <<< (2 : Nat)

theorem sh6 {i : Nat} (h : i < 2 ^ 20) : (nw i <<< (6 : Nat) : W).toNat = 64 * i := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega

theorem rw_at {T : W} {i : Nat} (hT : T.toNat < 2 ^ 40) (hi : i < 2 ^ 20) {o : W} (ho : o.toNat < 64) : (T + nw i <<< (6 : Nat) + o).toNat = T.toNat + 64 * i + o.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_add, sh6 hi]; omega

theorem rw_at0 {T : W} {i : Nat} (hT : T.toNat < 2 ^ 40) (hi : i < 2 ^ 20) : (T + nw i <<< (6 : Nat)).toNat = T.toNat + 64 * i := by
  rw [BitVec.toNat_add, sh6 hi]; omega

theorem ru_at {i : Nat} (hi : i < 2 ^ 21) {o : W} (ho : o.toNat < 16) : (rwU i + o).toNat = 292074553344 + 16 * i + o.toNat := by
  have : (nw i <<< (4 : Nat) : W).toNat = 16 * i := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_add, BitVec.toNat_add, this, show (292074553344 : W).toNat = 292074553344 from rfl]; omega

theorem pl_at {o : Nat} (ho : o < 2 ^ 30) : (plP o).toNat = 292326211584 + 4 * o := by
  have : (nw o <<< (2 : Nat) : W).toNat = 4 * o := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_add, this, show (292326211584 : W).toNat = 292326211584 from rfl]; omega

theorem pl_add {o j : Nat} (h : o + j < 2 ^ 30) : plP o + nw j <<< (2 : Nat) = plP (o + j) := ad4_ad4 292326211584 (by omega) (by omega) (by omega)

/-- **The half words that the reader of the record has written** and that stay; `pl` is the fill of the pool then. -/
def StA (pl : Nat) (a : W) : Prop :=
  (∃ i o, i < 16384 ∧ (o = 0 ∨ o = 4 ∨ o = 16 ∨ o = 20 ∨ o = 40) ∧ a.toNat = 292058824704 + 64 * i + o) ∨
  (∃ i o, i < 16384 ∧ (o ≤ 48 ∧ o % 4 = 0) ∧ a.toNat = 292059873280 + 64 * i + o) ∨
  (∃ i o, i < 65536 ∧ (o ≤ 20 ∧ o % 4 = 0 ∨ o = 32 ∨ o = 36) ∧ a.toNat = 292066164736 + 64 * i + o) ∨
  (∃ i o, i < 1048576 ∧ (o ≤ 8 ∧ o % 4 = 0) ∧ a.toNat = 292074553344 + 16 * i + o) ∨
  ∃ o, o < pl ∧ pl ≤ 134217728 ∧ a.toNat = 292326211584 + 4 * o

/-- The words where the tables lie. -/
def TbA (q : W) : Prop := 292058824704 ≤ q.toNat ∧ q.toNat < 292863082496

theorem StA.num {pl : Nat} {a : W} (h : StA pl a) : a.toNat % 4 = 0 ∧ TbA a ∧ TbA (align8 a) := by
  have e := align8_toNat a
  unfold TbA
  rcases h with ⟨i, o, h1, h2, h3⟩ | ⟨i, o, h1, h2, h3⟩ | ⟨i, o, h1, h2, h3⟩ | ⟨i, o, h1, h2, h3⟩ | ⟨o, h1, h2, h3⟩ <;> omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **A half word of the block's memory is written.** -/
theorem Kx.st32P (x : Kx V G g0 s) {k : Nat} {a : W} (v : W) (h4 : a.toNat % 4 = 0) (h1 : 292057776128 ≤ a.toNat) (h2 : a.toNat < 295279001600) : ∃ m', ConPanqueque.Lift.st32 C s.mem a v = some m' ∧
    ld32 C m' a = some (lo32 v) ∧ (∀ b : W, b.toNat % 4 = 0 → b ≠ a → ld32 C m' b = ld32 C s.mem b) ∧ (∀ q, q ≠ align8 a → m' q = s.mem q) ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), x.Le k (fun q => q = align8 a) y ∧ y.top = x.top := by
  have e := align8_toNat a
  obtain ⟨m', e1, e2, e3, e4⟩ := st32_frame (C := C) (m := s.mem) (a := a) v h4 (G.hA _ (by omega) (by omega) (by omega))
  obtain ⟨y, h3, h5, -⟩ := x.pln (s' := ⟨m', s.clock, s.ffi⟩) (Z := fun q => q = align8 a) (k := k) (.refl _) (fun q hq => e4 q hq) (fun q hq => by subst hq; unfold Pln Cel BvW; omega) fun q hq h => by subst hq; unfold Arn at h; omega
  exact ⟨m', e1, e2, e3, e4, y, h3, h5⟩

/-! ### Rows -/

/-- Names at the place `o` of the pool. -/
def Kx.Np (x : Kx V G g0 s) (pl : Nat) (o n : W) (ns : List Name) : Prop :=
  ∃ k, o = nw k ∧ n = nw ns.length ∧ k + ns.length ≤ pl ∧ ∀ j (h : j < ns.length), ∃ w, ld32 C s.mem (plP (k + j)) = some w ∧ x.Nm w ns[j]

/-- A half word that is a number below 2^30. -/
def Num (m : W → W) (C : Ctx) (a : W) (n : Nat) : Prop := ld32 C m a = some (nw n) ∧ n < 1073741824

structure Kx.TyR (x : Kx V G g0 s) (pl i : Nat) (t : TyE) : Prop where
  nm : ∃ w, ld32 C s.mem (rwT i + 0) = some w ∧ x.Nm w t.nm ∧ w ≠ 0
  ty : ∃ w, ld32 C s.mem (rwT i + 4) = some w ∧ x.D w t.ty
  lp : ∃ o n, ld32 C s.mem (rwT i + 16) = some o ∧ ld32 C s.mem (rwT i + 20) = some n ∧ x.Np pl o n t.lps
  fl : ∃ w, ld32 C s.mem (rwT i + 40) = some w ∧ ∀ f, t.fl = some f → ((w.getLsbD 0 = f.isImpredicative ∧ w.getLsbD 1 = f.isK) ∧ (w.getLsbD 2 = f.hasProjections ∧ w.getLsbD 3 = f.hasEta) ∧ w.getLsbD 4 = f.hasLargeElim)

structure Kx.CtR (x : Kx V G g0 s) (pl i : Nat) (c : CtE) : Prop where
  nm : ∃ w, ld32 C s.mem (rwC i + 0) = some w ∧ x.Nm w c.nm ∧ w ≠ 0
  ty : ∃ w, ld32 C s.mem (rwC i + 4) = some w ∧ x.D w c.ty
  nf : Num s.mem C (rwC i + 8) c.nf
  np : Num s.mem C (rwC i + 12) c.np
  lp : ∃ o n, ld32 C s.mem (rwC i + 16) = some o ∧ ld32 C s.mem (rwC i + 20) = some n ∧ x.Np pl o n c.lps

structure Kx.RuR (x : Kx V G g0 s) (k : Nat) (r : RecRule) : Prop where
  nm : ∃ w, ld32 C s.mem (rwU k + 0) = some w ∧ x.Nm w r.ctor ∧ w ≠ 0
  nf : Num s.mem C (rwU k + 4) r.nfields
  rh : ∃ w, ld32 C s.mem (rwU k + 8) = some w ∧ x.D w r.rhs
  fi : r.fire = .plain

structure Kx.RcR (x : Kx V G g0 s) (pl i : Nat) (r : RcE) : Prop where
  nm : ∃ w, ld32 C s.mem (rwR i + 0) = some w ∧ x.Nm w r.nm ∧ w ≠ 0
  ty : ∃ w, ld32 C s.mem (rwR i + 4) = some w ∧ x.D w r.ty
  np : Num s.mem C (rwR i + 8) r.np
  mo : Num s.mem C (rwR i + 12) r.nmo
  mi : Num s.mem C (rwR i + 16) r.nmi
  ni : Num s.mem C (rwR i + 20) r.ni
  lp : ∃ o n, ld32 C s.mem (rwR i + 24) = some o ∧ ld32 C s.mem (rwR i + 28) = some n ∧ x.Np pl o n r.lps
  ru : ∃ r0, ld32 C s.mem (rwR i + 32) = some (nw r0) ∧ ld32 C s.mem (rwR i + 36) = some (nw r.rules.length) ∧ r0 + r.rules.length ≤ 1048576 ∧ ∀ k (h : k < r.rules.length), x.RuR (r0 + k) r.rules[k]
  k : ∃ w, ld32 C s.mem (rwR i + 48) = some w ∧ w = if r.k then 1 else 0

/-- **The arrays hold the block.** -/
structure Kx.Tab (x : Kx V G g0 s) (pl : Nat) (B : BlE) : Prop where
  nt : s.mem 292057776128 = nw B.tys.length
  nc : s.mem 292057776136 = nw B.cts.length
  nr : s.mem 292057776144 = nw B.rcs.length
  np : s.mem 292057776168 = nw B.np
  hf : ∃ b : Bool, s.mem 292057776240 = (if b then 1 else 0) ∧ (b = true → ∀ t ∈ B.tys, t.fl.isSome = true) ∧ (b = false → ∀ t ∈ B.tys, t.fl = none)
  ntl : B.tys.length ≤ 16384
  ncl : B.cts.length ≤ 65536
  nrl : B.rcs.length ≤ 16384
  npl : B.np < 1073741824
  pll : pl ≤ 134217728
  ty : ∀ i (h : i < B.tys.length), x.TyR pl i B.tys[i]
  ct : ∀ i (h : i < B.cts.length), x.CtR pl i B.cts[i]
  rc : ∀ i (h : i < B.rcs.length), x.RcR pl i B.rcs[i]

/-- The cells that the relation reads. -/
def TbC (q : W) : Prop := q = 292057776128 ∨ q = 292057776136 ∨ q = 292057776144 ∨ q = 292057776168 ∨ q = 292057776240

/-- The fill of the pool may grow. -/
theorem Kx.Np.mono {x : Kx V G g0 s} {pl pl' : Nat} {o n : W} {ns : List Name} (h : x.Np pl o n ns) (hp : pl ≤ pl') : x.Np pl' o n ns := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h
  exact ⟨k, h1, h2, by omega, h4⟩

/-- **The relation looks at its own half words only.** -/
theorem Kx.Tab.cong {x : Kx V G g0 s} {pl : Nat} {B : BlE} (h : x.Tab pl B) {y : Kx V G g0 s'} (hd : ∀ {w t}, x.D w t → y.D w t) (hn : ∀ {w n}, x.Nm w n → y.Nm w n)
    (hw : ∀ a, StA pl a → ld32 C s'.mem a = ld32 C s.mem a) (hc : ∀ q, TbC q → s'.mem q = s.mem q) : y.Tab pl B := by
  have hp := h.pll
  have k0 : (292058824704 : W).toNat = 292058824704 := rfl
  have k1 : (292059873280 : W).toNat = 292059873280 := rfl
  have k2 : (292066164736 : W).toNat = 292066164736 := rfl
  have pool : ∀ {o n ns}, x.Np pl o n ns → y.Np pl o n ns := fun ⟨k, h1, h2, h3, h4⟩ => ⟨k, h1, h2, h3, fun j hj => by
    obtain ⟨w, w1, w2⟩ := h4 j hj
    exact ⟨w, (hw _ (.inr (.inr (.inr (.inr ⟨k + j, by omega, hp, pl_at (by omega)⟩))))).trans w1, hn w2⟩⟩
  have tA : ∀ {i}, i < B.tys.length → ∀ (o : W) (o' : Nat), o.toNat = o' → (o' = 0 ∨ o' = 4 ∨ o' = 16 ∨ o' = 20 ∨ o' = 40) → ld32 C s'.mem (rwT i + o) = ld32 C s.mem (rwT i + o) := fun {i} hi o o' e ho => by
    have := h.ntl
    exact hw _ (.inl ⟨i, o', by omega, ho, by rw [rw_at (by omega) (by omega) (by omega), e, k0]⟩)
  have rA : ∀ {i}, i < B.rcs.length → ∀ (o : W) (o' : Nat), o.toNat = o' → (o' ≤ 48 ∧ o' % 4 = 0) → ld32 C s'.mem (rwR i + o) = ld32 C s.mem (rwR i + o) := fun {i} hi o o' e ho => by
    have := h.nrl
    exact hw _ (.inr (.inl ⟨i, o', by omega, ho, by rw [rw_at (by omega) (by omega) (by omega), e, k1]⟩))
  have cA : ∀ {i}, i < B.cts.length → ∀ (o : W) (o' : Nat), o.toNat = o' → (o' ≤ 20 ∧ o' % 4 = 0 ∨ o' = 32 ∨ o' = 36) → ld32 C s'.mem (rwC i + o) = ld32 C s.mem (rwC i + o) := fun {i} hi o o' e ho => by
    have := h.ncl
    exact hw _ (.inr (.inr (.inl ⟨i, o', by omega, ho, by rw [rw_at (by omega) (by omega) (by omega), e, k2]⟩)))
  have uA : ∀ {i}, i < 1048576 → ∀ (o : W) (o' : Nat), o.toNat = o' → (o' ≤ 8 ∧ o' % 4 = 0) → ld32 C s'.mem (rwU i + o) = ld32 C s.mem (rwU i + o) := fun {i} hi o o' e ho =>
    hw _ (.inr (.inr (.inr (.inl ⟨i, o', hi, ho, by rw [ru_at (by omega) (by omega), e]⟩))))
  refine { nt := (hc _ (.inl rfl)).trans h.nt, nc := (hc _ (.inr (.inl rfl))).trans h.nc, nr := (hc _ (.inr (.inr (.inl rfl)))).trans h.nr, np := (hc _ (.inr (.inr (.inr (.inl rfl))))).trans h.np
           hf := by rw [hc _ (.inr (.inr (.inr (.inr rfl))))]; exact h.hf
           ntl := h.ntl, ncl := h.ncl, nrl := h.nrl, npl := h.npl, pll := hp, ty := fun i hi => ?_, ct := fun i hi => ?_, rc := fun i hi => ?_ }
  · obtain ⟨⟨a, a1, a2⟩, ⟨b, b1, b2⟩, ⟨o, n, c1, c2, c3⟩, ⟨f, f1, f2⟩⟩ := h.ty i hi
    exact ⟨⟨a, (tA hi 0 0 rfl (by omega)).trans a1, hn a2.1, a2.2⟩, ⟨b, (tA hi 4 4 rfl (by omega)).trans b1, hd b2⟩, ⟨o, n, (tA hi 16 16 rfl (by omega)).trans c1, (tA hi 20 20 rfl (by omega)).trans c2, pool c3⟩, f, (tA hi 40 40 rfl (by omega)).trans f1, f2⟩
  · obtain ⟨⟨a, a1, a2⟩, ⟨b, b1, b2⟩, n1, n2, ⟨o, n, c1, c2, c3⟩⟩ := h.ct i hi
    exact ⟨⟨a, (cA hi 0 0 rfl (by omega)).trans a1, hn a2.1, a2.2⟩, ⟨b, (cA hi 4 4 rfl (by omega)).trans b1, hd b2⟩, ⟨(cA hi 8 8 rfl (by omega)).trans n1.1, n1.2⟩, ⟨(cA hi 12 12 rfl (by omega)).trans n2.1, n2.2⟩,
      ⟨o, n, (cA hi 16 16 rfl (by omega)).trans c1, (cA hi 20 20 rfl (by omega)).trans c2, pool c3⟩⟩
  · obtain ⟨⟨a, a1, a2⟩, ⟨b, b1, b2⟩, n1, n2, n3, n4, ⟨o, n, c1, c2, c3⟩, ⟨r0, d1, d2, d3, d4⟩, ⟨f, f1, f2⟩⟩ := h.rc i hi
    refine ⟨⟨a, (rA hi 0 0 rfl (by omega)).trans a1, hn a2.1, a2.2⟩, ⟨b, (rA hi 4 4 rfl (by omega)).trans b1, hd b2⟩, ⟨(rA hi 8 8 rfl (by omega)).trans n1.1, n1.2⟩, ⟨(rA hi 12 12 rfl (by omega)).trans n2.1, n2.2⟩,
      ⟨(rA hi 16 16 rfl (by omega)).trans n3.1, n3.2⟩, ⟨(rA hi 20 20 rfl (by omega)).trans n4.1, n4.2⟩, ⟨o, n, (rA hi 24 24 rfl (by omega)).trans c1, (rA hi 28 28 rfl (by omega)).trans c2, pool c3⟩,
      ⟨r0, (rA hi 32 32 rfl (by omega)).trans d1, (rA hi 36 36 rfl (by omega)).trans d2, d3, fun k hk => ?_⟩, f, (rA hi 48 48 rfl (by omega)).trans f1, f2⟩
    obtain ⟨⟨a, a1, a2⟩, n1, ⟨b, b1, b2⟩, fi⟩ := d4 k hk
    exact ⟨⟨a, (uA (by omega) 0 0 rfl (by omega)).trans a1, hn a2.1, a2.2⟩, ⟨(uA (by omega) 4 4 rfl (by omega)).trans n1.1, n1.2⟩, ⟨b, (uA (by omega) 8 8 rfl (by omega)).trans b1, hd b2⟩, fi⟩

/-- The tables go on when their words are left alone. -/
theorem Kx.Le.tab {k : Nat} {Z : W → Prop} {x : Kx V G g0 s} {y : Kx V G g0 s'} (h : x.Le k Z y) {pl : Nat} {B : BlE} (ht : x.Tab pl B) (hz : ∀ q, Z q → ¬ TbA q ∧ ¬ TbC q) : y.Tab pl B :=
  ht.cong (fun d => h.den d) (fun d => h.nm d)
    (fun a ha => ld32_congr ha.num.1 (h.ps _ (by have := ha.num.2.2; unfold TbA at this; unfold Pst; omega) fun q => (hz _ q).1 ha.num.2.2))
    fun q hq => h.ps _ (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> (unfold Pst; decide)) fun z => (hz _ z).2 hq

/-- **A result kept in a row** (or in the free part of the pool). -/
theorem Kx.Tab.put {x : Kx V G g0 s} {pl : Nat} {B : BlE} (h : x.Tab pl B) {a : W} (v : W) (h4 : a.toNat % 4 = 0) (ha : TbA a) (hn : ¬ StA pl a) : ∃ m', ConPanqueque.Lift.st32 C s.mem a v = some m' ∧
    ld32 C m' a = some (lo32 v) ∧ (∀ b : W, b.toNat % 4 = 0 → b ≠ a → ld32 C m' b = ld32 C s.mem b) ∧ ∃ y : Kx V G g0 (⟨m', s.clock, s.ffi⟩ : St σ), (∀ k, x.Le k TbA y) ∧ y.top = x.top ∧ y.Tab pl B := by
  unfold TbA at ha
  have e := align8_toNat a
  obtain ⟨m', e1, e2, e3, e4, y, h3, h5⟩ := x.st32P (k := x.top) v h4 (by omega) (by omega)
  have hal : ∀ q, q = align8 a → TbA q := fun q hq => by subst hq; unfold TbA; omega
  have hle : ∀ k, x.Le k TbA y := fun k => by
    have h4 : x.Le x.top TbA y := h3.mono (Nat.le_refl _) hal
    exact { h4 with ar := fun q q1 q2 => e4 q fun q3 => by have := hal q q3; unfold TbA at this; unfold Arn at q1; omega }
  exact ⟨m', e1, e2, e3, y, hle, h5, h.cong (fun d => h3.den d) (fun d => h3.nm d) (fun b hb => e3 b hb.num.1 fun q => hn (q ▸ hb)) fun q hq => e4 q fun q3 => by
    have := hal q q3; unfold TbA at this; rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)⟩

/-- Names of the pool as names at an address. -/
theorem Kx.Np.at {x : Kx V G g0 s} {pl : Nat} {o n : W} {ns : List Name} (h : x.Np pl o n ns) (hp : pl ≤ 134217728) {j : Nat} (hj : j < ns.length) : ∃ w, ld32 C s.mem (292326211584 + o <<< (2 : Nat) + nw j <<< (2 : Nat)) = some w ∧ x.Nm w ns[j] := by
  obtain ⟨k, rfl, -, h3, h4⟩ := h
  rw [show (292326211584 : W) + nw k <<< (2 : Nat) + nw j <<< (2 : Nat) = plP (k + j) from pl_add (by omega)]
  exact h4 j hj
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.Tab.cong
#print axioms ConPanqueque.Lift.Front.Kx.Le.tab
#print axioms ConPanqueque.Lift.Front.Kx.Tab.put
