import ConPanqueque.Lift.Trial.BigTrim
import ConPanqueque.Lift.Trial.StoreInit

/-!
# Trial: new tables, and `nm_init`

`Virgin C m p`: the table space from `p` on is untouched.  `new64_wp`, `new8_wp`, `new4_wp`: `tab_new` makes an empty
table of each of the three kinds there and moves the pointer behind it.
-/

namespace ConPanqueque.Lift.Start
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial ConPanqueque.Lift.Memo
open ConPanqueque.Lift.Stores (TABP TABB tabP tabMem tab_new_wp tabMem_ne)

variable {σ : Type}

/-- From `p` on the table space is untouched. -/
structure Virgin (m : W → W) (p : W) : Prop where
  ptr : tabP m = p
  zero : ∀ a : W, a.toNat % 8 = 0 → p.toNat ≤ a.toNat → a.toNat < 273804165120 → m a = 0

/-- The words `tab_new` writes. -/
def NewOwn (d a : W) : Prop := a = TABP ∨ (d.toNat ≤ a.toNat ∧ a.toNat < d.toNat + 64)

/-- The words of the new descriptor. -/
structure Words (m : W → W) (d p : W) (ib cap sh : Nat) : Prop where
  w0 : m d = p
  w8 : m (d + 8) = BitVec.ofNat 64 (64 - ib)
  w16 : m (d + 16) = p + BitVec.ofNat 64 (2 ^ (ib + sh))
  w24 : m (d + 24) = 0
  w32 : m (d + 32) = BitVec.ofNat 64 (2 ^ (ib - 1))
  w40 : m (d + 40) = p + BitVec.ofNat 64 (2 ^ (cap + sh))
  w48 : m (d + 48) = BitVec.ofNat 64 ib ||| BitVec.ofNat 64 cap <<< (8 : Nat)
  w56 : m (d + 56) = BitVec.ofNat 64 ib

theorem tab_new_words {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {d p : W} {ib cap sh : Nat}
    (hG : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → C.dom a = true)
    (hd : d.toNat % 8 = 0) (d1 : 68719476840 ≤ d.toNat) (d2 : d.toNat + 64 ≤ 68719484928)
    (hV : Virgin s.mem p) (hp : 68719484928 ≤ p.toNat) (hi : 1 ≤ ib) (hic : ib ≤ cap) (hc : cap + sh ≤ 32)
    (hroom : p.toNat + 2 * 2 ^ (cap + sh) ≤ 264140488704) :
    wp (Nm.l_tab_new C d (BitVec.ofNat 64 ib) (BitVec.ofNat 64 cap) (BitVec.ofNat 64 sh))
      (fun _ s' => s'.ffi = s.ffi ∧ Words s'.mem d p ib cap sh ∧
        Virgin s'.mem (p + BitVec.ofNat 64 (2 * 2 ^ (cap + sh))) ∧
        ∀ a, ¬ NewOwn d a → s'.mem a = s.mem a) X s := by
  have h1w : (1 : W).toNat = 1 := rfl
  have eT : TABP.toNat = 68719476832 := rfl
  have k1 : (BitVec.ofNat 64 cap + BitVec.ofNat 64 sh).toNat = cap + sh := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have k2 : (BitVec.ofNat 64 ib + BitVec.ofNat 64 sh).toNat = ib + sh := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have k3 : (BitVec.ofNat 64 ib - 1).toNat = ib - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h1w]; omega
  have k4 : 64 - BitVec.ofNat 64 ib = BitVec.ofNat 64 (64 - ib) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (64 : W).toNat = 64 from rfl]; omega
  have sh1 : ∀ n : Nat, n ≤ 32 → (1 : W) <<< n = BitVec.ofNat 64 (2 ^ n) := fun n hn => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, h1w, Nat.one_shiftLeft, BitVec.toNat_ofNat]
  have hsz : (BitVec.ofNat 64 (2 ^ (cap + sh))).toNat = 2 ^ (cap + sh) := by
    rw [BitVec.toNat_ofNat]; omega
  have hq : p + (1 : W) <<< (cap + sh) + (1 : W) <<< (cap + sh) = p + BitVec.ofNat 64 (2 * 2 ^ (cap + sh)) := by
    rw [sh1 _ hc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hqn : (p + BitVec.ofNat 64 (2 * 2 ^ (cap + sh))).toNat = p.toNat + 2 * 2 ^ (cap + sh) :=
    addK p _ (by omega)
  refine (tab_new_wp (hG _ (by decide) (by decide) (by decide)) (fun k hk => ?_) (by rw [k1]; omega) (by rw [k2]; omega)
    (by rw [k3]; omega) ?_).imp ?_ fun _ _ _ x => x
  · have := addK d (8 * k) (by omega); exact hG _ (by omega) (by omega) (by omega)
  · rw [hV.ptr, k1, hq, BitVec.lt_def, hqn, show (264140488704 : W).toNat = 264140488704 from rfl]; omega
  rintro _ _ rfl
  have out : ∀ a, ¬ NewOwn d a → tabMem s.mem d (BitVec.ofNat 64 ib) (BitVec.ofNat 64 cap) (BitVec.ofNat 64 sh) a = s.mem a :=
    fun a ha => by
      simp only [NewOwn, not_or] at ha
      exact tabMem_ne (by omega) (by omega) ha.1
  have up : ∀ (m : W → W) (a w c : W), upd1 m a w c = if c.toNat = a.toNat then w else m c :=
    fun m a w c => by simp only [upd1, BitVec.toNat_inj]
  have e8 : (d + 8).toNat = d.toNat + 8 := addK d 8 (by omega)
  have e16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
  have e24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  have e32 : (d + 32).toNat = d.toNat + 32 := addK d 32 (by omega)
  have e40 : (d + 40).toNat = d.toNat + 40 := addK d 40 (by omega)
  have e48 : (d + 48).toNat = d.toNat + 48 := addK d 48 (by omega)
  have e56 : (d + 56).toNat = d.toNat + 56 := addK d 56 (by omega)
  have o8 : (d + BitVec.ofNat 64 8).toNat = d.toNat + 8 := e8
  have o16 : (d + BitVec.ofNat 64 16).toNat = d.toNat + 16 := e16
  have o24 : (d + BitVec.ofNat 64 24).toNat = d.toNat + 24 := e24
  have o32 : (d + BitVec.ofNat 64 32).toNat = d.toNat + 32 := e32
  have o40 : (d + BitVec.ofNat 64 40).toNat = d.toNat + 40 := e40
  have o48 : (d + BitVec.ofNat 64 48).toNat = d.toNat + 48 := e48
  have o56 : (d + BitVec.ofNat 64 56).toNat = d.toNat + 56 := e56
  have dT : ¬ d.toNat = 68719476832 ∧ ¬ d.toNat + 8 = 68719476832 ∧ ¬ d.toNat + 16 = 68719476832 ∧
      ¬ d.toNat + 24 = 68719476832 ∧ ¬ d.toNat + 32 = 68719476832 ∧ ¬ d.toNat + 40 = 68719476832 := by omega
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := dT
  have tT : ∀ j, ¬ 68719476832 = d.toNat + j := by intro j; omega
  have t0' : ¬ 68719476832 = d.toNat := tT 0
  generalize hM : tabMem s.mem d (BitVec.ofNat 64 ib) (BitVec.ofNat 64 cap) (BitVec.ofNat 64 sh) = M at out ⊢
  simp only [tabMem, hV.ptr, k1, k2, k3, hq] at hM
  rw [k4, sh1 _ hc, sh1 (ib + sh) (by omega), sh1 (ib - 1) (by omega)] at hM
  refine ⟨rfl, ?_, ⟨?_, fun a a1 a2 a3 => ?_⟩, out⟩
  · show Words M d p ib cap sh
    subst hM
    constructor <;> simp only [up, e8, e16, e24, e32, e40, e48, e56, o8, o16, o24, o32, o40, o48, o56, eT] <;> simp [t0, t1, t2, t3, t4, t5]
  · have : M TABP = p + BitVec.ofNat 64 (2 * 2 ^ (cap + sh)) := by
      subst hM
      simp only [up, e8, e16, e24, e32, e40, e48, e56, o8, o16, o24, o32, o40, o48, o56, eT]; simp [tT, t0']
    show tabP M = _
    rw [tabP, this, ite_eq_right fun e => ?_]
    have := congrArg BitVec.toNat e
    rw [hqn, show (0 : W).toNat = 0 from rfl] at this; omega
  · show M a = 0
    rw [hqn] at a2
    rw [out a (by
      rintro (q | q)
      · have := congrArg BitVec.toNat q; omega
      · omega)]
    exact hV.zero a a1 (by omega) a3

/-! ### The three kinds -/

/-- An empty table. -/
def Fresh (C : Ctx) (m : W → W) (d p : W) (cap sh : Nat) : Prop :=
  if sh = 2 then T64.Tab4 C m d p cap 0 else if sh = 3 then T8.Set8 C m d p cap (fun _ => False) 0
  else T64.Map64 C m d p cap fun _ => 0

theorem fresh_of {C : Ctx} {m : W → W} {d p : W} {ib cap sh : Nat} (hG : Region.Dom C)
    (hd : d.toNat % 8 = 0) (d1 : 68719476840 ≤ d.toNat) (d2 : d.toNat + 64 ≤ 68719484928)
    (hp : 148176371712 ≤ p.toNat) (hal : p.toNat % 8 = 0)
    (hs : (sh = 2 ∧ ib = 16) ∨ (sh = 3 ∧ 3 ≤ ib) ∨ (sh = 4 ∧ 2 ≤ ib)) (hic : ib ≤ cap) (hc : cap ≤ 28)
    (hroom : p.toNat + 2 * 2 ^ (cap + sh) ≤ 264140488704)
    (hw : Words m d p ib cap sh)
    (hz : ∀ a : W, a.toNat % 8 = 0 → p.toNat ≤ a.toNat → a.toNat < p.toNat + 2 * 2 ^ (cap + sh) → m a = 0) :
    Fresh C m d p cap sh := by
  have dd : ∀ a : W, a.toNat % 8 = 0 → d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → C.dom a = true :=
    fun a a1 a2 a3 => hG.glob a a1 (by omega) (by omega)
  have dp : ∀ a : W, a.toNat % 8 = 0 → p.toNat ≤ a.toNat → a.toNat < 273804165120 → C.dom a = true :=
    fun a a1 a2 a3 => hG.misc a a1 (by omega) a3
  have hpc : 2 ^ cap ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hc
  have hpi : 2 ^ ib ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hic
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · show T64.Tab4 C m d p cap 0
    have e1 : 2 ^ (cap + 2) = 4 * 2 ^ cap := by rw [Nat.pow_add, Nat.mul_comm]
    rw [e1] at hroom hz
    have hnb : (p + BitVec.ofNat 64 (2 ^ (cap + 2))).toNat = p.toNat + 4 * 2 ^ cap := by
      rw [e1]; exact addK p _ (by omega)
    obtain ⟨N, hN⟩ : ∃ N, 2 ^ cap = 2 * N := ⟨2 ^ (cap - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
    refine ⟨p, _, 16, ?_, hw.w24, by decide, fun _ a a1 a2 a3 => hz a a1 (by omega) (by omega), .inl ⟨rfl, hnb⟩⟩
    exact {
      lo := by decide
      le := hic
      cap_le := hc
      b1 := ⟨hal, by omega, fun a a1 a2 a3 => dp a a1 a2 (by omega)⟩
      b2 := ⟨by omega, by omega, fun a a1 a2 a3 => dp a a1 (by omega) (by omega)⟩
      ap := by simp only [Apart]; omega
      db := by simp only [Apart]; omega
      dn := by simp only [Apart]; omega
      d_al := hd
      d_fits := by omega
      d_dom := dd
      p0 := hw.w0
      p1 := hw.w8
      p2 := hw.w16
      p4 := hw.w32
      p5 := hw.w40
      p6 := hw.w48
      p7 := hw.w56
      z1 := fun a a1 a2 a3 => hz a a1 (by omega) (by omega)
      z2 := fun a a1 a2 a3 => hz a a1 (by omega) (by omega) }
  · show T8.Set8 C m d p cap (fun _ => False) 0
    have e1 : ∀ n, 2 ^ (n + 3) = 8 * 2 ^ n := fun n => by rw [Nat.pow_add, Nat.mul_comm]
    rw [e1] at hroom hz
    have hL : T8.Lay C d p cap := ⟨hc, hal, by omega, fun a a1 a2 a3 => dp a a1 a2 (by omega), hd, by omega, dd, by
      simp only [Apart]; omega⟩
    have hS : T8.Sides p cap p (p + BitVec.ofNat 64 (2 ^ (cap + 3))) := .inl ⟨rfl, by rw [e1]; rfl⟩
    refine ⟨ib, p, _, ib, _, T8.Rep.empty hL h2 (Nat.le_refl _) hic hS ⟨hw.w0, hw.w8, ?_, hw.w24, hw.w32, hw.w40,
      hw.w48, hw.w56⟩ (fun j hj => ?_) (fun j hj => ?_), ?_, (OA.load_replicate _).symm, fun x => ⟨fun q => q.elim,
      fun ⟨j, hj⟩ => absurd hj OA.replicate_get⟩⟩
    · exact hw.w16.trans (by rw [e1]; rfl)
    · obtain ⟨q, -⟩ := hS.slot hL hj; exact hz _ (by omega) (by omega) (by omega)
    · obtain ⟨q, -⟩ := hS.symm.slot hL hj
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hS.facts hL
      exact hz _ (by omega) (by omega) (by omega)
    · rw [OA.load_replicate]; exact Nat.zero_le _
  · show T64.Map64 C m d p cap fun _ => 0
    have e1 : ∀ n, 2 ^ (n + 4) = 16 * 2 ^ n := fun n => by rw [Nat.pow_add, Nat.mul_comm]
    rw [e1] at hroom hz
    have hL : T64.Lay C d p cap := ⟨hc, hal, by omega, fun a a1 a2 a3 => dp a a1 a2 (by omega), hd, by omega, dd, by
      simp only [Apart]; omega⟩
    have hS : T64.Sides p cap p (p + BitVec.ofNat 64 (2 ^ (cap + 4))) := .inl ⟨rfl, by rw [e1]; rfl⟩
    refine T64.Map64.empty hL h2 (Nat.le_refl _) hic hS ⟨hw.w0, hw.w8, ?_, hw.w24, hw.w32, hw.w40, hw.w48, hw.w56⟩
      (fun j hj => ?_) (fun j hj => ?_)
    · exact hw.w16.trans (by rw [e1]; rfl)
    · obtain ⟨q, -⟩ := hS.slot hL hj; exact hz _ (by omega) (by omega) (by omega)
    · obtain ⟨q, -⟩ := hS.symm.slot hL hj
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hS.facts hL
      exact hz _ (by omega) (by omega) (by omega)

/-! ### Several tables -/

/-- A table: descriptor, first area, size limit, width of a slot (log 2). -/
structure NT where
  d : W
  p : W
  cap : Nat
  sh : Nat
  deriving DecidableEq

/-- It lies where tables lie. -/
def NT.Good (t : NT) : Prop :=
  t.d.toNat % 8 = 0 ∧ 68719476840 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719484928 ∧ 148176371712 ≤ t.p.toNat ∧
    t.p.toNat % 8 = 0 ∧ (t.sh = 2 ∨ t.sh = 3 ∨ t.sh = 4) ∧ t.cap ≤ 28 ∧
    t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ≤ 264140488704

instance (t : NT) : Decidable t.Good := by unfold NT.Good; infer_instance

def Fresh' (C : Ctx) (m : W → W) (t : NT) : Prop := Fresh C m t.d t.p t.cap t.sh

theorem lay8 {C : Ctx} (hG : Region.Dom C) {d p : W} {cap : Nat} (h : NT.Good ⟨d, p, cap, 3⟩) : T8.Lay C d p cap := by
  obtain ⟨g1, g2, g3, g4, g5, -, g7, g8⟩ := h
  dsimp only at g1 g2 g3 g4 g5 g7 g8
  have e1 : 2 ^ (cap + 3) = 8 * 2 ^ cap := by rw [Nat.pow_add, Nat.mul_comm]
  rw [e1] at g8
  exact ⟨g7, g5, by omega, fun a a1 a2 a3 => hG.misc a a1 (by omega) (by omega), g1, by omega,
    fun a a1 a2 a3 => hG.glob a a1 (by omega) (by omega), by simp only [Apart]; omega⟩

theorem lay16 {C : Ctx} (hG : Region.Dom C) {d p : W} {cap : Nat} (h : NT.Good ⟨d, p, cap, 4⟩) : T64.Lay C d p cap := by
  obtain ⟨g1, g2, g3, g4, g5, -, g7, g8⟩ := h
  dsimp only at g1 g2 g3 g4 g5 g7 g8
  have e1 : 2 ^ (cap + 4) = 16 * 2 ^ cap := by rw [Nat.pow_add, Nat.mul_comm]
  rw [e1] at g8
  exact ⟨g7, g5, by omega, fun a a1 a2 a3 => hG.misc a a1 (by omega) (by omega), g1, by omega,
    fun a a1 a2 a3 => hG.glob a a1 (by omega) (by omega), by simp only [Apart]; omega⟩

theorem Fresh'.frame {C : Ctx} (hG : Region.Dom C) {m m' : W → W} {t : NT} (hg : t.Good) (h : Fresh' C m t)
    (e : ∀ a : W, (t.d.toNat ≤ a.toNat ∧ a.toNat < t.d.toNat + 64) ∨
      (t.p.toNat ≤ a.toNat ∧ a.toNat < t.p.toNat + 2 * 2 ^ (t.cap + t.sh)) → m' a = m a) : Fresh' C m' t := by
  obtain ⟨d, p, cap, sh⟩ := t
  dsimp only at e
  have hs := hg.2.2.2.2.2.1
  dsimp only at hs
  rcases hs with rfl | rfl | rfl
  · have e1 : 2 ^ (cap + 2) = 4 * 2 ^ cap := by rw [Nat.pow_add, Nat.mul_comm]
    exact T64.Tab4.frame (show T64.Tab4 C m d p cap 0 from h) fun a ha => e a (by
      have ha : T64.Own4 d p cap a := ha
      unfold T64.Own4 at ha; omega)
  · have e1 : 2 ^ (cap + 3) = 8 * 2 ^ cap := by rw [Nat.pow_add, Nat.mul_comm]
    obtain ⟨ib, b, nb, bits, slots, hR, h1⟩ := (show T8.Set8 C m d p cap (fun _ => False) 0 from h)
    exact (show T8.Set8 C m' d p cap (fun _ => False) 0 from ⟨ib, b, nb, bits, slots, hR.frame (lay8 hG hg)
      fun a ha => e a (by unfold T8.Own at ha; omega), h1⟩)
  · have e1 : 2 ^ (cap + 4) = 16 * 2 ^ cap := by rw [Nat.pow_add, Nat.mul_comm]
    exact T64.Map64.frame (lay16 hG hg) (show T64.Map64 C m d p cap fun _ => 0 from h) fun a ha => e a (by
      have ha : T64.Own d p cap a := ha
      unfold T64.Own at ha; omega)

/-- After some calls of `tab_new`: the tables `L` are empty, the space from `p` on is untouched, and only the
descriptors of `L` and the pointer have been written since `m0`. -/
structure Made (C : Ctx) (m0 : W → W) (f0 : HolFfiState σ) (p : W) (L : List NT) (s : St σ) : Prop where
  same : SameF f0 s.ffi
  virgin : Virgin s.mem p
  fresh : ∀ t ∈ L, Fresh' C s.mem t
  out : ∀ a, a ≠ TABP → (∀ t ∈ L, ¬ (t.d.toNat ≤ a.toNat ∧ a.toNat < t.d.toNat + 64)) → s.mem a = m0 a
  /-- the first area is the one in use -/
  base : ∀ t ∈ L, s.mem t.d = t.p

/-- What has to be checked for one more table. -/
def Fits (t : NT) (ib : Nat) (L : List NT) (q : W) : Prop :=
  t.Good ∧ ((t.sh = 2 ∧ ib = 16) ∨ (t.sh = 3 ∧ 3 ≤ ib) ∨ (t.sh = 4 ∧ 2 ≤ ib)) ∧ ib ≤ t.cap ∧
    q.toNat = t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ∧
    ∀ u ∈ L, u.Good ∧ (u.d.toNat + 64 ≤ t.d.toNat ∨ t.d.toNat + 64 ≤ u.d.toNat)

instance (t : NT) (ib : Nat) (L : List NT) (q : W) : Decidable (Fits t ib L q) := by unfold Fits; infer_instance

theorem Made.new {C : Ctx} (hG : Region.Dom C) {m0 : W → W} {f0 : HolFfiState σ} {L : List NT} {s : St σ}
    {k : List W → PM σ SR} {vs : List W} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop}
    (t : NT) (ib : Nat) (q : W) (h : Made C m0 f0 t.p L s) (hok : Fits t ib L q)
    (hk : ∀ s', Made C m0 f0 q (t :: L) s' → wp (k vs) Q X s') :
    wp (PM.seqS (PM.call (Nm.l_tab_new C t.d (BitVec.ofNat 64 ib) (BitVec.ofNat 64 t.cap) (BitVec.ofNat 64 t.sh))
      (fun _ => PM.pure (SR.norm vs)) PM.throw) k) Q X s := by
  obtain ⟨hg, h1, h2, h3, h4⟩ := hok
  have hg' := hg
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg'
  refine T64.seq_call ((tab_new_words (s := s.dec) hG.glob g1 g2 g3 h.virgin (by omega) (by omega) h2 (by omega) g8).imp
    ?_ fun _ _ _ x => x)
  rintro _ ⟨m, c, f⟩ ⟨e1, e2, e3, e4⟩
  have e4 : ∀ a, ¬ NewOwn t.d a → m a = s.mem a := e4
  have eT : TABP.toNat = 68719476832 := rfl
  have eq : t.p + BitVec.ofNat 64 (2 * 2 ^ (t.cap + t.sh)) = q := by
    apply BitVec.eq_of_toNat_eq
    rw [h3]; exact addK t.p _ (by omega)
  have nw : ∀ a : W, 68719476840 ≤ a.toNat → (a.toNat < t.d.toNat ∨ t.d.toNat + 64 ≤ a.toNat) → m a = s.mem a :=
    fun a a1 a2 => e4 a (by
      rintro (r | r)
      · have := congrArg BitVec.toNat r; omega
      · omega)
  refine hk _ ⟨?_, eq ▸ e3, fun u hu => ?_, fun a a1 a2 => ?_, fun u hu => ?_⟩
  · have e1 : f = s.ffi := e1
    subst e1; exact h.same
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact fresh_of hG g1 g2 g3 g4 g5 h1 h2 g7 g8 e2 fun a a1 a2 a3 =>
        (nw a (by omega) (by omega)).trans (h.virgin.zero a a1 a2 (by omega))
    · obtain ⟨gu, hd⟩ := h4 u hu
      have gu' := gu
      obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := gu'
      exact (h.fresh u hu).frame hG gu fun a ha => nw a (by omega) (by omega)
  · refine (e4 a ?_).trans (h.out a a1 fun u hu => a2 u (List.mem_cons_of_mem _ hu))
    rintro (r | r)
    · exact a1 r
    · exact a2 t List.mem_cons_self r
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact e2.w0
    · obtain ⟨gu, hd⟩ := h4 u hu
      obtain ⟨u1, u2, u3, -⟩ := gu
      exact (nw u.d (by omega) (by omega)).trans (h.base u hu)

end ConPanqueque.Lift.Start

#print axioms ConPanqueque.Lift.Start.Made.new
