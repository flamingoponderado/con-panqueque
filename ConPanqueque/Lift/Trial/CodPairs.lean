import ConPanqueque.Lift.Trial.LspTab

/-!
# Trial: the origin of a λ-type in memory

**`OgAt`**: the 16 bytes of a walk's origin hold the model's origin of the type `t`.  **`pairs_cons`**: a pair in front of a copy of the old pairs.
**`OMid`**: what a step of a walk leaves alone.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (AtomOps State VOK VRec T2 Pend2 nodeRow SigOK)

variable {σ : Type}

/-- The address of the pair `n`. -/
def pairA (n : Nat) : W := s8 152471339008 n
theorem pairA_nat {n : Nat} (h : n ≤ 33554416) : (pairA n).toNat = 152471339008 + 8 * n :=
  s8_nat (p := 152471339008) (by show 152471339008 + 8 * n < 2 ^ 64; omega)

theorem shl3 {n : Nat} (h : n < 2 ^ 32) : nw n <<< (3 : Nat) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat h, BitVec.toNat_ofNat]; omega

theorem pairA_eq {n : Nat} (h : n < 2 ^ 32) : (152471339008 : W) + nw n <<< (3 : Nat) = pairA n := by rw [shl3 h]; rfl

theorem PairsAt.mono {C : Ctx} {m m' : W → W} {V V' : Nat → W} {ps : W} {τ : List (Nat × Nat)} (h : PairsAt C m V ps τ) (hV : ∀ p ∈ τ, V' p.2 = V p.2)
    (hm : ∀ a : W, a.toNat % 4 = 0 → ps.toNat ≤ a.toNat → a.toNat + 4 ≤ ps.toNat + 8 * τ.length → ld32 C m' a = ld32 C m a) : PairsAt C m' V' ps τ := by
  refine ⟨h.al, h.lo, h.hi, h.lv, fun i p hx => ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp hx).1
  have a0 := h.nat (Nat.le_of_lt hi)
  have h1 := h.al; have h3 := h.hi
  have a4 : (ps + BitVec.ofNat 64 (8 * i) + 4).toNat = ps.toNat + 8 * i + 4 := by rw [← a0]; exact addK _ 4 (by omega)
  obtain ⟨r1, r2⟩ := h.rd i p hx
  exact ⟨(hm _ (by omega) (by omega) (by omega)).trans r1, (hm _ (by omega) (by omega) (by omega)).trans (r2.trans (congrArg some (hV p (List.mem_of_getElem? hx)).symm))⟩

theorem align8_add4 {a : W} (h : a.toNat % 8 = 0) (hl : a.toNat + 4 < 2 ^ 64) : align8 (a + 4) = a := by
  have e : (a + 4).toNat = a.toNat + 4 := addK a 4 hl
  have q := align8_toNat (a + 4)
  exact BitVec.eq_of_toNat_eq (by omega)

/-- The two halves of a word that is the same. -/
theorem half_eq {C : Ctx} {m m' : W → W} {a a' : W} (h : a.toNat % 8 = 0) (h' : a'.toNat % 8 = 0) (hl : a.toNat + 4 < 2 ^ 64) (hl' : a'.toNat + 4 < 2 ^ 64)
    (hd : C.dom a = true) (hd' : C.dom a' = true) (e : m' a' = m a) : ld32 C m' a' = ld32 C m a ∧ ld32 C m' (a' + 4) = ld32 C m (a + 4) := by
  have e4 : (a + 4).toNat = a.toNat + 4 := addK a 4 hl
  have e4' : (a' + 4).toNat = a'.toNat + 4 := addK a' 4 hl'
  refine ⟨by rw [ld32_lo C m a h, ld32_lo C m' a' h', hd, hd', e], ?_⟩
  rw [ld32_hi C m _ (by omega), ld32_hi C m' _ (by omega), align8_add4 h hl, align8_add4 h' hl', hd, hd', e]

/-- **A pair in front of a copy of the old pairs.** -/
theorem pairs_cons {C : Ctx} (hD : DomL C) {m m' : W → W} {V : Nat → W} {cn off l x : Nat} {τ : List (Nat × Nat)} (h : PairsAt C m V (pairA off) τ) (ho : off + τ.length ≤ cn)
    (hc : cn + τ.length < 33554416) (hl : l < 2 ^ 32) (hx : (V x).toNat < 2 ^ 32) (h0 : m' (pairA cn) = nw l ||| V x <<< (32 : Nat))
    (h1 : ∀ j, j < τ.length → m' (s8 (pairA (cn + 1)) j) = m (s8 (pairA off) j)) : PairsAt C m' V (pairA cn) ((l, x) :: τ) := by
  have ec := pairA_nat (n := cn) (by omega)
  refine ⟨by omega, by omega, by rw [List.length_cons]; omega, fun p hp => ?_, fun i p hp => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact hl
    · exact h.lv p hp
  cases i with
  | zero =>
    obtain rfl : (l, x) = p := Option.some.inj hp
    rw [show pairA cn + BitVec.ofNat 64 (8 * 0) = pairA cn from BitVec.add_zero _]
    have hd : C.dom (pairA cn) = true := lsp_dom hD (by omega) (by omega) (by omega)
    have e4 : (pairA cn + 4).toNat = (pairA cn).toNat + 4 := addK _ 4 (by omega)
    have el : (nw l).toNat < 2 ^ 32 := by rw [nw_toNat hl]; exact hl
    refine ⟨?_, ?_⟩
    · rw [ld32_lo C m' _ (by omega), hd, h0, BitVec.or_comm, lo32_join el hx]; rfl
    · rw [ld32_hi C m' _ (by omega), align8_add4 (by omega) (by omega), hd, h0, BitVec.or_comm, hi32_join el hx]; rfl
  | succ i =>
    have hi : i < τ.length := Nat.lt_of_succ_lt_succ (List.getElem?_eq_some_iff.mp hp).1
    have eo := pairA_nat (n := off) (by omega)
    have ec1 := pairA_nat (n := cn + 1) (by omega)
    have a1 := s8_nat (p := pairA off) (j := i) (by omega)
    have a2 := s8_nat (p := pairA (cn + 1)) (j := i) (by omega)
    have e : pairA cn + BitVec.ofNat 64 (8 * (i + 1)) = s8 (pairA (cn + 1)) i := BitVec.eq_of_toNat_eq (by
      rw [a2, ec1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [e]
    obtain ⟨q1, q2⟩ := half_eq (C := C) (m := m) (m' := m') (a := s8 (pairA off) i) (a' := s8 (pairA (cn + 1)) i) (by omega) (by omega) (by omega) (by omega)
      (lsp_dom hD (by omega) (by omega) (by omega)) (lsp_dom hD (by omega) (by omega) (by omega)) (h1 i hi)
    obtain ⟨r1, r2⟩ := h.rd i p hp
    exact ⟨q1.trans r1, q2.trans r2⟩

/-! ### The origin -/

/-- **The origin `p` of the type `t`** in the 16 bytes at `og`; its pairs are among the first `cn`. -/
def OgAt (C : Ctx) (m : W → W) (I : IdMap) (fs : State) (cn : Nat) (og : W) (t : T2) : Pend2 → Prop
  | none => ld32 C m og = some 0
  | some (n0, f0, τ) => ∃ f off, t = .lamTy n0 f ∧ TyR I fs t ∧ I.T n0 f0 ≠ 0 ∧ ld32 C m og = some (tyW I t) ∧ ld32 C m (og + 4) = some (I.T n0 f0) ∧
      ld32 C m (og + 8) = some (nw off) ∧ ld32 C m (og + 12) = some (nw τ.length) ∧ off + τ.length ≤ cn ∧ SigOK fs τ ∧ PairsAt C m I.V (pairA off) τ

/-- **The origin stays** in a step that leaves its words and the pairs in use alone. -/
theorem OgAt.keep {C : Ctx} {m m' : W → W} {I I' : IdMap} {fs fs' : State} {c c' : Lsp} {og : W} {t : T2} {p : Pend2} (h : OgAt C m I fs c.n og t p)
    (hx : IdExt I I' fs) (hle : fs.Le fs') (hs : LspS c m) (hs' : LspS c' m') (hc : c.Le c')
    (hm : ∀ a : W, a.toNat % 4 = 0 → og.toNat ≤ a.toNat → a.toNat + 4 ≤ og.toNat + 16 → ld32 C m' a = ld32 C m a) (ha : og.toNat % 4 = 0) (hg : og.toNat + 16 < 2 ^ 64) :
    OgAt C m' I' fs' c'.n og t p := by
  have a4 : (og + 4).toNat = og.toNat + 4 := addK og 4 (by omega)
  have a8 : (og + 8).toNat = og.toNat + 8 := addK og 8 (by omega)
  have a12 : (og + 12).toNat = og.toNat + 12 := addK og 12 (by omega)
  have e0 := hm og ha (Nat.le_refl _) (by omega)
  cases p with
  | none => exact e0.trans h
  | some p =>
    obtain ⟨n0, f0, τ⟩ := p
    obtain ⟨f, off, rfl, ⟨h1, d, b', h2⟩, h3, r0, r1, r2, r3, h4, h5, h6⟩ := h
    have eT := hx.T n0 f h1
    have eT0 := hx.T n0 f0 h3
    have hlt := hs.lt
    have eo := pairA_nat (n := off) (by omega)
    refine ⟨f, off, rfl, ⟨by rw [eT]; exact h1, d, b', nodeRow_le hle h2⟩, by rw [eT0]; exact h3, by rw [e0, r0]; exact congrArg some eT.symm,
      by rw [hm _ (by omega) (by omega) (by omega), r1, eT0], (hm _ (by omega) (by omega) (by omega)).trans r2, (hm _ (by omega) (by omega) (by omega)).trans r3,
      Nat.le_trans h4 hc.1, fun p hp => ⟨(h5 p hp).1, hle.vlt (h5 p hp).2⟩, hs.pairs hs' hc h6 (by omega) fun p hp => hx.V _ (h5 p hp).2⟩

/-! ### A step of a walk -/

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T T' : RestSvc σ L.A}
  {nn : Nat} {ty : Gh} {og b : W} {m : W → W} {φ : HolFfiState σ} {I I1 I2 : IdMap} {fs fs1 fs2 : State} {s1 s2 : St σ} {ty1 ty2 : Gh}

/-- **What a step of a walk does**: the 16 bytes at `og` may change, the rest of the stack below the top `b` does not. -/
structure OMid (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (nn : Nat) (ty : Gh) (og b : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap) (fs : State)
    (ty' : Gh) (s' : St σ) (I' : IdMap) (fs' : State) : Prop where
  mid : EMid L T nn ty og b m φ I fs ty' s' I' fs'
  hi : ∀ a : W, a.toNat % 4 = 0 → og.toNat + 16 ≤ a.toNat → a.toNat + 4 ≤ b.toNat → ld32 C s'.mem a = ld32 C m a

/-- Where an origin may stand. -/
structure OgOK (og b : W) : Prop where
  al : og.toNat % 4 = 0
  lo : SSBn ≤ og.toNat
  hi : og.toNat + 16 ≤ b.toNat

theorem OMid.refl {s : St σ} (h : EPre L T nn ty b s I fs) (ho : OgOK og b) : OMid L T nn ty og b s.mem s.ffi I fs ty s I fs :=
  ⟨⟨SameF.refl _, IdExt.refl _ _, rfl, Grow.refl _, .refl _, ⟨rfl, rfl⟩, h, fun _ _ _ _ => rfl, by have := ho.hi; omega⟩, fun _ _ _ _ => rfl⟩

theorem OMid.dec (h : OMid L T nn ty og b m φ I fs ty1 s1 I1 fs1) : OMid L T nn ty og b m φ I fs ty1 s1.dec I1 fs1 := ⟨h.mid.dec, h.hi⟩

theorem OMid.step (ho : OgOK og b) (h : OMid L T nn ty og b m φ I fs ty1 s1 I1 fs1) (h' : EStep L T' nn ty1 b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) :
    OMid L T' nn ty og b m φ I fs ty2 s2 I2 fs2 :=
  ⟨h.mid.step' h', fun a a1 a2 a3 => (h'.keep a (by have := ho.lo; omega) a1 a3).trans (h.hi a a1 a2 a3)⟩

/-- **A word of the origin is written.** -/
theorem OMid.wr (hV : EnvN L) (ho : OgOK og b) (h : OMid L T nn ty og b m φ I fs ty1 s1 I1 fs1) {k : Nat} (hk : k % 4 = 0) (hk1 : k < 16) {p w : W} (hp : p = og + BitVec.ofNat 64 k) (hw : w.toNat < 2 ^ 32) :
    ∃ m1, st32 C s1.mem p w = some m1 ∧ OMid L T nn ty og b m φ I fs ty1 { s1 with mem := m1 } I1 fs1 ∧ ld32 C m1 p = some w ∧
      ∀ q : W, q.toNat % 4 = 0 → q ≠ p → ld32 C m1 q = ld32 C s1.mem q := by
  have h1 := ho.al; have h2 := ho.lo; have h3 := ho.hi; have h4 := h.mid.pre.top.hi
  have e : SSE = 148176367616 := rfl
  have ep : p.toNat = og.toNat + k := by rw [hp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨m1, r1, r2, r3, r4⟩ := h.mid.wr hV (p := p) (w := w) (by omega) (by omega) h2 (by omega) hw
  exact ⟨m1, r1, ⟨r2, fun a a1 a2 a3 => (r4 a a1 fun e => by rw [e] at a2; omega).trans (h.hi a a1 a2 a3)⟩, r3, r4⟩

theorem OMid.trans (h : OMid L T nn ty og b m φ I fs ty1 s1 I1 fs1) (h' : OMid L T' nn ty1 og b s1.mem s1.ffi I1 fs1 ty2 s2 I2 fs2) :
    OMid L T' nn ty og b m φ I fs ty2 s2 I2 fs2 :=
  ⟨⟨h.mid.sf.trans h'.mid.sf, h.mid.ext.trans h'.mid.ext h.mid.grow, h'.mid.nodes.trans h.mid.nodes, h.mid.grow.trans h'.mid.grow, h.mid.le.trans h'.mid.le,
    ⟨h'.mid.gh.1.trans h.mid.gh.1, h'.mid.gh.2.trans h.mid.gh.2⟩, h'.mid.pre, fun a a1 a2 a3 => (h'.mid.keep a a1 a2 a3).trans (h.mid.keep a a1 a2 a3), h.mid.up⟩,
    fun a a1 a2 a3 => (h'.hi a a1 a2 a3).trans (h.hi a a1 a2 a3)⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.pairs_cons
#print axioms ConPanqueque.Lift.Stores.OgAt.keep
#print axioms ConPanqueque.Lift.Stores.OMid.wr
