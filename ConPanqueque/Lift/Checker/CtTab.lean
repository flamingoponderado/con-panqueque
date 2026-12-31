import ConPanqueque.Lift.Checker.IotaKnot

/-!
# the table of constants

`CtTab`: the words of the rows of the constants and of the rules.  `CtRd`, `DefRd`, `RecRd` and `CtorRd`, which the reductions ask for,
follow from it.  `Lp` and `Rl` give the list of level parameters and the first rule of a constant.  They are fixed, because a row does not
move while a record is checked.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps InstOps Atoms K Sub RuleEnt Orc6 CEnt CTab whnfCore2 whnf2)

variable {σ : Type}

/-- The word of a definition's rank; an abbreviation has the largest. -/
def rkW : Option Nat → W
  | none => 18446744073709551615
  | some r => BitVec.ofNat 64 r

/-- **What a row uses of the pool**, below `p`. -/
structure RowPl (C : Ctx) (m : W → W) (rl w : W) (e : CEnt) (p : Nat) : Prop where
  cts : e.kind = 4 → ∀ off, ld32 C m (94489280512 + w <<< (7 : Nat) + 64) = some (nw off) → off < 2 ^ 28 → off + e.cts.length ≤ p
  bod : e.tbl ≠ none → ∀ off, ld32 C m (94489280512 + w <<< (7 : Nat) + 100) = some (nw off) → off < 2 ^ 28 → off + e.bodies.length ≤ p
  pins : e.kind = 6 → ∀ (j : Nat) re, e.rules[j]? = some re → re.fire = 1 → ∀ off, ld32 C m (104152956928 + (rl + BitVec.ofNat 64 j) <<< (5 : Nat) + 20) = some (nw off) → off < 2 ^ 28 → off + re.pins.length ≤ p

theorem RowPl.keep {C : Ctx} {m m' : W → W} {rl w : W} {e : CEnt} {p p' : Nat} (h : RowPl C m rl w e p) (hp : p ≤ p')
    (er : ∀ k : W, k.toNat < 128 → k.toNat % 4 = 0 → k ≠ 0 → ld32 C m' (94489280512 + w <<< (7 : Nat) + k) = ld32 C m (94489280512 + w <<< (7 : Nat) + k))
    (eu : e.kind = 6 → ∀ (j : Nat), j < e.rules.length →
      ld32 C m' (104152956928 + (rl + BitVec.ofNat 64 j) <<< (5 : Nat) + 20) = ld32 C m (104152956928 + (rl + BitVec.ofNat 64 j) <<< (5 : Nat) + 20)) : RowPl C m' rl w e p' where
  cts hk off h1 h2 := Nat.le_trans (h.cts hk off ((er 64 (by decide) (by decide) (by decide)).symm.trans h1) h2) hp
  bod hk off h1 h2 := Nat.le_trans (h.bod hk off ((er 100 (by decide) (by decide) (by decide)).symm.trans h1) h2) hp
  pins hk j re hj hf off h1 h2 := Nat.le_trans (h.pins hk j re hj hf off ((eu hk j (List.getElem?_eq_some_iff.mp hj).1).symm.trans h1) h2) hp

theorem RowPl.mono {C : Ctx} {m : W → W} {rl w : W} {e : CEnt} {p p' : Nat} (h : RowPl C m rl w e p) (hp : p ≤ p') : RowPl C m rl w e p' :=
  h.keep hp (fun _ _ _ _ => rfl) fun _ _ _ => rfl

/-- The end of the pool in use, as the front end's memory has it. -/
def poolE (S : SPar) : Nat := (S.fe 68719476816).toNat

/-- The row `w` of a constant. -/
structure CtW (C : Ctx) (S : SPar) (m : W → W) (I : IdMap) (nn : Nat) (a : Atoms) (p : Nat) (rl w : W) (e : CEnt) : Prop where
  lt : w.toNat < 2 ^ 25
  kind : ld8 C m (94489280512 + w <<< (7 : Nat)) = some (nw e.kind) ∧ e.kind < 256
  flags : ∃ fl, ld8 C m (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 16 = 0 ↔ e.tbl = none) ∧ (fl &&& 8 = 0 ↔ e.isk = false)
  arity : ld32 C m (94489280512 + w <<< (7 : Nat) + 20) = some (nw e.arity) ∧ e.arity < 2 ^ 32
  nlps : ld32 C m (94489280512 + w <<< (7 : Nat) + 16) = some (nw e.nlps) ∧ e.nlps < 2 ^ 32
  lps : ld32 C m (94489280512 + w <<< (7 : Nat) + 12) = some (nw p) ∧ S p e.lps
  tbl : ∀ tc np nf nl, e.tbl = some (tc, np, nf, nl) → tc < 2 ^ 27 ∧ np < 2 ^ 32 ∧ nf < 2 ^ 32 ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 80) = some (nw tc) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 84) = some (nw np) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 88) = some (nw nf) ∧
    ∃ q, ld32 C m (94489280512 + w <<< (7 : Nat) + 92) = some (nw q) ∧ S q e.lps ∧ e.lps.length = nl ∧ e.bodies.length = nf
  val : e.kind = 2 → ld32 C m (94489280512 + w <<< (7 : Nat) + 8) = some (I.N e.val) ∧ e.val < nn
  ctor : e.kind = 5 → e.cnp < 2 ^ 32 ∧ e.induct < 2 ^ 27 ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 36) = some (nw e.cnp) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 44) = some (nw e.induct) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 4) = some (I.N e.ty) ∧ e.ty < nn
  ind : e.kind = 4 → (∃ fl, ld8 C m (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 4 = 0 ↔ e.nz = false) ∧ (fl &&& 2 = 0 ↔ e.eta = false)) ∧
    (e.res = none → ld32 C m (94489280512 + w <<< (7 : Nat) + 24) = some 4294967295) ∧
    (∀ rs, e.res = some rs → ld32 C m (94489280512 + w <<< (7 : Nat) + 24) = some (nw rs) ∧ rs < 4294967295 ∧ rs < a.nl) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 4) = some (I.N e.ty) ∧ e.ty < nn ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 28) = some (nw e.inp) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 32) = some (nw e.nidx) ∧ e.inp + e.nidx < 2 ^ 32
  /-- what every constant has: the result sort of its type at full arity, and the type -/
  gen : e.kind ≠ 0 → (e.res = none → ld32 C m (94489280512 + w <<< (7 : Nat) + 24) = some 4294967295) ∧
    (∀ rs, e.res = some rs → ld32 C m (94489280512 + w <<< (7 : Nat) + 24) = some (nw rs) ∧ rs < 4294967295 ∧ rs < a.nl) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 4) = some (I.N e.ty) ∧ e.ty < nn
  /-- the types of the fields, in the pool -/
  bod : e.tbl ≠ none → ∃ off, ld32 C m (94489280512 + w <<< (7 : Nat) + 96) = some (nw e.bodies.length) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 100) = some (nw off) ∧ off + e.bodies.length < 2 ^ 28 ∧
    ∀ (k : Nat) bn, e.bodies[k]? = some bn → ld32 C m (103079215104 + nw (off + k) <<< (2 : Nat)) = some (I.N bn) ∧ bn < nn
  recu : e.kind = 6 → e.mi < 2 ^ 32 ∧ e.rp ≤ e.mi ∧ rl.toNat + e.rules.length < 2 ^ 25 ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 48) = some (nw e.mi) ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 52) = some (nw e.rp) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 72) = some rl ∧
    ld32 C m (94489280512 + w <<< (7 : Nat) + 76) = some (nw e.rules.length) ∧
    ∀ (j : Nat) (re : RuleEnt), e.rules[j]? = some re → RuleRow C m I nn (rl + BitVec.ofNat 64 j) re ∧ (re.fire ≠ 0 → re.lvls < a.nls)

  /-- the number of fields of a constructor -/
  ctnf : e.kind = 5 → e.cnf < 2 ^ 32 ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 40) = some (nw e.cnf)
  /-- the rank of a definition, and whether its hint is regular -/
  dfn : e.kind = 2 → ld64 C m (94489280512 + w <<< (7 : Nat) + 56) = some (rkW e.rank) ∧ (∀ r, e.rank = some r → r < 18446744073709551615) ∧
    ∃ fl, ld8 C m (94489280512 + w <<< (7 : Nat) + 1) = some fl ∧ (fl &&& 1 = 0 ↔ e.reg = false)
  /-- the constructors of a family, in the pool -/
  cts : e.kind = 4 → ∃ off, ld32 C m (94489280512 + w <<< (7 : Nat) + 64) = some (nw off) ∧ ld32 C m (94489280512 + w <<< (7 : Nat) + 68) = some (nw e.cts.length) ∧ off + e.cts.length < 2 ^ 28 ∧
    ∀ (k : Nat) j, e.cts[k]? = some j → ld32 C m (103079215104 + nw (off + k) <<< (2 : Nat)) = some (nw j) ∧ j < 2 ^ 27
  /-- what it uses of the pool is below the counter -/
  pool : RowPl C m rl w e (poolE S)

/-- **The table of constants**, for every name id there can be. -/
def CtTab (C : Ctx) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) (m : W → W) (I : IdMap) (a : Atoms) (ct : CTab) : Prop :=
  ∀ c, c < 2 ^ 27 → ∃ w, ld32 C m (98784247808 + nw c <<< (2 : Nat)) = some w ∧ CtW C S m I nn a (Lp c) (Rl c) w (ct c)

/-- Where the table is. -/
def AreaCt (q : W) : Prop := 94489280512 ≤ q.toNat ∧ q.toNat < 105226698752

theorem AreaCt.sep {q : W} (h : AreaCt q) : ¬ AreaE AtA q ∧ ¬ FcOwn q ∧ ¬ FuelA q := by
  have e1 : nFAR.d.toNat = 68719481856 := rfl
  have e2 : nFAR.p.toNat = 220924477440 := rfl
  have e3 : GFC.toNat = 68719477792 := rfl
  have e5 : GSS.toNat = 68719477760 := rfl
  have e6 : SSBn = 143881404416 := rfl
  have e7 : VN.toNat = 68719477768 := rfl
  have e8 : SPP.toNat = 68719477776 := rfl
  have e9 : FWP.toNat = 68719477784 := rfl
  unfold AreaCt at h
  refine ⟨?_, ?_, fun q => by omega⟩
  · rintro ((c | c | c) | c | c | c | c | rfl | c)
    · rcases c with c | rfl | rfl | c | c | c <;> omega
    · rcases c with c | rfl | c | c <;> omega
    · unfold AreaM at c; omega
    · unfold AreaC at c; omega
    · unfold AreaL at c; omega
    · unfold AreaK at c; omega
    · unfold AreaT at c; omega
    · omega
    · have := c.imp LvA.num Lit.LtA.num; omega
  · rintro (c | rfl | c)
    · unfold AreaFC at c; omega
    · omega
    · unfold T64.Own at c; omega

theorem ctA {w k : W} (hw : w.toNat < 2 ^ 25) (hk : k.toNat < 128) : (94489280512 + w <<< (7 : Nat) + k).toNat = 94489280512 + 128 * w.toNat + k.toNat := by
  have e : (94489280512 : W).toNat = 94489280512 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e]; omega

theorem rlA {r k : W} (hr : r.toNat < 2 ^ 25) (hk : k.toNat < 32) : (104152956928 + r <<< (5 : Nat) + k).toNat = 104152956928 + 32 * r.toNat + k.toNat := by
  have e : (104152956928 : W).toNat = 104152956928 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e]; omega

theorem cxA {c : Nat} (hc : c < 2 ^ 27) : (98784247808 + nw c <<< (2 : Nat) : W).toNat = 98784247808 + 4 * c := by
  have e : (98784247808 : W).toNat = 98784247808 := rfl
  simp only [nw, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, e]; omega

theorem ld64_congr' {C : Ctx} {m m' : W → W} {a : W} (h : m' a = m a) : ld64 C m' a = ld64 C m a := by unfold ld64; rw [h]

/-- **The table stays** when the words it is read from do. -/
theorem CtTab.keep' {C : Ctx} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {m m' : W → W} {I I' : IdMap} {a a' : Atoms} {ct : CTab}
    (h : CtTab C S Lp Rl nn m I a ct) (hN : I'.N = I.N) (ha : a.Ext a')
    (ex : ∀ c, c < 2 ^ 27 → ld32 C m' (98784247808 + nw c <<< (2 : Nat)) = ld32 C m (98784247808 + nw c <<< (2 : Nat)))
    (er : ∀ w k : W, w.toNat < 2 ^ 25 → k.toNat < 128 → k.toNat % 4 = 0 → k ≠ 0 → ld32 C m' (94489280512 + w <<< (7 : Nat) + k) = ld32 C m (94489280512 + w <<< (7 : Nat) + k))
    (eb : ∀ w k : W, w.toNat < 2 ^ 25 → k.toNat < 2 → ld8 C m' (94489280512 + w <<< (7 : Nat) + k) = ld8 C m (94489280512 + w <<< (7 : Nat) + k))
    (e32 : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 105226698752 → ld32 C m' b = ld32 C m b)
    (e64 : ∀ w : W, w.toNat < 2 ^ 25 → ld64 C m' (94489280512 + w <<< (7 : Nat) + 56) = ld64 C m (94489280512 + w <<< (7 : Nat) + 56)) : CtTab C S Lp Rl nn m' I' a' ct := by
  intro c hc
  obtain ⟨w, w1, q⟩ := h c hc
  have hw := q.lt
  have r32 : ∀ k : W, k.toNat < 128 → k.toNat % 4 = 0 → k ≠ 0 → ld32 C m' (94489280512 + w <<< (7 : Nat) + k) = ld32 C m (94489280512 + w <<< (7 : Nat) + k) := fun k => er w k hw
  have r8 : ∀ k : W, k.toNat < 2 → ld8 C m' (94489280512 + w <<< (7 : Nat) + k) = ld8 C m (94489280512 + w <<< (7 : Nat) + k) := fun k => eb w k hw
  have r0 := r8 0 (by decide)
  rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at r0
  refine ⟨w, (ex c hc).trans w1, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [r32 40 (by decide) (by decide) (by decide)]; exact q.ctnf, by rw [e64 w hw, r8 1 (by decide)]; exact q.dfn, ?_,
    q.pool.keep (Nat.le_refl _) r32 fun hk j hj => by
      have hr : (Rl c + BitVec.ofNat 64 j).toNat < 2 ^ 25 := by have := (q.recu hk).2.2.1; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have := rlA hr (k := 20) (by decide); have : (20 : W).toNat = 20 := rfl
      exact e32 _ (by omega) (by omega) (by omega)⟩
  · rw [r0]; exact q.kind
  · rw [r8 1 (by decide)]; exact q.flags
  · rw [r32 20 (by decide) (by decide) (by decide)]; exact q.arity
  · rw [r32 16 (by decide) (by decide) (by decide)]; exact q.nlps
  · rw [r32 12 (by decide) (by decide) (by decide)]; exact q.lps
  · rw [r32 80 (by decide) (by decide) (by decide), r32 84 (by decide) (by decide) (by decide), r32 88 (by decide) (by decide) (by decide), r32 92 (by decide) (by decide) (by decide)]; exact q.tbl
  · rw [r32 8 (by decide) (by decide) (by decide), hN]; exact q.val
  · rw [r32 36 (by decide) (by decide) (by decide), r32 44 (by decide) (by decide) (by decide), r32 4 (by decide) (by decide) (by decide), hN]; exact q.ctor
  · rw [r8 1 (by decide), r32 24 (by decide) (by decide) (by decide), r32 4 (by decide) (by decide) (by decide), r32 28 (by decide) (by decide) (by decide), r32 32 (by decide) (by decide) (by decide), hN]
    intro hk
    obtain ⟨t1, t2, t3, t4⟩ := q.ind hk
    exact ⟨t1, t2, fun rs z => ⟨(t3 rs z).1, (t3 rs z).2.1, Nat.lt_of_lt_of_le (t3 rs z).2.2 ha.nl⟩, t4⟩
  · rw [r32 24 (by decide) (by decide) (by decide), r32 4 (by decide) (by decide) (by decide), hN]
    intro hk
    obtain ⟨t2, t3, t4⟩ := q.gen hk
    exact ⟨t2, fun rs z => ⟨(t3 rs z).1, (t3 rs z).2.1, Nat.lt_of_lt_of_le (t3 rs z).2.2 ha.nl⟩, t4⟩
  · rw [r32 96 (by decide) (by decide) (by decide), r32 100 (by decide) (by decide) (by decide), hN]
    intro hk
    obtain ⟨off, o1, o2, o3, o4⟩ := q.bod hk
    refine ⟨off, o1, o2, o3, fun k bn hb => ?_⟩
    have hkl := (List.getElem?_eq_some_iff.mp hb).1
    have ea : (103079215104 + nw (off + k) <<< (2 : Nat) : W).toNat = 103079215104 + 4 * (off + k) := by
      have e : (103079215104 : W).toNat = 103079215104 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega
    rw [e32 _ (by omega) (by omega) (by omega)]; exact o4 k bn hb
  · rw [r32 48 (by decide) (by decide) (by decide), r32 52 (by decide) (by decide) (by decide), r32 72 (by decide) (by decide) (by decide), r32 76 (by decide) (by decide) (by decide)]
    intro hk
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := q.recu hk
    refine ⟨t1, t2, t3, t4, t5, t6, t7, fun j re hj => ?_⟩
    obtain ⟨u, v⟩ := t8 j re hj
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have hr : (Rl c + BitVec.ofNat 64 j).toNat < 2 ^ 25 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    generalize Rl c + BitVec.ofNat 64 j = r at u hr
    have q32 : ∀ k : W, k.toNat < 32 → k.toNat % 4 = 0 → ld32 C m' (104152956928 + r <<< (5 : Nat) + k) = ld32 C m (104152956928 + r <<< (5 : Nat) + k) := fun k k1 k2 =>
      e32 _ (by rw [rlA hr k1]; omega) (by rw [rlA hr k1]; omega) (by rw [rlA hr k1]; omega)
    have q0 := q32 0 (by decide) (by decide)
    rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at q0
    have pins : re.fire = 1 → ∃ off, ld32 C m' (104152956928 + r <<< (5 : Nat) + 20) = some (nw off) ∧ ld32 C m' (104152956928 + r <<< (5 : Nat) + 24) = some (nw re.pins.length) ∧
        off + re.pins.length < 2 ^ 28 ∧ ∀ (k : Nat) pn, re.pins[k]? = some pn → ld32 C m' (103079215104 + nw (off + k) <<< (2 : Nat)) = some (I'.N pn) ∧ pn < nn := fun z => by
      obtain ⟨off, o1, o2, o3, o4⟩ := u.pins z
      refine ⟨off, (q32 20 (by decide) (by decide)).trans o1, (q32 24 (by decide) (by decide)).trans o2, o3, fun k pn hk => ?_⟩
      obtain ⟨o5, o6⟩ := o4 k pn hk
      have hkl := (List.getElem?_eq_some_iff.mp hk).1
      have ea : (103079215104 + nw (off + k) <<< (2 : Nat) : W).toNat = 103079215104 + 4 * (off + k) := by
        have e : (103079215104 : W).toNat = 103079215104 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega
      exact ⟨by rw [hN, e32 _ (by omega) (by omega) (by omega)]; exact o5, o6⟩
    exact ⟨⟨q0.trans u.ctor, (q32 4 (by decide) (by decide)).trans u.nf, by rw [hN]; exact (q32 8 (by decide) (by decide)).trans u.body,
      (q32 12 (by decide) (by decide)).trans u.fire, (q32 16 (by decide) (by decide)).trans u.lvls, u.ctorLt, u.nfLt, u.bodyLt, u.fireLt, pins⟩, fun z => Nat.lt_of_lt_of_le (v z) ha.nls⟩
  · rw [r32 64 (by decide) (by decide) (by decide), r32 68 (by decide) (by decide) (by decide)]
    intro hk
    obtain ⟨off, o1, o2, o3, o4⟩ := q.cts hk
    refine ⟨off, o1, o2, o3, fun k bn hb => ?_⟩
    have hkl := (List.getElem?_eq_some_iff.mp hb).1
    have ea : (103079215104 + nw (off + k) <<< (2 : Nat) : W).toNat = 103079215104 + 4 * (off + k) := by
      have e : (103079215104 : W).toNat = 103079215104 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw, BitVec.toNat_ofNat, e]; omega
    rw [e32 _ (by omega) (by omega) (by omega)]; exact o4 k bn hb

/-- **The table stays**: nothing the engine does writes it. -/
theorem CtTab.keep {C : Ctx} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {m m' : W → W} {I I' : IdMap} {a a' : Atoms} {ct : CTab}
    (h : CtTab C S Lp Rl nn m I a ct) (hN : I'.N = I.N) (ha : a.Ext a') (e : ∀ q, AreaCt q → m' q = m q) : CtTab C S Lp Rl nn m' I' a' ct := by
  have e32 : ∀ b : W, b.toNat % 4 = 0 → AreaCt b → ld32 C m' b = ld32 C m b := fun b b1 b2 =>
    Memo.ld32_congr b1 (e _ (by have := Memo.align8_toNat b; unfold AreaCt at *; omega))
  have e8 : ∀ b : W, AreaCt b → ld8 C m' b = ld8 C m b := fun b b2 =>
    ld8_congr (e _ (by have := Memo.align8_toNat b; unfold AreaCt at *; omega))
  refine h.keep' hN ha (fun c hc => ?_) (fun w k hw k1 k2 _ => e32 _ (by rw [ctA hw k1]; omega) (by unfold AreaCt; rw [ctA hw k1]; omega))
    (fun w k hw k1 => e8 _ (by unfold AreaCt; rw [ctA hw (by omega)]; omega)) (fun b b1 b2 b3 => e32 b b1 (by unfold AreaCt; omega)) fun w hw => ld64_congr' (e _ (by unfold AreaCt; rw [ctA hw (by decide)]; have : (56 : W).toNat = 56 := rfl; omega))
  have hc4 := cxA hc
  exact e32 _ (by omega) (by unfold AreaCt; omega)

/-- Tables `T` and the table of constants. -/
def RestSvc.withCt (T : RestSvc σ AtA) (C : Ctx) (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (nn : Nat) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ CtTab C S Lp Rl nn m I fs.atoms fs.ct
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, by
    rw [h3.ct]; exact h.2.keep h2.N h3.atoms fun q hq => h7 q hq.sep.1 hq.sep.2.1 hq.sep.2.2⟩
  pool h := ⟨T.pool h.1, h.2⟩

theorem NmL.len {C : Ctx} {m : W → W} {a : Atoms} {p : Nat} {ps : List ConLeche.Name} (h : NmL C m a p ps) (hr : Reps C m a) :
    LpRow C m a p ps := by
  obtain ⟨r, P, hP, h26, L1, -⟩ := hr.ls
  obtain ⟨h1, h2⟩ := h
  have hrow := L1.rows p h1
  have hroom := L1.room p h1
  obtain ⟨e1, e2⟩ : ps = (r p).l.map a.name ∧ ∀ x ∈ (r p).l, x < 2 ^ 28 := by
    rcases h2 with ⟨rfl, rfl⟩ | ⟨-, k, g1, g2, -, g5, g4⟩
    · rw [L1.r0.2]; exact ⟨rfl, fun _ q => nomatch q⟩
    · obtain rfl : k = r p := g1.uniq hrow (by omega) g2 (by omega)
      exact ⟨g4, g5⟩
  have el : ps.length = (r p).l.length := by rw [e1, List.length_map]
  refine ⟨nw (r p).off, hrow.w0, by rw [el]; exact hrow.w4, by omega, fun k q hk => ?_⟩
  rw [e1, List.getElem?_map] at hk
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
  have hk' := (List.getElem?_eq_some_iff.mp hy).1
  refine ⟨y, e2 y (List.mem_of_getElem? hy), rfl, ?_⟩
  have : nw (r p).off + nw k = nw ((r p).off + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [nw, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [this]; exact (hrow.el k y hy).1

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- The rest of the engine's invariant holds the table of constants. -/
def CtIn (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomL C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (slot : Nat → Nat → Nat)
    (S : SPar) (Lp : Nat → Nat) (Rl : Nat → W) (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (nn : Nat) : Prop :=
  ∀ ty m φ I fs, T.J ty m φ I fs → CtTab C S Lp Rl nn m I fs.atoms fs.ct

theorem EPre.rep {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) :
    RepsN C S s.mem fs.atoms := by
  obtain ⟨⟨cells, hq, -⟩, -, -⟩ := h
  exact hq.evm.lvl

/-- The assumption `CtIn` can be met: any tables can be extended by the table of constants. -/
theorem ctIn_withCt (T0 : RestSvc σ AtA) : CtIn hctx hD hX slot S Lp Rl (T0.withCt C S Lp Rl nn) nn := fun _ _ _ _ _ h => h.2

theorem CtIn.rd (h : CtIn hctx hD hX slot S Lp Rl T nn) : CtRd (lvlSvc hctx hD hX slot S) T nn where
  row ty b s I fs c hp hc := by
    obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
    obtain ⟨fl, f1, f2, -⟩ := q.flags
    refine ⟨w, w1, q.kind.1, q.kind.2, q.arity.1, q.arity.2, ⟨fl, f1, f2⟩, fun tc np nf nl e => ?_⟩
    obtain ⟨t1, t2, t3, t4, t5, t6, p, t7, t8, rfl, -⟩ := q.tbl tc np nf nl e
    obtain ⟨_, -, l2, l3, -⟩ := NmL.len (hp.rep.2.1 p _ t8) hp.rep.1
    exact ⟨t1, t2, t3, by omega, t4, t5, t6, nw p, t7, l2⟩
  len ty b s I fs ls hp hls := by
    obtain ⟨r, P, -, -, L1, -⟩ := hp.rep.1.ls
    exact L1.len hls

theorem CtIn.def (h : CtIn hctx hD hX slot S Lp Rl T nn) : DefRd (lvlSvc hctx hD hX slot S) T nn (InstP C) := fun ty b s I fs c hp hc hk => by
  obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
  exact ⟨w, Lp c, w1, q.nlps.1, q.nlps.2, q.lps.1, (q.val hk).1, (q.val hk).2, fun ls hls _ => ⟨hp.rep.2.1 _ _ q.lps.2, hls⟩⟩

theorem CtIn.recu (h : CtIn hctx hD hX slot S Lp Rl T nn) : RecRd (lvlSvc hctx hD hX slot S) T nn (InstP C) := fun ty b s I fs c hp hc hk => by
  obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
  obtain ⟨r1, r2, r3, -⟩ := q.recu hk
  refine ⟨Lp c, Rl c, r1, q.nlps.2, q.arity.2, r2, by omega, fun ty' b' s' I' fs' hp' e => ?_⟩
  obtain ⟨w, w1, q⟩ := h ty' _ _ _ _ hp'.tab c hc
  rw [e] at q
  obtain ⟨-, -, -, r4, r5, r6, r7, r8⟩ := q.recu hk
  obtain ⟨fl, f1, -, f2⟩ := q.flags
  exact ⟨⟨w, w1, r4, q.nlps.1, q.arity.1, r6, r7, q.lps.1, r5, fl, f1, f2⟩, fun ls hls _ => ⟨hp'.rep.2.1 _ _ q.lps.2, hls⟩, r8⟩

theorem CtIn.ctor (h : CtIn hctx hD hX slot S Lp Rl T nn) : CtorRd (lvlSvc hctx hD hX slot S) T nn := fun ty b s I fs c hp hc hk => by
  obtain ⟨w, w1, q⟩ := h ty _ _ _ _ hp.tab c hc
  refine ⟨Lp c, (q.ctor hk).1, (q.ctor hk).2.1, fun ty' b' s' I' fs' hp' e => ?_⟩
  obtain ⟨w, w1, q⟩ := h ty' _ _ _ _ hp'.tab c hc
  rw [e] at q
  exact ⟨⟨w, w1, (q.ctor hk).2.2.1, (q.ctor hk).2.2.2.1, q.lps.1⟩, NmL.len (hp'.rep.2.1 _ _ q.lps.2) hp'.rep.1⟩

variable {Sx : Nat → NM.L2.Steps} {Sb : Nat → Sub} {O : Nat × Nat → Orc6}
  {Pm : Nat × Nat → Nat → Nat → K Nat} {Ce : Nat × Nat → RuleEnt → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → K Bool}

/-- **The recursion**: what is left are the literals, `prepare_major`, `iota_case3`, `iota_certs`, and that the table of constants is in place. -/
theorem whnf_knot4 {M : Nat} (hX1 : ∀ s, X (nm [69, 114, 114]) 1 s) (hV : EnvN (lvlSvc hctx hD hX slot S))
    (hSx : ∀ k, (Sx k).core = NM.L2.core2 (lvlOps slot) (Sb k) k) (hSp : ∀ k, (Sx k).proj = NM.L2.proj2 (Sb k))
    (hSu : ∀ k, (Sx k).unf = NM.L2.unf2) (hSd : ∀ k, (Sx k).delta = NM.L2.delta2 (lvlOps slot) (lvlInst slot) k)
    (hSb : ∀ i : Nat × Nat, (Sb i.1).iota (whnfCore2 (lvlOps slot) (Sx i.1) i.2 true) (whnf2 (lvlOps slot) (Sx i.1) i.2) =
      NM.L2.iota2 (lvlOps slot) (lvlInst slot) i.1 (O i) (Pm i) (Ce i))
    (hT : CtIn hctx hD hX slot S Lp Rl T nn) (hLit : ProjLitAt (lvlSvc hctx hD hX slot S) T Sb nn)
    (hI : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N →
      PrepAt (lvlSvc hctx hD hX slot S) T Pm nn N ∧ Case3At (lvlSvc hctx hD hX slot S) T O nn N ∧ CertsAt (lvlSvc hctx hD hX slot S) T Ce nn N)
    (hLi : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WnAt (lvlSvc hctx hD hX slot S) T Sx nn N → LitAt (lvlSvc hctx hD hX slot S) T Sx nn N)
    (hMw : ∀ N, N < M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N → WfAt (lvlSvc hctx hD hX slot S) T Sx nn N → WgAt (lvlSvc hctx hD hX slot S) T Sx nn N → MwAt (lvlSvc hctx hD hX slot S) T Sx nn N) :
    ∀ N, N ≤ M → WhAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧ WfAt (lvlSvc hctx hD hX slot S) T Sx nn N ∧
      WgAt (lvlSvc hctx hD hX slot S) T Sx nn N :=
  whnf_knot3 hctx hD hX hX1 hV (fun _ _ _ N => eval_lvl hctx hD hX slot S N) hSx hSp hSu hSd hSb hT.rd hT.def hT.recu hT.ctor hLit hI hLi hMw
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.CtIn.recu
#print axioms ConPanqueque.Lift.Stores.CtIn.ctor
#print axioms ConPanqueque.Lift.Stores.whnf_knot4
#print axioms ConPanqueque.Lift.Stores.ctIn_withCt
