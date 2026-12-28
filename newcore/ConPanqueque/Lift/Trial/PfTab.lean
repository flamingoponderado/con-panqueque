import ConPanqueque.Lift.Trial.TyIoOps

/-!
# Trial: the verdicts of `is_proof`

Two bits in the flags of a value: that there is a verdict, and the verdict.  **`PfIn`**: a service with them; **`EPre.putPf`**: a verdict is stored.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName IdR lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FCell AtomOps InstOps LvlCmp Atoms State VOK VRec NEnt Tabs setT)

variable {σ : Type}

/-- The two bits of a verdict. -/
def pfW : Option Bool → W
  | none => 0
  | some false => 16
  | some true => 48

/-- The verdicts are replaced. -/
def setPf (l : List (Nat × Bool)) (t : Tabs) : Tabs := { t with prf := l }

/-- The flags with a verdict. -/
def pfPut (fl : W) (r : Bool) : W := fl &&& (223 : W) ||| (16 : W) ||| ((if r then (1 : W) else 0) <<< (5 : Nat) : W)

theorem pf_all : ∀ n, n < 256 → ∀ r : Bool, pfPut (BitVec.ofNat 64 n) r &&& 48 = pfW (some r) ∧ pfPut (BitVec.ofNat 64 n) r &&& 3 = BitVec.ofNat 64 n &&& 3 ∧ (pfPut (BitVec.ofNat 64 n) r).toNat < 256 := by
  set_option maxRecDepth 100000 in decide
theorem pf_rd_all : ∀ n, n < 256 → (BitVec.ofNat 64 n &&& 48 = pfW none → BitVec.ofNat 64 n &&& 16 = 0) ∧ (BitVec.ofNat 64 n &&& 48 = pfW (some false) → BitVec.ofNat 64 n &&& 16 ≠ 0 ∧ BitVec.ofNat 64 n >>> (5 : Nat) &&& 1 = 0) ∧
    (BitVec.ofNat 64 n &&& 48 = pfW (some true) → BitVec.ofNat 64 n &&& 16 ≠ 0 ∧ BitVec.ofNat 64 n >>> (5 : Nat) &&& 1 = 1) := by
  set_option maxRecDepth 100000 in decide

theorem w_ofNat (x : W) : x = BitVec.ofNat 64 x.toNat := by simp
theorem pfPut_spec {fl : W} (h : fl.toNat < 256) (r : Bool) : pfPut fl r &&& 48 = pfW (some r) ∧ pfPut fl r &&& 3 = fl &&& 3 ∧ (pfPut fl r).toNat < 256 := by
  have q := pf_all _ h r; rwa [← w_ofNat] at q
theorem pf_rd {fl : W} (h : fl.toNat < 256) : (fl &&& 48 = pfW none → fl &&& 16 = 0) ∧ (fl &&& 48 = pfW (some false) → fl &&& 16 ≠ 0 ∧ fl >>> (5 : Nat) &&& 1 = 0) ∧ (fl &&& 48 = pfW (some true) → fl &&& 16 ≠ 0 ∧ fl >>> (5 : Nat) &&& 1 = 1) := by
  have q := pf_rd_all _ h; rwa [← w_ofNat] at q

theorem assoc_consP {v k : Nat} {r : Bool} {l : List (Nat × Bool)} : NM.assoc k ((v, r) :: l) = if k = v then some r else NM.assoc k l := by
  rw [NM.assoc]
  by_cases q : v = k
  · rw [ite_eq_left (by simpa using q), ite_eq_left q.symm]
  · rw [ite_eq_right (by simpa using q), ite_eq_right fun e => q e.symm]

/-- **The verdicts in the flags** are those of the model. -/
structure PfRep (g : Gh) (fs : State) : Prop where
  vz : ∀ v, fs.vals.size ≤ v → g.col 6 v = 0
  v : ∀ v, 0 < v → v < fs.vals.size → g.col 6 v &&& 48 = pfW (NM.assoc v fs.c.t.prf)
  rg : ∀ p ∈ fs.c.t.prf, p.1 < fs.vals.size

theorem assoc_inP {k : Nat} {r : Bool} : ∀ {l : List (Nat × Bool)}, NM.assoc k l = some r → (k, r) ∈ l
  | [], h => nomatch h
  | (a, c) :: l, h => by
    rw [assoc_consP] at h
    by_cases q : k = a
    · rw [ite_eq_left q] at h; cases h; subst q; exact .head _
    · rw [ite_eq_right q] at h; exact .tail _ (assoc_inP h)

theorem PfRep.keep {g g' : Gh} {fs fs' : State} (h : PfRep g fs) (hle : fs.Le fs') (hr : fs'.c.t.prf = fs.c.t.prf) (hg : ∀ v, g'.col 6 v = g.col 6 v) : PfRep g' fs' := by
  have hs : ∀ v, v < fs.vals.size → v < fs'.vals.size := fun v => hle.vlt
  refine ⟨fun v hv => ?_, fun v v0 _ => ?_, fun p hp => hs _ (h.rg p (hr ▸ hp))⟩
  · rw [hg]; exact h.vz v (Nat.le_of_not_lt fun q => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hs _ q) hv))
  · rw [hg, hr]
    by_cases q : v < fs.vals.size
    · exact h.v v v0 q
    · rw [h.vz v (Nat.le_of_not_lt q)]
      cases e : NM.assoc v fs.c.t.prf with
      | none => rfl
      | some r => exact absurd (h.rg _ (assoc_inP e)) q

/-- **A service holds the verdicts**, and lets one change. -/
structure PfIn (T : RestSvc σ AtA) : Prop where
  get : ∀ {g m φ I fs}, T.J g m φ I fs → PfRep g fs
  put : ∀ {g m m' φ φ' I fs l v} {w : W}, T.J g m φ I fs → SameF φ φ' → fs.Le (setT (setPf l) fs) → (∀ q, ¬ MemoA q → m' q = m q) → v < fs.vals.size → w &&& 3 = g.col 6 v &&& 3 →
    PfRep (g.putF v w) (setT (setPf l) fs) → T.J (g.putF v w) m' φ' I (setT (setPf l) fs)

/-- Tables that a verdict does not touch. -/
def PfFree (T : RestSvc σ AtA) : Prop :=
  ∀ {g m m' φ φ' I fs l v} {w : W}, T.J g m φ I fs → SameF φ φ' → fs.Le (setT (setPf l) fs) → (∀ q, ¬ MemoA q → m' q = m q) → v < fs.vals.size → w &&& 3 = g.col 6 v &&& 3 →
    T.J (g.putF v w) m' φ' I (setT (setPf l) fs)

/-- **The tables `T` and the verdicts.** -/
def RestSvc.withPf (T : RestSvc σ AtA) : RestSvc σ AtA where
  J g m φ I fs := T.J g m φ I fs ∧ PfRep g fs
  keep h h1 h2 h3 h4 h5 h6 h7 := ⟨T.keep h.1 h1 h2 h3 h4 h5 h6 h7, h.2.keep h3 (show (restT _).prf = (restT _).prf from by rw [h5]) fun v => h6.col 6 v (by decide) (by decide) (by decide) (by decide)⟩
  pool h := ⟨T.pool h.1, h.2.keep (.refl _) rfl fun _ => rfl⟩

theorem pfIn_withPf {T : RestSvc σ AtA} (h : PfFree T) : PfIn T.withPf := ⟨fun h => h.2, fun hj h1 h2 h3 h4 h5 h6 => ⟨h hj.1 h1 h2 h3 h4 h5, h6⟩⟩

/-! ### The step of the engine -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **The flags of a value are read.** -/
theorem EPre.pfRd (hT : PfIn T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    ∃ fl, ld8 C s.mem (I.V v <<< (5 : Nat) + 21) = some fl ∧ fl = ty.col 6 v ∧ fl.toNat < 256 ∧ fl &&& 48 = pfW (NM.assoc v fs.c.t.prf) := by
  have hc : ld8 C s.mem (I.V v <<< (5 : Nat) + 21) = some (ty.col 6 v) := h.colRd hv 6
  refine ⟨_, hc, rfl, ?_, (hT.get h.tab).v v hv.1 hv.2⟩
  rw [ld8_eq] at hc
  split at hc
  · rw [← Option.some.inj hc, BitVec.toNat_ofNat]; omega
  · exact nomatch hc

/-- **A verdict is stored.** -/
theorem EPre.putPf (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : PfIn T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) (r : Bool) :
    ∃ fl m' ty', ld8 C s.mem (I.V v <<< (5 : Nat) + 21) = some fl ∧ st8 C s.mem (I.V v <<< (5 : Nat) + 21) (pfPut fl r) = some m' ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty' { s with mem := m' } I (setT (setPf ((v, r) :: fs.c.t.prf)) fs) := by
  obtain ⟨fl, hc, e, hfl, hp⟩ := h.pfRd hT hv
  obtain ⟨p1, p2, p3⟩ := pfPut_spec hfl r
  obtain ⟨cells, hq, -⟩ := h.far
  obtain ⟨Sv, F, hMa⟩ := hq.evm.mach
  obtain ⟨m', e1, -, hm⟩ := hMa.putFlag hv.1 hv.2 p3
  obtain ⟨-, v1, v2, v3⟩ := hMa.st.aux hv.1 hv.2
  obtain ⟨-, -, -, hn, -⟩ := rowW_addr (i := I.V v) (by omega)
  have ha8 := align8_toNat (rowV (I.V v) + 21)
  have hmm : ∀ a, ¬ MemoA a → m' a = s.mem a := fun a ha => hm a fun q => ha (by rw [q]; unfold MemoA; omega)
  have eF : GFUEL.toNat = 68719477800 := rfl
  have hfu : m' GFUEL = s.mem GFUEL := hm _ (ne_of_toNat (by omega))
  have hg := hT.get h.tab
  have hle := (NM.L2.setT_spec h.wf h.cok (setPf ((v, r) :: fs.c.t.prf))).1
  have ne : ∀ {c u : Nat}, c < 6 → (ty.putF v (pfPut fl r)).col c u = ty.col c u := fun hc => ite_eq_right (by omega)
  have hR : PfRep (ty.putF v (pfPut fl r)) (setT (setPf ((v, r) :: fs.c.t.prf)) fs) := by
    refine ⟨fun u hu => (ite_eq_right fun q => ?_).trans (hg.vz u hu), fun u u0 u1 => ?_, fun p hp => ?_⟩
    · have := hv.2; have hu : fs.vals.size ≤ u := hu; omega
    · show _ = pfW (NM.assoc u ((v, r) :: fs.c.t.prf))
      rw [assoc_consP]
      by_cases e : u = v
      · subst e
        rw [show (ty.putF u (pfPut fl r)).col 6 u = _ from ite_eq_left ⟨Nat.le_refl _, rfl⟩, ite_eq_left rfl]; exact p1
      · rw [show (ty.putF v (pfPut fl r)).col 6 u = _ from ite_eq_right fun q => e q.2, ite_eq_right e]; exact hg.v u u0 u1
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hv.2
      · exact hg.rg p hp
  refine ⟨fl, m', ty.putF v (pfPut fl r), hc, e1, (h.tyw (s' := { s with mem := m' }) (ty' := ty.putF v (pfPut fl r)) (T' := T) hV (setPf ((v, r) :: fs.c.t.prf)) (SameF.refl _) (fun S F cells q => ?_) (fun a a1 _ => hmm a a1) ⟨rfl, rfl⟩ rfl rfl rfl ?_
    (hT.put h.tab (SameF.refl _) hle hmm hv.2 (p2.trans (by rw [e])) hR)).2⟩
  · obtain ⟨m2, e2, q2, -⟩ := q.putFlag hv.1 hv.2 p3
    obtain rfl := Option.some.inj (e1.symm.trans e2)
    exact q2
  · have hCo := h.cols
    exact { hCo with
      zero := fun c u hu => (ite_eq_right (by have := hv.2; have hu : fs.vals.size ≤ u := hu; omega)).trans (hCo.zero c u hu)
      wcc := fun u r0 h1 h2 h3 => (ne (by decide)).trans (hCo.wcc u r0 h1 h2 h3)
      w := fun u r0 h1 h2 h3 => (ne (by decide)).trans (hCo.w u r0 h1 h2 h3)
      red := fun u h1 => (ne (by decide)).trans (hCo.red u h1)
      unf := fun u h1 => (ne (by decide)).trans (hCo.unf u h1)
      dom := fun u n f h1 => (ne (by decide)).trans (hCo.dom u n f h1)
      fixC := fun k r hr => (hCo.fixC k r hr).imp id id
      fixW := fun k r hr => (hCo.fixW k r hr).imp id id
      burn := (show ld64 C m' GFUEL = ld64 C s.mem GFUEL by simp only [ld64, hfu]).trans hCo.burn }
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.EPre.putPf
