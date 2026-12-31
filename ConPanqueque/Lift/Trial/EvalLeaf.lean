import ConPanqueque.Lift.Trial.EvalInv

/-!
# Trial: the caches of the leaves

Reads and writes of the leaf cache (`lcGet`, `lcPut`) and of the values of constants without levels (`cval`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (FRec FCell AtomOps Atoms lcPut lcGet cvPut evPut)

variable {σ : Type}

theorem lcK_toNat {i : Nat} {N : W} (hi : i < 2 ^ 32) (hN : N.toNat < 2 ^ 32) :
    (lcK i N).toNat = ((i + 1) % 2 ^ 32) * 2 ^ 32 + N.toNat := by
  have h1 : (nw i + 1).toNat = i + 1 := by
    rw [BitVec.toNat_add, nw_toNat hi, show (1 : W).toNat = 1 from rfl]; omega
  have h2 : ((nw i + 1) <<< (32 : Nat)).toNat = 2 ^ 32 * ((i + 1) % 2 ^ 32) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h1]; omega
  rw [lcK, BitVec.toNat_or, h2, ← Nat.two_pow_add_eq_or_of_lt hN]; omega

theorem lcK_inj {i i' : Nat} {N N' : W} (hi : i < 2 ^ 32) (hi' : i' < 2 ^ 32) (hN : N.toNat < 2 ^ 32) (hN' : N'.toNat < 2 ^ 32)
    (e : lcK i N = lcK i' N') : i = i' ∧ N = N' := by
  have := congrArg BitVec.toNat e
  rw [lcK_toNat hi hN, lcK_toNat hi' hN'] at this
  exact ⟨by omega, BitVec.eq_of_toNat_eq (by omega)⟩

theorem lcJ_lt (k : W) : lcJ k < 2 ^ 13 := by
  have := (k * 11400714819323198485).isLt
  rw [lcJ, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

/-- The address as the program computes it. -/
theorem LCE_eq (k : W) : 148176371712 + (k * 11400714819323198485) >>> BitVec.toNat (64 - 13 : W) <<< (4 : Nat) = LCE (lcJ k) := by
  have h := lcJ_lt k
  have e51 : BitVec.toNat (64 - 13 : W) = 51 := rfl
  have eb : (148176371712 : W).toNat = 148176371712 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [(LCE_toNat h).1, e51, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, eb]
  unfold lcJ at h ⊢; omega

theorem or_xor_low {a e : W} (ha : a.toNat < 2 ^ 32) (he : e.toNat % 2 ^ 32 = 0) :
    (a ||| e) ^^^ e = a ∧ (((a ||| e) ^^^ e) >>> (32 : Nat) = 0) := by
  have hd : a &&& e = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases h : i < 32
    · have : e.getLsbD i = false := by
        have q := Nat.testBit_mod_two_pow e.toNat 32 i
        rw [he] at q
        simpa [h, BitVec.getLsbD] using q.symm
      simp [this]
    · have : a.getLsbD i = false := by
        rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  have h1 : (a ||| e) ^^^ e = a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun x => x.getLsbD i) hd
    simp only [BitVec.getLsbD_and] at this
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
    cases h2 : a.getLsbD i <;> cases h3 : e.getLsbD i <;> simp_all
  refine ⟨h1, ?_⟩
  rw [h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ha]; rfl

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {cells : Array FCell}
  {nn : Nat} {ty : Gh} {b : W} {m : W → W} {φ : HolFfiState σ} {I : IdMap} {fs : NM.L2.State}

theorem EvM.N_lt (h : EvM L cells nn ty b m φ I fs) {n : Nat} (hn : n < nn) : (I.N n).toNat < 2 ^ 32 := by
  obtain ⟨S, F, hM⟩ := h.mach; exact hM.idr.N_lt n hn

/-- **Reading the leaf cache.** -/
theorem EvM.lcRead (h : EvM L cells nn ty b m φ I fs) (hC : EvC L I nn) {i n : Nat} (hi : i < 2 ^ 32) (hn : n < nn) :
    ∃ w, ld64 C m (LCE (lcJ (lcK i (I.N n)))) = some w ∧
      (w ≠ lcK i (I.N n) → lcGet ops fs i n = none) ∧
      (w = lcK i (I.N n) → ∃ v, lcGet ops fs i n = some v ∧ v < fs.vals.size ∧
        ld32 C m (LCE (lcJ (lcK i (I.N n))) + 8) = some (I.V v)) := by
  have hj := lcJ_lt (lcK i (I.N n))
  obtain ⟨e0, e8⟩ := LCE_toNat hj
  obtain ⟨a1, a2⟩ := h.lc _ hj
  have hNl := h.N_lt hn
  refine ⟨m (LCE (lcJ (lcK i (I.N n)))), by rw [ld64, ite_eq_left (hC.dom _ (by omega) (.inr (.inl ⟨by omega, by omega⟩)))], ?_, ?_⟩
  · intro hw
    unfold lcGet
    rw [hC.slot i n hi hn]
    cases ha : NM.assoc (lcJ (lcK i (I.N n))) fs.c.lc with
    | none => rfl
    | some p =>
      obtain ⟨⟨i', n'⟩, v⟩ := p
      obtain ⟨b1, b2, b3, b4, b5⟩ := a2 i' n' v ha
      simp only
      rw [ite_eq_right]
      intro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact hw b4
  · intro hw
    unfold lcGet
    rw [hC.slot i n hi hn]
    cases ha : NM.assoc (lcJ (lcK i (I.N n))) fs.c.lc with
    | none =>
      exfalso
      have h0 := hw.symm.trans (a1 ha)
      have := congrArg BitVec.toNat h0
      rw [lcK_toNat hi hNl, show (0 : W).toNat = 0 from rfl] at this
      have := h.nod.lo n hn; omega
    | some p =>
      obtain ⟨⟨i', n'⟩, v⟩ := p
      obtain ⟨b1, b2, b3, b4, b5⟩ := a2 i' n' v ha
      obtain ⟨rfl, e⟩ := lcK_inj b1 hi (h.N_lt b2) hNl (b4.symm.trans hw)
      obtain ⟨S, F, hM⟩ := h.mach
      obtain rfl := hM.idr.N_inj n' n b2 hn e
      exact ⟨v, by simp, b3, b5⟩

/-- An operation that writes the leaf cache or a constant's value. -/
theorem EvM.leafStep {m' : W → W} {fs' : NM.L2.State} (h : EvM L cells nn ty b m φ I fs) (hb : TopOK b)
    (hv : fs'.vals = fs.vals) (hfr : fs'.frames = fs.frames) (hno : fs'.nodes = fs.nodes) (hat : fs'.atoms = fs.atoms)
    (hev : fs'.c.ev = fs.c.ev) (hor : fs'.c.org = fs.c.org) (hlc : LcOK C m' I nn fs') (hkv : KvOK m' I fs')
    (ho : ∀ a, ¬ AreaL a → ¬ AreaK a → m' a = m a) :
    EvM L cells nn ty b m' φ I fs' ∧ EvO C L.A b m m' := by
  obtain ⟨S, F, hM⟩ := h.mach
  have e1 := GSS_nat; have e2 := GEP_nat
  have nL : ∀ a, (AreaS a ∨ AreaC a ∨ AreaN a ∨ AreaFC a ∨ a = GSS) → m' a = m a := fun a q => by
    refine ho a (fun ha => ?_) fun ha => ?_
    all_goals
      unfold AreaL at * <;> unfold AreaK at * <;> unfold AreaC AreaN AreaFC at q
      rcases q with q | q | q | q | rfl <;> first | omega | (have := q.cases; omega)
  have hM' : Mach C m' I S F cells nn fs' ty := by
    have := hM.own_same fun a ha => nL a (ha.elim .inl fun q => by simp [q])
    exact this.cong hv hfr hev hor
  refine ⟨⟨⟨S, F, hM'⟩, ?_, ?_, ?_, hlc, hkv, ?_, ?_, h.hint⟩, ?_, ?_⟩
  · rw [hv]; exact h.far.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => nL a (by simp [ha])
  · exact h.frc.frame (IdExt.refl _ _) ⟨fun _ _ q => by rw [hfr]; exact q, by rw [hv]; exact Nat.le_refl _⟩ fun a ha => nL a (by simp [ha])
  · rw [hno]; exact h.nod.frame (fun n hn => hM.idr.N_lt n hn) rfl fun a ha => nL a (by simp [ha])
  · rw [hat]; exact L.frame _ _ _ (fun a ha => ho a (fun q => L.sep a ha (by simp [q])) fun q => L.sep a ha (by simp [q])) h.lvl
  · rw [nL GSS (by simp)]; exact h.ss
  · exact fun a ha => ho a (fun q => ha (by simp [AreaE, q])) fun q => ha (by simp [AreaE, q])
  · exact Keep.of_out (Nat.le_trans hb.hi (by decide)) fun a ha =>
      ho a (fun q => ha.not (by simp [q])) fun q => ha.not (by simp [q])

/-- **Writing the leaf cache.** -/
theorem EvM.lcWrite (h : EvM L cells nn ty b m φ I fs) (hC : EvC L I nn) (hb : TopOK b) {i n v : Nat} (hi : i < 2 ^ 32)
    (hn : n < nn) (hv : v < fs.vals.size) :
    ∃ m1 m2, st64 C m (LCE (lcJ (lcK i (I.N n)))) (lcK i (I.N n)) = some m1 ∧
      st32 C m1 (LCE (lcJ (lcK i (I.N n))) + 8) (I.V v) = some m2 ∧
      EvM L cells nn ty b m2 φ I (lcPut ops i n v fs) ∧ EvO C L.A b m m2 := by
  have hj := lcJ_lt (lcK i (I.N n))
  obtain ⟨e0, e8⟩ := LCE_toNat hj
  obtain ⟨S, F, hM⟩ := h.mach
  have d0 := hC.dom (LCE (lcJ (lcK i (I.N n)))) (by omega) (.inr (.inl ⟨by omega, by omega⟩))
  have d8 := hC.dom (LCE (lcJ (lcK i (I.N n))) + 8) (by omega) (.inr (.inl ⟨by omega, by omega⟩))
  have a8 := align8_of_aligned (LCE (lcJ (lcK i (I.N n))) + 8) (by omega)
  obtain ⟨m1, g1, v1, w1, k1⟩ := st64_frame (C := C) (m := m) (lcK i (I.N n)) d0
  obtain ⟨m2, g2, v2, w2, k2⟩ := st32_frame (C := C) (m := m1) (a := LCE (lcJ (lcK i (I.N n))) + 8) (I.V v) (by omega) (by rw [a8]; exact d8)
  rw [a8] at k2
  refine ⟨m1, m2, g1, g2, h.leafStep hb rfl rfl rfl rfl rfl rfl ?_ ?_ fun a ha _ => ?_⟩
  · intro j hj'
    obtain ⟨f0, f8⟩ := LCE_toNat hj'
    have q := align8_toNat (LCE j + 8)
    show (NM.assoc j ((ops.slot i n, ((i, n), v)) :: fs.c.lc) = none → _) ∧ ∀ i' n' v', NM.assoc j ((ops.slot i n, ((i, n), v)) :: fs.c.lc) = some ((i', n'), v') → _
    rw [hC.slot i n hi hn]
    by_cases e : j = lcJ (lcK i (I.N n))
    · subst e
      refine ⟨fun h => by simp [NM.assoc] at h, fun i' n' v' q => ?_⟩
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (i = i' ∧ n = n') ∧ v = v' := by simpa [NM.assoc] using q
      refine ⟨hi, hn, hv, ?_, ?_⟩
      · rw [k2 _ (ne_of_toNat (by omega)), v1]
      · rw [v2, lo32_small (hM.V_lt' hv)]
    · have hne : (lcJ (lcK i (I.N n)) = j) = False := by simp; exact fun q => e q.symm
      simp only [NM.assoc, hne, ↓reduceIte]
      have m0 : m2 (LCE j) = m (LCE j) := by rw [k2 _ (ne_of_toNat (by omega)), k1 _ (ne_of_toNat (by omega))]
      have m8 : ld32 C m2 (LCE j + 8) = ld32 C m (LCE j + 8) := by
        refine ld32_congr (by omega) ?_
        rw [k2 _ (ne_of_toNat (by omega)), k1 _ (ne_of_toNat (by omega))]
      rw [m0, m8]; exact h.lc j hj'
  · refine h.kv.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => ?_
    have e2 := GEP_nat
    unfold AreaK at ha
    rw [k2 _ (ne_of_toNat (by rcases ha with ha | rfl <;> omega)), k1 _ (ne_of_toNat (by rcases ha with ha | rfl <;> omega))]
  · unfold AreaL at ha
    rw [k2 _ (ne_of_toNat (by omega)), k1 _ (ne_of_toNat (by omega))]

/-- **Reading the value of a constant without levels.** -/
theorem EvM.kvRead (h : EvM L cells nn ty b m φ I fs) (hC : EvC L I nn) {c : Nat} (hc : c < 2 ^ 27) :
    ∃ w g, ld64 C m (KVE c) = some w ∧ ld64 C m GEP = some g ∧
      ((w ^^^ g) >>> (32 : Nat) ≠ 0 → NM.assoc c fs.c.cval = none) ∧
      ((w ^^^ g) >>> (32 : Nat) = 0 → ∃ v, NM.assoc c fs.c.cval = some v ∧ v < fs.vals.size ∧ w ^^^ g = I.V v) := by
  have e := KVE_toNat hc
  obtain ⟨S, F, hM⟩ := h.mach
  refine ⟨m (KVE c), m GEP, by rw [ld64, ite_eq_left (hC.dom _ (by omega) (.inr (.inr (.inl ⟨by omega, by omega⟩))))],
    by rw [ld64, ite_eq_left (hC.dom _ (by decide) (by simp))], ?_, ?_⟩ <;> intro hw
  · cases ha : NM.assoc c fs.c.cval with
    | none => rfl
    | some v =>
      obtain ⟨q1, q2⟩ := (h.kv.2 c hc).2 v ha
      exact absurd (by rw [q2]; exact (or_xor_low (hM.V_lt' q1) h.kv.1.1).2) hw
  · cases ha : NM.assoc c fs.c.cval with
    | none => exact absurd hw (gen_ne ((h.kv.2 c hc).1 ha) h.kv.1.1)
    | some v =>
      obtain ⟨q1, q2⟩ := (h.kv.2 c hc).2 v ha
      exact ⟨v, rfl, q1, by rw [q2]; exact (or_xor_low (hM.V_lt' q1) h.kv.1.1).1⟩

/-- **Writing it.** -/
theorem EvM.kvWrite (h : EvM L cells nn ty b m φ I fs) (hC : EvC L I nn) (hb : TopOK b) {c v : Nat} (hc : c < 2 ^ 27)
    (hv : v < fs.vals.size) :
    ∃ g m1, ld64 C m GEP = some g ∧ st64 C m (KVE c) (I.V v ||| g) = some m1 ∧
      EvM L cells nn ty b m1 φ I (cvPut c v fs) ∧ EvO C L.A b m m1 := by
  have e := KVE_toNat hc
  have e2 := GEP_nat
  obtain ⟨m1, g1, v1, w1, k1⟩ := st64_frame (C := C) (m := m) (I.V v ||| m GEP)
    (hC.dom (KVE c) (by omega) (.inr (.inr (.inl ⟨by omega, by omega⟩))))
  refine ⟨m GEP, m1, by rw [ld64, ite_eq_left (hC.dom _ (by decide) (by simp))], g1, h.leafStep hb rfl rfl rfl rfl rfl rfl ?_ ?_ fun a _ ha => ?_⟩
  · refine h.lc.frame (IdExt.refl _ _) (Nat.le_refl _) rfl fun a ha => k1 _ (ne_of_toNat ?_)
    unfold AreaL at ha; omega
  · have eg : m1 GEP = m GEP := k1 _ (ne_of_toNat (by omega))
    refine ⟨by rw [eg]; exact h.kv.1, fun c' hc' => ?_⟩
    have e' := KVE_toNat hc'
    show (NM.assoc c' ((c, v) :: fs.c.cval) = none → _) ∧ ∀ v', NM.assoc c' ((c, v) :: fs.c.cval) = some v' → _
    by_cases ec : c' = c
    · subst ec
      refine ⟨fun h => by simp [NM.assoc] at h, fun v' q => ?_⟩
      obtain rfl : v = v' := by simpa [NM.assoc] using q
      exact ⟨hv, by rw [v1, eg]⟩
    · have hne : (c = c') = False := by simp; exact fun q => ec q.symm
      simp only [NM.assoc, hne, ↓reduceIte]
      rw [eg, k1 _ (ne_of_toNat (by omega))]; exact h.kv.2 c' hc'
  · unfold AreaK at ha
    exact k1 _ (ne_of_toNat (by omega))

end
end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.EvM.lcWrite
#print axioms ConPanqueque.Lift.Stores.EvM.kvWrite
