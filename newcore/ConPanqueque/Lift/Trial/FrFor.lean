import ConPanqueque.Lift.Trial.FrMake
import ConPanqueque.NM.L2.RepN

/-!
# Trial: the frame cache

`FrcOK`: every filled entry of the frame cache names a frame of the store that is the trimming its key describes.
**`fr_make_c0_wp`**: `fr_make_c` without a new binding.  `NodeRow`: the row of a node
in memory.  **`fr_for_wp`**: `fr_for` is `frFor`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small pair pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (FRec FCell internF findIx findIx_some trimGoI)

variable {σ : Type}

/-- The entries of the frame cache: `2^12` rows of 32 B. -/
def FRC (j : Nat) : W := BitVec.ofNat 64 (148178468864 + 32 * j)

theorem FRC_toNat {j : Nat} (h : j < 2 ^ 12) : (FRC j).toNat = 148178468864 + 32 * j := by
  rw [FRC, BitVec.toNat_ofNat]; omega

def AreaC (a : W) : Prop := 148178468864 ≤ a.toNat ∧ a.toNat < 148178468864 + 2 ^ 17

/-- The tag of a request: the kind of new binding and the level-parameter flag. -/
def tagC (push : Nat) (lp : Bool) : W := BitVec.ofNat 64 (push + if lp then 4 else 0)

/-- The slots under a new binding: 0 none, 1 the value `v`, 2 one the node does not use. -/
def bindS (push v : Nat) (xs : List Nat) : List Nat :=
  if push = 0 then xs else if push = 1 then v :: xs else 0 :: xs

/-- The frame a request asks for. -/
def reqF (push v : Nat) (lp : Bool) (mw : W) (fr : FRec) : FRec :=
  ⟨if lp then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord mw.toNat) 0 (bindS push v fr.slots)⟩

/-- A filled entry answers its request. -/
structure FrcAt (C : Ctx) (m : W → W) (I : IdMap) (fs : NM.L2.State) (e key : W) : Prop where
  ok : ∃ f fr v push lp mw f', fs.frames[f]? = some fr ∧ v < fs.vals.size ∧ push ≤ 2 ∧
    key = pair (I.V v) (I.F f) ∧ ld64 C m (e + 8) = some mw ∧ ld32 C m (e + 16) = some (tagC push lp) ∧
    fs.frames[f']? = some (reqF push v lp mw fr) ∧ ld32 C m (e + 20) = some (I.F f')

def FrcOK (C : Ctx) (m : W → W) (I : IdMap) (fs : NM.L2.State) : Prop :=
  ∀ j, j < 2 ^ 12 → ∀ key, ld64 C m (FRC j) = some key → key ≠ 0 → FrcAt C m I fs (FRC j) key

/-- Growth of the stores: earlier rows stay. -/
structure Grow (fs fs' : NM.L2.State) : Prop where
  frames : ∀ (f : Nat) (fr : FRec), fs.frames[f]? = some fr → fs'.frames[f]? = some fr
  vals : fs.vals.size ≤ fs'.vals.size

theorem internF_grow {fr : FRec} {fs fs' : NM.L2.State} {f : Nat} (h : internF fr fs = .ok (f, fs')) :
    Grow fs fs' ∧ fs'.frames[f]? = some fr := by
  unfold internF at h
  split at h
  · rename_i i hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨j, hj, hg⟩ := findIx_some hi
    rw [Array.getElem?_toList] at hg
    obtain rfl : i = j := by omega
    exact ⟨⟨fun _ _ h => h, Nat.le_refl _⟩, hg⟩
  · split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨⟨fun g fr' hg => ?_, Nat.le_refl _⟩, by simp⟩
      have := (Array.getElem?_eq_some_iff.mp hg).1
      show (fs.frames.push fr)[g]? = _
      rw [Array.getElem?_push, ite_eq_right (by omega)]; exact hg
    · exact nomatch h

theorem FrcAt.mono {C : Ctx} {m m' : W → W} {I I' : IdMap} {fs fs' : NM.L2.State} {e key : W}
    (h : FrcAt C m I fs e key) (hx : IdExt I I' fs) (hg : Grow fs fs')
    (h1 : ld64 C m' (e + 8) = ld64 C m (e + 8)) (h2 : ld32 C m' (e + 16) = ld32 C m (e + 16))
    (h3 : ld32 C m' (e + 20) = ld32 C m (e + 20)) : FrcAt C m' I' fs' e key := by
  obtain ⟨f, fr, v, push, lp, mw, f', a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.ok
  refine ⟨f, fr, v, push, lp, mw, f', hg.frames _ _ a1, Nat.lt_of_lt_of_le a2 hg.vals, a3, ?_, h1.trans a5, h2.trans a6,
    hg.frames _ _ a7, ?_⟩
  · rw [hx.V v a2, hx.F f (Array.getElem?_eq_some_iff.mp a1).1]; exact a4
  · rw [h3, a8, hx.F f' (Array.getElem?_eq_some_iff.mp a7).1]

/-- The words of entry `j`. -/
theorem frc_words {j : Nat} (h : j < 2 ^ 12) : (FRC j).toNat % 8 = 0 ∧ (FRC j + 8).toNat = (FRC j).toNat + 8 ∧
    (FRC j + 16).toNat = (FRC j).toNat + 16 ∧ (FRC j + 20).toNat = (FRC j).toNat + 20 := by
  have := FRC_toNat h
  exact ⟨by omega, addK _ 8 (by omega), addK _ 16 (by omega), addK _ 20 (by omega)⟩

/-- The cache stays when its words do. -/
theorem FrcOK.frame {C : Ctx} {m m' : W → W} {I I' : IdMap} {fs fs' : NM.L2.State} (h : FrcOK C m I fs)
    (hx : IdExt I I' fs) (hg : Grow fs fs') (hm : ∀ a, AreaC a → m' a = m a) : FrcOK C m' I' fs' := by
  intro j hj key hk h0
  obtain ⟨e0, e8, e16, e20⟩ := frc_words hj
  have e := FRC_toNat hj
  have q1 := align8_toNat (FRC j + 16); have q2 := align8_toNat (FRC j + 20)
  have w : ∀ a : W, 148178468864 ≤ a.toNat → a.toNat < 148178468864 + 2 ^ 17 → m' a = m a := fun a a1 a2 => hm a ⟨a1, a2⟩
  rw [ld64, w _ (by omega) (by omega)] at hk
  exact (h j hj key hk h0).mono hx hg (by rw [ld64, ld64, w _ (by omega) (by omega)])
    (ld32_congr (by omega) (w _ (by omega) (by omega))) (ld32_congr (by omega) (w _ (by omega) (by omega)))

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

theorem Mach.V_lt' {m : W → W} (h : Mach C m I S F cells nn fs ty) {v : Nat} (hv : v < fs.vals.size) :
    (I.V v).toNat < 2 ^ 32 := by
  rcases Nat.eq_zero_or_pos v with rfl | h0
  · rw [h.v0]; decide
  · exact h.V_lt h0 hv

theorem Mach.V_inj' {m : W → W} (h : Mach C m I S F cells nn fs ty) {v v' : Nat} (hv : v < fs.vals.size)
    (hv' : v' < fs.vals.size) (e : I.V v = I.V v') : v = v' := by
  have key : ∀ u, 0 < u → u < fs.vals.size → I.V u ≠ I.V 0 := fun u h0 hu e => by
    have := h.st.vf.ids.V_lo u h0 hu
    rw [e, h.v0, show (0 : W).toNat = 0 from rfl] at this; omega
  rcases Nat.eq_zero_or_pos v with rfl | h0 <;> rcases Nat.eq_zero_or_pos v' with rfl | h0'
  · rfl
  · exact absurd e.symm (key _ h0' hv')
  · exact absurd e (key _ h0 hv)
  · exact h.st.vf.ids.V_inj h0 hv h0' hv' e

/-- A stored frame is found again. -/
theorem Mach.stored {m : W → W} (h : Mach C m I S F cells nn fs ty) {f : Nat} {fr : FRec}
    (hf : fs.frames[f]? = some fr) : internF fr fs = .ok (f, fs) := by
  refine NM.L2.internF_stored hf fun i j hi hj => ?_
  obtain ⟨w, hw, hk⟩ := h.st.ff.row i fr hi
  obtain ⟨w', hw', hk'⟩ := h.st.ff.row j fr hj
  obtain rfl := NM.L2.FRep.det h.st.ff.far hw hw'
  have li := (Array.getElem?_eq_some_iff.mp hi).1; have lj := (Array.getElem?_eq_some_iff.mp hj).1
  exact h.st.vf.ids.F_inj i j li lj (h.st.fra.key_inj (h.st.fr_id li).1 (h.st.fr_id lj).1 (hk.trans hk'.symm))

theorem tagC_inj : ∀ {p p' : Nat} {l l' : Bool}, p ≤ 2 → p' ≤ 2 → tagC p l = tagC p' l' → p = p' ∧ l = l' := by
  intro p p' l l' h h' e
  have := congrArg BitVec.toNat e
  simp only [tagC, BitVec.toNat_ofNat] at this
  cases l <;> cases l' <;> simp at this ⊢ <;> omega

/-- **`fr_make_c` without a new binding.** -/
theorem fr_make_c0_wp {s : St σ} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (h : Mach C s.mem I S F cells nn fs ty)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hc : FrcOK C s.mem I fs) (hh : HintOk s.ffi relName)
    (hdom : ∀ a : W, a.toNat % 8 = 0 → AreaC a → C.dom a = true)
    {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (m : W) (lp : Bool) :
    wp (Nm.l_fr_make_c C (I.F f) m (if lp then 1 else 0) 0 0) (fun x s' => SameF s.ffi s'.ffi ∧ ∃ f' fs' I' F',
      internF ⟨if lp then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord m.toNat) 0 fr.slots⟩ fs = .ok (f', fs') ∧
        x = I'.F f' ∧ IdExt I I' fs ∧ I'.V = I.V ∧ Mach C s'.mem I' S F' cells nn fs' ty ∧ FrcOK C s'.mem I' fs' ∧
        ∀ a, ¬ AreaS a → ¬ AreaC a → s'.mem a = s.mem a) X s := by
  obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  unfold Nm.l_fr_make_c
  show wp (Nm.s_fr_make_c C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_fr_make_c]
  generalize hH : (((I.F f <<< (32 : Nat) ||| 0) ^^^ (0 ||| (if lp = true then (1 : W) else 0) <<< (2 : Nat)) <<< (29 : Nat)) *
    11400714819323198485 ^^^ m * 14029467366897019727) = H
  have ht : (0 ||| (if lp = true then (1 : W) else 0) <<< (2 : Nat)) = tagC 0 lp := by cases lp <;> decide
  have hk : ((0 : W) <<< (32 : Nat) ||| I.F f) = pair (I.V 0) (I.F f) := by rw [h.v0]; rfl
  obtain ⟨j, hj, he⟩ : ∃ j, j < 2 ^ 12 ∧ 148178468864 + H >>> BitVec.toNat (64 - 12) <<< (5 : Nat) = FRC j := by
    have e52 : BitVec.toNat (64 - 12 : W) = 52 := rfl
    have hl := H.isLt
    refine ⟨(H >>> (52 : Nat)).toNat, ?_, ?_⟩
    · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    · apply BitVec.eq_of_toNat_eq
      have hj : (H >>> (52 : Nat)).toNat < 2 ^ 12 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
      have eb : (148178468864 : W).toNat = 148178468864 := rfl
      rw [e52, FRC_toNat hj, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, eb]; omega
  have hKl : tagC 0 lp = lo32 (tagC 0 lp) := by cases lp <;> decide
  obtain ⟨e0, e8, e16, e20⟩ := frc_words hj
  have eF := FRC_toNat hj
  have dj : ∀ a : W, a.toNat % 8 = 0 → (FRC j).toNat ≤ a.toNat → a.toNat < (FRC j).toNat + 32 → C.dom a = true :=
    fun a a1 a2 a3 => hdom a a1 ⟨by omega, by omega⟩
  have q16 := align8_toNat (FRC j + 16); have q20 := align8_toNat (FRC j + 20)
  have hsrc : (I.F f).toNat < 2 ^ 32 := by omega
  have hkne : pair (I.V 0) (I.F f) ≠ 0 := fun e => by
    have e' : I.F f = 0 := by
      have := hk.trans e; rwa [show (0 : W) <<< (32 : Nat) = 0 from rfl, zor] at this
    rw [e', show (0 : W).toNat = 0 from rfl] at i1; omega
  simp only [ht, he]
  refine wp_ev (a := s.mem (FRC j)) (by rw [ld64, ite_eq_left (dj _ e0 (by omega) (by omega))]) (wp_retS ?_)
  refine wp_seqI (fun vs s' => s = s' ∧ vs = [FRC j, H, tagC 0 lp, I.F f, m, if lp then 1 else 0, 0, 0]) ?_ ?_
  · refine wp_ite (fun e1 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    have e1 := e1.trans hk
    have hat := hc j hj _ (by rw [ld64, ite_eq_left (dj _ e0 (by omega) (by omega))]) (by rw [e1]; exact hkne)
    obtain ⟨g, gr, v, push, lp', mw, f', a1, a2, a3, a4, a5, a6, a7, a8⟩ := hat.ok
    refine wp_ev (a := mw) (by exact a5) (wp_ite (fun e2 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    refine wp_ev (a := tagC push lp') (by exact a6) (wp_ite (fun e3 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    refine wp_ev (a := I.F f') (by exact a8) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ?_)
    have hgl := (Array.getElem?_eq_some_iff.mp a1).1; have hfl := (Array.getElem?_eq_some_iff.mp hf).1
    obtain ⟨k1, k2⟩ := pair_inj (h.V_lt' a2) (h.idr.F_lt g hgl) (h.V_lt' h.st.vpos) hsrc (a4.symm.trans e1)
    obtain rfl := h.V_inj' a2 h.st.vpos k1
    obtain rfl := h.idr.F_inj g f hgl hfl k2
    obtain ⟨rfl, rfl⟩ := tagC_inj a3 (by decide) e3
    obtain rfl : gr = fr := Option.some.inj (a1.symm.trans hf)
    subst e2
    exact ⟨SameF.refl _, f', fs, I, F, h.stored a7, rfl, IdExt.refl _ _, rfl, h, hc, fun _ _ _ => rfl⟩
  rintro vs s' ⟨rfl, rfl⟩
  have key := fr_make_slow0_wp (s := s.dec) hX h hfar hh hf m (if lp then 1 else 0)
  refine wp_call (key.imp ?_ fun _ _ _ x => wp_throw x)
  rintro x ⟨m1, c1, f1⟩ ⟨u1, f', fs', I', F', u2, rfl, u4, u5, u6, u7⟩
  have hiff : (if (if lp = true then (1 : W) else 0) ≠ 0 then fr.inst else 0) = if lp = true then fr.inst else 0 := by
    cases lp <;> rfl
  rw [hiff] at u2
  have u6 : Mach C m1 I' S F' cells nn fs' ty := u6
  have u7 : ∀ a, ¬ AreaS a → m1 a = s.mem a := u7
  obtain ⟨hgr, hf'⟩ := internF_grow u2
  have hf'l := (Array.getElem?_eq_some_iff.mp hf').1
  have hx32 : (I'.F f').toNat < 2 ^ 32 := u6.idr.F_lt f' hf'l
  have hCS : ∀ a, AreaC a → ¬ AreaS a := fun a ha q => by
    have eN : VN.toNat = 68719477768 := rfl
    have eS : SPP.toNat = 68719477776 := rfl
    have eW : FWP.toNat = 68719477784 := rfl
    unfold AreaC at ha
    rcases q with (q | rfl | rfl | q | q | q) | (q | rfl | q | q) | q
    all_goals first | omega | (unfold AreaM at q; omega)
  obtain ⟨m2, g1, v2, w2, k2⟩ := st64_frame (C := C) (m := m1) (a := FRC j) ((0 : W) <<< (32 : Nat) ||| I.F f) (dj _ e0 (by omega) (by omega))
  obtain ⟨m3, g2, v3, w3, k3⟩ := st64_frame (C := C) (m := m2) (a := FRC j + 8) m (dj _ (by omega) (by omega) (by omega))
  obtain ⟨m4, g3, v4, w4, k4⟩ := st32_frame (C := C) (m := m3) (a := FRC j + 16) (tagC 0 lp) (by omega) (dj _ (by omega) (by omega) (by omega))
  obtain ⟨m5, g4, v5, w5, k5⟩ := st32_frame (C := C) (m := m4) (a := FRC j + 20) (I'.F f') (by omega) (dj _ (by omega) (by omega) (by omega))
  have hout : ∀ a : W, (a.toNat < (FRC j).toNat ∨ (FRC j).toNat + 32 ≤ a.toNat) → m5 a = m1 a := fun a ha =>
    (k5 a (ne_of_toNat (by omega))).trans ((k4 a (ne_of_toNat (by omega))).trans
      ((k3 a (ne_of_toNat (by omega))).trans (k2 a (ne_of_toNat (by omega)))))
  refine wp_upd (m := m2) g1 (wp_upd (m := m3) g2 (wp_upd (m := m4) g3 (wp_upd (m := m5) g4 (wp_pure
    ⟨u1, f', fs', I', F', u2, rfl, u4, u5, ?_, ?_, fun a ha hb => ?_⟩))))
  · -- the stores do not read the cache
    have hsame : ∀ a, AreaS a ∨ AreaFC a → m5 a = m1 a := fun a ha => hout a (Decidable.byContradiction fun hn =>
      ha.elim (hCS a ⟨by omega, by omega⟩) fun q => by unfold AreaFC at q; omega)
    exact u6.own_same hsame
  · show FrcOK C m5 I' fs'
    intro i hi key' hk' h0'
    by_cases hij : i = j
    · subst hij
      have hk1 : m5 (FRC i) = pair (I.V 0) (I.F f) := by
        rw [k5 _ (ne_of_toNat (by omega)), k4 _ (ne_of_toNat (by omega)), k3 _ (ne_of_toNat (by omega)), v2, hk]
      rw [ld64, ite_eq_left (dj _ e0 (by omega) (by omega)), hk1] at hk'
      obtain rfl := Option.some.inj hk'
      refine ⟨f, fr, 0, 0, lp, m, f', hgr.frames _ _ hf, u6.st.vpos, by decide, ?_, ?_, ?_, hf', ?_⟩
      · rw [u4.V 0 h.st.vpos, u4.F f (Array.getElem?_eq_some_iff.mp hf).1]
      · rw [ld64, ite_eq_left (dj _ (by omega) (by omega) (by omega)), k5 _ (ne_of_toNat (by omega)),
          k4 _ (ne_of_toNat (by omega)), v3]
      · rw [w5 _ (by omega) (ne_of_toNat (by omega)), v4, ← hKl]
      · rw [v5, lo32_small hx32]
    · have eF' := FRC_toNat hi
      obtain ⟨d0, d8, d16, d20⟩ := frc_words hi
      have p1 := align8_toNat (FRC i + 16); have p2 := align8_toNat (FRC i + 20)
      have hc1 : FrcOK C m1 I' fs' := hc.frame u4 hgr fun a ha => u7 a (hCS a ha)
      rw [ld64, hout _ (by omega)] at hk'
      exact (hc1 i hi key' hk' h0').mono (IdExt.refl _ _) ⟨fun _ _ h => h, Nat.le_refl _⟩
        (by rw [ld64, ld64, hout _ (by omega)]) (ld32_congr (by omega) (hout _ (by omega)))
        (ld32_congr (by omega) (hout _ (by omega)))
  · refine (hout a (Decidable.byContradiction fun hn => hb ⟨by omega, by omega⟩)).trans (u7 a ha)


end

/-! ### Nodes -/

/-- The fields of a node's row: tag, and what the row names. -/
def NRow (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (N : W) : NM.L2.NRec → Prop
  | .bvar i => ld8 C m (N <<< (4 : Nat) + 12) = some 1 ∧ ld32 C m (N <<< (4 : Nat)) = some (nw i) ∧ i < 2 ^ 32
  | .sort l => ld8 C m (N <<< (4 : Nat) + 12) = some 2 ∧ ld32 C m (N <<< (4 : Nat)) = some (nw l) ∧ l < 2 ^ 32 ∧
      ∃ b, ld32 C m (N <<< (4 : Nat) + 4) = some b
  | .const c ls => ld8 C m (N <<< (4 : Nat) + 12) = some 3 ∧ ld32 C m (N <<< (4 : Nat)) = some (nw c) ∧
      ld32 C m (N <<< (4 : Nat) + 4) = some (nw ls) ∧ c < 2 ^ 27 ∧ ls < 2 ^ 32
  | .app f x hd => ld8 C m (N <<< (4 : Nat) + 12) = some 4 ∧ ld32 C m (N <<< (4 : Nat)) = some (I.N f) ∧
      ld32 C m (N <<< (4 : Nat) + 4) = some (I.N x) ∧ ld32 C m (N <<< (4 : Nat) + 8) = some (I.N hd) ∧
      f < nn ∧ x < nn ∧ hd < nn
  | .lam ty b => ld8 C m (N <<< (4 : Nat) + 12) = some 5 ∧ ld32 C m (N <<< (4 : Nat)) = some (I.N ty) ∧
      ld32 C m (N <<< (4 : Nat) + 4) = some (I.N b) ∧ ty < nn ∧ b < nn
  | .pi ty b => ld8 C m (N <<< (4 : Nat) + 12) = some 6 ∧ ld32 C m (N <<< (4 : Nat)) = some (I.N ty) ∧
      ld32 C m (N <<< (4 : Nat) + 4) = some (I.N b) ∧ ty < nn ∧ b < nn
  | .letE ty v b => ld8 C m (N <<< (4 : Nat) + 12) = some 7 ∧ ld32 C m (N <<< (4 : Nat)) = some (I.N ty) ∧
      ld32 C m (N <<< (4 : Nat) + 4) = some (I.N v) ∧ ld32 C m (N <<< (4 : Nat) + 8) = some (I.N b) ∧
      ty < nn ∧ v < nn ∧ b < nn
  | .lit k x => ld8 C m (N <<< (4 : Nat) + 12) = some (nw (k + 6)) ∧ 2 ≤ k ∧ k ≤ 5 ∧
      ld32 C m (N <<< (4 : Nat)) = some (nw x) ∧ x < 2 ^ 32
  | .proj s i e => ld8 C m (N <<< (4 : Nat) + 12) = some 12 ∧ ld32 C m (N <<< (4 : Nat)) = some (nw s) ∧
      ld32 C m (N <<< (4 : Nat) + 4) = some (I.N e) ∧ ld32 C m (N <<< (4 : Nat) + 8) = some (nw i) ∧
      s < 2 ^ 27 ∧ i < 2 ^ 32 ∧ e < nn

/-- The mask word of a node: the mask itself, or where the wide mask is. -/
structure MaskAt (C : Ctx) (m : W → W) (N M : W) : Prop where
  ok : ∃ w, ld32 C m (N <<< (2 : Nat)) = some w ∧
    ((¬ 2147483647 < w ∧ M = w) ∨
      (2147483647 < w ∧ 2147483647 < M ∧ ld64 C m (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat)) = some M ∧
        (140660178944 + (w >>> (1 : Nat) &&& 536870911) <<< (3 : Nat) : W).toNat < 142807662592))

/-- **The row of a node**: the fields, the level-parameter flag, the mask. -/
structure NodeRow (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (N : W) (e : NM.L2.NEnt) : Prop where
  row : NRow C m I nn N e.row
  lp : ∃ fl, ld8 C m (N <<< (4 : Nat) + 13) = some fl ∧ fl &&& 1 = if e.lp then 1 else 0
  mask : ∃ M, MaskAt C m N M ∧ ∀ i, e.mask.keep i = (NM.L2.Mask.ofWord M.toNat).keep i

/-- The nodes in memory. -/
structure NodeRep (C : Ctx) (m : W → W) (I : IdMap) (nn : Nat) (nodes : Array NM.L2.NEnt) : Prop where
  sz : nodes.size = nn
  cap : nn ≤ 2 ^ 32
  lo : ∀ n, n < nn → 2 ^ 31 ≤ (I.N n).toNat
  row : ∀ (n : Nat) (e : NM.L2.NEnt), nodes[n]? = some e → NodeRow C m I nn (I.N n) e
  /-- the overflow bit of the mask is bit 30 of a wide mask word (`NMOVF`); bit 0 of the mask is bit 0 of the word (`NM1`) -/
  ovf : ∀ (n : Nat) (e : NM.L2.NEnt), nodes[n]? = some e →
    ∃ w, ld32 C m (I.N n <<< (2 : Nat)) = some w ∧ (w >>> (30 : Nat) = 3 ↔ e.mask.ovf = true) ∧ (w &&& 1 = 0 ↔ e.mask.keep 0 = false)
  /-- with the overflow bit: the lower bound of the indices from 63 on (`NMWF`) -/
  far : ∀ (n : Nat) (e : NM.L2.NEnt), nodes[n]? = some e → e.mask.ovf = true →
    ∃ w, ld32 C m (I.N n <<< (2 : Nat)) = some w ∧ ld32 C m (264140488704 + (w >>> (1 : Nat) &&& 536870911) <<< (2 : Nat)) = some (nw e.far) ∧
      (264140488704 + (w >>> (1 : Nat) &&& 536870911) <<< (2 : Nat) : W).toNat < 265214230528
  /-- the range (`NRNG`); it does not depend on the atoms -/
  rng : ∀ n, n < nn → ∃ w, ld32 C m (I.N n <<< (4 : Nat) + 12) = some w ∧ ∀ A : NM.L2.Atoms, w >>> (16 : Nat) = nw (NM.rng (NM.L2.absN A nodes n))

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- A frame trimmed by its own mask word, with its own instance, is itself. -/
theorem Mach.same_frame {m : W → W} (h : Mach C m I S F cells nn fs ty) {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr)
    {M : W} (hM : ld64 C m (I.F f <<< (3 : Nat) + 8) = some M) {lp : Bool}
    (hi : lp = true ∨ ld32 C m (I.F f <<< (3 : Nat)) = some 0) :
    (⟨if lp then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord M.toNat) 0 fr.slots⟩ : FRec) = fr := by
  obtain ⟨w, ⟨w1, w2, -⟩, hrow⟩ := h.row hf
  have hok := h.st.ff.ok f fr hf
  have e1 : M = BitVec.ofNat 64 w.mask := Option.some.inj (hM.symm.trans hrow.fm)
  have e2 : M.toNat = (NM.L2.fPack fr.slots).word := by
    rw [e1, BitVec.toNat_ofNat, w2, Nat.mod_eq_of_lt (NM.L2.fPack_word_lt _)]
  rw [e2, NM.L2.trim_own hok.canon]
  have : (if lp = true then fr.inst else 0) = fr.inst := by
    rcases hi with rfl | hi
    · rfl
    · have h0 : nw w.inst = nw 0 := Option.some.inj (hrow.inst.symm.trans hi)
      have := nw_inj (by rw [w1]; exact hok.inst) (by decide) h0
      rw [← w1, this]; split <;> rfl
  rw [this]

/-- **`fr_for`** is `frFor`. -/
theorem fr_for_wp {s : St σ} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (h : Mach C s.mem I S F cells nn fs ty)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hc : FrcOK C s.mem I fs) (hh : HintOk s.ffi relName)
    (hdom : ∀ a : W, a.toNat % 8 = 0 → AreaC a → C.dom a = true) (hN : NodeRep C s.mem I nn fs.nodes)
    {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) {n : Nat} {e : NM.L2.NEnt} (hn : fs.nodes[n]? = some e) :
    wp (Nm.l_fr_for C (I.F f) (I.N n)) (fun x s' => SameF s.ffi s'.ffi ∧ ∃ f' fs' I' F',
      NM.L2.frFor f n fs = .ok (f', fs') ∧
        x = I'.F f' ∧ IdExt I I' fs ∧ I'.V = I.V ∧ Mach C s'.mem I' S F' cells nn fs' ty ∧ FrcOK C s'.mem I' fs' ∧
        ∀ a, ¬ AreaS a → ¬ AreaC a → s'.mem a = s.mem a) X s := by
  obtain ⟨hrow, ⟨fl, hfl, hfl'⟩, M, ⟨w, hw, hM⟩, hkeep⟩ := hN.row n e hn
  have hff : NM.L2.frFor f n fs =
      internF ⟨if e.lp then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord M.toNat) 0 fr.slots⟩ fs := by
    unfold NM.L2.frFor
    simp only [hn, hf]
    rw [NM.L2.trimGoI_congr hkeep]
  obtain ⟨wf, hwf, hfrow⟩ := h.row hf
  rw [hff]
  unfold Nm.l_fr_for
  show wp (Nm.s_fr_for C _ _).1 _ _ _
  dsimp only [Nm.s_fr_for]
  refine wp_ev (a := w) (by exact hw) (wp_retS (wp_seqM (fun vs s' => s = s' ∧ vs = [M, I.F f, I.N n]) ?_ ?_))
  · rcases hM with ⟨h1, rfl⟩ | ⟨h1, -, h2, -⟩
    · exact wp_ite (fun e => absurd e h1) fun _ => wp_pure ⟨rfl, rfl⟩
    · exact wp_ite (fun _ => wp_ev (a := M) (by exact h2) (wp_pure ⟨rfl, rfl⟩)) fun e => absurd h1 e
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_ev (a := fl) (by exact hfl) (wp_ev (a := (fkey I wf).fm) (by exact hfrow.fm) (wp_popS ?_))
  refine wp_seqI (fun vs s' => s = s' ∧ vs = [if e.lp then 1 else 0, I.F f <<< (3 : Nat), M, I.F f, I.N n]) ?_ ?_
  · refine wp_ite (fun e1 => ?_) fun _ => wp_pure ⟨rfl, by rw [hfl']; rfl⟩
    have e1 : M = (fkey I wf).fm := e1
    have hgo : (e.lp = true ∨ ld32 C s.mem (I.F f <<< (3 : Nat)) = some 0) →
        SameF s.ffi s.ffi ∧ ∃ f' fs' I' F', internF ⟨if e.lp then fr.inst else 0,
          trimGoI (NM.L2.Mask.ofWord M.toNat) 0 fr.slots⟩ fs = .ok (f', fs') ∧ I.F f = I'.F f' ∧ IdExt I I' fs ∧
          I'.V = I.V ∧ Mach C s.mem I' S F' cells nn fs' ty ∧ FrcOK C s.mem I' fs' ∧
          ∀ a, ¬ AreaS a → ¬ AreaC a → s.mem a = s.mem a := fun hi => by
      rw [h.same_frame hf (by rw [e1]; exact hfrow.fm) hi]
      exact ⟨SameF.refl _, f, fs, I, F, h.stored hf, rfl, IdExt.refl _ _, rfl, h, hc, fun _ _ _ => rfl⟩
    refine wp_ite (fun e2 => ?_) fun e2 => wp_pure (hgo (.inl ?_))
    · refine wp_ev (a := (fkey I wf).inst) (by exact hfrow.inst) (wp_ite (fun e3 => wp_pure (hgo (.inr ?_)))
        fun _ => wp_pure ⟨rfl, by rw [hfl']; rfl⟩)
      rw [← e3]; exact hfrow.inst
    · cases hl : e.lp with
      | true => rfl
      | false => rw [hl] at hfl'; exact absurd hfl' e2
  rintro vs s' ⟨rfl, rfl⟩
  exact wp_call ((fr_make_c0_wp (s := s.dec) hX h hfar hc hh hdom hf M e.lp).imp (fun x s' q => wp_pure q)
    fun _ _ _ x => wp_throw x)

end
end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.fr_make_c0_wp
#print axioms ConPanqueque.Lift.Stores.fr_for_wp
