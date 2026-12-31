import ConPanqueque.Lift.Trial.FrPush
import ConPanqueque.NM.L2.Beta

/-!
# Trial: `fr_open`

`FrGot`: what a frame constructor that may add far cells gives.  `fr_make_c1_wp`: the cached constructor with a new innermost slot.
**`fr_open_wp`**: `fr_open(body, env, v)` is `frMake env body [v]`.
-/

namespace NM.L2

/-- A slot the mask drops may be any. -/
theorem trimGoI_drop0 {m : Mask} (h : m.keep 0 = false) (v : Nat) (xs : List Nat) : trimGoI m 0 (v :: xs) = trimGoI m 0 (0 :: xs) := by
  rw [trimGoI, trimGoI, h]; rfl

end NM.L2

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ ne_of_toNat relName lo32_small pair pair_toNat pair_inj)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model
open NM.L2 (FRec FW FCell FRep FarOK farL internF trimGoI trimGoI_mem trimGoI_noTrail)

variable {σ : Type}

/-- **What a frame constructor gives**: the model's frame `g`, over far cells that may have grown. -/
def FrGot (C : Ctx) (s : St σ) (I : IdMap) (S : ValSt) (nn : Nat) (fs : NM.L2.State) (ty : Gh)
    (g : Except NM.L2.Err (Nat × NM.L2.State)) (x : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ ∃ f' fs' I' F' cells', g = .ok (f', fs') ∧ x = I'.F f' ∧ IdExt I I' fs ∧ I'.V = I.V ∧
    Mach C s'.mem I' S F' cells' nn fs' ty ∧ FrcOK C s'.mem I' fs' ∧ FarRep C s'.mem I' fs'.vals.size cells' ∧ FarTab C s'.mem I' cells' ∧
      ∀ a, ¬ AreaS a → ¬ AreaC a → ¬ FcOwn a → s'.mem a = s.mem a

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- **`fr_make_c` with a new innermost slot `z`**: a value (`k = 1`), or none (`k = 2`). -/
theorem fr_make_c1_wp {s : St σ} (hG : Region.Dom C) (hF : ∀ a : W, a.toNat % 8 = 0 → AreaFC a → C.dom a = true)
    (hX : ∀ w s, X (nm [69, 114, 114]) w s) (h : Mach C s.mem I S F cells nn fs ty)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hT : FarTab C s.mem I cells) (hc : FrcOK C s.mem I fs) (hh : DropOk s.ffi relName)
    (hdom : ∀ a : W, a.toNat % 8 = 0 → AreaC a → C.dom a = true)
    {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (m : W) (lp : Bool) {k z : Nat} (hzl : z < fs.vals.size)
    (hp : (k = 1 ∧ z ≠ 0) ∨ (k = 2 ∧ z = 0)) :
    wp (Nm.l_fr_make_c C (I.F f) m (if lp then 1 else 0) (nw k) (I.V z)) (FrGot C s I S nn fs ty
      (internF ⟨if lp then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord m.toNat) 0 (z :: fr.slots)⟩ fs)) X s := by
  have hk2 : k ≤ 2 := by omega
  have hreq : ∀ mw, reqF k z lp mw fr = ⟨if lp then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord mw.toNat) 0 (z :: fr.slots)⟩ := fun mw => by
    unfold reqF bindS
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  unfold Nm.l_fr_make_c
  show wp (Nm.s_fr_make_c C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_fr_make_c]
  generalize hH : (((I.F f <<< (32 : Nat) ||| I.V z) ^^^ (nw k ||| (if lp = true then (1 : W) else 0) <<< (2 : Nat)) <<< (29 : Nat)) *
    11400714819323198485 ^^^ m * 14029467366897019727) = H
  have ht : (nw k ||| (if lp = true then (1 : W) else 0) <<< (2 : Nat)) = tagC k lp := by
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases lp <;> decide
  have hk : (I.V z <<< (32 : Nat) ||| I.F f) = pair (I.V z) (I.F f) := rfl
  obtain ⟨j, hj, he⟩ : ∃ j, j < 2 ^ 12 ∧ 148178468864 + H >>> BitVec.toNat (64 - 12) <<< (5 : Nat) = FRC j := by
    have e52 : BitVec.toNat (64 - 12 : W) = 52 := rfl
    have hl := H.isLt
    refine ⟨(H >>> (52 : Nat)).toNat, ?_, ?_⟩
    · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    · apply BitVec.eq_of_toNat_eq
      have hj : (H >>> (52 : Nat)).toNat < 2 ^ 12 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
      have eb : (148178468864 : W).toNat = 148178468864 := rfl
      rw [e52, FRC_toNat hj, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, eb]; omega
  have hKl : tagC k lp = lo32 (tagC k lp) := by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases lp <;> decide
  obtain ⟨e0, e8, e16, e20⟩ := frc_words hj
  have eF := FRC_toNat hj
  have dj : ∀ a : W, a.toNat % 8 = 0 → (FRC j).toNat ≤ a.toNat → a.toNat < (FRC j).toNat + 32 → C.dom a = true :=
    fun a a1 a2 a3 => hdom a a1 ⟨by omega, by omega⟩
  have q16 := align8_toNat (FRC j + 16); have q20 := align8_toNat (FRC j + 20)
  have hsrc : (I.F f).toNat < 2 ^ 32 := by omega
  have hkne : pair (I.V z) (I.F f) ≠ 0 := fun e => by
    have := congrArg BitVec.toNat e
    rw [pair_toNat (h.V_lt' hzl) hsrc, show (0 : W).toNat = 0 from rfl] at this; omega
  simp only [ht, he]
  refine wp_ev (a := s.mem (FRC j)) (by rw [ld64, ite_eq_left (dj _ e0 (by omega) (by omega))]) (wp_retS ?_)
  refine wp_seqI (fun vs s' => s = s' ∧ vs = [FRC j, H, tagC k lp, I.F f, m, if lp then 1 else 0, nw k, I.V z]) ?_ ?_
  · refine wp_ite (fun e1 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    have e1 := e1.trans hk
    have hat := hc j hj _ (by rw [ld64, ite_eq_left (dj _ e0 (by omega) (by omega))]) (by rw [e1]; exact hkne)
    obtain ⟨g, gr, v, push, lp', mw, f', a1, a2, a3, a4, a5, a6, a7, a8⟩ := hat.ok
    refine wp_ev (a := mw) (by exact a5) (wp_ite (fun e2 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    refine wp_ev (a := tagC push lp') (by exact a6) (wp_ite (fun e3 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩)
    refine wp_ev (a := I.F f') (by exact a8) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ?_)
    have hgl := (Array.getElem?_eq_some_iff.mp a1).1; have hfl := (Array.getElem?_eq_some_iff.mp hf).1
    obtain ⟨k1, k2⟩ := pair_inj (h.V_lt' a2) (h.idr.F_lt g hgl) (h.V_lt' hzl) hsrc (a4.symm.trans e1)
    obtain rfl := h.V_inj' a2 hzl k1
    obtain rfl := h.idr.F_inj g f hgl hfl k2
    obtain ⟨rfl, rfl⟩ := tagC_inj a3 hk2 e3
    obtain rfl : gr = fr := Option.some.inj (a1.symm.trans hf)
    subst e2
    rw [hreq] at a7
    exact ⟨SameF.refl _, f', fs, I, F, cells, h.stored a7, rfl, IdExt.refl _ _, rfl, h, hc, hfar, hT, fun _ _ _ _ => rfl⟩
  rintro vs s' ⟨rfl, rfl⟩
  have key := fr_make_slow1_wp (s := s.dec) hG hF hX h hfar hT hh hf m (if lp then 1 else 0) (nw k) (I.V z) hzl (by
    rcases hp with ⟨rfl, q⟩ | ⟨rfl, q⟩
    · exact .inl ⟨rfl, rfl, q⟩
    · exact .inr ⟨rfl, q⟩)
  refine wp_call (key.imp ?_ fun _ _ _ x => wp_throw x)
  rintro x ⟨m1, c1, f1⟩ ⟨u1, f', fs', I', F', cells', u2, rfl, u4, u5, u6, u8, u9, u7⟩
  have hiff : (if (if lp = true then (1 : W) else 0) ≠ 0 then fr.inst else 0) = if lp = true then fr.inst else 0 := by
    cases lp <;> rfl
  rw [hiff] at u2
  have u6 : Mach C m1 I' S F' cells' nn fs' ty := u6
  have u7 : ∀ a, ¬ AreaS a → ¬ FcOwn a → m1 a = s.mem a := u7
  have hCF : ∀ a, FcOwn a → ¬ AreaC a := fun a ha q => by
    rcases ha with ha | ha
    · unfold AreaC at q; unfold AreaFC at ha; omega
    · exact fcTab_out ha (.inr (.inl q))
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
  obtain ⟨m2, g1, v2, w2, k2⟩ := st64_frame (C := C) (m := m1) (a := FRC j) (I.V z <<< (32 : Nat) ||| I.F f) (dj _ e0 (by omega) (by omega))
  obtain ⟨m3, g2, v3, w3, k3⟩ := st64_frame (C := C) (m := m2) (a := FRC j + 8) m (dj _ (by omega) (by omega) (by omega))
  obtain ⟨m4, g3, v4, w4, k4⟩ := st32_frame (C := C) (m := m3) (a := FRC j + 16) (tagC k lp) (by omega) (dj _ (by omega) (by omega) (by omega))
  obtain ⟨m5, g4, v5, w5, k5⟩ := st32_frame (C := C) (m := m4) (a := FRC j + 20) (I'.F f') (by omega) (dj _ (by omega) (by omega) (by omega))
  have hout : ∀ a : W, (a.toNat < (FRC j).toNat ∨ (FRC j).toNat + 32 ≤ a.toNat) → m5 a = m1 a := fun a ha =>
    (k5 a (ne_of_toNat (by omega))).trans ((k4 a (ne_of_toNat (by omega))).trans
      ((k3 a (ne_of_toNat (by omega))).trans (k2 a (ne_of_toNat (by omega)))))
  have hC5 : ∀ a, ¬ AreaC a → m5 a = m1 a := fun a hb => hout a (Decidable.byContradiction fun hn => hb ⟨by omega, by omega⟩)
  refine wp_upd (m := m2) g1 (wp_upd (m := m3) g2 (wp_upd (m := m4) g3 (wp_upd (m := m5) g4 (wp_pure
    ⟨u1, f', fs', I', F', cells', u2, rfl, u4, u5, ?_, ?_,
      u8.frame (fun _ _ => rfl) (Nat.le_refl _) fun a ha => hC5 a (hCF a (.inl ha)), u9.frame hG u8 (fun _ _ => rfl) fun a ha => hC5 a (hCF a (.inr ha)), fun a ha hb hq => ?_⟩))))
  · -- the stores do not read the cache
    have hsame : ∀ a, AreaS a ∨ AreaFC a → m5 a = m1 a := fun a ha => hout a (Decidable.byContradiction fun hn =>
      ha.elim (hCS a ⟨by omega, by omega⟩) fun q => by unfold AreaFC at q; omega)
    exact u6.own_same hsame
  · show FrcOK C m5 I' fs'
    intro i hi key' hk' h0'
    by_cases hij : i = j
    · subst hij
      have hk1 : m5 (FRC i) = pair (I.V z) (I.F f) := by
        rw [k5 _ (ne_of_toNat (by omega)), k4 _ (ne_of_toNat (by omega)), k3 _ (ne_of_toNat (by omega)), v2, hk]
      rw [ld64, ite_eq_left (dj _ e0 (by omega) (by omega)), hk1] at hk'
      obtain rfl := Option.some.inj hk'
      refine ⟨f, fr, z, k, lp, m, f', hgr.frames _ _ hf, Nat.lt_of_lt_of_le hzl hgr.vals, hk2, ?_, ?_, ?_, by rw [hreq]; exact hf', ?_⟩
      · rw [u4.V z hzl, u4.F f (Array.getElem?_eq_some_iff.mp hf).1]
      · rw [ld64, ite_eq_left (dj _ (by omega) (by omega) (by omega)), k5 _ (ne_of_toNat (by omega)),
          k4 _ (ne_of_toNat (by omega)), v3]
      · rw [w5 _ (by omega) (ne_of_toNat (by omega)), v4, ← hKl]
      · rw [v5, lo32_small hx32]
    · have eF' := FRC_toNat hi
      obtain ⟨d0, d8, d16, d20⟩ := frc_words hi
      have p1 := align8_toNat (FRC i + 16); have p2 := align8_toNat (FRC i + 20)
      have hc1 : FrcOK C m1 I' fs' := hc.frame u4 hgr fun a ha => u7 a (hCS a ha) fun q => hCF a q ha
      rw [ld64, hout _ (by omega)] at hk'
      exact (hc1 i hi key' hk' h0').mono (IdExt.refl _ _) ⟨fun _ _ h => h, Nat.le_refl _⟩
        (by rw [ld64, ld64, hout _ (by omega)]) (ld32_congr (by omega) (hout _ (by omega)))
        (ld32_congr (by omega) (hout _ (by omega)))
  · exact (hC5 a hb).trans (u7 a ha hq)

theorem bit0 {x : W} : (x &&& 1 = 0) ↔ (NM.L2.Mask.ofWord x.toNat).keep 0 = false := by
  have e1 : (1 : W).toNat = 1 := rfl
  have key : (x &&& 1).toNat = x.toNat % 2 := by rw [BitVec.toNat_and, e1, Nat.and_one_is_mod]
  have k2 : (NM.L2.Mask.ofWord x.toNat).keep 0 = decide (x.toNat % 2 = 1) := by
    show (if 0 < 63 then (x.toNat % 2 ^ 63).testBit 0 else _) = _
    rw [ite_eq_left (by decide), Nat.testBit_zero]
    congr 1; apply propext; omega
  rw [k2]
  constructor
  · intro e; rw [e] at key
    have z : (0 : W).toNat = 0 := rfl
    exact decide_eq_false (by omega)
  · intro e
    have := of_decide_eq_false e
    exact BitVec.eq_of_toNat_eq (by rw [key, show (0 : W).toNat = 0 from rfl]; omega)

/-- **`fr_open`** is `frMake` with one binding. -/
theorem fr_open_wp {s : St σ} (hG : Region.Dom C) (hF : ∀ a : W, a.toNat % 8 = 0 → AreaFC a → C.dom a = true)
    (hX : ∀ w s, X (nm [69, 114, 114]) w s) (h : Mach C s.mem I S F cells nn fs ty)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hT : FarTab C s.mem I cells) (hc : FrcOK C s.mem I fs) (hh : DropOk s.ffi relName)
    (hdom : ∀ a : W, a.toNat % 8 = 0 → AreaC a → C.dom a = true) (hN : NodeRep C s.mem I nn fs.nodes)
    {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) {n : Nat} {e : NM.L2.NEnt} (hn : fs.nodes[n]? = some e)
    {v : Nat} (hv : v < fs.vals.size) (hv0 : v ≠ 0) :
    wp (Nm.l_fr_open C (I.N n) (I.F f) (I.V v)) (FrGot C s I S nn fs ty (NM.L2.frMake f n [v] fs)) X s := by
  obtain ⟨hrow, ⟨fl, hfl, hfl'⟩, M, ⟨w, hw, hM⟩, hkeep⟩ := hN.row n e hn
  have hff : NM.L2.frMake f n [v] fs =
      internF ⟨if e.lp then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord M.toNat) 0 (v :: fr.slots)⟩ fs := by
    unfold NM.L2.frMake
    simp only [hn, hf]
    rw [NM.L2.trimGoI_congr hkeep]; rfl
  rw [hff]
  unfold Nm.l_fr_open
  show wp (Nm.s_fr_open C _ _ _).1 _ _ _
  dsimp only [Nm.s_fr_open]
  refine wp_ev (a := w) (by exact hw) (wp_retS (wp_seqM (fun vs s' => s = s' ∧ vs = [M, I.N n, I.F f, I.V v]) ?_ ?_))
  · rcases hM with ⟨h1, rfl⟩ | ⟨h1, -, h2, -⟩
    · exact wp_ite (fun e => absurd e h1) fun _ => wp_pure ⟨rfl, rfl⟩
    · exact wp_ite (fun _ => wp_ev (a := M) (by exact h2) (wp_pure ⟨rfl, rfl⟩)) fun e => absurd h1 e
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_ite (fun c => ?_) fun _ => ?_
  · refine wp_ev (a := fl) (by exact hfl) ?_
    rw [hfl', NM.L2.trimGoI_drop0 ((bit0 (x := M)).mp c)]
    have key := fr_make_c1_wp (s := s.dec) hG hF hX h hfar hT hc hh hdom hf M e.lp (k := 2) (z := 0) h.st.vpos (.inr ⟨rfl, rfl⟩)
    rw [h.v0] at key
    exact wp_call (key.imp (fun x s' q => wp_pure q) fun _ _ _ x => wp_throw x)
  · refine wp_ev (a := fl) (by exact hfl) ?_
    rw [hfl']
    exact wp_call ((fr_make_c1_wp (s := s.dec) hG hF hX h hfar hT hc hh hdom hf M e.lp (k := 1) hv (.inl ⟨rfl, hv0⟩)).imp
      (fun x s' q => wp_pure q) fun _ _ _ x => wp_throw x)

end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.fr_open_wp
