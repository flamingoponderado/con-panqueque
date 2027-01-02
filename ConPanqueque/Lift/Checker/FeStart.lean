import ConPanqueque.Lift.Checker.FeInit

/-!
# `fe_init`: the front end's start (`fe_init_wp`)
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Txt
open ConLeche

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- The cells that `fe_init` writes first. -/
def feCs : List (W × W) := [(68719476744, 2147483648 + 16), (68719476784, 1), (68719483144, 1), (68719483152, 1), (68719483208, 1), (68719483232, 1), (68719483408, 127775277056), (68719483416, 118111600640), (68719483616, 69793218560), (114890375168, 1)]

/-- What `fe_init` writes. -/
def FeW (q : W) : Prop := WnW q ∨ WtW q ∨ (∃ x ∈ feCs, q = x.1) ∨ (68719482112 ≤ q.toNat ∧ q.toNat < 68719482176) ∨ (68719482880 ≤ q.toNat ∧ q.toNat < 68719483136) ∨ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) ∨
  q.toNat = 68719476816 ∨ q.toNat = 68719476824 ∨ q.toNat = 68719476832 ∨ q.toNat = 68719483480 ∨ q.toNat = 68719478024 ∨ q.toNat = 68719478144 ∨ q.toNat = 68719478824

/-- **The front end at its start.** -/
structure FeI (C : Ctx) (m0 : W → W) (φ : HolFfiState σ) (s : St σ) : Prop where
  tab : ∃ A e, NmT C s.mem 86 Kw A e
  w0 : s.mem 68719483488 = 0
  cell : ∀ i r, WL[i]? = some r → s.mem r.cell = nw (i + 1)
  wat : ∀ i, 1 ≤ i → i < 86 → s.mem (nmr i + 8) >>> (48 : Nat) = nw i
  nd : s.mem 68719476744 = 2147483664
  nnm : s.mem 68719483144 = 1
  nlv : s.mem 68719483152 = 1
  nps : s.mem 68719483208 = 1
  nbl : s.mem 68719483232 = 1
  psi : s.mem 68719483408 = 127775277056
  inb : s.mem 68719483616 = 69793218560
  nmx : s.mem 114890375168 = 1
  c1 : m0 68719476816 = 0 → s.mem 68719476816 = 1
  c2 : m0 68719476824 = 0 → s.mem 68719476824 = 1
  l1 : (m0 68719476736).toNat < 17112756224
  l2 : (m0 68719478784).toNat < 50327552
  fin : s.mem 68719483480 = 69793218560 + m0 68719476736
  hn : ∃ hn, 2 ^ 20 ≤ hn ∧ hn ≤ 2 ^ 28 ∧ s.mem 68719478024 = nw hn ∧ s.mem 68719478144 = nw (2 ^ 31 + 16 * Nd.limF hn)
  tabs : ∀ t ∈ [nXFT, nRWT, nBLOB, nPSET], Fresh' C s.mem t
  virgin : Virgin s.mem 181732900864
  cls : ClsT C s.mem
  same : ∀ q, ¬ FeW q → s.mem q = m0 q
  ffi : SameF φ s.ffi

/-- The size of the table of the nodes and its limit. -/
theorem hn_wp {h : W} {vs : List W} {s : St σ} (hA : DomAll C) {k : List W → PM σ SR} {Q : SR → St σ → Prop}
    (hK : ∀ hn, 2 ^ 20 ≤ hn → hn ≤ 2 ^ 28 → wp (k vs) Q X (⟨upd1 (upd1 s.mem 68719478024 (nw hn)) 68719478144 (nw (2 ^ 31 + 16 * Nd.limF hn)), s.clock, s.ffi⟩ : St σ)) :
    wp ((PM.popS List.tail
      ((if h < 1048576 then PM.pure (SR.norm (1048576 :: vs)) else PM.pure (SR.norm (h :: vs))).seqS fun x =>
        (if 268435456 < x.getD 0 0 then PM.pure (SR.norm (x.set 0 268435456)) else PM.pure (SR.norm x)).seqS fun x =>
          PM.upd (fun x_1 => st64 C x_1 68719478024 (x.getD 0 0))
            (PM.popS List.tail
              ((if 4026531840 < 2147483648 + (x.getD 0 0 - x.getD 0 0 >>> (3 : Nat)) <<< (4 : Nat) then PM.pure (SR.norm (4026531840 :: x))
                else PM.pure (SR.norm ((2147483648 + (x.getD 0 0 - x.getD 0 0 >>> (3 : Nat)) <<< (4 : Nat)) :: x))).seqS fun x =>
                (if x.getD 1 0 = 268435456 then PM.pure (SR.norm (x.set 0 4026531840)) else PM.pure (SR.norm x)).seqS fun x =>
                  PM.upd (fun x_1 => st64 C x_1 68719478144 (x.getD 0 0)) (PM.pure (SR.norm x)))))).seqS k) Q X s := by
  refine wp_seqS (wp_popS (wp_seqI (fun ws s' => ∃ a, 2 ^ 20 ≤ a ∧ a < 2 ^ 64 ∧ ws = nw a :: vs ∧ s' = s) ?_ ?_))
  · refine wp_ite (fun g => wp_pure ⟨2 ^ 20, by decide, by decide, rfl, rfl⟩) fun g => wp_pure ⟨h.toNat, ?_, h.isLt, ?_, rfl⟩
    · have g : ¬ h.toNat < (1048576 : W).toNat := g
      rw [show (1048576 : W).toNat = 2 ^ 20 from rfl] at g; omega
    · rw [show nw h.toNat = h from BitVec.eq_of_toNat_eq (nw64 h.isLt)]
  rintro _ s1 ⟨a, a1, a2, rfl, rfl⟩
  refine wp_seqI (fun ws s' => ∃ a, 2 ^ 20 ≤ a ∧ a ≤ 2 ^ 28 ∧ ws = nw a :: vs ∧ s' = s1) ?_ ?_
  · refine wp_ite (fun g => wp_pure ⟨2 ^ 28, by decide, by decide, rfl, rfl⟩) fun g => wp_pure ⟨a, a1, ?_, rfl, rfl⟩
    have g : ¬ (268435456 : W).toNat < (nw a).toNat := g
    rw [nw64 a2, show (268435456 : W).toNat = 2 ^ 28 from rfl] at g; omega
  rintro _ s2 ⟨a, a1, a2, rfl, rfl⟩
  have ea := nw64 (k := a) (by omega)
  have e3 : (nw a >>> (3 : Nat)).toNat = a / 8 := by rw [BitVec.toNat_ushiftRight, ea, Nat.shiftRight_eq_div_pow]
  have es : (2147483648 + (nw a - nw a >>> (3 : Nat)) <<< (4 : Nat) : W).toNat = 2 ^ 31 + 16 * (a - a / 8) := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, e3, ea, show (2147483648 : W).toNat = 2 ^ 31 from rfl]; omega
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_popS (wp_seqI (fun ws s' => ws = [nw (2 ^ 31 + 16 * min (a - a / 8) 117440512), nw a] ++ vs ∧ s' = ⟨upd1 s2.mem 68719478024 (nw a), s2.clock, s2.ffi⟩) ?_ ?_))
  · refine wp_ite (fun g => ?_) fun g => ?_
    · have g : (4026531840 : W).toNat < (2147483648 + (nw a - nw a >>> (3 : Nat)) <<< (4 : Nat) : W).toNat := g
      rw [es, show (4026531840 : W).toNat = 4026531840 from rfl] at g
      refine wp_pure ⟨?_, rfl⟩
      rw [Nat.min_eq_right (by omega)]; rfl
    · have g : ¬ (4026531840 : W).toNat < (2147483648 + (nw a - nw a >>> (3 : Nat)) <<< (4 : Nat) : W).toNat := g
      rw [es, show (4026531840 : W).toNat = 4026531840 from rfl] at g
      refine wp_pure ⟨?_, rfl⟩
      rw [Nat.min_eq_left (by omega)]
      show (2147483648 + (nw a - nw a >>> (3 : Nat)) <<< (4 : Nat) : W) :: nw a :: vs = _ :: nw a :: vs
      rw [show (2147483648 + (nw a - nw a >>> (3 : Nat)) <<< (4 : Nat) : W) = nw (2 ^ 31 + 16 * (a - a / 8)) from BitVec.eq_of_toNat_eq (by rw [es, nw64 (by omega)])]
  rintro _ _ ⟨rfl, rfl⟩
  have key : ∀ L : W, L = nw (2 ^ 31 + 16 * Nd.limF a) → wp (PM.upd (fun x_1 => st64 C x_1 68719478144 L) (PM.pure (SR.norm (L :: nw a :: vs)))) (popQ List.tail (popQ List.tail (seqQ k Q X))) X (⟨upd1 s2.mem 68719478024 (nw a), s2.clock, s2.ffi⟩ : St σ) := fun L hL => by
    subst hL
    exact wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure (hK a a1 a2))
  refine wp_seqS (wp_ite (fun g => ?_) fun g => ?_)
  · have g : a = 2 ^ 28 := nw_inj' (by omega) (by decide) (show nw a = nw (2 ^ 28) from g)
    refine wp_pure (key _ ?_)
    unfold Nd.limF; rw [ite_eq_left g]; rfl
  · have g : a ≠ 2 ^ 28 := fun c => g (by rw [c]; rfl)
    refine wp_pure (key _ ?_)
    unfold Nd.limF; rw [ite_eq_right g]; rfl

theorem WnW.num {q : W} (h : WnW q) : q.toNat = 68719476784 ∨ q.toNat = 68719483416 ∨ (68719482880 ≤ q.toNat ∧ q.toNat < 68719482944) ∨ (172603998208 ≤ q.toNat ∧ q.toNat < 176898965504) ∨ (115964116992 ≤ q.toNat ∧ q.toNat < 119185342464) ∨
    (68719477248 ≤ q.toNat ∧ q.toNat < 68719477544) ∨ (68719477992 ≤ q.toNat ∧ q.toNat < 68719478024) ∨ (68719483624 ≤ q.toNat ∧ q.toNat < 68719483656) ∨ (300647710720 ≤ q.toNat ∧ q.toNat < 300647711040) ∨ (300647776256 ≤ q.toNat ∧ q.toNat < 300647776600) := by
  unfold WnW NmOwn CellW at h
  rcases h with (h | h | h | h) | h | h
  · omega
  · omega
  · have := ownN h; omega
  all_goals omega

theorem feTabs_desc : ∀ t ∈ feTabs, t.Good ∧ ((68719482112 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719482176) ∨ (68719482880 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719483136)) ∧
    172603998208 ≤ t.p.toNat ∧ t.p.toNat + 2 * 2 ^ (t.cap + t.sh) ≤ 181732900864 := by decide

theorem feTabs_rest : ∀ t ∈ [nXFT, nRWT, nBLOB, nPSET], t ∈ feTabs ∧ ((68719482112 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719482176) ∨ (68719482944 ≤ t.d.toNat ∧ t.d.toNat + 64 ≤ 68719483136)) ∧ 176898965504 ≤ t.p.toNat := by decide

set_option maxHeartbeats 4000000 in
/-- **`fe_init`**, from a memory without tables from 172603998208 on. -/
theorem fe_init_wp (hA : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} (hf : DropOk s.ffi relName) (hv : Virgin s.mem 172603998208) (h0 : s.mem 68719483488 = 0) (hz : ∀ q : W, q.toNat % 8 = 0 → 136366260224 ≤ q.toNat → q.toNat < 136366260480 → s.mem q = 0)
    {Q : W → St σ → Prop} (hK : ∀ s', FeI C s.mem s.ffi s' → Q 0 s') : wp (Nm.l_fe_init C) Q X s := by
  have D : ∀ a : W, a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → C.dom a = true := fun a a1 a2 a3 => (DomAll.reg hA).glob a a1 a2 (by omega)
  dsimp only [Nm.l_fe_init, Nm.s_fe_init]
  iterate 9 refine wp_st64 (D _ (by decide) (by decide) (by decide)) ?_
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  show wp _ _ _ (⟨mset s.mem feCs, s.clock, s.ffi⟩ : St σ)
  have hm1 : ∀ q : W, (∀ x ∈ feCs, q ≠ x.1) → mset s.mem feCs q = s.mem q := fun q h => mset_out h
  have g1 : ∀ x ∈ feCs, mset s.mem feCs x.1 = x.2 := by
    intro x hx
    simp only [feCs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact mset_get (by decide)
  generalize mset s.mem feCs = m1 at hm1 g1 ⊢
  -- the two counters that may have been set before
  have cnt : ∀ (a : W) (m : W → W), a.toNat % 8 = 0 → 68719476736 ≤ a.toNat → a.toNat < 68719484928 → ∀ (c : Nat) (k : List W → PM σ SR) (Q : SR → St σ → Prop),
      (∀ m', (m a = 0 → m' a = 1) → (∀ q, q ≠ a → m' q = m q) → wp (k []) Q X (⟨m', c, s.ffi⟩ : St σ)) →
      wp (PM.ev (fun s => ld64 C s.mem a) fun v => (if v = 0 then PM.upd (fun x => st64 C x a 1) (PM.pure (SR.norm [])) else PM.pure (SR.norm [])).seqS k) Q X (⟨m, c, s.ffi⟩ : St σ) := fun a m a1 a2 a3 c k Q h => by
    refine wp_ev (a := m a) (by show ld64 C m a = _; rw [ld64, ite_eq_left (D _ a1 a2 a3)]) (wp_seqS (wp_ite (fun g => ?_) fun g => ?_))
    · exact wp_st64 (D _ a1 a2 a3) (wp_pure (h _ (fun _ => upd1_self _ _ _) fun q hq => upd1_ne _ _ hq))
    · exact wp_pure (h m (fun z => absurd z g) fun _ _ => rfl)
  refine wp_ev (a := m1 68719476816) (by show ld64 C m1 68719476816 = _; rw [ld64, ite_eq_left (D _ (by decide) (by decide) (by decide))]) (wp_retS ?_)
  refine wp_seqI (fun vs s' => vs = [] ∧ (∃ c, s' = ⟨s'.mem, c, s.ffi⟩) ∧ (m1 68719476816 = 0 → s'.mem 68719476816 = 1) ∧ ∀ q, q ≠ 68719476816 → s'.mem q = m1 q) ?_ ?_
  · refine wp_ite (fun g => ?_) fun g => ?_
    · exact wp_st64 (D _ (by decide) (by decide) (by decide)) (wp_pure ⟨rfl, ⟨_, rfl⟩, fun _ => by show upd1 m1 68719476816 1 68719476816 = 1; exact upd1_self _ _ _, fun q hq => upd1_ne _ _ hq⟩)
    · exact wp_pure ⟨rfl, ⟨_, rfl⟩, fun z => absurd z g, fun _ _ => rfl⟩
  rintro _ ⟨m2, k2, f2⟩ ⟨rfl, ⟨c2, e2⟩, g2, hm2⟩
  dsimp only at e2 g2 hm2
  obtain ⟨-, rfl, rfl⟩ := St.mk.inj e2
  refine cnt 68719476824 m2 (by decide) (by decide) (by decide) _ _ _ fun m3 g3 hm3 => ?_
  have in3 : m3 68719476736 = s.mem 68719476736 := (hm3 _ (by decide)).trans ((hm2 _ (by decide)).trans (hm1 _ (by decide)))
  have ax3 : m3 68719478784 = s.mem 68719478784 := (hm3 _ (by decide)).trans ((hm2 _ (by decide)).trans (hm1 _ (by decide)))
  have rd : ld64 C m3 68719476736 = some (s.mem 68719476736) := by rw [ld64, ite_eq_left (D _ (by decide) (by decide) (by decide)), in3]
  refine wp_ev (a := s.mem 68719476736) rd ?_
  refine wp_ite (fun _ => wp_throw (hX _)) fun l1 => ?_
  have l1 : (s.mem 68719476736).toNat < 17112756224 := Nat.lt_of_not_le l1
  refine wp_ev (a := s.mem 68719478784) (by show ld64 C m3 68719478784 = _; rw [ld64, ite_eq_left (D _ (by decide) (by decide) (by decide)), ax3]) ?_
  refine wp_ite (fun _ => wp_throw (hX _)) fun l2 => ?_
  have l2 : (s.mem 68719478784).toNat < 50327552 := Nat.lt_of_not_le l2
  refine wp_ev (a := s.mem 68719476736) rd ?_
  refine wp_st64 (D _ (by decide) (by decide) (by decide)) ?_
  refine wp_ev (a := s.mem 68719476736) (by show ld64 C (upd1 m3 _ _) 68719476736 = _; rw [ld64, ite_eq_left (D _ (by decide) (by decide) (by decide)), upd1_ne _ _ (by decide), in3]) ?_
  refine hn_wp hA fun hn n1 n2 => ?_
  -- the memory before the tables
  obtain ⟨m5, hm5⟩ : ∃ m5, m5 = upd1 (upd1 (upd1 m3 68719483480 (69793218560 + s.mem 68719476736)) 68719478024 (nw hn)) 68719478144 (nw (2 ^ 31 + 16 * Nd.limF hn)) := ⟨_, rfl⟩
  show wp _ _ _ (⟨upd1 (upd1 (upd1 m3 68719483480 (69793218560 + s.mem 68719476736)) 68719478024 (nw hn)) 68719478144 (nw (2 ^ 31 + 16 * Nd.limF hn)), k2, s.ffi⟩ : St σ)
  rw [← hm5]
  have v1 : m5 68719478144 = nw (2 ^ 31 + 16 * Nd.limF hn) := by rw [hm5]; exact upd1_self _ _ _
  have v2 : m5 68719478024 = nw hn := by rw [hm5]; exact (upd1_ne _ _ (by decide)).trans (upd1_self _ _ _)
  have v3 : m5 68719483480 = 69793218560 + s.mem 68719476736 := by rw [hm5]; exact (upd1_ne _ _ (by decide)).trans ((upd1_ne _ _ (by decide)).trans (upd1_self _ _ _))
  have o5 : ∀ q : W, q ≠ 68719483480 → q ≠ 68719478024 → q ≠ 68719478144 → m5 q = m3 q := fun q q1 q2 q3 => by rw [hm5]; exact (upd1_ne _ _ q3).trans ((upd1_ne _ _ q2).trans (upd1_ne _ _ q1))
  clear hm5
  have o1 : ∀ q : W, q ≠ 68719483480 → q ≠ 68719478024 → q ≠ 68719478144 → q ≠ 68719476816 → q ≠ 68719476824 → m5 q = m1 q := fun q q1 q2 q3 q4 q5 => (o5 q q1 q2 q3).trans ((hm3 q q5).trans (hm2 q q4))
  have o0 : ∀ q : W, q ≠ 68719483480 → q ≠ 68719478024 → q ≠ 68719478144 → q ≠ 68719476816 → q ≠ 68719476824 → (∀ x ∈ feCs, q ≠ x.1) → m5 q = s.mem q := fun q q1 q2 q3 q4 q5 q6 => (o1 q q1 q2 q3 q4 q5).trans (hm1 q q6)
  have big : ∀ q : W, 68719483904 ≤ q.toNat → q.toNat ≠ 114890375168 → m5 q = s.mem q := fun q hq hq' => by
    have ne : ∀ {c : W}, c.toNat < 68719483904 → q ≠ c := fun hc => ne_of_toNat (by omega)
    refine o0 q (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) fun x hx c => ?_
    have : x.1.toNat < 68719483904 ∨ x.1.toNat = 114890375168 := by clear c; revert x; decide
    rw [← c] at this; omega
  have w816 : m5 68719476816 = m2 68719476816 := (o5 _ (by decide) (by decide) (by decide)).trans (hm3 _ (by decide))
  have w824 : m5 68719476824 = m3 68719476824 := o5 _ (by decide) (by decide) (by decide)
  have z816 : s.mem 68719476816 = 0 → m5 68719476816 = 1 := fun z => w816.trans (g2 ((hm1 _ (by decide)).trans z))
  have z824 : s.mem 68719476824 = 0 → m5 68719476824 = 1 := fun z => w824.trans (g3 ((hm2 _ (by decide)).trans ((hm1 _ (by decide)).trans z)))
  have cs : ∀ x ∈ feCs, m5 x.1 = x.2 := fun x hx => (o1 x.1 (by revert x; decide) (by revert x; decide) (by revert x; decide) (by revert x; decide) (by revert x; decide)).trans (g1 x hx)
  have hv5 : Virgin m5 172603998208 := ⟨by
      have e : tabP m5 = tabP s.mem := by unfold tabP; rw [o0 TABP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact e.trans hv.ptr, fun a a1 a2 a3 => (big a (by rw [show (172603998208 : W).toNat = 172603998208 from rfl] at a2; omega) (by rw [show (172603998208 : W).toNat = 172603998208 from rfl] at a2; omega)).trans (hv.zero a a1 a2 a3)⟩
  have fw : m5 68719483488 = 0 := (o0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0
  clear g1 g2 g3 hm2 hm3 o1 o5 in3 ax3 rd cnt e2
  -- the tables
  have h0' : Made C m5 s.ffi nNAM.p [] ⟨m5, k2, s.ffi⟩ := ⟨SameF.refl _, hv5, (fun _ h => nomatch h), (fun _ _ _ => rfl), fun _ h => nomatch h⟩
  have hC := DomAll.reg hA
  refine h0'.new hC nNAM 11 nPSET.p (by decide) fun s1 h1 => ?_
  refine h1.new hC nPSET 10 nBLOB.p (by decide) fun s2 h2 => ?_
  refine h2.new hC nBLOB 10 nRWT.p (by decide) fun s3 h3 => ?_
  refine h3.new hC nRWT 6 nXFT.p (by decide) fun s4 h4 => ?_
  refine h4.new hC nXFT 8 181732900864 (by decide) fun s6 h6 => ?_
  clear h0' h1 h2 h3 h4
  have h6 : Made C m5 s.ffi 181732900864 feTabs s6 := h6
  have o6 : ∀ a : W, a.toNat ≠ 68719476832 → ¬ (68719482112 ≤ a.toNat ∧ a.toNat < 68719482176) → ¬ (68719482880 ≤ a.toNat ∧ a.toNat < 68719483136) → s6.mem a = m5 a :=
    fun a a1 a2 a3 => h6.out a (ne_of_toNat a1) fun t ht q => by obtain ⟨-, g, -⟩ := feTabs_desc t ht; omega
  have c8 : (136366260224 : W).toNat = 136366260224 := rfl
  refine cls_wp0 hA (fun q q0 q1 q2 => ?_) fun s7 f7 h7 o7 => ?_
  · rw [o6 q (by omega) (by omega) (by omega), big q (by omega) (by omega)]; exact hz q q0 q1 q2
  have fw7 : s7.mem 68719483488 = 0 := ((o7 _ (by decide)).trans (o6 _ (by decide) (by decide) (by decide))).trans fw
  refine T64.seq_call (fe_winit_wp hA (s := s7.dec) fw7 fun s8 h8 => ?_)
  have f8 : SameF s.ffi s8.ffi := by rw [h8.ffi, show s7.dec.ffi = s6.ffi from f7]; exact h6.same
  have m8 : ∀ q : W, ¬ WtW q → ¬ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) → s8.mem q = s6.mem q := fun q q1 q2 => (h8.same q q1).trans (o7 q q2)
  have t8 : ∀ t ∈ feTabs, Fresh' C s8.mem t := fun t ht => by
    obtain ⟨g, d1, p1, p2⟩ := feTabs_desc t ht
    exact (h6.fresh t ht).frame hC g fun a ha => m8 a (by unfold WtW; omega) (by omega)
  have z8 : NmT C s8.mem 1 Kw (fun _ => 0) 118111600640 := by
    refine NmT.zero (t8 nNAM (by decide)) ?_ ?_
    · exact (m8 _ (by unfold WtW; decide) (by decide)).trans ((o6 _ (by decide) (by decide) (by decide)).trans (cs (68719476784, 1) (by decide)))
    · exact (m8 _ (by unfold WtW; decide) (by decide)).trans ((o6 _ (by decide) (by decide) (by decide)).trans (cs (68719483416, 118111600640) (by decide)))
  refine T64.seq_call (fe_wintern_wp hA hX (s := s8.dec) (hf.same f8) h8.wt h8.cnt z8 fun s9 h9 => ?_)
  -- the end
  have m9 : ∀ q : W, ¬ WnW q → q.toNat ≠ 68719478824 → ¬ WtW q → ¬ (136366260224 ≤ q.toNat ∧ q.toNat < 136366260480) → s9.mem q = s6.mem q := fun q q1 q2 q3 q4 =>
    (h9.same q q1 q2 fun c => q3 (.inl c)).trans (m8 q q3 q4)
  have r9 : ∀ q : W, q.toNat < 68719483904 → ¬ (68719477248 ≤ q.toNat ∧ q.toNat < 68719477544) → ¬ (68719477992 ≤ q.toNat ∧ q.toNat < 68719478024) → ¬ (68719483624 ≤ q.toNat ∧ q.toNat < 68719483656) →
      ¬ (68719482112 ≤ q.toNat ∧ q.toNat < 68719482176) → ¬ (68719482880 ≤ q.toNat ∧ q.toNat < 68719483136) → q.toNat ≠ 68719476784 → q.toNat ≠ 68719483416 → q.toNat ≠ 68719478824 → q.toNat ≠ 68719483488 → q.toNat ≠ 68719476832 → s9.mem q = m5 q :=
    fun q q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 => (m9 q (fun c => by have := c.num; omega) q8 (by unfold WtW; omega) (by omega)).trans (o6 q q10 q4 q5)
  refine wp_pure (hK _ ⟨h9.tab, h9.w0, h9.cell, h9.wat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z => ?_, fun z => ?_, l1, l2, ?_, ⟨hn, n1, n2, ?_, ?_⟩, fun t ht => ?_, ?_, fun b hb => ?_, fun q hq => ?_, f8.trans h9.ffi⟩)
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (cs (68719476744, 2147483648 + 16) (by decide))
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (cs (68719483144, 1) (by decide))
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (cs (68719483152, 1) (by decide))
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (cs (68719483208, 1) (by decide))
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (cs (68719483232, 1) (by decide))
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (cs (68719483408, 127775277056) (by decide))
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (cs (68719483616, 69793218560) (by decide))
  · exact ((m9 _ (fun c => absurd c.num (by decide)) (by decide) (by unfold WtW; decide) (by decide)).trans (o6 _ (by decide) (by decide) (by decide))).trans (cs (114890375168, 1) (by decide))
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (z816 z)
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (z824 z)
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans v3
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans v2
  · exact (r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans v1
  · obtain ⟨ht', d1, p1⟩ := feTabs_rest t ht
    obtain ⟨g, -, -, p2⟩ := feTabs_desc t ht'
    exact (h6.fresh t ht').frame hC g fun a ha => m9 a (fun c => by have := c.num; omega) (by omega) (by unfold WtW; omega) (by omega)
  · have p0 : (181732900864 : W).toNat = 181732900864 := rfl
    refine ⟨?_, fun a a1 a2 a3 => (m9 a (fun c => by have := c.num; omega) (by omega) (by unfold WtW; omega) (by omega)).trans (h6.virgin.zero a a1 a2 a3)⟩
    have e : tabP s9.mem = tabP s6.mem := by unfold tabP; rw [m9 TABP (fun c => absurd c.num (by decide)) (by decide) (by unfold WtW; decide) (by decide)]
    exact e.trans h6.virgin.ptr
  · have e := clA_nat hb
    have e' := align8_toNat (136366260224 + nw b)
    refine (ld8_congr ?_).trans (h7 b hb)
    exact (h9.same _ (fun c => by have := c.num; omega) (by omega) (by omega)).trans (h8.same _ (by unfold WtW; omega))
  · unfold FeW at hq
    simp only [not_or] at hq
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := hq
    refine (m9 q q1 q13 q2 q6).trans ((o6 q q9 q4 q5).trans (o0 q (ne_of_toNat q10) (ne_of_toNat q11) (ne_of_toNat q12) (ne_of_toNat q7) (ne_of_toNat q8) fun x hx c => q3 ⟨x, hx, c⟩))

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.hn_wp
#print axioms ConPanqueque.Lift.Front.fe_init_wp
