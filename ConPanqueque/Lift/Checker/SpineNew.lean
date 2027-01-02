import ConPanqueque.Lift.Checker.SpineWp

/-!
# `mk_app`, a new spine

The arguments go to the end of the pool; if the spine that is extended ends there, its arguments
are shared.  `mk_app_spec` is the whole function.
-/

namespace ConPanqueque.Lift.Vals
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Memo (M IdxAt slot4 slot4_succ slot4_toNat slot4_shift slot4_next addK
  align8_toNat ne_of_toNat ld32_congr lo32_small relName Apart)

variable {σ : Type}

/-- **The end of every constructor**: the index grows if it is half full. -/
theorem wp_full {C : Ctx} {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    {S : ValSt} {k : VKey} {sp : Nat} {st : St σ} {i : W} {Q : SR → St σ → Prop}
    {g : List W → List W}
    (hR : ValRep C st.mem (S.push k sp)) (hs : SlackV S) (n0 : 2 ^ 28 < S.n)
    (hf : HintOk st.ffi relName)
    (hQ : ∀ m c f, SameF st.ffi f → (∃ S', ValRep C m S' ∧ SlackV S' ∧ S'.n = S.n + 1 ∧ S'.sp = sp ∧
      S'.cap = S.cap ∧ S'.key = updK S.key (BitVec.ofNat 64 S.n) k ∧ ∀ a, IxOwn S' a ↔ IxOwn S a) →
      (∀ a, ¬ IxOwn S a → m a = st.mem a) → popQ g Q (.retv i) ⟨m, c, f⟩ ∧ Q (.retv i) ⟨m, c, f⟩) :
    wp (PM.ev (fun s => ld64 C s.mem (VT + 32)) fun v =>
      if v ≤ BitVec.ofNat 64 (S.n - 2 ^ 28 - 1) + 1 then
        PM.popS g (PM.call (l_vt_grow_ret C i) (fun w => PM.pure (.retv w)) PM.throw)
      else PM.pure (.retv i)) Q X st := by
  obtain ⟨m9, c0, f0⟩ := st
  have n1 : S.n + 1 < 402653184 := hR.n1
  have hbits : (S.push k sp).bits = S.bits := by simp only [ValSt.push]
  have hlim : ld64 C m9 (VT + 32) = some (BitVec.ofNat 64 (2 ^ (S.bits - 1))) := by
    rw [ld64, ite_eq_left (hR.two.d_dom _ (by decide) (by decide) (by decide)), ← hbits]
    exact congrArg some hR.two.p4
  have hin1 : (BitVec.ofNat 64 (S.n - 2 ^ 28 - 1) + 1).toNat = S.n - 2 ^ 28 := by
    have h1w : (1 : W).toNat = 1 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
  have hl2 : (BitVec.ofNat 64 (2 ^ (S.bits - 1))).toNat = 2 ^ (S.bits - 1) := by
    have : 2 ^ (S.bits - 1) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide)
      (by have := hR.idx.bits_le; rw [hbits] at this; omega)
    have h0 := Nat.two_pow_pos (S.bits - 1)
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine wp_ev hlim (wp_ite (fun _ => ?_) fun hlt => ?_)
  · have hfull : (S.push k sp).n - 2 ^ 28 - 1 ≤ 2 ^ ((S.push k sp).bits - 1) := full_push hs n0
    refine wp_popS (wp_call ((vt_grow_wp (s := St.dec ⟨m9, c0, f0⟩) (r := i) hX hR hfull hf).imp
      ?_ fun _ _ _ hx => wp_throw hx))
    rintro w ⟨m10, c10, f10⟩ ⟨rfl, hf10, ⟨B1, slots, -, hR', hS'⟩, hfr⟩
    exact wp_pure (hQ m10 c10 f10 hf10 ⟨_, hR', hS', rfl, rfl, rfl, key_push (sp := sp),
      fun c =>
        Iff.trans (b := IxOwn (S.push k sp) c) (ixOwn_swap rfl rfl rfl) ixOwn_push⟩
      fun c hc => hfr c fun h => hc (ixOwn_push.mp h)).1
  · rw [BitVec.le_def, hin1, hl2] at hlt
    exact wp_pure (hQ m9 c0 f0 (SameF.refl _) ⟨_, hR, slack_push rfl n0 (Nat.lt_of_not_le hlt), rfl,
      rfl, rfl, key_push (sp := sp), fun c => ixOwn_push⟩ fun _ _ => rfl).2

/-- The depth of a value, as its row has it. -/
noncomputable def depM (C : Ctx) (m : W → W) (x : W) : W := (ld32 C m (rowV x + 12)).getD 0

/-- Where the arguments may be: in the pool, or above the rows. -/
def MoreOK (S : ValSt) (more : W) (n : Nat) : Prop :=
  (6442450944 ≤ more.toNat ∧ more.toNat + 4 * n ≤ 4 * S.sp) ∨
    (12884901888 ≤ more.toNat ∧ Apart more.toNat (4 * n) SPP.toNat 8)

/-- `m'` is `m` with a new row for the spine `hd as`, of depth `vd`. -/
def FreshA (C : Ctx) (m m' : W → W) (S : ValSt) (hd : W) (as : List W) (vd : W) : Prop :=
  (∃ S', ValRep C m' S' ∧ SlackV S' ∧ S'.n = S.n + 1 ∧ S.sp ≤ S'.sp ∧ S'.cap = S.cap ∧
    S'.key = updK S.key (BitVec.ofNat 64 S.n) (.app hd as) ∧ ∀ a, IxOwn S' a ↔ IxOwn S a) ∧
  (∃ p l, as.getLast? = some l ∧ m' (rowV (BitVec.ofNat 64 S.n)) = p ||| l <<< (32 : Nat)) ∧
  m' (rowV (BitVec.ofNat 64 S.n) + 8) = hd ||| vd <<< (32 : Nat) ∧
  m' (rowV (BitVec.ofNat 64 S.n) + 16) =
    (11 ||| BitVec.ofNat 64 as.length <<< (16 : Nat)) <<< (32 : Nat) ∧
  m' (rowV (BitVec.ofNat 64 S.n) + 24) = 0 ∧
  m' (auxV (BitVec.ofNat 64 S.n)) = 0 ∧ m' (auxV (BitVec.ofNat 64 S.n) + 8) = 0 ∧
  ld32 C m' (tyA (BitVec.ofNat 64 S.n)) = some 0 ∧
  (∀ a : W, a.toNat % 4 = 0 → 313532612608 ≤ a.toNat →
    a.toNat < 314069483520 → a ≠ tyA (BitVec.ofNat 64 S.n) → ld32 C m' a = ld32 C m a) ∧
  (∀ a : W, a.toNat % 4 = 0 → 6442450944 ≤ a.toNat → a.toNat < 4 * S.sp → ld32 C m' a = ld32 C m a) ∧
  ∀ a, ¬ IxOwn S a → a ≠ VN → a ≠ SPP → a ≠ align8 (tyA (BitVec.ofNat 64 S.n)) →
    ¬ (16 * S.n ≤ a.toNat ∧ a.toNat < 16 * S.n + 16) →
    ¬ (32 * S.n ≤ a.toNat ∧ a.toNat < 32 * S.n + 32) →
    ¬ (6442450944 ≤ a.toNat ∧ a.toNat < 7516192768) → m' a = m a

theorem mkNew_wp {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : ValSt} {f more hd off u : W}
    {xs as : List W} {j : Nat}
    (h : ValRep C s.mem S) (hs : SlackV S) (hf1 : 2 ^ 28 < f.toNat) (hf2 : f.toNat < S.n)
    (hhd : hd.toNat < 2 ^ 32) (hx : ArgsAt C s.mem more xs) (hne : xs ≠ [])
    (hmo : MoreOK S more xs.length) (hxs : ∀ x ∈ xs, 2 ^ 28 < x.toNat ∧ x.toNat < S.n)
    (hlen : (as ++ xs).length ≤ 65535) (hoff : ArgsAt C s.mem off as)
    (hob : off.toNat + 4 * as.length ≤ 4 * S.sp) (hol : as ≠ [] → 6442450944 ≤ off.toNat)
    (hu : (VKey.app hd (as ++ xs)).hash = u)
    (hpr : OA.probe S.key S.slots (homeV S.bits (.app hd (as ++ xs))) (.app hd (as ++ xs))
      S.slots.length 0 = some (j, none))
    (hfo : HintOk s.ffi relName) :
    wp (mkNew C [slot4 S.b j, u &&& M, u, BitVec.ofNat 64 (as ++ xs).length,
        BitVec.ofNat 64 as.length, off, hd, 68719476736, f, more, BitVec.ofNat 64 xs.length])
      (fun r s' => ∃ w, r = .retv w ∧ w = BitVec.ofNat 64 S.n ∧ SameF s.ffi s'.ffi ∧
        FreshA C s.mem s'.mem S hd (as ++ xs)
          (xs.foldl (mstep (depM C s.mem)) (depM C s.mem f))) X s := by
  have eVT : VT.toNat = 68719481216 := rfl
  have eVN : VN.toNat = 68719477768 := rfl
  have eSP : SPP.toNat = 68719477776 := rfl
  have n0 := h.n0; have n1 := h.n1; have sp1 := h.sp1; have sp0 := h.sp0
  have hbh := h.lb.hi; have hbv := h.lb.vn; have hbd := h.two.db; have hbt := h.lb.ty
  have hnh := h.lnb.hi; have hnv := h.lnb.vn; have hnd := h.two.dn; have hnt := h.lnb.ty
  simp only [Apart, eVT] at hbv hbd hbt hnv hnd hnt
  simp only [MoreOK, Apart, eSP] at hmo
  have hpc : 2 ^ S.bits ≤ 2 ^ S.cap := Nat.pow_le_pow_right (by decide) h.two.le
  have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have hll := List.length_append (as := as) (bs := xs)
  have hxl : 0 < xs.length := List.length_pos_iff.mpr hne
  have hna : (BitVec.ofNat 64 as.length).toNat = as.length := by rw [BitVec.toNat_ofNat]; omega
  have hnx : (BitVec.ofNat 64 xs.length).toNat = xs.length := by rw [BitVec.toNat_ofNat]; omega
  have hoa := hoff.al; have hxa := hx.al
  -- the pool may be written, and a little beyond it
  have dpool : ∀ a : W, 6442450944 ≤ a.toNat → a.toNat < 12884901888 → C.dom (align8 a) = true :=
    fun a a1 a2 => by
      have q := align8_toNat a
      by_cases c : a.toNat < 7516192768
      · exact h.dom.pool _ (by omega) (by omega) (by omega)
      · exact h.dom.lo _ (by omega) (by omega) (by omega)
  have hdep : ∀ x : W, 2 ^ 28 < x.toNat → x.toNat < S.n → ∀ m' : W → W,
      (∀ a : W, 2 ^ 33 ≤ a.toNat → a.toNat < 12884901888 → m' a = s.mem a) →
      ld32 C m' (rowV x + 12) = some (depM C s.mem x) := fun x x1 x2 m' hm' => by
    have r0 := rowV_toNat (i := x) (by omega)
    have r12 : (rowV x + 12).toNat = 32 * x.toNat + 12 := by rw [← r0]; exact addK _ 12 (by omega)
    have q := align8_toNat (rowV x + 12)
    rw [ld32_congr (m := s.mem) (by omega) (hm' _ (by omega) (by omega)), depM,
      ld32_eq C _ (by omega), ite_eq_left (h.dom.lo _ (by omega) (by omega) (by omega))]
    rfl
  refine wp_ev (a := BitVec.ofNat 64 S.n)
    (by show ld64 C s.mem VN = _; rw [ld64, ite_eq_left h.dom.vn, h.nxt])
    (wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_)
  have hcap : S.n + 1 < 402653184 := by
    have hc : ¬ (402653183 : W) ≤ BitVec.ofNat 64 S.n := hcap
    have e : (402653183 : W).toNat = 402653183 := rfl
    rw [BitVec.le_def, hin, e] at hc; omega
  refine wp_ev (a := BitVec.ofNat 64 S.sp)
    (by show ld64 C s.mem SPP = _; rw [ld64, ite_eq_left h.dom.spp, h.spw]) (wp_popS ?_)
  have hsn : (BitVec.ofNat 64 S.sp).toNat = S.sp := by rw [BitVec.toNat_ofNat]; omega
  have hsb : (BitVec.ofNat 64 S.sp <<< (2 : Nat)).toNat = 4 * S.sp := by
    rw [pool_toNat (by omega), hsn]
  generalize hb : BitVec.ofNat 64 S.sp <<< (2 : Nat) = b0 at hsb
  have ea : off + BitVec.ofNat 64 as.length <<< (2 : Nat) = slot4 off as.length := by
    rw [slot4_shift, hna]
  have eo := hoff.toNat (Nat.le_refl _)
  generalize hi : BitVec.ofNat 64 S.n = i at hin
  generalize htl : [slot4 S.b j, u &&& M, u, BitVec.ofNat 64 (as ++ xs).length,
        BitVec.ofNat 64 as.length, off, hd, 68719476736, f, more, BitVec.ofNat 64 xs.length] = tl
  -- is the end of the pool shared?
  refine wp_seqM (fun vs s' => ∃ sh : W, vs = sh :: b0 :: b0 :: i :: tl ∧ s'.mem = s.mem ∧
    s'.ffi = s.ffi ∧ (sh ≠ 0 → as ≠ [] ∧ slot4 off as.length = b0)) ?_ ?_
  · subst htl hb
    refine wp_ite (fun _ => wp_pure ⟨0, rfl, rfl, rfl, fun e => absurd rfl e⟩) fun e0 =>
      wp_ite (fun e => wp_pure ⟨1, rfl, rfl, rfl, fun _ => ⟨?_, ea.symm.trans e⟩⟩)
        fun _ => wp_pure ⟨0, rfl, rfl, rfl, fun e => absurd rfl e⟩
    rintro rfl; exact e0 rfl
  rintro _ ⟨m0, c0, f0⟩ ⟨sh, rfl, hm, hf0, hsh⟩
  obtain rfl : m0 = s.mem := hm
  obtain rfl : f0 = s.ffi := hf0
  -- the arguments of the old spine
  refine wp_seqM (fun vs s' => ∃ noff e1 : W, vs = sh :: noff :: e1 :: i :: tl ∧ s'.ffi = s.ffi ∧
    6442450944 ≤ noff.toNat ∧ noff.toNat + 4 * as.length = e1.toNat ∧ 4 * S.sp ≤ e1.toNat ∧
    e1.toNat ≤ 4 * S.sp + 4 * as.length ∧ ArgsAt C s'.mem noff as ∧
    (∀ a : W, a.toNat % 4 = 0 → (a.toNat < 4 * S.sp ∨ e1.toNat ≤ a.toNat) →
      ld32 C s'.mem a = ld32 C s.mem a) ∧
    (∀ a : W, (a.toNat < 6442450944 ∨ e1.toNat ≤ a.toNat) → s'.mem a = s.mem a)) ?_ ?_
  · refine wp_ite (fun e => ?_) fun e => ?_
    · obtain rfl : sh = 0 := e
      refine wp_popS (wp_seqS ?_)
      subst htl
      show wp (PM.while _ _ (BitVec.ofNat 64 as.length <<< (2 : Nat) :: 0 :: _)) _ _ _
      rw [shl_off4]
      have eb := slot4_toNat (b := b0) (j := as.length) (n := as.length) (by omega) (Nat.le_refl _)
      refine wp_copy (s := ⟨s.mem, c0, s.ffi⟩) (p := off) (d := b0) hoff hoff.lo (by omega) (by omega)
        (fun j hj => ?_) (.inl (by omega)) (fun j => [off4 as.length, j, 0, b0, b0, i, slot4 S.b _,
          u &&& M, u, BitVec.ofNat 64 (as ++ xs).length, BitVec.ofNat 64 as.length, off, hd,
          68719476736, f, more, BitVec.ofNat 64 xs.length]) (fun _ _ => rfl) (fun _ => rfl)
        fun m' c hA g1 g2 => ?_
      · have q := slot4_toNat (b := b0) (j := j) (n := as.length) (by omega) (by omega)
        exact dpool _ (by omega) (by omega)
      · have e4 : b0 + off4 as.length = slot4 b0 as.length := rfl
        refine wp_pure ⟨b0, slot4 b0 as.length, rfl, rfl, by omega, by omega, by omega, by omega, hA,
          fun a a1 a2 => g1 a a1 (by omega), fun a a1 => g2 a fun j hj => ne_of_toNat ?_⟩
        have q := slot4_toNat (b := b0) (j := j) (n := as.length) (by omega) (by omega)
        have q2 := align8_toNat (slot4 b0 j)
        omega
    · obtain ⟨h1, h2⟩ := hsh e
      have h3 := hol h1
      rw [h2] at eo
      refine wp_pure ⟨off, b0, ?_, rfl, h3, by omega, by omega, by omega, hoff, fun _ _ _ => rfl,
        fun _ _ => rfl⟩
      subst htl; rfl
  rintro _ ⟨m1, c1, f1⟩ ⟨noff, e1, rfl, hf1', o1, o2, o3, o4, hA1, g1, g2⟩
  obtain rfl : f1 = s.ffi := hf1'
  have hA1 : ArgsAt C m1 noff as := hA1
  have g1 : ∀ a : W, a.toNat % 4 = 0 → (a.toNat < 4 * S.sp ∨ e1.toNat ≤ a.toNat) →
      ld32 C m1 a = ld32 C s.mem a := g1
  have g2 : ∀ a : W, (a.toNat < 6442450944 ∨ e1.toNat ≤ a.toNat) → m1 a = s.mem a := g2
  have hnoa := hA1.al
  have hx1 : ArgsAt C m1 more xs := hx.congr fun a a1 a2 a3 => g1 a a1 (by omega)
  subst htl
  refine wp_ev (hdep f hf1 hf2 m1 fun a a1 a2 => g2 a (by omega)) (wp_popS (wp_seqS (wp_popS (wp_seqS ?_))))
  show wp (PM.while _ _ (BitVec.ofNat 64 xs.length <<< (2 : Nat) :: 0 :: _)) _ _ _
  rw [shl_off4]
  -- the new arguments
  refine wp_copyMax (s := ⟨m1, c1, s.ffi⟩) (p := more) (d := e1) (g := depM C s.mem)
    (adr := fun x => rowV x + 12) hx1 hx1.lo (by omega) (by omega)
    (fun j hj => ?_) (by omega) (fun x hx m' hm' => ?_)
    (fun j v => [off4 xs.length, j, v, sh, noff, e1, i, slot4 S.b _,
      u &&& M, u, BitVec.ofNat 64 (as ++ xs).length, BitVec.ofNat 64 as.length, off, hd,
      68719476736, f, more, BitVec.ofNat 64 xs.length])
    (k := fun j v x y => PM.popS (fun vs => vs.tail.tail) (PM.seqS
      (if v < y then PM.pure (.norm [y, x, off4 xs.length, j, y, sh, noff, e1, i, slot4 S.b _,
        u &&& M, u, BitVec.ofNat 64 (as ++ xs).length, BitVec.ofNat 64 as.length, off, hd,
        68719476736, f, more, BitVec.ofNat 64 xs.length])
      else PM.pure (.norm [y, x, off4 xs.length, j, v, sh, noff, e1, i, slot4 S.b _,
        u &&& M, u, BitVec.ofNat 64 (as ++ xs).length, BitVec.ofNat 64 as.length, off, hd,
        68719476736, f, more, BitVec.ofNat 64 xs.length]))
      fun x => PM.pure (.norm (x.set 3 (x.getD 3 0 + 4)))))
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun j v x st Q X hq => ?_) fun m2 c2 hA2 k1 k2 => ?_
  · have q := slot4_toNat (b := e1) (j := j) (n := xs.length) (by omega) (by omega)
    exact dpool _ (by omega) (by omega)
  · obtain ⟨x1, x2⟩ := hxs x hx
    refine hdep x x1 x2 m' fun a a1 a2 => (hm' a fun j hj => ne_of_toNat ?_).trans (g2 a (by omega))
    have q := slot4_toNat (b := e1) (j := j) (n := xs.length) (by omega) (by omega)
    have q2 := align8_toNat (slot4 e1 j)
    omega
  · unfold mstep at hq
    refine wp_popS (wp_seqS (wp_ite (fun hc => ?_) fun hc => ?_))
    · rw [ite_eq_left hc] at hq; exact wp_pure (wp_pure hq)
    · rw [ite_eq_right hc] at hq; exact wp_pure (wp_pure hq)
  generalize hvd : xs.foldl (mstep (depM C s.mem)) (depM C s.mem f) = vd
  have he2 : e1 + off4 xs.length = slot4 e1 xs.length := rfl
  have e2n := slot4_toNat (b := e1) (j := xs.length) (n := xs.length) (by omega) (Nat.le_refl _)
  refine wp_pure (wp_ite (fun _ => wp_throw (hX _)) fun hsz => ?_)
  have hsz : (slot4 e1 xs.length).toNat < 7516188672 := by
    have hc : ¬ (7516188672 : W) ≤ slot4 e1 xs.length := hsz
    have e : (7516188672 : W).toNat = 7516188672 := rfl
    rw [BitVec.le_def, e] at hc; omega
  have g1' : ∀ a : W, a.toNat % 4 = 0 →
      (a.toNat < 4 * S.sp ∨ (slot4 e1 xs.length).toNat ≤ a.toNat) → ld32 C m2 a = ld32 C s.mem a :=
    fun a a1 a2 => (k1 a a1 (by omega)).trans (g1 a a1 (by omega))
  have g2' : ∀ a : W, (a.toNat < 6442450944 ∨ 7516192768 ≤ a.toNat) → m2 a = s.mem a := fun a a1 =>
    (k2 a fun j hj => ne_of_toNat (by
      have q := slot4_toNat (b := e1) (j := j) (n := xs.length) (by omega) (by omega)
      have q2 := align8_toNat (slot4 e1 j)
      omega)).trans (g2 a (by omega))
  have hAll : ArgsAt C m2 noff (as ++ xs) := by
    refine ArgsAt.append (hA1.congr fun a a1 a2 a3 => k1 a a1 (by omega)) ?_
    rwa [show slot4 noff as.length = e1 from BitVec.eq_of_toNat_eq (by
      rw [slot4_toNat (n := as.length) (by omega) (Nat.le_refl _)]; exact o2)]
  -- the fill pointer
  obtain ⟨sp', hsp'⟩ : ∃ sp', (slot4 e1 xs.length).toNat = 4 * sp' := ⟨_, (Nat.mul_div_cancel'
    (Nat.dvd_of_mod_eq_zero (by omega : (slot4 e1 xs.length).toNat % 4 = 0))).symm⟩
  have hspw : (slot4 e1 xs.length) >>> (2 : Nat) = BitVec.ofNat 64 sp' := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsp', BitVec.toNat_ofNat]; omega
  refine wp_st64 h.dom.spp ?_
  obtain ⟨l, hl⟩ : ∃ l, xs.getLast? = some l := by
    cases hq : xs.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hq) hne
    | some l => exact ⟨l, rfl⟩
  have hrl : ∀ m3 : W → W, (∀ a, a ≠ SPP → m3 a = m2 a) →
      ld32 C m3 (more + (BitVec.ofNat 64 xs.length - 1) <<< (2 : Nat)) = some l := fun m3 hm3 => by
    have e : (BitVec.ofNat 64 xs.length - 1).toNat = xs.length - 1 := by
      have h1w : (1 : W).toNat = 1 := rfl
      rw [BitVec.toNat_sub, hnx, h1w]; omega
    have q := hx.toNat (j := xs.length - 1) (by omega)
    have q2 := align8_toNat (slot4 more (xs.length - 1))
    rw [slot4_shift, e, ld32_congr (m := m2) (by omega) (hm3 _ (ne_of_toNat (by omega))),
      g1' _ (by omega) (by omega)]
    exact hx.rd _ _ (by rw [← List.getLast?_eq_getElem?]; exact hl)
  refine wp_ev (hrl _ fun a ha => upd1_ne _ _ ha) ?_
  have r0 := rowV_toNat (i := i) (by omega)
  have r8 : (rowV i + 8).toNat = 32 * S.n + 8 := by rw [← hin, ← r0]; exact addK _ 8 (by omega)
  have r16 : (rowV i + 16).toNat = 32 * S.n + 16 := by
    rw [← hin, ← r0]; exact addK _ 16 (by omega)
  have r20 : (rowV i + 20).toNat = 32 * S.n + 20 := by
    rw [← hin, ← r0]; exact addK _ 20 (by omega)
  have r24 : (rowV i + 24).toNat = 32 * S.n + 24 := by
    rw [← hin, ← r0]; exact addK _ 24 (by omega)
  refine wp_st64 (h.dom.lo (rowV i) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (h.dom.lo (rowV i + 8) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (h.dom.lo (rowV i + 16) (by omega) (by omega) (by omega)) ?_
  refine wp_st64 (h.dom.lo (rowV i + 24) (by omega) (by omega) (by omega)) ?_
  show wp _ _ _ ⟨upd1 (upd1 (upd1 (upd1 (upd1 m2 SPP (slot4 e1 xs.length >>> (2 : Nat)))
    (rowV i) (noff >>> (2 : Nat) ||| l <<< (32 : Nat)))
    (rowV i + 8) (hd ||| vd <<< (32 : Nat))) (rowV i + 16)
      ((11 ||| BitVec.ofNat 64 (as ++ xs).length <<< (16 : Nat)) <<< (32 : Nat)))
    (rowV i + 24) 0, c2, s.ffi⟩
  rw [hspw]
  generalize hm3 : upd1 _ (rowV i + 24) _ = m3
  have x0 : m3 (rowV i) = noff >>> (2 : Nat) ||| l <<< (32 : Nat) := by
    subst hm3
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)),
      upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have x8 : m3 (rowV i + 8) = hd ||| vd <<< (32 : Nat) := by
    subst hm3
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have x16 : m3 (rowV i + 16) =
      (11 ||| BitVec.ofNat 64 (as ++ xs).length <<< (16 : Nat)) <<< (32 : Nat) := by
    subst hm3; rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have x24 : m3 (rowV i + 24) = 0 := by subst hm3; rw [upd1_self]
  have xs' : m3 SPP = BitVec.ofNat 64 sp' := by
    subst hm3
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)),
      upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have xo2 : ∀ c : W, c ≠ SPP → (c.toNat < 32 * S.n ∨ 32 * S.n + 32 ≤ c.toNat) → m3 c = m2 c :=
    fun c hs hc => by
      subst hm3
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)),
        upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ hs]
  clear hm3
  have lowp : ∀ a : W, a.toNat % 4 = 0 → a.toNat < 2 ^ 33 → ld32 C m3 a = ld32 C m2 a :=
    fun a a1 a2 => ld32_congr a1 (by
      have q := align8_toNat a
      exact xo2 _ (ne_of_toNat (by omega)) (by omega))
  have hpn : (noff >>> (2 : Nat)).toNat = noff.toNat / 4 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hp2 : (noff >>> (2 : Nat)) <<< (2 : Nat) = noff := BitVec.eq_of_toNat_eq (by
    rw [pool_toNat (by omega), hpn]; omega)
  have hnl : (BitVec.ofNat 64 (as ++ xs).length).toNat = (as ++ xs).length := by
    rw [BitVec.toNat_ofNat]; omega
  have hw16 : (11 ||| BitVec.ofNat 64 (as ++ xs).length <<< (16 : Nat) : W).toNat =
      (as ++ xs).length * 2 ^ 16 + 11 := by
    rw [join16 (by decide) (by omega), hnl]; rfl
  have w20 : align8 (rowV i + 20) = rowV i + 16 :=
    BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
  have d16 := h.dom.lo (rowV i + 16) (by omega) (by omega) (by omega)
  have hrow : RowAt C m3 sp' i (.app hd (as ++ xs)) := by
    have d0 := h.dom.lo (rowV i) (by omega) (by omega) (by omega)
    refine ⟨noff >>> (2 : Nat), by omega, by omega, ?_, d0, ?_, ?_, by omega,
      ⟨hi32 ((11 ||| BitVec.ofNat 64 (as ++ xs).length <<< (16 : Nat)) <<< (32 : Nat)), ?_, ?_⟩,
      fun j x hj => ?_, fun x hj => ?_⟩
    · rw [ld32_eq C _ (by omega), align8_lo (by omega), ite_eq_left d0, ite_eq_left (by omega), x0,
        lo32_or_shl (by omega)]
    · rw [ld8_eq, w20, ite_eq_left d16, x16, show (rowV i + 20).toNat % 8 = 4 by omega]
      refine congrArg some (BitVec.eq_of_toNat_eq ?_)
      have h11 : (11 : W).toNat = 11 := rfl
      rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, hw16, Nat.shiftLeft_eq, h11]; omega
    · rw [ld32_eq C _ (by omega), align8_lo (by omega),
        ite_eq_left (h.dom.lo (rowV i + 8) (by omega) (by omega) (by omega)),
        ite_eq_left (by omega), x8, lo32_or_shl hhd]
    · rw [ld32_eq C _ (by omega), w20, ite_eq_left d16, ite_eq_right (by omega), x16]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, hi32, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, hw16, hnl,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    · have hjl := (List.getElem?_eq_some_iff.mp hj).1
      have q := hAll.toNat (Nat.le_of_lt hjl)
      rw [hp2, lowp _ (by omega) (by omega)]; exact hAll.rd j x hj
    · rw [List.getLast?_append, hl] at hj
      obtain rfl : l = x := Option.some.inj hj
      have hl32 := (hxs l (List.mem_of_getLast? hl)).2
      have r4 : (rowV i + 4).toNat = 32 * S.n + 4 := by rw [← hin, ← r0]; exact addK _ 4 (by omega)
      have w4 : align8 (rowV i + 4) = rowV i := BitVec.eq_of_toNat_eq (by rw [align8_toNat]; omega)
      rw [ld32_eq C _ (by omega), w4, ite_eq_left d0, ite_eq_right (by omega), x0, BitVec.or_comm, hi32_join (by omega) (by omega)]
  have hP := h.push (m3 := m3) (k := .app hd (as ++ xs)) (sp := sp') hcap hs (by omega) (by omega) hpr
    (fun c c0 c1 c2 => (xo2 c c0 c1).trans (g2' c c2))
    (fun c c1 c2 c3 => (lowp c c1 (by omega)).trans (g1' c c1 (.inl c3)))
    xs' (by rw [hi]; exact hrow)
  rw [hi] at hP
  obtain ⟨m4, m5, m6, m7, m8, m9, e4, e5, e6, e7, e8, ec, e9, hR, z0, z8, zt, gt, fr⟩ := hP
  rw [hu] at e8
  rw [← tyA_text] at e6
  refine wp_upd (m := m4) e4 (wp_upd (m := m5) e5 (wp_upd (m := m6) e6 (wp_upd (m := m7) e7
    (wp_upd (m := m8) e8 (wp_ev ec (wp_upd (m := m9) e9 ?_))))))
  have q := tyA_toNat (i := i) (by omega)
  have q2 := align8_toNat (tyA i)
  have q3 : (VT + 24).toNat = 68719481240 := rfl
  have row9 : ∀ c : W, 32 * S.n ≤ c.toNat → c.toNat < 32 * S.n + 32 → m9 c = m3 c :=
    fun c c1 c2 => fr c (by
      unfold Post; rw [hi]
      rintro (rfl | rfl | ⟨u1, u2⟩ | rfl | ⟨u1, u2⟩) <;> omega)
  refine wp_full (st := ⟨m9, c2, s.ffi⟩) hX hR hs n0 hfo fun m10 c10 f10 hf10 hS' hfr => ?_
  obtain ⟨S', hR', hS', hn', hsp'', hcap', hkey', hown⟩ := hS'
  have away : ∀ c : W, c.toNat < 12884901888 → m10 c = m9 c := fun c hc => hfr c (by
    simp only [IxOwn, eVT]; omega)
  have tyaway : ∀ c : W, 313532612608 ≤ c.toNat → c.toNat < 314069483520 →
      m10 (align8 c) = m9 (align8 c) := fun c c1 c2 => hfr _ (by
    have := align8_toNat c
    simp only [IxOwn, eVT]; omega)
  have a0 := auxV_toNat (i := i) (by omega)
  have a8 : (auxV i + 8).toNat = 16 * S.n + 8 := by rw [← hin, ← a0]; exact addK _ 8 (by omega)
  have fin : FreshA C s.mem m10 S hd (as ++ xs) vd := by
    unfold FreshA; rw [hi]
    refine ⟨⟨S', hR', hS', hn', by omega, hcap', by rw [← hi]; exact hkey', hown⟩,
      ⟨noff >>> (2 : Nat), l, by rw [List.getLast?_append, hl]; rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      fun c c1 c2 c3 c4 => ?_, fun c c1 c2 c3 => ?_, fun c c1 c2 c3 c4 c5 c6 c7 => ?_⟩
    · rw [away _ (by omega), row9 _ (by omega) (by omega), x0]
    · rw [away _ (by omega), row9 _ (by omega) (by omega), x8]
    · rw [away _ (by omega), row9 _ (by omega) (by omega), x16]
    · rw [away _ (by omega), row9 _ (by omega) (by omega), x24]
    · rw [away _ (by omega), z0]
    · rw [away _ (by omega), z8]
    · exact (ld32_congr (by omega) (tyaway _ (by omega) (by omega))).trans zt
    · have q4 := align8_toNat c
      exact ((ld32_congr c1 (tyaway _ c2 c3)).trans (gt c c1 c2 c3 c4)).trans
        (ld32_congr c1 ((xo2 _ (ne_of_toNat (by omega)) (by omega)).trans (g2' _ (by omega))))
    · have q4 := align8_toNat c
      refine ((ld32_congr c1 ((away _ (by omega)).trans (fr _ ?_))).trans
        (lowp c c1 (by omega))).trans (g1' c c1 (.inl c3))
      unfold Post; rw [hi]
      rintro (e | e | ⟨u1, u2⟩ | e | ⟨u1, u2⟩) <;>
        first
        | omega
        | (have := congrArg BitVec.toNat e; omega)
    · have c1' := c1
      simp only [IxOwn, eVT] at c1'
      refine ((hfr c c1).trans (fr c ?_)).trans ((xo2 c c3 (by omega)).trans (g2' c (by omega)))
      unfold Post; rw [hi]
      rintro (rfl | rfl | ⟨u1, u2⟩ | rfl | ⟨u1, u2⟩)
      · exact c2 rfl
      · omega
      · omega
      · exact c4 rfl
      · omega
  exact ⟨⟨i, rfl, rfl, hf10, fin⟩, ⟨i, rfl, rfl, hf10, fin⟩⟩

/-- **`mk_app`**: `f` itself if there is no argument; the id of the spine if there is one (nothing
changes); else a new row, whose id is the next one. -/
theorem mk_app_spec {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : ValSt} {f more : W} {xs : List W}
    (h : ValRep C s.mem S) (hs : SlackV S) (hf1 : 2 ^ 28 < f.toNat) (hf2 : f.toNat < S.n)
    (hx : ArgsAt C s.mem more xs) (hmo : MoreOK S more xs.length)
    (hxs : ∀ x ∈ xs, 2 ^ 28 < x.toNat ∧ x.toNat < S.n) (hfo : HintOk s.ffi relName) :
    wp (Nm.l_mk_app C f more (BitVec.ofNat 64 xs.length)) (fun w s' => SameF s.ffi s'.ffi ∧
      ((xs = [] ∧ w = f ∧ s'.mem = s.mem) ∨
        (xs ≠ [] ∧ ((spineOf S.key f).2 ++ xs).length ≤ 65535 ∧
          ((s'.mem = s.mem ∧ 2 ^ 28 < w.toNat ∧ w.toNat < S.n ∧
              S.key w = .app (spineOf S.key f).1 ((spineOf S.key f).2 ++ xs)) ∨
            ((∀ i : W, 2 ^ 28 < i.toNat → i.toNat < S.n →
                S.key i ≠ .app (spineOf S.key f).1 ((spineOf S.key f).2 ++ xs)) ∧
              w = BitVec.ofNat 64 S.n ∧
              FreshA C s.mem s'.mem S (spineOf S.key f).1 ((spineOf S.key f).2 ++ xs)
                (xs.foldl (mstep (depM C s.mem)) (depM C s.mem f))))))) X s := by
  have n1 := h.n1
  by_cases hne : xs = []
  · subst hne
    refine wp_pure (a := f) ?_
    exact ⟨SameF.refl _, .inl ⟨rfl, rfl, rfl⟩⟩
  have hrf := h.rows f hf1 hf2
  refine mk_app_wp h.toIdx h.sp1 hrf hx hne hX (fun i c hl hg => ?_)
    fun j c off hl _ hpr hoff hob hol => ?_
  · obtain ⟨hj, hk⟩ := (OA.get_some_iff h.inv).mp hg
    obtain ⟨i1, i2⟩ := (h.ids i).mp hj
    exact ⟨SameF.refl _, .inr ⟨hne, hl, .inl ⟨rfl, i1, i2, hk⟩⟩⟩
  · have hnone : OA.get S.key (homeV S.bits) S.slots
        (.app (spineOf S.key f).1 ((spineOf S.key f).2 ++ xs)) = none := by rw [OA.get, hpr]
    have habs := (OA.get_none_iff h.inv).mp hnone
    have hhd : (spineOf S.key f).1.toNat < 2 ^ 32 := by
      have r0 := rowV_toNat (i := f) (by omega)
      have r8 : (rowV f + 8).toNat = 32 * f.toNat + 8 := by rw [← r0]; exact addK _ 8 (by omega)
      cases hk : S.key f with
      | row t a b k => simp only [spineOf, hk]; omega
      | app h' as' =>
        rw [hk] at hrf
        obtain ⟨p, -, -, -, -, -, h4, -⟩ := hrf
        simp only [spineOf, hk]; exact ld32_lt (by omega) h4
    refine (mkNew_wp (s := ⟨s.mem, c, s.ffi⟩) hX h hs hf1 hf2 hhd hx hne hmo hxs hl hoff hob hol rfl
      hpr hfo).imp ?_ fun _ _ _ hx => hx
    rintro r s' ⟨w, rfl, hw, hf', hF⟩
    refine ⟨w, rfl, hf', .inr ⟨hne, hl, .inr ⟨fun i i1 i2 => ?_, hw, hF⟩⟩⟩
    obtain ⟨j', hj'⟩ := (h.ids i).mpr ⟨i1, i2⟩
    exact habs j' i hj'

end ConPanqueque.Lift.Vals

#print axioms ConPanqueque.Lift.Vals.mkNew_wp
#print axioms ConPanqueque.Lift.Vals.mk_app_spec
