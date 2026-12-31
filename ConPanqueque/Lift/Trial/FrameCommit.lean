import ConPanqueque.Lift.Trial.FrameStore

/-!
# Trial: `fr_commit`

The caller has written the entries of the candidate at the end of the store; the function returns
the row equal to it, or turns the candidate into a new row.
-/

namespace ConPanqueque.Lift.Frames
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Memo (IdxAt Apart slot4 slot4_succ slot4_toNat slot4_shift slot4_next addK
  align8_toNat ne_of_toNat ld32_congr relName tag_eq lo32_small)
open ConPanqueque.Lift.Vals (hstep rowV ld32_lt shl_off4)

variable {σ : Type}

/-- The rows and the index of `m'` are those of `m` with a new row for `k`, whose id is the old end
of the store; its depth is `vd`, its memo cell is empty, and nothing else changed. -/
def FreshF (C : Ctx) (m m' : W → W) (S : FrSt) (k : FKey) (vd : W) : Prop :=
  (∃ S', FrRep C m' S' ∧ SlackF S' ∧ S'.n = S.n + fsize k ∧ S'.ids = S.ids ++ [S.n] ∧
    S'.cap = S.cap ∧ S'.key = updF S.key (BitVec.ofNat 64 S.n) k ∧
    ∀ a, IxOwnF S' a ↔ IxOwnF S a) ∧
  ld32 C m' (rowF (BitVec.ofNat 64 S.n) + 4) = some (lo32 vd) ∧
  m' (rowF (BitVec.ofNat 64 S.n) + 24) = 0 ∧
  ld32 C m' (rowF (BitVec.ofNat 64 S.n) + 32) = some 0 ∧
  ∀ a, ¬ IxOwnF S a → a ≠ FWP → (a.toNat < 8 * S.n ∨ 8 * (S.n + fsize k) ≤ a.toNat) → m' a = m a

/-- The end of `fr_commit`: the index grows if it is half full. -/
theorem wp_fullF {C : Ctx} {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    {S : FrSt} {k : FKey} {st : St σ} {i : W} {Q : SR → St σ → Prop} {g : List W → List W}
    (hR : FrRep C st.mem (S.push k)) (hs : SlackF S) (hf : HintOk st.ffi relName)
    (hQ : ∀ m c f, SameF st.ffi f → (∃ S', FrRep C m S' ∧ SlackF S' ∧ S'.n = S.n + fsize k ∧
      S'.ids = S.ids ++ [S.n] ∧ S'.cap = S.cap ∧ S'.key = updF S.key (BitVec.ofNat 64 S.n) k ∧
      ∀ a, IxOwnF S' a ↔ IxOwnF S a) →
      (∀ a, ¬ IxOwnF S a → m a = st.mem a) → popQ g Q (.retv i) ⟨m, c, f⟩ ∧ Q (.retv i) ⟨m, c, f⟩) :
    wp (PM.ev (fun s => ld64 C s.mem (FT + 32)) fun v =>
      if v ≤ BitVec.ofNat 64 S.ids.length + 1 then
        PM.popS g (PM.call (Nm.l_ft_grow_ret C i) (fun w => PM.pure (.retv w)) PM.throw)
      else PM.pure (.retv i)) Q X st := by
  obtain ⟨m9, c0, f0⟩ := st
  have hbits : (S.push k).bits = S.bits := by simp only [FrSt.push]
  have hids : (S.push k).ids = S.ids ++ [S.n] := by simp only [FrSt.push]
  have hkey : (S.push k).key = updF S.key (BitVec.ofNat 64 S.n) k := by simp only [FrSt.push]
  have hlim : ld64 C m9 (FT + 32) = some (BitVec.ofNat 64 (2 ^ (S.bits - 1))) := by
    rw [ld64, ite_eq_left (hR.two.d_dom _ (by decide) (by decide) (by decide)), ← hbits]
    exact congrArg some hR.two.p4
  have hp28 : 2 ^ (S.bits - 1) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide)
      (by have := hR.idx.bits_le; rw [hbits] at this; omega)
  unfold SlackF at hs
  have hin1 : (BitVec.ofNat 64 S.ids.length + 1).toNat = S.ids.length + 1 := by
    have h1w : (1 : W).toNat = 1 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
  have hl2 : (BitVec.ofNat 64 (2 ^ (S.bits - 1))).toNat = 2 ^ (S.bits - 1) := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine wp_ev hlim (wp_ite (fun _ => ?_) fun hlt => ?_)
  · have hfull : (S.push k).ids.length ≤ 2 ^ ((S.push k).bits - 1) := by
      rw [hids, hbits, List.length_append, List.length_singleton]; omega
    refine wp_popS (wp_call ((ft_grow_wp (s := St.dec ⟨m9, c0, f0⟩) (r := i) hX hR hfull hf).imp
      ?_ fun _ _ _ hx => wp_throw hx))
    rintro w ⟨m10, c10, f10⟩ ⟨rfl, hf10, ⟨B1, slots, -, hR', hS'⟩, hfr⟩
    exact wp_pure (hQ m10 c10 f10 hf10 ⟨_, hR', hS', rfl, hids, rfl, hkey, fun c =>
        Iff.trans (b := IxOwnF (S.push k) c) (ixOwnF_swap rfl rfl rfl) ixOwnF_push⟩
      fun c hc => hfr c fun h => hc (ixOwnF_push.mp h)).1
  · rw [BitVec.le_def, hin1, hl2] at hlt
    exact wp_pure (hQ m9 c0 f0 (SameF.refl _) ⟨_, hR, by
      unfold SlackF; rw [hids, hbits, List.length_append, List.length_singleton]; omega, rfl,
      hids, rfl, hkey, fun c => ixOwnF_push⟩ fun _ _ => rfl).2

set_option maxHeartbeats 1000000 in
/-- **The header of a new row**: the seven writes, and what the memory holds after them. -/
theorem header {C : Ctx} {m : W → W} {K : FKey} {i : W} {n : Nat} (hd : DomF C) (hin : i.toNat = n)
    (n0 : 2147483649 ≤ n) (n1 : n < 2415919040) (hl : K.ents.length ≤ 64)
    (hi32 : K.inst.toNat < 2 ^ 32) (hf32 : K.far.toNat < 2 ^ 32)
    (he : ArgsAt C m (rowF i + 36) K.ents) (vd : W) :
    ∃ m1 m2 m3 m4 m5 m6 m7, st32 C m (rowF i) K.inst = some m1 ∧
      st32 C m1 (rowF i + 4) vd = some m2 ∧ st64 C m2 (rowF i + 8) K.fm = some m3 ∧
      st32 C m3 (rowF i + 16) K.far = some m4 ∧
      st32 C m4 (rowF i + 20) (BitVec.ofNat 64 K.ents.length) = some m5 ∧
      st64 C m5 (rowF i + 24) 0 = some m6 ∧ st32 C m6 (rowF i + 32) 0 = some m7 ∧
      FRow C m7 i K ∧
      (∀ a : W, (a.toNat < 8 * n ∨ 8 * (n + fsize K) ≤ a.toNat) → m7 a = m a) ∧
      ld32 C m7 (rowF i + 4) = some (lo32 vd) ∧ m7 (rowF i + 24) = 0 ∧
      ld32 C m7 (rowF i + 32) = some 0 := by
  have hfsz : 36 + 4 * K.ents.length ≤ 8 * fsize K ∧ fsize K ≤ 37 := by unfold fsize; omega
  have r0 := rowF_toNat (i := i) (by omega)
  have r4 : (rowF i + 4).toNat = 8 * n + 4 := by rw [← hin, ← r0]; exact addK _ 4 (by omega)
  have r8 : (rowF i + 8).toNat = 8 * n + 8 := by rw [← hin, ← r0]; exact addK _ 8 (by omega)
  have r16 : (rowF i + 16).toNat = 8 * n + 16 := by
    rw [← hin, ← r0]; exact addK _ 16 (by omega)
  have r20 : (rowF i + 20).toNat = 8 * n + 20 := by
    rw [← hin, ← r0]; exact addK _ 20 (by omega)
  have r24 : (rowF i + 24).toNat = 8 * n + 24 := by
    rw [← hin, ← r0]; exact addK _ 24 (by omega)
  have r32 : (rowF i + 32).toNat = 8 * n + 32 := by
    rw [← hin, ← r0]; exact addK _ 32 (by omega)
  have r36 : (rowF i + 36).toNat = 8 * n + 36 := by
    rw [← hin, ← r0]; exact addK _ 36 (by omega)
  have a0 := align8_toNat (rowF i); have a4 := align8_toNat (rowF i + 4)
  have a16 := align8_toNat (rowF i + 16); have a20 := align8_toNat (rowF i + 20)
  have a32 := align8_toNat (rowF i + 32)
  obtain ⟨m1, e1, w1, g1, k1⟩ := st32_frame (C := C) (m := m) K.inst (a := rowF i) (by omega)
    (hd.reg _ (by omega) (by omega) (by omega))
  obtain ⟨m2, e2, w2, g2, k2⟩ := st32_frame (C := C) (m := m1) vd (a := rowF i + 4) (by omega)
    (hd.reg _ (by omega) (by omega) (by omega))
  obtain ⟨m3, e3, w3, g3, k3⟩ := st64_frame (C := C) (m := m2) (a := rowF i + 8) K.fm
    (hd.reg _ (by omega) (by omega) (by omega))
  obtain ⟨m4, e4, w4, g4, k4⟩ := st32_frame (C := C) (m := m3) K.far (a := rowF i + 16) (by omega)
    (hd.reg _ (by omega) (by omega) (by omega))
  obtain ⟨m5, e5, w5, g5, k5⟩ := st32_frame (C := C) (m := m4) (BitVec.ofNat 64 K.ents.length)
    (a := rowF i + 20) (by omega) (hd.reg _ (by omega) (by omega) (by omega))
  obtain ⟨m6, e6, w6, g6, k6⟩ := st64_frame (C := C) (m := m5) (a := rowF i + 24) 0
    (hd.reg _ (by omega) (by omega) (by omega))
  obtain ⟨m7, e7, w7, g7, k7⟩ := st32_frame (C := C) (m := m6) 0 (a := rowF i + 32) (by omega)
    (hd.reg _ (by omega) (by omega) (by omega))
  -- what the header is now
  have ent : ∀ a : W, a.toNat % 4 = 0 → 8 * n + 36 ≤ a.toNat → ld32 C m7 a = ld32 C m a :=
    fun a b1 b2 => by
      have q := align8_toNat a
      rw [g7 a b1 (ne_of_toNat (by omega)), g6 a b1 (ne_of_toNat (by omega)),
        g5 a b1 (ne_of_toNat (by omega)), g4 a b1 (ne_of_toNat (by omega)),
        g3 a b1 (ne_of_toNat (by omega)), g2 a b1 (ne_of_toNat (by omega)),
        g1 a b1 (ne_of_toNat (by omega))]
  have out : ∀ a : W, (a.toNat < 8 * n ∨ 8 * (n + fsize K) ≤ a.toNat) → m7 a = m a :=
    fun a b1 => by
      have := fsize_pos K
      rw [k7 a (ne_of_toNat (by omega)), k6 a (ne_of_toNat (by omega)),
        k5 a (ne_of_toNat (by omega)), k4 a (ne_of_toNat (by omega)),
        k3 a (ne_of_toNat (by omega)), k2 a (ne_of_toNat (by omega)),
        k1 a (ne_of_toNat (by omega))]
  have h32 : ∀ a : W, a.toNat % 4 = 0 → 8 * n + 16 ≤ a.toNat → a.toNat < 8 * n + 24 →
      ld32 C m7 a = ld32 C m5 a := fun a b1 b2 b3 => by
    have q := align8_toNat a
    rw [g7 a b1 (ne_of_toNat (by omega)), g6 a b1 (ne_of_toNat (by omega))]
  have hrow : FRow C m7 i K := by
    refine ⟨?_, ?_, ?_, ?_, hl, he.congr fun a b1 b2 b3 => ent a b1 (by omega)⟩
    · rw [g7 _ (by omega) (ne_of_toNat (by omega)), g6 _ (by omega) (ne_of_toNat (by omega)),
        g5 _ (by omega) (ne_of_toNat (by omega)), g4 _ (by omega) (ne_of_toNat (by omega)),
        g3 _ (by omega) (ne_of_toNat (by omega)), g2 _ (by omega) (ne_of_toNat (by omega)), w1,
        lo32_small hi32]
    · rw [ld64, ite_eq_left (hd.reg _ (by omega) (by omega) (by omega)),
        k7 _ (ne_of_toNat (by omega)), k6 _ (ne_of_toNat (by omega)),
        k5 _ (ne_of_toNat (by omega)), k4 _ (ne_of_toNat (by omega)), w3]
    · rw [h32 _ (by omega) (by omega) (by omega), g5 _ (by omega) (ne_of_toNat (by omega)), w4,
        lo32_small hf32]
    · rw [h32 _ (by omega) (by omega) (by omega), w5, lo32_small (by rw [BitVec.toNat_ofNat]; omega)]
  refine ⟨m1, m2, m3, m4, m5, m6, m7, e1, e2, e3, e4, e5, e6, e7, hrow, out, ?_, ?_, by rw [w7]; rfl⟩
  · rw [g7 _ (by omega) (ne_of_toNat (by omega)), g6 _ (by omega) (ne_of_toNat (by omega)),
      g5 _ (by omega) (ne_of_toNat (by omega)), g4 _ (by omega) (ne_of_toNat (by omega)),
      g3 _ (by omega) (ne_of_toNat (by omega)), w2]
  · rw [k7 _ (ne_of_toNat (by omega)), w6]

theorem fr_commit_spec {C : Ctx} {X : MlS → W → St σ → Prop}
    (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s : St σ} {S : FrSt} {K : FKey} {h0 fd : W} {g : W → W}
    (h : FrRep C s.mem S) (hs : SlackF S) (hl : K.ents.length ≤ 64)
    (hi32 : K.inst.toNat < 2 ^ 32) (hf32 : K.far.toNat < 2 ^ 32)
    (he : ArgsAt C s.mem (rowF (BitVec.ofNat 64 S.n) + 36) K.ents) (hh : h0 = K.pre)
    (hfd : K.far ≠ 0 → ld32 C s.mem (142807662592 + K.far <<< (5 : Nat) + 16) = some fd)
    (hg : ∀ x ∈ K.ents, ld32 C s.mem (rowV x + 12) = some (g x)) (hfo : HintOk s.ffi relName) :
    wp (Nm.l_fr_commit C (BitVec.ofNat 64 K.ents.length) K.inst K.fm K.far h0)
      (fun w s' => SameF s.ffi s'.ffi ∧
        ((s'.mem = s.mem ∧ w.toNat ∈ S.ids ∧ S.key w = K) ∨
          ((∀ i : W, i.toNat ∈ S.ids → S.key i ≠ K) ∧ w = BitVec.ofNat 64 S.n ∧
            FreshF C s.mem s'.mem S K
              (K.ents.foldl (mstep g) (if K.far = 0 then 0 else fd))))) X s := by
  subst hh
  have eFT : FT.toNat = 68719481280 := rfl
  have eFW : FWP.toNat = 68719477784 := rfl
  have f0 : F0.toNat = 2147483648 := rfl
  have n0 := chain_le h.chain; have n1 := h.n1
  have b0 := h.idx.bits_pos; have b28 := h.idx.bits_le
  have hbh := h.lb.hi; have hbv := h.lb.fw; have hbd := h.two.db
  have hnh := h.lnb.hi; have hnv := h.lnb.fw; have hnd := h.two.dn
  simp only [Apart, eFT] at hbv hbd hnv hnd
  have hin : (BitVec.ofNat 64 S.n).toNat = S.n := by rw [BitVec.toNat_ofNat]; omega
  have hsh : (BitVec.ofNat 64 (64 - S.bits)).toNat = 64 - S.bits := by
    rw [BitVec.toNat_ofNat]; omega
  have hkn : (BitVec.ofNat 64 K.ents.length).toNat = K.ents.length := by
    rw [BitVec.toNat_ofNat]; omega
  refine wp_ev (a := BitVec.ofNat 64 S.n)
    (by show ld64 C s.mem FWP = _; rw [ld64, ite_eq_left h.dom.fw, h.nxt]) ?_
  refine wp_ev (a := S.b) h.idx.base (wp_ev (a := BitVec.ofNat 64 (64 - S.bits)) h.idx.sh
    (wp_ite (fun _ => ?_) (fun hn => absurd (by rw [hsh]; omega) hn)))
  rw [hsh, slot4_shift]
  refine wp_retS (wp_seqS ?_)
  generalize hi : BitVec.ofNat 64 S.n = i at hin he
  generalize hu : K.hash = u
  have hhome : (u >>> (64 - S.bits)).toNat = homeF S.bits K := by rw [homeF, hu]
  show wp (PM.while _ _ [slot4 S.b (K.hash >>> (64 - S.bits)).toNat, rowF i + 36, i, K.hash &&& MF,
    68719476736, BitVec.ofNat 64 K.ents.length, K.inst, K.fm, K.far, K.hash]) _ _ _
  rw [hu, hhome]
  refine wp_probeC (s := s) h.inv K
    (fun j => [slot4 S.b j, rowF i + 36, i, u &&& MF, 68719476736, BitVec.ofNat 64 K.ents.length,
      K.inst, K.fm, K.far, u])
    (fun s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ⟨rfl, rfl⟩
  rintro j o ⟨m', c', f'⟩ ⟨hm, hf⟩ ho hp
  obtain rfl : m' = s.mem := hm
  obtain rfl : f' = s.ffi := hf
  have hj : j < 2 ^ S.bits := h.idx.len ▸ (List.getElem?_eq_some_iff.mp ho).1
  refine ⟨1, rfl, fun e => absurd e (by decide), fun _ => wp_ev (h.idx.rd j o ho) (wp_popS ?_)⟩
  cases o with
  | some x =>
    have hxi := (h.mem x).mp ⟨j, ho⟩
    obtain ⟨x1, x2, x3⟩ := h.id_range hxi
    have hr := h.rows x hxi
    refine wp_seqS (wp_ite (fun e => absurd e (encF_ne x1 x3)) fun _ => wp_pure ?_)
    refine wp_seqI (fun vs s' => ∃ y, vs = [y, slot4 S.b j, rowF i + 36, i, u &&& MF, 68719476736,
      BitVec.ofNat 64 K.ents.length, K.inst, K.fm, K.far, u] ∧
      s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ S.key x ≠ K)
      (wp_ite (fun hlt => ?_) (fun hge => ?_)) ?_
    · have ht : (S.key x).hash &&& MF = u &&& MF := tag_lt (sub_F0 (by omega) x3).2 hlt
      have hy : (encF S.key x ^^^ (u &&& MF)) + F0 = x := encF_xor (by omega) x3 ht
      have hq : ∀ z : W, ((encF S.key x ^^^ (u &&& MF)) + F0) <<< (3 : Nat) + z =
          rowF x + z := fun z => by rw [hy]; rfl
      have hq0 : ((encF S.key x ^^^ (u &&& MF)) + F0) <<< (3 : Nat) = rowF x := by rw [hy]; rfl
      have hres : ((encF S.key x ^^^ (u &&& MF)) + F0) <<< (3 : Nat) >>> (3 : Nat) = x := by
        rw [hq0]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rowF_toNat (by omega)]; omega
      generalize hKx : S.key x = Kx at hr
      refine wp_ev ((congrArg _ hq0).trans hr.inst) (wp_ite (fun e1 => ?_) fun e1 =>
        wp_pure ⟨_, rfl, rfl, rfl, fun e => e1 (by rw [e]; rfl)⟩)
      refine wp_ev ((congrArg _ (hq 20)).trans hr.cnt) (wp_ite (fun e2 => ?_) fun e2 =>
        wp_pure ⟨_, rfl, rfl, rfl, fun e => e2 (by rw [e]; rfl)⟩)
      refine wp_ev ((congrArg _ (hq 16)).trans hr.far) (wp_ite (fun e3 => ?_) fun e3 =>
        wp_pure ⟨_, rfl, rfl, rfl, fun e => e3 (by rw [e]; rfl)⟩)
      refine wp_ev ((congrArg _ (hq 8)).trans hr.fm) (wp_ite (fun e4 => ?_) fun e4 =>
        wp_pure ⟨_, rfl, rfl, rfl, fun e => e4 (by rw [e]; rfl)⟩)
      have e1 : Kx.inst = K.inst := e1
      have e2 : BitVec.ofNat 64 Kx.ents.length = BitVec.ofNat 64 K.ents.length := e2
      have e3 : Kx.far = K.far := e3
      have e4 : Kx.fm = K.fm := e4
      have hll : Kx.ents.length = K.ents.length := by
        have q := congrArg BitVec.toNat e2
        have := hr.len
        rw [hkn, BitVec.toNat_ofNat] at q; omega
      have keyE : Kx = K ↔ Kx.ents = K.ents := by
        refine ⟨fun e => by rw [e], fun e => ?_⟩
        cases Kx; cases K; simp only at e1 e3 e4 e; rw [e1, e3, e4, e]
      refine wp_popS (wp_seqS ?_)
      refine wp_cmp' (f0 := 1) (k := fun x => PM.pure (.norm (x.set 2 (x.getD 2 0 + 4))))
        hr.ents he hll (fun j' a => [off4 Kx.ents.length, a, j',
          ((encF S.key x ^^^ (u &&& MF)) + F0) <<< (3 : Nat), encF S.key x ^^^ (u &&& MF),
          slot4 S.b j, rowF i + 36, i, u &&& MF, 68719476736, BitVec.ofNat 64 K.ents.length, K.inst,
          K.fm, K.far, u]) ?_ ?_ ?_ ?_ (fun e j c => ?_) (fun e j c => ?_)
      · rw [hll, ← shl_off4]; rfl
      · exact fun _ _ _ => rfl
      · intro j a; rw [← hq0]; rfl
      · exact fun _ _ => rfl
      · refine wp_ite (fun e => absurd e (show (1 : W) ≠ 0 by decide)) fun _ => wp_pure ?_
        show SameF _ _ ∧ _
        refine ⟨SameF.refl _, .inl ⟨rfl, ?_, ?_⟩⟩
        · show (((encF S.key x ^^^ (u &&& MF)) + F0) <<< (3 : Nat) >>> (3 : Nat)).toNat ∈ _
          rw [hres]; exact hxi
        · show S.key (((encF S.key x ^^^ (u &&& MF)) + F0) <<< (3 : Nat) >>> (3 : Nat)) = _
          rw [hres, hKx]; exact keyE.mpr e
      · refine wp_ite (fun _ => wp_pure ?_) fun e => absurd rfl e
        exact ⟨_, rfl, rfl, rfl, fun ek => e (keyE.mp ek)⟩
    · refine wp_pure ⟨_, rfl, rfl, rfl, fun hk => hge ?_⟩
      show (encF S.key x ^^^ (u &&& MF)).toNat < _
      rw [encF, hk, hu, tag_eq, low_and_not (sub_F0 (by omega) x3).2]
      exact (sub_F0 (by omega) x3).2
    · rintro _ ⟨m', c2, f'⟩ ⟨y, rfl, hm, hf, hk⟩
      obtain rfl : m' = s.mem := hm
      obtain rfl : f' = s.ffi := hf
      obtain ⟨n1, n2⟩ := slot4_next h.idx hj
      refine wp_ev (a := slot4 S.b (2 ^ S.bits)) h.idx.lim (wp_ite (fun he =>
        wp_ev (a := S.b) h.idx.base (wp_pure ?_)) fun he => wp_pure ?_)
      · exact ⟨congrArg (fun z => [z, rowF i + 36, i, u &&& MF, 68719476736,
          BitVec.ofNat 64 K.ents.length, K.inst, K.fm, K.far, u]) (n1 he), ⟨rfl, rfl⟩, x, rfl, hk⟩
      · exact ⟨congrArg (fun z => [z, rowF i + 36, i, u &&& MF, 68719476736,
          BitVec.ofNat 64 K.ents.length, K.inst, K.fm, K.far, u]) (n2 he), ⟨rfl, rfl⟩, x, rfl, hk⟩
  | none =>
    have hpr := hp fun _ e => nomatch e
    refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun hn => absurd rfl hn)
    -- the depth
    refine wp_popS (wp_seqM (fun vs s' => vs = [if K.far = 0 then 0 else fd, slot4 S.b j,
      rowF i + 36, i, u &&& MF, 68719476736, BitVec.ofNat 64 K.ents.length, K.inst, K.fm, K.far, u] ∧
      s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_)
    · refine wp_ite (fun e => wp_pure ⟨?_, rfl, rfl⟩) fun e => wp_ev (hfd e) (wp_pure ⟨?_, rfl, rfl⟩)
      · rw [ite_eq_left (show K.far = 0 from e)]; rfl
      · rw [ite_eq_right (show ¬ K.far = 0 from e)]; rfl
    rintro _ ⟨m1, c1, f1⟩ ⟨rfl, hm, hf1⟩
    obtain rfl : m1 = s.mem := hm
    obtain rfl : f1 = s.ffi := hf1
    generalize (if K.far = 0 then 0 else fd) = z
    refine wp_seqS (wp_popS ?_)
    show wp (PM.while _ _ ((rowF i + 36 + BitVec.ofNat 64 K.ents.length <<< (2 : Nat)) ::
      (rowF i + 36) :: _)) _ _ _
    rw [slot4_shift, hkn]
    refine wp_max (s := ⟨s.mem, c1, s.ffi⟩) (g := g) (adr := fun x => rowV x + 12) he hg
      (fun q v => [slot4 (rowF i + 36) K.ents.length, q, v, slot4 S.b j, rowF i + 36, i, u &&& MF,
        68719476736, BitVec.ofNat 64 K.ents.length, K.inst, K.fm, K.far, u])
      (k := fun q v x y => PM.popS List.tail (PM.seqS
        (if v < y then PM.pure (.norm [y, slot4 (rowF i + 36) K.ents.length, q, y, slot4 S.b j,
          rowF i + 36, i, u &&& MF, 68719476736, BitVec.ofNat 64 K.ents.length, K.inst, K.fm, K.far, u])
        else PM.pure (.norm [y, slot4 (rowF i + 36) K.ents.length, q, v, slot4 S.b j,
          rowF i + 36, i, u &&& MF, 68719476736, BitVec.ofNat 64 K.ents.length, K.inst, K.fm, K.far, u]))
        fun x => PM.pure (.norm (x.set 2 (x.getD 2 0 + 4)))))
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun q v x st Q X hq => ?_) fun c2 => ?_
    · unfold mstep at hq
      refine wp_popS (wp_seqS (wp_ite (fun hc => ?_) fun hc => ?_))
      · rw [ite_eq_left hc] at hq; exact wp_pure (wp_pure hq)
      · rw [ite_eq_right hc] at hq; exact wp_pure (wp_pure hq)
    generalize K.ents.foldl (mstep g) z = vd
    -- the header
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, e1, e2, e3, e4, e5, e6, e7, hrow, out, c4, c24, c32⟩ :=
      header h.dom hin n0 n1 hl hi32 hf32 he vd
    refine wp_upd (m := m1) e1 (wp_upd (m := m2) e2 (wp_upd (m := m3) e3 (wp_upd (m := m4) e4
      (wp_upd (m := m5) e5 (wp_upd (m := m6) e6 (wp_upd (m := m7) e7 ?_))))))
    have hfsz : 36 + 4 * K.ents.length ≤ 8 * fsize K ∧ fsize K ≤ 37 := by unfold fsize; omega
    have hnx : i + (36 + BitVec.ofNat 64 K.ents.length <<< (2 : Nat) + 7) >>> (3 : Nat) =
        BitVec.ofNat 64 (S.n + fsize K) := by
      have q1 : (36 + BitVec.ofNat 64 K.ents.length <<< (2 : Nat) + 7 : W).toNat =
          36 + 4 * K.ents.length + 7 := by
        have q36 : (36 : W).toNat = 36 := rfl
        have q7 : (7 : W).toNat = 7 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, hkn, Nat.shiftLeft_eq, q36, q7]
        omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, q1, hin,
        BitVec.toNat_ofNat]
      unfold fsize; omega
    show wp (if (2415919040 : W) ≤ i + (36 + BitVec.ofNat 64 K.ents.length <<< (2 : Nat) + 7) >>>
      (3 : Nat) then _ else PM.upd (fun m => st64 C m FWP (i + (36 + BitVec.ofNat 64 K.ents.length <<<
        (2 : Nat) + 7) >>> (3 : Nat))) _) _ _ _
    rw [hnx]
    refine wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_
    have hcap : S.n + fsize K < 2415919040 := by
      have e : (2415919040 : W).toNat = 2415919040 := rfl
      rw [BitVec.le_def, BitVec.toNat_ofNat, e] at hcap; omega
    have hP := h.push (m3 := m7) hcap hs hpr out (by rw [hi]; exact hrow)
    rw [hi, hu] at hP
    obtain ⟨m8, m9, m10, e8, e9, ec, e10, hR, fr⟩ := hP
    refine wp_upd (m := m8) e8 (wp_upd (m := m9) e9 (wp_ev ec (wp_upd (m := m10) e10 ?_)))
    refine wp_fullF (st := ⟨m10, c2, s.ffi⟩) hX hR hs hfo fun m11 c11 f11 hf11 hS' hfr => ?_
    have r0 := rowF_toNat (i := i) (by omega)
    have r4 : (rowF i + 4).toNat = 8 * S.n + 4 := by rw [← hin, ← r0]; exact addK _ 4 (by omega)
    have r24 : (rowF i + 24).toNat = 8 * S.n + 24 := by
      rw [← hin, ← r0]; exact addK _ 24 (by omega)
    have r32 : (rowF i + 32).toNat = 8 * S.n + 32 := by
      rw [← hin, ← r0]; exact addK _ 32 (by omega)
    have a4 := align8_toNat (rowF i + 4); have a32 := align8_toNat (rowF i + 32)
    have low : ∀ a : W, a.toNat < 2 ^ 35 → m11 a = m7 a := fun a b1 => by
      have hna : ¬ IxOwnF S a := by simp only [IxOwnF, FTn]; omega
      exact (hfr a hna).trans (fr a hna (ne_of_toNat (by omega)))
    have fin : FreshF C s.mem m11 S K vd := by
      unfold FreshF; rw [hi]
      refine ⟨by rw [← hi]; exact hS', ?_, ?_, ?_, fun a b1 b2 b3 =>
        ((hfr a b1).trans (fr a b1 b2)).trans (out a b3)⟩
      · exact (ld32_congr (by omega) (low _ (by omega))).trans c4
      · rw [low _ (by omega), c24]
      · exact (ld32_congr (by omega) (low _ (by omega))).trans c32
    have hnone : OA.get S.key (homeF S.bits) S.slots K = none := by rw [OA.get, hpr]
    have habs := (OA.get_none_iff h.inv).mp hnone
    have hno : ∀ x : W, x.toNat ∈ S.ids → S.key x ≠ K := fun x hx => by
      obtain ⟨j', hj'⟩ := (h.mem x).mpr hx
      exact habs j' x hj'
    exact ⟨⟨hf11, .inr ⟨hno, rfl, fin⟩⟩, ⟨hf11, .inr ⟨hno, rfl, fin⟩⟩⟩

end ConPanqueque.Lift.Frames

#print axioms ConPanqueque.Lift.Frames.fr_commit_spec
