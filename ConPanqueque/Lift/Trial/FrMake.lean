import ConPanqueque.Lift.Trial.FrCopy

/-!
# Trial: the frame of a node

`Mach.scratch`: writes above the last frame keep the machine.  **`fr_make_slow0_wp`**: the frame trimmed by a mask word,
without a new binding, is `internF` of the trimmed slots.
-/

namespace NM.L2

theorem selE_all : ∀ (w s t : Nat) (es : List Nat), t &&& s = s → es.length ≤ popBelow s w → selE w s t es = es
  | 0, s, t, es, _, hl => by
    have : es = [] := List.length_eq_zero_iff.mp (by simp [popBelow] at hl; simp [hl])
    subst this; rfl
  | w + 1, s, t, [], _, _ => rfl
  | w + 1, s, t, e :: es, h, hl => by
    have hh : t / 2 &&& s / 2 = s / 2 := by rw [← Nat.and_div_two, h]
    rw [popBelow, List.length_cons] at hl
    have hb : t % 2 * (s % 2) = s % 2 := by
      have h1 := and_split t s
      rw [h, hh] at h1; omega
    rw [selE]
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · rw [ite_eq_right (by omega)]
      exact selE_all w _ _ _ hh (by rw [List.length_cons]; omega)
    · rw [hs] at hb
      rw [ite_eq_left hs, ite_eq_left (by omega), selE_all w _ _ es hh (by omega)]; rfl

theorem selE_and : ∀ (w s t : Nat) (es : List Nat), selE w s (t &&& s) es = selE w s t es
  | 0, _, _, _ => rfl
  | w + 1, s, t, [] => rfl
  | w + 1, s, t, e :: es => by
    have h1 := and_split t s
    have h2 : (t &&& s) / 2 = t / 2 &&& s / 2 := Nat.and_div_two
    rw [selE, selE, h2, selE_and w _ _ es, selE_and w _ _ (e :: es)]
    split
    · rename_i hs
      have : (t &&& s) % 2 = t % 2 := by
        rw [hs] at h1; have := Nat.mod_lt t (show 0 < 2 by decide); omega
      rw [this]
    · rfl

theorem selE_more : ∀ (w s t : Nat) (es : List Nat), s < 2 ^ w → selE (w + 1) s t es = selE w s t es
  | w, s, t, [], _ => by rw [selE_nil, selE_nil]
  | 0, s, t, e :: es, h => by
    obtain rfl : s = 0 := by simpa using h
    rw [selE_zero]; rfl
  | w + 1, s, t, e :: es, h => by
    have h2 : s / 2 < 2 ^ w := by rw [Nat.pow_succ] at h; omega
    rw [selE, selE_more w _ _ es h2, selE_more w _ _ (e :: es) h2]; rfl

theorem ents_len (slots : List Nat) : (fPack slots).entries.length = popBelow (fPack slots).low 64 := by
  show ((slots.take 63).filter (· ≠ 0)).length = popBelow (maskLow (slots.take 63)) 64
  rw [popBelow_maskLow, List.take_of_length_le (i := 64) (by rw [List.length_take]; omega)]

theorem popBelow_63 (x : Nat) (h : x < 2 ^ 63) : popBelow x 63 = popBelow x 64 := by
  have := popBelow_mod 63 64 x (by decide)
  rwa [Nat.mod_eq_of_lt h, eq_comm] at this

end NM.L2

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat ne_of_toNat relName)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames
open NM.L2 (FRec FW FCell FRep FarOK internF fTrimW trimGoI trimGoI_mem trimGoI_noTrail selE Mask.ofWord fPack fPack_word_lt
  FPk.word_low fPack_low_lt)

variable {σ : Type}

theorem zand (x : W) : (0 : W) &&& x = 0 := BitVec.zero_and
theorem orz (x : W) : x ||| (0 : W) = x := BitVec.or_zero
theorem zor (x : W) : (0 : W) ||| x = x := BitVec.zero_or

theorem and_ovf (m : W) : (m &&& 9223372036854775808 = 0) ↔ ¬ 2 ^ 63 ≤ m.toNat := by
  have e : (9223372036854775808 : W).toNat = 2 ^ 63 := rfl
  have hl := m.isLt
  have key : (m &&& 9223372036854775808).toNat = m.toNat &&& 2 ^ 63 := by rw [BitVec.toNat_and, e]
  by_cases h : 2 ^ 63 ≤ m.toNat
  · have ht : m.toNat.testBit 63 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hl
    refine ⟨fun e0 => ?_, fun hn => absurd h hn⟩
    rw [e0] at key
    have := congrArg (fun n => Nat.testBit n 63) key
    simp only [Nat.testBit_and, ht, Nat.testBit_two_pow_self, Bool.and_true] at this
    exact absurd this (by decide)
  · have ht : m.toNat.testBit 63 = false := Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)
    refine ⟨fun _ => h, fun _ => BitVec.eq_of_toNat_eq ?_⟩
    rw [key]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : 63 = i
    · subst hi; rw [ht]; rfl
    · simp [hi]

theorem and_low (m : W) : (m &&& 9223372036854775807).toNat = m.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (9223372036854775807 : W).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem or_ovf {x : W} (h : x.toNat < 2 ^ 63) : (9223372036854775808 ||| x).toNat = x.toNat + 2 ^ 63 := by
  have e : (9223372036854775808 : W).toNat = 2 ^ 63 * 1 := rfl
  rw [BitVec.toNat_or, e, ← Nat.two_pow_add_eq_or_of_lt h 1]; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {I : IdMap} {S : ValSt} {F : FrSt}
  {cells : Array FCell} {nn : Nat} {fs : NM.L2.State} {ty : Gh}

/-- **Writes above the last frame keep the machine.** -/
theorem Mach.scratch {m m' : W → W} (h : Mach C m I S F cells nn fs ty)
    (hm : ∀ a, (a.toNat < 8 * F.n ∨ 2 ^ 34 + 2 ^ 31 ≤ a.toNat) → m' a = m a) : Mach C m' I S F cells nn fs ty := by
  have n1 := h.st.fra.n1
  have n0 := chain_le h.st.fra.chain
  have low : ∀ a, ¬ (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) → m' a = m a := fun a ha => hm a (by omega)
  have hl1 := h.st.fra.lb.hi; have hl2 := h.st.fra.lnb.hi
  have eFWP : FWP.toNat = 68719477784 := rfl
  have eFT : FT.toNat = 68719481280 := rfl
  have hpc : 2 ^ F.bits ≤ 2 ^ F.cap := Nat.pow_le_pow_right (by decide) h.st.fra.two.le
  have hbf := h.st.fra.idx.fits; have hba := h.st.fra.idx.al
  have hold : ∀ i ∈ F.ids, i + fsize (F.key (BitVec.ofNat 64 i)) ≤ F.n := fun i hi => (chain_mem h.st.fra.chain hi).2
  refine { h with
    st := { h.st with
      val := h.st.val.frame fun a ha => low a fun q => h.st.sep a ha (.inl q)
      fra := { h.st.fra with
        two := h.st.fra.two.frame (fun a a1 a2 _ => low a (by omega)) (fun a a1 a2 => low a (by omega))
          (fun a a1 a2 => low a (by omega))
        idx := h.st.fra.idx.frame (low _ (by decide)) (low _ (by decide)) (low _ (by decide)) fun j hj => low _ ?_
        nxt := (low FWP (by decide)).trans h.st.fra.nxt
        cnt := (low _ (by decide)).trans h.st.fra.cnt
        rows := fun i hi => ?_ } }
    memo := h.memo.frame (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun a ha => low a fun q => WF.notM (.inl q) ha)
      fun f hf o ho => ?_
    org := h.org.frame (.refl _ _) rfl (Nat.le_refl _) rfl fun v h0 h1 => by
      obtain ⟨a1, a2, a3, a4⟩ := h.st.aux h0 h1
      exact low _ (by omega)
    col := h.col.frame h.st (fun _ _ => rfl) fun a ha => low a (by omega)
    pool := h.pool.frame h.st.val.sp1 fun a a1 a2 => low a (by omega)
    dep := h.dep.frame h.st (.refl _ _) rfl rfl fun a ha => by
      rcases ha with ha | ⟨f, hf, rfl⟩ | ha
      · exact low a (by omega)
      · obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf
        obtain ⟨r0, -, -⟩ := h.st.fw_al hf
        exact hm _ (by omega)
      · unfold AreaFC at ha; exact low a (by omega) }
  · have q1 := align8_toNat (slot4 F.b j)
    have q2 := slot4_toNat hbf (Nat.le_of_lt hj)
    omega
  · obtain ⟨i1, i2, i3⟩ := h.st.fra.id_range hi
    have hfd : 36 + 4 * (F.key i).ents.length ≤ 8 * fsize (F.key i) := by unfold fsize; omega
    refine (h.st.fra.rows i hi).frame i3 (fun a a1 a2 => hm a (by omega))
      fun a a1 a2 a3 => ld32_congr a1 (hm _ ?_)
    rw [align8_toNat]; omega
  · obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id hf
    have q := h.st.cell_in hf ho
    have := Off.nat ho
    exact ld32_congr (h.cells.al f hf o ho) (hm _ (by rw [align8_toNat, q.1]; omega))


/-- **`fr_make_slow` without a new binding**: the frame trimmed by a mask word. -/
theorem fr_make_slow0_wp {s : St σ} (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (h : Mach C s.mem I S F cells nn fs ty)
    (hfar : FarRep C s.mem I fs.vals.size cells) (hh : HintOk s.ffi relName)
    {f : Nat} {fr : FRec} (hf : fs.frames[f]? = some fr) (m lp : W) :
    wp (Nm.l_fr_make_slow C (I.F f) m lp 0 0) (fun x s' => SameF s.ffi s'.ffi ∧ ∃ f' fs' I' F',
      internF ⟨if lp ≠ 0 then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord m.toNat) 0 fr.slots⟩ fs = .ok (f', fs') ∧
        x = I'.F f' ∧ IdExt I I' fs ∧ I'.V = I.V ∧ Mach C s'.mem I' S F' cells nn fs' ty ∧
        ∀ a, ¬ AreaS a → s'.mem a = s.mem a) X s := by
  obtain ⟨w, hw, hrow⟩ := h.row hf
  obtain ⟨-, i1, i2, i3⟩ := h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1
  have hok := h.st.ff.ok f fr hf
  have hz := hw.far_zero h.st.ff.far
  have htr := hw.trim h.st.ff.far hok.canon m.toNat (decide (lp ≠ 0))
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have r0 : (rowF (I.F f)).toNat = 8 * (I.F f).toNat := rowF_toNat (by omega)
  have hmask : (BitVec.ofNat 64 w.mask).toNat = w.mask := by
    rw [BitVec.toNat_ofNat, w2, Nat.mod_eq_of_lt (fPack_word_lt _)]
  unfold Nm.l_fr_make_slow
  show wp (Nm.s_fr_make_slow C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_fr_make_slow]
  have hfm : ld64 C s.mem (I.F f <<< (3 : Nat) + 8) = some (BitVec.ofNat 64 w.mask) := hrow.fm
  have hinst : ld32 C s.mem (I.F f <<< (3 : Nat)) = some (nw w.inst) := hrow.inst
  have hfarw : ld32 C s.mem (I.F f <<< (3 : Nat) + 16) = some (nw w.far) := hrow.far
  have hcnt : ld32 C s.mem (I.F f <<< (3 : Nat) + 20) = some (BitVec.ofNat 64 w.ents.length) := by
    have := hrow.cnt; simp only [fkey, List.length_map] at this; exact this
  have hents : ArgsAt C s.mem (I.F f <<< (3 : Nat) + 36) (w.ents.map I.V) := hrow.ents
  have hel : w.ents.length ≤ 64 := by have := hrow.len; simp only [fkey, List.length_map] at this; exact this
  have hfl : w.far < 2 ^ 32 := by have := h.st.ff.csz; omega
  generalize hK : fTrimW m.toNat (decide (lp ≠ 0)) w = K at htr
  refine wp_ev (a := BitVec.ofNat 64 w.mask) hfm ?_
  refine wp_retS ?_
  -- the instance
  refine wp_seqM (fun vs s' => s = s' ∧ vs = [nw K.inst, BitVec.ofNat 64 w.mask,
    I.F f <<< (3 : Nat), I.F f, m, lp, 0, 0]) (wp_ite (fun e => wp_pure ⟨rfl, by subst e hK; rfl⟩) fun e =>
    wp_ev (a := nw w.inst) (by exact hinst) (wp_pure ⟨rfl, by
      have : decide (lp ≠ 0) = true := decide_eq_true e
      subst hK; rw [this]; rfl⟩)) ?_
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun e => absurd rfl e))
  -- the far list and the overflow bit
  have hWf : K.far = if 2 ^ 63 ≤ m.toNat then w.far else 0 := by subst hK; rfl
  have hWm : K.mask = (m.toNat % 2 ^ 63 &&& w.mask % 2 ^ 63) +
      (if 2 ^ 63 ≤ m.toNat ∧ w.far ≠ 0 then 2 ^ 63 else 0) := by subst hK; rfl
  refine wp_popS (wp_seqM (fun vs s' => s = s' ∧ vs = [if 2 ^ 63 ≤ m.toNat ∧ w.far ≠ 0 then 9223372036854775808 else 0,
    nw K.far, 0, nw K.inst, BitVec.ofNat 64 w.mask, I.F f <<< (3 : Nat), I.F f, m, lp, 0, 0]) ?_ ?_)
  · refine wp_ite (fun e => wp_pure ⟨rfl, ?_⟩) fun e => ?_
    · have e := (and_ovf m).mp e
      rw [hWf, ite_eq_right e, ite_eq_right (fun h => e h.1)]; rfl
    · have e : 2 ^ 63 ≤ m.toNat := Decidable.byContradiction fun hn => e ((and_ovf m).mpr hn)
      rw [hWf, ite_eq_left e]
      refine wp_ev (a := nw w.far) (by exact hfarw) (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun e => absurd rfl e))
      refine wp_ite (fun e0 => wp_pure ⟨rfl, ?_⟩) fun e0 => wp_pure ⟨rfl, ?_⟩
      · have : w.far = 0 := nw_inj hfl (by decide) e0
        rw [ite_eq_right (fun h => h.2 this)]
      · have : w.far ≠ 0 := fun h => e0 (by rw [h]; rfl)
        rw [ite_eq_left ⟨e, this⟩]; rfl
  rintro vs s' ⟨rfl, rfl⟩
  generalize hov : (if 2 ^ 63 ≤ m.toNat ∧ w.far ≠ 0 then (9223372036854775808 : W) else 0) = ov
  -- no new binding
  refine wp_popS (wp_seqM (fun vs s' => s = s' ∧ vs = [0, m &&& 9223372036854775807, ov, nw K.far, 0, nw K.inst,
    BitVec.ofNat 64 w.mask, I.F f <<< (3 : Nat), I.F f, m, lp, 0, 0]) (wp_ite (fun _ => wp_pure ⟨rfl, ?_⟩)
      fun e => absurd (zand _) e) ?_)
  · simp only [List.getD_cons_zero, List.getD_cons_succ, zand]
  rintro vs s' ⟨rfl, rfl⟩
  refine wp_ite (fun _ => ?_) fun hn => absurd (show (0 : W).toNat < 64 by decide) hn
  refine wp_ite (fun _ => ?_) fun hn => absurd (show (0 : W).toNat < 64 by decide) hn
  have hD := h.st.fra.dom
  have n1 := h.st.fra.n1
  have n0 := chain_le h.st.fra.chain
  have f0 : F0.toNat = 2147483648 := rfl
  have hn : (BitVec.ofNat 64 F.n).toNat = F.n := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev (a := BitVec.ofNat 64 F.n)
    (by show ld64 C _ FWP = _; rw [ld64, ite_eq_left hD.fw, h.st.fra.nxt]) (wp_popS ?_)
  have hlowm := and_low m
  have hlows := and_low (BitVec.ofNat 64 w.mask)
  rw [hmask] at hlows
  have hlow : w.mask % 2 ^ 63 = (fPack fr.slots).low := by rw [w2]; exact FPk.word_low (fPack_low_lt _)
  -- the mask word and the start of the hash
  have htk : ((m &&& 9223372036854775807) >>> (0 : W).toNat &&& (BitVec.ofNat 64 w.mask &&& 9223372036854775807)) =
      (m &&& 9223372036854775807) &&& (BitVec.ofNat 64 w.mask &&& 9223372036854775807) := by
    rw [show (0 : W).toNat = 0 from rfl, BitVec.ushiftRight_zero]
  generalize hTK : (m &&& 9223372036854775807) &&& (BitVec.ofNat 64 w.mask &&& 9223372036854775807) = TK at htk
  generalize hSM : BitVec.ofNat 64 w.mask &&& 9223372036854775807 = SM at htk hTK hlows
  have hTKn : TK.toNat = m.toNat % 2 ^ 63 &&& w.mask % 2 ^ 63 := by rw [← hTK, BitVec.toNat_and, hlowm, hlows]
  have hTKlt : TK.toNat < 2 ^ 63 := by
    rw [hTKn]; exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (Nat.two_pow_pos 63))
  have hFM : ov ||| TK <<< (0 : W).toNat ||| 0 = BitVec.ofNat 64 K.mask := by
    rw [show (0 : W).toNat = 0 from rfl, BitVec.shiftLeft_zero, orz]
    apply BitVec.eq_of_toNat_eq
    rw [hWm, ← hTKn, ← hov]
    split
    · rw [or_ovf hTKlt, BitVec.toNat_ofNat]; omega
    · rw [zor, BitVec.toNat_ofNat]; omega
  let H0 : W := (BitVec.ofNat 64 K.mask ^^^ nw K.inst <<< (32 : Nat) ^^^ nw K.far) * 11400714819323198485
  let d : W := BitVec.ofNat 64 F.n <<< (3 : Nat) + 36
  let R : List W := [0, m &&& 9223372036854775807, ov, nw K.far, 0, nw K.inst,
    BitVec.ofNat 64 w.mask, I.F f <<< (3 : Nat), I.F f, m, lp, 0, 0]
  refine wp_seqM (fun vs s' => s = s' ∧ vs = d :: d :: H0 :: BitVec.ofNat 64 K.mask :: TK :: SM :: R)
    (wp_ite (fun _ => wp_pure ⟨rfl, ?_⟩) fun e => absurd rfl e) ?_
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hSM, htk, hFM]; rfl
  rintro vs s' ⟨rfl, rfl⟩
  -- the copy
  have r8 : (rowF (BitVec.ofNat 64 F.n)).toNat = 8 * F.n := by
    rw [rowF_toNat (by omega), hn]
  have hd : d.toNat = 8 * F.n + 36 := by
    show (rowF (BitVec.ofNat 64 F.n) + 36).toNat = _
    rw [← r8]; exact addK _ 36 (by omega)
  have p36 : (I.F f <<< (3 : Nat) + 36).toNat = 8 * (I.F f).toNat + 36 := by
    show (rowF (I.F f) + 36).toNat = _; rw [← r0]; exact addK _ 36 (by omega)
  have hrowN : (I.F f).toNat + fsize (F.key (I.F f)) ≤ F.n := by
    have := (chain_mem h.st.fra.chain (h.st.fr_id (Array.getElem?_eq_some_iff.mp hf).1).1).2
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hKe : K.ents = selE 64 SM.toNat TK.toNat w.ents := by
    have h1 : SM.toNat < 2 ^ 63 := by rw [hlows]; exact Nat.mod_lt _ (Nat.two_pow_pos 63)
    rw [NM.L2.selE_more 63 _ _ _ h1, hTKn, hlows, NM.L2.selE_and]; subst hK; rfl
  have hcn : w.ents.length = NM.L2.popBelow SM.toNat 64 := by rw [w3, NM.L2.ents_len, hlows, hlow]
  have hKslot : ∀ x ∈ K.ents, x ≠ 0 ∧ x < fs.vals.size := fun x hx => by
    rw [htr.2.2.1] at hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    have hx0 : x ≠ 0 := by simpa using hx2
    exact ⟨hx0, hok.slots x ((trimGoI_mem (List.mem_of_mem_take hx1)).resolve_left hx0)⟩
  have hwslot : ∀ x ∈ w.ents, lo32 (I.V x) = I.V x := fun x hx =>
    hents.lo _ (List.mem_map_of_mem hx)
  have hKl : K.ents.length ≤ 64 := by
    rw [htr.2.2.1, NM.L2.ents_len]; exact NM.L2.popBelow_le 64 _
  have hc0 : Copied C s.mem s.mem d 64 [] :=
    ⟨⟨by omega, by simp only [List.length_nil]; omega, fun j x hx => by simp at hx⟩, fun _ _ => rfl⟩
  have hdd : ∀ j, j < 64 → C.dom (align8 (slot4 d j)) = true := fun j hj => by
    have q := align8_toNat (slot4 d j)
    have q2 : (slot4 d j).toNat = d.toNat + 4 * j := by
      simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact hD.reg _ (by omega) (by omega) (by omega)
  have hfd36 : 36 + 4 * w.ents.length ≤ 8 * fsize (F.key (I.F f)) := by
    obtain ⟨w', hw', hk'⟩ := h.st.ff.row f fr hf
    have : w' = w := NM.L2.FRep.det h.st.ff.far hw' ⟨w1, w2, w3, w4, w5⟩
    subst this
    rw [hk']; unfold fsize fkey; simp only [List.length_map]; omega
  have hd0 : slot4 d ([] : List W).length = d := slot4_zero d
  refine wp_popS (wp_seqM (fun vs s' => SameF s.ffi s'.ffi ∧ Copied C s.mem s'.mem d 64 (K.ents.map I.V) ∧
    ∃ q tk sm, vs = q :: d :: slot4 d (K.ents.map I.V).length :: (K.ents.map I.V).foldl hstep H0 ::
      BitVec.ofNat 64 K.mask :: tk :: sm :: R) ?_ ?_)
  · refine wp_ite (fun e => ?_) fun e => ?_
    · have e : TK = SM := e
      have hall : K.ents = w.ents := by
        rw [hKe, e]; exact NM.L2.selE_all 64 _ _ _ (Nat.and_self _) (Nat.le_of_eq hcn)
      rw [hall]
      refine wp_ev (a := BitVec.ofNat 64 w.ents.length) (by exact hcnt) (wp_popS ?_)
      have hsl : (I.F f <<< (3 : Nat) + 36 + BitVec.ofNat 64 w.ents.length <<< (2 : Nat)) =
          slot4 (I.F f <<< (3 : Nat) + 36) (w.ents.map I.V).length := by rw [shl_off4, List.length_map]; rfl
      have key := wp_copyH (X := X) (h0 := H0) (N := 64) hc0 hents (fun x hx => hents.lo x hx)
        (by simp only [List.length_nil, List.length_map]; omega) (by omega) hdd
        (by rw [List.length_map]; omega)
        (cond := fun x1 x2 => some (if x1.getD 1 0 < x1.getD 0 0 then 1 else 0))
        (body := fun x => PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 1 0)) fun v =>
          PM.upd (fun x_1 => st32 C x_1 (x.getD 3 0) v) (PM.pure (SR.norm
            (((x.set 4 ((x.getD 4 0 ^^^ v) * 14029467366897019727)).set 3 (x.getD 3 0 + 4)).set 1 (x.getD 1 0 + 4)))))
        (fun q e h => slot4 (I.F f <<< (3 : Nat) + 36) (w.ents.map I.V).length :: q :: d :: e :: h ::
          BitVec.ofNat 64 K.mask :: TK :: SM :: R) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
        (Q := popQ List.tail (normQ fun vs s' => SameF s.ffi s'.ffi ∧ Copied C s.mem s'.mem d 64 (w.ents.map I.V) ∧
          ∃ q tk sm, vs = q :: d :: slot4 d (w.ents.map I.V).length :: (w.ents.map I.V).foldl hstep H0 ::
            BitVec.ofNat 64 K.mask :: tk :: sm :: R))
        (fun m' c hcp => ⟨SameF.refl _, hcp, _, _, _, rfl⟩)
      rw [← hsl, hd0] at key
      exact key
    · have hsub : NM.L2.SubB TK.toNat SM.toNat := by
        show TK.toNat &&& SM.toNat = TK.toNat
        rw [hTKn, hlows, Nat.and_assoc, Nat.and_self]
      rw [hKe]
      have hloc : (I.F f <<< (3 : Nat) + 36) :: d :: d :: H0 :: BitVec.ofNat 64 K.mask :: TK :: SM :: R =
          (fun q e h t u => q :: d :: e :: h :: BitVec.ofNat 64 K.mask :: t :: u :: R) (I.F f <<< (3 : Nat) + 36)
            (slot4 d ([] : List W).length) (([] : List W).foldl hstep H0) TK SM := by rw [hd0]; rfl
      show wp (PM.while _ _ ((I.F f <<< (3 : Nat) + 36) :: d :: d :: H0 :: BitVec.ofNat 64 K.mask :: TK :: SM :: R)) _ _ _
      rw [hloc]
      refine wp_sel (X := X) (h0 := H0) (N := 64) (V := I.V) hc0 hents hwslot
        (by rw [← hKe]; simp only [List.length_nil]; omega) (by omega) hsub hcn hdd (by omega)
        (fun q e h t u => q :: d :: e :: h :: BitVec.ofNat 64 K.mask :: t :: u :: R)
        (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun m' c q u hcp => ⟨SameF.refl _, hcp, _, _, _, rfl⟩)
  rintro vs ⟨m', c', f'⟩ ⟨hsf, hcp, q, tk', sm', rfl⟩
  have hcp : Copied C s.mem m' d 64 (K.ents.map I.V) := hcp
  have hM' : Mach C m' I S F cells nn fs ty := h.scratch fun a ha => hcp.same a (by omega)
  have hlenq : (slot4 d (K.ents.map I.V).length - d) >>> (2 : Nat) = BitVec.ofNat 64 K.ents.length := by
    apply BitVec.eq_of_toNat_eq
    have q2 : (slot4 d (K.ents.map I.V).length).toNat = d.toNat + 4 * K.ents.length := by
      simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat, List.length_map]; omega
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, q2, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hKfar : K.far ≠ 0 → ∃ fd, ld32 C m' (142807662592 + nw K.far <<< (5 : Nat) + 16) = some fd := fun hne => by
    have hKc : K.far < cells.size := htr.2.2.2.1
    obtain ⟨x, hx⟩ := NM.L2.get_of_lt hKc
    obtain ⟨vd, hvd⟩ := (hfar.row K.far x (Nat.pos_of_ne_zero hne) hx).vd
    have hsz := hfar.sz
    have q0 := rowC_toNat (c := K.far) (by omega)
    have q16 : (rowC K.far + 16).toNat = 142807662592 + 32 * K.far + 16 := by rw [← q0]; exact addK _ 16 (by omega)
    have q8 := align8_toNat (rowC K.far + 16)
    have e1 : ld32 C m' (rowC K.far + 16) = ld32 C s.mem (rowC K.far + 16) :=
      ld32_congr (by omega) (hcp.same _ (.inr (by omega)))
    exact ⟨vd, e1.trans hvd⟩
  have hvdw : ∀ x ∈ K.ents, ld32 C m' (rowV (I.V x) + 12) = some ((ld32 C m' (rowV (I.V x) + 12)).getD 0) := fun x hx => by
    obtain ⟨x0, x1⟩ := hKslot x hx
    have v1 := h.st.vf.ids.V_lo x (Nat.pos_of_ne_zero x0) x1
    have v2 := h.st.vf.ids.V_hi x (Nat.pos_of_ne_zero x0) x1
    have q0 : (rowV (I.V x)).toNat = 32 * (I.V x).toNat := by
      simp only [rowV, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have q12 : (rowV (I.V x) + 12).toNat = 32 * (I.V x).toNat + 12 := by rw [← q0]; exact addK _ 12 (by omega)
    have q8 := align8_toNat (rowV (I.V x) + 12)
    rw [ld32_eq C _ (by omega), ite_eq_left (h.st.val.dom.lo _ (by omega) (by omega) (by omega))]; rfl
  have hfr' : FrOK fs.vals.size ⟨if decide (lp ≠ 0) then fr.inst else 0, trimGoI (NM.L2.Mask.ofWord m.toNat) 0 fr.slots⟩ := by
    refine ⟨trimGoI_noTrail _ _ _, fun x hx => ?_, ?_⟩
    · rcases trimGoI_mem hx with rfl | hx
      · exact h.st.vpos
      · exact hok.slots x hx
    · show (if _ then _ else _) < _
      split
      · exact hok.inst
      · decide
  obtain ⟨fd, hfd⟩ : ∃ fd, nw K.far ≠ 0 → ld32 C m' (142807662592 + nw K.far <<< (5 : Nat) + 16) = some fd := by
    by_cases h0 : K.far = 0
    · exact ⟨0, fun hn => absurd (by rw [h0]; rfl) hn⟩
    · obtain ⟨fd, hfd⟩ := hKfar h0; exact ⟨fd, fun _ => hfd⟩
  have key := fr_commit_mach (s := St.dec ⟨m', c', f'⟩) (g := fun a => (ld32 C m' (rowV a + 12)).getD 0) hX hM' htr hfr'
    hcp.at_ hfd hvdw (hh.same hsf)
  show wp (PM.call (Nm.l_fr_commit C ((slot4 d (K.ents.map I.V).length - d) >>> (2 : Nat)) (nw K.inst)
    (BitVec.ofNat 64 K.mask) (nw K.far) ((K.ents.map I.V).foldl hstep H0)) _ _) _ _ _
  rw [hlenq]
  refine wp_call (key.imp ?_ fun _ _ _ x => wp_throw x)
  rintro x s' ⟨e1, f1, fs', I', F', e2, e3, e4, e5, e6, e7⟩
  simp only [decide_eq_true_eq] at e2
  refine wp_pure ⟨hsf.trans e1, f1, fs', I', F', e2, e3, e4, e5, e6, fun a ha => (e7 a ha).trans (hcp.same a ?_)⟩
  have : ¬ (2 ^ 34 ≤ a.toNat ∧ a.toNat < 2 ^ 34 + 2 ^ 31) := fun q => ha (.inr (.inl (.inl q)))
  omega

end
end ConPanqueque.Lift.Stores

#print axioms ConPanqueque.Lift.Stores.fr_make_slow0_wp
