import ConPanqueque.Lift.Trial.BigTrim

/-!
# Trial: `itab_grow` for a table with a limit of its own

The index of the names is filled up to three quarters; its caller sets the limit again after each growth.
-/

namespace ConPanqueque.Lift.T8
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial ConPanqueque.Lift.Memo
open ConPanqueque.Lift.T64 (load_take_succ load_take_le load_zero)

variable {σ : Type}

/-! ### Slots -/

/-- **`itab_grow` keeps the set**, whatever its limit was: `vm` is the memory but for the limit. -/
theorem itab_grow_lim {C : Ctx} {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    {s : St σ} {d p b nb : W} {cap ib bits : Nat} {slots : List (Option W)}
    (hL : Lay C d p cap) {vm : W → W} (h : Rep C vm d p cap ib b nb bits slots)
    (hv : ∀ a : W, a ≠ d + 32 → s.mem a = vm a) (hload : OA.load slots ≤ 2 ^ bits) (hf : DropOk s.ffi relName) :
    wp (Nm.l_itab_grow C d) (fun _ s' => SameF s.ffi s'.ffi ∧
      (∃ sl, Rep C s'.mem d p cap ib nb b (bits + 1) sl ∧ OA.load sl = OA.load slots ∧
        ∀ x, (∃ j : Nat, sl[j]? = some (some x)) ↔ ∃ j : Nat, slots[j]? = some (some x)) ∧
      ∀ a, ¬ Own d p cap a → s'.mem a = s.mem a) X s := by
  have h2 := h.lo; have h3 := h.il; have hc := h.le; have h28 := hL.cap_le
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  obtain ⟨p1, p2, p3⟩ := h.pows
  have p8 : 2 ^ 3 ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) (by omega)
  have hap := hL.ap; have hda := hL.d_al; have hdf := hL.d_fits; have hpf := hL.fits
  simp only [Apart] at hap
  have h1w : (1 : W).toNat = 1 := rfl
  have h4w : (3 : W).toNat = 3 := rfl
  have hbits : (BitVec.ofNat 64 bits + 1).toNat = bits + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1w]; omega
  have hk : ∀ k : Nat, k < 64 → k ≠ 32 → s.mem (d + BitVec.ofNat 64 k) = vm (d + BitVec.ofNat 64 k) := fun k k1 k2 => hv _ fun e => by
    have a := congrArg BitVec.toNat e
    rw [addK d k (by omega), show d + 32 = d + BitVec.ofNat 64 32 from rfl, addK d 32 (by omega)] at a; omega
  have h0' : s.mem d = vm d := by have := hk 0 (by decide) (by decide); rwa [show d + BitVec.ofNat 64 0 = d from BitVec.add_zero d] at this
  have e6 : s.mem (d + 48) >>> (8 : Nat) = BitVec.ofNat 64 cap := by
    have k : ∀ i, i < 29 → ∀ c, c < 29 →
        (BitVec.ofNat 64 i ||| BitVec.ofNat 64 c <<< (8 : Nat)) >>> (8 : Nat) = BitVec.ofNat 64 c := by
      decide
    rw [show s.mem (d + 48) = _ from hk 48 (by decide) (by decide), show vm (d + BitVec.ofNat 64 48) = _ from h.desc.d6]; exact k ib (by omega) cap (by omega)
  have rd := fun (m : W → W) (k : Nat) h1 h2 => hL.rd m (k := k) h1 h2
  have D : ∀ k : Nat, k % 8 = 0 → k < 64 → C.dom (d + BitVec.ofNat 64 k) = true := fun k k1 k2 => by
    have := addK d k (by omega); exact hL.d_dom _ (by omega) (by omega) (by omega)
  have D0 : C.dom d = true := hL.d_dom _ (by omega) (by omega) (by omega)
  show wp (Nm.s_itab_grow C d).1 _ _ _
  dsimp only [Nm.s_itab_grow]
  refine wp_ev (rd _ 56 (by decide) (by decide)) (wp_ev (rd _ 48 (by decide) (by decide)) ?_)
  rw [show s.mem (d + BitVec.ofNat 64 56) = BitVec.ofNat 64 bits from (hk 56 (by decide) (by decide)).trans h.desc.d7,
    show s.mem (d + BitVec.ofNat 64 48) >>> (8 : Nat) = BitVec.ofNat 64 cap from e6]
  refine wp_ite (fun _ => wp_throw (hX _)) fun hle => ?_
  have hlt : bits + 1 ≤ cap := by
    have := hle; rw [BitVec.lt_def, hbits, BitVec.toNat_ofNat] at this; omega
  have hp1 : 2 ^ (bits + 1) = 2 * 2 ^ bits := Nat.pow_succ'
  have hpc : 2 ^ (bits + 1) ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) hlt
  refine wp_ev (hL.rd0 _) (wp_ev (rd _ 16 (by decide) (by decide)) (wp_ev (rd _ 40 (by decide) (by decide)) ?_))
  rw [h0', h.desc.d0, show s.mem (d + BitVec.ofNat 64 16) = _ from (hk 16 (by decide) (by decide)).trans h.desc.d2, show s.mem (d + BitVec.ofNat 64 40) = _ from (hk 40 (by decide) (by decide)).trans h.desc.d5]
  have hb5 : (BitVec.ofNat 64 bits + 1 + 3).toNat = bits + 4 := by
    rw [BitVec.toNat_add, hbits, h4w]; omega
  have hb1 : (BitVec.ofNat 64 bits + 1 - 1).toNat = bits := by
    rw [BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have hsh : (64 - (BitVec.ofNat 64 bits + 1)).toNat = 64 - (bits + 1) := by
    rw [BitVec.toNat_sub, hbits, show (64 : W).toNat = 64 from rfl]; omega
  rw [hb5, hb1, ite_eq_left (by omega), ite_eq_left (by omega)]
  have k16 : nb + (1 : W) <<< (bits + 4) = s8 nb (2 ^ (bits + 1)) := by
    have hp3 : 2 ^ (bits + 4) = 8 * 2 ^ (bits + 1) := by
      rw [show bits + 4 = (bits + 1) + 3 by omega, Nat.pow_add, Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    rw [s8, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, h1w,
      Nat.one_shiftLeft, hp3, BitVec.toNat_ofNat]
  rw [k16]
  refine wp_st64 D0 (wp_st64 (D 40 (by decide) (by decide)) (wp_st64 (D 8 (by decide) (by decide))
    (wp_st64 (D 16 (by decide) (by decide)) (wp_st64 (D 32 (by decide) (by decide))
    (wp_st64 (D 56 (by decide) (by decide)) ?_)))))
  dsimp only
  generalize hm1 : upd1 _ (d + 56) _ = m1
  have hD : Desc m1 d nb b (bits + 1) cap ib (OA.load slots) := by
    have up : ∀ (m : W → W) (a w c : W), upd1 m a w c = if c.toNat = a.toNat then w else m c :=
      fun m a w c => by simp only [upd1, BitVec.toNat_inj]
    have d8 : (d + 8).toNat = d.toNat + 8 := addK d 8 (by omega)
    have d16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
    have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
    have d32 : (d + 32).toNat = d.toNat + 32 := addK d 32 (by omega)
    have d40 : (d + 40).toNat = d.toNat + 40 := addK d 40 (by omega)
    have d48 : (d + 48).toNat = d.toNat + 48 := addK d 48 (by omega)
    have d56 : (d + 56).toNat = d.toNat + 56 := addK d 56 (by omega)
    have k8 : 64 - (BitVec.ofNat 64 bits + 1) = BitVec.ofNat 64 (64 - (bits + 1)) := by
      apply BitVec.eq_of_toNat_eq; rw [hsh, BitVec.toNat_ofNat]; omega
    have k32 : (1 : W) <<< bits = BitVec.ofNat 64 (2 ^ (bits + 1 - 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, h1w, Nat.one_shiftLeft, BitVec.toNat_ofNat, Nat.add_sub_cancel]
    have k56 : BitVec.ofNat 64 bits + 1 = BitVec.ofNat 64 (bits + 1) := by
      apply BitVec.eq_of_toNat_eq; rw [hbits, BitVec.toNat_ofNat]; omega
    rw [k8, k32, k56] at hm1
    have r3 : s.mem (d + 24) = _ := (hk 24 (by decide) (by decide)).trans h.desc.d3; have r6 : s.mem (d + 48) = _ := (hk 48 (by decide) (by decide)).trans h.desc.d6
    subst hm1
    constructor <;> simp only [up, d8, d16, d24, d32, d40, d48, d56] <;> simp <;>
      first | exact r3 | exact r6
  have qo : ∀ a : W, (a.toNat < d.toNat ∨ d.toNat + 64 ≤ a.toNat) → m1 a = vm a := fun a ha => by
    have k : ∀ j : Nat, j < 64 → a ≠ d + BitVec.ofNat 64 j := fun j hj =>
      ne_of_toNat (by rw [addK d j (by omega)]; omega)
    subst hm1
    exact (upd1_ne _ _ (k 56 (by decide))).trans ((upd1_ne _ _ (k 32 (by decide))).trans
      ((upd1_ne _ _ (k 16 (by decide))).trans ((upd1_ne _ _ (k 8 (by decide))).trans
      ((upd1_ne _ _ (k 40 (by decide))).trans ((upd1_ne _ _ (ne_of_toNat (by omega))).trans (hv a (k 32 (by decide))))))))
  clear hm1
  generalize hshv : 64 - (BitVec.ofNat 64 bits + 1) = sh at hsh ⊢
  generalize BitVec.ofNat 64 bits + 1 = b1
  -- the loop over the old slots
  refine wp_retS (wp_seqM (fun vs s' => vs = [s8 b (2 ^ bits), sh, s8 nb (2 ^ (bits + 1)), nb,
      s8 b (2 ^ bits), b, b1, d] ∧ SameF s.ffi s'.ffi ∧
      ∃ sl, GInv vm m1 p cap bits b nb slots (2 ^ bits) sl s'.mem) ?_ ?_)
  · refine wp_while (fun vs s' => ∃ i sl, i ≤ 2 ^ bits ∧ vs = [s8 b i, sh, s8 nb (2 ^ (bits + 1)), nb,
        s8 b (2 ^ bits), b, b1, d] ∧ SameF s.ffi s'.ffi ∧
        GInv vm m1 p cap bits b nb slots i sl s'.mem) ?_
      ⟨0, List.replicate (2 ^ (bits + 1)) none, Nat.zero_le _, by rw [s8_zero], SameF.refl _, ?_⟩
    · rintro vs ⟨m, c, f⟩ ⟨i, sl, hi, rfl, hff, G⟩
      have hff : SameF s.ffi f := hff
      have G : GInv vm m1 p cap bits b nb slots i sl m := G
      have si := s8_toNat (b := b) (j := i) (n := 2 ^ cap) (by omega) (by omega)
      have sN := s8_toNat (b := b) (j := 2 ^ bits) (n := 2 ^ cap) (by omega) (by omega)
      refine ⟨_, rfl, fun h0 => ?_, fun h1 => ?_⟩
      · have : ¬ s8 b i < s8 b (2 ^ bits) := b2w.mp h0
        rw [BitVec.lt_def, si, sN] at this
        obtain rfl : i = 2 ^ bits := by omega
        exact ⟨rfl, hff, sl, G⟩
      have hlt' : s8 b i < s8 b (2 ^ bits) := Decidable.byContradiction fun hn => h1 (b2w.mpr hn)
      rw [BitVec.lt_def, si, sN] at hlt'
      have hib : i < 2 ^ bits := by omega
      obtain ⟨o1, od1⟩ := h.sides.slot hL (j := i) (by omega)
      obtain ⟨o, ho⟩ := OA.get_in (slots := slots) (j := i) (by rw [h.len]; exact hib)
      have hmi : m (s8 b i) = sw o := (G.old i (Nat.le_refl _) (by omega)).trans (h.key i o ho)
      refine wp_ev (a := sw o) (by show ld64 C m (s8 b i) = _; rw [ld64, ite_eq_left od1, hmi]) ?_
      refine wp_popS (wp_seqM (fun vs s' => vs = [sw o, s8 b i, sh, s8 nb (2 ^ (bits + 1)), nb,
        s8 b (2 ^ bits), b, b1, d] ∧ SameF s.ffi s'.ffi ∧
        ∃ sl, GInv vm m1 p cap bits b nb slots (i + 1) sl s'.mem) ?_ ?_)
      · cases o with
        | none => exact wp_ite (fun _ => wp_pure ⟨rfl, hff, sl, G.skip ho hmi⟩) fun hn => absurd rfl hn
        | some e =>
          have he : e ≠ 0 := fun e0 => h.ne i (e0 ▸ ho)
          refine wp_ite (fun hn => absurd hn he) fun _ => ?_
          refine wp_ite (fun _ => ?_) fun hn => absurd (by show sh.toNat < 64; rw [hsh]; omega) hn
          have hnew : ∀ (j : Nat) y, sl[j]? = some (some y) → y ≠ e := fun j y hy hk => by
            obtain ⟨j', j1, j2⟩ := (G.mem y).mp ⟨j, hy⟩
            have := h.inv.uniq j' i y e j2 ho hk; omega
          have hroom : OA.load sl + 1 < sl.length := by
            have := load_take_le slots i; rw [G.load, G.len]; omega
          have hstart : nb + e >>> sh.toNat <<< (3 : Nat) =
              s8 nb (home8 (bits + 1) e) := by rw [s8_shift, hsh]; rfl
          refine wp_popS (wp_seqM (fun vs s' => ∃ j, sl[j]? = some none ∧
            OA.put id (home8 (bits + 1)) sl e = sl.set j (some e) ∧
            vs = [s8 nb j, e, s8 b i, sh, s8 nb (2 ^ (bits + 1)), nb, s8 b (2 ^ bits), b, b1, d] ∧
            s'.mem = m ∧ s'.ffi = f) ?_ ?_)
          · show wp (PM.while _ _ ((nb + e >>> sh.toNat <<< (3 : Nat)) :: _)) _ _ _
            rw [hstart]
            refine wp_probeC G.inv e (fun j => [s8 nb j, e, s8 b i, sh, s8 nb (2 ^ (bits + 1)), nb,
              s8 b (2 ^ bits), b, b1, d]) (fun s' => s'.mem = m ∧ s'.ffi = f) ?_ ⟨rfl, rfl⟩
            rintro j o' ⟨m2, c2, f2⟩ ⟨hm2, hf2⟩ ho' hp
            obtain rfl : m2 = m := hm2
            obtain rfl : f2 = f := hf2
            have G : GInv vm m1 p cap bits b nb slots i sl m2 := G
            have hj : j < 2 ^ (bits + 1) := G.len ▸ (List.getElem?_eq_some_iff.mp ho').1
            obtain ⟨n1, nd1⟩ := h.sides.symm.slot hL (j := j) (by omega)
            refine ⟨sw o', by show ld64 C m2 (s8 nb j) = _; rw [ld64, ite_eq_left nd1, G.key j o' ho'],
              fun hz => ?_, fun hn => ?_⟩
            · cases o' with
              | some y => exact absurd hz (fun e0 => by obtain ⟨j', -, j2⟩ := (G.mem y).mp ⟨j, ho'⟩; exact h.ne j' (e0 ▸ j2))
              | none =>
                exact ⟨j, ho', by
                  have hp := hp fun _ e => nomatch e
                  unfold OA.put; simp only [id_eq]; rw [hp], rfl, rfl, rfl⟩
            · cases o' with
              | none => exact absurd rfl hn
              | some y =>
                obtain ⟨x1, x2⟩ := s8_next (b := nb) (bits := bits + 1) (i := j) (by omega) hj
                refine wp_ite (fun hq => wp_pure ?_) fun hq => wp_pure ?_
                · exact ⟨by rw [G.len]; exact congrArg (fun z => [z, e, s8 b i, sh,
                    s8 nb (2 ^ (bits + 1)), nb, s8 b (2 ^ bits), b, b1, d]) (x1 hq), ⟨rfl, rfl⟩, y, rfl, hnew j y ho'⟩
                · exact ⟨by rw [G.len]; exact congrArg (fun z => [z, e, s8 b i, sh,
                    s8 nb (2 ^ (bits + 1)), nb, s8 b (2 ^ bits), b, b1, d]) (x2 hq), ⟨rfl, rfl⟩, y, rfl, hnew j y ho'⟩
          · rintro _ ⟨m2, c2, f2⟩ ⟨j, hj, hput, rfl, hm2, hf2⟩
            obtain rfl : m2 = m := hm2
            obtain rfl : f2 = f := hf2
            have G : GInv vm m1 p cap bits b nb slots i sl m2 := G
            have hjb : j < 2 ^ (bits + 1) := G.len ▸ (List.getElem?_eq_some_iff.mp hj).1
            obtain ⟨n1, nd1⟩ := h.sides.symm.slot hL (j := j) (by omega)
            have n13 : s8 b i ≠ s8 nb j := ne_of_toNat (by omega)
            refine wp_st64 nd1 (wp_st64 od1 (wp_pure
              ⟨rfl, hff, _, G.move hL h.sides hlt ho hib hroom hj hput hnew ?_ ?_ ?_⟩))
            · show upd1 (upd1 m2 (s8 nb j) e) (s8 b i) 0 (s8 nb j) = _
              rw [upd1_ne _ _ n13.symm, upd1_self]
            · exact upd1_self _ _ _
            · intro a a1 a3
              show upd1 (upd1 m2 (s8 nb j) e) (s8 b i) 0 a = _
              rw [upd1_ne _ _ a3, upd1_ne _ _ a1]
      · rintro _ s' ⟨rfl, hf', sl', G'⟩
        exact wp_pure ⟨i + 1, sl', hib, congrArg (fun z => [z, sh, s8 nb (2 ^ (bits + 1)), nb,
          s8 b (2 ^ bits), b, b1, d]) (s8_succ b i), hf', G'⟩
    · -- nothing moved
      have hin : ∀ j, j < 2 ^ cap → m1 (s8 nb j) = 0 ∧ m1 (s8 b j) = vm (s8 b j) := fun j hj => by
        obtain ⟨q1, -⟩ := h.sides.symm.slot hL hj
        obtain ⟨q3, -⟩ := h.sides.slot hL hj
        exact ⟨(qo _ (by omega)).trans (h.z2 j hj), qo _ (by omega)⟩
      exact {
        len := List.length_replicate
        inv := OA.Inv.empty (Nat.two_pow_pos _) fun k => home8_lt (by omega) k
        load := by rw [OA.load_replicate]; rfl
        mem := fun e => ⟨fun ⟨j, hj⟩ => absurd hj OA.replicate_get, fun ⟨j, hj, _⟩ => by omega⟩
        key := fun j o hj => by
          have hl := (List.getElem?_eq_some_iff.mp hj).1
          rw [List.length_replicate] at hl
          obtain rfl : o = none := (List.mem_replicate.mp (List.mem_of_getElem? hj)).2
          exact (hin j (by omega)).1
        z := fun j j1 j2 => (hin j j2).1
        old0 := fun j hj => by omega
        old := fun j _ hj => (hin j hj).2
        out := fun a _ => rfl }
  · rintro _ ⟨m, c, f⟩ ⟨rfl, hff, sl, G⟩
    have hff : SameF s.ffi f := hff
    have G : GInv vm m1 p cap bits b nb slots (2 ^ bits) sl m := G
    have out : ∀ m' : W → W, (∀ c : W, (c.toNat < b.toNat ∨ b.toNat + 8 * 2 ^ cap ≤ c.toNat) → m' c = m c) →
        ∀ a, ¬ Own d p cap a → m' a = s.mem a := fun m' hm a ha => by
      simp only [Own, not_or] at ha
      rw [hm a (by omega), G.out a (by omega), qo a (by omega)]
      refine (hv a fun e => ?_).symm
      have q := addK d 32 (by omega)
      rw [e, show d + 32 = d + BitVec.ofNat 64 32 from rfl, q] at ha; omega
    refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (wp_pure ⟨hff,
      ⟨_, G.finish h hL hlt hD (fun _ h => h) (fun _ _ => rfl)⟩, out m fun _ _ => rfl⟩))
    have sN := s8_toNat (b := b) (j := 2 ^ bits) (n := 2 ^ cap) (by omega) (by omega)
    have hlen : (s8 b (2 ^ bits) - b).toNat = 8 * 2 ^ bits := by rw [BitVec.toNat_sub, sN]; omega
    refine wp_call_drop (hf.same hff) ?_ fun m' f' hf' hz ho => wp_pure (wp_pure ⟨hff.trans hf', ?_⟩)
    · show MapB C b (s8 b (2 ^ bits) - b).toNat
      rw [hlen]
      refine ⟨by omega, fun x x1 x2 => ?_⟩
      have := align8_toNat x
      exact hL.dom _ (by omega) (by omega) (by omega)
    · have ho' : ∀ c : W, (c.toNat < b.toNat ∨ b.toNat + 8 * 2 ^ cap ≤ c.toNat) → m' c = m c :=
        fun c hc => ho c fun x (x1 : b.toNat ≤ x.toNat)
          (x2 : x.toNat < b.toNat + (s8 b (2 ^ bits) - b).toNat) e => by
            have := align8_toNat x; rw [e] at this; omega
      exact ⟨⟨_, G.finish h hL hlt hD hz ho'⟩, out m' ho'⟩


/-- `Rep.insert` for a table with a limit of its own. -/
theorem Rep.insertLim {C : Ctx} {m : W → W} {d p b nb x : W} {cap ib bits j : Nat} {slots : List (Option W)}
    (h : Rep C m d p cap ib b nb bits slots) (hL : Lay C d p cap) (hroom : OA.load slots + 1 < 2 ^ bits)
    (hx : x ≠ 0) (hj : slots[j]? = some none)
    (hput : OA.put id (home8 bits) slots x = slots.set j (some x))
    (hnew : ∀ (j : Nat) y, slots[j]? = some (some y) → y ≠ x) :
    Rep C (upd1 (upd1 m (s8 b j) x) (d + 24) (BitVec.ofNat 64 (OA.load slots + 1))) d p cap ib b nb bits
        (slots.set j (some x)) ∧ OA.load (slots.set j (some x)) = OA.load slots + 1 ∧
      ∀ y, (∃ j' : Nat, (slots.set j (some x))[j']? = some (some y)) ↔
        y = x ∨ ∃ j' : Nat, slots[j']? = some (some y) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  obtain ⟨p1, p2, p3⟩ := h.pows
  have hap := hL.ap; have hdf := hL.d_fits; have hf := hL.fits
  simp only [Apart] at hap
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjb := lt_len h hj
  obtain ⟨o1, -⟩ := h.sides.slot hL (j := j) (by omega)
  have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  obtain ⟨hI', -, hm⟩ := OA.put_inv h.inv x (by rw [h.len]; omega)
  rw [hput] at hI' hm
  have hl := OA.load_set_none (x := x) slots j hj
  have hb : ∀ k, k < 2 ^ cap → k ≠ j →
      upd1 (upd1 m (s8 b j) x) (d + 24) (BitVec.ofNat 64 (OA.load slots + 1)) (s8 b k) = m (s8 b k) :=
    fun k k1 k2 => by
      obtain ⟨q1, -⟩ := h.sides.slot hL k1
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]
  refine ⟨{ h with
    desc := by
      rw [hl]
      exact (h.desc.congr hdf fun a a1 a2 => upd1_ne _ _ (ne_of_toNat (by omega))).cnt hdf _
    len := by rw [List.length_set]; exact h.len
    inv := hI'
    key := fun k o hk => by
      by_cases e : j = k
      · subst e
        rw [OA.get_set_self hjl] at hk; obtain rfl := Option.some.inj hk
        rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]; rfl
      · rw [OA.get_set_ne e] at hk
        have := lt_len h hk
        rw [hb k (by omega) (Ne.symm e)]; exact h.key k o hk
    ne := fun k hk => by
      by_cases e : j = k
      · subst e
        rw [OA.get_set_self hjl] at hk; exact hx (Option.some.inj (Option.some.inj hk))
      · rw [OA.get_set_ne e] at hk; exact h.ne k hk
    z1 := fun k k1 k2 => by rw [hb k k2 (by omega)]; exact h.z1 k k1 k2
    z2 := fun k k1 => by
      obtain ⟨q1, -⟩ := h.sides.symm.slot hL k1
      rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]; exact h.z2 k k1 },
    hl, fun y => ?_⟩
  rw [hm]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · exact .inl rfl
    · exact .inr h
  · rintro (rfl | ⟨k, hk⟩)
    · exact .inl rfl
    · exact .inr ⟨hnew k y hk, k, hk⟩

end ConPanqueque.Lift.T8

#print axioms ConPanqueque.Lift.T8.itab_grow_lim
#print axioms ConPanqueque.Lift.T8.Rep.insertLim
