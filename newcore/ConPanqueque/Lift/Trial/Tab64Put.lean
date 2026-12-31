import ConPanqueque.Lift.Trial.Tab64Grow

/-!
# Trial: insertion into a table with 16-byte slots

`tab_put_wp`, `tab_put_ret_wp`: the map is changed at one key; nothing changes outside the table.
-/

namespace ConPanqueque.Lift.T64
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Model
open ConPanqueque.Lift.Trial ConPanqueque.Lift.Memo

variable {σ : Type}

/-- The map changed at one key. -/
def fset (f : W → W) (k v : W) : W → W := fun k' => if k' = k then v else f k'

/-- What an insertion leaves. -/
def PutPost (C : Ctx) (d p : W) (cap : Nat) (f : W → W) (s s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ Map64 C s'.mem d p cap f ∧ ∀ a, ¬ Own d p cap a → s'.mem a = s.mem a

/-- The loop of the two insertions: `r` is what they answer, `g` the call on a full table. -/
noncomputable def putLoop (C : Ctx) (r : List W → W) (g : List W → PM σ W) (x0 : List W) : PM σ SR :=
  PM.while (fun _ _ => some 1)
    (fun x =>
      PM.ev (fun x_1 => ld64 C (St.mem x_1) (List.getD x 0 0)) fun v =>
        if v = List.getD x 2 0 then
          PM.upd (fun x_1 => st32 C x_1 (List.getD x 0 0 + 8) (List.getD x 3 0)) (PM.pure (SR.retv (r x)))
        else
          PM.popS List.tail
            (PM.seqS
              (if v = 0 then
                PM.upd (fun x_1 => st64 C x_1 (List.getD x 0 0) (List.getD x 2 0))
                  (PM.upd (fun x_1 => st32 C x_1 (List.getD x 0 0 + 8) (List.getD x 3 0))
                    (PM.ev (fun s => ld64 C (St.mem s) (List.getD x 1 0 + 24)) fun y =>
                      PM.upd (fun x_1 => st64 C x_1 (List.getD x 1 0 + 24) (y + 1))
                        (PM.ev (fun s => ld64 C (St.mem s) (List.getD x 1 0 + 32)) fun v =>
                          if v ≤ y + 1 then
                            PM.popS List.tail
                              (PM.call (g x) (fun w => PM.pure (SR.retv w)) PM.throw)
                          else PM.pure (SR.retv (r x)))))
              else PM.pure (SR.norm (v :: x)))
              fun x =>
              PM.ev (fun s => ld64 C (St.mem s) (List.getD x 2 0 + 16)) fun y =>
                if List.getD (List.set x 1 (List.getD x 1 0 + 16)) 1 0 = y then
                  PM.ev (fun x_1 => ld64 C (St.mem x_1) (List.getD x 2 0)) fun v =>
                    PM.pure (SR.norm (List.set (List.set x 1 (List.getD x 1 0 + 16)) 1 v))
                else PM.pure (SR.norm (List.set x 1 (List.getD x 1 0 + 16)))))
    x0

theorem putLoop_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {d p b nb k v : W}
    {cap ib bits : Nat} {slots : List (Option (W × W))} {r : List W → W} {g : List W → PM σ W}
    {R : W → Prop} (hL : Lay C d p cap) (h : Rep C s.mem d p cap ib b nb bits slots)
    (hload : OA.load slots < 2 ^ (bits - 1)) (hk : k ≠ 0) (_hf : DropOk s.ffi relName)
    (hr : ∀ q, R (r [q, d, k, v]))
    (hg : ∀ (q : W) (s1 : St σ) (sl : List (Option (W × W))), s1.ffi = s.ffi →
      Rep C s1.mem d p cap ib b nb bits sl → OA.load sl ≤ 2 ^ (bits - 1) →
      wp (g [q, d, k, v]) (fun w s' => R w ∧ PutPost C d p cap (fget bits sl) s1 s') X s1) :
    wp (putLoop C r g [s16 b (home4 bits k), d, k, v])
      (fun o s' => ∃ w, o = SR.retv w ∧ R w ∧
        PutPost C d p cap (fset (fget bits slots) k (lo32 v)) s s') X s := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.sides.facts hL
  obtain ⟨p1, p2, p3⟩ := h.pows
  have h28 := hL.cap_le; have hle := h.le
  have hap := hL.ap; have hda := hL.d_al; have hdf := hL.d_fits; have hpf := hL.fits
  simp only [Apart] at hap
  have hp27 : 2 ^ (bits - 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  have hroom : OA.load slots + 1 < slots.length := by rw [h.len]; omega
  have d24 : (d + 24).toNat = d.toNat + 24 := addK d 24 (by omega)
  have d32 : (d + 32).toNat = d.toNat + 32 := addK d 32 (by omega)
  have d16 : (d + 16).toNat = d.toNat + 16 := addK d 16 (by omega)
  have D : ∀ a : W, a.toNat % 8 = 0 → d.toNat ≤ a.toNat → a.toNat < d.toNat + 64 → C.dom a = true :=
    hL.d_dom
  have rd : ∀ (m : W → W) (a : W), C.dom a = true → ld64 C m a = some (m a) := fun m a ha => by
    rw [ld64, ite_eq_left ha]
  obtain ⟨hI', hl', -⟩ := OA.put_inv h.inv (k, lo32 v) hroom
  have hfs := fget_put h.inv hroom k (lo32 v)
  unfold putLoop
  refine wp_probeC h.inv k (fun j => [s16 b j, d, k, v]) (fun s' => s'.mem = s.mem ∧ s'.ffi = s.ffi)
    ?_ ⟨rfl, rfl⟩
  rintro i o ⟨m, c, f⟩ ⟨hm, hfi⟩ ho hp
  obtain rfl : m = s.mem := hm
  obtain rfl : f = s.ffi := hfi
  refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => ?_⟩
  have hi := lt_len h ho
  obtain ⟨e1, e2, od1, od2⟩ := h.sides.slot hL (j := i) (by omega)
  have e8 : (s16 b i + 8).toNat % 8 = 0 := by omega
  have n12 : s16 b i ≠ s16 b i + 8 := ne_of_toNat (by omega)
  have n1c : s16 b i ≠ d + 24 := ne_of_toNat (by omega)
  have n2c : s16 b i + 8 ≠ d + 24 := ne_of_toNat (by omega)
  have own1 : Own d p cap (s16 b i) := .inr (by omega)
  have own2 : Own d p cap (s16 b i + 8) := .inr (by omega)
  have own3 : Own d p cap (d + 24) := .inl (by omega)
  have put_eq : (∀ x, o = some x → x.1 = k) →
      OA.put Prod.fst (home4 bits) slots (k, lo32 v) = slots.set i (some (k, lo32 v)) := fun hx => by
    rw [OA.put, hp hx]
  refine wp_ev (a := kw o) (by show ld64 C s.mem (s16 b i) = _; rw [rd _ _ od1, h.key i o ho]) ?_
  cases o with
  | none =>
    have hput := put_eq (fun _ e => nomatch e)
    rw [hput] at hI' hl' hfs
    refine wp_ite (fun e => absurd (Eq.symm e) hk) fun _ => wp_popS (wp_seqS (wp_ite (fun _ => ?_)
      fun hn => absurd rfl hn))
    refine wp_st64 od1 (wp_upd (m := upd1 (upd1 s.mem (s16 b i) k) (s16 b i + 8)
      (setLo (upd1 s.mem (s16 b i) k (s16 b i + 8)) v)) ?_ ?_)
    · show st32 C (upd1 s.mem (s16 b i) k) (s16 b i + 8) v = _
      rw [st32_lo _ _ _ _ e8, ite_eq_left od2]
    generalize hv : setLo (upd1 s.mem (s16 b i) k (s16 b i + 8)) v = vv
    have hvv : lo32 vv = lo32 v := by rw [← hv]; exact lo32_setLo _ _
    refine wp_ev (a := BitVec.ofNat 64 (OA.load slots)) ?_ ?_
    · show ld64 C (upd1 (upd1 s.mem (s16 b i) k) (s16 b i + 8) vv) (d + 24) = _
      rw [rd _ _ (D _ (by omega) (by omega) (by omega)), upd1_ne _ _ n2c.symm, upd1_ne _ _ n1c.symm]
      exact congrArg some h.d3
    refine wp_st64 (D (d + 24) (by omega) (by omega) (by omega)) ?_
    have hcnt : BitVec.ofNat 64 (OA.load slots) + 1 =
        BitVec.ofNat 64 (OA.load (slots.set i (some (k, lo32 v)))) := by
      rw [OA.load_set_none slots i ho]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]
      omega
    dsimp only
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    generalize hm' : upd1 (upd1 (upd1 s.mem (s16 b i) k) (s16 b i + 8) vv) (d + 24)
      (BitVec.ofNat 64 (OA.load slots) + 1) = m'
    have ho' : ∀ a, a ≠ s16 b i → a ≠ s16 b i + 8 → a ≠ d + 24 → m' a = s.mem a := fun a a1 a2 a3 => by
      subst hm'; rw [upd1_ne _ _ a3, upd1_ne _ _ a2, upd1_ne _ _ a1]
    have hR : Rep C m' d p cap ib b nb bits (slots.set i (some (k, lo32 v))) := by
      refine h.write hL hi hk ?_ ?_ ?_ ho' hI' <;> subst hm'
      · rw [upd1_ne _ _ n1c, upd1_ne _ _ n12, upd1_self]
      · rw [upd1_ne _ _ n2c, upd1_self]; exact hvv
      · rw [upd1_self]; exact hcnt
    have hout : ∀ a, ¬ Own d p cap a → m' a = s.mem a := fun a ha =>
      ho' a (fun e => ha (e ▸ own1)) (fun e => ha (e ▸ own2)) (fun e => ha (e ▸ own3))
    refine wp_ev (a := BitVec.ofNat 64 (2 ^ (bits - 1))) ?_ (wp_ite (fun _ => ?_) fun hn => wp_pure ?_)
    · show ld64 C m' (d + 32) = _
      rw [rd _ _ (D _ (by omega) (by omega) (by omega))]; exact congrArg some hR.d4
    · refine wp_popS (wp_call ((hg (s16 b i) { mem := m', clock := _, ffi := s.ffi } _ rfl hR (by omega)).imp (fun w s' hw => wp_pure ?_)
        fun _ _ _ x => wp_throw x))
      obtain ⟨w1, w2, w3, w4⟩ := hw
      exact ⟨w, rfl, w1, w2, by rw [hfs] at w3; exact w3, fun a ha => (w4 a ha).trans (hout a ha)⟩
    · refine ⟨_, rfl, hr _, SameF.refl _, ⟨ib, b, nb, bits, _, hR, ?_, hfs.symm⟩, hout⟩
      have : ¬ BitVec.ofNat 64 (2 ^ (bits - 1)) ≤ BitVec.ofNat 64 (OA.load slots) + 1 := hn
      rw [hcnt, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
  | some e =>
    have he := (h.val i e ho).1
    refine wp_ite (fun hek => ?_) fun hek => ?_
    · have hek : e.1 = k := hek
      have hput := put_eq (fun x hx => Option.some.inj hx ▸ hek)
      rw [hput] at hI' hl' hfs
      refine wp_upd (m := upd1 s.mem (s16 b i + 8) (setLo (s.mem (s16 b i + 8)) v)) ?_ (wp_pure ?_)
      · show st32 C s.mem (s16 b i + 8) v = _
        rw [st32_lo _ _ _ _ e8, ite_eq_left od2]
      refine ⟨_, rfl, hr _, SameF.refl _, ⟨ib, b, nb, bits, slots.set i (some (k, lo32 v)), ?_, ?_, hfs.symm⟩,
        fun a ha => upd1_ne _ _ (fun e => ha (e ▸ own2))⟩
      · refine h.write hL hi hk ?_ ?_ ?_ (fun a _ a2 _ => upd1_ne _ _ a2) hI'
        · dsimp only; rw [upd1_ne _ _ n12, h.key i _ ho]; exact hek
        · dsimp only; rw [upd1_self]; exact lo32_setLo _ _
        · dsimp only; rw [upd1_ne _ _ n2c.symm, OA.load_set_some slots i ho]; exact h.d3
      · rw [OA.load_set_some slots i ho]; exact hload
    · refine wp_popS (wp_seqS (wp_ite (fun e0 => absurd e0 he) fun _ => wp_pure ?_))
      obtain ⟨n1, n2⟩ := s16_next (b := b) (bits := bits) (i := i) (by omega) hi
      refine wp_ev (a := s16 b (2 ^ bits)) ?_ (wp_ite (fun hq => wp_ev (a := b) ?_ (wp_pure ?_)) fun hq =>
        wp_pure ?_)
      · show ld64 C s.mem (d + 16) = _
        rw [rd _ _ (D _ (by omega) (by omega) (by omega))]; exact congrArg some h.d2
      · show ld64 C s.mem d = _
        rw [rd _ _ (D _ (by omega) (by omega) (by omega)), h.d0]
      · exact ⟨by rw [h.len]; exact congrArg (fun z => [z, d, k, v]) (n1 hq), ⟨rfl, rfl⟩, e, rfl, hek⟩
      · exact ⟨by rw [h.len]; exact congrArg (fun z => [z, d, k, v]) (n2 hq), ⟨rfl, rfl⟩, e, rfl, hek⟩

/-- The entry of the two insertions. -/
theorem put_enter {C : Ctx} {X : MlS → W → St σ → Prop} {Q : W → St σ → Prop} {s : St σ}
    {d p b nb k : W} {cap ib bits : Nat} {slots : List (Option (W × W))} (hL : Lay C d p cap)
    (h : Rep C s.mem d p cap ib b nb bits slots) {t : W → PM σ W}
    (ht : wp (t (s16 b (home4 bits k))) Q X s) :
    wp (PM.ev (fun s => ld64 C (St.mem s) d) fun v => PM.ev (fun s => ld64 C (St.mem s) (d + 8)) fun v_1 =>
      if BitVec.toNat v_1 < 64 then t (v + (k * 11400714819323198485) >>> BitVec.toNat v_1 <<< (4 : Nat))
      else PM.fault) Q X s := by
  have hle := h.le; have h28 := hL.cap_le; have h2 := h.lo; have h3 := h.il
  have hsh : (BitVec.ofNat 64 (64 - bits)).toNat = 64 - bits := by rw [BitVec.toNat_ofNat]; omega
  refine wp_ev ((hL.rd0 s.mem).trans (congrArg some h.d0))
    (wp_ev ((hL.rd s.mem (k := 8) (by decide) (by decide)).trans (congrArg some h.d1)) ?_)
  rw [hsh, ite_eq_left (by omega), s16_shift]
  exact ht

/-- **`tab_put`.** -/
theorem tab_put_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    {s : St σ} {d p k v : W} {cap : Nat} {f : W → W} (hL : Lay C d p cap)
    (h : Map64 C s.mem d p cap f) (hk : k ≠ 0) (hf : DropOk s.ffi relName) :
    wp (Nm.l_tab_put C d k v) (fun _ s' => PutPost C d p cap (fset f k (lo32 v)) s s') X s := by
  obtain ⟨ib, b, nb, bits, slots, h, hl, rfl⟩ := h
  show wp (Nm.s_tab_put C d k v).1 _ _ _
  dsimp only [Nm.s_tab_put]
  refine put_enter hL h (t := fun q => PM.retS (PM.seqS (putLoop C (fun _ => 0)
    (fun x => Nm.l_tab_grow C (List.getD x 1 0)) [q, d, k, v]) fun _ => PM.pure (SR.retv 0)))
    (wp_retS (wp_seqS ?_))
  refine (putLoop_wp (R := fun _ => True) hL h hl hk hf (fun _ => trivial) fun q s1 sl e1 hR hl' =>
    (tab_grow_wp hX hL hR hl' (e1 ▸ hf)).imp (fun _ _ x => ⟨trivial, x⟩) fun _ _ _ x => x).imp ?_
    fun _ _ _ x => x
  rintro _ s' ⟨w, rfl, -, hp⟩
  exact hp

/-- **`tab_put_ret`** answers the value it stored. -/
theorem tab_put_ret_wp {C : Ctx} {X : MlS → W → St σ → Prop} (hX : ∀ s, X (nm [69, 114, 114]) 11 s)
    {s : St σ} {d p k v : W} {cap : Nat} {f : W → W} (hL : Lay C d p cap)
    (h : Map64 C s.mem d p cap f) (hk : k ≠ 0) (hf : DropOk s.ffi relName) :
    wp (Nm.l_tab_put_ret C d k v)
      (fun w s' => w = v ∧ PutPost C d p cap (fset f k (lo32 v)) s s') X s := by
  obtain ⟨ib, b, nb, bits, slots, h, hl, rfl⟩ := h
  show wp (Nm.s_tab_put_ret C d k v).1 _ _ _
  dsimp only [Nm.s_tab_put_ret]
  refine put_enter hL h (t := fun q => PM.retS (PM.seqS (putLoop C (fun x => List.getD x 3 0)
    (fun x => Nm.l_tab_grow_ret C (List.getD x 1 0) (List.getD x 3 0)) [q, d, k, v])
    fun x => PM.pure (SR.retv (List.getD x 3 0)))) (wp_retS (wp_seqS ?_))
  refine (putLoop_wp (R := fun w => w = v) hL h hl hk hf (fun _ => rfl) fun q s1 sl e1 hR hl' => ?_).imp ?_
    fun _ _ _ x => x
  · show wp (Nm.s_tab_grow_ret C d v).1 _ _ _
    dsimp only [Nm.s_tab_grow_ret]
    exact wp_retS (wp_seqS (wp_call ((tab_grow_wp (s := s1.dec) hX hL hR hl' (e1 ▸ hf)).imp
      (fun _ _ x => wp_pure (wp_pure ⟨rfl, x⟩)) fun _ _ _ x => wp_throw x)))
  · rintro _ s' ⟨w, rfl, hw, hp⟩
    exact ⟨hw, hp⟩

end ConPanqueque.Lift.T64

#print axioms ConPanqueque.Lift.T64.tab_put_wp
#print axioms ConPanqueque.Lift.T64.tab_put_ret_wp
