import ConPanqueque.Lift.Trial.BigKnuth

/-!
# Trial: quotient and remainder of limb arrays

`bg_pow2`, `bg_divmod_raw`.
-/

namespace ConPanqueque.Lift.Big
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat slot4_succ align8_toNat ld32_congr addK ne_of_toNat relName lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem pow_of_and {t l : Nat} (h0 : 0 < t) (h : t &&& (t - 1) = 0) (hl : NBits t l) : 1 ≤ l ∧ t = 2 ^ (l - 1) := by
  obtain ⟨h1, h2, -⟩ := hl
  obtain ⟨l1, h2⟩ := h2 h0
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h2 ⊢
  refine ⟨l1, ?_⟩
  rcases Nat.lt_or_ge (2 ^ k) t with c | c
  · have b1 := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h2 h1
    have b2 := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (n := t - 1) (i := k) (by omega) (by omega)
    have := congrArg (·.testBit k) h
    simp [Nat.testBit_and, b1, b2] at this
  · omega

/-- **`bg_pow2`**: the exponent of a power of two, plus one. -/
theorem bg_pow2_wp {s : St σ} {pb : W} {b : List Nat} (hb : Src C s.mem pb b) (tb : Top b) (b0 : 0 < b.length) (hl : b.length < 2 ^ 32) :
    wp (Nm.l_bg_pow2 C pb (nw b.length)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ p, w = nw p ∧ p ≤ 32 * b.length ∧ (p ≠ 0 → val b = 2 ^ (p - 1))) X s := by
  show wp (Nm.s_bg_pow2 C _ _).1 _ _ _
  dsimp only [Nm.s_bg_pow2]
  obtain ⟨n, hn⟩ : ∃ n, b.length = n + 1 := ⟨b.length - 1, by omega⟩
  obtain ⟨t, ht, t0⟩ := last_of tb b0
  rw [hn, Nat.add_sub_cancel] at ht
  have htl := hb.lim.get ht
  have en : nw b.length - 1 = nw n := by rw [hn]; exact nw_pred' n
  simp only [en, shl_off4]
  have zero : ∀ s' : St σ, s'.mem = s.mem → s'.ffi = s.ffi → s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ p, (0 : W) = nw p ∧ p ≤ 32 * b.length ∧ (p ≠ 0 → val b = 2 ^ (p - 1)) :=
    fun _ h1 h2 => ⟨h1, h2, 0, rfl, Nat.zero_le _, fun h => absurd rfl h⟩
  refine wp_ev (a := nw t) (by exact hb.rd ht) (wp_ite (fun c => ?_) fun _ => wp_pure (zero _ rfl rfl))
  have hand : t &&& (t - 1) = 0 := by
    have := congrArg BitVec.toNat c
    rwa [show nw t - 1 = nw (t - 1) from nwSub (c := 1) (by omega) (by omega), BitVec.toNat_and, nwT htl, nwT (by omega)] at this
  refine wp_retS (wp_seqI (fun vs s' => vs = [off4 n, nw t, off4 n, pb, nw b.length] ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ val (b.take n) = 0) ?_ ?_)
  · refine wp_up (n := n) (lo := 0) (fun k _ => [off4 k, nw t, off4 n, pb, nw b.length]) (fun k _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ val (b.take k) = 0) (by omega) (fun _ _ _ => rfl) ?_
      (fun _ s' q => ⟨rfl, q⟩) (Nat.zero_le _) (c0 := 0) ⟨rfl, rfl, rfl⟩
    rintro k _ s1 hk ⟨e1, e2, hv⟩
    obtain ⟨x, hx⟩ := get_of (l := b) (j := k) (by omega)
    refine wp_ev (a := nw x) (by show ld32 C s1.mem _ = _; rw [e1]; exact hb.rd hx) (wp_ite (fun z => wp_pure ⟨0, ?_, e1, e2, ?_⟩) fun _ => wp_pure (zero _ e1 e2))
    · show [off4 k + 4, _, _, _, _] = _
      rw [off4_succ]
    · obtain rfl : x = 0 := nw_inj (hb.lim.get hx) (by decide) z
      rw [val_take_succ hx, hv]; rfl
  rintro _ s1 ⟨rfl, e1, e2, hv⟩
  refine wp_call ((bg_len32_wp (s := s1.dec) htl).imp ?_ fun _ _ _ x => wp_throw x)
  rintro w s2 ⟨rfl, l, rfl, l32, hb'⟩
  obtain ⟨l1, hp⟩ := pow_of_and (by omega) hand hb'
  refine wp_pure ⟨e1, e2, 32 * n + l, ?_, by omega, fun _ => ?_⟩
  · show (nw b.length - 1) <<< (5 : Nat) + nw l = _
    rw [en]
    apply BitVec.eq_of_toNat_eq
    simp only [nw, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · have h2 := val_take_succ ht
    rw [List.take_of_length_le (by omega), hv, Nat.zero_add] at h2
    rw [h2, show 32 * n + l - 1 = 32 * n + (l - 1) by omega, Nat.pow_add, ← hp]

/-! ### Scratch slots -/

/-- The scratch slot `k`. -/
def SA (k : Nat) : Nat := 138781130752 + 134221824 * k

theorem slotK (hD : DomS C) {d : W} {k : Nat} (hk : k < 8) (e : d.toNat = SA k) : Slot C d 33555440 := by
  have h := slotS hD hk e
  exact ⟨h.al, by have := h.fits; omega, fun a h1 h2 => h.dom a h1 (by omega)⟩

/-- An array apart from the slot `k`. -/
def Ap (k : Nat) (p : W) (n : Nat) : Prop := p.toNat + 4 * n ≤ SA k ∨ SA k + 4 * 33555440 + 4 ≤ p.toNat

theorem Ap.apt {k : Nat} {p d : W} {n : Nat} (h : Ap k p n) (e : d.toNat = SA k) : Apt p n d 33555440 := by unfold Ap at h; unfold Apt; omega

theorem Ap.slot {k j : Nat} {d : W} {n : Nat} (e : d.toNat = SA j) (h : j ≠ k) (hn : n ≤ 33555440) : Ap k d n := by unfold Ap SA at *; omega

theorem Ap.mono {k : Nat} {p : W} {n n' : Nat} (h : Ap k p n) (hn : n' ≤ n) : Ap k p n' := by unfold Ap at *; omega

theorem Place.ap {p : W} {n : Nat} (h : Place p n) (k : Nat) (hk : k < 8) : Ap k p n := by unfold Place at h; unfold Ap SA; omega

/-- The addresses that a division leaves alone. -/
def DOut (kq kr : Nat) (a : W) : Prop := (a.toNat < SA 0 ∨ SA 2 ≤ a.toNat) ∧ (a.toNat < SA kq ∨ SA kq + 4 * 33555440 ≤ a.toNat) ∧ (a.toNat < SA kr ∨ SA kr + 4 * 33555440 ≤ a.toNat) ∧
  (a.toNat < 68719478096 ∨ 68719478128 ≤ a.toNat)

theorem DOut.of {kq kr : Nat} (h1 : kq < 8) (h2 : kr < 8) {a : W} (h : ¬ SOwn a) : DOut kq kr a := by unfold SOwn at h; unfold DOut SA; omega

/-- What a division gives: the quotient and the remainder, both without zero limbs at the top. -/
structure DPost (C : Ctx) (s : St σ) (a b : List Nat) (kq kr : Nat) (pq pr : W) (w : W) (s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q, DOut kq kr q → s'.mem q = s.mem q
  quo : ∃ Q, Src C s'.mem pq Q ∧ Top Q ∧ w = nw Q.length ∧ Q.length ≤ a.length ∧ val Q = val a / val b
  rem : ∃ R, Src C s'.mem pr R ∧ Top R ∧ s'.mem 68719478096 = nw R.length ∧ R.length ≤ b.length ∧ val R = val a % val b

theorem nil_src {m : W → W} {p : W} (h4 : p.toNat % 4 = 0) : Src C m p [] :=
  ⟨⟨h4, by simp only [List.map_nil, List.length_nil]; have := p.isLt; omega, fun _ _ h => nomatch h⟩, fun _ h => nomatch h⟩

theorem mod_split {a : List Nat} (ha : Lim a) {w : Nat} (hw : w ≤ a.length) (b : Nat) : val a % 2 ^ (32 * w + b) = val (a.take w) + 2 ^ (32 * w) * (val (a.drop w) % 2 ^ b) := by
  have h1 := val_split a w hw
  have h2 := val_lt (ha.take w)
  rw [List.length_take, Nat.min_eq_left hw] at h2
  rw [h1, Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, Nat.zero_add]

theorem limb_mod {a : List Nat} {w x b : Nat} (hx : a[w]? = some x) (hb : b ≤ 32) : val (a.drop w) % 2 ^ b = x % 2 ^ b := by
  rw [val_drop hx, ← pow_split hb, Nat.mul_comm (2 ^ (32 - b)), Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- The digits of the shifted numbers are those of the numbers. -/
theorem unshift {A B Q R S : Nat} (h : A * S = Q * (B * S) + R) (hR : R < B * S) (hS : 0 < S) : A = Q * B + R / S ∧ R / S < B := by
  refine ⟨?_, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hR)⟩
  have := congrArg (· / S) h
  rwa [Nat.mul_div_cancel _ hS, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.add_comm] at this

theorem divmod_of {A B Q R : Nat} (h : A = Q * B + R) (hR : R < B) : Q = A / B ∧ R = A % B := by
  subst h
  rw [Nat.mul_comm Q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hR, Nat.mul_add_mod, Nat.mod_eq_of_lt hR]
  exact ⟨rfl, rfl⟩

/-- The leading limb of a list, from its value. -/
theorem lead_ge {l : List Nat} (hl : Lim l) {n x c : Nat} (hn : l.length = n + 1) (hx : l[n]? = some x) (h : c * 2 ^ (32 * n) ≤ val l) : c ≤ x := by
  have h1 := val_take_succ hx
  have h2 := val_lt (hl.take n)
  rw [List.length_take, Nat.min_eq_left (by omega)] at h2
  rw [List.take_of_length_le (by omega)] at h1
  rcases Nat.lt_or_ge x c with q | q
  · have := Nat.mul_le_mul_right (2 ^ (32 * n)) (Nat.succ_le_of_lt q)
    rw [Nat.succ_mul, Nat.mul_comm x] at this; omega
  · exact q

theorem lead_lt {l : List Nat} {n x c : Nat} (hn : l.length = n + 1) (hx : l[n]? = some x) (h : val l < c * 2 ^ (32 * n)) : x < c := by
  have h1 := val_take_succ hx
  rw [List.take_of_length_le (by omega)] at h1
  rcases Nat.lt_or_ge x c with q | q
  · exact q
  · have := Nat.mul_le_mul_right (2 ^ (32 * n)) q
    rw [Nat.mul_comm x] at this; omega

/-- Zero limbs at the top are dropped. -/
theorem wp_top {s : St σ} {p : W} {l : List Nat} (h : Src C s.mem p l) (hl : l.length < 2 ^ 32)
    {cond : List W → St σ → Option W} {body : List W → PM σ SR} (loc : W → List W) {k : List W → PM σ SR}
    (hc : ∀ w s, cond (loc w) s = some w)
    (hb : ∀ w, body (loc w) = PM.ev (fun s => ld32 C s.mem (p + (w - 1) <<< (2 : Nat))) fun v =>
      PM.seqS (if v = 0 then PM.pure (.norm (loc w)) else PM.pure (.brk (loc w))) k)
    (hk : ∀ w, k (loc w) = PM.pure (.norm (loc (w - 1))))
    {Q : SR → St σ → Prop} (hQ : ∀ c l', Src C s.mem p l' → l'.length ≤ l.length → Top l' → val l' = val l → Q (.norm (loc (nw l'.length))) ⟨s.mem, c, s.ffi⟩) :
    wp (PM.while cond body (loc (nw l.length))) Q X s := by
  refine wp_strip (m := s.mem) (c := s.clock) (fi := s.ffi) h (Nat.le_refl _) hl loc hc hb hk fun n' c' h1 h2 h3 => ?_
  have := hQ c' (l.take n') (h.take n') (by rw [List.length_take]; omega) h2 (by rw [h3, List.take_length])
  rwa [List.length_take, Nat.min_eq_left h1] at this

theorem Arr.toSrc {m0 m : W → W} {d : W} {N : Nat} {l : List Nat} (h : Arr C m0 m d N l) {n : Nat} (hn : n ≤ l.length) : Src C m d (l.take n) ∧ (l.take n).length = n :=
  ⟨h.src.take n, by rw [List.length_take]; omega⟩

theorem glob_rn (hC : Region.Dom C) : C.dom 68719478096 = true := hC.glob _ (by decide) (by decide) (by decide)

theorem rn_self (m : W → W) (v : W) : upd1 m 68719478096 v 68719478096 = v := upd1_self _ _ _

/-- An array apart from the number of limbs of the remainder. -/
theorem Src.rn {m : W → W} {p : W} {l : List Nat} (h : Src C m p l) (hp : p.toNat + 4 * l.length ≤ 68719478096 ∨ 68719478128 ≤ p.toNat) (v : W) : Src C (upd1 m 68719478096 v) p l :=
  h.congr fun a a1 a2 a3 => ld32_congr a1 (upd1_ne _ _ (ne_of_toNat (by have := align8_toNat a; have : (68719478096 : W).toNat = 68719478096 := rfl; omega)))

theorem cmp0 {a b : Nat} (h : cmpW a b = 0) : a < b := by
  rcases Nat.lt_trichotomy a b with c | c | c
  · exact c
  · rw [cmpW_eq c] at h; exact absurd h (by decide)
  · rw [cmpW_gt c] at h; exact absurd h (by decide)

theorem cmp1 {a b : Nat} (h : cmpW a b ≠ 0) : b ≤ a := by
  rcases Nat.lt_or_ge a b with c | c
  · exact absurd (cmpW_lt c) h
  · exact c

/-- The low bits of a limb. -/
theorem low_bits {x b : Nat} (hx : x < 2 ^ 32) (hb : b < 32) : (nw x &&& ((1 : W) <<< b - 1)).toNat = x % 2 ^ b := by
  have h1 : (2 : Nat) ^ b ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Nat.two_pow_pos b
  have o1 : (1 : W).toNat = 1 := rfl
  have e : ((1 : W) <<< b - 1).toNat = 2 ^ b - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, o1, Nat.shiftLeft_eq, Nat.one_mul]; omega
  rw [BitVec.toNat_and, e, nwT hx, Nat.and_two_pow_sub_one_eq_mod]

/-- What is known when the remainder is there. -/
def RemP (C : Ctx) (a b : List Nat) (pr : W) (m : W → W) : Prop := ∃ R, Src C m pr R ∧ Top R ∧ m 68719478096 = nw R.length ∧ R.length ≤ b.length ∧ val R = val a % val b

/-- The remainder stays when only the slot of the quotient changes. -/
theorem RemP.keep {a b : List Nat} {pr pq : W} {m m' : W → W} {N : Nat} (h : RemP C a b pr m) (hS : Slot C pq N) (hs : ∀ q : W, (q.toNat < pq.toNat ∨ pq.toNat + 4 * N ≤ q.toNat) → m' q = m q)
    (ap : Apt pr b.length pq N) (hq : 68719478128 ≤ pq.toNat) : RemP C a b pr m' := by
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := h
  refine ⟨R, r1.keep hs hS.al (by unfold Apt at ap; omega), r2, (hs _ (.inl ?_)).trans r3, r4, r5⟩
  have : (68719478096 : W).toNat = 68719478096 := rfl
  omega

/-- What the two arrays and the two areas need. -/
structure DHyp (C : Ctx) (m : W → W) (pa pb pq pr : W) (a b : List Nat) (kq kr : Nat) : Prop where
  ha : Src C m pa a
  hb : Src C m pb b
  ta : Top a
  tb : Top b
  b0 : 0 < b.length
  la : a.length ≤ 33554500
  lb : b.length ≤ 33554500
  q1 : 2 ≤ kq
  q2 : kq < 8
  r1 : 2 ≤ kr
  r2 : kr < 8
  hqr : kq ≠ kr
  eq : pq.toNat = SA kq
  er : pr.toNat = SA kr
  a8 : pa.toNat % 8 = 0
  hpa : pa.toNat + 4 * a.length ≤ 68719478096 ∨ 68719478128 ≤ pa.toNat
  aa : ∀ k, k = 0 ∨ k = 1 ∨ k = kq ∨ k = kr → Ap k pa a.length
  ab : ∀ k, k = 0 ∨ k = 1 ∨ k = kq ∨ k = kr → Ap k pb b.length

section
variable {s : St σ} {pa pb pq pr : W} {a b : List Nat} {kq kr : Nat}

theorem DHyp.bpos (H : DHyp C s.mem pa pb pq pr a b kq kr) : 0 < val b := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (H.tb.ge H.b0)

/-- The dividend is smaller. -/
theorem div_small (hC : Region.Dom C) (hD : DomS C) (H : DHyp C s.mem pa pb pq pr a b kq kr) (hlt : val a < val b) {s1 : St σ} (e1 : s1.mem = s.mem) (e2 : s1.ffi = s.ffi) {f : List W → List W} {vs : List W}
    (hv : (f vs).getD 2 0 = nw a.length) {Q : SR → St σ → Prop} (hQ : ∀ s', DPost C s a b kq kr pq pr 0 s' → Q (.retv 0) s') :
    wp (((Nm.l_bg_copy C pa pr (nw a.length)).call (fun _ => PM.pure (SR.norm (f vs))) PM.throw).seqS fun x => PM.upd (fun x_1 => st64 C x_1 68719478096 (x.getD 2 0)) (PM.pure (SR.retv 0))) Q X s1 := by
  have hr := slotK hD H.r2 H.er
  have la := H.la
  have ha1 : Src C s1.mem pa a := by rw [e1]; exact H.ha
  refine wp_seqS (wp_call ((bg_copy_wp (s := s1.dec) hr ha1 (by omega) (by omega) ((H.aa kr (by simp)).apt H.er)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s2 ⟨g1, hA⟩
  refine wp_pure ?_
  show wp (PM.upd _ _) _ _ _
  rw [hv]
  have er := H.er; have r1 := H.r1
  refine wp_st64 (glob_rn hC) (wp_pure (hQ _ ⟨g1.trans e2, fun q hq => ?_, ⟨[], nil_src (by rw [H.eq]; unfold SA; omega), by simp [Top], rfl, Nat.zero_le _, by rw [Nat.div_eq_of_lt hlt]; rfl⟩,
    ⟨a, hA.src.rn (.inr (by rw [er]; unfold SA; omega)) _, H.ta, ?_, ?_, by rw [Nat.mod_eq_of_lt hlt]⟩⟩))
  · have : (68719478096 : W).toNat = 68719478096 := rfl
    refine (upd1_ne _ _ (ne_of_toNat (by unfold DOut at hq; omega))).trans ((hA.same q (by unfold DOut at hq; omega)).trans ?_)
    show s1.mem q = _
    rw [e1]
  · exact rn_self s2.mem _
  · rcases Nat.lt_or_ge b.length a.length with c | c
    · have := H.ta.len H.hb.lim c; omega
    · exact c
end

set_option maxHeartbeats 1000000 in
/-- **`bg_divmod_raw`** -/
theorem bg_divmod_raw_wp (hC : Region.Dom C) (hD : DomS C) {s : St σ} {pa pb pq pr : W} {a b : List Nat} {kq kr : Nat} (H : DHyp C s.mem pa pb pq pr a b kq kr) :
    wp (Nm.l_bg_divmod_raw C pa (nw a.length) pb (nw b.length) pq pr) (DPost C s a b kq kr pq pr) X s := by
  show wp (Nm.s_bg_divmod_raw C _ _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_bg_divmod_raw]
  have la := H.la; have lb := H.lb; have b0 := H.b0; have q1 := H.q1; have q2 := H.q2; have r1 := H.r1; have r2 := H.r2; have eq := H.eq; have er := H.er
  have hqs := slotK hD H.q2 H.eq
  have hrs := slotK hD H.r2 H.er
  have hs0 : Slot C 138781130752 33555440 := slotK hD (k := 0) (by decide) rfl
  have hs1 : Slot C 138915352576 33555440 := slotK hD (k := 1) (by decide) rfl
  have rqA : Apt pr b.length pq 33555440 := (Ap.slot er (Ne.symm H.hqr) (by omega)).apt eq
  have qBig : 68719478128 ≤ pq.toNat := by rw [eq]; unfold SA; omega
  have rBig : 68719478128 ≤ pr.toNat := by rw [er]; unfold SA; omega
  have trn : (68719478096 : W).toNat = 68719478096 := rfl
  let T : List W := [pa, nw a.length, pb, nw b.length, pq, pr]
  refine wp_retS (wp_seqI (fun vs s' => vs = T ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ val b ≤ val a) ?_ ?_)
  · refine wp_call ((bg_cmp_raw_wp (s := s.dec) H.ha H.hb (by omega) (by omega) H.ta H.tb).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s1 ⟨e1, e2, rfl⟩
    refine wp_ite (fun z => wp_popS ?_) fun z => wp_pure ⟨rfl, e1, e2, cmp1 z⟩
    exact div_small hC hD H (cmp0 z) e1 e2 (f := id) rfl fun s' h => h
  rintro _ s1 ⟨rfl, e1, e2, hle⟩
  have ha1 : Src C s1.mem pa a := by rw [e1]; exact H.ha
  have hb1 : Src C s1.mem pb b := by rw [e1]; exact H.hb
  have hnn : b.length ≤ a.length := by
    rcases Nat.lt_or_ge a.length b.length with c | c
    · have := H.tb.len H.ha.lim c; omega
    · exact c
  refine wp_seqI (fun vs s' => vs = T ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) ?_ ?_
  · -- the divisor is a power of two
    refine wp_call ((bg_pow2_wp (s := s1.dec) hb1 H.tb b0 (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s2 ⟨g1, g2, p, rfl, p1, p2⟩
    have g1 : s2.mem = s.mem := g1.trans e1
    have g2 : s2.ffi = s.ffi := g2.trans e2
    refine wp_ite (fun z => wp_pure ⟨rfl, g1, g2⟩) fun z => wp_popS ?_
    have p0 : p ≠ 0 := fun e => z (by rw [e]; rfl)
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have hbv := p2 p0
    rw [Nat.add_sub_cancel] at hbv
    obtain ⟨u, hu⟩ : ∃ u, u = k / 32 := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = k % 32 := ⟨_, rfl⟩
    have hk : k = 32 * u + c := by omega
    have c32 : c < 32 := by omega
    rw [nw_pred', shr5 (by omega), and31 (by omega), ← hu, ← hc]
    have ua : u < a.length := by
      have h1 := val_lt H.ha.lim
      rw [hbv] at hle
      have : 2 ^ k < 2 ^ (32 * a.length) := by omega
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
      omega
    have ub : u + 1 ≤ b.length := by omega
    have ltk : (a.take u).length = u := by rw [List.length_take]; omega
    have cp := bg_copy_wp (X := X) (s := s2.dec) (l := a.take u) hrs (show Src C s2.mem pa _ by rw [g1]; exact H.ha.take u) (by omega) (by omega) (((H.aa kr (by simp)).mono (by omega)).apt er)
    rw [ltk] at cp
    let K : List W := nw c :: nw u :: nw k :: nw (k + 1) :: T
    refine wp_seqI (fun vs s' => vs = K ∧ s'.ffi = s.ffi ∧ Arr C s.mem s'.mem pr 33555440 (a.take u)) (wp_call (cp.imp ?_ fun _ _ _ x => wp_throw x)) ?_
    · rintro w s3 ⟨f1, f2⟩
      exact wp_pure ⟨rfl, f1.trans g2, by rw [← g1]; exact f2⟩
    rintro _ s3 ⟨rfl, f1, hA⟩
    have tc : (nw c).toNat = c := nwT (by omega)
    simp only [K, T, List.getD_cons_zero, List.getD_cons_succ, shl_off4, tc]
    refine wp_popS (wp_seqI (fun vs s' => ∃ R0, vs = nw R0.length :: K ∧ s'.ffi = s.ffi ∧ Arr C s.mem s'.mem pr 33555440 R0 ∧ R0.length ≤ b.length ∧ val R0 = val a % val b) ?_ ?_)
    · obtain ⟨x, hx⟩ := get_of ua
      have hxl := H.ha.lim.get hx
      have hmod : val a % val b = val (a.take u) + 2 ^ (32 * u) * (x % 2 ^ c) := by rw [hbv, hk, mod_split H.ha.lim (by omega), limb_mod hx (by omega)]
      refine wp_ite (fun z => wp_pure ⟨a.take u, by rw [ltk], f1, hA, by omega, ?_⟩) fun z => ?_
      · obtain rfl : c = 0 := nw_inj (by omega) (by decide) z
        rw [hmod]; simp [Nat.mod_one]
      · have ha3 : Src C s3.mem pa a := hA.out hrs H.ha ((H.aa kr (by simp)).apt er)
        refine wp_ev (a := nw x) (by exact ha3.rd hx) (wp_ite (fun _ => ?_) fun z => absurd (by omega) z)
        obtain ⟨m', g1, g2⟩ := hA.push hrs (by omega) (nw x &&& ((1 : W) <<< c - 1))
        rw [ltk] at g1
        rw [low_bits hxl c32, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hxl)] at g2
        refine wp_upd (m := m') (by exact g1) (wp_pure ⟨_, ?_, f1, g2, by rw [List.length_append, ltk]; exact ub, by rw [val_snoc, ltk, hmod]⟩)
        rw [List.length_append, ltk]
        exact congrArg (· :: K) (BitVec.ofNat_add _ _).symm
    rintro _ s4 ⟨R0, rfl, f4, hA4, lR, vR⟩
    refine wp_seqI (fun vs s' => ∃ R, vs = nw R.length :: K ∧ s'.mem = s4.mem ∧ s'.ffi = s.ffi ∧ Src C s4.mem pr R ∧ Top R ∧ R.length ≤ b.length ∧ val R = val a % val b) ?_ ?_
    · exact wp_top (s := s4) hA4.src (by omega) (fun w => w :: K) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun c' l' h1 h2 h3 h4 => ⟨l', rfl, rfl, f4, h1, h3, by omega, by rw [h4, vR]⟩
    rintro _ s5 ⟨R, rfl, f5, f6, sR, tR, lR', vR'⟩
    refine wp_st64 (glob_rn hC) ?_
    obtain ⟨m6, hm6⟩ : ∃ m6, m6 = upd1 s5.mem 68719478096 (nw R.length) := ⟨_, rfl⟩
    show wp _ _ _ ⟨upd1 s5.mem 68719478096 (nw R.length), _, _⟩
    rw [← hm6]
    have hP : RemP C a b pr m6 := by rw [hm6, f5]; exact ⟨R, sR.rn (.inr rBig) _, tR, rn_self _ _, lR', vR'⟩
    have ha6 : Src C m6 pa a := by rw [hm6, f5]; exact (hA4.out hrs H.ha ((H.aa kr (by simp)).apt er)).rn H.hpa _
    refine wp_call ((bg_shr_raw_wp (s := St.dec ⟨m6, _, _⟩) (sh := k) hqs ha6 (by omega) (by omega) (by decide) H.a8 ((H.aa kq (by simp)).apt eq)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s7 ⟨d1, out, n, hA7, d2, rfl, d3, d4, d5⟩
    obtain ⟨sq, lq⟩ := hA7.toSrc d3
    refine wp_pure ⟨d1.trans f6, fun q hq => ?_, ⟨out.take n, sq, d5, by rw [lq], by omega, by rw [d4, hbv]⟩, hP.keep hqs hA7.same rqA qBig⟩
    refine (hA7.same q (by unfold DOut at hq; omega)).trans ?_
    show m6 q = _
    rw [hm6, f5]
    exact (upd1_ne _ _ (ne_of_toNat (by unfold DOut at hq; omega))).trans (hA4.same q (by unfold DOut at hq; omega))
  rintro _ s2 ⟨rfl, g1, g2⟩
  have ha2 : Src C s2.mem pa a := by rw [g1]; exact H.ha
  have hb2 : Src C s2.mem pb b := by rw [g1]; exact H.hb
  clear e1 e2 ha1 hb1
  -- the general case
  refine wp_popS (wp_seqI (fun vs s' => ∃ Q, vs = nw Q.length :: T ∧ s'.ffi = s.ffi ∧ (∀ q, DOut kq kr q → s'.mem q = s.mem q) ∧ Src C s'.mem pq Q ∧ Q.length ≤ a.length ∧ val Q = val a / val b ∧ RemP C a b pr s'.mem) ?_ ?_)
  · refine wp_ite (fun z => ?_) fun z => ?_
    · -- one limb
      have b1 : b.length = 1 := nw_inj (by omega) (by decide) z
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp b1
      have hy : [y][0]? = some y := rfl
      have hyl := H.hb.lim.get hy
      have y0 : 0 < y := by have := H.bpos; rwa [val_one] at this
      have ry := hb2.rd hy
      rw [off4_zero, show pb + 0 = pb from BitVec.add_zero _] at ry
      refine wp_ev (a := nw y) (by exact ry) ?_
      refine wp_call ((bg_div1_raw_wp (s := s2.dec) hqs ha2 (by omega) y0 hyl (by omega) (by decide) ((H.aa kq (by simp)).apt eq)).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s3 ⟨f1, out, r, hA, lo, rfl, hv, hr⟩
      obtain ⟨m', g3, g4⟩ := (Arr.start (m := s3.mem) hrs).push hrs (by decide) (nw r)
      have hrl : r < 2 ^ 32 := by omega
      rw [List.nil_append, nwT hrl, Nat.mod_eq_of_lt hrl] at g4
      rw [List.length_nil, off4_zero, show pr + 0 = pr from BitVec.add_zero _] at g3
      obtain ⟨dq, dr⟩ := divmod_of hv hr
      have sm : ∀ q, DOut kq kr q → m' q = s.mem q := fun q hq => (g4.same q (by unfold DOut at hq; omega)).trans ((hA.same q (by unfold DOut at hq; omega)).trans (by show s2.mem q = _; rw [g1]))
      have sQ : Src C m' pq out := g4.out hrs hA.src ((Ap.slot eq H.hqr (by omega)).apt er)
      refine wp_upd (m := m') (by exact g3) (wp_popS (wp_seqI (fun vs s' => vs = nw r :: 0 :: T ∧ s'.ffi = s.ffi ∧ (∀ q, DOut kq kr q → s'.mem q = s.mem q) ∧ Src C s'.mem pq out ∧ RemP C a [y] pr s'.mem) ?_ ?_))
      · refine wp_ite (fun z => wp_st64 (glob_rn hC) (wp_pure ⟨rfl, f1.trans g2, fun q hq => ?_, sQ.rn (.inr qBig) _, [], nil_src (by rw [er]; unfold SA; omega), by simp [Top], rn_self m' _, Nat.zero_le _, ?_⟩))
          fun z => wp_st64 (glob_rn hC) (wp_pure ⟨rfl, f1.trans g2, fun q hq => ?_, sQ.rn (.inr qBig) _, [r], g4.src.rn (.inr rBig) _, ?_, ?_, Nat.le_refl _, ?_⟩)
        · exact (upd1_ne _ _ (ne_of_toNat (by unfold DOut at hq; omega))).trans (sm q hq)
        · obtain rfl : r = 0 := nw_inj hrl (by decide) z
          rw [val_one, ← dr]; rfl
        · exact (upd1_ne _ _ (ne_of_toNat (by unfold DOut at hq; omega))).trans (sm q hq)
        · have : r ≠ 0 := fun e => z (by rw [e]; rfl)
          simp [Top, this]
        · exact rn_self m' _
        · rw [val_one, val_one, ← dr]
      · rintro _ s4 ⟨rfl, h1, h2, h3, h4⟩
        exact wp_pure ⟨out, by rw [lo]; rfl, h1, h2, h3, by omega, by rw [val_one, ← dq], h4⟩
    · -- algorithm D
      have b2 : 2 ≤ b.length := by
        have : b.length ≠ 1 := fun e => z (by show nw b.length = 1; rw [e]; rfl)
        omega
      obtain ⟨n, hn⟩ : ∃ n, b.length = n + 2 := ⟨b.length - 2, by omega⟩
      obtain ⟨y, hy⟩ := get_of (l := b) (j := n + 1) (by omega)
      have hyl := H.hb.lim.get hy
      have y0 : 0 < y := by
        obtain ⟨x, hx, x0⟩ := last_of H.tb b0
        rw [show b.length - 1 = n + 1 by omega, hy] at hx
        obtain rfl := Option.some.inj hx
        omega
      have en : nw b.length - 1 = nw (n + 1) := by rw [hn]; exact nw_pred' _
      simp only [T, List.getD_cons_zero, List.getD_cons_succ, en, shl_off4]
      refine wp_ev (a := nw y) (by exact hb2.rd hy) (wp_call ((bg_len32_wp (s := s2.dec) hyl).imp ?_ fun _ _ _ x => wp_throw x))
      rintro w s3 ⟨rfl, l, rfl, l32, y1, y2, -⟩
      obtain ⟨l1, y2⟩ := y2 y0
      obtain ⟨sh, hsh⟩ : ∃ sh, sh = 32 - l := ⟨_, rfl⟩
      have es : (32 : W) - nw l = nw sh := by rw [hsh]; exact nwSub (a := 32) l32 (by decide)
      rw [es]
      have sh32 : sh / 32 = 0 := by omega
      have hp : 2 ^ (l - 1) * 2 ^ sh = 2 ^ 31 := by rw [← Nat.pow_add]; congr 1; omega
      have hps : (2 : Nat) ^ sh ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
      have S0 := Nat.two_pow_pos sh
      refine wp_popS (wp_call ((bg_shl_raw_wp (s := St.dec s2.dec) (sh := sh) hs0 ha2 (by omega) (by omega) (by omega) (by decide) ((H.aa 0 (by simp)).apt rfl)).imp ?_ fun _ _ _ x => wp_throw x))
      rintro w s4 ⟨f1, out, n1, hA, c1, rfl, c2, c3, c4, -⟩
      rw [sh32, Nat.add_zero] at c1 c3
      obtain ⟨sO, lO⟩ := hA.toSrc c2
      let V : List W := nw n1 :: nw sh :: nw l :: 0 :: T
      have hva := val_lt H.ha.lim
      refine wp_popS (wp_seqI (fun vs s' => vs = V ∧ s'.ffi = s.ffi ∧ ∃ O x, Arr C s.mem s'.mem 138781130752 33555440 O ∧ O.length = a.length + 1 ∧ O[a.length]? = some x ∧ x < 2 ^ 31 ∧ val O = val a * 2 ^ sh) ?_ ?_)
      · refine wp_ite (fun z => ?_) fun z => ?_
        · have en1 : n1 = a.length := nw_inj (by omega) (by omega) z
          subst en1
          have hA' : Arr C s.mem s4.mem 138781130752 33555440 (out.take a.length) := ⟨sO, fun q hq => (hA.same q hq).trans (congrFun g1 q)⟩
          obtain ⟨m', g3, g4⟩ := hA'.push hs0 (by omega) 0
          rw [lO] at g3
          refine wp_upd (m := m') (by exact g3) (wp_pure ⟨rfl, f1.trans g2, _, 0, g4, by rw [List.length_append, lO]; rfl, ?_, by decide, by rw [val_snoc, c4]; rfl⟩)
          rw [List.getElem?_append_right (by omega), lO, Nat.sub_self]; rfl
        · have en1 : n1 = a.length + 1 := by
            have : n1 ≠ a.length := fun e => z (by rw [e])
            omega
          subst en1
          obtain ⟨x, hx⟩ := get_of (l := out.take (a.length + 1)) (j := a.length) (by omega)
          refine wp_pure ⟨rfl, f1.trans g2, _, x, ⟨sO, fun q hq => (hA.same q hq).trans (congrFun g1 q)⟩, lO, hx, Nat.lt_of_lt_of_le (lead_lt lO hx ?_) hps, c4⟩
          rw [c4, Nat.mul_comm (2 ^ sh)]
          exact Nat.mul_lt_mul_of_pos_right hva S0
      rintro _ s5 ⟨rfl, f5, O, x, hA5, lO5, hx, hx31, vO⟩
      have hb5 : Src C s5.mem pb b := hA5.out hs0 H.hb ((H.ab 0 (by simp)).apt rfl)
      -- the divisor is normalised
      refine wp_seqI (fun vs s' => vs = V ∧ s'.ffi = s.ffi ∧ ∃ v, Arr C s5.mem s'.mem 138915352576 33555440 v ∧ v.length = b.length ∧ val v = val b * 2 ^ sh) ?_ ?_
      · refine wp_call ((bg_shl_raw_wp (s := s5.dec) (sh := sh) hs1 hb5 (by omega) (by omega) (by omega) (by decide) ((H.ab 1 (by simp)).apt rfl)).imp ?_ fun _ _ _ x => wp_throw x)
        rintro w s6 ⟨d1, o6, n6, hA6, d2, -, d3, d4, d5, d6⟩
        rw [sh32, Nat.add_zero] at d2 d4
        obtain ⟨s6', l6⟩ := hA6.toSrc d3
        have n6e : n6 = b.length := by
          rcases Nat.lt_or_ge b.length n6 with q | q
          · have h1 := (d6 H.tb).ge (by omega)
            rw [l6, show n6 - 1 = b.length by omega, d5] at h1
            obtain ⟨z', hz', -⟩ := last_of H.tb b0
            rw [show b.length - 1 = n + 1 by omega, hy] at hz'
            have h2 := val_take_succ hy
            have h3 := val_lt (H.hb.lim.take (n + 1))
            rw [List.length_take, Nat.min_eq_left (by omega)] at h3
            rw [show n + 1 + 1 = b.length by omega, List.take_length] at h2
            have h4 := Nat.mul_le_mul_left (2 ^ (32 * (n + 1))) (Nat.succ_le_of_lt y1)
            rw [Nat.mul_succ] at h4
            have h5 : val b < 2 ^ (32 * (n + 1)) * 2 ^ l := by omega
            have h6 := Nat.mul_lt_mul_of_pos_right h5 S0
            rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, show 32 * (n + 1) + (l + sh) = 32 * b.length by omega] at h6
            omega
          · omega
        subst n6e
        exact wp_pure ⟨rfl, d1.trans f5, _, ⟨s6', hA6.same⟩, l6, d5⟩
      rintro _ s6 ⟨rfl, f6, v, hA6, lv, vv⟩
      obtain ⟨vt, hvt⟩ := get_of (l := v) (j := n + 1) (by omega)
      have vt31 : 2 ^ 31 ≤ vt := by
        refine lead_ge hA6.src.lim (by omega) hvt ?_
        have h2 := val_take_succ hy
        rw [show n + 1 + 1 = b.length by omega, List.take_length] at h2
        have h3 := Nat.mul_le_mul_left (2 ^ (32 * (n + 1))) y2
        have h4 : 2 ^ (l - 1) * 2 ^ (32 * (n + 1)) ≤ val b := by rw [Nat.mul_comm]; omega
        have h5 := Nat.mul_le_mul_right (2 ^ sh) h4
        rw [vv, ← hp, Nat.mul_right_comm]; exact h5
      have a01 : ∀ {m}, m ≤ 33555440 → Ap 1 138781130752 m := fun hm => Ap.slot (j := 0) rfl (by decide) hm
      have a10 : ∀ {m}, m ≤ 33555440 → Ap 0 138915352576 m := fun hm => Ap.slot (j := 1) rfl (by decide) hm
      have kn := bg_knuth_wp (X := X) (s := s6.dec) (na := a.length) (n := n) (pq := pq) hC hs0 hqs (hA6.out hs1 hA5.src ((a01 (by omega)).apt rfl)) hA6.src lO5 (by omega) (by decide) (by omega) (by omega) hvt vt31 hx hx31
        ((a10 (by omega)).apt rfl) ((Ap.slot (j := 1) rfl (by omega) (by omega)).apt eq) ((Ap.slot (j := 0) rfl (by omega) (by omega)).apt eq) ((Ap.slot (k := 0) eq (by omega) (by omega)).apt rfl) (by decide) (by decide) qBig
      rw [lv] at kn
      refine wp_seqI (fun vs s' => vs = V ∧ ∃ O' Q, KInv C s6.dec s' 138781130752 pq 33555440 a.length O v 0 O' Q) (wp_call (kn.imp ?_ fun _ _ _ x => wp_throw x)) ?_
      · rintro w s7 ⟨O', Q, h⟩
        exact wp_pure ⟨rfl, O', Q, h⟩
      rintro _ s7 ⟨rfl, O', Q, h⟩
      have heq := h.eq; have hrest := h.rest
      have hseg : seg O' 0 v.length = O'.take b.length := by rw [seg, List.drop_zero, lv]
      rw [hseg] at hrest
      rw [List.drop_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, lv, vO, vv] at heq
      rw [vv] at hrest
      obtain ⟨u1, u2⟩ := unshift heq hrest S0
      obtain ⟨dq, dr⟩ := divmod_of u1 u2
      have lu := h.lu; have lq := h.lq
      rw [lv] at lq
      have ltb : (O'.take b.length).length = b.length := by rw [List.length_take]; omega
      have sr := bg_shr_raw_wp (X := X) (s := s7.dec) (sh := sh) (pr := pr) hrs (h.su.take b.length) (by omega) (by omega) (by decide) (by decide) ((Ap.slot (j := 0) (n := (O'.take b.length).length) rfl (by omega) (by omega)).apt er)
      rw [ltb] at sr
      refine wp_call (sr.imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s8 ⟨d1, o8, n8, hA8, d2, rfl, d3, d4, d5⟩
      obtain ⟨sR, lR⟩ := hA8.toSrc d3
      refine wp_st64 (glob_rn hC) (wp_pure ⟨Q, ?_, d1.trans (h.ffi.trans f6), fun q hq => ?_, ?_, by omega, dq, _, sR.rn (.inr rBig) _, d5, ?_, by omega, by rw [d4, dr]⟩)
      · show (nw a.length - nw b.length + 1) :: T = _
        rw [nwSub hnn (by omega), lq]
        exact congrArg (· :: T) (BitVec.ofNat_add _ _).symm
      · have k0 : (138781130752 : W).toNat = SA 0 := rfl
        have k1 : (138915352576 : W).toNat = SA 1 := rfl
        have k2 : SA 0 + 4 * 33555440 ≤ SA 1 := by decide
        have k3 : SA 1 + 4 * 33555440 ≤ SA 2 := by decide
        unfold DOut at hq
        exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans ((hA8.same q (by omega)).trans ((h.same q (by unfold KOut; omega)).trans ((hA6.same q (by omega)).trans (hA5.same q (by omega)))))
      · exact (hA8.out hrs h.sq ((Ap.slot eq H.hqr (by omega)).apt er)).rn (.inr qBig) _
      · rw [lR]; exact rn_self s8.mem _
  rintro _ s3 ⟨Q, rfl, h1, h2, h3, h4, h5, h6⟩
  refine wp_seqI (fun vs s' => ∃ Q', vs.getD 0 0 = nw Q'.length ∧ s'.mem = s3.mem ∧ s'.ffi = s3.ffi ∧ Src C s3.mem pq Q' ∧ Top Q' ∧ Q'.length ≤ a.length ∧ val Q' = val a / val b) ?_ ?_
  · exact wp_top (s := s3) h3 (by omega) (fun w => w :: T) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun c' l' k1 k2 k3 k4 => ⟨l', rfl, rfl, rfl, k1, k3, by omega, by rw [k4, h5]⟩
  rintro vs s4 ⟨Q', k0, k1, k2, k3, k4, k5, k6⟩
  rw [k0]
  exact wp_pure ⟨k2.trans h1, fun q hq => by rw [k1]; exact h2 q hq, ⟨Q', by rw [k1]; exact k3, k4, rfl, k5, k6⟩, by rw [k1]; exact h6⟩

end ConPanqueque.Lift.Big
#print axioms ConPanqueque.Lift.Big.bg_pow2_wp
#print axioms ConPanqueque.Lift.Big.bg_divmod_raw_wp
