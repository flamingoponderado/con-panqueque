import ConPanqueque.Lift.Trial.LnUtf
import ConPanqueque.Lift.Trial.BgParse

/-!
# Trial: the contents of a string

`fe_hex4` and `fe_jstr`: the characters of a string, one word each.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConPanqueque.Lift.Big (shl_or)
open ConLeche.Json

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem nw_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : nw a < nw b ↔ a < b := by rw [BitVec.lt_def, nw64 ha, nw64 hb]
theorem nw_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : nw a ≤ nw b ↔ a ≤ b := by rw [BitVec.le_def, nw64 ha, nw64 hb]
theorem nw_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : nw a = nw b ↔ a = b := ⟨fun h => by rw [← nw64 ha, h, nw64 hb], fun h => by rw [h]⟩

/-! ### Four hexadecimal digits -/

def hv (B : Nat → Nat) (k : Nat) : Nat := (hexValue? (UInt8.ofNat (B k))).getD 0

theorem hex_dig : ∀ b, b < 256 → (¬ (9 : W) < nw b - 48 → hexValue? (UInt8.ofNat b) = some (nw b - 48 : W).toNat ∧ (nw b - 48 : W).toNat < 16) ∧
    ((9 : W) < nw b - 48 → ¬ (5 : W) < (nw b ||| 32) - 97 → hexValue? (UInt8.ofNat b) = some ((nw b ||| 32) - 97 + 10 : W).toNat ∧ ((nw b ||| 32) - 97 + 10 : W).toNat < 16) := by
  decide +kernel

theorem shl_nw {v d b : Nat} (hb : b ≤ 40) (hd : d < 2 ^ b) (hw : v * 2 ^ b < 2 ^ 63) : nw v <<< b ||| nw d = nw (v * 2 ^ b + d) := by
  have p := Nat.two_pow_pos b
  have p4 : 2 ^ b ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) hb
  have hv : v < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right v p) hw
  apply BitVec.eq_of_toNat_eq
  rw [shl_or (by rw [nw64 (by omega)]; exact hd) (by rw [nw64 (by omega)]; omega), nw64 (by omega), nw64 (by omega), nw64 (by omega), Nat.mul_comm]

theorem fe_hex4_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n : Nat} (hr : RdOk C p n) {e : Nat} (he : e + 4 ≤ n) {s : St σ} :
    wp (Nm.l_fe_hex4 C (p + nw e)) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ v, w = nw v ∧ v < 65536 ∧ Hx (Bt s.mem p) e v) X s := by
  show wp (Nm.s_fe_hex4 C _).1 _ _ _
  dsimp only [Nm.s_fe_hex4]
  have hB := Bt_lt s.mem p
  refine wp_retS (wp_seqI (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ v, vs.getD 1 0 = nw v ∧ v < 65536 ∧ Hx (Bt s.mem p) e v) ?_ fun vs s' ⟨h1, h2, h3⟩ => wp_pure ⟨h1, h2, h3⟩)
  let g : Nat → Nat := hv fun k => Bt s.mem p (e + k)
  let f : Nat → Nat := fun k => Nat.rec 0 (fun k v => v * 16 + g k) k
  refine wp_while (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ i, i ≤ 4 ∧ vs = [nw i, nw (f i), p + nw e] ∧ f i < 16 ^ i ∧ ∀ a, a < i → hexValue? (UInt8.ofNat (Bt s.mem p (e + a))) = some (g a)) ?_
    ⟨rfl, rfl, 0, Nat.zero_le _, rfl, Nat.one_pos, fun a h => absurd h (Nat.not_lt_zero a)⟩
  rintro _ ⟨m1, k1, f1⟩ ⟨h1, h2, i, i4, rfl, hf, hg⟩
  dsimp only at h1 h2
  subst h1 h2
  refine ⟨if i < 4 then 1 else 0, by simp only [List.getD_cons_zero, show (4 : W) = nw 4 from rfl, nw_lt (a := i) (b := 4) (by omega) (by decide)], fun c => ?_, fun c => ?_⟩
  · have : ¬ i < 4 := fun z => by rw [ite_eq_left z] at c; exact absurd c (by decide)
    obtain rfl : i = 4 := by omega
    have h4 := hx_mk (B := Bt s.mem p) (e := e) (f := g) fun a ha => ⟨hB _, hg a ha⟩
    refine ⟨rfl, rfl, f 4, rfl, hf, ?_⟩
    have ef : f 4 = ((g 0 * 16 + g 1) * 16 + g 2) * 16 + g 3 := by show (((0 * 16 + g 0) * 16 + g 1) * 16 + g 2) * 16 + g 3 = _; omega
    rw [ef]; exact h4
  have i4 : i < 4 := Decidable.not_not.mp fun z => c (ite_eq_right z)
  obtain ⟨d1, d2⟩ := hex_dig _ (hB (e + i))
  have p4 : 16 ^ i ≤ 16 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  have step : ∀ (d : W) (V : List W), hexValue? (UInt8.ofNat (Bt s.mem p (e + i))) = some d.toNat ∧ d.toNat < 16 →
      popQ (fun vs => vs.tail.tail) (loopQ (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ i, i ≤ 4 ∧ vs = [nw i, nw (f i), p + nw e] ∧ f i < 16 ^ i ∧ ∀ a, a < i → hexValue? (UInt8.ofNat (Bt s.mem p (e + a))) = some (g a))
        (midQ (fun vs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ v, vs.getD 1 0 = nw v ∧ v < 65536 ∧ Hx (Bt s.mem p) e v) (retQ fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ v, w = nw v ∧ v < 65536 ∧ Hx (Bt s.mem p) e v)))
        (.norm [d, nw (Bt s.mem p (e + i)), nw i + 1, nw (f i) <<< (4 : Nat) ||| d, p + nw e]) ⟨s.mem, k1 - 1, s.ffi⟩ := fun d _ ⟨a1, a2⟩ => by
    have eg : g i = d.toNat := by show (hexValue? _).getD 0 = _; rw [a1]; rfl
    refine ⟨rfl, rfl, i + 1, i4, ?_, ?_, fun a ha => ?_⟩
    · show [nw i + 1, _, _] = _
      have : d = nw d.toNat := by unfold nw; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [show nw i + 1 = nw (i + 1) from (BitVec.ofNat_add _ _).symm, this, shl_nw (b := 4) (by decide) a2 (by omega), ← eg]
    · show f i * 16 + g i < _
      rw [eg, Nat.pow_succ]; omega
    · by_cases h : a = i
      · subst h; rw [eg]; exact a1
      · exact hg a (by omega)
  show wp _ _ _ _
  nrm
  refine wp_ev (hr.b (m := s.mem) (d := e + i) (nw_add p e i) (by omega)) ?_
  opn
  refine wp_ite (fun c1 => wp_ite (fun _ => bad_call hA hP _) fun c2 => wp_pure (wp_pure ?_)) fun c1 => wp_pure (wp_pure ?_)
  · exact step _ [] (d2 c1 c2)
  · exact step _ [] (d1 c1)

/-! ### A character in more than one byte -/

/-- The value after `i` of the bytes that follow. -/
def cv (B : Nat → Nat) (e b : Nat) : Nat → Nat
  | 0 => b
  | i + 1 => cv B e b i * 64 + (B (e + 1 + i) ^^^ 128)

theorem cont_byte : ∀ b, b < 256 → (nw b ^^^ 128 = nw (b ^^^ 128)) ∧ (b ^^^ 128 ≤ 63 → b = 128 + (b ^^^ 128)) := by decide +kernel

theorem lead_byte : ∀ b, b < 256 → (240 ≤ b → nw b &&& 15 = nw (b - 240)) ∧ (224 ≤ b → b < 240 → nw b &&& 15 = nw (b - 224)) ∧ (192 ≤ b → b < 224 → nw b &&& 31 = nw (b - 192)) := by decide +kernel

theorem chr_cv {B : Nat → Nat} {e b N mn : Nat} (hN : (N = 3 ∧ B e = 240 + b ∧ mn = 65536) ∨ (N = 2 ∧ B e = 224 + b ∧ b < 16 ∧ mn = 2048) ∨ (N = 1 ∧ B e = 192 + b ∧ b < 32 ∧ mn = 128))
    (h : ∀ i, i < N → B (e + 1 + i) = 128 + (B (e + 1 + i) ^^^ 128) ∧ B (e + 1 + i) ^^^ 128 ≤ 63) (h1 : mn ≤ cv B e b N) (h2 : cv B e b N ≤ 1114111) (h3 : cv B e b N < 55296 ∨ 57344 ≤ cv B e b N) :
    Chr B e (N + 1) (cv B e b N) := by
  rcases hN with ⟨rfl, a1, rfl⟩ | ⟨rfl, a1, a2, rfl⟩ | ⟨rfl, a1, a2, rfl⟩
  · exact chr4 a1 (h 0 (by decide)).1 (h 1 (by decide)).1 (h 2 (by decide)).1 (Nat.lt_succ_of_le (h 0 (by decide)).2) (Nat.lt_succ_of_le (h 1 (by decide)).2) (Nat.lt_succ_of_le (h 2 (by decide)).2) h1 h2
  · exact chr3 a1 (h 0 (by decide)).1 (h 1 (by decide)).1 a2 (Nat.lt_succ_of_le (h 0 (by decide)).2) (Nat.lt_succ_of_le (h 1 (by decide)).2) h1 h3
  · exact chr2 a1 (h 0 (by decide)).1 a2 (Nat.lt_succ_of_le (h 0 (by decide)).2) h1

/-! ### The short escapes -/

/-- The first of the tests. -/
theorem wp_esc {b c o q t k v : W} {K : List W → PM σ SR} {Q : SR → St σ → Prop} {s : St σ} (h : wp (K [b, if b = k then v else c, o, q, t]) Q X s) :
    wp ((if b = k then PM.pure (SR.norm [b, v, o, q, t]) else PM.pure (SR.norm [b, c, o, q, t])).seqS K) Q X s :=
  wp_seqS (wp_ite (fun z => wp_pure (by rw [ite_eq_left z] at h; exact h)) fun z => wp_pure (by rw [ite_eq_right z] at h; exact h))

/-- What the tests make of the byte after the backslash. -/
def escV (b : W) : W := if b = 116 then 9 else if b = 114 then 13 else if b = 110 then 10 else if b = 102 then 12 else if b = 98 then 8 else if b = 47 then 47 else if b = 92 then 92 else if b = 34 then 34 else 4294967295

theorem escV_spec {b : Nat} (hb : b < 256) (h : escV (nw b) ≠ 4294967295) : ∃ (x : UInt8) (c : Char), b = x.toNat ∧ ShortEscape x c ∧ escV (nw b) = nw c.toNat := by
  have k : ∀ (w : W) j, j < 256 → w = nw j → nw b = w → b = j := fun w j hj e z => (nw_eq (by omega) (by omega)).1 (z.trans e)
  unfold escV at h ⊢
  by_cases c1 : b = 116
  · subst c1; exact ⟨_, _, rfl, .tab, by decide⟩
  by_cases c2 : b = 114
  · subst c2; exact ⟨_, _, rfl, .carriageReturn, by decide⟩
  by_cases c3 : b = 110
  · subst c3; exact ⟨_, _, rfl, .linefeed, by decide⟩
  by_cases c4 : b = 102
  · subst c4; exact ⟨_, _, rfl, .formfeed, by decide⟩
  by_cases c5 : b = 98
  · subst c5; exact ⟨_, _, rfl, .backspace, by decide⟩
  by_cases c6 : b = 47
  · subst c6; exact ⟨_, _, rfl, .slash, by decide⟩
  by_cases c7 : b = 92
  · subst c7; exact ⟨_, _, rfl, .backslash, by decide⟩
  by_cases c8 : b = 34
  · subst c8; exact ⟨_, _, rfl, .quote, by decide⟩
  exact absurd (by
    rw [ite_eq_right (mt (k 116 116 (by decide) rfl) c1), ite_eq_right (mt (k 114 114 (by decide) rfl) c2), ite_eq_right (mt (k 110 110 (by decide) rfl) c3), ite_eq_right (mt (k 102 102 (by decide) rfl) c4),
      ite_eq_right (mt (k 98 98 (by decide) rfl) c5), ite_eq_right (mt (k 47 47 (by decide) rfl) c6), ite_eq_right (mt (k 92 92 (by decide) rfl) c7), ite_eq_right (mt (k 34 34 (by decide) rfl) c8)]) h

/-! ### The string -/

/-- The characters read from `d` on are at `out`. -/
structure JsI (C : Ctx) (p : W) (d : Nat) (out : W) (s s' : St σ) (k : Nat) (l : List Nat) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, (q.toNat < out.toNat ∨ out.toNat + 1073741824 ≤ q.toNat) → s'.mem q = s.mem q
  txt : Chrs (Bt s.mem p) d k l
  len : l.length ≤ 268435452
  args : ArgsAt C s'.mem out (l.map nw)

/-- The string is read: its text ends with the quote at `d + k`. -/
def JsP (C : Ctx) (p : W) (d : Nat) (out : W) (s : St σ) (w : W) (s' : St σ) : Prop :=
  ∃ k l m1, w = nw l.length ∧ JsI C p d out s ⟨m1, s'.clock, s'.ffi⟩ k l ∧ s'.mem = upd1 m1 68719483392 (p + nw (d + k + 1)) ∧ Bt s.mem p (d + k) = 34

theorem fe_jstr_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {p : W} {n z : Nat} (hr : RdOk C p n) (hzn : z + 64 ≤ n) (hp : p.toNat + n ≤ 86973087744)
    {s : St σ} (hz : Bt s.mem p z = 0) {d : Nat} (hd : d ≤ z) {out : W} (o1 : 86973087744 ≤ out.toNat) (o2 : out.toNat + 1073741824 ≤ 335007449088) (o8 : out.toNat % 8 = 0) :
    wp (Nm.l_fe_jstr C (p + nw d) out) (JsP C p d out s) X s := by
  show wp (Nm.s_fe_jstr C _ _).1 _ _ _
  dsimp only [Nm.s_fe_jstr]
  have hB := Bt_lt s.mem p
  refine wp_retS (wp_seqI (fun vs s' => ∃ k l, vs = [slot4 out l.length, p + nw (d + k), out] ∧ JsI C p d out s s' k l ∧ Bt s.mem p (d + k) = 34) ?_ ?_)
  · refine wp_while (fun vs s' => ∃ k l, vs = [slot4 out l.length, p + nw (d + k), out] ∧ JsI C p d out s s' k l) ?_
      ⟨0, [], by rw [show slot4 out ([] : List Nat).length = out from BitVec.add_zero _]; rfl, rfl, fun _ _ => rfl, .nil _ _, Nat.zero_le _, ⟨by omega, by simp only [List.map_nil, List.length_nil]; omega, fun _ _ h => nomatch h⟩⟩
    rintro _ ⟨m1, k1, f1⟩ ⟨k, l, rfl, J⟩
    refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
    obtain ⟨jf, js, jt, jl, ja⟩ := J
    dsimp only at jf js ja
    have eB : ∀ k, k < n → Bt m1 p k = Bt s.mem p k := fun k hk => Bt_congr hp (fun q hq => js q (by omega)) hk
    have dz : d + k ≤ z := by
      obtain ⟨t, _, -, t2, t3, t4, -⟩ := jt
      refine Nat.not_lt.mp fun c => ?_
      have hi : z - d < t.length := by omega
      have e := t3 (z - d) hi
      rw [show d + (z - d) = z by omega, hz] at e
      exact (t4 _ (List.getElem_mem hi)).1 (UInt8.toNat_inj.mp e.symm)
    have rb : ∀ {q : W} {j}, q = p + nw j → j < n → ld8 C m1 q = some (nw (Bt s.mem p j)) := fun hq hj => by rw [← eB _ hj]; exact hr.b hq hj
    obtain ⟨e, he⟩ : ∃ e, e = d + k := ⟨_, rfl⟩
    rw [← he] at dz ⊢
    obtain ⟨o, ho⟩ : ∃ o, o = slot4 out l.length := ⟨_, rfl⟩
    rw [← ho]
    show wp _ _ _ _
    nrm
    refine wp_ev (rb rfl (by omega)) (wp_popS (wp_seqS (wp_ite (fun c1 => wp_pure ?_) fun c1 => wp_pure ?_)))
    · refine ⟨k, l, by rw [ho, he]; rfl, ⟨jf, js, jt, jl, ja⟩, ?_⟩
      rw [← he]; exact (nw_eq (by have := hB e; omega) (by decide)).1 c1
    show wp _ _ _ _
    nrm
    have hb0 := hB e
    generalize hb : Bt s.mem p e = b at *
    refine wp_ite (fun _ => bad_call hA hP _) fun c2 => ?_
    have c2 : 32 ≤ b := Nat.not_lt.mp fun h => c2 ((nw_lt (by omega) (by decide)).2 h)
    have c1 : b ≠ 34 := fun h => c1 ((nw_eq (by omega) (by decide)).2 h)
    -- one character
    refine wp_seqI (fun vs s' => s'.mem = m1 ∧ s'.ffi = f1 ∧ ∃ j v, vs = [nw v, o, p + nw (e + j), out] ∧ Chr (Bt s.mem p) e j v) ?_ ?_
    · refine wp_ite (fun c3 => ?_) fun c3 => ?_
      · -- an escape
        have c3 : b = 92 := (nw_eq (by omega) (by decide)).1 c3
        subst c3
        have hb1 := hB (e + 1)
        refine wp_ev (rb (nw_add p e 1) (by omega)) (wp_popS (wp_esc ?_))
        generalize hbb : Bt s.mem p (e + 1) = b1 at *
        iterate 7
          show wp _ _ _ _
          nrm
          refine wp_esc ?_
        show wp _ _ _ _
        nrm
        rw [← escV, show p + nw e + 2 = p + nw (e + 2) from nw_add p e 2]
        refine wp_seqI (fun vs s' => s'.mem = m1 ∧ s'.ffi = f1 ∧ ∃ w j, vs = [nw b1, w, o, p + nw (e + j), out] ∧ (w ≠ 4294967295 → ∃ v, w = nw v ∧ Chr (Bt s.mem p) e j v)) ?_ ?_
        · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, _, 2, rfl, fun h => ?_⟩
          rotate_left
          · obtain ⟨x, c, a1, a2, a3⟩ := escV_spec hb1 h
            exact ⟨_, a3, chr_esc hb (hbb.trans a1) a2⟩
          have q : b1 = 117 := (nw_eq (by omega) (by decide)).1 q
          subst q
          have hrx : ∀ {i}, i < n → Bt m1 p i = Bt s.mem p i := fun h => eB _ h
          have hxc : ∀ {i v}, i + 4 ≤ n → Hx (Bt m1 p) i v → Hx (Bt s.mem p) i v := fun hi ⟨t, a1, a2, a3, a4⟩ => ⟨t, a1, a2, fun a ha => by rw [← eB _ (by omega)]; exact a3 a ha, a4⟩
          refine wp_seqS (wp_call ((fe_hex4_wp hA hP hr (e := e + 2) (by omega)).imp ?_ fun _ _ _ x => wp_throw x))
          rintro _ ⟨m2, k2, f2⟩ ⟨h1, h2, v, rfl, v16, hv⟩
          dsimp only [St.dec] at h1 h2 hv
          subst h1 h2
          have hvv := hxc (by omega) hv
          refine wp_pure ?_
          show wp _ _ _ _
          nrm
          rw [show p + nw (e + 2) + 4 = p + nw (e + 6) from nw_add p _ 4]
          refine wp_ite (fun d1 => ?_) fun d1 => wp_pure ⟨rfl, rfl, _, 6, rfl, fun _ => ⟨v, rfl, chr_u hb hbb hvv v16 (.inl (Nat.not_le.mp fun h => d1 ((nw_le (by decide) (by omega)).2 h)))⟩⟩
          have d1 : 55296 ≤ v := (nw_le (by decide) (by omega)).1 d1
          refine wp_ite (fun d2 => ?_) fun d2 => wp_pure ⟨rfl, rfl, _, 6, rfl, fun _ => ⟨v, rfl, chr_u hb hbb hvv v16 (.inr (Nat.not_lt.mp fun h => d2 ((nw_lt (by omega) (by decide)).2 h)))⟩⟩
          refine wp_ite (fun _ => bad_call hA hP _) fun d3 => ?_
          have d3 : v < 56320 := Nat.not_le.mp fun h => d3 ((nw_le (by decide) (by omega)).2 h)
          refine wp_ev (rb rfl (by omega)) (wp_ite (fun _ => bad_call hA hP _) fun d4 => ?_)
          have d4 : Bt s.mem p (e + 6) = 92 := (nw_eq (by have := hB (e + 6); omega) (by decide)).1 (Decidable.not_not.mp d4)
          refine wp_ev (rb (nw_add p (e + 6) 1) (by omega)) (wp_ite (fun _ => bad_call hA hP _) fun d5 => ?_)
          have d5 : Bt s.mem p (e + 7) = 117 := (nw_eq (by have := hB (e + 7); omega) (by decide)).1 (Decidable.not_not.mp d5)
          rw [show p + nw (e + 6) + 2 = p + nw (e + 8) from nw_add p _ 2, show p + nw (e + 6) + 6 = p + nw (e + 12) from nw_add p _ 6]
          refine wp_call ((fe_hex4_wp hA hP hr (e := e + 8) (by omega)).imp ?_ fun _ _ _ x => wp_throw x)
          rintro _ ⟨m3, k3, f3⟩ ⟨h1, h2, w, rfl, w16, hw⟩
          dsimp only [St.dec] at h1 h2 hw
          subst h1 h2
          have hw := hxc (by omega) hw
          refine wp_ite (fun _ => wp_popS (bad_call hA hP _)) fun d6 => wp_ite (fun _ => wp_popS (bad_call hA hP _)) fun d7 => wp_pure ?_
          have d6 : 56320 ≤ w := Nat.not_lt.mp fun h => d6 ((nw_lt (by omega) (by decide)).2 h)
          have d7 : w < 57344 := Nat.not_le.mp fun h => d7 ((nw_le (by decide) (by omega)).2 h)
          refine ⟨rfl, rfl, _, 12, rfl, fun _ => ⟨_, ?_, chr_pair hb hbb hvv d4 d5 hw d1 d3 d6 d7⟩⟩
          apply BitVec.eq_of_toNat_eq
          have e1 : (nw v - 55296 : W) = nw (v - 55296) := by
            obtain ⟨x, rfl⟩ : ∃ x, v = x + 55296 := ⟨v - 55296, by omega⟩
            rw [Nat.add_sub_cancel, show nw (x + 55296) = nw x + 55296 from BitVec.ofNat_add _ _, BitVec.add_sub_cancel]
          have e2 : (nw w - 56320 : W) = nw (w - 56320) := by
            obtain ⟨x, rfl⟩ : ∃ x, w = x + 56320 := ⟨w - 56320, by omega⟩
            rw [Nat.add_sub_cancel, show nw (x + 56320) = nw x + 56320 from BitVec.ofNat_add _ _, BitVec.add_sub_cancel]
          rw [e1, e2, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, nw64 (by omega), nw64 (by omega), nw64 (by omega), Nat.shiftLeft_eq, show (65536 : W).toNat = 65536 from rfl]; omega
        · rintro _ ⟨m2, k2, f2⟩ ⟨h1, h2, w, j, rfl, hw⟩
          dsimp only at h1 h2
          subst h1 h2
          show wp _ _ _ _
          nrm
          refine wp_ite (fun _ => bad_call hA hP _) fun d1 => wp_pure ?_
          obtain ⟨v, rfl, hv⟩ := hw d1
          exact ⟨rfl, rfl, j, v, rfl, hv⟩
      have c3 : b ≠ 92 := fun h => c3 ((nw_eq (by omega) (by decide)).2 h)
      refine wp_ite (fun c4 => wp_pure ⟨rfl, rfl, 1, b, by rw [show p + nw e + 1 = p + nw (e + 1) from nw_add p e 1], chr1 hb c2 ((nw_lt (by omega) (by decide)).1 c4) c1 c3⟩) fun c4 => ?_
      have c4 : 128 ≤ b := Nat.not_lt.mp fun h => c4 ((nw_lt (by omega) (by decide)).2 h)
      obtain ⟨l1, l2, l3⟩ := lead_byte b hb0
      -- the first byte
      refine wp_popS (wp_seqI (fun vs s' => s'.mem = m1 ∧ s'.ffi = f1 ∧ ∃ N b' mn, vs = [nw mn, nw N, nw b', o, p + nw e, out] ∧ ((N = 3 ∧ Bt s.mem p e = 240 + b' ∧ mn = 65536) ∨ (N = 2 ∧ Bt s.mem p e = 224 + b' ∧ b' < 16 ∧ mn = 2048) ∨ (N = 1 ∧ Bt s.mem p e = 192 + b' ∧ b' < 32 ∧ mn = 128))) ?_ ?_)
      · rw [hb]
        refine wp_ite (fun q => ?_) fun q => wp_ite (fun q' => ?_) fun q' => wp_ite (fun q'' => ?_) fun _ => bad_call hA hP _
        · have q : 240 ≤ b := (nw_le (by decide) (by omega)).1 q
          exact wp_pure ⟨rfl, rfl, 3, b - 240, 65536, by rw [l1 q]; rfl, .inl ⟨rfl, by omega, rfl⟩⟩
        · have q : ¬ 240 ≤ b := fun h => q ((nw_le (by decide) (by omega)).2 h)
          have q' : 224 ≤ b := (nw_le (by decide) (by omega)).1 q'
          exact wp_pure ⟨rfl, rfl, 2, b - 224, 2048, by rw [l2 q' (by omega)]; rfl, .inr (.inl ⟨rfl, by omega, by omega, rfl⟩)⟩
        · have q' : ¬ 224 ≤ b := fun h => q' ((nw_le (by decide) (by omega)).2 h)
          have q'' : 192 ≤ b := (nw_le (by decide) (by omega)).1 q''
          exact wp_pure ⟨rfl, rfl, 1, b - 192, 128, by rw [l3 q'' (by omega)]; rfl, .inr (.inr ⟨rfl, by omega, by omega, rfl⟩)⟩
      rintro _ ⟨m2, k2, f2⟩ ⟨h1, h2, N, b', mn, rfl, hN⟩
      dsimp only at h1 h2
      subst h1 h2
      have bN : N ≤ 3 ∧ b' < 32 ∧ mn < 2 ^ 32 := by omega
      have cvl : ∀ i, i ≤ N → (∀ a, a < i → Bt s.mem p (e + 1 + a) ^^^ 128 ≤ 63) → cv (Bt s.mem p) e b' i < 32 * 64 ^ i := by
        intro i
        induction i with
        | zero => intro _ _; show b' < _; omega
        | succ i ih => intro h1 h2; have := ih (by omega) fun a ha => h2 a (by omega); have := h2 i (by omega); show _ * 64 + _ < _; rw [Nat.pow_succ]; omega
      have cvu : ∀ i, i ≤ N → (∀ a, a < i → Bt s.mem p (e + 1 + a) ^^^ 128 ≤ 63) → cv (Bt s.mem p) e b' i < 2 ^ 24 := fun i hi h => by
        have := cvl i hi h
        have p3 : 64 ^ i ≤ 64 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      show wp _ _ _ _
      nrm
      -- the bytes that follow
      refine wp_seqI (fun vs s' => s'.mem = m2 ∧ s'.ffi = f2 ∧ vs = [nw mn, 0, nw (cv (Bt s.mem p) e b' N), o, p + nw (e + (N + 1)), out] ∧ ∀ a, a < N → Bt s.mem p (e + 1 + a) ^^^ 128 ≤ 63) ?_ ?_
      · refine wp_while (fun vs s' => s'.mem = m2 ∧ s'.ffi = f2 ∧ ∃ i, i ≤ N ∧ vs = [nw mn, nw (N - i), nw (cv (Bt s.mem p) e b' i), o, p + nw (e + 1 + i), out] ∧ ∀ a, a < i → Bt s.mem p (e + 1 + a) ^^^ 128 ≤ 63) ?_
          ⟨rfl, rfl, 0, Nat.zero_le _, by rw [show p + nw e + 1 = p + nw (e + 1) from nw_add p e 1]; rfl, fun a h => absurd h (Nat.not_lt_zero a)⟩
        rintro _ ⟨m3, k3, f3⟩ ⟨h1, h2, i, iN, rfl, hi⟩
        dsimp only at h1 h2
        subst h1 h2
        refine ⟨nw (N - i), rfl, fun c => ?_, fun c => ?_⟩
        · have c := (nw_eq (b := 0) (by omega) (by decide)).1 c
          obtain rfl : i = N := by omega
          exact ⟨rfl, rfl, by rw [Nat.sub_self, Nat.add_assoc e 1, Nat.add_comm 1]; rfl, hi⟩
        have c : N - i ≠ 0 := fun h => c (by rw [h]; rfl)
        show wp _ _ _ _
        nrm
        obtain ⟨g1, g2⟩ := cont_byte _ (hB (e + 1 + i))
        refine wp_ev (rb rfl (by omega)) (wp_ite (fun _ => wp_popS (bad_call hA hP _)) fun c5 => ?_)
        rw [g1] at c5
        have x8 : Bt s.mem p (e + 1 + i) ^^^ 128 < 2 ^ 8 := Nat.xor_lt_two_pow (hB _) (by decide)
        have c5 : Bt s.mem p (e + 1 + i) ^^^ 128 ≤ 63 := Nat.not_lt.mp fun h => c5 ((nw_lt (by decide) (by omega)).2 h)
        refine wp_pure ⟨rfl, rfl, i + 1, by omega, ?_, fun a ha => ?_⟩
        · have := cvu i iN hi
          rw [g1, shl_nw (b := 6) (by decide) (by omega) (by omega), show p + nw (e + 1 + i) + 1 = p + nw (e + 1 + (i + 1)) from nw_add p _ 1]
          have e1 : nw (N - i) - 1 = nw (N - (i + 1)) := by
            obtain ⟨x, hx⟩ : ∃ x, N - i = x + 1 := ⟨N - i - 1, by omega⟩
            rw [hx, show N - (i + 1) = x by omega, show nw (x + 1) = nw x + 1 from BitVec.ofNat_add _ _, BitVec.add_sub_cancel]
          rw [e1]; rfl
        · by_cases h : a = i
          · subst h; exact c5
          · exact hi a (by omega)
      rintro _ ⟨m3, k3, f3⟩ ⟨h1, h2, rfl, hi⟩
      dsimp only at h1 h2
      subst h1 h2
      have cu := cvu N (Nat.le_refl _) hi
      show wp _ _ _ _
      nrm
      refine wp_ite (fun _ => bad_call hA hP _) fun d1 => wp_ite (fun _ => bad_call hA hP _) fun d2 => ?_
      have d1 : mn ≤ cv (Bt s.mem p) e b' N := Nat.not_lt.mp fun h => d1 ((nw_lt (by omega) (by omega)).2 h)
      have d2 : cv (Bt s.mem p) e b' N ≤ 1114111 := Nat.not_lt.mp fun h => d2 ((nw_lt (by decide) (by omega)).2 h)
      have fin := chr_cv hN (fun i h => ⟨(cont_byte _ (hB _)).2 (hi i h), hi i h⟩) d1 d2
      refine wp_ite (fun d3 => wp_ite (fun _ => bad_call hA hP _) fun d4 => wp_pure ?_) fun d3 => wp_pure ?_
      · exact ⟨rfl, rfl, N + 1, _, rfl, fin (.inr (Nat.not_lt.mp fun h => d4 ((nw_lt (by omega) (by decide)).2 h)))⟩
      · exact ⟨rfl, rfl, N + 1, _, rfl, fin (.inl (Nat.not_le.mp fun h => d3 ((nw_le (by decide) (by omega)).2 h)))⟩
    -- it is kept
    rintro _ ⟨m2, k2, f2⟩ ⟨h1, h2, j, v, rfl, hv⟩
    dsimp only at h1 h2
    subst h1 h2
    show wp _ _ _ _
    nrm
    have es : o - out = nw (4 * l.length) := by rw [ho]; show out + _ - out = _; rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
    refine wp_ite (fun _ => wp_throw (hX _)) fun c6 => ?_
    rw [es] at c6
    have c6 : 4 * l.length < 1073741808 := Nat.not_le.mp fun h => c6 ((nw_le (by decide) (by omega)).2 h)
    have ll : (l.map nw).length = l.length := List.length_map ..
    have v32 := hv.lt
    obtain ⟨m', g1, g2, g3⟩ := Nd.snoc_st hA ja (v := nw v) (by rw [nw64 (by omega)]; exact v32) (by omega) (by omega)
    rw [ll, ← ho] at g1 g3
    have to : o.toNat = out.toNat + 4 * l.length := by rw [ho]; exact slot4_toNat (n := l.length) (by omega) (Nat.le_refl _)
    refine wp_upd g1 (wp_pure ⟨k + j, l ++ [v], ?_, jf, fun q hq => ?_, ?_, by rw [List.length_append]; show l.length + 1 ≤ _; omega, by rw [List.map_append]; exact g2⟩)
    · rw [List.length_append, he, Nat.add_assoc, ho]
      show [slot4 out l.length + 4, _, _] = [slot4 out (l.length + 1), _, _]
      rw [ConPanqueque.Lift.Memo.slot4_succ]
    · refine (g3 q fun c => ?_).trans (js q hq)
      have := align8_toNat o; rw [c] at hq; omega
    · exact jt.snoc (by rw [← he]; exact hv)
  · rintro _ ⟨m1, k1, f1⟩ ⟨k, l, rfl, J, h34⟩
    nrm
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨k, l, m1, ?_, J, ?_, h34⟩)
    · have := J.len
      have es : slot4 out l.length - out = nw (4 * l.length) := by show out + _ - out = _; rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
      rw [es]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, nw64 (by omega), nw64 (by omega), Nat.shiftRight_eq_div_pow]; omega
    · rw [show p + nw (d + k) + 1 = p + nw (d + k + 1) from nw_add p _ 1]

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.fe_hex4_wp
#print axioms ConPanqueque.Lift.Txt.escV_spec
#print axioms ConPanqueque.Lift.Txt.fe_jstr_wp
