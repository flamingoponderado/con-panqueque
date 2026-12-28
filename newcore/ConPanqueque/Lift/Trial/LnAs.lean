import ConPanqueque.Lift.Trial.LnEnc

/-!
# Trial: reading on after a call

A call between two reads writes outside the input. `RdAs C p n m0 m`: what is read in the memory `m` is the text of `m0`.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche.Json

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

structure RdAs (C : Ctx) (p : W) (n : Nat) (m0 m : W → W) : Prop where
  ok : RdOk C p n
  h0 : 69793218560 ≤ p.toNat
  h1 : p.toNat + n ≤ 86973087744
  same : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86973087744 → m q = m0 q

section
variable {m0 m : W → W} {p : W} {n : Nat}

theorem RdAs.lt (h : RdAs C p n m0 m) : p.toNat + n + 64 < 2 ^ 64 := h.ok.lt
theorem RdAs.bt (h : RdAs C p n m0 m) {k : Nat} (hk : k < n) : Bt m p k = Bt m0 p k := Bt_same h.h0 h.h1 h.same hk

theorem RdAs.w (h : RdAs C p n m0 m) {q : W} {d : Nat} (hq : q = p + nw d) {c : W} (o : Nat) (hc : c = nw o) (ho : o % 8 = 0) (hd : d + o < n) :
    ld64 C m ((q &&& 18446744073709551608) + c) = some (wd m0 p d o) := by
  rw [h.ok.w hq o hc ho hd]
  have e1 := off_nat (p := p) (k := d) (by have := h.h1; omega)
  have e2 := off_nat (p := p) (k := d + o) (by have := h.h1; omega)
  have := align8_toNat (p + nw (d + o)); have := h.h0; have := h.h1
  unfold wd
  rw [al_add ho (by omega), nw_add, h.same _ (by omega) (by omega)]

theorem RdAs.w0 (h : RdAs C p n m0 m) {q : W} {d : Nat} (hq : q = p + nw d) (hd : d < n) : ld64 C m (q &&& 18446744073709551608) = some (wd m0 p d 0) := by
  have := h.w hq (c := 0) 0 rfl rfl hd
  rwa [show (q &&& 18446744073709551608) + (0 : W) = q &&& 18446744073709551608 from BitVec.add_zero _] at this

theorem RdAs.b (h : RdAs C p n m0 m) {q : W} {d : Nat} (hq : q = p + nw d) (hd : d < n) : ld8 C m q = some (nw (Bt m0 p d)) := by
  rw [← h.bt hd]; exact h.ok.b hq hd

theorem RdAs.win {mm : W → W} (h : RdAs C p n m0 mm) {m : W → W} {q : W} {d : Nat} (hq : q = p + nw d) (o o' : Nat) (ho : o % 8 = 0) (e : o' = o + 8) (hd : d + o < n) :
    (wd m p d o >>> ((q &&& 7) <<< (3 : Nat)).toNat ||| wd m p d o' <<< (1 : Nat) <<< (63 ^^^ (q &&& 7) <<< (3 : Nat)).toNat).toNat = W8 (Bt m p) (d + o) := h.ok.win hq o o' ho e hd

theorem RdAs.next (h : RdAs C p n m0 m) {m' : W → W} (e : ∀ q : W, 69793218560 ≤ q.toNat → q.toNat < 86973087744 → m' q = m q) : RdAs C p n m0 m' :=
  ⟨h.ok, h.h0, h.h1, fun q a b => (e q a b).trans (h.same q a b)⟩
end

/-- The state after reads of numbers: only the cell with the place has changed. -/
structure QF (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, q ≠ 68719483392 → s'.mem q = s.mem q

theorem QF.rd {s s' : St σ} (h : QF s s') {p : W} {n : Nat} (hr : RdOk C p n) (h0 : 69793218560 ≤ p.toNat) (h1 : p.toNat + n ≤ 86973087744) : RdAs C p n s.mem s'.mem :=
  ⟨hr, h0, h1, fun q a _ => h.same q fun c => by rw [c] at a; exact absurd a (by decide)⟩

theorem Ats.of {B B' : Nat → Nat} {d n : Nat} {l : List UInt8} (h : Ats B d l) (hB : ∀ k, k < n → B k = B' k) (hl : d + l.length ≤ n) : Ats B' d l := fun i hi => by rw [← hB _ (by omega)]; exact h i hi

/-- **A number of at most fourteen digits after the text `l`.** -/
theorem rd_at (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {p : W} {n z : Nat} (hr : RdOk C p n) (h0 : 69793218560 ≤ p.toNat) (h1 : p.toNat + n ≤ 86973087744) (hzn : z < n) {s s' : St σ} (hz : Bt s.mem p z = 0) (hq : QF s s')
    {l : List UInt8} {d : Nat} (T : At (Bt s.mem p) l d) {q : W} (e : q = p + nw d) {Q : W → St σ → Prop}
    (hK : ∀ s'' v Y e, IntText Y v → v < 100000000000000 → At (Bt s.mem p) (l ++ Y) e → e ≤ z → s''.mem 68719483392 = p + nw e → QF s s'' → Q (nw v) s'') : wp (Nm.l_fe_rd_u64 C q) Q X s' := by
  subst e
  have R := hq.rd hr h0 h1
  have dz := T.le_z hz
  refine (fe_rd_u64_wp hA hP hr hzn (s := s') (by rw [R.bt hzn]; exact hz) dz).imp ?_ fun _ _ _ x => x
  rintro _ s2 ⟨a1, k, v, Y, rfl, a2, a3, a4, a5, a6, a7, a8⟩
  have kz : d + k ≤ z := by
    refine Nat.not_lt.mp fun c => ?_
    have hi : z - d < Y.length := by omega
    have e := a5 (z - d) hi
    rw [show d + (z - d) = z by omega, R.bt hzn, hz] at e
    exact (int_ok a3 _ (List.getElem_mem hi)).1 (UInt8.toNat_inj.mp e.symm)
  refine hK s2 v Y (d + k) a3 a2 (T.bytes (a5.of (fun _ h => R.bt h) (by omega)) (int_ok a3) rfl a4) kz (by rw [a8]; exact upd1_self _ _ _) ⟨a1.trans hq.ffi, fun q hq' => ?_⟩
  rw [a8, upd1_ne _ _ hq']; exact hq.same q hq'

/-- The state after a string, too: its characters are at `FE_SCR`. -/
structure JF (C : Ctx) (s s' : St σ) (y : String) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, q ≠ 68719483392 → (q.toNat < 132070244352 ∨ 133143986176 ≤ q.toNat) → s'.mem q = s.mem q
  len : y.toList.length ≤ 268435452
  args : ArgsAt C s'.mem 132070244352 ((y.toList.map Char.toNat).map nw)

theorem JF.rd {s s' : St σ} {y : String} (h : JF C s s' y) {p : W} {n : Nat} (hr : RdOk C p n) (h0 : 69793218560 ≤ p.toNat) (h1 : p.toNat + n ≤ 86973087744) : RdAs C p n s.mem s'.mem :=
  ⟨hr, h0, h1, fun q a b => h.same q (fun c => by rw [c] at a; exact absurd a (by decide)) (.inl (by omega))⟩

/-- **A string after the text `l`**, with its closing quote. -/
theorem js_at (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {p : W} {n z : Nat} (hr : RdOk C p n) (h0 : 69793218560 ≤ p.toNat) (h1 : p.toNat + n ≤ 86973087744) (hzn : z + 64 ≤ n) {s s' : St σ}
    (hz : Bt s.mem p z = 0) (hq : QF s s') {l : List UInt8} {d : Nat} (T : At (Bt s.mem p) l d) {q : W} (e : q = p + nw d) {Q : W → St σ → Prop}
    (hK : ∀ s'' Y y e, StringText (34 :: Y ++ [34]) y → At (Bt s.mem p) (l ++ Y ++ [34]) e → e ≤ z → s''.mem 68719483392 = p + nw e → JF C s s'' y → Q (nw y.toList.length) s'') : wp (Nm.l_fe_jstr C q 132070244352) Q X s' := by
  subst e
  have R := hq.rd hr h0 h1
  have o1 : 86973087744 ≤ (132070244352 : W).toNat := by decide
  have o2 : (132070244352 : W).toNat + 1073741824 ≤ 335007449088 := by decide
  refine (fe_jstr_wp hA hP hX hr hzn h1 (s := s') (by rw [R.bt (by omega)]; exact hz) (T.le_z hz) o1 o2 (by decide)).imp ?_ fun _ _ _ x => x
  intro w s2 hj
  obtain ⟨k, Y, y, rfl, a1, a2, a3, a4, a5, a6, J⟩ := hj.out o1 o2
  have kz : d + k ≤ z := by
    refine Nat.not_lt.mp fun c => ?_
    have hi : z - d < Y.length := by have := T.le_z hz; omega
    have e := a3 (z - d) hi
    rw [show d + (z - d) = z by have := T.le_z hz; omega, R.bt (by omega), hz] at e
    exact (a4 _ (List.getElem_mem hi)).1 (UInt8.toNat_inj.mp e.symm)
  have T1 := (T.bytes (a3.of (fun _ h => R.bt h) (by omega)) a4 rfl a2).bytes (l' := [34]) (.one ((R.bt (by omega)).symm.trans a5)) (by decide) rfl rfl
  refine hK s2 Y y _ a1 T1 (T1.le_z hz) a6 ⟨J.ffi.trans hq.ffi, fun q b1 b2 => (J.same q b1 b2).trans (hq.same q b1), by have := J.len; rwa [List.length_map] at this, J.args⟩

/-- An entry of the table of the names. -/
theorem nmx_same {m m' : W → W} (h : ∀ q : W, 114890375168 ≤ q.toNat → q.toNat < 115964116992 → m' q = m q) {a : Nat} (ha : a < 268435456) :
    ld32 C m' (114890375168 + nw a <<< (2 : Nat)) = ld32 C m (114890375168 + nw a <<< (2 : Nat)) := by
  have e : (114890375168 + nw a <<< (2 : Nat) : W).toNat = 114890375168 + 4 * a := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (114890375168 : W).toNat = 114890375168 from rfl]; omega
  have := align8_toNat (114890375168 + nw a <<< (2 : Nat))
  exact ConPanqueque.Lift.Memo.ld32_congr (by omega) (h _ (by omega) (by omega))

/-- The state after a name that was read slowly: its bytes are in the pool. -/
structure SlF (s s' : St σ) (k : Nat) (y : String) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, q ≠ 68719483392 → q ≠ 68719483416 → (q.toNat < 132070244352 ∨ 133143986176 ≤ q.toNat) → (q.toNat < (s.mem 68719483416).toNat ∨ 119185342464 ≤ q.toNat) → s'.mem q = s.mem q
  pf : s'.mem 68719483416 = (s.mem 68719483416 + nw k + 15) &&& 18446744073709551608
  utf : Utf (Bt s'.mem (s.mem 68719483416)) 0 k y
  cap : (s.mem 68719483416).toNat + k + 16 < 119185342464
  len : k ≤ 1073741824

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.rd_at
#print axioms ConPanqueque.Lift.Txt.js_at
