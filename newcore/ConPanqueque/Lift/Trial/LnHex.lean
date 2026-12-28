import ConPanqueque.Lift.Trial.LnAs

/-!
# Trial: pairs of hexadecimal digits

The loop of `fe_bytes`, from the characters of the string to the bytes they denote.
-/

namespace ConPanqueque.Lift.Txt
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (slot4 slot4_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche ConLeche.Json ConLeche.Frontend

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### The digits -/

/-- The digit a character stands for. -/
def hxd (c : Nat) : Nat := if c ≤ 57 then c - 48 else c - 87

def IsHx (c : Nat) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 102)

theorem IsHx.lt {c : Nat} (h : IsHx c) : hxd c < 16 ∧ c < 128 := by unfold IsHx at h; unfold hxd; split <;> omega

theorem hexDigit_hx {c : Nat} (h : IsHx c) : Spec.hexDigit? (UInt8.ofNat c) = some (hxd c) := by
  have e : (UInt8.ofNat c).toNat = c := u8_nat (by have := h.lt; omega)
  unfold IsHx at h
  unfold Spec.hexDigit? hxd
  rw [e]
  by_cases c1 : c ≤ 57
  · rw [ite_eq_left (by omega), ite_eq_left c1]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right c1]

theorem hx_lo {c : Nat} (hc : c < 1114112) (h : ¬ (9 : W) < nw c - 48) : IsHx c ∧ nw c - 48 = nw (hxd c) := by
  have e : (nw c).toNat = c := nw64 (by omega)
  have h1 : (nw c - 48).toNat ≤ 9 := by rw [BitVec.lt_def, show (9 : W).toNat = 9 from rfl] at h; omega
  have e2 : (nw c - 48).toNat = (2 ^ 64 - 48 + c) % 2 ^ 64 := by rw [BitVec.toNat_sub, e]; rfl
  have r : 48 ≤ c ∧ c ≤ 57 := by omega
  refine ⟨.inl r, BitVec.eq_of_toNat_eq ?_⟩
  unfold hxd
  rw [ite_eq_left r.2, nw64 (by omega)]; omega

theorem hx_hi {c : Nat} (hc : c < 1114112) (h : ¬ (5 : W) < nw c - 97) : IsHx c ∧ nw c - 97 + 10 = nw (hxd c) := by
  have e : (nw c).toNat = c := nw64 (by omega)
  have h1 : (nw c - 97).toNat ≤ 5 := by rw [BitVec.lt_def, show (5 : W).toNat = 5 from rfl] at h; omega
  have e2 : (nw c - 97).toNat = (2 ^ 64 - 97 + c) % 2 ^ 64 := by rw [BitVec.toNat_sub, e]; rfl
  have r : 97 ≤ c ∧ c ≤ 102 := by omega
  refine ⟨.inr r, BitVec.eq_of_toNat_eq ?_⟩
  unfold hxd
  rw [ite_eq_right (by omega), nw64 (by omega), BitVec.toNat_add, show (10 : W).toNat = 10 from rfl]; omega

theorem hx_or : ∀ a, a < 16 → ∀ b, b < 16 → nw a <<< (4 : Nat) ||| nw b = nw (16 * a + b) := by decide +kernel

theorem hexBytes_app : ∀ (l : List UInt8) {a b : UInt8} {x y : Nat} {bs : List UInt8}, Spec.hexBytes? l = some bs → Spec.hexDigit? a = some x → Spec.hexDigit? b = some y → Spec.hexBytes? (l ++ [a, b]) = some (bs ++ [UInt8.ofNat (16 * x + y)])
  | [], a, b, x, y, bs, h, ha, hb => by
    obtain rfl : [] = bs := Option.some.inj h
    show (Spec.hexDigit? a >>= fun h => Spec.hexDigit? b >>= fun l => Spec.hexBytes? [] >>= fun bs => some (UInt8.ofNat (16 * h + l) :: bs)) = _
    rw [ha, hb]; rfl
  | [_], _, _, _, _, _, h, _, _ => nomatch h
  | c :: d :: l, a, b, x, y, bs, h, ha, hb => by
    have h : (Spec.hexDigit? c >>= fun h => Spec.hexDigit? d >>= fun k => Spec.hexBytes? l >>= fun bs => some (UInt8.ofNat (16 * h + k) :: bs)) = some bs := h
    show (Spec.hexDigit? c >>= fun h => Spec.hexDigit? d >>= fun k => Spec.hexBytes? (l ++ [a, b]) >>= fun bs => some (UInt8.ofNat (16 * h + k) :: bs)) = _
    cases h1 : Spec.hexDigit? c with
    | none => rw [h1] at h; exact nomatch h
    | some u =>
      cases h2 : Spec.hexDigit? d with
      | none => rw [h1, h2] at h; exact nomatch h
      | some v =>
        cases h3 : Spec.hexBytes? l with
        | none => rw [h1, h2, h3] at h; exact nomatch h
        | some r =>
          rw [h1, h2, h3] at h
          obtain rfl : UInt8.ofNat (16 * u + v) :: r = bs := Option.some.inj h
          rw [hexBytes_app l h3 ha hb]; rfl

/-- Characters below 128 are their own encoding. -/
theorem enc_ascii : ∀ (cs : List Char), (∀ c ∈ cs, c.toNat < 128) → cs.flatMap String.utf8EncodeChar = cs.map fun c => UInt8.ofNat c.toNat
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.flatMap_cons, enc_ascii cs fun d hd => h d (List.mem_cons_of_mem _ hd), List.map_cons]
    have := h c List.mem_cons_self
    rw [ConLeche.Model.Utf8Cert.enc c, ite_eq_left (by omega)]; rfl

/-! ### The loop -/

/-- The state after the pairs: the bytes are at `FE_SCR`, one in a word. -/
structure HxS (C : Ctx) (s s' : St σ) (bs : List UInt8) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, (q.toNat < 132070244352 ∨ 133143986176 ≤ q.toNat) → s'.mem q = s.mem q
  args : ArgsAt C s'.mem 132070244352 (bs.map fun b => nw b.toNat)

theorem hex_wp (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) {s : St σ} {cs : List Char} (hs : ArgsAt C s.mem 133143986176 ((cs.map Char.toNat).map nw)) (hl : cs.length ≤ 268435452) (he : cs.length % 2 = 0) {q p : W} {Q : SR → St σ → Prop}
    (hK : ∀ s' bs, HxS C s s' bs → (∀ c ∈ cs, c.toNat < 128) → 2 * bs.length = cs.length → Spec.hexBytes? (cs.map fun c => UInt8.ofNat c.toNat) = some bs → Q (.norm [nw cs.length, nw cs.length, q, p]) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 0 0 < x1.getD 1 0 then 1 else 0)) (fun x => PM.ev (fun x_1 => ld32 C x_1.mem (133143986176 + x.getD 0 0 <<< (2 : Nat))) fun v => PM.popS (fun vs => vs.tail.tail)
      ((if 9 < v - 48 then if 5 < v - 97 then (Nm.l_fe_bad C (x.getD 3 0)).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.pure (SR.norm ((v - 97 + 10) :: v :: x)) else PM.pure (SR.norm ((v - 48) :: v :: x))).seqS fun x =>
        PM.ev (fun x_1 => ld32 C x_1.mem (133143986176 + x.getD 2 0 <<< (2 : Nat) + 4)) fun v => PM.popS List.tail
          ((if 9 < (x.set 1 v).getD 1 0 - 48 then if 5 < (x.set 1 v).getD 1 0 - 97 then (Nm.l_fe_bad C (x.getD 5 0)).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.pure (SR.norm (((x.set 1 v).getD 1 0 - 97 + 10) :: x.set 1 v)) else PM.pure (SR.norm (((x.set 1 v).getD 1 0 - 48) :: x.set 1 v))).seqS fun x =>
            PM.upd (fun x_1 => st32 C x_1 (132070244352 + x.getD 3 0 <<< (1 : Nat)) (x.getD 1 0 <<< (4 : Nat) ||| x.getD 0 0)) (PM.pure (SR.norm (x.set 3 (x.getD 3 0 + 2))))))) (0 :: nw cs.length :: [q, p])) Q X s := by
  have sN : (133143986176 : W).toNat = 133143986176 := rfl
  have dN : (132070244352 : W).toNat = 132070244352 := rfl
  refine wp_while (fun vs s' => ∃ j bs, 2 * j ≤ cs.length ∧ vs = [nw (2 * j), nw cs.length, q, p] ∧ HxS C s s' bs ∧ bs.length = j ∧ (∀ c ∈ cs.take (2 * j), c.toNat < 128) ∧ Spec.hexBytes? ((cs.take (2 * j)).map fun c => UInt8.ofNat c.toNat) = some bs) ?_
    ⟨0, [], Nat.zero_le _, rfl, ⟨rfl, fun _ _ => rfl, by decide, by decide, (fun _ _ h => nomatch h)⟩, rfl, (fun _ h => nomatch h), rfl⟩
  rintro _ ⟨m1, k1, f1⟩ ⟨j, bs, hj, rfl, H, lb, ha, hb⟩
  refine ⟨if 2 * j < cs.length then 1 else 0, by simp only [List.getD_cons_zero, List.getD_cons_succ, nw_lt (a := 2 * j) (b := cs.length) (by omega) (by omega)], fun c => ?_, fun c => ?_⟩
  · have : ¬ 2 * j < cs.length := fun z => by rw [ite_eq_left z] at c; exact absurd c (by decide)
    have e : 2 * j = cs.length := by omega
    rw [e, List.take_length] at ha hb
    rw [e]
    exact hK _ bs H ha (by omega) hb
  have jl : 2 * j < cs.length := Decidable.not_not.mp fun z => c (ite_eq_right z)
  obtain ⟨a, h1⟩ : ∃ c, cs[2 * j]? = some c := ⟨_, List.getElem?_eq_getElem jl⟩
  obtain ⟨b, h2⟩ : ∃ c, cs[2 * j + 1]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have et : cs.take (2 * (j + 1)) = cs.take (2 * j) ++ [a, b] := by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.take_add_one, List.take_add_one, h1, h2, List.append_assoc]; rfl
  have cv : ∀ c : Char, c.toNat < 1114112 := fun c => by have := c.valid; rcases this with h | h <;> · have : c.toNat = c.val.toNat := rfl; omega
  have av := cv a
  have bv := cv b
  have ln : ((cs.map Char.toNat).map nw).length = cs.length := by rw [List.length_map, List.length_map]
  have hs1 : ArgsAt C m1 133143986176 ((cs.map Char.toNat).map nw) := argsAt_congr hs fun q h1 h2 _ => ConPanqueque.Lift.Memo.ld32_congr h1 (H.same _ (.inr (by have := align8_toNat q; omega)))
  have r1 : ld32 C m1 (133143986176 + nw (2 * j) <<< (2 : Nat)) = some (nw a.toNat) := by
    rw [slot4_shl]; exact hs1.rd _ _ (by rw [List.getElem?_map, List.getElem?_map, h1]; rfl)
  have r2 : ld32 C m1 (133143986176 + nw (2 * j) <<< (2 : Nat) + 4) = some (nw b.toNat) := by
    rw [slot4_shl, show slot4 133143986176 (2 * j) + 4 = slot4 133143986176 (2 * j + 1) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hs1.toNat (by omega), hs1.toNat (by omega), show (4 : W).toNat = 4 from rfl]; omega]
    exact hs1.rd _ _ (by rw [List.getElem?_map, List.getElem?_map, h2]; rfl)
  -- the last step, for two digits
  have fin : ∀ k1, IsHx a.toNat → IsHx b.toNat → ∃ m', st32 C m1 (132070244352 + nw (2 * j) <<< (1 : Nat)) (nw (hxd a.toNat) <<< (4 : Nat) ||| nw (hxd b.toNat)) = some m' ∧
      ∃ j' bs, 2 * j' ≤ cs.length ∧ [nw (2 * j) + 2, nw cs.length, q, p] = [nw (2 * j'), nw cs.length, q, p] ∧ HxS C s ⟨m', k1, f1⟩ bs ∧ bs.length = j' ∧ (∀ c ∈ cs.take (2 * j'), c.toNat < 128) ∧ Spec.hexBytes? ((cs.take (2 * j')).map fun c => UInt8.ofNat c.toNat) = some bs := by
    intro k1 x y
    have x1 := x.lt; have y1 := y.lt
    have lm : (bs.map fun b => nw b.toNat).length = j := by rw [List.length_map]; exact lb
    obtain ⟨m', e1, e2, e3⟩ := Nd.snoc_st hA (v := nw (16 * hxd a.toNat + hxd b.toNat)) H.args (by rw [nw64 (by omega)]; omega) (by decide) (by rw [lm]; omega)
    have ad : 132070244352 + nw (2 * j) <<< (1 : Nat) = slot4 132070244352 (bs.map fun b => nw b.toNat).length := by
      apply BitVec.eq_of_toNat_eq
      rw [H.args.toNat (Nat.le_refl _), lm, BitVec.toNat_add, shl_nat, nw64 (by omega), dN]; omega
    refine ⟨m', by rw [ad, hx_or _ x1.1 _ y1.1]; exact e1, j + 1, bs ++ [UInt8.ofNat (16 * hxd a.toNat + hxd b.toNat)], by omega, ?_, ⟨H.ffi, fun q hq => ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [show nw (2 * j) + 2 = nw (2 * (j + 1)) from (BitVec.ofNat_add (2 * j) 2).symm]
    · refine (e3 q fun z => ?_).trans (H.same q hq)
      have t1 := H.args.toNat (Nat.le_refl _)
      have t2 := align8_toNat (slot4 132070244352 (bs.map fun b => nw b.toNat).length)
      rw [← z, t1, lm] at t2; omega
    · rw [List.map_append]
      show ArgsAt C m' _ (_ ++ [nw (UInt8.ofNat _).toNat])
      rw [u8_nat (by omega)]; exact e2
    · rw [List.length_append, lb]; rfl
    · rw [et]
      intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact ha c h
      · rcases List.mem_cons.mp h with rfl | h
        · exact x1.2
        · rw [List.mem_singleton.mp h]; exact y1.2
    · rw [et, List.map_append]
      exact hexBytes_app _ hb (hexDigit_hx x) (hexDigit_hx y)
  refine wp_ev r1 (wp_popS (wp_seqS ?_))
  have dig : ∀ (s1 : St σ) (c : Char) (V : List W) (t : W), wp (if 9 < nw c.toNat - 48 then if 5 < nw c.toNat - 97 then (Nm.l_fe_bad C t).call (fun w => PM.pure (SR.retv w)) PM.throw else PM.pure (SR.norm ((nw c.toNat - 97 + 10) :: V)) else PM.pure (SR.norm ((nw c.toNat - 48) :: V)))
      (fun r s' => r = .norm (nw (hxd c.toNat) :: V) ∧ s' = s1 ∧ IsHx c.toNat) X s1 := fun s1 c V t => by
    refine wp_ite (fun _ => wp_ite (fun _ => bad_call hA hP _) fun c2 => ?_) fun c1 => ?_
    · obtain ⟨x1, x2⟩ := hx_hi (cv c) c2
      rw [x2]; exact wp_pure ⟨rfl, rfl, x1⟩
    · obtain ⟨x1, x2⟩ := hx_lo (cv c) c1
      rw [x2]; exact wp_pure ⟨rfl, rfl, x1⟩
  refine (dig _ a _ _).imp ?_ fun _ _ _ x => x
  rintro _ _ ⟨rfl, rfl, x⟩
  show wp _ _ _ _
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
  refine wp_ev r2 (wp_popS (wp_seqS ?_))
  refine (dig _ b _ _).imp ?_ fun _ _ _ x => x
  rintro _ _ ⟨rfl, rfl, y⟩
  obtain ⟨m', e1, e2⟩ := fin _ x y
  exact wp_upd e1 (wp_pure e2)

end ConPanqueque.Lift.Txt

#print axioms ConPanqueque.Lift.Txt.hexBytes_app
#print axioms ConPanqueque.Lift.Txt.hex_wp
#print axioms ConPanqueque.Lift.Txt.hx_hi
