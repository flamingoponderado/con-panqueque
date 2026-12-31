import ConPanqueque.Lift.Checker.CanMem
import ConPanqueque.Lift.Checker.LnTxt

/-!
# a value is read and re-spelled

**`val_wp`** (`can_val`): the text that is read is a value's, and the text that is written, the last span of the work area, is a text of the same value but for the order of the members.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json

variable {σ : Type}

/-! ### Lists -/

/-- Two lists, element by element. -/
inductive Ea {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Ea R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} : R x y → Ea R xs ys → Ea R (x :: xs) (y :: ys)

section
variable {α β : Type} {R : α → β → Prop}

theorem Ea.snoc {xs : List α} {ys : List β} {x : α} {y : β} (h : Ea R xs ys) (hx : R x y) : Ea R (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hx .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem Ea.perm {xs' xs : List α} (hp : xs'.Perm xs) : ∀ {ys : List β}, Ea R xs ys → ∃ ys', ys'.Perm ys ∧ Ea R xs' ys' := by
  induction hp with
  | nil => exact fun h => ⟨_, .refl _, h⟩
  | cons x _ ih =>
    intro ys h
    cases h with
    | cons h1 h2 => obtain ⟨ys', p, h3⟩ := ih h2; exact ⟨_, p.cons _, .cons h1 h3⟩
  | swap x y l =>
    intro ys h
    cases h with
    | cons h1 h2 => cases h2 with | cons h2 h3 => exact ⟨_, .swap _ _ _, .cons h2 (.cons h1 h3)⟩
  | trans _ _ ih1 ih2 =>
    intro ys h
    obtain ⟨y2, p2, h2⟩ := ih2 h
    obtain ⟨y1, p1, h1⟩ := ih1 h2
    exact ⟨y1, p1.trans p2, h1⟩
end

/-- No zero byte and no end of line. -/
def Okb (S : List UInt8) : Prop := ∀ c ∈ S, c ≠ 0 ∧ c ≠ 10

theorem Okb.app {a b : List UInt8} (ha : Okb a) (hb : Okb b) : Okb (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c)
theorem Okb.cons {a : UInt8} {b : List UInt8} (ha : a ≠ 0 ∧ a ≠ 10) (hb : Okb b) : Okb (a :: b) := fun c hc => (List.mem_cons.1 hc).elim (fun e => e ▸ ha) (hb c)
theorem okb_nil : Okb [] := fun _ h => nomatch h

theorem okb_jn {Ls : List (List UInt8)} (h : ∀ S ∈ Ls, Okb S) : Okb (jn Ls) := by
  cases Ls with
  | nil => exact okb_nil
  | cons S L =>
    refine (h S (List.mem_cons_self ..)).app fun c hc => ?_
    obtain ⟨T, hT, hc⟩ := List.mem_flatten.1 hc
    obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
    exact Okb.cons (by decide) (h T' (List.mem_cons_of_mem _ hT')) c hc

theorem okb_mem {Ls : List (List UInt8)} {S : List UInt8} (h : ∀ S ∈ Ls, Okb S) (hS : Okb S) : ∀ T ∈ Ls ++ [S], Okb T := fun T hT => (List.mem_append.1 hT).elim (h T) fun c => by rw [List.mem_singleton.1 c]; exact hS

/-! ### The grammar -/

theorem jn_two (S S2 : List UInt8) (L : List (List UInt8)) : jn (S :: S2 :: L) = S ++ [] ++ 44 :: [] ++ jn (S2 :: L) := by simp [jn]
theorem jn_one (S : List UInt8) : jn [S] = S := by simp [jn]

theorem elems_jn : ∀ {Ls : List (List UInt8)} {ys : List Json}, Ea ValueText Ls ys → Ls ≠ [] → ElementsText (jn Ls) ys
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h1 .nil, _ => by rw [jn_one]; exact .one h1
  | _, _, .cons h1 (.cons h2 h3), _ => by rw [jn_two]; exact .cons h1 ws_nil ws_nil (elems_jn (.cons h2 h3) (List.cons_ne_nil _ _))

theorem members_jn : ∀ {Ls : List (List UInt8)} {ys : List (String × Json)}, Ea MemberText Ls ys → Ls ≠ [] → MembersText (jn Ls) ys
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h1 .nil, _ => by rw [jn_one]; exact .one h1
  | _, _, .cons h1 (.cons h2 h3), _ => by rw [jn_two]; exact .cons h1 ws_nil ws_nil (members_jn (.cons h2 h3) (List.cons_ne_nil _ _))

theorem arr_jn {Ls : List (List UInt8)} {ys : List Json} (h : Ea ValueText Ls ys) : ValueText (91 :: jn Ls ++ [93]) (.arr ys) := by
  cases h with
  | nil => exact .emptyArr ws_nil
  | cons h1 h2 =>
    have := ValueText.arr ws_nil (elems_jn (.cons h1 h2) (List.cons_ne_nil _ _)) ws_nil
    simpa using this

theorem obj_jn {Ls : List (List UInt8)} {ys : List (String × Json)} (h : Ea MemberText Ls ys) : ValueText (123 :: jn Ls ++ [125]) (.obj ys) := by
  cases h with
  | nil => exact .emptyObj ws_nil
  | cons h1 h2 =>
    have := ValueText.obj ws_nil (members_jn (.cons h1 h2) (List.cons_ne_nil _ _)) ws_nil
    simpa using this

/-- Elements so far, each with its comma. -/
def AccE (a : List UInt8) (xs : List Json) : Prop := ∀ t vs, ElementsText t vs → ElementsText (a ++ t) (xs ++ vs)
theorem AccE.nil : AccE [] [] := fun _ _ h => h
theorem AccE.one {a M : List UInt8} {xs : List Json} {v : Json} (h : AccE a xs) (hM : ValueText M v) : ElementsText (a ++ M) (xs ++ [v]) := h _ _ (.one hM)
theorem AccE.snoc {a M w1 w2 : List UInt8} {xs : List Json} {v : Json} (h : AccE a xs) (hM : ValueText M v) (h1 : Ws w1) (h2 : Ws w2) : AccE (a ++ (M ++ w1 ++ 44 :: w2)) (xs ++ [v]) := fun t vs ht => by
  have := h _ _ (.cons hM h1 h2 ht)
  simpa [List.append_assoc] using this

/-! ### The text that is read -/

/-- The text `B` stands at `p` and ends at `z`. -/
structure Tx (C : Ctx) (p : W) (n z : Nat) (B : Nat → Nat) (m : W → W) : Prop where
  hr : RdOk C p n
  h0 : 69793218560 ≤ p.toNat
  h1 : p.toNat + n ≤ 86973087744
  hzn : z + 64 ≤ n
  hz : B z = 0
  bt : ∀ k, k < n → Bt m p k = B k

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {p : W} {n z : Nat} {B : Nat → Nat} {s : St σ} {m m' : W → W} {l : List UInt8} {d e o t : Nat}

theorem Tx.step (H : Tx C p n z B m) (h : ∀ q, ¬ CanW q → m' q = m q) : Tx C p n z B m' :=
  ⟨H.hr, H.h0, H.h1, H.hzn, H.hz, fun k hk => (Bt_same H.h0 H.h1 (fun q a b => h q fun c => by unfold CanW at c; omega) hk).trans (H.bt k hk)⟩

theorem Tx.htx (H : Tx C p n z B s.mem) : HTx C p n z s := ⟨H.hr, H.h0, H.h1, H.hzn, (H.bt z (by have := H.hzn; omega)).trans H.hz⟩
theorem Tx.fw (H : Tx C p n z B m) (T : At B l d) : At (Bt m p) l d := T.congr (n := n) (fun k hk => H.bt k hk) (by have := T.le_z H.hz; have := H.hzn; omega)
theorem Tx.bw (H : Tx C p n z B s.mem) (T : At (Bt s.mem p) l d) : At B l d := T.congr (n := n) (fun k hk => (H.bt k hk).symm) (by have := T.le_z H.htx.hz; have := H.hzn; omega)

theorem Tx.byte (H : Tx C p n z B m) (T : At B l d) {q : W} (hq : q = p + nw d) : ld8 C m q = some (nw (B d)) := by
  have := T.le_z H.hz; have := H.hzn
  rw [H.hr.b hq (by omega), H.bt d (by omega)]
theorem Tx.lt (H : Tx C p n z B m) (T : At B l d) : B d < 256 := by
  have := T.le_z H.hz; have := H.hzn
  rw [← H.bt d (by omega)]; exact Bt_lt _ _ _

theorem Tx.is (H : Tx C p n z B m) (T : At B l d) {c : W} (k : Nat) (hk : k < 256) (hc : c = nw k) (h : nw (B d) = c) : B d = k := (nwB (H.lt T) hk).1 (by rw [h, hc])

theorem Tx.ws (H : Tx C p n z B s.mem) (T : At B l d) {q : W} (hq : q = p + nw d) : wp (Nm.l_fe_ws C q) (fun w s2 => (s2.mem = s.mem ∧ s2.ffi = s.ffi) ∧ ∃ a e, Ws a ∧ w = p + nw e ∧ At B (l ++ a) e ∧ d ≤ e) X s := by
  subst hq
  exact (H.htx.ws (HS.refl s) (H.fw T)).imp (fun _ s2 ⟨a, b, e, c1, c2, c3, c4⟩ => ⟨a, b, e, c1, c2, H.bw c3, c4⟩) fun _ _ _ x => x

/-- The bytes that were read, as a source of `can_cp`. -/
theorem Tx.src (H : Tx C p n z B m) {S : List UInt8} (T0 : At B l d) (T : At B (l ++ S) e) : Ats (Bt m (p + nw d)) 0 S ∧ p + nw e = p + nw d + nw S.length ∧ (p + nw d : W).toNat = p.toNat + d ∧ d + S.length ≤ z := by
  have := T.le_z H.hz; have := H.hzn; have := H.h1
  have l1 := T.len; have l2 := T0.len
  rw [List.length_append] at l1
  have := (T.ats.split).2
  rw [l2, Nat.zero_add] at this
  exact ⟨(this.of (n := n) (fun k hk => (H.bt k hk).symm) (by omega)).off, by rw [Txt.nw_add]; congr 2; omega, off_nat (by omega), by omega⟩

theorem _root_.ConPanqueque.Lift.Txt.At.okr {S : List UInt8} (T : At B (l ++ S) e) : Okb S := fun c hc => T.ok c (List.mem_append_right _ hc)

theorem CS.pre {s s' s'' : St σ} (h : CS s' s'' o t) (h1 : s'.mem = s.mem) (h2 : s'.ffi = s.ffi) : CS s s'' o t := ⟨h.ffi.trans h2, by rw [← h1]; exact h.same, by rw [← h1]; exact h.txt, by rw [← h1]; exact h.stk⟩
theorem CS.mono {s s' : St σ} {o' t' : Nat} (h : CS s s' o t) (ho : o' ≤ o) (ht : t' ≤ t) : CS s s' o' t' := ⟨h.ffi, h.same, fun k hk => h.txt k (by omega), fun q a b => h.stk q a (by omega)⟩

/-! ### Strings, numbers and names -/

/-- **`can_str`.** -/
theorem cstr_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (H : Tx C p n z B s.mem) (T : At B l d) (h : Cn s.mem o t) :
    wp (Nm.l_can_str C (p + nw d)) (fun w s2 => (CS s s2 o t ∧ Cn s2.mem o t) ∧ ∃ Y y e, StringText Y y ∧ w = p + nw e ∧ At B (l ++ Y) e ∧ d < e) X s := by
  dsimp only [Nm.l_can_str, Nm.s_can_str]
  refine wp_ev (H.byte T rfl) (wp_ite (fun _ => wp_retS (bad_call hA (hE _) _)) fun k => ?_)
  have k := H.is T 34 (by decide) rfl (Decidable.not_not.1 k)
  have T1 := T.snoc 34 k (by decide)
  have o1 : 86973087744 ≤ (280246616064 : W).toNat := by decide
  have o2 : (280246616064 : W).toNat + 1073741824 ≤ 335007449088 := by decide
  have hz' : Bt s.mem p z = 0 := H.htx.hz
  have T1' := H.fw T1
  have hzn := H.hzn
  refine wp_retS (wp_seqS ?_)
  show wp (PM.call (Nm.l_fe_jstr C (p + nw d + nw 1) _) _ _) _ _ _
  rw [Txt.nw_add p d 1]
  refine wp_call ((fe_jstr_wp hA (hE _) (hE _) H.hr H.hzn H.h1 (s := s.dec) hz' (T1'.le_z hz') o1 o2 (by decide)).imp (fun w s2 hj => wp_pure ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨k, Y, y, rfl, a1, a2, a3, a4, a5, a6, J⟩ := hj.out o1 o2
  have a3 : Ats (Bt s.mem p) (d + 1) Y := a3
  have a5 : Bt s.mem p (d + 1 + k) = 34 := a5
  have T2 := (T1'.bytes a3 a4 rfl a2).bytes (l' := [34]) (.one a5) (by decide) rfl rfl
  have T3 := H.bw T2
  have js : ∀ q : W, q ≠ 68719483392 → (q.toNat < 280246616064 ∨ 281320357888 ≤ q.toNat) → s2.mem q = s.mem q := J.same
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_pure ⟨⟨⟨J.ffi, fun q hq => ?_, fun k hk => ?_, fun q q1 q2 => ?_⟩, ?_, h.ol, ?_, h.tl⟩, 34 :: Y ++ [34], y, d + 1 + k + 1, a1, a6, by simpa [List.append_assoc] using T3, by omega⟩)
  · unfold CanW at hq; exact js q (fun c => hq (.inl (by rw [c]; rfl))) (by omega)
  · have ol := h.ol
    have := tN (k := k) (by omega); have a8 := align8_toNat (273804165120 + nw k)
    unfold Bt byt; rw [js _ (ne_of_toNat (by show _ ≠ 68719483392; omega)) (by omega)]
  · have := h.tl; exact js q (ne_of_toNat (by show _ ≠ 68719483392; omega)) (by omega)
  · exact (js _ (by decide) (by decide)).trans h.eo
  · exact (js _ (by decide) (by decide)).trans h.et

theorem dig_of {b : Nat} (hb : b < 256) (h1 : ¬ (nw b < 48)) (h2 : ¬ (57 < nw b)) : IsDigit (UInt8.ofNat b) ∧ b = (UInt8.ofNat b).toNat ∧ 48 ≤ b := by
  have e : (UInt8.ofNat b).toNat = b := u8_nat hb
  rw [BitVec.lt_def, nw64 (by omega), show (48 : W).toNat = 48 from rfl] at h1
  rw [BitVec.lt_def, nw64 (by omega), show (57 : W).toNat = 57 from rfl] at h2
  exact ⟨⟨UInt8.le_iff_toNat_le.2 (by rw [e]; show 48 ≤ b; omega), UInt8.le_iff_toNat_le.2 (by rw [e]; show b ≤ 57; omega)⟩, e.symm, by omega⟩

/-! ### Strings without escapes -/

/-- A character that is written as it is. -/
def Pl (c : Nat) : Prop := 32 ≤ c ∧ c ≤ 126 ∧ c ≠ 34 ∧ c ≠ 92

theorem ascii_pl {cs : List Char} (h : ∀ c ∈ cs, Pl c.toNat) : StringText (34 :: ascii cs ++ [34]) (String.ofList cs) ∧ Okb (34 :: ascii cs ++ [34]) := by
  refine ⟨quo_text fun c hc => ?_, (Okb.cons (by decide) fun x hx => ?_).app (Okb.cons (by decide) okb_nil)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h c hc
    exact ⟨h1, by omega, fun e => h3 (by rw [e]; rfl), fun e => h4 (by rw [e]; rfl)⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2, h3, h4⟩ := h c hc
    have e : (c.toNat.toUInt8).toNat = c.toNat := u8_nat (by omega)
    exact ⟨fun q => by rw [q] at e; have : (0 : UInt8).toNat = 0 := rfl; omega, fun q => by rw [q] at e; have : (10 : UInt8).toNat = 10 := rfl; omega⟩

/-- Of two texts at one place, the shorter one is the beginning of the other. -/
theorem ats_pre {l1 l2 : List UInt8} {d : Nat} (h1 : Ats B d l1) (h2 : Ats B d l2) (h : l1.length ≤ l2.length) : ∃ r, l2 = l1 ++ r := by
  refine ⟨l2.drop l1.length, ?_⟩
  have e : l2.take l1.length = l1 := List.ext_getElem (by rw [List.length_take]; omega) fun i a b => by
    rw [List.getElem_take]; exact UInt8.toNat_inj.1 ((h2 i (by omega)).symm.trans (h1 i b))
  conv => lhs; rw [← List.take_append_drop l1.length l2, e]

theorem str_pre {Y r : List UInt8} {y y' : String} (h : StringText Y y) (h' : StringText (Y ++ r) y') : y = y' := by
  generalize e : Y ++ r = K at h'
  cases h with
  | mk a =>
    cases h' with
    | mk b =>
      have a1 := parseStringRest_complete a r
      have b1 := parseStringRest_complete b []
      simp only [List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq, true_and] at e
      rw [e] at a1
      exact (Prod.mk.inj (Option.some.inj (a1.symm.trans b1))).1

/-- **A string is read in one way.** -/
theorem str_uniq {Y K : List UInt8} {y k : String} {e e' : Nat} (T : At B (l ++ Y) e) (T' : At B (l ++ K) e') (h : StringText Y y) (h' : StringText K k) : y = k := by
  have a := T.ats.split.2; have b := T'.ats.split.2
  rcases Nat.le_total Y.length K.length with c | c
  · obtain ⟨r, rfl⟩ := ats_pre a b c; exact str_pre h h'
  · obtain ⟨r, rfl⟩ := ats_pre b a c; exact (str_pre h' h).symm

/-- What was added after a step that added nothing. -/
theorem App.base {s s2 s' : St σ} {S : List UInt8} (a : App s2 s' o t S) (c : CS s s2 o t) (h : s2.mem 281320357904 = s.mem 281320357904) : App s s' o t S :=
  ⟨c.trans a.cs (Nat.le_refl _) (Nat.le_refl _), a.cn, a.ats, a.st.trans h⟩

set_option maxRecDepth 8000 in
/-- **`can_pstr`**: a string is written, without its escapes if it needs none. -/
theorem pstr_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (H : Tx C p n z B s.mem) (T : At B l d) (h : Cn s.mem o t) :
    wp (Nm.l_can_pstr C (p + nw d)) (fun w s2 => ∃ Y Y' y e, StringText Y y ∧ StringText Y' y ∧ Okb Y' ∧ w = p + nw e ∧ At B (l ++ Y) e ∧ d < e ∧ App s s2 o t Y') X s := by
  dsimp only [Nm.l_can_pstr, Nm.s_can_pstr]
  refine wp_ev (H.byte T rfl) (wp_ite (fun _ => wp_retS (bad_call hA (hE _) _)) fun k => ?_)
  have k := H.is T 34 (by decide) rfl (Decidable.not_not.1 k)
  have T1 := T.snoc 34 k (by decide)
  have o1 : 86973087744 ≤ (280246616064 : W).toNat := by decide
  have o2 : (280246616064 : W).toNat + 1073741824 ≤ 335007449088 := by decide
  have pS : (280246616064 : W).toNat = 280246616064 := rfl
  have hz' : Bt s.mem p z = 0 := H.htx.hz
  have T1' := H.fw T1
  have hzn := H.hzn
  refine wp_retS ?_
  show wp (PM.call (Nm.l_fe_jstr C (p + nw d + nw 1) _) _ _) _ _ _
  rw [Txt.nw_add p d 1]
  refine wp_call ((fe_jstr_wp hA (hE _) (hE _) H.hr H.hzn H.h1 (s := s.dec) hz' (T1'.le_z hz') o1 o2 (by decide)).imp (fun w s2 hj => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨k, Y, y, rfl, a1, a2, a3, a4, a5, a6, J⟩ := hj.out o1 o2
  have a3 : Ats (Bt s.mem p) (d + 1) Y := a3
  have a5 : Bt s.mem p (d + 1 + k) = 34 := a5
  have T3 : At B (l ++ (34 :: Y ++ [34])) (d + 1 + k + 1) := by
    have := H.bw ((T1'.bytes a3 a4 rfl a2).bytes (l' := [34]) (.one a5) (by decide) rfl rfl)
    simpa [List.append_assoc] using this
  obtain ⟨e, he⟩ : ∃ e, e = d + 1 + k + 1 := ⟨_, rfl⟩
  have a6 : s2.mem 68719483392 = p + nw e := by rw [he]; exact a6
  rw [← he] at T3
  have de : d < e := by omega
  have ol := h.ol; have tl := h.tl
  have js : ∀ q : W, q ≠ 68719483392 → (q.toNat < 280246616064 ∨ 281320357888 ≤ q.toNat) → s2.mem q = s.mem q := J.same
  have c2 : CS s s2 o t := by
    refine ⟨J.ffi, fun q hq => ?_, fun k hk => ?_, fun q q1 q2 => ?_⟩
    · unfold CanW at hq; exact js q (fun c => hq (.inl (by rw [c]; rfl))) (by omega)
    · have := tN (k := k) (by omega); have a8 := align8_toNat (273804165120 + nw k)
      unfold Bt byt; rw [js _ (ne_of_toNat (by show _ ≠ 68719483392; omega)) (by omega)]
    · exact js q (ne_of_toNat (by show _ ≠ 68719483392; omega)) (by omega)
  have n2 : Cn s2.mem o t := ⟨(js _ (by decide) (by decide)).trans h.eo, ol, (js _ (by decide) (by decide)).trans h.et, tl⟩
  have st2 : s2.mem 281320357904 = s.mem 281320357904 := js _ (by decide) (by decide)
  obtain ⟨N, hN⟩ : ∃ N, N = y.toList.length := ⟨_, rfl⟩
  have N28 : N ≤ 268435452 := by have := J.len; rw [List.length_map] at this; omega
  -- a number of the work area
  have rdS : ∀ i (hi : i < y.toList.length) (m : W → W), (∀ q : W, 280246616064 ≤ q.toNat → q.toNat < 281320357888 → m q = s2.mem q) → ld32 C m (280246616064 + nw i <<< (2 : Nat)) = some (nw (y.toList[i]).toNat) := fun i hi m hm => by
    have := J.args.rd i (nw (y.toList[i]).toNat) (by rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl)
    rw [← slot4_shl] at this
    have ea : (280246616064 + nw i <<< (2 : Nat) : W).toNat = 280246616064 + 4 * i := by rw [BitVec.toNat_add, shl_nat, nw64 (by omega), pS]; omega
    have a8 := align8_toNat (280246616064 + nw i <<< (2 : Nat))
    exact (ConPanqueque.Lift.Memo.ld32_congr (by omega) (hm _ (by omega) (by omega))).trans this
  have c21 : ∀ c : Char, c.toNat < 2 ^ 32 := fun c => c.val.toNat_lt
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_popS ?_)
  rw [a6, ← hN]
  refine wp_seqI (fun vs s' => ∃ i', vs = [i', p + nw e, nw N, p + nw d] ∧ s'.mem = s2.mem ∧ s'.ffi = s2.ffi) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨_, rfl, rfl, rfl⟩) ?_
  · refine wp_seqM (fun vs s' => ∃ i, i ≤ N ∧ vs = [nw i, p + nw e, nw N, p + nw d] ∧ (∀ j (hj : j < y.toList.length), j < i → Pl (y.toList[j]).toNat) ∧ s'.mem = s2.mem ∧ s'.ffi = s2.ffi)
      (wp_while (fun vs s' => ∃ i, i ≤ N ∧ vs = [nw i, p + nw e, nw N, p + nw d] ∧ (∀ j (hj : j < y.toList.length), j < i → Pl (y.toList[j]).toNat) ∧ s'.mem = s2.mem ∧ s'.ffi = s2.ffi) ?_
      ⟨0, Nat.zero_le _, rfl, fun _ _ c => absurd c (Nat.not_lt_zero _), rfl, rfl⟩) ?_
    · rintro _ s3 ⟨i, hi, rfl, hp, m3, f3⟩
      refine ⟨_, rfl, fun _ => ⟨i, hi, rfl, hp, m3, f3⟩, fun c => ?_⟩
      have c : (nw i : W) < nw N := inz c
      rw [BitVec.lt_def, nw64 (by omega), nw64 (by omega)] at c
      have iy : i < y.toList.length := by omega
      have c3 := c21 (y.toList[i])
      refine wp_ev (rdS i iy _ fun q _ _ => congrFun m3 q) (wp_popS ?_)
      have stop : ∃ i', i' ≤ N ∧ [nw i, p + nw e, nw N, p + nw d] = [nw i', p + nw e, nw N, p + nw d] ∧ (∀ j (hj : j < y.toList.length), j < i' → Pl (y.toList[j]).toNat) ∧ s3.dec.mem = s2.mem ∧ s3.dec.ffi = s2.ffi := ⟨i, hi, rfl, hp, m3, f3⟩
      refine wp_seqS (wp_ite (fun _ => wp_pure stop) fun k1 => wp_pure (wp_seqS (wp_ite (fun _ => wp_pure stop) fun k2 => wp_pure (wp_seqS (wp_ite (fun _ => wp_pure stop) fun k3 => wp_pure (wp_seqS (wp_ite (fun _ => wp_pure stop) fun k4 => wp_pure (wp_pure ?_))))))))
      have k1 : ¬ (nw (y.toList[i]).toNat : W) < 32 := k1
      have k2 : ¬ (126 : W) < nw (y.toList[i]).toNat := k2
      have k3 : ¬ (nw (y.toList[i]).toNat : W) = 34 := k3
      have k4 : ¬ (nw (y.toList[i]).toNat : W) = 92 := k4
      rw [BitVec.lt_def, nw64 (by omega), show (32 : W).toNat = 32 from rfl] at k1
      rw [BitVec.lt_def, nw64 (by omega), show (126 : W).toNat = 126 from rfl] at k2
      refine ⟨i + 1, c, ?_, fun j hj hji => ?_, m3, f3⟩
      · show [nw i + 1, p + nw e, nw N, p + nw d] = _
        rw [show nw i + 1 = nw (i + 1) from (BitVec.ofNat_add i 1).symm]
      · by_cases ej : j = i
        · subst ej; exact ⟨by omega, by omega, fun q => k3 (by rw [q]; rfl), fun q => k4 (by rw [q]; rfl)⟩
        · exact hp j hj (by omega)
    · rintro _ s3 ⟨i, hi, rfl, hp, m3, f3⟩
      refine wp_ite (fun k => ?_) fun _ => wp_pure ⟨_, rfl, m3, f3⟩
      obtain rfl : i = N := nw_inj' (by omega) (by omega) k
      have pl : ∀ c ∈ y.toList, Pl c.toNat := fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        exact hp j hj (by omega)
      have n3 : Cn s3.mem o t := by rw [m3]; exact n2
      refine wp_seqS (wp_call ((outF_wp (s := s3.dec) (c := (34 : W)) hA hE n3 34 rfl).imp (fun _ s4 ⟨a7, w7⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
      have a7 : App s s4 o t [34] := a7.base (c2.still m3 f3) ((congrFun m3 _).trans st2)
      have w7 : ∀ q : W, 280246616064 ≤ q.toNat → q.toNat < 281320357888 → s4.mem q = s2.mem q := fun q q1 q2 => (w7 q (by omega) (by omega)).trans (congrFun m3 q)
      refine wp_seqM (fun vs s' => vs = [nw i, p + nw e, nw i, p + nw d] ∧ App s s' o t (34 :: ascii y.toList))
        (wp_while (fun vs s' => ∃ j, j ≤ i ∧ vs = [nw j, p + nw e, nw i, p + nw d] ∧ App s s' o t (34 :: ascii (y.toList.take j)) ∧ ∀ q : W, 280246616064 ≤ q.toNat → q.toNat < 281320357888 → s'.mem q = s2.mem q) ?_
        ⟨0, Nat.zero_le _, rfl, a7, w7⟩) ?_
      · rintro _ s5 ⟨j, hj, rfl, a8, w8⟩
        refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
        · have c : ¬ (nw j : W) < nw i := iz c
          rw [BitVec.lt_def, nw64 (by omega), nw64 (by omega)] at c
          obtain rfl : j = i := by omega
          rw [hN, List.take_length] at a8
          exact ⟨by rw [hN], a8⟩
        have c : (nw j : W) < nw i := inz c
        rw [BitVec.lt_def, nw64 (by omega), nw64 (by omega)] at c
        have jy : j < y.toList.length := by omega
        obtain ⟨g1, g2, -, -⟩ := pl _ (List.getElem_mem jy)
        have e8 : ((y.toList[j]).toNat.toUInt8).toNat = (y.toList[j]).toNat := u8_nat (by omega)
        refine wp_ev (rdS j jy _ w8) (wp_seqS (wp_call ((outF_wp (s := s5.dec.dec) (c := nw (y.toList[j]).toNat) hA hE a8.cn (y.toList[j]).toNat.toUInt8 (by rw [nw64 (by omega), e8])).imp (fun _ s6 ⟨a9, w9⟩ => wp_pure (wp_pure ?_)) fun _ _ _ x => wp_throw x)))
        refine ⟨j + 1, c, ?_, ?_, fun q q1 q2 => (w9 q (by omega) (by omega)).trans (w8 q q1 q2)⟩
        · show [nw j + 1, p + nw e, nw i, p + nw d] = _
          rw [show nw j + 1 = nw (j + 1) from (BitVec.ofNat_add j 1).symm]
        · have := a8.trans (a9.of_still rfl rfl)
          have ea : ascii (y.toList.take (j + 1)) = ascii (y.toList.take j) ++ [(y.toList[j]).toNat.toUInt8] := by
            rw [← List.take_append_getElem jy]; simp only [ascii, List.map_append, List.map_cons, List.map_nil]
          rw [ea]; exact this
      · rintro _ s5 ⟨rfl, a8⟩
        refine wp_seqS (wp_call ((out_wp (s := s5.dec) (c := (34 : W)) hA hE a8.cn 34 rfl).imp (fun _ s6 a9 => wp_pure (wp_pure ?_)) fun _ _ _ x => wp_throw x))
        obtain ⟨u1, u2⟩ := ascii_pl pl
        rw [String.ofList_toList] at u1
        exact ⟨_, _, y, e, a1, u1, u2, rfl, T3, de, a8.trans (a9.of_still rfl rfl)⟩
  · rintro _ s3 ⟨i', rfl, m3, f3⟩
    have c3 : CS s s3 o t := c2.still m3 f3
    have n3 : Cn s3.dec.mem o t := by show Cn s3.mem o t; rw [m3]; exact n2
    obtain ⟨u1, u2, u3, u4⟩ := (H.step c3.same).src T T3
    have h0 := H.h0; have h1 := H.h1
    refine wp_seqS (wp_call ((cp_wp (s := s3.dec) hA hE n3 (by omega) (by omega) u1 u2).imp (fun _ s4 a7 => wp_pure (wp_pure ?_)) fun _ _ _ x => wp_throw x))
    have a7 : App s3 s4 o t _ := a7.of_still rfl rfl
    exact ⟨_, _, y, e, a1, a1, T3.okr, rfl, T3, de, a7.base c3 ((congrFun m3 _).trans st2)⟩

/-- `-0`: the number is 0. -/
theorem neg0 {S : List UInt8} {v : Json} {e : Nat} (h : ValueText S v) (T : At B l d) (T2 : At B (l ++ S) e) (h1 : B d = 45) (h2 : B (d + 1) = 48) : S = [45, 48] ∧ ValueText [48] v := by
  have g := T2.ats.split.2
  rw [T.len, Nat.zero_add] at g
  have f : ∀ c r, S = c :: r → c.toNat = 45 := fun c r q => by subst q; exact (g 0 (Nat.succ_pos _)).symm.trans h1
  have f2 : ∀ c c' r, S = c :: c' :: r → c'.toNat = 48 := fun c c' r q => by subst q; exact (g 1 (Nat.succ_lt_succ (Nat.succ_pos _))).symm.trans h2
  cases h with
  | num h => cases h with
    | nonneg h => cases h with
      | zero => exact absurd (f _ _ rfl) (by decide)
      | digits a => have := f _ _ rfl; have := UInt8.le_iff_toNat_le.1 a; have : (0x31 : UInt8).toNat = 49 := rfl; omega
    | neg h => cases h with
      | zero => exact ⟨rfl, .num (.nonneg .zero)⟩
      | digits a => have := f2 _ _ _ rfl; have := UInt8.le_iff_toNat_le.1 a; have : (0x31 : UInt8).toNat = 49 := rfl; omega
  | str h => cases h; exact absurd (f _ _ rfl) (by decide)
  | null => exact absurd (f _ _ rfl) (by decide)
  | true => exact absurd (f _ _ rfl) (by decide)
  | false => exact absurd (f _ _ rfl) (by decide)
  | emptyArr _ => exact absurd (f _ _ rfl) (by decide)
  | arr _ _ _ => exact absurd (f _ _ rfl) (by decide)
  | emptyObj _ => exact absurd (f _ _ rfl) (by decide)
  | obj _ _ _ => exact absurd (f _ _ rfl) (by decide)

/-- What `can_tok` finds. -/
def Tk (p : W) (B : Nat → Nat) (l : List UInt8) (d : Nat) (s : St σ) (w : W) (s2 : St σ) : Prop := (s2.mem = s.mem ∧ s2.ffi = s.ffi) ∧ ∃ S v e, ValueText S v ∧ w = p + nw e ∧ At B (l ++ S) e ∧ d < e

set_option maxRecDepth 8000 in
/-- **`can_tok`.** -/
theorem tok_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (H : Tx C p n z B s.mem) (T : At B l d) : wp (Nm.l_can_tok C (p + nw d)) (Tk p B l d s) X s := by
  dsimp only [Nm.l_can_tok, Nm.s_can_tok]
  have bad : ∀ (q : W) {Q : SR → St σ → Prop} {s' : St σ}, wp ((Nm.l_fe_bad C q).call (fun w => PM.pure (SR.retv w)) PM.throw) Q X s' := fun q _ s' => bad_call hA (hE _) _
  have nx : ∀ (e k : Nat), p + nw e + nw k = p + nw (e + k) := fun e k => Txt.nw_add p e k
  refine wp_ev (H.byte T rfl) (wp_retS (wp_seqS (wp_ite (fun k => ?_) fun _ => wp_pure ?_)))
  · have T1 := T.snoc 110 (H.is T 110 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T1 (nx d 1)) (wp_seqS (wp_ite (fun k => ?_) fun _ => wp_pure (bad _)))
    have T2 := T1.snoc 117 (H.is T1 117 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T2 (nx d 2)) (wp_ite (fun k => ?_) fun _ => wp_pure (bad _))
    have T3 := T2.snoc 108 (H.is T2 108 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T3 (nx d 3)) (wp_ite (fun k => ?_) fun _ => wp_pure (bad _))
    have T4 := T3.snoc 108 (H.is T3 108 (by decide) rfl k) (by decide)
    exact wp_pure ⟨⟨rfl, rfl⟩, _, _, _, .null, nx d 4, by simpa [List.append_assoc] using T4, by omega⟩
  refine wp_seqS (wp_ite (fun k => ?_) fun _ => wp_pure ?_)
  · have T1 := T.snoc 116 (H.is T 116 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T1 (nx d 1)) (wp_seqS (wp_ite (fun k => ?_) fun _ => wp_pure (bad _)))
    have T2 := T1.snoc 114 (H.is T1 114 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T2 (nx d 2)) (wp_ite (fun k => ?_) fun _ => wp_pure (bad _))
    have T3 := T2.snoc 117 (H.is T2 117 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T3 (nx d 3)) (wp_ite (fun k => ?_) fun _ => wp_pure (bad _))
    have T4 := T3.snoc 101 (H.is T3 101 (by decide) rfl k) (by decide)
    exact wp_pure ⟨⟨rfl, rfl⟩, _, _, _, .true, nx d 4, by simpa [List.append_assoc] using T4, by omega⟩
  refine wp_seqS (wp_ite (fun k => ?_) fun _ => wp_pure ?_)
  · have T1 := T.snoc 102 (H.is T 102 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T1 (nx d 1)) (wp_seqS (wp_ite (fun k => ?_) fun _ => wp_pure (bad _)))
    have T2 := T1.snoc 97 (H.is T1 97 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T2 (nx d 2)) (wp_ite (fun k => ?_) fun _ => wp_pure (bad _))
    have T3 := T2.snoc 108 (H.is T2 108 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T3 (nx d 3)) (wp_ite (fun k => ?_) fun _ => wp_pure (bad _))
    have T4 := T3.snoc 115 (H.is T3 115 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T4 (nx d 4)) (wp_ite (fun k => ?_) fun _ => wp_pure (bad _))
    have T5 := T4.snoc 101 (H.is T4 101 (by decide) rfl k) (by decide)
    exact wp_pure ⟨⟨rfl, rfl⟩, _, _, _, .false, nx d 5, by simpa [List.append_assoc] using T5, by omega⟩
  -- a number
  refine wp_seqM (fun vs s' => (s'.mem = s.mem ∧ s'.ffi = s.ffi) ∧ ∃ M e, vs = [nw (B e), p + nw e] ∧ At B (l ++ M) e ∧ (∀ I v, IntText I v → ∃ v', NumberText (M ++ I) v') ∧ d ≤ e) (wp_ite (fun k => ?_) fun _ => wp_pure ⟨⟨rfl, rfl⟩, [], d, rfl, by rw [List.append_nil]; exact T, fun I v h => ⟨_, .nonneg h⟩, Nat.le_refl _⟩) ?_
  · have T1 := T.snoc 45 (H.is T 45 (by decide) rfl k) (by decide)
    refine wp_ev (H.byte T1 (nx d 1)) (wp_pure ⟨⟨rfl, rfl⟩, [45], d + 1, ?_, T1, fun I v h => ⟨_, .neg h⟩, by omega⟩)
    show [nw (B (d + 1)), p + nw d + 1] = _
    rw [show p + nw d + 1 = p + nw (d + 1) from nx d 1]
  rintro _ s1 ⟨m1, M, e, rfl, T1, hM, de⟩
  have hB := H.lt T1
  refine wp_ite (fun k => wp_pure ?_) fun k0 => wp_ite (fun _ => bad _) fun k1 => wp_ite (fun _ => bad _) fun k2 => ?_
  · have T2 := T1.snoc 48 (H.is T1 48 (by decide) rfl k) (by decide)
    obtain ⟨v, hv⟩ := hM _ _ .zero
    exact ⟨m1, _, _, _, .num hv, nx e 1, by simpa [List.append_assoc] using T2, by omega⟩
  have k0 : ¬ nw (B e) = 48 := k0
  have k1 : ¬ nw (B e) < 49 := k1
  have k2 : ¬ 57 < nw (B e) := k2
  rw [BitVec.lt_def, nw64 (by omega), show (49 : W).toNat = 49 from rfl] at k1
  obtain ⟨g1, g2, g3⟩ := dig_of hB (by rw [BitVec.lt_def, nw64 (by omega), show (48 : W).toNat = 48 from rfl]; omega) k2
  have T2 := T1.snoc _ g2 (dig_ok g1)
  have g4 : 0x31 ≤ UInt8.ofNat (B e) := UInt8.le_iff_toNat_le.2 (by rw [← g2]; exact Nat.not_lt.1 k1)
  refine wp_seqS (wp_while (fun vs s' => (s'.mem = s.mem ∧ s'.ffi = s.ffi) ∧ ∃ ds e' x, vs = [x, p + nw e'] ∧ (∀ c ∈ ds, IsDigit c) ∧ At B (l ++ M ++ [UInt8.ofNat (B e)] ++ ds) (e' + 1) ∧ e ≤ e') ?_ ⟨m1, [], e, nw (B e), rfl, (fun _ h => nomatch h), by rw [List.append_nil]; exact T2, Nat.le_refl _⟩)
  rintro _ s2 ⟨m2, ds, e', x, rfl, hd, T3, ee⟩
  refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
  have H2 : Tx C p n z B s2.dec.mem := H.step fun q _ => congrFun m2.1 q
  have hB2 := H.lt T3
  refine wp_ev (H2.byte T3 (nx e' 1)) ?_
  have stop : Tk p B l d s (p + nw e' + 1) s2.dec := by
    obtain ⟨v, hv⟩ := hM _ _ (.digits g4 g1.2 hd)
    exact ⟨m2, _, _, _, .num hv, nx e' 1, by simpa [List.append_assoc] using T3, by omega⟩
  refine wp_seqS (wp_ite (fun _ => wp_pure (wp_pure (X := X) stop)) fun h1 => wp_pure (wp_ite (fun _ => wp_pure (wp_pure (X := X) stop)) fun h2 => wp_pure ?_))
  obtain ⟨u1, u2, -⟩ := dig_of hB2 h1 h2
  refine ⟨m2, ds ++ [UInt8.ofNat (B (e' + 1))], e' + 1, nw (B (e' + 1)), ?_, fun c hc => (List.mem_append.1 hc).elim (hd c) fun h => by rw [List.mem_singleton.1 h]; exact u1, by rw [← List.append_assoc]; exact T3.snoc _ u2 (dig_ok u1), by omega⟩
  show [nw (B (e' + 1)), p + nw e' + 1] = _
  rw [show p + nw e' + 1 = p + nw (e' + 1) from nx e' 1]

/-! ### Members, arrays and objects -/

/-- **What was read is `S`, and `S'` was written**, the last span. -/
def Got (R : List UInt8 → List UInt8 → Prop) (p : W) (B : Nat → Nat) (l : List UInt8) (d : Nat) (s : St σ) (o t : Nat) (w : W) (s' : St σ) : Prop := ∃ S S' e a, R S S' ∧ Okb S' ∧ w = p + nw e ∧ At B (l ++ S) e ∧ d < e ∧ o ≤ a ∧ CS s s' o t ∧
  Cn s'.mem (a + S'.length) t ∧ s'.mem 281320357904 = 273804165120 + nw a ∧ Ats (Bt s'.mem 273804165120) a S'

def RV (S S' : List UInt8) : Prop := ∃ v v', ValueText S v ∧ ValueText S' v' ∧ JP v v'
def RM (S S' : List UInt8) : Prop := ∃ k v v', MemberText S (k, v) ∧ MemberText S' (k, v') ∧ JP v v'

theorem Got.pre {R : List UInt8 → List UInt8 → Prop} {s s1 s' : St σ} {w : W} (h : Got R p B l d s1 o t w s') (h1 : s1.mem = s.mem) (h2 : s1.ffi = s.ffi) : Got R p B l d s o t w s' := by
  obtain ⟨S, S', e, a, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨S, S', e, a, a1, a2, a3, a4, a5, a6, a7.pre h1 h2, a8⟩

/-- `can_val` at `d`. -/
def HV (C : Ctx) (X : MlS → W → St σ → Prop) (p : W) (n z : Nat) (B : Nat → Nat) (d : Nat) : Prop := ∀ (s : St σ) (l : List UInt8) (dep : W) (o t : Nat), Tx C p n z B s.mem → At B l d → Cn s.mem o t → wp (Nm.l_can_val C (p + nw d) dep) (Got RV p B l d s o t) X s

theorem Fd_can_val (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [99, 97, 110, 95, 118, 97, 108]) [a, b] = Nm.l_can_val C a b := by unfold Fd; rw [Nm.F_can_val hctx]; rfl
theorem Fd_can_mem (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [99, 97, 110, 95, 109, 101, 109]) [a, b] = Nm.l_can_mem C a b := by unfold Fd; rw [Nm.F_can_mem hctx]; rfl
theorem Fd_can_arr (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [99, 97, 110, 95, 97, 114, 114]) [a, b] = Nm.l_can_arr C a b := by unfold Fd; rw [Nm.F_can_arr hctx]; rfl
theorem Fd_can_obj (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [99, 97, 110, 95, 111, 98, 106]) [a, b] = Nm.l_can_obj C a b := by unfold Fd; rw [Nm.F_can_obj hctx]; rfl

set_option maxRecDepth 8000 in
/-- **`can_mem`.** -/
theorem mem_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (ih : ∀ d', d < d' → HV C X p n z B d') (H : Tx C p n z B s.mem) (T : At B l d) (h : Cn s.mem o t) (dep : W) :
    wp (Nm.l_can_mem C (p + nw d) dep) (Got RM p B l d s o t) X s := by
  dsimp only [Nm.l_can_mem, Nm.s_can_mem]
  refine wp_retS (wp_call ((cstr_wp (s := s.dec) hA hE H T h).imp (fun _ s1 ⟨⟨c1, n1⟩, K, key, e1, k1, r1, T1, l1⟩ => ?_) fun _ _ _ x => wp_throw x))
  subst r1
  have c1 : CS s s1 o t := c1.pre rfl rfl
  have H1 := H.step c1.same
  refine wp_popS (wp_call ((H1.ws (s := s1.dec) T1 rfl).imp (fun _ s2 ⟨q2, a1, e2, w1, r2, T2, l2⟩ => ?_) fun _ _ _ x => wp_throw x))
  subst r2
  have c2 : CS s s2 o t := c1.still q2.1 q2.2
  have H2 := H.step c2.same
  refine wp_ev (H2.byte T2 rfl) (wp_ite (fun _ => wp_popS (bad_call hA (hE _) _)) fun k => ?_)
  have T3 := T2.snoc 58 (H.is T2 58 (by decide) rfl (Decidable.not_not.1 k)) (by decide)
  refine wp_popS (wp_seqS (wp_call ((H2.ws (s := s2.dec) T3 (Txt.nw_add p e2 1)).imp (fun _ s3 ⟨q3, a2, e3, w2, r3, T4, l3⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)))
  subst r3
  have c3 : CS s s3 o t := c2.still q3.1 q3.2
  have H3 := H.step c3.same
  have n3 : Cn s3.mem o t := by rw [q3.1]; show Cn s2.mem o t; rw [q2.1]; exact n1
  refine wp_seqS ?_
  show wp (PM.call (Fd C Nm.prog (nm [99, 97, 110, 95, 118, 97, 108]) [p + nw e3, dep]) _ _) _ _ _
  rw [Fd_can_val hctx]
  refine wp_call ((ih e3 (by omega) s3.dec _ dep o t H3 T4 n3).imp (fun _ s4 ⟨S, S', e4, a, ⟨v, v', v1, v2, v3⟩, ok, r4, T5, l4, oa, c4, n4, hs, hS⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
  subst r4
  have c4 : CS s3 s4 o t := c4.pre rfl rfl
  have c5 := c3.trans c4 (Nat.le_refl _) (Nat.le_refl _)
  have H4 := H.step c5.same
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_popS ?_))
  rw [hs, n4.eo]
  have h0 := H.h0; have h1 := H.h1; have hzn := H.hzn; have ol4 := n4.ol
  refine wp_seqS (wp_call ((pstr_wp (s := s4.dec) hA hE H4 T n4).imp (fun _ s5 ⟨Y, K', y, e5, y1, y2, ok5, _, T5', _, a5⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
  obtain rfl := str_uniq T5' T1 y1 k1
  have a5 : App s4 s5 (a + S'.length) t K' := a5.of_still rfl rfl
  refine wp_seqS (wp_call ((out_wp (s := s5.dec) (c := (58 : W)) hA hE a5.cn 58 rfl).imp (fun _ s6 a6 => wp_pure ?_) fun _ _ _ x => wp_throw x))
  have a6 := a5.trans (a6.of_still rfl rfl)
  have ta := tN (k := a) (by omega)
  refine wp_seqS (wp_call ((cp_wp (s := s6.dec) (A := 273804165120 + nw a) (S := S') hA hE a6.cn (by omega) (by omega) (hS.keep a6.cs.txt).off (Txt.nw_add _ _ _).symm).imp (fun _ s7 a7 => wp_pure ?_) fun _ _ _ x => wp_throw x))
  have a7 := a6.trans (a7.of_still rfl rfl)
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
  show Got RM p B l d s o t (p + nw e4) ⟨upd1 s7.mem 281320357904 (273804165120 + nw (a + S'.length)), s7.clock, s7.ffi⟩
  have n8 : ∀ q : W, q.toNat ≠ 281320357904 → upd1 s7.mem 281320357904 (273804165120 + nw (a + S'.length)) q = s7.mem q := fun q hq => upd1_ne _ _ fun c => hq (by rw [c]; rfl)
  have ol7 := a7.cn.ol; have tl := h.tl
  have b8 : ∀ k, k < 4294967296 → Bt (upd1 s7.mem 281320357904 (273804165120 + nw (a + S'.length))) 273804165120 k = Bt s7.mem 273804165120 k := fun k hk => Bt_ge (fun q hq => n8 q (by omega)) hk
  have c8 := c5.trans a7.cs (by omega) (Nat.le_refl _)
  refine ⟨K ++ a1 ++ 58 :: a2 ++ S, K' ++ [58] ++ S', e4, a + S'.length, ⟨_, v, v', .mk k1 w1 w2 v1, ?_, v3⟩, (ok5.app (Okb.cons (by decide) okb_nil)).app ok, rfl, ?_, by omega, by omega, ⟨c8.ffi, fun q hq => (n8 q fun c => hq (by unfold CanW; omega)).trans (c8.same q hq), fun k hk => (b8 k (by omega)).trans (c8.txt k hk), fun q q1 q2 => (n8 q (by omega)).trans (c8.stk q q1 q2)⟩,
    ⟨(n8 _ (by decide)).trans a7.cn.eo, ol7, (n8 _ (by decide)).trans a7.cn.et, tl⟩, upd1_self s7.mem 281320357904 _, a7.ats.keep fun k hk => b8 k (by omega)⟩
  · have := MemberText.mk y2 ws_nil ws_nil v2
    simpa [List.append_assoc] using this
  · simpa [List.append_assoc] using T5

set_option maxRecDepth 8000 in
/-- **`can_arr`.** -/
theorem arr_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (ih : ∀ d', d < d' → HV C X p n z B d') (H : Tx C p n z B s.mem) (T : At B l d) (h : Cn s.mem o t) (hb : B d = 91) (dep : W) :
    wp (Nm.l_can_arr C (p + nw d) dep) (Got RV p B l d s o t) X s := by
  have T1 := T.snoc 91 hb (by decide)
  dsimp only [Nm.l_can_arr, Nm.s_can_arr]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.et]
  refine wp_retS (wp_call ((H.ws (s := s.dec) T1 (Txt.nw_add p d 1)).imp (fun _ s1 ⟨q1, a1, e1, w1, r1, T2, l1⟩ => ?_) fun _ _ _ x => wp_throw x))
  subst r1
  have c1 : CS s s1 o t := (CS.refl s o t).still q1.1 q1.2
  have H1 := H.step c1.same
  have n1 : Cn s1.mem o t := by rw [q1.1]; exact h
  refine wp_ev (H1.byte T2 rfl) (wp_popS (wp_seqI (fun vs s2 => ∃ M xs ys Ls e o', vs = [p + nw e, 278099132416 + nw (16 * t), p + nw d, dep] ∧ ValueText (91 :: M ++ [93]) (.arr xs) ∧ Ea ValueText Ls ys ∧ JPs xs ys ∧ (∀ S ∈ Ls, Okb S) ∧ At B (l ++ [91] ++ M) e ∧ B e = 93 ∧ d < e ∧
    o ≤ o' ∧ CS s s2 o t ∧ Cn s2.mem o' (t + Ls.length) ∧ Stk s2.mem t o' Ls) ?_ ?_))
  · refine wp_ite (fun _ => ?_) fun k => wp_pure ⟨a1, [], [], [], e1, o, rfl, .emptyArr w1, .nil, .nil, (fun _ h => nomatch h), T2, H.is T2 93 (by decide) rfl (Decidable.not_not.1 k), by omega, Nat.le_refl _, c1, n1, .nil _ _ _⟩
    refine wp_while (fun vs s2 => ∃ A xs ys Ls e o', vs = [p + nw e, 278099132416 + nw (16 * t), p + nw d, dep] ∧ AccE A xs ∧ Ea ValueText Ls ys ∧ JPs xs ys ∧ (∀ S ∈ Ls, Okb S) ∧ At B (l ++ [91] ++ a1 ++ A) e ∧ d < e ∧
      o ≤ o' ∧ CS s s2 o t ∧ Cn s2.mem o' (t + Ls.length) ∧ Stk s2.mem t o' Ls) ?_ ⟨[], [], [], [], e1, o, rfl, .nil, .nil, .nil, (fun _ h => nomatch h), by rw [List.append_nil]; exact T2, by omega, Nat.le_refl _, c1, n1, .nil _ _ _⟩
    rintro _ s2 ⟨A, xs, ys, Ls, e, o', rfl, hAc, hT, hJ, hok, T3, l3, oo, c2, n2, st2⟩
    refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
    refine wp_seqS ?_
    show wp (PM.call (Fd C Nm.prog (nm [99, 97, 110, 95, 118, 97, 108]) [p + nw e, dep]) _ _) _ _ _
    rw [Fd_can_val hctx]
    refine wp_call ((ih e l3 s2.dec.dec _ dep o' _ (H.step c2.same) T3 n2).imp (fun _ s3 ⟨S, S', e3, a, ⟨v, v', v1, v2, v3⟩, ok, r3, T4, l4, oa, c3, n3, hs, hS⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
    subst r3
    have c3 : CS s2 s3 o' (t + Ls.length) := c3.pre rfl rfl
    have c4 := c2.trans c3 oo (Nat.le_add_right _ _)
    have st3 := st2.keep c3 (Nat.le_refl _) n2.tl
    refine wp_seqS (wp_call ((push_wp (s := s3.dec) hA hE n3 hs hS st3 oa).imp (fun _ s4 ⟨c5, n5, st5⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
    have c5 : CS s3 s4 (a + S'.length) t := c5.pre rfl rfl
    have c6 := c4.trans c5 (by omega) (Nat.le_refl _)
    refine wp_seqS (wp_call (((H.step c6.same).ws (s := s4.dec) T4 rfl).imp (fun _ s5 ⟨q5, a2, e5, w2, r5, T5, l5⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
    subst r5
    have c7 : CS s s5 o t := c6.still q5.1 q5.2
    have n7 : Cn s5.mem (a + S'.length) (t + (Ls ++ [S']).length) := by rw [q5.1]; exact n5
    have st7 : Stk s5.mem t (a + S'.length) (Ls ++ [S']) := by rw [q5.1]; exact st5
    have H7 := H.step c7.same
    refine wp_ev (H7.byte T5 rfl) (wp_popS (wp_seqS (wp_ite (fun k => wp_pure ?_) fun _ => wp_pure ?_)))
    · refine ⟨a1 ++ (A ++ S) ++ a2, _, _, _, e5, a + S'.length, rfl, ?_, hT.snoc v2, hJ.snoc v3, okb_mem hok ok, by simpa [List.append_assoc] using T5, H.is T5 93 (by decide) rfl k, by omega, by omega, c7, n7, st7⟩
      have := ValueText.arr w1 (hAc.one v1) w2
      simpa [List.append_assoc] using this
    · refine wp_ite (fun _ => bad_call hA (hE _) _) fun k => ?_
      have T6 := T5.snoc 44 (H.is T5 44 (by decide) rfl (Decidable.not_not.1 k)) (by decide)
      refine wp_call ((H7.ws (s := s5.dec) T6 (Txt.nw_add p e5 1)).imp (fun _ s6 ⟨q6, a3, e6, w3, r6, T7, l6⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
      subst r6
      exact ⟨_, _, _, _, e6, a + S'.length, rfl, hAc.snoc v1 w2 w3, hT.snoc v2, hJ.snoc v3, okb_mem hok ok, by simpa [List.append_assoc] using T7, by omega, by omega, c7.still q6.1 q6.2, by rw [q6.1]; exact n7, by rw [q6.1]; exact st7⟩
  · rintro _ s2 ⟨M, xs, ys, Ls, e, o', rfl, v1, hT, hJ, hok, T3, k3, l3, oo, c2, n2, st2⟩
    refine wp_seqS (wp_call ((join_wp (s := s2.dec) (x := (91 : W)) (y := (93 : W)) hA hE n2 st2 91 93 rfl rfl).imp (fun _ s3 ⟨c3, n3, hs, hS⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
    have T4 := T3.snoc 93 k3 (by decide)
    exact wp_pure ⟨91 :: M ++ [93], _, e + 1, o', ⟨_, _, v1, arr_jn hT, .arr hJ⟩, (Okb.cons (by decide) (okb_jn hok)).app (Okb.cons (by decide) okb_nil), Txt.nw_add p e 1, by simpa [List.append_assoc] using T4, by omega, oo, c2.trans (c3.pre rfl rfl) oo (Nat.le_refl _), n3, hs, hS⟩

set_option maxRecDepth 8000 in
/-- **`can_obj`.** -/
theorem obj_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (ih : ∀ d', d < d' → HV C X p n z B d') (H : Tx C p n z B s.mem) (T : At B l d) (h : Cn s.mem o t) (hb : B d = 123) (dep : W) :
    wp (Nm.l_can_obj C (p + nw d) dep) (Got RV p B l d s o t) X s := by
  have T1 := T.snoc 123 hb (by decide)
  dsimp only [Nm.l_can_obj, Nm.s_can_obj]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
  rw [h.et]
  refine wp_retS (wp_call ((H.ws (s := s.dec) T1 (Txt.nw_add p d 1)).imp (fun _ s1 ⟨q1, a1, e1, w1, r1, T2, l1⟩ => ?_) fun _ _ _ x => wp_throw x))
  subst r1
  have c1 : CS s s1 o t := (CS.refl s o t).still q1.1 q1.2
  have H1 := H.step c1.same
  have n1 : Cn s1.mem o t := by rw [q1.1]; exact h
  refine wp_ev (H1.byte T2 rfl) (wp_popS (wp_seqI (fun vs s2 => ∃ M xs ys zs Ls e o', vs = [p + nw e, 278099132416 + nw (16 * t), p + nw d, dep] ∧ ValueText (123 :: M ++ [125]) (.obj xs) ∧ Ea MemberText Ls zs ∧ JPm xs ys ∧ ys.Perm zs ∧ (∀ S ∈ Ls, Okb S) ∧ At B (l ++ [123] ++ M) e ∧ B e = 125 ∧ d < e ∧
    o ≤ o' ∧ CS s s2 o t ∧ Cn s2.mem o' (t + Ls.length) ∧ Stk s2.mem t o' Ls) ?_ ?_))
  · refine wp_ite (fun _ => ?_) fun k => wp_pure ⟨a1, [], [], [], [], e1, o, rfl, .emptyObj w1, .nil, .nil, .refl _, (fun _ h => nomatch h), T2, H.is T2 125 (by decide) rfl (Decidable.not_not.1 k), by omega, Nat.le_refl _, c1, n1, .nil _ _ _⟩
    refine wp_while (fun vs s2 => ∃ A xs ys zs Ls e o', vs = [p + nw e, 278099132416 + nw (16 * t), p + nw d, dep] ∧ AccM A xs ∧ Ea MemberText Ls zs ∧ JPm xs ys ∧ ys.Perm zs ∧ (∀ S ∈ Ls, Okb S) ∧ At B (l ++ [123] ++ a1 ++ A) e ∧ d < e ∧
      o ≤ o' ∧ CS s s2 o t ∧ Cn s2.mem o' (t + Ls.length) ∧ Stk s2.mem t o' Ls) ?_ ⟨[], [], [], [], [], e1, o, rfl, .nil, .nil, .nil, .refl _, (fun _ h => nomatch h), by rw [List.append_nil]; exact T2, by omega, Nat.le_refl _, c1, n1, .nil _ _ _⟩
    rintro _ s2 ⟨A, xs, ys, zs, Ls, e, o', rfl, hAc, hT, hJ, hZ, hok, T3, l3, oo, c2, n2, st2⟩
    refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
    refine wp_seqS ?_
    show wp (PM.call (Fd C Nm.prog (nm [99, 97, 110, 95, 109, 101, 109]) [p + nw e, dep]) _ _) _ _ _
    rw [Fd_can_mem hctx]
    refine wp_call ((mem_wp (s := s2.dec.dec) hctx hA hE (fun d' h' => ih d' (by omega)) (H.step c2.same) T3 n2 dep).imp (fun _ s3 ⟨S, S', e3, a, ⟨key, v, v', v1, v2, v3⟩, ok, r3, T4, l4, oa, c3, n3, hs, hS⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
    subst r3
    have c3 : CS s2 s3 o' (t + Ls.length) := c3.pre rfl rfl
    have c4 := c2.trans c3 oo (Nat.le_add_right _ _)
    have st3 := st2.keep c3 (Nat.le_refl _) n2.tl
    refine wp_seqS (wp_call ((push_wp (s := s3.dec) hA hE n3 hs hS st3 oa).imp (fun _ s4 ⟨c5, n5, st5⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
    have c5 : CS s3 s4 (a + S'.length) t := c5.pre rfl rfl
    have c6 := c4.trans c5 (by omega) (Nat.le_refl _)
    refine wp_seqS (wp_call ((sift_wp (s := s4.dec) hA n5 st5 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).imp (fun _ s4' ⟨c5', n5', Ls', hP, st5'⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
    have c6 := c6.trans (c5'.pre rfl rfl) (by omega) (Nat.le_refl _)
    obtain ⟨zs', hZ', hT'⟩ := (hT.snoc v2).perm hP
    have hZ2 : (ys ++ [(key, v')]).Perm zs' := (hZ.append_right _).trans hZ'.symm
    have hok' : ∀ S ∈ Ls', Okb S := fun S hS => okb_mem hok ok S (hP.mem_iff.1 hS)
    rw [← hP.length_eq] at n5'
    refine wp_seqS (wp_call (((H.step c6.same).ws (s := s4'.dec) T4 rfl).imp (fun _ s5 ⟨q5, a2, e5, w2, r5, T5, l5⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
    subst r5
    have c7 : CS s s5 o t := c6.still q5.1 q5.2
    have n7 : Cn s5.mem (a + S'.length) (t + Ls'.length) := by rw [q5.1]; exact n5'
    have st7 : Stk s5.mem t (a + S'.length) Ls' := by rw [q5.1]; exact st5'
    have H7 := H.step c7.same
    refine wp_ev (H7.byte T5 rfl) (wp_popS (wp_seqS (wp_ite (fun k => wp_pure ?_) fun _ => wp_pure ?_)))
    · refine ⟨a1 ++ (A ++ S) ++ a2, _, _, _, _, e5, a + S'.length, rfl, ?_, hT', hJ.snoc v3, hZ2, hok', by simpa [List.append_assoc] using T5, H.is T5 125 (by decide) rfl k, by omega, by omega, c7, n7, st7⟩
      have := ValueText.obj w1 (hAc.one v1) w2
      simpa [List.append_assoc] using this
    · refine wp_ite (fun _ => bad_call hA (hE _) _) fun k => ?_
      have T6 := T5.snoc 44 (H.is T5 44 (by decide) rfl (Decidable.not_not.1 k)) (by decide)
      refine wp_call ((H7.ws (s := s5.dec) T6 (Txt.nw_add p e5 1)).imp (fun _ s6 ⟨q6, a3, e6, w3, r6, T7, l6⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
      subst r6
      exact ⟨_, _, _, _, _, e6, a + S'.length, rfl, hAc.snoc v1 w2 w3, hT', hJ.snoc v3, hZ2, hok', by simpa [List.append_assoc] using T7, by omega, by omega, c7.still q6.1 q6.2, by rw [q6.1]; exact n7, by rw [q6.1]; exact st7⟩
  · rintro _ s2 ⟨M, xs, ys, zs, Ls, e, o', rfl, v1, hT, hJ, hZ, hok, T3, k3, l3, oo, c2, n2, st2⟩
    refine wp_seqS (wp_call ((join_wp (s := s2.dec) (x := (123 : W)) (y := (125 : W)) hA hE n2 st2 123 125 rfl rfl).imp (fun _ s3 ⟨c3, n3, hs, hS⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
    have T4 := T3.snoc 125 k3 (by decide)
    exact wp_pure ⟨123 :: M ++ [125], _, e + 1, o', ⟨_, _, v1, obj_jn hT, .obj hJ hZ⟩, (Okb.cons (by decide) (okb_jn hok)).app (Okb.cons (by decide) okb_nil), Txt.nw_add p e 1, by simpa [List.append_assoc] using T4, by omega, oo, c2.trans (c3.pre rfl rfl) oo (Nat.le_refl _), n3, hs, hS⟩

set_option maxRecDepth 8000 in
/-- **`can_val`.** -/
theorem val_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) : ∀ (k d : Nat), z - d ≤ k → HV C X p n z B d := by
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro d hd s l dep o t H T h
    have dz := T.le_z H.hz
    have ih : ∀ d', d < d' → HV C X p n z B d' := fun d' h' => by
      first
      | exact ih d' (by omega)
      | intro s l dep o t H T h
        exact absurd (T.le_z H.hz) (by omega)
    dsimp only [Nm.l_can_val, Nm.s_can_val]
    refine wp_ite (fun _ => wp_retS (bad_call hA (hE _) _)) fun _ => wp_ev (H.byte T rfl) (wp_retS (wp_seqS (wp_ite (fun k1 => ?_) fun _ => wp_pure (wp_seqS (wp_ite (fun k2 => ?_) fun _ => wp_pure ?_)))))
    · refine wp_seqS ?_
      show wp (PM.call (Fd C Nm.prog (nm [99, 97, 110, 95, 111, 98, 106]) [p + nw d, dep + 1]) _ _) _ _ _
      rw [Fd_can_obj hctx]
      exact wp_call ((obj_wp (s := s.dec) hctx hA hE ih H T h (H.is T 123 (by decide) rfl k1) _).imp (fun _ _ g => wp_pure (wp_pure (g.pre rfl rfl))) fun _ _ _ x => wp_throw x)
    · refine wp_seqS ?_
      show wp (PM.call (Fd C Nm.prog (nm [99, 97, 110, 95, 97, 114, 114]) [p + nw d, dep + 1]) _ _) _ _ _
      rw [Fd_can_arr hctx]
      exact wp_call ((arr_wp (s := s.dec) hctx hA hE ih H T h (H.is T 91 (by decide) rfl k2) _).imp (fun _ _ g => wp_pure (wp_pure (g.pre rfl rfl))) fun _ _ _ x => wp_throw x)
    refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
    rw [h.eo]
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
    have n8 : ∀ q : W, q.toNat ≠ 281320357904 → upd1 s.mem 281320357904 (273804165120 + nw o) q = s.mem q := fun q hq => upd1_ne _ _ fun c => hq (by rw [c]; rfl)
    have ol := h.ol; have tl := h.tl
    have c3 : CS s ⟨upd1 s.mem 281320357904 (273804165120 + nw o), s.clock, s.ffi⟩ o t := ⟨rfl, fun q hq => n8 q fun c => hq (by unfold CanW; omega), fun k hk => Bt_ge (fun q hq => n8 q (by omega)) (by omega), fun q q1 q2 => n8 q (by omega)⟩
    have n3 : Cn (upd1 s.mem 281320357904 (273804165120 + nw o)) o t := ⟨(n8 _ (by decide)).trans h.eo, ol, (n8 _ (by decide)).trans h.et, tl⟩
    have g3 : upd1 s.mem 281320357904 (273804165120 + nw o) 281320357904 = 273804165120 + nw o := upd1_self _ _ _
    have H3 := H.step c3.same
    refine wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure ?_)
    · refine wp_seqS (wp_call ((pstr_wp (s := St.dec ⟨upd1 s.mem 281320357904 (273804165120 + nw o), s.clock, s.ffi⟩) hA hE H3 T n3).imp (fun _ s5 ⟨Y, Y', y, e, y1, y2, ok, r, T2, l2, a5⟩ => wp_pure (wp_pure ?_)) fun _ _ _ x => wp_throw x))
      subst r
      exact ⟨Y, Y', e, o, ⟨_, _, .str y1, .str y2, .refl _⟩, ok, rfl, T2, l2, Nat.le_refl _, c3.trans (a5.cs.pre rfl rfl) (Nat.le_refl _) (Nat.le_refl _), a5.cn, a5.st.trans g3, a5.ats⟩
    refine wp_seqS (wp_call ((tok_wp (s := St.dec ⟨upd1 s.mem 281320357904 (273804165120 + nw o), s.clock, s.ffi⟩) hA hE H3 T).imp (fun _ s2 ⟨q2, S, v, e, v1, r, T2, l2⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
    subst r
    have c4 : CS s s2 o t := c3.still q2.1 q2.2
    have n4 : Cn s2.mem o t := by rw [q2.1]; exact n3
    have g4 : s2.mem 281320357904 = 273804165120 + nw o := (congrFun q2.1 _).trans g3
    have H4 := H.step c4.same
    refine wp_seqM (fun vs s' => (s'.mem = s2.mem ∧ s'.ffi = s2.ffi) ∧ ∃ S' d' l', vs = [p + nw e, nw (B d), p + nw d', dep] ∧ ValueText S' v ∧ At B l' d' ∧ At B (l' ++ S') e) (wp_ite (fun k5 => ?_) fun _ => wp_pure ⟨⟨rfl, rfl⟩, S, d, l, rfl, v1, T, T2⟩) ?_
    · have k5 := H.is T 45 (by decide) rfl k5
      have T1 := T.snoc 45 k5 (by decide)
      refine wp_ev (H4.byte T1 (Txt.nw_add p d 1)) (wp_ite (fun k6 => ?_) fun _ => wp_pure ⟨⟨rfl, rfl⟩, S, d, l, rfl, v1, T, T2⟩)
      obtain ⟨rfl, v2⟩ := neg0 v1 T T2 k5 (H.is T1 48 (by decide) rfl k6)
      refine wp_pure ⟨⟨rfl, rfl⟩, [48], d + 1, l ++ [45], ?_, v2, T1, by rw [List.append_assoc]; exact T2⟩
      show [p + nw e, nw (B d), p + nw d + 1, dep] = _
      rw [show p + nw d + 1 = p + nw (d + 1) from Txt.nw_add p d 1]
    rintro _ s3 ⟨q3, S', d', l', rfl, v2, T3, T4⟩
    have c5 : CS s s3 o t := c4.still q3.1 q3.2
    have n5 : Cn s3.dec.mem o t := by show Cn s3.mem o t; rw [q3.1]; exact n4
    obtain ⟨u1, u2, u3, u4⟩ := (H.step c5.same).src T3 T4
    have h0 := H.h0; have h1 := H.h1; have hzn := H.hzn
    refine wp_seqS (wp_call ((cp_wp (s := s3.dec) hA hE n5 (by omega) (by omega) u1 u2).imp (fun _ s5 a5 => wp_pure (wp_pure ?_)) fun _ _ _ x => wp_throw x))
    exact ⟨S, S', e, o, ⟨v, v, v1, v2, .refl _⟩, T4.okr, rfl, T2, l2, Nat.le_refl _, c5.trans (a5.cs.pre rfl rfl) (Nat.le_refl _) (Nat.le_refl _), a5.cn, a5.st.trans ((congrFun q3.1 _).trans g4), a5.ats⟩
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.pstr_wp
#print axioms ConPanqueque.Lift.Front.val_wp
