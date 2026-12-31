import ConPanqueque.Lift.Checker.CanRd
import ConPanqueque.Lift.Checker.InRun

/-!
# the whole input is re-spelled

**`Rsp l l'`**: `l'` is `l` line by line in another spelling.  **`Rsp.parse`**: con-leche's parser reads both the same.  **`respell_wp`** (`fe_respell`): the text in the memory is replaced by one in another spelling, and nothing else that anybody reads has changed.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json

variable {σ : Type}

/-! ### con-leche's side -/

/-- Two lines, texts of the same value but for the order of the members. -/
structure Ln2 (L L' : List UInt8) : Prop where
  rc : lineRecord L = lineRecord L'
  ok : Okb L
  ok' : Okb L'
  ne : L ≠ []
  ne' : L' ≠ []

/-- **`l'` is `l` in another spelling**, line by line; its last line is always finished. -/
inductive Rsp : List UInt8 → List UInt8 → Prop
  | nil : Rsp [] []
  | last {L L' : List UInt8} : Ln2 L L' → Rsp L (L' ++ [10])
  | cons {L L' l l' : List UInt8} : Ln2 L L' → Rsp l l' → Rsp (L ++ 10 :: l) (L' ++ 10 :: l')

theorem vt_ne {S : List UInt8} {v : Json} (h : ValueText S v) : S ≠ [] := by
  intro e
  cases h with
  | num h => cases h with
    | nonneg h => cases h <;> exact absurd e (List.cons_ne_nil _ _)
    | neg h => exact absurd e (List.cons_ne_nil _ _)
  | str h => cases h; simp at e
  | _ => simp at e

theorem Okb.nl {L : List UInt8} (h : Okb L) : (10 : UInt8) ∉ L := fun c => (h _ c).2 rfl
theorem Okb.tw {L : List UInt8} (h : Okb L) : L.takeWhile (· != 10) = L ∧ L.dropWhile (· != 10) = [] := by
  have hp : ∀ x ∈ L, (x != (10 : UInt8)) = true := fun x hx => by rw [bne_iff_ne]; exact (h x hx).2
  have a := List.takeWhile_append_of_pos (l₂ := []) hp
  have b := List.dropWhile_append_of_pos (l₂ := []) hp
  simp only [List.append_nil, List.takeWhile_nil, List.dropWhile_nil] at a b
  exact ⟨a, b⟩
theorem Okb.dw {L x : List UInt8} (h : Okb L) : (L ++ 10 :: x).dropWhile (· != 10) = 10 :: x := by
  rw [List.dropWhile_append_of_pos fun x hx => by rw [bne_iff_ne]; exact (h x hx).2]; rfl

/-- The first lines of both. -/
theorem Rsp.first {l l' : List UInt8} (h : Rsp l l') : (l = [] ∧ l' = []) ∨ (l ≠ [] ∧ l' ≠ [] ∧ lineRecord (l.takeWhile (· != 10)) = lineRecord (l'.takeWhile (· != 10))) := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | last h => exact .inr ⟨h.ne, by simp, by rw [h.ok.tw.1, take_cut h.ok'.nl]; exact h.rc⟩
  | cons h _ => exact .inr ⟨by simp, by simp, by rw [take_cut h.ok.nl, take_cut h.ok'.nl]; exact h.rc⟩

theorem Rsp.body {l l' : List UInt8} (h : Rsp l l') : Rsp (bodyL l) (bodyL l') := by
  unfold bodyL
  cases h with
  | nil => exact .nil
  | last h => rw [h.ok.tw.2, h.ok'.dw]; exact .nil
  | cons h h2 => rw [h.ok.dw, h.ok'.dw]; exact h2

theorem Rsp.hd {l l' : List UInt8} (h : Rsp l l') (hh : HdOk l') : HdOk l := by
  rcases h.first with ⟨a, -⟩ | ⟨-, b, c⟩
  · exact .inl a
  · exact .inr (c.trans (hh.resolve_left b))

/-- **con-leche's parser reads both the same.** -/
theorem Rsp.parse {l l' : List UInt8} (h : Rsp l l') : ∀ (st : StateD) (n : Nat), parseLines st l n = parseLines st l' n := by
  have none_ : ∀ {l : List UInt8} (st : StateD) (n : Nat), l ≠ [] → lineRecord (l.takeWhile (· != 10)) = none → parseLines st l n = none := fun {l} st n h1 h2 => by
    rw [parseLines]
    have : l.isEmpty = false := by cases l <;> simp_all
    simp [this, h2]
  induction h with
  | nil => exact fun _ _ => rfl
  | @last L L' h =>
    intro st n
    have f := (Rsp.last h).first.resolve_left fun c => h.ne c.1
    cases e : lineRecord (L.takeWhile (· != 10)) with
    | none => rw [none_ st n h.ne e, none_ st n f.2.1 (f.2.2.symm.trans e)]
    | some r => rw [parseLines_line e h.ne, parseLines_line (f.2.2.symm.trans e) f.2.1, h.ok.tw.2, h.ok'.dw]; exact congrArg _ (funext fun st' => (show parseLines st' [] (n + 1) = some st' by rw [parseLines]; rfl).symm)
  | @cons L L' l l' h h2 ih =>
    intro st n
    have f := (Rsp.cons h h2).first.resolve_left fun c => by simp at c
    cases e : lineRecord ((L ++ 10 :: l).takeWhile (· != 10)) with
    | none => rw [none_ st n f.1 e, none_ st n f.2.1 (f.2.2.symm.trans e)]
    | some r =>
      rw [parseLines_line e f.1, parseLines_line (f.2.2.symm.trans e) f.2.1, h.ok.dw, h.ok'.dw]
      exact congrArg _ (funext fun st' => ih st' (n + 1))

/-! ### A line -/

theorem iN {k : Nat} (h : k ≤ 17179869184) : (69793218560 + nw k : W).toNat = 69793218560 + k := off_nat (p := 69793218560) (by rw [show (69793218560 : W).toNat = 69793218560 from rfl]; omega)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {p : W} {n z : Nat} {B : Nat → Nat} {s : St σ}

/-- The text of a line `L` at `p` was read and `L'` was written at `D`. -/
structure LnP (p : W) (B : Nat → Nat) (D : W) (s : St σ) (w : W) (s' : St σ) (L L' : List UInt8) (e : Nat) : Prop where
  ln : Ln2 L L'
  w : w = p + nw e
  at_ : At B L e
  le : D.toNat + L'.length ≤ p.toNat + e
  end_ : s'.mem 281320357888 = D + nw L'.length
  ffi : s'.ffi = s.ffi
  txt : Ats (Bt s'.mem D) 0 L'
  rest : ∀ (b : W) k, 69793218560 ≤ b.toNat → b.toNat + k < 86973087744 → ¬ (D.toNat ≤ b.toNat + k ∧ b.toNat + k < D.toNat + L'.length) → Bt s'.mem b k = Bt s.mem b k
  same : ∀ q : W, ¬ CanW q → ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) → s'.mem q = s.mem q

set_option maxRecDepth 8000 in
/-- **`can_line`.** -/
theorem line_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) (H : Tx C p n z B s.mem) {D : W} (d0 : 69793218560 ≤ D.toNat) (d1 : D.toNat ≤ p.toNat) :
    wp (Nm.l_can_line C p D) (fun w s' => ∃ L L' e, LnP p B D s w s' L L' e) X s := by
  have h0 := H.h0; have h1 := H.h1; have hzn := H.hzn
  dsimp only [Nm.l_can_line, Nm.s_can_line]
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  obtain ⟨m0, em⟩ : ∃ m0, m0 = upd1 (upd1 s.mem 281320357888 273804165120) 281320357896 278099132416 := ⟨_, rfl⟩
  show wp _ _ _ ⟨upd1 (upd1 s.mem 281320357888 273804165120) 281320357896 278099132416, s.clock, s.ffi⟩
  rw [← em]
  have n0 : ∀ q : W, ¬ CanW q → m0 q = s.mem q := fun q hq => by
    unfold CanW at hq
    rw [em, upd1_ne _ _ (ne_of_toNat (by show _ ≠ 281320357896; omega)), upd1_ne _ _ (ne_of_toNat (by show _ ≠ 281320357888; omega))]
  have cn : Cn m0 0 0 := ⟨by rw [em, upd1_ne _ _ (by decide), upd1_self]; rfl, by omega, by rw [em, upd1_self]; rfl, by omega⟩
  have H0 : Tx C p n z B m0 := H.step n0
  refine wp_retS (wp_call ((Tx.ws (s := St.dec ⟨m0, s.clock, s.ffi⟩) H0 (.nil B) (BitVec.add_zero p).symm).imp (fun _ s1 ⟨q1, a1, e1, w1, r1, T1, l1⟩ => ?_) fun _ _ _ x => wp_throw x))
  subst r1
  have q1m : s1.mem = m0 := q1.1
  have q1f : s1.ffi = s.ffi := q1.2
  refine wp_popS (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog (nm [99, 97, 110, 95, 118, 97, 108]) [p + nw e1, 0]) _ _) _ _ _
  rw [Fd_can_val hctx]
  refine wp_call ((val_wp hctx hA hE _ e1 (Nat.le_refl _) s1.dec _ 0 0 0 (by show Tx C p n z B s1.mem; rw [q1m]; exact H0) T1 (by show Cn s1.mem 0 0; rw [q1m]; exact cn)).imp (fun _ s2 ⟨S, S', e2, a, ⟨v, v', v1, v2, v3⟩, ok, r2, T2, l2, _, c2, n2, hs, hS⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
  subst r2
  have f2 : s2.ffi = s.ffi := c2.ffi.trans q1f
  have c2s : ∀ q : W, ¬ CanW q → s2.mem q = s.mem q := fun q hq => (c2.same q hq).trans ((congrFun q1m q).trans (n0 q hq))
  refine wp_seqS (wp_call (((H.step c2s).ws (s := s2.dec) T2 rfl).imp (fun _ s3 ⟨q3, a3, e3, w3, r3, T3, l3⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
  subst r3
  have q3m : s3.mem = s2.mem := q3.1
  have q3f : s3.ffi = s.ffi := q3.2.trans f2
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_)
  rw [q3m, hs, n2.eo]
  have ez := T3.le_z H.hz
  have ol := n2.ol
  have ep := off_nat (p := p) (k := e3) (by omega)
  have ta := tN (k := a) (by omega); have tb := tN (k := a + S'.length) ol
  refine wp_ite (fun _ => wp_throw (hE _ _)) fun k => ?_
  have k : ¬ (p + nw e3 - D < 273804165120 + nw (a + S'.length) - (273804165120 + nw a)) := k
  rw [BitVec.lt_def, sbN (by omega), sbN (by omega), ep, ta, tb] at k
  have k : D.toNat + S'.length ≤ p.toNat + e3 := by omega
  let I : Nat → St σ → Prop := fun i s' => s'.ffi = s.ffi ∧ (∀ (b : W) k, 2 ^ 30 + 8 ≤ b.toNat → b.toNat + k < 335007449088 → ¬ (D.toNat ≤ b.toNat + k ∧ b.toNat + k < D.toNat + i) → Bt s'.mem b k = Bt s2.mem b k) ∧
    (∀ j (hj : j < S'.length), j < i → Bt s'.mem D j = S'[j].toNat) ∧ ∀ q : W, ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) → s'.mem q = s2.mem q
  have vs0 : [273804165120 + nw (a + S'.length), 273804165120 + nw a, p + nw e3, p, D] = [273804165120 + nw (a + S'.length), 273804165120 + nw (a + 0), p + nw e3, p, D + nw 0] := by
    rw [Nat.add_zero, show D + nw 0 = D from BitVec.add_zero D]
  refine wp_popS (wp_seqM (fun vs s' => vs = [273804165120 + nw (a + S'.length), 273804165120 + nw (a + S'.length), p + nw e3, p, D + nw S'.length] ∧ I S'.length s') (wp_while (fun vs s' => ∃ i, vs = [273804165120 + nw (a + S'.length), 273804165120 + nw (a + i), p + nw e3, p, D + nw i] ∧ i ≤ S'.length ∧ I i s') ?_
    ⟨0, vs0, Nat.zero_le _, q3f, fun _ _ _ _ _ => by rw [q3m], fun _ _ c => absurd c (Nat.not_lt_zero _), fun _ _ => by rw [q3m]⟩) ?_)
  · rintro _ s4 ⟨i, rfl, hi, f4, i1, i2, i3⟩
    have ti := tN (k := a + i) (by omega)
    refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
    · have c : ¬ (273804165120 + nw (a + i) : W) < 273804165120 + nw (a + S'.length) := iz c
      rw [BitVec.lt_def, ti, tb] at c
      obtain rfl : i = S'.length := by omega
      exact ⟨rfl, f4, i1, i2, i3⟩
    have c : (273804165120 + nw (a + i) : W) < 273804165120 + nw (a + S'.length) := inz c
    rw [BitVec.lt_def, ti, tb] at c
    have c : i < S'.length := by omega
    have a8 := align8_toNat (273804165120 + nw (a + i))
    refine wp_ev (ld8_bt (C := C) s4.mem (p := 273804165120) (k := a + i) (hA _ (by omega) (by omega) (by omega))) ?_
    have g1 : 273804165120 + (a + i) < 335007449088 := by omega
    have g2 : ¬ (D.toNat ≤ 273804165120 + (a + i) ∧ 273804165120 + (a + i) < D.toNat + i) := by omega
    have eS : Bt s4.mem 273804165120 (a + i) = S'[i].toNat := (i1 273804165120 (a + i) (by decide) g1 g2).trans (hS i c)
    have l256 := Bt_lt s4.mem 273804165120 (a + i)
    have eD := off_nat (p := D) (k := i) (by omega)
    obtain ⟨m', e1, e2, e3', e4⟩ := put hA s4.mem (a := D + nw i) (by omega) (by omega) (nw (Bt s4.mem 273804165120 (a + i)))
    refine wp_upd e1 (wp_pure ⟨i + 1, ?_, by omega, f4, fun b k b1 b2 b3 => (e3' b k b1 b2 (by omega)).trans (i1 b k b1 b2 (by omega)), fun j hj hji => ?_, fun q hq => (e4 q (by omega)).trans (i3 q hq)⟩)
    · show [273804165120 + nw (a + S'.length), 273804165120 + nw (a + i) + 1, p + nw e3, p, D + nw i + 1] = _
      rw [show 273804165120 + nw (a + i) + 1 = 273804165120 + nw (a + (i + 1)) from Txt.nw_add _ _ 1, show D + nw i + 1 = D + nw (i + 1) from Txt.nw_add _ _ 1]
    · by_cases ej : j = i
      · subst ej
        refine Eq.trans ?_ eS
        refine Eq.trans (show Bt m' D j = byt m' (D + nw j) from rfl) (e2.trans ?_)
        rw [nw64 (by omega)]; exact Nat.mod_eq_of_lt l256
      · exact (e3' _ _ (by omega) (by omega) (by omega)).trans (i2 j hj (by omega))
  · rintro _ s4 ⟨rfl, f4, i1, i2, i3⟩
    refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_)
    show ∃ L L' e, LnP p B D s (p + nw e3) ⟨upd1 s4.mem 281320357888 (D + nw S'.length), s4.clock, s4.ffi⟩ L L' e
    have n5 : ∀ q : W, q.toNat ≠ 281320357888 → upd1 s4.mem 281320357888 (D + nw S'.length) q = s4.mem q := fun q hq => upd1_ne _ _ fun c => hq (by rw [c]; rfl)
    have b5 : ∀ (b : W) k, 69793218560 ≤ b.toNat → b.toNat + k < 86973087744 → Bt (upd1 s4.mem 281320357888 (D + nw S'.length)) b k = Bt s4.mem b k := fun b k b1 b2 => by
      have e := off_nat (p := b) (k := k) (by omega); have a8 := align8_toNat (b + nw k)
      unfold Bt byt; rw [n5 _ (by omega)]
    have t1 : TextBytes (a1 ++ S ++ a3) v := .mk w1 v1 w3
    have t2 : TextBytes ([] ++ S' ++ []) v' := .mk ws_nil v2 ws_nil
    rw [List.nil_append, List.append_nil] at t2
    refine ⟨a1 ++ S ++ a3, S', e3, ⟨lineRecord_jp t1 t2 v3, T3.ok, ok, by have := vt_ne v1; simp [this], vt_ne v2⟩, rfl, T3, k, upd1_self s4.mem 281320357888 _, f4, fun j hj => ?_, fun b k b1 b2 b3 => ?_, fun q hq hq2 => ?_⟩
    · rw [Nat.zero_add]; exact (b5 _ _ d0 (by omega)).trans (i2 j hj hj)
    · refine (b5 b k b1 b2).trans ((i1 b k (by omega) (by omega) b3).trans ?_)
      have e := off_nat (p := b) (k := k) (by omega); have a8 := align8_toNat (b + nw k)
      unfold Bt byt; rw [c2s _ (by unfold CanW; omega)]
    · exact (n5 q fun c => hq (by unfold CanW; omega)).trans ((i3 q hq2).trans (c2s q hq))

/-! ### The text -/

theorem Fd_can_line (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [99, 97, 110, 95, 108, 105, 110, 101]) [a, b] = Nm.l_can_line C a b := by unfold Fd; rw [Nm.F_can_line hctx]; rfl
theorem Fd_fe_respell (hctx : CtxOK C Nm.prog Nm.exns) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 114, 101, 115, 112, 101, 108, 108]) [] = Nm.l_fe_respell C := by unfold Fd; rw [Nm.F_fe_respell hctx]; rfl

/-- **The memory holds the text in another spelling.** -/
structure RspP (s s' : St σ) (l l' : List UInt8) : Prop where
  rsp : Rsp l l'
  le : l'.length ≤ l.length + 1
  len : s'.mem 68719476736 = nw l'.length
  txt : Ats (Bt s'.mem 69793218560) 0 l'
  end0 : Bt s'.mem 69793218560 l'.length = 0
  rest : ∀ k, l.length + 1 < k → k < 17179869184 → Bt s'.mem 69793218560 k = Bt s.mem 69793218560 k
  nie : s'.mem 68719483136 = 0
  feq : s'.mem 68719483392 = 0
  same : ∀ q : W, ¬ CanW q → ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) → q.toNat ≠ 68719476736 → q.toNat ≠ 68719483136 → s'.mem q = s.mem q
  ffi : s'.ffi = s.ffi
  lim : l'.length + 1024 ≤ 17112760320

theorem Bt_sh (m : W → W) (p : W) (d k : Nat) : Bt m (p + nw d) k = Bt m p (d + k) := by unfold Bt; rw [Txt.nw_add]

set_option maxRecDepth 8000 in
/-- **`fe_respell`.** -/
theorem respell_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {l : List UInt8} (hl : s.mem 68719476736 = nw l.length) (hi : l.length + 1024 ≤ 17112760320) (ht : Ats (Bt s.mem 69793218560) 0 l) (hz0 : Bt s.mem 69793218560 l.length = 0) :
    wp (Nm.l_fe_respell C) (fun _ s' => ∃ l', RspP s s' l l') X s := by
  have pI : (69793218560 : W).toNat = 69793218560 := rfl
  dsimp only [Nm.l_fe_respell, Nm.s_fe_respell]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_)
  rw [hl]
  refine wp_ite (fun _ => wp_throw (hE _ _)) fun lc => wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_
  have lc : l.length < 17112756224 := by
    have lc : ¬ (17112756224 : W) ≤ nw l.length := lc
    rw [BitVec.le_def, nw64 (by omega), show (17112756224 : W).toNat = 17112756224 from rfl] at lc; omega
  have eL := iN (k := l.length) (by omega)
  let J : Nat → List UInt8 → St σ → Prop := fun pp r s' => pp ≤ l.length ∧ (r.length ≤ pp + 1 ∧ (pp < l.length → r.length ≤ pp)) ∧ (pp < l.length → ∀ x y, Rsp x y → Rsp (l.take pp ++ x) (r ++ y)) ∧ (pp = l.length → Rsp l r) ∧ Ats (Bt s'.mem 69793218560) 0 r ∧
    (∀ k, pp ≤ k → (pp < l.length ∨ l.length < k) → k < 17179869184 → Bt s'.mem 69793218560 k = Bt s.mem 69793218560 k) ∧ s'.ffi = s.ffi ∧ ∀ q : W, ¬ CanW q → ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) → q.toNat ≠ 68719483136 → s'.mem q = s.mem q
  have nie : ∀ (m : W → W) (w q : W), q.toNat ≠ 68719483136 → upd1 m 68719483136 w q = m q := fun m w q hq => upd1_ne _ _ fun c => hq (by rw [c]; rfl)
  have nieB : ∀ (m : W → W) (w : W) k, k < 17179869184 → Bt (upd1 m 68719483136 w) 69793218560 k = Bt m 69793218560 k := fun m w k hk => by
    have e := iN (k := k) (by omega); have a8 := align8_toNat (69793218560 + nw k)
    unfold Bt byt; rw [nie _ _ _ (by omega)]
  refine wp_retS (wp_seqI (fun vs s' => ∃ r, vs = [69793218560 + nw r.length, 69793218560 + nw l.length, 69793218560 + nw l.length] ∧ J l.length r s') (wp_while (fun vs s' => ∃ pp r, vs = [69793218560 + nw r.length, 69793218560 + nw l.length, 69793218560 + nw pp] ∧ J pp r s') ?_
    ⟨0, [], rfl, Nat.zero_le _, ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩, fun _ x y h => by simpa using h, fun h => by rw [List.eq_nil_of_length_eq_zero h.symm]; exact .nil, .nil _ _, fun k _ _ h2 => nieB _ _ k h2, rfl, fun q _ _ h => nie _ _ q h⟩) ?_)
  · rintro _ s1 ⟨pp, r, rfl, j1, j2, j3, j4, j5, j6, j7, j8⟩
    have ep := iN (k := pp) (by omega); have er := iN (k := r.length) (by have := j2.1; omega)
    refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
    · have c : ¬ (69793218560 + nw pp : W) < 69793218560 + nw l.length := iz c
      rw [BitVec.lt_def, ep, eL] at c
      obtain rfl : pp = l.length := by omega
      exact ⟨r, rfl, j1, j2, j3, j4, j5, j6, j7, j8⟩
    have c : (69793218560 + nw pp : W) < 69793218560 + nw l.length := inz c
    rw [BitVec.lt_def, ep, eL] at c
    have c : pp < l.length := by omega
    have j2 := j2.2 c
    refine wp_seqS ?_
    show wp (PM.call (Fd C Nm.prog (nm [99, 97, 110, 95, 108, 105, 110, 101]) [69793218560 + nw pp, 69793218560 + nw r.length]) _ _) _ _ _
    rw [Fd_can_line hctx]
    have H : Tx C (69793218560 + nw pp) (l.length - pp + 64) (l.length - pp) (fun k => Bt s.mem 69793218560 (pp + k)) s1.dec.dec.mem :=
      ⟨RdOk.ofA hA (by omega) (by omega), by omega, by omega, Nat.le_refl _, by show Bt s.mem _ _ = 0; rw [show pp + (l.length - pp) = l.length by omega]; exact hz0, fun k hk => (Bt_sh _ _ _ _).trans (j6 _ (by omega) (.inl c) (by omega))⟩
    refine wp_call ((line_wp hctx hA hE H (D := 69793218560 + nw r.length) (by omega) (by omega)).imp (fun _ s2 ⟨L, L', e, P⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
    obtain rfl := P.w
    have le := P.le
    have ez := P.at_.le_z H.hz
    rw [ep, er] at le
    have cut : l.take (pp + e) = l.take pp ++ L := by
      rw [List.take_add]
      congr 1
      refine List.ext_getElem (by rw [List.length_take, List.length_drop, P.at_.len]; omega) fun i h1 h2 => ?_
      have ei : i < e := by rw [← P.at_.len]; exact h2
      rw [List.getElem_take, List.getElem_drop]
      have a1 := ht (pp + i) (by omega)
      have a2 := P.at_.ats i h2
      rw [Nat.zero_add] at a1
      rw [Nat.zero_add] at a2
      exact UInt8.toNat_inj.1 (a1.symm.trans a2)
    have e2 : (69793218560 + nw pp + nw e : W) = 69793218560 + nw (pp + e) := Txt.nw_add _ _ _
    have e3 : (69793218560 + nw r.length + nw L'.length : W) = 69793218560 + nw (r ++ L').length := by rw [List.length_append]; exact Txt.nw_add _ _ _
    have epe := iN (k := pp + e) (by omega)
    have erl := iN (k := (r ++ L').length) (by rw [List.length_append]; omega)
    have lrl : (r ++ L').length = r.length + L'.length := List.length_append
    have f2 : s2.ffi = s.ffi := P.ffi.trans j7
    have t2 : Ats (Bt s2.mem 69793218560) 0 (r ++ L') := by
      refine (j5.keep fun k hk => P.rest _ k (Nat.le_refl _) (by omega) (by rw [er]; omega)).app fun i hi => ?_
      have := P.txt i hi
      rw [Bt_sh] at this
      rw [Nat.zero_add] at this ⊢; exact this
    have b2 : ∀ k, pp + e ≤ k → k < 17179869184 → Bt s2.mem 69793218560 k = Bt s.mem 69793218560 k := fun k k1 k2 => (P.rest _ k (Nat.le_refl _) (by omega) (by rw [er]; omega)).trans (j6 k (by omega) (.inl c) k2)
    have s2' : ∀ q : W, ¬ CanW q → ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) → q.toNat ≠ 68719483136 → s2.mem q = s.mem q := fun q h1 h2 h3 => (P.same q h1 h2).trans (j8 q h1 h2 h3)
    refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
    rw [P.end_, e2, e3]
    refine wp_seqI (fun vs s' => ∃ pp', vs = [69793218560 + nw (r ++ L').length, 69793218560 + nw l.length, 69793218560 + nw pp'] ∧ (pp' = pp + e + 1 ∧ pp' ≤ l.length ∧ l.take pp' = l.take pp ++ L ++ [10] ∨ pp' = pp + e ∧ pp' = l.length) ∧ s'.mem = s2.mem ∧ s'.ffi = s2.ffi) (wp_ite (fun k => ?_) fun k => wp_pure ⟨pp + e, rfl, .inr ⟨rfl, ?_⟩, rfl, rfl⟩) ?_
    · have k : (69793218560 + nw (pp + e) : W) < 69793218560 + nw l.length := k
      rw [BitVec.lt_def, epe, eL] at k
      have k : pp + e < l.length := by omega
      have a8 := align8_toNat (69793218560 + nw (pp + e))
      refine wp_ev (ld8_bt (C := C) s2.mem (p := 69793218560) (k := pp + e) (hA _ (by omega) (by omega) (by omega))) (wp_ite (fun _ => bad_call hA (hE _) _) fun k3 => ?_)
      have k3 := (nwB (Bt_lt s2.mem 69793218560 (pp + e)) (k := 10) (by decide)).1 (Decidable.not_not.1 k3)
      rw [b2 _ (Nat.le_refl _) (by omega)] at k3
      have e10 : l[pp + e] = 10 := by
        have := ht (pp + e) k
        rw [Nat.zero_add] at this
        exact UInt8.toNat_inj.1 (this.symm.trans k3)
      refine wp_pure ⟨pp + e + 1, ?_, .inl ⟨rfl, k, by rw [← List.take_append_getElem k, cut, e10]⟩, rfl, rfl⟩
      show [_, _, 69793218560 + nw (pp + e) + 1] = _
      rw [show (69793218560 + nw (pp + e) + 1 : W) = 69793218560 + nw (pp + e + 1) from Txt.nw_add _ _ 1]
    · have k : ¬ (69793218560 + nw (pp + e) : W) < 69793218560 + nw l.length := k
      rw [BitVec.lt_def, epe, eL] at k
      omega
    rintro _ s3 ⟨pp', rfl, hpp, m3, f3⟩
    have hp2 : pp' ≤ l.length ∧ pp + e ≤ pp' ∧ (pp' < l.length → pp' = pp + e + 1) := by omega
    obtain ⟨m', g1, g2, g3, g4⟩ := put hA s3.mem (a := 69793218560 + nw (r ++ L').length) (by omega) (by omega) (10 : W)
    rw [m3] at g3 g4
    have g5 : ∀ q : W, ¬ (69793218560 ≤ q.toNat ∧ q.toNat < 86973087744) → m' q = s2.mem q := fun q hq => g4 q (by omega)
    refine wp_upd g1 (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ⟨pp', r ++ L' ++ [10], ?_, hp2.1, ?_, fun h => ?_, fun h => ?_, ?_, fun k k1 kk k2 => ?_, f3.trans f2, fun q q1 q2 q3 => ?_⟩)))
    · show [69793218560 + nw (r ++ L').length + 1, _, _] = _
      rw [show (69793218560 + nw (r ++ L').length + 1 : W) = 69793218560 + nw (r ++ L' ++ [10]).length from by rw [List.length_append (bs := [10])]; exact Txt.nw_add _ _ 1]
    · simp only [List.length_append, List.length_singleton]; omega
    · intro x y hxy
      have ct := (hpp.resolve_right (by omega)).2.2
      have := j3 c _ _ (.cons P.ln hxy)
      rw [ct]; simpa [List.append_assoc] using this
    · rcases hpp with ⟨-, -, ct⟩ | ⟨q1, q2⟩
      · have := j3 c _ _ (.cons P.ln .nil)
        rw [h, List.take_length] at ct
        rw [ct]; simpa [List.append_assoc] using this
      · have := j3 c _ _ (.last P.ln)
        rw [← cut, ← q1, h, List.take_length] at this
        simpa [List.append_assoc] using this
    · refine (t2.keep fun k hk => ?_).app (.one ?_)
      · exact (nieB _ _ k (by omega)).trans (g3 _ k (by decide) (by omega) (by omega))
      · rw [Nat.zero_add]; exact (nieB _ _ _ (by omega)).trans g2
    · exact (nieB _ _ k k2).trans ((g3 _ k (by decide) (by omega) (by omega)).trans (b2 k (by omega) k2))
    · exact (nie _ _ q q3).trans ((g5 q q2).trans (s2' q q1 q2 q3))
  · rintro _ s1 ⟨r, rfl, -, ⟨j2, -⟩, -, j4, j5, j6, j7, j8⟩
    have er := iN (k := r.length) (by omega)
    obtain ⟨m', g1, g2, g3, g4⟩ := put hA s1.mem (a := 69793218560 + nw r.length) (by omega) (by omega) (0 : W)
    refine wp_upd g1 (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_pure ?_))))
    have e0 : (69793218560 + nw r.length - 69793218560 : W) = nw r.length := BitVec.eq_of_toNat_eq (by rw [sbN (by rw [er, pI]; omega), er, pI, nw64 (by omega)]; omega)
    show ∃ l', RspP s ⟨upd1 (upd1 (upd1 m' 68719476736 (69793218560 + nw r.length - 69793218560)) 68719483136 0) 68719483392 0, s1.clock, s1.ffi⟩ l l'
    rw [e0]
    obtain ⟨m2, em⟩ : ∃ m2, m2 = upd1 (upd1 (upd1 m' 68719476736 (nw r.length)) 68719483136 0) 68719483392 0 := ⟨_, rfl⟩
    rw [← em]
    have n2 : ∀ q : W, q.toNat ≠ 68719476736 → q.toNat ≠ 68719483136 → q.toNat ≠ 68719483392 → m2 q = m' q := fun q q1 q2 q3 => by
      rw [em, upd1_ne _ _ (ne_of_toNat (by show _ ≠ 68719483392; omega)), upd1_ne _ _ (ne_of_toNat (by show _ ≠ 68719483136; omega)), upd1_ne _ _ (ne_of_toNat (by show _ ≠ 68719476736; omega))]
    have b2 : ∀ k, k < 17179869184 → Bt m2 69793218560 k = Bt m' 69793218560 k := fun k hk => by
      have e := iN (k := k) (by omega); have a8 := align8_toNat (69793218560 + nw k)
      unfold Bt byt; rw [n2 _ (by omega) (by omega) (by omega)]
    refine ⟨r, j4 rfl, j2, ?_, j5.keep fun k hk => (b2 k (by omega)).trans (g3 _ k (by decide) (by omega) (by omega)), (b2 _ (by omega)).trans g2, fun k k1 k2 => (b2 k k2).trans ((g3 _ k (by decide) (by omega) (by omega)).trans (j6 k (by omega) (.inr (by omega)) k2)), ?_, ?_, fun q q1 q2 q3 q4 => ?_, j7, by omega⟩
    · show m2 _ = _
      rw [em, upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_self]
    · show m2 _ = _
      rw [em, upd1_ne _ _ (by decide), upd1_self]
    · show m2 _ = _
      rw [em, upd1_self]
    · exact (n2 q q3 q4 fun c => q1 (.inl c)).trans ((g4 q (by omega)).trans (j8 q q1 q2 q4))
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.Rsp.parse
#print axioms ConPanqueque.Lift.Front.respell_wp
