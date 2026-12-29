import ConPanqueque.Lift.Trial.LnAs
import ConPanqueque.Lift.Trial.RdLoop
import ConPanqueque.Lift.Trial.RkCopy
import ConLeche.Verify.Frontend.FalseLines

/-!
# Trial: the header's line

**`header_wp`**: `fe_header` reads the first line of a file as con-leche's header: an object with the only key `"meta"` whose value is an object.  The object's members are read by `fe_hobj`/`fe_hmem` (strings and objects), and they are JSON by the grammar.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json

variable {σ : Type}

/-! ### con-leche's side -/

/-- The first bytes of a header. -/
def hdB : List UInt8 := [123, 34, 109, 101, 116, 97, 34, 58]

theorem ws_nil : Ws [] := fun _ h => nomatch h
theorem ws_app {a b : List UInt8} (ha : Ws a) (hb : Ws b) : Ws (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c)

theorem lineRecord_header {w1 O w2 w3 : List UInt8} {kvs : List (String × Json)} (h1 : Ws w1) (hO : ValueText O (.obj kvs)) (h2 : Ws w2) (h3 : Ws w3) :
    lineRecord (hdB ++ w1 ++ O ++ w2 ++ 125 :: w3) = some .header := by
  have hk : StringText [34, 109, 101, 116, 97, 34] "meta" := string_lit (cs := ['m', 'e', 't', 'a']) (bs := [109, 101, 116, 97]) (s := "meta") (by unfold ConLeche.Json.PlainChar; decide) (by decide) (by decide)
  have hm := MembersText.one (MemberText.mk hk ws_nil h1 hO)
  have ho := ValueText.obj ws_nil hm h2
  have ht := TextBytes.mk ws_nil ho h3
  refine (lineRecord_eq_some_iff _ _).mpr ⟨.obj [("meta", .obj kvs)], ?_, ?_⟩
  · have e : hdB ++ w1 ++ O ++ w2 ++ 125 :: w3 = [] ++ (0x7B :: [] ++ ([34, 109, 101, 116, 97, 34] ++ [] ++ 0x3A :: w1 ++ O) ++ w2 ++ [0x7D]) ++ w3 := by simp [hdB]
    rw [e]; exact ht
  · rw [decodeLine_obj_eq_foldLine]
    simp [foldLine, decodeLineMembers, decodeLineMember, memberRead, FoldPayload.isAbsent, closeLine, Json.object?]

/-- The text after its first line. -/
def bodyL (l : List UInt8) : List UInt8 := (l.dropWhile (· != 10)).tail

/-- **The text starts with a header** (or is empty). -/
def HdOk (l : List UInt8) : Prop := l = [] ∨ lineRecord (l.takeWhile (· != 10)) = some .header

theorem parseLines_nil (st : StateD) (n : Nat) : parseLines st [] n = some st := by rw [parseLines]; rfl

theorem apply_header (st : StateD) : applyOk st .header 0 = some st := by
  unfold applyOk applyLine; rfl

/-- **The header leaves the state as it is.** -/
theorem parse_hd {l : List UInt8} (h : HdOk l) (st : StateD) : parseLines st l 0 = parseLines st (bodyL l) 1 := by
  rcases h with rfl | h
  · rw [show bodyL [] = [] from rfl, parseLines_nil, parseLines_nil]
  · by_cases c : l = []
    · subst c; rw [show bodyL [] = [] from rfl, parseLines_nil, parseLines_nil]
    · rw [parseLines_line h c, apply_header, Option.bind_some]
      unfold bodyL
      cases e : l.dropWhile (· != 10) with
      | nil => dsimp only [List.tail]; rw [parseLines_nil]
      | cons a r => rfl

/-- Members so far, each with its comma. -/
def AccM (a : List UInt8) (kvs : List (String × Json)) : Prop := ∀ t vs, MembersText t vs → MembersText (a ++ t) (kvs ++ vs)

theorem AccM.nil : AccM [] [] := fun _ _ h => h
theorem AccM.one {a M : List UInt8} {kvs : List (String × Json)} {kv : String × Json} (h : AccM a kvs) (hM : MemberText M kv) : MembersText (a ++ M) (kvs ++ [kv]) := h _ _ (.one hM)
theorem AccM.snoc {a M w1 w2 : List UInt8} {kvs : List (String × Json)} {kv : String × Json} (h : AccM a kvs) (hM : MemberText M kv) (h1 : Ws w1) (h2 : Ws w2) : AccM (a ++ (M ++ w1 ++ 44 :: w2)) (kvs ++ [kv]) := fun t vs ht => by
  have := h _ _ (.cons hM h1 h2 ht)
  simpa [List.append_assoc] using this

/-! ### The program's side -/

/-- The text `B` holds `l` before `d`: one more byte. -/
theorem _root_.ConPanqueque.Lift.Txt.At.snoc {B : Nat → Nat} {l : List UInt8} {d : Nat} (h : At B l d) (c : UInt8) (hc : B d = c.toNat) (h0 : c ≠ 0 ∧ c ≠ 10) : At B (l ++ [c]) (d + 1) :=
  h.bytes (.one hc) (fun x hx => by rw [List.mem_singleton.1 hx]; exact h0) rfl rfl

/-- What the reading of the header has changed. -/
structure HS (s s' : St σ) : Prop where
  ffi : s'.ffi = s.ffi
  same : ∀ q : W, q ≠ 68719483392 → (q.toNat < 132070244352 ∨ 133143986176 ≤ q.toNat) → s'.mem q = s.mem q

theorem HS.refl (s : St σ) : HS s s := ⟨rfl, fun _ _ _ => rfl⟩
theorem HS.dec {s s' : St σ} (h : HS s s') : HS s s'.dec := ⟨h.ffi, h.same⟩
theorem HS.trans {s s' s'' : St σ} (h : HS s s') (h' : HS s' s'') : HS s s'' := ⟨h'.ffi.trans h.ffi, fun q a b => (h'.same q a b).trans (h.same q a b)⟩
theorem HS.still {s s' s'' : St σ} (h : HS s s') (h1 : s''.mem = s'.mem) (h2 : s''.ffi = s'.ffi) : HS s s'' := ⟨h2.trans h.ffi, fun q a b => by rw [h1]; exact h.same q a b⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {p : W} {n z : Nat} {s : St σ}

theorem HS.rd {s' : St σ} (h : HS s s') (hr : RdOk C p n) (h0 : 69793218560 ≤ p.toNat) (h1 : p.toNat + n ≤ 86973087744) : RdAs C p n s.mem s'.mem :=
  ⟨hr, h0, h1, fun q a b => h.same q (fun c => by rw [c] at a; exact absurd a (by decide)) (.inl (by omega))⟩

/-- The text that is read. -/
structure HTx (C : Ctx) (p : W) (n z : Nat) (s : St σ) : Prop where
  hr : RdOk C p n
  h0 : 69793218560 ≤ p.toNat
  h1 : p.toNat + n ≤ 86973087744
  hzn : z + 64 ≤ n
  hz : Bt s.mem p z = 0

theorem HTx.byte (H : HTx C p n z s) {s' : St σ} (hq : HS s s') {l : List UInt8} {d : Nat} (T : At (Bt s.mem p) l d) : ld8 C s'.mem (p + nw d) = some (nw (Bt s.mem p d)) := by
  have := T.le_z H.hz; have := H.hzn
  exact (hq.rd H.hr H.h0 H.h1).b rfl (by omega)

theorem nwB {b : Nat} (hb : b < 256) {k : Nat} (hk : k < 256) : nw b = nw k ↔ b = k := nw_eq (by omega) (by omega)

/-- **`fe_ws`.** -/
theorem HTx.ws (H : HTx C p n z s) {s' : St σ} (hq : HS s s') {l : List UInt8} {d : Nat} (T : At (Bt s.mem p) l d) :
    wp (Nm.l_fe_ws C (p + nw d)) (fun w s2 => (s2.mem = s'.mem ∧ s2.ffi = s'.ffi) ∧ ∃ a e, Ws a ∧ w = p + nw e ∧ At (Bt s.mem p) (l ++ a) e ∧ d ≤ e) X s' := by
  dsimp only [Nm.l_fe_ws, Nm.s_fe_ws]
  refine wp_retS (wp_seqI (fun vs s2 => (s2.mem = s'.mem ∧ s2.ffi = s'.ffi) ∧ ∃ a e, Ws a ∧ vs = [p + nw e] ∧ At (Bt s.mem p) (l ++ a) e ∧ d ≤ e) ?_ ?_)
  · refine wp_while (fun vs s2 => (s2.mem = s'.mem ∧ s2.ffi = s'.ffi) ∧ ∃ a e, Ws a ∧ vs = [p + nw e] ∧ At (Bt s.mem p) (l ++ a) e ∧ d ≤ e) ?_ ⟨⟨rfl, rfl⟩, [], d, ws_nil, rfl, by rw [List.append_nil]; exact T, Nat.le_refl _⟩
    rintro _ s2 ⟨m, a, e, ha, rfl, Ta, de⟩
    refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
    have hB := Bt_lt s.mem p e
    refine wp_ev (H.byte (hq.still (s'' := s2.dec) m.1 m.2) Ta) (wp_popS (wp_seqS ?_))
    have go : ∀ c : UInt8, IsWs c → Bt s.mem p e = c.toNat → c ≠ 0 ∧ c ≠ 10 → (s2.mem = s'.mem ∧ s2.ffi = s'.ffi) ∧ ∃ a e', Ws a ∧ [p + nw e + 1] = [p + nw e'] ∧ At (Bt s.mem p) (l ++ a) e' ∧ d ≤ e' := fun c h1 h2 h3 =>
      ⟨m, a ++ [c], e + 1, ws_app ha fun x hx => by rw [List.mem_singleton.1 hx]; exact h1, by rw [show p + nw e + 1 = p + nw (e + 1) from nw_add p e 1], by rw [← List.append_assoc]; exact Ta.snoc c h2 h3, by omega⟩
    refine wp_ite (fun k1 => wp_ite (fun k2 => wp_ite (fun k3 => wp_pure ?_) fun k3 => wp_pure (wp_pure ?_)) fun k2 => wp_pure (wp_pure ?_)) fun k1 => wp_pure (wp_pure ?_)
    · exact ⟨m, a, e, ha, rfl, Ta, de⟩
    · exact go 13 (.inr (.inr (.inr rfl))) ((nwB hB (k := 13) (by decide)).1 (Decidable.not_not.1 k3)) (by decide)
    · exact go 9 (.inr (.inl rfl)) ((nwB hB (k := 9) (by decide)).1 (Decidable.not_not.1 k2)) (by decide)
    · exact go 32 (.inl rfl) ((nwB hB (k := 32) (by decide)).1 (Decidable.not_not.1 k1)) (by decide)
  · rintro _ s2 ⟨m, a, e, ha, rfl, Ta, de⟩
    exact wp_pure ⟨m, a, e, ha, rfl, Ta, de⟩

/-- **`fe_hstr`.** -/
theorem HTx.hstr (H : HTx C p n z s) (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s' : St σ} (hq : HS s s') {l : List UInt8} {d : Nat} (T : At (Bt s.mem p) l d) :
    wp (Nm.l_fe_hstr C (p + nw d)) (fun w s2 => HS s s2 ∧ ∃ Y y e, StringText Y y ∧ w = p + nw e ∧ At (Bt s.mem p) (l ++ Y) e ∧ d < e) X s' := by
  dsimp only [Nm.l_fe_hstr, Nm.s_fe_hstr]
  refine wp_ev (H.byte hq T) (wp_ite (fun _ => wp_retS (bad_call hA hP _)) fun k => ?_)
  have k := (nwB (Bt_lt s.mem p d) (k := 34) (by decide)).1 (Decidable.not_not.1 k)
  have T1 := T.snoc 34 k (by decide)
  have R := hq.rd H.hr H.h0 H.h1
  have hzn := H.hzn
  have hz' : Bt s'.mem p z = 0 := (R.bt (by omega)).trans H.hz
  have le1 := T1.le_z H.hz
  have T1' : At (Bt s'.mem p) (l ++ [34]) (d + 1) := T1.congr (n := n) (fun k hk => R.bt hk) (by omega)
  refine wp_retS (wp_seqS (wp_call ((js_at (Q := fun w s2 => HS s s2 ∧ ∃ Y y e, StringText Y y ∧ s2.mem 68719483392 = p + nw e ∧ At (Bt s.mem p) (l ++ Y) e ∧ d < e) hA hP hX H.hr H.h0 H.h1 hzn (s := s') (s' := s'.dec) hz' ⟨rfl, fun _ _ => rfl⟩ T1' (nw_add p d 1)
    fun s2 Y y e a1 a2 a3 a4 a5 => ⟨hq.trans ⟨a5.ffi, a5.same⟩, _, y, e, a1, a4, ?_, ?_⟩).imp (fun w s2 ⟨b1, Y, y, e, b2, b3, b4, b5⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)))
  · have := a2.congr (B' := Bt s.mem p) (n := n) (fun k hk => (R.bt hk).symm) (by omega)
    simpa [List.append_assoc] using this
  · have h1 := a2.len; have h2 := T.len
    simp only [List.length_append, List.length_singleton] at h1; omega
  · refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_pure ⟨b1, Y, y, e, b2, b3, b4, b5⟩)

/-- What `fe_hobj` finds at `d`. -/
def HOb (C : Ctx) (X : MlS → W → St σ → Prop) (p : W) (s : St σ) (d : Nat) : Prop := ∀ (s' : St σ) (l : List UInt8), HS s s' → At (Bt s.mem p) l d → Bt s.mem p d = 123 →
  wp (Nm.l_fe_hobj C (p + nw d)) (fun w s2 => HS s s2 ∧ ∃ O kvs e, ValueText O (.obj kvs) ∧ w = p + nw e ∧ At (Bt s.mem p) (l ++ O) e ∧ d < e) X s'

theorem Fd_hobj (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 104, 111, 98, 106]) [a] = Nm.l_fe_hobj C a := by unfold Fd; rw [Nm.F_fe_hobj hctx]; rfl
theorem Fd_hmem (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 104, 109, 101, 109]) [a] = Nm.l_fe_hmem C a := by unfold Fd; rw [Nm.F_fe_hmem hctx]; rfl
theorem Fd_header (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 104, 101, 97, 100, 101, 114]) [a] = Nm.l_fe_header C a := by unfold Fd; rw [Nm.F_fe_header hctx]; rfl
theorem Fd_fe_file (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 102, 105, 108, 101]) [a] = Nm.l_fe_file C a := by unfold Fd; rw [Nm.F_fe_file hctx]; rfl

set_option maxRecDepth 8000 in
/-- **`fe_hmem`.** -/
theorem HTx.hmem (H : HTx C p n z s) (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {s' : St σ} (hq : HS s s') {l : List UInt8} {d : Nat} (T : At (Bt s.mem p) l d)
    (ih : ∀ d', d < d' → HOb C X p s d') :
    wp (Nm.l_fe_hmem C (p + nw d)) (fun w s2 => HS s s2 ∧ ∃ M kv a e, MemberText M kv ∧ Ws a ∧ w = p + nw e ∧ At (Bt s.mem p) (l ++ (M ++ a)) e ∧ d < e) X s' := by
  dsimp only [Nm.l_fe_hmem, Nm.s_fe_hmem]
  refine wp_retS (wp_call ((H.hstr hA hP hX hq.dec T).imp (fun _ s1 ⟨q1, K, key, e1, k1, r1, T1, l1⟩ => ?_) fun _ _ _ x => wp_throw x))
  subst r1
  refine wp_popS (wp_seqS (wp_call ((H.ws q1.dec T1).imp (fun _ s2 ⟨q2, a1, e2, w1, r2, T2, l2⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)))
  subst r2
  have q2 : HS s s2 := q1.still q2.1 q2.2
  refine wp_ev (H.byte q2 T2) (wp_ite (fun _ => bad_call hA hP _) fun k => ?_)
  have k := (nwB (Bt_lt s.mem p e2) (k := 58) (by decide)).1 (Decidable.not_not.1 k)
  have T3 := T2.snoc 58 k (by decide)
  refine wp_seqS ?_
  show wp (PM.call (Nm.l_fe_ws C (p + nw e2 + nw 1)) _ _) _ _ _
  rw [nw_add p e2 1]
  refine wp_call ((H.ws q2.dec T3).imp (fun _ s3 ⟨q3, a2, e3, w2, r3, T4, l3⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
  subst r3
  have q3 : HS s s3 := q2.still q3.1 q3.2
  refine wp_ev (H.byte q3 T4) ?_
  -- the value
  refine wp_seqI (fun vs s4 => HS s s4 ∧ ∃ S v e4, vs = [p + nw e4, p + nw d] ∧ ValueText S v ∧ At (Bt s.mem p) (l ++ K ++ a1 ++ [58] ++ a2 ++ S) e4 ∧ e3 < e4) ?_ ?_
  · refine wp_ite (fun k2 => ?_) fun _ => ?_
    · have k2 := (nwB (Bt_lt s.mem p e3) (k := 123) (by decide)).1 k2
      show wp (PM.call (Fd C Nm.prog (nm [102, 101, 95, 104, 111, 98, 106]) [p + nw e3]) _ _) _ _ _
      rw [Fd_hobj hctx]
      exact wp_call ((ih e3 (by omega) _ _ q3.dec T4 k2).imp (fun _ s4 ⟨q4, O, kvs, e4, o1, r4, T5, l4⟩ => wp_pure ⟨q4, O, _, e4, by rw [r4]; rfl, o1, T5, l4⟩) fun _ _ _ x => wp_throw x)
    · exact wp_call ((H.hstr hA hP hX q3.dec T4).imp (fun _ s4 ⟨q4, O, y, e4, o1, r4, T5, l4⟩ => wp_pure ⟨q4, O, _, e4, by rw [r4]; rfl, .str o1, T5, l4⟩) fun _ _ _ x => wp_throw x)
  rintro _ s4 ⟨q4, S, v, e4, rfl, hv, T5, l4⟩
  refine wp_call ((H.ws q4.dec T5).imp (fun _ s5 ⟨q5, a3, e5, w3, r5, T6, l5⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
  refine ⟨q4.still q5.1 q5.2, _, _, a3, e5, .mk k1 w1 w2 hv, w3, r5, ?_, by omega⟩
  simpa [List.append_assoc] using T6

set_option maxRecDepth 8000 in
/-- **`fe_hobj`.** -/
theorem HTx.hobj (H : HTx C p n z s) (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) : ∀ (k d : Nat), z - d ≤ k → HOb C X p s d := by
  intro k
  induction k with
  | zero =>
    intro d hd s' l _ T hb
    have := T.le_z H.hz
    obtain rfl : d = z := by omega
    rw [H.hz] at hb; exact absurd hb (by decide)
  | succ k ih =>
    intro d hd s' l hq T hb
    have T1 := T.snoc 123 hb (by decide)
    dsimp only [Nm.l_fe_hobj, Nm.s_fe_hobj]
    refine wp_retS ?_
    show wp (PM.call (Nm.l_fe_ws C (p + nw d + nw 1)) _ _) _ _ _
    rw [nw_add p d 1]
    refine wp_call ((H.ws hq.dec T1).imp (fun _ s1 ⟨q1, a1, e1, w1, r1, T2, l1⟩ => ?_) fun _ _ _ x => wp_throw x)
    subst r1
    have q1 : HS s s1 := hq.still q1.1 q1.2
    refine wp_ev (H.byte q1 T2) (wp_ite (fun k2 => wp_pure ?_) fun _ => ?_)
    · have k2 := (nwB (Bt_lt s.mem p e1) (k := 125) (by decide)).1 k2
      have T3 := T2.snoc 125 k2 (by decide)
      refine ⟨q1, _, [], e1 + 1, .emptyObj w1, nw_add p e1 1, ?_, by omega⟩
      simpa [List.append_assoc] using T3
    refine wp_popS (wp_seqI (fun vs s2 => HS s s2 ∧ ∃ M a kvs e, vs = [p + nw e, p + nw d] ∧ MembersText M kvs ∧ Ws a ∧ At (Bt s.mem p) (l ++ [123] ++ a1 ++ M ++ a) e ∧ Bt s.mem p e = 125 ∧ d < e) ?_ ?_)
    · refine wp_while (fun vs s2 => HS s s2 ∧ ∃ A kvs e, vs = [p + nw e, p + nw d] ∧ AccM A kvs ∧ At (Bt s.mem p) (l ++ [123] ++ a1 ++ A) e ∧ d < e) ?_ ⟨q1, [], [], e1, rfl, .nil, by rw [List.append_nil]; exact T2, by omega⟩
      rintro _ s2 ⟨q2, A, kvs, e, rfl, hAc, T3, l3⟩
      refine ⟨1, rfl, fun c => absurd c (by decide), fun _ => ?_⟩
      refine wp_seqS ?_
      show wp (PM.call (Fd C Nm.prog (nm [102, 101, 95, 104, 109, 101, 109]) [p + nw e]) _ _) _ _ _
      rw [Fd_hmem hctx]
      refine wp_call ((H.hmem hctx hA hP hX q2.dec.dec T3 fun d' h' => ih d' (by omega)).imp (fun _ s3 ⟨q3, M1, kv, a, e3, m1, m2, r3, T4, l4⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
      subst r3
      refine wp_ev (H.byte q3 T4) (wp_popS (wp_seqS (wp_ite (fun k3 => wp_pure ?_) fun _ => wp_pure ?_)))
      · have k3 := (nwB (Bt_lt s.mem p e3) (k := 125) (by decide)).1 k3
        exact ⟨q3, A ++ M1, a, _, e3, rfl, hAc.one m1, m2, by simpa [List.append_assoc] using T4, k3, by omega⟩
      · refine wp_ite (fun _ => bad_call hA hP _) fun k4 => ?_
        have k4 := (nwB (Bt_lt s.mem p e3) (k := 44) (by decide)).1 (Decidable.not_not.1 k4)
        have T5 := T4.snoc 44 k4 (by decide)
        show wp (PM.call (Nm.l_fe_ws C (p + nw e3 + nw 1)) _ _) _ _ _
        rw [nw_add p e3 1]
        refine wp_call ((H.ws q3.dec T5).imp (fun _ s4 ⟨q4, a2, e4, w4, r4, T6, l6⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
        subst r4
        exact ⟨q3.still q4.1 q4.2, _, _, e4, rfl, hAc.snoc m1 m2 w4, by simpa [List.append_assoc] using T6, by omega⟩
    · rintro _ s2 ⟨q2, M1, a, kvs, e, rfl, m1, m2, T3, k3, l3⟩
      have T4 := T3.snoc 125 k3 (by decide)
      refine wp_pure ⟨q2, _, kvs, e + 1, .obj w1 m1 m2, nw_add p e 1, ?_, by omega⟩
      simpa [List.append_assoc] using T4

/-- The word of a header's first bytes. -/
theorem hd_ats {m : W → W} (hw : W8 (Bt m p) 0 = 4189017755953734267) : Ats (Bt m p) 0 hdB := fun i hi => by
  have i8 : i < 8 := hi
  have hB := Bt_lt m p
  have b : Bt m p i = 4189017755953734267 / 256 ^ i % 256 := by rw [← hw, W8_byte hB 0 i8, Nat.zero_add]
  rw [Nat.zero_add, b]
  have : ∀ i (h : i < 8), 4189017755953734267 / 256 ^ i % 256 = (hdB[i]'h).toNat := by decide
  exact this i i8

/-- What the header's line changes. -/
def HdW (q : W) : Prop := q.toNat = 68719483392 ∨ q.toNat = 68719483568 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 133143986176)

set_option maxRecDepth 8000 in
/-- **`fe_header`**: the text begins with a line `T` that is a header; the reading goes on after it. -/
theorem HTx.header (H : HTx C p n z s) (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hP : ∀ s, X (nm [69, 114, 114]) 15 s) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) :
    wp (Nm.l_fe_header C p) (fun w s2 => (s2.ffi = s.ffi ∧ ∀ q, ¬ HdW q → s2.mem q = s.mem q) ∧ ∃ T e, 8 ≤ e ∧ lineRecord T = some .header ∧ At (Bt s.mem p) T e ∧ (w = p + nw e ∧ s.mem 68719483480 = p + nw e ∨ w = p + nw (e + 1) ∧ Bt s.mem p e = 10)) X s := by
  have q0 : p = p + nw 0 := (BitVec.add_zero p).symm
  have hzn := H.hzn
  dsimp only [Nm.l_fe_header, Nm.s_fe_header]
  refine wp_ev (H.hr.w0 q0 (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg1 p) c)
  refine wp_ev (H.hr.w q0 8 rfl rfl (by omega)) (wp_ite (fun _ => ?_) fun c => absurd (sg2 p) c)
  have w8 := H.hr.win (m := s.mem) q0 0 8 rfl rfl (by omega)
  refine wp_ite (fun _ => wp_retS (bad_call hA hP _)) fun k => ?_
  rw [Decidable.not_not.1 k] at w8
  have T0 : At (Bt s.mem p) hdB 8 := ⟨hd_ats w8.symm, rfl, by decide⟩
  have h0 := HS.refl s
  refine wp_retS ?_
  show wp (PM.call (Nm.l_fe_ws C (p + nw 8)) _ _) _ _ _
  refine wp_call ((H.ws h0.dec T0).imp (fun _ s1 ⟨q1, a1, e1, w1, r1, T1, l1⟩ => ?_) fun _ _ _ x => wp_throw x)
  subst r1
  have q1 : HS s s1 := h0.still q1.1 q1.2
  refine wp_ev (H.byte q1 T1) (wp_ite (fun _ => wp_popS (bad_call hA hP _)) fun k1 => ?_)
  have k1 := (nwB (Bt_lt s.mem p e1) (k := 123) (by decide)).1 (Decidable.not_not.1 k1)
  refine wp_popS (wp_seqS ?_)
  show wp (PM.call (Fd C Nm.prog (nm [102, 101, 95, 104, 111, 98, 106]) [p + nw e1]) _ _) _ _ _
  rw [Fd_hobj hctx]
  refine wp_call ((H.hobj hctx hA hP hX _ e1 (Nat.le_refl _) _ _ q1.dec T1 k1).imp (fun _ s2 ⟨q2, O, kvs, e2, o1, r2, T2, l2⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
  subst r2
  refine wp_seqS (wp_call ((H.ws q2.dec T2).imp (fun _ s3 ⟨q3, a2, e3, w2, r3, T3, l3⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x))
  subst r3
  have q3 : HS s s3 := q2.still q3.1 q3.2
  refine wp_ev (H.byte q3 T3) (wp_ite (fun _ => bad_call hA hP _) fun k3 => ?_)
  have k3 := (nwB (Bt_lt s.mem p e3) (k := 125) (by decide)).1 (Decidable.not_not.1 k3)
  have T4 := T3.snoc 125 k3 (by decide)
  refine wp_seqS ?_
  show wp (PM.call (Nm.l_fe_ws C (p + nw e3 + nw 1)) _ _) _ _ _
  rw [nw_add p e3 1]
  refine wp_call ((H.ws q3.dec T4).imp (fun _ s4 ⟨q4, a3, e4, w3, r4, T5, l5⟩ => wp_pure ?_) fun _ _ _ x => wp_throw x)
  subst r4
  have q4 : HS s s4 := q3.still q4.1 q4.2
  have hT : lineRecord (hdB ++ a1 ++ O ++ a2 ++ [125] ++ a3) = some .header := by
    have := lineRecord_header w1 o1 w2 w3
    simpa [List.append_assoc] using this
  have fr : ∀ q, ¬ HdW q → upd1 s4.mem 68719483568 1 q = s.mem q := fun q hq => by
    rw [upd1_ne _ _ fun c => hq (.inr (.inl (by rw [c]; rfl)))]
    exact q4.same q (fun c => hq (.inl (by rw [c]; rfl))) (by unfold HdW at hq; omega)
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_)
  have en : upd1 s4.mem 68719483568 1 68719483480 = s.mem 68719483480 := fr _ (by unfold HdW; decide)
  refine wp_ite (fun c => wp_pure ⟨⟨q4.ffi, fr⟩, _, e4, by omega, hT, T5, .inl ⟨rfl, ?_⟩⟩) fun _ => ?_
  · exact en.symm.trans (Eq.symm c)
  have by5 : ld8 C (upd1 s4.mem 68719483568 1) (p + nw e4) = some (nw (Bt s.mem p e4)) := by
    have hh0 := H.h0
    have R : RdAs C p n s.mem (upd1 s4.mem 68719483568 1) := (q4.rd H.hr H.h0 H.h1).next fun q a _ => upd1_ne _ _ fun c => by rw [c] at a; exact absurd a (by decide)
    have := T5.le_z H.hz
    exact R.b rfl (by omega)
  refine wp_ev by5 (wp_ite (fun _ => bad_call hA hP _) fun k5 => wp_pure ⟨⟨q4.ffi, fr⟩, _, e4, by omega, hT, T5, .inr ⟨nw_add p e4 1, ?_⟩⟩)
  exact (nwB (Bt_lt s.mem p e4) (k := 10) (by decide)).1 (Decidable.not_not.1 k5)
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.HTx.header
