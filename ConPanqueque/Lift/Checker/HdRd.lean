import ConPanqueque.Lift.Checker.LnAs
import ConPanqueque.Lift.Checker.RdLoop
import ConPanqueque.Lift.Checker.RkCopy
import ConLeche.Verify.Frontend.FalseLines

/-!
# the header's line, before its value

**`lineRecord_header`**: con-leche takes a line that is an object with the only key `"meta"`, whose value is an object, as a header.  **`HTx.ws`** (`fe_ws`): the blanks.  `fe_header` itself is in `HdJs`.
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

theorem Fd_header (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 104, 101, 97, 100, 101, 114]) [a] = Nm.l_fe_header C a := by unfold Fd; rw [Nm.F_fe_header hctx]; rfl
theorem Fd_fe_file (hctx : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 102, 105, 108, 101]) [a] = Nm.l_fe_file C a := by unfold Fd; rw [Nm.F_fe_file hctx]; rfl

/-- The word of a header's first bytes. -/
theorem hd_ats {m : W → W} (hw : W8 (Bt m p) 0 = 4189017755953734267) : Ats (Bt m p) 0 hdB := fun i hi => by
  have i8 : i < 8 := hi
  have hB := Bt_lt m p
  have b : Bt m p i = 4189017755953734267 / 256 ^ i % 256 := by rw [← hw, W8_byte hB 0 i8, Nat.zero_add]
  rw [Nat.zero_add, b]
  have : ∀ i (h : i < 8), 4189017755953734267 / 256 ^ i % 256 = (hdB[i]'h).toNat := by decide
  exact this i i8

/-- What the header's line changes. -/
def HdW (q : W) : Prop := q.toNat = 68719483392 ∨ q.toNat = 68719483568 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 133143986176) ∨ (273804165120 ≤ q.toNat ∧ q.toNat < 281320357912)

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.HTx.ws
