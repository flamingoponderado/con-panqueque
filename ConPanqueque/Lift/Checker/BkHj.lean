import ConPanqueque.Lift.Checker.BkHi

/-!
# the slots of a recursor family

The binders after the parameters, read one by one: a motive names a class, a minor premise names
the class it concludes at. **`Kx.SlT`** is the table of the slots read so far, **`Kx.classVar`**
the class of a variable (`ind_class_of_var`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Verify
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-! ### Slots and motives -/

/-- Is it a motive? -/
def isMot : ClassSlot → Bool
  | .motive _ => true
  | _ => false

theorem motPos_snoc (sl : List ClassSlot) (c : ClassSlot) : motPos (sl ++ [c]) = motPos sl ++ if isMot c then [sl.length] else [] := by
  unfold motPos
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · refine List.filter_congr fun i hi => ?_
    rw [List.getElem?_append_left (List.mem_range.1 hi)]
  · rw [List.filter_cons, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    cases c <;> rfl

theorem motPos_lt (sl : List ClassSlot) : ∀ i ∈ motPos sl, i < sl.length := fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1

theorem motNext_eq (sl : List ClassSlot) (c : ClassSlot) (np : Nat) : motNext np (motPos sl) (np + sl.length) c = motPos (sl ++ [c]) := by
  rw [motPos_snoc]
  cases c with
  | motive k => show _ ++ [np + sl.length - np] = _; rw [Nat.add_sub_cancel_left]; rfl
  | minor _ _ _ => exact (List.append_nil _).symm

/-- The class of the slot `q`. -/
def slCls (sl : List ClassSlot) (q : Nat) : Option Nat := match sl[q]? with
  | some (.motive _) => some (motPos (sl.take q)).length
  | _ => none

theorem motPos_find : ∀ (n : Nat) (sl : List ClassSlot), sl.length = n → ∀ q, (motPos sl).findIdx? (· == q) = slCls sl q
  | 0, sl, h, q => by cases List.length_eq_zero_iff.1 h; rfl
  | n + 1, sl, h, q => by
    obtain ⟨t, c, rfl⟩ : ∃ t c, sl = t ++ [c] := ⟨sl.dropLast, sl.getLast (fun e => by rw [e] at h; exact nomatch h), (List.dropLast_concat_getLast _).symm⟩
    have ht : t.length = n := by rw [List.length_append, List.length_singleton] at h; omega
    rw [motPos_snoc, List.findIdx?_append, motPos_find n t ht q]
    unfold slCls
    rcases Nat.lt_trichotomy q t.length with hq | hq | hq
    · rw [List.getElem?_append_left hq, List.take_append_of_le_length (Nat.le_of_lt hq)]
      have : (if isMot c then [t.length] else []).findIdx? (· == q) = none := by
        cases isMot c with
        | false => rfl
        | true =>
          show List.findIdx? _ [t.length] = none
          rw [List.findIdx?_cons, show (t.length == q) = false from beq_eq_false_iff_ne.2 (by omega)]; rfl
      rw [this]
      cases t[q]? with
      | none => rfl
      | some d => cases d <;> rfl
    · subst hq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_eq_none (Nat.le_refl _), List.take_left]
      cases c with
      | minor _ _ _ => rfl
      | motive k =>
        show (none : Option Nat).or (Option.map _ (List.findIdx? _ [t.length])) = _
        rw [List.findIdx?_cons, show (t.length == t.length) = true from beq_self_eq_true _]
        show some (0 + _) = _; rw [Nat.zero_add]; rfl
    · rw [List.getElem?_eq_none (Nat.le_of_lt hq), List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)]
      cases isMot c with
      | false => rfl
      | true =>
        show (none : Option Nat).or (Option.map _ (List.findIdx? _ [t.length])) = _
        rw [List.findIdx?_cons, show (t.length == q) = false from beq_eq_false_iff_ne.2 (by omega)]; rfl

theorem classOf_eq (np : Nat) (sl : List ClassSlot) (v : Nat) : classOfMotiveVar np (motPos sl) v = if np ≤ v then slCls sl (v - np) else none := by
  unfold classOfMotiveVar
  split
  · exact motPos_find _ sl rfl _
  · rfl

theorem slCls_lt {sl : List ClassSlot} {q c : Nat} (h : slCls sl q = some c) : c < sl.length := by
  unfold slCls at h
  split at h
  · rename_i k hk
    cases h
    obtain ⟨hq, -⟩ := List.getElem?_eq_some_iff.1 hk
    have : (motPos (sl.take q)).length ≤ (sl.take q).length := by
      unfold motPos; exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
    rw [List.length_take] at this; omega
  · exact nomatch h

/-! ### Read one by one -/

/-- **The slots, read off the variables of the opened type.** -/
theorem slots_of {nPc : Name → Nat} {np : Nat} : ∀ (n : Nat) (dn : List ClassSlot) {e r : Expr} {fvs : List Expr} (_ : openPisAtFvars n e (np + dn.length) = some (fvs, r)) (sl : List ClassSlot) (_ : sl.length = n)
    (_ : ∀ i (h : i < sl.length), slotRead nPc np (motPos (dn ++ sl.take i)) (np + dn.length + i) (fvs.getD i default).fvarTypeD = some sl[i]), classReadSlots nPc np n (motPos dn) (np + dn.length) e = some sl
  | 0, _, _, _, _, _, sl, hl, _ => by cases List.length_eq_zero_iff.1 hl; rfl
  | n + 1, dn, .forallE a b, r, fvs, ho, c :: sl, hl, hs => by
    unfold openPisAtFvars at ho
    dsimp only at ho
    split at ho
    · rename_i fs e2 h3
      cases ho
      rw [classReadSlots_eq]
      have h0 := hs 0 (Nat.succ_pos _)
      rw [List.take_zero, List.append_nil] at h0
      have h0 : slotRead nPc np (motPos dn) (np + dn.length) a = some c := h0
      rw [h0, Option.bind_some, motNext_eq]
      have hle : np + dn.length + 1 = np + (dn ++ [c]).length := by rw [List.length_append, List.length_singleton]; omega
      rw [hle] at h3 ⊢
      rw [slots_of n (dn ++ [c]) h3 sl (by simpa using hl) fun i hi => ?_]
      · rfl
      · have := hs (i + 1) (Nat.succ_lt_succ hi)
        rw [List.take_succ_cons, List.append_cons] at this
        rw [← hle, show np + dn.length + 1 + i = np + dn.length + (i + 1) by omega]
        exact this
    · exact nomatch ho
  | _ + 1, _, .bvar _, _, _, ho, _, _, _ | _ + 1, _, .fvar .., _, _, ho, _, _, _ | _ + 1, _, .sort _, _, _, ho, _, _, _ | _ + 1, _, .const .., _, _, ho, _, _, _ | _ + 1, _, .lit _, _, _, ho, _, _, _
  | _ + 1, _, .app .., _, _, ho, _, _, _ | _ + 1, _, .lam .., _, _, ho, _, _, _ | _ + 1, _, .letE .., _, _, ho, _, _, _ | _ + 1, _, .proj .., _, _, ho, _, _, _ => nomatch ho

theorem fn_inst {b a : Expr} {k : Nat} (h : b.getAppFn = .bvar k) (d : Nat) (hk : k ≠ d) : (b.instantiate1 a d).getAppFn = .bvar (if k > d then k - 1 else k) := by
  induction b with
  | bvar i =>
    cases h
    unfold Expr.instantiate1
    rw [ite_eq_right hk]; split <;> rfl
  | app f x ih _ => exact ih h
  | _ => exact nomatch h

theorem fn_inst_at {b : Expr} {i : Nat} {t : Expr} {d : Nat} (h : b.getAppFn = .bvar d) : (b.instantiate1 (.fvar i t) d).getAppFn = .fvar i t := by
  induction b with
  | bvar i => cases h; unfold Expr.instantiate1; rw [ite_eq_left rfl]; rfl
  | app f x ih _ => exact ih h
  | _ => exact nomatch h

theorem strip_inst {v : Expr} : ∀ (n : Nat) {e b : Expr} {ds : List Expr} (d : Nat), e.stripPis n = some (ds, b) → ∃ ds', (e.instantiate1 v d).stripPis n = some (ds', b.instantiate1 v (d + n))
  | 0, _, _, _, _, h => by cases h; exact ⟨[], rfl⟩
  | n + 1, .forallE a c, b, ds, d, h => by
    unfold Expr.stripPis at h
    cases hc : c.stripPis n with
    | none => rw [hc] at h; exact nomatch h
    | some q =>
      obtain ⟨ds1, b1⟩ := q
      rw [hc] at h
      cases h
      obtain ⟨ds', h'⟩ := strip_inst (v := v) n (d + 1) hc
      refine ⟨a.instantiate1 v d :: ds', ?_⟩
      show (Expr.forallE (a.instantiate1 v d) (c.instantiate1 v (d + 1))).stripPis (n + 1) = _
      unfold Expr.stripPis
      rw [h', show d + 1 + n = d + (n + 1) by omega]; rfl
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar .., _, _, _, h | _ + 1, .sort _, _, _, _, h | _ + 1, .const .., _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .app .., _, _, _, h | _ + 1, .lam .., _, _, _, h | _ + 1, .letE .., _, _, _, h | _ + 1, .proj .., _, _, _, h => nomatch h

/-- **The head of a stripped type** is the variable the opened one has. -/
theorem head_open : ∀ (n : Nat) {e b : Expr} {ds : List Expr} (d : Nat) {k : Nat}, e.stripPis n = some (ds, b) → b.getAppFn = .bvar k → k < n → ∃ fvs r t, openPisAtFvars n e d = some (fvs, r) ∧ r.getAppFn = .fvar (d + (n - 1 - k)) t
  | 0, _, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, .forallE a c, b, ds, d, k, h, hb, hk => by
    unfold Expr.stripPis at h
    cases hc : c.stripPis n with
    | none => rw [hc] at h; exact nomatch h
    | some q =>
      obtain ⟨ds1, b1⟩ := q
      rw [hc] at h
      cases h
      obtain ⟨ds', h'⟩ := strip_inst (v := .fvar d a) n 0 hc
      rw [Nat.zero_add] at h'
      by_cases hkn : k = n
      · subst hkn
        have hf : (b.instantiate1 (.fvar d a) k).getAppFn = .fvar d a := fn_inst_at hb
        have hs : ((c.instantiate1 (.fvar d a)).stripPis k).isSome = true := by rw [h']; rfl
        obtain ⟨fvs, r, ho⟩ := ConLeche.Model.openPisAtFvars_of_stripPis k (d + 1) hs
        refine ⟨.fvar d a :: fvs, r, a, by unfold openPisAtFvars; dsimp only; rw [ho], ?_⟩
        rw [openPisAtFvars_instSeq k ho h', show d + (k + 1 - 1 - k) = d by omega]
        generalize b.instantiate1 (.fvar d a) k = q at hf
        clear ho h' hs
        generalize k - 1 = m
        induction fvs generalizing q m with
        | nil => exact hf
        | cons f fs ih =>
          refine ih _ ?_ _
          clear ih hb
          induction q with
          | fvar i t => cases hf; rfl
          | app g x ihg _ => exact ihg hf
          | _ => exact nomatch hf
      · obtain ⟨fvs, r, t, o1, o2⟩ := head_open n (d + 1) (k := k) h' (by rw [fn_inst hb n hkn, ite_eq_right (by omega)]) (by omega)
        exact ⟨.fvar d a :: fvs, r, t, by unfold openPisAtFvars; dsimp only; rw [o1], by rw [o2]; congr 1; omega⟩
  | _ + 1, .bvar _, _, _, _, _, h, _, _ | _ + 1, .fvar .., _, _, _, _, h, _, _ | _ + 1, .sort _, _, _, _, _, h, _, _ | _ + 1, .const .., _, _, _, _, h, _, _ | _ + 1, .lit _, _, _, _, _, h, _, _
  | _ + 1, .app .., _, _, _, _, h, _, _ | _ + 1, .lam .., _, _, _, _, h, _, _ | _ + 1, .letE .., _, _, _, _, h, _, _ | _ + 1, .proj .., _, _, _, _, h, _, _ => nomatch h

/-! ### The table -/

abbrev soA (p : W) (i : Nat) : W := p + nw i <<< (5 : Nat)

theorem soA_nat {p : W} {i : Nat} (hi : i < 2 ^ 32) (hp : p.toNat < 2 ^ 39) : (soA p i).toNat = p.toNat + 32 * i := by
  show (p + nw i <<< (5 : Nat)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat hi, Nat.shiftLeft_eq]
  omega

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

/-- **The hypotheses of a minor premise**: field and class. -/
def Kx.IhR (x : Kx V G g0 s) (q : W) (ihs : List (Nat × Nat)) : Prop := q.toNat % 8 = 0 ∧ 283467841536 ≤ q.toNat ∧ q.toNat + 8 * ihs.length ≤ x.top ∧
  ∀ i (h : i < ihs.length), ld32 C s.mem (q + nw i <<< (3 : Nat)) = some (nw ihs[i].1) ∧ ld32 C s.mem (q + nw i <<< (3 : Nat) + 4) = some (nw ihs[i].2) ∧ ihs[i].1 < 2 ^ 32 ∧ ihs[i].2 < 2 ^ 32

/-- **A slot at `a`**; a motive is the class `c`; the arrays lie from `lo` on. -/
def Kx.SlO (x : Kx V G g0 s) (lo : Nat) (a : W) (c : Nat) : ClassSlot → Prop
  | .motive k => ld32 C s.mem (a + 0) = some 0 ∧ (∃ w, ld32 C s.mem (a + 4) = some w ∧ x.Nm w k.ind) ∧ (∃ w, ld32 C s.mem (a + 8) = some w ∧ x.Ls w k.lvls) ∧ ld32 C s.mem (a + 12) = some (nw c) ∧
    (∃ d, s.mem (a + 16) = d ∧ x.Ts d k.ds ∧ lo ≤ d.toNat) ∧ ld32 C s.mem (a + 24) = some (nw k.ds.length) ∧ k.ds.length < 2 ^ 32
  | .minor j K ihs => ld32 C s.mem (a + 0) = some 1 ∧ ld32 C s.mem (a + 4) = some (nw j) ∧ (∃ w, ld32 C s.mem (a + 8) = some w ∧ x.Nm w K) ∧ (∃ q, s.mem (a + 16) = q ∧ x.IhR q ihs ∧ lo ≤ q.toNat) ∧ ld32 C s.mem (a + 24) = some (nw ihs.length) ∧ ihs.length < 2 ^ 32

/-- **The slots `sl` lie at `p`.** -/
def Kx.SlT (x : Kx V G g0 s) (lo : Nat) (p : W) (sl : List ClassSlot) : Prop := p.toNat % 8 = 0 ∧ 283467841536 ≤ p.toNat ∧ p.toNat + 32 * sl.length ≤ lo ∧ lo ≤ x.top ∧ ∀ i (h : i < sl.length), x.SlO lo (soA p i) (motPos (sl.take i)).length sl[i]

/-- The hypotheses stay. -/
theorem Kx.Frd.ihR {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} {H : Nat → Prop} (hl : x.Le k Z y) (hF : x.Frd H s') {q : W} (hH : ∀ a, q.toNat ≤ a → ¬ H a) {ihs : List (Nat × Nat)} (h : x.IhR q ihs) : y.IhR q ihs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ht := x.th
  refine ⟨h1, h2, Nat.le_trans h3 hl.top, fun i hi => ?_⟩
  have e : (q + nw i <<< (3 : Nat)).toNat = q.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  have e4 : (q + nw i <<< (3 : Nat) + 4).toNat = q.toNat + 8 * i + 4 := by rw [BitVec.toNat_add, e, show (4 : W).toNat = 4 from rfl]; omega
  rw [hF _ (by omega) (by omega) (by omega) (hH _ (by omega)), hF _ (by omega) (by omega) (by omega) (hH _ (by omega))]
  exact h4 i hi

/-- A slot stays where its words and the arrays do. -/
theorem Kx.SlO.keep {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} {H : Nat → Prop} (hl : x.Le k Z y) (hF : x.Frd H s') {lo : Nat} (hH : ∀ a, lo ≤ a → ¬ H a) {a : W} {c : Nat} {o : ClassSlot} (h : x.SlO lo a c o) (ha : a.toNat % 8 = 0) (ha2 : a.toNat < 2 ^ 39)
    (e : ∀ q : W, q.toNat % 8 = 0 → a.toNat ≤ q.toNat → q.toNat < a.toNat + 32 → s'.mem q = s.mem q) : y.SlO lo a c o := by
  have eo : ∀ i : W, i.toNat < 32 → (a + i).toNat = a.toNat + i.toNat := fun i hi => by rw [BitVec.toNat_add]; omega
  have r : ∀ i : W, i.toNat < 32 → i.toNat % 4 = 0 → ld32 C s'.mem (a + i) = ld32 C s.mem (a + i) := fun i hi h4 => by
    have e1 := eo i hi; have e2 := align8_toNat (a + i)
    exact ld32_congr (by omega) (e _ (by omega) (by omega) (by omega))
  have r0 := r 0 (by decide) (by decide); have r4 := r 4 (by decide) (by decide); have r8 := r 8 (by decide) (by decide); have r12 := r 12 (by decide) (by decide); have r24 := r 24 (by decide) (by decide)
  have e16 := eo 16 (by decide); rw [show (16 : W).toNat = 16 from rfl] at e16
  have r16 : s'.mem (a + 16) = s.mem (a + 16) := e _ (by omega) (by omega) (by omega)
  cases o with
  | motive K =>
    obtain ⟨h0, ⟨w4, h4, n4⟩, ⟨w8, h8, n8⟩, h12, ⟨d, h16, n16, hd⟩, h24, hb⟩ := h
    exact ⟨r0.trans h0, ⟨w4, r4.trans h4, hl.nm n4⟩, ⟨w8, r8.trans h8, hl.lvs n8⟩, r12.trans h12, ⟨d, r16.trans h16, hF.ts hl n16 fun a a1 _ => hH a (by omega), hd⟩, r24.trans h24, hb⟩
  | minor j K ihs =>
    obtain ⟨h0, h4, ⟨w8, h8, n8⟩, ⟨d, h16, n16, hd⟩, h24, hb⟩ := h
    exact ⟨r0.trans h0, r4.trans h4, ⟨w8, r8.trans h8, hl.nm n8⟩, ⟨d, r16.trans h16, Kx.Frd.ihR hl hF (fun a a1 => hH a (by omega)) n16, hd⟩, r24.trans h24, hb⟩

/-- The table stays. -/
theorem Kx.Le.slT {x : Kx V G g0 s} {y : Kx V G g0 s'} {k : Nat} {Z : W → Prop} (hl : x.Le k Z y) (hk : x.top ≤ k) {lo : Nat} {p : W} {sl : List ClassSlot} (h : x.SlT lo p sl) : y.SlT lo p sl := by
  obtain ⟨h1, h2, h3, h3', h4⟩ := h
  have ht := x.th
  refine ⟨h1, h2, h3, Nat.le_trans h3' hl.top, fun i hi => ?_⟩
  have e := soA_nat (p := p) (i := i) (by omega) (by omega)
  exact (h4 i hi).keep hl (H := fun _ => False) (hl.frd hk) (fun _ _ q => q) (by omega) (by omega) fun q _ q1 q2 => hl.ar q (by unfold Arn; omega) (by omega)

set_option maxHeartbeats 4000000 in
/-- **A row of 32 bytes, written.** -/
theorem row32 (m : W → W) {a : W} (h8 : a.toNat % 8 = 0) (hd : ∀ q : W, q.toNat % 8 = 0 → a.toNat ≤ q.toNat → q.toNat < a.toNat + 32 → C.dom q = true) (hh : a.toNat < 2 ^ 39) (v0 v4 v8 v12 v16 v24 v28 : W) :
    ∃ m1, ConPanqueque.Lift.st32 C m a v0 = some m1 ∧ ∃ m2, ConPanqueque.Lift.st32 C m1 (a + 4) v4 = some m2 ∧ ∃ m3, ConPanqueque.Lift.st32 C m2 (a + 8) v8 = some m3 ∧ ∃ m4, ConPanqueque.Lift.st32 C m3 (a + 12) v12 = some m4 ∧
      ∃ m5, ConPanqueque.Lift.st64 C m4 (a + 16) v16 = some m5 ∧ ∃ m6, ConPanqueque.Lift.st32 C m5 (a + 24) v24 = some m6 ∧ ∃ m7, ConPanqueque.Lift.st32 C m6 (a + 28) v28 = some m7 ∧
      (∀ q : W, q.toNat < a.toNat ∨ a.toNat + 32 ≤ q.toNat → m2 q = m q) ∧ (∀ q : W, q.toNat < a.toNat ∨ a.toNat + 32 ≤ q.toNat → m7 q = m q) ∧
      ld32 C m7 (a + 0) = some (lo32 v0) ∧ ld32 C m7 (a + 4) = some (lo32 v4) ∧ ld32 C m7 (a + 8) = some (lo32 v8) ∧ ld32 C m7 (a + 12) = some (lo32 v12) ∧ m7 (a + 16) = v16 ∧ ld32 C m7 (a + 24) = some (lo32 v24) := by
  have eo : ∀ i : W, i.toNat < 32 → (a + i).toNat = a.toNat + i.toNat := fun i hi => by rw [BitVec.toNat_add]; omega
  have ne : ∀ {p q : W}, p.toNat ≠ q.toNat → p ≠ q := fun h q => h (congrArg _ q)
  have e4 := eo 4 (by decide); have e8 := eo 8 (by decide); have e12 := eo 12 (by decide); have e16 := eo 16 (by decide); have e24 := eo 24 (by decide); have e28 := eo 28 (by decide)
  rw [show (4 : W).toNat = 4 from rfl] at e4; rw [show (8 : W).toNat = 8 from rfl] at e8; rw [show (12 : W).toNat = 12 from rfl] at e12
  rw [show (16 : W).toNat = 16 from rfl] at e16; rw [show (24 : W).toNat = 24 from rfl] at e24; rw [show (28 : W).toNat = 28 from rfl] at e28
  have a0 := align8_toNat a; have a4 := align8_toNat (a + 4); have a8 := align8_toNat (a + 8); have a12 := align8_toNat (a + 12); have a24 := align8_toNat (a + 24); have a28 := align8_toNat (a + 28)
  obtain ⟨m1, p1, r1, f1, w1⟩ := st32_frame (C := C) (m := m) (a := a) v0 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m2, p2, r2, f2, w2⟩ := st32_frame (C := C) (m := m1) (a := a + 4) v4 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m3, p3, r3, f3, w3⟩ := st32_frame (C := C) (m := m2) (a := a + 8) v8 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m4, p4, r4, f4, w4⟩ := st32_frame (C := C) (m := m3) (a := a + 12) v12 (by omega) (hd _ (by omega) (by omega) (by omega))
  have p5 := st64_dom (C := C) (m := m4) (a := a + 16) (w := v16) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m5, h5⟩ : ∃ m5, m5 = upd1 m4 (a + 16) v16 := ⟨_, rfl⟩
  rw [← h5] at p5
  have f5 : ∀ b : W, b.toNat % 4 = 0 → b.toNat < a.toNat + 16 → ld32 C m5 b = ld32 C m4 b := fun b b4 hb => by
    have := align8_toNat b
    rw [h5]; exact ld32_congr b4 (upd1_ne _ _ (ne (by omega)))
  obtain ⟨m6, p6, r6, f6, w6⟩ := st32_frame (C := C) (m := m5) (a := a + 24) v24 (by omega) (hd _ (by omega) (by omega) (by omega))
  obtain ⟨m7, p7, r7, f7, w7⟩ := st32_frame (C := C) (m := m6) (a := a + 28) v28 (by omega) (hd _ (by omega) (by omega) (by omega))
  have F2 : ∀ q : W, q.toNat < a.toNat ∨ a.toNat + 32 ≤ q.toNat → m2 q = m q := fun q hq => (w2 q (ne (by omega))).trans (w1 q (ne (by omega)))
  have G5 : ∀ b : W, b.toNat % 4 = 0 → b.toNat < a.toNat + 16 → ld32 C m7 b = ld32 C m4 b := fun b b4 hb => (f7 b b4 (ne (by omega))).trans ((f6 b b4 (ne (by omega))).trans (f5 b b4 hb))
  refine ⟨m1, p1, m2, p2, m3, p3, m4, p4, m5, p5, m6, p6, m7, p7, F2, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w7 q (ne (by omega)), w6 q (ne (by omega)), h5, upd1_ne _ _ (ne (by omega)), w4 q (ne (by omega)), w3 q (ne (by omega))]; exact F2 q hq
  · rw [show a + 0 = a from BitVec.add_zero a, G5 a (by omega) (by omega), f4 a (by omega) (ne (by omega)), f3 a (by omega) (ne (by omega)), f2 a (by omega) (ne (by omega)), r1]
  · rw [G5 _ (by omega) (by omega), f4 _ (by omega) (ne (by omega)), f3 _ (by omega) (ne (by omega)), r2]
  · rw [G5 _ (by omega) (by omega), f4 _ (by omega) (ne (by omega)), r3]
  · rw [G5 _ (by omega) (by omega), r4]
  · rw [w7 _ (ne (by omega)), w6 _ (ne (by omega)), h5]; exact upd1_self m4 _ v16
  · rw [f7 _ (by omega) (ne (by omega)), r6]

set_option maxHeartbeats 2000000 in
/-- **One more slot**, its row just written. -/
theorem Kx.slSnoc (x : Kx V G g0 s) {lo n : Nat} {p : W} {sl : List ClassSlot} (h : x.SlT lo p sl) (hn : sl.length < n) (hc : p.toNat + 32 * n ≤ lo) {m7 : W → W} (hm : ∀ q : W, q.toNat < (soA p sl.length).toNat ∨ (soA p sl.length).toNat + 32 ≤ q.toNat → m7 q = s.mem q) :
    ∃ y : Kx V G g0 (⟨m7, s.clock, s.ffi⟩ : St σ), x.Le p.toNat NoW y ∧ y.top = x.top ∧ x.Frd (fun a => p.toNat ≤ a ∧ a < lo) (⟨m7, s.clock, s.ffi⟩ : St σ) ∧ ∀ c, y.SlO lo (soA p sl.length) (motPos sl).length c → y.SlT lo p (sl ++ [c]) := by
  obtain ⟨h1, h2, h3, h3', h4⟩ := h
  have ht := x.th
  have e := soA_nat (p := p) (i := sl.length) (by omega) (by omega)
  obtain ⟨y, l1, l2, -⟩ := x.pln (s' := ⟨m7, s.clock, s.ffi⟩) (Z := fun q => p.toNat ≤ q.toNat ∧ q.toNat < lo) (k := p.toNat) (.refl _) (fun q hq => hm q (by omega)) (fun q hq => by unfold Pln Cel BvW; omega) fun q hq _ => by omega
  have L : x.Le p.toNat NoW y := { l1 with ps := fun q q1 _ => l1.ps q q1 fun e => by unfold Pst at q1; omega, se := fun _ => l1.se fun e => by have hs : (292057776656 : W).toNat = 292057776656 := rfl; omega }
  have F : x.Frd (fun a => p.toNat ≤ a ∧ a < lo) (⟨m7, s.clock, s.ffi⟩ : St σ) := fun a a4 a1 a2 a3 => by
    have := align8_toNat a
    exact ld32_congr a4 (hm _ (by omega))
  refine ⟨y, L, l2, F, fun c hc => ⟨h1, h2, by rw [List.length_append, List.length_singleton]; omega, by omega, fun i hi => ?_⟩⟩
  rw [List.length_append, List.length_singleton] at hi
  by_cases q : i < sl.length
  · have ei := soA_nat (p := p) (i := i) (by omega) (by omega)
    rw [List.getElem_append_left q, List.take_append_of_le_length (Nat.le_of_lt q)]
    exact (h4 i q).keep L F (fun a a1 a2 => by omega) (by omega) (by omega) fun r _ r1 r2 => hm r (by omega)
  · obtain rfl : i = sl.length := by omega
    rw [List.getElem_concat_length rfl, List.take_left]
    exact hc

set_option maxHeartbeats 1000000 in
/-- **`ind_class_of_var`.** -/
theorem Kx.classVar (x : Kx V G g0 s) {np : Nat} (hnp : s.mem 292057776168 = nw np) (hn : np < 2 ^ 32) {p : W} (hp : s.mem 292057776448 = p) {lo : Nat} {sl : List ClassSlot} (h : x.SlT lo p sl) {v : Nat} (hv : v < 2 ^ 32) :
    wp (Nm.l_ind_class_of_var C (nw v) (nw sl.length)) (x.Rd fun w => w = posW (classOfMotiveVar np (motPos sl) v)) X s := by
  obtain ⟨h1, h2, h3, h3', h4⟩ := h
  have ht := x.th
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have rp := (dm s.mem 292057776448 (by decide)).trans (congrArg some hp)
  dsimp only [Nm.l_ind_class_of_var, Nm.s_ind_class_of_var]
  rw [classOf_eq]
  refine wp_ev ((dm _ _ (by decide)).trans (congrArg some hnp)) (wp_ite (fun q => ?_) fun q => ?_)
  · rw [ite_eq_right (by have := (nw_ltI hv hn).1 q; omega)]
    exact wp_pure ⟨rfl, rfl, rfl⟩
  · have hle : np ≤ v := Nat.le_of_not_lt fun c => q ((nw_ltI hv hn).2 c)
    rw [ite_eq_left hle, nw_subI hle hv]
    refine wp_ite (fun q => ?_) fun q => ?_
    · have := (nw_leI (by omega) (by omega)).1 q
      unfold slCls
      rw [List.getElem?_eq_none this]
      exact wp_pure ⟨rfl, rfl, rfl⟩
    · have hlt : v - np < sl.length := Nat.lt_of_not_le fun c => q ((nw_leI (by omega) (by omega)).2 c)
      have hs := h4 _ hlt
      unfold slCls
      rw [List.getElem?_eq_getElem hlt]
      generalize sl[v - np] = o at hs
      refine wp_ev rp ?_
      cases o with
      | motive K =>
        obtain ⟨a0, -, -, a12, -⟩ := hs
        refine wp_ev a0 (wp_ite (fun _ => wp_ev rp (wp_ev a12 (wp_pure ⟨?_, rfl, rfl⟩))) fun c => absurd rfl c)
        exact nw_add1 _
      | minor j K ihs =>
        obtain ⟨a0, -⟩ := hs
        exact wp_ev a0 (wp_ite (fun c => absurd c (by decide)) fun _ => wp_pure ⟨rfl, rfl, rfl⟩)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.slSnoc
#print axioms ConPanqueque.Lift.Front.Kx.classVar
#print axioms ConPanqueque.Lift.Front.classOf_eq
#print axioms ConPanqueque.Lift.Front.slots_of
#print axioms ConPanqueque.Lift.Front.head_open
