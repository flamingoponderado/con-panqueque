import ConPanqueque.Lift.Trial.BkJl

/-!
# Trial: the minor premises, by class and constructor

**`Kx.minMarks`** (`ind_minor_marks`): afterwards the small map holds, at the tag `16 + c`, the only minor premise of a constructor in the class `c` (**`mkW`** of `minHits`).
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem filterMap_cg {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.filterMap_cons, List.filterMap_cons, h a (.head _), filterMap_cg fun b hb => h b (.tail _ hb)]

/-- What a slot is for the constructor `n` of the class `c`. -/
def hitO (c : Nat) (n : Name) (s : Nat) : Option ClassSlot → Option (Nat × List (Nat × Nat))
  | some (.minor c' C' ihs) => if c' == c && C' == n then some (s, ihs) else none
  | _ => none

theorem minHits_eq (sl : List ClassSlot) (c : Nat) (n : Name) : minHits sl c n = (List.range sl.length).filterMap fun s => hitO c n s sl[s]? := by
  unfold minHits
  refine filterMap_cg fun s _ => ?_
  unfold hitO
  rfl

theorem minHits_snoc (sl : List ClassSlot) (k : ClassSlot) (c : Nat) (n : Name) : minHits (sl ++ [k]) c n = minHits sl c n ++ (hitO c n sl.length (some k)).toList := by
  rw [minHits_eq, minHits_eq, List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  refine congr (congrArg _ (filterMap_cg fun s hs => ?_)) ?_
  · rw [List.getElem?_append_left (List.mem_range.1 hs)]
  · rw [List.filterMap_cons, List.filterMap_nil, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, show ([k][0]? : Option ClassSlot) = some k from rfl]
    cases hitO c n sl.length (some k) <;> rfl

/-- Moving the keys does not change the minor premises. -/
theorem SlRs.hits {g : Nat → Option Expr} {a b : List ClassSlot} (h : SlRs g a b) (c : Nat) (n : Name) : minHits a c n = minHits b c n := by
  have : ∀ x s : Nat, hitO c n x a[s]? = hitO c n x b[s]? := fun x => by
    induction h with
    | nil => exact fun _ => rfl
    | cons h t ih =>
      intro s
      cases s with
      | zero => cases h <;> rfl
      | succ s => exact ih s
  rw [minHits_eq, minHits_eq, h.len]
  exact filterMap_cg fun s _ => this s s

/-- The mark of the only one. -/
def mkW : List (Nat × List (Nat × Nat)) → W
  | [] => 0
  | [x] => nw (x.1 + 1)
  | _ => 4294967295

theorem mkW_snoc {l : List (Nat × List (Nat × Nat))} (hl : ∀ x ∈ l, x.1 < 2 ^ 31) (a : Nat × List (Nat × Nat)) : mkW (l ++ [a]) = if mkW l = 0 then nw (a.1 + 1) else 4294967295 := by
  match l with
  | [] => rfl
  | [x] =>
    rw [ite_eq_right]; · rfl
    intro h
    have := hl x (.head _)
    exact absurd (nw_inj (a := x.1 + 1) (b := 0) (by omega) (by decide) h) (Nat.succ_ne_zero _)
  | x :: y :: r => rw [ite_eq_right (by show ¬ (4294967295 : W) = 0; decide)]; rfl

theorem minHits_lt {sl : List ClassSlot} {c : Nat} {n : Name} : ∀ x ∈ minHits sl c n, x.1 < sl.length ∧ sl[x.1]? = some (.minor c n x.2) := fun x hx => by
  rw [minHits_eq] at hx
  obtain ⟨s, h1, h2⟩ := List.mem_filterMap.1 hx
  unfold hitO at h2
  split at h2
  · rename_i c' C' ihs e
    split at h2
    · rename_i h
      obtain rfl := Option.some.inj h2
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      exact ⟨List.mem_range.1 h1, by rw [e, h.1, h.2]⟩
    · exact nomatch h2
  · exact nomatch h2

/-- The mark names one minor premise. -/
theorem mkW_one {sl : List ClassSlot} {c : Nat} {n : Name} (h0 : mkW (minHits sl c n) ≠ 0) (h1 : mkW (minHits sl c n) ≠ 4294967295) : ∃ s ihs, minHits sl c n = [(s, ihs)] ∧ mkW (minHits sl c n) = nw (s + 1) ∧ s < sl.length ∧ sl[s]? = some (.minor c n ihs) := by
  have hl := minHits_lt (sl := sl) (c := c) (n := n)
  generalize minHits sl c n = l at *
  match l with
  | [] => exact absurd rfl h0
  | [(s, ihs)] => obtain ⟨a, b⟩ := hl _ (.head _); exact ⟨s, ihs, rfl, rfl, a, b⟩
  | _ :: _ :: _ => exact absurd rfl h1

/-- **The marks** of the slots `sl` in the map `F`; the tags below 16 are those of `F0`. -/
def MkM (F0 F : Name → Nat → W) (sl : List ClassSlot) : Prop := (∀ n t, t < 16 → F n t = F0 n t) ∧ ∀ n c, F n (16 + c) = mkW (minHits sl c n)

theorem MkM.nil {F0 : Name → Nat → W} (h : ∀ n c, F0 n (16 + c) = 0) : MkM F0 F0 [] := ⟨fun _ _ _ => rfl, h⟩

theorem MkM.mot {F0 F : Name → Nat → W} {sl : List ClassSlot} (h : MkM F0 F sl) {k : ClassKey} : MkM F0 F (sl ++ [.motive k]) := ⟨h.1, fun n c => by rw [minHits_snoc]; show _ = mkW (_ ++ []); rw [List.append_nil]; exact h.2 n c⟩

theorem MkM.min {F0 F : Name → Nat → W} {sl : List ClassSlot} (hsl : sl.length < 2 ^ 31) (h : MkM F0 F sl) {c : Nat} {K : Name} {ihs : List (Nat × Nat)} {v : W} (hv : v = if F K (16 + c) = 0 then nw (sl.length + 1) else 4294967295) : MkM F0 (imSet F K (16 + c) v) (sl ++ [.minor c K ihs]) := by
  refine ⟨fun n t ht => by unfold imSet; rw [ite_eq_right fun q => by have := q.2; omega]; exact h.1 n t ht, fun n c' => ?_⟩
  rw [minHits_snoc]
  unfold imSet hitO
  dsimp only
  by_cases e : c = c' ∧ K = n
  · obtain ⟨rfl, rfl⟩ := e
    rw [ite_eq_left ⟨rfl, rfl⟩, beq_self_eq_true, beq_self_eq_true]
    show v = mkW (_ ++ [(sl.length, ihs)])
    rw [mkW_snoc fun x hx => by have := (minHits_lt x hx).1; omega, hv, h.2]
  · have e' : (c == c' && K == n) = false := Bool.eq_false_iff.2 fun q => e (by rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at q; exact q)
    rw [e', ite_eq_right fun q => e ⟨by have := q.2; omega, q.1.symm⟩]
    show _ = mkW (_ ++ [])
    rw [List.append_nil]; exact h.2 n c'

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_minor_marks`.** -/
theorem Kx.minMarks (x : Kx V G g0 s) {F : Name → Nat → W} (him : x.Im F) (h0 : ∀ n c, F n (16 + c) = 0) {lo : Nat} {p : W} {sl : List ClassSlot} (hq : s.mem 292057776448 = p) (hT : x.SlT lo p sl) (hn : s.mem 292057776456 = nw sl.length) {N : Nat} (hB : IhB N sl) (hN : N ≤ 2 ^ 20) :
    wp (Nm.l_ind_minor_marks C) (fun _ s' => ∃ y : Kx V G g0 s', x.Le x.top ImW y ∧ ∃ F', y.Im F' ∧ MkM F F' sl) X s := by
  have e1 : ∀ i, nw i + 1 = nw (i + 1) := fun i => by rw [← nwA]; rfl
  have hx := x.th; have hb := hT.2.1; have hc := hT.2.2.1; have hd := hT.2.2.2.1
  have hsl : sl.length < 2 ^ 28 := by omega
  dsimp only [Nm.l_ind_minor_marks, Nm.s_ind_minor_marks]
  refine wp_ev ((x.dm _ _ (by decide)).trans (congrArg some hn)) (wp_retS (wp_seqS ?_))
  refine wp_count (a := 0) (b := 1) (n := sl.length) (by omega) (fun i vs s5 => i ≤ sl.length ∧ vs = [nw i, nw sl.length] ∧ ∃ (y : Kx V G g0 s5) (F' : Name → Nat → W), x.Le x.top ImW y ∧ y.Im F' ∧ MkM F F' (sl.take i))
    (fun i vs s2 ⟨h, e, _⟩ => by subst e; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, x, F, .refl _, him, .nil h0⟩
  rotate_left
  · rintro vs s5 ⟨-, rfl, y, F', y1, y2, y3⟩
    rw [List.take_length] at y3
    exact wp_pure ⟨y, y1, F', y2, y3⟩
  rintro i vs s5 hi ⟨-, rfl, y, F', y1, y2, y3⟩
  have xd := y1.trans (y.le_dec (k := y.top) (Z := ImW)) y1.top
  have nI : ∀ {q : W}, 292057776128 ≤ q.toNat ∧ q.toNat < 292058824704 → ¬ ImW q := fun h z => by have := ownIm z; omega
  have c448 : ld64 C s5.dec.mem 292057776448 = some p := (y.dec.dm _ _ (by decide)).trans (congrArg some ((xd.ps _ (by unfold Pst; decide) (nI (by decide))).trans hq))
  have rd : ∀ o : W, o.toNat < 32 → o.toNat % 4 = 0 → ld32 C s5.dec.mem (soA p i + o) = ld32 C s.mem (soA p i + o) := fun o o1 o2 => by
    have e := soA_nat (p := p) (i := i) (by omega) (by omega)
    have e' : (soA p i + o).toNat = p.toNat + 32 * i + o.toNat := by rw [BitVec.toNat_add, e]; omega
    have := hT.1
    exact xd.hwB (by omega) (by omega) (by omega) (by omega)
  have hs := hT.2.2.2.2 i hi
  have et : sl.take (i + 1) = sl.take i ++ [sl[i]] := by rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  have hlt : (sl.take i).length = i := by rw [List.length_take]; omega
  have hbi := hB
  refine wp_ev c448 ?_
  have hmem := List.getElem_mem hi
  generalize sl[i] = o at *
  cases o with
  | motive K =>
    obtain ⟨g0, -⟩ := hs
    refine wp_ev (a := 0) ((rd 0 (by decide) (by decide)).trans g0) (wp_seqS (wp_ite (fun _ => wp_pure ?_) fun c => absurd rfl c))
    show wp _ _ _ _
    refine wp_pure ⟨hi, by rw [← e1]; rfl, y.dec, F', xd, (y.le_dec (k := 0) (Z := NoW)).im y2 noImW, by rw [et]; exact y3.mot⟩
  | minor j K ihs =>
    obtain ⟨g0, g4, ⟨kw, g8, g9⟩, -⟩ := hs
    have hj := (hbi j K ihs hmem).1
    refine wp_ev (a := 1) ((rd 0 (by decide) (by decide)).trans g0) (wp_seqS (wp_ite (fun c => absurd c (by decide)) fun _ => ?_))
    refine wp_ev c448 (wp_ev ((rd 8 (by decide) (by decide)).trans g8) (wp_ev c448 (wp_ev ((rd 4 (by decide) (by decide)).trans g4) (wp_popS ?_))))
    show wp (PM.call (Nm.l_ind_tget C kw (nw 16 + nw j)) _ _) _ _ _
    rw [nwA]
    have ykw := (y1.trans (y.le_dec (k := y.top) (Z := ImW)) y1.top).nm g9
    refine y.dec.callR (y.dec.dec.tget ((y.dec.le_dec (k := 0) (Z := NoW)).im ((y.le_dec (k := 0) (Z := NoW)).im y2 noImW) noImW) ((y.dec.le_dec (k := 0) (Z := NoW)).nm ykw) (t := 16 + j) (by omega) (by omega)) fun w s6 z z1 z2 z3 hw => wp_popS (wp_seqS ?_)
    have zi := (z1 0 NoW).im ((y.le_dec (k := 0) (Z := NoW)).im y2 noImW) noImW
    have xz := xd.trans (z1 y.dec.top ImW) xd.top
    refine wp.imp (Q := fun r s7 => s6 = s7 ∧ ∃ v, r = SR.norm [w, v, nw (16 + j), kw, nw i, nw sl.length] ∧ v = if F' K (16 + j) = 0 then nw (i + 1) else 4294967295) ?_ ?_ fun _ _ _ q => q
    · refine wp_ite (fun c => wp_pure ⟨rfl, nw i + 1, by rw [← nwA]; rfl, ?_⟩) fun c => wp_pure ⟨rfl, 4294967295, by rw [← nwA]; rfl, ?_⟩
      · rw [ite_eq_left (hw.symm.trans c), ← e1]
      · rw [ite_eq_right fun q => c (hw.trans q)]
    rintro _ _ ⟨rfl, v, rfl, hv⟩
    show wp _ _ _ _
    have hv32 : v.toNat < 2 ^ 32 := by
      rw [hv]; split
      · rw [nw_toNat (by omega)]; omega
      · decide
    refine wp_call ((z.dec.tput ((z.le_dec (k := 0) (Z := NoW)).im zi noImW) ((z.le_dec (k := 0) (Z := NoW)).nm ((z1 0 NoW).nm ykw)) (t := 16 + j) (by omega) (by omega) hv32).imp (fun _ s7 ⟨u, u1, _, u3⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
    dsimp only [popQ, seqQ, List.tail]
    refine wp_pure ⟨hi, by rw [← e1]; rfl, u, _, xz.trans (z.le_dec.trans (u1 z.top) (Nat.le_refl _)) xz.top, u3, ?_⟩
    rw [et]
    exact y3.min (by omega) (by rw [hlt]; exact hv)

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.minMarks
#print axioms ConPanqueque.Lift.Front.SlRs.hits
#print axioms ConPanqueque.Lift.Front.mkW_one
