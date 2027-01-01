import ConPanqueque.Lift.Checker.McCases

/-!
# `m_list`

The argument list of an application node is made in the table of lists.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val)

variable {σ : Type}

/-- The words of the lists. -/
def TpR (q : W) : Prop := 273267294208 ≤ q.toNat ∧ q.toNat < 273804165120
/-- What `m_list` writes. -/
def LsA (q : W) : Prop := (272193552384 ≤ q.toNat ∧ q.toNat < 272730423296) ∨ TpR q ∨ q = MTNc

theorem MTNc_num : MTNc.toNat = 68719479416 := rfl

theorem LsA.num {q : W} (h : LsA q) : (272193552384 ≤ q.toNat ∧ q.toNat < 272730423296) ∨ (273267294208 ≤ q.toNat ∧ q.toNat < 273804165120) ∨ q.toNat = 68719479416 := by
  rcases h with h | h | rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr rfl)

theorem LsA.own {q : W} (h : LsA q) : MaOwn q := by have := h.num; unfold MaOwn; omega

section
variable {C : Ctx} {p : MSt} {mp : Nat} {ep sh : W} {m m' : W → W} {I : IdMap} {s : State}

/-- **The table of the lists changes**: what it says has to be shown again. -/
theorem MW.lists (h : MW C p mp ep sh m I s) (hwf : s.WF) (hm : ∀ q, ¬ LsA q → m' q = m q)
    (tl : ∃ top, ld64 C m' MTNc = some (nw top) ∧ top ≤ 2 ^ 27 ∧ top ≠ 1 ∧
      ∀ j, j < 2 ^ 27 → ∃ w, ld32 C m' (tiA j) = some w ∧ (w.toNat < 2 ∨ ∃ n, n < s.nodes.size ∧ I.N n = BitVec.ofNat 64 (2 ^ 31 + 16 * j) ∧ ListP C m' I s n w.toNat top))
    (sp : SepL C m') : MW C p mp ep sh m' I s := by
  have hhi := h.hi
  have e4 := MTNc_num
  have nl : ∀ q : W, ¬ ((272193552384 ≤ q.toNat ∧ q.toNat < 272730423296) ∨ (273267294208 ≤ q.toNat ∧ q.toNat < 273804165120) ∨ q.toNat = 68719479416) → m' q = m q := fun q x => hm q fun c => x c.num
  have r1 : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 272193552384 → m' q = m q := fun q a b => nl q (by omega)
  have r2 : ∀ q : W, 272730423296 ≤ q.toNat → q.toNat < 273267294208 → m' q = m q := fun q a b => nl q (by omega)
  have g : ∀ c, (c = MEPc ∨ c = MDc ∨ c = MSHc) → ld64 C m' c = ld64 C m c := fun c hc => by
    have e1 : MEPc.toNat = 68719479304 := rfl
    have e2 : MDc.toNat = 68719479312 := rfl
    have e3 : MSHc.toNat = 68719479408 := rfl
    unfold ld64; rw [nl c ?_]
    rcases hc with rfl | rfl | rfl <;> omega
  have vc : ∀ k, k < 2 ^ 19 → ld64 C m' (vcA k) = ld64 C m (vcA k) := fun k hk => mr64 r1 (by omega) (by omega) (by omega)
  refine ⟨⟨fun c hc => by rw [show ld8 C m' (otA c) = _ from mr8 r2 (by omega) (by omega) (by omega) (by omega)]; exact h.fix.ot c hc, fun k hk => ?_, tl, sp⟩,
    (g _ (.inl rfl)).trans h.epc, (g _ (.inr (.inr rfl))).trans h.shc, (g _ (.inr (.inl rfl))).trans h.mdc, h.ep0, h.ep1, h.ep2, h.shv,
    h.old.congr (fun k hk => mr64 r1 (by omega) (by omega) (by omega)) (fun k hk => mr64 r1 (by omega) (by omega) (by omega)) vc,
    h.lo, h.hi, h.obj.mono (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf fun i k hk => mr32 r1 (by omega) (by omega) (by omega) (by omega) (by omega),
    h.dyn.mono (MSt.Le.refl _) (fun _ _ => rfl) (fun _ _ => rfl) (.refl s) hwf (fun k hk => mr64 r1 (by omega) (by omega) (by omega)) (fun k hk => mr64 r1 (by omega) (by omega) (by omega)) vc⟩
  have e64 : ld64 C m' (mrA k 0) = ld64 C m (mrA k 0) := mr64 r2 (by omega) (by omega) (by omega)
  have e32 : ∀ d, 8 ≤ d → d < 32 → d % 4 = 0 → ld32 C m' (mrA k d) = ld32 C m (mrA k d) := fun d d1 d2 d3 => mr32 r2 (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [e64, e32 8 (by omega) (by omega) (by omega), e32 12 (by omega) (by omega) (by omega), e32 16 (by omega) (by omega) (by omega), e32 20 (by omega) (by omega) (by omega), e32 24 (by omega) (by omega) (by omega),
    e32 28 (by omega) (by omega) (by omega)]
  exact h.fix.rc k hk

/-- A list, when only words outside of it change. -/
theorem ListP.words {n i top top' : Nat} {c : W} (q : ListP C m I s n i top) (hc : ld32 C m (tpA (i + 1)) = some c) (ht : top ≤ top') (h27 : top ≤ 2 ^ 27)
    (hm : ∀ t, t < 2 ^ 27 → InL i c t → ld32 C m' (tpA t) = ld32 C m (tpA t)) : ListP C m' I s n i top' := by
  obtain ⟨h, as, ws, cw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := q
  rw [h8] at hc; obtain rfl := Option.some.inj hc
  have hm : ∀ t, i ≤ t → t < i + 2 + as.length → ld32 C m' (tpA t) = ld32 C m (tpA t) := fun t a b => hm t (by omega) ⟨a, by rw [h9]; exact b⟩
  exact ⟨h, as, ws, cw, h1, by omega, h3, h4, h5, h6, by rw [hm _ (by omega) (by omega)]; exact h7,
    by rw [hm _ (by omega) (by omega)]; exact h8, h9, h10, fun j w hj => by rw [hm _ (by omega) (by have := (List.getElem?_eq_some_iff.mp hj).1; omega)]; exact h11 j w hj, h12, h13, h14⟩

/-- The list that a node has. -/
theorem MFix.list (q : MFix C m I s) {top : Nat} (h1 : ld64 C m MTNc = some (nw top)) (ht : top ≤ 2 ^ 27) {j : Nat} {w : W} (hj : j < 2 ^ 27) (h : ld32 C m (tiA j) = some w) (h2 : 2 ≤ w.toNat) :
    ∃ n c, n < s.nodes.size ∧ I.N n = BitVec.ofNat 64 (2 ^ 31 + 16 * j) ∧ ListP C m I s n w.toNat top ∧ ld32 C m (tpA (w.toNat + 1)) = some c ∧ w.toNat + 2 + c.toNat % 2 ^ 30 ≤ top := by
  obtain ⟨top', t1, t2, -, t3⟩ := q.tl
  rw [h1] at t1
  obtain rfl : top = top' := nw_inj (by omega) (by omega) (Option.some.inj t1)
  obtain ⟨w', a1, a2⟩ := t3 j hj
  rw [h] at a1; obtain rfl := Option.some.inj a1
  obtain ⟨n, b1, b2, b3⟩ := a2.resolve_left (by omega)
  obtain ⟨_, as, _, cw, -, h2, -, -, -, -, -, h8, h9, -⟩ := id b3
  exact ⟨n, cw, b1, b2, b3, h8, by rw [h9]; exact h2⟩

/-- **No list has a word from `i` on, up to `i + k`.** -/
def Hole (C : Ctx) (m : W → W) (i k : Nat) : Prop := ∀ (j : Nat) (w c : W), j < 2 ^ 27 → ld32 C m (tiA j) = some w → 2 ≤ w.toNat → ld32 C m (tpA (w.toNat + 1)) = some c → w.toNat + 2 + c.toNat % 2 ^ 30 ≤ i ∨ i + k ≤ w.toNat

theorem Hole.of_top (q : MFix C m I s) {top i : Nat} (h1 : ld64 C m MTNc = some (nw top)) (ht : top ≤ 2 ^ 27) (hi : top ≤ i) (k : Nat) : Hole C m i k := fun j w c hj h h2 hc => by
  obtain ⟨n, c', -, -, -, b1, b2⟩ := q.list h1 ht hj h h2
  rw [hc] at b1; obtain rfl := Option.some.inj b1
  exact .inl (by omega)

/-- **Words in a hole are written, and the end of the table moves up.** -/
theorem MW.hole (h : MW C p mp ep sh m I s) (hwf : s.WF) {top top' i k : Nat} (h1 : ld64 C m MTNc = some (nw top)) (h27 : top ≤ 2 ^ 27) (hh : Hole C m i k) (hm : ∀ q, ¬ (TpR q ∨ q = MTNc) → m' q = m q)
    (ht : ∀ t, t < 2 ^ 27 → ¬ (i ≤ t ∧ t < i + k) → ld32 C m' (tpA t) = ld32 C m (tpA t)) (h1' : ld64 C m' MTNc = some (nw top')) (hle : top ≤ top') (h27' : top' ≤ 2 ^ 27) (hn1 : top' ≠ 1) : MW C p mp ep sh m' I s := by
  have ti : ∀ j, j < 2 ^ 27 → ld32 C m' (tiA j) = ld32 C m (tiA j) := fun j hj => mr32 (lo := 272193552384) (hi := 272730423296) (fun q a b => hm q fun c => by
    rcases c with c | rfl
    · unfold TpR at c; omega
    · have := MTNc_num; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hl : ∀ (j : Nat) (w c : W), j < 2 ^ 27 → ld32 C m (tiA j) = some w → 2 ≤ w.toNat → ld32 C m (tpA (w.toNat + 1)) = some c → ∀ t, t < 2 ^ 27 → InL w.toNat c t → ld32 C m' (tpA t) = ld32 C m (tpA t) :=
    fun j w c hj a1 a2 a3 t ht' hin => ht t ht' (by have := hh j w c hj a1 a2 a3; unfold InL at hin; omega)
  refine h.lists hwf (fun q hq => hm q fun c => hq (.inr c)) ⟨top', h1', h27', hn1, fun j hj => ?_⟩ fun j j' w w' c b1 b2 b3 b4 b5 b6 b7 b8 => ?_
  · obtain ⟨top0, t1, t2, -, t3⟩ := h.fix.tl
    obtain ⟨w, a1, a2⟩ := t3 j hj
    refine ⟨w, by rw [ti j hj]; exact a1, ?_⟩
    rcases Nat.lt_or_ge w.toNat 2 with c | c
    · exact .inl c
    obtain ⟨n, cw, b1, b2, b3, b4, -⟩ := h.fix.list h1 h27 hj a1 c
    exact .inr ⟨n, b1, b2, b3.words b4 hle h27 (hl j w cw hj a1 c b4)⟩
  · rw [ti j b1] at b3; rw [ti j' b2] at b4
    obtain ⟨n, cw, -, -, -, a4, a5⟩ := h.fix.list h1 h27 b2 b4 b6
    rw [hl j' w' cw b2 b4 b6 a4 _ (by omega) ⟨by omega, by omega⟩] at b7
    exact h.fix.sp j j' w w' c b1 b2 b3 b4 b5 b6 b7 b8

/-- **A list gets the mark**: its application is closed. -/
theorem MW.flag (h : MW C p mp ep sh m I s) (hwf : s.WF) {top j n : Nat} {w c : W} (h1 : ld64 C m MTNc = some (nw top)) (h27 : top ≤ 2 ^ 27) (hj : j < 2 ^ 27) (hw : ld32 C m (tiA j) = some w) (h2 : 2 ≤ w.toNat)
    (hc : ld32 C m (tpA (w.toNat + 1)) = some c) (hN : I.N n = BitVec.ofNat 64 (2 ^ 31 + 16 * j)) (hinj : ∀ a, a < s.nodes.size → I.N a = I.N n → a = n) (hcl : ClosedN s n) (hm : ∀ q, ¬ TpR q → m' q = m q)
    (ht : ∀ t, t < 2 ^ 27 → t ≠ w.toNat + 1 → ld32 C m' (tpA t) = ld32 C m (tpA t)) (hc' : ld32 C m' (tpA (w.toNat + 1)) = some (c ||| 1073741824)) (h32 : c.toNat < 2 ^ 32) : MW C p mp ep sh m' I s := by
  have ti : ∀ j, j < 2 ^ 27 → ld32 C m' (tiA j) = ld32 C m (tiA j) := fun j hj => mr32 (lo := 272193552384) (hi := 272730423296) (fun q a b => hm q fun c => by unfold TpR at c; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e30 : (c ||| 1073741824).toNat % 2 ^ 30 = c.toNat % 2 ^ 30 ∧ (2 ^ 31 ≤ (c ||| 1073741824).toNat → 2 ^ 31 ≤ c.toNat) := by
    have e : (c ||| 1073741824).toNat = c.toNat ||| 2 ^ 30 := by rw [BitVec.toNat_or]; rfl
    refine ⟨by rw [e, Nat.or_mod_two_pow, Nat.mod_self, Nat.or_zero], fun q => ?_⟩
    rcases Nat.lt_or_ge c.toNat (2 ^ 31) with x | x
    · have := Nat.or_lt_two_pow (n := 31) x (show 2 ^ 30 < 2 ^ 31 by decide); omega
    · exact x
  obtain ⟨top0, t1, t2, t0, t3⟩ := h.fix.tl
  obtain rfl : top = top0 := nw_inj (by omega) (by omega) (Option.some.inj (h1.symm.trans t1))
  have hw27 := h.fix.lt hj hw h2
  refine h.lists hwf (fun q hq => hm q fun c => hq (.inr (.inl c))) ⟨top, by unfold ld64; rw [hm _ (fun c => by unfold TpR at c; have := MTNc_num; omega)]; exact t1, t2, t0, fun j' hj' => ?_⟩ fun j1 j2 w1 w2 c2 b1 b2 b3 b4 b5 b6 b7 b8 => ?_
  · obtain ⟨w', a1, a2⟩ := t3 j' hj'
    refine ⟨w', by rw [ti j' hj']; exact a1, ?_⟩
    rcases Nat.lt_or_ge w'.toNat 2 with x | x
    · exact .inl x
    obtain ⟨n', cw, b1, b2, b3, b4, -⟩ := h.fix.list h1 h27 hj' a1 x
    refine .inr ⟨n', b1, b2, ?_⟩
    by_cases ej : j = j'
    · subst ej
      rw [hw] at a1; obtain rfl := Option.some.inj a1
      obtain rfl := hinj n' b1 (b2.trans hN.symm)
      obtain ⟨hd, as, ws, cw', l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, -⟩ := b3
      rw [hc] at l8; obtain rfl := Option.some.inj l8
      exact ⟨hd, as, ws, _, l1, l2, l3, l4, l5, l6, by rw [ht _ (by omega) (by omega)]; exact l7, hc', e30.1.trans l9, l10,
        fun k w hk => by rw [ht _ (by have := (List.getElem?_eq_some_iff.mp hk).1; omega) (by omega)]; exact l11 k w hk, l12, fun q => l13 (e30.2 q), fun _ => hcl⟩
    · exact b3.words b4 (Nat.le_refl _) h27 fun t t1 t2 => ht t t1 fun e => ej (h.fix.sp j j' w w' cw hj hj' hw a1 h2 x b4 (by rw [← e]; exact t2))
  · rw [ti j1 b1] at b3; rw [ti j2 b2] at b4
    have := h.fix.lt b2 b4 b6
    by_cases e : w2.toNat + 1 = w.toNat + 1
    · rw [e, hc'] at b7; obtain rfl := Option.some.inj b7
      refine h.fix.sp j1 j2 w1 w2 c b1 b2 b3 b4 b5 b6 (by rw [e]; exact hc) ?_
      unfold InL at b8 ⊢; rw [e30.1] at b8; exact b8
    · rw [ht _ this e] at b7
      exact h.fix.sp j1 j2 w1 w2 c2 b1 b2 b3 b4 b5 b6 b7 b8

/-- **A list is published.** -/
theorem MW.publish (h : MW C p mp ep sh m I s) (hwf : s.WF) {top top' j n i k : Nat} {c : W} (h1 : ld64 C m MTNc = some (nw top)) (h27 : top ≤ 2 ^ 27) (hj : j < 2 ^ 27) (hn : n < s.nodes.size) (hN : I.N n = BitVec.ofNat 64 (2 ^ 31 + 16 * j))
    (hm : ∀ q, ¬ LsA q → m' q = m q) (hp : ∀ t, t < 2 ^ 27 → ld32 C m' (tpA t) = ld32 C m (tpA t)) (hi : ∀ t, t < 2 ^ 27 → t ≠ j → ld32 C m' (tiA t) = ld32 C m (tiA t)) (hj' : ld32 C m' (tiA j) = some (nw i))
    (h1' : ld64 C m' MTNc = some (nw top')) (hle : top ≤ top') (h27' : top' ≤ 2 ^ 27) (hh : Hole C m i (2 + k)) (hc : ld32 C m (tpA (i + 1)) = some c) (hck : c.toNat % 2 ^ 30 = k) (hL : ListP C m I s n i top') : MW C p mp ep sh m' I s := by
  have hLw : ∀ {n i top0 c}, ListP C m I s n i top0 → ld32 C m (tpA (i + 1)) = some c → top0 ≤ 2 ^ 27 → top0 ≤ top' → ListP C m' I s n i top' := fun q hc h0 h1 => q.words hc h1 h0 fun t a _ => hp t a
  obtain ⟨_, as, _, _, i2, i3, -⟩ := id hL
  have ei : (nw i).toNat = i := nw_toNat (by omega)
  refine h.lists hwf hm ⟨top', h1', h27', by omega, fun j' hj2 => ?_⟩ fun j1 j2 w1 w2 c2 b1 b2 b3 b4 b5 b6 b7 b8 => ?_
  · by_cases e : j' = j
    · subst e; exact ⟨_, hj', .inr ⟨n, hn, hN, by rw [ei]; exact hLw hL hc h27' (Nat.le_refl _)⟩⟩
    · rw [hi j' hj2 e]
      obtain ⟨_, -, -, -, t3⟩ := h.fix.tl
      obtain ⟨w', a1, -⟩ := t3 j' hj2
      refine ⟨w', a1, ?_⟩
      rcases Nat.lt_or_ge w'.toNat 2 with x | x
      · exact .inl x
      obtain ⟨n', cw, b1, b2, b3, b4, -⟩ := h.fix.list h1 h27 hj2 a1 x
      exact .inr ⟨n', b1, b2, hLw b3 b4 h27 hle⟩
  · by_cases e1 : j1 = j <;> by_cases e2 : j2 = j
    · rw [e1, e2]
    · subst e1
      rw [hj'] at b3; obtain rfl := Option.some.inj b3
      rw [hi j2 b2 e2] at b4
      rw [hp _ (h.fix.lt b2 b4 b6)] at b7
      have := hh j2 w2 c2 b2 b4 b6 b7
      rw [ei] at b8; unfold InL at b8; omega
    · subst e2
      rw [hj'] at b4; obtain rfl := Option.some.inj b4
      rw [hi j1 b1 e1] at b3
      rw [ei, hp _ (by omega), hc] at b7; obtain rfl := Option.some.inj b7
      obtain ⟨n', cw, -, -, -, a4, a5⟩ := h.fix.list h1 h27 b1 b3 b5
      have := hh j1 w1 cw b1 b3 b5 a4
      rw [ei] at b8; unfold InL at b8; omega
    · rw [hi j1 b1 e1] at b3; rw [hi j2 b2 e2] at b4
      rw [hp _ (h.fix.lt b2 b4 b6)] at b7
      exact h.fix.sp j1 j2 w1 w2 c2 b1 b2 b3 b4 b5 b6 b7 b8

/-- A word of the lists is written. -/
theorem tp_st (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) (m : W → W) {t : Nat} (ht : t < 2 ^ 27) {w : W} (hw : w.toNat < 2 ^ 32) :
    ∃ m', st32 C m (tpA t) w = some m' ∧ ld32 C m' (tpA t) = some w ∧ (∀ t', t' < 2 ^ 27 → t' ≠ t → ld32 C m' (tpA t') = ld32 C m (tpA t')) ∧ ∀ q, ¬ TpR q → m' q = m q := by
  have e := tpA_nat ht
  have h8 := Memo.align8_toNat (tpA t)
  obtain ⟨m', a1, a2, a3, a4⟩ := st32_frame (C := C) (m := m) (a := tpA t) w (by omega) (hdom _ (by omega) (by omega) (by omega))
  rw [lo32_small hw] at a2
  exact ⟨m', a1, a2, fun t' h1 h2 => a3 _ (by rw [tpA_nat h1]; omega) (ne_of_toNat (by rw [tpA_nat h1, e]; omega)), fun q hq => a4 q fun c => hq (by unfold TpR; rw [c]; omega)⟩

/-- The words of older lists stay, up to marks. -/
def LsF (C : Ctx) (m m' : W → W) (top : Nat) : Prop := ∀ t, t < 2 ^ 27 → t < top → ld32 C m' (tpA t) = ld32 C m (tpA t) ∨ ∃ (j : Nat) (w c c' : W), j < 2 ^ 27 ∧ ld32 C m (tiA j) = some w ∧ 2 ≤ w.toNat ∧ w.toNat + 1 = t ∧
  ld32 C m (tpA t) = some c ∧ ld32 C m' (tpA t) = some c' ∧ c'.toNat % 2 ^ 30 = c.toNat % 2 ^ 30
/-- The lists that are new are behind the older ones. -/
def LsN (C : Ctx) (m m' : W → W) (top : Nat) : Prop := ∀ (j : Nat) (w : W), j < 2 ^ 27 → ld32 C m' (tiA j) = some w → 2 ≤ w.toNat → ld32 C m (tiA j) = some w ∨ top ≤ w.toNat

/-- What `m_list` gives for the node `n`. -/
def LstR (C : Ctx) (I : IdMap) (fs : State) (m : W → W) (top n : Nat) (w : W) (m' : W → W) : Prop := w = 0 ∨ (LsF C m m' top ∧ LsN C m m' top ∧ top ≤ w.toNat ∧ 2 ≤ w.toNat ∧
  ∃ top' j, ld64 C m' MTNc = some (nw top') ∧ top' ≤ 2 ^ 27 ∧ ListP C m' I fs n w.toNat top' ∧ j < 2 ^ 27 ∧ I.N n = BitVec.ofNat 64 (2 ^ 31 + 16 * j) ∧ ld32 C m' (tiA j) = some w)

/-- Only the lists were written, and the machine's memory is still in order. -/
def LsS (C : Ctx) (p : MSt) (mp : Nat) (ep sh : W) (I : IdMap) (fs : State) (s0 s : St σ) : Prop := s.ffi = s0.ffi ∧ (∀ q, ¬ LsA q → s.mem q = s0.mem q) ∧ MW C p mp ep sh s.mem I fs
end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s0 s : St σ} {I : IdMap} {fs : State} {σm : MSt} {mp : Nat} {ep sh : W}

theorem LsS.step {Sx : Nat → NM.L2.Steps} {v0 : Nat} (H : McE C X hctx hD hX slot S Lp Rl T nn) (h0 : MPre (lvlSvc hctx hD hX slot S) T nn ty b s0 I fs) (hle : ty.pool.ms.at_.Le σm) (hmp : ld64 C s0.mem MPc = some (nw mp))
    (q : LsS C σm mp ep sh I fs s0 s) : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s0.mem s0.ffi I fs (ty.mpin ⟨σm, true⟩) b s I fs :=
  h0.own H.env H.ma (by rw [q.1]; exact .refl _) (fun a ha => q.2.1 a fun c => ha c.own) q.2.2 (by unfold ld64 at hmp ⊢; rw [q.2.1 _ fun c => by have := c.num; have := MPc_nat; omega]; exact hmp) hle

theorem LsS.pre (Sx : Nat → NM.L2.Steps) (H : McE C X hctx hD hX slot S Lp Rl T nn) (h0 : MPre (lvlSvc hctx hD hX slot S) T nn ty b s0 I fs) (hle : ty.pool.ms.at_.Le σm) (hmp : ld64 C s0.mem MPc = some (nw mp))
    (q : LsS C σm mp ep sh I fs s0 s) : EPre (lvlSvc hctx hD hX slot S) T nn (ty.mpin ⟨σm, true⟩) b s I fs := (q.step (Sx := Sx) (v0 := 0) H h0 hle hmp).pre.pre

theorem Fd_mlist {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 108, 105, 115, 116]) [a] = Nm.l_m_list C a := by unfold Fd; rw [Nm.F_m_list h]; rfl

/-- Tag of a node, all kinds that the machine asks for. -/
theorem node_tag (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) :
    ∃ t r, ld8 C s.mem (I.N a + 12) = some t ∧ RowIs fs.nodes a r ∧ NRow C s.mem I nn (I.N a) r ∧ (∀ m ∈ r.kids, m < a) ∧ absN fs.atoms fs.nodes a = absNRow fs.atoms (absN fs.atoms fs.nodes) r ∧
      (t = 4 ↔ ∃ f x hd, r = .app f x hd) ∧ (t = 1 ↔ ∃ i, r = .bvar i) ∧ (t = 3 → ∃ c ls, r = .const c ls) ∧ (t = 8 → ∃ x, r = .lit 2 x) := by
  obtain ⟨t, r, h1, h2, h3, h4, h5, h6, h7, -⟩ := node_kind h ha (m := s.mem) fun _ _ => rfl
  obtain ⟨t', g1, -, g2, g3⟩ := h3.tags
  rw [h1] at g1; obtain rfl := Option.some.inj g1
  exact ⟨t, r, h1, h2, h3, h4, h5, h6, h7, g3, g2⟩

/-- The arguments that were scanned, with their words from `i + 2` on. -/
structure Scan (C : Ctx) (I : IdMap) (fs : State) (m : W → W) (i n hd : Nat) (as : List Nat) (ws : List W) : Prop where
  sp : Spn fs.nodes n hd as
  hh : hd < fs.nodes.size
  al : ∀ a ∈ as, a < fs.nodes.size
  le : as.length ≤ 3072
  len : ws.length = as.length
  rd : ∀ (j : Nat) w, ws[j]? = some w → ld32 C m (tpA (i + 2 + j)) = some w
  arg : ∀ (j : Nat) w a, ws[j]? = some w → as[j]? = some a → ArgM I fs w a

theorem Scan.take {m : W → W} {i n hd hh k : Nat} {as : List Nat} {ws : List W} (q : Scan C I fs m i n hd as ws) (hk : k ≤ as.length) (hS : Spn fs.nodes n hh (as.take k)) (hh' : hh < fs.nodes.size) : Scan C I fs m i n hh (as.take k) (ws.take k) where
  sp := hS
  hh := hh'
  al a ha := q.al a (List.mem_of_mem_take ha)
  le := by rw [List.length_take]; have := q.le; omega
  len := by rw [List.length_take, List.length_take, q.len]
  rd j w hj := by rw [List.getElem?_take] at hj; split at hj <;> first | exact q.rd j w hj | exact nomatch hj
  arg j w a hj ha := by
    rw [List.getElem?_take] at hj ha
    split at hj
    · rename_i c; rw [ite_eq_left c] at ha; exact q.arg j w a hj ha
    · exact nomatch hj

theorem Scan.mono {m m' : W → W} {i n hd : Nat} {as : List Nat} {ws : List W} (q : Scan C I fs m i n hd as ws) (hm : ∀ t, i + 2 ≤ t → t < i + 2 + as.length → ld32 C m' (tpA t) = ld32 C m (tpA t)) : Scan C I fs m' i n hd as ws :=
  { q with rd := fun j w hj => by rw [hm _ (by omega) (by have := (List.getElem?_eq_some_iff.mp hj).1; have := q.len; omega)]; exact q.rd j w hj }

theorem Scan.snoc {m m' : W → W} {i n hd f x hh : Nat} {as : List Nat} {ws : List W} {w : W} (q : Scan C I fs m i n hd as ws) (hr : RowIs fs.nodes hd (.app f x hh)) (hf : f < fs.nodes.size) (hx : x < fs.nodes.size) (hl : as.length < 3072)
    (ha : ArgM I fs w x) (hw : ld32 C m' (tpA (i + 2 + as.length)) = some w) (hm : ∀ t, i + 2 ≤ t → t < i + 2 + as.length → ld32 C m' (tpA t) = ld32 C m (tpA t)) : Scan C I fs m' i n f (as ++ [x]) (ws ++ [w]) where
  sp := q.sp.snoc hr
  hh := hf
  al a ha' := by
    rcases List.mem_append.mp ha' with c | c
    · exact q.al a c
    · rw [List.mem_singleton.mp c]; exact hx
  le := by rw [List.length_append, List.length_singleton]; omega
  len := by rw [List.length_append, List.length_append, q.len]; rfl
  rd j v hj := by
    rcases Nat.lt_or_ge j ws.length with c | c
    · rw [List.getElem?_append_left c] at hj; have := q.len; rw [hm _ (by omega) (by omega)]; exact q.rd j v hj
    · have := (List.getElem?_eq_some_iff.mp hj).1; rw [List.length_append, List.length_singleton] at this
      obtain rfl : j = ws.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj; obtain rfl := Option.some.inj hj
      rw [q.len]; exact hw
  arg j v a hj hj' := by
    rcases Nat.lt_or_ge j ws.length with c | c
    · rw [List.getElem?_append_left c] at hj; rw [List.getElem?_append_left (by rw [← q.len]; exact c)] at hj'; exact q.arg j v a hj hj'
    · have := (List.getElem?_eq_some_iff.mp hj).1; rw [List.length_append, List.length_singleton] at this
      obtain rfl : j = ws.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj; obtain rfl := Option.some.inj hj
      rw [List.getElem?_append_right (by rw [q.len]; exact Nat.le_refl _), q.len, Nat.sub_self] at hj'; obtain rfl := Option.some.inj hj'
      exact ha

/-- The largest closed application that is applied in `n`, if one was seen. -/
def MPfx (I : IdMap) (fs : State) (i n : Nat) (as : List Nat) (h0 d0 : W) : Prop := h0 = 0 ∨ ∃ hh k0, h0 = I.N hh ∧ hh < fs.nodes.size ∧ ClosedN fs hh ∧ k0 ≤ as.length ∧ d0 = tpA (i + 2 + k0) ∧ Spn fs.nodes n hh (as.take k0)

theorem MPfx.app {i n : Nat} {as : List Nat} {h0 d0 : W} (q : MPfx I fs i n as h0 d0) (x : Nat) : MPfx I fs i n (as ++ [x]) h0 d0 := by
  rcases q with q | ⟨hh, k0, q1, q2, q3, q4, q5, q6⟩
  · exact .inl q
  · exact .inr ⟨hh, k0, q1, q2, q3, by rw [List.length_append]; omega, q5, by rw [List.take_append_of_le_length q4]; exact q6⟩

/-- A word of the table of nodes is written. -/
theorem ti_st (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) (m : W → W) {t : Nat} (ht : t < 2 ^ 27) {w : W} (hw : w.toNat < 2 ^ 32) :
    ∃ m', st32 C m (tiA t) w = some m' ∧ ld32 C m' (tiA t) = some w ∧ (∀ t', t' < 2 ^ 27 → t' ≠ t → ld32 C m' (tiA t') = ld32 C m (tiA t')) ∧ ∀ q : W, ¬ (272193552384 ≤ q.toNat ∧ q.toNat < 272730423296) → m' q = m q := by
  have e := tiA_nat ht
  have h8 := Memo.align8_toNat (tiA t)
  obtain ⟨m', a1, a2, a3, a4⟩ := st32_frame (C := C) (m := m) (a := tiA t) w (by omega) (hdom _ (by omega) (by omega) (by omega))
  rw [lo32_small hw] at a2
  exact ⟨m', a1, a2, fun t' h1 h2 => a3 _ (by rw [tiA_nat h1]; omega) (ne_of_toNat (by rw [tiA_nat h1, e]; omega)), fun q hq => a4 q fun c => hq (by rw [c]; omega)⟩

/-- The state of the table while the list at word `i` with `k` arguments is made. -/
structure LsB (C : Ctx) (p : MSt) (mp : Nat) (ep sh : W) (I : IdMap) (fs : State) (s0 : St σ) (m0 : W → W) (top i k top2 : Nat) (s : St σ) : Prop where
  st : LsS C p mp ep sh I fs s0 s
  fr : LsF C m0 s.mem top
  ne : LsN C m0 s.mem top
  ho : Hole C s.mem i (2 + k)
  tn : ld64 C s.mem MTNc = some (nw top2)

theorem LsB.put {m0 : W → W} {top i k top2 t : Nat} {s' : St σ} (q : LsB C σm mp ep sh I fs s0 m0 top i k top2 s) (hwf : fs.WF) (hti : top ≤ i) (h27 : top2 ≤ 2 ^ 27) (h1 : i ≤ t) (h2 : t < i + (2 + k)) (hf : s'.ffi = s.ffi)
    (hm : ∀ t', t' < 2 ^ 27 → t' ≠ t → ld32 C s'.mem (tpA t') = ld32 C s.mem (tpA t')) (hu : ∀ q, ¬ TpR q → s'.mem q = s.mem q) : LsB C σm mp ep sh I fs s0 m0 top i k top2 s' := by
  have hF := q.st.2.2.fix
  have ti : ∀ j, j < 2 ^ 27 → ld32 C s'.mem (tiA j) = ld32 C s.mem (tiA j) := fun j hj => mr32 (lo := 272193552384) (hi := 272730423296) (fun q a b => hu q fun c => by unfold TpR at c; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have tn : ld64 C s'.mem MTNc = some (nw top2) := by
    have := q.tn; unfold ld64 at this ⊢; rw [hu _ fun c => by unfold TpR at c; have := MTNc_num; omega]; exact this
  obtain ⟨top0, t1, t2, t0, -⟩ := hF.tl
  obtain rfl : top2 = top0 := nw_inj (by omega) (by omega) (Option.some.inj (q.tn.symm.trans t1))
  refine ⟨⟨hf.trans q.st.1, fun a ha => (hu a fun c => ha (.inr (.inl c))).trans (q.st.2.1 a ha), q.st.2.2.hole hwf q.tn h27 q.ho (fun a ha => hu a fun c => ha (.inl c)) (fun t' g1 g2 => hm t' g1 (by omega)) tn (Nat.le_refl _) h27 t0⟩,
    fun t' g1 g2 => by rw [hm t' g1 (by omega)]; exact q.fr t' g1 g2, fun j w hj hw h2 => q.ne j w hj (by rw [← ti j hj]; exact hw) h2, fun j w c hj hw g2 hc => ?_, tn⟩
  rw [ti j hj] at hw
  obtain ⟨n, c0, -, -, -, b1, b2⟩ := hF.list q.tn h27 hj hw g2
  have := q.ho j w c0 hj hw g2 b1
  rw [hm _ (by omega) (by omega), b1] at hc; obtain rfl := Option.some.inj hc
  exact this

theorem or30_mod (c : W) : (c ||| 1073741824).toNat % 2 ^ 30 = c.toNat % 2 ^ 30 := by
  have e : (c ||| 1073741824).toNat = c.toNat ||| 2 ^ 30 := by rw [BitVec.toNat_or]; rfl
  rw [e, Nat.or_mod_two_pow, Nat.mod_self, Nat.or_zero]

theorem tpA_ne {t t' : Nat} (h : t < 2 ^ 27) (h' : t' < 2 ^ 27) : tpA t = tpA t' ↔ t = t' :=
  ⟨fun e => by have := congrArg BitVec.toNat e; rw [tpA_nat h, tpA_nat h'] at this; omega, fun e => by rw [e]⟩
theorem tpA_add {t d : Nat} (h : t + d < 2 ^ 27) : tpA t + BitVec.ofNat 64 (4 * d) = tpA (t + d) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, tpA_nat h, tpA_nat (by omega), BitVec.toNat_ofNat]; omega
theorem tpA_sub {t d : Nat} (h : t + d < 2 ^ 27) : (tpA (t + d) - tpA t) >>> (2 : Nat) = nw d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, tpA_nat h, tpA_nat (by omega), nw_toNat (by omega), Nat.shiftRight_eq_div_pow]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`m_list`.** -/
theorem list_wp (Sx : Nat → NM.L2.Steps) (H : McE C X hctx hD hX slot S Lp Rl T nn) (h0 : MPre (lvlSvc hctx hD hX slot S) T nn ty b s0 I fs) (hle : ty.pool.ms.at_.Le σm) (hmp : ld64 C s0.mem MPc = some (nw mp)) :
    ∀ (N : Nat) (s : St σ) (n top : Nat), s.clock ≤ N → LsS C σm mp ep sh I fs s0 s → n < fs.nodes.size → ld64 C s.mem MTNc = some (nw top) → top ≤ 2 ^ 27 →
      wp (Nm.l_m_list C (I.N n)) (fun w s' => LsS C σm mp ep sh I fs s0 s' ∧ LstR C I fs s.mem top n w s'.mem) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih => ?_
  intro s n top hN hs hn ht h27
  have hwf : fs.WF := h0.pre.wf
  have pre := fun (s1 : St σ) (q : LsS C σm mp ep sh I fs s0 s1) => q.pre Sx H h0 hle hmp
  have no : ∀ s1, LsS C σm mp ep sh I fs s0 s1 → (fun w s' => LsS C σm mp ep sh I fs s0 s' ∧ LstR C I fs s.mem top n w s'.mem) (0 : W) s1 := fun s1 q => ⟨q, .inl rfl⟩
  have nz : ∀ a, a < fs.nodes.size → I.N a ≠ 0 ∧ (I.N a).toNat < 2 ^ 32 := fun a ha => by
    have hp := pre s hs
    refine ⟨fun c => ?_, hp.N32 (by rw [← hp.nsz.1]; exact ha)⟩
    obtain ⟨j, hj0, hj, -⟩ := H.node hp ha
    rw [hj] at c; have := congrArg BitVec.toNat c; rw [BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl] at this; omega
  unfold Nm.l_m_list
  show wp (Nm.s_m_list C _).1 _ _ _
  dsimp only [Nm.s_m_list]
  refine wp_ev (by exact ht) (wp_retS (wp_seqI (fun ys s1 => s1 = s ∧ ∃ i, ys = [nw i, I.N n] ∧ top ≤ i ∧ 2 ≤ i ∧ i ≤ 2 ^ 27) ?_ ?_))
  · refine wp_ite (fun _ => wp_pure ⟨rfl, 2, rfl, ?_, Nat.le_refl _, by decide⟩) fun q => wp_pure ⟨rfl, top, rfl, Nat.le_refl _, ?_, h27⟩
    · rename_i q; have := congrArg BitVec.toNat q; rw [nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at this; omega
    · obtain ⟨top0, t1, t2, t0, -⟩ := hs.2.2.fix.tl
      obtain rfl : top = top0 := nw_inj (by omega) (by omega) (Option.some.inj (ht.symm.trans t1))
      have : top ≠ 0 := fun c => q (by rw [c]; rfl)
      omega
  rintro ys s1 ⟨rfl, i, rfl, hti, hi2, hi27⟩
  refine wp_ite (fun _ => wp_pure (no _ hs)) fun q => ?_
  have hi : i + 4096 ≤ 2 ^ 27 := by
    have q : ¬ (134217728 : W).toNat < (nw i + 4096).toNat := q
    rw [BitVec.toNat_add, nw_toNat (by omega), show (134217728 : W).toNat = 134217728 from rfl, show (4096 : W).toNat = 4096 from rfl] at q; omega
  clear q
  have ei : (nw i : W).toNat = i := nw_toNat (by omega)
  have epp : (273267294208 : W) + nw i <<< (2 : Nat) = tpA i := by
    have := tpA_word (w := nw i) (k := 0) (by omega); rw [ei] at this; exact (BitVec.add_zero _).symm.trans this
  have hole0 := fun k => Hole.of_top hs.2.2.fix ht h27 hti k
  have tn : ∀ (m : W → W), (∀ q, ¬ TpR q → m q = s1.mem q) → ld64 C m MTNc = some (nw top) := fun m hm => by
    unfold ld64 at ht ⊢; rw [hm _ fun c => by unfold TpR at c; have := MTNc_num; omega]; exact ht
  obtain ⟨top0, t1, t2, t0, -⟩ := hs.2.2.fix.tl
  obtain rfl : top = top0 := nw_inj (by omega) (by omega) (Option.some.inj (ht.symm.trans t1))
  clear t1
  refine wp_popS (wp_seqI (fun ys s2 => s2.clock ≤ s1.clock ∧ LsS C σm mp ep sh I fs s0 s2 ∧ (∀ q, ¬ TpR q → s2.mem q = s1.mem q) ∧ (∀ t, t < i → ld32 C s2.mem (tpA t) = ld32 C s1.mem (tpA t)) ∧
    ∃ hd as ws h1 d1, ys = [d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ Scan C I fs s2.mem i n hd as ws ∧ MPfx I fs i n as h1 d1) ?_ ?_)
  · refine wp_while (fun ys s2 => s2.clock ≤ s1.clock ∧ LsS C σm mp ep sh I fs s0 s2 ∧ (∀ q, ¬ TpR q → s2.mem q = s1.mem q) ∧ (∀ t, t < i → ld32 C s2.mem (tpA t) = ld32 C s1.mem (tpA t)) ∧
      ∃ hd as ws h1 d1, ys = [d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ Scan C I fs s2.mem i n hd as ws ∧ MPfx I fs i n as h1 d1) ?_
      ⟨Nat.le_refl _, hs, fun _ _ => rfl, fun _ _ => rfl, n, [], [], 0, 0, ?_, ⟨.nil _, hn, (fun _ q => nomatch q), Nat.zero_le _, rfl, (fun j w q => nomatch q), (fun j w a q => nomatch q)⟩, .inl rfl⟩
    rotate_left
    · show [0, 0, 0, I.N n, (273267294208 : W) + nw i <<< (2 : Nat) + 8 + 12288, (273267294208 : W) + nw i <<< (2 : Nat) + 8, (273267294208 : W) + nw i <<< (2 : Nat), nw i, I.N n] = _
      rw [epp, show tpA i + 8 = tpA (i + 2) from tpA_add (d := 2) (by omega), show tpA (i + 2) + 12288 = tpA (i + 2 + 3072) from tpA_add (d := 3072) (by omega)]; rfl
    rintro ys s2 ⟨hck, hs2, hu2, hl2, hd, as, ws, h1, d1, rfl, hSc, hPf⟩
    refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => ?_⟩
    have hP := pre s2.dec hs2
    obtain ⟨t, r, a1, a2, a3, a4, -, t4, -⟩ := node_tag hP hSc.hh
    refine wp_ev (by exact a1) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ⟨by exact Nat.le_trans (Nat.sub_le _ _) hck, hs2, hu2, hl2, hd, as, ws, h1, d1, rfl, hSc, hPf⟩) fun q4 => wp_pure ?_)))
    obtain ⟨f, x, hh, rfl⟩ := t4.mp (Classical.byContradiction q4)
    obtain ⟨-, w1, w2, -⟩ := a3
    have hf : f < fs.nodes.size := Nat.lt_trans (a4 f (by simp [NRec.kids])) hSc.hh
    have hx : x < fs.nodes.size := Nat.lt_trans (a4 x (by simp [NRec.kids])) hSc.hh
    refine wp_seqS (wp_ite (fun _ => wp_pure ⟨by exact Nat.le_trans (Nat.sub_le _ _) hck, hs2, hu2, hl2, hd, as, ws, h1, d1, rfl, hSc, hPf⟩) fun q5 => wp_pure ?_)
    have hle3 := hSc.le
    have q5 : as.length < 3072 := Nat.lt_of_le_of_ne hle3 fun e => q5 (by show tpA (i + 2 + as.length) = _; rw [e]; rfl)
    refine wp_seqI (fun ys s3 => s3 = s2.dec ∧ ∃ h1 d1, ys = [I.N hd, d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ MPfx I fs i n as h1 d1) ?_ ?_
    · have same : wp (PM.pure (SR.norm [I.N hd, d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n])) (midQ (fun ys s3 => s3 = s2.dec ∧ ∃ h1 d1, ys = [I.N hd, d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ MPfx I fs i n as h1 d1)
        (popQ List.tail (loopQ (fun ys s2 => s2.clock ≤ s1.clock ∧ LsS C σm mp ep sh I fs s0 s2 ∧ (∀ q, ¬ TpR q → s2.mem q = s1.mem q) ∧ (∀ t, t < i → ld32 C s2.mem (tpA t) = ld32 C s1.mem (tpA t)) ∧
          ∃ hd as ws h1 d1, ys = [d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ Scan C I fs s2.mem i n hd as ws ∧ MPfx I fs i n as h1 d1)
          (midQ (fun ys s2 => s2.clock ≤ s1.clock ∧ LsS C σm mp ep sh I fs s0 s2 ∧ (∀ q, ¬ TpR q → s2.mem q = s1.mem q) ∧ (∀ t, t < i → ld32 C s2.mem (tpA t) = ld32 C s1.mem (tpA t)) ∧
          ∃ hd as ws h1 d1, ys = [d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ Scan C I fs s2.mem i n hd as ws ∧ MPfx I fs i n as h1 d1)
          (popQ (fun vs => vs.tail.tail.tail.tail.tail.tail.tail) (retQ fun w s' => LsS C σm mp ep sh I fs s0 s' ∧ LstR C I fs s1.mem top n w s'.mem)))))) X s2.dec := wp_pure ⟨rfl, h1, d1, rfl, hPf⟩
      obtain ⟨w, fl, m1, m2, m3, m4⟩ := hP.maskRd hSc.hh
      refine wp_ite (fun _ => wp_ite (fun _ => wp_ev (by exact m1) (wp_ite (fun q6 => wp_ev (by exact m2) (wp_ite (fun q7 => ?_) fun _ => same)) fun _ => same)) fun _ => same) fun _ => same
      exact wp_pure ⟨rfl, I.N hd, tpA (i + 2 + as.length), rfl, .inr ⟨hd, as.length, rfl, hSc.hh, ⟨m4.mp q7, m3 q6⟩, Nat.le_refl _, rfl, by rw [List.take_length]; exact hSc.sp⟩⟩
    rintro ys s3 ⟨rfl, h1, d1, rfl, hPf⟩
    refine wp_ev (by exact w2) ?_
    obtain ⟨t, r, b1, b2, b3, b4, b5, -, t1, t3, t8⟩ := node_tag hP hx
    refine wp_ev (by exact b1) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure ⟨by exact Nat.le_trans (Nat.sub_le _ _) hck, hs2, hu2, hl2, hd, as, ws, h1, d1, rfl, hSc, hPf⟩) fun _ => wp_pure ?_)))
    refine wp_seqS (wp_ite (fun _ => wp_pure ⟨by exact Nat.le_trans (Nat.sub_le _ _) hck, hs2, hu2, hl2, hd, as, ws, h1, d1, rfl, hSc, hPf⟩) fun q33 => wp_pure ?_)
    have q33 : (I.N x).toNat < 3 * 2 ^ 30 := Nat.lt_of_not_le q33
    obtain ⟨jx, jx1, jx2, -⟩ := H.node hP hx
    have enx : (I.N x).toNat = 2 ^ 31 + 16 * jx := by rw [jx2, BitVec.toNat_ofNat]; omega
    refine wp_seqI (fun ys s3 => s3 = s2.dec ∧ ∃ w, ys = [w, t, I.N x, I.N x, I.N hd, d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ w.toNat < 2 ^ 32 ∧ ArgM I fs w x) ?_ ?_
    · refine wp_ite (fun q6 => ?_) fun q6 => ?_
      · obtain ⟨k, rfl⟩ := t1.mp q6
        obtain ⟨-, c2, c3⟩ := b3
        refine wp_ev (a := nw k) (by exact c2) (wp_ite (fun _ => wp_pure ⟨by exact Nat.le_trans (Nat.sub_le _ _) hck, hs2, hu2, hl2, hd, as, ws, h1, d1, rfl, hSc, hPf⟩) fun q7 => wp_pure ⟨rfl, nw k, rfl, by rw [nw_toNat c3]; exact c3, ?_⟩)
        have q7 : ¬ (1073741824 : W).toNat ≤ (nw k).toNat := q7
        rw [nw_toNat c3, show (1073741824 : W).toNat = 1073741824 from rfl] at q7
        obtain ⟨e, e1, e2⟩ := b2
        exact ⟨e, e1, .inl ⟨k, e2, by omega, rfl⟩⟩
      have nb : ∀ k, r ≠ .bvar k := fun k c => q6 (t1.mpr ⟨k, c⟩)
      obtain ⟨e, e1, e2⟩ := id b2
      have nb : ∀ k, e.row ≠ .bvar k := fun k => by rw [e2]; exact nb k
      obtain ⟨w, fl, m1, m2, m3, m4⟩ := hP.maskRd hx
      refine wp_ev (a := w) (by exact m1) (wp_seqI (fun ys s3 => s3 = s2.dec ∧ ∃ w, ys = [w, t, I.N x, I.N x, I.N hd, d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ w.toNat < 2 ^ 32 ∧ ArgM I fs w x) ?_ ?_)
      · have plain : s2.dec = s2.dec ∧ ∃ w, [I.N x, t, I.N x, I.N x, I.N hd, d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] =
            [w, t, I.N x, I.N x, I.N hd, d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ w.toNat < 2 ^ 32 ∧ ArgM I fs w x :=
          ⟨rfl, I.N x, rfl, by omega, e, e1, .inr (.inr (.inl ⟨nb, q33, rfl⟩))⟩
        refine wp_ite (fun q7 => wp_ev (by exact m2) (wp_ite (fun q8 => wp_pure ⟨rfl, _, rfl, ?_⟩) fun _ => wp_pure plain)) fun _ => wp_pure plain
        have ew : (1073741824 : W) ||| I.N x >>> (4 : Nat) &&& 134217727 = BitVec.ofNat 64 (2 ^ 30 + (I.N x).toNat / 16 % 2 ^ 27) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (134217727 : W).toNat = 2 ^ 27 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (1073741824 : W).toNat = 2 ^ 30 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega), BitVec.toNat_ofNat]; omega
        show (((1073741824 : W) ||| I.N x >>> (4 : Nat) &&& 134217727).toNat < 2 ^ 32) ∧ ArgM I fs ((1073741824 : W) ||| I.N x >>> (4 : Nat) &&& 134217727) x
        rw [ew]
        exact ⟨by rw [BitVec.toNat_ofNat]; omega, e, e1, .inr (.inl ⟨nb, ⟨m4.mp q8, m3 q7⟩, rfl⟩)⟩
      · rintro ys s3 ⟨rfl, w, rfl, hw, hA⟩
        have plain := (⟨rfl, w, rfl, hw, hA⟩ : s2.dec = s2.dec ∧ ∃ w', [w, t, I.N x, I.N x, I.N hd, d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] =
            [w', t, I.N x, I.N x, I.N hd, d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ w'.toNat < 2 ^ 32 ∧ ArgM I fs w' x)
        refine wp_ite (fun q7 => ?_) fun _ => wp_pure plain
        obtain ⟨c, ls, rfl⟩ := t3 q7
        obtain ⟨-, c1, c2, c3, c4⟩ := b3
        refine wp_ev (by exact c2) (wp_ite (fun q8 => ?_) fun _ => wp_pure plain)
        obtain rfl : ls = 0 := nw_inj (by omega) (by decide) q8
        refine wp_ev (by exact c1) (wp_pure ⟨rfl, _, rfl, ?_⟩)
        have ew : (3221225472 : W) ||| nw c = BitVec.ofNat 64 (3 * 2 ^ 30 + c) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, nw_toNat (by omega), show (3221225472 : W).toNat = 2 ^ 30 * 3 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega), BitVec.toNat_ofNat]; omega
        show ((3221225472 : W) ||| nw c).toNat < 2 ^ 32 ∧ ArgM I fs ((3221225472 : W) ||| nw c) x
        rw [ew]
        exact ⟨by rw [BitVec.toNat_ofNat]; omega, e, e1, .inr (.inr (.inr ⟨c, e2, by omega, rfl⟩))⟩
    rintro ys s3 ⟨rfl, w, rfl, hw, hA⟩
    obtain ⟨m', g1, g2, g3, g4⟩ := tp_st H.dom s2.dec.mem (t := i + 2 + as.length) (by omega) hw
    have hu3 : ∀ q, ¬ TpR q → m' q = s1.mem q := fun q hq => (g4 q hq).trans (hu2 q hq)
    have hl3 : ∀ t, t < i → ld32 C m' (tpA t) = ld32 C s1.mem (tpA t) := fun t ht => (g3 t (by omega) (by omega)).trans (hl2 t ht)
    have hs3 : LsS C σm mp ep sh I fs s0 ⟨m', s2.dec.clock, s2.dec.ffi⟩ := ⟨hs2.1, fun q hq => (g4 q fun c => hq (.inr (.inl c))).trans (hs2.2.1 q hq),
      hs2.2.2.hole hwf (tn _ hu2) h27 (Hole.of_top hs2.2.2.fix (tn _ hu2) h27 hti (2 ^ 27)) (fun q hq => g4 q fun c => hq (.inl c)) (fun t t1 t2 => g3 t t1 (by omega)) (tn _ hu3) (Nat.le_refl _) h27 t0⟩
    refine wp_upd (m := m') (by exact g1) ?_
    obtain ⟨-, r', -, a5, a6, -⟩ := node_tag (pre _ hs3) hSc.hh
    obtain rfl := a5.det a2
    obtain ⟨-, w1', -⟩ := a6
    refine wp_ev (a := I.N f) (by exact w1') (wp_pure ⟨by exact Nat.le_trans (Nat.sub_le _ _) hck, hs3, hu3, hl3, f, as ++ [x], ws ++ [w], h1, d1, ?_, hSc.snoc a2 hf hx q5 hA g2 fun t t1 t2 => g3 t (by omega) (by omega), hPf.app x⟩)
    show [d1, h1, 0, I.N f, tpA (i + 2 + 3072), tpA (i + 2 + as.length) + 4, tpA i, nw i, I.N n] = _
    rw [show tpA (i + 2 + as.length) + 4 = tpA (i + 2 + (as ++ [x]).length) by rw [List.length_append, List.length_singleton, ← Nat.add_assoc]; exact tpA_add (d := 1) (by omega)]
  rintro ys s2 ⟨hck, hs2, hu2, hl2, hd, as, ws, h1, d1, rfl, hSc, hPf⟩
  -- the first part of an application of an abbreviation has a list of its own
  refine wp_seqI (fun ys s3 => LsS C σm mp ep sh I fs s0 s3 ∧ LsF C s1.mem s3.mem top ∧ LsN C s1.mem s3.mem top ∧ ∃ d1 h1 e1 hd as ws, ys = [d1, h1, e1, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧
    Scan C I fs s3.mem i n hd as ws ∧ Hole C s3.mem i (2 + as.length) ∧ ∃ top2, ld64 C s3.mem MTNc = some (nw top2) ∧ top ≤ top2 ∧ top2 ≤ 2 ^ 27 ∧ (e1 = 0 ∧ top2 ≤ i ∨ e1 = nw top2 ∧ i + 2 + as.length ≤ top2)) ?_ ?_
  · have ti2 : ∀ (m : W → W), (∀ q, ¬ TpR q → m q = s1.mem q) → ∀ j, j < 2 ^ 27 → ld32 C m (tiA j) = ld32 C s1.mem (tiA j) := fun m hm j hj =>
      mr32 (lo := 272193552384) (hi := 272730423296) (fun q a b => hm q fun c => by unfold TpR at c; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hF2 : LsF C s1.mem s2.mem top := fun t _ h => .inl (hl2 t (by omega))
    have hN2 : LsN C s1.mem s2.mem top := fun j w hj hw _ => .inl (by rw [← ti2 _ hu2 j hj]; exact hw)
    have htn2 := tn _ hu2
    have hH2 := fun k => Hole.of_top hs2.2.2.fix htn2 h27 hti k
    have plain := (⟨hs2, hF2, hN2, d1, h1, 0, hd, as, ws, rfl, hSc, hH2 _, top, htn2, Nat.le_refl _, h27, .inl ⟨rfl, hti⟩⟩ : LsS C σm mp ep sh I fs s0 s2 ∧ LsF C s1.mem s2.mem top ∧ LsN C s1.mem s2.mem top ∧ ∃ d1' h1' e1 hd' as' ws',
      [d1, h1, 0, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] = [d1', h1', e1, I.N hd', tpA (i + 2 + 3072), tpA (i + 2 + as'.length), tpA i, nw i, I.N n] ∧
      Scan C I fs s2.mem i n hd' as' ws' ∧ Hole C s2.mem i (2 + as'.length) ∧ ∃ top2, ld64 C s2.mem MTNc = some (nw top2) ∧ top ≤ top2 ∧ top2 ≤ 2 ^ 27 ∧ (e1 = 0 ∧ top2 ≤ i ∨ e1 = nw top2 ∧ i + 2 + as'.length ≤ top2))
    refine wp_ite (fun _ => wp_pure plain) fun q1 => ?_
    obtain ⟨hh, k0, rfl, p2, p3, p4, rfl, p6⟩ := hPf.resolve_left q1
    have hP := pre s2 hs2
    obtain ⟨t, r, c1, c2, c3, -, -, -, -, t3, -⟩ := node_tag hP hSc.hh
    refine wp_ev (by exact c1) (wp_ite (fun q3 => ?_) fun _ => wp_pure plain)
    obtain ⟨c, ls, rfl⟩ := t3 q3
    obtain ⟨-, d2, d3, d4, d5⟩ := c3
    have hc : c < 2 ^ 27 := by assumption
    obtain ⟨wn, n1, qn⟩ := H.ct _ _ _ _ _ hP.tab c hc
    refine wp_ev (by exact d2) (wp_ev (by exact n1) (wp_ev (by exact qn.kind.1) (wp_ite (fun _ => ?_) fun _ => wp_pure plain)))
    obtain ⟨fl, fl1, -⟩ := qn.flags
    refine wp_ev (by exact n1) (wp_ev (by exact fl1) (wp_ite (fun _ => ?_) fun _ => wp_pure plain))
    have ec : (272730423296 : W) + (nw c &&& 4095) = otA (c % 4096) := by
      apply BitVec.eq_of_toNat_eq
      rw [otA_nat (Nat.mod_lt _ (by decide)), BitVec.toNat_add, BitVec.toNat_and, nw_toNat (by omega), show (4095 : W).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (272730423296 : W).toNat = 272730423296 from rfl]; omega
    obtain ⟨o, o1, -⟩ := hs2.2.2.fix.ot (c % 4096) (Nat.mod_lt _ (by decide))
    refine wp_ev (by rw [← ec] at o1; exact o1) (wp_ite (fun _ => ?_) fun _ => wp_pure plain)
    obtain ⟨jh, jh1, jh2, -⟩ := H.node hP p2
    have enh : (I.N hh).toNat = 2 ^ 31 + 16 * jh := by rw [jh2, BitVec.toNat_ofNat]; omega
    have eti : (272193552384 : W) + (I.N hh >>> (2 : Nat) &&& 536870908) = tiA jh := tiA_node jh1 jh2
    obtain ⟨top0, -, -, -, t3'⟩ := hs2.2.2.fix.tl
    obtain ⟨w6, w61, -⟩ := t3' jh jh1
    refine wp_ev (a := w6) (by rw [← eti] at w61; exact w61) (wp_popS (wp_seqI (fun ys s3 => ∃ w x y e1 top2, ys = [w, x, y, tpA (i + 2 + k0), I.N hh, e1, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ LsS C σm mp ep sh I fs s0 s3 ∧ LsF C s1.mem s3.mem top ∧
      LsN C s1.mem s3.mem top ∧ Scan C I fs s3.mem i n hh (as.take k0) (ws.take k0) ∧ Hole C s3.mem i (2 + k0) ∧ ld64 C s3.mem MTNc = some (nw top2) ∧ top ≤ top2 ∧ top2 ≤ 2 ^ 27 ∧ (e1 = 0 ∧ top2 ≤ i ∨ e1 = nw top2 ∧ i + 2 + k0 ≤ top2) ∧
      ld32 C s3.mem (tiA jh) = some w ∧ 2 ≤ w.toNat ∧ (w.toNat + 1 < i ∨ i + 2 + k0 ≤ w.toNat)) ?_ ?_))
    · have hSt := hSc.take p4 p6 p2
      have hle3 := hSc.le
      refine wp_ite (fun q6 => ?_) fun q6 => ?_
      · -- it gets one now, behind the words of this one
        have ea : nw i + (tpA (i + 2 + k0) - tpA i) >>> (2 : Nat) = nw (i + 2 + k0) := by
          rw [Nat.add_assoc, tpA_sub (by omega), show nw i + nw (2 + k0) = nw (i + (2 + k0)) from (BitVec.ofNat_add _ _).symm]
        have dT : C.dom MTNc = true := H.dom _ (by decide) (by decide) (by decide)
        have eTN := MTNc_num
        refine wp_st64 (by exact dT) ?_
        have hua : ∀ q : W, q ≠ MTNc → upd1 s2.mem MTNc (nw (i + 2 + k0)) q = s2.mem q := fun q hq => upd1_ne _ _ hq
        show wp _ _ X (⟨upd1 s2.mem MTNc (nw i + (tpA (i + 2 + k0) - tpA i) >>> (2 : Nat)), s2.clock, s2.ffi⟩ : St σ)
        rw [ea]
        generalize hma : upd1 s2.mem MTNc (nw (i + 2 + k0)) = ma at hua
        have hta : ld64 C ma MTNc = some (nw (i + 2 + k0)) := by unfold ld64; rw [ite_eq_left dT, ← hma, upd1_self]
        have pa : ∀ t, t < 2 ^ 27 → ld32 C ma (tpA t) = ld32 C s2.mem (tpA t) := fun t ht => mr32 (lo := 273267294208) (hi := 273804165120) (fun q a b => hua q (ne_of_toNat (by omega))) (by omega) (by omega) (by omega) (by omega) (by omega)
        have ia : ∀ t, t < 2 ^ 27 → ld32 C ma (tiA t) = ld32 C s2.mem (tiA t) := fun t ht => mr32 (lo := 272193552384) (hi := 272730423296) (fun q a b => hua q (ne_of_toNat (by omega))) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hsa : LsS C σm mp ep sh I fs s0 ⟨ma, s2.clock, s2.ffi⟩ := ⟨hs2.1, fun q hq => (hua q fun c => hq (.inr (.inr c))).trans (hs2.2.1 q hq),
          hs2.2.2.hole hwf htn2 h27 (hH2 0) (fun q hq => hua q fun c => hq (.inr c)) (fun t t1 _ => pa t t1) hta (by omega) (by omega) (by omega)⟩
        refine wp_seqS (wp_callC (Nat.le_trans hck hN) (fun hc => by
          rw [Fd_mlist hctx]
          exact ih _ hc (⟨ma, s2.clock, s2.ffi⟩ : St σ).dec hh (i + 2 + k0) (Nat.le_refl _) hsa p2 hta (by omega)) ?_)
        rintro w s3 - ⟨g1, g2⟩
        refine wp_pure (wp_ite (fun _ => wp_pure (no _ g1)) fun q7 => ?_)
        obtain ⟨g3, g4, g5, g6, top2, j', g7, g8, g9, g10, g11, g12⟩ := g2.resolve_left q7
        obtain rfl : j' = jh := by have := congrArg BitVec.toNat (g11.symm.trans jh2); rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
        obtain ⟨_, _, _, _, -, g13, -⟩ := g9
        -- the words of the list in the making are in no list
        have old : ∀ t, t < i + 2 + k0 → (ld32 C s3.mem (tpA t) = ld32 C s2.mem (tpA t)) ∨ (t < top ∧ ∃ (j : Nat) (w c c' : W), j < 2 ^ 27 ∧ ld32 C s1.mem (tiA j) = some w ∧ 2 ≤ w.toNat ∧ w.toNat + 1 = t ∧
            ld32 C s2.mem (tpA t) = some c ∧ ld32 C s3.mem (tpA t) = some c' ∧ c'.toNat % 2 ^ 30 = c.toNat % 2 ^ 30) := fun t h => by
          rcases g3 t (by omega) h with x | ⟨j, w, c, c', x1, x2, x3, x4, x5, x6, x7⟩
          · exact .inl (x.trans (pa t (by omega)))
          · have x2 : ld32 C ma (tiA j) = some w := x2
            have x5 : ld32 C ma (tpA t) = some c := x5
            rw [ia j x1] at x2; rw [pa t (by omega)] at x5
            obtain ⟨_, _, -, -, -, -, y⟩ := hs2.2.2.fix.list htn2 h27 x1 x2 x3
            exact .inr ⟨by omega, j, w, c, c', x1, by rw [← ti2 _ hu2 j x1]; exact x2, x3, x4, x5, x6, x7⟩
        have new : ∀ (j : Nat) (w : W), j < 2 ^ 27 → ld32 C s3.mem (tiA j) = some w → 2 ≤ w.toNat → ld32 C s2.mem (tiA j) = some w ∨ i + 2 + k0 ≤ w.toNat := fun j w h1 h2 h3 =>
          (g4 j w h1 h2 h3).imp_left fun x => by rw [← ia j h1]; exact x
        refine wp_ev (by exact g7) (wp_pure ⟨w, _, _, nw top2, top2, rfl, g1, fun t t1 t2 => ?_, fun j w' h1 h2 h3 => ?_, hSt.mono fun t t1 t2 => ?_, fun j w' c h1 h2 h3 h4 => ?_, g7, by omega, g8, .inr ⟨rfl, by omega⟩, g12, g6, .inr g5⟩)
        · rcases old t (by omega) with x | ⟨-, j, w, c, c', x1, x2, x3, x4, x5, x6, x7⟩
          · exact .inl (x.trans (hl2 t (by omega)))
          · exact .inr ⟨j, w, c, c', x1, x2, x3, x4, by rw [← hl2 t (by omega)]; exact x5, x6, x7⟩
        · rcases new j w' h1 h2 h3 with x | x
          · exact .inl (by rw [← ti2 _ hu2 j h1]; exact x)
          · exact .inr (by omega)
        · rw [List.length_take, Nat.min_eq_left p4] at t2
          exact (old t t2).resolve_right fun x => by omega
        · rcases new j w' h1 h2 h3 with x | x
          · obtain ⟨_, c0, -, -, -, y1, y2⟩ := hs2.2.2.fix.list htn2 h27 h1 x h3
            rcases old (w'.toNat + 1) (by omega) with z | ⟨-, _, _, c1, c2, -, -, -, -, z1, z2, z3⟩
            · rw [z, y1] at h4; obtain rfl := Option.some.inj h4; exact .inl (by omega)
            · rw [y1] at z1; rw [h4] at z2; obtain rfl := Option.some.inj z1; obtain rfl := Option.some.inj z2; exact .inl (by omega)
          · exact .inr (by omega)
      · have q6 : ¬ w6.toNat < (2 : W).toNat := q6
        rw [show (2 : W).toNat = 2 from rfl] at q6
        obtain ⟨_, _, -, -, -, -, y⟩ := hs2.2.2.fix.list htn2 h27 jh1 w61 (by omega)
        exact wp_pure ⟨w6, _, _, 0, top, rfl, hs2, hF2, hN2, hSt, hH2 _, htn2, Nat.le_refl _, h27, .inl ⟨rfl, hti⟩, w61, by omega, .inl (by omega)⟩
    -- the mark
    rintro ys s3 ⟨w, x, y, e1, top2, rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
    have hFx := g1.2.2.fix
    obtain ⟨n', cw, y1, y2, y3, y4, y5⟩ := hFx.list g6 g8 jh1 g10 g11
    have hP3 := pre s3 g1
    have ew : (273267294208 : W) + w <<< (2 : Nat) + 4 = tpA (w.toNat + 1) := tpA_word (k := 1) (by omega)
    have cw32 : cw.toNat < 2 ^ 32 := ld32_lt (by rw [tpA_nat (by omega)]; omega) y4
    have cw32' : (cw ||| 1073741824).toNat < 2 ^ 32 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow cw32 (by decide)
    obtain ⟨m', f1, f2, f3, f4⟩ := tp_st H.dom s3.mem (t := w.toNat + 1) (by omega) cw32'
    refine wp_ev (a := cw) (by rw [← ew] at y4; exact y4) (wp_upd (m := m') (by rw [← ew] at f1; exact f1) (wp_pure ?_))
    have hs4 : LsS C σm mp ep sh I fs s0 ⟨m', s3.clock, s3.ffi⟩ := ⟨g1.1, fun q hq => (f4 q fun c => hq (.inr (.inl c))).trans (g1.2.1 q hq),
      g1.2.2.flag hwf g6 g8 jh1 g10 g11 y4 jh2 (fun a ha e => hP3.N_inj (by rw [← hP3.nsz.1]; exact ha) (by rw [← hP3.nsz.1]; exact p2) e) p3 f4 f3 f2 cw32⟩
    have ti4 : ∀ j, j < 2 ^ 27 → ld32 C m' (tiA j) = ld32 C s3.mem (tiA j) := fun j hj =>
      mr32 (lo := 272193552384) (hi := 272730423296) (fun q a b => f4 q fun c => by unfold TpR at c; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨hs4, fun t t1 t2 => ?_, fun j w' h1 h2 h3 => g3 j w' h1 (by rw [← ti4 j h1]; exact h2) h3, tpA (i + 2 + k0), I.N hh, e1, hh, as.take k0, ws.take k0, ?_, g4.mono fun t t1 t2 => ?_, fun j w' c' h1 h2 h3 h4 => ?_, top2, ?_, g7, g8, ?_⟩
    · by_cases e : t = w.toNat + 1
      · rcases g2 t t1 t2 with x | ⟨j, w', c1, c2, x1, x2, x3, x4, x5, x6, x7⟩
        · rcases g3 jh w jh1 g10 g11 with z | z
          · exact .inr ⟨jh, w, cw, _, jh1, z, g11, e.symm, by rw [← x, e]; exact y4, by rw [e]; exact f2, or30_mod cw⟩
          · omega
        · refine .inr ⟨j, w', c1, _, x1, x2, x3, x4, x5, by rw [e]; exact f2, (or30_mod cw).trans ?_⟩
          rw [e, y4] at x6; obtain rfl := Option.some.inj x6; exact x7
      · show ld32 C m' _ = _ ∨ ∃ j w c c', _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ld32 C m' _ = _ ∧ _
        rw [f3 t t1 e]; exact g2 t t1 t2
    · rw [List.length_take, Nat.min_eq_left p4]; rfl
    · rw [List.length_take, Nat.min_eq_left p4] at t2; exact f3 t (by have := hSc.le; omega) (by omega)
    · have h2 : ld32 C m' (tiA j) = some w' := h2
      have h4 : ld32 C m' (tpA (w'.toNat + 1)) = some c' := h4
      rw [List.length_take, Nat.min_eq_left p4]
      rw [ti4 j h1] at h2
      have := hFx.lt h1 h2 h3
      by_cases e : w'.toNat + 1 = w.toNat + 1
      · rw [e, f2] at h4; obtain rfl := Option.some.inj h4
        rw [or30_mod]; exact g5 j w' cw h1 h2 h3 (by rw [e]; exact y4)
      · rw [f3 _ this e] at h4; exact g5 j w' c' h1 h2 h3 h4
    · show ld64 C m' MTNc = _
      unfold ld64 at g6 ⊢; rw [f4 _ fun c => by unfold TpR at c; have := MTNc_num; omega]; exact g6
    · rw [List.length_take, Nat.min_eq_left p4]; exact g9
  rintro ys s3 ⟨hs3, hF3, hN3, d1, h1, e1, hd, as, ws, rfl, hSc, hH3, top2, ht2, hle2, h272, he1⟩
  clear hPf hs2 hu2 hl2
  obtain ⟨z1, z2⟩ := nz hd hSc.hh
  have hlen := hSc.le
  have hB : LsB C σm mp ep sh I fs s0 s1.mem top i as.length top2 s3 := ⟨hs3, hF3, hN3, hH3, ht2⟩
  clear hs3 hF3 hN3 hH3 ht2
  obtain ⟨m1, a1, a2, a3, a4⟩ := tp_st H.dom s3.mem (t := i) (by omega) z2
  have hB1 := hB.put (s' := ⟨m1, s3.clock, s3.ffi⟩) hwf hti h272 (Nat.le_refl _) (by omega) rfl a3 a4
  have ek : (tpA (i + 2 + as.length) - (tpA i + 8)) >>> (2 : Nat) = nw as.length := by
    rw [show tpA i + 8 = tpA (i + 2) from tpA_add (d := 2) (by omega)]; exact tpA_sub (by omega)
  have ekn : (nw as.length : W).toNat = as.length := nw_toNat (by omega)
  obtain ⟨m2, b1, b2, b3, b4⟩ := tp_st H.dom m1 (t := i + 1) (w := nw as.length) (by omega) (by omega)
  have hB2 := hB1.put (s' := ⟨m2, s3.clock, s3.ffi⟩) hwf hti h272 (t := i + 1) (by omega) (by omega) rfl b3 b4
  have hS2 : Scan C I fs m2 i n hd as ws := hSc.mono fun t t1 t2 => (b3 t (by omega) (by omega)).trans (a3 t (by omega) (by omega))
  have hd2 : ld32 C m2 (tpA i) = some (I.N hd) := (b3 i (by omega) (by omega)).trans a2
  refine wp_upd (m := m1) (by exact a1) (wp_upd (m := m2) (by
    show st32 C m1 (tpA i + 4) ((tpA (i + 2 + as.length) - (tpA i + 8)) >>> (2 : Nat)) = _
    rw [ek, show tpA i + 4 = tpA (i + 1) from tpA_add (d := 1) (by omega)]; exact b1) ?_)
  have hP := pre _ hB2.st
  obtain ⟨t, r, e1', c2, c3, -, -, -, -, t3, -⟩ := node_tag hP hSc.hh
  have hrg : hd < fs.nodes.size := hSc.hh
  refine wp_ev (a := t) (by exact e1') (wp_popS (wp_seqI (fun ys s4 => LsB C σm mp ep sh I fs s0 s1.mem top i as.length top2 s4 ∧ ys = [nw as.length, d1, h1, e1, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧
    Scan C I fs s4.mem i n hd as ws ∧ ld32 C s4.mem (tpA i) = some (I.N hd) ∧ ∃ cw : W, ld32 C s4.mem (tpA (i + 1)) = some cw ∧ cw.toNat % 2 ^ 30 = as.length ∧ cw.toNat / 2 ^ 30 % 2 = 0 ∧ (2 ^ 31 ≤ cw.toNat → CaseP fs hd as)) ?_ ?_))
  · have plain : ∀ s4 : St σ, s4 = ⟨m2, s3.clock, s3.ffi⟩ → LsB C σm mp ep sh I fs s0 s1.mem top i as.length top2 s4 ∧ [(tpA (i + 2 + as.length) - (tpA i + 8)) >>> (2 : Nat), d1, h1, e1, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] =
        [nw as.length, d1, h1, e1, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧
        Scan C I fs s4.mem i n hd as ws ∧ ld32 C s4.mem (tpA i) = some (I.N hd) ∧ ∃ cw : W, ld32 C s4.mem (tpA (i + 1)) = some cw ∧ cw.toNat % 2 ^ 30 = as.length ∧ cw.toNat / 2 ^ 30 % 2 = 0 ∧ (2 ^ 31 ≤ cw.toNat → CaseP fs hd as) := fun s4 e => by
      subst e; exact ⟨hB2, by rw [ek], hS2, hd2, _, b2, by rw [ekn]; omega, by rw [ekn]; omega, fun c => by omega⟩
    refine wp_ite (fun q3 => ?_) fun _ => wp_pure (plain _ rfl)
    obtain ⟨c, ls, rfl⟩ := t3 q3
    obtain ⟨-, d2, d3, d4, d5⟩ := c3
    have hc : c < 2 ^ 27 := by assumption
    obtain ⟨wn, n1, qn⟩ := H.ct _ _ _ _ _ hP.tab c hc
    refine wp_ev (by exact d2) (wp_ev (by exact n1) (wp_ev (by exact qn.kind.1) (wp_ite (fun q6 => ?_) fun _ => wp_pure (plain _ rfl))))
    have q6 : (fs.ct c).kind = 6 := nw_inj (by have := qn.kind.2; omega) (by decide) q6
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := qn.recu q6
    refine wp_ev (by exact n1) (wp_ev (by exact r4) (wp_ite (fun q7 => ?_) fun _ => wp_pure (plain _ rfl)))
    have q7 : (fs.ct c).mi < as.length := by
      have q7 : (nw (fs.ct c).mi).toNat < ((tpA (i + 2 + as.length) - (tpA i + 8)) >>> (2 : Nat)).toNat := q7
      rw [ek, ekn, nw_toNat r1] at q7; exact q7
    have hls : ls < fs.atoms.nls := by
      obtain ⟨e, g1, g2⟩ := c2
      have := hwf.nodes.atoms _ e g1; rw [g2] at this; exact this
    obtain ⟨l1, l2⟩ := H.ct.rd.len _ _ _ _ _ ls hP hls
    refine wp_ev (by exact n1) (wp_ev (by exact qn.nlps.1) (wp_ev (by exact d3) (wp_ev (by exact l1) (wp_ite (fun q8 => ?_) fun _ => wp_pure (plain _ rfl)))))
    have q8 := nw_inj qn.nlps.2 l2 q8
    have hcw := cases_wp (X := X) (s := (⟨m2, s3.clock, s3.ffi⟩ : St σ).dec) H hP.dec hc q6 hSc.sp hn hSc.al q7
    rw [← ek] at hcw
    refine wp_popS (wp_call (hcw.imp ?_ fun _ _ _ x => wp_throw x))
    rintro w s4 ⟨g1, g2, g3⟩
    have es : LsB C σm mp ep sh I fs s0 s1.mem top i as.length top2 s4 := by
      have g1 : s4.mem = m2 := g1
      have g2 : s4.ffi = s3.ffi := g2
      exact ⟨⟨g2.trans hB2.st.1, by rw [g1]; exact hB2.st.2.1, by rw [g1]; exact hB2.st.2.2⟩, by rw [g1]; exact hB2.fr, by rw [g1]; exact hB2.ne, by rw [g1]; exact hB2.ho, by rw [g1]; exact hB2.tn⟩
    have g1 : s4.mem = m2 := g1
    refine wp_ite (fun _ => wp_pure ⟨es, ?_, by rw [g1]; exact hS2, by rw [g1]; exact hd2, _, by rw [g1]; exact b2, by rw [ekn]; omega, by rw [ekn]; omega, fun c => by omega⟩) fun q9 => ?_
    · show [(tpA (i + 2 + as.length) - (tpA i + 8)) >>> (2 : Nat), _, _, _, _, _, _, _, _, _] = _; rw [ek]
    obtain ⟨k1, k2, k3⟩ := g3.resolve_left q9
    have ew : (nw as.length ||| 2147483648 : W).toNat = 2 ^ 31 + as.length := by
      rw [BitVec.toNat_or, ekn, show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    obtain ⟨m3, f1, f2, f3, f4⟩ := tp_st H.dom s4.mem (t := i + 1) (w := nw as.length ||| 2147483648) (by omega) (by omega)
    refine wp_upd (m := m3) (by
      show st32 C s4.mem (tpA i + 4) ((tpA (i + 2 + as.length) - (tpA i + 8)) >>> (2 : Nat) ||| 2147483648) = _
      rw [ek, show tpA i + 4 = tpA (i + 1) from tpA_add (d := 1) (by omega)]; exact f1) (wp_pure ⟨es.put (s' := ⟨m3, s4.clock, s4.ffi⟩) hwf hti h272 (t := i + 1) (by omega) (by omega) rfl f3 f4, ?_,
        hS2.mono fun t t1 t2 => by rw [← g1]; exact f3 t (by omega) (by omega), (f3 i (by omega) (by omega)).trans (by rw [g1]; exact hd2), _, f2, by rw [ew]; omega, by rw [ew]; omega, fun _ => ⟨c, ls, c2, q6, k1, q7, q8, k2, k3⟩⟩)
    show [(tpA (i + 2 + as.length) - (tpA i + 8)) >>> (2 : Nat), _, _, _, _, _, _, _, _, _] = _; rw [ek]
  clear hB2 hB1 hB hSc hS2 hd2 hP e1' c3 t3 c2
  rintro ys s4 ⟨hB, rfl, hSc, hd4, cw, f1, f2, f3, f4⟩
  have hF := hB.st.2.2.fix
  obtain ⟨top0, t1, t2, t01, -⟩ := hF.tl
  obtain rfl : top2 = top0 := nw_inj (by omega) (by omega) (Option.some.inj (hB.tn.symm.trans t1))
  -- where the table ends now
  refine wp_seqI (fun ys s5 => s5 = s4 ∧ ∃ top3, ys = [nw as.length, d1, h1, nw top3, I.N hd, tpA (i + 2 + 3072), tpA (i + 2 + as.length), tpA i, nw i, I.N n] ∧ top2 ≤ top3 ∧ i + 2 + as.length ≤ top3 ∧ top3 ≤ 2 ^ 27) ?_ ?_
  · rcases he1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · refine wp_ite (fun _ => wp_pure ⟨rfl, i + 2 + as.length, ?_, by omega, Nat.le_refl _, by omega⟩) fun c => absurd rfl c
      show [_, _, _, nw i + (tpA (i + 2 + as.length) - tpA i) >>> (2 : Nat), _, _, _, _, _, _] = _
      rw [Nat.add_assoc, tpA_sub (by omega), show nw i + nw (2 + as.length) = nw (i + (2 + as.length)) from (BitVec.ofNat_add _ _).symm]
    · refine wp_ite (fun c => absurd (congrArg BitVec.toNat c) ?_) fun _ => wp_pure ⟨rfl, top2, rfl, Nat.le_refl _, h2, h272⟩
      show (nw top2).toNat ≠ (0 : W).toNat
      rw [nw_toNat (by omega), show (0 : W).toNat = 0 from rfl]; omega
  rintro ys s5 ⟨rfl, top3, rfl, l1, l2, l3⟩
  obtain ⟨jn, jn1, jn2, -⟩ := H.node (pre _ hB.st) hn
  have enn : (I.N n).toNat = 2 ^ 31 + 16 * jn := by rw [jn2, BitVec.toNat_ofNat]; omega
  have dT : C.dom MTNc = true := H.dom _ (by decide) (by decide) (by decide)
  have eTN := MTNc_num
  obtain ⟨m3, g1, g2, g3, g4⟩ := ti_st H.dom (upd1 s5.mem MTNc (nw top3)) (t := jn) (w := nw i) jn1 (by omega)
  refine wp_st64 (by exact dT) ?_
  refine wp_upd (m := m3) (by
    show st32 C (upd1 s5.mem MTNc (nw top3)) (272193552384 + (I.N n >>> (2 : Nat) &&& 536870908)) (nw i) = _
    rw [tiA_node jn1 jn2]; exact g1) (wp_pure ?_)
  have u1 : ∀ q : W, q ≠ MTNc → upd1 s5.mem MTNc (nw top3) q = s5.mem q := fun q hq => upd1_ne _ _ hq
  have u2 : ∀ q : W, ¬ (272193552384 ≤ q.toNat ∧ q.toNat < 272730423296) → q ≠ MTNc → m3 q = s5.mem q := fun q h1 h2 => (g4 q h1).trans (u1 q h2)
  have tp3 : ∀ t, t < 2 ^ 27 → ld32 C m3 (tpA t) = ld32 C s5.mem (tpA t) := fun t ht => mr32 (lo := 273267294208) (hi := 273804165120) (fun q a b => u2 q (by omega) (ne_of_toNat (by omega))) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ti3 : ∀ t, t < 2 ^ 27 → t ≠ jn → ld32 C m3 (tiA t) = ld32 C s5.mem (tiA t) := fun t ht h => (g3 t ht h).trans (mr32 (lo := 272193552384) (hi := 272730423296) (fun q a b => u1 q (ne_of_toNat (by omega))) (by omega) (by omega) (by omega) (by omega) (by omega))
  have tn3 : ld64 C m3 MTNc = some (nw top3) := by unfold ld64; rw [ite_eq_left dT, g4 _ (by omega), upd1_self]
  have um : ∀ q, ¬ LsA q → m3 q = s5.mem q := fun q hq => u2 q (fun c => hq (.inl c)) fun c => hq (.inr (.inr c))
  have hL : ListP C s5.mem I fs n i top3 := ⟨hd, as, ws, cw, hi2, l2, by omega, hSc.sp, hSc.al, hSc.hh, hd4, f1, f2, hSc.len, hSc.rd, hSc.arg, f4, fun c => by omega⟩
  have hW3 := hB.st.2.2.publish hwf hB.tn h272 jn1 hn jn2 um tp3 ti3 g2 tn3 l1 l3 hB.ho f1 f2 hL
  refine ⟨⟨hB.st.1, fun q hq => (um q hq).trans (hB.st.2.1 q hq), hW3⟩, .inr ⟨fun t h1 h2 => ?_, fun j w hj hw h2 => ?_, by show top ≤ (nw i).toNat; omega, by show 2 ≤ (nw i).toNat; omega, top3, jn, tn3, l3, ?_, jn1, jn2, g2⟩⟩
  · show ld32 C m3 _ = _ ∨ ∃ j w c c', _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ld32 C m3 _ = _ ∧ _
    rw [tp3 t h1]; exact hB.fr t h1 h2
  · by_cases c : j = jn
    · subst c; rw [show ld32 C m3 _ = _ from g2] at hw; obtain rfl := Option.some.inj hw; exact .inr (by omega)
    · exact hB.ne j w hj (by rw [← ti3 j hj c]; exact hw) h2
  · show ListP C m3 I fs n (nw i).toNat top3
    rw [ei]; exact hL.words f1 (Nat.le_refl _) l3 fun t t1 _ => tp3 t t1
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.list_wp
