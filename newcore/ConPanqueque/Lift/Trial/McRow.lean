import ConPanqueque.Lift.Trial.McGrow

/-!
# Trial: a row of the memo table

**`cmp_wp`**: two rows are compared word by word.  **`mrow_wp`** (`m_row`): the row with a given key, or a new one.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD)
open NM (MRed Eqv Eqvs clo slot uses Val)

variable {σ : Type}

theorem xor_one (k : Nat) : k ^^^ 1 = k / 2 * 2 + (1 - k % 2) := by
  have h1 := Nat.xor_div_two (a := k) (b := 1)
  have h2 : (k ^^^ 1) % 2 = 1 - k % 2 := by
    have := Nat.xor_mod_two_pow (a := k) (b := 1) (n := 1)
    rw [show (2 : Nat) ^ 1 = 2 from rfl] at this
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one k with c | c <;> rw [c] <;> rfl
  rw [show 1 / 2 = 0 from rfl, Nat.xor_zero] at h1
  omega

/-- The other place of a pair of slots. -/
theorem mtA_xor {j : Nat} (h : j < 2 ^ 18) : ∃ j', j' < 2 ^ 18 ∧ j' ≠ j ∧ mtA j ^^^ 8 = mtA j' := by
  have e : (mtA j ^^^ 8).toNat = 8 * ((33957085184 + j) ^^^ 1) := by
    rw [BitVec.toNat_xor, mtA_nat h, show (8 : W).toNat = 1 <<< 3 from rfl, show 271656681472 + 8 * j = (33957085184 + j) <<< 3 by rw [Nat.shiftLeft_eq]; omega, ← Nat.shiftLeft_xor_distrib, Nat.shiftLeft_eq]; omega
  rw [xor_one] at e
  refine ⟨(33957085184 + j) / 2 * 2 + (1 - (33957085184 + j) % 2) - 33957085184, by omega, by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [e, mtA_nat (by omega)]; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ}

theorem idx20 {i l : Nat} (h : 8 * i + 4 * (5 + l) < 2 ^ 33) : MA i 0 + nw (20 + 4 * l) = MA i (5 + l) := by
  have := MA_add (i := i) (k := 0) (d := 5 + l) (by omega)
  rwa [show 4 * (5 + l) = 20 + 4 * l by omega, Nat.zero_add] at this

theorem end20 {n : Nat} (h : n < 2 ^ 20) : (20 : W) + nw n <<< (2 : Nat) = nw (20 + 4 * n) := by
  apply BitVec.eq_of_toNat_eq
  have e : (nw n <<< (2 : Nat)).toNat = 4 * n := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_add, e, nw_toNat (by omega), show (20 : W).toNat = 20 from rfl]; omega

/-- **Two rows are compared**, from their word 5 on. -/
theorem cmp_wp {rest : List W} {p q i i' : Nat} {as as' : List W} (hA : rest.getD p 0 = MA i 0) (hB : rest.getD q 0 = MA i' 0) (h1 : WordsM C s.mem i 5 as) (h2 : WordsM C s.mem i' 5 as')
    (hn : as.length = as'.length) (hn20 : as.length < 2 ^ 20) (hb : 8 * i + 4 * (5 + as.length) < 2 ^ 33) (hb' : 8 * i' + 4 * (5 + as.length) < 2 ^ 33) {Q : SR → St σ → Prop}
    (hQ : ∀ (s' : St σ) (t : W), s'.mem = s.mem → s'.ffi = s.ffi → (t = (20 : W) + nw as.length <<< (2 : Nat) → as = as') → Q (.norm (((20 : W) + nw as.length <<< (2 : Nat)) :: t :: rest)) s') :
    wp (PM.while (fun x1 _ => some (if x1.getD 1 0 ≠ x1.getD 0 0 then 1 else 0)) (fun x => PM.ev (fun s : St σ => ld32 C s.mem (x.getD (p + 2) 0 + x.getD 1 0)) fun v => PM.ev (fun s : St σ => ld32 C s.mem (x.getD (q + 2) 0 + x.getD 1 0)) fun v_5 =>
      (if v ≠ v_5 then PM.pure (SR.brk x) else PM.pure (SR.norm x)).seqS fun x => PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 4)))) (((20 : W) + nw as.length <<< (2 : Nat)) :: 20 :: rest)) Q X s := by
  rw [end20 hn20] at hQ ⊢
  refine wp_while (fun xs s2 => ∃ l : Nat, l ≤ as.length ∧ xs = nw (20 + 4 * as.length) :: nw (20 + 4 * l) :: rest ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ ∀ j, j < l → as[j]? = as'[j]?) ?_ ⟨0, Nat.zero_le _, rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  rintro xs s2 ⟨l, hl, rfl, e1, e2, he⟩
  have el : nw (20 + 4 * l) = nw (20 + 4 * as.length) ↔ l = as.length := ⟨fun q => by have := nw_inj (by omega) (by omega) q; omega, fun q => by rw [q]⟩
  refine ⟨if nw (20 + 4 * l) ≠ nw (20 + 4 * as.length) then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have q : nw (20 + 4 * l) = nw (20 + 4 * as.length) := Decidable.byContradiction fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
    refine hQ _ _ e1 e2 fun _ => List.ext_getElem? fun j => ?_
    by_cases c : j < l
    · exact he j c
    · have := el.mp q
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · have q : nw (20 + 4 * l) ≠ nw (20 + 4 * as.length) := fun c => q (by rw [ite_eq_right (fun x => x c)])
    have hl' : l < as.length := by have := mt el.mpr q; omega
    refine wp_ev (a := as[l]) (by show ld32 C s2.mem (rest.getD p 0 + nw (20 + 4 * l)) = _; rw [hA, idx20 (by omega), e1]; exact h1 l _ (List.getElem?_eq_getElem hl'))
      (wp_ev (a := as'[l]) (by show ld32 C s2.mem (rest.getD _ 0 + nw (20 + 4 * l)) = _; rw [hB, idx20 (by omega), e1]; exact h2 l _ (List.getElem?_eq_getElem (by omega))) (wp_seqS (wp_ite (fun c => wp_pure ?_) fun c => wp_pure (wp_pure ?_))))
    · exact hQ _ _ e1 e2 fun c => absurd c q
    · refine ⟨l + 1, hl', ?_, e1, e2, fun j hj => ?_⟩
      · show nw (20 + 4 * as.length) :: (nw (20 + 4 * l) + 4) :: rest = _
        rw [show nw (20 + 4 * l) + 4 = nw (20 + 4 * (l + 1)) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), show (4 : W).toNat = 4 from rfl]; omega)]
      · by_cases c' : j = l
        · subst c'; rw [List.getElem?_eq_getElem hl', List.getElem?_eq_getElem (by omega), Decidable.byContradiction c]
        · exact he j (by omega)

variable {p : MSt} {mp : Nat} {ep sh : W} {I : IdMap} {fs : State}

/-- The words of the row `i`. -/
structure RowW (C : Ctx) (m : W → W) (i : Nat) (r tr c e : W) (as : List W) : Prop where
  r0 : ld32 C m (MA i 0) = some r
  r1 : ld32 C m (MA i 1) = some tr
  r2 : ld32 C m (MA i 2) = some c
  r3 : ld32 C m (MA i 3) = some e
  r4 : ld32 C m (MA i 4) = some (nw as.length)
  r5 : WordsM C m i 5 as

/-- What `m_row` gives: the result of the row that has the key, or 0 and a new row. -/
def RowR (C : Ctx) (p : MSt) (mp : Nat) (ep sh : W) (I : IdMap) (fs : State) (s : St σ) (E : MEnt) (c e : W) (as : List W) (w : W) (s' : St σ) : Prop :=
  SameF s.ffi s'.ffi ∧ ((w ≠ 0 ∧ ∃ i e' tr', i < 2 ^ 29 ∧ p i = some e' ∧ ((∃ S tr, e'.obj = .row S tr) ∨ ∃ V, e'.obj = .crow V) ∧ RowW C s.mem i w tr' c e as ∧ MW C p mp ep sh s'.mem I fs ∧
      (∀ q, ¬ GrowW q → s'.mem q = s.mem q)) ∨
    (w = 0 ∧ ∃ sh', MW C (p.set mp E) (mp + E.sz) ep sh' s'.mem I fs ∧ s'.mem MPc = nw (mp + E.sz) ∧ s'.mem MXc = cref mp ∧ ∀ q, ¬ GrowW q → ¬ MFreeW mp q → s'.mem q = s.mem q))

/-- A place of the table is written. -/
theorem MW.mtRow {m : W → W} (h : MW C p mp ep sh m I fs) (hwf : fs.WF) {j i : Nat} {E : MEnt} (hj : j < 2 ^ 18) (hi : i < 2 ^ 29) (hE : p i = some E) (hk : (∃ S tr, E.obj = .row S tr) ∨ ∃ V, E.obj = .crow V) {x : W}
    (hx : x.toNat = 2 ^ 30 + i) : MW C p mp ep sh (upd1 m (mtA j) (ep ||| x)) I fs := by
  have e1 := ep_or h.ep1 (r := x) (by omega)
  have e0 := h.ep1
  exact h.mtPut hwf hj (by rw [e1]; omega) (fun _ => ⟨i, E, hi, by rw [e1]; omega, hE, hk⟩) (upd1_self _ _ _) fun q hq => upd1_ne _ _ hq

theorem GrowW.ma {i k : Nat} (h : 8 * i + 4 * k < 2 ^ 32) : ¬ GrowW (align8 (MA i k)) := fun q => by
  have e := MA_toNat (i := i) (k := k) (by omega)
  have := Memo.align8_toNat (MA i k)
  rcases q with q | q
  · omega
  · have := congrArg BitVec.toNat q; rw [MSHc_nat] at this; omega

set_option maxRecDepth 8000 in
/-- **`m_row`** -/
theorem mrow_wp (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) (hwf : fs.WF) (hW : MW C p mp ep sh s.mem I fs) (hh : KeepOk s.ffi hugeName)
    (hP : ld64 C s.mem MPc = some (nw mp)) (hmp : mp + 64 ≤ 520093696) {as : List W} (hn : as.length ≤ 100) (has : WordsM C s.mem mp 5 as) {c e : W} (hc : c.toNat < 2 ^ 32) (he : e.toNat < 2 ^ 32) (hs tr : W)
    {E : MEnt} (hz : E.sz = (27 + 4 * as.length) / 8) (hk : (∃ S tr, E.obj = .row S tr) ∨ ∃ V, E.obj = .crow V)
    (hE : ∀ m' : W → W, RowW C m' mp 0 (lo32 tr) c e as → ObjOK C (p.set mp E) m' I fs mp E) :
    wp (Nm.l_m_row C c e (nw as.length) hs tr) (RowR C p mp ep sh I fs s E c e as) X s := by
  have hi : mp < 2 ^ 29 := by omega
  have hhi := hW.hi
  have hlo := hW.lo
  have dmt : ∀ {j : Nat}, j < 2 ^ 18 → C.dom (mtA j) = true := fun {j} h => by have := mtA_nat h; exact hdom _ (by omega) (by omega) (by omega)
  have hsh : sh.toNat = 46 ∨ sh.toNat = 52 := by rcases hW.shv with q | q <;> rw [q] <;> decide
  have hP0 : s.mem MPc = nw mp := by
    unfold ld64 at hP; split at hP
    · exact Option.some.inj hP
    · exact nomatch hP
  unfold Nm.l_m_row
  show wp (Nm.s_m_row C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_m_row]
  refine wp_ev (by exact hP) (wp_ev (by exact hW.epc) (wp_ev (by exact hW.shc) ?_))
  refine wp_ite (fun _ => ?_) fun q => absurd (by omega) q
  generalize hhs : ((hs ^^^ hs >>> (29 : Nat)) * 1609587929392839161) >>> sh.toNat = hsl
  have hl : hsl.toNat < 2 ^ 18 := by
    rw [← hhs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    generalize ((hs ^^^ hs >>> (29 : Nat)) * 1609587929392839161) = u
    have := u.isLt
    rcases hsh with q | q <;> rw [q] <;> omega
  rw [mtA_of hl, MA_zero hi]
  generalize hsl.toNat = j at hl
  obtain ⟨x, x1, x2⟩ := hW.dyn.mt j hl
  -- what a row that the table names says, if its key words are those that are looked for
  have key : ∀ {w y : W}, y = w ^^^ ep → InEp ep w → (InEp ep w → ∃ i e, i < 2 ^ 29 ∧ w.toNat % 2 ^ 32 = 2 ^ 30 + i ∧ p i = some e ∧ ((∃ S tr, e.obj = .row S tr) ∨ ∃ V, e.obj = .crow V)) →
      ∃ (i : Nat) (e' : MEnt) (r t c' f : W) (bs : List W), i < 2 ^ 29 ∧ y.toNat = 2 ^ 30 + i ∧ p i = some e' ∧ ((∃ S tr, e'.obj = .row S tr) ∨ ∃ V, e'.obj = .crow V) ∧ i + 1 ≤ mp ∧ 8 * i + 4 * (5 + bs.length) < 2 ^ 32 ∧
        ld64 C s.mem (MA i 2) = some (s.mem (MA i 2)) ∧ bs.length < 2 ^ 32 ∧ RowW C s.mem i r t c' f bs ∧ (s.mem (MA i 2) = c ||| e <<< (32 : Nat) → c' = c ∧ f = e) := fun {w y} hy hin hd => by
    obtain ⟨i, e', i1, i2, i3, i4⟩ := hd hin
    obtain ⟨hob, -, hz0, hz1⟩ := hW.at i3
    have a2 := MA_toNat (i := i) (k := 2) (by omega)
    have d2 : C.dom (MA i 2) = true := hdom _ (by omega) (by omega) (by omega)
    have hd2 := ld32_of64 (C := C) (m := s.mem) (a := MA i 2) (w := s.mem (MA i 2)) (by omega) d2 rfl (by omega)
    rw [show MA i 2 + 4 = MA i 3 from MA_add (d := 1) (by omega)] at hd2
    have hcmp : s.mem (MA i 2) = c ||| e <<< (32 : Nat) → lo32 (s.mem (MA i 2)) = c ∧ hi32 (s.mem (MA i 2)) = e := fun q => by rw [q, BitVec.or_comm]; exact halves hc he
    have hrow : ∃ (r t c' f : W) (bs : List W), RowW C s.mem i r t c' f bs ∧ 5 + bs.length ≤ 2 * e'.sz := by
      obtain ⟨o, z⟩ := e'
      rcases i4 with ⟨S, tr, rfl⟩ | ⟨V, rfl⟩
      · obtain ⟨c, ls, r, as, Ds, a1, a2, a3, a4, a5, a6, -, -, -, a10, -⟩ := hob
        exact ⟨r, _, _, _, as, ⟨a1, a2, a3, a4, a5, a6⟩, a10⟩
      · obtain ⟨n, ii, l, r, as, a1, a3, a4, a5, a6, -, -, -, a10, -⟩ := hob
        have a1' := MA_toNat (i := i) (k := 1) (by omega)
        obtain ⟨t, ht⟩ : ∃ t, ld32 C s.mem (MA i 1) = some t := by
          have q := Memo.align8_toNat (MA i 1)
          rw [ld32_eq C s.mem (by omega), ite_eq_left (hdom _ (by omega) (by omega) (by omega))]
          split <;> exact ⟨_, rfl⟩
        exact ⟨r, t, _, _, as, ⟨a1, ht, a3, a4, a5, a6⟩, a10⟩
    obtain ⟨r, t, c', f, bs, hr, hb⟩ := hrow
    refine ⟨i, e', r, t, c', f, bs, i1, by rw [hy, ep_low hW.ep1 hin]; exact i2, i3, i4, by omega, by omega, by unfold ld64; rw [ite_eq_left d2], by omega, hr, fun q => ?_⟩
    obtain ⟨q1, q2⟩ := hcmp q
    exact ⟨(Option.some.inj (hr.r2.symm.trans hd2.1)).trans q1, (Option.some.inj (hr.r3.symm.trans hd2.2)).trans q2⟩
  have low : ∀ {y : W} {i : Nat}, y.toNat = 2 ^ 30 + i → i < 2 ^ 29 → (265214230528 : W) + (y &&& 1073741823) <<< (3 : Nat) = MA i 0 := fun hy hi => low30 (by omega) hi
  have eN : ∀ {bs : List W}, bs.length < 2 ^ 32 → nw bs.length = nw as.length → bs.length = as.length := fun h1 h2 => nw_inj h1 (by omega) h2
  refine wp_ev (a := x) (by exact x1) (wp_retS ?_)
  refine wp_seqI (fun xs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ y, xs = [y, mtA j, ep, MA mp 0, nw mp, c, e, nw as.length, hs, tr]) ?_ ?_
  · refine wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨rfl, rfl, _, rfl⟩
    obtain ⟨i, e', r, t, c', f, bs, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := key rfl (ep_test.mp q1) x2
    generalize hy : x ^^^ ep = y at i2
    rw [low i2 i1, MA8 i1, MA16 i1]
    refine wp_ev (by exact i7) (wp_popS (wp_seqI (fun xs s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ∃ o, xs = [o, y, mtA j, ep, MA mp 0, nw mp, c, e, nw as.length, hs, tr]) ?_ ?_))
    · refine wp_ite (fun q2 => ?_) fun _ => wp_pure ⟨rfl, rfl, _, rfl⟩
      refine wp_ev (by exact i9.r4) (wp_ite (fun q3 => ?_) fun _ => wp_pure ⟨rfl, rfl, _, rfl⟩)
      refine wp_ev (by exact i9.r0) (wp_ite (fun _ => wp_pure ⟨rfl, rfl, _, rfl⟩) fun q4 => ?_)
      have hlen := eN i8 q3
      obtain ⟨rfl, rfl⟩ := i10 q2
      rw [← hlen]
      refine wp_popS (wp_seqS (cmp_wp (p := 0) (q := 4) (i := i) (i' := mp) (as := bs) (as' := as) rfl rfl i9.r5 has hlen (by omega) (by omega) (by omega) fun s' t' e1 e2 ht => ?_))
      refine wp_ite (fun q5 => ?_) fun _ => wp_pure ⟨e1, e2, _, rfl⟩
      obtain rfl := ht q5
      exact wp_ev (a := r) (by show ld32 C s'.mem (MA i 0) = _; rw [e1]; exact i9.r0) (wp_pure ⟨by rw [e2]; exact .refl _, .inl ⟨q4, i, e', t, i1, i3, i4, i9, by rw [e1]; exact hW, fun q _ => by rw [e1]⟩⟩)
    · rintro xs s1 ⟨e1, e2, o, rfl⟩
      obtain ⟨j', hj', -, hx'⟩ := mtA_xor hl
      obtain ⟨u, u1, u2⟩ := hW.dyn.mt j' hj'
      refine wp_ev (a := u) (by show ld64 C s1.mem (mtA j ^^^ 8) = _; rw [hx', e1]; exact u1) (wp_ite (fun q1' => ?_) fun _ => wp_pure ⟨e1, e2, _, rfl⟩)
      obtain ⟨i', e'', r', t', c'', f', bs', k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := key rfl (ep_test.mp q1') u2
      refine wp_ev (a := s.mem (MA i' 2)) (by show ld64 C s1.mem (265214230528 + ((u ^^^ ep) &&& 1073741823) <<< (3 : Nat) + 8) = _; rw [low k2 k1, MA8 k1, e1]; exact k7) (wp_ite (fun q2 => ?_) fun _ => wp_pure ⟨e1, e2, _, rfl⟩)
      refine wp_ev (a := nw bs'.length) (by show ld32 C s1.mem (265214230528 + ((u ^^^ ep) &&& 1073741823) <<< (3 : Nat) + 16) = _; rw [low k2 k1, MA16 k1, e1]; exact k9.r4) (wp_ite (fun q3 => ?_) fun _ => wp_pure ⟨e1, e2, _, rfl⟩)
      refine wp_ev (a := r') (by show ld32 C s1.mem (265214230528 + ((u ^^^ ep) &&& 1073741823) <<< (3 : Nat)) = _; rw [low k2 k1, e1]; exact k9.r0) (wp_ite (fun _ => wp_pure ⟨e1, e2, _, rfl⟩) fun q4 => ?_)
      have hlen := eN k8 q3
      obtain ⟨rfl, rfl⟩ := k10 q2
      rw [← hlen]
      refine wp_popS (wp_seqS (cmp_wp (rest := (u ^^^ ep) :: (265214230528 + ((u ^^^ ep) &&& 1073741823) <<< (3 : Nat)) :: y :: mtA j :: ep :: MA mp 0 :: _) (p := 1) (q := 5) (i := i') (i' := mp) (as := bs') (as' := as) (low k2 k1) rfl (by rw [e1]; exact k9.r5) (by rw [e1]; exact has) hlen (by omega) (by omega) (by omega) fun s' tt e1' e2' ht => ?_))
      refine wp_ite (fun q5 => ?_) fun _ => wp_pure ⟨e1'.trans e1, e2'.trans e2, _, rfl⟩
      obtain rfl := ht q5
      have hM := (hW.mtRow hwf hj' i1 i3 i4 i2).mtRow hwf hl k1 k3 k4 k2
      have hfr : ∀ q, ¬ GrowW q → upd1 (upd1 s.mem (mtA j') (ep ||| y)) (mtA j) (ep ||| (u ^^^ ep)) q = s.mem q := fun q hq => by
        rw [upd1_ne _ _ fun e => hq (by rw [e]; exact .mt hl), upd1_ne _ _ fun e => hq (by rw [e]; exact .mt hj')]
      have hmm : upd1 (upd1 s'.mem (mtA j ^^^ 8) (ep ||| y)) (mtA j) (ep ||| (u ^^^ ep)) = upd1 (upd1 s.mem (mtA j') (ep ||| y)) (mtA j) (ep ||| (u ^^^ ep)) := by rw [hx', e1', e1]
      refine wp_st64 (by show C.dom (mtA j ^^^ 8) = true; rw [hx']; exact dmt hj') (wp_st64 (by exact dmt hl) (wp_ev (a := r') ?_ (wp_pure ⟨by show SameF s.ffi s'.ffi; rw [e2', e2]; exact .refl _, .inl ⟨q4, i', e'', t', k1, k3, k4, k9, ?_, ?_⟩⟩)))
      · show ld32 C (upd1 (upd1 s'.mem (mtA j ^^^ 8) (ep ||| y)) (mtA j) (ep ||| (u ^^^ ep))) (265214230528 + ((u ^^^ ep) &&& 1073741823) <<< (3 : Nat)) = _
        rw [hmm, low k2 k1, ld32_congr (MA_al (by omega)) (hfr _ (GrowW.ma (by omega)))]; exact k9.r0
      · show MW C p mp ep sh (upd1 (upd1 s'.mem (mtA j ^^^ 8) (ep ||| y)) (mtA j) (ep ||| (u ^^^ ep))) I fs
        rw [hmm]; exact hM
      · intro q hq
        show upd1 (upd1 s'.mem (mtA j ^^^ 8) (ep ||| y)) (mtA j) (ep ||| (u ^^^ ep)) q = _
        rw [hmm]; exact hfr q hq
  · rintro xs s1 ⟨e1, e2, y, rfl⟩
    refine wp_seqI (fun xs s2 => ∃ (y : W) (j2 : Nat) (sh2 : W), j2 < 2 ^ 18 ∧ xs = [y, mtA j2, ep, MA mp 0, nw mp, c, e, nw as.length, hs, tr] ∧ SameF s.ffi s2.ffi ∧ MW C p mp ep sh2 s2.mem I fs ∧ ∀ q, ¬ GrowW q → s2.mem q = s.mem q) ?_ ?_
    · have same : wp (PM.pure (SR.norm [y, mtA j, ep, MA mp 0, nw mp, c, e, nw as.length, hs, tr])) (midQ (fun xs s2 => ∃ (y : W) (j2 : Nat) (sh2 : W), j2 < 2 ^ 18 ∧ xs = [y, mtA j2, ep, MA mp 0, nw mp, c, e, nw as.length, hs, tr] ∧ SameF s.ffi s2.ffi ∧
          MW C p mp ep sh2 s2.mem I fs ∧ ∀ q, ¬ GrowW q → s2.mem q = s.mem q) (retQ (RowR C p mp ep sh I fs s E c e as))) X s1 :=
        wp_pure ⟨y, j, sh, hl, rfl, by rw [e2]; exact .refl _, by rw [e1]; exact hW, fun q _ => by rw [e1]⟩
      refine wp_ite (fun _ => wp_ev (a := sh) (by show ld64 C s1.mem MSHc = _; rw [e1]; exact hW.shc) (wp_ite (fun _ => ?_) fun _ => same)) fun _ => same
      refine wp_call ((grow_wp (s := s1.dec) hdom hwf (by show MW C p mp ep sh s1.mem I fs; rw [e1]; exact hW) (by show KeepOk s1.ffi _; rw [e2]; exact hh) _).imp ?_ fun _ _ _ x => wp_throw x)
      rintro w s2 ⟨f1, ⟨j2, hj2, rfl⟩, f2, f3⟩
      exact wp_pure ⟨y, j2, 46, hj2, rfl, by have f1 : SameF s1.ffi s2.ffi := f1; rw [e2] at f1; exact f1, f2, fun q hq => (f3 q hq).trans (by show s1.mem q = _; rw [e1])⟩
    · rintro xs s2 ⟨y, j2, sh2, hj2, rfl, hf2, hW2, hu2⟩
      have hz5 : 5 + as.length ≤ 2 * E.sz := by omega
      have hz1 : 0 < E.sz := by omega
      have wr : ∀ {m : W → W} {k : Nat} (x : W), k < 2 * E.sz → ∃ m', st32 C m (MA mp k) x = some m' ∧ ld32 C m' (MA mp k) = some (lo32 x) ∧ (∀ j, j < 2 * E.sz → j ≠ k → ld32 C m' (MA mp j) = ld32 C m (MA mp j)) ∧
          ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → m' q = m q := fun {m k} x hk => by
        obtain ⟨m', a1, a2, a3, a4⟩ := st32_obj (m := m) hdom hi hk (by omega) x
        exact ⟨m', a1, a2, a3, fun q hq => a4 q (by omega)⟩
      obtain ⟨m2, a1, a2, a3, a4⟩ := wr (m := s2.mem) 0 (show 0 < 2 * E.sz by omega)
      obtain ⟨m3, b1, b2, b3, b4⟩ := wr (m := m2) tr (show 1 < 2 * E.sz by omega)
      obtain ⟨m4, c1, c2, c3, c4⟩ := wr (m := m3) c (show 2 < 2 * E.sz by omega)
      obtain ⟨m5, d1, d2, d3, d4⟩ := wr (m := m4) e (show 3 < 2 * E.sz by omega)
      obtain ⟨m6, f1, f2, f3, f4⟩ := wr (m := m5) (nw as.length) (show 4 < 2 * E.sz by omega)
      rw [lo32_small hc] at c2
      rw [lo32_small he] at d2
      rw [lo32_small (by rw [nw_toNat (by omega)]; omega)] at f2
      have ez : nw mp + (27 + nw as.length <<< (2 : Nat)) >>> (3 : Nat) = nw (mp + E.sz) := by
        apply BitVec.eq_of_toNat_eq
        have e : (nw as.length <<< (2 : Nat)).toNat = 4 * as.length := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
        rw [nw_toNat (by omega), BitVec.toNat_add, nw_toNat (by omega), BitVec.toNat_ushiftRight, BitVec.toNat_add, e, show (27 : W).toNat = 27 from rfl, Nat.shiftRight_eq_div_pow, hz]; omega
      have hdP : C.dom MPc = true := hdom _ (by decide) (by decide) (by decide)
      have hdX : C.dom MXc = true := hdom _ (by decide) (by decide) (by decide)
      refine wp_upd (by exact a1) (wp_upd (by show st32 C m2 (MA mp 0 + 4) tr = _; rw [MA4 hi]; exact b1) (wp_upd (by show st32 C m3 (MA mp 0 + 8) c = _; rw [MA8 hi]; exact c1)
        (wp_upd (by show st32 C m4 (MA mp 0 + 12) e = _; rw [MA12 hi]; exact d1) (wp_upd (by show st32 C m5 (MA mp 0 + 16) _ = _; rw [MA16 hi]; exact f1) (wp_st64 (by exact hdP) ?_)))))
      show wp _ _ X (⟨upd1 m6 MPc (nw mp + (27 + nw as.length <<< (2 : Nat)) >>> (3 : Nat)), s2.clock, s2.ffi⟩ : St σ)
      generalize hm7 : upd1 m6 MPc (nw mp + (27 + nw as.length <<< (2 : Nat)) >>> (3 : Nat)) = m7
      have h6 : ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → m6 q = s2.mem q := fun q hq => by rw [f4 q hq, d4 q hq, c4 q hq, b4 q hq, a4 q hq]
      have h7 : ∀ q : W, ¬ MFreeW mp q → m7 q = s2.mem q := fun q hq => by
        rw [← hm7, upd1_ne _ _ fun c => hq (.inr (.inl c)), h6 q fun c => hq (.inl c)]
      have rk : ∀ k, k < 2 * E.sz → ld32 C m7 (MA mp k) = ld32 C m6 (MA mp k) := fun k hk => by
        have := MA_toNat (i := mp) (k := k) (by omega); have := Memo.align8_toNat (MA mp k); have := MPc_nat
        exact ld32_congr (by omega) (by rw [← hm7]; exact upd1_ne _ _ (ne_of_toNat (by omega)))
      have hrow : RowW C m7 mp 0 (lo32 tr) c e as := by
        refine ⟨?_, ?_, ?_, ?_, ?_, fun l w q => ?_⟩
        · rw [rk 0 (by omega), f3 0 (by omega) (by omega), d3 0 (by omega) (by omega), c3 0 (by omega) (by omega), b3 0 (by omega) (by omega)]; exact a2
        · rw [rk 1 (by omega), f3 1 (by omega) (by omega), d3 1 (by omega) (by omega), c3 1 (by omega) (by omega)]; exact b2
        · rw [rk 2 (by omega), f3 2 (by omega) (by omega), d3 2 (by omega) (by omega)]; exact c2
        · rw [rk 3 (by omega), f3 3 (by omega) (by omega)]; exact d2
        · rw [rk 4 (by omega)]; exact f2
        · have q1 := (List.getElem?_eq_some_iff.mp q).1
          rw [rk _ (by omega), f3 _ (by omega) (by omega), d3 _ (by omega) (by omega), c3 _ (by omega) (by omega), b3 _ (by omega) (by omega), a3 _ (by omega) (by omega),
            ld32_congr (MA_al (by omega)) (hu2 _ (GrowW.ma (by omega)))]
          exact has l w q
      have hWn := (hW2.frame hwf fun q hq => h7 q fun c => c.not_use hq hhi).add hwf hz1 (mp' := mp + E.sz) (Nat.le_refl _) (by omega) (hE m7 hrow)
      have vP : m7 MPc = nw (mp + E.sz) := by rw [← hm7, ez]; exact upd1_self _ _ _
      have hEs : (p.set mp E) mp = some E := MSt.set_self _ _ _
      obtain ⟨v, v1, v2⟩ := hWn.dyn.mt j2 hj2
      obtain ⟨v', v3, v4⟩ := hWn.old.mt j2 hj2
      obtain rfl := Option.some.inj (v1.symm.trans v3)
      have hu7 : ∀ q, ¬ GrowW q → ¬ MFreeW mp q → m7 q = s.mem q := fun q q1 q2 => (h7 q q2).trans (hu2 q q1)
      refine wp_ev (a := v) (by exact v1) ?_
      refine wp_seqI (fun xs s3 => xs = [v, mtA j2, ep, MA mp 0, nw mp, c, e, nw as.length, hs, tr] ∧ SameF s.ffi s3.ffi ∧ MW C (p.set mp E) (mp + E.sz) ep sh2 s3.mem I fs ∧ s3.mem MPc = nw (mp + E.sz) ∧
        ∀ q, ¬ GrowW q → ¬ MFreeW mp q → s3.mem q = s.mem q) ?_ ?_
      · have nP : ∀ {j : Nat}, j < 2 ^ 18 → MPc ≠ mtA j := fun h c => by have := congrArg BitVec.toNat c; rw [mtA_nat h, MPc_nat] at this; omega
        refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, hf2, hWn, vP, hu7⟩
        obtain ⟨j', hj', -, hx'⟩ := mtA_xor hj2
        refine wp_st64 (by show C.dom (mtA j2 ^^^ 8) = true; rw [hx']; exact dmt hj') (wp_pure ⟨rfl, hf2, ?_, ?_, fun q q1 q2 => ?_⟩)
        · show MW C _ _ ep sh2 (upd1 m7 (mtA j2 ^^^ 8) v) I fs
          rw [hx']; exact hWn.mtPut hwf hj' v4 v2 (upd1_self _ _ _) fun q hq => upd1_ne _ _ hq
        · show upd1 m7 (mtA j2 ^^^ 8) v MPc = _
          rw [hx', upd1_ne _ _ (nP hj')]; exact vP
        · show upd1 m7 (mtA j2 ^^^ 8) v q = _
          rw [hx', upd1_ne _ _ fun e => q1 (by rw [e]; exact .mt hj')]; exact hu7 q q1 q2
      · rintro xs s3 ⟨rfl, g1, g2, g3, g4⟩
        have hm3 := g2.mtRow hwf hj2 hi hEs hk (cref_toNat (by omega))
        refine wp_st64 (by exact dmt hj2) (wp_st64 (by exact hdX) (wp_pure ⟨g1, .inr ⟨rfl, sh2, ?_, ?_, ?_, fun q q1 q2 => ?_⟩⟩))
        · show MW C _ _ ep sh2 (upd1 (upd1 s3.mem (mtA j2) (ep ||| (nw mp ||| 1073741824))) MXc (nw mp ||| 1073741824)) I fs
          rw [cref_or hi]
          refine hm3.frame hwf fun q hq => upd1_ne _ _ fun c => ?_
          have e1 := MEPc_nat; have e2 := MDc_nat; have e3 := MSHc_nat; have e4 := MTNc_nat; have e5 := MXc_nat
          rw [c] at hq; unfold MUse at hq
          rcases hq with q | q | q | q | q | q | q <;> first | omega | (have := congrArg BitVec.toNat q; omega)
        · show upd1 (upd1 s3.mem (mtA j2) (ep ||| (nw mp ||| 1073741824))) MXc (nw mp ||| 1073741824) MPc = _
          rw [upd1_ne _ _ (by decide), upd1_ne _ _ fun c => by have := congrArg BitVec.toNat c; rw [mtA_nat hj2, MPc_nat] at this; omega]; exact g3
        · show upd1 (upd1 s3.mem (mtA j2) (ep ||| (nw mp ||| 1073741824))) MXc (nw mp ||| 1073741824) MXc = _
          rw [cref_or hi]; exact upd1_self _ _ _
        · show upd1 (upd1 s3.mem (mtA j2) (ep ||| (nw mp ||| 1073741824))) MXc (nw mp ||| 1073741824) q = _
          rw [upd1_ne _ _ fun c => q2 (.inr (.inr c)), upd1_ne _ _ fun e => q1 (by rw [e]; exact .mt hj2)]; exact g4 q q1 q2
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.cmp_wp
#print axioms ConPanqueque.Lift.Stores.mtA_xor
#print axioms ConPanqueque.Lift.Stores.mrow_wp
