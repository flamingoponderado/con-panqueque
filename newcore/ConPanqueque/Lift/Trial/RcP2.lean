import ConPanqueque.Lift.Trial.RcP1

/-!
# Trial: the state after the first reading of a record

**`RdI.frm`**: the loop's invariant does not see the notes.  **`RrP`**: what the first reading leaves; **`RdI.rread`**: `fe_rread` leaves it.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The words of a first reading, and the cells set around it. -/
def RkF (q : W) : Prop := Rc1 q ∨ q.toNat = 68719478344 ∨ q.toNat = 68719479168 ∨ q.toNat = 68719483560 ∨ q.toNat = 68719483496

theorem RkF.num {q : W} (h : RkF q) : q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ q.toNat = 68719478392 ∨ q.toNat = 68719478400 ∨ (310311387136 ≤ q.toNat ∧ q.toNat < 311385128960) ∨ q.toNat = 68719479184 ∨
    (312995741696 ≤ q.toNat ∧ q.toNat < 313264177152) ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ ¬ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)) ∨ q.toNat = 68719478344 ∨ q.toNat = 68719479168 ∨ q.toNat = 68719483560 ∨ q.toNat = 68719483496 := by
  rcases h with h | h | h | h | h
  · have := h.num; omega
  all_goals omega

theorem lnAt_congr {m m' : W → W} {p : W} {ln : List UInt8} {r : LineRec} (h : LnAt m p ln r) (hp : p.toNat + ln.length + 9 < 2 ^ 64) (o : ∀ q : W, p.toNat ≤ q.toNat + 7 → q.toNat < p.toNat + (ln.length + 1) → m' q = m q) : LnAt m' p ln r := by
  refine { h with ats := fun i hi => ?_ }
  have := h.ats i hi
  rw [List.length_append, List.length_singleton] at hi
  rw [Nat.zero_add] at this ⊢
  have e := off_nat (p := p) (k := i) (by omega)
  have a8 := align8_toNat (p + nw i)
  have b : Bt m' p i = Bt m p i := by unfold Bt byt; rw [o _ (by omega) (by omega)]
  rw [b]; exact this

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s0 s' : St σ}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL n : Nat} {Q : W → St σ → Prop}

/-- **The loop does not see the notes of the record that is read.** -/
theorem RdI.frm (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hφ : SameF s.ffi s'.ffi) (o : ∀ q, ¬ RkF q → s'.mem q = s.mem q) (px : ∀ j, j < (s.mem 68719479176).toNat → s'.mem (pxA j) = s.mem (pxA j)) :
    RdI R S l st p s' slot B { P with fe := s'.mem } nn ty I fs NE NL := by
  have o : ∀ q : W, ¬ (q.toNat = 68719483392 ∨ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ q.toNat = 68719478392 ∨ q.toNat = 68719478400 ∨ (310311387136 ≤ q.toNat ∧ q.toNat < 311385128960) ∨ q.toNat = 68719479184 ∨
    (312995741696 ≤ q.toNat ∧ q.toNat < 313264177152) ∨ (292057776128 ≤ q.toNat ∧ q.toNat < 295279001600 ∧ ¬ (293399953408 ≤ q.toNat ∧ q.toNat < 293668388864)) ∨ q.toNat = 68719478344 ∨ q.toNat = 68719479168 ∨ q.toNat = 68719483560 ∨ q.toNat = 68719483496) → s'.mem q = s.mem q := fun q hq => o q fun c => hq c.num
  have hd : ∀ w e, Den C s.mem fs.atoms B w e → Den C s'.mem fs.atoms B w e := fun w e hd => Nd.den_mem (fun q q1 q2 => o q (by omega)) hd
  have hnam : NamC C s'.mem fs.atoms S.nn := by
    refine ⟨h.inv.nam.inj, h.inv.nam.bd, fun i hi => ?_⟩
    have w := watch_nat (c := i) (by have := h.inv.nam.bd; omega)
    obtain ⟨w1, a1, a2⟩ := h.inv.nam.watch i hi
    refine ⟨w1, ?_, a2⟩
    rw [← a1]
    exact ld64_congr' (o _ (by rw [w]; have := h.inv.nam.bd; omega))
  refine ⟨h.inv.namesU hφ (fun q hq => o q fun c => hq (by unfold NmU NmV RkW; omega)) hnam, h.name, h.nms.congr R.hA rfl fun q hq => o q ?_, h.ex.congr hd fun q hq => o q ?_, h.lv.congr (.refl _) fun q hq => o q ?_, clsT_congr h.cls fun q q1 q2 => o q (by omega),
    h.txt.congr fun q hq => o q ?_, SvZ.keepP R.hPv h.z (.refl _) (.refl _) rfl hd (fun q hq hn => o q fun c => ?_) px, fun q hq => (o q (by unfold KpW at hq; omega)).trans (h.kw q hq), h.nl, hi_congr h.hi fun q q1 q2 => o q (by omega), h.le, by rw [o _ (by decide)]; exact h.rl, fun q q1 q2 => (o q (by have := h.rl; have := h.txt.rel.2; have := h.txt.hi; omega)).trans (h.kt q q1 q2), h.gd⟩
  · rcases hq with ⟨x, x1, x2⟩ | rfl
    · have x1 : q.toNat ≠ 68719483392 := fun c => x1 (BitVec.eq_of_toNat_eq c)
      rcases x with (x | x | x | x) | x | x | x | x
      · omega
      · omega
      · have := Txt.ownN x; omega
      all_goals omega
    · decide
  · rcases hq with hq | rfl
    · omega
    · decide
  · rcases hq with hq | rfl
    · omega
    · decide
  · rcases hq with hq | rfl | rfl
    · omega
    · decide
    · decide
  · have hn1 : q.toNat ≠ 68719479184 := fun c => hn (.inl (BitVec.eq_of_toNat_eq c))
    have hn2 : ¬ (312995741696 ≤ q.toNat ∧ q.toNat < 313264177152) := fun c => hn (.inr c)
    unfold ZW SvW at hq; omega

/-- The bound of the names. -/
theorem RdI.nnm (h : RdI R S l st p s slot B P nn ty I fs NE NL) : (s.mem 68719483144).toNat ≤ 268435456 := by
  obtain ⟨A, e, hM⟩ := h.nms.mem
  have n1 := hM.n1
  rw [hM.cnt, nw64 (by omega)]; omega

/-- The number of the pairs. -/
theorem RdI.xn (h : RdI R S l st p s slot B P nn ty I fs NE NL) : ∃ x, s.mem 68719479176 = nw x ∧ x ≤ 33554416 := by
  obtain ⟨lf, x, e1, e2, e3, e4, e5, e6, e7⟩ := h.z.sv.ex
  exact ⟨x, e5, e6⟩

/-- **What the first reading of a record leaves**: the line is read to its end, con-leche takes the record as `D`, and the nodes of its expressions are noted. -/
def RrP (R : RdC σ C X) (S : Sm) (l : List UInt8) (st : StateD) (p : W) (w : W) (s : St σ) : Prop :=
  ∃ ln l' d D x slot B P nn ty I fs NE NL, l = ln ++ 10 :: l' ∧ w = p + nw (ln.length + 1) ∧ LnAt s.mem p ln (.decl d) ∧ declOf st.lk d = .ok (.inl D) ∧ (s.mem 68719478392).toNat ≤ 134217728 ∧ s.mem 68719479176 = nw x ∧ s.mem 68719479184 = nw (x + (dcEs d).length) ∧
    x + (dcEs d).length ≤ 33554416 ∧ RdI R S l st p s slot B P nn ty I fs NE NL ∧ ∀ j (h : j < (dcEs d).length), ∃ w e, s.mem (pxA (x + j)) = pairW (dcEs d)[j] w ∧ st.exprs.get? (dcEs d)[j] = some e ∧ Den C s.mem fs.atoms B w e

/-- **The first reading**, with the cells set. -/
theorem RdI.rread (h : RdI R S l st p s slot B P nn ty I fs NE NL) (c1 : s.mem 68719479168 = 1) (c2 : s.mem 68719478344 = 1) (c3 : s.mem 68719479184 = s.mem 68719479176) (c4 : (s.mem 68719478392).toNat ≤ 134217728) {kd : W}
    (hI : kd = 6 → wp (Nm.l_fe_r_ind C p) (RrP R S l st p) X s.dec) : wp (Nm.l_fe_rread C p kd) (RrP R S l st p) X s := by
  obtain ⟨r1, r2, r3, r4⟩ := h.txt.rd R.hA
  obtain ⟨x, ex, x1⟩ := h.xn
  have t1 := h.txt.lo; have t2 := h.txt.hi
  have hne : (s.mem 68719483136).toNat ≤ 1000000000 := by rw [h.ex.cnt, nw64 (by have := h.ex.lim; omega)]; exact h.ex.lim
  refine rread1_wp (n := l.length + 1024) (z := l.length) (k := x) R.hctx ⟨R.hA, R.hP, R.hX, R.hD, r1, fun q hq c => ?_, r3, h.txt.z, .inl rfl⟩ ⟨h.nnm, hne, c1, c3.trans ex, x1, c2, c4⟩ hI fun s' ln d hl hd hn => ?_
  · have := c.num; unfold InR at hq; omega
  have e0 : s'.mem 68719479176 = s.mem 68719479176 := hn.out _ fun c => absurd c.num (by decide)
  have h' := h.frm (s' := s') (by rw [hn.ffi]; exact .refl _) (fun q hq => hn.out q fun c => hq (.inl c)) fun j hj => hn.low j (by rwa [ex, nw64 (by omega)] at hj)
  obtain ⟨l', e, hT⟩ := h.txt.line hl
  have hlen : l.length = ln.length + 1 + l'.length := by rw [e, List.length_append, List.length_cons]; omega
  obtain ⟨g, hg, h2⟩ := h.ex.ex
  have hx : ∀ j (hj : j < (dcEs d).length), ∃ w e, s'.mem (pxA (x + j)) = pairW (dcEs d)[j] w ∧ st.exprs.get? (dcEs d)[j] = some e ∧ st.expr (dcEs d)[j] = .ok e ∧ Den C s.mem fs.atoms B w e := fun j hj => by
    obtain ⟨a1, w, a2, a3⟩ := hn.prs j hj
    have a1 : (dcEs d)[j] < NE := by rwa [h.ex.cnt, nw64 (by have := h.ex.lim; omega)] at a1
    obtain ⟨w', b1, b2, b3⟩ := h2 _ a1
    obtain rfl : w = w' := Option.some.inj (a2.symm.trans b1)
    exact ⟨w, _, a3, hg.get? a1, by unfold StateD.expr; rw [hg.get? a1]; rfl, b2⟩
  obtain ⟨D, hD⟩ := h.declOk hd fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨w, e, -, -, a, -⟩ := hx j hj
    exact ⟨e, a⟩
  refine ⟨ln, l', d, D, x, slot, B, _, nn, ty, I, fs, NE, NL, e, rfl, lnAt_congr hl (by omega) fun q q1 q2 => hn.out q fun c => ?_, hD, hn.nb, e0.trans ex, hn.xnt, hn.cap, h', fun j hj => ?_⟩
  · have := c.num; omega
  · obtain ⟨w, e, a1, a2, -, a3⟩ := hx j hj
    exact ⟨w, e, a1, a2, Nd.den_mem (fun q q1 q2 => hn.out q fun c => by have := c.num; omega) a3⟩
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.frm
#print axioms ConPanqueque.Lift.Front.RdI.rread
