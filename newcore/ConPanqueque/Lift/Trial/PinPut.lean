import ConPanqueque.Lift.Trial.NlAdd
import ConPanqueque.Lift.Trial.AuxEnd
import ConPanqueque.Lift.Trial.BasVal

/-!
# Trial: a basis pin is written

**`pcv_put_wp`**: the row `k` of the basis pins gets the name, the list of level parameters, the type and their number, all from the tables of the text that has just been read.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

/-- The constants of the loop, the lists of names being `nl`. -/
def RdC.nlw {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) (nl : Nat → List Name → Prop) : RdC σ C X := { R with nl := nl }

/-- Row `k` of the basis pins: the name `i`, the level parameters `ls`, the type `t`. -/
structure PinAt (C : Ctx) (nl : Nat → List Name → Prop) (m : W → W) (A : Atoms) (B k i : Nat) (ls : List Name) (t : Expr) : Prop where
  name : ld32 C m (pcvA k) = some (nw i)
  lps : ∃ q, ld32 C m (pcvA k + 4) = some (nw q) ∧ q < 2 ^ 28 ∧ nl q ls
  type : ∃ w, ld32 C m (pcvA k + 8) = some w ∧ Den C m A B w t
  nlps : ld32 C m (pcvA k + 12) = some (nw ls.length)

theorem pcvA_nat {k : Nat} (h : k < 256) : (pcvA k).toNat = 300647841792 + 16 * k ∧ (pcvA k + 4).toNat = 300647841792 + 16 * k + 4 ∧ (pcvA k + 8).toNat = 300647841792 + 16 * k + 8 ∧ (pcvA k + 12).toNat = 300647841792 + 16 * k + 12 := by
  have e : (pcvA k).toNat = 300647841792 + 16 * k := by
    unfold pcvA; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw64 (by omega), show (300647841792 : W).toNat = 300647841792 from rfl]; omega
  refine ⟨e, ?_, ?_, ?_⟩ <;> rw [BitVec.toNat_add, e]
  · show (_ + 4) % _ = _; omega
  · show (_ + 8) % _ = _; omega
  · show (_ + 12) % _ = _; omega

/-- The words that `pcv_put` writes. -/
def PcW (q : W) : Prop := (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) ∨ LlOwn q ∨ (300647841792 ≤ q.toNat ∧ q.toNat < 300647849984)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {s s' : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State}
  {NE NL : Nat} {et : IdTable Expr} {lt : IdTable Level} {Q : W → St σ → Prop}

/-- What a new list of names and other words leave of the terms. -/
theorem den_more {A A' : Atoms} {m m' : W → W} (hx : A.Ext A') (mn : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 2 ^ 36 → m' q = m q) : ∀ w e, Den C m A B w e → Den C m' A' B w e := fun _ _ hd =>
  (Nd.den_mem mn hd).keep hx (Nat.le_refl _) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- **Between two texts, other words change.** -/
theorem Bs.frame (h : Bs R S s slot B P nn ty I fs NE NL et lt) (hφ : SameF s.ffi s'.ffi) (o : ∀ q, ¬ StW q → s'.mem q = s.mem q)
    (o2 : ∀ q : W, (108447924224 ≤ q.toNat ∧ q.toNat < 114890375168) ∨ q.toNat = 68719483136 ∨ q.toNat = 68719483152 → s'.mem q = s.mem q) :
    Bs R S s' slot B { P with fe := s'.mem } nn ty I fs NE NL et lt := by
  have mn : ∀ q : W, 2 ^ 35 ≤ q.toNat → q.toNat < 2 ^ 36 → s'.mem q = s.mem q := fun q q1 q2 => o q fun x => by unfold StW RkW at x; omega
  have k1 : (68719483136 : W).toNat = 68719483136 := rfl
  have k3 : (68719483152 : W).toNat = 68719483152 := rfl
  obtain ⟨A, e, hM⟩ := h.tab
  refine ⟨h.inv.between hφ o, h.name, h.nl, ⟨A, e, hM.frame R.hA fun q hq => o q fun x => ?_⟩, fun i hi => ⟨?_, (h.ix i hi).2⟩, h.z, h.nd, h.inj, h.kn, (o _ (by unfold StW RkW; decide)).trans h.w0,
    h.ex.congr (den_more (.refl _) mn) fun q hq => o2 q ?_, h.lv.congr (.refl _) fun q hq => o2 q ?_, clsT_congr h.cls fun q q1 q2 => o q fun x => by unfold StW RkW at x; omega⟩
  · unfold StW RkW at x
    rcases hq with hq | hq | hq | hq
    · omega
    · omega
    · have := ownN hq; omega
    · omega
  · have e := nmxA_nat (i := i) (by omega); have a := align8_toNat (nmxA i)
    exact (ld32_congr (by omega) (o _ fun x => by unfold StW RkW at x; omega)).trans (h.ix i hi).1
  · rcases hq with hq | rfl <;> omega
  · rcases hq with hq | rfl <;> omega

theorem llNum {q : W} (x : LlOwn q) : (68719476752 ≤ q.toNat ∧ q.toNat < 68719476784) ∨ (68719480832 ≤ q.toNat ∧ q.toNat < 68719481152) ∨ (86973087744 ≤ q.toNat ∧ q.toNat < 94489280512) ∨ (153545080832 ≤ q.toNat ∧ q.toNat < 171798691840) :=
  (show LvA q from .inr (.inl x.ls)).num

/-- What `pcv_put` leaves. -/
structure PutP (R : RdC σ C X) (S : Sm) (s s' : St σ) (slot : Nat → Nat → Nat) (B : Nat) (P P' : SPar) (nn : Nat) (ty : Gh) (I : IdMap) (fs fs' : State) (NE NL : Nat) (et : IdTable Expr) (lt : IdTable Level)
    (k i : Nat) (ls : List Name) (t : Expr) : Prop where
  bs : Bs (R.nlw P'.nm) S s' slot B P' nn ty I fs' NE NL et lt
  nl : ∀ p ps, P.nm p ps → P'.nm p ps
  row : PinAt C P'.nm s'.mem fs'.atoms B k i ls t
  old : ∀ k' i ls t, k' < 24 → k' ≠ k → PinAt C P.nm s.mem fs.atoms B k' i ls t → PinAt C P'.nm s'.mem fs'.atoms B k' i ls t
  out : ∀ q, ¬ PcW q → s'.mem q = s.mem q
  sf : SameF s.ffi s'.ffi
  atoms : fs.atoms.Ext fs'.atoms
  nodes : fs'.nodes = fs.nodes

theorem pcv_put_wp (h : Bs R S s slot B P nn ty I fs NE NL et lt) {k ni xi d a b : Nat} (hk : k < 24) (hn : ni < 268435456) (ha : a < 268435456) (hb : b < 268435456) (hd : d ≤ 2) {t : Expr} (ht : et.get? xi = some t)
    (hK : ∀ s' P' fs', PutP R S s s' slot B P P' nn ty I fs fs' NE NL et lt k (S.ix ni) (([a, b].take d).map fun j => R.f (S.ix j)) t → Q 0 s') :
    wp (Nm.l_pcv_put C (nw k) (nw ni) (nw xi) (nw d) (nw a) (nw b)) Q X s := by
  have hA := R.hA
  have bd := h.inv.nam.bd
  obtain ⟨na0, na1⟩ := h.ix a ha
  obtain ⟨nb0, nb1⟩ := h.ix b hb
  obtain ⟨nn0, nn1⟩ := h.ix ni hn
  have ea := nmxA_nat (i := a) (by omega)
  have eb := nmxA_nat (i := b) (by omega)
  have en := nmxA_nat (i := ni) (by omega)
  obtain ⟨g, hg, hgx⟩ := h.ex.ex
  obtain ⟨xl, rfl⟩ := idR_lt hg ht
  obtain ⟨w, x1, x2, x3⟩ := hgx xi xl
  have lim := h.ex.lim
  have ex := xiA_nat (i := xi) (by omega)
  have w32 : w.toNat < 2 ^ 32 := Txt.ld32_lt (by omega) x1
  dsimp only [Nm.l_pcv_put, Nm.s_pcv_put]
  have s0 : (133143986176 : W).toNat = 133143986176 := rfl
  have s4 : (133143986176 + 4 : W).toNat = 133143986180 := rfl
  have al0 := align8_toNat (133143986176 : W)
  have al4 := align8_toNat (133143986176 + 4 : W)
  refine wp_ev (a := nw (S.ix a)) na0 ?_
  obtain ⟨m1, a0, a1, a2, a3⟩ := st32_frame (C := C) (m := s.mem) (a := 133143986176) (nw (S.ix a)) (by decide) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m1) a0 ?_
  refine wp_ev (a := nw (S.ix b)) ((a2 (nmxA b) (by omega) (ne_of_toNat (by omega))).trans nb0) ?_
  obtain ⟨m2, b0, b1, b2, b3⟩ := st32_frame (C := C) (m := m1) (a := 133143986176 + 4) (nw (S.ix b)) (by decide) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m2) b0 ?_
  have o2 : ∀ q : W, ¬ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) → m2 q = s.mem q := fun q hq => (b3 q (ne_of_toNat (by omega))).trans (a3 q (ne_of_toNat (by omega)))
  have lo : ∀ i, i < S.nn → lo32 (nw i) = nw i := fun i hi => lo32_of (by rw [nw64 (by omega)]; omega)
  have hi2 := h.inv.between (s' := (⟨m2, s.clock, s.ffi⟩ : St σ).dec) (.refl _) fun q hq => o2 q fun x => hq (by unfold StW; omega)
  have hargs : ArgsAt C m2 133143986176 (([S.ix a, S.ix b].take d).map nw) := by
    have full : ArgsAt C m2 133143986176 [nw (S.ix a), nw (S.ix b)] := ⟨by decide, by show 133143986176 + 4 * 2 < _; decide, fun j x hx => by
      match j, hx with
      | 0, hx => cases hx; rw [slot4_zero, b2 _ (by decide) (by decide), a1, lo _ na1]
      | 1, hx => cases hx; show ld32 C m2 (133143986176 + 4) = _; rw [b1, lo _ nb1]
      | j + 2, hx => simp at hx⟩
    rw [List.map_take]
    refine ⟨by decide, by rw [List.length_take]; show _ + 4 * min d 2 < _; omega, fun j x hx => full.rd j x ?_⟩
    rw [List.getElem?_take] at hx
    split at hx
    · exact hx
    · cases hx
  have len : ([S.ix a, S.ix b].take d).length = d := by rw [List.length_take]; show min d 2 = d; omega
  have ha28 : ∀ x ∈ [S.ix a, S.ix b].take d, x < 2 ^ 28 := fun x hx => by
    have := List.mem_of_mem_take hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  have hll := hi2.addN (X := X) hargs ha28 (by omega) (by decide) (by rw [len]; omega)
  rw [len] at hll
  refine wp_retS (wp_call (hll.imp ?_ fun _ _ _ x => wp_throw x))
  rintro w' s3 ⟨hφ, o3, j, A, rfl, j26, hm, hF⟩
  have o3 : ∀ q, ¬ LlOwn q → s3.mem q = m2 q := o3
  have fr3 : ∀ x : W, x.toNat % 4 = 0 → (108447924224 ≤ x.toNat ∧ x.toNat < 115964116992) ∨ (300647841792 ≤ x.toNat ∧ x.toNat < 300647849984) → ld32 C s3.mem x = ld32 C s.mem x := fun x x4 hx => by
    have := align8_toNat x
    exact ld32_congr x4 ((o3 _ fun c => by have := llNum c; omega).trans (o2 _ (by omega)))
  obtain ⟨p0, p4, p8, p12⟩ := pcvA_nat (k := k) (by omega)
  have q0 := align8_toNat (pcvA k)
  have q4 := align8_toNat (pcvA k + 4)
  have q8 := align8_toNat (pcvA k + 8)
  have q12 := align8_toNat (pcvA k + 12)
  refine wp_ev (a := nw (S.ix ni)) ((fr3 (nmxA ni) (by omega) (by omega)).trans nn0) ?_
  obtain ⟨m4, c0, c1, c2, c3⟩ := st32_frame (C := C) (m := s3.mem) (a := pcvA k) (nw (S.ix ni)) (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m4) c0 ?_
  obtain ⟨m5, d0, d1, d2, d3⟩ := st32_frame (C := C) (m := m4) (a := pcvA k + 4) (nw j) (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m5) d0 ?_
  refine wp_ev (a := w) ((d2 (xiA xi) (by omega) (ne_of_toNat (by omega))).trans ((c2 (xiA xi) (by omega) (ne_of_toNat (by omega))).trans ((fr3 (xiA xi) (by omega) (by omega)).trans x1))) ?_
  obtain ⟨m6, e0, e1, e2, e3⟩ := st32_frame (C := C) (m := m5) (a := pcvA k + 8) w (by omega) (hA _ (by omega) (by omega) (by omega))
  refine wp_upd (m := m6) e0 ?_
  obtain ⟨m7, f0, f1, f2, f3⟩ := st32_frame (C := C) (m := m6) (a := pcvA k + 12) (nw d) (by omega) (hA _ (by omega) (by omega) (by omega))
  have hnm : A.name = R.f := hm.ext.name.trans h.name
  have ob : ∀ q : W, ¬ (300647841792 + 16 * k ≤ q.toNat ∧ q.toNat < 300647841792 + 16 * k + 16) → m7 q = s3.mem q := fun q hq => by
    rw [f3 q (ne_of_toNat (by omega)), e3 q (ne_of_toNat (by omega)), d3 q (ne_of_toNat (by omega)), c3 q (ne_of_toNat (by omega))]
  -- the state after the list
  have hB : Bs (R.nlw ({ P with fe := m2 }.add j (([S.ix a, S.ix b].take d).map fs.atoms.name) s3.mem).nm) S s3 slot B ({ P with fe := m2 }.add j (([S.ix a, S.ix b].take d).map fs.atoms.name) s3.mem) nn ty I { fs with atoms := A } NE NL et lt := by
    have o4 : ∀ q, ¬ LlOwn q → ¬ (132070244352 ≤ q.toNat ∧ q.toNat < 134217728000) → s3.mem q = s.mem q := fun q q1 q2 => (o3 q q1).trans (o2 q q2)
    have k1 : (68719483136 : W).toNat = 68719483136 := rfl
    have k3 : (68719483152 : W).toNat = 68719483152 := rfl
    obtain ⟨A', e, hM⟩ := h.tab
    refine ⟨hF, hnm, rfl, ⟨A', e, hM.frame hA fun q hq => o4 q (fun x => ?_) fun x => ?_⟩, fun i hi => ⟨?_, (h.ix i hi).2⟩, h.z, h.nd, h.inj, h.kn, (o4 _ (fun x => by have := llNum x; revert this; decide) (by decide)).trans h.w0,
      h.ex.congr (den_more hm.ext fun q q1 q2 => o4 q (fun x => by have := llNum x; omega) (by omega)) fun q hq => o4 q ?_ ?_, h.lv.congr hm.ext fun q hq => o4 q ?_ ?_,
      clsT_congr h.cls fun q q1 q2 => o4 q (fun x => by have := llNum x; omega) (by omega)⟩
    · have := llNum x
      rcases hq with hq | hq | hq | hq
      · omega
      · omega
      · have := ownN hq; omega
      · omega
    · rcases hq with hq | hq | hq | hq
      · omega
      · omega
      · have := ownN hq; omega
      · omega
    · have e := nmxA_nat (i := i) (by omega)
      exact (fr3 (nmxA i) (by omega) (by omega)).trans (h.ix i hi).1
    · intro x; have := llNum x; rcases hq with hq | rfl <;> omega
    · rcases hq with hq | rfl <;> omega
    · intro x; have := llNum x; rcases hq with hq | rfl <;> omega
    · rcases hq with hq | rfl <;> omega
  have hB' := hB.frame (s' := { s3 with mem := m7 }) (.refl _) (fun q hq => ob q fun x => hq (by unfold StW RkW; omega)) fun q hq => ob q (by omega)
  have hnames : ([S.ix a, S.ix b].take d).map fs.atoms.name = ([a, b].take d).map fun j => R.f (S.ix j) := by
    rw [h.name, show [S.ix a, S.ix b] = [a, b].map S.ix from rfl, ← List.map_take, List.map_map]; rfl
  have hden : ∀ w e, Den C s.mem fs.atoms B w e → Den C m7 A B w e := den_more hm.ext fun q q1 q2 => (ob q (by omega)).trans ((o3 q fun x => by have := llNum x; omega).trans (o2 q (by omega)))
  refine wp_upd (m := m7) f0 (wp_pure (hK _ { ({ P with fe := m2 } : SPar).add j (([S.ix a, S.ix b].take d).map fs.atoms.name) s3.mem with fe := m7 } { fs with atoms := A } ⟨hB', fun p ps q => Or.inl q, ⟨?_, ⟨j, ?_, by omega, Or.inr ⟨rfl, hnames.symm⟩⟩, ⟨w, ?_, hden _ _ x2⟩, ?_⟩, fun k' i ls t hk' hne hr => ?_, fun q hq => ?_, hφ, hm.ext, rfl⟩))
  · rw [f2 _ (by omega) (ne_of_toNat (by omega)), e2 _ (by omega) (ne_of_toNat (by omega)), d2 _ (by omega) (ne_of_toNat (by omega)), c1, lo _ nn1]
  · rw [f2 _ (by omega) (ne_of_toNat (by omega)), e2 _ (by omega) (ne_of_toNat (by omega)), d1, lo32_of (by rw [nw64 (by omega)]; omega)]
  · rw [f2 _ (by omega) (ne_of_toNat (by omega)), e1, lo32_of w32]
  · rw [f1, lo32_of (by rw [nw64 (by omega)]; omega), List.length_map]
    show _ = some (nw (List.take d [a, b]).length)
    rw [List.length_take]; show _ = some (nw (min d 2)); rw [Nat.min_eq_left hd]
  · obtain ⟨p0', p4', p8', p12'⟩ := pcvA_nat (k := k') (by omega)
    have same : ∀ x : W, x.toNat % 4 = 0 → 300647841792 + 16 * k' ≤ x.toNat → x.toNat < 300647841792 + 16 * k' + 16 → ld32 C m7 x = ld32 C s.mem x := fun x x4 x1 x2 => by
      have := align8_toNat x
      exact (ld32_congr x4 (ob _ (by omega))).trans (fr3 x x4 (by omega))
    obtain ⟨r1, ⟨q, r2, r3, r4⟩, ⟨w', r5, r6⟩, r7⟩ := hr
    exact ⟨(same _ (by omega) (by omega) (by omega)).trans r1, ⟨q, (same _ (by omega) (by omega) (by omega)).trans r2, r3, Or.inl r4⟩, ⟨w', (same _ (by omega) (by omega) (by omega)).trans r5, hden _ _ r6⟩, (same _ (by omega) (by omega) (by omega)).trans r7⟩
  · exact (ob q fun x => hq (.inr (.inr (by omega)))).trans ((o3 q fun x => hq (.inr (.inl x))).trans (o2 q fun x => hq (.inl x)))
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.pcv_put_wp
