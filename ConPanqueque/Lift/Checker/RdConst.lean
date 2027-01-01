import ConPanqueque.Lift.Checker.RdLit
import ConPanqueque.Lift.Checker.LnConst

/-!
# the constants' lines in the loop

**`RdI.const`**: `fe_const`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

theorem atRd {q : W} (h : AtA q) : ¬ RdA q ∧ ¬ (2 ^ 31 ≤ q.toNat ∧ q.toNat < 2 ^ 32) := by
  unfold RdA RdO
  rcases h with c | c
  · have := c.num; omega
  · have := c.num; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c : Lsp}

/-- **`ll_mk`** inside a line. -/
theorem FInv.llmk (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c) {p : W} {xs : List Nat} (hp : ArgsAt C s.mem p (xs.map nw)) (hxs : ∀ x ∈ xs, x < fs.atoms.nl ∧ x < 2 ^ 32) (hlen : xs.length < 2 ^ 28)
    (p1 : 94489280512 ≤ p.toNat) (p2 : p.toNat + 4 * xs.length ≤ 148176371712) :
    wp (Nm.l_ll_mk C p (nw xs.length) 0) (fun w s' => SameF s.ffi s'.ffi ∧ ∃ j a' ty', w = nw j ∧ j < 2 ^ 26 ∧ j < a'.nls ∧ a'.lvls j = xs.map fs.atoms.lvl ∧ a'.nl = fs.atoms.nl ∧ a'.lvl = fs.atoms.lvl ∧ fs.atoms.Ext a' ∧
      (∀ q, ¬ AtA q → s'.mem q = s.mem q) ∧ FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty' b s' I { fs with atoms := a' } g l c) X s := by
  refine (ll_at_wp hA.domL hX h.pre.rep h.drop hp hxs hlen p1 p2).imp ?_ fun _ _ _ x => x
  rintro w s' ⟨e1, j, a', e2, rfl, -, hx, hj, hR, o⟩
  obtain ⟨-, -, q3, q4, q5⟩ := putLvls_spec fs.atoms (xs.map fs.atoms.lvl)
  have hinj := putLvls_inj h.inj (xs.map fs.atoms.lvl)
  rw [e2] at q3 q4 q5 hinj
  obtain ⟨ty', st⟩ := h.pre.atoms' (envN_of hA) e1 hx hR o
  exact ⟨e1, j, a', ty', rfl, Nat.lt_of_lt_of_le hj (Reps_ls0 hR.1).1, hj, q3, q4, q5, hx, o, h.atoms (fs' := { fs with atoms := a' }) st.sf (fun q hq => o q (AreaGc.nat hq)) hx hinj rfl rfl rfl rfl rfl rfl rfl st.pre⟩
end

/-- **The list of a level alone** is kept. -/
theorem LvRd.lone {C : Ctx} {m m' : W → W} {A : Atoms} {N : Nat} {t : IdTable Level} (hA : DomAll C) (h : LvRd C m A N t) (n28 : A.nl ≤ 2 ^ 28) {u j d0 : Nat} (hu : u < N) (hj : j < A.nls) (j26 : j < 2 ^ 26)
    (h0 : ld32 C m (112742891520 + nw u <<< (2 : Nat)) = some (nw d0)) (d32 : d0 < 2 ^ 32) (hz : ¬ (d0 = 0 ∧ u ≠ 0)) (hl : A.lvls j = [A.lvl d0]) (hs : st32 C m (113816633344 + nw u <<< (2 : Nat)) (nw j + 1) = some m') : LvRd C m' A N t := by
  have hl' := h.lim
  have hN1 := ll1A_nat (i := u) (by omega)
  have ha := align8_toNat (ll1A u)
  have k0 : (68719483152 : W).toNat = 68719483152 := rfl
  obtain ⟨m2, e0, f1, f2, f3⟩ := st32_frame (C := C) (m := m) (a := ll1A u) (nw j + 1) (by omega) (hA _ (by rw [ha]; omega) (by omega) (by omega))
  obtain rfl : m2 = m' := Option.some.inj (e0.symm.trans hs)
  have ej : nw j + 1 = nw (j + 1) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nw64 (by omega), nw64 (by omega)]; show (j + 1) % 2 ^ 64 = j + 1; omega)
  refine ⟨(f3 _ (ne_of_toNat (by omega))).trans h.cnt, h.pos, hl', h.zero, fun i hi => ?_, h.up, fun i hi => ?_⟩
  · have e := lvxA_nat (i := i) (by omega)
    obtain ⟨d, a1, a2⟩ := h.rd i hi
    exact ⟨d, (f2 _ (by omega) (ne_of_toNat (by omega))).trans a1, a2⟩
  · by_cases c : i = u
    · subst c
      obtain ⟨d, a1, a2, a3⟩ := h.rd i hu
      obtain rfl : d = d0 := nw_inj' (by omega) (by omega) (Option.some.inj (a1.symm.trans h0))
      refine ⟨j + 1, by omega, f1.trans (congrArg some ((lo32_of (by rw [ej, nw64 (by omega)]; omega)).trans ej)), fun _ => ⟨hj, A.lvl d, ?_, by rw [Nat.add_sub_cancel]; exact hl⟩⟩
      rw [a3]; unfold LvE; exact ite_eq_right hz
    · have e := ll1A_nat (i := i) (by omega)
      obtain ⟨x, x0, x1, x2⟩ := h.one i hi
      exact ⟨x, x0, (f2 _ (by omega) (ne_of_toNat (by omega))).trans x1, x2⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s0 s' : St σ}
  {slot slot' : Nat → Nat → Nat} {B B' : Nat} {P P' : SPar} {nn nn' : Nat} {ty ty' : Gh} {I I' : IdMap} {fs fs' : State} {NE NL n : Nat} {Q : W → St σ → Prop}

/-- An entry of the names, in another memory. -/
theorem nmw_congr {m m' : W → W} {i : Nat} {y : W} (hi : i < 268435456) (o : ∀ q : W, 114890375168 ≤ q.toNat → q.toNat < 115964116992 → m' q = m q) (h : ld32 C m (114890375168 + nw i <<< (2 : Nat)) = some y) : ld32 C m' (114890375168 + nw i <<< (2 : Nat)) = some y := by
  have e := nmxA_nat (i := i) (by omega)
  have a := align8_toNat (nmxA i)
  exact (ld32_congr (a := nmxA i) (by omega) (o _ (by omega) (by omega))).trans h

theorem RdI.nmLt (h : RdI R S l st p s slot B P nn ty I fs NE NL) {m : Nat} (hm : m < (s.mem 68719483144).toNat) : m < 268435456 := by
  obtain ⟨A, e, hM⟩ := h.nms.mem
  have n1 := hM.n1
  rw [hM.cnt, nw64 (by omega)] at hm; omega

/-- The levels of a constant. -/
theorem RdI.lvs (h : RdI R S l st p s slot B P nn ty I fs NE NL) : ∀ {us : List Nat} {vs : List W}, LvV C s.mem us vs → (∀ u ∈ us, u < (s.mem 68719483152).toNat) →
    ∃ ds : List Nat, vs = ds.map nw ∧ (∀ d ∈ ds, d < fs.atoms.nl ∧ d < 2 ^ 32) ∧ us.mapM st.level = .ok (ds.map fs.atoms.lvl)
  | _, _, .nil, _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | _, _, .cons (u := u) (us := us) h1 h0 h2, hu => by
    obtain ⟨d, rfl, d1, d2⟩ := h.lvAt (hu u (.head _)) h1 h0
    obtain ⟨ds, rfl, e2, e3⟩ := h.lvs h2 fun u hu' => hu u (.tail _ hu')
    have := h.nl28
    refine ⟨d :: ds, rfl, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨d1, by omega⟩
      · exact e2 x hx
    · rw [List.mapM_cons, d2, e3]; rfl

/-- The constant's node, with the list `j`. -/
theorem RdI.cstF (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) {ln : List UInt8} {i m j : Nat} {us ds : List Nat} (hl : LnAt s.mem p ln (.expr i (.const m us))) (hi : Fre C s.mem i) (i9 : i < 1000000000)
    (hm : m < (s.mem 68719483144).toNat) {y : W} (hy : ld32 C s.mem (114890375168 + nw m <<< (2 : Nat)) = some y) (y0 : y ≠ 0) (hj : j < fs.atoms.nls) (hds : ∀ d ∈ ds, d < fs.atoms.nl) (hL : fs.atoms.lvls j = ds.map fs.atoms.lvl) (hus : us.mapM st.level = .ok (ds.map fs.atoms.lvl)) : CstF C Q X p ln i y (nw j) s := by
  have j26 : j < 2 ^ 26 := Nat.lt_of_lt_of_le hj (Reps_ls0 h.inv.pre.rep.1).1
  obtain ⟨c, rfl, -, c27, e⟩ := h.nmAt hm hy y0
  exact h.misc (s0 := s.dec) hN hn rfl rfl hl hi i9 (k := 3) (t := .const (fs.atoms.name c) (fs.atoms.lvls j)) (.const rfl rfl c27 (by omega) hj) (by decide) ⟨fun q => absurd q (by decide), fun _ _ _ => rfl⟩ (by rw [nw64 (by omega)]; omega) (by rw [nw64 (by omega)]; omega) (by decide)
    (fun _ j' h1 h2 => by obtain rfl := nw_inj' (by omega) (by omega) h2; exact ⟨ds, hds, hL⟩) (by rw [hL]; exo; simp only [e]; show (us.mapM st.level >>= _) = _; rw [hus]; rfl) rfl

set_option maxHeartbeats 1600000 in
/-- **`fe_const`.** -/
theorem RdI.const (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) : wp (Nm.l_fe_const C p) Q X s0 := by
  have h0 := h.at hm hf
  have ea : (136368357376 : W).toNat = 136368357376 := rfl
  have base : ∀ {s' : St σ} {ln : List UInt8} {i m : Nat} {y : W} {us : List Nat} {vs : List W}, CstL C p s0 s' ln i m y us vs →
      RdI R S l st p s' slot B { P with fe := s'.mem } nn ty I fs NE NL ∧ LnAt s'.mem p ln (.expr i (.const m us)) ∧ Fre C s'.mem i ∧ (m < (s'.mem 68719483144).toNat ∧ ld32 C s'.mem (114890375168 + nw m <<< (2 : Nat)) = some y ∧ y ≠ 0) ∧
      ∃ ds : List Nat, vs = ds.map nw ∧ (∀ d ∈ ds, d < fs.atoms.nl ∧ d < 2 ^ 32) ∧ us.mapM st.level = .ok (ds.map fs.atoms.lvl) := fun {s' ln i m y us vs} hc => by
    have o : ∀ q, RdA q → s'.mem q = s0.mem q := fun q hq => hc.out q fun c => by unfold RdA RdO at hq; unfold ArgR at c; omega
    exact ⟨h0.scratch hc.ffi fun q _ _ q3 => hc.out q q3, h0.ln o hc.ln, fre_congr hc.vi (fun q q1 q2 => o q (.inr (.inl (by omega)))) hc.hie, ⟨by rw [o _ (.inl (by unfold RdO; decide))]; exact hc.hm, nmw_congr (h0.nmLt hc.hm) (fun q q1 q2 => o q (.inl (by unfold RdO; omega))) hc.hy, hc.y0⟩, h0.lvs hc.lv fun u hu => (hc.hus u hu).1⟩
  -- a new list
  have mk : ∀ {s' : St σ} {ds : List Nat}, RdI R S l st p s' slot B { P with fe := s'.mem } nn ty I fs NE NL → ArgsAt C s'.mem 136368357376 (ds.map nw) → (∀ d ∈ ds, d < fs.atoms.nl ∧ d < 2 ^ 32) → ds.length < 1048576 →
      wp (Nm.l_ll_mk C 136368357376 (nw ds.length) 0) (fun w s2 => ∃ j a' ty', w = nw j ∧ j < 2 ^ 26 ∧ j < a'.nls ∧ a'.lvls j = ds.map a'.lvl ∧ a'.nl = fs.atoms.nl ∧ a'.lvl = fs.atoms.lvl ∧ (∀ q, RdA q → s2.mem q = s'.mem q) ∧
        RdI R S l st p s2 slot B { P with fe := s'.mem } nn ty' I { fs with atoms := a' } NE NL) X s'.dec := fun {s' ds} h1 ha hd hlen => by
    refine ((h1.at (s0 := s'.dec) rfl rfl).inv.llmk ha hd (by omega) (by omega) (by omega)).imp ?_ fun _ _ _ x => x
    rintro w s2 ⟨-, j, a', ty', rfl, j26, jn, jl, e1, e2, hx, o, hi⟩
    refine ⟨j, a', ty', rfl, j26, jn, by rw [jl, e2], e1, e2, fun q hq => o q fun c => (atRd c).1 hq, h1.move (s' := s2) (fun q hq => o q fun c => (atRd c).1 hq) hi hx (den_out hx fun q hq => o q fun c => (atRd c).2 hq)⟩
  obtain ⟨r1, r2, r3, r4⟩ := h.txt.rd R.hA
  refine fe_const_wp R.hctx R.hA R.hP r1 r2 r3 r4 R.hX h0.txt.z (fun s' ln i m y hc => ?_) (fun s' ln i m y u v x hc hx => ⟨fun x0 => ?_, fun x0 => ?_⟩) fun s' ln i m y us vs hc h2 => ?_ <;> clear r1 r2 r3 r4
  · obtain ⟨h1, hl, hi, ⟨m1, m2', m3⟩, ds, -, -, -⟩ := base hc
    have z := Reps_ls0 h1.inv.pre.rep.1
    obtain ⟨r, P0, -, -, hL, -⟩ := h1.inv.pre.rep.1.ls
    exact h1.cstF hN hn (j := 0) (ds := []) hl hi hc.vi m1 m2' m3 hL.pos (fun _ h => nomatch h) z.2 rfl
  · obtain ⟨h1, hl, hi, ⟨m1, m2', m3⟩, ds, e1, e2, e3⟩ := base hc
    obtain ⟨d, rfl⟩ : ∃ d, ds = [d] := by
      match ds, e1 with
      | [d], _ => exact ⟨d, rfl⟩
    obtain rfl : v = nw d := (List.cons.inj e1).1
    have lim := h1.lv.lim
    have hu : u < NL := by
      have := (hc.hus u (.head _)).1
      rwa [h0.lv.cnt, nw64 (by omega)] at this
    obtain ⟨x', x1, x2, x3⟩ := h1.lv.one u (by omega)
    obtain rfl : x = nw x' := Option.some.inj (hx.symm.trans x2)
    obtain ⟨x4, g, g1, x5⟩ := x3 fun c => x0 (by rw [c]; rfl)
    have x6 : x' ≠ 0 := fun c => x0 (by rw [c]; rfl)
    have hd0 := e2 d (.head _)
    have e4 : st.level u = .ok g := by unfold StateD.level; rw [g1]; rfl
    have e5 : g = fs.atoms.lvl d := by
      rw [List.mapM_cons, e4] at e3
      exact (List.cons.inj (Except.ok.inj e3)).1
    rw [show nw x' - 1 = nw (x' - 1) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, nw64 (by omega), nw64 (by omega), show (1 : W).toNat = 1 from rfl]; omega]
    exact h1.cstF hN hn (ds := [d]) hl hi hc.vi m1 m2' m3 x4 (fun y hy => (e2 y hy).1) (by rw [x5, e5]; rfl) e3
  · obtain ⟨h1, hl, hi, ⟨m1, m2', m3⟩, ds, e1, e2, e3⟩ := base hc
    obtain ⟨d, rfl⟩ : ∃ d, ds = [d] := by
      match ds, e1 with
      | [d], _ => exact ⟨d, rfl⟩
    refine (mk h1 (by rw [← e1]; exact hc.args) e2 (by show 1 < 1048576; decide)).imp ?_ fun _ _ _ x => x
    rintro w s2 ⟨j, a', ty', rfl, j26, jn, jl, j1, j2, o, h2⟩
    have lim := h1.lv.lim
    have hu : u < NL := by
      have := (hc.hus u (.head _)).1
      rwa [h0.lv.cnt, nw64 (by omega)] at this
    have hN1 := ll1A_nat (i := u) (by omega)
    have ha := align8_toNat (ll1A u)
    obtain ⟨m2, f0, f1, f2, f3⟩ := st32_frame (C := C) (m := s2.mem) (a := ll1A u) (nw j + 1) (by omega) (R.hA _ (by rw [ha]; omega) (by omega) (by omega))
    have o3 : ∀ q : W, ¬ (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) → m2 q = s2.mem q := fun q hq => f3 q (ne_of_toNat (by omega))
    have hd0 := e2 d (.head _)
    have eu : ld32 C s2.mem (112742891520 + nw u <<< (2 : Nat)) = some (nw d) := by
      have e := lvxA_nat (i := u) (by omega); have a := align8_toNat (lvxA u)
      have k : ld32 C s'.mem (lvxA u) = some (nw d) := by
        cases hc.lv with
        | cons q1 _ _ => exact (ld32_congr (by omega) (hc.out _ fun c => by unfold ArgR at c; omega)).trans (by rw [← (List.cons.inj e1).1]; exact q1)
      exact (ld32_congr (a := lvxA u) (by omega) (o _ (.inr (.inl (by omega))))).trans k
    have n28 : a'.nl ≤ 2 ^ 28 := h2.nl28
    have hz : ¬ (d = 0 ∧ u ≠ 0) := by
      cases hc.lv with
      | cons _ q2 _ => exact fun c => c.2 (q2 (by rw [(List.cons.inj e1).1, c.1]; rfl))
    have h3 : RdI R S l st p { s2 with mem := m2 } slot B { P with fe := m2 } nn ty' I { fs with atoms := a' } NE NL := h2.move' (fun q hq => o3 q fun c => by unfold RdO at hq; omega) (fun q hq => o3 q fun c => by
        rcases hq with hq | rfl
        · omega
        · revert c; decide)
      (h2.lv.lone R.hA n28 hu jn j26 eu hd0.2 hz jl f0) (h2.inv.prs (s' := { s2 with mem := m2 }) (.refl _) fun q hq => o3 q fun c => hq (by unfold Prs; omega)) (.refl _)
      fun w e hd => Nd.den_mem (fun q q1 q2 => o3 q (by omega)) hd
    have o4 : ∀ q, RdA q → ¬ (113816633344 ≤ q.toNat ∧ q.toNat < 114890375168) → m2 q = s'.mem q := fun q q1 q2 => (o3 q q2).trans (o q q1)
    refine ⟨m2, f0, h3.cstF hN hn (m := m) (us := [u]) (ds := [d]) ?_ ?_ hc.vi ?_ ?_ m3 jn (fun y hy => by show y < a'.nl; rw [j1]; exact (e2 y hy).1) jl (by rw [show ({ fs with atoms := a' } : State).atoms.lvl = fs.atoms.lvl from j2]; exact e3)⟩
    · have := h2.ln (s' := { s2 with mem := s2.mem }) (fun _ _ => rfl) (h1.ln o hl)
      refine { this with ats := fun i hi => ?_ }
      have q := this.ats i hi
      obtain ⟨l', el, -⟩ := h1.txt.line hl
      have t1 := h1.txt.lo; have t2 := h1.txt.hi
      rw [el] at t2
      simp only [List.length_append, List.length_cons, List.length_nil] at hi t2
      have e := off_nat (p := p) (k := 0 + i) (by omega)
      have a := align8_toNat (p + nw (0 + i))
      rw [← q]
      unfold Bt byt; rw [show ({ s2 with mem := m2 } : St σ).mem = m2 from rfl, o3 _ (by omega)]
    · exact fre_congr hc.vi (fun q q1 q2 => o4 q (.inr (.inl (by omega))) (by omega)) hi
    · show m < (m2 68719483144).toNat
      rw [o4 _ (.inl (by unfold RdO; decide)) (by decide)]; exact m1
    · exact nmw_congr (h1.nmLt m1) (fun q q1 q2 => o4 q (.inl (by unfold RdO; omega)) (by omega)) m2'
  · obtain ⟨h1, hl, hi, ⟨m1, m2', m3⟩, ds, rfl, e2, e3⟩ := base hc
    have hlen : ds.length = us.length := by have := hc.lv.len; rwa [List.length_map] at this
    rw [← hlen]
    refine (mk h1 hc.args e2 (by rw [hlen]; exact hc.len)).imp ?_ fun _ _ _ x => x
    rintro w s2 ⟨j, a', ty', rfl, j26, jn, jl, j1, j2, o, h2⟩
    refine h2.cstF hN hn (ds := ds) (h1.ln o hl) (fre_congr hc.vi (fun q q1 q2 => o q (.inr (.inl (by omega)))) hi) hc.vi (by rw [o _ (.inl (by unfold RdO; decide))]; exact m1) (nmw_congr (h1.nmLt m1) (fun q q1 q2 => o q (.inl (by unfold RdO; omega))) m2') m3 jn (fun y hy => by show y < a'.nl; rw [j1]; exact (e2 y hy).1) jl (by rw [show ({ fs with atoms := a' } : State).atoms.lvl = fs.atoms.lvl from j2]; exact e3)

end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.FInv.llmk
#print axioms ConPanqueque.Lift.Front.LvRd.lone
#print axioms ConPanqueque.Lift.Front.RdI.cstF
#print axioms ConPanqueque.Lift.Front.RdI.const
