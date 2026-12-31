import ConPanqueque.Lift.Checker.RdInv
import ConPanqueque.Lift.Checker.LnBv
import ConPanqueque.Lift.Checker.LnIe
import ConPanqueque.Lift.Checker.LnPi
import ConPanqueque.Lift.Checker.LnLet

/-!
# the expression lines in the loop

**`Nxt`**: the loop is right on every shorter rest of the input.  Each theorem: from there, a line.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend ConLeche.Json
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

/-- **The loop on what is left**: every shorter rest from which con-leche's parse has the result of this one. -/
def Nxt (R : RdC σ C X) (Q : W → St σ → Prop) (l : List UInt8) (st : StateD) (n : Nat) : Prop :=
  ∀ S' l' st' p' s' n', l'.length < l.length → n' ≠ 0 → p' ≠ 69793218560 → parseLines st' l' n' = parseLines st l n → RdE R S' l' st' p' s' → wp (goLine C p') Q X s'

variable {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p : W} {s s0 : St σ} {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL n : Nat} {Q : W → St σ → Prop}

theorem Nxt.go (h : Nxt R Q l st n) (hI : RdI R S l st p s slot B P nn ty I fs NE NL) (hn : n ≠ 0) {ln l' : List UInt8} (e : l = ln ++ 10 :: l') {r : LineRec} (hr : lineRecord ln = some r) (h10 : (10 : UInt8) ∉ ln) {st' : StateD} (ha : applyOk st r n = some st') {S' : Sm} {s' : St σ}
    (hs : RdE R S' l' st' (p + nw (ln.length + 1)) s') : wp (goLine C (p + nw (ln.length + 1))) Q X s' := by
  have hlen : l.length = ln.length + 1 + l'.length := by rw [e, List.length_append, List.length_cons]; omega
  have t1 := hI.txt.lo; have t2 := hI.txt.hi
  refine h S' l' st' _ s' (n + 1) (by omega) (Nat.succ_ne_zero _) (fun c => ?_) ?_ hs
  · have a := off_nat (p := p) (k := ln.length + 1) (by omega)
    rw [c, show (69793218560 : W).toNat = 69793218560 from rfl] at a; omega
  · rw [e, parseLines_nl h10 hr, ha]; rfl

/-- What is left behind a line is read to the same result. -/
theorem parse_step {ln l' : List UInt8} {st st' : StateD} {n : Nat} {r : LineRec} (hr : lineRecord ln = some r) (h10 : (10 : UInt8) ∉ ln) (ha : applyOk st r n = some st') : parseLines st' l' (n + 1) = parseLines st (ln ++ 10 :: l') n := by
  rw [parseLines_nl h10 hr, ha]; rfl

/-- The invariant is about the memory. -/
theorem RdI.at (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) : RdI R S l st p s0 slot B { P with fe := s0.mem } nn ty I fs NE NL := by
  refine ⟨h.inv.step (by rw [hf]; exact .refl _) (fun _ _ _ _ => .inl (by rw [hm])) (by rw [hm]; exact h.inv.fr), h.name, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hm]; exact h.kw, h.nl, by rw [hm]; exact h.hi, h.le, by rw [hm]; exact h.rl, by rw [hm]; exact h.kt, h.gd⟩
  · rw [hm]; exact h.nms
  · rw [hm]; exact h.ex
  · rw [hm]; exact h.lv
  · rw [hm]; exact h.cls
  · rw [hm]; exact h.txt
  · rw [hm]; exact h.z

/-- **A line that makes a node.** -/
theorem RdI.misc (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {ln : List UInt8} {r : ExprRec} {i : Nat} (hl : LnAt s.mem p ln (.expr i r)) (hi : s.mem 68719483136 = nw i) (i9 : i < 1000000000)
    {k : Nat} {a b1 c1 : W} {t : Expr} (hv : View fs.atoms (Den C s.mem fs.atoms B) (nw B) a b1 c1 k t) (hk : k ≤ 13) (hcn : Canon k b1 c1)
    (ha : a.toNat < 2 ^ 32) (hb : b1.toNat < 2 ^ 32) (hc : c1.toNat < 2 ^ 32) (hls : k = 3 → ∀ j, j < 2 ^ 32 → b1 = nw j → LvL fs.atoms j) (he : exprOf st.lk r = .ok t) (hfv : t.hasFvar = false) :
    wp (Nm.l_fe_misc C (p + nw (ln.length + 1)) (nw i) (nw k) a b1 c1) Q X s0 := by
  have h0 := h.at hm hf
  refine fe_misc_wp h0.inv (by rw [hm]; exact hv) hk hcn ha hb hc hls (by omega) fun s' hs => ?_
  obtain ⟨st', l', e, a1, a2⟩ := h0.expr (by rw [hm]; exact hl) (by rw [hm]; exact hi) i9 he hfv hs hn
  exact hN.go h hn e hl.rc hl.nl a1 a2

/-- An expression of the stream. -/
theorem RdI.exAt (h : RdI R S l st p s slot B P nn ty I fs NE NL) {i j : Nat} (hi : s.mem 68719483136 = nw i) (i9 : i < 1000000000) (hj : j < i) {w : W} (hw : ld32 C s.mem (108447924224 + nw j <<< (2 : Nat)) = some w) :
    ∃ e, Den C s.mem fs.atoms B w e ∧ e.hasFvar = false ∧ st.expr j = .ok e := by
  have lim := h.ex.lim
  obtain rfl : i = NE := nw_inj' (by omega) (by omega) (hi.symm.trans h.ex.cnt)
  obtain ⟨g, hg, h2⟩ := h.ex.ex
  obtain ⟨w', a1, a2, a3⟩ := h2 j hj
  obtain rfl : w = w' := Option.some.inj (hw.symm.trans a1)
  exact ⟨g j, a2, a3, by unfold StateD.expr; rw [hg.get? hj]; rfl⟩

/-- A name of the stream. -/
theorem RdI.nmAt (h : RdI R S l st p s slot B P nn ty I fs NE NL) {j : Nat} (hj : j < (s.mem 68719483144).toNat) {w : W} (hw : ld32 C s.mem (114890375168 + nw j <<< (2 : Nat)) = some w) :
    ∃ c, w = nw c ∧ c < S.nn ∧ c < 2 ^ 27 ∧ st.name j = .ok (fs.atoms.name c) := by
  obtain ⟨A, e, hM⟩ := h.nms.mem
  have n1 := hM.n1
  rw [hM.cnt, nw64 (by omega)] at hj
  obtain ⟨a1, a2⟩ := hM.rd j hj
  obtain rfl : w = _ := Option.some.inj (hw.symm.trans a1)
  exact ⟨S.ix j, rfl, a2, Nat.lt_of_lt_of_le a2 hM.tab.n1, by unfold StateD.name; rw [h.nms.st.get? hj, h.name]; rfl⟩

/-- A level of the stream. -/
theorem RdI.lvAt (h : RdI R S l st p s slot B P nn ty I fs NE NL) {j : Nat} (hj : j < (s.mem 68719483152).toNat) {w : W} (hw : ld32 C s.mem (112742891520 + nw j <<< (2 : Nat)) = some w) :
    ∃ d, w = nw d ∧ d < fs.atoms.nl ∧ st.level j = .ok (fs.atoms.lvl d) := by
  have n1 := h.lv.lim
  obtain ⟨g, d, h1, h2, -⟩ := h.lv.ex
  rw [h.lv.cnt, nw64 (by omega)] at hj
  obtain ⟨a1, a2, a3⟩ := h2 j hj
  obtain rfl : w = _ := Option.some.inj (hw.symm.trans a1)
  exact ⟨d j, rfl, a2, by unfold StateD.level; rw [h1.get? hj, a3]; rfl⟩

/-- A term's node has a small number, and is there. -/
theorem den_bd {m : W → W} {A : Atoms} {w : W} {e : Expr} (h : Den C m A B w e) (hB : B ≤ 2 ^ 31 + 2 ^ 27) : w.toNat < (nw B).toNat ∧ w.toNat < 2 ^ 32 := by
  obtain ⟨_, _, _, _, r, -⟩ := h.view
  have := r.bd
  rw [nw64 (by omega)]; exact ⟨this, by omega⟩

/-- `exprOf`, unfolded. -/
macro "exo" : tactic => `(tactic| simp only [exprOf, exprOfF, StateD.lk, Expr.mkBvar_eq, Expr.mkSort, Expr.mkConst, Expr.mkApp_eq, Expr.mkLam_eq, Expr.mkForallE_eq, Expr.mkLetE_eq, Expr.mkProj_eq, Expr.mkLit, pure, Except.pure])

/-- `fe_bvar`. -/
theorem RdI.bvar (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) (T0 : At (Bt s.mem p) [123, 34, 98, 118, 97, 114, 34, 58] 8) : wp (Nm.l_fe_bvar C p) Q X s0 := by
  obtain ⟨r1, r2, r3, -⟩ := h.txt.rd R.hA
  refine fe_bvar_wp R.hctx R.hA R.hP r1 r2 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) r3) (by rw [hm]; exact h.txt.z) (by rw [hm]; exact T0) fun s' m' f' ln i k hl hi i9 hk => ?_
  rw [hm] at hl hi
  exact h.misc hN hn (m'.trans hm) (f'.trans hf) hl hi i9 (k := 1) (t := .bvar k) (.bvar rfl (by omega)) (by decide) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ (by rw [nw64 (by omega)]; omega) (by decide) (by decide) (fun q => absurd q (by decide)) (by exo) rfl

/-- `fe_pi`. -/
theorem RdI.pi (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) : wp (Nm.l_fe_pi C p) Q X s0 := by
  obtain ⟨r1, r2, r3, -⟩ := h.txt.rd R.hA
  refine fe_pi_wp R.hctx R.hA R.hP r1 r2 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) r3) (by rw [hm]; exact h.txt.z) fun s' m' f' ln i x bi t b y z hl hi hb ht i9 hy hz => ?_
  rw [hm] at hl hi hy hz
  obtain ⟨F, d1, v1, e1⟩ := h.exAt hi i9 ht hy
  obtain ⟨E, d2, v2, e2⟩ := h.exAt hi i9 hb hz
  have h0 := h.at (m'.trans hm) (f'.trans hf)
  have mm := m'.trans hm
  refine bind_line h0.inv (k := 6) (.inr rfl) (by rw [mm]; exact d1) (by rw [mm]; exact d2) v1 v2 (by omega) fun s2 hs => ?_
  obtain ⟨st', l', e, a1, a2⟩ := h0.expr (r := .forallE x bi t b) (by rw [mm]; exact hl) (by rw [mm]; exact hi) i9 (by exo; simp only [e1, e2]; rfl) (by show (Expr.forallE F E).hasFvar = false; simp only [Expr.hasFvar, v1, v2, Bool.or_self]) hs hn
  exact hN.go h hn e hl.rc hl.nl a1 a2

/-- The application lines. -/
theorem RdI.app (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {ln : List UInt8} {i a f : Nat} (hl : LnAt s.mem p ln (.expr i (.app f a))) (hi : s.mem 68719483136 = nw i) (i9 : i < 1000000000)
    (ha : a < i) (hf' : f < i) {y z : W} (hy : ld32 C s.mem (108447924224 + nw f <<< (2 : Nat)) = some y) (hz : ld32 C s.mem (108447924224 + nw a <<< (2 : Nat)) = some z) : wp (Nm.l_fe_app C (p + nw (ln.length + 1)) y z (nw i)) Q X s0 := by
  obtain ⟨F, d1, v1, e1⟩ := h.exAt hi i9 hf' hy
  obtain ⟨E, d2, v2, e2⟩ := h.exAt hi i9 ha hz
  have h0 := h.at hm hf
  refine app_line h0.inv (by rw [hm]; exact d1) (by rw [hm]; exact d2) v1 v2 (by omega) fun s2 hs => ?_
  obtain ⟨st', l', e, a1, a2⟩ := h0.expr (r := .app f a) (by rw [hm]; exact hl) (by rw [hm]; exact hi) i9 (by exo; simp only [e1, e2]; rfl) (by simp only [Expr.hasFvar, v1, v2, Bool.or_self]) hs hn
  exact hN.go h hn e hl.rc hl.nl a1 a2

/-- `fe_let`. -/
theorem RdI.lets (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {d i : Nat} {Yi : List UInt8} (Ii : IntText Yi i) (vi : i < 1000000000) (hd : d ≤ 20) (T0 : At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d)
    (hi : s.mem 68719483136 = nw i) : wp (Nm.l_fe_let C p (p + nw d) (nw i)) Q X s0 := by
  obtain ⟨r1, r2, r3, -⟩ := h.txt.rd R.hA
  refine fe_let_wp R.hctx R.hA R.hP r1 r2 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) r3) (by rw [hm]; exact h.txt.z) Ii vi hd (by rw [hm]; exact T0) (by rw [hm]; exact hi) fun s' m' f' ln nd b x t v yt yv yb hl hb ht hv ht' hv' hb' => ?_
  rw [hm] at hl ht' hv' hb'
  obtain ⟨T, d1, v1, e1⟩ := h.exAt hi vi ht ht'
  obtain ⟨V, d2, v2, e2⟩ := h.exAt hi vi hv hv'
  obtain ⟨E, d3, v3, e3⟩ := h.exAt hi vi hb hb'
  have h0 := h.at (m'.trans hm) (f'.trans hf)
  refine let_line h0.inv (by rw [m', hm]; exact d1) (by rw [m', hm]; exact d2) (by rw [m', hm]; exact d3) v1 v2 v3 (by omega) fun s2 hs => ?_
  obtain ⟨st', l', e, a1, a2⟩ := h0.expr (r := .letE x t v b nd) (by rw [m', hm]; exact hl) (by rw [m', hm]; exact hi) vi (by exo; simp only [e1, e2, e3]; rfl) (by simp only [Expr.hasFvar, v1, v2, v3, Bool.or_self]) hs hn
  exact hN.go h hn e hl.rc hl.nl a1 a2

/-- `fe_proj`. -/
theorem RdI.proj (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {d i : Nat} {Yi : List UInt8} (Ii : IntText Yi i) (vi : i < 1000000000) (hd : d ≤ 20) (T0 : At (Bt s.mem p) ([123, 34, 105, 101, 34, 58] ++ Yi) d)
    (hi : s.mem 68719483136 = nw i) : wp (Nm.l_fe_proj C p (p + nw d) (nw i)) Q X s0 := by
  obtain ⟨r1, r2, r3, -⟩ := h.txt.rd R.hA
  refine fe_proj_wp R.hctx R.hA R.hP r1 r2 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) r3) (by rw [hm]; exact h.txt.z) Ii vi hd (by rw [hm]; exact T0) (by rw [hm]; exact hi) fun s' m' f' ln k x m yn yx hl hk9 hx hm' hn' hx' => ?_
  rw [hm] at hl hm' hn' hx'
  obtain ⟨E, d1, v1, e1⟩ := h.exAt hi vi hx hx'
  obtain ⟨c, rfl, -, c27, e2⟩ := h.nmAt hm' hn'
  obtain ⟨g1, g2⟩ := den_bd d1 h.inv.bnd.2
  have hk : k < 2 ^ 32 := by omega
  exact h.misc hN hn (m'.trans hm) (f'.trans hf) hl hi vi (k := 12) (t := .proj (fs.atoms.name c) k E) (.proj rfl rfl c27 hk g1 d1) (by decide) ⟨fun q => absurd q (by decide), fun _ _ q => absurd rfl q⟩ (by rw [nw64 (by omega)]; omega) g2 (by rw [nw64 (by omega)]; exact hk) (fun q => absurd q (by decide))
    (by exo; simp only [e1, e2]; rfl) (by simp only [Expr.hasFvar, v1])

/-- The small numbers are there. -/
theorem _root_.ConPanqueque.Lift.Front.FInv.nat {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp} {nnm : Nat} {env : Env} {S : SPar} {Lp : Nat → Nat} {Rl : Nat → W} {b : W} {g : State} {lz : List (Nat × Nat)} {c : Lsp}
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g lz c) {x : Nat} (hx : x < 2 ^ 32) : fs.atoms.litR 2 x ∧ fs.atoms.lit 2 x = .natVal x := by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  obtain ⟨_, _, _, _, _, _, _, _, -, -, L⟩ := hp0.evm.lvl.2.2
  exact ⟨(L.nat x).2 hx, L.natV x hx⟩

/-- A sort. -/
theorem RdI.sort (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {ln : List UInt8} {i u : Nat} (hl : LnAt s.mem p ln (.expr i (.sort u))) (hi : s.mem 68719483136 = nw i) (i9 : i < 1000000000)
    (hu : u < (s.mem 68719483152).toNat) {y : W} (hy : ld32 C s.mem (112742891520 + nw u <<< (2 : Nat)) = some y) : wp (Nm.l_fe_misc C (p + nw (ln.length + 1)) (nw i) 2 y 0 0) Q X s0 := by
  have q := Vals.ld32_lt (by have := lvxA_nat (i := u) (by have := h.lv.lim; rw [h.lv.cnt, nw64 (by omega)] at hu; omega); unfold lvxA at this; omega) hy
  obtain ⟨d, rfl, d1, d2⟩ := h.lvAt hu hy
  have hd : d < 2 ^ 32 := by
    obtain ⟨cells, hp0, -⟩ := h.inv.pre.far
    have := hp0.evm.lvl.1.lv.cap; omega
  exact h.misc hN hn hm hf hl hi i9 (k := 2) (t := .sort (fs.atoms.lvl d)) (.sort rfl hd d1) (by decide) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ q (by decide) (by decide) (fun q => absurd q (by decide)) (by exo; simp only [d2]; rfl) rfl

/-- A numeral below 10⁹. -/
theorem RdI.small (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hN : Nxt R Q l st n) (hn : n ≠ 0) (hm : s0.mem = s.mem) (hf : s0.ffi = s.ffi) {ln : List UInt8} {i v : Nat} (hl : LnAt s.mem p ln (.expr i (.natVal v))) (hi : s.mem 68719483136 = nw i) (i9 : i < 1000000000)
    (hv : v < 1000000000) : wp (Nm.l_fe_misc C (p + nw (ln.length + 1)) (nw i) 8 (nw v) 0 0) Q X s0 := by
  obtain ⟨a1, a2⟩ := h.inv.nat (x := v) (by omega)
  exact h.misc hN hn hm hf hl hi i9 (k := 8) (t := .lit (fs.atoms.lit 2 v)) (.lit rfl rfl (by decide) (by decide) (by omega) a1) (by decide) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ (by rw [nw64 (by omega)]; omega) (by decide) (by decide) (fun q => absurd q (by decide)) (by exo; rw [a2]) rfl

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.bvar
#print axioms ConPanqueque.Lift.Front.RdI.pi
#print axioms ConPanqueque.Lift.Front.RdI.app
#print axioms ConPanqueque.Lift.Front.RdI.lets
#print axioms ConPanqueque.Lift.Front.RdI.proj
#print axioms ConPanqueque.Lift.Front.RdI.sort
#print axioms ConPanqueque.Lift.Front.RdI.small
