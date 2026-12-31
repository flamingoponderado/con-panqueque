import ConPanqueque.Lift.Trial.InsRc
import ConPanqueque.NM.L2.InstallB

/-!
# Trial: `ind_inst_table`

**`inst_table_wp`**: a stored type former gets its projection table: the bodies go to the pool, the seven words and the flag to its row.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt RuleEnt absN CtOK CtOK' typeLeaf2 peelN sortOf NR RowOf RowG RowB RulesR kindOf)

variable {σ : Type}

theorem ld8_lt {C : Ctx} {m : W → W} {a w : W} (h : ld8 C m a = some w) : w.toNat < 256 := by
  rw [ld8_eq] at h
  split at h
  · rw [← Option.some.inj h, BitVec.toNat_ofNat]; omega
  · exact nomatch h

/-- The entry `E` with the table of the constructor `cc`. -/
def tabE (E : NM.L2.CEnt) (cc np : Nat) (bs : List Nat) : NM.L2.CEnt := { E with tbl := some (cc, np, bs.length, E.lps.length), bodies := bs }

/-- **The rows of the constants `D`**, with the tables `T` that are stored so far. -/
structure InsT (fs : State) (ct : CTab) (D : List (Nat × ConstantInfo)) (T : Nat → Option ProjTable) : Prop where
  row : ∀ x ∈ D, RowB fs.atoms fs.nodes x.2 (T x.1) (ct x.1)
  old : ∀ c, c ∉ D.map (·.1) → ct c = fs.ct c

theorem InsD.tables {fs : State} {ct : CTab} {D : List (Nat × ConstantInfo)} (h : InsD fs ct D) : InsT fs ct D fun _ => none := by
  refine ⟨fun x hx => ?_, h.old⟩
  have r := h.row x hx
  have t := r.tbl
  generalize ct x.1 = E at r t
  cases E
  simp only at t
  subst t
  exact ⟨r, trivial, fun _ e => (nomatch e), fun _ e => (nomatch e)⟩

theorem InsT.put {fs : State} {ct : CTab} {D : List (Nat × ConstantInfo)} {T : Nat → Option ProjTable} (h : InsT fs ct D T) {c cc np : Nat} {bs : List Nat} {t : ProjTable} (hc : c ∈ D.map (·.1)) (h1 : fs.atoms.name cc = t.ctor)
    (h2 : np = t.numParams) (h3 : bs.length = t.numFields) (h4 : (ct c).lps = t.levelParams) (h5 : bs.length = t.bodies.size) (h6 : ∀ (i : Nat) n, bs[i]? = some n → n < fs.nodes.size ∧ absN fs.atoms fs.nodes n = t.bodies.getD i default) :
    InsT fs (updN ct c (tabE (ct c) cc np bs)) D (updN T c (some t)) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · by_cases e : x.1 = c
    · have r := (h.row x hx).base
      rw [e] at r ⊢
      rw [updN_self, updN_self]
      refine ⟨⟨⟨r.kind, r.lps, r.nlps, r.ty, r.arity, r.res, rfl, r.defn⟩, r.ctor, r.recr, r.ind⟩, ⟨h1, h2, h3, by rw [← h4]⟩, fun t' e' => ?_, fun t' e' => ?_⟩
      · cases e'; exact ⟨h5, h6⟩
      · cases e'; exact h4
    · rw [updN_ne _ _ e, updN_ne _ _ e]; exact h.row x hx
  · rw [updN_ne _ _ fun (e : k = c) => hk (by rw [e]; exact hc)]; exact h.old k hk

/-- The flag byte with the bit of the table. -/
theorem fl16 {fl : W} (h : fl.toNat < 256) : (BitVec.ofNat 64 ((fl ||| 16).toNat % 256) : W) &&& 16 ≠ 0 ∧ (∀ k ∈ ([2, 4, 8] : List W), (BitVec.ofNat 64 ((fl ||| 16).toNat % 256) : W) &&& k = fl &&& k) := by
  have e1 : (fl ||| 16).toNat < 2 ^ 8 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (by omega) (by decide)
  have e : (BitVec.ofNat 64 ((fl ||| 16).toNat % 256) : W) = fl ||| 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; omega
  rw [e]
  refine ⟨fun h0 => ?_, fun k hk => ?_⟩
  · have := congrArg (·.getLsbD 4) h0
    simp at this
  · rw [BitVec.and_or_distrib_right]
    have : (16 : W) &&& k = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> decide
    rw [this]; exact BitVec.or_zero

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {S0 : SPar} {I : IdMap} {nn : Nat} {fs : State} {m0 : W → W} {φ : HolFfiState σ} {D : List (Nat × ConstantInfo)} {T : Nat → Option ProjTable} {s : St σ}

/-- **In the middle of the tables.** -/
def InsU (C : Ctx) (S0 : SPar) (I : IdMap) (nn : Nat) (fs : State) (m0 : W → W) (φ : HolFfiState σ) (D : List (Nat × ConstantInfo)) (T : Nat → Option ProjTable) (s : St σ) : Prop :=
  SameF φ s.ffi ∧ ∃ S Lp Rl a ct pb rb, InsM C S0 I nn fs m0 s.mem S Lp Rl a ct pb rb ∧ InsT fs ct D T

theorem InsQ.tables (h : InsQ C S0 I nn fs m0 φ D s) : InsU C S0 I nn fs m0 φ D (fun _ => none) s := by
  obtain ⟨h1, S, Lp, Rl, a, ct, pb, rb, h2, h3⟩ := h
  exact ⟨h1, S, Lp, Rl, a, ct, pb, rb, h2, h3.tables⟩

/-- **What the function reads**: the row `i` of the types, its constructor `j`, the bodies at `p`. -/
structure TbRd (C : Ctx) (I : IdMap) (nn : Nat) (m0 : W → W) (i c cc np : Nat) (p : W) (bs : List Nat) : Prop where
  lt : i < 2 ^ 20
  c27 : c < 2 ^ 27
  cc27 : cc < 2 ^ 27
  np32 : np < 2 ^ 32
  len : bs.length < 2 ^ 31
  r0 : ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 0) = some (nw c)
  rnp : ld64 C m0 292057776168 = some (nw np)
  rj : ∃ o j, o < 2 ^ 28 ∧ j < 2 ^ 20 ∧ ld32 C m0 (292058824704 + nw i <<< (6 : Nat) + 56) = some (nw o) ∧ ld32 C m0 (292326211584 + nw o <<< (2 : Nat)) = some (nw j) ∧
    ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + 8) = some (nw bs.length) ∧ ld32 C m0 (292066164736 + nw j <<< (6 : Nat) + 0) = some (nw cc)
  bd : ∀ (k : Nat) bn, bs[k]? = some bn → bn < nn ∧ (p + nw k <<< (2 : Nat)).toNat % 4 = 0 ∧ 171798691840 ≤ (p + nw k <<< (2 : Nat)).toNat ∧ ld32 C m0 (p + nw k <<< (2 : Nat)) = some (I.N bn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_inst_table`**: the former `c` gets its table. -/
theorem inst_table_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ e s, X (nm [69, 114, 114]) e s) (h : InsU C S0 I nn fs m0 φ D T s) (hnn : fs.nodes.size = nn)
    {i c cc np : Nat} {p : W} {bs : List Nat} (R : TbRd C I nn m0 i c cc np p bs) {cv : ConstantVal} {caps : IndCaps} (hcD : (c, .indInfo cv caps) ∈ D) (hTc : T c = none) (hnew : (fs.ct c).kind = 0) {t : ProjTable}
    (h1 : fs.atoms.name cc = t.ctor) (h2 : np = t.numParams) (h3 : bs.length = t.numFields) (h4 : cv.levelParams = t.levelParams) (h5 : bs.length = t.bodies.size)
    (h6 : ∀ (i : Nat) n, bs[i]? = some n → absN fs.atoms fs.nodes n = t.bodies.getD i default) :
    wp (Nm.l_ind_inst_table C (nw i) p) (fun _ s' => InsU C S0 I nn fs m0 φ D (updN T c (some t)) s') X s := by
  obtain ⟨hφ, S, Lp, Rl, a, ct, pb, rb, hM, hDD⟩ := h
  obtain ⟨o, j, o28, j20, q56, qj, qnf, qcc⟩ := R.rj
  have c27 := R.c27; have i20 := R.lt; have cc27 := R.cc27; have np32 := R.np32; have bl := R.len
  have pb2 := hM.pbl
  have rb2 := hM.rbl
  have r4 : ∀ {T : W} {x : Nat} {o : W}, 292058824704 ≤ T.toNat → T.toNat < 2 ^ 39 → x < 2 ^ 20 → o.toNat < 64 → o.toNat % 4 = 0 → T.toNat % 4 = 0 → (T + nw x <<< (6 : Nat) + o : W).toNat % 4 = 0 ∧ 171798691840 ≤ (T + nw x <<< (6 : Nat) + o : W).toNat := fun {T x o} a1 a2 a3 a4 a5 a6 => by
    have := rwN (T := T) (i := x) (by omega) a3 a4; omega
  have po := plB (o := o) (by omega)
  -- the row
  obtain ⟨w, w1, q⟩ := hM.ctt c c27
  have wlt := q.lt
  have ew : nw w.toNat = w := by simp [nw]
  generalize hx : w.toNat = x at wlt ew
  subst ew
  clear hx
  have rB := hDD.row _ hcD
  have hk4 : (ct c).kind = 4 := rB.base.kind
  have hlps : (ct c).lps = cv.levelParams := rB.base.lps
  have htn : (ct c).tbl = none := by
    have := rB.tbl
    rw [show T (c, ConstantInfo.indInfo cv caps).1 = none from hTc] at this
    cases e : (ct c).tbl with
    | none => rfl
    | some z => rw [show ct (c, ConstantInfo.indInfo cv caps).1 = ct c from rfl, e] at this; exact this.elim
  have hk0 : (ct c).kind ≠ 0 := by rw [hk4]; decide
  obtain ⟨w0, hPl⟩ := hM.pl c _ c27 hk0 w1
  have x0 : 0 < x := Nat.pos_of_ne_zero fun e => w0 (by rw [e]; rfl)
  have r0 := rowA_nat wlt
  have cj := cxC_nat c27
  have hcls := hM.cls c _ c27 hk0 hnew w1
  show wp (Nm.s_ind_inst_table C _ _).1 _ _ _
  dsimp only [Nm.s_ind_inst_table]
  have T1 : ∀ {o : W}, _ → _ → _ → _ := fun {o} => r4 (T := 292058824704) (x := i) (o := o) (by decide) (by decide) i20
  have T2 : ∀ {o : W}, _ → _ → _ → _ := fun {o} => r4 (T := 292066164736) (x := j) (o := o) (by decide) (by decide) j20
  refine wp_ev ((hM.far32 (T1 (by decide) (by decide) (by decide)).1 (T1 (by decide) (by decide) (by decide)).2).trans q56) (wp_ev ((hM.far32 (by omega) (by omega)).trans qj)
    (wp_ev ((hM.far32 (T2 (by decide) (by decide) (by decide)).1 (T2 (by decide) (by decide) (by decide)).2).trans qnf) (wp_retS ?_)))
  have hpp : ∀ (k : Nat) v, (bs.map I.N)[k]? = some v → ld32 C s.dec.mem (p + nw k <<< (2 : Nat)) = some v := fun k v hj => by
    rw [List.getElem?_map] at hj
    obtain ⟨pn, hj1, rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨-, z1, z2, z3⟩ := R.bd k pn hj1
    exact (hM.far32 z1 z2).trans z3
  have hsp : ∀ k, k < (bs.map I.N).length → (p + nw k <<< (2 : Nat)).toNat % 4 = 0 ∧ ¬ (103079215104 ≤ (p + nw k <<< (2 : Nat)).toNat ∧ (p + nw k <<< (2 : Nat)).toNat < 104152956928) := fun k hk => by
    rw [List.length_map] at hk
    obtain ⟨-, z1, z2, -⟩ := R.bd k bs[k] (List.getElem?_eq_getElem hk)
    exact ⟨z1, by omega⟩
  have hcx := cx_put_wp (s := s.dec) (ws := bs.map I.N) (pb := pb) (X := X) hA (fun s => hE _ s) hpp hsp hM.cxn pb2 (by rw [List.length_map]; omega)
  rw [List.length_map] at hcx
  refine wp_call (hcx.imp ?_ fun _ _ _ x => wp_throw x)
  rintro _ s2 ⟨rfl, g1, g2, m2, hw, e2⟩
  -- the memory after the pool
  have u0 : ∀ q : W, q.toNat ≠ 68719476816 → ¬ (103079215104 ≤ q.toNat ∧ q.toNat < 104152956928) → s2.mem q = s.mem q := fun q q1 q2 => by
    rw [e2, upd1_ne _ _ (ne_of_toNat q1)]; exact hw.out q q2
  have ul : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 104152956928 → ld32 C s2.mem b = ld32 C m2 b := fun b b1 b2 b3 => by
    refine ld32_congr b1 ?_
    have := align8_toNat b
    rw [e2]; exact upd1_ne _ _ (ne_of_toNat (by have e : (68719476816 : W).toNat = 68719476816 := rfl; omega))
  have cx2 : ld64 C s2.mem 68719476816 = some (nw (pb + bs.length)) := by rw [ld64_dom (hA _ (by decide) (by decide) (by decide)), e2, upd1_self]
  have far2 : ∀ b : W, b.toNat % 4 = 0 → 171798691840 ≤ b.toNat → ld32 C s2.mem b = ld32 C m0 b := fun b b1 b2 =>
    (ld32_congr b1 (u0 _ (by have := align8_toNat b; omega) (by have := align8_toNat b; omega))).trans (hM.far32 b1 b2)
  refine wp_ev ((far2 _ (T1 (by decide) (by decide) (by decide)).1 (T1 (by decide) (by decide) (by decide)).2).trans R.r0) (wp_popS ?_)
  have own2 : ld32 C s2.mem (cxC c) = some (nw x) := (ld32_congr (by omega) (u0 _ (by have := align8_toNat (cxC c); omega) (by have := align8_toNat (cxC c); omega))).trans w1
  refine wp_call ((c_row_wp hctx (s := s2.dec) (c := nw c) (w := nw x) own2 w0).imp (fun w' s4 ⟨e1, e3, e4⟩ => ?_) fun _ _ _ x => wp_throw x)
  have e1 : s4.mem = s2.mem := e1
  have e3 : s4.ffi = s2.ffi := e3
  obtain rfl : w' = rowA x := e4
  have fr : ∀ {m4 : W → W} {P}, RowWr C s2.mem m4 (rowA x) 128 P → ∀ b : W, b.toNat % 4 = 0 → 171798691840 ≤ b.toNat → ld32 C m4 b = ld32 C m0 b := fun R b b4 q1 =>
    have := align8_toNat b
    (ld32_congr b4 (R.out _ (by omega))).trans (far2 b b4 q1)
  have R0 : RowWr C s2.mem s4.mem (rowA x) 128 [] := by rw [e1]; exact .start
  refine wp_ev ((fr R0 _ (T2 (by decide) (by decide) (by decide)).1 (T2 (by decide) (by decide) (by decide)).2).trans qcc) ?_
  obtain ⟨m3, w3, R1⟩ := R0.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 80 (nw cc) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m3) w3 ?_
  refine wp_ev (((ld64_congr' (R1.out _ (by have e : (292057776168 : W).toNat = 292057776168 := rfl; omega))).trans ((ld64_congr' (u0 _ (by decide) (by decide))).trans (ld64_congr' (hM.far (by decide))))).trans R.rnp) ?_
  obtain ⟨m4, w4, R2⟩ := R1.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 84 (nw np) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m4) w4 ?_
  obtain ⟨m5, w5, R3⟩ := R2.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 88 (nw bs.length) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m5) w5 ?_
  have lpc := hM.lplt c c27
  have ra : ∀ {k : W}, k.toNat < 128 → (rowA x + k).toNat = 94489280512 + 128 * x + k.toNat := fun hk => rowA_add wlt hk
  have k32 : ∀ {m4 : W → W} {P}, RowWr C s2.mem m4 (rowA x) 128 P → ∀ k : W, k.toNat < 128 → k.toNat % 4 = 0 → (∀ y ∈ P, k.toNat ≠ y.1.toNat) → ld32 C m4 (rowA x + k) = ld32 C s.mem (rowA x + k) := fun R k k1 k2 k3 => by
    have a1 := ra k1; have a2 := align8_toNat (rowA x + k)
    refine (R.kp _ (by omega) fun y hy c => ?_).trans (ld32_congr (by omega) (u0 _ (by omega) (by omega)))
    have a3 := ra (R.rd y hy).2.2
    exact k3 y hy (by have := congrArg BitVec.toNat c; omega)
  refine wp_ev ((k32 R3 12 (by decide) (by decide) (by simp)).trans q.lps.1) ?_
  obtain ⟨m6, w6, R4⟩ := R3.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 92 (nw (Lp c)) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m6) w6 ?_
  obtain ⟨m7, w7, R5⟩ := R4.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 96 (nw bs.length) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m7) w7 ?_
  obtain ⟨m8, w8, R6⟩ := R5.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 100 (nw pb) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m8) w8 ?_
  -- the flag byte
  obtain ⟨fl, f1, f2, f3⟩ := q.flags
  have b8 : ∀ k : W, k.toNat < 8 → ld8 C m8 (rowA x + k) = ld8 C s.mem (rowA x + k) := fun k k1 => by
    have a1 := ra (k := k) (by omega); have a2 := align8_toNat (rowA x + k)
    refine (ld8_congr (R6.wd _ fun y hy c => ?_)).trans (ld8_congr (u0 _ (by omega) (by omega)))
    have a3 := ra (R6.rd y hy).2.2; have a4 := align8_toNat (rowA x + y.1)
    have a5 : 80 ≤ y.1.toNat := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    have := congrArg BitVec.toNat c; omega
  have fl8 : fl.toNat < 256 := ld8_lt f1
  refine wp_ev ((b8 1 (by decide)).trans f1) ?_
  have a1 := ra (k := 1) (by decide)
  have a2 := align8_toNat (rowA x + 1)
  rw [show (1 : W).toNat = 1 from rfl] at a1
  obtain ⟨m9, z1, z2, z3, z4, z5, -⟩ := st8_frame (C := C) (m := m8) (a := rowA x + 1) (fl ||| 16) (hA _ (by omega) (by omega) (by omega))
  obtain ⟨y1, y2⟩ := fl16 fl8
  refine wp_upd (m := m9) z1 (wp_pure ?_)
  generalize (BitVec.ofNat 64 ((fl ||| 16).toNat % 256) : W) = fl' at z2 y1 y2
  -- the memory at the end
  have v0 : ∀ q : W, ¬ (94489280512 + 128 * x ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * x + 128) → m9 q = s2.mem q := fun q hq => (z3 q (ne_of_toNat (by omega))).trans (R6.out q (by omega))
  have W32 : ∀ k : W, k.toNat < 128 → k.toNat % 4 = 0 → k.toNat ≠ 0 → ld32 C m9 (rowA x + k) = ld32 C m8 (rowA x + k) := fun k k1 k2 k3 => z5 _ (by have := ra k1; omega) (by have := ra k1; omega)
  have V32 : ∀ k : W, k.toNat < 80 ∨ k.toNat = 104 → k.toNat % 4 = 0 → k.toNat ≠ 0 → ld32 C m9 (rowA x + k) = ld32 C s.mem (rowA x + k) := fun k k1 k2 k3 =>
    (W32 k (by omega) k2 k3).trans (k32 R6 k (by omega) k2 fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · show k.toNat ≠ 100; omega
      · show k.toNat ≠ 96; omega
      · show k.toNat ≠ 92; omega
      · show k.toNat ≠ 88; omega
      · show k.toNat ≠ 84; omega
      · show k.toNat ≠ 80; omega)
  have N32 : ∀ y ∈ ([(100, nw pb), (96, nw bs.length), (92, nw (Lp c)), (88, nw bs.length), (84, nw np), (80, nw cc)] : List (W × W)), ld32 C m9 (rowA x + y.1) = some y.2 := fun y hy => by
    refine (W32 y.1 (R6.rd y hy).2.2 (R6.rd y hy).2.1 ?_).trans (R6.rd y hy).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have V8 : ∀ k : W, k.toNat < 8 → k.toNat ≠ 1 → ld8 C m9 (rowA x + k) = ld8 C s.mem (rowA x + k) := fun k k1 k2 => (z4 _ (ne_of_toNat (by have := ra (k := k) (by omega); omega))).trans (b8 k k1)
  have low : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 103079215104 + 4 * pb → ld32 C m9 b = ld32 C s.mem b := fun b b1 b2 b3 =>
    (ld32_congr b1 (v0 _ (by have := align8_toNat b; omega))).trans ((ul b b1 b2 (by omega)).trans (hw.low b b1 b2 b3))
  have z0 : ∀ q : W, q.toNat ≠ 68719476816 → ¬ (103079215104 ≤ q.toNat ∧ q.toNat < 104152956928) → ¬ (94489280512 + 128 * x ≤ q.toNat ∧ q.toNat < 94489280512 + 128 * x + 128) → m9 q = s.mem q := fun q q1 q2 q3 => (v0 q q3).trans (u0 q q1 q2)
  have hD := hA.domL
  have hPE : RowPl C m9 (Rl c) (nw x) (tabE (ct c) cc np bs) (pb + bs.length) := by
    refine ⟨fun _ off e o28 => ?_, fun _ off e o28 => ?_, fun e => ?_⟩
    · have := hPl.cts hk4 off ((V32 64 (.inl (by decide)) (by decide) (by decide)).symm.trans e) o28
      exact Nat.le_trans this (Nat.le_add_right _ _)
    · have := nw_inj (a := off) (b := pb) (by omega) (by omega) (Option.some.inj (e.symm.trans (N32 (100, nw pb) (by simp))))
      subst this; exact Nat.le_refl _
    · exact absurd (hk4.symm.trans e) (by decide)
  have hpb28 : pb + bs.length ≤ poolE (topP S) := by show _ ≤ (268435456 : W).toNat; rw [show (268435456 : W).toNat = 268435456 from rfl]; omega
  refine ⟨by show SameF φ s4.ffi; rw [e3, g2]; exact hφ, S, _, _, a, _, pb + bs.length, rb,
    hM.put hD (c := c) (i := x) (pl := Lp c) (r := Rl c) (E := tabE (ct c) cc np bs) (a' := a) (S' := S) (pb' := pb + bs.length) (rb' := rb) c27 hnew (.refl _) (RepsN.same hD hM.rep fun q hq => ?_) rfl (fun _ _ h => h) x0 wlt
      ((ld32_congr (by omega) (z0 _ (by have := align8_toNat (cxC c); omega) (by have := align8_toNat (cxC c); omega) (by have := align8_toNat (cxC c); omega))).trans w1) (fun c' c1 c2 => ?_) (fun q q1 _ => ?_) (fun q q1 q2 q3 => ?_) low (fun q q1 q2 => ?_)
      (hM.cin.keep (z0 _ (by decide) (by decide) (by have e : (68719476848 : W).toNat = 68719476848 := rfl; omega)) fun q q1 q2 => z0 q (by omega) (by omega) (by omega)) ?_ lpc hk0 ?_ ((V8 2 (by decide) (by decide)).trans hcls)
      (hM.ar c c27 hk0) (Nat.le_add_right _ _) (Nat.le_of_lt g1) ((ld64_congr' (v0 _ (by have e : (68719476816 : W).toNat = 68719476816 := rfl; omega))).trans cx2) (Nat.le_refl _) rb2
      ((ld64_congr' (z0 _ (by decide) (by decide) (by have e : (68719476824 : W).toNat = 68719476824 := rfl; omega))).trans hM.rln) (fun e => ?_),
    hDD.put (List.mem_map_of_mem (f := (·.1)) hcD) h1 h2 h3 (hlps.trans h4) h5 fun k n hk => ⟨by rw [hnn]; exact (R.bd k n hk).1, h6 k n hk⟩⟩
  · have := hq.imp LvA.num LtA.num; exact z0 q (by omega) (by omega) (by omega)
  · have d := cxC_nat c1
    have a3 := align8_toNat (cxC c')
    refine ⟨ld32_congr (by omega) (z0 _ (by omega) (by omega) (by omega)), fun j' j1 j2 e => ?_⟩
    subst e
    obtain ⟨_, -, -, -, inj⟩ := hM.cin
    exact c2 (inj c' c j' c1 c27 x0 wlt j2 w1)
  · unfold InsW at q1; exact z0 q (by omega) (by omega) (by omega)
  · exact z0 q (by omega) (by omega) q3
  · exact z0 q (by omega) (by omega) (by omega)
  · -- the row
    have h32 : ∀ {k : W} {v : W}, k.toNat < 80 ∨ k.toNat = 104 → k.toNat % 4 = 0 → k.toNat ≠ 0 → ld32 C s.mem (rowA x + k) = some v → ld32 C m9 (rowA x + k) = some v := fun a1 a2 a3 a4 => (V32 _ a1 a2 a3).trans a4
    have k0 := V8 0 (by decide) (by decide)
    rw [show rowA x + 0 = rowA x from BitVec.add_zero _] at k0
    obtain ⟨⟨fl2, i1, i2, i3⟩, i4, i5, i6, i7, i8, i9, i10⟩ := q.ind hk4
    obtain rfl : fl2 = fl := Option.some.inj (i1.symm.trans f1)
    have res1 : (ct c).res = none → ld32 C m9 (rowA x + 24) = some 4294967295 := fun e => h32 (.inl (by decide)) (by decide) (by decide) (i4 e)
    have res2 : ∀ rs, (ct c).res = some rs → ld32 C m9 (rowA x + 24) = some (nw rs) ∧ rs < 4294967295 ∧ rs < a.nl := fun rs e => ⟨h32 (.inl (by decide)) (by decide) (by decide) (i5 rs e).1, (i5 rs e).2⟩
    have ty1 : ld32 C m9 (rowA x + 4) = some (I.N (ct c).ty) := h32 (.inl (by decide)) (by decide) (by decide) i6
    have ne4 : ∀ {k : Nat}, k ≠ 4 → (tabE (ct c) cc np bs).kind = k → False := fun a1 a2 => a1 (a2.symm.trans hk4)
    exact {
      pool := (hPE).mono hpb28
      lt := q.lt
      kind := ⟨k0.trans q.kind.1, q.kind.2⟩
      flags := ⟨fl', z2, ⟨fun e => absurd e y1, fun e => nomatch e⟩, by rw [y2 8 (by simp)]; exact f3⟩
      arity := ⟨h32 (.inl (by decide)) (by decide) (by decide) q.arity.1, q.arity.2⟩
      nlps := ⟨h32 (.inl (by decide)) (by decide) (by decide) q.nlps.1, q.nlps.2⟩
      lps := ⟨h32 (.inl (by decide)) (by decide) (by decide) q.lps.1, q.lps.2⟩
      tbl := fun tc np' nf nl e => by
        cases (Option.some.inj e)
        exact ⟨cc27, np32, by omega, N32 (80, nw cc) (by simp), N32 (84, nw np) (by simp), N32 (88, nw bs.length) (by simp), Lp c, N32 (92, nw (Lp c)) (by simp), q.lps.2, rfl, rfl⟩
      val := fun e => (ne4 (by decide) e).elim
      ctor := fun e => (ne4 (by decide) e).elim
      ind := fun _ => ⟨⟨fl', z2, by rw [y2 4 (by simp)]; exact i2, by rw [y2 2 (by simp)]; exact i3⟩, res1, res2, ty1, i7, h32 (.inl (by decide)) (by decide) (by decide) i8, h32 (.inl (by decide)) (by decide) (by decide) i9, i10⟩
      gen := fun _ => ⟨res1, res2, ty1, i7⟩
      bod := fun _ => ⟨pb, N32 (96, nw bs.length) (by simp), N32 (100, nw pb) (by simp), g1, fun k bn hb => by
        have hb : bs[k]? = some bn := hb
        have hkl : k < bs.length := (List.getElem?_eq_some_iff.mp hb).1
        have ea := plA (j := pb + k) (by omega)
        exact ⟨(ld32_congr (by omega) (v0 _ (by have := align8_toNat (103079215104 + nw (pb + k) <<< (2 : Nat)); omega))).trans ((ul _ (by omega) (by omega) (by omega)).trans (hw.rd k (I.N bn) (by rw [List.getElem?_map, hb]; rfl))), (R.bd k bn hb).1⟩⟩
      recu := fun e => (ne4 (by decide) e).elim
      ctnf := fun e => (ne4 (by decide) e).elim
      dfn := fun e => (ne4 (by decide) e).elim
      cts := fun _ => by
        obtain ⟨off, o1, o2, o3, o4⟩ := q.cts hk4
        have := hPl.cts hk4 off o1 (by omega)
        refine ⟨off, h32 (.inl (by decide)) (by decide) (by decide) o1, h32 (.inl (by decide)) (by decide) (by decide) o2, o3, fun k j hj => ?_⟩
        have hkl : k < (ct c).cts.length := (List.getElem?_eq_some_iff.mp hj).1
        have ea := plA (j := off + k) (by omega)
        exact ⟨(low _ (by omega) (by omega) (by omega)).trans (o4 k j hj).1, (o4 k j hj).2⟩ }
  · exact hPE
  · exact absurd (hk4.symm.trans e) (by decide)
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.inst_table_wp
