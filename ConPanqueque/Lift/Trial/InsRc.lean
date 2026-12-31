import ConPanqueque.Lift.Trial.InsCt

/-!
# Trial: `ind_inst_rec`

**`inst_rec_wp`**: a recursor is stored, with its rules at the counter of the rules and the pins of nested rules in the pool.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt RuleEnt absN CtOK CtOK' typeLeaf2 peelN sortOf NR RowOf RowG RulesR kindOf)

variable {σ : Type}

theorem st32_l32 (C : Ctx) (m : W → W) {a : W} (v : W) (h : a.toNat % 4 = 0) : ConPanqueque.Lift.st32 C m a v = ConPanqueque.Lift.st32 C m a (lo32 v) := by
  have e : (lo32 v).toNat % 4294967296 = v.toNat % 4294967296 := by unfold lo32; rw [BitVec.toNat_ofNat]; omega
  rw [st32_eq C m v h, st32_eq C m (lo32 v) h]
  unfold setLo setHi; rw [e]

theorem lo32_nat (v : W) : lo32 v = nw (lo32 v).toNat := by simp [nw]
theorem lo32_lt' (v : W) : (lo32 v).toNat < 2 ^ 32 := by unfold lo32; rw [BitVec.toNat_ofNat]; omega

/-- The entry of a recursor. -/
def recE (lps : List Name) (nl ty ar : Nat) (res : Option Nat) (mi rp : Nat) (k : Bool) (ru : List RuleEnt) : NM.L2.CEnt :=
  { kind := 6, lps := lps, nlps := nl, ty := ty, arity := ar, res := res, mi := mi, rp := rp, isk := k, rules := ru }

/-- The words of a stored rule. -/
def ruP (bn : W) (off lead lv f : W) (re : RuleEnt) : List (W × W) := [(28, 0), (24, lead), (20, off), (16, lv), (12, f), (8, bn), (4, nw re.nfields), (0, nw re.ctor)]

theorem ruP_lt {bn off lead lv f : W} {re : RuleEnt} {y : W × W} (hy : y ∈ ruP bn off lead lv f re) : y.1.toNat < 32 ∧ y.1.toNat % 4 = 0 := by
  simp only [ruP, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)

/-- **The words of the recursor `x`** of the block, and of what was prepared for its rules. -/
structure RcRd (C : Ctx) (I : IdMap) (nn : Nat) (fs : State) (m0 : W → W) (x c tn np nmo nmi ni : Nat) (k : Bool) (xs : List Nat) (ru : List RuleEnt) (f : Nat) (ps : List Nat) (lv : W) : Prop where
  lt : x < 2 ^ 20
  r0 : ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 0) = some (nw c)
  r4 : ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 4) = some (I.N tn)
  r8 : ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 8) = some (nw np)
  r12 : ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 12) = some (nw nmo)
  r16 : ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 16) = some (nw nmi)
  r20 : ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 20) = some (nw ni)
  r28 : ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 28) = some (nw xs.length)
  r36 : ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 36) = some (nw ru.length)
  r48 : ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 48) = some (if k then 1 else 0)
  ps' : ∃ o, ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 24) = some (nw o) ∧ o + xs.length < 2 ^ 28 ∧ ArgsAt C m0 (292326211584 + nw o <<< (2 : Nat)) (xs.map nw)
  sm : np + nmo + nmi + ni < 2 ^ 32
  rl : ru.length < 2 ^ 21
  f1 : f ≤ 1
  p8 : ld64 C m0 (293936824320 + nw x <<< (6 : Nat) + 8) = some (nw f)
  p32 : ld64 C m0 (293936824320 + nw x <<< (6 : Nat) + 32) = some lv
  pin : f = 1 → ld64 C m0 (293936824320 + nw x <<< (6 : Nat) + 24) = some (nw ps.length) ∧ ps.length ≤ 2 ^ 30 ∧ (lo32 lv).toNat < fs.atoms.nls ∧
    ∃ pp, ld64 C m0 (293936824320 + nw x <<< (6 : Nat) + 16) = some pp ∧ ∀ (j : Nat) pn, ps[j]? = some pn → pn < nn ∧ (pp + nw j <<< (2 : Nat)).toNat % 4 = 0 ∧ 171798691840 ≤ (pp + nw j <<< (2 : Nat)).toNat ∧
      ld32 C m0 (pp + nw j <<< (2 : Nat)) = some (I.N pn)
  ru' : ∃ ro bs, ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + 32) = some (nw ro) ∧ ro + ru.length ≤ 2 ^ 20 ∧ ld64 C m0 (293936824320 + nw x <<< (6 : Nat)) = some bs ∧
    ∀ (j : Nat) re, ru[j]? = some re → ld32 C m0 (292074553344 + nw (ro + j) <<< (4 : Nat)) = some (nw re.ctor) ∧ ld32 C m0 (292074553344 + nw (ro + j) <<< (4 : Nat) + 4) = some (nw re.nfields) ∧
      re.ctor < 2 ^ 27 ∧ re.nfields < 2 ^ 32 ∧ re.body < nn ∧ (bs + nw j <<< (2 : Nat)).toNat % 4 = 0 ∧ 171798691840 ≤ (bs + nw j <<< (2 : Nat)).toNat ∧ ld32 C m0 (bs + nw j <<< (2 : Nat)) = some (I.N re.body) ∧
      re.fire = f ∧ re.lvls = (lo32 lv).toNat ∧ (f = 1 → re.pins = ps)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {S0 : SPar} {I : IdMap} {nn : Nat} {fs : State} {m0 : W → W} {φ : HolFfiState σ} {D : List (Nat × ConstantInfo)} {s : St σ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **`ind_inst_rec`**: the recursor of the row `x` is stored. -/
theorem inst_rec_wp (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) (hE : ∀ e s, X (nm [69, 114, 114]) e s) (h : InsQ C S0 I nn fs m0 φ D s) (hF : InsF C I nn fs m0 φ)
    {x c tn np nmo nmi ni : Nat} {k : Bool} {xs : List Nat} {ru : List RuleEnt} {f : Nat} {ps : List Nat} {lv : W} (R : RcRd C I nn fs m0 x c tn np nmo nmi ni k xs ru f ps lv) {cv : ConstantVal} {rules : List RecRule}
    (hN : NewC fs nn c tn xs (.recInfo cv (np + nmo + nmi + ni) (np + nmo + nmi) k rules)) (hcD : c ∉ D.map (·.1)) (hru : RulesR fs.atoms fs.nodes (np + nmo + nmi) ru rules) :
    wp (Nm.l_ind_inst_rec C (nw x)) (fun _ s' => InsQ C S0 I nn fs m0 φ (D ++ [(c, .recInfo cv (np + nmo + nmi + ni) (np + nmo + nmi) k rules)]) s') X s := by
  obtain ⟨hφ, S, Lp, Rl, a, ct, pb, rb, hM, hDD⟩ := h
  have hnm : a.name = fs.atoms.name := hM.more.ext.name
  obtain ⟨op, q24, qo, qa⟩ := R.ps'
  obtain ⟨ro, bs, u32, uo, ubs, hr⟩ := R.ru'
  have x20 := R.lt; have rl21 := R.rl; have sm := R.sm; have fle := R.f1
  have jt4 : ∀ {o : W}, o.toNat < 64 → o.toNat % 4 = 0 → (292059873280 + nw x <<< (6 : Nat) + o : W).toNat % 4 = 0 ∧ 171798691840 ≤ (292059873280 + nw x <<< (6 : Nat) + o : W).toNat := fun {o} h1 h2 => by
    have := rwN (T := 292059873280) (by decide) x20 h1; rw [show (292059873280 : W).toNat = 292059873280 from rfl] at this; omega
  have pt4 : ∀ {o : W}, o.toNat < 64 → 171798691840 ≤ (293936824320 + nw x <<< (6 : Nat) + o : W).toNat := fun {o} h1 => by
    have := rwN (T := 293936824320) (by decide) x20 h1; rw [show (293936824320 : W).toNat = 293936824320 from rfl] at this; omega
  have pt0 : 171798691840 ≤ (293936824320 + nw x <<< (6 : Nat) : W).toNat := by have := pt4 (o := 0) (by decide); rwa [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at this
  have rj : ∀ {o : W}, o.toNat < 64 → o.toNat % 4 = 0 → ld32 C s.mem (292059873280 + nw x <<< (6 : Nat) + o) = ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + o) := fun {o} a1 a2 => hM.far32 (jt4 a1 a2).1 (jt4 a1 a2).2
  have rb2 := hM.rbl
  have pb2 := hM.pbl
  show wp (Nm.s_ind_inst_rec C _).1 _ _ _
  dsimp only [Nm.s_ind_inst_rec]
  refine wp_ev ((rj (by decide) (by decide)).trans R.r0) (wp_ev ((rj (by decide) (by decide)).trans R.r36) (wp_ev hM.rln (wp_ite (fun _ => wp_throw (hE _ _)) fun hcap => ?_)))
  rw [nwA] at hcap
  have hcap : rb + ru.length < 2 ^ 25 := by
    refine Nat.lt_of_not_le fun q => hcap ?_
    rw [BitVec.le_def, nw_toNat (by omega)]; exact q
  refine wp_ev ((rj (by decide) (by decide)).trans R.r48) (wp_ev ((rj (by decide) (by decide)).trans R.r4) (wp_ev ((rj (by decide) (by decide)).trans q24) (wp_ev ((rj (by decide) (by decide)).trans R.r28) (wp_retS ?_))))
  have po := plB (o := op) (by omega)
  have fl1 : ((if k then 1 else 0 : W) <<< (3 : Nat)).toNat < 256 ∧ (if k then 1 else 0 : W) <<< (3 : Nat) &&& 16 = 0 ∧ ((if k then 1 else 0 : W) <<< (3 : Nat) &&& 8 = 0 ↔ k = false) := by cases k <;> decide
  refine wp_seqI (fun vs s' => vs = [nw rb, nw ru.length, nw c, nw x] ∧ SameF φ s'.ffi ∧ ∃ i pl k' n a', InstQ C S { fs with atoms := a } I s.mem c 6 ((if k then 1 else 0 : W) <<< (3 : Nat)) 0 tn xs i pl k' n a' s'.mem)
    (wp_call ((InsM.fe_inst (s := s.dec) (kd := 6) (fl := (if k then 1 else 0 : W) <<< (3 : Nat)) hA hE hM hF hφ hN.lt (by decide) fl1.1 hN.tnl (qa.mvF (by omega) (by rw [List.length_map]; omega) fun q hq => hM.far hq) hN.xs28 hN.len (by omega) (by omega)).imp ?_ fun _ _ _ x => wp_throw x)) ?_
  · rintro _ s' q; exact wp_pure (X := X) ⟨rfl, q⟩
  rintro _ s1 ⟨rfl, f1, i, pl, k', n, a', hq⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have iB := hq.lt
  have i0 := rowA_nat iB
  have ff : ∀ q : W, 171798691840 ≤ q.toNat → s1.mem q = m0 q := fun q q1 =>
    (hq.out q (by omega) (by omega) (by omega) (fun x => by have := llnm x; omega) (by omega)).trans (hM.far q1)
  have cg : ∀ q : W, q.toNat = 68719476816 ∨ q.toNat = 68719476824 → s1.mem q = s.mem q := fun q q1 => hq.out q (by omega) (by omega) (by omega) (fun x => by have := llnm x; omega) (by omega)
  have cx1 : ld64 C s1.mem 68719476816 = some (nw pb) := (ld64_congr' (cg _ (.inl rfl))).trans hM.cxn
  have rl1 : ld64 C s1.mem 68719476824 = some (nw rb) := (ld64_congr' (cg _ (.inr rfl))).trans hM.rln
  obtain ⟨lead, p24⟩ : ∃ v, ld64 C m0 (293936824320 + nw x <<< (6 : Nat) + 24) = some v := by
    have e := rwN (T := 293936824320) (by decide) x20 (o := 24) (by decide)
    rw [show (293936824320 : W).toNat = 293936824320 from rfl, show (24 : W).toNat = 24 from rfl] at e
    exact ⟨_, ld64_dom (hA _ (by omega) (by omega) (by omega))⟩
  refine wp_ev ((ld64_congr' (ff _ pt0)).trans ubs) (wp_ev ((ld64_congr' (ff _ (pt4 (by decide)))).trans R.p8) (wp_ev ((ld64_congr' (ff _ (pt4 (by decide)))).trans p24) (wp_ev ((ld64_congr' (ff _ (pt4 (by decide)))).trans R.p32) (wp_popS ?_))))
  -- the pins
  refine wp_seqI (fun vs s' => s'.ffi = s1.ffi ∧ ∃ off pb', vs = [nw off, lv, lead, nw f, bs, nw rb, nw ru.length, nw c, nw x] ∧ pb ≤ pb' ∧ pb' ≤ 2 ^ 28 ∧ off < 2 ^ 32 ∧ ld64 C s'.mem 68719476816 = some (nw pb') ∧
      (∀ q : W, q.toNat ≠ 68719476816 → ¬ (103079215104 ≤ q.toNat ∧ q.toNat < 104152956928) → s'.mem q = s1.mem q) ∧
      (∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 103079215104 + 4 * pb → ld32 C s'.mem b = ld32 C s1.mem b) ∧
      (f = 1 → lead = nw ps.length ∧ off + ps.length = pb' ∧ pb' < 2 ^ 28 ∧ ∀ (j : Nat) pn, ps[j]? = some pn → ld32 C s'.mem (103079215104 + nw (off + j) <<< (2 : Nat)) = some (I.N pn) ∧ pn < nn)) ?_ ?_
  · refine wp_ite (fun q => ?_) fun q => ?_
    · have f0 : f = 0 := nw_inj (a := f) (b := 0) (by omega) (by decide) q
      exact wp_pure (X := X) ⟨rfl, 0, pb, rfl, Nat.le_refl _, pb2, by decide, cx1, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun e => by omega⟩
    · have f1' : f = 1 := by
        have : f ≠ 0 := fun e => q (by rw [e]; rfl)
        omega
      obtain ⟨g24, gl, -, pp, g16, gp⟩ := R.pin f1'
      obtain rfl : lead = nw ps.length := Option.some.inj (p24.symm.trans g24)
      refine wp_ev ((ld64_congr' (ff _ (pt4 (by decide)))).trans g16) ?_
      have hpp : ∀ (j : Nat) v, (ps.map I.N)[j]? = some v → ld32 C s1.dec.mem (pp + nw j <<< (2 : Nat)) = some v := fun j v hj => by
        rw [List.getElem?_map] at hj
        obtain ⟨pn, hj1, rfl⟩ := Option.map_eq_some_iff.1 hj
        obtain ⟨-, z1, z2, z3⟩ := gp j pn hj1
        exact (ld32_congr z1 (ff _ (by have := align8_toNat (pp + nw j <<< (2 : Nat)); omega))).trans z3
      have hsp : ∀ j, j < (ps.map I.N).length → (pp + nw j <<< (2 : Nat)).toNat % 4 = 0 ∧ ¬ (103079215104 ≤ (pp + nw j <<< (2 : Nat)).toNat ∧ (pp + nw j <<< (2 : Nat)).toNat < 104152956928) := fun j hj => by
        rw [List.length_map] at hj
        obtain ⟨-, z1, z2, -⟩ := gp j ps[j] (List.getElem?_eq_getElem hj)
        exact ⟨z1, by omega⟩
      have hcx := cx_put_wp (s := s1.dec) (ws := ps.map I.N) (pb := pb) (X := X) hA (fun s => hE _ s) hpp hsp cx1 pb2 (by rw [List.length_map]; omega)
      rw [List.length_map] at hcx
      refine wp_call (hcx.imp ?_ fun _ _ _ x => wp_throw x)
      · rintro _ s2 ⟨rfl, g1, g2, m2, hw, e2⟩
        refine wp_pure (X := X) ⟨g2, pb, pb + ps.length, rfl, Nat.le_add_right _ _, Nat.le_of_lt g1, by omega, by rw [ld64_dom (hA _ (by decide) (by decide) (by decide)), e2, upd1_self], fun q q1 q2 => ?_, fun b b1 b2 b3 => ?_, fun _ => ⟨rfl, rfl, g1, fun j pn hj => ?_⟩⟩
        · rw [e2, upd1_ne _ _ (ne_of_toNat q1)]; exact hw.out q q2
        · refine Eq.trans (ld32_congr b1 ?_) (hw.low b b1 b2 b3)
          have := align8_toNat b
          rw [e2]; exact upd1_ne _ _ (ne_of_toNat (by have e : (68719476816 : W).toNat = 68719476816 := rfl; omega))
        · have jl := (List.getElem?_eq_some_iff.1 hj).1
          have e := plA (j := pb + j) (by omega)
          refine ⟨Eq.trans (ld32_congr (by omega) ?_) (hw.rd j (I.N pn) (by rw [List.getElem?_map, hj]; rfl)), (gp j pn hj).1⟩
          have := align8_toNat (103079215104 + nw (pb + j) <<< (2 : Nat))
          rw [e2]; exact upd1_ne _ _ (ne_of_toNat (by have e : (68719476816 : W).toNat = 68719476816 := rfl; omega))
  rintro _ s2 ⟨f2, off, pb', rfl, pb1, pb3, off32, cx2, o2, l2, hpin⟩
  have ff2 : ∀ q : W, 171798691840 ≤ q.toNat → s2.mem q = m0 q := fun q q1 => (o2 q (by omega) (by omega)).trans (ff q q1)
  -- the rules
  have ra : ∀ {j : Nat} {o : W}, j ≤ ru.length → rb + j < 2 ^ 25 → o.toNat < 32 → (104152956928 + nw (rb + j) <<< (5 : Nat) + o : W).toNat = 104152956928 + 32 * (rb + j) + o.toNat := fun {j o} _ h2 h3 => by
    have := rlA (r := nw (rb + j)) (k := o) (by rw [nw_toNat (by omega)]; exact h2) h3; rwa [nw_toNat (by omega)] at this
  have ra0 : ∀ {j : Nat}, j ≤ ru.length → rb + j < 2 ^ 25 → (104152956928 + nw (rb + j) <<< (5 : Nat) : W).toNat = 104152956928 + 32 * (rb + j) := fun {j} h1 h2 => by
    have := ra (o := 0) h1 h2 (by decide); rwa [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at this
  refine wp_seqI (fun vs s' => vs = [nw off, lv, lead, nw f, bs, nw rb, nw ru.length, nw c, nw x] ∧ s'.ffi = s1.ffi ∧ (∀ q : W, ¬ (104152956928 + 32 * rb ≤ q.toNat ∧ q.toNat < 104152956928 + 32 * (rb + ru.length)) → s'.mem q = s2.mem q) ∧
      ∀ (j : Nat) re, ru[j]? = some re → ∀ y ∈ ruP (I.N re.body) (nw off) (lo32 lead) (lo32 lv) (nw f) re, ld32 C s'.mem (104152956928 + nw (rb + j) <<< (5 : Nat) + y.1) = some y.2) (wp_popS ?_) ?_
  · refine wp_while (fun vs s' => ∃ t, t ≤ ru.length ∧ vs = [nw t, nw off, lv, lead, nw f, bs, nw rb, nw ru.length, nw c, nw x] ∧ s'.ffi = s1.ffi ∧ (∀ q : W, ¬ (104152956928 + 32 * rb ≤ q.toNat ∧ q.toNat < 104152956928 + 32 * (rb + t)) → s'.mem q = s2.mem q) ∧
      ∀ (j : Nat) re, j < t → ru[j]? = some re → ∀ y ∈ ruP (I.N re.body) (nw off) (lo32 lead) (lo32 lv) (nw f) re, ld32 C s'.mem (104152956928 + nw (rb + j) <<< (5 : Nat) + y.1) = some y.2) ?_
      ⟨0, Nat.zero_le _, rfl, f2, fun _ _ => rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
    rintro vs s3 ⟨t, htl, rfl, f3, o3, hw⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ t < ru.length := fun x => by rw [ite_eq_left ((nw_ltI (by omega) (by omega)).2 x)] at q; exact absurd q (by decide)
      obtain rfl : t = ru.length := by omega
      exact ⟨rfl, f3, o3, fun j re hj => hw j re (List.getElem?_eq_some_iff.1 hj).1 hj⟩
    have tl : t < ru.length := Classical.byContradiction fun x => q (by rw [ite_eq_right fun y => x ((nw_ltI (by omega) (by omega)).1 y)])
    have hre : ru[t]? = some ru[t] := List.getElem?_eq_getElem tl
    generalize ru[t] = re at hre
    obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -, -, -⟩ := hr t re hre
    have a0 := ra0 (j := t) (by omega) (by omega)
    have ua : ∀ {o : W}, o.toNat < 16 → (292074553344 + nw (ro + t) <<< (4 : Nat) + o : W).toNat = 292074553344 + 16 * (ro + t) + o.toNat := fun {o} h => ru_at (by omega) h
    have ua0 : (292074553344 + nw (ro + t) <<< (4 : Nat) : W).toNat = 292074553344 + 16 * (ro + t) := by have := ua (o := 0) (by decide); rwa [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at this
    have ua4 : (292074553344 + nw (ro + t) <<< (4 : Nat) + 4 : W).toNat = 292074553344 + 16 * (ro + t) + 4 := ua (by decide)
    simp only [nwA]
    have ff3 : ∀ {m4 : W → W} {P}, RowWr C s3.mem m4 (104152956928 + nw (rb + t) <<< (5 : Nat)) 32 P → ∀ b : W, b.toNat % 4 = 0 → 171798691840 ≤ b.toNat → ld32 C m4 b = ld32 C m0 b := fun R b b4 q1 =>
      have := align8_toNat b
      ld32_congr b4 ((R.out _ (by omega)).trans ((o3 _ (by omega)).trans (ff2 _ (by omega))))
    have W0 : RowWr C s3.mem s3.mem (104152956928 + nw (rb + t) <<< (5 : Nat)) 32 [] := .start
    refine wp_ev ((ff3 W0 _ (jt4 (by decide) (by decide)).1 (jt4 (by decide) (by decide)).2).trans u32) ?_
    simp only [nwA]
    refine wp_ev ((ff3 W0 _ (by omega) (by omega)).trans z1) ?_
    obtain ⟨m1, w1, W1⟩ := W0.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 0 (nw re.ctor) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
    rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at w1
    refine wp_upd (m := m1) w1 (wp_ev ((ff3 W1 _ (by omega) (by omega)).trans z2) ?_)
    obtain ⟨m2, w2, W2⟩ := W1.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 4 (nw re.nfields) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
    refine wp_upd (m := m2) w2 (wp_ev ((ff3 W2 _ z6 z7).trans z8) ?_)
    obtain ⟨m3, w3, W3⟩ := W2.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 8 (I.N re.body) (by decide) (by decide) (hF.hi _ z5) (by simp)
    refine wp_upd (m := m3) w3 ?_
    obtain ⟨m4, w4, W4⟩ := W3.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 12 (nw f) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
    refine wp_upd (m := m4) w4 ?_
    obtain ⟨m5, w5, W5⟩ := W4.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 16 (lo32 lv) (by decide) (by decide) (lo32_lt' _) (by simp)
    have e16 := ra (j := t) (o := 16) (by omega) (by omega) (by decide)
    have e24 := ra (j := t) (o := 24) (by omega) (by omega) (by decide)
    refine wp_upd (m := m5) ((st32_l32 C _ lv (by rw [e16]; show (_ + 16) % 4 = 0; omega)).trans w5) ?_
    obtain ⟨m6, w6, W6⟩ := W5.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 20 (nw off) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
    refine wp_upd (m := m6) w6 ?_
    obtain ⟨m7, w7, W7⟩ := W6.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 24 (lo32 lead) (by decide) (by decide) (lo32_lt' _) (by simp)
    refine wp_upd (m := m7) ((st32_l32 C _ lead (by rw [e24]; show (_ + 24) % 4 = 0; omega)).trans w7) ?_
    obtain ⟨m8, w8, W8⟩ := W7.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 28 0 (by decide) (by decide) (by decide) (by simp)
    refine wp_upd (m := m8) w8 (wp_pure (show ∃ _, _ from ⟨t + 1, tl, by simp only [List.set_cons_zero]; rw [nwPl1], f3, fun q hq => ?_, fun j re' hj hg y hy => ?_⟩))
    · exact (W8.out q (by omega)).trans (o3 q (by omega))
    · by_cases e : j = t
      · subst e
        obtain rfl : re = re' := Option.some.inj (hre.symm.trans hg)
        exact (W8.rd y hy).1
      · have hy32 := ruP_lt hy
        have := ra (j := j) (o := y.1) (by omega) (by omega) hy32.1
        have := align8_toNat (104152956928 + nw (rb + j) <<< (5 : Nat) + y.1)
        exact (ld32_congr (by omega) (W8.out _ (by omega))).trans (hw j re' (by omega) hg y hy)
  rintro _ s3 ⟨rfl, f3, o3, hw⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, nwA]
  refine wp_upd (m := upd1 s3.mem 68719476824 (nw (rb + ru.length))) (st64_dom (hA _ (by decide) (by decide) (by decide))) ?_
  generalize hm3 : upd1 s3.mem 68719476824 (nw (rb + ru.length)) = m3
  have g0 : ∀ q : W, q.toNat ≠ 68719476824 → m3 q = s3.mem q := fun q q1 => by rw [← hm3]; exact upd1_ne _ _ (ne_of_toNat q1)
  have g32 : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → ld32 C m3 b = ld32 C s3.mem b := fun b b1 b2 => ld32_congr b1 (g0 _ (by have := align8_toNat b; omega))
  have rln3 : ld64 C m3 68719476824 = some (nw (rb + ru.length)) := by rw [ld64_dom (hA _ (by decide) (by decide) (by decide)), ← hm3, upd1_self]
  have cxn3 : ld64 C m3 68719476816 = some (nw pb') := (ld64_congr' ((g0 _ (by decide)).trans (o3 _ (fun x => by have e : (68719476816 : W).toNat = 68719476816 := rfl; omega)))).trans cx2
  -- all that is written since `fe_inst`
  have u0 : ∀ q : W, q.toNat ≠ 68719476816 → q.toNat ≠ 68719476824 → ¬ (103079215104 ≤ q.toNat ∧ q.toNat < 105226698752) → m3 q = s1.mem q := fun q q1 q2 q3 =>
    (g0 q q2).trans ((o3 q (by omega)).trans (o2 q q1 (by omega)))
  have cj := cxC_nat hN.lt
  have c27 := hN.lt
  have own3 : ld32 C m3 (cxC c) = some (nw i) := (ld32_congr (by omega) (u0 _ (by have := align8_toNat (cxC c); omega) (by have := align8_toNat (cxC c); omega) (by have := align8_toNat (cxC c); omega))).trans hq.own
  refine wp_seqI (fun vs s' => InsQ C S0 I nn fs m0 φ (D ++ [(c, ConstantInfo.recInfo cv (np + nmo + nmi + ni) (np + nmo + nmi) k rules)]) s') ?_ fun _ _ q => wp_pure (X := X) q
  refine wp_call ((c_row_wp hctx (s := St.dec ⟨m3, s3.clock, s3.ffi⟩) (c := nw c) (w := nw i) own3 fun e => by have := nw_inj (a := i) (b := 0) (by omega) (by decide) e; have := hq.pos; omega).imp (fun w s4 ⟨e1, e2, e3⟩ => ?_) fun _ _ _ x => wp_throw x)
  have e1 : s4.mem = m3 := e1
  have e2 : s4.ffi = s3.ffi := e2
  obtain rfl : w = rowA i := e3
  have fr3 : ∀ {m4 : W → W} {P}, RowWr C m3 m4 (rowA i) 128 P → ∀ b : W, b.toNat % 4 = 0 → 171798691840 ≤ b.toNat → ld32 C m4 b = ld32 C m0 b := fun R b b4 q1 =>
    have := align8_toNat b
    ld32_congr b4 ((R.out _ (by omega)).trans ((u0 _ (by omega) (by omega) (by omega)).trans (ff _ (by omega))))
  have R0 : RowWr C m3 s4.mem (rowA i) 128 [] := by rw [e1]; exact .start
  have rr : ∀ {m4 : W → W} {P}, RowWr C m3 m4 (rowA i) 128 P → ∀ {o : W}, o.toNat < 64 → o.toNat % 4 = 0 → ld32 C m4 (292059873280 + nw x <<< (6 : Nat) + o) = ld32 C m0 (292059873280 + nw x <<< (6 : Nat) + o) :=
    fun {_ _} R {o} a1 a2 => fr3 R _ (jt4 a1 a2).1 (jt4 a1 a2).2
  refine wp_ev ((rr R0 (by decide) (by decide)).trans R.r8) (wp_ev ((rr R0 (by decide) (by decide)).trans R.r12) (wp_ev ((rr R0 (by decide) (by decide)).trans R.r16) (wp_ev ((rr R0 (by decide) (by decide)).trans R.r20) ?_)))
  simp only [nwA]
  obtain ⟨m4, w4, R4⟩ := R0.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 48 (nw (np + nmo + nmi + ni)) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m4) w4 ?_
  refine wp_ev ((rr R4 (by decide) (by decide)).trans R.r8) (wp_ev ((rr R4 (by decide) (by decide)).trans R.r12) (wp_ev ((rr R4 (by decide) (by decide)).trans R.r16) ?_))
  simp only [nwA]
  obtain ⟨m5, w5, R5⟩ := R4.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 52 (nw (np + nmo + nmi)) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m5) w5 ?_
  obtain ⟨m6, w6, R6⟩ := R5.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 72 (nw rb) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m6) w6 ?_
  obtain ⟨m7, w7, R7⟩ := R6.st32 hA (by omega) (by decide) (by omega) (by omega) (by decide) 76 (nw ru.length) (by decide) (by decide) (by rw [nw_toNat (by omega)]; omega) (by simp)
  refine wp_upd (m := m7) w7 (wp_pure ?_)
  have hpi : PiEnd fs tn k' n := ⟨by rw [← peelN_nodes (s := fs) (t := { fs with atoms := a }) rfl]; exact hq.pi.peel, hq.pi.stop, hq.pi.le⟩
  have nwj : ∀ j, nw rb + BitVec.ofNat 64 j = nw (rb + j) := fun j => nwA rb j
  -- a rule's words at the end
  have hw7 : ∀ (j : Nat) re, ru[j]? = some re → ∀ y ∈ ruP (I.N re.body) (nw off) (lo32 lead) (lo32 lv) (nw f) re, ld32 C m7 (104152956928 + nw (rb + j) <<< (5 : Nat) + y.1) = some y.2 := fun j re hj y hy => by
    have jl := (List.getElem?_eq_some_iff.1 hj).1
    have hy32 := ruP_lt hy
    have := ra (j := j) (o := y.1) (by omega) (by omega) hy32.1
    have := align8_toNat (104152956928 + nw (rb + j) <<< (5 : Nat) + y.1)
    exact (ld32_congr (by omega) (R7.out _ (by omega))).trans ((g32 _ (by omega) (by omega)).trans (hw j re hj y hy))
  have hpool : ∀ b : W, b.toNat % 4 = 0 → 103079215104 ≤ b.toNat → b.toNat < 104152956928 → ld32 C m7 b = ld32 C s2.mem b := fun b b1 b2 b3 => by
    have := align8_toNat b
    exact (ld32_congr b1 (R7.out _ (by omega))).trans ((g32 b b1 b2).trans (ld32_congr b1 (o3 _ (by omega))))
  have hrow : ∀ (j : Nat) re, ru[j]? = some re → RuleRow C m7 I nn (nw rb + BitVec.ofNat 64 j) re ∧ (re.fire ≠ 0 → re.lvls < fs.atoms.nls) := fun j re hj => by
    obtain ⟨-, -, z3, z4, z5, -, -, -, y1, y2, y3⟩ := hr j re hj
    have H := hw7 j re hj
    rw [nwj]
    have h0 := H (0, nw re.ctor) (by simp [ruP])
    rw [show ∀ x : W, x + 0 = x from fun x => BitVec.add_zero x] at h0
    refine ⟨⟨h0, H (4, nw re.nfields) (by simp [ruP]), H (8, I.N re.body) (by simp [ruP]), by rw [y1]; exact H (12, nw f) (by simp [ruP]), by rw [y2, ← lo32_nat]; exact H (16, lo32 lv) (by simp [ruP]), z3, z4, z5, by omega, fun e => ?_⟩, fun e => ?_⟩
    · have ef : f = 1 := y1 ▸ e
      obtain ⟨g1, g2, g3, g4⟩ := hpin ef
      rw [y3 ef]
      refine ⟨off, H (20, nw off) (by simp [ruP]), ?_, by omega, fun t pn ht => ?_⟩
      · have := H (24, lo32 lead) (by simp [ruP])
        rw [g1, Nd.lo32_of (by rw [nw_toNat (by omega)]; omega)] at this; exact this
      · have tl := (List.getElem?_eq_some_iff.1 ht).1
        have := plA (j := off + t) (by omega)
        exact ⟨(hpool _ (by omega) (by omega) (by omega)).trans (g4 t pn ht).1, (g4 t pn ht).2⟩
    · have ef : f = 1 := by omega
      rw [y2]; exact (R.pin ef).2.2.1
  have hM' := hM.words hA hF (r := nw rb) (E := recE (xs.map a.name) xs.length tn k' (sortOf fs n) (np + nmo + nmi + ni) (np + nmo + nmi) k ru) (pb' := pb') (rb' := rb + ru.length) hN.lt hN.new hq u0
    (fun b b1 b2 b3 => (g32 b b1 b2).trans (Eq.trans (ld32_congr b1 (o3 _ (by have := align8_toNat b; omega))) (l2 b b1 b2 b3)))
    (fun q q1 q2 => (g0 q (by omega)).trans ((o3 q (by omega)).trans (o2 q (by omega) (by omega)))) R7 (by simp) rfl
    (by decide : 6 < 256) (by decide : 6 ≠ 0) (by decide : 6 ≠ 2) rfl rfl rfl rfl rfl rfl fl1.2.1 fl1.2.2
    ⟨fun e => absurd (show (6 : Nat) = 5 from e) (by decide), fun e => absurd (show (6 : Nat) = 4 from e) (by decide), fun _ => ⟨sm, Nat.le_add_right _ _, by rw [nw_toNat (by omega)]; exact hcap, (R7.rd (48, nw (np + nmo + nmi + ni)) (by simp)).1, (R7.rd (52, nw (np + nmo + nmi)) (by simp)).1,
      (R7.rd (72, nw rb) (by simp)).1, (R7.rd (76, nw ru.length) (by simp)).1, hrow⟩⟩ hN.len hN.tnl
    ⟨fun e => absurd (show (6 : Nat) = 4 from e) (by decide), fun e => absurd rfl e, fun _ j re hj hf o' h1 h2 => ?_⟩ pb1 pb3 cxn3 (Nat.le_add_right _ _) (Nat.le_of_lt hcap) rln3 (fun _ => by rw [nw_toNat (by omega)]; exact Nat.le_refl _) S.fe
  · refine ⟨by show SameF φ s4.ffi; rw [e2, f3]; exact f1, _, _, _, a', _, pb', rb + ru.length, hM', hDD.snoc hcD ?_⟩
    have hty := hN.ty; have hlps := hN.lps
    exact { RowOf.mk' (ci := .recInfo cv (np + nmo + nmi + ni) (np + nmo + nmi) k rules) hF.wf hpi.peel hpi.stop hty rfl (by show xs.map a.name = _; rw [hnm]; exact hlps.symm) (by show xs.length = _; rw [hlps, List.length_map]) rfl rfl rfl rfl (fun _ _ _ e => nomatch e) with
      ctor := fun _ _ _ _ e => nomatch e
      recr := fun _ _ _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl, hru⟩
      ind := fun _ _ e => nomatch e }
  · have hj : ru[j]? = some re := hj
    obtain ⟨-, -, -, -, -, -, -, -, y1, -, y3⟩ := hr j re hj
    have ef : f = 1 := y1 ▸ hf
    obtain ⟨g1, g2, g3, g4⟩ := hpin ef
    rw [nwj] at h1
    have := nw_inj (a := o') (b := off) (by omega) off32 (Option.some.inj (h1.symm.trans (hw7 j re hj (20, nw off) (by simp [ruP]))))
    rw [y3 ef]; omega
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.inst_rec_wp
