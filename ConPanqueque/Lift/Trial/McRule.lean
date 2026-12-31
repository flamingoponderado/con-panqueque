import ConPanqueque.Lift.Trial.McBr

/-!
# Trial: `m_rule`

The row of a recursor's rule for a constructor, made at the first use.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natLitStored natOpResult natName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD mkNatM mkNatK natRes2 rawNat2 bools2)
open NM (MRed Eqv Eqvs clo uses Val natResult)

variable {σ : Type}

/-- The words of row `j`. -/
def MRcRow (j : Nat) (q : W) : Prop := 272730554368 + 32 * j ≤ q.toNat ∧ q.toNat < 272730554368 + 32 * j + 32

theorem rc_st32 {C : Ctx} (hd : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) (m : W → W) {j k : Nat} (hj : j < 1024) (h8 : 8 ≤ k) (hk : k < 32) (h4 : k % 4 = 0) {x : W} (hx : x.toNat < 2 ^ 32) :
    ∃ m1, st32 C m (mrA j k) x = some m1 ∧ ld32 C m1 (mrA j k) = some x ∧ (∀ d, d < 32 → d % 4 = 0 → d ≠ k → ld32 C m1 (mrA j d) = ld32 C m (mrA j d)) ∧ (∀ q, ¬ MRcRow j q → m1 q = m q) ∧ ld64 C m1 (mrA j 0) = ld64 C m (mrA j 0) := by
  have e := mrA_nat hj hk
  have e0 := mrA_nat (k := 0) hj (by omega)
  have q := Memo.align8_toNat (mrA j k)
  obtain ⟨m1, r0, r1, r2, r3⟩ := st32_frame (C := C) (m := m) x (a := mrA j k) (by omega) (hd _ (by omega) (by omega) (by omega))
  refine ⟨m1, r0, by rw [r1, lo32_small hx], fun d d1 d2 d3 => r2 _ (by rw [mrA_nat hj d1]; omega) (ne_of_toNat (by rw [mrA_nat hj d1]; omega)), fun q hq => r3 q fun c => hq ?_, ?_⟩
  · unfold MRcRow; rw [c]; omega
  · unfold ld64; rw [r3 _ (ne_of_toNat (by omega))]

/-- A load of the constants or the rules is not touched. -/
theorem rc_low {C : Ctx} {m m1 : W → W} {j : Nat} (h : ∀ q, ¬ MRcRow j q → m1 q = m q) {a v : W} (h1 : a.toNat % 4 = 0) (h2 : a.toNat < 2 ^ 37) (e : ld32 C m a = some v) : ld32 C m1 a = some v := by
  rw [← e]; exact Memo.ld32_congr h1 (h _ (by have := Memo.align8_toNat a; unfold MRcRow; omega))

theorem ciA {c : Nat} (h : c < 2 ^ 27) : (98784247808 + nw c <<< (2 : Nat) : W).toNat = 98784247808 + 4 * c := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (98784247808 : W).toNat = 98784247808 from rfl]; omega
theorem cbA {w k : W} (h : w.toNat < 2 ^ 25) (hk : k.toNat < 128) : (94489280512 + w <<< (7 : Nat) + k : W).toNat = 94489280512 + 128 * w.toNat + k.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (94489280512 : W).toNat = 94489280512 from rfl]; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- What `m_rule` leaves. -/
def RuleR (C : Ctx) (j : Nat) (key w : W) (m : W → W) : Prop := w = 0 ∨ (w = 1 ∧ ld64 C m (mrA j 0) = some key)

/-- **`m_rule`.** -/
theorem rule_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n cj j : Nat} (hn : n < 2 ^ 27) (hcj : cj < 2 ^ 27) (hk : (fs.ct n).kind = 6) (hj : j < 1024) :
    wp (Nm.l_m_rule C (nw n) (nw cj) (nw (fs.ct n).mi) (mrA j 0) (BitVec.ofNat 64 (n * 2 ^ 32 + cj)))
      (fun w s' => (∃ ty', MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I fs) ∧ (∀ q, ¬ MRcRow j q → s'.mem q = s.mem q) ∧ RuleR C j (BitVec.ofNat 64 (n * 2 ^ 32 + cj)) w s'.mem) X s := by
  have hP := h.pre
  have hwf := hP.wf
  generalize hkey : (BitVec.ofNat 64 (n * 2 ^ 32 + cj) : W) = key
  obtain ⟨wn, n1, qn⟩ := H.ct ty _ _ _ _ hP.tab n hn
  obtain ⟨fl, f1, -, f2⟩ := qn.flags
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := qn.recu hk
  have hmi := r1
  generalize hrs : (fs.ct n).rules = rs at r3 r7 r8
  have no : ∀ s1 : St σ, s1.mem = s.mem → s1.ffi = s.ffi → (fun w s' => (∃ ty', MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I fs) ∧ (∀ q, ¬ MRcRow j q → s'.mem q = s.mem q) ∧ RuleR C j key w s'.mem) (0 : W) s1 := fun s1 e1 e2 =>
    ⟨⟨_, h.same (Sx := Sx) (v0 := v0) b e1 e2⟩, fun q _ => by rw [e1], .inl rfl⟩
  unfold Nm.l_m_rule
  show wp (Nm.s_m_rule C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_m_rule]
  refine wp_ev (by exact n1) (wp_ev (by exact f1) (wp_ite (fun q1 => ?_) fun _ => wp_pure (no s rfl rfl)))
  have q1 := f2.mp q1
  refine wp_ev (by exact n1) (wp_ev (by exact qn.arity.1) (wp_ite (fun _ => wp_pure (no s rfl rfl)) fun q2 => ?_))
  have q2 : (fs.ct n).mi < (fs.ct n).arity := by
    have q2 : ¬ (nw (fs.ct n).arity).toNat ≤ (nw (fs.ct n).mi).toNat := q2
    rw [nw_toNat qn.arity.2, nw_toNat r1] at q2; omega
  refine wp_ev (by exact n1) (wp_ev (by exact r5) (wp_ite (fun _ => wp_pure (no s rfl rfl)) fun _ => wp_ite (fun _ => wp_pure (no s rfl rfl)) fun _ => ?_))
  obtain ⟨wc, c1, qc⟩ := H.ct ty _ _ _ _ hP.tab cj hcj
  refine wp_ev (by exact c1) (wp_ev (by exact qc.kind.1) (wp_ite (fun _ => wp_pure (no s rfl rfl)) fun q3 => ?_))
  have q3 : (fs.ct cj).kind = 5 := nw_inj (by have := qc.kind.2; omega) (by decide) (Classical.byContradiction q3)
  obtain ⟨c2, c3, c4, c5, -⟩ := qc.ctor q3
  refine wp_ev (by exact c1) (wp_ev (by exact c5) ?_)
  obtain ⟨wi, i1, qi⟩ := H.ct ty _ _ _ _ hP.tab (fs.ct cj).induct c3
  refine wp_ev (by exact i1) (wp_ev (by exact qi.kind.1) (wp_ite (fun _ => wp_pure (no s rfl rfl)) fun q4 => ?_))
  have q4 : (fs.ct (fs.ct cj).induct).kind = 4 := nw_inj (by have := qi.kind.2; omega) (by decide) (Classical.byContradiction q4)
  obtain ⟨fl2, g1, g2, -⟩ := (qi.ind q4).1
  refine wp_ev (by exact i1) (wp_ev (by exact g1) (wp_ite (fun _ => wp_pure (no s rfl rfl)) fun q5 => ?_))
  have q5 : (fs.ct (fs.ct cj).induct).nz = true := by
    cases e : (fs.ct (fs.ct cj).induct).nz with
    | true => rfl
    | false => exact absurd (g2.mpr e) q5
  refine wp_ev (by exact n1) (wp_ev (by exact r6) (wp_ev (by exact n1) (wp_ev (by exact r7) ?_)))
  generalize hrl : Rl n = rl at r3 r6 r8
  have hlen : rs.length < 2 ^ 25 := by omega
  refine wp_retS (wp_seqI (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ k re, ys = [rl + nw k, nw (fs.ct cj).induct, nw n, nw cj, nw (fs.ct n).mi, mrA j 0, key] ∧ rs[k]? = some re ∧ rs.find? (fun re => re.ctor == cj) = some re) ?_ ?_)
  · -- the rule of the constructor
    refine wp_popS (wp_while (fun ys s1 => s1.mem = s.mem ∧ s1.ffi = s.ffi ∧ ∃ k, ys = [rl + nw rs.length, rl + nw k, nw (fs.ct cj).induct, nw n, nw cj, nw (fs.ct n).mi, mrA j 0, key] ∧ k ≤ rs.length ∧
      ∀ i re, i < k → rs[i]? = some re → re.ctor ≠ cj) ?_ ⟨rfl, rfl, 0, by rw [show rl + nw 0 = rl from BitVec.add_zero _], Nat.zero_le _, fun i re q => absurd q (Nat.not_lt_zero _)⟩)
    rintro ys s1 ⟨e1, e2, k, rfl, hkl, hno⟩
    refine ⟨1, rfl, fun q => absurd q (by decide), fun _ => wp_ite (fun _ => wp_pure (no s1.dec e1 e2)) fun q => ?_⟩
    have hkl : k < rs.length := Nat.lt_of_le_of_ne hkl fun e => q (by show rl + nw k = rl + nw rs.length; rw [e])
    have hre : rs[k]? = some rs[k] := List.getElem?_eq_getElem hkl
    obtain ⟨row, -⟩ := r8 k _ hre
    refine wp_ev (a := nw rs[k].ctor) (by show ld32 C s1.mem _ = _; rw [e1]; exact row.ctor) (wp_seqS (wp_ite (fun q6 => wp_pure ?_) fun q6 => wp_pure (wp_pure ⟨e1, e2, k + 1, ?_, hkl, fun i re hi hr => ?_⟩)))
    · have q6 : rs[k].ctor = cj := nw_inj (by have := row.ctorLt; omega) (by omega) q6
      refine ⟨e1, e2, k, rs[k], rfl, hre, ?_⟩
      rw [List.find?_eq_some_iff_getElem]
      exact ⟨by rw [q6]; exact beq_self_eq_true _, k, hkl, rfl, fun i hi => by simpa using hno i _ hi (List.getElem?_eq_getElem (by omega))⟩
    · show [rl + nw rs.length, rl + nw k + 1, _, _, _, _, _, _] = _
      rw [BitVec.add_assoc, show nw k + 1 = nw (k + 1) from (BitVec.ofNat_add _ _).symm]
    · by_cases c : i < k
      · exact hno i re c hr
      · obtain rfl : i = k := by omega
        rw [hre] at hr; obtain rfl := Option.some.inj hr
        exact fun e => q6 (by rw [e]; rfl)
  rintro ys s1 ⟨e1, e2, k, re, rfl, hre, hfd⟩
  obtain ⟨row, hlv⟩ := r8 k re hre
  have hkl : k < rs.length := (List.getElem?_eq_some_iff.mp hre).1
  have row : RuleRow C s.mem I nn (rl + nw k) re := row
  have hnf := row.nfLt
  have hri : (rl + nw k).toNat = rl.toNat + k := by rw [BitVec.toNat_add, nw_toNat (by omega)]; omega
  have hri5 : (rl + nw k).toNat < 2 ^ 25 := by omega
  have hbody : re.body < fs.nodes.size := by rw [hP.nsz.1]; exact row.bodyLt
  have hrp : (fs.ct n).rp < 2 ^ 32 := by omega
  refine wp_ev (a := wn) (by show ld32 C s1.mem _ = _; rw [e1]; exact n1) (wp_ev (a := nw (fs.ct n).rp) (by show ld32 C s1.mem _ = _; rw [e1]; exact r5)
    (wp_ev (a := nw re.nfields) (by show ld32 C s1.mem _ = _; rw [e1]; exact row.nf) (wp_ite (fun _ => wp_throw (hX _)) fun q7 => ?_)))
  have q7 : (fs.ct n).rp + re.nfields ≤ 2 ^ 16 := by
    have q7 : ¬ (65536 : W) < nw (fs.ct n).rp + nw re.nfields := q7
    rw [BitVec.lt_def, BitVec.toNat_add, nw_toNat hrp, nw_toNat row.nfLt, show (65536 : W).toNat = 65536 from rfl] at q7; omega
  -- the levels at which it fires
  refine wp_ev (a := nw re.fire) (by show ld32 C s1.mem _ = _; rw [e1]; exact row.fire) (wp_popS (wp_seqI (fun ys s2 => s2 = s1 ∧ ∃ lw len, ys = [lw, nw re.nfields, nw (fs.ct n).rp, rl + nw k, nw (fs.ct cj).induct, nw n, nw cj, nw (fs.ct n).mi, mrA j 0, key] ∧
    ld32 C s.mem (91268055040 + lw <<< (4 : Nat) + 4) = some (nw len) ∧ len < 2 ^ 32 ∧ (re.fire = 0 → (fs.ct cj).lps.length = len) ∧ (re.fire ≠ 0 → re.lvls < fs.atoms.nls ∧ (fs.atoms.lvls re.lvls).length = len)) ?_ ?_))
  · refine wp_ite (fun q8 => ?_) fun q8 => ?_
    · have q8 : re.fire = 0 := nw_inj row.fireLt (by decide) q8
      obtain ⟨_, -, l2, l3, -⟩ := NmL.len (hP.rep.2.1 _ _ qc.lps.2) hP.rep.1
      exact wp_ev (a := wc) (by show ld32 C s1.mem _ = _; rw [e1]; exact c1) (wp_ev (a := nw (Lp cj)) (by show ld32 C s1.mem _ = _; rw [e1]; exact qc.lps.1)
        (wp_pure ⟨rfl, _, _, rfl, l2, by omega, fun _ => rfl, fun c => absurd q8 c⟩))
    · have q8 : re.fire ≠ 0 := fun c => q8 (by rw [c]; rfl)
      obtain ⟨l1, l2⟩ := H.ct.rd.len ty b s I fs re.lvls hP (hlv q8)
      exact wp_ev (a := nw re.lvls) (by show ld32 C s1.mem _ = _; rw [e1]; exact row.lvls) (wp_pure ⟨rfl, _, _, rfl, l1, l2, fun c => absurd c q8, fun _ => ⟨hlv q8, rfl⟩⟩)
  rintro ys s2 ⟨rfl, lw, len, rfl, l1, l2, l3, l4⟩
  refine wp_ev (a := nw len) (by show ld32 C s2.mem _ = _; rw [e1]; exact l1) (wp_ev (a := wi) (by show ld32 C s2.mem _ = _; rw [e1]; exact i1)
    (wp_ev (a := nw (fs.ct (fs.ct cj).induct).nlps) (by show ld32 C s2.mem _ = _; rw [e1]; exact qi.nlps.1) (wp_ite (fun _ => wp_pure (no s2 e1 e2)) fun q9 => ?_)))
  obtain rfl : len = (fs.ct (fs.ct cj).induct).nlps := nw_inj l2 qi.nlps.2 (Classical.byContradiction q9)
  -- the writes
  have a0 := mrA_nat (k := 0) hj (by omega)
  have ak : ∀ d : Nat, d < 32 → mrA j 0 + nw d = mrA j d := fun d hd => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, nw_toNat (by omega), a0, mrA_nat hj hd]; omega)
  have hbN : (I.N re.body).toNat < 2 ^ 32 := hP.N32 row.bodyLt
  have dK : C.dom (mrA j 0) = true := H.dom _ (by omega) (by omega) (by omega)
  refine wp_st64 dK ?_
  show wp _ _ X (⟨upd1 s2.mem (mrA j 0) key, s2.clock, s2.ffi⟩ : St σ)
  have g0 : ∀ q, ¬ MRcRow j q → upd1 s2.mem (mrA j 0) key q = s.mem q := fun q hq => by rw [upd1_ne _ _ fun c => hq (by unfold MRcRow; rw [c]; omega)]; rw [e1]
  have w0 : ld64 C (upd1 s2.mem (mrA j 0) key) (mrA j 0) = some key := by unfold ld64; rw [ite_eq_left dK, upd1_self]
  generalize upd1 s2.mem (mrA j 0) key = m0 at g0 w0
  have fr : (4 : W).toNat = 4 ∧ (8 : W).toNat = 8 ∧ (36 : W).toNat = 36 ∧ (16 : W).toNat = 16 := ⟨rfl, rfl, rfl, rfl⟩
  have hin2 := qn.lt
  have hic2 := qc.lt
  have Lbody := fun (m1 : W → W) (g : ∀ q, ¬ MRcRow j q → m1 q = s.mem q) => rc_low g (by rw [rlA hri5 (by omega)]; omega) (by rw [rlA hri5 (by omega)]; omega) row.body
  have Lnf := fun (m1 : W → W) (g : ∀ q, ¬ MRcRow j q → m1 q = s.mem q) => rc_low g (by rw [rlA hri5 (by omega)]; omega) (by rw [rlA hri5 (by omega)]; omega) row.nf
  have Lwc := fun (m1 : W → W) (g : ∀ q, ¬ MRcRow j q → m1 q = s.mem q) => rc_low g (by rw [ciA hcj]; omega) (by rw [ciA hcj]; omega) c1
  have Lcnp := fun (m1 : W → W) (g : ∀ q, ¬ MRcRow j q → m1 q = s.mem q) => rc_low g (by rw [cbA hic2 (by omega)]; omega) (by rw [cbA hic2 (by omega)]; omega) c4
  have Lwn := fun (m1 : W → W) (g : ∀ q, ¬ MRcRow j q → m1 q = s.mem q) => rc_low g (by rw [ciA hn]; omega) (by rw [ciA hn]; omega) n1
  have Lnl := fun (m1 : W → W) (g : ∀ q, ¬ MRcRow j q → m1 q = s.mem q) => rc_low g (by rw [cbA hin2 (by omega)]; omega) (by rw [cbA hin2 (by omega)]; omega) qn.nlps.1
  refine wp_ev (a := I.N re.body) (by exact Lbody _ g0) ?_
  obtain ⟨m1, x0, x1, x2, x3, x4⟩ := rc_st32 (C := C) H.dom m0 hj (k := 8) (by decide) (by decide) (by decide) hbN
  refine wp_upd (by exact (congrArg (fun a => st32 C m0 a _) (ak 8 (by decide))).trans x0) ?_
  obtain ⟨m2, y0, y1, y2, y3, y4⟩ := rc_st32 (C := C) H.dom m1 hj (k := 12) (by decide) (by decide) (by decide) (x := nw (fs.ct n).rp) (by rw [nw_toNat hrp]; exact hrp)
  refine wp_upd (by exact (congrArg (fun a => st32 C m1 a _) (ak 12 (by decide))).trans y0) ?_
  obtain ⟨m3, z0, z1, z2, z3, z4⟩ := rc_st32 (C := C) H.dom m2 hj (k := 16) (by decide) (by decide) (by decide) (x := nw re.nfields) (by rw [nw_toNat row.nfLt]; exact row.nfLt)
  refine wp_upd (by exact (congrArg (fun a => st32 C m2 a _) (ak 16 (by decide))).trans z0) ?_
  have g3 : ∀ q, ¬ MRcRow j q → m3 q = s.mem q := fun q hq => by rw [z3 q hq, y3 q hq, x3 q hq, g0 q hq]
  refine wp_ev (a := wc) (by exact Lwc _ g3) (wp_ev (a := nw (fs.ct cj).cnp) (by exact Lcnp _ g3) ?_)
  obtain ⟨m4, u0, u1, u2, u3, u4⟩ := rc_st32 (C := C) H.dom m3 hj (k := 20) (by decide) (by decide) (by decide) (x := nw (fs.ct cj).cnp) (by rw [nw_toNat c2]; exact c2)
  refine wp_upd (by exact (congrArg (fun a => st32 C m3 a _) (ak 20 (by decide))).trans u0) ?_
  have g4 : ∀ q, ¬ MRcRow j q → m4 q = s.mem q := fun q hq => by rw [u3 q hq, g3 q hq]
  refine wp_ev (a := wn) (by exact Lwn _ g4) (wp_ev (a := nw (fs.ct n).nlps) (by exact Lnl _ g4) ?_)
  obtain ⟨m5, v00, v1, v2, v3, v4⟩ := rc_st32 (C := C) H.dom m4 hj (k := 24) (by decide) (by decide) (by decide) (x := nw (fs.ct n).nlps) (by rw [nw_toNat qn.nlps.2]; exact qn.nlps.2)
  refine wp_upd (by exact (congrArg (fun a => st32 C m4 a _) (ak 24 (by decide))).trans v00) ?_
  have g5 : ∀ q, ¬ MRcRow j q → m5 q = s.mem q := fun q hq => by rw [v3 q hq, g4 q hq]
  refine wp_popS (wp_seqS (wp_call ((branch_wp (s0 := s) hP (fun q hq => g5 q (by unfold MRcRow; omega)) (rl := rl + nw k) (rp := (fs.ct n).rp) (nf := re.nfields) (body := re.body)
    (by exact Lbody _ g5) hbody
    (by exact Lnf _ g5) row.nfLt hrp).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro br s3 ⟨t1, t2, hbr⟩
  have hbr32 : br.toNat < 2 ^ 32 := by
    rcases hbr with rfl | ⟨pos, nr, hB, rfl⟩
    · decide
    · obtain ⟨_, _, _, _, -, -, p1, -, -, -, -, -, p2, rfl⟩ := hB
      rw [nw_toNat (by omega)]; omega
  have t1 : s3.mem = m5 := t1
  obtain ⟨m6, o0, o1, o2, o3, o4⟩ := rc_st32 (C := C) H.dom m5 hj (k := 28) (by decide) (by decide) (by decide) hbr32
  refine wp_pure (wp_upd (m := m6) (by show st32 C s3.mem (mrA j 0 + 28) br = _; rw [t1]; exact (congrArg (fun a => st32 C m5 a _) (ak 28 (by decide))).trans o0) (wp_pure ?_))
  have g6 : ∀ q, ¬ MRcRow j q → m6 q = s.mem q := fun q hq => by rw [o3 q hq, g5 q hq]
  have hK : ld64 C m6 (mrA j 0) = some key := by rw [o4, v4, u4, z4, y4, x4]; exact w0
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hW6 := hW.rcPut hwf hj (m' := m6) g6 ⟨key, hK, .inr ⟨n, cj, re.body, (fs.ct n).rp, re.nfields, (fs.ct cj).cnp, (fs.ct n).nlps, br, hn, hcj, hkey.symm,
    by rw [o2 8 (by decide) (by decide) (by decide), v2 8 (by decide) (by decide) (by decide), u2 8 (by decide) (by decide) (by decide), z2 8 (by decide) (by decide) (by decide), y2 8 (by decide) (by decide) (by decide)]; exact x1,
    by rw [o2 12 (by decide) (by decide) (by decide), v2 12 (by decide) (by decide) (by decide), u2 12 (by decide) (by decide) (by decide), z2 12 (by decide) (by decide) (by decide)]; exact y1,
    by rw [o2 16 (by decide) (by decide) (by decide), v2 16 (by decide) (by decide) (by decide), u2 16 (by decide) (by decide) (by decide)]; exact z1,
    by rw [o2 20 (by decide) (by decide) (by decide), v2 20 (by decide) (by decide) (by decide)]; exact u1,
    by rw [o2 24 (by decide) (by decide) (by decide)]; exact v1, o1, q7, c2, qn.nlps.2,
    hk, q1, r2, q2, q3, q4, q5, rfl, rfl, rfl, re, by rw [hrs]; exact hfd, rfl, rfl, hbody, l3, l4, hbr⟩⟩
  refine ⟨⟨_, h.own (Sx := Sx) (v0 := v0) H.env H.ma (s' := { s3 with mem := m6 }) (by show SameF s.ffi s3.ffi; rw [t2]; exact e2 ▸ .refl _) (fun q hq => g6 q fun c => hq (by unfold MRcRow at c; unfold MaOwn; omega)) hW6 ?_ hle⟩, g6, .inr ⟨rfl, hK⟩⟩
  unfold ld64 at hmp ⊢; rw [show ({ s3 with mem := m6 } : St σ).mem MPc = s.mem MPc from g6 _ (by have := MPc_nat; unfold MRcRow; omega)]; exact hmp
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.rule_wp
