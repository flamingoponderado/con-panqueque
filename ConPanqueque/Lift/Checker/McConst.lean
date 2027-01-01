import ConPanqueque.Lift.Checker.McRun

/-!
# Lift/Checker/McConst: the machine at a constant

A definition is unfolded (a `Nat` operation on numbers is computed), a constructor is a value, a recursor is the matter of `McRec`.
-/
namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)
variable {σ : Type}

theorem Fd_mnat {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 110, 97, 116]) [a, b] = Nm.l_m_nat C a b := by unfold Fd; rw [Nm.F_m_nat h]; rfl
theorem Fd_maddsucc {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 97, 100, 100, 115, 117, 99, 99]) [a, b] = Nm.l_m_addsucc C a b := by unfold Fd; rw [Nm.F_m_addsucc h]; rfl
theorem Fd_mmemo {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 109, 101, 109, 111]) [a, b, c, d] = Nm.l_m_memo C a b c d := by unfold Fd; rw [Nm.F_m_memo h]; rfl
theorem Fd_miota {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 105, 111, 116, 97]) [a, b, c, d] = Nm.l_m_iota C a b c d := by unfold Fd; rw [Nm.F_m_iota h]; rfl
theorem Fd_mneutral {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 110, 101, 117, 116, 114, 97, 108]) [a, b] = Nm.l_m_neutral C a b := by unfold Fd; rw [Nm.F_m_neutral h]; rfl
theorem Fd_mstuck {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 115, 116, 117, 99, 107]) [a] = Nm.l_m_stuck C a := by unfold Fd; rw [Nm.F_m_stuck h]; rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {base : W} {P : Val}
  {ty : Gh} {m : W → W} {φ : HolFfiState σ} {I : IdMap} {fs : State}
  {ty' ty2 : Gh} {b' b2 kb : W} {I' I2 : IdMap} {fs' fs2 : State} {s' s2 : St σ} {ws ws2 : List W} {Ds Ds2 : List Val} {Cur Cur2 : Val} {tr : W}

local notation "RC" => RunC (X := X) hctx hD hX T Sx nn N v0 base P fs Lp Rl
local notation "RS" => RSt hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RI" => RunI hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RE" => RunE hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "NI" => NodeI hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "NQ" => NodeQ hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RQ" => RunQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

/-- At a constant: its kind, the number of its arguments, the top of the stack. -/
def ConI (kn na sp tr n e : W) (s' : St σ) : Prop := ∃ ty' b' I' fs' ws Ds c ls, RS ty' b' I' fs' s' ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr ∧
  c < 2 ^ 27 ∧ ls < fs'.atoms.nls ∧ ls < 2 ^ 32 ∧ n = nw c ∧ e = nw ls ∧ b' = sp ∧ na = nw ws.length ∧ kn = nw (fs'.ct c).kind

/-- What must hold when a part of the constant's case goes on or breaks. -/
structure ConQ (Q : SR → St σ → Prop) : Prop where
  cont : ∀ {kn na sp r tr hk n e : W} {s' : St σ}, RI tr hk n e s' → Q (.cont [kn, na, sp, r, tr, base, hk, n, e]) s'
  brk : ∀ {kn na sp r tr hk n e : W} {s' : St σ}, RE r tr s' → Q (.brk [kn, na, sp, r, tr, base, hk, n, e]) s'

local notation "CI" => ConI (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)
local notation "CQ" => ConQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

/-- **The arguments are taken off**: the top is `base` again. -/
theorem RSt.toBase (h : RS ty' b' I' fs' s' ws Ds Cur tr) (K : RC) (hF : Fact fs' Cur Cur2) (e1 : s2.mem = upd1 s'.mem GSS base) (e2 : s2.ffi = s'.ffi) (hc : s2.clock ≤ N) : RS ty' base I' fs' s2 [] [] Cur2 tr :=
  h.move (kb := base) hc (h.st.pre.top (Sx := Sx) (v0 := v0) (kb := base) K.H.env K.bt e1 e2).1 (Nat.le_refl _) (.nil K.bt.lo) (by simp) ⟨rfl, fun j w V q => by simp at q⟩ hF

/-- The first words of the stack. -/
theorem RSt.arg (h : RS ty' b' I' fs' s' ws Ds Cur tr) {j : Nat} {w : W} (hj : ws[j]? = some w) : ld32 C s'.mem (stA b' j) = some w ∧ ∃ V, Ds[j]? = some V ∧ RefM ty'.pool.ms.at_ I' fs' w V := by
  have hl := (List.getElem?_eq_some_iff.mp hj).1
  rw [h.refs.1] at hl
  exact ⟨h.stk.rd j w hj, _, List.getElem?_eq_getElem hl, h.refs.2 j w _ hj (List.getElem?_eq_getElem hl)⟩

/-- **A stuck constant**: an object. -/
theorem constObj_wp (K : RC) {kn na sp r tr hk n e : W} {s1 : St σ} (h : CI kn na sp tr n e s1) {Q : SR → St σ → Prop} (hQ : CQ Q) :
    wp (constObj C [kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  dsimp only [constObj]
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hls, hls', rfl, rfl, rfl, rfl, rfl⟩ := h
  refine wp_seqS (wp_callC hS.clk (fun _ => mobj_wp (Sx := Sx) (v0 := v0) K.H hS.st.pre.dec hc hls hls' hS.stk hS.hb K.bt hS.refs) ?_)
  intro w s2 hc2 hw
  exact wp_pure (wp_pure (hQ.brk (hS.fin hc2 (hw.imp fun ty2 I2 fs2 _ h => ⟨_, h, .refl _ _⟩))))

/-- A value that is a number, by its tag. -/
theorem num_val {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : ∃ t, ld8 C s.mem (I.V v <<< (5 : Nat) + 20) = some t ∧
    (t = 2 ∨ t = 3 → ∃ n, NM.L2.rawNat2 fs v = some n) := by
  obtain ⟨N0, off, L0, nb, P0, F, B, e, h1, h2, h3⟩ := h.rep.2.2
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  obtain ⟨g1, g2⟩ := h.vtag hv.1 hr
  have hw := h.wf.rows v r hr
  refine ⟨_, g1, fun q => ?_⟩
  unfold NM.L2.rawNat2
  rw [NM.L2.rowD_of hr]
  rcases q with q | q
  · obtain ⟨x, rfl⟩ := tagW_num (k := 2) g2 (.inl rfl) q
    dsimp only; rw [h3.natV x g2.2.2]; exact ⟨_, rfl⟩
  · obtain ⟨x, rfl⟩ := tagW_num (k := 3) g2 (.inr rfl) q
    obtain ⟨x0, x1⟩ := (h3.big x).mp hw
    dsimp only; rw [h3.bigV x x0 x1]; exact ⟨_, rfl⟩

/-- **A constructor**: the successor of a number is a number. -/
theorem constCtor_wp (K : RC) {kn na sp r tr hk n e : W} {s1 : St σ} (h : CI kn na sp tr n e s1) {Q : SR → St σ → Prop} (hQ : CQ Q) (hn : ∀ {s' : St σ}, CI kn na sp tr n e s' → Q (.norm [kn, na, sp, r, tr, base, hk, n, e]) s') :
    wp (constCtor C [kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  dsimp only [constCtor]
  have h0 := h
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hls, hls', rfl, rfl, rfl, rfl, rfl⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  have cfg := K.H.cfg hP.tab
  have hbb := hS.hb
  have hhi := hS.top.hi
  have hlo := K.bt.lo
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  refine wp_ite (fun q1 => ?_) fun _ => wp_pure (hn h0)
  have hl : ws.length = 1 := nw_inj (by omega) (by decide) q1
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨V, rfl⟩ := List.length_eq_one_iff.mp (hS.refs.1.symm.trans hl)
  refine wp_ev (by exact cfg.succ.1.1) (wp_ite (fun q2 => ?_) fun _ => wp_pure (hn h0))
  obtain ⟨fl, f1, f2⟩ := cfg.natLit
  refine wp_ev (a := fl) (by exact f1) (wp_ite (fun _ => wp_pure (hn h0)) fun q3 => ?_)
  obtain rfl : c = fs'.cfg.natSucc := nw_inj (by omega) (by have := cfg.succ.1.2; omega) q2
  obtain ⟨hfl, hls0⟩ : fl ≠ 0 ∧ nw ls = 0 := by
    by_cases a1 : fl = 0
    · exact absurd (by simp only [a1, ne_eq, not_true_eq_false, ite_false]; exact BitVec.zero_and) q3
    by_cases a2 : nw ls = 0
    · exact ⟨a1, a2⟩
    · exact absurd (by simp only [List.getD_cons_zero, List.getD_cons_succ, a2, ite_false]; exact BitVec.and_zero) q3
  obtain rfl : ls = 0 := nw_inj (by omega) (by decide) hls0
  have hnl : fs'.cfg.natLit = true := by
    cases hb : fs'.cfg.natLit with
    | true => rfl
    | false => exact absurd (f2.mpr hb) hfl
  have hfun : NM.Val.const (fs'.atoms.name fs'.cfg.natSucc) (fs'.atoms.lvls 0) = .const natSuccName [] := by rw [cfg.succ.2, hwf.atoms.lvls0]
  rw [hfun] at hS
  obtain ⟨a1, V', a2, a3⟩ := hS.arg (j := 0) rfl
  obtain rfl : V = V' := Option.some.inj a2
  have esp : b' - 4 = stA b' 0 := by
    have := stA_sub (sp := b') (j := 0) (by have := hS.stk.len; simp at this; omega) (by decide)
    rw [← this]; simp [nw]
  -- the number itself, from a cell that has it
  refine wp_ev (a := x) (by show ld32 C _ (b' - 4) = _; rw [esp]; exact a1) (wp_popS ?_)
  refine wp_seqI (fun ys s2 => s2 = s1 ∧ ∃ y R σ1, ys = [y, nw (fs'.ct fs'.cfg.natSucc).kind, nw 1, b', r, tr, base, hk, nw fs'.cfg.natSucc, nw 0] ∧ RefM σ1 I' fs' y R ∧ Fact fs' V R) ?_ ?_
  · refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, x, V, _, rfl, a3, .refl _ _⟩
    obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS.st.pre.open K.H.ma
    obtain ⟨i, z, hi, ew, hσ⟩ := ref_cell a3 hP q
    obtain ⟨hob, -⟩ := hW.at (hle _ _ hσ)
    have em : (265214230528 : W) + (x &&& 1073741823) <<< (3 : Nat) = MA i 0 := by rw [ew]; exact madr hi
    have keep : (fun ys s2 => s2 = s1 ∧ ∃ y R σ1, ys = [y, nw (fs'.ct fs'.cfg.natSucc).kind, nw 1, b', r, tr, base, hk, nw fs'.cfg.natSucc, nw 0] ∧ RefM σ1 I' fs' y R ∧ Fact fs' V R) [x, nw (fs'.ct fs'.cfg.natSucc).kind, nw 1, b', r, tr, base, hk, nw fs'.cfg.natSucc, nw 0] s1 :=
      ⟨rfl, x, V, _, rfl, a3, .refl _ _⟩
    rw [em, MA12 hi]
    rcases hob with ⟨-, ⟨k, x', y', rr, nd, ii, l, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩⟩ | ⟨c', ls', rr, as, Es, v1, -⟩
    · refine wp_ev (a := k) (by exact v1) (wp_ite (fun _ => wp_pure keep) fun q5 => wp_ev (a := rr) (by exact v4) (wp_pure ?_))
      rcases v9 with ⟨-, R, c1, c2⟩ | ⟨-, c1⟩ | ⟨c, -⟩
      · exact ⟨rfl, rr, R, σm, rfl, c1, c2⟩
      · exact ⟨rfl, rr, V, σm, rfl, c1, .refl _ _⟩
      · rcases c with rfl | rfl | rfl <;> exact absurd (by decide) q5
    · exact wp_ev (a := 2) (by exact v1) (wp_ite (fun _ => wp_pure keep) fun q5 => absurd (by decide) q5)
  rintro ys s2 ⟨rfl, y, R, σ1, rfl, hy, hF⟩
  have fin : ∀ {n : Nat} {R' : Val}, R'.rawNat? = some n → Fact fs' R R' → Fact fs' (.app (.const natSuccName []) [V]) (.lit (.natVal (n + 1))) := fun hr hf env q => .natSucc ((hF env q).trans (hf env q)) hr (q.nat hnl)
  refine wp_seqI (fun ys s3 => s3 = s2 ∧ ys = [y, nw (fs'.ct fs'.cfg.natSucc).kind, nw 1, b', r, tr, base, hk, nw fs'.cfg.natSucc, nw 0]) ?_ ?_
  · refine wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => wp_ite (fun q' => ?_) fun _ => wp_pure ⟨rfl, rfl⟩
    have h31 : 2 ^ 31 ≤ y.toNat := Nat.le_of_not_lt fun c => q (is_lit.mpr c)
    have hne : y.toNat ≠ 2 ^ 32 - 1 := fun c => q' (BitVec.eq_of_toNat_eq c)
    obtain ⟨h32, rfl⟩ : y.toNat < 2 ^ 32 ∧ R = .lit (.natVal (y.toNat - 2 ^ 31)) := by
      cases hy with
      | lit g1 g2 => exact ⟨g2, rfl⟩
      | val hv hx => have := (hP.v28 hv).2; rw [← hx] at this; omega
      | cell hi hx _ => rw [hx, cref_toNat (by omega)] at h31; omega
    have hS3 := hS.toBase (s2 := ⟨upd1 s2.mem GSS base, s2.clock, s2.ffi⟩) K (Cur2 := .lit (.natVal (y.toNat - 2 ^ 31 + 1))) (fin rfl (.refl _ _)) rfl rfl hS.clk
    refine wp_st64 hP.ss.2 (wp_pure (hQ.brk ⟨ty', I', fs', _, hS3.clk, hS3.st, ?_, hS3.fact, hS3.trl⟩))
    have e1 : (y + 1).toNat = y.toNat + 1 := by rw [BitVec.toNat_add, show (1 : W).toNat = 1 from rfl]; omega
    have := RefM.lit (σ := ty'.pool.ms.at_) (I := I') (s := fs') (r := y + 1) (by omega) (by omega)
    rwa [show (y + 1).toNat - 2 ^ 31 = y.toNat - 2 ^ 31 + 1 by omega] at this
  rintro ys s3 ⟨rfl, rfl⟩
  refine wp_ite (fun q => ?_) fun _ => wp_pure (hn h0)
  have q : y.toNat < 402653184 := q
  obtain ⟨v, hv, rfl, rfl⟩ : ∃ v, VOK fs' v ∧ y = I'.V v ∧ R = absV fs' v := by
    cases hy with
    | lit h1 h2 => omega
    | cell hi hx hs => rw [hx, cref_toNat (by omega)] at q; omega
    | val hv hx => exact ⟨_, hv, hx, rfl⟩
  obtain ⟨t, t1, t2⟩ := num_val hP hv
  refine wp_ev (a := t) (by exact t1) (wp_ite (fun _ => wp_pure (hn h0)) fun q5 => ?_)
  obtain ⟨n, hn'⟩ : ∃ n, NM.L2.rawNat2 fs' v = some n := by
    refine t2 ?_
    by_cases a1 : t = 2
    · exact .inl a1
    by_cases a2 : t = 3
    · exact .inr a2
    exact absurd (by simp only [a1, a2, ite_false]; decide) q5
  refine wp_popS (wp_seqS (wp_callC hS.clk (fun _ => nat_num_eng (s := s3.dec) K.H.cfg K.H.ct.mj hP.dec hv) ?_))
  rintro x3 s4 hc4 ⟨rfl, hx3⟩
  rw [hn'] at hx3
  obtain ⟨-, hx3⟩ := hx3
  have hS4 := hS.same (s2 := s3.dec) rfl rfl (Nat.sub_le _ _)
  refine wp_pure (wp_seqS ?_)
  show wp ((Fd C Nm.prog _ [0, x3, 1]).call _ _) _ _ _
  rw [show Fd (σ := σ) C Nm.prog (nm [110, 97, 116, 95, 111, 112]) [0, x3, 1] = Nm.l_nat_op C (nw 0) x3 (nw 1) by unfold Fd; rw [Nm.F_nat_op hctx]; rfl]
  refine wp_callC hc4 (fun _ => nat_op_wp (s := s3.dec.dec) (op := 0) K.H.env K.H.cfg K.H.dB K.H.dS hS4.st.pre.pre.dec rfl hx3 (num32 hP (by decide)) (fun q => by omega)) fun z s5 hc5 hw => ?_
  obtain ⟨ty5, I5, fs5, hm5, v', hv', rfl, hv2⟩ := op_step (Sx := Sx) (v0 := v0) hS4.st.pre.dec hw
  have hF5 : Fact fs5 (.app (.const natSuccName []) [V]) (absV fs5 v') := fun env henv => by
    have e1 := hv2 env henv
    have e2 : NM.natResult env (ConLeche.natOpResult ConLeche.natAddName n 1) = some (.lit (.natVal (n + 1))) := rfl
    rw [e2] at e1
    rw [← Option.some.inj e1]
    exact (fin (raw_val hwf hv hn') (.refl _ _)).later hm5.later hwf env henv
  have hS5 := (hS4.call hc5 hm5).toBase (s2 := ⟨upd1 s5.mem GSS base, s5.clock, s5.ffi⟩) K hF5 rfl rfl hc5
  exact wp_pure (wp_st64 hP.ss.2 (wp_pure (hQ.brk ⟨ty5, I5, fs5, _, hS5.clk, hS5.st, .val hv' rfl, hS5.fact, hS5.trl⟩)))

/-- `V_CONST` interned. -/
theorem intern_const {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {c ls : Nat} (hc : c < 2 ^ 27) (hls : ls < fs.atoms.nls) (hl32 : ls < 2 ^ 32) :
    wp (Nm.l_intern C 6 (nw c) (nw ls) 0) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun v fs' I' => NM.L2.internV (.const c ls) fs = .ok (v, fs') ∧ VOK fs' v ∧ fs'.vals[v]? = some (.const c ls) ∧ x = I'.V v) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  refine (hp.evm.intern (s := s) hp.evc hp.top (r := .const c ls) (tag := 6) (a := nw c) (c := nw ls) (k := 0) (vd := 0) ⟨hc, hl32⟩ rfl
    ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ _ => rfl⟩).imp ?_ fun _ _ _ x => x
  intro y s' hr
  refine (Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_
  · rintro v fs' I' ⟨q1, -, -⟩
    obtain ⟨g, -, -⟩ := NM.L2.constG hp.wf hp.cok hls q1
    exact ⟨g.le, g.wf, g.cok, by rw [NM.L2.internV_c q1]⟩
  · rintro v fs' I' ⟨q1, q2, q3⟩
    obtain ⟨-, hv, -⟩ := NM.L2.constG hp.wf hp.cok hls q1
    exact ⟨q1, hv, q3, q2⟩

/-- The state after a call, at the same constant. -/
theorem RSt.conC (h : RS ty' b' I' fs' s' ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr) (hls : ls < fs'.atoms.nls) (hc : s2.clock ≤ N) (hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty' s'.mem s'.ffi I' fs' ty2 b' s2 I2 fs2) :
    RS ty2 b' I2 fs2 s2 ws Ds (.app (.const (fs2.atoms.name c) (fs2.atoms.lvls ls)) Ds) tr ∧ ls < fs2.atoms.nls ∧ fs2.ct = fs'.ct := by
  have := h.call hc hm
  rw [← hm.later.atoms.lvls ls hls, ← hm.later.atoms.name] at this
  exact ⟨this, Nat.lt_of_lt_of_le hls hm.later.atoms.nls, hm.le.ct⟩

/-- **The general engine** on the constant and its arguments. -/
theorem const_general (K : RC) {c ls : Nat} {s1 : St σ} (hS : RS ty' b' I' fs' s1 ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr) (hc : c < 2 ^ 27) (hls : ls < fs'.atoms.nls) (hls' : ls < 2 ^ 32)
    {f : W → W → List W} {Q : SR → St σ → Prop} (hQ : ∀ h r s', RE r tr s' → Q (.brk (f h r)) s') :
    wp ((Nm.l_intern C 6 (nw c) (nw ls) 0).call (fun w => PM.popS List.tail (((Fd C Nm.prog (nm [109, 95, 103, 101, 110, 101, 114, 97, 108]) [w, base]).call (fun w_1 => PM.pure (SR.norm (w :: f w w_1))) PM.throw).seqS fun x => PM.pure (SR.brk x))) PM.throw) Q X s1 := by
  refine wp_callC hS.clk (fun _ => intern_const K.H.env hS.st.pre.pre.dec hc hls hls') ?_
  rintro w s2 hc2 ⟨v, fs2, I2, ty2, ⟨g1, hv, g2, rfl⟩, g3⟩
  have hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty' s1.mem s1.ffi I' fs' ty2 b' s2 I2 fs2 := .eng hS.st.pre g3 (.move (Mv.intern hS.wf hS.st.pre.pre.cok (r := .const c ls) hls rfl (by simp) g1))
  obtain ⟨hS2, hls2, -⟩ := hS.conC hls hc2 hm
  have ev : absV fs2 v = .const (fs2.atoms.name c) (fs2.atoms.lvls ls) := hS2.wf.absV_eq g2
  refine wp_popS (wp_seqS (wp_callC hc2 (fun hc => by
    rw [Fd_mgeneral hctx]
    exact general_wp (Sx := Sx) K.H K.wg K.M (hS2.ini K hc) hv (fun env _ => by rw [ev]; exact .refl _) hS2.stk hS2.hb K.bt hS2.refs (hS2.rea K)) fun y s5 hc5 hw => wp_pure (wp_pure (hQ _ _ _ (hS2.fin hc5 hw)))))

/-- The kind says what the environment has. -/
theorem defn_at {env : ConLeche.Env} {fs : State} (h : EnvAt env fs) {c : Nat} (hk : (fs.ct c).kind = 2) (hv : (fs.ct c).val < fs.nodes.size) (hwf : fs.WF) :
    ∃ cv value hint, env.find? (fs.atoms.name c) = some (.defnInfo cv value hint) ∧ (fs.ct c).lps = cv.levelParams ∧ (fs.ct c).nlps = cv.levelParams.length ∧ absN fs.atoms fs.nodes (fs.ct c).val = value := by
  obtain ⟨t, h1, h2, h3⟩ := h
  have e := h1.ct c (.inl (by omega))
  have h4 := NM.L2.CtOK'.kind h3 c
  rw [e, hk, h1.atoms.name] at h4
  cases hf : env.find? (fs.atoms.name c) with
  | none => rw [hf] at h4; exact absurd h4 (by decide)
  | some ci =>
    rw [hf] at h4
    cases ci with
    | defnInfo cv value hint =>
      obtain ⟨q1, q2, -, q4⟩ := NM.L2.CtOK'.defn h3 c cv value hint (by rw [h1.atoms.name]; exact hf)
      rw [e] at q1 q2 q4
      exact ⟨cv, value, hint, rfl, q1, q2, (h1.absN hwf hv).symm.trans q4⟩
    | _ => simp [NM.L2.kindOf] at h4

/-- **A `Nat` operation**: on two numbers it is computed, `x + (k + 1)` is a successor; with fewer arguments it is a value. -/
theorem defNat_wp (K : RC) {r tr hk n e sp kn c0 : W} {s1 : St σ} (h : CI kn ((sp - base) >>> (2 : Nat)) sp tr n e s1) (hk2 : kn = 2) (hb0 : ld8 C s1.mem (272730423296 + (n &&& 4095)) = some c0) {Q : SR → St σ → Prop} (hQ : CQ Q)
    (hn : ∀ {r : W} {s' : St σ}, CI kn ((sp - base) >>> (2 : Nat)) sp tr n e s' → Q (.norm [kn, (sp - base) >>> (2 : Nat), sp, r, tr, base, hk, n, e]) s') :
    wp (defNat C [r, tr, base, hk, n, e] sp kn c0) Q X s1 := by
  dsimp only [defNat]
  have h0 := h
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hls, hls', rfl, rfl, rfl, hna, hkn⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  have cfg := K.H.cfg hP.tab
  have hbb := hS.hb
  have hhi := hS.top.hi
  have hlo := K.bt.lo
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have hkc : (fs'.ct c).kind = 2 := by
    obtain ⟨w, w1, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hc
    have w3 := q.kind.2
    exact nw_inj (by omega) (by decide) (hkn.symm.trans hk2)
  refine wp_ite (fun _ => wp_pure (hn h0)) fun q1 => wp_ite (fun q2 => ?_) fun _ => wp_pure (hn h0)
  obtain ⟨hc12, hc0⟩ : c < 4096 ∧ c0 ≠ 0 := by
    by_cases a1 : nw c < 4096
    · by_cases a2 : c0 = 0
      · exact absurd (by simp only [a2, ne_eq, not_true_eq_false, ite_false]; exact BitVec.and_zero) q1
      · exact ⟨by rw [BitVec.lt_def, nw_toNat (by omega)] at a1; exact a1, a2⟩
    · exact absurd (by simp only [List.getD_cons_zero, List.getD_cons_succ, a1, ite_false]; exact BitVec.zero_and) q1
  obtain rfl : ls = 0 := nw_inj (by omega) (by decide) q2
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS.st.pre.open K.H.ma
  obtain ⟨op, M, hop, hM, hcM⟩ : ∃ op M, ld8 C s1.mem (272730423296 + nw c) = some (nw (op + 1)) ∧ opNs[op]? = some M ∧ fs'.atoms.name c = M := by
    obtain ⟨o, o1, o2⟩ := hW.fix.ot c hc12
    have e1 : (nw c &&& 4095 : W) = nw c := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, nw_toNat (by omega), show (4095 : W).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have e2 : otA c = 272730423296 + nw c := by
      apply BitVec.eq_of_toNat_eq
      rw [otA_nat hc12, BitVec.toNat_add, nw_toNat (by omega), show (272730423296 : W).toNat = 272730423296 from rfl]; omega
    rw [e1, ← e2, o1] at hb0
    rcases o2 with rfl | ⟨i, M, rfl, i2, i3⟩
    · exact absurd (Option.some.inj hb0).symm hc0
    · exact ⟨i, M, by rw [← e2]; exact o1, i2, i3⟩
  subst hcM
  refine wp_seqI (fun ys s2 => s2 = s1 ∧ ys = [kn, (b' - base) >>> (2 : Nat), b', r, tr, base, hk, nw c, nw 0]) (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
  · refine wp_seqS (wp_callC hS.clk (fun _ => mobj_wp (Sx := Sx) (v0 := v0) K.H hS.st.pre.dec hc hls hls' hS.stk hS.hb K.bt hS.refs) ?_)
    intro w s2 hc2 hw
    exact wp_pure (wp_pure (hQ.brk (hS.fin hc2 (hw.imp fun ty2 I2 fs2 _ h => ⟨_, h, .refl _ _⟩))))
  rintro ys s2 ⟨rfl, rfl⟩
  refine wp_ite (fun q3 => ?_) fun _ => wp_pure (hn h0)
  have hl : ws.length = 2 := nw_inj (by omega) (by decide) (hna.symm.trans q3)
  have two : ∀ {α : Type} {l : List α}, l.length = 2 → ∃ x y, l = [x, y] := fun {α l} h => match l, h with | [x, y], _ => ⟨x, y, rfl⟩
  obtain ⟨r1, r2, rfl⟩ := two hl
  obtain ⟨V1, V2, rfl⟩ := two (hS.refs.1.symm.trans hl)
  obtain ⟨a1, V', a2, a3⟩ := hS.arg (j := 0) rfl
  obtain rfl : V1 = V' := Option.some.inj a2
  obtain ⟨b1, V', b2, b3⟩ := hS.arg (j := 1) rfl
  obtain rfl : V2 = V' := Option.some.inj b2
  have hsl := hS.stk.len
  have hsl : SSBn + 4 * 2 ≤ b'.toNat := hsl
  have es1 : b' - 4 = stA b' 0 := by have := stA_sub (sp := b') (j := 0) (by omega) (by decide); rw [← this]; simp [nw]
  have es2 : b' - 8 = stA b' 1 := by
    rw [← stA_sub (sp := b') (j := 1) (by omega) (by decide)]
    show b' - 8 = b' - 4 - 4
    rw [BitVec.sub_sub]; rfl
  have hl0 : ∀ {t : State}, t.WF → t.atoms.lvls 0 = [] := fun h => h.atoms.lvls0
  have hadd : ∀ env, EnvAt env fs' → (env.find? (fs'.atoms.name c)).isSome = true := fun env henv => by
    obtain ⟨w, -, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hc
    obtain ⟨cv, value, hint, g, -⟩ := defn_at henv hkc (by rw [hP.nsz.1]; exact (q.val hkc).2) hwf
    rw [g]; rfl
  have hw1 : ld32 C s2.mem (b' - 4) = some r1 := by rw [es1]; exact a1
  have hw2 : ld32 C s2.mem (b' - 8) = some r2 := by rw [es2]; exact b1
  have hreaN := hS.rea K
  rw [hl0 hwf] at hreaN
  show wp ((Fd C Nm.prog (nm [109, 95, 110, 97, 116]) [nw c, b']).call _ _) _ _ _
  refine wp_callC hS.clk (fun hc' => by
    rw [Fd_mnat hctx]
    exact nat_wp (Sx := Sx) (v0 := v0) (s := s2.dec) K.H K.M (hS.ini K hc') hop hM hw1 hw2 a3 b3 hreaN) ?_
  rintro w s3 hc3 ⟨ty3, I3, fs3, hm3, hw⟩
  obtain ⟨hS3, hls3, hct3⟩ := hS.conC hls hc3 hm3
  have hP3 := hS3.st.pre.pre
  refine wp_popS (wp_seqI (fun ys s4 => s4 = s3 ∧ ys = [0, kn, (b' - base) >>> (2 : Nat), b', r, tr, base, hk, nw c, nw 0]) (wp_ite (fun q => wp_pure ⟨rfl, by rw [show w = 0 from q]⟩) fun q => ?_) ?_)
  · obtain ⟨R, r1, r2⟩ := hw.resolve_left q
    have hS4 := hS3.toBase (s2 := ⟨upd1 s3.mem GSS base, s3.clock, s3.ffi⟩) (Cur2 := .app R []) K (fun env henv => by
      rw [hl0 hS3.wf, hm3.later.atoms.name]; exact (r2 env henv).trans (NM.eqv_nil_app _).red) rfl rfl hc3
    exact wp_st64 hP3.ss.2 (wp_pure (hQ.cont ⟨ty3, base, I3, fs3, [], [], 1, R, hS4, rfl, .ref r1⟩))
  rintro ys s4 ⟨rfl, rfl⟩
  have hla := hS.top.al
  have hreaN := hS3.rea K
  rw [hl0 hS3.wf] at hreaN
  have hc3k : (fs3.ct c).kind = 2 := by rw [hct3]; exact hkc
  have hadd3 : ∀ env, EnvAt env fs3 → (env.find? (fs3.atoms.name c)).isSome = true := fun env henv => by
    rw [hm3.later.atoms.name]; exact hadd env (henv.back hm3.later)
  obtain ⟨o, o1, o2⟩ : ∃ o, ld8 C s4.mem (272730423296 + nw c) = some o ∧ (o = 1 → natAddName = fs3.atoms.name c) := by
    obtain ⟨σm3, mp3, ep3, sh3, -, hW3, -⟩ := hS3.st.pre.open K.H.ma
    obtain ⟨o, o1, o2⟩ := hW3.fix.ot c hc12
    have e2 : otA c = 272730423296 + nw c := by
      apply BitVec.eq_of_toNat_eq
      rw [otA_nat hc12, BitVec.toNat_add, nw_toNat (by omega), show (272730423296 : W).toNat = 272730423296 from rfl]; omega
    refine ⟨o, by rw [← e2]; exact o1, fun q => ?_⟩
    subst q
    rcases o2 with o2 | ⟨i, M, i1, i2, i3⟩
    · exact absurd o2 (by decide)
    · have hi : i < 14 := (List.getElem?_eq_some_iff.mp i2).1
      obtain rfl : i = 0 := by have q : 1 = i + 1 := nw_inj (by decide) (by omega) i1; omega
      exact (Option.some.inj i2).trans i3.symm
  obtain ⟨a1, V', a2, a3⟩ := hS3.arg (j := 0) rfl
  obtain rfl : V1 = V' := Option.some.inj a2
  obtain ⟨b1, V', b2, b3⟩ := hS3.arg (j := 1) rfl
  obtain rfl : V2 = V' := Option.some.inj b2
  refine wp_seqS ?_
  show wp ((Fd C Nm.prog (nm [109, 95, 97, 100, 100, 115, 117, 99, 99]) [nw c, b']).call _ _) _ _ _
  refine wp_callC hc3 (fun hc' => by
    rw [Fd_maddsucc hctx]
    exact addsucc_wp (Sx := Sx) (v0 := v0) (s := s4.dec) K.H K.M (hS3.ini K hc') hc rfl o1 o2 hadd3 (by omega) (by rw [es1]; exact a1) (by rw [es2]; exact b1) a3 b3 hreaN) ?_
  rintro w s5 hc5 ⟨ty5, I5, fs5, hm5, hw⟩
  obtain ⟨hS5, hls5, hct5⟩ := hS3.conC hls3 hc5 hm5
  refine wp_pure (wp_ite (fun _ => wp_pure ?_) fun q => ?_)
  · exact hn ⟨ty5, b', I5, fs5, _, _, c, 0, hS5, hc, hls5, hls', rfl, rfl, rfl, hna, by rw [hct5, hct3]; exact hkn⟩
  obtain ⟨v, hv, rfl, hF⟩ := hw.resolve_left q
  have hP5 := hS5.st.pre.pre
  have hbt := K.bt
  have hba := hbt.al
  obtain ⟨m1, g1, g2, -, -, g5⟩ := hS5.st.pre.push (Sx := Sx) (v0 := v0) (kb := base) (a := base) K.H.env hba hlo (by omega) (Nat.le_refl _) (I5.V v)
  have hm6 := g5 ⟨m1, s5.clock, s5.ffi⟩ rfl rfl
  have b4 : (base + 4).toNat = base.toNat + 4 := by rw [BitVec.toNat_add, show (4 : W).toNat = 4 from rfl]; omega
  obtain ⟨hm7, k7⟩ := hm6.pre.top (Sx := Sx) (v0 := v0) (kb := base) (b' := base + 4) (s' := ⟨upd1 m1 GSS (base + 4), s5.clock, s5.ffi⟩) K.H.env ⟨by omega, by omega, by omega⟩ rfl rfl
  have hS7 := hS5.move (Cur2 := .app (.const natSuccName []) [absV fs5 v]) (ws2 := [I5.V v]) (Ds2 := [absV fs5 v]) (s2 := ⟨upd1 m1 GSS (base + 4), s5.clock, s5.ffi⟩) hc5 (hm6.trans hm7 (Nat.le_refl _)) (Nat.le_refl _)
    (Stk.push (ws := []) (m := m1) (.nil hlo) hba (fun c c1 c2 c3 => k7 c c2 c1) (by
      show ld32 C _ base = _
      rw [k7 base hba hlo]; show ld32 C m1 base = _; rw [g2, lo32_small (by have := (hP5.v28 hv).2; omega)]) b4) b4 ⟨rfl, fun j w V q q' => by
      cases j with
      | zero => obtain rfl := Option.some.inj q; obtain rfl := Option.some.inj q'; exact .val hv rfl
      | succ j => exact nomatch q⟩ (by rw [hl0 hS5.wf, hm5.later.atoms.name]; exact hF)
  have cfg7 := K.H.cfg hS7.st.pre.pre.tab
  refine wp_upd (by exact g1) (wp_st64 hP5.ss.2 (wp_ev (by exact cfg7.succ.1.1) (wp_seqS (wp_callC hc5 (fun _ => mobj_wp (Sx := Sx) (v0 := v0) K.H hS7.st.pre.dec cfg7.succ.1.2 hS7.wf.atoms.nls (by decide) hS7.stk hS7.hb K.bt hS7.refs) ?_))))
  intro w s8 hc8 hw
  rw [cfg7.succ.2, hl0 hS7.wf] at hw
  exact wp_pure (wp_pure (hQ.brk (hS7.fin hc8 (hw.imp fun ty2 I2 fs2 _ h => ⟨_, h, .refl _ _⟩))))

/-- **δ**: the body under the instance. -/
theorem defDelta_wp (K : RC) {kn na sp r tr hk : W} {c ls : Nat} {s1 : St σ} (hS : RS ty' b' I' fs' s1 ws Ds (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) tr) (hc : c < 2 ^ 27) (hkc : (fs'.ct c).kind = 2)
    (hls : ls < fs'.atoms.nls) (hls' : ls < 2 ^ 32) (hlen : (fs'.ct c).nlps = (fs'.atoms.lvls ls).length) {Q : SR → St σ → Prop} (hQ : CQ Q) :
    wp (defDelta C [kn, na, sp, r, tr, base, hk, nw c, nw ls]) Q X s1 := by
  dsimp only [defDelta]
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  obtain ⟨w, w1, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hc
  have hval := q.val hkc
  rw [← hP.nsz.1] at hval
  have hdef : ∀ env, EnvAt env fs' → MRed env (rowsA fs') (.app (.const (fs'.atoms.name c) (fs'.atoms.lvls ls)) Ds) (.app (clo (absN fs'.atoms fs'.nodes (fs'.ct c).val) (NM.Inst.mk' (fs'.ct c).lps (fs'.atoms.lvls ls)) []) Ds) := fun env henv => by
    obtain ⟨cv, value, hint, d1, d2, d3, d4⟩ := defn_at henv hkc hval.2 hwf
    rw [d2, d4]
    exact NM.step_delta d1 (by rw [← d3]; exact hlen.symm) _
  refine wp_ev (a := w) (by exact w1) (wp_ev (by exact q.lps.1) (wp_ev (a := w) (by exact w1) (wp_ev (by exact hval.1) (wp_popS ?_))))
  refine wp_seqI (fun ys s4 => ∃ x e ty4 I4 fs4 ii, ys = [x, kn, na, sp, r, tr, base, 0, I4.N (fs'.ct c).val, e] ∧ fs4.nodes = fs'.nodes ∧
    RS ty4 b' I4 fs4 s4 ws Ds (.app (clo (absN fs4.atoms fs4.nodes (fs'.ct c).val) (fs4.atoms.inst ii) []) Ds) tr ∧ EnvM ty4.pool.ms.at_ I4 fs4 e ii []) ?_ ?_
  rotate_left
  · rintro ys s4 ⟨x, e, ty4, I4, fs4, ii, rfl, k1, hS4, he4⟩
    exact wp_pure (hQ.cont ⟨ty4, b', I4, fs4, ws, Ds, 0, _, hS4, rfl, .node ⟨_, ii, [], by rw [k1]; exact hval.2, rfl, he4, rfl⟩⟩)
  refine wp_ite (fun q2 => wp_pure ?_) fun q2 => ?_
  · obtain rfl : ls = 0 := nw_inj (by omega) (by decide) q2
    refine ⟨_, _, ty', I', fs', 0, rfl, rfl, hS.red fun env henv => ?_, .nil rfl⟩
    have := hdef env henv
    have e0 : (fs'.ct c).lps = [] := by
      obtain ⟨cv, value, hint, d1, d2, d3, d4⟩ := defn_at henv hkc hval.2 hwf
      rw [d2]; refine List.eq_nil_of_length_eq_zero ?_
      rw [← d3, hlen, hwf.atoms.lvls0]; rfl
    rw [e0] at this
    rw [hwf.atoms.inst0]; exact this
  have hIP : InstP C s1.mem fs'.atoms (Lp c) (fs'.ct c).lps ls := ⟨hP.rep.2.1 _ _ q.lps.2, hls⟩
  refine wp_seqS (wp_callC hS.clk (fun _ => inst_fr K.H.env hP.dec hls hIP) ?_)
  rintro x s4 hc4 ⟨i, fs4, ty4, ⟨g1, rfl, hi32, hin, g2, g3, -⟩⟩
  have hm4 : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b' ty' s1.mem s1.ffi I' fs' ty4 b' s4 I' fs4 := .eng hS.st.pre g1 (.move g3)
  have hS4 := (hS.red hdef).call hc4 hm4
  have hwf4 := hS4.wf
  have hP4 := hS4.st.pre.pre
  rw [← hm4.later.absN hwf hval.2, ← g2] at hS4
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := hS4.st.pre.open K.H.ma
  refine wp_pure (wp_seqS (wp_callC hc4 (fun _ => m_new_wp (s := s4.dec) hP4.evc.hX hmp hW.hi (a := 16) (by decide)) ?_))
  rintro cc s5 hc5 ⟨z, hz, rfl, hz2, hm1, hf1⟩
  obtain rfl : z = 2 := hz
  have hj : mp < 2 ^ 29 := by omega
  refine wp_pure ?_
  show wp (PM.upd _ _) _ _ _
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
  rw [madr hj, MA4 hj, MA8 hj]
  obtain ⟨m1, b1, b2, b3, b4⟩ := st32_obj (m := s5.mem) K.H.dom hj (show 0 < 2 * 2 by decide) (by omega) (nw i)
  obtain ⟨m2, c1, c2, c3, c4⟩ := st32_obj (m := m1) K.H.dom hj (show 1 < 2 * 2 by decide) (by omega) 0
  obtain ⟨m3, d1, d2, d3, d4⟩ := st32_obj (m := m2) K.H.dom hj (show 2 < 2 * 2 by decide) (by omega) 0
  rw [lo32_small (by rw [nw_toNat hi32]; exact hi32)] at b2
  have hst := hS4.st.pre.alloc2 (Sx := Sx) (v0 := v0) (s6 := s5) (m4 := m3) (k := s5.clock) (e := ⟨.chunk i [], 2⟩) K.H hle hW hz2 hm1 hf1 (fun q hq => by rw [d4 q hq, c4 q hq, b4 q hq]) rfl
    ⟨[], 0, 0, [], [], (d3 0 (by decide) (by decide)).trans ((c3 0 (by decide) (by decide)).trans b2), (d3 1 (by decide) (by decide)).trans c2, d2, fun j w q => by simp at q, hin, hi32, by decide, ⟨rfl, fun j w V q => by simp at q⟩, .nil rfl, rfl, .inl rfl⟩
  refine wp_upd (by exact b1) (wp_upd (by exact c1) (wp_upd (by exact d1) (wp_pure ?_)))
  have hS6 := hS4.call (s2 := ⟨m3, s5.clock, s5.ffi⟩) hc5 hst
  exact ⟨_, _, _, I', fs4, i, rfl, hm4.nodes, hS6, .chunk hj rfl hin (MSt.set_self _ _ _)⟩

/-- **δ**: the body under the instance; before that the state memo is asked. -/
theorem defR1_wp (K : RC) {kn na sp r tr hk n e : W} {s1 : St σ} (h : CI kn na sp tr n e s1) (hk2 : kn = 2) {Q : SR → St σ → Prop} (hQ : CQ Q)
    (hn : ∀ {na r tr : W} {s' : St σ}, CI kn na sp tr n e s' → Q (.norm [kn, na, sp, r, tr, base, hk, n, e]) s') :
    wp (defR1 C [kn, na, sp, r, tr, base, hk, n, e]) Q X s1 := by
  dsimp only [defR1]
  have h0 := h
  obtain ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hls, hls', rfl, rfl, rfl, rfl, rfl⟩ := h
  have hP := hS.st.pre.pre
  have hwf := hS.wf
  have cfg := K.H.cfg hP.tab
  have hbb := hS.hb
  have hhi := hS.top.hi
  have hlo := K.bt.lo
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  obtain ⟨w, w1, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hc
  have hkc : (fs'.ct c).kind = 2 := nw_inj (by have := q.kind.2; omega) (by decide) hk2
  obtain ⟨cs, g1, -⟩ := cfg.size
  obtain ⟨cg, g2, -⟩ := cfg.get
  refine wp_ev (by exact g1.1) (wp_ev (by exact g2.1) (wp_seqI (fun ys s2 => s2 = s1 ∧ ys = [nw (fs'.ct c).kind, nw ws.length, b', r, tr, base, hk, nw c, nw ls]) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => ?_) ?_))
  · exact const_general K hS hc hls hls' (f := fun h r => [nw (fs'.ct c).kind, nw ws.length, b', r, tr, base, hk, nw c, nw ls]) fun h r s' he => (hQ.brk he : Q _ s')
  rintro ys s2 ⟨rfl, rfl⟩
  obtain ⟨l1, l2⟩ := K.H.ct.rd.len ty' b' s2 I' fs' ls hP hls
  obtain ⟨fl, fl1, -⟩ := q.flags
  refine wp_ev (a := w) (by exact w1) (wp_ev (by exact q.nlps.1) (wp_ev (by exact l1) (wp_ite (fun q1 => ?_) fun _ => wp_pure (hn h0))))
  have hlen : (fs'.ct c).nlps = (fs'.atoms.lvls ls).length := nw_inj q.nlps.2 l2 q1
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := fl) (by exact fl1) ?_)
  -- the state memo
  refine wp_seqI (fun ys s3 => ∃ r tr ty3 I3 fs3 ws3 Ds3, ys = [nw (fs'.ct c).kind, nw ws.length, b', r, tr, base, hk, nw c, nw ls] ∧ RS ty3 b' I3 fs3 s3 ws3 Ds3 (.app (.const (fs3.atoms.name c) (fs3.atoms.lvls ls)) Ds3) tr ∧
    ls < fs3.atoms.nls ∧ fs3.ct = fs'.ct ∧ fs3.atoms.lvls ls = fs'.atoms.lvls ls) (wp_ite (fun _ => wp_pure ⟨r, tr, ty', I', fs', ws, Ds, rfl, hS, hls, rfl, rfl⟩) fun _ => ?_) ?_
  · have hlw : ws.length < 2 ^ 32 := by omega
    show wp ((Fd C Nm.prog (nm [109, 95, 109, 101, 109, 111]) [nw c, nw ls, nw ws.length, tr]).call _ _) _ _ _
    refine wp_callC hS.clk (fun hc' => by
      rw [Fd_mmemo hctx]
      exact memo_wp (Sx := Sx) (v0 := v0) (s := s2.dec) (kb := base) K.H K.M hS.st.pre.dec (hS.vok K) (Nat.le_of_lt hc') hc hls hls' (by omega) hlen hS.stk hS.refs (hS.rea K) (Nat.le_refl _) hlw hS.trl.lt hbb.symm) ?_
    rintro x s3 hc3 ⟨ty3, I3, fs3, ws3, Ds3, y, hm, hS3, hl3, hR3, hF3, hy, hx⟩
    have htk : Ds3.take ws.length = Ds3 := List.take_of_length_le (by rw [← hR3.1, hl3]; exact Nat.le_refl _)
    rw [htk] at hx
    have hS4 := hS.move hc3 hm (Nat.le_refl _) hS3 (by rw [hl3]; exact hbb) hR3 hF3
    refine wp_popS ?_
    rcases hx with ⟨x0, -, R, r1, r2⟩ | ⟨rfl, hx⟩
    · refine wp_seqS (wp_ite (fun c => absurd c x0) fun _ => wp_st64 hS4.st.pre.pre.ss.2 (wp_pure ?_))
      have hS5 := hS4.toBase (s2 := ⟨upd1 s3.mem GSS base, s3.clock, s3.ffi⟩) K r2 rfl rfl hc3
      exact hQ.brk ⟨ty3, I3, fs3, R, hc3, hS5.st, r1, hS5.fact, hS5.trl⟩
    · refine wp_seqS (wp_ite (fun _ => wp_pure ?_) fun c => absurd rfl c)
      have e1 := hm.later.atoms.lvls ls hls
      have e2 : ls < fs3.atoms.nls := Nat.lt_of_lt_of_le hls hm.later.atoms.nls
      refine wp_ev (a := y) (by exact hy) (wp_ite (fun _ => wp_pure ⟨r, tr, ty3, I3, fs3, ws3, Ds3, rfl, ?_, e2, hm.le.ct, e1⟩) fun c => wp_pure ⟨r, y, ty3, I3, fs3, ws3, Ds3, rfl, ?_, e2, hm.le.ct, e1⟩)
      · rw [e1, hm.later.atoms.name]; exact hS4
      · rw [e1, hm.later.atoms.name]
        obtain ⟨j, z, hj, rfl, hat⟩ := hx.resolve_left c
        exact ⟨hS4.clk, hS4.st, hS4.stk, hS4.hb, hS4.refs, hS4.fact, .cons hj hat (.refl _ _) hS4.trl⟩
  rintro ys s3 ⟨r, tr, ty3, I3, fs3, ws3, Ds3, rfl, hS3, hls3, hct3, hlv3⟩
  exact defDelta_wp K hS3 hc (by rw [hct3]; exact hkc) hls3 hls' (by rw [hlv3, hct3]; exact hlen) hQ
end
end ConPanqueque.Lift.Stores
