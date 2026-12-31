import ConPanqueque.Lift.Trial.McNum
import ConPanqueque.Lift.Trial.McInner
import ConPanqueque.Lift.Trial.McStab

/-!
# Trial: the operands of `m_nat`

**`inarg_wp`** (`m_inarg`), **`opnd_wp`** (`m_opnd`), **`opndw_wp`** (`m_opndw`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natLitStored natOpResult natName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD mkNatM mkNatK natRes2 rawNat2)
open NM (MRed Eqv Eqvs clo uses Val natResult)

variable {σ : Type}

theorem Fd_minarg {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 105, 110, 97, 114, 103]) [a, b] = Nm.l_m_inarg C a b := by unfold Fd; rw [Nm.F_m_inarg h]; rfl
theorem Fd_mnum {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 110, 117, 109]) [a] = Nm.l_m_num C a := by unfold Fd; rw [Nm.F_m_num h]; rfl
theorem Fd_mopnd {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 111, 112, 110, 100]) [a, b, c, d] = Nm.l_m_opnd C a b c d := by unfold Fd; rw [Nm.F_m_opnd h]; rfl
theorem Fd_mopndw {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c d e : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 111, 112, 110, 100, 119]) [a, b, c, d, e] = Nm.l_m_opndw C a b c d e := by unfold Fd; rw [Nm.F_m_opndw h]; rfl
theorem Fd_bgopnd {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c d : W) : Fd (σ := σ) C Nm.prog (nm [98, 103, 95, 111, 112, 110, 100]) [a, b, c, d] = Nm.l_bg_opnd C a b c d := by unfold Fd; rw [Nm.F_bg_opnd h]; rfl

/-- **An operation on two numbers**, under the names of the operations. -/
theorem op_fact {fs : State} {op : Nat} {M : Name} (hM : opNs[op]? = some M) (hn : fs.cfg.natLit = true) {X Y X' Y' R : Val} {a c : Nat} (hX : Fact fs X X') (hx : X'.rawNat? = some a) (hY : Fact fs Y Y') (hy : Y'.rawNat? = some c)
    (hR : ∀ env, EnvAt env fs → natResult env (natOpResult M a c) = some R) : Fact fs (.app (.const M []) [X, Y]) R := fun env q =>
  .natOp (ops_mem hM).1 (q.nat hn) (hX env q) hx (hY env q) hy (hR env q)

theorem lin_op {op : Nat} {M : Name} (hM : opNs[op]? = some M) (ho : ¬ (op = 4 ∨ op = 5)) (a c : Nat) : natOpResult M a c = some (.lit (.natVal (binF op a c))) := by rw [natOpR hM, ite_eq_right ho]
theorem LinOp.no45 {op : Nat} (h : LinOp op) : ¬ (op = 4 ∨ op = 5) := by unfold LinOp at h; omega

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- **`m_inarg`**: the number of an operand of the closure of an operation. -/
theorem inarg_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) (hnl : ∀ fs', Later fs fs' → fs'.cfg.natLit = true)
    {i : Nat} {V A1 A0 : Val} {N' : Name} (hi : i < 2 ^ 29) (hσ : ty.pool.ms.at_ i = some ⟨.cell V, 2⟩) (hin : InnerM V N' A1 A0) (hrea : Rea v0 fs V) {k : Nat} (hk : k < 2) :
    wp (Nm.l_m_inarg C (cref i) (nw k)) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (NumR (if k = 0 then A0 else A1))) X s := by
  have hN := Nat.le_of_lt h.clk
  have hwf := h.wf
  have hP := h.pre.pre
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.pre.open H.ma
  have hob := ObjOK.clo2 (hW.at (hle _ _ hσ)).1
  obtain ⟨-, x, y, r0, n, ii, l, -, a1, a2, -, a4, rfl, a6, a7, -⟩ := hob
  have hrE := hrea.feqv (hin.eqv fs)
  obtain ⟨f, x0, hd, y1, g, hd', h1, h2, h3, h4, e0, e1⟩ := hin.node hP a4 a7
  subst e0
  subst e1
  unfold Nm.l_m_inarg
  show wp (Nm.s_m_inarg C _ _).1 _ _ _
  dsimp only [Nm.s_m_inarg]
  rw [madr hi, MA4 hi, MA8 hi]
  -- the node of the operand
  refine wp_ev (by exact a1) (wp_ev (by exact a2) (wp_retS (wp_seqI (fun ys s1 => s1 = s ∧ ∃ q t, ys = [y, q, MA i 0, cref i, nw k] ∧ ld32 C s.mem (q <<< (4 : Nat) + 4) = some (I.N t) ∧ t < fs.nodes.size ∧
      (if k = 0 then clo (absN fs.atoms fs.nodes x0) (fs.atoms.inst ii) l else clo (absN fs.atoms fs.nodes y1) (fs.atoms.inst ii) l) = clo (absN fs.atoms fs.nodes t) (fs.atoms.inst ii) l) ?_ ?_)))
  · refine wp_ite (fun q => ?_) fun q => wp_ev (by exact h1.2.1) (wp_pure ?_)
    · obtain rfl : k = 0 := nw_inj (by omega) (by decide) q
      exact wp_pure ⟨rfl, _, x0, rfl, h1.2.2.1, h3, rfl⟩
    · have : k ≠ 0 := fun e => q (by rw [e]; rfl)
      exact ⟨rfl, _, y1, rfl, h2.2.2.1, h4, by rw [ite_eq_right this]⟩
  rintro ys s1 ⟨rfl, q, t, rfl, t1, t2, t3⟩
  have hrt : Rea v0 fs (clo (absN fs.atoms fs.nodes t) (fs.atoms.inst ii) l) := by
    rw [← t3]
    refine hrE.arg ?_
    split
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    · exact List.mem_cons_self
  rw [t3]
  have hpin := h.pre.pin (Sx := Sx) (v0 := v0) (s' := s1.dec) H.env H.ma hle hW hmp rfl rfl
  refine wp_ev (by exact t1) ?_
  show wp ((Fd C Nm.prog _ [I.N t, y]).call _ _) _ _ _
  rw [Fd_mref hctx]
  refine wp_callC (N := N) hN (fun hc => m_ref_wp (Sx := Sx) H (hpin.ini h.v0 hc) t2 a6 hrt) fun w s2 hc2 hw => ?_
  obtain ⟨ty2, I2, fs2, hm2, R, hR, hf⟩ := hw
  have hm2 := hpin.trans hm2 (Nat.le_refl _)
  refine wp_popS ?_
  show wp ((Fd C Nm.prog _ [w]).call _ _) _ _ _
  rw [Fd_mnum hctx]
  have hd := hm2.trans (hm2.pre.same (Sx := Sx) (v0 := v0) b (s' := s2.dec) rfl rfl) (Nat.le_refl _)
  refine wp_callC hc2 (fun hc => num_wp H M (hd.ini h.v0 hc) (fun fs' q => hnl fs' (hm2.later.trans q)) hR ((hm2.rea hwf h.v0 hrt).feqv hf)) fun w3 s3 _ hw => wp_pure ?_
  obtain ⟨ty3, I3, fs3, hm3, hw⟩ := hw
  refine ⟨ty3, I3, fs3, hd.trans hm3 (Nat.le_refl _), hw.imp_right ?_⟩
  rintro ⟨R', n', q1, q2, q3⟩
  exact ⟨R', n', (hf.fact.later hm3.later hm2.pre.pre.wf).trans q1, q2, q3⟩

/-- A value that is the literal `n` is read as `n`. -/
theorem raw_lit {fs : State} (hwf : fs.WF) {v n : Nat} (hv : VOK fs v) (h : absV fs v = .lit (.natVal n)) : rawNat2 fs v = some n := by
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  rw [hwf.absV_eq hr] at h
  unfold rawNat2; rw [NM.L2.rowD_of hr]
  generalize fs.vals[v]'hv.2 = r at h
  cases r with
  | lit k x =>
    have h : NM.Val.lit (fs.atoms.lit k x) = _ := h
    injection h with h
    dsimp only; rw [h]
  | _ => simp only [absRow] at h; first | contradiction | (split at h <;> first | contradiction | simp at h) | simp at h

theorem res_lit {n v : Nat} {fs fs' : State} (hwf : fs.WF) (hc : fs.COK) (h : Runs (fun _ => natRes2 litOps (some (.lit (.natVal n)))) fs (some v) fs') : absV fs' v = .lit (.natVal n) := by
  obtain ⟨N, seg, hh, -, h⟩ := h
  have h := h (N, N) (Nat.le_refl _) (Nat.le_refl _) []
  dsimp only at h
  unfold natRes2 at h
  dsimp only at h
  unfold mkNatK at h
  obtain ⟨v', s1, _, _, _, h1, h2⟩ := kbind_ok h
  obtain ⟨e, rfl⟩ := kpure_ok h2
  obtain rfl := Option.some.inj e
  exact (mkNat_plain hwf hc (lift_ok h1)).2.2

/-- The words of a cell change in one step. -/
theorem MPre.cell2 (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {i : Nat} {V : Val} (hi : i < 2 ^ 29) (hσ : ty.pool.ms.at_ i = some ⟨.cell V, 2⟩) {k r : W} (h32 : k.toNat < 2 ^ 32)
    (hd : (k = 3 ∨ k = 7) ∧ (∃ R, RefM ty.pool.ms.at_ I fs r R ∧ Fact fs V R) ∨ k = 5 ∧ RefM ty.pool.ms.at_ I fs r V) :
    ∃ m1 m2, st32 C s.mem (MA i 0) k = some m1 ∧ st32 C m1 (MA i 3) r = some m2 ∧ ∀ s' : St σ, s'.mem = m2 → s'.ffi = s.ffi →
      ∃ ty', MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I fs := by
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hwf := h.pre.wf
  have up : ∀ {R}, RefM ty.pool.ms.at_ I fs r R → RefM σm I fs r R := fun q => q.mono hle (fun _ _ => rfl) (.refl _) hwf
  have hr : r.toNat < 2 ^ 32 := by
    rcases hd with ⟨-, R, c, -⟩ | ⟨-, c⟩
    · exact (h.pre.ref32 c).1
    · exact (h.pre.ref32 c).1
  obtain ⟨m1, m2, g1, g2, g3, g4, g5⟩ := cell_set H.dom hW hwf hi (hle _ _ hσ) (k := k) (r := r) ⟨h32, hr⟩ (by
    rcases hd with ⟨a, R, c, d⟩ | ⟨a, c⟩
    · exact .inl ⟨a, R, up c, d⟩
    · exact .inr (.inl ⟨a, up c⟩))
  obtain ⟨-, -, -, r3⟩ := hW.at (hle _ _ hσ)
  have r3 : i + 2 ≤ mp := r3
  have hhi := hW.hi
  refine ⟨m1, m2, g1, g2, fun s' e1 e2 => ⟨_, h.own H.env H.ma (by rw [e2]; exact .refl _) (fun q hq => by rw [e1]; exact g5 q fun c => hq (by unfold MaOwn; omega)) (by rw [e1]; exact g3) ?_ hle⟩⟩
  unfold ld64 at hmp ⊢; rw [e1, g5 MPc (by have := MPc_nat; omega)]; exact hmp

/-- **`m_opnd`**: an operand that is itself an operation on two small numbers is computed, and its cell keeps the result. -/
theorem opnd_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hnl : fs.cfg.natLit = true)
    {i op : Nat} {V A1 A0 R1 R0 : Val} {M : Name} (hi : i < 2 ^ 29) (hσ : ty.pool.ms.at_ i = some ⟨.cell V, 2⟩) (hin : InnerM V M A1 A0) (hM : opNs[op]? = some M) (ho : LinOp op) {x y : W} {a c : Nat}
    (hx : NumL fs.atoms x a) (hy : NumL fs.atoms y c) (hf1 : Fact fs A1 R1) (hr1 : R1.rawNat? = some a) (hf0 : Fact fs A0 R0) (hr0 : R0.rawNat? = some c) :
    wp (Nm.l_m_opnd C (cref i) (nw op) x y) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b fun w _ _ fs' => NumL fs'.atoms w (binF op a c)) X s := by
  have hwf := h.pre.wf
  unfold Nm.l_m_opnd
  show wp (Nm.s_m_opnd C _ _ _ _).1 _ _ _
  dsimp only [Nm.s_m_opnd]
  rw [madr hi]
  refine wp_retS ?_
  rw [Fd_nat_op hctx]
  refine wp_call ((nat_op_wp H.env H.cfg H.dB H.dS (s := s.dec) h.pre.dec hM hx hy fun q => absurd q (LinOp.no45 ho)).imp ?_ fun _ _ _ x => wp_throw x)
  intro z s1 he
  obtain ⟨v, fs1, I1, ty1, ⟨h1, h2, rfl⟩, h4⟩ := he
  obtain ⟨p, q⟩ := res_plain hwf h.pre.cok h1
  have ea : absV fs1 v = .lit (.natVal (binF op a c)) := res_lit hwf h.pre.cok (by rw [← lin_op hM (LinOp.no45 ho)]; exact h1)
  have hm1 := (h.same (Sx := Sx) (v0 := v0) b (s' := s.dec) rfl rfl).trans (MStep.eng (Sx := Sx) (v0 := v0) (h.same (Sx := Sx) (v0 := v0) b (s' := s.dec) rfl rfl).pre h4 (.move p.mv)) (Nat.le_refl _)
  have hwf1 := hm1.pre.pre.wf
  have hn1 : fs1.cfg.natLit = true := hm1.later.nat hnl
  have hF1 : Fact fs1 V (absV fs1 v) := ((hin.eqv fs1).fact).trans (op_fact hM hn1 (hm1.fact hwf hf1) hr1 (hm1.fact hwf hf0) hr0 q)
  refine wp_popS (wp_seqS (wp_call ((nat_num_eng H.cfg H.ct.mj (s := s1.dec) hm1.pre.pre.dec h2).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro x1 s2 ⟨rfl, hx1⟩
  rw [raw_lit hwf1 h2 ea] at hx1
  obtain ⟨-, hx1⟩ := hx1
  have hd := hm1.trans (hm1.pre.same (Sx := Sx) (v0 := v0) b (s' := s1.dec.dec) rfl rfl) (Nat.le_refl _)
  refine wp_pure (wp_seqS (wp_call ((litref_wp (Sx := Sx) (v0 := v0) hd.pre h2 hF1).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro w s3 ⟨ty3, I3, fs3, hm3, R, hR, hF3⟩
  have hx1 := hx1.mono hm3.later.atoms
  have hm3 := hd.trans hm3 (Nat.le_refl _)
  obtain ⟨m1, m2, g1, g2, g3⟩ := hm3.pre.cell2 (Sx := Sx) (v0 := v0) H hi (hm3.pm _ _ hσ) (k := 3) (r := w) (by decide) (.inl ⟨.inl rfl, R, hR, hF3⟩)
  obtain ⟨ty4, hm4⟩ := g3 ⟨m2, s3.clock, s3.ffi⟩ rfl rfl
  refine wp_pure (wp_upd (by exact g1) (wp_upd (m := m2) (by show st32 C m1 (MA i 0 + 12) w = some m2; rw [MA12 hi]; exact g2) (wp_pure ?_)))
  exact ⟨ty4, I3, fs3, hm3.trans hm4 (Nat.le_refl _), hx1⟩

/-- **`m_opndw`**: an operand that is an operation on larger numbers: a small number, or one in the scratch slot `j`. -/
theorem opndw_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs)
    {i op j : Nat} {V : Val} (hi : i < 2 ^ 29) (hσ : ty.pool.ms.at_ i = some ⟨.cell V, 2⟩) (ho : LinOp op) (hj : j < 2) {x y : W} {a c : Nat}
    (hx : NumL fs.atoms x a) (hy : NumL fs.atoms y c) :
    wp (Nm.l_m_opndw C (cref i) (nw op) x y (nw j)) (fun w s' => (∃ ty', MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I fs) ∧
      ((binF op a c < 2 ^ 32 ∧ w = nw (binF op a c)) ∨ (w = 1099511627776 ||| nw j ∧ RawAt C s'.mem j (binF op a c))) ∧ ∀ i n, i < 2 → i ≠ j → RawAt C s.mem i n → RawAt C s'.mem i n) X s := by
  obtain ⟨N0, off, L, keep, h1, h2, -⟩ := EPre.numL H.env h.pre
  have hr2 : ∀ {m m' : W → W} {i n : Nat}, i < 2 → (∀ q, ¬ MaOwn q → m' q = m q) → RawAt C m i n → RawAt C m' i n := fun {m m' i n} hi hm hr => hr.frame hi fun q hq => hm q fun c => by unfold MaOwn at c; omega
  have hRf : Ref X := h.pre.evc.hX 20
  unfold Nm.l_m_opndw
  show wp (Nm.s_m_opndw C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_m_opndw]
  rw [Fd_bgopnd hctx]
  refine wp_retS (wp_seqS (wp_call ((bg_opnd_wp hctx hD.reg H.dB H.dS hRf (s := s.dec) h1 ho hj (h2 _ _ hx) (h2 _ _ hy)).imp ?_ fun _ _ _ x => wp_throw x)))
  rintro w s1 ⟨g1, g2, -, g4, g5⟩
  obtain ⟨ty1, e1⟩ := Lit.EPre.scratch H.env h.pre (s' := s1) (by rw [g1]; exact .refl _) fun q hq => g2 q fun c => hq (.inl c)
  have hm1 := MStep.eng (Sx := Sx) (v0 := v0) h e1 (.refl)
  refine wp_pure (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure ⟨⟨ty1, hm1⟩, g4, g5⟩)))
  refine wp_call ((again_wp (Sx := Sx) (v0 := v0) (s := s1.dec) H (hm1.pre.same (Sx := Sx) (v0 := v0) b (s' := s1.dec) rfl rfl).pre hi (hm1.pm _ _ hσ)).imp ?_ fun _ _ _ x => wp_throw x)
  rintro - s2 ⟨⟨ty2, hm2⟩, -, g6⟩
  exact wp_pure (wp_pure ⟨⟨ty2, hm1.trans hm2 (Nat.le_refl _)⟩, g4.imp_right fun q => ⟨q.1, hr2 hj g6 q.2⟩, fun i n a b c => hr2 a g6 (g5 i n a b c)⟩)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.inarg_wp
#print axioms ConPanqueque.Lift.Stores.opnd_wp
#print axioms ConPanqueque.Lift.Stores.opndw_wp
