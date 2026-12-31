import ConPanqueque.Lift.Checker.McEval

/-!
# a node becomes a reference

**`m_look_wp`**: an entry of an environment.  **`m_ref_wp`**: a node under an environment as a reference: an entry, a small literal, the value of a constant, the cell of a closed node, or
a new cell.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (ld32_congr lo32_small)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF absNRow CtOK Atoms AtomOps LvlCmp Inv RCov CovF Met)
open NM (MRed Eqv Eqvs EqvD Reach clo uses CloW instFor nmask)

variable {σ : Type}

/-- `x` is a reference that denotes the same as `V`. -/
def RefR (V : NM.Val) (x : W) (σm : MSt) (I : IdMap) (fs : State) : Prop := ∃ R, RefM σm I fs x R ∧ FEqv fs V R

theorem uses_const {c : ConLeche.Name} {us : List ConLeche.Level} (k : Nat) : uses (.const c us) k = false := by
  simp [uses, NM.rng]

theorem uses_lit {l : ConLeche.Literal} (k : Nat) : uses (.lit l) k = false := by
  simp [uses, NM.rng]

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b b' kb : W} {s s' : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

/-- **An entry of an environment**, not 0. -/
theorem m_look_wp (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {σm : MSt} {mp : Nat} {ep sh : W} (hM : MW C σm mp ep sh s.mem I fs) {k : W} {y : W} {ii : Nat} {l : List NM.Val}
    (hk : k.toNat < 2 ^ 32) (hy : EnvM σm I fs y ii l) :
    wp (Nm.l_m_look C k y) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ RefM σm I fs w (NM.slot l k.toNat)) X s := by
  unfold Nm.l_m_look
  show wp (Nm.s_m_look C _ _).1 _ _ _
  dsimp only [Nm.s_m_look]
  refine wp_retS (wp_call ((m_peek_wp (s := s.dec) h.dec hM hk hy).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s1 ⟨a1, a2, a3⟩
  show wp (if w = 0 then _ else _) _ _ _
  refine wp_ite (fun _ => wp_throw (h.evc.hX _ _)) fun q => ?_
  exact wp_pure (by exact ⟨a1, a2, a3.resolve_left fun x => q x.1⟩)

/-- A frame is stored. -/
theorem Mv.internF {fs fs' : State} {fr : FRec} {f : Nat} (hwf : fs.WF) (hc : fs.COK) (hi : fr.inst < fs.atoms.nin) (hs : ∀ x ∈ fr.slots, x < fs.vals.size) (hn : NM.L2.NoTrail fr.slots)
    (h : NM.L2.internF fr fs = .ok (f, fs')) : Mv fs fs' := by
  obtain ⟨hle, hwf', -, ha, -, hv⟩ := NM.L2.internF_spec hwf hi hs hn h
  have hc' := NM.L2.internF_c h
  exact .plain hle hwf' (hc.mono hwf hle hc') (fun q => by rw [ha]; exact q) (by rw [hc']) (by rw [hc']) (.of_vals hv)

theorem ValR.ref {V : NM.Val} {x : W} {σm : MSt} (h : ValR V x σm I fs) : RefR V x σm I fs := by
  obtain ⟨v, h1, h2, h3⟩ := h; exact ⟨_, .val h1 h2, h3⟩

/-- **`eval` of a closed node** in the frame without bindings. -/
theorem eval_closed (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) (hc : ClosedN fs a)
    (hm0 : ∀ k, (nmask (absN fs.atoms fs.nodes a)).keep k = false) {i : NM.Inst} {l : List NM.Val} (hr : Rea v0 fs (clo (absN fs.atoms fs.nodes a) i l)) {Q : SR → St σ → Prop}
    (hk : ∀ w s', MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (clo (absN fs.atoms fs.nodes a) i l)) w s' → Q (.retv w) s') :
    wp ((Nm.l_fr_root C 0).call (fun f => PM.popS List.tail ((Fd C Nm.prog (nm [101, 118, 97, 108]) [I.N a, f]).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw) Q X s := by
  have hwf := h.wf
  have hev : ∀ f, Fd (σ := σ) C Nm.prog (nm [101, 118, 97, 108]) [I.N a, f] = Nm.l_eval C (I.N a) f := fun f => by unfold Fd; rw [Nm.F_eval hctx]; rfl
  simp only [hev]
  refine wp_call ((fr_root_wp H.env h.pre.pre.dec (i := 0) (by decide) hwf.atoms.nin).imp ?_ fun _ _ _ x => wp_throw x)
  rintro x s1 ⟨f, fs1, I1, ty1, ⟨e1, e2, e3⟩, e4⟩
  subst e2
  have hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 :=
    .eng h.pre e4 (.move (Mv.internF hwf h.pre.pre.cok hwf.atoms.nin (by intro _ q; simp at q) NM.L2.NoTrail.nil e1))
  obtain ⟨n1, n2⟩ := internF_all e1
  have ha1 : a < fs1.nodes.size := by rw [n1]; exact ha
  have ea : absN fs1.atoms fs1.nodes a = absN fs.atoms fs.nodes a := by rw [n1, n2]
  have hF : ∀ k, NM.slot (absF fs1 f).slots k = .dummy := fun k => by rw [NM.L2.absF_of e3]; exact slot_nil k
  have hr1 := hm.rea hwf h.v0 hr
  have h1 : MIni (lvlSvc hctx hD hX slot S) T nn (s1.dec.clock + 1) v0 ty1 b s1.dec I1 fs1 := (hm.ini h.v0 (N' := s1.clock + 1) (Nat.lt_succ_self _)).dec (Nat.lt_succ_self _)
  rw [← hm.ext.N]
  rw [← ea] at hr1 hm0
  have hu : ∀ k, uses (absN fs1.atoms fs1.nodes a) k = false := by rw [ea]; exact hc.2
  have hp : (absN fs1.atoms fs1.nodes a).hasLevelParam = false := by rw [ea]; exact hc.1
  refine wp_popS (wp_call ((eval_mc (wr := false) (Sx := Sx) H h1 ha1 e3 hr1 (by unfold instFor; rw [hp]; rfl) (fun k hk => by rw [hu k] at hk; exact nomatch hk) fun k hk => by rw [hm0 k] at hk; exact nomatch hk).imp ?_ fun _ _ _ x => wp_throw x))
  intro w s2 hw
  refine wp_pure (hk w s2 ?_)
  rw [ea] at hw
  exact MRes.after hm (Nat.le_refl _) hw

/-! ## The parts of `m_ref` -/

theorem EnvM.up {σ1 σ2 : MSt} {y : W} {ii : Nat} {l : List NM.Val} (h : EnvM σ1 I fs y ii l) (hs : σ1.Le σ2) (hwf : fs.WF) : EnvM σ2 I fs y ii l := h.mono hs (fun _ _ => rfl) (.refl fs) hwf

/-- Another state with the same memory. -/
theorem MPre.same (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (kb : W) (hm : s'.mem = s.mem) (hf : s'.ffi = s.ffi) :
    MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 kb ty s.mem s.ffi I fs ty b s' I fs := by
  have h' : MPre (lvlSvc hctx hD hX slot S) T nn ty b s' I fs := ⟨h.pre.at hm hf, h.md⟩
  rw [← hm, ← hf]; exact h'.refl kb

/-- The node's word is behind `2 ^ 31`, by less than `2 ^ 27`. -/
theorem McE.node (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) :
    ∃ j, j < 2 ^ 27 ∧ I.N a = BitVec.ofNat 64 (2 ^ 31 + j) ∧ (269509197824 : W) + (I.N a &&& 268435455) <<< (3 : Nat) = nbA j := by
  have h1 := H.nd _ _ _ _ _ h.tab a ha
  have h2 : 2 ^ 31 ≤ (I.N a).toNat := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.nod.lo a (by rw [← hp.evm.nod.sz]; exact ha)
  refine ⟨(I.N a).toNat - 2 ^ 31, by omega, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega), BitVec.eq_of_toNat_eq ?_⟩
  rw [nbA_nat (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and, show (268435455 : W).toNat = 2 ^ 28 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (269509197824 : W).toNat = 269509197824 from rfl]
  omega

/-- **The two words of a new cell are written.** -/
theorem MW.cell {σm : MSt} {mp : Nat} {ep sh : W} {m m' : W → W} (hdom : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true)
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hW : MW C σm mp ep sh m I fs) (hmp : mp < 520093696) {a ii : Nat} {l : List NM.Val} {k e : W} (hk : k = 0 ∨ k = 1 ∨ k = 4)
    (ha : a < fs.nodes.size) (he : EnvM σm I fs e ii l) (h0 : m' (MA mp 0) = I.N a <<< (32 : Nat) ||| k) (h1 : m' (MA mp 2) = e) (hm : ∀ q, ¬ MFreeW mp q → m' q = m q) :
    MW C (σm.set mp ⟨.cell (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l), 2⟩) (mp + 2) ep sh m' I fs := by
  have hW1 : MW C σm mp ep sh m' I fs := hW.frame h.wf fun q hq => hm q fun c => c.not_use hq hW.hi
  refine hW1.add h.wf (by exact Nat.succ_pos 1) (Nat.le_refl _) (by omega) (cloObj (by omega) (fun j hj => ?_) hk ha (h.N32 (by rw [← h.nsz.1]; exact ha)) (he.up (hW.leSet _) h.wf) (EnvM.lt h he) h0 h1)
  have e1 := MA_toNat (i := mp) (k := j) (by omega)
  have e2 := Memo.align8_toNat (MA mp j)
  exact hdom _ (by omega) (by omega) (by omega)

/-- What `m_ref` asks about the kind of the node. -/
theorem NRow.tags {m : W → W} {N : W} {r : NRec} (h : NRow C m I nn N r) : ∃ t, ld8 C m (N <<< (4 : Nat) + 12) = some t ∧ (t = 1 → ∃ i, r = .bvar i) ∧ (t = 8 → ∃ x, r = .lit 2 x) ∧
    (t = 3 → ∃ c ls, r = .const c ls) := by
  cases r <;> simp only [NRow] at h
  case bvar i => exact ⟨1, h.1, fun _ => ⟨_, rfl⟩, fun q => absurd q (by decide), fun q => absurd q (by decide)⟩
  case const c ls => exact ⟨3, h.1, fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ => ⟨_, _, rfl⟩⟩
  case lit k x =>
    obtain ⟨h1, h2, h3, -⟩ := h
    have e : (nw (k + 6)).toNat = k + 6 := nw_toNat (by omega)
    refine ⟨_, h1, fun q => ?_, fun q => ?_, fun q => ?_⟩ <;> have q := congrArg BitVec.toNat q <;> rw [e] at q
    · have : (1 : W).toNat = 1 := rfl
      omega
    · have : (8 : W).toNat = 8 := rfl
      obtain rfl : k = 2 := by omega
      exact ⟨_, rfl⟩
    · have : (3 : W).toNat = 3 := rfl
      omega
  all_goals exact ⟨_, h.1, fun q => absurd q (by decide), fun q => absurd q (by decide), fun q => absurd q (by decide)⟩

/-- **`m_ref`.** -/
theorem m_ref_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs) {a ii : Nat} {l : List NM.Val} {e : W} (ha : a < fs.nodes.size)
    (he : EnvM ty.pool.ms.at_ I fs e ii l) (hr : Rea v0 fs (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l)) :
    wp (Nm.l_m_ref C (I.N a) e) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RefR (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l))) X s := by
  have hwf := h.wf
  have hP := h.pre.pre
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.pre.open H.ma
  have he' : EnvM σm I fs e ii l := he.up hle hwf
  obtain ⟨r, hrow, hab, -, hat, -⟩ := hP.nodeR ha
  obtain ⟨t, ht, t1, t8, t3⟩ := hrow.tags
  have hg : s.mem GSS = b := by have q := hP.ss; have := q.1; rw [ld64, ite_eq_left q.2] at this; exact Option.some.inj this
  -- the state stays, the store of the objects is the one that was opened
  have hstay : ∀ s1 : St σ, s1.mem = s.mem → s1.ffi = s.ffi → MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b s1 I fs := fun s1 e1 e2 =>
    h.pre.own H.env H.ma (by rw [e2]; exact .refl _) (fun q _ => by rw [e1]) (by rw [e1]; exact hW) (by rw [e1]; exact hmp) hle
  unfold Nm.l_m_ref
  show wp (Nm.s_m_ref C _ _).1 _ _ _
  dsimp only [Nm.s_m_ref]
  refine wp_ev (by exact ht) (wp_ite (fun q => ?_) fun _ => ?_)
  · -- a variable
    obtain ⟨i, rfl⟩ := t1 q
    obtain ⟨-, h2, h3⟩ := hrow
    refine wp_ev h2 ?_
    refine wp_retS (wp_call ((m_look_wp (s := s.dec) hP.dec hW (k := nw i) (by rw [nw_toNat h3]; exact h3) he').imp ?_ fun _ _ _ x => wp_throw x))
    rintro w s1 ⟨a1, a2, a3⟩
    refine wp_pure ⟨_, I, fs, hstay s1 a1 a2, NM.slot l i, by rw [nw_toNat h3] at a3; exact a3, fun env _ => ?_⟩
    rw [hab]; exact NM.clo_bvar i _ _
  refine wp_retS (wp_seqS ?_)
  have hsz : a < nn := by rw [← hP.nsz.1]; exact ha
  have hN := hP.N32 hsz
  -- what follows the test for a small literal
  suffices hS : wp (PM.seqS (if t = 3 then _ else _) _) (retQ (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RefR (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l)))) X s by
    refine wp_ite (fun q => ?_) fun _ => wp_pure hS
    obtain ⟨x, rfl⟩ := t8 q
    obtain ⟨-, -, -, h2, h3⟩ := hrow
    refine wp_ev (by exact h2) (wp_ite (fun c => ?_) fun _ => wp_pure hS)
    have c : x < 2 ^ 31 := by have c : (nw x).toNat < (2147483648 : W).toNat := c; rw [nw_toNat h3] at c; exact c
    obtain ⟨N0, off0, L0, nb, P, F, B, e0, c1, c2, c3⟩ := hP.rep.2.2
    have en : (nw x ||| 2147483648).toNat = 2 ^ 31 + x := by
      rw [BitVec.toNat_or, nw_toNat h3, show (2147483648 : W).toNat = 2 ^ 31 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt c]
    refine wp_pure ⟨_, I, fs, hstay s rfl rfl, .lit (.natVal ((nw x ||| 2147483648).toNat - 2 ^ 31)), .lit (by omega) (by omega), fun env _ => ?_⟩
    rw [hab, en, Nat.add_sub_cancel_left]
    show Eqv env (clo (.lit (fs.atoms.lit 2 x)) _ _) _
    rw [c3.natV x h3]; exact NM.clo_lit _ _ _
  refine wp_seqS ?_
  suffices hS : wp (PM.ev (fun x => ld64 C x.mem 68719479296) _) (retQ (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (RefR (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l)))) X s by
    refine wp_ite (fun q => ?_) fun _ => wp_pure hS
    obtain ⟨c, ls, rfl⟩ := t3 q
    obtain ⟨-, -, h2, -, h3⟩ := hrow
    refine wp_ev (by exact h2) (wp_ite (fun c0 => ?_) fun _ => wp_pure hS)
    obtain rfl : ls = 0 := by have := congrArg BitVec.toNat c0; rw [nw_toNat h3] at this; exact this
    have hab : absN fs.atoms fs.nodes a = .const (fs.atoms.name c) [] := by rw [hab]; show ConLeche.Expr.const _ (fs.atoms.lvls 0) = _; rw [hwf.atoms.lvls0]
    exact eval_closed H h ha ⟨by rw [hab]; rfl, fun k => by rw [hab]; exact uses_const k⟩ (fun k => by rw [hab]; simp [nmask, NM.nmaskF, NM.Mask.keep, NM.Mask.empty]) hr fun w s' (q : MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b _ w s') => by exact q.imp fun _ _ _ _ q => q.ref
  have edom := H.dom
  obtain ⟨j, hj, hNj, hnb⟩ := H.node hP ha
  obtain ⟨w, fl, w1, w2, w3, w4⟩ := hP.maskRd ha
  refine wp_ev (by exact hmp) (wp_ite (fun _ => wp_throw (hP.evc.hX _ _)) fun hcap => ?_)
  have hcap : mp < 520093696 := by
    have hh := hW.hi
    have q : ¬ (520093696 : W).toNat ≤ (nw mp).toNat := hcap
    rw [nw_toNat (by omega), show (520093696 : W).toNat = 520093696 from rfl] at q; omega
  have hmpn : (nw mp).toNat = mp := nw_toNat (by omega)
  have hlo := hW.lo
  have eMA : (265214230528 : W) + nw mp <<< (3 : Nat) = MA mp 0 := MA_zero (by omega)
  have a0 := MA_toNat (i := mp) (k := 0) (by omega)
  have a2 := MA_toNat (i := mp) (k := 2) (by omega)
  have aP := MPc_nat
  have aN := nbA_nat (j := j) (by omega)
  have eP2 : nw mp + 2 = nw (mp + 2) := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hmpn, nw_toNat (by omega), show (2 : W).toNat = 2 from rfl]; omega
  have ecr : nw mp ||| 1073741824 = cref mp := cref_or (by omega)
  have dP : C.dom MPc = true := edom _ (by omega) (by omega) (by omega)
  have d0 : C.dom (MA mp 0) = true := edom _ (by omega) (by omega) (by omega)
  have d2 : C.dom (MA mp 2) = true := edom _ (by omega) (by omega) (by omega)
  have dN : C.dom (nbA j) = true := edom _ (by omega) (by omega) (by omega)
  have ne1 : MA mp 0 ≠ MPc := fun q => by rw [q] at a0; omega
  have ne2 : MA mp 2 ≠ MPc := fun q => by rw [q] at a2; omega
  have ne3 : MA mp 2 ≠ MA mp 0 := fun q => by rw [q] at a2; omega
  have ne4 : nbA j ≠ MPc := fun q => by rw [q] at aN; omega
  have ne5 : nbA j ≠ MA mp 0 := fun q => by rw [q] at aN; omega
  have ne6 : nbA j ≠ MA mp 2 := fun q => by rw [q] at aN; omega
  have hle2 : ty.pool.ms.at_.Le (σm.set mp ⟨.cell (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l), 2⟩) := hle.trans (hW.leSet _)
  refine wp_ev (by exact w1) (wp_popS (wp_seqS ?_))
  -- the new cell under the environment itself
  suffices hS : wp (PM.upd (fun m => st64 C m 68719479296 (nw mp + 2)) _) (popQ _ (retQ (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b
      (RefR (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l))))) X s by
    refine wp_ite (fun q => ?_) fun _ => wp_pure hS
    refine wp_ev (by exact w2) (wp_ite (fun q2 => ?_) fun _ => wp_pure hS)
    have hc : ClosedN fs a := ⟨w4.mp q2, w3 q⟩
    have hV : clo (absN fs.atoms fs.nodes a) (fs.atoms.inst 0) [] = clo (absN fs.atoms fs.nodes a) (fs.atoms.inst ii) l := NM.clo_closed hc.1 hc.2 _ _ _ _
    obtain ⟨u, u1, u2⟩ := hW.dyn.nb j (by omega)
    refine wp_ev (a := u) (by show ld64 C s.mem ((269509197824 : W) + (I.N a &&& 268435455) <<< (3 : Nat)) = _; rw [hnb]; exact u1) (wp_ev (by exact hW.epc) (wp_ite (fun q3 => ?_) fun q3 => ?_))
    · -- the table has it
      have hin := ep_test.mp q3
      obtain ⟨n, i, z, n1, n2, -, n4, n5, n6⟩ := u2 hin
      obtain rfl : n = a := hP.N_inj (by rw [← hP.nsz.1]; exact n1) hsz (by rw [n2, hNj])
      refine wp_pure ⟨_, I, fs, hstay s rfl rfl, _, .cell n4 (BitVec.eq_of_toNat_eq ?_) n6, by rw [hV]; exact .refl _ _⟩
      rw [ep_low hW.ep1 hin, n5, cref_toNat (by omega)]
    · -- it gets a cell
      refine wp_st64 dP ?_
      refine wp_st64 (by show C.dom ((265214230528 : W) + nw mp <<< (3 : Nat)) = true; rw [eMA]; exact d0) ?_
      refine wp_st64 (by show C.dom ((265214230528 : W) + nw mp <<< (3 : Nat) + 8) = true; rw [eMA, MA8 (by omega)]; exact d2) ?_
      simp only [List.getD_cons_zero, List.getD_cons_succ, eMA, MA8 (show mp < 2 ^ 29 by omega), eP2, ecr, hnb]
      have epv : s.mem MEPc = ep := by have q := hW.epc; unfold ld64 at q; rw [ite_eq_left (edom _ (by decide) (by decide) (by decide))] at q; exact Option.some.inj q
      have rdE : upd1 (upd1 (upd1 s.mem MPc (nw (mp + 2))) (MA mp 0) (I.N a <<< (32 : Nat) ||| 4)) (MA mp 2) 0 MEPc = s.mem MEPc := by
        have e1 := MEPc_nat
        rw [upd1_ne _ _ fun q => by rw [← q] at a2; omega, upd1_ne _ _ fun q => by rw [← q] at a0; omega, upd1_ne _ _ (by decide)]
      refine wp_ev (a := ep) (by exact ld64_new hW.epc (rdE.trans epv)) (wp_st64 (by exact dN) (wp_pure ?_))
      have hW2 : MW C (σm.set mp ⟨.cell (clo (absN fs.atoms fs.nodes a) (fs.atoms.inst 0) []), 2⟩) (mp + 2) ep sh
          (upd1 (upd1 (upd1 s.mem MPc (nw (mp + 2))) (MA mp 0) (I.N a <<< (32 : Nat) ||| 4)) (MA mp 2) 0) I fs := by
        refine MW.cell edom hP hW hcap (.inr (.inr rfl)) ha (.nil rfl) (by rw [upd1_ne _ _ (Ne.symm ne3), upd1_self]) (upd1_self _ _ _) fun q hq => ?_
        rw [upd1_ne _ _ fun x => hq (by subst x; exact .inl (by omega)), upd1_ne _ _ fun x => hq (by subst x; exact .inl (by omega)), upd1_ne _ _ fun x => hq (.inr (.inl x))]
      have hW3 := hW2.nbPut hwf (j := j) (n := a) (i := mp) (z := 2) (m' := upd1 _ (nbA j) (ep ||| cref mp)) (by omega) ha hNj hc (by omega) (MSt.set_self _ _ _) (upd1_self _ _ _) fun q hq => upd1_ne _ _ hq
      refine ⟨_, I, fs, h.pre.own H.env H.ma (.refl _) (fun q hq => ?_) hW3 (ld64_new hmp ?_) (hle.trans (hW.leSet _)), _, .cell (by omega) rfl (MSt.set_self _ _ _), by rw [hV]; exact .refl _ _⟩
      · have own : ∀ {x : W}, MFreeW mp x → q ≠ x := fun hx e => hq (e ▸ hx.own)
        show upd1 _ (nbA j) _ q = _
        dsimp only
        rw [upd1_ne _ _ fun x => hq (by subst x; exact .inl (by omega)), upd1_ne _ _ (own (.inl (by omega))), upd1_ne _ _ (own (.inl (by omega)))]; exact upd1_ne _ _ (own (.inr (.inl rfl)))
      · show upd1 _ (nbA j) _ MPc = _
        dsimp only
        rw [upd1_ne _ _ (Ne.symm ne4), upd1_ne _ _ (Ne.symm ne2), upd1_ne _ _ (Ne.symm ne1)]; exact upd1_self _ _ _
  refine wp_st64 dP ?_
  simp only [List.getD_cons_zero, List.getD_cons_succ, eMA, MA8 (show mp < 2 ^ 29 by omega), eP2, ecr]
  refine wp_st64 (by exact d0) (wp_st64 (by exact d2) (wp_pure ?_))
  have hm : ∀ q, ¬ MFreeW mp q → upd1 (upd1 (upd1 s.mem MPc (nw (mp + 2))) (MA mp 0) (I.N a <<< (32 : Nat))) (MA mp 2) e q = s.mem q := fun q hq => by
    rw [upd1_ne _ _ fun x => hq (by subst x; exact .inl (by omega)), upd1_ne _ _ fun x => hq (by subst x; exact .inl (by omega)), upd1_ne _ _ fun x => hq (.inr (.inl x))]
  refine ⟨_, I, fs, h.pre.own H.env H.ma (.refl _) (fun q hq => hm q fun c => hq c.own)
    (MW.cell edom hP hW hcap (.inl rfl) ha he' (by dsimp only; rw [upd1_ne _ _ (Ne.symm ne3), upd1_self]; exact (BitVec.or_zero).symm) (upd1_self _ _ _) hm)
    (ld64_new hmp (by dsimp only; rw [upd1_ne _ _ (Ne.symm ne2), upd1_ne _ _ (Ne.symm ne1)]; exact upd1_self _ _ _)) hle2, _, .cell (by omega) rfl (MSt.set_self _ _ _), .refl _ _⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.m_ref_wp
