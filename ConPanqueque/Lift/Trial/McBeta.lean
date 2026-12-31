import ConPanqueque.Lift.Trial.McSteer

/-!
# Trial: `m_beta`

**`beta_wp`**: the arguments on the stack go into a new chunk, one for each binder of the node.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD)
open NM (MRed Eqv Eqvs clo slot uses Val)

variable {σ : Type}

/-- Only a lambda has tag 5. -/
theorem NRow.lamT {C : Ctx} {m : W → W} {I : IdMap} {nn : Nat} {N : W} {r : NRec} (h : NRow C m I nn N r) : ∃ t, ld8 C m (N <<< (4 : Nat) + 12) = some t ∧ (t = 5 → ∃ ty b, r = .lam ty b) := by
  cases r <;> simp only [NRow] at h
  case lam ty b => exact ⟨5, h.1, fun _ => ⟨_, _, rfl⟩⟩
  case lit k x =>
    obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨_, h1, fun q => ?_⟩
    have := congrArg BitVec.toNat q
    rw [nw_toNat (by omega), show (5 : W).toNat = 5 from rfl] at this; omega
  all_goals exact ⟨_, h.1, fun q => absurd q (by decide)⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b base : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {v0 : Nat} {Lp : Nat → Nat} {Rl : Nat → W}

/-- One argument more has gone into the environment. -/
theorem beta_fact {n t c ii j : Nat} {l Ds : List Val} {P : Val} (hj : j < Ds.length) (hab : absN fs.atoms fs.nodes n = .lam (absN fs.atoms fs.nodes t) (absN fs.atoms fs.nodes c))
    (h : Fact fs P (.app (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) ((Ds.take j).reverse ++ l)) (Ds.drop j))) :
    Fact fs P (.app (clo (absN fs.atoms fs.nodes c) (fs.atoms.inst ii) ((Ds.take (j + 1)).reverse ++ l)) (Ds.drop (j + 1))) := by
  refine h.trans fun env _ => ?_
  rw [hab, List.drop_eq_getElem_cons hj, List.take_succ_eq_append_getElem hj, List.reverse_append]
  exact NM.step_beta _ _ _ _ _ _

/-- What `m_beta` gives: the environment `x`, the node in `G_MX`, and `k` arguments fewer on the stack. -/
def BetaR {ops : AtomOps} (L : LvlSvc σ C ops X) (T : RestSvc σ L.A) (Sx : Nat → NM.L2.Steps) (nn v0 : Nat) (base : W) (ty : Gh) (b : W) (s : St σ) (I : IdMap) (fs : State) (P : Val) (ws : List W) (Ds : List Val) (x : W) (s' : St σ) : Prop :=
  ∃ (ty' : Gh) (b' : W) (k n' ii : Nat) (l' : List Val), MStep L T Sx nn v0 base ty s.mem s.ffi I fs ty' b' s' I fs ∧ k ≤ ws.length ∧ b'.toNat + 4 * k = b.toNat ∧ n' < fs.nodes.size ∧
    ld64 C s'.mem MXc = some (I.N n') ∧ EnvM ty'.pool.ms.at_ I fs x ii l' ∧ Stk C s'.mem b' (ws.drop k) ∧
    Fact fs P (.app (clo (absN fs.atoms fs.nodes n') (fs.atoms.inst ii) l') (Ds.drop k))

set_option maxRecDepth 8000 in
theorem beta_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n ii : Nat} {l : List Val} {e : W} {ws : List W} {Ds : List Val}
    (hn : n < fs.nodes.size) (he : EnvM ty.pool.ms.at_ I fs e ii l) (hS : Stk C s.mem b ws) (hb : b.toNat = base.toNat + 4 * ws.length) (hbt : TopOK base) (hR : RefsM ty.pool.ms.at_ I fs ws Ds) :
    wp (Nm.l_m_beta C (I.N n) e base) (BetaR (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty b s I fs (.app (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) Ds) ws Ds) X s := by
  have hwf := h.pre.wf
  have ho := h.pre.ss
  have ht := h.pre.top
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have e4 : (4 : W).toNat = 4 := rfl
  have g0 := GSS_nat
  have g1 := MPc_nat
  have g2 := MXc_nat
  have hlen := hR.1
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hhi := hW.hi
  have hmp8 : (nw mp).toNat = mp := nw_toNat (by omega)
  have hP0 : s.mem MPc = nw mp := by
    unfold ld64 at hmp; split at hmp
    · exact Option.some.inj hmp
    · exact nomatch hmp
  unfold Nm.l_m_beta
  show wp (Nm.s_m_beta C _ _ _).1 _ _ _
  dsimp only [Nm.s_m_beta]
  refine wp_ev (by exact ho.1) (wp_ev (by exact hmp) ?_)
  refine wp_ite (fun _ => wp_throw (hX _)) fun q => wp_retS ?_
  have hcap : mp + 2048 ≤ 520093696 := by
    have q : ¬ (520093696 : W).toNat < (nw mp + 2048).toNat := q
    rw [BitVec.toNat_add, hmp8, show (520093696 : W).toNat = 520093696 from rfl, show (2048 : W).toNat = 2048 from rfl] at q; omega
  clear q
  have hi : mp < 2 ^ 29 := by omega
  rw [MA_zero hi, MA12 hi]
  obtain ⟨z0, hz0⟩ : ∃ z0 : Nat, z0 = 1002 := ⟨_, rfl⟩
  have wr : ∀ {m : W → W} {k : Nat} (x : W), k < 2 * z0 → ∃ m', st32 C m (MA mp k) x = some m' ∧ ld32 C m' (MA mp k) = some (lo32 x) ∧ (∀ j, j < 2 * z0 → j ≠ k → ld32 C m' (MA mp j) = ld32 C m (MA mp j)) ∧
      ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → m' q = m q := fun {m k} x hk => by
    obtain ⟨m', a1, a2, a3, a4⟩ := st32_obj (m := m) H.dom hi hk (by omega) x
    refine ⟨m', a1, a2, a3, fun q hq => a4 q ?_⟩
    clear a1 a2 a3 a4; omega
  have hk6 : ∀ {m : W → W}, (∀ q : W, ¬ MFreeW mp q → m q = s.mem q) → Stk C m b ws := fun hm =>
    hS.keep ht.al (Keep.own (by have := ht.hi; omega) fun q hq => hm q fun c => hq c.own) (Nat.le_refl _)
  have e8000 : MA mp 3 + 8000 = MA mp 2003 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, MA_toNat (by omega), MA_toNat (by omega), show (8000 : W).toNat = 8000 from rfl]; omega
  refine wp_seqS (wp_while (fun xs s2 => ∃ (j nj : Nat) (t : W), j ≤ 2000 ∧ j ≤ ws.length ∧ nj < fs.nodes.size ∧ xs = [MA mp 2003, MA mp (3 + j), MA mp 0, nw mp, t, I.N nj, e, base] ∧ t.toNat + 4 * j = b.toNat ∧ s2.ffi = s.ffi ∧
      s2.mem MPc = nw mp ∧ (∀ q : W, ¬ MFreeW mp q → s2.mem q = s.mem q) ∧ (∀ (i : Nat) (w : W), i < j → ws[i]? = some w → ld32 C s2.mem (MA mp (3 + i)) = some w) ∧
      Fact fs (.app (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) Ds) (.app (clo (absN fs.atoms fs.nodes nj) (fs.atoms.inst ii) ((Ds.take j).reverse ++ l)) (Ds.drop j))) ?_
    ⟨0, n, b, by omega, Nat.zero_le _, hn, by rw [← e8000], by omega, rfl, hP0, fun _ _ => rfl, fun i w q => absurd q (Nat.not_lt_zero _), .refl _ _⟩)
  rintro xs s2 ⟨j, nj, t, hj2, hj, hnj, rfl, htn, hf2, hP2, hu2, hrd, hfa⟩
  have tb : t = base ↔ j = ws.length := ⟨fun e => by rw [e] at htn; omega, fun e => BitVec.eq_of_toNat_eq (by omega)⟩
  have hW1 : MW C σm mp ep sh s2.mem I fs := hW.frame hwf fun q hq => hu2 q fun c => c.not_use hq hhi
  have hP3 : ld64 C s2.mem MPc = some (nw mp) := ld64_new hmp hP2
  have hst0 : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b s2 I fs :=
    h.own H.env H.ma (by rw [hf2]; exact .refl _) (fun q hq => hu2 q fun c => hq c.own) hW1 hP3 hle
  -- the end
  have fin : ∀ s3 : St σ, s3.mem = s2.mem → s3.ffi = s2.ffi → wp ((Nm.l_m_inst C e).call (fun w => PM.upd (fun x_1 => st32 C x_1 (MA mp 0) w) (PM.upd (fun x_1 => st32 C x_1 (MA mp 0 + 4) ((MA mp (3 + j) - (MA mp 0 + 12)) >>> (2 : Nat)))
      (PM.upd (fun x_1 => st32 C x_1 (MA mp 0 + 8) e) (PM.upd (fun x_1 => st64 C x_1 68719477760 t) (PM.upd (fun x_1 => st64 C x_1 68719479320 (I.N nj))
      (PM.upd (fun x_1 => st64 C x_1 68719479296 (nw mp + (19 + (MA mp (3 + j) - (MA mp 0 + 12)) >>> (2 : Nat) <<< (2 : Nat)) >>> (3 : Nat))) (PM.pure (SR.retv (nw mp ||| 1073741824))))))))) PM.throw)
      (retQ (BetaR (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty b s I fs (.app (clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) Ds) ws Ds)) X s3 := by
    intro s3 e1 e2
    refine wp_call ((m_inst_wp (s := s3.dec) (hst0.pre.pre.at e1 e2) (σm := σm) (mp := mp) (ep := ep) (sh := sh) (by show MW C σm mp ep sh s3.mem I fs; rw [e1]; exact hW1) (he.up hle hwf)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s4 ⟨hm4, hf4, rfl, hii⟩
    have hm4 : s4.mem = s2.mem := hm4.trans e1
    have hf4 : s4.ffi = s.ffi := (hf4.trans e2).trans hf2
    rw [MA4 hi, MA8 hi, MA12 hi]
    have ek : (MA mp (3 + j) - MA mp 3) >>> (2 : Nat) = nw j := stk_cnt (by rw [MA_toNat (by omega), MA_toNat (by omega)]; omega) (by omega)
    rw [ek]
    obtain ⟨m2, a1, a2, a3, a4⟩ := wr (m := s4.mem) (nw ii) (show 0 < 2 * z0 by omega)
    obtain ⟨m3, b1, b2, b3, b4⟩ := wr (m := m2) (nw j) (show 1 < 2 * z0 by omega)
    obtain ⟨m4, c1, c2, c3, c4⟩ := wr (m := m3) e (show 2 < 2 * z0 by omega)
    have he32 : e.toNat < 2 ^ 32 := EnvM.lt hst0.pre.pre (he.up hle hwf)
    rw [lo32_small (by rw [nw_toNat (by omega)]; omega)] at a2 b2
    rw [lo32_small he32] at c2
    have ez : nw mp + (19 + nw j <<< (2 : Nat)) >>> (3 : Nat) = nw (mp + (19 + 4 * j) / 8) := by
      apply BitVec.eq_of_toNat_eq
      have e : (nw j <<< (2 : Nat)).toNat = 4 * j := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq]; omega
      rw [nw_toNat (by omega), BitVec.toNat_add, hmp8, BitVec.toNat_ushiftRight, BitVec.toNat_add, e, show (19 : W).toNat = 19 from rfl, Nat.shiftRight_eq_div_pow]; omega
    rw [ez, cref_or hi]
    have hdP : C.dom MPc = true := H.dom _ (by decide) (by decide) (by decide)
    have hdX : C.dom MXc = true := H.dom _ (by decide) (by decide) (by decide)
    refine wp_upd (by exact a1) (wp_upd (by exact b1) (wp_upd (by exact c1) (wp_st64 (by exact ho.2) (wp_st64 (by exact hdX) (wp_st64 (by exact hdP) (wp_pure ?_))))))
    generalize hz : (19 + 4 * j) / 8 = z
    have hz1 : 3 + j ≤ 2 * z := by omega
    have hz2 : z ≤ 1002 := by omega
    show BetaR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    -- the memory at the end
    generalize hmf : upd1 (upd1 (upd1 m4 68719477760 t) 68719479320 (I.N nj)) 68719479296 (nw (mp + z)) = mf
    replace hmf : upd1 (upd1 (upd1 m4 GSS t) MXc (I.N nj)) MPc (nw (mp + z)) = mf := hmf
    have hG : ∀ q : W, q ≠ GSS → q ≠ MXc → q ≠ MPc → mf q = m4 q := fun q q1 q2 q3 => by
      rw [← hmf, upd1_ne _ _ q3, upd1_ne _ _ q2, upd1_ne _ _ q1]
    have h4 : ∀ q : W, ¬ (265214230528 + 8 * mp ≤ q.toNat ∧ q.toNat < 269509197824) → m4 q = s2.mem q := fun q hq => by rw [c4 q hq, b4 q hq, a4 q hq, hm4]
    have hu3 : ∀ q : W, ¬ MFreeW mp q → q ≠ GSS → mf q = s.mem q := fun q hq hg => by
      rw [hG q hg (fun c => hq (.inr (.inr c))) fun c => hq (.inr (.inl c)), h4 q fun c => hq (.inl c)]; exact hu2 q hq
    have rk : ∀ k, k < 2 * z0 → ld32 C mf (MA mp k) = ld32 C m4 (MA mp k) := fun k hk => by
      have := MA_toNat (i := mp) (k := k) (by omega); have := Memo.align8_toNat (MA mp k)
      exact ld32_congr (by omega) (hG _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))
    have vP : mf MPc = nw (mp + z) := by rw [← hmf]; exact upd1_self _ _ _
    have vX : mf MXc = I.N nj := by rw [← hmf, upd1_ne _ _ (by decide)]; exact upd1_self _ _ _
    have vG : mf GSS = t := by rw [← hmf, upd1_ne _ _ (by decide), upd1_ne _ _ (by decide)]; exact upd1_self _ _ _
    have hWf : MW C σm mp ep sh mf I fs := hW.frame hwf fun q hq => hu3 q (fun c => c.not_use hq hhi) fun c => by
      have e1 := MEPc_nat; have e2 := MDc_nat; have e3 := MSHc_nat; have e4 := MTNc_nat
      rw [c] at hq; unfold MUse at hq
      rcases hq with q | q | q | q | q | q | q <;> first | omega | (have := congrArg BitVec.toNat q; omega)
    generalize hEn : (⟨.chunk ii ((Ds.take j).reverse ++ l), z⟩ : MEnt) = En
    have hRm : RefsM (σm.set mp En) I fs ws Ds := hR.mono (hle.trans (hWf.leSet _)) (fun _ _ => rfl) (.refl fs) hwf
    have hW2 := hWf.add hwf (e := En) (by rw [← hEn]; show 0 < z; omega) (mp' := mp + z) (by rw [← hEn]; exact Nat.le_refl _) (by omega) (by
      rw [← hEn]
      refine ⟨ws.take j, e, ii, l, Ds.take j, by rw [rk 0 (by omega), c3 0 (by omega) (by omega), b3 0 (by omega) (by omega)]; exact a2, ?_, by rw [rk 2 (by omega)]; exact c2, ?_, ?_, hii, ?_, ?_, ?_, rfl, .inr rfl⟩
      · rw [rk 1 (by omega), c3 1 (by omega) (by omega), b2, List.length_take, Nat.min_eq_left hj]
      · intro i w q
        have q1 := (List.getElem?_eq_some_iff.mp q).1
        rw [List.length_take] at q1
        rw [List.getElem?_take, ite_eq_left (by omega)] at q
        rw [rk _ (by omega), c3 _ (by omega) (by omega), b3 _ (by omega) (by omega), a3 _ (by omega) (by omega), hm4]
        exact hrd i w (by omega) q
      · exact he.nin hwf
      · rw [List.length_take, Nat.min_eq_left hj]; exact hz1
      · rw [hEn]
        refine ⟨by rw [List.length_take, List.length_take, hlen], fun i w V q q' => .inr (hRm.2 i w V ?_ ?_)⟩
        · rw [List.getElem?_take] at q; split at q
          · exact q
          · exact nomatch q
        · rw [List.getElem?_take] at q'; split at q'
          · exact q'
          · exact nomatch q'
      · rw [hEn]; exact he.up (hle.trans (hWf.leSet _)) hwf)
    have hkeep : ∀ kb : W, kb.toNat ≤ SSE + 128 → Keep C kb s.mem mf := fun kb hkb a a1 a2 a3 => by
      have h8 := Memo.align8_toNat a
      refine ld32_congr a2 (hu3 _ (fun c => ?_) (ne_of_toNat (by omega)))
      have := c.own; unfold MaOwn at this; omega
    have hbt' : TopOK t := ⟨by have := hbt.lo; omega, by have := ht.hi; omega, by have := ht.al; omega⟩
    have hst := h.put (Sx := Sx) (v0 := v0) (kb := base) (b' := t) (s' := { s4 with mem := mf }) H.env H.ma (by show SameF s.ffi s4.ffi; rw [hf4]; exact .refl _)
      (fun q q1 _ q3 => hu3 q (fun c => q1 c.own) q3) vG hbt' (hkeep _ hbt.hi) hW2 (by show ld64 C mf MPc = _; unfold ld64; rw [ite_eq_left hdP, vP]) (hle.trans (hWf.leSet _))
    exact ⟨_, t, j, nj, ii, _, hst, hj, htn, hnj, by show ld64 C mf MXc = _; unfold ld64; rw [ite_eq_left hdX, vX], .chunk hi rfl (he.nin hwf) (by rw [← hEn]; exact MSt.set_self _ _ _),
      (hS.drop hj htn).keep hbt'.al (hkeep _ hbt'.hi) (Nat.le_refl _), hfa⟩
  refine ⟨if t ≠ base then 1 else 0, rfl, fun q => fin s2 rfl rfl, fun q => ?_⟩
  have q : t ≠ base := fun c => q (by rw [ite_eq_right (fun x => x c)])
  have hj' : j < ws.length := by have := mt tb.mpr q; omega
  obtain ⟨r, hrow, hab, hkids, -, hri⟩ := hst0.pre.pre.nodeR hnj
  obtain ⟨tg, htg, h5⟩ := hrow.lamT
  refine wp_ev (a := tg) (by exact htg) (wp_popS (wp_seqS (wp_ite (fun _ => wp_pure (fin s2.dec rfl rfl)) fun q5 => wp_pure ?_)))
  obtain ⟨tt, c, rfl⟩ := h5 (Decidable.byContradiction q5)
  obtain ⟨-, -, w2, -⟩ := hrow
  refine wp_seqS (wp_ite (fun _ => wp_pure (fin s2.dec rfl rfl)) fun q6 => wp_pure ?_)
  have hj3 : j < 2000 := by
    have : j ≠ 2000 := fun c => q6 (by subst c; rfl)
    omega
  have ej1 : ws[j]? = some ws[j] := List.getElem?_eq_getElem hj'
  have et : t - 4 = stA b j := by
    apply BitVec.eq_of_toNat_eq
    have := t.isLt; have := hbt.lo
    rw [stA_toNat (by omega), BitVec.toNat_sub, e4]; omega
  refine wp_ev (a := ws[j]) (by show ld32 C s2.mem (t - 4) = _; rw [et]; exact (hk6 hu2).rd j _ ej1) ?_
  obtain ⟨m', k1, k2, k3, k4⟩ := wr (m := s2.mem) (k := 3 + j) ws[j] (by omega)
  have h32 : (ws[j]).toNat < 2 ^ 32 := (h.pre.ref32 (hR.2 j _ _ ej1 (List.getElem?_eq_getElem (by omega)))).1
  rw [lo32_small h32] at k2
  have hu4 : ∀ q : W, ¬ MFreeW mp q → m' q = s.mem q := fun q hq => (k4 q fun c => hq (.inl c)).trans (hu2 q hq)
  refine wp_upd (by exact k1) (wp_ev (a := I.N c) ?_ (wp_pure ⟨j + 1, c, t - 4, by omega, hj', Nat.lt_trans (hkids c (by simp [NRec.kids])) hnj, ?_, by rw [et, stA_toNat (by have := hbt.lo; omega)]; have := hbt.lo; omega, hf2, ?_, hu4, fun i w hi' q => ?_, ?_⟩))
  · have hst1 : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b ⟨m', s2.clock, s2.ffi⟩ I fs :=
      h.own H.env H.ma (by show SameF s.ffi s2.ffi; rw [hf2]; exact .refl _) (fun q hq => hu4 q fun c => hq c.own) (hW.frame hwf fun q hq => hu4 q fun c => c.not_use hq hhi)
        (ld64_new hmp ((k4 _ (by rw [MPc_nat]; omega)).trans hP2)) hle
    obtain ⟨r', hrow', -, -, -, e1, q1, q2⟩ := hst1.pre.pre.nodeR hnj
    obtain ⟨e2, q3, q4⟩ := hri
    obtain rfl : e1 = e2 := Option.some.inj (q1.symm.trans q3)
    obtain rfl : r' = .lam tt c := q2.symm.trans q4
    exact hrow'.2.2.1
  · show [MA mp 2003, MA mp (3 + j) + 4, _, _, t - 4, _, _, _] = _
    rw [show MA mp (3 + j) + 4 = MA mp (3 + (j + 1)) from MA_add (d := 1) (by omega)]
  · exact (k4 _ (by rw [MPc_nat]; omega)).trans hP2
  · by_cases e : i = j
    · subst e; rw [ej1] at q; obtain rfl := Option.some.inj q; exact k2
    · rw [k3 _ (by omega) (by omega)]; exact hrd i w (by omega) q
  · exact beta_fact (by omega) hab hfa
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.beta_wp
