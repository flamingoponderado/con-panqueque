import ConPanqueque.Lift.Trial.McInner

/-!
# Trial: functions that only steer

**`neutv_wp`**, **`neutral_wp`**, **`stuck_wp`** (`m_neutv`, `m_neutral`, `m_stuck`): they change nothing, and whatever they answer is right. **`pre_wp`** (`m_pre`): the cell of a closed part.
**`projst_wp`** (`m_projst`).
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD)
open NM (MRed Eqv Eqvs clo slot uses Val)

variable {σ : Type}

theorem Fd_mneutv {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 110, 101, 117, 116, 118]) [a] = Nm.l_m_neutv C a := by unfold Fd; rw [Nm.F_m_neutv h]; rfl
theorem Fd_mref {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 114, 101, 102]) [a, b] = Nm.l_m_ref C a b := by unfold Fd; rw [Nm.F_m_ref h]; rfl

/-- The sign of a reference to a cell. -/
theorem is_cell {x : W} : x >>> (30 : Nat) = 1 ↔ 2 ^ 30 ≤ x.toNat ∧ x.toNat < 2 ^ 31 := by
  have q : (x >>> (30 : Nat)).toNat = x.toNat / 2 ^ 30 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  constructor
  · intro e; rw [e, show (1 : W).toNat = 1 from rfl] at q; omega
  · intro e; exact BitVec.eq_of_toNat_eq (by rw [q, show (1 : W).toNat = 1 from rfl]; omega)

theorem is_lit {x : W} : x >>> (31 : Nat) = 0 ↔ x.toNat < 2 ^ 31 := by
  have q : (x >>> (31 : Nat)).toNat = x.toNat / 2 ^ 31 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  constructor
  · intro e; rw [e, show (0 : W).toNat = 0 from rfl] at q; omega
  · intro e; exact BitVec.eq_of_toNat_eq (by rw [q, show (0 : W).toNat = 0 from rfl]; omega)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty ty1 : Gh} {b b1 base kb kb' : W} {s s1 : St σ} {I I1 : IdMap} {fs fs1 : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {Lp : Nat → Nat} {Rl : Nat → W}

/-- The tag of a value's row; tag 6 is a constant. -/
theorem EPre.tagR (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) : ∃ t, ld8 C s.mem (I.V v <<< (5 : Nat) + 20) = some t ∧
    (t = 6 → ∃ c ls, fs.vals[v]? = some (.const c ls) ∧ c < 2 ^ 27 ∧ ls < 2 ^ 32 ∧ ls < fs.atoms.nls ∧ ld32 C s.mem (I.V v <<< (5 : Nat)) = some (nw c) ∧ ld32 C s.mem (I.V v <<< (5 : Nat) + 4) = some (nw ls)) := by
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = rr at hr
  obtain ⟨h1, h2⟩ := h.vtag hv.1 hr
  refine ⟨_, h1, fun q => ?_⟩
  cases rr with
  | const c ls =>
    obtain ⟨r1, r2, -⟩ := h.vrow hv.1 hr rfl
    exact ⟨c, ls, hr, h2.1, h2.2, h.wf.rows v _ hr, r1, r2⟩
  | lit k x =>
    have h3 := h2.1
    have q := congrArg BitVec.toNat q
    have h4 := h2.2.1
    rw [show tagW (.lit k x) = nw k from rfl, nw_toNat (by omega), show (6 : W).toNat = 6 from rfl] at q; omega
  | none => exact h2.elim
  | _ => simp only [tagW] at q; exact absurd q (by decide)

/-- The kind of a constant. -/
theorem McE.kindR (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {c : Nat} (hc : c < 2 ^ 27) :
    ∃ w, ld32 C s.mem (98784247808 + nw c <<< (2 : Nat)) = some w ∧ ld8 C s.mem (94489280512 + w <<< (7 : Nat)) = some (nw (fs.ct c).kind) ∧ (fs.ct c).kind < 256 := by
  obtain ⟨w, w1, q⟩ := H.ct ty _ _ _ _ h.tab c hc
  exact ⟨w, w1, q.kind⟩

/-- **`m_neutv`** -/
theorem neutv_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_m_neutv C (I.V v)) (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  unfold Nm.l_m_neutv
  show wp (Nm.s_m_neutv C _).1 _ _ _
  dsimp only [Nm.s_m_neutv]
  obtain ⟨t, t1, -⟩ := h.tagR hv
  have hc := h.colRd hv 2
  refine wp_ev (by exact t1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_ev (by exact hc) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => ?_))
  refine wp_retS (wp_call ((head_of_wp (s := s.dec) h.dec hv).imp ?_ fun _ _ _ x => wp_throw x))
  rintro x s1 ⟨rfl, rfl⟩
  obtain ⟨hd, t', hh, hhd, -⟩ := h.headArgs hv
  rw [hh]
  obtain ⟨u, u1, u2⟩ := h.tagR hhd
  refine wp_ev (by exact u1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_ev (by exact u1) (wp_popS (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure ⟨rfl, rfl⟩)))))
  obtain ⟨c, ls, -, hc, -, -, r1, -⟩ := u2 q
  obtain ⟨w, w1, w2, -⟩ := H.kindR h hc
  exact wp_ev (by exact r1) (wp_ev (by exact w1) (wp_ev (by exact w2) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure (wp_pure ⟨rfl, rfl⟩))))

/-- **`m_neutral`** -/
theorem neutral_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {c : Nat} (hc : c < 2 ^ 27) (hk : (fs.ct c).kind = 6) {x : W} {V : Val}
    (hx : RefM ty.pool.ms.at_ I fs x V) : wp (Nm.l_m_neutral C (nw c) x) (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  unfold Nm.l_m_neutral
  show wp (Nm.s_m_neutral C _ _).1 _ _ _
  dsimp only [Nm.s_m_neutral]
  obtain ⟨w, w1, q⟩ := H.ct ty _ _ _ _ h.pre.tab c hc
  obtain ⟨fl, f1, -⟩ := q.flags
  obtain ⟨-, -, -, -, -, -, r1, -⟩ := q.recu hk
  refine wp_ev (by exact w1) (wp_ev (by exact f1) (wp_ite (fun _ => wp_ev (by exact w1) (wp_ev (by exact r1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_ite (fun q1 => ?_) fun _ => wp_pure ⟨rfl, rfl⟩))) fun _ => wp_pure ⟨rfl, rfl⟩))
  have q1 := is_lit.mp q1
  cases hx with
  | lit h1 h2 => omega
  | val hv hx =>
    subst hx
    have := h.pre.v28 hv
    refine wp_ite (fun q => absurd (is_cell.mp q) (by omega)) fun _ => ?_
    exact wp_retS (wp_call ((neutv_wp (s := s.dec) H h.pre.dec hv).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x))
  | @cell i _ z hi hx hσ =>
    subst hx
    have ci := cref_toNat (i := i) (by omega)
    refine wp_ite (fun _ => ?_) fun q => absurd (is_cell.mpr (by omega)) q
    obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
    obtain ⟨hob, -⟩ := hW.at (hle _ _ hσ)
    rw [madr hi, MA4 hi]
    rcases hob with ⟨rfl, k, x, y, r0, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ | ⟨d, ls, r0, as, Ds, a0, a1, a2, a3, a4, a5, a6, -⟩
    · refine wp_ev (by exact a0) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => absurd ?_ q)
      rintro rfl
      rcases a8 with ⟨q | q, -⟩ | ⟨q, -⟩ | ⟨q | q | q, -⟩ <;> exact absurd q (by decide)
    · obtain ⟨u, u1, u2, -⟩ := H.kindR h.pre a6
      exact wp_ev (by exact a0) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_ev (by exact a1) (wp_ev (by exact u1) (wp_ev (by exact u2) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩))))

/-- **`m_stuck`** -/
theorem stuck_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {x : W} {V : Val} (hx : RefM ty.pool.ms.at_ I fs x V) :
    wp (Nm.l_m_stuck C x) (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hx1 : RefM σm I fs x V := hx.mono hle (fun _ _ => rfl) (.refl fs) h.pre.wf
  unfold Nm.l_m_stuck
  show wp (Nm.s_m_stuck C _).1 _ _ _
  dsimp only [Nm.s_m_stuck]
  refine wp_retS (wp_seqS (wp_while (fun vs s2 => ∃ x V, vs = [x] ∧ s2.mem = s.mem ∧ s2.ffi = s.ffi ∧ RefM σm I fs x V) ?_ ⟨x, V, rfl, rfl, rfl, hx1⟩))
  rintro vs ⟨m2, c2, f2⟩ ⟨y, V, rfl, e1, e2, hy⟩
  obtain rfl : m2 = s.mem := e1
  obtain rfl : f2 = s.ffi := e2
  refine ⟨if y >>> (30 : Nat) = 1 then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
  · have q : ¬ (y >>> (30 : Nat) = 1) := fun c => by simp only [c, ↓reduceIte] at q; exact absurd q (by decide)
    refine wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q2 => ?_
    have q2 : ¬ (268435456 : W).toNat ≤ y.toNat := q2
    rw [show (268435456 : W).toNat = 2 ^ 28 from rfl] at q2
    cases hy with
    | lit h1 h2 => omega
    | cell hi hx => have := cref_toNat (i := _) (Nat.lt_trans hi (by decide)); rw [← hx] at this; omega
    | val hv hx =>
    subst hx
    refine wp_call ((head_of_wp (s := St.dec ⟨s.mem, c2, s.ffi⟩) (h.pre.at rfl rfl) hv).imp ?_ fun _ _ _ x => wp_throw x)
    rintro x s1 ⟨rfl, rfl⟩
    obtain ⟨hd, t', hh, hhd, -⟩ := h.pre.headArgs hv
    rw [hh]
    obtain ⟨u, u1, u2⟩ := h.pre.tagR hhd
    refine wp_ev (by exact u1) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => ?_)
    obtain ⟨c, ls, -, hc, -, -, r1, -⟩ := u2 (Decidable.byContradiction q)
    obtain ⟨w, w1, w2, -⟩ := H.kindR h.pre hc
    exact wp_ev (by exact r1) (wp_ev (by exact w1) (wp_ev (by exact w2) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩)))
  · have q : y >>> (30 : Nat) = 1 := Decidable.byContradiction fun c => q (by simp only [c, ↓reduceIte])
    have q := is_cell.mp q
    cases hy with
    | lit h1 h2 => omega
    | val hv hx => have := h.pre.v28 hv; subst hx; omega
    | @cell i _ z hi hx hσ =>
    subst hx
    obtain ⟨hob, -⟩ := hW.at hσ
    show wp (PM.ev (fun s : St σ => ld32 C s.mem (265214230528 + (cref i &&& 1073741823) <<< (3 : Nat))) _) _ _ _
    simp only [List.getD, List.getElem?_cons_zero, Option.getD, List.set]
    rw [madr hi, MA4 hi, MA12 hi]
    rcases hob with ⟨rfl, k, x, y, r0, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ | ⟨d, ls, r0, as, Ds, a0, a1, a2, a3, a4, a5, a6, -⟩
    · refine wp_ev (by exact a0) (wp_ite (fun q => absurd q ?_) fun _ => wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun q => wp_ev (by exact a3) (wp_pure ?_))
      · rintro rfl
        rcases a8 with ⟨q | q, -⟩ | ⟨q, -⟩ | ⟨q | q | q, -⟩ <;> exact absurd q (by decide)
      · rcases a8 with ⟨-, R, hR, -⟩ | ⟨-, hR⟩ | ⟨hk, -⟩
        · exact ⟨r0, R, rfl, rfl, rfl, hR⟩
        · exact ⟨r0, _, rfl, rfl, rfl, hR⟩
        · exact absurd (by rcases hk with rfl | rfl | rfl <;> decide) q
    · obtain ⟨u, u1, u2, -⟩ := H.kindR h.pre a6
      exact wp_ev (by exact a0) (wp_ite (fun _ => wp_ev (by exact a1) (wp_ev (by exact u1) (wp_ev (by exact u2) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩)))) fun q => absurd rfl q)

/-- **`m_projst`** -/
theorem projst_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (hW : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs)
    {ws : List W} {f sn j c : Nat} {F : Val} {Ds : List Val} (hr : fs.vals[f]? = some (.proj sn j c)) (hf : VOK fs f) (hF : FEqv fs F (absV fs f)) (hS : Stk C s.mem b ws)
    (hb : b.toNat = base.toNat + 4 * ws.length) (hbt : TopOK base) (hR : RefsM ty.pool.ms.at_ I fs ws Ds) (hrea : Rea v0 fs (.app F Ds)) :
    wp (Nm.l_m_projst C (I.V f) base) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty s I fs base (RedR (.app F Ds))) X s := by
  have hN : s.clock ≤ N := Nat.le_of_lt h.clk
  unfold Nm.l_m_projst
  show wp (Nm.s_m_projst C _ _).1 _ _ _
  dsimp only [Nm.s_m_projst]
  obtain ⟨-, r2, -⟩ := h.pre.pre.vrow hf.1 hr rfl
  have hc : VOK fs c := by
    have := h.wf.rows f _ hr; exact ⟨this.1, Nat.lt_trans this.2 hf.2⟩
  refine wp_ev (by exact r2) (wp_retS (wp_callC hN (fun _ => neutv_wp (s := s.dec) H h.pre.pre.dec hc) fun w s1 hc1 hw => ?_))
  obtain ⟨e1, e2⟩ := hw
  have h0 := h.pre.same (Sx := Sx) (v0 := v0) (s' := s1) base e1 e2
  have hS1 : Stk C s1.mem b ws := by rw [e1]; exact hS
  refine wp_ite (fun _ => wp_popS ?_) fun _ => wp_popS ?_
  · rw [Fd_mgeneral hctx]
    refine wp_callC hc1 (fun hc => general_wp (s := s1.dec) H hW M ⟨hc, h0.pre.dec, h.v0⟩ hf hF hS1 hb hbt hR hrea) fun x s2 _ hw => wp_pure (.after h0 (Nat.le_refl _) hw)
  · rw [Fd_mstate hctx]
    refine wp_callC hc1 (fun hc => state_wp (s := s1.dec) H M ⟨hc, h0.pre.dec, h.v0⟩ hf hF hS1 hb hbt hR fun D hD => hrea.arg hD) fun x s2 _ hw => wp_pure (.after h0 (Nat.le_refl _) (hw.imp ?_))
    rintro ty' I' fs' - ⟨v, v1, rfl, v2⟩
    exact ⟨_, .val v1 rfl, v2.fact⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.neutral_wp
#print axioms ConPanqueque.Lift.Stores.stuck_wp
#print axioms ConPanqueque.Lift.Stores.projst_wp
