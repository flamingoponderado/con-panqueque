import ConPanqueque.Lift.Trial.McStack

/-!
# Trial: the operands of a number

**`inner_wp`** (`m_inner`): an argument that is itself an operation on two arguments, `InnerM`; **`again_wp`** (`m_again`): a cell stands for a second one.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (natOpResult Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD)
open NM (MRed Eqv Eqvs clo slot uses natResult Val)

variable {σ : Type}

/-! ## The parts of a closure -/

/-- The parts of an application's closure are determined by it. -/
theorem clo_sub {f a f' a' : Expr} {i j : NM.Inst} {s t : List Val} (h : clo (.app f a) i s = clo (.app f' a') j t) :
    f = f' ∧ a = a' ∧ clo f i s = clo f j t ∧ clo a i s = clo a j t := by
  unfold clo at h
  injection h with h1 h2 h3
  injection h1 with h1 h1'
  subst h1; subst h1'
  have hs : ∀ k, uses (.app f a) k = true → slot s k = slot t k := fun k hk => by
    rw [← NM.slot_uses (s := s) hk, ← NM.slot_uses (s := t) hk, h3]
  have hi : (Expr.app f a).hasLevelParam = true → i = j := fun q => by
    unfold NM.instFor at h2; rw [q] at h2; exact h2
  refine ⟨rfl, rfl, NM.clo_congr (fun q => hi ?_) fun k hk => hs k (NM.uses_app.1 hk), NM.clo_congr (fun q => hi ?_) fun k hk => hs k (NM.uses_app.2 hk)⟩ <;>
    simp [Expr.hasLevelParam, q]

/-- `V` is the closure of the constant `N` applied to two arguments, with the closures `A1` and `A0`. -/
def InnerM (V : Val) (N : Name) (A1 A0 : Val) : Prop := ∃ a1 a0 i l, V = clo (.app (.app (.const N []) a1) a0) i l ∧ A1 = clo a1 i l ∧ A0 = clo a0 i l

theorem InnerM.eqv {V A1 A0 : Val} {N : Name} (h : InnerM V N A1 A0) (fs : State) : FEqv fs V (.app (.const N []) [A1, A0]) := by
  obtain ⟨a1, a0, i, l, rfl, rfl, rfl⟩ := h
  intro env _
  have h1 : Eqv env (clo (.app (.const N []) a1) i l) (.app (.const N []) [clo a1 i l]) :=
    (NM.clo_app _ _ _ _).trans (Eqv.app (by simpa using NM.clo_const (env := env) N [] i l) (.refl _))
  exact (NM.clo_app _ _ _ _).trans ((h1.app (.refl _)).trans (NM.eqv_app_app _ _ _))

theorem absNRow_app {a : Atoms} {g : Nat → Expr} {r : NRec} {F A : Expr} (h : absNRow a g r = .app F A) : ∃ f x hd, r = .app f x hd ∧ g f = F ∧ g x = A := by
  cases r with
  | app f x hd => injection h with h1 h2; exact ⟨_, _, _, rfl, h1, h2⟩
  | _ => exact nomatch h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty ty1 : Gh} {b b1 base kb kb' : W} {s s1 : St σ} {I I1 : IdMap} {fs fs1 : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {Lp : Nat → Nat} {Rl : Nat → W}

/-- The nodes of the two arguments. -/
theorem InnerM.node (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n ii : Nat} {l : List Val} (hn : n < fs.nodes.size) {V A1 A0 : Val} {M : Name}
    (hV : V = clo (absN fs.atoms fs.nodes n) (fs.atoms.inst ii) l) (hi : InnerM V M A1 A0) :
    ∃ f x hd y g hd', NRow C s.mem I nn (I.N n) (.app f x hd) ∧ NRow C s.mem I nn (I.N f) (.app g y hd') ∧ x < fs.nodes.size ∧ y < fs.nodes.size ∧
      A0 = clo (absN fs.atoms fs.nodes x) (fs.atoms.inst ii) l ∧ A1 = clo (absN fs.atoms fs.nodes y) (fs.atoms.inst ii) l := by
  obtain ⟨a1, a0, i, l0, e, rfl, rfl⟩ := hi
  obtain ⟨r, h1, h2, h3, -, -⟩ := h.nodeR hn
  have e2 : absN fs.atoms fs.nodes n = .app (.app (.const M []) a1) a0 := by
    have q := hV.symm.trans e
    unfold clo at q; injection q
  rw [e2] at h2
  obtain ⟨f, x, hd, rfl, f1, f2⟩ := absNRow_app h2.symm
  have kf := h3 f (by simp [NRec.kids]); have kx := h3 x (by simp [NRec.kids])
  obtain ⟨r', g1, g2, g3, -, -⟩ := h.nodeR (a := f) (by omega)
  rw [f1] at g2
  obtain ⟨g, y, hd', rfl, j1, j2⟩ := absNRow_app g2.symm
  have ky := g3 y (by simp [NRec.kids])
  rw [hV, e2] at e
  obtain ⟨-, -, c1, c2⟩ := clo_sub e
  obtain ⟨-, -, -, c3⟩ := clo_sub c1
  exact ⟨f, x, hd, y, g, hd', h1, g1, by omega, by omega, by rw [f2, c2], by rw [j2, c3]⟩

set_option maxRecDepth 8000 in
theorem lin_dec : ∀ i : Nat, i < 14 → ¬ ((11781 : W) >>> i &&& 1 = 0) → Big.LinOp i := by unfold Big.LinOp; decide

/-- What `m_inner` finds. -/
def MInR (V : Val) (r w : W) (σm : MSt) : Prop := w = 0 ∨ ∃ op M A1 A0 i, w = nw (op + 1) ∧ Big.LinOp op ∧ opNs[op]? = some M ∧ InnerM V M A1 A0 ∧ i < 2 ^ 29 ∧ r = cref i ∧ σm i = some ⟨.cell V, 2⟩

/-- **`m_inner`** -/
theorem inner_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {r lim : W} {V : Val} (hr : RefM ty.pool.ms.at_ I fs r V) :
    wp (Nm.l_m_inner C r lim) (fun w s' => s' = s ∧ MInR V r w ty.pool.ms.at_) X s := by
  have hsh : ∀ x : W, x >>> (30 : Nat) = 1 → 2 ^ 30 ≤ x.toNat ∧ x.toNat < 2 ^ 31 := fun x q => by
    have q := congrArg BitVec.toNat q
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1 : W).toNat = 1 from rfl] at q; omega
  have no : (fun w s' => s' = s ∧ MInR V r w ty.pool.ms.at_) (0 : W) s := ⟨rfl, .inl rfl⟩
  unfold Nm.l_m_inner
  show wp (Nm.s_m_inner C _ _).1 _ _ _
  dsimp only [Nm.s_m_inner]
  refine wp_retS (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure no)))
  cases hr with
  | lit h1 h2 => have := hsh _ q; omega
  | val hv hx => have := h.pre.v28 hv; subst hx; have := hsh _ q; omega
  | @cell i _ z hi hx hσ =>
  subst hx
  refine wp_ite (fun _ => ?_) fun _ => wp_pure (wp_pure no)
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  obtain ⟨hob, -⟩ := hW.at (hle _ _ hσ)
  rw [madr hi, MA4 hi]
  rcases hob with ⟨rfl, k, x, y, r0, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ | ⟨c, ls, r0, as, Ds, a0, -⟩
  rotate_left
  · exact wp_ev (by exact a0) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure (wp_pure no))
  refine wp_ev (by exact a0) (wp_ite (fun _ => wp_ev (by exact a1) ?_) fun _ => wp_pure (wp_pure no))
  subst a5
  obtain ⟨r, h1, h2, h3, -, -⟩ := h.pre.nodeR a4
  -- the tag of an application
  have tag : ∀ {N : W} {r : NRec}, NRow C s.mem I nn N r → ∃ t, ld8 C s.mem (N <<< (4 : Nat) + 12) = some t ∧ (t = 4 → ∃ f x hd, r = .app f x hd) := fun {N r} q => by
    cases r <;> simp only [NRow] at q
    case app f x hd => exact ⟨_, q.1, fun _ => ⟨_, _, _, rfl⟩⟩
    case lit k x =>
      refine ⟨_, q.1, fun e => ?_⟩
      have e := congrArg BitVec.toNat e
      rw [nw_toNat (by omega), show (4 : W).toNat = 4 from rfl] at e; omega
    all_goals exact ⟨_, q.1, fun e => absurd e (by decide)⟩
  obtain ⟨t, t1, t2⟩ := tag h1
  refine wp_ev (by exact t1) (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure no))
  obtain ⟨f, x0, hd, rfl⟩ := t2 q
  obtain ⟨-, u1, -⟩ := h1
  have kf := h3 f (by simp [NRec.kids])
  refine wp_ev (by exact u1) ?_
  obtain ⟨r', g1, g2, g3, -, -⟩ := h.pre.nodeR (a := f) (by omega)
  obtain ⟨t, t1, t2⟩ := tag g1
  refine wp_ev (by exact t1) (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure no))
  obtain ⟨g, x1, hd', rfl⟩ := t2 q
  obtain ⟨-, u1, -⟩ := g1
  have kg := g3 g (by simp [NRec.kids])
  refine wp_ev (by exact u1) ?_
  obtain ⟨r', j1, j2, -, -, -⟩ := h.pre.nodeR (a := g) (by omega)
  obtain ⟨t, t1, -, -, t2⟩ := j1.tags
  refine wp_ev (by exact t1) (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure no))
  obtain ⟨c, ls, rfl⟩ := t2 q
  obtain ⟨-, u1, u2, u3, u4⟩ := j1
  refine wp_ev (by exact u2) (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure no))
  obtain rfl : ls = 0 := nw_inj (by omega) (by decide) q
  refine wp_ev (by exact u1) (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure no))
  have hc : c < 4096 := by rw [BitVec.lt_def, nw_toNat (by omega), show (4096 : W).toNat = 4096 from rfl] at q; exact q
  obtain ⟨o, o1, o2⟩ := hW.fix.ot c hc
  have eo : (272730423296 : W) + nw c = otA c := by
    apply BitVec.eq_of_toNat_eq
    unfold otA
    rw [BitVec.toNat_add, nw_toNat (by omega), show (272730423296 : W).toNat = 272730423296 from rfl, BitVec.toNat_ofNat]
  rw [eo]
  refine wp_ev (by exact o1) (wp_ite (fun _ => wp_pure (wp_pure no)) fun q => ?_)
  obtain ⟨op, M, rfl, hM, hcM⟩ := o2.resolve_left q
  have ho : op < 14 := (List.getElem?_eq_some_iff.mp hM).1
  have e1 : (nw (op + 1) - 1).toNat = op := by
    rw [BitVec.toNat_sub, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
  rw [e1]
  refine wp_ite (fun _ => ?_) fun q => absurd (by omega) q
  refine wp_ite (fun _ => wp_pure (wp_pure no)) fun q => wp_pure ⟨rfl, .inr ⟨op, M, clo (absN fs.atoms fs.nodes x1) (fs.atoms.inst ii) l, clo (absN fs.atoms fs.nodes x0) (fs.atoms.inst ii) l, i, rfl,
    lin_dec op ho q, hM, ⟨absN fs.atoms fs.nodes x1, absN fs.atoms fs.nodes x0, _, _, ?_, rfl, rfl⟩, hi, rfl, hσ⟩⟩
  rw [a7, h2]
  show clo (.app (absN fs.atoms fs.nodes f) _) _ _ = _
  rw [g2]
  show clo (.app (.app (absN fs.atoms fs.nodes g) _) _) _ _ = _
  rw [j2]
  show clo (.app (.app (.const (fs.atoms.name c) (fs.atoms.lvls 0)) _) _) _ _ = _
  rw [h.pre.wf.atoms.lvls0, hcM]

/-- **`m_again`**: only words of the machine change. -/
theorem again_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {i : Nat} {V : Val} (hi : i < 2 ^ 29) (hσ : ty.pool.ms.at_ i = some ⟨.cell V, 2⟩) :
    wp (Nm.l_m_again C (cref i)) (fun _ s' => (∃ ty', MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty' b s' I fs) ∧ s'.ffi = s.ffi ∧ ∀ q, ¬ MaOwn q → s'.mem q = s.mem q) X s := by
  have hwf := h.pre.wf
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hhi := hW.hi
  have hσ1 := hle _ _ hσ
  obtain ⟨hob, r1, -, r3⟩ := hW.at hσ1
  have r3 : i + 2 ≤ mp := r3
  unfold Nm.l_m_again
  show wp (Nm.s_m_again C _).1 _ _ _
  dsimp only [Nm.s_m_again]
  refine wp_retS (wp_call ((m_new_wp (s := s.dec) h.pre.evc.hX hmp hhi (a := 16) (by decide)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro w s1 ⟨z, hz, rfl, hz2, hm1, hf1⟩
  obtain rfl : z = 2 := hz
  have hj : mp < 2 ^ 29 := by omega
  have hP := MPc_nat
  have i0 := MA_toNat (i := i) (k := 0) (by omega)
  have i1 := MA_toNat (i := i) (k := 1) (by omega)
  have i2 := MA_toNat (i := i) (k := 2) (by omega)
  have j0 := MA_toNat (i := mp) (k := 0) (by omega)
  have j2 := MA_toNat (i := mp) (k := 2) (by omega)
  rcases hob with ⟨-, k, x, y, r0, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ | ⟨c, ls, r0, as, Ds, -, -, -, -, -, -, -, -, -, a9, -⟩
  rotate_left
  · omega
  rw [madr hi, madr hj, MA4 hi, MA8 hi, MA12 hi, MA8 hj]
  -- the old cell's words, as long as nothing but the new object is written
  have old : ∀ {m : W → W} {k : Nat}, k < 4 → (∀ q : W, ¬ MFreeW mp q → m q = s.mem q) → ld32 C m (MA i k) = ld32 C s.mem (MA i k) := fun {m k} hk hm => by
    have := MA_toNat (i := i) (k := k) (by omega)
    have := Memo.align8_toNat (MA i k)
    exact ld32_congr (by omega) (hm _ fun c => by
      unfold MFreeW at c
      rcases c with c | c | c
      · omega
      · have := congrArg BitVec.toNat c; omega
      · have := congrArg BitVec.toNat c; have := MXc_nat; omega)
  have u1 : ∀ q : W, ¬ MFreeW mp q → s1.mem q = s.mem q := fun q hq => by rw [hm1]; exact upd1_ne _ _ fun c => hq (.inr (.inl c))
  have d0 : C.dom (MA mp 0) = true := H.dom _ (by omega) (by omega) (by omega)
  have d2 : C.dom (MA mp 2) = true := H.dom _ (by omega) (by omega) (by omega)
  refine wp_ev (a := x) (by show ld32 C s1.mem _ = _; rw [old (by decide) u1]; exact a1) (wp_st64 d0 ?_)
  have u2 : ∀ q : W, ¬ MFreeW mp q → upd1 s1.mem (MA mp 0) (x <<< (32 : Nat)) q = s.mem q := fun q hq => by
    rw [upd1_ne _ _ fun c => hq (.inl (by rw [c]; omega))]; exact u1 q hq
  refine wp_ev (a := y) (by show ld32 C (upd1 s1.mem _ _) _ = _; rw [old (by decide) u2]; exact a2) (wp_st64 d2 ?_)
  have u3 : ∀ q : W, ¬ MFreeW mp q → upd1 (upd1 s1.mem (MA mp 0) (x <<< (32 : Nat))) (MA mp 2) y q = s.mem q := fun q hq => by
    rw [upd1_ne _ _ fun c => hq (.inl (by rw [c]; omega))]; exact u2 q hq
  have w0 : upd1 (upd1 s1.mem (MA mp 0) (x <<< (32 : Nat))) (MA mp 2) y (MA mp 0) = x <<< (32 : Nat) := by
    rw [upd1_ne _ _ (ne_of_toNat (by omega))]; exact upd1_self _ _ _
  have w2 : upd1 (upd1 s1.mem (MA mp 0) (x <<< (32 : Nat))) (MA mp 2) y (MA mp 2) = y := upd1_self _ _ _
  have wP : upd1 (upd1 s1.mem (MA mp 0) (x <<< (32 : Nat))) (MA mp 2) y MPc = nw (mp + 2) := by
    rw [upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega)), hm1]; exact upd1_self _ _ _
  generalize upd1 (upd1 s1.mem (MA mp 0) (x <<< (32 : Nat))) (MA mp 2) y = m3 at u3 w0 w2 wP
  have dP : C.dom MPc = true := H.dom _ (by decide) (by decide) (by decide)
  have hN32 : (I.N n).toNat < 2 ^ 32 := by have := H.nd _ _ _ _ _ h.pre.tab n a4; omega
  have hy32 : y.toNat < 2 ^ 32 := ld32_lt (by omega) a2
  have hle2 := hW.leSet ⟨.cell V, 2⟩
  have hA := h.alloc (Sx := Sx) (v0 := v0) (s' := { s1 with mem := m3 }) H.env H.ma hle hW (e := ⟨.cell V, 2⟩) (by show 0 < 2; decide) (mp' := mp + 2) (Nat.le_refl _) (by omega)
    (by show SameF s.ffi s1.ffi; rw [hf1]; exact .refl _) u3 (by show ld64 C m3 MPc = _; unfold ld64; rw [ite_eq_left dP, wP]) (by
      have q := cloObj (C := C) (σm := σm.set mp ⟨.cell V, 2⟩) (m := m3) (k := 0) hj (fun j hj' => by
        have := MA_toNat (i := mp) (k := j) (by omega); have := Memo.align8_toNat (MA mp j)
        exact H.dom _ (by omega) (by omega) (by omega)) (.inl rfl) a4 hN32 ((a6.up (hle2) hwf)) hy32 (by rw [w0, a5]; exact (BitVec.or_zero).symm) w2
      rw [← a7] at q; exact q)
  obtain ⟨σ2, mp2, ep2, sh2, hle3, hW3, hmp3⟩ := hA.pre.open H.ma
  have hV2 : σ2 mp = some ⟨.cell V, 2⟩ := hle3 _ _ (MSt.set_self _ _ _)
  have hVi : σ2 i = some ⟨.cell V, 2⟩ := hle3 _ _ (hle2 _ _ hσ1)
  obtain ⟨m4, g1, g2, g3, g4⟩ := st32_obj (m := m3) H.dom hi (show 0 < 2 * 2 by decide) (by omega) 5
  obtain ⟨m5, f1, f2, f3, f4⟩ := st32_obj (m := m4) H.dom hi (show 3 < 2 * 2 by decide) (by omega) (cref mp)
  refine wp_upd (by exact g1) (wp_upd (by exact f1) (wp_pure ?_))
  have hB := hA.pre.poke (Sx := Sx) (v0 := v0) (s' := { s1 with mem := m5 }) H.env H.ma hle3 hW3 hmp3 hVi rfl (fun q hq => (f4 q hq).trans (g4 q hq))
    (.inl ⟨rfl, ⟨5, x, y, cref mp, n, ii, l, by rw [f3 0 (by decide) (by decide), g2]; rfl, by rw [f3 1 (by decide) (by decide), g3 1 (by decide) (by decide), old (by decide) u3]; exact a1,
      by rw [f3 2 (by decide) (by decide), g3 2 (by decide) (by decide), old (by decide) u3]; exact a2, by rw [f2, lo32_small (by rw [cref_toNat (by omega)]; omega)], a4, a5,
      a6.up (hle2.trans hle3) hwf, a7, .inr (.inl ⟨rfl, .cell hj rfl hV2⟩)⟩⟩)
  refine ⟨⟨_, hA.trans hB (Nat.le_refl _)⟩, hf1, fun q hq => ?_⟩
  have hq' : ¬ (265214230528 + 8 * i ≤ q.toNat ∧ q.toNat < 265214230528 + 8 * (i + 2)) := fun c => hq (by unfold MaOwn; omega)
  exact ((f4 q hq').trans (g4 q hq')).trans (u3 q fun c => hq c.own)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.inner_wp
#print axioms ConPanqueque.Lift.Stores.again_wp
