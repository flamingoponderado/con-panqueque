import ConPanqueque.Lift.Checker.ShCell

/-!
# `sc_sz`: how big a term is

Nothing depends on the answer but which walk is taken; what is shown is that it does no harm.  **`sc_sz_wp`**.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

section
variable {σ : Type}

/-- The size of the part `v` is added. -/
noncomputable def szC (C : Ctx) (v h : W) (x : List W) : PM σ SR :=
  if 65536 ≤ h then
    if h &&& 255 ≠ 1 then
      PM.ev (fun x => ld32 C x.mem (214748366848 + v <<< (4 : Nat) + 4)) fun u =>
        PM.popS (fun vs => vs.tail.tail.tail)
          ((if u = 0 then (Nm.l_sc_sz C v).call (fun w => PM.pure (SR.norm (w :: h :: v :: x))) PM.throw else PM.pure (SR.norm (u :: h :: v :: x))).seqS fun x => PM.pure (SR.norm (x.set 6 (x.getD 6 0 + x.getD 0 0))))
    else PM.pure (SR.norm x)
  else PM.pure (SR.norm x)

/-- On to the part at `o`. -/
noncomputable def szN (C : Ctx) (o : List W → W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (o x)) fun v => PM.ev (fun s => ld32 C s.mem ((x.set 2 v).getD 2 0 <<< (4 : Nat) + 12)) fun y =>
    if y < 65536 then PM.pure (SR.brk ((x.set 2 v).set 3 (x.getD 3 0 + 1))) else PM.pure (SR.norm ((x.set 2 v).set 3 (x.getD 3 0 + 1)))

noncomputable def szB (C : Ctx) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld8 C s.mem (x.getD 0 0 <<< (4 : Nat) + 12)) fun v =>
    PM.popS (fun vs => vs.tail.tail)
      ((if v = 1 then PM.pure (SR.brk (v :: x.getD 0 0 <<< (4 : Nat) :: x)) else PM.pure (SR.norm (v :: x.getD 0 0 <<< (4 : Nat) :: x))).seqS fun x =>
        (if x.getD 0 0 = 4 then
            PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 4)) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat) + 12)) fun h => (szC C v h x).seqS fun x =>
              PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v => PM.ev (fun s => ld32 C s.mem ((x.set 2 v).getD 2 0 <<< (4 : Nat) + 12)) fun y =>
                (if y < 65536 then PM.pure (SR.brk ((x.set 2 v).set 3 (x.getD 3 0 + 1))) else PM.pure (SR.norm ((x.set 2 v).set 3 (x.getD 3 0 + 1)))).seqS fun x => PM.pure (SR.cont x)
          else PM.pure (SR.norm x)).seqS fun x =>
          (if x.getD 0 0 ≠ 12 then
              PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat) + 12)) fun h => (szC C v h x).seqS fun x =>
                if x.getD 0 0 = 7 then PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 8)) fun v => PM.ev (fun s => ld32 C s.mem (v <<< (4 : Nat) + 12)) fun h => szC C v h x
                else PM.pure (SR.norm x)
            else PM.pure (SR.norm x)).seqS fun x => szN C (fun x => x.getD 1 0 + 4) x)

noncomputable def szP (C : Ctx) (a0 : W) : PM σ W :=
  ((PM.while (fun x1 _ => some (if x1.getD 1 0 < 256 then 1 else 0)) (szB C) [a0, 1, a0]).seqS fun x =>
    (if 256 < x.getD 1 0 then PM.pure (SR.norm (x.set 1 256)) else PM.pure (SR.norm x)).seqS fun x =>
      PM.upd (fun m => st32 C m (214748366848 + x.getD 2 0 <<< (4 : Nat) + 4) (x.getD 1 0)) (PM.pure (SR.retv (x.getD 1 0)))).retS

theorem Fd_sc_sz {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 115, 122]) [a0] = Nm.l_sc_sz C a0 := by
  unfold Fd; rw [Nm.F_sc_sz h]; rfl

theorem sc_sz_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Nm.l_sc_sz (σ := σ) C a0 = szP C a0 := by
  have e : ∀ x0, Nm.l_sc_sz (σ := σ) C x0 = Fd C Nm.prog (nm [115, 99, 95, 115, 122]) [x0] := fun _ => (Fd_sc_sz h _).symm
  unfold szP szB szN szC
  simp only [e]
  rw [← e]; rfl

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-- A small number. -/
def SzQ (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (w : W) (s : St σ) : Prop := ∃ n, w = nw n ∧ n ≤ 256 ∧ At p R φ N s g

/-- The five variables of the loop's body. -/
def SzM (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (t q a : W) (b : Nat) (e : W) (l : List W) (s : St σ) : Prop := ∃ z, l = [t, q, a, nw z, e] ∧ z ≤ b ∧ At p R φ N s g

theorem szC_wp (hC : Dm p.C) {g : Gs} {s : St σ} (hA : At p R φ N s g) {v : Nat} {E : Expr} (hv : g.D v = some E) {h : W} (hw : Hw v E h)
    (ih : 1 ≤ NM.rng E → s.dec.clock < N → wp (Nm.l_sc_sz p.C (nw v)) (SzQ p R φ N g) X s.dec) {t q a e : W} {z b : Nat} (hz : z ≤ b) (hb : b + 2 ^ 32 < 2 ^ 64) :
    wp (szC p.C (nw v) h [t, q, a, nw z, e]) (normQ (SzM p R φ N g t q a (b + 2 ^ 32) e)) X s := by
  have hr := (hA.inv.rows.Rng hv).ad; have hr' := hA.inv.rows.Rng hv; unfold Rng at hr'
  have same : wp (PM.pure (SR.norm [t, q, a, nw z, e])) (normQ (SzM p R φ N g t q a (b + 2 ^ 32) e)) X s := wp_pure ⟨z, rfl, by omega, hA⟩
  have fin : ∀ (u : Nat) (s' : St σ), u ≤ 2 ^ 32 → At p R φ N s' g → wp (PM.pure (SR.norm ([nw u, h, nw v, t, q, a, nw z, e].set 6 ([nw u, h, nw v, t, q, a, nw z, e].getD 6 0 + [nw u, h, nw v, t, q, a, nw z, e].getD 0 0))))
      (popQ (fun vs => vs.tail.tail.tail) (normQ (SzM p R φ N g t q a (b + 2 ^ 32) e))) X s' := fun u s' hu h' =>
    wp_pure ⟨z + u, by show [t, q, a, nw z + nw u, e] = _; rw [nw_add], by omega, h'⟩
  unfold szC
  refine wp_ite (fun c => wp_ite (fun _ => ?_) fun _ => same) fun _ => same
  have c : 1 ≤ NM.rng E := by have := (hw.k 0 (by omega)).1 (by unfold kk; exact c); omega
  rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add]
  refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_popS (wp_seqS (wp_ite (fun _ => ?_) fun _ => wp_pure (fin _ _ (Nat.le_of_lt (rd_lt _ _)) hA))))
  refine wp_callN (Q' := SzQ p R φ N g) hA.clk (fun hc => ?_) fun w s' _ ⟨n, hn, h1, h2⟩ => wp_pure (by rw [hn]; exact fin n s' (by omega) h2)
  exact ih c hc

/-- The loop's variables: a part with loose variables, the size so far, the term. -/
def SzI (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (e : W) (l : List W) (s : St σ) : Prop :=
  ∃ a z A, l = [nw a, nw z, e] ∧ z ≤ 2 ^ 40 ∧ g.D a = some A ∧ 1 ≤ NM.rng A ∧ At p R φ N s g

/-- At the end: a size. -/
def SzE (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (e : W) (l : List W) (s : St σ) : Prop := ∃ a z, l = [a, nw z, e] ∧ z ≤ 2 ^ 40 ∧ At p R φ N s g

/-- How the body ends. -/
def SzR (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (e : W) : SR → St σ → Prop
  | .norm l, s | .cont l, s => SzI p R φ N g e l s
  | .brk l, s => SzE p R φ N g e l s
  | .retv _, _ => False

/-- The step to the part `b` with the head word `h`. -/
theorem szN_wp (hC : Dm p.C) {g : Gs} {s : St σ} (hA : At p R φ N s g) {t q a e : W} {z b : Nat} {B : Expr} (hz : z < 2 ^ 40) (hb : g.D b = some B) {o : List W → W} (ho : ld32 p.C s.mem (o [t, q, a, nw z, e]) = some (nw b)) :
    wp (szN p.C o [t, q, a, nw z, e]) (popQ (fun vs => vs.tail.tail) (SzR p R φ N g e)) X s := by
  obtain ⟨h, h1, h2⟩ := hA.inv.hw hC hb
  refine wp_ev ho (wp_ev h1 (wp_ite (fun c => wp_pure ⟨nw b, z + 1, ?_, by omega, hA⟩) fun c => wp_pure ⟨b, z + 1, B, ?_, by omega, hb, ?_, hA⟩))
  · show [nw b, nw z + nw 1, e] = _; rw [nw_add]
  · show [nw b, nw z + nw 1, e] = _; rw [nw_add]
  · have := (h2.k 0 (by omega)).1 (by unfold kk; exact BitVec.not_lt.1 c); omega

theorem szB_wp (hC : Dm p.C) {g : Gs} (ih : ∀ (s : St σ) (v : Nat) (E : Expr), At p R φ N s g → s.dec.clock < N → g.D v = some E → 1 ≤ NM.rng E → wp (Nm.l_sc_sz p.C (nw v)) (SzQ p R φ N g) X s.dec)
    {s : St σ} (hA : At p R φ N s g) {a z : Nat} {A : Expr} {e : W} (ha : g.D a = some A) (hr : 1 ≤ NM.rng A) (hz : z < 256) : wp (szB p.C [nw a, nw z, e]) (SzR p R φ N g e) X s := by
  have hc : ∀ {s' : St σ} {v : Nat} {E : Expr}, At p R φ N s' g → g.D v = some E → 1 ≤ NM.rng E → s'.dec.clock < N → wp (Nm.l_sc_sz p.C (nw v)) (SzQ p R φ N g) X s'.dec := fun h1 h2 h3 h4 => ih _ _ _ h1 h4 h2 h3
  unfold szB
  cases A with
  | fvar | sort | const | lit => simp [NM.rng] at hr
  | bvar i =>
    refine wp_ev (hA.inv.rdBvar hC ha).1 (wp_popS (wp_seqS (wp_pos rfl (wp_pure ⟨nw a, z, rfl, by omega, hA⟩))))
  | app F Y =>
    obtain ⟨e1, a1, b1, c1, r1, r2, r3, d1, d2, d3, -⟩ := hA.inv.rdApp hC ha
    obtain ⟨h, h1, h2⟩ := hA.inv.hw hC d2
    refine wp_ev e1 (wp_popS (wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (wp_seqS (wp_pos rfl ?_))))))
    refine wp_ev r2 (wp_ev h1 (wp_seqM _ (szC_wp hC hA d2 h2 (hc hA d2) (Nat.le_of_lt hz) (by omega)) ?_))
    rintro _ s1 ⟨z1, rfl, hz1, hA1⟩
    obtain ⟨-, a1, b1, c1, r1, r2, r3, d1, d2, d3, -⟩ := hA1.inv.rdApp hC ha
    obtain ⟨h, h1, h2⟩ := hA1.inv.hw hC d1
    refine wp_ev r1 (wp_ev h1 (wp_seqS (wp_ite (fun c => wp_pure ⟨nw a1, z1 + 1, ?_, by omega, hA1⟩) fun c => wp_pure (wp_pure ⟨a1, z1 + 1, F, ?_, by omega, d1, ?_, hA1⟩))))
    · show [nw a1, nw z1 + nw 1, e] = _; rw [nw_add]
    · show [nw a1, nw z1 + nw 1, e] = _; rw [nw_add]
    · have := (h2.k 0 (by omega)).1 (by unfold kk; exact BitVec.not_lt.1 c); omega
  | proj sn i E =>
    obtain ⟨e1, -, a1, b1, r1, r2, r3, d1, d2, d3, -⟩ := hA.inv.rdProj hC ha
    refine wp_ev e1 (wp_popS (wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (wp_seqS (wp_neg (fun c => c rfl) (wp_pure ?_))))))))))
    exact szN_wp hC hA (by omega) d3 r2
  | lam T B =>
    obtain ⟨e1, a1, b1, r1, r2, d1, d2, -⟩ := hA.inv.rdLam hC ha
    obtain ⟨h, h1, h2⟩ := hA.inv.hw hC d1
    refine wp_ev e1 (wp_popS (wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (wp_seqS (wp_pos (nw_ne (by decide) (by decide) (by decide)) ?_)))))))))
    refine wp_ev r1 (wp_ev h1 (wp_seqM _ (szC_wp hC hA d1 h2 (hc hA d1) (Nat.le_of_lt hz) (by omega)) ?_))
    rintro _ s1 ⟨z1, rfl, hz1, hA1⟩
    obtain ⟨-, a1, b1, r1, r2, d1, d2, -⟩ := hA1.inv.rdLam hC ha
    exact wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (szN_wp hC hA1 (by omega) d2 r2))
  | forallE T B =>
    obtain ⟨e1, a1, b1, r1, r2, d1, d2, -⟩ := hA.inv.rdPi hC ha
    obtain ⟨h, h1, h2⟩ := hA.inv.hw hC d1
    refine wp_ev e1 (wp_popS (wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (wp_seqS (wp_pos (nw_ne (by decide) (by decide) (by decide)) ?_)))))))))
    refine wp_ev r1 (wp_ev h1 (wp_seqM _ (szC_wp hC hA d1 h2 (hc hA d1) (Nat.le_of_lt hz) (by omega)) ?_))
    rintro _ s1 ⟨z1, rfl, hz1, hA1⟩
    obtain ⟨-, a1, b1, r1, r2, d1, d2, -⟩ := hA1.inv.rdPi hC ha
    exact wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (szN_wp hC hA1 (by omega) d2 r2))
  | letE T V B =>
    obtain ⟨e1, a1, b1, c1, r1, r2, r3, d1, d2, d3, -⟩ := hA.inv.rdLet hC ha
    obtain ⟨h, h1, h2⟩ := hA.inv.hw hC d1
    refine wp_ev e1 (wp_popS (wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (wp_seqS (wp_neg (nw_ne (by decide) (by decide) (by decide)) (wp_pure (wp_seqS (wp_pos (nw_ne (by decide) (by decide) (by decide)) ?_)))))))))
    refine wp_ev r1 (wp_ev h1 (wp_seqM _ (szC_wp hC hA d1 h2 (hc hA d1) (Nat.le_of_lt hz) (by omega)) ?_))
    rintro _ s1 ⟨z1, rfl, hz1, hA1⟩
    obtain ⟨-, a1, b1, c1, r1, r2, r3, d1, d2, d3, -⟩ := hA1.inv.rdLet hC ha
    obtain ⟨h, h1, h2⟩ := hA1.inv.hw hC d3
    refine wp_pos rfl (wp_ev r3 (wp_ev h1 ((szC_wp hC hA1 d3 h2 (hc hA1 d3) hz1 (by omega)).imp ?_ fun _ _ _ x => x)))
    rintro (l | l | l | w) s2 h
    · obtain ⟨z2, rfl, hz2, hA2⟩ := h
      obtain ⟨-, a1, b1, c1, r1, r2, r3, d1, d2, d3, -⟩ := hA2.inv.rdLet hC ha
      exact szN_wp hC hA2 (by omega) d2 r2
    all_goals exact h.elim

/-- **`sc_sz`**: a number up to 256, kept at the term. -/
theorem sc_sz_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hR : Clo R) : ∀ (N : Nat) (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → 1 ≤ NM.rng E → wp (Nm.l_sc_sz p.C (nw e)) (SzQ p R φ N g) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g e E hA he hr
    have hC := hY.dm
    have q := (hA.inv.rows.Rng he).ad; have q' := hA.inv.rows.Rng he; unfold Rng at q'
    rw [sc_sz_eq hctx]
    unfold szP
    refine wp_retS (wp_seqS (wp_while (SzI p R φ N g (nw e)) ?_ ⟨e, 1, E, rfl, by omega, he, hr, hA⟩))
    have fin : ∀ (a : W) (z : Nat) (s1 : St σ), z ≤ 2 ^ 40 → At p R φ N s1 g → wp ((if 256 < [a, nw z, nw e].getD 1 0 then PM.pure (SR.norm ([a, nw z, nw e].set 1 256)) else PM.pure (SR.norm [a, nw z, nw e])).seqS fun x =>
        PM.upd (fun m => st32 p.C m (214748366848 + x.getD 2 0 <<< (4 : Nat) + 4) (x.getD 1 0)) (PM.pure (SR.retv (x.getD 1 0)))) (retQ (SzQ p R φ N g)) X s1 := fun a z s1 hz hA1 => by
      have put : ∀ z, z ≤ 256 → wp (PM.upd (fun m => st32 p.C m (214748366848 + nw e <<< (4 : Nat) + 4) (nw z)) (PM.pure (SR.retv (nw z)))) (retQ (SzQ p R φ N g)) X s1 := fun z hz => by
        have := hA1.inv.put hY.fr hC (o := 4) (w := z) he ⟨by omega, by omega, fun c => absurd c (by decide), fun c => absurd c (by decide), fun _ _ c => by omega, fun c => by omega⟩ (fun _ => ?_)
          fun h1 c => by unfold Big at c; omega
        · rw [nw_shl (by omega), show (214748366848 : W) = nw 214748366848 from rfl, show (4 : W) = nw 4 from rfl, nw_add, nw_add]
          exact wp_upd (st32_w hC _ (by omega) (by omega) (by omega)) (wp_pure ⟨z, rfl, hz, this.1, hR _ _ _ _ hA1.r this.2, hA1.ffi, hA1.clk⟩)
        · cases E <;> first | rfl | simp [NM.rng] at hr
      refine wp_seqS (wp_ite (fun _ => wp_pure (put 256 (by omega))) fun c => wp_pure (put z ?_))
      have := mt (nw_lt (a := 256) (b := z) (by omega) (by omega)).2 c; omega
    rintro _ s1 ⟨a, z, A, rfl, hz, ha, hr1, hA1⟩
    refine ⟨_, rfl, fun _ => fin _ z s1 hz hA1, fun c => ?_⟩
    have hz' : z < 256 := by
      by_cases c1 : z < 256
      · exact c1
      · exact absurd (ite_eq_right fun c' => c1 ((nw_lt (b := 256) (by omega) (by omega)).1 c')) c
    refine (szB_wp hC (fun s v E h1 h2 h3 h4 => ?_) hA1.dec ha hr1 hz').imp ?_ fun _ _ _ x => x
    · exact (ih s.dec.clock h2 s.dec g v E ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h3 h4).imp (fun w s' ⟨n, h5, h6, h7⟩ => ⟨n, h5, h6, h7.inv, h7.r, h7.ffi, Nat.le_trans h7.clk (Nat.le_of_lt h2)⟩) fun _ _ _ x => x
    · rintro (l | l | l | w) s2 h
      · exact h
      · obtain ⟨a, z, rfl, h1, h2⟩ := h; exact fin a z s2 h1 h2
      · exact h
      · exact h.elim

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_sz_wp
