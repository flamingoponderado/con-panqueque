import ConPanqueque.Lift.Checker.ShIgl

/-!
# is a term another one with the terms of an array put in?

**`sc_dm_wp`**, **`sc_dml_wp`** (with levels): nothing is built, and an answer that is not 0 is right.  A budget ends long comparisons (0).
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- The cell of the budget. -/
def SBd (k : Nat) : Prop := k = 68720001056

section
variable {σ : Type}

/-- **The comparison of an argument**: the first tests of `J` are made here. -/
noncomputable def jaB (C : Ctx) (J : W → W → W → W → W → PM σ W) (h v w : W) (x : List W) : PM σ SR :=
  if h >>> (16 : Nat) ≤ x.getD 5 0 then if v ≠ w then PM.pure (SR.retv 0) else PM.pure (SR.norm x)
  else if h &&& 255 = 1 then
    PM.ev (fun s => ld32 C s.mem (v)) fun i =>
      if x.getD 4 0 ≤ i - x.getD 5 0 then PM.pure (SR.retv 0)
      else PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + (x.getD 4 0 - 1 - (i - x.getD 5 0)) <<< (2 : Nat))) fun u => if u ≠ w then PM.pure (SR.retv 0) else PM.pure (SR.norm x)
  else PM.popS (fun vs => vs.tail.tail.tail) ((J v (x.getD 3 0) (x.getD 4 0) (x.getD 5 0) w).call (fun r => if r = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (h :: w :: v :: x))) PM.throw)

/-- The same with levels. -/
noncomputable def jaL (C : Ctx) (J : W → W → W → W → W → PM σ W) (J' : W → W → W → W → W → W → PM σ W) (h v w : W) (x : List W) : PM σ SR :=
  if h &&& 256 = 0 then jaB C J h v w x
  else PM.popS (fun vs => vs.tail.tail.tail) ((J' v (x.getD 3 0) (x.getD 4 0) (x.getD 5 0) w (x.getD 7 0)).call (fun r => if r = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm (h :: w :: v :: x))) PM.throw)

/-- **The text after the kinds were compared**: `v` is the kind, `J` the comparison of two parts, `JA` that of two arguments. -/
noncomputable def dmT (C : Ctx) (J : W → W → W → W → W → W → PM σ W) (JA : W → W → W → List W → PM σ SR) (v : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld64 C s.mem 68720001056) fun v_2 =>
    if v_2 = 0 then PM.pure (SR.retv 0)
    else
      PM.upd (fun x => st64 C x 68720001056 (v_2 - 1))
        (PM.popS (fun vs => vs.tail.tail)
          ((if v = 12 then
                PM.ev (fun s => ld32 C s.mem (x.getD 0 0)) fun v_3 =>
                  PM.ev (fun s => ld32 C s.mem (x.getD 4 0)) fun v_4 =>
                    if v_3 ≠ v_4 then PM.pure (SR.retv 0)
                    else
                      PM.ev (fun s => ld32 C s.mem (x.getD 0 0 + 8)) fun v_5 =>
                        PM.ev (fun s => ld32 C s.mem (x.getD 4 0 + 8)) fun v_6 =>
                          if v_5 ≠ v_6 then PM.pure (SR.retv 0)
                          else
                            PM.ev (fun s => ld32 C s.mem (x.getD 0 0 + 4)) fun v_7 =>
                              PM.ev (fun s => ld32 C s.mem (x.getD 4 0 + 4)) fun v_8 =>
                                PM.pure (SR.cont (v_2 :: v :: (x.set 0 v_7).set 4 v_8))
              else PM.pure (SR.norm (v_2 :: v :: x))).seqS
            fun x =>
            (if x.getD 1 0 = 4 then
                  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0 + 4)) fun v =>
                    PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 6 0 + 4)) fun v_3 =>
                      PM.ev (fun s => ld32 C s.mem (v + 12)) fun h =>
                        (JA h v v_3 x).seqS fun x =>
                          PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0)) fun v =>
                            PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 6 0)) fun v_3 =>
                              PM.pure (SR.cont ((x.set 2 v).set 6 v_3))
                else PM.pure (SR.norm x)).seqS
              fun x =>
              PM.ev (fun s => ld32 C s.mem (x.getD 2 0)) fun v =>
                PM.ev (fun s => ld32 C s.mem (x.getD 6 0)) fun v_3 =>
                  ((J v (x.getD 3 0) (x.getD 4 0) (x.getD 5 0) v_3 (x.getD 7 0)).call
                        (fun w => if w = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm x))
                        PM.throw).seqS
                    fun x =>
                    (if x.getD 1 0 = 7 then
                          PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0 + 4)) fun v =>
                            PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 6 0 + 4)) fun v_4 =>
                              ((J v (x.getD 3 0) (x.getD 4 0) (x.getD 5 0) v_4 (x.getD 7 0)).call
                                    (fun w => if w = 0 then PM.pure (SR.retv 0) else PM.pure (SR.norm x))
                                    PM.throw).seqS
                                fun x =>
                                PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0 + 8)) fun v =>
                                  PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 6 0 + 8)) fun v_5 => PM.pure (SR.norm ((x.set 2 v).set 6 v_5))
                        else
                          PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 2 0 + 4)) fun v =>
                            PM.ev (fun x_1 => ld32 C x_1.mem (x.getD 6 0 + 4)) fun v_4 => PM.pure (SR.norm ((x.set 2 v).set 6 v_4))).seqS
                      fun x =>
                      if 65520 ≤ x.getD 5 0 then PM.pure (SR.retv 0)
                      else PM.pure (SR.norm (x.set 5 (x.getD 5 0 + 1)))))

/-- The texts. -/
noncomputable def dmP (C : Ctx) (a0 a1 a2 a3 a4 : W) : PM σ W :=
  ((PM.while (fun _ _ => some 1)
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 0 0 + 12)) fun v =>
        if v >>> (16 : Nat) ≤ x.getD 3 0 then PM.pure (SR.retv (if x.getD 0 0 = x.getD 4 0 then 1 else 0)) else
          PM.ev (fun s => ld8 C s.mem (x.getD 0 0 + 12)) fun v =>
            if v = 1 then
              PM.ev (fun s => ld32 C s.mem (x.getD 0 0)) fun y =>
                if y - x.getD 3 0 < x.getD 2 0 then
                  PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + (x.getD 2 0 - 1 - (y - x.getD 3 0)) <<< (2 : Nat))) fun y => PM.pure (SR.retv (if y = x.getD 4 0 then 1 else 0))
                else PM.pure (SR.retv 0)
            else
              PM.ev (fun s => ld8 C s.mem (x.getD 4 0 + 12)) fun v_1 =>
                if v_1 ≠ v then PM.pure (SR.retv 0) else dmT C (fun a b c d e _ => Nm.l_sc_dm C a b c d e) (jaB C (Nm.l_sc_dm C)) v x)
      [a0, a1, a2, a3, a4]).seqS fun _ => PM.pure (SR.retv 0)).retS

noncomputable def dmlP (C : Ctx) (a0 a1 a2 a3 a4 a5 : W) : PM σ W :=
  ((PM.while (fun _ _ => some 1)
      (fun x => PM.ev (fun s => ld8 C s.mem (x.getD 0 0 + 13)) fun v =>
        if v &&& 1 = 0 then (Nm.l_sc_dm C (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) (x.getD 3 0) (x.getD 4 0)).call (fun w => PM.pure (SR.retv w)) PM.throw else
          PM.ev (fun s => ld8 C s.mem (x.getD 0 0 + 12)) fun v => PM.ev (fun s => ld8 C s.mem (x.getD 4 0 + 12)) fun v_1 =>
            if v_1 ≠ v then PM.pure (SR.retv 0) else
              if v = 3 then
                PM.ev (fun s => ld32 C s.mem (x.getD 0 0)) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 4 0)) fun v_2 =>
                  if v ≠ v_2 then PM.pure (SR.retv 0) else
                    PM.ev (fun s => ld32 C s.mem (x.getD 0 0 + 4)) fun v =>
                      PM.popS List.tail ((Nm.l_sc_ls C v (x.getD 5 0)).call (fun w => PM.ev (fun s => ld32 C s.mem (x.getD 4 0 + 4)) fun y => PM.pure (SR.retv (if w = y then 1 else 0))) PM.throw)
              else if v = 2 then
                PM.ev (fun s => ld32 C s.mem (x.getD 0 0)) fun v =>
                  PM.popS List.tail ((Nm.l_linst C v (x.getD 5 0)).call (fun w => PM.ev (fun s => ld32 C s.mem (x.getD 4 0)) fun y => PM.pure (SR.retv (if w = y then 1 else 0))) PM.throw)
              else dmT C (fun a b c d e l => Nm.l_sc_dml C a b c d e l) (jaL C (Nm.l_sc_dm C) (Nm.l_sc_dml C)) v x)
      [a0, a1, a2, a3, a4, a5]).seqS fun _ => PM.pure (SR.retv 0)).retS

theorem Fd_sc_dm {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 100, 109]) [a0, a1, a2, a3, a4] = Nm.l_sc_dm C a0 a1 a2 a3 a4 := by
  unfold Fd; rw [Nm.F_sc_dm h]; rfl
theorem Fd_sc_dml {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 a5 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 100, 109, 108]) [a0, a1, a2, a3, a4, a5] = Nm.l_sc_dml C a0 a1 a2 a3 a4 a5 := by
  unfold Fd; rw [Nm.F_sc_dml h]; rfl

theorem sc_dm_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 : W) : Nm.l_sc_dm (σ := σ) C a0 a1 a2 a3 a4 = dmP C a0 a1 a2 a3 a4 := by
  have e1 : Nm.l_sc_dm (σ := σ) C = fun x0 x1 x2 x3 x4 => Fd C Nm.prog (nm [115, 99, 95, 100, 109]) [x0, x1, x2, x3, x4] := by funext x0 x1 x2 x3 x4; exact (Fd_sc_dm h _ _ _ _ _).symm
  unfold dmP dmT jaB
  conv => rhs; rw [e1]
  rfl

theorem sc_dml_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 a2 a3 a4 a5 : W) : Nm.l_sc_dml (σ := σ) C a0 a1 a2 a3 a4 a5 = dmlP C a0 a1 a2 a3 a4 a5 := by
  have e1 : Nm.l_sc_dml (σ := σ) C = fun x0 x1 x2 x3 x4 x5 => Fd C Nm.prog (nm [115, 99, 95, 100, 109, 108]) [x0, x1, x2, x3, x4, x5] := by funext x0 x1 x2 x3 x4 x5; exact (Fd_sc_dml h _ _ _ _ _ _).symm
  have e2 : Nm.l_sc_dm (σ := σ) C = fun x0 x1 x2 x3 x4 => Fd C Nm.prog (nm [115, 99, 95, 100, 109]) [x0, x1, x2, x3, x4] := by funext x0 x1 x2 x3 x4; exact (Fd_sc_dm h _ _ _ _ _).symm
  have e3 : Nm.l_sc_ls (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 108, 115]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ls h _ _).symm
  have e4 : Nm.l_linst (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [x0, x1] := by funext x0 x1; exact (Fd_li h _ _).symm
  unfold dmlP dmT jaL jaB
  conv => rhs; rw [e1, e2, e3, e4]
  rfl

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-- **An answer**: if it is not 0, `c` holds. -/
def Boo (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (g : Gs) (c : Prop) (w : W) (s' : St σ) : Prop := ∃ g', At p R φ N s' g' ∧ Up g g' ∧ (w ≠ 0 → c)

theorem Boo.no {s : St σ} {g g' : Gs} {c : Prop} (h : At p R φ N s g') (u : Up g g') : Boo p R φ N g c 0 s := ⟨g', h, u, fun h => absurd rfl h⟩

/-- Two terms of one kind. -/
inductive SameK (A : Atoms) : Expr → Expr → Prop
  | app (F X F' X' : Expr) : SameK A (.app F X) (.app F' X')
  | lam (T B T' B' : Expr) : SameK A (.lam T B) (.lam T' B')
  | pi (T B T' B' : Expr) : SameK A (.forallE T B) (.forallE T' B')
  | letE (T V B T' V' B' : Expr) : SameK A (.letE T V B) (.letE T' V' B')
  | proj (s s' : Name) (i i' : Nat) (E E' : Expr) : SameK A (.proj s i E) (.proj s' i' E')

theorem Inv.sameK (hC : Dm p.C) {m : W → W} {g : Gs} (h : Inv p m g) {n n' : Nat} {E V : Expr} (hn : g.D n = some E) (hn' : g.D n' = some V) (hc : cmp E = true) {t : W} (h1 : ld8 p.C m (nw n + 12) = some t) (h2 : ld8 p.C m (nw n' + 12) = some t) : SameK g.A E V := by
  obtain ⟨a, b, c, t1, fl, rg, w, r, -⟩ := h.rows.row n _ hn
  obtain ⟨a', b', c', t2, fl', rg', w', r', -⟩ := h.rows.row n' _ hn'
  have e1 := Option.some.inj ((w.rdT hC (h.rows.Rng hn)).symm.trans h1)
  have e2 := Option.some.inj ((w'.rdT hC (h.rows.Rng hn')).symm.trans h2)
  have := w.t; have := w'.t
  obtain rfl : t1 = t2 := (nw_iff (by omega) (by omega)).1 (e1.trans e2.symm)
  cases r <;> first | (cases r'; constructor; done) | simp [cmp] at hc

theorem At.budget (hY : Hyp p X) (hR : ClS SBd R) {s : St σ} {g : Gs} (hA : At p R φ N s g) (w : W) : At p R φ N { s with mem := upd1 s.mem (nw 68720001056) w } g := by
  have hC := hY.dm
  have e : ∀ k, k < 2 ^ 64 → k ≠ 68720001056 → upd1 s.mem (nw 68720001056) w (nw k) = s.mem (nw k) := fun k hk h => by rw [upd_nw _ _ (by decide) hk, ite_eq_right h]
  obtain ⟨h1, h2⟩ := hA.inv.par hY.fr hC (m' := upd1 s.mem (nw 68720001056) w) fun k hk hn => e k hk fun c => hn (by unfold Par; omega)
  exact ⟨h1, hR _ _ _ _ hA.r h2 fun k hk hn => e k (by unfold Par at hk; omega) hn, hA.ffi, hA.clk⟩

/-- What the comparison of two parts has to do. -/
def JOk (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (M : Nat) (f : Expr → Nat → Expr) (P Nn L : W) (J : W → W → W → W → W → W → PM σ W) : Prop :=
  ∀ (s : St σ) (g : Gs) (e v k : Nat) (E V : Expr), At p R φ N s g → s.clock < N → g.D e = some E → g.D v = some V → e < M → k ≤ 65520 → wp (J (nw e) P Nn (nw k) (nw v) L) (Boo p R φ N g (V = f E k)) X s

theorem JOk.call {M : Nat} {f : Expr → Nat → Expr} {P Nn L : W} {J : W → W → W → W → W → W → PM σ W} (hJ : JOk p R φ N X M f P Nn L J) {s : St σ} {g g0 : Gs} (hA : At p R φ N s g) (u0 : Up g0 g) {e v k : Nat} {E V : Expr} (he : g.D e = some E) (hv : g.D v = some V) (hM : e < M) (hk : k ≤ 65520) {K : PM σ SR} {Q : SR → St σ → Prop}
    (h0 : ∀ s' g', At p R φ N s' g' → Up g0 g' → Q (.retv 0) s') (h1 : ∀ s' g', At p R φ N s' g' → Up g g' → V = f E k → wp K Q X s') : wp ((J (nw e) P Nn (nw k) (nw v) L).call (fun w => if w = 0 then PM.pure (SR.retv 0) else K) PM.throw) Q X s := by
  refine wp_callN hA.clk (fun hc => hJ s.dec g e v k E V hA.dec hc he hv hM hk) ?_
  rintro w s' - ⟨g', h2, h3, h4⟩
  exact wp_ite (fun _ => wp_pure (h0 _ _ h2 (u0.trans h3))) fun c => h1 _ _ h2 h3 (h4 c)

/-- What the comparison of two arguments has to do. -/
def JAk (p : Pm) (R : (W → W) → Gs → Prop) (φ : HolFfiState σ) (N : Nat) (X : MlS → W → St σ → Prop) (M : Nat) (f : Expr → Nat → Expr) (P Nn L : W) (JA : W → W → W → List W → PM σ SR) : Prop :=
  ∀ (s : St σ) (g : Gs) (x : List W) (h : W) (e v k : Nat) (E V : Expr) (Q : SR → St σ → Prop), At p R φ N s g → g.D e = some E → g.D v = some V → e < M → k ≤ 65520 → Hw e E h → x.getD 3 0 = P → x.getD 4 0 = Nn → x.getD 5 0 = nw k → x.getD 7 0 = L →
    (∀ s' g', At p R φ N s' g' → Up g g' → Q (.retv 0) s') → (∀ s' g', At p R φ N s' g' → Up g g' → V = f E k → Q (.norm x) s') → wp (JA h (nw e) (nw v) x) Q X s

theorem jaB_wp (hY : Hyp p X) {b n : Nat} {vf : Nat → Expr} (hV : ∀ m g, R m g → Arb m g.D b n vf) {L : W} {J : W → W → W → W → W → PM σ W} (hJ : JOk p R φ N X (2 ^ 32) (ins vf n) (nw b) (nw n) L (fun a b c d e _ => J a b c d e)) :
    JAk p R φ N X (2 ^ 32) (ins vf n) (nw b) (nw n) L (jaB p.C J) := by
  intro s g x h e v k E V Q hA he hv _ hk hw x3 x4 x5 _ h0 h1
  have hC := hY.dm
  have l1 := hA.inv.rows.lt32 he; have l2 := hA.inv.rows.lt32 hv
  have rl := NM.rng_le E
  obtain ⟨v1, v2, v3, v4⟩ := hV _ _ hA.r
  unfold jaB
  rw [x3, x4, x5]
  refine wp_ite (fun c => wp_ite (fun _ => wp_pure (h0 _ _ hA (Up.refl _))) fun c1 => wp_pure (h1 _ _ hA (Up.refl _) ?_)) fun c => wp_ite (fun c1 => ?_) fun _ => wp_popS ?_
  · obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 c1)
    rw [ins_self (bounded_of_rng (by omega) ((hw.le (by omega)).1 c))]; exact Option.some.inj (hv.symm.trans he)
  · obtain ⟨i, rfl⟩ := hw.t.1 c1
    have c := mt (hw.le (k := k) (by omega)).2 c
    simp only [NM.rng] at c
    obtain ⟨t1, i1, t2⟩ := hA.inv.rdBvar hC he
    refine wp_ev t2 ?_
    rw [show nw i - nw k = nw (i - k) from nw_sub (by omega) (by omega)]
    refine wp_ite (fun _ => wp_pure (h0 _ _ hA (Up.refl _))) fun c1 => ?_
    rw [nw_le (by omega) (by omega)] at c1
    rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega), nw_sub (by omega) (by omega), nw_shl (by omega), nw_add]
    have q := v4 (i - k) (by omega)
    refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_ite (fun _ => wp_pure (h0 _ _ hA (Up.refl _))) fun h => wp_pure (h1 _ _ hA (Up.refl _) ?_))
    rw [show 2 ^ 2 * (n - 1 - (i - k)) = 4 * (n - 1 - (i - k)) by omega] at h
    have h := (nw_iff (by have := hA.inv.rows.lt32 q; omega) (by omega)).1 (Classical.not_not.1 h)
    rw [h, hv] at q
    rw [ins_bvar (by omega) (by omega)]; exact Option.some.inj q
  · refine wp_callN hA.clk (fun hc => hJ s.dec g e v k E V hA.dec hc he hv l1 hk) ?_
    rintro w s' - ⟨g', h2, h3, h4⟩
    exact wp_ite (fun _ => wp_pure (h0 _ _ h2 h3)) fun c => wp_pure (h1 _ _ h2 h3 (h4 c))

/-- **The step on parts.** -/
theorem dmT_wp (hY : Hyp p X) (hR : ClS SBd R) {M : Nat} {f : Expr → Nat → Expr} (hH : Hom f) {P Nn L : W} {J : W → W → W → W → W → W → PM σ W} (hJ : JOk p R φ N X M f P Nn L J) {JA : W → W → W → List W → PM σ SR} (hJA : JAk p R φ N X M f P Nn L JA) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e v k : Nat} {E V : Expr}
    (he : g.D e = some E) (hv : g.D v = some V) (hM : e < M) (hk : k ≤ 65520) (hc : cmp E = true) {t : W} (ht : ld8 p.C s.mem (nw e + 12) = some t) (ht' : ld8 p.C s.mem (nw v + 12) = some t) {tl : List W} (hL : tl.getD 0 0 = L) {Q : SR → St σ → Prop}
    (hr : ∀ s' g', At p R φ N s' g' → Up g g' → Q (.retv 0) s')
    (hq : ∀ s' g' e' v' k' E' V', At p R φ N s' g' → Up g g' → g'.D e' = some E' → g'.D v' = some V' → e' < M → k' ≤ 65520 → (V' = f E' k' → V = f E k) →
      Q (.cont (nw e' :: P :: Nn :: nw k' :: nw v' :: tl)) s' ∧ Q (.norm (nw e' :: P :: Nn :: nw k' :: nw v' :: tl)) s') :
    wp (dmT p.C J JA t (nw e :: P :: Nn :: nw k :: nw v :: tl)) Q X s := by
  have hC := hY.dm
  have hs := hA.inv.sameK hC he hv hc ht ht'
  have inj : ∀ {a b : Nat} {g' : Gs} {A B : Expr}, g'.D a = some A → g'.D b = some B → ∀ {m}, Inv p m g' → nw a = nw b → a = b := fun h1 h2 _ hi h => (nw_iff (by have := hi.rows.lt32 h1; omega) (by have := hi.rows.lt32 h2; omega)).1 h
  unfold dmT
  refine wp_ev (ld64_nw hC (k := 68720001056) (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_pure (hr _ _ hA (Up.refl _))) fun _ => ?_)
  refine wp_upd (st64_nw hC (k := 68720001056) _ (by decide) (by decide) (by decide)) (wp_popS (wp_seqS ?_))
  have hA1 := hA.budget hY hR (s.mem (nw 68720001056) - 1)
  revert hA1
  generalize ({ s with mem := upd1 s.mem (nw 68720001056) (s.mem (nw 68720001056) - 1) } : St σ) = s1
  intro hA1
  cases hs with
  | proj a a' i i' B B' =>
    obtain ⟨e1, i1, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := hA1.inv.rdProj hC he
    obtain ⟨-, j1, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := hA1.inv.rdProj hC hv
    obtain rfl : t = 12 := by
      obtain ⟨e0, -⟩ := hA.inv.rdProj hC he; exact (Option.some.inj (e0.symm.trans ht)).symm
    refine wp_pos rfl (wp_ev x3 (wp_ev y3 (wp_ite (fun _ => wp_pure (hr _ _ hA1 (Up.refl _))) fun c1 => wp_ev x5 (wp_ev y5 (wp_ite (fun _ => wp_pure (hr _ _ hA1 (Up.refl _))) fun c2 => wp_ev x4 (wp_ev y4 (wp_pure ?_)))))))
    obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 c1)
    obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 c2)
    exact (hq s1 g x2 y2 k B B' hA1 (Up.refl _) x8 y8 (by omega) hk fun h => by rw [hH.proj, h, x7, y7]).1
  | app F Y F' Y' =>
    obtain rfl : t = 4 := by
      obtain ⟨e0, -⟩ := hA.inv.rdApp hC he; exact (Option.some.inj (e0.symm.trans ht)).symm
    obtain ⟨-, a, b, -, a1, b1, -, a2, b2, -, a3, b3⟩ := hA1.inv.rdApp hC he
    obtain ⟨-, a', b', -, a1', b1', -, a2', b2', -⟩ := hA1.inv.rdApp hC hv
    refine wp_neg (by decide) (wp_pure (wp_seqS (wp_pos rfl (wp_ev b1 (wp_ev b1' ?_)))))
    obtain ⟨h, w1, w2⟩ := hA1.inv.hw hC b2
    refine wp_ev w1 (wp_seqS (hJA _ _ _ _ _ _ k _ _ _ hA1 b2 b2' (by omega) hk w2 rfl rfl rfl hL (fun s' g' h1 h2 => hr _ _ h1 h2) fun s2 g2 hA2 u2 h => ?_))
    obtain ⟨-, a, -, -, a1, -, -, a2, -, -, a3, -⟩ := hA2.inv.rdApp hC (u2.D _ _ he)
    obtain ⟨-, a', -, -, a1', -, -, a2', -⟩ := hA2.inv.rdApp hC (u2.D _ _ hv)
    exact wp_ev a1 (wp_ev a1' (wp_pure (hq s2 g2 a a' k F F' hA2 u2 a2 a2' (by omega) hk fun h' => by rw [hH.app, h, h']).1))
  | lam T B T' B' =>
    obtain rfl : t = 5 := by
      obtain ⟨e0, -⟩ := hA.inv.rdLam hC he; exact (Option.some.inj (e0.symm.trans ht)).symm
    obtain ⟨-, a, b, a1, b1, a2, b2, a3, b3⟩ := hA1.inv.rdLam hC he
    obtain ⟨-, a', b', a1', b1', a2', b2', -⟩ := hA1.inv.rdLam hC hv
    refine wp_neg (by decide) (wp_pure (wp_seqS (wp_neg (show ¬ (5 : W) = 4 by decide) (wp_pure (wp_ev a1 (wp_ev a1' (wp_seqS ?_)))))))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hL]
    refine hJ.call hA1 (Up.refl _) a2 a2' (by omega) hk (fun s' g' h1 h2 => hr _ _ h1 h2) fun s2 g2 hA2 u2 h => wp_pure (wp_seqS (wp_neg (show ¬ (5 : W) = 7 by decide) ?_))
    obtain ⟨-, a, b, -, b1, -, b2, -, b3⟩ := hA2.inv.rdLam hC (u2.D _ _ he)
    obtain ⟨-, a', b', -, b1', -, b2', -⟩ := hA2.inv.rdLam hC (u2.D _ _ hv)
    refine wp_ev b1 (wp_ev b1' (wp_pure (wp_ite (fun _ => wp_pure (hr _ _ hA2 u2)) fun c => wp_pure ?_)))
    have c : ¬ nw 65520 ≤ nw k := c
    rw [nw_le (by omega) (by omega)] at c
    show Q (.norm (_ :: _ :: _ :: (nw k + nw 1) :: _)) s2
    rw [nw_add]
    exact (hq s2 g2 b b' (k + 1) B B' hA2 u2 b2 b2' (by omega) (by omega) fun h' => by rw [hH.lam, h, h']).2
  | pi T B T' B' =>
    obtain rfl : t = 6 := by
      obtain ⟨e0, -⟩ := hA.inv.rdPi hC he; exact (Option.some.inj (e0.symm.trans ht)).symm
    obtain ⟨-, a, b, a1, b1, a2, b2, a3, b3⟩ := hA1.inv.rdPi hC he
    obtain ⟨-, a', b', a1', b1', a2', b2', -⟩ := hA1.inv.rdPi hC hv
    refine wp_neg (by decide) (wp_pure (wp_seqS (wp_neg (show ¬ (6 : W) = 4 by decide) (wp_pure (wp_ev a1 (wp_ev a1' (wp_seqS ?_)))))))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hL]
    refine hJ.call hA1 (Up.refl _) a2 a2' (by omega) hk (fun s' g' h1 h2 => hr _ _ h1 h2) fun s2 g2 hA2 u2 h => wp_pure (wp_seqS (wp_neg (show ¬ (6 : W) = 7 by decide) ?_))
    obtain ⟨-, a, b, -, b1, -, b2, -, b3⟩ := hA2.inv.rdPi hC (u2.D _ _ he)
    obtain ⟨-, a', b', -, b1', -, b2', -⟩ := hA2.inv.rdPi hC (u2.D _ _ hv)
    refine wp_ev b1 (wp_ev b1' (wp_pure (wp_ite (fun _ => wp_pure (hr _ _ hA2 u2)) fun c => wp_pure ?_)))
    have c : ¬ nw 65520 ≤ nw k := c
    rw [nw_le (by omega) (by omega)] at c
    show Q (.norm (_ :: _ :: _ :: (nw k + nw 1) :: _)) s2
    rw [nw_add]
    exact (hq s2 g2 b b' (k + 1) B B' hA2 u2 b2 b2' (by omega) (by omega) fun h' => by rw [hH.pi, h, h']).2
  | letE T U B T' U' B' =>
    obtain rfl : t = 7 := by
      obtain ⟨e0, -⟩ := hA.inv.rdLet hC he; exact (Option.some.inj (e0.symm.trans ht)).symm
    obtain ⟨-, a, b, c, a1, b1, c1, a2, b2, c2, a3, b3, c3⟩ := hA1.inv.rdLet hC he
    obtain ⟨-, a', b', c', a1', b1', c1', a2', b2', c2', -⟩ := hA1.inv.rdLet hC hv
    refine wp_neg (by decide) (wp_pure (wp_seqS (wp_neg (show ¬ (7 : W) = 4 by decide) (wp_pure (wp_ev a1 (wp_ev a1' (wp_seqS ?_)))))))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hL]
    refine hJ.call hA1 (Up.refl _) a2 a2' (by omega) hk (fun s' g' h1 h2 => hr _ _ h1 h2) fun s2 g2 hA2 u2 h => wp_pure (wp_seqS (wp_pos rfl ?_))
    obtain ⟨-, a, b, c, -, b1, -, -, b2, -, -, b3, -⟩ := hA2.inv.rdLet hC (u2.D _ _ he)
    obtain ⟨-, a', b', c', -, b1', -, -, b2', -⟩ := hA2.inv.rdLet hC (u2.D _ _ hv)
    refine wp_ev b1 (wp_ev b1' (wp_seqS ?_))
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hL]
    refine hJ.call hA2 u2 b2 b2' (by omega) hk (fun s' g' h1 h2 => hr _ _ h1 h2) fun s3 g3 hA3 u3 h2 => wp_pure ?_
    obtain ⟨-, a, b, c, -, -, c1, -, -, c2, -, -, c3⟩ := hA3.inv.rdLet hC (u3.D _ _ (u2.D _ _ he))
    obtain ⟨-, a', b', c', -, -, c1', -, -, c2', -⟩ := hA3.inv.rdLet hC (u3.D _ _ (u2.D _ _ hv))
    refine wp_ev c1 (wp_ev c1' (wp_pure (wp_ite (fun _ => wp_pure (hr _ _ hA3 (u2.trans u3))) fun c => wp_pure ?_)))
    have c : ¬ nw 65520 ≤ nw k := c
    rw [nw_le (by omega) (by omega)] at c
    show Q (.norm (_ :: _ :: _ :: (nw k + nw 1) :: _)) s3
    rw [nw_add]
    exact (hq s3 g3 _ _ (k + 1) B B' hA3 (u2.trans u3) c2 c2' (by omega) (by omega) fun h' => by rw [hH.letE, h, h2, h']).2

theorem Boo.le {N N' : Nat} {g g' : Gs} {c c' : Prop} {w : W} {s' : St σ} (h : Boo p R φ N' g' c w s') (hN : N' ≤ N) (u : Up g g') (hc : c → c') : Boo p R φ N g c' w s' :=
  let ⟨g2, h1, h2, h3⟩ := h; ⟨g2, ⟨h1.inv, h1.r, h1.ffi, Nat.le_trans h1.clk hN⟩, u.trans h2, fun h => hc (h3 h)⟩

theorem one_if {c : Prop} [Decidable c] (h : (if c then 1 else 0 : W) ≠ 0) : c := by
  by_cases h' : c
  · exact h'
  · rw [ite_eq_right h'] at h; exact absurd rfl h

/-- **`sc_dm`**: an answer that is not 0 says the term is the other one with the array put in. -/
theorem sc_dm_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hR : ClS SBd R) {b n : Nat} {vf : Nat → Expr} (hV : ∀ m g, R m g → Arb m g.D b n vf) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (e v k : Nat) (E V : Expr), At p R φ N s g → g.D e = some E → g.D v = some V → k ≤ 65520 →
      wp (Nm.l_sc_dm p.C (nw e) (nw b) (nw n) (nw k) (nw v)) (Boo p R φ N g (V = ins vf n E k)) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g e v k E V hA he hv hk
    have hC := hY.dm
    have hJ : JOk p R φ N X (2 ^ 32) (ins vf n) (nw b) (nw n) 0 (fun a b c d e _ => Nm.l_sc_dm p.C a b c d e) := fun s' g' e' v' k' E' V' h1 h2 h3 h4 _ h5 =>
      (ih s'.clock h2 s' g' e' v' k' E' V' ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h3 h4 h5).imp (fun w s2 h => h.le (Nat.le_of_lt h2) (Up.refl _) fun h => h) fun _ _ _ x => x
    obtain ⟨v1, v2, v3, -⟩ := hV _ _ hA.r
    rw [sc_dm_eq hctx]
    unfold dmP
    refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ g' e' v' k' E' V', vs = [nw e', nw b, nw n, nw k', nw v'] ∧ At p R φ N s' g' ∧ Up g g' ∧ g'.D e' = some E' ∧ g'.D v' = some V' ∧ k' ≤ 65520 ∧ (V' = ins vf n E' k' → V = ins vf n E k))
      ?_ ⟨g, e, v, k, E, V, rfl, hA, Up.refl _, he, hv, hk, fun h => h⟩))
    rintro _ s1 ⟨g1, e1, v1, k1, E1, V1, rfl, hA1, u1, he1, hv1, hk1, hg⟩
    refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => ?_⟩
    have hA1 := hA1.dec
    revert hA1; generalize s1.dec = s1; intro hA1
    have l1 := hA1.inv.rows.lt32 he1; have l2 := hA1.inv.rows.lt32 hv1
    have rl := NM.rng_le E1
    obtain ⟨hh, w1, w2⟩ := hA1.inv.hw hC he1
    have no : ∀ s' g', At p R φ N s' g' → Up g1 g' → Boo p R φ N g (V = ins vf n E k) 0 s' := fun _ _ h1 h2 => Boo.no h1 (u1.trans h2)
    have cc : hh >>> (16 : Nat) ≤ nw k1 ↔ NM.rng E1 ≤ k1 := by rw [w2.r, nw_le (by omega) (by omega)]
    refine wp_ev w1 (wp_ite (fun c => wp_pure ⟨g1, hA1, u1, fun h => ?_⟩) fun c => ?_)
    · obtain rfl := (nw_iff (by omega) (by omega)).1 (one_if h)
      refine hg ?_
      rw [ins_self (bounded_of_rng (by omega) (cc.1 c))]; exact Option.some.inj (hv1.symm.trans he1)
    have c := mt cc.2 c
    by_cases hb : ∃ i, E1 = .bvar i
    · obtain ⟨i, rfl⟩ := hb
      obtain ⟨t1, i1, t2⟩ := hA1.inv.rdBvar hC he1
      simp only [NM.rng] at c
      refine wp_ev t1 (wp_pos rfl (wp_ev t2 ?_))
      have e0 : nw i - nw k1 = nw (i - k1) := nw_sub (by omega) (by omega)
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [e0]
      refine wp_ite (fun c1 => ?_) fun _ => wp_pure (no _ _ hA1 (Up.refl _))
      have c1 := (nw_lt (by omega) (by omega)).1 c1
      rw [show (1 : W) = nw 1 from rfl, nw_sub (by omega) (by omega), nw_sub (by omega) (by omega), nw_shl (by omega), nw_add]
      have q := (hV _ _ hA1.r).2.2.2 (i - k1) c1
      refine wp_ev (ld32_rd hC (by omega) (by omega) (by omega)) (wp_pure ⟨g1, hA1, u1, fun h => hg ?_⟩)
      rw [show 2 ^ 2 * (n - 1 - (i - k1)) = 4 * (n - 1 - (i - k1)) by omega] at h
      have h := (nw_iff (by have := hA1.inv.rows.lt32 q; omega) (by omega)).1 (one_if h)
      rw [h, hv1] at q
      rw [ins_bvar (by omega) (by omega)]; exact Option.some.inj q
    · have hc : cmp E1 = true := by
        cases E1 <;> first | rfl | exact absurd ⟨_, rfl⟩ hb | exact absurd (Nat.zero_le _) c
      obtain ⟨t, fl, -, t3, -, t1, -, -, t4⟩ := hA1.inv.hd hC he1
      obtain ⟨t', fl', -, t2, -, t1', -⟩ := hA1.inv.hd hC hv1
      refine wp_ev t1 (wp_neg (fun c => hb (t4.1 ((nw_iff (b := 1) (by omega) (by decide)).1 c))) (wp_ev t1' (wp_ite (fun _ => wp_pure (no _ _ hA1 (Up.refl _))) fun c1 => ?_)))
      rw [Classical.not_not.1 c1] at t1'
      exact dmT_wp hY hR (ins_hom vf n) hJ (jaB_wp hY hV hJ) hA1 he1 hv1 l1 hk1 hc t1 t1' rfl no fun s' g' e' v' k' E' V' h1 h2 h3 h4 _ h5 h6 =>
        ⟨⟨g', e', v', k', E', V', rfl, h1, u1.trans h2, h3, h4, h5, fun h => hg (h6 h)⟩, ⟨g', e', v', k', E', V', rfl, h1, u1.trans h2, h3, h4, h5, fun h => hg (h6 h)⟩⟩

/-- **`sc_dml`**: the same with the levels of the instance `i` put in. -/
theorem sc_dml_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hφ : DropOk φ relName) (hR : ClT SBd R) {b n i : Nat} {I : NM.Inst} {vf : Nat → Expr} (hV : ∀ m g, R m g → Arb m g.D b n vf) (hI : Lvi R i I) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (e v k : Nat) (E V : Expr), At p R φ N s g → g.D e = some E → g.D v = some V → e < N1 → k ≤ 65520 →
      wp (Nm.l_sc_dml p.C (nw e) (nw b) (nw n) (nw k) (nw v) (nw i)) (Boo p R φ N g (V = inl I vf n E k)) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g e v k E V hA he hv hM hk
    have hC := hY.dm
    have hJ : JOk p R φ N X N1 (inl I vf n) (nw b) (nw n) (nw i) (fun a b c d e l => Nm.l_sc_dml p.C a b c d e l) := fun s' g' e' v' k' E' V' h1 h2 h3 h4 hM h5 =>
      (ih s'.clock h2 s' g' e' v' k' E' V' ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h3 h4 hM h5).imp (fun w s2 h => h.le (Nat.le_of_lt h2) (Up.refl _) fun h => h) fun _ _ _ x => x
    have hJA : JAk p R φ N X N1 (inl I vf n) (nw b) (nw n) (nw i) (jaL p.C (Nm.l_sc_dm p.C) (Nm.l_sc_dml p.C)) := by
      intro s' g' x h e' v' k' E' V' Q h1 h2 h3 hM h5 hw x3 x4 x5 x7 q0 q1
      unfold jaL
      refine wp_ite (fun c => ?_) fun _ => wp_popS ?_
      · refine jaB_wp hY hV (L := nw i) (fun s2 g2 e2 v2 k2 E2 V2 a1 _ a2 a3 _ a4 => sc_dm_wp hctx hY hR.cls hV N s2 g2 e2 v2 k2 E2 V2 a1 a2 a3 a4) s' g' x h e' v' k' E' V' Q h1 h2 h3 (h1.inv.rows.lt32 h2) h5 hw x3 x4 x5 x7 q0 fun s2 g2 a1 a2 a3 => q1 _ _ a1 a2 ?_
        rw [a3, inl_none (hw.l hM c)]
      · rw [x3, x4, x5, x7]
        refine wp_callN h1.clk (fun hc => hJ s'.dec g' e' v' k' E' V' h1.dec hc h2 h3 hM h5) ?_
        rintro w s2 - ⟨g2, a1, a2, a3⟩
        exact wp_ite (fun _ => wp_pure (q0 _ _ a1 a2)) fun c => wp_pure (q1 _ _ a1 a2 (a3 c))
    rw [sc_dml_eq hctx]
    unfold dmlP
    refine wp_retS (wp_seqS (wp_while (fun vs s' => ∃ g' e' v' k' E' V', vs = [nw e', nw b, nw n, nw k', nw v', nw i] ∧ At p R φ N s' g' ∧ Up g g' ∧ g'.D e' = some E' ∧ g'.D v' = some V' ∧ e' < N1 ∧ k' ≤ 65520 ∧ (V' = inl I vf n E' k' → V = inl I vf n E k))
      ?_ ⟨g, e, v, k, E, V, rfl, hA, Up.refl _, he, hv, hM, hk, fun h => h⟩))
    rintro _ s1 ⟨g1, e1, v1, k1, E1, V1, rfl, hA1, u1, he1, hv1, hM1, hk1, hg⟩
    refine ⟨1, rfl, fun h => absurd h (by decide), fun _ => ?_⟩
    have hA1 := hA1.dec
    revert hA1; generalize s1.dec = s1; intro hA1
    have l2 := hA1.inv.rows.lt32 hv1
    obtain ⟨fl, f1, f2, f3, -⟩ := hA1.inv.rdFl hC he1
    obtain ⟨t, t3, t1, k3, k2, k14, -⟩ := hA1.inv.rdTg hC he1
    obtain ⟨t', t3', t1', k3', k2', -⟩ := hA1.inv.rdTg hC hv1
    obtain ⟨j1, j2⟩ := hI _ _ hA1.r
    have no : ∀ s' g', At p R φ N s' g' → Up g1 g' → Boo p R φ N g (V = inl I vf n E k) 0 s' := fun _ _ h1 h2 => Boo.no h1 (u1.trans h2)
    refine wp_ev f2 (wp_ite (fun c => ?_) fun c => ?_)
    · refine wp_callN hA1.clk (fun _ => sc_dm_wp hctx hY hR.cls hV N s1.dec g1 e1 v1 k1 E1 V1 hA1.dec he1 hv1 hk1) fun w s' _ h => wp_pure (h.le (Nat.le_refl _) u1 fun h => hg ?_)
      rw [h, inl_none ((f3 hM1).1 ((nw_bit0 f1).1 c))]
    have hl : E1.hasLevelParam ≠ false := fun h => c ((nw_bit0 f1).2 ((f3 hM1).2 h))
    refine wp_ev t1 (wp_ev t1' (wp_ite (fun _ => wp_pure (no _ _ hA1 (Up.refl _))) fun c1 => ?_))
    obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 c1)
    refine wp_ite (fun c2 => ?_) fun c2 => wp_ite (fun c3 => ?_) fun c3 => ?_
    · have c2 := (nw_iff (b := 3) (by omega) (by decide)).1 c2
      obtain ⟨c, us, rfl⟩ := k3.1 c2; obtain ⟨c', us', rfl⟩ := k3'.1 c2
      obtain ⟨-, a, ls, a1, a2, a3, a4, a5, a6, a7⟩ := hA1.inv.rdConst hC he1
      obtain ⟨-, a', ls', a1', a2', a3', a4', a5', a6', a7'⟩ := hA1.inv.rdConst hC hv1
      refine wp_ev a1 (wp_ev a1' (wp_ite (fun _ => wp_pure (no _ _ hA1 (Up.refl _))) fun c4 => wp_ev a2 (wp_popS (wp_callN hA1.clk (fun _ => sc_ls_wp hctx hY hS hR.clu hφ hA1.dec a4 j1) ?_))))
      obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 c4)
      rintro _ s2 - ⟨g2, r, rfl, hA2, u2, r1, r2⟩
      have c2 := (hS.ok _ _ hA2.inv).2.2.1
      obtain ⟨-, b, l, -, b2, -, -, b5, -, b7⟩ := hA2.inv.rdConst hC (u2.D _ _ hv1)
      refine wp_ev b2 (wp_pure ⟨g2, hA2, u1.trans u2, fun h => hg ?_⟩)
      obtain rfl := (nw_iff (by omega) (by omega)).1 (one_if h)
      rw [b7, r2, j2, a6', a6, a7]; rfl
    · have c3 := (nw_iff (b := 2) (by omega) (by decide)).1 c3
      obtain ⟨u, rfl⟩ := k2.1 c3; obtain ⟨u', rfl⟩ := k2'.1 c3
      obtain ⟨-, l, a1, a2, a3, a4⟩ := hA1.inv.rdSort hC he1
      refine wp_ev a1 (wp_popS (wp_nx hR.clu.clo hA1 (hS.li X s1.dec g1 l i hY hA1.dec.inv (hφ.same hA1.dec.ffi) a2 j1) ?_))
      rintro _ s2 g2 hA2 u2 ⟨r, rfl, r1, r2⟩
      have c2 := (hS.ok _ _ hA2.inv).2.1
      obtain ⟨-, l', b1, -, b3, b4⟩ := hA2.inv.rdSort hC (u2.D _ _ hv1)
      refine wp_ev b1 (wp_pure ⟨g2, hA2, u1.trans u2, fun h => hg ?_⟩)
      obtain rfl := (nw_iff (by omega) (by omega)).1 (one_if h)
      rw [b4, r2, j2, a4]; rfl
    · have hc : cmp E1 = true := by
        have nv : isVar E1 = false := by
          cases E1 <;> first | rfl | (have := (hA1.inv.rows.fv _ _ he1).2 rfl; omega)
        cases E1 <;> first | rfl | exact absurd rfl hl | exact absurd (show true = false from nv) (by decide) | exact absurd (show nw t' = 3 by rw [k3.2 ⟨_, _, rfl⟩]; rfl) c2 | exact absurd (show nw t' = 2 by rw [k2.2 ⟨_, rfl⟩]; rfl) c3
      exact dmT_wp hY hR.cls (inl_hom I vf n) hJ hJA hA1 he1 hv1 hM1 hk1 hc t1 t1' rfl no fun s' g' e' v' k' E' V' h1 h2 h3 h4 hM h5 h6 =>
        ⟨⟨g', e', v', k', E', V', rfl, h1, u1.trans h2, h3, h4, hM, h5, fun h => hg (h6 h)⟩, ⟨g', e', v', k', E', V', rfl, h1, u1.trans h2, h3, h4, hM, h5, fun h => hg (h6 h)⟩⟩
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.sc_dm_eq
#print axioms ConPanqueque.Lift.Sh.sc_dml_eq
#print axioms ConPanqueque.Lift.Sh.dmT_wp
#print axioms ConPanqueque.Lift.Sh.sc_dm_wp
#print axioms ConPanqueque.Lift.Sh.sc_dml_wp
