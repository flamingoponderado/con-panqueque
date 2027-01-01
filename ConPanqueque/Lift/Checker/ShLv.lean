import ConPanqueque.Lift.Checker.ShFt

/-!
# a term at other levels

**`sc_lg_wp`**: the walk; **`sc_instlv_wp`**: a permanent term with a level substitution.
-/

namespace ConPanqueque.Lift.Sh
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals
open ConLeche ConLeche.Sem ConLeche.SetModel ConLeche.Model ConLeche.Model.Rules NM.L2 NM.Sh

/-- **The parameter of the walk** is the substitution `I`, with the number `i`. -/
def Lvz (R : (W → W) → Gs → Prop) (i : Nat) (I : NM.Inst) : Prop := ∀ m g, R m g → m (nw 68720001032) = nw i ∧ i < g.A.nin ∧ g.A.inst i = I

section
variable {p : Pm} {m : W → W} {g : Gs}

theorem Inv.rdFl (hC : Dm p.C) (h : Inv p m g) {n : Nat} {e : Expr} (hn : g.D n = some e) : ∃ fl, fl < 256 ∧ ld8 p.C m (nw n <<< (4 : Nat) + 13) = some (nw fl) ∧ (n < N1 → fl % 2 = 0 → e.hasLevelParam = false) ∧ (N1 ≤ n → fl = 0) := by
  obtain ⟨a, b, c, t, fl, rg, w, r, hg, h1, h2⟩ := h.rows.row n e hn
  exact ⟨fl, w.fl, w.rdF hC (h.rows.Rng hn), h1, h2⟩

/-- The kind of a loose variable or a literal. -/
theorem Inv.rdAtm (hC : Dm p.C) (h : Inv p m g) {n : Nat} {e : Expr} (hn : g.D n = some e) (ha : (∃ i, e = .bvar i) ∨ ∃ l, e = .lit l) : ∃ t, ld8 p.C m (nw n <<< (4 : Nat) + 12) = some (nw t) ∧ (t = 1 ∨ 8 ≤ t ∧ t < 12) := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n e hn
  refine ⟨t, w.rdT hC (h.rows.Rng hn), ?_⟩
  rcases ha with ⟨i, rfl⟩ | ⟨l, rfl⟩ <;> cases r <;> omega

theorem nw_bit0 {fl : Nat} (h : fl < 256) : nw fl &&& 1 = 0 ↔ fl % 2 = 0 := by
  rw [show (1 : W) = nw (2 ^ 1 - 1) from rfl, nw_and (by omega)]; exact nw_iff (b := 0) (by omega) (by decide)

theorem lf_hom (I : NM.Inst) : Hom fun e _ => lf I e := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem lf_none {I : NM.Inst} {e : Expr} (h : e.hasLevelParam = false) : lf I e = e := Expr.instantiateLevelParams_eq_self h

/-- Without free variables it stays so; the number is below `N3`. -/
theorem Inv.lf3 (h : Inv p m g) {I : NM.Inst} {e r : Nat} {E : Expr} (he : g.D e = some E) (e1 : e < N1) (hr : g.D r = some (lf I E)) : r < N3 := by
  have h1 := (h.lt_sn hr).2.2.2.2
  by_cases c : N3 < r
  · have := (h.rows.fv _ _ hr).1 c
    unfold lf at this; rw [Expr.hasFvar_instantiateLevelParams] at this
    have := (h.rows.fv _ _ he).2 this; omega
  · omega
end

section
variable {σ : Type}

/-! ## The text of the walk -/

/-- Looking up by the term alone. -/
noncomputable def gm0P (C : Ctx) (e g v1 : W) (x : List W) : PM σ SR :=
  if v1 = e then PM.ev (fun s => ld64 C s.mem (mslot (mkey e 0) + 8)) fun v2 => if v2 >>> (32 : Nat) = g then PM.pure (SR.retv (v2 &&& 4294967295)) else PM.pure (SR.norm (g :: mslot (mkey e 0) :: x))
  else PM.pure (SR.norm (g :: mslot (mkey e 0) :: x))

noncomputable def mput0P (C : Ctx) (x : List W) : PM σ SR :=
  PM.upd (fun m => st64 C m (x.getD 2 0) (x.getD 4 0)) (PM.upd (fun m => st64 C m (x.getD 2 0 + 8) (x.getD 1 0 <<< (32 : Nat) ||| x.getD 0 0)) (PM.pure (SR.retv (x.getD 0 0))))

/-- A constant at other levels, its list of levels instantiated; a sort. -/
noncomputable def lcP (C : Ctx) (e w : W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (e <<< (4 : Nat) + 4)) fun v => if w = v then PM.pure (SR.retv e) else PM.ev (fun s => ld32 C s.mem (e <<< (4 : Nat))) fun v => PM.popS List.tail ((Nm.l_sc_mk C 3 v w 0).call (fun w => PM.pure (SR.retv w)) PM.throw)
noncomputable def lsP (C : Ctx) (w : W) : PM σ SR := PM.popS List.tail ((Nm.l_sc_mk C 2 w 0 0).call (fun w => PM.pure (SR.retv w)) PM.throw)

/-- The new term; `x` is: the walk, the slot, the kind, the term. -/
noncomputable def lgB (C : Ctx) (rc : W → PM σ W) (x : List W) : PM σ SR :=
  if x.getD 2 0 = 12 then PM.ev (fun s => ld32 C s.mem (x.getD 3 0 <<< (4 : Nat) + 4)) fun y => (rc y).call (fun w =>
    PM.ev (fun s => ld32 C s.mem (x.getD 3 0 <<< (4 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 <<< (4 : Nat) + 8)) fun v2 => PM.popS List.tail ((Nm.l_sc_mk C 12 v w v2).call (fun w1 => PM.pure (SR.norm (w :: w1 :: x))) PM.throw)) PM.throw
  else if ((if x.getD 2 0 < 4 then 1 else 0) ||| if 7 < x.getD 2 0 then 1 else 0 : W) = 0 then
    PM.ev (fun s => ld32 C s.mem (x.getD 3 0 <<< (4 : Nat))) fun y => (rc y).call (fun w => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 <<< (4 : Nat) + 4)) fun v => PM.popS List.tail ((rc v).call (fun w1 =>
      if x.getD 2 0 = 4 then PM.popS List.tail ((Nm.l_sc_mka C w w1).call (fun w2 => PM.pure (SR.norm (w1 :: w :: w2 :: x))) PM.throw)
      else if x.getD 2 0 = 7 then PM.ev (fun s => ld32 C s.mem (x.getD 3 0 <<< (4 : Nat) + 8)) fun v => PM.popS List.tail ((rc v).call (fun w2 =>
          PM.popS List.tail ((Nm.l_sc_mk C 7 w w1 w2).call (fun w3 => PM.pure (SR.norm (w2 :: w1 :: w :: w3 :: x))) PM.throw)) PM.throw)
      else PM.popS List.tail ((Nm.l_sc_mk C (x.getD 2 0) w w1 0).call (fun w2 => PM.pure (SR.norm (w1 :: w :: w2 :: x))) PM.throw)) PM.throw)) PM.throw
  else PM.throw (nm [69, 114, 114]) 22

noncomputable def lgP (C : Ctx) (a0 : W) : PM σ W :=
  PM.ev (fun s => ld8 C s.mem (a0 <<< (4 : Nat) + 13)) fun v => if v &&& 1 = 0 then PM.pure a0 else
    PM.ev (fun s => ld8 C s.mem (a0 <<< (4 : Nat) + 12)) fun v =>
      ((if v = 3 then PM.ev (fun s => ld32 C s.mem (a0 <<< (4 : Nat) + 4)) fun y => PM.ev (fun s => ld64 C s.mem 68720001032) fun y1 => (Nm.l_sc_ls C y y1).call (fun w => lcP C a0 w) PM.throw
        else PM.pure (SR.norm [v, a0])).seqS fun x =>
        (if x.getD 0 0 = 2 then PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (4 : Nat))) fun y => PM.ev (fun s => ld64 C s.mem 68720001032) fun y1 => (Nm.l_linst C y y1).call (fun w => lsP C w) PM.throw
          else PM.pure (SR.norm x)).seqS fun x =>
          PM.ev (fun s => ld64 C s.mem 68720001024) fun g => PM.ev (fun s => ld64 C s.mem (mslot (mkey (x.getD 1 0) 0))) fun v1 =>
            PM.popS (fun vs => vs.tail.tail) ((gm0P C (x.getD 1 0) g v1 x).seqS fun x => PM.popS List.tail ((lgB C (Nm.l_sc_lg C) x).seqS (mput0P C)))).retS

theorem Fd_sc_lg {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 108, 103]) [a0] = Nm.l_sc_lg C a0 := by
  unfold Fd; rw [Nm.F_sc_lg h]; rfl

theorem sc_lg_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 : W) : Nm.l_sc_lg (σ := σ) C a0 = lgP C a0 := by
  have e1 : Nm.l_sc_lg (σ := σ) C = fun x0 => Fd C Nm.prog (nm [115, 99, 95, 108, 103]) [x0] := by funext x0; exact (Fd_sc_lg h _).symm
  have e2 : Nm.l_sc_ls (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 108, 115]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ls h _ _).symm
  have e3 : Nm.l_linst (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [x0, x1] := by funext x0 x1; exact (Fd_li h _ _).symm
  unfold lgP lgB lcP lsP gm0P mput0P
  conv => rhs; rw [e1, e2, e3]
  rfl

variable {p : Pm} {R : (W → W) → Gs → Prop} {φ : HolFfiState σ} {N : Nat} {X : MlS → W → St σ → Prop}

/-! ## Constants and sorts -/

theorem lc_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e ls i : Nat} {c : Name} (he : g.D e = some (.const c (g.A.lvls ls))) (hl : ls < g.A.nls) (hi : i < g.A.nin)
    {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g (lf (g.A.inst i) (.const c (g.A.lvls ls))) w s' → Q (.retv w) s') : wp ((Nm.l_sc_ls p.C (nw ls) (nw i)).call (fun w => lcP p.C (nw e) w) PM.throw) Q X s := by
  refine wp_callN hA.clk (fun _ => sc_ls_wp hctx hY hS hR hφ hA.dec hl hi) ?_
  rintro _ s1 - ⟨g1, r, rfl, h1, u1, r1, r2⟩
  have hC := hY.dm
  obtain ⟨-, a, b, e1, e2, a27, b1, b32, hc, hb⟩ := h1.inv.rdConst hC (u1.D _ _ he)
  have c2 := (hS.ok _ _ h1.inv).2.2.1
  unfold lcP
  have ev : lf (g.A.inst i) (.const c (g.A.lvls ls)) = .const c (g1.A.lvls r) := by rw [r2]; rfl
  refine wp_ev e2 (wp_ite (fun c => wp_pure (hQ _ _ ⟨g1, e, rfl, ?_, h1, u1⟩)) fun _ => wp_ev e1 (wp_popS (wp_mk hR h1 (e := .const c (g1.A.lvls r)) ?_ fun w s' h => wp_pure (hQ _ _ (by rw [ev]; exact h.up u1)))))
  · obtain rfl := (nw_iff (by omega) (by omega)).1 c
    rw [ev, ← hb]; exact u1.D _ _ he
  · rw [hc]; exact mkConst_wp hY hS h1.dec.inv (hφ.same h1.dec.ffi) a27 r1 (by omega)

theorem ls_wp (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {l i : Nat} (hl : l < g.A.nl) (hi : i < g.A.nin)
    {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g (lf (g.A.inst i) (.sort (g.A.lvl l))) w s' → Q (.retv w) s') : wp ((Nm.l_linst p.C (nw l) (nw i)).call (fun w => lsP p.C w) PM.throw) Q X s := by
  refine wp_nx hR hA (hS.li X s.dec g l i hY hA.dec.inv (hφ.same hA.dec.ffi) hl hi) ?_
  rintro _ s1 g1 h1 u1 ⟨r, rfl, r1, r2⟩
  have c2 := (hS.ok _ _ h1.inv).2.1
  have ev : lf (g.A.inst i) (.sort (g.A.lvl l)) = .sort (g1.A.lvl r) := by rw [r2]; rfl
  exact wp_popS (wp_mk hR h1 (mkSort_wp hY hS h1.dec.inv (hφ.same h1.dec.ffi) r1 (by omega)) fun w s' h => wp_pure (hQ _ _ (by rw [ev]; exact h.up u1)))

/-! ## The memo -/

theorem key0 {e : Nat} (h : e < 2 ^ 32) : mkey (nw e) 0 = nw e := by
  show mkey (nw e) (nw 0) = _; rw [mkey, pair_or h (by decide), Nat.mul_zero, Nat.add_zero]

theorem gm0_wp (hC : Dm p.C) {γ : Nat} {f : Expr → Nat → Expr} (hW : Wkg R γ f) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} (he : g.D e = some E) :
    ∃ v1, ld64 p.C s.mem (mslot (mkey (nw e) 0)) = some v1 ∧ ∀ (x : List W) (K : List W → PM σ SR) (Q : SR → St σ → Prop), (∀ w s', Ans p R φ N g (f E 0) w s' → Q (.retv w) s') →
      wp (K (nw γ :: mslot (mkey (nw e) 0) :: x)) Q X s → wp (gm0P p.C (nw e) (nw γ) v1 x) (seqQ K Q X) X s := by
  obtain ⟨v1, h1, h2⟩ := gm_wp (X := X) hC hW hA he (k := 0) (by decide)
  refine ⟨v1, h1, fun x K Q hQ hK => ?_⟩
  have := h2 x (fun l => K (l.head! :: l.tail.tail)) Q hQ hK
  unfold gmP at this; unfold gm0P
  rw [show mkey (nw e) (nw 0) = nw e from key0 (hA.inv.rows.lt32 he)] at this
  have e0 : mslot (mkey (nw e) 0) = mslot (nw e) := by rw [key0 (hA.inv.rows.lt32 he)]
  rw [e0] at hK ⊢
  by_cases c : v1 = nw e
  · rw [ite_eq_left c] at this ⊢
    simp only [wp, PM.ev] at this ⊢
    cases hv : ld64 p.C s.mem (mslot (nw e) + 8) with
    | none => rw [hv] at this; exact this
    | some v2 =>
      rw [hv] at this
      by_cases c2 : v2 >>> (32 : Nat) = nw γ
      · simp only [ite_eq_left c2] at this ⊢; exact this
      · simp only [ite_eq_right c2] at this ⊢; exact wp_pure (Q := seqQ K Q X) hK
  · rw [ite_eq_right c]; exact wp_pure hK

theorem mput0_wp (hY : Hyp p X) (hR : Clo R) {γ : Nat} {f : Expr → Nat → Expr} (hW : Wkg R γ f) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e r : Nat} {E : Expr} (he : g.D e = some E) (hr : g.D r = some (f E 0)) (t : W) :
    wp (mput0P p.C [nw r, nw γ, mslot (mkey (nw e) 0), t, nw e]) (retQ (Ans p R φ N g (f E 0))) X s := by
  have := mput_wp (X := X) hY hR hW hA he (k := 0) (by decide) hr []
  unfold mputP at this; unfold mput0P
  simp only [List.getD_cons_zero, List.getD_cons_succ] at this ⊢
  rw [show mkey (nw e) (nw 0) = mkey (nw e) 0 from rfl] at this
  conv => arg 1; arg 1; ext m; arg 4; rw [← key0 (hA.inv.rows.lt32 he)]
  exact this

end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.gm0_wp
#print axioms ConPanqueque.Lift.Sh.mput0_wp
