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

theorem Inv.rdFl (hC : Dm p.C) (h : Inv p m g) {n : Nat} {e : Expr} (hn : g.D n = some e) : ∃ fl, fl < 256 ∧ ld8 p.C m (nw n + 13) = some (nw fl) ∧ (n < N1 → (fl % 2 = 0 ↔ e.hasLevelParam = false)) ∧ (N1 ≤ n → fl = 0) := by
  obtain ⟨a, b, c, t, fl, rg, w, r, hg, h1, h2⟩ := h.rows.row n e hn
  exact ⟨fl, w.fl, w.rdF hC (h.rows.Rng hn), h1, h2⟩

/-- The kind of a loose variable or a literal. -/
theorem Inv.rdAtm (hC : Dm p.C) (h : Inv p m g) {n : Nat} {e : Expr} (hn : g.D n = some e) (ha : (∃ i, e = .bvar i) ∨ ∃ l, e = .lit l) : ∃ t, ld8 p.C m (nw n + 12) = some (nw t) ∧ (t = 1 ∨ 8 ≤ t ∧ t < 12) := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n e hn
  refine ⟨t, w.rdT hC (h.rows.Rng hn), ?_⟩
  rcases ha with ⟨i, rfl⟩ | ⟨l, rfl⟩ <;> cases r <;> omega

/-- The kind of a term tells a constant and a sort. -/
theorem Inv.rdTg (hC : Dm p.C) (h : Inv p m g) {n : Nat} {e : Expr} (hn : g.D n = some e) : ∃ t, t < 256 ∧ ld8 p.C m (nw n + 12) = some (nw t) ∧ (t = 3 ↔ ∃ c us, e = .const c us) ∧ (t = 2 ↔ ∃ u, e = .sort u) ∧ (t = 14 ↔ isVar e = true) ∧ (t = 4 ↔ isApp e = true) := by
  obtain ⟨a, b, c, t, fl, rg, w, r, -⟩ := h.rows.row n e hn
  refine ⟨t, w.t, w.rdT hC (h.rows.Rng hn), ?_⟩
  cases r <;> simp [isVar, isApp]

theorem nw_bit0 {fl : Nat} (h : fl < 256) : nw fl &&& 1 = 0 ↔ fl % 2 = 0 := by
  rw [show (1 : W) = nw (2 ^ 1 - 1) from rfl, nw_and (by omega)]; exact nw_iff (b := 0) (by omega) (by decide)

theorem lf_hom (I : NM.Inst) : Hom fun e _ => lf I e := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem lf_none {I : NM.Inst} {e : Expr} (h : e.hasLevelParam = false) : lf I e = e := Expr.instantiateLevelParams_eq_self h

/-- **A term with its levels instantiated is remembered.** -/
theorem Inv.dput (hP : Fr p.P) (hC : Dm p.C) (h : Inv p m g) {i l j r : Nat} {E : Expr} (hi : i < 1024) (hl : g.D l = some E) (l1 : l < N1) (hj : j < g.A.nin ∧ j < 2 ^ 32) (hr : g.D r = some (instE g.A j E)) (r3 : r < N3) {m' : W → W}
    (e1 : m' (nw (240803381248 + 16 * i)) = nw (l + 2 ^ 32 * j)) (e2 : m' (nw (240803381248 + 16 * i + 8)) = nw r)
    (o : ∀ k, k < 2 ^ 64 → k ≠ 240803381248 + 16 * i → k ≠ 240803381248 + 16 * i + 8 → m' (nw k) = m (nw k)) : Inv p m' g ∧ Stq m m' g g := by
  have cn : ∀ j, col j = 246960621568 + j := fun _ => rfl
  have hc : ∀ j, col N0 ≤ j → j < col NE → m' (nw j) = m (nw j) := fun j h1 h2 => by rw [cn] at h1 h2; exact o j (by omega) (by omega) (by omega)
  have hL : ∀ j, j = 68720001136 ∨ (246960619520 ≤ j ∧ j < 247497490432) → m' (nw j) = m (nw j) := fun j hj => o j (by omega) (by omega) (by omega)
  refine ⟨⟨hP _ _ _ h.old fun k hk hn' => o k hk (fun c => hn' (by unfold OwnK; omega)) fun c => hn' (by unfold OwnK; omega), h.perm, h.rows.frame (Atoms.Ext.refl _) fun k h1 h2 => o k (by omega) (by omega) (by omega),
      by rw [o _ (by decide) (by omega) (by omega)]; exact h.nk, by rw [o _ (by decide) (by omega) (by omega)]; exact h.nn, h.cells.congr h.rows h.log hL hc,
      h.hk.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.hn.congr (Nat.le_refl _) (by decide) (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.walks.congr (o _ (by decide) (by omega) (by omega)) fun j h1 h2 => o j (by omega) (by omega) (by omega),
      h.facts.congr hC fun k hk => by unfold TbW at hk; exact o k (by omega) (by omega) (by omega),
      h.opn.congr h.rows (o _ (by decide) (by omega) (by omega)) (fun j h1 h2 => o j (by omega) (by omega) (by omega)) hc,
      h.log.congr hL, h.gch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega), h.lch.congr fun k h1 h2 => o k (by omega) (by omega) (by omega), h.rwm.congr h.rows hc, ⟨fun i' hi' l' j' h1 h2 h3 h4 => ?_⟩⟩,
    Stq.of_eq h fun j h1 h2 => ?_⟩
  · by_cases c : i' = i
    · subst c
      rw [e1] at h4
      obtain ⟨rfl, rfl⟩ := pair_inj (h.rows.lt32 hl) hj.2 h1 h2 h4
      exact ⟨hj.1, E, r, l1, hl, e2, r3, hr⟩
    · rw [o _ (by omega) (by omega) (by omega)] at h4
      rw [o _ (by omega) (by omega) (by omega)]; exact h.sld.at_ i' hi' l' j' h1 h2 h3 h4
  · rw [cn, cn] at h2; unfold Par at h2; exact o j h1 (by omega) (by omega)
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
  PM.ev (fun s => ld32 C s.mem (e + 4)) fun v => if w = v then PM.pure (SR.retv e) else PM.ev (fun s => ld32 C s.mem (e)) fun v => PM.popS List.tail ((Nm.l_sc_mk C 3 v w 0).call (fun w => PM.pure (SR.retv w)) PM.throw)
noncomputable def lsP (C : Ctx) (w : W) : PM σ SR := PM.popS List.tail ((Nm.l_sc_mk C 2 w 0 0).call (fun w => PM.pure (SR.retv w)) PM.throw)

/-- The new term; `x` is: the walk, the slot, the kind, the term. -/
noncomputable def lgB (C : Ctx) (rc : W → PM σ W) (x : List W) : PM σ SR :=
  if x.getD 2 0 = 12 then PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 4)) fun y => (rc y).call (fun w =>
    PM.ev (fun s => ld32 C s.mem (x.getD 3 0)) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 8)) fun v2 => PM.popS List.tail ((Nm.l_sc_mk C 12 v w v2).call (fun w1 => PM.pure (SR.norm (w :: w1 :: x))) PM.throw)) PM.throw
  else if ((if x.getD 2 0 < 4 then 1 else 0) ||| if 7 < x.getD 2 0 then 1 else 0 : W) = 0 then
    PM.ev (fun s => ld32 C s.mem (x.getD 3 0)) fun y => (rc y).call (fun w => PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 4)) fun v => PM.popS List.tail ((rc v).call (fun w1 =>
      if x.getD 2 0 = 4 then PM.popS List.tail ((Nm.l_sc_mka C w w1).call (fun w2 => PM.pure (SR.norm (w1 :: w :: w2 :: x))) PM.throw)
      else if x.getD 2 0 = 7 then PM.ev (fun s => ld32 C s.mem (x.getD 3 0 + 8)) fun v => PM.popS List.tail ((rc v).call (fun w2 =>
          PM.popS List.tail ((Nm.l_sc_mk C 7 w w1 w2).call (fun w3 => PM.pure (SR.norm (w2 :: w1 :: w :: w3 :: x))) PM.throw)) PM.throw)
      else PM.popS List.tail ((Nm.l_sc_mkb C (x.getD 2 0) w w1).call (fun w2 => PM.pure (SR.norm (w1 :: w :: w2 :: x))) PM.throw)) PM.throw)) PM.throw
  else PM.throw (nm [69, 114, 114]) 22

noncomputable def lgP (C : Ctx) (a0 : W) : PM σ W :=
  PM.ev (fun s => ld8 C s.mem (a0 + 13)) fun v => if v &&& 1 = 0 then PM.pure a0 else
    PM.ev (fun s => ld8 C s.mem (a0 + 12)) fun v =>
      ((if v = 3 then PM.ev (fun s => ld32 C s.mem (a0 + 4)) fun y => PM.ev (fun s => ld64 C s.mem 68720001032) fun y1 => (Nm.l_sc_ls C y y1).call (fun w => lcP C a0 w) PM.throw
        else PM.pure (SR.norm [v, a0])).seqS fun x =>
        (if x.getD 0 0 = 2 then PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun y => PM.ev (fun s => ld64 C s.mem 68720001032) fun y1 => (Nm.l_linst C y y1).call (fun w => lsP C w) PM.throw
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

theorem lc_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e ls i : Nat} {c : Name} (he : g.D e = some (.const c (g.A.lvls ls))) (hl : ls < g.A.nls) (hi : i < g.A.nin)
    {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g (lf (g.A.inst i) (.const c (g.A.lvls ls))) w s' → Q (.retv w) s') : wp ((Nm.l_sc_ls p.C (nw ls) (nw i)).call (fun w => lcP p.C (nw e) w) PM.throw) Q X s := by
  refine wp_callN hA.clk (fun _ => sc_ls_wp hctx hY hS hR hφ hA.dec hl hi) ?_
  rintro _ s1 - ⟨g1, r, rfl, h1, u1, r1, r2⟩
  have hC := hY.dm
  obtain ⟨-, a, b, e1, e2, a27, b1, b32, hc, hb⟩ := h1.inv.rdConst hC (u1.D _ _ he)
  have c2 := (hS.ok _ _ h1.inv).2.2.1
  unfold lcP
  have ev : lf (g.A.inst i) (.const c (g.A.lvls ls)) = .const c (g1.A.lvls r) := by rw [r2]; rfl
  refine wp_ev e2 (wp_ite (fun c => wp_pure (hQ _ _ ⟨g1, e, rfl, ?_, h1, u1⟩)) fun _ => wp_ev e1 (wp_popS (wp_mk hR.clo h1 (e := .const c (g1.A.lvls r)) ?_ fun w s' h => wp_pure (hQ _ _ (by rw [ev]; exact h.up u1)))))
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

/-! ## The walk -/

theorem rg47 {t : Nat} (h : t < 256) : ((if nw t < 4 then 1 else 0) ||| if 7 < nw t then 1 else 0 : W) = 0 ↔ 4 ≤ t ∧ t ≤ 7 := by
  have h1 : nw t < 4 ↔ t < 4 := nw_lt (b := 4) (by omega) (by decide)
  have h2 : 7 < nw t ↔ 7 < t := nw_lt (a := 7) (by decide) (by omega)
  by_cases c1 : t < 4
  · rw [ite_eq_left (h1.2 c1), ite_eq_right (mt h2.1 (by omega))]; exact ⟨fun c => absurd c (by decide), fun c => by omega⟩
  · rw [ite_eq_right (mt h1.1 c1)]
    by_cases c2 : 7 < t
    · rw [ite_eq_left (h2.2 c2)]; exact ⟨fun c => absurd c (by decide), fun c => by omega⟩
    · rw [ite_eq_right (mt h2.1 c2)]; exact ⟨fun _ => by omega, fun _ => by decide⟩

theorem lgB_wp (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {I : NM.Inst} {rc : W → PM σ W}
    (hrc : ∀ (s : St σ) (g : Gs) (n : Nat) (E : Expr), At p R φ N s g → s.dec.clock < N → g.D n = some E → n < N1 → wp (rc (nw n)) (Ans p R φ N g (lf I E)) X s.dec)
    {s : St σ} {g : Gs} (hA : At p R φ N s g) {e : Nat} {E : Expr} {t : W} (he : g.D e = some E) (e1 : e < N1) (ht : ld8 p.C s.mem (nw e + 12) = some t) (a z : W) :
    wp (lgB p.C rc [a, z, t, nw e]) (Pt p R φ N g (lf I E) [a, z, t, nw e]) X s := by
  have hC := hY.dm
  have ne : ∀ {a b : Nat}, a < 2 ^ 8 → b < 2 ^ 8 → a ≠ b → nw a ≠ nw b := fun h1 h2 h => nw_ne (by omega) (by omega) h
  have no : ∀ {k : Nat}, ld8 p.C s.mem (nw e + 12) = some (nw k) → (k < 4 ∨ 7 < k ∧ k < 12) → wp (lgB p.C rc [a, z, t, nw e]) (Pt p R φ N g (lf I E) [a, z, t, nw e]) X s := fun {k} h h' => by
    obtain rfl := Option.some.inj (ht.symm.trans h)
    unfold lgB
    exact wp_neg (ne (a := k) (b := 12) (by omega) (by decide) (by omega)) (wp_neg (mt (rg47 (by omega)).1 (by omega)) (wp_throw (hY.ex _ _ g hA.inv (hφ.same hA.ffi))))
  have call : ∀ {s1 : St σ} {g1 : Gs} {n : Nat} {F : Expr} {k : W → PM σ SR} {Q : SR → St σ → Prop}, At p R φ N s1 g1 → g1.D n = some F → n < N1 → (∀ s2 g2 x, At p R φ N s2 g2 → Up g1 g2 → g2.D x = some (lf I F) → wp (k (nw x)) Q X s2) → wp ((rc (nw n)).call k PM.throw) Q X s1 :=
    fun {s1 g1 n F k Q} h1 h2 h3 h4 => wp_callN (Q' := Ans p R φ N g1 (lf I F)) h1.clk (fun hc => hrc s1 g1 n F h1 hc h2 h3) fun w s2 _ ⟨g2, x, e, x1, x2, x3⟩ => by rw [e]; exact h4 s2 g2 x x2 x3 x1
  cases E with
  | fvar i T => have := (hA.inv.rows.fv _ _ he).2 rfl; omega
  | bvar i => obtain ⟨t', h1, h2⟩ := hA.inv.rdAtm hC he (.inl ⟨_, rfl⟩); exact no h1 (by omega)
  | lit l => obtain ⟨t', h1, h2⟩ := hA.inv.rdAtm hC he (.inr ⟨_, rfl⟩); exact no h1 (by omega)
  | sort u => exact no (hA.inv.rdSort hC he).1 (by omega)
  | const c us => exact no (hA.inv.rdConst hC he).1 (by omega)
  | proj sn i E =>
    obtain ⟨q1, i32, a1, b1, r1, r2, r3, -, -, d3, l3⟩ := hA.inv.rdProj hC he
    obtain rfl := Option.some.inj (ht.symm.trans q1)
    unfold lgB
    refine wp_pos rfl (wp_ev r2 (call hA d3 (by omega) fun s1 g1 x x2 x3 x1 => ?_))
    obtain ⟨-, -, a', b', r1', -, r3', d1', d2', -⟩ := x2.inv.rdProj hC (x3.D _ _ he)
    refine wp_ev r1' (wp_ev r3' (wp_popS (mk_push hR x2 (e := .proj sn i (lf I E)) ?_ fun w s' h => ⟨w, rfl, h.up x3⟩)))
    rw [d2']; exact mkProj_wp hY hS x2.dec.inv (hφ.same x2.dec.ffi) d1' i32 x1
  | app F Y =>
    obtain ⟨q1, a1, b1, c1, r1, r2, r3, d1, d2, -, l1, l2⟩ := hA.inv.rdApp hC he
    obtain rfl := Option.some.inj (ht.symm.trans q1)
    unfold lgB
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_pos ((rg47 (by decide)).2 (by decide)) (wp_ev r1 (call hA d1 (by omega) fun s1 g1 x x2 x3 x1 => ?_)))
    obtain ⟨-, a', b', c', -, r2', -, -, d2', -, -, l2'⟩ := x2.inv.rdApp hC (x3.D _ _ he)
    refine wp_ev r2' (wp_popS (call x2 d2' (by omega) fun s2 g2 y y2 y3 y1 => ?_))
    exact wp_pos rfl (wp_popS (mk_push hR y2 (e := .app (lf I F) (lf I Y)) (sc_mka_wp hY hS y2.dec.inv (hφ.same y2.dec.ffi) (y3.D _ _ x1) y1) fun w s' h => ⟨w, rfl, h.up (x3.trans y3)⟩))
  | lam T B =>
    obtain ⟨q1, a1, b1, r1, r2, d1, d2, l1, l2⟩ := hA.inv.rdLam hC he
    obtain rfl := Option.some.inj (ht.symm.trans q1)
    unfold lgB
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_pos ((rg47 (by decide)).2 (by decide)) (wp_ev r1 (call hA d1 (by omega) fun s1 g1 x x2 x3 x1 => ?_)))
    obtain ⟨-, a', b', -, r2', -, d2', -, l2'⟩ := x2.inv.rdLam hC (x3.D _ _ he)
    refine wp_ev r2' (wp_popS (call x2 d2' (by omega) fun s2 g2 y y2 y3 y1 => ?_))
    exact wp_neg (ne (by decide) (by decide) (by decide)) (wp_neg (ne (by decide) (by decide) (by decide)) (wp_popS (mk_push hR y2 (e := .lam (lf I T) (lf I B)) (mkLam_wp hY hS y2.dec.inv (hφ.same y2.dec.ffi) (y3.D _ _ x1) y1) fun w s' h => ⟨w, rfl, h.up (x3.trans y3)⟩)))
  | forallE T B =>
    obtain ⟨q1, a1, b1, r1, r2, d1, d2, l1, l2⟩ := hA.inv.rdPi hC he
    obtain rfl := Option.some.inj (ht.symm.trans q1)
    unfold lgB
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_pos ((rg47 (by decide)).2 (by decide)) (wp_ev r1 (call hA d1 (by omega) fun s1 g1 x x2 x3 x1 => ?_)))
    obtain ⟨-, a', b', -, r2', -, d2', -, l2'⟩ := x2.inv.rdPi hC (x3.D _ _ he)
    refine wp_ev r2' (wp_popS (call x2 d2' (by omega) fun s2 g2 y y2 y3 y1 => ?_))
    exact wp_neg (ne (by decide) (by decide) (by decide)) (wp_neg (ne (by decide) (by decide) (by decide)) (wp_popS (mk_push hR y2 (e := .forallE (lf I T) (lf I B)) (mkPi_wp hY hS y2.dec.inv (hφ.same y2.dec.ffi) (y3.D _ _ x1) y1) fun w s' h => ⟨w, rfl, h.up (x3.trans y3)⟩)))
  | letE T V B =>
    obtain ⟨q1, a1, b1, c1, r1, r2, r3, d1, d2, d3, l1, l2, l3⟩ := hA.inv.rdLet hC he
    obtain rfl := Option.some.inj (ht.symm.trans q1)
    unfold lgB
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_pos ((rg47 (by decide)).2 (by decide)) (wp_ev r1 (call hA d1 (by omega) fun s1 g1 x x2 x3 x1 => ?_)))
    obtain ⟨-, a', b', c', -, r2', -, -, d2', -, -, l2', -⟩ := x2.inv.rdLet hC (x3.D _ _ he)
    refine wp_ev r2' (wp_popS (call x2 d2' (by omega) fun s2 g2 y y2 y3 y1 => ?_))
    obtain ⟨-, a'', b'', c'', -, -, r3', -, -, d3', -, -, l3'⟩ := y2.inv.rdLet hC (y3.D _ _ (x3.D _ _ he))
    refine wp_neg (ne (by decide) (by decide) (by decide)) (wp_pos rfl (wp_ev r3' (wp_popS (call y2 d3' (by omega) fun s3 g3 z z2 z3 z1 => ?_))))
    exact wp_popS (mk_push hR z2 (e := .letE (lf I T) (lf I V) (lf I B)) (mkLet_wp hY hS z2.dec.inv (hφ.same z2.dec.ffi) (z3.D _ _ (y3.D _ _ x1)) (z3.D _ _ y1) z1) fun w s' h => ⟨w, rfl, h.up ((x3.trans y3).trans z3)⟩)

/-- **`sc_lg`**: a permanent term at the levels of the walk. -/
theorem sc_lg_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {i : Nat} {I : NM.Inst} (hI : Lvz R i I) {γ : Nat} (hW : Wkg R γ fun E _ => lf I E) :
    ∀ (N : Nat) (s : St σ) (g : Gs) (e : Nat) (E : Expr), At p R φ N s g → g.D e = some E → e < N1 → wp (Nm.l_sc_lg p.C (nw e)) (Ans p R φ N g (lf I E)) X s := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s g e E hA he e1
    have hC := hY.dm
    have e32 := hA.inv.rows.lt32 he
    obtain ⟨j1, j2, j3⟩ := hI _ _ hA.r
    have ld : ∀ {s1 : St σ}, s1.mem = s.mem → ld64 p.C s1.mem 68720001032 = some (nw i) := fun h => by rw [h, ← j1]; exact ld64_nw hC (k := 68720001032) (by decide) (by decide) (by decide)
    rw [sc_lg_eq hctx]
    unfold lgP
    obtain ⟨fl, f1, f2, f3, -⟩ := hA.inv.rdFl hC he
    refine wp_ev f2 (wp_ite (fun c => wp_pure ⟨g, e, rfl, ?_, hA, Up.refl _⟩) fun _ => ?_)
    · rw [lf_none ((f3 e1).1 ((nw_bit0 f1).1 c))]; exact he
    obtain ⟨t, t256, ht, t3, t2, -⟩ := hA.inv.rdTg hC he
    have n3 : nw t = 3 ↔ t = 3 := nw_iff (b := 3) (by omega) (by decide)
    have n2 : nw t = 2 ↔ t = 2 := nw_iff (b := 2) (by omega) (by decide)
    refine wp_ev ht (wp_retS (wp_seqS (wp_ite (fun c3 => ?_) fun c3 => wp_pure ?_)))
    · obtain ⟨c, us, rfl⟩ := t3.1 (n3.1 c3)
      obtain ⟨-, a, ls, -, r2, -, l1, -, -, rfl⟩ := hA.inv.rdConst hC he
      exact wp_ev r2 (wp_ev (ld rfl) (lc_wp hctx hY hS hR hφ hA he l1 j2 fun w s' h => by rw [j3] at h; exact h))
    show wp (PM.seqS _ _) _ X _
    refine wp_seqS (wp_ite (fun c2 => ?_) fun c2 => wp_pure ?_)
    · obtain ⟨u, rfl⟩ := t2.1 (n2.1 c2)
      obtain ⟨-, l, r1, l1, -, rfl⟩ := hA.inv.rdSort hC he
      exact wp_ev r1 (wp_ev (ld rfl) (ls_wp hY hS hR.clo hφ hA l1 j2 fun w s' h => by rw [j3] at h; exact h))
    obtain ⟨v1, h1, h2⟩ := gm0_wp (X := X) hC hW hA he
    refine wp_ev (hW.ld hC hA).1 (wp_ev h1 (wp_popS (wp_seqS (h2 _ _ _ (fun _ _ h => h) (wp_popS (wp_seqS ?_))))))
    refine (lgB_wp (I := I) hY hS hR.clo hφ (fun s1 g1 n F h1 hc h3 h4 => (ih s1.dec.clock hc s1.dec g1 n F ⟨h1.inv, h1.r, h1.ffi, Nat.le_refl _⟩ h3 h4).imp (fun w s' h => h.le (Nat.le_of_lt hc)) fun _ _ _ x => x) hA he e1 ht _ _).imp ?_ fun _ _ _ x => x
    rintro (l | l | l | w) s' h
    · obtain ⟨_, rfl, g', r, rfl, h3, h4, h5⟩ := h
      exact (mput0_wp hY hR.clo hW h4 (h5.D _ _ he) h3 _).imp (fun r s' hr => by cases r <;> first | exact hr.elim | exact Ans.up hr h5) fun _ _ _ x => x
    all_goals exact h.elim

/-! ## `sc_instlv` -/

theorem Fd_sc_instlv {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 105, 110, 115, 116, 108, 118]) [a0, a1] = Nm.l_sc_instlv C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_instlv h]; rfl

/-- **`sc_instlv`**: a permanent term at the levels of the instance `i`. -/
theorem sc_instlv_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : ClT SLv R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e i : Nat} {E : Expr} (he : g.D e = some E) (e1 : e < N1) (hi : i < g.A.nin) :
    wp (Nm.l_sc_instlv p.C (nw e) (nw i)) (Ans p R φ N g (lf (g.A.inst i) E)) X s := by
  have hC := hY.dm
  have e32 := hA.inv.rows.lt32 he
  obtain ⟨ok, -, -, c3⟩ := hS.ok _ _ hA.inv
  have ek : nw i <<< (32 : Nat) ||| nw e = nw (e + 2 ^ 32 * i) := by rw [BitVec.or_comm]; exact pair_or e32 (by omega)
  show wp (if nw i = 0 then PM.pure (nw e) else _) _ _ _
  simp only [Fd_sc_lg hctx]
  refine wp_ite (fun c => wp_pure ⟨g, e, rfl, ?_, hA, Up.refl _⟩) fun _ => ?_
  · obtain rfl := (nw_iff (b := 0) (by omega) (by decide)).1 c
    rw [ok.inst0]; show g.D e = some (E.instantiateLevelParams [] []); rw [Expr.instantiateLevelParams_nil]; exact he
  obtain ⟨fl, f1, f2, f3, -⟩ := hA.inv.rdFl hC he
  refine wp_ev f2 (wp_ite (fun c => wp_pure ⟨g, e, rfl, ?_, hA, Up.refl _⟩) fun _ => ?_)
  · rw [lf_none ((f3 e1).1 ((nw_bit0 f1).1 c))]; exact he
  rw [ek]
  refine wp_retS (scl_get_wp hY hR.clu.clo hA (by omega) he fun w s1 h1 hw => wp_ite (fun c => ?_) fun c => wp_pure ?_)
  · refine wp_upd (st64_nw hC (k := 68720001032) _ (by decide) (by decide) (by decide)) (wp_popS ?_)
    have ev : ∀ k, k < 2 ^ 64 → upd1 s1.mem (nw 68720001032) (nw i) (nw k) = if k = 68720001032 then nw i else s1.mem (nw k) := fun k hk => upd_nw _ _ (by decide) hk
    refine walk_gu hY (.inl rfl) hR hφ h1 (fun k hk hn => by rw [ev k hk, ite_eq_right fun c => hn (by unfold Par SLv; omega)]) (fun E _ => lf (g.A.inst i) E) (e := lf (g.A.inst i) E) (fun w s' h => h) ?_
    intro s2 g2 R2 c2 hA2 hW hV hU
    refine wp_seqS (wp_callN hA2.clk (fun _ => sc_lg_wp hctx hY hS c2 hφ (i := i) (I := g.A.inst i) (fun m g' h => ⟨?_, ?_, ?_⟩) hW N s2.dec g2 e E hA2.dec (hU.D _ _ he) e1) ?_)
    · rw [(hV m g' h).2.1 _ (by unfold Par; omega) (by decide), ev _ (by decide)]; rfl
    · exact Nat.lt_of_lt_of_le hi (hV m g' h).1.A.nin
    · exact (hV m g' h).1.A.inst i hi
    rintro _ s3 - ⟨g3, r, rfl, r1, r2, r3⟩
    refine wp_pure ?_
    have i3 : g3.A.inst i = g.A.inst i := (hV _ _ r2.r).1.A.inst i hi
    have he3 := r3.D _ _ (hU.D _ _ he)
    show wp (PM.seqS _ _) _ X _
    refine wp_seqS (scl_put_wp hY c2.clo hφ r2 ⟨by omega, Nat.lt_of_lt_of_le hi (hV _ _ r2.r).1.A.nin⟩ he3 e1 (by rw [i3]; exact r1) (r2.inv.lf3 he3 e1 r1) fun _ s4 h4 => wp_pure ?_)
    exact wp_pure ⟨_, rfl, g3, r, rfl, r1, h4, r3⟩
  · rcases hw with h | ⟨r, rfl, -, -, hr⟩
    · exact absurd h c
    · exact ⟨g, r, rfl, hr, h1, Up.refl _⟩

/-! ## `sc_lv1` -/

theorem Fd_sc_lv1 {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Fd (σ := σ) C Nm.prog (nm [115, 99, 95, 108, 118, 49]) [a0, a1] = Nm.l_sc_lv1 C a0 a1 := by
  unfold Fd; rw [Nm.F_sc_lv1 h]; rfl

/-- The slot of a term at an instance. -/
abbrev dslot (key : W) : W := 240803381248 + (key * 11400714819323198485) >>> (64 - 10 : W).toNat <<< (4 : Nat)

theorem dslot_ix (key : W) : ∃ i, i < 1024 ∧ dslot key = nw (240803381248 + 16 * i) := by
  generalize hh : key * 11400714819323198485 = h
  have hj : h.toNat / 2 ^ 54 < 1024 := by have := h.isLt; omega
  refine ⟨h.toNat / 2 ^ 54, hj, ?_⟩
  show (240803381248 : W) + (key * 11400714819323198485) >>> (54 : Nat) <<< (4 : Nat) = _
  have e : h >>> (54 : Nat) = nw (h.toNat / 2 ^ 54) := by rw [← nw_self h, nw_shr h.isLt, nw64 h.isLt]
  rw [hh, e, nw_shl (by omega), show (240803381248 : W) = nw 240803381248 from rfl, nw_add]

noncomputable def lcK (C : Ctx) (e w : W) (l : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (e + 4)) fun v => if w ≠ v then PM.ev (fun s => ld32 C s.mem (e)) fun v => PM.popS List.tail ((Nm.l_sc_mk C 3 v w 0).call (fun w1 => PM.pure (SR.norm (w :: w1 :: l))) PM.throw) else PM.pure (SR.norm (e :: l))
noncomputable def lsK (C : Ctx) (w : W) (l : List W) : PM σ SR := PM.popS List.tail ((Nm.l_sc_mk C 2 w 0 0).call (fun w1 => PM.pure (SR.norm (w :: w1 :: l))) PM.throw)

/-- The term is made (the last words of the text are `l`). -/
noncomputable def lv1B (C : Ctx) (a0 a1 v : W) (l : List W) : PM σ SR :=
  if v = 3 then PM.ev (fun s => ld32 C s.mem (a0 + 4)) fun y => (Nm.l_sc_ls C y a1).call (fun w => lcK C a0 w l) PM.throw
  else if v = 2 then PM.ev (fun s => ld32 C s.mem (a0)) fun y => (Nm.l_linst C y a1).call (fun w => lsK C w l) PM.throw
  else PM.ev (fun s => ld64 C s.mem 68720001032) fun v1 => PM.ev (fun s => ld64 C s.mem 68720001024) fun v2 => PM.popS (fun vs => vs.tail.tail) (((Nm.l_sc_instlv C a0 a1).call (fun w => PM.pure (SR.norm (v2 :: v1 :: w :: l))) PM.throw).seqS fun x =>
    PM.upd (fun m => st64 C m 68720001032 (x.getD 1 0)) (PM.upd (fun m => st64 C m 68720001024 (x.getD 0 0)) (PM.pure (SR.norm x))))

noncomputable def lv1P (C : Ctx) (a0 a1 : W) : PM σ W :=
  PM.ev (fun s => ld64 C s.mem (dslot (mkey a0 a1))) fun v => if v = mkey a0 a1 then PM.ev (fun s => ld64 C s.mem (dslot (mkey a0 a1) + 8)) fun v => PM.pure v else
    PM.ev (fun s => ld8 C s.mem (a0 + 12)) fun v => ((lv1B C a0 a1 v [v, dslot (mkey a0 a1), mkey a0 a1, a0, a1]).seqS fun x =>
      PM.upd (fun m => st64 C m (x.getD 2 0) (x.getD 3 0)) (PM.upd (fun m => st64 C m (x.getD 2 0 + 8) (x.getD 0 0)) (PM.pure (SR.retv (x.getD 0 0))))).retS

theorem sc_lv1_eq {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a0 a1 : W) : Nm.l_sc_lv1 (σ := σ) C a0 a1 = lv1P C a0 a1 := by
  have e1 : Nm.l_sc_instlv (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 105, 110, 115, 116, 108, 118]) [x0, x1] := by funext x0 x1; exact (Fd_sc_instlv h _ _).symm
  have e2 : Nm.l_sc_ls (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [115, 99, 95, 108, 115]) [x0, x1] := by funext x0 x1; exact (Fd_sc_ls h _ _).symm
  have e3 : Nm.l_linst (σ := σ) C = fun x0 x1 => Fd C Nm.prog (nm [108, 105, 110, 115, 116]) [x0, x1] := by funext x0 x1; exact (Fd_li h _ _).symm
  unfold lv1P lv1B lcK lsK
  conv => rhs; rw [e1, e2, e3]
  rfl

theorem lcK_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e ls i : Nat} {c : Name} (he : g.D e = some (.const c (g.A.lvls ls))) (hl : ls < g.A.nls) (hi : i < g.A.nin) (l : List W)
    {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g (lf (g.A.inst i) (.const c (g.A.lvls ls))) w s' → Q (.norm (w :: l)) s') : wp ((Nm.l_sc_ls p.C (nw ls) (nw i)).call (fun w => lcK p.C (nw e) w l) PM.throw) Q X s := by
  refine wp_callN hA.clk (fun _ => sc_ls_wp hctx hY hS hR hφ hA.dec hl hi) ?_
  rintro _ s1 - ⟨g1, r, rfl, h1, u1, r1, r2⟩
  have hC := hY.dm
  obtain ⟨-, a, b, e1, e2, a27, b1, b32, hc, hb⟩ := h1.inv.rdConst hC (u1.D _ _ he)
  have c2 := (hS.ok _ _ h1.inv).2.2.1
  unfold lcK
  have ev : lf (g.A.inst i) (.const c (g.A.lvls ls)) = .const c (g1.A.lvls r) := by rw [r2]; rfl
  refine wp_ev e2 (wp_ite (fun _ => wp_ev e1 (wp_popS (wp_mk hR.clo h1 (e := .const c (g1.A.lvls r)) ?_ fun w s' h => wp_pure (hQ _ _ (by rw [ev]; exact h.up u1))))) fun c => wp_pure (hQ _ _ ⟨g1, e, rfl, ?_, h1, u1⟩))
  · rw [hc]; exact mkConst_wp hY hS h1.dec.inv (hφ.same h1.dec.ffi) a27 r1 (by omega)
  · obtain rfl := (nw_iff (by omega) (by omega)).1 (Classical.not_not.1 c)
    rw [ev, ← hb]; exact u1.D _ _ he

theorem lsK_wp (hY : Hyp p X) (hS : Svc σ p) (hR : Clo R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {u i : Nat} (hl : u < g.A.nl) (hi : i < g.A.nin) (l : List W)
    {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g (lf (g.A.inst i) (.sort (g.A.lvl u))) w s' → Q (.norm (w :: l)) s') : wp ((Nm.l_linst p.C (nw u) (nw i)).call (fun w => lsK p.C w l) PM.throw) Q X s := by
  refine wp_nx hR hA (hS.li X s.dec g u i hY hA.dec.inv (hφ.same hA.dec.ffi) hl hi) ?_
  rintro _ s1 g1 h1 u1 ⟨r, rfl, r1, r2⟩
  have c2 := (hS.ok _ _ h1.inv).2.1
  have ev : lf (g.A.inst i) (.sort (g.A.lvl u)) = .sort (g1.A.lvl r) := by rw [r2]; rfl
  exact wp_popS (wp_mk hR h1 (mkSort_wp hY hS h1.dec.inv (hφ.same h1.dec.ffi) r1 (by omega)) fun w s' h => wp_pure (hQ _ _ (by rw [ev]; exact h.up u1)))

theorem lv1B_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e i : Nat} {E : Expr} {t : W} (he : g.D e = some E) (e1 : e < N1) (hi : i < g.A.nin)
    (ht' : ld8 p.C s.mem (nw e + 12) = some t) (l : List W) {Q : SR → St σ → Prop} (hQ : ∀ w s', Ans p R φ N g (lf (g.A.inst i) E) w s' → Q (.norm (w :: l)) s') : wp (lv1B p.C (nw e) (nw i) t l) Q X s := by
  have hC := hY.dm
  unfold lv1B
  obtain ⟨t, t256, ht, t3, t2, -⟩ := hA.inv.rdTg hC he
  obtain rfl := Option.some.inj (ht'.symm.trans ht)
  have n3 : nw t = 3 ↔ t = 3 := nw_iff (b := 3) (by omega) (by decide)
  have n2 : nw t = 2 ↔ t = 2 := nw_iff (b := 2) (by omega) (by decide)
  refine wp_ite (fun c3 => ?_) fun c3 => wp_ite (fun c2 => ?_) fun c2 => ?_
  · obtain ⟨c, us, rfl⟩ := t3.1 (n3.1 c3)
    obtain ⟨-, a, ls, -, r2, -, l1, -, -, rfl⟩ := hA.inv.rdConst hC he
    exact wp_ev r2 (lcK_wp hctx hY hS hR hφ hA he l1 hi l hQ)
  · obtain ⟨u, rfl⟩ := t2.1 (n2.1 c2)
    obtain ⟨-, u, r1, l1, -, rfl⟩ := hA.inv.rdSort hC he
    exact wp_ev r1 (lsK_wp hY hS hR.clo hφ hA l1 hi l hQ)
  refine wp_ev (ld64_nw hC (k := 68720001032) (by decide) (by decide) (by decide)) (wp_ev (ld64_nw hC (k := 68720001024) (by decide) (by decide) (by decide)) (wp_popS (wp_seqS ?_)))
  refine wp_callN (Q' := Ans p (fun m g' => Stp s.mem m g g' ∧ ∀ k, Par k → ¬ SLv k → m (nw k) = s.mem (nw k)) φ N g (lf (g.A.inst i) E)) hA.clk (fun _ => sc_instlv_wp (s := s.dec) hctx hY hS ⟨fun m m' g1 g2 h1 h2 h3 => ⟨h1.1.trans h2, fun k hk hn => (h3 k hk hn).trans (h1.2 k hk hn)⟩, fun m g' h => (hR.tp _ _ hA.r).of h.1.top⟩ hφ
    ⟨hA.inv, ⟨Stp.refl _ _, fun _ _ _ => rfl⟩, hA.ffi, hA.dec.clk⟩ he e1 hi) ?_
  rintro _ s1 hc ⟨g1, r, rfl, r1, r2, r3⟩
  refine wp_pure ?_
  refine wp_upd (st64_nw hC (k := 68720001032) (s.mem (nw 68720001032)) (by decide) (by decide) (by decide)) (wp_upd (st64_nw hC (k := 68720001024) (s.mem (nw 68720001024)) (by decide) (by decide) (by decide)) (wp_pure ?_))
  refine hQ _ _ ?_
  generalize hm : upd1 (upd1 s1.mem (nw 68720001032) (s.mem (nw 68720001032))) (nw 68720001024) (s.mem (nw 68720001024)) = mm
  have ev : ∀ k, k < 2 ^ 64 → mm (nw k) = if k = 68720001024 then s.mem (nw 68720001024) else if k = 68720001032 then s.mem (nw 68720001032) else s1.mem (nw k) := fun k hk => by rw [← hm, upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk]
  obtain ⟨i1, i2⟩ := r2.inv.par (m' := mm) hY.fr hC fun k hk hn => by rw [ev k hk, ite_eq_right fun c => hn (by unfold Par; omega), ite_eq_right fun c => hn (by unfold Par; omega)]
  refine ⟨g1, r, rfl, r1, ⟨i1, hR _ _ _ _ hA.r ⟨r2.r.1.trans i2.toStp, fun k hk => ?_⟩, r2.ffi, r2.clk⟩, r3⟩
  show mm (nw k) = s.mem (nw k)
  rw [ev k (by unfold Par at hk; omega)]
  by_cases c1 : k = 68720001024
  · subst c1; rfl
  · rw [ite_eq_right c1]
    by_cases c2 : k = 68720001032
    · subst c2; rfl
    · rw [ite_eq_right c2]; exact r2.r.2 k hk (by unfold SLv; omega)

/-- **`sc_lv1`**: the same inside of another walk, whose parameters are put back; the last results are remembered. -/
theorem sc_lv1_wp (hctx : CtxOK p.C Nm.prog Nm.exns) (hY : Hyp p X) (hS : Svc σ p) (hR : Clu R) (hφ : DropOk φ relName) {s : St σ} {g : Gs} (hA : At p R φ N s g) {e i : Nat} {E : Expr} (he : g.D e = some E) (e1 : e < N1) (hi : i < g.A.nin) :
    wp (Nm.l_sc_lv1 p.C (nw e) (nw i)) (Ans p R φ N g (lf (g.A.inst i) E)) X s := by
  have hC := hY.dm
  have e32 := hA.inv.rows.lt32 he
  have e0 := (hA.inv.lt_sn he).1
  have c3 := (hS.ok _ _ hA.inv).2.2.2
  rw [sc_lv1_eq hctx]
  unfold lv1P
  obtain ⟨x, hx, ex⟩ := dslot_ix (mkey (nw e) (nw i))
  have ek : mkey (nw e) (nw i) = nw (e + 2 ^ 32 * i) := pair_or e32 (by omega)
  have e8 : dslot (mkey (nw e) (nw i)) + 8 = nw (240803381248 + 16 * x + 8) := by rw [ex, show (8 : W) = nw 8 from rfl, nw_add]
  refine wp_ev (by rw [ex]; exact ld64_nw hC (by omega) (by omega) (by omega)) (wp_ite (fun c1 => ?_) fun _ => ?_)
  · obtain ⟨-, E', r, -, h1, h2, -, h3⟩ := hA.inv.sld.at_ x hx e i e32 (by omega) (by omega) (by rw [c1]; exact ek)
    rw [he] at h1; cases h1
    exact wp_ev (a := nw r) (by rw [e8, ← h2]; exact ld64_nw hC (by omega) (by omega) (by omega)) (wp_pure ⟨g, r, rfl, h3, hA, Up.refl _⟩)
  obtain ⟨t, t256, ht, -⟩ := hA.inv.rdTg hC he
  refine wp_ev ht (wp_retS (wp_seqS (lv1B_wp hctx hY hS hR hφ hA he e1 hi ht _ ?_)))
  rintro _ s1 ⟨g1, r, rfl, r1, h1, u1⟩
  show wp (PM.upd (fun m => st64 p.C m (dslot (mkey (nw e) (nw i))) (mkey (nw e) (nw i))) (PM.upd (fun m => st64 p.C m (dslot (mkey (nw e) (nw i)) + 8) (nw r)) (PM.pure (SR.retv (nw r))))) _ X s1
  rw [e8, ex, ek]
  refine wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_upd (st64_nw hC _ (by omega) (by omega) (by omega)) (wp_pure ?_))
  have he1 := u1.D _ _ he
  have hi1 : g1.A.inst i = g.A.inst i := u1.A.inst i hi
  have ev : ∀ k, k < 2 ^ 64 → upd1 (upd1 s1.mem (nw (240803381248 + 16 * x)) (nw (e + 2 ^ 32 * i))) (nw (240803381248 + 16 * x + 8)) (nw r) (nw k) =
      if k = 240803381248 + 16 * x + 8 then nw r else if k = 240803381248 + 16 * x then nw (e + 2 ^ 32 * i) else s1.mem (nw k) := fun k hk => by rw [upd_nw _ _ (by omega) hk, upd_nw _ _ (by omega) hk]
  obtain ⟨i1, i2⟩ := h1.inv.dput (m' := upd1 (upd1 s1.mem (nw (240803381248 + 16 * x)) (nw (e + 2 ^ 32 * i))) (nw (240803381248 + 16 * x + 8)) (nw r)) hY.fr hC hx he1 e1 ⟨Nat.lt_of_lt_of_le hi u1.A.nin, by omega⟩ (by unfold instE; rw [hi1]; exact r1) (h1.inv.lf3 he1 e1 r1)
    (by rw [ev _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]) (by rw [ev _ (by omega), ite_eq_left rfl]) fun k h1 h2 h3 => by rw [ev k h1, ite_eq_right h3, ite_eq_right h2]
  exact ⟨g1, r, rfl, r1, ⟨i1, hR _ _ _ _ h1.r i2.stw.stu, h1.ffi, h1.clk⟩, u1⟩
end

end ConPanqueque.Lift.Sh

#print axioms ConPanqueque.Lift.Sh.gm0_wp
#print axioms ConPanqueque.Lift.Sh.mput0_wp
#print axioms ConPanqueque.Lift.Sh.lgB_wp
#print axioms ConPanqueque.Lift.Sh.sc_lg_wp
#print axioms ConPanqueque.Lift.Sh.sc_instlv_wp
#print axioms ConPanqueque.Lift.Sh.sc_lv1_wp
