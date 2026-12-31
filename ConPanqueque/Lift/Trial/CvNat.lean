import ConPanqueque.Lift.Trial.CvUnitR
import ConPanqueque.Lift.Trial.LitCtor
import ConPanqueque.Lift.Trial.LitRed

/-!
# Trial: the `Nat` rule

**`nat_zero_like_wp`**: a numeral zero or the constant `Nat.zero`.  **`nat_pred_of_wp`**: the predecessor of a numeral, or the argument of `Nat.succ`.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat optW)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps LitCfg VRec VOK K rowD mkNatM natLit2 isZeroC succArg litShape litHead isNatSucc2 headArgs2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- The two tests for `Nat.succ` at one argument agree. -/
theorem succArg_of (hMj : MjRd (lvlSvc hctx hD hX slot S) T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    (isNatSucc2 fs v = true → ∃ hd x, fs.vals[v]? = some (.app hd [x]) ∧ succArg fs v = some x) ∧ (isNatSucc2 fs v = false → succArg fs v = none) := by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  unfold isNatSucc2 succArg litShape headArgs2
  rw [NM.L2.rowD_of hr]
  cases r with
  | app hd as =>
    obtain ⟨-, -, rh, hrh, -⟩ := h.wf.rows _ _ hr
    dsimp only
    rw [NM.L2.rowD_of hrh]
    cases rh with
    | const c ls =>
      have hnil := hMj.nil _ _ _ _ _ ls h (h.wf.rows _ _ hrh)
      dsimp only [litHead]
      by_cases h0 : ls = 0
      · rw [ite_eq_left h0, hnil.mpr h0]
        rcases as with _ | ⟨x, _ | ⟨y, as⟩⟩
        · exact ⟨fun q => absurd q (by simp), fun _ => rfl⟩
        · dsimp only [Option.map]
          by_cases e : fs.atoms.name c = natSuccName
          · rw [ite_eq_left e, decide_eq_true e]; exact ⟨fun _ => ⟨hd, x, hr, rfl⟩, fun q => absurd q (by simp [VRec.kind])⟩
          · rw [ite_eq_right e, decide_eq_false e]; exact ⟨fun q => absurd q (by simp), fun _ => rfl⟩
        · exact ⟨fun q => absurd q (by simp), fun _ => rfl⟩
      · have : (fs.atoms.lvls ls).isEmpty = false := by
          cases z : fs.atoms.lvls ls with
          | nil => exact absurd (hnil.mp z) h0
          | cons _ _ => rfl
        rw [ite_eq_right h0, this]
        exact ⟨fun q => absurd q (by simp), fun _ => rfl⟩
    | _ => exact ⟨fun q => absurd q (by simp), fun _ => rfl⟩
  | _ => exact ⟨fun q => absurd q (by simp [VRec.kind]), fun _ => rfl⟩

theorem natLit2_no {v : Nat} {r : VRec} (hr : fs.vals[v]? = some r) (h : ∀ k x, r ≠ .lit k x) : natLit2 fs v = none := by
  unfold natLit2; rw [NM.L2.rowD_of hr]
  cases r <;> first | rfl | exact absurd rfl (h _ _)

theorem isZeroC_no {v : Nat} {r : VRec} (hr : fs.vals[v]? = some r) (h : ∀ c ls, r ≠ .const c ls) : isZeroC fs v = false := by
  unfold isZeroC; rw [NM.L2.rowD_of hr]
  cases r <;> first | rfl | exact absurd rfl (h _ _)

/-- The numbers among the literals. -/
theorem natLit2_num (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v k x : Nat} (hr : fs.vals[v]? = some (.lit k x)) :
    (k = 2 → natLit2 fs v = some x) ∧ (k = 3 → ∃ n, natLit2 fs v = some (n + 1)) ∧ (k ≠ 2 → k ≠ 3 → natLit2 fs v = none) := by
  obtain ⟨N0, off0, L0, nb, P, F, B, e, c1, c2, c3⟩ := h.rep.2.2
  have hw := h.wf.rows v _ hr
  have hx : x < 2 ^ 32 ∨ k ≠ 2 := by
    by_cases q : k = 2
    · subst q; exact .inl ((c3.nat x).mp hw)
    · exact .inr q
  unfold natLit2; rw [NM.L2.rowD_of hr]; dsimp only
  refine ⟨?_, ?_, fun h2 h3 => ?_⟩
  · rintro rfl
    rw [c3.natV x (hx.resolve_right fun q => q rfl)]
  · rintro rfl
    obtain ⟨x0, x1⟩ := (c3.big x).mp hw
    have hv1 := c1.val_ge x0 x1
    rw [c3.bigV x x0 x1]
    exact ⟨val (L0 x) - 1, by rw [Nat.sub_add_cancel (by omega)]⟩
  · rcases c3.oth k x hw with rfl | rfl | rfl | rfl
    · exact absurd rfl h2
    · exact absurd rfl h3
    · obtain ⟨a1, a2⟩ := (c3.str x).mp hw
      obtain ⟨t, t1, -⟩ := c3.strV x a1.1 a1.2 a2
      rw [t1]
    · obtain ⟨a1, a2⟩ := (c3.byt x).mp hw
      obtain ⟨t, t1, -⟩ := c3.bytV x a1.1 a1.2 a2
      rw [t1]

/-- A numeral zero, or `Nat.zero`. -/
def zeroLike (fs : NM.L2.State) (v : Nat) : Bool := decide (natLit2 fs v = some 0) || isZeroC fs v

/-- **`nat_zero_like`**. -/
theorem nat_zero_like_wp (hG : CfgIn C T) (hMj : MjRd (lvlSvc hctx hD hX slot S) T nn) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_nat_zero_like C (I.V v)) (fun x s' => s' = s ∧ x = bw (zeroLike fs v)) X s := by
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨g1, g2⟩ := h.vtag hv.1 hr
  have g7 := tagW_ne10 g2
  dsimp only [Nm.l_nat_zero_like, Nm.s_nat_zero_like]
  refine wp_ev (a := tagW r) (by exact g1) (wp_ite (fun q => ?_) fun q2 => wp_retS (wp_seqI (fun _ s' => s' = s ∧ zeroLike fs v = false) ?_ fun _ _ ⟨e1, e2⟩ => wp_pure ⟨e1, by rw [e2]; rfl⟩))
  · obtain ⟨x, rfl⟩ := tagW_num (k := 2) g2 (.inl rfl) q
    have hx : x < 2 ^ 32 := g2.2.2
    refine wp_ev (a := nw x) (by exact (h.vrow hv.1 hr rfl).1) (wp_pure ⟨rfl, ?_⟩)
    unfold zeroLike
    rw [(natLit2_num h hr).1 rfl, isZeroC_no hr (fun _ _ e => nomatch e), Bool.or_false]
    by_cases x0 : x = 0
    · subst x0; rfl
    · rw [ite_eq_right fun e : nw x = 0 => x0 (nw_inj (b := 0) (by omega) (by decide) e), decide_eq_false (fun e => x0 (Option.some.inj e))]; rfl
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, ?_⟩
    · obtain ⟨c, ls, rfl⟩ := tagW_6 g2 q
      obtain ⟨g3, g4, -⟩ := h.vrow hv.1 hr rfl
      obtain ⟨⟨t1, t2⟩, t3⟩ := (hG h.tab).zero
      have hc : c < 2 ^ 27 := g2.1
      have hl : ls < 2 ^ 32 := g2.2
      have hz : zeroLike fs v = decide (fs.atoms.name c = natZeroName ∧ ls = 0) := by
        unfold zeroLike isZeroC; rw [natLit2_no hr (fun _ _ e => nomatch e), NM.L2.rowD_of hr]; rfl
      refine wp_ev (a := nw c) (by exact g3) (wp_ev (a := nw fs.cfg.natZero) (by exact t1) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, ?_⟩))
      · obtain rfl := nw_inj (by omega) (by omega) q
        refine wp_ev (a := nw ls) (by exact g4) (wp_pure ⟨rfl, ?_⟩)
        rw [hz]
        by_cases x0 : ls = 0
        · rw [decide_eq_true ⟨t3, x0⟩, x0]; rfl
        · rw [ite_eq_right fun e : nw ls = 0 => x0 (nw_inj (b := 0) (by omega) (by decide) e), decide_eq_false (fun e => x0 e.2)]; rfl
      · rw [hz]; exact decide_eq_false fun e => q (by rw [hMj.name _ _ _ _ _ h _ _ (e.1.trans t3.symm)])
    · unfold zeroLike
      rw [isZeroC_no hr (fun _ _ e => q (by rw [e]; rfl)), Bool.or_false]
      refine decide_eq_false ?_
      cases r with
      | lit k x =>
        obtain ⟨-, n2, n3⟩ := natLit2_num h hr
        by_cases k3 : k = 3
        · obtain ⟨n, e⟩ := n2 k3; rw [e]; exact fun e => nomatch e
        · rw [n3 (fun e => q2 (by rw [e]; rfl)) k3]; exact fun e => nomatch e
      | _ => rw [natLit2_no hr (fun _ _ e => nomatch e)]; exact fun e => nomatch e

/-- What `nat_pred_of` finds. -/
def PredP (fs : NM.L2.State) (v : Nat) (o : Option Nat) (fs' : NM.L2.State) : Prop :=
  (∃ n p, natLit2 fs v = some (n + 1) ∧ o = some p ∧ mkNatM litOps n fs = .ok (p, fs')) ∨ ((∀ n, natLit2 fs v ≠ some (n + 1)) ∧ fs' = fs ∧ o = succArg fs v)

set_option maxHeartbeats 1000000 in
/-- **`nat_pred_of`**. -/
theorem nat_pred_of_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hS : Big.DomS C) (hMj : MjRd (lvlSvc hctx hD hX slot S) T nn)
    (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_nat_pred_of C (I.V v)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun (o : Option Nat) fs' I' => PredP fs v o fs' ∧ (∀ p, o = some p → VOK fs' p) ∧ x = optW I'.V o) s') X s := by
  obtain ⟨N0, off0, L0, nb, P, F, B, e, c1, c2, c3⟩ := h.rep.2.2
  obtain ⟨r, hr⟩ := NM.L2.get_of_lt hv.2
  obtain ⟨g1, g2⟩ := h.vtag hv.1 hr
  have hw := h.wf.rows v r hr
  have hf : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  dsimp only [Nm.l_nat_pred_of, Nm.s_nat_pred_of]
  refine wp_ev (a := tagW r) (by exact g1) (wp_ite (fun q => ?_) fun q2 => wp_retS (wp_seqI (fun vs s' => s' = s ∧ vs = [tagW r, I.V v] ∧ tagW r ≠ 3) ?_ ?_))
  · obtain ⟨x, rfl⟩ := tagW_num (k := 2) g2 (.inl rfl) q
    have hx : x < 2 ^ 32 := g2.2.2
    have g3 := (h.vrow hv.1 hr rfl).1
    have hl := (natLit2_num h hr).1 rfl
    refine wp_ev (a := nw x) (by exact g3) (wp_ite (fun q => wp_pure ⟨none, fs, I, ty, ⟨.inr ⟨fun n e => ?_, rfl, ?_⟩, fun _ e => (nomatch e), rfl⟩, .refl h⟩) fun q => wp_ev (a := nw x) (by exact g3) ?_)
    · rw [hl, nw_inj (b := 0) (by omega) (by decide) q] at e; exact nomatch e
    · unfold succArg litShape; rw [NM.L2.rowD_of hr]
    have x0 : x ≠ 0 := fun e => q (by rw [e]; rfl)
    have ex : nw x - 1 = nw (x - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, nw_toNat hx, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
    rw [ex]
    refine wp_retS (wp_call ((intern_nat_eng (s := s.dec) hV h.dec (n := x - 1) (by omega)).imp ?_ fun _ _ _ x => wp_throw x))
    rintro y s1 ⟨m, fs1, I1, ty1, ⟨r1, r2, rfl⟩, hst⟩
    exact wp_pure ⟨some m, fs1, I1, ty1, ⟨.inl ⟨x - 1, m, by rw [hl, Nat.sub_add_cancel (by omega)], rfl, r1⟩, fun _ e => by obtain rfl := Option.some.inj e; exact r2, rfl⟩, hst⟩
  · refine wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, rfl, q⟩
    obtain ⟨x, rfl⟩ := tagW_num (k := 3) g2 (.inr rfl) q
    have g3 := (h.vrow hv.1 hr rfl).1
    obtain ⟨x0, x1⟩ := (c3.big x).mp hw
    have hN := c1.rep.n1
    refine wp_ev (a := nw x) (by exact g3) ?_
    obtain ⟨N, off, L, keep, d1, d2, d3⟩ := EPre.numL hV h
    have hv1 := c1.val_ge x0 x1
    have hl : fs.atoms.lit 3 x = .natVal (val (L0 x)) := c3.bigV x x0 x1
    have hl2 : natLit2 fs v = some (val (L0 x)) := by unfold natLit2; rw [NM.L2.rowD_of hr]; dsimp only; rw [hl]
    have a1 := d2 _ _ ⟨3, x, .inr ⟨rfl, rfl, by omega⟩, hw, hl⟩
    refine wp_call ?_
    dsimp only [Nm.l_bg_pred, Nm.s_bg_pred]
    refine wp_retS (wp_call ((bg_sub_wp (s := s.dec.dec) hD.reg hB hS hX d1 hf a1 (y := 1) (b := 1) (.inl ⟨by decide, rfl⟩)).imp ?_ fun _ _ _ x => wp_throw (wp_throw x)))
    intro w s1 hp
    refine wp_pure (wp_popS (wp_call ((d3 _ w s1.dec hp).imp ?_ fun _ _ _ x => wp_throw x)))
    rintro y s2 ⟨m, fs1, I1, ty1, ⟨r1, r2, rfl⟩, hst⟩
    exact wp_pure ⟨some m, fs1, I1, ty1, ⟨.inl ⟨val (L0 x) - 1, m, by rw [hl2, Nat.sub_add_cancel (by omega)], rfl, r1⟩, fun _ e => by obtain rfl := Option.some.inj e; exact r2, rfl⟩, hst⟩
  rintro _ s ⟨rfl, rfl, q3⟩
  have hno : ∀ n, natLit2 fs v ≠ some (n + 1) := fun n => by
    cases r with
    | lit k x => rw [(natLit2_num h hr).2.2 (fun e => q2 (by rw [e]; rfl)) (fun e => q3 (by rw [e]; rfl))]; exact fun e => nomatch e
    | _ => rw [natLit2_no hr (fun _ _ e => nomatch e)]; exact fun e => nomatch e
  obtain ⟨u1, u2⟩ := succArg_of hMj h hv
  refine wp_call ((is_nat_succ_wp (s := s.dec) hMj hG.succRd h.dec hv).imp ?_ fun _ _ _ x => wp_throw x)
  rintro x _ ⟨rfl, hx⟩
  have st : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s.dec I fs := (EStep.refl h).at rfl rfl
  refine wp_ite (fun q => wp_pure ⟨none, fs, I, ty, ⟨.inr ⟨hno, rfl, (u2 (hx.mp q)).symm⟩, fun _ e => (nomatch e), rfl⟩, st⟩) fun q => ?_
  obtain ⟨hd, x', hr', hs⟩ := u1 (by cases z : isNatSucc2 fs v with
    | true => rfl
    | false => exact absurd (hx.mpr z) q)
  have hx' : VOK fs x' := by
    obtain ⟨⟨-, a1⟩, -⟩ := h.wf.rows _ _ hr'
    have z := a1 x' (List.mem_singleton.mpr rfl); have := hv.2; exact ⟨z.1, by omega⟩
  exact wp_ev (a := I.V x') (by exact h.vlast hv.1 hr' (x := x') rfl) (wp_pure ⟨some x', fs, I, ty, ⟨.inr ⟨hno, rfl, hs.symm⟩, fun _ e => by obtain rfl := Option.some.inj e; exact hx', rfl⟩, st⟩)
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.nat_zero_like_wp
#print axioms ConPanqueque.Lift.Lit.nat_pred_of_wp
