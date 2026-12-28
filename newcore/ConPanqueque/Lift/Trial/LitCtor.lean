import ConPanqueque.Lift.Trial.LitOpEng

/-!
# Trial: a number as a constructor

**`litCtorAt_of`**: `lit_to_ctor` is `litToCtor2`.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat)
open ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open ConLeche
open NM.L2 (Atoms LitOps LitCfg VRec VOK K internV rowD mkNatM mkNatK rawNat2 natRes2 bools2 rowLit litToCtor2 litSuccM mkApp2)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : NM.L2.State}

/-- `intern` of a small number. -/
theorem intern_nat_eng (hV : EnvN (lvlSvc hctx hD hX slot S)) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n : Nat} (hn : n < 2 ^ 32) :
    wp (Nm.l_intern C 2 (nw n) 0 0) (fun y s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (MkP fs n y) s') X s := by
  obtain ⟨N0, off0, L0, nb, P, F, B, e, c1, c2, c3⟩ := h.rep.2.2
  have q : litOps.mkNat fs.atoms n = .ok ((2, n), fs.atoms) :=
    putLit_old' (fun k x k' x' z1 z2 z3 => c3.inj c1 c2 z1 z2 z3) ((c3.nat n).mpr hn) (c3.natV n hn)
  refine (intern_lit_eng hV h (k := 2) (by decide) hn ((c3.nat n).mpr hn)).imp ?_ fun _ _ _ q => q
  intro y s' hr
  refine hr.imp ?_
  rintro v fs' I' ⟨r1, r2, -, r4⟩
  refine ⟨?_, r2, r4⟩
  show (match litOps.mkNat fs.atoms n with | .ok ((k, x), a') => internV (.lit k x) { fs with atoms := a' } | .error e => .error e) = _
  rw [q]; exact r1

/-- The tail: `Nat.succ` applied to the number below. -/
theorem succ_tail_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {m : Nat} (hm : VOK fs m) :
    wp (PM.ev (fun s => ld64 C s.mem 68719477264) fun y => (Nm.l_mk_const C y 0).call
      (fun w => PM.popS List.tail ((Nm.l_mk_app1 C w (I.V m)).call (fun w => PM.pure (SR.retv w)) PM.throw)) PM.throw)
      (retQ fun z s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun v fs' I' => (∃ hd fs1, internV (.const fs.cfg.natSucc 0) fs = .ok (hd, fs1) ∧
        mkApp2 hd [m] fs1 = .ok (v, fs')) ∧ VOK fs' v ∧ z = I'.V v) s') X s := by
  obtain ⟨⟨t1, t2⟩, -⟩ := (hG h.tab).succ
  refine wp_ev (a := nw fs.cfg.natSucc) (by exact t1) (wp_call ((mk_const_eng (s := s.dec) (ls := 0) hV h.dec t2 h.wf.atoms.nls (by decide)).imp ?_ fun _ _ _ x => wp_throw x))
  rintro y s1 ⟨hd, fs1, I1, ty1, ⟨r1, r2, -, rfl⟩, hst⟩
  rw [← hst.ext.V m hm.2]
  have hm1 : VOK fs1 m := ⟨hm.1, Nat.lt_of_lt_of_le hm.2 hst.grow.vals⟩
  refine wp_popS (wp_call ((mk_app1_eng (s := s1.dec) hV hst.pre.dec r2 hm1).imp ?_ fun _ _ _ x => wp_throw x))
  intro z s2 hr
  refine wp_pure (ERes.after hst (hr.imp ?_))
  rintro v fs' I' ⟨q1, q2, q3⟩
  exact ⟨⟨hd, fs1, r1, q1⟩, q2, q3⟩

set_option maxHeartbeats 1000000 in
/-- **`lit_to_ctor`**. -/
theorem litCtorAt_of (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hS : Big.DomS C) : LitCtorAt (lvlSvc hctx hD hX slot S) T litOps nn := by
  intro ty b s I fs v h hv
  obtain ⟨N0, off0, L0, nb, P, F, B, e, c1, c2, c3⟩ := h.rep.2.2
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  obtain ⟨g1, g2⟩ := h.vtag hv.1 hr
  have hw := h.wf.rows v r hr
  have hN := c1.rep.n1
  obtain ⟨wl, l1, l2⟩ := (hG h.tab).natLit
  have hf : DropOk s.ffi relName := by obtain ⟨cells, hp, -⟩ := h.far; exact hp.evm.hint
  have keep : Runs (fun _ => litToCtor2 litOps v) fs v fs → ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => Runs (fun _ => litToCtor2 litOps v) fs r fs' ∧ VOK fs' r ∧ I.V v = I'.V r) s := fun q => ⟨v, fs, I, ty, ⟨q, hv, rfl⟩, .refl h⟩
  have off : fs.cfg.natLit = false → Runs (fun _ => litToCtor2 litOps v) fs v fs := fun q => by
    unfold litToCtor2
    refine (Runs.read _ _).bind ?_
    dsimp only
    rw [q]; exact .pure _ _
  dsimp only [Nm.l_lit_to_ctor, Nm.s_lit_to_ctor]
  by_cases hk : ∃ k x, r = .lit k x ∧ (k = 2 ∨ k = 3)
  case neg =>
    have h2 : tagW r ≠ 2 := fun q => hk (let ⟨x, e⟩ := tagW_num (k := 2) g2 (.inl rfl) q; ⟨2, x, e, .inl rfl⟩)
    have h3 : tagW r ≠ 3 := fun q => hk (let ⟨x, e⟩ := tagW_num (k := 3) g2 (.inr rfl) q; ⟨3, x, e, .inr rfl⟩)
    refine wp_ev (a := tagW r) (by exact g1) (wp_retS (wp_seqS (wp_ite (fun _ => wp_ite (fun _ => wp_pure (keep ?_)) fun q => absurd h3 q) fun q => absurd h2 q)))
    unfold litToCtor2
    refine (Runs.read _ _).bind ?_
    dsimp only
    split
    · unfold rowLit
      rw [NM.L2.rowD_of hr]
      cases r with
      | lit k x =>
        rcases c3.oth k x hw with rfl | rfl | rfl | rfl
        · exact absurd rfl h2
        · exact absurd rfl h3
        · obtain ⟨a1, a2⟩ := (c3.str x).mp hw
          obtain ⟨t, t1, -⟩ := c3.strV x a1.1 a1.2 a2
          dsimp only; rw [t1]; exact .pure _ _
        · obtain ⟨a1, a2⟩ := (c3.byt x).mp hw
          obtain ⟨t, t1, -⟩ := c3.bytV x a1.1 a1.2 a2
          dsimp only; rw [t1]; exact .pure _ _
      | _ => exact .pure _ _
    · exact .pure _ _
  case pos =>
    obtain ⟨k, x, rfl, hk⟩ := hk
    have hx : x < 2 ^ 32 := g2.2.2
    obtain ⟨g3, -⟩ := h.vrow hv.1 hr rfl
    have tg : tagW (.lit k x) = nw k := rfl
    rw [tg] at g1
    refine wp_ev (a := nw k) (by exact g1) (wp_retS (wp_seqI (fun vs s' => vs = [nw k, I.V v] ∧ s' = s)
      (by rcases hk with rfl | rfl
          · exact wp_ite (fun q => absurd rfl q) fun _ => wp_pure ⟨rfl, rfl⟩
          · exact wp_ite (fun _ => wp_ite (fun q => absurd rfl q) fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
    rintro _ s' ⟨rfl, hs'⟩
    subst hs'
    refine wp_ev (a := wl) (by exact l1) (wp_ite (fun q => wp_pure (keep (off (l2.mp q)))) fun q => ?_)
    have hon : fs.cfg.natLit = true := by
      cases z : fs.cfg.natLit with
      | true => rfl
      | false => exact absurd (l2.mpr z) q
    -- the model's two results
    have run0 : ∀ {r fs'}, fs.atoms.lit k x = .natVal 0 → internV (.const fs.cfg.natZero 0) fs = .ok (r, fs') → Runs (fun _ => litToCtor2 litOps v) fs r fs' := fun e1 e2 => by
      unfold litToCtor2
      refine (Runs.read _ _).bind ?_
      dsimp only [rowLit]
      rw [hon, NM.L2.rowD_of hr]
      dsimp only
      rw [e1]
      exact runs_lift (m := fun _ => internV (.const fs.cfg.natZero 0)) (K0 := 0) fun _ _ => e2
    have run1 : ∀ {n m hd r fs1 fs2 fs'}, fs.atoms.lit k x = .natVal (n + 1) → mkNatM litOps n fs = .ok (m, fs1) → internV (.const fs.cfg.natSucc 0) fs1 = .ok (hd, fs2) →
        mkApp2 hd [m] fs2 = .ok (r, fs') → Runs (fun _ => litToCtor2 litOps v) fs r fs' := fun {n m hd r fs1 fs2 fs'} e1 e2 e3 e4 => by
      unfold litToCtor2
      refine (Runs.read _ _).bind ?_
      dsimp only [rowLit]
      rw [hon, NM.L2.rowD_of hr]
      dsimp only
      rw [e1]
      refine runs_lift (m := fun _ => litSuccM litOps fs.cfg.natSucc n) (K0 := 0) fun _ _ => ?_
      unfold litSuccM; rw [e2]; dsimp only; rw [e3]; exact e4
    refine wp_popS (wp_seqI (fun vs s1 => ∃ n m fs1 I1 ty1, vs = [I1.V m, nw k, I.V v] ∧ fs.atoms.lit k x = .natVal (n + 1) ∧ mkNatM litOps n fs = .ok (m, fs1) ∧ VOK fs1 m ∧
      EStep (lvlSvc hctx hD hX slot S) T nn ty b s'.mem s'.ffi I fs ty1 s1 I1 fs1) ?_ ?_)
    case refine_2 =>
      rintro _ s1 ⟨n, m, fs1, I1, ty1, rfl, e1, e2, e3, hst⟩
      refine (succ_tail_wp hV hG hst.pre e3).imp ?_ fun _ _ _ q => q
      have hcf : fs1.cfg = fs.cfg := hst.le.cfg
      rintro (_ | _ | _ | z) s2 hr
      · exact hr
      · exact hr
      · exact hr
      · refine ERes.after hst (hr.imp ?_)
        rintro r fs' I' ⟨⟨hd, fs2, q1, q2⟩, q3, q4⟩
        exact ⟨run1 e1 e2 (by rw [← hcf]; exact q1) q2, q3, q4⟩
    rcases hk with rfl | rfl
    · refine wp_ite (fun _ => wp_ev (a := nw x) (by exact g3) (wp_ite (fun q => ?_) fun q => ?_)) fun q => absurd rfl q
      · have x0 : x = 0 := nw_inj (by omega) (by decide) q
        subst x0
        obtain ⟨⟨t1, t2⟩, -⟩ := (hG h.tab).zero
        refine wp_ev (a := nw fs.cfg.natZero) (by exact t1) (wp_popS (wp_call ((mk_const_eng (s := s'.dec) (ls := 0) hV h.dec t2 h.wf.atoms.nls (by decide)).imp ?_ fun _ _ _ x => wp_throw x)))
        intro y s1 hr
        refine wp_pure (hr.imp ?_)
        rintro r fs' I' ⟨r1, r2, -, r4⟩
        exact ⟨run0 (c3.natV 0 hx) r1, r2, r4⟩
      · have x0 : x ≠ 0 := fun e => q (by rw [e]; rfl)
        have ex : nw x - 1 = nw (x - 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, nw_toNat hx, nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
        rw [ex]
        refine wp_popS (wp_call ((intern_nat_eng (s := s'.dec) hV h.dec (n := x - 1) (by omega)).imp ?_ fun _ _ _ x => wp_throw x))
        rintro y s1 ⟨m, fs1, I1, ty1, ⟨r1, r2, rfl⟩, hst⟩
        exact wp_pure ⟨x - 1, m, fs1, I1, ty1, rfl, by rw [c3.natV x hx, Nat.sub_add_cancel (by omega)], r1, r2, hst⟩
    · obtain ⟨x0, x1⟩ := (c3.big x).mp hw
      refine wp_ite (fun q => absurd (show (3 : W) = 2 from q) (by decide)) fun _ => wp_ev (a := nw x) (by exact g3) ?_
      obtain ⟨N, off, L, keep, d1, d2, d3⟩ := EPre.numL hV h
      have hv1 := c1.val_ge x0 x1
      have hl : fs.atoms.lit 3 x = .natVal (val (L0 x)) := c3.bigV x x0 x1
      have a1 := d2 _ _ ⟨3, x, .inr ⟨rfl, rfl, by omega⟩, hw, hl⟩
      refine wp_call ?_
      dsimp only [Nm.l_bg_pred, Nm.s_bg_pred]
      refine wp_retS (wp_call ((bg_sub_wp (s := s'.dec.dec) hD.reg hB hS hX d1 hf a1 (y := 1) (b := 1) (.inl ⟨by decide, rfl⟩)).imp ?_ fun _ _ _ x => wp_throw (wp_throw x)))
      intro w s1 hp
      refine wp_pure (wp_popS (wp_call ((d3 _ w s1.dec hp).imp ?_ fun _ _ _ x => wp_throw x)))
      rintro y s2 ⟨m, fs1, I1, ty1, ⟨r1, r2, rfl⟩, hst⟩
      exact wp_pure ⟨val (L0 x) - 1, m, fs1, I1, ty1, rfl, by rw [hl, Nat.sub_add_cancel (by omega)], r1, r2, hst⟩
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.litCtorAt_of
