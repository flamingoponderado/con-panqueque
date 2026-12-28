import ConPanqueque.Lift.Trial.BkMb

/-!
# Trial: `ind_stream_nested_ok`

**`Kx.nestedOk`**: the answer 1 of `ind_stream_nested_ok` is `streamNestedOk` for the firing data of an outside class.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd
open ConLeche ConLeche.Model
open NM.L2 (State Atoms kindOf)
open NM.Blk

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop}

theorem Fd_xo_lift (hctx : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [120, 111, 95, 108, 105, 102, 116]) [a, b, c] = Nm.l_xo_lift C a b c := by unfold Fd; rw [Nm.F_xo_lift hctx]; rfl

/-- The arguments of a major premise, cut into the class's pins and the index variables. -/
theorem args_split {al P : List Expr} {ni : Nat} (h : al.length = P.length + ni) (h1 : ∀ i (h : i < P.length) (h' : i < al.length), al[i] = P[i]) (h2 : ∀ i, i < ni → ∀ (h' : P.length + i < al.length), al[P.length + i] = .bvar (ni - 1 - i)) :
    al = P ++ (List.range ni).map fun i => Expr.bvar (ni - 1 - i) := by
  refine List.ext_getElem (by rw [h, List.length_append, List.length_map, List.length_range]) fun i hi hi' => ?_
  by_cases c : i < P.length
  · rw [List.getElem_append_left c]; exact h1 i c hi
  · rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_range]
    have := h2 (i - P.length) (by omega) (by omega)
    simpa only [show P.length + (i - P.length) = i by omega] using this

section
universe w
variable {V : Type w} [ConLeche.SetTheory V] {G : Gx σ C X} {g0 : State} {s s' : St σ}
variable {pl : Nat} {B : BlE} {Ms : List TargetMajor} {js : List Nat} {ty : Nat → Expr} {nP : Nat} {el : Level}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **`ind_stream_nested_ok`.** -/
theorem Kx.nestedOk (x : Kx V G g0 s) (hT : x.Tab pl B) (hS : x.GnS Ms js ty nP el) {r c : Nat} (hr : r < B.rcs.length) (hc : c < Ms.length) (hrp : B.rcs[r].rp ≤ 2 ^ 30) :
    wp (Nm.l_ind_stream_nested_ok C (nw r) (nw c)) (fun w s' => ∃ y : Kx V G g0 s', x.Le x.top NoW y ∧ (w ≠ 0 → streamNestedOk B.rcs[r].ty B.rcs[r].mi B.rcs[r].rp (auxRuleFire Ms[c] B.rcs[r].rp) = true)) X s := by
  have dm : ∀ (m : W → W) (a : W), 292057776128 ≤ a.toNat ∧ a.toNat < 292058824704 ∧ a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a ha => ld64_dom (G.hA _ (by omega) (by omega) (by omega))
  have R := hT.rc r hr
  obtain ⟨a8, b8⟩ := R.np
  obtain ⟨a12, b12⟩ := R.mo
  obtain ⟨a16, b16⟩ := R.mi
  obtain ⟨a20, b20⟩ := R.ni
  obtain ⟨tw, t1, t2⟩ := R.ty
  have hmi : B.rcs[r].mi < 2 ^ 32 := by show B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi + B.rcs[r].ni < _; omega
  dsimp only [Nm.l_ind_stream_nested_ok, Nm.s_ind_stream_nested_ok]
  refine wp_ev (a := nw B.rcs[r].np) (by exact a8) (wp_ev (a := nw B.rcs[r].nmo) (by exact a12) (wp_ev (a := nw B.rcs[r].nmi) (by exact a16) ?_))
  refine wp_ev (a := nw B.rcs[r].np) (by exact a8) (wp_ev (a := nw B.rcs[r].nmo) (by exact a12) (wp_ev (a := nw B.rcs[r].nmi) (by exact a16) (wp_ev (a := nw B.rcs[r].ni) (by exact a20) (wp_ev (a := tw) (by exact t1) (wp_retS ?_)))))
  show wp _ _ _ _
  rw [nwA B.rcs[r].np B.rcs[r].nmo, nwA (B.rcs[r].np + B.rcs[r].nmo) B.rcs[r].nmi, nwA (B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi) B.rcs[r].ni]
  rw [show nw (B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi + B.rcs[r].ni) - nw (B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi) = nw B.rcs[r].ni by rw [nw_subI (by omega) (by omega)]; congr 1; omega]
  have hni : B.rcs[r].mi - B.rcs[r].rp = B.rcs[r].ni := by show B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi + B.rcs[r].ni - (B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi) = _; omega
  change wp (PM.call (Nm.l_xo_strip C 6 (nw B.rcs[r].mi) tw 0) _ _) _ _ _
  generalize hP : B.rcs[r].rp = P at *
  have hP' : nw (B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi) = nw P := by rw [← hP]; rfl
  rw [hP']
  generalize hM : B.rcs[r].mi = mi at *
  have hM' : nw (B.rcs[r].np + B.rcs[r].nmo + B.rcs[r].nmi + B.rcs[r].ni) = nw mi := by rw [← hM]; rfl
  rw [hM']
  generalize B.rcs[r].ni = ni at *
  generalize B.rcs[r].ty = Ty at *
  have hSd := hS.no (x.le_dec (k := x.top) (Z := NoW))
  refine wp_call ((x.dec.strip bdrPi hmi ((x.le_dec (k := 0) (Z := NoW)).den t2) (p := 0) (.inl rfl) (k := x.top) (.inl rfl)).imp (fun w s1 ⟨y, y1, y2, y3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have xy : x.Le x.top NoW y := x.le_dec.trans y1 (Nat.le_refl _)
  refine wp_ite (fun q => wp_pure ⟨y, xy, fun h => absurd rfl h⟩) fun w0 => ?_
  obtain ⟨-, ds, b, e1, -, hb, -⟩ := y3.resolve_left fun q => w0 q.1
  obtain ⟨tg, da, db, l1, l2, -, hv⟩ := y.vPi hb
  refine wp_ev (a := tg) l1 (wp_ite (fun _ => wp_pure ⟨y, xy, fun h => absurd rfl h⟩) fun e6 => ?_)
  obtain ⟨-, dom, cod, rfl, hd, -, -⟩ := hv.resolve_right fun q => q.1 (Classical.not_not.1 e6)
  refine wp_ev (a := da) (by exact l2) (wp_popS ?_)
  -- the head
  refine y.callR (y.dec.fn ((y.le_dec (k := 0) (Z := NoW)).den hd)) fun hw s2 y' q1 q2 q3 q4 => ?_
  have yy : y.Le y.top NoW y' := q1 _ _
  have xy' : x.Le x.top NoW y' := xy.trans yy xy.top
  have hh : y'.D hw dom.getAppFn := yy.den q4
  have hd' := yy.den hd
  have hS' := hS.no xy'
  obtain ⟨tg, w0a, w0b, g1, g2, g3, g4⟩ := y'.vConst hh
  refine wp_ev (a := tg) (by exact g1) (wp_ite (fun _ => wp_pure ⟨y', xy', fun h => absurd rfl h⟩) fun e3 => ?_)
  obtain ⟨-, I, us, eh, -, hus⟩ := g4.resolve_right fun q => q.1 (Classical.not_not.1 e3)
  obtain ⟨H, rM, r8, -⟩ := hS'.row hc
  obtain ⟨lw, v1, v2⟩ := rM.lv
  have msw := dm s2.mem 292057776472 (by decide)
  refine wp_ev (a := w0b) (by exact g3) (wp_ev (a := s2.mem 292057776472) msw (wp_ev (a := lw) (by exact v1) (wp_ite (fun _ => wp_pure ⟨y', xy', fun h => absurd rfl h⟩) fun e4 => ?_)))
  have e4 : w0b = lw := Classical.not_not.1 e4
  have hlv : us = Ms[c].lvls := (v2.fun (by rw [← e4]; exact hus)).symm
  refine wp_ev (a := s2.mem 292057776472) msw (wp_ev (a := nw Ms[c].ds.length) (by exact rM.nd.1) (wp_ev (a := s2.mem 292057776472) msw (wp_ev (a := s2.mem (msA (s2.mem 292057776472) c + 8)) (by exact r8) (wp_popS ?_))))
  have hds := rM.ds.2
  have hnd := rM.nd.2
  generalize s2.mem (msA (s2.mem 292057776472) c + 8) = dw at hds ⊢
  generalize hdl : Ms[c].ds = dl at hds hnd ⊢
  -- the number of arguments
  refine y'.callR (y'.dec.nargs ((y'.le_dec (k := 0) (Z := NoW)).den hd')) fun na s3 z z1 z2 z3 z4 => ?_
  subst z4
  obtain ⟨n1, n2⟩ := y'.args_lt _ hd'
  have yz : y'.Le y'.top NoW z := z1 _ _
  have xz : x.Le x.top NoW z := xy'.trans yz xy'.top
  refine wp_ite (fun _ => wp_pure ⟨z, xz, fun h => absurd rfl h⟩) fun e5 => wp_popS ?_
  have hal : dom.getAppArgs.length = dl.length + ni := by
    have e5 := Classical.not_not.1 e5
    rw [nwA] at e5
    exact nwInj (by omega) (by omega) e5
  -- the arguments
  show wp (PM.call (Nm.l_xalloc C ((nw dom.getAppArgs.length + 1) <<< (2 : Nat))) _ _) _ _ _
  rw [nw_succ]
  refine wp_call ((z.dec.room (n := dom.getAppArgs.length + 1) (by omega)).imp (fun p s4 ⟨u, u1, u2, u3⟩ => ?_) fun _ _ _ q => wp_throw q)
  have zu : z.Le z.top NoW u := z.le_dec.trans u1 (Nat.le_refl _)
  refine wp_popS (wp_seqS ?_)
  have hbuf : u.Buf p dom.getAppArgs.length := ⟨u3.1, u3.2.1, by have := u3.2.2; omega⟩
  have hpt : p.toNat = z.top := u2
  have hz8 := z.t8
  refine wp_call ((u.dec.args (p := p) (k := z.top) ((zu.trans (u.le_dec (k := z.top)) (Nat.le_refl _)).den (yz.den hd')) (by exact hbuf) (by omega)).imp (fun _ s5 ⟨_, v, v3, v4, v5⟩ => wp_pure ?_) fun _ _ _ q => wp_throw q)
  have zv : z.Le z.top NoW v := (zu.trans (u.le_dec (k := z.top)) (Nat.le_refl _)).trans v3 (Nat.le_refl _)
  have xv : x.Le x.top NoW v := xz.trans zv xz.top
  have hdv : v.Ts dw dl := zv.ts (yz.ts hds (Nat.le_refl _)) (Nat.le_refl _)
  generalize hAl : dom.getAppArgs = al at *
  refine wp_popS (wp_seqS ?_)
  have hf : ∀ {α : Prop} {s1 : St σ} (y : Kx V G g0 s1), x.Le x.top NoW y → ∃ y : Kx V G g0 s1, x.Le x.top NoW y ∧ ((0 : W) ≠ 0 → α) := fun y h => ⟨y, h, fun q => absurd rfl q⟩
  refine wp_count (a := 0) (b := 4) (n := dl.length) (by omega) (fun i vs s6 => i ≤ dl.length ∧ vs = [nw i, p, nw al.length, dw, nw dl.length, hw, da, w, nw ni, nw mi, nw P, nw r, nw c] ∧ (∃ o : Kx V G g0 s6, v.Le v.top NoW o) ∧
      ∀ j (h : j < dl.length) (h' : j < al.length), j < i → al[j] = (dl[j].abstractPrefix P 0).liftLooseBVars ni 0)
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨v, .refl _⟩, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s6 hi ⟨-, rfl, ⟨o, o1⟩, o2⟩
    have od : v.Le v.top NoW o.dec := o1.trans (o.le_dec (k := v.top)) (Nat.le_refl _)
    obtain ⟨wd, k1, k2⟩ := (od.ts hdv (Nat.le_refl _)).ld hi
    refine wp_ev (a := wd) (by exact k1) ?_
    show wp (PM.call (Fd C Nm.prog _ [wd, 0, nw P, 0]) _ _) _ _ _
    rw [Fd_xo_absr' G.hctx]
    refine o.dec.call (Z := NoW) (o.dec.dec.absr (d := 0) (k := P) (c := 0) (by omega) ((o.dec.le_dec (k := 0) (Z := NoW)).den k2)) fun pw s7 f f1 f2 => wp_popS (wp_seqS ?_)
    show wp (PM.call (Fd C Nm.prog _ [pw, nw ni, 0]) _ _) _ _ _
    rw [Fd_xo_lift G.hctx]
    refine f.call (Z := NoW) (f.dec.xlift (a := nw ni) (c := 0) ((f.le_dec (k := 0) (Z := NoW)).den f2)) fun pw2 s8 f' f3 f4 => wp_pure ?_
    have vf : v.Le v.top NoW f' := (od.trans f1 od.top).trans f3 (Nat.le_trans od.top f1.top)
    have hi' : i < al.length := by omega
    obtain ⟨wa, j1, j2⟩ := (vf.ts v5 (Nat.le_refl _)).ld hi'
    refine wp_ev (a := wa) (by exact j1) (wp_ite (fun _ => wp_pure (hf f' (xv.trans vf xv.top))) fun e7 => wp_pure ?_)
    have e8 : wa = pw2 := (Classical.not_not.1 e7).symm
    refine ⟨hi, ?_, ⟨f', vf⟩, fun j h h' hj => ?_⟩
    · show [nw i + 1, _, _, _, _, _, _, _, _, _, _, _, _] = _; rw [nw_succ]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · exact o2 j h h' c
      · rw [e8] at j2
        have : _ = al[j] := j2.uniq f4
        rw [← this, ConLeche.abstractPrefix_eq, nw_toNat (by omega)]; rfl
  rintro vs s6 ⟨-, rfl, ⟨o, o1⟩, o2⟩
  refine show wp _ _ _ _ from wp_seqS ?_
  refine wp_count (a := 0) (b := 8) (n := ni) (by omega) (fun i vs s6 => i ≤ ni ∧ vs = [nw i, p, nw al.length, dw, nw dl.length, hw, da, w, nw ni, nw mi, nw P, nw r, nw c] ∧ (∃ o : Kx V G g0 s6, v.Le v.top NoW o) ∧
      ∀ j, j < ni → ∀ (h' : dl.length + j < al.length), j < i → al[dl.length + j] = .bvar (ni - 1 - j))
    (fun i vs s2 ⟨h, q, _⟩ => by subst q; exact ⟨h, rfl, rfl⟩) ?_ ?_ (i0 := 0) ⟨Nat.zero_le _, rfl, ⟨o, o1⟩, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i vs s7 hi ⟨-, rfl, ⟨f, f1⟩, f2⟩
    have od : v.Le v.top NoW f.dec := f1.trans (f.le_dec (k := v.top)) (Nat.le_refl _)
    have hi' : dl.length + i < al.length := by omega
    obtain ⟨wa, j1, j2⟩ := (od.ts v5 (Nat.le_refl _)).ld hi'
    obtain ⟨tg, a, g1, g2, g3⟩ := f.dec.vBvar j2
    refine wp_ev (a := wa) (by show ld32 C _ (p + (nw dl.length + nw i) <<< (2 : Nat)) = _; rw [nwA]; exact j1) (wp_ev (a := tg) (by exact g1) (wp_ite (fun _ => wp_pure (hf f.dec (xv.trans od xv.top))) fun q1 => ?_))
    refine wp_ev (a := a) (by exact g2) (wp_ite (fun _ => wp_pure (hf f.dec (xv.trans od xv.top))) fun q2 => wp_pure ?_)
    obtain ⟨k, k1, k2, k3⟩ := g3 (Classical.not_not.1 q1)
    have q2 : a = nw ni - 1 - nw i := Classical.not_not.1 q2
    rw [show nw ni - 1 = nw (ni - 1) from nw_subI (j := 1) (by omega) (by omega), nw_subI (by omega) (by omega), k2] at q2
    refine ⟨hi, ?_, ⟨f.dec, od⟩, fun j h h' hj => ?_⟩
    · show [nw i + 1, _, _, _, _, _, _, _, _, _, _, _, _] = _; rw [nw_succ]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · exact f2 j h h' c
      · rw [k1, nwInj (by omega) (by omega) q2]
  · rintro vs s7 ⟨-, rfl, ⟨f, f1⟩, f2⟩
    refine show wp (PM.pure (SR.retv 1)) _ _ _ from wp_pure (X := X) ⟨f, xv.trans f1 xv.top, fun _ => ?_⟩
    unfold auxRuleFire streamNestedOk
    dsimp only
    rw [e1]
    dsimp only
    rw [eh, hlv, hAl, hni, hdl]
    dsimp only
    rw [beq_self_eq_true, Bool.true_and, beq_iff_eq]
    refine args_split (by rw [List.length_map, List.length_map]; exact hal) (fun i h h' => ?_) fun i h h' => ?_
    · rw [List.length_map, List.length_map] at h
      rw [List.getElem_map, List.getElem_map]; exact o2 i h h' h
    · have e : ((dl.map (Expr.abstractPrefix P 0)).map (Expr.liftLooseBVars ni 0)).length = dl.length := by rw [List.length_map, List.length_map]
      simp only [e] at h' ⊢; exact f2 i h h' h

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.Kx.nestedOk
