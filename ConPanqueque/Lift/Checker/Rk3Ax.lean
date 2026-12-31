import ConPanqueque.Lift.Checker.Rk3Row

/-!
# the third phase, an axiom's record

**`rec3_ax`**: the second reading of an axiom's record, but for `Quot.sound`: the model takes the axiom (its type is one, its header is con-leche's, and it is allowed), or it is `sorryAx`, which is not installed.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Bnd Rec2 Ty2 Run2 Snap absN)

variable {σ : Type} {C : Ctx} {X : MlS → W → St σ → Prop} {R : Tb3 σ C X} {env : Env} {g : State} {s s' : St σ} {r a k : Nat} {l : List UInt8} {d : DeclRec} {st : StateD} {D : Declaration}
  {Rr : Env → State → State → ConstantVal → Expr → Bool → List Snap → Prop} {Qr : Env → State → Declaration → Env → State → List (List Snap) → Prop} {pins : List NatOpPinSet}

theorem declOf_ax {cv : CVRec} {c : ConstantVal} (h : declOf st.lk (.ax cv false) = .ok (.inl D)) (h1 : cvOfF st.name st.level st.expr cv = .ok c) : D = .axiomDecl c := by
  have : declOf st.lk (.ax cv false) = .ok (.inl (.axiomDecl c)) := by
    show declOfF st.name st.level st.expr _ = _
    unfold declOfF; rw [h1]; rfl
  rw [h] at this
  exact Sum.inl.inj (Except.ok.inj this)

/-- The list of the level parameters, as the checkers want it. -/
theorem lpa_scr2 {m : W → W} {xs : List Nat} (h : ArgsAt C m 133143986176 (xs.map nw)) (hl : xs.length < 16777216) : LpA C m 133143986176 (nw xs.length) (xs.map nw) := by
  have k0 : (133143986176 : W).toNat = 133143986176 := rfl
  refine ⟨⟨by rw [List.length_map, k0]; omega, fun i hi => ?_⟩, by rw [List.length_map]; exact nw_toNat (by omega), by decide, by decide, by rw [List.length_map, k0]; omega⟩
  have := h.rd i _ (List.getElem?_eq_getElem hi)
  rw [← slot4_shl] at this; exact this

set_option maxRecDepth 8000 in
/-- **The second reading of an axiom's record.** -/
theorem rec3_ax {Q : W → St σ → Prop} (h : Iv3 R env g s) (hw : Rw3 R s.mem r D a k l d st) (h0 : P3 s.mem k (k + (dcEs d).length)) {kd : W} {cv : CVRec} (hd : d = .ax cv false)
    (hnq : ∀ c, D = .axiomDecl c → c.name ≠ quotSoundName) (hI : kd = 6 → wp (Nm.l_fe_r_ind C (nw a)) Q X s.dec)
    (hQ : ∀ s' env' g', Stp Rr Qr (TyS R.cmp) pins env g D env' g' → Iv3 R env' g' s' → SameF s.ffi s'.ffi → (∀ q, Kp3 q → s'.mem q = s.mem q) → Q (nw a + nw (l.length + 1)) s') :
    wp (Nm.l_fe_rread C (nw a) kd) Q X s := by
  subst hd
  refine rread3_wp R.hctx (hw.rcC R.hE) R.hE h0 hw.ln hI (fun _ _ _ e1 => nomatch e1) (fun _ _ _ _ _ _ _ e1 => nomatch e1) (fun _ _ _ _ e1 => nomatch e1) (fun cv' c0 ws tyw s1 e1 hlen dn xp ar f1 o1 => ?_) fun _ _ _ _ _ _ _ e1 => nomatch e1
  obtain ⟨rfl, -⟩ := DeclRec.ax.inj e1
  have nm := hw.nms cv rfl
  obtain ⟨c, c1, rfl, c3⟩ := (nm _ (List.mem_cons_self ..)).2 _ dn.nm
  obtain ⟨xs, rfl, x2, x3⟩ := tabl_ids dn.ps fun u hu w e _ => (nm u (List.mem_cons_of_mem _ hu)).2 w e
  obtain ⟨tn, t1, rfl, t3⟩ := hw.node h.n32 (List.mem_cons_self ..) xp
  have h1 : Iv3 R env g s1 := h.scr (by rw [f1]; exact .refl _) fun q hq => o1 q fun x => hq (x.elim .inl fun x => .inr (.inl x))
  obtain ⟨slot, B, Rl, nn, S, Lp, ty, b1, I, fs, l0, c0, i1, i2, i3, i4, i5, io, ix, i6⟩ := h1
  have ln : cv.levelParams.length = xs.length := by have := dn.ps.len; rw [List.length_map] at this; exact this.symm
  have ab : absN fs.atoms fs.nodes tn = R.ab tn := i4 tn t1
  have e0 : cvOfF st.name st.level st.expr cv = .ok ⟨R.f c, xs.map R.f, R.ab tn⟩ := by unfold cvOfF; rw [c3, t3, x3]; rfl
  obtain rfl := declOf_ax hw.dc e0
  rw [ln, ← i2 tn t1]
  refine (pk_axiom_wp (hctx := R.hctx) (hA := R.hA) (hX := R.hE 11) R.hE R.hPr R.hcmp i6 i5 c1 (fun q => dn.ne (by rw [q]; rfl)) (Nat.lt_of_lt_of_le t1 i1) (lpa_scr2 ar (by omega)) x2 (by decide) (by rw [show (133143986176 : W).toNat = 133143986176 from rfl]; omega)
    (cv := ⟨R.f c, xs.map R.f, R.ab tn⟩) (by rw [i3, ab]) (hnq _ rfl)).imp (fun _ s' h' => ?_) fun _ _ _ x => x
  obtain ⟨f', k', fs0, g', seg, env', bg, ty2, en, S', Lp', ty', b', I', fs', c', j1, j2, j3, j4, j5, j6, j7⟩ := h'
  have xt : ∀ q : W, (68719482176 ≤ q.toNat ∧ q.toNat < 68719482240) ∨ (224145702912 ≤ q.toNat ∧ q.toNat < 224682573824) → s'.mem q = s1.mem q := fun q hq =>
    k' q (fun x => by unfold XoR at x; omega) (by unfold AreaG; omega) (fun x => by have := x.num; omega) (by omega) (by omega) (by omega)
  refine hQ s' env' g' ?_ ⟨slot, B, Rl, nn, S', Lp', ty', b', I', fs', [], c', i1, fun n hn => by rw [j1]; exact i2 n hn, j3.trans i3, fun n hn => ?_, j6, ?_, ?_, j7⟩ (by rw [← f1]; exact f') fun q hq => ?_
  · rcases en with ⟨rfl, hs⟩ | ⟨rfl, hg, ho⟩
    · exact ⟨_, .skip bg ⟨_, ty2⟩ hs⟩
    · exact ⟨_, .axm bg ⟨_, ty2⟩ hg ho⟩
  · rw [j2]; exact (j5 n (Nat.lt_of_lt_of_le hn i1)).trans (i4 n hn)
  · rcases en with ⟨rfl, -⟩ | ⟨rfl, hg, -⟩
    · exact io.keep R.hA io.of xt
    · exact io.keep R.hA (io.of.consOp i6.ct.wf hg.fresh hg.notOp) xt
  · have xx : ∀ q, ExW q → s'.mem q = s1.mem q := fun q hq => by
      unfold ExW at hq
      exact k' q (fun x => by unfold XoR at x; omega) (by unfold AreaG; omega) (fun x => by have := x.num; omega) (by omega) (by omega) (by omega)
    rcases en with ⟨rfl, -⟩ | ⟨rfl, hg, -⟩
    · exact ix.keep R.hA xx
    · exact (ix.cons (ci := .axiomInfo ⟨R.f c, xs.map R.f, R.ab tn⟩) hg.fresh fun _ _ c => nomatch c).keep R.hA xx
  · refine (k' q (fun x => ?_) ?_ (fun x => ?_) ?_ ?_ ?_).trans (o1 q ?_)
    · unfold XoR at x; unfold Kp3 at hq; omega
    · unfold Kp3 at hq; unfold AreaG; omega
    · have := x.num; unfold Kp3 at hq; omega
    · unfold Kp3 at hq; omega
    · unfold Kp3 at hq; omega
    · unfold Kp3 at hq; omega
    · rintro (x | x)
      · have := x.num; unfold Kp3 at hq; omega
      · unfold Kp3 at hq; unfold D3 at x; omega

end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.rec3_ax
