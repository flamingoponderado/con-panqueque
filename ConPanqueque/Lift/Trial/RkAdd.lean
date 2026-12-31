import ConPanqueque.Lift.Trial.RkFin

/-!
# Trial: a record is saved

**`RdI.rkadd`**: `rk_add` finds the end of the line, reads the record a first time, copies its text and writes its row.  What is asked for the inductive blocks is `IndOk`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt CtOK absN Bnd recStart)

variable {σ : Type}

theorem Fd_rk_add {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [114, 107, 95, 97, 100, 100]) [a, b] = Nm.l_rk_add C a b := by unfold Fd; rw [Nm.F_rk_add hctx]; rfl
theorem Fd_fe_rread {C : Ctx} (hctx : CtxOK C Nm.prog Nm.exns) (a b : W) : Fd (σ := σ) C Nm.prog (nm [102, 101, 95, 114, 114, 101, 97, 100]) [a, b] = Nm.l_fe_rread C a b := by unfold Fd; rw [Nm.F_fe_rread hctx]; rfl

/-- **What is asked of the reader of inductive blocks**, in the first reading. -/
def IndOk {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) : Prop :=
  ∀ S l st p s, RdE R S l st p s → s.mem 68719479168 = 1 → s.mem 68719478344 = 1 → s.mem 68719479184 = s.mem 68719479176 → (s.mem 68719478392).toNat ≤ 134217728 → wp (Nm.l_fe_r_ind C p) (RrP R S l st p) X s

/-- What a saved record leaves. -/
def AdP {C : Ctx} {X : MlS → W → St σ → Prop} (R : RdC σ C X) (S : Sm) (l : List UInt8) (st : StateD) (p : W) (w : W) (s : St σ) : Prop :=
  ∃ ln l' d D, l = ln ++ 10 :: l' ∧ w = p + nw (ln.length + 1) ∧ lineRecord ln = some (.decl d) ∧ (10 : UInt8) ∉ ln ∧ declOf st.lk d = .ok (.inl D) ∧ RdE R S l' (pushDecl st D) w s

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {R : RdC σ C X} {S : Sm} {l : List UInt8} {st : StateD} {p kd : W} {s : St σ}
  {slot : Nat → Nat → Nat} {B : Nat} {P : SPar} {nn : Nat} {ty : Gh} {I : IdMap} {fs : State} {NE NL : Nat}

/-- **`rk_add`.** -/
theorem RdI.rkadd (h : RdI R S l st p s slot B P nn ty I fs NE NL) (hne : l ≠ []) (h8 : ∀ k, k < 8 → Bt s.mem p k ≠ 10) (hk : kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 ∨ kd = 5 ∨ kd = 6) (hI : IndOk R) : wp (Nm.l_rk_add C p kd) (AdP R S l st p) X s := by
  have hA := R.hA
  have t1 := h.txt.lo; have t2 := h.txt.hi
  have hn : l.length ≠ 0 := fun c => hne (List.length_eq_zero_iff.mp c)
  have L8 : ∀ ln l', l = ln ++ 10 :: l' → 7 ≤ ln.length := fun ln l' e => Nat.not_lt.mp fun c => h8 ln.length (by omega) (by
    have hi : ln.length < l.length := by rw [e, List.length_append, List.length_cons]; omega
    have := h.txt.txt ln.length hi
    rw [Nat.zero_add] at this
    rw [this]; subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]; decide)
  dsimp only [Nm.l_rk_add, Nm.s_rk_add]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)))))
  refine wp_gen (P := fun s1 => s1.mem = upd1 (upd1 (upd1 s.mem 68719478392 (s.mem 68719478376)) 68719478400 (s.mem 68719478384)) 68719479184 (s.mem 68719479176) ∧ s1.ffi = s.ffi) ⟨by
    show upd1 (upd1 (upd1 s.mem 68719478392 (s.mem 68719478376)) 68719478400 (upd1 s.mem 68719478392 (s.mem 68719478376) 68719478384)) 68719479184 (upd1 (upd1 s.mem 68719478392 (s.mem 68719478376)) 68719478400 (upd1 s.mem 68719478392 (s.mem 68719478376) 68719478384) 68719479176) = _
    rw [upd1_ne s.mem _ (show (68719478384 : W) ≠ 68719478392 by decide), upd1_ne _ _ (show (68719479176 : W) ≠ 68719478400 by decide), upd1_ne _ _ (show (68719479176 : W) ≠ 68719478392 by decide)], rfl⟩ fun s1 h1 => ?_
  obtain ⟨m1, f1⟩ := h1
  have pxn : ∀ (j : Nat) (c : W), j < 33554432 → c.toNat < 312995741696 → pxA j ≠ c := fun j c hj hc => ne_of_toNat (by have := pxA_nat (k := j) (by omega); omega)
  obtain ⟨x, ex, x1⟩ := h.xn
  have lx : ∀ j, j < (s.mem 68719479176).toNat → j < 33554432 := fun j hj => by rw [ex, nw64 (by omega)] at hj; omega
  have h1 := h.frm (s' := s1) (by rw [f1]; exact .refl _) (fun q hq => by
    rw [m1, upd1_ne _ _ fun c => hq (.inl (.inr (.inr (.inl (.inl c))))), upd1_ne _ _ fun c => hq (.inl (.inr (.inl (.inr (.inl c))))), upd1_ne _ _ fun c => hq (.inl (.inr (.inl (.inl c))))]) (fun j hj => by
    rw [m1, upd1_ne _ _ (pxn j _ (lx j hj) (by decide)), upd1_ne _ _ (pxn j _ (lx j hj) (by decide)), upd1_ne _ _ (pxn j _ (lx j hj) (by decide))])
  have c1 : s1.mem 68719479184 = s1.mem 68719479176 := by rw [m1, upd1_self, upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_ne _ _ (by decide)]
  have c2 : (s1.mem 68719478392).toNat ≤ 134217728 := by rw [m1, upd1_ne _ _ (by decide), upd1_ne _ _ (by decide), upd1_self]; exact h.z.nn
  clear m1 f1 h h8 ex x1 lx
  refine wp_ev ((glb hA _ _ (by decide) (by decide) (by decide)).trans (by rw [h1.txt.e])) (wp_ite (fun _ => ?_) fun c => absurd (sg1 p) c)
  refine wp_retS (wp_seqS (lnend_wp (n := l.length) hA R.hP t1 (by omega) hn fun s2 k m2 f2 hk' => ?_))
  have h2 := h1.at m2 f2
  rw [← m2] at c1 c2
  clear h1 m2 f2
  refine wp_popS (wp_seqS ((fun key => wp_ite (fun _ => wp_pure key) fun _ => wp_pure key) ?_))
  refine wp_seqS (wp_ite (fun c => absurd c (show (1 : W) ≠ 0 by decide)) fun _ => ?_)
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_))
  refine wp_gen (P := fun s3 => s3.mem = upd1 (upd1 (upd1 s2.mem 68719483560 1) 68719478344 1) 68719479168 1 ∧ s3.ffi = s2.ffi) ⟨rfl, rfl⟩ fun s3 h3 => ?_
  obtain ⟨m3, f3⟩ := h3
  have pxn : ∀ (j : Nat) (c : W), j < 33554432 → c.toNat < 312995741696 → pxA j ≠ c := fun j c hj hc => ne_of_toNat (by have := pxA_nat (k := j) (by omega); omega)
  obtain ⟨x, ex, x1⟩ := h2.xn
  have lx : ∀ j, j < (s2.mem 68719479176).toNat → j < 33554432 := fun j hj => by rw [ex, nw64 (by omega)] at hj; omega
  have h3 := h2.frm (s' := s3) (by rw [f3]; exact .refl _) (fun q hq => by
    rw [m3, upd1_ne _ _ fun c => hq (.inr (.inr (.inl (by rw [c]; rfl)))), upd1_ne _ _ fun c => hq (.inr (.inl (by rw [c]; rfl))), upd1_ne _ _ fun c => hq (.inr (.inr (.inr (.inl (by rw [c]; rfl)))))]) (fun j hj => by
    rw [m3, upd1_ne _ _ (pxn j _ (lx j hj) (by decide)), upd1_ne _ _ (pxn j _ (lx j hj) (by decide)), upd1_ne _ _ (pxn j _ (lx j hj) (by decide))])
  have g3 : ∀ q : W, q ≠ 68719483560 → q ≠ 68719478344 → q ≠ 68719479168 → s3.mem q = s2.mem q := fun q q1 q2 q3 => by rw [m3, upd1_ne _ _ q3, upd1_ne _ _ q2, upd1_ne _ _ q1]
  have d1 : s3.mem 68719479168 = 1 := by rw [m3, upd1_self]
  have d2 : s3.mem 68719478344 = 1 := by rw [m3, upd1_ne _ _ (by decide), upd1_self]
  have d3 : s3.mem 68719479184 = s3.mem 68719479176 := by rw [g3 _ (by decide) (by decide) (by decide), g3 _ (by decide) (by decide) (by decide)]; exact c1
  have d4 : (s3.mem 68719478392).toNat ≤ 134217728 := by rw [g3 _ (by decide) (by decide) (by decide)]; exact c2
  clear m3 f3 g3 h2 ex x1 lx c1 c2
  show wp ((Fd C Nm.prog (nm [102, 101, 95, 114, 114, 101, 97, 100]) [p, kd]).call _ _) _ _ _
  rw [Fd_fe_rread R.hctx]
  have hB := h3.at (s0 := s3.dec) rfl rfl
  refine wp_call ((hB.rread (kd := kd) d1 d2 d3 d4 fun _ => hI S l st p _ ⟨_, _, _, _, _, _, _, _, _, hB.at rfl rfl⟩ d1 d2 d3 d4).imp (fun w s4 h4 => ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨ln, l', d, D, x, slot, B, P, nn, ty, I, fs, NE, NL, el, ew, hl, hD, nt, ex, ex', x2, h4, px⟩ := h4
  have h7 := L8 _ _ el
  have ll : l.length = ln.length + 1 + l'.length := by rw [el, List.length_append, List.length_cons]; omega
  clear hB h3 d1 d2 d3 d4 L8
  refine wp_st64 (hA _ (by decide) (by decide) (by decide)) (wp_st64 (hA _ (by decide) (by decide) (by decide)) ?_)
  refine wp_gen (P := fun s5 => s5.mem = upd1 (upd1 s4.mem 68719483560 0) 68719479168 0 ∧ s5.ffi = s4.ffi) ⟨rfl, rfl⟩ fun s5 h5 => ?_
  obtain ⟨m5, f5⟩ := h5
  have g5 : ∀ q : W, q ≠ 68719483560 → q ≠ 68719479168 → s5.mem q = s4.mem q := fun q q1 q2 => by rw [m5, upd1_ne _ _ q2, upd1_ne _ _ q1]
  have pxn : ∀ (j : Nat) (c : W), j < 33554432 → c.toNat < 312995741696 → pxA j ≠ c := fun j c hj hc => ne_of_toNat (by have := pxA_nat (k := j) (by omega); omega)
  have h5 := h4.frm (s' := s5) (by rw [f5]; exact .refl _) (fun q hq => g5 q (fun c => hq (.inr (.inr (.inr (.inl (by rw [c]; rfl)))))) fun c => hq (.inr (.inr (.inl (by rw [c]; rfl))))) (fun j hj => by
    rw [ex, nw64 (by omega)] at hj; exact g5 _ (pxn j _ (by omega) (by decide)) (pxn j _ (by omega) (by decide)))
  have hd : ∀ w e, Den C s4.mem fs.atoms B w e → Den C s5.mem fs.atoms B w e := fun w e hd => Nd.den_mem (fun q q1 q2 => g5 q (ne_of_toNat (by rw [show (68719483560 : W).toNat = 68719483560 from rfl]; omega)) (ne_of_toNat (by rw [show (68719479168 : W).toNat = 68719479168 from rfl]; omega))) hd
  have px : ∀ j (h : j < (dcEs d).length), ∃ w e, s5.mem (pxA (x + j)) = pairW (dcEs d)[j] w ∧ st.exprs.get? (dcEs d)[j] = some e ∧ Den C s5.mem fs.atoms B w e := fun j hj => by
    obtain ⟨w, e, a1, a2, a3⟩ := px j hj
    exact ⟨w, e, (g5 _ (pxn _ _ (by omega) (by decide)) (pxn _ _ (by omega) (by decide))).trans a1, a2, hd _ _ a3⟩
  have hl : LnAt s5.mem p ln (.decl d) := lnAt_congr hl (by omega) fun q q1 q2 => g5 q (ne_of_toNat (by rw [show (68719483560 : W).toNat = 68719483560 from rfl]; omega)) (ne_of_toNat (by rw [show (68719479168 : W).toNat = 68719479168 from rfl]; omega))
  rw [← g5 _ (by decide) (by decide)] at nt ex ex'
  clear m5 f5 g5 h4 hd pxn
  refine wp_ite (fun _ => wp_popS (bad_call hA R.hP _)) fun hw => ?_
  have hw : p + nw k + 1 = p + nw (ln.length + 1) := (Classical.not_not.mp hw).symm.trans ew
  refine wp_pure ?_
  show wp _ _ _ _
  nrm
  rw [hw]
  have pn : p + nw (ln.length + 1) - p = nw (ln.length + 1) := by rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
  obtain ⟨lf, x0, y1, y2, y3, y4, y5, y6, -⟩ := h5.z.sv.ex
  refine wp_ev ((glb hA _ _ (by decide) (by decide) (by decide)).trans (by rw [y1])) (wp_ite (fun _ => wp_throw (R.hX _)) fun hc => ?_)
  have a8 := align8_toNat p
  refine wp_ev (a := s5.mem (align8 p)) (by rw [al_eq]; exact glb hA _ _ (by omega) (by omega) (by omega)) ?_
  show wp (copyP C p (p + nw (ln.length + 1) - p) (nw lf) (s5.mem (align8 p)) [1, p + nw (ln.length + 1), p, kd] (rowP C)) _ _ _
  have hc : ¬ (317827579904 : W) ≤ nw lf + (p + nw (ln.length + 1) - p) + 32 := hc
  rw [pn] at hc ⊢
  have l3 : lf + (ln.length + 1) + 32 < 317827579904 := by
    have : (nw lf + nw (ln.length + 1) + 32 : W).toNat = lf + (ln.length + 1) + 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, nw64 (by omega), nw64 (by omega), show (32 : W).toNat = 32 from rfl]; omega
    rw [BitVec.le_def, this, show (317827579904 : W).toNat = 317827579904 from rfl] at hc; omega
  have k16 : ln.length + 1 + 16 < l.length + 1024 := by
    have : ∀ a b : Nat, a + 1 + 16 < a + 1 + b + 1024 := fun a b => by omega
    rw [ll]; exact this _ _
  refine copy_wp (n := l.length + 1024) hA (h5.txt.rd hA).1 (h5.txt.rd hA).2.2.2 t1 k16 y2 y3 l3 fun s6 lf' f6 o6 b6 z6 e6 e7 e8 e9 => ?_
  have cap := h5.z.sv.cap
  have k6 : ∀ c : W, c.toNat < 314606354432 → c ≠ 68719478408 → s6.mem c = s5.mem c := fun c c1 c2 => o6 c (by omega) c2
  show wp (rowP C [nw (ln.length + 1), nw lf, 1, p + nw (ln.length + 1), p, kd]) _ X s6
  refine (row_wp (L := (s5.mem 68719483616).toNat / 8 * 8) (r := R.nb + st.decls.size) (x := x) (x' := x + (dcEs d).length) (Q := AdP R S l st p) hA R.hX hk (Nat.le_succ_of_le cap) (by rw [k6 _ (by decide) (by decide)]; exact h5.z.sv.n) (by rw [k6 _ (by decide) (by decide)]; exact h5.z.nn)
    (by rw [k6 _ (by decide) (by decide)]; exact ex) (by rw [k6 _ (by decide) (by decide)]; exact ex') (by omega) x2 (by omega) (by have := h5.txt.rel.1; omega) (by rw [k6 _ (by decide) (by decide)]; exact ⟨by omega, h5.txt.rel.2⟩) (by rw [f6]; exact h5.inv.stat) fun t hr H => ?_).imp (fun w t ht => ?_) fun _ _ _ h => h
  · refine ⟨ln, l', d, D, el, rfl, hl.rc, hl.nl, hD, ?_⟩
    subst el
    exact h5.saved hl hD h7 ex x2 px y1 nt l3 f6 o6 b6 z6 e6 e7 e8 e9 hr H
  · cases w <;> first | exact ht | exact ht.elim
end
end ConPanqueque.Lift.Front

#print axioms ConPanqueque.Lift.Front.RdI.rkadd
