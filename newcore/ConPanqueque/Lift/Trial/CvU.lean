import ConPanqueque.Lift.Trial.CvLam

/-!
# Trial: comparison by the types

**`conv_u_wp`**: `conv_u` is the model's `convUStep2`: the two types at the full grade, then the sides at the type, or the bodies of two λ-types.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (pair)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State K VOK VRec T2 Pend2 rowD vdOf fvdOf nodeRow frMake fresh2 tyQ lamsRule2 convUStep2 dropP2 andThen2 idChk2)

variable {σ : Type}

/-! ### The model's side -/

section
variable {ops : AtomOps} {Cv : Nat × Nat → Nat → Nat → Option Nat → K Bool} {Cu : Nat × Nat → Nat → Nat → K Bool} {InP : Nat × Nat → Nat → K (T2 × Pend2)} {Ck : Nat × Nat → T2 → Nat → K Bool}
  {u v : Nat} {fs fs1 fs2 fs3 fs4 fs5 fs6 fs7 fs8 fs9 fs' : State} {n1 n2 d1 b1 f1 d2 b2 f2 da db x g1 g2 ca cb : Nat} {Ta Tb : T2}

theorem runs_drop {q : T2 × Pend2} (h : Runs (fun k => InP k v) fs q fs') : Runs (fun k => dropP2 (InP k) v) fs q.1 fs' := by
  unfold dropP2; exact h.bind (Runs.pure _ _)

theorem runs_and_f {R M : Nat × Nat → K Bool} (h : Runs R fs false fs') : Runs (fun k => andThen2 (R k) (M k)) fs false fs' := by
  unfold andThen2; exact h.bind (Runs.pure _ _)
theorem runs_and_t {R M : Nat × Nat → K Bool} {r : Bool} (h : Runs R fs true fs1) (h' : Runs M fs1 r fs') : Runs (fun k => andThen2 (R k) (M k)) fs r fs' := by
  unfold andThen2; exact h.bind h'

theorem runs_cu_val {r : Bool} {t : Nat} (hne : u ≠ v) (h1 : Runs (fun k => dropP2 (InP k) u) fs (.val t) fs1) (h2 : Runs (fun k => dropP2 (InP k) v) fs1 Tb fs2)
    (h : Runs (fun k => andThen2 (idChk2 (Ck k) Tb t) (Cv k u v (some t))) fs2 r fs') : Runs (fun k => convUStep2 ops k.1 (Cv k) (Cu k) (InP k) (Ck k) u v) fs r fs' := by
  unfold convUStep2; simp only [ite_eq_right hne]
  exact h1.bind (h2.bind (runs_rd (by simp only [tyQ]; exact h)))

theorem runs_cu_lamval {r : Bool} {t : Nat} (hne : u ≠ v) (h1 : Runs (fun k => dropP2 (InP k) u) fs (.lamTy n1 f1) fs1) (h2 : Runs (fun k => dropP2 (InP k) v) fs1 (.val t) fs2)
    (hn : nodeRow fs2 n1 = some (.lam d1 b1)) (h : Runs (fun k => andThen2 (Ck k (.lamTy n1 f1) t) (Cv k u v (some t))) fs2 r fs') : Runs (fun k => convUStep2 ops k.1 (Cv k) (Cu k) (InP k) (Ck k) u v) fs r fs' := by
  unfold convUStep2; simp only [ite_eq_right hne]
  exact h1.bind (h2.bind (runs_rd (by simp only [tyQ, hn]; exact h)))

theorem runs_cu_lam {r : Bool} (hne : u ≠ v) (h1 : Runs (fun k => dropP2 (InP k) u) fs (.lamTy n1 f1) fs1) (h2 : Runs (fun k => dropP2 (InP k) v) fs1 (.lamTy n2 f2) fs2)
    (hn : nodeRow fs2 n1 = some (.lam d1 b1)) (hn' : nodeRow fs2 n2 = some (.lam d2 b2)) (h : Runs (fun k => lamsRule2 ops k.1 (Cv k) (Cu k) d1 b1 f1 d2 b2 f2) fs2 r fs') :
    Runs (fun k => convUStep2 ops k.1 (Cv k) (Cu k) (InP k) (Ck k) u v) fs r fs' := by
  unfold convUStep2; simp only [ite_eq_right hne]
  exact h1.bind (h2.bind (runs_rd (by simp only [tyQ, hn, hn']; exact h)))

theorem runs_lams_f (h1 : Evals ops false d1 f1 fs da fs1) (h2 : Evals ops false d2 f2 fs1 db fs2) (h3 : Runs (fun k => Cv k da db none) fs2 false fs') : Runs (fun k => lamsRule2 ops k.1 (Cv k) (Cu k) d1 b1 f1 d2 b2 f2) fs false fs' := by
  unfold lamsRule2
  exact runs_ev h1 (runs_ev h2 (runs_sn (runs_sn (h3.bind (Runs.pure _ _)))))

theorem runs_lams {r : Bool} (h1 : Evals ops false d1 f1 fs da fs1) (h2 : Evals ops false d2 f2 fs1 db fs2) (h3 : Runs (fun k => Cv k da db none) fs2 true fs3) (h4 : fresh2 (max (fvdOf fs3 f1) (fvdOf fs3 f2)) db fs3 = .ok (x, fs4))
    (h5 : frMake f1 b1 [x] fs4 = .ok (g1, fs5)) (h6 : frMake f2 b2 [x] fs5 = .ok (g2, fs6)) (h7 : Evals ops false b1 g1 fs6 ca fs7) (h8 : Evals ops false b2 g2 fs7 cb fs8) (h9 : Runs (fun k => Cu k ca cb) fs8 r fs') :
    Runs (fun k => lamsRule2 ops k.1 (Cv k) (Cu k) d1 b1 f1 d2 b2 f2) fs r fs' := by
  unfold lamsRule2
  exact runs_ev h1 (runs_ev h2 (runs_sn (runs_sn (h3.bind (runs_rd (runs_lf h4 (runs_lf h5 (runs_lf h6 (runs_ev h7 (runs_ev h8 (runs_sn (runs_sn h9))))))))))))
end

/-! ### The machine's side -/

theorem st64_keep {C : Ctx} {m : W → W} {a w : W} (h : ld64 C m a = some w) : st64 C m a w = some m := by
  unfold ld64 at h
  by_cases hd : C.dom a = true
  · rw [ite_eq_left hd] at h
    rw [st64_upd1, ite_eq_left hd]
    congr 1; funext q
    by_cases e : q = a
    · subst e; rw [upd1_self]; exact (Option.some.inj h).symm
    · exact upd1_ne _ _ e
  · rw [ite_eq_right hd] at h; exact nomatch h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {N : Nat} {c : Lsp} {InP : Nat × Nat → Nat → K (T2 × Pend2)}

/-- **`infer_val_full`**: the grade is already the full one. -/
theorem infer_full_wp (hG : ∀ {g m φ I fs}, T.J g m φ I fs → ld64 C m 68719477808 = some 0) (hIn : InVAt (hctx := hctx) (hD := hD) (hX := hX) (slot := slot) (S := S) T InP nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [105, 110, 102, 101, 114, 95, 118, 97, 108, 95, 102, 117, 108, 108]) [I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs
      (fun t fs' I' => Runs (fun k => dropP2 (InP k) v) fs t fs' ∧ TyR I' fs' t ∧ x = tyW I' t) s') X s := by
  unfold Fd; rw [Nm.F_infer_val_full hctx]
  show wp (Nm.l_infer_val_full C (I.V v)) _ _ _
  dsimp only [Nm.l_infer_val_full, Nm.s_infer_val_full]
  have hg := hG h.tab.1
  refine wp_ev (a := 0) (by exact hg) (wp_upd (m := s.mem) (by exact st64_keep hg) (wp_retS (wp_callC (N := N) hN (fun hl => hIn c ty b s.dec I fs v hl h.dec hv) ?_)))
  rintro _ s1 c1 ⟨q, fs1, I1, ty1, ⟨a1, a2, rfl, -⟩, st1⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) (T.withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs1 := st1
  exact wp_upd (m := s1.mem) (by exact st64_keep (hG st1.pre.tab.1)) (wp_pure ⟨q.1, fs1, I1, ty1, ⟨runs_drop a1, a2, rfl⟩, st1⟩)

/-- What is read of a λ-type in a later state. -/
theorem EStep.lm {L : LvlSvc σ C (lvlOps slot) X} {T : RestSvc σ L.A} (_h : EPre L T nn ty b s I fs) {ty' : Gh} {s' : St σ} {I' : IdMap} {fs' : State} (st : EStep L T nn ty b s.mem s.ffi I fs ty' s' I' fs')
    {n f dn bn : Nat} (h0 : I.T n f ≠ 0) (hn : nodeRow fs n = some (.lam dn bn)) :
    ld32 C s'.mem (I.T n f <<< (5 : Nat)) = some (I.N n) ∧ ld32 C s'.mem (I.T n f <<< (5 : Nat) + 4) = some (I'.F f) ∧ ld32 C s'.mem (I.N n <<< (4 : Nat)) = some (I'.N dn) ∧ ld32 C s'.mem (I.N n <<< (4 : Nat) + 4) = some (I'.N bn) ∧
      ld32 C s'.mem (I.T n f <<< (5 : Nat) + 12) = some (nw (fvdOf fs' f)) ∧ fvdOf fs' f < fs'.vals.size ∧ dn < nn ∧ bn < nn ∧ ∃ fr, fs'.frames[f]? = some fr := by
  have eT := st.ext.T n f h0
  have R := st.pre.lmRd (by rw [eT]; exact h0) (nodeRow_le st.le hn)
  have eN := st.ext.N
  obtain ⟨-, -, -, r1, r2, r3, r4, r5, -, r6, r7, ⟨fr, r8⟩⟩ := R
  rw [eT] at r1 r2 r5
  have hN : I'.N n = I.N n := congrFun eN n
  rw [hN] at r1 r3 r4
  exact ⟨r1, r2, r3, r4, r5, (st.pre.fdep (Array.getElem?_eq_some_iff.mp r8).1).2, r6, r7, fr, r8⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.infer_full_wp
#print axioms ConPanqueque.Lift.Stores.EStep.lm
#print axioms ConPanqueque.Lift.Stores.runs_lams
