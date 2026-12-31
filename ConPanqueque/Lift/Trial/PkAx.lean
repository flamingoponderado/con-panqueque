import ConPanqueque.Lift.Trial.PinAx
import ConPanqueque.Lift.Trial.PkVal

/-!
# Trial: the record of an axiom

**`pk_axiom_wp`**.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche ConLeche.Model
open NM (envWF_axiom)
open NM.L2 (State Atoms CTab LitCfg LvlCmp NEnt absN NodesOK CtOK CtOK' kindOf NR Bnd Ty2 Snap)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

set_option maxRecDepth 8000 in
theorem litcode_wp (hA : DomAll C) (a : W) {s : St σ} : wp (Nm.l_pn_lit_code C a) (fun _ s' => s' = s) X s := by
  dsimp only [Nm.l_pn_lit_code, Nm.s_pn_lit_code]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_retS ?_)
  refine wp_seqI (fun vs s' => (∃ z, vs = [z, a]) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl⟩, rfl⟩) fun _ => wp_pure ⟨⟨_, rfl⟩, rfl⟩) ?_
  rintro vs s ⟨⟨z, rfl⟩, rfl⟩
  iterate 13
    refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) ?_
    refine wp_seqI (fun vs s' => (∃ z, vs = [z, a]) ∧ s' = s) (wp_ite (fun _ => wp_pure ⟨⟨_, rfl⟩, rfl⟩) fun _ => wp_pure ⟨⟨_, rfl⟩, rfl⟩) ?_
    clear z
    rintro vs s ⟨⟨z, rfl⟩, rfl⟩
  exact wp_pure rfl

theorem isreduce_wp (hA : DomAll C) (a : W) {s : St σ} : wp (Nm.l_pn_is_reduce C a) (fun _ s' => s' = s) X s := by
  dsimp only [Nm.l_pn_is_reduce, Nm.s_pn_is_reduce]
  exact wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_pure rfl) fun _ => wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_pure rfl))

theorem opindex_wp (hA : DomAll C) (a : W) {s : St σ} : wp (Nm.l_pn_op_index C a) (fun _ s' => Still s s') X s := by
  dsimp only [Nm.l_pn_op_index, Nm.s_pn_op_index]
  refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_retS (wp_seqS ?_))
  refine wp_while (fun vs s' => Still s s' ∧ ∃ i, i ≤ 14 ∧ vs = [nw i, 68719477272 + nw (8 * i), a]) ?_ ⟨⟨rfl, rfl⟩, 0, by decide, rfl⟩
  rintro vs s1 ⟨h1, i, hi, rfl⟩
  refine ⟨_, rfl, fun _ => wp_pure h1, fun z => ?_⟩
  nrm at z
  have hlt : i < 14 := Classical.byContradiction fun h => z (ite_eq_right fun h' => h (by rw [BitVec.lt_def, nw_toNat (by omega)] at h'; exact h'))
  nrm
  have e : (68719477272 + nw (8 * i) : W).toNat = 68719477272 + 8 * i := by
    rw [BitVec.toNat_add, nw_toNat (by omega), show (68719477272 : W).toNat = 68719477272 from rfl]; omega
  refine wp_ev (glb hA _ _ (by omega) (by omega) (by omega)) (wp_ite (fun _ => wp_pure h1) fun _ => wp_pure ⟨h1, i + 1, by omega, ?_⟩)
  rw [show nw i + 1 = nw (i + 1) by unfold nw; bv_omega, show (68719477272 + nw (8 * i) + 8 : W) = 68719477272 + nw (8 * (i + 1)) by unfold nw; bv_omega]

theorem class_wp (hA : DomAll C) {a : W} {s : St σ} {pw : W} (hw : ld64 C s.mem (115964116992 + a <<< (4 : Nat) + 8) = some pw) : wp (Nm.l_pn_class C a) (fun _ s' => Still s s') X s := by
  dsimp only [Nm.l_pn_class, Nm.s_pn_class]
  refine wp_ev hw (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_retS (wp_call ((opindex_wp hA a (s := s.dec)).imp (fun w s1 h1 => ?_) fun _ _ _ x => wp_throw x)))
  have h1 : Still s s1 := h1
  refine wp_ite (fun _ => wp_pure h1) fun _ => wp_ite (fun _ => wp_pure h1) fun _ => wp_ite (fun _ => wp_pure h1) fun _ => ?_
  iterate 5 refine wp_ev (glb hA _ _ (by decide) (by decide) (by decide)) (wp_ite (fun _ => wp_pure h1) fun _ => ?_)
  exact wp_pure h1

/-- **`rk_ax_names`** changes nothing. -/
theorem ax_names_wp (hA : DomAll C) (hE : ∀ v s, X (nm [69, 114, 114]) v s) {a : W} {s : St σ} {pw : W} (hw : ld64 C s.mem (115964116992 + a <<< (4 : Nat) + 8) = some pw) :
    wp (Nm.l_rk_ax_names C a) (fun _ s' => Still s s') X s := by
  dsimp only [Nm.l_rk_ax_names, Nm.s_rk_ax_names]
  refine wp_ev hw (wp_ite (fun _ => wp_pure ⟨rfl, rfl⟩) fun _ => wp_retS (wp_call ((class_wp hA (s := s.dec) hw).imp (fun w s1 h1 => ?_) fun _ _ _ x => wp_throw x)))
  have h1 : Still s s1 := h1
  refine wp_ite (fun _ => wp_popS (wp_seqS (wp_call ((isreduce_wp hA a (s := s1.dec)).imp (fun w s2 h2 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x)))) fun _ => wp_throw (hE _ _)
  subst h2
  nrm
  refine wp_ite (fun _ => wp_seqS (wp_call ((litcode_wp hA a (s := s1.dec.dec)).imp (fun w s3 h3 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))) fun _ => wp_throw (hE _ _)
  subst h3
  nrm
  exact wp_ite (fun _ => wp_pure h1) fun _ => wp_throw (hE _ _)

section
variable {hctx : CtxOK C Nm.prog Nm.exns} {hA : DomAll C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {slot : Nat → Nat → Nat} {cmp : LvlCmp} {B nnm : Nat} {env : Env} {S : SPar}
  {Lp : Nat → Nat} {Rl : Nat → W} {nn : Nat} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs g : State} {l : List (Nat × Nat)} {c0 : Lsp}

theorem FInv.litK (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) : LitK fs.atoms := by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  obtain ⟨_, _, _, _, _, _, _, _, -, -, L⟩ := hp0.evm.lvl.2.2
  refine fun k x hx => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases e with rfl | rfl
    · exact ⟨_, L.natV x ((L.nat x).1 hx)⟩
    · obtain ⟨a, b⟩ := (L.big x).1 hx; exact ⟨_, L.bigV x a b⟩
  · subst e; obtain ⟨⟨a, b⟩, d⟩ := (L.str x).1 hx; obtain ⟨z, z1, -⟩ := L.strV x a b d; exact ⟨z, z1⟩
  · subst e; obtain ⟨⟨a, b⟩, d⟩ := (L.byt x).1 hx; obtain ⟨z, z1, -⟩ := L.bytV x a b d; exact ⟨z, z1⟩

/-- **The comparisons' reads**, from the driver's invariant and the pins. -/
theorem FInv.px (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) :
    PxCtx C s.mem fs.atoms fs.nodes I nn nnm S.nm env := by
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have hR : RepsN C S s.mem fs.atoms := hp0.evm.lvl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hct⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h.pre.tab
  refine ⟨hP, ctView_of hct h.ct fun p ps q => by have := (hR.2.1 p ps q).1; have := hR.1.n26; omega, hR.2.1, fun q ps ps' a b => (names_iff hR.1 h.inj.name (hR.2.1 q ps a) (hR.2.1 q ps' b)).2 rfl, h.nam.bd,
    fun n ci e => Env.find?_name e, fun i j hi hj e => ?_⟩
  rcases Nat.lt_trichotomy i j with x | x | x
  · have := h.mono i j x hj; rw [e] at this; omega
  · exact x
  · have := h.mono j i x hi; rw [e] at this; omega

set_option maxRecDepth 8000 in
/-- **`pk_axiom`**, at an axiom that is not one of the quotient's. -/
theorem pk_axiom_wp (hE : ∀ v s, X (nm [69, 114, 114]) v s) (hXp : ∀ s, X (nm [69, 114, 114]) 11 s) (hcmp : cmp.OK)
    (h : FInv hctx hA hX slot cmp B nnm env S Lp Rl nn ty b s I fs g l c0) (hP : PinC C s.mem fs.atoms fs.nodes I nn nnm S.nm) {c tn : Nat} (hc : c < nnm) (c00 : c ≠ 0) (ht : tn < nn)
    {lpp : W} {xs : List Nat} (hL : LpA C s.mem lpp (nw xs.length) (xs.map nw)) (hxs : ∀ x ∈ xs, x < nnm) (p1 : 132070244352 ≤ lpp.toNat) (p2 : lpp.toNat + 4 * xs.length ≤ 138512695296)
    {cv : ConstantVal} (hcv : cv = ⟨fs.atoms.name c, xs.map fs.atoms.name, absN fs.atoms fs.nodes tn⟩) (hnq : cv.name ≠ quotSoundName) :
    wp (Nm.l_pk_axiom C (nw c) (I.N tn) lpp (nw xs.length) 4) (fun _ s' => SameF s.ffi s'.ffi ∧ (∀ q, ¬ XoR q → AreaG q → ¬ ChgP q → q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → s'.mem q = s.mem q) ∧
      ∃ fs0 g' seg env', Bnd g fs0 ∧ Ty2 (lvlOps slot) (lvlInst slot) litOps lvlLo cmp env fs0 g' cv.type seg ∧
        ((env' = env ∧ cv.name = sorryAxName) ∨ (env' = env.consC (.axiomInfo cv) ∧ NM.HeaderGuards env cv ∧ NM.AxOk env cv)) ∧
        ∃ S' Lp' ty' b' I' fs' c', I'.N = I.N ∧ fs'.nodes = fs.nodes ∧ fs'.atoms.name = fs.atoms.name ∧ (∀ p ps, S p ps → S' p ps) ∧ (∀ n, n < nn → absN fs'.atoms fs.nodes n = absN fs.atoms fs.nodes n) ∧
          PinC C s'.mem fs'.atoms fs'.nodes I' nn nnm S'.nm ∧ FInv hctx hA hX slot cmp B nnm env' S' Lp' Rl nn ty' b' s' I' fs' g' [] c') X s := by
  have hB := h.bB
  have hcn : c < 2 ^ 27 := Nat.lt_of_lt_of_le hc h.nam.bd
  have hxs' : ∀ x ∈ xs, x < 2 ^ 27 := fun x hx => Nat.lt_of_lt_of_le (hxs x hx) h.nam.bd
  have gl : ∀ q : W, q.toNat % 8 = 0 → 68719476736 ≤ q.toNat → q.toNat < 335007449088 → C.dom q = true := fun q a b c => hA q a (by omega) c
  have enm : nms fs.atoms (xs.map nw) = xs.map fs.atoms.name := by
    unfold nms; rw [List.map_map]
    exact List.map_congr_left fun x hx => by show fs.atoms.name (nw x).toNat = _; rw [nw_toNat (by have := hxs' x hx; omega)]
  have hlp : ∀ w ∈ xs.map nw, w.toNat < nnm := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    rw [nw_toNat (by have := hxs' x hx; omega)]; exact hxs x hx
  obtain ⟨cells, hp0, -⟩ := h.pre.far
  have hh : ∀ n, n < nn → (I.N n).toNat < 2 ^ 32 ∧ (I.N n).toNat < B := fun n q => ⟨by have := h.hi n q; omega, h.hi n q⟩
  have den0 := den_of_rep hA hp0.evm.nod h.pre.wf.nodes hh h.mono
  obtain ⟨pw, hw, -⟩ := h.nam.watch c hc
  obtain ⟨iq, iq1, iq2, iq3⟩ := hP.cell 300647710768 quotSoundName (by simp [pinCells])
  obtain ⟨w0, k, k1, k2, k3, -⟩ := h.fr.dep.kinds c hcn
  show wp (Nm.s_pk_axiom C _ _ _ _ _).1 _ _ _
  dsimp only [Nm.s_pk_axiom]
  refine wp_retS (wp_seqI (fun vs s' => vs = [nw c, I.N tn, lpp, nw xs.length, 4] ∧ s' = s) (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
  rintro vs s ⟨rfl, rfl⟩
  nrm
  refine wp_ev iq2 (wp_seqI (fun vs s' => vs = [nw c, I.N tn, lpp, nw xs.length, 4] ∧ s' = s) (wp_ite (fun q => absurd ?_ hnq) fun _ => wp_pure ⟨rfl, rfl⟩) ?_)
  · rw [hcv, ← iq3, nw_inj (by omega) (by have := h.nam.bd; omega) q]
  rintro vs s ⟨rfl, rfl⟩
  nrm
  refine wp_ev k1 (wp_ev k2 (wp_ite (fun q => ?_) fun _ => wp_throw (hE _ _)))
  have fresh : env.find? cv.name = none := by
    rw [hcv]
    cases e : env.find? (fs.atoms.name c) with
    | none => rfl
    | some ci => exact absurd q (k3.2 (by rw [e]; rfl))
  refine wp_seqS (wp_call ((ax_names_wp hA hE (s := s.dec) hw).imp (fun _ s1 h1 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))
  obtain ⟨m1, f1⟩ : s1.mem = s.mem ∧ s1.ffi = s.ffi := h1
  nrm
  unfold Fd
  rw [Nm.F_pk_hdr_syn hctx]
  refine wp_seqS (wp_call ((hdr_syn_wp hctx hA h.litK hE (s := s1.dec) (A := fs.atoms) (B := B) (env := env) (t := absN fs.atoms fs.nodes tn) (Lp := xs.map nw) (nn := nnm) (by show DropOk s1.ffi _; rw [f1]; exact h.drop)
    (by show FrS C s1.mem _ _ _; rw [m1]; exact h.fr) (by show Den C s1.mem _ _ _ _; rw [m1]; exact den0 tn ht) (by show LpA C s1.mem _ _ _; rw [m1]; exact hL)
    (by show NamC C s1.mem _ _; rw [m1]; exact h.nam) hlp).imp (fun _ s2 h2 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))
  obtain ⟨f2, p2', r2, hH1, hH2⟩ := h2
  have f2 : SameF s.ffi s2.ffi := by rw [← f1]; exact f2
  have p2c : ∀ q, Prs q → s2.mem q = s.mem q := fun q hq => by rw [← m1]; exact ChkStep.prs p2' hq
  have p2' : PStep s.mem s2.mem := by rw [← m1]; exact ChkStep.p p2'
  have hf2 := h.step f2 p2' r2
  nrm
  have hg : NM.tyB env (absN fs.atoms fs.nodes tn) = true := by
    obtain ⟨a1, a2, -, a4⟩ := hH2
    simp only [NM.tyB, Expr.looseBVarsBounded_iff.2 (Nat.le_of_eq a1), a2, a4, Bool.not_false, Bool.and_true]
  refine wp_seqS (wp_call ((sort_step_wp hcmp (hE 1) hXp (h.step (s' := s2.dec) f2 p2' r2) ht hg).imp (fun _ s3 h3 => wp_pure (show wp _ _ _ _ from ?_)) fun _ _ _ x => wp_throw x))
  obtain ⟨f3, m3, fs3, I3, ty3, b3, c3, S3, seg, e1, e2, e3, nr, bg, hT, sn, hF3⟩ := h3
  nrm
  have m3 : ∀ q, AreaG q → ¬ XoR q → s3.mem q = s2.mem q := m3
  have f3 : SameF s.ffi s3.ffi := f2.trans f3
  have so : ∀ q, AreaG q → ¬ XoR q → ¬ ChgP q → s3.mem q = s.mem q := fun q a b c => (m3 q a b).trans (by
    by_cases hq : Prs q
    · exact p2c q hq
    · exact p2'.same fun x => c ⟨x, hq⟩)
  have hty : cv.type = absN fs.atoms fs.nodes tn := by rw [hcv]
  have na : ∀ q, PinA q → ¬ ChgP q := fun q a x => by have := x.num; unfold PinA at a; omega
  have hP3 : PinC C s3.mem fs3.atoms fs3.nodes I3 nn nnm S3.nm := by
    rw [e2]
    exact hP.keep (fun q x => so q x.g.1 x.g.2 (na q x)) e3 (fun n hn => by have := (nr n hn).2; rw [e2] at this; exact this) e1 fun p ps q => by rw [sn]; exact q
  have hx3 := hF3.px hP3
  have lpq : ∀ q : W, 132070244352 ≤ q.toNat → q.toNat < 138512695296 → s3.mem q = s.mem q := fun q a b => so q (by unfold AreaG; omega) (fun x => by unfold XoR at x; omega) fun x => by have := x.num; omega
  have ids3 : IdA C s3.mem lpp (xs.map nw) := ⟨hL.ids.1, fun i hi => by
    have e := ad4_toNat (p := lpp) (i := i) (by have := hL.ids.1; omega)
    have hi' : i < xs.length := by rwa [List.length_map] at hi
    have := hL.al
    exact (ld32_congr (by omega) (lpq _ (by rw [align8_toNat]; omega) (by rw [align8_toNat]; omega))).trans (hL.ids.2 i hi)⟩
  have hR : PxRec C s3.mem fs3.atoms fs3.nodes nn cv c tn lpp (nw xs.length) (xs.map nw) :=
    ⟨hcn, by rw [e3, hcv], ids3, hL.len, by rw [hcv]; unfold nms at enm ⊢; rw [e3]; exact enm, ht, by rw [hty]; exact (nr tn ht).2⟩
  rw [← e1]
  refine wp_call ((std_wp (s := s3.dec) hx3 hR).imp (fun w s4 h4 => wp_popS ?_) fun _ _ _ x => wp_throw x)
  obtain ⟨m4, f4, g4⟩ := h4
  have m4 : s4.mem = s3.mem := m4
  have f4 : s4.ffi = s3.ffi := f4
  refine wp_seqI (fun vs s' => ∃ w, vs = [w, nw c, I3.N tn, lpp, nw xs.length, 4] ∧ Still s3 s' ∧ (w ≠ 0 → NM.AxOk env cv)) ?_ ?_
  · refine wp_ite (fun w0 => ?_) fun w0 => wp_pure ⟨w, rfl, ⟨m4, f4⟩, fun x => .inl (g4 x)⟩
    obtain ⟨vt, t1, t2⟩ := hx3.isName hR (a := 300647710912) (n := trustCompilerName) (by simp [pinCells])
    obtain ⟨vn, n1, n2⟩ := hx3.isName hR (a := 300647710936) (n := ofReduceNatName) (by simp [pinCells])
    obtain ⟨vb, b1, b2⟩ := hx3.isName hR (a := 300647710944) (n := ofReduceBoolName) (by simp [pinCells])
    refine wp_ev (a := vt) (by show ld64 C s4.mem _ = _; rw [m4]; exact t1) (wp_seqI (fun vs s' => ∃ w, vs = [w, nw c, I3.N tn, lpp, nw xs.length, 4] ∧ Still s3 s' ∧ (w ≠ 0 → NM.AxOk env cv)) (wp_ite (fun q => ?_) fun _ => wp_pure ⟨w, rfl, ⟨m4, f4⟩, fun x => .inl (g4 x)⟩) ?_)
    · refine wp_call ((trustc_wp (s := s4.dec) (env := env) (ns := fs3.nodes) (A := fs3.atoms) (I := I3) (nn := nn) (nnm := nnm) (nl := S3.nm) (cv := cv) (L := xs.map nw) (by show PxCtx C s4.mem _ _ _ _ _ _ _; rw [m4]; exact hx3) (by show PxRec C s4.mem _ _ _ _ _ _ _ _ _; rw [m4]; exact hR)).imp
        (fun w s5 ⟨m5, f5, g5⟩ => wp_pure ⟨w, rfl, ⟨m5.trans m4, f5.trans f4⟩, fun x => .inr (.inl ⟨t2 q, g5 x⟩)⟩) fun _ _ _ x => wp_throw x)
    rintro vs s5 ⟨w', rfl, ⟨m5, f5⟩, g5⟩
    nrm
    refine wp_ev (a := vn) (by show ld64 C s5.mem _ = _; rw [m5]; exact n1) (wp_ev (a := vb) (by show ld64 C s5.mem _ = _; rw [m5]; exact b1) (wp_ite (fun _ => wp_pure ⟨w', rfl, ⟨m5, f5⟩, g5⟩) fun q => ?_))
    have q : nw c = vn ∨ nw c = vb := by
      by_cases x : nw c = vn
      · exact .inl x
      · by_cases y : nw c = vb
        · exact .inr y
        · rw [ite_eq_right x, ite_eq_right y] at q; exact absurd rfl q
    refine wp_call ((ofred_wp (s := s5.dec) (env := env) (ns := fs3.nodes) (A := fs3.atoms) (I := I3) (nn := nn) (nnm := nnm) (nl := S3.nm) (cv := cv) (L := xs.map nw) (by show PxCtx C s5.mem _ _ _ _ _ _ _; rw [m5]; exact hx3) (by show PxRec C s5.mem _ _ _ _ _ _ _ _ _; rw [m5]; exact hR)
      fun v hv => by
        have hv : ld64 C s5.mem 300647710936 = some v := hv
        rw [m5, n1] at hv
        exact q.imp (fun x => x.trans (Option.some.inj hv)) b2).imp
        (fun w s6 ⟨m6, f6, g6⟩ => wp_pure ⟨w, rfl, ⟨m6.trans m5, f6.trans f5⟩, fun x => .inr (.inr ⟨q.imp n2 b2, g6 x⟩)⟩) fun _ _ _ x => wp_throw x)
  rintro vs s5 ⟨w', rfl, ⟨m5, f5⟩, g5⟩
  nrm
  have h5 : FInv hctx hA hX slot cmp B nnm env { S3 with fe := s5.mem } Lp Rl nn ty3 b3 s5 I3 fs3 fs3 [] c3 := hF3.step (by rw [f5]; exact .refl _) (by rw [m5]; exact fun _ _ _ _ => .inl rfl) (by rw [m5]; exact hF3.fr)
  have ab : ∀ n, n < nn → absN fs3.atoms fs.nodes n = absN fs.atoms fs.nodes n := fun n hn => by have := (nr n hn).2; rw [e2] at this; exact this
  refine wp_ite (fun _ => ?_) fun w1 => ?_
  · -- the tolerated axiom
    obtain ⟨vs, z1, z2⟩ := hx3.isName hR (a := 68719477536) (n := sorryAxName) (by simp [pinCells])
    refine wp_ev (a := vs) (by show ld64 C s5.mem _ = _; rw [m5]; exact z1) (wp_ite (fun _ => wp_throw (hE _ _)) fun q => wp_pure ⟨by rw [f5]; exact f3, fun q a b c _ _ _ => by rw [m5]; exact so q b a c, fs, fs3, seg, env, bg, by rw [hty]; exact hT,
      .inl ⟨rfl, z2 (Classical.byContradiction q)⟩, { S3 with fe := s5.mem }, Lp, ty3, b3, I3, fs3, c3, rfl, e2, e3, fun p ps q => by show S3.nm p ps; rw [sn]; exact q, ab, by rw [m5]; exact hP3, h5⟩)
  -- the constant is stored
  have hOk := g5 w1
  have hsp : NM.L2.special cv.name = false := by
    have := hOk.name
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e | e <;> rw [e] <;> decide
  have hG : NM.HeaderGuards env cv := NM.headerB_sound (header_of fresh hsp (by rw [hcv]; rw [enm] at hH1; exact hH1) (by rw [hcv]; rw [enm] at hH2; exact hH2))
  obtain ⟨cells5, hp5, -⟩ := h5.pre.far
  have hh5 : ∀ n, n < nn → (I3.N n).toNat < 2 ^ 32 := fun n q => by have := h5.hi n q; omega
  have hlen : xs.length < 2 ^ 28 := by
    have nd : Name.nodup (xs.map fs.atoms.name) = true := nodup_name (by rw [enm] at hH1; exact hH1)
    have := nodup_len nd hxs
    have := h.nam.bd
    omega
  have args : ArgsAt C s5.mem lpp (xs.map nw) := by
    refine ⟨hL.al, hL.ids.1, fun j x hj => ?_⟩
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have e : slot4 lpp j = ad4 lpp j := by unfold slot4 ad4 nw; bv_omega
    rw [e, m5, ids3.2 j hj', ← hj, List.getElem?_eq_getElem hj']
  refine wp_seqS (wp_call ((fe_inst_wp (c := c) (kd := 1) (fl := 0) (vl := 0) (s := s5.dec) hA hA.domL hX (hE 14) hp5.evm.lvl hp5.evm.nod hh5 h5.pre.wf h5.drop h5.room h5.cin hcn (by decide) (by decide) (by decide) ht args
    (fun x hx => by have := hxs' x hx; omega) hlen (by omega) (by omega)).imp (fun _ s6 ⟨f6, i, pl, k, n, a', hq⟩ => wp_pure (show wp _ _ _ _ from wp_pure ?_)) fun _ _ _ x => wp_throw x))
  have iB := hq.lt
  have r56 : (Stores.rowA i + 56).toNat = 94489280512 + 128 * i + 56 := rowA_add iB (k := 56) (by decide)
  obtain ⟨S2, Lp2, fs2, h10, h11, h12, h13, h14⟩ := h5.install (s' := s6) (i := i) (pl := pl) (k := k) (n := n) (tn := tn) (vn := 0) (vw := 0) (fl := 0) (rk := s6.mem (Stores.rowA i + 56)) (m1 := s6.mem) (a' := a') (ci := .axiomInfo cv) (rank := none) (reg := false) f6 hcn c00 hq
    (fun _ _ => rfl) (ld64_dom (gl _ (by omega) (by omega) (by omega))) (by decide) (by decide) hlen (by rw [e3, hcv]; rfl) fresh (NM.L2.special_lit hsp) trivial (envWF_axiom h.ct.wf hG.toHeaderG) ht (by show NR _ _ cv.type; rw [hty]; exact nr tn ht) (by show cv.levelParams = _; rw [hcv, e3])
    (fun e => absurd e (by simp [kindOf])) fun _ _ _ e => nomatch e
  have io : ∀ q : W, AreaG q → q.toNat ≠ 68719476848 → q.toNat ≠ 68719477984 → ¬ (98784247808 ≤ q.toNat ∧ q.toNat < 99321118720) → s6.mem q = s3.mem q := fun q q1 q3 q4 q5 => by
    rw [← m5]
    refine hq.out q q3 q4 q5 (fun x => ?_) fun x => ?_
    · have := (show LvA q from .inr (.inl x.ls)).num; unfold AreaG at q1; omega
    · unfold AreaG at q1; omega
  refine ⟨f3.trans (by rw [← f5]; exact f6), fun q a b c d e f => (io q b d e f).trans (so q b a c), fs, fs3, seg, _, bg, by rw [hty]; exact hT, .inr ⟨rfl, hG, hOk⟩, S2, Lp2, ty3, b3, I3, fs2, c3, rfl, h11.trans e2, h12.trans e3,
    fun p ps q => h13 p ps (by show S3.nm p ps; rw [sn]; exact q), fun n hn => by have := h14 n hn; rw [e2] at this; exact this.trans (ab n hn), ?_, h10⟩
  rw [h11]
  exact hP3.keep (fun q x => io q x.g.1 (by unfold PinA at x; omega) (by unfold PinA at x; omega) (by unfold PinA at x; omega)) h12 h14 rfl h13
end
end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.pk_axiom_wp
