import ConPanqueque.Lift.Trial.McTools

/-!
# Trial: a reference is read back

**`rb_succ`**: `m_rb`, from the functions that it calls below its clock.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (ld32_congr lo32_small slot4 slot4_shift slot4_succ ne_of_toNat slot4_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (State VRec FRec NEnt NRec VOK VR absV absN absF absNRow CtOK Atoms AtomOps LvlCmp Inv RCov CovF Met frMake trimGoI)
open NM (MRed Eqv Eqvs EqvD Reach clo uses CloW instFor nmask)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty ty1 : Gh} {b b1 b' kb : W} {s s1 s' : St σ} {I I1 : IdMap} {fs fs1 : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat}

theorem eqvs_of {env : ConLeche.Env} : ∀ {xs ys : List NM.Val}, xs.length = ys.length → (∀ (t : Nat) (x y : NM.Val), xs[t]? = some x → ys[t]? = some y → Eqv env x y) → Eqvs env xs ys
  | [], [], _, _ => .nil
  | x :: xs, y :: ys, h, k => .cons (k 0 x y rfl rfl) (eqvs_of (by simpa using h) fun t a b h1 h2 => k (t + 1) a b h1 h2)

theorem ValR.feqv {V V' : NM.Val} {x : W} {σm : MSt} (h : ValR V' x σm I fs) (e : FEqv fs V V') : ValR V x σm I fs := by
  obtain ⟨v, h1, h2, h3⟩ := h; exact ⟨v, h1, h2, e.trans h3⟩

theorem Rea.sub_arg {V H : NM.Val} {Ds : List NM.Val} (h : Rea v0 fs V) (e : V = .app H Ds) {j : Nat} {D : NM.Val} (hj : Ds[j]? = some D) : Rea v0 fs D := by
  subst e; exact h.arg (List.mem_of_getElem? hj)

/-- A literal's row. -/
theorem lit_val (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {x v : Nat} (hx : x < 2 ^ 32) (hr : fs.vals[v]? = some (.lit 2 x)) : absV fs v = .lit (.natVal x) := by
  obtain ⟨N0, off0, L0, nb, P, F, B, e0, c1, c2, c3⟩ := h.rep.2.2
  rw [h.wf.absV_eq hr]
  show NM.Val.lit (fs.atoms.lit 2 x) = _
  rw [c3.natV x hx]

/-- **A small number as a value.** -/
theorem lit_rb (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {x : Nat} (hx : x < 2 ^ 32) :
    wp (Nm.l_intern C 2 (nw x) 0 0) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (.lit (.natVal x)))) X s := by
  obtain ⟨N0, off0, L0, nb, P, F, B, e0, c1, c2, c3⟩ := h.pre.rep.2.2
  have hl : fs.atoms.litR 2 x := (c3.nat x).mpr hx
  refine (Lit.intern_lit_eng (k := 2) (x := x) H.env h.pre (by decide) hx hl).imp ?_ fun _ _ _ x => x
  rintro y s1 ⟨v, fs1, I1, ty1, ⟨h1, h2, h3, h4⟩, h5⟩
  have hm : MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty1 b s1 I1 fs1 := .eng h h5 (.move (Mv.intern (r := .lit 2 x) h.pre.wf h.pre.cok hl rfl (by intro q; exact nomatch q) h1))
  exact ⟨ty1, I1, fs1, hm, v, h2, h4, by rw [lit_val h5.pre hx h3]; exact .refl _ _⟩

/-- **A constant as a value.** -/
theorem const_rb (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {c ls : Nat} (hc : c < 2 ^ 27) (hls : ls < fs.atoms.nls) (hl : ls < 2 ^ 32) :
    wp (Nm.l_intern C 6 (nw c) (nw ls) 0) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (.const (fs.atoms.name c) (fs.atoms.lvls ls)))) X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h.pre
  refine (hp.evm.intern (s := s) hp.evc hp.top (r := .const c ls) (tag := 6) (a := nw c) (c := nw ls) (k := 0) (vd := 0) ⟨hc, hl⟩ rfl
    ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), fun q => absurd q (by decide), fun _ _ => rfl⟩).imp ?_ fun _ _ _ x => x
  intro y s1 hr
  obtain ⟨v, fs1, I1, ty1, ⟨h1, h2, h3⟩, h5⟩ := Res.eng H.env hCo hJ hp.evc hp.top hp.evm.far hT hr (by
    rintro v fs' I' ⟨q1, -, -⟩
    obtain ⟨g, -, -⟩ := NM.L2.constG hp.wf hp.cok hls q1
    exact ⟨g.le, g.wf, g.cok, by rw [NM.L2.internV_c q1]⟩)
  obtain ⟨-, g2, g3⟩ := NM.L2.constG hp.wf hp.cok hls h1
  exact ⟨ty1, I1, fs1, .eng h h5 (.move (Mv.intern (r := .const c ls) hp.wf hp.cok hls rfl (by intro q; exact nomatch q) h1)), v, g2, h2, by rw [g3]; exact .refl _ _⟩

/-- **`mk_app`** on values that mean the head and the arguments. -/
theorem app_rb (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {f : Nat} {P : List Nat} {p : W} {F : NM.Val} {Ds : List NM.Val} (hf : VOK fs f)
    (hF : FEqv fs F (absV fs f)) (hl : P.length = Ds.length) (hP : ∀ (t x : Nat) (D : NM.Val), P[t]? = some x → Ds[t]? = some D → VOK fs x ∧ FEqv fs D (absV fs x))
    (ha : ArgsAt C s.mem p (P.map I.V)) (hp : SSBn ≤ p.toNat) :
    wp (Nm.l_mk_app C (I.V f) p (BitVec.ofNat 64 P.length)) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR (.app F Ds))) X s := by
  have hv : ∀ x ∈ P, VOK fs x := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hP t _ _ (List.getElem?_eq_getElem ht) (List.getElem?_eq_getElem (by omega))).1
  refine (mk_app_eng H.env h.pre hf hv ha hp).imp ?_ fun _ _ _ x => x
  rintro y s1 ⟨v, fs1, I1, ty1, ⟨h1, h2, h3⟩, h5⟩
  obtain ⟨g1, g2, -, -, g5⟩ := NM.L2.mkApp2_spec h.pre.wf hf hv h1
  have hc := NM.L2.mkApp2_c h1
  have ha' := NM.L2.mkApp2_atoms h1
  refine ⟨ty1, I1, fs1, .eng h h5 (.move (Mv.plain g1 g2 (h.pre.cok.mono h.pre.wf g1 hc) (fun q => by rw [ha']; exact q) (by rw [hc]) (by rw [hc]) (NM.L2.mkApp2_plain h1))), v, h2, h3, ?_⟩
  rw [g5]
  intro env q
  have q0 := q.back (.of_le g1)
  refine (NM.Eqv.app (hF env q0) (eqvs_of (by rw [List.length_map]; exact hl.symm) fun t D y a1 a2 => ?_)).trans (NM.eqv_mkApp _ _)
  rw [List.getElem?_map] at a2
  obtain ⟨x, a3, rfl⟩ := Option.map_eq_some_iff.mp a2
  exact (hP t x D a3 a1).2 env q0

/-- **The value goes into the cell**, if its kind is still what it was. -/
theorem rb_keep (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {i z v : Nat} {V : NM.Val} (hi29 : i < 2 ^ 29) (hi : ty.pool.ms.at_ i = some ⟨.cell V, z⟩)
    (hv : VOK fs v) (he : FEqv fs V (absV fs v)) {k : W} (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4) {x0 x1 x5 : W} :
    wp (PM.ev (fun s => ld32 C s.mem (MA i 0)) fun w => (if w = k then PM.upd (fun m => st32 C m (MA i 0 + 12) (I.V v)) (PM.pure (SR.norm [x0, x1, k, I.V v, MA i 0, x5]))
        else PM.pure (SR.norm [x0, x1, k, I.V v, MA i 0, x5])).seqS fun x => PM.pure (SR.retv (x.getD 3 0)))
      (retQ (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR V))) X s := by
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.open H.ma
  have hi' := hle _ _ hi
  obtain ⟨ho, r1, r2, r3⟩ := hW.at hi'
  have hhi := hW.hi
  have r2 : 0 < z := r2
  have r3 : i + z ≤ mp := r3
  have done : MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR V) (I.V v) s := ⟨_, I, fs, h.refl b, v, hv, rfl, he⟩
  have hw : ∃ w, ld32 C s.mem (MA i 0) = some w ∧ 4 ≤ 2 * z := by
    rcases ho with ⟨hz, h⟩ | h
    · obtain ⟨k1, x, y, r1, n, ii, l, a0, -⟩ := h; exact ⟨_, a0, by omega⟩
    · obtain ⟨c, ls, r1, as, Ds, a0, -, -, -, -, -, -, -, -, a9, -⟩ := h; exact ⟨_, a0, by omega⟩
  obtain ⟨w, w1, w2⟩ := hw
  refine wp_ev (by exact w1) (wp_seqS (wp_ite (fun q => ?_) fun _ => wp_pure (wp_pure done)))
  subst q
  obtain ⟨m', g1, g2, g3, g4⟩ := st32_obj (C := C) H.dom (m := s.mem) (i := i) (k := 3) (z := z) hi29 (by omega) (by omega) (I.V v)
  refine wp_upd (by rw [MA12 hi29]; exact g1) (wp_pure (wp_pure ?_))
  have hlt : (I.V v).toNat < 2 ^ 32 := by have := h.pre.vlt hv; omega
  rw [lo32_small hlt] at g2
  exact ⟨_, I, fs, h.poke H.env H.ma hle hW hmp hi' rfl g4 (ho.setVal r2 w1 hk g2 (fun j hj hne => g3 j hj hne) (.inr ⟨v, hv, rfl, he⟩)), v, hv, rfl, he⟩

/-- The kind of a cell, as the tests see it. -/
theorem kind_and {k : W} : ((k = 3 ∨ k = 7) → k &&& 3 = 3 ∧ k ≠ 5) ∧ ((k = 0 ∨ k = 1 ∨ k = 4) → k &&& 3 ≠ 3 ∧ k ≠ 5 ∧ k ≠ 2) := by
  constructor
  · rintro (rfl | rfl) <;> decide
  · rintro (rfl | rfl | rfl) <;> decide

theorem rb_succ (H : McE C X hctx hD hX slot S Lp Rl T nn) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) : RbAt (lvlSvc hctx hD hX slot S) T Sx nn (N + 1) := by
  intro v0 ty b s I fs r V h hr hrea
  have hN : s.clock ≤ N := Nat.lt_succ_iff.mp h.clk
  have hwf := h.wf
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.pre.open H.ma
  have hpin : ∀ s1 : St σ, s1.mem = s.mem → s1.ffi = s.ffi → MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs (ty.mpin ⟨σm, true⟩) b s1 I fs := fun s1 e1 e2 =>
    h.pre.pin H.env H.ma hle hW hmp e1 e2
  unfold Nm.l_m_rb
  show wp (Nm.s_m_rb C _).1 _ _ _
  dsimp only [Nm.s_m_rb]
  have hsh : ∀ x : W, (x >>> (31 : Nat) = 0 ↔ x.toNat < 2 ^ 31) := fun x => by
    have q : (x >>> (31 : Nat)).toNat = x.toNat / 2 ^ 31 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    constructor
    · intro e; rw [e, show (0 : W).toNat = 0 from rfl] at q; omega
    · intro e; exact BitVec.eq_of_toNat_eq (by rw [q, show (0 : W).toNat = 0 from rfl]; omega)
  cases hr with
  | lit h1 h2 =>
    refine wp_ite (fun q => absurd ((hsh _).mp q) (by omega)) fun _ => wp_retS (wp_call ?_)
    have e : r &&& 2147483647 = nw (r.toNat - 2 ^ 31) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (2147483647 : W).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega)]; omega
    rw [e]
    exact (lit_rb (s := s.dec) H h.pre.dec (by omega)).imp (fun _ _ q => wp_pure q) fun _ _ _ x => wp_throw x
  | @val v hv hx =>
    subst hx
    refine wp_ite (fun _ => wp_ite (fun _ => wp_pure ⟨_, I, fs, h.pre.refl b, v, hv, rfl, .refl _ _⟩) fun q => absurd (show (I.V v).toNat < (268435456 : W).toNat from (h.pre.pre.v28 hv).2) q) fun q => absurd ((hsh _).mpr (by have := h.pre.pre.v28 hv; omega)) q
  | @cell i _ z hi hx hσ =>
    subst hx
    have ci := cref_toNat (i := i) (by omega)
    have hσ0 := hσ
    have hσ := hle _ _ hσ
    obtain ⟨hob, r1, r2, r3⟩ := hW.at hσ
    have r2 : 0 < z := r2
    have r3 : i + z ≤ mp := r3
    have hhi := hW.hi
    refine wp_ite (fun _ => ?_) fun q => absurd ((hsh _).mpr (by omega)) q
    refine wp_ite (fun q => absurd (show (cref i).toNat < (268435456 : W).toNat from q) (by rw [ci, show (268435456 : W).toNat = 268435456 from rfl]; omega)) fun _ => ?_
    rw [madr hi, MA4 hi, MA8 hi, MA12 hi]
    have h0 := hpin s.dec rfl rfl
    rcases hob with ⟨rfl, k, x, y, r0, n, ii, l, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ | ⟨c, ls, r0, as, Ds, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3⟩
    · -- a closure
      refine wp_ev (by exact a3) (wp_ev (by exact a0) (wp_ev (by exact a1) (wp_ev (by exact a2) (wp_retS (wp_seqS ?_)))))
      have hcl : CloR (ty.mpin ⟨σm, true⟩).pool.ms.at_ I fs x y V := ⟨n, ii, l, a4, a5, a6, a7⟩
      have hclose : ∀ (hc : s.dec.clock < N), wp (Nm.l_m_close C x y) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b (ty.mpin ⟨σm, true⟩) s.dec I fs b (ValR V)) X s.dec := fun hc =>
        M.close v0 _ b s.dec I fs x y V ⟨hc, h0.pre, h.v0⟩ hcl hrea
      rcases a8 with ⟨hk, -⟩ | ⟨rfl, hr5⟩ | ⟨hk, hr0⟩
      · -- evaluated: the closure is read back
        obtain ⟨k1, k2⟩ := kind_and.1 hk
        refine wp_ite (fun q => absurd q k2) fun _ => wp_pure (wp_seqS (wp_ite (fun _ => wp_seqS ?_) fun q => absurd k1 q))
        show wp ((Fd C Nm.prog _ [x, y]).call _ _) _ _ _
        rw [Fd_mclose hctx]
        exact wp_callC hN hclose fun w s1 _ hw => wp_pure (wp_pure (MRes.after h0 (Nat.le_refl _) hw))
      · -- it stands for another reference
        refine wp_ite (fun _ => wp_seqS ?_) fun q => absurd rfl q
        rw [Fd_mrb hctx]
        exact wp_callC hN (fun hc => M.rb v0 _ b s.dec I fs r0 V ⟨hc, h0.pre, h.v0⟩ hr5 hrea) fun w s1 _ hw => wp_pure (wp_pure (MRes.after h0 (Nat.le_refl _) hw))
      · obtain ⟨k1, k2, k3⟩ := kind_and.2 hk
        refine wp_ite (fun q => absurd q k2) fun _ => wp_pure (wp_seqS (wp_ite (fun q => absurd q k1) fun _ => wp_pure ?_))
        show wp (if r0 = 0 then _ else _) _ _ _
        refine wp_ite (fun q => ?_) fun q => ?_
        · refine wp_seqS (wp_ite (fun _ => ?_) fun q => absurd k3 q)
          show wp ((Fd C Nm.prog _ [x, y]).call _ _) _ _ _
          rw [Fd_mclose hctx]
          refine wp_callC hN hclose fun w s1 _ hw => wp_pure ?_
          obtain ⟨ty1, I1, fs1, hm, v, hv, rfl, he⟩ := hw
          refine (rb_keep (Sx := Sx) (v0 := v0) H hm.pre (z := 2) hi (hm.pm _ _ hσ) hv he (by rcases hk with q | q | q <;> simp [q])).imp ?_ fun _ _ _ x => x
          intro r s2 hr
          rcases r with vs | vs | vs | r
          · exact hr
          · exact hr
          · exact hr
          · exact MRes.after (h0.trans hm (Nat.le_refl _)) (Nat.le_refl _) hr
        · rcases hr0 with e | ⟨v, hv, e, he⟩
          · exact absurd e q
          · exact wp_pure ⟨_, I, fs, h.pre.refl b, v, hv, e, he⟩
    · -- a constant and its arguments
      refine wp_ev (by exact a3) (wp_ev (by exact a0) (wp_ev (by exact a1) (wp_ev (by exact a2) (wp_retS (wp_seqS (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure (wp_seqS (wp_ite
        (fun q => absurd (show (2 : W) &&& 3 = 3 from q) (by decide)) fun _ => wp_pure ?_))))))))
      show wp (if r0 = 0 then _ else _) _ _ _
      refine wp_ite (fun _ => ?_) fun q => ?_
      rotate_left
      · rcases b3 with e | ⟨v, hv, e, he⟩
        · exact absurd e q
        · exact wp_pure ⟨_, I, fs, h.pre.refl b, v, hv, e, he⟩
      refine wp_seqS (wp_ite (fun q => absurd rfl q) fun _ => ?_)
      refine wp_ev (a := nw as.length) (by show ld32 C s.mem (MA i 0 + 16) = _; rw [MA16 hi]; exact a4) (wp_popS (wp_seqS ?_))
      refine wp_callC hN (fun _ => const_rb (Sx := Sx) (v0 := v0) (s := s.dec) H h0.pre a6 a7 a8) fun w s1 hc1 hw => ?_
      obtain ⟨ty1, I1, fs1, hm, f, hf, rfl, he⟩ := hw
      refine wp_pure ?_
      have hm0 := h0.trans hm (Nat.le_refl _)
      -- the end: the application into the cell, if the kind is still 2
      have fin : ∀ {s2 : St σ} {x0 x1 x5 : W}, MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR V) x5 s2 →
          wp ((PM.ev (fun s => ld32 C s.mem (MA i 0)) fun w => (if w = 2 then PM.upd (fun m => st32 C m (MA i 0 + 12) x5) (PM.pure (SR.norm [x0, x1, 2, x5, MA i 0, cref i]))
            else PM.pure (SR.norm [x0, x1, 2, x5, MA i 0, cref i])).seqS fun x => PM.pure (SR.retv (x.getD 3 0))))
            (retQ (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s I fs b (ValR V))) X s2 := by
        rintro s2 x0 x1 x5 ⟨ty2, I2, fs2, hm2, v, hv, rfl, he⟩
        refine (rb_keep (Sx := Sx) (v0 := v0) H hm2.pre (z := z) hi (hm2.pm _ _ hσ0) hv he (by simp)).imp ?_ fun _ _ _ x => x
        intro r s3 hr
        rcases r with vs | vs | vs | r
        · exact hr
        · exact hr
        · exact hr
        · exact MRes.after hm2 (Nat.le_refl _) hr
      have hlen : as.length = Ds.length := b1.1
      refine wp_ite (fun q => ?_) fun q => ?_
      · -- no arguments
        have q0 : as.length = 0 := by
          have := congrArg BitVec.toNat (show nw as.length = 0 from q)
          rw [nw_toNat (by omega)] at this; exact this
        have q1 : Ds = [] := List.length_eq_zero_iff.mp (by omega)
        refine wp_pure (fin ⟨ty1, I1, fs1, hm0, f, hf, rfl, ?_⟩)
        rw [b2, q1]
        exact FEqv.trans (fun env _ => NM.eqv_mkApp _ []) he
      have hn29 : as.length < 2 ^ 30 := by omega
      have ho := hm0.pre.pre.ss
      have ht := hm0.pre.pre.top
      have eS : SSE = 148176367616 := rfl
      have eB : SSBn = 143881404416 := rfl
      have hfit : b.toNat + 4 * as.length < 2 ^ 64 := by have := ht.hi; omega
      have hsn := slot4_toNat (b := b) (j := as.length) (n := as.length) hfit (Nat.le_refl _)
      refine wp_ev (by exact ho.1) (wp_ite (fun _ => wp_throw (hX _)) fun hg => wp_st64 ho.2 (wp_popS (wp_seqS ?_)))
      have hg' : (slot4 b as.length).toNat ≤ SSE := by
        have : ¬ (148176367616 : W) < b + nw as.length <<< (2 : Nat) := hg
        rw [slot4_nw, BitVec.lt_def, show (148176367616 : W).toNat = 148176367616 from rfl] at this; omega
      have ht' : TopOK (slot4 b as.length) := ⟨by have := ht.lo; omega, by omega, by have := ht.al; omega⟩
      obtain ⟨hs1, -⟩ := hm0.pre.top (Sx := Sx) (v0 := v0) (kb := b) (s' := { s1 with mem := upd1 s1.mem GSS (slot4 b as.length) }) H.env ht' rfl rfl
      have hm1 := hm0.trans hs1 (Nat.le_refl _)
      refine wp_while (fun vs s2 => ∃ (j : Nat) (P : List Nat) (ty2 : Gh) (I2 : IdMap) (fs2 : State), vs = [nw j, b, nw as.length, nw ls, nw c, 2, I2.V f, MA i 0, cref i] ∧ j ≤ as.length ∧ P.length = j ∧
        s2.clock ≤ N ∧ MStep (lvlSvc hctx hD hX slot S) T Sx nn v0 b ty s.mem s.ffi I fs ty2 (slot4 b as.length) s2 I2 fs2 ∧ VOK fs2 f ∧
        FEqv fs2 (.const (fs.atoms.name c) (fs.atoms.lvls ls)) (absV fs2 f) ∧ (∀ (t x : Nat) (D : NM.Val), P[t]? = some x → Ds[t]? = some D → VOK fs2 x ∧ FEqv fs2 D (absV fs2 x)) ∧
        ArgsAt C s2.mem b (P.map I2.V)) ?_ ⟨0, [], ty1, I1, fs1, rfl, Nat.zero_le _, rfl, hc1, by have e : b + nw as.length <<< (2 : Nat) = slot4 b as.length := slot4_nw; exact e ▸ hm1, hf, he,
          fun t x D q _ => by simp at q, ⟨ht.al, by show _ + 4 * 0 < _; omega, fun j x q => by simp at q⟩⟩
      rintro vs s2 ⟨j, P, ty2, I2, fs2, rfl, hj, hPl, hc2, hm2, hf2, he2, hP, hA⟩
      refine ⟨if nw j < nw as.length then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
      · -- the end of the loop
        have q : ¬ nw j < nw as.length := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
        rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
        obtain rfl : j = as.length := by omega
        have ho2 := hm2.pre.pre.ss
        refine wp_st64 ho2.2 (wp_call ?_)
        obtain ⟨hs3, k3⟩ := hm2.pre.top (Sx := Sx) (v0 := v0) (kb := b) (s' := ({ s2 with mem := upd1 s2.mem GSS b } : St σ).dec) H.env ht rfl rfl
        have hA3 : ArgsAt C (upd1 s2.mem GSS b) b (P.map I2.V) := hA.congr fun a a1 a2 _ => k3 a a1 (by have := ht.lo; omega)
        have hr := app_rb (Sx := Sx) (v0 := v0) H hs3.pre (P := P) (Ds := Ds) hf2 he2 (by omega) hP hA3 ht.lo
        rw [show BitVec.ofNat 64 P.length = nw as.length by rw [hPl]; rfl] at hr
        refine hr.imp ?_ fun _ _ _ x => wp_throw x
        intro w s4 hw
        have hw' := MRes.after (hm2.trans hs3 (Nat.le_refl _)) (Nat.le_refl _) hw
        rw [← b2] at hw'
        exact wp_pure (fin hw')
      · have q : nw j < nw as.length := by by_cases c : nw j < nw as.length; · exact c
                                           · rw [ite_eq_right c] at q; exact absurd rfl q
        rw [BitVec.lt_def, nw_toNat (by omega), nw_toNat (by omega)] at q
        -- the object as it is now
        obtain ⟨σ2, mp2, ep2, sh2, hle2, hW2, hmp2⟩ := hm2.pre.open H.ma
        have hσ2 := hle2 _ _ (hm2.pm _ _ hσ0)
        obtain ⟨hob2, -, -, r32⟩ := hW2.at hσ2
        rcases hob2 with ⟨hz2, -⟩ | ⟨c', ls', r', as', Ds', -, -, -, -, -, t5, -, -, -, -, t1, t2, -⟩
        · have hz2 : z = 2 := hz2
          omega
        have hDs : Ds' = Ds := by rw [b2] at t2; injection t2 with _ q; exact q.symm
        subst hDs
        have hl' : as'.length = Ds'.length := t1.1
        have hj1 : as'[j]? = some as'[j] := List.getElem?_eq_getElem (by omega)
        have hj2 : Ds'[j]? = some Ds'[j] := List.getElem?_eq_getElem (by omega)
        refine wp_ev (a := as'[j]) (by show ld32 C s2.mem (MA i 0 + 20 + nw j <<< (2 : Nat)) = _; rw [MA20 hi, MA_idx (by omega)]; exact t5 j _ hj1) ?_
        rw [Fd_mrb hctx]
        have hp2 := hm2.pre.pin (Sx := Sx) (v0 := v0) (s' := s2.dec.dec) H.env H.ma hle2 hW2 hmp2 rfl rfl
        have hm3 := hm2.trans hp2 (by omega)
        refine wp_callC (Nat.le_trans (Nat.sub_le _ _) hc2) (fun hc => M.rb v0 _ _ s2.dec.dec I2 fs2 as'[j] Ds'[j] ⟨hc, hp2.pre, hm2.vok h.v0⟩ (t1.2 j _ _ hj1 hj2)
          ((hm2.rea hwf h.v0 hrea).sub_arg b2 hj2)) fun w s4 hc4 hw => ?_
        obtain ⟨ty4, I4, fs4, hm4, v, hv, rfl, hve⟩ := hw
        have hsj := slot4_toNat (b := b) (j := j) (n := as.length) hfit hj
        obtain ⟨m', g1, g2, g3, -, g5⟩ := hm4.pre.push (Sx := Sx) (v0 := v0) (kb := b) (a := slot4 b j) H.env (by have := ht.al; omega) (by have := ht.lo; omega) (by omega) (by omega) (I4.V v)
        refine wp_upd (by show st32 C s4.mem (b + nw j <<< (2 : Nat)) _ = _; rw [slot4_nw]; exact g1) (wp_pure ?_)
        have hm5 := (hm3.trans hm4 (by omega)).trans (g5 { s4 with mem := m' } rfl rfl) (Nat.le_refl _)
        have hl4 := hp2.later.trans hm4.later
        have hm24 := hp2.trans hm4 (Nat.le_refl _)
        have eV : ∀ x, VOK fs2 x → I4.V x = I2.V x := fun x hx => hm24.ext.V x hx.2
        refine ⟨j + 1, P ++ [v], ty4, I4, fs4, ?_, q, by rw [List.length_append, List.length_singleton, hPl], hc4, hm5, hm24.vok hf2, ?_, ?_, ?_⟩
        · show [nw j + 1, b, _, _, _, _, I2.V f, _, _] = _
          rw [eV f hf2, show nw j + 1 = nw (j + 1) from (BitVec.ofNat_add _ _).symm]
        · rw [hm24.later.absV hm2.pre.pre.wf hf2.2]; exact hm24.feqv he2
        · intro t x D a1 a2
          by_cases ht : t < P.length
          · rw [List.getElem?_append_left ht] at a1
            obtain ⟨k1, k2⟩ := hP t x D a1 a2
            exact ⟨hm24.vok k1, by rw [hm24.later.absV hm2.pre.pre.wf k1.2]; exact hm24.feqv k2⟩
          · have hj' := (List.getElem?_eq_some_iff.mp a1).1
            rw [List.length_append, List.length_singleton] at hj'
            obtain rfl : t = P.length := by omega
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at a1
            obtain rfl : v = x := Option.some.inj a1
            rw [hPl, hj2] at a2
            obtain rfl := Option.some.inj a2
            exact ⟨hv, hve⟩
        · have hA4 : ArgsAt C s4.mem b (P.map I4.V) := by
            have := argsAt_keep hA hm24.keep ht.lo (by rw [List.length_map]; omega)
            rwa [show P.map I4.V = P.map I2.V from List.map_congr_left fun x hx => ?_]
            obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
            exact eV _ (hP t _ _ (List.getElem?_eq_getElem ht) (List.getElem?_eq_getElem (by omega))).1
          rw [List.map_append]
          have hvl := (hm4.pre.pre.v28 hv).2
          rw [lo32_small (by omega)] at g2
          refine argsAt_push hA4 (by rw [List.length_map]; omega) (by rw [List.length_map, hPl]; exact g2) fun c a1 a2 => g3 c a1 (by rw [List.length_map, hPl] at a2; exact a2)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.rb_succ
