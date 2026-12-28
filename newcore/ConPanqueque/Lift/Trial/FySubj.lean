import ConPanqueque.Lift.Trial.FyOps

/-!
# Trial: the origin of a subject's type is read back

**`og_of_subject_wp`**: the 16 bytes of the walk hold the origin that the model's memo has for the subject.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State VOK VRec T2 Pend2 TKey Tabs setT nodeRow SigOK)

variable {σ : Type}

/-- **`p` is the type and the origin of the subject `v`**, where the program looks for the origin. -/
inductive SubjP (fs : State) (v : Nat) (p : T2 × Pend2) : Prop
  | none (h : p.2 = Option.none) (r : VRec) (hr : fs.vals[v]? = some r) (h1 : r.kind ≠ 7) (h2 : ∀ n f, r = .thunk n f → ∀ a b c, nodeRow fs n ≠ some (.app a b c))
  | app (h : Nat) (as : List Nat) (hr : fs.vals[v]? = some (.app h as)) (ha : NM.assoc (.val v) fs.c.t.tyf = some p)
  | thunk (n f0 f a b c : Nat) (hr : fs.vals[v]? = some (.thunk n f0)) (hn : nodeRow fs n = some (.app a b c)) (ht : TrimAt fs n f0 f) (ha : NM.assoc (.node n f) fs.c.t.tyf = some p)

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- The tag of an application node. -/
theorem EPre.appTag {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n : Nat} {e : NM.L2.NEnt} (hn : fs.nodes[n]? = some e) (ha : e.row.isAL = true) :
    ∃ t, ld8 C s.mem (I.N n <<< (4 : Nat) + 12) = some t ∧ (t = 4 ↔ ∃ a b c, e.row = .app a b c) := by
  have q := h.nrow hn
  cases hr : e.row with
  | app a b c => rw [hr] at q; exact ⟨4, q.1, fun _ => ⟨a, b, c, rfl⟩, fun _ => rfl⟩
  | letE a b c => rw [hr] at q; exact ⟨7, q.1, fun c => absurd c (by decide), fun ⟨_, _, _, c⟩ => nomatch c⟩
  | _ => rw [hr] at ha; cases ha

/-- **`og_of_subject`.** -/
theorem og_of_subject_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C T) (hF : ∀ e, LspFree (T e)) {c : Lsp}
    (h : EPre (lvlSvc hctx hD hX slot S) ((T []).withLsp c) nn ty b s I fs) {v : Nat} (hv : VOK fs v) {p : T2 × Pend2} (hp : SubjP fs v p) (htr : TyR I fs p.1) {og : W} (ho : OgOK og b)
    (hz : ld32 C s.mem og = some 0) :
    wp (Nm.l_og_of_subject C (I.V v) (tyW I p.1) og) (fun _ s' => ∃ I' ty' c', c.Le c' ∧ OgAt C s'.mem I' fs c'.n og p.1 p.2 ∧
      OMid (lvlSvc hctx hD hX slot S) ((T []).withLsp c') nn ty og b s.mem s.ffi I fs ty' s' I' fs) X s := by
  have hXe := h.evc.hX
  have o1 := ho.al; have o2 := ho.lo; have o3 := ho.hi; have o4 := h.top.hi
  have osb : SSBn = 143881404416 := rfl
  have ose : SSE = 148176367616 := rfl
  have fin : ∀ (s' : St σ) (I' : IdMap) (ty' : Gh), EStep (lvlSvc hctx hD hX slot S) ((T []).withLsp c) nn ty b s.mem s.ffi I fs ty' s' I' fs → p.2 = none →
      ∃ I' ty' c', c.Le c' ∧ OgAt C s'.mem I' fs c'.n og p.1 p.2 ∧ OMid (lvlSvc hctx hD hX slot S) ((T []).withLsp c') nn ty og b s.mem s.ffi I fs ty' s' I' fs := fun s' I' ty' st hn =>
    ⟨I', ty', c, .refl _, by rw [hn]; exact (st.keep og o2 o1 (by omega)).trans hz, (OMid.refl h ho).step ho st⟩
  show wp (Nm.s_og_of_subject C _ _ _).1 _ _ _
  dsimp only [Nm.s_og_of_subject]
  obtain ⟨r, t, hr, q0, -, q9, q7, -, -⟩ := h.tag hv
  refine wp_ev (a := t) (by exact q0) (wp_retS (wp_seqI (fun vs s1 => ∃ k I1 ty1, vs = [fkW I1 k, t, I.V v, tyW I p.1, og] ∧ FkOK fs k ∧ AppK fs k ∧ NM.assoc k fs.c.t.tyf = some p ∧
    (∀ u, k = .val u → u = v) ∧ EStep (lvlSvc hctx hD hX slot S) ((T []).withLsp c) nn ty b s.mem s.ffi I fs ty1 s1 I1 fs) ?_ ?_))
  · refine wp_ite (fun c1 => ?_) fun c1 => ?_
    · have hk := q9.mp c1
      obtain ⟨n, f0, rfl⟩ : ∃ n f0, r = .thunk n f0 := by cases r <;> first | exact ⟨_, _, rfl⟩ | cases hk
      obtain ⟨r1, r2, -⟩ := h.vrow hv.1 hr (t := 13) (a := I.N n) (a' := I.F f0) (k := 0) rfl
      obtain ⟨⟨e, he, hal⟩, fr0, hfr0, -⟩ := h.wf.rows v _ hr
      obtain ⟨tg, r3, r4⟩ := h.appTag he hal
      have hrow : nodeRow fs n = some e.row := by unfold nodeRow; rw [he]; rfl
      refine wp_ev (a := I.N n) (by exact r1) (wp_ev (a := tg) (by exact r3) (wp_ite (fun c2 => ?_) fun c2 => ?_))
      · refine wp_pure (fin s I ty (.refl h) ?_)
        cases hp with
        | none h1 => exact h1
        | app h' as hr' => rw [hr] at hr'; cases hr'
        | thunk n' f0' f a b' c' hr' hn' =>
          rw [hr] at hr'; cases hr'
          exact absurd (r4.mpr ⟨a, b', c', Option.some.inj (hrow.symm.trans hn')⟩) c2
      · have c2 : tg = 4 := Decidable.byContradiction c2
        obtain ⟨a, b', c', ea⟩ := r4.mp c2
        have hnn : n < nn := by obtain ⟨cells, hq, -⟩ := h.far; rw [← hq.evm.nod.sz]; exact NM.L2.lt_of_get he
        cases hp with
        | none h1 r' hr' h3 h4 => rw [hr] at hr'; cases hr'; exact absurd (hrow.trans (congrArg some ea)) (h4 n f0 rfl a b' c')
        | app h' as hr' => rw [hr] at hr'; cases hr'
        | thunk n' f0' f a1 b1 c1' hr' hn' ht ha =>
          rw [hr] at hr'; cases hr'
          refine wp_ev (a := I.F f0) (by exact r2) (wp_popS (wp_call ((fr_for_eng (s := s.dec) hV h.dec hfr0 hnn).imp ?_ fun _ _ _ q => wp_throw q)))
          rintro w s1 ⟨g, fs1, I1, ty1, ⟨⟨e1, -⟩, rfl⟩, st1⟩
          rw [ht.frFor h.wf] at e1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e1)
          have hf : f < fs.frames.size := by obtain ⟨_, _, -, -, q⟩ := ht; exact NM.L2.lt_of_get q
          exact wp_pure ⟨.node n f, I1, ty1, by rw [fkW, st1.ext.N]; rfl, ⟨NM.L2.lt_of_get he, hf⟩, ⟨a1, b1, c1', hn'⟩, ha, (fun u hu => nomatch hu), st1⟩
    · refine wp_ite (fun c2 => wp_pure (fin s I ty (.refl h) ?_)) fun c2 => ?_
      · cases hp with
        | none h1 => exact h1
        | app h' as hr' => rw [hr] at hr'; cases hr'; exact absurd (q7.mpr rfl) c2
        | thunk n' f0' f a b' c' hr' => rw [hr] at hr'; cases hr'; exact absurd (q9.mpr rfl) c1
      · have hk := q7.mp (Decidable.byContradiction c2)
        cases hp with
        | none h1 r' hr' h3 => rw [hr] at hr'; cases hr'; exact absurd hk h3
        | thunk n' f0' f a b' c' hr' => rw [hr] at hr'; cases hr'; exact absurd (q9.mpr rfl) c1
        | app h' as hr' ha =>
          exact wp_pure ⟨.val v, I, ty, rfl, ⟨hv, fun r' q => by rw [hr'] at q; cases q; rfl⟩, ⟨h', as, hr'⟩, ha, fun u hu => by cases hu; rfl, .refl h⟩
  rintro vs s1 ⟨k, I1, ty1, rfl, hk, hA, ha, hkv, st1⟩
  have h1 := st1.pre
  have hR := hT.get h1.tab.1
  have hls := h1.tab.2
  have hlt := hls.lt
  obtain ⟨M, cr, cq, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hR.org
  have hrec := a8 k p ha
  obtain ⟨tr1, tw1⟩ := htr.up st1.ext st1.le
  refine wp_call ((T64.tab_get_wp (d := nTYO.d) (p := nTYO.p) (cap := 26) (s := s1.dec) (layTYO hD) a1 (h1.fk_ne hk)).imp ?_ fun _ _ _ q => wp_throw q)
  rintro w s2 ⟨rfl, e1, e2⟩
  have e1 : s2.mem = s1.mem := e1
  have e2 : s2.ffi = s1.ffi := e2
  have st2 := st1.at e1 e2
  obtain ⟨t0, pd⟩ := p
  cases pd with
  | none => exact wp_ite (fun _ => wp_pure (fin s2 I1 ty1 st2 rfl)) fun q => absurd hrec q
  | some pd =>
  obtain ⟨n0, f0, τ⟩ := pd
  obtain ⟨r, off, b1, b2, b3, r0, r1, r2, b4, b5⟩ := hrec
  obtain ⟨-, -, hpd⟩ := hR.kok _ (NM.assoc_mem ha)
  obtain ⟨⟨f, rfl⟩, hT0, hσ, -⟩ := hpd
  change M (fkW I1 k) = nw r at b1
  rw [b1]
  have hrz : ¬ nw r = 0 := fun q => by have q := congrArg BitVec.toNat q; rw [nw_toNat (by omega), show (0 : W).toNat = 0 from rfl] at q; omega
  refine wp_ite (fun q => absurd q hrz) fun _ => wp_popS ?_
  have ecr := recA_nat (r := r) (by omega)
  have ecq := stpA_nat (o := off) (by omega)
  have eof := pairA_nat (n := c.n) hlt
  have eN : LSPN.toNat = 68719477848 := rfl
  have b04 : (recA r + 4).toNat = (recA r).toNat + 4 := addK _ 4 (by omega)
  have b08 : (recA r + 8).toNat = (recA r).toNat + 8 := addK _ 8 (by omega)
  refine wp_seqM (fun vs s3 => vs = [tyW I1 (.lamTy n0 f), nw r, fkW I1 k, t, I.V v, tyW I (.lamTy n0 f), og] ∧ s3.mem = s1.mem ∧ s3.ffi = s1.ffi) ?_ ?_
  · cases k with
    | val u =>
      obtain rfl := hkv u rfl
      refine wp_ite (fun _ => wp_ev (a := ty1.col 5 u) (by rw [← st1.ext.V u hv.2]; exact st2.pre.vtyf hv) (wp_pure ⟨?_, e1, e2⟩)) fun q => absurd (pair_lo (h1.vlt hv) (by decide)) q
      have q := Array.getElem?_eq_getElem hv.2
      rw [hR.plain u _ hv.1 q (hk.2 _ q), ha]; rfl
    | node n f' =>
      have hI := h1.idr
      refine wp_ite (fun q => ?_) fun _ => ?_
      · have q : I1.N n = 4294967295 := (pair_lo (hI.F_lt f' hk.2) (hI.N_lt n hk.1)).symm.trans q
        have := hR.nhi n hk.1
        rw [q, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl] at this; omega
      · refine wp_call ((tyt_get_ty (s := s2.dec) st2.pre.dec hk.1 hk.2).imp ?_ fun _ _ _ q => wp_throw q)
        rintro w s' ⟨c1, c2, rfl⟩
        exact wp_pure ⟨by rw [hR.node n f' hk.1 hk.2, ha]; rfl, c1.trans e1, c2.trans e2⟩
  rintro vs s3 ⟨rfl, e3, e4⟩
  have st3 := st1.at e3 e4
  refine wp_ite (fun q => absurd tw1 q) fun _ => ?_
  refine wp_ev (a := nw τ.length) (by show ld32 C s3.mem (151397597184 + nw r <<< (4 : Nat) + 8) = _; rw [recA_eq (by omega), e3]; exact r2) (wp_ev (a := nw c.n) (by exact st3.pre.lspn)
    (wp_ite (fun _ => wp_throw (hXe _ _)) fun q1 => wp_ev (a := nw off) (by show ld32 C s3.mem (151397597184 + nw r <<< (4 : Nat) + 4) = _; rw [recA_eq (by omega), e3]; exact r1) ?_))
  have q1 : c.n + τ.length < 33554416 := by
    have q : ¬ (33554416 : W) ≤ nw c.n + nw τ.length := q1
    rw [nw_add' (by omega), BitVec.le_def, nw_toNat (by omega), show (33554416 : W).toNat = 33554416 from rfl] at q; omega
  have ep := stpA_eq (o := off) (by omega)
  have eq := pairA_eq (n := c.n) (by omega)
  have eadd : stpA off + nw τ.length <<< (3 : Nat) = s8 (stpA off) τ.length := by rw [shl3 (by omega)]; rfl
  refine wp_popS (wp_seqM (fun vs s4 => vs = [nw c.n, nw τ.length, recA r, tyW I1 (.lamTy n0 f), nw r, fkW I1 k, t, I.V v, tyW I (.lamTy n0 f), og] ∧ s4.ffi = s1.ffi ∧
    (∀ j, j < τ.length → s4.mem (s8 (pairA c.n) j) = s1.mem (s8 (stpA off) j)) ∧ ∀ q : W, q.toNat < 152471339008 + 8 * c.n ∨ 153008209920 ≤ q.toNat → s4.mem q = s1.mem q) ?_ ?_)
  · refine wp_popS (copy64_wp (p := 153008209920 + nw off <<< (3 : Nat)) (q := 152471339008 + nw c.n <<< (3 : Nat)) (e := 153008209920 + nw off <<< (3 : Nat) + nw τ.length <<< (3 : Nat)) (n := τ.length)
      (by rw [ep]; exact eadd) (.inr (by rw [ep, eq]; omega)) (by rw [ep]; omega) (by rw [eq]; omega)
      (fun j hj => by rw [ep]; have := s8_nat (p := stpA off) (j := j) (by omega); exact lsp_dom hD (by omega) (by omega) (by omega))
      (fun j hj => by rw [eq]; have := s8_nat (p := pairA c.n) (j := j) (by omega); exact lsp_dom hD (by omega) (by omega) (by omega))
      (fun a b => b :: (153008209920 + nw off <<< (3 : Nat) + nw τ.length <<< (3 : Nat)) :: a ::
        [nw c.n, nw τ.length, 151397597184 + nw r <<< (4 : Nat), tyW I1 (.lamTy n0 f), nw r, fkW I1 k, t, I.V v, tyW I (.lamTy n0 f), og])
      (fun _ _ _ => rfl) (fun _ _ => rfl) fun s4 f4 _ m4 k4 => ?_)
    rw [ep, eq, e3] at m4
    rw [eq, e3] at k4
    refine ⟨by rw [recA_eq (by omega)]; rfl, f4.trans e4, m4, fun q hq => k4 q fun j hj e => ?_⟩
    have := s8_nat (p := pairA c.n) (j := j) (by omega); rw [e] at hq; omega
  rintro vs s4 ⟨rfl, f4, cp4, m4⟩
  refine wp_st64 (lspn_dom hD) ?_
  generalize hm5 : upd1 s4.mem 68719477848 _ = m5
  have e5 : m5 LSPN = nw (c.n + τ.length) := by rw [← hm5, ← nw_add' (by omega)]; exact upd1_self _ _ _
  have k5 : ∀ q, q ≠ LSPN → m5 q = s4.mem q := fun q hq => by rw [← hm5]; exact upd1_ne _ _ hq
  have m51 : ∀ q : W, q.toNat < 152471339008 + 8 * c.n ∨ 153008209920 ≤ q.toNat → q ≠ LSPN → m5 q = s1.mem q := fun q h1 h2 => (k5 q h2).trans (m4 q h1)
  have ls5 : LspS ⟨c.n + τ.length, m5⟩ m5 := ⟨e5, by show c.n + τ.length ≤ 33554416; omega, fun _ _ _ => rfl⟩
  have hle5 : c.Le ⟨c.n + τ.length, m5⟩ := ⟨by show c.n ≤ c.n + τ.length; omega, fun q h1 h2 => (m51 q (.inl h2) (ne_of_toNat (by omega))).trans (hls.prs q h1 h2)⟩
  have st5 := st1.trans' (st1.pre.lsp (s' := { s4 with mem := m5 }) hV (hF []) (by show SameF s1.ffi s4.ffi; rw [f4]; exact SameF.refl _) (fun q hq => m51 q (by
    rcases Nat.lt_or_ge q.toNat 152471339008 with q1 | q1
    · exact .inl (by omega)
    · exact .inr (Nat.le_of_not_lt fun q2 => hq (.inl ⟨q1, q2⟩))) fun e => hq (.inr e)) ls5)
  have hps5 : PairsAt C m5 I1.V (pairA c.n) τ := b5.move hD (by omega) (by omega) (by omega) fun j hj => by
    have := s8_nat (p := pairA c.n) (j := j) (by omega)
    exact (k5 _ (ne_of_toNat (by omega))).trans (cp4 j hj)
  have o5 := (OMid.refl h ho).step ho st5
  have t12 : (nw c.n).toNat < 2 ^ 32 := by rw [nw_toNat (by omega)]; omega
  have t13 : (nw τ.length).toNat < 2 ^ 32 := by rw [nw_toNat (by omega)]; omega
  have g4 : (og + 4).toNat = og.toNat + 4 := addK og 4 (by omega)
  have g8 : (og + 8).toNat = og.toNat + 8 := addK og 8 (by omega)
  have g12 : (og + 12).toNat = og.toNat + 12 := addK og 12 (by omega)
  obtain ⟨ma, a1', oa, a2', a3'⟩ := o5.wr hV ho (k := 0) (p := og) (w := I1.T n0 f) rfl (by decide) (BitVec.add_zero og).symm (h1.tlt tr1.1)
  obtain ⟨mb, b1', ob, b2', b3'⟩ := oa.wr hV ho (k := 4) (p := og + 4) (w := I1.T n0 f0) rfl (by decide) rfl (h1.tlt hT0)
  obtain ⟨mc, c1', oc, c2', c3'⟩ := ob.wr hV ho (k := 8) (p := og + 8) (w := nw c.n) rfl (by decide) rfl t12
  obtain ⟨md, d1', od, d2', d3'⟩ := oc.wr hV ho (k := 12) (p := og + 12) (w := nw τ.length) rfl (by decide) rfl t13
  have rr : ld32 C ma (recA r) = some (I1.T n0 f0) := by
    refine (a3' _ (by omega) (ne_of_toNat (by omega))).trans (Eq.trans ?_ r0)
    have := align8_toNat (recA r)
    exact ld32_congr (by omega) (m51 _ (.inl (by omega)) (ne_of_toNat (by omega)))
  have ew : tyW I (.lamTy n0 f) = I1.T n0 f := tw1.symm
  refine wp_upd (m := ma) (by rw [← ew] at a1'; exact a1') (wp_ev (a := I1.T n0 f0) (by exact rr) (wp_upd (m := mb) (by exact b1') (wp_upd (m := mc) (by exact c1') (wp_upd (m := md) (by exact d1')
    (wp_pure ⟨I1, ty1, _, hle5, ?_, od⟩)))))
  refine ⟨f, c.n, rfl, tr1, hT0, ?_, ?_, ?_, d2', Nat.le_refl _, hσ, hps5.mono (fun _ _ => rfl) fun a a4 a5 _ => ?_⟩
  · exact (d3' _ (by omega) (ne_of_toNat (by omega))).trans ((c3' _ (by omega) (ne_of_toNat (by omega))).trans ((b3' _ (by omega) (ne_of_toNat (by omega))).trans a2'))
  · exact (d3' _ (by omega) (ne_of_toNat (by omega))).trans ((c3' _ (by omega) (ne_of_toNat (by omega))).trans b2')
  · exact (d3' _ (by omega) (ne_of_toNat (by omega))).trans c2'
  · exact (d3' _ a4 (ne_of_toNat (by omega))).trans ((c3' _ a4 (ne_of_toNat (by omega))).trans ((b3' _ a4 (ne_of_toNat (by omega))).trans (a3' _ a4 (ne_of_toNat (by omega)))))
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.og_of_subject_wp
