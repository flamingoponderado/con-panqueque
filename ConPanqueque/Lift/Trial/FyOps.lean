import ConPanqueque.Lift.Trial.FyIn

/-!
# Trial: the origins of types are stored

**`EPre.vtyf`**, **`tyt_get_fy`**: the type of a value and of a node is read.  **`og_store_wp`**: the origin of a walk's result goes to the region of
the stored origins, and the scratch pairs of the walk are released.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK ne_of_toNat relName lo32_small optW pair pair_inj pair_toNat pair_hi pair_lo IdR)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FCell AtomOps State VOK VRec T2 Pend2 TKey Tabs setT nodeRow SigOK)

variable {σ : Type}

theorem shl4 {n : Nat} (h : n < 2 ^ 32) : nw n <<< (4 : Nat) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat h, BitVec.toNat_ofNat]; omega

theorem recA_eq {r : Nat} (h : r < 2 ^ 32) : (151397597184 : W) + nw r <<< (4 : Nat) = recA r := by rw [shl4 h]; rfl
theorem stpA_eq {o : Nat} (h : o < 2 ^ 32) : (153008209920 : W) + nw o <<< (3 : Nat) = stpA o := by rw [shl3 h]; rfl

/-- **Pairs copied to another place.** -/
theorem PairsAt.move {C : Ctx} (hD : DomL C) {m m' : W → W} {V : Nat → W} {ps qs : W} {τ : List (Nat × Nat)} (h : PairsAt C m V ps τ) (h1 : qs.toNat % 8 = 0) (h2 : 152471339008 ≤ qs.toNat)
    (h3 : qs.toNat + 8 * τ.length ≤ 153545080832) (e : ∀ j, j < τ.length → m' (s8 qs j) = m (s8 ps j)) : PairsAt C m' V qs τ := by
  have a1 := h.al; have a2 := h.lo; have a3 := h.hi
  refine ⟨h1, h2, h3, h.lv, fun i p hp => ?_⟩
  have hi : i < τ.length := (List.getElem?_eq_some_iff.mp hp).1
  have b1 := s8_nat (p := ps) (j := i) (by omega)
  have b2 := s8_nat (p := qs) (j := i) (by omega)
  obtain ⟨q1, q2⟩ := half_eq (C := C) (m := m) (m' := m') (a := s8 ps i) (a' := s8 qs i) (by omega) (by omega) (by omega) (by omega)
    (lsp_dom hD (by omega) (by omega) (by omega)) (lsp_dom hD (by omega) (by omega) (by omega)) (e i hi)
  obtain ⟨r1, r2⟩ := h.rd i p hp
  exact ⟨q1.trans r1, q2.trans r2⟩

/-- **A new origin.** -/
theorem OrgRep.add {C : Ctx} {m m' : W → W} {I : IdMap} {fs : State} {l : List Ent} (hl : ∀ q ∈ l, EntOK I fs q) (inj : ∀ k k', FkOK fs k → FkOK fs k' → fkW I k = fkW I k' → k = k')
    {k : TKey} (hf : FkOK fs k) (hk : NM.assoc k l = Option.none) {t : T2} {n0 f0 : Nat} {τ : List (Nat × Nat)} {h : W → W} {cr cq : Nat} (h4 : 0 < cr) (h5 : cr + 1 ≤ 67108848) (h6 : cq + τ.length ≤ 67108848)
    (h7 : ∀ x, h x ≠ 0 → ∃ key p, NM.assoc key l = some p ∧ x = fkW I key) (h8 : ∀ key p, NM.assoc key l = some p → RecAt C m I cr cq (h (fkW I key)) p.2)
    (hM : T64.Map64 C m' nTYO.d nTYO.p 26 (T64.fset h (fkW I k) (nw cr))) (e1 : ld64 C m' LSRN = some (nw (cr + 1))) (e2 : ld64 C m' LSQN = some (nw (cq + τ.length)))
    (r0 : ld32 C m' (recA cr) = some (I.T n0 f0)) (r1 : ld32 C m' (recA cr + 4) = some (nw cq)) (r2 : ld32 C m' (recA cr + 8) = some (nw τ.length))
    (hp : PairsAt C m' I.V (stpA cq) τ) (hr : ∀ q : W, 151397597184 ≤ q.toNat → q.toNat < 151397597184 + 16 * cr → m' q = m q)
    (hq : ∀ q : W, 153008209920 ≤ q.toNat → q.toNat < 153008209920 + 8 * cq → m' q = m q) : OrgRep C m' I ((k, (t, some (n0, f0, τ))) :: l) := by
  refine ⟨_, cr + 1, cq + τ.length, hM, e1, e2, Nat.succ_pos _, h5, h6, fun x hx => ?_, fun key p a => ?_⟩
  · by_cases q : x = fkW I k
    · exact ⟨k, _, by rw [assoc_consE, ite_eq_left rfl], q⟩
    · have hx : h x ≠ 0 := by unfold T64.fset at hx; rw [ite_eq_right q] at hx; exact hx
      obtain ⟨key, p, a, b⟩ := h7 x hx
      exact ⟨key, p, by rw [assoc_consE, ite_eq_right fun e => by rw [e, hk] at a; cases a]; exact a, b⟩
  · rw [assoc_consE] at a
    unfold T64.fset
    by_cases q : key = k
    · subst q
      rw [ite_eq_left rfl] at a ⊢
      cases a
      exact ⟨cr, cq, rfl, h4, Nat.lt_succ_self _, r0, r1, r2, Nat.le_refl _, hp⟩
    · rw [ite_eq_right q] at a
      have ho := hl _ (NM.assoc_mem a)
      rw [ite_eq_right fun e => q (inj key k ho.key hf e)]
      exact (h8 key p a).keep ho.pend (IdExt.refl _ _) (Nat.le_succ _) (Nat.le_add_right _ _) h5 h6 hr hq

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {e : List Ent} {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- The type of a value is read. -/
theorem EPre.vtyf {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {v : Nat} (hv : VOK fs v) :
    ld32 C s.mem (312995741696 + I.V v <<< (2 : Nat)) = some (ty.col 5 v) := h.colRd hv 5

/-- **The type of a node is read.** -/
theorem tyt_get_ty {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n f : Nat} (hn : n < fs.nodes.size) (hf : f < fs.frames.size) :
    wp (Nm.l_tyt_get C (pair (I.F f) (I.N n))) (fun w s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ w = ty.ty f n) X s := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  rw [hp.evm.nod.sz] at hn
  exact (show wp (Memo.l_tyt_get C _) _ _ _ from (Memo.tyt_get_flat hM.idr hM.memo hf hn).imp (fun _ _ q => q) fun _ _ _ q => q.elim)

/-- The keys are different words. -/
theorem EPre.fk_inj (hT : FyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T e) nn ty b s I fs) (k k' : TKey) (hk : FkOK fs k) (hk' : FkOK fs k') (q : fkW I k = fkW I k') : k = k' :=
  fkW_inj h.idr (fun _ hv => h.vlt hv) (fun _ _ a b c => h.V_inj a b c) (fun n hn => Nat.lt_trans ((hT.get h.tab).nhi n hn) (by decide)) hk hk' q

theorem EPre.fk_ne {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {k : TKey} (hk : FkOK fs k) : fkW I k ≠ 0 := fun q => by
  have q := congrArg BitVec.toNat q
  rw [show (0 : W).toNat = 0 from rfl] at q
  cases k with
  | val v => rw [fkW, pair_toNat (h.vlt hk.1) (by decide), show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl] at q; omega
  | node n f =>
    have hI := h.idr
    rw [fkW, pair_toNat (hI.F_lt f hk.2) (hI.N_lt n hk.1)] at q
    exact hI.N_ne n hk.1 (BitVec.eq_of_toNat_eq (by rw [show (0 : W).toNat = 0 from rfl]; omega))

/-- The type stored for a key, as the program asks for it. -/
theorem key_ty_wp (hT : FyIn C T) (h : EPre (lvlSvc hctx hD hX slot S) (T e) nn ty b s I fs) {k : TKey} (hk : FkOK fs k) {α : Type} {f : W → PM σ α} {Q : α → St σ → Prop}
    (hQ : ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → wp (f (optT I (NM.assoc k fs.c.t.tyf))) Q X s') :
    wp (if fkW I k &&& 4294967295 = 4294967295 then PM.ev (fun x => ld32 C x.mem (312995741696 + fkW I k >>> (32 : Nat) <<< (2 : Nat))) f else (Nm.l_tyt_get C (fkW I k)).call f PM.throw) Q X s := by
  have hR := hT.get h.tab
  cases k with
  | val v =>
    have hv := h.vlt hk.1
    refine wp_ite (fun _ => ?_) fun q => absurd (pair_lo hv (by decide)) q
    refine wp_ev (a := ty.col 5 v) (by rw [show fkW I (.val v) >>> (32 : Nat) = I.V v from pair_hi hv (by decide)]; exact h.vtyf hk.1) ?_
    have q := Array.getElem?_eq_getElem hk.1.2
    rw [hR.plain v _ hk.1.1 q (hk.2 _ q)]
    exact hQ s rfl rfl
  | node n f' =>
    have hI := h.idr
    refine wp_ite (fun q => ?_) fun _ => ?_
    · have q : I.N n = 4294967295 := (pair_lo (hI.F_lt f' hk.2) (hI.N_lt n hk.1)).symm.trans q
      have := hR.nhi n hk.1
      rw [q, show (4294967295 : W).toNat = 2 ^ 32 - 1 from rfl] at this; omega
    · refine wp_call ((tyt_get_ty (s := s.dec) h.dec hk.1 hk.2).imp ?_ fun _ _ _ q => wp_throw q)
      rintro w s' ⟨h1, h2, rfl⟩
      rw [hR.node n f' hk.1 hk.2]
      exact hQ s' h1 h2

/-- **`og_store`**: the origin `p` of the type `t` of the subject `k` is stored, unless `k` has a type already; the pairs in use are those of `c` again. -/
theorem og_store_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hT : FyIn C T) (hF : ∀ e, LspFree (T e)) {c c' : Lsp}
    (h : EPre (lvlSvc hctx hD hX slot S) ((T []).withLsp c') nn ty b s I fs) (hc : c.Le c') {k : TKey} (hk : FkOK fs k) (hA : AppK fs k) {og : W} {t : T2}
    {p : Nat × Nat × List (Nat × Nat)} (hO : OgAt C s.mem I fs c'.n og t (some p)) (ho : OgOK og b) :
    wp (Nm.l_og_store C (fkW I k) og (nw c.n)) (fun _ s' => ∃ e, ((NM.assoc k fs.c.t.tyf = none ∧ e = [(k, (t, some p))]) ∨ ((∃ q, NM.assoc k fs.c.t.tyf = some q) ∧ e = [])) ∧
      EStep (lvlSvc hctx hD hX slot S) ((T e).withLsp c) nn ty b s.mem s.ffi I fs ty s' I fs) X s := by
  have hXe := h.evc.hX
  have hR := hT.get h.tab.1
  have hls := h.tab.2
  have hlt := hls.lt
  have hc1 := hc.1
  have inj := EPre.fk_inj (hT.withLsp (c := c')) h
  have hds : DropOk s.ffi relName := by obtain ⟨_, hq, -⟩ := h.far; exact hq.evm.hint
  have eN : LSPN.toNat = 68719477848 := rfl
  have eR : LSRN.toNat = 68719477840 := rfl
  have eQ : LSQN.toNat = 68719477920 := rfl
  have dR : C.dom LSRN = true := hD.reg.glob _ (by decide) (by decide) (by decide)
  have dQ : C.dom LSQN = true := hD.reg.glob _ (by decide) (by decide) (by decide)
  show wp (Nm.s_og_store C _ _ _).1 _ _ _
  dsimp only [Nm.s_og_store]
  refine wp_retS (wp_seqM (fun vs s1 => vs = [optT I (NM.assoc k fs.c.t.tyf), fkW I k, og, nw c.n] ∧ s1.mem = s.mem ∧ s1.ffi = s.ffi) ?_ ?_)
  · exact key_ty_wp (hT.withLsp (c := c')) h hk fun s' h1 h2 => wp_pure ⟨rfl, h1, h2⟩
  rintro vs s1 ⟨rfl, hm1, hf1⟩
  refine wp_seqM (fun vs s2 => vs.getD 3 0 = nw c.n ∧ SameF s.ffi s2.ffi ∧ (∀ q, ¬ FyOwn q → s2.mem q = s.mem q) ∧
    ∃ e, ((NM.assoc k fs.c.t.tyf = none ∧ e = [(k, (t, some p))]) ∨ ((∃ q, NM.assoc k fs.c.t.tyf = some q) ∧ e = [])) ∧ FyRep C ty s2.mem I fs e) ?_ ?_
  · cases ha : NM.assoc k fs.c.t.tyf with
    | some q =>
      refine wp_ite (fun q0 => absurd q0 ?_) fun _ => wp_pure ⟨rfl, by rw [hf1]; exact SameF.refl _, fun q _ => by rw [hm1], [], .inr ⟨⟨q, rfl⟩, rfl⟩, by rw [hm1]; exact hR⟩
      have ht := (hR.kok _ (NM.assoc_mem ha)).ty
      show ¬ tyW I q.1 = 0
      cases hq : q.1 with
      | val v => rw [hq] at ht; exact h.V_ne ht
      | lamTy n f => rw [hq] at ht; exact ht.1
    | none =>
      refine wp_ite (fun _ => ?_) fun q => absurd rfl q
      obtain ⟨n0, f0, τ⟩ := p
      obtain ⟨f, off, rfl, htr, hT0, g0, g1, g2, g3, hof, hσ, hps⟩ := hO
      obtain ⟨M, cr, cq, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hR.org
      have eof := pairA_nat (n := off) (by omega)
      have ecq := stpA_nat (o := cq) a6
      have ecr := recA_nat (r := cr) a5
      have o1 := ho.al; have o2 := ho.lo; have o3 := ho.hi; have o4 := h.top.hi
      have osb : SSBn = 143881404416 := rfl
      have ose : SSE = 148176367616 := rfl
      refine wp_ev (a := nw cq) (by show ld64 C s1.mem _ = _; rw [hm1]; exact a3) (wp_ev (a := nw τ.length) (by show ld32 C s1.mem (og + 12) = _; rw [hm1]; exact g3)
        (wp_ev (a := nw cr) (by show ld64 C s1.mem _ = _; rw [hm1]; exact a2) (wp_ite (fun _ => wp_throw (hXe _ _)) fun q1 => wp_ite (fun _ => wp_throw (hXe _ _)) fun q2 =>
        wp_ev (a := nw off) (by show ld32 C s1.mem (og + 8) = _; rw [hm1]; exact g2) ?_)))
      have q1 : cq + τ.length < 67108848 := by
        have q : ¬ (67108848 : W) ≤ nw cq + nw τ.length := q1
        rw [nw_add' (by omega), BitVec.le_def, nw_toNat (by omega), show (67108848 : W).toNat = 67108848 from rfl] at q; omega
      have q2 : cr < 67108848 := by
        have q : ¬ (67108848 : W) ≤ nw cr := q2
        rw [BitVec.le_def, nw_toNat (by omega), show (67108848 : W).toNat = 67108848 from rfl] at q; omega
      have ep := pairA_eq (n := off) (by omega)
      have eq := stpA_eq (o := cq) (by omega)
      have eadd : pairA off + nw τ.length <<< (3 : Nat) = s8 (pairA off) τ.length := by rw [shl3 (by omega)]; rfl
      refine wp_popS (wp_seqM (fun vs s2 => vs = [nw cr, nw τ.length, nw cq, 0, fkW I k, og, nw c.n] ∧ s2.ffi = s.ffi ∧ (∀ j, j < τ.length → s2.mem (s8 (stpA cq) j) = s.mem (s8 (pairA off) j)) ∧
        ∀ q : W, q.toNat < 153008209920 + 8 * cq ∨ 153545080832 ≤ q.toNat → s2.mem q = s.mem q) ?_ ?_)
      · refine wp_popS (copy64_wp (p := 152471339008 + nw off <<< (3 : Nat)) (q := 153008209920 + nw cq <<< (3 : Nat)) (e := 152471339008 + nw off <<< (3 : Nat) + nw τ.length <<< (3 : Nat)) (n := τ.length)
          (by rw [ep]; exact eadd) (.inl (by rw [ep, eq]; omega)) (by rw [ep]; omega) (by rw [eq]; omega)
          (fun j hj => by rw [ep]; have := s8_nat (p := pairA off) (j := j) (by omega); exact lsp_dom hD (by omega) (by omega) (by omega))
          (fun j hj => by rw [eq]; have := s8_nat (p := stpA cq) (j := j) (by omega); exact lsp_dom hD (by omega) (by omega) (by omega))
          (fun a b => b :: (152471339008 + nw off <<< (3 : Nat) + nw τ.length <<< (3 : Nat)) :: a :: [nw cr, nw τ.length, nw cq, 0, fkW I k, og, nw c.n])
          (fun _ _ _ => rfl) (fun _ _ => rfl) fun s2 f2 _ m2 k2 => ?_)
        rw [ep, eq, hm1] at m2
        rw [eq, hm1] at k2
        refine ⟨rfl, f2.trans hf1, m2, fun q hq => k2 q fun j hj e => ?_⟩
        have := s8_nat (p := stpA cq) (j := j) (by omega); rw [e] at hq; omega
      rintro vs s2 ⟨rfl, f2, cp2, m2⟩
      have rs : ∀ a : W, a.toNat % 4 = 0 → a.toNat < 153008209920 → ld32 C s2.mem a = ld32 C s.mem a := fun a h1 h2 => ld32_congr h1 (m2 _ (by have := align8_toNat a; omega))
      refine wp_st64 dQ ?_
      generalize hm3 : upd1 s2.mem 68719477920 _ = m3
      have e3 : m3 LSQN = nw (cq + τ.length) := by rw [← hm3, ← nw_add' (by omega)]; exact upd1_self _ _ _
      have k3 : ∀ q, q ≠ LSQN → m3 q = s2.mem q := fun q hq => by rw [← hm3]; exact upd1_ne _ _ hq
      have g4 : (og + 4).toNat = og.toNat + 4 := addK og 4 (by omega)
      have r3 : ld32 C m3 (og + 4) = some (I.T n0 f0) := by
        refine (ld32_congr (by omega) (k3 _ (ne_of_toNat ?_))).trans ((rs _ (by omega) (by omega)).trans g1)
        have := align8_toNat (og + 4); omega
      have b4 : (recA cr + 4).toNat = (recA cr).toNat + 4 := addK _ 4 (by omega)
      have b8 : (recA cr + 8).toNat = (recA cr).toNat + 8 := addK _ 8 (by omega)
      have al0 := align8_toNat (recA cr)
      have al4 := align8_toNat (recA cr + 4)
      have al8 := align8_toNat (recA cr + 8)
      have dm : ∀ a : W, 151397597184 ≤ a.toNat → a.toNat < 152471339008 → C.dom (align8 a) = true := fun a h1 h2 => by
        have := align8_toNat a; exact hD.reg.misc _ (by omega) (by omega) (by omega)
      have eT : lo32 (I.T n0 f0) = I.T n0 f0 := lo32_small (h.tlt hT0)
      have eo : lo32 (nw cq) = nw cq := lo32_small (by rw [nw_toNat (by omega)]; omega)
      have el : lo32 (nw τ.length) = nw τ.length := lo32_small (by rw [nw_toNat (by omega)]; omega)
      obtain ⟨m4, u4, v4, w4, x4⟩ := st32_frame (C := C) (m := m3) (a := recA cr) (I.T n0 f0) (by omega) (dm _ (by omega) (by omega))
      obtain ⟨m5, u5, v5, w5, x5⟩ := st32_frame (C := C) (m := m4) (a := recA cr + 4) (nw cq) (by omega) (dm _ (by omega) (by omega))
      obtain ⟨m6, u6, v6, w6, x6⟩ := st32_frame (C := C) (m := m5) (a := recA cr + 8) (nw τ.length) (by omega) (dm _ (by omega) (by omega))
      rw [eT] at v4; rw [eo] at v5; rw [el] at v6
      refine wp_ev (a := I.T n0 f0) (by exact r3) (wp_upd (m := m4) (by rw [← recA_eq (by omega)] at u4; exact u4) (wp_upd (m := m5) (by rw [← recA_eq (by omega)] at u5; exact u5)
        (wp_upd (m := m6) (by rw [← recA_eq (by omega)] at u6; exact u6) (wp_st64 dR ?_))))
      generalize hm7 : upd1 m6 68719477840 _ = m7
      have e7 : m7 LSRN = nw (cr + 1) := by rw [← hm7, ← nw_add' (by omega)]; exact upd1_self _ _ _
      have k7 : ∀ q, q ≠ LSRN → m7 q = m6 q := fun q hq => by rw [← hm7]; exact upd1_ne _ _ hq
      have m36 : ∀ q : W, q.toNat < (recA cr).toNat ∨ (recA cr).toNat + 16 ≤ q.toNat → m6 q = m3 q := fun q hq =>
        (x6 q (ne_of_toNat (by omega))).trans ((x5 q (ne_of_toNat (by omega))).trans (x4 q (ne_of_toNat (by omega))))
      have m73 : ∀ q : W, (q.toNat < (recA cr).toNat ∨ (recA cr).toNat + 16 ≤ q.toNat) → q ≠ LSRN → m7 q = m3 q := fun q h1 h2 => (k7 q h2).trans (m36 q h1)
      have m7s : ∀ q, ¬ FyOwn q → m7 q = s.mem q := fun q hq => by
        have q3 : ¬ (151397597184 ≤ q.toNat ∧ q.toNat < 152471339008) := fun c => hq (.inr (.inl c))
        have q4 : ¬ (153008209920 ≤ q.toNat ∧ q.toNat < 153545080832) := fun c => hq (.inr (.inr (.inl c)))
        exact (m73 q (by omega) fun c => hq (.inr (.inr (.inr (.inl c))))).trans ((k3 q fun c => hq (.inr (.inr (.inr (.inr c))))).trans (m2 q (by omega)))
      have tO : ∀ q, T64.Own nTYO.d nTYO.p 26 q → (68719481792 ≤ q.toNat ∧ q.toNat < 68719481856) ∨ (218776993792 ≤ q.toNat ∧ q.toNat < 220924477440) := fun q hq => by
        have t1 : nTYO.d.toNat = 68719481792 := rfl
        have t2 : nTYO.p.toNat = 218776993792 := rfl
        unfold T64.Own at hq; omega
      have a1' : T64.Map64 C m7 nTYO.d nTYO.p 26 M := a1.frame (layTYO hD) fun q hq => by
        have := tO q hq
        exact (m73 q (by omega) (ne_of_toNat (by omega))).trans ((k3 q (ne_of_toNat (by omega))).trans (m2 q (by omega)))
      refine wp_call ((T64.tab_put_wp (d := nTYO.d) (p := nTYO.p) (cap := 26) (s := St.dec { s2 with mem := m7 }) (fun s => hXe _ s) (layTYO hD) a1' (h.fk_ne hk) (by show DropOk s2.ffi relName; rw [f2]; exact hds)).imp ?_ fun _ _ _ q => wp_throw q)
      rintro _ s8' ⟨p1, p2, p3⟩
      have p1 : SameF s2.ffi s8'.ffi := p1
      have p3 : ∀ a, ¬ T64.Own nTYO.d nTYO.p 26 a → s8'.mem a = m7 a := p3
      have p2 : T64.Map64 C s8'.mem nTYO.d nTYO.p 26 (T64.fset M (fkW I k) (lo32 (nw cr))) := p2
      rw [lo32_small (by rw [nw_toNat (by omega)]; omega)] at p2
      have p38 : ∀ q : W, 151397597184 ≤ q.toNat → q.toNat < 153545080832 → s8'.mem q = m7 q := fun q h1 h2 => p3 q fun c => by have := tO q c; omega
      have rr : ∀ a : W, a.toNat % 4 = 0 → (recA cr).toNat ≤ a.toNat → a.toNat < (recA cr).toNat + 16 → ld32 C s8'.mem a = ld32 C m6 a := fun a h1 h2 h3 => by
        have := align8_toNat a
        exact ld32_congr h1 ((p38 _ (by omega) (by omega)).trans (k7 _ (ne_of_toNat (by omega))))
      refine wp_pure ⟨rfl, by rw [← f2]; exact p1, fun q hq => (p3 q fun c => hq (.inl c)).trans (m7s q hq), [(k, (.lamTy n0 f, some (n0, f0, τ)))], .inl ⟨rfl, rfl⟩, ?_⟩
      have hent : EntOK I fs (k, (.lamTy n0 f, some (n0, f0, τ))) := ⟨hk, htr, ⟨f, rfl⟩, hT0, hσ, hA⟩
      refine { hR with
        kok := fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hent) fun hq => hR.kok q hq
        org := OrgRep.add hR.kok inj hk ha a4 (by omega) (by omega) a7 a8 p2 ?_ ?_ ?_ ?_ ?_ ?_ (fun q h1 h2 => ?_) fun q h1 h2 => ?_ }
      · rw [ld64, ite_eq_left dR, p3 _ fun c => by have := tO _ c; omega, e7]
      · rw [ld64, ite_eq_left dQ, p3 _ fun c => by have := tO _ c; omega, m73 _ (by omega) (ne_of_toNat (by omega)), e3]
      · rw [rr _ (by omega) (by omega) (by omega), w6 _ (by omega) (ne_of_toNat (by omega)), w5 _ (by omega) (ne_of_toNat (by omega)), v4]
      · rw [rr _ (by omega) (by omega) (by omega), w6 _ (by omega) (ne_of_toNat (by omega)), v5]
      · rw [rr _ (by omega) (by omega) (by omega), v6]
      · refine hps.move hD (by omega) (by omega) (by omega) fun j hj => ?_
        have := s8_nat (p := stpA cq) (j := j) (by omega)
        rw [p38 _ (by omega) (by omega), m73 _ (by omega) (ne_of_toNat (by omega)), k3 _ (ne_of_toNat (by omega))]
        exact cp2 j hj
      · exact (p38 q h1 (by omega)).trans ((m73 q (by omega) (ne_of_toNat (by omega))).trans ((k3 q (ne_of_toNat (by omega))).trans (m2 q (by omega))))
      · exact (p38 q (by omega) (by omega)).trans ((m73 q (by omega) (ne_of_toNat (by omega))).trans ((k3 q (ne_of_toNat (by omega))).trans (m2 q (by omega))))
  rintro vs s2 ⟨e1, hφ, hm, e, he, hR'⟩
  refine wp_st64 (lspn_dom hD) (wp_pure ⟨e, he, ?_⟩)
  rw [e1]
  have hj := hT.put h.tab.1 hφ ⟨.refl _, ⟨fs.c.t.tyf, rfl⟩, fun _ _ _ => rfl, fun q _ hq => hm q hq, rfl⟩ hR'
  refine h.own (s' := { s2 with mem := upd1 s2.mem LSPN (nw c.n) }) hV hφ (O := fun q => FyOwn q ∨ LspOwn q) (fun q hq => ?_) (fun q hq => ?_) ⟨hF e hj (SameF.refl _) fun q hq => ?_, ?_⟩
  · rcases hq with hq | hq
    · exact ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.out.2.2⟩
    · exact ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.sep.2.2.2.1⟩
  · exact (upd1_ne _ _ fun c => hq (.inr (.inr c))).trans (hm q fun c => hq (.inl c))
  · exact upd1_ne _ _ fun c => hq (.inr c)
  · refine ⟨by show upd1 s2.mem LSPN (nw c.n) LSPN = _; exact upd1_self _ _ _, by omega, fun q h1 h2 => ?_⟩
    have hown : LspOwn q := .inl ⟨h1, by omega⟩
    exact (upd1_ne _ _ (ne_of_toNat (by omega))).trans ((hm q fun c => c.sep.2.2.2.2.2.2.2.2 hown).trans ((hls.prs q h1 (by omega)).trans (hc.2 q h1 h2)))
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.og_store_wp
#print axioms ConPanqueque.Lift.Stores.OrgRep.add
#print axioms ConPanqueque.Lift.Stores.key_ty_wp
