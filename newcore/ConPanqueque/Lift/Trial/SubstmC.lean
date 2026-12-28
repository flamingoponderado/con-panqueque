import ConPanqueque.Lift.Trial.SubstmF

/-!
# Trial: the substitution in applications and projections

**`sub_app_wp`**, **`sub_proj_wp`**: the branches of `substm_go`.  `EMid.fill`: a list on the scratch stack, and the new top over it.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (FRec FW FCell FRep FarOK farL internF internV mkApp2 fPack AtomOps State VOK VRec Memo SigOK MemoOK NoTrail vdOf fvdOf)

variable {σ : Type}

/-- The new top of the scratch stack over `n` words. -/
theorem spill7 {b : W} {n : Nat} (hb : b.toNat < 2 ^ 40) (hn : 4 * n + 7 < 2 ^ 32) :
    b.toNat + 4 * n ≤ (b + (nw n <<< (2 : Nat) + 7 &&& 4294967288)).toNat ∧ (b + (nw n <<< (2 : Nat) + 7 &&& 4294967288)).toNat ≤ b.toNat + 4 * n + 7 ∧
      (b.toNat % 4 = 0 → (b + (nw n <<< (2 : Nat) + 7 &&& 4294967288)).toNat % 4 = 0) := by
  have e1 : (nw n <<< (2 : Nat) + 7).toNat = 4 * n + 7 := by
    simp only [nw, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, show (7 : W).toNat = 7 from rfl]; omega
  have e2 : (nw n <<< (2 : Nat) + 7 &&& 4294967288 : W).toNat = (4 * n + 7) / 8 * 8 := by
    generalize nw n <<< (2 : Nat) + 7 = y at e1
    have h3 : y &&& 4294967288 = (y >>> (3 : Nat) &&& 536870911) <<< (3 : Nat) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rcases Nat.lt_or_ge j 3 with q | q
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        all_goals simp
      · obtain ⟨u, rfl⟩ : ∃ u, j = u + 3 := ⟨j - 3, by omega⟩
        have : (4294967288 : W) = (536870911 : W) <<< (3 : Nat) := by decide
        rw [this]
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
        simp [hj, Nat.add_comm]
        exact Bool.and_left_comm _ _ _
    rw [h3]
    have h4 : (y >>> (3 : Nat) &&& 536870911 : W).toNat = (4 * n + 7) / 8 := by
      rw [BitVec.toNat_and, show (536870911 : W).toNat = 2 ^ 29 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow]
      omega
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h4]; omega
  have e3 : (b + (nw n <<< (2 : Nat) + 7 &&& 4294967288)).toNat = b.toNat + (4 * n + 7) / 8 * 8 := by
    simp only [BitVec.toNat_add, e2]; omega
  rw [e3]; omega

section
variable {C : Ctx} {ops : AtomOps} {X : MlS → W → St σ → Prop} {L : LvlSvc σ C ops X} {T : RestSvc σ L.A}
  {nn : Nat} {ty ty1 : Gh} {b b2 : W} {s s1 s2 : St σ} {I I1 : IdMap} {fs fs1 : State}

/-- A list was written over the top, and the top is raised. -/
theorem EMid.fill (hV : EnvN L) {m : W → W} {φ : HolFfiState σ} (h : EMid L T nn ty b b m φ I fs ty1 s1 I1 fs1) {N : Nat} {out : List W} (hc : CopiedL C s1.mem s2.mem b N out)
    (hf : s2.ffi = s1.ffi) (hb : TopOK b) (hr : b.toNat + 4 * N ≤ 148176371712) (hb2 : TopOK b2) (hu : b.toNat ≤ b2.toNat) :
    st64 C s2.mem GSS b2 = some (upd1 s2.mem GSS b2) ∧ EMid L T nn ty b b2 m φ I fs ty1 { s2 with mem := upd1 s2.mem GSS b2 } I1 fs1 := by
  have e1 := GSS_nat
  have l1 := hb.lo
  have hs1 : SSBn = 143881404416 := rfl
  refine ⟨by rw [st64_upd1, ite_eq_left h.pre.ss.2], (h.scr hV (m' := upd1 s2.mem GSS b2) (fun a a1 a2 => ?_) (upd1_self _ _ _) hb2 hu fun a a1 a2 a3 => ?_).at rfl hf⟩
  · rw [upd1_ne _ _ a2]; exact hc.same a (by unfold AreaT at a1; omega)
  · have q := align8_toNat a
    exact (ld32_congr a2 (upd1_ne _ _ (ne_of_toNat (by omega)))).trans (hc.low a a2 (by omega))

/-- **A row is interned.** -/
theorem intern_eng (hV : EnvN L) (h : EPre L T nn ty b s I fs) {r : VRec} {tag a c k vd : W} (hw : NM.L2.RowOK fs fs.vals.size r) (hne : r ≠ .none)
    (hr : Rng fs.vals.size fs.frames.size nn r) (hk : toKey I r = .row tag a c k) (hvd : VdIs C s.mem tag a c vd)
    (hl : ∀ l ty, r = .var l ty → l < fs.vals.size := by exact fun _ _ q => nomatch q) :
    wp (Nm.l_intern C tag a c k) (fun x s' => ERes L T nn ty b s.mem s.ffi I fs (fun v fs' I' => internV r fs = .ok (v, fs') ∧ VOK fs' v ∧ x = I'.V v) s') X s := by
  obtain ⟨⟨cells, hp, hT⟩, hCo, hJ⟩ := h
  refine (hp.evm.intern hp.evc hp.top hr hk hvd hl).imp ?_ fun _ _ _ x => x
  intro y s' hr
  refine (Res.eng hV hCo hJ hp.evc hp.top hp.evm.far hT hr ?_).imp ?_
  · rintro v fs' I' ⟨q1, -, -⟩
    obtain ⟨g1, g2, -, -, -⟩ := NM.L2.internV_abs hp.wf hw hne q1
    have hcc := NM.L2.internV_c q1
    exact ⟨g1, g2, hp.cok.mono hp.wf g1 hcc, by rw [hcc]⟩
  · rintro v fs' I' ⟨q1, q2, q3⟩
    obtain ⟨-, -, g3, g4, -⟩ := NM.L2.internV_abs hp.wf hw hne q1
    exact ⟨q1, ⟨g3, g4⟩, q2⟩

/-- The scratch stack is memory of the program. -/
theorem EPre.sdom (h : EPre L T nn ty b s I fs) (hb : SSBn ≤ b.toNat) {N : Nat} (hN : b.toNat + 4 * N ≤ 148176371712) : ∀ j, j < N → C.dom (align8 (slot4 b j)) = true := fun j hj => by
  have hs1 : SSBn = 143881404416 := rfl
  have t : (slot4 b j).toNat = b.toNat + 4 * j := by simp only [slot4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have q := align8_toNat (slot4 b j)
  exact h.evc.dom _ (by omega) (.inr (.inr (.inr (.inl (by unfold AreaT; omega)))))

theorem EPre.vlo (h : EPre L T nn ty b s I fs) {x : Nat} (hx : x < fs.vals.size) : lo32 (I.V x) = I.V x := by
  by_cases q : x = 0
  · rw [q, h.v0]; rfl
  · exact lo32_small (h.vlt ⟨Nat.pos_of_ne_zero q, hx⟩)
end

/-- No zero comes in. -/
theorem Gos.pos {τ : List (Nat × Nat)} {lm : Nat} {xs ys : List Nat} {mm m1 : Memo} {s s1 : State} (h : Gos τ lm xs mm s ys m1 s1) (hx : ∀ x ∈ xs, 0 < x) : ∀ y ∈ ys, 0 < y := by
  intro y hy
  refine Nat.pos_of_ne_zero fun e => ?_
  subst e
  have h1 : true ∈ ys.map (· == 0) := List.mem_map.mpr ⟨0, hy, rfl⟩
  rw [h.pat] at h1
  obtain ⟨x, h2, h3⟩ := List.mem_map.mp h1
  have := hx x h2
  have := beq_iff_eq.mp h3
  omega

/-! ### The branches, in the text -/

/-- `substm_go`. -/
def nmGo : MlS := nm [115, 117, 98, 115, 116, 109, 95, 103, 111]
/-- `substm_list`. -/
def nmLi : MlS := nm [115, 117, 98, 115, 116, 109, 95, 108, 105, 115, 116]

noncomputable def appE (C : Ctx) (w key : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (5 : Nat) + 8)) fun y1 => (Fd C Nm.prog nmGo [y1, x.getD 2 0, x.getD 3 0, x.getD 4 0]).call (fun w1 =>
    PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (5 : Nat) + 20)) fun v => PM.ev (fun s => ld64 C s.mem 68719477760) fun v1 =>
    if 148176367616 < v1 + v >>> (16 : Nat) <<< (2 : Nat) then PM.throw (nm [69, 114, 114]) 11 else
    PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (5 : Nat))) fun v2 =>
    PM.popS (fun vs => vs.tail.tail.tail) ((PM.popS (fun vs => vs.tail.tail) (PM.while (fun x1 _ => some (if x1.getD 1 0 < x1.getD 3 0 then 1 else 0))
      (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 0 0 + x.getD 1 0 <<< (2 : Nat))) fun v =>
        PM.upd (fun m => st32 C m (x.getD 2 0 + x.getD 1 0 <<< (2 : Nat)) v) (PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 1)))))
      (v2 <<< (2 : Nat) :: 0 :: v1 :: v >>> (16 : Nat) :: w1 :: x.getD 1 0 :: w :: key :: x))).seqS fun x =>
    PM.upd (fun m => st64 C m 68719477760 (x.getD 0 0 + (x.getD 1 0 <<< (2 : Nat) + 7 &&& 4294967288)))
      (((Fd C Nm.prog nmLi [x.getD 0 0, x.getD 1 0, x.getD 8 0, x.getD 9 0, x.getD 10 0]).call (fun _ => PM.pure (SR.norm x)) PM.throw).seqS fun x =>
        ((Nm.l_mk_app C (x.getD 2 0) (x.getD 0 0) (x.getD 1 0)).call (fun w => PM.pure (SR.norm (x.set 3 w))) PM.throw).seqS fun x =>
          PM.upd (fun m => st64 C m 68719477760 (x.getD 0 0)) (PM.pure (SR.norm x))))) PM.throw

noncomputable def projE (C : Ctx) (w key : W) (x : List W) : PM σ SR :=
  PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (5 : Nat) + 4)) fun y1 => (Fd C Nm.prog nmGo [y1, x.getD 2 0, x.getD 3 0, x.getD 4 0]).call (fun w1 =>
    PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (5 : Nat))) fun v => PM.ev (fun s => ld32 C s.mem (x.getD 1 0 <<< (5 : Nat) + 8)) fun v1 =>
    PM.popS List.tail ((Nm.l_intern C 12 v w1 v1).call (fun w2 => PM.pure (SR.norm (w1 :: w2 :: w :: key :: x))) PM.throw)) PM.throw

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {g : Nat} {ps : W} {τ : List (Nat × Nat)} {lm : Nat}

/-- What a branch leaves: the value, not yet in the memo. -/
def BrRes (T : RestSvc σ (lvlSvc hctx hD hX slot S).A) (g : Nat) (ps : W) (τ : List (Nat × Nat)) (lm nn : Nat) (ty : Gh) (b : W) (m : W → W) (φ : HolFfiState σ) (I : IdMap)
    (fs : State) (v : Nat) (mm : Memo) (N : Nat) (w key : W) (x : List W) (r' : SR) (s' : St σ) : Prop :=
  s'.clock ≤ N ∧ ∃ r mm' fs' I' ty', EStep (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm') nn ty b m φ I fs ty' s' I' fs' ∧ Go τ lm v mm fs r ((v, r) :: mm') fs' ∧ VOK fs' r ∧
    r' = .norm (I'.V r :: w :: key :: x)

variable {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {mm : Memo} {v : Nat} {N : Nat} {w key t : W}

/-- **A projection.** -/
theorem sub_proj_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : SubAt T g ps τ lm nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s I fs) (hm : MemoOK fs τ mm) (hv : VOK fs v) (hd : ¬ vdOf fs v ≤ lm) (hno : NM.assoc v mm = none)
    {sn i x : Nat} (hr : fs.vals[v]? = some (.proj sn i x)) :
    wp (projE C w key [t, I.V v, ps, nw τ.length, nw lm]) (BrRes T g ps τ lm nn ty b s.mem s.ffi I fs v mm N w key [t, I.V v, ps, nw τ.length, nw lm]) X s := by
  have hw := h.wf.rows v _ hr
  have hxv : VOK fs x := ⟨hw.1, Nat.lt_trans hw.2 hv.2⟩
  have hrg := (h.vtag hv.1 hr).2
  unfold projE
  refine wp_ev (a := I.V x) (by exact (h.vrow hv.1 hr rfl).2.1) (wp_callC (N := N) hN (fun hc => hG _ _ _ _ _ _ x hc h.dec hm hxv) ?_)
  rintro _ s1 k1 ⟨y, m1, fs1, I1, ty1, e1, e2, e3, rfl⟩
  have hr1 := e1.le.vals _ _ hr
  have ev : I.V v = I1.V v := (e1.ext.V v hv.2).symm
  have q := e1.pre.vrow hv.1 hr1 rfl
  rw [← ev] at q
  refine wp_ev (a := nw sn) (by exact q.1) (wp_ev (a := nw i) (by exact q.2.2 rfl) (wp_popS ?_))
  obtain ⟨q1, q2, -, -⟩ := hrg
  refine wp_callC (N := N) k1 (fun _ => intern_eng hV e1.pre.dec (r := .proj sn i y) e3 (fun q => nomatch q) ⟨q1, q2, e3⟩ rfl (vd := nw (vdOf fs1 y))
    ⟨fun q => absurd q (by decide), fun _ => (e1.pre.dec.vdep e3).1, fun _ q => absurd rfl q, fun _ q => absurd (by decide) q⟩) ?_
  rintro _ s2 k2 ⟨r, fs2, I2, ty2, ⟨a1, a2, rfl⟩, a3⟩
  exact wp_pure ⟨k2, r, m1, fs2, I2, ty2, e1.trans' a3, .proj hd hr hno e2 a1, a2, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **An application.** -/
theorem sub_app_wp (hlm : ∀ p ∈ τ, lm ≤ p.1) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : SubAt T g ps τ lm nn N) (hN : s.clock ≤ N)
    (h : EPre (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s I fs) (hm : MemoOK fs τ mm) (hv : VOK fs v) (hd : ¬ vdOf fs v ≤ lm) (hno : NM.assoc v mm = none)
    {hf : Nat} {as : List Nat} (hr : fs.vals[v]? = some (.app hf as)) :
    wp (appE C w key [t, I.V v, ps, nw τ.length, nw lm]) (BrRes T g ps τ lm nn ty b s.mem s.ffi I fs v mm N w key [t, I.V v, ps, nw τ.length, nw lm]) X s := by
  have hs1 : SSBn = 143881404416 := rfl
  have hs2 : SSE = 148176367616 := rfl
  have hb := h.top
  have hbl := hb.lo; have hbh := hb.hi; have hba := hb.al
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, -⟩ := h.wf.rows v _ hr
  have hxv : VOK fs hf := ⟨w1, Nat.lt_trans w2 hv.2⟩
  have has : ∀ x ∈ as, VOK fs x := fun x hx => ⟨(w3 x hx).1, Nat.lt_trans (w3 x hx).2 hv.2⟩
  unfold appE
  refine wp_ev (a := I.V hf) (by exact h.vhead hv.1 hr) (wp_callC (N := N) hN (fun hc => hG _ _ _ _ _ _ hf hc h.dec hm hxv) ?_)
  rintro _ s1 k1 ⟨f, m1, fs1, I1, ty1, e1, e2, e3, rfl⟩
  have hm1 : MemoOK fs1 τ m1 := e2.memo hlm h.wf h.tab.2.sig hxv hm
  have hr1 := e1.le.vals _ _ hr
  have ev : I.V v = I1.V v := (e1.ext.V v hv.2).symm
  have h1 := e1.pre
  have has1 : ∀ x ∈ as, VOK fs1 x := fun x hx => vokUp e1.le (has x hx)
  obtain ⟨wv, w', a1, a2, a3, a4, a5, a6⟩ := h1.args hv.1 hr1
  rw [← ev] at a1 a2
  have ena : (nw as.length).toNat = as.length := nw_toNat (by omega)
  refine wp_ev (a := w') (by exact a2) (wp_ev (a := b) (by exact h1.ss.1) (wp_ite (fun _ => wp_throw (hX _)) fun hcap => ?_))
  rw [a3]
  have hcap : ¬ 148176367616 < b + w' >>> (16 : Nat) <<< (2 : Nat) := hcap
  rw [a3, BitVec.lt_def, show (b + BitVec.ofNat 64 as.length <<< (2 : Nat)).toNat = b.toNat + 4 * as.length by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega, show (148176367616 : W).toNat = 148176367616 from rfl] at hcap
  have l1 : (as.map I1.V).length = as.length := List.length_map _
  refine wp_ev (a := wv) (by exact a1) (wp_popS (wp_seqS (wp_popS ?_)))
  refine wp_copyK (s := s1) (m0 := s1.mem) (p := wv <<< (2 : Nat)) (d := b) (d' := b) (nW := nw as.length) (out := []) (l := as.map I1.V) (N := as.length)
    (CopiedL.start hba (by omega)) a4 (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h1.vlo (has1 y hy).2) (by rw [l1]; show 0 + _ ≤ _; omega) (by omega)
    (h1.sdom hbl (by omega)) (by rw [l1]; omega) (slot4_zero b).symm (by rw [ena, l1])
    (fun q => wv <<< (2 : Nat) :: q :: b :: nw as.length :: I1.V f :: I.V v :: w :: key :: [t, I.V v, ps, nw τ.length, nw lm])
    (fun _ _ => rfl) (fun _ => rfl) ?_
  intro s2 hf2 hk2 hc2
  rw [List.nil_append] at hc2
  obtain ⟨n1, n2, n3⟩ := spill7 (b := b) (n := as.length) (by omega) (by omega)
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = b + (nw as.length <<< (2 : Nat) + 7 &&& 4294967288) := ⟨_, rfl⟩
  rw [← hb2] at n1 n2 n3
  obtain ⟨u1, hm2⟩ := (EMid.refl h1).fill hV hc2 hf2 hb (by omega) (b2 := b2) ⟨by omega, by omega, n3 hba⟩ (by omega)
  refine wp_upd (m := upd1 s2.mem GSS b2) (by show st64 C s2.mem GSS (b + (nw as.length <<< (2 : Nat) + 7 &&& 4294967288)) = _; rw [← hb2]; exact u1) (wp_seqS ?_)
  have hat : ArgsAt C (upd1 s2.mem GSS b2) b (as.map I1.V) := hc2.at_.congr fun a a1 a2 a3 => by
    have q := align8_toNat a
    have := GSS_nat
    exact ld32_congr a1 (upd1_ne _ _ (ne_of_toNat (by omega)))
  refine wp_callC (N := N) (Nat.le_trans hk2 k1) (fun _ => ?_) (Q' := fun _ s' => ∃ ys mm' fs' I' ty', EMid (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm') nn ty1 b b2 s1.mem s1.ffi I1 fs1 ty' s' I' fs' ∧
      Gos τ lm as m1 fs1 ys mm' fs' ∧ ArgsAt C s'.mem b (ys.map I'.V)) ?_
  · unfold Fd nmLi; rw [Nm.F_substm_list hctx]
    exact substm_list_wp hlm hV hG (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hk2 k1)) hm2.dec hb hm1 (fun x hx => (has1 x hx).2) (by omega) hat
  rintro _ s3 k3 ⟨ys, m3, fs3, I3, ty3, c1, c2, c3⟩
  obtain ⟨d1, d2, d3, d4⟩ := c2.facts hlm h1.wf h1.tab.2.sig (fun x hx => (has1 x hx).2) hm1
  have hys : ∀ y ∈ ys, VOK fs3 y := fun y hy => ⟨c2.pos (fun x hx => (has x hx).1) y hy, d4 y hy⟩
  have ef : I1.V f = I3.V f := (c1.ext.V f e3.2).symm
  refine wp_pure (wp_seqS ?_)
  show wp (PM.call (Nm.l_mk_app C (I1.V f) b (nw as.length)) _ _) _ _ _
  rw [ef, ← c2.len]
  refine wp_callC (N := N) k3 (fun _ => mk_app_eng hV c1.pre.dec (vokUp d2 e3) hys c3 hbl) ?_
  rintro _ s4 k4 ⟨r, fs4, I4, ty4, ⟨g1, g2, rfl⟩, g3⟩
  have c5 := c1.step g3
  refine wp_pure (wp_upd (m := upd1 s4.mem GSS b) (by show st64 C s4.mem GSS b = _; rw [st64_upd1, ite_eq_left c5.pre.ss.2]) (wp_pure ?_))
  exact ⟨k4, r, m3, fs4, I4, ty4, e1.trans' (c5.pop hV hb), .app hd hr hno e2 c2 g1, g2, rfl⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.sub_proj_wp
#print axioms ConPanqueque.Lift.Stores.sub_app_wp
