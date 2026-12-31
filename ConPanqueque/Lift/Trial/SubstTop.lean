import ConPanqueque.Lift.Trial.Substm

/-!
# Trial: the substitution, from outside

**`substm_wp`**: `substm` at a value is the model's `substm`.  **`substm_lam_wp`**: at a λ-type row it is `substFr` on the frame.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (internF internV substm substGo substGos substFr AtomOps State VOK VRec Memo SigOK MemoOK vdOf fvdOf T2 nodeRow)

variable {σ : Type}

/-- The least level of the pairs. -/
def lminOf (τ : List (Nat × Nat)) : Nat := τ.foldl (fun m p => min m p.1) (2 ^ 32 - 1)

theorem lminOf_le (τ : List (Nat × Nat)) : lminOf τ < 2 ^ 32 ∧ ∀ p ∈ τ, lminOf τ ≤ p.1 := by
  have h := NM.L2.foldl_min_le τ (2 ^ 32 - 1)
  exact ⟨Nat.lt_of_le_of_lt h.1 (by omega), h.2⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {ps : W} {τ : List (Nat × Nat)}

/-- **The loop for the least level.** -/
theorem lmin_wp {s : St σ} {V : Nat → W} (h : PairsAt C s.mem V ps τ) {R : List W} {Q : SR → St σ → Prop}
    (hQ : ∀ c s', s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → Q (.norm ((ps + nw τ.length <<< (3 : Nat)) :: c :: nw (lminOf τ) :: R)) s') :
    wp (PM.while (fun x _ => some (if x.getD 1 0 < x.getD 0 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v =>
      (if v < x.getD 2 0 then PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v => PM.pure (SR.norm (x.set 2 v)) else PM.pure (SR.norm x)).seqS fun x =>
        PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 8))))
      ((ps + nw τ.length <<< (3 : Nat)) :: ps :: 4294967295 :: R)) Q X s := by
  have hlo := h.lo; have hhi := h.hi
  have e8 : ps + nw τ.length <<< (3 : Nat) = ps + BitVec.ofNat 64 (8 * τ.length) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat (by omega), BitVec.toNat_ofNat]; omega
  refine wp_while (fun vs s' => ∃ i m, i ≤ τ.length ∧ vs = (ps + nw τ.length <<< (3 : Nat)) :: (ps + BitVec.ofNat 64 (8 * i)) :: nw m :: R ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
    s'.clock ≤ s.clock ∧ m < 2 ^ 32 ∧ lminOf τ = (τ.drop i).foldl (fun m p => min m p.1) m) ?_
    ⟨0, 2 ^ 32 - 1, Nat.zero_le _, by rw [show ps + BitVec.ofNat 64 (8 * 0) = ps from BitVec.add_zero ps]; rfl, rfl, rfl, Nat.le_refl _, by omega, rfl⟩
  rintro vs s1 ⟨i, m, hi, rfl, m1, m2, m3, m5, m4⟩
  have clt : (ps + BitVec.ofNat 64 (8 * i) < ps + nw τ.length <<< (3 : Nat)) ↔ i < τ.length := by rw [e8, BitVec.lt_def, h.nat hi, h.nat (Nat.le_refl _)]; omega
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have : ¬ i < τ.length := fun d => by
      have q : (if ps + BitVec.ofNat 64 (8 * i) < ps + nw τ.length <<< (3 : Nat) then (1 : W) else 0) = 0 := q
      rw [ite_eq_left (clt.mpr d)] at q; exact absurd q (by decide)
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt this)] at m4
    have m4 : lminOf τ = m := m4
    rw [← m4]; exact hQ _ s1 m1 m2 m3
  have hi' : i < τ.length := Decidable.byContradiction fun d => q (ite_eq_right fun q => d (clt.mp q))
  have hx : τ[i]? = some τ[i] := List.getElem?_eq_getElem hi'
  have hdr : τ.drop i = τ[i] :: τ.drop (i + 1) := List.drop_eq_getElem_cons hi'
  generalize τ[i] = p at hx hdr
  obtain ⟨r1, -⟩ := h.rd i _ hx
  have hlp : p.1 < 2 ^ 32 := h.lv _ (List.mem_of_getElem? hx)
  rw [hdr, List.foldl_cons] at m4
  have r1' : ld32 C s1.mem (ps + BitVec.ofNat 64 (8 * i)) = some (nw p.1) := by rw [m1]; exact r1
  have e : ps + BitVec.ofNat 64 (8 * i) + 8 = ps + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add (8 * i) 8).symm
  have lt' : (nw p.1 < nw m) ↔ p.1 < m := by rw [BitVec.lt_def, nw_toNat hlp, nw_toNat m5]
  refine wp_ev (a := nw p.1) (by exact r1') (wp_seqS (wp_ite (fun q => ?_) fun q => ?_))
  · have q := lt'.mp q
    rw [show min m p.1 = p.1 by omega] at m4
    exact wp_ev (a := nw p.1) (by exact r1') (wp_pure (wp_pure ⟨i + 1, p.1, hi', by rw [← e]; rfl, m1, m2, Nat.le_trans (Nat.sub_le _ _) m3, hlp, m4⟩))
  · have q : ¬ p.1 < m := fun c => q (lt'.mpr c)
    rw [show min m p.1 = m by omega] at m4
    exact wp_pure (wp_pure ⟨i + 1, m, hi', by rw [← e]; rfl, m1, m2, Nat.le_trans (Nat.sub_le _ _) m3, m5, m4⟩)

/-- Only the tables change. -/
theorem EStep.svc {T1 : RestSvc σ (lvlSvc hctx hD hX slot S).A} {ty ty' : Gh} {b : W} {m : W → W} {φ : HolFfiState σ} {s' : St σ} {I I' : IdMap} {fs fs' : State}
    (h : EStep (lvlSvc hctx hD hX slot S) T1 nn ty b m φ I fs ty' s' I' fs') (hJ : T.J ty' s'.mem s'.ffi I' fs') : EStep (lvlSvc hctx hD hX slot S) T nn ty b m φ I fs ty' s' I' fs' :=
  ⟨h.sf, h.ext, h.nodes, h.grow, h.le, h.gh, h.pre.svc hJ, h.keep⟩

variable {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- **A new generation**: the memo is empty. -/
theorem EPre.bump (hV : EnvN (lvlSvc hctx hD hX slot S)) (hS : SubIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hσ : SigOK fs τ) (hp : PairsAt C s.mem I.V ps τ) :
    ∃ y, ld64 C s.mem SUBG = some y ∧ (¬ (4294967295 : W) ≤ y + 1 → ∃ g, st64 C s.mem SUBG (y + 1) = some (upd1 s.mem SUBG (y + 1)) ∧
      EStep (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ []) nn ty b s.mem s.ffi I fs ty { s with mem := upd1 s.mem SUBG (y + 1) } I fs) := by
  obtain ⟨f, g, f1, f2, f3, f4⟩ := hS.get h.tab
  refine ⟨nw g, by rw [ld64, ite_eq_left (subg_dom hD), f2], fun hc => ⟨g + 1, by rw [st64_upd1, ite_eq_left (subg_dom hD)], ?_⟩⟩
  have eg : nw g + 1 = nw (g + 1) := (BitVec.ofNat_add _ _).symm
  have hg : g + 1 < 2 ^ 32 - 1 := by
    rw [eg, BitVec.le_def, nw_toNat (by omega), show (4294967295 : W).toNat = 4294967295 from rfl] at hc; omega
  have ho : ∀ q, q ≠ SUBG → upd1 s.mem SUBG (nw g + 1) q = s.mem q := fun q hq => upd1_ne _ _ hq
  have hS' : ¬ T64.Own nSUB.d nSUB.p 26 SUBG := by unfold T64.Own; decide
  have hM : SubM C (g + 1) [] ps τ (upd1 s.mem SUBG (nw g + 1)) I fs := by
    refine ⟨by rw [upd1_self, eg], Nat.succ_pos _, hg, hσ, (fun _ q => nomatch q), ⟨f, f1.frame (laySUB hD) fun q hq => ho q fun c => hS' (c ▸ hq), fun k hk => .inl (Nat.lt_succ_of_le (f4 k hk)), fun _ _ q => nomatch q⟩,
      hp.frame (fun _ _ => rfl) fun q hq => ho q fun c => hq.sub (.inr c)⟩
  refine h.own hV (s' := { s with mem := upd1 s.mem SUBG (nw g + 1) }) (.refl _) (O := SubOwn) (fun q hq => ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.sep.2.2.2.1⟩) (fun q hq => ho q fun c => hq (.inr c))
    ⟨hS.put h.tab (.refl _) (hM.rep fun v => h.V_lt) fun q hq => ho q fun c => hq (.inr c), hM⟩

/-- **`substm` at a value.** -/
theorem substm_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hS : SubIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hσ : SigOK fs τ) (hp : PairsAt C s.mem I.V ps τ)
    {v : Nat} (hv : VOK fs v) :
    wp (Nm.l_substm C (I.V v) ps (nw τ.length)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun r fs' I' =>
      (∃ K, ∀ k, K ≤ k → substm τ k v fs = .ok (r, fs')) ∧ VOK fs' r ∧ x = I'.V r ∧ PairsAt C s'.mem I'.V ps τ) s') X s := by
  obtain ⟨h32, hlm⟩ := lminOf_le τ
  have hvd := h.nvals
  obtain ⟨e1, e2⟩ := h.vdep hv
  show wp (Nm.s_substm C _ _ _).1 _ _ _
  dsimp only [Nm.s_substm]
  refine wp_retS (wp_seqS (lmin_wp hp fun c s1 m1 m2 m3 => ?_))
  have st1 := (EStep.refl h).at m1 m2
  refine wp_ev (a := nw (vdOf fs v)) (by show ld32 C s1.mem _ = _; rw [m1]; exact e1) (wp_ite (fun q => ?_) fun q => ?_)
  · have q : nw (vdOf fs v) ≤ nw (lminOf τ) := q
    rw [BitVec.le_def, nw_toNat (by omega), nw_toNat h32] at q
    exact wp_pure ⟨v, fs, I, ty, ⟨⟨0, fun k _ => by unfold substm; exact ite_eq_left q⟩, hv, rfl, by rw [m1]; exact hp⟩, st1⟩
  have hd : ¬ vdOf fs v ≤ lminOf τ := fun c => q (by show nw _ ≤ nw _; rw [BitVec.le_def, nw_toNat (by omega), nw_toNat h32]; exact c)
  obtain ⟨y, y1, y2⟩ := st1.pre.bump hV hS hσ (by rw [m1]; exact hp)
  refine wp_ev (a := y) (by exact y1) (wp_ite (fun _ => wp_throw (hX _)) fun hc => ?_)
  obtain ⟨g, y3, y4⟩ := y2 hc
  refine wp_upd (m := upd1 s1.mem SUBG (y + 1)) (by exact y3) (wp_popS ?_)
  refine wp_callC (N := s1.clock) (Nat.le_refl _) (fun hc => substm_go_at hlm h32 hV hS _ _ _ _ _ _ _ v hc y4.pre.dec (fun _ q => nomatch q) hv) ?_
  rintro _ s2 k2 ⟨r, mm, fs2, I2, ty2, a1, ⟨K, a2⟩, a3, rfl⟩
  exact wp_pure ⟨r, fs2, I2, ty2, ⟨⟨K, fun k hk => by
    unfold substm; dsimp only; rw [ite_eq_right (show ¬ vdOf fs v ≤ τ.foldl _ _ from hd), show substGo τ (τ.foldl _ _) k v [] fs = _ from a2 k hk]⟩, a3, rfl, a1.pre.tab.2.prs⟩,
    (st1.trans' (y4.trans' a1)).svc a1.pre.tab.1⟩

/-- The word of a λ-type is not the word of a value. -/
theorem EPre.T_ne (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n f dn bn : Nat} (h0 : I.T n f ≠ 0) (hn : nodeRow fs n = some (.lam dn bn)) {v : Nat} (hv : VOK fs v) :
    I.T n f ≠ I.V v := fun e => by
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  obtain ⟨a, b⟩ := h.vtag hv.1 hr
  have q := (h.lmRd h0 hn).tag
  rw [e, a] at q
  exact tagW_ne10 b (Option.some.inj q)

theorem EPre.T_lt (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) {n f : Nat} (h0 : I.T n f ≠ 0) : (I.T n f).toNat < 2 ^ 32 := by
  obtain ⟨cells, hp, -⟩ := h.far
  obtain ⟨S, F, hM⟩ := hp.evm.mach
  obtain ⟨a2, a3, a4, -⟩ := hM.st.taux h0
  omega

/-- **The memo has no entry for a λ-type.** -/
theorem sub_getT_wp {g : Nat} {mm : Memo} (h : EPre (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s I fs) {n f dn bn : Nat} (h0 : I.T n f ≠ 0)
    (hn : nodeRow fs n = some (.lam dn bn)) : wp (Nm.l_tab_get C nSUB.d (pair (nw g) (I.T n f))) (fun x s' => x = 0 ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi) X s := by
  obtain ⟨u, f1, f2, -⟩ := h.tab.2.map
  have hl := h.T_lt h0
  have hg := h.tab.2.lt; have hg0 := h.tab.2.pos
  have en : (nw g).toNat = g := nw_toNat (by omega)
  have ek : (pair (nw g) (I.T n f)).toNat = g * 2 ^ 32 + (I.T n f).toNat := by rw [pair_toNat (by omega) hl, en]
  refine (T64.tab_get_wp (laySUB hD) f1 (fun e => ?_)).imp ?_ fun _ _ _ q => q
  · rw [e] at ek; have : (0 : W).toNat = 0 := rfl; omega
  rintro x s' ⟨rfl, h2, h3⟩
  refine ⟨Decidable.byContradiction fun c => ?_, h2, h3⟩
  rcases f2 _ c with e | ⟨v, r, e1, e2⟩
  · rw [ek] at e; omega
  · have hv := (h.tab.2.mok _ (assoc_inM e1)).1
    exact h.T_ne h0 hn hv (Memo.pair_inj (by omega) hl (by omega) (h.V_lt hv) e2).2

/-- An entry for a λ-type: the memo is done with. -/
theorem sub_putT_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hS : SubIn C T) {g : Nat} {mm : Memo} (h : EPre (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s I fs)
    {t w : W} (ht : t.toNat < 2 ^ 32) :
    wp (Nm.l_tab_put C nSUB.d (pair (nw g) t) w) (fun _ s' => EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs ty s' I fs ∧ PairsAt C s'.mem I.V ps τ) X s := by
  obtain ⟨u, f1, f2, -⟩ := h.tab.2.map
  have hg := h.tab.2.lt; have hg0 := h.tab.2.pos
  have en : (nw g).toNat = g := nw_toNat (by omega)
  have ek : (pair (nw g) t).toNat = g * 2 ^ 32 + t.toNat := by rw [pair_toNat (by omega) ht, en]
  have hh : DropOk s.ffi relName := by obtain ⟨_, hq, -⟩ := h.far; exact hq.evm.hint
  refine (T64.tab_put_wp hX (laySUB hD) f1 (fun e => ?_) hh).imp ?_ fun _ _ _ q => q
  · rw [e] at ek; have : (0 : W).toNat = 0 := rfl; omega
  rintro _ s' ⟨h1, h2, h3⟩
  have ho : ∀ q, ¬ SubOwn q → s'.mem q = s.mem q := fun q hq => h3 q fun c => hq (.inl c)
  have hS' : ¬ T64.Own nSUB.d nSUB.p 26 SUBG := by unfold T64.Own; decide
  have hR : SubRep C s'.mem := by
    refine ⟨_, g, h2, (h3 _ hS').trans h.tab.2.gen, hg, fun k hk => ?_⟩
    unfold T64.fset at hk
    split at hk
    · rename_i e; rw [e, ek]; omega
    · rcases f2 k hk with q | ⟨v, r, q1, rfl⟩
      · exact Nat.le_of_lt q
      · exact Nat.le_of_eq (subKey_hi hg (h.V_lt (h.tab.2.mok _ (assoc_inM q1)).1))
  exact ⟨h.own hV h1 (fun q hq => ⟨hq.sep.1, hq.sep.2.1, hq.sep.2.2.1, hq.sep.2.2.2.1⟩) ho (hS.put h.tab.1 h1 hR ho), h.tab.2.prs.frame (fun _ _ => rfl) fun q hq => ho q hq.sub⟩

set_option maxHeartbeats 2000000 in
/-- **`substm` at a λ-type** is `substFr` on its frame. -/
theorem substm_lam_wp (hV : EnvN (lvlSvc hctx hD hX slot S)) (hS : SubIn C T) (h : EPre (lvlSvc hctx hD hX slot S) T nn ty b s I fs) (hσ : SigOK fs τ) (hp : PairsAt C s.mem I.V ps τ)
    {n f dn bn : Nat} (h0 : I.T n f ≠ 0) (hn : nodeRow fs n = some (.lam dn bn)) :
    wp (Nm.l_substm C (I.T n f) ps (nw τ.length)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (fun f2 fs' I' =>
      (∃ K, ∀ k, K ≤ k → substFr τ k f fs = .ok (f2, fs')) ∧ x = I'.T n f2 ∧ TyR I' fs' (.lamTy n f2) ∧ PairsAt C s'.mem I'.V ps τ) s') X s := by
  obtain ⟨h32, hlm⟩ := lminOf_le τ
  have hvd := h.nvals
  have hR := h.lmRd h0 hn
  obtain ⟨fr, hfr⟩ := hR.fr
  have hfl := (Array.getElem?_eq_some_iff.mp hfr).1
  have e1 := hR.dep
  have e2 := (h.fdep hfl).2
  have hwf := h.wf
  have hsl : ∀ x ∈ fr.slots, x < fs.vals.size := (hwf.frames f fr hfr).2
  have hE : ∀ {T' : RestSvc σ (lvlSvc hctx hD hX slot S).A} {b' m φ ty' s' I' fs'}, EStep (lvlSvc hctx hD hX slot S) T' nn ty b' m φ I fs ty' s' I' fs' → I'.T n f = I.T n f := fun q => q.ext.T n f h0
  show wp (Nm.s_substm C _ _ _).1 _ _ _
  dsimp only [Nm.s_substm]
  refine wp_retS (wp_seqS (lmin_wp hp fun c s1 m1 m2 m3 => ?_))
  have st1 := (EStep.refl h).at m1 m2
  refine wp_ev (a := nw (fvdOf fs f)) (by show ld32 C s1.mem _ = _; rw [m1]; exact e1) (wp_ite (fun q => ?_) fun q => ?_)
  · have q : nw (fvdOf fs f) ≤ nw (lminOf τ) := q
    rw [BitVec.le_def, nw_toNat (by omega), nw_toNat h32] at q
    have hlow : ∀ x ∈ fr.slots, x ≠ 0 → vdOf fs x ≤ lminOf τ := fun x hx _ => Nat.le_trans (by
      unfold vdOf fvdOf; rw [NM.L2.absF_of hfr]; exact NM.L2.vd_le_vds (List.mem_map.mpr ⟨x, hx, rfl⟩)) q
    obtain ⟨K, hK⟩ := (Gos.low (τ := τ) (mm := []) hlow).ok
    exact wp_pure ⟨f, fs, I, ty, ⟨⟨K, fun k hk => by
      unfold substFr; rw [hfr]; dsimp only; rw [show substGos τ (τ.foldl _ _) k fr.slots [] fs = _ from hK k hk]
      exact NM.L2.internF_stored hfr fun i j a1 a2 => hwf.fnodup i j fr a1 a2⟩, rfl, ⟨h0, dn, bn, hn⟩, by rw [m1]; exact hp⟩, st1⟩
  obtain ⟨y, y1, y2⟩ := st1.pre.bump hV hS hσ (by rw [m1]; exact hp)
  refine wp_ev (a := y) (by exact y1) (wp_ite (fun _ => wp_throw (hX _)) fun hc => ?_)
  obtain ⟨g, y3, y4⟩ := y2 hc
  refine wp_upd (m := upd1 s1.mem SUBG (y + 1)) (by exact y3) (wp_popS ?_)
  have hq : ¬ nw (fvdOf fs f) ≤ nw (lminOf τ) := q
  generalize hs2 : ({ s1 with mem := upd1 s1.mem SUBG (y + 1) } : St σ) = s2 at y4
  have h2 := y4.pre
  have hR2 := h2.lmRd h0 hn
  refine wp_callC (N := s2.clock) (by rw [← hs2]; exact Nat.le_refl _) (Q' := fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s2.mem s2.ffi I fs (fun f2 fs' I' =>
      (∃ K, ∀ k, K ≤ k → substFr τ k f fs = .ok (f2, fs')) ∧ x = I'.T n f2 ∧ TyR I' fs' (.lamTy n f2) ∧ PairsAt C s'.mem I'.V ps τ) s') (fun hc => ?_) ?_
  rotate_left
  · rintro x s3 k3 ⟨f2, fs2, I2, ty2, a1, a2⟩
    exact wp_pure ⟨f2, fs2, I2, ty2, a1, (st1.trans' y4).trans' a2⟩
  have hc : s2.dec.clock ≤ s2.clock := Nat.sub_le _ _
  have h2 := h2.dec
  unfold Fd; rw [Nm.F_substm_go hctx]
  show wp (Nm.l_substm_go C (I.T n f) ps (nw τ.length) (nw (lminOf τ))) _ _ _
  dsimp only [Nm.l_substm_go, Nm.s_substm_go]
  refine wp_ev (a := nw (fvdOf fs f)) (by exact hR2.dep) (wp_ite (fun q => absurd q hq) fun _ => ?_)
  refine wp_ev (a := 10) (by exact hR2.tag) (wp_retS (wp_seqS (wp_ite (fun q => absurd (show (10 : W) = 7 from q) (by decide)) fun _ => wp_pure ?_)))
  refine wp_ite (fun q => absurd (show (10 : W) < 8 from q) (by decide)) fun _ => ?_
  refine wp_ev (a := nw g) (by show ld64 C s2.mem SUBG = _; rw [ld64, ite_eq_left (subg_dom hD)]; exact congrArg some h2.tab.2.gen) (wp_popS ?_)
  refine wp_callC (N := s2.clock) hc (fun _ => by
    show wp (Nm.l_tab_get C nSUB.d (pair (nw g) (I.T n f))) _ _ _
    exact sub_getT_wp h2.dec h0 hn) ?_
  rintro _ s3 k3 ⟨rfl, m4, m5⟩
  have st3 := (EStep.refl h2).at m4 m5
  refine wp_ite (fun _ => ?_) fun q => absurd rfl q
  refine wp_popS (wp_seqS (wp_ite (fun q => absurd (show (10 : W) = 11 from q) (by decide)) fun _ => wp_ite (fun q => absurd (show (10 : W) = 12 from q) (by decide)) fun _ => ?_))
  refine (clo_wp (w := 0) (key := pair (nw g) (I.T n f)) (t := 10) hlm h32 hV (substm_go_at hlm h32 hV hS _) k3 st3.pre (fun _ q => nomatch q) (V0 := I.T n f) (n := n) hfr (st3.pre.lmRd h0 hn).wf
    (P := fun _ f2 fs3 y fs4 I4 => fs4 = fs3 ∧ y = I4.T n f2 ∧ TyR I4 fs4 (.lamTy n f2)) (fun m2 b2 ty3 s5 I3 fs3 h5 => ?_) fun m2 b2 ty3 s5 I3 fs3 f2 h5 hnf => ?_).imp ?_ fun _ _ _ q => q
  · have e : I3.T n f = I.T n f := h5.ext.T n f h0
    rw [← e]; exact (h5.pre.lmRd (by rw [e]; exact h0) (nodeRow_le h5.le hn)).wn
  · obtain ⟨fr2, o1, -⟩ := hnf.ok
    refine (lamty_wp hV h5.pre (vd := 0) (nodeRow_le h5.le hn) hR.nlt (Array.getElem?_eq_some_iff.mp o1).1).imp ?_ fun _ _ _ q => q
    rintro y s' ⟨u, fs4, I4, ty4, ⟨rfl, a1, a2⟩, a3⟩
    exact ⟨0, fs4, I4, ty4, ⟨rfl, a1, a2⟩, a3⟩
  rintro r' s4 ⟨k4, m2, f2, fs3, y, fs4, I4, ty4, ⟨⟨ys, fs2, z1, z2, -⟩, -, -⟩, ⟨rfl, rfl, z3⟩, z4, rfl⟩
  refine wp_seqS (wp_callC (N := s2.clock) k4 (fun _ => by
    show wp (Nm.l_tab_put C nSUB.d (pair (nw g) (I.T n f)) (I4.T n f2)) _ _ _
    exact sub_putT_wp hV hS z4.pre.dec (h.T_lt h0)) ?_)
  rintro _ s5 k5 ⟨z5, z6⟩
  obtain ⟨K, hK⟩ := z1.ok
  refine wp_pure (wp_pure ⟨f2, fs4, I4, ty4, ⟨⟨K, fun k hk => ?_⟩, rfl, z3, z6⟩, (st3.trans' z4).trans' z5⟩)
  unfold substFr; rw [hfr]; dsimp only; rw [show substGos τ (τ.foldl _ _) k fr.slots [] fs = _ from hK k hk]; exact z2
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.substm_wp
#print axioms ConPanqueque.Lift.Stores.substm_lam_wp
