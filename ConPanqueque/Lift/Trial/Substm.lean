import ConPanqueque.Lift.Trial.SubstmD

/-!
# Trial: the substitution

**`substm_go_at`**: `substm_go` is the model's `substGo`.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (align8_toNat ld32_congr addK slot4 slot4_toNat slot4_succ slot4_shift ne_of_toNat relName lo32_small optW pair pair_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl
open NM.L2 (internF internV AtomOps State VOK VRec Memo SigOK MemoOK vdOf fvdOf)

variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}
  {g : Nat} {ps : W} {τ : List (Nat × Nat)} {lm : Nat}

/-- **The search in the list of pairs.** -/
theorem look_wp {s : St σ} {V : Nat → W} (h : PairsAt C s.mem V ps τ) {l : Nat} (hl : l < 2 ^ 32) {R : List W} {Q : SR → St σ → Prop}
    (h1 : ∀ u s', NM.look τ l = some u → s'.mem = s.mem → s'.ffi = s.ffi → Q (.retv (V u)) s')
    (h2 : ∀ c s', NM.look τ l = none → s'.mem = s.mem → s'.ffi = s.ffi → s'.clock ≤ s.clock → Q (.norm ((ps + nw τ.length <<< (3 : Nat)) :: c :: nw l :: R)) s') :
    wp (PM.while (fun x _ => some (if x.getD 1 0 < x.getD 0 0 then 1 else 0)) (fun x => PM.ev (fun s => ld32 C s.mem (x.getD 1 0)) fun v =>
      if v = x.getD 2 0 then PM.ev (fun s => ld32 C s.mem (x.getD 1 0 + 4)) fun w => PM.pure (SR.retv w) else PM.pure (SR.norm (x.set 1 (x.getD 1 0 + 8))))
      ((ps + nw τ.length <<< (3 : Nat)) :: ps :: nw l :: R)) Q X s := by
  have hlo := h.lo; have hhi := h.hi
  have e8 : ps + nw τ.length <<< (3 : Nat) = ps + BitVec.ofNat 64 (8 * τ.length) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, nw_toNat (by omega), BitVec.toNat_ofNat]; omega
  refine wp_while (fun vs s' => ∃ i, i ≤ τ.length ∧ vs = (ps + nw τ.length <<< (3 : Nat)) :: (ps + BitVec.ofNat 64 (8 * i)) :: nw l :: R ∧ s'.mem = s.mem ∧ s'.ffi = s.ffi ∧
    s'.clock ≤ s.clock ∧ NM.look τ l = NM.look (τ.drop i) l) ?_ ⟨0, Nat.zero_le _, by rw [show ps + BitVec.ofNat 64 (8 * 0) = ps from BitVec.add_zero ps], rfl, rfl, Nat.le_refl _, rfl⟩
  rintro vs s1 ⟨i, hi, rfl, m1, m2, m3, m4⟩
  have clt : (ps + BitVec.ofNat 64 (8 * i) < ps + nw τ.length <<< (3 : Nat)) ↔ i < τ.length := by rw [e8, BitVec.lt_def, h.nat hi, h.nat (Nat.le_refl _)]; omega
  refine ⟨_, rfl, fun q => ?_, fun q => ?_⟩
  · have : ¬ i < τ.length := fun d => by
      have q : (if ps + BitVec.ofNat 64 (8 * i) < ps + nw τ.length <<< (3 : Nat) then (1 : W) else 0) = 0 := q
      rw [ite_eq_left (clt.mpr d)] at q; exact absurd q (by decide)
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt this)] at m4
    exact h2 _ s1 m4 m1 m2 m3
  have hi' : i < τ.length := Decidable.byContradiction fun d => q (ite_eq_right fun q => d (clt.mp q))
  have hx : τ[i]? = some τ[i] := List.getElem?_eq_getElem hi'
  have hdr : τ.drop i = τ[i] :: τ.drop (i + 1) := List.drop_eq_getElem_cons hi'
  generalize τ[i] = p at hx hdr
  obtain ⟨lp, u⟩ := p
  obtain ⟨r1, r2⟩ := h.rd i _ hx
  have hlp : lp < 2 ^ 32 := h.lv _ (List.mem_of_getElem? hx)
  rw [hdr, NM.look] at m4
  refine wp_ev (a := nw lp) (by show ld32 C s1.mem _ = _; rw [m1]; exact r1) (wp_ite (fun q => ?_) fun q => wp_pure ⟨i + 1, hi', ?_, m1, m2, Nat.le_trans (Nat.sub_le _ _) m3, ?_⟩)
  · have q := nw_inj hlp hl q
    rw [ite_eq_left q.symm] at m4
    exact wp_ev (a := V u) (by show ld32 C s1.mem _ = _; rw [m1]; exact r2) (wp_pure (h1 u _ m4 m1 m2))
  · have : ps + BitVec.ofNat 64 (8 * i) + 8 = ps + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add (8 * i) 8).symm
    rw [← this]; rfl
  · rw [m4, ite_eq_right fun e => q (by rw [e]; rfl)]

set_option maxHeartbeats 2000000 in
/-- **`substm_go`.** -/
theorem substm_go_at (hlm : ∀ p ∈ τ, lm ≤ p.1) (hlm32 : lm < 2 ^ 32) (hV : EnvN (lvlSvc hctx hD hX slot S)) (hS : SubIn C T) : ∀ N, SubAt T g ps τ lm nn N := by
  intro N
  induction N with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ N hG =>
  intro ty b s I fs mm v hN h hm hv
  have hN : s.clock ≤ N := Nat.le_of_lt_succ hN
  have hvd := h.nvals
  obtain ⟨e1, e2⟩ := h.vdep hv
  unfold Fd; rw [Nm.F_substm_go hctx]
  show wp (Nm.l_substm_go C (I.V v) ps (nw τ.length) (nw lm)) _ _ _
  dsimp only [Nm.l_substm_go, Nm.s_substm_go]
  refine wp_ev (a := nw (vdOf fs v)) (by exact e1) (wp_ite (fun q => wp_pure ?_) fun q => ?_)
  · have q : nw (vdOf fs v) ≤ nw lm := q
    rw [BitVec.le_def, nw_toNat (by omega), nw_toNat hlm32] at q
    exact ⟨v, mm, fs, I, ty, .refl h, .low q, hv, rfl⟩
  have hd : ¬ vdOf fs v ≤ lm := fun c => q (by show nw _ ≤ nw _; rw [BitVec.le_def, nw_toNat (by omega), nw_toNat hlm32]; exact c)
  clear q
  have hr : fs.vals[v]? = some (fs.vals[v]'hv.2) := Array.getElem?_eq_getElem hv.2
  generalize fs.vals[v]'hv.2 = r at hr
  obtain ⟨ht, hrg⟩ := h.vtag hv.1 hr
  refine wp_ev (a := tagW r) (by exact ht) (wp_retS (wp_seqS (wp_ite (fun q => ?_) fun q7 => wp_pure ?_)))
  · obtain ⟨l, vt, rfl⟩ := tagW_var hrg q
    have hl : l < 2 ^ 32 := hrg.1
    refine wp_ev (a := nw l) (by exact (h.vrow hv.1 hr rfl).1) (wp_popS (wp_seqS (look_wp (V := I.V) h.tab.2.prs hl (fun u s' e m1 m2 => ?_) fun c s' e m1 m2 m3 => ?_)))
    · refine ⟨u, mm, fs, I, ty, (EStep.refl h).at m1 m2, ?_, h.tab.2.sig _ (NM.look_mem e), rfl⟩
      have := Go.var (τ := τ) (mm := mm) hd hr; rw [e] at this; exact this
    · refine wp_pure ⟨v, mm, fs, I, ty, (EStep.refl h).at m1 m2, ?_, hv, rfl⟩
      have := Go.var (τ := τ) (mm := mm) hd hr; rw [e] at this; exact this
  refine wp_ite (fun q => wp_pure ⟨v, mm, fs, I, ty, .refl h, .atom hd hr ?_, hv, rfl⟩) fun q8 => ?_
  · have q : tagW r < 8 := q
    cases r <;> first | rfl | (exact absurd rfl q7) | exact absurd q (by simp only [tagW]; decide)
  have ha : isAtomR r = false := by
    have q8 : ¬ tagW r < 8 := q8
    cases r with
    | none => exact absurd (show (0 : W) < 8 by decide) q8
    | sort l => exact absurd (show (1 : W) < 8 by decide) q8
    | const c ls => exact absurd (show (6 : W) < 8 by decide) q8
    | lit k x =>
      refine absurd ?_ q8
      have := hrg.2.1
      show nw k < 8; rw [BitVec.lt_def, nw_toNat (by omega)]; show k < 8; omega
    | _ => rfl
  have hnv : ∀ n f, r ≠ .var n f := fun n f e => q7 (by rw [e]; rfl)
  refine wp_ev (a := nw g) (by show ld64 C s.mem SUBG = _; rw [ld64, ite_eq_left (subg_dom hD), h.tab.2.gen]) (wp_popS ?_)
  refine wp_callC (N := N) hN (fun _ => by
    show wp (Nm.l_tab_get C nSUB.d (subKey I g v)) _ _ _
    exact sub_get_wp h.dec hv) ?_
  rintro _ s1 k1 ⟨rfl, m1, m2⟩
  have st1 : EStep (lvlSvc hctx hD hX slot S) (T.subM C hD g ps τ mm) nn ty b s.mem s.ffi I fs ty s1 I fs := (EStep.refl h).at m1 m2
  cases hno : NM.assoc v mm with
  | some u =>
    have hu := (h.tab.2.mok _ (assoc_inM hno)).2
    exact wp_ite (fun q => absurd q (h.V_ne hu)) fun _ => wp_pure ⟨u, mm, fs, I, ty, st1, .hit hd hr ha hnv hno, hu, rfl⟩
  | none =>
  refine wp_ite (fun _ => ?_) fun q => absurd rfl q
  refine wp_popS (wp_seqS ?_)
  refine wp.imp (Q := BrRes T g ps τ lm nn ty b s1.mem s1.ffi I fs v mm N 0 (subKey I g v) [tagW r, I.V v, ps, nw τ.length, nw lm]) ?_ ?_ fun _ _ _ q => q
  · refine wp_ite (fun q => ?_) fun q11 => wp_ite (fun q => ?_) fun q12 => ?_
    · obtain ⟨hf, as, rfl⟩ := tagW_app hrg q
      exact sub_app_wp hlm hV hG k1 st1.pre hm hv hd hno hr
    · obtain ⟨sn, i, x, rfl⟩ := tagW_proj hrg q
      exact sub_proj_wp hV hG k1 st1.pre hm hv hd hno hr
    · obtain ⟨c, n, f, hc, rfl⟩ : ∃ c n f, IsClo c ∧ r = c n f := by
        cases r with
        | lam n f => exact ⟨_, n, f, .inl rfl, rfl⟩
        | pi n f => exact ⟨_, n, f, .inr (.inl rfl), rfl⟩
        | thunk n f => exact ⟨_, n, f, .inr (.inr rfl), rfl⟩
        | var n f => exact absurd rfl (hnv n f)
        | app h as => exact absurd rfl q11
        | proj s i x => exact absurd rfl q12
        | _ => exact nomatch ha
      exact sub_clo_wp hlm hlm32 hV hG k1 st1.pre hm hv hd hno hc hr rfl
  rintro _ s2 ⟨k2, u, m3, fs2, I2, ty2, a1, a2, a3, rfl⟩
  have ek : subKey I g v = subKey I2 g v := by unfold subKey; rw [a1.ext.V v hv.2]
  refine wp_seqS (wp_callC (N := N) k2 (fun _ => by
    show wp (Nm.l_tab_put C nSUB.d (subKey I g v) (I2.V u)) _ _ _
    rw [ek]; exact sub_put_wp hV hS a1.pre.dec (vokUp a1.le hv) a3) ?_)
  intro _ s3 k3 a4
  exact wp_pure (wp_pure ⟨u, _, fs2, I2, ty2, (st1.trans' a1).trans' a4, a2, a3, rfl⟩)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.look_wp
#print axioms ConPanqueque.Lift.Stores.substm_go_at
