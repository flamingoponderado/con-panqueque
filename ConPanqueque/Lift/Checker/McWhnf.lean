import ConPanqueque.Lift.Checker.McWref

/-!
# Lift/Checker/McWhnf: the machine's entry

**`mAt_of`**: `m_whnf` gives a value that the machine's rules lead to, and the engine's model follows it.
-/
namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)
variable {σ : Type}

cut_def mwDe := Nm.s_m_whnf at m r m m

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N v0 : Nat}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State}

/-- Whether the result is a definition that is applied to arguments; the answer does not matter for what is proved. -/
theorem mwDe_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (h : MPre (lvlSvc hctx hD hX slot S) T nn ty b (virt s) I fs) (hmd : s.mem MDc = 0 ∨ s.mem MDc = 1) {k a : W} {R : Val} (hR : RefM ty.pool.ms.at_ I fs k R) :
    wp (mwDe C a k) (fun r s' => s' = s ∧ ∃ d, r = .norm [d, k, a]) X s := by
  have hA := h.actA H hmd
  have gD : MDc.toNat = 68719479312 := rfl
  dsimp only [mwDe]
  refine wp_ite (fun q => ?_) fun _ => wp_pure ⟨rfl, 0, rfl⟩
  have q : (k >>> (30 : Nat)).toNat = 1 := congrArg BitVec.toNat q
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at q
  obtain ⟨i, z, V, hi, ew, hσ⟩ : ∃ i z V, i < 2 ^ 29 ∧ k = cref i ∧ ty.pool.ms.at_ i = some ⟨.cell V, z⟩ := by
    cases hR with
    | lit h1 h2 => omega
    | cell hi hx hs => exact ⟨_, _, _, hi, hx, hs⟩
    | val hv hx => have := (h.pre.v28 hv).2; rw [← hx] at this; omega
  obtain ⟨σm, mp, ep, sh, hle, hW, hp⟩ := h.open H.ma
  obtain ⟨hob, -, -, hzz⟩ := hW.at (hle _ _ hσ)
  have hzz : i + z ≤ mp := hzz
  have hhi := hW.hi
  have em : (265214230528 : W) + (k &&& 1073741823) <<< (3 : Nat) = MA i 0 := by rw [ew]; exact madr hi
  rw [em, MA4 hi]
  have ld : ∀ {q x : W}, q.toNat % 4 = 0 → 265214230528 ≤ q.toNat → ld32 C (virt s).mem q = some x → ld32 C s.mem q = some x := fun {q x} h4 hq h => by
    have := Memo.align8_toNat q
    rw [← h]; exact ld32_congr h4 (upd1_ne _ _ (ne_of_toNat (by omega))).symm
  have en : ∀ j, j < 8 → (MA i j).toNat = 265214230528 + 8 * i + 4 * j := fun j hj => MA_toNat (by omega)
  rcases hob with ⟨-, ⟨k', x, y, rr, nd, ii, l, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩⟩ | ⟨c, ls, rr, as, Es, v1, v2, v3, v4, v5, v6, hc, hls, hls', hz, hRE, v7, -⟩
  · have hk2 : k' ≠ 2 := by
      rintro rfl
      rcases v9 with ⟨q | q, -⟩ | ⟨q, -⟩ | ⟨q | q | q, -⟩ <;> exact absurd q (by decide)
    exact wp_ev (a := k') (by exact ld (by rw [en _ (by decide)]; omega) (by rw [en _ (by decide)]; omega) v1) (wp_ite (fun q => absurd q hk2) fun _ => wp_pure ⟨rfl, 0, rfl⟩)
  · obtain ⟨w, w1, q⟩ := H.ct _ _ _ _ _ hA.tab c hc
    exact wp_ev (a := 2) (by exact ld (by rw [en _ (by decide)]; omega) (by rw [en _ (by decide)]; omega) v1) (wp_ite (fun _ => wp_ev (a := nw c) (by exact ld (by rw [en _ (by decide)]; omega) (by rw [en _ (by decide)]; omega) v2)
      (wp_ev (a := w) (by exact w1) (wp_ev (a := nw (fs.ct c).kind) (by exact q.kind.1) (wp_ite (fun _ => wp_pure ⟨rfl, 1, rfl⟩) fun _ => wp_pure ⟨rfl, 0, rfl⟩)))) fun q => absurd rfl q)

theorem mw_at (H : McE C X hctx hD hX slot S Lp Rl T nn) (wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) :
    MwAt (lvlSvc hctx hD hX slot S) T Sx nn N := by
  intro ty b s I fs v hl hp hW hf
  have hN : s.clock ≤ N := Nat.le_of_lt hl
  have hwf := hp.wf
  have hv := hW.1
  have gD : MDc.toNat = 68719479312 := rfl
  have dD : C.dom MDc = true := H.dom _ (by omega) (by omega) (by omega)
  have own : MaOwn MDc := .inr (.inl (by omega))
  unfold Nm.l_m_whnf
  show wp (Nm.s_m_whnf C _).1 _ _ _
  dsimp only [Nm.s_m_whnf]
  refine wp_retS (wp_callC hN (fun hc => by
    rw [Fd_mwref hctx]
    exact wref_wp (N := N) (Sx := Sx) (v0 := v) (s := s.dec) H wg M hp.dec hv (Nat.le_of_lt hc) hv hf (.start v fs)) ?_)
  rintro k s2 hc2 ⟨c1, -, a5, a6, s1, σm, f1, f2, f3, f4, ty3, I3, fs3, hm3, R, hR, hF⟩
  have c1 : s2.mem MDc = s.mem MDc := c1
  have a5 : s.mem MDc = if ty.pool.ms.md then 1 else 0 := a5
  have hmd : s2.mem MDc = 0 ∨ s2.mem MDc = 1 := by
    rw [c1, a5]; cases ty.pool.ms.md
    · exact .inl rfl
    · exact .inr rfl
  refine wp_popS (wp_seqS ((mwDe_wp H hm3.pre hmd hR).imp ?_ fun _ _ _ q => q))
  rintro _ s2' ⟨rfl, d, rfl⟩
  have hrea3 : Rea v fs3 R := ((Rea.start v fs).later hv hm3.later hwf).fact hF
  refine wp_ev (a := s2'.mem MDc) (by show ld64 C s2'.mem MDc = _; unfold ld64; exact ite_eq_left dD) (wp_upd (m := upd1 s2'.mem MDc 1) (by unfold st64; exact ite_eq_left dD) (wp_popS (wp_callC (N := N) (s := virt s2') hc2 (fun hc => by
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [Fd_mrb hctx]
    exact M.rb v ty3 b (virt s2').dec I3 fs3 k R ⟨hc, hm3.pre.dec, hm3.vok hv⟩ hR hrea3) ?_)))
  rintro x s4 hc4 ⟨ty4, I4, fs4, hm4, u, hu, rfl, hu2⟩
  have m4 := hm4.pre.mem1 H
  refine wp_upd (m := upd1 s4.mem MDc (s2'.mem MDc)) (by unfold st64; exact ite_eq_left dD) ?_
  show wp _ _ X (⟨upd1 s4.mem MDc (s2'.mem MDc), s4.clock, s4.ffi⟩ : St σ)
  generalize hs5 : (⟨upd1 s4.mem MDc (s2'.mem MDc), s4.clock, s4.ffi⟩ : St σ) = s5
  have e1 : (virt s5).mem = s4.mem := by
    rw [← hs5]; unfold virt; funext q
    by_cases e : q = MDc
    · subst e; dsimp only; rw [upd1_self, m4]
    · dsimp only; rw [upd1_ne _ _ e, upd1_ne _ _ e]
  have e2 : s5.ffi = s4.ffi := by rw [← hs5]
  have e3 : s5.clock ≤ N := by rw [← hs5]; exact hc4
  have e4 : s5.mem MDc = s2'.mem MDc := by rw [← hs5]; exact (upd1_self s4.mem MDc (s2'.mem MDc))
  have e5 : ∀ q, ¬ MaOwn q → s5.mem q = s4.mem q := fun q hq => by rw [← hs5]; exact upd1_ne _ _ fun c => hq (by rw [c]; exact own)
  have h5 := (hm4.pre.same (Sx := Sx) (v0 := v) (s' := virt s5) b e1 e2).pre
  have hm := hm3.trans hm4 (Nat.le_refl _)
  have hA : EPre (lvlSvc hctx hD hX slot S) T nn (ty4.mpin ty.pool.ms) b s5 I4 fs4 := h5.act H ((f3.trans hm3.pm).trans hm4.pm) (e4.trans (c1.trans a5)) a6
  have hb : b.toNat ≤ 148176371712 := by have := hp.top.hi; have e : SSE = 148176367616 := rfl; omega
  have est : EStep (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs (ty4.mpin ty.pool.ms) s5 I4 fs4 :=
    ⟨by rw [e2, show s.ffi = s1.ffi from f1.symm]; exact hm.sf, hm.ext, hm.nodes, hm.grow, hm.le, ⟨hm.sp, by show (⟨ty4.pool.w, ty.pool.ms⟩ : Pinned) = ty.pool; rw [hm.pw]; rfl⟩, hA,
      ((Keep.own hb f2).trans hm.keep (Nat.le_refl _)).trans (Keep.own hb e5) (Nat.le_refl _)⟩
  have hF5 : Fact fs4 (absV fs4 v) (absV fs4 u) := by
    rw [hm.later.absV hwf hv.2]; exact (hm4.fact hm3.pre.pre.wf hF).trans hu2.fact
  have hrea5 : Rea v fs4 (absV fs4 u) := (hrea3.later (hm3.vok hv) hm4.later hm3.pre.pre.wf).fact hu2.fact
  have gen : ∀ (t : St σ) (hN : t.clock ≤ N) (e6 : t.mem = s5.mem) (e7 : t.ffi = s5.ffi) (hc : t.dec.clock < N), wp (Nm.l_whnf_g C (I4.V u)) (fun x s' => ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => MR (lvlOps slot) Sx v fs fs' ∧ VOK fs' r ∧ Fact fs' (absV fs' v) (absV fs' r) ∧ x = I'.V r) s') X t.dec := fun t hN e6 e7 hc => by
    refine (wg _ b t.dec I4 fs4 u hc (hA.at e6 e7) hu).imp ?_ fun _ _ _ x => x
    rintro x s6 ⟨r, fs6, I6, ty6, ⟨⟨g1, -⟩, g2, g3⟩, g4⟩
    have hl : Later fs4 fs6 := .of_le g4.le
    refine ⟨r, fs6, I6, ty6, ⟨hm.mr.trans (.red (hrea5.met ⟨hu, rfl⟩) g1), g2, ?_, g3⟩, est.trans (by rw [← show t.dec.mem = s5.mem from e6, ← show t.dec.ffi = s5.ffi from e7]; exact g4)⟩
    have hwf4 := hA.wf
    have hf1 : Fact fs6 (absV fs4 u) (absV fs6 r) := by
      rcases wn_row g1 with q | q
      · subst q; rw [hl.absV hwf4 hu.2]; exact .refl _ _
      · exact fun env _ => .hyp ⟨u, r, hl.vok hu, g2, q, hl.absV hwf4 hu.2, rfl⟩
    rw [hl.absV hwf4 (hm.vok hv).2]
    exact (hF5.later hl hwf4).trans hf1
  have fin : ∀ t : St σ, t.mem = s5.mem → t.ffi = s5.ffi → ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => MR (lvlOps slot) Sx v fs fs' ∧ VOK fs' r ∧ Fact fs' (absV fs' v) (absV fs' r) ∧ I4.V u = I'.V r) t := fun t e6 e7 => ⟨u, fs4, I4, _, ⟨hm.mr, hu, hF5, rfl⟩, est.at e6 e7⟩
  refine wp_ite (fun _ => ?_) fun _ => wp_popS (wp_callC (N := N) (s := s5) e3 (fun hc => by
    rw [Fd_whnf_g hctx]
    exact gen s5 e3 rfl rfl hc) fun x s6 _ h6 => wp_pure h6)
  obtain ⟨g, g1, -⟩ := (H.cfg hA.tab).natLit
  refine wp_ev (a := g) (by exact g1) (wp_popS (wp_seqI (fun ys t => ∃ x tl, ys = x :: tl ∧ ERes (lvlSvc hctx hD hX slot S) T nn ty b s.mem s.ffi I fs
      (fun r fs' I' => MR (lvlOps slot) Sx v fs fs' ∧ VOK fs' r ∧ Fact fs' (absV fs' v) (absV fs' r) ∧ x = I'.V r) t) ?_ ?_))
  · refine wp_ite (fun _ => wp_pure ⟨_, _, rfl, fin s5 rfl rfl⟩) fun _ => ?_
    refine wp_callC (N := N) (s := s5) e3 (fun _ => is_nat_succ_wp (s := s5.dec) H.ct.mj (Lit.CfgIn.succRd H.cfg) hA.dec hu) ?_
    rintro y s6 hc6 ⟨rfl, -⟩
    refine wp_ite (fun _ => wp_pure ⟨_, _, rfl, fin s5.dec rfl rfl⟩) fun _ => wp_popS (wp_callC (N := N) (s := s5.dec) hc6 (fun hc => by
      rw [Fd_whnf_g hctx]
      exact gen s5.dec hc6 rfl rfl hc) fun x s6 _ h6 => wp_pure ⟨_, _, rfl, h6⟩)
  rintro ys t ⟨x, tl, rfl, h6⟩
  exact wp_pure h6

/-- **The machine's functions**, for every number of calls. -/
theorem mk_all (H : McE C X hctx hD hX slot S Lp Rl T nn) : ∀ N, WfAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N → WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N → MK (lvlSvc hctx hD hX slot S) T Sx nn N
  | 0, _, _ => ⟨fun _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h.clk (Nat.not_lt_zero _)⟩
  | N + 1, hwf, hwg =>
    have h1 : WfAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N := fun ty b s I fs v h => hwf ty b s I fs v (Nat.lt_succ_of_lt h)
    have h2 : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N := fun ty b s I fs v h => hwg ty b s I fs v (Nat.lt_succ_of_lt h)
    have M := mk_all H N h1 h2
    ⟨rb_succ H M, close_succ H M, force_succ H h1 M, wref_succ H h2 M, stab_succ H M, run_succ H h2 M⟩

/-- **`m_whnf`**, given the general engine. -/
theorem mwAt_of (H : McE C X hctx hD hX slot S Lp Rl T nn) (wf : WfAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) :
    MwAt (lvlSvc hctx hD hX slot S) T Sx nn N := mw_at H wg (mk_all H N wf wg)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.mwAt_of
