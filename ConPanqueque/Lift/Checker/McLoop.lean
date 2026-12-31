import ConPanqueque.Lift.Checker.McRec

/-!
# Lift/Checker/McLoop: the machine's loop, and `m_run`
-/
namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)
variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {base : W} {P : Val}
  {ty : Gh} {m : W → W} {φ : HolFfiState σ} {I : IdMap} {fs : State}
  {ty' ty2 : Gh} {b' b2 kb : W} {I' I2 : IdMap} {fs' fs2 : State} {s' s2 : St σ} {ws ws2 : List W} {Ds Ds2 : List Val} {Cur Cur2 : Val} {tr : W}

local notation "RC" => RunC (X := X) hctx hD hX T Sx nn N v0 base P fs Lp Rl
local notation "RS" => RSt hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RI" => RunI hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RE" => RunE hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "NI" => NodeI hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "NQ" => NodeQ hctx hD hX T Sx nn N v0 base P ty m φ I fs
local notation "RQ" => RunQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)

local notation "CI" => ConI (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)
local notation "CQ" => ConQ (hctx := hctx) (hD := hD) (hX := hX) (T := T) (Sx := Sx) (nn := nn) (N := N) (v0 := v0) (base := base) (P := P) (ty := ty) (m := m) (φ := φ) (I := I) (fs := fs)


/-- **A constant.** -/
theorem runConst_wp (K : RC) {hkn : Nat} {r tr n e : W} {s1 : St σ} (h : RI tr (nw hkn) n e s1) (h2 : nw hkn ≠ 0) (h1 : nw hkn ≠ 1) {Q : SR → St σ → Prop} (hQ : RQ Q) :
    wp (runConst C [r, tr, base, nw hkn, n, e]) Q X s1 := by
  obtain ⟨ty', b', I', fs', ws, Ds, hkm, Hd, hS, ek, hH⟩ := h
  cases hH with
  | node _ => exact absurd ek h2
  | ref _ => exact absurd ek h1
  | @const _ c ls hk hc hls hls' =>
    have hP := hS.st.pre.pre
    have hhi := hS.top.hi
    have hbb := hS.hb
    have hlo := K.bt.lo
    have eS : SSE = 148176367616 := rfl
    have eB : SSBn = 143881404416 := rfl
    obtain ⟨w, w1, q⟩ := K.H.ct ty' _ _ _ _ hP.tab c hc
    have ena : (b' - base) >>> (2 : Nat) = nw ws.length := stk_cnt hbb (by omega)
    have hCI : CI (nw (fs'.ct c).kind) ((b' - base) >>> (2 : Nat)) b' tr (nw c) (nw ls) s1 := ⟨ty', b', I', fs', ws, Ds, c, ls, hS, hc, hls, hls', rfl, rfl, rfl, ena, rfl⟩
    have hQ' : CQ (popQ (fun vs => vs.tail.tail.tail) Q) := ⟨fun h => hQ.cont h, fun h => hQ.brk h⟩
    refine wp_ev (a := b') (by exact hP.ss.1) (wp_ev (a := w) (by exact w1) (wp_ev (by exact q.kind.1) (wp_popS ?_)))
    have r1 : ∀ {na r tr : W} {s' : St σ}, CI (nw (fs'.ct c).kind) na b' tr (nw c) (nw ls) s' → wp (constR1 C [nw (fs'.ct c).kind, na, b', r, tr, base, nw hkn, nw c, nw ls]) (popQ (fun vs => vs.tail.tail.tail) Q) X s' := fun {na r tr s'} h => by
      refine wp_seqI (fun ys s2 => ys = [nw (fs'.ct c).kind, na, b', r, tr, base, nw hkn, nw c, nw ls] ∧ CI (nw (fs'.ct c).kind) na b' tr (nw c) (nw ls) s2) (wp_ite (fun q6 => constRec_wp K h q6 ⟨fun h => hQ'.cont h, fun h => hQ'.brk h⟩ fun h => ⟨rfl, h⟩) fun _ => wp_pure ⟨rfl, h⟩) ?_
      rintro ys s2 ⟨rfl, h⟩
      refine wp_seqI (fun ys s2 => ys = [nw (fs'.ct c).kind, na, b', r, tr, base, nw hkn, nw c, nw ls] ∧ CI (nw (fs'.ct c).kind) na b' tr (nw c) (nw ls) s2) (wp_ite (fun _ => constCtor_wp K h ⟨fun h => hQ'.cont h, fun h => hQ'.brk h⟩ fun h => ⟨rfl, h⟩) fun _ => wp_pure ⟨rfl, h⟩) ?_
      rintro ys s2 ⟨rfl, h⟩
      exact constObj_wp K h hQ'
    refine wp_seqI (fun ys s2 => ∃ na r tr, ys = [nw (fs'.ct c).kind, na, b', r, tr, base, nw hkn, nw c, nw ls] ∧ CI (nw (fs'.ct c).kind) na b' tr (nw c) (nw ls) s2) (wp_ite (fun q2 => ?_) fun _ => wp_pure ⟨_, r, tr, rfl, hCI⟩) ?_
    rotate_left
    · rintro ys s2 ⟨na, r, tr, rfl, h⟩
      exact r1 h
    obtain ⟨c0, hb0⟩ : ∃ c0, ld8 C s1.mem (272730423296 + (nw c &&& 4095)) = some c0 := by
      obtain ⟨σm, mp, ep, sh, -, hW, -⟩ := hS.st.pre.open K.H.ma
      obtain ⟨o, o1, -⟩ := hW.fix.ot (c % 4096) (Nat.mod_lt _ (by decide))
      have e2 : otA (c % 4096) = 272730423296 + (nw c &&& 4095) := by
        apply BitVec.eq_of_toNat_eq
        rw [otA_nat (Nat.mod_lt _ (by decide)), BitVec.toNat_add, BitVec.toNat_and, nw_toNat (by omega), show (4095 : W).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (272730423296 : W).toNat = 272730423296 from rfl]; omega
      exact ⟨o, by rw [← e2]; exact o1⟩
    refine wp_ev (a := c0) (by exact hb0) ?_
    refine wp_seqI (fun ys s2 => ∃ r, ys = [nw (fs'.ct c).kind, (b' - base) >>> (2 : Nat), b', r, tr, base, nw hkn, nw c, nw ls] ∧ CI (nw (fs'.ct c).kind) ((b' - base) >>> (2 : Nat)) b' tr (nw c) (nw ls) s2)
      (defNat_wp K (hk := nw hkn) hCI q2 hb0 ⟨fun h => hQ'.cont h, fun h => hQ'.brk h⟩ fun h => ⟨_, rfl, h⟩) ?_
    rintro ys s2 ⟨r, rfl, h⟩
    exact defR1_wp K h q2 ⟨fun h => hQ'.cont h, fun h => hQ'.brk h⟩ fun h => ⟨_, _, _, rfl, h⟩

/-- **The loop's body.** -/
theorem runBody_wp (K : RC) {r tr hk n e : W} {s1 : St σ} (h : RI tr hk n e s1) {Q : SR → St σ → Prop} (hQ : RQ Q) : wp (runBody C [r, tr, base, hk, n, e]) Q X s1 := by
  have h0 := h
  obtain ⟨-, -, -, -, -, -, hkn, -, -, rfl, -⟩ := h
  have hQ' : ∀ J : List W → St σ → Prop, RQ (midQ J Q) := fun J => ⟨fun h => hQ.cont h, fun h => hQ.brk h⟩
  refine wp_seqI (fun ys s2 => ys = [r, tr, base, nw hkn, n, e] ∧ nw hkn ≠ 0 ∧ s2 = s1) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, q, rfl⟩) ?_
  · have q : nw hkn = 0 := q
    rw [q] at h0 ⊢
    exact runNode_wp K h0 (hQ' _)
  rintro ys s2 ⟨rfl, q0, rfl⟩
  refine wp_seqI (fun ys s3 => ys = [r, tr, base, nw hkn, n, e] ∧ nw hkn ≠ 1 ∧ s3 = s2) (wp_ite (fun q => ?_) fun q => wp_pure ⟨rfl, q, rfl⟩) ?_
  · have q : nw hkn = 1 := q
    rw [q] at h0 ⊢
    exact runRef_wp K h0 (hQ' _)
  rintro ys s3 ⟨rfl, q1, rfl⟩
  exact runConst_wp K h0 q0 q1 hQ

theorem RSt.dec (h : RS ty' b' I' fs' s' ws Ds Cur tr) : RS ty' b' I' fs' s'.dec ws Ds Cur tr := h.same rfl rfl (Nat.sub_le _ _)

/-- **The trail**: every state on the way gets the result. -/
theorem trail_wp (K : RC) {r tr hk n e : W} {s1 : St σ} (h : RE r tr s1) {Q : SR → St σ → Prop} (hQ : ∀ {s' : St σ}, RE r 0 s' → Q (.retv r) s') : wp ((PM.while (fun x1 _ => some (x1.getD 1 0))
        (fun x =>
          PM.upd (fun x_1 => st32 C x_1 (265214230528 + (x.getD 1 0 &&& 1073741823) <<< (3 : Nat)) (x.getD 0 0))
            (PM.ev (fun x_1 : St σ => ld32 C x_1.mem (265214230528 + (x.getD 1 0 &&& 1073741823) <<< (3 : Nat) + 4)) fun v =>
              PM.pure (SR.norm (x.set 1 v)))) [r, tr, base, hk, n, e]).seqS fun x => PM.pure (SR.retv (x.getD 0 0))) Q X s1 := by
  refine wp_seqI (fun ys s2 => ys = [r, 0, base, hk, n, e] ∧ RE r 0 s2) (wp_while (fun ys s2 => ∃ tr, ys = [r, tr, base, hk, n, e] ∧ RE r tr s2) ?_ ⟨tr, rfl, h⟩) ?_
  rotate_left
  · rintro ys s2 ⟨rfl, h⟩; exact wp_pure (hQ h)
  rintro ys s2 ⟨tr, rfl, h⟩
  refine ⟨tr, rfl, fun q => ⟨by rw [q], by rw [← q]; exact h⟩, fun q => ?_⟩
  obtain ⟨ty', I', fs', R, hc, hm, hr, hF, hT⟩ := h
  cases hT with
  | nil => exact absurd rfl q
  | @cons j z Sv tr' hj hat hF2 hT =>
    obtain ⟨m1, b1, b2, b3⟩ := hm.pre.rowR (Sx := Sx) (v0 := v0) K.H hj hat hr hF2
    obtain ⟨ty2, hm2⟩ := b3 ⟨m1, s2.clock - 1, s2.ffi⟩ rfl rfl
    have hwf := hm.pre.pre.wf
    refine wp_upd (m := m1) (by show st32 C s2.mem (265214230528 + (cref j &&& 1073741823) <<< (3 : Nat)) r = _; rw [madr hj]; exact b1)
      (wp_ev (a := tr') (by show ld32 C m1 (265214230528 + (cref j &&& 1073741823) <<< (3 : Nat) + 4) = _; rw [madr hj, MA4 hj]; exact b2) (wp_pure ⟨tr', rfl, ty2, I', fs', R, by show s2.clock - 1 ≤ N; omega, hm.trans hm2 (Nat.le_refl _), hm2.ref hwf hr, hm2.fact hwf hF, hT.later hm2.pm hm2.later hwf⟩))

end

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N : Nat}

/-- **`m_run`.** -/
theorem run_succ (H : McE C X hctx hD hX slot S Lp Rl T nn) (wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) : RunAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn (N + 1) := by
  intro v0 ty b base s I fs hk w n e ws Hd Ds h hw hH hS hb hbt hR hrea
  have hN : s.clock ≤ N := Nat.lt_succ_iff.mp h.clk
  have hP := h.pre.pre
  have hhi := hP.top.hi
  have hlo := hbt.lo
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  have K : RunC (X := X) hctx hD hX T Sx nn N v0 base (.app Hd Ds) fs Lp Rl := ⟨H, wg, M, h.v0, h.wf, hrea, hbt⟩
  have hk4 : hk < 16 := by cases hH with
    | node _ => decide
    | ref _ => decide
    | const h _ _ _ => omega
  unfold Nm.l_m_run
  show wp (Nm.s_m_run C _ _ _).1 _ _ _
  dsimp only [Nm.s_m_run]
  have hl : ws.length < 2 ^ 31 := by omega
  have e4 : (w >>> (4 : Nat)).toNat = ws.length := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw]; omega
  have hst : RSt hctx hD hX T Sx nn N v0 base (.app Hd Ds) ty s.mem s.ffi I fs ty b I fs s ws Ds (.app Hd Ds) 0 := ⟨hN, (h.pre.same (Sx := Sx) (v0 := v0) b rfl rfl).low (by omega), hS, hb, hR, .refl _ _, .nil⟩
  refine wp_ev (a := b) (by exact hP.ss.1) ?_
  apply wp_retS
  refine wp_seqI (fun ys s2 => s2 = s ∧ ys = [base, nw hk, n, e]) ?_ ?_
  · refine wp_ite (fun q => wp_pure ⟨rfl, ?_⟩) fun q => wp_pure ⟨rfl, ?_⟩
    · have q0 : ws.length = 0 := by rw [← e4, show w >>> (4 : Nat) = 0 from q]; rfl
      rw [show b = base from BitVec.eq_of_toNat_eq (by rw [hb, q0]; rfl), show w = nw hk from BitVec.eq_of_toNat_eq (by rw [hw, q0, nw_toNat (by omega)]; rfl)]
    · have e5 : b - (w >>> (4 : Nat)) <<< (2 : Nat) = base := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e4]; have := base.isLt; omega
      have e6 : w &&& 15 = nw hk := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hw, show (15 : W).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, nw_toNat (by omega)]; omega
      rw [e5, e6]
  rintro ys s2 ⟨rfl, rfl⟩
  refine wp_popS (wp_seqI (fun ys s3 => ∃ r tr hk n e, ys = [r, tr, base, hk, n, e] ∧ RunE hctx hD hX T Sx nn N v0 base (.app Hd Ds) ty s2.mem s2.ffi I fs r tr s3) ?_ ?_)
  · refine wp_while (fun ys s3 => ∃ r tr hk n e, ys = [r, tr, base, hk, n, e] ∧ RunI hctx hD hX T Sx nn N v0 base (.app Hd Ds) ty s2.mem s2.ffi I fs tr hk n e s3) ?_ ⟨0, 0, _, n, e, rfl, ty, b, I, fs, ws, Ds, hk, Hd, hst, rfl, hH⟩
    rintro ys s3 ⟨r, tr, hk, n, e, rfl, ty', b', I', fs', ws', Ds', hkn, Hd', g1, g2, g3⟩
    exact ⟨1, rfl, fun q => absurd q (by decide), fun _ => runBody_wp K ⟨ty', b', I', fs', ws', Ds', hkn, Hd', g1.dec, g2, g3⟩ ⟨fun h => ⟨_, _, _, _, _, rfl, h⟩, fun h => ⟨_, _, _, _, _, rfl, h⟩⟩⟩
  rintro ys s3 ⟨r, tr, hk, n, e, rfl, h3⟩
  refine trail_wp K h3 fun h4 => ?_
  obtain ⟨ty', I', fs', R, -, hm, hr, hF, -⟩ := h4
  exact ⟨ty', I', fs', hm, R, hr, hF⟩
end
end ConPanqueque.Lift.Stores
