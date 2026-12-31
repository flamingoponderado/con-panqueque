import ConPanqueque.Lift.Checker.McLoop

/-!
# Lift/Checker/McWhp: a projection as the head, from outside of the loop
-/
namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)
variable {σ : Type}

theorem hkn_nat {h k : Nat} (hh : h < 16) (hk : k < 2 ^ 31) : (nw h ||| nw k <<< (4 : Nat) : W).toNat = h + 16 * k := by
  have e2 : (nw k <<< (4 : Nat) : W).toNat = k <<< 4 := by rw [BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  rw [BitVec.toNat_or, e2, nw_toNat (by omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show h < 2 ^ 4 from hh), Nat.shiftLeft_eq]; omega

theorem Fd_mprojr {C : Ctx} (h : CtxOK C Nm.prog Nm.exns) (a b c : W) : Fd (σ := σ) C Nm.prog (nm [109, 95, 112, 114, 111, 106, 114]) [a, b, c] = Nm.l_m_projr C a b c := by unfold Fd; rw [Nm.F_m_projr h]; rfl

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {Sx : Nat → NM.L2.Steps} {N v0 : Nat}
  {ty : Gh} {b base : W} {s : St σ} {I : IdMap} {fs : State}

/-- **`m_whp`**: a projection applied to the references above `base`. -/
theorem whp_wp (H : McE C X hctx hD hX slot S Lp Rl T nn) (wg : WgAt (X := X) (lvlSvc hctx hD hX slot S) T Sx nn N) (M : MK (lvlSvc hctx hD hX slot S) T Sx nn N) (h : MIni (lvlSvc hctx hD hX slot S) T nn N v0 ty b s I fs)
    {ws : List W} {f sn j c : Nat} {Ds : List Val} (hr : fs.vals[f]? = some (.proj sn j c)) (hf : VOK fs f) (hS : Stk C s.mem b ws)
    (hb : b.toNat = base.toNat + 4 * ws.length) (hbt : TopOK base) (hR : RefsM ty.pool.ms.at_ I fs ws Ds) (hrea : Rea v0 fs (.app (absV fs f) Ds)) :
    wp (Nm.l_m_whp C (I.V f) base) (MRes (lvlSvc hctx hD hX slot S) T Sx nn v0 base ty s I fs base (RedR (.app (absV fs f) Ds))) X s := by
  have hN : s.clock ≤ N := Nat.le_of_lt h.clk
  have hP := h.pre.pre
  have hwf := h.wf
  have hhi := hP.top.hi
  have hlo := hbt.lo
  have eS : SSE = 148176367616 := rfl
  have eB : SSBn = 143881404416 := rfl
  unfold Nm.l_m_whp
  show wp (Nm.s_m_whp C _ _).1 _ _ _
  dsimp only [Nm.s_m_whp]
  obtain ⟨r1, r2, r3⟩ := hP.vrow hf.1 hr rfl
  have r3 := r3 rfl
  have hc : VOK fs c := by
    have := hwf.rows f _ hr; exact ⟨this.1, Nat.lt_trans this.2 hf.2⟩
  have hk := (hP.vtag hf.1 hr).2
  have ev : absV fs f = .proj (fs.atoms.name sn) j (absV fs c) := hwf.absV_eq hr
  rw [ev] at hrea ⊢
  have K : RunC (X := X) hctx hD hX T Sx nn N v0 base (.app (.proj (fs.atoms.name sn) j (absV fs c)) Ds) fs Lp Rl := ⟨H, wg, M, h.v0, h.wf, hrea, hbt⟩
  have hst : RSt hctx hD hX T Sx nn N v0 base (.app (.proj (fs.atoms.name sn) j (absV fs c)) Ds) ty s.mem s.ffi I fs ty b I fs s ws Ds (.app (.proj (fs.atoms.name sn) j (absV fs c)) Ds) 0 :=
    ⟨hN, (h.pre.same (Sx := Sx) (v0 := v0) b rfl rfl).low (by omega), hS, hb, hR, .refl _ _, .nil⟩
  refine wp_ev (by exact r1) (wp_ev (by exact r3) (wp_ev (by exact r2) ?_))
  refine wp_retS ?_
  show wp ((Fd C Nm.prog (nm [109, 95, 112, 114, 111, 106, 114]) [nw sn, nw j, I.V c]).call _ _) _ _ _
  refine wp_callC hN (fun hc' => by
    rw [Fd_mprojr hctx]
    exact projr_wp H wg M (hst.ini K hc') hk.1 hk.2.1 (.val hc rfl) hrea.head) ?_
  rintro w s2 hc2 ⟨ty2, I2, fs2, hm, hR2⟩
  have hS2 := hst.call hc2 hm
  refine wp_popS ?_
  refine wp_seqI (fun ys s3 => ys = [w, I.V f, base] ∧ s3 = s2 ∧ RedR (.proj (fs.atoms.name sn) j (absV fs c)) w ty2.pool.ms.at_ I2 fs2) ?_ ?_
  · refine wp_ite (fun c0 => ?_) fun c0 => ?_
    · rcases hR2 with ⟨c', -⟩ | ⟨-, v, sn', c', v1, v2, v3, v4, v5⟩
      · exact absurd c0 c'
      have hS3 := hS2.red (Cur2 := .app (absV fs2 v) Ds) fun env henv => .head _ (v5 env henv)
      refine wp_ev (a := I2.V v) (by exact v2) (wp_seqS (wp_callC hc2 (fun hc => by
        rw [Fd_mprojst hctx]
        exact projst_wp H wg M (hS3.ini K hc) v3 v1 (.refl _ _) hS3.stk hS3.hb hbt hS3.refs (hS3.rea K)) fun y s3 hc3 hw => wp_pure (wp_pure ?_)))
      obtain ⟨ty4, I4, fs4, R, -, q2, q3, q4, -⟩ := hS3.fin hc3 hw
      exact ⟨ty4, I4, fs4, q2, R, q3, q4⟩
    · rcases hR2 with ⟨c', hr⟩ | ⟨c', -⟩
      · exact wp_pure ⟨rfl, rfl, hr⟩
      · exact absurd c' c0
  rintro ys s3 ⟨rfl, rfl, R, r4, r5⟩
  have hS3 := hS2.red (Cur2 := .app R Ds) fun env henv => .head _ (r5 env henv)
  have ena : (b - base) >>> (2 : Nat) = nw ws.length := stk_cnt hb (by omega)
  refine wp_ev (a := b) (by exact hS3.st.pre.pre.ss.1) (wp_popS (wp_seqS ?_))
  show wp ((Fd C Nm.prog (nm [109, 95, 114, 117, 110]) [1 ||| (b - base) >>> (2 : Nat) <<< (4 : Nat), w, 0]).call _ _) _ _ _
  rw [ena]
  refine wp_callC hc2 (fun hc' => by
    rw [Fd_mrun hctx]
    exact M.run v0 ty2 b base s3.dec I2 fs2 1 (1 ||| nw ws.length <<< (4 : Nat)) w 0 ws R Ds (hS3.ini K hc') (hkn_nat (h := 1) (by decide) (by omega)) (.ref r4) hS3.stk hb hbt hS3.refs (hS3.rea K)) ?_
  rintro y s4 hc4 hw
  obtain ⟨ty4, I4, fs4, R4, -, q2, q3, q4, -⟩ := hS3.fin hc4 hw
  exact wp_pure (wp_pure ⟨ty4, I4, fs4, q2, R4, q3, q4⟩)
end
end ConPanqueque.Lift.Stores
