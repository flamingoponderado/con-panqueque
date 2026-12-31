import ConPanqueque.Lift.Checker.McWhp

/-!
# Lift/Checker/McStart: the machine's area is started again

**`start_wp`** (`m_start`): a new epoch; no object, no table entry counts any more, and the table of the `Nat` operations is written.
-/
namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Big
open ConLeche (Name Expr natZeroName natSuccName natAddName)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD RuleEnt)
open NM (MRed Eqv Eqvs clo uses Val slot)
variable {σ : Type}

/-- The table of the operations. -/
def OtA (q : W) : Prop := 272730423296 ≤ q.toNat ∧ q.toNat < 272730427392

/-- **The lasting tables**, with the table of the operations written again. -/
theorem MFix.withOt {C : Ctx} {m m' : W → W} {I : IdMap} {s : State} (q : MFix C m I s) (hwf : s.WF) (hm : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 273804165120 → ¬ OtA q → m' q = m q)
    (ht : m' MTNc = m MTNc) (ho : ∀ c, c < 4096 → ∃ o, ld8 C m' (otA c) = some o ∧ (o = 0 ∨ ∃ i N, o = nw (i + 1) ∧ opNM[i]? = some N ∧ s.atoms.name c = N)) : MFix C m' I s := by
  have lo : ∀ q : W, 272193552384 ≤ q.toNat → q.toNat < 272730423296 → m' q = m q := fun q a b => hm q (by omega) (by omega) fun c => by unfold OtA at c; omega
  have hi : ∀ q : W, 272730554368 ≤ q.toNat → q.toNat < 273804165120 → m' q = m q := fun q a b => hm q (by omega) (by omega) fun c => by unfold OtA at c; omega
  have hk : ∀ j, j < 1024 → ld64 C m' (mrA j 0) = ld64 C m (mrA j 0) := fun j hj => mr64 hi (by omega) (by omega) (by omega)
  have hr : ∀ j k, j < 1024 → 8 ≤ k → k < 32 → k % 4 = 0 → ld32 C m' (mrA j k) = ld32 C m (mrA j k) := fun j k hj h1 h2 h3 => mr32 hi (by omega) (by omega) (by omega) (by omega) (by omega)
  have h1 : ∀ j, j < 2 ^ 27 → ld32 C m' (tiA j) = ld32 C m (tiA j) := fun j hj => mr32 lo (by omega) (by omega) (by omega) (by omega) (by omega)
  have hp : ∀ j, j < 2 ^ 27 → ld32 C m' (tpA j) = ld32 C m (tpA j) := fun j hj => mr32 hi (by omega) (by omega) (by omega) (by omega) (by omega)
  have htn : ld64 C m' MTNc = ld64 C m MTNc := by unfold ld64; rw [ht]
  refine ⟨ho, fun j hj => ?_, ?_, q.sp.mono h1 hp fun _ _ h1 h2 h3 => q.lt h1 h2 h3⟩
  · obtain ⟨key, k1, k2⟩ := q.rc j hj
    refine ⟨key, by rw [hk j hj]; exact k1, k2.imp_right ?_⟩
    rintro ⟨n, cj, body, rp, nf, cnp, nl, br, a1, a2, a3, a4, a5, a6, a7, a8, a9, a⟩
    exact ⟨n, cj, body, rp, nf, cnp, nl, br, a1, a2, a3, by rw [hr j 8 hj (by omega) (by omega) (by omega)]; exact a4, by rw [hr j 12 hj (by omega) (by omega) (by omega)]; exact a5,
      by rw [hr j 16 hj (by omega) (by omega) (by omega)]; exact a6, by rw [hr j 20 hj (by omega) (by omega) (by omega)]; exact a7, by rw [hr j 24 hj (by omega) (by omega) (by omega)]; exact a8,
      by rw [hr j 28 hj (by omega) (by omega) (by omega)]; exact a9, a⟩
  · obtain ⟨top, t1, t2, t0, t3⟩ := q.tl
    refine ⟨top, by rw [htn]; exact t1, t2, t0, fun j hj => ?_⟩
    obtain ⟨w, a1, a2⟩ := t3 j hj
    refine ⟨w, by rw [h1 j hj]; exact a1, a2.imp_right ?_⟩
    rintro ⟨n, b1, b2, b3⟩
    exact ⟨n, b1, b2, b3.mono (.refl s) hwf (fun _ _ => rfl) (Nat.le_refl _) (fun j hj => hp j (by omega)) b1⟩

/-- No object. -/
def noObj : MSt := fun _ => none

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {I : IdMap} {fs : State}

/-- **`m_start`.** -/
theorem start_wp (hd : ∀ a : W, a.toNat % 8 = 0 → 2 ^ 30 ≤ a.toNat → a.toNat < 335007449088 → C.dom a = true) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) (hc : CfgTab C s.mem s.ffi fs.atoms fs.cfg fs.ct) (hwf : fs.WF)
    {p : MStore} (hI : MInv C p s.mem I fs) (hp : p.md = false) :
    wp (Nm.l_m_start C) (fun _ s' => s'.ffi = s.ffi ∧ (∀ q, ¬ MaOwn q → s'.mem q = s.mem q) ∧ s'.mem MDc = s.mem MDc ∧ ld64 C s'.mem MPc = some (nw 229376) ∧
      ∃ ep sh, MW C noObj 229376 ep sh (upd1 s'.mem MDc 1) I fs) X s := by
  have gP := MPc_nat; have gE := MEPc_nat; have gD := MDc_nat; have gS := MSHc_nat; have gT := MTNc_nat
  obtain ⟨σm, mp, ep, sh, md, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩ := hI.rd
  have dP : C.dom MPc = true := hd _ (by omega) (by omega) (by omega)
  have dE : C.dom MEPc = true := hd _ (by omega) (by omega) (by omega)
  have dS : C.dom MSHc = true := hd _ (by omega) (by omega) (by omega)
  have dD : C.dom MDc = true := hd _ (by omega) (by omega) (by omega)
  unfold Nm.l_m_start
  show wp (Nm.s_m_start C).1 _ _ _
  dsimp only [Nm.s_m_start]
  refine wp_ev (a := ep) (by exact a3) (wp_retS ?_)
  have stq : ∀ {a : W} (m : W → W) (x : W), C.dom a = true → st64 C m a x = some (upd1 m a x) := fun m x h => by unfold st64; exact ite_eq_left h
  -- the shift of the first slots
  refine wp_seqI (fun ys s1 => ys = [ep] ∧ s1.ffi = s.ffi ∧ (∀ q, q ≠ MSHc → s1.mem q = s.mem q) ∧ ∃ sh, ld64 C s1.mem MSHc = some sh ∧ (sh = 46 ∨ sh = 52)) ?_ ?_
  · refine wp_ite (fun _ => wp_upd (m := upd1 s.mem MSHc 52) (by exact stq _ _ dS) (wp_pure ⟨rfl, rfl, fun q hq => upd1_ne _ _ hq, 52, ?_, .inr rfl⟩)) fun e0 => wp_pure ⟨rfl, rfl, fun _ _ => rfl, sh, a4, a10 e0⟩
    unfold ld64; rw [ite_eq_left dS]; exact congrArg some (show upd1 s.mem MSHc 52 MSHc = 52 from upd1_self _ _ _)
  rintro ys s1 ⟨rfl, f1, m1, sh1, q1, q2⟩
  refine wp_ite (fun _ => wp_throw (hX _)) fun c1 => ?_
  have hep : ep.toNat < 9223372032559808512 := by
    have c1 : ¬ (9223372032559808512 : W) ≤ ep := c1
    rw [BitVec.le_def, show (9223372032559808512 : W).toNat = 9223372032559808512 from rfl] at c1; omega
  have hep' : (ep + 4294967296).toNat = ep.toNat + 4294967296 := by rw [BitVec.toNat_add, show (4294967296 : W).toNat = 4294967296 from rfl]; omega
  refine wp_upd (m := upd1 s1.mem MPc 229376) (by exact stq _ _ dP) (wp_upd (m := upd1 (upd1 s1.mem MPc 229376) MEPc (ep + 4294967296)) (by exact stq _ _ dE) (wp_popS ?_))
  generalize hm2 : upd1 (upd1 s1.mem MPc 229376) MEPc (ep + 4294967296) = m2
  have b1 : m2 MPc = 229376 := by rw [← hm2, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_self]
  have b2 : m2 MEPc = ep + 4294967296 := by rw [← hm2, upd1_self]
  have b3 : ∀ q, q ≠ MPc → q ≠ MEPc → q ≠ MSHc → m2 q = s.mem q := fun q h1 h2 h3 => by rw [← hm2, upd1_ne _ _ h2, upd1_ne _ _ h1]; exact m1 q h3
  have b4 : ld64 C m2 MSHc = some sh1 := by
    unfold ld64 at q1 ⊢; rw [← hm2, upd1_ne _ _ (ne_of_toNat (by omega)), upd1_ne _ _ (ne_of_toNat (by omega))]; exact q1
  -- the table of the operations
  let OT := fun m' : W → W => ∀ c, c < 4096 → ∃ o, ld8 C m' (otA c) = some o ∧ (o = 0 ∨ ∃ i N, o = nw (i + 1) ∧ opNM[i]? = some N ∧ fs.atoms.name c = N)
  have put : ∀ (m' : W → W) (c : Nat) (x : W), c < 4096 → x.toNat < 256 → OT m' → (x = 0 ∨ ∃ i N, x = nw (i + 1) ∧ opNM[i]? = some N ∧ fs.atoms.name c = N) →
      ∃ m3, st8 C m' (otA c) x = some m3 ∧ (∀ q, ¬ OtA q → m3 q = m' q) ∧ OT m3 := fun m' c x hc hx h hx' => by
    have g := otA_nat hc
    have g8 := Memo.align8_toNat (otA c)
    obtain ⟨m3, h1, h2, h3, h4, -⟩ := st8_frame (C := C) (m := m') (a := otA c) x (hd _ (by omega) (by omega) (by omega))
    refine ⟨m3, h1, fun q hq => h3 q fun e => hq (by rw [e]; exact ⟨by omega, by omega⟩), fun c' hc' => ?_⟩
    by_cases e : c' = c
    · subst e
      exact ⟨x, h2.trans (congrArg some (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega))), hx'⟩
    · rw [h4 _ (ne_of_toNat (by rw [g, otA_nat hc']; omega))]; exact h c' hc'
  have o0 : OT m2 := fun c hc' => by
    obtain ⟨o, o1, o2⟩ := hI.fix.ot c hc'
    have g := otA_nat hc'
    have g8 := Memo.align8_toNat (otA c)
    exact ⟨o, by rw [ld8_congr (b3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))]; exact o1, o2⟩
  refine wp_seqI (fun ys s3 => ys = [nw 14, ep] ∧ s3.ffi = s.ffi ∧ (∀ q, ¬ OtA q → s3.mem q = m2 q) ∧ OT s3.mem) (wp_while (fun ys s3 => ∃ o, o ≤ 14 ∧ ys = [nw o, ep] ∧ s3.ffi = s.ffi ∧ (∀ q, ¬ OtA q → s3.mem q = m2 q) ∧ OT s3.mem) ?_
    ⟨0, by decide, rfl, f1, fun _ _ => rfl, o0⟩) ?_
  · rintro ys s3 ⟨o, ho, rfl, f3, m3, o3⟩
    refine ⟨if nw o < 14 then 1 else 0, rfl, fun q => ?_, fun q => ?_⟩
    · have : ¬ nw o < 14 := fun c => by rw [ite_eq_left c] at q; exact absurd q (by decide)
      rw [BitVec.lt_def, nw_toNat (by omega), show (14 : W).toNat = 14 from rfl] at this
      obtain rfl : o = 14 := by omega
      exact ⟨rfl, f3, m3, o3⟩
    have hlt : o < 14 := by
      have : nw o < 14 := Classical.byContradiction fun c => q (ite_eq_right c)
      rwa [BitVec.lt_def, nw_toNat (by omega), show (14 : W).toNat = 14 from rfl] at this
    have hN : opNs[o]? = some (opNs[o]'hlt) := List.getElem?_eq_getElem hlt
    generalize opNs[o]'hlt = K at hN
    obtain ⟨c, ⟨k1, k2⟩, k3, k4⟩ := hc.ops o K hN
    have ea : ((68719477272 : W) + nw o <<< (3 : Nat)).toNat = 68719477272 + 8 * o := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, nw_toNat (by omega), Nat.shiftLeft_eq, show (68719477272 : W).toNat = 68719477272 from rfl]; omega
    have k1' : ld64 C s3.mem (68719477272 + nw o <<< (3 : Nat)) = some (nw c) := by
      rw [← k1]; unfold ld64
      rw [m3 _ (by unfold OtA; omega), b3 _ (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))]
    have eo : nw o + 1 = nw (o + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, nw_toNat (by omega), nw_toNat (by omega), show (1 : W).toNat = 1 from rfl]; omega
    refine wp_ev (a := nw c) (by exact k1') (wp_popS (wp_seqI (fun ys s4 => ys = [nw c, nw o, ep] ∧ s4.ffi = s.ffi ∧ (∀ q, ¬ OtA q → s4.mem q = m2 q) ∧ OT s4.mem) (wp_ite (fun q4 => ?_) fun _ => wp_pure ⟨rfl, f3, m3, o3⟩) ?_))
    · have hc4 : c < 4096 := by
        have q4 : nw c < 4096 := q4
        rwa [BitVec.lt_def, nw_toNat (by omega), show (4096 : W).toNat = 4096 from rfl] at q4
      have e2 : (272730423296 : W) + nw c = otA c := by
        apply BitVec.eq_of_toNat_eq
        rw [otA_nat hc4, BitVec.toNat_add, nw_toNat (by omega), show (272730423296 : W).toNat = 272730423296 from rfl]; omega
      obtain ⟨m4, z1, z2, z3⟩ := put s3.mem c (nw (o + 1)) hc4 (by rw [nw_toNat (by omega)]; omega) o3 (.inr ⟨o, K, rfl, hN, k3⟩)
      exact wp_upd (m := m4) (by show st8 C s3.mem (272730423296 + nw c) (nw o + 1) = _; rw [e2, eo]; exact z1) (wp_pure ⟨rfl, f3, fun q hq => (z2 q hq).trans (m3 q hq), z3⟩)
    · rintro ys s4 ⟨rfl, f4, m4, o4⟩
      exact wp_pure ⟨o + 1, hlt, by show [nw o + 1, ep] = _; rw [eo], f4, m4, o4⟩
  rintro ys s3 ⟨rfl, f3, m3, o3⟩
  obtain ⟨m4, z1, z2, z3⟩ := put s3.mem 0 0 (by decide) (by decide) o3 (.inl rfl)
  refine wp_upd (m := m4) (by exact z1) (wp_pure ?_)
  have frm : ∀ q, ¬ OtA q → q ≠ MPc → q ≠ MEPc → q ≠ MSHc → m4 q = s.mem q := fun q h1 h2 h3 h4 => by rw [z2 q h1, m3 q h1, b3 q h2 h3 h4]
  have cel : ∀ c : W, c.toNat < 68719479424 → m4 c = m2 c := fun c h => by rw [z2 c (by unfold OtA; omega), m3 c (by unfold OtA; omega)]
  have ld : ∀ {c x : W}, C.dom c = true → c.toNat < 68719479424 → m2 c = x → ld64 C m4 c = some x := fun {c x} h1 h2 h3 => by unfold ld64; rw [ite_eq_left h1, cel c h2, h3]
  refine ⟨f3, fun q hq => frm q (fun c => hq (.inl (by unfold OtA at c; omega))) (by rintro rfl; exact hq (.inr (.inl (by omega)))) (by rintro rfl; exact hq (.inr (.inl (by omega)))) (by rintro rfl; exact hq (.inr (.inr (by omega)))),
    frm _ (by unfold OtA; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)), ld dP (by omega) b1, ep + 4294967296, sh1, ?_⟩
  have vD : ∀ c : W, c ≠ MDc → upd1 m4 MDc 1 c = m4 c := fun c h => upd1_ne _ _ h
  have area : ∀ q : W, 265214230528 ≤ q.toNat → ¬ OtA q → upd1 m4 MDc 1 q = s.mem q := fun q h1 h2 => by
    rw [vD q (ne_of_toNat (by omega))]; exact frm q h2 (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega))
  have area1 : ∀ q : W, 265214230528 ≤ q.toNat → q.toNat < 272730423296 → upd1 m4 MDc 1 q = s.mem q := fun q h1 h2 => area q h1 (by unfold OtA; omega)
  have old : MOld C (upd1 m4 MDc 1) ep := a11.congr (fun j hj => mr64 area1 (by omega) (by omega) (by omega)) (fun j hj => mr64 area1 (by omega) (by omega) (by omega)) fun j hj => mr64 area1 (by omega) (by omega) (by omega)
  have hlt : ep.toNat / 2 ^ 32 < (ep + 4294967296).toNat / 2 ^ 32 := by omega
  exact ⟨hI.fix.withOt hwf (fun q h1 _ h3 => area q h1 h3) (by rw [vD _ (ne_of_toNat (by omega))]; exact frm _ (by unfold OtA; omega) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)) (ne_of_toNat (by omega)))
      (fun c hc' => by
        obtain ⟨o, o1, o2⟩ := z3 c hc'
        have g := otA_nat hc'
        have g8 := Memo.align8_toNat (otA c)
        exact ⟨o, by rw [ld8_congr (vD _ (ne_of_toNat (by omega)))]; exact o1, o2⟩),
    by rw [← ld dE (by omega) b2]; unfold ld64; rw [vD _ (ne_of_toNat (by omega))],
    by
      have : ld64 C m4 MSHc = some sh1 := by rw [← b4]; unfold ld64; rw [cel _ (by omega)]
      rw [← this]; unfold ld64; rw [vD _ (ne_of_toNat (by omega))],
    by unfold ld64; rw [ite_eq_left dD, upd1_self], fun e => by have := congrArg BitVec.toNat e; rw [hep'] at this; exact absurd this (Nat.succ_ne_zero _), by omega, by omega, q2,
    ⟨fun j hj => by obtain ⟨w, x, y⟩ := old.nb j hj; exact ⟨w, x, by omega⟩, fun j hj => by obtain ⟨w, x, y⟩ := old.mt j hj; exact ⟨w, x, by omega⟩, fun j hj => by obtain ⟨w, x, y⟩ := old.vc j hj; exact ⟨w, x, by omega⟩⟩,
    Nat.le_refl _, by decide, ⟨fun _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ _ _ _ h => (Option.some_ne_none _ h.symm).elim⟩,
    old.dyn hlt fun j hj => ⟨_, by unfold ld64; rw [ite_eq_left (hd _ (by have := vcA_nat hj; omega) (by have := vcA_nat hj; omega) (by have := vcA_nat hj; omega))]⟩⟩
end
end ConPanqueque.Lift.Stores
