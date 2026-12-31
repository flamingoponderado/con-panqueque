import ConPanqueque.Lift.Trial.LitListWp

/-!
# Trial: a projection of a string or of a byte array

`tblB_wp`: the two tests of the tables of `String` and `ByteArray`; **`projLitAt_of`**: `reduce_proj_core` at a literal is `projLit2`.
-/

namespace ConPanqueque.Lift.Lit
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName ne_of_toNat align8_toNat)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Stores ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Big ConPanqueque.Lift.Blob
open ConLeche
open NM.L2 (Atoms LitOps LitCfg VRec VOK K rowD litOf projLit2 strBytesM byteData)

variable {σ : Type}

/-- The test that the structure in the cell `p` has the constructor in the cell `q`, `n` fields and no parameters. -/
noncomputable def tblB (C : Ctx) (p q n : W) : PM σ W :=
  PM.ev (fun x => ld64 C x.mem p) fun v =>
  PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< 2)) fun v_1 =>
  PM.ev (fun s => ld8 C s.mem (94489280512 + v_1 <<< 7 + 1)) fun v_2 =>
  if v_2 &&& 16 = 0 then PM.pure 0 else
  PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< 2)) fun v_3 =>
  PM.ev (fun s => ld32 C s.mem (94489280512 + v_3 <<< 7 + 80)) fun v_4 =>
  PM.ev (fun s => ld64 C s.mem q) fun v_5 =>
  if v_4 ≠ v_5 then PM.pure 0 else
  PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< 2)) fun v_6 =>
  PM.ev (fun s => ld32 C s.mem (94489280512 + v_6 <<< 7 + 84)) fun v_7 =>
  if v_7 = 0 then
    PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< 2)) fun v_8 =>
    PM.ev (fun s => ld32 C s.mem (94489280512 + v_8 <<< 7 + 88)) fun v_9 =>
    if v_9 ≠ n then PM.pure 0 else
    PM.ev (fun s => ld32 C s.mem (98784247808 + v <<< 2)) fun v =>
    PM.ev (fun s => ld32 C s.mem (94489280512 + v <<< 7 + 92)) fun v =>
    PM.ev (fun s => ld32 C s.mem (91268055040 + v <<< 4 + 4)) fun v =>
    if v = 0 then PM.pure 1 else PM.pure 0
  else PM.pure 0

theorem str_tblB (C : Ctx) : Nm.l_str_table_ok (σ := σ) C = tblB C 68719477400 68719477408 2 := by
  dsimp only [Nm.l_str_table_ok, Nm.s_str_table_ok, tblB]
  rfl

theorem byte_tblB (C : Ctx) : Nm.l_byte_table_ok (σ := σ) C = tblB C 68719477424 68719477432 1 := by
  dsimp only [Nm.l_byte_table_ok, Nm.s_byte_table_ok, tblB]
  rfl

theorem tblB_wp {C : Ctx} {X : MlS → W → St σ → Prop} {s : St σ} {p q : W} {c t n : Nat} {e : NM.L2.CEnt} (hc : Cell C s.mem p c) (ht : Cell C s.mem q t) (hr : CtRow C s.mem c e)
    (hn : n < 2 ^ 32) : wp (tblB C p q (nw n)) (fun x s' => s = s' ∧ (x = 0 ↔ tblIs e t n = false)) X s := by
  obtain ⟨w, w1, -, -, -, -, ⟨fl, w6, w7⟩, w8⟩ := hr
  have no : e.tbl ≠ some (t, 0, n, 0) → s = s ∧ ((0 : W) = 0 ↔ tblIs e t n = false) := fun h => ⟨rfl, fun _ => decide_eq_false h, fun _ => rfl⟩
  unfold tblB
  refine wp_ev (a := nw c) (by exact hc.1) (wp_ev (a := w) (by exact w1) (wp_ev (a := fl) (by exact w6) (wp_ite (fun h => wp_pure (no ?_)) fun h => ?_)))
  · rw [w7.mp h]; exact fun h => nomatch h
  cases htb : e.tbl with
  | none => exact absurd (w7.mpr htb) h
  | some tb =>
  obtain ⟨tc, np, nf, nl⟩ := tb
  rw [htb] at no
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, lw, b8, b9⟩ := w8 tc np nf nl htb
  have t1 := ht.2
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw tc) (by exact b5) (wp_ev (a := nw t) (by exact ht.1) (wp_ite (fun h => wp_pure (no ?_)) fun h1 => ?_)))
  · intro z; injection z with z; injection z with z1 z2; exact h (by rw [z1])
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw np) (by exact b6) (wp_ite (fun h2 => ?_) fun h => wp_pure (no ?_)))
  rotate_left
  · intro z; injection z with z; injection z with z1 z2; injection z2 with z2 z3; exact h (by rw [z2]; rfl)
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := nw nf) (by exact b7) (wp_ite (fun h => wp_pure (no ?_)) fun h3 => ?_))
  · intro z; injection z with z; injection z with z1 z2; injection z2 with z2 z3; injection z3 with z3 z4; exact h (by rw [z3])
  refine wp_ev (a := w) (by exact w1) (wp_ev (a := lw) (by exact b8) (wp_ev (a := nw nl) (by exact b9) (wp_ite (fun h4 => wp_pure ⟨rfl, ?_⟩) fun h => wp_pure (no ?_))))
  rotate_left
  · intro z; injection z with z; injection z with z1 z2; injection z2 with z2 z3; injection z3 with z3 z4; exact h (by rw [z4]; rfl)
  obtain rfl : tc = t := nw_inj (by omega) (by omega) (Decidable.byContradiction h1)
  obtain rfl : np = 0 := nw_inj b2 (by decide) h2
  obtain rfl : nf = n := nw_inj b3 hn (Decidable.byContradiction h3)
  obtain rfl : nl = 0 := nw_inj b4 (by decide) h4
  refine ⟨fun h => absurd h (by decide), fun h => ?_⟩
  unfold tblIs at h; rw [htb] at h; exact absurd rfl (of_decide_eq_false h)

/-- What `projLit2` does after it has read the state. -/
def projG (li : LitOps) (i : Nat) (q : Option (Nat × Nat × Literal) × Name × LitCfg) : K (Option Nat) :=
  match q.1 with
  | some (k, x, .strVal _) =>
    if q.2.1 = stringName ∧ i = 0 ∧ q.2.2.strOk = true then K.lift (strBytesM li k x) >>= fun v => pure (some v) else pure none
  | some (_, _, .byteArrayVal b) =>
    if q.2.1 = byteArrayName ∧ i = 0 ∧ q.2.2.bytesOk = true then K.lift (byteData li q.2.2 (b.data.toList.map UInt8.toNat)) >>= fun v => pure (some v)
    else pure none
  | _ => pure none

theorem runs_projLit {li : LitOps} {sn j c k x : Nat} {l : Literal} {fs fs' : NM.L2.State} {o : Option Nat} (hr : fs.vals[c]? = some (.lit k x)) (hl : fs.atoms.lit k x = l)
    (h : Runs (fun _ => projG li j (some (k, x, l), fs.atoms.name sn, fs.cfg)) fs o fs') : Runs (fun _ => projLit2 li sn j c) fs o fs' := by
  refine Runs.eq (Runs.bind (g := fun _ q => projG li j q) (Runs.read (fun s => (litOf s c, s.atoms.name sn, s.cfg)) fs) ?_) fun _ => rfl
  have e : litOf fs c = some (k, x, l) := by unfold litOf; rw [NM.L2.rowD_of hr, ← hl]
  rw [e]; exact h

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot S).A}

/-- **`reduce_proj_core` at a literal.** -/
theorem projLitAt_of (hV : EnvN (lvlSvc hctx hD hX slot S)) (hG : CfgIn C T) (hB : DomB C) (hBl : DomBl C) (hS : Big.DomS C) (hK : CtRd (lvlSvc hctx hD hX slot S) T nn)
    {Sb : Nat → NM.L2.Sub} (hSb : ∀ i sn j c, (Sb i).projLit sn j c = projLit2 litOps sn j c) : ProjLitAt (lvlSvc hctx hD hX slot S) T Sb nn := by
  intro ty b s I fs sn j c k x h hc hr hsn hj
  have hl : fs.atoms.litR k x := h.wf.rows c _ hr
  obtain ⟨ht, -⟩ := h.vtag hc.1 hr
  obtain ⟨g1, -⟩ := h.vrow hc.1 hr rfl
  have hGt := hG h.tab
  have hinj := h.rep.1.lv.name
  have R : ∀ {l : Literal} {o : Option Nat} {fs' : NM.L2.State}, fs.atoms.lit k x = l → Runs (fun _ => projG litOps j (some (k, x, l), fs.atoms.name sn, fs.cfg)) fs o fs' →
      Runs (fun i => (Sb i.1).projLit sn j c) fs o fs' := fun e q => (runs_projLit hr e q).eq fun i => by rw [hSb]
  have none0 : ∀ {s' : St σ}, s'.mem = s.mem → s'.ffi = s.ffi → Runs (fun i => (Sb i.1).projLit sn j c) fs none fs →
      OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs (fun i => (Sb i.1).projLit sn j c) 0 s' := fun e1 e2 q =>
    ⟨none, fs, I, ty, ⟨q, (fun _ e => nomatch e), rfl⟩, (EStep.refl h).at e1 e2⟩
  dsimp only [Nm.l_reduce_proj_core, Nm.s_reduce_proj_core]
  obtain ⟨N, off, L, nb, P, F, B, e, -, -, h3⟩ := h.rep.2.2
  -- a number has no fields
  have num : ∀ {n : Nat}, (k = 2 ∨ k = 3) → fs.atoms.lit k x = .natVal n → wp (Nm.s_reduce_proj_core C (nw sn) (nw j) (I.V c)).1
      (OptRes (lvlSvc hctx hD hX slot S) T nn ty b s I fs fun i => (Sb i.1).projLit sn j c) X s := fun {n} hk e => by
    have q0 := none0 rfl rfl (R e (.pure _ _))
    dsimp only [Nm.s_reduce_proj_core]
    rcases hk with rfl | rfl
    · refine wp_ev (a := (2 : W)) (by exact ht) (wp_retS (wp_seqI (fun vs s' => vs = [2, nw sn, nw j, I.V c] ∧ s = s') (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_seqI (fun vs s' => vs = [2, nw sn, nw j, I.V c] ∧ s = s') (wp_ite (fun q => absurd (show (2 : W) = 5 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact wp_popS (wp_seqI (fun _ _ => False) (wp_ite (fun q => absurd (show (2 : W) = 11 from q) (by decide)) fun _ => wp_ite (fun _ => wp_pure q0) fun q => absurd (show (2 : W) ≠ 6 by decide) q) fun _ _ q => q.elim)
    · refine wp_ev (a := (3 : W)) (by exact ht) (wp_retS (wp_seqI (fun vs s' => vs = [3, nw sn, nw j, I.V c] ∧ s = s') (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_seqI (fun vs s' => vs = [3, nw sn, nw j, I.V c] ∧ s = s') (wp_ite (fun q => absurd (show (3 : W) = 5 from q) (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact wp_popS (wp_seqI (fun _ _ => False) (wp_ite (fun q => absurd (show (3 : W) = 11 from q) (by decide)) fun _ => wp_ite (fun _ => wp_pure q0) fun q => absurd (show (3 : W) ≠ 6 by decide) q) fun _ _ q => q.elim)
  rcases h3.oth k x hl with rfl | rfl | rfl | rfl
  · exact num (.inl rfl) (h3.natV x ((h3.nat x).mp hl))
  · obtain ⟨x0, x1⟩ := (h3.big x).mp hl
    exact num (.inr rfl) (h3.bigV x x0 x1)
  · clear num
    obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.str x).mp hl
    obtain ⟨z, z1, -⟩ := h3.strV x x0 x1 x2
    obtain ⟨⟨c1, c2⟩, c3⟩ := hGt.str
    obtain ⟨f, t, ⟨fw, f1, f2⟩, t1, t2⟩ := hGt.strT
    have no : ¬ (fs.atoms.name sn = stringName ∧ j = 0 ∧ fs.cfg.strOk = true) → Runs (fun i => (Sb i.1).projLit sn j c) fs none fs := fun q =>
      R z1 (Runs.eq (.pure _ _) fun _ => by dsimp only [projG]; rw [ite_eq_right q])
    refine wp_ev (a := (4 : W)) (by exact ht) (wp_retS (wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd rfl q) fun _ _ q => q.elim))
    refine wp_ev (a := nw fs.cfg.strTy) (by exact c1) (wp_seqI (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ¬ (fs.atoms.name sn = stringName ∧ j = 0 ∧ fs.cfg.strOk = true)) ?_
      fun _ _ q => wp_pure (none0 q.1 q.2.1 (no q.2.2)))
    refine wp_ite (fun q1 => ?_) fun q => wp_pure ⟨rfl, rfl, fun w => q (by rw [hinj _ _ (w.1.trans c3.symm)])⟩
    obtain rfl : sn = fs.cfg.strTy := nw_inj (by omega) (by omega) q1
    refine wp_ite (fun q2 => ?_) fun q => wp_pure ⟨rfl, rfl, fun w => q (by rw [w.2.1]; rfl)⟩
    obtain rfl : j = 0 := nw_inj hj (by decide) q2
    refine wp_ev (a := fw) (by exact f1) (wp_ite (fun q => wp_pure ⟨rfl, rfl, fun w => ?_⟩) fun q3 => ?_)
    · rw [t2, f2.mp q] at w; exact nomatch w.2.2
    have f3 : f = true := by
      cases f with
      | true => rfl
      | false => exact absurd (f2.mpr rfl) q3
    rw [str_tblB]
    refine wp_call ((tblB_wp (s := s.dec) (n := 2) (by exact hGt.str.1) t1 (hK.row ty b s I fs _ h c2) (by decide)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s1 ⟨rfl, hw⟩
    refine wp_ite (fun q => wp_pure ⟨rfl, rfl, fun w => ?_⟩) fun q4 => ?_
    · rw [t2, hw.mp q, Bool.and_false] at w; exact nomatch w.2.2
    have ok : fs.cfg.strOk = true := by
      rw [t2, f3, Bool.true_and]
      cases g : tblIs (fs.ct fs.cfg.strTy) t 2 with
      | true => rfl
      | false => exact absurd (hw.mpr g) q4
    refine wp_ev (a := nw x) (by exact g1) (wp_popS (wp_call ((str_to_bytes_eng (s := s.dec.dec) hV hBl h.dec.dec hl).imp ?_ fun _ _ _ x => wp_throw x)))
    rintro _ s2 ⟨v, fs', I', ty', ⟨r1, r2, rfl⟩, st⟩
    refine wp_pure ⟨some v, fs', I', ty', ⟨R z1 ?_, (fun r e => Option.some.inj e ▸ r2), rfl⟩, st⟩
    exact Runs.eq (Runs.bind (g := fun _ v => pure (some v)) (runs_lift (m := fun _ => strBytesM litOps 4 x) (K0 := 0) fun _ _ => r1) (.pure _ _)) fun _ => by
      dsimp only [projG]; rw [ite_eq_left ⟨c3, rfl, ok⟩]
  · clear num
    obtain ⟨⟨x0, x1⟩, x2⟩ := (h3.byt x).mp hl
    obtain ⟨z, z1, -⟩ := h3.bytV x x0 x1 x2
    obtain ⟨⟨c1, c2⟩, c3⟩ := hGt.byt
    obtain ⟨fw, f1, f2⟩ := hGt.byteLit
    obtain ⟨t, t1, t2⟩ := hGt.bytT
    have no : ¬ (fs.atoms.name sn = byteArrayName ∧ j = 0 ∧ fs.cfg.bytesOk = true) → Runs (fun i => (Sb i.1).projLit sn j c) fs none fs := fun q =>
      R z1 (Runs.eq (.pure _ _) fun _ => by dsimp only [projG]; rw [ite_eq_right q])
    refine wp_ev (a := (5 : W)) (by exact ht) (wp_retS (wp_seqI (fun vs s' => vs = [5, nw sn, nw j, I.V c] ∧ s = s') (wp_ite (fun q => absurd q (by decide)) fun _ => wp_pure ⟨rfl, rfl⟩) ?_))
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_seqI (fun _ _ => False) (wp_ite (fun _ => ?_) fun q => absurd rfl q) fun _ _ q => q.elim
    refine wp_ev (a := nw fs.cfg.bytesTy) (by exact c1) (wp_seqI (fun _ s' => s'.mem = s.mem ∧ s'.ffi = s.ffi ∧ ¬ (fs.atoms.name sn = byteArrayName ∧ j = 0 ∧ fs.cfg.bytesOk = true)) ?_
      fun _ _ q => wp_pure (none0 q.1 q.2.1 (no q.2.2)))
    refine wp_ite (fun q1 => ?_) fun q => wp_pure ⟨rfl, rfl, fun w => q (by show nw sn = _; rw [hinj _ _ (w.1.trans c3.symm)])⟩
    obtain rfl : sn = fs.cfg.bytesTy := nw_inj (by omega) (by omega) q1
    refine wp_ite (fun q2 => ?_) fun q => wp_pure ⟨rfl, rfl, fun w => q (by rw [w.2.1]; rfl)⟩
    obtain rfl : j = 0 := nw_inj hj (by decide) q2
    refine wp_ev (a := fw) (by exact f1) (wp_ite (fun q => wp_pure ⟨rfl, rfl, fun w => ?_⟩) fun q3 => ?_)
    · rw [t2, f2.mp q] at w; exact nomatch w.2.2
    have f3 : fs.cfg.byteLit = true := by
      cases g : fs.cfg.byteLit with
      | true => rfl
      | false => exact absurd (f2.mpr g) q3
    rw [byte_tblB]
    refine wp_call ((tblB_wp (s := s.dec) (n := 1) (by exact hGt.byt.1) t1 (hK.row ty b s I fs _ h c2) (by decide)).imp ?_ fun _ _ _ x => wp_throw x)
    rintro w s1 ⟨rfl, hw⟩
    refine wp_ite (fun q => wp_pure ⟨rfl, rfl, fun w => ?_⟩) fun q4 => ?_
    · rw [t2, hw.mp q, Bool.and_false] at w; exact nomatch w.2.2
    have ok : fs.cfg.bytesOk = true := by
      rw [t2, f3, Bool.true_and]
      cases g : tblIs (fs.ct fs.cfg.bytesTy) t 1 with
      | true => rfl
      | false => exact absurd (hw.mpr g) q4
    refine wp_ev (a := nw x) (by exact g1) (wp_popS (wp_call ((byte_lit_data_eng (s := s.dec.dec) hV hG hB hBl hS h.dec.dec hl (.inr ⟨rfl, z, z1, rfl⟩)).imp ?_ fun _ _ _ x => wp_throw x)))
    rintro _ s2 ⟨v, fs', I', ty', ⟨r1, r2, rfl⟩, st⟩
    refine wp_pure ⟨some v, fs', I', ty', ⟨R z1 ?_, (fun r e => Option.some.inj e ▸ r2), rfl⟩, st⟩
    exact Runs.eq (Runs.bind (g := fun _ v => pure (some v)) (runs_lift (m := fun _ => byteData litOps fs.cfg (z.data.toList.map UInt8.toNat)) (K0 := 0) fun _ _ => r1) (.pure _ _)) fun _ => by
      dsimp only [projG]; rw [ite_eq_left ⟨c3, rfl, ok⟩]
end
end ConPanqueque.Lift.Lit
#print axioms ConPanqueque.Lift.Lit.tblB_wp
#print axioms ConPanqueque.Lift.Lit.projLitAt_of
