import ConPanqueque.Lift.Trial.McBeta

/-!
# Trial: the lists of arguments

**`MW.list`**: what the table says of an application node. **`pre_wp`** (`m_pre`): the cell of a closed one.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open ConLeche (Name Expr)
open NM.L2 (State VRec FRec NEnt NRec VOK absV absN absF absNRow CtOK Atoms AtomOps Inv LvlCmp VR absRow rowD)
open NM (MRed Eqv Eqvs clo slot uses Val)

variable {σ : Type}

theorem and27 (x : W) : (x &&& 134217727).toNat = x.toNat % 2 ^ 27 := by
  rw [BitVec.toNat_and, show (134217727 : W).toNat = 2 ^ 27 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot' : Nat → Nat → Nat} {S : SPar} {nn : Nat} {hctx : CtxOK C Nm.prog Nm.exns}
  {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {T : RestSvc σ (lvlSvc hctx hD hX slot' S).A} {ty : Gh} {b base : W} {s : St σ} {I : IdMap} {fs : State}
  {Sx : Nat → NM.L2.Steps} {N v0 : Nat} {Lp : Nat → Nat} {Rl : Nat → W}

/-- The word of the table at a node. -/
theorem tiA_node {x : W} (h1 : 2 ^ 31 ≤ x.toNat) (h2 : x.toNat < 2 ^ 31 + 2 ^ 27) : (272193552384 : W) + (x &&& 134217727) <<< (2 : Nat) = tiA (x.toNat - 2 ^ 31) := by
  apply BitVec.eq_of_toNat_eq
  have e := and27 x
  have e2 : ((x &&& 134217727) <<< (2 : Nat)).toNat = 4 * (x.toNat % 2 ^ 27) := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e]; omega
  rw [tiA_nat (by omega), BitVec.toNat_add, e2, show (272193552384 : W).toNat = 272193552384 from rfl]; omega

theorem tpA_word {w : W} {k : Nat} (h : w.toNat + k < 2 ^ 27) : (273267294208 : W) + w <<< (2 : Nat) + BitVec.ofNat 64 (4 * k) = tpA (w.toNat + k) := by
  apply BitVec.eq_of_toNat_eq
  have e2 : (w <<< (2 : Nat)).toNat = 4 * w.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [tpA_nat h, BitVec.toNat_add, BitVec.toNat_add, e2, BitVec.toNat_ofNat, show (273267294208 : W).toNat = 273267294208 from rfl]; omega

theorem and30b (x : W) : (x &&& 1073741824 = 0) ↔ x.toNat / 2 ^ 30 % 2 = 0 := by
  have e := BitVec.and_twoPow x 30
  have e : x &&& 1073741824 = if x.getLsbD 30 then (1073741824 : W) else 0 := by rw [BitVec.twoPow_eq] at e; exact e
  have e2 : x.getLsbD 30 = decide (x.toNat / 2 ^ 30 % 2 = 1) := by rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [e, e2]
  by_cases c : x.toNat / 2 ^ 30 % 2 = 1
  · rw [decide_eq_true c, ite_eq_left rfl]; exact ⟨fun q => absurd q (by decide), fun q => by omega⟩
  · rw [decide_eq_false c, ite_eq_right (by decide)]; exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- **The list of a node**, if it has one. -/
theorem McE.list (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : EPre (lvlSvc hctx hD hX slot' S) T nn ty b s I fs) {σm : MSt} {mp : Nat} {ep sh : W} (hW : MW C σm mp ep sh s.mem I fs) {a : Nat} (ha : a < fs.nodes.size) :
    ∃ (w : W) (top : Nat), ld32 C s.mem (272193552384 + (I.N a &&& 134217727) <<< (2 : Nat)) = some w ∧ top ≤ 2 ^ 27 ∧ (w.toNat < 2 ∨ ListP C s.mem I fs a w.toNat top) := by
  obtain ⟨j, hj, hn, -⟩ := H.node h ha
  obtain ⟨top, -, t2, -, t4⟩ := hW.fix.tl
  obtain ⟨w, w1, w2⟩ := t4 j hj
  have e : (I.N a).toNat = 2 ^ 31 + j := by rw [hn, BitVec.toNat_ofNat]; omega
  refine ⟨w, top, by rw [tiA_node (by omega) (by omega), e, Nat.add_sub_cancel_left]; exact w1, t2, w2.imp_right ?_⟩
  rintro ⟨n, n1, n2, n3⟩
  obtain rfl := h.N_inj (by rw [← h.nsz.1]; exact n1) (by rw [← h.nsz.1]; exact ha) (n2.trans hn.symm)
  exact n3

/-- **`m_pre`** -/
theorem pre_wp (H : McE C X hctx hD hX slot' S Lp Rl T nn) (h : MIni (lvlSvc hctx hD hX slot' S) T nn N v0 ty b s I fs) {a : Nat} (ha : a < fs.nodes.size) {i : NM.Inst} {l : List Val}
    (hr : Rea v0 fs (clo (absN fs.atoms fs.nodes a) i l)) :
    wp (Nm.l_m_pre C (I.N a)) (MRes (lvlSvc hctx hD hX slot' S) T Sx nn v0 b ty s I fs b fun x σm I' fs' => x = 0 ∨ RefR (clo (absN fs.atoms fs.nodes a) i l) x σm I' fs') X s := by
  obtain ⟨σm, mp, ep, sh, hle, hW, hmp⟩ := h.pre.open H.ma
  obtain ⟨w, top, w1, w2, w3⟩ := H.list h.pre.pre hW ha
  have none : ∀ s', s'.mem = s.mem → s'.ffi = s.ffi → MRes (lvlSvc hctx hD hX slot' S) T Sx nn v0 b ty s I fs b (fun x σm I' fs' => x = 0 ∨ RefR (clo (absN fs.atoms fs.nodes a) i l) x σm I' fs') 0 s' := fun s' e1 e2 =>
    ⟨ty, I, fs, h.pre.same b e1 e2, .inl rfl⟩
  unfold Nm.l_m_pre
  show wp (Nm.s_m_pre C _).1 _ _ _
  dsimp only [Nm.s_m_pre]
  refine wp_ev (by exact w1) (wp_ite (fun _ => wp_pure (none _ rfl rfl)) fun q => ?_)
  have q : ¬ w.toNat < (2 : W).toNat := q
  rw [show (2 : W).toNat = 2 from rfl] at q
  obtain ⟨hh, as, ws, cw, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := w3.resolve_left q
  refine wp_ev (a := cw) (by have := tpA_word (w := w) (k := 1) (by omega); rw [show BitVec.ofNat 64 (4 * 1) = (4 : W) from rfl] at this; rw [this]; exact l8) (wp_ite (fun _ => wp_pure (none _ rfl rfl)) fun q1 => ?_)
  obtain ⟨c1, c2⟩ := l14 (by have := mt (and30b cw).mpr q1; omega)
  have ec := NM.clo_closed c1 c2 i (fs.atoms.inst 0) l []
  rw [Fd_mref hctx]
  refine wp_retS (wp_callC (Nat.le_of_lt h.clk) (fun hc => m_ref_wp (Sx := Sx) (s := s.dec) H (h.dec hc) ha (.nil rfl) (by rw [← ec]; exact hr)) fun x s1 _ hx => wp_pure ?_)
  obtain ⟨ty1, I1, fs1, hm, hR⟩ := hx
  exact ⟨ty1, I1, fs1, hm, .inr (by rw [ec]; exact hR)⟩
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.pre_wp
