import ConPanqueque.Lift.Checker.QrOdd

/-!
# the verdict

`vwp φ P m Q s`: `m` does not go wrong and ends in no exception; if it returns, `Q`; however else it ends, the verdicts given since `φ` are none, or one whose code is not zero unless `P` holds.  **`main_wp`**: the program gives the verdict "accepted" only if
`Accd` holds of the input.
-/

namespace ConPanqueque.Lift
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift.Memo

variable {σ α β : Type}

/-- The code of a verdict (the bytes 32..39 of what `main` gives) is zero: accepted. -/
def codeZ (ev : HolIoEvent) : Prop := (ev.bytes.map Prod.fst).drop 32 = List.replicate 8 0

/-- Since `φ` there is no verdict, or one, and it is "accepted" only if `P`. -/
def Vd (φ : HolFfiState σ) (P : Prop) (f : HolFfiState σ) : Prop := vdOf f = vdOf φ ∨ ∃ ev, vdOf f = vdOf φ ++ [ev] ∧ (codeZ ev → P)

theorem Vq.vd {φ f : HolFfiState σ} (P : Prop) (h : Vq φ f) : Vd φ P f := .inl h.2

def vwp (φ : HolFfiState σ) (P : Prop) (m : PM σ α) (Q : α → St σ → Prop) (s : St σ) : Prop :=
  match m s with
  | .ret r s' => Q r s'
  | .exn _ _ _ => False
  | .timeout s' => Vd φ P s'.ffi
  | .final _ s' => Vd φ P s'.ffi
  | .fault => False

variable {φ : HolFfiState σ} {P : Prop} {s : St σ}

theorem vwp_pure {a : α} {Q : α → St σ → Prop} (h : Q a s) : vwp φ P (PM.pure a) Q s := h
theorem vwp_ev {f : St σ → Option α} {k : α → PM σ β} {Q : β → St σ → Prop} {a : α} (hf : f s = some a) (h : vwp φ P (k a) Q s) : vwp φ P (PM.ev f k) Q s := by
  simp only [vwp, PM.ev, hf]; exact h
theorem vwp_upd {f : (W → W) → Option (W → W)} {k : PM σ α} {Q : α → St σ → Prop} {m : W → W} (hf : f s.mem = some m) (h : vwp φ P k Q { s with mem := m }) : vwp φ P (PM.upd f k) Q s := by
  simp only [vwp, PM.upd, hf]; exact h
theorem vwp_ite {p : Prop} [Decidable p] {m n : PM σ α} {Q : α → St σ → Prop} (h1 : p → vwp φ P m Q s) (h2 : ¬p → vwp φ P n Q s) : vwp φ P (if p then m else n) Q s := by
  by_cases h : p
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

theorem vwp_seqI (M : List W → St σ → Prop) {m : PM σ SR} {k : List W → PM σ SR} {Q : SR → St σ → Prop} (h : vwp φ P m (midQ M Q) s) (hk : ∀ vs s', M vs s' → vwp φ P (k vs) Q s') : vwp φ P (PM.seqS m k) Q s := by
  unfold vwp at h ⊢
  simp only [PM.seqS]
  rcases hm : m s with ⟨(vs | vs | vs | r), s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [hm] at h
  · exact hk vs s' h
  all_goals exact h

theorem vwp_popS {f : List W → List W} {m : PM σ SR} {Q : SR → St σ → Prop} (h : vwp φ P m (popQ f Q) s) : vwp φ P (PM.popS f m) Q s := by
  unfold vwp at h ⊢
  simp only [PM.popS]
  rcases hm : m s with ⟨(vs | vs | vs | r), s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [hm] at h <;> exact h

theorem vwp_retS {m : PM σ SR} {Q : W → St σ → Prop} (h : vwp φ P m (retQ Q) s) : vwp φ P (PM.retS m) Q s := by
  unfold vwp at h ⊢
  simp only [PM.retS]
  rcases hm : m s with ⟨(vs | vs | vs | r), s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [hm] at h <;> exact h

/-- **A call of a function that gives no verdict.** -/
theorem vwp_call {m : PM σ W} {a : W → PM σ α} {b : MlS → W → PM σ α} {Q : α → St σ → Prop} {R : W → St σ → Prop} {X : MlS → W → St σ → Prop} (hq : QuietM m) (hv : Vq φ s.ffi) (h : wp m R X s.dec)
    (ha : ∀ w s', Vq φ s'.ffi → R w s' → vwp φ P (a w) Q s') (hb : ∀ i w s', Vq φ s'.ffi → X i w s' → vwp φ P (b i w) Q s') : vwp φ P (PM.call m a b) Q s := by
  have q := hq s.dec
  unfold wp at h
  unfold vwp
  simp only [PM.call]
  by_cases c : s.clock = 0
  · rw [ite_eq_left c]; exact hv.vd P
  · rw [ite_eq_right c]
    rcases hm : m s.dec with ⟨w, s'⟩ | ⟨i, r, s'⟩ | s' | ⟨e, s'⟩ | _ <;> rw [hm] at h q
    · exact ha w s' (hv.trans q) h.1
    · exact hb i r s' (hv.trans q) h.1
    · exact (hv.trans q).vd P
    · exact (hv.trans q).vd P
    · exact h

/-- **Any other call to the outside**: it may answer what it likes. -/
theorem wp_ffi_any {C : Ctx} {f : MlS} {a1 l1 a2 l2 : W} {k : PM σ SR} {Q : SR → St σ → Prop} {X : MlS → W → St σ → Prop} (h1 : MapB C a1 l1.toNat) (h2 : MapB C a2 l2.toNat)
    (h : ∀ m' f', wp k Q X { s with mem := m', ffi := f' }) : wp (PM.ffi C f a1 l1 a2 l2 k) Q X s := by
  unfold wp
  simp only [PM.ffi, read_bytes _ _ h1, read_bytes _ _ h2]
  cases e : callFFIHOL s.ffi (.extCall f) (bytesAt s.mem a1 l1.toNat) (bytesAt s.mem a2 l2.toNat) with
  | final ev => trivial
  | ret f' nb =>
    have hl : nb.length = l2.toNat := by
      unfold callFFIHOL at e
      split at e
      · obtain ⟨-, rfl⟩ := HolFfiResult.ret.inj e; exact bytesAt_length _ _ _
      · split at e
        · split at e
          · rename_i x
            obtain ⟨-, rfl⟩ := HolFfiResult.ret.inj e; exact x.trans (bytesAt_length _ _ _)
          · exact nomatch e
        · exact nomatch e
    obtain ⟨m', w1, -⟩ := write_any (C := C) (m := s.mem) nb a2 (by rw [hl]; exact h2)
    simp only [w1, unwM_wrapM]
    exact h m' f'

theorem pgb_nat (a w : W) : (panGetByteWord8HOL a w false).toNat = w.toNat / 256 ^ (a.toNat % 8) % 256 := by
  have h : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have : a.toNat % 8 = 0 ∨ a.toNat % 8 = 1 ∨ a.toNat % 8 = 2 ∨ a.toNat % 8 = 3 ∨ a.toNat % 8 = 4 ∨ a.toNat % 8 = 5 ∨ a.toNat % 8 = 6 ∨ a.toNat % 8 = 7 := by omega
  rcases this with hg | hg | hg | hg | hg | hg | hg | hg <;> simp [panGetByteWord8HOL, hg, Nat.shiftRight_eq_div_pow]

theorem dig_zero {x : Nat} (hx : x < 2 ^ 64) (h : ∀ j : Nat, j < 8 → x / 256 ^ j % 256 = 0) : x = 0 := by
  have st : ∀ (n y : Nat), y < 256 ^ n → (∀ j : Nat, j < n → y / 256 ^ j % 256 = 0) → y = 0 := by
    intro n
    induction n with
    | zero => intro y hy _; rw [Nat.pow_zero] at hy; omega
    | succ n ih =>
      intro y hy h
      have h0 := h 0 (Nat.succ_pos _)
      rw [Nat.pow_zero, Nat.div_one] at h0
      have h1 := ih (y / 256) (by rw [Nat.pow_succ] at hy; omega) fun j hj => by
        have := h (j + 1) (by omega)
        rwa [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul] at this
      omega
  exact st 8 x hx h

theorem byte_at {m : W → W} : ∀ (n : Nat) (a : W), a.toNat + n < 2 ^ 64 → bytesAt m a n = List.replicate n 0 → ∀ (j : Nat) (x : W), j < n → x.toNat = a.toNat + j → panGetByteWord8HOL x (m (align8 x)) false = 0
  | 0, _, _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, a, ha, h, j, x, hj, hx => by
    rw [bytesAt, List.replicate_succ] at h
    obtain ⟨h0, h1⟩ := List.cons.inj h
    cases j with
    | zero => rw [show x = a from BitVec.eq_of_toNat_eq (by omega)]; exact h0
    | succ j =>
      have := succ_toNat ha
      exact byte_at n (a + 1) (by omega) h1 j x (by omega) (by omega)

/-- Eight zero bytes are a zero word. -/
theorem word_zero {m : W → W} {a : W} (h8 : a.toNat % 8 = 0) (hi : a.toNat < 2 ^ 63) (h : bytesAt m a 8 = List.replicate 8 0) : m a = 0 := by
  refine BitVec.eq_of_toNat_eq (dig_zero (m a).isLt fun j hj => ?_)
  have ex : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx := byte_at 8 a (by omega) h j _ hj ex
  have e8 := align8_toNat (a + BitVec.ofNat 64 j)
  rw [show align8 (a + BitVec.ofNat 64 j) = a from BitVec.eq_of_toNat_eq (by omega)] at hx
  have := pgb_nat (a + BitVec.ofNat 64 j) (m a)
  rw [hx, show (a + BitVec.ofNat 64 j).toNat % 8 = j by omega] at this
  exact this.symm

/-- **The verdict.** -/
theorem vwp_verdict {C : Ctx} {a : W} {k : PM σ SR} {Q : SR → St σ → Prop} (hv : Vq φ s.ffi) (h2 : MapB C a 40) (ha : a.toNat % 8 = 0) (hi : a.toNat < 2 ^ 62) (hP : s.mem (a + 32) = 0 → P)
    (h : ∀ m' f', Vd φ P f' → vwp φ P k Q { s with mem := m', ffi := f' }) : vwp φ P (PM.ffi C vdName 0 0 a 40 k) Q s := by
  have h0 : readBytearrayWordHOL (byteWidth := 8) (0 : W) (0 : W).toNat
      (@panMemLoadByteWord8HOL 64 _ (wrapM s.mem) (Dom C) (fun _ => Classical.propDecidable _) false) = some [] := rfl
  have h2' : MapB C a (40 : W).toNat := h2
  have ne : ¬ (HolFfiName.extCall vdName = .extCall (Flapjack.Basis.Pure.MlString.MlString.implode [])) := by decide
  unfold vwp
  simp only [PM.ffi, h0, read_bytes _ _ h2']
  cases e : callFFIHOL s.ffi (.extCall vdName) [] (bytesAt s.mem a (40 : W).toNat) with
  | final ev => exact hv.vd P
  | ret f' nb =>
    have : nb.length = 40 ∧ Vd φ P f' := by
      unfold callFFIHOL at e
      rw [ite_eq_right ne] at e
      split at e
      · split at e
        · rename_i x
          obtain ⟨rfl, e2⟩ := HolFfiResult.ret.inj e
          rw [e2] at x ⊢
          have x := x.trans (bytesAt_length _ _ _)
          refine ⟨x, .inr ⟨⟨.extCall vdName, [], (bytesAt s.mem a (40 : W).toNat).zip nb⟩, ?_, fun z => hP ?_⟩⟩
          · show vdOf _ = _
            unfold vdOf
            rw [List.filter_append, show List.filter _ s.ffi.ioEvents = vdOf s.ffi from rfl, hv.2]
            exact congrArg (vdOf φ ++ ·) (List.filter_cons_of_pos (by simp))
          · unfold codeZ at z
            dsimp only at z
            rw [List.map_fst_zip (by rw [x, bytesAt_length]; exact Nat.le_refl _)] at z
            have z : (bytesAt s.mem a (32 + 8)).drop 32 = _ := z
            rw [bytesAt_drop] at z
            have ea : (a + BitVec.ofNat 64 32).toNat = a.toNat + 32 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            exact word_zero (a := a + BitVec.ofNat 64 32) (by omega) (by omega) z
        · exact nomatch e
      · exact nomatch e
    obtain ⟨hl, hd⟩ := this
    obtain ⟨m', w1, -⟩ := write_any (C := C) (m := s.mem) nb a (by rw [hl]; exact h2)
    simp only [w1, unwM_wrapM]
    exact h m' f' hd
end ConPanqueque.Lift

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo hiding rowA
open ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit ConPanqueque.Lift.Nd ConPanqueque.Lift.Txt
open ConLeche ConLeche.Frontend
open NM.L2 (State Snap)
variable {σ : Type}

section
variable {C : Ctx} {X : MlS → W → St σ → Prop}

theorem mapb {a : W} {n : Nat} (hA : DomAll C) (h1 : 68719476736 ≤ a.toNat) (h2 : a.toNat + n ≤ 335007449088) (h8 : a.toNat % 8 = 0) : MapB C a n :=
  ⟨by omega, fun x x1 x2 => by have := align8_toNat x; exact hA _ (by omega) (by omega) (by omega)⟩

theorem stats_wp (hA : DomAll C) (s : St σ) : wp (Nm.l_fe_stats C) (fun _ _ => True) X s := by
  have g : ∀ (m : W → W) (a : W), 68719476736 ≤ a.toNat → a.toNat < 335007449088 → a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a h1 h2 h3 => glb hA _ _ h3 h1 h2
  have u : ∀ (m : W → W) (a w : W), 68719476736 ≤ a.toNat → a.toNat < 335007449088 → a.toNat % 8 = 0 → st64 C m a w = some (upd1 m a w) := fun m a w h1 h2 h3 => st64_dom (hA _ h3 (by omega) h2)
  dsimp only [Nm.l_fe_stats, Nm.s_fe_stats]
  refine wp_retS (wp_seqS (wp_ffi_any (MapB.zero _ _) (mapb hA (by decide) (by decide) (by decide)) fun m1 f1 => wp_pure (show wp _ _ _ _ from ?_)))
  refine wp_ev (g _ _ (by decide) (by decide) (by decide)) (wp_ev (g _ _ (by decide) (by decide) (by decide)) (wp_ev (g _ _ (by decide) (by decide) (by decide)) (wp_ev (g _ _ (by decide) (by decide) (by decide)) (wp_ev (g _ _ (by decide) (by decide) (by decide)) (wp_ev (g _ _ (by decide) (by decide) (by decide)) (wp_ev rfl
    (wp_upd (u _ _ _ (by decide) (by decide) (by decide)) (wp_ev (g _ _ (by decide) (by decide) (by decide)) (wp_ev (g _ _ (by decide) (by decide) (by decide)) (wp_upd (u _ _ _ (by decide) (by decide) (by decide)) ?_))))))))))
  refine wp_seqS (wp_ffi_any (mapb hA (by decide) (by decide) (by decide)) (mapb hA (by decide) (by decide) (by decide)) fun m2 f2 => wp_pure (show wp _ _ _ _ from ?_))
  exact wp_seqS (wp_ffi_any (mapb hA (by decide) (by decide) (by decide)) (mapb hA (by decide) (by decide) (by decide)) fun m3 f3 => wp_pure (show wp _ _ _ _ from wp_pure trivial))


set_option maxRecDepth 8000 in
/-- **`main`**, from what is known of `run`: it does not go wrong and ends in no exception, it gives at most one verdict, and that one is "accepted" only if `P`. -/
theorem main_of (hctx : CtxOK C Nm.prog Nm.exns) (hA : DomAll C) {P : Prop} {s : St σ} (hr : wp (Nm.l_run C) (fun _ _ => P) (fun i _ _ => i = nm [69, 114, 114]) s.dec) :
    vwp s.ffi P (Nm.l_main C) (fun _ s' => Vd s.ffi P s'.ffi) s := by
  have g : ∀ (m : W → W) (a : W), 68719476736 ≤ a.toNat → a.toNat < 335007449088 → a.toNat % 8 = 0 → ld64 C m a = some (m a) := fun m a h1 h2 h3 => glb hA _ _ h3 h1 h2
  have u : ∀ (m : W → W) (a w : W), 68719476736 ≤ a.toNat → a.toNat < 335007449088 → a.toNat % 8 = 0 → st64 C m a w = some (upd1 m a w) := fun m a w h1 h2 h3 => st64_dom (hA _ h3 (by omega) h2)
  have qR : QuietM (Nm.l_run C : PM σ W) := F_quiet prog_noVd (by decide) (Nm.F_run hctx)
  have qS : QuietM (Nm.l_fe_stats C : PM σ W) := F_quiet prog_noVd (by decide) (Nm.F_fe_stats hctx)
  have qL : QuietM (Nm.l_fe_lineno C : PM σ W) := F_quiet prog_noVd (by decide) (Nm.F_fe_lineno hctx)
  have mv : MapB C 68719484672 40 := mapb hA (by decide) (by decide) (by decide)
  dsimp only [Nm.l_main, Nm.s_main]
  rw [Fd_run hctx]
  refine vwp_retS (vwp_seqI (fun vs s' => Vq s.ffi s'.ffi ∧ P) (vwp_call qR (.refl _) hr (fun w s1 v1 p1 => vwp_pure ⟨v1, p1⟩) fun i w s1 v1 hi => vwp_ite (fun _ => ?_) fun q => absurd hi q) ?_)
  · -- an error
    refine vwp_seqI (fun vs s' => (∃ e, vs = [0, e] ∧ e ≠ 0) ∧ s' = s1) (vwp_ite (fun _ => vwp_pure ⟨⟨_, rfl, by decide⟩, rfl⟩) fun w0 => vwp_pure ⟨⟨_, rfl, w0⟩, rfl⟩) ?_
    rintro vs s1 ⟨⟨e, rfl, e0⟩, rfl⟩
    nrm
    refine vwp_ev (g _ _ (by decide) (by decide) (by decide)) (vwp_seqI (fun vs s' => (∃ e, vs = [0, e] ∧ e ≠ 0) ∧ s' = s1)
      (vwp_ite (fun _ => vwp_ite (fun _ => vwp_pure ⟨⟨_, rfl, by decide⟩, rfl⟩) fun _ => vwp_pure ⟨⟨_, rfl, e0⟩, rfl⟩) fun _ => vwp_pure ⟨⟨_, rfl, e0⟩, rfl⟩) ?_)
    clear e0
    rintro vs s1 ⟨⟨e, rfl, e0⟩, rfl⟩
    nrm
    refine vwp_ev (g _ _ (by decide) (by decide) (by decide)) (vwp_seqI (fun vs s' => (∃ e, vs = [0, e] ∧ e ≠ 0) ∧ s' = s1)
      (vwp_ite (fun _ => vwp_ite (fun _ => vwp_ite (fun _ => vwp_pure ⟨⟨_, rfl, by decide⟩, rfl⟩) fun _ => vwp_pure ⟨⟨_, rfl, e0⟩, rfl⟩) fun _ => vwp_pure ⟨⟨_, rfl, e0⟩, rfl⟩) fun _ => vwp_pure ⟨⟨_, rfl, e0⟩, rfl⟩) ?_)
    clear e0
    rintro vs s1 ⟨⟨e, rfl, e0⟩, rfl⟩
    refine vwp_call (R := fun _ _ => True) (X := fun _ _ _ => False) qL v1 (lineno_wp hA fun _ => trivial) (fun w2 s2 v2 _ => ?_) fun _ _ _ _ q => q.elim
    refine vwp_ev (g _ _ (by decide) (by decide) (by decide)) (vwp_ev (g _ _ (by decide) (by decide) (by decide)) (vwp_popS (vwp_seqI (fun vs s' => (∃ a b c, vs = [a, b, c, e]) ∧ Vq s.ffi s'.ffi) (vwp_popS ?_) ?_)))
    · refine vwp_seqI (fun vs s' => (∃ a b c, vs = [a, b, c, 0, e] ∧ a.toNat ≤ 33554432) ∧ s' = s2) (vwp_ite (fun _ => vwp_pure ⟨⟨_, _, _, rfl, by decide⟩, rfl⟩) fun q => vwp_pure ⟨⟨_, _, _, rfl, ?_⟩, rfl⟩) ?_
      · rw [BitVec.le_def, show (33554432 : W).toNat = 33554432 from rfl] at q; omega
      rintro vs s2 ⟨⟨a, b, c, rfl, ha⟩, rfl⟩
      nrm
      refine vwp_ite (fun _ => vwp_pure ⟨⟨_, _, _, rfl⟩, v2⟩) fun a0 => ?_
      have an : a.toNat ≠ 0 := fun e => a0 (BitVec.eq_of_toNat_eq e)
      have ea : (309237645312 + (a - 1) <<< (5 : Nat) + 24 : W).toNat = 309237645312 + 32 * (a.toNat - 1) + 24 := by
        have : (a - 1).toNat = a.toNat - 1 := by rw [BitVec.toNat_sub, show (1 : W).toNat = 1 from rfl]; omega
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, this, show (309237645312 : W).toNat = 309237645312 from rfl, show (24 : W).toNat = 24 from rfl]; omega
      have a8 := align8_toNat (309237645312 + (a - 1) <<< (5 : Nat) + 24)
      obtain ⟨v, hv⟩ : ∃ v, ld32 C s2.mem (309237645312 + (a - 1) <<< (5 : Nat) + 24) = some v :=
        ⟨_, by rw [ld32_eq C _ (by omega), ite_eq_left (hA _ (by omega) (by omega) (by omega))]⟩
      refine vwp_ev hv (vwp_ev (g _ _ (by decide) (by decide) (by decide)) (vwp_ite (fun _ => vwp_ev (g _ _ (by decide) (by decide) (by decide)) (vwp_pure ⟨⟨_, _, _, rfl⟩, v2⟩)) fun _ => vwp_pure ⟨⟨_, _, _, rfl⟩, v2⟩))
    rintro vs s3 ⟨⟨a, b, c, rfl⟩, v3⟩
    refine vwp_seqI (fun vs s' => vs = [a, b, c, e] ∧ Vq s.ffi s'.ffi) (vwp_call qS v3 (stats_wp (X := fun _ _ _ => False) hA _) (fun _ s4 v4 _ => vwp_pure ⟨rfl, v4⟩) fun _ _ _ _ q => q.elim) ?_
    rintro vs s4 ⟨rfl, v4⟩
    nrm
    refine vwp_upd (u _ _ _ (by decide) (by decide) (by decide)) (vwp_upd (u _ _ _ (by decide) (by decide) (by decide)) (vwp_upd (u _ _ _ (by decide) (by decide) (by decide)) (vwp_upd (u _ _ _ (by decide) (by decide) (by decide)) (vwp_upd (u _ _ _ (by decide) (by decide) (by decide)) ?_))))
    refine vwp_seqI (fun _ s' => Vd s.ffi P s'.ffi) (vwp_verdict v4 mv (by decide) (by decide) (fun z => ?_) fun m' f' d => vwp_pure d) fun _ _ d => vwp_pure d
    have z : upd1 (upd1 (upd1 (upd1 (upd1 s4.mem 68719484672 a) (68719484672 + 8) 0) (68719484672 + 16) 0) (68719484672 + 24) b) (68719484672 + 32) e (68719484672 + 32) = 0 := z
    rw [upd1_self] at z
    exact absurd z e0
  · -- the end of a run
    rintro vs s1 ⟨v1, p⟩
    refine vwp_seqI (fun vs s' => Vq s.ffi s'.ffi) (vwp_call qS v1 (stats_wp (X := fun _ _ _ => False) hA _) (fun _ s4 v4 _ => vwp_pure v4) fun _ _ _ _ q => q.elim) ?_
    intro vs s4 v4
    refine vwp_ev (g _ _ (by decide) (by decide) (by decide)) (vwp_upd (u _ _ _ (by decide) (by decide) (by decide)) (vwp_ev (g _ _ (by decide) (by decide) (by decide)) (vwp_upd (u _ _ _ (by decide) (by decide) (by decide))
      (vwp_ev (g _ _ (by decide) (by decide) (by decide)) (vwp_upd (u _ _ _ (by decide) (by decide) (by decide)) (vwp_upd (u _ _ _ (by decide) (by decide) (by decide)) (vwp_upd (u _ _ _ (by decide) (by decide) (by decide)) ?_)))))))
    exact vwp_seqI (fun _ s' => Vd s.ffi P s'.ffi) (vwp_verdict v4 mv (by decide) (by decide) (fun _ => p) fun m' f' d => vwp_pure d) fun _ _ d => vwp_pure d

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.vwp_verdict
#print axioms ConPanqueque.Lift.Front.main_of
