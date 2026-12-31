import ConPanqueque.Lift.Trial.CvTie
import ConPanqueque.Lift.Trial.IsPrfWp

/-!
# Trial: the entries at the full grade

**`jAt_of`**: `conv`, `conv_ty`, `is_proof`, `infer_val_full` and `check_ty_o`, called from a reduction at any grade, are the oracle of the level above.
-/

namespace ConPanqueque.Lift.Stores
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo (relName addK optW)
open ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Start ConPanqueque.Lift.Model ConPanqueque.Lift.Lvl ConPanqueque.Lift.Lit
open NM.L2

variable {σ : Type}

/-! ### The model's oracle -/

section
variable (slot : Nat → Nat → Nat) (cmp : LvlCmp)

/-- Full inference of a value, and the check against a type, in the oracle of the level `j + 1`. -/
noncomputable def upP (j n : Nat) : Nat → K (T2 × Pend2) := inferP2 (lvlOps slot) lvlLo (leaf2 (lvlOps slot) lvlLo) (orcOf (lvlOps slot) (lvlInst slot) litOps (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (j + 1)) (j + 1) (orcAt2 (lvlOps slot) (lvlInst slot) litOps lvlLo (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (j + 1)) (j + 1) j))
    ((partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (j + 1)).arms (orcAt2 (lvlOps slot) (lvlInst slot) litOps lvlLo (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (j + 1)) (j + 1) j)) (j + 1) n
noncomputable def upCk (j n : Nat) : T2 → Nat → K Bool := check2 (lvlOps slot) lvlLo (leaf2 (lvlOps slot) lvlLo) (orcOf (lvlOps slot) (lvlInst slot) litOps (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (j + 1)) (j + 1) (orcAt2 (lvlOps slot) (lvlInst slot) litOps lvlLo (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (j + 1)) (j + 1) j))
    ((partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (j + 1)).arms (orcAt2 (lvlOps slot) (lvlInst slot) litOps lvlLo (partsOf (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (j + 1)) (j + 1) j)) (j + 1) n

/-- The two halves of the oracle's check. -/
noncomputable def ckInf (i : Nat × Nat) (a : Nat) : K T2 := match i.1 with
  | 0 => K.fail .fuel
  | j + 1 => upP slot cmp j j a >>= fun p => pure p.1
noncomputable def ckChk (i : Nat × Nat) (t : T2) (d : Nat) : K Bool := match i.1 with
  | 0 => K.fail .fuel
  | j + 1 => upCk slot cmp j (j + 1) t d

theorem ck_eq (i : Nat × Nat) (a w pd pf : Nat) : (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i).check a w pd pf =
    ckInf slot cmp i a >>= fun t => K.lift (domM (lvlOps slot) i.1 (.val w) pd pf) >>= fun d => ckChk slot cmp i t d := by
  obtain ⟨k, n⟩ := i
  cases k with
  | zero => rfl
  | succ j => rfl

theorem knotP_lvl (j : Nat) {n n' : Nat} (hn : n ≤ n') : (∀ v, towP slot cmp (j, n) v ≼ upP slot cmp j n' v) ∧ ∀ t a, towCk slot cmp (j, n) t a ≼ upCk slot cmp j n' t a := by
  have ho := Mono.orcAt2_up (lvlOps slot) (lvlInst slot) litOps lvlLo cmp (Nat.le_succ j) j j (Nat.le_refl j)
  have q := Mono.knotP_up (lvlOps slot) lvlLo (leaf2 (lvlOps slot) lvlLo) (Mono.orc2_up (lvlOps slot) (lvlInst slot) litOps (Mono.subOf_up (lvlOps slot) (lvlInst slot) litOps cmp ho (Nat.le_succ j)) (Nat.le_succ j) ho.conv)
    (Mono.armsOf_up (lvlOps slot) (lvlInst slot) litOps lvlLo cmp ho (Nat.le_succ j)) (Nat.le_succ j) n n' hn
  exact ⟨q.1, q.2.2⟩

theorem ckInf_up {a : Nat} {fs fs' : State} {t : T2} (h : Runs (fun i => dropP2 (towP slot cmp i) a) fs t fs') : Runs (fun i => ckInf slot cmp i a) fs t fs' := by
  obtain ⟨N, seg, mh, mhl, h⟩ := h
  refine ⟨N + 1, seg, mh, mhl, fun (k, n) hk _ t => ?_⟩
  have hk : N + 1 ≤ k := hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have q := h (j, j) (by show N ≤ j; omega) (by show N ≤ j; omega) t
  have hw := Mono.kbind_le ((knotP_lvl slot cmp j (Nat.le_refl j)).1 a) fun p : T2 × Pend2 => Mono.Up.refl (Pure.pure p.1 : K T2)
  rcases hw.at_ fs _ with e | e
  · exact absurd (q.symm.trans e) (by simp)
  · exact e.symm.trans q

theorem ckChk_up {t : T2} {d : Nat} {fs fs' : State} {r : Bool} (h : Runs (fun i => towCk slot cmp i t d) fs r fs') : Runs (fun i => ckChk slot cmp i t d) fs r fs' := by
  obtain ⟨N, seg, mh, mhl, h⟩ := h
  refine ⟨N + 1, seg, mh, mhl, fun (k, n) hk _ u => ?_⟩
  have hk : N + 1 ≤ k := hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have q := h (j, j) (by show N ≤ j; omega) (by show N ≤ j; omega) u
  have hw := (knotP_lvl slot cmp j (Nat.le_succ j)).2 t d
  rcases hw.at_ fs _ with e | e
  · exact absurd (q.symm.trans e) (by simp)
  · exact e.symm.trans q
end

/-! ### The program's -/

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {slot : Nat → Nat → Nat} {S : SPar} {nn : Nat} {Lp : Nat → Nat} {Rl : Nat → W}
  {hctx : CtxOK C Nm.prog Nm.exns} {hD : DomL C} {hX : ∀ s, X (nm [69, 114, 114]) 11 s} {cmp : LvlCmp} {ι : Type}
  {Tf : ι → List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Tw : ι → W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {N : Nat}
  {ty : Gh} {b : W} {s : St σ} {I : IdMap} {fs : State} {c : Lsp} {ch : W}

section
variable (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf Tw nn) (K : CvK hctx hD hX slot S cmp Tw nn N) (i : ι)
include H K

/-- **`conv`**: `cv` at the full grade, whatever the caller's. -/
theorem conv_wp (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [99, 111, 110, 118]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i).conv u v) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s := by
  exact (K.convB H i hN h hu hv).imp (fun _ _ q => ERes.imp q fun _ _ _ ⟨a1, a2⟩ => ⟨towC_up slot cmp a1, a2 ▸ bw_zero⟩) fun _ _ _ e => e

theorem conv_ty_wp (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s I fs) {u v : Nat} (hu : VOK fs u) (hv : VOK fs v) :
    wp (Fd C Nm.prog (nm [99, 111, 110, 118, 95, 116, 121]) [I.V u, I.V v]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => (towO (lvlOps slot) (lvlInst slot) litOps lvlLo cmp i).conv u v) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s := by
  unfold Fd; rw [Nm.F_conv_ty hctx]
  show wp (Nm.l_conv_ty C _ _) _ _ _
  dsimp only [Nm.l_conv_ty, Nm.s_conv_ty]
  refine wp_retS (wp_callC (N := N) hN (fun _ => conv_wp (s := s.dec) H K i (Nat.le_trans (Nat.sub_le _ _) hN) h.dec hu hv) ?_)
  exact fun x s1 _ q => wp_pure q

/-- **`check_ty_o`**: `check_ty` at the full grade. -/
theorem check_ty_o_wp (hN : s.clock ≤ N) (h : EPre (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s I fs) {t : T2} (ht : TyR I fs t) {d : Nat} (hd : VOK fs d) {w0 : W} :
    wp (Fd C Nm.prog (nm [99, 104, 101, 99, 107, 95, 116, 121, 95, 111]) [w0, tyW I t, I.V d]) (fun x s' => ERes (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) nn ty b s.mem s.ffi I fs
      (fun r fs' _ => Runs (fun i => towCk slot cmp i t d) fs r fs' ∧ (x = 0 ↔ r = false)) s') X s := by
  have hTy := (H.ty i).withLsp (c := c)
  unfold Fd; rw [Nm.F_check_ty_o hctx]
  show wp (Nm.l_check_ty_o C _ _ _) _ _ _
  dsimp only [Nm.l_check_ty_o, Nm.s_check_ty_o]
  refine wp_ev (a := ch) (by exact h.chp hTy) (wp_ite (fun q => ?_) fun q => ?_)
  · subst q
    refine wp_retS (wp_callC (N := N) hN (fun _ => check_ty_wp (s := s.dec) (K.chk H i) (Nat.le_trans (Nat.sub_le _ _) hN) h.dec ht hd) ?_)
    rintro _ s1 _ ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
    exact wp_pure ⟨r, fs1, I1, ty1, ⟨a1, bw_zero⟩, st1⟩
  · obtain ⟨g1, g2⟩ := h.grade H.env hTy 0
    refine wp_upd (m := upd1 s.mem GCHP 0) (by exact g1) (wp_retS (wp_callC (N := N) (by exact hN) (fun _ => check_ty_wp (K.chk H i) (by exact Nat.le_trans (Nat.sub_le _ _) hN) g2.pre.dec ht hd) ?_))
    rintro _ s1 _ ⟨r, fs1, I1, ty1, ⟨a1, rfl⟩, st1⟩
    obtain ⟨g3, g4⟩ := st1.pre.grade H.env hTy ch
    exact wp_upd (m := upd1 s1.mem GCHP ch) (by exact g3) (wp_pure ⟨r, fs1, I1, ty1, ⟨a1, bw_zero⟩, (g2.trans' st1).trans' g4⟩)

/-- **The oracle of a level**, from what the level calls. -/
theorem jAt_of (c : Lsp) (ch : W) (h01 : ch = 0 ∨ ch = 1) : JAt (lvlSvc hctx hD hX slot S) ((Tw i ch).withLsp c) cmp nn N := by
  refine ⟨fun ty b s I fs u v hl h hu hv => conv_ty_wp H K i (Nat.le_of_lt hl) h hu hv, fun ty b s I fs v hl h hv => ?_, fun ty b s I fs u v hl h hu hv => conv_wp H K i (Nat.le_of_lt hl) h hu hv,
    ckInf slot cmp, ckChk slot cmp, ck_eq slot cmp, fun ty b s I fs a hl h ha => ?_⟩
  · exact K.pf i c ch h01 ty b s I fs v hl h hv
  · refine (infer_full_any_wp H.env (H.ty i) (K.f i).2.1 (Nat.le_of_lt hl) h ha).imp ?_ fun _ _ _ e => e
    rintro _ s1 ⟨t, fs1, I1, ty1, ⟨a1, a2, rfl⟩, st1⟩
    refine ⟨t, fs1, I1, ty1, ckInf_up slot cmp a1, st1, fun ty2 s2 I2 fs2 d hl2 st2 hd => ?_⟩
    obtain ⟨b1, b2⟩ := a2.step st2
    rw [← b2]
    exact (check_ty_o_wp H K i (Nat.le_of_lt hl2) st2.pre b1 hd).imp (fun _ _ q => ERes.imp q fun _ _ _ a => ⟨ckChk_up slot cmp a.1, a.2⟩) fun _ _ _ e => e
end

/-! ### The recursion of conversion -/

theorem PrfB.zero {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} {P : Nat × Nat → Nat → K Bool} : PrfB hctx hD hX slot S T P nn 0 := fun _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _)
theorem FAt.zero {T : RestSvc σ (lvlSvc hctx hD hX slot S).A} : FAt hctx hD hX slot S T cmp nn 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _)⟩

/-- **All of a level**, from reduction and cheap inference with the same fuel. -/
theorem cvK_all {Tb : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Tf : List (Nat × Nat) → List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A}
    (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf (fun l ch => (Tb ch).withSip l) nn) (hF : SipFree (Tb 0)) (hG : ∀ {g m φ I fs}, (Tb 0).J g m φ I fs → ld64 C m 68719477808 = some 0) {M : Nat}
    (hR : ∀ l c ch, ch = 0 ∨ ch = 1 → RAt (lvlSvc hctx hD hX slot S) (((Tb ch).withSip l).withLsp c) cmp nn M) (hI : ∀ l c, IAt (lvlSvc hctx hD hX slot S) (((Tb 1).withSip l).withLsp c) cmp nn M) :
    ∀ N, N ≤ M → CvK hctx hD hX slot S cmp (fun l ch => (Tb ch).withSip l) nn N
  | 0, h0 => ⟨fun l c ch h01 => (hR l c ch h01).mono h0, fun l c => (hI l c).mono h0, fun _ => FAt.zero, fun _ _ _ _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ _ => PrfB.zero⟩
  | N + 1, hN => by
    have K := cvK_all H hF hG hR hI N (Nat.le_of_succ_le hN)
    exact ⟨fun l c ch h01 => (hR l c ch h01).mono hN, fun l c => (hI l c).mono hN, fun l => f_succ H K l, fun l c => cv_succ H hF hG K l c, fun l c => cu_succ H K l c, fun l c => lz_succ H K l c, fun l c => pj_succ H K l c,
      fun l c ch h01 => pf_succ H K l c ch h01⟩

/-- **The engine**: reduction, inference, conversion are the model's, at every fuel. -/
theorem engine {Tb : W → RestSvc σ (lvlSvc hctx hD hX slot S).A} {Tf : List (Nat × Nat) → List Ent → RestSvc σ (lvlSvc hctx hD hX slot S).A}
    (H : CvTabs hctx hD hX slot S Lp Rl cmp Tf (fun l ch => (Tb ch).withSip l) nn) (hF : SipFree (Tb 0)) (hG : ∀ {g m φ I fs}, (Tb 0).J g m φ I fs → ld64 C m 68719477808 = some 0)
    (hMw : ∀ l ch c, ch = 0 ∨ ch = 1 → MAt (lvlSvc hctx hD hX slot S) (((Tb ch).withSip l).withLsp c) cmp nn) (N : Nat) :
    CvK hctx hD hX slot S cmp (fun l ch => (Tb ch).withSip l) nn N := by
  have q := infer_tower (ι := List (Nat × Nat) × Lsp) (Tf := fun i ch => ((Tb ch).withSip i.1).withLsp i.2) H.cmpOK H.err1 H.env (fun i => (H.ty i.1).withLsp) H.domB H.domBl H.domS
    (fun i ch _ => H.ct i.1 ch i.2) (fun i ch _ => H.leq i.1 ch i.2) (fun i ch _ => H.ar i.1 ch i.2) (fun i ch _ => H.cls i.1 ch i.2) (fun i ch _ => H.cfg i.1 ch i.2) (fun i ch h01 => hMw i.1 ch i.2 h01)
    (fun N hR hI i ch h01 => jAt_of H (cvK_all H hF hG (fun l c ch h01 => hR (l, c) ch h01) (fun l c => hI (l, c)) N (Nat.le_refl _)) i.1 i.2 ch h01) N
  exact cvK_all H hF hG (fun l c ch h01 => q.1 (l, c) ch h01) (fun l c => q.2 (l, c)) N (Nat.le_refl _)
end
end ConPanqueque.Lift.Stores
#print axioms ConPanqueque.Lift.Stores.jAt_of
#print axioms ConPanqueque.Lift.Stores.engine
