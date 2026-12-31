import ConPanqueque.Lift.Trial.NodePar

/-!
# Trial: the scan of an unresolved term

A term with an unresolved constant is refused; `pn_unres_code` computes with which code.  Nothing depends on the code, so all that is shown is that the computation is
defined and leaves the terms alone: **`scan_wp`**, and `unres_wp` in `NodeHdr`.
-/

namespace ConPanqueque.Lift.Front
open Flapjack Flapjack.Pancake.PanLang Flapjack.PanSemStateFiniteExact ConPanqueque.Lift
open ConPanqueque.Lift.Memo ConPanqueque.Lift.Stores ConPanqueque.Lift.Vals ConPanqueque.Lift.Frames ConPanqueque.Lift.Model
open ConLeche
open NM.L2 (Atoms)

variable {σ : Type}

/-- The descriptor and the area of the table `T_PN`. -/
abbrev pnD : W := 68719483712
abbrev pnP : W := 226427404288

theorem pnL {C : Ctx} (hD : DomAll C) : T64.Lay C pnD pnP 22 :=
  ⟨by decide, by decide, by decide, fun a h1 h2 h3 => hD a h1 (by have : pnP.toNat = 226427404288 := rfl; omega) (by have : pnP.toNat = 226427404288 := rfl; omega),
    by decide, by decide, fun a h1 h2 h3 => hD a h1 (by have : pnD.toNat = 68719483712 := rfl; omega) (by have : pnD.toNat = 68719483712 := rfl; omega), by
      simp only [Apart]; decide⟩

theorem pnOwn_num {a : W} (h : T64.Own pnD pnP 22 a) : (68719483712 ≤ a.toNat ∧ a.toNat < 68719483776) ∨ (226427404288 ≤ a.toNat ∧ a.toNat < 226561622016) := by
  have e1 : pnD.toNat = 68719483712 := rfl
  have e2 : pnP.toNat = 226427404288 := rfl
  unfold T64.Own at h
  omega

/-- The scan's table in some state. -/
def PnT (C : Ctx) (m : W → W) : Prop := ∃ f, T64.Map64 C m pnD pnP 22 f

/-- What the scan leaves. -/
def PnPost (C : Ctx) (s s' : St σ) : Prop := SameF s.ffi s'.ffi ∧ PnT C s'.mem ∧ ∀ a, ¬ T64.Own pnD pnP 22 a → s'.mem a = s.mem a

theorem PnPost.trans {C : Ctx} {s s1 s2 : St σ} (h : PnPost C s s1) (k : PnPost C s1 s2) : PnPost C s s2 :=
  ⟨h.1.trans k.1, k.2.1, fun a ha => (k.2.2 a ha).trans (h.2.2 a ha)⟩

section
variable {C : Ctx} {X : MlS → W → St σ → Prop} {A : Atoms} {B : Nat} {env : Env}

/-- The nodes lie below `2^36`. -/
theorem Den.low {m m' : W → W} (h : ∀ q : W, q.toNat < 2 ^ 36 → m' q = m q) {N : W} {t : Expr} (hd : Den C m A B N t) : Den C m' A B N t :=
  hd.keep (.refl _) (Nat.le_refl _) fun N _ h2 _ => by
    have hN : N.toNat < 2 ^ 32 := h2
    obtain ⟨e0, ea⟩ := node_ad hN
    have a12 := ea 12 (by decide); have a4 := ea 4 (by decide); have a8 := ea 8 (by decide)
    simp only [show (12 : W).toNat = 12 from rfl, show (4 : W).toNat = 4 from rfl, show (8 : W).toNat = 8 from rfl] at a12 a4 a8
    have g : ∀ q : W, q.toNat < 2 ^ 36 → m' (align8 q) = m (align8 q) := fun q hq => h _ (by rw [align8_toNat]; omega)
    exact ⟨ld8_congr (g _ (by omega)), ld32_congr (by omega) (g _ (by omega)), ld32_congr (by omega) (g _ (by omega)), ld32_congr (by omega) (g _ (by omega))⟩

/-- The call of the scan. -/
noncomputable def goScan (C : Ctx) (N m : W) : PM σ W := Fd C Nm.prog (nm [112, 110, 95, 115, 99, 97, 110, 95, 103, 111]) [N, m]

set_option maxRecDepth 4000 in
/-- **`pn_scan_go`** is defined. -/
theorem scan_wp (hctx : CtxOK C Nm.prog Nm.exns) (hD : DomAll C) (hX : ∀ s, X (nm [69, 114, 114]) 11 s) {md : W} :
    ∀ (n : Nat) {N : W} {t : Expr} {s : St σ}, N.toNat = n → DropOk s.ffi relName → PnT C s.mem → Den C s.mem A B N t → wp (goScan C N md) (fun _ s' => PnPost C s s') X s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro N t s hn hφ hT hd
  obtain ⟨k, a, b, c, r, hk, v⟩ := hd.view
  unfold goScan Fd
  rw [Nm.F_pn_scan_go hctx]
  show wp (Nm.l_pn_scan_go C N md) _ _ _
  dsimp only [Nm.l_pn_scan_go, Nm.s_pn_scan_go]
  have hrefl : PnPost C s s := ⟨.refl _, hT, fun _ _ => rfl⟩
  have dc : C.dom 68719477536 = true := hD _ (by decide) (by decide) (by decide)
  have lowm : ∀ {s' : St σ}, PnPost C s s' → ∀ q : W, q.toNat < 2 ^ 36 → s'.mem q = s.mem q := fun h q hq => h.2.2 q fun ho => by have := pnOwn_num ho; omega
  have kid : ∀ {s2 : St σ} {x : W} {T : Expr} {k : W → PM σ SR} {Q : SR → St σ → Prop}, x.toNat < N.toNat → PnPost C s s2 → Den C s.mem A B x T →
      (∀ w s3, PnPost C s s3 → wp (k w) Q X s3) →
      wp (PM.call (Fd C Nm.prog (nm [112, 110, 95, 115, 99, 97, 110, 95, 103, 111]) [x, md]) k PM.throw) Q X s2 := fun {s2 _ _ _ _} hx h2 hT hQ =>
    wp_call ((ih _ (by omega) rfl (s := s2.dec) (hφ.same h2.1) h2.2.1 (hT.low (lowm h2))).imp (fun w s3 h3 => hQ w s3 (h2.trans h3)) fun _ _ _ x => wp_throw x)
  -- the end: the answer is stored
  have fin : ∀ {s2 : St σ} {r w tg : W} {g : List W → List W}, PnPost C s s2 → wp (PM.seqS (PM.call (Nm.l_tab_put C 68719483712 N (r + 1)) (fun _ => PM.pure (SR.norm [r, w, tg, N, md])) PM.throw)
      fun x => PM.pure (SR.retv (x.getD 0 0))) (popQ g (retQ fun _ s' => PnPost C s s')) X s2 := fun {s2 r w tg g} h2 => by
    obtain ⟨f, hM⟩ := h2.2.1
    have hlo := (hd.view.choose_spec.choose_spec.choose_spec.choose_spec.1).lo
    exact wp_seqS (wp_call ((T64.tab_put_wp (C := C) hX (s := s2.dec) (pnL hD) hM (k := N) (v := r + 1) (fun e => by subst e; exact absurd hlo (by decide)) (hφ.same h2.1)).imp
      (fun _ s3 ⟨p1, p2, p3⟩ => wp_pure (wp_pure (h2.trans ⟨p1, ⟨_, p2⟩, p3⟩))) fun _ _ _ x => wp_throw x))
  have get : ∀ {k : W → PM σ SR} {Q : SR → St σ → Prop}, (∀ w s1, PnPost C s s1 → wp (k w) Q X s1) → wp (PM.call (Nm.l_tab_get C 68719483712 N) k PM.throw) Q X s := fun h => by
    obtain ⟨f, hM⟩ := hT
    refine wp_call ((T64.tab_get_wp (C := C) (s := s.dec) (pnL hD) hM (k := N) (fun e => by have := r.lo; subst e; exact absurd this (by decide))).imp
      (fun w s1 ⟨p1, p2, p3⟩ => h w s1 ⟨by rw [p3]; exact .refl _, by rw [p2]; exact ⟨f, hM⟩, fun a ha => by rw [p2]; rfl⟩) fun _ _ _ x => wp_throw x)
  have rw' : ∀ {s' : St σ}, PnPost C s s' → Row C s'.mem B N k a b c := fun h => r.low (lowm h)
  refine wp_ev r.tg ?_
  cases v with
  | bvar e h => nrm; exact wp_pure hrefl
  | sort e h h1 => nrm; exact wp_pure hrefl
  | const e e' h h1 h2 => nrm; exact wp_ite (fun _ => wp_pure hrefl) fun _ => wp_ev r.a (wp_ev (ld64_dom dc) (wp_pure hrefl))
  | @app F1 X1 o1 o2 h1 h2 =>
    nrm
    refine wp_retS (seq_norm (get fun w s1 p1 => wp_ite (fun _ => wp_popS (wp_seqS ?_)) fun _ => wp_pure p1))
    nrm
    refine wp_ev (rw' p1).a (wp_seqS (kid o1 p1 h1 fun w1 s2 p2 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm
    refine wp_seqI (fun vs s3 => PnPost C s s3 ∧ ∃ r, vs = [r, w, nw 4, N, md]) (wp_ite (fun _ => wp_ev (rw' p2).b (kid o2 p2 h2 fun w2 s3 p3 => wp_pure ⟨p3, _, rfl⟩))
      fun _ => wp_pure ⟨p2, _, rfl⟩) ?_
    rintro vs s3 ⟨p3, r', rfl⟩
    nrm
    refine wp_ite (fun _ => wp_pure (show wp _ _ _ _ from ?_)) fun _ => wp_pure (show wp _ _ _ _ from ?_) <;> nrm <;> exact fin p3
  | @lam F1 X1 o1 o2 h1 h2 =>
    nrm
    refine wp_retS (seq_norm (get fun w s1 p1 => wp_ite (fun _ => wp_popS (wp_seqS ?_)) fun _ => wp_pure p1))
    nrm
    refine wp_ev (rw' p1).a (wp_seqS (kid o1 p1 h1 fun w1 s2 p2 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm
    refine wp_seqI (fun vs s3 => PnPost C s s3 ∧ ∃ r, vs = [r, w, nw 5, N, md]) (wp_ite (fun _ => wp_ev (rw' p2).b (kid o2 p2 h2 fun w2 s3 p3 => wp_pure ⟨p3, _, rfl⟩))
      fun _ => wp_pure ⟨p2, _, rfl⟩) ?_
    rintro vs s3 ⟨p3, r', rfl⟩
    nrm
    refine wp_ite (fun _ => wp_pure (show wp _ _ _ _ from ?_)) fun _ => wp_pure (show wp _ _ _ _ from ?_) <;> nrm <;> exact fin p3
  | @pi F1 X1 o1 o2 h1 h2 =>
    nrm
    refine wp_retS (seq_norm (get fun w s1 p1 => wp_ite (fun _ => wp_popS (wp_seqS ?_)) fun _ => wp_pure p1))
    nrm
    refine wp_ev (rw' p1).a (wp_seqS (kid o1 p1 h1 fun w1 s2 p2 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm
    refine wp_seqI (fun vs s3 => PnPost C s s3 ∧ ∃ r, vs = [r, w, nw 6, N, md]) (wp_ite (fun _ => wp_ev (rw' p2).b (kid o2 p2 h2 fun w2 s3 p3 => wp_pure ⟨p3, _, rfl⟩))
      fun _ => wp_pure ⟨p2, _, rfl⟩) ?_
    rintro vs s3 ⟨p3, r', rfl⟩
    nrm
    refine wp_ite (fun _ => wp_pure (show wp _ _ _ _ from ?_)) fun _ => wp_pure (show wp _ _ _ _ from ?_) <;> nrm <;> exact fin p3
  | @letE F1 X1 Y1 o1 o2 o3 h1 h2 h3 =>
    nrm
    refine wp_retS (seq_norm (get fun w s1 p1 => wp_ite (fun _ => wp_popS (wp_seqS ?_)) fun _ => wp_pure p1))
    nrm
    refine wp_ev (rw' p1).a (wp_seqS (kid o1 p1 h1 fun w1 s2 p2 => wp_pure (show wp _ _ _ _ from ?_)))
    nrm
    refine wp_seqI (fun vs s3 => PnPost C s s3 ∧ ∃ r, vs = [r, w, nw 7, N, md]) (wp_ite (fun _ => wp_ev (rw' p2).b (kid o2 p2 h2 fun w2 s3 p3 => wp_pure ⟨p3, _, rfl⟩))
      fun _ => wp_pure ⟨p2, _, rfl⟩) ?_
    rintro vs s3 ⟨p3, r', rfl⟩
    nrm
    refine wp_ite (fun _ => wp_ev (rw' p3).c (kid o3 p3 h3 fun w3 s4 p4 => wp_pure (show wp _ _ _ _ from ?_))) fun _ => wp_pure (show wp _ _ _ _ from ?_) <;> nrm
    · exact fin p4
    · exact fin p3
  | @lit _ j x e e' h1 h2 h3 h4 =>
    subst e
    have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · nrm; exact wp_retS (wp_seqS (wp_pure hrefl))
    · nrm; exact wp_retS (wp_seqS (wp_pure hrefl))
    · nrm; exact wp_pure hrefl
    · nrm; exact wp_retS (wp_seqS (wp_pure hrefl))
  | @proj i s0 E1 e e' h1 h2 o h =>
    nrm
    refine wp_retS (seq_norm (get fun w s1 p1 => wp_ite (fun _ => wp_popS (wp_seqS ?_)) fun _ => wp_pure p1))
    nrm
    refine wp_seqI (fun vs s3 => PnPost C s s3 ∧ ∃ r, vs = [r, w, nw 12, N, md]) (wp_ite (fun _ => wp_pure ⟨p1, _, rfl⟩) fun _ => wp_ev (rw' p1).a (wp_ev (ld64_dom dc)
      (wp_ite (fun _ => wp_pure ⟨p1, _, rfl⟩) fun _ => wp_pure ⟨p1, _, rfl⟩))) ?_
    rintro vs s2 ⟨p2, r', rfl⟩
    nrm
    refine wp_ite (fun _ => wp_ev (rw' p2).b (kid o p2 h fun w3 s3 p3 => wp_pure (show wp _ _ _ _ from ?_))) fun _ => wp_pure (show wp _ _ _ _ from ?_) <;> nrm
    · exact fin p3
    · exact fin p2
  | fvar e h o h1 =>
    nrm
    refine wp_retS (seq_norm (get fun w s1 p1 => wp_ite (fun _ => wp_popS (wp_seqS ?_)) fun _ => wp_pure p1))
    nrm
    refine wp_ev (rw' p1).b (kid o p1 h1 fun w1 s2 p2 => wp_pure (show wp _ _ _ _ from ?_))
    nrm
    exact fin p2

/-- The emptying of the scan's table. -/
theorem pnClear_wp (hD : DomAll C) {s : St σ} (hφ : DropOk s.ffi relName) (hT : PnT C s.mem) {k1 k2 : W} (e1 : k1 = 8) (e2 : k2 = 4) :
    wp (Nm.l_tab_clear C 68719483712 k1 k2) (fun _ s' => PnPost C s s') X s := by
  subst e1 e2
  obtain ⟨f, hM⟩ := hT
  exact (T64.tab_clear_wp (C := C) (pnL hD) hM hφ).imp (fun _ s2 ⟨p1, p2, p3⟩ => ⟨p1, ⟨_, p2⟩, p3⟩) fun _ _ _ x => x

end
end ConPanqueque.Lift.Front
#print axioms ConPanqueque.Lift.Front.scan_wp
